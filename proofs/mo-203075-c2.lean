import OMAStatements.S_mo_203075_c2

open Set MeasureTheory Metric OMA.S_mo_203075_c2

namespace OMA.S_mo_203075_c2

variable {n m : ℕ} {P : Fin m → MvPolynomial (Fin n) ℝ}

private theorem cert_iff {x : Point n} :
    certificate P x ↔ x ∈ convexHull ℝ (variety P) := by
  constructor
  · rintro ⟨s, w, _, hs, hw, hsum, he⟩
    have sub : (s : Set (Point n)) ⊆ variety P := fun y hy => hs y hy
    exact convexHull_mono sub (Finset.mem_convexHull'.2 ⟨w, hw, hsum, he⟩)
  · rw [convexHull_eq_union]
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨s, hs, hi, hx⟩
    obtain ⟨w, hw, hsum, he⟩ := Finset.mem_convexHull'.1 hx
    refine ⟨s, w, ?_, fun y hy => hs hy, hw, hsum, he⟩
    have h := hi.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Point] using h

private theorem coord_dist (x y : Point n) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x - y) i

private theorem cube_ball {r : ℝ} (hr : 0 < r) {c : Point n}
    (hc : ∀ y : Fin n → ℝ, (∀ i, y i = c i - r ∨ y i = c i + r) →
      certificate P (WithLp.toLp 2 y)) :
    closedBall c r ⊆ convexHull ℝ (variety P) := by
  let f := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toLinearEquiv.toLinearMap
  let t : Fin n → Set ℝ := fun i => {c i - r, c i + r}
  have sub : univ.pi t ⊆ f ⁻¹' convexHull ℝ (variety P) := by
    intro y hy
    exact cert_iff.mp (hc y fun i => hy i (mem_univ i))
  intro x hx
  suffices h : x.ofLp ∈ convexHull ℝ (univ.pi t) from
    convexHull_min sub ((convex_convexHull ℝ _).linear_preimage f) h
  apply mem_convexHull_pi
  intro i _
  have hi := abs_le.mp ((coord_dist x c i).trans (mem_closedBall.mp hx))
  dsimp [t]
  rw [convexHull_pair, segment_eq_Icc (by linarith : c i - r ≤ c i + r)]
  exact ⟨by linarith, by linarith⟩

private theorem positive_cube (hv : 0 < volume (convexHull ℝ (variety P))) :
    (feasible P).Nonempty := by
  let K := convexHull ℝ (variety P)
  have htop : affineSpan ℝ K = ⊤ := by
    by_contra h
    exact hv.ne' (measure_mono_null (subset_affineSpan ℝ K)
      (Measure.addHaar_affineSubspace volume _ h))
  obtain ⟨c, hc⟩ := (convex_convexHull ℝ (variety P)).interior_nonempty_iff_affineSpan_eq_top.mpr htop
  let f := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hn : f ⁻¹' K ∈ nhds c.ofLp :=
    f.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨a, ha, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  let r := min a 1
  have hr : 0 < r := lt_min ha zero_lt_one
  refine ⟨r, hr, fun _ => min_le_right _ _, c, ?_⟩
  intro y hy
  apply cert_iff.mpr
  apply hsub (a := y)
  rw [mem_closedBall, dist_pi_le_iff ha.le]
  intro i
  rw [Real.dist_eq, abs_le]
  have h : r ≤ a := min_le_left _ _
  rcases hy i with hi | hi <;> constructor <;> linarith

private theorem bounded_cube (hk : IsCompact (variety P)) :
    BddAbove (feasible P) := by
  refine ⟨max 1 (diam (convexHull ℝ (variety P))), ?_⟩
  rintro r ⟨hr, hz, c, hc⟩
  by_cases h : n = 0
  · exact le_max_of_le_left (hz h)
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero h⟩
  let y : Point n := WithLp.toLp 2 (fun j => c j + r)
  have hy : y ∈ convexHull ℝ (variety P) :=
    cert_iff.mp (hc _ (fun _ => Or.inr rfl))
  have hcen := cube_ball hr hc (mem_closedBall_self hr.le)
  apply le_max_of_le_right
  have hi := (coord_dist y c i).trans
    (dist_le_diam_of_mem (isBounded_convexHull.mpr hk.isBounded) hy hcen)
  change |c i + r - c i| ≤ _ at hi
  simpa [abs_of_pos hr] using hi

end OMA.S_mo_203075_c2

theorem OMA.solution : type_of% @OMA.S_mo_203075_c2.main := by
  intro n m P hk hv
  have hb := bounded_cube hk
  have hn := positive_cube hv
  obtain ⟨a, ha⟩ := hn
  refine ⟨hb, ha.1.trans_le (le_csSup hb ha), ?_⟩
  intro r _ hr
  obtain ⟨b, ⟨hpos, _, c, hc⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ hr
  exact ⟨c, (closedBall_subset_closedBall hlt.le).trans (cube_ball hpos hc)⟩
