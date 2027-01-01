import OMAStatements.S_mo_460955_c2

open Filter Topology OMA.S_mo_460955_c2
open scoped Pointwise
namespace NuclearTrace

/- Square roots of tails give a null sequence c and an ℓ¹ majorant b
with |aₙ| ≤ bₙ cₙ, including when a tail vanishes. -/
private theorem weights (a : ℕ → ℝ) (ha : Summable fun n => ‖a n‖) :
    ∃ b c : ℕ → ℝ, Summable b ∧ (∀ n, 0 ≤ b n) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ n, ‖a n‖ ≤ b n * ‖c n‖ := by
  let u := fun n : ℕ => ∑' k : ℕ, ‖a (k + n)‖
  let c := fun n => Real.sqrt (u n)
  have hu (n : ℕ) : 0 ≤ u n := tsum_nonneg fun _ => norm_nonneg _
  have hs (n : ℕ) : u n = ‖a n‖ + u (n + 1) := by
    have h := (summable_nat_add_iff (f := fun k => ‖a k‖) n).mpr ha
    simpa only [u, zero_add, Nat.add_assoc, Nat.add_comm 1 n] using h.tsum_eq_zero_add
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa [c, u] using (tendsto_sum_nat_add (fun k => ‖a k‖)).sqrt
  have hd (n : ℕ) : 0 ≤ c n - c (n+1) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by rw [hs n]; exact le_add_of_nonneg_left (norm_nonneg _)))
  have ht : HasSum (fun n => c n - c (n+1)) (c 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hd]
    simpa only [Finset.sum_range_sub', sub_zero] using
      (show Tendsto (fun n => ∑ i ∈ Finset.range n, (c i - c (i+1))) atTop (𝓝 (c 0 - 0)) by
        simp only [Finset.sum_range_sub']
        exact tendsto_const_nhds.sub hc)
  refine ⟨fun n => (c n - c (n+1)) * 2, c, (ht.mul_right 2).summable,
    fun n => mul_nonneg (hd n) (by norm_num), hc, ?_⟩
  intro n
  have sq (i : ℕ) : c i ^ 2 = u i := Real.sq_sqrt (hu i)
  rw [Real.norm_of_nonneg (show 0 ≤ c n from Real.sqrt_nonneg _)]
  nlinarith [sq n, sq (n+1), hs n, sq_nonneg (c n - c (n+1))]

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  {T : E →L[ℝ] E}

private theorem vbounded (d : Expansion T) :
    Bornology.IsVonNBounded ℝ (Set.range d.y) := by
  apply (PolynormableSpace.withSeminorms ℝ E).isVonNBounded_iff_seminorm_bounded.mpr
  intro p
  obtain ⟨r, hr, h⟩ := d.bounded p.1 p.2
  exact ⟨r, hr, by rintro _ ⟨n, rfl⟩; exact h n⟩

private theorem absolute (d : Expansion T) :
    Summable (fun n => ‖d.a n * d.f n (d.y n)‖) := by
  obtain ⟨U, hU, hf⟩ := d.equicont
  obtain ⟨r, hr, h⟩ := (vbounded d hU).exists_pos
  apply Summable.of_norm_bounded (d.summable.mul_right ‖r‖)
  intro n
  rw [norm_norm, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨x, hx, he⟩ := h r (by rw [Real.norm_of_nonneg hr.le]) (Set.mem_range_self n)
  rw [← he, map_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf n x hx)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
private theorem finiteTest (d : Expansion T) {m : ℕ}
    (g : Fin m → E →L[ℝ] ℝ) (z : Fin m → E) :
    HasSum (fun n => d.a n * d.f n (∑ j, g j (d.y n) • z j)) (∑ j, g j (T (z j))) := by
  have h := hasSum_sum (s := Finset.univ) (a := fun j => g j (T (z j)))
    (f := fun j n => g j (d.a n • (d.f n (z j) • d.y n)))
    (fun j _ => (d.represents (z j)).map (g j) (g j).continuous)
  simpa only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_comm (d.f _ _) (g _ _)] using h

private theorem control (d : Expansion T) {t : ℝ}
    (ht : HasSum (fun n => d.a n * d.f n (d.y n)) t) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ ∃ U ∈ 𝓝 (0 : E),
      ∀ (m : ℕ) (g : Fin m → E →L[ℝ] ℝ) (z : Fin m → E),
        (∀ x ∈ K, x - ∑ j, g j x • z j ∈ U) → ‖t - ∑ j, g j (T (z j))‖ ≤ ε := by
  obtain ⟨b, c, hb, hpos, hc, ha⟩ := weights d.a d.summable
  have hy := (vbounded d).smul_tendsto_zero
    (x := d.y) (Eventually.of_forall fun n => Set.mem_range_self n) hc
  obtain ⟨V, hV, hf⟩ := d.equicont
  let B := ∑' n, b n
  have hB : 0 ≤ B := tsum_nonneg hpos
  let δ := ε / (B + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hU : δ • V ∈ 𝓝 (0 : E) := by
    simpa using smul_mem_nhds_smul₀ hδ.ne' hV
  refine ⟨_, hy.isCompact_insert_range, _, hU, ?_⟩
  intro m g z h
  have hbound : B * δ ≤ ε := by
    calc
      _ ≤ (B + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := mul_div_cancel₀ _ (by linarith : B + 1 ≠ 0)
  refine le_trans ((ht.sub (finiteTest d g z)).norm_le_of_bounded
    (hb.hasSum.mul_right δ) ?_) hbound
  intro n
  obtain ⟨v, hv, he⟩ := h (c n • d.y n)
    (Set.mem_insert_of_mem _ (Set.mem_range_self (f := c • d.y) n))
  have heq : δ • v = c n • (d.y n - ∑ j, g j (d.y n) • z j) := by
    simpa only [smul_sub, Finset.smul_sum, map_smul, smul_eq_mul, mul_smul] using he
  let w := d.y n - ∑ j, g j (d.y n) • z j
  have hsmall : ‖c n‖ * ‖d.f n w‖ ≤ δ := by
    rw [← norm_smul, ← map_smul, show c n • w = δ • v from heq.symm,
      map_smul, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le (hf n v hv)
  rw [← mul_sub, ← map_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg (d.f n w))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsmall (hpos n))

private theorem independent (ap : ApproximationProperty E) (d e : Expansion T) {t s : ℝ}
    (ht : HasSum (fun n => d.a n * d.f n (d.y n)) t)
    (hs : HasSum (fun n => e.a n * e.f n (e.y n)) s) : t = s := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K, hK, U, hU, hd⟩ := control d ht _ (half_pos hε)
  obtain ⟨L, hL, V, hV, he⟩ := control e hs _ (half_pos hε)
  obtain ⟨m, g, z, h⟩ := ap _ (hK.union hL) _ (inter_mem hU hV)
  have h₁ := hd m g z fun x hx => (h x (Or.inl hx)).1
  have h₂ := he m g z fun x hx => (h x (Or.inr hx)).2
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub t (∑ j, g j (T (z j))) s).trans
    (by linarith)

end NuclearTrace

open NuclearTrace in
theorem OMA.solution : type_of% @OMA.S_mo_460955_c2.main := by
  intro E _ _ _ _ _ _ T hT
  refine ⟨absolute, ?_⟩
  intro ap
  obtain ⟨d⟩ := hT
  have hs (e : Expansion T) := (absolute e).of_norm.hasSum
  refine ⟨_, fun e => ?_, fun t h => (h d).unique (hs d)⟩
  exact (independent ap e d (hs e) (hs d)) ▸ hs e
