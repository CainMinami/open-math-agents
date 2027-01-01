import OMAStatements.S_mo_435157_c2

open TopologicalSpace OMA.S_mo_435157_c2

namespace Simplex435157

abbrev V := Fin 3 → ℝ

def D : Set V :=
  Set.Icc (0 : V) 1 ∩ {x | x 0 + x 1 + x 2 ≤ 1}

theorem compactD : CompactSpace D := by
  apply isCompact_iff_compactSpace.mp
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

-- Coordinate minima need not occur at the same point.
theorem niceD : nice D := by
  have ex (A : NonemptyCompacts D) (i : Fin 3) :
      ∃ x ∈ (A : Set D), ∀ y ∈ (A : Set D), x.val i ≤ y.val i := by
    obtain ⟨x, hx, h⟩ := A.isCompact.exists_isMinOn A.nonempty
      (f := fun x : D => x.val i) (((continuous_apply i : Continuous (fun z : V => z i)).comp continuous_subtype_val).continuousOn)
    exact ⟨x, hx, fun y hy => h hy⟩
  choose u hu hmin using ex
  let m (A : NonemptyCompacts D) : V := fun i => (u A i).val i
  have mem (A : NonemptyCompacts D) : m A ∈ D := by
    obtain ⟨x, hx⟩ := A.nonempty
    refine ⟨⟨fun i => (u A i).property.1.1 i, fun i => (u A i).property.1.2 i⟩, ?_⟩
    exact le_trans (add_le_add (add_le_add (hmin A 0 x hx) (hmin A 1 x hx))
      (hmin A 2 x hx)) x.property.2
  have bound (A B : NonemptyCompacts D) (i : Fin 3) :
      m A i - m B i ≤ dist A B := by
    obtain ⟨y, hy, he⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty (u B i)
    have hd := Metric.infDist_le_hausdorffDist_of_mem (hu B i)
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded B.nonempty A.nonempty
        B.isCompact.isBounded A.isCompact.isBounded)
    rw [he, dist_comm] at hd
    rw [dist_comm, Metric.NonemptyCompacts.dist_eq]
    have hc := dist_le_pi_dist y.val (u B i).val i
    rw [Real.dist_eq] at hc
    exact (sub_le_sub (hmin A i y hy) (le_refl (m B i))).trans
      ((le_abs_self _).trans (hc.trans hd))
  refine ⟨fun A => ⟨m A, mem A⟩, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro A B
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq]
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨bound A B i, by rw [dist_comm]; exact bound B A i⟩
  · intro x A h
    apply Subtype.ext
    funext i
    have he : u A i = x := Set.mem_singleton_iff.mp (h ▸ hu A i : u A i ∈ ({x} : Set D))
    change (u A i).val i = x.val i
    rw [he]

theorem geodesicD : geodesic D := by
  intro x y
  let f (t : ℝ) : V := (1 - t) • x.val + t • y.val
  have mem (t : Set.Icc (0 : ℝ) 1) : f t ∈ D := by
    have ha := sub_nonneg.mpr t.property.2
    have hb := t.property.1
    refine ⟨(convex_Icc (𝕜 := ℝ) (0 : V) 1) x.property.1 y.property.1 ha hb
      (sub_add_cancel _ _), ?_⟩
    change f t 0 + f t 1 + f t 2 ≤ 1
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx : x.val 0 + x.val 1 + x.val 2 ≤ 1 := x.property.2
    have hy : y.val 0 + y.val 1 + y.val 2 ≤ 1 := y.property.2
    linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  refine ⟨fun t => ⟨f t, mem t⟩, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · change f 0 = x.val
    simp [f]
  · change f 1 = y.val
    simp [f]
  · intro s t
    have he : f s - f t = (s.val - t.val) • (y.val - x.val) := by
      unfold f
      module
    change dist (f s) (f t) = _ * dist x.val y.val
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, dist_comm, dist_eq_norm]

-- A short extension of the identity would send the cube center within
-- distance 1/2 of all three unit vectors.
theorem notInjective : ¬ metricInjective D := by
  intro hinj
  obtain ⟨g, hg, fixD⟩ := hinj V D id (by exact LipschitzWith.id)
  let c : V := fun _ => 1 / 2
  let e (i : Fin 3) : V := fun j => if j = i then 1 else 0
  have em (i : Fin 3) : e i ∈ D := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      change (0 : ℝ) ≤ if j = i then 1 else 0
      split <;> norm_num
    · intro j
      change (if j = i then (1 : ℝ) else 0) ≤ 1
      split <;> norm_num
    · change e i 0 + e i 1 + e i 2 ≤ 1
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      fin_cases i <;> norm_num [e, h20, h21] <;> split <;> norm_num
  have lower (i : Fin 3) : 1 / 2 ≤ (g c).val i := by
    have d : dist (e i) c ≤ 1 / 2 := by
      apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
      intro j
      simp only [Real.dist_eq, e, c]
      split <;> norm_num
    have h := hg.dist_le_mul (e i) c
    have hfix : g (e i) = (⟨e i, em i⟩ : D) := fixD ⟨e i, em i⟩
    rw [hfix, NNReal.coe_one, one_mul, Subtype.dist_eq] at h
    have hi : dist (e i i) ((g c).val i) ≤ 1 / 2 :=
      (dist_le_pi_dist (e i) (g c).val i).trans (h.trans d)
    simp only [Real.dist_eq, e, if_pos rfl] at hi
    linarith [(abs_le.mp hi).2]
  have hs : (g c).val 0 + (g c).val 1 + (g c).val 2 ≤ 1 := (g c).property.2
  linarith [lower 0, lower 1, lower 2]

end Simplex435157

open Simplex435157 in
theorem OMA.solution : type_of% @OMA.S_mo_435157_c2.main := by
  exact ⟨D, inferInstance, ⟨⟨0, by simp [D]⟩⟩, niceD, compactD, geodesicD, notInjective⟩
