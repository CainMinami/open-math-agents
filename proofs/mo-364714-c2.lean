import OMAStatements.S_mo_364714_c2

open OMA.S_mo_364714_c2 Polynomial

namespace EightQuadrics

noncomputable def curve (t : ℝ) : Vec := ![1, t, t^2]

private theorem finite_bad (a : Vec) (ha : dotProduct a a = 1) :
    {t : ℝ | dotProduct a (curve t) = 0}.Finite := by
  let p : ℝ[X] := C (a 0) + C (a 1) * X + C (a 2) * X^2
  have ev (t : ℝ) : p.eval t = dotProduct a (curve t) := by
    simp [p, dotProduct, Fin.sum_univ_succ, curve, add_assoc]
  have hp : p ≠ 0 := by
    intro h
    have h0 := ev 0
    have h1 := ev 1
    have hm := ev (-1)
    simp [h, dotProduct, Fin.sum_univ_succ, curve] at h0 h1 hm
    have h2 : a 2 = 0 := by linarith
    have h3 : a 1 = 0 := by linarith
    have hz : a 0 = 0 := by linarith
    simp [dotProduct, Fin.sum_univ_succ, hz, h2, h3] at ha
  apply p.roots.toFinset.finite_toSet.subset
  intro t ht
  exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ((ev t).trans ht))

private theorem unit_scale (t : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ dotProduct (c • curve t) (c • curve t) = 1 := by
  let d := dotProduct (curve t) (curve t)
  have hd : 0 < d := by
    simp [d, dotProduct, Fin.sum_univ_succ, curve]
    nlinarith [sq_nonneg t, sq_nonneg (t^2)]
  refine ⟨(Real.sqrt d)⁻¹, inv_ne_zero (Real.sqrt_pos.2 hd).ne', ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt hd.le]
  exact inv_mul_cancel₀ hd.ne'

private theorem recover {s t a b : ℝ} (ha : a ≠ 0)
    (h : a • curve s = b • curve t) : s = t := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [curve] at h0 h1
  exact mul_left_cancel₀ ha (h1.trans (by rw [h0]))

end EightQuadrics

open EightQuadrics

theorem OMA.solution : type_of% @OMA.S_mo_364714_c2.main := by
  intro e he
  let bad := ⋃ i, {t : ℝ | dotProduct (e i) (curve t) = 0}
  have hf : bad.Finite := Set.finite_iUnion fun i => finite_bad (e i) (he i)
  obtain ⟨s, hs⟩ := hf.exists_notMem
  obtain ⟨t, ht⟩ := (hf.insert s).exists_notMem
  obtain ⟨a, ha, ua⟩ := unit_scale s
  obtain ⟨b, hb, ub⟩ := unit_scale t
  have sol (r c : ℝ) (hr : r ∉ bad) (hc : c ≠ 0)
      (hu : dotProduct (c • curve r) (c • curve r) = 1) :
      IsSolution e 0 (0, c • curve r, 0) := by
    refine ⟨by simp, hu, fun i => ⟨?_, by simp⟩⟩
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hc fun h => hr (Set.mem_iUnion.mpr ⟨i, h⟩)
  refine ⟨0, (0, a • curve s, 0), (0, b • curve t, 0), ?_, ?_,
    sol s a hs ha ua, sol t b (fun h => ht (Set.mem_insert_of_mem _ h)) hb ub⟩
  · intro h
    exact ht (Set.mem_insert_iff.mpr (Or.inl (recover ha (congrArg (fun x : ℝ × Vec × Vec => x.2.1) h)).symm))
  · intro h
    have eq : a • curve s = -(b • curve t) := congrArg (fun x : ℝ × Vec × Vec => x.2.1) h
    rw [← neg_smul] at eq
    exact ht (Set.mem_insert_iff.mpr (Or.inl (recover ha eq).symm))
