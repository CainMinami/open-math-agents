import OMAStatements.S_mo_219703_c2

open OMA.S_mo_219703_c2
open Finset

namespace CompositeQCQP

variable {d n r : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
  {a : Fin r → ℝ} {p : Fin d → ℝ}

private theorem factor_pos (hA : ∀ k, (A k).PosSemidef) (ha : ∀ i, 0 < a i)
    (k : Fin n) (i : Fin r) : 0 < 1 + a i * quad (A k) p := by
  have h : 0 ≤ quad (A k) p := by
    simpa [quad] using (hA k).dotProduct_mulVec_nonneg p
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (ha i).le h)

private noncomputable def weight (z : Fin r → ℝ) (j : Fin (r+1)) : ℝ :=
  Real.exp (-(∑ i ∈ range j.val, if h : i < r then Real.log (z ⟨i,h⟩) else 0))

private theorem step (z : Fin r → ℝ) (i : Fin r) (hi : 0 < z i) :
    weight z i.succ * z i = weight z i.castSucc := by
  unfold weight
  rw [Fin.val_succ, sum_range_succ, dif_pos i.isLt, Fin.val_castSucc,
    neg_add, Real.exp_add, Real.exp_neg (Real.log (z i)), Real.exp_log hi, mul_assoc,
    inv_mul_cancel₀ hi.ne', mul_one]

private theorem build (hA : ∀ k, (A k).PosSemidef) (ha : ∀ i, 0 < a i)
    (p : Fin d → ℝ) : ∃ x u, chain A a p x u := by
  refine ⟨fun k => quad (A k) p, fun k => weight (fun i => 1 + a i * quad (A k) p),
    fun k => ⟨rfl, ?_, fun i => step _ i (factor_pos hA ha k i)⟩⟩
  simp [weight]

private theorem total (hn : 0 < n) (hA : ∀ k, (A k).PosSemidef)
    (ha : ∀ i, 0 < a i) {x u} (hu : chain A a p x u) :
    ∑ k, u k (Fin.last r) = Real.exp (score A a p) := by
  unfold score
  rw [Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, mem_univ _⟩)]
  apply sum_congr rfl
  intro k _
  let z := fun i => 1 + a i * quad (A k) p
  have eq (j : Fin (r+1)) : u k j = weight z j := by
    induction j using Fin.induction with
    | zero => simp [weight, (hu k).2.1]
    | succ i ih =>
      have hi : 0 < z i := factor_pos hA ha k i
      apply mul_right_cancel₀ hi.ne'
      rw [step z i hi, ← ih]
      simpa only [(hu k).1] using (hu k).2.2 i
  rw [eq, weight, Fin.val_last, sum_fin_eq_sum_range (fun i => Real.log (1 + a i * quad (A k) p))]

end CompositeQCQP

open CompositeQCQP

theorem OMA.solution : type_of% @OMA.S_mo_219703_c2.main := by
  intro d n r m A B a b C β hn hA hB _hC ha hb
  have graph (p : Fin d → ℝ) (t : ℝ) : lifted A B a b C β p t ↔
      feasible C β p ∧ t = Real.exp (score A a p - score B b p) := by
    rw [Real.exp_sub, eq_div_iff (Real.exp_pos _).ne']
    constructor
    · rintro ⟨hp, x, y, u, v, hu, hv, ht⟩
      rw [total hn hA ha hu, total hn hB hb hv] at ht
      exact ⟨hp, ht⟩
    · rintro ⟨hp, ht⟩
      obtain ⟨x, u, hu⟩ := build hA ha p
      obtain ⟨y, v, hv⟩ := build hB hb p
      refine ⟨hp, x, y, u, v, hu, hv, ?_⟩
      rw [total hn hA ha hu, total hn hB hb hv]
      exact ht
  refine ⟨graph, fun p => ?_⟩
  constructor
  · rintro ⟨hp, hmax⟩
    refine ⟨_, (graph p _).mpr ⟨hp, rfl⟩, ?_⟩
    intro q s hs
    obtain ⟨hq, rfl⟩ := (graph q s).mp hs
    exact Real.exp_le_exp.mpr (hmax q hq)
  · rintro ⟨t, ht, hmax⟩
    obtain ⟨hp, rfl⟩ := (graph p t).mp ht
    exact ⟨hp, fun q hq => Real.exp_le_exp.mp (hmax q _ ((graph q _).mpr ⟨hq, rfl⟩))⟩
