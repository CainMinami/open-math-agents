import OMAStatements.S_mo_212334_c2
import Mathlib.Init

open OMA.S_mo_212334_c2

theorem OMA.solution : type_of% @OMA.S_mo_212334_c2.main := by
  intro G hline hg
  have hcone (x y : Rat) (h : Cone G x y) : 0 ≤ x ∧ (x = 0 → 0 ≤ y) := by
    induction h with
    | zero => grind
    | step x y u v t _ huv ht ih =>
      obtain ⟨hu, hv⟩ := hg u v huv
      have htu := Rat.mul_nonneg ht hu
      refine ⟨Rat.add_nonneg ih.1 htu, ?_⟩
      intro hzero
      have hx : x = 0 := by grind
      have hz : t*u = 0 := by grind
      have hy := ih.2 hx
      rcases Rat.mul_eq_zero.mp hz with he | he
      · rw [he, Rat.zero_mul, Rat.add_zero]
        exact hy
      · exact Rat.add_nonneg hy (Rat.mul_nonneg ht (hv he))
  refine ⟨?_, ?_, ?_⟩
  · intro y
    constructor
    · intro h
      exact (hcone _ _ h).2 rfl
    · intro hy
      have h := Cone.step 0 0 0 1 y Cone.zero hline hy
      simpa [Rat.mul_zero, Rat.mul_one, Rat.zero_add] using h
  · intro x y u v hxy huv hz
    obtain ⟨hx, hy⟩ := hcone _ _ hxy
    obtain ⟨hu, hv⟩ := hcone _ _ huv
    grind
  · intro κ r x y hr hc hx hy
    have hn := (hcone _ _ hc).2 hx
    rw [hx, Rat.mul_zero]
    have hp := Rat.mul_pos (show 0 < r-1 by grind) (show 0 < y by grind)
    simpa only [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_zero] using Rat.neg_lt_neg hp
