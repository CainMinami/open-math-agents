import OMAStatements.S_mo_254860_c2
import Mathlib.Init

open OMA.S_mo_254860_c2

theorem OMA.solution : type_of% @OMA.S_mo_254860_c2.main := by
  intro D hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩
    simp only [unwind, mulQ, Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add,
      Rat.mul_one]
    have h : D * (x / D) = x := by
      rw [Rat.mul_comm, Rat.div_mul_cancel hD]
    rw [h, Rat.mul_comm D y, Rat.mul_div_cancel hD]
    exact ⟨rfl, rfl⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩
    apply Prod.ext <;> simp only [mulQ] <;> grind
  · rintro ⟨x,y⟩
    apply Prod.ext <;> simp only [conjugateQ, mulQ, twisted] <;> grind
  · rintro ⟨a,b⟩
    constructor
    · intro h
      have he := congrArg Prod.fst (h (1,0))
      simp only [conjugateQ, mulQ, twisted] at he
      change a = 0
      grind
    · intro ha
      change a = 0 at ha
      subst a
      rintro ⟨x,y⟩
      apply Prod.ext <;> simp only [conjugateQ, mulQ, twisted] <;> grind
