import OMAStatements.S_oeis_a184679
-- Shortened from https://github.com/lefttosolve2/open-math-agents/blob/a21a1bc15b5047c6f2bc6b4a3853b7a15ea45d33/proofs/oeis-a184679.lean
-- Credit: @physbuzz
-- Source: OEIS A184679, https://oeis.org/A184679.

open OMA.S_oeis_a184679 Fin Matrix Finset PowerSeries List Set

abbrev S := Fin 3 → Fin 2

def M : Matrix S S ℕ := .of λ s t ↦ if ∀ j : Fin 2, (s j.castSucc : ℤ) * t j.succ - (s j.succ : ℤ) * t j.castSucc = 0 then 1 else 0

abbrev L := M.mulVecLin

lemma P : ∀ n (u : S → ℕ), ∑ t : Fin (n + 1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (L ^ n) 1
  | 0, u => by simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | n + 1, u => by
    rw [← (consEquiv λ _ ↦ S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← P]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl

lemma A (n) : a n = 1 ⬝ᵥ (L ^ n) 1 := by
  rw [← P]
  trans ncard (ofFn '' {t : Fin (n + 1) → S | IsSolution (ofFn t)})
  · change ncard {l | _} = _
    congr
    ext l
    refine ⟨λ ⟨h, k⟩ ↦ ?_, by rintro ⟨t, h, rfl⟩; exact ⟨by simp, h⟩⟩
    induction l using ofFnRec with | h m t =>
    rw [length_ofFn] at h
    subst m
    exact ⟨t, k, rfl⟩
  · classical
    rw [ncard_image_of_injective _ ofFn_injective, ncard_eq_toFinset_card', toFinset_ofPred, card_filter]
    congr with t
    simp only [IsSolution,isChain_ofFn]
    simp [M,prod_boole,Fin.forall_iff]

theorem OMA.solution : type_of% @OMA.S_oeis_a184679.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L ^ m) ·) (show (L ^ 3) 1 + 12 • (L ^ 0) 1 = 5 • (L ^ 2) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  have : a 0 = 8 ∧ a 1 = 28 ∧ a 2 = 128 ∧ a 3 = 544 := by simp only [A]; decide +kernel
  refine ⟨λ n k ↦ by grind [h (n - 3)], ?_, λ n _ ↦ ?_⟩
  · ring_nf
    ext (_ | _ | _ | n) <;> simp [this, coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> norm_num
    have := h (n + 1)
    qify at this
    grind
  have r := Real.sq_sqrt (by simp : (0:ℝ) ≤ 33)
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | _ | _ | n
  iterate 4 simp [this]; grind
  have := h (n + 1)
  rify at this
  simp [ih, zpow_sub₀, pow_succ, pow_add, zpow_add₀, add_assoc] at this ⊢
  field_simp at this ⊢
  grind
