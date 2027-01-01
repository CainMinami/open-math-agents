import OMAStatements.S_mo_266734_c2

open MvPolynomial OMA.S_mo_266734_c2

namespace Counterexample266734

noncomputable abbrev Sym := MvPolynomial (Fin 2) ℂ

lemma deriv (α : Fin 2 → ℕ) (p : Sym) :
    dAlpha α p = ((pderiv (0 : Fin 2)).toLinearMap ^ α 0)
      (((pderiv (1 : Fin 2)).toLinearMap ^ α 1) p) := by
  simp [dAlpha, List.finRange_succ]

lemma strength (p : Sym) (c : ℂ) (h₀ : pderiv 0 p = 1)
    (h₁ : pderiv 1 p = C c) (hc : ‖c‖ = 1) (ξ : Fin 2 → ℝ) :
    tilde p ξ = Real.sqrt (‖eval (fun i => (ξ i : ℂ)) p‖ ^ 2 + 2) := by
  classical
  unfold tilde
  rw [tsum_eq_sum (s := {![0,0], ![1,0], ![0,1]})]
  · have a : (![0,0] : Fin 2 → ℕ) ≠ ![1,0] := by decide
    have b : (![0,0] : Fin 2 → ℕ) ≠ ![0,1] := by decide
    have d : (![1,0] : Fin 2 → ℕ) ≠ ![0,1] := by decide
    simp [a, b, d, deriv, h₀, h₁, hc]
    ring_nf
  · intro α ha
    simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    rw [deriv]
    rcases e : α 1 with _ | (_ | k)
    · rcases f : α 0 with _ | (_ | j)
      · exact False.elim (ha (Or.inl ⟨f,e⟩))
      · exact False.elim (ha (Or.inr (Or.inl ⟨f,e⟩)))
      · simp [pow_succ, Module.End.mul_apply, h₀]
    · rcases f : α 0 with _ | j
      · exact False.elim (ha (Or.inr (Or.inr ⟨f,e⟩)))
      · simp [pow_succ, Module.End.mul_apply, h₁]
    · simp [pow_succ, Module.End.mul_apply, h₁]

lemma failure : ¬ EqualStrength (X 0 + X 1 : Sym) (X 0 + -X 1) := by
  rintro ⟨K, hK⟩
  have ne : (0 : Fin 2) ≠ 1 := by decide
  let t := |K * Real.sqrt 2| + 1
  have h := (hK (fun _ => t)).1
  rw [strength _ 1 (by simp [pderiv_X_of_ne ne.symm]) (by simp [pderiv_X_of_ne ne])
        (by simp),
      strength _ (-1) (by simp [pderiv_X_of_ne ne.symm]) (by simp [pderiv_X_of_ne ne])
        (by simp)] at h
  simp only [map_add, map_neg, eval_X, add_neg_cancel, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hl : t + t ≤ Real.sqrt ((t + t)^2 + 2) :=
    le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
  unfold t at *
  linarith [le_abs_self (K * Real.sqrt 2), abs_nonneg (K * Real.sqrt 2)]

end Counterexample266734

open Counterexample266734

theorem OMA.solution : type_of% @OMA.S_mo_266734_c2.main := by
  intro h
  let A : MvPolynomial (Fin 1) ℂ := X 0
  have ha : A ≠ 0 := X_ne_zero _
  have plus : tensorSum A A = (X 0 + X 1 : Sym) := by
    unfold A tensorSum
    rw [rename_X, rename_X]
    rfl
  have minus : tensorSum A (-A) = (X 0 + -X 1 : Sym) := by
    unfold A tensorSum
    rw [map_neg, rename_X, rename_X]
    rfl
  have ne : (1 : Fin 2) ≠ 0 := by decide
  have hp : tensorSum A A ≠ 0 := by
    rw [plus]
    intro he
    simpa [pderiv_X_of_ne ne] using congrArg (pderiv (0 : Fin 2) : Sym → Sym) he
  have hm : tensorSum A (-A) ≠ 0 := by
    rw [minus]
    intro he
    simpa [pderiv_X_of_ne ne] using congrArg (pderiv (0 : Fin 2) : Sym → Sym) he
  have hs := h 1 1 Nat.one_pos Nat.one_pos Set.univ Set.univ isOpen_univ Set.univ_nonempty
    isOpen_univ Set.univ_nonempty A A A (-A) ha ha ha (neg_ne_zero.mpr ha) hp hm
    ⟨1, by simp⟩ ⟨1, by simp [tilde]⟩
  rw [plus, minus] at hs
  exact failure hs
