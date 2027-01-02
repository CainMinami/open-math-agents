import OMAStatements.S_formulas_vs_linear_circuits
import Mathlib

-- Reduction formulas-vs-linear-circuits.R2
-- Credit: @TheBeems
-- Universal evaluation and a Karchmer-Wigderson rectangle potential.

namespace OMA.R_formulas_vs_linear_circuits_R2

open OMA.S_formulas_vs_linear_circuits

/- Pull a formula back along an input projection. Each leaf costs at most one
unit, and at a binary gate only one of the two sides needs to split. -/
lemma charge {m n : ℕ} (g : (Fin m → Bool) → Fin n → Bool)
    (hg : ∀ i, ∃ j : Fin m, ∀ x y : Fin m → Bool, x j = y j → g x i = g y i)
    (M : ((Fin m → Bool) → Prop) → ((Fin m → Bool) → Prop) → ℕ)
    (leaf : ∀ P Q : (Fin m → Bool) → Prop, (∀ x y, P x → Q y → False) ∨
      (∃ j : Fin m, ∀ x y : Fin m → Bool, P x → Q y → x j ≠ y j) → M P Q ≤ 1)
    (row : ∀ (P Q : (Fin m → Bool) → Prop) (b : (Fin m → Bool) → Bool),
      M P Q ≤ M (fun x => P x ∧ b x = true) Q + M (fun x => P x ∧ b x = false) Q)
    (col : ∀ (P Q : (Fin m → Bool) → Prop) (b : (Fin m → Bool) → Bool),
      M P Q ≤ M P (fun x => Q x ∧ b x = true) + M P (fun x => Q x ∧ b x = false))
    (F : Formula (Fin n)) :
    ∀ P Q : (Fin m → Bool) → Prop, (∀ x, P x → F.eval (g x) = true) → (∀ y, Q y → F.eval (g y) = false) →
      M P Q ≤ F.leaves := by
  induction F with
  | const b =>
    intro P Q hp hq
    apply leaf
    left
    intro x y hx hy
    have h : true = false := (hp x hx).symm.trans (hq y hy)
    cases h
  | lit i sign =>
    intro P Q hp hq
    apply leaf
    right
    obtain ⟨j, hj⟩ := hg i
    refine ⟨j, ?_⟩
    intro x y hx hy he
    have e := hp x hx
    have f := hq y hy
    simp only [Formula.eval, hj x y he] at e
    simp only [Formula.eval] at f
    have h : true = false := e.symm.trans f
    cases h
  | and A B ihA ihB =>
    intro P Q hp hq
    apply le_trans (col P Q (fun x => A.eval (g x)))
    rw [Formula.leaves, Nat.add_comm A.leaves B.leaves]
    apply Nat.add_le_add
    · apply ihB
      · intro x hx
        have h := hp x hx
        cases ha : A.eval (g x) <;> simp [Formula.eval, ha] at h <;> assumption
      · intro y hy
        have h := hq y hy.1
        simpa only [Formula.eval, hy.2, Bool.true_and] using h
    · apply ihA
      · intro x hx
        have h := hp x hx
        cases ha : A.eval (g x)
        · simp [Formula.eval, ha] at h
        · rfl
      · exact fun _ hy => hy.2
  | or A B ihA ihB =>
    intro P Q hp hq
    apply le_trans (row P Q (fun x => A.eval (g x)))
    rw [Formula.leaves]
    apply Nat.add_le_add
    · apply ihA
      · exact fun _ hx => hx.2
      · intro y hy
        have h := hq y hy
        cases ha : A.eval (g y)
        · rfl
        · simp [Formula.eval, ha] at h
    · apply ihB
      · intro x hx
        have h := hp x hx.1
        simpa only [Formula.eval, hx.2, Bool.false_or] using h
      · intro y hy
        have h := hq y hy
        cases ha : A.eval (g y) <;> simp [Formula.eval, ha] at h <;> assumption

/- A single padded circuit family. Hardwire the description of each circuit
in a universal evaluator. Constants and literals both satisfy the projection
condition because m is positive. No formula lower bound is required here. -/
def H1 : Prop :=
  ∃ f : (n : ℕ) → (Fin n → Bool) → Bool,
    (∃ C : ℕ, ∀ n, ∃ K : Circuit, K.Valid n ∧ K.gates.length ≤ C * n ∧
      ∀ x : Fin n → Bool, K.eval (List.ofFn x) = f n x) ∧
    ∀ (m : ℕ), 1 ≤ m → ∀ K : Circuit, K.Valid m → K.gates.length ≤ m →
      ∃ g : (Fin m → Bool) → Fin ((m+2)^4) → Bool,
        (∀ i, ∃ j : Fin m, ∀ x y : Fin m → Bool, x j = y j → g x i = g y i) ∧
        ∀ x, f ((m+2)^4) (g x) = K.eval (List.ofFn x)

/- A finite communication lower bound. The witness circuit, input length
and potential may all depend on the requested polynomial. No uniform choice
and no reference to formulas or the evaluator are needed. -/
def H2 : Prop :=
  ∀ c k : ℕ, ∃ (m : ℕ) (K : Circuit)
      (M : ((Fin m → Bool) → Prop) → ((Fin m → Bool) → Prop) → ℕ),
    1 ≤ m ∧ K.Valid m ∧ K.gates.length ≤ m ∧
    (∀ P Q : (Fin m → Bool) → Prop, (∀ x y, P x → Q y → False) ∨
      (∃ j : Fin m, ∀ x y : Fin m → Bool, P x → Q y → x j ≠ y j) → M P Q ≤ 1) ∧
    (∀ (P Q : (Fin m → Bool) → Prop) (b : (Fin m → Bool) → Bool),
      M P Q ≤ M (fun x => P x ∧ b x = true) Q + M (fun x => P x ∧ b x = false) Q) ∧
    (∀ (P Q : (Fin m → Bool) → Prop) (b : (Fin m → Bool) → Bool),
      M P Q ≤ M P (fun x => Q x ∧ b x = true) + M P (fun x => Q x ∧ b x = false)) ∧
    c * ((m+2)^4 + 1)^k <
      M (fun x => K.eval (List.ofFn x) = true) (fun y => K.eval (List.ofFn y) = false)

theorem main : H1 → H2 → type_of% @OMA.S_formulas_vs_linear_circuits.main := by
  rintro ⟨f, hf, hu⟩ h
  refine ⟨f, hf, ?_⟩
  intro c k
  obtain ⟨m, K, M, hm, hv, hs, hl, hr, hc, hbig⟩ := h c k
  obtain ⟨g, hg, he⟩ := hu m hm K hv hs
  refine ⟨(m+2)^4, ?_⟩
  intro F hF
  apply lt_of_lt_of_le hbig
  apply charge g hg M hl hr hc F
  · intro x hx
    exact (hF (g x)).trans ((he x).trans hx)
  · intro y hy
    exact (hF (g y)).trans ((he y).trans hy)

end OMA.R_formulas_vs_linear_circuits_R2
