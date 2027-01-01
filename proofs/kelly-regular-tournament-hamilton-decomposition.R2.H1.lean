import OMAReductions.R_kelly_regular_tournament_hamilton_decomposition_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59a4814e72e568ee4591d06afe2f800eb6d50927/reductions/kelly-regular-tournament-hamilton-decomposition.R2.lean#L12-L43
-- Credit: @kumagi
/-! Inclusion-exclusion for tuples indexed by any finite type.
If every lower moment vanishes, the first possible nonzero one
is the factorial times an integral binomial sum. -/

namespace KellyCover
open Finset OMA.R_kelly_regular_tournament_hamilton_decomposition_R2
open scoped Classical

/-- The indices need neither a chosen order nor a Fintype instance. -/
lemma tuples (A B I : Type) [Finite A] [Finite I] (s : Finset B) (R : A → B → Prop) :
    (Nat.card {g : I → A // ∀ b ∈ s, ∃ i, R (g i) b} : ℤ) =
    ∑ t ∈ s.powerset, (-1 : ℤ)^t.card *
      (Nat.card {a : A // ∀ b ∈ t, ¬ R a b} : ℤ)^(Nat.card I) := by
  rw [cover s (fun g : I → A => fun b => ∃ i, R (g i) b)]
  refine sum_congr rfl fun t _ => congrArg (fun z : ℤ => (-1)^t.card * z) ?_
  let e : {g : I → A // ∀ b ∈ t, ¬ ∃ i, R (g i) b} ≃
      (I → {a : A // ∀ b ∈ t, ¬ R a b}) :=
    { toFun := fun g i => ⟨g.val i, fun b hb h => g.property b hb ⟨i,h⟩⟩
      invFun := fun g => ⟨fun i => (g i).val, fun b hb ⟨i,h⟩ => (g i).property b hb h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.cast_pow]

open OMA.S_kelly_regular_tournament_hamilton_decomposition

lemma fall (n r : ℕ) : (n.descFactorial (r+1) : ℤ) =
    (n - (r : ℤ)) * n.descFactorial r := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt r n with h|h
  · rw [Nat.cast_sub h]
  simp [Nat.descFactorial_of_lt h]

/-- The first potentially nonzero moment can be evaluated with binomial
coefficients. The vanishing assumptions allow one factor at a time to
be shifted, including when the base is smaller than the shift. -/
lemma normalize {α : Type} (D : Finset α) (w : α → ℤ) (f : α → ℕ)
    (k : ℕ) (lo : ∀ j < k, ∑ t ∈ D, w t * (f t : ℤ)^j = 0) :
    (∑ t ∈ D, w t * (f t : ℤ)^k) =
      (k.factorial : ℤ) * ∑ t ∈ D, w t * ((f t).choose k : ℤ) := by
  have aux (r j : ℕ) (h : r + j ≤ k) :
      (∑ t ∈ D, w t * ((f t).descFactorial r : ℤ) * (f t : ℤ)^j) =
      ∑ t ∈ D, w t * (f t : ℤ)^(r+j) := by
    induction r generalizing j with
    | zero => simp
    | succ r ih =>
      have e (t : α) :
          w t * ((f t).descFactorial (r+1) : ℤ) * (f t : ℤ)^j =
          w t * ((f t).descFactorial r : ℤ) * (f t : ℤ)^(j+1) -
          r * (w t * ((f t).descFactorial r : ℤ) * (f t : ℤ)^j) := by
        rw [fall, pow_succ]; ring
      simp_rw [e]
      rw [sum_sub_distrib, ← mul_sum, ih (j+1) (by omega), ih j (by omega),
        lo (r+j) (by omega), mul_zero, sub_zero, show r+(j+1) = r+1+j by omega]
  have h := aux k 0 (by omega)
  simp only [pow_zero, mul_one, add_zero, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul] at h
  rw [← h, mul_sum]
  exact sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- Exact factorial normalization for minimum-size covers. -/
theorem minimal (A B : Type) [Finite A] (s : Finset B) (R : A → B → Prop)
    (k : ℕ) (lo : ∀ j < k, (Nat.card {g : Fin j → A // ∀ b ∈ s, ∃ i, R (g i) b} : ℤ) = 0) :
    (Nat.card {g : Fin k → A // ∀ b ∈ s, ∃ i, R (g i) b} : ℤ) =
    (k.factorial : ℤ) * ∑ t ∈ s.powerset, (-1 : ℤ)^t.card *
      ((Nat.card {a : A // ∀ b ∈ t, ¬ R a b}).choose k : ℤ) := by
  have h : H1 := moment
  rw [h A B s R k]
  refine normalize s.powerset (fun t => (-1 : ℤ)^t.card)
    (fun t => Nat.card {a : A // ∀ b ∈ t, ¬ R a b}) k ?_
  intro j hj
  exact (h A B s R j).symm.trans (lo j hj)

/-- At the critical exponent in H2 the alternating walk sum is a
factorial times a signed binomial sum over arc deletions. -/
theorem critical {V : Type} [Fintype V] {T : Digraph V} (h : IsRegularTournament T)
    (hn : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    let E := (univ : Finset (V × V)).filter fun b => T.Adj b.1 b.2
    let W := {w : Fin n → V // ∀ i, T.Adj (w i) (w (finRotate n i))}
    let R := fun (w : W) (b : V × V) => ∃ i, (w.val i, w.val (finRotate n i)) = b
    let S := fun (w : W) (x : V) => ∃ i, w.val i = x
    let k := (n-1)/2
    let A := {w : W // ∀ c ∈ (univ : Finset V), S w c}
    (∑ t ∈ E.powerset, (-1 : ℤ)^t.card *
      (∑ u ∈ (univ : Finset V).powerset, (-1 : ℤ)^u.card *
        Nat.card {w : W // (∀ b ∈ t, ¬ R w b) ∧ (∀ x ∈ u, ¬ S w x)})^k) =
    (k.factorial : ℤ) * ∑ t ∈ E.powerset, (-1 : ℤ)^t.card *
      ((Nat.card {w : A // ∀ b ∈ t, ¬ R w.val b}).choose k : ℤ) := by
  intro n E W R S k A
  rw [← double_count moment E univ R S k]
  refine minimal A (V × V) E (fun w => R w.val) k ?_
  intro j hj
  exact (double_count moment E univ R S j).trans (vanishing h hn j hj)

end KellyCover

theorem OMA.solution : OMA.R_kelly_regular_tournament_hamilton_decomposition_R2.H1 := by
  intro A B inst s R k
  simpa only [Nat.card_fin] using KellyCover.tuples A B (Fin k) s R
