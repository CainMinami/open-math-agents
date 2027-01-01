import OMAReductions.R_oeis_a220167_R1
import Mathlib

/-!
# A220167. Propagate the rooted map identity from a linear recurrence

Source: https://oeis.org/A220167 (Stuart E. Anderson).
Credit: @ckpxgfnksd-max. Statement by @Alienchisel, map model and
central_ratio by @MonMothma1ABY in https://github.com/lefttosolve2/open-math-agents/pull/425510.

The generating function recorded by Gheorghe Coserea in OEIS A000287
suggests using three neighboring counts instead of a central binomial
coefficient. The recurrence below concerns the actual quotient of dart
permutations, with n+1 edges. We do not assume an identification of
these quotients with any tabulated sequence.

After shifting by the alternating term, the recurrence is homogeneous.
The left side of the binomial identity then has the same consecutive
ratio in cross-multiplied form as the central binomial coefficients.
-/

namespace OMA.R_oeis_a220167_R1_H1_R1

open scoped Classical

private lemma propagate (m : ℕ → ℕ) (init : m 4 = 0 ∧ m 5 = 1)
    (step : ∀ n : ℕ, 4 ≤ n →
    2*((n:ℝ)+2) * (m (n+2) : ℝ) + (8-7*(n:ℝ)) * (m (n+1) : ℝ) +
      10*((n:ℝ)-2)*(-1:ℝ)^n = (4*(n:ℝ)+6) * (m n : ℝ)) :
    let b (n : ℕ) := (m n : ℝ) + 2 * (-1:ℝ)^n
    ∀ n : ℕ, 4 ≤ n →
      (54*((n:ℝ)+1)^2 - 90*(n+1) + 32)*b (n+1) +
        (27*((n:ℝ)+1)^2 + 9*(n+1) - 2)*b n = 2*((n+1).centralBinom : ℝ) := by
  intro b n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have c : Nat.centralBinom 5 = 252 := by decide
    norm_num [b, init.1, init.2, c]
  | succ n hn ih =>
    have shifted : 2*((n:ℝ)+2)*b (n+2) + (8-7*(n:ℝ))*b (n+1) =
        (4*(n:ℝ)+6)*b n := by
      simp only [b, pow_add, pow_one]
      linear_combination step n hn
    have ratio := OMA.R_oeis_a220167_R1.central_ratio (n+1)
    push_cast at ratio ⊢
    apply mul_left_cancel₀ (show (n:ℝ)+1+1 ≠ 0 by positivity)
    linear_combination (4*((n:ℝ)+1)+2)*ih +
      (27*((n:ℝ)+1)^2 + 9*(n+1) - 2)*shifted - 2*ratio

/-- The quotient counts with five and six edges. -/
def H1 : Prop :=
  let D (n : ℕ) := Bool × Fin (n+1)
  let a (n : ℕ) : Equiv.Perm (D n) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
  let M (n : ℕ) :=
    let e := a n
    let R := (false, (0 : Fin (n+1)))
    let P := {p : Equiv.Perm (D n) //
      let q := p * e
      let V := p.SameCycle
      let F := q.SameCycle
      (∀ s : D n → Prop, s R → (∀ i, s i → s (p i) ∧ s (e i)) → ∀ i, s i) ∧
      Nat.card (Quot V) + Nat.card (Quot F) = n+3 ∧
      (∀ i, p (p i) ≠ i ∧ q (q i) ≠ i) ∧
      (∀ i j, V i j → F i j → i = j) ∧
      ∀ i j k l, V i j → F j k → V k l → F l i → i ≠ j → j ≠ k → e i = k ∨ e j = l}
    Quot (fun p q : P => ∃ g : Equiv.Perm (D n), g R = R ∧ g*e = e*g ∧ g*p.val = q.val*g)
  Nat.card (M 4) = 0 ∧ Nat.card (M 5) = 1

/-- A three-term relation with coefficients linear in the index. -/
def H2 : Prop :=
  let D (n : ℕ) := Bool × Fin (n+1)
  let a (n : ℕ) : Equiv.Perm (D n) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
  let M (n : ℕ) :=
    let e := a n
    let R := (false, (0 : Fin (n+1)))
    let P := {p : Equiv.Perm (D n) //
      let q := p * e
      let V := p.SameCycle
      let F := q.SameCycle
      (∀ s : D n → Prop, s R → (∀ i, s i → s (p i) ∧ s (e i)) → ∀ i, s i) ∧
      Nat.card (Quot V) + Nat.card (Quot F) = n+3 ∧
      (∀ i, p (p i) ≠ i ∧ q (q i) ≠ i) ∧
      (∀ i j, V i j → F i j → i = j) ∧
      ∀ i j k l, V i j → F j k → V k l → F l i → i ≠ j → j ≠ k → e i = k ∨ e j = l}
    Quot (fun p q : P => ∃ g : Equiv.Perm (D n), g R = R ∧ g*e = e*g ∧ g*p.val = q.val*g)
  let m := fun n => Nat.card (M n)
  ∀ n : ℕ, 4 ≤ n →
    2*((n:ℝ)+2) * (m (n+2) : ℝ) + (8-7*(n:ℝ)) * (m (n+1) : ℝ) +
      10*((n:ℝ)-2)*(-1:ℝ)^n = (4*(n:ℝ)+6) * (m n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a220167_R1.H1 := by
  intro init step
  let D (n : ℕ) := Bool × Fin (n+1)
  let a (n : ℕ) : Equiv.Perm (D n) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
  let M (n : ℕ) :=
    let e := a n
    let R := (false, (0 : Fin (n+1)))
    let P := {p : Equiv.Perm (D n) //
      let q := p * e
      let V := p.SameCycle
      let F := q.SameCycle
      (∀ s : D n → Prop, s R → (∀ i, s i → s (p i) ∧ s (e i)) → ∀ i, s i) ∧
      Nat.card (Quot V) + Nat.card (Quot F) = n+3 ∧
      (∀ i, p (p i) ≠ i ∧ q (q i) ≠ i) ∧
      (∀ i j, V i j → F i j → i = j) ∧
      ∀ i j k l, V i j → F j k → V k l → F l i → i ≠ j → j ≠ k → e i = k ∨ e j = l}
    Quot (fun p q : P => ∃ g : Equiv.Perm (D n), g R = R ∧ g*e = e*g ∧ g*p.val = q.val*g)
  exact propagate (fun n => Nat.card (M n)) init step

end OMA.R_oeis_a220167_R1_H1_R1
