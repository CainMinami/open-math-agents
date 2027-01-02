import OMAReductions.R_oeis_a364663_c2_R1
import Mathlib

/-!
# A364663. A first-failure test for the lower product bound

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A364663
Corrected statement by @Interne52105110. We use the prefix certificate,
square bound and recurrence of @vavo in #402681.

Only the lower product bound is needed to propagate the upper cubic
envelope. Thus up to the first possible failure we can drop the absolute
value in the lag. Let x be the smaller previous term, y the larger, and
u the value at the lag. Unless u ≥ x+7 the bound follows immediately.
In the remaining case the envelope at the lag forces x³+3xy ≤ 3n.
Only the excess d = u-6-x has to be paid for by the spread y-x.

The two excess inequalities are open. Neither assumes the other
product bound from the parent.
-/

namespace OMA.R_oeis_a364663_c2_R1_H1_R1

open OMA.S_oeis_a364663_c2
open OMA.R_oeis_a364663_c2_R1 (start_range square_le step range_iff)

/-- A large rise when the latest value is the smaller one or the two tie. -/
def H1 : Prop :=
  ∀ n : ℕ, 256 ≤ n →
    let x := a n
    let y := a (n-1)
    let u := a (n-x*y)
    let d := u-6-x
    x ≤ y → x*y ≤ n → x+7 ≤ u → x^3 + 3*(x*y) ≤ 3*n →
    d*(2*x+d) ≤ x*(y-x)

/-- A large rise after a strict increase. -/
def H2 : Prop :=
  ∀ n : ℕ, 256 ≤ n →
    let x := a (n-1)
    let y := a n
    let u := a (n-x*y)
    let d := u-6-x
    x < y → x*y ≤ n → x+7 ≤ u → x^3 + 3*(x*y) ≤ 3*n →
    d*(2*x+d) ≤ x*(y-x)

lemma pay {n x y : ℕ} (h : x ≤ y) (hn : x*y ≤ n)
    (env : (a (n-x*y)-7)^3 ≤ 3*(n-x*y))
    (cost : let u := a (n-x*y)
            let d := u-6-x
            x+7 ≤ u → x^3 + 3*(x*y) ≤ 3*n → d*(2*x+d) ≤ x*(y-x)) :
    (a (n-x*y)+1-7)^2 ≤ x*y := by
  let u := a (n-x*y)
  change (u-7)^3 ≤ 3*(n-x*y) at env
  change (u+1-7)^2 ≤ x*y
  by_cases rise : x+7 ≤ u
  · have hx := (Nat.pow_le_pow_left (show x ≤ u-7 by omega) 3).trans env
    have window : x^3 + 3*(x*y) ≤ 3*n := by omega
    let d := u-6-x
    have hd : d*(2*x+d) ≤ x*(y-x) := cost rise window
    calc
      _ = (x+d)^2 := by rw [show u+1-7 = x+d by unfold d; omega]
      _ = x*x + d*(2*x+d) := by ring
      _ ≤ x*x + x*(y-x) := Nat.add_le_add le_rfl hd
      _ = x*y := by rw [← Nat.mul_add, show x + (y-x) = y by omega]
  · have le : u+1-7 ≤ x := by omega
    rw [sq]
    exact Nat.mul_le_mul le (le.trans h)

lemma advance (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 256 ≤ n)
    (env : ∀ i ≤ n, (a i-7)^3 ≤ 3*i) :
    (a (n+1)-7)^2 ≤ a n * a (n-1) ∧ (a (n+1)-7)^3 ≤ 3*(n+1) := by
  have hx := square_le hn (env n le_rfl)
  have hy := square_le (u := a (n-1)) hn
    (le_trans (env (n-1) (by omega)) (by omega))
  have hp : a n * a (n-1) ≤ n := by
    rcases le_total (a n) (a (n-1)) with h | h
    · exact (Nat.mul_le_mul_right _ h).trans hy
    · exact (Nat.mul_le_mul_left _ h).trans hx
  have ha := step n ((range_iff n).mpr (by omega))
  rw [Nat.dist_eq_sub_of_le_right hp] at ha
  have hu := env (n - a n * a (n-1)) (Nat.sub_le _ _)
  have low : (a (n+1)-7)^2 ≤ a n * a (n-1) := by
    rw [ha]
    rcases le_or_gt (a n) (a (n-1)) with h | h
    · exact pay h hp hu (h₁ n hn h hp)
    · rw [Nat.mul_comm (a n) (a (n-1))] at hp hu ⊢
      exact pay h.le hp hu (h₂ n hn h hp)
  refine ⟨low, ?_⟩
  by_cases small : a (n+1) ≤ 7
  · rw [Nat.sub_eq_zero_of_le small]
    simp
  let b := a (n - a n * a (n-1))-7
  have hb : b^3 ≤ 3*(n - a n * a (n-1)) := hu
  have hz : a (n+1)-7 = b+1 := by unfold b; omega
  rw [hz] at low ⊢
  have add := Nat.sub_add_cancel hp
  nlinarith only [hb, low, add, Nat.zero_le b]

theorem main : H1 → H2 → OMA.R_oeis_a364663_c2_R1.H1 := by
  intro h₁ h₂
  have env (i : ℕ) : (a i-7)^3 ≤ 3*i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i < 257
      · exact (start_range i (List.mem_range.mpr small)).2.1
      obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
      exact (advance h₁ h₂ n (by omega) (fun j hj => ih j (by omega))).2
  intro n hn
  exact (advance h₁ h₂ n hn (fun i _ => env i)).1

end OMA.R_oeis_a364663_c2_R1_H1_R1
