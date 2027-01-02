import OMAReductions.R_oeis_a136967_R1_H1_R1_H2_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A136967 (conjecture of Robert Israel)
-- Uses the column and prefix lemmas from the parent reductions.

/-
Start with one of four suffixes, and grow it from right to left.
If t is the next place, r the current suffix, and x the new digit,
the square column is (r² / t + 2x) mod 10 because r ends in 1.
For each carry there are only one or two choices for x. Thus the
search between the fixed ends is a binary tree, with no remaining
digit tests except on the quotient of the square above the suffix.
-/

namespace OMA.R_oeis_a136967_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a136967
open OMA.R_oeis_a136967_R1 (test_digits)
open OMA.R_oeis_a136967_R1_H1_R1_H2_R1 (last_digit drop_digits)

theorem column (k t : ℕ) (ht : 0 < t) (hd : 10 ∣ t) (hk : k % 10 = 1) :
    k^2 / t % 10 = ((k%t)^2 / t % 10 + 2 * (k/t % 10)) % 10 := by
  let r := k%t
  let q := k/t
  have hr : r % 10 = 1 := (Nat.mod_mod_of_dvd k hd).trans hk
  have h : k^2 = r^2 + t * (r * (2*q) + t * q^2) := by
    calc
      _ = (r + t*q)^2 := congrArg (fun z : ℕ => z^2) (Nat.mod_add_div k t).symm
      _ = _ := by ring
  have hp : (r * (2*q) + t * q^2) % 10 = (2 * (q%10)) % 10 := by
    rw [Nat.add_mod, Nat.mul_mod r, hr, Nat.mul_mod t, Nat.mod_eq_zero_of_dvd hd]
    simp
  rw [h, Nat.add_mul_div_left _ _ ht, Nat.add_mod, hp]
  change _ = (r^2 / t % 10 + 2 * (q%10)) % 10
  omega

set_option maxRecDepth 8000 in
theorem choices :
  let digit := fun (c : ℕ) (b : Bool) =>
    if c = 0 ∨ c = 9 then (if b then 2 else 1)
    else if c ≤ 2 then 1
    else if c ≤ 4 then 4
    else if c ≤ 6 then (if b then 4 else 3)
    else (if b then 3 else 2)
  ∀ c : Fin 10, (∀ b : Bool, let x := digit c.val b
      let y := (c.val + 2*x) % 10
      1 ≤ x ∧ x ≤ 4 ∧ 1 ≤ y ∧ y ≤ 4) ∧
    ∀ x : Fin 4,
    let y := (c.val + 2 * (x.val+1)) % 10
    1 ≤ y → y ≤ 4 → ∃ b : Bool, x.val+1 = digit c.val b := by
  decide +kernel

/-- Exclude a valid upper square after adjoining the prefix 111411. -/
def H1 : Prop :=
  let digit := fun (c : ℕ) (b : Bool) =>
    if c = 0 ∨ c = 9 then (if b then 2 else 1)
    else if c ≤ 2 then 1
    else if c ≤ 4 then 4
    else if c ≤ 6 then (if b then 4 else 3)
    else (if b then 3 else 2)
  let step := fun (b : Bool) (p : ℕ × ℕ) =>
    (p.1 * 10, p.2 + p.1 * digit (p.2^2 / p.1 % 10) b)
  ∀ s : ℕ, (s = 32421 ∨ s = 42421 ∨ s = 13421 ∨ s = 23421) →
    ∀ w : List Bool, let p := w.foldr step (100000, s)
    ¬ UsesDigits ((p.2 + p.1 * 111411)^2 / p.1)

/-- Exclude a valid upper square after adjoining the prefix 111414. -/
def H2 : Prop :=
  let digit := fun (c : ℕ) (b : Bool) =>
    if c = 0 ∨ c = 9 then (if b then 2 else 1)
    else if c ≤ 2 then 1
    else if c ≤ 4 then 4
    else if c ≤ 6 then (if b then 4 else 3)
    else (if b then 3 else 2)
  let step := fun (b : Bool) (p : ℕ × ℕ) =>
    (p.1 * 10, p.2 + p.1 * digit (p.2^2 / p.1 % 10) b)
  ∀ s : ℕ, (s = 32421 ∨ s = 42421 ∨ s = 13421 ∨ s = 23421) →
    ∀ w : List Bool, let p := w.foldr step (100000, s)
    ¬ UsesDigits ((p.2 + p.1 * 111414)^2 / p.1)

theorem main : H1 → H2 → OMA.R_oeis_a136967_R1_H1_R1_H2_R1.H1 := by
  intro left right k d front tail hk hs
  have hd : 5 ≤ d := by
    by_contra! h
    have candidates : k = 1114113421 ∨ k = 1114142421 := by
      interval_cases d <;> norm_num at front <;> omega
    have test := (test_digits _).mp hs
    rcases candidates with rfl|rfl <;> revert test <;> decide +kernel
  let digit := fun (c : ℕ) (b : Bool) =>
    if c = 0 ∨ c = 9 then (if b then 2 else 1)
    else if c ≤ 2 then 1
    else if c ≤ 4 then 4
    else if c ≤ 6 then (if b then 4 else 3)
    else (if b then 3 else 2)
  let step := fun (b : Bool) (p : ℕ × ℕ) =>
    (p.1 * 10, p.2 + p.1 * digit (p.2^2 / p.1 % 10) b)
  have one : k%10 = 1 := by omega
  have large : 10^d ≤ k := by
    by_contra! h
    rw [Nat.div_eq_of_lt h] at front
    omega
  have build (j : ℕ) (base : 5 ≤ j) (endpt : j ≤ d) :
      ∃ w : List Bool, w.foldr step (100000,k%100000) = (10^j,k%10^j) := by
    induction j, base using Nat.le_induction with
    | base => exact ⟨[],rfl⟩
    | succ j hj ih =>
      obtain ⟨w,hw⟩ := ih (by omega)
      have ht : 0 < 10^j := by positivity
      have div : 10 ∣ 10^j := dvd_pow_self _ (by omega)
      have l : 10^j ≤ k := (Nat.pow_le_pow_right (by decide : 0 < 10)
        (show j ≤ d by omega)).trans large
      have l' : 10^j ≤ k^2 := l.trans (Nat.le_self_pow (by decide) k)
      obtain ⟨x,hx⟩ := last_digit (Nat.div_pos l ht) (drop_digits k j hk)
      obtain ⟨y,hy⟩ := last_digit (Nat.div_pos l' ht) (drop_digits (k^2) j hs)
      rw [column k _ ht div one, hx] at hy
      let c : Fin 10 := ⟨(k%10^j)^2 / 10^j % 10, Nat.mod_lt _ (by decide)⟩
      change (c.val + 2 * (x.val+1)) % 10 = y.val+1 at hy
      obtain ⟨b,hb⟩ := (choices c).2 x (by omega) (by omega)
      have next : k / 10^j % 10 = digit c.val b := hx.trans hb
      refine ⟨b :: w, ?_⟩
      rw [List.foldr_cons, hw, pow_succ, Nat.mod_mul, next]
  obtain ⟨w,hw⟩ := build d hd le_rfl
  have top := drop_digits _ d hs
  rcases front with h|h
  · have bad := left _ tail w
    dsimp only at bad
    rw [hw] at bad
    have eq := Nat.mod_add_div k (10^d)
    rw [h] at eq
    exact bad (by simpa only [eq] using top)
  · have bad := right _ tail w
    dsimp only at bad
    rw [hw] at bad
    have eq := Nat.mod_add_div k (10^d)
    rw [h] at eq
    exact bad (by simpa only [eq] using top)

end OMA.R_oeis_a136967_R1_H1_R1_H2_R1_H1_R1
