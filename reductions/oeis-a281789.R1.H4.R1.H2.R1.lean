import OMAReductions.R_oeis_a281789_R1_H4_R1

/-!
Write x = 3u² and m = x−1. Omitting m would make minus one a square
modulo m, which is 3 modulo 4. With m present the remaining divisor
s is smaller than 5u² and 8s must be a square modulo m.
-/

namespace OMA.R_oeis_a281789_R1_H4_R1_H2_R1

open OMA.S_oeis_a281789

def H1 : Prop :=
  ∀ v : ℕ, 0 < v →
    let u := 10*v
    let x := 3*u^2
    ∀ k r : ℕ, k ∣ (x^3+1)*(x^2+x+1) →
      k*(k^2+3*r^2)+4 ≠ 4*(x^2)^3

def H2 : Prop :=
  ∀ u : ℕ, 10 ≤ u →
    let x := 3*u^2
    let m := x-1
    ∀ s r : ℕ, s*((m*s)^2+3*r^2) = 4*((x^3+1)*(x^2+x+1)) →
      s < 5*u^2 ∧ IsSquare (8*(s:ZMod m))

def H3 : Prop :=
  ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u := 10*v
    let x := 3*u^2
    let m := x-1
    let B := (x^3+1)*(x^2+x+1)
    ∀ s : ℕ, s ∣ B → 1 < Nat.gcd s (x^2+x+1) → s < 5*u^2 →
      IsSquare (8*(s:ZMod m)) → (m*s)^2 ≤ 4*(B/s) →
      ¬ IsSquare (3*(4*(B/s)-(m*s)^2))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281789_R1_H4_R1.H2 := by
  intro noOmit sieve exclude v hv term u a b c d e _ hb hc hd he ha h1 _ k _ _ _ _ _ r _ eq
  have hu : 10 ≤ u := by unfold u; omega
  let x := 3*u^2
  let m := x-1
  let B := (x^3+1)*(x^2+x+1)
  let s := b*c*d*e
  have hs : s ∣ B := by
    have h : B = (3*u^2+1)*(3*u^2+1-3*u)*(3*u^2+1+3*u)*(9*u^4+3*u^2+1) := by
      have hsub : 3*u ≤ 3*u^2+1 := by nlinarith
      unfold B x
      zify [hsub]
      ring
    rw [h]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hb hc) hd) he
  have hg : 1 < Nat.gcd s (x^2+x+1) := by
    have dv : e ∣ x^2+x+1 := by rw [show x^2 = 9*u^4 by unfold x; ring]; exact he
    have h := Nat.dvd_gcd (show e ∣ s from dvd_mul_left _ _) dv
    exact lt_of_lt_of_le h1 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right s (by positivity)) h)
  rw [show 9*u^4 = x^2 by unfold x; ring] at eq
  have hkm : k = a*s := by unfold k s; ring
  have hp : 0 < s := Nat.pos_of_dvd_of_pos hs (by unfold B; positivity)
  rcases ha with h | h
  · rw [hkm,h,one_mul] at eq
    exact noOmit v hv s r hs eq
  have ha' : a = m := by unfold m x; omega
  rw [hkm,ha'] at eq
  have hx : m+1 = x := by
    unfold m x
    have : 1 ≤ 3*u^2 := by nlinarith
    omega
  have hm : 0 < m := by unfold x at hx; nlinarith
  have hn : s*((m*s)^2+3*r^2) = 4*B := by
    apply Nat.eq_of_mul_eq_mul_left hm
    have hB : m*B+1 = (x^2)^3 := by unfold B; rw [← hx]; ring
    nlinarith only [eq,hB]
  obtain ⟨small,loc⟩ := sieve u hu s r hn
  have q : (m*s)^2+3*r^2 = 4*(B/s) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    nlinarith only [hn,Nat.mul_div_cancel' hs]
  have hl : (m*s)^2 ≤ 4*(B/s) := by omega
  apply exclude v hv term s hs hg small loc hl
  change IsSquare (3*(4*(B/s)-(m*s)^2))
  rw [← q, Nat.add_sub_cancel_left]
  exact ⟨3*r, by ring⟩

end OMA.R_oeis_a281789_R1_H4_R1_H2_R1
