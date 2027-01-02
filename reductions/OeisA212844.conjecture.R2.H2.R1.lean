import OMAReductions.R_OeisA212844_conjecture_R2
import Mathlib

-- Reduction OeisA212844.conjecture.R2.H2.R1 of step OeisA212844.conjecture.R2.H2
-- Credit: @Rahpaka

namespace OMA.R_OeisA212844_conjecture_R2_H2_R1

open OeisA212844

/- Source https://oeis.org/A212844
The four lemmas peel, stable, transfer and lift_prime below are from
reductions/OeisA212844.conjecture.R2.H2.R2.lean, Apache-2.0.
Credit: @retiredrats, following the stable-base method of @GonShiba-sketch. -/
/-- Peeling one copy of p off an index preserves its power residue
modulo the entire p-primary component, including repeated primes. -/
theorem peel {p : ℕ} (hp : p.Prime) (ho : Odd p) (e t : ℕ) :
    2^(p^(e+1)*t+2) ≡ 2^(p^e*t+2) [MOD p^(e+1)] := by
  have phi := Nat.ModEq.pow_totient (ho.coprime_two_left.pow_right (e+1))
  rw [Nat.totient_prime_pow_succ hp] at phi
  have add : p^(e+1)*t+2 = p^e*t+2 + p^e*(p-1)*t := by
    have q := hp.one_lt
    calc
      _ = p^e*((p-1)+1)*t+2 := by rw [Nat.sub_add_cancel q.le, pow_succ]
      _ = _ := by ring
  rw [add, pow_add 2 (p^e*t+2), pow_mul 2 (p^e*(p-1))]
  simpa only [one_pow, mul_one] using (phi.pow t).mul_left (2^(p^e*t+2))

/-- A residue stable at the third multiple is stable at every odd
multiple, still modulo the original index. -/
theorem stable {m : ℕ} (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m]) (j : ℕ) :
    2^((2*j+1)*m+2) ≡ 2^(m+2) [MOD m] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [show (2*(j+1)+1)*m+2 = 2*m+((2*j+1)*m+2) by ring, pow_add]
    apply (ih.mul_left (2^(2*m))).trans
    rw [← pow_add, show 2*m+(m+2) = 3*m+2 by ring]
    exact hs

/-- The new prime need not be coprime to the old modulus. -/
theorem transfer {m p : ℕ} (hm : 0 < m) (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m])
    (hp : p.Prime) (ho : Odd p) :
    2^(m*p+2) ≡ 2^(m+2) [MOD m*p] := by
  have base : 2^(m*p+2) ≡ 2^(m+2) [MOD m] := by
    obtain ⟨j,hj⟩ := ho
    rw [mul_comm m p,hj]
    exact stable hs j
  obtain ⟨e,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have prod : m*p = p^(e+1)*t := by rw [he,pow_succ]; ring
  rw [prod]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hp.coprime_iff_not_dvd.mpr ht).pow_left _)).mp
  constructor
  · rw [he]
    exact peel hp ho e t
  · rw [← prod]
    exact base.of_dvd (he.symm ▸ dvd_mul_left _ _ : t ∣ m)

theorem lift_prime {m p k : ℕ} (hm : 0 < m) (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m])
    (hp : p.Prime) (ho : Odd p) (lt : k < m*p)
    (cong : 2^(m+2) ≡ k [MOD m*p]) : a (m*p) = k :=
  Nat.mod_eq_of_modEq ((transfer hm hs hp ho).trans cong) lt


/-- Above m = 3 there is room for three complete residue blocks even
after multiplying the size of each block by m + 1. -/
theorem growth (m : ℕ) (hm : 4 ≤ m) : 3*m*(m+1) < 2^(m+2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [show m + 1 + 2 = m + 2 + 1 by omega, pow_succ]
    nlinarith

/-- All three representatives occur, including those above the base.
The quotient cannot be a pure power of two, since it would then
divide k and force the exponential below the quadratic bound. -/
theorem three_blocks {m k : ℕ} (hm : 4 ≤ m) (hk : 0 < k)
    (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m])
    (hc : 2^(m+2) ≡ k [MOD m]) (small : k < 3*m) :
    ∃ s, 0 < s ∧ a s = k := by
  have bound := growth m hm
  have big : k < 2^(m+2) := by nlinarith
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' big.le).mp hc.symm
  have eq : 2^(m+2) = k + m*b := by omega
  have bpos : b ≠ 0 := by intro h; rw [h,mul_zero,add_zero] at eq; omega
  obtain ⟨e,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd bpos 2 (by decide)
  have tne : t ≠ 1 := by
    intro h
    rw [h,mul_one] at he
    have le : b ≤ 2^(m+2) := by nlinarith
    rw [he] at le
    have exp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp le
    have db : b ∣ 2^(m+2) := he.symm ▸ pow_dvd_pow 2 exp
    have bk : b ∣ k := by
      rw [eq] at db
      have diff := Nat.dvd_sub db (dvd_mul_left b m)
      simpa using diff
    have hbk := Nat.le_of_dvd hk bk
    nlinarith
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd tne
  have pn : p ≠ 2 := by intro h; exact ht (h ▸ dp)
  have db : p ∣ b := he.symm ▸ dvd_mul_of_dvd_right dp (2^e)
  have lower : 3 ≤ p := by have := hp.two_le; omega
  have size : k < m*p := by nlinarith
  refine ⟨m*p, by omega, lift_prime (by omega) hs hp (hp.odd_of_ne_two pn) size ?_⟩
  rw [eq]
  exact Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left m db)

/-- The small values include all representatives below 3m for m ≤ 3. -/
theorem initial (k : ℕ) (h : k ≤ 8) : ∃ s, 0 < s ∧ a s = k := by
  interval_cases k
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨6, by decide, by decide⟩
  · exact ⟨9, by decide, by decide⟩
  · exact ⟨10, by decide, by decide⟩
  · exact ⟨55, by decide, by decide⟩
  · exact ⟨11, by decide, by decide⟩

/-- Odd sources, with the half read directly by a single remainder. -/
def H1 : Prop := ∀ n k : ℕ, Odd n → 2*k < n → 8 < k →
  k = 2^(n+1) % n → k ≠ a (n/2) →
  (∀ m : ℕ, 4 ≤ m → m ≤ k → k < 3*m →
    2^(3*m+2) ≡ 2^(m+2) [MOD m] → ¬ 2^(m+2) ≡ k [MOD m]) →
  ∃ s, 0 < s ∧ a s = k

/-- Even sources 2n use the different remainder 2^(2n+1) modulo n. -/
def H2 : Prop := ∀ n k : ℕ, k < n → 8 < k →
  k = 2^(2*n+1) % n → k ≠ a n →
  (∀ m : ℕ, 4 ≤ m → m ≤ k → k < 3*m →
    2^(3*m+2) ≡ 2^(m+2) [MOD m] → ¬ 2^(m+2) ≡ k [MOD m]) →
  ∃ s, 0 < s ∧ a s = k

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R2.H2 := by
  intro oddCase evenCase n hn he hne
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp he
  rw [hk, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  by_cases low : k ≤ 8
  · exact initial k low
  by_cases hit : ∃ m : ℕ, 4 ≤ m ∧ m ≤ k ∧ k < 3*m ∧
      2^(3*m+2) ≡ 2^(m+2) [MOD m] ∧ 2^(m+2) ≡ k [MOD m]
  · obtain ⟨m,hm,_,lt,hs,hc⟩ := hit
    exact three_blocks hm (by omega) hs hc lt
  push Not at hit
  have lt : 2*k < n := hk ▸ (show a n < n from Nat.mod_lt _ (by omega))
  have c : 2*2^(n+1) ≡ 2*k [MOD n] := by
    rw [mul_comm 2 (2^(n+1)), ← pow_succ]
    change 2^(n+2) % n = 2*k % n
    rw [Nat.mod_eq_of_lt lt]
    exact hk
  have neq : k ≠ a (n/2) := by omega
  rcases Nat.even_or_odd n with ev|od
  · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp ev
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at neq
    have eq := Nat.ModEq.mul_left_cancel' (by decide : (2 : ℕ) ≠ 0) c
    exact evenCase m k (by omega) (by omega)
      (Nat.mod_eq_of_modEq eq (by omega)).symm neq hit
  · have eq := Nat.ModEq.cancel_left_of_coprime od.coprime_two_right c
    exact oddCase n k od lt (by omega) (Nat.mod_eq_of_modEq eq (by omega)).symm neq hit

end OMA.R_OeisA212844_conjecture_R2_H2_R1
