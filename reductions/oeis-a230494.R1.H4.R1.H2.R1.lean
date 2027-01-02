import OMAReductions.R_oeis_a230494_R1_H4_R1
import Mathlib

/-!
Group n by its largest square at most n. For each group, a single
bitmap w records certified y values. Shifts of w by the differences
of squares test a whole interval of remainders at once.
It suffices to sieve 2y² - 1 by divisors congruent to 1 or 7 modulo 8.
The final hypothesis asks for the finite covering certificates.
-/

namespace OMA.R_oeis_a230494_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ y : ℕ, 2 ≤ y → ((2*y^2-1).Prime ↔ ∀ d : ℕ, 7 ≤ d → d^2 < 2*y^2 → d%8 = 1 ∨ d%8 = 7 → (2*(y%d)^2)%d ≠ 1)

def H2 : Prop :=
  ∀ k r s w : ℕ, ∀ l : List ℕ, r < s → (∀ x ∈ l, 0 < x ∧ x ≤ k) →
    ((l.foldr (fun x a => (w >>> (k^2-x^2)) ||| a) 0) &&& (2^s-1)) = 2^s-1 →
    ∃ x y : ℕ, 0 < x ∧ x^2+y=k^2+r ∧ w.testBit y = true

def H3 : Prop :=
  ∀ k : ℕ, 100 ≤ k → k ≤ 31622 →
    ∃ w : ℕ, ∃ l : List ℕ, (∀ x ∈ l, 0 < x ∧ x ≤ k) ∧
      (∀ y : ℕ, w.testBit y = true → 2 ≤ y ∧ (∀ d : ℕ, 7 ≤ d → d^2 < 2*y^2 → d%8 = 1 ∨ d%8 = 7 → (2*(y%d)^2)%d ≠ 1)) ∧
      (let s := min (2*k+1) (10^9+1-k^2)
       ((l.foldr (fun x a => (w >>> (k^2-x^2)) ||| a) 0) &&& (2^s-1)) = 2^s-1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230494_R1_H4_R1.H2 := by
  intro h1 h2 h3 n hn hN _ _ _
  let k := Nat.sqrt n
  have hl : 100 ≤ k := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have hu : k ≤ 31622 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num at hN ⊢; omega))
  have hbase : k^2 ≤ n := Nat.sqrt_le' n
  have htop : n < k^2 + (2*k+1) := by
    have h := Nat.lt_succ_sqrt' n
    change n < (k+1)^2 at h
    nlinarith
  obtain ⟨w,l,hx,hw,hmask⟩ := h3 k hl hu
  let s := min (2*k+1) (10^9+1-k^2)
  have hr : n-k^2 < s := by unfold s; omega
  obtain ⟨x,y,hxp,he,hb'⟩ := h2 k _ s w l hr hx hmask
  obtain ⟨hy,hd⟩ := hw y hb'
  exact ⟨x,y,hxp,by omega,by omega,(h1 y hy).mpr hd⟩

end OMA.R_oeis_a230494_R1_H4_R1_H2_R1
