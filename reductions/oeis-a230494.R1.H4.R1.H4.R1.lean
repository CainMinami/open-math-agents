import OMAReductions.R_oeis_a230494_R1_H4_R1
import Mathlib

/-!
Group n by its largest triangular number at most n. For each group, a single
bitmap w records certified y values. Shifts of w by the differences
of triangular numbers test a whole interval of remainders at once.
It suffices to sieve 2y² - 1 by primes congruent to 1 or 7 modulo 8.
A single root t supplies both forbidden residue classes t and -t.
The final hypothesis asks for the finite covering certificates.
-/

namespace OMA.R_oeis_a230494_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ y : ℕ, 2 ≤ y → (∀ d : ℕ, d.Prime → 7 ≤ d → d^2 < 2*y^2 → d%8 = 1 ∨ d%8 = 7 →
        ∃ t : ℕ, 1 ≤ t ∧ d ∣ 2*t^2-1 ∧ y%d ≠ t%d ∧ (y+t)%d ≠ 0) → (2*y^2-1).Prime

def H2 : Prop :=
  ∀ k r s w : ℕ, ∀ l : List ℕ, r < s → (∀ x ∈ l, 0 < x ∧ x ≤ k) →
    ((l.foldr (fun x a => (w >>> ((k*(k+1)/2)-(x*(x+1)/2))) ||| a) 0) &&& (2^s-1)) = 2^s-1 →
    ∃ x y : ℕ, 0 < x ∧ (x*(x+1)/2)+y=(k*(k+1)/2)+r ∧ w.testBit y = true

def H3 : Prop :=
  ∀ k : ℕ, 140 ≤ k → k ≤ 44720 →
    ∃ w : ℕ, ∃ l : List ℕ, (∀ x ∈ l, 0 < x ∧ x ≤ k) ∧
      (∀ y : ℕ, w.testBit y = true → 2 ≤ y ∧ (∀ d : ℕ, d.Prime → 7 ≤ d → d^2 < 2*y^2 → d%8 = 1 ∨ d%8 = 7 →
        ∃ t : ℕ, 1 ≤ t ∧ d ∣ 2*t^2-1 ∧ y%d ≠ t%d ∧ (y+t)%d ≠ 0)) ∧
      (let s := min (k+1) (10^9+1-(k*(k+1)/2))
       ((l.foldr (fun x a => (w >>> ((k*(k+1)/2)-(x*(x+1)/2))) ||| a) 0) &&& (2^s-1)) = 2^s-1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230494_R1_H4_R1.H4 := by
  intro h1 h2 h3 n hn hN _ _
  let k := (Nat.sqrt (8*n+1)-1)/2
  have hlow := Nat.sqrt_le' (8*n+1)
  have hhigh := Nat.lt_succ_sqrt' (8*n+1)
  have ha : 2*k+1 ≤ Nat.sqrt (8*n+1) := by
    have : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt'.mpr (by norm_num)
    unfold k
    omega
  have hb : Nat.sqrt (8*n+1)+1 ≤ 2*k+3 := by unfold k; omega
  have h₁ := Nat.pow_le_pow_left ha 2
  have h₂ := Nat.pow_le_pow_left hb 2
  have hk : k*(k+1) ≤ 2*n := by nlinarith
  have hk' : 2*n < (k+1)*(k+2) := by nlinarith
  have hl : 140 ≤ k := by by_contra! h; nlinarith
  have hu : k ≤ 44720 := by by_contra! h; nlinarith
  have hbase : k*(k+1)/2 ≤ n := by omega
  have htop : n < k*(k+1)/2+(k+1) := by
    have : 2*n < k*(k+1)+2*(k+1) := by nlinarith
    have he : 2 ∣ k*(k+1) := by
      rcases Nat.even_or_odd k with h|h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · exact dvd_mul_of_dvd_right (by obtain ⟨j,hj⟩ := h; omega) _
    omega
  obtain ⟨w,l,hx,hw,hmask⟩ := h3 k hl hu
  let s := min (k+1) (10^9+1-(k*(k+1)/2))
  have hr : n-(k*(k+1)/2) < s := by unfold s; omega
  obtain ⟨x,y,hxp,he,hb'⟩ := h2 k _ s w l hr hx hmask
  obtain ⟨hy,hd⟩ := hw y hb'
  exact ⟨x,y,hxp,by omega,by omega,h1 y hy hd⟩

end OMA.R_oeis_a230494_R1_H4_R1_H4_R1
