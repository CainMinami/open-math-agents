import OMAReductions.R_oeis_a278919_R1_H2_R1

/-!
# Separating squares from twice squares by the parity of sigma

For k at least five the totient on the left is even. Thus the
odd part of k-1 is a square. When the exponent of two is odd the
divisor sum is also divisible by three. No prime divisor of k-2
can then be one modulo three. This leaves two bounds for the
cofactor along the indicated quadratic sequences.
-/
namespace OMA.R_oeis_a278919_R1_H2_R1_H1_R1
open OMA.S_oeis_a278919

def H1 : Prop := ∀ n : ℕ, Odd (sigma n) →
  ∃ e u : ℕ, Odd u ∧ n = 2^e * u^2

def H2 : Prop := ∀ e u : ℕ, Odd e → Odd u →
  (2^e*u^2-1).totient ∣ sigma (2^e*u^2)+1 →
  ∀ l ∈ (2^e*u^2-1).primeFactors, l % 3 ≠ 1

def H3 : Prop := ∃ R : ℕ, ∀ v : ℕ, 4 ≤ v^2 →
  (v^2-1).totient ∣ sigma (v^2)+1 →
  ∃ a p e : ℕ, 0 < a ∧ p.Prime ∧ a.Coprime p ∧ sigma a < p ∧
    v^2 = a*p^e ∧ a.divisors.card ≤ R

def H4 : Prop := ∃ R : ℕ, ∀ v : ℕ, 4 ≤ 2*v^2 →
  (2*v^2-1).totient ∣ sigma (2*v^2)+1 →
  (∀ l ∈ (2*v^2-1).primeFactors, l % 3 ≠ 1) →
  ∃ a p e : ℕ, 0 < a ∧ p.Prime ∧ a.Coprime p ∧ sigma a < p ∧
    2*v^2 = a*p^e ∧ a.divisors.card ≤ R

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a278919_R1_H2_R1.H1 := by
  rintro h₁ h₂ ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 2 (max A B),?_⟩
  rintro k ⟨hk,hd⟩
  by_cases h : k ≤ 4
  · have hsmall : k = 3 ∨ k = 4 := by omega
    rcases hsmall with rfl | rfl
    · exact ⟨2,5,0,by decide,by decide,by decide,by decide,by decide,
        (by decide : (2:ℕ).divisors.card ≤ 2).trans (le_max_left _ _)⟩
    · exact ⟨3,5,0,by decide,by decide,by decide,by decide,by decide,
        (by decide : (3:ℕ).divisors.card ≤ 2).trans (le_max_left _ _)⟩
  have ho : Odd (sigma (k-1)) := by
    have := dvd_trans (even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < k-2))) hd
    rw [Nat.odd_iff]
    omega
  obtain ⟨e,u,hu,he⟩ := h₁ (k-1) ho
  rw [show k-2=k-1-1 by omega,he] at hd
  rcases Nat.even_or_odd e with he' | he'
  · obtain ⟨j,hj⟩ := he'
    let v := 2^j*u
    have hv : 2^e*u^2 = v^2 := by unfold v; rw [hj,pow_add]; ring
    rw [hv] at hd he
    obtain ⟨a,p,b,ha,hp,hc,hs,eq,hb⟩ := hA v (by omega) hd
    exact ⟨a,p,b,ha,hp,hc,hs,he.trans eq,by omega⟩
  · have hres := h₂ e u he' hu hd
    obtain ⟨j,hj⟩ := he'
    let v := 2^j*u
    have hv : 2^e*u^2 = 2*v^2 := by unfold v; rw [hj,pow_succ,two_mul,pow_add]; ring
    rw [hv] at hd he hres
    obtain ⟨a,p,b,ha,hp,hc,hs,eq,hb⟩ := hB v (by omega) hd hres
    exact ⟨a,p,b,ha,hp,hc,hs,he.trans eq,by omega⟩

end OMA.R_oeis_a278919_R1_H2_R1_H1_R1
