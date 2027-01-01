import OMAReductions.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Both types of composite collision imply a single strict bound on the
cototient at the larger endpoint. For odd nonsquares this improves the
square bound by a factor of four up to an additive unit in the base.
The remaining prime pair condition uses only the proper divisors of
the smaller endpoint and a parity and square test on the larger.
The elementary minimum and prime pair lemmas are from A054906.R2
by @rongou.
-/

namespace OMA.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a054906

/-- Strict comparison via the divisor sum of the totient. -/
def H1 : Prop := ∀ x : ℕ, 1 < x → ¬ x.Prime →
    x - x.totient < ∑ d ∈ x.properDivisors, d

/-- Three lower bounds for the cototient of a composite. -/
def H2 : Prop := ∀ y : ℕ, 27 < y → ¬ y.Prime →
    let t := y-y.totient
    (Even y → y ≤ 2*t) ∧ (IsSquare y → y ≤ t^2) ∧
    (¬ IsSquare y → 4*y ≤ (t+1)^2)

/-- A prime pair is needed only when the start passes the indicated
size test. No divisor sum or totient of the large endpoint is needed. -/
def H3 : Prop := ∀ n x : ℕ, 2408 < n → 1 < x → ¬ x.Prime → ¬ (x+2*n).Prime →
    let s := ∑ d ∈ x.properDivisors, d
    let y := x+2*n
    ((Even y ∧ y < 2*s) ∨
      (Odd y ∧ (4*y ≤ s^2 ∨ (IsSquare y ∧ y < s^2)))) →
    ∃ p < x, p.Prime ∧ (p+2*n).Prime

theorem sigma_eq_sum_add (x : ℕ) :
    ArithmeticFunction.sigma 1 x = (∑ d ∈ x.properDivisors, d) + x := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]

theorem prime_pair_values {p n : ℕ} (hp : p.Prime) (hq : (p + 2 * n).Prime) :
    ArithmeticFunction.sigma 1 (p + 2 * n) = ArithmeticFunction.sigma 1 p + 2 * n ∧
    (p + 2 * n).totient = p.totient + 2 * n := by
  have hp1 := hp.pos
  have hs := Nat.sum_properDivisors_eq_one_iff_prime.mpr hp
  have hs' := Nat.sum_properDivisors_eq_one_iff_prime.mpr hq
  rw [sigma_eq_sum_add, sigma_eq_sum_add, hs, hs', Nat.totient_prime hq, Nat.totient_prime hp]
  omega

theorem prime_of_cototient_one {x : ℕ} (hx : 0 < x) :
    x - x.totient = 1 ↔ x.Prime := by
  rw [← Nat.totient_eq_iff_prime hx]
  have he := Nat.totient_le x
  omega

theorem shared_minimum {s t : Set ℕ} (hsub : t ⊆ s)
    (hdom : ∀ x ∈ s, ∃ p ∈ t, p ≤ x) : sInf s = sInf t := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨p, hp, _⟩ := hdom x hx
    have hls := isLeast_csInf (show s.Nonempty from ⟨x, hx⟩)
    have hlt := isLeast_csInf (show t.Nonempty from ⟨p, hp⟩)
    obtain ⟨p', hp', hle⟩ := hdom _ hls.1
    exact le_antisymm (hls.2 (hsub hlt.1)) ((hlt.2 hp').trans hle)
  · have he := Set.not_nonempty_iff_eq_empty.mp hs
    have ht : t = ∅ := Set.eq_empty_of_subset_empty (he ▸ hsub)
    rw [he, ht]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  have smaller (x : ℕ) (hx : 1 < x) (hp : ¬ x.Prime) (hq : ¬ (x+2*n).Prime)
      (hlt : x+2*n-(x+2*n).totient < ∑ d ∈ x.properDivisors, d) :
      ∃ p < x, p.Prime ∧ (p+2*n).Prime := by
    obtain ⟨he,hs,ho⟩ := h₂ (x+2*n) (by omega) hq
    apply h₃ n x hn hx hp hq
    rcases Nat.even_or_odd (x+2*n) with ev | od
    · exact Or.inl ⟨ev,by have := he ev; omega⟩
    refine Or.inr ⟨od,?_⟩
    by_cases sq : IsSquare (x+2*n)
    · exact Or.inr ⟨sq, (hs sq).trans_lt (Nat.pow_lt_pow_left hlt (by decide))⟩
    · exact Or.inl ((ho sq).trans (Nat.pow_le_pow_left hlt 2))
  suffices aSigma n = aPrime n ∧ aPhi n = aPrime n from this.1.trans this.2.symm
  constructor
  · unfold aSigma aPrime
    apply shared_minimum
    · intro p h
      exact ⟨h.1.pos, (prime_pair_values h.1 h.2).1⟩
    rintro x ⟨hx,h⟩
    rw [sigma_eq_sum_add,sigma_eq_sum_add] at h
    have he : (∑ d ∈ (x+2*n).properDivisors, d) = ∑ d ∈ x.properDivisors, d := by omega
    have hpr : (x+2*n).Prime ↔ x.Prime := by
      rw [← Nat.sum_properDivisors_eq_one_iff_prime, ← Nat.sum_properDivisors_eq_one_iff_prime, he]
    by_cases hp : x.Prime
    · exact ⟨x, ⟨hp, hpr.mpr hp⟩, le_rfl⟩
    have hq := hpr.not.mpr hp
    have ht := h₁ _ (by omega : 1 < x+2*n) hq
    rw [he] at ht
    have hx' : 1 < x := by
      by_contra! hu
      rw [show x = 1 by omega] at ht
      simp at ht
    obtain ⟨p,hp',h₀,h₁'⟩ := smaller x hx' hp hq ht
    exact ⟨p,⟨h₀,h₁'⟩,hp'.le⟩
  · unfold aPhi aPrime
    apply shared_minimum
    · intro p h
      exact ⟨h.1.pos, (prime_pair_values h.1 h.2).2⟩
    rintro x ⟨hx,h⟩
    have he : x+2*n-(x+2*n).totient = x-x.totient := by omega
    have hpr : (x+2*n).Prime ↔ x.Prime := by
      rw [← prime_of_cototient_one (by omega : 0 < x+2*n), ← prime_of_cototient_one hx, he]
    by_cases hp : x.Prime
    · exact ⟨x,⟨hp,hpr.mpr hp⟩,le_rfl⟩
    have hx' : 1 < x := by
      have := Nat.totient_lt (x+2*n) (by omega)
      by_contra! hu
      have hx0 : x-x.totient = 0 := by rw [show x = 1 by omega, Nat.totient_one]
      omega
    have ht := he.trans_lt (h₁ x hx' hp)
    obtain ⟨p,hp',h₀,h₁'⟩ := smaller x hx' hp (hpr.not.mpr hp) ht
    exact ⟨p,⟨h₀,h₁'⟩,hp'.le⟩

end OMA.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
