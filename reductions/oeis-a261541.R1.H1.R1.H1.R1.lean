import OMAReductions.R_oeis_a261541_R1_H1_R1
import Mathlib

/-! Exact inclusion-exclusion for sextuplets on dyadic intervals. -/

open OMA.R_oeis_a261541_R1_H1_R1 Finset ArithmeticFunction

namespace OMA.R_oeis_a261541_R1_H1_R1_H1_R1

def H1 : Prop := ∀ m : ℕ,
  #{t ∈ Ico m (2*m) | (30*t+7).Prime ∧ (30*t+11).Prime ∧ (30*t+13).Prime ∧
    (30*t+17).Prime ∧ (30*t+19).Prime ∧ (30*t+23).Prime} ≤
  #{k ∈ Icc 5 (60*m) | Nat.nth Nat.Prime (k+3) ≤ Nat.nth Nat.Prime (k-2)+16}

def H2 : Prop := ∀ M x : ℕ, 2 ≤ x → M.sqrt < x → x ≤ M →
  (x.Coprime (primorial M.sqrt) ↔ x.Prime)

def H3 : Prop := ∀ (T : Finset ℕ) (f : ℕ → ℕ) (P : ℕ), P ≠ 0 →
  (∑ d ∈ P.divisors, moebius d * (#{t ∈ T | d ∣ f t} : ℤ)) =
    (#{t ∈ T | (f t).Coprime P} : ℤ)

def H4 : Prop := ∀ A : ℕ, ∃ m : ℕ, 0 < m ∧
  let P := primorial (Nat.sqrt (60*m))
  let W := fun t : ℕ => (30*t+7)*((30*t+11)*((30*t+13)*((30*t+17)*((30*t+19)*(30*t+23)))))
  (A:ℤ) * m < (∑ d ∈ P.divisors, moebius d * (#{t ∈ Ico m (2*m) | d ∣ W t} : ℤ))^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261541_R1_H1_R1.H1 := by
  intro ranks primality sift bound C
  obtain ⟨m,hm,hb⟩ := bound (C*60)
  let P := primorial (Nat.sqrt (60*m))
  let W := fun t : ℕ => (30*t+7)*((30*t+11)*((30*t+13)*((30*t+17)*((30*t+19)*(30*t+23)))))
  change ((↑(C*60 : ℕ)) : ℤ) * m <
    (∑ d ∈ P.divisors, moebius d * (#{t ∈ Ico m (2*m) | d ∣ W t} : ℤ))^2 at hb
  have he : {t ∈ Ico m (2*m) | (W t).Coprime P} =
      {t ∈ Ico m (2*m) | (30*t+7).Prime ∧ (30*t+11).Prime ∧ (30*t+13).Prime ∧
        (30*t+17).Prime ∧ (30*t+19).Prime ∧ (30*t+23).Prime} := by
    apply filter_congr
    intro t ht
    obtain ⟨h1,h2⟩ := mem_Ico.mp ht
    have hs : Nat.sqrt (60*m) < 30*t+7 := Nat.sqrt_lt.mpr (by nlinarith)
    have h (i : ℕ) (lo : 7 ≤ i) (hi : i ≤ 23) :
        (30*t+i).Coprime P ↔ (30*t+i).Prime :=
      primality (60*m) _ (by omega) (by omega) (by omega)
    simp only [W, Nat.coprime_mul_iff_left, h 7 (by decide) (by decide),
      h 11 (by decide) (by decide), h 13 (by decide) (by decide),
      h 17 (by decide) (by decide), h 19 (by decide) (by decide), h 23 (by decide) (by decide)]
  rw [sift _ W P (primorial_ne_zero _),he] at hb
  refine ⟨60*m,?_⟩
  dsimp only
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (ranks m) 2)
  rw [← mul_assoc]
  exact_mod_cast hb

end OMA.R_oeis_a261541_R1_H1_R1_H1_R1
