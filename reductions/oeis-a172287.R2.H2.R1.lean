import OMAReductions.R_oeis_a172287_R2

/-!
Split a three-factor value at its largest prime, retaining multiplicity.
Roughness confines both the complementary divisor and the prime quotient
to power ranges. When both forms qualify, charge the first one only.
-/

namespace OMA.R_oeis_a172287_R2_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ m : ℕ, cardFactors m = 3 →
    ∃ d : ℕ, d ∣ m ∧ 1 < d ∧ ¬ d.Prime ∧ (m/d).Prime ∧
      d^3 ≤ m^2 ∧ m.minFac^2 ≤ d ∧ (∀ t ∈ d.primeFactors, t ≤ m/d)

def H2 : Prop :=
  ∀ X y n m d : ℕ, X ≤ y → y ≤ 4*X → 1 < m → m ≤ y → m ∣ n →
    d ∣ m → d^3 ≤ m^2 → m.minFac^2 ≤ d → y^2 < n.minFac^9 →
    X^4 < d^9 ∧ m ≤ (m/d)^3 ∧ (m/d)^9 < (4*X)^5

def H3 : Prop :=
  ∃ A : ℕ, ∀ X : ℕ, A ≤ X →
    let R := (Ico X (2*X)).filter (fun p : ℕ =>
      p%7 = 3 ∧ (2*p-3)^2 < (p*(2*p-3)).minFac^9)
    let D := (Icc 2 (4*X)).filter (fun d : ℕ =>
      ¬ d.Prime ∧ X^4 < d^9 ∧ d^3 ≤ (4*X)^2)
    let T := fun d m : ℕ => d ∣ m ∧ (m/d).Prime ∧ m ≤ (m/d)^3 ∧
      (m/d)^9 < (4*X)^5 ∧ ∀ t ∈ d.primeFactors, t ≤ m/d
    9 * (∑ d ∈ D, (R.filter (fun p => T d p ∨
      (T d (2*p-3) ∧ ∀ e ∈ D, ¬ T e p))).card) ≤ 2*R.card

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a172287_R2.H2 := by
  rintro factor window ⟨A,bound⟩
  refine ⟨max A 4, ?_⟩
  intro X hx R
  let D := (Icc 2 (4*X)).filter (fun d : ℕ =>
    ¬ d.Prime ∧ X^4 < d^9 ∧ d^3 ≤ (4*X)^2)
  let T := fun d m : ℕ => d ∣ m ∧ (m/d).Prime ∧ m ≤ (m/d)^3 ∧
    (m/d)^9 < (4*X)^5 ∧ ∀ t ∈ d.primeFactors, t ≤ m/d
  let B := fun d => R.filter (fun p => T d p ∨ (T d (2*p-3) ∧ ∀ e ∈ D, ¬ T e p))
  have cover : R.filter (fun p => cardFactors p = 3 ∨ cardFactors (2*p-3) = 3) ⊆ D.biUnion B := by
    intro p hp
    obtain ⟨hr,hcases⟩ := mem_filter.mp hp
    obtain ⟨hrange,_,hsieve⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ico.mp hrange
    have lift (m : ℕ) (hm : 1 < m) (hmy : m ≤ 2*p-3) (hmn : m ∣ p*(2*p-3))
        (h : cardFactors m = 3) : ∃ d ∈ D, T d m := by
      obtain ⟨d,hd,hd1,hdp,hc,hs,hmn',ht⟩ := factor m h
      obtain ⟨lo,cub,hi⟩ := window X (2*p-3) (p*(2*p-3)) m d
        (by omega) (by omega) hm hmy hmn hd hs hmn' hsieve
      have hdle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hmle : m ≤ 4*X := by omega
      exact ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1,by omega⟩,hdp,lo,
        hs.trans (Nat.pow_le_pow_left hmle _)⟩,hd,hc,cub,hi,ht⟩
    apply mem_biUnion.mpr
    by_cases h : ∃ d ∈ D, T d p
    · obtain ⟨d,hd,ht⟩ := h
      refine ⟨d,hd,?_⟩
      unfold B
      rw [mem_filter]
      exact ⟨hr,Or.inl ht⟩
    have hq := hcases.resolve_left (fun h3 =>
      h (lift p (by omega) (by omega) (dvd_mul_right _ _) h3))
    obtain ⟨d,hd,ht⟩ := lift (2*p-3) (by omega) le_rfl (dvd_mul_left _ _) hq
    refine ⟨d,hd,?_⟩
    unfold B
    rw [mem_filter]
    exact ⟨hr, Or.inr ⟨ht,fun e he hit => h ⟨e,he,hit⟩⟩⟩
  have le : (D.biUnion B).card ≤ ∑ d ∈ D, (B d).card := card_biUnion_le
  exact (Nat.mul_le_mul_left 9 ((card_le_card cover).trans le)).trans (bound X (by omega))

end OMA.R_oeis_a172287_R2_H2_R1
