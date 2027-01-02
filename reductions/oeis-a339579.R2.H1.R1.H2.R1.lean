import OMAReductions.R_oeis_a339579_R2_H1_R1
import Mathlib

/-!
Exchange the dyadic prefix sum with the row sum. A row beginning at
n carries weight 2T-max(T,n). Composite first entries are products
p*q of primes with p ≤ q < p squared, including the diagonal exactly
once. The remaining comparison uses only the tail of each row.
-/

namespace OMA.R_oeis_a339579_R2_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ (T : ℕ) (P : ℕ → Prop) [DecidablePred P],
    (∑ X ∈ Ico T (2*T), ((Icc 4 X).filter P).card) =
    ∑ n ∈ (Icc 4 (2*T)).filter P, (2*T-max T n)

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (m < m.minFac^3 ∧ ¬m.Prime ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ m=p*q)

def H3 : Prop :=
  ∀ (T : ℕ) (F : ℕ → Prop) [DecidablePred F] (S : Finset ℕ),
    (∀ n, n ∈ S ↔ 4 ≤ n ∧ n ≤ 2*T ∧ F n ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ n=p*q+1) →
    (∑ n ∈ S, (2*T-max T n)) = (∑ z ∈ (((Icc 2 (2*T)) ×ˢ (Icc 2 (2*T))).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧
      z.1*z.2+1 ≤ 2*T ∧ F (z.1*z.2+1)), (2*T-max T (z.1*z.2+1)))

def H4 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k →
  let F := fun n : ℕ => ∀ i < k, 0 < i →
      n*2^i-1 < (n*2^i-1).minFac^3
  ∃ M : ℕ, ∀ T ≥ M,
    4*(∑ z ∈ (((Icc 2 (2*T)) ×ˢ (Icc 2 (2*T))).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧
      z.1*z.2+1 ≤ 2*T ∧ F (z.1*z.2+1)), (2*T-max T (z.1*z.2+1))) ≤
    3*(∑ n ∈ ((Icc 4 (2*T)).filter fun n => (n-1).Prime ∧ F n), (2*T-max T n))

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a339579_R2_H1_R1.H2 := by
  intro weights classify pairs ratio k hk he R C
  let P := fun n : ℕ => ∀ i < k, n*2^i-1 < (n*2^i-1).minFac^3
  let F := fun n : ℕ => ∀ i < k, 0 < i →
      n*2^i-1 < (n*2^i-1).minFac^3
  let A := fun n : ℕ => (n-1).Prime
  have spec (n : ℕ) : P n ↔ F n ∧ n-1 < (n-1).minFac^3 := by
    constructor
    · intro h
      exact ⟨fun i hi _ => h i hi,by simpa using h 0 (by omega)⟩
    · rintro ⟨f,g⟩ i hi
      by_cases e : i=0
      · simpa [e] using g
      · exact f i hi (by omega)
  obtain ⟨M,lim⟩ := ratio k hk he
  refine ⟨M,?_⟩
  intro T tm
  let S := R (2*T)
  let W := fun n : ℕ => 2*T-max T n
  have pos : S.filter A = (Icc 4 (2*T)).filter (fun n => (n-1).Prime ∧ F n) := by
    ext n
    change n ∈ ((Icc 4 (2*T)).filter P).filter A ↔ _
    simp only [mem_filter,spec,A]
    constructor
    · exact fun ⟨⟨s,f,_⟩,p⟩ => ⟨s,p,f⟩
    · rintro ⟨s,p,f⟩
      refine ⟨⟨s,f,?_⟩,p⟩
      rw [p.minFac_eq]
      have g := p.two_le
      exact lt_self_pow₀ (by omega) (by decide)
  have neg := pairs T F (S.filter fun n => ¬A n) (by
    intro n
    change n ∈ ((Icc 4 (2*T)).filter P).filter (fun n => ¬ A n) ↔ _
    simp only [mem_filter,mem_Icc,spec,A]
    constructor
    · rintro ⟨⟨⟨l,r⟩,f,d⟩,np⟩
      obtain ⟨p,q,a,b,c,e,eq⟩ := (classify (n-1) (by omega)).mp ⟨d,np⟩
      exact ⟨l,r,f,p,q,a,b,c,e,by omega⟩
    · rintro ⟨l,r,f,p,q,a,b,c,e,eq⟩
      obtain ⟨d,np⟩ := (classify (n-1) (by omega)).mpr ⟨p,q,a,b,c,e,by omega⟩
      exact ⟨⟨⟨l,r⟩,f,d⟩,np⟩)
  have est : 4*(∑ n ∈ S.filter (fun n => ¬ A n), W n) ≤
      3*(∑ n ∈ S.filter A, W n) := by
    unfold W
    rw [neg,pos]
    exact lim T tm
  have tot : (∑ X ∈ Ico T (2*T), (R X).card) = ∑ n ∈ S, W n := weights T P
  have splitC : (∑ X ∈ Ico T (2*T), C X) = ∑ n ∈ S.filter (fun n => ¬A n), W n := by
    change (∑ X ∈ Ico T (2*T), (((Icc 4 X).filter P).filter fun n => ¬ A n).card) =
      ∑ n ∈ ((Icc 4 (2*T)).filter P).filter (fun n => ¬ A n), W n
    simp only [filter_filter]
    exact weights T (fun n => P n ∧ ¬ A n)
  rw [splitC,tot,← sum_filter_add_sum_filter_not S A W]
  have finish (x y : ℕ) (h : 4*x ≤ 3*y) : 7*x ≤ 3*(y+x) := by omega
  exact finish _ _ est

end OMA.R_oeis_a339579_R2_H1_R1_H2_R1
