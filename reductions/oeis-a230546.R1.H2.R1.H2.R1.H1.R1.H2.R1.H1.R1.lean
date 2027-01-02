import OMAReductions.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Sieve for the isolated Pell solution at 169

Write N = 169 + t². Test the t differences L = N - u² with u < t.
For the large primes only classes 1 and 7 modulo 8 are relevant.
A prime q above N can occur below the square root of 2L² - 1 for
at most one L. Consequently it suffices to compare two counts
in H4. The large-prime count need not check survival of any of
the small-prime tests.
-/

namespace OMA.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ k p : ℕ, 150 < k → k ≤ 300 → p^2+1 = 2*k^2 → k = 169

def H2 : Prop :=
  ∀ L q : ℕ, 2 ≤ L → q.Prime → q ∣ 2*L^2-1 → q%8 = 1 ∨ q%8 = 7

def H3 : Prop :=
  ∀ q L M : ℕ, q.Prime → 2 ≤ L → L < q → 2 ≤ M → M < q →
    q^2 ≤ 2*L^2-1 → q^2 ≤ 2*M^2-1 → q ∣ 2*L^2-1 → q ∣ 2*M^2-1 → L = M

def H4 : Prop :=
  ∀ t : ℕ, 29 ≤ t →
    let N := 169+t^2
    let f := fun u : ℕ => 2*(N-u^2)^2-1
    ((Ioc N (2*N)).filter fun q => q.Prime ∧ (q%8 = 1 ∨ q%8 = 7) ∧
      ∃ u ∈ range t, q^2 ≤ f u ∧ q ∣ f u).card <
    ((range t).filter fun u => N < (f u).minFac).card

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro iso classes uniq sieve k p t lo hi _ _ _ he gt
  obtain rfl := iso k p lo hi he
  have ht : 29 ≤ t := by nlinarith
  let N := 169+t^2
  let f := fun u : ℕ => 2*(N-u^2)^2-1
  let B := (Ioc N (2*N)).filter fun q => q.Prime ∧ (q%8 = 1 ∨ q%8 = 7) ∧
      ∃ u ∈ range t, q^2 ≤ f u ∧ q ∣ f u
  let S := (range t).filter fun u => N < (f u).minFac
  have cnt : B.card < S.card := sieve t ht
  have small (u : ℕ) (hu : u ∈ S) : u^2+2 ≤ N := by
    have h := mem_range.mp (mem_filter.mp hu).1
    unfold N
    nlinarith
  by_contra! none
  let g := fun u => (f u).minFac
  have facts (u : ℕ) (hu : u ∈ S) :
      N < g u ∧ g u ≤ 2*N ∧ (g u).Prime ∧ ((g u)%8 = 1 ∨ (g u)%8 = 7) ∧
        (g u)^2 ≤ f u ∧ g u ∣ f u := by
    have h := small u hu
    have ge : 2 ≤ N-u^2 := by omega
    have gt1 : 1 < f u := by
      unfold f
      have : 4 ≤ (N-u^2)^2 := by nlinarith
      omega
    have notp : ¬ (f u).Prime := none (N-u^2) u (by unfold N at *; omega)
    have prime : (g u).Prime := Nat.minFac_prime (by omega : f u ≠ 1)
    have d : g u ∣ f u := Nat.minFac_dvd _
    have cl := classes _ _ ge prime d
    have bound : (g u)^2 ≤ f u := Nat.minFac_sq_le_self (by omega) notp
    refine ⟨?_,?_,prime,cl,bound,d⟩
    · exact (mem_filter.mp hu).2
    · have upper : f u ≤ 2*N^2 := (Nat.sub_le _ _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le N (u^2)) 2))
      nlinarith
  have sub : S.image g ⊆ B := by
    intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    obtain ⟨l,r,hp,m,w⟩ := facts u hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,r⟩,hp,m,u,(mem_filter.mp hu).1,w⟩
  have inj : Set.InjOn g S := by
    intro u hu v hv e
    obtain ⟨l,_,hp,_,bu,du⟩ := facts u hu
    obtain ⟨_,_,_,_,bv,dv⟩ := facts v hv
    rw [← e] at bv dv
    have su := small u hu
    have sv := small v hv
    have eq := uniq (g u) (N-u^2) (N-v^2) hp (by omega) (by omega) (by omega)
      (by omega) bu bv du dv
    have : u^2 = v^2 := by omega
    nlinarith
  have cf := card_le_card sub
  rw [card_image_of_injOn inj] at cf
  omega

end OMA.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
