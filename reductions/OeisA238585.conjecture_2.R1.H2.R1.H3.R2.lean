import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1
import Mathlib

/-!
Use a varying moment of the normalized von Mangoldt function.
Primes contribute one and kth powers of primes contribute 1/k before
raising to the moment. Distinct prime coordinates at fixed positive
offset give at most one square norm. All remaining composite contributions
are at most 3^(-j) each, so their combined mass together with the
possible square is strictly below one half for j = floor(log₃(4n))+1.
-/

namespace OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R2

open Finset
open scoped ArithmeticFunction.vonMangoldt

def H1 : Prop :=
  ∀ x q : ℕ, 0 < x → q.Prime → IsSquare (q^2+x^2) → q^2 = 2*x+1

def H2 : Prop :=
  ∀ m : ℕ, 1 < m → ¬ m.Prime → ∀ k : ℕ, 2 ≤ k →
    (Λ m / Real.log (m:ℝ))^k ≤ 1/4 ∧
    (¬ IsSquare m → (Λ m / Real.log (m:ℝ))^k ≤ (1/3:ℝ)^k)

def H3 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) (E : Finset ℕ),
    44 < n → S.card ≤ n → E.card ≤ 1 →
    (∀ i ∈ S, g i ≤ (if i ∈ E then (1/4:ℝ) else 0) + (1/3:ℝ)^(Nat.log 3 (4*n)+1)) →
    (∑ i ∈ S, g i) < 1/2

def H4 : Prop :=
  ∀ n p : ℕ, 44 < n →
    let x := Nat.nth Nat.Prime (n-1) - 1
    let N := fun i : ℕ => Nat.nth Nat.Prime (i-1)^2 + x^2
    ¬ Nat.Prime (9+x^2) → ¬ Nat.Prime (25+x^2) →
    5 ≤ p → p < n → p.Prime → (N p).Prime →
    (∀ r : ℕ, 5 ≤ r → r < p → r.Prime → ¬ (N r).Prime) →
    (1:ℝ)/2 ≤ ∑ i ∈ (Ico (p+1) n).filter Nat.Prime,
      (Λ (N i) / Real.log (N i:ℝ))^(Nat.log 3 (4*n)+1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA238585_conjecture_2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 h4 n p hn h9 h25 hp5 hp hm
  let base := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let x := base n - 1
  let N := fun i : ℕ => base i ^ 2 + x^2
  let S := (Ico (p+1) n).filter Nat.Prime
  let E := S.filter (fun i => IsSquare (N i))
  let k := Nat.log 3 (4*n)+1
  let g := fun i => (Λ (N i) / Real.log (N i:ℝ))^k
  have hb : ∀ i, (base i).Prime :=
    fun i => Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime (i-1)
  have hx : 0 < x := by
    have := (hb n).two_le
    unfold x
    omega
  obtain ⟨hp1,hpp,hpn⟩ := hp
  have hlt := (mem_Ico.mp hp1).2
  have hlow : (1:ℝ)/2 ≤ ∑ i ∈ S, g i := by
    apply h4 n p hn h9 h25 hp5 hlt hpp hpn
    intro r hr hrp hr' hrn
    exact hm r hr hrp ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hr',hrn⟩
  have hS : S.card ≤ n := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [Nat.card_Ico]
    omega
  have hE : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hiS,hi2⟩ := mem_filter.mp hi
    obtain ⟨hjS,hj2⟩ := mem_filter.mp hj
    have hi0 := (mem_Ico.mp (mem_filter.mp hiS).1).1
    have hj0 := (mem_Ico.mp (mem_filter.mp hjS).1).1
    have hqi := h1 x (base i) hx (hb i) hi2
    have hqj := h1 x (base j) hx (hb j) hj2
    have hq : base i = base j := by nlinarith
    have hidx : i-1=j-1 :=
      (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective hq
    omega
  by_contra hno
  apply hlow.not_gt
  apply h3 n S g E hn hS hE
  intro i hi
  obtain ⟨hmem,hip⟩ := mem_filter.mp hi
  obtain ⟨hpi,hin⟩ := mem_Ico.mp hmem
  have hni : ¬ (N i).Prime :=
    fun h => hno ⟨i,hpi,mem_Ico.mpr ⟨by omega,hin⟩,hip,h⟩
  have hN : 1 < N i := by
    have hh := (hb i).two_le
    unfold N
    nlinarith
  have hk : 2 ≤ k := by
    have := Nat.log_pos (show 1 < 3 by decide) (show 3 ≤ 4*n by omega)
    unfold k
    omega
  have ht := h2 (N i) hN hni k hk
  by_cases hsq : i ∈ E
  · rw [if_pos hsq]
    exact ht.1.trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg hsq,zero_add]
  exact ht.2 (fun h => hsq (mem_filter.mpr ⟨hi,h⟩))

end OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H3_R2
