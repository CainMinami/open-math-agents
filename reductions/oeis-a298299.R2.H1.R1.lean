import OMAReductions.R_oeis_a298299_R2
import Mathlib

/-!
A298299. The mass condition in #426331 by @MonMothma1ABY.
Each input with more than K distinct primes accounts for at least K+1
incidences. Count the incidences by prime, including each (input, prime)
only once even if two different indices detect that prime.
No estimate is needed when the index set has no odd prime.

Source https://oeis.org/A298299. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a298299_R2_H1_R1
open Finset

def H1 : Prop := ∀ n : ℕ, 0 < n → (n.primeFactors.erase 2).Nonempty →
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    let V := fun t : ℕ => (n.primeFactors.erase 2).biUnion fun q =>
      let u := (2*n*t)^(n/q)
      (u^2+1).primeFactors.filter fun p => p ≤ u
    ∃ t ∈ Icc 1 X, ∀ p ∈ V t, X < p^(K^2)

def H2 : Prop := ∀ n : ℕ, 0 < n → (n.primeFactors.erase 2).Nonempty →
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    let V := fun t : ℕ => (n.primeFactors.erase 2).biUnion fun q =>
      let u := (2*n*t)^(n/q)
      (u^2+1).primeFactors.filter fun p => p ≤ u
    let A := (Icc 1 X).filter fun t => ∀ p ∈ V t, X < p^(K^2)
    2 * (∑ p ∈ A.biUnion V, (A.filter fun t => p ∈ V t).card) ≤ K * A.card

lemma incidences (A : Finset ℕ) (V : ℕ → Finset ℕ) :
    (∑ p ∈ A.biUnion V, (A.filter fun t => p ∈ V t).card) =
      ∑ t ∈ A, (V t).card := by
  calc
    _ = ∑ p ∈ A.biUnion V, ∑ t ∈ A, if p ∈ V t then 1 else (0 : ℕ) := by
      simp only [sum_boole, Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      have e : ((A.biUnion V).filter fun p => p ∈ V t) = V t := by
        ext p
        exact ⟨fun h => (mem_filter.mp h).2,
          fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨t, ht, h⟩, h⟩⟩
      simp only [sum_boole, Nat.cast_id, e]

lemma majority (A : Finset ℕ) (V : ℕ → Finset ℕ) (K : ℕ) (pos : 0 < A.card)
    (bound : 2 * (∑ p ∈ A.biUnion V, (A.filter fun t => p ∈ V t).card) ≤ K * A.card) :
    A.card < 2 * (A.filter fun t => (V t).card ≤ K).card := by
  rw [incidences] at bound
  let B := A.filter fun t => ¬ (V t).card ≤ K
  have loss : (K+1) * B.card ≤ ∑ t ∈ A, (V t).card := by
    calc
      _ = ∑ _t ∈ B, (K+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ B, (V t).card := sum_le_sum fun t ht =>
        Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp ht).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have split : (A.filter fun t => (V t).card ≤ K).card + B.card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun t => (V t).card ≤ K)
  by_contra! h
  have half : A.card ≤ 2 * B.card := by omega
  have mul := Nat.mul_le_mul_left (K+1) half
  linarith only [mul, pos, loss, bound]

theorem main : H1 → H2 → OMA.R_oeis_a298299_R2.H1 := by
  intro witness estimate n hn
  by_cases ne : (n.primeFactors.erase 2).Nonempty
  · obtain ⟨k, hk⟩ := witness n hn ne
    obtain ⟨l, hl⟩ := estimate n hn ne
    refine ⟨max k l, ?_⟩
    intro K hK
    obtain ⟨x, hx⟩ := hk K ((le_max_left _ _).trans hK)
    obtain ⟨y, hy⟩ := hl K ((le_max_right _ _).trans hK)
    refine ⟨max x y, ?_⟩
    intro X hX V A
    obtain ⟨t, ht, hv⟩ := hx X ((le_max_left _ _).trans hX)
    exact majority A V K (card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hv⟩⟩)
      (hy X ((le_max_right _ _).trans hX))
  have empty : n.primeFactors.erase 2 = ∅ := not_nonempty_iff_eq_empty.mp ne
  refine ⟨0, ?_⟩
  intro K _
  refine ⟨1, ?_⟩
  intro X hX V A
  have vac (t : ℕ) : V t = ∅ := by simp [V, empty]
  have pos : 0 < A.card := by
    apply card_pos.mpr
    refine ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hX⟩, ?_⟩⟩
    simp [vac]
  have full : (A.filter fun t => (V t).card ≤ K) = A := by simp [vac]
  rw [full]
  omega

end OMA.R_oeis_a298299_R2_H1_R1
