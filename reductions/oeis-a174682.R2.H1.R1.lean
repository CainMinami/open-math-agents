import OMAReductions.R_oeis_a174682_R2

/-!
Center the primes on the reduced residue classes. Negation preserves
the whole set of units, so the two mixed terms are exact. The constant
Fourier coefficient vanishes. A one-sided estimate at nonzero frequencies
would retain a quarter of the uniform prediction for the pair count.
-/

namespace OMA.R_oeis_a174682_R2_H1_R1

open Finset
open scoped ZMod

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ [NeZero (2*n)],
    let U := univ.filter (fun x : ZMod (2*n) => x.val.Coprime (2*n))
    0 < (U.filter fun x => x.val.Prime).card

def H2 : Prop :=
  ∀ N : ℕ, ∀ [NeZero N], ∀ U T : Finset (ZMod N), T ⊆ U → (∀ x ∈ U, -x ∈ U) →
    let b : ZMod N → ℝ := fun x =>
      (if x ∈ T then (U.card : ℝ) else 0) - (if x ∈ U then (T.card : ℝ) else 0)
    (∑ k, (𝓕 (fun x => (b x : ℂ)) k)^2).re =
      (N : ℝ) * ((U.card : ℝ)^2 * (T.filter fun x => -x ∈ T).card - U.card * (T.card : ℝ)^2)

def H3 : Prop :=
  ∀ N : ℕ, ∀ [NeZero N], ∀ U T : Finset (ZMod N),
    let b : ZMod N → ℝ := fun x =>
      (if x ∈ T then (U.card : ℝ) else 0) - (if x ∈ U then (T.card : ℝ) else 0)
    𝓕 (fun x => (b x : ℂ)) 0 = 0

def H4 : Prop :=
  ∃ B : ℕ, ∀ n ≥ B, ∀ [NeZero (2*n)],
    let U := univ.filter (fun x : ZMod (2*n) => x.val.Coprime (2*n))
    let T := U.filter fun x => x.val.Prime
    let b : ZMod (2*n) → ℝ := fun x =>
      (if x ∈ T then (U.card : ℝ) else 0) - (if x ∈ U then (T.card : ℝ) else 0)
    (-(3 * ((2*n : ℕ) : ℝ) * U.card * (T.card : ℝ)^2)) ≤
      4 * (∑ k ∈ univ.erase (0 : ZMod (2*n)), (𝓕 (fun x => (b x : ℂ)) k)^2).re

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a174682_R2.H1 := by
  rintro bertrand energy dc ⟨B,low⟩
  refine ⟨max B 2, ?_⟩
  intro n hn
  have : NeZero (2*n) := ⟨by omega⟩
  let U := univ.filter (fun x : ZMod (2*n) => x.val.Coprime (2*n))
  let T := U.filter fun x => x.val.Prime
  let b : ZMod (2*n) → ℝ := fun x =>
    (if x ∈ T then (U.card : ℝ) else 0) - (if x ∈ U then (T.card : ℝ) else 0)
  let f := 𝓕 (fun x => (b x : ℂ))
  have closed : ∀ x ∈ U, -x ∈ U := by
    intro x hx
    have h : IsUnit x := by
      simpa using (ZMod.isUnit_iff_coprime x.val (2*n)).mpr (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, (ZMod.isUnit_iff_coprime _ _).mp ?_⟩
    simpa using h.neg
  have sub : T ⊆ U := filter_subset _ _
  have ht : 0 < T.card := bertrand n (by omega)
  have hu := ht.trans_le (card_le_card sub)
  have hsum : (∑ k ∈ univ.erase 0, f k ^ 2) = ∑ k, f k ^ 2 := by
    have h := sum_erase_add _ (fun k => f k ^ 2) (mem_univ (0 : ZMod (2*n)))
    have hz : f 0 = 0 := dc _ U T
    simpa only [hz, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using h
  have hlow : -(3 * ((2*n : ℕ) : ℝ) * U.card * (T.card : ℝ)^2) ≤
      4 * (∑ k ∈ univ.erase 0, f k ^ 2).re := low n (by omega)
  have hpos : 0 < (T.filter fun x => -x ∈ T).card := by
    by_contra! h
    have he : (∑ k, f k ^ 2).re = ((2*n : ℕ) : ℝ) *
        ((U.card : ℝ)^2 * (T.filter fun x => -x ∈ T).card - U.card * (T.card : ℝ)^2) :=
      energy _ U T sub closed
    rw [hsum, he, Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hlow
    have hne : 0 < ((2*n : ℕ) : ℝ) * U.card * (T.card : ℝ)^2 := by
      have : 0 < n := by omega
      positivity
    linarith only [hne, hlow]
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  have hp := (mem_filter.mp ha).2
  have hq := (mem_filter.mp hb).2
  have : NeZero x := ⟨ZMod.val_pos.mp hp.pos⟩
  refine ⟨x.val,(-x).val,hp,hq,?_⟩
  rw [ZMod.val_neg_of_ne_zero, Nat.add_sub_of_le (ZMod.val_lt x).le]

end OMA.R_oeis_a174682_R2_H1_R1
