import OMAStatements.S_oeis_a249947_c2
import Mathlib

/-!
The counting law of the subshell table of A249947, in place of the parent's check of 19 terms.

A subshell (n, l) with l < n sits on antidiagonal n + l and holds 2l + 1 orbitals. Proved here:
antidiagonal s carries (s + 1) / 2 subshells; their orbitals number ((s + 1) / 2) ^ 2, which is the
period law 2, 2, 8, 8, 18, 18, 32, 32 of the table once each orbital is given two electrons; the
entry's reading of an antidiagonal has the same length, the same total and the same set of values as
that antidiagonal; the reading of the first S antidiagonals has (S + 1) ^ 2 / 4 entries; and the
entry's 19 published terms are the reading of antidiagonals 1 to 7 followed by the first three
entries of antidiagonal 8.

This is a background result: the entry's own conjecture, that the subshells stop after 7p, is a claim
about atoms and is not settled here.

The argument: antidiagonal s is the image of l from 0 to (s + 1) / 2 under l -> (s - l, l), an
injection, so the count and the orbital total reduce to the sum of the first (s + 1) / 2 odd numbers.
The cumulative length needs a split on the parity of S.
-/

namespace L_oeis_a249947_c2

open OMA.S_oeis_a249947_c2

/-- Antidiagonal s is listed by its azimuthal numbers: l < (s+1)/2 gives the subshell (s - l, l). -/
lemma shellsEq (s : ℕ) : shells s = (Finset.range ((s + 1) / 2)).image (fun l => (s - l, l)) := by
  ext p
  obtain ⟨n, l⟩ := p
  simp only [shells, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨-, hsum, hlt⟩
    exact ⟨l, by omega, by omega, rfl⟩
  · rintro ⟨a, ha, h1, h2⟩
    subst h2
    subst h1
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

lemma imgInj (s : ℕ) : Function.Injective (fun l : ℕ => (s - l, l)) :=
  fun _ _ h => congrArg Prod.snd h

lemma shellsCard (s : ℕ) : (shells s).card = (s + 1) / 2 := by
  rw [shellsEq, Finset.card_image_of_injective _ (imgInj s), Finset.card_range]

lemma oddSum : ∀ m : ℕ, ∑ l ∈ Finset.range m, (2 * l + 1) = m ^ 2 := by
  intro m
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma shellsSum (s : ℕ) : ∑ p ∈ shells s, orbCount p = ((s + 1) / 2) ^ 2 := by
  rw [shellsEq, Finset.sum_image (fun a _ b _ h => imgInj s h)]
  simpa [orbCount] using oddSum ((s + 1) / 2)

lemma oddListSum : ∀ m : ℕ, ((List.range m).map (fun l => 2 * l + 1)).sum = m ^ 2 := by
  intro m
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp
    ring

lemma diagReadLen (s : ℕ) : (diagRead s).length = (s + 1) / 2 := by
  simp [diagRead]

lemma diagReadSum (s : ℕ) : (diagRead s).sum = ((s + 1) / 2) ^ 2 := by
  rw [diagRead, List.sum_reverse, oddListSum]

lemma diagReadSet (s : ℕ) :
    (diagRead s).toFinset = (Finset.range ((s + 1) / 2)).image (fun l => 2 * l + 1) := by
  ext x
  simp [diagRead, Finset.mem_image, Finset.mem_range]

lemma shellsImage (s : ℕ) :
    (shells s).image orbCount = (Finset.range ((s + 1) / 2)).image (fun l => 2 * l + 1) := by
  rw [shellsEq, Finset.image_image]
  rfl

lemma readSucc (n : ℕ) : readUpTo (n + 1) = readUpTo n ++ diagRead (n + 1) := by
  simp [readUpTo, List.range_succ]

lemma readUpToLen : ∀ S : ℕ, (readUpTo S).length = (S + 1) ^ 2 / 4 := by
  intro S
  induction S with
  | zero => simp [readUpTo]
  | succ n ih =>
    rw [readSucc, List.length_append, ih, diagReadLen]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h1 : (k + k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
      have h2 : (k + k + 1 + 1) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
      rw [h1, h2]
      omega
    · subst hk
      have h1 : (2 * k + 1 + 1) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
      have h2 : (2 * k + 1 + 1 + 1) ^ 2 = 4 * k ^ 2 + 12 * k + 9 := by ring
      rw [h1, h2]
      omega

end L_oeis_a249947_c2

open L_oeis_a249947_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a249947_c2.main := by
  refine ⟨shellsCard, shellsSum, fun s => ⟨?_, ?_, ?_⟩, readUpToLen, by decide⟩
  · rw [diagReadLen, shellsCard]
  · rw [diagReadSum, shellsSum]
  · rw [diagReadSet, shellsImage]
