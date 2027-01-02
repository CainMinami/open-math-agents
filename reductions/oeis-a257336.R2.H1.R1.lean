import OMAReductions.R_oeis_a257336_R2
import Mathlib

/-!
For the middle tail of #429673 by @djinyus, count obstructions
instead of large entries. For every still unused label v in [2,N],
each large choice i requires an earlier neighbor blocking v.
There are at least as many unused labels as large choices, less one.
A pair can have several witnesses. A cover only charges it once
within each of the two kinds of adjacency.

Source: https://oeis.org/A257336 (N. J. A. Sloane).
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a257336_R2_H1_R1

open OMA.S_oeis_a257336 Finset

private lemma estimate (N k r m p q : ℕ) (hk : 2*k ≤ N) (hm : r ≤ m+1)
    (hrs : r*m ≤ p+q) (hp : 4*k^2*p ≤ N^2) (hq : 4*k^2*q ≤ N^2) :
    k*r ≤ N := by
  by_contra! h
  have hh := Nat.mul_le_mul_left k hm
  rw [mul_add,mul_one] at hh
  have hg : N < 2*k*m := by rw [mul_assoc]; omega
  have hl := Nat.mul_lt_mul_of_pos_right h (show 0 < 2*k*m by omega)
  have he := Nat.mul_le_mul_left N hg.le
  have hu := Nat.mul_le_mul_left (4*k^2) hrs
  nlinarith only [hl,he,hu,hp,hq]

/-- A subquadratic cover for blocked pairs with a same-arm witness. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i < 4, a i = i+2) →
    (∀ n, 4 ≤ n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ L : ℕ, ∃ B, ∀ N ≥ B, ∃ P : Finset (ℕ × ℕ), L*P.card ≤ N^2 ∧
      ∀ i < N, ∀ v : ℕ, 1 < v → v ≤ N → (∀ r < N, a r ≠ v) →
      ∀ j < i, Adjacent (position j) (position i) → ¬ v.Coprime (a j) →
        j%4 = i%4 → (i,v) ∈ P

/-- The corresponding cover for witnesses from another arm. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i < 4, a i = i+2) →
    (∀ n, 4 ≤ n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ L : ℕ, ∃ B, ∀ N ≥ B, ∃ P : Finset (ℕ × ℕ), L*P.card ≤ N^2 ∧
      ∀ i < N, ∀ v : ℕ, 1 < v → v ≤ N → (∀ r < N, a r ≠ v) →
      ∀ j < i, Adjacent (position j) (position i) → ¬ v.Coprime (a j) →
        j%4 ≠ i%4 → (i,v) ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a257336_R2.H1 := by
  intro same cross a init greedy k
  obtain ⟨B,hB⟩ := same a init greedy (4*k^2)
  obtain ⟨C,hC⟩ := cross a init greedy (4*k^2)
  refine ⟨B+C+2*k+5,?_⟩
  intro N hN
  obtain ⟨P,hP,pairP⟩ := hB N (by omega)
  obtain ⟨Q,hQ,pairQ⟩ := hC N (by omega)
  let T := (range N).filter fun i => N < a i ∧ a i ≤ 2*N
  let R := range N \ T
  let M := Icc 2 N \ R.image a
  have miss : T.card ≤ M.card + 1 := by
    have sub : T ⊆ range N := filter_subset _ _
    have hr : R.card = N - T.card := by
      dsimp only [R]
      rw [card_sdiff_of_subset sub, card_range]
    have hi : ((Icc 2 N) ∩ R.image a).card ≤ R.card :=
      (card_le_card inter_subset_right).trans card_image_le
    have hs : M.card + ((Icc 2 N) ∩ R.image a).card = N+1-2 := by
      dsimp only [M]
      rw [card_sdiff_add_card_inter, Nat.card_Icc]
    have ht := card_le_card sub
    rw [card_range] at ht
    omega
  have cover : T ×ˢ M ⊆ P ∪ Q := by
    rintro ⟨i,v⟩ h
    obtain ⟨hi,hv⟩ := mem_product.mp h
    change i ∈ T at hi
    change v ∈ M at hv
    obtain ⟨h0,h1,_⟩ := mem_filter.mp hi
    have hin := mem_range.mp h0
    obtain ⟨hv',hs⟩ := mem_sdiff.mp hv
    obtain ⟨lo,up⟩ := mem_Icc.mp hv'
    have h4 : 4 ≤ i := by
      by_contra! he
      rw [init _ he] at h1
      omega
    have unused : ∀ r < N, a r ≠ v := by
      intro r hr eq
      apply hs
      refine mem_image.mpr ⟨r, mem_sdiff.mpr ⟨mem_range.mpr hr,?_⟩,eq⟩
      intro ht
      have := (mem_filter.mp ht).2.1
      omega
    have obs : ¬ ∀ j < i, Adjacent (position j) (position i) → v.Coprime (a j) := by
      intro ok
      have el : Eligible a i v := ⟨lo,fun j hj => unused j (by omega),ok⟩
      exact h1.not_ge (((greedy i h4).2 el).trans up)
    push Not at obs
    obtain ⟨j,hj,hg,hc⟩ := obs
    by_cases arm : j%4 = i%4
    · exact mem_union.mpr (.inl (pairP i hin v lo up unused j hj hg hc arm))
    · exact mem_union.mpr (.inr (pairQ i hin v lo up unused j hj hg hc arm))
  have bound := (card_le_card cover).trans (card_union_le P Q)
  rw [card_product] at bound
  exact estimate N k T.card M.card P.card Q.card (by omega) miss bound hP hQ

end OMA.R_oeis_a257336_R2_H1_R1
