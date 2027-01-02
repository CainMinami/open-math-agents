import OMAReductions.R_oeis_a229005_R2
import Mathlib

/-!
# Short routes from edges between large sets

For two nonadjacent endpoints write A and C for their neighborhoods.
H1 converts a bound on anticomplete subsets of the two exclusive
neighborhoods into internally disjoint routes. The connector can be
a single common vertex or one edge across the exclusive sets.

H2 asks for a prime value across two sets only when both exceed a
tenth of the corresponding degree and their total size leaves fewer
than k vertices of the union uncovered. Smaller sets satisfy the
bound automatically by the degree hypothesis.
-/

namespace OMA.R_oeis_a229005_R2_H3_R1

open Finset

private lemma unionSizeJ {V : Type} [DecidableEq V] (A C : Finset V) :
    (A ∪ C).card = A.card + (C \ A).card := by
  have h := card_sdiff_add_card_inter C A
  rw [inter_comm] at h
  have := card_union_add_card_inter A C
  omega

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (E : V → V → Prop) (A C : Finset V) (k : ℕ),
    k ≤ A.card →
    (∀ S ⊆ A \ C, ∀ T ⊆ C \ A, (∀ u ∈ S, ∀ v ∈ T, ¬ E u v) →
      S.card + T.card + k ≤ (A ∪ C).card) →
    ∃ f g : Fin k → V, (∀ i, f i ∈ A ∧ (f i = g i ∨ E (f i) (g i)) ∧ g i ∈ C) ∧
      Pairwise (fun i j => Disjoint ({f i,g i} : Finset V) {f j,g j})

def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let E := fun x y : Fin (n+1) =>
      (2 * Int.natAbs (((x : ℕ) : ℤ)^2 - ((y : ℕ) : ℤ)^2) + 1).Prime
    let N := fun v => univ.filter (E v)
    ∀ k : ℕ, (∀ v, 10*k ≤ 9*(N v).card) →
      ∃ B : Finset (Fin (n+1)), k ≤ B.card ∧ ∀ h ∈ B, ∀ x, h ≠ x → ¬ E h x →
        ∀ S ⊆ N h \ N x, ∀ T ⊆ N x \ N h,
          (N h).card < 10*S.card → (N x).card < 10*T.card →
          (N h ∪ N x).card < S.card + T.card + k →
          ∃ u ∈ S, ∃ v ∈ T, E u v

theorem main : H1 → H2 → OMA.R_oeis_a229005_R2.H3 := by
  intro pack edges n hn E
  let N := fun v => univ.filter (E v)
  intro k deg
  obtain ⟨B,many,hit⟩ := edges n hn k deg
  refine ⟨B,many,?_⟩
  intro h hb x ne no
  have dh : 10*k ≤ 9*(N h).card := deg h
  have dx : 10*k ≤ 9*(N x).card := deg x
  have cut : ∀ S ⊆ N h \ N x, ∀ T ⊆ N x \ N h, (∀ u ∈ S, ∀ v ∈ T, ¬ E u v) →
      S.card + T.card + k ≤ (N h ∪ N x).card := by
    intro S hs T ht none
    by_contra! lt
    have ls : (N h).card < 10*S.card := by
      have := card_le_card ht
      rw [unionSizeJ] at lt
      omega
    have rt : (N x).card < 10*T.card := by
      have := card_le_card hs
      rw [union_comm,unionSizeJ] at lt
      omega
    obtain ⟨u,hu,v,hv,edge⟩ := hit h hb x ne no S hs T ht ls rt lt
    exact none u hu v hv edge
  obtain ⟨f,g,path,sep⟩ := pack _ E (N h) (N x) k (by omega) cut
  refine ⟨f,g,?_,sep⟩
  intro i
  obtain ⟨hf,mid,hg⟩ := path i
  refine ⟨(mem_filter.mp hf).2,mid,?_⟩
  have back := (mem_filter.mp hg).2
  change E (g i) x
  unfold E at back ⊢
  rwa [← neg_sub, Int.natAbs_neg]

end OMA.R_oeis_a229005_R2_H3_R1
