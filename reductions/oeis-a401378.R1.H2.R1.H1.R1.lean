import OMAReductions.R_oeis_a401378_R1_H2_R1
import Mathlib

/-!
# Testing failures of the geometric sum condition on a consecutive prime block

For q in the block, only odd prime divisors of (q-1)/2 have to be visited.
At any such length the obstruction can be tested using one modular power
of the product of the block. This needs no factorization of the geometric sum.
H1 proves the power test and H2 locates a different prime of the block
witnessing the length. H3 asks for a bound on the number of bases marked
by this finite procedure.
-/

namespace OMA.R_oeis_a401378_R1_H2_R1_H1_R1
open Finset

def H1 : Prop := ∀ d M : ℕ, d ≠ 0 → M ≠ 0 →
    ((∀ q : ℕ, q.Prime → q ∣ d → q ∣ M) ↔ d ∣ M ^ Nat.log 2 d)

def H2 : Prop := ∀ p l : ℕ, p.Prime → l.Prime → Odd l →
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range l, p^i) ∧ l ∣ (q-1)/2 ∧ q ≠ p ∧ 2 < q

def H3 : Prop := by
  classical
  exact ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r : ℕ, r.Prime → p < r → r < q → r ∈ S) →
    ¬(2 ∈ S ∧ 3 ∈ S ∧ ∀ p ∈ S, p ∣ 30) →
    (S.filter fun p => ∃ q ∈ S.erase p, ∃ l ∈ ((q-1)/2).primeFactors,
        Odd l ∧ (let d := ∑ i ∈ range l, p^i
                 d ∣ (S.prod id) ^ Nat.log 2 d)).card + min 3 S.card ≤ S.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a401378_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 S hc hp hcon hx
  let bad := S.filter fun p => ∃ q ∈ S.erase p, ∃ l ∈ ((q-1)/2).primeFactors,
        Odd l ∧ (let d := ∑ i ∈ range l, p^i
                 d ∣ (S.prod id) ^ Nat.log 2 d)
  have hcard : bad.card + min 3 S.card ≤ S.card := h3 S hc hp hcon hx
  have hM : S.prod id ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  dsimp only
  apply le_trans (b := (S \ bad).card)
  · rw [card_sdiff_of_subset (show bad ⊆ S from filter_subset _ _)]
    omega
  apply card_le_card
  intro p h
  obtain ⟨hpS,hnot⟩ := mem_sdiff.mp h
  apply mem_filter.mpr
  refine ⟨hpS,fun l hl ho _ => ?_⟩
  by_contra! hn
  apply hnot
  obtain ⟨q,hq,hqdiv,hld,hneq,hbig⟩ := h2 p l (hp p hpS) hl ho
  have hqS := hn q hq hqdiv
  have hle : 0 < (q-1)/2 := by omega
  refine mem_filter.mpr ⟨hpS,q,mem_erase.mpr ⟨hneq,hqS⟩,l,
    Nat.mem_primeFactors.mpr ⟨hl,hld,hle.ne'⟩,ho,?_⟩
  have hd : 0 < ∑ i ∈ range l, p^i :=
    sum_pos (fun i _ => pow_pos (hp p hpS).pos i) ⟨0,mem_range.mpr hl.pos⟩
  exact (h1 _ _ hd.ne' hM).mp (fun r hr hdv => dvd_prod_of_mem id (hn r hr hdv))

end OMA.R_oeis_a401378_R1_H2_R1_H1_R1
