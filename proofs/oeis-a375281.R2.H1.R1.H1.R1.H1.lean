import OMAReductions.R_oeis_a375281_R2_H1_R1_H1_R1
import Mathlib

open Nat Finset OMA.S_oeis_a375281 OMA.R_oeis_a375281_R2

theorem OMA.solution : OMA.R_oeis_a375281_R2_H1_R1_H1_R1.H1 := by
  intro a lex B miss L
  have avoid (p : ℕ) (hp : p.Prime) (bp : B ≤ p) :
      ∃ N : ℕ, ∀ n ≥ N, ¬ Adj (a n) (primorial p) := by
    by_contra! freq
    obtain ⟨i, hi⟩ := frequent_neighbor lex (primorial_pos p) freq
    exact miss p bp hp i hi
  obtain ⟨p, lb, hp⟩ := Nat.exists_infinite_primes (max B L)
  obtain ⟨q, pq, hq⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨M, hM⟩ := avoid p hp (by omega)
  obtain ⟨N, hN⟩ := avoid q hq (by omega)
  have lt : (primesLE p).card < (primesLE q).card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (primesLE_mono (by omega : p ≤ q))).mpr ?_
    exact ⟨q, mem_primesLE.mpr ⟨le_rfl,hq⟩, fun h => by
      have := (mem_primesLE.mp h).1
      omega⟩
  refine ⟨max M N, ?_⟩
  intro n hn
  by_contra fail
  have equal (c : ℕ) (hc : L ≤ c) (no : ¬ Adj (a n) (primorial c)) :
      (a n).primeFactors.card = (primesLE c).card := by
    by_contra ne
    apply no
    rw [adjacency (lex.1.1 n) (primorial_pos c), primeFactors_primorial]
    refine ⟨ne, ?_⟩
    by_cases sub : (a n).primeFactors ⊆ primesLE c
    · exact ⟨c, Finset.union_eq_right.mpr sub⟩
    obtain ⟨s, hs, out⟩ := Finset.not_subset.mp sub
    have cs : c < s := lt_of_not_ge fun h =>
      out (mem_primesLE.mpr ⟨h, prime_of_mem_primeFactors hs⟩)
    have hex : (a n).primeFactors.Nonempty := ⟨s, hs⟩
    let r := (a n).primeFactors.max' hex
    have hr : r ∈ (a n).primeFactors := max'_mem _ hex
    have top : (a n).primeFactors ⊆ primesLE r :=
      fun _ h => mem_primesLE.mpr ⟨le_max' _ _ h, prime_of_mem_primeFactors h⟩
    have cr : c ≤ r := cs.le.trans (le_max' _ _ hs)
    refine ⟨r, Subset.antisymm (union_subset top (primesLE_mono cr)) ?_⟩
    intro t ht
    by_cases has : t ∈ (a n).primeFactors
    · exact mem_union_left _ has
    have tl : t ≤ L := le_of_not_gt fun h =>
      fail ⟨r, hr, top, t, mem_sdiff.mpr ⟨ht,has⟩, h⟩
    exact mem_union_right _ (mem_primesLE.mpr ⟨tl.trans hc, (mem_primesLE.mp ht).2⟩)
  exact lt.ne ((equal p (by omega) (hM n (by omega))).symm.trans
    (equal q (by omega) (hN n (by omega))))
