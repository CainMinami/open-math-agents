import OMAReductions.R_oeis_a375281_R2_H1_R1_H1_R1
import Mathlib

open Nat Finset Filter OMA.S_oeis_a375281 OMA.R_oeis_a375281_R2

theorem OMA.solution : OMA.R_oeis_a375281_R2_H1_R1_H1_R1.H2 := by
  intro a lex gaps K
  have late {i q L : ℕ} (mem : q ∈ (a i).primeFactors) (big : (range L).sup a < q) :
      L ≤ i := by
    by_contra! h
    have le : a i ≤ (range L).sup a := le_sup (mem_range.mpr h)
    exact big.not_ge ((le_of_mem_primeFactors mem).trans le)
  have flip {n r : ℕ} (hr : r ∈ (a n).primeFactors)
      (top : (a n).primeFactors ⊆ primesLE r)
      (diff : (a n).primeFactors.card ≠ (primesLE r \ (a n).primeFactors).card) :
      ∃ j, (a j).primeFactors = primesLE r \ (a n).primeFactors := by
    obtain ⟨j, _, eq⟩ := complement lex hr top diff
    refine ⟨j, ?_⟩
    rw [eq]
    exact Nat.primeFactors_prod fun _ h => (mem_primesLE.mp (mem_sdiff.mp h).1).2
  induction K with
  | zero =>
    obtain ⟨N, hN⟩ := gaps 0
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨r, hr, _⟩ := hN n hn
    exact card_pos.mpr ⟨r, hr⟩
  | succ K ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := gaps ((range N).sup a)
    obtain ⟨P, hP⟩ := (tendsto_primeCounting.eventually
      (eventually_gt_atTop (2*(K+1)))).exists
    change 2*(K+1) < primeCounting P at hP
    rw [← primesLE_card_eq_primeCounting] at hP
    obtain ⟨D, hD⟩ := gaps (max P ((range M).sup a))
    refine ⟨D, fun n hn => ?_⟩
    by_contra! small
    obtain ⟨r, hr, top, q, hq, large⟩ := hD n hn
    have qr := (mem_primesLE.mp (mem_sdiff.mp hq).1).1
    have many : 2*(K+1) < (primesLE r).card :=
      hP.trans_le (card_le_card (primesLE_mono (by omega : P ≤ r)))
    have diff : (a n).primeFactors.card < (primesLE r \ (a n).primeFactors).card := by
      rw [card_sdiff_of_subset top]
      omega
    obtain ⟨j, hj⟩ := flip hr top diff.ne
    have jm : M ≤ j := late (q:=q) (by rw [hj]; exact hq) (by omega)
    obtain ⟨t, ht, top', p, hp, big⟩ := hM j jm
    have tr : t < r := by
      rw [hj] at ht
      obtain ⟨u,v⟩ := mem_sdiff.mp ht
      exact lt_of_le_of_ne (mem_primesLE.mp u).1 (fun e => v (e.symm ▸ hr))
    have drop : primesLE t \ (a j).primeFactors ⊂ (a n).primeFactors := by
      have sub : primesLE t \ (a j).primeFactors ⊆ (a n).primeFactors := by
        intro x hx
        obtain ⟨xt,xj⟩ := mem_sdiff.mp hx
        rw [hj] at xj
        by_contra xn
        exact xj (mem_sdiff.mpr ⟨primesLE_mono tr.le xt, xn⟩)
      exact (ssubset_iff_of_subset sub).mpr ⟨r,hr, fun h =>
        tr.not_ge (mem_primesLE.mp (mem_sdiff.mp h).1).1⟩
    have less := card_lt_card drop
    rw [← hj] at diff
    obtain ⟨i, hi⟩ := flip ht top' (less.trans diff).ne'
    have ni : N ≤ i := late (q:=p) (by rw [hi]; exact hp) big
    have h := hN i ni
    rw [hi] at h
    omega
