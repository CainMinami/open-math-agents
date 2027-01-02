import OMAReductions.R_oeis_a352976_R1_H2_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a352976 OMA.R_oeis_a352976_R1 OMA.R_oeis_a352976_R1_H2_R1.Recur

private theorem pc_mono {i j : ℕ} (le : i ≤ j) :
    i.primeCounting ≤ j.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  exact card_le_card (Nat.primesLE_mono le)

theorem OMA.solution : OMA.R_oeis_a352976_R1_H2_R1_H1_R1.H3 := by
  obtain ⟨K,N,_,bound⟩ := top_natural
  obtain ⟨T,forced⟩ := prime_and_row Nat.prime_two 8 (by decide)
  refine ⟨K+N,T+12,?_⟩
  intro n hn pos good
  constructor
  · intro x h
    have pn := pc_mono (show n ≤ 2*n by omega)
    have extra : N ≤ N*(2*n).primeCounting := by
      simpa using Nat.mul_le_mul_left N (show 1 ≤ (2*n).primeCounting by omega)
    rw [add_mul]
    by_cases hx : N ≤ x ∧ 0 < x
    · obtain ⟨m,att,maxima⟩ := record_exists hx.2
      obtain ⟨_,eq⟩ := record_size att maxima
      have sm : x ≤ m := (record_size att maxima).1
      have sub : Ioc 0 x \ (Ioc 0 x).image a ⊆ Ioc 0 m \ (Ioc 0 x).image a :=
        sdiff_subset_sdiff (Ioc_subset_Ioc_right sm) (Subset.refl _)
      have b := bound x hx.1 m att
      have c := Nat.mul_le_mul_left K (pc_mono h)
      have := card_le_card sub
      omega
    · have le : (Ioc 0 x \ (Ioc 0 x).image a).card ≤ x := by
        simpa using (card_le_card (show Ioc 0 x \ (Ioc 0 x).image a ⊆ Ioc 0 x from sdiff_subset))
      omega
  · intro x hx
    obtain ⟨l,u⟩ := mem_Ioc.mp hx
    have gap := forced x (by omega)
    dsimp only at gap
    have pc := pc_mono (show n ≤ x by omega)
    have cut := pc_mono (show (8+1)*x/(8*2) ≤ 3*n/4 by omega)
    omega
