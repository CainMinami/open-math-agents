import OMAReductions.R_oeis_a352976_R1_H2_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a352976 OMA.R_oeis_a352976_R1 OMA.R_oeis_a352976_R1_H2_R1.Recur

private theorem pending {j p x : ℕ} (hj : 1 ≤ j) (hp : p.Prime)
    (par : p ∣ max (a j) (a (j+1)))
    (hole : x ∈ Ioc 0 (j+1) \ (Ioc 0 (j+1)).image a) (dx : p ∣ x) :
    a (j+2) ∈ Ioc 0 x \ (Ioc 0 x).image a := by
  obtain ⟨mem,free⟩ := mem_sdiff.mp hole
  obtain ⟨pos,le⟩ := mem_Ioc.mp mem
  have fresh : ∀ i, 1 ≤ i → i ≤ j+1 → a i ≠ x := by
    intro i hi bound eq
    exact free (mem_image.mpr ⟨i,mem_Ioc.mpr ⟨hi,bound⟩,eq⟩)
  have out : a (j+2) ≤ x := by
    obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
    rw [max_comm] at par
    exact candidate (n := k) hp pos
      (fun h => by obtain ⟨i,hi,b,e⟩ := (mem_terms _ _).mp h; exact fresh i hi b e) par dx
  refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨a_pos _ (by omega),out⟩,?_⟩
  intro used
  obtain ⟨i,hi,eq⟩ := mem_image.mp used
  have hh := mem_Ioc.mp hi
  have := a_injective eq
  omega

theorem OMA.solution : OMA.R_oeis_a352976_R1_H2_R1_H1_R1.H2 := by
  intro p n m M S hp cap active
  let W (j : ℕ) := (Ioc 0 (j+1) \ (Ioc 0 (j+1)).image a) ∩
    (((j+1)/p).primesLE.image (p * ·))
  let R (j q : ℕ) := p*q ∈ W j
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_mul_le_card_mul R
  · intro j hj
    obtain ⟨_,top,_,b⟩ := active j hj
    have sub : W j ⊆ (bipartiteAbove R n.primesLE j).image (p * ·) := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
      obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hq
      have small : q ≤ n := by
        have up := (Nat.le_div_iff_mul_le hp.pos).mp le
        have := Nat.mul_le_mul_left q hp.two_le
        omega
      exact mem_image.mpr ⟨q,(mem_bipartiteAbove R).mpr
        ⟨Nat.mem_primesLE.mpr ⟨small,prime⟩,hx⟩,rfl⟩
    exact b.trans ((card_le_card sub).trans card_image_le)
  · intro q _
    let F := bipartiteBelow R S q
    by_cases nonempty : F.Nonempty
    · obtain ⟨j,hj⟩ := nonempty
      have js : j ∈ S := ((mem_bipartiteBelow R).mp hj).1
      have hr : p*q ∈ W j := ((mem_bipartiteBelow R).mp hj).2
      have upper := (mem_Ioc.mp (mem_sdiff.mp (mem_inter.mp hr).1).1).2
      have small := upper.trans (active j js).2.1
      let g (i : ℕ) := a (i+2)
      have inj : Function.Injective g := by
        intro i k eq
        exact Nat.add_right_cancel (a_injective eq)
      have sub : F.image g ⊆ Ioc 0 (p*q) \ (Ioc 0 (p*q)).image a := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        have rel : p*q ∈ W i := ((mem_bipartiteBelow R).mp hi).2
        obtain ⟨pos,_,par,_⟩ := active i ((mem_bipartiteBelow R).mp hi).1
        exact pending pos hp par (mem_inter.mp rel).1 (dvd_mul_right p q)
      have b := (card_le_card sub).trans (cap _ small)
      rwa [card_image_of_injective F inj] at b
    · change F.card ≤ M
      rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty]
      exact Nat.zero_le _
