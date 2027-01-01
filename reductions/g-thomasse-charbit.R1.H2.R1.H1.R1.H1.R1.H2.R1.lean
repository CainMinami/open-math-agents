import OMAReductions.R_g_thomasse_charbit_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Smallest induced sets meeting the degree threshold

Credit: @ckpxgfnksd-max
Source: https://arxiv.org/abs/2612.20914
Large-order subproblem by @EHRobinson, after @qixingyiguan:
https://github.com/lefttosolve2/open-math-agents/pull/402283

Take a smallest nonempty set C with t times every internal degree at
least |C|. Every proper nonempty U has a vertex with insufficient degree
inside U. That same vertex sends more than (|C|-|U|)/t arcs across the cut.

Deleting a single z shows more. Every z receives an arc from a vertex of
the same minimum internal degree k+1, and tk+2 ≤ |C| ≤ t(k+1).
This excludes order 1 modulo t. Only oriented cores larger than t+1
remain, separated by whether the last bound is tight.
-/

namespace OMA.R_g_thomasse_charbit_R1_H2_R1_H1_R1_H1_R1_H2_R1
open Finset

private theorem cut {N t : ℕ} (D : Fin N → Finset (Fin N))
    (C U : Finset (Fin N))
    (dense : ∀ v ∈ C, C.card ≤ t*(D v ∩ C).card)
    (sub : U ⊆ C) (small : U.card < C.card)
    (bad : ¬ ∀ v ∈ U, U.card ≤ t*(D v ∩ U).card) :
    ∃ v ∈ U, t*(D v ∩ U).card < U.card ∧
      C.card - U.card < t*(D v ∩ (C \ U)).card := by
  push Not at bad
  obtain ⟨v,hv,low⟩ := bad
  refine ⟨v,hv,low,?_⟩
  have cov : D v ∩ C ⊆ (D v ∩ U) ∪ (D v ∩ (C \ U)) := by
    intro w hw
    obtain ⟨hd,hc⟩ := mem_inter.mp hw
    by_cases h : w ∈ U
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hd,h⟩))
    exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hd,mem_sdiff.mpr ⟨hc,h⟩⟩))
  have b := (dense v (sub hv)).trans
    (Nat.mul_le_mul_left t ((card_le_card cov).trans (card_union_le _ _)))
  rw [Nat.mul_add] at b
  omega

private theorem critical {N t : ℕ} (D : Fin N → Finset (Fin N))
    (C : Finset (Fin N)) (large : 1 < C.card)
    (dense : ∀ v ∈ C, C.card ≤ t*(D v ∩ C).card)
    (minimal : ∀ U ⊆ C, U.Nonempty → U.card < C.card →
      ¬ ∀ v ∈ U, U.card ≤ t*(D v ∩ U).card)
    (z : Fin N) (hz : z ∈ C) :
    ∃ v ∈ C, z ∈ D v ∧ t*((D v ∩ C).card - 1)+2 ≤ C.card := by
  have sz := card_erase_of_mem hz
  have neg := minimal (C.erase z) (erase_subset _ _) (card_pos.mp (by omega)) (by omega)
  push Not at neg
  obtain ⟨v,hv,low⟩ := neg
  have vc := (mem_erase.mp hv).2
  have h := dense v vc
  have eq : D v ∩ C.erase z = (D v ∩ C).erase z := by
    ext x
    simp only [mem_inter, mem_erase]
    tauto
  rw [eq] at low
  by_cases mem : z ∈ D v ∩ C
  · rw [card_erase_of_mem mem] at low
    exact ⟨v,vc,(mem_inter.mp mem).1,by omega⟩
  rw [erase_eq_of_notMem mem] at low
  omega

def H1 : Prop :=
  ∀ (t N d : ℕ), 5 ≤ t → t+3 < N → N ≤ t*d → ¬ N ≤ (t+1)*((t+1+4)/2) →
    ∀ D : Fin N → Finset (Fin N), (∀ v, (D v).card = d) →
    ∀ (C : Finset (Fin N)) (k : ℕ), t+1 < C.card →
    t*k+2 ≤ C.card → C.card = t*(k+1) →
    (∀ v ∈ C, C.card ≤ t*(D v ∩ C).card) →
    (∀ v ∈ C, ∀ w ∈ C, w ∈ D v → v ∉ D w) →
    (∀ z ∈ C, ∃ v ∈ C, z ∈ D v ∧ (D v ∩ C).card = k+1) →
    (∀ U ⊆ C, U.Nonempty → U.card < C.card →
      ∃ v ∈ U, t*(D v ∩ U).card < U.card ∧
        C.card - U.card < t*(D v ∩ (C \ U)).card) →
    ∃ (S : Finset (Fin N)) (p : Fin N → Fin N), S.Nonempty ∧ S.card ≤ t+1 ∧
      ∀ v ∈ S, p v ∈ S ∧ p v ∈ D v

def H2 : Prop :=
  ∀ (t N d : ℕ), 5 ≤ t → t+3 < N → N ≤ t*d → ¬ N ≤ (t+1)*((t+1+4)/2) →
    ∀ D : Fin N → Finset (Fin N), (∀ v, (D v).card = d) →
    ∀ (C : Finset (Fin N)) (k : ℕ), t+1 < C.card →
    t*k+2 ≤ C.card → C.card < t*(k+1) →
    (∀ v ∈ C, C.card ≤ t*(D v ∩ C).card) →
    (∀ v ∈ C, ∀ w ∈ C, w ∈ D v → v ∉ D w) →
    (∀ z ∈ C, ∃ v ∈ C, z ∈ D v ∧ (D v ∩ C).card = k+1) →
    (∀ U ⊆ C, U.Nonempty → U.card < C.card →
      ∃ v ∈ U, t*(D v ∩ U).card < U.card ∧
        C.card - U.card < t*(D v ∩ (C \ U)).card) →
    ∃ (S : Finset (Fin N)) (p : Fin N → Fin N), S.Nonempty ∧ S.card ≤ t+1 ∧
      ∀ v ∈ S, p v ∈ S ∧ p v ∈ D v

theorem main : H1 → H2 → OMA.R_g_thomasse_charbit_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro tight slack t N d ht hn hd hbig D reg
  let good := fun C : Finset (Fin N) =>
    C.Nonempty ∧ ∀ v ∈ C, C.card ≤ t*(D v ∩ C).card
  have full : good univ := by
    refine ⟨⟨⟨0,by omega⟩,mem_univ _⟩,?_⟩
    intro v _
    simpa [reg] using hd
  have pool : (univ.filter good).Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,full⟩⟩
  obtain ⟨C,hC,least⟩ := exists_min_image _ Finset.card pool
  obtain ⟨ne,dense⟩ := (mem_filter.mp hC).2
  by_cases short : C.card ≤ t+1
  · have step : ∀ v : Fin N, ∃ w, v ∈ C → w ∈ C ∧ w ∈ D v := by
      intro v
      by_cases hv : v ∈ C
      · have pos := card_pos.mpr ne
        have deg := dense v hv
        have non : 0 < (D v ∩ C).card := by
          by_contra! h
          rw [show (D v ∩ C).card = 0 by omega, mul_zero] at deg
          omega
        obtain ⟨w,hw⟩ := card_pos.mp non
        exact ⟨w,fun _ => (mem_inter.mp hw).symm⟩
      exact ⟨v,fun h => (hv h).elim⟩
    choose p hp using step
    exact ⟨C,p,ne,short,hp⟩
  by_cases pair : ∃ v ∈ C, ∃ w ∈ C, w ∈ D v ∧ v ∈ D w
  · obtain ⟨v,_,w,_,vw,wv⟩ := pair
    refine ⟨{v,w},fun x => if x = v then w else v,⟨v,by simp⟩,?_,?_⟩
    · have h := card_insert_le v ({w} : Finset (Fin N))
      rw [card_singleton] at h
      omega
    intro x hx
    by_cases h : x = v
    · subst x
      simp [vw]
    have xw : x = w := by simpa [h] using hx
    simp only [if_neg h]
    exact ⟨by simp,by rw [xw]; exact wv⟩
  have orient : ∀ v ∈ C, ∀ w ∈ C, w ∈ D v → v ∉ D w :=
    fun v hv w hw a b => pair ⟨v,hv,w,hw,a,b⟩
  have minimal : ∀ U ⊆ C, U.Nonempty → U.card < C.card →
      ¬ ∀ v ∈ U, U.card ≤ t*(D v ∩ U).card := by
    intro U _ hu lt ok
    exact lt.not_ge (least U (mem_filter.mpr ⟨mem_univ _,hu,ok⟩))
  have cuts := fun U sub hu lt => cut D C U dense sub lt (minimal U sub hu lt)
  have pick := critical D C (by omega) dense minimal
  obtain ⟨z,hz⟩ := ne
  obtain ⟨v,hv,_,low⟩ := pick z hz
  let k := (D v ∩ C).card - 1
  have pos := dense v hv
  have nz : 0 < (D v ∩ C).card := by
    by_contra! h
    rw [show (D v ∩ C).card = 0 by omega, mul_zero] at pos
    omega
  have upper : C.card ≤ t*(k+1) := by
    rwa [show k+1 = (D v ∩ C).card by omega]
  change t*k+2 ≤ C.card at low
  have cover : ∀ z ∈ C, ∃ v ∈ C, z ∈ D v ∧ (D v ∩ C).card = k+1 := by
    intro x hx
    obtain ⟨w,hw,edge,lb⟩ := pick x hx
    refine ⟨w,hw,edge,?_⟩
    have ub := dense w hw
    by_cases h : (D w ∩ C).card ≤ k
    · have := Nat.mul_le_mul_left t h
      omega
    by_contra! high
    have := Nat.mul_le_mul_left t (show k+1 ≤ (D w ∩ C).card-1 by omega)
    omega
  rcases upper.eq_or_lt with h|h
  · exact tight t N d ht hn hd hbig D reg C k (by omega) low h dense orient cover cuts
  exact slack t N d ht hn hd hbig D reg C k (by omega) low h dense orient cover cuts

end OMA.R_g_thomasse_charbit_R1_H2_R1_H1_R1_H1_R1_H2_R1
