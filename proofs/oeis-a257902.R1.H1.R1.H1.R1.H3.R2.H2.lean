import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1_H3_R2
import Mathlib

/- Each row lists the first 22 destinations and the resulting displacement
history in reverse order. The greedy specification checks every transition.
Injectivity locates every reference jump of size at most twelve in this table. -/
namespace KimberlingSeeds
open Finset OMA.S_oeis_a257902
open OMA.R_oeis_a257902_R1 (step_spec y_inj mem_snd)

lemma replay {u : ℤ} {n : ℕ} {a : ℤ} {A D : List ℤ}
    (hs : state 0 u n = (a :: A, D)) (v d : ℤ)
    (h : d = v-a ∧ 0 < v ∧ d ∉ D ∧ v ∉ a :: A ∧
      ∀ t ∈ Ico (1:ℤ) v, t ∈ a :: A ∨ t-a ∈ D) :
    state 0 u (n+1) = (v :: a :: A, d :: D) := by
  obtain ⟨hd,hv,hD,hA,hmin⟩ := h
  obtain ⟨⟨hpos,hdiff,hvert⟩,hsmall⟩ := step_spec (a :: A) D
  simp only [List.headD_cons] at hpos hvert hsmall
  have he : step (a :: A) D = d := by
    apply le_antisymm
    · exact hsmall d (by omega) hD (by rwa [show a+d = v by omega])
    · by_contra! hlt
      have hmem := hmin (a + step (a :: A) D) (mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [add_sub_cancel_left] at hmem
      exact hmem.elim hvert hdiff
  rw [state, hs]
  simp only [List.headD_cons, he, show a+d = v by omega]


private noncomputable def validate (goal : List ℤ) (a : ℤ) (A D : List ℤ) : List ℤ → Bool
  | [] => decide (D = goal)
  | v :: vs =>
    decide (0 < v ∧ v-a ∉ D ∧ v ∉ a :: A ∧
      ∀ t ∈ Ico (1:ℤ) v, t ∈ a :: A ∨ t-a ∈ D) &&
    validate goal v (a :: A) ((v-a) :: D) vs

private lemma sound {d : ℤ} {goal : List ℤ} (vs : List ℤ)
    {n : ℕ} {a : ℤ} {A D : List ℤ} (hs : state 0 d n = (a :: A,D))
    (h : validate goal a A D vs = true) :
    (state 0 d (n + vs.length)).2 = goal := by
  induction vs generalizing n a A D with
  | nil =>
    rw [validate,decide_eq_true_eq] at h
    simpa [hs] using h
  | cons v vs ih =>
    rw [validate,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.length_cons, show n+(vs.length+1) = n+1+vs.length by omega]
    exact ih (replay hs v (v-a) ⟨rfl,h.1⟩) h.2

lemma past (d : ℤ) (n i : ℕ) (hi : i ≤ n) :
    y 0 d i = ((state 0 d n).2.drop (n-i)).headD 0 := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases e : i = n+1
    · subst i
      rw [Nat.sub_self, List.drop_zero]
      rfl
    · rw [show n+1-i = (n-i)+1 by omega, OMA.R_oeis_a257902_R1.state_succ,
        List.drop_succ_cons]
      exact ih (by omega)

private def row : ℕ → List ℤ × List ℤ
  | 0 => ([1,3,2,5,9,4,10,6,11,8,15,7,16,14,22,12,23,17,27,13,25,18],
      [-7,12,-14,10,-6,11,-10,8,-2,9,-8,7,-3,5,-4,6,-5,4,3,-1,2,1,0])
  | 1 => ([2,1,4,8,3,9,5,10,7,14,6,15,13,21,11,22,16,26,12,24,17,30],
      [13,-7,12,-14,10,-6,11,-10,8,-2,9,-8,7,-3,5,-4,6,-5,4,3,-1,2,1])
  | 2 => ([1,4,2,6,3,8,7,13,5,12,20,9,18,11,21,15,10,22,33,14,27,17],
      [-10,13,-19,11,12,-5,-6,10,-7,9,-11,8,7,-8,6,-1,5,-3,4,-2,3,1,2])
  | 3 => ([1,3,2,6,4,9,5,11,8,15,7,16,10,18,13,23,12,24,14,25,38,17],
      [-21,13,11,-10,12,-11,10,-5,8,-6,9,-8,7,-3,6,-4,5,-2,4,-1,2,1,3])
  | 4 => ([1,3,2,5,10,4,11,6,12,8,16,7,17,9,18,15,13,24,14,26,19,32],
      [13,-7,12,-10,11,-2,-3,9,-8,10,-9,8,-4,6,-5,7,-6,5,3,-1,2,1,4])
  | 5 => ([1,3,2,5,9,4,10,6,13,7,15,8,17,14,12,22,11,23,34,16,29,19],
      [-10,13,-18,11,12,-11,10,-2,-3,9,-7,8,-6,7,-4,6,-5,4,3,-1,2,1,5])
  | 6 => ([1,3,2,5,9,4,11,7,12,6,14,23,8,18,10,21,19,16,28,15,29,13],
      [-16,14,-13,12,-3,-2,11,-8,10,-15,9,8,-6,5,-4,7,-5,4,3,-1,2,1,6])
  | 7 => ([1,3,2,5,9,4,10,6,11,8,16,7,17,15,24,12,23,13,25,14,27,19],
      [-8,13,-11,12,-10,11,-12,9,-2,10,-9,8,-3,5,-4,6,-5,4,3,-1,2,1,7])
  | 8 => ([1,3,2,5,9,4,10,6,11,8,15,7,16,14,24,12,23,13,25,18,31,17],
      [-14,13,-7,12,-10,11,-12,10,-2,9,-8,7,-3,5,-4,6,-5,4,3,-1,2,1,8])
  | 9 => ([1,3,2,5,9,4,10,6,11,8,15,7,17,25,12,23,13,26,14,28,19,31],
      [12,-9,14,-12,13,-10,11,-13,8,10,-8,7,-3,5,-4,6,-5,4,3,-1,2,1,9])
  | 10 => ([1,3,2,5,9,4,10,6,11,8,15,7,16,14,22,12,23,17,29,13,26,19],
      [-7,13,-16,12,-6,11,-10,8,-2,9,-8,7,-3,5,-4,6,-5,4,3,-1,2,1,10])
  | 11 => ([1,3,2,5,9,4,10,6,11,8,15,7,16,14,22,12,24,13,23,17,30,18],
      [-12,13,-6,10,-11,12,-10,8,-2,9,-8,7,-3,5,-4,6,-5,4,3,-1,2,1,11])
  | 12 => ([1,3,2,5,9,4,10,6,11,8,15,7,16,14,22,12,23,17,27,13,26,19],
      [-7,13,-14,10,-6,11,-10,8,-2,9,-8,7,-3,5,-4,6,-5,4,3,-1,2,1,12])
  | _ => ([],[])

private def lookup (u i : ℕ) : ℤ := ((row u).2.drop (22-i)).headD 0

private lemma verified (u : ℕ) (hu : u ≤ 12) :
    (state 0 (u:ℤ) 22).2 = (row u).2 := by
  have valid : ∀ a : Fin 13, validate (row a.val).2 0 [] [a.val] (row a.val).1 = true := by
    decide +kernel
  have size : ∀ a : Fin 13, (row a.val).1.length = 22 := by decide +kernel
  have hv := sound (d := (u:ℤ)) (row u).1 (n := 0) rfl (valid ⟨u,by omega⟩)
  have he : (row u).1.length = 22 := size ⟨u,by omega⟩
  rwa [he] at hv

private lemma read_entry {u i : ℕ} (hu : u ≤ 12) (hi : i ≤ 22) :
    y 0 (u:ℤ) i = lookup u i := by
  rw [past _ 22 _ hi, verified u hu]
  rfl

theorem small_runs (n j : ℕ) (_hj : 0 < j) (hjn : j < n)
    (hd : 0 < y 0 0 j) (hz : 0 < y 0 0 n) (hs : y 0 0 n ≤ 12) :
    ∃ k ≤ 2*n, y 0 (y 0 0 j) k = y 0 0 n := by
  have h0 : (state 0 0 22).2 = (row 0).2 := verified 0 (by decide)
  have hn : n ≤ 22 := by
    have mem : y 0 0 n ∈ (state 0 0 22).2 := by
      rw [h0]
      have h : ∀ t ∈ Icc (1:ℤ) 12, t ∈ (row 0).2 := by decide +kernel
      exact h _ (mem_Icc.mpr ⟨hz,hs⟩)
    obtain ⟨k,hk,he⟩ := (mem_snd 0 0 22 _).mp mem
    exact y_inj 0 0 he ▸ hk
  have hj' : j ≤ 22 := by omega
  have hd' : y 0 0 j ≤ 12 := by
    have h : ∀ i : Fin 23, lookup 0 i.val ≤ 12 := by decide +kernel
    exact (read_entry (u:=0) (by decide) hj').trans_le (h ⟨j,by omega⟩)
  let u := (y 0 0 j).toNat
  have hu : u ≤ 12 := by dsimp [u]; omega
  have hu' : (u : ℤ) = y 0 0 j := by dsimp [u]; omega
  have he : y 0 0 n = lookup 0 n := read_entry (u := 0) (by decide) hn
  have hits : ∀ d i : Fin 23, d.val ≤ 12 → 0 < lookup 0 i.val →
      ∃ k : Fin 23, k.val ≤ 2*i.val ∧ lookup d.val k.val = lookup 0 i.val := by
    decide +kernel
  obtain ⟨k,hk,heq⟩ := hits ⟨u,by omega⟩ ⟨n,by omega⟩ hu (he ▸ hz)
  refine ⟨k.val,hk,?_⟩
  rw [← hu', read_entry hu (by omega), he]
  exact heq

end KimberlingSeeds

theorem OMA.solution : OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H3_R2.H2 :=
  KimberlingSeeds.small_runs

