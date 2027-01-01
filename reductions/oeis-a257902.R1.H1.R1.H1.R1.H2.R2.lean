import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1
import Mathlib

/-!
A transport inequality for Kimberling's distinct-differences walk.
We use the greedy specification and injectivity from the first reduction.
If a positive jump z is absent, every origin of a jump at least z must
translate by z into an earlier visited vertex. Taking the indicator of
[13z/5,17z/5] separates this condition into two distribution estimates.
-/

namespace OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R2

open OMA.S_oeis_a257902 Finset
open OMA.R_oeis_a257902_R1 (step_spec)

/-- A missing jump forces domination of every nonnegative test function. -/
def H1 : Prop :=
  ∀ z : ℤ, 0 < z → ∀ N : ℕ, (∀ j ≤ N, y 0 0 j ≠ z) → ∀ W : ℤ → ℕ,
    (∑ i ∈ (range N).filter (fun i => z ≤ y 0 0 (i+1)), W (x 0 0 i + z)) ≤
      ∑ j ∈ range N, W (x 0 0 j)

/-- Upper bound on visits to the upper interval before time 3z. -/
def H2 : Prop :=
  ∀ z : ℤ, 15 ≤ z →
    5 * ((range (3*z.toNat)).filter (fun j =>
      13*z ≤ 5*x 0 0 j ∧ 5*x 0 0 j ≤ 17*z)).card ≤ 2*z.toNat

/-- Lower bound on large upward steps launched in the lower interval. -/
def H3 : Prop :=
  ∀ z : ℤ, 15 ≤ z →
    2*z.toNat < 5 * ((range (3*z.toNat)).filter (fun i =>
      z ≤ y 0 0 (i+1) ∧ 8*z ≤ 5*x 0 0 i ∧ 5*x 0 0 i ≤ 12*z)).card

lemma replay {n : ℕ} {a : ℤ} {A D : List ℤ}
    (hs : state 0 0 n = (a :: A, D)) (v d : ℤ)
    (h : d = v-a ∧ 0 < v ∧ d ∉ D ∧ v ∉ a :: A ∧
      ∀ t ∈ Ico (1:ℤ) v, t ∈ a :: A ∨ t-a ∈ D) :
    state 0 0 (n+1) = (v :: a :: A, d :: D) := by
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

lemma last_value {n : ℕ} {A D : List ℤ} {d : ℤ}
    (hs : state 0 0 n = (A,d :: D)) : y 0 0 n = d := by
  simp [y,hs]

set_option maxHeartbeats 2000000 in
lemma seed (z : ℤ) (hz : 0 < z) (hu : z ≤ 14) : ∃ j ≤ 3*z.toNat, y 0 0 j = z := by
  have h0 : state 0 0 0 = ([0],[0]) := rfl
  have h1 := replay h0 1 1 (by decide +kernel)
  have h2 := replay h1 3 2 (by decide +kernel)
  have h3 := replay h2 2 (-1) (by decide +kernel)
  have h4 := replay h3 5 3 (by decide +kernel)
  have h5 := replay h4 9 4 (by decide +kernel)
  have h6 := replay h5 4 (-5) (by decide +kernel)
  have h7 := replay h6 10 6 (by decide +kernel)
  have h8 := replay h7 6 (-4) (by decide +kernel)
  have h9 := replay h8 11 5 (by decide +kernel)
  have h10 := replay h9 8 (-3) (by decide +kernel)
  have h11 := replay h10 15 7 (by decide +kernel)
  have h12 := replay h11 7 (-8) (by decide +kernel)
  have h13 := replay h12 16 9 (by decide +kernel)
  have h14 := replay h13 14 (-2) (by decide +kernel)
  have h15 := replay h14 22 8 (by decide +kernel)
  have h16 := replay h15 12 (-10) (by decide +kernel)
  have h17 := replay h16 23 11 (by decide +kernel)
  have h18 := replay h17 17 (-6) (by decide +kernel)
  have h19 := replay h18 27 10 (by decide +kernel)
  have h20 := replay h19 13 (-14) (by decide +kernel)
  have h21 := replay h20 25 12 (by decide +kernel)
  have h22 := replay h21 18 (-7) (by decide +kernel)
  have h23 := replay h22 31 13 (by decide +kernel)
  have h24 := replay h23 19 (-12) (by decide +kernel)
  have h25 := replay h24 33 14 (by decide +kernel)
  interval_cases z
  · exact ⟨1,by decide,last_value h1⟩
  · exact ⟨2,by decide,last_value h2⟩
  · exact ⟨4,by decide,last_value h4⟩
  · exact ⟨5,by decide,last_value h5⟩
  · exact ⟨9,by decide,last_value h9⟩
  · exact ⟨7,by decide,last_value h7⟩
  · exact ⟨11,by decide,last_value h11⟩
  · exact ⟨15,by decide,last_value h15⟩
  · exact ⟨13,by decide,last_value h13⟩
  · exact ⟨19,by decide,last_value h19⟩
  · exact ⟨17,by decide,last_value h17⟩
  · exact ⟨21,by decide,last_value h21⟩
  · exact ⟨23,by decide,last_value h23⟩
  · exact ⟨25,by decide,last_value h25⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257902_R1_H1_R1_H1_R1.H2 := by
  intro transport upper lower z hz
  by_cases h : z ≤ 14
  · exact seed z hz h
  have hz' : 15 ≤ z := by omega
  by_contra! missing
  have ht := transport z hz (3*z.toNat) missing
    (fun v => if 13*z ≤ 5*v ∧ 5*v ≤ 17*z then 1 else 0)
  have shift (v : ℤ) :
      (13*z ≤ 5*(v+z) ∧ 5*(v+z) ≤ 17*z) ↔ (8*z ≤ 5*v ∧ 5*v ≤ 12*z) := by omega
  simp only [shift, sum_boole, Nat.cast_id, filter_filter] at ht
  have hu := upper z hz'
  have hl := lower z hz'
  omega

end OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R2

