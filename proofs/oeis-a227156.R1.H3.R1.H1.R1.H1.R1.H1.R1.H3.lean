import OMAReductions.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a227156

/-! Upper bounds via the Engelsma tables at https://math.mit.edu/~primegaps/tuples/ (admissible_112_640.txt, admissible_117_672.txt and admissible_145_864.txt). Verification due to worker j. -/

namespace OMA.P_A227156_tuple3

def witness (k d : ℕ) (X B : List ℕ) : Bool :=
  decide (X.length = k) && (decide X.Nodup && (decide (∀ z ∈ X, z ≤ d) &&
    (List.range (k+1)).all (fun p => if Nat.Prime p then
      X.all (fun z => decide (z%p ≠ B[p]?.getD 0 % p)) else true)))

theorem realize {k d : ℕ} (X B : List ℕ) (w : witness k d X B = true) :
    ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ d := by
  unfold witness at w
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at w
  obtain ⟨hc,hn,hb,hr⟩ := w
  let S := X.toFinset
  have cs : S.card = k := (List.toFinset_card_of_nodup hn).trans hc
  refine ⟨S.image (fun z : ℕ => (z:ℤ)),?_,?_,?_⟩
  · exact (card_image_iff.mpr (by intro a _ b _ e; exact Int.ofNat_injective e)).trans cs
  · intro p hp
    have miss : ∃ r : ℕ, ∀ z ∈ X, z % p ≠ r % p := by
      by_cases h : p ≤ k
      · have hn' := hr p (List.mem_range.mpr (by omega))
        simp only [if_pos hp,List.all_eq_true,decide_eq_true_eq] at hn'
        exact ⟨_,hn'⟩
      · have l : (S.image (fun z => z % p)).card < (range p).card := by
          rw [card_range]
          exact lt_of_le_of_lt card_image_le (by omega)
        obtain ⟨r,hrp,hm⟩ := exists_mem_notMem_of_card_lt_card l
        refine ⟨r,?_⟩
        intro z hz e
        rw [Nat.mod_eq_of_lt (mem_range.mp hrp)] at e
        exact hm (mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,e⟩)
    obtain ⟨r,h⟩ := miss
    refine ⟨r,?_⟩
    intro z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact h i (List.mem_toFinset.mp hi) (Nat.modEq_of_dvd he).symm
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := hb i (List.mem_toFinset.mp hi)
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem witness112 : ∃ H : Finset ℤ, H.card = 112 ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ 640 :=
  realize [0,6,10,12,22,24,36,40,42,46,54,60,64,66,76,82,84,90,94,102,106,112,124,126,130,132,136,144,150,160,166,180,186,190,192,196,202,204,214,216,220,232,234,244,246,262,264,270,274,276,280,292,300,306,312,322,334,336,340,342,346,354,364,370,372,376,384,390,396,402,406,412,414,420,424,430,432,442,444,454,456,462,466,474,480,484,490,496,502,504,510,516,522,540,544,546,550,556,570,574,582,586,592,594,600,606,610,612,622,634,636,640]
    [0,0,1,2,0,3,0,2,0,0,0,8,0,5,0,0,0,1,0,1,0,0,0,3,0,0,0,0,0,4,0,7,0,0,0,0,0,34,0,0,0,31,0,13,0,0,0,15,0,0,0,0,0,48,0,0,0,0,0,21,0,11,0,0,0,0,0,25,0,0,0,20,0,23,0,0,0,0,0,13,0,0,0,3,0,0,0,0,0,4,0,0,0,0,0,0,0,3,0,0,0,7,0,5,0,0,0,3,0,4,0,0,0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem witness117 : ∃ H : Finset ℤ, H.card = 117 ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ 672 :=
  realize [0,10,12,16,22,24,30,42,52,54,64,66,70,72,76,82,90,94,96,100,114,120,124,126,136,154,156,160,162,166,174,180,184,196,202,204,220,232,234,240,246,250,252,262,274,276,286,292,300,306,310,322,324,330,334,336,342,352,360,364,366,376,384,390,394,400,402,406,412,420,426,430,432,442,444,456,460,462,472,474,484,486,490,496,504,510,514,520,526,532,534,540,544,552,556,562,574,582,586,594,600,604,610,616,622,624,630,636,640,642,646,654,660,664,666,670,672]
    [0,0,1,2,0,3,0,4,0,0,0,7,0,8,0,0,0,6,0,17,0,0,0,17,0,0,0,0,0,19,0,6,0,0,0,0,0,21,0,0,0,17,0,6,0,0,0,38,0,0,0,0,0,51,0,0,0,0,0,28,0,23,0,0,0,0,0,11,0,0,0,28,0,5,0,0,0,0,0,1,0,0,0,9,0,0,0,0,0,3,0,0,0,0,0,0,0,7,0,0,0,1,0,2,0,0,0,8,0,1,0,0,0,2,0,0,0,0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem witness145 : ∃ H : Finset ℤ, H.card = 145 ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ 864 :=
  realize [0,8,12,18,20,24,32,38,42,48,54,68,74,84,90,92,98,104,110,120,122,132,140,144,150,152,158,162,174,180,182,194,204,210,218,222,224,228,242,248,252,258,260,270,272,284,288,294,302,308,314,318,320,330,332,348,350,354,360,362,374,378,384,390,392,398,404,414,434,438,440,444,452,468,474,480,482,488,494,500,512,518,522,528,530,540,552,554,558,560,570,582,584,588,594,600,612,614,620,624,638,642,644,650,662,668,672,678,684,690,692,698,704,710,714,720,722,728,734,738,750,752,764,768,770,774,780,782,788,792,794,798,804,812,818,822,824,830,840,848,852,854,858,860,864]
    [0,0,1,1,0,1,0,2,0,0,0,3,0,4,0,0,0,11,0,2,0,0,0,4,0,0,0,0,0,22,0,14,0,0,0,0,0,23,0,0,0,11,0,28,0,0,0,44,0,0,0,0,0,47,0,0,0,0,0,11,0,46,0,0,0,0,0,29,0,0,0,22,0,46,0,0,0,0,0,37,0,0,0,6,0,0,0,0,0,13,0,0,0,0,0,0,0,14,0,0,0,1,0,10,0,0,0,7,0,22,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,3,0,0,0,0,0,1,0,7,0,0,0,0,0,0] (by decide +kernel)

end OMA.P_A227156_tuple3

open OMA.P_A227156_tuple3

theorem OMA.solution : OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro k d h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact witness112
  · exact witness117
  · exact witness145
