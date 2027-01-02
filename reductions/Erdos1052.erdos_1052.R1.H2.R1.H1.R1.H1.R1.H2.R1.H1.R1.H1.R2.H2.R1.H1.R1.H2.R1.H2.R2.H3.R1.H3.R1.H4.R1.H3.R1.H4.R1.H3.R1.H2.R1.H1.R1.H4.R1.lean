import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

/-!
Close 6 of 9 direct children of the 1123 state via `W281Red.of_check`, reducing cleanly to its 3 largest child states (1951, 1523, 1823).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private W281Red.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
open W281Red (of_check)

private abbrev Covers := W281Red.Covers
private abbrev S := ℕ × ℕ × List ℕ × ℕ × ℕ

private theorem nilCov : ∀ z ∈ ([] : List S), Covers z := by simp

private theorem consCov {x : S} {xs : List S} (h : Covers x)
    (hs : ∀ z ∈ xs, Covers z) : ∀ z ∈ x :: xs, Covers z := by
  intro z hz
  rcases List.mem_cons.mp hz with e | e
  · exact e.symm ▸ h
  · exact hs z e

private theorem c0 : Covers (55689071251616169984,34780419581498584871,[2063,1123,367,127,61,19],2063,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c1 : Covers (79000775496478752768,49346722304918253959,[2927,1123,367,127,43,19],2927,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c2 : Covers (111378142503232339968,69577698309667794359,[4127,1123,367,127,61,19],4127,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c3 : Covers (148504190004309786624,92775884128447267351,[5503,1123,367,127,61,19],5503,5) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c4 : Covers (165772119074578366464,103565737997647022231,[6143,1123,367,127,61,43,19],6143,6) := by
  refine of_check nilCov ?_
  decide +kernel

private theorem c5 : Covers (181798915742921392128,113580071119998044729,[6737,367,127,61,43,19],6737,6) := by
  refine of_check nilCov ?_
  decide +kernel

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    SharpCheck.Inv T 52667183664319168512 32892195154388627767 [1951, 1123, 367, 127, 43, 19] 1951 5 → False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    SharpCheck.Inv T 41119256098577055744 25676480379361291691 [1523, 1123, 367, 61, 43, 19] 1523 6 → False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    SharpCheck.Inv T 49213597850265452544 30734224380548676791 [1823, 1123, 367, 127, 61, 43] 1823 6 → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3
  have h1' : Covers (52667183664319168512,32892195154388627767,[1951,1123,367,127,43,19],1951,5) := h1
  have h2' : Covers (41119256098577055744,25676480379361291691,[1523,1123,367,61,43,19],1523,6) := h2
  have h3' : Covers (49213597850265452544,30734224380548676791,[1823,1123,367,127,61,43],1823,6) := h3
  change Covers (26981139172294656,16859146670624617,[1123,367,127,61,43,19],1123,5)
  refine of_check (consCov h2' (consCov h3' (consCov h1' (consCov c0 (consCov c1 (consCov c2 (consCov c3 (consCov c4 (consCov c5 nilCov))))))))) ?_
  decide +kernel

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
