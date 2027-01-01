import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! The eight ordered roots above 191 split into the first root and its seven successors
in the list. The numerical certificates contain 64 and 61 nodes respectively. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

open scoped BigOperators
open private SharpCheck.Inv from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(3114265530605764608, 1944653182753655077, [3967, 751, 191, 127, 73, 23, 11], 3967, 5)] : List (Nat × Nat × List Nat × Nat × Nat)),
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(1035327636504576, 646865033365771, [991, 191, 127, 73, 47, 23, 11], 991, 5),
      (1536292621910016, 960180084844651, [1471, 191, 127, 73, 47, 31, 11], 1471, 5),
      (3597730139187707904, 2246621007451474973, [4583, 751, 127, 73, 31, 23, 11], 4583, 6),
      (3297919294255398912, 2059361739538216531, [4201, 751, 127, 73, 31, 23], 4201, 5),
      (795281914331136, 496734904532141, [761, 191, 73, 47, 31, 23, 11], 761, 6),
      (2238378350122893312, 1397581604242669681, [2851, 751, 191, 127, 73, 11], 2851, 5),
      (6179870662295814144, 3859403707542103963, [7873, 751, 191, 73, 23, 11], 7873, 5)] : List (Nat × Nat × List Nat × Nat × Nat)),
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro first rest p hp large residue bound T allowed balance st member inv
  rcases List.mem_cons.mp member with hit | tail
  · exact first p hp large residue bound T allowed balance st (List.mem_cons.mpr (.inl hit)) inv
  · exact rest p hp large residue bound T allowed balance st tail inv

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
