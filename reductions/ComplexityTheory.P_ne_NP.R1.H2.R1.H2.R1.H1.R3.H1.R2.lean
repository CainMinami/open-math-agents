import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Merkle-Damgård `2n → n` Compression Function → Second-Preimage Search (`R1.H2.R1.H2.R1.H1.R3.H1.R2`)

Reduces worst-case second-preimage hardness for length-decreasing functions to worst-case
second-preimage hardness for a `2n → n` Merkle-Damgård compression function
`c : List Bool × List Bool → List Bool` (`|a| = |b| → |c (a, b)| = |a|`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3_H1_R2

open ComplexityTheory

/-- Existence of a polynomial-time `2n → n` compression function hard for worst-case second-preimage search. -/
def H1 : Prop :=
  ∃ c : List Bool × List Bool → List Bool, IsPolyTime c ∧
    (∀ a b : List Bool, a.length = b.length → (c (a, b)).length = a.length) ∧
    ∀ S : List Bool × List Bool → List Bool × List Bool, IsPolyTime S →
      ∃ a b : List Bool, a.length = b.length ∧
        (∃ a' b' : List Bool, a'.length = a.length ∧ b'.length = a.length ∧
          (a', b') ≠ (a, b) ∧ c (a', b') = c (a, b)) ∧
        ¬ ((S (a, b)).1.length = a.length ∧ (S (a, b)).2.length = a.length ∧
          S (a, b) ≠ (a, b) ∧ c (S (a, b)) = c (a, b))

/-- Polynomial-time closure of splitting an input into two `|x|/2`-bit halves for `c` and lifting `S`. -/
def H2 : Prop :=
  (∀ c : List Bool × List Bool → List Bool, IsPolyTime c →
    IsPolyTime (fun x : List Bool =>
      c (x.take (x.length / 2), (x.drop (x.length / 2)).take (x.length / 2)))) ∧
  (∀ S : List Bool → List Bool, IsPolyTime S →
    IsPolyTime (fun p : List Bool × List Bool =>
      let z := S (p.1 ++ p.2)
      (z.take p.1.length, z.drop p.1.length)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3.H1 := by
  rintro ⟨c, hc, hclen, hchard⟩ ⟨hWrapC, hLiftS⟩
  let h : List Bool → List Bool := fun x =>
    c (x.take (x.length / 2), (x.drop (x.length / 2)).take (x.length / 2))
  have hhalf_eq : ∀ u v : List Bool, u.length = v.length → h (u ++ v) = c (u, v) := by
    intro u v huv
    dsimp only [h]
    have hlen : (u ++ v).length / 2 = u.length := by simp [huv]; omega
    rw [hlen, List.take_left, List.drop_left, List.take_of_length_le (by omega)]
  refine ⟨h, hWrapC c hc, ?_, fun S hS => ?_⟩
  · intro x hx1
    dsimp only [h]
    have h1 : (x.take (x.length / 2)).length = x.length / 2 := by simp; omega
    have h2 : ((x.drop (x.length / 2)).take (x.length / 2)).length = x.length / 2 := by simp; omega
    rw [hclen _ _ (by omega), h1]; omega
  · obtain ⟨a, b, hab, ⟨a', b', ha', hb', hne', heq'⟩, hnot⟩ :=
      hchard (fun p => let z := S (p.1 ++ p.2); (z.take p.1.length, z.drop p.1.length)) (hLiftS S hS)
    refine ⟨a ++ b, ⟨a' ++ b', by simp [hab, ha', hb'], ?_, ?_⟩, ?_⟩
    · intro hcat
      apply hne'
      have ha_eq : a' = a := by
        have htk := congrArg (List.take a.length) hcat
        rwa [List.take_left' ha', List.take_left] at htk
      have hb_eq : b' = b := by
        have hdr := congrArg (List.drop a.length) hcat
        rwa [List.drop_left' ha', List.drop_left] at hdr
      exact Prod.ext ha_eq hb_eq
    · rw [hhalf_eq a' b' (by omega), hhalf_eq a b hab]; exact heq'
    · rintro ⟨hSlen, hSne, hSeq⟩
      apply hnot
      have hlen2 : (S (a ++ b)).length = a.length + a.length := by simp [hab] at hSlen; omega
      have h1 : ((S (a ++ b)).take a.length).length = a.length := by simp; omega
      have h2 : ((S (a ++ b)).drop a.length).length = a.length := by simp; omega
      refine ⟨h1, h2, ?_, ?_⟩
      · intro hp
        apply hSne
        have hfst := congrArg Prod.fst hp
        have hsnd := congrArg Prod.snd hp
        dsimp only at hfst hsnd
        rw [← List.take_append_drop a.length (S (a ++ b)), hfst, hsnd]
      · have hcat := hhalf_eq ((S (a ++ b)).take a.length) ((S (a ++ b)).drop a.length) (by omega)
        rw [List.take_append_drop] at hcat
        rw [← hcat, hSeq, hhalf_eq a b hab]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3_H1_R2
