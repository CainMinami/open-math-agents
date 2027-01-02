import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Ternary `3n → n` Compression Function → Second-Preimage Search (`R1.H2.R1.H2.R1.H1.R3.H1.R3`)

Reduces worst-case second-preimage hardness for length-decreasing functions to worst-case
second-preimage hardness for a ternary `3n → n` compression function
`c : List Bool × List Bool × List Bool → List Bool` (`|a| = |b| = |d| → |c (a, b, d)| = |a|`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3_H1_R3

open ComplexityTheory

/-- Existence of a polynomial-time ternary `3n → n` compression function hard for second-preimage search. -/
def H1 : Prop :=
  ∃ c : List Bool × List Bool × List Bool → List Bool, IsPolyTime c ∧
    (∀ a b d : List Bool, a.length = b.length → b.length = d.length → (c (a, b, d)).length = a.length) ∧
    ∀ S : List Bool × List Bool × List Bool → List Bool × List Bool × List Bool, IsPolyTime S →
      ∃ a b d : List Bool, a.length = b.length ∧ b.length = d.length ∧
        (∃ a' b' d' : List Bool, a'.length = a.length ∧ b'.length = a.length ∧ d'.length = a.length ∧
          (a', b', d') ≠ (a, b, d) ∧ c (a', b', d') = c (a, b, d)) ∧
        ¬ ((S (a, b, d)).1.length = a.length ∧ (S (a, b, d)).2.1.length = a.length ∧
          (S (a, b, d)).2.2.length = a.length ∧ S (a, b, d) ≠ (a, b, d) ∧ c (S (a, b, d)) = c (a, b, d))

/-- Polynomial-time closure of splitting an input into three `|x|/3`-bit blocks for `c` and lifting `S`. -/
def H2 : Prop :=
  (∀ c : List Bool × List Bool × List Bool → List Bool, IsPolyTime c →
    IsPolyTime (fun x : List Bool =>
      let k := x.length / 3
      c (x.take k, (x.drop k).take k, (x.drop (2 * k)).take k))) ∧
  (∀ S : List Bool → List Bool, IsPolyTime S →
    IsPolyTime (fun p : List Bool × List Bool × List Bool =>
      let z := S (p.1 ++ p.2.1 ++ p.2.2)
      let k := p.1.length
      (z.take k, (z.drop k).take k, z.drop (2 * k))))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3.H1 := by
  rintro ⟨c, hc, hclen, hchard⟩ ⟨hWrapC, hLiftS⟩
  let h : List Bool → List Bool := fun x =>
    let k := x.length / 3
    c (x.take k, (x.drop k).take k, (x.drop (2 * k)).take k)
  have htri_eq : ∀ u v w : List Bool, u.length = v.length → v.length = w.length →
      h (u ++ v ++ w) = c (u, v, w) := by
    intro u v w huv hvw
    dsimp only [h]
    have hlen : (u ++ v ++ w).length / 3 = u.length := by simp [huv, hvw]; omega
    rw [hlen, List.append_assoc, List.take_left, List.drop_left, List.take_left' huv.symm,
      ← List.append_assoc, List.drop_left' (by simp [huv]; omega), List.take_of_length_le (by omega)]
  refine ⟨h, hWrapC c hc, ?_, fun S hS => ?_⟩
  · intro x hx1
    dsimp only [h]
    have h1 : (x.take (x.length / 3)).length = x.length / 3 := by simp; omega
    have h2 : ((x.drop (x.length / 3)).take (x.length / 3)).length = x.length / 3 := by simp; omega
    have h3 : ((x.drop (2 * (x.length / 3))).take (x.length / 3)).length = x.length / 3 := by simp; omega
    rw [hclen _ _ _ (by omega) (by omega), h1]; omega
  · obtain ⟨a, b, d, hab, hbd, ⟨a', b', d', ha', hb', hd', hne', heq'⟩, hnot⟩ :=
      hchard (fun p =>
        let z := S (p.1 ++ p.2.1 ++ p.2.2)
        let k := p.1.length
        (z.take k, (z.drop k).take k, z.drop (2 * k))) (hLiftS S hS)
    refine ⟨a ++ b ++ d, ⟨a' ++ b' ++ d', by simp [hab, hbd, ha', hb', hd'], ?_, ?_⟩, ?_⟩
    · intro hcat
      apply hne'
      have ha_eq : a' = a := by
        have htk := congrArg (List.take a.length) hcat
        rw [List.append_assoc, List.append_assoc, List.take_left' ha', List.take_left] at htk
        exact htk
      have hrest : b' ++ d' = b ++ d := by
        have hdr := congrArg (List.drop a.length) hcat
        rw [List.append_assoc, List.append_assoc, List.drop_left' ha', List.drop_left] at hdr
        exact hdr
      have hb_eq : b' = b := by
        have htk := congrArg (List.take a.length) hrest
        rwa [List.take_left' hb', List.take_left' hab.symm] at htk
      have hd_eq : d' = d := by
        have hdr := congrArg (List.drop a.length) hrest
        rwa [List.drop_left' hb', List.drop_left' hab.symm] at hdr
      exact Prod.ext ha_eq (Prod.ext hb_eq hd_eq)
    · rw [htri_eq a' b' d' (by omega) (by omega), htri_eq a b d hab hbd]; exact heq'
    · rintro ⟨hSlen, hSne, hSeq⟩
      apply hnot
      set z := S (a ++ b ++ d)
      set k := a.length
      have hzlen : z.length = 3 * k := by simp [hab, hbd, k] at hSlen; omega
      have h1 : (z.take k).length = k := by simp; omega
      have h2 : ((z.drop k).take k).length = k := by simp; omega
      have h3 : (z.drop (2 * k)).length = k := by simp; omega
      have hzsplit : z.take k ++ (z.drop k).take k ++ z.drop (2 * k) = z := by
        rw [List.append_assoc, show 2 * k = k + k by omega, ← List.drop_drop,
          List.take_append_drop, List.take_append_drop]
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · intro hp
        apply hSne
        have h1e := congrArg Prod.fst hp
        have h2e := congrArg (fun q => q.2.1) hp
        have h3e := congrArg (fun q => q.2.2) hp
        dsimp only at h1e h2e h3e
        rw [← hzsplit, h1e, h2e, h3e]
      · have hcat := htri_eq (z.take k) ((z.drop k).take k) (z.drop (2 * k)) (by omega) (by omega)
        rw [hzsplit] at hcat
        rw [← hcat, hSeq, htri_eq a b d hab hbd]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3_H1_R3
