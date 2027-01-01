import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2
import Mathlib
-- Credit: @Zauberio

namespace NAE3SATH4Proof

private lemma beq_not_eq_not_beq (a b : Bool) : (a == !b) = !(a == b) := by
  cases a <;> cases b <;> rfl

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2.H4 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2.H4
  intro L C un lt clP fm R lb F
  have hun : ∀ u rest : List Bool,
      un (u.map (fun _ => true) ++ false :: rest) = some (u.length, rest) := by
    intro u rest
    induction u with
    | nil => rfl
    | cons _ t ih =>
      change (un (t.map (fun _ => true) ++ false :: rest)).map (fun p => (p.1 + 1, p.2)) = _
      rw [ih]
      rfl
  have hlt : ∀ (p : Bool) (u rest : List Bool),
      lt (lb p u ++ rest) = some ((p, u.length), rest) := by
    intro p u rest
    have h : lb p u ++ rest = p :: (u.map (fun _ => true) ++ false :: rest) := by
      simp [lb, List.append_assoc]
    rw [h]
    change (un (u.map (fun _ => true) ++ false :: rest)).map (fun a => ((p, a.1), a.2)) = _
    rw [hun]
    rfl
  have hclP : ∀ (p1 p2 p3 : Bool) (u1 u2 u3 rest : List Bool),
      clP (lb p1 u1 ++ lb p2 u2 ++ lb p3 u3 ++ rest) =
        some (((p1, u1.length), (p2, u2.length), (p3, u3.length)), rest) := by
    intro p1 p2 p3 u1 u2 u3 rest
    have h1 : lb p1 u1 ++ lb p2 u2 ++ lb p3 u3 ++ rest =
        lb p1 u1 ++ (lb p2 u2 ++ (lb p3 u3 ++ rest)) := by
      simp [List.append_assoc]
    rw [h1]
    dsimp only [clP]
    rw [hlt]
    simp only [bind, Option.bind]
    rw [hlt]
    dsimp only
    rw [hlt]
  let encC : ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool := fun c =>
    lb c.1.1 c.1.2 ++ lb c.2.1.1 c.2.1.2 ++ lb c.2.2.1 c.2.2.2 ++
    lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2
  let posC : ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → C := fun c =>
    ((c.1.1, c.1.2.length), (c.2.1.1, c.2.1.2.length), (c.2.2.1, c.2.2.2.length))
  let negC : ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → C := fun c =>
    ((!c.1.1, c.1.2.length), (!c.2.1.1, c.2.1.2.length), (!c.2.2.1, c.2.2.2.length))
  let decC : ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List C := fun c =>
    [posC c, negC c]
  have hlb_len : ∀ (p : Bool) (u : List Bool), (lb p u).length = u.length + 2 := by
    intro p u
    simp [lb]
  have hencC_len : ∀ c, (encC c).length = 2 * (c.1.2.length + c.2.1.2.length + c.2.2.2.length) + 12 := by
    intro c
    dsimp only [encC]
    simp only [List.length_append, hlb_len]
    omega
  have hlen_ge : ∀ G : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)),
      2 * G.length ≤ (G.flatMap encC).length := by
    intro G
    induction G with
    | nil => simp
    | cons c Gs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, hencC_len]
      omega
  have hvar_lt : ∀ (G : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool))) c,
      c ∈ G →
      c.1.2.length < (G.flatMap encC).length + 1 ∧
      c.2.1.2.length < (G.flatMap encC).length + 1 ∧
      c.2.2.2.length < (G.flatMap encC).length + 1 := by
    intro G
    induction G with
    | nil => intro c hc; cases hc
    | cons a Gs ih =>
      intro c hc
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp hc with rfl | hmem
      · have h := hencC_len c
        omega
      · obtain ⟨h1, h2, h3⟩ := ih c hmem
        omega
  have hfm_nil : ∀ k, fm k [] = some [] := fun k => by cases k <;> rfl
  have hfm_succ : ∀ k bs, fm (k + 1) bs = (if bs.isEmpty then some [] else do
      let (c, r) ← clP bs
      let cs ← fm k r
      some (c :: cs)) := fun _ _ => rfl
  have hfm_enc : ∀ (G : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool))) k,
      2 * G.length ≤ k → fm k (G.flatMap encC) = some (G.flatMap decC) := by
    intro G
    induction G with
    | nil =>
      intro k _
      exact hfm_nil k
    | cons c Gs ih =>
      intro k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by simp only [List.length_cons] at hk; omega⟩
      have hk' : 2 * Gs.length ≤ k' := by simp only [List.length_cons] at hk; omega
      have hsplit : (c :: Gs).flatMap encC =
          (lb c.1.1 c.1.2 ++ lb c.2.1.1 c.2.1.2 ++ lb c.2.2.1 c.2.2.2) ++
          ((lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2) ++ Gs.flatMap encC) := by
        simp [List.flatMap_cons, encC, List.append_assoc]
      have hne1 : ((lb c.1.1 c.1.2 ++ lb c.2.1.1 c.2.1.2 ++ lb c.2.2.1 c.2.2.2) ++
          ((lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2) ++ Gs.flatMap encC)).isEmpty = false := by
        simp [lb]
      have hne2 : ((lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2) ++
          Gs.flatMap encC).isEmpty = false := by
        simp [lb]
      have hc1 := hclP c.1.1 c.2.1.1 c.2.2.1 c.1.2 c.2.1.2 c.2.2.2
        ((lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2) ++ Gs.flatMap encC)
      have hc2 := hclP (!c.1.1) (!c.2.1.1) (!c.2.2.1) c.1.2 c.2.1.2 c.2.2.2 (Gs.flatMap encC)
      rw [hsplit, hfm_succ (k' + 1), hne1]
      simp only [Bool.false_eq_true, ↓reduceIte, hc1, bind, Option.bind]
      rw [hfm_succ k', hne2]
      simp only [Bool.false_eq_true, ↓reduceIte, hc2, bind, Option.bind, ih k' hk']
      simp [List.flatMap_cons, decC, posC, negC]
  intro x ok
  have hx_eq : x = F.flatMap encC := rfl
  have hfm : fm x.length x = some (F.flatMap decC) := by
    rw [hx_eq]
    exact hfm_enc F (F.flatMap encC).length (hlen_ge F)
  constructor
  · rintro ⟨w, hw⟩
    let w' : List Bool := (List.range (x.length + 1)).map (fun i => w[i]?.getD false)
    have hw'len : w'.length = x.length + 1 := by simp [w']
    have hw'get : ∀ i, i < x.length + 1 → w'[i]?.getD false = w[i]?.getD false := by
      intro i hi
      simp [w', List.getElem?_map, List.getElem?_range hi]
    refine ⟨w', hw'len, ?_⟩
    dsimp only [R]
    rw [hfm]
    simp only [hw'len, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
      List.mem_flatMap]
    constructor
    · rintro cl ⟨c, hcF, hcl⟩
      obtain ⟨h1, h2, h3⟩ := hvar_lt F c hcF
      rw [← hx_eq] at h1 h2 h3
      simp only [decC, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl <;>
        simp [posC, negC, h1, h2, h3]
    · rintro cl ⟨c, hcF, hcl⟩
      obtain ⟨h1, h2, h3⟩ := hvar_lt F c hcF
      rw [← hx_eq] at h1 h2 h3
      obtain ⟨_, _, _, hpos, hneg⟩ := hw c hcF
      simp only [decC, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl
      · simpa [posC, hw'get _ h1, hw'get _ h2, hw'get _ h3] using hpos
      · simpa [negC, hw'get _ h1, hw'get _ h2, hw'get _ h3, beq_not_eq_not_beq] using hneg
  · intro w hwlen hR c hcF
    dsimp only [R] at hR
    rw [hfm] at hR
    simp only [hwlen, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
      List.mem_flatMap] at hR
    obtain ⟨_, hsat⟩ := hR
    obtain ⟨h1, h2, h3⟩ := hvar_lt F c hcF
    rw [← hx_eq] at h1 h2 h3
    have hpos_mem : posC c ∈ decC c := by simp [decC]
    have hneg_mem : negC c ∈ decC c := by simp [decC]
    have hp := hsat (posC c) ⟨c, hcF, hpos_mem⟩
    have hn := hsat (negC c) ⟨c, hcF, hneg_mem⟩
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · simpa [posC] using hp
    · simpa [negC, beq_not_eq_not_beq] using hn

end NAE3SATH4Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2.H4 :=
  NAE3SATH4Proof.h4_main
