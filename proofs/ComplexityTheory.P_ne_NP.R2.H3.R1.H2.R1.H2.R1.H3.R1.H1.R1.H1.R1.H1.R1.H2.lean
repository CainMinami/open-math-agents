import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Direct proof of OWP-HC R1.H2: parallel NAND MultiCircuit concatenation compiler g(x) = f(x) ++ B(x).
-/

namespace OWPHCH2Proof

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
private abbrev MC := List Gate × List ℕ

private def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w gt => w ++ [gt.1 (w[gt.2.1]?.getD false) (w[gt.2.2]?.getD false)]) w

private def runMC (c : MC) (x : List Bool) : List Bool :=
  let wires := evalGates c.1 x
  c.2.map (fun i => wires[i]?.getD false)

private lemma evalGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    evalGates (gs1 ++ gs2) w = evalGates gs2 (evalGates gs1 w) := by
  simp [evalGates, List.foldl_append]

private lemma evalGates_length (gs : List Gate) (w : List Bool) :
    (evalGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalGates]
  | cons gt rest ih =>
    simp only [evalGates, List.foldl_cons]
    change (evalGates rest _).length = _
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private lemma evalGates_prefix (gs : List Gate) (w : List Bool) (u : ℕ) (hu : u < w.length) :
    (evalGates gs w)[u]? = w[u]? := by
  induction gs generalizing w with
  | nil => rfl
  | cons gt rest ih =>
    simp only [evalGates, List.foldl_cons]
    change (evalGates rest _)[u]? = _
    rw [ih _ (by rw [List.length_append]; omega), List.getElem?_append_left hu]

private def shiftIdx (m shift u : ℕ) : ℕ :=
  if u < m then u else u + shift

private def shiftGates (m shift : ℕ) (gs : List Gate) : List Gate :=
  gs.map fun gt => (gt.1, shiftIdx m shift gt.2.1, shiftIdx m shift gt.2.2)

private lemma shiftIdx_lt (m shift k u : ℕ) (hu : u < m + k) :
    shiftIdx m shift u < m + shift + k := by
  dsimp only [shiftIdx]
  split_ifs <;> omega

private lemma eval_shiftGates (m shift : ℕ) (gs : List Gate) (w x : List Bool)
    (hw : w.length = m + shift) (hx : x.length = m)
    (hpre_in : ∀ u < m, w[u]? = x[u]?)
    (hvalid : ∀ i (hi : i < gs.length),
      (gs[i]).1 = (fun a b => !(a && b)) ∧ (gs[i]).2.1 < m + i ∧ (gs[i]).2.2 < m + i) :
    let gs' := shiftGates m shift gs
    let w' := evalGates gs' w
    let wC := evalGates gs x
    (∀ u < m + shift, w'[u]? = w[u]?) ∧
    (∀ t < gs.length, w'[m + shift + t]? = wC[m + t]?) ∧
    (∀ u < m + gs.length, w'[shiftIdx m shift u]? = wC[u]?) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ _ => rfl, fun _ ht => by simp at ht, fun u hu => ?_⟩
    simp only [shiftGates, List.map_nil, evalGates, List.foldl_nil, List.length_nil] at hu ⊢
    have hu' : u < m := by omega
    simp only [shiftIdx, if_pos hu']
    exact hpre_in u hu'
  | append_singleton gs gt ih =>
    have hv_pre : ∀ i (hi : i < gs.length),
        (gs[i]).1 = (fun a b => !(a && b)) ∧ (gs[i]).2.1 < m + i ∧ (gs[i]).2.2 < m + i := by
      intro i hi
      have h1 := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using h1
    have hv_gt : gt.1 = (fun a b => !(a && b)) ∧ gt.2.1 < m + gs.length ∧ gt.2.2 < m + gs.length := by
      have h1 := hvalid gs.length (by simp)
      simpa [List.getElem_append_right le_rfl] using h1
    obtain ⟨hpre, hnew, hmap⟩ := ih hv_pre
    let gs' := shiftGates m shift gs
    let gt' : Gate := (gt.1, shiftIdx m shift gt.2.1, shiftIdx m shift gt.2.2)
    have hmap_app : shiftGates m shift (gs ++ [gt]) = gs' ++ [gt'] := by
      simp [shiftGates, gs', gt']
    let w1 := evalGates gs' w
    let wC1 := evalGates gs x
    have hw1_len : w1.length = m + shift + gs.length := by
      dsimp only [w1, gs', shiftGates]; rw [evalGates_length, hw, List.length_map]
    have hwC1_len : wC1.length = m + gs.length := by
      dsimp only [wC1]; rw [evalGates_length, hx]
    have hbit : gt'.1 (w1[gt'.2.1]?.getD false) (w1[gt'.2.2]?.getD false) =
        gt.1 (wC1[gt.2.1]?.getD false) (wC1[gt.2.2]?.getD false) := by
      dsimp only [gt']; rw [hmap gt.2.1 hv_gt.2.1, hmap gt.2.2 hv_gt.2.2]
    have heval1 : evalGates (gs' ++ [gt']) w =
        w1 ++ [gt.1 (wC1[gt.2.1]?.getD false) (wC1[gt.2.2]?.getD false)] := by
      rw [evalGates_append]
      change evalGates [gt'] w1 = _
      simp only [evalGates, List.foldl_cons, List.foldl_nil, hbit]
    have heval2 : evalGates (gs ++ [gt]) x =
        wC1 ++ [gt.1 (wC1[gt.2.1]?.getD false) (wC1[gt.2.2]?.getD false)] := by
      rw [evalGates_append]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hmap_app, heval1]
      intro u hu
      rw [List.getElem?_append_left (by omega), hpre u hu]
    · rw [hmap_app, heval1, heval2]
      intro t ht
      rw [List.length_append, List.length_singleton] at ht
      by_cases hlt : t < gs.length
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), hnew t hlt]
      · have heq : t = gs.length := by omega
        subst heq
        rw [List.getElem?_append_right (by omega), hw1_len, Nat.sub_self,
          List.getElem?_append_right (by omega), hwC1_len, Nat.sub_self]
    · rw [hmap_app, heval1, heval2]
      intro u hu
      dsimp only [shiftIdx]
      by_cases h1 : u < m
      · rw [if_pos h1, List.getElem?_append_left (by omega), hpre u (by omega),
          hpre_in u h1, List.getElem?_append_left (by omega)]
        exact (evalGates_prefix gs x u (by omega)).symm
      · rw [if_neg h1]
        rw [List.length_append, List.length_singleton] at hu
        by_cases hlt : u - m < gs.length
        · have heq1 : u + shift = m + shift + (u - m) := by omega
          have heq2 : u = m + (u - m) := by omega
          rw [heq1, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            hnew (u - m) hlt, ← heq2]
        · have heq1 : u + shift = m + shift + gs.length := by omega
          have heq2 : u = m + gs.length := by omega
          rw [heq1, heq2, List.getElem?_append_right (by omega), hw1_len, Nat.sub_self,
            List.getElem?_append_right (by omega), hwC1_len, Nat.sub_self]

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n f B hfnand hflen hBnand hBlen
  let gsB := shiftGates (8 * n) f.1.length B.1
  let outB := B.2.map (shiftIdx (8 * n) f.1.length)
  let g : MC := (f.1 ++ gsB, f.2 ++ outB)
  have hgsB_len : gsB.length = B.1.length := by simp [gsB, shiftGates]
  have hglen_gates : g.1.length = f.1.length + B.1.length := by
    dsimp only [g]; rw [List.length_append, hgsB_len]
  refine ⟨g, ⟨?_, ?_⟩, ?_, hglen_gates, ?_⟩
  · intro o ho
    rw [hglen_gates]
    dsimp only [g, outB] at ho
    rcases List.mem_append.mp ho with h1 | h2
    · have := hfnand.1 o h1; omega
    · rcases List.mem_map.mp h2 with ⟨o', ho', rfl⟩
      have := hBnand.1 o' ho'
      have hlt := shiftIdx_lt (8 * n) f.1.length B.1.length o' this
      omega
  · intro i hi
    dsimp only [g] at hi ⊢
    rw [List.length_append] at hi
    by_cases hlt : i < f.1.length
    · rw [List.getElem_append_left hlt]; exact hfnand.2 i hlt
    · have hge : f.1.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hk : i - f.1.length < B.1.length := by omega
      simp only [gsB, shiftGates, List.getElem_map]
      have ⟨hf, h1, h2⟩ := hBnand.2 (i - f.1.length) hk
      refine ⟨hf, ?_, ?_⟩
      · have := shiftIdx_lt (8 * n) f.1.length (i - f.1.length) B.1[i - f.1.length].2.1 h1
        omega
      · have := shiftIdx_lt (8 * n) f.1.length (i - f.1.length) B.1[i - f.1.length].2.2 h2
        omega
  · dsimp only [g, outB]
    rw [List.length_append, List.length_map, hflen, hBlen]
    omega
  · intro x hx
    change runMC g x = runMC f x ++ runMC B x
    dsimp only [runMC, g, outB]
    rw [evalGates_append, List.map_append, List.map_map]
    let wF := evalGates f.1 x
    have hwF_len : wF.length = 8 * n + f.1.length := by
      dsimp only [wF]; rw [evalGates_length, hx]
    have hwF_pre : ∀ u < 8 * n, wF[u]? = x[u]? := by
      intro u hu; dsimp only [wF]; exact evalGates_prefix f.1 x u (by omega)
    have hS := eval_shiftGates (8 * n) f.1.length B.1 wF x hwF_len hx hwF_pre hBnand.2
    obtain ⟨hSpre, _, hSmap⟩ := hS
    congr 1
    · apply List.map_congr_left
      intro o ho
      have := hfnand.1 o ho
      rw [hSpre o this]
    · apply List.map_congr_left
      intro o ho
      have := hBnand.1 o ho
      exact congrArg (fun p => p.getD false) (hSmap o this)

end OWPHCH2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OWPHCH2Proof.h2_main
