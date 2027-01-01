import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Direct proof of Vazirani-Vazirani R1.H2: suffix-hardwiring + XOR-flip MultiCircuit wrapper (<= P.1.length + 3 gates).
-/

namespace VVH2Proof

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

private def remapIdx (m base falseW : ℕ) (inW : List ℕ) (k u : ℕ) : ℕ :=
  if u < m then inW[u]?.getD falseW
  else if u < m + k then base + (u - m)
  else falseW

private def remapGatesAux (m base falseW : ℕ) (inW : List ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | k, gt :: rest =>
    (gt.1, remapIdx m base falseW inW k gt.2.1, remapIdx m base falseW inW k gt.2.2) ::
      remapGatesAux m base falseW inW (k + 1) rest

private def remapGates (m base falseW : ℕ) (inW : List ℕ) (gs : List Gate) : List Gate :=
  remapGatesAux m base falseW inW 0 gs

private lemma remapGatesAux_length (m base falseW : ℕ) (inW : List ℕ) (k : ℕ) (gs : List Gate) :
    (remapGatesAux m base falseW inW k gs).length = gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons gt rest ih => simp [remapGatesAux, ih]

private lemma remapGates_length (m base falseW : ℕ) (inW : List ℕ) (gs : List Gate) :
    (remapGates m base falseW inW gs).length = gs.length :=
  remapGatesAux_length m base falseW inW 0 gs

private lemma remapGatesAux_append (m base falseW : ℕ) (inW : List ℕ) (k : ℕ)
    (gs : List Gate) (gt : Gate) :
    remapGatesAux m base falseW inW k (gs ++ [gt]) =
      remapGatesAux m base falseW inW k gs ++
        [(gt.1, remapIdx m base falseW inW (k + gs.length) gt.2.1,
                remapIdx m base falseW inW (k + gs.length) gt.2.2)] := by
  induction gs generalizing k with
  | nil => simp [remapGatesAux]
  | cons g rest ih =>
    simp only [List.cons_append, remapGatesAux, ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

private lemma eval_remapGates (m base falseW : ℕ) (inW : List ℕ) (gs : List Gate)
    (w x : List Bool) (hw : w.length = base) (hx : x.length = m)
    (hfalse : w[falseW]?.getD false = false) (hfalse_lt : falseW < base)
    (hin_lt : ∀ u < m, inW[u]?.getD falseW < base)
    (hin_val : ∀ u < m, w[inW[u]?.getD falseW]?.getD false = x[u]?.getD false) :
    let gs' := remapGates m base falseW inW gs
    let w' := evalGates gs' w
    let wC := evalGates gs x
    (∀ u < base, w'[u]? = w[u]?) ∧
    (∀ t < gs.length, w'[base + t]? = wC[m + t]?) ∧
    (∀ u : ℕ, w'[remapIdx m base falseW inW gs.length u]?.getD false = wC[u]?.getD false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ _ => rfl, fun _ ht => by simp at ht, fun u => ?_⟩
    simp only [remapGates, remapGatesAux, evalGates, List.foldl_nil, List.length_nil, remapIdx]
    by_cases h1 : u < m
    · rw [if_pos h1]; exact hin_val u h1
    · rw [if_neg h1, if_neg (by omega), hfalse, List.getElem?_eq_none (by omega)]; rfl
  | append_singleton gs gt ih =>
    obtain ⟨hpre, hnew, hmap⟩ := ih
    let gs' := remapGates m base falseW inW gs
    let gt' : Gate := (gt.1, remapIdx m base falseW inW gs.length gt.2.1,
                             remapIdx m base falseW inW gs.length gt.2.2)
    have hmap_app : remapGates m base falseW inW (gs ++ [gt]) = gs' ++ [gt'] := by
      simp only [remapGates, remapGatesAux_append, Nat.zero_add]; rfl
    let w1 := evalGates gs' w
    let wC1 := evalGates gs x
    have hw1_len : w1.length = base + gs.length := by
      dsimp only [w1, gs']; rw [evalGates_length, hw, remapGates_length]
    have hwC1_len : wC1.length = m + gs.length := by
      dsimp only [wC1]; rw [evalGates_length, hx]
    have hbit : gt'.1 (w1[gt'.2.1]?.getD false) (w1[gt'.2.2]?.getD false) =
        gt.1 (wC1[gt.2.1]?.getD false) (wC1[gt.2.2]?.getD false) := by
      dsimp only [gt']; rw [hmap gt.2.1, hmap gt.2.2]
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
      intro u
      dsimp only [remapIdx]
      by_cases h1 : u < m
      · rw [if_pos h1, List.getElem?_append_left (by have := hin_lt u h1; omega),
          hpre _ (hin_lt u h1), hin_val u h1, List.getElem?_append_left (by omega)]
        exact congrArg (fun o => o.getD false) (evalGates_prefix gs x u (by omega)).symm
      · rw [if_neg h1]
        by_cases h2 : u < m + (gs ++ [gt]).length
        · rw [if_pos h2]
          rw [List.length_append, List.length_singleton] at h2
          by_cases hlt : u - m < gs.length
          · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
              hnew (u - m) hlt, show m + (u - m) = u by omega]
          · have heq : u - m = gs.length := by omega
            have hu_eq : u = m + gs.length := by omega
            rw [heq, hu_eq, List.getElem?_append_right (by omega), hw1_len, Nat.sub_self,
              List.getElem?_append_right (by omega), hwC1_len, Nat.sub_self]
        · rw [if_neg h2, List.getElem?_append_left (by omega), hpre falseW hfalse_lt, hfalse,
            List.getElem?_eq_none (by rw [List.length_append, List.length_singleton, hwC1_len]; simp at h2; omega)]
          rfl

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n _ j _ P hP2 u hu flip
  rcases List.length_eq_one_iff.mp hP2 with ⟨o, hP2eq⟩
  let gsConst : List Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
  let falseW : ℕ := 8 * n
  let trueW : ℕ := 8 * n + 1
  let baseP : ℕ := 8 * n + 2
  let tblW : List ℕ := List.range (8 * n) ++ u.map (fun b => if b then trueW else falseW)
  let gsP : List Gate := remapGates (8 * n + j) baseP falseW tblW P.1
  let o' : ℕ := remapIdx (8 * n + j) baseP falseW tblW P.1.length o
  let finalGate : Gate := (fun d _ => xor d flip, o', o')
  let Q : MC := (gsConst ++ gsP ++ [finalGate], [baseP + P.1.length])
  refine ⟨Q, ?_, ?_⟩
  · dsimp only [Q, gsConst, gsP]
    rw [List.length_append, List.length_append, remapGates_length]
    simp
    omega
  · intro x hx
    let w0 := evalGates gsConst x
    let w1 := evalGates gsP w0
    have hw0_len : w0.length = baseP := by
      dsimp only [w0, gsConst, baseP, evalGates]; simp [hx]
    have hfalse0 : w0[falseW]?.getD false = false := by
      dsimp only [w0, gsConst, falseW, evalGates]; simp [hx]
    have htrue0 : w0[trueW]?.getD false = true := by
      dsimp only [w0, gsConst, trueW, evalGates]; simp [hx]
    have htblW_len : tblW.length = 8 * n + j := by
      dsimp only [tblW]; simp [hu]
    have htblW_lt : ∀ k < 8 * n + j, tblW[k]?.getD falseW < baseP := by
      intro k hk
      have hmem : tblW[k]?.getD falseW ∈ tblW := by
        have hk' : k < tblW.length := by omega
        rw [List.getElem?_eq_getElem hk', Option.getD_some]
        exact List.getElem_mem hk'
      generalize tblW[k]?.getD falseW = idx at hmem ⊢
      dsimp only [tblW] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · have : idx < 8 * n := List.mem_range.mp h1; dsimp only [baseP]; omega
      · rcases List.mem_map.mp h2 with ⟨bit, _, rfl⟩
        cases bit <;> simp [trueW, falseW, baseP]
    have htblW_eq : tblW.map (fun idx => w0[idx]?.getD false) = x ++ u := by
      dsimp only [tblW]
      rw [List.map_append, List.map_map]
      have hx_eq : (List.range (8 * n)).map (fun idx => w0[idx]?.getD false) = x := by
        apply List.ext_getElem?
        intro k
        by_cases hk : k < 8 * n
        · rw [List.getElem?_map, List.getElem?_range hk, Option.map_some]
          dsimp only [w0]
          rw [evalGates_prefix gsConst x k (by omega)]
          have hxk : k < x.length := by omega
          simp [List.getElem?_eq_getElem hxk]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      have hu_eq : ∀ l : List Bool,
          l.map ((fun idx => w0[idx]?.getD false) ∘ fun bit => if bit then trueW else falseW) = l := by
        intro l
        induction l with
        | nil => rfl
        | cons bit tl ih => cases bit <;> simp [hfalse0, htrue0, ih]
      rw [hx_eq, hu_eq u]
    have htblW_val : ∀ k < 8 * n + j, w0[tblW[k]?.getD falseW]?.getD false = (x ++ u)[k]?.getD false := by
      intro k hk
      have hgk : k < tblW.length := by omega
      have h1 := congrArg (fun l => l[k]?) htblW_eq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hgk, Option.map_some] at h1
      have h2 := congrArg (fun p => p.getD false) h1
      simpa [List.getElem?_eq_getElem hgk] using h2
    have hxu_len : (x ++ u).length = 8 * n + j := by simp [hx, hu]
    have hP := eval_remapGates (8 * n + j) baseP falseW tblW P.1 w0 (x ++ u)
      hw0_len hxu_len hfalse0 (by dsimp only [falseW, baseP]; omega) htblW_lt htblW_val
    obtain ⟨_, _, hPmap⟩ := hP
    have hw1_len : w1.length = baseP + P.1.length := by
      dsimp only [w1, gsP]; rw [evalGates_length, hw0_len, remapGates_length]
    change runMC Q x = [xor ((runMC P (x ++ u))[0]?.getD false) flip]
    have hPout : (runMC P (x ++ u))[0]?.getD false = (evalGates P.1 (x ++ u))[o]?.getD false := by
      simp [runMC, hP2eq]
    rw [hPout]
    dsimp only [runMC, Q]
    rw [evalGates_append, evalGates_append]
    change [(evalGates [finalGate] w1)[baseP + P.1.length]?.getD false] = _
    have hfin : evalGates [finalGate] w1 =
        w1 ++ [xor ((evalGates P.1 (x ++ u))[o]?.getD false) flip] := by
      simp only [evalGates, List.foldl_cons, List.foldl_nil, finalGate]
      have ho' : w1[o']?.getD false = (evalGates P.1 (x ++ u))[o]?.getD false := hPmap o
      rw [ho']
      rfl
    rw [hfin, ← hw1_len, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

end VVH2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  VVH2Proof.h2_main
