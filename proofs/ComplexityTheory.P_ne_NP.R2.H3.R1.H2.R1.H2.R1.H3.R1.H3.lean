import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3.R1.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3.R1

/-!
# Single-Node GGM Hybrid Distinguisher MultiCircuit Compiler (`H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1.H3`:
given `n ≥ 600`, an `O(n^2)`-gate length-doubling PRG circuit `G`, an arbitrary `MultiCircuit`
distinguisher `c` of size `≤ 2^(2 * n)`, level `d < n`, node `j < 2^d`, and background truth
table `bg` of length `2^n`, constructs a `MultiCircuit` `D` of size `≤ 2^(3 * n)` that evaluates
`c` on the single-node GGM hybrid truth table via safe gate remapping (`remapGates`) and recursive
binary-tree unrolling (`buildTree`).
-/

namespace GGMH3Proof

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
private abbrev MC := List Gate × List ℕ

private def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) w

private def runMC (c : MC) (x : List Bool) : List Bool :=
  let wires := evalGates c.1 x
  c.2.map (fun i => wires[i]?.getD false)

private lemma evalGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    evalGates (gs1 ++ gs2) w = evalGates gs2 (evalGates gs1 w) :=
  List.foldl_append

private lemma evalGates_length (gs : List Gate) (w : List Bool) :
    (evalGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalGates]
  | cons g rest ih =>
    simp only [evalGates, List.foldl_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private lemma evalGates_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (evalGates gs w)[i]? = w[i]? := by
  induction gs generalizing w with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalGates, List.foldl_cons] at ih ⊢
    rw [ih (w ++ [_]) (by simp; omega), List.getElem?_append_left hi]

private def remapIdx (m base falseW : ℕ) (inW : List ℕ) (limit u : ℕ) : ℕ :=
  if u < m then inW[u]?.getD falseW
  else if u < m + limit then base + (u - m)
  else falseW

private def remapGates (m base falseW : ℕ) (inW : List ℕ) (gs : List Gate) : List Gate :=
  (List.range gs.length).map fun t =>
    match gs[t]? with
    | none => (fun _ _ => false, falseW, falseW)
    | some g => (g.1, remapIdx m base falseW inW t g.2.1, remapIdx m base falseW inW t g.2.2)

private lemma remapGates_length (m base falseW : ℕ) (inW : List ℕ) (gs : List Gate) :
    (remapGates m base falseW inW gs).length = gs.length := by
  simp [remapGates]

private lemma remapGates_append_singleton (m base falseW : ℕ) (inW : List ℕ) (gs : List Gate) (g : Gate) :
    remapGates m base falseW inW (gs ++ [g]) =
      remapGates m base falseW inW gs ++
        [(g.1, remapIdx m base falseW inW gs.length g.2.1, remapIdx m base falseW inW gs.length g.2.2)] := by
  dsimp only [remapGates]
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro t ht
    have htl : t < gs.length := List.mem_range.mp ht
    rw [List.getElem?_append_left htl]
  · simp

private lemma eval_remapGates (m base falseW : ℕ) (inW : List ℕ) (gs : List Gate)
    (w x : List Bool) (hw : w.length = base) (hx : x.length = m)
    (hfalse : w[falseW]?.getD false = false) (hfalse_lt : falseW < base)
    (hin_lt : ∀ u < m, inW[u]?.getD falseW < base)
    (hin_val : ∀ u < m, w[inW[u]?.getD falseW]?.getD false = x[u]?.getD false) :
    let w' := evalGates (remapGates m base falseW inW gs) w
    let wC := evalGates gs x
    (∀ u < base, w'[u]? = w[u]?) ∧
    (∀ t < gs.length, w'[base + t]? = wC[m + t]?) ∧
    (∀ u : ℕ, w'[remapIdx m base falseW inW gs.length u]?.getD false = wC[u]?.getD false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨fun u _ => rfl, fun t ht => by simp at ht, fun u => ?_⟩
    simp only [evalGates, remapGates, List.length_nil, List.range_zero, List.map_nil,
      List.foldl_nil, remapIdx]
    by_cases h1 : u < m
    · simp only [h1, ↓reduceIte]
      exact hin_val u h1
    · simp only [h1, show ¬ u < m + 0 by omega, ↓reduceIte, hfalse]
      rw [List.getElem?_eq_none (by omega)]
      rfl
  | append_singleton gs g ih =>
    obtain ⟨hpre, hnew, hmap⟩ := ih
    rw [remapGates_append_singleton, evalGates_append, evalGates_append]
    let w1 := evalGates (remapGates m base falseW inW gs) w
    let wC1 := evalGates gs x
    have hw1_len : w1.length = base + gs.length := by
      dsimp only [w1]; rw [evalGates_length, hw, remapGates_length]
    have hwC1_len : wC1.length = m + gs.length := by
      dsimp only [wC1]; rw [evalGates_length, hx]
    have hbit :
        g.1 (w1[remapIdx m base falseW inW gs.length g.2.1]?.getD false)
            (w1[remapIdx m base falseW inW gs.length g.2.2]?.getD false) =
        g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false) := by
      rw [hmap g.2.1, hmap g.2.2]
    have hstep1 :
        evalGates [(g.1, remapIdx m base falseW inW gs.length g.2.1,
          remapIdx m base falseW inW gs.length g.2.2)] w1 =
        w1 ++ [g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false)] := by
      simp only [evalGates, List.foldl_cons, List.foldl_nil, hbit]
    have hstep2 :
        evalGates [g] wC1 = wC1 ++ [g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false)] := rfl
    change (∀ u < base, (evalGates _ w1)[u]? = w[u]?) ∧
      (∀ t < (gs ++ [g]).length, (evalGates _ w1)[base + t]? = (evalGates [g] wC1)[m + t]?) ∧
      (∀ u : ℕ, (evalGates _ w1)[remapIdx m base falseW inW (gs ++ [g]).length u]?.getD false =
        (evalGates [g] wC1)[u]?.getD false)
    rw [hstep1, hstep2]
    have hpre' : ∀ u < base, (w1 ++ [g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false)])[u]? = w[u]? := by
      intro u hu
      rw [List.getElem?_append_left (by omega), hpre u hu]
    have hnew' : ∀ t < (gs ++ [g]).length,
        (w1 ++ [g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false)])[base + t]? =
          (wC1 ++ [g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false)])[m + t]? := by
      intro t ht
      rw [List.length_append, List.length_singleton] at ht
      by_cases hlt : t < gs.length
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), hnew t hlt]
      · have heq : t = gs.length := by omega
        subst heq
        rw [List.getElem?_append_right (by omega), hw1_len, Nat.sub_self,
          List.getElem?_append_right (by omega), hwC1_len, Nat.sub_self]
    refine ⟨hpre', hnew', fun u => ?_⟩
    dsimp only [remapIdx]
    by_cases h1 : u < m
    · rw [if_pos h1, hpre' _ (hin_lt u h1), hin_val u h1, List.getElem?_append_left (by omega)]
      exact congrArg (fun o => o.getD false) (evalGates_prefix gs x u (by omega)).symm
    · by_cases h2 : u < m + (gs ++ [g]).length
      · rw [if_neg h1, if_pos h2]
        have h3 := hnew' (u - m) (by omega)
        rw [show m + (u - m) = u by omega] at h3
        rw [h3]
      · rw [if_neg h1, if_neg h2, hpre' falseW hfalse_lt, hfalse]
        rw [List.length_append, List.length_singleton] at h2
        rw [List.getElem?_eq_none (by simp [hwC1_len]; omega)]
        rfl

private lemma remapIdx_lt (m base falseW : ℕ) (inW : List ℕ) (limit u : ℕ)
    (hfalse : falseW < base) (hin : ∀ i < m, inW[i]?.getD falseW < base) :
    remapIdx m base falseW inW limit u < base + limit := by
  dsimp only [remapIdx]
  split_ifs with h1 h2
  · have := hin u h1; omega
  · omega
  · omega

private def buildTree (G : MC) (k falseW : ℕ) : ℕ → List ℕ → ℕ → List Gate × List ℕ
  | 0, inW, _ => ([], [inW.headD falseW])
  | depth + 1, inW, nextW =>
    let gsG := remapGates k nextW falseW inW G.1
    let outG := G.2.map (remapIdx k nextW falseW inW G.1.length)
    let left := buildTree G k falseW depth (outG.take k) (nextW + G.1.length)
    let right := buildTree G k falseW depth (outG.drop k) (nextW + G.1.length + left.1.length)
    (gsG ++ left.1 ++ right.1, left.2 ++ right.2)

private lemma buildTree_gates_length (G : MC) (k falseW depth : ℕ) (inW : List ℕ) (nextW : ℕ) :
    (buildTree G k falseW depth inW nextW).1.length = (2 ^ depth - 1) * G.1.length := by
  induction depth generalizing inW nextW with
  | zero => simp [buildTree]
  | succ depth ih =>
    dsimp only [buildTree]
    rw [List.length_append, List.length_append, remapGates_length, ih, ih]
    have hpos : 1 ≤ 2 ^ depth := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ, mul_two]
    rw [hpow]
    zify [hpos, show 1 ≤ 2 ^ depth + 2 ^ depth by omega]
    ring

private lemma buildTree_spec (G : MC) (k falseW depth : ℕ) (hk : 0 < k) (hGlen : G.2.length = 2 * k)
    (inW : List ℕ) (nextW : ℕ) (w st : List Bool)
    (hw : w.length = nextW) (hst : st.length = k)
    (hfalse : w[falseW]?.getD false = false) (hfalse_lt : falseW < nextW)
    (hin_lt : ∀ u < k, inW[u]?.getD falseW < nextW)
    (hin_val : ∀ u < k, w[inW[u]?.getD falseW]?.getD false = st[u]?.getD false) :
    let res := buildTree G k falseW depth inW nextW
    let w' := evalGates res.1 w
    let ggmTree : ℕ → List Bool → List Bool :=
      Nat.rec (fun s => [s.headD false])
        (fun _ rec s => let out := runMC G s; rec (out.take k) ++ rec (out.drop k))
    res.2.length = 2 ^ depth ∧
    (∀ idx ∈ res.2, idx < nextW + res.1.length) ∧
    res.2.map (fun idx => w'[idx]?.getD false) = ggmTree depth st := by
  induction depth generalizing inW nextW w st with
  | zero =>
    dsimp only [buildTree, evalGates, List.foldl_nil]
    have hhead_in : inW.headD falseW = inW[0]?.getD falseW := by cases inW <;> rfl
    have hhead_st : st.headD false = st[0]?.getD false := by cases st <;> rfl
    refine ⟨rfl, ?_, ?_⟩
    · intro idx hidx
      simp only [List.mem_singleton] at hidx
      subst hidx
      simp only [List.length_nil, add_zero, hhead_in]
      exact hin_lt 0 hk
    · simp only [List.map_cons, List.map_nil, hhead_in, hin_val 0 hk]
      change [st[0]?.getD false] = [st.headD false]
      rw [hhead_st]
  | succ depth ih =>
    dsimp only [buildTree]
    let gsG := remapGates k nextW falseW inW G.1
    let outG := G.2.map (remapIdx k nextW falseW inW G.1.length)
    let left := buildTree G k falseW depth (outG.take k) (nextW + G.1.length)
    let right := buildTree G k falseW depth (outG.drop k) (nextW + G.1.length + left.1.length)
    let w1 := evalGates gsG w
    let w2 := evalGates left.1 w1
    let w3 := evalGates right.1 w2
    have hG := eval_remapGates k nextW falseW inW G.1 w st hw hst hfalse hfalse_lt hin_lt hin_val
    obtain ⟨hGpre, _, hGmap⟩ := hG
    have hw1_len : w1.length = nextW + G.1.length := by
      dsimp only [w1, gsG]; rw [evalGates_length, hw, remapGates_length]
    have hfalse1 : w1[falseW]?.getD false = false := by
      rw [hGpre falseW hfalse_lt, hfalse]
    have houtG_len : outG.length = 2 * k := by simp [outG, hGlen]
    have houtG_lt : ∀ u < 2 * k, outG[u]?.getD falseW < nextW + G.1.length := by
      intro u hu
      have hgu : u < G.2.length := by omega
      simp only [outG, List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some, Option.getD_some]
      exact remapIdx_lt k nextW falseW inW G.1.length _ hfalse_lt hin_lt
    have houtG_val : ∀ u < 2 * k, w1[outG[u]?.getD falseW]?.getD false = (runMC G st)[u]?.getD false := by
      intro u hu
      have hgu : u < G.2.length := by omega
      simp only [outG, runMC, List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some, Option.getD_some]
      exact hGmap G.2[u]
    have htake_lt : ∀ u < k, (outG.take k)[u]?.getD falseW < nextW + G.1.length := by
      intro u hu
      rw [List.getElem?_take_of_lt hu]
      exact houtG_lt u (by omega)
    have htake_val : ∀ u < k, w1[(outG.take k)[u]?.getD falseW]?.getD false =
        ((runMC G st).take k)[u]?.getD false := by
      intro u hu
      rw [List.getElem?_take_of_lt hu, List.getElem?_take_of_lt hu]
      exact houtG_val u (by omega)
    have hL := ih (outG.take k) (nextW + G.1.length) w1 ((runMC G st).take k)
      hw1_len (by simp [runMC, hGlen]; omega) hfalse1 (by omega) htake_lt htake_val
    obtain ⟨hL_len, hL_lt, hL_val⟩ := hL
    have hw2_len : w2.length = nextW + G.1.length + left.1.length := by
      dsimp only [w2]; rw [evalGates_length, hw1_len]
    have hfalse2 : w2[falseW]?.getD false = false := by
      dsimp only [w2]
      rw [evalGates_prefix left.1 w1 falseW (by omega), hfalse1]
    have hdrop_lt : ∀ u < k, (outG.drop k)[u]?.getD falseW < nextW + G.1.length + left.1.length := by
      intro u hu
      rw [List.getElem?_drop]
      have := houtG_lt (k + u) (by omega)
      omega
    have hdrop_val : ∀ u < k, w2[(outG.drop k)[u]?.getD falseW]?.getD false =
        ((runMC G st).drop k)[u]?.getD false := by
      intro u hu
      rw [List.getElem?_drop, List.getElem?_drop]
      have hidx_lt : outG[k + u]?.getD falseW < w1.length := by
        rw [hw1_len]; exact houtG_lt (k + u) (by omega)
      dsimp only [w2]
      rw [evalGates_prefix left.1 w1 _ hidx_lt]
      exact houtG_val (k + u) (by omega)
    have hR := ih (outG.drop k) (nextW + G.1.length + left.1.length) w2 ((runMC G st).drop k)
      hw2_len (by simp [runMC, hGlen]; omega) hfalse2 (by omega) hdrop_lt hdrop_val
    obtain ⟨hR_len, hR_lt, hR_val⟩ := hR
    have heval3 : evalGates (gsG ++ left.1 ++ right.1) w = w3 := by
      dsimp only [w3, w2, w1]; rw [evalGates_append, evalGates_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, hL_len, hR_len, pow_succ, mul_two]
    · intro idx hidx
      rw [List.length_append, List.length_append]
      have hgsG : gsG.length = G.1.length := remapGates_length ..
      rw [hgsG]
      dsimp only [left, right, outG] at hL_lt hR_lt ⊢
      rcases List.mem_append.mp hidx with h1 | h2
      · have := hL_lt idx h1; omega
      · have := hR_lt idx h2; omega
    · rw [heval3, List.map_append]
      have hL_pres : left.2.map (fun idx => w3[idx]?.getD false) =
          left.2.map (fun idx => w2[idx]?.getD false) := by
        apply List.map_congr_left
        intro idx hidx
        have hlt : idx < w2.length := by rw [hw2_len]; exact hL_lt idx hidx
        dsimp only [w3]
        rw [evalGates_prefix right.1 w2 idx hlt]
      rw [hL_pres, hL_val, hR_val]

private lemma sq_add_two_lt_pow (n : ℕ) (hn : 10 ≤ n) : n ^ 2 + 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 10
    · have : k = 9 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have hk10 : 10 ≤ k := by omega
      rw [pow_succ 2 k]
      nlinarith

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro n hn G c _ hGlen hGsize hclen ggmTree d hd j hj bg hbg_len
  let gsConst : List Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
  let falseW : ℕ := 16 * n
  let trueW : ℕ := 16 * n + 1
  let left := buildTree G (8 * n) falseW (n - 1 - d) (List.range (8 * n)) (16 * n + 2)
  let right := buildTree G (8 * n) falseW (n - 1 - d)
    ((List.range (8 * n)).map (· + 8 * n)) (16 * n + 2 + left.1.length)
  let prefW : List ℕ := (bg.take (j * 2 ^ (n - d))).map fun b => if b then trueW else falseW
  let suffW : List ℕ := (bg.drop ((j + 1) * 2 ^ (n - d))).map fun b => if b then trueW else falseW
  let tblW : List ℕ := prefW ++ (left.2 ++ right.2) ++ suffW
  let baseC : ℕ := 16 * n + 2 + left.1.length + right.1.length
  let gsC := remapGates (2 ^ n) baseC falseW tblW c.1
  let outC := c.2.map (remapIdx (2 ^ n) baseC falseW tblW c.1.length)
  let D : MC := (gsConst ++ left.1 ++ right.1 ++ gsC, outC)
  refine ⟨D, ?_, ?_⟩
  · -- Gate count ≤ 2^(3*n)
    dsimp only [D]
    rw [List.length_append, List.length_append, List.length_append, remapGates_length]
    have hLlen : left.1.length = (2 ^ (n - 1 - d) - 1) * G.1.length := buildTree_gates_length ..
    have hRlen : right.1.length = (2 ^ (n - 1 - d) - 1) * G.1.length := buildTree_gates_length ..
    have hpow_le : 2 * (2 ^ (n - 1 - d) - 1) ≤ 2 ^ n := by
      have h1 : 2 ^ (n - 1 - d) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 * 2 ^ (n - 1) = 2 ^ n := by
        rw [mul_comm, ← pow_succ, show n - 1 + 1 = n by omega]
      omega
    have hG_le : G.1.length ≤ n ^ 2 := by omega
    have htrees : left.1.length + right.1.length ≤ 2 ^ n * n ^ 2 := by
      rw [hLlen, hRlen, ← two_mul, ← mul_assoc]
      exact Nat.mul_le_mul hpow_le hG_le
    have hsq : n ^ 2 + 2 < 2 ^ n := sq_add_two_lt_pow n (by omega)
    have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    have h3n : 2 ^ (3 * n) = 2 ^ n * 2 ^ (2 * n) := by rw [show 3 * n = n + 2 * n by omega, pow_add]
    have h2le : 2 ≤ 2 ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hcst : gsConst.length = 2 := rfl
    rw [hcst]
    have h1 : 2 + 2 ^ n * n ^ 2 ≤ 2 ^ (2 * n) := by
      rw [h2n]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have h2 : 2 ^ (2 * n) + 2 ^ (2 * n) ≤ 2 ^ (3 * n) := by
      rw [h3n]; nlinarith
    omega
  · -- Exact evaluation semantics
    intro y hy
    let w0 := evalGates gsConst y
    let w1 := evalGates left.1 w0
    let w2 := evalGates right.1 w1
    have hw0_len : w0.length = 16 * n + 2 := by
      dsimp only [w0, gsConst, evalGates]; simp [hy]
    have hfalse0 : w0[falseW]?.getD false = false := by
      dsimp only [w0, gsConst, falseW, evalGates]
      simp [hy]
    have htrue0 : w0[trueW]?.getD false = true := by
      dsimp only [w0, gsConst, trueW, evalGates]
      simp [hy]
    have hy0_lt : ∀ u < 8 * n, (List.range (8 * n))[u]?.getD falseW < 16 * n + 2 := by
      intro u hu; rw [List.getElem?_range hu]; simp; omega
    have hy0_val : ∀ u < 8 * n, w0[(List.range (8 * n))[u]?.getD falseW]?.getD false =
        (y.take (8 * n))[u]?.getD false := by
      intro u hu
      rw [List.getElem?_range hu, Option.getD_some, List.getElem?_take_of_lt hu]
      dsimp only [w0, gsConst]
      rw [evalGates_prefix gsConst y u (by omega)]
    have hL := buildTree_spec G (8 * n) falseW (n - 1 - d) (by omega) (by omega)
      (List.range (8 * n)) (16 * n + 2) w0 (y.take (8 * n))
      hw0_len (by simp [hy]) hfalse0 (by omega) hy0_lt hy0_val
    obtain ⟨hL_len, hL_lt, hL_val⟩ := hL
    have hw1_len : w1.length = 16 * n + 2 + left.1.length := by
      dsimp only [w1]; rw [evalGates_length, hw0_len]
    have hfalse1 : w1[falseW]?.getD false = false := by
      dsimp only [w1]; rw [evalGates_prefix left.1 w0 falseW (by omega), hfalse0]
    have htrue1 : w1[trueW]?.getD false = true := by
      dsimp only [w1]; rw [evalGates_prefix left.1 w0 trueW (by omega), htrue0]
    have hy1_lt : ∀ u < 8 * n, ((List.range (8 * n)).map (· + 8 * n))[u]?.getD falseW <
        16 * n + 2 + left.1.length := by
      intro u hu; simp [List.getElem?_range hu]; omega
    have hy1_val : ∀ u < 8 * n, w1[((List.range (8 * n)).map (· + 8 * n))[u]?.getD falseW]?.getD false =
        (y.drop (8 * n))[u]?.getD false := by
      intro u hu
      simp only [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some,
        List.getElem?_drop]
      dsimp only [w1, w0]
      rw [evalGates_prefix left.1 w0 _ (by omega), evalGates_prefix gsConst y _ (by omega), add_comm]
    have hR := buildTree_spec G (8 * n) falseW (n - 1 - d) (by omega) (by omega)
      ((List.range (8 * n)).map (· + 8 * n)) (16 * n + 2 + left.1.length) w1 (y.drop (8 * n))
      hw1_len (by simp [hy]; omega) hfalse1 (by omega) hy1_lt hy1_val
    obtain ⟨hR_len, hR_lt, hR_val⟩ := hR
    have hw2_len : w2.length = baseC := by
      dsimp only [w2, baseC]; rw [evalGates_length, hw1_len]
    have hfalse2 : w2[falseW]?.getD false = false := by
      dsimp only [w2]; rw [evalGates_prefix right.1 w1 falseW (by omega), hfalse1]
    have htrue2 : w2[trueW]?.getD false = true := by
      dsimp only [w2]; rw [evalGates_prefix right.1 w1 trueW (by omega), htrue1]
    let tbl : List Bool :=
      bg.take (j * 2 ^ (n - d)) ++
        (ggmTree (n - 1 - d) (y.take (8 * n)) ++ ggmTree (n - 1 - d) (y.drop (8 * n))) ++
        bg.drop ((j + 1) * 2 ^ (n - d))
    have hjbnd : (j + 1) * 2 ^ (n - d) ≤ 2 ^ n := by
      have h1 : j + 1 ≤ 2 ^ d := hj
      calc (j + 1) * 2 ^ (n - d) ≤ 2 ^ d * 2 ^ (n - d) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ n := by rw [← pow_add, show d + (n - d) = n by omega]
    have hsub_len : (ggmTree (n - 1 - d) (y.take (8 * n)) ++ ggmTree (n - 1 - d) (y.drop (8 * n))).length =
        2 ^ (n - d) := by
      have hgl : ∀ m st, (ggmTree m st).length = 2 ^ m := by
        intro m; induction m with
        | zero => intro _; simp [ggmTree]
        | succ m ih => intro st; dsimp only [ggmTree]; rw [List.length_append, ih, ih, pow_succ, mul_two]
      rw [List.length_append, hgl, hgl, ← mul_two, ← pow_succ, show n - 1 - d + 1 = n - d by omega]
    have htbl_len : tbl.length = 2 ^ n := by
      dsimp only [tbl]
      rw [List.length_append, List.length_append, List.length_take, List.length_drop, hbg_len,
        hsub_len, Nat.min_eq_left (by nlinarith)]
      have : j * 2 ^ (n - d) + 2 ^ (n - d) = (j + 1) * 2 ^ (n - d) := by ring
      omega
    have htblW_eq : tblW.map (fun idx => w2[idx]?.getD false) = tbl := by
      dsimp only [tblW, tbl, prefW, suffW]
      rw [List.map_append, List.map_append, List.map_append, List.map_map, List.map_map]
      have hconst : ∀ l : List Bool, l.map ((fun idx => w2[idx]?.getD false) ∘ fun b => if b then trueW else falseW) = l := by
        intro l
        induction l with
        | nil => rfl
        | cons b t ih =>
          simp only [List.map_cons, Function.comp_apply, ih]
          cases b <;> simp [hfalse2, htrue2]
      have hL2 : left.2.map (fun idx => w2[idx]?.getD false) = ggmTree (n - 1 - d) (y.take (8 * n)) := by
        have hpres : left.2.map (fun idx => w2[idx]?.getD false) =
            left.2.map (fun idx => w1[idx]?.getD false) := by
          apply List.map_congr_left
          intro idx hidx
          dsimp only [w2]
          rw [evalGates_prefix right.1 w1 idx (by rw [hw1_len]; exact hL_lt idx hidx)]
        rw [hpres]; exact hL_val
      have hR2 : right.2.map (fun idx => w2[idx]?.getD false) = ggmTree (n - 1 - d) (y.drop (8 * n)) :=
        hR_val
      rw [hconst, hconst, hL2, hR2]
    have htblW_len : tblW.length = 2 ^ n := by
      have := congrArg List.length htblW_eq
      simpa [htbl_len] using this
    have htblW_lt : ∀ u < 2 ^ n, tblW[u]?.getD falseW < baseC := by
      intro u hu
      have hmem : tblW[u]?.getD falseW ∈ tblW := by
        have hu' : u < tblW.length := by omega
        rw [List.getElem?_eq_getElem hu', Option.getD_some]
        exact List.getElem_mem hu'
      generalize tblW[u]?.getD falseW = idx at hmem ⊢
      dsimp only [tblW, prefW, suffW] at hmem
      rcases List.mem_append.mp hmem with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩
          cases b <;> simp [trueW, falseW, baseC] <;> omega
        · rcases List.mem_append.mp h2 with hL' | hR'
          · have := hL_lt idx hL'; dsimp only [baseC, left]; omega
          · have := hR_lt idx hR'; dsimp only [baseC, left, right]; omega
      · rcases List.mem_map.mp h3 with ⟨b, _, rfl⟩
        cases b <;> simp [trueW, falseW, baseC] <;> omega
    have htblW_val : ∀ u < 2 ^ n, w2[tblW[u]?.getD falseW]?.getD false = tbl[u]?.getD false := by
      intro u hu
      have hgu : u < tblW.length := by omega
      have h1 := congrArg (fun l => l[u]?) htblW_eq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some] at h1
      have h2 := congrArg (fun o => o.getD false) h1
      simpa [List.getElem?_eq_getElem hgu] using h2
    have hC := eval_remapGates (2 ^ n) baseC falseW tblW c.1 w2 tbl hw2_len htbl_len
      hfalse2 (by dsimp only [falseW, baseC]; omega) htblW_lt htblW_val
    obtain ⟨_, _, hCmap⟩ := hC
    change runMC D y = runMC c tbl
    dsimp only [runMC, D, outC]
    rw [evalGates_append, evalGates_append, evalGates_append]
    change (c.2.map (remapIdx (2 ^ n) baseC falseW tblW c.1.length)).map
      (fun i => (evalGates gsC w2)[i]?.getD false) = _
    rw [List.map_map]
    apply List.map_congr_left
    intro o _
    exact hCmap o

end GGMH3Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1.H3 :=
  GGMH3Proof.h3_main

