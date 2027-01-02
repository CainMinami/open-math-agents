import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Direct proof of Blum-Micali R1.H3: single-step hybrid MultiCircuit wrapper with constant wires and bounded iteration.
-/

namespace BMH3Proof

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
    refine ⟨fun _ _ => rfl, fun _ ht => by simp at ht, fun u => ?_⟩
    simp only [evalGates, remapGates, List.length_nil, List.range_zero, List.map_nil,
      List.foldl_nil, remapIdx]
    by_cases h1 : u < m
    · simp only [h1, ↓reduceIte]; exact hin_val u h1
    · simp only [h1, show ¬ u < m + 0 by omega, ↓reduceIte, hfalse]
      rw [List.getElem?_eq_none (by omega)]; rfl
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
      intro u hu; rw [List.getElem?_append_left (by omega), hpre u hu]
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
        rw [List.getElem?_eq_none (by simp [hwC1_len]; omega)]; rfl

private lemma remapIdx_lt (m base falseW : ℕ) (inW : List ℕ) (limit u : ℕ)
    (hfalse : falseW < base) (hin : ∀ i < m, inW[i]?.getD falseW < base) :
    remapIdx m base falseW inW limit u < base + limit := by
  dsimp only [remapIdx]
  split_ifs with h1 h2
  · have := hin u h1; omega
  · omega
  · omega

private def buildIterSafe (g : MC) (n falseW : ℕ) : ℕ → List ℕ → ℕ → List Gate × List ℕ
  | 0, inW, _ => ([], inW)
  | k + 1, inW, nextW =>
    let gs1 := remapGates (8 * n) nextW falseW inW g.1
    let out1 := g.2.map (remapIdx (8 * n) nextW falseW inW g.1.length)
    let rest := buildIterSafe g n falseW k (out1.drop n) (nextW + g.1.length)
    (gs1 ++ rest.1, out1.take n ++ rest.2)

private lemma buildIterSafe_length (g : MC) (n falseW k : ℕ) (inW : List ℕ) (nextW : ℕ) :
    (buildIterSafe g n falseW k inW nextW).1.length = k * g.1.length := by
  induction k generalizing inW nextW with
  | zero => simp [buildIterSafe]
  | succ k ih =>
    dsimp only [buildIterSafe]
    rw [List.length_append, remapGates_length, ih]; ring

private lemma buildIterSafe_spec (g : MC) (n falseW k : ℕ) (hglen : g.2.length = 9 * n)
    (inW : List ℕ) (nextW : ℕ) (w st : List Bool)
    (hw : w.length = nextW) (hst : st.length = 8 * n) (hin_len : inW.length = 8 * n)
    (hfalse : w[falseW]?.getD false = false) (hfalse_lt : falseW < nextW)
    (hin_lt : ∀ u < 8 * n, inW[u]?.getD falseW < nextW)
    (hin_val : ∀ u < 8 * n, w[inW[u]?.getD falseW]?.getD false = st[u]?.getD false) :
    let res := buildIterSafe g n falseW k inW nextW
    let w' := evalGates res.1 w
    let bmIter : ℕ → List Bool → List Bool :=
      Nat.rec (fun s => s) (fun _ rec s => let out := runMC g s; out.take n ++ rec (out.drop n))
    res.2.length = (8 + k) * n ∧
    (∀ idx ∈ res.2, idx < nextW + res.1.length) ∧
    res.2.map (fun idx => w'[idx]?.getD false) = bmIter k st := by
  induction k generalizing inW nextW w st with
  | zero =>
    dsimp only [buildIterSafe, evalGates, List.foldl_nil]
    refine ⟨by simp [hin_len], ?_, ?_⟩
    · intro idx hidx
      rcases List.mem_iff_getElem.mp hidx with ⟨u, hu, rfl⟩
      have := hin_lt u (by omega)
      simpa [List.getElem?_eq_getElem hu] using this
    · change inW.map (fun idx => w[idx]?.getD false) = st
      apply List.ext_getElem?
      intro u
      by_cases hu : u < 8 * n
      · have hu1 : u < inW.length := by omega
        have hu2 : u < st.length := by omega
        have hv := hin_val u hu
        simp only [List.getElem?_map, List.getElem?_eq_getElem hu1, Option.map_some,
          Option.getD_some, List.getElem?_eq_getElem hu2] at hv ⊢
        exact congrArg some hv
      · rw [List.getElem?_eq_none (by simp [hin_len]; omega), List.getElem?_eq_none (by omega)]
  | succ k ih =>
    dsimp only [buildIterSafe]
    let gs1 := remapGates (8 * n) nextW falseW inW g.1
    let out1 := g.2.map (remapIdx (8 * n) nextW falseW inW g.1.length)
    let rest := buildIterSafe g n falseW k (out1.drop n) (nextW + g.1.length)
    let w1 := evalGates gs1 w
    have hG := eval_remapGates (8 * n) nextW falseW inW g.1 w st hw hst hfalse hfalse_lt hin_lt hin_val
    obtain ⟨hGpre, _, hGmap⟩ := hG
    have hw1_len : w1.length = nextW + g.1.length := by
      dsimp only [w1, gs1]; rw [evalGates_length, hw, remapGates_length]
    have hfalse1 : w1[falseW]?.getD false = false := by rw [hGpre falseW hfalse_lt, hfalse]
    have hout1_len : out1.length = 9 * n := by simp [out1, hglen]
    have hout1_lt : ∀ u < 9 * n, out1[u]?.getD falseW < nextW + g.1.length := by
      intro u hu
      have hgu : u < g.2.length := by omega
      simp only [out1, List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some, Option.getD_some]
      exact remapIdx_lt (8 * n) nextW falseW inW g.1.length _ hfalse_lt hin_lt
    have hout1_val : ∀ u < 9 * n, w1[out1[u]?.getD falseW]?.getD false = (runMC g st)[u]?.getD false := by
      intro u hu
      have hgu : u < g.2.length := by omega
      simp only [out1, runMC, List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some, Option.getD_some]
      exact hGmap g.2[u]
    have hR := ih (out1.drop n) (nextW + g.1.length) w1 ((runMC g st).drop n)
      hw1_len (by simp [runMC, hglen]; omega) (by simp [hout1_len]; omega)
      hfalse1 (by omega)
      (fun u hu => by rw [List.getElem?_drop]; exact hout1_lt (n + u) (by omega))
      (fun u hu => by rw [List.getElem?_drop, List.getElem?_drop]; exact hout1_val (n + u) (by omega))
    obtain ⟨hR_len, hR_lt, hR_val⟩ := hR
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, List.length_take, hout1_len, Nat.min_eq_left (by omega), hR_len]; ring
    · intro idx hidx
      rw [List.length_append, remapGates_length]
      dsimp only [rest, out1] at hR_lt ⊢
      rcases List.mem_append.mp hidx with h1 | h2
      · have hm : idx ∈ out1 := List.mem_of_mem_take h1
        rcases List.mem_iff_getElem.mp hm with ⟨u, hu, rfl⟩
        have hlt := hout1_lt u (by omega)
        simp only [List.getElem?_eq_getElem hu, Option.getD_some] at hlt
        omega
      · have := hR_lt idx h2; omega
    · rw [evalGates_append, List.map_append]
      have htake_eq : (out1.take n).map (fun idx => (evalGates rest.1 w1)[idx]?.getD false) =
          (runMC g st).take n := by
        apply List.ext_getElem?
        intro u
        by_cases hu : u < n
        · have hgu : u < out1.length := by omega
          rw [List.getElem?_map, List.getElem?_take_of_lt hu, List.getElem?_take_of_lt hu,
            List.getElem?_eq_getElem hgu, Option.map_some]
          have hidx_lt : out1[u] < w1.length := by
            have := hout1_lt u (by omega)
            simp only [List.getElem?_eq_getElem hgu, Option.getD_some] at this
            omega
          rw [evalGates_prefix rest.1 w1 _ hidx_lt]
          have hv := hout1_val u (by omega)
          simp only [List.getElem?_eq_getElem hgu, Option.getD_some] at hv
          have hgu2 : u < (runMC g st).length := by simp [runMC, hglen]; omega
          rw [List.getElem?_eq_getElem hgu2] at hv ⊢
          simpa using hv
        · rw [List.getElem?_eq_none (by simp [hout1_len]; omega),
            List.getElem?_eq_none (by simp [runMC, hglen]; omega)]
      rw [htake_eq, hR_val]

private lemma sq_add_two_lt_pow (n : ℕ) (hn : 10 ≤ n) : n ^ 2 + 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 10
    · have hk9 : k = 9 := by omega
      subst hk9
      norm_num
    · have hih := ih (by omega)
      have hk10 : 10 ≤ k := by omega
      rw [pow_succ 2 k]; nlinarith

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro n hn g D _ hglen hgsize hDlen bmIter t ht pref hpref_len
  let gsConst : List Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
  let falseW : ℕ := 9 * n
  let trueW : ℕ := 9 * n + 1
  let inDrop : List ℕ := (List.range (8 * n)).map (· + n)
  let iterRes := buildIterSafe g n falseW (7 - t) inDrop (9 * n + 2)
  let prefW : List ℕ := pref.map fun b => if b then trueW else falseW
  let midW : List ℕ := List.range n
  let tblW : List ℕ := prefW ++ midW ++ iterRes.2
  let baseD : ℕ := 9 * n + 2 + iterRes.1.length
  let gsD := remapGates (16 * n) baseD falseW tblW D.1
  let outD := D.2.map (remapIdx (16 * n) baseD falseW tblW D.1.length)
  let D' : MC := (gsConst ++ iterRes.1 ++ gsD, outD)
  refine ⟨D', ?_, ?_⟩
  · dsimp only [D']
    rw [List.length_append, List.length_append, remapGates_length, buildIterSafe_length]
    have hcst : gsConst.length = 2 := rfl
    rw [hcst]
    have h7 : (7 - t) * g.1.length ≤ n ^ 2 := by
      have : 7 - t ≤ 7 := by omega
      have hmul : (7 - t) * g.1.length ≤ 7 * g.1.length := Nat.mul_le_mul_right _ this
      omega
    have hsq : n ^ 2 + 2 < 2 ^ n := sq_add_two_lt_pow n hn
    have h3n : 2 ^ n ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3n1 : 2 ^ (3 * n + 1) = 2 ^ (3 * n) + 2 ^ (3 * n) := by rw [pow_succ, mul_two]
    omega
  · intro y hy
    let w0 := evalGates gsConst y
    let w1 := evalGates iterRes.1 w0
    have hw0_len : w0.length = 9 * n + 2 := by dsimp only [w0, gsConst, evalGates]; simp [hy]
    have hfalse0 : w0[falseW]?.getD false = false := by dsimp only [w0, gsConst, falseW, evalGates]; simp [hy]
    have htrue0 : w0[trueW]?.getD false = true := by dsimp only [w0, gsConst, trueW, evalGates]; simp [hy]
    have hin_lt : ∀ u < 8 * n, inDrop[u]?.getD falseW < 9 * n + 2 := by
      intro u hu; simp [inDrop, List.getElem?_range hu]; omega
    have hin_val : ∀ u < 8 * n, w0[inDrop[u]?.getD falseW]?.getD false = (y.drop n)[u]?.getD false := by
      intro u hu
      simp only [inDrop, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some,
        List.getElem?_drop]
      dsimp only [w0]
      rw [evalGates_prefix gsConst y _ (by omega), add_comm]
    have hIt := buildIterSafe_spec g n falseW (7 - t) hglen inDrop (9 * n + 2) w0 (y.drop n)
      hw0_len (by simp [hy]; omega) (by simp [inDrop]) hfalse0 (by omega) hin_lt hin_val
    obtain ⟨hIt_len, hIt_lt, hIt_val⟩ := hIt
    have hw1_len : w1.length = baseD := by dsimp only [w1, baseD]; rw [evalGates_length, hw0_len]
    have hfalse1 : w1[falseW]?.getD false = false := by
      dsimp only [w1]; rw [evalGates_prefix iterRes.1 w0 falseW (by omega), hfalse0]
    have htrue1 : w1[trueW]?.getD false = true := by
      dsimp only [w1]; rw [evalGates_prefix iterRes.1 w0 trueW (by omega), htrue0]
    let tbl : List Bool := pref ++ y.take n ++ bmIter (7 - t) (y.drop n)
    have htblW_eq : tblW.map (fun idx => w1[idx]?.getD false) = tbl := by
      dsimp only [tblW, tbl, prefW, midW]
      rw [List.map_append, List.map_append, List.map_map]
      have hpref_eq : ∀ l : List Bool,
          l.map ((fun idx => w1[idx]?.getD false) ∘ fun b => if b then trueW else falseW) = l := by
        intro l
        induction l with
        | nil => rfl
        | cons b rest ih => cases b <;> simp [hfalse1, htrue1, ih]
      have hmid_eq : (List.range n).map (fun idx => w1[idx]?.getD false) = y.take n := by
        apply List.ext_getElem?
        intro u
        by_cases hu : u < n
        · rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, List.getElem?_take_of_lt hu]
          dsimp only [w1, w0]
          rw [evalGates_prefix iterRes.1 w0 u (by omega), evalGates_prefix gsConst y u (by omega)]
          have hyu : u < y.length := by omega
          simp [List.getElem?_eq_getElem hyu]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [hy]; omega)]
      change iterRes.2.map (fun idx => w1[idx]?.getD false) = bmIter (7 - t) (y.drop n) at hIt_val
      rw [hpref_eq pref, hmid_eq, hIt_val]
    have htblW_len : tblW.length = 16 * n := by
      dsimp only [tblW, prefW, midW]
      rw [List.length_append, List.length_append, List.length_map, List.length_range, hpref_len, hIt_len]
      have : t + 1 + (8 + (7 - t)) = 16 := by omega
      calc t * n + n + (8 + (7 - t)) * n = (t + 1 + (8 + (7 - t))) * n := by ring
        _ = 16 * n := by rw [this]
    have htbl_len : tbl.length = 16 * n := by
      have := congrArg List.length htblW_eq
      simpa [htblW_len] using this.symm
    have htblW_lt : ∀ u < 16 * n, tblW[u]?.getD falseW < baseD := by
      intro u hu
      have hmem : tblW[u]?.getD falseW ∈ tblW := by
        have hu' : u < tblW.length := by omega
        rw [List.getElem?_eq_getElem hu', Option.getD_some]
        exact List.getElem_mem hu'
      generalize tblW[u]?.getD falseW = idx at hmem ⊢
      dsimp only [tblW, prefW, midW] at hmem
      rcases List.mem_append.mp hmem with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩
          cases b <;> simp [trueW, falseW, baseD] <;> omega
        · have : idx < n := List.mem_range.mp h2; dsimp only [baseD]; omega
      · have := hIt_lt idx h3; dsimp only [baseD, iterRes]; omega
    have htblW_val : ∀ u < 16 * n, w1[tblW[u]?.getD falseW]?.getD false = tbl[u]?.getD false := by
      intro u hu
      have hgu : u < tblW.length := by omega
      have h1 := congrArg (fun l => l[u]?) htblW_eq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some] at h1
      have h2 := congrArg (fun o => o.getD false) h1
      simpa [List.getElem?_eq_getElem hgu] using h2
    have hD := eval_remapGates (16 * n) baseD falseW tblW D.1 w1 tbl hw1_len htbl_len
      hfalse1 (by dsimp only [falseW, baseD]; omega) htblW_lt htblW_val
    obtain ⟨_, _, hDmap⟩ := hD
    change runMC D' y = runMC D tbl
    dsimp only [runMC, D', outD]
    rw [evalGates_append, evalGates_append]
    change (D.2.map (remapIdx (16 * n) baseD falseW tblW D.1.length)).map
      (fun i => (evalGates gsD w1)[i]?.getD false) = _
    rw [List.map_map]
    apply List.map_congr_left
    intro o _
    exact hDmap o

end BMH3Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 :=
  BMH3Proof.h3_main
