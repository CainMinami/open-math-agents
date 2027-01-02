import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Direct proof of Blum-Micali R1.H2: 8-fold NAND MultiCircuit iteration with wire remapping.
-/

namespace BMH2Proof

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

private def remapValid (m base : ℕ) (inW : List ℕ) (u : ℕ) : ℕ :=
  if u < m then inW[u]?.getD 0 else base + (u - m)

private def remapGatesValid (m base : ℕ) (inW : List ℕ) (gs : List Gate) : List Gate :=
  gs.map fun g => (g.1, remapValid m base inW g.2.1, remapValid m base inW g.2.2)

private lemma eval_remapGatesValid (m base : ℕ) (inW : List ℕ) (gs : List Gate)
    (w x : List Bool) (hw : w.length = base) (hx : x.length = m)
    (hvalid : ∀ i (hi : i < gs.length),
      (gs[i]).1 = (fun a b => !(a && b)) ∧ (gs[i]).2.1 < m + i ∧ (gs[i]).2.2 < m + i)
    (hin_lt : ∀ u < m, inW[u]?.getD 0 < base)
    (hin_val : ∀ u < m, w[inW[u]?.getD 0]?.getD false = x[u]?.getD false) :
    let gs' := remapGatesValid m base inW gs
    let w' := evalGates gs' w
    let wC := evalGates gs x
    (∀ i (hi : i < gs'.length),
      (gs'[i]).1 = (fun a b => !(a && b)) ∧ (gs'[i]).2.1 < base + i ∧ (gs'[i]).2.2 < base + i) ∧
    (∀ u < base, w'[u]? = w[u]?) ∧
    (∀ t < gs.length, w'[base + t]? = wC[m + t]?) ∧
    (∀ u < m + gs.length, w'[remapValid m base inW u]?.getD false = wC[u]?.getD false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ hi => by simp [remapGatesValid] at hi, fun _ _ => rfl,
      fun _ ht => by simp at ht, fun u hu => ?_⟩
    simp only [List.length_nil, add_zero] at hu
    simp only [remapGatesValid, List.map_nil, evalGates, List.foldl_nil, remapValid, hu, ↓reduceIte]
    exact hin_val u hu
  | append_singleton gs g ih =>
    have hv_pre : ∀ i (hi : i < gs.length),
        (gs[i]).1 = (fun a b => !(a && b)) ∧ (gs[i]).2.1 < m + i ∧ (gs[i]).2.2 < m + i := by
      intro i hi
      have h' := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using h'
    have hv_g : g.1 = (fun a b => !(a && b)) ∧ g.2.1 < m + gs.length ∧ g.2.2 < m + gs.length := by
      have h' := hvalid gs.length (by simp)
      simpa [List.getElem_append_right le_rfl] using h'
    obtain ⟨hv', hpre, hnew, hmap⟩ := ih hv_pre
    let gs' := remapGatesValid m base inW gs
    let g' : Gate := (g.1, remapValid m base inW g.2.1, remapValid m base inW g.2.2)
    have hmap_app : remapGatesValid m base inW (gs ++ [g]) = gs' ++ [g'] := by
      simp [remapGatesValid, gs', g']
    let w1 := evalGates gs' w
    let wC1 := evalGates gs x
    have hw1_len : w1.length = base + gs.length := by
      dsimp only [w1, gs', remapGatesValid]; rw [evalGates_length, hw, List.length_map]
    have hwC1_len : wC1.length = m + gs.length := by
      dsimp only [wC1]; rw [evalGates_length, hx]
    have hbit : g'.1 (w1[g'.2.1]?.getD false) (w1[g'.2.2]?.getD false) =
        g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false) := by
      dsimp only [g']; rw [hmap g.2.1 hv_g.2.1, hmap g.2.2 hv_g.2.2]
    have heval1 : evalGates (gs' ++ [g']) w = w1 ++ [g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false)] := by
      rw [evalGates_append]; change evalGates [g'] w1 = _; simp only [evalGates, List.foldl_cons, List.foldl_nil, hbit]
    have heval2 : evalGates (gs ++ [g]) x = wC1 ++ [g.1 (wC1[g.2.1]?.getD false) (wC1[g.2.2]?.getD false)] := by
      rw [evalGates_append]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmap_app]
      intro i hi
      have hlen : gs'.length = gs.length := by simp [gs', remapGatesValid]
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < gs'.length
      · rw [List.getElem_append_left hlt]; exact hv' i hlt
      · have heq : i = gs'.length := by omega
        subst heq
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        dsimp only [g', remapValid]
        have ⟨hf, h1, h2⟩ := hv_g
        refine ⟨hf, ?_, ?_⟩
        · split_ifs with hlt1
          · have := hin_lt _ hlt1; omega
          · omega
        · split_ifs with hlt2
          · have := hin_lt _ hlt2; omega
          · omega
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
      dsimp only [remapValid]
      by_cases h1 : u < m
      · rw [if_pos h1, List.getElem?_append_left (by have := hin_lt u h1; omega),
          hpre _ (hin_lt u h1), hin_val u h1, List.getElem?_append_left (by omega)]
        exact congrArg (fun o => o.getD false) (evalGates_prefix gs x u (by omega)).symm
      · rw [if_neg h1]
        rw [List.length_append, List.length_singleton] at hu
        by_cases hlt : u - m < gs.length
        · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            hnew (u - m) hlt, show m + (u - m) = u by omega]
        · have heq : u - m = gs.length := by omega
          have hu_eq : u = m + gs.length := by omega
          rw [heq, hu_eq, List.getElem?_append_right (by omega), hw1_len, Nat.sub_self,
            List.getElem?_append_right (by omega), hwC1_len, Nat.sub_self]

private def buildIter (g : MC) (n : ℕ) : ℕ → List ℕ → ℕ → List Gate × List ℕ
  | 0, inW, _ => ([], inW)
  | k + 1, inW, nextW =>
    let gs1 := remapGatesValid (8 * n) nextW inW g.1
    let out1 := g.2.map (remapValid (8 * n) nextW inW)
    let rest := buildIter g n k (out1.drop n) (nextW + g.1.length)
    (gs1 ++ rest.1, out1.take n ++ rest.2)

private lemma buildIter_length (g : MC) (n k : ℕ) (inW : List ℕ) (nextW : ℕ) :
    (buildIter g n k inW nextW).1.length = k * g.1.length := by
  induction k generalizing inW nextW with
  | zero => simp [buildIter]
  | succ k ih =>
    dsimp only [buildIter]
    rw [List.length_append, show (remapGatesValid (8 * n) nextW inW g.1).length = g.1.length by
      simp [remapGatesValid], ih]
    ring

private lemma buildIter_spec (g : MC) (n k : ℕ)
    (hgnand : (∀ o ∈ g.2, o < 8 * n + g.1.length) ∧
      ∀ i (hi : i < g.1.length),
        (g.1[i]).1 = (fun a b => !(a && b)) ∧ (g.1[i]).2.1 < 8 * n + i ∧ (g.1[i]).2.2 < 8 * n + i)
    (hglen : g.2.length = 9 * n)
    (inW : List ℕ) (nextW : ℕ) (hin_len : inW.length = 8 * n)
    (hin_lt : ∀ u < 8 * n, inW[u]?.getD 0 < nextW) :
    let res := buildIter g n k inW nextW
    let bmIter : ℕ → List Bool → List Bool :=
      Nat.rec (fun st => st)
        (fun _ rec st => let out := runMC g st; out.take n ++ rec (out.drop n))
    res.2.length = (8 + k) * n ∧
    (∀ o ∈ res.2, o < nextW + res.1.length) ∧
    (∀ i (hi : i < res.1.length),
      (res.1[i]).1 = (fun a b => !(a && b)) ∧ (res.1[i]).2.1 < nextW + i ∧ (res.1[i]).2.2 < nextW + i) ∧
    (∀ (w st : List Bool), w.length = nextW → st.length = 8 * n →
      (∀ u < 8 * n, w[inW[u]?.getD 0]?.getD false = st[u]?.getD false) →
      res.2.map (fun idx => (evalGates res.1 w)[idx]?.getD false) = bmIter k st) := by
  induction k generalizing inW nextW with
  | zero =>
    dsimp only [buildIter]
    refine ⟨by simp [hin_len], ?_, fun _ hi => by simp at hi, ?_⟩
    · intro o ho
      rcases List.mem_iff_getElem.mp ho with ⟨u, hu, rfl⟩
      have hlt := hin_lt u (by omega)
      simpa [List.getElem?_eq_getElem hu] using hlt
    · intro w st _ hst hval
      change inW.map (fun idx => w[idx]?.getD false) = st
      apply List.ext_getElem?
      intro u
      by_cases hu : u < 8 * n
      · have hu1 : u < inW.length := by omega
        have hu2 : u < st.length := by omega
        have hv := hval u hu
        simp only [List.getElem?_map, List.getElem?_eq_getElem hu1, Option.map_some,
          Option.getD_some, List.getElem?_eq_getElem hu2] at hv ⊢
        exact congrArg some hv
      · rw [List.getElem?_eq_none (by simp [hin_len]; omega), List.getElem?_eq_none (by omega)]
  | succ k ih =>
    dsimp only [buildIter]
    let gs1 := remapGatesValid (8 * n) nextW inW g.1
    let out1 := g.2.map (remapValid (8 * n) nextW inW)
    let rest := buildIter g n k (out1.drop n) (nextW + g.1.length)
    have hout1_len : out1.length = 9 * n := by simp [out1, hglen]
    have hout1_lt : ∀ u < 9 * n, out1[u]?.getD 0 < nextW + g.1.length := by
      intro u hu
      have hgu : u < g.2.length := by omega
      simp only [out1, List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some, Option.getD_some,
        remapValid]
      have ho := hgnand.1 g.2[u] (List.getElem_mem hgu)
      split_ifs with hlt
      · have := hin_lt _ hlt; omega
      · omega
    have hdrop_len : (out1.drop n).length = 8 * n := by simp [hout1_len]; omega
    have hdrop_lt : ∀ u < 8 * n, (out1.drop n)[u]?.getD 0 < nextW + g.1.length := by
      intro u hu; rw [List.getElem?_drop]; exact hout1_lt (n + u) (by omega)
    obtain ⟨hR_len, hR_out, hR_val_g, hR_eval⟩ := ih (out1.drop n) (nextW + g.1.length) hdrop_len hdrop_lt
    have hgs1_len : gs1.length = g.1.length := by simp [gs1, remapGatesValid]
    have hgs1_val : ∀ i (hi : i < gs1.length),
        (gs1[i]).1 = (fun a b => !(a && b)) ∧ (gs1[i]).2.1 < nextW + i ∧ (gs1[i]).2.2 < nextW + i := by
      intro i hi
      have hgi : i < g.1.length := by omega
      simp only [gs1, remapGatesValid, List.getElem_map, remapValid]
      have ⟨hf, h1, h2⟩ := hgnand.2 i hgi
      refine ⟨hf, ?_, ?_⟩
      · split_ifs with hlt
        · have := hin_lt _ hlt; omega
        · omega
      · split_ifs with hlt
        · have := hin_lt _ hlt; omega
        · omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_take, hout1_len, Nat.min_eq_left (by omega), hR_len]
      ring
    · intro o ho
      rw [List.length_append, hgs1_len]
      rcases List.mem_append.mp ho with h1 | h2
      · have hm : o ∈ out1 := List.mem_of_mem_take h1
        rcases List.mem_iff_getElem.mp hm with ⟨u, hu, rfl⟩
        have hlt := hout1_lt u (by omega)
        simp only [List.getElem?_eq_getElem hu, Option.getD_some] at hlt
        omega
      · have := hR_out o h2; dsimp only [out1] at this; omega
    · intro i hi
      rw [List.length_append] at hi
      by_cases hlt : i < gs1.length
      · rw [List.getElem_append_left hlt]; exact hgs1_val i hlt
      · have hge : gs1.length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hge]
        have hi_lt : i - gs1.length < (buildIter g n k (out1.drop n) (nextW + g.1.length)).1.length := by
          change gs1.length + (buildIter g n k (out1.drop n) (nextW + g.1.length)).1.length > i at hi
          omega
        have ⟨hf, h1, h2⟩ := hR_val_g (i - gs1.length) hi_lt
        dsimp only [out1] at h1 h2 ⊢
        refine ⟨hf, by omega, by omega⟩
    · intro w st hw hst hval
      rw [evalGates_append, List.map_append]
      let w1 := evalGates gs1 w
      have hG := eval_remapGatesValid (8 * n) nextW inW g.1 w st hw hst hgnand.2 hin_lt hval
      obtain ⟨_, _, _, hGmap⟩ := hG
      have hw1_len : w1.length = nextW + g.1.length := by
        dsimp only [w1]; rw [evalGates_length, hw, hgs1_len]
      have hout1_val : ∀ u < 9 * n, w1[out1[u]?.getD 0]?.getD false = (runMC g st)[u]?.getD false := by
        intro u hu
        have hgu : u < g.2.length := by omega
        simp only [out1, runMC, List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some, Option.getD_some]
        exact hGmap g.2[u] (hgnand.1 g.2[u] (List.getElem_mem hgu))
      have htake_eq : (out1.take n).map (fun idx => (evalGates rest.1 w1)[idx]?.getD false) =
          (runMC g st).take n := by
        apply List.ext_getElem?
        intro u
        by_cases hu : u < n
        · have hu1 : u < (out1.take n).length := by simp [hout1_len]; omega
          have hu2 : u < ((runMC g st).take n).length := by simp [runMC, hglen]; omega
          rw [List.getElem?_map, List.getElem?_take_of_lt hu, List.getElem?_take_of_lt hu]
          have hgu : u < out1.length := by omega
          rw [List.getElem?_eq_getElem hgu, Option.map_some]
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
      have hdrop_val : ∀ u < 8 * n, w1[(out1.drop n)[u]?.getD 0]?.getD false =
          ((runMC g st).drop n)[u]?.getD false := by
        intro u hu
        rw [List.getElem?_drop, List.getElem?_drop]
        exact hout1_val (n + u) (by omega)
      have hrest_eq := hR_eval w1 ((runMC g st).drop n) hw1_len (by simp [runMC, hglen]; omega) hdrop_val
      rw [htake_eq, hrest_eq]

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro n hn g hgnand hglen hgsize
  let res := buildIter g n 8 (List.range (8 * n)) (8 * n)
  have hspec := buildIter_spec g n 8 hgnand hglen (List.range (8 * n)) (8 * n) (by simp)
    (fun u hu => by rw [List.getElem?_range hu]; simp [hu])
  obtain ⟨hOlen, hOlt, hGval, hGeval⟩ := hspec
  refine ⟨res, ⟨hOlt, hGval⟩, ?_, ?_, ?_⟩
  · simpa using hOlen
  · have hlen : res.1.length = 8 * g.1.length := buildIter_length g n 8 _ _
    omega
  · intro x hx
    exact hGeval x x hx hx (fun u hu => by rw [List.getElem?_range hu]; rfl)

end BMH2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  BMH2Proof.h2_main
