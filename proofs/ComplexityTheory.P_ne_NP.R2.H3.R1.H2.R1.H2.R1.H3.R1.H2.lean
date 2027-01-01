import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H3.R1

/-!
# Depth-n GGM PRF to Short eval-Format NAND Circuit Compiler (`H2`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1.H2`:
given `n ≥ 600`, a valid `O(n^2)`-gate length-doubling NAND PRG circuit `G`, and a fixed seed
`s : Fin (8 * n) → Bool`, constructs an `eval`-format NAND description `code : List Bool` of
length `≤ (n + 1)^4` by hardcoding `s` onto constant wires `0`/`1`, layering `n` remapped copies
of `G` with `3 * (8 * n) + 1`-gate NAND multiplexers driven by `addr[0..n-1]`, double-negating
the output bit to the final wire, and encoding each gate index pair in `w = 4 * (n + 1)` big-endian bits.
-/

namespace GGMH2Proof

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
private abbrev MC := List Gate × List ℕ

private def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) w

private def runMC (c : MC) (x : List Bool) : List Bool :=
  let wires := evalGates c.1 x
  c.2.map (fun i => wires[i]?.getD false)

private def evalNand (gs : List (ℕ × ℕ)) (w : List Bool) : List Bool :=
  gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) w

private lemma evalNand_append (gs1 gs2 : List (ℕ × ℕ)) (w : List Bool) :
    evalNand (gs1 ++ gs2) w = evalNand gs2 (evalNand gs1 w) :=
  List.foldl_append

private lemma evalNand_length (gs : List (ℕ × ℕ)) (w : List Bool) :
    (evalNand gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalNand]
  | cons p rest ih =>
    simp only [evalNand, List.foldl_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private lemma evalNand_prefix (gs : List (ℕ × ℕ)) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (evalNand gs w)[i]? = w[i]? := by
  induction gs generalizing w with
  | nil => rfl
  | cons p rest ih =>
    simp only [evalNand, List.foldl_cons] at ih ⊢
    rw [ih (w ++ [_]) (by simp; omega), List.getElem?_append_left hi]

private def encodeNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => encodeNat w (x / 2) ++ [decide (x % 2 = 1)]

private lemma encodeNat_length (w x : ℕ) : (encodeNat w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [encodeNat, ih]

private lemma encodeNat_read (w x : ℕ) (hx : x < 2 ^ w) :
    (encodeNat w x).foldl (fun j b => 2 * j + cond b 1 0) 0 = x := by
  induction w generalizing x with
  | zero => simp at hx; subst hx; rfl
  | succ w ih =>
    rw [encodeNat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hdiv : x / 2 < 2 ^ w := by rw [pow_succ, mul_two] at hx; omega
    rw [ih (x / 2) hdiv]
    by_cases hm : x % 2 = 1
    · simp [hm]; omega
    · simp [hm]; omega

private def encodeGates (w : ℕ) (gs : List (ℕ × ℕ)) : List Bool :=
  gs.flatMap fun p => encodeNat w p.1 ++ encodeNat w p.2

private lemma encodeGates_length (w : ℕ) (gs : List (ℕ × ℕ)) :
    (encodeGates w gs).length = gs.length * (2 * w) := by
  induction gs with
  | nil => simp [encodeGates]
  | cons p rest ih =>
    simp only [encodeGates, List.flatMap_cons, List.length_append, encodeNat_length, List.length_cons] at ih ⊢
    rw [ih]; ring

private lemma encodeGates_drop_take_fst (w : ℕ) (gs : List (ℕ × ℕ)) (g : ℕ) (hg : g < gs.length) :
    ((encodeGates w gs).drop (2 * w * g)).take w = encodeNat w gs[g].1 := by
  induction gs generalizing g with
  | nil => simp at hg
  | cons p rest ih =>
    simp only [encodeGates, List.flatMap_cons]
    cases g with
    | zero =>
      simp only [mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.append_assoc, List.take_left' (encodeNat_length w p.1)]
    | succ g =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hg
      have hlen : (encodeNat w p.1 ++ encodeNat w p.2).length = 2 * w := by
        simp [encodeNat_length]; omega
      have hsplit : 2 * w * (g + 1) = (encodeNat w p.1 ++ encodeNat w p.2).length + 2 * w * g := by
        rw [hlen]; ring
      rw [hsplit, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left]
      simpa [encodeGates] using ih g hg

private lemma encodeGates_drop_take_snd (w : ℕ) (gs : List (ℕ × ℕ)) (g : ℕ) (hg : g < gs.length) :
    ((encodeGates w gs).drop (2 * w * g + w)).take w = encodeNat w gs[g].2 := by
  induction gs generalizing g with
  | nil => simp at hg
  | cons p rest ih =>
    simp only [encodeGates, List.flatMap_cons]
    cases g with
    | zero =>
      simp only [mul_zero, zero_add, List.getElem_cons_zero]
      rw [List.append_assoc, List.drop_left' (encodeNat_length w p.1),
        List.take_left' (encodeNat_length w p.2)]
    | succ g =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hg
      have hlen : (encodeNat w p.1 ++ encodeNat w p.2).length = 2 * w := by
        simp [encodeNat_length]; omega
      have hsplit : 2 * w * (g + 1) + w =
          (encodeNat w p.1 ++ encodeNat w p.2).length + (2 * w * g + w) := by
        rw [hlen]; ring
      rw [hsplit, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left]
      simpa [encodeGates] using ih g hg

private lemma eval_encodeGates (gs : List (ℕ × ℕ)) (addr : List Bool)
    (hbnd : ∀ p ∈ gs, p.1 < 2 ^ (4 * (addr.length + 1)) ∧ p.2 < 2 ^ (4 * (addr.length + 1))) :
    let bits := encodeGates (4 * (addr.length + 1)) gs
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    (if bits.length % (2 * w) = 0 then wires.getLastD false else false) =
      (evalNand gs (false :: true :: addr)).getLastD false := by
  intro bits w read wires
  have hwpos : 0 < 2 * w := by dsimp only [w]; omega
  have hblen : bits.length = gs.length * (2 * w) := encodeGates_length w gs
  have hdiv : bits.length / (2 * w) = gs.length := by rw [hblen, Nat.mul_div_cancel _ hwpos]
  have hmod : bits.length % (2 * w) = 0 := by rw [hblen, Nat.mul_mod_left]
  rw [if_pos hmod]
  congr 1
  dsimp only [wires]
  rw [hdiv]
  suffices h : ∀ k ≤ gs.length,
      (List.range k).foldl (fun (ws : List Bool) g =>
        let a := (ws[read (2 * w * g)]?).getD false
        let b := (ws[read (2 * w * g + w)]?).getD false
        ws ++ [!(a && b)]) (false :: true :: addr) =
      evalNand (gs.take k) (false :: true :: addr) by
    simpa [List.take_length] using h gs.length le_rfl
  intro k hk
  induction k with
  | zero => simp [evalNand]
  | succ k ih =>
    have hkl : k < gs.length := by omega
    rw [List.range_succ, List.foldl_append, ih (by omega), List.take_succ_eq_append_getElem hkl,
      evalNand_append]
    simp only [List.foldl_cons, List.foldl_nil, evalNand]
    have hmem : gs[k] ∈ gs := List.getElem_mem hkl
    have ⟨h1, h2⟩ := hbnd gs[k] hmem
    have hr1 : read (2 * w * k) = gs[k].1 := by
      dsimp only [read, bits]
      rw [encodeGates_drop_take_fst w gs k hkl]
      exact encodeNat_read w gs[k].1 h1
    have hr2 : read (2 * w * k + w) = gs[k].2 := by
      dsimp only [read, bits]
      rw [encodeGates_drop_take_snd w gs k hkl]
      exact encodeNat_read w gs[k].2 h2
    rw [hr1, hr2]

private def remapNand (k nextW : ℕ) (cur : List ℕ) (u : ℕ) : ℕ :=
  if u < k then cur[u]?.getD 0 else nextW + (u - k)

private lemma evalNand_remap_valid (k nextW : ℕ) (cur : List ℕ) (gs : List Gate)
    (w st : List Bool) (hw : w.length = nextW) (hst : st.length = k)
    (hvalid : ∀ i (hi : i < gs.length),
      (gs[i]).1 = (fun a b => !(a && b)) ∧ (gs[i]).2.1 < k + i ∧ (gs[i]).2.2 < k + i)
    (hcur_lt : ∀ u < k, cur[u]?.getD 0 < nextW)
    (hcur_val : ∀ u < k, w[cur[u]?.getD 0]?.getD false = st[u]?.getD false) :
    let gsN : List (ℕ × ℕ) := gs.map fun g => (remapNand k nextW cur g.2.1, remapNand k nextW cur g.2.2)
    let w' := evalNand gsN w
    let wG := evalGates gs st
    (∀ p ∈ gsN, p.1 < nextW + gs.length ∧ p.2 < nextW + gs.length) ∧
    (∀ u < nextW, w'[u]? = w[u]?) ∧
    (∀ t < gs.length, w'[nextW + t]? = wG[k + t]?) ∧
    (∀ u < k + gs.length, w'[remapNand k nextW cur u]?.getD false = wG[u]?.getD false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun _ _ => rfl, fun _ ht => by simp at ht, fun u hu => ?_⟩
    simp only [List.length_nil, add_zero] at hu
    simp only [List.map_nil, evalNand, evalGates, List.foldl_nil, remapNand, hu, ↓reduceIte]
    exact hcur_val u hu
  | append_singleton gs g ih =>
    have hvalid_pre : ∀ i (hi : i < gs.length),
        (gs[i]).1 = (fun a b => !(a && b)) ∧ (gs[i]).2.1 < k + i ∧ (gs[i]).2.2 < k + i := by
      intro i hi
      have h' := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using h'
    have hvalid_g : g.1 = (fun a b => !(a && b)) ∧ g.2.1 < k + gs.length ∧ g.2.2 < k + gs.length := by
      have h' := hvalid gs.length (by simp)
      simpa [List.getElem_append_right le_rfl] using h'
    obtain ⟨hbnd_pre, hpre, hnew, hmap⟩ := ih hvalid_pre
    let gsN := gs.map fun g => (remapNand k nextW cur g.2.1, remapNand k nextW cur g.2.2)
    let pLast := (remapNand k nextW cur g.2.1, remapNand k nextW cur g.2.2)
    let w1 := evalNand gsN w
    let wG1 := evalGates gs st
    have hw1_len : w1.length = nextW + gs.length := by
      dsimp only [w1, gsN]; rw [evalNand_length, hw, List.length_map]
    have hwG1_len : wG1.length = k + gs.length := by
      dsimp only [wG1]
      have hlen : ∀ (l : List Gate) (x : List Bool), (evalGates l x).length = x.length + l.length := by
        intro l; induction l with
        | nil => intro x; simp [evalGates]
        | cons a t ih' =>
          intro x; simp only [evalGates, List.foldl_cons] at ih' ⊢
          rw [ih' (x ++ [_]), List.length_append, List.length_singleton, List.length_cons]; omega
      rw [hlen, hst]
    have hbit :
        (!(w1[pLast.1]?.getD false && w1[pLast.2]?.getD false)) =
          g.1 (wG1[g.2.1]?.getD false) (wG1[g.2.2]?.getD false) := by
      dsimp only [pLast]
      rw [hmap g.2.1 hvalid_g.2.1, hmap g.2.2 hvalid_g.2.2, hvalid_g.1]
    have hmap_app : ((gs ++ [g]).map fun x => (remapNand k nextW cur x.2.1, remapNand k nextW cur x.2.2)) =
        gsN ++ [pLast] := by simp [gsN, pLast]
    have heval1 : evalNand (gsN ++ [pLast]) w = w1 ++ [g.1 (wG1[g.2.1]?.getD false) (wG1[g.2.2]?.getD false)] := by
      rw [evalNand_append]
      change evalNand [pLast] w1 = _
      simp only [evalNand, List.foldl_cons, List.foldl_nil, hbit]
    have heval2 : evalGates (gs ++ [g]) st = wG1 ++ [g.1 (wG1[g.2.1]?.getD false) (wG1[g.2.2]?.getD false)] := by
      simp [evalGates, wG1]
    have hpLast_lt : pLast.1 < nextW + (gs ++ [g]).length ∧ pLast.2 < nextW + (gs ++ [g]).length := by
      dsimp only [pLast, remapNand]
      have ⟨_, hg1, hg2⟩ := hvalid_g
      rw [List.length_append, List.length_singleton]
      constructor
      · split_ifs with hlt
        · have := hcur_lt _ hlt; omega
        · omega
      · split_ifs with hlt
        · have := hcur_lt _ hlt; omega
        · omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmap_app]
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · have ⟨a, b⟩ := hbnd_pre p h1
        rw [List.length_append, List.length_singleton]; omega
      · simp only [List.mem_singleton] at h2; subst h2; exact hpLast_lt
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
          List.getElem?_append_right (by omega), hwG1_len, Nat.sub_self]
    · rw [hmap_app, heval1, heval2]
      intro u hu
      dsimp only [remapNand]
      by_cases h1 : u < k
      · rw [if_pos h1, List.getElem?_append_left (by have := hcur_lt u h1; omega),
          hpre _ (hcur_lt u h1), hcur_val u h1, List.getElem?_append_left (by omega)]
        have hprefG : ∀ (l : List Gate) (x : List Bool) (i : ℕ), i < x.length → (evalGates l x)[i]? = x[i]? := by
          intro l; induction l with
          | nil => intro _ _ _; rfl
          | cons a t ih' =>
            intro x i hi; simp only [evalGates, List.foldl_cons] at ih' ⊢
            rw [ih' (x ++ [_]) i (by simp; omega), List.getElem?_append_left hi]
        exact congrArg (fun o => o.getD false) (hprefG gs st u (by omega)).symm
      · rw [if_neg h1]
        rw [List.length_append, List.length_singleton] at hu
        by_cases hlt : u - k < gs.length
        · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            hnew (u - k) hlt, show k + (u - k) = u by omega]
        · have heq : u - k = gs.length := by omega
          have hu_eq : u = k + gs.length := by omega
          rw [heq, hu_eq, List.getElem?_append_right (by omega), hw1_len, Nat.sub_self,
            List.getElem?_append_right (by omega), hwG1_len, Nat.sub_self]

private def buildMux (m wNot selW : ℕ) (outL outR : List ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i =>
    let base := wNot + 1 + 3 * i
    [(wNot, outL[i]?.getD 0), (selW, outR[i]?.getD 0), (base, base + 1)]

private lemma buildMux_length (m wNot selW : ℕ) (outL outR : List ℕ) :
    (buildMux m wNot selW outL outR).length = 3 * m := by
  dsimp only [buildMux]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp; omega

private lemma buildMux_spec (m wNot selW : ℕ) (outL outR : List ℕ)
    (w : List Bool) (sel : Bool)
    (hw : w.length = wNot + 1)
    (hselW : selW < wNot) (hwNot : w[wNot]?.getD false = !sel)
    (hsel : w[selW]?.getD false = sel)
    (hL_lt : ∀ i < m, outL[i]?.getD 0 < wNot)
    (hR_lt : ∀ i < m, outR[i]?.getD 0 < wNot) :
    let gs := buildMux m wNot selW outL outR
    let w' := evalNand gs w
    (∀ p ∈ gs, p.1 < wNot + 1 + 3 * m ∧ p.2 < wNot + 1 + 3 * m) ∧
    (∀ i < m, w'[wNot + 1 + 3 * i + 2]?.getD false =
      if sel then w[outR[i]?.getD 0]?.getD false else w[outL[i]?.getD 0]?.getD false) := by
  induction m with
  | zero =>
    simp [buildMux]
  | succ m ih =>
    obtain ⟨hbnd_pre, hval_pre⟩ := ih
      (fun i hi => hL_lt i (by omega)) (fun i hi => hR_lt i (by omega))
    let gsPre := buildMux m wNot selW outL outR
    let base := wNot + 1 + 3 * m
    let gsStep : List (ℕ × ℕ) :=
      [(wNot, outL[m]?.getD 0), (selW, outR[m]?.getD 0), (base, base + 1)]
    have hsplit : buildMux (m + 1) wNot selW outL outR = gsPre ++ gsStep := by
      dsimp only [buildMux, gsPre, gsStep, base]
      rw [List.range_succ, List.flatMap_append]
      simp
    let w1 := evalNand gsPre w
    have hw1_len : w1.length = base := by
      dsimp only [w1, gsPre, base]; rw [evalNand_length, hw, buildMux_length]
    have h1_not : w1[wNot]?.getD false = !sel := by
      dsimp only [w1]; rw [evalNand_prefix gsPre w wNot (by omega), hwNot]
    have h1_sel : w1[selW]?.getD false = sel := by
      dsimp only [w1]; rw [evalNand_prefix gsPre w selW (by omega), hsel]
    have h1_L : w1[outL[m]?.getD 0]?.getD false = w[outL[m]?.getD 0]?.getD false := by
      dsimp only [w1]; rw [evalNand_prefix gsPre w _ (by have := hL_lt m (by omega); omega)]
    have h1_R : w1[outR[m]?.getD 0]?.getD false = w[outR[m]?.getD 0]?.getD false := by
      dsimp only [w1]; rw [evalNand_prefix gsPre w _ (by have := hR_lt m (by omega); omega)]
    have heval : evalNand (gsPre ++ gsStep) w =
        w1 ++ [!(!sel && w[outL[m]?.getD 0]?.getD false),
               !(sel && w[outR[m]?.getD 0]?.getD false),
               !(!(!sel && w[outL[m]?.getD 0]?.getD false) && !(sel && w[outR[m]?.getD 0]?.getD false))] := by
      rw [evalNand_append]
      change evalNand gsStep w1 = _
      dsimp only [gsStep, evalNand]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [h1_not, h1_L]
      have h1a : (w1 ++ [!(!sel && w[outL[m]?.getD 0]?.getD false)])[selW]?.getD false = sel := by
        rw [List.getElem?_append_left (by omega), h1_sel]
      have h1b : (w1 ++ [!(!sel && w[outL[m]?.getD 0]?.getD false)])[outR[m]?.getD 0]?.getD false =
          w[outR[m]?.getD 0]?.getD false := by
        rw [List.getElem?_append_left (by have := hR_lt m (by omega); omega), h1_R]
      rw [h1a, h1b]
      have h2a : ((w1 ++ [!(!sel && w[outL[m]?.getD 0]?.getD false)]) ++
          [!(sel && w[outR[m]?.getD 0]?.getD false)])[base]?.getD false =
          !(!sel && w[outL[m]?.getD 0]?.getD false) := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hw1_len, Nat.sub_self]
        rfl
      have h2b : ((w1 ++ [!(!sel && w[outL[m]?.getD 0]?.getD false)]) ++
          [!(sel && w[outR[m]?.getD 0]?.getD false)])[base + 1]?.getD false =
          !(sel && w[outR[m]?.getD 0]?.getD false) := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hw1_len,
          show base + 1 - base = 1 by omega]
        rfl
      rw [h2a, h2b]
      simp [List.append_assoc]
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · have ⟨a, b⟩ := hbnd_pre p h1; omega
      · dsimp only [gsStep] at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · have := hL_lt m (by omega); omega
        · have := hR_lt m (by omega); omega
        · dsimp only [base]; omega
    · rw [hsplit, heval]
      intro i hi
      by_cases him : i < m
      · have hlt : wNot + 1 + 3 * i + 2 < w1.length := by rw [hw1_len]; dsimp only [base]; omega
        rw [List.getElem?_append_left hlt]
        exact hval_pre i him
      · have heq : i = m := by omega
        subst i
        rw [List.getElem?_append_right (by rw [hw1_len]; dsimp only [base]; omega), hw1_len]
        have hsub : wNot + 1 + 3 * m + 2 - base = 2 := by dsimp only [base]; omega
        rw [hsub]
        dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        cases sel <;> cases w[outL[m]?.getD 0]?.getD false <;>
          cases w[outR[m]?.getD 0]?.getD false <;> rfl

private def buildLayer (G : MC) (k selW : ℕ) (cur : List ℕ) (nextW : ℕ) : List (ℕ × ℕ) × List ℕ :=
  let gsG : List (ℕ × ℕ) := G.1.map fun g => (remapNand k nextW cur g.2.1, remapNand k nextW cur g.2.2)
  let outG : List ℕ := G.2.map (remapNand k nextW cur)
  let wNot := nextW + G.1.length
  let gsMux := buildMux k wNot selW (outG.take k) (outG.drop k)
  let nextCur := (List.range k).map fun i => wNot + 1 + 3 * i + 2
  (gsG ++ [(selW, selW)] ++ gsMux, nextCur)

private lemma buildLayer_length (G : MC) (k selW : ℕ) (cur : List ℕ) (nextW : ℕ) :
    (buildLayer G k selW cur nextW).1.length = G.1.length + 1 + 3 * k := by
  dsimp only [buildLayer]
  rw [List.length_append, List.length_append, List.length_map, List.length_singleton, buildMux_length]

private lemma buildLayer_spec (G : MC) (k selW : ℕ) (cur : List ℕ) (nextW : ℕ)
    (hGnand : (∀ o ∈ G.2, o < k + G.1.length) ∧
      ∀ i (hi : i < G.1.length),
        (G.1[i]).1 = (fun a b => !(a && b)) ∧ (G.1[i]).2.1 < k + i ∧ (G.1[i]).2.2 < k + i)
    (hGlen : G.2.length = 2 * k)
    (w st : List Bool) (sel : Bool)
    (hw : w.length = nextW) (hst : st.length = k)
    (hselW : selW < nextW) (hsel : w[selW]?.getD false = sel)
    (hcur_lt : ∀ u < k, cur[u]?.getD 0 < nextW)
    (hcur_val : ∀ u < k, w[cur[u]?.getD 0]?.getD false = st[u]?.getD false) :
    let res := buildLayer G k selW cur nextW
    let w' := evalNand res.1 w
    let nextSt := let out := runMC G st; if sel then out.drop k else out.take k
    (∀ p ∈ res.1, p.1 < nextW + res.1.length ∧ p.2 < nextW + res.1.length) ∧
    (∀ u < nextW, w'[u]? = w[u]?) ∧
    (∀ u < k, res.2[u]?.getD 0 < nextW + res.1.length) ∧
    (∀ u < k, w'[res.2[u]?.getD 0]?.getD false = nextSt[u]?.getD false) := by
  dsimp only [buildLayer]
  let gsG : List (ℕ × ℕ) := G.1.map fun g => (remapNand k nextW cur g.2.1, remapNand k nextW cur g.2.2)
  let outG : List ℕ := G.2.map (remapNand k nextW cur)
  let wNot := nextW + G.1.length
  let gsMux := buildMux k wNot selW (outG.take k) (outG.drop k)
  let nextCur := (List.range k).map fun i => wNot + 1 + 3 * i + 2
  have hG := evalNand_remap_valid k nextW cur G.1 w st hw hst hGnand.2 hcur_lt hcur_val
  obtain ⟨hbndG, hpreG, _, hmapG⟩ := hG
  let w1 := evalNand gsG w
  have hw1_len : w1.length = wNot := by
    dsimp only [w1, gsG, wNot]; rw [evalNand_length, hw, List.length_map]
  have hsel1 : w1[selW]?.getD false = sel := by
    rw [hpreG selW hselW, hsel]
  let w2 := evalNand [(selW, selW)] w1
  have hw2_eq : w2 = w1 ++ [!sel] := by
    dsimp only [w2, evalNand]; simp [hsel1]
  have hw2_len : w2.length = wNot + 1 := by rw [hw2_eq, List.length_append, List.length_singleton, hw1_len]
  have h2_not : w2[wNot]?.getD false = !sel := by
    rw [hw2_eq, List.getElem?_append_right (by omega), hw1_len, Nat.sub_self]; rfl
  have h2_sel : w2[selW]?.getD false = sel := by
    rw [hw2_eq, List.getElem?_append_left (by omega), hsel1]
  have houtG_lt : ∀ u < 2 * k, outG[u]?.getD 0 < wNot := by
    intro u hu
    have hgu : u < G.2.length := by omega
    simp only [outG, List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some, Option.getD_some,
      remapNand]
    have hmem : G.2[u] < k + G.1.length := hGnand.1 G.2[u] (List.getElem_mem hgu)
    split_ifs with hlt
    · have := hcur_lt _ hlt; dsimp only [wNot]; omega
    · dsimp only [wNot]; omega
  have houtG_val : ∀ u < 2 * k, w2[outG[u]?.getD 0]?.getD false = (runMC G st)[u]?.getD false := by
    intro u hu
    have hgu : u < G.2.length := by omega
    have hlt := houtG_lt u hu
    rw [hw2_eq, List.getElem?_append_left (by omega)]
    simp only [outG, runMC, List.getElem?_map, List.getElem?_eq_getElem hgu, Option.map_some, Option.getD_some]
    exact hmapG G.2[u] (hGnand.1 G.2[u] (List.getElem_mem hgu))
  have hL_lt : ∀ i < k, (outG.take k)[i]?.getD 0 < wNot := by
    intro i hi; rw [List.getElem?_take_of_lt hi]; exact houtG_lt i (by omega)
  have hR_lt : ∀ i < k, (outG.drop k)[i]?.getD 0 < wNot := by
    intro i hi; rw [List.getElem?_drop]; exact houtG_lt (k + i) (by omega)
  have hMux := buildMux_spec k wNot selW (outG.take k) (outG.drop k) w2 sel hw2_len
    (by dsimp only [wNot]; omega) h2_not h2_sel hL_lt hR_lt
  obtain ⟨hbndMux, hvalMux⟩ := hMux
  have hlen_tot : (gsG ++ [(selW, selW)] ++ gsMux).length = G.1.length + 1 + 3 * k := by
    rw [List.length_append, List.length_append, List.length_map, List.length_singleton, buildMux_length]
  have heval_tot : evalNand (gsG ++ [(selW, selW)] ++ gsMux) w = evalNand gsMux w2 := by
    rw [evalNand_append, evalNand_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlen_tot]
    intro p hp
    rcases List.mem_append.mp hp with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · have ⟨a, b⟩ := hbndG p h1; omega
      · simp only [List.mem_singleton] at h2; subst h2; omega
    · have ⟨a, b⟩ := hbndMux p h3; dsimp only [wNot] at a b; omega
  · rw [heval_tot]
    intro u hu
    rw [evalNand_prefix gsMux w2 u (by rw [hw2_len]; dsimp only [wNot]; omega),
      hw2_eq, List.getElem?_append_left (by rw [hw1_len]; dsimp only [wNot]; omega), hpreG u hu]
  · rw [hlen_tot]
    intro u hu
    simp only [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some]
    omega
  · rw [heval_tot]
    intro u hu
    simp only [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some]
    rw [hvalMux u hu]
    cases sel with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_take_of_lt hu]
      exact houtG_val u (by omega)
    | true =>
      simp only [↓reduceIte, List.getElem?_drop]
      exact houtG_val (k + u) (by omega)

private def buildLayers (G : MC) (k : ℕ) : ℕ → List ℕ → ℕ → List (ℕ × ℕ) × List ℕ
  | 0, cur, _ => ([], cur)
  | m + 1, cur, nextW =>
    let pre := buildLayers G k m cur nextW
    let step := buildLayer G k (2 + m) pre.2 (nextW + pre.1.length)
    (pre.1 ++ step.1, step.2)

private lemma buildLayers_length (G : MC) (k m : ℕ) (cur : List ℕ) (nextW : ℕ) :
    (buildLayers G k m cur nextW).1.length = m * (G.1.length + 1 + 3 * k) := by
  induction m with
  | zero => simp [buildLayers]
  | succ m ih =>
    dsimp only [buildLayers]
    rw [List.length_append, ih, buildLayer_length]
    ring

private lemma buildLayers_spec (G : MC) (k n m : ℕ) (hm : m ≤ n)
    (hGnand : (∀ o ∈ G.2, o < k + G.1.length) ∧
      ∀ i (hi : i < G.1.length),
        (G.1[i]).1 = (fun a b => !(a && b)) ∧ (G.1[i]).2.1 < k + i ∧ (G.1[i]).2.2 < k + i)
    (hGlen : G.2.length = 2 * k)
    (cur0 : List ℕ) (addr : List Bool) (haddr : addr.length = n) (st0 : List Bool) (hst0 : st0.length = k)
    (hcur0_lt : ∀ u < k, cur0[u]?.getD 0 < n + 2)
    (hcur0_val : ∀ u < k, (false :: true :: addr)[cur0[u]?.getD 0]?.getD false = st0[u]?.getD false) :
    let res := buildLayers G k m cur0 (n + 2)
    let w' := evalNand res.1 (false :: true :: addr)
    let stM := (addr.take m).foldl (fun st b => let out := runMC G st; if b then out.drop k else out.take k) st0
    (∀ p ∈ res.1, p.1 < n + 2 + res.1.length ∧ p.2 < n + 2 + res.1.length) ∧
    (∀ u < n + 2, w'[u]? = (false :: true :: addr)[u]?) ∧
    (∀ u < k, res.2[u]?.getD 0 < n + 2 + res.1.length) ∧
    (∀ u < k, w'[res.2[u]?.getD 0]?.getD false = stM[u]?.getD false) ∧
    stM.length = k := by
  induction m with
  | zero =>
    simp only [buildLayers, evalNand, List.foldl_nil, List.take_zero, List.length_nil, add_zero]
    exact ⟨by simp, by simp, hcur0_lt, hcur0_val, hst0⟩
  | succ m ih =>
    obtain ⟨hbnd1, hpre1, hcur1_lt, hcur1_val, hst1_len⟩ := ih (by omega)
    dsimp only [buildLayers]
    let pre := buildLayers G k m cur0 (n + 2)
    let step := buildLayer G k (2 + m) pre.2 (n + 2 + pre.1.length)
    let w1 := evalNand pre.1 (false :: true :: addr)
    let stM := (addr.take m).foldl (fun st b => let out := runMC G st; if b then out.drop k else out.take k) st0
    have hw1_len : w1.length = n + 2 + pre.1.length := by
      dsimp only [w1]; rw [evalNand_length]; simp [haddr]
    have hmn : m < addr.length := by omega
    have hsel_eq : w1[2 + m]?.getD false = addr[m] := by
      rw [hpre1 (2 + m) (by omega)]
      simp [show 2 + m = m + 1 + 1 by omega, List.getElem?_eq_getElem hmn]
    have hStep := buildLayer_spec G k (2 + m) pre.2 (n + 2 + pre.1.length) hGnand hGlen
      w1 stM addr[m] hw1_len hst1_len (by omega) hsel_eq hcur1_lt hcur1_val
    obtain ⟨hbnd2, hpre2, hcur2_lt, hcur2_val⟩ := hStep
    have htake : addr.take (m + 1) = addr.take m ++ [addr[m]] := List.take_succ_eq_append_getElem hmn
    have hst_next :
        (addr.take (m + 1)).foldl (fun st b => let out := runMC G st; if b then out.drop k else out.take k) st0 =
        (let out := runMC G stM; if addr[m] then out.drop k else out.take k) := by
      rw [htake, List.foldl_append]; rfl
    have heval : evalNand (pre.1 ++ step.1) (false :: true :: addr) = evalNand step.1 w1 :=
      evalNand_append pre.1 step.1 _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append]
      intro p hp
      dsimp only [pre, step] at hbnd2 ⊢
      rcases List.mem_append.mp hp with h1 | h2
      · have ⟨a, b⟩ := hbnd1 p h1; omega
      · have ⟨a, b⟩ := hbnd2 p h2; omega
    · rw [heval]
      intro u hu
      rw [hpre2 u (by omega), hpre1 u hu]
    · rw [List.length_append]
      intro u hu
      dsimp only [pre, step] at hcur2_lt ⊢
      have := hcur2_lt u hu; omega
    · rw [heval, hst_next]
      exact hcur2_val
    · rw [hst_next]
      cases addr[m] <;> simp [runMC, hGlen] <;> omega

private lemma pow4_lt_pow2_4 (m : ℕ) : m ^ 4 < 2 ^ (4 * m) := by
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  calc m ^ 4 < (2 ^ m) ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
    _ = 2 ^ (4 * m) := by rw [← pow_mul, mul_comm]

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro n hn G hGnand hGlen hGsize s
  let k := 8 * n
  let cur0 : List ℕ := List.ofFn (fun i : Fin k => if s i then 1 else 0)
  let res := buildLayers G k n cur0 (n + 2)
  let wEnd := n + 2 + res.1.length
  let outIdx := res.2[0]?.getD 0
  let gsAll : List (ℕ × ℕ) := res.1 ++ [(outIdx, outIdx), (wEnd, wEnd)]
  let w := 4 * (n + 1)
  let code : List Bool := encodeGates w gsAll
  have hgs_len : gsAll.length = n * (G.1.length + 1 + 24 * n) + 2 := by
    dsimp only [gsAll, res]
    rw [List.length_append, buildLayers_length]
    simp only [List.length_cons, List.length_nil, k]
    ring
  have hcode_len : code.length ≤ (n + 1) ^ 4 := by
    dsimp only [code]
    rw [encodeGates_length, hgs_len]
    dsimp only [w]
    have h2 : 2 * ((n * (G.1.length + 1 + 24 * n) + 2) * (2 * (4 * (n + 1)))) ≤ 2 * (n + 1) ^ 4 := by
      have hG2 : 16 * G.1.length ≤ n ^ 2 := hGsize
      have hlhs : 2 * ((n * (G.1.length + 1 + 24 * n) + 2) * (2 * (4 * (n + 1)))) =
          (n + 1) * (n * (16 * G.1.length + 16 + 384 * n) + 32) := by ring
      have hrhs : 2 * (n + 1) ^ 4 = (n + 1) * (2 * (n + 1) ^ 3) := by ring
      rw [hlhs, hrhs]
      apply Nat.mul_le_mul_left
      have : n * (16 * G.1.length + 16 + 384 * n) ≤ n * (n ^ 2 + 16 + 384 * n) :=
        Nat.mul_le_mul_left n (by omega)
      have hpoly : n * (n ^ 2 + 16 + 384 * n) + 32 ≤ 2 * (n + 1) ^ 3 := by nlinarith
      omega
    omega
  refine ⟨code, hcode_len, fun addr haddr => ?_⟩
  have hcur0_lt : ∀ u < k, cur0[u]?.getD 0 < n + 2 := by
    intro u hu
    simp only [cur0, List.getElem?_ofFn, hu, ↓reduceDIte, Option.getD_some]
    cases s ⟨u, hu⟩ <;> simp
  have hcur0_val : ∀ u < k, (false :: true :: addr)[cur0[u]?.getD 0]?.getD false =
      (List.ofFn s)[u]?.getD false := by
    intro u hu
    simp only [cur0, List.getElem?_ofFn, hu, ↓reduceDIte, Option.getD_some]
    cases hs : s ⟨u, hu⟩ <;> simp [hs, hu, k]
  have hLay := buildLayers_spec G k n n le_rfl hGnand (by dsimp only [k]; omega)
    cur0 addr haddr (List.ofFn s) (by simp [k]) hcur0_lt hcur0_val
  obtain ⟨hbnd1, _, hcur_lt, hcur_val, _⟩ := hLay
  have houtIdx_lt : outIdx < wEnd := hcur_lt 0 (by dsimp only [k]; omega)
  have hwEnd_lt : wEnd + 1 < 2 ^ (4 * (n + 1)) := by
    have h1 : wEnd + 1 ≤ (n + 1) ^ 4 := by
      have hres : res.1.length ≤ gsAll.length := by dsimp only [gsAll]; simp
      have hle : gsAll.length * (2 * w) ≤ (n + 1) ^ 4 := by
        simpa [code, encodeGates_length] using hcode_len
      dsimp only [wEnd, w] at hle ⊢
      nlinarith
    exact lt_of_le_of_lt h1 (pow4_lt_pow2_4 (n + 1))
  have hAll_bnd : ∀ p ∈ gsAll,
      p.1 < 2 ^ (4 * (addr.length + 1)) ∧ p.2 < 2 ^ (4 * (addr.length + 1)) := by
    rw [haddr]
    intro p hp
    dsimp only [gsAll] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · have ⟨a, b⟩ := hbnd1 p h1; dsimp only [wEnd, res] at hwEnd_lt ⊢; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> omega
  have heval_eq :
      (let bits := code
       let w' := 4 * (addr.length + 1)
       let read := fun start : ℕ =>
         ((bits.drop start).take w').foldl (fun j b => 2 * j + cond b 1 0) 0
       let wires := (List.range (bits.length / (2 * w'))).foldl (fun (wires : List Bool) g =>
         let a := (wires[read (2 * w' * g)]?).getD false
         let b := (wires[read (2 * w' * g + w')]?).getD false
         wires ++ [!(a && b)]) (false :: true :: addr)
       if bits.length % (2 * w') = 0 then wires.getLastD false else false) =
      (evalNand gsAll (false :: true :: addr)).getLastD false := by
    have hcode_w : code = encodeGates (4 * (addr.length + 1)) gsAll := by
      dsimp only [code, w]; rw [haddr]
    rw [hcode_w]
    exact eval_encodeGates gsAll addr hAll_bnd
  dsimp only
  rw [heval_eq]
  let wN := evalNand res.1 (false :: true :: addr)
  have hwN_len : wN.length = wEnd := by
    dsimp only [wN, wEnd]; rw [evalNand_length]; simp [haddr]
  have hfinal_val : (evalNand gsAll (false :: true :: addr)) =
      wN ++ [!wN[outIdx]?.getD false, !(!wN[outIdx]?.getD false)] := by
    dsimp only [gsAll]
    rw [evalNand_append]
    change evalNand [(outIdx, outIdx), (wEnd, wEnd)] wN = _
    simp only [evalNand, List.foldl_cons, List.foldl_nil, Bool.and_self]
    have hget : (wN ++ [!wN[outIdx]?.getD false])[wEnd]?.getD false = !wN[outIdx]?.getD false := by
      rw [List.getElem?_append_right (by omega), hwN_len, Nat.sub_self]; rfl
    rw [hget]
    simp [List.append_assoc]
  rw [hfinal_val]
  have hlast : (wN ++ [!wN[outIdx]?.getD false, !(!wN[outIdx]?.getD false)]).getLastD false =
      wN[outIdx]?.getD false := by
    have haux : ∀ (l : List Bool) (a b : Bool), (l ++ [a, b]).getLastD false = b := by
      intro l a b
      induction l with
      | nil => rfl
      | cons _ t ih => cases t <;> simp [List.getLastD, ih]
    rw [haux, Bool.not_not]
  rw [hlast]
  have h0 := hcur_val 0 (by dsimp only [k]; omega)
  have htake_full : addr.take n = addr := by rw [← haddr, List.take_length]
  rw [htake_full] at h0
  change wN[outIdx]?.getD false = _
  rw [h0]
  change (addr.foldl (fun st b => let out := runMC G st; if b then out.drop k else out.take k) (List.ofFn s))[0]?.getD false =
    (addr.foldl (fun st b => let out := runMC G st; if b then out.drop k else out.take k) (List.ofFn s)).headD false
  cases addr.foldl (fun st b => let out := runMC G st; if b then out.drop k else out.take k) (List.ofFn s) <;> rfl

end GGMH2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1_H3_R1.H2 :=
  GGMH2Proof.h2_main

