import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Direct proof of `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2.R1.H1` (Lupanov 1958 NAND Synthesis)

Proves the Lupanov (1958) circuit-compression lemma in the `{NAND}` basis:
for every `N : ℕ`, taking `n := max N (2 ^ 50)` and `r := n / 2`, every truth table
`t : Fin ((n + 1) ^ 3 + 4) → Bool` (embedded into the prefix of a `2 ^ r`-bit string) is computed
by an explicit NAND circuit `c : List Bool` of bit-length `≤ (r + 1) * n ^ 3` (i.e., `≤ n ^ 3 / 8`
NAND gates at `8 * (r + 1)` bits per gate).

Uses constant strip parameters `b = 17`, `s = 128`, `p = 1024` (`2 ^ 17 = 1024 * 128`),
`d := Nat.log 2 ((n + 1) ^ 3 + 4) + 1`, `a := d - 17`:
1. Row decoder (`a` vars): `≤ 5 * 2 ^ a` gates.
2. Column decoder (`17` vars): `≤ 5 * 2 ^ 17` gates.
3. For each of `1024` strips of `128` columns:
   - Strip disjunction library (`2 ^ 128` patterns): `≤ 3 * 2 ^ 128` gates.
   - Row-pattern bucket ORs (partitioning the `2 ^ a` rows): `3 * 2 ^ a` gates.
   - Combining `G_{i, S} ∧ D_{i, S}` into strip accumulator: `5 * 2 ^ 128` gates.
4. Zeroing top `r - d` address bits + final double-NOT: `≤ 3 * r + 2` gates.
Total gates `G ≤ 3077 * 2 ^ a + 8192 * 2 ^ 128 + 5 * 2 ^ 17 + 3 * r + 2 ≤ n ^ 3 / 8`.
-/

namespace LupanovH1Proof

/-! ## Section 1: Binary encoding & symbolic NAND gate evaluator -/

private def bitsToNat (l : List Bool) : ℕ :=
  l.foldl (fun j b => 2 * j + cond b 1 0) 0

private lemma bitsToNat_foldl_shift (l : List Bool) (init : ℕ) :
    l.foldl (fun j b => 2 * j + cond b 1 0) init = init * 2 ^ l.length + bitsToNat l := by
  induction l generalizing init with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.foldl_cons, List.length_cons]
    rw [ih (2 * init + cond b 1 0), ih (2 * 0 + cond b 1 0), pow_succ']
    ring

private lemma bitsToNat_append (l1 l2 : List Bool) :
    bitsToNat (l1 ++ l2) = bitsToNat l1 * 2 ^ l2.length + bitsToNat l2 := by
  simp only [bitsToNat, List.foldl_append]
  exact bitsToNat_foldl_shift l2 (bitsToNat l1)

private lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = cond b (2 ^ bs.length) 0 + bitsToNat bs := by
  have h := bitsToNat_append [b] bs
  rw [List.singleton_append] at h
  rw [h]
  cases b <;> simp [bitsToNat]

private lemma bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b bs ih =>
    rw [bitsToNat_cons, List.length_cons, pow_succ']
    cases b <;> (simp only [cond_false, cond_true]; omega)

private lemma bitsToNat_eq_zero_iff (l : List Bool) :
    bitsToNat l = 0 ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    rw [bitsToNat_cons]
    have hpos : 0 < 2 ^ bs.length := Nat.pos_of_ne_zero (by positivity)
    cases b
    · simp [ih]
    · simp only [cond_true, List.mem_cons, forall_eq_or_imp, Bool.true_eq_false, false_and, iff_false]
      omega

private def encodeNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => encodeNat w (x / 2) ++ [decide (x % 2 = 1)]

private lemma encodeNat_length (w x : ℕ) : (encodeNat w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [encodeNat, ih]

private lemma bitsToNat_encodeNat (w x : ℕ) (hx : x < 2 ^ w) :
    bitsToNat (encodeNat w x) = x := by
  induction w generalizing x with
  | zero => simp [encodeNat, bitsToNat]; omega
  | succ w ih =>
    rw [encodeNat, bitsToNat_append, ih (x / 2) (by rw [pow_succ] at hx; omega)]
    simp only [List.length_singleton, pow_one, bitsToNat, List.foldl_cons, List.foldl_nil]
    by_cases hodd : x % 2 = 1
    · simp [hodd]; omega
    · simp [hodd]; omega

private def evalGates (init : List Bool) (gs : List (ℕ × ℕ)) : List Bool :=
  gs.foldl (fun ws p => ws ++ [!((ws[p.1]?).getD false && (ws[p.2]?).getD false)]) init

private lemma evalGates_append (init : List Bool) (gs1 gs2 : List (ℕ × ℕ)) :
    evalGates init (gs1 ++ gs2) = evalGates (evalGates init gs1) gs2 := by
  simp [evalGates, List.foldl_append]

private lemma evalGates_length (init : List Bool) (gs : List (ℕ × ℕ)) :
    (evalGates init gs).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [evalGates]
  | cons p ps ih =>
    change (evalGates (init ++ [!((init[p.1]?).getD false && (init[p.2]?).getD false)]) ps).length =
      init.length + (ps.length + 1)
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma evalGates_getElem?_lt (init : List Bool) (gs : List (ℕ × ℕ)) {k : ℕ}
    (hk : k < init.length) :
    (evalGates init gs)[k]? = init[k]? := by
  induction gs generalizing init with
  | nil => rfl
  | cons p ps ih =>
    change (evalGates (init ++ [!((init[p.1]?).getD false && (init[p.2]?).getD false)]) ps)[k]? = init[k]?
    rw [ih (hk := by rw [List.length_append, List.length_singleton]; omega)]
    exact List.getElem?_append_left hk

private lemma evalGates_getD_lt (init : List Bool) (gs : List (ℕ × ℕ)) {k : ℕ}
    (hk : k < init.length) :
    ((evalGates init gs)[k]?).getD false = (init[k]?).getD false := by
  rw [evalGates_getElem?_lt init gs hk]

private lemma evalGates_single_last (ws : List Bool) (i j : ℕ) :
    ((evalGates ws [(i, j)])[ws.length]?).getD false =
      !((ws[i]?).getD false && (ws[j]?).getD false) := by
  simp [evalGates]

private def encodeGates (w : ℕ) (gs : List (ℕ × ℕ)) : List Bool :=
  gs.flatMap (fun p => encodeNat w p.1 ++ encodeNat w p.2)

private lemma encodeGates_length (w : ℕ) (gs : List (ℕ × ℕ)) :
    (encodeGates w gs).length = 2 * w * gs.length := by
  induction gs with
  | nil => simp [encodeGates]
  | cons p ps ih =>
    simp only [encodeGates, List.flatMap_cons, List.length_append, encodeNat_length, List.length_cons]
    have hps : (ps.flatMap (fun p => encodeNat w p.1 ++ encodeNat w p.2)).length = 2 * w * ps.length := ih
    rw [hps]; ring

private lemma encodeGates_slice (w : ℕ) (gs : List (ℕ × ℕ)) (g : ℕ) (hg : g < gs.length) :
    ((encodeGates w gs).drop (2 * w * g)).take w = encodeNat w (gs[g]).1 ∧
    ((encodeGates w gs).drop (2 * w * g + w)).take w = encodeNat w (gs[g]).2 := by
  induction gs generalizing g with
  | nil => simp at hg
  | cons p ps ih =>
    cases g with
    | zero =>
      simp only [encodeGates, List.flatMap_cons, Nat.mul_zero, List.drop_zero, Nat.zero_add,
        List.getElem_cons_zero]
      constructor
      · rw [List.append_assoc, List.take_left' (encodeNat_length w p.1)]
      · rw [List.append_assoc, List.drop_left' (encodeNat_length w p.1),
            List.take_left' (encodeNat_length w p.2)]
    | succ g =>
      simp only [encodeGates, List.flatMap_cons, List.getElem_cons_succ]
      have hlen_head : (encodeNat w p.1 ++ encodeNat w p.2).length = 2 * w := by
        simp [encodeNat_length]; omega
      have hg' : g < ps.length := by simp at hg; omega
      have h1 : 2 * w * (g + 1) = 2 * w + 2 * w * g := by ring
      rw [h1, Nat.add_assoc (2 * w), ← List.drop_drop, ← List.drop_drop,
          List.drop_left' hlen_head]
      exact ih g hg'

private lemma eval_encodeGates (addr : List Bool) (gs : List (ℕ × ℕ))
    (hbound : ∀ p ∈ gs, p.1 < 2 ^ (4 * (addr.length + 1)) ∧ p.2 < 2 ^ (4 * (addr.length + 1))) :
    let bits := encodeGates (4 * (addr.length + 1)) gs
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    (if bits.length % (2 * w) = 0 then wires.getLastD false else false) =
      (evalGates (false :: true :: addr) gs).getLastD false := by
  dsimp only
  set w := 4 * (addr.length + 1)
  have hw0 : 0 < 2 * w := by omega
  have hlen : (encodeGates w gs).length = 2 * w * gs.length := encodeGates_length w gs
  have hdiv : (encodeGates w gs).length / (2 * w) = gs.length := by
    rw [hlen, Nat.mul_div_right _ hw0]
  have hmod : (encodeGates w gs).length % (2 * w) = 0 := by
    rw [hlen, Nat.mul_mod_right]
  rw [hdiv, hmod, if_pos rfl]
  congr 1
  have hstep : ∀ k ≤ gs.length,
      (List.range k).foldl (fun (wires : List Bool) g =>
        let a := (wires[(((encodeGates w gs).drop (2 * w * g)).take w).foldl
          (fun j b => 2 * j + cond b 1 0) 0]?).getD false
        let b := (wires[(((encodeGates w gs).drop (2 * w * g + w)).take w).foldl
          (fun j b => 2 * j + cond b 1 0) 0]?).getD false
        wires ++ [!(a && b)]) (false :: true :: addr) =
      evalGates (false :: true :: addr) (gs.take k) := by
    intro k hk
    induction k with
    | zero => simp [evalGates]
    | succ k ih =>
      have hklt : k < gs.length := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), List.take_succ_eq_append_getElem hklt, evalGates_append]
      dsimp only [evalGates, List.foldl_cons, List.foldl_nil]
      obtain ⟨hs1, hs2⟩ := encodeGates_slice w gs k hklt
      have hmem : gs[k] ∈ gs := List.getElem_mem hklt
      obtain ⟨hb1, hb2⟩ := hbound (gs[k]) hmem
      have hr1 : (((encodeGates w gs).drop (2 * w * k)).take w).foldl
          (fun j b => 2 * j + cond b 1 0) 0 = (gs[k]).1 := by
        rw [hs1]; exact bitsToNat_encodeNat w (gs[k]).1 hb1
      have hr2 : (((encodeGates w gs).drop (2 * w * k + w)).take w).foldl
          (fun j b => 2 * j + cond b 1 0) 0 = (gs[k]).2 := by
        rw [hs2]; exact bitsToNat_encodeNat w (gs[k]).2 hb2
      rw [hr1, hr2]
  simpa using hstep gs.length le_rfl

/-! ## Section 2: Elementary NAND gate macros -/

private def mkNot (cur x : ℕ) : List (ℕ × ℕ) × ℕ :=
  ([(x, x)], cur)

private def mkAnd (cur x y : ℕ) : List (ℕ × ℕ) × ℕ :=
  ([(x, y), (cur, cur)], cur + 1)

private def mkOr (cur x y : ℕ) : List (ℕ × ℕ) × ℕ :=
  ([(x, x), (y, y), (cur, cur + 1)], cur + 2)

private lemma mkNot_spec (ws : List Bool) (x : ℕ) (hx : x < ws.length) :
    let res := mkNot ws.length x
    res.1.length = 1 ∧ res.2 < ws.length + res.1.length ∧
    (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
    ((evalGates ws res.1)[res.2]?).getD false = !((ws[x]?).getD false) := by
  refine ⟨rfl, by simp [mkNot], ?_, ?_⟩
  · intro p hp; simp only [mkNot, List.mem_singleton] at hp; subst hp
    simp only [mkNot, List.length_singleton]; omega
  · simp [mkNot, evalGates]

private lemma mkAnd_spec (ws : List Bool) (x y : ℕ) (hx : x < ws.length) (hy : y < ws.length) :
    let res := mkAnd ws.length x y
    res.1.length = 2 ∧ res.2 < ws.length + res.1.length ∧
    (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
    ((evalGates ws res.1)[res.2]?).getD false = (((ws[x]?).getD false) && ((ws[y]?).getD false)) := by
  refine ⟨rfl, by simp [mkAnd], ?_, ?_⟩
  · intro p hp; simp only [mkAnd, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (simp only [mkAnd, List.length_cons, List.length_nil]; omega)
  · set ws1 := evalGates ws [(x, y)]
    have hlen1 : ws1.length = ws.length + 1 := by simp [ws1, evalGates_length]
    change ((evalGates ws1 [(ws.length, ws.length)])[ws.length + 1]?).getD false = _
    rw [← hlen1, evalGates_single_last]
    have h0 : (ws1[ws.length]?).getD false = !((ws[x]?).getD false && (ws[y]?).getD false) :=
      evalGates_single_last ws x y
    rw [h0]
    simp

private lemma mkOr_spec (ws : List Bool) (x y : ℕ) (hx : x < ws.length) (hy : y < ws.length) :
    let res := mkOr ws.length x y
    res.1.length = 3 ∧ res.2 < ws.length + res.1.length ∧
    (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
    ((evalGates ws res.1)[res.2]?).getD false = (((ws[x]?).getD false) || ((ws[y]?).getD false)) := by
  refine ⟨rfl, by simp [mkOr], ?_, ?_⟩
  · intro p hp; simp only [mkOr, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> (simp only [mkOr, List.length_cons, List.length_nil]; omega)
  · set ws1 := evalGates ws [(x, x)]
    set ws2 := evalGates ws1 [(y, y)]
    have hl1 : ws1.length = ws.length + 1 := by simp [ws1, evalGates_length]
    have hl2 : ws2.length = ws.length + 2 := by simp [ws2, evalGates_length, hl1]
    have hv1 : (ws1[ws.length]?).getD false = !((ws[x]?).getD false) := by
      simpa [ws1] using evalGates_single_last ws x x
    have hv1_ws2 : (ws2[ws.length]?).getD false = !((ws[x]?).getD false) := by
      rw [evalGates_getD_lt ws1 [(y, y)] (by omega), hv1]
    have hvy_ws1 : (ws1[y]?).getD false = (ws[y]?).getD false := evalGates_getD_lt ws [(x, x)] hy
    have hv2 : (ws2[ws.length + 1]?).getD false = !((ws[y]?).getD false) := by
      rw [← hl1]
      simpa [ws2, hvy_ws1] using evalGates_single_last ws1 y y
    change ((evalGates ws2 [(ws.length, ws.length + 1)])[ws.length + 2]?).getD false = _
    rw [← hl2, evalGates_single_last, hv1_ws2, hv2]
    cases ((ws[x]?).getD false) <;> cases ((ws[y]?).getD false) <;> rfl

private lemma bounded_append {base : ℕ} {gs1 gs2 : List (ℕ × ℕ)}
    (h1 : ∀ p ∈ gs1, p.1 < base + gs1.length ∧ p.2 < base + gs1.length)
    (h2 : ∀ p ∈ gs2, p.1 < base + gs1.length + gs2.length ∧ p.2 < base + gs1.length + gs2.length) :
    ∀ p ∈ gs1 ++ gs2, p.1 < base + (gs1 ++ gs2).length ∧ p.2 < base + (gs1 ++ gs2).length := by
  intro p hp
  simp only [List.length_append, List.mem_append] at hp ⊢
  rcases hp with hp | hp
  · obtain ⟨a, b⟩ := h1 p hp; exact ⟨by omega, by omega⟩
  · obtain ⟨a, b⟩ := h2 p hp; exact ⟨by omega, by omega⟩

private def mkOrList (cur : ℕ) : List ℕ → List (ℕ × ℕ) × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let r1 := mkOrList cur xs
    let r2 := mkOr (cur + r1.1.length) x r1.2
    (r1.1 ++ r2.1, r2.2)

private lemma mkOrList_spec (ws : List Bool) (hw0 : 1 ≤ ws.length) (h0 : (ws[0]?).getD false = false) :
    ∀ xs : List ℕ, (∀ x ∈ xs, x < ws.length) →
      let res := mkOrList ws.length xs
      res.1.length = 3 * xs.length ∧
      res.2 < ws.length + res.1.length ∧
      (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
      ((evalGates ws res.1)[res.2]?).getD false = xs.any (fun x => (ws[x]?).getD false)
  | [], _ => ⟨rfl, by simp [mkOrList]; omega, by simp [mkOrList], by simp [mkOrList, evalGates, h0]⟩
  | x :: xs, hxs => by
    have hx : x < ws.length := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y < ws.length := fun y hy => hxs y (by simp [hy])
    obtain ⟨hl1, hw1, hb1, hv1⟩ := mkOrList_spec ws hw0 h0 xs hxs'
    set r1 := mkOrList ws.length xs
    set ws1 := evalGates ws r1.1
    have hws1_len : ws1.length = ws.length + r1.1.length := evalGates_length ws r1.1
    have h_or := mkOr_spec ws1 x r1.2 (by omega) (by omega)
    rw [hws1_len] at h_or
    obtain ⟨hl2, hw2, hb2, hv2⟩ := h_or
    set r2 := mkOr (ws.length + r1.1.length) x r1.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (r1.1 ++ r2.1).length = 3 * (xs.length + 1)
      rw [List.length_append, hl1, hl2]; omega
    · change r2.2 < ws.length + (r1.1 ++ r2.1).length
      rw [List.length_append]; omega
    · exact bounded_append hb1 hb2
    · change ((evalGates ws (r1.1 ++ r2.1))[r2.2]?).getD false = _
      rw [evalGates_append, hv2, evalGates_getD_lt ws r1.1 hx, hv1, List.any_cons]

private def mkAndMap (cur c : ℕ) : List ℕ → List (ℕ × ℕ) × List ℕ
  | [] => ([], [])
  | m :: ms =>
    let r1 := mkAnd cur c m
    let r2 := mkAndMap (cur + r1.1.length) c ms
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private lemma mkAndMap_spec (ws : List Bool) (c : ℕ) (hc : c < ws.length) :
    ∀ ms : List ℕ, (∀ m ∈ ms, m < ws.length) →
      let res := mkAndMap ws.length c ms
      res.1.length = 2 * ms.length ∧
      res.2.length = ms.length ∧
      (∀ w ∈ res.2, w < ws.length + res.1.length) ∧
      (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
      (∀ i < ms.length,
        ((evalGates ws res.1)[res.2.getD i 0]?).getD false =
          (((ws[c]?).getD false) && ((ws[ms.getD i 0]?).getD false)))
  | [], _ => ⟨rfl, rfl, by simp [mkAndMap], by simp [mkAndMap], by intro i hi; simp at hi⟩
  | m :: ms, hms => by
    have hm : m < ws.length := hms m (by simp)
    have hms' : ∀ y ∈ ms, y < ws.length := fun y hy => hms y (by simp [hy])
    obtain ⟨hl1, hw1, hb1, hv1⟩ := mkAnd_spec ws c m hc hm
    set r1 := mkAnd ws.length c m
    set ws1 := evalGates ws r1.1
    have hws1_len : ws1.length = ws.length + r1.1.length := evalGates_length ws r1.1
    have h2 := mkAndMap_spec ws1 c (by omega) ms (fun y hy => by have := hms' y hy; omega)
    rw [hws1_len] at h2
    obtain ⟨hl2, hml2, hw2, hb2, hv2⟩ := h2
    set r2 := mkAndMap (ws.length + r1.1.length) c ms
    refine ⟨?_, ?_, ?_, bounded_append hb1 hb2, ?_⟩
    · change (r1.1 ++ r2.1).length = 2 * (ms.length + 1)
      rw [List.length_append, hl1, hl2]; omega
    · change (r1.2 :: r2.2).length = ms.length + 1
      rw [List.length_cons, hml2]
    · intro w hw
      change w ∈ r1.2 :: r2.2 at hw
      change w < ws.length + (r1.1 ++ r2.1).length
      rw [List.length_append]
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · have := hw2 w hw; omega
    · intro i hi
      change ((evalGates ws (r1.1 ++ r2.1))[(r1.2 :: r2.2).getD i 0]?).getD false = _
      rw [evalGates_append]
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [evalGates_getD_lt ws1 r2.1 (by omega)]
        exact hv1
      | succ i =>
        simp only [List.getD_cons_succ]
        have hi' : i < ms.length := by simp at hi; omega
        have hstep := hv2 i hi'
        have hmi_lt : ms.getD i 0 < ws.length := by
          rw [List.getD_eq_getElem _ _ hi']; exact hms' _ (List.getElem_mem hi')
        rw [evalGates_getD_lt ws r1.1 hc, evalGates_getD_lt ws r1.1 hmi_lt] at hstep
        exact hstep

private def mkOrMap (cur c : ℕ) : List ℕ → List (ℕ × ℕ) × List ℕ
  | [] => ([], [])
  | m :: ms =>
    let r1 := mkOr cur c m
    let r2 := mkOrMap (cur + r1.1.length) c ms
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private lemma mkOrMap_spec (ws : List Bool) (c : ℕ) (hc : c < ws.length) :
    ∀ ms : List ℕ, (∀ m ∈ ms, m < ws.length) →
      let res := mkOrMap ws.length c ms
      res.1.length = 3 * ms.length ∧
      res.2.length = ms.length ∧
      (∀ w ∈ res.2, w < ws.length + res.1.length) ∧
      (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
      (∀ i < ms.length,
        ((evalGates ws res.1)[res.2.getD i 0]?).getD false =
          (((ws[c]?).getD false) || ((ws[ms.getD i 0]?).getD false)))
  | [], _ => ⟨rfl, rfl, by simp [mkOrMap], by simp [mkOrMap], by intro i hi; simp at hi⟩
  | m :: ms, hms => by
    have hm : m < ws.length := hms m (by simp)
    have hms' : ∀ y ∈ ms, y < ws.length := fun y hy => hms y (by simp [hy])
    obtain ⟨hl1, hw1, hb1, hv1⟩ := mkOr_spec ws c m hc hm
    set r1 := mkOr ws.length c m
    set ws1 := evalGates ws r1.1
    have hws1_len : ws1.length = ws.length + r1.1.length := evalGates_length ws r1.1
    have h2 := mkOrMap_spec ws1 c (by omega) ms (fun y hy => by have := hms' y hy; omega)
    rw [hws1_len] at h2
    obtain ⟨hl2, hml2, hw2, hb2, hv2⟩ := h2
    set r2 := mkOrMap (ws.length + r1.1.length) c ms
    refine ⟨?_, ?_, ?_, bounded_append hb1 hb2, ?_⟩
    · change (r1.1 ++ r2.1).length = 3 * (ms.length + 1)
      rw [List.length_append, hl1, hl2]; omega
    · change (r1.2 :: r2.2).length = ms.length + 1
      rw [List.length_cons, hml2]
    · intro w hw
      change w ∈ r1.2 :: r2.2 at hw
      change w < ws.length + (r1.1 ++ r2.1).length
      rw [List.length_append]
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · have := hw2 w hw; omega
    · intro i hi
      change ((evalGates ws (r1.1 ++ r2.1))[(r1.2 :: r2.2).getD i 0]?).getD false = _
      rw [evalGates_append]
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [evalGates_getD_lt ws1 r2.1 (by omega)]
        exact hv1
      | succ i =>
        simp only [List.getD_cons_succ]
        have hi' : i < ms.length := by simp at hi; omega
        have hstep := hv2 i hi'
        have hmi_lt : ms.getD i 0 < ws.length := by
          rw [List.getD_eq_getElem _ _ hi']; exact hms' _ (List.getElem_mem hi')
        rw [evalGates_getD_lt ws r1.1 hc, evalGates_getD_lt ws r1.1 hmi_lt] at hstep
        exact hstep

private def mkDecoder (cur : ℕ) : List ℕ → List (ℕ × ℕ) × List ℕ
  | [] => ([], [1])
  | v :: vs =>
    let rNot := mkNot cur v
    let rDec := mkDecoder (cur + rNot.1.length) vs
    let r0 := mkAndMap (cur + rNot.1.length + rDec.1.length) rNot.2 rDec.2
    let r1 := mkAndMap (cur + rNot.1.length + rDec.1.length + r0.1.length) v rDec.2
    (rNot.1 ++ rDec.1 ++ r0.1 ++ r1.1, r0.2 ++ r1.2)

private lemma mkDecoder_spec (ws : List Bool) (hw2 : 2 ≤ ws.length) (h1 : (ws[1]?).getD false = true) :
    ∀ vars : List ℕ, (∀ v ∈ vars, v < ws.length) →
      let res := mkDecoder ws.length vars
      res.1.length ≤ 5 * 2 ^ vars.length ∧
      res.2.length = 2 ^ vars.length ∧
      (∀ w ∈ res.2, w < ws.length + res.1.length) ∧
      (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
      (∀ u < 2 ^ vars.length,
        ((evalGates ws res.1)[res.2.getD u 0]?).getD false =
          decide (bitsToNat (vars.map (fun v => (ws[v]?).getD false)) = u))
  | [], _ => by
    refine ⟨by simp [mkDecoder], rfl, ?_, by simp [mkDecoder], ?_⟩
    · intro w hw; simp [mkDecoder] at hw; subst hw; omega
    · intro u hu; simp at hu; subst hu; simp [mkDecoder, evalGates, bitsToNat, h1]
  | v :: vs, hvars => by
    have hv : v < ws.length := hvars v (by simp)
    have hvs : ∀ x ∈ vs, x < ws.length := fun x hx => hvars x (by simp [hx])
    obtain ⟨hlN, hwN, hbN, hvalN⟩ := mkNot_spec ws v hv
    set rNot := mkNot ws.length v
    set ws1 := evalGates ws rNot.1
    have hws1_len : ws1.length = ws.length + rNot.1.length := evalGates_length ws rNot.1
    have h1_1 : (ws1[1]?).getD false = true := by rw [evalGates_getD_lt ws rNot.1 (by omega), h1]
    have hDec := mkDecoder_spec ws1 (by omega) h1_1 vs (fun x hx => by have := hvs x hx; omega)
    rw [hws1_len] at hDec
    obtain ⟨hlD, hmlD, hwD, hbD, hvalD⟩ := hDec
    set rDec := mkDecoder (ws.length + rNot.1.length) vs
    set ws2 := evalGates ws1 rDec.1
    have hws2_len : ws2.length = ws.length + rNot.1.length + rDec.1.length := by
      rw [evalGates_length, hws1_len]
    have h0 := mkAndMap_spec ws2 rNot.2 (by omega) rDec.2 (fun m hm => by have := hwD m hm; omega)
    rw [hws2_len] at h0
    obtain ⟨hl0, hml0, hw0, hb0, hval0⟩ := h0
    set r0 := mkAndMap (ws.length + rNot.1.length + rDec.1.length) rNot.2 rDec.2
    set ws3 := evalGates ws2 r0.1
    have hws3_len : ws3.length = ws.length + rNot.1.length + rDec.1.length + r0.1.length := by
      rw [evalGates_length, hws2_len]
    have h1m := mkAndMap_spec ws3 v (by omega) rDec.2 (fun m hm => by have := hwD m hm; omega)
    rw [hws3_len] at h1m
    obtain ⟨hl1, hml1, hw1, hb1, hval1⟩ := h1m
    set r1 := mkAndMap (ws.length + rNot.1.length + rDec.1.length + r0.1.length) v rDec.2
    have hlen_tot : (rNot.1 ++ rDec.1 ++ r0.1 ++ r1.1).length =
        rNot.1.length + rDec.1.length + r0.1.length + r1.1.length := by simp [Nat.add_assoc]
    have hbd_12 := bounded_append hbN hbD
    have hbd_123 : ∀ p ∈ rNot.1 ++ rDec.1 ++ r0.1,
        p.1 < ws.length + (rNot.1 ++ rDec.1 ++ r0.1).length ∧
        p.2 < ws.length + (rNot.1 ++ rDec.1 ++ r0.1).length := by
      refine bounded_append hbd_12 ?_; simpa [List.length_append, Nat.add_assoc] using hb0
    have hbd_all : ∀ p ∈ rNot.1 ++ rDec.1 ++ r0.1 ++ r1.1,
        p.1 < ws.length + (rNot.1 ++ rDec.1 ++ r0.1 ++ r1.1).length ∧
        p.2 < ws.length + (rNot.1 ++ rDec.1 ++ r0.1 ++ r1.1).length := by
      refine bounded_append hbd_123 ?_; simpa [List.length_append, Nat.add_assoc] using hb1
    refine ⟨?_, ?_, ?_, hbd_all, ?_⟩
    · change (rNot.1 ++ rDec.1 ++ r0.1 ++ r1.1).length ≤ 5 * 2 ^ (vs.length + 1)
      rw [hlen_tot, hlN, hl0, hl1, hmlD, pow_succ']
      have hpos : 1 ≤ 2 ^ vs.length := Nat.one_le_pow _ _ (by decide)
      omega
    · change (r0.2 ++ r1.2).length = 2 ^ (vs.length + 1)
      rw [List.length_append, hml0, hml1, hmlD, pow_succ']; omega
    · intro w hw
      change w ∈ r0.2 ++ r1.2 at hw
      change w < ws.length + (rNot.1 ++ rDec.1 ++ r0.1 ++ r1.1).length
      rw [hlen_tot]
      rcases List.mem_append.mp hw with hw | hw
      · have := hw0 w hw; omega
      · have := hw1 w hw; omega
    · intro u hu
      have hws_map : vs.map (fun x => (ws1[x]?).getD false) = vs.map (fun x => (ws[x]?).getD false) :=
        List.map_congr_left fun x hx => evalGates_getD_lt ws rNot.1 (hvs x hx)
      have hbits_lt : bitsToNat (vs.map (fun x => (ws[x]?).getD false)) < 2 ^ vs.length := by
        simpa using bitsToNat_lt (vs.map (fun x => (ws[x]?).getD false))
      change ((evalGates ws (rNot.1 ++ rDec.1 ++ r0.1 ++ r1.1))[(r0.2 ++ r1.2).getD u 0]?).getD false = _
      simp only [List.map_cons, bitsToNat_cons, List.length_map]
      rw [evalGates_append, evalGates_append, evalGates_append]
      by_cases hult : u < 2 ^ vs.length
      · have hget_u : (r0.2 ++ r1.2).getD u 0 = r0.2.getD u 0 := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
              List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        rw [hget_u]
        have hr0_lt : r0.2.getD u 0 < ws3.length := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          have hmem := List.getElem_mem (l := r0.2) (n := u) (by omega)
          have := hw0 _ hmem; omega
        rw [evalGates_getD_lt ws3 r1.1 hr0_lt]
        have hstep := hval0 u (by omega)
        have hnot_ws2 : (ws2[rNot.2]?).getD false = !((ws[v]?).getD false) := by
          rw [evalGates_getD_lt ws1 rDec.1 (by omega), hvalN]
        have hdec_ws2 : (ws2[rDec.2.getD u 0]?).getD false =
            decide (bitsToNat (vs.map (fun x => (ws[x]?).getD false)) = u) := by
          have hd := hvalD u hult
          rwa [hws_map] at hd
        rw [hnot_ws2, hdec_ws2] at hstep
        rw [hstep]
        cases hvb : (ws[v]?).getD false
        · simp
        · simp only [Bool.not_true, Bool.false_and, cond_true]
          symm; apply decide_eq_false; omega
      · have hu' : u - 2 ^ vs.length < 2 ^ vs.length := by
          rw [List.length_cons, pow_succ'] at hu; omega
        have hget_u : (r0.2 ++ r1.2).getD u 0 = r1.2.getD (u - 2 ^ vs.length) 0 := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          simp only [hml0, hmlD]
          rw [← List.getD_eq_getElem _ _ (by omega)]
        rw [hget_u]
        have hstep := hval1 (u - 2 ^ vs.length) (by omega)
        have hv_ws3 : (ws3[v]?).getD false = (ws[v]?).getD false := by
          rw [evalGates_getD_lt ws2 r0.1 (by omega), evalGates_getD_lt ws1 rDec.1 (by omega),
              evalGates_getD_lt ws rNot.1 hv]
        have hdec_lt : rDec.2.getD (u - 2 ^ vs.length) 0 < ws2.length := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          have hmem := List.getElem_mem (l := rDec.2) (n := u - 2 ^ vs.length) (by omega)
          have := hwD _ hmem; omega
        have hdec_ws3 : (ws3[rDec.2.getD (u - 2 ^ vs.length) 0]?).getD false =
            decide (bitsToNat (vs.map (fun x => (ws[x]?).getD false)) = u - 2 ^ vs.length) := by
          rw [evalGates_getD_lt ws2 r0.1 hdec_lt]
          have hd := hvalD (u - 2 ^ vs.length) hu'
          rwa [hws_map] at hd
        rw [hv_ws3, hdec_ws3] at hstep
        rw [hstep]
        cases hvb : (ws[v]?).getD false
        · simp only [Bool.false_and, cond_false, Nat.zero_add]
          symm; apply decide_eq_false; omega
        · simp only [Bool.true_and, cond_true]
          by_cases heq : bitsToNat (vs.map (fun x => (ws[x]?).getD false)) = u - 2 ^ vs.length
          · rw [decide_eq_true heq]; symm; apply decide_eq_true; omega
          · rw [decide_eq_false heq]; symm; apply decide_eq_false; omega

private def mkStripLib (cur : ℕ) : List ℕ → List (ℕ × ℕ) × List ℕ
  | [] => ([], [0])
  | c :: cs =>
    let r1 := mkStripLib cur cs
    let r2 := mkOrMap (cur + r1.1.length) c r1.2
    (r1.1 ++ r2.1, r1.2 ++ r2.2)

private lemma mkStripLib_spec (ws : List Bool) (hw1 : 1 ≤ ws.length) (h0 : (ws[0]?).getD false = false) :
    ∀ cols : List ℕ, (∀ c ∈ cols, c < ws.length) →
      let res := mkStripLib ws.length cols
      res.1.length ≤ 3 * 2 ^ cols.length ∧
      res.2.length = 2 ^ cols.length ∧
      (∀ w ∈ res.2, w < ws.length + res.1.length) ∧
      (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
      (∀ (mask : List Bool), mask.length = cols.length →
        ((evalGates ws res.1)[res.2.getD (bitsToNat mask) 0]?).getD false =
          (List.zipWith (fun b c => b && (ws[c]?).getD false) mask cols).any id)
  | [], _ => by
    refine ⟨by simp [mkStripLib], rfl, ?_, by simp [mkStripLib], ?_⟩
    · intro w hw; simp [mkStripLib] at hw; subst hw; omega
    · intro mask hml; cases mask with
      | nil => simp [mkStripLib, evalGates, bitsToNat, h0]
      | cons _ _ => simp at hml
  | c :: cs, hcols => by
    have hc : c < ws.length := hcols c (by simp)
    have hcs : ∀ x ∈ cs, x < ws.length := fun x hx => hcols x (by simp [hx])
    obtain ⟨hl1, hml1, hw1', hb1, hval1⟩ := mkStripLib_spec ws hw1 h0 cs hcs
    set r1 := mkStripLib ws.length cs
    set ws1 := evalGates ws r1.1
    have hws1_len : ws1.length = ws.length + r1.1.length := evalGates_length ws r1.1
    have h2 := mkOrMap_spec ws1 c (by omega) r1.2 (fun m hm => by have := hw1' m hm; omega)
    rw [hws1_len] at h2
    obtain ⟨hl2, hml2, hw2, hb2, hval2⟩ := h2
    set r2 := mkOrMap (ws.length + r1.1.length) c r1.2
    refine ⟨?_, ?_, ?_, bounded_append hb1 hb2, ?_⟩
    · change (r1.1 ++ r2.1).length ≤ 3 * 2 ^ (cs.length + 1)
      rw [List.length_append, hl2, hml1, pow_succ']; omega
    · change (r1.2 ++ r2.2).length = 2 ^ (cs.length + 1)
      rw [List.length_append, hml1, hml2, pow_succ']; omega
    · intro w hw
      change w ∈ r1.2 ++ r2.2 at hw
      change w < ws.length + (r1.1 ++ r2.1).length
      rw [List.length_append]
      rcases List.mem_append.mp hw with hw | hw
      · have := hw1' w hw; omega
      · have := hw2 w hw; omega
    · intro mask hml
      cases mask with
      | nil => simp at hml
      | cons b bs =>
        have hbs_len : bs.length = cs.length := by simp at hml; omega
        have hbs_lt : bitsToNat bs < 2 ^ cs.length := by
          simpa [hbs_len] using bitsToNat_lt bs
        change ((evalGates ws (r1.1 ++ r2.1))[(r1.2 ++ r2.2).getD (bitsToNat (b :: bs)) 0]?).getD false = _
        rw [evalGates_append, bitsToNat_cons, hbs_len]
        simp only [List.zipWith_cons_cons, List.any_cons, id_eq]
        cases b
        · simp only [cond_false, Nat.zero_add, Bool.false_and, Bool.false_or]
          have hget : (r1.2 ++ r2.2).getD (bitsToNat bs) 0 = r1.2.getD (bitsToNat bs) 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
                List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
          rw [hget]
          have hlt1 : r1.2.getD (bitsToNat bs) 0 < ws1.length := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            have hmem := List.getElem_mem (l := r1.2) (n := bitsToNat bs) (by omega)
            have := hw1' _ hmem; omega
          rw [evalGates_getD_lt ws1 r2.1 hlt1]
          exact hval1 bs hbs_len
        · simp only [cond_true, Bool.true_and]
          have hget : (r1.2 ++ r2.2).getD (2 ^ cs.length + bitsToNat bs) 0 = r2.2.getD (bitsToNat bs) 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hml1, hml2]; omega),
                List.getElem_append_right (by omega)]
            simp only [hml1, Nat.add_sub_cancel_left]
            rw [← List.getD_eq_getElem _ _ (by omega)]
          rw [hget]
          have hstep := hval2 (bitsToNat bs) (by omega)
          rw [evalGates_getD_lt ws r1.1 hc] at hstep
          rw [hstep, hval1 bs hbs_len]

/-! ## Section 3: Lupanov strip grouping & full synthesis -/

private lemma sum_filter_lengths {α : Type*} (L : List α) (g : α → ℕ) (B : ℕ)
    (hg : ∀ x ∈ L, g x < B) :
    ((List.range B).map (fun S => (L.filter (fun x => g x == S)).length)).sum = L.length := by
  induction L with
  | nil =>
    have h0 : (List.range B).map (fun _ => 0) = List.replicate B 0 := by simp [List.map_const']
    simp [h0]
  | cons a as ih =>
    have ha : g a < B := hg a (by simp)
    have has : ∀ x ∈ as, g x < B := fun x hx => hg x (by simp [hx])
    have hsum : ∀ (K : ℕ), g a < K →
        ((List.range K).map (fun S => ((a :: as).filter (fun x => g x == S)).length)).sum =
        ((List.range K).map (fun S => (as.filter (fun x => g x == S)).length)).sum + 1 := by
      intro K
      induction K with
      | zero => intro h; omega
      | succ K ihK =>
        intro hK
        rw [List.range_succ, List.map_append, List.sum_append,
            List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        by_cases heq : g a = K
        · have hrest : (List.range K).map (fun S => ((a :: as).filter (fun x => g x == S)).length) =
              (List.range K).map (fun S => (as.filter (fun x => g x == S)).length) := by
            apply List.map_congr_left
            intro S hS
            rw [List.mem_range] at hS
            have hne : (g a == S) = false := beq_false_of_ne (by omega)
            simp [hne]
          have hbeq : (g a == K) = true := beq_iff_eq.mpr heq
          rw [hrest, List.filter_cons, hbeq]
          simp [Nat.add_assoc]
        · have hlt : g a < K := by omega
          have hne : (g a == K) = false := beq_false_of_ne heq
          rw [ihK hlt, List.filter_cons, hne]
          simp; omega
    rw [hsum B ha, ih has, List.length_cons]

private def mkStripCombine (cur acc0 : ℕ) (rowMinterms libWires : List ℕ)
    (rowPat : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) × ℕ
  | [] => ([], acc0)
  | S :: Ss =>
    let rPrev := mkStripCombine cur acc0 rowMinterms libWires rowPat Ss
    let cur1 := cur + rPrev.1.length
    let bucket := (List.range rowMinterms.length).filter (fun u => rowPat u == S)
    let rWires := bucket.map (fun u => rowMinterms.getD u 0)
    let rOr := mkOrList cur1 rWires
    let rAnd := mkAnd (cur1 + rOr.1.length) rOr.2 (libWires.getD S 0)
    let rAcc := mkOr (cur1 + rOr.1.length + rAnd.1.length) rPrev.2 rAnd.2
    (rPrev.1 ++ rOr.1 ++ rAnd.1 ++ rAcc.1, rAcc.2)

private lemma mkStripCombine_spec (ws : List Bool) (hw1 : 1 ≤ ws.length) (h0 : (ws[0]?).getD false = false)
    (acc0 : ℕ) (hacc0 : acc0 < ws.length)
    (rowMinterms libWires : List ℕ)
    (hrow_lt : ∀ w ∈ rowMinterms, w < ws.length)
    (hlib_lt : ∀ w ∈ libWires, w < ws.length)
    (rowPat : ℕ → ℕ) :
    ∀ Ss : List ℕ,
      let res := mkStripCombine ws.length acc0 rowMinterms libWires rowPat Ss
      res.1.length = (Ss.map (fun S => 3 * ((List.range rowMinterms.length).filter (fun u => rowPat u == S)).length + 5)).sum ∧
      res.2 < ws.length + res.1.length ∧
      (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
      ((evalGates ws res.1)[res.2]?).getD false =
        (((ws[acc0]?).getD false) ||
          Ss.any (fun S =>
            (((List.range rowMinterms.length).filter (fun u => rowPat u == S)).any
              (fun u => (ws[rowMinterms.getD u 0]?).getD false)) &&
            ((ws[libWires.getD S 0]?).getD false)))
  | [] => ⟨rfl, by simp [mkStripCombine]; omega, by simp [mkStripCombine], by simp [mkStripCombine, evalGates]⟩
  | S :: Ss => by
    obtain ⟨hlP, hwP, hbP, hvP⟩ := mkStripCombine_spec ws hw1 h0 acc0 hacc0 rowMinterms libWires hrow_lt hlib_lt rowPat Ss
    set rPrev := mkStripCombine ws.length acc0 rowMinterms libWires rowPat Ss
    set ws1 := evalGates ws rPrev.1
    have hws1_len : ws1.length = ws.length + rPrev.1.length := evalGates_length ws rPrev.1
    have h0_1 : (ws1[0]?).getD false = false := by rw [evalGates_getD_lt ws rPrev.1 (by omega), h0]
    set bucket := (List.range rowMinterms.length).filter (fun u => rowPat u == S)
    set rWires := bucket.map (fun u => rowMinterms.getD u 0)
    have hrw_lt0 : ∀ w ∈ rWires, w < ws.length := by
      intro w hw
      simp only [rWires, List.mem_map] at hw
      obtain ⟨u, _, rfl⟩ := hw
      by_cases hu : u < rowMinterms.length
      · rw [List.getD_eq_getElem _ _ hu]; exact hrow_lt _ (List.getElem_mem hu)
      · rw [List.getD_eq_default _ _ (by omega)]; omega
    have hOr := mkOrList_spec ws1 (by omega) h0_1 rWires (fun w hw => by have := hrw_lt0 w hw; omega)
    rw [hws1_len] at hOr
    obtain ⟨hlOr, hwOr, hbOr, hvOr⟩ := hOr
    set rOr := mkOrList (ws.length + rPrev.1.length) rWires
    set ws2 := evalGates ws1 rOr.1
    have hws2_len : ws2.length = ws.length + rPrev.1.length + rOr.1.length := by
      rw [evalGates_length, hws1_len]
    have hlibS_lt0 : libWires.getD S 0 < ws.length := by
      by_cases hS : S < libWires.length
      · rw [List.getD_eq_getElem _ _ hS]; exact hlib_lt _ (List.getElem_mem hS)
      · rw [List.getD_eq_default _ _ (by omega)]; omega
    have hAnd := mkAnd_spec ws2 rOr.2 (libWires.getD S 0) (by omega) (by omega)
    rw [hws2_len] at hAnd
    obtain ⟨hlAnd, hwAnd, hbAnd, hvAnd⟩ := hAnd
    set rAnd := mkAnd (ws.length + rPrev.1.length + rOr.1.length) rOr.2 (libWires.getD S 0)
    set ws3 := evalGates ws2 rAnd.1
    have hws3_len : ws3.length = ws.length + rPrev.1.length + rOr.1.length + rAnd.1.length := by
      rw [evalGates_length, hws2_len]
    have hAcc := mkOr_spec ws3 rPrev.2 rAnd.2 (by omega) (by omega)
    rw [hws3_len] at hAcc
    obtain ⟨hlAcc, hwAcc, hbAcc, hvAcc⟩ := hAcc
    set rAcc := mkOr (ws.length + rPrev.1.length + rOr.1.length + rAnd.1.length) rPrev.2 rAnd.2
    have hlen_tot : (rPrev.1 ++ rOr.1 ++ rAnd.1 ++ rAcc.1).length =
        rPrev.1.length + rOr.1.length + rAnd.1.length + rAcc.1.length := by simp [Nat.add_assoc]
    have hbd1 := bounded_append hbP hbOr
    have hbd2 : ∀ p ∈ rPrev.1 ++ rOr.1 ++ rAnd.1,
        p.1 < ws.length + (rPrev.1 ++ rOr.1 ++ rAnd.1).length ∧
        p.2 < ws.length + (rPrev.1 ++ rOr.1 ++ rAnd.1).length := by
      refine bounded_append hbd1 ?_; simpa [List.length_append, Nat.add_assoc] using hbAnd
    have hbd3 : ∀ p ∈ rPrev.1 ++ rOr.1 ++ rAnd.1 ++ rAcc.1,
        p.1 < ws.length + (rPrev.1 ++ rOr.1 ++ rAnd.1 ++ rAcc.1).length ∧
        p.2 < ws.length + (rPrev.1 ++ rOr.1 ++ rAnd.1 ++ rAcc.1).length := by
      refine bounded_append hbd2 ?_; simpa [List.length_append, Nat.add_assoc] using hbAcc
    refine ⟨?_, ?_, hbd3, ?_⟩
    · change (rPrev.1 ++ rOr.1 ++ rAnd.1 ++ rAcc.1).length = _
      rw [hlen_tot, hlP, hlOr, hlAnd, hlAcc, List.map_cons, List.sum_cons]
      have hrw_len : rWires.length = ((List.range rowMinterms.length).filter (fun u => rowPat u == S)).length := by
        simp [rWires, bucket]
      rw [hrw_len]; omega
    · change rAcc.2 < ws.length + (rPrev.1 ++ rOr.1 ++ rAnd.1 ++ rAcc.1).length
      rw [hlen_tot]; omega
    · change ((evalGates ws (rPrev.1 ++ rOr.1 ++ rAnd.1 ++ rAcc.1))[rAcc.2]?).getD false = _
      rw [evalGates_append, evalGates_append, evalGates_append, List.any_cons]
      change ((evalGates ws3 rAcc.1)[rAcc.2]?).getD false = _
      rw [hvAcc]
      have hprev_ws3 : (ws3[rPrev.2]?).getD false = (ws1[rPrev.2]?).getD false := by
        rw [evalGates_getD_lt ws2 rAnd.1 (by omega), evalGates_getD_lt ws1 rOr.1 (by omega)]
      have hlib_ws2 : (ws2[libWires.getD S 0]?).getD false = (ws[libWires.getD S 0]?).getD false := by
        rw [evalGates_getD_lt ws1 rOr.1 (by omega), evalGates_getD_lt ws rPrev.1 hlibS_lt0]
      have hany_eq : rWires.any (fun w => (ws1[w]?).getD false) =
          bucket.any (fun u => (ws[rowMinterms.getD u 0]?).getD false) := by
        apply Bool.eq_iff_iff.mpr
        simp only [rWires, List.any_eq_true, List.mem_map]
        constructor
        · rintro ⟨w, ⟨u, hu, rfl⟩, hwu⟩
          have hlt_u : rowMinterms.getD u 0 < ws.length := hrw_lt0 _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
          rw [evalGates_getD_lt ws rPrev.1 hlt_u] at hwu
          exact ⟨u, hu, hwu⟩
        · rintro ⟨u, hu, hwu⟩
          have hlt_u : rowMinterms.getD u 0 < ws.length := hrw_lt0 _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
          refine ⟨rowMinterms.getD u 0, ⟨u, hu, rfl⟩, ?_⟩
          rw [evalGates_getD_lt ws rPrev.1 hlt_u]; exact hwu
      rw [hprev_ws3, hvP, hvAnd, hvOr, hlib_ws2, hany_eq]
      cases ((ws[acc0]?).getD false) <;> cases (Ss.any _) <;>
        cases (bucket.any _ && (ws[libWires.getD S 0]?).getD false) <;> rfl

private def mkAllStrips (cur acc0 s : ℕ) (rowMinterms colMinterms : List ℕ)
    (f : ℕ → ℕ → Bool) : List ℕ → List (ℕ × ℕ) × ℕ
  | [] => ([], acc0)
  | i :: is =>
    let rPrev := mkAllStrips cur acc0 s rowMinterms colMinterms f is
    let cur1 := cur + rPrev.1.length
    let colSlice := (colMinterms.drop (s * i)).take s
    let rLib := mkStripLib cur1 colSlice
    let rowPat := fun u : ℕ => bitsToNat ((List.range s).map (fun j => f u (s * i + j)))
    let rComb := mkStripCombine (cur1 + rLib.1.length) rPrev.2 rowMinterms rLib.2 rowPat (List.range (2 ^ s))
    (rPrev.1 ++ rLib.1 ++ rComb.1, rComb.2)

private lemma mkAllStrips_spec (ws : List Bool) (hw1 : 1 ≤ ws.length) (h0 : (ws[0]?).getD false = false)
    (acc0 : ℕ) (hacc0 : acc0 < ws.length)
    (s : ℕ) (rowMinterms colMinterms : List ℕ)
    (hrow_lt : ∀ w ∈ rowMinterms, w < ws.length)
    (hcol_lt : ∀ w ∈ colMinterms, w < ws.length)
    (f : ℕ → ℕ → Bool)
    (u0 v0 : ℕ) (hu0 : u0 < rowMinterms.length)
    (hrow_val : ∀ u < rowMinterms.length, (ws[rowMinterms.getD u 0]?).getD false = decide (u = u0))
    (hcol_val : ∀ v < colMinterms.length, (ws[colMinterms.getD v 0]?).getD false = decide (v = v0)) :
    ∀ is : List ℕ, (∀ i ∈ is, s * (i + 1) ≤ colMinterms.length) →
      let res := mkAllStrips ws.length acc0 s rowMinterms colMinterms f is
      res.1.length ≤ is.length * (3 * rowMinterms.length + 8 * 2 ^ s) ∧
      res.2 < ws.length + res.1.length ∧
      (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
      ((evalGates ws res.1)[res.2]?).getD false =
        (((ws[acc0]?).getD false) ||
          is.any (fun i =>
            (List.range s).any (fun j => f u0 (s * i + j) && decide (s * i + j = v0))))
  | [], _ => ⟨by simp [mkAllStrips], by simp [mkAllStrips]; omega, by simp [mkAllStrips],
      by simp [mkAllStrips, evalGates]⟩
  | i :: is, his => by
    have hi_bd : s * (i + 1) ≤ colMinterms.length := his i (by simp)
    have his' : ∀ i' ∈ is, s * (i' + 1) ≤ colMinterms.length := fun i' hi' => his i' (by simp [hi'])
    obtain ⟨hlP, hwP, hbP, hvP⟩ :=
      mkAllStrips_spec ws hw1 h0 acc0 hacc0 s rowMinterms colMinterms hrow_lt hcol_lt f u0 v0 hu0 hrow_val hcol_val is his'
    set rPrev := mkAllStrips ws.length acc0 s rowMinterms colMinterms f is
    set ws1 := evalGates ws rPrev.1
    have hws1_len : ws1.length = ws.length + rPrev.1.length := evalGates_length ws rPrev.1
    have h0_1 : (ws1[0]?).getD false = false := by rw [evalGates_getD_lt ws rPrev.1 (by omega), h0]
    set colSlice := (colMinterms.drop (s * i)).take s
    have hcs_len : colSlice.length = s := by
      simp only [colSlice, List.length_take, List.length_drop]
      have : s * (i + 1) = s * i + s := by ring
      omega
    have hcs_lt0 : ∀ c ∈ colSlice, c < ws.length := fun c hc =>
      hcol_lt c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
    have hLib := mkStripLib_spec ws1 (by omega) h0_1 colSlice (fun c hc => by have := hcs_lt0 c hc; omega)
    rw [hws1_len] at hLib
    obtain ⟨hlLib, hmlLib, hwLib, hbLib, hvLib⟩ := hLib
    set rLib := mkStripLib (ws.length + rPrev.1.length) colSlice
    set ws2 := evalGates ws1 rLib.1
    have hws2_len : ws2.length = ws.length + rPrev.1.length + rLib.1.length := by
      rw [evalGates_length, hws1_len]
    have h0_2 : (ws2[0]?).getD false = false := by rw [evalGates_getD_lt ws1 rLib.1 (by omega), h0_1]
    set rowPat := fun u : ℕ => bitsToNat ((List.range s).map (fun j => f u (s * i + j)))
    have hComb := mkStripCombine_spec ws2 (by omega) h0_2 rPrev.2 (by omega) rowMinterms rLib.2
      (fun w hw => by have := hrow_lt w hw; omega) (fun w hw => by have := hwLib w hw; omega)
      rowPat (List.range (2 ^ s))
    rw [hws2_len] at hComb
    obtain ⟨hlComb, hwComb, hbComb, hvComb⟩ := hComb
    set rComb := mkStripCombine (ws.length + rPrev.1.length + rLib.1.length) rPrev.2 rowMinterms rLib.2 rowPat (List.range (2 ^ s))
    have hsum_comb : rComb.1.length = 3 * rowMinterms.length + 5 * 2 ^ s := by
      rw [hlComb]
      have hsplit : ∀ L : List ℕ,
          (L.map (fun S => 3 * ((List.range rowMinterms.length).filter (fun u => rowPat u == S)).length + 5)).sum =
          3 * (L.map (fun S => ((List.range rowMinterms.length).filter (fun u => rowPat u == S)).length)).sum + 5 * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons S Ss ihL => simp only [List.map_cons, List.sum_cons, List.length_cons, ihL]; ring
      rw [hsplit, List.length_range]
      have hpat_lt : ∀ u ∈ List.range rowMinterms.length, rowPat u < 2 ^ s := fun u _ => by
        simpa [rowPat] using bitsToNat_lt ((List.range s).map (fun j => f u (s * i + j)))
      rw [sum_filter_lengths (List.range rowMinterms.length) rowPat (2 ^ s) hpat_lt, List.length_range]
    have hbd1 := bounded_append hbP hbLib
    have hbd2 : ∀ p ∈ rPrev.1 ++ rLib.1 ++ rComb.1,
        p.1 < ws.length + (rPrev.1 ++ rLib.1 ++ rComb.1).length ∧
        p.2 < ws.length + (rPrev.1 ++ rLib.1 ++ rComb.1).length := by
      refine bounded_append hbd1 ?_; simpa [List.length_append, Nat.add_assoc] using hbComb
    refine ⟨?_, ?_, hbd2, ?_⟩
    · change (rPrev.1 ++ rLib.1 ++ rComb.1).length ≤ (is.length + 1) * (3 * rowMinterms.length + 8 * 2 ^ s)
      rw [List.length_append, List.length_append, hsum_comb]
      rw [hcs_len] at hlLib
      have : (is.length + 1) * (3 * rowMinterms.length + 8 * 2 ^ s) =
          is.length * (3 * rowMinterms.length + 8 * 2 ^ s) + (3 * rowMinterms.length + 8 * 2 ^ s) := by ring
      omega
    · change rComb.2 < ws.length + (rPrev.1 ++ rLib.1 ++ rComb.1).length
      rw [List.length_append, List.length_append]; omega
    · change ((evalGates ws (rPrev.1 ++ rLib.1 ++ rComb.1))[rComb.2]?).getD false = _
      rw [evalGates_append, evalGates_append, List.any_cons]
      change ((evalGates ws2 rComb.1)[rComb.2]?).getD false = _
      rw [hvComb, evalGates_getD_lt ws1 rLib.1 (by omega), hvP]
      have hbucket_val : ∀ S : ℕ,
          (((List.range rowMinterms.length).filter (fun u => rowPat u == S)).any
            (fun u => (ws2[rowMinterms.getD u 0]?).getD false)) = decide (rowPat u0 = S) := by
        intro S
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filter, List.mem_range, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨u, ⟨hu, hpu⟩, hwu⟩
          have hlt_u : rowMinterms.getD u 0 < ws.length := by
            rw [List.getD_eq_getElem _ _ hu]; exact hrow_lt _ (List.getElem_mem hu)
          rw [evalGates_getD_lt ws1 rLib.1 (by omega), evalGates_getD_lt ws rPrev.1 hlt_u, hrow_val u hu] at hwu
          have hu_eq : u = u0 := of_decide_eq_true hwu
          exact hu_eq ▸ hpu
        · intro hpu0
          refine ⟨u0, ⟨hu0, hpu0⟩, ?_⟩
          have hlt_u0 : rowMinterms.getD u0 0 < ws.length := by
            rw [List.getD_eq_getElem _ _ hu0]; exact hrow_lt _ (List.getElem_mem hu0)
          rw [evalGates_getD_lt ws1 rLib.1 (by omega), evalGates_getD_lt ws rPrev.1 hlt_u0, hrow_val u0 hu0]
          simp
      have hany_S :
          ((List.range (2 ^ s)).any (fun S =>
            (((List.range rowMinterms.length).filter (fun u => rowPat u == S)).any
              (fun u => (ws2[rowMinterms.getD u 0]?).getD false)) &&
            ((ws2[rLib.2.getD S 0]?).getD false))) =
          (ws2[rLib.2.getD (rowPat u0) 0]?).getD false := by
        have hpat_u0_lt : rowPat u0 < 2 ^ s := by
          simpa [rowPat] using bitsToNat_lt ((List.range s).map (fun j => f u0 (s * i + j)))
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨S, _, hpair⟩
          rw [Bool.and_eq_true] at hpair
          obtain ⟨hb, hl⟩ := hpair
          rw [hbucket_val S, decide_eq_true_eq] at hb
          rwa [← hb] at hl
        · intro hl
          refine ⟨rowPat u0, List.mem_range.mpr hpat_u0_lt, ?_⟩
          rw [Bool.and_eq_true, hbucket_val (rowPat u0)]
          exact ⟨by simp, hl⟩
      rw [hany_S]
      set mask := (List.range s).map (fun j => f u0 (s * i + j))
      have hmask_len : mask.length = colSlice.length := by simp [mask, hcs_len]
      have hlib_eval : (ws2[rLib.2.getD (rowPat u0) 0]?).getD false =
          (List.zipWith (fun b c => b && (ws1[c]?).getD false) mask colSlice).any id :=
        hvLib mask hmask_len
      rw [hlib_eval]
      have hzip_eq : (List.zipWith (fun b c => b && (ws1[c]?).getD false) mask colSlice).any id =
          (List.range s).any (fun j => f u0 (s * i + j) && decide (s * i + j = v0)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, id_eq, List.mem_range, Bool.and_eq_true]
        constructor
        · rintro ⟨bval, hx_mem, rfl⟩
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx_mem
          simp only [List.length_zipWith, hmask_len, min_self, hcs_len] at hk
          simp only [List.getElem_zipWith, Bool.and_eq_true] at hget
          refine ⟨k, hk, ?_, ?_⟩
          · simpa [mask] using hget.1
          · have hcm_lt : s * i + k < colMinterms.length := by
              have : s * (i + 1) = s * i + s := by ring
              omega
            have hcol_k : colSlice[k]'(by omega) = colMinterms[s * i + k]'hcm_lt := by
              simp [colSlice]
            have hlt_k : colSlice[k]'(by omega) < ws.length := hcs_lt0 _ (List.getElem_mem (l := colSlice) (by omega))
            have hv_eq := hget.2
            rw [evalGates_getD_lt ws rPrev.1 hlt_k, hcol_k] at hv_eq
            have hv2 := hcol_val (s * i + k) hcm_lt
            rw [List.getD_eq_getElem _ _ hcm_lt] at hv2
            rwa [hv2] at hv_eq
        · rintro ⟨j, hj, hfj, hjv⟩
          have hcm_lt : s * i + j < colMinterms.length := by
            have : s * (i + 1) = s * i + s := by ring
            omega
          have hlt_j : colSlice[j]'(by omega) < ws.length := hcs_lt0 _ (List.getElem_mem (l := colSlice) (by omega))
          have hcol_j : colSlice[j]'(by omega) = colMinterms[s * i + j]'hcm_lt := by
            simp [colSlice]
          refine ⟨true, List.mem_iff_getElem.mpr ⟨j, by simp [List.length_zipWith, hmask_len, hcs_len, hj], ?_⟩, rfl⟩
          simp only [List.getElem_zipWith, Bool.and_eq_true]
          refine ⟨by simpa [mask] using hfj, ?_⟩
          rw [evalGates_getD_lt ws rPrev.1 hlt_j, hcol_j]
          have hv2 := hcol_val (s * i + j) hcm_lt
          rw [List.getD_eq_getElem _ _ hcm_lt] at hv2
          rw [hv2]; exact hjv
      rw [hzip_eq]
      cases ((ws[acc0]?).getD false) <;> cases (is.any _) <;>
        cases ((List.range s).any _) <;> rfl

private def mkZeroCheck (cur acc : ℕ) : List ℕ → List (ℕ × ℕ) × ℕ
  | [] => ([], acc)
  | v :: vs =>
    let rNot := mkNot cur v
    let rAnd := mkAnd (cur + rNot.1.length) acc rNot.2
    let rRest := mkZeroCheck (cur + rNot.1.length + rAnd.1.length) rAnd.2 vs
    (rNot.1 ++ rAnd.1 ++ rRest.1, rRest.2)

private lemma mkZeroCheck_spec (ws : List Bool) (acc : ℕ) (hacc : acc < ws.length) :
    ∀ vars : List ℕ, (∀ v ∈ vars, v < ws.length) →
      let res := mkZeroCheck ws.length acc vars
      res.1.length = 3 * vars.length ∧
      res.2 < ws.length + res.1.length ∧
      (∀ p ∈ res.1, p.1 < ws.length + res.1.length ∧ p.2 < ws.length + res.1.length) ∧
      ((evalGates ws res.1)[res.2]?).getD false =
        (((ws[acc]?).getD false) && vars.all (fun v => !((ws[v]?).getD false)))
  | [], _ => ⟨rfl, by simp [mkZeroCheck]; omega, by simp [mkZeroCheck], by simp [mkZeroCheck, evalGates]⟩
  | v :: vs, hvars => by
    have hv : v < ws.length := hvars v (by simp)
    have hvs : ∀ x ∈ vs, x < ws.length := fun x hx => hvars x (by simp [hx])
    obtain ⟨hlN, hwN, hbN, hvalN⟩ := mkNot_spec ws v hv
    set rNot := mkNot ws.length v
    set ws1 := evalGates ws rNot.1
    have hws1_len : ws1.length = ws.length + rNot.1.length := evalGates_length ws rNot.1
    have hAnd := mkAnd_spec ws1 acc rNot.2 (by omega) (by omega)
    rw [hws1_len] at hAnd
    obtain ⟨hlA, hwA, hbA, hvalA⟩ := hAnd
    set rAnd := mkAnd (ws.length + rNot.1.length) acc rNot.2
    set ws2 := evalGates ws1 rAnd.1
    have hws2_len : ws2.length = ws.length + rNot.1.length + rAnd.1.length := by
      rw [evalGates_length, hws1_len]
    have hRest := mkZeroCheck_spec ws2 rAnd.2 (by omega) vs (fun x hx => by have := hvs x hx; omega)
    rw [hws2_len] at hRest
    obtain ⟨hlR, hwR, hbR, hvalR⟩ := hRest
    set rRest := mkZeroCheck (ws.length + rNot.1.length + rAnd.1.length) rAnd.2 vs
    have hbd1 := bounded_append hbN hbA
    have hbd2 : ∀ p ∈ rNot.1 ++ rAnd.1 ++ rRest.1,
        p.1 < ws.length + (rNot.1 ++ rAnd.1 ++ rRest.1).length ∧
        p.2 < ws.length + (rNot.1 ++ rAnd.1 ++ rRest.1).length := by
      refine bounded_append hbd1 ?_; simpa [List.length_append, Nat.add_assoc] using hbR
    refine ⟨?_, ?_, hbd2, ?_⟩
    · change (rNot.1 ++ rAnd.1 ++ rRest.1).length = 3 * (vs.length + 1)
      rw [List.length_append, List.length_append, hlN, hlA, hlR]; omega
    · change rRest.2 < ws.length + (rNot.1 ++ rAnd.1 ++ rRest.1).length
      rw [List.length_append, List.length_append]; omega
    · change ((evalGates ws (rNot.1 ++ rAnd.1 ++ rRest.1))[rRest.2]?).getD false = _
      rw [evalGates_append, evalGates_append, List.all_cons]
      change ((evalGates ws2 rRest.1)[rRest.2]?).getD false = _
      rw [hvalR, hvalA, evalGates_getD_lt ws rNot.1 hacc, hvalN]
      have hall_eq : vs.all (fun x => !((ws2[x]?).getD false)) = vs.all (fun x => !((ws[x]?).getD false)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor <;> intro h x hx
        · have hxlt := hvs x hx
          have := h x hx
          rwa [evalGates_getD_lt ws1 rAnd.1 (by omega), evalGates_getD_lt ws rNot.1 hxlt] at this
        · have hxlt := hvs x hx
          rw [evalGates_getD_lt ws1 rAnd.1 (by omega), evalGates_getD_lt ws rNot.1 hxlt]
          exact h x hx
      rw [hall_eq, Bool.and_assoc]

/-! ## Section 4: Arithmetic bounds & parameterized synthesis (abstract `b, s, p` avoids whnf blowup!) -/

private lemma poly_lt_pow2 : ∀ x : ℕ, 20 ≤ x → 24 * (x + 1) ^ 3 < 2 ^ x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk2 : 400 ≤ k * k := by nlinarith
    have hstep : 24 * (k + 1 + 1) ^ 3 ≤ 2 * (24 * (k + 1) ^ 3) := by nlinarith
    calc 24 * (k + 1 + 1) ^ 3 ≤ 2 * (24 * (k + 1) ^ 3) := hstep
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

private lemma synthesize_table_param (n r d b s p : ℕ)
    (hr_ge20 : 20 ≤ r) (hr : r = n / 2)
    (hd_lo : (n + 1) ^ 3 + 4 < 2 ^ d) (hd_hi : 2 ^ d ≤ 3 * n ^ 3)
    (hb_lt_d : b < d) (hs_pos : 0 < s) (hb_eq : 2 ^ b = p * s)
    (hgate_bd : (5 * 2 ^ (d - b) + 5 * 2 ^ b + p * (3 * 2 ^ (d - b) + 8 * 2 ^ s) + 3 * (r - d) + 2) * 8 ≤ n ^ 3)
    (t : Fin ((n + 1) ^ 3 + 4) → Bool) :
    ∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ addr : List Bool, addr.length = r →
      (let w := 4 * (addr.length + 1)
       let read := fun start : ℕ =>
         ((c.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
       let wires := (List.range (c.length / (2 * w))).foldl (fun (wires : List Bool) g =>
         let a := (wires[read (2 * w * g)]?).getD false
         let b := (wires[read (2 * w * g + w)]?).getD false
         wires ++ [!(a && b)]) (false :: true :: addr)
       if c.length % (2 * w) = 0 then wires.getLastD false else false) =
      ((List.ofFn (fun i : Fin (2 ^ r) =>
          if h : i.val < (n + 1) ^ 3 + 4 then t ⟨i.val, h⟩ else false))[bitsToNat addr]?).getD false := by
  have hn3_lt_2r : 3 * n ^ 3 < 2 ^ r := by
    have hn_le : n ≤ 2 * (r + 1) := by omega
    have h3 : n ^ 3 ≤ (2 * (r + 1)) ^ 3 := Nat.pow_le_pow_left hn_le 3
    have h1 : 3 * n ^ 3 ≤ 24 * (r + 1) ^ 3 := by nlinarith
    have h2 := poly_lt_pow2 r hr_ge20
    omega
  have hd_lt_r : d < r := by
    by_contra hge
    have : 2 ^ r ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set a := d - b
  have ha_add : a + b = d := by omega
  have h2a_mul : 2 ^ a * 2 ^ b = 2 ^ d := by rw [← pow_add, ha_add]
  let f : ℕ → ℕ → Bool := fun u v =>
    if h : u * 2 ^ b + v < (n + 1) ^ 3 + 4 then t ⟨u * 2 ^ b + v, h⟩ else false
  set base := 2 + r
  let rowVars : List ℕ := (List.range a).map (fun j => 2 + (r - d) + j)
  let colVars : List ℕ := (List.range b).map (fun j => 2 + (r - b) + j)
  let topVars : List ℕ := (List.range (r - d)).map (fun j => 2 + j)
  -- Abstract each stage as an opaque tuple `(gs_k, out_k)` via `obtain` to prevent `isDefEq` term blowup!
  obtain ⟨gsRow, wRow, hgsRow_eq⟩ : ∃ gsRow wRow, (gsRow, wRow) = mkDecoder base rowVars := ⟨_, _, rfl⟩
  set cur1 := base + gsRow.length
  obtain ⟨gsCol, wCol, hgsCol_eq⟩ : ∃ gsCol wCol, (gsCol, wCol) = mkDecoder cur1 colVars := ⟨_, _, rfl⟩
  set cur2 := cur1 + gsCol.length
  obtain ⟨gsStr, wStr, hgsStr_eq⟩ : ∃ gsStr wStr, (gsStr, wStr) = mkAllStrips cur2 0 s wRow wCol f (List.range p) := ⟨_, _, rfl⟩
  set cur3 := cur2 + gsStr.length
  obtain ⟨gsZero, wZero, hgsZero_eq⟩ : ∃ gsZero wZero, (gsZero, wZero) = mkZeroCheck cur3 wStr topVars := ⟨_, _, rfl⟩
  set cur4 := cur3 + gsZero.length
  obtain ⟨gsFin1, wFin1, hgsFin1_eq⟩ : ∃ gsFin1 wFin1, (gsFin1, wFin1) = mkNot cur4 wZero := ⟨_, _, rfl⟩
  set cur5 := cur4 + gsFin1.length
  obtain ⟨gsFin2, wFin2, hgsFin2_eq⟩ : ∃ gsFin2 wFin2, (gsFin2, wFin2) = mkNot cur5 wFin1 := ⟨_, _, rfl⟩
  let gs : List (ℕ × ℕ) := gsRow ++ gsCol ++ gsStr ++ gsZero ++ gsFin1 ++ gsFin2
  have h_all : ∀ addr : List Bool, addr.length = r →
      gs.length * 8 ≤ n ^ 3 ∧
      (∀ g ∈ gs, g.1 < 2 ^ (4 * (addr.length + 1)) ∧ g.2 < 2 ^ (4 * (addr.length + 1))) ∧
      (evalGates (false :: true :: addr) gs).getLastD false =
        ((List.ofFn (fun i : Fin (2 ^ r) =>
          if h : i.val < (n + 1) ^ 3 + 4 then t ⟨i.val, h⟩ else false))[bitsToNat addr]?).getD false := by
    intro addr haddr
    set ws0 : List Bool := false :: true :: addr
    have hws0_len : ws0.length = base := by simp [ws0, base, haddr]; omega
    have hws0_0 : (ws0[0]?).getD false = false := rfl
    have hws0_1 : (ws0[1]?).getD false = true := rfl
    have hrowVars_lt : ∀ v ∈ rowVars, v < ws0.length := by
      intro v hv; simp only [rowVars, List.mem_map, List.mem_range] at hv
      obtain ⟨j, hj, rfl⟩ := hv; omega
    have hcolVars_lt : ∀ v ∈ colVars, v < ws0.length := by
      intro v hv; simp only [colVars, List.mem_map, List.mem_range] at hv
      obtain ⟨j, hj, rfl⟩ := hv; omega
    have htopVars_lt : ∀ v ∈ topVars, v < ws0.length := by
      intro v hv; simp only [topVars, List.mem_map, List.mem_range] at hv
      obtain ⟨j, hj, rfl⟩ := hv; omega
    have hRow := mkDecoder_spec ws0 (by omega) hws0_1 rowVars hrowVars_lt
    rw [hws0_len, ← hgsRow_eq] at hRow
    dsimp only at hRow
    obtain ⟨hlRow, hmlRow, hwRow, hbRow, hvRow⟩ := hRow
    set ws1 := evalGates ws0 gsRow
    have hws1_len : ws1.length = cur1 := by rw [evalGates_length, hws0_len]
    have hws1_0 : (ws1[0]?).getD false = false := by rw [evalGates_getD_lt ws0 gsRow (by omega), hws0_0]
    have hws1_1 : (ws1[1]?).getD false = true := by rw [evalGates_getD_lt ws0 gsRow (by omega), hws0_1]
    have hCol := mkDecoder_spec ws1 (by omega) hws1_1 colVars (fun v hv => by have := hcolVars_lt v hv; omega)
    rw [hws1_len, ← hgsCol_eq] at hCol
    dsimp only at hCol
    obtain ⟨hlCol, hmlCol, hwCol, hbCol, hvCol⟩ := hCol
    set ws2 := evalGates ws1 gsCol
    have hws2_len : ws2.length = cur2 := by rw [evalGates_length, hws1_len]
    have hws2_0 : (ws2[0]?).getD false = false := by rw [evalGates_getD_lt ws1 gsCol (by omega), hws1_0]
    let topBits := addr.take (r - d)
    let rowBits := (addr.drop (r - d)).take a
    let colBits := addr.drop (r - b)
    have htopBits_len : topBits.length = r - d := by simp [topBits, haddr]
    have hrowBits_len : rowBits.length = a := by simp [rowBits, haddr]; omega
    have hcolBits_len : colBits.length = b := by simp [colBits, haddr]; omega
    have haddr_split : addr = topBits ++ rowBits ++ colBits := by
      have h1 : addr = addr.take (r - d) ++ addr.drop (r - d) := (List.take_append_drop _ _).symm
      have h2 : addr.drop (r - d) = (addr.drop (r - d)).take a ++ (addr.drop (r - d)).drop a :=
        (List.take_append_drop _ _).symm
      have h3 : (addr.drop (r - d)).drop a = addr.drop (r - b) := by
        rw [List.drop_drop]; congr 1; omega
      rw [h1, h2, h3, List.append_assoc]
    have hws0_addr : ∀ (k : ℕ) (hk : k < addr.length), (ws0[2 + k]?).getD false = addr[k]'hk := by
      intro k hk
      have h2 : 2 + k = k + 2 := by omega
      rw [h2]
      simp only [ws0, List.getElem?_cons_succ]
      rw [List.getElem?_eq_getElem hk]
      rfl
    have hrowVars_map : rowVars.map (fun v => (ws0[v]?).getD false) = rowBits := by
      apply List.ext_getElem
      · simp [rowVars, hrowBits_len]
      · intro j h1 h2
        simp only [rowVars, rowBits, List.getElem_map, List.getElem_range, List.getElem_take,
          List.getElem_drop]
        have hj : r - d + j < addr.length := by omega
        have heq : 2 + (r - d) + j = 2 + (r - d + j) := by omega
        rw [heq]; exact hws0_addr (r - d + j) hj
    have hcolVars_map : colVars.map (fun v => (ws1[v]?).getD false) = colBits := by
      apply List.ext_getElem
      · simp [colVars, hcolBits_len]
      · intro j h1 h2
        simp only [colVars, colBits, List.getElem_map, List.getElem_range, List.getElem_drop]
        have hlt_v : 2 + (r - b) + j < ws0.length := by omega
        rw [evalGates_getD_lt ws0 gsRow hlt_v]
        have hj : r - b + j < addr.length := by omega
        have heq : 2 + (r - b) + j = 2 + (r - b + j) := by omega
        rw [heq]; exact hws0_addr (r - b + j) hj
    have htopVars_map : topVars.map (fun v => (ws0[v]?).getD false) = topBits := by
      apply List.ext_getElem
      · simp [topVars, htopBits_len]
      · intro j h1 h2
        simp only [topVars, topBits, List.getElem_map, List.getElem_range, List.getElem_take]
        have hj : j < addr.length := by omega
        exact hws0_addr j hj
    set u0 := bitsToNat rowBits
    set v0 := bitsToNat colBits
    have hu0_lt : u0 < wRow.length := by
      rw [hmlRow]; simp only [rowVars, List.length_map, List.length_range]
      simpa [hrowBits_len] using bitsToNat_lt rowBits
    have hv0_lt : v0 < 2 ^ b := by simpa [hcolBits_len] using bitsToNat_lt colBits
    have hrow_val_ws2 : ∀ u < wRow.length, (ws2[wRow.getD u 0]?).getD false = decide (u = u0) := by
      intro u hu
      have hlt_u : wRow.getD u 0 < ws1.length := by
        rw [List.getD_eq_getElem _ _ hu]
        have := hwRow _ (List.getElem_mem (l := wRow) hu); omega
      rw [evalGates_getD_lt ws1 gsCol hlt_u]
      have hu' : u < 2 ^ rowVars.length := by rw [← hmlRow]; exact hu
      have h := hvRow u hu'
      rw [hrowVars_map] at h
      rw [h]
      by_cases heq : u0 = u
      · rw [decide_eq_true heq, decide_eq_true heq.symm]
      · rw [decide_eq_false heq, decide_eq_false (Ne.symm heq)]
    have hcol_val_ws2 : ∀ v < wCol.length, (ws2[wCol.getD v 0]?).getD false = decide (v = v0) := by
      intro v hv
      have hv' : v < 2 ^ colVars.length := by rw [← hmlCol]; exact hv
      have h := hvCol v hv'
      rw [hcolVars_map] at h
      rw [h]
      by_cases heq : v0 = v
      · rw [decide_eq_true heq, decide_eq_true heq.symm]
      · rw [decide_eq_false heq, decide_eq_false (Ne.symm heq)]
    have hStrips := mkAllStrips_spec ws2 (by omega) hws2_0 0 (by omega) s wRow wCol
      (fun w hw => by have := hwRow w hw; omega)
      (fun w hw => by have := hwCol w hw; omega)
      f u0 v0 hu0_lt hrow_val_ws2 hcol_val_ws2 (List.range p)
      (fun i hi => by
        rw [List.mem_range] at hi
        rw [hmlCol]; simp only [colVars, List.length_map, List.length_range, hb_eq]
        calc s * (i + 1) ≤ s * p := Nat.mul_le_mul_left s hi
          _ = p * s := Nat.mul_comm s p)
    rw [hws2_len, ← hgsStr_eq] at hStrips
    dsimp only at hStrips
    obtain ⟨hlStr, hwStr, hbStr, hvStr⟩ := hStrips
    set ws3 := evalGates ws2 gsStr
    have hws3_len : ws3.length = cur3 := by rw [evalGates_length, hws2_len]
    have hZero := mkZeroCheck_spec ws3 wStr (by omega) topVars (fun v hv => by have := htopVars_lt v hv; omega)
    rw [hws3_len, ← hgsZero_eq] at hZero
    dsimp only at hZero
    obtain ⟨hlZero, hwZero, hbZero, hvZero⟩ := hZero
    set ws4 := evalGates ws3 gsZero
    have hws4_len : ws4.length = cur4 := by rw [evalGates_length, hws3_len]
    have hFin1 := mkNot_spec ws4 wZero (by omega)
    rw [hws4_len, ← hgsFin1_eq] at hFin1
    dsimp only at hFin1
    obtain ⟨hlF1, hwF1, hbF1, hvF1⟩ := hFin1
    set ws5 := evalGates ws4 gsFin1
    have hws5_len : ws5.length = cur5 := by rw [evalGates_length, hws4_len]
    have hFin2 := mkNot_spec ws5 wFin1 (by omega)
    rw [hws5_len, ← hgsFin2_eq] at hFin2
    dsimp only at hFin2
    obtain ⟨hlF2, hwF2, hbF2, hvF2⟩ := hFin2
    have hgs_len : gs.length = gsRow.length + gsCol.length + gsStr.length +
        gsZero.length + gsFin1.length + gsFin2.length := by
      simp only [gs, List.length_append, Nat.add_assoc]
    have hlen_row : gsRow.length ≤ 5 * 2 ^ a := by simpa [rowVars] using hlRow
    have hlen_col : gsCol.length ≤ 5 * 2 ^ b := by simpa [colVars] using hlCol
    have hlen_str : gsStr.length ≤ p * (3 * 2 ^ a + 8 * 2 ^ s) := by
      simpa [hmlRow, rowVars] using hlStr
    have hlen_zero : gsZero.length = 3 * (r - d) := by simpa [topVars] using hlZero
    have hgs_8 : gs.length * 8 ≤ n ^ 3 := by
      have hG_le : gs.length ≤ 5 * 2 ^ a + 5 * 2 ^ b + p * (3 * 2 ^ a + 8 * 2 ^ s) + 3 * (r - d) + 2 := by
        rw [hgs_len, hlF1, hlF2, hlen_zero]; omega
      exact le_trans (Nat.mul_le_mul_right 8 hG_le) hgate_bd
    have hbd_all : ∀ g ∈ gs, g.1 < base + gs.length ∧ g.2 < base + gs.length := by
      intro g hg
      rw [hgs_len]
      simp only [gs, List.mem_append] at hg
      rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
      · obtain ⟨h1, h2⟩ := hbRow g hg; exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hbCol g hg; exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hbStr g hg; exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hbZero g hg; exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hbF1 g hg; exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hbF2 g hg; exact ⟨by omega, by omega⟩
    have hwire_lt_pow : base + gs.length < 2 ^ (4 * (addr.length + 1)) := by
      have hr_lt : base < 2 ^ r := by
        have h1 : 2 + r < 24 * (r + 1) ^ 3 := by
          have hsq : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow 2 (r + 1) (Nat.succ_pos r)
          calc 2 + r < 24 * (r + 1) := by omega
            _ = 24 * (r + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ 24 * (r + 1) * (r + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
            _ = 24 * (r + 1) ^ 3 := by ring
        have h2 := poly_lt_pow2 r hr_ge20
        dsimp only [base]
        omega
      have h3 : 2 * 2 ^ r ≤ 2 ^ (4 * (addr.length + 1)) := by
        rw [← pow_succ', haddr]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hgs_bound : ∀ g ∈ gs, g.1 < 2 ^ (4 * (addr.length + 1)) ∧ g.2 < 2 ^ (4 * (addr.length + 1)) := fun g hg => by
      obtain ⟨h1, h2⟩ := hbd_all g hg; exact ⟨by omega, by omega⟩
    refine ⟨hgs_8, hgs_bound, ?_⟩
    have hlast_eq : (evalGates ws0 gs).getLastD false =
        ((evalGates ws5 gsFin2)[wFin2]?).getD false := by
      have hgs_eval : evalGates ws0 gs = evalGates ws5 gsFin2 := by
        simp only [gs, evalGates_append, ws5, ws4, ws3, ws2, ws1]
      have hgsF2 : gsFin2 = [(wFin1, wFin1)] := by
        have := congrArg Prod.fst hgsFin2_eq
        simpa [mkNot] using this
      have hwF2_eq : wFin2 = ws5.length := by
        have := congrArg Prod.snd hgsFin2_eq
        simpa [mkNot, hws5_len] using this
      have hlast_concat : ∀ (l : List Bool) (x : Bool), (l ++ [x]).getLastD false = x := by
        intro l x
        induction l with
        | nil => rfl
        | cons a t ih =>
          cases t with
          | nil => rfl
          | cons b u => exact ih
      rw [hgs_eval, hgsF2, hwF2_eq]
      simp only [evalGates, List.foldl_cons, List.foldl_nil]
      rw [hlast_concat]
      simp
    rw [hlast_eq, hvF2, hvF1, Bool.not_not, hvZero]
    have hstr_ws3 : (ws3[wStr]?).getD false = f u0 v0 := by
      rw [hvStr, hws2_0, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, _, j, _, hfj, hjv⟩
        rwa [← hjv]
      · intro hfuv
        have hv_div : v0 / s < p := by
          have : v0 < p * s := hb_eq ▸ hv0_lt
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hv_mod : v0 % s < s := Nat.mod_lt v0 hs_pos
        have hdm : s * (v0 / s) + v0 % s = v0 := Nat.div_add_mod v0 s
        refine ⟨v0 / s, hv_div, v0 % s, hv_mod, ?_, hdm⟩
        rwa [hdm]
    have htop_ws3 : topVars.all (fun v => !((ws3[v]?).getD false)) = decide (bitsToNat topBits = 0) := by
      have heq0 : topVars.all (fun v => !((ws3[v]?).getD false)) =
          topVars.all (fun v => !((ws0[v]?).getD false)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor <;> intro h v hv
        · have hlt_v := htopVars_lt v hv
          have := h v hv
          rwa [evalGates_getD_lt ws2 gsStr (by omega),
               evalGates_getD_lt ws1 gsCol (by omega),
               evalGates_getD_lt ws0 gsRow hlt_v] at this
        · have hlt_v := htopVars_lt v hv
          rw [evalGates_getD_lt ws2 gsStr (by omega),
              evalGates_getD_lt ws1 gsCol (by omega),
              evalGates_getD_lt ws0 gsRow hlt_v]
          exact h v hv
      have heq1 : topVars.all (fun v => !((ws3[v]?).getD false)) = topBits.all (fun b => !b) := by
        rw [heq0, ← htopVars_map]
        exact (List.all_map (f := fun v => (ws0[v]?).getD false) (p := fun b => !b) (l := topVars)).symm
      rw [heq1]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, decide_eq_true_eq, bitsToNat_eq_zero_iff]
      simp
    rw [hstr_ws3, htop_ws3]
    have hidx_lt : bitsToNat addr < 2 ^ r := by simpa [haddr] using bitsToNat_lt addr
    have hget_ofFn :
        ((List.ofFn (fun i : Fin (2 ^ r) =>
          if h : i.val < (n + 1) ^ 3 + 4 then t ⟨i.val, h⟩ else false))[bitsToNat addr]?).getD false =
        (if h : bitsToNat addr < (n + 1) ^ 3 + 4 then t ⟨bitsToNat addr, h⟩ else false) := by
      rw [List.getElem?_eq_getElem (by simp [hidx_lt]), List.getElem_ofFn]
      rfl
    rw [hget_ofFn]
    have hidx_split : bitsToNat addr = bitsToNat topBits * 2 ^ d + (u0 * 2 ^ b + v0) := by
      conv_lhs => rw [haddr_split]
      rw [bitsToNat_append, bitsToNat_append, hcolBits_len, hrowBits_len, Nat.add_mul,
        mul_assoc, h2a_mul, Nat.add_assoc]
    by_cases htop0 : bitsToNat topBits = 0
    · rw [decide_eq_true htop0, Bool.and_true]
      rw [htop0, Nat.zero_mul, Nat.zero_add] at hidx_split
      rw [hidx_split]
    · rw [decide_eq_false htop0, Bool.and_false]
      have hge : (n + 1) ^ 3 + 4 ≤ bitsToNat addr := by
        have hpos : 0 < bitsToNat topBits := Nat.pos_of_ne_zero htop0
        have h1 : 2 ^ d ≤ bitsToNat topBits * 2 ^ d := Nat.le_mul_of_pos_left (2 ^ d) hpos
        omega
      rw [dif_neg (by omega)]
  let c := encodeGates (4 * (r + 1)) gs
  have hdummy := h_all (List.replicate r false) (List.length_replicate)
  refine ⟨c, ?_, ?_⟩
  · have hlen_c : c.length = 2 * (4 * (r + 1)) * gs.length := encodeGates_length (4 * (r + 1)) gs
    have h8 := hdummy.1
    calc c.length = (r + 1) * (gs.length * 8) := by rw [hlen_c]; ring
      _ ≤ (r + 1) * n ^ 3 := Nat.mul_le_mul_left (r + 1) h8
  · intro addr haddr
    obtain ⟨_, hbd, hsem⟩ := h_all addr haddr
    have hc_eq : c = encodeGates (4 * (addr.length + 1)) gs := by rw [haddr]
    rw [hc_eq]
    exact (eval_encodeGates addr gs hbd).trans hsem

end LupanovH1Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro N
  let n : ℕ := max N (2 ^ 50)
  let r : ℕ := n / 2
  have hnN : N ≤ n := le_max_left N (2 ^ 50)
  have hn50 : 2 ^ 50 ≤ n := le_max_right N (2 ^ 50)
  have hrr : r + r ≤ n := by omega
  have h32 : 32 * 2 ^ r ≤ 2 ^ n := by
    have h1 : 32 * 2 ^ r = 2 ^ (r + 5) := by rw [pow_add]; ring
    rw [h1]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let M : ℕ := (n + 1) ^ 3 + 4
  let d : ℕ := Nat.log 2 M + 1
  have hd_lo : M < 2 ^ d := Nat.lt_pow_succ_log_self (by decide) M
  have hn10 : 10 ≤ n := le_trans (by decide) hn50
  have hd_hi : 2 ^ d ≤ 3 * n ^ 3 := by
    have h1 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ d = 2 * 2 ^ Nat.log 2 M := by rw [pow_succ']
    have hn2 : 100 ≤ n * n := by nlinarith
    have h3 : 2 * M ≤ 3 * n ^ 3 := by dsimp [M]; nlinarith
    omega
  have hn3_lo : 2 ^ 150 ≤ n ^ 3 := by
    have h := Nat.pow_le_pow_left hn50 3
    simpa [← pow_mul] using h
  have hd_gt17 : 17 < d := by
    by_contra hle
    have h1 : 2 ^ d ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ 17 < 2 ^ 150 := Nat.pow_lt_pow_right (by decide) (by decide)
    have h3 : n ^ 3 < M := by dsimp [M]; nlinarith
    omega
  have h2a_mul : 2 ^ (d - 17) * 2 ^ 17 = 2 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hgate_bd :
      (5 * 2 ^ (d - 17) + 5 * 2 ^ 17 + 1024 * (3 * 2 ^ (d - 17) + 8 * 2 ^ 128) + 3 * (r - d) + 2) * 8 ≤ n ^ 3 := by
    set G := 5 * 2 ^ (d - 17) + 5 * 2 ^ 17 + 1024 * (3 * 2 ^ (d - 17) + 8 * 2 ^ 128) + 3 * (r - d) + 2
    have hG_le : G ≤ 3077 * 2 ^ (d - 17) + 8192 * 2 ^ 128 + 5 * 2 ^ 17 + 3 * r + 2 := by
      have hsub : r - d ≤ r := Nat.sub_le r d
      dsimp only [G]
      linarith only [hsub]
    have hterm1 : 3077 * 2 ^ (d - 17) * 2 ^ 17 ≤ 9231 * n ^ 3 := by
      calc 3077 * 2 ^ (d - 17) * 2 ^ 17 = 3077 * (2 ^ (d - 17) * 2 ^ 17) := by ring
        _ = 3077 * 2 ^ d := by rw [h2a_mul]
        _ ≤ 3077 * (3 * n ^ 3) := Nat.mul_le_mul_left 3077 hd_hi
        _ = 9231 * n ^ 3 := by ring
    have hterm2 : (8192 * 2 ^ 128 + 5 * 2 ^ 17 + 2) * 2 ^ 17 ≤ 1000 * n ^ 3 := by
      have h1 : 8192 * 2 ^ 128 = 2 ^ 141 := by rw [show (8192 : ℕ) = 2 ^ 13 by norm_num, ← pow_add]
      have h2 : 5 * 2 ^ 17 + 2 ≤ 2 ^ 141 := le_trans (by norm_num : 5 * 2 ^ 17 + 2 ≤ 2 ^ 20)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      have h3 : (8192 * 2 ^ 128 + 5 * 2 ^ 17 + 2) * 2 ^ 17 ≤ 2 ^ 159 := by
        have hsum : 8192 * 2 ^ 128 + 5 * 2 ^ 17 + 2 ≤ 2 ^ 142 := by
          calc 8192 * 2 ^ 128 + 5 * 2 ^ 17 + 2
              = 2 ^ 141 + (5 * 2 ^ 17 + 2) := by rw [h1, Nat.add_assoc]
            _ ≤ 2 ^ 141 + 2 ^ 141 := Nat.add_le_add_left h2 _
            _ = 2 ^ 142 := by rw [show (142 : ℕ) = 1 + 141 by norm_num, pow_add]; ring
        calc (8192 * 2 ^ 128 + 5 * 2 ^ 17 + 2) * 2 ^ 17 ≤ 2 ^ 142 * 2 ^ 17 := Nat.mul_le_mul_right _ hsum
          _ = 2 ^ 159 := by rw [← pow_add]
      have h4 : 2 ^ 159 ≤ 1000 * 2 ^ 150 := by
        rw [show (159 : ℕ) = 9 + 150 by norm_num, pow_add]
        exact Nat.mul_le_mul_right _ (by norm_num)
      calc (8192 * 2 ^ 128 + 5 * 2 ^ 17 + 2) * 2 ^ 17 ≤ 1000 * 2 ^ 150 := le_trans h3 h4
        _ ≤ 1000 * n ^ 3 := Nat.mul_le_mul_left 1000 hn3_lo
    have hterm3 : 3 * r * 2 ^ 17 ≤ 1000 * n ^ 3 := by
      have hn2 : 2 ^ 100 ≤ n ^ 2 := by
        have := Nat.pow_le_pow_left hn50 2; simpa [← pow_mul] using this
      have h1 : 3 * r * 2 ^ 17 ≤ 2 ^ 19 * n := by
        have h3r : 3 * r ≤ 2 * n := by dsimp only [r]; omega
        calc 3 * r * 2 ^ 17 ≤ (2 * n) * 2 ^ 17 := Nat.mul_le_mul_right _ h3r
          _ = 2 ^ 18 * n := by ring
          _ ≤ 2 ^ 19 * n := Nat.mul_le_mul_right n (by norm_num)
      have h2 : 2 ^ 19 ≤ 1000 * 2 ^ 100 :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
          (Nat.le_mul_of_pos_left _ (by norm_num))
      calc 3 * r * 2 ^ 17 ≤ 2 ^ 19 * n := h1
        _ ≤ (1000 * 2 ^ 100) * n := Nat.mul_le_mul_right n h2
        _ ≤ (1000 * n ^ 2) * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 1000 hn2)
        _ = 1000 * n ^ 3 := by ring
    have hmul : G * 2 ^ 17 ≤ 11231 * n ^ 3 := by
      calc G * 2 ^ 17
          ≤ (3077 * 2 ^ (d - 17) + 8192 * 2 ^ 128 + 5 * 2 ^ 17 + 3 * r + 2) * 2 ^ 17 :=
            Nat.mul_le_mul_right _ hG_le
        _ = 3077 * 2 ^ (d - 17) * 2 ^ 17 + (8192 * 2 ^ 128 + 5 * 2 ^ 17 + 2) * 2 ^ 17 + 3 * r * 2 ^ 17 := by ring
        _ ≤ 9231 * n ^ 3 + 1000 * n ^ 3 + 1000 * n ^ 3 :=
            Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
        _ = 11231 * n ^ 3 := by ring
    have h17 : (2 : ℕ) ^ 17 = 16384 * 8 := by norm_num
    rw [h17] at hmul
    have hmul2 : 16384 * (G * 8) ≤ 16384 * n ^ 3 := by
      calc 16384 * (G * 8) = G * (16384 * 8) := by ring
        _ ≤ 11231 * n ^ 3 := hmul
        _ ≤ 16384 * n ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
    exact Nat.le_of_mul_le_mul_left hmul2 (by norm_num)
  let F : (Fin M → Bool) → List Bool := fun t =>
    List.ofFn (fun i : Fin (2 ^ r) => if h : i.val < M then t ⟨i.val, h⟩ else false)
  have hM_lt_2r : M < 2 ^ r := by
    have hn_le : n ≤ 2 * (r + 1) := by omega
    have h3 : n ^ 3 ≤ (2 * (r + 1)) ^ 3 := Nat.pow_le_pow_left hn_le 3
    have h1 : 3 * n ^ 3 ≤ 24 * (r + 1) ^ 3 := by nlinarith
    have h2 := LupanovH1Proof.poly_lt_pow2 r (by omega)
    omega
  have hFinj : Function.Injective F := by
    intro t1 t2 heq
    funext i
    have hi_lt : i.val < 2 ^ r := by omega
    have hget := congrArg (fun l : List Bool => l[i.val]?) heq
    have hl1 : i.val < (F t1).length := by simp [F, hi_lt]
    have hl2 : i.val < (F t2).length := by simp [F, hi_lt]
    rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hget
    simp only [F, List.getElem_ofFn, Option.some.injEq, i.isLt, ↓reduceDIte] at hget
    exact hget
  refine ⟨n, r, hnN, hrr, h32, F, hFinj, ?_⟩
  intro t
  refine ⟨by simp [F], ?_⟩
  exact LupanovH1Proof.synthesize_table_param n r d 17 128 1024 (by omega) rfl hd_lo hd_hi hd_gt17
    (by norm_num) (by norm_num) hgate_bd t
