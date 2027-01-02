import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R2.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R2
-- Credit: @Zauberio

/-!
# Universal Shannon-Multiplexer NAND Circuit Synthesis (`R2.H3.R1.H2.R2.H2.R2.H2`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H2`:
every `2^r`-bit truth table `x` (`1 ≤ r`) is computed by a NAND-circuit bitstring `c` of length
`≤ 32 * 2^r * (r + 1)` under the `eval` evaluator.

Construction:
1. Build a depth-`r` Shannon multiplexer binary tree (`buildTree`) starting from input wires
   `false :: true :: addr` (where wire `0 = false`, wire `1 = true`, wire `2 + j = addr[j]`).
2. Each internal node uses 4 NAND gates:
   `ns = NAND(s, s)`, `p1 = NAND(s, w1)`, `p2 = NAND(ns, w0)`, `out = NAND(p1, p2)`,
   producing `if s then w1 else w0` at the final wire `b + 3`.
3. Total gates: `4 * (2^r - 1)`. Encode every gate pair `(u, v)` in big-endian `w = 4 * (r + 1)`
   bits per wire index, giving `2 * w * 4 * (2^r - 1) ≤ 32 * 2^r * (r + 1)` bits total.
-/

namespace OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H2

private def valOf (l : List Bool) : ℕ :=
  l.foldl (fun j b => 2 * j + cond b 1 0) 0

private def bitsOf (w v : ℕ) : List Bool :=
  List.ofFn (fun p : Fin w => v.testBit (w - 1 - p.val))

private lemma valOf_append_singleton (l : List Bool) (b : Bool) :
    valOf (l ++ [b]) = 2 * valOf l + cond b 1 0 := by
  simp [valOf, List.foldl_append]

private lemma valOf_cons (b : Bool) (l : List Bool) :
    valOf (b :: l) = (cond b 1 0) * 2 ^ l.length + valOf l := by
  induction l using List.reverseRecOn with
  | nil => cases b <;> simp [valOf]
  | append_singleton l c ih =>
    rw [show b :: (l ++ [c]) = (b :: l) ++ [c] from rfl,
      valOf_append_singleton, ih, valOf_append_singleton,
      List.length_append, List.length_singleton, pow_succ]
    ring

private lemma valOf_lt (l : List Bool) : valOf l < 2 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [valOf]
  | append_singleton l b ih =>
    rw [valOf_append_singleton, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega

private lemma bitsOf_succ (w v : ℕ) :
    bitsOf (w + 1) v = bitsOf w (v / 2) ++ [v.testBit 0] := by
  apply List.ext_getElem
  · simp [bitsOf]
  · intro i hi1 hi2
    simp only [bitsOf, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · have hsub : w + 1 - 1 - i = (w - 1 - i) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
    · have hi_eq : i = w := by simp [bitsOf] at hi1; omega
      subst hi_eq
      simp

private lemma testBit_zero_cond (k : ℕ) :
    2 * (k / 2) + cond (k.testBit 0) 1 0 = k := by
  rw [Nat.testBit_zero]
  by_cases h : k % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

private lemma valOf_bitsOf (w v : ℕ) (hv : v < 2 ^ w) :
    valOf (bitsOf w v) = v := by
  induction w generalizing v with
  | zero =>
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0
    simp [bitsOf, valOf]
  | succ w ih =>
    rw [bitsOf_succ, valOf_append_singleton]
    have hdiv : v / 2 < 2 ^ w := by rw [pow_succ] at hv; omega
    rw [ih (v / 2) hdiv]
    exact testBit_zero_cond v

private def nandStep (w : List Bool) (g : ℕ × ℕ) : List Bool :=
  w ++ [!((w[g.1]?.getD false) && (w[g.2]?.getD false))]

private lemma nandStep_length (w : List Bool) (g : ℕ × ℕ) :
    (nandStep w g).length = w.length + 1 := by
  simp [nandStep]

private lemma nandStep_get_lt {w : List Bool} {g : ℕ × ℕ} {i : ℕ} (hi : i < w.length) :
    (nandStep w g)[i]? = w[i]? := by
  simp [nandStep, List.getElem?_append_left hi]

private lemma nandStep_get_eq (w : List Bool) (g : ℕ × ℕ) :
    (nandStep w g)[w.length]? = some (!((w[g.1]?.getD false) && (w[g.2]?.getD false))) := by
  simp [nandStep]

private lemma foldl_nandStep_length (gs : List (ℕ × ℕ)) (w : List Bool) :
    (gs.foldl nandStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, nandStep_length]
    omega

private lemma foldl_nandStep_get_lt (gs : List (ℕ × ℕ)) (w : List Bool) {i : ℕ}
    (hi : i < w.length) : (gs.foldl nandStep w)[i]? = w[i]? := by
  induction gs generalizing w with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    rw [ih (nandStep w g) (by rw [nandStep_length]; omega)]
    exact nandStep_get_lt hi

private def buildTree : ℕ → ℕ → ℕ → List Bool → List (ℕ × ℕ) × ℕ
  | _, 0, _, t => ([], if t.headD false then 1 else 0)
  | v, d + 1, base, t =>
    let t0 := t.take (2 ^ d)
    let t1 := t.drop (2 ^ d)
    let p0 := buildTree (v + 1) d base t0
    let p1 := buildTree (v + 1) d (base + p0.1.length) t1
    let s := 2 + v
    let b := base + p0.1.length + p1.1.length
    (p0.1 ++ p1.1 ++ [(s, s), (s, p1.2), (b, p0.2), (b + 1, b + 2)], b + 3)

private lemma buildTree_len_and_out (v d base : ℕ) (t : List Bool) :
    (buildTree v d base t).1.length = 4 * (2 ^ d - 1) ∧
    (d = 0 → (buildTree v d base t).2 < 2) ∧
    (1 ≤ d → (buildTree v d base t).2 = base + 4 * (2 ^ d - 1) - 1) := by
  induction d generalizing v base t with
  | zero =>
    simp only [buildTree, List.length_nil, pow_zero, Nat.sub_self, mul_zero]
    refine ⟨trivial, ?_, by omega⟩
    intro _
    split_ifs <;> omega
  | succ d ih =>
    simp only [buildTree]
    obtain ⟨hl0, _, _⟩ := ih (v + 1) base (t.take (2 ^ d))
    obtain ⟨hl1, _, _⟩ := ih (v + 1) (base + 4 * (2 ^ d - 1)) (t.drop (2 ^ d))
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hlen :
        ((buildTree (v + 1) d base (t.take (2 ^ d))).1 ++
          (buildTree (v + 1) d (base + (buildTree (v + 1) d base (t.take (2 ^ d))).1.length)
            (t.drop (2 ^ d))).1 ++
          [(2 + v, 2 + v),
           (2 + v, (buildTree (v + 1) d (base + (buildTree (v + 1) d base (t.take (2 ^ d))).1.length)
             (t.drop (2 ^ d))).2),
           (base + (buildTree (v + 1) d base (t.take (2 ^ d))).1.length +
             (buildTree (v + 1) d (base + (buildTree (v + 1) d base (t.take (2 ^ d))).1.length)
               (t.drop (2 ^ d))).1.length,
             (buildTree (v + 1) d base (t.take (2 ^ d))).2),
           (base + (buildTree (v + 1) d base (t.take (2 ^ d))).1.length +
             (buildTree (v + 1) d (base + (buildTree (v + 1) d base (t.take (2 ^ d))).1.length)
               (t.drop (2 ^ d))).1.length + 1,
            base + (buildTree (v + 1) d base (t.take (2 ^ d))).1.length +
             (buildTree (v + 1) d (base + (buildTree (v + 1) d base (t.take (2 ^ d))).1.length)
               (t.drop (2 ^ d))).1.length + 2)]).length =
        4 * (2 ^ (d + 1) - 1) := by
      simp only [List.length_append, List.length_cons, List.length_nil, hl0, hl1, pow_succ]
      omega
    refine ⟨hlen, by omega, fun _ => ?_⟩
    rw [hl0, hl1, pow_succ]
    omega

private lemma buildTree_wires_lt (v d base : ℕ) (t : List Bool)
    (hv : 2 + v + d ≤ base) :
    ∀ g ∈ (buildTree v d base t).1,
      g.1 < base + 4 * (2 ^ d - 1) ∧ g.2 < base + 4 * (2 ^ d - 1) := by
  induction d generalizing v base t with
  | zero =>
    intro g hg
    simp [buildTree] at hg
  | succ d ih =>
    intro g hg
    simp only [buildTree, List.mem_append] at hg
    set p0 := buildTree (v + 1) d base (t.take (2 ^ d))
    set p1 := buildTree (v + 1) d (base + p0.1.length) (t.drop (2 ^ d))
    obtain ⟨hl0, hz0, hpos0⟩ := buildTree_len_and_out (v + 1) d base (t.take (2 ^ d))
    obtain ⟨hl1, hz1, hpos1⟩ := buildTree_len_and_out (v + 1) d (base + p0.1.length) (t.drop (2 ^ d))
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hp0_out : p0.2 < base + p0.1.length := by
      cases d with
      | zero => have : p0.2 < 2 := hz0 rfl; omega
      | succ d' => have : p0.2 = base + 4 * (2 ^ (d' + 1) - 1) - 1 := hpos0 (by omega); have hpl : p0.1.length = 4 * (2 ^ (d' + 1) - 1) := hl0; omega
    have hp1_out : p1.2 < base + p0.1.length + p1.1.length := by
      cases d with
      | zero => have : p1.2 < 2 := hz1 rfl; omega
      | succ d' => have : p1.2 = base + p0.1.length + 4 * (2 ^ (d' + 1) - 1) - 1 := hpos1 (by omega); have hpl : p1.1.length = 4 * (2 ^ (d' + 1) - 1) := hl1; omega
    have hl0' : p0.1.length = 4 * (2 ^ d - 1) := hl0
    have hl1' : p1.1.length = 4 * (2 ^ d - 1) := hl1
    rcases hg with (hg0 | hg1) | hgmux
    · obtain ⟨h1, h2⟩ := ih (v + 1) base (t.take (2 ^ d)) (by omega) g hg0
      rw [pow_succ]; omega
    · obtain ⟨h1, h2⟩ := ih (v + 1) (base + p0.1.length) (t.drop (2 ^ d)) (by omega) g hg1
      rw [hl0'] at h1 h2
      rw [pow_succ]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgmux
      rcases hgmux with rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [pow_succ]; omega)

private lemma mux4_eval (w : List Bool) (s w0 w1 : ℕ) (bs b0 b1 : Bool)
    (hs_lt : s < w.length) (hw0_lt : w0 < w.length) (hw1_lt : w1 < w.length)
    (hs : w[s]? = some bs) (hw0 : w[w0]? = some b0) (hw1 : w[w1]? = some b1) :
    let b := w.length
    ([(s, s), (s, w1), (b, w0), (b + 1, b + 2)].foldl nandStep w)[b + 3]? =
      some (if bs then b1 else b0) := by
  let b := w.length
  let g0 := (s, s)
  let g1 := (s, w1)
  let g2 := (b, w0)
  let g3 := (b + 1, b + 2)
  let u0 := nandStep w g0
  let u1 := nandStep u0 g1
  let u2 := nandStep u1 g2
  let u3 := nandStep u2 g3
  have hl0 : u0.length = b + 1 := nandStep_length w g0
  have hl1 : u1.length = b + 2 := by rw [nandStep_length, hl0]
  have hl2 : u2.length = b + 3 := by rw [nandStep_length, hl1]
  have hu0_b : u0[b]? = some (!bs) := by
    have := nandStep_get_eq w g0
    simpa [b, g0, hs] using this
  have hu0_s : u0[s]? = some bs := (nandStep_get_lt hs_lt).trans hs
  have hu0_0 : u0[w0]? = some b0 := (nandStep_get_lt hw0_lt).trans hw0
  have hu0_1 : u0[w1]? = some b1 := (nandStep_get_lt hw1_lt).trans hw1
  have hu1_b1 : u1[b + 1]? = some (!(bs && b1)) := by
    have := nandStep_get_eq u0 g1
    rw [hl0] at this
    simpa [g1, hu0_s, hu0_1] using this
  have hu1_b : u1[b]? = some (!bs) := (nandStep_get_lt (by omega : b < u0.length)).trans hu0_b
  have hu1_0 : u1[w0]? = some b0 := (nandStep_get_lt (by omega : w0 < u0.length)).trans hu0_0
  have hu2_b2 : u2[b + 2]? = some (!((!bs) && b0)) := by
    have := nandStep_get_eq u1 g2
    rw [hl1] at this
    simpa [g2, hu1_b, hu1_0] using this
  have hu2_b1 : u2[b + 1]? = some (!(bs && b1)) :=
    (nandStep_get_lt (by omega : b + 1 < u1.length)).trans hu1_b1
  have hu3_b3 : u3[b + 3]? = some (!((!(bs && b1)) && (!((!bs) && b0)))) := by
    have := nandStep_get_eq u2 g3
    rw [hl2] at this
    simpa [g3, hu2_b1, hu2_b2] using this
  have hbool : (!((!(bs && b1)) && (!((!bs) && b0)))) = (if bs then b1 else b0) := by
    cases bs <;> cases b0 <;> cases b1 <;> rfl
  rw [hbool] at hu3_b3
  exact hu3_b3

private lemma buildTree_eval (a : List Bool) (v d : ℕ) (t : List Bool) (w : List Bool)
    (hvd : v + d = a.length) (ht : t.length = 2 ^ d)
    (hw_len : 2 + a.length ≤ w.length)
    (hwF : w[0]? = some false) (hwT : w[1]? = some true)
    (hwa : ∀ j (hj : j < a.length), w[2 + j]? = some a[j]) :
    let res := buildTree v d w.length t
    let w' := res.1.foldl nandStep w
    w'[res.2]? = some ((t[valOf (a.drop v)]?).getD false) := by
  induction d generalizing v t w with
  | zero =>
    have hdrop : a.drop v = [] := List.drop_eq_nil_of_le (by omega)
    have ht1 : t.length = 1 := by simpa using ht
    rcases t with _ | ⟨b0, rest⟩
    · simp at ht1
    · cases b0 <;> simp [buildTree, hdrop, valOf, hwF, hwT]
  | succ d ih =>
    have hv_lt : v < a.length := by omega
    let av := a[v]'hv_lt
    have hdrop_eq : a.drop v = av :: a.drop (v + 1) := List.drop_eq_getElem_cons hv_lt
    have hlen_drop : (a.drop (v + 1)).length = d := by
      simp only [List.length_drop]; omega
    let t0 := t.take (2 ^ d)
    let t1 := t.drop (2 ^ d)
    have ht0 : t0.length = 2 ^ d := by simp [t0, List.length_take, ht, pow_succ]
    have ht1 : t1.length = 2 ^ d := by simp [t1, List.length_drop, ht, pow_succ]; omega
    let p0 := buildTree (v + 1) d w.length t0
    let w0 := p0.1.foldl nandStep w
    have hlen_w0 : w0.length = w.length + p0.1.length := foldl_nandStep_length p0.1 w
    let p1 := buildTree (v + 1) d (w.length + p0.1.length) t1
    have hp1_eq : p1 = buildTree (v + 1) d w0.length t1 := by rw [hlen_w0]
    let w1 := p1.1.foldl nandStep w0
    have hlen_w1 : w1.length = w.length + p0.1.length + p1.1.length := by
      rw [foldl_nandStep_length, hlen_w0]
    have hev0 : w0[p0.2]? = some ((t0[valOf (a.drop (v + 1))]?).getD false) :=
      ih (v + 1) t0 w (by omega) ht0 hw_len hwF hwT hwa
    have hw0_F : w0[0]? = some false := (foldl_nandStep_get_lt p0.1 w (by omega)).trans hwF
    have hw0_T : w0[1]? = some true := (foldl_nandStep_get_lt p0.1 w (by omega)).trans hwT
    have hw0_a : ∀ j (hj : j < a.length), w0[2 + j]? = some a[j] := fun j hj =>
      (foldl_nandStep_get_lt p0.1 w (by omega)).trans (hwa j hj)
    have hev1 : w1[p1.2]? = some ((t1[valOf (a.drop (v + 1))]?).getD false) := by
      have h := ih (v + 1) t1 w0 (by omega) ht1 (by omega) hw0_F hw0_T hw0_a
      simpa only [← hp1_eq] using h
    obtain ⟨hl0, hz0, hpos0⟩ := buildTree_len_and_out (v + 1) d w.length t0
    obtain ⟨hl1, hz1, hpos1⟩ := buildTree_len_and_out (v + 1) d (w.length + p0.1.length) t1
    have hpowd : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hl0' : p0.1.length = 4 * (2 ^ d - 1) := hl0
    have hl1' : p1.1.length = 4 * (2 ^ d - 1) := hl1
    have hp0_lt : p0.2 < w0.length := by
      rw [hlen_w0]
      cases d with
      | zero => have : p0.2 < 2 := hz0 rfl; omega
      | succ d' => have : p0.2 = w.length + 4 * (2 ^ (d' + 1) - 1) - 1 := hpos0 (by omega); omega
    have hp1_lt : p1.2 < w1.length := by
      rw [hlen_w1]
      cases d with
      | zero => have : p1.2 < 2 := hz1 rfl; omega
      | succ d' => have : p1.2 = w.length + p0.1.length + 4 * (2 ^ (d' + 1) - 1) - 1 := hpos1 (by omega); omega
    have hw1_p0 : w1[p0.2]? = some ((t0[valOf (a.drop (v + 1))]?).getD false) :=
      (foldl_nandStep_get_lt p1.1 w0 hp0_lt).trans hev0
    have hw1_s : w1[2 + v]? = some av :=
      (foldl_nandStep_get_lt p1.1 w0 (by omega)).trans (hw0_a v hv_lt)
    have hmux := mux4_eval w1 (2 + v) p0.2 p1.2 av
      ((t0[valOf (a.drop (v + 1))]?).getD false)
      ((t1[valOf (a.drop (v + 1))]?).getD false)
      (by omega) (by omega) hp1_lt hw1_s hw1_p0 hev1
    have hfold :
        (buildTree v (d + 1) w.length t).1.foldl nandStep w =
        [(2 + v, 2 + v), (2 + v, p1.2), (w1.length, p0.2), (w1.length + 1, w1.length + 2)].foldl
          nandStep w1 := by
      simp only [buildTree, List.foldl_append]
      rw [hlen_w1]
    have hout : (buildTree v (d + 1) w.length t).2 = w1.length + 3 := by
      simp only [buildTree, hlen_w1]
      rfl
    dsimp only
    rw [hfold, hout, hmux]
    congr 1
    have hval_lt : valOf (a.drop (v + 1)) < 2 ^ d := by
      have := valOf_lt (a.drop (v + 1))
      rw [hlen_drop] at this
      exact this
    rw [hdrop_eq, valOf_cons, hlen_drop]
    cases hav : av
    · simp only [cond_false, zero_mul, zero_add, Bool.false_eq_true, ↓reduceIte, t0]
      rw [List.getElem?_take_of_lt hval_lt]
    · simp only [cond_true, one_mul, ↓reduceIte, t1]
      rw [List.getElem?_drop]

private def encodeGates (w : ℕ) (gs : List (ℕ × ℕ)) : List Bool :=
  gs.flatMap (fun g => bitsOf w g.1 ++ bitsOf w g.2)

private lemma encodeGates_length (w : ℕ) (gs : List (ℕ × ℕ)) :
    (encodeGates w gs).length = 2 * w * gs.length := by
  induction gs with
  | nil => simp [encodeGates]
  | cons g rest ih =>
    simp only [encodeGates, List.flatMap_cons, List.length_append, bitsOf, List.length_ofFn,
      List.length_cons] at ih ⊢
    rw [ih]
    ring

private lemma encodeGates_slice (w : ℕ) (gs : List (ℕ × ℕ)) (i : ℕ) (hi : i < gs.length) :
    ((encodeGates w gs).drop (2 * w * i)).take w = bitsOf w gs[i].1 ∧
    ((encodeGates w gs).drop (2 * w * i + w)).take w = bitsOf w gs[i].2 := by
  induction gs generalizing i with
  | nil => simp at hi
  | cons g rest ih =>
    cases i with
    | zero =>
      simp only [encodeGates, List.flatMap_cons, mul_zero, List.drop_zero, zero_add,
        List.getElem_cons_zero]
      have hl1 : (bitsOf w g.1).length = w := by simp [bitsOf]
      have hl2 : (bitsOf w g.2).length = w := by simp [bitsOf]
      constructor
      · rw [List.append_assoc, List.take_left' hl1]
      · rw [List.append_assoc, List.drop_left' hl1, List.take_left' hl2]
    | succ i =>
      have hi' : i < rest.length := by simp at hi; omega
      have hpair : (bitsOf w g.1 ++ bitsOf w g.2).length = 2 * w := by
        simp [bitsOf]; omega
      simp only [encodeGates, List.flatMap_cons, List.getElem_cons_succ]
      have hd1 : 2 * w * (i + 1) = 2 * w + 2 * w * i := by ring
      rw [hd1, Nat.add_assoc (2 * w) (2 * w * i) w, ← List.drop_drop, ← List.drop_drop,
        List.drop_left' hpair]
      exact ih i hi'

private lemma eval_encodeGates (w : ℕ) (gs : List (ℕ × ℕ))
    (hbound : ∀ g ∈ gs, g.1 < 2 ^ w ∧ g.2 < 2 ^ w) (init : List Bool) :
    let bits := encodeGates w gs
    let read := fun start : ℕ => ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    (List.range gs.length).foldl (fun (wires : List Bool) i =>
      let a := (wires[read (2 * w * i)]?).getD false
      let b := (wires[read (2 * w * i + w)]?).getD false
      wires ++ [!(a && b)]) init =
    gs.foldl nandStep init := by
  have hgen : ∀ k ≤ gs.length,
      let bits := encodeGates w gs
      let read := fun start : ℕ =>
        ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
      (List.range k).foldl (fun (wires : List Bool) i =>
        let a := (wires[read (2 * w * i)]?).getD false
        let b := (wires[read (2 * w * i + w)]?).getD false
        wires ++ [!(a && b)]) init =
      (gs.take k).foldl nandStep init := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < gs.length := by omega
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega), List.take_succ_eq_append_getElem hk_lt, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      obtain ⟨hs1, hs2⟩ := encodeGates_slice w gs k hk_lt
      obtain ⟨hb1, hb2⟩ := hbound gs[k] (List.getElem_mem hk_lt)
      have hr1 : (((encodeGates w gs).drop (2 * w * k)).take w).foldl
          (fun j b => 2 * j + cond b 1 0) 0 = gs[k].1 := by
        rw [hs1]
        exact valOf_bitsOf w gs[k].1 hb1
      have hr2 : (((encodeGates w gs).drop (2 * w * k + w)).take w).foldl
          (fun j b => 2 * j + cond b 1 0) 0 = gs[k].2 := by
        rw [hs2]
        exact valOf_bitsOf w gs[k].2 hb2
      dsimp only [nandStep]
      rw [hr1, hr2]
  simpa using hgen gs.length le_rfl

private lemma wire_bound_lt_pow (r : ℕ) :
    2 + r + 4 * (2 ^ r - 1) < 2 ^ (4 * (r + 1)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have h16 : 2 ^ (4 * (r + 1 + 1)) = 16 * 2 ^ (4 * (r + 1)) := by
      have : 4 * (r + 1 + 1) = 4 * (r + 1) + 4 := by omega
      rw [this, pow_add]; ring
    rw [h16, pow_succ]
    omega

private lemma getLastD_eq_getElem? (l : List Bool) (d : Bool) :
    l.getLastD d = (l[l.length - 1]?).getD d := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [List.getLastD] using ih

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H2 := by
  intro r x hr hx
  let w := 4 * (r + 1)
  have hw_pos : 0 < w := by omega
  let res := buildTree 0 r (2 + r) x
  let gs := res.1
  let c := encodeGates w gs
  obtain ⟨hgs_len, _, hgs_out⟩ := buildTree_len_and_out 0 r (2 + r) x
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hclen : c.length ≤ 32 * 2 ^ r * (r + 1) := by
    rw [encodeGates_length, hgs_len]
    have hsub : 2 ^ r - 1 ≤ 2 ^ r := Nat.sub_le _ _
    have h1 : 2 * w * (4 * (2 ^ r - 1)) = 32 * (2 ^ r - 1) * (r + 1) := by
      dsimp only [w]; ring
    rw [h1]
    exact Nat.mul_le_mul_right (r + 1) (Nat.mul_le_mul_left 32 hsub)
  have hgb : ∀ g ∈ gs, g.1 < 2 ^ w ∧ g.2 < 2 ^ w := by
    intro g hg
    obtain ⟨h1, h2⟩ := buildTree_wires_lt 0 r (2 + r) x (by omega) g hg
    have hlt := wire_bound_lt_pow r
    exact ⟨lt_trans h1 hlt, lt_trans h2 hlt⟩
  refine ⟨c, hclen, fun a ha => ?_⟩
  have hwa : 4 * (a.length + 1) = w := by rw [ha]
  have hc_mod : c.length % (2 * w) = 0 := by
    rw [encodeGates_length]
    exact Nat.mul_mod_right (2 * w) gs.length
  have hc_div : c.length / (2 * w) = gs.length := by
    rw [encodeGates_length]
    exact Nat.mul_div_cancel_left gs.length (by omega)
  dsimp only
  rw [hwa, hc_mod, hc_div, if_pos rfl]
  rw [eval_encodeGates w gs hgb (false :: true :: a)]
  have hinit_len : (false :: true :: a).length = 2 + r := by simp [ha]; omega
  have hev := buildTree_eval a 0 r x (false :: true :: a)
    (by omega) hx (by simp [ha]; omega) rfl rfl (fun j hj => by
      have hj2 : 2 + j = j + 2 := by omega
      rw [hj2]
      simp [List.getElem?_eq_getElem hj])
  have hres_eq : buildTree 0 r (false :: true :: a).length x = res := by
    simp only [res, hinit_len]
  rw [hres_eq] at hev
  have hout_eq : res.2 = (gs.foldl nandStep (false :: true :: a)).length - 1 := by
    rw [foldl_nandStep_length, hinit_len, hgs_len, hgs_out hr]
  have hlast_eq : (gs.foldl nandStep (false :: true :: a)).getLastD false =
      ((gs.foldl nandStep (false :: true :: a))[res.2]?).getD false := by
    rw [hout_eq]
    exact getLastD_eq_getElem? _ false
  rw [hlast_eq, hev]
  rfl

end OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H2 :=
  OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H2.h2_main
