import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R3
-- Credit: @Zauberio

/-!
# Universal Pure-NAND Basis Compiler (`R2.H3.R1.H2.R1.H2.R3.H2`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3.H2`:
every valid arbitrary-16-gate `MultiCircuit` `c` on `n ≥ 1` inputs compiles to an equivalent
valid pure 2-input NAND circuit `c'` with `c'.1.length = 3 + 5 * c.1.length` and
`c'.2.length = c.2.length`.

Construction:
1. Prepend 3 constant-generation NAND gates using input wire `0`:
   - `n + 0`: `NAND(0, 0) = !x₀`
   - `n + 1`: `NAND(0, n) = true` (`wT`)
   - `n + 2`: `NAND(n + 1, n + 1) = false` (`wF`)
2. Map original wire `w` to `mapWire n w := if w < n then w else n + 3 + 5 * (w - n) + 4`.
3. Compile each gate `i` (`(f, a, b)`) into a fixed-length 5-gate NAND block at base index
   `n + 3 + 5 * i` whose 5th gate (`base + 4 = mapWire n (n + i)`) computes `f(va, vb)` for
   all 16 binary Boolean truth tables, verified exhaustively by `decide`.
-/

namespace OMA.Proof_R2_H3_R1_H2_R1_H2_R3_H2

private abbrev MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
private abbrev NandCircuit := List (ℕ × ℕ) × List ℕ

private def mapWire (n w : ℕ) : ℕ :=
  if w < n then w else n + 3 + 5 * (w - n) + 4

private inductive Ref
  | A | B | T | F | S0 | S1 | S2 | S3
  deriving DecidableEq

private def resolve (a b wT wF base : ℕ) : Ref → ℕ
  | .A => a
  | .B => b
  | .T => wT
  | .F => wF
  | .S0 => base
  | .S1 => base + 1
  | .S2 => base + 2
  | .S3 => base + 3

private def refRank : Ref → ℕ
  | .A => 0
  | .B => 0
  | .T => 0
  | .F => 0
  | .S0 => 1
  | .S1 => 2
  | .S2 => 3
  | .S3 => 4

private def evalRef (va vb v0 v1 v2 v3 : Bool) : Ref → Bool
  | .A => va
  | .B => vb
  | .T => true
  | .F => false
  | .S0 => v0
  | .S1 => v1
  | .S2 => v2
  | .S3 => v3

private abbrev Block5 :=
  (Ref × Ref) × (Ref × Ref) × (Ref × Ref) × (Ref × Ref) × (Ref × Ref)

private def gadgetRefs (b00 b01 b10 b11 : Bool) : Block5 :=
  match b00, b01, b10, b11 with
  | false, false, false, false => ((.F, .F), (.F, .F), (.F, .F), (.F, .F), (.T, .T))
  | true,  true,  true,  true  => ((.F, .F), (.F, .F), (.F, .F), (.F, .F), (.F, .F))
  | false, false, true,  true  => ((.F, .F), (.F, .F), (.F, .F), (.A, .A), (.S3, .S3))
  | true,  true,  false, false => ((.F, .F), (.F, .F), (.F, .F), (.F, .F), (.A, .A))
  | false, true,  false, true  => ((.F, .F), (.F, .F), (.F, .F), (.B, .B), (.S3, .S3))
  | true,  false, true,  false => ((.F, .F), (.F, .F), (.F, .F), (.F, .F), (.B, .B))
  | true,  true,  true,  false => ((.F, .F), (.F, .F), (.F, .F), (.F, .F), (.A, .B))
  | false, false, false, true  => ((.F, .F), (.F, .F), (.F, .F), (.A, .B), (.S3, .S3))
  | false, true,  true,  true  => ((.F, .F), (.F, .F), (.A, .A), (.B, .B), (.S2, .S3))
  | true,  false, false, false => ((.F, .F), (.A, .A), (.B, .B), (.S1, .S2), (.S3, .S3))
  | true,  true,  false, true  => ((.F, .F), (.F, .F), (.F, .F), (.B, .B), (.A, .S3))
  | false, false, true,  false => ((.F, .F), (.F, .F), (.B, .B), (.A, .S2), (.S3, .S3))
  | true,  false, true,  true  => ((.F, .F), (.F, .F), (.F, .F), (.A, .A), (.S3, .B))
  | false, true,  false, false => ((.F, .F), (.F, .F), (.A, .A), (.S2, .B), (.S3, .S3))
  | false, true,  true,  false => ((.F, .F), (.A, .B), (.A, .S1), (.B, .S1), (.S2, .S3))
  | true,  false, false, true  => ((.A, .B), (.A, .S0), (.B, .S0), (.S1, .S2), (.S3, .S3))

private def blockValid (blk : Block5) : Bool :=
  let (g0, g1, g2, g3, g4) := blk
  (refRank g0.1 ≤ 0 && refRank g0.2 ≤ 0) &&
  (refRank g1.1 ≤ 1 && refRank g1.2 ≤ 1) &&
  (refRank g2.1 ≤ 2 && refRank g2.2 ≤ 2) &&
  (refRank g3.1 ≤ 3 && refRank g3.2 ≤ 3) &&
  (refRank g4.1 ≤ 4 && refRank g4.2 ≤ 4)

private def simBlock (va vb : Bool) (blk : Block5) : Bool :=
  let (g0, g1, g2, g3, g4) := blk
  let v0 := !(evalRef va vb false false false false g0.1 && evalRef va vb false false false false g0.2)
  let v1 := !(evalRef va vb v0 false false false g1.1 && evalRef va vb v0 false false false g1.2)
  let v2 := !(evalRef va vb v0 v1 false false g2.1 && evalRef va vb v0 v1 false false g2.2)
  let v3 := !(evalRef va vb v0 v1 v2 false g3.1 && evalRef va vb v0 v1 v2 false g3.2)
  !(evalRef va vb v0 v1 v2 v3 g4.1 && evalRef va vb v0 v1 v2 v3 g4.2)

private def evalTable (b00 b01 b10 b11 va vb : Bool) : Bool :=
  match va, vb with
  | false, false => b00
  | false, true  => b01
  | true,  false => b10
  | true,  true  => b11

private lemma gadgetRefs_valid (b00 b01 b10 b11 : Bool) :
    blockValid (gadgetRefs b00 b01 b10 b11) = true := by
  revert b00 b01 b10 b11
  decide

private lemma gadgetRefs_correct (b00 b01 b10 b11 va vb : Bool) :
    simBlock va vb (gadgetRefs b00 b01 b10 b11) = evalTable b00 b01 b10 b11 va vb := by
  revert b00 b01 b10 b11 va vb
  decide

private def resolvePair (a b wT wF base : ℕ) (p : Ref × Ref) : ℕ × ℕ :=
  (resolve a b wT wF base p.1, resolve a b wT wF base p.2)

private def compileBlock (a b wT wF base : ℕ) (blk : Block5) : List (ℕ × ℕ) :=
  let (g0, g1, g2, g3, g4) := blk
  [resolvePair a b wT wF base g0,
   resolvePair a b wT wF base g1,
   resolvePair a b wT wF base g2,
   resolvePair a b wT wF base g3,
   resolvePair a b wT wF base g4]

private def compileGate (n i : ℕ) (g : (Bool → Bool → Bool) × ℕ × ℕ) : List (ℕ × ℕ) :=
  let f := g.1
  let blk := gadgetRefs (f false false) (f false true) (f true false) (f true true)
  compileBlock (mapWire n g.2.1) (mapWire n g.2.2) (n + 1) (n + 2) (n + 3 + 5 * i) blk

private def compilePrefix (n : ℕ) (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0), (0, n), (n + 1, n + 1)]
  | k + 1 =>
    compilePrefix n gs k ++
      match gs[k]? with
      | none => []
      | some g => compileGate n k g

private def compileCircuit (n : ℕ) (c : MultiCircuit) : NandCircuit :=
  (compilePrefix n c.1 c.1.length, c.2.map (mapWire n))

private def nandStep (w : List Bool) (g : ℕ × ℕ) : List Bool :=
  w ++ [!((w[g.1]?.getD false) && (w[g.2]?.getD false))]

private def wireVal (w : List Bool) (i : ℕ) : Bool :=
  (w[i]?).getD false

private lemma nandStep_length (w : List Bool) (g : ℕ × ℕ) :
    (nandStep w g).length = w.length + 1 := by
  simp [nandStep]

private lemma nandStep_get_lt {w : List Bool} {g : ℕ × ℕ} {i : ℕ} (hi : i < w.length) :
    (nandStep w g)[i]? = w[i]? := by
  simp [nandStep, List.getElem?_append_left hi]

private lemma nandStep_get_eq (w : List Bool) (g : ℕ × ℕ) :
    (nandStep w g)[w.length]? = some (!(wireVal w g.1 && wireVal w g.2)) := by
  simp [nandStep, wireVal]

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

private lemma resolve_lt {a b wT wF base j : ℕ} {r : Ref}
    (ha : a < base) (hb : b < base) (hT : wT < base) (hF : wF < base)
    (hr : refRank r ≤ j) : resolve a b wT wF base r < base + j := by
  cases r <;> simp only [resolve, refRank] at hr ⊢ <;> omega

private lemma resolve_wireVal_0 {a b wT wF : ℕ} {w : List Bool} {va vb : Bool}
    (ha : w[a]? = some va) (hb : w[b]? = some vb)
    (hT : w[wT]? = some true) (hF : w[wF]? = some false)
    {r : Ref} (hr : refRank r ≤ 0) :
    wireVal w (resolve a b wT wF w.length r) = evalRef va vb false false false false r := by
  cases r <;> simp only [refRank] at hr
  · simp [resolve, wireVal, evalRef, ha]
  · simp [resolve, wireVal, evalRef, hb]
  · simp [resolve, wireVal, evalRef, hT]
  · simp [resolve, wireVal, evalRef, hF]
  all_goals omega

private lemma resolve_wireVal_1 {a b wT wF : ℕ} {w w0 : List Bool} {va vb v0 : Bool}
    (ha : w0[a]? = some va) (hb : w0[b]? = some vb)
    (hT : w0[wT]? = some true) (hF : w0[wF]? = some false)
    (h0 : w0[w.length]? = some v0)
    {r : Ref} (hr : refRank r ≤ 1) :
    wireVal w0 (resolve a b wT wF w.length r) = evalRef va vb v0 false false false r := by
  cases r <;> simp only [refRank] at hr
  · simp [resolve, wireVal, evalRef, ha]
  · simp [resolve, wireVal, evalRef, hb]
  · simp [resolve, wireVal, evalRef, hT]
  · simp [resolve, wireVal, evalRef, hF]
  · simp [resolve, wireVal, evalRef, h0]
  all_goals omega

private lemma resolve_wireVal_2 {a b wT wF : ℕ} {w w1 : List Bool} {va vb v0 v1 : Bool}
    (ha : w1[a]? = some va) (hb : w1[b]? = some vb)
    (hT : w1[wT]? = some true) (hF : w1[wF]? = some false)
    (h0 : w1[w.length]? = some v0) (h1 : w1[w.length + 1]? = some v1)
    {r : Ref} (hr : refRank r ≤ 2) :
    wireVal w1 (resolve a b wT wF w.length r) = evalRef va vb v0 v1 false false r := by
  cases r <;> simp only [refRank] at hr
  · simp [resolve, wireVal, evalRef, ha]
  · simp [resolve, wireVal, evalRef, hb]
  · simp [resolve, wireVal, evalRef, hT]
  · simp [resolve, wireVal, evalRef, hF]
  · simp [resolve, wireVal, evalRef, h0]
  · simp [resolve, wireVal, evalRef, h1]
  all_goals omega

private lemma resolve_wireVal_3 {a b wT wF : ℕ} {w w2 : List Bool} {va vb v0 v1 v2 : Bool}
    (ha : w2[a]? = some va) (hb : w2[b]? = some vb)
    (hT : w2[wT]? = some true) (hF : w2[wF]? = some false)
    (h0 : w2[w.length]? = some v0) (h1 : w2[w.length + 1]? = some v1)
    (h2 : w2[w.length + 2]? = some v2)
    {r : Ref} (hr : refRank r ≤ 3) :
    wireVal w2 (resolve a b wT wF w.length r) = evalRef va vb v0 v1 v2 false r := by
  cases r <;> simp only [refRank] at hr
  · simp [resolve, wireVal, evalRef, ha]
  · simp [resolve, wireVal, evalRef, hb]
  · simp [resolve, wireVal, evalRef, hT]
  · simp [resolve, wireVal, evalRef, hF]
  · simp [resolve, wireVal, evalRef, h0]
  · simp [resolve, wireVal, evalRef, h1]
  · simp [resolve, wireVal, evalRef, h2]
  all_goals omega

private lemma resolve_wireVal_4 {a b wT wF : ℕ} {w w3 : List Bool} {va vb v0 v1 v2 v3 : Bool}
    (ha : w3[a]? = some va) (hb : w3[b]? = some vb)
    (hT : w3[wT]? = some true) (hF : w3[wF]? = some false)
    (h0 : w3[w.length]? = some v0) (h1 : w3[w.length + 1]? = some v1)
    (h2 : w3[w.length + 2]? = some v2) (h3 : w3[w.length + 3]? = some v3)
    {r : Ref} (hr : refRank r ≤ 4) :
    wireVal w3 (resolve a b wT wF w.length r) = evalRef va vb v0 v1 v2 v3 r := by
  cases r <;> simp only [refRank] at hr
  · simp [resolve, wireVal, evalRef, ha]
  · simp [resolve, wireVal, evalRef, hb]
  · simp [resolve, wireVal, evalRef, hT]
  · simp [resolve, wireVal, evalRef, hF]
  · simp [resolve, wireVal, evalRef, h0]
  · simp [resolve, wireVal, evalRef, h1]
  · simp [resolve, wireVal, evalRef, h2]
  · simp [resolve, wireVal, evalRef, h3]

private lemma compileBlock_eval {a b wT wF : ℕ} {w : List Bool} {va vb : Bool}
    (ha_lt : a < w.length) (hb_lt : b < w.length)
    (hT_lt : wT < w.length) (hF_lt : wF < w.length)
    (ha : w[a]? = some va) (hb : w[b]? = some vb)
    (hT : w[wT]? = some true) (hF : w[wF]? = some false)
    (blk : Block5) (hvalid : blockValid blk = true) :
    ((compileBlock a b wT wF w.length blk).foldl nandStep w)[w.length + 4]? =
      some (simBlock va vb blk) := by
  rcases blk with ⟨g0, g1, g2, g3, g4⟩
  simp only [blockValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩, ⟨h4a, h4b⟩⟩ := hvalid
  let r0 := resolvePair a b wT wF w.length g0
  let r1 := resolvePair a b wT wF w.length g1
  let r2 := resolvePair a b wT wF w.length g2
  let r3 := resolvePair a b wT wF w.length g3
  let r4 := resolvePair a b wT wF w.length g4
  let w0 := nandStep w r0
  let w1 := nandStep w0 r1
  let w2 := nandStep w1 r2
  let w3 := nandStep w2 r3
  let w4 := nandStep w3 r4
  have hl0 : w0.length = w.length + 1 := nandStep_length w r0
  have hl1 : w1.length = w.length + 2 := by rw [nandStep_length, hl0]
  have hl2 : w2.length = w.length + 3 := by rw [nandStep_length, hl1]
  have hl3 : w3.length = w.length + 4 := by rw [nandStep_length, hl2]
  -- v0
  let v0 := !(evalRef va vb false false false false g0.1 && evalRef va vb false false false false g0.2)
  have h0_w0 : w0[w.length]? = some v0 := by
    have := nandStep_get_eq w r0
    dsimp only [r0, resolvePair] at this
    rw [resolve_wireVal_0 ha hb hT hF h0a, resolve_wireVal_0 ha hb hT hF h0b] at this
    exact this
  have ha0 : w0[a]? = some va := (nandStep_get_lt ha_lt).trans ha
  have hb0 : w0[b]? = some vb := (nandStep_get_lt hb_lt).trans hb
  have hT0 : w0[wT]? = some true := (nandStep_get_lt hT_lt).trans hT
  have hF0 : w0[wF]? = some false := (nandStep_get_lt hF_lt).trans hF
  -- v1
  let v1 := !(evalRef va vb v0 false false false g1.1 && evalRef va vb v0 false false false g1.2)
  have h1_w1 : w1[w.length + 1]? = some v1 := by
    have := nandStep_get_eq w0 r1
    rw [hl0] at this
    dsimp only [r1, resolvePair] at this
    rw [resolve_wireVal_1 ha0 hb0 hT0 hF0 h0_w0 h1a,
        resolve_wireVal_1 ha0 hb0 hT0 hF0 h0_w0 h1b] at this
    exact this
  have ha1 : w1[a]? = some va := (nandStep_get_lt (by omega : a < w0.length)).trans ha0
  have hb1 : w1[b]? = some vb := (nandStep_get_lt (by omega : b < w0.length)).trans hb0
  have hT1 : w1[wT]? = some true := (nandStep_get_lt (by omega : wT < w0.length)).trans hT0
  have hF1 : w1[wF]? = some false := (nandStep_get_lt (by omega : wF < w0.length)).trans hF0
  have h0_w1 : w1[w.length]? = some v0 := (nandStep_get_lt (by omega : w.length < w0.length)).trans h0_w0
  -- v2
  let v2 := !(evalRef va vb v0 v1 false false g2.1 && evalRef va vb v0 v1 false false g2.2)
  have h2_w2 : w2[w.length + 2]? = some v2 := by
    have := nandStep_get_eq w1 r2
    rw [hl1] at this
    dsimp only [r2, resolvePair] at this
    rw [resolve_wireVal_2 ha1 hb1 hT1 hF1 h0_w1 h1_w1 h2a,
        resolve_wireVal_2 ha1 hb1 hT1 hF1 h0_w1 h1_w1 h2b] at this
    exact this
  have ha2 : w2[a]? = some va := (nandStep_get_lt (by omega : a < w1.length)).trans ha1
  have hb2 : w2[b]? = some vb := (nandStep_get_lt (by omega : b < w1.length)).trans hb1
  have hT2 : w2[wT]? = some true := (nandStep_get_lt (by omega : wT < w1.length)).trans hT1
  have hF2 : w2[wF]? = some false := (nandStep_get_lt (by omega : wF < w1.length)).trans hF1
  have h0_w2 : w2[w.length]? = some v0 := (nandStep_get_lt (by omega : w.length < w1.length)).trans h0_w1
  have h1_w2 : w2[w.length + 1]? = some v1 := (nandStep_get_lt (by omega : w.length + 1 < w1.length)).trans h1_w1
  -- v3
  let v3 := !(evalRef va vb v0 v1 v2 false g3.1 && evalRef va vb v0 v1 v2 false g3.2)
  have h3_w3 : w3[w.length + 3]? = some v3 := by
    have := nandStep_get_eq w2 r3
    rw [hl2] at this
    dsimp only [r3, resolvePair] at this
    rw [resolve_wireVal_3 ha2 hb2 hT2 hF2 h0_w2 h1_w2 h2_w2 h3a,
        resolve_wireVal_3 ha2 hb2 hT2 hF2 h0_w2 h1_w2 h2_w2 h3b] at this
    exact this
  have ha3 : w3[a]? = some va := (nandStep_get_lt (by omega : a < w2.length)).trans ha2
  have hb3 : w3[b]? = some vb := (nandStep_get_lt (by omega : b < w2.length)).trans hb2
  have hT3 : w3[wT]? = some true := (nandStep_get_lt (by omega : wT < w2.length)).trans hT2
  have hF3 : w3[wF]? = some false := (nandStep_get_lt (by omega : wF < w2.length)).trans hF2
  have h0_w3 : w3[w.length]? = some v0 := (nandStep_get_lt (by omega : w.length < w2.length)).trans h0_w2
  have h1_w3 : w3[w.length + 1]? = some v1 := (nandStep_get_lt (by omega : w.length + 1 < w2.length)).trans h1_w2
  have h2_w3 : w3[w.length + 2]? = some v2 := (nandStep_get_lt (by omega : w.length + 2 < w2.length)).trans h2_w2
  -- v4
  have h4_w4 : w4[w.length + 4]? = some (simBlock va vb (g0, g1, g2, g3, g4)) := by
    have := nandStep_get_eq w3 r4
    rw [hl3] at this
    dsimp only [r4, resolvePair] at this
    rw [resolve_wireVal_4 ha3 hb3 hT3 hF3 h0_w3 h1_w3 h2_w3 h3_w3 h4a,
        resolve_wireVal_4 ha3 hb3 hT3 hF3 h0_w3 h1_w3 h2_w3 h3_w3 h4b] at this
    exact this
  exact h4_w4

private lemma compileBlock_valid {a b wT wF base : ℕ}
    (ha : a < base) (hb : b < base) (hT : wT < base) (hF : wF < base)
    (blk : Block5) (hvalid : blockValid blk = true) :
    ∀ j (hj : j < (compileBlock a b wT wF base blk).length),
      let g := (compileBlock a b wT wF base blk)[j]
      g.1 < base + j ∧ g.2 < base + j := by
  rcases blk with ⟨g0, g1, g2, g3, g4⟩
  simp only [blockValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩, ⟨h4a, h4b⟩⟩ := hvalid
  intro j hj
  simp only [compileBlock, List.length_cons, List.length_nil] at hj
  interval_cases j
  · exact ⟨resolve_lt ha hb hT hF h0a, resolve_lt ha hb hT hF h0b⟩
  · exact ⟨resolve_lt ha hb hT hF h1a, resolve_lt ha hb hT hF h1b⟩
  · exact ⟨resolve_lt ha hb hT hF h2a, resolve_lt ha hb hT hF h2b⟩
  · exact ⟨resolve_lt ha hb hT hF h3a, resolve_lt ha hb hT hF h3b⟩
  · exact ⟨resolve_lt ha hb hT hF h4a, resolve_lt ha hb hT hF h4b⟩

private lemma mapWire_lt {n k w : ℕ} (hw : w < n + k) :
    mapWire n w < n + 3 + 5 * k := by
  unfold mapWire
  split_ifs <;> omega

private lemma compilePrefix_length (n : ℕ) (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) :
    ∀ k ≤ gs.length, (compilePrefix n gs k).length = 3 + 5 * k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [compilePrefix]
    have hlt : k < gs.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    simp only [List.length_append, ih (by omega), compileGate, compileBlock,
      List.length_cons, List.length_nil]
    omega

private lemma compilePrefix_valid (n : ℕ) (hn : 1 ≤ n)
    (gs : List ((Bool → Bool → Bool) × ℕ × ℕ))
    (hvalid : ∀ i (hi : i < gs.length), gs[i].2.1 < n + i ∧ gs[i].2.2 < n + i) :
    ∀ k ≤ gs.length, ∀ i (hi : i < (compilePrefix n gs k).length),
      let g := (compilePrefix n gs k)[i]
      g.1 < n + i ∧ g.2 < n + i := by
  intro k hk
  induction k with
  | zero =>
    intro i hi
    simp only [compilePrefix, List.length_cons, List.length_nil] at hi
    interval_cases i <;> (simp [compilePrefix]; try omega)
  | succ k ih =>
    intro i hi
    have hlt : k < gs.length := by omega
    have hpref_len : (compilePrefix n gs k).length = 3 + 5 * k := compilePrefix_length n gs k (by omega)
    have hstep : compilePrefix n gs (k + 1) = compilePrefix n gs k ++ compileGate n k gs[k] := by
      simp only [compilePrefix, List.getElem?_eq_getElem hlt]
    by_cases hleft : i < (compilePrefix n gs k).length
    · have hget : (compilePrefix n gs (k + 1))[i] = (compilePrefix n gs k)[i] := by
        simp only [hstep, List.getElem_append_left hleft]
      rw [hget]
      exact ih (by omega) i hleft
    · have hright : i - (3 + 5 * k) < (compileGate n k gs[k]).length := by
        have := compilePrefix_length n gs (k + 1) hk
        simp only [compileGate, compileBlock, List.length_cons, List.length_nil]
        omega
      have hget : (compilePrefix n gs (k + 1))[i] =
          (compileGate n k gs[k])[i - (3 + 5 * k)] := by
        have hge : (compilePrefix n gs k).length ≤ i := Nat.le_of_not_lt hleft
        simp only [hstep, List.getElem_append_right hge, hpref_len]
      rw [hget]
      obtain ⟨hga, hgb⟩ := hvalid k hlt
      have hblk := compileBlock_valid
        (mapWire_lt hga) (mapWire_lt hgb) (by omega) (by omega)
        (gadgetRefs (gs[k].1 false false) (gs[k].1 false true)
          (gs[k].1 true false) (gs[k].1 true true))
        (gadgetRefs_valid _ _ _ _)
        (i - (3 + 5 * k)) hright
      dsimp only [compileGate]
      have hi_eq : n + 3 + 5 * k + (i - (3 + 5 * k)) = n + i := by omega
      rw [hi_eq] at hblk
      exact hblk

private def origStep (w : List Bool) (g : (Bool → Bool → Bool) × ℕ × ℕ) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

private lemma origStep_length (w : List Bool) (g : (Bool → Bool → Bool) × ℕ × ℕ) :
    (origStep w g).length = w.length + 1 := by
  simp [origStep]

private lemma origStep_get_lt {w : List Bool} {g : (Bool → Bool → Bool) × ℕ × ℕ} {i : ℕ}
    (hi : i < w.length) : (origStep w g)[i]? = w[i]? := by
  simp [origStep, List.getElem?_append_left hi]

private lemma foldl_origStep_length (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (w : List Bool) :
    (gs.foldl origStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, origStep_length]
    omega

private lemma compilePrefix_eval (n : ℕ) (hn : 1 ≤ n)
    (gs : List ((Bool → Bool → Bool) × ℕ × ℕ))
    (hvalid : ∀ i (hi : i < gs.length), gs[i].2.1 < n + i ∧ gs[i].2.2 < n + i)
    (x : List Bool) (hx : x.length = n) :
    ∀ k ≤ gs.length,
      let wOrig := (gs.take k).foldl origStep x
      let wNand := (compilePrefix n gs k).foldl nandStep x
      wNand[n + 1]? = some true ∧
      wNand[n + 2]? = some false ∧
      ∀ j < n + k, wNand[mapWire n j]? = wOrig[j]? := by
  intro k hk
  induction k with
  | zero =>
    have h0lt : 0 < x.length := by omega
    let x0 := x[0]'h0lt
    have hx0 : x[0]? = some x0 := List.getElem?_eq_getElem h0lt
    let w0 := nandStep x (0, 0)
    let w1 := nandStep w0 (0, n)
    let w2 := nandStep w1 (n + 1, n + 1)
    have hl0 : w0.length = n + 1 := by rw [nandStep_length, hx]
    have hl1 : w1.length = n + 2 := by rw [nandStep_length, hl0]
    have hw0_n : w0[n]? = some (!x0) := by
      have := nandStep_get_eq x (0, 0)
      rw [hx] at this
      simpa [wireVal, hx0] using this
    have hw0_0 : w0[0]? = some x0 := (nandStep_get_lt h0lt).trans hx0
    have hw1_T : w1[n + 1]? = some true := by
      have := nandStep_get_eq w0 (0, n)
      rw [hl0] at this
      have hb : !(x0 && !x0) = true := by cases x0 <;> rfl
      simpa [wireVal, hw0_0, hw0_n, hb] using this
    have hw2_F : w2[n + 2]? = some false := by
      have := nandStep_get_eq w1 (n + 1, n + 1)
      rw [hl1] at this
      simpa [wireVal, hw1_T] using this
    have hw2_T : w2[n + 1]? = some true :=
      (nandStep_get_lt (by omega : n + 1 < w1.length)).trans hw1_T
    refine ⟨hw2_T, hw2_F, fun j hj => ?_⟩
    have hjn : j < n := by omega
    have hmap : mapWire n j = j := by simp [mapWire, hjn]
    rw [hmap]
    exact foldl_nandStep_get_lt [(0, 0), (0, n), (n + 1, n + 1)] x (by omega)
  | succ k ih =>
    have hlt : k < gs.length := by omega
    obtain ⟨hT, hF, hmatch⟩ := ih (by omega)
    let wOrigK := (gs.take k).foldl origStep x
    let wNandK := (compilePrefix n gs k).foldl nandStep x
    have hlenOrigK : wOrigK.length = n + k := by
      rw [foldl_origStep_length, hx, List.length_take]
      omega
    have hlenNandK : wNandK.length = n + 3 + 5 * k := by
      rw [foldl_nandStep_length, hx, compilePrefix_length n gs k (by omega)]
      omega
    have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem hlt
    have hpref : compilePrefix n gs (k + 1) = compilePrefix n gs k ++ compileGate n k gs[k] := by
      simp only [compilePrefix, List.getElem?_eq_getElem hlt]
    have hwOrig_eq : (gs.take (k + 1)).foldl origStep x = origStep wOrigK gs[k] := by
      rw [htake, List.foldl_append]
      rfl
    have hwNand_eq : (compilePrefix n gs (k + 1)).foldl nandStep x =
        (compileGate n k gs[k]).foldl nandStep wNandK := by
      rw [hpref, List.foldl_append]
    rw [hwOrig_eq, hwNand_eq]
    have hT' : ((compileGate n k gs[k]).foldl nandStep wNandK)[n + 1]? = some true :=
      (foldl_nandStep_get_lt _ wNandK (by omega)).trans hT
    have hF' : ((compileGate n k gs[k]).foldl nandStep wNandK)[n + 2]? = some false :=
      (foldl_nandStep_get_lt _ wNandK (by omega)).trans hF
    refine ⟨hT', hF', fun j hj => ?_⟩
    by_cases hjk : j < n + k
    · have hmap_lt : mapWire n j < wNandK.length := by
        rw [hlenNandK]
        exact mapWire_lt hjk
      rw [foldl_nandStep_get_lt _ wNandK hmap_lt, origStep_get_lt (by omega)]
      exact hmatch j hjk
    · have hjeq : j = n + k := by omega
      subst hjeq
      have hmap_eq : mapWire n (n + k) = wNandK.length + 4 := by
        simp only [mapWire, hlenNandK]
        split_ifs <;> omega
      rw [hmap_eq]
      obtain ⟨ha_orig, hb_orig⟩ := hvalid k hlt
      have ha_lt_orig : gs[k].2.1 < wOrigK.length := by omega
      have hb_lt_orig : gs[k].2.2 < wOrigK.length := by omega
      let va := wOrigK[gs[k].2.1]'ha_lt_orig
      let vb := wOrigK[gs[k].2.2]'hb_lt_orig
      have hva_orig : wOrigK[gs[k].2.1]? = some va := List.getElem?_eq_getElem ha_lt_orig
      have hvb_orig : wOrigK[gs[k].2.2]? = some vb := List.getElem?_eq_getElem hb_lt_orig
      have hva_nand : wNandK[mapWire n gs[k].2.1]? = some va :=
        (hmatch gs[k].2.1 ha_orig).trans hva_orig
      have hvb_nand : wNandK[mapWire n gs[k].2.2]? = some vb :=
        (hmatch gs[k].2.2 hb_orig).trans hvb_orig
      have hblock_eq : compileGate n k gs[k] =
          compileBlock (mapWire n gs[k].2.1) (mapWire n gs[k].2.2) (n + 1) (n + 2) wNandK.length
            (gadgetRefs (gs[k].1 false false) (gs[k].1 false true)
              (gs[k].1 true false) (gs[k].1 true true)) := by
        simp only [compileGate, hlenNandK]
      rw [hblock_eq]
      have heval := compileBlock_eval
        (by rw [hlenNandK]; exact mapWire_lt ha_orig)
        (by rw [hlenNandK]; exact mapWire_lt hb_orig)
        (by omega) (by omega)
        hva_nand hvb_nand hT hF
        (gadgetRefs (gs[k].1 false false) (gs[k].1 false true)
          (gs[k].1 true false) (gs[k].1 true true))
        (gadgetRefs_valid _ _ _ _)
      rw [heval, gadgetRefs_correct]
      have htab : evalTable (gs[k].1 false false) (gs[k].1 false true)
          (gs[k].1 true false) (gs[k].1 true true) va vb = gs[k].1 va vb := by
        cases va <;> cases vb <;> rfl
      rw [htab]
      have horig_last : (origStep wOrigK gs[k])[n + k]? = some (gs[k].1 va vb) := by
        rw [← hlenOrigK]
        simp [origStep, hva_orig, hvb_orig]
      exact horig_last.symm

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3.H2 := by
  intro n c hn hvalid
  refine ⟨compileCircuit n c, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro out hout
      simp only [compileCircuit, List.mem_map] at hout
      rcases hout with ⟨w, hw, rfl⟩
      have hw_lt : w < n + c.1.length := hvalid.1 w hw
      dsimp only [compileCircuit]
      rw [compilePrefix_length n c.1 c.1.length le_rfl]
      have := mapWire_lt hw_lt
      omega
    · exact compilePrefix_valid n hn c.1 hvalid.2 c.1.length le_rfl
  · simp [compileCircuit]
  · simp only [compileCircuit]
    rw [compilePrefix_length n c.1 c.1.length le_rfl]
  · intro x hx
    obtain ⟨_, _, hmatch⟩ := compilePrefix_eval n hn c.1 hvalid.2 x hx c.1.length le_rfl
    have htake : c.1.take c.1.length = c.1 := List.take_length
    rw [htake] at hmatch
    simp only [compileCircuit, List.map_map]
    apply List.map_congr_left
    intro w hw
    have hw_lt : w < n + c.1.length := hvalid.1 w hw
    exact congrArg (fun o => o.getD false) (hmatch w hw_lt)

end OMA.Proof_R2_H3_R1_H2_R1_H2_R3_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R3.H2 :=
  OMA.Proof_R2_H3_R1_H2_R1_H2_R3_H2.h2_main
