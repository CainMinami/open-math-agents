import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H1

/-!
# Lovasz (1973) `co-NP`-Completeness Reduction `Non2Col3Hyp <=_p 3-DNF-TAUT`

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H1` (no linear-time `FinTM2` verifier
decides `3-DNF-TAUT`) to the classic Lovasz (1973) `co-NP`-complete problem of 3-Uniform Hypergraph
Non-2-Colorability (`Non2Col3Hyp`):

Given a 3-uniform hypergraph `H = (vs, E) : List Bool × List (ℕ × ℕ × ℕ)` on `n = vs.length`
vertices, for each valid hyperedge `(u, v, z) ∈ E` (`u, v, z < n`), emit two signed-unary 3-DNF
terms with ZERO auxiliary variables:
1. `x_u ∧ x_v ∧ x_z` (hyperedge monochromatic `true`)
2. `¬x_u ∧ ¬x_v ∧ ¬x_z` (hyperedge monochromatic `false`)

A boolean 2-coloring `col : List Bool` of length `n` avoids monochromatic valid hyperedges iff its
corresponding truth assignment falsifies every emitted 3-DNF term. Thus `H` is non-2-colorable iff
`enc H` is a 3-DNF tautology.

Both the exact signed-unary parser round-trip, quadratic encoding length bound
`(enc H).length ≤ 6 * (H.1.length + H.2.length + 1) ^ 2`, and full semantic equivalence
`Non2Col3Hyp H ↔ D (enc H) = true` are proved inline (`non2col_to_3dnf_spec`), cleanly isolating:
* `H1`: 3-Uniform Hypergraph Non-2-Colorability (`Non2Col3Hyp`) is not in `NP`.
* `H2`: Polynomial-time computability of the `Non2Col3Hyp -> signed-unary 3-DNF` compiler `enc`.
* `H3`: Polynomial-time verifier composition closure combining any poly-time verifier `R`, any
  poly-time compiler `enc`, and the exact witness-length check `w.length = p.eval (enc H).length + 1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H1_R1

open ComplexityTheory BitstringEncoding Turing

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private lemma flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have ha : (f a).length ≤ B := hB a (List.mem_cons_self ..)
    have ht : (t.flatMap f).length ≤ t.length * B :=
      ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    have hmul : (t.length + 1) * B = t.length * B + B := by ring
    omega

private lemma mem_flatMap_length_le {α β : Type*} {l : List α} {f : α → List β} {x : α}
    (hx : x ∈ l) : (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · have := ih ht; omega

private lemma unary_parse (k : ℕ) (rest : List Bool) :
    (List.rec none (fun b r more =>
      bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, r)) :
      List Bool → Option (ℕ × List Bool))
      (List.replicate k true ++ [false] ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, cond_true]
    exact congrArg (Option.map (fun p : ℕ × List Bool => (p.1 + 1, p.2))) ih

private lemma clause_parse (a b c : Bool × ℕ) (rest : List Bool) :
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun bit r more =>
        bif bit then more.map (fun p => (p.1 + 1, p.2)) else some (0, r))
    let lit : List Bool → Option ((Bool × ℕ) × List Bool)
      | [] => none
      | pol :: r => (unary r).map (fun q => ((pol, q.1), q.2))
    let clause : List Bool → Option (((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
      fun bits => do
        let (x, r1) ← lit bits; let (y, r2) ← lit r1; let (z, r3) ← lit r2; some ((x, y, z), r3)
    let lb := fun (pol : Bool) (k : ℕ) => pol :: List.replicate k true ++ [false]
    clause ((lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2) ++ rest) = some ((a, b, c), rest) := by
  intro unary lit clause lb
  have hlit : ∀ (l : Bool × ℕ) (r : List Bool), lit (lb l.1 l.2 ++ r) = some (l, r) := by
    intro l r
    dsimp only [lb, lit]
    rw [List.cons_append, List.cons_append]
    change Option.map (fun q => ((l.1, q.1), q.2)) (unary (List.replicate l.2 true ++ [false] ++ r)) =
      some (l, r)
    rw [show unary (List.replicate l.2 true ++ [false] ++ r) = some (l.2, r) from unary_parse l.2 r]
    rfl
  change (lit ((lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2) ++ rest)).bind (fun p1 =>
    (lit p1.2).bind (fun p2 => (lit p2.2).bind (fun p3 => some ((p1.1, p2.1, p3.1), p3.2)))) = _
  rw [List.append_assoc, List.append_assoc, hlit a, Option.bind_some,
    hlit b, Option.bind_some, hlit c, Option.bind_some]

private lemma formula_parse_and_len
    (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun bit r more =>
        bif bit then more.map (fun p => (p.1 + 1, p.2)) else some (0, r))
    let lit : List Bool → Option ((Bool × ℕ) × List Bool)
      | [] => none
      | pol :: r => (unary r).map (fun q => ((pol, q.1), q.2))
    let clause : List Bool → Option (((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
      fun bits => do
        let (x, r1) ← lit bits; let (y, r2) ← lit r1; let (z, r3) ← lit r2; some ((x, y, z), r3)
    let formula : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :=
      Nat.rec (fun bits => if bits.isEmpty then some [] else none)
        (fun _ prev bits => if bits.isEmpty then some [] else do
          let (c, rest) ← clause bits; let cs ← prev rest; some (c :: cs))
    let lb := fun (pol : Bool) (k : ℕ) => pol :: List.replicate k true ++ [false]
    let cl := fun (c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) =>
      lb c.1.1 c.1.2 ++ lb c.2.1.1 c.2.1.2 ++ lb c.2.2.1 c.2.2.2
    let bits := cs.flatMap cl
    6 * cs.length ≤ bits.length ∧
    ∀ fuel, cs.length ≤ fuel → formula fuel bits = some cs := by
  intro unary lit clause formula lb cl bits
  induction cs with
  | nil =>
    refine ⟨by simp [bits], ?_⟩
    intro fuel _
    cases fuel <;> rfl
  | cons c rest ih =>
    rcases ih with ⟨hlen_r, hform_r⟩
    have hcl_len : 6 ≤ (cl c).length := by
      simp only [cl, lb, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil]
      omega
    have hbits : (c :: rest).flatMap cl = cl c ++ rest.flatMap cl := List.flatMap_cons
    refine ⟨?_, ?_⟩
    · dsimp only [bits]
      rw [hbits, List.length_append, List.length_cons]
      omega
    · intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        dsimp only [bits]
        rw [hbits]
        have hne : (cl c ++ rest.flatMap cl).isEmpty = false := by
          simp only [cl, lb, List.cons_append, List.isEmpty_cons]
        change (if (cl c ++ rest.flatMap cl).isEmpty then some [] else
          (clause (cl c ++ rest.flatMap cl)).bind (fun q =>
            (formula f q.2).bind (fun rs => some (q.1 :: rs)))) = some (c :: rest)
        rw [hne, if_neg Bool.false_ne_true]
        have hce : clause (cl c ++ rest.flatMap cl) = some (c, rest.flatMap cl) := by
          rcases c with ⟨a, b, d⟩
          exact clause_parse a b d (rest.flatMap cl)
        rw [hce, Option.bind_some, hform_r f (by simp at hfuel; omega), Option.bind_some]

private lemma non2col_to_3dnf_spec (H : List Bool × List (ℕ × ℕ × ℕ)) :
    let Lit := Bool × ℕ
    let Clause := Lit × Lit × Lit
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b rest more =>
        bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))
    let lit : List Bool → Option (Lit × List Bool)
      | [] => none
      | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))
    let clause : List Bool → Option (Clause × List Bool) := fun bits => do
      let (a, rest) ← lit bits; let (b, rest) ← lit rest; let (c, rest) ← lit rest; some ((a, b, c), rest)
    let formula : ℕ → List Bool → Option (List Clause) :=
      Nat.rec (fun bits => if bits.isEmpty then some [] else none)
        (fun _ prev bits => if bits.isEmpty then some [] else do
          let (c, rest) ← clause bits; let cs ← prev rest; some (c :: cs))
    let D := fun (y : List Bool) =>
      @decide (∀ w : List Bool, w.length = y.length + 1 →
        (match formula y.length y with
        | none => false
        | some cs =>
          let v := fun (l : Lit) => w[l.2]?.getD false == l.1
          cs.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true) (Classical.propDecidable _)
    let lb := fun (p : Bool) (k : ℕ) => p :: List.replicate k true ++ [false]
    let cl := fun (a b c : Bool × ℕ) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
    let enc : List Bool × List (ℕ × ℕ × ℕ) → List Bool := fun H =>
      let n := H.1.length
      H.2.flatMap fun e =>
        if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
          cl (true, e.1) (true, e.2.1) (true, e.2.2) ++
          cl (false, e.1) (false, e.2.1) (false, e.2.2)
        else []
    let valid := fun (H : List Bool × List (ℕ × ℕ × ℕ)) (col : List Bool) =>
      col.length = H.1.length ∧
      ∀ e ∈ H.2, e.1 < H.1.length → e.2.1 < H.1.length → e.2.2 < H.1.length →
        ¬ (col[e.1]?.getD false = col[e.2.1]?.getD false ∧
           col[e.1]?.getD false = col[e.2.2]?.getD false)
    (enc H).length ≤ 6 * (H.1.length + H.2.length + 1) ^ 2 ∧
    ((¬ ∃ col : List Bool, valid H col) ↔ D (enc H) = true) := by
  intro Lit Clause unary lit clause formula D lb cl enc valid
  let n := H.1.length
  let clPair : Clause → List Bool := fun c => cl c.1 c.2.1 c.2.2
  let edgeClauses : (ℕ × ℕ × ℕ) → List Clause := fun e =>
    if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
      [((true, e.1), (true, e.2.1), (true, e.2.2)),
       ((false, e.1), (false, e.2.1), (false, e.2.2))]
    else []
  let cs : List Clause := H.2.flatMap edgeClauses
  have henc_eq : enc H = cs.flatMap clPair := by
    dsimp only [enc, cs]
    rw [List.flatMap_assoc]
    congr 1
    funext e
    dsimp only [edgeClauses, clPair]
    split <;> simp
  have hlen_enc : (enc H).length ≤ 6 * (H.1.length + H.2.length + 1) ^ 2 := by
    have hstep : ∀ e ∈ H.2,
        (if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
          cl (true, e.1) (true, e.2.1) (true, e.2.2) ++
          cl (false, e.1) (false, e.2.1) (false, e.2.2)
        else []).length ≤ 6 * (n + 1) := by
      intro e _
      by_cases hcond : (decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n)) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [cl, lb, List.length_append, List.length_cons, List.length_replicate,
          List.length_nil]
        omega
      · rw [if_neg hcond]
        simp
    have hfm := flatMap_length_le H.2 _ (6 * (n + 1)) hstep
    have h1 : H.2.length ≤ H.1.length + H.2.length + 1 := by omega
    have h2 : n + 1 ≤ H.1.length + H.2.length + 1 := by omega
    have hmul : H.2.length * (6 * (n + 1)) ≤ 6 * (H.1.length + H.2.length + 1) ^ 2 := by
      calc H.2.length * (6 * (n + 1)) = 6 * (H.2.length * (n + 1)) := by ring
        _ ≤ 6 * ((H.1.length + H.2.length + 1) * (H.1.length + H.2.length + 1)) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul h1 h2)
        _ = 6 * (H.1.length + H.2.length + 1) ^ 2 := by ring
    exact le_trans hfm hmul
  obtain ⟨hcs_len, hform_fn⟩ := formula_parse_and_len cs
  have hcs_len' : 6 * cs.length ≤ (cs.flatMap clPair).length := hcs_len
  have hform : formula (enc H).length (enc H) = some cs := by
    rw [henc_eq]
    exact hform_fn (cs.flatMap clPair).length (by omega)
  refine ⟨hlen_enc, ?_⟩
  rw [show D (enc H) = true ↔ ∀ w : List Bool, w.length = (enc H).length + 1 →
      (match formula (enc H).length (enc H) with
      | none => false
      | some cs' =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs'.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true from
    @decide_eq_true_iff _ (Classical.propDecidable _)]
  rw [hform]
  dsimp only
  constructor
  · intro hno2 w _hwlen
    by_contra hnot
    have hfalse : cs.any (fun c =>
        (w[c.1.2]?.getD false == c.1.1) &&
        (w[c.2.1.2]?.getD false == c.2.1.1) &&
        (w[c.2.2.2]?.getD false == c.2.2.1)) = false := Bool.eq_false_iff.mpr hnot
    apply hno2
    refine ⟨List.ofFn (fun i : Fin H.1.length => w[i.val]?.getD false), List.length_ofFn, ?_⟩
    intro e he hu hv hz hmono
    have hcond : (decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n)) = true := by
      simp [n, hu, hv, hz]
    have hc_pos : ((true, e.1), (true, e.2.1), (true, e.2.2)) ∈ cs := by
      rw [List.mem_flatMap]
      refine ⟨e, he, ?_⟩
      dsimp only [edgeClauses]
      rw [if_pos hcond]
      simp
    have hc_neg : ((false, e.1), (false, e.2.1), (false, e.2.2)) ∈ cs := by
      rw [List.mem_flatMap]
      refine ⟨e, he, ?_⟩
      dsimp only [edgeClauses]
      rw [if_pos hcond]
      simp
    have hget : ∀ k (hk : k < H.1.length),
        (List.ofFn (fun i : Fin H.1.length => w[i.val]?.getD false))[k]?.getD false =
          w[k]?.getD false := by
      intro k hk
      rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem_ofFn]
      rfl
    rw [hget e.1 hu, hget e.2.1 hv, hget e.2.2 hz] at hmono
    have hno_any : ∀ c ∈ cs,
        ((w[c.1.2]?.getD false == c.1.1) &&
         (w[c.2.1.2]?.getD false == c.2.1.1) &&
         (w[c.2.2.2]?.getD false == c.2.2.1)) = false := by
      intro c hc
      by_contra htr
      have htr' : ((w[c.1.2]?.getD false == c.1.1) &&
          (w[c.2.1.2]?.getD false == c.2.1.1) &&
          (w[c.2.2.2]?.getD false == c.2.2.1)) = true := Bool.eq_true_of_not_eq_false htr
      have : cs.any (fun c =>
          (w[c.1.2]?.getD false == c.1.1) &&
          (w[c.2.1.2]?.getD false == c.2.1.1) &&
          (w[c.2.2.2]?.getD false == c.2.2.1)) = true :=
        List.any_eq_true.mpr ⟨c, hc, htr'⟩
      rw [hfalse] at this
      cases this
    cases hb : w[e.1]?.getD false
    · have hbad := hno_any _ hc_neg
      rw [hb, ← hmono.1, ← hmono.2, hb] at hbad
      simp at hbad
    · have hbad := hno_any _ hc_pos
      rw [hb, ← hmono.1, ← hmono.2, hb] at hbad
      simp at hbad
  · intro hall ⟨col, _hcol_len, hcol_ok⟩
    let w : List Bool := List.ofFn (fun i : Fin ((enc H).length + 1) => col[i.val]?.getD false)
    have htrue := hall w List.length_ofFn
    obtain ⟨c, hc, hsat⟩ := List.any_eq_true.mp htrue
    rw [List.mem_flatMap] at hc
    obtain ⟨e, he, hce⟩ := hc
    by_cases hcond : (decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n)) = true
    · have hcond' := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
      have hfm_le :
          (cl (true, e.1) (true, e.2.1) (true, e.2.2) ++
           cl (false, e.1) (false, e.2.1) (false, e.2.2)).length ≤ (enc H).length := by
        have h := mem_flatMap_length_le (f := fun e =>
          if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
            cl (true, e.1) (true, e.2.1) (true, e.2.2) ++
            cl (false, e.1) (false, e.2.1) (false, e.2.2)
          else []) he
        simpa [enc, hcond] using h
      have hlen_cl :
          e.1 + e.2.1 + e.2.2 + 6 ≤
          (cl (true, e.1) (true, e.2.1) (true, e.2.2) ++
           cl (false, e.1) (false, e.2.1) (false, e.2.2)).length := by
        simp only [cl, lb, List.length_append, List.length_cons, List.length_replicate,
          List.length_nil]
        omega
      have hu_lt : e.1 < (enc H).length + 1 := by omega
      have hv_lt : e.2.1 < (enc H).length + 1 := by omega
      have hz_lt : e.2.2 < (enc H).length + 1 := by omega
      have hw_get : ∀ k (hk : k < (enc H).length + 1), w[k]?.getD false = col[k]?.getD false := by
        intro k hk
        rw [List.getElem?_eq_getElem (by simp [w, hk])]
        dsimp only [w]
        rw [List.getElem_ofFn]
        rfl
      dsimp only [edgeClauses] at hce
      rw [if_pos hcond] at hce
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        rw [hw_get e.1 hu_lt, hw_get e.2.1 hv_lt, hw_get e.2.2 hz_lt] at hsat
        exact hcol_ok e he hcond'.1.1 hcond'.1.2 hcond'.2
          ⟨hsat.1.1.trans hsat.1.2.symm, hsat.1.1.trans hsat.2.symm⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        rw [hw_get e.1 hu_lt, hw_get e.2.1 hv_lt, hw_get e.2.2 hz_lt] at hsat
        exact hcol_ok e he hcond'.1.1 hcond'.1.2 hcond'.2
          ⟨hsat.1.1.trans hsat.1.2.symm, hsat.1.1.trans hsat.2.symm⟩
    · dsimp only [edgeClauses] at hce
      rw [if_neg hcond] at hce
      cases hce

/-- 3-Uniform Hypergraph Non-2-Colorability (`Non2Col3Hyp`) is not in `NP`: no polynomial `q`
and polynomial-time verifier `R'` accept non-2-colorable 3-uniform hypergraphs
`H : List Bool × List (ℕ × ℕ × ℕ)` with witnesses of length at most
`q.eval (H.1.length + H.2.length)`. -/
def H1 : Prop :=
  let valid := fun (H : List Bool × List (ℕ × ℕ × ℕ)) (col : List Bool) =>
    col.length = H.1.length ∧
    ∀ e ∈ H.2, e.1 < H.1.length → e.2.1 < H.1.length → e.2.2 < H.1.length →
      ¬ (col[e.1]?.getD false = col[e.2.1]?.getD false ∧
         col[e.1]?.getD false = col[e.2.2]?.getD false)
  ¬ ∃ (q : Polynomial ℕ) (R' : ((List Bool × List (ℕ × ℕ × ℕ)) × List Bool) → Bool),
    IsPolyTime R' ∧
    ∀ H : List Bool × List (ℕ × ℕ × ℕ),
      (¬ ∃ col : List Bool, valid H col) ↔
      ∃ w : List Bool, w.length ≤ q.eval (H.1.length + H.2.length) ∧ R' (H, w) = true

/-- Polynomial-time computability of the `Non2Col3Hyp -> signed-unary 3-DNF` compiler. -/
def H2 : Prop :=
  let lb := fun (p : Bool) (k : ℕ) => p :: List.replicate k true ++ [false]
  let cl := fun (a b c : Bool × ℕ) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
  IsPolyTime (fun H : List Bool × List (ℕ × ℕ × ℕ) =>
    let n := H.1.length
    H.2.flatMap fun e =>
      if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
        cl (true, e.1) (true, e.2.1) (true, e.2.2) ++
        cl (false, e.1) (false, e.2.1) (false, e.2.2)
      else [])

/-- Polynomial-time verifier composition closure: combining any polynomial-time verifier `R`,
any polynomial-time hypergraph-to-3DNF compiler `enc`, and an exact witness-length check
`w.length = p.eval (enc H).length + 1` yields a polynomial-time verifier. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool)
    (enc : (List Bool × List (ℕ × ℕ × ℕ)) → List Bool),
    IsPolyTime R → IsPolyTime enc →
    IsPolyTime (fun x : (List Bool × List (ℕ × ℕ × ℕ)) × List Bool =>
      decide (x.2.length = p.eval (enc x.1).length + 1) && R (enc x.1, x.2))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨p, R, c, _hdeg, hspec⟩
  let lb := fun (pol : Bool) (k : ℕ) => pol :: List.replicate k true ++ [false]
  let cl := fun (a b c : Bool × ℕ) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
  let enc : (List Bool × List (ℕ × ℕ × ℕ)) → List Bool := fun H =>
    let n := H.1.length
    H.2.flatMap fun e =>
      if decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) then
        cl (true, e.1) (true, e.2.1) (true, e.2.2) ++
        cl (false, e.1) (false, e.2.1) (false, e.2.2)
      else []
  apply h1
  refine ⟨p.comp (Polynomial.C 6 * (Polynomial.X + 1) ^ 2) + 1,
    fun x => decide (x.2.length = p.eval (enc x.1).length + 1) && R (enc x.1, x.2),
    h3 p R enc ⟨c⟩ h2, fun H => ?_⟩
  obtain ⟨hlen, hiff⟩ := non2col_to_3dnf_spec H
  have hq : p.eval (enc H).length + 1 ≤
      (p.comp (Polynomial.C 6 * (Polynomial.X + 1) ^ 2) + 1).eval (H.1.length + H.2.length) := by
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add_right (poly_eval_mono p hlen) 1
  have hsp := hspec (enc H)
  refine hiff.trans (hsp.trans ⟨?_, ?_⟩)
  · rintro ⟨w, hwlen, hRw⟩
    exact ⟨w, hwlen ▸ hq, by simp [hwlen, hRw]⟩
  · rintro ⟨w, _hwle, hR'⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR'
    exact ⟨w, hR'.1, hR'.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H1_R1
