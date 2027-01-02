import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2

/-!
Classic Karp / Cook–Reckhow `co-NP`-completeness reduction `co-3-COL ≤_p 3-DNF-TAUT` for
`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2`:
given an undirected graph `G : List (List Bool)` on `n = G.length` vertices, allocate three boolean
variables `3 * v`, `3 * v + 1`, `3 * v + 2` per vertex `v < n` and emit a signed-unary 3-DNF
formula `enc G : List Bool` consisting of:
* vertex terms `¬x_{3v} ∧ ¬x_{3v+1} ∧ ¬x_{3v+2}` (vertex `v` has no color), and
* edge terms `x_{3u+c} ∧ x_{3v+c} ∧ x_{3v+c}` (`c ∈ {0, 1, 2}`) for adjacent `u < v`
  (endpoints share color `c`).

Both the signed-unary parser round-trip (`formula (enc G).length (enc G) = some cs`), the cubic
encoding length bound `(enc G).length ≤ 64 * (G.length + 1) ^ 3`, and the exact semantic
equivalence `Non3Col G ↔ D (enc G) = true` are proved inline (`co3col_to_3dnf_spec`), cleanly
splitting into:
* `H1`: Graph Non-3-Colorability (`co-3-COL`) is not in `NP`.
* `H2`: Polynomial-time computability of the `co-3-COL → signed-unary 3-DNF` compiler `enc`.
* `H3`: Polynomial-time verifier composition closure combining any poly-time verifier `R`, any
  poly-time compiler `enc`, and the exact witness-length check `w.length = p.eval (enc G).length + 1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1

open ComplexityTheory BitstringEncoding Turing

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private lemma unary_encode (k : ℕ) (rest : List Bool) :
    (List.rec none (fun b r more =>
      bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, r)) :
      List Bool → Option (ℕ × List Bool))
      (List.replicate k true ++ [false] ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, cond_true]
    exact congrArg (Option.map (fun p : ℕ × List Bool => (p.1 + 1, p.2))) ih

private lemma clause_encode (a b c : Bool × ℕ) (rest : List Bool) :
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
    rw [show unary (List.replicate l.2 true ++ [false] ++ r) = some (l.2, r) from unary_encode l.2 r]
    rfl
  change (lit ((lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2) ++ rest)).bind (fun p1 =>
    (lit p1.2).bind (fun p2 => (lit p2.2).bind (fun p3 => some ((p1.1, p2.1, p3.1), p3.2)))) = _
  rw [List.append_assoc, List.append_assoc, hlit a, Option.bind_some,
    hlit b, Option.bind_some, hlit c, Option.bind_some]

private lemma formula_encode_and_len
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
          exact clause_encode a b d (rest.flatMap cl)
        rw [hce, Option.bind_some, hform_r f (by simp at hfuel; omega), Option.bind_some]

private lemma flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := hB a List.mem_cons_self
    have ht := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    nlinarith

private lemma co3col_to_3dnf_spec (G : List (List Bool)) :
    let Lit := Bool × ℕ
    let Clause := Lit × Lit × Lit
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b rest more => bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))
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
    let cl := fun (a b c : Lit) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
    let n := G.length
    let adj := fun (u v : ℕ) => (G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false
    let encG : List Bool :=
      ((List.range n).flatMap fun v => cl (false, 3 * v) (false, 3 * v + 1) (false, 3 * v + 2)) ++
      ((List.range n).flatMap fun u => (List.range n).flatMap fun v =>
        if decide (u < v) && adj u v then
          cl (true, 3 * u) (true, 3 * v) (true, 3 * v) ++
          cl (true, 3 * u + 1) (true, 3 * v + 1) (true, 3 * v + 1) ++
          cl (true, 3 * u + 2) (true, 3 * v + 2) (true, 3 * v + 2)
        else [])
    let valid := fun (col : List ℕ) =>
      col.length = n ∧
      (∀ u < n, col[u]?.getD 3 < 3) ∧
      (∀ u v, u < v → v < n → adj u v = true → col[u]?.getD 3 ≠ col[v]?.getD 3)
    encG.length ≤ 64 * (n + 1) ^ 3 ∧
    ((¬ ∃ col : List ℕ, valid col) ↔ D encG = true) := by
  intro Lit Clause unary lit clause formula D lb cl n adj encG valid
  let vClauses : List Clause :=
    (List.range n).map fun v => ((false, 3 * v), (false, 3 * v + 1), (false, 3 * v + 2))
  let eClauses : List Clause :=
    (List.range n).flatMap fun u => (List.range n).flatMap fun v =>
      if decide (u < v) && adj u v then
        [((true, 3 * u), (true, 3 * v), (true, 3 * v)),
         ((true, 3 * u + 1), (true, 3 * v + 1), (true, 3 * v + 1)),
         ((true, 3 * u + 2), (true, 3 * v + 2), (true, 3 * v + 2))]
      else []
  let cs : List Clause := vClauses ++ eClauses
  let clC : Clause → List Bool := fun c => cl c.1 c.2.1 c.2.2
  have henc_eq : encG = cs.flatMap clC := by
    dsimp only [encG, cs, vClauses, eClauses]
    rw [List.flatMap_append, List.flatMap_map]
    congr 1
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro u _
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro v _
    split_ifs <;> simp [clC]
  obtain ⟨h6len, hform_gen⟩ := formula_encode_and_len cs
  change 6 * cs.length ≤ (cs.flatMap clC).length at h6len
  have hlen_ge : 6 * n ≤ encG.length := by
    rw [henc_eq]
    have hv : n ≤ cs.length := by simp [cs, vClauses]
    omega
  have hform : formula encG.length encG = some cs := by
    rw [henc_eq]
    exact hform_gen (cs.flatMap clC).length (by omega)
  have hlen_ub : encG.length ≤ 64 * (n + 1) ^ 3 := by
    rw [henc_eq]
    have hcl_bd : ∀ c ∈ cs, (clC c).length ≤ 9 * n + 6 := by
      intro c hc
      have hidx : c.1.2 ≤ 3 * n ∧ c.2.1.2 ≤ 3 * n ∧ c.2.2.2 ≤ 3 * n := by
        rcases List.mem_append.mp hc with hv | he
        · rcases List.mem_map.mp hv with ⟨v, hvr, rfl⟩
          have hvn : v < n := List.mem_range.mp hvr
          dsimp only; omega
        · rcases List.mem_flatMap.mp he with ⟨u, hu, he1⟩
          rcases List.mem_flatMap.mp he1 with ⟨v, hv, he2⟩
          have hun : u < n := List.mem_range.mp hu
          have hvn : v < n := List.mem_range.mp hv
          split_ifs at he2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
            rcases he2 with rfl | rfl | rfl <;> dsimp only <;> omega
          · exact False.elim (List.not_mem_nil he2)
      simp only [clC, cl, lb, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil]
      omega
    have he_len : eClauses.length ≤ 3 * n * n := by
      have h1 : eClauses.length ≤ (List.range n).length * (3 * n) := by
        apply flatMap_length_le
        intro u _
        have h2 : ((List.range n).flatMap fun v =>
            if decide (u < v) && adj u v then
              [((true, 3 * u), (true, 3 * v), (true, 3 * v)),
               ((true, 3 * u + 1), (true, 3 * v + 1), (true, 3 * v + 1)),
               ((true, 3 * u + 2), (true, 3 * v + 2), (true, 3 * v + 2))]
            else []).length ≤ (List.range n).length * 3 := by
          apply flatMap_length_le
          intro v _
          split_ifs <;> simp
        rw [List.length_range] at h2
        omega
      rw [List.length_range] at h1
      nlinarith
    have hcs_len : cs.length ≤ n + 3 * n * n := by
      simp only [cs, List.length_append, vClauses, List.length_map, List.length_range]
      omega
    have hflat := flatMap_length_le cs clC (9 * n + 6) hcl_bd
    nlinarith
  refine ⟨hlen_ub, ?_⟩
  rw [show D encG = true ↔ ∀ w : List Bool, w.length = encG.length + 1 →
      (match formula encG.length encG with
      | none => false
      | some cs' =>
        let v := fun (l : Lit) => w[l.2]?.getD false == l.1
        cs'.any (fun c => v c.1 && v c.2.1 && v c.2.2)) = true from
    @decide_eq_true_iff _ (Classical.propDecidable _)]
  rw [hform]
  dsimp only
  constructor
  · intro hnon3 w hwlen
    by_contra hnot
    have hany_false : cs.any (fun c =>
        (w[c.1.2]?.getD false == c.1.1) &&
        (w[c.2.1.2]?.getD false == c.2.1.1) &&
        (w[c.2.2.2]?.getD false == c.2.2.1)) = false := by
      cases h : cs.any (fun c =>
          (w[c.1.2]?.getD false == c.1.1) &&
          (w[c.2.1.2]?.getD false == c.2.1.1) &&
          (w[c.2.2.2]?.getD false == c.2.2.1))
      · rfl
      · exact absurd h hnot
    have hclause_false : ∀ c ∈ cs,
        ((w[c.1.2]?.getD false == c.1.1) &&
         (w[c.2.1.2]?.getD false == c.2.1.1) &&
         (w[c.2.2.2]?.getD false == c.2.2.1)) = false :=
      fun c hc => Bool.eq_false_iff.mpr (List.any_eq_false.mp hany_false c hc)
    let col : List ℕ := (List.range n).map fun v =>
      if w[3 * v]?.getD false then 0
      else if w[3 * v + 1]?.getD false then 1
      else 2
    have hcol_get : ∀ v < n, col[v]?.getD 3 =
        (if w[3 * v]?.getD false then 0
         else if w[3 * v + 1]?.getD false then 1
         else 2) := by
      intro v hv
      simp [col, List.getElem?_range hv]
    have hcol_lt : ∀ v < n, col[v]?.getD 3 < 3 := by
      intro v hv
      rw [hcol_get v hv]
      split_ifs <;> omega
    have hcol_true : ∀ v < n, w[3 * v + col[v]?.getD 3]?.getD false = true := by
      intro v hv
      have hmem : ((false, 3 * v), (false, 3 * v + 1), (false, 3 * v + 2)) ∈ cs :=
        List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
      have hf := hclause_false _ hmem
      rw [hcol_get v hv]
      cases h0 : w[3 * v]?.getD false
      · cases h1 : w[3 * v + 1]?.getD false
        · cases h2 : w[3 * v + 2]?.getD false
          · simp [h0, h1, h2] at hf
          · simp [h2]
        · simp [h1]
      · simp [h0]
    apply hnon3
    refine ⟨col, by simp [col], hcol_lt, ?_⟩
    intro u v huv hv hadjG heq
    have hu : u < n := by omega
    set k := col[u]?.getD 3
    have hk_lt : k < 3 := hcol_lt u hu
    have hwu : w[3 * u + k]?.getD false = true := hcol_true u hu
    have hwv : w[3 * v + k]?.getD false = true := by
      have ht := hcol_true v hv
      rwa [← heq] at ht
    have hmem_e : ((true, 3 * u + k), (true, 3 * v + k), (true, 3 * v + k)) ∈ eClauses := by
      refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu,
        List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩⟩
      have hcond : (decide (u < v) && adj u v) = true := by simp [huv, hadjG]
      rw [if_pos hcond]
      interval_cases k <;> simp
    have hf := hclause_false _ (List.mem_append_right _ hmem_e)
    simp [hwu, hwv] at hf
  · intro hall
    rintro ⟨col, _hlen, hlt, hprop⟩
    let w : List Bool := (List.range (encG.length + 1)).map fun i =>
      decide (i < 3 * n ∧ col[i / 3]?.getD 3 = i % 3)
    have hw_len : w.length = encG.length + 1 := by simp [w]
    have hw_get : ∀ v < n, ∀ k < 3,
        w[3 * v + k]?.getD false = decide (col[v]?.getD 3 = k) := by
      intro v hv k hk
      have hi : 3 * v + k < encG.length + 1 := by omega
      have hi3 : 3 * v + k < 3 * n := by omega
      have hdiv : (3 * v + k) / 3 = v := by omega
      have hmod : (3 * v + k) % 3 = k := by omega
      simp [w, List.getElem?_range hi, hi3, hdiv, hmod]
    have htrue := hall w hw_len
    rcases List.any_eq_true.mp htrue with ⟨c, hc, hsat⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hsat
    rcases hsat with ⟨⟨h1, h2⟩, h3⟩
    rcases List.mem_append.mp hc with hv | he
    · rcases List.mem_map.mp hv with ⟨v, hvr, rfl⟩
      have hvn : v < n := List.mem_range.mp hvr
      have hcv : col[v]?.getD 3 < 3 := hlt v hvn
      dsimp only at h1 h2 h3
      rw [show 3 * v = 3 * v + 0 from rfl, hw_get v hvn 0 (by omega)] at h1
      rw [hw_get v hvn 1 (by omega)] at h2
      rw [hw_get v hvn 2 (by omega)] at h3
      generalize col[v]?.getD 3 = k at hcv h1 h2 h3
      interval_cases k <;> simp at h1 h2 h3
    · rcases List.mem_flatMap.mp he with ⟨u, hur, he1⟩
      rcases List.mem_flatMap.mp he1 with ⟨v, hvr, he2⟩
      have hun : u < n := List.mem_range.mp hur
      have hvn : v < n := List.mem_range.mp hvr
      by_cases hcond : (decide (u < v) && adj u v) = true
      · rw [if_pos hcond] at he2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hne : col[u]?.getD 3 ≠ col[v]?.getD 3 := hprop u v hcond.1 hvn hcond.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
        rcases he2 with rfl | rfl | rfl
        · dsimp only at h1 h2
          rw [show 3 * u = 3 * u + 0 from rfl, hw_get u hun 0 (by omega)] at h1
          rw [show 3 * v = 3 * v + 0 from rfl, hw_get v hvn 0 (by omega)] at h2
          simp only [decide_eq_true_eq] at h1 h2
          exact hne (h1.trans h2.symm)
        · dsimp only at h1 h2
          rw [hw_get u hun 1 (by omega)] at h1
          rw [hw_get v hvn 1 (by omega)] at h2
          simp only [decide_eq_true_eq] at h1 h2
          exact hne (h1.trans h2.symm)
        · dsimp only at h1 h2
          rw [hw_get u hun 2 (by omega)] at h1
          rw [hw_get v hvn 2 (by omega)] at h2
          simp only [decide_eq_true_eq] at h1 h2
          exact hne (h1.trans h2.symm)
      · rw [if_neg hcond] at he2
        exact False.elim (List.not_mem_nil he2)

/-- Graph Non-3-Colorability (`co-3-COL`) is not in `NP`: no polynomial `q` and polynomial-time
verifier `R'` accept non-3-colorable graphs `G : List (List Bool)` with witnesses of length at
most `q.eval G.length`. -/
def H1 : Prop :=
  let valid := fun (G : List (List Bool)) (col : List ℕ) =>
    col.length = G.length ∧
    (∀ u < G.length, col[u]?.getD 3 < 3) ∧
    (∀ u v, u < v → v < G.length →
      ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true →
      col[u]?.getD 3 ≠ col[v]?.getD 3)
  ¬ ∃ (q : Polynomial ℕ) (R' : (List (List Bool) × List Bool) → Bool),
    IsPolyTime R' ∧
    ∀ G : List (List Bool),
      (¬ ∃ col : List ℕ, valid G col) ↔
      ∃ w : List Bool, w.length ≤ q.eval G.length ∧ R' (G, w) = true

/-- Polynomial-time computability of the `co-3-COL → signed-unary 3-DNF` compiler. -/
def H2 : Prop :=
  let lb := fun (p : Bool) (k : ℕ) => p :: List.replicate k true ++ [false]
  let cl := fun (a b c : Bool × ℕ) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
  IsPolyTime (fun G : List (List Bool) =>
    let n := G.length
    ((List.range n).flatMap fun v => cl (false, 3 * v) (false, 3 * v + 1) (false, 3 * v + 2)) ++
    ((List.range n).flatMap fun u => (List.range n).flatMap fun v =>
      if decide (u < v) && ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) then
        cl (true, 3 * u) (true, 3 * v) (true, 3 * v) ++
        cl (true, 3 * u + 1) (true, 3 * v + 1) (true, 3 * v + 1) ++
        cl (true, 3 * u + 2) (true, 3 * v + 2) (true, 3 * v + 2)
      else []))

/-- Polynomial-time verifier composition closure: combining any polynomial-time verifier `R`,
any polynomial-time graph-to-3DNF compiler `enc`, and an exact witness-length check
`w.length = p.eval (enc G).length + 1` yields a polynomial-time verifier. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool) (enc : List (List Bool) → List Bool),
    IsPolyTime R → IsPolyTime enc →
    IsPolyTime (fun x : List (List Bool) × List Bool =>
      decide (x.2.length = p.eval (enc x.1).length + 1) && R (enc x.1, x.2))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨p, R, c, _hdeg, hspec⟩
  let lb := fun (pol : Bool) (k : ℕ) => pol :: List.replicate k true ++ [false]
  let cl := fun (a b c : Bool × ℕ) => lb a.1 a.2 ++ lb b.1 b.2 ++ lb c.1 c.2
  let enc : List (List Bool) → List Bool := fun G =>
    let n := G.length
    ((List.range n).flatMap fun v => cl (false, 3 * v) (false, 3 * v + 1) (false, 3 * v + 2)) ++
    ((List.range n).flatMap fun u => (List.range n).flatMap fun v =>
      if decide (u < v) && ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) then
        cl (true, 3 * u) (true, 3 * v) (true, 3 * v) ++
        cl (true, 3 * u + 1) (true, 3 * v + 1) (true, 3 * v + 1) ++
        cl (true, 3 * u + 2) (true, 3 * v + 2) (true, 3 * v + 2)
      else [])
  apply h1
  refine ⟨p.comp (Polynomial.C 64 * (Polynomial.X + 1) ^ 3) + 1,
    fun x => decide (x.2.length = p.eval (enc x.1).length + 1) && R (enc x.1, x.2),
    h3 p R enc ⟨c⟩ h2, fun G => ?_⟩
  obtain ⟨hlen, hiff⟩ := co3col_to_3dnf_spec G
  have hq : p.eval (enc G).length + 1 ≤
      (p.comp (Polynomial.C 64 * (Polynomial.X + 1) ^ 3) + 1).eval G.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add_right (poly_eval_mono p hlen) 1
  have hsp := hspec (enc G)
  refine hiff.trans (hsp.trans ⟨?_, ?_⟩)
  · rintro ⟨w, hwlen, hRw⟩
    exact ⟨w, hwlen ▸ hq, by simp [hwlen, hRw]⟩
  · rintro ⟨w, _hwle, hR'⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR'
    exact ⟨w, hR'.1, hR'.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1
