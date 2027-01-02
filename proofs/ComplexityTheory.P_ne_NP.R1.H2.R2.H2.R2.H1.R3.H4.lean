import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3
-- Credit: @Zauberio

/-!
# Completeness and Soundness of Positive 1-in-3-SAT → Signed-Unary 3-SAT Encoding (`R1.H2.R2.H2.R2.H1.R3.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3.H4`:
1. Exact parser round-trip: `fm fuel (encClauses cs) = some cs` whenever `cs.length ≤ fuel`,
   and `cs.length ≤ (encClauses cs).length` so `fuel = (encClauses cs).length` always suffices.
2. Variable-index bound: every variable index appearing in `oneInThreeClauses F` is strictly
   less than `(encClauses (oneInThreeClauses F)).length + 1`.
3. Completeness: any valid 1-in-3 assignment `a` induces a length-normalized satisfying 3-SAT
   assignment `w` of length `(enc F).length + 1`.
4. Soundness: any satisfying 3-SAT assignment `w` of length `(enc F).length + 1` satisfies
   all four clauses for every triple in `F`, hence assigns `true` to exactly one variable in
   each triple.
-/

namespace OMA.Proof_R1_H2_R2_H2_R2_H1_R3_H4

private abbrev Lit := Bool × ℕ
private abbrev Clause := Lit × Lit × Lit
private abbrev Triple := List Bool × List Bool × List Bool

private def unaryP : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more =>
    bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def encLit (l : Lit) : List Bool := l.1 :: List.replicate l.2 true ++ [false]
private def encClause (c : Clause) : List Bool := encLit c.1 ++ encLit c.2.1 ++ encLit c.2.2
private def encClauses (cs : List Clause) : List Bool := cs.flatMap encClause

private lemma unaryP_enc (k : ℕ) (rest : List Bool) :
    unaryP (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (unaryP (List.replicate k true ++ false :: rest)).map (fun p => (p.1 + 1, p.2)) = _
    rw [ih]
    rfl

private lemma encClause_nonempty (c : Clause) : (encClause c).isEmpty = false := by
  rcases c with ⟨⟨p, k⟩, _, _⟩
  simp [encClause, encLit]

private lemma encClause_length_ge (c : Clause) : 6 ≤ (encClause c).length := by
  rcases c with ⟨⟨p1, k1⟩, ⟨p2, k2⟩, ⟨p3, k3⟩⟩
  simp [encClause, encLit]
  omega

private lemma encClauses_length_ge (cs : List Clause) : cs.length ≤ (encClauses cs).length := by
  induction cs with
  | nil => simp [encClauses]
  | cons c cs ih =>
    simp only [encClauses, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hc := encClause_length_ge c
    omega

private lemma opt_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

private lemma fm_encClauses
    (lt' : List Bool → Option (Lit × List Bool))
    (hlt' : ∀ (p : Bool) (r : List Bool), lt' (p :: r) = (unaryP r).map (fun a => ((p, a.1), a.2)))
    (cs : List Clause) :
    ∀ fuel : ℕ, cs.length ≤ fuel →
      Nat.rec (motive := fun _ => List Bool → Option (List Clause))
        (fun bs => if bs.isEmpty then some [] else none)
        (fun _ prev bs => if bs.isEmpty then some [] else do
          let (c, r) ← (do
            let (a, r1) ← lt' bs
            let (b, r2) ← lt' r1
            let (c, r3) ← lt' r2
            some ((a, b, c), r3))
          let cs ← prev r
          some (c :: cs))
        fuel (encClauses cs) = some cs := by
  have hlt_enc : ∀ (l : Lit) (rest : List Bool), lt' (encLit l ++ rest) = some (l, rest) := by
    rintro ⟨p, k⟩ rest
    simp only [encLit, List.cons_append, List.append_assoc]
    rw [hlt', unaryP_enc]
    rfl
  induction cs with
  | nil =>
    intro fuel _
    cases fuel <;> rfl
  | cons c cs ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hne : (encClause c ++ encClauses cs).isEmpty = false := by
        cases h : encClause c with
        | nil =>
          have := encClause_nonempty c
          rw [h] at this
          simp at this
        | cons b bs => rfl
      change (if (encClause c ++ encClauses cs).isEmpty then some [] else do
        let (c', r) ← (do
          let (a, r1) ← lt' (encClause c ++ encClauses cs)
          let (b, r2) ← lt' r1
          let (c3, r3) ← lt' r2
          some ((a, b, c3), r3))
        let cs' ← Nat.rec (motive := fun _ => List Bool → Option (List Clause))
          (fun bs => if bs.isEmpty then some [] else none)
          (fun _ prev bs => if bs.isEmpty then some [] else do
            let (c, r) ← (do
              let (a, r1) ← lt' bs
              let (b, r2) ← lt' r1
              let (c, r3) ← lt' r2
              some ((a, b, c), r3))
            let cs ← prev r
            some (c :: cs))
          fuel r
        some (c' :: cs')) = some (c :: cs)
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases c with ⟨a, b, c3⟩
      change ((do
        let (a', r1) ← lt' ((encLit a ++ encLit b ++ encLit c3) ++ encClauses cs)
        let (b', r2) ← lt' r1
        let (c3', r3) ← lt' r2
        some ((a', b', c3'), r3)) >>= fun p => _) = some (((a, b, c3)) :: cs)
      rw [List.append_assoc, List.append_assoc, hlt_enc, opt_bind_some]; dsimp only
      rw [hlt_enc, opt_bind_some]; dsimp only
      rw [hlt_enc, opt_bind_some]; dsimp only
      rw [opt_bind_some]; dsimp only
      rw [ih fuel (by simpa using hfuel), opt_bind_some]

private def tripleClauses (c : Triple) : List Clause :=
  [ ((true, c.1.length), (true, c.2.1.length), (true, c.2.2.length)),
    ((false, c.1.length), (false, c.2.1.length), (false, c.2.1.length)),
    ((false, c.1.length), (false, c.2.2.length), (false, c.2.2.length)),
    ((false, c.2.1.length), (false, c.2.2.length), (false, c.2.2.length)) ]

private def oneInThreeClauses (F : List Triple) : List Clause :=
  F.flatMap tripleClauses

private lemma flatMap_flatMap_eq {α β γ : Type} (f : α → List β) (g : β → List γ) (l : List α) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma encClauses_oneInThreeClauses (F : List Triple) :
    encClauses (oneInThreeClauses F) =
      let lb := fun (p : Bool) (u : List Bool) => p :: u.map (fun _ => true) ++ [false]
      F.flatMap fun c =>
        (lb true c.1 ++ lb true c.2.1 ++ lb true c.2.2) ++
        (lb false c.1 ++ lb false c.2.1 ++ lb false c.2.1) ++
        (lb false c.1 ++ lb false c.2.2 ++ lb false c.2.2) ++
        (lb false c.2.1 ++ lb false c.2.2 ++ lb false c.2.2) := by
  dsimp only [encClauses, oneInThreeClauses]
  rw [flatMap_flatMap_eq]
  apply List.flatMap_congr
  intro c _
  simp [tripleClauses, encClause, encLit, List.append_assoc]

private lemma length_encClauses_ge_of_mem {cs : List Clause} {c : Clause} (hc : c ∈ cs) :
    (encClause c).length ≤ (encClauses cs).length := by
  induction cs with
  | nil => cases hc
  | cons a t ih =>
    simp only [encClauses, List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hc with rfl | ht
    · omega
    · have := ih ht
      change (encClause c).length ≤ (encClause a).length + (encClauses t).length
      omega

private lemma oneInThreeClauses_var_lt (F : List Triple) {c : Clause}
    (hc : c ∈ oneInThreeClauses F) :
    c.1.2 < (encClauses (oneInThreeClauses F)).length + 1 ∧
    c.2.1.2 < (encClauses (oneInThreeClauses F)).length + 1 ∧
    c.2.2.2 < (encClauses (oneInThreeClauses F)).length + 1 := by
  have hlen_c := length_encClauses_ge_of_mem hc
  rcases c with ⟨⟨p1, k1⟩, ⟨p2, k2⟩, ⟨p3, k3⟩⟩
  have hcl : (encClause ((p1, k1), (p2, k2), (p3, k3))).length = k1 + k2 + k3 + 6 := by
    simp [encClause, encLit]
    omega
  dsimp only
  omega

private lemma oneInThree_iff_clauses (b1 b2 b3 : Bool) :
    ((b1 = true ∧ b2 = false ∧ b3 = false) ∨
     (b1 = false ∧ b2 = true ∧ b3 = false) ∨
     (b1 = false ∧ b2 = false ∧ b3 = true)) ↔
    (((b1 == true) || (b2 == true) || (b3 == true)) = true ∧
     ((b1 == false) || (b2 == false) || (b2 == false)) = true ∧
     ((b1 == false) || (b3 == false) || (b3 == false)) = true ∧
     ((b2 == false) || (b3 == false) || (b3 == false)) = true) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3.H4 := by
  intro F
  let cs := oneInThreeClauses F
  let x := encClauses cs
  have hx_eq := encClauses_oneInThreeClauses F
  constructor
  · -- Completeness
    rintro ⟨a, ha⟩
    let w : List Bool := List.ofFn fun i : Fin (x.length + 1) => a[i.val]?.getD false
    have hw_len : w.length = x.length + 1 := List.length_ofFn
    refine ⟨w, ?_, ?_⟩
    · dsimp only
      rw [← hx_eq]
      exact hw_len
    · dsimp only
      rw [← hx_eq]
      clear hx_eq
      rw [fm_encClauses _ (fun _ _ => rfl) cs x.length (encClauses_length_ge cs)]
      have hw_len' : w.length = (encClauses (oneInThreeClauses F)).length + 1 := hw_len
      simp only [hw_len', decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      have hw_get : ∀ k : ℕ, k < x.length + 1 → w[k]?.getD false = a[k]?.getD false := by
        intro k hk
        have hk' : k < w.length := by omega
        rw [List.getElem?_eq_getElem hk']
        simp only [Option.getD_some, w, List.getElem_ofFn]
      constructor
      · intro c hc
        obtain ⟨h1, h2, h3⟩ := oneInThreeClauses_var_lt F hc
        simp [h1, h2, h3]
      · intro c hc
        obtain ⟨h1, h2, h3⟩ := oneInThreeClauses_var_lt F hc
        simp only [cs, oneInThreeClauses, List.mem_flatMap] at hc
        rcases hc with ⟨tr, htr, hmem⟩
        obtain ⟨_, _, _, h13⟩ := ha tr htr
        have ⟨hc1, hc2, hc3, hc4⟩ := (oneInThree_iff_clauses _ _ _).mp h13
        simp only [tripleClauses, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · dsimp only at h1 h2 h3 ⊢
          rw [hw_get _ h1, hw_get _ h2, hw_get _ h3]
          exact hc1
        · dsimp only at h1 h2 ⊢
          rw [hw_get _ h1, hw_get _ h2]
          exact hc2
        · dsimp only at h1 h2 ⊢
          rw [hw_get _ h1, hw_get _ h2]
          exact hc3
        · dsimp only at h1 h2 ⊢
          rw [hw_get _ h1, hw_get _ h2]
          exact hc4
  · -- Soundness
    intro w hw_len hwR
    dsimp only at hw_len hwR ⊢
    rw [← hx_eq] at hw_len hwR
    clear hx_eq
    rw [fm_encClauses _ (fun _ _ => rfl) cs x.length (encClauses_length_ge cs)] at hwR
    simp only [hw_len, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true] at hwR
    obtain ⟨hbnd, hsat⟩ := hwR
    intro tr htr
    have hmem1 : ((true, tr.1.length), (true, tr.2.1.length), (true, tr.2.2.length)) ∈ cs := by
      simp only [cs, oneInThreeClauses, List.mem_flatMap]
      exact ⟨tr, htr, by simp [tripleClauses]⟩
    have hmem2 : ((false, tr.1.length), (false, tr.2.1.length), (false, tr.2.1.length)) ∈ cs := by
      simp only [cs, oneInThreeClauses, List.mem_flatMap]
      exact ⟨tr, htr, by simp [tripleClauses]⟩
    have hmem3 : ((false, tr.1.length), (false, tr.2.2.length), (false, tr.2.2.length)) ∈ cs := by
      simp only [cs, oneInThreeClauses, List.mem_flatMap]
      exact ⟨tr, htr, by simp [tripleClauses]⟩
    have hmem4 : ((false, tr.2.1.length), (false, tr.2.2.length), (false, tr.2.2.length)) ∈ cs := by
      simp only [cs, oneInThreeClauses, List.mem_flatMap]
      exact ⟨tr, htr, by simp [tripleClauses]⟩
    have hb := hbnd _ hmem1
    simp only [decide_eq_true_eq] at hb
    have h1 := hsat _ hmem1
    have h2 := hsat _ hmem2
    have h3 := hsat _ hmem3
    have h4 := hsat _ hmem4
    dsimp only at h1 h2 h3 h4
    exact ⟨by omega, by omega, by omega,
      (oneInThree_iff_clauses _ _ _).mpr ⟨h1, h2, h3, h4⟩⟩

end OMA.Proof_R1_H2_R2_H2_R2_H1_R3_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3.H4 :=
  OMA.Proof_R1_H2_R2_H2_R2_H1_R3_H4.h4_main
