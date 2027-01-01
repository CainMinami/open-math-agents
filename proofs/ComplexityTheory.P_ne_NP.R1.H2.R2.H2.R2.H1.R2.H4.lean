import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2
-- Credit: @Zauberio

/-!
# Completeness and Soundness of Schaefer's NAE-3-SAT → Signed-Unary 3-SAT Encoding (`R1.H2.R2.H2.R2.H1.R2.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2.H4`:
1. Exact parser round-trip: `fm fuel (encClauses cs) = some cs` whenever `cs.length ≤ fuel`,
   and `cs.length ≤ (encClauses cs).length` so `fuel = (encClauses cs).length` always suffices.
2. Variable-index bound: every variable index `c.i.2.length` appearing in `naeClauses F`
   is strictly less than `(encClauses (naeClauses F)).length + 1`.
3. Completeness: any valid NAE assignment `a` induces a length-normalized satisfying 3-SAT
   assignment `w` of length `(enc F).length + 1`.
4. Soundness: any satisfying 3-SAT assignment `w` of length `(enc F).length + 1` satisfies
   both `(l₁ ∨ l₂ ∨ l₃)` and `(¬l₁ ∨ ¬l₂ ∨ ¬l₃)` for every clause in `F`, hence is a valid
   NAE assignment for `F`.
-/

namespace OMA.Proof_R1_H2_R2_H2_R2_H1_R2_H4

private abbrev Lit := Bool × ℕ
private abbrev Clause := Lit × Lit × Lit
private abbrev NaeClause := (Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)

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

private def naePair (c : NaeClause) : List Clause :=
  [ ((c.1.1, c.1.2.length), (c.2.1.1, c.2.1.2.length), (c.2.2.1, c.2.2.2.length)),
    ((!c.1.1, c.1.2.length), (!c.2.1.1, c.2.1.2.length), (!c.2.2.1, c.2.2.2.length)) ]

private def naeClauses (F : List NaeClause) : List Clause :=
  F.flatMap naePair

private lemma flatMap_flatMap_eq {α β γ : Type} (f : α → List β) (g : β → List γ) (l : List α) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma encClauses_naeClauses (F : List NaeClause) :
    encClauses (naeClauses F) =
      let lb := fun (p : Bool) (u : List Bool) => p :: u.map (fun _ => true) ++ [false]
      F.flatMap fun c =>
        lb c.1.1 c.1.2 ++ lb c.2.1.1 c.2.1.2 ++ lb c.2.2.1 c.2.2.2 ++
        lb (!c.1.1) c.1.2 ++ lb (!c.2.1.1) c.2.1.2 ++ lb (!c.2.2.1) c.2.2.2 := by
  dsimp only [encClauses, naeClauses]
  rw [flatMap_flatMap_eq]
  apply List.flatMap_congr
  intro c _
  simp [naePair, encClause, encLit, List.append_assoc]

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

private lemma naeClauses_var_lt (F : List NaeClause) {c : Clause} (hc : c ∈ naeClauses F) :
    c.1.2 < (encClauses (naeClauses F)).length + 1 ∧
    c.2.1.2 < (encClauses (naeClauses F)).length + 1 ∧
    c.2.2.2 < (encClauses (naeClauses F)).length + 1 := by
  have hlen_c := length_encClauses_ge_of_mem hc
  rcases c with ⟨⟨p1, k1⟩, ⟨p2, k2⟩, ⟨p3, k3⟩⟩
  have hcl : (encClause ((p1, k1), (p2, k2), (p3, k3))).length = k1 + k2 + k3 + 6 := by
    simp [encClause, encLit]
    omega
  dsimp only
  omega

private lemma beq_not_eq_not_beq (b p : Bool) : (b == !p) = !(b == p) := by
  cases b <;> cases p <;> rfl

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2.H4 := by
  intro F
  let cs := naeClauses F
  let x := encClauses cs
  have hx_eq := encClauses_naeClauses F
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
      have hw_len' : w.length = (encClauses (naeClauses F)).length + 1 := hw_len
      simp only [hw_len', decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      have hw_get : ∀ k : ℕ, k < x.length + 1 → w[k]?.getD false = a[k]?.getD false := by
        intro k hk
        have hk' : k < w.length := by omega
        rw [List.getElem?_eq_getElem hk']
        simp only [Option.getD_some, w, List.getElem_ofFn]
      constructor
      · intro c hc
        obtain ⟨h1, h2, h3⟩ := naeClauses_var_lt F hc
        simp [h1, h2, h3]
      · intro c hc
        obtain ⟨h1, h2, h3⟩ := naeClauses_var_lt F hc
        simp only [cs, naeClauses, List.mem_flatMap] at hc
        rcases hc with ⟨nc, hnc, hmem⟩
        obtain ⟨_, _, _, hpos, hneg⟩ := ha nc hnc
        simp only [naePair, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · dsimp only at h1 h2 h3 ⊢
          rw [hw_get _ h1, hw_get _ h2, hw_get _ h3]
          exact hpos
        · dsimp only at h1 h2 h3 ⊢
          rw [hw_get _ h1, hw_get _ h2, hw_get _ h3,
              beq_not_eq_not_beq, beq_not_eq_not_beq, beq_not_eq_not_beq]
          exact hneg
  · -- Soundness
    intro w hw_len hwR
    dsimp only at hw_len hwR ⊢
    rw [← hx_eq] at hw_len hwR
    clear hx_eq
    rw [fm_encClauses _ (fun _ _ => rfl) cs x.length (encClauses_length_ge cs)] at hwR
    simp only [hw_len, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true] at hwR
    obtain ⟨hbnd, hsat⟩ := hwR
    intro nc hnc
    have hmem_pos : ((nc.1.1, nc.1.2.length), (nc.2.1.1, nc.2.1.2.length), (nc.2.2.1, nc.2.2.2.length)) ∈ cs := by
      simp only [cs, naeClauses, List.mem_flatMap]
      exact ⟨nc, hnc, by simp [naePair]⟩
    have hmem_neg : ((!nc.1.1, nc.1.2.length), (!nc.2.1.1, nc.2.1.2.length), (!nc.2.2.1, nc.2.2.2.length)) ∈ cs := by
      simp only [cs, naeClauses, List.mem_flatMap]
      exact ⟨nc, hnc, by simp [naePair]⟩
    have hb := hbnd _ hmem_pos
    simp only [decide_eq_true_eq] at hb
    have hp := hsat _ hmem_pos
    have hn := hsat _ hmem_neg
    dsimp only at hp hn
    rw [beq_not_eq_not_beq, beq_not_eq_not_beq, beq_not_eq_not_beq] at hn
    exact ⟨by omega, by omega, by omega, hp, hn⟩

end OMA.Proof_R1_H2_R2_H2_R2_H1_R2_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2.H4 :=
  OMA.Proof_R1_H2_R2_H2_R2_H1_R2_H4.h4_main
