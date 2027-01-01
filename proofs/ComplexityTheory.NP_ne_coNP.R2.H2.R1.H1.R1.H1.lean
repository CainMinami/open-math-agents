import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1_H1_R1

/-!
# Linear-Length NE-Completeness via Universal 2-Stack Binary Machine

Proves `OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1_H1_R1.H1`: existence of a language `A` in `NE`
complete for `NE` under linear-length polynomial-time many-one reductions.
-/

-- Step ComplexityTheory.NP_ne_coNP.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction ComplexityTheory.NP_ne_coNP.R2.H2.R1.H1.R1
-- Credit: @fullstackzach

namespace OMA.NPneCoNPR2H2R1H1R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

/- ## Common EvalsToInTime and BitstringEncoding helpers -/

private def evalStep {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def evalRefl {σ : Type*} {f : σ → Option σ} (a : σ) :
    EvalsToInTime f a (some a) 0 :=
  ⟨⟨0, rfl⟩, le_rfl⟩

private def evalWeaken {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hle : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evalTrans {σ : Type*} {f : σ → Option σ} {m₁ m₂ : ℕ} {a b : σ} {c : Option σ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalWeaken (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

private lemma bitEncode_listBool_nil :
    bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_listBool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_listBool_cons]
    simp [ih]
    omega

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

private lemma delimit_bitEncode_nil :
    delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma bitEncode_prod_length (y W : List Bool) :
    (bitEncode (y, W)).length = 6 * y.length + 1 + 3 * W.length := by
  change (delimit (bitEncode y) ++ bitEncode W).length = _
  rw [List.length_append, length_delimit, bitEncode_listBool_length, bitEncode_listBool_length]
  omega

private lemma undelimit_length_le {l a rest : List Bool}
    (h : undelimit l = some (a, rest)) :
    2 * a.length + 1 + rest.length = l.length := by
  match l with
  | [] => cases h
  | false :: t =>
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [List.length_nil, List.length_cons]
    omega
  | true :: [] => cases h
  | true :: c :: t' =>
    simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨a', rest'⟩, h', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have := undelimit_length_le h'
    simp only [List.length_cons]
    omega

/- ## Part 1: 2-Stack Binary Machine (S2M) and Bitstring Serialization -/

private inductive Instr (Q : Type*) where
  | haltAccept
  | haltReject
  | pushL (b : Bool) (next : Q)
  | pushR (b : Bool) (next : Q)
  | popL (qNone qFalse qTrue : Q)
  | popR (qNone qFalse qTrue : Q)

private def Instr.map {Q₁ Q₂ : Type*} (f : Q₁ → Q₂) : Instr Q₁ → Instr Q₂
  | .haltAccept => .haltAccept
  | .haltReject => .haltReject
  | .pushL b q => .pushL b (f q)
  | .pushR b q => .pushR b (f q)
  | .popL q0 qF qT => .popL (f q0) (f qF) (f qT)
  | .popR q0 qF qT => .popR (f q0) (f qF) (f qT)

private structure S2M (Q : Type*) where
  start : Q
  code : Q → Instr Q

private structure S2Cfg (Q : Type*) where
  state : Q
  stkL : List Bool
  stkR : List Bool

private def s2Step {Q : Type*} (M : S2M Q) : S2Cfg Q → Sum Bool (S2Cfg Q)
  | ⟨q, sL, sR⟩ =>
    match M.code q with
    | .haltAccept => .inl true
    | .haltReject => .inl false
    | .pushL b q' => .inr ⟨q', b :: sL, sR⟩
    | .pushR b q' => .inr ⟨q', sL, b :: sR⟩
    | .popL q0 qF qT =>
      match sL with
      | [] => .inr ⟨q0, [], sR⟩
      | false :: t => .inr ⟨qF, t, sR⟩
      | true :: t => .inr ⟨qT, t, sR⟩
    | .popR q0 qF qT =>
      match sR with
      | [] => .inr ⟨q0, sL, []⟩
      | false :: t => .inr ⟨qF, sL, t⟩
      | true :: t => .inr ⟨qT, sL, t⟩

private def s2Eval {Q : Type*} (M : S2M Q) : ℕ → S2Cfg Q → Option Bool
  | 0, _ => none
  | fuel + 1, cfg =>
    match s2Step M cfg with
    | .inl b => some b
    | .inr cfg' => s2Eval M fuel cfg'

private def runS2 {Q : Type*} (M : S2M Q) : ℕ → S2Cfg Q → Bool
  | 0, _ => false
  | fuel + 1, cfg =>
    match s2Step M cfg with
    | .inl b => b
    | .inr cfg' => runS2 M fuel cfg'

private lemma s2Eval_mono {Q : Type*} (M : S2M Q) {t₁ t₂ : ℕ} {cfg : S2Cfg Q} {b : Bool}
    (h : s2Eval M t₁ cfg = some b) (hle : t₁ ≤ t₂) :
    s2Eval M t₂ cfg = some b := by
  induction t₁ generalizing t₂ cfg with
  | zero => cases h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      simp only [s2Eval] at h ⊢
      cases hs : s2Step M cfg with
      | inl b' => simpa [hs] using h
      | inr cfg' =>
        rw [hs] at h
        exact ih h (by omega)

private lemma runS2_of_s2Eval_le {Q : Type*} (M : S2M Q) {t fuel : ℕ} {cfg : S2Cfg Q} {b : Bool}
    (h : s2Eval M t cfg = some b) (hle : t ≤ fuel) :
    runS2 M fuel cfg = b := by
  induction t generalizing fuel cfg with
  | zero => cases h
  | succ t ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [s2Eval] at h
      simp only [runS2]
      cases hs : s2Step M cfg with
      | inl b' =>
        rw [hs] at h
        exact Option.some.inj h
      | inr cfg' =>
        rw [hs] at h
        exact ih h (by omega)

private lemma runS2_false_of_s2Eval_false {Q : Type*} (M : S2M Q) {t : ℕ} {cfg : S2Cfg Q}
    (h : s2Eval M t cfg = some false) :
    ∀ fuel : ℕ, runS2 M fuel cfg = false := by
  induction t generalizing cfg with
  | zero => cases h
  | succ t ih =>
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [s2Eval] at h
      simp only [runS2]
      cases hs : s2Step M cfg with
      | inl b' =>
        rw [hs] at h
        exact Option.some.inj h
      | inr cfg' =>
        rw [hs] at h
        exact ih h fuel

private def s2Reaches {Q : Type*} (M : S2M Q) : ℕ → S2Cfg Q → S2Cfg Q → Prop
  | 0, c₁, c₂ => c₁ = c₂
  | n + 1, c₁, c₂ => ∃ c', s2Step M c₁ = .inr c' ∧ s2Reaches M n c' c₂

private lemma s2Reaches_refl {Q : Type*} (M : S2M Q) (c : S2Cfg Q) : s2Reaches M 0 c c := rfl

private lemma s2Reaches_step {Q : Type*} (M : S2M Q) {c₁ c₂ : S2Cfg Q}
    (h : s2Step M c₁ = .inr c₂) : s2Reaches M 1 c₁ c₂ :=
  ⟨c₂, h, rfl⟩

private lemma s2Reaches_trans {Q : Type*} (M : S2M Q) {n₁ n₂ : ℕ} {c₁ c₂ c₃ : S2Cfg Q}
    (h₁ : s2Reaches M n₁ c₁ c₂) (h₂ : s2Reaches M n₂ c₂ c₃) :
    s2Reaches M (n₁ + n₂) c₁ c₃ := by
  induction n₁ generalizing c₁ with
  | zero =>
    subst h₁
    simpa using h₂
  | succ n₁ ih =>
    rcases h₁ with ⟨c', hstep, hrest⟩
    have hadd : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
    rw [hadd]
    exact ⟨c', hstep, ih hrest⟩

private lemma s2Eval_of_reaches {Q : Type*} (M : S2M Q) {n k : ℕ} {c₁ c₂ : S2Cfg Q} {b : Bool}
    (hr : s2Reaches M n c₁ c₂) (he : s2Eval M k c₂ = some b) :
    s2Eval M (n + k) c₁ = some b := by
  induction n generalizing c₁ with
  | zero =>
    subst hr
    simpa using he
  | succ n ih =>
    rcases hr with ⟨c', hstep, hrest⟩
    have hadd : n + 1 + k = (n + k) + 1 := by omega
    rw [hadd, s2Eval, hstep]
    exact ih hrest

private def reindexS2M {Q₁ Q₂ : Type*} (e : Q₁ ≃ Q₂) (M : S2M Q₁) : S2M Q₂ where
  start := e M.start
  code q := (M.code (e.symm q)).map e

private lemma runS2_reindex {Q₁ Q₂ : Type*} (e : Q₁ ≃ Q₂) (M : S2M Q₁) (fuel : ℕ)
    (q : Q₁) (sL sR : List Bool) :
    runS2 (reindexS2M e M) fuel ⟨e q, sL, sR⟩ = runS2 M fuel ⟨q, sL, sR⟩ := by
  induction fuel generalizing q sL sR with
  | zero => rfl
  | succ fuel ih =>
    simp only [runS2, s2Step, reindexS2M, Equiv.symm_apply_apply]
    cases M.code q with
    | haltAccept => rfl
    | haltReject => rfl
    | pushL b q' => exact ih q' (b :: sL) sR
    | pushR b q' => exact ih q' sL (b :: sR)
    | popL q0 qF qT =>
      cases sL with
      | nil => exact ih q0 [] sR
      | cons b t => cases b <;> exact ih _ t sR
    | popR q0 qF qT =>
      cases sR with
      | nil => exact ih q0 sL []
      | cons b t => cases b <;> exact ih _ sL t

private lemma s2Eval_reindex {Q₁ Q₂ : Type*} (e : Q₁ ≃ Q₂) (M : S2M Q₁) (fuel : ℕ)
    (q : Q₁) (sL sR : List Bool) :
    s2Eval (reindexS2M e M) fuel ⟨e q, sL, sR⟩ = s2Eval M fuel ⟨q, sL, sR⟩ := by
  induction fuel generalizing q sL sR with
  | zero => rfl
  | succ fuel ih =>
    simp only [s2Eval, s2Step, reindexS2M, Equiv.symm_apply_apply]
    cases M.code q with
    | haltAccept => rfl
    | haltReject => rfl
    | pushL b q' => exact ih q' (b :: sL) sR
    | pushR b q' => exact ih q' sL (b :: sR)
    | popL q0 qF qT =>
      cases sL with
      | nil => exact ih q0 [] sR
      | cons b t => cases b <;> exact ih _ t sR
    | popR q0 qF qT =>
      cases sR with
      | nil => exact ih q0 sL []
      | cons b t => cases b <;> exact ih _ sL t

/- ## Bitstring Serialization of S2M (Fin n) and evalProg -/

private def encUnary (q : ℕ) : List Bool :=
  List.replicate q true ++ [false]

private def encInstr {n : ℕ} : Instr (Fin n) → List Bool
  | .haltAccept => [false, false, false, false, false, false]
  | .haltReject => [false, false, true, false, false, false]
  | .pushL b q => [false, true, b] ++ encUnary q.val ++ [false, false]
  | .pushR b q => [true, false, b] ++ encUnary q.val ++ [false, false]
  | .popL q0 qF qT => [true, true, false] ++ encUnary q0.val ++ encUnary qF.val ++ encUnary qT.val
  | .popR q0 qF qT => [true, true, true] ++ encUnary q0.val ++ encUnary qF.val ++ encUnary qT.val

private def encodeProg {n : ℕ} (M : S2M (Fin n)) : List Bool :=
  (List.finRange n).flatMap (fun q => encInstr (M.code q))

private def skipRun : List Bool → Option (List Bool)
  | [] => none
  | false :: rest => some rest
  | true :: rest => skipRun rest

private def readRunAux : ℕ → List Bool → Option (ℕ × List Bool)
  | _, [] => none
  | acc, false :: rest => some (acc, rest)
  | acc, true :: rest => readRunAux (acc + 1) rest

private def skipOneInstr : List Bool → Option (List Bool)
  | _ :: _ :: _ :: r0 =>
    (skipRun r0).bind fun r1 =>
    (skipRun r1).bind fun r2 =>
    skipRun r2
  | _ => none

private def seekInstr : ℕ → List Bool → Option (List Bool)
  | 0, p => some p
  | q + 1, p => (skipOneInstr p).bind (seekInstr q)

private def readField : Fin 3 → List Bool → Option ℕ
  | ⟨0, _⟩, r => (readRunAux 0 r).map Prod.fst
  | ⟨1, _⟩, r => (skipRun r).bind fun r1 => (readRunAux 0 r1).map Prod.fst
  | ⟨2, _⟩, r => (skipRun r).bind fun r1 => (skipRun r1).bind fun r2 => (readRunAux 0 r2).map Prod.fst

private def evalProg (prog : List Bool) : ℕ → ℕ → List Bool → List Bool → Bool
  | 0, _, _, _ => false
  | fuel + 1, q, sL, sR =>
    match seekInstr q prog with
    | some (b0 :: b1 :: b2 :: rest) =>
      match b0, b1, b2 with
      | false, false, false => true
      | false, false, true => false
      | false, true, b =>
        match readField 0 rest with
        | some q' => evalProg prog fuel q' (b :: sL) sR
        | none => false
      | true, false, b =>
        match readField 0 rest with
        | some q' => evalProg prog fuel q' sL (b :: sR)
        | none => false
      | true, true, false =>
        let (idx, sL') : Fin 3 × List Bool :=
          match sL with
          | [] => (0, [])
          | false :: t => (1, t)
          | true :: t => (2, t)
        match readField idx rest with
        | some q' => evalProg prog fuel q' sL' sR
        | none => false
      | true, true, true =>
        let (idx, sR') : Fin 3 × List Bool :=
          match sR with
          | [] => (0, [])
          | false :: t => (1, t)
          | true :: t => (2, t)
        match readField idx rest with
        | some q' => evalProg prog fuel q' sL sR'
        | none => false
    | _ => false

private lemma skipRun_encUnary (q : ℕ) (rest : List Bool) :
    skipRun (encUnary q ++ rest) = some rest := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simpa [encUnary, List.replicate_succ, skipRun] using ih

private lemma readRunAux_encUnary (acc q : ℕ) (rest : List Bool) :
    readRunAux acc (encUnary q ++ rest) = some (acc + q, rest) := by
  induction q generalizing acc with
  | zero => simp [encUnary, readRunAux]
  | succ q ih =>
    change readRunAux acc (true :: (encUnary q ++ rest)) = some (acc + (q + 1), rest)
    simp only [readRunAux]
    rw [ih (acc + 1)]
    congr 2
    omega

private lemma skipOneInstr_encInstr {n : ℕ} (ins : Instr (Fin n)) (rest : List Bool) :
    skipOneInstr (encInstr ins ++ rest) = some rest := by
  cases ins with
  | haltAccept => rfl
  | haltReject => rfl
  | pushL b q =>
    simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append, skipOneInstr]
    rw [skipRun_encUnary]
    rfl
  | pushR b q =>
    simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append, skipOneInstr]
    rw [skipRun_encUnary]
    rfl
  | popL q0 qF qT =>
    simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append, skipOneInstr]
    rw [skipRun_encUnary, Option.bind_some, skipRun_encUnary, Option.bind_some, skipRun_encUnary]
  | popR q0 qF qT =>
    simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append, skipOneInstr]
    rw [skipRun_encUnary, Option.bind_some, skipRun_encUnary, Option.bind_some, skipRun_encUnary]

private lemma seekInstr_flatMap {n : ℕ} (f : Fin n → Instr (Fin n)) :
    ∀ (l : List (Fin n)) (k : ℕ) (hk : k < l.length),
      seekInstr k (l.flatMap (fun q => encInstr (f q))) =
        some (encInstr (f l[k]) ++ (l.drop (k + 1)).flatMap (fun q => encInstr (f q)))
  | [], k, hk => by cases hk
  | a :: t, 0, _ => by
    simp [seekInstr]
  | a :: t, k + 1, hk => by
    simp only [List.flatMap_cons, seekInstr]
    rw [skipOneInstr_encInstr, Option.bind_some]
    exact seekInstr_flatMap f t k (by simpa using hk)

private lemma seekInstr_encodeProg {n : ℕ} (M : S2M (Fin n)) (q : Fin n) :
    ∃ tail : List Bool, seekInstr q.val (encodeProg M) = some (encInstr (M.code q) ++ tail) := by
  have hlt : q.val < (List.finRange n).length := by simp
  have h := seekInstr_flatMap M.code (List.finRange n) q.val hlt
  have hget : (List.finRange n)[q.val] = q := by
    simp
  rw [hget] at h
  exact ⟨_, h⟩

private lemma evalProg_encodeProg {n : ℕ} (M : S2M (Fin n)) (fuel : ℕ)
    (q : Fin n) (sL sR : List Bool) :
    evalProg (encodeProg M) fuel q.val sL sR = runS2 M fuel ⟨q, sL, sR⟩ := by
  induction fuel generalizing q sL sR with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨tail, hseek⟩ := seekInstr_encodeProg M q
    simp only [evalProg, runS2, s2Step, hseek]
    cases hcode : M.code q with
    | haltAccept =>
      simp [encInstr]
    | haltReject =>
      simp [encInstr]
    | pushL b q' =>
      simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append, readField]
      rw [readRunAux_encUnary]
      simp only [Option.map_some, zero_add]
      exact ih q' (b :: sL) sR
    | pushR b q' =>
      simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append, readField]
      rw [readRunAux_encUnary]
      simp only [Option.map_some, zero_add]
      exact ih q' sL (b :: sR)
    | popL q0 qF qT =>
      simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append]
      cases sL with
      | nil =>
        simp only [readField]
        rw [readRunAux_encUnary]
        simp only [Option.map_some, zero_add]
        exact ih q0 [] sR
      | cons b t =>
        cases b with
        | false =>
          simp only [readField]
          rw [skipRun_encUnary, Option.bind_some, readRunAux_encUnary]
          simp only [Option.map_some, zero_add]
          exact ih qF t sR
        | true =>
          simp only [readField]
          rw [skipRun_encUnary, Option.bind_some, skipRun_encUnary, Option.bind_some, readRunAux_encUnary]
          simp only [Option.map_some, zero_add]
          exact ih qT t sR
    | popR q0 qF qT =>
      simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append]
      cases sR with
      | nil =>
        simp only [readField]
        rw [readRunAux_encUnary]
        simp only [Option.map_some, zero_add]
        exact ih q0 sL []
      | cons b t =>
        cases b with
        | false =>
          simp only [readField]
          rw [skipRun_encUnary, Option.bind_some, readRunAux_encUnary]
          simp only [Option.map_some, zero_add]
          exact ih qF sL t
        | true =>
          simp only [readField]
          rw [skipRun_encUnary, Option.bind_some, skipRun_encUnary, Option.bind_some, readRunAux_encUnary]
          simp only [Option.map_some, zero_add]
          exact ih qT sL t

/- ## Part 2: Universal Verifier R_univ and its Quadratic-Time FinTM2 -/

private def R_univ (p : List Bool × List Bool) : Bool :=
  match undelimit p.1 with
  | none => false
  | some (prog, r1) =>
    match undelimit r1 with
    | none => false
    | some (x, r2) =>
      match undelimit r2 with
      | none => false
      | some (mUnary, _) =>
        match undelimit p.2 with
        | none => false
        | some (w, fuel) =>
          if w.length ≤ 2 ^ mUnary.length then
            evalProg prog fuel.length 0 (bitEncode (x, w)) []
          else false

private inductive UK
  | inp | out | y | w | prog | ptmp | xrev | m | wrev | len | ltmp | sL | sR
  deriving DecidableEq

private instance : Fintype UK :=
  ⟨{.inp, .out, .y, .w, .prog, .ptmp, .xrev, .m, .wrev, .len, .ltmp, .sL, .sR},
    fun k => by cases k <;> simp⟩

private def drainStack : Fin 12 → UK
  | ⟨0, _⟩ => .inp
  | ⟨1, _⟩ => .y
  | ⟨2, _⟩ => .w
  | ⟨3, _⟩ => .prog
  | ⟨4, _⟩ => .ptmp
  | ⟨5, _⟩ => .xrev
  | ⟨6, _⟩ => .m
  | ⟨7, _⟩ => .wrev
  | ⟨8, _⟩ => .len
  | ⟨9, _⟩ => .ltmp
  | ⟨10, _⟩ => .sL
  | ⟨11, _⟩ => .sR

private inductive ULab
  | parseY
  | revY
  | parseW
  | revW
  | undelProg
  | revProg
  | undelX
  | undelM
  | undelW
  | checkLen
  | halveLoop
  | moveBack
  | buildW
  | buildX
  | stepLoop
  | seekInstr
  | skipRuns
  | execInstr
  | pickField
  | copyState
  | restoreProg
  | clean (i : Fin 12)
  deriving DecidableEq

private def uLabEquiv : ULab ≃ (Fin 21 ⊕ Fin 12) where
  toFun
    | .parseY => .inl 0
    | .revY => .inl 1
    | .parseW => .inl 2
    | .revW => .inl 3
    | .undelProg => .inl 4
    | .revProg => .inl 5
    | .undelX => .inl 6
    | .undelM => .inl 7
    | .undelW => .inl 8
    | .checkLen => .inl 9
    | .halveLoop => .inl 10
    | .moveBack => .inl 11
    | .buildW => .inl 12
    | .buildX => .inl 13
    | .stepLoop => .inl 14
    | .seekInstr => .inl 15
    | .skipRuns => .inl 16
    | .execInstr => .inl 17
    | .pickField => .inl 18
    | .copyState => .inl 19
    | .restoreProg => .inl 20
    | .clean i => .inr i
  invFun
    | .inl ⟨0, _⟩ => .parseY
    | .inl ⟨1, _⟩ => .revY
    | .inl ⟨2, _⟩ => .parseW
    | .inl ⟨3, _⟩ => .revW
    | .inl ⟨4, _⟩ => .undelProg
    | .inl ⟨5, _⟩ => .revProg
    | .inl ⟨6, _⟩ => .undelX
    | .inl ⟨7, _⟩ => .undelM
    | .inl ⟨8, _⟩ => .undelW
    | .inl ⟨9, _⟩ => .checkLen
    | .inl ⟨10, _⟩ => .halveLoop
    | .inl ⟨11, _⟩ => .moveBack
    | .inl ⟨12, _⟩ => .buildW
    | .inl ⟨13, _⟩ => .buildX
    | .inl ⟨14, _⟩ => .stepLoop
    | .inl ⟨15, _⟩ => .seekInstr
    | .inl ⟨16, _⟩ => .skipRuns
    | .inl ⟨17, _⟩ => .execInstr
    | .inl ⟨18, _⟩ => .pickField
    | .inl ⟨19, _⟩ => .copyState
    | .inl ⟨20, _⟩ => .restoreProg
    | .inl ⟨n + 21, h⟩ => absurd h (by omega)
    | .inr i => .clean i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · rfl

private instance : Fintype ULab := Fintype.ofEquiv _ uLabEquiv.symm

private structure UVar where
  res : Bool
  b0 : Bool
  b1 : Bool
  b2 : Bool
  flag : Bool
  cnt : Fin 4
  deriving DecidableEq

private def uVar0 : UVar := ⟨false, false, false, false, false, 0⟩

private def uVarEquiv : UVar ≃ (Bool × Bool × Bool × Bool × Bool × Fin 4) where
  toFun v := (v.res, v.b0, v.b1, v.b2, v.flag, v.cnt)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl

private instance : Fintype UVar := Fintype.ofEquiv _ uVarEquiv.symm

private abbrev UStmt := TM2.Stmt (fun _ : UK => Bool) ULab UVar

private def decCnt : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private def goFail : UStmt :=
  .load (fun v => { v with res := false }) (.goto fun _ => .clean 0)

private def goAccept : UStmt :=
  .load (fun v => { v with res := true }) (.goto fun _ => .clean 0)

private def popProgToTmp (setBit : UVar → Bool → UVar) (ok : UStmt) : UStmt :=
  .pop .prog (fun v ob =>
      match ob with
      | none => { v with flag := false }
      | some b => { setBit v b with flag := true, b2 := b })
    (.branch (fun v => v.flag)
      (.push .ptmp (fun v => v.b2) ok)
      goFail)

private def uProg : ULab → UStmt
  | .parseY =>
    .pop .inp (fun v ob =>
        match ob with
        | some true => { v with flag := true }
        | _ => { v with flag := false })
      (.branch (fun v => v.flag)
        (.pop .inp (fun v _ => v)
          (.pop .inp (fun v _ => v)
            (.pop .inp (fun v ob => { v with b0 := ob.getD false })
              (.pop .inp (fun v _ => v)
                (.pop .inp (fun v _ => v)
                  (.push .ptmp (fun v => v.b0) (.goto fun _ => .parseY)))))))
        (.goto fun _ => .revY))
  | .revY =>
    .pop .ptmp (fun v ob =>
        match ob with
        | none => { v with flag := false }
        | some b => { v with flag := true, b0 := b })
      (.branch (fun v => v.flag)
        (.push .y (fun v => v.b0) (.goto fun _ => .revY))
        (.goto fun _ => .parseW))
  | .parseW =>
    .pop .inp (fun v ob =>
        match ob with
        | some true => { v with flag := true }
        | _ => { v with flag := false })
      (.branch (fun v => v.flag)
        (.pop .inp (fun v ob => { v with b0 := ob.getD false })
          (.pop .inp (fun v _ => v)
            (.push .ptmp (fun v => v.b0) (.goto fun _ => .parseW))))
        (.goto fun _ => .revW))
  | .revW =>
    .pop .ptmp (fun v ob =>
        match ob with
        | none => { v with flag := false }
        | some b => { v with flag := true, b0 := b })
      (.branch (fun v => v.flag)
        (.push .w (fun v => v.b0) (.goto fun _ => .revW))
        (.goto fun _ => .undelProg))
  | .undelProg =>
    .pop .y (fun v ob =>
        match ob with
        | none => { v with flag := false, b1 := false }
        | some false => { v with flag := false, b1 := true }
        | some true => { v with flag := true })
      (.branch (fun v => v.flag)
        (.pop .y (fun v ob =>
            match ob with
            | none => { v with flag := false }
            | some b => { v with flag := true, b0 := b })
          (.branch (fun v => v.flag)
            (.push .ptmp (fun v => v.b0) (.goto fun _ => .undelProg))
            goFail))
        (.branch (fun v => v.b1) (.goto fun _ => .revProg) goFail))
  | .revProg =>
    .pop .ptmp (fun v ob =>
        match ob with
        | none => { v with flag := false }
        | some b => { v with flag := true, b0 := b })
      (.branch (fun v => v.flag)
        (.push .prog (fun v => v.b0) (.goto fun _ => .revProg))
        (.goto fun _ => .undelX))
  | .undelX =>
    .pop .y (fun v ob =>
        match ob with
        | none => { v with flag := false, b1 := false }
        | some false => { v with flag := false, b1 := true }
        | some true => { v with flag := true })
      (.branch (fun v => v.flag)
        (.pop .y (fun v ob =>
            match ob with
            | none => { v with flag := false }
            | some b => { v with flag := true, b0 := b })
          (.branch (fun v => v.flag)
            (.push .xrev (fun v => v.b0) (.goto fun _ => .undelX))
            goFail))
        (.branch (fun v => v.b1) (.goto fun _ => .undelM) goFail))
  | .undelM =>
    .pop .y (fun v ob =>
        match ob with
        | none => { v with flag := false, b1 := false }
        | some false => { v with flag := false, b1 := true }
        | some true => { v with flag := true })
      (.branch (fun v => v.flag)
        (.pop .y (fun v ob =>
            match ob with
            | none => { v with flag := false }
            | some b => { v with flag := true, b0 := b })
          (.branch (fun v => v.flag)
            (.push .m (fun v => v.b0) (.goto fun _ => .undelM))
            goFail))
        (.branch (fun v => v.b1) (.goto fun _ => .undelW) goFail))
  | .undelW =>
    .pop .w (fun v ob =>
        match ob with
        | none => { v with flag := false, b1 := false }
        | some false => { v with flag := false, b1 := true }
        | some true => { v with flag := true })
      (.branch (fun v => v.flag)
        (.pop .w (fun v ob =>
            match ob with
            | none => { v with flag := false }
            | some b => { v with flag := true, b0 := b })
          (.branch (fun v => v.flag)
            (.push .wrev (fun v => v.b0)
              (.push .len (fun _ => false) (.goto fun _ => .undelW)))
            goFail))
        (.branch (fun v => v.b1) (.goto fun _ => .checkLen) goFail))
  | .checkLen =>
    .pop .len (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (.pop .len (fun v ob => { v with flag := ob.isSome })
          (.branch (fun v => v.flag)
            (.pop .m (fun v ob => { v with flag := ob.isSome })
              (.branch (fun v => v.flag)
                (.push .ltmp (fun _ => false) (.goto fun _ => .halveLoop))
                goFail))
            (.goto fun _ => .buildW)))
        (.goto fun _ => .buildW))
  | .halveLoop =>
    .pop .len (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (.pop .len (fun v _ => v)
          (.push .ltmp (fun _ => false) (.goto fun _ => .halveLoop)))
        (.goto fun _ => .moveBack))
  | .moveBack =>
    .pop .ltmp (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (.push .len (fun _ => false) (.goto fun _ => .moveBack))
        (.goto fun _ => .checkLen))
  | .buildW =>
    .pop .wrev (fun v ob =>
        match ob with
        | none => { v with flag := false }
        | some b => { v with flag := true, b0 := b })
      (.branch (fun v => v.flag)
        (.push .sL (fun _ => false)
          (.push .sL (fun v => v.b0)
            (.push .sL (fun _ => true) (.goto fun _ => .buildW))))
        (.push .sL (fun _ => false) (.goto fun _ => .buildX)))
  | .buildX =>
    .pop .xrev (fun v ob =>
        match ob with
        | none => { v with flag := false }
        | some b => { v with flag := true, b0 := b })
      (.branch (fun v => v.flag)
        (.push .sL (fun _ => false)
          (.push .sL (fun _ => true)
            (.push .sL (fun v => v.b0)
              (.push .sL (fun _ => true)
                (.push .sL (fun _ => true)
                  (.push .sL (fun _ => true) (.goto fun _ => .buildX)))))))
        (.goto fun _ => .stepLoop))
  | .stepLoop =>
    .pop .w (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (.goto fun _ => .seekInstr)
        goFail)
  | .seekInstr =>
    .pop .len (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (popProgToTmp (fun v _ => v)
          (popProgToTmp (fun v _ => v)
            (popProgToTmp (fun v _ => v)
              (.load (fun v => { v with cnt := 3 }) (.goto fun _ => .skipRuns)))))
        (.goto fun _ => .execInstr))
  | .skipRuns =>
    .branch (fun v => decide (v.cnt = 0))
      (.goto fun _ => .seekInstr)
      (popProgToTmp (fun v b => { v with b0 := b })
        (.branch (fun v => v.b0)
          (.goto fun _ => .skipRuns)
          (.load (fun v => { v with cnt := decCnt v.cnt }) (.goto fun _ => .skipRuns))))
  | .execInstr =>
    popProgToTmp (fun v b => { v with b0 := b })
      (popProgToTmp (fun v b => { v with b1 := b })
        (popProgToTmp (fun v _ => v)
          (.branch (fun v => v.b0)
            (.branch (fun v => v.b1)
              -- (true, true, b2): popL if !b2, popR if b2
              (.branch (fun v => v.b2)
                (.pop .sR (fun v ob =>
                    match ob with
                    | none => { v with cnt := 0 }
                    | some false => { v with cnt := 1 }
                    | some true => { v with cnt := 2 })
                  (.goto fun _ => .pickField))
                (.pop .sL (fun v ob =>
                    match ob with
                    | none => { v with cnt := 0 }
                    | some false => { v with cnt := 1 }
                    | some true => { v with cnt := 2 })
                  (.goto fun _ => .pickField)))
              -- (true, false, b2): pushR b2
              (.push .sR (fun v => v.b2) (.goto fun _ => .copyState)))
            (.branch (fun v => v.b1)
              -- (false, true, b2): pushL b2
              (.push .sL (fun v => v.b2) (.goto fun _ => .copyState))
              -- (false, false, b2): haltAccept if !b2, haltReject if b2
              (.branch (fun v => v.b2) goFail goAccept)))))
  | .pickField =>
    .branch (fun v => decide (v.cnt = 0))
      (.goto fun _ => .copyState)
      (popProgToTmp (fun v b => { v with b0 := b })
        (.branch (fun v => v.b0)
          (.goto fun _ => .pickField)
          (.load (fun v => { v with cnt := decCnt v.cnt }) (.goto fun _ => .pickField))))
  | .copyState =>
    popProgToTmp (fun v b => { v with b0 := b })
      (.branch (fun v => v.b0)
        (.push .len (fun _ => true) (.goto fun _ => .copyState))
        (.goto fun _ => .restoreProg))
  | .restoreProg =>
    .pop .ptmp (fun v ob =>
        match ob with
        | none => { v with flag := false }
        | some b => { v with flag := true, b0 := b })
      (.branch (fun v => v.flag)
        (.push .prog (fun v => v.b0) (.goto fun _ => .restoreProg))
        (.goto fun _ => .stepLoop))
  | .clean i =>
    .pop (drainStack i) (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (.goto fun _ => .clean i)
        (if h : i.val + 1 < 12 then
          .goto fun _ => .clean ⟨i.val + 1, h⟩
        else
          .push .out (fun v => v.res) (.load (fun _ => uVar0) .halt)))

private def univTM : FinTM2 where
  K := UK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := ULab
  main := .parseY
  σ := UVar
  initialState := uVar0
  m := uProg

/- ## Verification of univTM -/

private def mkUStk
    (sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR : List Bool) :
    UK → List Bool
  | .inp => sInp
  | .out => sOut
  | .y => sY
  | .w => sW
  | .prog => sProg
  | .ptmp => sPtmp
  | .xrev => sXrev
  | .m => sM
  | .wrev => sWrev
  | .len => sLen
  | .ltmp => sLtmp
  | .sL => sL
  | .sR => sR

private lemma mkUStk_inp (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .inp = a := rfl
private lemma mkUStk_out (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .out = b := rfl
private lemma mkUStk_y (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .y = c := rfl
private lemma mkUStk_w (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .w = d := rfl
private lemma mkUStk_prog (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .prog = e := rfl
private lemma mkUStk_ptmp (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .ptmp = f := rfl
private lemma mkUStk_xrev (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .xrev = g := rfl
private lemma mkUStk_m (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .m = h := rfl
private lemma mkUStk_wrev (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .wrev = i := rfl
private lemma mkUStk_len (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .len = j := rfl
private lemma mkUStk_ltmp (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .ltmp = k := rfl
private lemma mkUStk_sL (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .sL = l := rfl
private lemma mkUStk_sR (a b c d e f g h i j k l m : List Bool) :
    mkUStk a b c d e f g h i j k l m .sR = m := rfl

private lemma mkUStk_ext {S₁ S₂ : UK → List Bool} (h : ∀ k, S₁ k = S₂ k) : S₁ = S₂ :=
  funext h

private lemma upd_inp (sInp sInp' sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .inp sInp' =
      mkUStk sInp' sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_out (sInp sOut sOut' sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .out sOut' =
      mkUStk sInp sOut' sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_y (sInp sOut sY sY' sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .y sY' =
      mkUStk sInp sOut sY' sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_w (sInp sOut sY sW sW' sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .w sW' =
      mkUStk sInp sOut sY sW' sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_prog (sInp sOut sY sW sProg sProg' sPtmp sXrev sM sWrev sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .prog sProg' =
      mkUStk sInp sOut sY sW sProg' sPtmp sXrev sM sWrev sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_ptmp (sInp sOut sY sW sProg sPtmp sPtmp' sXrev sM sWrev sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .ptmp sPtmp' =
      mkUStk sInp sOut sY sW sProg sPtmp' sXrev sM sWrev sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_xrev (sInp sOut sY sW sProg sPtmp sXrev sXrev' sM sWrev sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .xrev sXrev' =
      mkUStk sInp sOut sY sW sProg sPtmp sXrev' sM sWrev sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_m (sInp sOut sY sW sProg sPtmp sXrev sM sM' sWrev sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .m sM' =
      mkUStk sInp sOut sY sW sProg sPtmp sXrev sM' sWrev sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_wrev (sInp sOut sY sW sProg sPtmp sXrev sM sWrev sWrev' sLen sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .wrev sWrev' =
      mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev' sLen sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_len (sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLen' sLtmp sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .len sLen' =
      mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen' sLtmp sL sR := by
  funext k; cases k <;> rfl

private lemma upd_ltmp (sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sLtmp' sL sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .ltmp sLtmp' =
      mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp' sL sR := by
  funext k; cases k <;> rfl

private lemma upd_sL (sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sL' sR : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .sL sL' =
      mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL' sR := by
  funext k; cases k <;> rfl

private lemma upd_sR (sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR sR' : List Bool) :
    Function.update (mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR) .sR sR' =
      mkUStk sInp sOut sY sW sProg sPtmp sXrev sM sWrev sLen sLtmp sL sR' := by
  funext k; cases k <;> rfl

/- ### Prop-valued reachability wrapper for clean proofs -/

private abbrev UCfg := TM2.Cfg (fun _ : UK => Bool) ULab UVar

private def ReachesInU (a b : UCfg) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step uProg) a (some b) m)

private lemma reachesInU_refl (a : UCfg) : ReachesInU a a 0 :=
  ⟨evalRefl a⟩

private lemma reachesInU_step {a b : UCfg} (h : TM2.step uProg a = some b) :
    ReachesInU a b 1 :=
  ⟨evalStep h⟩

private lemma reachesInU_weaken {a b : UCfg} {m m' : ℕ}
    (h : ReachesInU a b m) (hle : m ≤ m') : ReachesInU a b m' :=
  let ⟨e⟩ := h; ⟨evalWeaken e hle⟩

private lemma reachesInU_trans {a b c : UCfg} {m₁ m₂ : ℕ}
    (h₁ : ReachesInU a b m₁) (h₂ : ReachesInU b c m₂) :
    ReachesInU a c (m₁ + m₂) :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨evalTrans e₁ e₂⟩

private def uHalt (res : Bool) : UCfg :=
  ⟨none, uVar0, mkUStk [] [res] [] [] [] [] [] [] [] [] [] [] []⟩

private lemma uHalt_eq_haltList (res : Bool) : uHalt res = haltList univTM [res] := by
  dsimp only [uHalt, haltList, univTM]
  congr 1
  funext k
  cases k <;> rfl

/- ### Cleanup lemma -/

private def sumDrain (S : UK → List Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if h : 11 - n < 12 then
      (S (drainStack ⟨11 - n, h⟩)).length + 1 + sumDrain S n
    else 0

private lemma drainStack_inj : Function.Injective drainStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private lemma drainStack_ne_out (i : Fin 12) : drainStack i ≠ .out := by
  fin_cases i <;> intro h <;> cases h

private lemma sumDrain_update_other (S : UK → List Bool) (k : Fin 12) :
    ∀ n : ℕ, 12 - n > k.val →
      sumDrain (Function.update S (drainStack k) []) n = sumDrain S n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [sumDrain]
    have hlt : 11 - n < 12 := by omega
    rw [dif_pos hlt, dif_pos hlt]
    have hne : drainStack ⟨11 - n, hlt⟩ ≠ drainStack k := fun heq => by
      have := congrArg Fin.val (drainStack_inj heq)
      dsimp only at this
      omega
    rw [Function.update_of_ne hne, sumDrain_update_other S k n (by omega)]

private lemma eval_clean_single (i : Fin 12) (v : UVar) (S : UK → List Bool) :
    ∀ (l : List Bool), S (drainStack i) = l →
      ∃ v' : UVar, v'.res = v.res ∧
        ReachesInU ⟨some (.clean i), v, S⟩
          ⟨some (.clean i), v', Function.update S (drainStack i) []⟩ l.length
  | [], h => by
    have hupd : Function.update S (drainStack i) [] = S := by
      funext k
      by_cases hk : k = drainStack i
      · subst hk; rw [Function.update_self, h]
      · rw [Function.update_of_ne hk]
    rw [hupd]
    exact ⟨v, rfl, reachesInU_refl _⟩
  | b :: rest, h => by
    have hstep : TM2.step uProg ⟨some (.clean i), v, S⟩ =
        some ⟨some (.clean i), { v with flag := true }, Function.update S (drainStack i) rest⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, h, List.head?_cons,
        Option.isSome_some, List.tail_cons, cond_true]
    obtain ⟨v', hv', hrest⟩ := eval_clean_single i { v with flag := true }
      (Function.update S (drainStack i) rest) rest (by simp)
    rw [Function.update_idem] at hrest
    refine ⟨v', hv', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma eval_clean_rem :
    ∀ (rem : ℕ) (hrem : rem < 12) (v : UVar) (S : UK → List Bool),
      S .out = [] →
      (∀ j : Fin 12, j.val < 11 - rem → S (drainStack j) = []) →
      ReachesInU ⟨some (.clean ⟨11 - rem, by omega⟩), v, S⟩ (uHalt v.res)
        (sumDrain S (rem + 1))
  | 0, _, v, S, hout, hprev => by
    have hk : (11 - 0 : ℕ) = 11 := rfl
    obtain ⟨v1, hv1, h1⟩ := eval_clean_single ⟨11, by omega⟩ v S (S (drainStack ⟨11, by omega⟩)) rfl
    set S1 := Function.update S (drainStack ⟨11, by omega⟩) []
    have hS1_empty : S1 (drainStack ⟨11, by omega⟩) = [] := by simp [S1]
    have hstep : TM2.step uProg ⟨some (.clean ⟨11, by omega⟩), v1, S1⟩ = some (uHalt v.res) := by
      simp only [TM2.step, uProg, TM2.stepAux, hS1_empty, List.head?_nil,
        Option.isSome_none, List.tail_nil, cond_false, show ¬ (11 + 1 < 12) by omega, dif_neg,
        not_false_eq_true, hv1]
      dsimp only [uHalt]
      congr 2
      funext u
      have hS1u : ∀ j : Fin 12, S1 (drainStack j) = [] := by
        intro j
        by_cases hj11 : j.val = 11
        · have hjeq : j = ⟨11, by omega⟩ := Fin.ext hj11
          rw [hjeq]; exact hS1_empty
        · have hne : drainStack j ≠ drainStack ⟨11, by omega⟩ := fun heq => by
            have := congrArg Fin.val (drainStack_inj heq); dsimp only at this; omega
          dsimp only [S1]; rw [Function.update_of_ne hne]; exact hprev j (by omega)
      cases u with
      | out =>
        have hS1out : S1 .out = [] := by
          dsimp only [S1]; rw [Function.update_of_ne (drainStack_ne_out _).symm]; exact hout
        simp only [Function.update_self, mkUStk_out]
        rw [Function.update_of_ne (drainStack_ne_out _).symm, hS1out]
      | inp =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 0
      | y =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 1
      | w =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 2
      | prog =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 3
      | ptmp =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 4
      | xrev =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 5
      | m =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 6
      | wrev =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 7
      | len =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 8
      | ltmp =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 9
      | sL =>
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simpa [mkUStk, drainStack] using hS1u 10
      | sR =>
        rw [Function.update_of_ne (by decide)]
        simp [drainStack, mkUStk]
    simp only [sumDrain, Nat.sub_zero, show (11 : ℕ) < 12 by omega, ↓reduceDIte, add_zero]
    exact reachesInU_trans h1 (reachesInU_step hstep)
  | rem + 1, hrem, v, S, hout, hprev => by
    set k : Fin 12 := ⟨11 - (rem + 1), by omega⟩
    obtain ⟨v1, hv1, h1⟩ := eval_clean_single k v S (S (drainStack k)) rfl
    set S1 := Function.update S (drainStack k) []
    have hS1_empty : S1 (drainStack k) = [] := by simp [S1]
    have hS1_out : S1 .out = [] := by
      dsimp only [S1]; rw [Function.update_of_ne (drainStack_ne_out k).symm]; exact hout
    have hnext : k.val + 1 < 12 := by dsimp only [k]; omega
    have hknext : (⟨k.val + 1, hnext⟩ : Fin 12) = ⟨11 - rem, by omega⟩ := by
      apply Fin.ext; dsimp only [k]; omega
    have hstep : TM2.step uProg ⟨some (.clean k), v1, S1⟩ =
        some ⟨some (.clean ⟨11 - rem, by omega⟩), { v1 with flag := false }, S1⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, hS1_empty, List.head?_nil,
        Option.isSome_none, List.tail_nil, cond_false, dif_pos hnext, hknext]
      congr 2
      funext u
      by_cases hu : u = drainStack k
      · subst hu; simp [hS1_empty]
      · simp [hu]
    have hprev1 : ∀ j : Fin 12, j.val < 11 - rem → S1 (drainStack j) = [] := by
      intro j hj
      by_cases hjk : j.val = k.val
      · have hjeq : j = k := Fin.ext hjk
        subst hjeq; exact hS1_empty
      · have hne : drainStack j ≠ drainStack k := fun heq => by
          have := drainStack_inj heq; omega
        dsimp only [S1]; rw [Function.update_of_ne hne]
        exact hprev j (by dsimp only [k] at hjk ⊢; omega)
    have hih := eval_clean_rem rem (by omega) { v1 with flag := false } S1 hS1_out hprev1
    have hres : uHalt ({ v1 with flag := false } : UVar).res = uHalt v.res := congrArg uHalt hv1
    rw [hres] at hih
    have hsum : sumDrain S (rem + 2) = (S (drainStack k)).length + 1 + sumDrain S1 (rem + 1) := by
      conv_lhs => unfold sumDrain
      rw [dif_pos (by omega : 11 - (rem + 1) < 12)]
      rw [sumDrain_update_other S k (rem + 1) (by dsimp only [k]; omega)]
    rw [hsum]
    exact reachesInU_weaken (reachesInU_trans (reachesInU_trans h1 (reachesInU_step hstep)) hih) (by omega)

private lemma sumDrain_12_eq (S : UK → List Bool) :
    sumDrain S 12 =
      (S .inp).length + (S .y).length + (S .w).length + (S .prog).length +
      (S .ptmp).length + (S .xrev).length + (S .m).length + (S .wrev).length +
      (S .len).length + (S .ltmp).length + (S .sL).length + (S .sR).length + 12 := by
  simp only [sumDrain, drainStack, Nat.reduceSub, Nat.reduceLT, ↓reduceDIte]
  omega

private lemma eval_clean (v : UVar) (S : UK → List Bool) (hout : S .out = []) :
    ReachesInU ⟨some (.clean 0), v, S⟩ (uHalt v.res)
      ((S .inp).length + (S .y).length + (S .w).length + (S .prog).length +
       (S .ptmp).length + (S .xrev).length + (S .m).length + (S .wrev).length +
       (S .len).length + (S .ltmp).length + (S .sL).length + (S .sR).length + 12) := by
  rw [← sumDrain_12_eq]
  exact eval_clean_rem 11 (by omega) v S hout (fun j hj => by omega)

/- ### Phase 1: parseY, revY, parseW, revW -/

private lemma eval_parseY (y rest acc : List Bool) (v : UVar) :
    ∃ v' : UVar,
      ReachesInU
        ⟨some .parseY, v, mkUStk (delimit (bitEncode y) ++ rest) [] [] [] [] acc [] [] [] [] [] [] []⟩
        ⟨some .revY, v', mkUStk rest [] [] [] [] (y.reverse ++ acc) [] [] [] [] [] [] []⟩
        (y.length + 1) := by
  induction y generalizing acc v with
  | nil =>
    have hstep : TM2.step uProg
        ⟨some .parseY, v, mkUStk (false :: rest) [] [] [] [] acc [] [] [] [] [] [] []⟩ =
        some ⟨some .revY, { v with flag := false }, mkUStk rest [] [] [] [] acc [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_inp, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, upd_inp, cond_false]
    exact ⟨_, reachesInU_step hstep⟩
  | cons b t ih =>
    have hstep : TM2.step uProg
        ⟨some .parseY, v, mkUStk (delimit (bitEncode (b :: t)) ++ rest) [] [] [] [] acc [] [] [] [] [] [] []⟩ =
        some ⟨some .parseY, { { v with flag := true } with b0 := b },
          mkUStk (delimit (bitEncode t) ++ rest) [] [] [] [] (b :: acc) [] [] [] [] [] [] []⟩ := by
      rw [delimit_bitEncode_cons]
      simp only [List.cons_append, TM2.step, uProg, TM2.stepAux, mkUStk_inp, mkUStk_ptmp, 
        List.head?_cons, List.tail_cons, upd_inp, upd_ptmp, cond_true, Option.getD_some]
    obtain ⟨v', hrest⟩ := ih (b :: acc) { { v with flag := true } with b0 := b }
    have hrev : t.reverse ++ (b :: acc) = (b :: t).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma eval_revY (sInp src dst : List Bool) (v : UVar) :
    ∃ v' : UVar,
      ReachesInU
        ⟨some .revY, v, mkUStk sInp [] dst [] [] src [] [] [] [] [] [] []⟩
        ⟨some .parseW, v', mkUStk sInp [] (src.reverse ++ dst) [] [] [] [] [] [] [] [] [] []⟩
        (src.length + 1) := by
  induction src generalizing dst v with
  | nil =>
    have hstep : TM2.step uProg
        ⟨some .revY, v, mkUStk sInp [] dst [] [] [] [] [] [] [] [] [] []⟩ =
        some ⟨some .parseW, { v with flag := false }, mkUStk sInp [] dst [] [] [] [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_y, mkUStk_ptmp, List.head?_nil,
        List.tail_nil, upd_ptmp, cond_false]
    exact ⟨_, reachesInU_step hstep⟩
  | cons b t ih =>
    have hstep : TM2.step uProg
        ⟨some .revY, v, mkUStk sInp [] dst [] [] (b :: t) [] [] [] [] [] [] []⟩ =
        some ⟨some .revY, { v with flag := true, b0 := b },
          mkUStk sInp [] (b :: dst) [] [] t [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_y, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, upd_ptmp, upd_y, cond_true]
    obtain ⟨v', hrest⟩ := ih (b :: dst) { v with flag := true, b0 := b }
    have hrev : t.reverse ++ (b :: dst) = (b :: t).reverse ++ dst := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma eval_parseW (W sY acc : List Bool) (v : UVar) :
    ∃ v' : UVar,
      ReachesInU
        ⟨some .parseW, v, mkUStk (bitEncode W) [] sY [] [] acc [] [] [] [] [] [] []⟩
        ⟨some .revW, v', mkUStk [] [] sY [] [] (W.reverse ++ acc) [] [] [] [] [] [] []⟩
        (W.length + 1) := by
  induction W generalizing acc v with
  | nil =>
    have hstep : TM2.step uProg
        ⟨some .parseW, v, mkUStk [] [] sY [] [] acc [] [] [] [] [] [] []⟩ =
        some ⟨some .revW, { v with flag := false }, mkUStk [] [] sY [] [] acc [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_inp, mkUStk_ptmp, List.head?_nil,
        List.tail_nil, upd_inp, cond_false]
    exact ⟨_, reachesInU_step hstep⟩
  | cons b t ih =>
    have hstep : TM2.step uProg
        ⟨some .parseW, v, mkUStk (bitEncode (b :: t)) [] sY [] [] acc [] [] [] [] [] [] []⟩ =
        some ⟨some .parseW, { { v with flag := true } with b0 := b },
          mkUStk (bitEncode t) [] sY [] [] (b :: acc) [] [] [] [] [] [] []⟩ := by
      rw [bitEncode_listBool_cons]
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_inp, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, upd_inp, upd_ptmp, cond_true, Option.getD_some]
    obtain ⟨v', hrest⟩ := ih (b :: acc) { { v with flag := true } with b0 := b }
    have hrev : t.reverse ++ (b :: acc) = (b :: t).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma eval_revW (sY src dst : List Bool) (v : UVar) :
    ∃ v' : UVar,
      ReachesInU
        ⟨some .revW, v, mkUStk [] [] sY dst [] src [] [] [] [] [] [] []⟩
        ⟨some .undelProg, v', mkUStk [] [] sY (src.reverse ++ dst) [] [] [] [] [] [] [] [] []⟩
        (src.length + 1) := by
  induction src generalizing dst v with
  | nil =>
    have hstep : TM2.step uProg
        ⟨some .revW, v, mkUStk [] [] sY dst [] [] [] [] [] [] [] [] []⟩ =
        some ⟨some .undelProg, { v with flag := false }, mkUStk [] [] sY dst [] [] [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_w, mkUStk_ptmp, List.head?_nil,
        List.tail_nil, upd_ptmp, cond_false]
    exact ⟨_, reachesInU_step hstep⟩
  | cons b t ih =>
    have hstep : TM2.step uProg
        ⟨some .revW, v, mkUStk [] [] sY dst [] (b :: t) [] [] [] [] [] [] []⟩ =
        some ⟨some .revW, { v with flag := true, b0 := b },
          mkUStk [] [] sY (b :: dst) [] t [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_w, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, upd_ptmp, upd_w, cond_true]
    obtain ⟨v', hrest⟩ := ih (b :: dst) { v with flag := true, b0 := b }
    have hrev : t.reverse ++ (b :: dst) = (b :: t).reverse ++ dst := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

/- ### Phase 2: undelProg, revProg, undelX, undelM, undelW -/

private lemma eval_undelProg (sY sW acc : List Bool) (v : UVar) :
    match undelimit sY with
    | some (a, rest) =>
      ∃ v' : UVar,
        ReachesInU
          ⟨some .undelProg, v, mkUStk [] [] sY sW [] acc [] [] [] [] [] [] []⟩
          ⟨some .revProg, v', mkUStk [] [] rest sW [] (a.reverse ++ acc) [] [] [] [] [] [] []⟩
          (a.length + 1)
    | none =>
      ∃ (v' : UVar) (pt : List Bool), v'.res = false ∧ pt.length ≤ sY.length + acc.length ∧
        ReachesInU
          ⟨some .undelProg, v, mkUStk [] [] sY sW [] acc [] [] [] [] [] [] []⟩
          ⟨some (.clean 0), v', mkUStk [] [] [] sW [] pt [] [] [] [] [] [] []⟩
          (sY.length + 1) := by
  match sY with
  | [] =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelProg, v, mkUStk [] [] [] sW [] acc [] [] [] [] [] [] []⟩ =
        some ⟨some (.clean 0), { { v with flag := false, b1 := false } with res := false },
          mkUStk [] [] [] sW [] acc [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_y, mkUStk_ptmp, List.head?_nil,
        List.tail_nil, upd_y, cond_false]
    exact ⟨_, acc, rfl, by omega, reachesInU_step hstep⟩
  | false :: rest =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelProg, v, mkUStk [] [] (false :: rest) sW [] acc [] [] [] [] [] [] []⟩ =
        some ⟨some .revProg, { v with flag := false, b1 := true },
          mkUStk [] [] rest sW [] acc [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_y, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, upd_y, cond_false, cond_true]
    exact ⟨_, reachesInU_step hstep⟩
  | true :: [] =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelProg, v, mkUStk [] [] [true] sW [] acc [] [] [] [] [] [] []⟩ =
        some ⟨some (.clean 0), { { { v with flag := true } with flag := false } with res := false },
          mkUStk [] [] [] sW [] acc [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_y, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, List.head?_nil, List.tail_nil, upd_y, cond_true, cond_false]
    exact ⟨_, acc, rfl, by simp, reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
  | true :: b :: rest =>
    have hstep : TM2.step uProg
        ⟨some .undelProg, v, mkUStk [] [] (true :: b :: rest) sW [] acc [] [] [] [] [] [] []⟩ =
        some ⟨some .undelProg, { { v with flag := true } with flag := true, b0 := b },
          mkUStk [] [] rest sW [] (b :: acc) [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_y, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, upd_y, upd_ptmp, cond_true]
    have hih := eval_undelProg rest sW (b :: acc) { { v with flag := true } with flag := true, b0 := b }
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at hih
      obtain ⟨v', pt, hres, hpt, hreach⟩ := hih
      refine ⟨v', pt, hres, by simp only [List.length_cons] at hpt ⊢; omega,
        reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩
    | some p =>
      rcases p with ⟨a, r⟩
      rw [hu] at hih
      obtain ⟨v', hreach⟩ := hih
      have hrev : a.reverse ++ (b :: acc) = (b :: a).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at hreach
      exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩

private lemma eval_revProg (sY sW src dst : List Bool) (v : UVar) :
    ∃ v' : UVar,
      ReachesInU
        ⟨some .revProg, v, mkUStk [] [] sY sW dst src [] [] [] [] [] [] []⟩
        ⟨some .undelX, v', mkUStk [] [] sY sW (src.reverse ++ dst) [] [] [] [] [] [] [] []⟩
        (src.length + 1) := by
  induction src generalizing dst v with
  | nil =>
    have hstep : TM2.step uProg
        ⟨some .revProg, v, mkUStk [] [] sY sW dst [] [] [] [] [] [] [] []⟩ =
        some ⟨some .undelX, { v with flag := false }, mkUStk [] [] sY sW dst [] [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, List.head?_nil,
        List.tail_nil, upd_ptmp, cond_false]
    exact ⟨_, reachesInU_step hstep⟩
  | cons b t ih =>
    have hstep : TM2.step uProg
        ⟨some .revProg, v, mkUStk [] [] sY sW dst (b :: t) [] [] [] [] [] [] []⟩ =
        some ⟨some .revProg, { v with flag := true, b0 := b },
          mkUStk [] [] sY sW (b :: dst) t [] [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, upd_ptmp, upd_prog, cond_true]
    obtain ⟨v', hrest⟩ := ih (b :: dst) { v with flag := true, b0 := b }
    have hrev : t.reverse ++ (b :: dst) = (b :: t).reverse ++ dst := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma eval_undelX (sY sW sProg acc : List Bool) (v : UVar) :
    match undelimit sY with
    | some (a, rest) =>
      ∃ v' : UVar,
        ReachesInU
          ⟨some .undelX, v, mkUStk [] [] sY sW sProg [] acc [] [] [] [] [] []⟩
          ⟨some .undelM, v', mkUStk [] [] rest sW sProg [] (a.reverse ++ acc) [] [] [] [] [] []⟩
          (a.length + 1)
    | none =>
      ∃ (v' : UVar) (xr : List Bool), v'.res = false ∧ xr.length ≤ sY.length + acc.length ∧
        ReachesInU
          ⟨some .undelX, v, mkUStk [] [] sY sW sProg [] acc [] [] [] [] [] []⟩
          ⟨some (.clean 0), v', mkUStk [] [] [] sW sProg [] xr [] [] [] [] [] []⟩
          (sY.length + 1) := by
  match sY with
  | [] =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelX, v, mkUStk [] [] [] sW sProg [] acc [] [] [] [] [] []⟩ =
        some ⟨some (.clean 0), { { v with flag := false, b1 := false } with res := false },
          mkUStk [] [] [] sW sProg [] acc [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_y, mkUStk_xrev, List.head?_nil,
        List.tail_nil, upd_y, cond_false]
    exact ⟨_, acc, rfl, by omega, reachesInU_step hstep⟩
  | false :: rest =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelX, v, mkUStk [] [] (false :: rest) sW sProg [] acc [] [] [] [] [] []⟩ =
        some ⟨some .undelM, { v with flag := false, b1 := true },
          mkUStk [] [] rest sW sProg [] acc [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_y, mkUStk_xrev, List.head?_cons,
        List.tail_cons, upd_y, cond_false, cond_true]
    exact ⟨_, reachesInU_step hstep⟩
  | true :: [] =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelX, v, mkUStk [] [] [true] sW sProg [] acc [] [] [] [] [] []⟩ =
        some ⟨some (.clean 0), { { { v with flag := true } with flag := false } with res := false },
          mkUStk [] [] [] sW sProg [] acc [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_y, mkUStk_xrev, List.head?_cons,
        List.tail_cons, List.head?_nil, List.tail_nil, upd_y, cond_true, cond_false]
    exact ⟨_, acc, rfl, by simp, reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
  | true :: b :: rest =>
    have hstep : TM2.step uProg
        ⟨some .undelX, v, mkUStk [] [] (true :: b :: rest) sW sProg [] acc [] [] [] [] [] []⟩ =
        some ⟨some .undelX, { { v with flag := true } with flag := true, b0 := b },
          mkUStk [] [] rest sW sProg [] (b :: acc) [] [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_y, mkUStk_xrev, List.head?_cons,
        List.tail_cons, upd_y, upd_xrev, cond_true]
    have hih := eval_undelX rest sW sProg (b :: acc) { { v with flag := true } with flag := true, b0 := b }
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at hih
      obtain ⟨v', xr, hres, hxr, hreach⟩ := hih
      refine ⟨v', xr, hres, by simp only [List.length_cons] at hxr ⊢; omega,
        reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩
    | some p =>
      rcases p with ⟨a, r⟩
      rw [hu] at hih
      obtain ⟨v', hreach⟩ := hih
      have hrev : a.reverse ++ (b :: acc) = (b :: a).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at hreach
      exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩

private lemma eval_undelM (sY sW sProg sXrev acc : List Bool) (v : UVar) :
    match undelimit sY with
    | some (a, rest) =>
      ∃ v' : UVar,
        ReachesInU
          ⟨some .undelM, v, mkUStk [] [] sY sW sProg [] sXrev acc [] [] [] [] []⟩
          ⟨some .undelW, v', mkUStk [] [] rest sW sProg [] sXrev (a.reverse ++ acc) [] [] [] [] []⟩
          (a.length + 1)
    | none =>
      ∃ (v' : UVar) (ms : List Bool), v'.res = false ∧ ms.length ≤ sY.length + acc.length ∧
        ReachesInU
          ⟨some .undelM, v, mkUStk [] [] sY sW sProg [] sXrev acc [] [] [] [] []⟩
          ⟨some (.clean 0), v', mkUStk [] [] [] sW sProg [] sXrev ms [] [] [] [] []⟩
          (sY.length + 1) := by
  match sY with
  | [] =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelM, v, mkUStk [] [] [] sW sProg [] sXrev acc [] [] [] [] []⟩ =
        some ⟨some (.clean 0), { { v with flag := false, b1 := false } with res := false },
          mkUStk [] [] [] sW sProg [] sXrev acc [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_y, mkUStk_m, List.head?_nil,
        List.tail_nil, upd_y, cond_false]
    exact ⟨_, acc, rfl, by omega, reachesInU_step hstep⟩
  | false :: rest =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelM, v, mkUStk [] [] (false :: rest) sW sProg [] sXrev acc [] [] [] [] []⟩ =
        some ⟨some .undelW, { v with flag := false, b1 := true },
          mkUStk [] [] rest sW sProg [] sXrev acc [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_y, mkUStk_m, List.head?_cons,
        List.tail_cons, upd_y, cond_false, cond_true]
    exact ⟨_, reachesInU_step hstep⟩
  | true :: [] =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelM, v, mkUStk [] [] [true] sW sProg [] sXrev acc [] [] [] [] []⟩ =
        some ⟨some (.clean 0), { { { v with flag := true } with flag := false } with res := false },
          mkUStk [] [] [] sW sProg [] sXrev acc [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_y, mkUStk_m, List.head?_cons,
        List.tail_cons, List.head?_nil, List.tail_nil, upd_y, cond_true, cond_false]
    exact ⟨_, acc, rfl, by simp, reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
  | true :: b :: rest =>
    have hstep : TM2.step uProg
        ⟨some .undelM, v, mkUStk [] [] (true :: b :: rest) sW sProg [] sXrev acc [] [] [] [] []⟩ =
        some ⟨some .undelM, { { v with flag := true } with flag := true, b0 := b },
          mkUStk [] [] rest sW sProg [] sXrev (b :: acc) [] [] [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_y, mkUStk_m, List.head?_cons,
        List.tail_cons, upd_y, upd_m, cond_true]
    have hih := eval_undelM rest sW sProg sXrev (b :: acc) { { v with flag := true } with flag := true, b0 := b }
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at hih
      obtain ⟨v', ms, hres, hms, hreach⟩ := hih
      refine ⟨v', ms, hres, by simp only [List.length_cons] at hms ⊢; omega,
        reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩
    | some p =>
      rcases p with ⟨a, r⟩
      rw [hu] at hih
      obtain ⟨v', hreach⟩ := hih
      have hrev : a.reverse ++ (b :: acc) = (b :: a).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at hreach
      exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩

private lemma eval_undelW (sY sW sProg sXrev sM accW accL : List Bool) (v : UVar) :
    match undelimit sW with
    | some (a, rest) =>
      ∃ v' : UVar,
        ReachesInU
          ⟨some .undelW, v, mkUStk [] [] sY sW sProg [] sXrev sM accW accL [] [] []⟩
          ⟨some .checkLen, v',
            mkUStk [] [] sY rest sProg [] sXrev sM (a.reverse ++ accW)
              (List.replicate a.length false ++ accL) [] [] []⟩
          (a.length + 1)
    | none =>
      ∃ (v' : UVar) (wr ln : List Bool), v'.res = false ∧
        wr.length ≤ sW.length + accW.length ∧ ln.length ≤ sW.length + accL.length ∧
        ReachesInU
          ⟨some .undelW, v, mkUStk [] [] sY sW sProg [] sXrev sM accW accL [] [] []⟩
          ⟨some (.clean 0), v', mkUStk [] [] sY [] sProg [] sXrev sM wr ln [] [] []⟩
          (sW.length + 1) := by
  match sW with
  | [] =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelW, v, mkUStk [] [] sY [] sProg [] sXrev sM accW accL [] [] []⟩ =
        some ⟨some (.clean 0), { { v with flag := false, b1 := false } with res := false },
          mkUStk [] [] sY [] sProg [] sXrev sM accW accL [] [] []⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_w, mkUStk_wrev, List.head?_nil,
        List.tail_nil, upd_w, cond_false]
    exact ⟨_, accW, accL, rfl, by omega, by omega, reachesInU_step hstep⟩
  | false :: rest =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelW, v, mkUStk [] [] sY (false :: rest) sProg [] sXrev sM accW accL [] [] []⟩ =
        some ⟨some .checkLen, { v with flag := false, b1 := true },
          mkUStk [] [] sY rest sProg [] sXrev sM accW accL [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_w, mkUStk_wrev, List.head?_cons,
        List.tail_cons, upd_w, cond_false, cond_true]
    exact ⟨_, reachesInU_step hstep⟩
  | true :: [] =>
    simp only [undelimit]
    have hstep : TM2.step uProg
        ⟨some .undelW, v, mkUStk [] [] sY [true] sProg [] sXrev sM accW accL [] [] []⟩ =
        some ⟨some (.clean 0), { { { v with flag := true } with flag := false } with res := false },
          mkUStk [] [] sY [] sProg [] sXrev sM accW accL [] [] []⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_w, mkUStk_wrev, List.head?_cons,
        List.tail_cons, List.head?_nil, List.tail_nil, upd_w, cond_true, cond_false]
    exact ⟨_, accW, accL, rfl, by simp, by simp, reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
  | true :: b :: rest =>
    have hstep : TM2.step uProg
        ⟨some .undelW, v, mkUStk [] [] sY (true :: b :: rest) sProg [] sXrev sM accW accL [] [] []⟩ =
        some ⟨some .undelW, { { v with flag := true } with flag := true, b0 := b },
          mkUStk [] [] sY rest sProg [] sXrev sM (b :: accW) (false :: accL) [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_w, mkUStk_wrev, mkUStk_len, List.head?_cons,
        List.tail_cons, upd_w, upd_wrev, upd_len, cond_true]
    have hih := eval_undelW sY rest sProg sXrev sM (b :: accW) (false :: accL)
      { { v with flag := true } with flag := true, b0 := b }
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at hih
      obtain ⟨v', wr, ln, hres, hwr, hln, hreach⟩ := hih
      refine ⟨v', wr, ln, hres, by simp only [List.length_cons] at hwr ⊢; omega,
        by simp only [List.length_cons] at hln ⊢; omega,
        reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩
    | some p =>
      rcases p with ⟨a, r⟩
      rw [hu] at hih
      obtain ⟨v', hreach⟩ := hih
      have hrev : a.reverse ++ (b :: accW) = (b :: a).reverse ++ accW := by
        simp [List.reverse_cons, List.append_assoc]
      have hrep : List.replicate a.length false ++ (false :: accL) =
          List.replicate (b :: a).length false ++ accL := by
        simp [List.replicate_succ', List.append_assoc]
      rw [hrev, hrep] at hreach
      exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩

/- ### Phase 3: checkLen (w.length ≤ 2 ^ m.length via repeated halving) -/

private lemma eval_halveLoop (sY sW sProg sXrev sM sWrev : List Bool) :
    ∀ (sLen sLtmp : List Bool) (v : UVar),
      ∃ (v' : UVar) (lt' : List Bool),
        lt'.length = (sLen.length + 1) / 2 + sLtmp.length ∧
        ReachesInU
          ⟨some .halveLoop, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev sLen sLtmp [] []⟩
          ⟨some .moveBack, v', mkUStk [] [] sY sW sProg [] sXrev sM sWrev [] lt' [] []⟩
          ((sLen.length + 1) / 2 + 1)
  | [], sLtmp, v => by
    have hstep : TM2.step uProg
        ⟨some .halveLoop, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev [] sLtmp [] []⟩ =
        some ⟨some .moveBack, { v with flag := false },
          mkUStk [] [] sY sW sProg [] sXrev sM sWrev [] sLtmp [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, List.head?_nil,
        List.tail_nil, Option.isSome_none, upd_len, cond_false]
    exact ⟨_, sLtmp, by simp, reachesInU_step hstep⟩
  | [a], sLtmp, v => by
    have hstep1 : TM2.step uProg
        ⟨some .halveLoop, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev [a] sLtmp [] []⟩ =
        some ⟨some .halveLoop, { v with flag := true },
          mkUStk [] [] sY sW sProg [] sXrev sM sWrev [] (false :: sLtmp) [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, mkUStk_ltmp, List.head?_cons,
        List.tail_cons, List.tail_nil, Option.isSome_some, upd_len, upd_ltmp, cond_true]
    have hstep2 : TM2.step uProg
        ⟨some .halveLoop, { v with flag := true },
          mkUStk [] [] sY sW sProg [] sXrev sM sWrev [] (false :: sLtmp) [] []⟩ =
        some ⟨some .moveBack, { { v with flag := true } with flag := false },
          mkUStk [] [] sY sW sProg [] sXrev sM sWrev [] (false :: sLtmp) [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, List.head?_nil,
        List.tail_nil, Option.isSome_none, upd_len, cond_false]
    exact ⟨_, false :: sLtmp, by simp; omega,
      reachesInU_weaken (reachesInU_trans (reachesInU_step hstep1) (reachesInU_step hstep2)) (by simp)⟩
  | a :: b :: rest, sLtmp, v => by
    have hstep : TM2.step uProg
        ⟨some .halveLoop, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev (a :: b :: rest) sLtmp [] []⟩ =
        some ⟨some .halveLoop, { v with flag := true },
          mkUStk [] [] sY sW sProg [] sXrev sM sWrev rest (false :: sLtmp) [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, mkUStk_ltmp, List.head?_cons,
        List.tail_cons, Option.isSome_some, upd_len, upd_ltmp, cond_true]
    obtain ⟨v', lt', hlt', hrest⟩ := eval_halveLoop sY sW sProg sXrev sM sWrev rest (false :: sLtmp)
      { v with flag := true }
    refine ⟨v', lt', ?_, reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩
    simp only [List.length_cons] at hlt' ⊢
    omega

private lemma eval_moveBack (sY sW sProg sXrev sM sWrev : List Bool) :
    ∀ (sLen sLtmp : List Bool) (v : UVar),
      ∃ (v' : UVar) (ln' : List Bool),
        ln'.length = sLtmp.length + sLen.length ∧
        ReachesInU
          ⟨some .moveBack, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev sLen sLtmp [] []⟩
          ⟨some .checkLen, v', mkUStk [] [] sY sW sProg [] sXrev sM sWrev ln' [] [] []⟩
          (sLtmp.length + 1)
  | sLen, [], v => by
    have hstep : TM2.step uProg
        ⟨some .moveBack, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev sLen [] [] []⟩ =
        some ⟨some .checkLen, { v with flag := false },
          mkUStk [] [] sY sW sProg [] sXrev sM sWrev sLen [] [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_ltmp, List.head?_nil,
        List.tail_nil, Option.isSome_none, upd_ltmp, cond_false]
    exact ⟨_, sLen, by simp, reachesInU_step hstep⟩
  | sLen, a :: t, v => by
    have hstep : TM2.step uProg
        ⟨some .moveBack, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev sLen (a :: t) [] []⟩ =
        some ⟨some .moveBack, { v with flag := true },
          mkUStk [] [] sY sW sProg [] sXrev sM sWrev (false :: sLen) t [] []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_ltmp, mkUStk_len, List.head?_cons,
        List.tail_cons, Option.isSome_some, upd_ltmp, upd_len, cond_true]
    obtain ⟨v', ln', hln', hrest⟩ := eval_moveBack sY sW sProg sXrev sM sWrev (false :: sLen) t
      { v with flag := true }
    refine ⟨v', ln', by simp only [List.length_cons] at hln' ⊢; omega,
      reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma eval_checkLen (sY sW sProg sXrev sWrev : List Bool) :
    ∀ (sM sLen : List Bool) (v : UVar),
      if sLen.length ≤ 2 ^ sM.length then
        ∃ (v' : UVar) (m' : List Bool), m'.length ≤ sM.length ∧
          ReachesInU
            ⟨some .checkLen, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev sLen [] [] []⟩
            ⟨some .buildW, v', mkUStk [] [] sY sW sProg [] sXrev m' sWrev [] [] [] []⟩
            (6 * sLen.length + 1)
      else
        ∃ (v' : UVar) (ln' : List Bool), v'.res = false ∧ ln'.length ≤ sLen.length ∧
          ReachesInU
            ⟨some .checkLen, v, mkUStk [] [] sY sW sProg [] sXrev sM sWrev sLen [] [] []⟩
            ⟨some (.clean 0), v', mkUStk [] [] sY sW sProg [] sXrev [] sWrev ln' [] [] []⟩
            (6 * sLen.length + 1) := by
  intro sM
  induction sM with
  | nil =>
    intro sLen v
    match sLen with
    | [] =>
      simp only [List.length_nil, pow_zero, Nat.zero_le, ↓reduceIte]
      have hstep : TM2.step uProg
          ⟨some .checkLen, v, mkUStk [] [] sY sW sProg [] sXrev [] sWrev [] [] [] []⟩ =
          some ⟨some .buildW, { v with flag := false },
            mkUStk [] [] sY sW sProg [] sXrev [] sWrev [] [] [] []⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, List.head?_nil,
          List.tail_nil, Option.isSome_none, upd_len, cond_false]
      exact ⟨_, [], le_rfl, reachesInU_weaken (reachesInU_step hstep) (by omega)⟩
    | [a] =>
      simp only [List.length_singleton, List.length_nil, pow_zero, le_rfl, ↓reduceIte]
      have hstep : TM2.step uProg
          ⟨some .checkLen, v, mkUStk [] [] sY sW sProg [] sXrev [] sWrev [a] [] [] []⟩ =
          some ⟨some .buildW, { { v with flag := true } with flag := false },
            mkUStk [] [] sY sW sProg [] sXrev [] sWrev [] [] [] []⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, List.head?_cons,
          List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some, Option.isSome_none,
          upd_len, cond_true, cond_false]
      exact ⟨_, [], le_rfl, reachesInU_weaken (reachesInU_step hstep) (by omega)⟩
    | a :: b :: rest =>
      have hgt : ¬ ((a :: b :: rest : List Bool).length ≤ 2 ^ ([] : List Bool).length) := by simp
      rw [if_neg hgt]
      have hstep : TM2.step uProg
          ⟨some .checkLen, v, mkUStk [] [] sY sW sProg [] sXrev [] sWrev (a :: b :: rest) [] [] []⟩ =
          some ⟨some (.clean 0),
            { { { { v with flag := true } with flag := true } with flag := false } with res := false },
            mkUStk [] [] sY sW sProg [] sXrev [] sWrev rest [] [] []⟩ := by
        simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_len, mkUStk_m,
          List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some,
          Option.isSome_none, upd_len, upd_m, cond_true, cond_false]
      exact ⟨_, rest, rfl, by simp; omega, reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
  | cons bm tm ih =>
    intro sLen v
    match sLen with
    | [] =>
      have hle : ([] : List Bool).length ≤ 2 ^ (bm :: tm).length := by simp
      rw [if_pos hle]
      have hstep : TM2.step uProg
          ⟨some .checkLen, v, mkUStk [] [] sY sW sProg [] sXrev (bm :: tm) sWrev [] [] [] []⟩ =
          some ⟨some .buildW, { v with flag := false },
            mkUStk [] [] sY sW sProg [] sXrev (bm :: tm) sWrev [] [] [] []⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, List.head?_nil,
          List.tail_nil, Option.isSome_none, upd_len, cond_false]
      exact ⟨_, bm :: tm, le_rfl, reachesInU_weaken (reachesInU_step hstep) (by omega)⟩
    | [a] =>
      have hle : ([a] : List Bool).length ≤ 2 ^ (bm :: tm).length := by
        simp only [List.length_singleton]
        exact Nat.one_le_pow _ _ (by omega)
      rw [if_pos hle]
      have hstep : TM2.step uProg
          ⟨some .checkLen, v, mkUStk [] [] sY sW sProg [] sXrev (bm :: tm) sWrev [a] [] [] []⟩ =
          some ⟨some .buildW, { { v with flag := true } with flag := false },
            mkUStk [] [] sY sW sProg [] sXrev (bm :: tm) sWrev [] [] [] []⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, List.head?_cons,
          List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some, Option.isSome_none,
          upd_len, cond_true, cond_false]
      exact ⟨_, bm :: tm, le_rfl, reachesInU_weaken (reachesInU_step hstep) (by omega)⟩
    | a :: b :: rest =>
      have hstep : TM2.step uProg
          ⟨some .checkLen, v, mkUStk [] [] sY sW sProg [] sXrev (bm :: tm) sWrev (a :: b :: rest) [] [] []⟩ =
          some ⟨some .halveLoop,
            { { { v with flag := true } with flag := true } with flag := true },
            mkUStk [] [] sY sW sProg [] sXrev tm sWrev rest [false] [] []⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, mkUStk_m, mkUStk_ltmp, List.head?_cons,
          List.tail_cons, Option.isSome_some, upd_len, upd_m, upd_ltmp, cond_true]
      obtain ⟨v1, lt1, hlt1, hr1⟩ := eval_halveLoop sY sW sProg sXrev tm sWrev rest [false]
        { { { v with flag := true } with flag := true } with flag := true }
      obtain ⟨v2, ln2, hln2, hr2⟩ := eval_moveBack sY sW sProg sXrev tm sWrev [] lt1 v1
      have hlen2 : ln2.length = (rest.length + 1) / 2 + 1 := by
        simp only [List.length_nil, add_zero, List.length_singleton] at hln2 hlt1
        omega
      have hiff : (a :: b :: rest).length ≤ 2 ^ (bm :: tm).length ↔ ln2.length ≤ 2 ^ tm.length := by
        simp only [List.length_cons, pow_succ]
        omega
      have hih := ih ln2 v2
      have hstepSum :
          1 + ((rest.length + 1) / 2 + 1) + (lt1.length + 1) + (6 * ln2.length + 1) ≤
            6 * (a :: b :: rest).length + 1 := by
        simp only [List.length_cons] at hlt1 ⊢
        omega
      by_cases hcond : (a :: b :: rest).length ≤ 2 ^ (bm :: tm).length
      · rw [if_pos hcond]
        rw [if_pos (hiff.mp hcond)] at hih
        obtain ⟨v3, m3, hm3, hr3⟩ := hih
        refine ⟨v3, m3, by simp only [List.length_cons]; omega,
          reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep) hr1) hr2) hr3) hstepSum⟩
      · rw [if_neg hcond]
        rw [if_neg (fun h => hcond (hiff.mpr h))] at hih
        obtain ⟨v3, ln3, hres3, hln3, hr3⟩ := hih
        refine ⟨v3, ln3, hres3, by simp only [List.length_cons]; omega,
          reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep) hr1) hr2) hr3) hstepSum⟩

/- ### Phase 4: buildW and buildX -/

private lemma eval_buildW (sY sW sProg sXrev sM : List Bool) :
    ∀ (wrev acc : List Bool) (v : UVar),
      ∃ v' : UVar,
        ReachesInU
          ⟨some .buildW, v, mkUStk [] [] sY sW sProg [] sXrev sM wrev [] [] acc []⟩
          ⟨some .buildX, v', mkUStk [] [] sY sW sProg [] sXrev sM [] [] []
            (false :: (bitEncode wrev.reverse ++ acc)) []⟩
          (wrev.length + 1)
  | [], acc, v => by
    have hstep : TM2.step uProg
        ⟨some .buildW, v, mkUStk [] [] sY sW sProg [] sXrev sM [] [] [] acc []⟩ =
        some ⟨some .buildX, { v with flag := false },
          mkUStk [] [] sY sW sProg [] sXrev sM [] [] [] (false :: acc) []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_wrev, mkUStk_sL, List.head?_nil,
        List.tail_nil, upd_wrev, upd_sL, cond_false]
    exact ⟨_, reachesInU_step hstep⟩
  | b :: t, acc, v => by
    have hstep : TM2.step uProg
        ⟨some .buildW, v, mkUStk [] [] sY sW sProg [] sXrev sM (b :: t) [] [] acc []⟩ =
        some ⟨some .buildW, { v with flag := true, b0 := b },
          mkUStk [] [] sY sW sProg [] sXrev sM t [] [] (true :: b :: false :: acc) []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_wrev, mkUStk_sL, List.head?_cons,
        List.tail_cons, upd_wrev, upd_sL, cond_true]
    obtain ⟨v', hrest⟩ := eval_buildW sY sW sProg sXrev sM t (true :: b :: false :: acc)
      { v with flag := true, b0 := b }
    have hbe : bitEncode (b :: t).reverse ++ acc = bitEncode t.reverse ++ (true :: b :: false :: acc) := by
      have hcat : ∀ l₁ l₂ : List Bool, bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
        intro l₁ l₂
        induction l₁ with
        | nil => rfl
        | cons x xs ih =>
          rw [List.cons_append, bitEncode_listBool_cons, bitEncode_listBool_cons, ih]
          rfl
      rw [List.reverse_cons, hcat, List.append_assoc]
      rfl
    rw [← hbe] at hrest
    exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma delimit_append_eq (a b : List Bool) :
    delimit (a ++ b) = (a.flatMap (fun c => [true, c])) ++ delimit b := by
  induction a with
  | nil => rfl
  | cons c t ih =>
    simp [List.cons_append, delimit, List.flatMap_cons, ih]

private lemma delimit_bitEncode_append (x₁ x₂ : List Bool) :
    delimit (bitEncode (x₁ ++ x₂)) =
      (x₁.flatMap (fun b => [true, true, true, b, true, false])) ++ delimit (bitEncode x₂) := by
  induction x₁ with
  | nil => rfl
  | cons b t ih =>
    rw [List.cons_append, delimit_bitEncode_cons, ih]
    simp [List.flatMap_cons]

private lemma eval_buildX (sY sW sProg sM : List Bool) :
    ∀ (xrev acc : List Bool) (v : UVar),
      ∃ v' : UVar,
        ReachesInU
          ⟨some .buildX, v, mkUStk [] [] sY sW sProg [] xrev sM [] [] [] acc []⟩
          ⟨some .stepLoop, v', mkUStk [] [] sY sW sProg [] [] sM [] [] []
            (xrev.reverse.flatMap (fun b => [true, true, true, b, true, false]) ++ acc) []⟩
          (xrev.length + 1)
  | [], acc, v => by
    have hstep : TM2.step uProg
        ⟨some .buildX, v, mkUStk [] [] sY sW sProg [] [] sM [] [] [] acc []⟩ =
        some ⟨some .stepLoop, { v with flag := false },
          mkUStk [] [] sY sW sProg [] [] sM [] [] [] acc []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_xrev, mkUStk_sL, List.head?_nil,
        List.tail_nil, upd_xrev, cond_false]
    exact ⟨_, reachesInU_step hstep⟩
  | b :: t, acc, v => by
    have hstep : TM2.step uProg
        ⟨some .buildX, v, mkUStk [] [] sY sW sProg [] (b :: t) sM [] [] [] acc []⟩ =
        some ⟨some .buildX, { v with flag := true, b0 := b },
          mkUStk [] [] sY sW sProg [] t sM [] [] []
            (true :: true :: true :: b :: true :: false :: acc) []⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_xrev, mkUStk_sL, List.head?_cons,
        List.tail_cons, upd_xrev, upd_sL, cond_true]
    obtain ⟨v', hrest⟩ := eval_buildX sY sW sProg sM t
      (true :: true :: true :: b :: true :: false :: acc) { v with flag := true, b0 := b }
    have hfm :
        (b :: t).reverse.flatMap (fun c => [true, true, true, c, true, false]) ++ acc =
        t.reverse.flatMap (fun c => [true, true, true, c, true, false]) ++
          (true :: true :: true :: b :: true :: false :: acc) := by
      rw [List.reverse_cons, List.flatMap_append]
      simp [List.append_assoc]
    rw [← hfm] at hrest
    exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma delimit_bitEncode_eq (x : List Bool) :
    delimit (bitEncode x) = x.flatMap (fun b => [true, true, true, b, true, false]) ++ [false] := by
  have h := delimit_bitEncode_append x []
  simpa [delimit_bitEncode_nil] using h

/- ### Phase 5: stepLoop (Universal S2M interpreter) -/

private def skipRunsFn : ℕ → List Bool → Option (List Bool)
  | 0, p => some p
  | k + 1, p => (skipRun p).bind (skipRunsFn k)

private lemma skipRun_length_lt {p p' : List Bool} (h : skipRun p = some p') :
    p'.length < p.length := by
  induction p with
  | nil => cases h
  | cons b t ih =>
    cases b with
    | false =>
      simp only [skipRun, Option.some.injEq] at h
      subst h
      simp
    | true =>
      simp only [skipRun] at h
      have := ih h
      simp only [List.length_cons]
      omega

private lemma skipRunsFn_length_le : ∀ (k : ℕ) {p p' : List Bool},
    skipRunsFn k p = some p' → p'.length + k ≤ p.length
  | 0, p, p', h => by
    simp only [skipRunsFn, Option.some.injEq] at h
    subst h
    omega
  | k + 1, p, p', h => by
    simp only [skipRunsFn, Option.bind_eq_some_iff] at h
    rcases h with ⟨p1, h1, h2⟩
    have hl1 := skipRun_length_lt h1
    have hl2 := skipRunsFn_length_le k h2
    omega

private lemma readRunAux_spec : ∀ (p : List Bool) (acc : ℕ) {q' : ℕ} {p' : List Bool},
    readRunAux acc p = some (q', p') →
      q' = acc + (p.length - p'.length - 1) ∧ p'.length < p.length
  | [], _, _, _, h => by cases h
  | false :: t, acc, q', p', h => by
    simp only [readRunAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | true :: t, acc, q', p', h => by
    simp only [readRunAux] at h
    have ⟨hq, hlt⟩ := readRunAux_spec t (acc + 1) h
    simp only [List.length_cons]
    omega

private lemma eval_skipRuns_aux (sY sW sM sLen sL sR : List Bool) (prog₀ : List Bool) :
    ∀ (p pt : List Bool) (c : Fin 4) (v : UVar),
      v.cnt = c → pt.reverse ++ p = prog₀ →
      match skipRunsFn c.val p with
      | some p' =>
        ∃ (v' : UVar) (pt' : List Bool),
          pt'.reverse ++ p' = prog₀ ∧
          ReachesInU
            ⟨some .skipRuns, v, mkUStk [] [] sY sW p pt [] sM [] sLen [] sL sR⟩
            ⟨some .seekInstr, v', mkUStk [] [] sY sW p' pt' [] sM [] sLen [] sL sR⟩
            (p.length - p'.length + 1)
      | none =>
        ∃ (v' : UVar) (p' pt' : List Bool), v'.res = false ∧
          pt'.reverse ++ p' = prog₀ ∧
          ReachesInU
            ⟨some .skipRuns, v, mkUStk [] [] sY sW p pt [] sM [] sLen [] sL sR⟩
            ⟨some (.clean 0), v', mkUStk [] [] sY sW p' pt' [] sM [] sLen [] sL sR⟩
            (p.length + 1) := by
  intro p
  induction p with
  | nil =>
    intro pt c v hvc hinv
    fin_cases c <;> dsimp only at hvc
    · simp only [skipRunsFn]
      have hstep : TM2.step uProg
          ⟨some .skipRuns, v, mkUStk [] [] sY sW [] pt [] sM [] sLen [] sL sR⟩ =
          some ⟨some .seekInstr, v, mkUStk [] [] sY sW [] pt [] sM [] sLen [] sL sR⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, hvc]
        rfl
      exact ⟨v, pt, hinv, reachesInU_step hstep⟩
    · simp only [skipRunsFn, skipRun, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .skipRuns, v, mkUStk [] [] sY sW [] pt [] sM [] sLen [] sL sR⟩ =
          some ⟨some (.clean 0), { { v with flag := false } with res := false },
            mkUStk [] [] sY sW [] pt [] sM [] sLen [] sL sR⟩ := by
        simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
          mkUStk_prog, mkUStk_ptmp, hvc, List.head?_nil, List.tail_nil, upd_prog, cond_false]
        rfl
      exact ⟨_, [], pt, rfl, hinv, reachesInU_step hstep⟩
    · simp only [skipRunsFn, skipRun, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .skipRuns, v, mkUStk [] [] sY sW [] pt [] sM [] sLen [] sL sR⟩ =
          some ⟨some (.clean 0), { { v with flag := false } with res := false },
            mkUStk [] [] sY sW [] pt [] sM [] sLen [] sL sR⟩ := by
        simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
          mkUStk_prog, mkUStk_ptmp, hvc, List.head?_nil, List.tail_nil, upd_prog, cond_false]
        rfl
      exact ⟨_, [], pt, rfl, hinv, reachesInU_step hstep⟩
    · simp only [skipRunsFn, skipRun, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .skipRuns, v, mkUStk [] [] sY sW [] pt [] sM [] sLen [] sL sR⟩ =
          some ⟨some (.clean 0), { { v with flag := false } with res := false },
            mkUStk [] [] sY sW [] pt [] sM [] sLen [] sL sR⟩ := by
        simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
          mkUStk_prog, mkUStk_ptmp, hvc, List.head?_nil, List.tail_nil, upd_prog, cond_false]
        rfl
      exact ⟨_, [], pt, rfl, hinv, reachesInU_step hstep⟩
  | cons b t ih =>
    intro pt c v hvc hinv
    have hinv' : (b :: pt).reverse ++ t = prog₀ := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact hinv
    by_cases hc0 : c = 0
    · subst hc0
      simp only [skipRunsFn]
      have hstep : TM2.step uProg
          ⟨some .skipRuns, v, mkUStk [] [] sY sW (b :: t) pt [] sM [] sLen [] sL sR⟩ =
          some ⟨some .seekInstr, v, mkUStk [] [] sY sW (b :: t) pt [] sM [] sLen [] sL sR⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, hvc, decide_true, cond_true]
      exact ⟨v, pt, hinv, reachesInU_weaken (reachesInU_step hstep) (by omega)⟩
    · have hdec : (decCnt c).val = c.val - 1 := by
        fin_cases c
        · exact absurd rfl hc0
        · rfl
        · rfl
        · rfl
      have hcpos : 0 < c.val := by
        fin_cases c
        · exact absurd rfl hc0
        · decide
        · decide
        · decide
      have hskipEq : skipRunsFn c.val (b :: t) =
          if b then skipRunsFn c.val t else skipRunsFn (decCnt c).val t := by
        have hcs : c.val = (c.val - 1) + 1 := by omega
        conv_lhs => rw [hcs]
        cases b with
        | true =>
          simp only [skipRunsFn, skipRun, ↓reduceIte]
          conv_rhs => rw [hcs]
          rfl
        | false =>
          simp only [skipRunsFn, skipRun, Option.bind_some, Bool.false_eq_true, ↓reduceIte, hdec]
      rw [hskipEq]
      cases b with
      | true =>
        simp only [↓reduceIte]
        have hstep : TM2.step uProg
            ⟨some .skipRuns, v, mkUStk [] [] sY sW (true :: t) pt [] sM [] sLen [] sL sR⟩ =
            some ⟨some .skipRuns, { { v with b0 := true } with flag := true, b2 := true },
              mkUStk [] [] sY sW t (true :: pt) [] sM [] sLen [] sL sR⟩ := by
          simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, 
            hvc, decide_eq_false hc0, cond_false, List.head?_cons, List.tail_cons, upd_prog,
            upd_ptmp, cond_true]
        have hih := ih (true :: pt) c { { v with b0 := true } with flag := true, b2 := true } hvc hinv'
        cases hs : skipRunsFn c.val t with
        | none =>
          rw [hs] at hih
          obtain ⟨v', p', pt', hres, hinv2, hr⟩ := hih
          exact ⟨v', p', pt', hres, hinv2,
            reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr) (by simp; omega)⟩
        | some p' =>
          rw [hs] at hih
          obtain ⟨v', pt', hinv2, hr⟩ := hih
          have hle := skipRunsFn_length_le c.val hs
          exact ⟨v', pt', hinv2,
            reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr) (by simp; omega)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : TM2.step uProg
            ⟨some .skipRuns, v, mkUStk [] [] sY sW (false :: t) pt [] sM [] sLen [] sL sR⟩ =
            some ⟨some .skipRuns,
              { { { v with b0 := false } with flag := true, b2 := false } with cnt := decCnt c },
              mkUStk [] [] sY sW t (false :: pt) [] sM [] sLen [] sL sR⟩ := by
          simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, 
            hvc, decide_eq_false hc0, cond_false, List.head?_cons, List.tail_cons, upd_prog,
            upd_ptmp, cond_true]
        have hih := ih (false :: pt) (decCnt c)
          { { { v with b0 := false } with flag := true, b2 := false } with cnt := decCnt c }
          rfl hinv'
        cases hs : skipRunsFn (decCnt c).val t with
        | none =>
          rw [hs] at hih
          obtain ⟨v', p', pt', hres, hinv2, hr⟩ := hih
          exact ⟨v', p', pt', hres, hinv2,
            reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr) (by simp; omega)⟩
        | some p' =>
          rw [hs] at hih
          obtain ⟨v', pt', hinv2, hr⟩ := hih
          have hle := skipRunsFn_length_le (decCnt c).val hs
          exact ⟨v', pt', hinv2,
            reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr) (by simp; omega)⟩

private lemma eval_pickField_aux (sY sW sM sL sR : List Bool) (prog₀ : List Bool) :
    ∀ (p pt : List Bool) (c : Fin 4) (v : UVar),
      v.cnt = c → pt.reverse ++ p = prog₀ →
      match skipRunsFn c.val p with
      | some p' =>
        ∃ (v' : UVar) (pt' : List Bool),
          pt'.reverse ++ p' = prog₀ ∧
          ReachesInU
            ⟨some .pickField, v, mkUStk [] [] sY sW p pt [] sM [] [] [] sL sR⟩
            ⟨some .copyState, v', mkUStk [] [] sY sW p' pt' [] sM [] [] [] sL sR⟩
            (p.length - p'.length + 1)
      | none =>
        ∃ (v' : UVar) (p' pt' : List Bool), v'.res = false ∧
          pt'.reverse ++ p' = prog₀ ∧
          ReachesInU
            ⟨some .pickField, v, mkUStk [] [] sY sW p pt [] sM [] [] [] sL sR⟩
            ⟨some (.clean 0), v', mkUStk [] [] sY sW p' pt' [] sM [] [] [] sL sR⟩
            (p.length + 1) := by
  intro p
  induction p with
  | nil =>
    intro pt c v hvc hinv
    fin_cases c <;> dsimp only at hvc
    · simp only [skipRunsFn]
      have hstep : TM2.step uProg
          ⟨some .pickField, v, mkUStk [] [] sY sW [] pt [] sM [] [] [] sL sR⟩ =
          some ⟨some .copyState, v, mkUStk [] [] sY sW [] pt [] sM [] [] [] sL sR⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, hvc]
        rfl
      exact ⟨v, pt, hinv, reachesInU_step hstep⟩
    · simp only [skipRunsFn, skipRun, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .pickField, v, mkUStk [] [] sY sW [] pt [] sM [] [] [] sL sR⟩ =
          some ⟨some (.clean 0), { { v with flag := false } with res := false },
            mkUStk [] [] sY sW [] pt [] sM [] [] [] sL sR⟩ := by
        simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
          mkUStk_prog, mkUStk_ptmp, hvc, List.head?_nil, List.tail_nil, upd_prog, cond_false]
        rfl
      exact ⟨_, [], pt, rfl, hinv, reachesInU_step hstep⟩
    · simp only [skipRunsFn, skipRun, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .pickField, v, mkUStk [] [] sY sW [] pt [] sM [] [] [] sL sR⟩ =
          some ⟨some (.clean 0), { { v with flag := false } with res := false },
            mkUStk [] [] sY sW [] pt [] sM [] [] [] sL sR⟩ := by
        simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
          mkUStk_prog, mkUStk_ptmp, hvc, List.head?_nil, List.tail_nil, upd_prog, cond_false]
        rfl
      exact ⟨_, [], pt, rfl, hinv, reachesInU_step hstep⟩
    · simp only [skipRunsFn, skipRun, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .pickField, v, mkUStk [] [] sY sW [] pt [] sM [] [] [] sL sR⟩ =
          some ⟨some (.clean 0), { { v with flag := false } with res := false },
            mkUStk [] [] sY sW [] pt [] sM [] [] [] sL sR⟩ := by
        simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
          mkUStk_prog, mkUStk_ptmp, hvc, List.head?_nil, List.tail_nil, upd_prog, cond_false]
        rfl
      exact ⟨_, [], pt, rfl, hinv, reachesInU_step hstep⟩
  | cons b t ih =>
    intro pt c v hvc hinv
    have hinv' : (b :: pt).reverse ++ t = prog₀ := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact hinv
    by_cases hc0 : c = 0
    · subst hc0
      simp only [skipRunsFn]
      have hstep : TM2.step uProg
          ⟨some .pickField, v, mkUStk [] [] sY sW (b :: t) pt [] sM [] [] [] sL sR⟩ =
          some ⟨some .copyState, v, mkUStk [] [] sY sW (b :: t) pt [] sM [] [] [] sL sR⟩ := by
        simp only [TM2.step, uProg, TM2.stepAux, hvc, decide_true, cond_true]
      exact ⟨v, pt, hinv, reachesInU_weaken (reachesInU_step hstep) (by omega)⟩
    · have hdec : (decCnt c).val = c.val - 1 := by
        fin_cases c
        · exact absurd rfl hc0
        · rfl
        · rfl
        · rfl
      have hcpos : 0 < c.val := by
        fin_cases c
        · exact absurd rfl hc0
        · decide
        · decide
        · decide
      have hskipEq : skipRunsFn c.val (b :: t) =
          if b then skipRunsFn c.val t else skipRunsFn (decCnt c).val t := by
        have hcs : c.val = (c.val - 1) + 1 := by omega
        conv_lhs => rw [hcs]
        cases b with
        | true =>
          simp only [skipRunsFn, skipRun, ↓reduceIte]
          conv_rhs => rw [hcs]
          rfl
        | false =>
          simp only [skipRunsFn, skipRun, Option.bind_some, Bool.false_eq_true, ↓reduceIte, hdec]
      rw [hskipEq]
      cases b with
      | true =>
        simp only [↓reduceIte]
        have hstep : TM2.step uProg
            ⟨some .pickField, v, mkUStk [] [] sY sW (true :: t) pt [] sM [] [] [] sL sR⟩ =
            some ⟨some .pickField, { { v with b0 := true } with flag := true, b2 := true },
              mkUStk [] [] sY sW t (true :: pt) [] sM [] [] [] sL sR⟩ := by
          simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, 
            hvc, decide_eq_false hc0, cond_false, List.head?_cons, List.tail_cons, upd_prog,
            upd_ptmp, cond_true]
        have hih := ih (true :: pt) c { { v with b0 := true } with flag := true, b2 := true } hvc hinv'
        cases hs : skipRunsFn c.val t with
        | none =>
          rw [hs] at hih
          obtain ⟨v', p', pt', hres, hinv2, hr⟩ := hih
          exact ⟨v', p', pt', hres, hinv2,
            reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr) (by simp; omega)⟩
        | some p' =>
          rw [hs] at hih
          obtain ⟨v', pt', hinv2, hr⟩ := hih
          have hle := skipRunsFn_length_le c.val hs
          exact ⟨v', pt', hinv2,
            reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr) (by simp; omega)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : TM2.step uProg
            ⟨some .pickField, v, mkUStk [] [] sY sW (false :: t) pt [] sM [] [] [] sL sR⟩ =
            some ⟨some .pickField,
              { { { v with b0 := false } with flag := true, b2 := false } with cnt := decCnt c },
              mkUStk [] [] sY sW t (false :: pt) [] sM [] [] [] sL sR⟩ := by
          simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, 
            hvc, decide_eq_false hc0, cond_false, List.head?_cons, List.tail_cons, upd_prog,
            upd_ptmp, cond_true]
        have hih := ih (false :: pt) (decCnt c)
          { { { v with b0 := false } with flag := true, b2 := false } with cnt := decCnt c }
          rfl hinv'
        cases hs : skipRunsFn (decCnt c).val t with
        | none =>
          rw [hs] at hih
          obtain ⟨v', p', pt', hres, hinv2, hr⟩ := hih
          exact ⟨v', p', pt', hres, hinv2,
            reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr) (by simp; omega)⟩
        | some p' =>
          rw [hs] at hih
          obtain ⟨v', pt', hinv2, hr⟩ := hih
          have hle := skipRunsFn_length_le (decCnt c).val hs
          exact ⟨v', pt', hinv2,
            reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr) (by simp; omega)⟩

private lemma seekInstr_length_le : ∀ (q : ℕ) {p p' : List Bool},
    seekInstr q p = some p' → p'.length + 6 * q ≤ p.length
  | 0, p, p', h => by
    simp only [seekInstr, Option.some.injEq] at h
    subst h
    omega
  | q + 1, p, p', h => by
    simp only [seekInstr, Option.bind_eq_some_iff] at h
    rcases h with ⟨p1, h1, h2⟩
    match p with
    | _ :: _ :: _ :: r0 =>
      simp only [skipOneInstr, Option.bind_eq_some_iff] at h1
      rcases h1 with ⟨r1, hr1, r2, hr2, hr3⟩
      have hl1 := skipRun_length_lt hr1
      have hl2 := skipRun_length_lt hr2
      have hl3 := skipRun_length_lt hr3
      have hlq := seekInstr_length_le q h2
      simp only [List.length_cons]
      omega
    | [] | [_] | [_, _] => cases h1

private lemma eval_seekInstr_aux (sY sW sM sL sR : List Bool) (prog₀ : List Bool) :
    ∀ (q : ℕ) (p pt : List Bool) (v : UVar),
      pt.reverse ++ p = prog₀ →
      match seekInstr q p with
      | some p' =>
        ∃ (v' : UVar) (pt' : List Bool),
          pt'.reverse ++ p' = prog₀ ∧
          ReachesInU
            ⟨some .seekInstr, v, mkUStk [] [] sY sW p pt [] sM [] (List.replicate q true) [] sL sR⟩
            ⟨some .execInstr, v', mkUStk [] [] sY sW p' pt' [] sM [] [] [] sL sR⟩
            (2 * (p.length - p'.length) + 1)
      | none =>
        ∃ (v' : UVar) (p' pt' ln' : List Bool), v'.res = false ∧
          pt'.reverse ++ p' = prog₀ ∧ ln'.length ≤ q ∧
          ReachesInU
            ⟨some .seekInstr, v, mkUStk [] [] sY sW p pt [] sM [] (List.replicate q true) [] sL sR⟩
            ⟨some (.clean 0), v', mkUStk [] [] sY sW p' pt' [] sM [] ln' [] sL sR⟩
            (2 * p.length + 1) := by
  intro q
  induction q with
  | zero =>
    intro p pt v hinv
    simp only [seekInstr, List.replicate_zero]
    have hstep : TM2.step uProg
        ⟨some .seekInstr, v, mkUStk [] [] sY sW p pt [] sM [] [] [] sL sR⟩ =
        some ⟨some .execInstr, { v with flag := false },
          mkUStk [] [] sY sW p pt [] sM [] [] [] sL sR⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_len, List.head?_nil,
        List.tail_nil, Option.isSome_none, upd_len, cond_false]
    exact ⟨_, pt, hinv, reachesInU_weaken (reachesInU_step hstep) (by omega)⟩
  | succ q ih =>
    intro p pt v hinv
    match p with
    | [] =>
      simp only [seekInstr, skipOneInstr, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .seekInstr, v, mkUStk [] [] sY sW [] pt [] sM [] (List.replicate (q + 1) true) [] sL sR⟩ =
          some ⟨some (.clean 0), { { { v with flag := true } with flag := false } with res := false },
            mkUStk [] [] sY sW [] pt [] sM [] (List.replicate q true) [] sL sR⟩ := by
        simp only [List.replicate_succ, TM2.step, uProg, popProgToTmp,
          goFail, TM2.stepAux, mkUStk_len, mkUStk_prog, List.head?_cons, List.tail_cons,
          List.head?_nil, List.tail_nil, Option.isSome_some, upd_len, upd_prog, cond_true, cond_false]
      exact ⟨_, [], pt, List.replicate q true, rfl, hinv, by simp,
        reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
    | [b0] =>
      simp only [seekInstr, skipOneInstr, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .seekInstr, v, mkUStk [] [] sY sW [b0] pt [] sM [] (List.replicate (q + 1) true) [] sL sR⟩ =
          some ⟨some (.clean 0),
            { { { { v with flag := true } with flag := true, b2 := b0 } with flag := false } with res := false },
            mkUStk [] [] sY sW [] (b0 :: pt) [] sM [] (List.replicate q true) [] sL sR⟩ := by
        simp only [List.replicate_succ, TM2.step, uProg, popProgToTmp,
          goFail, TM2.stepAux, mkUStk_len, mkUStk_prog, mkUStk_ptmp, List.head?_cons,
          List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some, upd_len, upd_prog,
          upd_ptmp, cond_true, cond_false]
      have hinv' : (b0 :: pt).reverse ++ [] = prog₀ := by
        simpa [List.reverse_cons] using hinv
      exact ⟨_, [], b0 :: pt, List.replicate q true, rfl, hinv', by simp,
        reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
    | [b0, b1] =>
      simp only [seekInstr, skipOneInstr, Option.bind_none]
      have hstep : TM2.step uProg
          ⟨some .seekInstr, v, mkUStk [] [] sY sW [b0, b1] pt [] sM [] (List.replicate (q + 1) true) [] sL sR⟩ =
          some ⟨some (.clean 0),
            { { { { { v with flag := true } with flag := true, b2 := b0 } with flag := true, b2 := b1 } with flag := false } with res := false },
            mkUStk [] [] sY sW [] (b1 :: b0 :: pt) [] sM [] (List.replicate q true) [] sL sR⟩ := by
        simp only [List.replicate_succ, TM2.step, uProg, popProgToTmp,
          goFail, TM2.stepAux, mkUStk_len, mkUStk_prog, mkUStk_ptmp, List.head?_cons,
          List.tail_cons, List.head?_nil, List.tail_nil, Option.isSome_some, upd_len, upd_prog,
          upd_ptmp, cond_true, cond_false]
      have hinv' : (b1 :: b0 :: pt).reverse ++ [] = prog₀ := by
        simpa [List.reverse_cons, List.append_assoc] using hinv
      exact ⟨_, [], b1 :: b0 :: pt, List.replicate q true, rfl, hinv', by simp,
        reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
    | b0 :: b1 :: b2 :: r0 =>
      set v1 : UVar :=
        { { { { { v with flag := true } with flag := true, b2 := b0 } with flag := true, b2 := b1 } with flag := true, b2 := b2 } with cnt := 3 }
      have hstep : TM2.step uProg
          ⟨some .seekInstr, v, mkUStk [] [] sY sW (b0 :: b1 :: b2 :: r0) pt [] sM []
            (List.replicate (q + 1) true) [] sL sR⟩ =
          some ⟨some .skipRuns, v1,
            mkUStk [] [] sY sW r0 (b2 :: b1 :: b0 :: pt) [] sM []
              (List.replicate q true) [] sL sR⟩ := by
        simp only [List.replicate_succ, TM2.step, uProg, popProgToTmp,
          TM2.stepAux, mkUStk_len, mkUStk_prog, mkUStk_ptmp, List.head?_cons, List.tail_cons,
          Option.isSome_some, upd_len, upd_prog, upd_ptmp, cond_true, v1]
      have hinv1 : (b2 :: b1 :: b0 :: pt).reverse ++ r0 = prog₀ := by
        simpa [List.reverse_cons, List.append_assoc] using hinv
      have hskip := eval_skipRuns_aux sY sW sM (List.replicate q true) sL sR prog₀
        r0 (b2 :: b1 :: b0 :: pt) 3 v1 rfl hinv1
      change match skipRunsFn 3 r0 with
        | some p' => _
        | none => _ at hskip
      have hskipEq : skipOneInstr (b0 :: b1 :: b2 :: r0) = skipRunsFn 3 r0 := by
        simp [skipOneInstr, skipRunsFn]
      simp only [seekInstr, hskipEq]
      cases hs : skipRunsFn 3 r0 with
      | none =>
        rw [hs] at hskip
        simp only [Option.bind_none]
        obtain ⟨v2, p2, pt2, hres2, hinv2, hr2⟩ := hskip
        exact ⟨v2, p2, pt2, List.replicate q true, hres2, hinv2, by simp,
          reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hr2) (by simp; omega)⟩
      | some p1 =>
        rw [hs] at hskip
        simp only [Option.bind_some]
        obtain ⟨v2, pt2, hinv2, hr2⟩ := hskip
        have hl1 := skipRunsFn_length_le 3 hs
        have hih := ih p1 pt2 v2 hinv2
        cases hq : seekInstr q p1 with
        | none =>
          rw [hq] at hih
          obtain ⟨v3, p3, pt3, ln3, hres3, hinv3, hln3, hr3⟩ := hih
          exact ⟨v3, p3, pt3, ln3, hres3, hinv3, by omega,
            reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_step hstep) hr2) hr3)
              (by simp only [List.length_cons]; omega)⟩
        | some p' =>
          rw [hq] at hih
          obtain ⟨v3, pt3, hinv3, hr3⟩ := hih
          have hl2 := seekInstr_length_le q hq
          exact ⟨v3, pt3, hinv3,
            reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_step hstep) hr2) hr3)
              (by simp only [List.length_cons]; omega)⟩

private lemma eval_copyState_aux (sY sW sM sL sR : List Bool) (prog₀ : List Bool) :
    ∀ (p pt : List Bool) (acc : ℕ) (v : UVar),
      pt.reverse ++ p = prog₀ →
      match readRunAux acc p with
      | some (q', p') =>
        ∃ (v' : UVar) (pt' : List Bool),
          pt'.reverse ++ p' = prog₀ ∧ q' ≤ acc + p.length ∧
          ReachesInU
            ⟨some .copyState, v, mkUStk [] [] sY sW p pt [] sM [] (List.replicate acc true) [] sL sR⟩
            ⟨some .restoreProg, v', mkUStk [] [] sY sW p' pt' [] sM [] (List.replicate q' true) [] sL sR⟩
            (p.length - p'.length)
      | none =>
        ∃ (v' : UVar) (p' pt' ln' : List Bool), v'.res = false ∧
          pt'.reverse ++ p' = prog₀ ∧ ln'.length ≤ acc + p.length ∧
          ReachesInU
            ⟨some .copyState, v, mkUStk [] [] sY sW p pt [] sM [] (List.replicate acc true) [] sL sR⟩
            ⟨some (.clean 0), v', mkUStk [] [] sY sW p' pt' [] sM [] ln' [] sL sR⟩
            (p.length + 1) := by
  intro p
  induction p with
  | nil =>
    intro pt acc v hinv
    simp only [readRunAux]
    have hstep : TM2.step uProg
        ⟨some .copyState, v, mkUStk [] [] sY sW [] pt [] sM [] (List.replicate acc true) [] sL sR⟩ =
        some ⟨some (.clean 0), { { v with flag := false } with res := false },
          mkUStk [] [] sY sW [] pt [] sM [] (List.replicate acc true) [] sL sR⟩ := by
      simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, 
        List.head?_nil, List.tail_nil, upd_prog, cond_false]
    exact ⟨_, [], pt, List.replicate acc true, rfl, hinv, by simp, reachesInU_step hstep⟩
  | cons b t ih =>
    intro pt acc v hinv
    have hinv' : (b :: pt).reverse ++ t = prog₀ := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact hinv
    cases b with
    | false =>
      simp only [readRunAux]
      have hstep : TM2.step uProg
          ⟨some .copyState, v, mkUStk [] [] sY sW (false :: t) pt [] sM [] (List.replicate acc true) [] sL sR⟩ =
          some ⟨some .restoreProg, { { v with b0 := false } with flag := true, b2 := false },
            mkUStk [] [] sY sW t (false :: pt) [] sM [] (List.replicate acc true) [] sL sR⟩ := by
        simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, mkUStk_len, 
          List.head?_cons, List.tail_cons, upd_prog, upd_ptmp, cond_true, cond_false]
      exact ⟨_, false :: pt, hinv', by simp,
        reachesInU_weaken (reachesInU_step hstep) (by simp)⟩
    | true =>
      simp only [readRunAux]
      have hstep : TM2.step uProg
          ⟨some .copyState, v, mkUStk [] [] sY sW (true :: t) pt [] sM [] (List.replicate acc true) [] sL sR⟩ =
          some ⟨some .copyState, { { v with b0 := true } with flag := true, b2 := true },
            mkUStk [] [] sY sW t (true :: pt) [] sM [] (List.replicate (acc + 1) true) [] sL sR⟩ := by
        simp only [List.replicate_succ, TM2.step, uProg, popProgToTmp,
          TM2.stepAux, mkUStk_prog, mkUStk_ptmp, mkUStk_len, List.head?_cons, List.tail_cons, upd_prog, upd_ptmp, upd_len, cond_true]
      have hih := ih (true :: pt) (acc + 1) { { v with b0 := true } with flag := true, b2 := true } hinv'
      cases hr : readRunAux (acc + 1) t with
      | none =>
        rw [hr] at hih
        obtain ⟨v', p', pt', ln', hres, hinv2, hln, hreach⟩ := hih
        exact ⟨v', p', pt', ln', hres, hinv2, by simp only [List.length_cons]; omega,
          reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩
      | some res =>
        rcases res with ⟨q', p'⟩
        rw [hr] at hih
        obtain ⟨v', pt', hinv2, hq', hreach⟩ := hih
        have ⟨_, hlt⟩ := readRunAux_spec t (acc + 1) hr
        exact ⟨v', pt', hinv2, by simp only [List.length_cons]; omega,
          reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hreach) (by simp; omega)⟩

private lemma eval_restoreProg_aux (sY sW sM sLen sL sR : List Bool) :
    ∀ (pt p : List Bool) (v : UVar),
      ∃ v' : UVar,
        ReachesInU
          ⟨some .restoreProg, v, mkUStk [] [] sY sW p pt [] sM [] sLen [] sL sR⟩
          ⟨some .stepLoop, v', mkUStk [] [] sY sW (pt.reverse ++ p) [] [] sM [] sLen [] sL sR⟩
          (pt.length + 1)
  | [], p, v => by
    have hstep : TM2.step uProg
        ⟨some .restoreProg, v, mkUStk [] [] sY sW p [] [] sM [] sLen [] sL sR⟩ =
        some ⟨some .stepLoop, { v with flag := false },
          mkUStk [] [] sY sW p [] [] sM [] sLen [] sL sR⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, List.head?_nil,
        List.tail_nil, upd_ptmp, cond_false]
    exact ⟨_, reachesInU_step hstep⟩
  | b :: t, p, v => by
    have hstep : TM2.step uProg
        ⟨some .restoreProg, v, mkUStk [] [] sY sW p (b :: t) [] sM [] sLen [] sL sR⟩ =
        some ⟨some .restoreProg, { v with flag := true, b0 := b },
          mkUStk [] [] sY sW (b :: p) t [] sM [] sLen [] sL sR⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, List.head?_cons,
        List.tail_cons, upd_ptmp, upd_prog, cond_true]
    obtain ⟨v', hrest⟩ := eval_restoreProg_aux sY sW sM sLen sL sR t (b :: p)
      { v with flag := true, b0 := b }
    have hrev : t.reverse ++ (b :: p) = (b :: t).reverse ++ p := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact ⟨v', reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hrest) (by simp; omega)⟩

private lemma readField_eq_skip_read (idx : Fin 3) (r : List Bool) :
    readField idx r = (skipRunsFn idx.val r).bind (fun r' => (readRunAux 0 r').map Prod.fst) := by
  fin_cases idx <;> simp [readField, skipRunsFn, Option.bind_assoc]

private lemma eval_finish_field (sY sW sM sL sR prog₀ p pt : List Bool) (idx : Fin 3) (v : UVar)
    (hvc : v.cnt = ⟨idx.val, by omega⟩) (hinv : pt.reverse ++ p = prog₀) :
    match readField idx p with
    | some q' =>
      ∃ v' : UVar, q' ≤ prog₀.length ∧
        ReachesInU
          ⟨some .pickField, v, mkUStk [] [] sY sW p pt [] sM [] [] [] sL sR⟩
          ⟨some .stepLoop, v', mkUStk [] [] sY sW prog₀ [] [] sM [] (List.replicate q' true) [] sL sR⟩
          (p.length + prog₀.length + 3)
    | none =>
      ∃ (v' : UVar) (p' pt' ln' : List Bool), v'.res = false ∧
        pt'.reverse ++ p' = prog₀ ∧ ln'.length ≤ prog₀.length ∧
        ReachesInU
          ⟨some .pickField, v, mkUStk [] [] sY sW p pt [] sM [] [] [] sL sR⟩
          ⟨some (.clean 0), v', mkUStk [] [] sY sW p' pt' [] sM [] ln' [] sL sR⟩
          (2 * p.length + 2) := by
  have hpLe : p.length ≤ prog₀.length := by
    have := congrArg List.length hinv
    simp only [List.length_append, List.length_reverse] at this
    omega
  rw [readField_eq_skip_read]
  have hpick := eval_pickField_aux sY sW sM sL sR prog₀ p pt ⟨idx.val, by omega⟩ v hvc hinv
  cases hs : skipRunsFn idx.val p with
  | none =>
    rw [hs] at hpick
    simp only [Option.bind_none]
    obtain ⟨v1, p1, pt1, hres1, hinv1, hr1⟩ := hpick
    exact ⟨v1, p1, pt1, [], hres1, hinv1, by simp, reachesInU_weaken hr1 (by omega)⟩
  | some p1 =>
    rw [hs] at hpick
    simp only [Option.bind_some]
    obtain ⟨v1, pt1, hinv1, hr1⟩ := hpick
    have hl1 := skipRunsFn_length_le idx.val hs
    have hcopy := eval_copyState_aux sY sW sM sL sR prog₀ p1 pt1 0 v1 hinv1
    cases hc : readRunAux 0 p1 with
    | none =>
      rw [hc] at hcopy
      simp only [Option.map_none]
      obtain ⟨v2, p2, pt2, ln2, hres2, hinv2, hln2, hr2⟩ := hcopy
      exact ⟨v2, p2, pt2, ln2, hres2, hinv2, by omega,
        reachesInU_weaken (reachesInU_trans hr1 hr2) (by omega)⟩
    | some res =>
      rcases res with ⟨q', p2⟩
      rw [hc] at hcopy
      simp only [Option.map_some]
      obtain ⟨v2, pt2, hinv2, hq', hr2⟩ := hcopy
      have hpt2Le : pt2.length ≤ prog₀.length := by
        have := congrArg List.length hinv2
        simp only [List.length_append, List.length_reverse] at this
        omega
      obtain ⟨v3, hr3⟩ := eval_restoreProg_aux sY sW sM (List.replicate q' true) sL sR pt2 p2 v2
      rw [hinv2] at hr3
      exact ⟨v3, by omega,
        reachesInU_weaken (reachesInU_trans (reachesInU_trans hr1 hr2) hr3) (by omega)⟩

private lemma eval_finish_copy0 (sY sW sM sL sR prog₀ p pt : List Bool) (v : UVar)
    (hinv : pt.reverse ++ p = prog₀) :
    match readField 0 p with
    | some q' =>
      ∃ v' : UVar, q' ≤ prog₀.length ∧
        ReachesInU
          ⟨some .copyState, v, mkUStk [] [] sY sW p pt [] sM [] [] [] sL sR⟩
          ⟨some .stepLoop, v', mkUStk [] [] sY sW prog₀ [] [] sM [] (List.replicate q' true) [] sL sR⟩
          (p.length + prog₀.length + 2)
    | none =>
      ∃ (v' : UVar) (p' pt' ln' : List Bool), v'.res = false ∧
        pt'.reverse ++ p' = prog₀ ∧ ln'.length ≤ prog₀.length ∧
        ReachesInU
          ⟨some .copyState, v, mkUStk [] [] sY sW p pt [] sM [] [] [] sL sR⟩
          ⟨some (.clean 0), v', mkUStk [] [] sY sW p' pt' [] sM [] ln' [] sL sR⟩
          (p.length + 1) := by
  have hpLe : p.length ≤ prog₀.length := by
    have := congrArg List.length hinv
    simp only [List.length_append, List.length_reverse] at this
    omega
  simp only [readField]
  have hcopy := eval_copyState_aux sY sW sM sL sR prog₀ p pt 0 v hinv
  cases hc : readRunAux 0 p with
  | none =>
    rw [hc] at hcopy
    simp only [Option.map_none]
    obtain ⟨v2, p2, pt2, ln2, hres2, hinv2, hln2, hr2⟩ := hcopy
    exact ⟨v2, p2, pt2, ln2, hres2, hinv2, by omega, hr2⟩
  | some res =>
    rcases res with ⟨q', p2⟩
    rw [hc] at hcopy
    simp only [Option.map_some]
    obtain ⟨v2, pt2, hinv2, hq', hr2⟩ := hcopy
    have hpt2Le : pt2.length ≤ prog₀.length := by
      have := congrArg List.length hinv2
      simp only [List.length_append, List.length_reverse] at this
      omega
    obtain ⟨v3, hr3⟩ := eval_restoreProg_aux sY sW sM (List.replicate q' true) sL sR pt2 p2 v2
    rw [hinv2] at hr3
    exact ⟨v3, by omega, reachesInU_weaken (reachesInU_trans hr2 hr3) (by omega)⟩

private lemma eval_stepLoop (sY sM prog₀ : List Bool) :
    ∀ (fuel : List Bool) (q : ℕ) (sL sR : List Bool) (v : UVar),
      q ≤ prog₀.length →
      ReachesInU
        ⟨some .stepLoop, v, mkUStk [] [] sY fuel prog₀ [] [] sM [] (List.replicate q true) [] sL sR⟩
        (uHalt (evalProg prog₀ fuel.length q sL sR))
        ((fuel.length + 1) * (4 * prog₀.length + 10) +
          (sY.length + sM.length + fuel.length + 2 * prog₀.length + sL.length + sR.length + fuel.length + 15)) := by
  intro fuel
  induction fuel with
  | nil =>
    intro q sL sR v hq
    simp only [List.length_nil, evalProg]
    have hstep : TM2.step uProg
        ⟨some .stepLoop, v, mkUStk [] [] sY [] prog₀ [] [] sM [] (List.replicate q true) [] sL sR⟩ =
        some ⟨some (.clean 0), { { v with flag := false } with res := false },
          mkUStk [] [] sY [] prog₀ [] [] sM [] (List.replicate q true) [] sL sR⟩ := by
      simp only [TM2.step, uProg, goFail, TM2.stepAux, mkUStk_w, List.head?_nil,
        List.tail_nil, Option.isSome_none, upd_w, cond_false]
    have hcl := eval_clean { { v with flag := false } with res := false }
      (mkUStk [] [] sY [] prog₀ [] [] sM [] (List.replicate q true) [] sL sR) rfl
    simp only [mkUStk, List.length_nil, List.length_replicate] at hcl
    exact reachesInU_weaken (reachesInU_trans (reachesInU_step hstep) hcl) (by omega)
  | cons bf restFuel ih =>
    intro q sL sR v hq
    have hstep0 : TM2.step uProg
        ⟨some .stepLoop, v, mkUStk [] [] sY (bf :: restFuel) prog₀ [] [] sM []
          (List.replicate q true) [] sL sR⟩ =
        some ⟨some .seekInstr, { v with flag := true },
          mkUStk [] [] sY restFuel prog₀ [] [] sM [] (List.replicate q true) [] sL sR⟩ := by
      simp only [TM2.step, uProg, TM2.stepAux, mkUStk_w, List.head?_cons,
        List.tail_cons, Option.isSome_some, upd_w, cond_true]
    have hseek := eval_seekInstr_aux sY restFuel sM sL sR prog₀ q prog₀ [] { v with flag := true } rfl
    simp only [List.length_cons, evalProg]
    cases hs : seekInstr q prog₀ with
    | none =>
      rw [hs] at hseek
      dsimp only
      obtain ⟨v1, p1, pt1, ln1, hres1, hinv1, hln1, hr1⟩ := hseek
      have hlen1 : p1.length + pt1.length = prog₀.length := by
        have := congrArg List.length hinv1
        simp only [List.length_append, List.length_reverse] at this
        omega
      have hcl := eval_clean v1 (mkUStk [] [] sY restFuel p1 pt1 [] sM [] ln1 [] sL sR) rfl
      rw [hres1] at hcl
      simp only [mkUStk, List.length_nil] at hcl
      have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
          (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
      exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) hcl)
        (by rw [hmul]; omega)
    | some p1 =>
      rw [hs] at hseek
      obtain ⟨v1, pt1, hinv1, hr1⟩ := hseek
      have hp1Le : p1.length ≤ prog₀.length := by
        have := congrArg List.length hinv1
        simp only [List.length_append, List.length_reverse] at this
        omega
      rcases p1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
      · have hstepE : TM2.step uProg
            ⟨some .execInstr, v1, mkUStk [] [] sY restFuel [] pt1 [] sM [] [] [] sL sR⟩ =
            some ⟨some (.clean 0), { { v1 with flag := false } with res := false },
              mkUStk [] [] sY restFuel [] pt1 [] sM [] [] [] sL sR⟩ := by
          simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
            mkUStk_prog, List.head?_nil, List.tail_nil, upd_prog, cond_false]
        have hpt1Le : pt1.length = prog₀.length := by
          have := congrArg List.length hinv1; simpa using this
        have hcl := eval_clean { { v1 with flag := false } with res := false }
          (mkUStk [] [] sY restFuel [] pt1 [] sM [] [] [] sL sR) rfl
        simp only [mkUStk, List.length_nil] at hcl
        have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
            (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
        exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hcl)
          (by rw [hmul]; omega)
      · have hstepE : TM2.step uProg
            ⟨some .execInstr, v1, mkUStk [] [] sY restFuel [b0] pt1 [] sM [] [] [] sL sR⟩ =
            some ⟨some (.clean 0),
              { { { { v1 with b0 := b0 } with flag := true, b2 := b0 } with flag := false } with res := false },
              mkUStk [] [] sY restFuel [] (b0 :: pt1) [] sM [] [] [] sL sR⟩ := by
          simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
            mkUStk_prog, mkUStk_ptmp, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
            upd_prog, upd_ptmp, cond_true, cond_false]
        have hpt1Le : (b0 :: pt1).length = prog₀.length := by
          have := congrArg List.length hinv1; simp at this; omega
        have hcl := eval_clean
          { { { { v1 with b0 := b0 } with flag := true, b2 := b0 } with flag := false } with res := false }
          (mkUStk [] [] sY restFuel [] (b0 :: pt1) [] sM [] [] [] sL sR) rfl
        simp only [mkUStk, List.length_nil] at hcl
        have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
            (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
        exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hcl)
          (by rw [hmul]; omega)
      · have hstepE : TM2.step uProg
            ⟨some .execInstr, v1, mkUStk [] [] sY restFuel [b0, b1] pt1 [] sM [] [] [] sL sR⟩ =
            some ⟨some (.clean 0),
              { { { { { { v1 with b0 := b0 } with flag := true, b2 := b0 } with b1 := b1 } with flag := true, b2 := b1 } with flag := false } with res := false },
              mkUStk [] [] sY restFuel [] (b1 :: b0 :: pt1) [] sM [] [] [] sL sR⟩ := by
          simp only [TM2.step, uProg, popProgToTmp, goFail, TM2.stepAux,
            mkUStk_prog, mkUStk_ptmp, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
            upd_prog, upd_ptmp, cond_true, cond_false]
        have hpt1Le : (b1 :: b0 :: pt1).length = prog₀.length := by
          have := congrArg List.length hinv1; simp at this; omega
        have hcl := eval_clean
          { { { { { { v1 with b0 := b0 } with flag := true, b2 := b0 } with b1 := b1 } with flag := true, b2 := b1 } with flag := false } with res := false }
          (mkUStk [] [] sY restFuel [] (b1 :: b0 :: pt1) [] sM [] [] [] sL sR) rfl
        simp only [mkUStk, List.length_nil] at hcl
        have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
            (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
        exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hcl)
          (by rw [hmul]; omega)
      · have hinv2 : (b2 :: b1 :: b0 :: pt1).reverse ++ rest = prog₀ := by
          simpa [List.reverse_cons, List.append_assoc] using hinv1
        have hlen2 : rest.length + (b2 :: b1 :: b0 :: pt1).length = prog₀.length := by
          have := congrArg List.length hinv2
          simp only [List.length_append, List.length_reverse] at this
          omega
        cases b0 with
        | false =>
          cases b1 with
          | false =>
            cases b2 with
            | false =>
              have hstepE : TM2.step uProg
                  ⟨some .execInstr, v1, mkUStk [] [] sY restFuel (false :: false :: false :: rest) pt1 [] sM [] [] [] sL sR⟩ =
                  some ⟨some (.clean 0),
                    { { { { { v1 with b0 := false } with flag := true, b2 := false } with b1 := false } with flag := true, b2 := false } with flag := true, b2 := false, res := true },
                    mkUStk [] [] sY restFuel rest (false :: false :: false :: pt1) [] sM [] [] [] sL sR⟩ := by
                simp only [TM2.step, uProg, popProgToTmp, goAccept,
                  TM2.stepAux, mkUStk_prog, mkUStk_ptmp, mkUStk_sL, mkUStk_sR, List.head?_cons, List.tail_cons, upd_prog, upd_ptmp,
                  cond_true, cond_false]
              have hcl := eval_clean
                { { { { { v1 with b0 := false } with flag := true, b2 := false } with b1 := false } with flag := true, b2 := false } with flag := true, b2 := false, res := true }
                (mkUStk [] [] sY restFuel rest (false :: false :: false :: pt1) [] sM [] [] [] sL sR) rfl
              simp only [mkUStk, List.length_nil] at hcl
              have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                  (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
              exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hcl)
                (by rw [hmul]; omega)
            | true =>
              have hstepE : TM2.step uProg
                  ⟨some .execInstr, v1, mkUStk [] [] sY restFuel (false :: false :: true :: rest) pt1 [] sM [] [] [] sL sR⟩ =
                  some ⟨some (.clean 0),
                    { { { { { v1 with b0 := false } with flag := true, b2 := false } with b1 := false } with flag := true, b2 := false } with flag := true, b2 := true, res := false },
                    mkUStk [] [] sY restFuel rest (true :: false :: false :: pt1) [] sM [] [] [] sL sR⟩ := by
                simp only [TM2.step, uProg, popProgToTmp, goFail,
                  TM2.stepAux, mkUStk_prog, mkUStk_ptmp, List.head?_cons, List.tail_cons, upd_prog, upd_ptmp,
                  cond_true, cond_false]
              have hcl := eval_clean
                { { { { { v1 with b0 := false } with flag := true, b2 := false } with b1 := false } with flag := true, b2 := false } with flag := true, b2 := true, res := false }
                (mkUStk [] [] sY restFuel rest (true :: false :: false :: pt1) [] sM [] [] [] sL sR) rfl
              simp only [mkUStk, List.length_nil] at hcl
              have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                  (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
              exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hcl)
                (by rw [hmul]; omega)
          | true =>
            set v2 : UVar :=
              { { { { { v1 with b0 := false } with flag := true, b2 := false } with b1 := true } with flag := true, b2 := true } with flag := true, b2 := b2 }
            have hstepE : TM2.step uProg
                ⟨some .execInstr, v1, mkUStk [] [] sY restFuel (false :: true :: b2 :: rest) pt1 [] sM [] [] [] sL sR⟩ =
                some ⟨some .copyState, v2,
                  mkUStk [] [] sY restFuel rest (b2 :: true :: false :: pt1) [] sM [] [] [] (b2 :: sL) sR⟩ := by
              simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, mkUStk_sL, mkUStk_sR,
                List.head?_cons, List.tail_cons, upd_prog, upd_ptmp, upd_sL, cond_true, cond_false, v2]
            have hfin := eval_finish_copy0 sY restFuel sM (b2 :: sL) sR prog₀ rest
              (b2 :: true :: false :: pt1) v2 hinv2
            dsimp only
            cases hrf : readField 0 rest with
            | none =>
              rw [hrf] at hfin
              obtain ⟨v3, p3, pt3, ln3, hres3, hinv3, hln3, hr3⟩ := hfin
              have hlen3 : p3.length + pt3.length = prog₀.length := by
                have := congrArg List.length hinv3
                simp only [List.length_append, List.length_reverse] at this
                omega
              have hcl := eval_clean v3 (mkUStk [] [] sY restFuel p3 pt3 [] sM [] ln3 [] (b2 :: sL) sR) rfl
              rw [hres3] at hcl
              simp only [mkUStk, List.length_nil, List.length_cons] at hcl
              have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                  (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
              exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hr3) hcl)
                (by rw [hmul]; omega)
            | some q' =>
              rw [hrf] at hfin
              obtain ⟨v3, hq', hr3⟩ := hfin
              have hrec := ih q' (b2 :: sL) sR v3 hq'
              simp only [List.length_cons] at hrec
              have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                  (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
              exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hr3) hrec)
                (by rw [hmul]; omega)
        | true =>
          cases b1 with
          | false =>
            set v2 : UVar :=
              { { { { { v1 with b0 := true } with flag := true, b2 := true } with b1 := false } with flag := true, b2 := false } with flag := true, b2 := b2 }
            have hstepE : TM2.step uProg
                ⟨some .execInstr, v1, mkUStk [] [] sY restFuel (true :: false :: b2 :: rest) pt1 [] sM [] [] [] sL sR⟩ =
                some ⟨some .copyState, v2,
                  mkUStk [] [] sY restFuel rest (b2 :: false :: true :: pt1) [] sM [] [] [] sL (b2 :: sR)⟩ := by
              simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux, mkUStk_prog, mkUStk_ptmp, mkUStk_sR,
                List.head?_cons, List.tail_cons, upd_prog, upd_ptmp, upd_sR, cond_true, cond_false, v2]
            have hfin := eval_finish_copy0 sY restFuel sM sL (b2 :: sR) prog₀ rest
              (b2 :: false :: true :: pt1) v2 hinv2
            dsimp only
            cases hrf : readField 0 rest with
            | none =>
              rw [hrf] at hfin
              obtain ⟨v3, p3, pt3, ln3, hres3, hinv3, hln3, hr3⟩ := hfin
              have hlen3 : p3.length + pt3.length = prog₀.length := by
                have := congrArg List.length hinv3
                simp only [List.length_append, List.length_reverse] at this
                omega
              have hcl := eval_clean v3 (mkUStk [] [] sY restFuel p3 pt3 [] sM [] ln3 [] sL (b2 :: sR)) rfl
              rw [hres3] at hcl
              simp only [mkUStk, List.length_nil, List.length_cons] at hcl
              have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                  (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
              exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hr3) hcl)
                (by rw [hmul]; omega)
            | some q' =>
              rw [hrf] at hfin
              obtain ⟨v3, hq', hr3⟩ := hfin
              have hrec := ih q' sL (b2 :: sR) v3 hq'
              simp only [List.length_cons] at hrec
              have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                  (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
              exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hr3) hrec)
                (by rw [hmul]; omega)
          | true =>
            cases b2 with
            | false =>
              let pairL : Fin 3 × List Bool :=
                match sL with
                | [] => (0, [])
                | false :: t => (1, t)
                | true :: t => (2, t)
              have hpairLen : pairL.2.length ≤ sL.length := by
                cases sL with
                | nil => simp [pairL]
                | cons b t => cases b <;> simp [pairL]
              have hstepE : ∃ v2 : UVar, v2.cnt = ⟨pairL.1.val, by omega⟩ ∧
                  TM2.step uProg
                    ⟨some .execInstr, v1, mkUStk [] [] sY restFuel (true :: true :: false :: rest) pt1 [] sM [] [] [] sL sR⟩ =
                    some ⟨some .pickField, v2,
                      mkUStk [] [] sY restFuel rest (false :: true :: true :: pt1) [] sM [] [] [] pairL.2 sR⟩ := by
                cases sL with
                | nil =>
                  refine ⟨{ { { { { v1 with b0 := true } with flag := true, b2 := true } with b1 := true } with flag := true, b2 := true } with flag := true, b2 := false, cnt := 0 }, rfl, ?_⟩
                  simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux,
                    mkUStk_prog, mkUStk_ptmp, mkUStk_sL,
                    List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
                    upd_prog, upd_ptmp, upd_sL, cond_true, cond_false, pairL]
                | cons b t =>
                  cases b with
                  | false =>
                    refine ⟨{ { { { { v1 with b0 := true } with flag := true, b2 := true } with b1 := true } with flag := true, b2 := true } with flag := true, b2 := false, cnt := 1 }, rfl, ?_⟩
                    simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux,
                      mkUStk_prog, mkUStk_ptmp, mkUStk_sL,
                      List.head?_cons, List.tail_cons,
                      upd_prog, upd_ptmp, upd_sL, cond_true, cond_false, pairL]
                  | true =>
                    refine ⟨{ { { { { v1 with b0 := true } with flag := true, b2 := true } with b1 := true } with flag := true, b2 := true } with flag := true, b2 := false, cnt := 2 }, rfl, ?_⟩
                    simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux,
                      mkUStk_prog, mkUStk_ptmp, mkUStk_sL,
                      List.head?_cons, List.tail_cons,
                      upd_prog, upd_ptmp, upd_sL, cond_true, cond_false, pairL]
              obtain ⟨v2, hvc2, hstepE⟩ := hstepE
              have hfin := eval_finish_field sY restFuel sM pairL.2 sR prog₀ rest
                (false :: true :: true :: pt1) pairL.1 v2 hvc2 hinv2
              have hpairEq : (match sL with | [] => ((0 : Fin 3), ([] : List Bool)) | false :: t => (1, t) | true :: t => (2, t)) = pairL := by
                cases sL with
                | nil => rfl
                | cons b t => cases b <;> rfl
              dsimp only
              rw [hpairEq]
              cases hrf : readField pairL.1 rest with
              | none =>
                rw [hrf] at hfin
                obtain ⟨v3, p3, pt3, ln3, hres3, hinv3, hln3, hr3⟩ := hfin
                have hlen3 : p3.length + pt3.length = prog₀.length := by
                  have := congrArg List.length hinv3
                  simp only [List.length_append, List.length_reverse] at this
                  omega
                have hcl := eval_clean v3 (mkUStk [] [] sY restFuel p3 pt3 [] sM [] ln3 [] pairL.2 sR) rfl
                rw [hres3] at hcl
                simp only [mkUStk, List.length_nil] at hcl
                have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                    (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
                exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hr3) hcl)
                  (by rw [hmul]; omega)
              | some q' =>
                rw [hrf] at hfin
                obtain ⟨v3, hq', hr3⟩ := hfin
                have hrec := ih q' pairL.2 sR v3 hq'
                have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                    (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
                exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hr3) hrec)
                  (by rw [hmul]; omega)
            | true =>
              let pairR : Fin 3 × List Bool :=
                match sR with
                | [] => (0, [])
                | false :: t => (1, t)
                | true :: t => (2, t)
              have hpairLen : pairR.2.length ≤ sR.length := by
                cases sR with
                | nil => simp [pairR]
                | cons b t => cases b <;> simp [pairR]
              have hstepE : ∃ v2 : UVar, v2.cnt = ⟨pairR.1.val, by omega⟩ ∧
                  TM2.step uProg
                    ⟨some .execInstr, v1, mkUStk [] [] sY restFuel (true :: true :: true :: rest) pt1 [] sM [] [] [] sL sR⟩ =
                    some ⟨some .pickField, v2,
                      mkUStk [] [] sY restFuel rest (true :: true :: true :: pt1) [] sM [] [] [] sL pairR.2⟩ := by
                cases sR with
                | nil =>
                  refine ⟨{ { { { { v1 with b0 := true } with flag := true, b2 := true } with b1 := true } with flag := true, b2 := true } with flag := true, b2 := true, cnt := 0 }, rfl, ?_⟩
                  simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux,
                    mkUStk_prog, mkUStk_ptmp, mkUStk_sR,
                    List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
                    upd_prog, upd_ptmp, upd_sR, cond_true, pairR]
                | cons b t =>
                  cases b with
                  | false =>
                    refine ⟨{ { { { { v1 with b0 := true } with flag := true, b2 := true } with b1 := true } with flag := true, b2 := true } with flag := true, b2 := true, cnt := 1 }, rfl, ?_⟩
                    simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux,
                      mkUStk_prog, mkUStk_ptmp, mkUStk_sR,
                      List.head?_cons, List.tail_cons,
                      upd_prog, upd_ptmp, upd_sR, cond_true, pairR]
                  | true =>
                    refine ⟨{ { { { { v1 with b0 := true } with flag := true, b2 := true } with b1 := true } with flag := true, b2 := true } with flag := true, b2 := true, cnt := 2 }, rfl, ?_⟩
                    simp only [TM2.step, uProg, popProgToTmp, TM2.stepAux,
                      mkUStk_prog, mkUStk_ptmp, mkUStk_sR,
                      List.head?_cons, List.tail_cons,
                      upd_prog, upd_ptmp, upd_sR, cond_true, pairR]
              obtain ⟨v2, hvc2, hstepE⟩ := hstepE
              have hfin := eval_finish_field sY restFuel sM sL pairR.2 prog₀ rest
                (true :: true :: true :: pt1) pairR.1 v2 hvc2 hinv2
              have hpairEq : (match sR with | [] => ((0 : Fin 3), ([] : List Bool)) | false :: t => (1, t) | true :: t => (2, t)) = pairR := by
                cases sR with
                | nil => rfl
                | cons b t => cases b <;> rfl
              dsimp only
              rw [hpairEq]
              cases hrf : readField pairR.1 rest with
              | none =>
                rw [hrf] at hfin
                obtain ⟨v3, p3, pt3, ln3, hres3, hinv3, hln3, hr3⟩ := hfin
                have hlen3 : p3.length + pt3.length = prog₀.length := by
                  have := congrArg List.length hinv3
                  simp only [List.length_append, List.length_reverse] at this
                  omega
                have hcl := eval_clean v3 (mkUStk [] [] sY restFuel p3 pt3 [] sM [] ln3 [] sL pairR.2) rfl
                rw [hres3] at hcl
                simp only [mkUStk, List.length_nil] at hcl
                have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                    (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
                exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hr3) hcl)
                  (by rw [hmul]; omega)
              | some q' =>
                rw [hrf] at hfin
                obtain ⟨v3, hq', hr3⟩ := hfin
                have hrec := ih q' sL pairR.2 v3 hq'
                have hmul : (restFuel.length + 1 + 1) * (4 * prog₀.length + 10) =
                    (restFuel.length + 1) * (4 * prog₀.length + 10) + (4 * prog₀.length + 10) := by ring
                exact reachesInU_weaken (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_step hstep0) hr1) (reachesInU_step hstepE)) hr3) hrec)
                  (by rw [hmul]; omega)

/- ### Combining all phases: IsPolyTime R_univ -/

private noncomputable def univPoly : Polynomial ℕ :=
  Polynomial.C 20 * (Polynomial.X + 1) ^ 2 + Polynomial.C 100

private lemma univPoly_eval (L : ℕ) :
    univPoly.eval L = 20 * (L + 1) ^ 2 + 100 := by
  simp [univPoly]

private lemma univTM_init_eq (inp : List Bool) :
    (initList univTM inp : UCfg) = ⟨some .parseY, uVar0, mkUStk inp [] [] [] [] [] [] [] [] [] [] [] []⟩ := by
  dsimp only [initList, univTM]
  congr 1
  funext k
  cases k <;> rfl

private lemma univTM_runs_R_univ (p : List Bool × List Bool) :
    ReachesInU (initList univTM (bitEncode p)) (uHalt (R_univ p))
      (univPoly.eval (bitEncode p).length) := by
  rcases p with ⟨y, W⟩
  rw [univTM_init_eq, univPoly_eval, bitEncode_prod_length]
  change ReachesInU
    ⟨some .parseY, uVar0, mkUStk (delimit (bitEncode y) ++ bitEncode W) [] [] [] [] [] [] [] [] [] [] [] []⟩
    (uHalt (R_univ (y, W))) _
  set L := 6 * y.length + 1 + 3 * W.length
  have hyL : y.length ≤ L := by omega
  have hWL : W.length ≤ L := by omega
  have hlin : 20 * L + 100 ≤ 20 * (L + 1) ^ 2 + 100 := by nlinarith
  -- Phase 1: parseY -> revY -> parseW -> revW
  obtain ⟨v1, h1⟩ := eval_parseY y (bitEncode W) [] uVar0
  simp only [List.append_nil] at h1
  obtain ⟨v2, h2⟩ := eval_revY (bitEncode W) y.reverse [] v1
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  obtain ⟨v3, h3⟩ := eval_parseW W y [] v2
  simp only [List.append_nil] at h3
  obtain ⟨v4, h4⟩ := eval_revW y W.reverse [] v3
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
  have hP1 := reachesInU_trans (reachesInU_trans (reachesInU_trans h1 h2) h3) h4
  -- Phase 2: undelProg
  have hUP := eval_undelProg y W [] v4
  unfold R_univ
  cases huP : undelimit y with
  | none =>
    rw [huP] at hUP
    dsimp only
    obtain ⟨v5, pt5, hres5, hpt5, hr5⟩ := hUP
    have hcl := eval_clean v5 (mkUStk [] [] [] W [] pt5 [] [] [] [] [] [] []) rfl
    rw [hres5] at hcl
    simp only [mkUStk, List.length_nil] at hcl hpt5
    exact reachesInU_weaken (reachesInU_trans (reachesInU_trans hP1 hr5) hcl) (by omega)
  | some pP =>
    rcases pP with ⟨prog, r1⟩
    rw [huP] at hUP
    dsimp only
    have hlenP := undelimit_length_le huP
    obtain ⟨v5, hr5⟩ := hUP
    simp only [List.append_nil] at hr5
    obtain ⟨v6, hr6⟩ := eval_revProg r1 W prog.reverse [] v5
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hr6
    have hP2 := reachesInU_trans (reachesInU_trans hP1 hr5) hr6
    -- undelX
    have hUX := eval_undelX r1 W prog [] v6
    cases huX : undelimit r1 with
    | none =>
      rw [huX] at hUX
      dsimp only
      obtain ⟨v7, xr7, hres7, hxr7, hr7⟩ := hUX
      have hcl := eval_clean v7 (mkUStk [] [] [] W prog [] xr7 [] [] [] [] [] []) rfl
      rw [hres7] at hcl
      simp only [mkUStk, List.length_nil] at hcl hxr7
      exact reachesInU_weaken (reachesInU_trans (reachesInU_trans hP2 hr7) hcl) (by omega)
    | some pX =>
      rcases pX with ⟨x, r2⟩
      rw [huX] at hUX
      dsimp only
      have hlenX := undelimit_length_le huX
      obtain ⟨v7, hr7⟩ := hUX
      simp only [List.append_nil] at hr7
      have hP3 := reachesInU_trans hP2 hr7
      -- undelM
      have hUM := eval_undelM r2 W prog x.reverse [] v7
      cases huM : undelimit r2 with
      | none =>
        rw [huM] at hUM
        dsimp only
        obtain ⟨v8, ms8, hres8, hms8, hr8⟩ := hUM
        have hcl := eval_clean v8 (mkUStk [] [] [] W prog [] x.reverse ms8 [] [] [] [] []) rfl
        rw [hres8] at hcl
        simp only [mkUStk, List.length_nil, List.length_reverse] at hcl hms8
        exact reachesInU_weaken (reachesInU_trans (reachesInU_trans hP3 hr8) hcl) (by omega)
      | some pM =>
        rcases pM with ⟨mUnary, pad⟩
        rw [huM] at hUM
        dsimp only
        have hlenM := undelimit_length_le huM
        obtain ⟨v8, hr8⟩ := hUM
        simp only [List.append_nil] at hr8
        have hP4 := reachesInU_trans hP3 hr8
        -- undelW
        have hUW := eval_undelW pad W prog x.reverse mUnary.reverse [] [] v8
        cases huW : undelimit W with
        | none =>
          rw [huW] at hUW
          dsimp only
          obtain ⟨v9, wr9, ln9, hres9, hwr9, hln9, hr9⟩ := hUW
          have hcl := eval_clean v9 (mkUStk [] [] pad [] prog [] x.reverse mUnary.reverse wr9 ln9 [] [] []) rfl
          rw [hres9] at hcl
          simp only [mkUStk, List.length_nil, List.length_reverse] at hcl hwr9 hln9
          exact reachesInU_weaken (reachesInU_trans (reachesInU_trans hP4 hr9) hcl) (by omega)
        | some pW =>
          rcases pW with ⟨w, fuel⟩
          rw [huW] at hUW
          dsimp only
          have hlenW := undelimit_length_le huW
          obtain ⟨v9, hr9⟩ := hUW
          simp only [List.append_nil] at hr9
          have hP5 := reachesInU_trans hP4 hr9
          -- checkLen
          have hCL := eval_checkLen pad fuel prog x.reverse w.reverse
            mUnary.reverse (List.replicate w.length false) v9
          simp only [List.length_replicate, List.length_reverse] at hCL
          by_cases hcond : w.length ≤ 2 ^ mUnary.length
          · rw [if_pos hcond] at hCL ⊢
            obtain ⟨v10, m10, hm10, hr10⟩ := hCL
            -- buildW -> buildX -> stepLoop
            obtain ⟨v11, hr11⟩ := eval_buildW pad fuel prog x.reverse m10 w.reverse [] v10
            simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hr11
            obtain ⟨v12, hr12⟩ := eval_buildX pad fuel prog m10 x.reverse (false :: bitEncode w) v11
            simp only [List.reverse_reverse, List.length_reverse] at hr12
            have hbitEq :
                x.flatMap (fun b => [true, true, true, b, true, false]) ++ (false :: bitEncode w) =
                  bitEncode (x, w) := by
              change _ = delimit (bitEncode x) ++ bitEncode w
              rw [delimit_bitEncode_eq, List.append_assoc]
              rfl
            rw [hbitEq] at hr12
            have hloop := eval_stepLoop pad m10 prog fuel 0 (bitEncode (x, w)) [] v12 (Nat.zero_le _)
            simp only [List.replicate_zero, List.length_nil] at hloop
            have hsLLen : (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length :=
              bitEncode_prod_length x w
            have hAll := reachesInU_trans (reachesInU_trans (reachesInU_trans (reachesInU_trans hP5 hr10) hr11) hr12) hloop
            have hmul : (fuel.length + 1) * (4 * prog.length + 10) ≤ (L + 1) * (4 * L + 10) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hquad : (L + 1) * (4 * L + 10) + 15 * L + 50 ≤ 20 * (L + 1) ^ 2 + 100 := by nlinarith
            exact reachesInU_weaken hAll (by omega)
          · rw [if_neg hcond] at hCL ⊢
            obtain ⟨v10, ln10, hres10, hln10, hr10⟩ := hCL
            have hcl := eval_clean v10 (mkUStk [] [] pad fuel prog [] x.reverse [] w.reverse ln10 [] [] []) rfl
            rw [hres10] at hcl
            simp only [mkUStk, List.length_nil, List.length_reverse] at hcl
            exact reachesInU_weaken (reachesInU_trans (reachesInU_trans hP5 hr10) hcl) (by omega)

private lemma isPolyTime_R_univ : IsPolyTime R_univ := by
  refine ⟨⟨⟨univTM, Equiv.refl Bool, Equiv.refl Bool⟩, univPoly, ?_⟩⟩
  intro p
  have h := univTM_runs_R_univ p
  rw [uHalt_eq_haltList] at h
  have h1 : initList univTM (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
      initList univTM (bitEncode p) :=
    congrArg (initList univTM) (List.map_id (bitEncode p))
  have h2 : haltList univTM (List.map (Equiv.refl Bool).invFun (bitEncode (R_univ p))) =
      haltList univTM [R_univ p] := rfl
  unfold TM2OutputsInTime
  dsimp only [BitstringEncoding.toEncoding]
  change EvalsToInTime univTM.step
    (initList univTM (List.map (Equiv.refl Bool).invFun (bitEncode p)))
    (some (haltList univTM (List.map (Equiv.refl Bool).invFun (bitEncode (R_univ p)))))
    (univPoly.eval (bitEncode p).length)
  rw [h1, h2]
  exact Classical.choice h

/- ## Part 3: Compiling an Arbitrary FinTM2 Verifier into an S2M -/

section CompileFinTM2

open scoped Classical

private instance (tm : FinTM2) : Fintype tm.K := tm.kFin
private instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
private instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
private instance (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

private noncomputable def stmtPushed (tm : FinTM2) (k : tm.K) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → List (tm.Γ k)
  | .push k' f q =>
    (if h : k' = k then (Finset.univ.toList.map (fun v => h ▸ f v)) else []) ++ stmtPushed tm k q
  | .peek _ _ q => stmtPushed tm k q
  | .pop _ _ q => stmtPushed tm k q
  | .load _ q => stmtPushed tm k q
  | .branch _ q₁ q₂ => stmtPushed tm k q₁ ++ stmtPushed tm k q₂
  | .goto _ => []
  | .halt => []

private noncomputable def stackAlpha (tm : FinTM2) (k : tm.K) : List (tm.Γ k) :=
  (if h : k = tm.k₀ then
    Finset.univ.toList.map (fun x : tm.Γ tm.k₀ => h ▸ x)
  else []) ++
  (Finset.univ.toList.flatMap (fun l : tm.Λ => stmtPushed tm k (tm.m l)))

private lemma mem_stackAlpha_k0 (tm : FinTM2) (x : tm.Γ tm.k₀) :
    x ∈ stackAlpha tm tm.k₀ := by
  unfold stackAlpha
  rw [List.mem_append]
  left
  rw [dif_pos rfl, List.mem_map]
  exact ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩

private lemma stmtPushed_mono (tm : FinTM2) (k : tm.K) {q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (hsub : q₁ ∈ TM2.stmts₁ q₂) :
    ∀ x ∈ stmtPushed tm k q₁, x ∈ stmtPushed tm k q₂ := by
  induction q₂ with
  | push k' f q ih =>
    simp only [TM2.stmts₁, Finset.mem_insert] at hsub
    rcases hsub with rfl | hsub
    · exact fun _ hx => hx
    · intro x hx
      simp only [stmtPushed, List.mem_append]
      exact Or.inr (ih hsub x hx)
  | peek _ _ q ih =>
    simp only [TM2.stmts₁, Finset.mem_insert] at hsub
    rcases hsub with rfl | hsub
    · exact fun _ hx => hx
    · exact ih hsub
  | pop _ _ q ih =>
    simp only [TM2.stmts₁, Finset.mem_insert] at hsub
    rcases hsub with rfl | hsub
    · exact fun _ hx => hx
    · exact ih hsub
  | load _ q ih =>
    simp only [TM2.stmts₁, Finset.mem_insert] at hsub
    rcases hsub with rfl | hsub
    · exact fun _ hx => hx
    · exact ih hsub
  | branch _ q₁' q₂' ih₁ ih₂ =>
    simp only [TM2.stmts₁, Finset.mem_insert, Finset.mem_union] at hsub
    rcases hsub with rfl | hsub | hsub
    · exact fun _ hx => hx
    · intro x hx
      simp only [stmtPushed, List.mem_append]
      exact Or.inl (ih₁ hsub x hx)
    · intro x hx
      simp only [stmtPushed, List.mem_append]
      exact Or.inr (ih₂ hsub x hx)
  | goto _ =>
    simp only [TM2.stmts₁, Finset.mem_singleton] at hsub
    subst hsub
    exact fun _ hx => hx
  | halt =>
    simp only [TM2.stmts₁, Finset.mem_singleton] at hsub
    subst hsub
    exact fun _ hx => hx

private noncomputable def allStmts (tm : FinTM2) : Finset (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  Finset.univ.biUnion (fun l : tm.Λ => TM2.stmts₁ (tm.m l))

private abbrev SubStmt (tm : FinTM2) := { q // q ∈ allStmts tm }

private lemma mem_allStmts_label (tm : FinTM2) (l : tm.Λ) : tm.m l ∈ allStmts tm := by
  simp only [allStmts, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨l, TM2.stmts₁_self⟩

private lemma mem_allStmts_sub (tm : FinTM2) {q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (h1 : q₁ ∈ TM2.stmts₁ q₂) (h2 : q₂ ∈ allStmts tm) : q₁ ∈ allStmts tm := by
  simp only [allStmts, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2 ⊢
  obtain ⟨l, hl⟩ := h2
  exact ⟨l, TM2.stmts₁_trans hl h1⟩

private lemma mem_stackAlpha_of_push (tm : FinTM2) {k : tm.K} {f : tm.σ → tm.Γ k}
    {q' : TM2.Stmt tm.Γ tm.Λ tm.σ} (hq : TM2.Stmt.push k f q' ∈ allStmts tm) (v : tm.σ) :
    f v ∈ stackAlpha tm k := by
  simp only [allStmts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
  obtain ⟨l, hl⟩ := hq
  unfold stackAlpha
  rw [List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), ?_⟩
  apply stmtPushed_mono tm k hl
  dsimp only [stmtPushed]
  rw [dif_pos rfl]
  simp only [List.mem_append, List.mem_map]
  exact Or.inl ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩

private noncomputable def alphaBound (tm : FinTM2) : ℕ :=
  (Finset.univ.sup (fun k : tm.K => (stackAlpha tm k).length)) + 1

private lemma stackAlpha_length_lt (tm : FinTM2) (k : tm.K) :
    (stackAlpha tm k).length < alphaBound tm := by
  have hle : (stackAlpha tm k).length ≤
      Finset.univ.sup (fun k' : tm.K => (stackAlpha tm k').length) :=
    Finset.le_sup (f := fun k' : tm.K => (stackAlpha tm k').length) (Finset.mem_univ k)
  unfold alphaBound
  omega

private noncomputable def symOf (tm : FinTM2) (k : tm.K) (j : Fin (alphaBound tm)) :
    Option (tm.Γ k) :=
  (stackAlpha tm k)[j.val]?

private noncomputable def idxOf (tm : FinTM2) (k : tm.K) (x : tm.Γ k) :
    Fin (alphaBound tm) :=
  if h : x ∈ stackAlpha tm k then
    ⟨(stackAlpha tm k).idxOf x,
      lt_trans (List.idxOf_lt_length_of_mem h) (stackAlpha_length_lt tm k)⟩
  else ⟨0, by unfold alphaBound; omega⟩

private lemma symOf_idxOf (tm : FinTM2) (k : tm.K) (x : tm.Γ k) (hx : x ∈ stackAlpha tm k) :
    symOf tm k (idxOf tm k x) = some x := by
  unfold symOf idxOf
  rw [dif_pos hx]
  have hlt : (stackAlpha tm k).idxOf x < (stackAlpha tm k).length :=
    List.idxOf_lt_length_of_mem hx
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]

private def encSym (a : ℕ) : List Bool :=
  List.replicate (a + 1) true ++ [false]

private lemma encSym_length (a : ℕ) : (encSym a).length = a + 2 := by
  simp [encSym]

private noncomputable def encOneStack (tm : FinTM2) (k : tm.K) (l : List (tm.Γ k)) : List Bool :=
  (l.flatMap (fun x => encSym (idxOf tm k x).val)) ++ [false]

private lemma encOneStack_nil (tm : FinTM2) (k : tm.K) :
    encOneStack tm k [] = [false] := rfl

private lemma encOneStack_cons (tm : FinTM2) (k : tm.K) (x : tm.Γ k) (t : List (tm.Γ k)) :
    encOneStack tm k (x :: t) = encSym (idxOf tm k x).val ++ encOneStack tm k t := by
  simp [encOneStack, List.append_assoc]

private lemma encOneStack_length_le (tm : FinTM2) (k : tm.K) (l : List (tm.Γ k)) :
    (encOneStack tm k l).length ≤ (alphaBound tm + 1) * l.length + 1 := by
  induction l with
  | nil => simp [encOneStack]
  | cons x t ih =>
    rw [encOneStack_cons, List.length_append, encSym_length]
    have hlt := (idxOf tm k x).isLt
    simp only [List.length_cons]
    nlinarith

private noncomputable def kCard (tm : FinTM2) : ℕ := Fintype.card tm.K

private noncomputable def kEquiv (tm : FinTM2) : tm.K ≃ Fin (kCard tm) :=
  Fintype.equivFin tm.K

private noncomputable def encStacks (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k)) : List Bool :=
  (List.finRange (kCard tm)).flatMap (fun i => encOneStack tm ((kEquiv tm).symm i) (S ((kEquiv tm).symm i)))

private noncomputable def prefixStacks (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k))
    (i : Fin (kCard tm)) : List Bool :=
  ((List.finRange (kCard tm)).take i.val).flatMap
    (fun j => encOneStack tm ((kEquiv tm).symm j) (S ((kEquiv tm).symm j)))

private noncomputable def suffixStacks (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k))
    (i : Fin (kCard tm)) : List Bool :=
  ((List.finRange (kCard tm)).drop (i.val + 1)).flatMap
    (fun j => encOneStack tm ((kEquiv tm).symm j) (S ((kEquiv tm).symm j)))

private lemma finRange_split (n : ℕ) (i : Fin n) :
    List.finRange n = (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) := by
  have hi : i.val < (List.finRange n).length := by simp
  have h1 : (List.finRange n).take (i.val + 1) ++ (List.finRange n).drop (i.val + 1) = List.finRange n :=
    List.take_append_drop (i.val + 1) (List.finRange n)
  rw [List.take_succ_eq_append_getElem hi] at h1
  simpa using h1.symm

private lemma encStacks_split (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k)) (k : tm.K) :
    encStacks tm S =
      prefixStacks tm S (kEquiv tm k) ++
      encOneStack tm k (S k) ++
      suffixStacks tm S (kEquiv tm k) := by
  unfold encStacks prefixStacks suffixStacks
  conv_lhs => rw [finRange_split (kCard tm) (kEquiv tm k)]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hk : ∀ x : tm.K, x = k → encOneStack tm x (S x) = encOneStack tm k (S k) := by
    rintro x rfl; rfl
  rw [hk ((kEquiv tm).symm (kEquiv tm k)) ((kEquiv tm).symm_apply_apply k)]

private lemma prefixStacks_update_self (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k))
    (k : tm.K) (l' : List (tm.Γ k)) :
    prefixStacks tm (Function.update S k l') (kEquiv tm k) = prefixStacks tm S (kEquiv tm k) := by
  unfold prefixStacks
  apply List.flatMap_congr
  intro j hj
  have hlt : j.val < (kEquiv tm k).val := by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
    rw [List.length_take, List.length_finRange] at hidx
    have hge : ((List.finRange (kCard tm)).take (kEquiv tm k).val)[idx].val = idx := by
      simp [List.getElem_take, List.getElem_finRange]
    rw [hge]
    have := (kEquiv tm k).isLt
    omega
  have hne : (kEquiv tm).symm j ≠ k := fun h => by
    have := congrArg (kEquiv tm) h
    simp only [Equiv.apply_symm_apply] at this
    rw [this] at hlt
    omega
  rw [Function.update_of_ne hne]

private lemma suffixStacks_update_self (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k))
    (k : tm.K) (l' : List (tm.Γ k)) :
    suffixStacks tm (Function.update S k l') (kEquiv tm k) = suffixStacks tm S (kEquiv tm k) := by
  unfold suffixStacks
  apply List.flatMap_congr
  intro j hj
  have hgt : (kEquiv tm k).val < j.val := by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
    rw [List.length_drop, List.length_finRange] at hidx
    have hge : ((List.finRange (kCard tm)).drop ((kEquiv tm k).val + 1))[idx].val =
        (kEquiv tm k).val + 1 + idx := by
      simp [List.getElem_drop, List.getElem_finRange]
    rw [hge]
    omega
  have hne : (kEquiv tm).symm j ≠ k := fun h => by
    have := congrArg (kEquiv tm) h
    simp only [Equiv.apply_symm_apply] at this
    rw [this] at hgt
    omega
  rw [Function.update_of_ne hne]

private lemma encStacks_update (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k))
    (k : tm.K) (l' : List (tm.Γ k)) :
    encStacks tm (Function.update S k l') =
      prefixStacks tm S (kEquiv tm k) ++
      encOneStack tm k l' ++
      suffixStacks tm S (kEquiv tm k) := by
  rw [encStacks_split tm (Function.update S k l') k, prefixStacks_update_self,
      suffixStacks_update_self, Function.update_self]

private def AllValid (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k)) : Prop :=
  ∀ k : tm.K, ∀ x ∈ S k, x ∈ stackAlpha tm k

/- ### Compiled 2-Stack Binary Machine for a FinTM2 -/

private inductive SimCont (tm : FinTM2) where
  | exec (q : SubStmt tm) (v : tm.σ)
  | checkOut

private noncomputable def simContEquiv (tm : FinTM2) :
    SimCont tm ≃ (SubStmt tm × tm.σ) ⊕ Unit where
  toFun
    | .exec q v => .inl (q, v)
    | .checkOut => .inr ()
  invFun
    | .inl (q, v) => .exec q v
    | .inr () => .checkOut
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl

private noncomputable instance (tm : FinTM2) : Fintype (SimCont tm) :=
  Fintype.ofEquiv _ (simContEquiv tm).symm

private inductive SimQ (tm : FinTM2) where
  | initPre (r : Fin (kCard tm + 1))
  | initLoop
  | initPushTrue (rem : Fin (alphaBound tm + 1))
  | initPost (r : Fin (kCard tm + 1))
  | run (q : SubStmt tm) (v : tm.σ)
  | seek (rem : Fin (kCard tm + 1)) (cont : SimCont tm)
  | seekPush (b : Bool) (rem : Fin (kCard tm + 1)) (cont : SimCont tm)
  | seekSym (rem : Fin (kCard tm + 1)) (cont : SimCont tm)
  | seekSymPush (b : Bool) (rem : Fin (kCard tm + 1)) (cont : SimCont tm)
  | pushSymFalse (a : Fin (alphaBound tm)) (cont : SimCont tm)
  | pushSymTrue (rem : Fin (alphaBound tm + 2)) (cont : SimCont tm)
  | readStart (cont : SimCont tm)
  | readEmpty (cont : SimCont tm)
  | readCount (j : Fin (alphaBound tm)) (cont : SimCont tm)
  | rewind (cont : SimCont tm)
  | rewindPush (b : Bool) (cont : SimCont tm)
  | finishAccept
  | finishReject

private noncomputable def simQEquiv (tm : FinTM2) :
    SimQ tm ≃
      ((Fin (kCard tm + 1) ⊕ Unit ⊕ Fin (alphaBound tm + 1) ⊕ Fin (kCard tm + 1)) ⊕
       ((SubStmt tm × tm.σ) ⊕ (Fin (kCard tm + 1) × SimCont tm) ⊕
        (Bool × Fin (kCard tm + 1) × SimCont tm) ⊕ (Fin (kCard tm + 1) × SimCont tm)) ⊕
       ((Bool × Fin (kCard tm + 1) × SimCont tm) ⊕ (Fin (alphaBound tm) × SimCont tm) ⊕
        (Fin (alphaBound tm + 2) × SimCont tm) ⊕ SimCont tm) ⊕
       (SimCont tm ⊕ (Fin (alphaBound tm) × SimCont tm) ⊕ SimCont tm ⊕
        (Bool × SimCont tm) ⊕ Unit ⊕ Unit)) where
  toFun
    | .initPre r => .inl (.inl r)
    | .initLoop => .inl (.inr (.inl ()))
    | .initPushTrue r => .inl (.inr (.inr (.inl r)))
    | .initPost r => .inl (.inr (.inr (.inr r)))
    | .run q v => .inr (.inl (.inl (q, v)))
    | .seek r c => .inr (.inl (.inr (.inl (r, c))))
    | .seekPush b r c => .inr (.inl (.inr (.inr (.inl (b, r, c)))))
    | .seekSym r c => .inr (.inl (.inr (.inr (.inr (r, c)))))
    | .seekSymPush b r c => .inr (.inr (.inl (.inl (b, r, c))))
    | .pushSymFalse a c => .inr (.inr (.inl (.inr (.inl (a, c)))))
    | .pushSymTrue r c => .inr (.inr (.inl (.inr (.inr (.inl (r, c))))))
    | .readStart c => .inr (.inr (.inl (.inr (.inr (.inr c)))))
    | .readEmpty c => .inr (.inr (.inr (.inl c)))
    | .readCount j c => .inr (.inr (.inr (.inr (.inl (j, c)))))
    | .rewind c => .inr (.inr (.inr (.inr (.inr (.inl c)))))
    | .rewindPush b c => .inr (.inr (.inr (.inr (.inr (.inr (.inl (b, c)))))))
    | .finishAccept => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    | .finishReject => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  invFun
    | .inl (.inl r) => .initPre r
    | .inl (.inr (.inl ())) => .initLoop
    | .inl (.inr (.inr (.inl r))) => .initPushTrue r
    | .inl (.inr (.inr (.inr r))) => .initPost r
    | .inr (.inl (.inl (q, v))) => .run q v
    | .inr (.inl (.inr (.inl (r, c)))) => .seek r c
    | .inr (.inl (.inr (.inr (.inl (b, r, c))))) => .seekPush b r c
    | .inr (.inl (.inr (.inr (.inr (r, c))))) => .seekSym r c
    | .inr (.inr (.inl (.inl (b, r, c)))) => .seekSymPush b r c
    | .inr (.inr (.inl (.inr (.inl (a, c))))) => .pushSymFalse a c
    | .inr (.inr (.inl (.inr (.inr (.inl (r, c)))))) => .pushSymTrue r c
    | .inr (.inr (.inl (.inr (.inr (.inr c))))) => .readStart c
    | .inr (.inr (.inr (.inl c))) => .readEmpty c
    | .inr (.inr (.inr (.inr (.inl (j, c))))) => .readCount j c
    | .inr (.inr (.inr (.inr (.inr (.inl c))))) => .rewind c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (b, c))))))) => .rewindPush b c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .finishAccept
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) => .finishReject
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (r | ⟨⟩ | r | r) | (⟨q, v⟩ | ⟨r, c⟩ | ⟨b, r, c⟩ | ⟨r, c⟩) |
      (⟨b, r, c⟩ | ⟨a, c⟩ | ⟨r, c⟩ | c) | (c | ⟨j, c⟩ | c | ⟨b, c⟩ | ⟨⟩ | ⟨⟩) <;> rfl

private noncomputable instance (tm : FinTM2) : Fintype (SimQ tm) :=
  Fintype.ofEquiv _ (simQEquiv tm).symm

private noncomputable def compileTM (T : TM2ComputableAux Bool Bool) : S2M (SimQ T.tm) where
  start := .initPre ⟨(kEquiv T.tm T.tm.k₀).val, by have := (kEquiv T.tm T.tm.k₀).isLt; omega⟩
  code := fun st =>
    let tm := T.tm
    let noop (next : SimQ tm) : Instr (SimQ tm) := .popR next next next
    let initLoopInstr : Instr (SimQ tm) :=
      let codeF := (idxOf tm tm.k₀ (T.inputAlphabet.invFun false)).val
      let codeT := (idxOf tm tm.k₀ (T.inputAlphabet.invFun true)).val
      .popL
        (.initPost ⟨kCard tm - (kEquiv tm tm.k₀).val, by have := (kEquiv tm tm.k₀).isLt; omega⟩)
        (.initPushTrue ⟨codeF + 1, by have := (idxOf tm tm.k₀ (T.inputAlphabet.invFun false)).isLt; omega⟩)
        (.initPushTrue ⟨codeT + 1, by have := (idxOf tm tm.k₀ (T.inputAlphabet.invFun true)).isLt; omega⟩)
    let readStartInstr (cont : SimCont tm) : Instr (SimQ tm) :=
      .popL .finishReject (.readEmpty cont) (.readCount ⟨0, by unfold alphaBound; omega⟩ cont)
    match st with
    | .initPre ⟨0, _⟩ => initLoopInstr
    | .initPre ⟨r + 1, hr⟩ => .pushR false (.initPre ⟨r, by omega⟩)
    | .initLoop => initLoopInstr
    | .initPushTrue ⟨0, _⟩ => .pushR false .initLoop
    | .initPushTrue ⟨r + 1, hr⟩ => .pushR true (.initPushTrue ⟨r, by omega⟩)
    | .initPost ⟨0, _⟩ => .haltReject
    | .initPost ⟨1, _⟩ =>
      .pushR false (.rewind (.exec ⟨tm.m tm.main, mem_allStmts_label tm tm.main⟩ tm.initialState))
    | .initPost ⟨r + 2, hr⟩ => .pushR false (.initPost ⟨r + 1, by omega⟩)
    | .run ⟨q, hq⟩ v =>
      match q with
      | .load f q' =>
        noop (.run ⟨q', mem_allStmts_sub tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩ (f v))
      | .branch f q₁ q₂ =>
        if f v then
          noop (.run ⟨q₁, mem_allStmts_sub tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩ v)
        else
          noop (.run ⟨q₂, mem_allStmts_sub tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩ v)
      | .goto f =>
        noop (.run ⟨tm.m (f v), mem_allStmts_label tm (f v)⟩ v)
      | .halt =>
        noop (.seek ⟨(kEquiv tm tm.k₁).val, by have := (kEquiv tm tm.k₁).isLt; omega⟩ .checkOut)
      | .push k f q' =>
        noop (.seek ⟨(kEquiv tm k).val, by have := (kEquiv tm k).isLt; omega⟩ (.exec ⟨.push k f q', hq⟩ v))
      | .pop k f q' =>
        noop (.seek ⟨(kEquiv tm k).val, by have := (kEquiv tm k).isLt; omega⟩ (.exec ⟨.pop k f q', hq⟩ v))
      | .peek k f q' =>
        noop (.seek ⟨(kEquiv tm k).val, by have := (kEquiv tm k).isLt; omega⟩ (.exec ⟨.peek k f q', hq⟩ v))
    | .seek ⟨0, _⟩ cont =>
      match cont with
      | .checkOut => readStartInstr .checkOut
      | .exec ⟨q, hq⟩ v =>
        match q with
        | .push k f q' =>
          .pushL false (.pushSymTrue ⟨(idxOf tm k (f v)).val + 1,
              Nat.lt_trans (Nat.succ_lt_succ (idxOf tm k (f v)).isLt) (Nat.lt_succ_self _)⟩
            (.exec ⟨q', mem_allStmts_sub tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩ v))
        | .pop k f q' => readStartInstr (.exec ⟨.pop k f q', hq⟩ v)
        | .peek k f q' => readStartInstr (.exec ⟨.peek k f q', hq⟩ v)
        | _ => .haltReject
    | .seek ⟨r + 1, hr⟩ cont =>
      .popL .finishReject (.seekPush false ⟨r, by omega⟩ cont) (.seekPush true ⟨r + 1, hr⟩ cont)
    | .seekPush false r cont => .pushR false (.seek r cont)
    | .seekPush true r cont => .pushR true (.seekSym r cont)
    | .seekSym rem cont =>
      .popL .finishReject (.seekSymPush false rem cont) (.seekSymPush true rem cont)
    | .seekSymPush false rem cont => .pushR false (.seek rem cont)
    | .seekSymPush true rem cont => .pushR true (.seekSym rem cont)
    | .pushSymFalse a cont =>
      .pushL false (.pushSymTrue ⟨a.val + 1, by omega⟩ cont)
    | .pushSymTrue ⟨0, _⟩ _ => .haltReject
    | .pushSymTrue ⟨1, _⟩ cont => .pushL true (.rewind cont)
    | .pushSymTrue ⟨r + 2, hr⟩ cont => .pushL true (.pushSymTrue ⟨r + 1, by omega⟩ cont)
    | .readStart cont => readStartInstr cont
    | .readEmpty cont =>
      match cont with
      | .checkOut => .haltReject
      | .exec ⟨q, hq⟩ v =>
        match q with
        | .pop _ f q' =>
          .pushL false (.rewind (.exec ⟨q', mem_allStmts_sub tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩ (f v none)))
        | .peek _ f q' =>
          .pushL false (.rewind (.exec ⟨q', mem_allStmts_sub tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩ (f v none)))
        | _ => .haltReject
    | .readCount j cont =>
      let onDone : SimQ tm :=
        match cont with
        | .checkOut =>
          if symOf tm tm.k₁ j = some (T.outputAlphabet.invFun true) then .finishAccept else .finishReject
        | .exec ⟨q, hq⟩ v =>
          match q with
          | .pop k f q' =>
            .rewind (.exec ⟨q', mem_allStmts_sub tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩ (f v (symOf tm k j)))
          | .peek k f q' =>
            .pushSymFalse j (.exec ⟨q', mem_allStmts_sub tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩ (f v (symOf tm k j)))
          | _ => .finishReject
      let onMore : SimQ tm :=
        if h : j.val + 1 < alphaBound tm then .readCount ⟨j.val + 1, h⟩ cont else .finishReject
      .popL .finishReject onDone onMore
    | .rewind cont =>
      let onEmpty : SimQ tm :=
        match cont with
        | .exec q v => .run q v
        | .checkOut => .finishReject
      .popR onEmpty (.rewindPush false cont) (.rewindPush true cont)
    | .rewindPush b cont => .pushL b (.rewind cont)
    | .finishAccept => .haltAccept
    | .finishReject => .haltReject

/- ### Subroutine verification for compileTM -/

private lemma s2_rewind (T : TM2ComputableAux Bool Bool) (q : SubStmt T.tm) (v : T.tm.σ) :
    ∀ (sR sL : List Bool),
      s2Reaches (compileTM T) (2 * sR.length + 1)
        ⟨.rewind (.exec q v), sL, sR⟩ ⟨.run q v, sR.reverse ++ sL, []⟩
  | [], sL => by
    have h : s2Step (compileTM T) ⟨.rewind (.exec q v), sL, []⟩ = .inr ⟨.run q v, sL, []⟩ := rfl
    simpa using s2Reaches_step (compileTM T) h
  | b :: rest, sL => by
    have h1 : s2Step (compileTM T) ⟨.rewind (.exec q v), sL, b :: rest⟩ =
        .inr ⟨.rewindPush b (.exec q v), sL, rest⟩ := by
      cases b <;> rfl
    have h2 : s2Step (compileTM T) ⟨.rewindPush b (.exec q v), sL, rest⟩ =
        .inr ⟨.rewind (.exec q v), b :: sL, rest⟩ := rfl
    have hr := s2_rewind T q v rest (b :: sL)
    have hrev : rest.reverse ++ (b :: sL) = (b :: rest).reverse ++ sL := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hr
    have hstep := s2Reaches_trans (compileTM T)
      (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) (s2Reaches_step (compileTM T) h2)) hr
    have hlen : 1 + 1 + (2 * rest.length + 1) = 2 * (b :: rest).length + 1 := by simp; omega
    rwa [hlen] at hstep

private lemma s2_pushSymTrue (T : TM2ComputableAux Bool Bool) (cont : SimCont T.tm) :
    ∀ (r : ℕ) (hr : r + 1 < alphaBound T.tm + 2) (sL sR : List Bool),
      s2Reaches (compileTM T) (r + 1)
        ⟨.pushSymTrue ⟨r + 1, hr⟩ cont, sL, sR⟩
        ⟨.rewind cont, List.replicate (r + 1) true ++ sL, sR⟩
  | 0, hr, sL, sR => by
    have h : s2Step (compileTM T) ⟨.pushSymTrue ⟨1, hr⟩ cont, sL, sR⟩ =
        .inr ⟨.rewind cont, true :: sL, sR⟩ := rfl
    simpa using s2Reaches_step (compileTM T) h
  | r + 1, hr, sL, sR => by
    have h1 : s2Step (compileTM T) ⟨.pushSymTrue ⟨r + 2, hr⟩ cont, sL, sR⟩ =
        .inr ⟨.pushSymTrue ⟨r + 1, by omega⟩ cont, true :: sL, sR⟩ := rfl
    have hr' := s2_pushSymTrue T cont r (by omega) (true :: sL) sR
    have hrep : List.replicate (r + 1) true ++ (true :: sL) = List.replicate (r + 2) true ++ sL := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    rw [hrep] at hr'
    have hstep := s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) hr'
    have hadd : 1 + (r + 1) = r + 2 := by omega
    rwa [hadd] at hstep

private lemma s2_pushSymFalse (T : TM2ComputableAux Bool Bool) (a : Fin (alphaBound T.tm))
    (cont : SimCont T.tm) (sL sR : List Bool) :
    s2Reaches (compileTM T) (a.val + 2)
      ⟨.pushSymFalse a cont, sL, sR⟩
      ⟨.rewind cont, encSym a.val ++ sL, sR⟩ := by
  have h1 : s2Step (compileTM T) ⟨.pushSymFalse a cont, sL, sR⟩ =
      .inr ⟨.pushSymTrue ⟨a.val + 1, by omega⟩ cont, false :: sL, sR⟩ := rfl
  have h2 := s2_pushSymTrue T cont a.val (by omega) (false :: sL) sR
  have hsym : List.replicate (a.val + 1) true ++ (false :: sL) = encSym a.val ++ sL := by
    simp [encSym, List.append_assoc]
  rw [hsym] at h2
  have hstep := s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) h2
  have hadd : 1 + (a.val + 1) = a.val + 2 := by omega
  rwa [hadd] at hstep

private lemma s2_seekSym (T : TM2ComputableAux Bool Bool) (rem : Fin (kCard T.tm + 1))
    (cont : SimCont T.tm) :
    ∀ (k : ℕ) (rest sR : List Bool),
      s2Reaches (compileTM T) (2 * (k + 1))
        ⟨.seekSym rem cont, List.replicate k true ++ false :: rest, sR⟩
        ⟨.seek rem cont, rest, false :: List.replicate k true ++ sR⟩
  | 0, rest, sR => by
    have h1 : s2Step (compileTM T) ⟨.seekSym rem cont, false :: rest, sR⟩ =
        .inr ⟨.seekSymPush false rem cont, rest, sR⟩ := rfl
    have h2 : s2Step (compileTM T) ⟨.seekSymPush false rem cont, rest, sR⟩ =
        .inr ⟨.seek rem cont, rest, false :: sR⟩ := rfl
    simpa using s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) (s2Reaches_step (compileTM T) h2)
  | k + 1, rest, sR => by
    have h1 : s2Step (compileTM T) ⟨.seekSym rem cont, true :: (List.replicate k true ++ false :: rest), sR⟩ =
        .inr ⟨.seekSymPush true rem cont, List.replicate k true ++ false :: rest, sR⟩ := rfl
    have h2 : s2Step (compileTM T) ⟨.seekSymPush true rem cont, List.replicate k true ++ false :: rest, sR⟩ =
        .inr ⟨.seekSym rem cont, List.replicate k true ++ false :: rest, true :: sR⟩ := rfl
    have hr := s2_seekSym T rem cont k rest (true :: sR)
    have hrep : false :: List.replicate k true ++ (true :: sR) =
        false :: List.replicate (k + 1) true ++ sR := by
      simp [List.replicate_succ', List.append_assoc]
    rw [hrep] at hr
    have hstep := s2Reaches_trans (compileTM T)
      (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) (s2Reaches_step (compileTM T) h2)) hr
    have hadd : 1 + 1 + 2 * (k + 1) = 2 * (k + 1 + 1) := by omega
    rw [hadd] at hstep
    simpa [List.replicate_succ] using hstep

private lemma s2_seek_one (T : TM2ComputableAux Bool Bool) (r : ℕ) (hr : r + 1 < kCard T.tm + 1)
    (cont : SimCont T.tm) (k : T.tm.K) :
    ∀ (l : List (T.tm.Γ k)) (rest sR : List Bool),
      s2Reaches (compileTM T) (2 * (encOneStack T.tm k l).length)
        ⟨.seek ⟨r + 1, hr⟩ cont, encOneStack T.tm k l ++ rest, sR⟩
        ⟨.seek ⟨r, by omega⟩ cont, rest, (encOneStack T.tm k l).reverse ++ sR⟩
  | [], rest, sR => by
    have h1 : s2Step (compileTM T) ⟨.seek ⟨r + 1, hr⟩ cont, false :: rest, sR⟩ =
        .inr ⟨.seekPush false ⟨r, by omega⟩ cont, rest, sR⟩ := rfl
    have h2 : s2Step (compileTM T) ⟨.seekPush false ⟨r, by omega⟩ cont, rest, sR⟩ =
        .inr ⟨.seek ⟨r, by omega⟩ cont, rest, false :: sR⟩ := rfl
    simpa [encOneStack] using
      s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) (s2Reaches_step (compileTM T) h2)
  | x :: t, rest, sR => by
    set a := (idxOf T.tm k x).val
    have hcons : encOneStack T.tm k (x :: t) ++ rest =
        true :: (List.replicate a true ++ false :: (encOneStack T.tm k t ++ rest)) := by
      rw [encOneStack_cons]
      simp [encSym, List.replicate_succ, List.append_assoc, a]
    have h1 : s2Step (compileTM T)
        ⟨.seek ⟨r + 1, hr⟩ cont, true :: (List.replicate a true ++ false :: (encOneStack T.tm k t ++ rest)), sR⟩ =
        .inr ⟨.seekPush true ⟨r + 1, hr⟩ cont, List.replicate a true ++ false :: (encOneStack T.tm k t ++ rest), sR⟩ := rfl
    have h2 : s2Step (compileTM T)
        ⟨.seekPush true ⟨r + 1, hr⟩ cont, List.replicate a true ++ false :: (encOneStack T.tm k t ++ rest), sR⟩ =
        .inr ⟨.seekSym ⟨r + 1, hr⟩ cont, List.replicate a true ++ false :: (encOneStack T.tm k t ++ rest), true :: sR⟩ := rfl
    have h3 := s2_seekSym T ⟨r + 1, hr⟩ cont a (encOneStack T.tm k t ++ rest) (true :: sR)
    have h4 := s2_seek_one T r hr cont k t rest (false :: List.replicate a true ++ (true :: sR))
    have hrev :
        (encOneStack T.tm k t).reverse ++ (false :: List.replicate a true ++ (true :: sR)) =
        (encOneStack T.tm k (x :: t)).reverse ++ sR := by
      rw [encOneStack_cons, List.reverse_append]
      have hsymRev : (encSym a).reverse = false :: List.replicate (a + 1) true := by
        simp [encSym]
      rw [hsymRev, List.replicate_succ']
      simp [List.append_assoc]
    rw [hrev] at h4
    have hstep := s2Reaches_trans (compileTM T)
      (s2Reaches_trans (compileTM T)
        (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) (s2Reaches_step (compileTM T) h2))
        h3) h4
    have hlen : 1 + 1 + 2 * (a + 1) + 2 * (encOneStack T.tm k t).length =
        2 * (encOneStack T.tm k (x :: t)).length := by
      rw [encOneStack_cons, List.length_append, encSym_length]
      omega
    rw [hlen] at hstep
    rwa [hcons]

private lemma s2_seek_list (T : TM2ComputableAux Bool Bool) (S : ∀ k : T.tm.K, List (T.tm.Γ k))
    (cont : SimCont T.tm) :
    ∀ (l : List (Fin (kCard T.tm))) (hl : l.length ≤ kCard T.tm) (tail sR : List Bool),
      let pref := l.flatMap (fun j => encOneStack T.tm ((kEquiv T.tm).symm j) (S ((kEquiv T.tm).symm j)))
      s2Reaches (compileTM T) (2 * pref.length)
        ⟨.seek ⟨l.length, by omega⟩ cont, pref ++ tail, sR⟩
        ⟨.seek ⟨0, by omega⟩ cont, tail, pref.reverse ++ sR⟩
  | [], _, tail, sR => by
    simp [s2Reaches_refl]
  | j :: rest, hl, tail, sR => by
    intro pref
    set k := (kEquiv T.tm).symm j
    set e1 := encOneStack T.tm k (S k)
    set er := rest.flatMap (fun j' => encOneStack T.tm ((kEquiv T.tm).symm j') (S ((kEquiv T.tm).symm j')))
    have hpref : pref = e1 ++ er := by simp [pref, e1, er, k]
    have h1 := s2_seek_one T rest.length (by simp at hl; omega) cont k (S k) (er ++ tail) sR
    have h2 := s2_seek_list T S cont rest (by simp at hl; omega) tail (e1.reverse ++ sR)
    dsimp only at h2
    have hrev : er.reverse ++ (e1.reverse ++ sR) = pref.reverse ++ sR := by
      rw [hpref, List.reverse_append, List.append_assoc]
    rw [hrev] at h2
    have hstep := s2Reaches_trans (compileTM T) h1 h2
    have hlen : 2 * e1.length + 2 * er.length = 2 * pref.length := by
      rw [hpref, List.length_append]; omega
    rw [hlen] at hstep
    have hconsLen : (j :: rest).length = rest.length + 1 := rfl
    simpa [hpref, List.append_assoc, hconsLen] using hstep

private lemma s2_seek_prefix (T : TM2ComputableAux Bool Bool) (S : ∀ k : T.tm.K, List (T.tm.Γ k))
    (cont : SimCont T.tm) (k : T.tm.K) (tail : List Bool) :
    s2Reaches (compileTM T) (2 * (prefixStacks T.tm S (kEquiv T.tm k)).length)
      ⟨.seek ⟨(kEquiv T.tm k).val, by omega⟩ cont, prefixStacks T.tm S (kEquiv T.tm k) ++ tail, []⟩
      ⟨.seek ⟨0, by omega⟩ cont, tail, (prefixStacks T.tm S (kEquiv T.tm k)).reverse⟩ := by
  have hlen : ((List.finRange (kCard T.tm)).take (kEquiv T.tm k).val).length = (kEquiv T.tm k).val := by
    rw [List.length_take, List.length_finRange, Nat.min_eq_left (by omega)]
  have h := s2_seek_list T S cont ((List.finRange (kCard T.tm)).take (kEquiv T.tm k).val)
    (by rw [hlen]; omega) tail []
  simpa [prefixStacks, hlen] using h

private lemma s2_readCount (T : TM2ComputableAux Bool Bool) (cont : SimCont T.tm) :
    ∀ (d j : ℕ) (hjd : j + d < alphaBound T.tm) (rest sR : List Bool),
      let onDone : SimQ T.tm :=
        match cont with
        | .checkOut =>
          if symOf T.tm T.tm.k₁ ⟨j + d, hjd⟩ = some (T.outputAlphabet.invFun true) then .finishAccept else .finishReject
        | .exec ⟨q, hq⟩ v =>
          match q with
          | .pop k f q' =>
            .rewind (.exec ⟨q', mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
              (f v (symOf T.tm k ⟨j + d, hjd⟩)))
          | .peek k f q' =>
            .pushSymFalse ⟨j + d, hjd⟩ (.exec ⟨q', mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
              (f v (symOf T.tm k ⟨j + d, hjd⟩)))
          | _ => .finishReject
      s2Reaches (compileTM T) (d + 1)
        ⟨.readCount ⟨j, by omega⟩ cont, List.replicate d true ++ false :: rest, sR⟩
        ⟨onDone, rest, sR⟩
  | 0, j, hjd, rest, sR => by
    have hstep : s2Step (compileTM T) ⟨.readCount ⟨j, hjd⟩ cont, false :: rest, sR⟩ =
        .inr ⟨match cont with
          | .checkOut =>
            if symOf T.tm T.tm.k₁ ⟨j, hjd⟩ = some (T.outputAlphabet.invFun true) then .finishAccept else .finishReject
          | .exec ⟨q, hq⟩ v =>
            match q with
            | .pop k f q' =>
              .rewind (.exec ⟨q', mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
                (f v (symOf T.tm k ⟨j, hjd⟩)))
            | .peek k f q' =>
              .pushSymFalse ⟨j, hjd⟩ (.exec ⟨q', mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq⟩
                (f v (symOf T.tm k ⟨j, hjd⟩)))
            | _ => .finishReject, rest, sR⟩ := rfl
    simpa using s2Reaches_step (compileTM T) hstep
  | d + 1, j, hjd, rest, sR => by
    have hj1 : j + 1 < alphaBound T.tm := by omega
    have hstep : s2Step (compileTM T)
        ⟨.readCount ⟨j, by omega⟩ cont, true :: (List.replicate d true ++ false :: rest), sR⟩ =
        .inr ⟨.readCount ⟨j + 1, hj1⟩ cont, List.replicate d true ++ false :: rest, sR⟩ := by
      simp [s2Step, compileTM, dif_pos hj1]
    have hih := s2_readCount T cont d (j + 1) (by omega) rest sR
    have hadd : j + 1 + d = j + (d + 1) := by omega
    have hfin : (⟨j + 1 + d, by omega⟩ : Fin (alphaBound T.tm)) = ⟨j + (d + 1), hjd⟩ :=
      Fin.ext hadd
    simp only [hfin] at hih
    have hr := s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep) hih
    have hlen : 1 + (d + 1) = d + 1 + 1 := by omega
    rw [hlen] at hr
    simpa [List.replicate_succ] using hr

/- ### Init phase verification -/

private lemma s2_initPre (T : TM2ComputableAux Bool Bool) :
    ∀ (r : ℕ) (hr : r < kCard T.tm + 1) (sL sR : List Bool),
      s2Reaches (compileTM T) r
        ⟨.initPre ⟨r, hr⟩, sL, sR⟩
        ⟨.initPre ⟨0, by omega⟩, sL, List.replicate r false ++ sR⟩
  | 0, _, sL, sR => by simp [s2Reaches_refl]
  | r + 1, hr, sL, sR => by
    have h1 : s2Step (compileTM T) ⟨.initPre ⟨r + 1, hr⟩, sL, sR⟩ =
        .inr ⟨.initPre ⟨r, by omega⟩, sL, false :: sR⟩ := rfl
    have h2 := s2_initPre T r (by omega) sL (false :: sR)
    have hrep : List.replicate r false ++ (false :: sR) = List.replicate (r + 1) false ++ sR := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at h2
    have hstep := s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) h2
    have hadd : 1 + r = r + 1 := by omega
    rwa [hadd] at hstep

private lemma s2_initPushTrue (T : TM2ComputableAux Bool Bool) :
    ∀ (r : ℕ) (hr : r < alphaBound T.tm + 1) (sL sR : List Bool),
      s2Reaches (compileTM T) (r + 1)
        ⟨.initPushTrue ⟨r, hr⟩, sL, sR⟩
        ⟨.initLoop, sL, false :: List.replicate r true ++ sR⟩
  | 0, hr, sL, sR => by
    have h1 : s2Step (compileTM T) ⟨.initPushTrue ⟨0, hr⟩, sL, sR⟩ =
        .inr ⟨.initLoop, sL, false :: sR⟩ := rfl
    simpa using s2Reaches_step (compileTM T) h1
  | r + 1, hr, sL, sR => by
    have h1 : s2Step (compileTM T) ⟨.initPushTrue ⟨r + 1, hr⟩, sL, sR⟩ =
        .inr ⟨.initPushTrue ⟨r, by omega⟩, sL, true :: sR⟩ := rfl
    have h2 := s2_initPushTrue T r (by omega) sL (true :: sR)
    have hrep : false :: List.replicate r true ++ (true :: sR) =
        false :: List.replicate (r + 1) true ++ sR := by
      simp [List.replicate_succ', List.append_assoc]
    rw [hrep] at h2
    have hstep := s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) h2
    have hadd : 1 + (r + 1) = r + 1 + 1 := by omega
    rwa [hadd] at hstep

private lemma s2_initLoop (T : TM2ComputableAux Bool Bool) :
    ∀ (inp sR : List Bool),
      ∃ t ≤ (alphaBound T.tm + 2) * inp.length + 1,
        s2Reaches (compileTM T) t
          ⟨.initLoop, inp, sR⟩
          ⟨.initPost ⟨kCard T.tm - (kEquiv T.tm T.tm.k₀).val, by omega⟩, [],
            ((inp.map T.inputAlphabet.invFun).flatMap
              (fun x => encSym (idxOf T.tm T.tm.k₀ x).val)).reverse ++ sR⟩
  | [], sR => by
    have h1 : s2Step (compileTM T) ⟨.initLoop, [], sR⟩ =
        .inr ⟨.initPost ⟨kCard T.tm - (kEquiv T.tm T.tm.k₀).val, by omega⟩, [], sR⟩ := rfl
    exact ⟨1, by omega, by simpa using s2Reaches_step (compileTM T) h1⟩
  | b :: rest, sR => by
    set c := (idxOf T.tm T.tm.k₀ (T.inputAlphabet.invFun b)).val
    have hc : c < alphaBound T.tm := (idxOf T.tm T.tm.k₀ (T.inputAlphabet.invFun b)).isLt
    have h1 : s2Step (compileTM T) ⟨.initLoop, b :: rest, sR⟩ =
        .inr ⟨.initPushTrue ⟨c + 1, by omega⟩, rest, sR⟩ := by
      cases b <;> rfl
    have h2 := s2_initPushTrue T (c + 1) (by omega) rest sR
    obtain ⟨t3, ht3, h3⟩ := s2_initLoop T rest (false :: List.replicate (c + 1) true ++ sR)
    have hrev :
        ((rest.map T.inputAlphabet.invFun).flatMap (fun x => encSym (idxOf T.tm T.tm.k₀ x).val)).reverse ++
          (false :: List.replicate (c + 1) true ++ sR) =
        (((b :: rest).map T.inputAlphabet.invFun).flatMap (fun x => encSym (idxOf T.tm T.tm.k₀ x).val)).reverse ++ sR := by
      simp only [List.map_cons, List.flatMap_cons, List.reverse_append, List.append_assoc]
      congr 1
      have hsym : (encSym c).reverse = false :: List.replicate (c + 1) true := by simp [encSym]
      exact congrArg (· ++ sR) hsym.symm
    rw [hrev] at h3
    refine ⟨1 + (c + 2) + t3, ?_, s2Reaches_trans (compileTM T)
      (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) h2) h3⟩
    simp only [List.length_cons]
    nlinarith

private lemma s2_initPost (T : TM2ComputableAux Bool Bool) :
    ∀ (r : ℕ) (hr : r + 1 < kCard T.tm + 1) (sR : List Bool),
      s2Reaches (compileTM T) (r + 1)
        ⟨.initPost ⟨r + 1, hr⟩, [], sR⟩
        ⟨.rewind (.exec ⟨T.tm.m T.tm.main, mem_allStmts_label T.tm T.tm.main⟩ T.tm.initialState),
          [], List.replicate (r + 1) false ++ sR⟩
  | 0, hr, sR => by
    have h1 : s2Step (compileTM T) ⟨.initPost ⟨1, hr⟩, [], sR⟩ =
        .inr ⟨.rewind (.exec ⟨T.tm.m T.tm.main, mem_allStmts_label T.tm T.tm.main⟩ T.tm.initialState),
          [], false :: sR⟩ := rfl
    simpa using s2Reaches_step (compileTM T) h1
  | r + 1, hr, sR => by
    have h1 : s2Step (compileTM T) ⟨.initPost ⟨r + 2, hr⟩, [], sR⟩ =
        .inr ⟨.initPost ⟨r + 1, by omega⟩, [], false :: sR⟩ := rfl
    have h2 := s2_initPost T r (by omega) (false :: sR)
    have hrep : List.replicate (r + 1) false ++ (false :: sR) =
        List.replicate (r + 2) false ++ sR := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    rw [hrep] at h2
    have hstep := s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) h1) h2
    have hadd : 1 + (r + 1) = r + 2 := by omega
    rwa [hadd] at hstep

private lemma encStacks_initList (T : TM2ComputableAux Bool Bool) (inp : List Bool) :
    encStacks T.tm (initList T.tm (inp.map T.inputAlphabet.invFun)).stk =
      List.replicate (kEquiv T.tm T.tm.k₀).val false ++
      encOneStack T.tm T.tm.k₀ (inp.map T.inputAlphabet.invFun) ++
      List.replicate (kCard T.tm - 1 - (kEquiv T.tm T.tm.k₀).val) false := by
  rw [encStacks_split T.tm _ T.tm.k₀]
  have hk0 : (initList T.tm (inp.map T.inputAlphabet.invFun)).stk T.tm.k₀ =
      inp.map T.inputAlphabet.invFun := by
    simp [initList]
  have hpre : prefixStacks T.tm (initList T.tm (inp.map T.inputAlphabet.invFun)).stk (kEquiv T.tm T.tm.k₀) =
      List.replicate (kEquiv T.tm T.tm.k₀).val false := by
    unfold prefixStacks
    have hcongr :
        ((List.finRange (kCard T.tm)).take (kEquiv T.tm T.tm.k₀).val).flatMap
          (fun j => encOneStack T.tm ((kEquiv T.tm).symm j)
            ((initList T.tm (inp.map T.inputAlphabet.invFun)).stk ((kEquiv T.tm).symm j))) =
        ((List.finRange (kCard T.tm)).take (kEquiv T.tm T.tm.k₀).val).flatMap (fun _ => [false]) := by
      apply List.flatMap_congr
      intro j hj
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
      rw [List.length_take, List.length_finRange] at hidx
      rw [List.getElem_take, List.getElem_finRange]
      have hne : (kEquiv T.tm).symm ⟨idx, by omega⟩ ≠ T.tm.k₀ := fun h => by
        have := congrArg (kEquiv T.tm) h
        simp only [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this
        dsimp only at this
        omega
      simp [initList, dif_neg hne, encOneStack]
    rw [hcongr]
    have hfm : ∀ (l : List (Fin (kCard T.tm))), l.flatMap (fun _ => [false]) = List.replicate l.length false := by
      intro l
      induction l with
      | nil => rfl
      | cons _ t ih => simp [ih, List.replicate_succ]
    refine (hfm _).trans ?_
    rw [List.length_take, List.length_finRange, Nat.min_eq_left (by have := (kEquiv T.tm T.tm.k₀).isLt; omega)]
  have hsuf : suffixStacks T.tm (initList T.tm (inp.map T.inputAlphabet.invFun)).stk (kEquiv T.tm T.tm.k₀) =
      List.replicate (kCard T.tm - 1 - (kEquiv T.tm T.tm.k₀).val) false := by
    unfold suffixStacks
    have hcongr :
        ((List.finRange (kCard T.tm)).drop ((kEquiv T.tm T.tm.k₀).val + 1)).flatMap
          (fun j => encOneStack T.tm ((kEquiv T.tm).symm j)
            ((initList T.tm (inp.map T.inputAlphabet.invFun)).stk ((kEquiv T.tm).symm j))) =
        ((List.finRange (kCard T.tm)).drop ((kEquiv T.tm T.tm.k₀).val + 1)).flatMap (fun _ => [false]) := by
      apply List.flatMap_congr
      intro j hj
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
      rw [List.length_drop, List.length_finRange] at hidx
      rw [List.getElem_drop, List.getElem_finRange]
      have hne : (kEquiv T.tm).symm ⟨(kEquiv T.tm T.tm.k₀).val + 1 + idx, by omega⟩ ≠ T.tm.k₀ := fun h => by
        have := congrArg (kEquiv T.tm) h
        simp only [Equiv.apply_symm_apply] at this
        have := congrArg Fin.val this
        dsimp only at this
        omega
      simp [initList, dif_neg hne, encOneStack]
    rw [hcongr]
    have hfm : ∀ (l : List (Fin (kCard T.tm))), l.flatMap (fun _ => [false]) = List.replicate l.length false := by
      intro l
      induction l with
      | nil => rfl
      | cons _ t ih => simp [ih, List.replicate_succ]
    refine (hfm _).trans ?_
    rw [List.length_drop, List.length_finRange]
    congr 1
    omega
  rw [hk0, hpre, hsuf]

private lemma s2_init (T : TM2ComputableAux Bool Bool) (inp : List Bool) :
    ∃ t ≤ 3 * (alphaBound T.tm + 2) * inp.length + 3 * kCard T.tm + 5,
      s2Reaches (compileTM T) t
        ⟨(compileTM T).start, inp, []⟩
        ⟨.run ⟨T.tm.m T.tm.main, mem_allStmts_label T.tm T.tm.main⟩ T.tm.initialState,
          encStacks T.tm (initList T.tm (inp.map T.inputAlphabet.invFun)).stk, []⟩ := by
  have hk0lt : (kEquiv T.tm T.tm.k₀).val < kCard T.tm := (kEquiv T.tm T.tm.k₀).isLt
  have h1 := s2_initPre T (kEquiv T.tm T.tm.k₀).val (by omega) inp []
  simp only [List.append_nil] at h1
  -- Note: initPre 0 and initLoop have the exact same instruction!
  obtain ⟨t2, ht2, h2⟩ := s2_initLoop T inp (List.replicate (kEquiv T.tm T.tm.k₀).val false)
  have h2' : s2Reaches (compileTM T) t2
      ⟨.initPre ⟨0, by omega⟩, inp, List.replicate (kEquiv T.tm T.tm.k₀).val false⟩
      ⟨.initPost ⟨kCard T.tm - (kEquiv T.tm T.tm.k₀).val, by omega⟩, [],
        ((inp.map T.inputAlphabet.invFun).flatMap
          (fun x => encSym (idxOf T.tm T.tm.k₀ x).val)).reverse ++
        List.replicate (kEquiv T.tm T.tm.k₀).val false⟩ := by
    cases t2 with
    | zero => cases h2
    | succ t2' =>
      rcases h2 with ⟨c', hstep, hrest⟩
      exact ⟨c', hstep, hrest⟩
  have hpostPos : kCard T.tm - (kEquiv T.tm T.tm.k₀).val =
      (kCard T.tm - 1 - (kEquiv T.tm T.tm.k₀).val) + 1 := by omega
  have h3 := s2_initPost T (kCard T.tm - 1 - (kEquiv T.tm T.tm.k₀).val) (by omega)
    (((inp.map T.inputAlphabet.invFun).flatMap
      (fun x => encSym (idxOf T.tm T.tm.k₀ x).val)).reverse ++
      List.replicate (kEquiv T.tm T.tm.k₀).val false)
  have hfinEq :
      (⟨kCard T.tm - (kEquiv T.tm T.tm.k₀).val, by omega⟩ : Fin (kCard T.tm + 1)) =
      ⟨(kCard T.tm - 1 - (kEquiv T.tm T.tm.k₀).val) + 1, by omega⟩ := Fin.ext hpostPos
  rw [hfinEq] at h2'
  set sRfinal :=
    List.replicate ((kCard T.tm - 1 - (kEquiv T.tm T.tm.k₀).val) + 1) false ++
    (((inp.map T.inputAlphabet.invFun).flatMap
      (fun x => encSym (idxOf T.tm T.tm.k₀ x).val)).reverse ++
      List.replicate (kEquiv T.tm T.tm.k₀).val false)
  have h4 := s2_rewind T ⟨T.tm.m T.tm.main, mem_allStmts_label T.tm T.tm.main⟩ T.tm.initialState sRfinal []
  simp only [List.append_nil] at h4
  have hsRrev : sRfinal.reverse = encStacks T.tm (initList T.tm (inp.map T.inputAlphabet.invFun)).stk := by
    rw [encStacks_initList]
    dsimp only [sRfinal, encOneStack]
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_reverse, List.append_assoc]
    rw [List.replicate_succ, List.cons_append]
    simp
  rw [hsRrev] at h4
  have hlenEnc : (encStacks T.tm (initList T.tm (inp.map T.inputAlphabet.invFun)).stk).length ≤
      (alphaBound T.tm + 1) * inp.length + kCard T.tm := by
    rw [encStacks_initList]
    have h1 := encOneStack_length_le T.tm T.tm.k₀ (inp.map T.inputAlphabet.invFun)
    simp only [List.length_append, List.length_replicate, List.length_map] at h1 ⊢
    omega
  have hsRlen : sRfinal.length = (encStacks T.tm (initList T.tm (inp.map T.inputAlphabet.invFun)).stk).length := by
    rw [← hsRrev, List.length_reverse]
  refine ⟨(kEquiv T.tm T.tm.k₀).val + t2 + ((kCard T.tm - 1 - (kEquiv T.tm T.tm.k₀).val) + 1) + (2 * sRfinal.length + 1),
    ?_,
    s2Reaches_trans (compileTM T) (s2Reaches_trans (compileTM T) (s2Reaches_trans (compileTM T) h1 h2') h3) h4⟩
  have h1' : (alphaBound T.tm + 2) * inp.length + 2 * ((alphaBound T.tm + 1) * inp.length) ≤
      3 * (alphaBound T.tm + 2) * inp.length := by
    have hle : (alphaBound T.tm + 1) * inp.length ≤ (alphaBound T.tm + 2) * inp.length :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 3 * (alphaBound T.tm + 2) * inp.length =
        (alphaBound T.tm + 2) * inp.length + 2 * ((alphaBound T.tm + 2) * inp.length) := by ring
    omega
  omega

/- ### Simulation of TM2.stepAux and iterated TM2.step -/

private def stmtOps {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtOps q
  | .peek _ _ q => 1 + stmtOps q
  | .pop _ _ q => 1 + stmtOps q
  | .load _ q => 1 + stmtOps q
  | .branch _ q₁ q₂ => 1 + max (stmtOps q₁) (stmtOps q₂)
  | .goto _ => 1
  | .halt => 1

private lemma stmtOps_pos {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ stmtOps q := by
  cases q <;> simp [stmtOps]

private lemma s2_stepAux (T : TM2ComputableAux Bool Bool) :
    ∀ (q : TM2.Stmt T.tm.Γ T.tm.Λ T.tm.σ) (hq : q ∈ allStmts T.tm)
      (v : T.tm.σ) (S : ∀ k : T.tm.K, List (T.tm.Γ k)),
      AllValid T.tm S →
      let c' := TM2.stepAux q v S
      AllValid T.tm c'.stk ∧
      (encStacks T.tm c'.stk).length ≤
        (encStacks T.tm S).length + (alphaBound T.tm + 1) * stmtOps q ∧
      ∃ t ≤ stmtOps q * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * stmtOps q) +
            4 * alphaBound T.tm + 12),
        match c'.l with
        | some l' =>
          s2Reaches (compileTM T) t
            ⟨.run ⟨q, hq⟩ v, encStacks T.tm S, []⟩
            ⟨.run ⟨T.tm.m l', mem_allStmts_label T.tm l'⟩ c'.var, encStacks T.tm c'.stk, []⟩
        | none =>
          s2Reaches (compileTM T) t
            ⟨.run ⟨q, hq⟩ v, encStacks T.tm S, []⟩
            ⟨.seek ⟨(kEquiv T.tm T.tm.k₁).val, by omega⟩ .checkOut, encStacks T.tm c'.stk, []⟩ := by
  intro q
  induction q with
  | load f q' ih =>
    intro hq v S hval
    simp only [TM2.stepAux]
    have hq' : q' ∈ allStmts T.tm :=
      mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
    have hstep : s2Step (compileTM T) ⟨.run ⟨.load f q', hq⟩ v, encStacks T.tm S, []⟩ =
        .inr ⟨.run ⟨q', hq'⟩ (f v), encStacks T.tm S, []⟩ := rfl
    obtain ⟨hval', hlen', t', ht', hr'⟩ := ih hq' (f v) S hval
    refine ⟨hval', ?_, 1 + t', ?_, ?_⟩
    · simp only [stmtOps, Nat.mul_add, Nat.mul_one]; omega
    · simp only [stmtOps]
      have hpos := stmtOps_pos q'
      have hmul : (alphaBound T.tm + 1) * (1 + stmtOps q') =
          (alphaBound T.tm + 1) + (alphaBound T.tm + 1) * stmtOps q' := by ring
      have h1 : stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * stmtOps q') + 4 * alphaBound T.tm + 12) ≤
          stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) := by
        apply Nat.mul_le_mul_left; omega
      have h2 : (1 + stmtOps q') * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) =
          (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) +
          stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) := by ring
      omega
    · cases hl : (TM2.stepAux q' (f v) S).l with
      | none =>
        rw [hl] at hr'
        exact s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep) hr'
      | some l' =>
        rw [hl] at hr'
        exact s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep) hr'
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hq v S hval
    have hq₁ : q₁ ∈ allStmts T.tm :=
      mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
    have hq₂ : q₂ ∈ allStmts T.tm :=
      mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
    cases hfv : f v with
    | true =>
      have hstep : s2Step (compileTM T) ⟨.run ⟨.branch f q₁ q₂, hq⟩ v, encStacks T.tm S, []⟩ =
          .inr ⟨.run ⟨q₁, hq₁⟩ v, encStacks T.tm S, []⟩ := by
        simp [s2Step, compileTM, hfv]
      obtain ⟨hval', hlen', t', ht', hr'⟩ := ih₁ hq₁ v S hval
      have hmax : stmtOps q₁ ≤ max (stmtOps q₁) (stmtOps q₂) := le_max_left _ _
      simp only [TM2.stepAux, hfv, cond_true]
      refine ⟨hval', ?_, 1 + t', ?_, ?_⟩
      · simp only [stmtOps]
        have : (alphaBound T.tm + 1) * stmtOps q₁ ≤ (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂)) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · simp only [stmtOps]
        have h1 : stmtOps q₁ * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * stmtOps q₁) + 4 * alphaBound T.tm + 12) ≤
            max (stmtOps q₁) (stmtOps q₂) * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂))) + 4 * alphaBound T.tm + 12) := by
          apply Nat.mul_le_mul hmax
          have : (alphaBound T.tm + 1) * stmtOps q₁ ≤ (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂)) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have h2 : (1 + max (stmtOps q₁) (stmtOps q₂)) * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂))) + 4 * alphaBound T.tm + 12) =
            (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂))) + 4 * alphaBound T.tm + 12) +
            max (stmtOps q₁) (stmtOps q₂) * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂))) + 4 * alphaBound T.tm + 12) := by ring
        omega
      · cases hl : (TM2.stepAux q₁ v S).l with
        | none =>
          rw [hl] at hr'
          exact s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep) hr'
        | some l' =>
          rw [hl] at hr'
          exact s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep) hr'
    | false =>
      have hstep : s2Step (compileTM T) ⟨.run ⟨.branch f q₁ q₂, hq⟩ v, encStacks T.tm S, []⟩ =
          .inr ⟨.run ⟨q₂, hq₂⟩ v, encStacks T.tm S, []⟩ := by
        simp [s2Step, compileTM, hfv]
      obtain ⟨hval', hlen', t', ht', hr'⟩ := ih₂ hq₂ v S hval
      have hmax : stmtOps q₂ ≤ max (stmtOps q₁) (stmtOps q₂) := le_max_right _ _
      simp only [TM2.stepAux, hfv, cond_false]
      refine ⟨hval', ?_, 1 + t', ?_, ?_⟩
      · simp only [stmtOps]
        have : (alphaBound T.tm + 1) * stmtOps q₂ ≤ (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂)) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · simp only [stmtOps]
        have h1 : stmtOps q₂ * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * stmtOps q₂) + 4 * alphaBound T.tm + 12) ≤
            max (stmtOps q₁) (stmtOps q₂) * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂))) + 4 * alphaBound T.tm + 12) := by
          apply Nat.mul_le_mul hmax
          have : (alphaBound T.tm + 1) * stmtOps q₂ ≤ (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂)) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have h2 : (1 + max (stmtOps q₁) (stmtOps q₂)) * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂))) + 4 * alphaBound T.tm + 12) =
            (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂))) + 4 * alphaBound T.tm + 12) +
            max (stmtOps q₁) (stmtOps q₂) * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + max (stmtOps q₁) (stmtOps q₂))) + 4 * alphaBound T.tm + 12) := by ring
        omega
      · cases hl : (TM2.stepAux q₂ v S).l with
        | none =>
          rw [hl] at hr'
          exact s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep) hr'
        | some l' =>
          rw [hl] at hr'
          exact s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep) hr'
  | goto f =>
    intro hq v S hval
    simp only [TM2.stepAux]
    have hstep : s2Step (compileTM T) ⟨.run ⟨.goto f, hq⟩ v, encStacks T.tm S, []⟩ =
        .inr ⟨.run ⟨T.tm.m (f v), mem_allStmts_label T.tm (f v)⟩ v, encStacks T.tm S, []⟩ := rfl
    refine ⟨hval, by simp [stmtOps], 1, by simp [stmtOps], s2Reaches_step (compileTM T) hstep⟩
  | halt =>
    intro hq v S hval
    simp only [TM2.stepAux]
    have hstep : s2Step (compileTM T) ⟨.run ⟨.halt, hq⟩ v, encStacks T.tm S, []⟩ =
        .inr ⟨.seek ⟨(kEquiv T.tm T.tm.k₁).val, by have := (kEquiv T.tm T.tm.k₁).isLt; omega⟩ .checkOut, encStacks T.tm S, []⟩ := rfl
    refine ⟨hval, by simp [stmtOps], 1, by simp [stmtOps], s2Reaches_step (compileTM T) hstep⟩
  | push k f q' ih =>
    intro hq v S hval
    simp only [TM2.stepAux]
    have hq' : q' ∈ allStmts T.tm :=
      mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
    set S1 := Function.update S k (f v :: S k)
    have hval1 : AllValid T.tm S1 := by
      intro k' x hx
      by_cases hk : k' = k
      · subst hk
        simp only [S1, Function.update_self, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact mem_stackAlpha_of_push T.tm hq v
        · exact hval k' x hx
      · simp only [S1, Function.update_of_ne hk] at hx
        exact hval k' x hx
    have hsplit := encStacks_split T.tm S k
    set pref := prefixStacks T.tm S (kEquiv T.tm k)
    set suf := suffixStacks T.tm S (kEquiv T.tm k)
    have hprefLe : pref.length ≤ (encStacks T.tm S).length := by
      rw [hsplit]; simp only [List.length_append]; omega
    have hlen1 : (encStacks T.tm S1).length ≤ (encStacks T.tm S).length + (alphaBound T.tm + 1) := by
      rw [encStacks_update, hsplit]
      dsimp only [pref, suf]
      simp only [List.length_append, encOneStack_cons, encSym_length]
      have hlt := (idxOf T.tm k (f v)).isLt
      omega
    have hstep1 : s2Step (compileTM T) ⟨.run ⟨.push k f q', hq⟩ v, encStacks T.tm S, []⟩ =
        .inr ⟨.seek ⟨(kEquiv T.tm k).val, by have := (kEquiv T.tm k).isLt; omega⟩ (.exec ⟨.push k f q', hq⟩ v),
          encStacks T.tm S, []⟩ := rfl
    have hseek := s2_seek_prefix T S (.exec ⟨.push k f q', hq⟩ v) k (encOneStack T.tm k (S k) ++ suf)
    rw [← List.append_assoc, ← hsplit] at hseek
    set a := idxOf T.tm k (f v)
    have hstepPushF : s2Step (compileTM T)
        ⟨.seek ⟨0, by omega⟩ (.exec ⟨.push k f q', hq⟩ v), encOneStack T.tm k (S k) ++ suf, pref.reverse⟩ =
        .inr ⟨.pushSymTrue ⟨a.val + 1, by have := a.isLt; omega⟩ (.exec ⟨q', hq'⟩ v),
          false :: (encOneStack T.tm k (S k) ++ suf), pref.reverse⟩ := rfl
    have hpushT := s2_pushSymTrue T (.exec ⟨q', hq'⟩ v) a.val (by have := a.isLt; omega)
      (false :: (encOneStack T.tm k (S k) ++ suf)) pref.reverse
    have hsymEq : List.replicate (a.val + 1) true ++ (false :: (encOneStack T.tm k (S k) ++ suf)) =
        encOneStack T.tm k (f v :: S k) ++ suf := by
      rw [encOneStack_cons]
      simp [encSym, List.append_assoc, a]
    rw [hsymEq] at hpushT
    have hrew := s2_rewind T ⟨q', hq'⟩ v pref.reverse (encOneStack T.tm k (f v :: S k) ++ suf)
    simp only [List.reverse_reverse, List.length_reverse] at hrew
    have hS1eq : pref ++ (encOneStack T.tm k (f v :: S k) ++ suf) = encStacks T.tm S1 := by
      rw [encStacks_update, List.append_assoc]
    rw [hS1eq] at hrew
    have hpreOp := s2Reaches_trans (compileTM T)
      (s2Reaches_trans (compileTM T)
        (s2Reaches_trans (compileTM T)
          (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep1) hseek)
          (s2Reaches_step (compileTM T) hstepPushF))
        hpushT)
      hrew
    obtain ⟨hval', hlen', t', ht', hr'⟩ := ih hq' v S1 hval1
    have halt := a.isLt
    have hmul : (alphaBound T.tm + 1) * (1 + stmtOps q') =
        (alphaBound T.tm + 1) + (alphaBound T.tm + 1) * stmtOps q' := by ring
    refine ⟨hval', ?_,
      1 + 2 * pref.length + 1 + (a.val + 1) + (2 * pref.length + 1) + t', ?_, ?_⟩
    · simp only [stmtOps, hmul]; omega
    · simp only [stmtOps]
      have h1 : stmtOps q' * (4 * ((encStacks T.tm S1).length + (alphaBound T.tm + 1) * stmtOps q') + 4 * alphaBound T.tm + 12) ≤
          stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) := by
        apply Nat.mul_le_mul_left
        rw [hmul]
        omega
      have h2 : (1 + stmtOps q') * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) =
          (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) +
          stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) := by ring
      omega
    · cases hl : (TM2.stepAux q' v S1).l with
      | none =>
        rw [hl] at hr'
        exact s2Reaches_trans (compileTM T) hpreOp hr'
      | some l' =>
        rw [hl] at hr'
        exact s2Reaches_trans (compileTM T) hpreOp hr'
  | pop k f q' ih =>
    intro hq v S hval
    simp only [TM2.stepAux]
    have hq' : q' ∈ allStmts T.tm :=
      mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
    set S1 := Function.update S k (S k).tail
    set v1 := f v (S k).head?
    have hval1 : AllValid T.tm S1 := by
      intro k' x hx
      by_cases hk : k' = k
      · subst hk
        simp only [S1, Function.update_self] at hx
        exact hval k' x (List.mem_of_mem_tail hx)
      · simp only [S1, Function.update_of_ne hk] at hx
        exact hval k' x hx
    have hsplit := encStacks_split T.tm S k
    set pref := prefixStacks T.tm S (kEquiv T.tm k)
    set suf := suffixStacks T.tm S (kEquiv T.tm k)
    have hprefLe : pref.length ≤ (encStacks T.tm S).length := by
      rw [hsplit]; simp only [List.length_append]; omega
    have hstep1 : s2Step (compileTM T) ⟨.run ⟨.pop k f q', hq⟩ v, encStacks T.tm S, []⟩ =
        .inr ⟨.seek ⟨(kEquiv T.tm k).val, by have := (kEquiv T.tm k).isLt; omega⟩ (.exec ⟨.pop k f q', hq⟩ v),
          encStacks T.tm S, []⟩ := rfl
    have hseek := s2_seek_prefix T S (.exec ⟨.pop k f q', hq⟩ v) k (encOneStack T.tm k (S k) ++ suf)
    rw [← List.append_assoc, ← hsplit] at hseek
    have hS1eq : pref ++ (encOneStack T.tm k (S k).tail ++ suf) = encStacks T.tm S1 := by
      rw [encStacks_update, List.append_assoc]
    have hlen1 : (encStacks T.tm S1).length ≤ (encStacks T.tm S).length := by
      rw [encStacks_update, hsplit]
      dsimp only [pref, suf]
      cases hSk : S k with
      | nil => simp [List.length_append]
      | cons x xs =>
        simp only [List.tail_cons, encOneStack_cons, List.length_append]
        omega
    have hpreOp : ∃ t0 ≤ 4 * (encStacks T.tm S).length + 2 * alphaBound T.tm + 10,
        s2Reaches (compileTM T) t0
          ⟨.run ⟨.pop k f q', hq⟩ v, encStacks T.tm S, []⟩
          ⟨.run ⟨q', hq'⟩ v1, encStacks T.tm S1, []⟩ := by
      cases hSk : S k with
      | nil =>
        have hstepR : s2Step (compileTM T)
            ⟨.seek ⟨0, by omega⟩ (.exec ⟨.pop k f q', hq⟩ v), false :: suf, pref.reverse⟩ =
            .inr ⟨.readEmpty (.exec ⟨.pop k f q', hq⟩ v), suf, pref.reverse⟩ := rfl
        have hstepE : s2Step (compileTM T)
            ⟨.readEmpty (.exec ⟨.pop k f q', hq⟩ v), suf, pref.reverse⟩ =
            .inr ⟨.rewind (.exec ⟨q', hq'⟩ (f v none)), false :: suf, pref.reverse⟩ := rfl
        have hrew := s2_rewind T ⟨q', hq'⟩ (f v none) pref.reverse (false :: suf)
        simp only [List.reverse_reverse, List.length_reverse] at hrew
        have hS1eq' : pref ++ (false :: suf) = encStacks T.tm S1 := by
          simpa [hSk, encOneStack] using hS1eq
        have hv1eq : f v none = v1 := by simp [v1, hSk]
        rw [hS1eq'] at hrew
        rw [hSk, encOneStack_nil] at hseek
        refine ⟨1 + 2 * pref.length + 1 + 1 + (2 * pref.length + 1), by omega, ?_⟩
        rw [← hv1eq]
        exact s2Reaches_trans (compileTM T)
          (s2Reaches_trans (compileTM T)
            (s2Reaches_trans (compileTM T)
              (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep1) hseek)
              (s2Reaches_step (compileTM T) hstepR))
            (s2Reaches_step (compileTM T) hstepE))
          hrew
      | cons x xs =>
        set a := idxOf T.tm k x
        have hxMem : x ∈ stackAlpha T.tm k := hval k x (by simp [hSk])
        have hsym : symOf T.tm k a = some x := symOf_idxOf T.tm k x hxMem
        have hcons : encOneStack T.tm k (x :: xs) ++ suf =
            true :: (List.replicate a.val true ++ false :: (encOneStack T.tm k xs ++ suf)) := by
          rw [encOneStack_cons]; simp [encSym, List.replicate_succ, List.append_assoc, a]
        rw [hSk, hcons] at hseek
        have hstepR : s2Step (compileTM T)
            ⟨.seek ⟨0, by omega⟩ (.exec ⟨.pop k f q', hq⟩ v),
              true :: (List.replicate a.val true ++ false :: (encOneStack T.tm k xs ++ suf)), pref.reverse⟩ =
            .inr ⟨.readCount ⟨0, by unfold alphaBound; omega⟩ (.exec ⟨.pop k f q', hq⟩ v),
              List.replicate a.val true ++ false :: (encOneStack T.tm k xs ++ suf), pref.reverse⟩ := rfl
        have hrc := s2_readCount T (.exec ⟨.pop k f q', hq⟩ v) a.val 0 (by simp)
          (encOneStack T.tm k xs ++ suf) pref.reverse
        have hfinA : (⟨0 + a.val, by simp⟩ : Fin (alphaBound T.tm)) = a := by
          apply Fin.ext; simp
        simp only [hfinA, hsym] at hrc
        have hv1eq : f v (some x) = v1 := by simp [v1, hSk]
        have hrew := s2_rewind T ⟨q', hq'⟩ (f v (some x)) pref.reverse (encOneStack T.tm k xs ++ suf)
        simp only [List.reverse_reverse, List.length_reverse] at hrew
        have hS1eq' : pref ++ (encOneStack T.tm k xs ++ suf) = encStacks T.tm S1 := by
          simpa [hSk] using hS1eq
        rw [hS1eq'] at hrew
        have halt := a.isLt
        refine ⟨1 + 2 * pref.length + 1 + (a.val + 1) + (2 * pref.length + 1), by omega, ?_⟩
        rw [← hv1eq]
        exact s2Reaches_trans (compileTM T)
          (s2Reaches_trans (compileTM T)
            (s2Reaches_trans (compileTM T)
              (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep1) hseek)
              (s2Reaches_step (compileTM T) hstepR))
            hrc)
          hrew
    obtain ⟨t0, ht0, hr0⟩ := hpreOp
    obtain ⟨hval', hlen', t', ht', hr'⟩ := ih hq' v1 S1 hval1
    have hmul : (alphaBound T.tm + 1) * (1 + stmtOps q') =
        (alphaBound T.tm + 1) + (alphaBound T.tm + 1) * stmtOps q' := by ring
    refine ⟨hval', ?_, t0 + t', ?_, ?_⟩
    · simp only [stmtOps, hmul]; omega
    · simp only [stmtOps]
      have h1 : stmtOps q' * (4 * ((encStacks T.tm S1).length + (alphaBound T.tm + 1) * stmtOps q') + 4 * alphaBound T.tm + 12) ≤
          stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) := by
        apply Nat.mul_le_mul_left
        rw [hmul]
        omega
      have h2 : (1 + stmtOps q') * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) =
          (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) +
          stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) := by ring
      omega
    · cases hl : (TM2.stepAux q' v1 S1).l with
      | none =>
        rw [hl] at hr'
        exact s2Reaches_trans (compileTM T) hr0 hr'
      | some l' =>
        rw [hl] at hr'
        exact s2Reaches_trans (compileTM T) hr0 hr'
  | peek k f q' ih =>
    intro hq v S hval
    simp only [TM2.stepAux]
    have hq' : q' ∈ allStmts T.tm :=
      mem_allStmts_sub T.tm (by simp [TM2.stmts₁, TM2.stmts₁_self]) hq
    set v1 := f v (S k).head?
    have hsplit := encStacks_split T.tm S k
    set pref := prefixStacks T.tm S (kEquiv T.tm k)
    set suf := suffixStacks T.tm S (kEquiv T.tm k)
    have hprefLe : pref.length ≤ (encStacks T.tm S).length := by
      rw [hsplit]; simp only [List.length_append]; omega
    have hstep1 : s2Step (compileTM T) ⟨.run ⟨.peek k f q', hq⟩ v, encStacks T.tm S, []⟩ =
        .inr ⟨.seek ⟨(kEquiv T.tm k).val, by have := (kEquiv T.tm k).isLt; omega⟩ (.exec ⟨.peek k f q', hq⟩ v),
          encStacks T.tm S, []⟩ := rfl
    have hseek := s2_seek_prefix T S (.exec ⟨.peek k f q', hq⟩ v) k (encOneStack T.tm k (S k) ++ suf)
    rw [← List.append_assoc, ← hsplit] at hseek
    have hpreOp : ∃ t0 ≤ 4 * (encStacks T.tm S).length + 3 * alphaBound T.tm + 10,
        s2Reaches (compileTM T) t0
          ⟨.run ⟨.peek k f q', hq⟩ v, encStacks T.tm S, []⟩
          ⟨.run ⟨q', hq'⟩ v1, encStacks T.tm S, []⟩ := by
      cases hSk : S k with
      | nil =>
        have hstepR : s2Step (compileTM T)
            ⟨.seek ⟨0, by omega⟩ (.exec ⟨.peek k f q', hq⟩ v), false :: suf, pref.reverse⟩ =
            .inr ⟨.readEmpty (.exec ⟨.peek k f q', hq⟩ v), suf, pref.reverse⟩ := rfl
        have hstepE : s2Step (compileTM T)
            ⟨.readEmpty (.exec ⟨.peek k f q', hq⟩ v), suf, pref.reverse⟩ =
            .inr ⟨.rewind (.exec ⟨q', hq'⟩ (f v none)), false :: suf, pref.reverse⟩ := rfl
        have hrew := s2_rewind T ⟨q', hq'⟩ (f v none) pref.reverse (false :: suf)
        simp only [List.reverse_reverse, List.length_reverse] at hrew
        have hSeq : pref ++ (false :: suf) = encStacks T.tm S := by
          rw [hsplit, hSk, encOneStack_nil, List.append_assoc, List.singleton_append]
        have hv1eq : f v none = v1 := by simp [v1, hSk]
        rw [hSeq] at hrew
        rw [hSk, encOneStack_nil] at hseek
        refine ⟨1 + 2 * pref.length + 1 + 1 + (2 * pref.length + 1), by omega, ?_⟩
        rw [← hv1eq]
        exact s2Reaches_trans (compileTM T)
          (s2Reaches_trans (compileTM T)
            (s2Reaches_trans (compileTM T)
              (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep1) hseek)
              (s2Reaches_step (compileTM T) hstepR))
            (s2Reaches_step (compileTM T) hstepE))
          hrew
      | cons x xs =>
        set a := idxOf T.tm k x
        have hxMem : x ∈ stackAlpha T.tm k := hval k x (by simp [hSk])
        have hsym : symOf T.tm k a = some x := symOf_idxOf T.tm k x hxMem
        have hcons : encOneStack T.tm k (x :: xs) ++ suf =
            true :: (List.replicate a.val true ++ false :: (encOneStack T.tm k xs ++ suf)) := by
          rw [encOneStack_cons]; simp [encSym, List.replicate_succ, List.append_assoc, a]
        rw [hSk, hcons] at hseek
        have hstepR : s2Step (compileTM T)
            ⟨.seek ⟨0, by omega⟩ (.exec ⟨.peek k f q', hq⟩ v),
              true :: (List.replicate a.val true ++ false :: (encOneStack T.tm k xs ++ suf)), pref.reverse⟩ =
            .inr ⟨.readCount ⟨0, by unfold alphaBound; omega⟩ (.exec ⟨.peek k f q', hq⟩ v),
              List.replicate a.val true ++ false :: (encOneStack T.tm k xs ++ suf), pref.reverse⟩ := rfl
        have hrc := s2_readCount T (.exec ⟨.peek k f q', hq⟩ v) a.val 0 (by simp)
          (encOneStack T.tm k xs ++ suf) pref.reverse
        have hfinA : (⟨0 + a.val, by simp⟩ : Fin (alphaBound T.tm)) = a := by
          apply Fin.ext; simp
        simp only [hfinA, hsym] at hrc
        have hv1eq : f v (some x) = v1 := by simp [v1, hSk]
        have hpush := s2_pushSymFalse T a (.exec ⟨q', hq'⟩ (f v (some x)))
          (encOneStack T.tm k xs ++ suf) pref.reverse
        have hrew := s2_rewind T ⟨q', hq'⟩ (f v (some x)) pref.reverse
          (encSym a.val ++ (encOneStack T.tm k xs ++ suf))
        simp only [List.reverse_reverse, List.length_reverse] at hrew
        have hSeq : pref ++ (encSym a.val ++ (encOneStack T.tm k xs ++ suf)) = encStacks T.tm S := by
          rw [hsplit, hSk, encOneStack_cons, List.append_assoc, List.append_assoc]
        rw [hSeq] at hrew
        have halt := a.isLt
        refine ⟨1 + 2 * pref.length + 1 + (a.val + 1) + (a.val + 2) + (2 * pref.length + 1), by omega, ?_⟩
        rw [← hv1eq]
        exact s2Reaches_trans (compileTM T)
          (s2Reaches_trans (compileTM T)
            (s2Reaches_trans (compileTM T)
              (s2Reaches_trans (compileTM T)
                (s2Reaches_trans (compileTM T) (s2Reaches_step (compileTM T) hstep1) hseek)
                (s2Reaches_step (compileTM T) hstepR))
              hrc)
            hpush)
          hrew
    obtain ⟨t0, ht0, hr0⟩ := hpreOp
    obtain ⟨hval', hlen', t', ht', hr'⟩ := ih hq' v1 S hval
    have hmul : (alphaBound T.tm + 1) * (1 + stmtOps q') =
        (alphaBound T.tm + 1) + (alphaBound T.tm + 1) * stmtOps q' := by ring
    refine ⟨hval', ?_, t0 + t', ?_, ?_⟩
    · simp only [stmtOps, hmul]; omega
    · simp only [stmtOps]
      have h1 : stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * stmtOps q') + 4 * alphaBound T.tm + 12) ≤
          stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) := by
        apply Nat.mul_le_mul_left; omega
      have h2 : (1 + stmtOps q') * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) =
          (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) +
          stmtOps q' * (4 * ((encStacks T.tm S).length + (alphaBound T.tm + 1) * (1 + stmtOps q')) + 4 * alphaBound T.tm + 12) := by ring
      omega
    · cases hl : (TM2.stepAux q' v1 S).l with
      | none =>
        rw [hl] at hr'
        exact s2Reaches_trans (compileTM T) hr0 hr'
      | some l' =>
        rw [hl] at hr'
        exact s2Reaches_trans (compileTM T) hr0 hr'

private lemma s2_checkOut (T : TM2ComputableAux Bool Bool) (b : Bool)
    (S : ∀ k : T.tm.K, List (T.tm.Γ k))
    (hval : AllValid T.tm S)
    (hout : S T.tm.k₁ = [T.outputAlphabet.invFun b]) :
    ∃ t ≤ 2 * (encStacks T.tm S).length + alphaBound T.tm + 5,
      s2Eval (compileTM T) t
        ⟨.seek ⟨(kEquiv T.tm T.tm.k₁).val, by omega⟩ .checkOut, encStacks T.tm S, []⟩ = some b := by
  have hsplit := encStacks_split T.tm S T.tm.k₁
  set pref := prefixStacks T.tm S (kEquiv T.tm T.tm.k₁)
  set suf := suffixStacks T.tm S (kEquiv T.tm T.tm.k₁)
  have hprefLe : pref.length ≤ (encStacks T.tm S).length := by
    rw [hsplit]; simp only [List.length_append]; omega
  set x := T.outputAlphabet.invFun b
  set a := idxOf T.tm T.tm.k₁ x
  have hxMem : x ∈ stackAlpha T.tm T.tm.k₁ := hval T.tm.k₁ x (by simp [hout, x])
  have hsym : symOf T.tm T.tm.k₁ a = some x := symOf_idxOf T.tm T.tm.k₁ x hxMem
  have hseek := s2_seek_prefix T S .checkOut T.tm.k₁ (encOneStack T.tm T.tm.k₁ (S T.tm.k₁) ++ suf)
  rw [← List.append_assoc, ← hsplit] at hseek
  have hcons : encOneStack T.tm T.tm.k₁ (S T.tm.k₁) ++ suf =
      true :: (List.replicate a.val true ++ false :: (false :: suf)) := by
    rw [hout, encOneStack_cons, encOneStack_nil]
    simp [encSym, List.replicate_succ, List.append_assoc, a, x]
  rw [hcons] at hseek
  have hstepR : s2Step (compileTM T)
      ⟨.seek ⟨0, by omega⟩ .checkOut,
        true :: (List.replicate a.val true ++ false :: (false :: suf)), pref.reverse⟩ =
      .inr ⟨.readCount ⟨0, by unfold alphaBound; omega⟩ .checkOut,
        List.replicate a.val true ++ false :: (false :: suf), pref.reverse⟩ := rfl
  have hrc := s2_readCount T .checkOut a.val 0 (by simp) (false :: suf) pref.reverse
  have hfinA : (⟨0 + a.val, by simp⟩ : Fin (alphaBound T.tm)) = a := by
    apply Fin.ext; simp
  simp only [hfinA, hsym] at hrc
  have heqIff : some x = some (T.outputAlphabet.invFun true) ↔ b = true := by
    simp only [Option.some.injEq, x]
    exact T.outputAlphabet.symm.injective.eq_iff
  have hfinEval : s2Eval (compileTM T) 1
      ⟨if some x = some (T.outputAlphabet.invFun true) then .finishAccept else .finishReject,
        false :: suf, pref.reverse⟩ = some b := by
    cases b with
    | true =>
      have : some x = some (T.outputAlphabet.invFun true) := heqIff.mpr rfl
      rw [if_pos this]; rfl
    | false =>
      have : some x ≠ some (T.outputAlphabet.invFun true) := by
        intro h; exact Bool.false_ne_true (heqIff.mp h)
      rw [if_neg this]; rfl
  have hreach := s2Reaches_trans (compileTM T) (s2Reaches_trans (compileTM T) hseek (s2Reaches_step (compileTM T) hstepR)) hrc
  have halt := a.isLt
  exact ⟨2 * pref.length + 1 + (a.val + 1) + 1, by omega,
    s2Eval_of_reaches (compileTM T) hreach hfinEval⟩

private noncomputable def maxStmtOps (tm : FinTM2) : ℕ :=
  (Finset.univ.sup (fun l : tm.Λ => stmtOps (tm.m l))) + 1

private lemma iter_step_none {σ : Type*} (f : σ → Option σ) :
    ∀ m : ℕ, (flip bind f)^[m] none = none
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply]
    exact iter_step_none f m

private lemma s2_sim_iter (T : TM2ComputableAux Bool Bool) (b : Bool) :
    ∀ (steps : ℕ) (l : T.tm.Λ) (v : T.tm.σ) (S : ∀ k : T.tm.K, List (T.tm.Γ k)),
      AllValid T.tm S →
      (flip bind T.tm.step)^[steps] (some ⟨some l, v, S⟩) =
        some (haltList T.tm [T.outputAlphabet.invFun b]) →
      let D := maxStmtOps T.tm
      let A := alphaBound T.tm
      ∃ t ≤ (steps + 1) * D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1)) +
              4 * A + 12) +
            2 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1)) + A + 5,
        s2Eval (compileTM T) t
          ⟨.run ⟨T.tm.m l, mem_allStmts_label T.tm l⟩ v, encStacks T.tm S, []⟩ = some b := by
  intro steps
  induction steps with
  | zero =>
    intro l v S _ h
    simp only [Function.iterate_zero_apply] at h
    have hcfg := Option.some.inj h
    have := congrArg TM2.Cfg.l hcfg
    simp [haltList] at this
  | succ steps ih =>
    intro l v S hval h
    rw [Function.iterate_succ_apply] at h
    change (flip bind T.tm.step)^[steps] (some (TM2.stepAux (T.tm.m l) v S)) = _ at h
    set c' := TM2.stepAux (T.tm.m l) v S
    obtain ⟨hval', hlen', t1, ht1, hr1⟩ :=
      s2_stepAux T (T.tm.m l) (mem_allStmts_label T.tm l) v S hval
    have hD : stmtOps (T.tm.m l) ≤ maxStmtOps T.tm := by
      have := Finset.le_sup (f := fun l' : T.tm.Λ => stmtOps (T.tm.m l')) (Finset.mem_univ l)
      unfold maxStmtOps; omega
    set D := maxStmtOps T.tm
    set A := alphaBound T.tm
    have hDpos : 1 ≤ D := by unfold D maxStmtOps; omega
    cases hl : c'.l with
    | none =>
      rw [hl] at hr1
      have hhalt : c' = haltList T.tm [T.outputAlphabet.invFun b] := by
        cases steps with
        | zero =>
          simp only [Function.iterate_zero_apply] at h
          exact Option.some.inj h
        | succ steps' =>
          rw [Function.iterate_succ_apply] at h
          have hnone : T.tm.step c' = none := by
            cases hc : c' with
            | mk cl cv cs =>
              rw [hc] at hl; dsimp only at hl; subst hl; rfl
          change (flip bind T.tm.step)^[steps'] (T.tm.step c') = _ at h
          rw [hnone, iter_step_none] at h
          cases h
      have hout : c'.stk T.tm.k₁ = [T.outputAlphabet.invFun b] := by
        rw [hhalt]; simp [haltList]
      obtain ⟨t2, ht2, he2⟩ := s2_checkOut T b c'.stk hval' hout
      refine ⟨t1 + t2, ?_, s2Eval_of_reaches (compileTM T) hr1 he2⟩
      have hlen'A : (encStacks T.tm c'.stk).length ≤ (encStacks T.tm S).length + (A + 1) * stmtOps (T.tm.m l) := hlen'
      have hDA1 : (A + 1) * stmtOps (T.tm.m l) ≤ D * (A + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hD
      have hDA2 : D * (A + 1) ≤ D * (A + 1) * (steps + 1 + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hlenD : (encStacks T.tm c'.stk).length ≤ (encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1) := by
        omega
      have ht1A : t1 ≤ stmtOps (T.tm.m l) * (4 * ((encStacks T.tm S).length + (A + 1) * stmtOps (T.tm.m l)) + 4 * A + 12) := ht1
      have h1 : t1 ≤ D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) := by
        have hstep1 : stmtOps (T.tm.m l) * (4 * ((encStacks T.tm S).length + (A + 1) * stmtOps (T.tm.m l)) + 4 * A + 12) ≤
            D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) := by
          apply Nat.mul_le_mul hD
          omega
        omega
      have hmul : D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) ≤
          (steps + 1 + 1) * D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) := by
        apply Nat.mul_le_mul_right
        exact Nat.le_mul_of_pos_left D (by omega)
      have ht2A : t2 ≤ 2 * (encStacks T.tm c'.stk).length + A + 5 := ht2
      omega
    | some l' =>
      rw [hl] at hr1
      have hc'eq : c' = ⟨some l', c'.var, c'.stk⟩ := by
        cases hc : c' with
        | mk cl cv cs =>
          rw [hc] at hl; dsimp only at hl; subst hl; rfl
      rw [hc'eq] at h
      obtain ⟨t2, ht2, he2⟩ := ih l' c'.var c'.stk hval' h
      refine ⟨t1 + t2, ?_, s2Eval_of_reaches (compileTM T) hr1 he2⟩
      have hlen'A : (encStacks T.tm c'.stk).length ≤ (encStacks T.tm S).length + (A + 1) * stmtOps (T.tm.m l) := hlen'
      have hDA1 : (A + 1) * stmtOps (T.tm.m l) ≤ D * (A + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hD
      have hlenD : (encStacks T.tm c'.stk).length ≤ (encStacks T.tm S).length + D * (A + 1) := by
        omega
      have hDAstep : D * (A + 1) + D * (A + 1) * (steps + 1) = D * (A + 1) * (steps + 1 + 1) := by ring
      have hlenTot : (encStacks T.tm c'.stk).length + D * (A + 1) * (steps + 1) ≤
          (encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1) := by
        omega
      have hDA2 : D * (A + 1) ≤ D * (A + 1) * (steps + 1 + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have ht1A : t1 ≤ stmtOps (T.tm.m l) * (4 * ((encStacks T.tm S).length + (A + 1) * stmtOps (T.tm.m l)) + 4 * A + 12) := ht1
      have h1 : t1 ≤ D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) := by
        have hstep1 : stmtOps (T.tm.m l) * (4 * ((encStacks T.tm S).length + (A + 1) * stmtOps (T.tm.m l)) + 4 * A + 12) ≤
            D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) := by
          apply Nat.mul_le_mul hD
          omega
        omega
      have h2 : (steps + 1) * D * (4 * ((encStacks T.tm c'.stk).length + D * (A + 1) * (steps + 1)) + 4 * A + 12) ≤
          (steps + 1) * D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) := by
        apply Nat.mul_le_mul_left
        omega
      have hmul : (steps + 1 + 1) * D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) =
          (steps + 1) * D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) +
          D * (4 * ((encStacks T.tm S).length + D * (A + 1) * (steps + 1 + 1)) + 4 * A + 12) := by ring
      have ht2A : t2 ≤ (steps + 1) * D * (4 * ((encStacks T.tm c'.stk).length + D * (A + 1) * (steps + 1)) + 4 * A + 12) +
          2 * ((encStacks T.tm c'.stk).length + D * (A + 1) * (steps + 1)) + A + 5 := ht2
      omega

private lemma sim_time_arith (N Tval D A K L0 steps tInit tSim : ℕ)
    (hsteps : steps ≤ Tval)
    (hL0 : L0 ≤ (A + 1) * N + K)
    (htInit : tInit ≤ 3 * (A + 2) * N + 3 * K + 5)
    (htSim : tSim ≤ (steps + 1) * D * (4 * (L0 + D * (A + 1) * (steps + 1)) + 4 * A + 12) +
      2 * (L0 + D * (A + 1) * (steps + 1)) + A + 5) :
    tInit + tSim ≤ (20 * (D + 1) ^ 2 * (A + 2) + 10 * K * (D + 1) + 50) * (N + Tval + 1) ^ 2 + 1 := by
  set S := N + Tval + 1
  have hSpos : 1 ≤ S := by omega
  have hSsq : S ≤ S ^ 2 := by nlinarith
  have hS1 : steps + 1 ≤ S := by omega
  have hN : N ≤ S := by omega
  have hDsq : D ≤ (D + 1) ^ 2 := by nlinarith
  have hD1sq : D + 1 ≤ (D + 1) ^ 2 := by nlinarith
  have h1sq : 1 ≤ (D + 1) ^ 2 := by nlinarith
  have hDA_N : (A + 1) * N ≤ (A + 1) * S := Nat.mul_le_mul_left _ hN
  have hDA_S : D * (A + 1) * (steps + 1) ≤ D * (A + 1) * S := Nat.mul_le_mul_left _ hS1
  have hM : L0 + D * (A + 1) * (steps + 1) ≤ (D + 1) * (A + 1) * S + K := by
    have : (A + 1) * S + D * (A + 1) * S = (D + 1) * (A + 1) * S := by ring
    omega
  have hSim1 : (steps + 1) * D * (4 * (L0 + D * (A + 1) * (steps + 1)) + 4 * A + 12) ≤
      S * D * (4 * ((D + 1) * (A + 1) * S + K) + 4 * A + 12) := by
    apply Nat.mul_le_mul (Nat.mul_le_mul_right D hS1); omega
  set P := (D + 1) ^ 2 * (A + 2) * S ^ 2
  set Q := K * (D + 1) * S ^ 2
  have hPartA : S * D * (4 * ((D + 1) * (A + 1) * S)) ≤ 4 * P := by
    have h1 : D * (D + 1) ≤ (D + 1) ^ 2 := by nlinarith
    have h2 : D * (D + 1) * (A + 1) ≤ (D + 1) ^ 2 * (A + 2) := Nat.mul_le_mul h1 (by omega)
    have h3 : 4 * (D * (D + 1) * (A + 1)) * S ^ 2 ≤ 4 * ((D + 1) ^ 2 * (A + 2)) * S ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2)
    have hl : S * D * (4 * ((D + 1) * (A + 1) * S)) = 4 * (D * (D + 1) * (A + 1)) * S ^ 2 := by ring
    have hr : 4 * P = 4 * ((D + 1) ^ 2 * (A + 2)) * S ^ 2 := by dsimp only [P]; ring
    omega
  have hPartB : S * D * (4 * K) ≤ 4 * Q := by
    have h1 : D * K ≤ K * (D + 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left K (by omega)
    have h2 : 4 * (D * K) * S ≤ 4 * (K * (D + 1)) * S ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) hSsq
    have hl : S * D * (4 * K) = 4 * (D * K) * S := by ring
    have hr : 4 * Q = 4 * (K * (D + 1)) * S ^ 2 := by dsimp only [Q]; ring
    omega
  have hPartC : S * D * (4 * A + 12) ≤ 8 * P := by
    have h1 : D * (4 * A + 12) ≤ (D + 1) ^ 2 * (8 * (A + 2)) := Nat.mul_le_mul hDsq (by omega)
    have h2 : (D * (4 * A + 12)) * S ≤ ((D + 1) ^ 2 * (8 * (A + 2))) * S ^ 2 :=
      Nat.mul_le_mul h1 hSsq
    have hl : S * D * (4 * A + 12) = (D * (4 * A + 12)) * S := by ring
    have hr : 8 * P = ((D + 1) ^ 2 * (8 * (A + 2))) * S ^ 2 := by dsimp only [P]; ring
    omega
  have hExpand : S * D * (4 * ((D + 1) * (A + 1) * S + K) + 4 * A + 12) =
      S * D * (4 * ((D + 1) * (A + 1) * S)) + S * D * (4 * K) + S * D * (4 * A + 12) := by ring
  have hPartD : 2 * ((D + 1) * (A + 1) * S) ≤ 2 * P := by
    have h1 : (D + 1) * (A + 1) ≤ (D + 1) ^ 2 * (A + 2) := Nat.mul_le_mul hD1sq (by omega)
    have h2 : 2 * ((D + 1) * (A + 1)) * S ≤ 2 * ((D + 1) ^ 2 * (A + 2)) * S ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hSsq
    have hl : 2 * ((D + 1) * (A + 1) * S) = 2 * ((D + 1) * (A + 1)) * S := by ring
    have hr : 2 * P = 2 * ((D + 1) ^ 2 * (A + 2)) * S ^ 2 := by dsimp only [P]; ring
    omega
  have hPartE : 3 * (A + 2) * N ≤ 3 * P := by
    have h1 : (A + 2) * N ≤ (A + 2) * S ^ 2 := Nat.mul_le_mul_left _ (le_trans hN hSsq)
    have h2 : 3 * ((A + 2) * S ^ 2) ≤ 3 * ((D + 1) ^ 2 * ((A + 2) * S ^ 2)) :=
      Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ h1sq)
    have hl : 3 * (A + 2) * N = 3 * ((A + 2) * N) := by ring
    have hr : 3 * P = 3 * ((D + 1) ^ 2 * ((A + 2) * S ^ 2)) := by dsimp only [P]; ring
    omega
  have hSsq1 : 1 ≤ S ^ 2 := le_trans hSpos hSsq
  have hPartK : 5 * K ≤ 5 * Q := by
    have h1 : K ≤ K * (D + 1) := Nat.le_mul_of_pos_right K (by omega)
    have h2 : 5 * K ≤ 5 * (K * (D + 1)) * S ^ 2 :=
      le_trans (Nat.mul_le_mul_left 5 h1) (Nat.le_mul_of_pos_right _ (by omega))
    have hr : 5 * Q = 5 * (K * (D + 1)) * S ^ 2 := by dsimp only [Q]; ring
    omega
  have hPartA1 : A ≤ P := by
    have h1 : A ≤ A + 2 := by omega
    have h2 : A + 2 ≤ (D + 1) ^ 2 * (A + 2) := Nat.le_mul_of_pos_left _ h1sq
    exact le_trans (le_trans h1 h2) (Nat.le_mul_of_pos_right _ (by omega))
  have hPart10 : 10 ≤ 50 * S ^ 2 := by omega
  have h2M : 2 * (L0 + D * (A + 1) * (steps + 1)) ≤ 2 * ((D + 1) * (A + 1) * S) + 2 * K := by omega
  have hRHS : (20 * (D + 1) ^ 2 * (A + 2) + 10 * K * (D + 1) + 50) * S ^ 2 =
      20 * P + 10 * Q + 50 * S ^ 2 := by dsimp only [P, Q]; ring
  omega

private lemma tm_compiles_to_prog {R' : List Bool × List Bool → Bool}
    (T : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
      (bitEncode : Bool → List Bool) R') :
    ∃ (prog : List Bool) (C : ℕ),
      ∀ p : List Bool × List Bool,
        let N := (bitEncode p).length
        let B := C * (N + T.time.eval N + 1) ^ 2 + 1
        (∀ fuel ≥ B, evalProg prog fuel 0 (bitEncode p) [] = R' p) ∧
        (∀ fuel, R' p = false → evalProg prog fuel 0 (bitEncode p) [] = false) := by
  let M0 := compileTM T.toTM2ComputableAux
  have hcardPos : 0 < Fintype.card (SimQ T.tm) :=
    Fintype.card_pos_iff.mpr ⟨M0.start⟩
  let e0 : SimQ T.tm ≃ Fin (Fintype.card (SimQ T.tm)) := Fintype.equivFin (SimQ T.tm)
  let zeroFin : Fin (Fintype.card (SimQ T.tm)) := ⟨0, hcardPos⟩
  let e : SimQ T.tm ≃ Fin (Fintype.card (SimQ T.tm)) :=
    e0.trans (Equiv.swap (e0 M0.start) zeroFin)
  have heStart : e M0.start = zeroFin := by
    simp [e]
  let M := reindexS2M e M0
  let prog := encodeProg M
  set D := maxStmtOps T.tm
  set A := alphaBound T.tm
  set K := kCard T.tm
  set C := 20 * (D + 1) ^ 2 * (A + 2) + 10 * K * (D + 1) + 50
  refine ⟨prog, C, ?_⟩
  intro p N B
  have hout := T.outputsFun p
  have hstepsLe : hout.steps ≤ T.time.eval N := hout.steps_le_m
  have hvalInit : AllValid T.tm (initList T.tm ((bitEncode p).map T.inputAlphabet.invFun)).stk := by
    intro k x hx
    simp only [initList] at hx
    split_ifs at hx with hk
    · subst hk
      exact mem_stackAlpha_k0 T.tm x
    · simp at hx
  obtain ⟨tInit, htInit, hrInit⟩ := s2_init T.toTM2ComputableAux (bitEncode p)
  have hevalTm : (flip bind T.tm.step)^[hout.steps]
      (some ⟨some T.tm.main, T.tm.initialState, (initList T.tm ((bitEncode p).map T.inputAlphabet.invFun)).stk⟩) =
      some (haltList T.tm [T.outputAlphabet.invFun (R' p)]) :=
    hout.evals_in_steps
  obtain ⟨tSim, htSim, heSim⟩ :=
    s2_sim_iter T.toTM2ComputableAux (R' p) hout.steps T.tm.main T.tm.initialState
      (initList T.tm ((bitEncode p).map T.inputAlphabet.invFun)).stk hvalInit hevalTm
  have hev0 : s2Eval M0 (tInit + tSim) ⟨M0.start, bitEncode p, []⟩ = some (R' p) :=
    s2Eval_of_reaches M0 hrInit heSim
  have hev : s2Eval M (tInit + tSim) ⟨zeroFin, bitEncode p, []⟩ = some (R' p) := by
    rw [← heStart]
    simpa [M] using (s2Eval_reindex e M0 (tInit + tSim) M0.start (bitEncode p) []).trans hev0
  have hlenInit : (encStacks T.tm (initList T.tm ((bitEncode p).map T.inputAlphabet.invFun)).stk).length ≤
      (A + 1) * N + K := by
    rw [encStacks_initList]
    have h1 : (encOneStack T.tm T.tm.k₀ ((bitEncode p).map T.inputAlphabet.invFun)).length ≤
        (A + 1) * N + 1 := by
      have h0 := encOneStack_length_le T.tm T.tm.k₀ ((bitEncode p).map T.inputAlphabet.invFun)
      rw [List.length_map] at h0
      exact h0
    have hkl : (kEquiv T.tm T.tm.k₀).val < K := (kEquiv T.tm T.tm.k₀).isLt
    simp only [List.length_append, List.length_replicate]
    change (kEquiv T.tm T.tm.k₀).val + (encOneStack T.tm T.tm.k₀ ((bitEncode p).map T.inputAlphabet.invFun)).length +
      (K - 1 - (kEquiv T.tm T.tm.k₀).val) ≤ (A + 1) * N + K
    omega
  have hbound : tInit + tSim ≤ B :=
    sim_time_arith N (T.time.eval N) D A K
      (encStacks T.tm (initList T.tm ((bitEncode p).map T.inputAlphabet.invFun)).stk).length
      hout.steps tInit tSim hstepsLe hlenInit htInit htSim
  constructor
  · intro fuel hfuel
    have hr := evalProg_encodeProg M fuel zeroFin (bitEncode p) []
    simpa [prog, zeroFin] using hr.trans (runS2_of_s2Eval_le M hev (le_trans hbound hfuel))
  · intro fuel hfalse
    rw [hfalse] at hev
    have hr := evalProg_encodeProg M fuel zeroFin (bitEncode p) []
    simpa [prog, zeroFin] using hr.trans (runS2_false_of_s2Eval_false M hev fuel)

end CompileFinTM2

/- ## Part 4: Linear-Length Poly-Time Reduction and Final Assembly -/

private def fRed (prog : List Bool) (c' cPad : ℕ) (x : List Bool) : List Bool :=
  delimit prog ++ delimit x ++ delimit (List.replicate (c' * x.length + c') true) ++
    List.replicate (cPad * x.length + cPad) false

private lemma bitEncode_listBool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih =>
    rw [List.cons_append, bitEncode_listBool_cons, bitEncode_listBool_cons, ih]
    rfl

private lemma delimit_replicate_true_add (a b : ℕ) :
    delimit (List.replicate (a + b) true) =
      List.replicate (2 * a) true ++ delimit (List.replicate b true) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, List.replicate_succ, delimit, ih]
    have h2 : 2 * (a + 1) = 2 * a + 2 := by omega
    rw [h2, List.replicate_succ, List.replicate_succ]
    rfl

private def pushBits {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | a :: t, q => .push k (fun _ => a) (pushBits k t q)

private lemma stepAux_pushBits {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (q : TM2.Stmt Γ Λ σ) (v : σ) :
    ∀ (l : List (Γ k)) (S : ∀ k', List (Γ k')),
      TM2.stepAux (pushBits k l q) v S =
        TM2.stepAux q v (Function.update S k (l.reverse ++ S k))
  | [], S => by simp [pushBits]
  | a :: t, S => by
    simp only [pushBits, TM2.stepAux]
    rw [stepAux_pushBits k q v t (Function.update S k (a :: S k))]
    rw [Function.update_self, Function.update_idem]
    simp [List.reverse_cons, List.append_assoc]

private inductive RK
  | inp | out | xrev | cnt | cnt2
  deriving DecidableEq

private instance : Fintype RK :=
  ⟨{.inp, .out, .xrev, .cnt, .cnt2}, fun k => by cases k <;> simp⟩

private inductive RLab
  | readX | emitPad | emitM | emitX
  deriving DecidableEq

private instance : Fintype RLab :=
  ⟨{.readX, .emitPad, .emitM, .emitX}, fun l => by cases l <;> simp⟩

private structure RVar where
  flag : Bool
  b0 : Bool
  deriving DecidableEq

private def rVar0 : RVar := ⟨false, false⟩

private def rVarEquiv : RVar ≃ (Bool × Bool) where
  toFun v := (v.flag, v.b0)
  invFun p := ⟨p.1, p.2⟩
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

private instance : Fintype RVar := Fintype.ofEquiv _ rVarEquiv.symm

private def rProg (prog : List Bool) (c' cPad : ℕ) :
    RLab → TM2.Stmt (fun _ : RK => Bool) RLab RVar
  | .readX =>
    .pop .inp (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (.pop .inp (fun v ob => { v with b0 := ob.getD false })
          (.pop .inp (fun v _ => v)
            (.push .xrev (fun v => v.b0)
              (.push .cnt (fun _ => false) (.goto fun _ => .readX)))))
        (pushBits .out (bitEncode (List.replicate cPad false)).reverse
          (.goto fun _ => .emitPad)))
  | .emitPad =>
    .pop .cnt (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (.push .cnt2 (fun _ => false)
          (pushBits .out (bitEncode (List.replicate cPad false)).reverse
            (.goto fun _ => .emitPad)))
        (pushBits .out (bitEncode (delimit (List.replicate c' true))).reverse
          (.goto fun _ => .emitM)))
  | .emitM =>
    .pop .cnt2 (fun v ob => { v with flag := ob.isSome })
      (.branch (fun v => v.flag)
        (pushBits .out (bitEncode (List.replicate (2 * c') true)).reverse
          (.goto fun _ => .emitM))
        (pushBits .out (bitEncode ([false] : List Bool)).reverse
          (.goto fun _ => .emitX)))
  | .emitX =>
    .pop .xrev (fun v ob =>
        match ob with
        | none => { v with flag := false }
        | some b => { v with flag := true, b0 := b })
      (.branch (fun v => v.flag)
        (.push .out (fun _ => false)
          (.push .out (fun v => v.b0)
            (.push .out (fun _ => true)
              (.push .out (fun _ => false)
                (.push .out (fun _ => true)
                  (.push .out (fun _ => true) (.goto fun _ => .emitX)))))))
        (pushBits .out (bitEncode (delimit prog)).reverse
          (.load (fun _ => rVar0) .halt)))

private def redTM (prog : List Bool) (c' cPad : ℕ) : FinTM2 where
  K := RK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := RLab
  main := .readX
  σ := RVar
  initialState := rVar0
  m := rProg prog c' cPad

private abbrev RCfg := TM2.Cfg (fun _ : RK => Bool) RLab RVar

private def ReachesInR (prog : List Bool) (c' cPad : ℕ) (a b : RCfg) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step (rProg prog c' cPad)) a (some b) m)

private lemma reachesInR_step {prog : List Bool} {c' cPad : ℕ} {a b : RCfg}
    (h : TM2.step (rProg prog c' cPad) a = some b) :
    ReachesInR prog c' cPad a b 1 :=
  ⟨evalStep h⟩

private lemma reachesInR_weaken {prog : List Bool} {c' cPad : ℕ} {a b : RCfg} {m m' : ℕ}
    (h : ReachesInR prog c' cPad a b m) (hle : m ≤ m') :
    ReachesInR prog c' cPad a b m' :=
  let ⟨e⟩ := h; ⟨evalWeaken e hle⟩

private lemma reachesInR_trans {prog : List Bool} {c' cPad : ℕ} {a b c : RCfg} {m₁ m₂ : ℕ}
    (h₁ : ReachesInR prog c' cPad a b m₁) (h₂ : ReachesInR prog c' cPad b c m₂) :
    ReachesInR prog c' cPad a c (m₁ + m₂) :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨evalTrans e₁ e₂⟩

private def mkRStk (sInp sOut sXrev sCnt sCnt2 : List Bool) : RK → List Bool
  | .inp => sInp
  | .out => sOut
  | .xrev => sXrev
  | .cnt => sCnt
  | .cnt2 => sCnt2

private lemma mkRStk_inp (a b c d e : List Bool) : mkRStk a b c d e .inp = a := rfl
private lemma mkRStk_out (a b c d e : List Bool) : mkRStk a b c d e .out = b := rfl
private lemma mkRStk_xrev (a b c d e : List Bool) : mkRStk a b c d e .xrev = c := rfl
private lemma mkRStk_cnt (a b c d e : List Bool) : mkRStk a b c d e .cnt = d := rfl
private lemma mkRStk_cnt2 (a b c d e : List Bool) : mkRStk a b c d e .cnt2 = e := rfl

private lemma updR_inp (a a' b c d e : List Bool) :
    Function.update (mkRStk a b c d e) .inp a' = mkRStk a' b c d e := by
  funext k; cases k <;> rfl
private lemma updR_out (a b b' c d e : List Bool) :
    Function.update (mkRStk a b c d e) .out b' = mkRStk a b' c d e := by
  funext k; cases k <;> rfl
private lemma updR_xrev (a b c c' d e : List Bool) :
    Function.update (mkRStk a b c d e) .xrev c' = mkRStk a b c' d e := by
  funext k; cases k <;> rfl
private lemma updR_cnt (a b c d d' e : List Bool) :
    Function.update (mkRStk a b c d e) .cnt d' = mkRStk a b c d' e := by
  funext k; cases k <;> rfl
private lemma updR_cnt2 (a b c d e e' : List Bool) :
    Function.update (mkRStk a b c d e) .cnt2 e' = mkRStk a b c d e' := by
  funext k; cases k <;> rfl

private lemma eval_red_readX (prog : List Bool) (c' cPad : ℕ) :
    ∀ (x accX accC : List Bool) (v : RVar),
      ∃ v' : RVar,
        ReachesInR prog c' cPad
          ⟨some .readX, v, mkRStk (bitEncode x) [] accX accC []⟩
          ⟨some .emitPad, v',
            mkRStk [] (bitEncode (List.replicate cPad false))
              (x.reverse ++ accX) (List.replicate x.length false ++ accC) []⟩
          (x.length + 1)
  | [], accX, accC, v => by
    have hstep : TM2.step (rProg prog c' cPad)
        ⟨some .readX, v, mkRStk [] [] accX accC []⟩ =
        some ⟨some .emitPad, { v with flag := false },
          mkRStk [] (bitEncode (List.replicate cPad false)) accX accC []⟩ := by
      simp only [TM2.step, rProg, TM2.stepAux, mkRStk_inp, List.head?_nil, List.tail_nil,
        Option.isSome_none, updR_inp, cond_false, stepAux_pushBits, mkRStk_out,
        List.reverse_reverse, List.append_nil, updR_out]
    exact ⟨_, reachesInR_step hstep⟩
  | b :: t, accX, accC, v => by
    have hstep : TM2.step (rProg prog c' cPad)
        ⟨some .readX, v, mkRStk (bitEncode (b :: t)) [] accX accC []⟩ =
        some ⟨some .readX, { { v with flag := true } with b0 := b },
          mkRStk (bitEncode t) [] (b :: accX) (false :: accC) []⟩ := by
      rw [bitEncode_listBool_cons]
      simp only [TM2.step, rProg, TM2.stepAux, mkRStk_inp, mkRStk_xrev, mkRStk_cnt,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
        updR_inp, updR_xrev, updR_cnt, cond_true]
    obtain ⟨v', hrest⟩ := eval_red_readX prog c' cPad t (b :: accX) (false :: accC)
      { { v with flag := true } with b0 := b }
    have hrev : t.reverse ++ (b :: accX) = (b :: t).reverse ++ accX := by
      simp [List.reverse_cons, List.append_assoc]
    have hrep : List.replicate t.length false ++ (false :: accC) =
        List.replicate (b :: t).length false ++ accC := by
      rw [List.length_cons, ← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    rw [hrev, hrep] at hrest
    exact ⟨v', reachesInR_weaken (reachesInR_trans (reachesInR_step hstep) hrest) (by simp; omega)⟩

private lemma eval_red_emitPad (prog : List Bool) (c' cPad : ℕ) (sX : List Bool) :
    ∀ (sCnt sCnt2 sOut : List Bool) (v : RVar),
      ∃ v' : RVar,
        ReachesInR prog c' cPad
          ⟨some .emitPad, v, mkRStk [] sOut sX sCnt sCnt2⟩
          ⟨some .emitM, v',
            mkRStk []
              (bitEncode (delimit (List.replicate c' true)) ++
                bitEncode (List.replicate (cPad * sCnt.length) false) ++ sOut)
              sX [] (List.replicate sCnt.length false ++ sCnt2)⟩
          (sCnt.length + 1)
  | [], sCnt2, sOut, v => by
    have hstep : TM2.step (rProg prog c' cPad)
        ⟨some .emitPad, v, mkRStk [] sOut sX [] sCnt2⟩ =
        some ⟨some .emitM, { v with flag := false },
          mkRStk [] (bitEncode (delimit (List.replicate c' true)) ++ sOut) sX [] sCnt2⟩ := by
      simp only [TM2.step, rProg, TM2.stepAux, mkRStk_cnt, List.head?_nil, List.tail_nil,
        Option.isSome_none, updR_cnt, cond_false, stepAux_pushBits, mkRStk_out,
        List.reverse_reverse, updR_out]
    refine ⟨{ v with flag := false }, ?_⟩
    simpa [bitEncode_listBool_nil] using reachesInR_step hstep
  | b :: t, sCnt2, sOut, v => by
    have hstep : TM2.step (rProg prog c' cPad)
        ⟨some .emitPad, v, mkRStk [] sOut sX (b :: t) sCnt2⟩ =
        some ⟨some .emitPad, { v with flag := true },
          mkRStk [] (bitEncode (List.replicate cPad false) ++ sOut) sX t (false :: sCnt2)⟩ := by
      simp only [TM2.step, rProg, TM2.stepAux, mkRStk_cnt, mkRStk_cnt2, List.head?_cons,
        List.tail_cons, Option.isSome_some, updR_cnt, updR_cnt2, cond_true, stepAux_pushBits,
        mkRStk_out, List.reverse_reverse, updR_out]
    obtain ⟨v', hrest⟩ := eval_red_emitPad prog c' cPad sX t (false :: sCnt2)
      (bitEncode (List.replicate cPad false) ++ sOut) { v with flag := true }
    have hout :
        bitEncode (delimit (List.replicate c' true)) ++
          bitEncode (List.replicate (cPad * t.length) false) ++
          (bitEncode (List.replicate cPad false) ++ sOut) =
        bitEncode (delimit (List.replicate c' true)) ++
          bitEncode (List.replicate (cPad * (t.length + 1)) false) ++ sOut := by
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← bitEncode_listBool_append, ← List.replicate_add]
      have hmul : cPad * t.length + cPad = cPad * (t.length + 1) := by ring
      rw [hmul]
    have hrep : List.replicate t.length false ++ (false :: sCnt2) =
        List.replicate (t.length + 1) false ++ sCnt2 := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    rw [hout, hrep] at hrest
    exact ⟨v', reachesInR_weaken (reachesInR_trans (reachesInR_step hstep) hrest) (by simp; omega)⟩

private lemma eval_red_emitM (prog : List Bool) (c' cPad : ℕ) (sX : List Bool) :
    ∀ (sCnt2 sOut : List Bool) (v : RVar),
      ∃ v' : RVar,
        ReachesInR prog c' cPad
          ⟨some .emitM, v, mkRStk [] sOut sX [] sCnt2⟩
          ⟨some .emitX, v',
            mkRStk []
              (bitEncode ([false] : List Bool) ++
                bitEncode (List.replicate (2 * (c' * sCnt2.length)) true) ++ sOut)
              sX [] []⟩
          (sCnt2.length + 1)
  | [], sOut, v => by
    have hstep : TM2.step (rProg prog c' cPad)
        ⟨some .emitM, v, mkRStk [] sOut sX [] []⟩ =
        some ⟨some .emitX, { v with flag := false },
          mkRStk [] (bitEncode ([false] : List Bool) ++ sOut) sX [] []⟩ := by
      simp only [TM2.step, rProg, TM2.stepAux, mkRStk_cnt2, List.head?_nil, List.tail_nil,
        Option.isSome_none, updR_cnt2, cond_false, stepAux_pushBits, mkRStk_out,
        List.reverse_reverse, updR_out]
    refine ⟨{ v with flag := false }, ?_⟩
    simpa [bitEncode_listBool_nil] using reachesInR_step hstep
  | b :: t, sOut, v => by
    have hstep : TM2.step (rProg prog c' cPad)
        ⟨some .emitM, v, mkRStk [] sOut sX [] (b :: t)⟩ =
        some ⟨some .emitM, { v with flag := true },
          mkRStk [] (bitEncode (List.replicate (2 * c') true) ++ sOut) sX [] t⟩ := by
      simp only [TM2.step, rProg, TM2.stepAux, mkRStk_cnt2, List.head?_cons, List.tail_cons,
        Option.isSome_some, updR_cnt2, cond_true, stepAux_pushBits, mkRStk_out,
        List.reverse_reverse, updR_out]
    obtain ⟨v', hrest⟩ := eval_red_emitM prog c' cPad sX t
      (bitEncode (List.replicate (2 * c') true) ++ sOut) { v with flag := true }
    have hout :
        bitEncode ([false] : List Bool) ++
          bitEncode (List.replicate (2 * (c' * t.length)) true) ++
          (bitEncode (List.replicate (2 * c') true) ++ sOut) =
        bitEncode ([false] : List Bool) ++
          bitEncode (List.replicate (2 * (c' * (t.length + 1))) true) ++ sOut := by
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← bitEncode_listBool_append, ← List.replicate_add]
      have hmul : 2 * (c' * t.length) + 2 * c' = 2 * (c' * (t.length + 1)) := by ring
      rw [hmul]
    rw [hout] at hrest
    exact ⟨v', reachesInR_weaken (reachesInR_trans (reachesInR_step hstep) hrest) (by simp; omega)⟩

private lemma eval_red_emitX (prog : List Bool) (c' cPad : ℕ) :
    ∀ (sXrev sOut : List Bool) (v : RVar),
      ReachesInR prog c' cPad
        ⟨some .emitX, v, mkRStk [] sOut sXrev [] []⟩
        ⟨none, rVar0, mkRStk []
          (bitEncode (delimit prog) ++
            bitEncode (sXrev.reverse.flatMap (fun b => [true, b])) ++ sOut) [] [] []⟩
        (sXrev.length + 1)
  | [], sOut, v => by
    have hstep : TM2.step (rProg prog c' cPad)
        ⟨some .emitX, v, mkRStk [] sOut [] [] []⟩ =
        some ⟨none, rVar0, mkRStk [] (bitEncode (delimit prog) ++ sOut) [] [] []⟩ := by
      simp only [TM2.step, rProg, TM2.stepAux, mkRStk_xrev, List.head?_nil, List.tail_nil,
        updR_xrev, cond_false, stepAux_pushBits, mkRStk_out, List.reverse_reverse, updR_out]
    simpa [bitEncode_listBool_nil] using reachesInR_step hstep
  | b :: t, sOut, v => by
    have hstep : TM2.step (rProg prog c' cPad)
        ⟨some .emitX, v, mkRStk [] sOut (b :: t) [] []⟩ =
        some ⟨some .emitX, { v with flag := true, b0 := b },
          mkRStk [] (bitEncode ([true, b] : List Bool) ++ sOut) t [] []⟩ := by
      simp only [TM2.step, rProg, TM2.stepAux, mkRStk_xrev, mkRStk_out, List.head?_cons,
        List.tail_cons, updR_xrev, updR_out, cond_true]
      rfl
    have hrest := eval_red_emitX prog c' cPad t (bitEncode ([true, b] : List Bool) ++ sOut)
      { v with flag := true, b0 := b }
    have hout :
        bitEncode (delimit prog) ++
          bitEncode (t.reverse.flatMap (fun c => [true, c])) ++
          (bitEncode ([true, b] : List Bool) ++ sOut) =
        bitEncode (delimit prog) ++
          bitEncode ((b :: t).reverse.flatMap (fun c => [true, c])) ++ sOut := by
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← bitEncode_listBool_append, List.reverse_cons, List.flatMap_append]
      rfl
    rw [hout] at hrest
    exact reachesInR_weaken (reachesInR_trans (reachesInR_step hstep) hrest) (by simp; omega)

private noncomputable def redPoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 10

private lemma isPolyTime_fRed (prog : List Bool) (c' cPad : ℕ) :
    IsPolyTime (fRed prog c' cPad) := by
  refine ⟨⟨⟨redTM prog c' cPad, Equiv.refl Bool, Equiv.refl Bool⟩, redPoly, ?_⟩⟩
  intro x
  have hinit : (initList (redTM prog c' cPad) (bitEncode x) : RCfg) =
      ⟨some .readX, rVar0, mkRStk (bitEncode x) [] [] [] []⟩ := by
    dsimp only [initList, redTM]
    congr 1
    funext k; cases k <;> rfl
  have hhalt : ∀ out : List Bool, (haltList (redTM prog c' cPad) out : RCfg) =
      ⟨none, rVar0, mkRStk [] out [] [] []⟩ := by
    intro out
    dsimp only [haltList, redTM]
    congr 1
    funext k; cases k <;> rfl
  have hFin : ReachesInR prog c' cPad
      (initList (redTM prog c' cPad) (bitEncode x))
      (haltList (redTM prog c' cPad) (bitEncode (fRed prog c' cPad x)))
      (redPoly.eval (bitEncode x).length) := by
    obtain ⟨v1, h1⟩ := eval_red_readX prog c' cPad x [] [] rVar0
    simp only [List.append_nil] at h1
    obtain ⟨v2, h2⟩ := eval_red_emitPad prog c' cPad x.reverse
      (List.replicate x.length false) [] (bitEncode (List.replicate cPad false)) v1
    simp only [List.length_replicate, List.append_nil] at h2
    obtain ⟨v3, h3⟩ := eval_red_emitM prog c' cPad x.reverse
      (List.replicate x.length false)
      (bitEncode (delimit (List.replicate c' true)) ++
        bitEncode (List.replicate (cPad * x.length) false) ++
        bitEncode (List.replicate cPad false)) v2
    simp only [List.length_replicate] at h3
    have h4 := eval_red_emitX prog c' cPad x.reverse
      (bitEncode ([false] : List Bool) ++
        bitEncode (List.replicate (2 * (c' * x.length)) true) ++
        (bitEncode (delimit (List.replicate c' true)) ++
          bitEncode (List.replicate (cPad * x.length) false) ++
          bitEncode (List.replicate cPad false))) v3
    simp only [List.reverse_reverse, List.length_reverse] at h4
    have houtEq :
        bitEncode (delimit prog) ++
          bitEncode (x.flatMap (fun b => [true, b])) ++
          (bitEncode ([false] : List Bool) ++
            bitEncode (List.replicate (2 * (c' * x.length)) true) ++
            (bitEncode (delimit (List.replicate c' true)) ++
              bitEncode (List.replicate (cPad * x.length) false) ++
              bitEncode (List.replicate cPad false))) =
        bitEncode (fRed prog c' cPad x) := by
      unfold fRed
      have hdelX : x.flatMap (fun b => [true, b]) ++ [false] = delimit x := by
        simpa [delimit] using (delimit_append_eq x []).symm
      have hdelM : List.replicate (2 * (c' * x.length)) true ++ delimit (List.replicate c' true) =
          delimit (List.replicate (c' * x.length + c') true) :=
        (delimit_replicate_true_add (c' * x.length) c').symm
      have hpad : List.replicate (cPad * x.length) false ++ List.replicate cPad false =
          List.replicate (cPad * x.length + cPad) false :=
        (List.replicate_add (cPad * x.length) cPad false).symm
      simp only [bitEncode_listBool_append, List.append_assoc]
      rw [← hdelX, ← hdelM, ← hpad]
      simp only [bitEncode_listBool_append, List.append_assoc]
    rw [houtEq] at h4
    have hAll := reachesInR_trans (reachesInR_trans (reachesInR_trans h1 h2) h3) h4
    have hpoly : (x.length + 1) + (x.length + 1) + (x.length + 1) + (x.length + 1) ≤
        redPoly.eval (bitEncode x).length := by
      simp only [redPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, bitEncode_listBool_length]
      omega
    have hW := reachesInR_weaken hAll hpoly
    rw [hinit, hhalt]
    exact hW
  have hmap1 : initList (redTM prog c' cPad) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      initList (redTM prog c' cPad) (bitEncode x) :=
    congrArg (initList (redTM prog c' cPad)) (List.map_id (bitEncode x))
  have hmap2 : haltList (redTM prog c' cPad) (List.map (Equiv.refl Bool).invFun (bitEncode (fRed prog c' cPad x))) =
      haltList (redTM prog c' cPad) (bitEncode (fRed prog c' cPad x)) :=
    congrArg (haltList (redTM prog c' cPad)) (List.map_id (bitEncode (fRed prog c' cPad x)))
  unfold TM2OutputsInTime
  dsimp only [BitstringEncoding.toEncoding]
  change EvalsToInTime (redTM prog c' cPad).step
    (initList (redTM prog c' cPad) (List.map (Equiv.refl Bool).invFun (bitEncode x)))
    (some (haltList (redTM prog c' cPad) (List.map (Equiv.refl Bool).invFun (bitEncode (fRed prog c' cPad x)))))
    (redPoly.eval (bitEncode x).length)
  rw [hmap1, hmap2]
  exact Classical.choice hFin

/- ### Exponential witness-length bound -/

private lemma poly_eval_le_const_pow (q : Polynomial ℕ) :
    ∃ K : ℕ, ∀ N : ℕ, q.eval N ≤ K * (N + 1) ^ q.natDegree := by
  refine ⟨(Finset.range (q.natDegree + 1)).sum (fun i => q.coeff i), fun N => ?_⟩
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self q.natDegree)]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  apply Nat.mul_le_mul_left
  calc
    N ^ i ≤ (N + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ N) i
    _ ≤ (N + 1) ^ q.natDegree := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)

private lemma witness_bound_exists (q : Polynomial ℕ) (c' C : ℕ) :
    ∃ cPad : ℕ, ∀ (n wLen : ℕ), wLen ≤ 2 ^ (c' * n + c') →
      let N := 6 * n + 1 + 3 * wLen
      let B := C * (N + q.eval N + 1) ^ 2 + 1
      2 * wLen + 1 + B ≤ 2 ^ (cPad * n + cPad) := by
  obtain ⟨K, hK⟩ := poly_eval_le_const_pow q
  set d := q.natDegree
  set e1 := c' + 1
  set f1 := c' + 4
  set e2 := (d + 1) * e1
  set f2 := (d + 1) * f1 + K + 2
  set cPad := 2 * e2 + c' + 2
  set fPad := 2 * f2 + C + c' + 10
  refine ⟨max cPad fPad, fun n wLen hw => ?_⟩
  intro N B
  have hn2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hN1 : N + 1 ≤ 2 ^ (e1 * n + f1) := by
    have h6 : 6 * n ≤ 6 * 2 ^ n := Nat.mul_le_mul_left 6 hn2
    have hpow1 : 2 ^ n ≤ 2 ^ (e1 * n + c') :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [e1]; nlinarith)
    have hpow2 : 2 ^ (c' * n + c') ≤ 2 ^ (e1 * n + c') :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [e1]; nlinarith)
    have h16 : 16 * 2 ^ (e1 * n + c') = 2 ^ (e1 * n + f1) := by
      rw [show e1 * n + f1 = (e1 * n + c') + 4 by dsimp only [f1]; omega, Nat.pow_add]
      ring
    have hpos : 1 ≤ 2 ^ (e1 * n + c') := Nat.one_le_pow _ _ (by omega)
    dsimp only [N]
    omega
  have hqBound : N + q.eval N + 1 ≤ 2 ^ (e2 * n + f2) := by
    have hqN := hK N
    have hK2 : K + 1 ≤ 2 ^ (K + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have hpowd1 : (N + 1) ^ (d + 1) ≤ (2 ^ (e1 * n + f1)) ^ (d + 1) :=
      Nat.pow_le_pow_left hN1 (d + 1)
    have hNpow : N + 1 ≤ (N + 1) ^ (d + 1) := by
      calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ (N + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hqpow : (N + 1) ^ d ≤ (N + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsum : N + q.eval N + 1 ≤ (K + 1) * (N + 1) ^ (d + 1) := by
      have hq1 : q.eval N ≤ K * (N + 1) ^ (d + 1) := le_trans hqN (Nat.mul_le_mul_left K hqpow)
      have hsum1 : (K + 1) * (N + 1) ^ (d + 1) = K * (N + 1) ^ (d + 1) + (N + 1) ^ (d + 1) := by ring
      omega
    calc N + q.eval N + 1
        ≤ (K + 1) * (N + 1) ^ (d + 1) := hsum
      _ ≤ 2 ^ (K + 1) * (2 ^ (e1 * n + f1)) ^ (d + 1) := Nat.mul_le_mul hK2 hpowd1
      _ = 2 ^ (K + 1 + (e1 * n + f1) * (d + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (e2 * n + f2) := by
        apply Nat.pow_le_pow_right (by omega)
        dsimp only [e2, f2]
        have : (e1 * n + f1) * (d + 1) = (d + 1) * e1 * n + (d + 1) * f1 := by ring
        omega
  have hB : B ≤ 2 ^ (2 * e2 * n + (2 * f2 + C + 2)) := by
    have hC2 : C + 1 ≤ 2 ^ (C + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have hsq : (N + q.eval N + 1) ^ 2 ≤ (2 ^ (e2 * n + f2)) ^ 2 := Nat.pow_le_pow_left hqBound 2
    have hB1 : B ≤ (C + 1) * (N + q.eval N + 1) ^ 2 := by
      dsimp only [B]
      have hpos : 1 ≤ (N + q.eval N + 1) ^ 2 := by nlinarith
      nlinarith
    calc B ≤ (C + 1) * (N + q.eval N + 1) ^ 2 := hB1
      _ ≤ 2 ^ (C + 1) * (2 ^ (e2 * n + f2)) ^ 2 := Nat.mul_le_mul hC2 hsq
      _ = 2 ^ (C + 1 + (e2 * n + f2) * 2) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (2 * e2 * n + (2 * f2 + C + 2)) := by
        apply Nat.pow_le_pow_right (by omega)
        have : (e2 * n + f2) * 2 = 2 * e2 * n + 2 * f2 := by ring
        omega
  have hWpart : 2 * wLen + 1 ≤ 2 ^ (c' * n + (c' + 2)) := by
    have h4 : 4 * 2 ^ (c' * n + c') = 2 ^ (c' * n + (c' + 2)) := by
      rw [show c' * n + (c' + 2) = (c' * n + c') + 2 by omega, Nat.pow_add]
      ring
    have hpos : 1 ≤ 2 ^ (c' * n + c') := Nat.one_le_pow _ _ (by omega)
    omega
  set M := max cPad fPad
  have hMc : cPad ≤ M := le_max_left _ _
  have hMf : fPad ≤ M := le_max_right _ _
  have hExp1 : c' * n + (c' + 2) ≤ M * n + M - 1 := by
    have hmn1 : c' * n ≤ cPad * n := Nat.mul_le_mul_right n (by dsimp only [cPad]; omega)
    have hmn2 : cPad * n ≤ M * n := Nat.mul_le_mul_right n hMc
    have hc : c' + 2 + 1 ≤ fPad := by dsimp only [fPad]; omega
    omega
  have hExp2 : 2 * e2 * n + (2 * f2 + C + 2) ≤ M * n + M - 1 := by
    have hmn1 : 2 * e2 * n ≤ cPad * n := Nat.mul_le_mul_right n (by dsimp only [cPad]; omega)
    have hmn2 : cPad * n ≤ M * n := Nat.mul_le_mul_right n hMc
    have hc : 2 * f2 + C + 2 + 1 ≤ fPad := by dsimp only [fPad]; omega
    omega
  have hMpos : 1 ≤ M * n + M := by
    have : 1 ≤ fPad := by dsimp only [fPad]; omega
    omega
  have hhalf : 2 * 2 ^ (M * n + M - 1) = 2 ^ (M * n + M) := by
    have hsub : M * n + M - 1 + 1 = M * n + M := by omega
    conv_rhs => rw [← hsub, pow_succ, mul_comm]
  have hle1 : 2 * wLen + 1 ≤ 2 ^ (M * n + M - 1) :=
    le_trans hWpart (Nat.pow_le_pow_right (by omega) hExp1)
  have hle2 : B ≤ 2 ^ (M * n + M - 1) :=
    le_trans hB (Nat.pow_le_pow_right (by omega) hExp2)
  omega

/- ### Final Theorem: Linear-Length NE-Completeness -/

private lemma h1_proof : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1_H1_R1.H1 := by
  classical
  let A : DecisionProblem := fun y =>
    decide (∃ W : List Bool, W.length ≤ 2 ^ (1 * y.length + 1) ∧ R_univ (y, W) = true)
  refine ⟨A, 1, R_univ, isPolyTime_R_univ, ?_, ?_⟩
  · intro y
    simp only [A, decide_eq_true_eq]
  · rintro M ⟨c', R', ⟨T⟩, hM⟩
    obtain ⟨prog, C, hprog⟩ := tm_compiles_to_prog T
    obtain ⟨cPad, hcPad⟩ := witness_bound_exists T.time c' C
    let f : List Bool → List Bool := fRed prog c' cPad
    let a : ℕ := 2 * prog.length + 3 + 2 * c' + cPad + 2
    refine ⟨a, f, isPolyTime_fRed prog c' cPad, ?_, ?_⟩
    · intro x
      dsimp only [f, fRed, a]
      simp only [List.length_append, length_delimit, List.length_replicate]
      have hmul : (2 + 2 * c' + cPad) * x.length ≤
          (2 * prog.length + 3 + 2 * c' + cPad + 2) * x.length :=
        Nat.mul_le_mul_right x.length (by omega)
      have hexp : (2 + 2 * c' + cPad) * x.length =
          2 * x.length + 2 * (c' * x.length) + cPad * x.length := by ring
      omega
    · intro x
      apply Bool.eq_iff_iff.mpr
      rw [hM x]
      simp only [A, decide_eq_true_eq]
      have hparseY : ∀ (W : List Bool),
          R_univ (f x, W) =
            match undelimit W with
            | none => false
            | some (w, fuel) =>
              if w.length ≤ 2 ^ (c' * x.length + c') then
                evalProg prog fuel.length 0 (bitEncode (x, w)) []
              else false := by
        intro W
        unfold R_univ
        dsimp only [f, fRed]
        simp only [List.append_assoc, undelimit_delimit, List.length_replicate]
      constructor
      · rintro ⟨w, hwLen, hwTrue⟩
        set N := (bitEncode (x, w)).length
        set B := C * (N + T.time.eval N + 1) ^ 2 + 1
        let W : List Bool := delimit w ++ List.replicate B true
        refine ⟨W, ?_, ?_⟩
        · have hWlen : W.length = 2 * w.length + 1 + B := by
            simp [W, List.length_append, length_delimit, List.length_replicate]
          have hN : N = 6 * x.length + 1 + 3 * w.length := bitEncode_prod_length x w
          have hbd := hcPad x.length w.length hwLen
          dsimp only at hbd
          rw [← hN] at hbd
          have hflen : cPad * x.length + cPad ≤ 1 * (f x).length + 1 := by
            dsimp only [f, fRed]
            simp only [List.length_append, length_delimit, List.length_replicate]
            omega
          rw [hWlen]
          exact le_trans hbd (Nat.pow_le_pow_right (by omega) hflen)
        · rw [hparseY W]
          simp only [W, undelimit_delimit, if_pos hwLen, List.length_replicate]
          have hsim := (hprog (x, w)).1 B le_rfl
          rw [hwTrue] at hsim
          exact hsim
      · rintro ⟨W, _, hRW⟩
        rw [hparseY W] at hRW
        cases huW : undelimit W with
        | none =>
          rw [huW] at hRW
          cases hRW
        | some pW =>
          rcases pW with ⟨w, fuel⟩
          rw [huW] at hRW
          dsimp only at hRW
          by_cases hwLen : w.length ≤ 2 ^ (c' * x.length + c')
          · rw [if_pos hwLen] at hRW
            refine ⟨w, hwLen, ?_⟩
            cases hR' : R' (x, w) with
            | true => rfl
            | false =>
              have hfalse := (hprog (x, w)).2 fuel.length hR'
              rw [hfalse] at hRW
              cases hRW
          · rw [if_neg hwLen] at hRW
            cases hRW

end OMA.NPneCoNPR2H2R1H1R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R1_H1_R1.H1 :=
  OMA.NPneCoNPR2H2R1H1R1H1.h1_proof
