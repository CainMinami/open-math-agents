import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1

-- Step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1
-- Credit: @fullstackzach

namespace OMA.PneNPR1H2R2H2R3H2R1H2R1H2R1H3

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

/- ## Basic EvalsToInTime and Polynomial helpers -/

private def evalStep {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def evalWeaken {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hle : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evalTrans {σ : Type*} {f : σ → Option σ} {m₁ m₂ : ℕ} {a b : σ} {c : Option σ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalWeaken (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/- ## Output length bound for any FinTM2 -/

private def stmtPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushBound q + 1
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushBound q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simpa [TM2.stepAux, stmtPushBound] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | load f q ih =>
    simpa [TM2.stepAux, stmtPushBound] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushBound]
    cases f v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto f =>
    simp [TM2.stepAux, stmtPushBound]
  | halt =>
    simp [TM2.stepAux, stmtPushBound]

private def tmPushBound (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l => stmtPushBound (tm.m l))

private lemma tm_step_stk_length_le (tm : FinTM2) {c c' : tm.Cfg}
    (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmPushBound tm := by
  let _ : Fintype tm.Λ := tm.ΛFin
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    cases h
    have hb : stmtPushBound (tm.m l) ≤ tmPushBound tm :=
      Finset.le_sup (f := fun l => stmtPushBound (tm.m l)) (Finset.mem_univ l)
    have h1 := stepAux_stk_length_le (tm.m l) v S k
    dsimp only
    omega

private lemma iter_step_none {σ : Type*} (f : σ → Option σ) :
    ∀ m : ℕ, (flip bind f)^[m] none = none
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply]
    exact iter_step_none f m

private lemma tm_iter_stk_length_le (tm : FinTM2) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + tmPushBound tm * n
  | 0, c, c', h, k => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | n + 1, c, c', h, k => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some c' at h
    cases hs : tm.step c with
    | none =>
      rw [hs, iter_step_none] at h
      cases h
    | some c₁ =>
      rw [hs] at h
      have h1 := tm_step_stk_length_le tm hs k
      have h2 := tm_iter_stk_length_le tm n c₁ c' h k
      have hmul : tmPushBound tm * (n + 1) = tmPushBound tm * n + tmPushBound tm := by ring
      omega

private lemma initList_stk_length_le (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split_ifs with hk
  · subst hk; rfl
  · simp

private lemma tm_outputs_length_le {tm : FinTM2} {s : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm s (some out) m) :
    out.length ≤ s.length + tmPushBound tm * m := by
  have h1 := tm_iter_stk_length_le tm h.steps (initList tm s) (haltList tm out) h.evals_in_steps tm.k₁
  have hhalt : (haltList tm out).stk tm.k₁ = out := by
    simp [haltList]
  have hinit : ((initList tm s).stk tm.k₁).length ≤ s.length :=
    initList_stk_length_le tm s tm.k₁
  rw [hhalt] at h1
  have hmul : tmPushBound tm * h.steps ≤ tmPushBound tm * m := Nat.mul_le_mul_left _ h.steps_le_m
  omega

/- ## BitstringEncoding length helpers -/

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

private lemma bitEncode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma bitEncode_bool_eq (b : Bool) : bitEncode b = [b] := rfl

/- ## Horner polynomial evaluation -/

private def hornerEval (q : Polynomial ℕ) (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => q.coeff d
  | k + 1, m => hornerEval q d k m * m + q.coeff (d - 1 - k)

private lemma hornerEval_eq_sum (q : Polynomial ℕ) (d : ℕ) :
    ∀ k ≤ d, ∀ m, hornerEval q d k m = ∑ j ∈ Finset.range (k + 1), q.coeff (d - k + j) * m ^ j
  | 0, _, m => by simp [hornerEval]
  | k + 1, hk, m => by
    rw [hornerEval, hornerEval_eq_sum q d k (by omega) m]
    rw [Finset.sum_mul]
    rw [Finset.sum_range_succ' (fun j => q.coeff (d - (k + 1) + j) * m ^ j) (k + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : d - k + j = d - (k + 1) + (j + 1) := by omega
      rw [hidx, pow_succ, mul_assoc]
    · have hidx : d - 1 - k = d - (k + 1) + 0 := by omega
      rw [hidx, pow_zero, mul_one]

private lemma hornerEval_full (q : Polynomial ℕ) (m : ℕ) :
    hornerEval q q.natDegree q.natDegree m = q.eval m := by
  rw [hornerEval_eq_sum q q.natDegree q.natDegree le_rfl m]
  simp only [Nat.sub_self, zero_add]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_self q.natDegree) m).symm

private lemma hornerEval_le_eval_succ (q : Polynomial ℕ) (d k m : ℕ)
    (hd : q.natDegree ≤ d) (hk : k ≤ d) :
    hornerEval q d k m ≤ q.eval (m + 1) := by
  rw [hornerEval_eq_sum q d k hk m]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  calc
    ∑ j ∈ Finset.range (k + 1), q.coeff (d - k + j) * m ^ j
        ≤ ∑ j ∈ Finset.range (k + 1), q.coeff (d - k + j) * (m + 1) ^ (d - k + j) := by
          refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
          calc
            m ^ j ≤ (m + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ m) j
            _ ≤ (m + 1) ^ (d - k + j) := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_add_left j (d - k))
    _ = ∑ i ∈ (Finset.range (k + 1)).image (fun j => d - k + j), q.coeff i * (m + 1) ^ i := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          dsimp only at hab
          omega
    _ ≤ ∑ i ∈ Finset.range (d + 1), q.coeff i * (m + 1) ^ i := by
          refine Finset.sum_le_sum_of_subset ?_
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj ⊢
          omega

/- ## Push-n-units Stmt helper -/

private def pushUnits {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (u : Γ k) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | n + 1, q => .push k (fun _ => u) (pushUnits k u n q)

private lemma stepAux_pushUnits {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (u : Γ k) (q : TM2.Stmt Γ Λ σ) (v : σ) :
    ∀ (n : ℕ) (S : ∀ k', List (Γ k')),
      TM2.stepAux (pushUnits k u n q) v S =
        TM2.stepAux q v (Function.update S k (List.replicate n u ++ S k))
  | 0, S => by simp [pushUnits]
  | n + 1, S => by
    simp only [pushUnits, TM2.stepAux]
    rw [stepAux_pushUnits k u q v n (Function.update S k (u :: S k))]
    rw [Function.update_self, Function.update_idem]
    have hrep : List.replicate n u ++ (u :: S k) = List.replicate (n + 1) u ++ S k := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]

/- ## Combined Turing Machine -/

private inductive AuxK
  | inp | out | revH | revEnc | revW | lenEnc | tmpEnc | lenW | acc | acc2
  deriving DecidableEq

private instance : Fintype AuxK :=
  ⟨{.inp, .out, .revH, .revEnc, .revW, .lenEnc, .tmpEnc, .lenW, .acc, .acc2},
    fun x => by cases x <;> simp⟩

private abbrev AuxΓ : AuxK → Type
  | .inp | .out | .revH | .revEnc | .revW => Bool
  | .lenEnc | .tmpEnc | .lenW | .acc | .acc2 => Unit

private inductive AuxLab (d : ℕ)
  | undelH
  | revHToEnc
  | copyEnc
  | copyW
  | revWToR
  | revEncDelToR
  | mulOuter (i : Fin d)
  | mulInner (i : Fin d)
  | mulRestore (i : Fin d)
  | mulFinish (i : Fin d)
  | clearLenEnc
  | cmpLen
  | drainAcc
  | drainLenW
  | drainRK0
  | finishR
  deriving DecidableEq

private def auxLabEquiv (d : ℕ) : AuxLab d ≃ (Fin 12 ⊕ (Fin 4 × Fin d)) where
  toFun
    | .undelH => .inl 0
    | .revHToEnc => .inl 1
    | .copyEnc => .inl 2
    | .copyW => .inl 3
    | .revWToR => .inl 4
    | .revEncDelToR => .inl 5
    | .clearLenEnc => .inl 6
    | .cmpLen => .inl 7
    | .drainAcc => .inl 8
    | .drainLenW => .inl 9
    | .drainRK0 => .inl 10
    | .finishR => .inl 11
    | .mulOuter i => .inr (0, i)
    | .mulInner i => .inr (1, i)
    | .mulRestore i => .inr (2, i)
    | .mulFinish i => .inr (3, i)
  invFun
    | .inl ⟨0, _⟩ => .undelH
    | .inl ⟨1, _⟩ => .revHToEnc
    | .inl ⟨2, _⟩ => .copyEnc
    | .inl ⟨3, _⟩ => .copyW
    | .inl ⟨4, _⟩ => .revWToR
    | .inl ⟨5, _⟩ => .revEncDelToR
    | .inl ⟨6, _⟩ => .clearLenEnc
    | .inl ⟨7, _⟩ => .cmpLen
    | .inl ⟨8, _⟩ => .drainAcc
    | .inl ⟨9, _⟩ => .drainLenW
    | .inl ⟨10, _⟩ => .drainRK0
    | .inl ⟨11, _⟩ => .finishR
    | .inr (⟨0, _⟩, i) => .mulOuter i
    | .inr (⟨1, _⟩, i) => .mulInner i
    | .inr (⟨2, _⟩, i) => .mulRestore i
    | .inr (⟨3, _⟩, i) => .mulFinish i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with x | ⟨x, i⟩
    · fin_cases x <;> rfl
    · fin_cases x <;> rfl

private instance (d : ℕ) : Fintype (AuxLab d) :=
  Fintype.ofEquiv _ (auxLabEquiv d).symm

section Machine

variable (p : Polynomial ℕ)
variable {R : (List Bool × List Bool) → Bool}
variable {enc : List (List Bool) → List Bool}
variable (M_R : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
  (BitstringEncoding.toEncoding (α := Bool)).encode R)
variable (M_enc : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := List (List Bool))).encode
  (BitstringEncoding.toEncoding (α := List Bool)).encode enc)

local instance : DecidableEq M_enc.tm.K := M_enc.tm.kDecidableEq
local instance : Fintype M_enc.tm.K := M_enc.tm.kFin
local instance : Fintype M_enc.tm.Λ := M_enc.tm.ΛFin
local instance : Fintype M_enc.tm.σ := M_enc.tm.σFin
local instance : DecidableEq M_R.tm.K := M_R.tm.kDecidableEq
local instance : Fintype M_R.tm.K := M_R.tm.kFin
local instance : Fintype M_R.tm.Λ := M_R.tm.ΛFin
local instance : Fintype M_R.tm.σ := M_R.tm.σFin

private abbrev CK := AuxK ⊕ (M_enc.tm.K ⊕ M_R.tm.K)

private abbrev CΓ : CK M_R M_enc → Type
  | .inl k => AuxΓ k
  | .inr (.inl k) => M_enc.tm.Γ k
  | .inr (.inr k) => M_R.tm.Γ k

private abbrev CΛ := AuxLab (p + 1).natDegree ⊕ (M_enc.tm.Λ ⊕ M_R.tm.Λ)

private abbrev Cσ := Option Bool ⊕ (M_enc.tm.σ ⊕ M_R.tm.σ)

private def getOpt : Cσ M_R M_enc → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftEncStmt :
    TM2.Stmt M_enc.tm.Γ M_enc.tm.Λ M_enc.tm.σ →
      TM2.Stmt (CΓ M_R M_enc) (CΛ p M_R M_enc) (Cσ M_R M_enc)
  | .push k f q =>
    .push (.inr (.inl k))
      (fun | .inr (.inl s) => f s | _ => f M_enc.tm.initialState)
      (liftEncStmt q)
  | .peek k f q =>
    .peek (.inr (.inl k))
      (fun | .inr (.inl s), o => .inr (.inl (f s o)) | _, o => .inr (.inl (f M_enc.tm.initialState o)))
      (liftEncStmt q)
  | .pop k f q =>
    .pop (.inr (.inl k))
      (fun | .inr (.inl s), o => .inr (.inl (f s o)) | _, o => .inr (.inl (f M_enc.tm.initialState o)))
      (liftEncStmt q)
  | .load f q =>
    .load
      (fun | .inr (.inl s) => .inr (.inl (f s)) | _ => .inr (.inl (f M_enc.tm.initialState)))
      (liftEncStmt q)
  | .branch f q₁ q₂ =>
    .branch (fun | .inr (.inl s) => f s | _ => false) (liftEncStmt q₁) (liftEncStmt q₂)
  | .goto f =>
    .goto (fun | .inr (.inl s) => .inr (.inl (f s)) | _ => .inr (.inl M_enc.tm.main))
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl .copyEnc))

private def liftRStmt :
    TM2.Stmt M_R.tm.Γ M_R.tm.Λ M_R.tm.σ →
      TM2.Stmt (CΓ M_R M_enc) (CΛ p M_R M_enc) (Cσ M_R M_enc)
  | .push k f q =>
    .push (.inr (.inr k))
      (fun | .inr (.inr s) => f s | _ => f M_R.tm.initialState)
      (liftRStmt q)
  | .peek k f q =>
    .peek (.inr (.inr k))
      (fun | .inr (.inr s), o => .inr (.inr (f s o)) | _, o => .inr (.inr (f M_R.tm.initialState o)))
      (liftRStmt q)
  | .pop k f q =>
    .pop (.inr (.inr k))
      (fun | .inr (.inr s), o => .inr (.inr (f s o)) | _, o => .inr (.inr (f M_R.tm.initialState o)))
      (liftRStmt q)
  | .load f q =>
    .load
      (fun | .inr (.inr s) => .inr (.inr (f s)) | _ => .inr (.inr (f M_R.tm.initialState)))
      (liftRStmt q)
  | .branch f q₁ q₂ =>
    .branch (fun | .inr (.inr s) => f s | _ => false) (liftRStmt q₁) (liftRStmt q₂)
  | .goto f =>
    .goto (fun | .inr (.inr s) => .inr (.inr (f s)) | _ => .inr (.inr M_R.tm.main))
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl .finishR))

private def nextHornerLab (d : ℕ) (i : ℕ) : AuxLab d :=
  if h : i < d then .mulOuter ⟨i, h⟩ else .clearLenEnc

private noncomputable def combProg : CΛ p M_R M_enc → TM2.Stmt (CΓ M_R M_enc) (CΛ p M_R M_enc) (Cσ M_R M_enc)
  | .inl .undelH =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (getOpt M_R M_enc v).getD false)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.push (.inl .revH) (fun v => (getOpt M_R M_enc v).getD false)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .undelH))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revHToEnc)))
  | .inl .revHToEnc =>
    .pop (.inl .revH) (fun _ o => .inl o)
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.push (.inr (.inl M_enc.tm.k₀))
          (fun v => M_enc.inputAlphabet.invFun ((getOpt M_R M_enc v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revHToEnc)))
        (.load (fun _ => .inr (.inl M_enc.tm.initialState))
          (.goto fun _ => .inr (.inl M_enc.tm.main))))
  | .inl .copyEnc =>
    .pop (.inr (.inl M_enc.tm.k₁)) (fun _ o => .inl (o.map M_enc.outputAlphabet))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.push (.inl .revEnc) (fun v => (getOpt M_R M_enc v).getD false)
          (.pop (.inr (.inl M_enc.tm.k₁)) (fun _ o => .inl (o.map M_enc.outputAlphabet))
            (.push (.inl .revEnc) (fun v => (getOpt M_R M_enc v).getD false)
              (.pop (.inr (.inl M_enc.tm.k₁)) (fun _ o => .inl (o.map M_enc.outputAlphabet))
                (.push (.inl .revEnc) (fun v => (getOpt M_R M_enc v).getD false)
                  (.push (.inl .lenEnc) (fun _ => ())
                    (.load (fun _ => .inl none) (.goto fun _ => .inl .copyEnc))))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .copyW)))
  | .inl .copyW =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.push (.inl .revW) (fun v => (getOpt M_R M_enc v).getD false)
          (.pop (.inl .inp) (fun _ o => .inl o)
            (.push (.inl .revW) (fun v => (getOpt M_R M_enc v).getD false)
              (.pop (.inl .inp) (fun _ o => .inl o)
                (.push (.inl .revW) (fun v => (getOpt M_R M_enc v).getD false)
                  (.push (.inl .lenW) (fun _ => ())
                    (.load (fun _ => .inl none) (.goto fun _ => .inl .copyW))))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revWToR)))
  | .inl .revWToR =>
    .pop (.inl .revW) (fun _ o => .inl o)
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.push (.inr (.inr M_R.tm.k₀))
          (fun v => M_R.inputAlphabet.invFun ((getOpt M_R M_enc v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revWToR)))
        (.push (.inr (.inr M_R.tm.k₀)) (fun _ => M_R.inputAlphabet.invFun false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revEncDelToR))))
  | .inl .revEncDelToR =>
    .pop (.inl .revEnc) (fun _ o => .inl o)
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.push (.inr (.inr M_R.tm.k₀))
          (fun v => M_R.inputAlphabet.invFun ((getOpt M_R M_enc v).getD false))
          (.push (.inr (.inr M_R.tm.k₀)) (fun _ => M_R.inputAlphabet.invFun true)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .revEncDelToR))))
        (pushUnits (.inl .acc) () ((p + 1).coeff (p + 1).natDegree)
          (.load (fun _ => .inl none) (.goto fun _ => .inl (nextHornerLab (p + 1).natDegree 0)))))
  | .inl (.mulOuter i) =>
    .pop (.inl .acc) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl (.mulInner i)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl (.mulFinish i))))
  | .inl (.mulInner i) =>
    .pop (.inl .lenEnc) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.push (.inl .tmpEnc) (fun _ => ())
          (.push (.inl .acc2) (fun _ => ())
            (.load (fun _ => .inl none) (.goto fun _ => .inl (.mulInner i)))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl (.mulRestore i))))
  | .inl (.mulRestore i) =>
    .pop (.inl .tmpEnc) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.push (.inl .lenEnc) (fun _ => ())
          (.load (fun _ => .inl none) (.goto fun _ => .inl (.mulRestore i))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl (.mulOuter i))))
  | .inl (.mulFinish i) =>
    .pop (.inl .acc2) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.push (.inl .acc) (fun _ => ())
          (.load (fun _ => .inl none) (.goto fun _ => .inl (.mulFinish i))))
        (pushUnits (.inl .acc) () ((p + 1).coeff ((p + 1).natDegree - 1 - i.val))
          (.load (fun _ => .inl none)
            (.goto fun _ => .inl (nextHornerLab (p + 1).natDegree (i.val + 1))))))
  | .inl .clearLenEnc =>
    .pop (.inl .lenEnc) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .clearLenEnc))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .cmpLen)))
  | .inl .cmpLen =>
    .pop (.inl .acc) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.pop (.inl .lenW) (fun _ o => .inl (if o.isSome then some true else none))
          (.branch (fun v => (getOpt M_R M_enc v).isSome)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .cmpLen))
            (.load (fun _ => .inl none) (.goto fun _ => .inl .drainAcc))))
        (.pop (.inl .lenW) (fun _ o => .inl (if o.isSome then some true else none))
          (.branch (fun v => (getOpt M_R M_enc v).isSome)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .drainAcc))
            (.load (fun _ => .inr (.inr M_R.tm.initialState))
              (.goto fun _ => .inr (.inr M_R.tm.main))))))
  | .inl .drainAcc =>
    .pop (.inl .acc) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainAcc))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainLenW)))
  | .inl .drainLenW =>
    .pop (.inl .lenW) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainLenW))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainRK0)))
  | .inl .drainRK0 =>
    .pop (.inr (.inr M_R.tm.k₀)) (fun _ o => .inl (if o.isSome then some true else none))
      (.branch (fun v => (getOpt M_R M_enc v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainRK0))
        (.push (.inl .out) (fun _ => false)
          (.load (fun _ => .inl none) .halt)))
  | .inl .finishR =>
    .pop (.inr (.inr M_R.tm.k₁)) (fun _ o => .inl (o.map M_R.outputAlphabet))
      (.push (.inl .out) (fun v => (getOpt M_R M_enc v).getD false)
        (.load (fun _ => .inl none) .halt))
  | .inr (.inl l) => liftEncStmt p M_R M_enc (M_enc.tm.m l)
  | .inr (.inr l) => liftRStmt p M_R M_enc (M_R.tm.m l)

private noncomputable abbrev combTM : FinTM2 where
  K := CK M_R M_enc
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := CΓ M_R M_enc
  Λ := CΛ p M_R M_enc
  main := .inl .undelH
  σ := Cσ M_R M_enc
  initialState := .inl none
  m := combProg p M_R M_enc

/- ## Stack builder and update simp lemmas -/

private def mkStk
    (sInp sOut sRevH sRevEnc sRevW : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 : List Unit)
    (sEnc : ∀ k, List (M_enc.tm.Γ k))
    (sR : ∀ k, List (M_R.tm.Γ k)) :
    ∀ k : CK M_R M_enc, List (CΓ M_R M_enc k)
  | .inl .inp => sInp
  | .inl .out => sOut
  | .inl .revH => sRevH
  | .inl .revEnc => sRevEnc
  | .inl .revW => sRevW
  | .inl .lenEnc => sLenEnc
  | .inl .tmpEnc => sTmpEnc
  | .inl .lenW => sLenW
  | .inl .acc => sAcc
  | .inl .acc2 => sAcc2
  | .inr (.inl k) => sEnc k
  | .inr (.inr k) => sR k

private def emptyEnc : ∀ k, List (M_enc.tm.Γ k) := fun _ => []
private def emptyR : ∀ k, List (M_R.tm.Γ k) := fun _ => []

@[local simp]
private lemma update_mkStk_inp (sInp sOut sRevH sRevEnc sRevW s' : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .inp) s' =
      mkStk M_R M_enc s' sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_out (sInp sOut sRevH sRevEnc sRevW s' : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .out) s' =
      mkStk M_R M_enc sInp s' sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_revH (sInp sOut sRevH sRevEnc sRevW s' : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .revH) s' =
      mkStk M_R M_enc sInp sOut s' sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_revEnc (sInp sOut sRevH sRevEnc sRevW s' : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .revEnc) s' =
      mkStk M_R M_enc sInp sOut sRevH s' sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_revW (sInp sOut sRevH sRevEnc sRevW s' : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .revW) s' =
      mkStk M_R M_enc sInp sOut sRevH sRevEnc s' sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_lenEnc (sInp sOut sRevH sRevEnc sRevW : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 s' : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .lenEnc) s' =
      mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW s' sTmpEnc sLenW sAcc sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_tmpEnc (sInp sOut sRevH sRevEnc sRevW : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 s' : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .tmpEnc) s' =
      mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc s' sLenW sAcc sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_lenW (sInp sOut sRevH sRevEnc sRevW : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 s' : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .lenW) s' =
      mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc s' sAcc sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_acc (sInp sOut sRevH sRevEnc sRevW : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 s' : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .acc) s' =
      mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW s' sAcc2 sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_acc2 (sInp sOut sRevH sRevEnc sRevW : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 s' : List Unit) (sEnc sR) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inl .acc2) s' =
      mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc s' sEnc sR := by
  funext k; rcases k with k | (k | k) <;> first | (cases k <;> simp [mkStk]) | simp [mkStk]

@[local simp]
private lemma update_mkStk_enc (sInp sOut sRevH sRevEnc sRevW : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 : List Unit) (sEnc sR)
    (k₀ : M_enc.tm.K) (s' : List (M_enc.tm.Γ k₀)) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inr (.inl k₀)) s' =
      mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2
        (Function.update sEnc k₀ s') sR := by
  funext k
  rcases k with k | (k | k)
  · cases k <;> simp [mkStk]
  · by_cases hk : k = k₀
    · subst hk; simp [mkStk]
    · simp [mkStk, Function.update_of_ne hk]
  · simp [mkStk]

@[local simp]
private lemma update_mkStk_R (sInp sOut sRevH sRevEnc sRevW : List Bool)
    (sLenEnc sTmpEnc sLenW sAcc sAcc2 : List Unit) (sEnc sR)
    (k₀ : M_R.tm.K) (s' : List (M_R.tm.Γ k₀)) :
    Function.update (mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2 sEnc sR)
      (.inr (.inr k₀)) s' =
      mkStk M_R M_enc sInp sOut sRevH sRevEnc sRevW sLenEnc sTmpEnc sLenW sAcc sAcc2
        sEnc (Function.update sR k₀ s') := by
  funext k
  rcases k with k | (k | k)
  · cases k <;> simp [mkStk]
  · simp [mkStk]
  · by_cases hk : k = k₀
    · subst hk; simp [mkStk]
    · simp [mkStk, Function.update_of_ne hk]

private lemma initList_combTM (s : List Bool) :
    initList (combTM p M_R M_enc) s =
      ⟨some (.inl .undelH), .inl none,
        mkStk M_R M_enc s [] [] [] [] [] [] [] [] [] (emptyEnc M_enc) (emptyR M_R)⟩ := by
  simp only [initList, combTM]
  congr 1
  funext k
  rcases k with k | (k | k)
  · cases k <;> simp [mkStk]
  · simp [mkStk, emptyEnc]
  · simp [mkStk, emptyR]

private lemma haltList_combTM (s : List Bool) :
    haltList (combTM p M_R M_enc) s =
      ⟨none, .inl none,
        mkStk M_R M_enc [] s [] [] [] [] [] [] [] [] (emptyEnc M_enc) (emptyR M_R)⟩ := by
  simp only [haltList, combTM]
  congr 1
  funext k
  rcases k with k | (k | k)
  · cases k <;> simp [mkStk]
  · simp [mkStk, emptyEnc]
  · simp [mkStk, emptyR]

private lemma combTM_step (l : CΛ p M_R M_enc) (v : Cσ M_R M_enc)
    (S : ∀ k : CK M_R M_enc, List (CΓ M_R M_enc k)) :
    (combTM p M_R M_enc).step ⟨some l, v, S⟩ =
      some (@TM2.stepAux (CK M_R M_enc) (CΓ M_R M_enc) (CΛ p M_R M_enc) (Cσ M_R M_enc)
        inferInstance (combProg p M_R M_enc l) v S) := rfl

private noncomputable def evalCombStep {l : CΛ p M_R M_enc} {v : Cσ M_R M_enc}
    {S : ∀ k : CK M_R M_enc, List (CΓ M_R M_enc k)}
    {c' : TM2.Cfg (CΓ M_R M_enc) (CΛ p M_R M_enc) (Cσ M_R M_enc)}
    (h : @TM2.stepAux (CK M_R M_enc) (CΓ M_R M_enc) (CΛ p M_R M_enc) (Cσ M_R M_enc)
      inferInstance (combProg p M_R M_enc l) v S = c') :
    EvalsToInTime (combTM p M_R M_enc).step ⟨some l, v, S⟩ (some c') 1 :=
  evalStep (by rw [combTM_step, h]; rfl)

/- ## Submachine simulation lemmas -/

private def embedEncCfg (sInp : List Bool) (c : M_enc.tm.Cfg) : (combTM p M_R M_enc).Cfg :=
  match c.l with
  | some l =>
    ⟨some (.inr (.inl l)), .inr (.inl c.var),
      mkStk M_R M_enc sInp [] [] [] [] [] [] [] [] [] c.stk (emptyR M_R)⟩
  | none =>
    ⟨some (.inl .copyEnc), .inl none,
      mkStk M_R M_enc sInp [] [] [] [] [] [] [] [] [] c.stk (emptyR M_R)⟩

private lemma stepAux_liftEncStmt (sInp : List Bool)
    (q : TM2.Stmt M_enc.tm.Γ M_enc.tm.Λ M_enc.tm.σ)
    (v : M_enc.tm.σ) (S : ∀ k, List (M_enc.tm.Γ k)) :
    @TM2.stepAux (CK M_R M_enc) (CΓ M_R M_enc) (CΛ p M_R M_enc) (Cσ M_R M_enc) inferInstance
        (liftEncStmt p M_R M_enc q) (.inr (.inl v))
        (mkStk M_R M_enc sInp [] [] [] [] [] [] [] [] [] S (emptyR M_R)) =
      embedEncCfg p M_R M_enc sInp (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simpa [liftEncStmt, TM2.stepAux, mkStk] using ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simpa [liftEncStmt, TM2.stepAux, mkStk] using ih (f v (S k).head?) S
  | pop k f q ih =>
    simpa [liftEncStmt, TM2.stepAux, mkStk] using ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simpa [liftEncStmt, TM2.stepAux] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftEncStmt, TM2.stepAux]
    cases f v
    · simpa using ih₂ v S
    · simpa using ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma sim_enc (sInp : List Bool) :
    ∀ (n : ℕ) (c c' : M_enc.tm.Cfg),
      (flip bind M_enc.tm.step)^[n] (some c) = some c' →
      (flip bind (combTM p M_R M_enc).step)^[n] (some (embedEncCfg p M_R M_enc sInp c)) =
        some (embedEncCfg p M_R M_enc sInp c')
  | 0, c, c', h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M_enc.tm.step)^[n] (M_enc.tm.step c) = some c' at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hnone : M_enc.tm.step ⟨none, v, S⟩ = none := rfl
      rw [hnone, iter_step_none] at h
      cases h
    | some l =>
      have hs : M_enc.tm.step ⟨some l, v, S⟩ = some (TM2.stepAux (M_enc.tm.m l) v S) := rfl
      rw [hs] at h
      change (flip bind (combTM p M_R M_enc).step)^[n]
        ((combTM p M_R M_enc).step (embedEncCfg p M_R M_enc sInp ⟨some l, v, S⟩)) = _
      have hstep : (combTM p M_R M_enc).step (embedEncCfg p M_R M_enc sInp ⟨some l, v, S⟩) =
          some (embedEncCfg p M_R M_enc sInp (TM2.stepAux (M_enc.tm.m l) v S)) := by
        dsimp only [embedEncCfg]
        rw [combTM_step]
        dsimp only [combProg]
        rw [stepAux_liftEncStmt]
        rfl
      rw [hstep]
      exact sim_enc sInp n (TM2.stepAux (M_enc.tm.m l) v S) c' h

private def embedRCfg (c : M_R.tm.Cfg) : (combTM p M_R M_enc).Cfg :=
  match c.l with
  | some l =>
    ⟨some (.inr (.inr l)), .inr (.inr c.var),
      mkStk M_R M_enc [] [] [] [] [] [] [] [] [] [] (emptyEnc M_enc) c.stk⟩
  | none =>
    ⟨some (.inl .finishR), .inl none,
      mkStk M_R M_enc [] [] [] [] [] [] [] [] [] [] (emptyEnc M_enc) c.stk⟩

private lemma stepAux_liftRStmt
    (q : TM2.Stmt M_R.tm.Γ M_R.tm.Λ M_R.tm.σ)
    (v : M_R.tm.σ) (S : ∀ k, List (M_R.tm.Γ k)) :
    @TM2.stepAux (CK M_R M_enc) (CΓ M_R M_enc) (CΛ p M_R M_enc) (Cσ M_R M_enc) inferInstance
        (liftRStmt p M_R M_enc q) (.inr (.inr v))
        (mkStk M_R M_enc [] [] [] [] [] [] [] [] [] [] (emptyEnc M_enc) S) =
      embedRCfg p M_R M_enc (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simpa [liftRStmt, TM2.stepAux, mkStk] using ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simpa [liftRStmt, TM2.stepAux, mkStk] using ih (f v (S k).head?) S
  | pop k f q ih =>
    simpa [liftRStmt, TM2.stepAux, mkStk] using ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simpa [liftRStmt, TM2.stepAux] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftRStmt, TM2.stepAux]
    cases f v
    · simpa using ih₂ v S
    · simpa using ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma sim_R :
    ∀ (n : ℕ) (c c' : M_R.tm.Cfg),
      (flip bind M_R.tm.step)^[n] (some c) = some c' →
      (flip bind (combTM p M_R M_enc).step)^[n] (some (embedRCfg p M_R M_enc c)) =
        some (embedRCfg p M_R M_enc c')
  | 0, c, c', h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M_R.tm.step)^[n] (M_R.tm.step c) = some c' at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hnone : M_R.tm.step ⟨none, v, S⟩ = none := rfl
      rw [hnone, iter_step_none] at h
      cases h
    | some l =>
      have hs : M_R.tm.step ⟨some l, v, S⟩ = some (TM2.stepAux (M_R.tm.m l) v S) := rfl
      rw [hs] at h
      change (flip bind (combTM p M_R M_enc).step)^[n]
        ((combTM p M_R M_enc).step (embedRCfg p M_R M_enc ⟨some l, v, S⟩)) = _
      have hstep : (combTM p M_R M_enc).step (embedRCfg p M_R M_enc ⟨some l, v, S⟩) =
          some (embedRCfg p M_R M_enc (TM2.stepAux (M_R.tm.m l) v S)) := by
        dsimp only [embedRCfg]
        rw [combTM_step]
        dsimp only [combProg]
        rw [stepAux_liftRStmt]
        rfl
      rw [hstep]
      exact sim_R n (TM2.stepAux (M_R.tm.m l) v S) c' h

/- ## Phase lemmas -/

private noncomputable def eval_undelH (rest : List Bool) :
    ∀ (l acc : List Bool),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .undelH), .inl none,
          mkStk M_R M_enc (delimit l ++ rest) [] acc [] [] [] [] [] [] [] (emptyEnc M_enc) (emptyR M_R)⟩
        (some ⟨some (.inl .revHToEnc), .inl none,
          mkStk M_R M_enc rest [] (l.reverse ++ acc) [] [] [] [] [] [] [] (emptyEnc M_enc) (emptyR M_R)⟩)
        (l.length + 1)
  | [], acc =>
    evalCombStep p M_R M_enc (by simp [combProg, delimit, mkStk, getOpt])
  | b :: l, acc => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .undelH), .inl none,
          mkStk M_R M_enc (delimit (b :: l) ++ rest) [] acc [] [] [] [] [] [] [] (emptyEnc M_enc) (emptyR M_R)⟩
        (some ⟨some (.inl .undelH), .inl none,
          mkStk M_R M_enc (delimit l ++ rest) [] (b :: acc) [] [] [] [] [] [] [] (emptyEnc M_enc) (emptyR M_R)⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, delimit, mkStk, getOpt])
    have h2 := eval_undelH rest l (b :: acc)
    have h3 := evalTrans h1 h2
    have hrev : l.reverse ++ (b :: acc) = (b :: l).reverse ++ acc := by simp
    rw [hrev] at h3
    exact evalWeaken h3 (by simp; omega)

private noncomputable def eval_revHToEnc (rest : List Bool) :
    ∀ (l : List Bool) (acc : List (M_enc.tm.Γ M_enc.tm.k₀)),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .revHToEnc), .inl none,
          mkStk M_R M_enc rest [] l [] [] [] [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₀ acc) (emptyR M_R)⟩
        (some ⟨some (.inr (.inl M_enc.tm.main)), .inr (.inl M_enc.tm.initialState),
          mkStk M_R M_enc rest [] [] [] [] [] [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₀
              (l.reverse.map M_enc.inputAlphabet.invFun ++ acc)) (emptyR M_R)⟩)
        (l.length + 1)
  | [], acc =>
    evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | b :: l, acc => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .revHToEnc), .inl none,
          mkStk M_R M_enc rest [] (b :: l) [] [] [] [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₀ acc) (emptyR M_R)⟩
        (some ⟨some (.inl .revHToEnc), .inl none,
          mkStk M_R M_enc rest [] l [] [] [] [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₀ (M_enc.inputAlphabet.invFun b :: acc))
            (emptyR M_R)⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
    have h2 := eval_revHToEnc rest l (M_enc.inputAlphabet.invFun b :: acc)
    have h3 := evalTrans h1 h2
    have hrev : l.reverse.map M_enc.inputAlphabet.invFun ++ (M_enc.inputAlphabet.invFun b :: acc) =
        (b :: l).reverse.map M_enc.inputAlphabet.invFun ++ acc := by simp
    rw [hrev] at h3
    exact evalWeaken h3 (by simp; omega)

private noncomputable def eval_copyEnc (rest : List Bool) :
    ∀ (l : List Bool) (acc : List Bool) (u : List Unit),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .copyEnc), .inl none,
          mkStk M_R M_enc rest [] [] acc [] u [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₁
              ((bitEncode l).map M_enc.outputAlphabet.invFun))
            (emptyR M_R)⟩
        (some ⟨some (.inl .copyW), .inl none,
          mkStk M_R M_enc rest [] [] ((bitEncode l).reverse ++ acc) []
            (List.replicate l.length () ++ u) [] [] [] []
            (emptyEnc M_enc) (emptyR M_R)⟩)
        (l.length + 1)
  | [], acc, u => by
    have hempty : Function.update (emptyEnc M_enc) M_enc.tm.k₁ ([] : List (M_enc.tm.Γ M_enc.tm.k₁)) =
        emptyEnc M_enc := by
      funext k
      by_cases hk : k = M_enc.tm.k₁
      · subst hk; simp [emptyEnc]
      · simp [Function.update_of_ne hk, emptyEnc]
    refine evalCombStep p M_R M_enc ?_
    simp [combProg, mkStk, getOpt, bitEncode_listBool_nil]
    rw [hempty]
  | b :: l, acc, u => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .copyEnc), .inl none,
          mkStk M_R M_enc rest [] [] acc [] u [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₁
              ((bitEncode (b :: l)).map M_enc.outputAlphabet.invFun))
            (emptyR M_R)⟩
        (some ⟨some (.inl .copyEnc), .inl none,
          mkStk M_R M_enc rest [] [] (false :: b :: true :: acc) [] (() :: u) [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₁
              ((bitEncode l).map M_enc.outputAlphabet.invFun))
            (emptyR M_R)⟩)
        1 := by
      refine evalCombStep p M_R M_enc ?_
      simp [combProg, mkStk, getOpt, bitEncode_listBool_cons]
    have h2 := eval_copyEnc rest l (false :: b :: true :: acc) (() :: u)
    have h3 := evalTrans h1 h2
    have hrev : (bitEncode l).reverse ++ (false :: b :: true :: acc) =
        (bitEncode (b :: l)).reverse ++ acc := by
      rw [bitEncode_listBool_cons]
      simp [List.append_assoc]
    have hrep : List.replicate l.length () ++ (() :: u) =
        List.replicate (b :: l).length () ++ u := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrev, hrep] at h3
    exact evalWeaken h3 (by simp; omega)

private noncomputable def eval_copyW (sRevEnc : List Bool) (sLenEnc : List Unit) :
    ∀ (l : List Bool) (acc : List Bool) (u : List Unit),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .copyW), .inl none,
          mkStk M_R M_enc (bitEncode l) [] [] sRevEnc acc sLenEnc [] u [] []
            (emptyEnc M_enc) (emptyR M_R)⟩
        (some ⟨some (.inl .revWToR), .inl none,
          mkStk M_R M_enc [] [] [] sRevEnc ((bitEncode l).reverse ++ acc) sLenEnc []
            (List.replicate l.length () ++ u) [] []
            (emptyEnc M_enc) (emptyR M_R)⟩)
        (l.length + 1)
  | [], acc, u =>
    evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, bitEncode_listBool_nil])
  | b :: l, acc, u => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .copyW), .inl none,
          mkStk M_R M_enc (bitEncode (b :: l)) [] [] sRevEnc acc sLenEnc [] u [] []
            (emptyEnc M_enc) (emptyR M_R)⟩
        (some ⟨some (.inl .copyW), .inl none,
          mkStk M_R M_enc (bitEncode l) [] [] sRevEnc (false :: b :: true :: acc) sLenEnc []
            (() :: u) [] [] (emptyEnc M_enc) (emptyR M_R)⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, bitEncode_listBool_cons])
    have h2 := eval_copyW sRevEnc sLenEnc l (false :: b :: true :: acc) (() :: u)
    have h3 := evalTrans h1 h2
    have hrev : (bitEncode l).reverse ++ (false :: b :: true :: acc) =
        (bitEncode (b :: l)).reverse ++ acc := by
      rw [bitEncode_listBool_cons]
      simp [List.append_assoc]
    have hrep : List.replicate l.length () ++ (() :: u) =
        List.replicate (b :: l).length () ++ u := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrev, hrep] at h3
    exact evalWeaken h3 (by simp; omega)

private noncomputable def eval_revWToR (sRevEnc : List Bool) (sLenEnc sLenW : List Unit) :
    ∀ (l : List Bool) (acc : List (M_R.tm.Γ M_R.tm.k₀)),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .revWToR), .inl none,
          mkStk M_R M_enc [] [] [] sRevEnc l sLenEnc [] sLenW [] []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ acc)⟩
        (some ⟨some (.inl .revEncDelToR), .inl none,
          mkStk M_R M_enc [] [] [] sRevEnc [] sLenEnc [] sLenW [] []
            (emptyEnc M_enc)
            (Function.update (emptyR M_R) M_R.tm.k₀
              (M_R.inputAlphabet.invFun false :: (l.reverse.map M_R.inputAlphabet.invFun ++ acc)))⟩)
        (l.length + 1)
  | [], acc =>
    evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | b :: l, acc => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .revWToR), .inl none,
          mkStk M_R M_enc [] [] [] sRevEnc (b :: l) sLenEnc [] sLenW [] []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ acc)⟩
        (some ⟨some (.inl .revWToR), .inl none,
          mkStk M_R M_enc [] [] [] sRevEnc l sLenEnc [] sLenW [] []
            (emptyEnc M_enc)
            (Function.update (emptyR M_R) M_R.tm.k₀ (M_R.inputAlphabet.invFun b :: acc))⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
    have h2 := eval_revWToR sRevEnc sLenEnc sLenW l (M_R.inputAlphabet.invFun b :: acc)
    have h3 := evalTrans h1 h2
    have hrev : l.reverse.map M_R.inputAlphabet.invFun ++ (M_R.inputAlphabet.invFun b :: acc) =
        (b :: l).reverse.map M_R.inputAlphabet.invFun ++ acc := by simp
    rw [hrev] at h3
    exact evalWeaken h3 (by simp; omega)

private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: l, acc => delimitRevAux l (true :: b :: acc)

private lemma delimitRevAux_reverse (l rest : List Bool) :
    delimitRevAux l.reverse (false :: rest) = delimit l ++ rest := by
  induction l generalizing rest with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons]
    have haux : ∀ u v acc, delimitRevAux (u ++ v) acc = delimitRevAux v (delimitRevAux u acc) := by
      intro u
      induction u with
      | nil => intro v acc; rfl
      | cons a u ihu => intro v acc; exact ihu v (true :: a :: acc)
    rw [haux, ih, delimitRevAux]
    rfl

private noncomputable def eval_revEncDelToR (sLenEnc sLenW : List Unit) :
    ∀ (l acc : List Bool),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .revEncDelToR), .inl none,
          mkStk M_R M_enc [] [] [] l [] sLenEnc [] sLenW [] []
            (emptyEnc M_enc)
            (Function.update (emptyR M_R) M_R.tm.k₀ (acc.map M_R.inputAlphabet.invFun))⟩
        (some ⟨some (.inl (nextHornerLab (p + 1).natDegree 0)), .inl none,
          mkStk M_R M_enc [] [] [] [] [] sLenEnc [] sLenW
            (List.replicate ((p + 1).coeff (p + 1).natDegree) ()) []
            (emptyEnc M_enc)
            (Function.update (emptyR M_R) M_R.tm.k₀
              ((delimitRevAux l acc).map M_R.inputAlphabet.invFun))⟩)
        (l.length + 1)
  | [], acc => by
    refine evalCombStep p M_R M_enc ?_
    simp only [combProg, TM2.stepAux, mkStk, getOpt]
    rw [stepAux_pushUnits]
    simp [TM2.stepAux, delimitRevAux, mkStk]
  | b :: l, acc => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .revEncDelToR), .inl none,
          mkStk M_R M_enc [] [] [] (b :: l) [] sLenEnc [] sLenW [] []
            (emptyEnc M_enc)
            (Function.update (emptyR M_R) M_R.tm.k₀ (acc.map M_R.inputAlphabet.invFun))⟩
        (some ⟨some (.inl .revEncDelToR), .inl none,
          mkStk M_R M_enc [] [] [] l [] sLenEnc [] sLenW [] []
            (emptyEnc M_enc)
            (Function.update (emptyR M_R) M_R.tm.k₀
              ((true :: b :: acc).map M_R.inputAlphabet.invFun))⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
    have h2 := eval_revEncDelToR sLenEnc sLenW l (true :: b :: acc)
    have h3 := evalTrans h1 h2
    exact evalWeaken h3 (by simp; omega)

/- ## Horner loop phase lemmas -/

private noncomputable def eval_mulInner (i : Fin (p + 1).natDegree) (sLenW sAcc : List Unit) (sR) :
    ∀ (m t a2 : ℕ),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (.mulInner i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) (List.replicate t ()) sLenW sAcc (List.replicate a2 ())
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl (.mulRestore i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            [] (List.replicate (m + t) ()) sLenW sAcc (List.replicate (m + a2) ())
            (emptyEnc M_enc) sR⟩)
        (m + 1)
  | 0, t, a2 =>
    evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | m + 1, t, a2 => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (.mulInner i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate (m + 1) ()) (List.replicate t ()) sLenW sAcc (List.replicate a2 ())
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl (.mulInner i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) (List.replicate (t + 1) ()) sLenW sAcc (List.replicate (a2 + 1) ())
            (emptyEnc M_enc) sR⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    have h2 := eval_mulInner i sLenW sAcc sR m (t + 1) (a2 + 1)
    have h3 := evalTrans h1 h2
    have hm1 : m + (t + 1) = m + 1 + t := by omega
    have hm2 : m + (a2 + 1) = m + 1 + a2 := by omega
    rw [hm1, hm2] at h3
    exact evalWeaken h3 (by omega)

private noncomputable def eval_mulRestore (i : Fin (p + 1).natDegree) (sLenW sAcc sAcc2 : List Unit) (sR) :
    ∀ (t m : ℕ),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (.mulRestore i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) (List.replicate t ()) sLenW sAcc sAcc2
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl (.mulOuter i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate (t + m) ()) [] sLenW sAcc sAcc2
            (emptyEnc M_enc) sR⟩)
        (t + 1)
  | 0, m =>
    evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | t + 1, m => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (.mulRestore i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) (List.replicate (t + 1) ()) sLenW sAcc sAcc2
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl (.mulRestore i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate (m + 1) ()) (List.replicate t ()) sLenW sAcc sAcc2
            (emptyEnc M_enc) sR⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    have h2 := eval_mulRestore i sLenW sAcc sAcc2 sR t (m + 1)
    have h3 := evalTrans h1 h2
    have hm : t + (m + 1) = t + 1 + m := by omega
    rw [hm] at h3
    exact evalWeaken h3 (by omega)

private noncomputable def eval_mulOuter (i : Fin (p + 1).natDegree) (m : ℕ) (sLenW : List Unit) (sR) :
    ∀ (a a2 : ℕ),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (.mulOuter i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) [] sLenW (List.replicate a ()) (List.replicate a2 ())
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl (.mulFinish i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) [] sLenW [] (List.replicate (a * m + a2) ())
            (emptyEnc M_enc) sR⟩)
        (a * (2 * m + 3) + 1)
  | 0, a2 => by
    simp only [Nat.zero_mul, Nat.zero_add]
    exact evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | a + 1, a2 => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (.mulOuter i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) [] sLenW (List.replicate (a + 1) ()) (List.replicate a2 ())
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl (.mulInner i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) [] sLenW (List.replicate a ()) (List.replicate a2 ())
            (emptyEnc M_enc) sR⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    have h2 := eval_mulInner p M_R M_enc i sLenW (List.replicate a ()) sR m 0 a2
    simp only [Nat.add_zero] at h2
    have h3 := eval_mulRestore p M_R M_enc i sLenW (List.replicate a ()) (List.replicate (m + a2) ()) sR m 0
    simp only [Nat.add_zero] at h3
    have h4 := eval_mulOuter i m sLenW sR a (m + a2)
    have h1234 := evalTrans (evalTrans (evalTrans h1 h2) h3) h4
    have hm : a * m + (m + a2) = (a + 1) * m + a2 := by ring
    rw [hm] at h1234
    exact evalWeaken h1234 (by
      have hring : (a + 1) * (2 * m + 3) + 1 = 1 + (m + 1) + (m + 1) + (a * (2 * m + 3) + 1) := by ring
      omega)

private noncomputable def eval_mulFinish (i : Fin (p + 1).natDegree) (sLenEnc sLenW : List Unit) (sR) :
    ∀ (a2 a : ℕ),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (.mulFinish i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            sLenEnc [] sLenW (List.replicate a ()) (List.replicate a2 ())
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl (nextHornerLab (p + 1).natDegree (i.val + 1))), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            sLenEnc [] sLenW
            (List.replicate ((p + 1).coeff ((p + 1).natDegree - 1 - i.val) + (a2 + a)) ()) []
            (emptyEnc M_enc) sR⟩)
        (a2 + 1)
  | 0, a => by
    refine evalCombStep p M_R M_enc ?_
    simp only [combProg, TM2.stepAux, mkStk, getOpt, List.replicate_zero, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.cond_false,
      update_mkStk_acc2]
    rw [stepAux_pushUnits]
    simp [TM2.stepAux, mkStk]
  | a2 + 1, a => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (.mulFinish i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            sLenEnc [] sLenW (List.replicate a ()) (List.replicate (a2 + 1) ())
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl (.mulFinish i)), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            sLenEnc [] sLenW (List.replicate (a + 1) ()) (List.replicate a2 ())
            (emptyEnc M_enc) sR⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    have h2 := eval_mulFinish i sLenEnc sLenW sR a2 (a + 1)
    have h3 := evalTrans h1 h2
    have hm : a2 + (a + 1) = a2 + 1 + a := by omega
    rw [hm] at h3
    exact evalWeaken h3 (by omega)

private noncomputable def eval_hornerFrom (m : ℕ) (sLenW : List Unit) (sR) :
    ∀ (r : ℕ) (_hr : r ≤ (p + 1).natDegree),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl (nextHornerLab (p + 1).natDegree ((p + 1).natDegree - r))), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) [] sLenW
            (List.replicate (hornerEval (p + 1) (p + 1).natDegree ((p + 1).natDegree - r) m) ()) []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl .clearLenEnc), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) [] sLenW
            (List.replicate ((p + 1).eval m) ()) []
            (emptyEnc M_enc) sR⟩)
        (r * ((p + 1).eval (m + 1) * (3 * m + 3) + 2))
  | 0, _ => by
    have hlab : nextHornerLab (p + 1).natDegree ((p + 1).natDegree - 0) = .clearLenEnc := by
      simp [nextHornerLab]
    rw [hlab, Nat.sub_zero, hornerEval_full, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | r + 1, hr => by
    set d := (p + 1).natDegree
    set k := d - (r + 1)
    have hklt : k < d := by omega
    have hlab : nextHornerLab d k = .mulOuter ⟨k, hklt⟩ := by
      simp [nextHornerLab, hklt]
    rw [hlab]
    have ha_le : hornerEval (p + 1) d k m ≤ (p + 1).eval (m + 1) :=
      hornerEval_le_eval_succ (p + 1) d k m le_rfl (by omega)
    have h1 := eval_mulOuter p M_R M_enc ⟨k, hklt⟩ m sLenW sR (hornerEval (p + 1) d k m) 0
    simp only [Nat.add_zero] at h1
    have h2 := eval_mulFinish p M_R M_enc ⟨k, hklt⟩ (List.replicate m ()) sLenW sR
      (hornerEval (p + 1) d k m * m) 0
    simp only [Nat.add_zero] at h2
    have h12 := evalTrans h1 h2
    have hk1 : k + 1 = d - r := by omega
    have hval : (p + 1).coeff (d - 1 - k) + hornerEval (p + 1) d k m * m =
        hornerEval (p + 1) d (d - r) m := by
      rw [← hk1, hornerEval, add_comm]
    rw [hk1, hval] at h12
    have h3 := eval_hornerFrom m sLenW sR r (by omega)
    have h123 := evalTrans h12 h3
    refine evalWeaken h123 ?_
    have hstep : hornerEval (p + 1) d k m * (2 * m + 3) + 1 + (hornerEval (p + 1) d k m * m + 1) ≤
        (p + 1).eval (m + 1) * (3 * m + 3) + 2 := by
      have heq : hornerEval (p + 1) d k m * (2 * m + 3) + 1 + (hornerEval (p + 1) d k m * m + 1) =
          hornerEval (p + 1) d k m * (3 * m + 3) + 2 := by ring
      rw [heq]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ha_le) 2
    have hmul : (r + 1) * ((p + 1).eval (m + 1) * (3 * m + 3) + 2) =
        ((p + 1).eval (m + 1) * (3 * m + 3) + 2) + r * ((p + 1).eval (m + 1) * (3 * m + 3) + 2) := by
      ring
    omega

/- ## Cleanup, length comparison, and finish phases -/

private noncomputable def eval_clearLenEnc (sLenW sAcc : List Unit) (sR) :
    ∀ (m : ℕ),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .clearLenEnc), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) [] sLenW sAcc []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            [] [] sLenW sAcc []
            (emptyEnc M_enc) sR⟩)
        (m + 1)
  | 0 => evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | m + 1 => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .clearLenEnc), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate (m + 1) ()) [] sLenW sAcc []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl .clearLenEnc), .inl none,
          mkStk M_R M_enc [] [] [] [] []
            (List.replicate m ()) [] sLenW sAcc []
            (emptyEnc M_enc) sR⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    exact evalWeaken (evalTrans h1 (eval_clearLenEnc sLenW sAcc sR m)) (by omega)

private noncomputable def eval_drainAcc (sLenW : List Unit) (sR) :
    ∀ (a : ℕ),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .drainAcc), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] sLenW (List.replicate a ()) []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl .drainLenW), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] sLenW [] []
            (emptyEnc M_enc) sR⟩)
        (a + 1)
  | 0 => evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | a + 1 => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .drainAcc), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] sLenW (List.replicate (a + 1) ()) []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl .drainAcc), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] sLenW (List.replicate a ()) []
            (emptyEnc M_enc) sR⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    exact evalWeaken (evalTrans h1 (eval_drainAcc sLenW sR a)) (by omega)

private noncomputable def eval_drainLenW (sR) :
    ∀ (w : ℕ),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .drainLenW), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate w ()) [] []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl .drainRK0), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] [] [] []
            (emptyEnc M_enc) sR⟩)
        (w + 1)
  | 0 => evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | w + 1 => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .drainLenW), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate (w + 1) ()) [] []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl .drainLenW), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate w ()) [] []
            (emptyEnc M_enc) sR⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    exact evalWeaken (evalTrans h1 (eval_drainLenW sR w)) (by omega)

private noncomputable def eval_drainRK0 :
    ∀ (l : List (M_R.tm.Γ M_R.tm.k₀)),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .drainRK0), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] [] [] []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ l)⟩
        (some (haltList (combTM p M_R M_enc) [false]))
        (l.length + 1)
  | [] => by
    have hempty : Function.update (emptyR M_R) M_R.tm.k₀ ([] : List (M_R.tm.Γ M_R.tm.k₀)) =
        emptyR M_R := by
      funext k
      by_cases hk : k = M_R.tm.k₀
      · subst hk; simp [emptyR]
      · simp [Function.update_of_ne hk, emptyR]
    rw [haltList_combTM]
    refine evalCombStep p M_R M_enc ?_
    simp [combProg, mkStk, getOpt]
    rw [hempty]
  | b :: l => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .drainRK0), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] [] [] []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ (b :: l))⟩
        (some ⟨some (.inl .drainRK0), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] [] [] []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ l)⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
    exact evalWeaken (evalTrans h1 (eval_drainRK0 l)) (by simp; omega)

private noncomputable def eval_cmpLen_eq (sR) :
    ∀ (a : ℕ),
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate a ()) (List.replicate a ()) []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inr (.inr M_R.tm.main)), .inr (.inr M_R.tm.initialState),
          mkStk M_R M_enc [] [] [] [] [] [] [] [] [] []
            (emptyEnc M_enc) sR⟩)
        (a + 1)
  | 0 => evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt])
  | a + 1 => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate (a + 1) ()) (List.replicate (a + 1) ()) []
            (emptyEnc M_enc) sR⟩
        (some ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate a ()) (List.replicate a ()) []
            (emptyEnc M_enc) sR⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    exact evalWeaken (evalTrans h1 (eval_cmpLen_eq sR a)) (by omega)

private noncomputable def eval_cmpLen_ne (lR : List (M_R.tm.Γ M_R.tm.k₀)) :
    ∀ (a w : ℕ), a ≠ w →
      EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate w ()) (List.replicate a ()) []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ lR)⟩
        (some (haltList (combTM p M_R M_enc) [false]))
        (a + w + lR.length + 4)
  | 0, 0, h => (h rfl).elim
  | a + 1, 0, _ => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] [] (List.replicate (a + 1) ()) []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ lR)⟩
        (some ⟨some (.inl .drainAcc), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] [] (List.replicate a ()) []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ lR)⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    have h2 := eval_drainAcc p M_R M_enc [] (Function.update (emptyR M_R) M_R.tm.k₀ lR) a
    have h3 := eval_drainLenW p M_R M_enc (Function.update (emptyR M_R) M_R.tm.k₀ lR) 0
    have h4 := eval_drainRK0 p M_R M_enc lR
    exact evalWeaken (evalTrans (evalTrans (evalTrans h1 h2) h3) h4) (by omega)
  | 0, w + 1, _ => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate (w + 1) ()) [] []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ lR)⟩
        (some ⟨some (.inl .drainAcc), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate w ()) [] []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ lR)⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    have h2 := eval_drainAcc p M_R M_enc (List.replicate w ()) (Function.update (emptyR M_R) M_R.tm.k₀ lR) 0
    have h3 := eval_drainLenW p M_R M_enc (Function.update (emptyR M_R) M_R.tm.k₀ lR) w
    have h4 := eval_drainRK0 p M_R M_enc lR
    exact evalWeaken (evalTrans (evalTrans (evalTrans h1 h2) h3) h4) (by omega)
  | a + 1, w + 1, h => by
    have h1 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate (w + 1) ()) (List.replicate (a + 1) ()) []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ lR)⟩
        (some ⟨some (.inl .cmpLen), .inl none,
          mkStk M_R M_enc [] [] [] [] [] [] [] (List.replicate w ()) (List.replicate a ()) []
            (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₀ lR)⟩)
        1 :=
      evalCombStep p M_R M_enc (by simp [combProg, mkStk, getOpt, List.replicate_succ])
    have h2 := eval_cmpLen_ne lR a w (by omega)
    exact evalWeaken (evalTrans h1 h2) (by omega)

private noncomputable def eval_finishR (b : Bool) :
    EvalsToInTime (combTM p M_R M_enc).step
      ⟨some (.inl .finishR), .inl none,
        mkStk M_R M_enc [] [] [] [] [] [] [] [] [] []
          (emptyEnc M_enc) (Function.update (emptyR M_R) M_R.tm.k₁ [M_R.outputAlphabet.invFun b])⟩
      (some (haltList (combTM p M_R M_enc) [b]))
      1 := by
  have hempty : Function.update (emptyR M_R) M_R.tm.k₁ ([] : List (M_R.tm.Γ M_R.tm.k₁)) =
      emptyR M_R := by
    funext k
    by_cases hk : k = M_R.tm.k₁
    · subst hk; simp [emptyR]
    · simp [Function.update_of_ne hk, emptyR]
  rw [haltList_combTM]
  refine evalCombStep p M_R M_enc ?_
  simp [combProg, mkStk, getOpt]
  rw [hempty]

/- ## Polynomial time bound and main assembly -/

private noncomputable def combTime : Polynomial ℕ :=
  let qEnc : Polynomial ℕ := Polynomial.X + Polynomial.C (tmPushBound M_enc.tm) * M_enc.time
  let qRIn : Polynomial ℕ := 2 * qEnc + 1 + Polynomial.X
  let qHornerVal : Polynomial ℕ := (p + 1).comp (qEnc + 1)
  let d := (p + 1).natDegree
  (2 * Polynomial.X + 2) +
  M_enc.time +
  (qEnc + 1) +
  (Polynomial.X + 1) +
  (Polynomial.X + 1) +
  (qEnc + 1) +
  Polynomial.C d * (qHornerVal * (3 * qEnc + 3) + 2) +
  (qEnc + 1) +
  (qHornerVal + Polynomial.X + qRIn + 5) +
  M_R.time.comp qRIn

private noncomputable def combComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List (List Bool) × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode
      (fun x => decide (x.2.length = p.eval (enc x.1).length + 1) && R (enc x.1, x.2)) where
  tm := combTM p M_R M_enc
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := combTime p M_R M_enc
  outputsFun x := by
    rcases x with ⟨H, w⟩
    change TM2OutputsInTime (combTM p M_R M_enc)
      (List.map id (bitEncode (H, w)))
      (some (List.map id (bitEncode (decide (w.length = p.eval (enc H).length + 1) && R (enc H, w)))))
      ((combTime p M_R M_enc).eval (bitEncode (H, w)).length)
    simp only [List.map_id, bitEncode_prod_eq, bitEncode_bool_eq]
    set eH := bitEncode H
    set eW := bitEncode w
    set eE := bitEncode (enc H)
    set N := (delimit eH ++ eW).length
    have hN : N = 2 * eH.length + 1 + eW.length := by
      simp [N]
    have heH_le : eH.length ≤ N := by omega
    have heW_le : eW.length ≤ N := by omega
    have hw_le : w.length ≤ N := by
      have hw3 : eW.length = 3 * w.length := bitEncode_listBool_length w
      omega
    -- Phase 1: undelH
    have p1 := eval_undelH p M_R M_enc eW eH []
    simp only [List.append_nil] at p1
    -- Phase 2: revHToEnc
    have p2 := eval_revHToEnc p M_R M_enc eW eH.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at p2
    have hEmptyEncInit : Function.update (emptyEnc M_enc) M_enc.tm.k₀ ([] : List (M_enc.tm.Γ M_enc.tm.k₀)) =
        emptyEnc M_enc := by
      funext k
      by_cases hk : k = M_enc.tm.k₀
      · subst hk; simp [emptyEnc]
      · simp [Function.update_of_ne hk, emptyEnc]
    rw [hEmptyEncInit] at p2
    -- Phase 3: run M_enc
    have hEncRun := M_enc.outputsFun H
    have hEncSim : EvalsToInTime (combTM p M_R M_enc).step
        (embedEncCfg p M_R M_enc eW (initList M_enc.tm (eH.map M_enc.inputAlphabet.invFun)))
        (some (embedEncCfg p M_R M_enc eW (haltList M_enc.tm (eE.map M_enc.outputAlphabet.invFun))))
        (M_enc.time.eval eH.length) :=
      ⟨⟨hEncRun.steps, sim_enc p M_R M_enc eW hEncRun.steps _ _ hEncRun.evals_in_steps⟩,
        hEncRun.steps_le_m⟩
    have hInitEncStk : (initList M_enc.tm (eH.map M_enc.inputAlphabet.invFun)).stk =
        Function.update (emptyEnc M_enc) M_enc.tm.k₀ (eH.map M_enc.inputAlphabet.invFun) := by
      funext k
      by_cases hk : k = M_enc.tm.k₀
      · subst hk; simp [initList]
      · simp [initList, emptyEnc, hk]
    have hHaltEncStk : (haltList M_enc.tm (eE.map M_enc.outputAlphabet.invFun)).stk =
        Function.update (emptyEnc M_enc) M_enc.tm.k₁ (eE.map M_enc.outputAlphabet.invFun) := by
      funext k
      by_cases hk : k = M_enc.tm.k₁
      · subst hk; simp [haltList]
      · simp [haltList, emptyEnc, hk]
    have p3 : EvalsToInTime (combTM p M_R M_enc).step
        ⟨some (.inr (.inl M_enc.tm.main)), .inr (.inl M_enc.tm.initialState),
          mkStk M_R M_enc eW [] [] [] [] [] [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₀ (eH.map M_enc.inputAlphabet.invFun))
            (emptyR M_R)⟩
        (some ⟨some (.inl .copyEnc), .inl none,
          mkStk M_R M_enc eW [] [] [] [] [] [] [] [] []
            (Function.update (emptyEnc M_enc) M_enc.tm.k₁ (eE.map M_enc.outputAlphabet.invFun))
            (emptyR M_R)⟩)
        (M_enc.time.eval eH.length) := by
      dsimp only [embedEncCfg] at hEncSim
      rw [hInitEncStk, hHaltEncStk] at hEncSim
      exact hEncSim
    -- Bound on eE.length and (enc H).length
    have heE_len_raw : eE.length ≤ eH.length + tmPushBound M_enc.tm * M_enc.time.eval eH.length := by
      have hlen := tm_outputs_length_le hEncRun
      simpa only [List.length_map, bitEncode, eE, eH] using hlen
    set qEnc : Polynomial ℕ := Polynomial.X + Polynomial.C (tmPushBound M_enc.tm) * M_enc.time
    have heE_le : eE.length ≤ qEnc.eval N := by
      have h1 : M_enc.time.eval eH.length ≤ M_enc.time.eval N := poly_eval_mono M_enc.time heH_le
      have h2 : tmPushBound M_enc.tm * M_enc.time.eval eH.length ≤
          tmPushBound M_enc.tm * M_enc.time.eval N := Nat.mul_le_mul_left _ h1
      simp only [qEnc, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    have hm_le_eE : (enc H).length ≤ eE.length := by
      have he3 : eE.length = 3 * (enc H).length := bitEncode_listBool_length (enc H)
      omega
    have hm_le : (enc H).length ≤ qEnc.eval N := le_trans hm_le_eE heE_le
    -- Phase 4: copyEnc
    have p4 := eval_copyEnc p M_R M_enc eW (enc H) [] []
    simp only [List.append_nil] at p4
    -- Phase 5: copyW
    have p5 := eval_copyW p M_R M_enc eE.reverse (List.replicate (enc H).length ()) w [] []
    simp only [List.append_nil] at p5
    -- Phase 6: revWToR
    have hEmptyRInit : Function.update (emptyR M_R) M_R.tm.k₀ ([] : List (M_R.tm.Γ M_R.tm.k₀)) =
        emptyR M_R := by
      funext k
      by_cases hk : k = M_R.tm.k₀
      · subst hk; simp [emptyR]
      · simp [Function.update_of_ne hk, emptyR]
    have p6 := eval_revWToR p M_R M_enc eE.reverse (List.replicate (enc H).length ())
      (List.replicate w.length ()) eW.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, hEmptyRInit] at p6
    -- Phase 7: revEncDelToR
    have p7 := eval_revEncDelToR p M_R M_enc (List.replicate (enc H).length ())
      (List.replicate w.length ()) eE.reverse (false :: eW)
    simp only [List.length_reverse, delimitRevAux_reverse, List.map_cons] at p7
    -- Phase 8: Horner evaluation
    have p8 := eval_hornerFrom p M_R M_enc (enc H).length (List.replicate w.length ())
      (Function.update (emptyR M_R) M_R.tm.k₀ ((delimit eE ++ eW).map M_R.inputAlphabet.invFun))
      (p + 1).natDegree le_rfl
    simp only [Nat.sub_self, hornerEval] at p8
    -- Phase 9: clearLenEnc
    have p9 := eval_clearLenEnc p M_R M_enc (List.replicate w.length ())
      (List.replicate ((p + 1).eval (enc H).length) ())
      (Function.update (emptyR M_R) M_R.tm.k₀ ((delimit eE ++ eW).map M_R.inputAlphabet.invFun))
      (enc H).length
    -- Combine phases 1..9
    have p19 := evalTrans (evalTrans (evalTrans (evalTrans (evalTrans (evalTrans (evalTrans (evalTrans
      p1 p2) p3) p4) p5) p6) p7) p8) p9
    -- Bounds on qRIn and qHornerVal
    set qRIn : Polynomial ℕ := 2 * qEnc + 1 + Polynomial.X
    have hRIn_le : (delimit eE ++ eW).length ≤ qRIn.eval N := by
      simp only [qRIn, List.length_append, length_delimit, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
      omega
    set qHornerVal : Polynomial ℕ := (p + 1).comp (qEnc + 1)
    have hHorner_le : (p + 1).eval ((enc H).length + 1) ≤ qHornerVal.eval N := by
      have hq : (qEnc + 1).eval N = qEnc.eval N + 1 := by simp
      have hcomp : qHornerVal.eval N = (p + 1).eval ((qEnc + 1).eval N) := Polynomial.eval_comp
      rw [hcomp, hq]
      exact poly_eval_mono (p + 1) (Nat.add_le_add_right hm_le 1)
    have hHorner_val_le : (p + 1).eval (enc H).length ≤ qHornerVal.eval N :=
      le_trans (poly_eval_mono (p + 1) (Nat.le_succ _)) hHorner_le
    have hTimeEnc_le : M_enc.time.eval eH.length ≤ M_enc.time.eval N :=
      poly_eval_mono M_enc.time heH_le
    have hTimeR_le : M_R.time.eval (delimit eE ++ eW).length ≤ (M_R.time.comp qRIn).eval N := by
      rw [Polynomial.eval_comp]
      exact poly_eval_mono M_R.time hRIn_le
    have hTargetEq : (p + 1).eval (enc H).length = p.eval (enc H).length + 1 := by
      simp
    have hcombTime_eq : (combTime p M_R M_enc).eval N =
        (2 * N + 2) +
        M_enc.time.eval N +
        (qEnc.eval N + 1) +
        (N + 1) +
        (N + 1) +
        (qEnc.eval N + 1) +
        (p + 1).natDegree * (qHornerVal.eval N * (3 * qEnc.eval N + 3) + 2) +
        (qEnc.eval N + 1) +
        (qHornerVal.eval N + N + qRIn.eval N + 5) +
        (M_R.time.comp qRIn).eval N := by
      simp [combTime, qEnc, qRIn, qHornerVal]
    have hHornerSteps_le :
        (p + 1).natDegree * ((p + 1).eval ((enc H).length + 1) * (3 * (enc H).length + 3) + 2) ≤
        (p + 1).natDegree * (qHornerVal.eval N * (3 * qEnc.eval N + 3) + 2) := by
      refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 2)
      exact Nat.mul_le_mul hHorner_le (by omega)
    -- Now branch on whether w.length = p.eval (enc H).length + 1
    by_cases hlenEq : w.length = p.eval (enc H).length + 1
    · have hEq' : (p + 1).eval (enc H).length = w.length := by omega
      have hOutBool : (decide (w.length = p.eval (enc H).length + 1) && R (enc H, w)) =
          R (enc H, w) := by
        simp [hlenEq]
      rw [hOutBool]
      -- Phase 10a: cmpLen (equal)
      have p10 := eval_cmpLen_eq p M_R M_enc
        (Function.update (emptyR M_R) M_R.tm.k₀ ((delimit eE ++ eW).map M_R.inputAlphabet.invFun))
        w.length
      rw [hEq'] at p19
      -- Phase 11a: run M_R
      have hRRun := M_R.outputsFun (enc H, w)
      have hRSim : EvalsToInTime (combTM p M_R M_enc).step
          (embedRCfg p M_R M_enc (initList M_R.tm ((delimit eE ++ eW).map M_R.inputAlphabet.invFun)))
          (some (embedRCfg p M_R M_enc (haltList M_R.tm [M_R.outputAlphabet.invFun (R (enc H, w))])))
          (M_R.time.eval (delimit eE ++ eW).length) :=
        ⟨⟨hRRun.steps, sim_R p M_R M_enc hRRun.steps _ _ hRRun.evals_in_steps⟩,
          hRRun.steps_le_m⟩
      have hInitRStk : (initList M_R.tm ((delimit eE ++ eW).map M_R.inputAlphabet.invFun)).stk =
          Function.update (emptyR M_R) M_R.tm.k₀ ((delimit eE ++ eW).map M_R.inputAlphabet.invFun) := by
        funext k
        by_cases hk : k = M_R.tm.k₀
        · subst hk; simp [initList]
        · simp [initList, emptyR, hk]
      have hHaltRStk : (haltList M_R.tm [M_R.outputAlphabet.invFun (R (enc H, w))]).stk =
          Function.update (emptyR M_R) M_R.tm.k₁ [M_R.outputAlphabet.invFun (R (enc H, w))] := by
        funext k
        by_cases hk : k = M_R.tm.k₁
        · subst hk; simp [haltList]
        · simp [haltList, emptyR, hk]
      have p11 : EvalsToInTime (combTM p M_R M_enc).step
          ⟨some (.inr (.inr M_R.tm.main)), .inr (.inr M_R.tm.initialState),
            mkStk M_R M_enc [] [] [] [] [] [] [] [] [] [] (emptyEnc M_enc)
              (Function.update (emptyR M_R) M_R.tm.k₀ ((delimit eE ++ eW).map M_R.inputAlphabet.invFun))⟩
          (some ⟨some (.inl .finishR), .inl none,
            mkStk M_R M_enc [] [] [] [] [] [] [] [] [] [] (emptyEnc M_enc)
              (Function.update (emptyR M_R) M_R.tm.k₁ [M_R.outputAlphabet.invFun (R (enc H, w))])⟩)
          (M_R.time.eval (delimit eE ++ eW).length) := by
        dsimp only [embedRCfg] at hRSim
        rw [hInitRStk, hHaltRStk] at hRSim
        exact hRSim
      -- Phase 12a: finishR
      have p12 := eval_finishR p M_R M_enc (R (enc H, w))
      have pAll := evalTrans (evalTrans (evalTrans p19 p10) p11) p12
      unfold TM2OutputsInTime
      rw [initList_combTM]
      refine evalWeaken pAll ?_
      rw [hcombTime_eq]
      omega
    · have hNe' : (p + 1).eval (enc H).length ≠ w.length := by omega
      have hOutBool : (decide (w.length = p.eval (enc H).length + 1) && R (enc H, w)) = false := by
        simp [hlenEq]
      rw [hOutBool]
      -- Phase 10b: cmpLen (not equal) -> drain -> halt [false]
      have p10 := eval_cmpLen_ne p M_R M_enc
        ((delimit eE ++ eW).map M_R.inputAlphabet.invFun)
        ((p + 1).eval (enc H).length) w.length hNe'
      have pAll := evalTrans p19 p10
      unfold TM2OutputsInTime
      rw [initList_combTM]
      refine evalWeaken pAll ?_
      simp only [List.length_map]
      rw [hcombTime_eq]
      omega

end Machine

end OMA.PneNPR1H2R2H2R3H2R1H2R1H2R1H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro p R enc ⟨M_R⟩ ⟨M_enc⟩
  exact ⟨OMA.PneNPR1H2R2H2R3H2R1H2R1H2R1H3.combComputable p M_R M_enc⟩
