import OMAReductions.R_nexp_vs_conexp_R1

open OMA.S_nexp_vs_conexp
open OMA.R_nexp_vs_conexp_R1
open Turing StateTransition

namespace OMA.P_nexp_vs_conexp_R1_H3

/-! ### Bit-vector, Horner, and Reachability helpers -/

private def bits (len r : ℕ) : List Bool :=
  List.ofFn fun i : Fin len => r.testBit i.val

private lemma bits_length (len r : ℕ) : (bits len r).length = len := by
  simp [bits]

private lemma bits_zero (r : ℕ) : bits 0 r = [] := by
  simp [bits]

private lemma bits_succ (len r : ℕ) :
    bits (len + 1) r = decide (r % 2 = 1) :: bits len (r / 2) := by
  refine List.ext_getElem ?_ ?_
  · simp [bits]
  · intro i h1 h2
    cases i with
    | zero =>
      simp only [bits, List.getElem_ofFn, List.getElem_cons_zero]
      exact Nat.testBit_zero r
    | succ j =>
      simp only [bits, List.getElem_ofFn, List.getElem_cons_succ]
      rw [Nat.testBit_div_two]

private lemma bits_inj {len a b : ℕ} (ha : a < 2 ^ len) (hb : b < 2 ^ len)
    (heq : bits len a = bits len b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < len
  · have h := congrArg (fun l => l[i]?) heq
    simp only [bits, List.getElem?_ofFn, dif_pos hi, Option.some.injEq] at h
    exact h
  · have hle : 2 ^ len ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hle),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hle)]

private def fromBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * fromBits bs

private lemma fromBits_lt (z : List Bool) : fromBits z < 2 ^ z.length := by
  induction z with
  | nil => simp [fromBits]
  | cons b bs ih =>
    simp only [fromBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma bits_fromBits (z : List Bool) : bits z.length (fromBits z) = z := by
  induction z with
  | nil => simp [bits]
  | cons b bs ih =>
    rw [List.length_cons, bits_succ]
    have hdiv : fromBits (b :: bs) / 2 = fromBits bs := by
      cases b with
      | false => simp [fromBits]
      | true => simp [fromBits]; omega
    have hmod : decide (fromBits (b :: bs) % 2 = 1) = b := by
      cases b <;> simp [fromBits]
    rw [hdiv, hmod, ih]

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private def hornerAux (q : Polynomial ℕ) (d m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerAux q d m k * m + q.coeff (d - k)

private lemma hornerAux_eq_sum (q : Polynomial ℕ) (d m k : ℕ) (hk : k ≤ d + 1) :
    hornerAux q d m k = ∑ i ∈ Finset.range k, q.coeff (d + 1 - k + i) * m ^ i := by
  induction k with
  | zero => simp [hornerAux]
  | succ k ih =>
    rw [hornerAux, ih (by omega), Finset.sum_mul, Finset.sum_range_succ', pow_zero, mul_one,
      Nat.add_zero, show d + 1 - (k + 1) = d - k by omega]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_assoc, show d + 1 - k + i = d - k + (i + 1) by omega]

private lemma hornerAux_eval (q : Polynomial ℕ) (d m : ℕ) (hd : q.natDegree ≤ d) :
    hornerAux q d m (d + 1) = q.eval m := by
  rw [hornerAux_eq_sum q d m (d + 1) le_rfl, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  refine Finset.sum_congr rfl fun i _ => by simp

private lemma hornerAux_le_eval_succ (q : Polynomial ℕ) (d m k : ℕ)
    (hd : q.natDegree ≤ d) (hk : k ≤ d + 1) :
    hornerAux q d m k ≤ q.eval (m + 1) := by
  rw [hornerAux_eq_sum q d m k hk, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  let s := d + 1 - k
  have h1 : (∑ i ∈ Finset.range k, q.coeff (s + i) * m ^ i) ≤
      ∑ i ∈ Finset.range k, q.coeff (s + i) * (m + 1) ^ (s + i) := by
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
    calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
      _ ≤ (m + 1) ^ (s + i) := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_add_left i s)
  refine h1.trans ?_
  have h2 : (∑ i ∈ Finset.range k, q.coeff (s + i) * (m + 1) ^ (s + i)) =
      ∑ j ∈ Finset.Ico s (d + 1), q.coeff j * (m + 1) ^ j := by
    rw [show d + 1 = s + k by omega, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [h2]
  exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)

private def ReachesIn {α : Type*} (f : α → Option α) (a : α) (b : Option α) (m : ℕ) : Prop :=
  ∃ k ≤ m, (flip bind f)^[k] (some a) = b

private def Reaches {α : Type*} (f : α → Option α) (a b : α) : Prop :=
  ∃ k, (flip bind f)^[k] (some a) = some b

private lemma ReachesIn.refl {α : Type*} (f : α → Option α) (a : α) :
    ReachesIn f a (some a) 0 :=
  ⟨0, le_rfl, rfl⟩

private lemma ReachesIn.step {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    ReachesIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

private lemma ReachesIn.trans {α : Type*} {f : α → Option α} {m₁ m₂ : ℕ} {a b : α} {c : Option α}
    (h₁ : ReachesIn f a (some b) m₁) (h₂ : ReachesIn f b c m₂) :
    ReachesIn f a c (m₁ + m₂) := by
  rcases h₁ with ⟨k₁, hk₁, he₁⟩
  rcases h₂ with ⟨k₂, hk₂, he₂⟩
  refine ⟨k₂ + k₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, he₁, he₂]

private lemma ReachesIn.mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : ReachesIn f a b m₁) (hle : m₁ ≤ m₂) :
    ReachesIn f a b m₂ := by
  rcases h with ⟨k, hk, he⟩
  exact ⟨k, hk.trans hle, he⟩

private lemma ReachesIn.toReaches {α : Type*} {f : α → Option α} {a b : α} {m : ℕ}
    (h : ReachesIn f a (some b) m) : Reaches f a b :=
  let ⟨k, _, he⟩ := h; ⟨k, he⟩

private noncomputable def ReachesIn.toEvalsToInTime {α : Type*} {f : α → Option α}
    {a : α} {b : Option α} {m : ℕ} (h : ReachesIn f a b m) :
    EvalsToInTime f a b m :=
  ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩

private lemma reaches_of_reaches {α : Type*} {f : α → Option α} {a b h : α}
    (hstop : f h = none) (hab : Reaches f a b) :
    Reaches f a h ↔ Reaches f b h := by
  rcases hab with ⟨k, hk⟩
  constructor
  · rintro ⟨t, ht⟩
    by_cases hlt : t < k
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hnone : (flip bind f)^[k] (some a) = none := by
        rw [hu, Nat.add_comm (t + 1), Function.iterate_add_apply, Function.iterate_succ_apply', ht]
        change (flip bind f)^[u] (f h) = none
        rw [hstop]
        exact Function.iterate_fixed rfl u
      rw [hnone] at hk
      cases hk
    · have hle : k ≤ t := Nat.le_of_not_lt hlt
      refine ⟨t - k, ?_⟩
      have h1 : t = (t - k) + k := by omega
      rw [h1, Function.iterate_add_apply, hk] at ht
      exact ht
  · rintro ⟨t, ht⟩
    refine ⟨t + k, ?_⟩
    rw [Function.iterate_add_apply, hk, ht]

private lemma not_reaches_of_loop {α : Type*} {f : α → Option α} {a h : α}
    (hloop : f a = some a) (hstop : f h = none) : ¬ Reaches f a h := by
  have hfix : ∀ k, (flip bind f)^[k] (some a) = some a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact hloop
  rintro ⟨t, ht⟩
  rw [hfix t] at ht
  have heq : a = h := Option.some.inj ht
  rw [heq, hstop] at hloop
  cases hloop

/-! ### Reusable Op Machine Engine over Two Submachines `(ML, MR)` + 17 Bool Stacks -/

private inductive AuxK : Type
  | kInp | kM | kN | kJ | kP | kBL | kBR | kRemZ | kCurZ | kSCnt
  | kBud | kWBuf | kZBuf | kT1 | kT2 | kT3 | kT4
  deriving DecidableEq

open AuxK

private instance : Fintype AuxK where
  elems := ⟨([AuxK.kInp, .kM, .kN, .kJ, .kP, .kBL, .kBR, .kRemZ, .kCurZ, .kSCnt,
    .kBud, .kWBuf, .kZBuf, .kT1, .kT2, .kT3, .kT4] : List AuxK), by decide⟩
  complete x := by cases x <;> decide

private def auxOfFin (i : Fin 17) : AuxK :=
  match i.val with
  | 0 => .kInp | 1 => .kM | 2 => .kN | 3 => .kJ | 4 => .kP | 5 => .kBL | 6 => .kBR
  | 7 => .kRemZ | 8 => .kCurZ | 9 => .kSCnt | 10 => .kBud | 11 => .kWBuf | 12 => .kZBuf
  | 13 => .kT1 | 14 => .kT2 | 15 => .kT3 | _ => .kT4

private def auxIdx : AuxK → ℕ
  | .kInp => 0 | .kM => 1 | .kN => 2 | .kJ => 3 | .kP => 4 | .kBL => 5 | .kBR => 6
  | .kRemZ => 7 | .kCurZ => 8 | .kSCnt => 9 | .kBud => 10 | .kWBuf => 11 | .kZBuf => 12
  | .kT1 => 13 | .kT2 => 14 | .kT3 => 15 | .kT4 => 16

private lemma auxIdx_auxOfFin (i : Fin 17) : auxIdx (auxOfFin i) = i.val := by
  fin_cases i <;> rfl

private lemma auxIdx_lt (k : AuxK) : auxIdx k < 17 := by
  cases k <;> decide

private lemma auxOfFin_auxIdx (k : AuxK) : auxOfFin ⟨auxIdx k, auxIdx_lt k⟩ = k := by
  cases k <;> rfl

private lemma auxK_sum (f : AuxK → ℕ) :
    (∑ i : AuxK, f i) =
      f kInp + f kM + f kN + f kJ + f kP + f kBL + f kBR + f kRemZ + f kCurZ + f kSCnt +
      f kBud + f kWBuf + f kZBuf + f kT1 + f kT2 + f kT3 + f kT4 := by
  change ([kInp, kM, kN, kJ, kP, kBL, kBR, kRemZ, kCurZ, kSCnt,
    kBud, kWBuf, kZBuf, kT1, kT2, kT3, kT4].map f).sum = _
  simp [Nat.add_assoc]

private inductive Op (PC : Type) : Type
  | clear (k : AuxK) (next : PC)
  | move (src dst : AuxK) (next : PC)
  | copy (src dst tmp : AuxK) (next : PC)
  | double (src tmp : AuxK) (next : PC)
  | pushN (k : AuxK) (b : Bool) (c : ℕ) (next : PC)
  | branchPop (k : AuxK) (onNone onFalse onTrue : PC)
  | movePop (src dst : AuxK) (onNone onSome : PC)
  | popTwo (k1 k2 : AuxK) (onBoth onOnly1 onOnly2 onNone : PC)
  | halveBit (src tmp out : AuxK) (next : PC)
  | emitPairL (zStk wStk : AuxK) (next : PC)
  | emitPairR (zStk wStk : AuxK) (next : PC)
  | callL
  | callR
  | haltAccept
  | fail

private abbrev CombK (ML MR : FinTM2) : Type := ML.K ⊕ (MR.K ⊕ AuxK)

private abbrev CombΓ (ML MR : FinTM2) : CombK ML MR → Type :=
  fun k => Sum.casesOn k ML.Γ (fun k' => Sum.casesOn k' MR.Γ (fun _ => Bool))

private abbrev SubΛ (M : FinTM2) : Type :=
  M.Λ ⊕ (Fin 3 ⊕ Fin (@Fintype.card M.K M.kFin))

private abbrev CombΛ (ML MR : FinTM2) (PC : Type) : Type :=
  (PC × Fin 2) ⊕ (SubΛ ML ⊕ (SubΛ MR ⊕ (Fin 17 ⊕ Unit)))

private abbrev Combσ (ML MR : FinTM2) : Type := ML.σ × MR.σ × Option Bool

private abbrev pcL {ML MR : FinTM2} {PC : Type} (p : PC) (ph : Fin 2 := 0) : CombΛ ML MR PC :=
  Sum.inl (p, ph)

private abbrev simLL {ML MR : FinTM2} {PC : Type} (l : ML.Λ) : CombΛ ML MR PC :=
  Sum.inr (Sum.inl (Sum.inl l))

private abbrev checkLVarL {ML MR : FinTM2} {PC : Type} : CombΛ ML MR PC :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl 0)))

private abbrev checkLK1L {ML MR : FinTM2} {PC : Type} : CombΛ ML MR PC :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl 1)))

private abbrev clearBudLL {ML MR : FinTM2} {PC : Type} : CombΛ ML MR PC :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl 2)))

private abbrev checkLEmptyL {ML MR : FinTM2} {PC : Type}
    (i : Fin (@Fintype.card ML.K ML.kFin)) : CombΛ ML MR PC :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr i)))

private abbrev simRL {ML MR : FinTM2} {PC : Type} (l : MR.Λ) : CombΛ ML MR PC :=
  Sum.inr (Sum.inr (Sum.inl (Sum.inl l)))

private abbrev checkRVarL {ML MR : FinTM2} {PC : Type} : CombΛ ML MR PC :=
  Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl 0))))

private abbrev checkRK1L {ML MR : FinTM2} {PC : Type} : CombΛ ML MR PC :=
  Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl 1))))

private abbrev clearBudRL {ML MR : FinTM2} {PC : Type} : CombΛ ML MR PC :=
  Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl 2))))

private abbrev checkREmptyL {ML MR : FinTM2} {PC : Type}
    (i : Fin (@Fintype.card MR.K MR.kFin)) : CombΛ ML MR PC :=
  Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr i))))

private abbrev finClearL {ML MR : FinTM2} {PC : Type} (i : Fin 17) : CombΛ ML MR PC :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))

private abbrev failL {ML MR : FinTM2} {PC : Type} : CombΛ ML MR PC :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))

private abbrev auxKey {ML MR : FinTM2} (k : AuxK) : CombK ML MR :=
  Sum.inr (Sum.inr k)

private def pushNStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (x : Γ k) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | c + 1, q => TM2.Stmt.push k (fun _ => x) (pushNStmt k x c q)

private lemma stepAux_pushNStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (x : Γ k) (c : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushNStmt k x c q) v S =
      TM2.stepAux q v (Function.update (β := fun k => List (Γ k)) S k (List.replicate c x ++ S k)) := by
  induction c generalizing S with
  | zero => simp [pushNStmt]
  | succ c ih =>
    simp only [pushNStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self]
    congr 1
    funext k'
    by_cases hk : k' = k
    · subst hk; simp [List.replicate_succ']
    · simp [hk]

private def liftStmtL (ML MR : FinTM2) (PC : Type) :
    TM2.Stmt ML.Γ ML.Λ ML.σ → TM2.Stmt (CombΓ ML MR) (CombΛ ML MR PC) (Combσ ML MR)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftStmtL ML MR PC q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2.1, v.2.2)) (liftStmtL ML MR PC q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2.1, v.2.2)) (liftStmtL ML MR PC q)
  | .load f q => .load (fun v => (f v.1, v.2.1, v.2.2)) (liftStmtL ML MR PC q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmtL ML MR PC q₁) (liftStmtL ML MR PC q₂)
  | .goto f =>
      .pop (auxKey kBud) (fun v o => (v.1, v.2.1, o))
        (.branch (fun v => v.2.2.isSome)
          (.goto (fun v => simLL (f v.1)))
          (.goto (fun _ => failL)))
  | .halt => .goto (fun _ => checkLVarL)

private def liftStmtR (ML MR : FinTM2) (PC : Type) :
    TM2.Stmt MR.Γ MR.Λ MR.σ → TM2.Stmt (CombΓ ML MR) (CombΛ ML MR PC) (Combσ ML MR)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (liftStmtR ML MR PC q)
  | .peek k f q =>
      .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmtR ML MR PC q)
  | .pop k f q =>
      .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmtR ML MR PC q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftStmtR ML MR PC q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftStmtR ML MR PC q₁) (liftStmtR ML MR PC q₂)
  | .goto f =>
      .pop (auxKey kBud) (fun v o => (v.1, v.2.1, o))
        (.branch (fun v => v.2.2.isSome)
          (.goto (fun v => simRL (f v.2.1)))
          (.goto (fun _ => failL)))
  | .halt => .goto (fun _ => checkRVarL)

private noncomputable def compileOp (ML MR : FinTM2)
    (eL : ML.Γ ML.k₀ ≃ Bool) (eL' : ML.Γ ML.k₁ ≃ Bool)
    (eR : MR.Γ MR.k₀ ≃ Bool) (eR' : MR.Γ MR.k₁ ≃ Bool)
    {PC : Type} (prog : PC → Op PC) (retL retR : PC) :
    CombΛ ML MR PC → TM2.Stmt (CombΓ ML MR) (CombΛ ML MR PC) (Combσ ML MR)
  | Sum.inl (p, ph) =>
      match prog p, ph with
      | .clear k next, _ =>
          .pop (auxKey k) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.goto (fun _ => pcL p 0))
              (.goto (fun _ => pcL next 0)))
      | .move src dst next, _ =>
          .pop (auxKey src) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (auxKey dst) (fun v => v.2.2.getD false)
                (.goto (fun _ => pcL p 0)))
              (.goto (fun _ => pcL next 0)))
      | .copy src dst tmp _, 0 =>
          .pop (auxKey src) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (auxKey dst) (fun v => v.2.2.getD false)
                (.push (auxKey tmp) (fun v => v.2.2.getD false)
                  (.goto (fun _ => pcL p 0))))
              (.goto (fun _ => pcL p 1)))
      | .copy src _ tmp next, 1 =>
          .pop (auxKey tmp) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (auxKey src) (fun v => v.2.2.getD false)
                (.goto (fun _ => pcL p 1)))
              (.goto (fun _ => pcL next 0)))
      | .double src tmp _, 0 =>
          .pop (auxKey src) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (auxKey tmp) (fun _ => true)
                (.push (auxKey tmp) (fun _ => true)
                  (.goto (fun _ => pcL p 0))))
              (.goto (fun _ => pcL p 1)))
      | .double src tmp next, 1 =>
          .pop (auxKey tmp) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (auxKey src) (fun _ => true)
                (.goto (fun _ => pcL p 1)))
              (.goto (fun _ => pcL next 0)))
      | .pushN k b c next, _ =>
          pushNStmt (auxKey k) b c (.goto (fun _ => pcL next 0))
      | .branchPop k onNone onFalse onTrue, _ =>
          .pop (auxKey k) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.branch (fun v => v.2.2.getD false)
                (.goto (fun _ => pcL onTrue 0))
                (.goto (fun _ => pcL onFalse 0)))
              (.goto (fun _ => pcL onNone 0)))
      | .movePop src dst onNone onSome, _ =>
          .pop (auxKey src) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (auxKey dst) (fun v => v.2.2.getD false)
                (.goto (fun _ => pcL onSome 0)))
              (.goto (fun _ => pcL onNone 0)))
      | .popTwo k1 k2 onBoth onOnly1 onOnly2 onNone, _ =>
          .pop (auxKey k1) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.pop (auxKey k2) (fun v o => (v.1, v.2.1, o))
                (.branch (fun v => v.2.2.isSome)
                  (.goto (fun _ => pcL onBoth 0))
                  (.goto (fun _ => pcL onOnly1 0))))
              (.pop (auxKey k2) (fun v o => (v.1, v.2.1, o))
                (.branch (fun v => v.2.2.isSome)
                  (.goto (fun _ => pcL onOnly2 0))
                  (.goto (fun _ => pcL onNone 0)))))
      | .halveBit src tmp out _, 0 =>
          .pop (auxKey src) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.pop (auxKey src) (fun v o => (v.1, v.2.1, o))
                (.branch (fun v => v.2.2.isSome)
                  (.push (auxKey tmp) (fun _ => true)
                    (.goto (fun _ => pcL p 0)))
                  (.push (auxKey out) (fun _ => true)
                    (.goto (fun _ => pcL p 1)))))
              (.push (auxKey out) (fun _ => false)
                (.goto (fun _ => pcL p 1))))
      | .halveBit src tmp _ next, 1 =>
          .pop (auxKey tmp) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (auxKey src) (fun _ => true)
                (.goto (fun _ => pcL p 1)))
              (.goto (fun _ => pcL next 0)))
      | .emitPairL _ wStk _, 0 =>
          .pop (auxKey wStk) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (Sum.inl ML.k₀) (fun v => eL.symm (v.2.2.getD false))
                (.goto (fun _ => pcL p 0)))
              (.push (Sum.inl ML.k₀) (fun _ => eL.symm true)
                (.push (Sum.inl ML.k₀) (fun _ => eL.symm false)
                  (.goto (fun _ => pcL p 1)))))
      | .emitPairL zStk _ next, 1 =>
          .pop (auxKey zStk) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (Sum.inl ML.k₀) (fun v => eL.symm (v.2.2.getD false))
                (.push (Sum.inl ML.k₀) (fun v => eL.symm (v.2.2.getD false))
                  (.goto (fun _ => pcL p 1))))
              (.goto (fun _ => pcL next 0)))
      | .emitPairR _ wStk _, 0 =>
          .pop (auxKey wStk) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (Sum.inr (Sum.inl MR.k₀)) (fun v => eR.symm (v.2.2.getD false))
                (.goto (fun _ => pcL p 0)))
              (.push (Sum.inr (Sum.inl MR.k₀)) (fun _ => eR.symm true)
                (.push (Sum.inr (Sum.inl MR.k₀)) (fun _ => eR.symm false)
                  (.goto (fun _ => pcL p 1)))))
      | .emitPairR zStk _ next, 1 =>
          .pop (auxKey zStk) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.push (Sum.inr (Sum.inl MR.k₀)) (fun v => eR.symm (v.2.2.getD false))
                (.push (Sum.inr (Sum.inl MR.k₀)) (fun v => eR.symm (v.2.2.getD false))
                  (.goto (fun _ => pcL p 1))))
              (.goto (fun _ => pcL next 0)))
      | .callL, _ =>
          .pop (auxKey kBud) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.goto (fun _ => simLL ML.main))
              (.goto (fun _ => failL)))
      | .callR, _ =>
          .pop (auxKey kBud) (fun v o => (v.1, v.2.1, o))
            (.branch (fun v => v.2.2.isSome)
              (.goto (fun _ => simRL MR.main))
              (.goto (fun _ => failL)))
      | .haltAccept, _ => .goto (fun _ => finClearL 0)
      | .fail, _ => .goto (fun _ => failL)
  | Sum.inr (Sum.inl (Sum.inl l)) => liftStmtL ML MR PC (ML.m l)
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl 0))) =>
      letI := Classical.decEq ML.σ
      .branch (fun v => decide (v.1 = ML.initialState))
        (.goto (fun _ => checkLK1L))
        (.goto (fun _ => failL))
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl 1))) =>
      letI := Classical.decEq (Option (ML.Γ ML.k₁))
      letI := ML.kFin
      have hpos : 0 < Fintype.card ML.K := Fintype.card_pos_iff.mpr ⟨ML.k₀⟩
      .pop (Sum.inl ML.k₁) (fun v o => (v.1, v.2.1, some (decide (o = some (eL'.symm true)))))
        (.branch (fun v => v.2.2.getD false)
          (.pop (Sum.inl ML.k₁) (fun v o => (v.1, v.2.1, some o.isNone))
            (.branch (fun v => v.2.2.getD false)
              (.goto (fun _ => checkLEmptyL ⟨0, hpos⟩))
              (.goto (fun _ => failL))))
          (.goto (fun _ => failL)))
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl 2))) =>
      .pop (auxKey kBud) (fun v o => (v.1, v.2.1, o))
        (.branch (fun v => v.2.2.isSome)
          (.goto (fun _ => clearBudLL))
          (.goto (fun _ => pcL retL 0)))
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr i))) =>
      letI := ML.kFin
      .pop (Sum.inl ((Fintype.equivFin ML.K).symm i)) (fun v o => (v.1, v.2.1, some o.isNone))
        (.branch (fun v => v.2.2.getD false)
          (if h : i.val + 1 < Fintype.card ML.K then
            .goto (fun _ => checkLEmptyL ⟨i.val + 1, h⟩)
          else
            .goto (fun _ => clearBudLL))
          (.goto (fun _ => failL)))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl l))) => liftStmtR ML MR PC (MR.m l)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl 0)))) =>
      letI := Classical.decEq MR.σ
      .branch (fun v => decide (v.2.1 = MR.initialState))
        (.goto (fun _ => checkRK1L))
        (.goto (fun _ => failL))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl 1)))) =>
      letI := Classical.decEq (Option (MR.Γ MR.k₁))
      letI := MR.kFin
      have hpos : 0 < Fintype.card MR.K := Fintype.card_pos_iff.mpr ⟨MR.k₀⟩
      .pop (Sum.inr (Sum.inl MR.k₁))
        (fun v o => (v.1, v.2.1, some (decide (o = some (eR'.symm true)))))
        (.branch (fun v => v.2.2.getD false)
          (.pop (Sum.inr (Sum.inl MR.k₁)) (fun v o => (v.1, v.2.1, some o.isNone))
            (.branch (fun v => v.2.2.getD false)
              (.goto (fun _ => checkREmptyL ⟨0, hpos⟩))
              (.goto (fun _ => failL))))
          (.goto (fun _ => failL)))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl 2)))) =>
      .pop (auxKey kBud) (fun v o => (v.1, v.2.1, o))
        (.branch (fun v => v.2.2.isSome)
          (.goto (fun _ => clearBudRL))
          (.goto (fun _ => pcL retR 0)))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr i)))) =>
      letI := MR.kFin
      .pop (Sum.inr (Sum.inl ((Fintype.equivFin MR.K).symm i)))
        (fun v o => (v.1, v.2.1, some o.isNone))
        (.branch (fun v => v.2.2.getD false)
          (if h : i.val + 1 < Fintype.card MR.K then
            .goto (fun _ => checkREmptyL ⟨i.val + 1, h⟩)
          else
            .goto (fun _ => clearBudRL))
          (.goto (fun _ => failL)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) =>
      .pop (auxKey (auxOfFin i)) (fun v o => (v.1, v.2.1, o))
        (.branch (fun v => v.2.2.isSome)
          (.goto (fun _ => finClearL i))
          (if h : i.val + 1 < 17 then
            .goto (fun _ => finClearL ⟨i.val + 1, h⟩)
          else
            .push (auxKey kInp) (fun _ => true)
              (.load (fun _ => (ML.initialState, MR.initialState, none)) .halt)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .goto (fun _ => failL)

private noncomputable def opTM (ML MR : FinTM2)
    (eL : ML.Γ ML.k₀ ≃ Bool) (eL' : ML.Γ ML.k₁ ≃ Bool)
    (eR : MR.Γ MR.k₀ ≃ Bool) (eR' : MR.Γ MR.k₁ ≃ Bool)
    {PC : Type} [Fintype PC] (prog : PC → Op PC) (startPC retL retR : PC) : FinTM2 where
  K := CombK ML MR
  kDecidableEq := @instDecidableEqSum _ _ ML.kDecidableEq
    (@instDecidableEqSum _ _ MR.kDecidableEq inferInstance)
  kFin := @instFintypeSum _ _ ML.kFin (@instFintypeSum _ _ MR.kFin inferInstance)
  k₀ := auxKey kInp
  k₁ := auxKey kInp
  Γ := CombΓ ML MR
  Λ := CombΛ ML MR PC
  main := pcL startPC 0
  ΛFin := @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ (@instFintypeSum _ _ ML.ΛFin inferInstance)
      (@instFintypeSum _ _ (@instFintypeSum _ _ MR.ΛFin inferInstance) inferInstance))
  σ := Combσ ML MR
  initialState := (ML.initialState, MR.initialState, none)
  σFin := @instFintypeProd _ _ ML.σFin (@instFintypeProd _ _ MR.σFin inferInstance)
  Γk₀Fin := inferInstance
  m := compileOp ML MR eL eL' eR eR' prog retL retR

/-! ### Stack representation and generic Op execution lemmas -/

private def mkStk (ML MR : FinTM2)
    (SL : ∀ k : ML.K, List (ML.Γ k))
    (SR : ∀ k : MR.K, List (MR.Γ k))
    (A : AuxK → List Bool) : ∀ k : CombK ML MR, List (CombΓ ML MR k)
  | Sum.inl k => SL k
  | Sum.inr (Sum.inl k) => SR k
  | Sum.inr (Sum.inr i) => A i

private abbrev nilL (ML : FinTM2) : ∀ k : ML.K, List (ML.Γ k) := fun _ => []
private abbrev nilR (MR : FinTM2) : ∀ k : MR.K, List (MR.Γ k) := fun _ => []
private abbrev nilA : AuxK → List Bool := fun _ => []

private lemma update_mkStk_L (ML MR : FinTM2)
    (SL : ∀ k : ML.K, List (ML.Γ k)) (SR : ∀ k : MR.K, List (MR.Γ k))
    (A : AuxK → List Bool) (k : ML.K) (l : List (ML.Γ k)) :
    Function.update (β := fun k => List (CombΓ ML MR k)) (mkStk ML MR SL SR A) (Sum.inl k) l =
      mkStk ML MR (@Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq SL k l) SR A := by
  let _ := ML.kDecidableEq
  let _ := MR.kDecidableEq
  funext x
  rcases x with x | x | x
  · by_cases hx : x = k
    · subst hx; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, hx]
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma update_mkStk_R (ML MR : FinTM2)
    (SL : ∀ k : ML.K, List (ML.Γ k)) (SR : ∀ k : MR.K, List (MR.Γ k))
    (A : AuxK → List Bool) (k : MR.K) (l : List (MR.Γ k)) :
    Function.update (β := fun k => List (CombΓ ML MR k))
        (mkStk ML MR SL SR A) (Sum.inr (Sum.inl k)) l =
      mkStk ML MR SL (@Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq SR k l) A := by
  let _ := ML.kDecidableEq
  let _ := MR.kDecidableEq
  funext x
  rcases x with x | x | x
  · simp [Function.update, mkStk]
  · by_cases hx : x = k
    · subst hx; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, hx]
  · simp [Function.update, mkStk]

private lemma update_mkStk_A (ML MR : FinTM2)
    (SL : ∀ k : ML.K, List (ML.Γ k)) (SR : ∀ k : MR.K, List (MR.Γ k))
    (A : AuxK → List Bool) (i : AuxK) (l : List Bool) :
    Function.update (β := fun k => List (CombΓ ML MR k))
        (mkStk ML MR SL SR A) (auxKey i) l =
      mkStk ML MR SL SR (Function.update A i l) := by
  let _ := ML.kDecidableEq
  let _ := MR.kDecidableEq
  funext x
  rcases x with x | x | x
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · by_cases hx : x = i
    · subst hx; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, hx]

section OpLemmas

variable (ML MR : FinTM2)
  (eL : ML.Γ ML.k₀ ≃ Bool) (eL' : ML.Γ ML.k₁ ≃ Bool)
  (eR : MR.Γ MR.k₀ ≃ Bool) (eR' : MR.Γ MR.k₁ ≃ Bool)
  {PC : Type} [Fintype PC] (prog : PC → Op PC) (startPC retL retR : PC)

private noncomputable abbrev TM := opTM ML MR eL eL' eR eR' prog startPC retL retR

private def mcfg (l : CombΛ ML MR PC) (o : Option Bool) (A : AuxK → List Bool) :
    (TM ML MR eL eL' eR eR' prog startPC retL retR).Cfg :=
  ⟨some l, (ML.initialState, MR.initialState, o), mkStk ML MR (nilL ML) (nilR MR) A⟩

private def mcfgFull (l : CombΛ ML MR PC) (v : Combσ ML MR)
    (SL : ∀ k : ML.K, List (ML.Γ k)) (SR : ∀ k : MR.K, List (MR.Γ k))
    (A : AuxK → List Bool) :
    (TM ML MR eL eL' eR eR' prog startPC retL retR).Cfg :=
  ⟨some l, v, mkStk ML MR SL SR A⟩

private lemma TM_step (l : CombΛ ML MR PC) (v : Combσ ML MR)
    (SL : ∀ k : ML.K, List (ML.Γ k)) (SR : ∀ k : MR.K, List (MR.Γ k))
    (A : AuxK → List Bool) :
    (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR l v SL SR A) =
      some (@TM2.stepAux (CombK ML MR) (CombΓ ML MR) (CombΛ ML MR PC) (Combσ ML MR)
        (@instDecidableEqSum _ _ ML.kDecidableEq
          (@instDecidableEqSum _ _ MR.kDecidableEq inferInstance))
        (compileOp ML MR eL eL' eR eR' prog retL retR l) v (mkStk ML MR SL SR A)) :=
  rfl

private lemma fail_loop (v : Combσ ML MR) (SL : ∀ k : ML.K, List (ML.Γ k))
    (SR : ∀ k : MR.K, List (MR.Γ k)) (A : AuxK → List Bool) :
    (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v SL SR A) =
      some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v SL SR A) :=
  rfl

private lemma not_reaches_fail (v : Combσ ML MR) (SL : ∀ k : ML.K, List (ML.Γ k))
    (SR : ∀ k : MR.K, List (MR.Γ k)) (A : AuxK → List Bool) (s : List Bool) :
    ¬ Reaches (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v SL SR A)
      (haltList (TM ML MR eL eL' eR eR' prog startPC retL retR) s) :=
  not_reaches_of_loop (fail_loop ML MR eL eL' eR eR' prog startPC retL retR v SL SR A) rfl

private lemma initList_eq (input : List Bool) :
    initList (TM ML MR eL eL' eR eR' prog startPC retL retR) input =
      mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL startPC 0) none
        (Function.update nilA kInp input) := by
  refine congrArg (TM2.Cfg.mk (some (pcL startPC 0)) (ML.initialState, MR.initialState, none)) ?_
  funext k
  rcases k with k | k | i
  · simp [TM, opTM, mkStk]
  · simp [TM, opTM, mkStk]
  · by_cases hi : i = kInp
    · subst hi; simp [TM, opTM, mkStk, Function.update]; rfl
    · simp [TM, opTM, mkStk, Function.update, hi]

private lemma haltList_eq (out : List Bool) :
    haltList (TM ML MR eL eL' eR eR' prog startPC retL retR) out =
      ⟨none, (ML.initialState, MR.initialState, none),
        mkStk ML MR (nilL ML) (nilR MR) (Function.update nilA kInp out)⟩ := by
  refine congrArg (TM2.Cfg.mk none (ML.initialState, MR.initialState, none)) ?_
  funext k
  rcases k with k | k | i
  · simp [TM, opTM, mkStk]
  · simp [TM, opTM, mkStk]
  · by_cases hi : i = kInp
    · subst hi; simp [TM, opTM, mkStk, Function.update]; rfl
    · simp [TM, opTM, mkStk, Function.update, hi]

private lemma eval_failPC (p : PC) (hp : prog p = .fail) (o : Option Bool) (A : AuxK → List Bool) :
    ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR failL o A)) 1 := by
  refine ReachesIn.step ?_
  change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
    (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
  rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mcfg]; rfl

private lemma eval_clear (p next : PC) (k : AuxK) (hp : prog p = .clear k next)
    (o : Option Bool) (A : AuxK → List Bool) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o'
        (Function.update A k [])))
      ((A k).length + 1) := by
  generalize hxs : A k = xs
  induction xs generalizing o A with
  | nil =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update A k [] = A := by
      funext i; by_cases h : i = k <;> simp [Function.update, h, hxs]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
    rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hxs, hupd, mcfg]; rfl
  | cons b bs ih =>
    have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) (some b)
          (Function.update A k bs)) := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hxs, mcfg]; rfl
    obtain ⟨o', hr⟩ := ih (some b) (Function.update A k bs) (by simp)
    rw [Function.update_idem] at hr
    exact ⟨o', ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩

private lemma eval_move (p next : PC) (src dst : AuxK) (hne : src ≠ dst)
    (hp : prog p = .move src dst next) (o : Option Bool) (A : AuxK → List Bool) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o'
        (Function.update (Function.update A src []) dst ((A src).reverse ++ A dst))))
      ((A src).length + 1) := by
  generalize hxs : A src = xs
  induction xs generalizing o A with
  | nil =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update (Function.update A src []) dst ([] ++ A dst) = A := by
      funext i
      by_cases h1 : i = dst
      · subst h1; simp [Function.update]
      · by_cases h2 : i = src
        · subst h2; simp [Function.update, h1, hxs]
        · simp [Function.update, h1, h2]
    have hupd0 : Function.update A src [] = A := by
      funext i; by_cases h : i = src <;> simp [Function.update, h, hxs]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
    rw [TM_step]
    simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hxs, hupd0, mcfg]; rfl
  | cons b bs ih =>
    have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) (some b)
          (Function.update (Function.update A src bs) dst (b :: A dst))) := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hxs, hne.symm, mcfg]; rfl
    let A' := Function.update (Function.update A src bs) dst (b :: A dst)
    have hA'src : A' src = bs := by simp [A', Function.update, hne]
    obtain ⟨o', hr⟩ := ih (some b) A' hA'src
    have hA'eq : Function.update (Function.update A' src []) dst (bs.reverse ++ A' dst) =
        Function.update (Function.update A src []) dst ((b :: bs).reverse ++ A dst) := by
      funext i
      by_cases h1 : i = dst
      · subst h1; simp [A', Function.update]
      · by_cases h2 : i = src
        · subst h2; simp [A', Function.update]
        · simp [A', Function.update, h1, h2]
    rw [hA'eq] at hr
    exact ⟨o', ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩

private lemma eval_copy_ph1 (p next : PC) (src dst tmp : AuxK) (h1 : src ≠ tmp)
    (hp : prog p = .copy src dst tmp next) (o : Option Bool) (A : AuxK → List Bool) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o'
        (Function.update (Function.update A tmp []) src ((A tmp).reverse ++ A src))))
      ((A tmp).length + 1) := by
  generalize hxs : A tmp = xs
  induction xs generalizing o A with
  | nil =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update (Function.update A tmp []) src ([] ++ A src) = A := by
      funext i
      by_cases ha : i = src
      · subst ha; simp [Function.update]
      · by_cases hb : i = tmp
        · subst hb; simp [Function.update, ha, hxs]
        · simp [Function.update, ha, hb]
    have hupd0 : Function.update A tmp [] = A := by
      funext i; by_cases h : i = tmp <;> simp [Function.update, h, hxs]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) _ _ _ _) = _
    rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hxs, hupd0, mcfg]; rfl
  | cons b bs ih =>
    have hs : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) (some b)
          (Function.update (Function.update A tmp bs) src (b :: A src))) := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) _ _ _ _) = _
      rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hxs, h1, mcfg]; rfl
    let A' := Function.update (Function.update A tmp bs) src (b :: A src)
    obtain ⟨o', hr⟩ := ih (some b) A' (by simp [A', Function.update, h1.symm])
    have heq : Function.update (Function.update A' tmp []) src (bs.reverse ++ A' src) =
        Function.update (Function.update A tmp []) src ((b :: bs).reverse ++ A src) := by
      funext i
      by_cases ha : i = src
      · subst ha; simp [A', Function.update]
      · by_cases hb : i = tmp
        · subst hb; simp [Function.update, ha]
        · simp [A', Function.update, ha, hb]
    rw [heq] at hr
    exact ⟨o', ((ReachesIn.step hs).trans hr).mono (by simp; omega)⟩

private lemma eval_copy_ph0 (p next : PC) (src dst tmp : AuxK)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (hp : prog p = .copy src dst tmp next) (o : Option Bool) (A : AuxK → List Bool) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o'
        (Function.update (Function.update (Function.update A src []) dst ((A src).reverse ++ A dst))
          tmp ((A src).reverse ++ A tmp))))
      ((A src).length + 1) := by
  generalize hxs : A src = xs
  induction xs generalizing o A with
  | nil =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update (Function.update (Function.update A src []) dst ([] ++ A dst))
        tmp ([] ++ A tmp) = A := by
      funext i
      by_cases ht : i = tmp
      · subst ht; simp [Function.update]
      · by_cases hd : i = dst
        · subst hd; simp [Function.update, ht]
        · by_cases hs : i = src
          · subst hs; simp [Function.update, ht, hd, hxs]
          · simp [Function.update, ht, hd, hs]
    have hupd0 : Function.update A src [] = A := by
      funext i; by_cases h : i = src <;> simp [Function.update, h, hxs]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
    rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hxs, hupd0, mcfg]; rfl
  | cons b bs ih =>
    let A' := Function.update (Function.update (Function.update A src bs) dst (b :: A dst))
      tmp (b :: A tmp)
    have hs : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) (some b) A') := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hxs, A',
        h1.symm, h2.symm, h3.symm, mcfg]; rfl
    obtain ⟨o', hr⟩ := ih (some b) A' (by simp [A', Function.update, h1, h2])
    have heq : Function.update (Function.update (Function.update A' src []) dst (bs.reverse ++ A' dst))
        tmp (bs.reverse ++ A' tmp) =
        Function.update (Function.update (Function.update A src []) dst ((b :: bs).reverse ++ A dst))
          tmp ((b :: bs).reverse ++ A tmp) := by
      funext i
      by_cases ht : i = tmp
      · subst ht; simp [A', Function.update]
      · by_cases hd : i = dst
        · subst hd; simp [A', Function.update, ht]
        · by_cases hsrc : i = src
          · subst hsrc; simp [Function.update, ht, hd]
          · simp [A', Function.update, ht, hd, hsrc]
    rw [heq] at hr
    exact ⟨o', ((ReachesIn.step hs).trans hr).mono (by simp; omega)⟩

private lemma eval_copy (p next : PC) (src dst tmp : AuxK)
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (hp : prog p = .copy src dst tmp next) (o : Option Bool) (A : AuxK → List Bool)
    (htmp : A tmp = []) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o'
        (Function.update A dst ((A src).reverse ++ A dst))))
      (2 * (A src).length + 2) := by
  obtain ⟨o1, s1⟩ := eval_copy_ph0 ML MR eL eL' eR eR' prog startPC retL retR p next src dst tmp
    h1 h2 h3 hp o A
  let A1 := Function.update (Function.update (Function.update A src []) dst ((A src).reverse ++ A dst))
    tmp ((A src).reverse ++ A tmp)
  obtain ⟨o2, s2⟩ := eval_copy_ph1 ML MR eL eL' eR eR' prog startPC retL retR p next src dst tmp
    h2 hp o1 A1
  have hA1tmp : A1 tmp = (A src).reverse := by simp [A1, htmp]
  have heq : Function.update (Function.update A1 tmp []) src ((A1 tmp).reverse ++ A1 src) =
      Function.update A dst ((A src).reverse ++ A dst) := by
    funext i
    by_cases hs : i = src
    · subst hs; simp [A1, Function.update, h1, h2, htmp]
    · by_cases ht : i = tmp
      · subst ht; simp [Function.update, hs, h3.symm, htmp]
      · by_cases hd : i = dst
        · subst hd; simp [A1, Function.update, hs, ht]
        · simp [A1, Function.update, hs, ht, hd]
  rw [heq] at s2
  refine ⟨o2, (s1.trans s2).mono ?_⟩
  rw [hA1tmp, List.length_reverse]
  omega

private lemma eval_double_ph0 (p next : PC) (src tmp : AuxK) (hne : src ≠ tmp)
    (hp : prog p = .double src tmp next) (o : Option Bool) (A : AuxK → List Bool) (a b : ℕ)
    (hsrc : A src = List.replicate a true) (htmp : A tmp = List.replicate b true) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o'
        (Function.update (Function.update A src []) tmp (List.replicate (2 * a + b) true))))
      (a + 1) := by
  induction a generalizing b o A with
  | zero =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update (Function.update A src []) tmp (List.replicate (2 * 0 + b) true) = A := by
      funext i
      by_cases ht : i = tmp
      · subst ht; simp [Function.update, htmp]
      · by_cases hs : i = src
        · subst hs; simp [Function.update, ht, hsrc]
        · simp [Function.update, ht, hs]
    have hupd0 : Function.update A src [] = A := by
      funext i; by_cases h : i = src <;> simp [Function.update, h, hsrc]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
    rw [hupd, TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, hupd0, mcfg]; rfl
  | succ a ih =>
    let A' := Function.update (Function.update A src (List.replicate a true))
      tmp (List.replicate (b + 2) true)
    have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) (some true) A') := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, htmp, A',
        hne.symm, List.replicate_succ, mcfg]; rfl
    obtain ⟨o', hr⟩ := ih (some true) A' (b + 2)
      (by simp [A', Function.update, hne]) (by simp [A'])
    have heq : Function.update (Function.update A' src []) tmp (List.replicate (2 * a + (b + 2)) true) =
        Function.update (Function.update A src []) tmp (List.replicate (2 * (a + 1) + b) true) := by
      funext i
      by_cases ht : i = tmp
      · subst ht; simp [Function.update, show 2 * a + (b + 2) = 2 * (a + 1) + b by omega]
      · by_cases hs : i = src
        · subst hs; simp [Function.update, ht]
        · simp [A', Function.update, ht, hs]
    rw [heq] at hr
    exact ⟨o', ((ReachesIn.step h1).trans hr).mono (by omega)⟩

private lemma eval_double_ph1 (p next : PC) (src tmp : AuxK) (hne : src ≠ tmp)
    (hp : prog p = .double src tmp next) (o : Option Bool) (A : AuxK → List Bool) (a b : ℕ)
    (hsrc : A src = List.replicate a true) (htmp : A tmp = List.replicate b true) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o'
        (Function.update (Function.update A tmp []) src (List.replicate (a + b) true))))
      (b + 1) := by
  induction b generalizing a o A with
  | zero =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update (Function.update A tmp []) src (List.replicate (a + 0) true) = A := by
      funext i
      by_cases hs : i = src
      · subst hs; simp [Function.update, hsrc]
      · by_cases ht : i = tmp
        · subst ht; simp [Function.update, hs, htmp]
        · simp [Function.update, hs, ht]
    have hupd0 : Function.update A tmp [] = A := by
      funext i; by_cases h : i = tmp <;> simp [Function.update, h, htmp]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) _ _ _ _) = _
    rw [hupd, TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, htmp, hupd0, mcfg]; rfl
  | succ b ih =>
    let A' := Function.update (Function.update A tmp (List.replicate b true))
      src (List.replicate (a + 1) true)
    have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) (some true) A') := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, htmp, A',
        hne, List.replicate_succ, mcfg]; rfl
    obtain ⟨o', hr⟩ := ih (some true) A' (a + 1)
      (by simp [A']) (by simp [A', Function.update, hne.symm])
    have heq : Function.update (Function.update A' tmp []) src (List.replicate (a + 1 + b) true) =
        Function.update (Function.update A tmp []) src (List.replicate (a + (b + 1)) true) := by
      funext i
      by_cases hs : i = src
      · subst hs; simp [Function.update, show a + 1 + b = a + (b + 1) by omega]
      · by_cases ht : i = tmp
        · subst ht; simp [Function.update, hs]
        · simp [A', Function.update, hs, ht]
    rw [heq] at hr
    exact ⟨o', ((ReachesIn.step h1).trans hr).mono (by omega)⟩

private lemma eval_double (p next : PC) (src tmp : AuxK) (hne : src ≠ tmp)
    (hp : prog p = .double src tmp next) (o : Option Bool) (A : AuxK → List Bool) (a : ℕ)
    (hsrc : A src = List.replicate a true) (htmp : A tmp = []) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o'
        (Function.update A src (List.replicate (2 * a) true))))
      (3 * a + 2) := by
  obtain ⟨o1, s1⟩ := eval_double_ph0 ML MR eL eL' eR eR' prog startPC retL retR p next src tmp
    hne hp o A a 0 hsrc (by simpa using htmp)
  let A1 := Function.update (Function.update A src []) tmp (List.replicate (2 * a + 0) true)
  obtain ⟨o2, s2⟩ := eval_double_ph1 ML MR eL eL' eR eR' prog startPC retL retR p next src tmp
    hne hp o1 A1 0 (2 * a) (by simp [A1, hne]) (by simp [A1])
  have heq : Function.update (Function.update A1 tmp []) src (List.replicate (0 + 2 * a) true) =
      Function.update A src (List.replicate (2 * a) true) := by
    funext i
    by_cases hs : i = src
    · subst hs; simp [Function.update]
    · by_cases ht : i = tmp
      · subst ht; simp [Function.update, hs, htmp]
      · simp [A1, Function.update, hs, ht]
  rw [heq] at s2
  exact ⟨o2, (s1.trans s2).mono (by omega)⟩

private lemma eval_pushN (p next : PC) (k : AuxK) (b : Bool) (c : ℕ)
    (hp : prog p = .pushN k b c next) (o : Option Bool) (A : AuxK → List Bool) :
    ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o
        (Function.update A k (List.replicate c b ++ A k)))) 1 := by
  refine ReachesIn.step ?_
  change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
    (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
  rw [TM_step]
  simp [compileOp, hp, stepAux_pushNStmt, TM2.stepAux, mkStk, update_mkStk_A, mcfg]; rfl

private lemma eval_branchPop_nil (p onNone onFalse onTrue : PC) (k : AuxK)
    (hp : prog p = .branchPop k onNone onFalse onTrue) (o : Option Bool) (A : AuxK → List Bool)
    (hk : A k = []) :
    ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL onNone 0) none A)) 1 := by
  refine ReachesIn.step ?_
  have hupd : Function.update A k [] = A := by
    funext i; by_cases h : i = k <;> simp [Function.update, h, hk]
  change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
    (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
  rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hk, hupd, mcfg]; rfl

private lemma eval_branchPop_cons (p onNone onFalse onTrue : PC) (k : AuxK)
    (hp : prog p = .branchPop k onNone onFalse onTrue) (o : Option Bool) (A : AuxK → List Bool)
    (b : Bool) (bs : List Bool) (hk : A k = b :: bs) :
    ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR
        (pcL (if b then onTrue else onFalse) 0) (some b) (Function.update A k bs))) 1 := by
  refine ReachesIn.step ?_
  change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
    (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
  rw [TM_step]
  cases b <;>
    (simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hk, mcfg]; rfl)

private lemma eval_movePop_nil (p onNone onSome : PC) (src dst : AuxK)
    (hp : prog p = .movePop src dst onNone onSome) (o : Option Bool) (A : AuxK → List Bool)
    (hsrc : A src = []) :
    ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL onNone 0) none A)) 1 := by
  refine ReachesIn.step ?_
  have hupd : Function.update A src [] = A := by
    funext i; by_cases h : i = src <;> simp [Function.update, h, hsrc]
  change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
    (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
  rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, hupd, mcfg]; rfl

private lemma eval_movePop_cons (p onNone onSome : PC) (src dst : AuxK) (hne : src ≠ dst)
    (hp : prog p = .movePop src dst onNone onSome) (o : Option Bool) (A : AuxK → List Bool)
    (b : Bool) (bs : List Bool) (hsrc : A src = b :: bs) :
    ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL onSome 0) (some b)
        (Function.update (Function.update A src bs) dst (b :: A dst)))) 1 := by
  refine ReachesIn.step ?_
  change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
    (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
  rw [TM_step]
  simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, hne.symm, mcfg]; rfl

private lemma eval_popTwo (p onBoth onOnly1 onOnly2 onNone : PC) (k1 k2 : AuxK) (hne : k1 ≠ k2)
    (hp : prog p = .popTwo k1 k2 onBoth onOnly1 onOnly2 onNone)
    (o : Option Bool) (A : AuxK → List Bool) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR
        (pcL (match A k1, A k2 with
          | _ :: _, _ :: _ => onBoth
          | _ :: _, [] => onOnly1
          | [], _ :: _ => onOnly2
          | [], [] => onNone) 0)
        o' (Function.update (Function.update A k1 (A k1).tail) k2 (A k2).tail))) 1 := by
  cases h1 : A k1 with
  | nil =>
    cases h2 : A k2 with
    | nil =>
      refine ⟨none, ReachesIn.step ?_⟩
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, h1, h2, hne.symm, mcfg]; rfl
    | cons b2 bs2 =>
      refine ⟨some b2, ReachesIn.step ?_⟩
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, h1, h2, hne.symm, mcfg]; rfl
  | cons b1 bs1 =>
    cases h2 : A k2 with
    | nil =>
      refine ⟨none, ReachesIn.step ?_⟩
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, h1, h2, hne.symm, mcfg]; rfl
    | cons b2 bs2 =>
      refine ⟨some b2, ReachesIn.step ?_⟩
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, h1, h2, hne.symm, mcfg]; rfl

private lemma eval_halveBit_ph0 (p next : PC) (src tmp out : AuxK)
    (h1 : src ≠ tmp) (h2 : src ≠ out) (h3 : tmp ≠ out)
    (hp : prog p = .halveBit src tmp out next) (o : Option Bool) (A : AuxK → List Bool)
    (n m : ℕ) (hsrc : A src = List.replicate n true) (htmp : A tmp = List.replicate m true) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o'
        (Function.update (Function.update (Function.update A src []) tmp
          (List.replicate (n / 2 + m) true)) out (decide (n % 2 = 1) :: A out))))
      (n / 2 + 1) := by
  match n with
  | 0 =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update (Function.update (Function.update A src []) tmp
        (List.replicate (0 / 2 + m) true)) out (decide (0 % 2 = 1) :: A out) =
        Function.update A out (false :: A out) := by
      funext i
      by_cases ho : i = out
      · subst ho; simp [Function.update]
      · by_cases ht : i = tmp
        · subst ht; simp [Function.update, ho, htmp]
        · by_cases hs : i = src
          · subst hs; simp [Function.update, ho, ht, hsrc]
          · simp [Function.update, ho, ht, hs]
    rw [hupd]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
    rw [TM_step]
    have hupd2 : Function.update (Function.update A src []) out (false :: A out) =
        Function.update A out (false :: A out) := by
      funext i
      by_cases ho : i = out
      · subst ho; simp [Function.update]
      · by_cases hs : i = src
        · subst hs; simp [Function.update, ho, hsrc]
        · simp [Function.update, ho, hs]
    simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, h2.symm, hupd2, mcfg]; rfl
  | 1 =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update (Function.update (Function.update A src []) tmp
        (List.replicate (1 / 2 + m) true)) out (decide (1 % 2 = 1) :: A out) =
        Function.update (Function.update A src []) out (true :: A out) := by
      funext i
      by_cases ho : i = out
      · subst ho; simp [Function.update]
      · by_cases ht : i = tmp
        · subst ht; simp [Function.update, ho, htmp, h1.symm]
        · by_cases hs : i = src
          · subst hs; simp [Function.update, ho, ht]
          · simp [Function.update, ho, ht, hs]
    rw [hupd]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
    rw [TM_step]
    simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, h2.symm, mcfg]; rfl
  | n + 2 =>
    let A' := Function.update (Function.update A src (List.replicate n true))
      tmp (List.replicate (m + 1) true)
    have hs : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) (some true) A') := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, htmp, A',
        h1.symm, List.replicate_succ, mcfg]; rfl
    obtain ⟨o', hr⟩ := eval_halveBit_ph0 p next src tmp out h1 h2 h3 hp (some true) A' n (m + 1)
      (by simp [A', Function.update, h1]) (by simp [A'])
    have heq : Function.update (Function.update (Function.update A' src []) tmp
        (List.replicate (n / 2 + (m + 1)) true)) out (decide (n % 2 = 1) :: A' out) =
        Function.update (Function.update (Function.update A src []) tmp
          (List.replicate ((n + 2) / 2 + m) true)) out (decide ((n + 2) % 2 = 1) :: A out) := by
      funext i
      by_cases ho : i = out
      · subst ho
        simp [A', Function.update, h2.symm, h3.symm, show (n + 2) % 2 = n % 2 by omega]
      · by_cases ht : i = tmp
        · subst ht; simp [Function.update, ho, show n / 2 + (m + 1) = (n + 2) / 2 + m by omega]
        · by_cases hsrc' : i = src
          · subst hsrc'; simp [Function.update, ho, ht]
          · simp [A', Function.update, ho, ht, hsrc']
    rw [heq] at hr
    exact ⟨o', ((ReachesIn.step hs).trans hr).mono (by omega)⟩
termination_by n

private lemma eval_halveBit_ph1 (p next : PC) (src tmp out : AuxK) (hne : src ≠ tmp)
    (hp : prog p = .halveBit src tmp out next) (o : Option Bool) (A : AuxK → List Bool)
    (a b : ℕ) (hsrc : A src = List.replicate a true) (htmp : A tmp = List.replicate b true) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o'
        (Function.update (Function.update A tmp []) src (List.replicate (a + b) true))))
      (b + 1) := by
  induction b generalizing a o A with
  | zero =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update (Function.update A tmp []) src (List.replicate (a + 0) true) = A := by
      funext i
      by_cases hs : i = src
      · subst hs; simp [Function.update, hsrc]
      · by_cases ht : i = tmp
        · subst ht; simp [Function.update, hs, htmp]
        · simp [Function.update, hs, ht]
    have hupd0 : Function.update A tmp [] = A := by
      funext i; by_cases h : i = tmp <;> simp [Function.update, h, htmp]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) _ _ _ _) = _
    rw [hupd, TM_step]; simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, htmp, hupd0, mcfg]; rfl
  | succ b ih =>
    let A' := Function.update (Function.update A tmp (List.replicate b true))
      src (List.replicate (a + 1) true)
    have hs : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) (some true) A') := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1) _ _ _ _) = _
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hsrc, htmp, A',
        hne, List.replicate_succ, mcfg]; rfl
    obtain ⟨o', hr⟩ := ih (some true) A' (a + 1)
      (by simp [A']) (by simp [A', Function.update, hne.symm])
    have heq : Function.update (Function.update A' tmp []) src (List.replicate (a + 1 + b) true) =
        Function.update (Function.update A tmp []) src (List.replicate (a + (b + 1)) true) := by
      funext i
      by_cases hsrc' : i = src
      · subst hsrc'; simp [Function.update, show a + 1 + b = a + (b + 1) by omega]
      · by_cases ht : i = tmp
        · subst ht; simp [Function.update, hsrc']
        · simp [A', Function.update, hsrc', ht]
    rw [heq] at hr
    exact ⟨o', ((ReachesIn.step hs).trans hr).mono (by omega)⟩

private lemma eval_halveBit (p next : PC) (src tmp out : AuxK)
    (h1 : src ≠ tmp) (h2 : src ≠ out) (h3 : tmp ≠ out)
    (hp : prog p = .halveBit src tmp out next) (o : Option Bool) (A : AuxK → List Bool) (n : ℕ)
    (hsrc : A src = List.replicate n true) (htmp : A tmp = []) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0) o'
        (Function.update (Function.update A src (List.replicate (n / 2) true)) out
          (decide (n % 2 = 1) :: A out))))
      (n + 2) := by
  obtain ⟨o1, s1⟩ := eval_halveBit_ph0 ML MR eL eL' eR eR' prog startPC retL retR p next src tmp out
    h1 h2 h3 hp o A n 0 hsrc (by simpa using htmp)
  let A1 := Function.update (Function.update (Function.update A src []) tmp
    (List.replicate (n / 2 + 0) true)) out (decide (n % 2 = 1) :: A out)
  obtain ⟨o2, s2⟩ := eval_halveBit_ph1 ML MR eL eL' eR eR' prog startPC retL retR p next src tmp out
    h1 hp o1 A1 0 (n / 2) (by simp [A1, h1, h2]) (by simp [A1, h3])
  have heq : Function.update (Function.update A1 tmp []) src (List.replicate (0 + n / 2) true) =
      Function.update (Function.update A src (List.replicate (n / 2) true)) out
        (decide (n % 2 = 1) :: A out) := by
    funext i
    by_cases hs : i = src
    · subst hs; simp [Function.update, h2]
    · by_cases ht : i = tmp
      · subst ht; simp [Function.update, hs, h3, htmp]
      · by_cases ho : i = out
        · subst ho; simp [A1, Function.update, hs, ht]
        · simp [A1, Function.update, hs, ht, ho]
  rw [heq] at s2
  exact ⟨o2, (s1.trans s2).mono (by omega)⟩

private def initLStk (ML : FinTM2) (s : List (ML.Γ ML.k₀)) : ∀ k : ML.K, List (ML.Γ k) :=
  (initList ML s).stk

private lemma update_initLStk (ML : FinTM2) (s s' : List (ML.Γ ML.k₀)) :
    @Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq (initLStk ML s) ML.k₀ s' =
      initLStk ML s' := by
  let _ := ML.kDecidableEq
  funext k
  by_cases hk : k = ML.k₀
  · subst hk; simp [Function.update, initLStk, initList]
  · simp [Function.update, initLStk, initList, hk]

private lemma initLStk_k0 (ML : FinTM2) (s : List (ML.Γ ML.k₀)) :
    initLStk ML s ML.k₀ = s := by
  simp [initLStk, initList]

private lemma initLStk_nil (ML : FinTM2) : initLStk ML [] = nilL ML := by
  funext k
  dsimp [initLStk, initList, nilL]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma eval_emitPairL (p next : PC) (zStk wStk : AuxK) (hne : zStk ≠ wStk)
    (hp : prog p = .emitPairL zStk wStk next) (o : Option Bool) (A : AuxK → List Bool)
    (z w : List Bool) (hz : A zStk = z.reverse) (hw : A wStk = w.reverse) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0)
        (ML.initialState, MR.initialState, o')
        (initLStk ML ((pair z w).map eL.symm)) (nilR MR)
        (Function.update (Function.update A wStk []) zStk [])))
      (w.length + z.length + 2) := by
  have hph0 : ∀ (ws acc : List Bool) (o0 : Option Bool) (A0 : AuxK → List Bool),
      A0 wStk = ws →
      ∃ o1, ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
          (ML.initialState, MR.initialState, o0) (initLStk ML (acc.map eL.symm)) (nilR MR) A0)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1)
          (ML.initialState, MR.initialState, o1)
          (initLStk ML ((false :: true :: (ws.reverse ++ acc)).map eL.symm)) (nilR MR)
          (Function.update A0 wStk [])))
        (ws.length + 1) := by
    intro ws
    induction ws with
    | nil =>
      intro acc o0 A0 hA0
      refine ⟨none, ReachesIn.step ?_⟩
      have hupd : Function.update A0 wStk [] = A0 := by
        funext i; by_cases h : i = wStk <;> simp [Function.update, h, hA0]
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, update_mkStk_L,
        initLStk_k0, update_initLStk, hA0, hupd, mcfgFull]; rfl
    | cons b bs ih =>
      intro acc o0 A0 hA0
      have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
            (ML.initialState, MR.initialState, o0) (initLStk ML (acc.map eL.symm)) (nilR MR) A0) =
          some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
            (ML.initialState, MR.initialState, some b)
            (initLStk ML ((b :: acc).map eL.symm)) (nilR MR) (Function.update A0 wStk bs)) := by
        rw [TM_step]
        simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, update_mkStk_L,
          initLStk_k0, update_initLStk, hA0, mcfgFull]; rfl
      obtain ⟨o1, hr⟩ := ih (b :: acc) (some b) (Function.update A0 wStk bs) (by simp)
      rw [Function.update_idem] at hr
      have hrev : bs.reverse ++ b :: acc = (b :: bs).reverse ++ acc := by simp
      rw [hrev] at hr
      exact ⟨o1, ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩
  have hph1 : ∀ (zs acc : List Bool) (o0 : Option Bool) (A0 : AuxK → List Bool),
      A0 zStk = zs →
      ∃ o1, ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1)
          (ML.initialState, MR.initialState, o0) (initLStk ML (acc.map eL.symm)) (nilR MR) A0)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0)
          (ML.initialState, MR.initialState, o1)
          (initLStk ML (((zs.reverse.flatMap fun b => [b, b]) ++ acc).map eL.symm)) (nilR MR)
          (Function.update A0 zStk [])))
        (zs.length + 1) := by
    intro zs
    induction zs with
    | nil =>
      intro acc o0 A0 hA0
      refine ⟨none, ReachesIn.step ?_⟩
      have hupd : Function.update A0 zStk [] = A0 := by
        funext i; by_cases h : i = zStk <;> simp [Function.update, h, hA0]
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hA0, hupd, mcfgFull]; rfl
    | cons b bs ih =>
      intro acc o0 A0 hA0
      have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1)
            (ML.initialState, MR.initialState, o0) (initLStk ML (acc.map eL.symm)) (nilR MR) A0) =
          some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1)
            (ML.initialState, MR.initialState, some b)
            (initLStk ML ((b :: b :: acc).map eL.symm)) (nilR MR) (Function.update A0 zStk bs)) := by
        rw [TM_step]
        simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, update_mkStk_L,
          initLStk_k0, update_initLStk, hA0, mcfgFull]; rfl
      obtain ⟨o1, hr⟩ := ih (b :: b :: acc) (some b) (Function.update A0 zStk bs) (by simp)
      rw [Function.update_idem] at hr
      have hfm : bs.reverse.flatMap (fun c => [c, c]) ++ b :: b :: acc =
          (b :: bs).reverse.flatMap (fun c => [c, c]) ++ acc := by simp
      rw [hfm] at hr
      exact ⟨o1, ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩
  obtain ⟨o1, s1⟩ := hph0 w.reverse [] o A hw
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at s1
  obtain ⟨o2, s2⟩ := hph1 z.reverse (false :: true :: w) o1 (Function.update A wStk [])
    (by simp [Function.update, hne, hz])
  simp only [List.reverse_reverse, List.length_reverse] at s2
  have hpair : (z.flatMap fun b => [b, b]) ++ false :: true :: w = pair z w := by simp [pair]
  rw [hpair] at s2
  have hinit0 : mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A =
      mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
        (ML.initialState, MR.initialState, o) (initLStk ML (([] : List Bool).map eL.symm))
        (nilR MR) A := by
    rw [List.map_nil, initLStk_nil]; rfl
  rw [hinit0]
  exact ⟨o2, (s1.trans s2).mono (by omega)⟩

private lemma eval_emitPairR (p next : PC) (zStk wStk : AuxK) (hne : zStk ≠ wStk)
    (hp : prog p = .emitPairR zStk wStk next) (o : Option Bool) (A : AuxK → List Bool)
    (z w : List Bool) (hz : A zStk = z.reverse) (hw : A wStk = w.reverse) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0)
        (ML.initialState, MR.initialState, o')
        (nilL ML) (initLStk MR ((pair z w).map eR.symm))
        (Function.update (Function.update A wStk []) zStk [])))
      (w.length + z.length + 2) := by
  have hph0 : ∀ (ws acc : List Bool) (o0 : Option Bool) (A0 : AuxK → List Bool),
      A0 wStk = ws →
      ∃ o1, ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
          (ML.initialState, MR.initialState, o0) (nilL ML) (initLStk MR (acc.map eR.symm)) A0)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1)
          (ML.initialState, MR.initialState, o1) (nilL ML)
          (initLStk MR ((false :: true :: (ws.reverse ++ acc)).map eR.symm))
          (Function.update A0 wStk [])))
        (ws.length + 1) := by
    intro ws
    induction ws with
    | nil =>
      intro acc o0 A0 hA0
      refine ⟨none, ReachesIn.step ?_⟩
      have hupd : Function.update A0 wStk [] = A0 := by
        funext i; by_cases h : i = wStk <;> simp [Function.update, h, hA0]
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, update_mkStk_R,
        initLStk_k0, update_initLStk, hA0, hupd, mcfgFull]; rfl
    | cons b bs ih =>
      intro acc o0 A0 hA0
      have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
            (ML.initialState, MR.initialState, o0) (nilL ML) (initLStk MR (acc.map eR.symm)) A0) =
          some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
            (ML.initialState, MR.initialState, some b) (nilL ML)
            (initLStk MR ((b :: acc).map eR.symm)) (Function.update A0 wStk bs)) := by
        rw [TM_step]
        simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, update_mkStk_R,
          initLStk_k0, update_initLStk, hA0, mcfgFull]; rfl
      obtain ⟨o1, hr⟩ := ih (b :: acc) (some b) (Function.update A0 wStk bs) (by simp)
      rw [Function.update_idem] at hr
      have hrev : bs.reverse ++ b :: acc = (b :: bs).reverse ++ acc := by simp
      rw [hrev] at hr
      exact ⟨o1, ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩
  have hph1 : ∀ (zs acc : List Bool) (o0 : Option Bool) (A0 : AuxK → List Bool),
      A0 zStk = zs →
      ∃ o1, ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1)
          (ML.initialState, MR.initialState, o0) (nilL ML) (initLStk MR (acc.map eR.symm)) A0)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL next 0)
          (ML.initialState, MR.initialState, o1) (nilL ML)
          (initLStk MR (((zs.reverse.flatMap fun b => [b, b]) ++ acc).map eR.symm))
          (Function.update A0 zStk [])))
        (zs.length + 1) := by
    intro zs
    induction zs with
    | nil =>
      intro acc o0 A0 hA0
      refine ⟨none, ReachesIn.step ?_⟩
      have hupd : Function.update A0 zStk [] = A0 := by
        funext i; by_cases h : i = zStk <;> simp [Function.update, h, hA0]
      rw [TM_step]
      simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hA0, hupd, mcfgFull]; rfl
    | cons b bs ih =>
      intro acc o0 A0 hA0
      have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1)
            (ML.initialState, MR.initialState, o0) (nilL ML) (initLStk MR (acc.map eR.symm)) A0) =
          some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 1)
            (ML.initialState, MR.initialState, some b) (nilL ML)
            (initLStk MR ((b :: b :: acc).map eR.symm)) (Function.update A0 zStk bs)) := by
        rw [TM_step]
        simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, update_mkStk_R,
          initLStk_k0, update_initLStk, hA0, mcfgFull]; rfl
      obtain ⟨o1, hr⟩ := ih (b :: b :: acc) (some b) (Function.update A0 zStk bs) (by simp)
      rw [Function.update_idem] at hr
      have hfm : bs.reverse.flatMap (fun c => [c, c]) ++ b :: b :: acc =
          (b :: bs).reverse.flatMap (fun c => [c, c]) ++ acc := by simp
      rw [hfm] at hr
      exact ⟨o1, ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩
  obtain ⟨o1, s1⟩ := hph0 w.reverse [] o A hw
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at s1
  obtain ⟨o2, s2⟩ := hph1 z.reverse (false :: true :: w) o1 (Function.update A wStk [])
    (by simp [Function.update, hne, hz])
  simp only [List.reverse_reverse, List.length_reverse] at s2
  have hpair : (z.flatMap fun b => [b, b]) ++ false :: true :: w = pair z w := by simp [pair]
  rw [hpair] at s2
  have hinit0 : mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A =
      mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
        (ML.initialState, MR.initialState, o) (nilL ML)
        (initLStk MR (([] : List Bool).map eR.symm)) A := by
    rw [List.map_nil, initLStk_nil]; rfl
  rw [hinit0]
  exact ⟨o2, (s1.trans s2).mono (by omega)⟩

/-! ### Exact bounded simulation of `ML` and `MR` (both completeness and soundness!) -/

private lemma stepAux_liftStmtL (q : TM2.Stmt ML.Γ ML.Λ ML.σ)
    (vL : ML.σ) (vR : MR.σ) (o : Option Bool)
    (SL : ∀ k : ML.K, List (ML.Γ k)) (SR : ∀ k : MR.K, List (MR.Γ k))
    (A : AuxK → List Bool) :
    @TM2.stepAux (CombK ML MR) (CombΓ ML MR) (CombΛ ML MR PC) (Combσ ML MR)
      (@instDecidableEqSum _ _ ML.kDecidableEq
        (@instDecidableEqSum _ _ MR.kDecidableEq inferInstance))
      (liftStmtL ML MR PC q) (vL, vR, o) (mkStk ML MR SL SR A) =
      let res := TM2.stepAux q vL SL
      match res.l with
      | none => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
          checkLVarL (res.var, vR, o) res.stk SR A
      | some l' =>
          match A kBud with
          | [] => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              failL (res.var, vR, none) res.stk SR (Function.update A kBud [])
          | b :: bs => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              (simLL l') (res.var, vR, some b) res.stk SR (Function.update A kBud bs) := by
  induction q generalizing vL SL with
  | push k f q ih =>
    simp only [liftStmtL, TM2.stepAux, mkStk, update_mkStk_L]
    exact ih vL (@Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq SL k (f vL :: SL k))
  | peek k f q ih =>
    simp only [liftStmtL, TM2.stepAux, mkStk]
    exact ih (f vL (SL k).head?) SL
  | pop k f q ih =>
    simp only [liftStmtL, TM2.stepAux, mkStk, update_mkStk_L]
    exact ih (f vL (SL k).head?)
      (@Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq SL k (SL k).tail)
  | load f q ih =>
    simp only [liftStmtL, TM2.stepAux]
    exact ih (f vL) SL
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmtL, TM2.stepAux]
    cases f vL
    · exact ih₂ vL SL
    · exact ih₁ vL SL
  | goto f =>
    simp only [liftStmtL, TM2.stepAux, mkStk, update_mkStk_A]
    cases hbud : A kBud with
    | nil => simp [mcfgFull]; rfl
    | cons b bs => simp [mcfgFull]; rfl
  | halt =>
    simp [liftStmtL, TM2.stepAux, mcfgFull]; rfl

private lemma stepAux_liftStmtR (q : TM2.Stmt MR.Γ MR.Λ MR.σ)
    (vL : ML.σ) (vR : MR.σ) (o : Option Bool)
    (SL : ∀ k : ML.K, List (ML.Γ k)) (SR : ∀ k : MR.K, List (MR.Γ k))
    (A : AuxK → List Bool) :
    @TM2.stepAux (CombK ML MR) (CombΓ ML MR) (CombΛ ML MR PC) (Combσ ML MR)
      (@instDecidableEqSum _ _ ML.kDecidableEq
        (@instDecidableEqSum _ _ MR.kDecidableEq inferInstance))
      (liftStmtR ML MR PC q) (vL, vR, o) (mkStk ML MR SL SR A) =
      let res := TM2.stepAux q vR SR
      match res.l with
      | none => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
          checkRVarL (vL, res.var, o) SL res.stk A
      | some l' =>
          match A kBud with
          | [] => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              failL (vL, res.var, none) SL res.stk (Function.update A kBud [])
          | b :: bs => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              (simRL l') (vL, res.var, some b) SL res.stk (Function.update A kBud bs) := by
  induction q generalizing vR SR with
  | push k f q ih =>
    simp only [liftStmtR, TM2.stepAux, mkStk, update_mkStk_R]
    exact ih vR (@Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq SR k (f vR :: SR k))
  | peek k f q ih =>
    simp only [liftStmtR, TM2.stepAux, mkStk]
    exact ih (f vR (SR k).head?) SR
  | pop k f q ih =>
    simp only [liftStmtR, TM2.stepAux, mkStk, update_mkStk_R]
    exact ih (f vR (SR k).head?)
      (@Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq SR k (SR k).tail)
  | load f q ih =>
    simp only [liftStmtR, TM2.stepAux]
    exact ih (f vR) SR
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmtR, TM2.stepAux]
    cases f vR
    · exact ih₂ vR SR
    · exact ih₁ vR SR
  | goto f =>
    simp only [liftStmtR, TM2.stepAux, mkStk, update_mkStk_A]
    cases hbud : A kBud with
    | nil => simp [mcfgFull]; rfl
    | cons b bs => simp [mcfgFull]; rfl
  | halt =>
    simp [liftStmtR, TM2.stepAux, mcfgFull]; rfl

private lemma eval_simL_dichotomy (b : ℕ) (c : ML.Cfg) (l : ML.Λ) (hl : c.l = some l)
    (o : Option Bool) (A : AuxK → List Bool) (hbud : A kBud = List.replicate b true) :
    (∃ (k : ℕ) (c' : ML.Cfg) (o' : Option Bool), 1 ≤ k ∧ k ≤ b + 1 ∧
      (flip bind ML.step)^[k] (some c) = some c' ∧ c'.l = none ∧
      ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simLL l)
          (c.var, MR.initialState, o) c.stk (nilR MR) A)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkLVarL
          (c'.var, MR.initialState, o') c'.stk (nilR MR)
          (Function.update A kBud (List.replicate (b + 1 - k) true)))) k) ∨
    ((∀ k ≤ b + 1, ∀ c' : ML.Cfg, (flip bind ML.step)^[k] (some c) = some c' → c'.l ≠ none) ∧
      ∃ v' SL' A', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simLL l)
          (c.var, MR.initialState, o) c.stk (nilR MR) A)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v' SL' (nilR MR) A'))
        (b + 1)) := by
  induction b generalizing c l o A with
  | zero =>
    have hstep1 : ML.step c = some (TM2.stepAux (ML.m l) c.var c.stk) := by
      rcases c with ⟨l0, v, S⟩; simp at hl; subst hl; rfl
    set c1 := TM2.stepAux (ML.m l) c.var c.stk
    have htm : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simLL l)
          (c.var, MR.initialState, o) c.stk (nilR MR) A) =
        some (match c1.l with
          | none => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              checkLVarL (c1.var, MR.initialState, o) c1.stk (nilR MR) A
          | some _ => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              failL (c1.var, MR.initialState, none) c1.stk (nilR MR) (Function.update A kBud [])) := by
      rw [TM_step]; dsimp only [compileOp]; rw [stepAux_liftStmtL]; simp only [c1, hbud]; cases c1.l <;> rfl
    cases hc1 : c1.l with
    | none =>
      left
      refine ⟨1, c1, o, le_rfl, le_rfl, hstep1, hc1, ?_⟩
      have hupd : Function.update A kBud (List.replicate (0 + 1 - 1) true) = A := by
        funext i; by_cases h : i = kBud <;> simp [Function.update, h, hbud]
      rw [hupd]
      refine ReachesIn.step ?_
      rw [htm, hc1]
    | some l1 =>
      right
      refine ⟨?_, (c1.var, MR.initialState, none), c1.stk, Function.update A kBud [], ?_⟩
      · intro k hk c' heq
        match k with
        | 0 =>
          have : c = c' := Option.some.inj heq
          subst this; simp [hl]
        | 1 =>
          rw [Function.iterate_one] at heq
          change ML.step c = some c' at heq
          rw [hstep1] at heq
          have : c1 = c' := Option.some.inj heq
          subst this; simp [hc1]
        | k + 2 => omega
      · refine ReachesIn.step ?_
        rw [htm, hc1]
  | succ b ih =>
    have hstep1 : ML.step c = some (TM2.stepAux (ML.m l) c.var c.stk) := by
      rcases c with ⟨l0, v, S⟩; simp at hl; subst hl; rfl
    set c1 := TM2.stepAux (ML.m l) c.var c.stk
    have htm : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simLL l)
          (c.var, MR.initialState, o) c.stk (nilR MR) A) =
        some (match c1.l with
          | none => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              checkLVarL (c1.var, MR.initialState, o) c1.stk (nilR MR) A
          | some l1 => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              (simLL l1) (c1.var, MR.initialState, some true) c1.stk (nilR MR)
              (Function.update A kBud (List.replicate b true))) := by
      rw [TM_step]; dsimp only [compileOp]; rw [stepAux_liftStmtL]
      simp only [c1, hbud, List.replicate_succ]; cases c1.l <;> rfl
    cases hc1 : c1.l with
    | none =>
      left
      refine ⟨1, c1, o, le_rfl, by omega, hstep1, hc1, ?_⟩
      have hupd : Function.update A kBud (List.replicate (b + 1 + 1 - 1) true) = A := by
        funext i; by_cases h : i = kBud <;> simp [Function.update, h, hbud]
      rw [hupd]
      refine ReachesIn.step ?_
      rw [htm, hc1]
    | some l1 =>
      rw [hc1] at htm
      rcases ih c1 l1 hc1 (some true) (Function.update A kBud (List.replicate b true))
          (by simp) with
        ⟨k, c', o', hk1, hkb, hev, hnone, hreach⟩ | ⟨hno, v', SL', A', hfail⟩
      · left
        rw [Function.update_idem] at hreach
        refine ⟨k + 1, c', o', by omega, by omega, ?_, hnone, ?_⟩
        · rw [Function.iterate_succ_apply]
          change (flip bind ML.step)^[k] (ML.step c) = some c'
          rw [hstep1]; exact hev
        · rw [show b + 1 - k = b + 1 + 1 - (k + 1) by omega] at hreach
          exact ((ReachesIn.step htm).trans hreach).mono (by omega)
      · right
        refine ⟨?_, v', SL', A', ((ReachesIn.step htm).trans hfail).mono (by omega)⟩
        intro k hk c' heq
        match k with
        | 0 =>
          have : c = c' := Option.some.inj heq
          subst this; simp [hl]
        | k + 1 =>
          rw [Function.iterate_succ_apply] at heq
          change (flip bind ML.step)^[k] (ML.step c) = some c' at heq
          rw [hstep1] at heq
          exact hno k (by omega) c' heq

private lemma eval_simR_dichotomy (b : ℕ) (c : MR.Cfg) (l : MR.Λ) (hl : c.l = some l)
    (o : Option Bool) (A : AuxK → List Bool) (hbud : A kBud = List.replicate b true) :
    (∃ (k : ℕ) (c' : MR.Cfg) (o' : Option Bool), 1 ≤ k ∧ k ≤ b + 1 ∧
      (flip bind MR.step)^[k] (some c) = some c' ∧ c'.l = none ∧
      ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simRL l)
          (ML.initialState, c.var, o) (nilL ML) c.stk A)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkRVarL
          (ML.initialState, c'.var, o') (nilL ML) c'.stk
          (Function.update A kBud (List.replicate (b + 1 - k) true)))) k) ∨
    ((∀ k ≤ b + 1, ∀ c' : MR.Cfg, (flip bind MR.step)^[k] (some c) = some c' → c'.l ≠ none) ∧
      ∃ v' SR' A', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simRL l)
          (ML.initialState, c.var, o) (nilL ML) c.stk A)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v' (nilL ML) SR' A'))
        (b + 1)) := by
  induction b generalizing c l o A with
  | zero =>
    have hstep1 : MR.step c = some (TM2.stepAux (MR.m l) c.var c.stk) := by
      rcases c with ⟨l0, v, S⟩; simp at hl; subst hl; rfl
    set c1 := TM2.stepAux (MR.m l) c.var c.stk
    have htm : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simRL l)
          (ML.initialState, c.var, o) (nilL ML) c.stk A) =
        some (match c1.l with
          | none => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              checkRVarL (ML.initialState, c1.var, o) (nilL ML) c1.stk A
          | some _ => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              failL (ML.initialState, c1.var, none) (nilL ML) c1.stk (Function.update A kBud [])) := by
      rw [TM_step]; dsimp only [compileOp]; rw [stepAux_liftStmtR]; simp only [c1, hbud]; cases c1.l <;> rfl
    cases hc1 : c1.l with
    | none =>
      left
      refine ⟨1, c1, o, le_rfl, le_rfl, hstep1, hc1, ?_⟩
      have hupd : Function.update A kBud (List.replicate (0 + 1 - 1) true) = A := by
        funext i; by_cases h : i = kBud <;> simp [Function.update, h, hbud]
      rw [hupd]
      refine ReachesIn.step ?_
      rw [htm, hc1]
    | some l1 =>
      right
      refine ⟨?_, (ML.initialState, c1.var, none), c1.stk, Function.update A kBud [], ?_⟩
      · intro k hk c' heq
        match k with
        | 0 =>
          have : c = c' := Option.some.inj heq
          subst this; simp [hl]
        | 1 =>
          rw [Function.iterate_one] at heq
          change MR.step c = some c' at heq
          rw [hstep1] at heq
          have : c1 = c' := Option.some.inj heq
          subst this; simp [hc1]
        | k + 2 => omega
      · refine ReachesIn.step ?_
        rw [htm, hc1]
  | succ b ih =>
    have hstep1 : MR.step c = some (TM2.stepAux (MR.m l) c.var c.stk) := by
      rcases c with ⟨l0, v, S⟩; simp at hl; subst hl; rfl
    set c1 := TM2.stepAux (MR.m l) c.var c.stk
    have htm : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simRL l)
          (ML.initialState, c.var, o) (nilL ML) c.stk A) =
        some (match c1.l with
          | none => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              checkRVarL (ML.initialState, c1.var, o) (nilL ML) c1.stk A
          | some l1 => mcfgFull ML MR eL eL' eR eR' prog startPC retL retR
              (simRL l1) (ML.initialState, c1.var, some true) (nilL ML) c1.stk
              (Function.update A kBud (List.replicate b true))) := by
      rw [TM_step]; dsimp only [compileOp]; rw [stepAux_liftStmtR]
      simp only [c1, hbud, List.replicate_succ]; cases c1.l <;> rfl
    cases hc1 : c1.l with
    | none =>
      left
      refine ⟨1, c1, o, le_rfl, by omega, hstep1, hc1, ?_⟩
      have hupd : Function.update A kBud (List.replicate (b + 1 + 1 - 1) true) = A := by
        funext i; by_cases h : i = kBud <;> simp [Function.update, h, hbud]
      rw [hupd]
      refine ReachesIn.step ?_
      rw [htm, hc1]
    | some l1 =>
      rw [hc1] at htm
      rcases ih c1 l1 hc1 (some true) (Function.update A kBud (List.replicate b true))
          (by simp) with
        ⟨k, c', o', hk1, hkb, hev, hnone, hreach⟩ | ⟨hno, v', SR', A', hfail⟩
      · left
        rw [Function.update_idem] at hreach
        refine ⟨k + 1, c', o', by omega, by omega, ?_, hnone, ?_⟩
        · rw [Function.iterate_succ_apply]
          change (flip bind MR.step)^[k] (MR.step c) = some c'
          rw [hstep1]; exact hev
        · rw [show b + 1 - k = b + 1 + 1 - (k + 1) by omega] at hreach
          exact ((ReachesIn.step htm).trans hreach).mono (by omega)
      · right
        refine ⟨?_, v', SR', A', ((ReachesIn.step htm).trans hfail).mono (by omega)⟩
        intro k hk c' heq
        match k with
        | 0 =>
          have : c = c' := Option.some.inj heq
          subst this; simp [hl]
        | k + 1 =>
          rw [Function.iterate_succ_apply] at heq
          change (flip bind MR.step)^[k] (MR.step c) = some c' at heq
          rw [hstep1] at heq
          exact hno k (by omega) c' heq

private lemma eval_clearBudL (o : Option Bool) (A : AuxK → List Bool) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR clearBudLL o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL retL 0) o'
        (Function.update A kBud [])))
      ((A kBud).length + 1) := by
  generalize hxs : A kBud = xs
  induction xs generalizing o A with
  | nil =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update A kBud [] = A := by
      funext i; by_cases h : i = kBud <;> simp [Function.update, h, hxs]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR clearBudLL _ _ _ _) = _
    rw [TM_step]; simp [compileOp, TM2.stepAux, mkStk, update_mkStk_A, hxs, hupd, mcfg]; rfl
  | cons b bs ih =>
    have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR clearBudLL o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR clearBudLL (some b)
          (Function.update A kBud bs)) := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR clearBudLL _ _ _ _) = _
      rw [TM_step]; simp [compileOp, TM2.stepAux, mkStk, update_mkStk_A, hxs, mcfg]; rfl
    obtain ⟨o', hr⟩ := ih (some b) (Function.update A kBud bs) (by simp)
    rw [Function.update_idem] at hr
    exact ⟨o', ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩

private lemma eval_clearBudR (o : Option Bool) (A : AuxK → List Bool) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR clearBudRL o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL retR 0) o'
        (Function.update A kBud [])))
      ((A kBud).length + 1) := by
  generalize hxs : A kBud = xs
  induction xs generalizing o A with
  | nil =>
    refine ⟨none, ReachesIn.step ?_⟩
    have hupd : Function.update A kBud [] = A := by
      funext i; by_cases h : i = kBud <;> simp [Function.update, h, hxs]
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR clearBudRL _ _ _ _) = _
    rw [TM_step]; simp [compileOp, TM2.stepAux, mkStk, update_mkStk_A, hxs, hupd, mcfg]; rfl
  | cons b bs ih =>
    have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR clearBudRL o A) =
        some (mcfg ML MR eL eL' eR eR' prog startPC retL retR clearBudRL (some b)
          (Function.update A kBud bs)) := by
      change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR clearBudRL _ _ _ _) = _
      rw [TM_step]; simp [compileOp, TM2.stepAux, mkStk, update_mkStk_A, hxs, mcfg]; rfl
    obtain ⟨o', hr⟩ := ih (some b) (Function.update A kBud bs) (by simp)
    rw [Function.update_idem] at hr
    exact ⟨o', ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩

private lemma eval_checkLEmpty (i : ℕ) (hi : i < @Fintype.card ML.K ML.kFin)
    (o : Option Bool) (SL : ∀ k : ML.K, List (ML.Γ k)) (A : AuxK → List Bool) :
    letI := ML.kFin
    (∀ j : Fin (Fintype.card ML.K), i ≤ j.val → SL ((Fintype.equivFin ML.K).symm j) = []) →
      ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkLEmptyL ⟨i, hi⟩)
          (ML.initialState, MR.initialState, o) SL (nilR MR) A)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR clearBudLL
          (ML.initialState, MR.initialState, o') SL (nilR MR) A))
        (Fintype.card ML.K - i) := by
  let _ := ML.kFin
  intro hall
  have hcur : SL ((Fintype.equivFin ML.K).symm ⟨i, hi⟩) = [] := hall ⟨i, hi⟩ le_rfl
  have hupd : @Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq SL
      ((Fintype.equivFin ML.K).symm ⟨i, hi⟩) [] = SL := by
    let _ := ML.kDecidableEq
    funext k; by_cases hk : k = (Fintype.equivFin ML.K).symm ⟨i, hi⟩
    · subst hk; simp [Function.update, hcur]
    · simp [Function.update, hk]
  by_cases hlt : i + 1 < Fintype.card ML.K
  · have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkLEmptyL ⟨i, hi⟩)
          (ML.initialState, MR.initialState, o) SL (nilR MR) A) =
        some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkLEmptyL ⟨i + 1, hlt⟩)
          (ML.initialState, MR.initialState, some true) SL (nilR MR) A) := by
      rw [TM_step]
      simp [compileOp, TM2.stepAux, mkStk, update_mkStk_L, hcur, hupd, hlt, mcfgFull]; rfl
    obtain ⟨o', hr⟩ := eval_checkLEmpty (i + 1) hlt (some true) SL A
      (fun j hj => hall j (by omega))
    exact ⟨o', ((ReachesIn.step h1).trans hr).mono (by omega)⟩
  · refine ⟨some true, (ReachesIn.step ?_).mono (by omega)⟩
    rw [TM_step]
    simp [compileOp, TM2.stepAux, mkStk, update_mkStk_L, hcur, hupd, hlt, mcfgFull]; rfl
termination_by @Fintype.card ML.K ML.kFin - i

private lemma eval_checkLEmpty_fail (i : ℕ) (hi : i < @Fintype.card ML.K ML.kFin)
    (o : Option Bool) (SL : ∀ k : ML.K, List (ML.Γ k)) (A : AuxK → List Bool) :
    letI := ML.kFin
    (∃ j : Fin (Fintype.card ML.K), i ≤ j.val ∧ SL ((Fintype.equivFin ML.K).symm j) ≠ []) →
      ∃ v' SL', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkLEmptyL ⟨i, hi⟩)
          (ML.initialState, MR.initialState, o) SL (nilR MR) A)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v' SL' (nilR MR) A))
        (Fintype.card ML.K - i) := by
  let _ := ML.kFin
  intro hex
  cases hcur : SL ((Fintype.equivFin ML.K).symm ⟨i, hi⟩) with
  | cons a as =>
    refine ⟨(ML.initialState, MR.initialState, some false),
      @Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq SL
        ((Fintype.equivFin ML.K).symm ⟨i, hi⟩) as,
      (ReachesIn.step ?_).mono (by omega)⟩
    rw [TM_step]
    simp [compileOp, TM2.stepAux, mkStk, update_mkStk_L, hcur, mcfgFull]; rfl
  | nil =>
    have hupd : @Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq SL
        ((Fintype.equivFin ML.K).symm ⟨i, hi⟩) [] = SL := by
      let _ := ML.kDecidableEq
      funext k; by_cases hk : k = (Fintype.equivFin ML.K).symm ⟨i, hi⟩
      · subst hk; simp [Function.update, hcur]
      · simp [Function.update, hk]
    rcases hex with ⟨j, hj, hjne⟩
    have hlt : i + 1 < Fintype.card ML.K := by
      by_contra hge
      have := j.isLt; have hjeq : j = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
      subst hjeq; exact hjne hcur
    have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkLEmptyL ⟨i, hi⟩)
          (ML.initialState, MR.initialState, o) SL (nilR MR) A) =
        some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkLEmptyL ⟨i + 1, hlt⟩)
          (ML.initialState, MR.initialState, some true) SL (nilR MR) A) := by
      rw [TM_step]
      simp [compileOp, TM2.stepAux, mkStk, update_mkStk_L, hcur, hupd, hlt, mcfgFull]; rfl
    have hne_i : j.val ≠ i := by
      intro heq; apply hjne; convert hcur
    obtain ⟨v', SL', hr⟩ := eval_checkLEmpty_fail (i + 1) hlt (some true) SL A
      ⟨j, by omega, hjne⟩
    exact ⟨v', SL', ((ReachesIn.step h1).trans hr).mono (by omega)⟩
termination_by @Fintype.card ML.K ML.kFin - i

private lemma eval_checkREmpty (i : ℕ) (hi : i < @Fintype.card MR.K MR.kFin)
    (o : Option Bool) (SR : ∀ k : MR.K, List (MR.Γ k)) (A : AuxK → List Bool) :
    letI := MR.kFin
    (∀ j : Fin (Fintype.card MR.K), i ≤ j.val → SR ((Fintype.equivFin MR.K).symm j) = []) →
      ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkREmptyL ⟨i, hi⟩)
          (ML.initialState, MR.initialState, o) (nilL ML) SR A)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR clearBudRL
          (ML.initialState, MR.initialState, o') (nilL ML) SR A))
        (Fintype.card MR.K - i) := by
  let _ := MR.kFin
  intro hall
  have hcur : SR ((Fintype.equivFin MR.K).symm ⟨i, hi⟩) = [] := hall ⟨i, hi⟩ le_rfl
  have hupd : @Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq SR
      ((Fintype.equivFin MR.K).symm ⟨i, hi⟩) [] = SR := by
    let _ := MR.kDecidableEq
    funext k; by_cases hk : k = (Fintype.equivFin MR.K).symm ⟨i, hi⟩
    · subst hk; simp [Function.update, hcur]
    · simp [Function.update, hk]
  by_cases hlt : i + 1 < Fintype.card MR.K
  · have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkREmptyL ⟨i, hi⟩)
          (ML.initialState, MR.initialState, o) (nilL ML) SR A) =
        some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkREmptyL ⟨i + 1, hlt⟩)
          (ML.initialState, MR.initialState, some true) (nilL ML) SR A) := by
      rw [TM_step]
      simp [compileOp, TM2.stepAux, mkStk, update_mkStk_R, hcur, hupd, hlt, mcfgFull]; rfl
    obtain ⟨o', hr⟩ := eval_checkREmpty (i + 1) hlt (some true) SR A
      (fun j hj => hall j (by omega))
    exact ⟨o', ((ReachesIn.step h1).trans hr).mono (by omega)⟩
  · refine ⟨some true, (ReachesIn.step ?_).mono (by omega)⟩
    rw [TM_step]
    simp [compileOp, TM2.stepAux, mkStk, update_mkStk_R, hcur, hupd, hlt, mcfgFull]; rfl
termination_by @Fintype.card MR.K MR.kFin - i

private lemma eval_checkREmpty_fail (i : ℕ) (hi : i < @Fintype.card MR.K MR.kFin)
    (o : Option Bool) (SR : ∀ k : MR.K, List (MR.Γ k)) (A : AuxK → List Bool) :
    letI := MR.kFin
    (∃ j : Fin (Fintype.card MR.K), i ≤ j.val ∧ SR ((Fintype.equivFin MR.K).symm j) ≠ []) →
      ∃ v' SR', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkREmptyL ⟨i, hi⟩)
          (ML.initialState, MR.initialState, o) (nilL ML) SR A)
        (some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v' (nilL ML) SR' A))
        (Fintype.card MR.K - i) := by
  let _ := MR.kFin
  intro hex
  cases hcur : SR ((Fintype.equivFin MR.K).symm ⟨i, hi⟩) with
  | cons a as =>
    refine ⟨(ML.initialState, MR.initialState, some false),
      @Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq SR
        ((Fintype.equivFin MR.K).symm ⟨i, hi⟩) as,
      (ReachesIn.step ?_).mono (by omega)⟩
    rw [TM_step]
    simp [compileOp, TM2.stepAux, mkStk, update_mkStk_R, hcur, mcfgFull]; rfl
  | nil =>
    have hupd : @Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq SR
        ((Fintype.equivFin MR.K).symm ⟨i, hi⟩) [] = SR := by
      let _ := MR.kDecidableEq
      funext k; by_cases hk : k = (Fintype.equivFin MR.K).symm ⟨i, hi⟩
      · subst hk; simp [Function.update, hcur]
      · simp [Function.update, hk]
    rcases hex with ⟨j, hj, hjne⟩
    have hlt : i + 1 < Fintype.card MR.K := by
      by_contra hge
      have := j.isLt; have hjeq : j = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
      subst hjeq; exact hjne hcur
    have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkREmptyL ⟨i, hi⟩)
          (ML.initialState, MR.initialState, o) (nilL ML) SR A) =
        some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkREmptyL ⟨i + 1, hlt⟩)
          (ML.initialState, MR.initialState, some true) (nilL ML) SR A) := by
      rw [TM_step]
      simp [compileOp, TM2.stepAux, mkStk, update_mkStk_R, hcur, hupd, hlt, mcfgFull]; rfl
    have hne_i : j.val ≠ i := by
      intro heq; apply hjne; convert hcur
    obtain ⟨v', SR', hr⟩ := eval_checkREmpty_fail (i + 1) hlt (some true) SR A
      ⟨j, by omega, hjne⟩
    exact ⟨v', SR', ((ReachesIn.step h1).trans hr).mono (by omega)⟩
termination_by @Fintype.card MR.K MR.kFin - i

private lemma eval_callL_dichotomy (p : PC) (hp : prog p = .callL)
    (input : List Bool) (B : ℕ) (hB : 1 ≤ B) (o : Option Bool) (A : AuxK → List Bool)
    (hbud : A kBud = List.replicate B true) :
    (AcceptsIn ML eL eL' input B ∧
      ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
          (ML.initialState, MR.initialState, o) (initLStk ML (input.map eL.symm)) (nilR MR) A)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL retL 0) o'
          (Function.update A kBud [])))
        (B + @Fintype.card ML.K ML.kFin + 4)) ∨
    (¬ AcceptsIn ML eL eL' input B ∧
      ∃ v' SL' A', Reaches (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
          (ML.initialState, MR.initialState, o) (initLStk ML (input.map eL.symm)) (nilR MR) A)
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v' SL' (nilR MR) A')) := by
  let _ := ML.kFin
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
        (ML.initialState, MR.initialState, o) (initLStk ML (input.map eL.symm)) (nilR MR) A) =
      some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simLL ML.main)
        (ML.initialState, MR.initialState, some true) (initLStk ML (input.map eL.symm)) (nilR MR)
        (Function.update A kBud (List.replicate b true))) := by
    rw [TM_step]
    simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hbud, List.replicate_succ,
      mcfgFull]; rfl
  rcases eval_simL_dichotomy ML MR eL eL' eR eR' prog startPC retL retR b
      (initList ML (input.map eL.symm)) ML.main rfl (some true)
      (Function.update A kBud (List.replicate b true)) (by simp) with
    ⟨k, c', o1, hk1, hkb, hev, hnone, hsim⟩ | ⟨hno, v', SL', A', hfail⟩
  · rw [Function.update_idem] at hsim
    let Ab := Function.update A kBud (List.replicate (b + 1 - k) true)
    by_cases hvar : c'.var = ML.initialState
    · have h2 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkLVarL
            (c'.var, MR.initialState, o1) c'.stk (nilR MR) Ab) =
          some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkLK1L
            (ML.initialState, MR.initialState, o1) c'.stk (nilR MR) Ab) := by
        rw [TM_step]; simp [compileOp, TM2.stepAux, hvar, mcfgFull]; rfl
      by_cases hk1_eq : c'.stk ML.k₁ = [eL'.symm true]
      · have hpos : 0 < Fintype.card ML.K := Fintype.card_pos_iff.mpr ⟨ML.k₀⟩
        let SL0 := @Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq c'.stk ML.k₁ []
        have h3 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
            (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkLK1L
              (ML.initialState, MR.initialState, o1) c'.stk (nilR MR) Ab) =
            some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkLEmptyL ⟨0, hpos⟩)
              (ML.initialState, MR.initialState, some true) SL0 (nilR MR) Ab) := by
          rw [TM_step]
          simp [compileOp, TM2.stepAux, mkStk, update_mkStk_L, hk1_eq, SL0, mcfgFull]; rfl
        by_cases hall : ∀ j : Fin (Fintype.card ML.K), SL0 ((Fintype.equivFin ML.K).symm j) = []
        · left
          have hSL0_nil : SL0 = nilL ML := by
            funext k'
            have := hall ((Fintype.equivFin ML.K) k')
            rw [Equiv.symm_apply_apply] at this
            exact this
          have hc'_eq : c' = haltList ML ([true].map eL'.symm) := by
            rcases c' with ⟨l', v', S'⟩
            simp only at hnone hvar hk1_eq
            subst hnone hvar
            refine congrArg (TM2.Cfg.mk none ML.initialState) ?_
            funext k'
            by_cases hk' : k' = ML.k₁
            · subst hk'; simp [hk1_eq]
            · have h0 := congrFun hSL0_nil k'
              simp only [SL0, nilL] at h0
              have : S' k' = [] := by
                rw [@Function.update_of_ne ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq
                  k' ML.k₁ hk'] at h0
                exact h0
              simp [hk', this]
          have hacc : AcceptsIn ML eL eL' input (b + 1) := by
            rw [hc'_eq] at hev
            exact ⟨⟨⟨k, hev⟩, hkb⟩⟩
          obtain ⟨o2, h4⟩ := eval_checkLEmpty ML MR eL eL' eR eR' prog startPC retL retR
            0 hpos (some true) SL0 Ab (fun j _ => hall j)
          rw [hSL0_nil] at h3 h4
          obtain ⟨o3, h5⟩ := eval_clearBudL ML MR eL eL' eR eR' prog startPC retL retR o2 Ab
          simp only [Ab, Function.update_self, Function.update_idem, List.length_replicate] at h5
          refine ⟨hacc, o3, ?_⟩
          have htot := ((((ReachesIn.step h1).trans hsim).trans (ReachesIn.step h2)).trans
            (ReachesIn.step h3)).trans h4 |>.trans h5
          exact htot.mono (by omega)
        · right
          push Not at hall
          rcases hall with ⟨j, hj⟩
          obtain ⟨v', SL', h4⟩ := eval_checkLEmpty_fail ML MR eL eL' eR eR' prog startPC retL retR
            0 hpos (some true) SL0 Ab ⟨j, Nat.zero_le _, hj⟩
          refine ⟨?_, v', SL', Ab, ?_⟩
          · rintro ⟨⟨⟨k', hk'⟩, _⟩⟩
            have heq := halt_unique ML.step hev hk' (by cases c'; simp at hnone; subst hnone; rfl) rfl
            have hk_ne : (Fintype.equivFin ML.K).symm j ≠ ML.k₁ := by
              intro he; apply hj; simp only [SL0]; rw [he]
              exact @Function.update_self ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq ML.k₁ [] c'.stk
            have hval : c'.stk ((Fintype.equivFin ML.K).symm j) = [] := by
              rw [heq]; simp [haltList, hk_ne]
            apply hj
            simp only [SL0]
            rw [@Function.update_of_ne ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq _ _ hk_ne]
            exact hval
          · exact (((((ReachesIn.step h1).trans hsim).trans (ReachesIn.step h2)).trans
              (ReachesIn.step h3)).trans h4).toReaches
      · right
        have h3 : ∃ v' SL', (TM ML MR eL eL' eR eR' prog startPC retL retR).step
            (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkLK1L
              (ML.initialState, MR.initialState, o1) c'.stk (nilR MR) Ab) =
            some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v' SL' (nilR MR) Ab) := by
          cases hs1 : c'.stk ML.k₁ with
          | nil =>
            refine ⟨(ML.initialState, MR.initialState, some false),
              @Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq c'.stk ML.k₁ [], ?_⟩
            rw [TM_step]; simp [compileOp, TM2.stepAux, mkStk, update_mkStk_L, hs1, mcfgFull]; rfl
          | cons a as =>
            by_cases ha : a = eL'.symm true
            · subst ha
              cases as with
              | nil => exact (hk1_eq hs1).elim
              | cons a2 as2 =>
                refine ⟨(ML.initialState, MR.initialState, some false),
                  @Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq c'.stk ML.k₁ as2, ?_⟩
                rw [TM_step]
                simp [compileOp, TM2.stepAux, mkStk, update_mkStk_L, hs1, Function.update_idem, mcfgFull]; rfl
            · refine ⟨(ML.initialState, MR.initialState, some false),
                @Function.update ML.K (fun k => List (ML.Γ k)) ML.kDecidableEq c'.stk ML.k₁ as, ?_⟩
              rw [TM_step]
              simp [compileOp, TM2.stepAux, mkStk, update_mkStk_L, hs1, ha, mcfgFull]; rfl
        rcases h3 with ⟨v', SL', h3⟩
        refine ⟨?_, v', SL', Ab,
          ((((ReachesIn.step h1).trans hsim).trans (ReachesIn.step h2)).trans
            (ReachesIn.step h3)).toReaches⟩
        rintro ⟨⟨⟨k', hk'⟩, _⟩⟩
        have heq := halt_unique ML.step hev hk' (by cases c'; simp at hnone; subst hnone; rfl) rfl
        apply hk1_eq
        rw [heq]; simp [haltList]
    · right
      have h2 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkLVarL
            (c'.var, MR.initialState, o1) c'.stk (nilR MR) Ab) =
          some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL
            (c'.var, MR.initialState, o1) c'.stk (nilR MR) Ab) := by
        rw [TM_step]; simp [compileOp, TM2.stepAux, hvar, mcfgFull]; rfl
      refine ⟨?_, (c'.var, MR.initialState, o1), c'.stk, Ab,
        (((ReachesIn.step h1).trans hsim).trans (ReachesIn.step h2)).toReaches⟩
      rintro ⟨⟨⟨k', hk'⟩, _⟩⟩
      have heq := halt_unique ML.step hev hk' (by cases c'; simp at hnone; subst hnone; rfl) rfl
      exact hvar (congrArg TM2.Cfg.var heq)
  · right
    refine ⟨?_, v', SL', A', ((ReachesIn.step h1).trans hfail).toReaches⟩
    rintro ⟨⟨⟨k', hk'⟩, hle⟩⟩
    exact hno k' hle (haltList ML ([true].map eL'.symm)) hk' rfl

private lemma eval_callR_dichotomy (p : PC) (hp : prog p = .callR)
    (input : List Bool) (B : ℕ) (hB : 1 ≤ B) (o : Option Bool) (A : AuxK → List Bool)
    (hbud : A kBud = List.replicate B true) :
    (AcceptsIn MR eR eR' input B ∧
      ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
          (ML.initialState, MR.initialState, o) (nilL ML) (initLStk MR (input.map eR.symm)) A)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL retR 0) o'
          (Function.update A kBud [])))
        (B + @Fintype.card MR.K MR.kFin + 4)) ∨
    (¬ AcceptsIn MR eR eR' input B ∧
      ∃ v' SR' A', Reaches (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
          (ML.initialState, MR.initialState, o) (nilL ML) (initLStk MR (input.map eR.symm)) A)
        (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v' (nilL ML) SR' A')) := by
  let _ := MR.kFin
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0)
        (ML.initialState, MR.initialState, o) (nilL ML) (initLStk MR (input.map eR.symm)) A) =
      some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (simRL MR.main)
        (ML.initialState, MR.initialState, some true) (nilL ML) (initLStk MR (input.map eR.symm))
        (Function.update A kBud (List.replicate b true))) := by
    rw [TM_step]
    simp [compileOp, hp, TM2.stepAux, mkStk, update_mkStk_A, hbud, List.replicate_succ,
      mcfgFull]; rfl
  rcases eval_simR_dichotomy ML MR eL eL' eR eR' prog startPC retL retR b
      (initList MR (input.map eR.symm)) MR.main rfl (some true)
      (Function.update A kBud (List.replicate b true)) (by simp) with
    ⟨k, c', o1, hk1, hkb, hev, hnone, hsim⟩ | ⟨hno, v', SR', A', hfail⟩
  · rw [Function.update_idem] at hsim
    let Ab := Function.update A kBud (List.replicate (b + 1 - k) true)
    by_cases hvar : c'.var = MR.initialState
    · have h2 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkRVarL
            (ML.initialState, c'.var, o1) (nilL ML) c'.stk Ab) =
          some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkRK1L
            (ML.initialState, MR.initialState, o1) (nilL ML) c'.stk Ab) := by
        rw [TM_step]; simp [compileOp, TM2.stepAux, hvar, mcfgFull]; rfl
      by_cases hk1_eq : c'.stk MR.k₁ = [eR'.symm true]
      · have hpos : 0 < Fintype.card MR.K := Fintype.card_pos_iff.mpr ⟨MR.k₀⟩
        let SR0 := @Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq c'.stk MR.k₁ []
        have h3 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
            (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkRK1L
              (ML.initialState, MR.initialState, o1) (nilL ML) c'.stk Ab) =
            some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (checkREmptyL ⟨0, hpos⟩)
              (ML.initialState, MR.initialState, some true) (nilL ML) SR0 Ab) := by
          rw [TM_step]
          simp [compileOp, TM2.stepAux, mkStk, update_mkStk_R, hk1_eq, SR0, mcfgFull]; rfl
        by_cases hall : ∀ j : Fin (Fintype.card MR.K), SR0 ((Fintype.equivFin MR.K).symm j) = []
        · left
          have hSR0_nil : SR0 = nilR MR := by
            funext k'
            have := hall ((Fintype.equivFin MR.K) k')
            rw [Equiv.symm_apply_apply] at this
            exact this
          have hc'_eq : c' = haltList MR ([true].map eR'.symm) := by
            rcases c' with ⟨l', v', S'⟩
            simp only at hnone hvar hk1_eq
            subst hnone hvar
            refine congrArg (TM2.Cfg.mk none MR.initialState) ?_
            funext k'
            by_cases hk' : k' = MR.k₁
            · subst hk'; simp [hk1_eq]
            · have h0 := congrFun hSR0_nil k'
              simp only [SR0, nilR] at h0
              have : S' k' = [] := by
                rw [@Function.update_of_ne MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq
                  k' MR.k₁ hk'] at h0
                exact h0
              simp [hk', this]
          have hacc : AcceptsIn MR eR eR' input (b + 1) := by
            rw [hc'_eq] at hev
            exact ⟨⟨⟨k, hev⟩, hkb⟩⟩
          obtain ⟨o2, h4⟩ := eval_checkREmpty ML MR eL eL' eR eR' prog startPC retL retR
            0 hpos (some true) SR0 Ab (fun j _ => hall j)
          rw [hSR0_nil] at h3 h4
          obtain ⟨o3, h5⟩ := eval_clearBudR ML MR eL eL' eR eR' prog startPC retL retR o2 Ab
          simp only [Ab, Function.update_self, Function.update_idem, List.length_replicate] at h5
          refine ⟨hacc, o3, ?_⟩
          have htot := ((((ReachesIn.step h1).trans hsim).trans (ReachesIn.step h2)).trans
            (ReachesIn.step h3)).trans h4 |>.trans h5
          exact htot.mono (by omega)
        · right
          push Not at hall
          rcases hall with ⟨j, hj⟩
          obtain ⟨v', SR', h4⟩ := eval_checkREmpty_fail ML MR eL eL' eR eR' prog startPC retL retR
            0 hpos (some true) SR0 Ab ⟨j, Nat.zero_le _, hj⟩
          refine ⟨?_, v', SR', Ab, ?_⟩
          · rintro ⟨⟨⟨k', hk'⟩, _⟩⟩
            have heq := halt_unique MR.step hev hk' (by cases c'; simp at hnone; subst hnone; rfl) rfl
            have hk_ne : (Fintype.equivFin MR.K).symm j ≠ MR.k₁ := by
              intro he; apply hj; simp only [SR0]; rw [he]
              exact @Function.update_self MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq MR.k₁ [] c'.stk
            have hval : c'.stk ((Fintype.equivFin MR.K).symm j) = [] := by
              rw [heq]; simp [haltList, hk_ne]
            apply hj
            simp only [SR0]
            rw [@Function.update_of_ne MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq _ _ hk_ne]
            exact hval
          · exact (((((ReachesIn.step h1).trans hsim).trans (ReachesIn.step h2)).trans
              (ReachesIn.step h3)).trans h4).toReaches
      · right
        have h3 : ∃ v' SR', (TM ML MR eL eL' eR eR' prog startPC retL retR).step
            (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkRK1L
              (ML.initialState, MR.initialState, o1) (nilL ML) c'.stk Ab) =
            some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL v' (nilL ML) SR' Ab) := by
          cases hs1 : c'.stk MR.k₁ with
          | nil =>
            refine ⟨(ML.initialState, MR.initialState, some false),
              @Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq c'.stk MR.k₁ [], ?_⟩
            rw [TM_step]; simp [compileOp, TM2.stepAux, mkStk, update_mkStk_R, hs1, mcfgFull]; rfl
          | cons a as =>
            by_cases ha : a = eR'.symm true
            · subst ha
              cases as with
              | nil => exact (hk1_eq hs1).elim
              | cons a2 as2 =>
                refine ⟨(ML.initialState, MR.initialState, some false),
                  @Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq c'.stk MR.k₁ as2, ?_⟩
                rw [TM_step]
                simp [compileOp, TM2.stepAux, mkStk, update_mkStk_R, hs1, Function.update_idem, mcfgFull]; rfl
            · refine ⟨(ML.initialState, MR.initialState, some false),
                @Function.update MR.K (fun k => List (MR.Γ k)) MR.kDecidableEq c'.stk MR.k₁ as, ?_⟩
              rw [TM_step]
              simp [compileOp, TM2.stepAux, mkStk, update_mkStk_R, hs1, ha, mcfgFull]; rfl
        rcases h3 with ⟨v', SR', h3⟩
        refine ⟨?_, v', SR', Ab,
          ((((ReachesIn.step h1).trans hsim).trans (ReachesIn.step h2)).trans
            (ReachesIn.step h3)).toReaches⟩
        rintro ⟨⟨⟨k', hk'⟩, _⟩⟩
        have heq := halt_unique MR.step hev hk' (by cases c'; simp at hnone; subst hnone; rfl) rfl
        apply hk1_eq
        rw [heq]; simp [haltList]
    · right
      have h2 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR checkRVarL
            (ML.initialState, c'.var, o1) (nilL ML) c'.stk Ab) =
          some (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR failL
            (ML.initialState, c'.var, o1) (nilL ML) c'.stk Ab) := by
        rw [TM_step]; simp [compileOp, TM2.stepAux, hvar, mcfgFull]; rfl
      refine ⟨?_, (ML.initialState, c'.var, o1), c'.stk, Ab,
        (((ReachesIn.step h1).trans hsim).trans (ReachesIn.step h2)).toReaches⟩
      rintro ⟨⟨⟨k', hk'⟩, _⟩⟩
      have heq := halt_unique MR.step hev hk' (by cases c'; simp at hnone; subst hnone; rfl) rfl
      exact hvar (congrArg TM2.Cfg.var heq)
  · right
    refine ⟨?_, v', SR', A', ((ReachesIn.step h1).trans hfail).toReaches⟩
    rintro ⟨⟨⟨k', hk'⟩, hle⟩⟩
    exact hno k' hle (haltList MR ([true].map eR'.symm)) hk' rfl

private lemma eval_finClear_from (i : ℕ) (hi : i < 17) (o : Option Bool) (A : AuxK → List Bool)
    (hpre : ∀ j : AuxK, auxIdx j < i → A j = []) :
    ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (finClearL ⟨i, hi⟩) o A)
      (some (haltList (TM ML MR eL eL' eR eR' prog startPC retL retR) [true]))
      ((∑ j : AuxK, (A j).length) + 17 - i) := by
  let curK : AuxK := auxOfFin ⟨i, hi⟩
  have hcur_idx : auxIdx curK = i := auxIdx_auxOfFin ⟨i, hi⟩
  have hclear_one : ∀ (xs : List Bool) (o0 : Option Bool) (A0 : AuxK → List Bool),
      A0 curK = xs → (∀ j : AuxK, auxIdx j < i → A0 j = []) →
      ∃ o1, ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (finClearL ⟨i, hi⟩) o0 A0)
        (some (if h : i + 1 < 17 then
            mcfg ML MR eL eL' eR eR' prog startPC retL retR (finClearL ⟨i + 1, h⟩) o1
              (Function.update A0 curK [])
          else
            haltList (TM ML MR eL eL' eR eR' prog startPC retL retR) [true]))
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro o0 A0 hA0 hpre0
      have hupd : Function.update A0 curK [] = A0 := by
        funext j; by_cases h : j = curK <;> simp [Function.update, h, hA0]
      by_cases hlt : i + 1 < 17
      · refine ⟨none, ReachesIn.step ?_⟩
        simp only [hlt, dite_true, hupd]
        change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (finClearL ⟨i, hi⟩) _ _ _ _) = _
        rw [TM_step]
        simp [compileOp, TM2.stepAux, mkStk, update_mkStk_A, curK, hA0, hupd, hlt, mcfg]; rfl
      · refine ⟨none, ReachesIn.step ?_⟩
        simp only [hlt, dite_false]
        have hA0_nil : A0 = nilA := by
          funext j
          by_cases hj : auxIdx j < i
          · exact hpre0 j hj
          · have hltj := auxIdx_lt j
            have hjeq : j = curK := by
              rw [← auxOfFin_auxIdx j]
              congr 1; exact Fin.ext (by dsimp only; omega)
            subst hjeq; exact hA0
        change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (finClearL ⟨i, hi⟩) _ _ _ _) =
          some (haltList (TM ML MR eL eL' eR eR' prog startPC retL retR) ([true] : List Bool))
        rw [haltList_eq ML MR eL eL' eR eR' prog startPC retL retR]
        rw [TM_step]
        simp [compileOp, TM2.stepAux, mkStk, update_mkStk_A, hlt, hA0_nil]; rfl
    | cons b bs ih =>
      intro o0 A0 hA0 hpre0
      have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfg ML MR eL eL' eR eR' prog startPC retL retR (finClearL ⟨i, hi⟩) o0 A0) =
          some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (finClearL ⟨i, hi⟩) (some b)
            (Function.update A0 curK bs)) := by
        change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (finClearL ⟨i, hi⟩) _ _ _ _) = _
        rw [TM_step]; simp [compileOp, TM2.stepAux, mkStk, update_mkStk_A, curK, hA0, mcfg]; rfl
      have hpre1 : ∀ j : AuxK, auxIdx j < i → Function.update A0 curK bs j = [] := by
        intro j hj
        have hne : j ≠ curK := fun h => by rw [h, hcur_idx] at hj; omega
        simp [Function.update, hne, hpre0 j hj]
      obtain ⟨o1, hr⟩ := ih (some b) (Function.update A0 curK bs) (by simp) hpre1
      rw [Function.update_idem] at hr
      exact ⟨o1, ((ReachesIn.step h1).trans hr).mono (by simp; omega)⟩
  obtain ⟨o1, h1⟩ := hclear_one (A curK) o A rfl hpre
  by_cases hlt : i + 1 < 17
  · simp only [hlt, dite_true] at h1
    let A1 := Function.update A curK []
    have hpre1 : ∀ j : AuxK, auxIdx j < i + 1 → A1 j = [] := by
      intro j hj
      by_cases hjeq : j = curK
      · subst hjeq; simp [A1]
      · have hjlt : auxIdx j < i := by
          have : auxIdx j ≠ i := by
            intro heq; apply hjeq
            rw [← auxOfFin_auxIdx j]
            congr 1; exact Fin.ext heq
          omega
        simp [A1, hjeq, hpre j hjlt]
    have hr := eval_finClear_from (i + 1) hlt o1 A1 hpre1
    have hsum : (A curK).length + ∑ j : AuxK, (A1 j).length = ∑ j : AuxK, (A j).length := by
      rw [auxK_sum (fun j => (A1 j).length), auxK_sum (fun j => (A j).length)]
      dsimp only [A1]
      generalize curK = ck
      cases ck <;> simp [Function.update] <;> omega
    exact (h1.trans hr).mono (by omega)
  · simp only [hlt, dite_false] at h1
    have hle : (A curK).length ≤ ∑ j : AuxK, (A j).length := by
      rw [auxK_sum (fun j => (A j).length)]
      generalize curK = ck
      cases ck <;> omega
    exact h1.mono (by omega)
termination_by 17 - i

private lemma eval_haltAccept (p : PC) (hp : prog p = .haltAccept)
    (o : Option Bool) (A : AuxK → List Bool) :
    ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A)
      (some (haltList (TM ML MR eL eL' eR eR' prog startPC retL retR) [true]))
      ((∑ j : AuxK, (A j).length) + 18) := by
  have h1 : (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) o A) =
      some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (finClearL 0) o A) := by
    change (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfgFull ML MR eL eL' eR eR' prog startPC retL retR (pcL p 0) _ _ _ _) = _
    rw [TM_step]; simp [compileOp, hp, TM2.stepAux, mcfg]; rfl
  have h2 := eval_finClear_from ML MR eL eL' eR eR' prog startPC retL retR
    0 (by decide) o A (fun j hj => by omega)
  exact ((ReachesIn.step h1).trans h2).mono (by omega)

private def encUnary (a : ℕ) : List Bool :=
  List.replicate a true ++ [false]

private def encW (w : List Bool) : List Bool :=
  w.flatMap (fun b => [true, b]) ++ [false]

private lemma encUnary_length (a : ℕ) : (encUnary a).length = a + 1 := by
  simp [encUnary]

private lemma encW_length (w : List Bool) : (encW w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [encW]
  | cons b bs ih =>
    simp only [encW, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

private lemma eval_readUnary_dichotomy (pLoop pPush pNext pFail : PC) (dst : AuxK)
    (hne : kInp ≠ dst)
    (hLoop : prog pLoop = .branchPop kInp pFail pNext pPush)
    (hPush : prog pPush = .pushN dst true 1 pLoop)
    (hFail : prog pFail = .fail)
    (o : Option Bool) (A : AuxK → List Bool) :
    (∃ (a : ℕ) (rest : List Bool) (o' : Option Bool),
      A kInp = encUnary a ++ rest ∧
      ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
          (Function.update (Function.update A kInp rest) dst (List.replicate a true ++ A dst))))
        (2 * a + 1)) ∨
    (∃ o' A', Reaches (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR failL o' A')) := by
  generalize hxs : A kInp = xs
  induction xs generalizing o A with
  | nil =>
    right
    have s1 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pFail pNext pPush kInp hLoop o A hxs
    have s2 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail none A
    exact ⟨none, A, (s1.trans s2).toReaches⟩
  | cons b bs ih =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pFail pNext pPush kInp hLoop o A b bs hxs
    cases b with
    | false =>
      left
      refine ⟨0, bs, some false, by simp [encUnary], ?_⟩
      have heq : Function.update (Function.update A kInp bs) dst (List.replicate 0 true ++ A dst) =
          Function.update A kInp bs := by
        funext i; by_cases h : i = dst
        · subst h; simp [Function.update, hne.symm]
        · simp [Function.update, h]
      rw [heq]
      simpa using s1
    | true =>
      simp only [ite_true] at s1
      have s2 := eval_pushN ML MR eL eL' eR eR' prog startPC retL retR
        pPush pLoop dst true 1 hPush (some true) (Function.update A kInp bs)
      let A1 := Function.update (Function.update A kInp bs) dst
        (List.replicate 1 true ++ Function.update A kInp bs dst)
      have hA1inp : A1 kInp = bs := by simp [A1, Function.update, hne]
      rcases ih (some true) A1 hA1inp with ⟨a, rest, o', hbs, hr⟩ | ⟨o', A', hf⟩
      · left
        refine ⟨a + 1, rest, o', ?_, ?_⟩
        · rw [hbs]; simp [encUnary, List.replicate_succ]
        · have heq : Function.update (Function.update A1 kInp rest) dst
              (List.replicate a true ++ A1 dst) =
              Function.update (Function.update A kInp rest) dst
                (List.replicate (a + 1) true ++ A dst) := by
            funext i
            by_cases hd : i = dst
            · subst hd
              simp [A1, Function.update, hne.symm, List.replicate_succ']
            · by_cases hi : i = kInp
              · subst hi; simp [Function.update, hd]
              · simp [A1, Function.update, hd, hi]
          rw [heq] at hr
          exact ((s1.trans s2).trans hr).mono (by omega)
      · right
        exact ⟨o', A', ((s1.trans s2).toReaches.elim fun k1 hk1 => hf.elim fun k2 hk2 =>
          ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩)⟩

private lemma eval_mulAdd (pLoop pStep pNext : PC) (cntStk valStk accStk tmpStk : AuxK)
    (hcv : cntStk ≠ valStk) (hca : cntStk ≠ accStk) (hct : cntStk ≠ tmpStk)
    (hva : valStk ≠ accStk) (hvt : valStk ≠ tmpStk) (hat : accStk ≠ tmpStk)
    (hLoop : prog pLoop = .branchPop cntStk pNext pStep pStep)
    (hStep : prog pStep = .copy valStk accStk tmpStk pLoop)
    (o : Option Bool) (A : AuxK → List Bool) (c v a : ℕ)
    (hcnt : A cntStk = List.replicate c true)
    (hval : A valStk = List.replicate v true)
    (hacc : A accStk = List.replicate a true)
    (htmp : A tmpStk = []) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
        (Function.update (Function.update A cntStk []) accStk (List.replicate (c * v + a) true))))
      (c * (2 * v + 3) + 1) := by
  induction c generalizing a o A with
  | zero =>
    refine ⟨none, ?_⟩
    have s1 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pNext pStep pStep cntStk hLoop o A (by simpa using hcnt)
    have heq : Function.update (Function.update A cntStk []) accStk (List.replicate (0 * v + a) true) = A := by
      funext i
      by_cases ha : i = accStk
      · subst ha; simp [Function.update, hacc]
      · by_cases hc : i = cntStk
        · subst hc; simp [Function.update, ha, hcnt]
        · simp [Function.update, ha, hc]
    rw [heq]
    exact s1.mono (by omega)
  | succ c ih =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pNext pStep pStep cntStk hLoop o A true (List.replicate c true)
      (by simpa [List.replicate_succ] using hcnt)
    simp only [ite_true] at s1
    let A1 := Function.update A cntStk (List.replicate c true)
    obtain ⟨o2, s2⟩ := eval_copy ML MR eL eL' eR eR' prog startPC retL retR
      pStep pLoop valStk accStk tmpStk hva hvt hat hStep (some true) A1
      (by simp [A1, hct.symm, htmp])
    let A2 := Function.update A1 accStk ((A1 valStk).reverse ++ A1 accStk)
    have hA1val : A1 valStk = List.replicate v true := by simp [A1, hcv.symm, hval]
    have hA1acc : A1 accStk = List.replicate a true := by simp [A1, hca.symm, hacc]
    have hA2acc : A2 accStk = List.replicate (v + a) true := by
      simp only [A2, Function.update_self, hA1val, hA1acc, List.reverse_replicate, ← List.replicate_add]
    obtain ⟨o3, s3⟩ := ih o2 A2 (v + a)
      (by simp [A2, A1, Function.update, hca])
      (by simp [A2, A1, Function.update, hva, hcv.symm, hval])
      hA2acc
      (by simp [A2, A1, Function.update, hat.symm, hct.symm, htmp])
    have heq : Function.update (Function.update A2 cntStk []) accStk
        (List.replicate (c * v + (v + a)) true) =
        Function.update (Function.update A cntStk []) accStk
          (List.replicate ((c + 1) * v + a) true) := by
      funext i
      by_cases ha : i = accStk
      · subst ha; simp [Function.update, show c * v + (v + a) = (c + 1) * v + a by ring]
      · by_cases hc : i = cntStk
        · subst hc; simp [Function.update, ha]
        · simp [A2, A1, Function.update, ha, hc]
    rw [heq] at s3
    refine ⟨o3, ((s1.trans s2).trans s3).mono ?_⟩
    rw [hA1val, List.length_replicate]
    ring_nf; omega

private lemma eval_pow2 (pInit pLoop pDbl pNext : PC) (src dst tmp : AuxK)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (hInit : prog pInit = .pushN dst true 1 pLoop)
    (hLoop : prog pLoop = .branchPop src pNext pDbl pDbl)
    (hDbl : prog pDbl = .double dst tmp pLoop)
    (o : Option Bool) (A : AuxK → List Bool) (k : ℕ)
    (hsrc : A src = List.replicate k true) (hdst : A dst = []) (htmp : A tmp = []) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pInit 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
        (Function.update (Function.update A src []) dst (List.replicate (2 ^ k) true))))
      (3 * 2 ^ k + 3 * k + 2) := by
  have hloop : ∀ (k r : ℕ) (o0 : Option Bool) (A0 : AuxK → List Bool),
      A0 src = List.replicate k true → A0 dst = List.replicate r true → A0 tmp = [] →
      ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o0 A0)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
          (Function.update (Function.update A0 src []) dst (List.replicate (r * 2 ^ k) true))))
        (3 * r * (2 ^ k - 1) + 3 * k + 1) := by
    intro k
    induction k with
    | zero =>
      intro r o0 A0 hs0 hd0 _
      refine ⟨none, ?_⟩
      have s1 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
        pLoop pNext pDbl pDbl src hLoop o0 A0 (by simpa using hs0)
      have heq : Function.update (Function.update A0 src []) dst (List.replicate (r * 2 ^ 0) true) = A0 := by
        funext i
        by_cases hd : i = dst
        · subst hd; simp [Function.update, hd0]
        · by_cases hs : i = src
          · subst hs; simp [Function.update, hd, hs0]
          · simp [Function.update, hd, hs]
      rw [heq]
      exact s1.mono (by simp)
    | succ k ih =>
      intro r o0 A0 hs0 hd0 ht0
      have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pLoop pNext pDbl pDbl src hLoop o0 A0 true (List.replicate k true)
        (by simpa [List.replicate_succ] using hs0)
      simp only [ite_true] at s1
      let A1 := Function.update A0 src (List.replicate k true)
      obtain ⟨o2, s2⟩ := eval_double ML MR eL eL' eR eR' prog startPC retL retR
        pDbl pLoop dst tmp hdt hDbl (some true) A1 r
        (by simp [A1, hsd.symm, hd0])
        (by simp [A1, hst.symm, ht0])
      let A2 := Function.update A1 dst (List.replicate (2 * r) true)
      obtain ⟨o3, s3⟩ := ih (2 * r) o2 A2
        (by simp [A2, A1, Function.update, hsd])
        (by simp [A2])
        (by simp [A2, A1, Function.update, hdt.symm, hst.symm, ht0])
      have heq : Function.update (Function.update A2 src []) dst
          (List.replicate (2 * r * 2 ^ k) true) =
          Function.update (Function.update A0 src []) dst
            (List.replicate (r * 2 ^ (k + 1)) true) := by
        funext i
        by_cases hd : i = dst
        · subst hd; simp [Function.update, show 2 * r * 2 ^ k = r * 2 ^ (k + 1) by rw [pow_succ]; ring]
        · by_cases hs : i = src
          · subst hs; simp [Function.update, hd]
          · simp [A2, A1, Function.update, hd, hs]
      rw [heq] at s3
      refine ⟨o3, ((s1.trans s2).trans s3).mono ?_⟩
      have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      rw [hpow]
      zify [h2pos, (show 1 ≤ 2 * 2 ^ k by omega)]
      ring_nf; omega
  have s0 := eval_pushN ML MR eL eL' eR eR' prog startPC retL retR
    pInit pLoop dst true 1 hInit o A
  let A0 := Function.update A dst (List.replicate 1 true ++ A dst)
  obtain ⟨o', sl⟩ := hloop k 1 o A0
    (by simp [A0, hsd, hsrc])
    (by simp [A0, hdst])
    (by simp [A0, hdt.symm, htmp])
  have heq : Function.update (Function.update A0 src []) dst (List.replicate (1 * 2 ^ k) true) =
      Function.update (Function.update A src []) dst (List.replicate (2 ^ k) true) := by
    funext i
    by_cases hd : i = dst
    · subst hd; simp [Function.update]
    · by_cases hs : i = src
      · subst hs; simp [Function.update, hd]
      · simp [A0, Function.update, hd, hs]
  rw [heq] at sl
  exact ⟨o', (s0.trans sl).mono (by omega)⟩

private lemma eval_u2b (pLoop pStep pClr pNext : PC)
    (hLoop : prog pLoop = .branchPop kT2 pClr pStep pStep)
    (hStep : prog pStep = .halveBit kT1 kT3 kZBuf pLoop)
    (hClr : prog pClr = .clear kT1 pNext)
    (o : Option Bool) (A : AuxK → List Bool) (r len : ℕ)
    (ht1 : A kT1 = List.replicate r true) (ht2 : A kT2 = List.replicate len true)
    (ht3 : A kT3 = []) (hz : A kZBuf = []) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
        (Function.update (Function.update (Function.update A kT1 []) kT2 []) kZBuf
          (bits len r).reverse)))
      ((len + 1) * (r + 3) + 1) := by
  have hloop : ∀ (len r : ℕ) (acc : List Bool) (o0 : Option Bool) (A0 : AuxK → List Bool),
      A0 kT1 = List.replicate r true → A0 kT2 = List.replicate len true →
      A0 kT3 = [] → A0 kZBuf = acc →
      ∃ (r' : ℕ) (o' : Option Bool), r' ≤ r ∧
        ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
          (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o0 A0)
          (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pClr 0) o'
            (Function.update (Function.update (Function.update A0 kT1 (List.replicate r' true))
              kT2 []) kZBuf ((bits len r).reverse ++ acc))))
          (len * (r + 3) + 1) := by
    intro len
    induction len with
    | zero =>
      intro r acc o0 A0 ht10 ht20 _ hz0
      refine ⟨r, none, le_rfl, ?_⟩
      have s1 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
        pLoop pClr pStep pStep kT2 hLoop o0 A0 (by simpa using ht20)
      have heq : Function.update (Function.update (Function.update A0 kT1 (List.replicate r true))
          kT2 []) kZBuf ((bits 0 r).reverse ++ acc) = A0 := by
        funext i
        by_cases hz' : i = kZBuf
        · subst hz'; simp [Function.update, bits_zero, hz0]
        · by_cases h2 : i = kT2
          · subst h2; simp [Function.update, hz', ht20]
          · by_cases h1 : i = kT1
            · subst h1; simp [Function.update, hz', h2, ht10]
            · simp [Function.update, hz', h2, h1]
      rw [heq]
      exact s1.mono (by simp)
    | succ len ih =>
      intro r acc o0 A0 ht10 ht20 ht30 hz0
      have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pLoop pClr pStep pStep kT2 hLoop o0 A0 true (List.replicate len true)
        (by simpa [List.replicate_succ] using ht20)
      simp only [ite_true] at s1
      let A1 := Function.update A0 kT2 (List.replicate len true)
      obtain ⟨o2, s2⟩ := eval_halveBit ML MR eL eL' eR eR' prog startPC retL retR
        pStep pLoop kT1 kT3 kZBuf (by decide) (by decide) (by decide) hStep (some true) A1 r
        (by simp [A1, ht10]) (by simp [A1, ht30])
      let A2 := Function.update (Function.update A1 kT1 (List.replicate (r / 2) true))
        kZBuf (decide (r % 2 = 1) :: A1 kZBuf)
      have hA1z : A1 kZBuf = acc := by simp [A1, hz0]
      obtain ⟨r', o3, hr'le, s3⟩ := ih (r / 2) (decide (r % 2 = 1) :: acc) o2 A2
        (by simp [A2, Function.update])
        (by simp [A2, A1, Function.update])
        (by simp [A2, A1, Function.update, ht30])
        (by simp [A2, hA1z])
      have heq : Function.update (Function.update (Function.update A2 kT1 (List.replicate r' true))
          kT2 []) kZBuf ((bits len (r / 2)).reverse ++ decide (r % 2 = 1) :: acc) =
          Function.update (Function.update (Function.update A0 kT1 (List.replicate r' true))
            kT2 []) kZBuf ((bits (len + 1) r).reverse ++ acc) := by
        funext i
        by_cases hz' : i = kZBuf
        · subst hz'; simp [Function.update, bits_succ]
        · by_cases h2 : i = kT2
          · subst h2; simp [Function.update, hz']
          · by_cases h1 : i = kT1
            · subst h1; simp [Function.update, hz', h2]
            · simp [A2, A1, Function.update, hz', h2, h1]
      rw [heq] at s3
      refine ⟨r', o3, hr'le.trans (Nat.div_le_self r 2), ((s1.trans s2).trans s3).mono ?_⟩
      have hdiv : r / 2 ≤ r := Nat.div_le_self r 2
      have hmul : len * (r / 2 + 3) ≤ len * (r + 3) := Nat.mul_le_mul_left len (by omega)
      nlinarith
  obtain ⟨r', o1, hr'le, s1⟩ := hloop len r [] o A ht1 ht2 ht3 hz
  simp only [List.append_nil] at s1
  let A1 := Function.update (Function.update (Function.update A kT1 (List.replicate r' true))
    kT2 []) kZBuf (bits len r).reverse
  obtain ⟨o2, s2⟩ := eval_clear ML MR eL eL' eR eR' prog startPC retL retR
    pClr pNext kT1 hClr o1 A1
  have hA1t1 : A1 kT1 = List.replicate r' true := by simp [A1, Function.update]
  have heq : Function.update A1 kT1 [] =
      Function.update (Function.update (Function.update A kT1 []) kT2 []) kZBuf
        (bits len r).reverse := by
    funext i
    by_cases h1 : i = kT1
    · subst h1; simp [Function.update]
    · by_cases hz' : i = kZBuf
      · subst hz'; simp [A1, Function.update, h1]
      · by_cases h2 : i = kT2
        · subst h2; simp [A1, Function.update, h1, hz']
        · simp [A1, Function.update, h1, hz', h2]
  rw [heq] at s2
  refine ⟨o2, (s1.trans s2).mono ?_⟩
  rw [hA1t1, List.length_replicate]
  nlinarith

private lemma eval_readW_dichotomy (pTag pBud pBit pDone pFail : PC)
    (hTag : prog pTag = .branchPop kInp pFail pDone pBud)
    (hBud : prog pBud = .branchPop kBud pFail pBit pBit)
    (hBit : prog pBit = .movePop kInp kWBuf pFail pTag)
    (hFail : prog pFail = .fail)
    (o : Option Bool) (A : AuxK → List Bool) (B : ℕ) (acc : List Bool)
    (hbud : A kBud = List.replicate B true) (hw : A kWBuf = acc) :
    (∃ (w rest : List Bool) (o' : Option Bool), w.length ≤ B ∧ A kInp = encW w ++ rest ∧
      ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pTag 0) o A)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pDone 0) o'
          (Function.update (Function.update (Function.update A kInp rest) kBud
            (List.replicate (B - w.length) true)) kWBuf (w.reverse ++ acc))))
        (3 * w.length + 1)) ∨
    (∃ o' A', Reaches (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pTag 0) o A)
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR failL o' A')) := by
  generalize hxs : A kInp = xs
  match xs with
  | [] =>
    right
    have s1 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
      pTag pFail pDone pBud kInp hTag o A hxs
    have s2 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail none A
    exact ⟨none, A, (s1.trans s2).toReaches⟩
  | false :: rest =>
    left
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pTag pFail pDone pBud kInp hTag o A false rest hxs
    simp only [Bool.false_eq_true, ite_false] at s1
    refine ⟨[], rest, some false, Nat.zero_le B, by simp [encW], ?_⟩
    have heq : Function.update (Function.update (Function.update A kInp rest) kBud
        (List.replicate (B - 0) true)) kWBuf ([] ++ acc) = Function.update A kInp rest := by
      funext i
      by_cases hw' : i = kWBuf
      · subst hw'; simp [Function.update, hw]
      · by_cases hb : i = kBud
        · subst hb; simp [Function.update, hw', hbud]
        · simp [Function.update, hw', hb]
    simp only [List.length_nil, List.reverse_nil]; rw [heq]; exact s1
  | [true] =>
    right
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pTag pFail pDone pBud kInp hTag o A true [] hxs
    simp only [ite_true] at s1
    let A1 := Function.update A kInp []
    cases B with
    | zero =>
      have s2 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
        pBud pFail pBit pBit kBud hBud (some true) A1 (by simp [A1, hbud])
      have s3 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail none A1
      exact ⟨none, A1, ((s1.trans s2).trans s3).toReaches⟩
    | succ B' =>
      have s2 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pBud pFail pBit pBit kBud hBud (some true) A1 true (List.replicate B' true)
        (by simp [A1, hbud, List.replicate_succ])
      simp only [ite_true] at s2
      let A2 := Function.update A1 kBud (List.replicate B' true)
      have s3 := eval_movePop_nil ML MR eL eL' eR eR' prog startPC retL retR
        pBit pFail pTag kInp kWBuf hBit (some true) A2 (by simp [A2, A1, Function.update])
      have s4 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail none A2
      exact ⟨none, A2, (((s1.trans s2).trans s3).trans s4).toReaches⟩
  | true :: b :: rest =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pTag pFail pDone pBud kInp hTag o A true (b :: rest) hxs
    simp only [ite_true] at s1
    let A1 := Function.update A kInp (b :: rest)
    cases B with
    | zero =>
      right
      have s2 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
        pBud pFail pBit pBit kBud hBud (some true) A1 (by simp [A1, hbud])
      have s3 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail none A1
      exact ⟨none, A1, ((s1.trans s2).trans s3).toReaches⟩
    | succ B' =>
      have s2 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pBud pFail pBit pBit kBud hBud (some true) A1 true (List.replicate B' true)
        (by simp [A1, hbud, List.replicate_succ])
      simp only [ite_true] at s2
      let A2 := Function.update A1 kBud (List.replicate B' true)
      have s3 := eval_movePop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pBit pFail pTag kInp kWBuf (by decide) hBit (some true) A2 b rest
        (by simp [A2, A1, Function.update])
      let A3 := Function.update (Function.update A2 kInp rest) kWBuf (b :: A2 kWBuf)
      have hA3inp : A3 kInp = rest := by simp [A3, Function.update]
      have hA3bud : A3 kBud = List.replicate B' true := by simp [A3, A2, Function.update]
      have hA3w : A3 kWBuf = b :: acc := by simp [A3, A2, A1, Function.update, hw]
      have hterm : (A3 kInp).length < (A kInp).length := by rw [hA3inp, hxs]; simp
      rcases eval_readW_dichotomy pTag pBud pBit pDone pFail hTag hBud hBit hFail
          (some b) A3 B' (b :: acc) hA3bud hA3w with
        ⟨w, rest', o', hwlen, hrest, hr⟩ | ⟨o', A', hf⟩
      · left
        rw [hA3inp] at hrest
        refine ⟨b :: w, rest', o', by simp; omega, ?_, ?_⟩
        · rw [hrest]; simp [encW]
        · have heq : Function.update (Function.update (Function.update A3 kInp rest') kBud
              (List.replicate (B' - w.length) true)) kWBuf (w.reverse ++ b :: acc) =
              Function.update (Function.update (Function.update A kInp rest') kBud
                (List.replicate (B' + 1 - (b :: w).length) true)) kWBuf ((b :: w).reverse ++ acc) := by
            funext i
            by_cases hw' : i = kWBuf
            · subst hw'; simp [Function.update]
            · by_cases hb : i = kBud
              · subst hb; simp [Function.update, hw']
              · by_cases hi : i = kInp
                · subst hi; simp [Function.update, hw', hb]
                · simp [A3, A2, A1, Function.update, hw', hb, hi]
          rw [heq] at hr
          exact (((s1.trans s2).trans s3).trans hr).mono (by simp; omega)
      · right
        exact ⟨o', A', (((s1.trans s2).trans s3).toReaches.elim fun k1 hk1 => hf.elim fun k2 hk2 =>
          ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩)⟩
termination_by (A kInp).length

private lemma eval_moveGap_dichotomy (pGap pMov pNext pFail : PC) (src dst : AuxK)
    (his : kInp ≠ src) (hid : kInp ≠ dst) (hsd : src ≠ dst)
    (hGap : prog pGap = .branchPop kInp pFail pNext pMov)
    (hMov : prog pMov = .movePop src dst pFail pGap)
    (hFail : prog pFail = .fail)
    (o : Option Bool) (A : AuxK → List Bool) (rem cur : ℕ)
    (hsrc : A src = List.replicate rem true) (hdst : A dst = List.replicate cur true) :
    (∃ (a : ℕ) (rest : List Bool) (o' : Option Bool), a ≤ rem ∧ A kInp = encUnary a ++ rest ∧
      ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pGap 0) o A)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
          (Function.update (Function.update (Function.update A kInp rest) src
            (List.replicate (rem - a) true)) dst (List.replicate (cur + a) true))))
        (2 * a + 1)) ∨
    (∃ o' A', Reaches (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pGap 0) o A)
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR failL o' A')) := by
  generalize hxs : A kInp = xs
  induction xs generalizing rem cur o A with
  | nil =>
    right
    have s1 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
      pGap pFail pNext pMov kInp hGap o A hxs
    have s2 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail none A
    exact ⟨none, A, (s1.trans s2).toReaches⟩
  | cons b bs ih =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pGap pFail pNext pMov kInp hGap o A b bs hxs
    cases b with
    | false =>
      left
      refine ⟨0, bs, some false, Nat.zero_le rem, by simp [encUnary], ?_⟩
      have heq : Function.update (Function.update (Function.update A kInp bs) src
          (List.replicate (rem - 0) true)) dst (List.replicate (cur + 0) true) =
          Function.update A kInp bs := by
        funext i
        by_cases hd : i = dst
        · subst hd; simp [Function.update, hid.symm, hdst]
        · by_cases hs : i = src
          · subst hs; simp [Function.update, hd, his.symm, hsrc]
          · simp [Function.update, hd, hs]
      rw [heq]; simpa using s1
    | true =>
      simp only [ite_true] at s1
      let A1 := Function.update A kInp bs
      cases rem with
      | zero =>
        right
        have s2 := eval_movePop_nil ML MR eL eL' eR eR' prog startPC retL retR
          pMov pFail pGap src dst hMov (some true) A1 (by simp [A1, his.symm, hsrc])
        have s3 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail none A1
        exact ⟨none, A1, ((s1.trans s2).trans s3).toReaches⟩
      | succ rem' =>
        have s2 := eval_movePop_cons ML MR eL eL' eR eR' prog startPC retL retR
          pMov pFail pGap src dst hsd hMov (some true) A1 true (List.replicate rem' true)
          (by simp [A1, his.symm, hsrc, List.replicate_succ])
        let A2 := Function.update (Function.update A1 src (List.replicate rem' true)) dst (true :: A1 dst)
        have hA2inp : A2 kInp = bs := by simp [A2, A1, Function.update, his, hid]
        have hA2src : A2 src = List.replicate rem' true := by simp [A2, Function.update, hsd]
        have hA2dst : A2 dst = List.replicate (cur + 1) true := by
          simp [A2, A1, hid.symm, hdst, List.replicate_succ]
        rcases ih (some true) A2 rem' (cur + 1) hA2src hA2dst hA2inp with
          ⟨a, rest, o', ha, hbs, hr⟩ | ⟨o', A', hf⟩
        · left
          refine ⟨a + 1, rest, o', by omega, by rw [hbs]; simp [encUnary, List.replicate_succ], ?_⟩
          have heq : Function.update (Function.update (Function.update A2 kInp rest) src
              (List.replicate (rem' - a) true)) dst (List.replicate (cur + 1 + a) true) =
              Function.update (Function.update (Function.update A kInp rest) src
                (List.replicate (rem' + 1 - (a + 1)) true)) dst (List.replicate (cur + (a + 1)) true) := by
            funext i
            by_cases hd : i = dst
            · subst hd; simp [Function.update, show cur + 1 + a = cur + (a + 1) by omega]
            · by_cases hs : i = src
              · subst hs; simp [Function.update, hd]
              · by_cases hi : i = kInp
                · subst hi; simp [Function.update, hd, hs]
                · simp [A2, A1, Function.update, hd, hs, hi]
          rw [heq] at hr
          exact ((s1.trans s2).trans hr).mono (by omega)
        · right
          exact ⟨o', A', ((s1.trans s2).toReaches.elim fun k1 hk1 => hf.elim fun k2 hk2 =>
            ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩)⟩

private lemma eval_eqLoop_dichotomy (pLoop pNext pFail : PC) (k1 k2 : AuxK) (hne : k1 ≠ k2)
    (hLoop : prog pLoop = .popTwo k1 k2 pLoop pFail pFail pNext)
    (hFail : prog pFail = .fail)
    (o : Option Bool) (A : AuxK → List Bool) (a b : ℕ)
    (h1 : A k1 = List.replicate a true) (h2 : A k2 = List.replicate b true) :
    (a = b ∧ ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
        (Function.update (Function.update A k1 []) k2 [])))
      (a + 1)) ∨
    (a ≠ b ∧ ∃ o' A', Reaches (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR failL o' A')) := by
  induction a generalizing b o A with
  | zero =>
    obtain ⟨o1, s1⟩ := eval_popTwo ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pLoop pFail pFail pNext k1 k2 hne hLoop o A
    cases b with
    | zero =>
      left
      simp only [h1, h2, List.replicate_zero, List.tail_nil] at s1
      have heq : Function.update (Function.update A k1 []) k2 [] = A := by
        funext i
        by_cases hk2 : i = k2
        · subst hk2; simp [Function.update, h2]
        · by_cases hk1 : i = k1
          · subst hk1; simp [Function.update, hk2, h1]
          · simp [Function.update, hk2, hk1]
      exact ⟨rfl, o1, by simpa [heq] using s1⟩
    | succ b =>
      right
      simp only [h1, h2, List.replicate_zero, List.replicate_succ, List.tail_nil, List.tail_cons] at s1
      let A1 := Function.update (Function.update A k1 []) k2 (List.replicate b true)
      have s2 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail o1 A1
      exact ⟨by omega, o1, A1, (s1.trans s2).toReaches⟩
  | succ a ih =>
    obtain ⟨o1, s1⟩ := eval_popTwo ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pLoop pFail pFail pNext k1 k2 hne hLoop o A
    cases b with
    | zero =>
      right
      simp only [h1, h2, List.replicate_zero, List.replicate_succ, List.tail_nil, List.tail_cons] at s1
      let A1 := Function.update (Function.update A k1 (List.replicate a true)) k2 []
      have s2 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail o1 A1
      exact ⟨by omega, o1, A1, (s1.trans s2).toReaches⟩
    | succ b =>
      simp only [h1, h2, List.replicate_succ, List.tail_cons] at s1
      let A1 := Function.update (Function.update A k1 (List.replicate a true)) k2 (List.replicate b true)
      rcases ih o1 A1 b (by simp [A1, Function.update, hne]) (by simp [A1]) with
        ⟨hab, o2, hr⟩ | ⟨hab, o2, A', hf⟩
      · left
        have heq : Function.update (Function.update A1 k1 []) k2 [] =
            Function.update (Function.update A k1 []) k2 [] := by
          funext i
          by_cases hk2 : i = k2
          · subst hk2; simp [Function.update]
          · by_cases hk1 : i = k1
            · subst hk1; simp [Function.update, hk2]
            · simp [A1, Function.update, hk2, hk1]
        rw [heq] at hr
        exact ⟨by omega, o2, (s1.trans hr).mono (by omega)⟩
      · right
        exact ⟨by omega, o2, A', (s1.toReaches.elim fun k1 hk1 => hf.elim fun k2 hk2 =>
          ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩)⟩

private lemma eval_cmpLoop (pLoop pGe pLt : PC) (k1 k2 : AuxK) (hne : k1 ≠ k2)
    (hLoop : prog pLoop = .popTwo k1 k2 pLoop pGe pLt pGe)
    (o : Option Bool) (A : AuxK → List Bool) (a b : ℕ)
    (h1 : A k1 = List.replicate a true) (h2 : A k2 = List.replicate b true) :
    (a < b ∧ ∃ (r : ℕ) (o' : Option Bool), r ≤ b ∧
      ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLt 0) o'
          (Function.update (Function.update A k1 []) k2 (List.replicate r true))))
        (a + 1)) ∨
    (b ≤ a ∧ ∃ (r : ℕ) (o' : Option Bool), r ≤ a ∧
      ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pGe 0) o'
          (Function.update (Function.update A k1 (List.replicate r true)) k2 [])))
        (b + 1)) := by
  induction a generalizing b o A with
  | zero =>
    obtain ⟨o1, s1⟩ := eval_popTwo ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pLoop pGe pLt pGe k1 k2 hne hLoop o A
    cases b with
    | zero =>
      right
      simp only [h1, h2, List.replicate_zero, List.tail_nil] at s1
      exact ⟨le_rfl, 0, o1, le_rfl, s1⟩
    | succ b =>
      left
      simp only [h1, h2, List.replicate_zero, List.replicate_succ, List.tail_nil, List.tail_cons] at s1
      exact ⟨Nat.zero_lt_succ b, b, o1, Nat.le_succ b, s1⟩
  | succ a ih =>
    obtain ⟨o1, s1⟩ := eval_popTwo ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pLoop pGe pLt pGe k1 k2 hne hLoop o A
    cases b with
    | zero =>
      right
      simp only [h1, h2, List.replicate_zero, List.replicate_succ, List.tail_nil, List.tail_cons] at s1
      exact ⟨Nat.zero_le _, a, o1, Nat.le_succ a, s1⟩
    | succ b =>
      simp only [h1, h2, List.replicate_succ, List.tail_cons] at s1
      let A1 := Function.update (Function.update A k1 (List.replicate a true)) k2 (List.replicate b true)
      rcases ih o1 A1 b (by simp [A1, Function.update, hne]) (by simp [A1]) with
        ⟨hlt, r, o2, hrle, hr⟩ | ⟨hge, r, o2, hrle, hr⟩
      · left
        have heq : Function.update (Function.update A1 k1 []) k2 (List.replicate r true) =
            Function.update (Function.update A k1 []) k2 (List.replicate r true) := by
          funext i
          by_cases hk2 : i = k2
          · subst hk2; simp [Function.update]
          · by_cases hk1 : i = k1
            · subst hk1; simp [Function.update, hk2]
            · simp [A1, Function.update, hk2, hk1]
        rw [heq] at hr
        exact ⟨by omega, r, o2, by omega, (s1.trans hr).mono (by omega)⟩
      · right
        have heq : Function.update (Function.update A1 k1 (List.replicate r true)) k2 [] =
            Function.update (Function.update A k1 (List.replicate r true)) k2 [] := by
          funext i
          by_cases hk2 : i = k2
          · subst hk2; simp [Function.update]
          · by_cases hk1 : i = k1
            · subst hk1; simp [Function.update, hk2]
            · simp [A1, Function.update, hk2, hk1]
        rw [heq] at hr
        exact ⟨by omega, r, o2, by omega, (s1.trans hr).mono (by omega)⟩

private lemma eval_decDiff_dichotomy (pDiff pDec pDone pFail : PC)
    (hDiff : prog pDiff = .branchPop kInp pFail pDone pDec)
    (hDec : prog pDec = .popTwo kT1 kT2 pDiff pFail pFail pFail)
    (hFail : prog pFail = .fail)
    (o : Option Bool) (A : AuxK → List Bool) (k P : ℕ)
    (hk : A kT1 = List.replicate k true) (hP : A kT2 = List.replicate P true) :
    (∃ (d : ℕ) (rest : List Bool) (o' : Option Bool), d ≤ k ∧ d ≤ P ∧ A kInp = encUnary d ++ rest ∧
      ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
        (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pDiff 0) o A)
        (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pDone 0) o'
          (Function.update (Function.update (Function.update A kInp rest) kT1
            (List.replicate (k - d) true)) kT2 (List.replicate (P - d) true))))
        (2 * d + 1)) ∨
    (∃ o' A', Reaches (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pDiff 0) o A)
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR failL o' A')) := by
  generalize hxs : A kInp = xs
  induction xs generalizing k P o A with
  | nil =>
    right
    have s1 := eval_branchPop_nil ML MR eL eL' eR eR' prog startPC retL retR
      pDiff pFail pDone pDec kInp hDiff o A hxs
    have s2 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail none A
    exact ⟨none, A, (s1.trans s2).toReaches⟩
  | cons b bs ih =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pDiff pFail pDone pDec kInp hDiff o A b bs hxs
    cases b with
    | false =>
      left
      refine ⟨0, bs, some false, Nat.zero_le k, Nat.zero_le P, by simp [encUnary], ?_⟩
      have heq : Function.update (Function.update (Function.update A kInp bs) kT1
          (List.replicate (k - 0) true)) kT2 (List.replicate (P - 0) true) =
          Function.update A kInp bs := by
        funext i
        by_cases h2 : i = kT2
        · subst h2; simp [Function.update, hP]
        · by_cases h1 : i = kT1
          · subst h1; simp [Function.update, h2, hk]
          · simp [Function.update, h2, h1]
      rw [heq]; simpa using s1
    | true =>
      simp only [ite_true] at s1
      let A1 := Function.update A kInp bs
      obtain ⟨o2, s2⟩ := eval_popTwo ML MR eL eL' eR eR' prog startPC retL retR
        pDec pDiff pFail pFail pFail kT1 kT2 (by decide) hDec (some true) A1
      have hA1t1 : A1 kT1 = List.replicate k true := by simp [A1, hk]
      have hA1t2 : A1 kT2 = List.replicate P true := by simp [A1, hP]
      cases k with
      | zero =>
        right
        simp only [hA1t1, hA1t2, List.replicate_zero, List.tail_nil] at s2
        cases P with
        | zero =>
          simp only [List.replicate_zero, List.tail_nil] at s2
          let A2 := Function.update (Function.update A1 kT1 []) kT2 []
          have s3 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail o2 A2
          exact ⟨o2, A2, ((s1.trans s2).trans s3).toReaches⟩
        | succ P' =>
          simp only [List.replicate_succ, List.tail_cons] at s2
          let A2 := Function.update (Function.update A1 kT1 []) kT2 (List.replicate P' true)
          have s3 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail o2 A2
          exact ⟨o2, A2, ((s1.trans s2).trans s3).toReaches⟩
      | succ k' =>
        cases P with
        | zero =>
          right
          simp only [hA1t1, hA1t2, List.replicate_zero, List.replicate_succ, List.tail_nil, List.tail_cons] at s2
          let A2 := Function.update (Function.update A1 kT1 (List.replicate k' true)) kT2 []
          have s3 := eval_failPC ML MR eL eL' eR eR' prog startPC retL retR pFail hFail o2 A2
          exact ⟨o2, A2, ((s1.trans s2).trans s3).toReaches⟩
        | succ P' =>
          simp only [hA1t1, hA1t2, List.replicate_succ, List.tail_cons] at s2
          let A2 := Function.update (Function.update A1 kT1 (List.replicate k' true))
            kT2 (List.replicate P' true)
          rcases ih o2 A2 k' P' (by simp [A2, Function.update]) (by simp [A2])
              (by simp [A2, A1, Function.update]) with
            ⟨d, rest, o', hd1, hd2, hbs, hr⟩ | ⟨o', A', hf⟩
          · left
            refine ⟨d + 1, rest, o', by omega, by omega, by rw [hbs]; simp [encUnary, List.replicate_succ], ?_⟩
            have heq : Function.update (Function.update (Function.update A2 kInp rest) kT1
                (List.replicate (k' - d) true)) kT2 (List.replicate (P' - d) true) =
                Function.update (Function.update (Function.update A kInp rest) kT1
                  (List.replicate (k' + 1 - (d + 1)) true)) kT2 (List.replicate (P' + 1 - (d + 1)) true) := by
              funext i
              by_cases h2 : i = kT2
              · subst h2; simp [Function.update]
              · by_cases h1 : i = kT1
                · subst h1; simp [Function.update, h2]
                · by_cases hi : i = kInp
                  · subst hi; simp [Function.update, h2, h1]
                  · simp [A2, A1, Function.update, h2, h1, hi]
            rw [heq] at hr
            exact ((s1.trans s2).trans hr).mono (by omega)
          · right
            exact ⟨o', A', ((s1.trans s2).toReaches.elim fun k1 hk1 => hf.elim fun k2 hk2 =>
              ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩)⟩

private lemma eval_readUnary_run (pLoop pPush pNext pFail : PC) (dst : AuxK)
    (hne : kInp ≠ dst)
    (hLoop : prog pLoop = .branchPop kInp pFail pNext pPush)
    (hPush : prog pPush = .pushN dst true 1 pLoop)
    (o : Option Bool) (A : AuxK → List Bool) (a : ℕ) (rest : List Bool)
    (hinp : A kInp = encUnary a ++ rest) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pLoop 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
        (Function.update (Function.update A kInp rest) dst (List.replicate a true ++ A dst))))
      (2 * a + 1) := by
  induction a generalizing o A with
  | zero =>
    refine ⟨some false, ?_⟩
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pFail pNext pPush kInp hLoop o A false rest (by simpa [encUnary] using hinp)
    have heq : Function.update (Function.update A kInp rest) dst (List.replicate 0 true ++ A dst) =
        Function.update A kInp rest := by
      funext i; by_cases h : i = dst
      · subst h; simp [Function.update, hne.symm]
      · simp [Function.update, h]
    rw [heq]; simpa using s1
  | succ a ih =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pLoop pFail pNext pPush kInp hLoop o A true (encUnary a ++ rest)
      (by simpa [encUnary, List.replicate_succ] using hinp)
    simp only [ite_true] at s1
    have s2 := eval_pushN ML MR eL eL' eR eR' prog startPC retL retR
      pPush pLoop dst true 1 hPush (some true) (Function.update A kInp (encUnary a ++ rest))
    let A1 := Function.update (Function.update A kInp (encUnary a ++ rest)) dst
      (List.replicate 1 true ++ Function.update A kInp (encUnary a ++ rest) dst)
    obtain ⟨o', hr⟩ := ih (some true) A1 (by simp [A1, Function.update, hne])
    have heq : Function.update (Function.update A1 kInp rest) dst (List.replicate a true ++ A1 dst) =
        Function.update (Function.update A kInp rest) dst (List.replicate (a + 1) true ++ A dst) := by
      funext i
      by_cases hd : i = dst
      · subst hd; simp [A1, Function.update, hne.symm, List.replicate_succ']
      · by_cases hi : i = kInp
        · subst hi; simp [Function.update, hd]
        · simp [A1, Function.update, hd, hi]
    rw [heq] at hr
    exact ⟨o', ((s1.trans s2).trans hr).mono (by omega)⟩

private lemma eval_moveGap_run (pGap pMov pNext pFail : PC) (src dst : AuxK)
    (his : kInp ≠ src) (hid : kInp ≠ dst) (hsd : src ≠ dst)
    (hGap : prog pGap = .branchPop kInp pFail pNext pMov)
    (hMov : prog pMov = .movePop src dst pFail pGap)
    (o : Option Bool) (A : AuxK → List Bool) (a rem cur : ℕ) (ha : a ≤ rem)
    (rest : List Bool) (hinp : A kInp = encUnary a ++ rest)
    (hsrc : A src = List.replicate rem true) (hdst : A dst = List.replicate cur true) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pGap 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pNext 0) o'
        (Function.update (Function.update (Function.update A kInp rest) src
          (List.replicate (rem - a) true)) dst (List.replicate (cur + a) true))))
      (2 * a + 1) := by
  induction a generalizing rem cur o A with
  | zero =>
    refine ⟨some false, ?_⟩
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pGap pFail pNext pMov kInp hGap o A false rest (by simpa [encUnary] using hinp)
    have heq : Function.update (Function.update (Function.update A kInp rest) src
        (List.replicate (rem - 0) true)) dst (List.replicate (cur + 0) true) =
        Function.update A kInp rest := by
      funext i
      by_cases hd : i = dst
      · subst hd; simp [Function.update, hid.symm, hdst]
      · by_cases hs : i = src
        · subst hs; simp [Function.update, hd, his.symm, hsrc]
        · simp [Function.update, hd, hs]
    rw [heq]; simpa using s1
  | succ a ih =>
    cases rem with
    | zero => omega
    | succ rem' =>
      have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pGap pFail pNext pMov kInp hGap o A true (encUnary a ++ rest)
        (by simpa [encUnary, List.replicate_succ] using hinp)
      simp only [ite_true] at s1
      let A1 := Function.update A kInp (encUnary a ++ rest)
      have s2 := eval_movePop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pMov pFail pGap src dst hsd hMov (some true) A1 true (List.replicate rem' true)
        (by simp [A1, his.symm, hsrc, List.replicate_succ])
      let A2 := Function.update (Function.update A1 src (List.replicate rem' true)) dst (true :: A1 dst)
      obtain ⟨o', hr⟩ := ih (some true) A2 rem' (cur + 1) (by omega)
        (by simp [A2, A1, Function.update, his, hid])
        (by simp [A2, Function.update, hsd])
        (by simp [A2, A1, hid.symm, hdst, List.replicate_succ])
      have heq : Function.update (Function.update (Function.update A2 kInp rest) src
          (List.replicate (rem' - a) true)) dst (List.replicate (cur + 1 + a) true) =
          Function.update (Function.update (Function.update A kInp rest) src
            (List.replicate (rem' + 1 - (a + 1)) true)) dst (List.replicate (cur + (a + 1)) true) := by
        funext i
        by_cases hd : i = dst
        · subst hd; simp [Function.update, show cur + 1 + a = cur + (a + 1) by omega]
        · by_cases hs : i = src
          · subst hs; simp [Function.update, hd]
          · by_cases hi : i = kInp
            · subst hi; simp [Function.update, hd, hs]
            · simp [A2, A1, Function.update, hd, hs, hi]
      rw [heq] at hr
      exact ⟨o', ((s1.trans s2).trans hr).mono (by omega)⟩

private lemma eval_readW_run (pTag pBud pBit pDone pFail : PC)
    (hTag : prog pTag = .branchPop kInp pFail pDone pBud)
    (hBud : prog pBud = .branchPop kBud pFail pBit pBit)
    (hBit : prog pBit = .movePop kInp kWBuf pFail pTag)
    (o : Option Bool) (A : AuxK → List Bool) (B : ℕ) (w rest acc : List Bool)
    (hwlen : w.length ≤ B) (hinp : A kInp = encW w ++ rest)
    (hbud : A kBud = List.replicate B true) (hw : A kWBuf = acc) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pTag 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pDone 0) o'
        (Function.update (Function.update (Function.update A kInp rest) kBud
          (List.replicate (B - w.length) true)) kWBuf (w.reverse ++ acc))))
      (3 * w.length + 1) := by
  induction w generalizing B acc o A with
  | nil =>
    refine ⟨some false, ?_⟩
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pTag pFail pDone pBud kInp hTag o A false rest (by simpa [encW] using hinp)
    have heq : Function.update (Function.update (Function.update A kInp rest) kBud
        (List.replicate (B - 0) true)) kWBuf ([] ++ acc) = Function.update A kInp rest := by
      funext i
      by_cases hw' : i = kWBuf
      · subst hw'; simp [Function.update, hw]
      · by_cases hb : i = kBud
        · subst hb; simp [Function.update, hw', hbud]
        · simp [Function.update, hw', hb]
    simp only [List.length_nil, List.reverse_nil]; rw [heq]; simpa using s1
  | cons b bs ih =>
    cases B with
    | zero => simp at hwlen
    | succ B' =>
      have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pTag pFail pDone pBud kInp hTag o A true (b :: encW bs ++ rest)
        (by simpa [encW] using hinp)
      simp only [ite_true] at s1
      let A1 := Function.update A kInp (b :: encW bs ++ rest)
      have s2 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pBud pFail pBit pBit kBud hBud (some true) A1 true (List.replicate B' true)
        (by simp [A1, hbud, List.replicate_succ])
      simp only [ite_true] at s2
      let A2 := Function.update A1 kBud (List.replicate B' true)
      have s3 := eval_movePop_cons ML MR eL eL' eR eR' prog startPC retL retR
        pBit pFail pTag kInp kWBuf (by decide) hBit (some true) A2 b (encW bs ++ rest)
        (by simp [A2, A1, Function.update])
      let A3 := Function.update (Function.update A2 kInp (encW bs ++ rest)) kWBuf (b :: A2 kWBuf)
      obtain ⟨o', hr⟩ := ih (some b) A3 B' (b :: acc) (by simp at hwlen; omega)
        (by simp [A3, Function.update])
        (by simp [A3, A2, Function.update])
        (by simp [A3, A2, A1, Function.update, hw])
      have heq : Function.update (Function.update (Function.update A3 kInp rest) kBud
          (List.replicate (B' - bs.length) true)) kWBuf (bs.reverse ++ b :: acc) =
          Function.update (Function.update (Function.update A kInp rest) kBud
            (List.replicate (B' + 1 - (b :: bs).length) true)) kWBuf ((b :: bs).reverse ++ acc) := by
        funext i
        by_cases hw' : i = kWBuf
        · subst hw'; simp [Function.update]
        · by_cases hb : i = kBud
          · subst hb; simp [Function.update, hw']
          · by_cases hi : i = kInp
            · subst hi; simp [Function.update, hw', hb]
            · simp [A3, A2, A1, Function.update, hw', hb, hi]
      rw [heq] at hr
      exact ⟨o', (((s1.trans s2).trans s3).trans hr).mono (by simp; omega)⟩

private lemma eval_decDiff_run (pDiff pDec pDone pFail : PC)
    (hDiff : prog pDiff = .branchPop kInp pFail pDone pDec)
    (hDec : prog pDec = .popTwo kT1 kT2 pDiff pFail pFail pFail)
    (o : Option Bool) (A : AuxK → List Bool) (d k P : ℕ) (hdk : d ≤ k) (hdP : d ≤ P)
    (rest : List Bool) (hinp : A kInp = encUnary d ++ rest)
    (hk : A kT1 = List.replicate k true) (hP : A kT2 = List.replicate P true) :
    ∃ o', ReachesIn (TM ML MR eL eL' eR eR' prog startPC retL retR).step
      (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pDiff 0) o A)
      (some (mcfg ML MR eL eL' eR eR' prog startPC retL retR (pcL pDone 0) o'
        (Function.update (Function.update (Function.update A kInp rest) kT1
          (List.replicate (k - d) true)) kT2 (List.replicate (P - d) true))))
      (2 * d + 1) := by
  induction d generalizing k P o A with
  | zero =>
    refine ⟨some false, ?_⟩
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
      pDiff pFail pDone pDec kInp hDiff o A false rest (by simpa [encUnary] using hinp)
    have heq : Function.update (Function.update (Function.update A kInp rest) kT1
        (List.replicate (k - 0) true)) kT2 (List.replicate (P - 0) true) =
        Function.update A kInp rest := by
      funext i
      by_cases h2 : i = kT2
      · subst h2; simp [Function.update, hP]
      · by_cases h1 : i = kT1
        · subst h1; simp [Function.update, h2, hk]
        · simp [Function.update, h2, h1]
    rw [heq]; simpa using s1
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases P with
      | zero => omega
      | succ P' =>
        have s1 := eval_branchPop_cons ML MR eL eL' eR eR' prog startPC retL retR
          pDiff pFail pDone pDec kInp hDiff o A true (encUnary d ++ rest)
          (by simpa [encUnary, List.replicate_succ] using hinp)
        simp only [ite_true] at s1
        let A1 := Function.update A kInp (encUnary d ++ rest)
        obtain ⟨o2, s2⟩ := eval_popTwo ML MR eL eL' eR eR' prog startPC retL retR
          pDec pDiff pFail pFail pFail kT1 kT2 (by decide) hDec (some true) A1
        have hA1t1 : A1 kT1 = List.replicate (k' + 1) true := by simp [A1, hk]
        have hA1t2 : A1 kT2 = List.replicate (P' + 1) true := by simp [A1, hP]
        simp only [hA1t1, hA1t2, List.replicate_succ, List.tail_cons] at s2
        let A2 := Function.update (Function.update A1 kT1 (List.replicate k' true))
          kT2 (List.replicate P' true)
        obtain ⟨o', hr⟩ := ih o2 A2 k' P' (by omega) (by omega)
          (by simp [A2, A1, Function.update]) (by simp [A2, Function.update])
          (by simp [A2])
        have heq : Function.update (Function.update (Function.update A2 kInp rest) kT1
            (List.replicate (k' - d) true)) kT2 (List.replicate (P' - d) true) =
            Function.update (Function.update (Function.update A kInp rest) kT1
              (List.replicate (k' + 1 - (d + 1)) true)) kT2
              (List.replicate (P' + 1 - (d + 1)) true) := by
          funext i
          by_cases h2 : i = kT2
          · subst h2; simp [Function.update]
          · by_cases h1 : i = kT1
            · subst h1; simp [Function.update, h2]
            · by_cases hi : i = kInp
              · subst hi; simp [Function.update, h2, h1]
              · simp [A2, A1, Function.update, h2, h1, hi]
        rw [heq] at hr
        exact ⟨o', ((s1.trans s2).trans hr).mono (by omega)⟩

end OpLemmas

/-! ### The H3 Program (`SetupPC`, `HornerPC`, `SLoopPC`, `ULoopPC`) -/

private inductive SetupPC : Type
  | parseY0 | parseYF | parseYT | parseYPush
  | readN | readNPush | readJ | readJPush
  | pairCopyN | pairCopyJ | pairCmp
  | pairLtClear | pairLtCopyJ | pairLtMulLoop | pairLtMulStep | pairLtAddN
  | pairGeClear | pairGeCopyN | pairGeMulLoop | pairGeMulStep | pairGeAddN | pairGeAddJ
  | pairEq
  | setupCopyNForHorner | setupMoveP
  | setupPowBLInit | setupPowBLLoop | setupPowBLDbl | setupIncT4
  | setupPowBRInit | setupPowBRLoop | setupPowBRDbl | setupClearT4
  | setupCopyNForZ | setupPowZInit | setupPowZLoop | setupPowZDbl
  | haltPC | failPC
  deriving DecidableEq

private instance : Fintype SetupPC where
  elems := ⟨([SetupPC.parseY0, .parseYF, .parseYT, .parseYPush,
    .readN, .readNPush, .readJ, .readJPush,
    .pairCopyN, .pairCopyJ, .pairCmp,
    .pairLtClear, .pairLtCopyJ, .pairLtMulLoop, .pairLtMulStep, .pairLtAddN,
    .pairGeClear, .pairGeCopyN, .pairGeMulLoop, .pairGeMulStep, .pairGeAddN, .pairGeAddJ,
    .pairEq,
    .setupCopyNForHorner, .setupMoveP,
    .setupPowBLInit, .setupPowBLLoop, .setupPowBLDbl, .setupIncT4,
    .setupPowBRInit, .setupPowBRLoop, .setupPowBRDbl, .setupClearT4,
    .setupCopyNForZ, .setupPowZInit, .setupPowZLoop, .setupPowZDbl,
    .haltPC, .failPC] : List SetupPC), by decide⟩
  complete x := by cases x <;> decide

private inductive SLoopPC : Type
  | sTag | sGap | sMoveGap | sTakeOne
  | sCopyZ | sCopyN | sU2BLoop | sU2BStep | sU2BClear
  | sCopyBL1 | sReadWTag | sReadWBud | sReadWBit | sClearBudW
  | sEmitL | sCopyBL2 | sCallL | sAfterL | sIncSCnt
  deriving DecidableEq

private instance : Fintype SLoopPC where
  elems := ⟨([SLoopPC.sTag, .sGap, .sMoveGap, .sTakeOne,
    .sCopyZ, .sCopyN, .sU2BLoop, .sU2BStep, .sU2BClear,
    .sCopyBL1, .sReadWTag, .sReadWBud, .sReadWBit, .sClearBudW,
    .sEmitL, .sCopyBL2, .sCallL, .sAfterL, .sIncSCnt] : List SLoopPC), by decide⟩
  complete x := by cases x <;> decide

private inductive ULoopPC : Type
  | uStart | uClearRemZ | uLoopFirst | uLoopNext | uMandInc
  | uGap | uMoveGap
  | uCopyP | uCopyK | uDiff | uDecDiff | uClearP
  | uCopyN | uIncN | uU2BLoop | uU2BStep | uU2BClear
  | uCopyBR1 | uReadWTag | uReadWBud | uReadWBit | uClearBudW
  | uEmitR | uCopyBR2 | uCallR
  deriving DecidableEq

private instance : Fintype ULoopPC where
  elems := ⟨([ULoopPC.uStart, .uClearRemZ, .uLoopFirst, .uLoopNext, .uMandInc,
    .uGap, .uMoveGap,
    .uCopyP, .uCopyK, .uDiff, .uDecDiff, .uClearP,
    .uCopyN, .uIncN, .uU2BLoop, .uU2BStep, .uU2BClear,
    .uCopyBR1, .uReadWTag, .uReadWBud, .uReadWBit, .uClearBudW,
    .uEmitR, .uCopyBR2, .uCallR] : List ULoopPC), by decide⟩
  complete x := by cases x <;> decide

private abbrev H3PC (d : ℕ) : Type :=
  SetupPC ⊕ ((Fin 3 × Fin (d + 1) × Fin 4) ⊕ (SLoopPC ⊕ ULoopPC))

private abbrev pcSet {d : ℕ} (s : SetupPC) : H3PC d := Sum.inl s
private abbrev pcH {d : ℕ} (w : Fin 3) (j : Fin (d + 1)) (st : Fin 4) : H3PC d :=
  Sum.inr (Sum.inl (w, j, st))
private abbrev pcS {d : ℕ} (s : SLoopPC) : H3PC d := Sum.inr (Sum.inr (Sum.inl s))
private abbrev pcU {d : ℕ} (u : ULoopPC) : H3PC d := Sum.inr (Sum.inr (Sum.inr u))

private def polyOf (p pL pR : Polynomial ℕ) : Fin 3 → Polynomial ℕ
  | 0 => p
  | 1 => pL
  | 2 => pR

private def hornerExit (d : ℕ) : Fin 3 → H3PC d
  | 0 => pcSet .setupMoveP
  | 1 => pcSet .setupPowBLInit
  | 2 => pcSet .setupPowBRInit

private def h3Prog (p pL pR : Polynomial ℕ) (d : ℕ) : H3PC d → Op (H3PC d)
  | Sum.inl .parseY0 => .branchPop kInp (pcSet .failPC) (pcSet .parseYF) (pcSet .parseYT)
  | Sum.inl .parseYF => .branchPop kInp (pcSet .failPC) (pcSet .parseYPush) (pcSet .readN)
  | Sum.inl .parseYT => .branchPop kInp (pcSet .failPC) (pcSet .failPC) (pcSet .parseYPush)
  | Sum.inl .parseYPush => .pushN kM true 1 (pcSet .parseY0)
  | Sum.inl .readN => .branchPop kInp (pcSet .failPC) (pcSet .readJ) (pcSet .readNPush)
  | Sum.inl .readNPush => .pushN kN true 1 (pcSet .readN)
  | Sum.inl .readJ => .branchPop kInp (pcSet .failPC) (pcSet .pairCopyN) (pcSet .readJPush)
  | Sum.inl .readJPush => .pushN kJ true 1 (pcSet .readJ)
  | Sum.inl .pairCopyN => .copy kN kT1 kT3 (pcSet .pairCopyJ)
  | Sum.inl .pairCopyJ => .copy kJ kT2 kT3 (pcSet .pairCmp)
  | Sum.inl .pairCmp =>
      .popTwo kT1 kT2 (pcSet .pairCmp) (pcSet .pairGeClear) (pcSet .pairLtClear) (pcSet .pairGeClear)
  | Sum.inl .pairLtClear => .clear kT2 (pcSet .pairLtCopyJ)
  | Sum.inl .pairLtCopyJ => .copy kJ kT1 kT3 (pcSet .pairLtMulLoop)
  | Sum.inl .pairLtMulLoop =>
      .branchPop kT1 (pcSet .pairLtAddN) (pcSet .pairLtMulStep) (pcSet .pairLtMulStep)
  | Sum.inl .pairLtMulStep => .copy kJ kT2 kT3 (pcSet .pairLtMulLoop)
  | Sum.inl .pairLtAddN => .copy kN kT2 kT3 (pcSet .pairEq)
  | Sum.inl .pairGeClear => .clear kT1 (pcSet .pairGeCopyN)
  | Sum.inl .pairGeCopyN => .copy kN kT1 kT3 (pcSet .pairGeMulLoop)
  | Sum.inl .pairGeMulLoop =>
      .branchPop kT1 (pcSet .pairGeAddN) (pcSet .pairGeMulStep) (pcSet .pairGeMulStep)
  | Sum.inl .pairGeMulStep => .copy kN kT2 kT3 (pcSet .pairGeMulLoop)
  | Sum.inl .pairGeAddN => .copy kN kT2 kT3 (pcSet .pairGeAddJ)
  | Sum.inl .pairGeAddJ => .copy kJ kT2 kT3 (pcSet .pairEq)
  | Sum.inl .pairEq =>
      .popTwo kT2 kM (pcSet .pairEq) (pcSet .failPC) (pcSet .failPC) (pcSet .setupCopyNForHorner)
  | Sum.inl .setupCopyNForHorner => .copy kN kT4 kT3 (pcH 0 ⟨0, Nat.zero_lt_succ d⟩ 0)
  | Sum.inl .setupMoveP => .move kT1 kP (pcH 1 ⟨0, Nat.zero_lt_succ d⟩ 0)
  | Sum.inl .setupPowBLInit => .pushN kBL true 1 (pcSet .setupPowBLLoop)
  | Sum.inl .setupPowBLLoop =>
      .branchPop kT1 (pcSet .setupIncT4) (pcSet .setupPowBLDbl) (pcSet .setupPowBLDbl)
  | Sum.inl .setupPowBLDbl => .double kBL kT3 (pcSet .setupPowBLLoop)
  | Sum.inl .setupIncT4 => .pushN kT4 true 1 (pcH 2 ⟨0, Nat.zero_lt_succ d⟩ 0)
  | Sum.inl .setupPowBRInit => .pushN kBR true 1 (pcSet .setupPowBRLoop)
  | Sum.inl .setupPowBRLoop =>
      .branchPop kT1 (pcSet .setupClearT4) (pcSet .setupPowBRDbl) (pcSet .setupPowBRDbl)
  | Sum.inl .setupPowBRDbl => .double kBR kT3 (pcSet .setupPowBRLoop)
  | Sum.inl .setupClearT4 => .clear kT4 (pcSet .setupCopyNForZ)
  | Sum.inl .setupCopyNForZ => .copy kN kT1 kT3 (pcSet .setupPowZInit)
  | Sum.inl .setupPowZInit => .pushN kRemZ true 1 (pcSet .setupPowZLoop)
  | Sum.inl .setupPowZLoop =>
      .branchPop kT1 (pcS .sTag) (pcSet .setupPowZDbl) (pcSet .setupPowZDbl)
  | Sum.inl .setupPowZDbl => .double kRemZ kT3 (pcSet .setupPowZLoop)
  | Sum.inl .haltPC => .haltAccept
  | Sum.inl .failPC => .fail
  | Sum.inr (Sum.inl (w, j, 0)) => .branchPop kT1 (pcH w j 2) (pcH w j 1) (pcH w j 1)
  | Sum.inr (Sum.inl (w, j, 1)) => .copy kT4 kT2 kT3 (pcH w j 0)
  | Sum.inr (Sum.inl (w, j, 2)) => .move kT2 kT1 (pcH w j 3)
  | Sum.inr (Sum.inl (w, j, 3)) =>
      .pushN kT1 true ((polyOf p pL pR w).coeff (d - j.val))
        (if h : j.val + 1 < d + 1 then pcH w ⟨j.val + 1, h⟩ 0 else hornerExit d w)
  | Sum.inr (Sum.inr (Sum.inl .sTag)) =>
      .branchPop kInp (pcSet .failPC) (pcU .uStart) (pcS .sGap)
  | Sum.inr (Sum.inr (Sum.inl .sGap)) =>
      .branchPop kInp (pcSet .failPC) (pcS .sTakeOne) (pcS .sMoveGap)
  | Sum.inr (Sum.inr (Sum.inl .sMoveGap)) =>
      .movePop kRemZ kCurZ (pcSet .failPC) (pcS .sGap)
  | Sum.inr (Sum.inr (Sum.inl .sTakeOne)) =>
      .branchPop kRemZ (pcSet .failPC) (pcS .sCopyZ) (pcS .sCopyZ)
  | Sum.inr (Sum.inr (Sum.inl .sCopyZ)) => .copy kCurZ kT1 kT3 (pcS .sCopyN)
  | Sum.inr (Sum.inr (Sum.inl .sCopyN)) => .copy kN kT2 kT3 (pcS .sU2BLoop)
  | Sum.inr (Sum.inr (Sum.inl .sU2BLoop)) =>
      .branchPop kT2 (pcS .sU2BClear) (pcS .sU2BStep) (pcS .sU2BStep)
  | Sum.inr (Sum.inr (Sum.inl .sU2BStep)) => .halveBit kT1 kT3 kZBuf (pcS .sU2BLoop)
  | Sum.inr (Sum.inr (Sum.inl .sU2BClear)) => .clear kT1 (pcS .sCopyBL1)
  | Sum.inr (Sum.inr (Sum.inl .sCopyBL1)) => .copy kBL kBud kT3 (pcS .sReadWTag)
  | Sum.inr (Sum.inr (Sum.inl .sReadWTag)) =>
      .branchPop kInp (pcSet .failPC) (pcS .sClearBudW) (pcS .sReadWBud)
  | Sum.inr (Sum.inr (Sum.inl .sReadWBud)) =>
      .branchPop kBud (pcSet .failPC) (pcS .sReadWBit) (pcS .sReadWBit)
  | Sum.inr (Sum.inr (Sum.inl .sReadWBit)) =>
      .movePop kInp kWBuf (pcSet .failPC) (pcS .sReadWTag)
  | Sum.inr (Sum.inr (Sum.inl .sClearBudW)) => .clear kBud (pcS .sCopyBL2)
  | Sum.inr (Sum.inr (Sum.inl .sCopyBL2)) => .copy kBL kBud kT3 (pcS .sEmitL)
  | Sum.inr (Sum.inr (Sum.inl .sEmitL)) => .emitPairL kZBuf kWBuf (pcS .sCallL)
  | Sum.inr (Sum.inr (Sum.inl .sCallL)) => .callL
  | Sum.inr (Sum.inr (Sum.inl .sAfterL)) => .pushN kCurZ true 1 (pcS .sIncSCnt)
  | Sum.inr (Sum.inr (Sum.inl .sIncSCnt)) => .pushN kSCnt true 1 (pcS .sTag)
  | Sum.inr (Sum.inr (Sum.inr .uStart)) => .clear kCurZ (pcU .uClearRemZ)
  | Sum.inr (Sum.inr (Sum.inr .uClearRemZ)) => .clear kRemZ (pcU .uLoopFirst)
  | Sum.inr (Sum.inr (Sum.inr .uLoopFirst)) =>
      .branchPop kJ (pcSet .haltPC) (pcU .uGap) (pcU .uGap)
  | Sum.inr (Sum.inr (Sum.inr .uLoopNext)) =>
      .branchPop kJ (pcSet .haltPC) (pcU .uMandInc) (pcU .uMandInc)
  | Sum.inr (Sum.inr (Sum.inr .uMandInc)) => .movePop kSCnt kCurZ (pcSet .failPC) (pcU .uGap)
  | Sum.inr (Sum.inr (Sum.inr .uGap)) =>
      .branchPop kInp (pcSet .failPC) (pcU .uCopyP) (pcU .uMoveGap)
  | Sum.inr (Sum.inr (Sum.inr .uMoveGap)) => .movePop kSCnt kCurZ (pcSet .failPC) (pcU .uGap)
  | Sum.inr (Sum.inr (Sum.inr .uCopyP)) => .copy kP kT2 kT3 (pcU .uCopyK)
  | Sum.inr (Sum.inr (Sum.inr .uCopyK)) => .copy kCurZ kT1 kT3 (pcU .uDiff)
  | Sum.inr (Sum.inr (Sum.inr .uDiff)) =>
      .branchPop kInp (pcSet .failPC) (pcU .uClearP) (pcU .uDecDiff)
  | Sum.inr (Sum.inr (Sum.inr .uDecDiff)) =>
      .popTwo kT1 kT2 (pcU .uDiff) (pcSet .failPC) (pcSet .failPC) (pcSet .failPC)
  | Sum.inr (Sum.inr (Sum.inr .uClearP)) => .clear kT2 (pcU .uCopyN)
  | Sum.inr (Sum.inr (Sum.inr .uCopyN)) => .copy kN kT2 kT3 (pcU .uIncN)
  | Sum.inr (Sum.inr (Sum.inr .uIncN)) => .pushN kT2 true 1 (pcU .uU2BLoop)
  | Sum.inr (Sum.inr (Sum.inr .uU2BLoop)) =>
      .branchPop kT2 (pcU .uU2BClear) (pcU .uU2BStep) (pcU .uU2BStep)
  | Sum.inr (Sum.inr (Sum.inr .uU2BStep)) => .halveBit kT1 kT3 kZBuf (pcU .uU2BLoop)
  | Sum.inr (Sum.inr (Sum.inr .uU2BClear)) => .clear kT1 (pcU .uCopyBR1)
  | Sum.inr (Sum.inr (Sum.inr .uCopyBR1)) => .copy kBR kBud kT3 (pcU .uReadWTag)
  | Sum.inr (Sum.inr (Sum.inr .uReadWTag)) =>
      .branchPop kInp (pcSet .failPC) (pcU .uClearBudW) (pcU .uReadWBud)
  | Sum.inr (Sum.inr (Sum.inr .uReadWBud)) =>
      .branchPop kBud (pcSet .failPC) (pcU .uReadWBit) (pcU .uReadWBit)
  | Sum.inr (Sum.inr (Sum.inr .uReadWBit)) =>
      .movePop kInp kWBuf (pcSet .failPC) (pcU .uReadWTag)
  | Sum.inr (Sum.inr (Sum.inr .uClearBudW)) => .clear kBud (pcU .uCopyBR2)
  | Sum.inr (Sum.inr (Sum.inr .uCopyBR2)) => .copy kBR kBud kT3 (pcU .uEmitR)
  | Sum.inr (Sum.inr (Sum.inr .uEmitR)) => .emitPairR kZBuf kWBuf (pcU .uCallR)
  | Sum.inr (Sum.inr (Sum.inr .uCallR)) => .callR

private def mkA (inp : List Bool) (m n j pVal bL bR remZ curZ sCnt : ℕ) : AuxK → List Bool
  | .kInp => inp
  | .kM => List.replicate m true
  | .kN => List.replicate n true
  | .kJ => List.replicate j true
  | .kP => List.replicate pVal true
  | .kBL => List.replicate bL true
  | .kBR => List.replicate bR true
  | .kRemZ => List.replicate remZ true
  | .kCurZ => List.replicate curZ true
  | .kSCnt => List.replicate sCnt true
  | _ => []

section H3Proof

variable (ML MR : FinTM2)
  (eL : ML.Γ ML.k₀ ≃ Bool) (eL' : ML.Γ ML.k₁ ≃ Bool)
  (eR : MR.Γ MR.k₀ ≃ Bool) (eR' : MR.Γ MR.k₁ ≃ Bool)
  (p pL pR : Polynomial ℕ)

private abbrev D := max p.natDegree (max pL.natDegree pR.natDegree)

private noncomputable abbrev H3M :=
  TM ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)

private abbrev hcfg (l : CombΛ ML MR (H3PC (D p pL pR))) (o : Option Bool) (A : AuxK → List Bool) :=
  mcfg ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext) l o A

private lemma eval_parseY (y W : List Bool) (m : ℕ) (o : Option Bool) :
    ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .parseY0) 0) o
        (mkA (pair y W) m 0 0 0 0 0 0 0 0))
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .readN) 0) o'
        (mkA W (m + y.length) 0 0 0 0 0 0 0 0)))
      (3 * y.length + 2) := by
  induction y generalizing m o with
  | nil =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcSet .parseY0) (pcSet .failPC) (pcSet .parseYF) (pcSet .parseYT) kInp rfl
      o (mkA (pair [] W) m 0 0 0 0 0 0 0 0) false (true :: W) (by simp [mkA, pair])
    simp only [Bool.false_eq_true, ite_false] at s1
    let A1 := Function.update (mkA (pair [] W) m 0 0 0 0 0 0 0 0) kInp (true :: W)
    have s2 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcSet .parseYF) (pcSet .failPC) (pcSet .parseYPush) (pcSet .readN) kInp rfl
      (some false) A1 true W (by simp [A1])
    simp only [ite_true] at s2
    have heq : Function.update A1 kInp W = mkA W (m + 0) 0 0 0 0 0 0 0 0 := by
      funext i; cases i <;> simp [A1, mkA, Function.update]
    rw [heq] at s2
    exact ⟨some true, (s1.trans s2).mono (by simp)⟩
  | cons b bs ih =>
    have hpair : pair (b :: bs) W = b :: b :: pair bs W := by simp [pair]
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcSet .parseY0) (pcSet .failPC) (pcSet .parseYF) (pcSet .parseYT) kInp rfl
      o (mkA (pair (b :: bs) W) m 0 0 0 0 0 0 0 0) b (b :: pair bs W) (by simp [mkA, hpair])
    let A1 := Function.update (mkA (pair (b :: bs) W) m 0 0 0 0 0 0 0 0) kInp (b :: pair bs W)
    have s2 : ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
        (hcfg ML MR eL eL' eR eR' p pL pR (pcL (if b then pcSet .parseYT else pcSet .parseYF) 0)
          (some b) A1)
        (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .parseYPush) 0)
          (some b) (Function.update A1 kInp (pair bs W)))) 1 := by
      cases b with
      | false =>
        have h := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcSet .parseYF) (pcSet .failPC) (pcSet .parseYPush) (pcSet .readN) kInp rfl
          (some false) A1 false (pair bs W) (by simp [A1])
        simpa using h
      | true =>
        have h := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcSet .parseYT) (pcSet .failPC) (pcSet .failPC) (pcSet .parseYPush) kInp rfl
          (some true) A1 true (pair bs W) (by simp [A1])
        simpa using h
    let A2 := Function.update A1 kInp (pair bs W)
    have s3 := eval_pushN ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcSet .parseYPush) (pcSet .parseY0) kM true 1 rfl (some b) A2
    have heq : Function.update A2 kM (List.replicate 1 true ++ A2 kM) =
        mkA (pair bs W) (m + 1) 0 0 0 0 0 0 0 0 := by
      funext i; cases i <;> simp [A2, A1, mkA, Function.update, List.replicate_succ]
    rw [heq] at s3
    obtain ⟨o', hr⟩ := ih (m + 1) (some b)
    rw [show m + 1 + bs.length = m + (b :: bs).length by simp; omega] at hr
    exact ⟨o', (((s1.trans s2).trans s3).trans hr).mono (by simp; omega)⟩

private lemma eval_checkPair_dichotomy (W : List Bool) (m n j : ℕ) (o : Option Bool) :
    (Nat.pair n j = m ∧ ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .pairCopyN) 0) o (mkA W m n j 0 0 0 0 0 0))
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .setupCopyNForHorner) 0) o'
        (mkA W 0 n j 0 0 0 0 0 0)))
      (4 * (n + j) ^ 2 + 12 * (n + j) + m + 25)) ∨
    (Nat.pair n j ≠ m ∧ ∃ o' A', Reaches (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .pairCopyN) 0) o (mkA W m n j 0 0 0 0 0 0))
      (hcfg ML MR eL eL' eR eR' p pL pR failL o' A')) := by
  let A0 := mkA W m n j 0 0 0 0 0 0
  obtain ⟨o1, s1⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .pairCopyN) (pcSet .pairCopyJ) kN kT1 kT3 (by decide) (by decide) (by decide) rfl
    o A0 (by simp [A0, mkA])
  let A1 := Function.update A0 kT1 ((A0 kN).reverse ++ A0 kT1)
  have hA0n : (A0 kN).length = n := by simp [A0, mkA]
  have hA1t1 : A1 kT1 = List.replicate n true := by simp [A1, A0, mkA]
  obtain ⟨o2, s2⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .pairCopyJ) (pcSet .pairCmp) kJ kT2 kT3 (by decide) (by decide) (by decide) rfl
    o1 A1 (by simp [A1, A0, mkA])
  let A2 := Function.update A1 kT2 ((A1 kJ).reverse ++ A1 kT2)
  have hA1j : (A1 kJ).length = j := by simp [A1, A0, mkA]
  have hA2t1 : A2 kT1 = List.replicate n true := by simp [A2, hA1t1]
  have hA2t2 : A2 kT2 = List.replicate j true := by simp [A2, A1, A0, mkA]
  have hpre := s1.trans s2
  have hstep_to_eq : ∃ o3, ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .pairCmp) 0) o2 A2)
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .pairEq) 0) o3
        (Function.update A0 kT2 (List.replicate (Nat.pair n j) true))))
      (4 * (n + j) ^ 2 + 8 * (n + j) + 18) := by
    rcases eval_cmpLoop ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairCmp) (pcSet .pairGeClear) (pcSet .pairLtClear) kT1 kT2 (by decide) rfl
        o2 A2 n j hA2t1 hA2t2 with
      ⟨hlt, r, o3, hrle, s3⟩ | ⟨hge, r, o3, hrle, s3⟩
    · let A3 := Function.update (Function.update A2 kT1 []) kT2 (List.replicate r true)
      obtain ⟨o4, s4⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairLtClear) (pcSet .pairLtCopyJ) kT2 rfl o3 A3
      have hA3_clr : Function.update A3 kT2 [] = A0 := by
        funext i; cases i <;> simp [A3, A2, A1, A0, mkA, Function.update]
      rw [hA3_clr] at s4
      have hA3t2 : (A3 kT2).length = r := by simp [A3]
      obtain ⟨o5, s5⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairLtCopyJ) (pcSet .pairLtMulLoop) kJ kT1 kT3 (by decide) (by decide) (by decide)
        rfl o4 A0 (by simp [A0, mkA])
      let A5 := Function.update A0 kT1 ((A0 kJ).reverse ++ A0 kT1)
      obtain ⟨o6, s6⟩ := eval_mulAdd ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairLtMulLoop) (pcSet .pairLtMulStep) (pcSet .pairLtAddN)
        kT1 kJ kT2 kT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl o5 A5 j j 0
        (by simp [A5, A0, mkA]) (by simp [A5, A0, mkA])
        (by simp [A5, A0, mkA]) (by simp [A5, A0, mkA])
      let A6 := Function.update (Function.update A5 kT1 []) kT2 (List.replicate (j * j + 0) true)
      obtain ⟨o7, s7⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairLtAddN) (pcSet .pairEq) kN kT2 kT3 (by decide) (by decide) (by decide) rfl
        o6 A6 (by simp [A6, A5, A0, mkA, Function.update])
      have hA7 : Function.update A6 kT2 ((A6 kN).reverse ++ A6 kT2) =
          Function.update A0 kT2 (List.replicate (Nat.pair n j) true) := by
        funext i; cases i <;>
          simp [A6, A5, A0, mkA, Function.update, Nat.pair, hlt, Nat.add_comm]
      rw [hA7] at s7
      have hA0j : (A0 kJ).length = j := by simp [A0, mkA]
      have hA6n : (A6 kN).length = n := by simp [A6, A5, A0, mkA, Function.update]
      refine ⟨o7, ((((s3.trans s4).trans s5).trans s6).trans s7).mono ?_⟩
      rw [hA3t2, hA0j, hA6n]
      nlinarith
    · let A3 := Function.update (Function.update A2 kT1 (List.replicate r true)) kT2 []
      obtain ⟨o4, s4⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairGeClear) (pcSet .pairGeCopyN) kT1 rfl o3 A3
      have hA3_clr : Function.update A3 kT1 [] = A0 := by
        funext i; cases i <;> simp [A3, A2, A1, A0, mkA, Function.update]
      rw [hA3_clr] at s4
      have hA3t1 : (A3 kT1).length = r := by simp [A3, Function.update]
      obtain ⟨o5, s5⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairGeCopyN) (pcSet .pairGeMulLoop) kN kT1 kT3 (by decide) (by decide) (by decide)
        rfl o4 A0 (by simp [A0, mkA])
      let A5 := Function.update A0 kT1 ((A0 kN).reverse ++ A0 kT1)
      obtain ⟨o6, s6⟩ := eval_mulAdd ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairGeMulLoop) (pcSet .pairGeMulStep) (pcSet .pairGeAddN)
        kT1 kN kT2 kT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl o5 A5 n n 0
        (by simp [A5, A0, mkA]) (by simp [A5, A0, mkA])
        (by simp [A5, A0, mkA]) (by simp [A5, A0, mkA])
      let A6 := Function.update (Function.update A5 kT1 []) kT2 (List.replicate (n * n + 0) true)
      obtain ⟨o7, s7⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairGeAddN) (pcSet .pairGeAddJ) kN kT2 kT3 (by decide) (by decide) (by decide) rfl
        o6 A6 (by simp [A6, A5, A0, mkA, Function.update])
      let A7 := Function.update A6 kT2 ((A6 kN).reverse ++ A6 kT2)
      obtain ⟨o8, s8⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .pairGeAddJ) (pcSet .pairEq) kJ kT2 kT3 (by decide) (by decide) (by decide) rfl
        o7 A7 (by simp [A7, A6, A5, A0, mkA, Function.update])
      have hA8 : Function.update A7 kT2 ((A7 kJ).reverse ++ A7 kT2) =
          Function.update A0 kT2 (List.replicate (Nat.pair n j) true) := by
        have hnotlt : ¬ n < j := by omega
        funext i; cases i <;>
          simp [A7, A6, A5, A0, mkA, Function.update, Nat.pair, hnotlt]
        omega
      rw [hA8] at s8
      have hA6n : (A6 kN).length = n := by simp [A6, A5, A0, mkA, Function.update]
      have hA7j : (A7 kJ).length = j := by simp [A7, A6, A5, A0, mkA, Function.update]
      refine ⟨o8, (((((s3.trans s4).trans s5).trans s6).trans s7).trans s8).mono ?_⟩
      rw [hA3t1, hA0n, hA6n, hA7j]
      nlinarith
  obtain ⟨o3, hte⟩ := hstep_to_eq
  let Aeq := Function.update A0 kT2 (List.replicate (Nat.pair n j) true)
  rcases eval_eqLoop_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcSet .pairEq) (pcSet .setupCopyNForHorner) (pcSet .failPC) kT2 kM (by decide) rfl rfl
      o3 Aeq (Nat.pair n j) m (by simp [Aeq]) (by simp [Aeq, A0, mkA]) with
    ⟨heq_pair, o4, seq⟩ | ⟨hne_pair, o4, Af, sf⟩
  · left
    have hfin : Function.update (Function.update Aeq kT2 []) kM [] = mkA W 0 n j 0 0 0 0 0 0 := by
      funext i; cases i <;> simp [Aeq, A0, mkA, Function.update]
    rw [hfin] at seq
    refine ⟨heq_pair, o4, ((hpre.trans hte).trans seq).mono ?_⟩
    rw [hA0n, hA1j, heq_pair]
    omega
  · right
    exact ⟨hne_pair, o4, Af, ((hpre.trans hte).toReaches.elim fun k1 hk1 => sf.elim fun k2 hk2 =>
      ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩)⟩

private lemma eval_horner (w : Fin 3) (x : ℕ) (o : Option Bool) (A : AuxK → List Bool)
    (ht1 : A kT1 = []) (ht2 : A kT2 = []) (ht3 : A kT3 = [])
    (ht4 : A kT4 = List.replicate x true) :
    let q := polyOf p pL pR w
    ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcH w ⟨0, Nat.zero_lt_succ _⟩ 0) 0) o A)
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (hornerExit (D p pL pR) w) 0) o'
        (Function.update A kT1 (List.replicate (q.eval x) true))))
      ((D p pL pR + 1) * (q.eval (x + 1) * (3 * x + 3) + 3)) := by
  let d := D p pL pR
  let q := polyOf p pL pR w
  have hqd : q.natDegree ≤ d := by
    fin_cases w <;> simp [q, d, D, polyOf]
  have hfrom : ∀ (j : ℕ) (hj : j ≤ d + 1) (o0 : Option Bool) (A0 : AuxK → List Bool),
      A0 kT1 = List.replicate (hornerAux q d x j) true → A0 kT2 = [] → A0 kT3 = [] →
      A0 kT4 = List.replicate x true →
      ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
        (hcfg ML MR eL eL' eR eR' p pL pR
          (pcL (if h : j < d + 1 then pcH w ⟨j, h⟩ 0 else hornerExit d w) 0) o0 A0)
        (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (hornerExit d w) 0) o'
          (Function.update A0 kT1 (List.replicate (q.eval x) true))))
        ((d + 1 - j) * (q.eval (x + 1) * (3 * x + 3) + 3)) := by
    intro j
    have hrec : ∀ (rem : ℕ) (j : ℕ) (hrem : d + 1 - j = rem) (hj : j ≤ d + 1)
        (o0 : Option Bool) (A0 : AuxK → List Bool),
        A0 kT1 = List.replicate (hornerAux q d x j) true → A0 kT2 = [] → A0 kT3 = [] →
        A0 kT4 = List.replicate x true →
        ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
          (hcfg ML MR eL eL' eR eR' p pL pR
            (pcL (if h : j < d + 1 then pcH w ⟨j, h⟩ 0 else hornerExit d w) 0) o0 A0)
          (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (hornerExit d w) 0) o'
            (Function.update A0 kT1 (List.replicate (q.eval x) true))))
          (rem * (q.eval (x + 1) * (3 * x + 3) + 3)) := by
      intro rem
      induction rem with
      | zero =>
        intro j hrem hj o0 A0 ht10 _ _ _
        have hjeq : j = d + 1 := by omega
        subst hjeq
        simp only [lt_irrefl, dite_false, Nat.zero_mul]
        have hupd : Function.update A0 kT1 (List.replicate (q.eval x) true) = A0 := by
          funext i; by_cases h : i = kT1
          · subst h; simp [Function.update, ht10, hornerAux_eval q d x hqd]
          · simp [Function.update, h]
        rw [hupd]
        exact ⟨o0, ReachesIn.refl _ _⟩
      | succ rem ih =>
        intro j hrem hj o0 A0 ht10 ht20 ht30 ht40
        have hlt : j < d + 1 := by omega
        simp only [hlt, dite_true]
        let jf : Fin (d + 1) := ⟨j, hlt⟩
        obtain ⟨o1, s1⟩ := eval_mulAdd ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcH w jf 0) (pcH w jf 1) (pcH w jf 2) kT1 kT4 kT2 kT3
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rfl rfl o0 A0 (hornerAux q d x j) x 0 ht10 ht40 (by simpa using ht20) ht30
        let A1 := Function.update (Function.update A0 kT1 []) kT2
          (List.replicate (hornerAux q d x j * x + 0) true)
        obtain ⟨o2, s2⟩ := eval_move ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcH w jf 2) (pcH w jf 3) kT2 kT1 (by decide) rfl o1 A1
        let A2 := Function.update (Function.update A1 kT2 []) kT1 ((A1 kT2).reverse ++ A1 kT1)
        have hA1t2 : (A1 kT2).length = hornerAux q d x j * x := by simp [A1]
        have s3 := eval_pushN ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcH w jf 3)
          (if h : j + 1 < d + 1 then pcH w ⟨j + 1, h⟩ 0 else hornerExit d w)
          kT1 true (q.coeff (d - j)) rfl o2 A2
        let A3 := Function.update A2 kT1 (List.replicate (q.coeff (d - j)) true ++ A2 kT1)
        have hA3_eq : A3 = Function.update A0 kT1 (List.replicate (hornerAux q d x (j + 1)) true) := by
          funext i
          by_cases h1 : i = kT1
          · subst h1
            simp [A3, A2, A1, Function.update, hornerAux, Nat.add_comm]
          · by_cases h2 : i = kT2
            · subst h2; simp [A3, A2, A1, Function.update, h1, ht20]
            · simp [A3, A2, A1, Function.update, h1, h2]
        dsimp only [A3] at hA3_eq; rw [hA3_eq] at s3
        let A3' := Function.update A0 kT1 (List.replicate (hornerAux q d x (j + 1)) true)
        obtain ⟨o', hr⟩ := ih (j + 1) (by omega) (by omega) o2 A3'
          (by simp [A3']) (by simp [A3', ht20])
          (by simp [A3', ht30]) (by simp [A3', ht40])
        rw [Function.update_idem] at hr
        refine ⟨o', (((s1.trans s2).trans s3).trans hr).mono ?_⟩
        rw [hA1t2]
        have hle := hornerAux_le_eval_succ q d x j hqd (by omega)
        have hstep : hornerAux q d x j * (2 * x + 3) + 1 + (hornerAux q d x j * x + 1) + 1 ≤
            q.eval (x + 1) * (3 * x + 3) + 3 := by nlinarith
        have h1 : hornerAux q d x j * (1 * x + x + 3) = hornerAux q d x j * (2 * x + 3) := by ring
        have h2 : (rem + 1) * (q.eval (x + 1) * (3 * x + 3) + 3) =
            rem * (q.eval (x + 1) * (3 * x + 3) + 3) + (q.eval (x + 1) * (3 * x + 3) + 3) := by ring
        omega
    intro hj o0 A0 ht10 ht20 ht30 ht40
    exact hrec (d + 1 - j) j rfl hj o0 A0 ht10 ht20 ht30 ht40
  have h0 := hfrom 0 (Nat.zero_le _) o A (by simpa [hornerAux] using ht1) ht2 ht3 ht4
  simpa using h0

private lemma eval_setup_params (W : List Bool) (n j : ℕ) (o : Option Bool) :
    let d := D p pL pR
    ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .setupCopyNForHorner) 0) o
        (mkA W 0 n j 0 0 0 0 0 0))
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcS .sTag) 0) o'
        (mkA W 0 n j (p.eval n) (2 ^ pL.eval n) (2 ^ pR.eval (n + 1)) (2 ^ n) 0 0)))
      ((d + 1) * ((p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) * (3 * n + 6) + 9) +
        p.eval n + 3 * (2 ^ pL.eval n + 2 ^ pR.eval (n + 1) + 2 ^ n) +
        3 * (pL.eval n + pR.eval (n + 1) + n) + 6 * n + 20) := by
  let d := D p pL pR
  let A0 := mkA W 0 n j 0 0 0 0 0 0
  obtain ⟨o1, s1⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .setupCopyNForHorner) (pcH 0 ⟨0, Nat.zero_lt_succ d⟩ 0) kN kT4 kT3
    (by decide) (by decide) (by decide) rfl o A0 (by simp [A0, mkA])
  let A1 := Function.update A0 kT4 ((A0 kN).reverse ++ A0 kT4)
  have hA0n : (A0 kN).length = n := by simp [A0, mkA]
  obtain ⟨o2, s2⟩ := eval_horner ML MR eL eL' eR eR' p pL pR 0 n o1 A1
    (by simp [A1, A0, mkA]) (by simp [A1, A0, mkA])
    (by simp [A1, A0, mkA]) (by simp [A1, A0, mkA])
  let A2 := Function.update A1 kT1 (List.replicate (p.eval n) true)
  obtain ⟨o3, s3⟩ := eval_move ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .setupMoveP) (pcH 1 ⟨0, Nat.zero_lt_succ d⟩ 0) kT1 kP (by decide) rfl o2 A2
  let A3 := Function.update (Function.update A2 kT1 []) kP ((A2 kT1).reverse ++ A2 kP)
  have hA2t1 : (A2 kT1).length = p.eval n := by simp [A2]
  obtain ⟨o4, s4⟩ := eval_horner ML MR eL eL' eR eR' p pL pR 1 n o3 A3
    (by simp [A3, Function.update]) (by simp [A3, A2, A1, A0, mkA, Function.update])
    (by simp [A3, A2, A1, A0, mkA, Function.update]) (by simp [A3, A2, A1, A0, mkA, Function.update])
  let A4 := Function.update A3 kT1 (List.replicate (pL.eval n) true)
  obtain ⟨o5, s5⟩ := eval_pow2 ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .setupPowBLInit) (pcSet .setupPowBLLoop) (pcSet .setupPowBLDbl) (pcSet .setupIncT4)
    kT1 kBL kT3 (by decide) (by decide) (by decide) rfl rfl rfl o4 A4 (pL.eval n)
    (by simp [A4]) (by simp [A4, A3, A2, A1, A0, mkA, Function.update])
    (by simp [A4, A3, A2, A1, A0, mkA, Function.update])
  let A5 := Function.update (Function.update A4 kT1 []) kBL (List.replicate (2 ^ pL.eval n) true)
  have s6 := eval_pushN ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .setupIncT4) (pcH 2 ⟨0, Nat.zero_lt_succ d⟩ 0) kT4 true 1 rfl o5 A5
  let A6 := Function.update A5 kT4 (List.replicate 1 true ++ A5 kT4)
  obtain ⟨o7, s7⟩ := eval_horner ML MR eL eL' eR eR' p pL pR 2 (n + 1) o5 A6
    (by simp [A6, A5, Function.update]) (by simp [A6, A5, A4, A3, A2, A1, A0, mkA, Function.update])
    (by simp [A6, A5, A4, A3, A2, A1, A0, mkA, Function.update])
    (by simp [A6, A5, A4, A3, A2, A1, A0, mkA, Function.update, List.replicate_succ])
  let A7 := Function.update A6 kT1 (List.replicate (pR.eval (n + 1)) true)
  obtain ⟨o8, s8⟩ := eval_pow2 ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .setupPowBRInit) (pcSet .setupPowBRLoop) (pcSet .setupPowBRDbl) (pcSet .setupClearT4)
    kT1 kBR kT3 (by decide) (by decide) (by decide) rfl rfl rfl o7 A7 (pR.eval (n + 1))
    (by simp [A7]) (by simp [A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update])
    (by simp [A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update])
  let A8 := Function.update (Function.update A7 kT1 []) kBR (List.replicate (2 ^ pR.eval (n + 1)) true)
  obtain ⟨o9, s9⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .setupClearT4) (pcSet .setupCopyNForZ) kT4 rfl o8 A8
  let A9 := Function.update A8 kT4 []
  have hA8t4 : (A8 kT4).length = n + 1 := by
    simp [A8, A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update]
  obtain ⟨o10, s10⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .setupCopyNForZ) (pcSet .setupPowZInit) kN kT1 kT3 (by decide) (by decide) (by decide)
    rfl o9 A9 (by simp [A9, A8, A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update])
  let A10 := Function.update A9 kT1 ((A9 kN).reverse ++ A9 kT1)
  have hA9n : (A9 kN).length = n := by
    simp [A9, A8, A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update]
  obtain ⟨o11, s11⟩ := eval_pow2 ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .setupPowZInit) (pcSet .setupPowZLoop) (pcSet .setupPowZDbl) (pcS .sTag)
    kT1 kRemZ kT3 (by decide) (by decide) (by decide) rfl rfl rfl o10 A10 n
    (by simp [A10, A9, A8, A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update])
    (by simp [A10, A9, A8, A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update])
    (by simp [A10, A9, A8, A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update])
  have hfin : Function.update (Function.update A10 kT1 []) kRemZ (List.replicate (2 ^ n) true) =
      mkA W 0 n j (p.eval n) (2 ^ pL.eval n) (2 ^ pR.eval (n + 1)) (2 ^ n) 0 0 := by
    funext i; cases i <;>
      simp [A10, A9, A8, A7, A6, A5, A4, A3, A2, A1, A0, mkA, Function.update]
  rw [hfin] at s11
  have htot := (((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11
  refine ⟨o11, htot.mono ?_⟩
  rw [hA0n, hA2t1, hA8t4, hA9n]
  simp only [polyOf]
  have h1 : (D p pL pR + 1) * (p.eval (n + 1) * (3 * n + 3) + 3) +
      (D p pL pR + 1) * (pL.eval (n + 1) * (3 * n + 3) + 3) +
      (D p pL pR + 1) * (pR.eval (n + 1 + 1) * (3 * (n + 1) + 3) + 3) ≤
      (D p pL pR + 1) * ((p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) * (3 * n + 6) + 9) := by
    rw [show n + 1 + 1 = n + 2 by omega]
    have hmul : (D p pL pR + 1) * (p.eval (n + 1) * (3 * n + 3) + 3) +
        (D p pL pR + 1) * (pL.eval (n + 1) * (3 * n + 3) + 3) +
        (D p pL pR + 1) * (pR.eval (n + 2) * (3 * (n + 1) + 3) + 3) =
        (D p pL pR + 1) * ((p.eval (n + 1) * (3 * n + 3) + pL.eval (n + 1) * (3 * n + 3) +
          pR.eval (n + 2) * (3 * n + 6)) + 9) := by ring
    rw [hmul]
    apply Nat.mul_le_mul_left
    have h1a : p.eval (n + 1) * (3 * n + 3) ≤ p.eval (n + 1) * (3 * n + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1b : pL.eval (n + 1) * (3 * n + 3) ≤ pL.eval (n + 1) * (3 * n + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1c : (p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) * (3 * n + 6) =
        p.eval (n + 1) * (3 * n + 6) + pL.eval (n + 1) * (3 * n + 6) +
        pR.eval (n + 2) * (3 * n + 6) := by ring
    omega
  omega

private lemma h3_reaches_trans {a b c : (H3M ML MR eL eL' eR eR' p pL pR).Cfg}
    (h1 : Reaches (H3M ML MR eL eL' eR eR' p pL pR).step a b)
    (h2 : Reaches (H3M ML MR eL eL' eR eR' p pL pR).step b c) :
    Reaches (H3M ML MR eL eL' eR eR' p pL pR).step a c :=
  let ⟨k1, hk1⟩ := h1
  let ⟨k2, hk2⟩ := h2
  ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩

private lemma h3_fail_contradiction {a : (H3M ML MR eL eL' eR eR' p pL pR).Cfg}
    {v' : Combσ ML MR} {SL' : ∀ k : ML.K, List (ML.Γ k)}
    {SR' : ∀ k : MR.K, List (MR.Γ k)} {A' : AuxK → List Bool}
    (hacc : Reaches (H3M ML MR eL eL' eR eR' p pL pR).step a
      (haltList (H3M ML MR eL eL' eR eR' p pL pR) [true]))
    (hfail : Reaches (H3M ML MR eL eL' eR eR' p pL pR).step a
      (mcfgFull ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext) failL v' SL' SR' A')) :
    False := by
  have h2 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl hfail).mp hacc
  exact not_reaches_fail ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext) v' SL' SR' A' [true] h2

/-! ### S-Loop Body, Completeness, and Soundness -/

private lemma eval_sBody_pre (inp : List Bool) (n j pVal bL bR remZ curZ sCnt : ℕ) (o : Option Bool) :
    let A0 := mkA inp 0 n j pVal bL bR remZ curZ sCnt
    ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcS .sCopyZ) 0) o A0)
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcS .sReadWTag) 0) o'
        (Function.update (Function.update A0 kZBuf (bits n curZ).reverse) kBud
          (List.replicate bL true))))
      ((n + 1) * (curZ + 3) + 2 * curZ + 2 * n + 2 * bL + 7) := by
  let d := D p pL pR
  let A0 := mkA inp 0 n j pVal bL bR remZ curZ sCnt
  obtain ⟨o1, s1⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sCopyZ) (pcS .sCopyN) kCurZ kT1 kT3 (by decide) (by decide) (by decide) rfl
    o A0 (by simp [A0, mkA])
  let A1 := Function.update A0 kT1 ((A0 kCurZ).reverse ++ A0 kT1)
  have hA0z : (A0 kCurZ).length = curZ := by simp [A0, mkA]
  obtain ⟨o2, s2⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sCopyN) (pcS .sU2BLoop) kN kT2 kT3 (by decide) (by decide) (by decide) rfl
    o1 A1 (by simp [A1, A0, mkA])
  let A2 := Function.update A1 kT2 ((A1 kN).reverse ++ A1 kT2)
  have hA1n : (A1 kN).length = n := by simp [A1, A0, mkA]
  obtain ⟨o3, s3⟩ := eval_u2b ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sU2BLoop) (pcS .sU2BStep) (pcS .sU2BClear) (pcS .sCopyBL1)
    rfl rfl rfl o2 A2 curZ n
    (by simp [A2, A1, A0, mkA, Function.update]) (by simp [A2, A1, A0, mkA])
    (by simp [A2, A1, A0, mkA, Function.update]) (by simp [A2, A1, A0, mkA, Function.update])
  let A3 := Function.update (Function.update (Function.update A2 kT1 []) kT2 []) kZBuf
    (bits n curZ).reverse
  obtain ⟨o4, s4⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sCopyBL1) (pcS .sReadWTag) kBL kBud kT3 (by decide) (by decide) (by decide) rfl
    o3 A3 (by simp [A3, A2, A1, A0, mkA, Function.update])
  have hA3bl : (A3 kBL).length = bL := by simp [A3, A2, A1, A0, mkA, Function.update]
  have hfin : Function.update A3 kBud ((A3 kBL).reverse ++ A3 kBud) =
      Function.update (Function.update A0 kZBuf (bits n curZ).reverse) kBud
        (List.replicate bL true) := by
    funext i; cases i <;> simp [A3, A2, A1, A0, mkA, Function.update]
  rw [hfin] at s4
  refine ⟨o4, (((s1.trans s2).trans s3).trans s4).mono ?_⟩
  rw [hA0z, hA1n, hA3bl]; omega

private lemma eval_sBody_mid (rest w : List Bool) (n j pVal bL bR remZ curZ sCnt : ℕ)
    (hwlen : w.length ≤ bL) (o : Option Bool) :
    let A0 := mkA rest 0 n j pVal bL bR remZ curZ sCnt
    let A2 := Function.update (Function.update (Function.update A0 kZBuf (bits n curZ).reverse)
      kBud (List.replicate (bL - w.length) true)) kWBuf w.reverse
    ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcS .sClearBudW) 0) o A2)
      (some (mcfgFull ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext) (pcL (pcS .sCallL) 0)
        (ML.initialState, MR.initialState, o')
        (initLStk ML ((pair (bits n curZ) w).map eL.symm)) (nilR MR)
        (Function.update A0 kBud (List.replicate bL true))))
      (3 * bL + n + 5) := by
  let d := D p pL pR
  let A0 := mkA rest 0 n j pVal bL bR remZ curZ sCnt
  let A2 := Function.update (Function.update (Function.update A0 kZBuf (bits n curZ).reverse)
    kBud (List.replicate (bL - w.length) true)) kWBuf w.reverse
  obtain ⟨o1, s1⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sClearBudW) (pcS .sCopyBL2) kBud rfl o A2
  let A3 := Function.update A2 kBud []
  have hA2bud : (A2 kBud).length = bL - w.length := by simp [A2, Function.update]
  obtain ⟨o2, s2⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sCopyBL2) (pcS .sEmitL) kBL kBud kT3 (by decide) (by decide) (by decide) rfl
    o1 A3 (by simp [A3, A2, A0, mkA, Function.update])
  let A4 := Function.update A3 kBud ((A3 kBL).reverse ++ A3 kBud)
  have hA3bl : (A3 kBL).length = bL := by simp [A3, A2, A0, mkA, Function.update]
  obtain ⟨o3, s3⟩ := eval_emitPairL ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sEmitL) (pcS .sCallL) kZBuf kWBuf (by decide) rfl o2 A4 (bits n curZ) w
    (by simp [A4, A3, A2, Function.update]) (by simp [A4, A3, A2, Function.update])
  have hfin : Function.update (Function.update A4 kWBuf []) kZBuf [] =
      Function.update A0 kBud (List.replicate bL true) := by
    funext i; cases i <;> simp [A4, A3, A2, A0, mkA, Function.update]
  rw [hfin] at s3
  refine ⟨o3, ((s1.trans s2).trans s3).mono ?_⟩
  rw [hA2bud, hA3bl, bits_length]; omega

private lemma eval_sBody_post (rest : List Bool) (n j pVal bL bR remZ curZ sCnt : ℕ) (o : Option Bool) :
    ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcS .sAfterL) 0) o
        (mkA rest 0 n j pVal bL bR remZ curZ sCnt))
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcS .sTag) 0) o
        (mkA rest 0 n j pVal bL bR remZ (curZ + 1) (sCnt + 1))))
      2 := by
  let d := D p pL pR
  let A0 := mkA rest 0 n j pVal bL bR remZ curZ sCnt
  have s1 := eval_pushN ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sAfterL) (pcS .sIncSCnt) kCurZ true 1 rfl o A0
  let A1 := Function.update A0 kCurZ (List.replicate 1 true ++ A0 kCurZ)
  have s2 := eval_pushN ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcS .sIncSCnt) (pcS .sTag) kSCnt true 1 rfl o A1
  have hfin : Function.update A1 kSCnt (List.replicate 1 true ++ A1 kSCnt) =
      mkA rest 0 n j pVal bL bR remZ (curZ + 1) (sCnt + 1) := by
    funext i; cases i <;> simp [A1, A0, mkA, Function.update, List.replicate_succ]
  rw [hfin] at s2
  exact s1.trans s2

private def encSList (wL : ℕ → List Bool) : ℕ → List ℕ → List Bool
  | _, [] => [false]
  | curZ, z :: zs => true :: encUnary (z - curZ) ++ encW (wL z) ++ encSList wL (z + 1) zs

private lemma encSList_length_le (wL : ℕ → List Bool) (B : ℕ) :
    ∀ (zs : List ℕ) (curZ remZ : ℕ),
    zs.Pairwise (· < ·) → (∀ z ∈ zs, curZ ≤ z ∧ z < curZ + remZ) →
    (∀ z ∈ zs, (wL z).length ≤ B) →
    (encSList wL curZ zs).length ≤ remZ + zs.length * (2 * B + 3) + 1
  | [], _, _, _, _, _ => by simp [encSList]
  | z :: zs, curZ, remZ, hpw, hrng, hw => by
    have hz := hrng z (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have hgap : z - curZ < remZ := by omega
    have hrem' : remZ = (z - curZ) + 1 + (remZ - (z - curZ) - 1) := by omega
    have hrng' : ∀ z' ∈ zs, z + 1 ≤ z' ∧ z' < (z + 1) + (remZ - (z - curZ) - 1) := by
      intro z' hz'
      have hlt := hpw'.1 z' hz'
      have hz'r := hrng z' (List.mem_cons_of_mem z hz')
      omega
    have ih := encSList_length_le wL B zs (z + 1) (remZ - (z - curZ) - 1)
      hpw'.2 hrng' (fun z' hz' => hw z' (List.mem_cons_of_mem z hz'))
    have hwl := hw z (List.mem_cons_self ..)
    simp only [encSList, List.cons_append, List.length_cons, List.length_append,
      encUnary_length, encW_length]
    nlinarith

private lemma eval_sLoop_complete (n j pVal bL bR : ℕ) (hbL : 1 ≤ bL)
    (wL : ℕ → List Bool) (tail : List Bool) :
    ∀ (zs : List ℕ) (remZ curZ sCnt : ℕ) (o : Option Bool),
    zs.Pairwise (· < ·) →
    (∀ z ∈ zs, curZ ≤ z ∧ z < curZ + remZ) →
    (∀ z ∈ zs, (wL z).length ≤ bL ∧ AcceptsIn ML eL eL' (pair (bits n z) (wL z)) bL) →
    ∃ (remZ' curZ' : ℕ) (o' : Option Bool),
      remZ' + curZ' = remZ + curZ ∧
      ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
        (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcS .sTag) 0) o
          (mkA (encSList wL curZ zs ++ tail) 0 n j pVal bL bR remZ curZ sCnt))
        (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uStart) 0) o'
          (mkA tail 0 n j pVal bL bR remZ' curZ' (sCnt + zs.length))))
        (2 * remZ + zs.length * ((n + 3) * (curZ + remZ) + 10 * bL + 6 * n +
          @Fintype.card ML.K ML.kFin + 30) + 1) := by
  let d := D p pL pR
  intro zs
  induction zs with
  | nil =>
    intro remZ curZ sCnt o _ _ _
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcS .sTag) (pcSet .failPC) (pcU .uStart) (pcS .sGap) kInp rfl
      o (mkA (encSList wL curZ [] ++ tail) 0 n j pVal bL bR remZ curZ sCnt)
      false tail (by simp [mkA, encSList])
    simp only [Bool.false_eq_true, ite_false] at s1
    have hupd : Function.update (mkA (encSList wL curZ [] ++ tail) 0 n j pVal bL bR remZ curZ sCnt)
        kInp tail = mkA tail 0 n j pVal bL bR remZ curZ (sCnt + 0) := by
      funext i; cases i <;> simp [mkA, Function.update]
    rw [hupd] at s1
    exact ⟨remZ, curZ, some false, rfl, s1.mono (by simp)⟩
  | cons z zs ih =>
    intro remZ curZ sCnt o hpw hrng hacc
    have hz := hrng z (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have hzacc := hacc z (List.mem_cons_self ..)
    let gap := z - curZ
    have hgap : gap < remZ := by omega
    let remZ1 := remZ - gap - 1
    let rest0 := encUnary gap ++ encW (wL z) ++ encSList wL (z + 1) zs ++ tail
    have henc : encSList wL curZ (z :: zs) ++ tail = true :: rest0 := by
      simp [encSList, rest0, gap, List.append_assoc]
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcS .sTag) (pcSet .failPC) (pcU .uStart) (pcS .sGap) kInp rfl
      o (mkA (encSList wL curZ (z :: zs) ++ tail) 0 n j pVal bL bR remZ curZ sCnt)
      true rest0 (by simp [mkA, henc])
    simp only [ite_true] at s1
    have hA1 : Function.update (mkA (encSList wL curZ (z :: zs) ++ tail) 0 n j pVal bL bR remZ curZ sCnt)
        kInp rest0 = mkA rest0 0 n j pVal bL bR remZ curZ sCnt := by
      funext i; cases i <;> simp [mkA, Function.update]
    rw [hA1] at s1
    let rest1 := encW (wL z) ++ encSList wL (z + 1) zs ++ tail
    obtain ⟨o2, s2⟩ := eval_moveGap_run ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcS .sGap) (pcS .sMoveGap) (pcS .sTakeOne) (pcSet .failPC) kRemZ kCurZ
      (by decide) (by decide) (by decide) rfl rfl
      (some true) (mkA rest0 0 n j pVal bL bR remZ curZ sCnt) gap remZ curZ (by omega)
      rest1 (by simp [mkA, rest0, rest1, List.append_assoc]) (by simp [mkA]) (by simp [mkA])
    have hA2 : Function.update (Function.update (Function.update
        (mkA rest0 0 n j pVal bL bR remZ curZ sCnt) kInp rest1)
        kRemZ (List.replicate (remZ - gap) true)) kCurZ (List.replicate (curZ + gap) true) =
        mkA rest1 0 n j pVal bL bR (remZ1 + 1) z sCnt := by
      funext i; cases i <;> simp [mkA, Function.update, gap, remZ1] <;>
        omega
    rw [hA2] at s2
    have s3 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcS .sTakeOne) (pcSet .failPC) (pcS .sCopyZ) (pcS .sCopyZ) kRemZ rfl
      o2 (mkA rest1 0 n j pVal bL bR (remZ1 + 1) z sCnt) true (List.replicate remZ1 true)
      (by simp [mkA, List.replicate_succ])
    simp only [ite_true] at s3
    have hA3 : Function.update (mkA rest1 0 n j pVal bL bR (remZ1 + 1) z sCnt) kRemZ
        (List.replicate remZ1 true) = mkA rest1 0 n j pVal bL bR remZ1 z sCnt := by
      funext i; cases i <;> simp [mkA, Function.update]
    rw [hA3] at s3
    obtain ⟨o4, s4⟩ := eval_sBody_pre ML MR eL eL' eR eR' p pL pR
      rest1 n j pVal bL bR remZ1 z sCnt (some true)
    let A4 := Function.update (Function.update (mkA rest1 0 n j pVal bL bR remZ1 z sCnt)
      kZBuf (bits n z).reverse) kBud (List.replicate bL true)
    let rest2 := encSList wL (z + 1) zs ++ tail
    obtain ⟨o5, s5⟩ := eval_readW_run ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcS .sReadWTag) (pcS .sReadWBud) (pcS .sReadWBit) (pcS .sClearBudW) (pcSet .failPC)
      rfl rfl rfl o4 A4 bL (wL z) rest2 [] hzacc.1
      (by simp [A4, mkA, Function.update, rest1, rest2, List.append_assoc])
      (by simp [A4]) (by simp [A4, mkA, Function.update])
    have hA5 : Function.update (Function.update (Function.update A4 kInp rest2)
        kBud (List.replicate (bL - (wL z).length) true)) kWBuf ((wL z).reverse ++ []) =
        Function.update (Function.update (Function.update
          (mkA rest2 0 n j pVal bL bR remZ1 z sCnt) kZBuf (bits n z).reverse)
          kBud (List.replicate (bL - (wL z).length) true)) kWBuf (wL z).reverse := by
      funext i; cases i <;> simp [A4, mkA, Function.update]
    rw [hA5] at s5
    obtain ⟨o6, s6⟩ := eval_sBody_mid ML MR eL eL' eR eR' p pL pR
      rest2 (wL z) n j pVal bL bR remZ1 z sCnt hzacc.1 o5
    rcases eval_callL_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcS .sCallL) rfl (pair (bits n z) (wL z)) bL hbL o6
        (Function.update (mkA rest2 0 n j pVal bL bR remZ1 z sCnt) kBud (List.replicate bL true))
        (by simp) with
      ⟨_, o7, s7⟩ | ⟨hno, _⟩
    · have hA7 : Function.update (Function.update (mkA rest2 0 n j pVal bL bR remZ1 z sCnt)
          kBud (List.replicate bL true)) kBud [] = mkA rest2 0 n j pVal bL bR remZ1 z sCnt := by
        funext i; cases i <;> simp [mkA, Function.update]
      rw [hA7] at s7
      have s8 := eval_sBody_post ML MR eL eL' eR eR' p pL pR rest2 n j pVal bL bR remZ1 z sCnt o7
      have hrng' : ∀ z' ∈ zs, z + 1 ≤ z' ∧ z' < (z + 1) + remZ1 := by
        intro z' hz'
        have hlt := hpw'.1 z' hz'
        have hz'r := hrng z' (List.mem_cons_of_mem z hz')
        omega
      obtain ⟨remZ', curZ', o', hsum, s9⟩ := ih remZ1 (z + 1) (sCnt + 1) o7
        hpw'.2 hrng' (fun z' hz' => hacc z' (List.mem_cons_of_mem z hz'))
      rw [show sCnt + 1 + zs.length = sCnt + (z :: zs).length by simp; omega] at s9
      refine ⟨remZ', curZ', o', by omega,
        ((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).mono ?_⟩
      have htot_eq : z + 1 + remZ1 = curZ + remZ := by omega
      rw [htot_eq]
      have hzl : z < curZ + remZ := hz.2
      have hwl : (wL z).length ≤ bL := hzacc.1
      have hmul : (n + 1) * (z + 3) + 2 * z ≤ (n + 3) * (curZ + remZ) + 3 * n + 3 := by nlinarith
      have hstep : (zs.length + 1) * ((n + 3) * (curZ + remZ) + 10 * bL + 6 * n +
          @Fintype.card ML.K ML.kFin + 30) =
          zs.length * ((n + 3) * (curZ + remZ) + 10 * bL + 6 * n +
            @Fintype.card ML.K ML.kFin + 30) +
          ((n + 3) * (curZ + remZ) + 10 * bL + 6 * n + @Fintype.card ML.K ML.kFin + 30) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [List.length_cons, hstep]
      dsimp only [gap, remZ1]
      omega
    · exact (hno hzacc.2).elim

private lemma eval_sLoop_sound (n j pVal bL bR : ℕ) (hbL : 1 ≤ bL)
    (inp : List Bool) (remZ curZ sCnt : ℕ) (o : Option Bool)
    (hacc : Reaches (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcS .sTag) 0) o
        (mkA inp 0 n j pVal bL bR remZ curZ sCnt))
      (haltList (H3M ML MR eL eL' eR eR' p pL pR) [true])) :
    ∃ (zs : List ℕ) (tail : List Bool) (o' : Option Bool) (remZ' curZ' : ℕ),
      zs.Pairwise (· < ·) ∧ (∀ z ∈ zs, curZ ≤ z ∧ z < curZ + remZ) ∧
      (∀ z ∈ zs, ∃ w : List Bool, w.length ≤ bL ∧ AcceptsIn ML eL eL' (pair (bits n z) w) bL) ∧
      Reaches (H3M ML MR eL eL' eR eR' p pL pR).step
        (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uStart) 0) o'
          (mkA tail 0 n j pVal bL bR remZ' curZ' (sCnt + zs.length)))
        (haltList (H3M ML MR eL eL' eR eR' p pL pR) [true]) := by
  let d := D p pL pR
  match inp with
  | [] =>
    have s1 := eval_branchPop_nil ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcS .sTag) (pcSet .failPC) (pcU .uStart) (pcS .sGap) kInp rfl
      o (mkA [] 0 n j pVal bL bR remZ curZ sCnt) (by simp [mkA])
    have s2 := eval_failPC ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcSet .failPC) rfl none (mkA [] 0 n j pVal bL bR remZ curZ sCnt)
    exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc (s1.trans s2).toReaches).elim
  | false :: tail =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcS .sTag) (pcSet .failPC) (pcU .uStart) (pcS .sGap) kInp rfl
      o (mkA (false :: tail) 0 n j pVal bL bR remZ curZ sCnt) false tail (by simp [mkA])
    simp only [Bool.false_eq_true, ite_false] at s1
    have hupd : Function.update (mkA (false :: tail) 0 n j pVal bL bR remZ curZ sCnt) kInp tail =
        mkA tail 0 n j pVal bL bR remZ curZ (sCnt + 0) := by
      funext i; cases i <;> simp [mkA, Function.update]
    rw [hupd] at s1
    exact ⟨[], tail, some false, remZ, curZ, List.Pairwise.nil, by simp, by simp,
      (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl s1.toReaches).mp hacc⟩
  | true :: rest0 =>
    have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcS .sTag) (pcSet .failPC) (pcU .uStart) (pcS .sGap) kInp rfl
      o (mkA (true :: rest0) 0 n j pVal bL bR remZ curZ sCnt) true rest0 (by simp [mkA])
    simp only [ite_true] at s1
    have hA1 : Function.update (mkA (true :: rest0) 0 n j pVal bL bR remZ curZ sCnt) kInp rest0 =
        mkA rest0 0 n j pVal bL bR remZ curZ sCnt := by
      funext i; cases i <;> simp [mkA, Function.update]
    rw [hA1] at s1
    have hacc1 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl s1.toReaches).mp hacc
    rcases eval_moveGap_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcS .sGap) (pcS .sMoveGap) (pcS .sTakeOne) (pcSet .failPC) kRemZ kCurZ
        (by decide) (by decide) (by decide) rfl rfl rfl
        (some true) (mkA rest0 0 n j pVal bL bR remZ curZ sCnt) remZ curZ
        (by simp [mkA]) (by simp [mkA]) with
      ⟨gap, rest1, o2, hgap_le, hrest0, s2⟩ | ⟨o', A', hf⟩
    · have hA2 : Function.update (Function.update (Function.update
          (mkA rest0 0 n j pVal bL bR remZ curZ sCnt) kInp rest1)
          kRemZ (List.replicate (remZ - gap) true)) kCurZ (List.replicate (curZ + gap) true) =
          mkA rest1 0 n j pVal bL bR (remZ - gap) (curZ + gap) sCnt := by
        funext i; cases i <;> simp [mkA, Function.update]
      rw [hA2] at s2
      have hacc2 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl s2.toReaches).mp hacc1
      cases hrg : remZ - gap with
      | zero =>
        have s3 := eval_branchPop_nil ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcS .sTakeOne) (pcSet .failPC) (pcS .sCopyZ) (pcS .sCopyZ) kRemZ rfl
          o2 (mkA rest1 0 n j pVal bL bR (remZ - gap) (curZ + gap) sCnt) (by simp [mkA, hrg])
        have s4 := eval_failPC ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcSet .failPC) rfl none (mkA rest1 0 n j pVal bL bR (remZ - gap) (curZ + gap) sCnt)
        exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc2 (s3.trans s4).toReaches).elim
      | succ remZ1 =>
        let z := curZ + gap
        have s3 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcS .sTakeOne) (pcSet .failPC) (pcS .sCopyZ) (pcS .sCopyZ) kRemZ rfl
          o2 (mkA rest1 0 n j pVal bL bR (remZ - gap) z sCnt) true (List.replicate remZ1 true)
          (by simp [mkA, hrg, List.replicate_succ])
        simp only [ite_true] at s3
        have hA3 : Function.update (mkA rest1 0 n j pVal bL bR (remZ - gap) z sCnt) kRemZ
            (List.replicate remZ1 true) = mkA rest1 0 n j pVal bL bR remZ1 z sCnt := by
          funext i; cases i <;> simp [mkA, Function.update]
        rw [hA3] at s3
        obtain ⟨o4, s4⟩ := eval_sBody_pre ML MR eL eL' eR eR' p pL pR
          rest1 n j pVal bL bR remZ1 z sCnt (some true)
        have hacc4 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl
          (s3.trans s4).toReaches).mp hacc2
        let A4 := Function.update (Function.update (mkA rest1 0 n j pVal bL bR remZ1 z sCnt)
          kZBuf (bits n z).reverse) kBud (List.replicate bL true)
        rcases eval_readW_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
            (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
            (pcS .sReadWTag) (pcS .sReadWBud) (pcS .sReadWBit) (pcS .sClearBudW) (pcSet .failPC)
            rfl rfl rfl rfl o4 A4 bL [] (by simp [A4])
            (by simp [A4, mkA, Function.update]) with
          ⟨w, rest2, o5, hwlen, hrest1, s5⟩ | ⟨o', A', hf⟩
        · have hA5 : Function.update (Function.update (Function.update A4 kInp rest2)
              kBud (List.replicate (bL - w.length) true)) kWBuf (w.reverse ++ []) =
              Function.update (Function.update (Function.update
                (mkA rest2 0 n j pVal bL bR remZ1 z sCnt) kZBuf (bits n z).reverse)
                kBud (List.replicate (bL - w.length) true)) kWBuf w.reverse := by
            funext i; cases i <;> simp [A4, mkA, Function.update]
          rw [hA5] at s5
          obtain ⟨o6, s6⟩ := eval_sBody_mid ML MR eL eL' eR eR' p pL pR
            rest2 w n j pVal bL bR remZ1 z sCnt hwlen o5
          have hacc6 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl
            (s5.trans s6).toReaches).mp hacc4
          rcases eval_callL_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
              (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
              (pcS .sCallL) rfl (pair (bits n z) w) bL hbL o6
              (Function.update (mkA rest2 0 n j pVal bL bR remZ1 z sCnt) kBud (List.replicate bL true))
              (by simp) with
            ⟨haccL, o7, s7⟩ | ⟨_, v', SL', A', hf⟩
          · have hA7 : Function.update (Function.update (mkA rest2 0 n j pVal bL bR remZ1 z sCnt)
                kBud (List.replicate bL true)) kBud [] = mkA rest2 0 n j pVal bL bR remZ1 z sCnt := by
              funext i; cases i <;> simp [mkA, Function.update]
            rw [hA7] at s7
            have s8 := eval_sBody_post ML MR eL eL' eR eR' p pL pR rest2 n j pVal bL bR remZ1 z sCnt o7
            have hacc8 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl
              (s7.trans s8).toReaches).mp hacc6
            have hlen_lt : rest2.length < (true :: rest0).length := by
              simp only [mkA] at hrest0
              simp [A4, mkA, Function.update] at hrest1
              have h1 : rest1.length ≤ rest0.length := by rw [hrest0, List.length_append]; omega
              have h2 : rest2.length ≤ rest1.length := by rw [hrest1, List.length_append]; omega
              simp; omega
            obtain ⟨zs, tail, o', remZ', curZ', hpw, hrng, hzs_acc, htail⟩ :=
              eval_sLoop_sound n j pVal bL bR hbL rest2 remZ1 (z + 1) (sCnt + 1) o7 hacc8
            refine ⟨z :: zs, tail, o', remZ', curZ', ?_, ?_, ?_, ?_⟩
            · exact List.pairwise_cons.mpr ⟨fun z' hz' => by have := hrng z' hz'; omega, hpw⟩
            · intro z' hz'
              rcases List.mem_cons.mp hz' with rfl | hmem
              · omega
              · have := hrng z' hmem; omega
            · intro z' hz'
              rcases List.mem_cons.mp hz' with rfl | hmem
              · exact ⟨w, hwlen, haccL⟩
              · exact hzs_acc z' hmem
            · rw [show sCnt + (z :: zs).length = sCnt + 1 + zs.length by simp; omega]; exact htail
          · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc6 hf).elim
        · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc4 hf).elim
    · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc1 hf).elim
termination_by inp.length

/-! ### U-Loop Body, Completeness, and Soundness -/

private lemma eval_uBody_pre1 (inp : List Bool) (n jRem pVal bL bR curK remK : ℕ) (o : Option Bool) :
    let A0 := mkA inp 0 n jRem pVal bL bR 0 curK remK
    ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uCopyP) 0) o A0)
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uDiff) 0) o'
        (Function.update (Function.update A0 kT2 (List.replicate pVal true))
          kT1 (List.replicate curK true))))
      (2 * pVal + 2 * curK + 4) := by
  let d := D p pL pR
  let A0 := mkA inp 0 n jRem pVal bL bR 0 curK remK
  obtain ⟨o1, s1⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uCopyP) (pcU .uCopyK) kP kT2 kT3 (by decide) (by decide) (by decide) rfl
    o A0 (by simp [A0, mkA])
  let A1 := Function.update A0 kT2 ((A0 kP).reverse ++ A0 kT2)
  have hA0p : (A0 kP).length = pVal := by simp [A0, mkA]
  obtain ⟨o2, s2⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uCopyK) (pcU .uDiff) kCurZ kT1 kT3 (by decide) (by decide) (by decide) rfl
    o1 A1 (by simp [A1, A0, mkA])
  have hA1k : (A1 kCurZ).length = curK := by simp [A1, A0, mkA]
  have hfin : Function.update A1 kT1 ((A1 kCurZ).reverse ++ A1 kT1) =
      Function.update (Function.update A0 kT2 (List.replicate pVal true))
        kT1 (List.replicate curK true) := by
    funext i; cases i <;> simp [A1, A0, mkA, Function.update]
  rw [hfin] at s2
  refine ⟨o2, (s1.trans s2).mono ?_⟩
  rw [hA0p, hA1k]; omega

private lemma eval_uBody_pre2 (rest : List Bool) (n jRem pVal bL bR curK remK r pRem : ℕ) (o : Option Bool) :
    let A0 := mkA rest 0 n jRem pVal bL bR 0 curK remK
    let A1 := Function.update (Function.update A0 kT1 (List.replicate r true))
      kT2 (List.replicate pRem true)
    ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uClearP) 0) o A1)
      (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uReadWTag) 0) o'
        (Function.update (Function.update A0 kZBuf (bits (n + 1) r).reverse)
          kBud (List.replicate bR true))))
      (pRem + (n + 2) * (r + 3) + 2 * n + 2 * bR + 7) := by
  let d := D p pL pR
  let A0 := mkA rest 0 n jRem pVal bL bR 0 curK remK
  let A1 := Function.update (Function.update A0 kT1 (List.replicate r true))
    kT2 (List.replicate pRem true)
  obtain ⟨o1, s1⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uClearP) (pcU .uCopyN) kT2 rfl o A1
  let A2 := Function.update A1 kT2 []
  have hA1t2 : (A1 kT2).length = pRem := by simp [A1]
  obtain ⟨o2, s2⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uCopyN) (pcU .uIncN) kN kT2 kT3 (by decide) (by decide) (by decide) rfl
    o1 A2 (by simp [A2, A1, A0, mkA, Function.update])
  let A3 := Function.update A2 kT2 ((A2 kN).reverse ++ A2 kT2)
  have hA2n : (A2 kN).length = n := by simp [A2, A1, A0, mkA, Function.update]
  have s3 := eval_pushN ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uIncN) (pcU .uU2BLoop) kT2 true 1 rfl o2 A3
  let A4 := Function.update A3 kT2 (List.replicate 1 true ++ A3 kT2)
  obtain ⟨o4, s4⟩ := eval_u2b ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uU2BLoop) (pcU .uU2BStep) (pcU .uU2BClear) (pcU .uCopyBR1)
    rfl rfl rfl o2 A4 r (n + 1)
    (by simp [A4, A3, A2, A1, Function.update])
    (by simp [A4, A3, A2, A1, A0, mkA, Function.update, List.replicate_succ])
    (by simp [A4, A3, A2, A1, A0, mkA, Function.update])
    (by simp [A4, A3, A2, A1, A0, mkA, Function.update])
  let A5 := Function.update (Function.update (Function.update A4 kT1 []) kT2 [])
    kZBuf (bits (n + 1) r).reverse
  obtain ⟨o5, s5⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uCopyBR1) (pcU .uReadWTag) kBR kBud kT3 (by decide) (by decide) (by decide) rfl
    o4 A5 (by simp [A5, A4, A3, A2, A1, A0, mkA, Function.update])
  have hA5br : (A5 kBR).length = bR := by simp [A5, A4, A3, A2, A1, A0, mkA, Function.update]
  have hfin : Function.update A5 kBud ((A5 kBR).reverse ++ A5 kBud) =
      Function.update (Function.update A0 kZBuf (bits (n + 1) r).reverse)
        kBud (List.replicate bR true) := by
    funext i; cases i <;> simp [A5, A4, A3, A2, A1, A0, mkA, Function.update]
  rw [hfin] at s5
  refine ⟨o5, ((((s1.trans s2).trans s3).trans s4).trans s5).mono ?_⟩
  rw [hA1t2, hA2n, hA5br, show n + 1 + 1 = n + 2 by omega]; omega

private lemma eval_uBody_mid (rest w : List Bool) (n jRem pVal bL bR curK remK r : ℕ)
    (hwlen : w.length ≤ bR) (o : Option Bool) :
    let A0 := mkA rest 0 n jRem pVal bL bR 0 curK remK
    let A2 := Function.update (Function.update (Function.update A0 kZBuf (bits (n + 1) r).reverse)
      kBud (List.replicate (bR - w.length) true)) kWBuf w.reverse
    ∃ o', ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uClearBudW) 0) o A2)
      (some (mcfgFull ML MR eL eL' eR eR' (h3Prog p pL pR (D p pL pR))
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext) (pcL (pcU .uCallR) 0)
        (ML.initialState, MR.initialState, o')
        (nilL ML) (initLStk MR ((pair (bits (n + 1) r) w).map eR.symm))
        (Function.update A0 kBud (List.replicate bR true))))
      (3 * bR + n + 6) := by
  let d := D p pL pR
  let A0 := mkA rest 0 n jRem pVal bL bR 0 curK remK
  let A2 := Function.update (Function.update (Function.update A0 kZBuf (bits (n + 1) r).reverse)
    kBud (List.replicate (bR - w.length) true)) kWBuf w.reverse
  obtain ⟨o1, s1⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uClearBudW) (pcU .uCopyBR2) kBud rfl o A2
  let A3 := Function.update A2 kBud []
  have hA2bud : (A2 kBud).length = bR - w.length := by simp [A2, Function.update]
  obtain ⟨o2, s2⟩ := eval_copy ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uCopyBR2) (pcU .uEmitR) kBR kBud kT3 (by decide) (by decide) (by decide) rfl
    o1 A3 (by simp [A3, A2, A0, mkA, Function.update])
  let A4 := Function.update A3 kBud ((A3 kBR).reverse ++ A3 kBud)
  have hA3br : (A3 kBR).length = bR := by simp [A3, A2, A0, mkA, Function.update]
  obtain ⟨o3, s3⟩ := eval_emitPairR ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcU .uEmitR) (pcU .uCallR) kZBuf kWBuf (by decide) rfl o2 A4 (bits (n + 1) r) w
    (by simp [A4, A3, A2, Function.update]) (by simp [A4, A3, A2, Function.update])
  have hfin : Function.update (Function.update A4 kWBuf []) kZBuf [] =
      Function.update A0 kBud (List.replicate bR true) := by
    funext i; cases i <;> simp [A4, A3, A2, A0, mkA, Function.update]
  rw [hfin] at s3
  refine ⟨o3, ((s1.trans s2).trans s3).mono ?_⟩
  rw [hA2bud, hA3br, bits_length]; omega

private def encUList (rOf : ℕ → ℕ) (wR : ℕ → List Bool) : Bool → ℕ → List ℕ → List Bool
  | _, _, [] => []
  | true, curK, k :: ks =>
      encUnary (k - curK) ++ encUnary (k - rOf k) ++ encW (wR k) ++ encUList rOf wR false k ks
  | false, curK, k :: ks =>
      encUnary (k - (curK + 1)) ++ encUnary (k - rOf k) ++ encW (wR k) ++ encUList rOf wR false k ks

private lemma encUList_length_le (rOf : ℕ → ℕ) (wR : ℕ → List Bool) (pVal B : ℕ) :
    ∀ (ks : List ℕ) (first : Bool) (curK remK : ℕ),
    ks.Pairwise (· < ·) →
    (∀ k ∈ ks, (if first then curK ≤ k else curK < k) ∧ k ≤ curK + remK) →
    (∀ k ∈ ks, rOf k ≤ k ∧ k ≤ rOf k + pVal) →
    (∀ k ∈ ks, (wR k).length ≤ B) →
    (encUList rOf wR first curK ks).length ≤ remK + ks.length * (pVal + 2 * B + 3)
  | [], _, _, _, _, _, _, _ => by simp [encUList]
  | k :: ks, first, curK, remK, hpw, hrng, hr, hw => by
    have hk := hrng k (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have hkr := hr k (List.mem_cons_self ..)
    have hkw := hw k (List.mem_cons_self ..)
    have hrng' : ∀ k' ∈ ks, (if false then k ≤ k' else k < k') ∧ k' ≤ k + (curK + remK - k) := by
      intro k' hk'
      have hlt := hpw'.1 k' hk'
      have hk'r := hrng k' (List.mem_cons_of_mem k hk')
      simp only [Bool.false_eq_true, ite_false]
      omega
    have ih := encUList_length_le rOf wR pVal B ks false k (curK + remK - k)
      hpw'.2 hrng' (fun k' hk' => hr k' (List.mem_cons_of_mem k hk'))
      (fun k' hk' => hw k' (List.mem_cons_of_mem k hk'))
    cases first with
    | true =>
      simp only [encUList, ite_true, List.length_append, List.length_cons,
        encUnary_length, encW_length] at hk ⊢
      have h1 : k - curK + (curK + remK - k) = remK := by omega
      have h2 : k - rOf k ≤ pVal := by omega
      nlinarith
    | false =>
      simp only [encUList, ite_false, Bool.false_eq_true, List.length_append, List.length_cons,
        encUnary_length, encW_length] at hk ⊢
      have h1 : k - (curK + 1) + 1 + (curK + remK - k) = remK := by omega
      have h2 : k - rOf k ≤ pVal := by omega
      nlinarith

private lemma eval_uLoop_complete (n pVal bL bR : ℕ) (hbR : 1 ≤ bR)
    (rOf : ℕ → ℕ) (wR : ℕ → List Bool) :
    ∀ (ks : List ℕ) (first : Bool) (curK remK : ℕ) (o : Option Bool),
    ks.Pairwise (· < ·) →
    (∀ k ∈ ks, (if first then curK ≤ k else curK < k) ∧ k ≤ curK + remK) →
    (∀ k ∈ ks, rOf k ≤ k ∧ k ≤ rOf k + pVal ∧ (wR k).length ≤ bR ∧
      AcceptsIn MR eR eR' (pair (bits (n + 1) (rOf k)) (wR k)) bR) →
    ∃ (curK' remK' : ℕ) (o' : Option Bool),
      curK' + remK' = curK + remK ∧
      ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
        (hcfg ML MR eL eL' eR eR' p pL pR
          (pcL (if first then pcU .uLoopFirst else pcU .uLoopNext) 0) o
          (mkA (encUList rOf wR first curK ks) 0 n ks.length pVal bL bR 0 curK remK))
        (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .haltPC) 0) o'
          (mkA [] 0 n 0 pVal bL bR 0 curK' remK')))
        (2 * remK + ks.length * ((n + 4) * (curK + remK) + 10 * bR + 5 * pVal + 6 * n +
          @Fintype.card MR.K MR.kFin + 32) + 1) := by
  let d := D p pL pR
  intro ks
  induction ks with
  | nil =>
    intro first curK remK o _ _ _
    cases first with
    | true =>
      have s1 := eval_branchPop_nil ML MR eL eL' eR eR' (h3Prog p pL pR d)
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcU .uLoopFirst) (pcSet .haltPC) (pcU .uGap) (pcU .uGap) kJ rfl
        o (mkA [] 0 n 0 pVal bL bR 0 curK remK) (by simp [mkA])
      exact ⟨curK, remK, none, rfl, by simpa [encUList] using s1.mono (by simp)⟩
    | false =>
      have s1 := eval_branchPop_nil ML MR eL eL' eR eR' (h3Prog p pL pR d)
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcU .uLoopNext) (pcSet .haltPC) (pcU .uMandInc) (pcU .uMandInc) kJ rfl
        o (mkA [] 0 n 0 pVal bL bR 0 curK remK) (by simp [mkA])
      exact ⟨curK, remK, none, rfl, by simpa [encUList] using s1.mono (by simp)⟩
  | cons k ks ih =>
    intro first curK remK o hpw hrng hacc
    have hk := hrng k (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have hkacc := hacc k (List.mem_cons_self ..)
    let baseK := if first then curK else curK + 1
    let rem0 := if first then remK else remK - 1
    have hbase_sum : baseK + rem0 = curK + remK := by
      cases first with | true => simp [baseK, rem0] | false => simp only [baseK, rem0, ite_false, Bool.false_eq_true] at hk ⊢; omega
    have hbase_le : baseK ≤ k := by
      cases first <;> simp only [baseK, ite_true, ite_false, Bool.false_eq_true] at hk ⊢ <;> omega
    let gap := k - baseK
    have hgap_le : gap ≤ rem0 := by omega
    let rest1 := encUnary (k - rOf k) ++ encW (wR k) ++ encUList rOf wR false k ks
    have henc : encUList rOf wR first curK (k :: ks) = encUnary gap ++ rest1 := by
      cases first <;> simp [encUList, baseK, gap, rest1, List.append_assoc]
    have hto_gap : ∃ o1, ReachesIn (H3M ML MR eL eL' eR eR' p pL pR).step
        (hcfg ML MR eL eL' eR eR' p pL pR
          (pcL (if first then pcU .uLoopFirst else pcU .uLoopNext) 0) o
          (mkA (encUnary gap ++ rest1) 0 n (ks.length + 1) pVal bL bR 0 curK remK))
        (some (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uGap) 0) o1
          (mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 baseK rem0)))
        (if first then 1 else 2) := by
      cases first with
      | true =>
        simp only [ite_true, baseK, rem0]
        have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcU .uLoopFirst) (pcSet .haltPC) (pcU .uGap) (pcU .uGap) kJ rfl
          o (mkA (encUnary gap ++ rest1) 0 n (ks.length + 1) pVal bL bR 0 curK remK)
          true (List.replicate ks.length true) (by simp [mkA, List.replicate_succ])
        simp only [ite_true] at s1
        have hupd : Function.update (mkA (encUnary gap ++ rest1) 0 n (ks.length + 1) pVal bL bR 0 curK remK)
            kJ (List.replicate ks.length true) =
            mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 curK remK := by
          funext i; cases i <;> simp [mkA, Function.update]
        rw [hupd] at s1
        exact ⟨some true, s1⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hk ⊢
        have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcU .uLoopNext) (pcSet .haltPC) (pcU .uMandInc) (pcU .uMandInc) kJ rfl
          o (mkA (encUnary gap ++ rest1) 0 n (ks.length + 1) pVal bL bR 0 curK remK)
          true (List.replicate ks.length true) (by simp [mkA, List.replicate_succ])
        simp only [ite_true] at s1
        have hupd1 : Function.update (mkA (encUnary gap ++ rest1) 0 n (ks.length + 1) pVal bL bR 0 curK remK)
            kJ (List.replicate ks.length true) =
            mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 curK remK := by
          funext i; cases i <;> simp [mkA, Function.update]
        rw [hupd1] at s1
        have hrem_pos : remK = rem0 + 1 := by simp only [rem0, Bool.false_eq_true, ite_false]; omega
        have s2 := eval_movePop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcU .uMandInc) (pcSet .failPC) (pcU .uGap) kSCnt kCurZ (by decide) rfl
          (some true) (mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 curK remK)
          true (List.replicate rem0 true) (by simp [mkA, hrem_pos, List.replicate_succ])
        have hupd2 : Function.update (Function.update
            (mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 curK remK)
            kSCnt (List.replicate rem0 true)) kCurZ
            (true :: mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 curK remK kCurZ) =
            mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 baseK rem0 := by
          funext i; cases i <;> simp [mkA, Function.update, baseK, List.replicate_succ]
        rw [hupd2] at s2
        exact ⟨some true, s1.trans s2⟩
    obtain ⟨o1, s1⟩ := hto_gap
    obtain ⟨o2, s2⟩ := eval_moveGap_run ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcU .uGap) (pcU .uMoveGap) (pcU .uCopyP) (pcSet .failPC) kSCnt kCurZ
      (by decide) (by decide) (by decide) rfl rfl
      o1 (mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 baseK rem0)
      gap rem0 baseK hgap_le rest1 (by simp [mkA]) (by simp [mkA]) (by simp [mkA])
    let remK1 := rem0 - gap
    have hA2 : Function.update (Function.update (Function.update
        (mkA (encUnary gap ++ rest1) 0 n ks.length pVal bL bR 0 baseK rem0) kInp rest1)
        kSCnt (List.replicate (rem0 - gap) true)) kCurZ (List.replicate (baseK + gap) true) =
        mkA rest1 0 n ks.length pVal bL bR 0 k remK1 := by
      funext i; cases i <;> simp [mkA, Function.update, remK1]
      omega
    rw [hA2] at s2
    obtain ⟨o3, s3⟩ := eval_uBody_pre1 ML MR eL eL' eR eR' p pL pR
      rest1 n ks.length pVal bL bR k remK1 o2
    let A3 := Function.update (Function.update (mkA rest1 0 n ks.length pVal bL bR 0 k remK1)
      kT2 (List.replicate pVal true)) kT1 (List.replicate k true)
    let rest2 := encW (wR k) ++ encUList rOf wR false k ks
    obtain ⟨o4, s4⟩ := eval_decDiff_run ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcU .uDiff) (pcU .uDecDiff) (pcU .uClearP) (pcSet .failPC) rfl rfl
      o3 A3 (k - rOf k) k pVal (by omega) (by omega) rest2
      (by simp [A3, mkA, Function.update, rest1, rest2, List.append_assoc])
      (by simp [A3]) (by simp [A3, Function.update])
    have hA4 : Function.update (Function.update (Function.update A3 kInp rest2)
        kT1 (List.replicate (k - (k - rOf k)) true)) kT2 (List.replicate (pVal - (k - rOf k)) true) =
        Function.update (Function.update (mkA rest2 0 n ks.length pVal bL bR 0 k remK1)
          kT1 (List.replicate (rOf k) true)) kT2 (List.replicate (pVal - (k - rOf k)) true) := by
      funext i; cases i <;> simp [A3, mkA, Function.update]
      omega
    rw [hA4] at s4
    obtain ⟨o5, s5⟩ := eval_uBody_pre2 ML MR eL eL' eR eR' p pL pR
      rest2 n ks.length pVal bL bR k remK1 (rOf k) (pVal - (k - rOf k)) o4
    let A5 := Function.update (Function.update (mkA rest2 0 n ks.length pVal bL bR 0 k remK1)
      kZBuf (bits (n + 1) (rOf k)).reverse) kBud (List.replicate bR true)
    let rest3 := encUList rOf wR false k ks
    obtain ⟨o6, s6⟩ := eval_readW_run ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcU .uReadWTag) (pcU .uReadWBud) (pcU .uReadWBit) (pcU .uClearBudW) (pcSet .failPC)
      rfl rfl rfl o5 A5 bR (wR k) rest3 [] hkacc.2.2.1
      (by simp [A5, mkA, Function.update, rest2, rest3])
      (by simp [A5]) (by simp [A5, mkA, Function.update])
    have hA6 : Function.update (Function.update (Function.update A5 kInp rest3)
        kBud (List.replicate (bR - (wR k).length) true)) kWBuf ((wR k).reverse ++ []) =
        Function.update (Function.update (Function.update
          (mkA rest3 0 n ks.length pVal bL bR 0 k remK1) kZBuf (bits (n + 1) (rOf k)).reverse)
          kBud (List.replicate (bR - (wR k).length) true)) kWBuf (wR k).reverse := by
      funext i; cases i <;> simp [A5, mkA, Function.update]
    rw [hA6] at s6
    obtain ⟨o7, s7⟩ := eval_uBody_mid ML MR eL eL' eR eR' p pL pR
      rest3 (wR k) n ks.length pVal bL bR k remK1 (rOf k) hkacc.2.2.1 o6
    rcases eval_callR_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcU .uCallR) rfl (pair (bits (n + 1) (rOf k)) (wR k)) bR hbR o7
        (Function.update (mkA rest3 0 n ks.length pVal bL bR 0 k remK1) kBud (List.replicate bR true))
        (by simp) with
      ⟨_, o8, s8⟩ | ⟨hno, _⟩
    · have hA8 : Function.update (Function.update (mkA rest3 0 n ks.length pVal bL bR 0 k remK1)
          kBud (List.replicate bR true)) kBud [] = mkA rest3 0 n ks.length pVal bL bR 0 k remK1 := by
        funext i; cases i <;> simp [mkA, Function.update]
      rw [hA8] at s8
      have hrng' : ∀ k' ∈ ks, (if false then k ≤ k' else k < k') ∧ k' ≤ k + remK1 := by
        intro k' hk'
        have hlt := hpw'.1 k' hk'
        have hk'r := hrng k' (List.mem_cons_of_mem k hk')
        simp only [Bool.false_eq_true, ite_false]
        omega
      obtain ⟨curK', remK', o', hsum, s9⟩ := ih false k remK1 o8
        hpw'.2 hrng' (fun k' hk' => hacc k' (List.mem_cons_of_mem k hk'))
      simp only [Bool.false_eq_true, ite_false] at s9
      rw [henc]
      simp only [List.length_cons]
      refine ⟨curK', remK', o', by omega,
        ((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).mono ?_⟩
      have htot_eq : k + remK1 = curK + remK := by omega
      rw [htot_eq]
      have hgap_sum : (if first then 1 else 2) + 2 * gap + 2 * remK1 ≤ 2 * remK + 1 := by
        cases first <;> simp only [remK1, gap, baseK, rem0, ite_true, ite_false,
          Bool.false_eq_true] at hbase_sum hgap_le hbase_le hk ⊢ <;> omega
      have hmul : 2 * k + (n + 2) * (rOf k + 3) ≤ (n + 4) * (curK + remK) + 3 * n + 6 := by
        have hrle : rOf k ≤ curK + remK := hkacc.1.trans hk.2
        have hkle : k ≤ curK + remK := hk.2
        nlinarith
      have hdiff : 2 * (k - rOf k) + (pVal - (k - rOf k)) ≤ 2 * pVal := by omega
      have hwl : (wR k).length ≤ bR := hkacc.2.2.1
      have hstep : (ks.length + 1) * ((n + 4) * (curK + remK) + 10 * bR + 5 * pVal + 6 * n +
          @Fintype.card MR.K MR.kFin + 32) =
          ks.length * ((n + 4) * (curK + remK) + 10 * bR + 5 * pVal + 6 * n +
            @Fintype.card MR.K MR.kFin + 32) +
          ((n + 4) * (curK + remK) + 10 * bR + 5 * pVal + 6 * n +
            @Fintype.card MR.K MR.kFin + 32) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hstep]
      omega
    · exact (hno hkacc.2.2.2).elim

private lemma eval_uLoop_sound (n pVal bL bR : ℕ) (hbR : 1 ≤ bR) :
    ∀ (jRem : ℕ) (first : Bool) (inp : List Bool) (curK remK : ℕ) (o : Option Bool),
    Reaches (H3M ML MR eL eL' eR eR' p pL pR).step
      (hcfg ML MR eL eL' eR eR' p pL pR
        (pcL (if first then pcU .uLoopFirst else pcU .uLoopNext) 0) o
        (mkA inp 0 n jRem pVal bL bR 0 curK remK))
      (haltList (H3M ML MR eL eL' eR eR' p pL pR) [true]) →
    ∃ ks : List ℕ, ks.length = jRem ∧ ks.Pairwise (· < ·) ∧
      (∀ k ∈ ks, (if first then curK ≤ k else curK < k) ∧ k ≤ curK + remK) ∧
      (∀ k ∈ ks, ∃ (r : ℕ) (w : List Bool), r ≤ k ∧ k ≤ r + pVal ∧ w.length ≤ bR ∧
        AcceptsIn MR eR eR' (pair (bits (n + 1) r) w) bR) := by
  let d := D p pL pR
  intro jRem
  induction jRem with
  | zero =>
    intro first inp curK remK o _
    exact ⟨[], rfl, List.Pairwise.nil, by simp, by simp⟩
  | succ jRem ih =>
    intro first inp curK remK o hacc
    have hto_gap : ∃ (baseK rem0 : ℕ) (o1 : Option Bool),
        baseK + rem0 = curK + remK ∧ (if first then curK ≤ baseK else curK < baseK) ∧
        Reaches (H3M ML MR eL eL' eR eR' p pL pR).step
          (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcU .uGap) 0) o1
            (mkA inp 0 n jRem pVal bL bR 0 baseK rem0))
          (haltList (H3M ML MR eL eL' eR eR' p pL pR) [true]) := by
      cases first with
      | true =>
        simp only [ite_true] at hacc ⊢
        have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcU .uLoopFirst) (pcSet .haltPC) (pcU .uGap) (pcU .uGap) kJ rfl
          o (mkA inp 0 n (jRem + 1) pVal bL bR 0 curK remK)
          true (List.replicate jRem true) (by simp [mkA, List.replicate_succ])
        simp only [ite_true] at s1
        have hupd : Function.update (mkA inp 0 n (jRem + 1) pVal bL bR 0 curK remK)
            kJ (List.replicate jRem true) = mkA inp 0 n jRem pVal bL bR 0 curK remK := by
          funext i; cases i <;> simp [mkA, Function.update]
        rw [hupd] at s1
        exact ⟨curK, remK, some true, rfl, le_rfl,
          (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl s1.toReaches).mp hacc⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hacc ⊢
        have s1 := eval_branchPop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcU .uLoopNext) (pcSet .haltPC) (pcU .uMandInc) (pcU .uMandInc) kJ rfl
          o (mkA inp 0 n (jRem + 1) pVal bL bR 0 curK remK)
          true (List.replicate jRem true) (by simp [mkA, List.replicate_succ])
        simp only [ite_true] at s1
        have hupd1 : Function.update (mkA inp 0 n (jRem + 1) pVal bL bR 0 curK remK)
            kJ (List.replicate jRem true) = mkA inp 0 n jRem pVal bL bR 0 curK remK := by
          funext i; cases i <;> simp [mkA, Function.update]
        rw [hupd1] at s1
        have hacc1 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl s1.toReaches).mp hacc
        cases remK with
        | zero =>
          have s2 := eval_movePop_nil ML MR eL eL' eR eR' (h3Prog p pL pR d)
            (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
            (pcU .uMandInc) (pcSet .failPC) (pcU .uGap) kSCnt kCurZ rfl
            (some true) (mkA inp 0 n jRem pVal bL bR 0 curK 0) (by simp [mkA])
          have s3 := eval_failPC ML MR eL eL' eR eR' (h3Prog p pL pR d)
            (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
            (pcSet .failPC) rfl none (mkA inp 0 n jRem pVal bL bR 0 curK 0)
          exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc1 (s2.trans s3).toReaches).elim
        | succ rem0 =>
          have s2 := eval_movePop_cons ML MR eL eL' eR eR' (h3Prog p pL pR d)
            (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
            (pcU .uMandInc) (pcSet .failPC) (pcU .uGap) kSCnt kCurZ (by decide) rfl
            (some true) (mkA inp 0 n jRem pVal bL bR 0 curK (rem0 + 1))
            true (List.replicate rem0 true) (by simp [mkA, List.replicate_succ])
          have hupd2 : Function.update (Function.update
              (mkA inp 0 n jRem pVal bL bR 0 curK (rem0 + 1)) kSCnt (List.replicate rem0 true))
              kCurZ (true :: mkA inp 0 n jRem pVal bL bR 0 curK (rem0 + 1) kCurZ) =
              mkA inp 0 n jRem pVal bL bR 0 (curK + 1) rem0 := by
            funext i; cases i <;> simp [mkA, Function.update, List.replicate_succ]
          rw [hupd2] at s2
          exact ⟨curK + 1, rem0, some true, by omega, Nat.lt_succ_self curK,
            (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl s2.toReaches).mp hacc1⟩
    obtain ⟨baseK, rem0, o1, hsum0, hbase_rel, hacc1⟩ := hto_gap
    rcases eval_moveGap_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcU .uGap) (pcU .uMoveGap) (pcU .uCopyP) (pcSet .failPC) kSCnt kCurZ
        (by decide) (by decide) (by decide) rfl rfl rfl
        o1 (mkA inp 0 n jRem pVal bL bR 0 baseK rem0) rem0 baseK
        (by simp [mkA]) (by simp [mkA]) with
      ⟨gap, rest1, o2, hgap_le, _, s2⟩ | ⟨o', A', hf⟩
    · let k := baseK + gap
      let remK1 := rem0 - gap
      have hA2 : Function.update (Function.update (Function.update
          (mkA inp 0 n jRem pVal bL bR 0 baseK rem0) kInp rest1)
          kSCnt (List.replicate (rem0 - gap) true)) kCurZ (List.replicate (baseK + gap) true) =
          mkA rest1 0 n jRem pVal bL bR 0 k remK1 := by
        funext i; cases i <;> simp [mkA, Function.update, k, remK1]
      rw [hA2] at s2
      obtain ⟨o3, s3⟩ := eval_uBody_pre1 ML MR eL eL' eR eR' p pL pR
        rest1 n jRem pVal bL bR k remK1 o2
      have hacc3 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl
        (s2.trans s3).toReaches).mp hacc1
      let A3 := Function.update (Function.update (mkA rest1 0 n jRem pVal bL bR 0 k remK1)
        kT2 (List.replicate pVal true)) kT1 (List.replicate k true)
      rcases eval_decDiff_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcU .uDiff) (pcU .uDecDiff) (pcU .uClearP) (pcSet .failPC) rfl rfl rfl
          o3 A3 k pVal (by simp [A3]) (by simp [A3, Function.update]) with
        ⟨diff, rest2, o4, hdk, hdP, _, s4⟩ | ⟨o', A', hf⟩
      · let r := k - diff
        have hA4 : Function.update (Function.update (Function.update A3 kInp rest2)
            kT1 (List.replicate (k - diff) true)) kT2 (List.replicate (pVal - diff) true) =
            Function.update (Function.update (mkA rest2 0 n jRem pVal bL bR 0 k remK1)
              kT1 (List.replicate r true)) kT2 (List.replicate (pVal - diff) true) := by
          funext i; cases i <;> simp [A3, mkA, Function.update, r]
        rw [hA4] at s4
        obtain ⟨o5, s5⟩ := eval_uBody_pre2 ML MR eL eL' eR eR' p pL pR
          rest2 n jRem pVal bL bR k remK1 r (pVal - diff) o4
        have hacc5 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl
          (s4.trans s5).toReaches).mp hacc3
        let A5 := Function.update (Function.update (mkA rest2 0 n jRem pVal bL bR 0 k remK1)
          kZBuf (bits (n + 1) r).reverse) kBud (List.replicate bR true)
        rcases eval_readW_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
            (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
            (pcU .uReadWTag) (pcU .uReadWBud) (pcU .uReadWBit) (pcU .uClearBudW) (pcSet .failPC)
            rfl rfl rfl rfl o5 A5 bR [] (by simp [A5])
            (by simp [A5, mkA, Function.update]) with
          ⟨w, rest3, o6, hwlen, _, s6⟩ | ⟨o', A', hf⟩
        · have hA6 : Function.update (Function.update (Function.update A5 kInp rest3)
              kBud (List.replicate (bR - w.length) true)) kWBuf (w.reverse ++ []) =
              Function.update (Function.update (Function.update
                (mkA rest3 0 n jRem pVal bL bR 0 k remK1) kZBuf (bits (n + 1) r).reverse)
                kBud (List.replicate (bR - w.length) true)) kWBuf w.reverse := by
            funext i; cases i <;> simp [A5, mkA, Function.update]
          rw [hA6] at s6
          obtain ⟨o7, s7⟩ := eval_uBody_mid ML MR eL eL' eR eR' p pL pR
            rest3 w n jRem pVal bL bR k remK1 r hwlen o6
          have hacc7 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl
            (s6.trans s7).toReaches).mp hacc5
          rcases eval_callR_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
              (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
              (pcU .uCallR) rfl (pair (bits (n + 1) r) w) bR hbR o7
              (Function.update (mkA rest3 0 n jRem pVal bL bR 0 k remK1) kBud (List.replicate bR true))
              (by simp) with
            ⟨haccR, o8, s8⟩ | ⟨_, v', SR', A', hf⟩
          · have hA8 : Function.update (Function.update (mkA rest3 0 n jRem pVal bL bR 0 k remK1)
                kBud (List.replicate bR true)) kBud [] = mkA rest3 0 n jRem pVal bL bR 0 k remK1 := by
              funext i; cases i <;> simp [mkA, Function.update]
            rw [hA8] at s8
            have hacc8 := (reaches_of_reaches (f := (H3M ML MR eL eL' eR eR' p pL pR).step) rfl
              s8.toReaches).mp hacc7
            obtain ⟨ks, hlen, hpw, hrng, hks_acc⟩ := ih false rest3 k remK1 o8 hacc8
            refine ⟨k :: ks, by simp [hlen], ?_, ?_, ?_⟩
            · exact List.pairwise_cons.mpr ⟨fun k' hk' => (hrng k' hk').1, hpw⟩
            · intro k' hk'
              rcases List.mem_cons.mp hk' with rfl | hmem
              · cases first <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hbase_rel ⊢ <;> omega
              · have := hrng k' hmem
                simp only [Bool.false_eq_true, ite_false] at this
                cases first <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hbase_rel ⊢ <;> omega
            · intro k' hk'
              rcases List.mem_cons.mp hk' with rfl | hmem
              · exact ⟨r, w, by omega, by omega, hwlen, haccR⟩
              · exact hks_acc k' hmem
          · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc7 hf).elim
        · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc5 hf).elim
      · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc3 hf).elim
    · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc1 hf).elim

private lemma finset_sort_pairwise_lt (s : Finset ℕ) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  rw [List.nodup_iff_pairwise_ne] at hnd
  exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

private lemma nat_le_two_pow (a : ℕ) : a ≤ 2 ^ a :=
  Nat.le_of_lt Nat.lt_two_pow_self

private lemma mul_le_two_pow_add {a b A B : ℕ} (ha : a ≤ 2 ^ A) (hb : b ≤ 2 ^ B) :
    a * b ≤ 2 ^ (A + B) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private lemma h3_W_len_bound (d cL cR m n j pVal bL bR zLen kLen : ℕ)
    (p pL pR : Polynomial ℕ)
    (hn_le : n ≤ m) (hj_le : j ≤ m) (hpVal : pVal = p.eval n)
    (hbL : bL = 2 ^ pL.eval n) (hbR : bR = 2 ^ pR.eval (n + 1))
    (hz_le : zLen ≤ 2 ^ n) (hk_le : kLen ≤ m) :
    let E := d + cL + cR + 80 + 40 * m + 8 * p.eval (m + 1) + 4 * pL.eval (m + 1) + 4 * pR.eval (m + 2)
    (n + 1) + (j + 1) + (2 ^ n + zLen * (2 * bL + 3) + 1) +
      (zLen + kLen * (pVal + 2 * bR + 3)) ≤ 2 ^ E := by
  intro E
  let K := E - 10
  have hE_split : 1024 * 2 ^ K = 2 ^ E := by
    have : 1024 = 2 ^ 10 := by decide
    rw [this, ← pow_add, show 10 + K = E by omega]
  have hpow_le (t : ℕ) (ht : t ≤ K) : 2 ^ t ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) ht
  have hlin_K (x : ℕ) (hx : x ≤ K) : x ≤ 2 ^ K := (nat_le_two_pow x).trans (hpow_le x hx)
  have hp_le : pVal ≤ p.eval (m + 1) := hpVal ▸ poly_eval_mono p (by omega)
  have hbL_le : bL ≤ 2 ^ pL.eval (m + 1) := hbL ▸ Nat.pow_le_pow_right (by omega) (poly_eval_mono pL (by omega))
  have hbR_le : bR ≤ 2 ^ pR.eval (m + 2) := hbR ▸ Nat.pow_le_pow_right (by omega) (poly_eval_mono pR (by omega))
  have h2n_le : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hn_le
  have h2n_K : 2 ^ n ≤ 2 ^ K := h2n_le.trans (hpow_le _ (by omega))
  have h1 : zLen * (2 * bL + 3) ≤ 2 ^ n * (2 * 2 ^ pL.eval (m + 1) + 3) :=
    Nat.mul_le_mul hz_le (by omega)
  have h2a : 2 ^ n * 2 ^ pL.eval (m + 1) ≤ 2 ^ K :=
    (mul_le_two_pow_add h2n_le le_rfl).trans (hpow_le _ (by omega))
  have h2 : 2 ^ n * (2 * 2 ^ pL.eval (m + 1) + 3) ≤ 5 * 2 ^ K := by
    have heq : 2 ^ n * (2 * 2 ^ pL.eval (m + 1) + 3) = 2 * (2 ^ n * 2 ^ pL.eval (m + 1)) + 3 * 2 ^ n := by ring
    omega
  have h3 : kLen * (pVal + 2 * bR + 3) ≤ m * (p.eval (m + 1) + 2 * 2 ^ pR.eval (m + 2) + 3) :=
    Nat.mul_le_mul hk_le (by omega)
  have hm1 : m * (p.eval (m + 1) + 3) ≤ 2 ^ K :=
    (mul_le_two_pow_add (nat_le_two_pow m) (nat_le_two_pow (p.eval (m + 1) + 3))).trans
      (hpow_le _ (by omega))
  have hm2 : m * 2 ^ pR.eval (m + 2) ≤ 2 ^ K :=
    (mul_le_two_pow_add (nat_le_two_pow m) le_rfl).trans (hpow_le _ (by omega))
  have h4 : m * (p.eval (m + 1) + 2 * 2 ^ pR.eval (m + 2) + 3) ≤ 4 * 2 ^ K := by
    have heq : m * (p.eval (m + 1) + 2 * 2 ^ pR.eval (m + 2) + 3) =
        m * (p.eval (m + 1) + 3) + 2 * (m * 2 ^ pR.eval (m + 2)) := by ring
    omega
  have hlin : n + 1 + (j + 1) + 1 ≤ 2 ^ K := hlin_K _ (by omega)
  omega

private lemma h3_steps_bound (d cL cR m n j pVal bL bR zLen kLen curZ' remZ' curK' remK' : ℕ)
    (p pL pR : Polynomial ℕ)
    (hn_le : n ≤ m) (hj_le : j ≤ m) (hpVal : pVal = p.eval n)
    (hbL : bL = 2 ^ pL.eval n) (hbR : bR = 2 ^ pR.eval (n + 1))
    (hz_le : zLen ≤ 2 ^ n) (hk_le : kLen ≤ m)
    (hsumZ : remZ' + curZ' = 2 ^ n + 0) (hsumK : curK' + remK' = 0 + zLen) :
    let E := d + cL + cR + 80 + 40 * m + 8 * p.eval (m + 1) + 4 * pL.eval (m + 1) + 4 * pR.eval (m + 2)
    (3 * m + 2) + (2 * n + 1) + (2 * j + 1) +
      (4 * (n + j) ^ 2 + 12 * (n + j) + m + 25) +
      ((d + 1) * ((p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) * (3 * n + 6) + 9) +
        pVal + 3 * (bL + bR + 2 ^ n) + 3 * (pL.eval n + pR.eval (n + 1) + n) + 6 * n + 20) +
      (2 * 2 ^ n + zLen * ((n + 3) * (0 + 2 ^ n) + 10 * bL + 6 * n + cL + 30) + 1) +
      (curZ' + 1) + (remZ' + 1) +
      (2 * zLen + kLen * ((n + 4) * (0 + zLen) + 10 * bR + 5 * pVal + 6 * n + cR + 32) + 1) +
      (n + pVal + bL + bR + curK' + remK' + 18) ≤ 2 ^ E := by
  intro E
  let K := E - 10
  have hE_split : 1024 * 2 ^ K = 2 ^ E := by
    have : 1024 = 2 ^ 10 := by decide
    rw [this, ← pow_add, show 10 + K = E by omega]
  have hpow_le (t : ℕ) (ht : t ≤ K) : 2 ^ t ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) ht
  have hlin_K (x : ℕ) (hx : x ≤ K) : x ≤ 2 ^ K := (nat_le_two_pow x).trans (hpow_le x hx)
  have hp_le : pVal ≤ p.eval (m + 1) := hpVal ▸ poly_eval_mono p (by omega)
  have hp1_le : p.eval (n + 1) ≤ p.eval (m + 1) := poly_eval_mono p (by omega)
  have hpL_le : pL.eval n ≤ pL.eval (m + 1) := poly_eval_mono pL (by omega)
  have hpL1_le : pL.eval (n + 1) ≤ pL.eval (m + 1) := poly_eval_mono pL (by omega)
  have hpR_le : pR.eval (n + 1) ≤ pR.eval (m + 2) := poly_eval_mono pR (by omega)
  have hpR2_le : pR.eval (n + 2) ≤ pR.eval (m + 2) := poly_eval_mono pR (by omega)
  have hbL_le : bL ≤ 2 ^ pL.eval (m + 1) := hbL ▸ Nat.pow_le_pow_right (by omega) hpL_le
  have hbR_le : bR ≤ 2 ^ pR.eval (m + 2) := hbR ▸ Nat.pow_le_pow_right (by omega) hpR_le
  have h2n_le : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hn_le
  have hbL_K : bL ≤ 2 ^ K := hbL_le.trans (hpow_le _ (by omega))
  have hbR_K : bR ≤ 2 ^ K := hbR_le.trans (hpow_le _ (by omega))
  have h2n_K : 2 ^ n ≤ 2 ^ K := h2n_le.trans (hpow_le _ (by omega))
  have hpair_b : 4 * (n + j) ^ 2 + 12 * (n + j) + m + 25 ≤ 30 * 2 ^ K := by
    have hsq : (n + j) * (n + j) ≤ 2 ^ K :=
      (mul_le_two_pow_add (nat_le_two_pow (n + j)) (nat_le_two_pow (n + j))).trans
        (hpow_le _ (by omega))
    have hl : 12 * (n + j) + m + 25 ≤ 2 ^ K := hlin_K _ (by omega)
    rw [sq]; omega
  have hsetup_b : (d + 1) * ((p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) * (3 * n + 6) + 9) ≤
      10 * 2 ^ K := by
    have ha : (d + 1) * (3 * n + 6) ≤ 2 ^ (d + 1 + (3 * m + 6)) :=
      mul_le_two_pow_add (nat_le_two_pow (d + 1))
        ((show 3 * n + 6 ≤ 3 * m + 6 by omega).trans (nat_le_two_pow _))
    have hb : (d + 1) * (3 * n + 6) * (p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) ≤ 2 ^ K :=
      (mul_le_two_pow_add ha (nat_le_two_pow _)).trans (hpow_le _ (by omega))
    have hc : (d + 1) * 9 ≤ 9 * 2 ^ K := by
      have := hlin_K (d + 1) (by omega); omega
    have heq : (d + 1) * ((p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) * (3 * n + 6) + 9) =
        (d + 1) * (3 * n + 6) * (p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) + (d + 1) * 9 := by
      ring
    omega
  have hsLoop_b : zLen * ((n + 3) * (0 + 2 ^ n) + 10 * bL + 6 * n + cL + 30) ≤ 20 * 2 ^ K := by
    have hs1 : 2 ^ n * ((n + 3) * 2 ^ n) ≤ 2 ^ K := by
      have hinner : (n + 3) * 2 ^ n ≤ 2 ^ (n + 3 + n) :=
        mul_le_two_pow_add (nat_le_two_pow (n + 3)) le_rfl
      exact (mul_le_two_pow_add le_rfl hinner).trans (hpow_le _ (by omega))
    have hs2 : 2 ^ n * bL ≤ 2 ^ K := (mul_le_two_pow_add h2n_le hbL_le).trans (hpow_le _ (by omega))
    have hs3 : 2 ^ n * (6 * n + cL + 30) ≤ 2 ^ K :=
      (mul_le_two_pow_add h2n_le (nat_le_two_pow _)).trans (hpow_le _ (by omega))
    have hle_mul := Nat.mul_le_mul_right ((n + 3) * (0 + 2 ^ n) + 10 * bL + 6 * n + cL + 30) hz_le
    have heq : 2 ^ n * ((n + 3) * (0 + 2 ^ n) + 10 * bL + 6 * n + cL + 30) =
        2 ^ n * ((n + 3) * 2 ^ n) + 10 * (2 ^ n * bL) + 2 ^ n * (6 * n + cL + 30) := by ring
    omega
  have huLoop_b : kLen * ((n + 4) * (0 + zLen) + 10 * bR + 5 * pVal + 6 * n + cR + 32) ≤ 20 * 2 ^ K := by
    have hu1 : m * ((n + 4) * 2 ^ n) ≤ 2 ^ K := by
      have hinner : (n + 4) * 2 ^ n ≤ 2 ^ (n + 4 + n) :=
        mul_le_two_pow_add (nat_le_two_pow (n + 4)) le_rfl
      exact (mul_le_two_pow_add (nat_le_two_pow m) hinner).trans (hpow_le _ (by omega))
    have hu2 : m * bR ≤ 2 ^ K := (mul_le_two_pow_add (nat_le_two_pow m) hbR_le).trans (hpow_le _ (by omega))
    have hu3 : m * (5 * pVal + 6 * n + cR + 32) ≤ 2 ^ K :=
      (mul_le_two_pow_add (nat_le_two_pow m) (nat_le_two_pow _)).trans (hpow_le _ (by omega))
    have hle_mul : kLen * ((n + 4) * (0 + zLen) + 10 * bR + 5 * pVal + 6 * n + cR + 32) ≤
        m * ((n + 4) * 2 ^ n + 10 * bR + 5 * pVal + 6 * n + cR + 32) := by
      refine Nat.mul_le_mul hk_le ?_
      have : (n + 4) * (0 + zLen) ≤ (n + 4) * 2 ^ n := Nat.mul_le_mul_left _ (by omega)
      omega
    have heq : m * ((n + 4) * 2 ^ n + 10 * bR + 5 * pVal + 6 * n + cR + 32) =
        m * ((n + 4) * 2 ^ n) + 10 * (m * bR) + m * (5 * pVal + 6 * n + cR + 32) := by ring
    omega
  have h1 := hlin_K (3 * m + 2 * n + 2 * j + 2 * pVal + 9 * n + 49) (by omega)
  have h2 := hlin_K (pL.eval n + pR.eval (n + 1) + n) (by omega)
  omega

private noncomputable abbrev QPoly : Polynomial ℕ :=
  Polynomial.C (D p pL pR + @Fintype.card ML.K ML.kFin + @Fintype.card MR.K MR.kFin + 80) +
  Polynomial.C 40 * Polynomial.X +
  Polynomial.C 8 * p.comp (Polynomial.X + 1) +
  Polynomial.C 4 * (pL.comp (Polynomial.X + 1) + pR.comp (Polynomial.X + 2))

private lemma QPoly_ge (m : ℕ) :
    D p pL pR + @Fintype.card ML.K ML.kFin + @Fintype.card MR.K MR.kFin + 80 + 40 * m +
      8 * p.eval (m + 1) + 4 * pL.eval (m + 1) + 4 * pR.eval (m + 2) ≤ (QPoly ML MR p pL pR).eval m := by
  simp only [QPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

private lemma h3_complete (L R : Lang)
    (hML : ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ 2 ^ pL.eval x.length ∧
      AcceptsIn ML eL eL' (pair x w) (2 ^ pL.eval x.length))
    (hMR : ∀ x, R x ↔ ∃ w : List Bool, w.length ≤ 2 ^ pR.eval x.length ∧
      AcceptsIn MR eR eR' (pair x w) (2 ^ pR.eval x.length))
    (y : List Bool)
    (hex : ∃ (s : Finset (List Bool)) (u : Finset ℕ),
      (∀ z ∈ s, z.length = (Nat.unpair y.length).1 ∧ L z) ∧
      (∀ k ∈ u, k ≤ s.card ∧ ∃ r, r ≤ k ∧ k ≤ r + p.eval (Nat.unpair y.length).1 ∧
        R (List.ofFn fun i : Fin ((Nat.unpair y.length).1 + 1) => r.testBit i.val)) ∧
      (Nat.unpair y.length).2 ≤ u.card) :
    ∃ W : List Bool, W.length ≤ 2 ^ (QPoly ML MR p pL pR).eval y.length ∧
      AcceptsIn (H3M ML MR eL eL' eR eR' p pL pR) (Equiv.refl Bool) (Equiv.refl Bool)
        (pair y W) (2 ^ (QPoly ML MR p pL pR).eval y.length) := by
  classical
  let d := D p pL pR
  let M := H3M ML MR eL eL' eR eR' p pL pR
  let m := y.length
  let n := (Nat.unpair m).1
  let j := (Nat.unpair m).2
  have hpair_nj : Nat.pair n j = m := Nat.pair_unpair m
  have hn_le : n ≤ m := Nat.unpair_left_le m
  have hj_le : j ≤ m := Nat.unpair_right_le m
  let pVal := p.eval n
  let bL := 2 ^ pL.eval n
  let bR := 2 ^ pR.eval (n + 1)
  have hbL_pos : 1 ≤ bL := Nat.one_le_two_pow
  have hbR_pos : 1 ≤ bR := Nat.one_le_two_pow
  rcases hex with ⟨s, u, hs, hu, hju⟩
  obtain ⟨u', hu'sub, hu'card⟩ := Finset.exists_subset_card_eq hju
  let ks := u'.sort (· ≤ ·)
  have hks_len : ks.length = j := by rw [Finset.length_sort, hu'card]
  have hks_pw : ks.Pairwise (· < ·) := finset_sort_pairwise_lt u'
  have hks_mem : ∀ k ∈ ks, k ∈ u := fun k hk => hu'sub ((Finset.mem_sort _).mp hk)
  let sIdx : Finset ℕ := s.image fromBits
  have hsIdx_card : sIdx.card = s.card := by
    apply Finset.card_image_of_injOn
    intro z1 hz1 z2 hz2 heq
    have h1 := (hs z1 hz1).1
    have h2 := (hs z2 hz2).1
    have hb1 := bits_fromBits z1
    have hb2 := bits_fromBits z2
    rw [h1] at hb1; rw [h2] at hb2
    rw [← hb1, ← hb2, heq]
  let zs := sIdx.sort (· ≤ ·)
  have hzs_len : zs.length = s.card := by rw [Finset.length_sort, hsIdx_card]
  have hzs_pw : zs.Pairwise (· < ·) := finset_sort_pairwise_lt sIdx
  have hzs_prop : ∀ z ∈ zs, z < 2 ^ n ∧ L (bits n z) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hz)
    have hxl := (hs x hx).1
    have hlt := fromBits_lt x
    have hbf := bits_fromBits x
    rw [hxl] at hlt hbf
    exact ⟨hlt, hbf.symm ▸ (hs x hx).2⟩
  have hzs_ex : ∀ z : ℕ, ∃ w : List Bool,
      (z ∈ zs → w.length ≤ bL ∧ AcceptsIn ML eL eL' (pair (bits n z) w) bL) := by
    intro z
    by_cases hz : z ∈ zs
    · have hLz := (hzs_prop z hz).2
      obtain ⟨w, hw1, hw2⟩ := (hML (bits n z)).mp hLz
      rw [bits_length] at hw1 hw2
      exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
    · exact ⟨[], fun h => (hz h).elim⟩
  let wL : ℕ → List Bool := fun z => Classical.choose (hzs_ex z)
  have hwL_spec : ∀ z ∈ zs, (wL z).length ≤ bL ∧ AcceptsIn ML eL eL' (pair (bits n z) (wL z)) bL :=
    fun z hz => Classical.choose_spec (hzs_ex z) hz
  have hks_ex : ∀ k : ℕ, ∃ rw : ℕ × List Bool,
      (k ∈ ks → rw.1 ≤ k ∧ k ≤ rw.1 + pVal ∧ rw.2.length ≤ bR ∧
        AcceptsIn MR eR eR' (pair (bits (n + 1) rw.1) rw.2) bR) := by
    intro k
    by_cases hk : k ∈ ks
    · obtain ⟨_, r, hr1, hr2, hRr⟩ := hu k (hks_mem k hk)
      obtain ⟨w, hw1, hw2⟩ := (hMR (bits (n + 1) r)).mp hRr
      rw [bits_length] at hw1 hw2
      exact ⟨(r, w), fun _ => ⟨hr1, hr2, hw1, hw2⟩⟩
    · exact ⟨(0, []), fun h => (hk h).elim⟩
  let rOf : ℕ → ℕ := fun k => (Classical.choose (hks_ex k)).1
  let wR : ℕ → List Bool := fun k => (Classical.choose (hks_ex k)).2
  have hks_spec : ∀ k ∈ ks, rOf k ≤ k ∧ k ≤ rOf k + pVal ∧ (wR k).length ≤ bR ∧
      AcceptsIn MR eR eR' (pair (bits (n + 1) (rOf k)) (wR k)) bR :=
    fun k hk => Classical.choose_spec (hks_ex k) hk
  let tailU := encUList rOf wR true 0 ks
  let tailS := encSList wL 0 zs ++ tailU
  let W := encUnary n ++ encUnary j ++ tailS
  have hsCard_le : zs.length ≤ 2 ^ n := by
    have hsub : sIdx ⊆ Finset.range (2 ^ n) := by
      intro z hz
      exact Finset.mem_range.mpr (hzs_prop z ((Finset.mem_sort _).mpr hz)).1
    rw [hzs_len, ← hsIdx_card]
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have hinit : initList M (pair y W) =
      hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .parseY0) 0) none
        (mkA (pair y W) 0 0 0 0 0 0 0 0 0) := by
    rw [initList_eq ML MR eL eL' eR eR' (h3Prog p pL pR d) (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)]
    congr 1; funext i; cases i <;> simp [mkA, nilA, Function.update]
  obtain ⟨o1, r1⟩ := eval_parseY ML MR eL eL' eR eR' p pL pR y W 0 none
  rw [Nat.zero_add] at r1
  obtain ⟨o2, r2⟩ := eval_readUnary_run ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .readN) (pcSet .readNPush) (pcSet .readJ) (pcSet .failPC) kN (by decide) rfl rfl
    o1 (mkA W m 0 0 0 0 0 0 0 0) n (encUnary j ++ tailS) (by simp [mkA, W, List.append_assoc])
  have hA2 : Function.update (Function.update (mkA W m 0 0 0 0 0 0 0 0) kInp (encUnary j ++ tailS))
      kN (List.replicate n true ++ mkA W m 0 0 0 0 0 0 0 0 kN) =
      mkA (encUnary j ++ tailS) m n 0 0 0 0 0 0 0 := by
    funext i; cases i <;> simp [mkA, Function.update]
  rw [hA2] at r2
  obtain ⟨o3, r3⟩ := eval_readUnary_run ML MR eL eL' eR eR' (h3Prog p pL pR d)
    (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
    (pcSet .readJ) (pcSet .readJPush) (pcSet .pairCopyN) (pcSet .failPC) kJ (by decide) rfl rfl
    o2 (mkA (encUnary j ++ tailS) m n 0 0 0 0 0 0 0) j tailS (by simp [mkA])
  have hA3 : Function.update (Function.update (mkA (encUnary j ++ tailS) m n 0 0 0 0 0 0 0) kInp tailS)
      kJ (List.replicate j true ++ mkA (encUnary j ++ tailS) m n 0 0 0 0 0 0 0 kJ) =
      mkA tailS m n j 0 0 0 0 0 0 := by
    funext i; cases i <;> simp [mkA, Function.update]
  rw [hA3] at r3
  rcases eval_checkPair_dichotomy ML MR eL eL' eR eR' p pL pR tailS m n j o3 with
    ⟨_, o4, r4⟩ | ⟨hne, _⟩
  · obtain ⟨o5, r5⟩ := eval_setup_params ML MR eL eL' eR eR' p pL pR tailS n j o4
    obtain ⟨remZ', curZ', o6, hsumZ, r6⟩ := eval_sLoop_complete ML MR eL eL' eR eR' p pL pR
      n j pVal bL bR hbL_pos wL tailU zs (2 ^ n) 0 0 o5
      hzs_pw (fun z hz => ⟨Nat.zero_le z, by simpa using (hzs_prop z hz).1⟩) hwL_spec
    rw [Nat.zero_add] at r6
    obtain ⟨o7, r7⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcU .uStart) (pcU .uClearRemZ) kCurZ rfl o6
      (mkA tailU 0 n j pVal bL bR remZ' curZ' zs.length)
    have hA7len : (mkA tailU 0 n j pVal bL bR remZ' curZ' zs.length kCurZ).length = curZ' := by
      simp [mkA]
    have hA7 : Function.update (mkA tailU 0 n j pVal bL bR remZ' curZ' zs.length) kCurZ [] =
        mkA tailU 0 n j pVal bL bR remZ' 0 zs.length := by
      funext i; cases i <;> simp [mkA, Function.update]
    rw [hA7] at r7
    obtain ⟨o8, r8⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcU .uClearRemZ) (pcU .uLoopFirst) kRemZ rfl o7
      (mkA tailU 0 n j pVal bL bR remZ' 0 zs.length)
    have hA8len : (mkA tailU 0 n j pVal bL bR remZ' 0 zs.length kRemZ).length = remZ' := by
      simp [mkA]
    have hA8 : Function.update (mkA tailU 0 n j pVal bL bR remZ' 0 zs.length) kRemZ [] =
        mkA tailU 0 n ks.length pVal bL bR 0 0 zs.length := by
      rw [hks_len]; funext i; cases i <;> simp [mkA, Function.update]
    rw [hA8] at r8
    obtain ⟨curK', remK', o9, hsumK, r9⟩ := eval_uLoop_complete ML MR eL eL' eR eR' p pL pR
      n pVal bL bR hbR_pos rOf wR ks true 0 zs.length o8
      hks_pw (fun k hk => ⟨Nat.zero_le k, by rw [Nat.zero_add, hzs_len]; exact (hu k (hks_mem k hk)).1⟩)
      hks_spec
    simp only [ite_true] at r9
    have r10 := eval_haltAccept ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext) (pcSet .haltPC) rfl o9
      (mkA [] 0 n 0 pVal bL bR 0 curK' remK')
    have hsumA10 : (∑ i : AuxK, (mkA [] 0 n 0 pVal bL bR 0 curK' remK' i).length) =
        n + pVal + bL + bR + curK' + remK' := by
      rw [auxK_sum]; simp [mkA]
    have htot := (((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9).trans r10)
    have hE_le : 2 ^ (d + @Fintype.card ML.K ML.kFin + @Fintype.card MR.K MR.kFin + 80 + 40 * m +
        8 * p.eval (m + 1) + 4 * pL.eval (m + 1) + 4 * pR.eval (m + 2)) ≤
        2 ^ (QPoly ML MR p pL pR).eval m :=
      Nat.pow_le_pow_right (by omega) (QPoly_ge ML MR p pL pR m)
    have hW_len : W.length ≤ 2 ^ (QPoly ML MR p pL pR).eval m := by
      have hS_len := encSList_length_le wL bL zs 0 (2 ^ n)
        hzs_pw (fun z hz => ⟨Nat.zero_le z, by simpa using (hzs_prop z hz).1⟩)
        (fun z hz => (hwL_spec z hz).1)
      have hU_len := encUList_length_le rOf wR pVal bR ks true 0 zs.length
        hks_pw (fun k hk => ⟨Nat.zero_le k, by rw [Nat.zero_add, hzs_len]; exact (hu k (hks_mem k hk)).1⟩)
        (fun k hk => ⟨(hks_spec k hk).1, (hks_spec k hk).2.1⟩)
        (fun k hk => (hks_spec k hk).2.2.1)
      have hB := h3_W_len_bound d (@Fintype.card ML.K ML.kFin) (@Fintype.card MR.K MR.kFin)
        m n j pVal bL bR zs.length ks.length p pL pR hn_le hj_le rfl rfl rfl hsCard_le (by omega)
      have hW_eq : W.length ≤ (n + 1) + (j + 1) + (2 ^ n + zs.length * (2 * bL + 3) + 1) +
          (zs.length + ks.length * (pVal + 2 * bR + 3)) := by
        simp only [W, tailS, tailU, List.length_append, encUnary_length]; omega
      exact (hW_eq.trans hB).trans hE_le
    have hsteps : ReachesIn M.step (initList M (pair y W)) (some (haltList M [true]))
        (2 ^ (QPoly ML MR p pL pR).eval m) := by
      rw [hinit]
      refine htot.mono ?_
      rw [hA7len, hA8len, hsumA10]
      have hB := h3_steps_bound d (@Fintype.card ML.K ML.kFin) (@Fintype.card MR.K MR.kFin)
        m n j pVal bL bR zs.length ks.length curZ' remZ' curK' remK' p pL pR
        hn_le hj_le rfl rfl rfl hsCard_le (by omega) hsumZ hsumK
      have hEq : (3 * m + 2) + (2 * n + 1) + (2 * j + 1) +
          (4 * (n + j) ^ 2 + 12 * (n + j) + m + 25) +
          ((d + 1) * ((p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) * (3 * n + 6) + 9) +
            p.eval n + 3 * (2 ^ pL.eval n + 2 ^ pR.eval (n + 1) + 2 ^ n) +
            3 * (pL.eval n + pR.eval (n + 1) + n) + 6 * n + 20) +
          (2 * 2 ^ n + zs.length * ((n + 3) * (0 + 2 ^ n) + 10 * bL + 6 * n +
            @Fintype.card ML.K ML.kFin + 30) + 1) +
          (curZ' + 1) + (remZ' + 1) +
          (2 * zs.length + ks.length * ((n + 4) * (0 + zs.length) + 10 * bR + 5 * pVal + 6 * n +
            @Fintype.card MR.K MR.kFin + 32) + 1) +
          (n + pVal + bL + bR + curK' + remK' + 18) =
          (3 * m + 2) + (2 * n + 1) + (2 * j + 1) +
          (4 * (n + j) ^ 2 + 12 * (n + j) + m + 25) +
          ((d + 1) * ((p.eval (n + 1) + pL.eval (n + 1) + pR.eval (n + 2)) * (3 * n + 6) + 9) +
            pVal + 3 * (bL + bR + 2 ^ n) + 3 * (pL.eval n + pR.eval (n + 1) + n) + 6 * n + 20) +
          (2 * 2 ^ n + zs.length * ((n + 3) * (0 + 2 ^ n) + 10 * bL + 6 * n +
            @Fintype.card ML.K ML.kFin + 30) + 1) +
          (curZ' + 1) + (remZ' + 1) +
          (2 * zs.length + ks.length * ((n + 4) * (0 + zs.length) + 10 * bR + 5 * pVal + 6 * n +
            @Fintype.card MR.K MR.kFin + 32) + 1) +
          (n + pVal + bL + bR + curK' + remK' + 18) := rfl
      exact (le_of_eq hEq).trans (hB.trans hE_le)
    refine ⟨W, hW_len, ?_⟩
    have hm1 : ((pair y W).map (Equiv.refl Bool).invFun : List (M.Γ M.k₀)) = pair y W := List.map_id _
    have hm2 : (([true] : List Bool).map (Equiv.refl Bool).invFun : List (M.Γ M.k₁)) = [true] := List.map_id _
    unfold AcceptsIn
    change Nonempty (TM2OutputsInTime M ((pair y W).map (Equiv.refl Bool).invFun : List (M.Γ M.k₀))
      (some (([true] : List Bool).map (Equiv.refl Bool).invFun : List (M.Γ M.k₁)))
      (2 ^ (QPoly ML MR p pL pR).eval m))
    rw [hm1, hm2]
    exact ⟨hsteps.toEvalsToInTime⟩
  · exact (hne hpair_nj).elim

private lemma h3_sound (L R : Lang)
    (hML : ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ 2 ^ pL.eval x.length ∧
      AcceptsIn ML eL eL' (pair x w) (2 ^ pL.eval x.length))
    (hMR : ∀ x, R x ↔ ∃ w : List Bool, w.length ≤ 2 ^ pR.eval x.length ∧
      AcceptsIn MR eR eR' (pair x w) (2 ^ pR.eval x.length))
    (y W : List Bool)
    (hacc_in : AcceptsIn (H3M ML MR eL eL' eR eR' p pL pR) (Equiv.refl Bool) (Equiv.refl Bool)
      (pair y W) (2 ^ (QPoly ML MR p pL pR).eval y.length)) :
    let n := (Nat.unpair y.length).1
    let j := (Nat.unpair y.length).2
    ∃ (s : Finset (List Bool)) (u : Finset ℕ),
      (∀ z ∈ s, z.length = n ∧ L z) ∧
      (∀ k ∈ u, k ≤ s.card ∧ ∃ r, r ≤ k ∧ k ≤ r + p.eval n ∧
        R (List.ofFn fun i : Fin (n + 1) => r.testBit i.val)) ∧
      j ≤ u.card := by
  classical
  let d := D p pL pR
  let M := H3M ML MR eL eL' eR eR' p pL pR
  let m := y.length
  let n := (Nat.unpair m).1
  let j := (Nat.unpair m).2
  let pVal := p.eval n
  let bL := 2 ^ pL.eval n
  let bR := 2 ^ pR.eval (n + 1)
  have hbL_pos : 1 ≤ bL := Nat.one_le_two_pow
  have hbR_pos : 1 ≤ bR := Nat.one_le_two_pow
  rcases hacc_in with ⟨hacc_in⟩
  have hacc0 : Reaches M.step
      (hcfg ML MR eL eL' eR eR' p pL pR (pcL (pcSet .parseY0) 0) none
        (mkA (pair y W) 0 0 0 0 0 0 0 0 0))
      (haltList M [true]) := by
    have hr : Reaches M.step (initList M (pair y W)) (haltList M [true]) := by
      let t := hacc_in.steps
      refine ⟨t, ?_⟩
      have hm1 : ((pair y W).map (Equiv.refl Bool).invFun : List (M.Γ M.k₀)) = pair y W := List.map_id _
      have hm2 : (([true] : List Bool).map (Equiv.refl Bool).invFun : List (M.Γ M.k₁)) = [true] := List.map_id _
      have he : (flip bind M.step)^[t]
          (some (initList M ((pair y W).map (Equiv.refl Bool).invFun : List (M.Γ M.k₀)))) =
          some (haltList M (([true] : List Bool).map (Equiv.refl Bool).invFun : List (M.Γ M.k₁))) :=
        hacc_in.evals_in_steps
      rwa [hm1, hm2] at he
    rw [initList_eq ML MR eL eL' eR eR' (h3Prog p pL pR d) (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)] at hr
    have hupd : Function.update nilA kInp (pair y W) = mkA (pair y W) 0 0 0 0 0 0 0 0 0 := by
      funext i; cases i <;> simp [mkA, nilA, Function.update]
    rwa [hupd] at hr
  obtain ⟨o1, r1⟩ := eval_parseY ML MR eL eL' eR eR' p pL pR y W 0 none
  rw [Nat.zero_add] at r1
  have hacc1 := (reaches_of_reaches (f := M.step) rfl r1.toReaches).mp hacc0
  rcases eval_readUnary_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
      (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
      (pcSet .readN) (pcSet .readNPush) (pcSet .readJ) (pcSet .failPC) kN (by decide) rfl rfl rfl
      o1 (mkA W m 0 0 0 0 0 0 0 0) with
    ⟨n', W1, o2, _, r2⟩ | ⟨o', A', hf⟩
  · have hA2 : Function.update (Function.update (mkA W m 0 0 0 0 0 0 0 0) kInp W1) kN
        (List.replicate n' true ++ mkA W m 0 0 0 0 0 0 0 0 kN) =
        mkA W1 m n' 0 0 0 0 0 0 0 := by
      funext i; cases i <;> simp [mkA, Function.update]
    rw [hA2] at r2
    have hacc2 := (reaches_of_reaches (f := M.step) rfl r2.toReaches).mp hacc1
    rcases eval_readUnary_dichotomy ML MR eL eL' eR eR' (h3Prog p pL pR d)
        (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
        (pcSet .readJ) (pcSet .readJPush) (pcSet .pairCopyN) (pcSet .failPC) kJ (by decide) rfl rfl rfl
        o2 (mkA W1 m n' 0 0 0 0 0 0 0) with
      ⟨j', W2, o3, _, r3⟩ | ⟨o', A', hf⟩
    · have hA3 : Function.update (Function.update (mkA W1 m n' 0 0 0 0 0 0 0) kInp W2) kJ
          (List.replicate j' true ++ mkA W1 m n' 0 0 0 0 0 0 0 kJ) =
          mkA W2 m n' j' 0 0 0 0 0 0 := by
        funext i; cases i <;> simp [mkA, Function.update]
      rw [hA3] at r3
      have hacc3 := (reaches_of_reaches (f := M.step) rfl r3.toReaches).mp hacc2
      rcases eval_checkPair_dichotomy ML MR eL eL' eR eR' p pL pR W2 m n' j' o3 with
        ⟨hp_eq, o4, r4⟩ | ⟨_, o', A', hf⟩
      · have hnj : n' = n ∧ j' = j := by
          have h := congrArg Nat.unpair hp_eq
          rw [Nat.unpair_pair] at h
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        rcases hnj with ⟨rfl, rfl⟩
        obtain ⟨o5, r5⟩ := eval_setup_params ML MR eL eL' eR eR' p pL pR W2 n j o4
        have hacc5 := (reaches_of_reaches (f := M.step) rfl (r4.trans r5).toReaches).mp hacc3
        obtain ⟨zs, tail, o6, remZ', curZ', hzs_pw, hzs_rng, hzs_acc, hacc6⟩ :=
          eval_sLoop_sound ML MR eL eL' eR eR' p pL pR n j pVal bL bR hbL_pos W2 (2 ^ n) 0 0 o5 hacc5
        rw [Nat.zero_add] at hacc6
        obtain ⟨o7, r7⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcU .uStart) (pcU .uClearRemZ) kCurZ rfl o6
          (mkA tail 0 n j pVal bL bR remZ' curZ' zs.length)
        have hA7 : Function.update (mkA tail 0 n j pVal bL bR remZ' curZ' zs.length) kCurZ [] =
            mkA tail 0 n j pVal bL bR remZ' 0 zs.length := by
          funext i; cases i <;> simp [mkA, Function.update]
        rw [hA7] at r7
        obtain ⟨o8, r8⟩ := eval_clear ML MR eL eL' eR eR' (h3Prog p pL pR d)
          (pcSet .parseY0) (pcS .sAfterL) (pcU .uLoopNext)
          (pcU .uClearRemZ) (pcU .uLoopFirst) kRemZ rfl o7
          (mkA tail 0 n j pVal bL bR remZ' 0 zs.length)
        have hA8 : Function.update (mkA tail 0 n j pVal bL bR remZ' 0 zs.length) kRemZ [] =
            mkA tail 0 n j pVal bL bR 0 0 zs.length := by
          funext i; cases i <;> simp [mkA, Function.update]
        rw [hA8] at r8
        have hacc8 := (reaches_of_reaches (f := M.step) rfl (r7.trans r8).toReaches).mp hacc6
        obtain ⟨ks, hks_len, hks_pw, hks_rng, hks_acc⟩ :=
          eval_uLoop_sound ML MR eL eL' eR eR' p pL pR n pVal bL bR hbR_pos j true tail 0 zs.length o8 hacc8
        let s : Finset (List Bool) := (zs.map (bits n)).toFinset
        let u : Finset ℕ := ks.toFinset
        have hzs_nd : (zs.map (bits n)).Nodup := by
          rw [List.nodup_map_iff_inj_on (List.nodup_iff_pairwise_ne.mpr (hzs_pw.imp fun h => ne_of_lt h))]
          intro a ha b hb heq
          exact bits_inj (by simpa using (hzs_rng a ha).2) (by simpa using (hzs_rng b hb).2) heq
        have hs_card : s.card = zs.length := by simp [s, List.toFinset_card_of_nodup hzs_nd]
        have hks_nd : ks.Nodup := List.nodup_iff_pairwise_ne.mpr (hks_pw.imp fun h => ne_of_lt h)
        have hu_card : u.card = j := by rw [← hks_len]; exact List.toFinset_card_of_nodup hks_nd
        refine ⟨s, u, ?_, ?_, by rw [hu_card]⟩
        · intro x hx
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
          obtain ⟨w, hw1, hw2⟩ := hzs_acc z hz
          refine ⟨bits_length n z, ?_⟩
          rw [hML, bits_length]
          exact ⟨w, hw1, hw2⟩
        · intro k hk
          have hk' : k ∈ ks := List.mem_toFinset.mp hk
          obtain ⟨r, w, hr1, hr2, hw1, hw2⟩ := hks_acc k hk'
          refine ⟨by rw [hs_card]; simpa using (hks_rng k hk').2, r, hr1, hr2, ?_⟩
          change R (bits (n + 1) r)
          rw [hMR, bits_length]
          exact ⟨w, hw1, hw2⟩
      · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc3 hf).elim
    · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc2 hf).elim
  · exact (h3_fail_contradiction ML MR eL eL' eR eR' p pL pR hacc1 hf).elim

end H3Proof

end OMA.P_nexp_vs_conexp_R1_H3

theorem OMA.solution : OMA.R_nexp_vs_conexp_R1.H3 := by
  intro L R p hL hR
  rcases hL with ⟨ML, eL, eL', pL, hML_fin, hML⟩
  rcases hR with ⟨MR, eR, eR', pR, hMR_fin, hMR⟩
  refine ⟨OMA.P_nexp_vs_conexp_R1_H3.H3M ML MR eL eL' eR eR' p pL pR,
    Equiv.refl Bool, Equiv.refl Bool,
    OMA.P_nexp_vs_conexp_R1_H3.QPoly ML MR p pL pR, ?_, ?_⟩
  · intro k
    rcases k with k | k | i
    · exact hML_fin k
    · exact hMR_fin k
    · exact inferInstanceAs (Finite Bool)
  · intro y
    constructor
    · exact OMA.P_nexp_vs_conexp_R1_H3.h3_complete ML MR eL eL' eR eR' p pL pR L R hML hMR y
    · rintro ⟨W, _, hacc⟩
      exact OMA.P_nexp_vs_conexp_R1_H3.h3_sound ML MR eL eL' eR eR' p pL pR L R hML hMR y W hacc
