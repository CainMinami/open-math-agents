-- Credit: @CainMinami
import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R3
import Mathlib

/- Proof of `Erdos78.erdos_78.variants.li_strongly_explicit.R3.H2` via an explicit `FinTM2` preprocessor. -/

namespace Erdos78R3H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

/- ### 1. Pure bit-level lemmas for `encodeNat`, `padTrunc`, `cmpLsb`, and `BitstringEncoding` -/

private theorem encodePosNum_eq_cons (p : PosNum) :
    encodePosNum p = (p : ℕ).testBit 0 :: encodeNat ((p : ℕ) / 2) := by
  cases p with
  | one => rfl
  | bit0 q =>
    have hcast : ((PosNum.bit0 q : PosNum) : ℕ) = (q : ℕ) + (q : ℕ) := PosNum.cast_bit0 q
    rw [hcast]
    have hdiv : ((q : ℕ) + (q : ℕ)) / 2 = (q : ℕ) := by omega
    have hmod : ((q : ℕ) + (q : ℕ)) % 2 = 0 := by omega
    rw [hdiv, Nat.testBit_zero, hmod]
    simp [encodePosNum, encodeNat, encodeNum]
  | bit1 q =>
    have hcast : ((PosNum.bit1 q : PosNum) : ℕ) = (q : ℕ) + (q : ℕ) + 1 := PosNum.cast_bit1 q
    rw [hcast]
    have hdiv : ((q : ℕ) + (q : ℕ) + 1) / 2 = (q : ℕ) := by omega
    have hmod : ((q : ℕ) + (q : ℕ) + 1) % 2 = 1 := by omega
    rw [hdiv, Nat.testBit_zero, hmod]
    simp [encodePosNum, encodeNat, encodeNum]

private theorem encodeNat_zero : encodeNat 0 = [] := rfl

private theorem encodeNat_ne_zero {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = n.testBit 0 :: encodeNat (n / 2) := by
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases h : (n : Num) with
  | zero =>
    rw [h] at hcast
    exact False.elim (hn hcast.symm)
  | pos p =>
    rw [h] at hcast
    have hp : (p : ℕ) = n := by simpa [Num.cast_pos] using hcast
    change encodeNum (n : Num) = _
    rw [h, encodeNum, encodePosNum_eq_cons, hp]

private theorem length_encodeNat_pos {n : ℕ} (hn : 0 < n) :
    (encodeNat n).length = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [encodeNat_ne_zero hn.ne', List.length_cons]
    by_cases h2 : n < 2
    · have h1 : n = 1 := by omega
      subst h1
      simp [encodeNat_zero]
    · have hge : 2 ≤ n := by omega
      have hdpos : 0 < n / 2 := by omega
      have hdlt : n / 2 < n := by omega
      rw [ih (n / 2) hdlt hdpos]
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by omega) hge
      omega

private def widthList (l : List Bool) : List Bool :=
  if l.isEmpty then [false] else l

private theorem length_widthList_encodeNat (n : ℕ) :
    (widthList (encodeNat n).reverse).length = Nat.log 2 n + 1 := by
  by_cases hn : n = 0
  · subst hn
    simp [widthList, encodeNat_zero]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : (encodeNat n).reverse.isEmpty = false := by
      rw [encodeNat_ne_zero hn]
      simp
    simp [widthList, hne, length_encodeNat_pos hpos]

private def padTrunc : ℕ → List Bool → List Bool
  | 0, _ => []
  | w + 1, [] => false :: padTrunc w []
  | w + 1, b :: bs => b :: padTrunc w bs

private theorem padTrunc_succ (w : ℕ) (l : List Bool) :
    padTrunc (w + 1) l = l.head?.getD false :: padTrunc w l.tail := by
  cases l <;> rfl

private theorem padTrunc_encodeNat (w x : ℕ) :
    padTrunc w (encodeNat x) =
      List.ofFn (fun i : Fin w => (BitVec.ofNat w x).getLsbD i.val) := by
  induction w generalizing x with
  | zero => simp [padTrunc]
  | succ w ih =>
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    have hhead : (BitVec.ofNat (w + 1) x).getLsbD 0 = x.testBit 0 := by
      rw [BitVec.getLsbD_ofNat]
      simp
    have htail :
        (fun i : Fin w => (BitVec.ofNat (w + 1) x).getLsbD (i.val + 1)) =
        (fun i : Fin w => (BitVec.ofNat w (x / 2)).getLsbD i.val) := by
      funext i
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
      have hi : i.val < w := i.isLt
      have hi1 : i.val + 1 < w + 1 := by omega
      simp [hi, hi1, Nat.testBit_succ]
    rw [hhead, htail, ← ih (x / 2)]
    by_cases hx : x = 0
    · subst hx
      simp [encodeNat_zero, padTrunc]
    · rw [encodeNat_ne_zero hx, padTrunc]

private def cmpLsb : List Bool → List Bool → Bool → Bool
  | [], [], acc => acc
  | [], _ :: _, _ => true
  | _ :: _, [], _ => false
  | a :: as, b :: bs, acc => cmpLsb as bs (if a == b then acc else b)

private theorem cmpLsb_encodeNat (x y : ℕ) (acc : Bool) :
    cmpLsb (encodeNat x) (encodeNat y) acc =
      if x < y then true else if x = y then acc else false := by
  induction x using Nat.strong_induction_on generalizing y acc with
  | h x ih =>
    by_cases hx : x = 0
    · subst hx
      by_cases hy : y = 0
      · subst hy
        simp [encodeNat_zero, cmpLsb]
      · rw [encodeNat_zero, encodeNat_ne_zero hy, cmpLsb]
        have : 0 < y := Nat.pos_of_ne_zero hy
        simp [this]
    · by_cases hy : y = 0
      · subst hy
        rw [encodeNat_ne_zero hx, encodeNat_zero, cmpLsb]
        simp [hx]
      · rw [encodeNat_ne_zero hx, encodeNat_ne_zero hy, cmpLsb]
        have hxlt : x / 2 < x := by omega
        rw [ih (x / 2) hxlt (y / 2)]
        rw [Nat.testBit_zero, Nat.testBit_zero]
        by_cases hxm : x % 2 = 1 <;> by_cases hym : y % 2 = 1 <;>
          simp only [hxm, hym, decide_true, decide_false, beq_self_eq_true, ite_true,
            Bool.false_eq_true, Bool.true_eq_false, beq_iff_eq, ite_false]
        · by_cases h1 : x / 2 < y / 2
          · have : x < y := by omega
            simp [h1, this]
          · by_cases h2 : x / 2 = y / 2
            · have : x = y := by omega
              simp [this]
            · have hlt : ¬ x < y := by omega
              have heq : x ≠ y := by omega
              simp [h1, h2, hlt, heq]
        · by_cases h1 : x / 2 < y / 2
          · have : x < y := by omega
            simp [h1, this]
          · by_cases h2 : x / 2 = y / 2
            · have hlt : ¬ x < y := by omega
              have heq : x ≠ y := by omega
              simp [h2, hlt, heq]
            · have hlt : ¬ x < y := by omega
              have heq : x ≠ y := by omega
              simp [h1, h2, hlt, heq]
        · by_cases h1 : x / 2 < y / 2
          · have : x < y := by omega
            simp [h1, this]
          · by_cases h2 : x / 2 = y / 2
            · have : x < y := by omega
              simp [h2, this]
            · have hlt : ¬ x < y := by omega
              have heq : x ≠ y := by omega
              simp [h1, h2, hlt, heq]
        · by_cases h1 : x / 2 < y / 2
          · have : x < y := by omega
            simp [h1, this]
          · by_cases h2 : x / 2 = y / 2
            · have : x = y := by omega
              simp [this]
            · have hlt : ¬ x < y := by omega
              have heq : x ≠ y := by omega
              simp [h1, h2, hlt, heq]

private def encodeBoolList : List Bool → List Bool
  | [] => []
  | b :: bs => true :: b :: false :: encodeBoolList bs

private theorem encodeBoolList_append (l r : List Bool) :
    encodeBoolList (l ++ r) = encodeBoolList l ++ encodeBoolList r := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encodeBoolList, ih]

private theorem bitEncode_listBool (l : List Bool) :
    bitEncode l = encodeBoolList l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change delimit [b] ++ bitEncode l = true :: b :: false :: encodeBoolList l
    rw [ih]
    rfl

private def delimitBody : List Bool → List Bool
  | [] => []
  | b :: bs => true :: true :: true :: b :: true :: false :: delimitBody bs

private theorem delimitBody_append (l r : List Bool) :
    delimitBody (l ++ r) = delimitBody l ++ delimitBody r := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimitBody, ih]

private theorem delimit_encodeBoolList (l : List Bool) :
    delimit (encodeBoolList l) = delimitBody l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp [encodeBoolList, delimit, delimitBody, ih]

private theorem bitEncode_pairListBool (l₁ l₂ : List Bool) :
    bitEncode (l₁, l₂) = delimitBody l₁ ++ false :: encodeBoolList l₂ := by
  change delimit (bitEncode l₁) ++ bitEncode l₂ = delimitBody l₁ ++ false :: encodeBoolList l₂
  rw [bitEncode_listBool, bitEncode_listBool, delimit_encodeBoolList]
  simp [List.append_assoc]

private theorem length_encodeBoolList (l : List Bool) :
    (encodeBoolList l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encodeBoolList, ih]; omega

private theorem length_delimitBody (l : List Bool) :
    (delimitBody l).length = 6 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimitBody, ih]; omega

private theorem length_padTrunc (w : ℕ) (l : List Bool) :
    (padTrunc w l).length = w := by
  induction w generalizing l with
  | zero => rfl
  | succ w ih => cases l <;> simp [padTrunc, ih]

private theorem bitEncode_tripleNat (n x y : ℕ) :
    bitEncode (n, x, y) = delimit (encodeNat n) ++ delimit (encodeNat x) ++ encodeNat y := by
  change delimit (encodeNat n) ++ (delimit (encodeNat x) ++ encodeNat y) = _
  rw [List.append_assoc]

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/- ### 2. Combined TM2 definition -/

private inductive ExtraK
  | inp
  | sN
  | sX
  | sX2
  | sY
  | sY2
  | sRX
  | sRY
  deriving DecidableEq

private instance : Fintype ExtraK :=
  ⟨{.inp, .sN, .sX, .sX2, .sY, .sY2, .sRX, .sRY}, fun x => by cases x <;> decide⟩

private inductive PreLabel
  | parseN
  | fixN
  | parseX
  | copyRevX
  | revY
  | copyRevY
  | cmpLoop
  | drainYTrue
  | drainAllFalse
  | padLoop
  | drainXY2
  | emitY
  | emitX
  deriving DecidableEq

private instance : Fintype PreLabel :=
  ⟨{.parseN, .fixN, .parseX, .copyRevX, .revY, .copyRevY, .cmpLoop,
    .drainYTrue, .drainAllFalse, .padLoop, .drainXY2, .emitY, .emitX},
   fun x => by cases x <;> decide⟩

private structure PreState where
  lt : Bool
  ox : Option Bool
  oy : Option Bool
  flag : Bool
  deriving DecidableEq

private def PreState.equiv : PreState ≃ Bool × Option Bool × Option Bool × Bool where
  toFun s := (s.lt, s.ox, s.oy, s.flag)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

private instance : Fintype PreState := Fintype.ofEquiv _ PreState.equiv.symm

private def preInit : PreState := ⟨false, none, none, false⟩

private def getPre {σ : Type} : PreState ⊕ σ → PreState
  | Sum.inl p => p
  | Sum.inr _ => preInit

private def getR (M : FinTM2) : PreState ⊕ M.σ → M.σ
  | Sum.inl _ => M.initialState
  | Sum.inr v => v

private abbrev CombinedΓ (M : FinTM2) : ExtraK ⊕ M.K → Type
  | Sum.inl _ => Bool
  | Sum.inr k => M.Γ k

private def liftStmt (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ →
    TM2.Stmt (CombinedΓ M) (PreLabel ⊕ M.Λ) (PreState ⊕ M.σ)
  | .push k f q => .push (Sum.inr k) (fun s => f (getR M s)) (liftStmt M q)
  | .peek k f q => .peek (Sum.inr k) (fun s o => Sum.inr (f (getR M s) o)) (liftStmt M q)
  | .pop k f q => .pop (Sum.inr k) (fun s o => Sum.inr (f (getR M s) o)) (liftStmt M q)
  | .load a q => .load (fun s => Sum.inr (a (getR M s))) (liftStmt M q)
  | .branch f q₁ q₂ => .branch (fun s => f (getR M s)) (liftStmt M q₁) (liftStmt M q₂)
  | .goto f => .goto (fun s => Sum.inr (f (getR M s)))
  | .halt => .halt

private def preStmt (M : TM2ComputableAux Bool Bool) :
    PreLabel → TM2.Stmt (CombinedΓ M.tm) (PreLabel ⊕ M.tm.Λ) (PreState ⊕ M.tm.σ)
  | .parseN =>
      .pop (Sum.inl .inp) (fun s o => Sum.inl { getPre s with flag := o == some true }) <|
      .branch (fun s => (getPre s).flag)
        (.pop (Sum.inl .inp) (fun s o => Sum.inl { getPre s with ox := o }) <|
         .push (Sum.inl .sN) (fun s => (getPre s).ox.getD false) <|
         .goto fun _ => Sum.inl .parseN)
        (.goto fun _ => Sum.inl .fixN)
  | .fixN =>
      .peek (Sum.inl .sN) (fun s o => Sum.inl { getPre s with flag := o.isNone }) <|
      .branch (fun s => (getPre s).flag)
        (.push (Sum.inl .sN) (fun _ => false) <| .goto fun _ => Sum.inl .parseX)
        (.goto fun _ => Sum.inl .parseX)
  | .parseX =>
      .pop (Sum.inl .inp) (fun s o => Sum.inl { getPre s with flag := o == some true }) <|
      .branch (fun s => (getPre s).flag)
        (.pop (Sum.inl .inp) (fun s o => Sum.inl { getPre s with ox := o }) <|
         .push (Sum.inl .sRX) (fun s => (getPre s).ox.getD false) <|
         .goto fun _ => Sum.inl .parseX)
        (.goto fun _ => Sum.inl .copyRevX)
  | .copyRevX =>
      .pop (Sum.inl .sRX) (fun s o => Sum.inl { getPre s with ox := o }) <|
      .branch (fun s => (getPre s).ox.isSome)
        (.push (Sum.inl .sX) (fun s => (getPre s).ox.getD false) <|
         .push (Sum.inl .sX2) (fun s => (getPre s).ox.getD false) <|
         .goto fun _ => Sum.inl .copyRevX)
        (.goto fun _ => Sum.inl .revY)
  | .revY =>
      .pop (Sum.inl .inp) (fun s o => Sum.inl { getPre s with ox := o }) <|
      .branch (fun s => (getPre s).ox.isSome)
        (.push (Sum.inl .sRY) (fun s => (getPre s).ox.getD false) <|
         .goto fun _ => Sum.inl .revY)
        (.goto fun _ => Sum.inl .copyRevY)
  | .copyRevY =>
      .pop (Sum.inl .sRY) (fun s o => Sum.inl { getPre s with ox := o }) <|
      .branch (fun s => (getPre s).ox.isSome)
        (.push (Sum.inl .sY) (fun s => (getPre s).ox.getD false) <|
         .push (Sum.inl .sY2) (fun s => (getPre s).ox.getD false) <|
         .goto fun _ => Sum.inl .copyRevY)
        (.load (fun s => Sum.inl { getPre s with lt := false }) <|
         .goto fun _ => Sum.inl .cmpLoop)
  | .cmpLoop =>
      .pop (Sum.inl .sX) (fun s o => Sum.inl { getPre s with ox := o }) <|
      .pop (Sum.inl .sY) (fun s o => Sum.inl { getPre s with oy := o }) <|
      .branch (fun s => (getPre s).ox.isSome)
        (.branch (fun s => (getPre s).oy.isSome)
          (.load (fun s =>
            let p := getPre s
            Sum.inl { p with lt := if p.ox == p.oy then p.lt else p.oy.getD false }) <|
           .goto fun _ => Sum.inl .cmpLoop)
          (.goto fun _ => Sum.inl .drainAllFalse))
        (.branch (fun s => (getPre s).oy.isSome)
          (.goto fun _ => Sum.inl .drainYTrue)
          (.branch (fun s => (getPre s).lt)
            (.goto fun _ => Sum.inl .padLoop)
            (.goto fun _ => Sum.inl .drainAllFalse)))
  | .drainYTrue =>
      .pop (Sum.inl .sY) (fun s o => Sum.inl { getPre s with oy := o }) <|
      .branch (fun s => (getPre s).oy.isSome)
        (.goto fun _ => Sum.inl .drainYTrue)
        (.goto fun _ => Sum.inl .padLoop)
  | .drainAllFalse =>
      .load (fun s => Sum.inl { getPre s with flag := false }) <|
      .pop (Sum.inl .sX) (fun s o => Sum.inl { getPre s with flag := (getPre s).flag || o.isSome }) <|
      .pop (Sum.inl .sY) (fun s o => Sum.inl { getPre s with flag := (getPre s).flag || o.isSome }) <|
      .pop (Sum.inl .sN) (fun s o => Sum.inl { getPre s with flag := (getPre s).flag || o.isSome }) <|
      .pop (Sum.inl .sX2) (fun s o => Sum.inl { getPre s with flag := (getPre s).flag || o.isSome }) <|
      .pop (Sum.inl .sY2) (fun s o => Sum.inl { getPre s with flag := (getPre s).flag || o.isSome }) <|
      .branch (fun s => (getPre s).flag)
        (.goto fun _ => Sum.inl .drainAllFalse)
        (.push (Sum.inr M.tm.k₁) (fun _ => M.outputAlphabet.invFun false) <|
         .load (fun _ => Sum.inr M.tm.initialState) <|
         .halt)
  | .padLoop =>
      .pop (Sum.inl .sN) (fun s o => Sum.inl { getPre s with flag := o.isSome }) <|
      .branch (fun s => (getPre s).flag)
        (.pop (Sum.inl .sX2) (fun s o => Sum.inl { getPre s with ox := o }) <|
         .pop (Sum.inl .sY2) (fun s o => Sum.inl { getPre s with oy := o }) <|
         .push (Sum.inl .sRX) (fun s => (getPre s).ox.getD false) <|
         .push (Sum.inl .sRY) (fun s => (getPre s).oy.getD false) <|
         .goto fun _ => Sum.inl .padLoop)
        (.goto fun _ => Sum.inl .drainXY2)
  | .drainXY2 =>
      .load (fun s => Sum.inl { getPre s with flag := false }) <|
      .pop (Sum.inl .sX2) (fun s o => Sum.inl { getPre s with flag := (getPre s).flag || o.isSome }) <|
      .pop (Sum.inl .sY2) (fun s o => Sum.inl { getPre s with flag := (getPre s).flag || o.isSome }) <|
      .branch (fun s => (getPre s).flag)
        (.goto fun _ => Sum.inl .drainXY2)
        (.goto fun _ => Sum.inl .emitY)
  | .emitY =>
      .pop (Sum.inl .sRY) (fun s o => Sum.inl { getPre s with ox := o }) <|
      .branch (fun s => (getPre s).ox.isSome)
        (.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun false) <|
         .push (Sum.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun ((getPre s).ox.getD false)) <|
         .push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun true) <|
         .goto fun _ => Sum.inl .emitY)
        (.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun false) <|
         .goto fun _ => Sum.inl .emitX)
  | .emitX =>
      .pop (Sum.inl .sRX) (fun s o => Sum.inl { getPre s with ox := o }) <|
      .branch (fun s => (getPre s).ox.isSome)
        (.push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun false) <|
         .push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun true) <|
         .push (Sum.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun ((getPre s).ox.getD false)) <|
         .push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun true) <|
         .push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun true) <|
         .push (Sum.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun true) <|
         .goto fun _ => Sum.inl .emitX)
        (.load (fun _ => Sum.inr M.tm.initialState) <|
         .goto fun _ => Sum.inr M.tm.main)

private def combinedTM (M : TM2ComputableAux Bool Bool) : FinTM2 :=
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  { K := ExtraK ⊕ M.tm.K
    k₀ := Sum.inl .inp
    k₁ := Sum.inr M.tm.k₁
    Γ := CombinedΓ M.tm
    Λ := PreLabel ⊕ M.tm.Λ
    main := Sum.inl .parseN
    σ := PreState ⊕ M.tm.σ
    initialState := Sum.inr M.tm.initialState
    m := fun
      | Sum.inl l => preStmt M l
      | Sum.inr l => liftStmt M.tm (M.tm.m l) }

/- ### 3. Clean stack representation & simulation helpers -/

private def mkStk (M : FinTM2)
    (inp sN sX sX2 sY sY2 sRX sRY : List Bool)
    (r : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : ExtraK ⊕ M.K, List (CombinedΓ M k)
  | Sum.inl .inp => inp
  | Sum.inl .sN => sN
  | Sum.inl .sX => sX
  | Sum.inl .sX2 => sX2
  | Sum.inl .sY => sY
  | Sum.inl .sY2 => sY2
  | Sum.inl .sRX => sRX
  | Sum.inl .sRY => sRY
  | Sum.inr k => r k

private def emptyR (M : FinTM2) : ∀ k : M.K, List (M.Γ k) := fun _ => []

private def singleR (M : FinTM2) (k₀ : M.K) (s : List (M.Γ k₀)) : ∀ k : M.K, List (M.Γ k) :=
  fun k => @dite (List (M.Γ k)) (k = k₀) (M.kDecidableEq k k₀) (fun h => by rw [h]; exact s) (fun _ => [])

section MkStkLemmas
variable (M : FinTM2)

private theorem update_mkStk_inp {inst : DecidableEq (ExtraK ⊕ M.K)} (inp sN sX sX2 sY sY2 sRX sRY v r) :
    Function.update (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inl .inp) v =
      mkStk M v sN sX sX2 sY sY2 sRX sRY r := by
  funext k; rcases k with e | k
  · cases e <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private theorem update_mkStk_sN {inst : DecidableEq (ExtraK ⊕ M.K)} (inp sN sX sX2 sY sY2 sRX sRY v r) :
    Function.update (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inl .sN) v =
      mkStk M inp v sX sX2 sY sY2 sRX sRY r := by
  funext k; rcases k with e | k
  · cases e <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private theorem update_mkStk_sX {inst : DecidableEq (ExtraK ⊕ M.K)} (inp sN sX sX2 sY sY2 sRX sRY v r) :
    Function.update (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inl .sX) v =
      mkStk M inp sN v sX2 sY sY2 sRX sRY r := by
  funext k; rcases k with e | k
  · cases e <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private theorem update_mkStk_sX2 {inst : DecidableEq (ExtraK ⊕ M.K)} (inp sN sX sX2 sY sY2 sRX sRY v r) :
    Function.update (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inl .sX2) v =
      mkStk M inp sN sX v sY sY2 sRX sRY r := by
  funext k; rcases k with e | k
  · cases e <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private theorem update_mkStk_sY {inst : DecidableEq (ExtraK ⊕ M.K)} (inp sN sX sX2 sY sY2 sRX sRY v r) :
    Function.update (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inl .sY) v =
      mkStk M inp sN sX sX2 v sY2 sRX sRY r := by
  funext k; rcases k with e | k
  · cases e <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private theorem update_mkStk_sY2 {inst : DecidableEq (ExtraK ⊕ M.K)} (inp sN sX sX2 sY sY2 sRX sRY v r) :
    Function.update (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inl .sY2) v =
      mkStk M inp sN sX sX2 sY v sRX sRY r := by
  funext k; rcases k with e | k
  · cases e <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private theorem update_mkStk_sRX {inst : DecidableEq (ExtraK ⊕ M.K)} (inp sN sX sX2 sY sY2 sRX sRY v r) :
    Function.update (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inl .sRX) v =
      mkStk M inp sN sX sX2 sY sY2 v sRY r := by
  funext k; rcases k with e | k
  · cases e <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private theorem update_mkStk_sRY {inst : DecidableEq (ExtraK ⊕ M.K)} (inp sN sX sX2 sY sY2 sRX sRY v r) :
    Function.update (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inl .sRY) v =
      mkStk M inp sN sX sX2 sY sY2 sRX v r := by
  funext k; rcases k with e | k
  · cases e <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private theorem update_mkStk_inr {inst : DecidableEq (ExtraK ⊕ M.K)}
    (inp sN sX sX2 sY sY2 sRX sRY r) (k : M.K) (v : List (M.Γ k)) :
    @Function.update (ExtraK ⊕ M.K) (fun k => List (CombinedΓ M k)) inst
      (mkStk M inp sN sX sX2 sY sY2 sRX sRY r) (Sum.inr k) v =
      mkStk M inp sN sX sX2 sY sY2 sRX sRY
        (@Function.update M.K (fun k => List (M.Γ k)) M.kDecidableEq r k v) := by
  let _ : DecidableEq M.K := M.kDecidableEq
  funext k'
  rcases k' with e | k'
  · cases e <;> simp [Function.update, mkStk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mkStk]
    · have hne : (Sum.inr k' : ExtraK ⊕ M.K) ≠ Sum.inr k := fun hh => h (Sum.inr.inj hh)
      simp [Function.update, h, hne, mkStk]

private theorem singleR_nil (k₀ : M.K) : singleR M k₀ [] = emptyR M := by
  funext k
  unfold singleR emptyR
  split_ifs with h
  · subst h; rfl
  · rfl

private theorem singleR_self (k₀ : M.K) (s : List (M.Γ k₀)) :
    singleR M k₀ s k₀ = s := by
  unfold singleR
  simp

private theorem update_singleR {inst : DecidableEq M.K} (k₀ : M.K) (s s' : List (M.Γ k₀)) :
    @Function.update M.K (fun k => List (M.Γ k)) inst (singleR M k₀ s) k₀ s' = singleR M k₀ s' := by
  funext k
  by_cases h : k = k₀
  · subst h
    simp [Function.update, singleR]
  · simp [Function.update, h, singleR]

end MkStkLemmas

private def evals_step {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    (h : f a = b) : EvalsToInTime f a b 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_refl 1⟩

private def evals_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def mkCfg (M : TM2ComputableAux Bool Bool)
    (l : Option (PreLabel ⊕ M.tm.Λ)) (v : PreState ⊕ M.tm.σ)
    (inp sN sX sX2 sY sY2 sRX sRY : List Bool)
    (r : ∀ k : M.tm.K, List (M.tm.Γ k)) : (combinedTM M).Cfg :=
  ⟨l, v, mkStk M.tm inp sN sX sX2 sY sY2 sRX sRY r⟩

/- ### 4. Embedded simulation of `M.tm` -/

private def liftCfg (M : TM2ComputableAux Bool Bool) (c : M.tm.Cfg) : (combinedTM M).Cfg :=
  mkCfg M (c.l.map Sum.inr) (Sum.inr c.var) [] [] [] [] [] [] [] [] c.stk

private theorem stepAux_liftStmt (M : TM2ComputableAux Bool Bool)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    letI : DecidableEq (combinedTM M).K := (combinedTM M).kDecidableEq
    letI : DecidableEq M.tm.K := M.tm.kDecidableEq
    TM2.stepAux (liftStmt M.tm q) (Sum.inr v) (mkStk M.tm [] [] [] [] [] [] [] [] S) =
      liftCfg M (TM2.stepAux q v S) := by
  let _ : DecidableEq (combinedTM M).K := (combinedTM M).kDecidableEq
  let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, getR, mkStk]
    rw [update_mkStk_inr]
    exact ih v _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, getR, mkStk]
    exact ih _ S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, getR, mkStk]
    rw [update_mkStk_inr]
    exact ih _ _
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux, getR]
    exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, getR]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    rfl
  | halt =>
    rfl

private theorem step_liftCfg (M : TM2ComputableAux Bool Bool) (c : M.tm.Cfg) :
    (combinedTM M).step (liftCfg M c) = (M.tm.step c).map (liftCfg M) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l₀ =>
    simp only [FinTM2.step, TM2.step, liftCfg, mkCfg, Option.map_some]
    exact congrArg some (stepAux_liftStmt M (M.tm.m l₀) v S)

private theorem iterate_step_liftCfg (M : TM2ComputableAux Bool Bool) (k : ℕ) (c : M.tm.Cfg) :
    (flip bind (combinedTM M).step)^[k] (some (liftCfg M c)) =
      ((flip bind M.tm.step)^[k] (some c)).map (liftCfg M) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hL : flip bind (combinedTM M).step (some (liftCfg M c)) = (combinedTM M).step (liftCfg M c) := rfl
    have hR : flip bind M.tm.step (some c) = M.tm.step c := rfl
    rw [hL, hR, step_liftCfg]
    cases hc : M.tm.step c with
    | none =>
      simp only [Option.map_none]
      clear ih hc hL hR
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have h1 : flip bind (combinedTM M).step none = none := rfl
        have h2 : flip bind M.tm.step none = none := rfl
        rw [h1, h2]
        exact ihk
    | some c' =>
      simpa [Option.map_some] using ih c'

private def evals_lift (M : TM2ComputableAux Bool Bool) {c c' : M.tm.Cfg} {m : ℕ}
    (h : EvalsToInTime M.tm.step c (some c') m) :
    EvalsToInTime (combinedTM M).step (liftCfg M c) (some (liftCfg M c')) m where
  steps := h.steps
  evals_in_steps := by
    rw [iterate_step_liftCfg, h.evals_in_steps]
    rfl
  steps_le_m := h.steps_le_m

/- ### 5. Stage-by-stage verification of the preprocessor -/

section Stages
variable (M : TM2ComputableAux Bool Bool)

private theorem opt_false_beq_true : ((some false : Option Bool) == some true) = false := rfl

private theorem step_combined_inl (l : PreLabel) (v : PreState ⊕ M.tm.σ)
    (inp sN sX sX2 sY sY2 sRX sRY : List Bool) (r : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    (combinedTM M).step (mkCfg M (some (Sum.inl l)) v inp sN sX sX2 sY sY2 sRX sRY r) =
      some (@TM2.stepAux (ExtraK ⊕ M.tm.K) (CombinedΓ M.tm) (PreLabel ⊕ M.tm.Λ) (PreState ⊕ M.tm.σ)
        (@instDecidableEqSum _ _ inferInstance M.tm.kDecidableEq) (preStmt M l) v
        (mkStk M.tm inp sN sX sX2 sY sY2 sRX sRY r)) := rfl

private theorem step_parseN_cons (b : Bool) (l rest acc : List Bool) (v : PreState ⊕ M.tm.σ) :
    (combinedTM M).step
      (mkCfg M (some (Sum.inl .parseN)) v (delimit (b :: l) ++ rest) acc [] [] [] [] [] [] (emptyR M.tm)) =
    some (mkCfg M (some (Sum.inl .parseN))
      (Sum.inl { { getPre v with flag := true } with ox := some b })
      (delimit l ++ rest) (b :: acc) [] [] [] [] [] [] (emptyR M.tm)) := by
  rw [step_combined_inl]; simp only [preStmt, mkCfg, delimit, List.cons_append,
    TM2.stepAux, mkStk, List.head?_cons, List.tail_cons, update_mkStk_inp, update_mkStk_sN,
    getPre, beq_self_eq_true, cond_true, Option.getD_some]; rfl

private theorem step_parseN_nil (rest acc : List Bool) (v : PreState ⊕ M.tm.σ) :
    (combinedTM M).step
      (mkCfg M (some (Sum.inl .parseN)) v (delimit [] ++ rest) acc [] [] [] [] [] [] (emptyR M.tm)) =
    some (mkCfg M (some (Sum.inl .fixN))
      (Sum.inl { getPre v with flag := false })
      rest acc [] [] [] [] [] [] (emptyR M.tm)) := by
  rw [step_combined_inl]; simp only [preStmt, mkCfg, delimit, List.cons_append,
    List.nil_append, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons, update_mkStk_inp,
    getPre, opt_false_beq_true, cond_false]; rfl

private def run_parseN (l rest acc : List Bool) (v : PreState ⊕ M.tm.σ) :
    Σ v', EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .parseN)) v (delimit l ++ rest) acc [] [] [] [] [] [] (emptyR M.tm))
      (some (mkCfg M (some (Sum.inl .fixN)) v' rest (l.reverse ++ acc) [] [] [] [] [] [] (emptyR M.tm)))
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    exact ⟨_, evals_step (step_parseN_nil M rest acc v)⟩
  | cons b l ih =>
    have h1 := evals_step (step_parseN_cons M b l rest acc v)
    obtain ⟨v', h2⟩ := ih (b :: acc) _
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    refine ⟨v', evals_mono (by simpa [List.reverse_cons, List.append_assoc] using htr) (by simp only [List.length_cons]; omega)⟩

private def run_fixN (rest sN : List Bool) (v : PreState ⊕ M.tm.σ) :
    Σ v', EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .fixN)) v rest sN [] [] [] [] [] [] (emptyR M.tm))
      (some (mkCfg M (some (Sum.inl .parseX)) v' rest (widthList sN) [] [] [] [] [] [] (emptyR M.tm)))
      1 := by
  cases sN with
  | nil =>
    refine ⟨Sum.inl { getPre v with flag := true }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, Option.isNone_none, getPre, cond_true, update_mkStk_sN, widthList,
      List.isEmpty_nil, ite_true]; rfl
  | cons b sN =>
    refine ⟨Sum.inl { getPre v with flag := false }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_cons, Option.isNone_some, getPre, cond_false, widthList, List.isEmpty_cons,
      Bool.false_eq_true, ite_false]; rfl

private def run_parseX (l rest sN acc : List Bool) (v : PreState ⊕ M.tm.σ) :
    Σ v', EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .parseX)) v (delimit l ++ rest) sN [] [] [] [] acc [] (emptyR M.tm))
      (some (mkCfg M (some (Sum.inl .copyRevX)) v' rest sN [] [] [] [] (l.reverse ++ acc) [] (emptyR M.tm)))
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine ⟨Sum.inl { getPre v with flag := false }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, delimit, List.cons_append,
      List.nil_append, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons, update_mkStk_inp,
      getPre, opt_false_beq_true, cond_false, List.reverse_nil]; rfl
  | cons b l ih =>
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .parseX)) v (delimit (b :: l) ++ rest) sN [] [] [] [] acc [] (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .parseX))
        (Sum.inl { { getPre v with flag := true } with ox := some b })
        (delimit l ++ rest) sN [] [] [] [] (b :: acc) [] (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, delimit, List.cons_append,
        TM2.stepAux, mkStk, List.head?_cons, List.tail_cons, update_mkStk_inp, update_mkStk_sRX,
        getPre, beq_self_eq_true, cond_true, Option.getD_some]; rfl)
    obtain ⟨v', h2⟩ := ih (b :: acc) _
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    refine ⟨v', evals_mono (by simpa [List.reverse_cons, List.append_assoc] using htr) (by simp only [List.length_cons]; omega)⟩

private def run_copyRevX (rest sN l acc : List Bool) (v : PreState ⊕ M.tm.σ) :
    Σ v', EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .copyRevX)) v rest sN acc acc [] [] l [] (emptyR M.tm))
      (some (mkCfg M (some (Sum.inl .revY)) v' rest sN (l.reverse ++ acc) (l.reverse ++ acc) [] [] [] [] (emptyR M.tm)))
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine ⟨Sum.inl { getPre v with ox := none }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sRX, getPre, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]; rfl
  | cons b l ih =>
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .copyRevX)) v rest sN acc acc [] [] (b :: l) [] (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .copyRevX))
        (Sum.inl { getPre v with ox := some b })
        rest sN (b :: acc) (b :: acc) [] [] l [] (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_sRX, update_mkStk_sX, update_mkStk_sX2,
        getPre, Option.isSome_some, cond_true, Option.getD_some]; rfl)
    obtain ⟨v', h2⟩ := ih (b :: acc) _
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    refine ⟨v', evals_mono (by simpa [List.reverse_cons, List.append_assoc] using htr) (by simp only [List.length_cons]; omega)⟩

private def run_revY (sN sX l acc : List Bool) (v : PreState ⊕ M.tm.σ) :
    Σ v', EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .revY)) v l sN sX sX [] [] [] acc (emptyR M.tm))
      (some (mkCfg M (some (Sum.inl .copyRevY)) v' [] sN sX sX [] [] [] (l.reverse ++ acc) (emptyR M.tm)))
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine ⟨Sum.inl { getPre v with ox := none }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_inp, getPre, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]; rfl
  | cons b l ih =>
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .revY)) v (b :: l) sN sX sX [] [] [] acc (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .revY))
        (Sum.inl { getPre v with ox := some b })
        l sN sX sX [] [] [] (b :: acc) (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_inp, update_mkStk_sRY,
        getPre, Option.isSome_some, cond_true, Option.getD_some]; rfl)
    obtain ⟨v', h2⟩ := ih (b :: acc) _
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    refine ⟨v', evals_mono (by simpa [List.reverse_cons, List.append_assoc] using htr) (by simp only [List.length_cons]; omega)⟩

private def run_copyRevY (sN sX l acc : List Bool) (v : PreState ⊕ M.tm.σ) :
    Σ p : { p : PreState // p.lt = false }, EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .copyRevY)) v [] sN sX sX acc acc [] l (emptyR M.tm))
      (some (mkCfg M (some (Sum.inl .cmpLoop)) (Sum.inl p.1) [] sN sX sX (l.reverse ++ acc) (l.reverse ++ acc) [] [] (emptyR M.tm)))
      (l.length + 1) := by
  induction l generalizing acc v with
  | nil =>
    refine ⟨⟨{ { getPre v with ox := none } with lt := false }, rfl⟩, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sRY, getPre, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]; rfl
  | cons b l ih =>
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .copyRevY)) v [] sN sX sX acc acc [] (b :: l) (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .copyRevY))
        (Sum.inl { getPre v with ox := some b })
        [] sN sX sX (b :: acc) (b :: acc) [] l (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_sRY, update_mkStk_sY, update_mkStk_sY2,
        getPre, Option.isSome_some, cond_true, Option.getD_some]; rfl)
    obtain ⟨p, h2⟩ := ih (b :: acc) _
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    refine ⟨p, evals_mono (by simpa [List.reverse_cons, List.append_assoc] using htr) (by simp only [List.length_cons]; omega)⟩

private def run_drainYTrue (sN sX2 sY sY2 : List Bool) (v : PreState ⊕ M.tm.σ) :
    Σ v', EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .drainYTrue)) v [] sN [] sX2 sY sY2 [] [] (emptyR M.tm))
      (some (mkCfg M (some (Sum.inl .padLoop)) v' [] sN [] sX2 [] sY2 [] [] (emptyR M.tm)))
      (sY.length + 1) := by
  induction sY generalizing v with
  | nil =>
    refine ⟨Sum.inl { getPre v with oy := none }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sY, getPre, Option.isSome_none, cond_false]; rfl
  | cons b sY ih =>
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .drainYTrue)) v [] sN [] sX2 (b :: sY) sY2 [] [] (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .drainYTrue))
        (Sum.inl { getPre v with oy := some b })
        [] sN [] sX2 sY sY2 [] [] (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_sY, getPre, Option.isSome_some, cond_true]; rfl)
    obtain ⟨v', h2⟩ := ih _
    refine ⟨v', evals_mono (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (by simp only [List.length_cons]; omega)⟩

private def run_cmp_true (sN sX2 sY2 : List Bool) :
    ∀ (sX sY : List Bool) (p : PreState),
      cmpLsb sX sY p.lt = true →
      Σ v', EvalsToInTime (combinedTM M).step
        (mkCfg M (some (Sum.inl .cmpLoop)) (Sum.inl p) [] sN sX sX2 sY sY2 [] [] (emptyR M.tm))
        (some (mkCfg M (some (Sum.inl .padLoop)) v' [] sN [] sX2 [] sY2 [] [] (emptyR M.tm)))
        (sY.length + 1)
  | [], [], p, h => by
    have hlt : p.lt = true := by simpa [cmpLsb] using h
    refine ⟨Sum.inl { { p with ox := none } with oy := none }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sX, update_mkStk_sY, getPre,
      Option.isSome_none, cond_false, hlt, cond_true]; rfl
  | [], b :: sY, p, _ => by
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .cmpLoop)) (Sum.inl p) [] sN [] sX2 (b :: sY) sY2 [] [] (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .drainYTrue))
        (Sum.inl { { p with ox := none } with oy := some b })
        [] sN [] sX2 sY sY2 [] [] (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, update_mkStk_sX,
        update_mkStk_sY, getPre, Option.isSome_none, Option.isSome_some, cond_false, cond_true]; rfl)
    obtain ⟨v', h2⟩ := run_drainYTrue M sN sX2 sY sY2 _
    refine ⟨v', evals_mono (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (by simp only [List.length_cons]; omega)⟩
  | _ :: _, [], _, h => by
    simp [cmpLsb] at h
  | a :: sX, b :: sY, p, h => by
    have h' : cmpLsb sX sY (if a == b then p.lt else b) = true := by
      simpa [cmpLsb] using h
    let p' : PreState := { { { p with ox := some a } with oy := some b } with
      lt := if (some a : Option Bool) == some b then p.lt else b }
    have hp'lt : p'.lt = if a == b then p.lt else b := by
      dsimp [p']
      cases a <;> cases b <;> rfl
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .cmpLoop)) (Sum.inl p) [] sN (a :: sX) sX2 (b :: sY) sY2 [] [] (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .cmpLoop)) (Sum.inl p')
        [] sN sX sX2 sY sY2 [] [] (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_sX, update_mkStk_sY, getPre,
        Option.isSome_some, cond_true, Option.getD_some, p']; rfl)
    obtain ⟨v', h2⟩ := run_cmp_true sN sX2 sY2 sX sY p' (by rwa [hp'lt])
    refine ⟨v', evals_mono (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (by simp only [List.length_cons]; omega)⟩

private def run_cmp_false (sN sX2 sY2 : List Bool) :
    ∀ (sX sY : List Bool) (p : PreState),
      cmpLsb sX sY p.lt = false →
      Σ (v' : PreState ⊕ M.tm.σ) (q : { q : List Bool × List Bool // q.1.length ≤ sX.length ∧ q.2.length ≤ sY.length }),
        EvalsToInTime (combinedTM M).step
          (mkCfg M (some (Sum.inl .cmpLoop)) (Sum.inl p) [] sN sX sX2 sY sY2 [] [] (emptyR M.tm))
          (some (mkCfg M (some (Sum.inl .drainAllFalse)) v' [] sN q.1.1 sX2 q.1.2 sY2 [] [] (emptyR M.tm)))
          (sX.length + 1)
  | [], [], p, h => by
    have hlt : p.lt = false := by simpa [cmpLsb] using h
    refine ⟨Sum.inl { { p with ox := none } with oy := none }, ⟨([], []), le_refl _, le_refl _⟩, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sX, update_mkStk_sY, getPre,
      Option.isSome_none, cond_false, hlt]; rfl
  | [], _ :: _, _, h => by
    simp [cmpLsb] at h
  | a :: sX, [], p, _ => by
    refine ⟨Sum.inl { { p with ox := some a } with oy := none }, ⟨(sX, []), by simp, le_refl _⟩,
      evals_mono (evals_step ?_) (by simp)⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, update_mkStk_sX,
      update_mkStk_sY, getPre, Option.isSome_some, Option.isSome_none, cond_true, cond_false]; rfl
  | a :: sX, b :: sY, p, h => by
    have h' : cmpLsb sX sY (if a == b then p.lt else b) = false := by
      simpa [cmpLsb] using h
    let p' : PreState := { { { p with ox := some a } with oy := some b } with
      lt := if (some a : Option Bool) == some b then p.lt else b }
    have hp'lt : p'.lt = if a == b then p.lt else b := by
      dsimp [p']
      cases a <;> cases b <;> rfl
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .cmpLoop)) (Sum.inl p) [] sN (a :: sX) sX2 (b :: sY) sY2 [] [] (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .cmpLoop)) (Sum.inl p')
        [] sN sX sX2 sY sY2 [] [] (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_sX, update_mkStk_sY, getPre,
        Option.isSome_some, cond_true, Option.getD_some, p']; rfl)
    obtain ⟨v', ⟨⟨sX', sY'⟩, hleX, hleY⟩, h2⟩ := run_cmp_false sN sX2 sY2 sX sY p' (by rwa [hp'lt])
    dsimp only at hleX hleY
    refine ⟨v', ⟨(sX', sY'), by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩,
      evals_mono (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (by simp only [List.length_cons]; omega)⟩

private theorem haltList_combined_eq (s : List (M.tm.Γ M.tm.k₁)) :
    haltList (combinedTM M) s =
      mkCfg M none (Sum.inr M.tm.initialState) [] [] [] [] [] [] [] [] (singleR M.tm M.tm.k₁ s) := by
  rcases M with ⟨tm, inA, outA⟩
  let _ : DecidableEq tm.K := tm.kDecidableEq
  unfold haltList mkCfg
  congr 1
  funext k
  rcases k with e | k
  · cases e <;> rfl
  · simp only [combinedTM, mkStk, singleR]
    by_cases h : k = tm.k₁
    · subst h
      simp; rfl
    · have hne : (Sum.inr k : ExtraK ⊕ tm.K) ≠ Sum.inr tm.k₁ := fun hh => h (Sum.inr.inj hh)
      simp [h, hne]

private def run_drainAllFalseAux :
    ∀ (k : ℕ) (sX sY sN sX2 sY2 : List Bool) (v : PreState ⊕ M.tm.σ),
      sX.length + sY.length + sN.length + sX2.length + sY2.length ≤ k →
      EvalsToInTime (combinedTM M).step
        (mkCfg M (some (Sum.inl .drainAllFalse)) v [] sN sX sX2 sY sY2 [] [] (emptyR M.tm))
        (some (haltList (combinedTM M) [M.outputAlphabet.invFun false]))
        (k + 1)
  | 0, sX, sY, sN, sX2, sY2, v, hk => by
    have hX : sX = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hY : sY = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hN : sN = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hX2 : sX2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hY2 : sY2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hX hY hN hX2 hY2
    refine evals_step ?_
    rw [show haltList (combinedTM M) [M.outputAlphabet.invFun false] = mkCfg M none (Sum.inr M.tm.initialState) [] [] [] [] [] [] [] [] (singleR M.tm M.tm.k₁ [M.outputAlphabet.invFun false]) from haltList_combined_eq M _]
    let _ : DecidableEq M.tm.K := M.tm.kDecidableEq
    have hupd :
        Function.update (emptyR M.tm) M.tm.k₁ [M.outputAlphabet.invFun false] =
          singleR M.tm M.tm.k₁ [M.outputAlphabet.invFun false] := by
      rw [← singleR_nil M.tm M.tm.k₁, update_singleR]
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sX, update_mkStk_sY, update_mkStk_sN,
      update_mkStk_sX2, update_mkStk_sY2, update_mkStk_inr, getPre, Option.isSome_none,
      Bool.or_self, cond_false, emptyR, hupd]; rfl
  | k + 1, sX, sY, sN, sX2, sY2, v, hk => by
    by_cases hall : sX = [] ∧ sY = [] ∧ sN = [] ∧ sX2 = [] ∧ sY2 = []
    · rcases hall with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact evals_mono (run_drainAllFalseAux 0 [] [] [] [] [] v (by simp)) (by omega)
    · have hflag : (((((false || sX.head?.isSome) || sY.head?.isSome) || sN.head?.isSome) ||
          sX2.head?.isSome) || sY2.head?.isSome) = true := by
        cases sX <;> cases sY <;> cases sN <;> cases sX2 <;> cases sY2 <;> simp_all
      let v1 : PreState ⊕ M.tm.σ := Sum.inl { getPre v with flag := true }
      have h1 := evals_step (show (combinedTM M).step
          (mkCfg M (some (Sum.inl .drainAllFalse)) v [] sN sX sX2 sY sY2 [] [] (emptyR M.tm)) =
        some (mkCfg M (some (Sum.inl .drainAllFalse)) v1
          [] sN.tail sX.tail sX2.tail sY.tail sY2.tail [] [] (emptyR M.tm)) by
        rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
          update_mkStk_sX, update_mkStk_sY, update_mkStk_sN, update_mkStk_sX2, update_mkStk_sY2,
          getPre, hflag, cond_true]; rfl)
      have hdec : sX.tail.length + sY.tail.length + sN.tail.length + sX2.tail.length + sY2.tail.length ≤ k := by
        cases sX <;> cases sY <;> cases sN <;> cases sX2 <;> cases sY2 <;> simp_all <;> omega
      have h2 := run_drainAllFalseAux k sX.tail sY.tail sN.tail sX2.tail sY2.tail v1 hdec
      exact evals_mono (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (by omega)

private def run_padLoop (sN sX2 sY2 rx ry : List Bool) (v : PreState ⊕ M.tm.σ) :
    Σ v', EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .padLoop)) v [] sN [] sX2 [] sY2 rx ry (emptyR M.tm))
      (some (mkCfg M (some (Sum.inl .drainXY2)) v' [] [] [] (sX2.drop sN.length) [] (sY2.drop sN.length)
        ((padTrunc sN.length sX2).reverse ++ rx) ((padTrunc sN.length sY2).reverse ++ ry) (emptyR M.tm)))
      (sN.length + 1) := by
  induction sN generalizing sX2 sY2 rx ry v with
  | nil =>
    refine ⟨Sum.inl { getPre v with flag := false }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sN, getPre, Option.isSome_none, cond_false,
      List.length_nil, List.drop_zero, padTrunc, List.reverse_nil, List.nil_append]; rfl
  | cons b sN ih =>
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .padLoop)) v [] (b :: sN) [] sX2 [] sY2 rx ry (emptyR M.tm)) =
      some (mkCfg M (some (Sum.inl .padLoop))
        (Sum.inl { { { getPre v with flag := true } with ox := sX2.head? } with oy := sY2.head? })
        [] sN [] sX2.tail [] sY2.tail (sX2.head?.getD false :: rx) (sY2.head?.getD false :: ry) (emptyR M.tm)) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_sN, update_mkStk_sX2, update_mkStk_sY2,
        update_mkStk_sRX, update_mkStk_sRY, getPre, Option.isSome_some, cond_true]; rfl)
    obtain ⟨v', h2⟩ := ih sX2.tail sY2.tail (sX2.head?.getD false :: rx) (sY2.head?.getD false :: ry) _
    have hdropX : sX2.tail.drop sN.length = sX2.drop (sN.length + 1) := by
      cases sX2 <;> simp
    have hdropY : sY2.tail.drop sN.length = sY2.drop (sN.length + 1) := by
      cases sY2 <;> simp
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    refine ⟨v', evals_mono
      (by simpa [List.length_cons, padTrunc_succ, List.reverse_cons, List.append_assoc, hdropX, hdropY] using htr)
      (by simp only [List.length_cons]; omega)⟩

private def run_drainXY2Aux (rx ry : List Bool) :
    ∀ (k : ℕ) (sX2 sY2 : List Bool) (v : PreState ⊕ M.tm.σ),
      sX2.length + sY2.length ≤ k →
      Σ v', EvalsToInTime (combinedTM M).step
        (mkCfg M (some (Sum.inl .drainXY2)) v [] [] [] sX2 [] sY2 rx ry (emptyR M.tm))
        (some (mkCfg M (some (Sum.inl .emitY)) v' [] [] [] [] [] [] rx ry (emptyR M.tm)))
        (k + 1)
  | 0, sX2, sY2, v, hk => by
    have hX2 : sX2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hY2 : sY2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hX2 hY2
    refine ⟨Sum.inl { { { getPre v with flag := false } with flag := false } with flag := false },
      evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sX2, update_mkStk_sY2, getPre,
      Option.isSome_none, Bool.or_self, cond_false]; rfl
  | k + 1, sX2, sY2, v, hk => by
    by_cases hall : sX2 = [] ∧ sY2 = []
    · rcases hall with ⟨rfl, rfl⟩
      obtain ⟨v', h⟩ := run_drainXY2Aux rx ry 0 [] [] v (by simp)
      exact ⟨v', evals_mono h (by omega)⟩
    · have hflag : ((false || sX2.head?.isSome) || sY2.head?.isSome) = true := by
        cases sX2 <;> cases sY2 <;> simp_all
      have h1 := evals_step (show (combinedTM M).step
          (mkCfg M (some (Sum.inl .drainXY2)) v [] [] [] sX2 [] sY2 rx ry (emptyR M.tm)) =
        some (mkCfg M (some (Sum.inl .drainXY2))
          (Sum.inl { { { getPre v with flag := false }
            with flag := false || sX2.head?.isSome }
            with flag := (false || sX2.head?.isSome) || sY2.head?.isSome })
          [] [] [] sX2.tail [] sY2.tail rx ry (emptyR M.tm)) by
        rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
          update_mkStk_sX2, update_mkStk_sY2, getPre, hflag, cond_true]; rfl)
      have hdec : sX2.tail.length + sY2.tail.length ≤ k := by
        cases sX2 <;> cases sY2 <;> (simp_all; try omega)
      obtain ⟨v', h2⟩ := run_drainXY2Aux rx ry k sX2.tail sY2.tail _ hdec
      exact ⟨v', evals_mono (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) (by omega)⟩

private def run_emitY (rx r : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) (v : PreState ⊕ M.tm.σ) :
    Σ v', EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .emitY)) v [] [] [] [] [] [] rx r (singleR M.tm M.tm.k₀ acc))
      (some (mkCfg M (some (Sum.inl .emitX)) v' [] [] [] [] [] [] rx []
        (singleR M.tm M.tm.k₀ (M.inputAlphabet.invFun false :: (encodeBoolList r.reverse).map M.inputAlphabet.invFun ++ acc))))
      (r.length + 1) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction r generalizing acc v with
  | nil =>
    refine ⟨Sum.inl { getPre v with ox := none }, evals_step ?_⟩
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sRY, update_mkStk_inr, singleR_self,
      update_singleR, getPre, Option.isSome_none, cond_false, List.reverse_nil, encodeBoolList,
      List.map_nil]; rfl
  | cons b r ih =>
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .emitY)) v [] [] [] [] [] [] rx (b :: r) (singleR M.tm M.tm.k₀ acc)) =
      some (mkCfg M (some (Sum.inl .emitY))
        (Sum.inl { getPre v with ox := some b })
        [] [] [] [] [] [] rx r
        (singleR M.tm M.tm.k₀ (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun b :: M.inputAlphabet.invFun false :: acc))) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_sRY, update_mkStk_inr, singleR_self,
        update_singleR, getPre, Option.isSome_some, cond_true, Option.getD_some]; rfl)
    obtain ⟨v', h2⟩ := ih (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun b :: M.inputAlphabet.invFun false :: acc) _
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    refine ⟨v', evals_mono
      (by simpa [List.reverse_cons, encodeBoolList_append, encodeBoolList, List.map_append,
        List.append_assoc] using htr)
      (by simp only [List.length_cons]; omega)⟩

private def run_emitX (r : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) (v : PreState ⊕ M.tm.σ) :
    EvalsToInTime (combinedTM M).step
      (mkCfg M (some (Sum.inl .emitX)) v [] [] [] [] [] [] r [] (singleR M.tm M.tm.k₀ acc))
      (some (mkCfg M (some (Sum.inr M.tm.main)) (Sum.inr M.tm.initialState) [] [] [] [] [] [] [] []
        (singleR M.tm M.tm.k₀ ((delimitBody r.reverse).map M.inputAlphabet.invFun ++ acc))))
      (r.length + 1) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction r generalizing acc v with
  | nil =>
    refine evals_step ?_
    rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
      List.head?_nil, List.tail_nil, update_mkStk_sRX, getPre, Option.isSome_none, cond_false,
      List.reverse_nil, delimitBody, List.map_nil, List.nil_append]; rfl
  | cons b r ih =>
    have h1 := evals_step (show (combinedTM M).step
        (mkCfg M (some (Sum.inl .emitX)) v [] [] [] [] [] [] (b :: r) [] (singleR M.tm M.tm.k₀ acc)) =
      some (mkCfg M (some (Sum.inl .emitX))
        (Sum.inl { getPre v with ox := some b })
        [] [] [] [] [] [] r []
        (singleR M.tm M.tm.k₀
          (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun true :: M.inputAlphabet.invFun true ::
            M.inputAlphabet.invFun b :: M.inputAlphabet.invFun true :: M.inputAlphabet.invFun false :: acc))) by
      rw [step_combined_inl]; simp only [preStmt, mkCfg, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, update_mkStk_sRX, update_mkStk_inr, singleR_self,
        update_singleR, getPre, Option.isSome_some, cond_true, Option.getD_some]; rfl)
    have h2 := ih
      (M.inputAlphabet.invFun true :: M.inputAlphabet.invFun true :: M.inputAlphabet.invFun true ::
        M.inputAlphabet.invFun b :: M.inputAlphabet.invFun true :: M.inputAlphabet.invFun false :: acc)
      (Sum.inl { getPre v with ox := some b })
    have htr := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
    refine evals_mono
      (by simpa [List.reverse_cons, delimitBody_append, delimitBody, List.map_append,
        List.append_assoc] using htr)
      (by simp only [List.length_cons]; omega)

end Stages

/- ### 6. Putting everything together -/

private theorem initList_combined_eq (M : TM2ComputableAux Bool Bool) (s : List Bool) :
    initList (combinedTM M) s =
      mkCfg M (some (Sum.inl .parseN)) (Sum.inr M.tm.initialState) s [] [] [] [] [] [] [] (emptyR M.tm) := by
  rcases M with ⟨tm, inA, outA⟩
  let _ : DecidableEq tm.K := tm.kDecidableEq
  unfold initList mkCfg
  congr 1
  funext k
  rcases k with e | k
  · cases e <;> rfl
  · rfl

private theorem initList_combined_map_eq (M : TM2ComputableAux Bool Bool) (s : List Bool) :
    initList (combinedTM M) (List.map (Equiv.refl Bool).invFun s) =
      mkCfg M (some (Sum.inl .parseN)) (Sum.inr M.tm.initialState) s [] [] [] [] [] [] [] (emptyR M.tm) := by
  have h : List.map (Equiv.refl Bool).invFun s = s := List.map_id s
  exact (congrArg (initList (combinedTM M)) h).trans (initList_combined_eq M s)

private theorem liftCfg_initList_eq (M : TM2ComputableAux Bool Bool) (s : List (M.tm.Γ M.tm.k₀)) :
    liftCfg M (initList M.tm s) =
      mkCfg M (some (Sum.inr M.tm.main)) (Sum.inr M.tm.initialState) [] [] [] [] [] [] [] []
        (singleR M.tm M.tm.k₀ s) := by
  rfl

private theorem liftCfg_haltList_eq (M : TM2ComputableAux Bool Bool) (s : List (M.tm.Γ M.tm.k₁)) :
    liftCfg M (haltList M.tm s) = haltList (combinedTM M) s := by
  rw [haltList_combined_eq]
  rfl

private noncomputable def buildPolyTime
    (F : List Bool × List Bool → Bool)
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode F) :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode
      (fun p : ℕ × ℕ × ℕ =>
        let w := Nat.log 2 p.1 + 1
        let word (x : ℕ) := List.ofFn (fun i : Fin w => (BitVec.ofNat w x).getLsbD i.val)
        if p.2.1 < p.2.2 then F (word p.2.1, word p.2.2) else false) where
  tm := combinedTM M.toTM2ComputableAux
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := M.outputAlphabet
  time := Polynomial.C 5 * Polynomial.X + Polynomial.C 20 +
    M.time.comp (Polynomial.C 5 * Polynomial.X)
  outputsFun p := by
    rcases p with ⟨n, x, y⟩
    dsimp only [TM2OutputsInTime]
    set a := encodeNat n
    set b := encodeNat x
    set c := encodeNat y
    set L := (bitEncode (n, x, y)).length
    have hL : L = 2 * a.length + 2 * b.length + c.length + 2 := by
      simp only [L, bitEncode_tripleNat, a, b, c, List.length_append, length_delimit]
      omega
    have hpoly :
        (Polynomial.C 5 * Polynomial.X + Polynomial.C 20 +
          M.time.comp (Polynomial.C 5 * Polynomial.X)).eval L =
        5 * L + 20 + M.time.eval (5 * L) := by
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp]
    change EvalsToInTime (combinedTM M.toTM2ComputableAux).step
      (initList (combinedTM M.toTM2ComputableAux) (List.map (Equiv.refl Bool).invFun (bitEncode (n, x, y))))
      (some (haltList (combinedTM M.toTM2ComputableAux)
        (List.map M.outputAlphabet.invFun
          (bitEncode (if x < y then
            F (List.ofFn (fun i : Fin (Nat.log 2 n + 1) => (BitVec.ofNat (Nat.log 2 n + 1) x).getLsbD i.val),
               List.ofFn (fun i : Fin (Nat.log 2 n + 1) => (BitVec.ofNat (Nat.log 2 n + 1) y).getLsbD i.val))
          else false)))))
      ((Polynomial.C 5 * Polynomial.X + Polynomial.C 20 +
        M.time.comp (Polynomial.C 5 * Polynomial.X)).eval L)
    rw [hpoly, initList_combined_map_eq]
    have h_inp : bitEncode (n, x, y) = delimit a ++ (delimit b ++ c) := rfl
    rw [h_inp]
    obtain ⟨v1, h1⟩ := run_parseN M.toTM2ComputableAux a (delimit b ++ c) [] (Sum.inr M.tm.initialState)
    rw [List.append_nil] at h1
    obtain ⟨v2, h2⟩ := run_fixN M.toTM2ComputableAux (delimit b ++ c) a.reverse v1
    obtain ⟨v3, h3⟩ := run_parseX M.toTM2ComputableAux b c (widthList a.reverse) [] v2
    rw [List.append_nil] at h3
    obtain ⟨v4, h4⟩ := run_copyRevX M.toTM2ComputableAux c (widthList a.reverse) b.reverse [] v3
    rw [List.reverse_reverse, List.append_nil] at h4
    obtain ⟨v5, h5⟩ := run_revY M.toTM2ComputableAux (widthList a.reverse) b c [] v4
    rw [List.append_nil] at h5
    obtain ⟨⟨p6, hp6⟩, h6⟩ := run_copyRevY M.toTM2ComputableAux (widthList a.reverse) b c.reverse [] v5
    rw [List.reverse_reverse, List.append_nil] at h6
    have hpre := EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _
          (EvalsToInTime.trans _ _ _ _ _ _
            (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5) h6
    have hw : (widthList a.reverse).length = Nat.log 2 n + 1 := length_widthList_encodeNat n
    have hw_le : (widthList a.reverse).length ≤ a.length + 1 := by
      unfold widthList
      split_ifs <;> simp
    have hcmp : cmpLsb b c p6.lt = decide (x < y) := by
      rw [hp6]
      simpa [b, c] using cmpLsb_encodeNat x y false
    by_cases hxy : x < y
    · simp only [hxy, ite_true]
      have hcmpt : cmpLsb b c p6.lt = true := by simpa [hxy] using hcmp
      obtain ⟨v7, h7⟩ := run_cmp_true M.toTM2ComputableAux (widthList a.reverse) b c b c p6 hcmpt
      obtain ⟨v8, h8⟩ := run_padLoop M.toTM2ComputableAux (widthList a.reverse) b c [] [] v7
      rw [List.append_nil, List.append_nil] at h8
      obtain ⟨v9, h9⟩ := run_drainXY2Aux M.toTM2ComputableAux
        (padTrunc (widthList a.reverse).length b).reverse
        (padTrunc (widthList a.reverse).length c).reverse
        ((b.drop (widthList a.reverse).length).length + (c.drop (widthList a.reverse).length).length)
        (b.drop (widthList a.reverse).length) (c.drop (widthList a.reverse).length) v8 (le_refl _)
      obtain ⟨v10, h10⟩ := run_emitY M.toTM2ComputableAux
        (padTrunc (widthList a.reverse).length b).reverse
        (padTrunc (widthList a.reverse).length c).reverse [] v9
      rw [singleR_nil, List.reverse_reverse, List.append_nil] at h10
      have h11 := run_emitX M.toTM2ComputableAux
        (padTrunc (widthList a.reverse).length b).reverse
        (M.inputAlphabet.invFun false :: (encodeBoolList (padTrunc (widthList a.reverse).length c)).map M.inputAlphabet.invFun)
        v10
      rw [List.reverse_reverse] at h11
      set w := Nat.log 2 n + 1
      set wx := List.ofFn (fun i : Fin w => (BitVec.ofNat w x).getLsbD i.val)
      set wy := List.ofFn (fun i : Fin w => (BitVec.ofNat w y).getLsbD i.val)
      have hwx : padTrunc (widthList a.reverse).length b = wx := by
        rw [hw]; exact padTrunc_encodeNat w x
      have hwy : padTrunc (widthList a.reverse).length c = wy := by
        rw [hw]; exact padTrunc_encodeNat w y
      have hinput :
          (delimitBody (padTrunc (widthList a.reverse).length b)).map M.inputAlphabet.invFun ++
            M.inputAlphabet.invFun false ::
              (encodeBoolList (padTrunc (widthList a.reverse).length c)).map M.inputAlphabet.invFun =
          List.map M.inputAlphabet.invFun (bitEncode (wx, wy)) := by
        rw [hwx, hwy, bitEncode_pairListBool, List.map_append, List.map_cons]
      rw [hinput, ← liftCfg_initList_eq] at h11
      have hM : EvalsToInTime (combinedTM M.toTM2ComputableAux).step
          (liftCfg M.toTM2ComputableAux (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode (wx, wy)))))
          (some (haltList (combinedTM M.toTM2ComputableAux)
            (List.map M.outputAlphabet.invFun (bitEncode (F (wx, wy))))))
          (M.time.eval (bitEncode (wx, wy)).length) := by
        have hM0 := evals_lift M.toTM2ComputableAux (M.outputsFun (wx, wy))
        rw [liftCfg_haltList_eq] at hM0
        exact hM0
      have htot := EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _
          (EvalsToInTime.trans _ _ _ _ _ _
            (EvalsToInTime.trans _ _ _ _ _ _
              (EvalsToInTime.trans _ _ _ _ _ _
                (EvalsToInTime.trans _ _ _ _ _ _ hpre h7) h8) h9) h10) h11) hM
      have hlen_in : (bitEncode (wx, wy)).length ≤ 5 * L := by
        have hlen1 : wx.length = w := by rw [← hwx, length_padTrunc, hw]
        have hlen2 : wy.length = w := by rw [← hwy, length_padTrunc, hw]
        rw [bitEncode_pairListBool, List.length_append, List.length_cons,
          length_delimitBody, length_encodeBoolList, hlen1, hlen2]
        omega
      have hM_le : M.time.eval (bitEncode (wx, wy)).length ≤ M.time.eval (5 * L) :=
        poly_eval_mono M.time hlen_in
      refine evals_mono htot ?_
      simp only [List.length_reverse, List.length_drop, length_padTrunc]
      omega
    · simp only [hxy, ite_false]
      have hcmpf : cmpLsb b c p6.lt = false := by simpa [hxy] using hcmp
      obtain ⟨v7, ⟨⟨sX', sY'⟩, hleX, hleY⟩, h7⟩ :=
        run_cmp_false M.toTM2ComputableAux (widthList a.reverse) b c b c p6 hcmpf
      dsimp only at hleX hleY
      have h8 := run_drainAllFalseAux M.toTM2ComputableAux
        (sX'.length + sY'.length + (widthList a.reverse).length + b.length + c.length)
        sX' sY' (widthList a.reverse) b c v7 (le_refl _)
      have htot := EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _ hpre h7) h8
      change EvalsToInTime (combinedTM M.toTM2ComputableAux).step _
        (some (haltList (combinedTM M.toTM2ComputableAux) [M.outputAlphabet.invFun false])) _
      refine evals_mono htot ?_
      simp only [List.length_reverse]
      omega

theorem main : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R3.H2 := by
  intro F ⟨M⟩
  exact ⟨buildPolyTime F M⟩

end Erdos78R3H2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R3.H2 :=
  Erdos78R3H2.main
