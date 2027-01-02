import OMAReductions.R_mo_370516_R1

/-!
# Proof of mo-370516.R1.H1

Computable sound and complete verifier for algebraic scissors-congruence certificates.
Credit: @CainMinami
Primrec toolkit for Int and QEnc follows the patterns in reductions/mo-370516.R1.lean.
-/

namespace OMA.P_mo_370516_R1_H1

open OMA.S_mo_370516 OMA.R_mo_370516_R1
open scoped BigOperators

/-! ### Section 1: Primrec toolkit for Int, Bool, List, and QEnc -/

private lemma primrec_nat_bit0 : Primrec (fun n : ℕ => 2 * n) :=
  Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

private lemma primrec_nat_bit1 : Primrec (fun n : ℕ => 2 * n + 1) :=
  Primrec.nat_add.comp primrec_nat_bit0 (Primrec.const 1)

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  change Nat.bit false n = 2 * n
  rw [Nat.bit_false]

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  change Nat.bit true n = 2 * n + 1
  rw [Nat.bit_true]

private lemma primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp (primrec_nat_bit0.of_eq fun n => (encode_int_ofNat n).symm)

private lemma primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp (primrec_nat_bit1.of_eq fun n => (encode_int_negSucc n).symm)

private lemma primrec_int_isNeg : Primrec (fun z : ℤ => decide (z < 0)) := by
  have h : Primrec (fun z : ℤ => decide (Encodable.encode z % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)).decide
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat]
    have h1 : (2 * n) % 2 ≠ 1 := by omega
    have h2 : ¬ ((Int.ofNat n : ℤ) < 0) := by simp only [Int.ofNat_eq_natCast]; omega
    simp only [h1, h2, decide_false]
  | negSucc n =>
    rw [encode_int_negSucc]
    simp [Int.negSucc_lt_zero]

private lemma primrec_int_natAbs : Primrec Int.natAbs := by
  have h : Primrec (fun z : ℤ =>
      if Encodable.encode z % 2 = 0 then Encodable.encode z / 2 else Encodable.encode z / 2 + 1) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
      (Primrec.nat_add.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n => rw [encode_int_ofNat]; simp
  | negSucc n => rw [encode_int_negSucc]; simp; omega

private lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h : Primrec (fun z : ℤ =>
      if decide (z < 0) then Int.ofNat z.natAbs
      else if z.natAbs = 0 then Int.ofNat 0
      else Int.negSucc (z.natAbs - 1)) :=
    Primrec.ite
      (Primrec.eq.comp primrec_int_isNeg (Primrec.const true))
      (primrec_int_ofNat.comp primrec_int_natAbs)
      (Primrec.ite
        (Primrec.eq.comp primrec_int_natAbs (Primrec.const 0))
        (Primrec.const (0 : ℤ))
        (primrec_int_negSucc.comp (Primrec.nat_sub.comp primrec_int_natAbs (Primrec.const 1))))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have h1 : ¬ (Int.ofNat (k + 1) < 0) := by simp only [Int.ofNat_eq_natCast]; omega
      have h2 : (Int.ofNat (k + 1)).natAbs = k + 1 := rfl
      rw [decide_eq_false h1, h2]
      simp [Int.ofNat_eq_natCast, Int.negSucc_eq]
  | negSucc n =>
    have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    have h2 : (Int.negSucc n).natAbs = n + 1 := rfl
    rw [decide_eq_true h1, h2]
    simp [Int.ofNat_eq_natCast, Int.negSucc_eq]

private lemma primrec_nat_sub_int : Primrec₂ (fun a b : ℕ => (a : ℤ) - (b : ℤ)) := by
  have h : Primrec₂ (fun a b : ℕ =>
      if b ≤ a then Int.ofNat (a - b) else Int.negSucc (b - a - 1)) :=
    Primrec.ite
      (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (primrec_int_negSucc.comp
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine Primrec.of_eq h fun p => ?_
  rcases p with ⟨a, b⟩
  dsimp only
  split_ifs with hle
  · simp only [Int.ofNat_eq_natCast]; omega
  · simp only [Int.negSucc_eq]; omega

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec₂ (fun x y : ℤ =>
      if decide (x < 0) then
        if decide (y < 0) then -(Int.ofNat (x.natAbs + y.natAbs))
        else (y.natAbs : ℤ) - (x.natAbs : ℤ)
      else
        if decide (y < 0) then (x.natAbs : ℤ) - (y.natAbs : ℤ)
        else Int.ofNat (x.natAbs + y.natAbs)) :=
    Primrec.ite
      (Primrec.eq.comp (primrec_int_isNeg.comp Primrec.fst) (Primrec.const true))
      (Primrec.ite
        (Primrec.eq.comp (primrec_int_isNeg.comp Primrec.snd) (Primrec.const true))
        (primrec_int_neg.comp (primrec_int_ofNat.comp
          (Primrec.nat_add.comp (primrec_int_natAbs.comp Primrec.fst)
            (primrec_int_natAbs.comp Primrec.snd))))
        (primrec_nat_sub_int.comp (primrec_int_natAbs.comp Primrec.snd)
          (primrec_int_natAbs.comp Primrec.fst)))
      (Primrec.ite
        (Primrec.eq.comp (primrec_int_isNeg.comp Primrec.snd) (Primrec.const true))
        (primrec_nat_sub_int.comp (primrec_int_natAbs.comp Primrec.fst)
          (primrec_int_natAbs.comp Primrec.snd))
        (primrec_int_ofNat.comp
          (Primrec.nat_add.comp (primrec_int_natAbs.comp Primrec.fst)
            (primrec_int_natAbs.comp Primrec.snd))))
  refine Primrec.of_eq h fun p => ?_
  rcases p with ⟨x, y⟩
  change (if decide (x < 0) = true then
      if decide (y < 0) = true then -(Int.ofNat (x.natAbs + y.natAbs))
      else (y.natAbs : ℤ) - (x.natAbs : ℤ)
    else
      if decide (y < 0) = true then (x.natAbs : ℤ) - (y.natAbs : ℤ)
      else Int.ofNat (x.natAbs + y.natAbs)) = x + y
  cases x with
  | ofNat a =>
    have ha : ¬ (Int.ofNat a < 0) := by simp only [Int.ofNat_eq_natCast]; omega
    have hna : (Int.ofNat a).natAbs = a := rfl
    cases y with
    | ofNat b =>
      have hb : ¬ (Int.ofNat b < 0) := by simp only [Int.ofNat_eq_natCast]; omega
      have hnb : (Int.ofNat b).natAbs = b := rfl
      rw [decide_eq_false ha, decide_eq_false hb, hna, hnb]
      simp [Int.ofNat_eq_natCast]
    | negSucc b =>
      have hb : Int.negSucc b < 0 := Int.negSucc_lt_zero b
      have hnb : (Int.negSucc b).natAbs = b + 1 := rfl
      rw [decide_eq_false ha, decide_eq_true hb, hna, hnb]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
  | negSucc a =>
    have ha : Int.negSucc a < 0 := Int.negSucc_lt_zero a
    have hna : (Int.negSucc a).natAbs = a + 1 := rfl
    cases y with
    | ofNat b =>
      have hb : ¬ (Int.ofNat b < 0) := by simp only [Int.ofNat_eq_natCast]; omega
      have hnb : (Int.ofNat b).natAbs = b := rfl
      rw [decide_eq_true ha, decide_eq_false hb, hna, hnb]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    | negSucc b =>
      have hb : Int.negSucc b < 0 := Int.negSucc_lt_zero b
      have hnb : (Int.negSucc b).natAbs = b + 1 := rfl
      rw [decide_eq_true ha, decide_eq_true hb, hna, hnb]
      simp only [↓reduceIte, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega

private lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  Primrec.of_eq (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)) fun p =>
    (sub_eq_add_neg p.1 p.2).symm

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec₂ (fun x y : ℤ =>
      if decide (x < 0) = decide (y < 0) then Int.ofNat (x.natAbs * y.natAbs)
      else -(Int.ofNat (x.natAbs * y.natAbs))) :=
    Primrec.ite
      (Primrec.eq.comp (primrec_int_isNeg.comp Primrec.fst) (primrec_int_isNeg.comp Primrec.snd))
      (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
          (primrec_int_natAbs.comp Primrec.snd)))
      (primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
          (primrec_int_natAbs.comp Primrec.snd))))
  refine Primrec.of_eq h fun p => ?_
  rcases p with ⟨x, y⟩
  change (if decide (x < 0) = decide (y < 0) then Int.ofNat (x.natAbs * y.natAbs)
    else -(Int.ofNat (x.natAbs * y.natAbs))) = x * y
  cases x with
  | ofNat a =>
    have ha : ¬ (Int.ofNat a < 0) := by simp only [Int.ofNat_eq_natCast]; omega
    have hna : (Int.ofNat a).natAbs = a := rfl
    cases y with
    | ofNat b =>
      have hb : ¬ (Int.ofNat b < 0) := by simp only [Int.ofNat_eq_natCast]; omega
      have hnb : (Int.ofNat b).natAbs = b := rfl
      rw [decide_eq_false ha, decide_eq_false hb, hna, hnb]
      simp [Int.ofNat_eq_natCast]
    | negSucc b =>
      have hb : Int.negSucc b < 0 := Int.negSucc_lt_zero b
      have hnb : (Int.negSucc b).natAbs = b + 1 := rfl
      rw [decide_eq_false ha, decide_eq_true hb, hna, hnb]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Int.negSucc_eq]
      push_cast; ring
  | negSucc a =>
    have ha : Int.negSucc a < 0 := Int.negSucc_lt_zero a
    have hna : (Int.negSucc a).natAbs = a + 1 := rfl
    cases y with
    | ofNat b =>
      have hb : ¬ (Int.ofNat b < 0) := by simp only [Int.ofNat_eq_natCast]; omega
      have hnb : (Int.ofNat b).natAbs = b := rfl
      rw [decide_eq_true ha, decide_eq_false hb, hna, hnb]
      simp only [Bool.true_eq_false, ↓reduceIte, Int.ofNat_eq_natCast, Int.negSucc_eq]
      push_cast; ring
    | negSucc b =>
      have hb : Int.negSucc b < 0 := Int.negSucc_lt_zero b
      have hnb : (Int.negSucc b).natAbs = b + 1 := rfl
      rw [decide_eq_true ha, decide_eq_true hb, hna, hnb]
      simp only [↓reduceIte, Int.ofNat_eq_natCast, Int.negSucc_eq]
      push_cast; ring

private lemma primrec_int_ltB : Primrec₂ (fun x y : ℤ => decide (x < y)) :=
  Primrec.of_eq (primrec_int_isNeg.comp primrec_int_sub) fun p => by
    dsimp only; congr 1; exact propext sub_lt_zero

private lemma primrec_bool_and : Primrec₂ (fun a b : Bool => a && b) :=
  Primrec.of_eq (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    Primrec.snd (Primrec.const false)) fun p => by cases p.1 <;> rfl

private lemma primrec_bool_or : Primrec₂ (fun a b : Bool => a || b) :=
  Primrec.of_eq (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.const true) Primrec.snd) fun p => by cases p.1 <;> rfl

private lemma primrec_bool_not : Primrec (fun a : Bool => !a) :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
    (Primrec.const false) (Primrec.const true)).of_eq fun a => by cases a <;> rfl

private lemma primrec_beq {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => a == b) :=
  Primrec.of_eq (Primrec.eq.decide) fun p => by
    by_cases h : p.1 = p.2 <;> simp [h]

private lemma primrec_nat_max : Primrec₂ (fun a b : ℕ => max a b) :=
  Primrec.of_eq (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst) fun p => by
    dsimp only; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (Nat.le_of_not_ge h)).symm

private lemma primrec_list_all_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have hstep : Primrec₂ (fun (a : α) (q : β × Bool) => p a q.1 && q.2) :=
    primrec_bool_and.comp
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h : Primrec (fun a => (f a).foldr (fun x acc => p a x && acc) true) :=
    Primrec.list_foldr hf (Primrec.const true) hstep
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, ih]

private lemma primrec_list_any_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have hstep : Primrec₂ (fun (a : α) (q : β × Bool) => p a q.1 || q.2) :=
    primrec_bool_or.comp
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h : Primrec (fun a => (f a).foldr (fun x acc => p a x || acc) false) :=
    Primrec.list_foldr hf (Primrec.const false) hstep
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x xs ih => simp [List.any_cons, ih]

private def qZero : QEnc := (0, 0)
private def qOne : QEnc := (1, 0)
private def qOfInt (z : ℤ) : QEnc := (z, 0)

private def qAdd (x y : QEnc) : QEnc :=
  (x.1 * (Int.ofNat y.2 + 1) + y.1 * (Int.ofNat x.2 + 1), x.2 * y.2 + x.2 + y.2)

private def qNeg (x : QEnc) : QEnc := (-x.1, x.2)
private def qSub (x y : QEnc) : QEnc := qAdd x (qNeg y)

private def qMul (x y : QEnc) : QEnc :=
  (x.1 * y.1, x.2 * y.2 + x.2 + y.2)

private def qAbs (x : QEnc) : QEnc := (Int.ofNat x.1.natAbs, x.2)

private def qEqB (x y : QEnc) : Bool :=
  decide (x.1 * (Int.ofNat y.2 + 1) = y.1 * (Int.ofNat x.2 + 1))

private def qLtB (x y : QEnc) : Bool :=
  decide (x.1 * (Int.ofNat y.2 + 1) < y.1 * (Int.ofNat x.2 + 1))

private def qMax (x y : QEnc) : QEnc :=
  if qLtB x y then y else x

private lemma evalQ_qZero : evalQ qZero = 0 := by simp [evalQ, qZero]
private lemma evalQ_qOne : evalQ qOne = 1 := by simp [evalQ, qOne]
private lemma evalQ_qOfInt (z : ℤ) : evalQ (qOfInt z) = (z : ℝ) := by simp [evalQ, qOfInt]

private lemma evalQ_qAdd (x y : QEnc) : evalQ (qAdd x y) = evalQ x + evalQ y := by
  unfold evalQ qAdd
  have hx : ((x.2 : ℝ) + 1) ≠ 0 := by positivity
  have hy : ((y.2 : ℝ) + 1) ≠ 0 := by positivity
  have hxy : ((x.2 * y.2 + x.2 + y.2 : ℕ) : ℝ) + 1 = ((x.2 : ℝ) + 1) * ((y.2 : ℝ) + 1) := by
    push_cast; ring
  rw [hxy]
  field_simp [hx, hy]
  simp only [Int.ofNat_eq_natCast]
  push_cast; ring

private lemma evalQ_qNeg (x : QEnc) : evalQ (qNeg x) = -evalQ x := by
  simp [evalQ, qNeg, neg_div]

private lemma evalQ_qSub (x y : QEnc) : evalQ (qSub x y) = evalQ x - evalQ y := by
  simp [qSub, evalQ_qAdd, evalQ_qNeg, sub_eq_add_neg]

private lemma evalQ_qMul (x y : QEnc) : evalQ (qMul x y) = evalQ x * evalQ y := by
  unfold evalQ qMul
  have hxy : ((x.2 * y.2 + x.2 + y.2 : ℕ) : ℝ) + 1 = ((x.2 : ℝ) + 1) * ((y.2 : ℝ) + 1) := by
    push_cast; ring
  rw [hxy]
  have hx : ((x.2 : ℝ) + 1) ≠ 0 := by positivity
  have hy : ((y.2 : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hx, hy]
  push_cast; ring

private lemma evalQ_qAbs (x : QEnc) : evalQ (qAbs x) = |evalQ x| := by
  unfold evalQ qAbs
  have hden : (0 : ℝ) < (x.2 : ℝ) + 1 := by positivity
  rw [abs_div, abs_of_pos hden]
  congr 1
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  have h : ((x.1.natAbs : ℤ) : ℝ) = |(x.1 : ℝ)| := by
    rw [Int.natCast_natAbs, Int.cast_abs]
  exact h

private lemma qEqB_iff (x y : QEnc) : qEqB x y = true ↔ evalQ x = evalQ y := by
  unfold qEqB evalQ
  have hx : (0 : ℝ) < (x.2 : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) < (y.2 : ℝ) + 1 := by positivity
  rw [decide_eq_true_eq, div_eq_div_iff hx.ne' hy.ne']
  constructor
  · intro h
    have hR : ((x.1 * (Int.ofNat y.2 + 1) : ℤ) : ℝ) = ((y.1 * (Int.ofNat x.2 + 1) : ℤ) : ℝ) := by
      exact_mod_cast h
    simpa [Int.ofNat_eq_natCast] using hR
  · intro h
    have hR : ((x.1 * (Int.ofNat y.2 + 1) : ℤ) : ℝ) = ((y.1 * (Int.ofNat x.2 + 1) : ℤ) : ℝ) := by
      simpa [Int.ofNat_eq_natCast] using h
    exact_mod_cast hR

private lemma qLtB_iff (x y : QEnc) : qLtB x y = true ↔ evalQ x < evalQ y := by
  unfold qLtB evalQ
  have hx : (0 : ℝ) < (x.2 : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) < (y.2 : ℝ) + 1 := by positivity
  rw [decide_eq_true_eq, div_lt_div_iff₀ hx hy]
  constructor
  · intro h
    have hR : ((x.1 * (Int.ofNat y.2 + 1) : ℤ) : ℝ) < ((y.1 * (Int.ofNat x.2 + 1) : ℤ) : ℝ) := by
      exact_mod_cast h
    simpa [Int.ofNat_eq_natCast] using hR
  · intro h
    have hR : ((x.1 * (Int.ofNat y.2 + 1) : ℤ) : ℝ) < ((y.1 * (Int.ofNat x.2 + 1) : ℤ) : ℝ) := by
      simpa [Int.ofNat_eq_natCast] using h
    exact_mod_cast hR

private lemma evalQ_qMax (x y : QEnc) : evalQ (qMax x y) = max (evalQ x) (evalQ y) := by
  unfold qMax
  by_cases h : qLtB x y = true
  · simp [h, max_eq_right (le_of_lt ((qLtB_iff x y).mp h))]
  · have h' : ¬ evalQ x < evalQ y := fun hlt => h ((qLtB_iff x y).mpr hlt)
    have hf : qLtB x y = false := Bool.eq_false_iff.mpr h
    simp [hf, max_eq_left (le_of_not_gt h')]

private def ratToQEnc (r : ℚ) : QEnc := (r.num, r.den - 1)

private lemma evalQ_ratToQEnc (r : ℚ) : evalQ (ratToQEnc r) = (r : ℝ) := by
  unfold evalQ ratToQEnc
  have hpos : 0 < r.den := r.pos
  have hden : ((r.den - 1 : ℕ) : ℝ) + 1 = (r.den : ℝ) := by
    have : (r.den - 1) + 1 = r.den := Nat.sub_add_cancel hpos
    exact_mod_cast this
  rw [hden, Rat.cast_def]

private lemma primrec_qOfInt : Primrec qOfInt :=
  Primrec.pair Primrec.id (Primrec.const 0)

private lemma primrec_qAdd : Primrec₂ qAdd := by
  show Primrec (fun p : QEnc × QEnc => qAdd p.1 p.2)
  unfold qAdd
  refine Primrec.pair ?_ ?_
  · exact primrec_int_add.comp
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
        (primrec_int_add.comp (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const (1 : ℤ))))
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_int_add.comp (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const (1 : ℤ))))
  · exact Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)

private lemma primrec_qNeg : Primrec qNeg :=
  Primrec.pair (primrec_int_neg.comp Primrec.fst) Primrec.snd

private lemma primrec_qSub : Primrec₂ qSub :=
  primrec_qAdd.comp Primrec.fst (primrec_qNeg.comp Primrec.snd)

private lemma primrec_qMul : Primrec₂ qMul :=
  Primrec.pair
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))

private lemma primrec_qAbs : Primrec qAbs :=
  Primrec.pair (primrec_int_ofNat.comp (primrec_int_natAbs.comp Primrec.fst)) Primrec.snd

private lemma primrec_qEqB : Primrec₂ qEqB :=
  (Primrec.eq.comp
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (primrec_int_add.comp (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1)))
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_add.comp (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)))).decide

private lemma primrec_qLtB : Primrec₂ qLtB :=
  primrec_int_ltB.comp
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (primrec_int_add.comp (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1)))
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_add.comp (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)))

private lemma primrec_qMax : Primrec₂ qMax :=
  Primrec.ite (Primrec.eq.comp primrec_qLtB (Primrec.const true)) Primrec.snd Primrec.fst

/-! ### Section 2: Trailing-zero encoding, polynomials, derivatives, Lipschitz isolation -/

private def trailingZeros (cs : List ℤ) : ℕ :=
  cs.foldl (fun acc z => if z == 0 then acc + 1 else 0) 0

private def stripZeros (cs : List ℤ) : List ℤ :=
  cs.foldr (fun z acc => if acc.isEmpty && z == 0 then [] else z :: acc) []

private lemma primrec_trailingZeros : Primrec trailingZeros := by
  unfold trailingZeros
  have hstep : Primrec₂ (fun (_ : List ℤ) (q : ℕ × ℤ) => if q.2 == 0 then q.1 + 1 else 0) :=
    Primrec.ite
      (Primrec.eq.comp (primrec_beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ)))
        (Primrec.const true))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.const 0)
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

private lemma primrec_stripZeros : Primrec stripZeros := by
  unfold stripZeros
  have hstep0 : Primrec (fun p : List ℤ × ℤ × List ℤ =>
      if (decide (p.2.2 = []) && (p.2.1 == 0)) = true then ([] : List ℤ) else p.2.1 :: p.2.2) :=
    Primrec.ite
      (Primrec.eq.comp
        (primrec_bool_and.comp
          (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const ([] : List ℤ))).decide
          (primrec_beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const (0 : ℤ))))
        (Primrec.const true))
      (Primrec.const ([] : List ℤ))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have hstep : Primrec₂ (fun (_ : List ℤ) (q : ℤ × List ℤ) =>
      if q.2.isEmpty && q.1 == 0 then ([] : List ℤ) else q.1 :: q.2) :=
    Primrec.of_eq hstep0 fun p => by
      rcases p with ⟨_, z, acc⟩
      cases acc <;> simp
  exact Primrec.list_foldr Primrec.id (Primrec.const ([] : List ℤ)) hstep

private lemma trailingZeros_append_replicate (cs : List ℤ) (w : ℕ)
    (hlast : cs ≠ [] → cs.getLast? ≠ some 0) :
    trailingZeros (cs ++ List.replicate w 0) = w := by
  unfold trailingZeros
  rw [List.foldl_append]
  have hbase : cs.foldl (fun acc z => if z == 0 then acc + 1 else 0) 0 = 0 := by
    induction cs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x _ =>
      rw [List.foldl_append]
      have hx : x ≠ 0 := by
        intro hx0
        have hne : xs ++ [x] ≠ [] := by simp
        have hgl := hlast hne
        simp [hx0] at hgl
      simp [hx]
  rw [hbase]
  have hrep : ∀ k a, (List.replicate k (0 : ℤ)).foldl (fun acc z => if z == 0 then acc + 1 else 0) a = a + k := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [List.replicate_succ, List.foldl_cons]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [ih (a + 1)]
      omega
  simpa using hrep w 0

private lemma stripZeros_replicate_zero (w : ℕ) : stripZeros (List.replicate w 0) = [] := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold stripZeros at ih ⊢
    rw [List.replicate_succ, List.foldr_cons, ih]
    rfl

private lemma stripZeros_append_replicate (cs : List ℤ) (w : ℕ)
    (hlast : cs ≠ [] → cs.getLast? ≠ some 0) :
    stripZeros (cs ++ List.replicate w 0) = cs := by
  unfold stripZeros
  rw [List.foldr_append]
  have hrep := stripZeros_replicate_zero w
  unfold stripZeros at hrep
  rw [hrep]
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x _ =>
    rw [List.foldr_append]
    have hx : x ≠ 0 := by
      intro hx0
      have hne : xs ++ [x] ≠ [] := by simp
      have hgl := hlast hne
      simp [hx0] at hgl
    have hxstep : ([x] : List ℤ).foldr (fun z acc => if acc.isEmpty && z == 0 then [] else z :: acc) [] = [x] := by
      simp [hx]
    rw [hxstep]
    have hnonempty : ∀ ys : List ℤ, ∀ acc : List ℤ, acc ≠ [] →
        ys.foldr (fun z a => if a.isEmpty && z == 0 then [] else z :: a) acc = ys ++ acc := by
      intro ys
      induction ys with
      | nil => intro acc _; rfl
      | cons y ys ih =>
        intro acc hacc
        simp only [List.foldr_cons, List.cons_append]
        rw [ih acc hacc]
        have hne : (ys ++ acc).isEmpty = false := by
          cases ys with
          | nil => cases acc with | nil => exact absurd rfl hacc | cons _ _ => rfl
          | cons _ _ => rfl
        simp [hne]
    exact hnonempty xs [x] (by simp)

private lemma evalPoly_nil (x : ℝ) : evalPoly [] x = 0 := by
  simp [evalPoly]

private lemma evalPoly_cons (c : ℤ) (cs : List ℤ) (x : ℝ) :
    evalPoly (c :: cs) x = (c : ℝ) + x * evalPoly cs x := by
  unfold evalPoly
  have hzip : (c :: cs).zipIdx = (c, 0) :: cs.zipIdx.map (fun p => (p.1, p.2 + 1)) := by
    have hgen : ∀ (l : List ℤ) (k : ℕ), l.zipIdx (k + 1) = (l.zipIdx k).map (fun p => (p.1, p.2 + 1)) := by
      intro l
      induction l with
      | nil => intro k; rfl
      | cons a l ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons, ih]
    simpa [List.zipIdx_cons] using hgen cs 0
  rw [hzip, List.map_cons, List.sum_cons, pow_zero, mul_one, List.map_map]
  congr 1
  have hmap : cs.zipIdx.map ((fun p : ℤ × ℕ => (p.1 : ℝ) * x ^ p.2) ∘ fun p => (p.1, p.2 + 1)) =
      (cs.zipIdx.map fun p => (p.1 : ℝ) * x ^ p.2).map (fun y => x * y) := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, pow_succ]
    ring
  rw [hmap, List.sum_map_mul_left, List.map_id']

private lemma evalPoly_stripZeros (cs : List ℤ) (x : ℝ) :
    evalPoly (stripZeros cs) x = evalPoly cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change evalPoly (if (stripZeros cs).isEmpty && c == 0 then [] else c :: stripZeros cs) x =
      evalPoly (c :: cs) x
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨hempty, rfl⟩
      rw [hempty] at ih
      simp [evalPoly_nil, evalPoly_cons, ← ih]
    · simp [evalPoly_cons, ih]

private lemma any_ne_zero_stripZeros (cs : List ℤ) :
    (stripZeros cs).any (· ≠ 0) = cs.any (· ≠ 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (if (stripZeros cs).isEmpty && c == 0 then [] else c :: stripZeros cs).any (· ≠ 0) =
      (c :: cs).any (· ≠ 0)
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨hempty, rfl⟩
      rw [hempty] at ih
      rw [List.any_cons, ← ih]
      simp
    · rw [List.any_cons, List.any_cons, ih]

private lemma representsAlg_stripZeros (a : AlgEnc) (x : ℝ) :
    RepresentsAlg (stripZeros a.1, a.2) x ↔ RepresentsAlg a x := by
  simp only [RepresentsAlg, any_ne_zero_stripZeros, evalPoly_stripZeros]

/-! #### QPoly operations -/

private abbrev QPoly := List QEnc

private noncomputable def qpEval : QPoly → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => evalQ c + x * qpEval cs x

private noncomputable def qpAbsEval : QPoly → ℝ → ℝ
  | [], _ => 0
  | c :: cs, B => |evalQ c| + B * qpAbsEval cs B

private def qpEvalQ (p : QPoly) (q : QEnc) : QEnc :=
  p.foldr (fun c acc => qAdd c (qMul q acc)) qZero

private def qpAbsEvalQ (p : QPoly) (B : QEnc) : QEnc :=
  p.foldr (fun c acc => qAdd (qAbs c) (qMul B acc)) qZero

private def zToQPoly (cs : List ℤ) : QPoly := cs.map qOfInt

private def qpConst (c : QEnc) : QPoly := [c]

private def qpAdd (p q : QPoly) : QPoly :=
  (List.range (max p.length q.length)).map fun i => qAdd (p.getD i qZero) (q.getD i qZero)

private def qpNeg (p : QPoly) : QPoly := p.map qNeg

private def qpSub (p q : QPoly) : QPoly := qpAdd p (qpNeg q)

private def qpMul (p q : QPoly) : QPoly :=
  p.foldr (fun c acc => qpAdd (q.map (qMul c)) (qZero :: acc)) []

private def qpEqB (p q : QPoly) : Bool :=
  (List.range (max p.length q.length)).all fun i => qEqB (p.getD i qZero) (q.getD i qZero)

private def qpDeriv : QPoly → QPoly
  | [] => []
  | _ :: cs => qpAdd cs (qZero :: qpDeriv cs)

private def qpComposeZ (cs : List ℤ) (g : QPoly) : QPoly :=
  cs.foldr (fun c acc => qpAdd [qOfInt c] (qpMul g acc)) []

private lemma evalQ_qpEvalQ (p : QPoly) (q : QEnc) :
    evalQ (qpEvalQ p q) = qpEval p (evalQ q) := by
  induction p with
  | nil => simp [qpEvalQ, qpEval, evalQ_qZero]
  | cons c cs ih =>
    change evalQ (qAdd c (qMul q (qpEvalQ cs q))) = evalQ c + evalQ q * qpEval cs (evalQ q)
    rw [evalQ_qAdd, evalQ_qMul, ih]

private lemma evalQ_qpAbsEvalQ (p : QPoly) (B : QEnc) :
    evalQ (qpAbsEvalQ p B) = qpAbsEval p (evalQ B) := by
  induction p with
  | nil => simp [qpAbsEvalQ, qpAbsEval, evalQ_qZero]
  | cons c cs ih =>
    change evalQ (qAdd (qAbs c) (qMul B (qpAbsEvalQ cs B))) = |evalQ c| + evalQ B * qpAbsEval cs (evalQ B)
    rw [evalQ_qAdd, evalQ_qAbs, evalQ_qMul, ih]

private lemma qpEval_zToQPoly (cs : List ℤ) (x : ℝ) :
    qpEval (zToQPoly cs) x = evalPoly cs x := by
  induction cs with
  | nil => simp [zToQPoly, qpEval, evalPoly_nil]
  | cons c cs ih =>
    change evalQ (qOfInt c) + x * qpEval (zToQPoly cs) x = evalPoly (c :: cs) x
    rw [evalQ_qOfInt, ih, evalPoly_cons]

private lemma qpEval_sum_getD (p : QPoly) (n : ℕ) (hn : p.length ≤ n) (x : ℝ) :
    qpEval p x = ∑ i ∈ Finset.range n, evalQ (p.getD i qZero) * x ^ i := by
  induction p generalizing n with
  | nil =>
    simp [qpEval, evalQ_qZero]
  | cons c cs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [qpEval, Finset.sum_range_succ', pow_zero, mul_one]
      have hn' : cs.length ≤ n := by simpa using hn
      rw [ih n hn', Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pow_succ]; ring

private lemma qpEval_qpAdd (p q : QPoly) (x : ℝ) :
    qpEval (qpAdd p q) x = qpEval p x + qpEval q x := by
  set n := max p.length q.length
  have hlen : (qpAdd p q).length = n := by simp [qpAdd, n]
  rw [qpEval_sum_getD (qpAdd p q) n (le_of_eq hlen),
      qpEval_sum_getD p n (le_max_left _ _),
      qpEval_sum_getD q n (le_max_right _ _),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.mp hi
  have hget : (qpAdd p q).getD i qZero = qAdd (p.getD i qZero) (q.getD i qZero) := by
    simp [qpAdd, List.getD_eq_getElem?_getD, hi', n]
  rw [hget, evalQ_qAdd, add_mul]

private lemma qpEval_qpNeg (p : QPoly) (x : ℝ) :
    qpEval (qpNeg p) x = -qpEval p x := by
  induction p with
  | nil => simp [qpNeg, qpEval]
  | cons c cs ih =>
    change evalQ (qNeg c) + x * qpEval (qpNeg cs) x = -(evalQ c + x * qpEval cs x)
    rw [evalQ_qNeg, ih]; ring

private lemma qpEval_qpSub (p q : QPoly) (x : ℝ) :
    qpEval (qpSub p q) x = qpEval p x - qpEval q x := by
  simp [qpSub, qpEval_qpAdd, qpEval_qpNeg, sub_eq_add_neg]

private lemma qpEval_map_qMul (c : QEnc) (q : QPoly) (x : ℝ) :
    qpEval (q.map (qMul c)) x = evalQ c * qpEval q x := by
  induction q with
  | nil => simp [qpEval]
  | cons d ds ih => simp [qpEval, evalQ_qMul, ih]; ring

private lemma qpEval_qpMul (p q : QPoly) (x : ℝ) :
    qpEval (qpMul p q) x = qpEval p x * qpEval q x := by
  induction p with
  | nil => simp [qpMul, qpEval]
  | cons c cs ih =>
    simp only [qpMul, List.foldr_cons, qpEval]
    rw [qpEval_qpAdd, qpEval_map_qMul, qpEval, evalQ_qZero, zero_add]
    change evalQ c * qpEval q x + x * qpEval (qpMul cs q) x = _
    rw [ih]; ring

private lemma qpEval_qpConst (c : QEnc) (x : ℝ) : qpEval (qpConst c) x = evalQ c := by
  simp [qpConst, qpEval]

private lemma qpEval_qpComposeZ (cs : List ℤ) (g : QPoly) (x : ℝ) :
    qpEval (qpComposeZ cs g) x = evalPoly cs (qpEval g x) := by
  induction cs with
  | nil => simp [qpComposeZ, qpEval, evalPoly_nil]
  | cons c cs ih =>
    simp only [qpComposeZ, List.foldr_cons]
    rw [qpEval_qpAdd, qpEval, qpEval, evalQ_qOfInt, mul_zero, add_zero, qpEval_qpMul]
    change (c : ℝ) + qpEval g x * qpEval (qpComposeZ cs g) x = evalPoly (c :: cs) (qpEval g x)
    rw [ih, evalPoly_cons]

private lemma qpEqB_sound {p q : QPoly} (h : qpEqB p q = true) (x : ℝ) :
    qpEval p x = qpEval q x := by
  set n := max p.length q.length
  rw [qpEval_sum_getD p n (le_max_left _ _), qpEval_sum_getD q n (le_max_right _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.mp hi
  have hall := List.all_eq_true.mp h i (List.mem_range.mpr hi')
  rw [(qEqB_iff _ _).mp hall]

private lemma hasDerivAt_qpEval (p : QPoly) (x : ℝ) :
    HasDerivAt (qpEval p) (qpEval (qpDeriv p) x) x := by
  induction p with
  | nil =>
    simpa [qpEval, qpDeriv] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    have h1 : HasDerivAt (fun t => evalQ c + t * qpEval cs t)
        (0 + (1 * qpEval cs x + x * qpEval (qpDeriv cs) x)) x :=
      (hasDerivAt_const x (evalQ c)).add ((hasDerivAt_id x).mul ih)
    have hfun : (fun t => evalQ c + t * qpEval cs t) = qpEval (c :: cs) := rfl
    have hval : 0 + (1 * qpEval cs x + x * qpEval (qpDeriv cs) x) = qpEval (qpDeriv (c :: cs)) x := by
      change _ = qpEval (qpAdd cs (qZero :: qpDeriv cs)) x
      rw [qpEval_qpAdd, qpEval, evalQ_qZero]
      ring
    rwa [hfun, hval] at h1

private lemma continuous_qpEval (p : QPoly) : Continuous (qpEval p) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_qpEval p x).continuousAt

private lemma abs_qpEval_le (p : QPoly) {x B : ℝ} (hx : |x| ≤ B) :
    |qpEval p x| ≤ qpAbsEval p B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg x) hx
  induction p with
  | nil => simp [qpEval, qpAbsEval]
  | cons c cs ih =>
    simp only [qpEval, qpAbsEval]
    calc |evalQ c + x * qpEval cs x|
        ≤ |evalQ c| + |x * qpEval cs x| := abs_add_le _ _
      _ = |evalQ c| + |x| * |qpEval cs x| := by rw [abs_mul]
      _ ≤ |evalQ c| + B * qpAbsEval cs B := by gcongr

private lemma qpAbsEval_nonneg (p : QPoly) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ qpAbsEval p B :=
  le_trans (abs_nonneg (qpEval p 0)) (abs_qpEval_le p (by simpa using hB))

private lemma abs_qpEval_sub_le (p : QPoly) {lo hi s t : ℝ}
    (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) :
    |qpEval p t - qpEval p s| ≤ |t - s| * qpAbsEval (qpDeriv p) (max |lo| |hi|) := by
  set B := max |lo| |hi|
  have hB_ge : ∀ u ∈ Set.Icc lo hi, |u| ≤ B := by
    intro u hu
    rw [abs_le]
    have h1 : -B ≤ lo := by
      have : -|lo| ≤ lo := neg_abs_le lo
      linarith [le_max_left |lo| |hi|]
    have h2 : hi ≤ B := le_trans (le_abs_self hi) (le_max_right |lo| |hi|)
    exact ⟨le_trans h1 hu.1, le_trans hu.2 h2⟩
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (qpEval p) (qpEval (qpDeriv p)) hlt
      (continuous_qpEval p).continuousOn (fun x _ => hasDerivAt_qpEval p x)
    have hts : t - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heq : qpEval p t - qpEval p s = qpEval (qpDeriv p) c * (t - s) := by
      rw [hslope, div_mul_cancel₀ _ hts]
    rw [heq, abs_mul, mul_comm]
    have hcIcc : c ∈ Set.Icc lo hi := ⟨le_trans hs.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) ht.2⟩
    gcongr
    exact abs_qpEval_le (qpDeriv p) (hB_ge c hcIcc)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (qpEval p) (qpEval (qpDeriv p)) hgt
      (continuous_qpEval p).continuousOn (fun x _ => hasDerivAt_qpEval p x)
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have heq : qpEval p s - qpEval p t = qpEval (qpDeriv p) c * (s - t) := by
      rw [hslope, div_mul_cancel₀ _ hst]
    rw [abs_sub_comm, heq, abs_mul, abs_sub_comm, mul_comm]
    have hcIcc : c ∈ Set.Icc lo hi := ⟨le_trans ht.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hs.2⟩
    gcongr
    exact abs_qpEval_le (qpDeriv p) (hB_ge c hcIcc)

/-! #### Root isolation and sign checks -/

private def algPosB (lo hi : QEnc) (g : QPoly) : Bool :=
  let B := qMax (qAbs lo) (qAbs hi)
  let eps := qMul (qSub hi lo) (qpAbsEvalQ (qpDeriv g) B)
  qLtB eps (qpEvalQ g lo)

private def algNeZeroB (lo hi : QEnc) (g : QPoly) : Bool :=
  algPosB lo hi g || algPosB lo hi (qpNeg g)

private def algZeroB (M : QPoly) (g q : QPoly) : Bool :=
  qpEqB g (qpMul q M)

private def algNonnegB (M : QPoly) (lo hi : QEnc) (g : QPoly) (wit : Option QPoly) : Bool :=
  Option.casesOn wit (algPosB lo hi g) (fun q => algZeroB M g q)

private def algInIooB (lo hi a b : QEnc) (g : QPoly) : Bool :=
  algPosB lo hi (qpSub g (qpConst a)) && algPosB lo hi (qpSub (qpConst b) g)

private def algAbsSign (lo hi : QEnc) (g : QPoly) : QPoly :=
  if algPosB lo hi g then g else qpNeg g

private def isoCheckB (cs : List ℤ) (lo hi : QEnc) : Bool :=
  let p := zToQPoly cs
  let dp := qpDeriv p
  cs.any (· ≠ 0) &&
  qLtB lo hi &&
  qLtB (qMul (qpEvalQ p lo) (qpEvalQ p hi)) qZero &&
  algNeZeroB lo hi dp

private lemma algPosB_sound {lo hi : QEnc} {g : QPoly} (h : algPosB lo hi g = true)
    {x : ℝ} (hx : x ∈ Set.Icc (evalQ lo) (evalQ hi)) :
    0 < qpEval g x := by
  unfold algPosB at h
  rw [qLtB_iff, evalQ_qMul, evalQ_qSub, evalQ_qpAbsEvalQ, evalQ_qMax, evalQ_qAbs, evalQ_qAbs,
    evalQ_qpEvalQ] at h
  have hlip := abs_qpEval_sub_le g (lo := evalQ lo) (hi := evalQ hi)
    ⟨le_rfl, le_trans hx.1 hx.2⟩ hx
  have hle : |x - evalQ lo| ≤ evalQ hi - evalQ lo := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  have hnonneg : 0 ≤ qpAbsEval (qpDeriv g) (max |evalQ lo| |evalQ hi|) :=
    qpAbsEval_nonneg _ (le_trans (abs_nonneg _) (le_max_left _ _))
  have hbound : |qpEval g x - qpEval g (evalQ lo)| ≤
      (evalQ hi - evalQ lo) * qpAbsEval (qpDeriv g) (max |evalQ lo| |evalQ hi|) :=
    le_trans hlip (mul_le_mul_of_nonneg_right hle hnonneg)
  have hsub := neg_le_of_abs_le hbound
  linarith

private lemma algNeZeroB_sound {lo hi : QEnc} {g : QPoly} (h : algNeZeroB lo hi g = true)
    {x : ℝ} (hx : x ∈ Set.Icc (evalQ lo) (evalQ hi)) :
    qpEval g x ≠ 0 := by
  unfold algNeZeroB at h
  rcases Bool.or_eq_true_iff.mp h with hpos | hneg
  · exact (algPosB_sound hpos hx).ne'
  · have := algPosB_sound hneg hx
    rw [qpEval_qpNeg] at this
    linarith

private lemma algZeroB_sound {M g q : QPoly} {α : ℝ} (hM : qpEval M α = 0)
    (h : algZeroB M g q = true) : qpEval g α = 0 := by
  have heq := qpEqB_sound h α
  rw [qpEval_qpMul, hM, mul_zero] at heq
  exact heq

private lemma algNonnegB_sound {M g : QPoly} {lo hi : QEnc} {wit : Option QPoly} {α : ℝ}
    (hM : qpEval M α = 0) (hα : α ∈ Set.Icc (evalQ lo) (evalQ hi))
    (h : algNonnegB M lo hi g wit = true) : 0 ≤ qpEval g α := by
  cases wit with
  | none => exact le_of_lt (algPosB_sound h hα)
  | some q => exact le_of_eq (algZeroB_sound hM h).symm

private lemma algInIooB_sound {lo hi a b : QEnc} {g : QPoly} {α : ℝ}
    (hα : α ∈ Set.Icc (evalQ lo) (evalQ hi)) (h : algInIooB lo hi a b g = true) :
    qpEval g α ∈ Set.Icc (evalQ a) (evalQ b) := by
  unfold algInIooB at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  have ha := algPosB_sound h1 hα
  have hb := algPosB_sound h2 hα
  rw [qpEval_qpSub, qpEval_qpConst] at ha hb
  exact ⟨by linarith, by linarith⟩

private lemma algAbsSign_sound {lo hi : QEnc} {g : QPoly} {α : ℝ}
    (hα : α ∈ Set.Icc (evalQ lo) (evalQ hi)) (hne : algNeZeroB lo hi g = true) :
    qpEval (algAbsSign lo hi g) α = |qpEval g α| := by
  unfold algAbsSign
  by_cases hp : algPosB lo hi g = true
  · simp [hp, abs_of_pos (algPosB_sound hp hα)]
  · have hf : algPosB lo hi g = false := Bool.eq_false_iff.mpr hp
    have hn : algPosB lo hi (qpNeg g) = true := by
      unfold algNeZeroB at hne
      simpa [hf] using hne
    have hneg := algPosB_sound hn hα
    rw [qpEval_qpNeg] at hneg
    simp [hf, qpEval_qpNeg, abs_of_neg (by linarith : qpEval g α < 0)]

private lemma isoCheckB_sound {cs : List ℤ} {lo hi : QEnc} (h : isoCheckB cs lo hi = true) :
    ∃ x : ℝ, RepresentsAlg (cs, lo, hi) x := by
  unfold isoCheckB at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hany, hlt⟩, hprod⟩, hdp⟩
  have hltR : evalQ lo < evalQ hi := (qLtB_iff lo hi).mp hlt
  have hprodR : evalPoly cs (evalQ lo) * evalPoly cs (evalQ hi) < 0 := by
    rw [qLtB_iff, evalQ_qMul, evalQ_qZero, evalQ_qpEvalQ, evalQ_qpEvalQ,
      qpEval_zToQPoly, qpEval_zToQPoly] at hprod
    exact hprod
  have heq : evalPoly cs = qpEval (zToQPoly cs) := funext fun x => (qpEval_zToQPoly cs x).symm
  have hcont : ContinuousOn (evalPoly cs) (Set.Icc (evalQ lo) (evalQ hi)) := by
    rw [heq]; exact (continuous_qpEval _).continuousOn
  have hex : ∃ x ∈ Set.Icc (evalQ lo) (evalQ hi), evalPoly cs x = 0 := by
    by_cases hlo : evalPoly cs (evalQ lo) ≤ 0
    · have hhi : 0 ≤ evalPoly cs (evalQ hi) := by nlinarith
      exact intermediate_value_Icc (le_of_lt hltR) hcont ⟨hlo, hhi⟩
    · push Not at hlo
      have hhi : evalPoly cs (evalQ hi) ≤ 0 := by nlinarith
      exact intermediate_value_Icc' (le_of_lt hltR) hcont ⟨hhi, le_of_lt hlo⟩
  obtain ⟨x, hxIcc, hx0⟩ := hex
  refine ⟨x, hany, hltR, hxIcc, hx0, fun y hyIcc hy0 => ?_⟩
  by_contra hne
  have hrolle : ∀ u v : ℝ, u ∈ Set.Icc (evalQ lo) (evalQ hi) → v ∈ Set.Icc (evalQ lo) (evalQ hi) →
      u < v → evalPoly cs u = 0 → evalPoly cs v = 0 → False := by
    intro u v hu hv huv hu0 hv0
    have hcu : qpEval (zToQPoly cs) u = qpEval (zToQPoly cs) v := by
      rw [qpEval_zToQPoly, qpEval_zToQPoly, hu0, hv0]
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f := qpEval (zToQPoly cs))
      (f' := qpEval (qpDeriv (zToQPoly cs))) huv (continuous_qpEval _).continuousOn hcu
      (fun t _ => hasDerivAt_qpEval (zToQPoly cs) t)
    have hcIcc : c ∈ Set.Icc (evalQ lo) (evalQ hi) :=
      ⟨le_trans hu.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hv.2⟩
    exact algNeZeroB_sound hdp hcIcc hc0
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · exact hrolle y x hyIcc hxIcc hlt' hy0 hx0
  · exact hrolle x y hxIcc hyIcc hgt' hx0 hy0

/-! #### Completeness of algPosB and isoCheckB under interval shrinking -/

private lemma exists_delta_algPosB (g : QPoly) (α : ℝ) (hpos : 0 < qpEval g α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ lo hi : QEnc,
      evalQ lo < α → α < evalQ hi → evalQ hi - evalQ lo < δ → algPosB lo hi g = true := by
  set B := max |α - 1| |α + 1|
  set L := qpAbsEval (qpDeriv g) B
  have hL : 0 ≤ L := qpAbsEval_nonneg _ (le_trans (abs_nonneg _) (le_max_left _ _))
  set δ := min 1 (qpEval g α / (2 * (L + 1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos hpos (by linarith))
  refine ⟨δ, hδ, fun lo hi hlo hhi hdiff => ?_⟩
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ qpEval g α / (2 * (L + 1)) := min_le_right _ _
  have hlo_ge : α - 1 ≤ evalQ lo := by linarith
  have hhi_le : evalQ hi ≤ α + 1 := by linarith
  have hmax_le : max |evalQ lo| |evalQ hi| ≤ B := by
    apply max_le
    · rw [abs_le]
      have h1 : -B ≤ α - 1 := by linarith [neg_abs_le (α - 1), le_max_left |α - 1| |α + 1|]
      have h2 : α + 1 ≤ B := le_trans (le_abs_self _) (le_max_right |α - 1| |α + 1|)
      exact ⟨by linarith, by linarith⟩
    · rw [abs_le]
      have h1 : -B ≤ α - 1 := by linarith [neg_abs_le (α - 1), le_max_left |α - 1| |α + 1|]
      have h2 : α + 1 ≤ B := le_trans (le_abs_self _) (le_max_right |α - 1| |α + 1|)
      exact ⟨by linarith, by linarith⟩
  have hmono : ∀ p : QPoly, ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → qpAbsEval p r₁ ≤ qpAbsEval p r₂ := by
    intro p
    induction p with
    | nil => intro _ _ _ _; simp [qpAbsEval]
    | cons c cs ih =>
      intro r₁ r₂ hr₁ hle
      simp only [qpAbsEval]
      have hcs := ih r₁ r₂ hr₁ hle
      have h0 : 0 ≤ qpAbsEval cs r₁ := qpAbsEval_nonneg cs hr₁
      have hr₂ : 0 ≤ r₂ := le_trans hr₁ hle
      gcongr
  set L' := qpAbsEval (qpDeriv g) (max |evalQ lo| |evalQ hi|)
  have hL'_le : L' ≤ L := hmono (qpDeriv g) _ _ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax_le
  have hlip := abs_qpEval_sub_le g (lo := evalQ lo) (hi := evalQ hi)
    ⟨le_rfl, le_of_lt (lt_trans hlo hhi)⟩ ⟨le_of_lt hlo, le_of_lt hhi⟩
  have hαlo : |α - evalQ lo| ≤ evalQ hi - evalQ lo := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hlo))]; linarith
  have hL'0 : 0 ≤ L' := qpAbsEval_nonneg _ (le_trans (abs_nonneg _) (le_max_left _ _))
  have hdiff_bound : (evalQ hi - evalQ lo) * L' < qpEval g α / 2 := by
    have h1 : (evalQ hi - evalQ lo) * L' ≤ (evalQ hi - evalQ lo) * (L + 1) := by
      have : 0 ≤ evalQ hi - evalQ lo := by linarith
      nlinarith
    have h2 : (evalQ hi - evalQ lo) * (L + 1) < δ * (L + 1) := by nlinarith
    have h3 : δ * (L + 1) ≤ (qpEval g α / (2 * (L + 1))) * (L + 1) := by nlinarith
    have h4 : (qpEval g α / (2 * (L + 1))) * (L + 1) = qpEval g α / 2 := by
      field_simp [show L + 1 ≠ 0 by linarith]
    linarith
  have hsub : |qpEval g α - qpEval g (evalQ lo)| ≤ (evalQ hi - evalQ lo) * L' :=
    le_trans hlip (mul_le_mul_of_nonneg_right hαlo hL'0)
  have hglo : qpEval g α / 2 < qpEval g (evalQ lo) := by
    have := (abs_le.mp hsub).2
    linarith
  unfold algPosB
  rw [qLtB_iff, evalQ_qMul, evalQ_qSub, evalQ_qpAbsEvalQ, evalQ_qMax, evalQ_qAbs, evalQ_qAbs,
    evalQ_qpEvalQ]
  linarith

private lemma exists_delta_isoCheckB (cs : List ℤ) (x : ℝ)
    (hany : cs.any (· ≠ 0) = true)
    (hroot : evalPoly cs x = 0)
    (hderiv : qpEval (qpDeriv (zToQPoly cs)) x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ lo hi : QEnc,
      evalQ lo < x → x < evalQ hi → evalQ hi - evalQ lo < δ → isoCheckB cs lo hi = true := by
  set p := zToQPoly cs
  set dp := qpDeriv p
  have hne_or : 0 < qpEval dp x ∨ 0 < qpEval (qpNeg dp) x := by
    rcases lt_or_gt_of_ne hderiv with hlt | hgt
    · right; rw [qpEval_qpNeg]; linarith
    · left; exact hgt
  obtain ⟨δ, hδ, hdp_ok⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ lo hi : QEnc,
      evalQ lo < x → x < evalQ hi → evalQ hi - evalQ lo < δ → algNeZeroB lo hi dp = true := by
    rcases hne_or with hp | hn
    · obtain ⟨δ, hδ, h⟩ := exists_delta_algPosB dp x hp
      exact ⟨δ, hδ, fun lo hi hlo hhi hd => by simp [algNeZeroB, h lo hi hlo hhi hd]⟩
    · obtain ⟨δ, hδ, h⟩ := exists_delta_algPosB (qpNeg dp) x hn
      exact ⟨δ, hδ, fun lo hi hlo hhi hd => by simp [algNeZeroB, h lo hi hlo hhi hd]⟩
  refine ⟨δ, hδ, fun lo hi hlo hhi hd => ?_⟩
  have hdpB : algNeZeroB lo hi dp = true := hdp_ok lo hi hlo hhi hd
  have hprod : qpEval p (evalQ lo) * qpEval p (evalQ hi) < 0 := by
    have hpx : qpEval p x = 0 := by rw [qpEval_zToQPoly]; exact hroot
    obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope (qpEval p) (qpEval dp) hlo
      (continuous_qpEval p).continuousOn (fun t _ => hasDerivAt_qpEval p t)
    obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope (qpEval p) (qpEval dp) hhi
      (continuous_qpEval p).continuousOn (fun t _ => hasDerivAt_qpEval p t)
    have hc1I : c1 ∈ Set.Icc (evalQ lo) (evalQ hi) := ⟨le_of_lt hc1.1, le_of_lt (lt_trans hc1.2 hhi)⟩
    have hc2I : c2 ∈ Set.Icc (evalQ lo) (evalQ hi) := ⟨le_of_lt (lt_trans hlo hc2.1), le_of_lt hc2.2⟩
    have hlo_eq : qpEval p (evalQ lo) = -(qpEval dp c1 * (x - evalQ lo)) := by
      have hne : x - evalQ lo ≠ 0 := by linarith
      have : qpEval p x - qpEval p (evalQ lo) = qpEval dp c1 * (x - evalQ lo) := by
        rw [hs1, div_mul_cancel₀ _ hne]
      linarith
    have hhi_eq : qpEval p (evalQ hi) = qpEval dp c2 * (evalQ hi - x) := by
      have hne : evalQ hi - x ≠ 0 := by linarith
      have : qpEval p (evalQ hi) - qpEval p x = qpEval dp c2 * (evalQ hi - x) := by
        rw [hs2, div_mul_cancel₀ _ hne]
      linarith
    rw [hlo_eq, hhi_eq]
    have hsame : 0 < qpEval dp c1 * qpEval dp c2 := by
      unfold algNeZeroB at hdpB
      rcases Bool.or_eq_true_iff.mp hdpB with h1 | h2
      · exact mul_pos (algPosB_sound h1 hc1I) (algPosB_sound h1 hc2I)
      · have a1 := algPosB_sound h2 hc1I
        have a2 := algPosB_sound h2 hc2I
        rw [qpEval_qpNeg] at a1 a2
        nlinarith
    have hdx1 : 0 < x - evalQ lo := by linarith
    have hdx2 : 0 < evalQ hi - x := by linarith
    have hprod_pos : 0 < (qpEval dp c1 * qpEval dp c2) * ((x - evalQ lo) * (evalQ hi - x)) :=
      mul_pos hsame (mul_pos hdx1 hdx2)
    have hring : -(qpEval dp c1 * (x - evalQ lo)) * (qpEval dp c2 * (evalQ hi - x)) =
        -((qpEval dp c1 * qpEval dp c2) * ((x - evalQ lo) * (evalQ hi - x))) := by ring
    linarith
  unfold isoCheckB
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hany, (qLtB_iff lo hi).mpr (lt_trans hlo hhi)⟩, ?_⟩, hdpB⟩
  rw [qLtB_iff, evalQ_qMul, evalQ_qZero, evalQ_qpEvalQ, evalQ_qpEvalQ]
  exact hprod

/-! #### Primrec for QPoly and isolation checks -/

private lemma primrec_zToQPoly : Primrec zToQPoly := by
  unfold zToQPoly
  have h : Primrec₂ (fun (_ : List ℤ) (z : ℤ) => qOfInt z) := primrec_qOfInt.comp Primrec.snd
  exact Primrec.list_map Primrec.id h

private lemma primrec_qpEvalQ : Primrec₂ qpEvalQ := by
  show Primrec (fun p : QPoly × QEnc => qpEvalQ p.1 p.2)
  unfold qpEvalQ
  have hstep : Primrec₂ (fun (p : QPoly × QEnc) (q : QEnc × QEnc) => qAdd q.1 (qMul p.2 q.2)) :=
    primrec_qAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_qMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.fst (Primrec.const qZero) hstep

private lemma primrec_qpAbsEvalQ : Primrec₂ qpAbsEvalQ := by
  show Primrec (fun p : QPoly × QEnc => qpAbsEvalQ p.1 p.2)
  unfold qpAbsEvalQ
  have hstep : Primrec₂ (fun (p : QPoly × QEnc) (q : QEnc × QEnc) => qAdd (qAbs q.1) (qMul p.2 q.2)) :=
    primrec_qAdd.comp (primrec_qAbs.comp (Primrec.fst.comp Primrec.snd))
      (primrec_qMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.fst (Primrec.const qZero) hstep

private lemma primrec_qpConst : Primrec qpConst :=
  Primrec.list_cons.comp Primrec.id (Primrec.const ([] : QPoly))

private lemma primrec_qpAdd : Primrec₂ qpAdd := by
  show Primrec (fun p : QPoly × QPoly => qpAdd p.1 p.2)
  unfold qpAdd
  have hstep : Primrec₂ (fun (p : QPoly × QPoly) (i : ℕ) => qAdd (p.1.getD i qZero) (p.2.getD i qZero)) :=
    primrec_qAdd.comp
      ((Primrec.list_getD qZero).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD qZero).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_map
    (Primrec.list_range.comp (primrec_nat_max.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))) hstep

private lemma primrec_qpNeg : Primrec qpNeg := by
  unfold qpNeg
  have h : Primrec₂ (fun (_ : QPoly) (q : QEnc) => qNeg q) := primrec_qNeg.comp Primrec.snd
  exact Primrec.list_map Primrec.id h

private lemma primrec_qpSub : Primrec₂ qpSub :=
  primrec_qpAdd.comp Primrec.fst (primrec_qpNeg.comp Primrec.snd)

private lemma primrec_qpMul : Primrec₂ qpMul := by
  show Primrec (fun p : QPoly × QPoly => qpMul p.1 p.2)
  unfold qpMul
  have hscale : Primrec (fun x : (QPoly × QPoly) × (QEnc × QPoly) => x.1.2.map (qMul x.2.1)) := by
    have hmul : Primrec₂ (fun (x : (QPoly × QPoly) × (QEnc × QPoly)) (d : QEnc) => qMul x.2.1 d) :=
      primrec_qMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    exact Primrec.list_map (Primrec.snd.comp Primrec.fst) hmul
  have hstep : Primrec₂ (fun (p : QPoly × QPoly) (q : QEnc × QPoly) =>
      qpAdd (p.2.map (qMul q.1)) (qZero :: q.2)) :=
    primrec_qpAdd.comp hscale
      (Primrec.list_cons.comp (Primrec.const qZero) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.fst (Primrec.const ([] : QPoly)) hstep

private lemma primrec_qpEqB : Primrec₂ qpEqB := by
  show Primrec (fun p : QPoly × QPoly => qpEqB p.1 p.2)
  unfold qpEqB
  have hstep : Primrec₂ (fun (p : QPoly × QPoly) (i : ℕ) => qEqB (p.1.getD i qZero) (p.2.getD i qZero)) :=
    primrec_qEqB.comp
      ((Primrec.list_getD qZero).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD qZero).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact primrec_list_all_bool
    (Primrec.list_range.comp (primrec_nat_max.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))) hstep

private lemma primrec_qpDeriv : Primrec qpDeriv := by
  have hstep : Primrec₂ (fun (_ : QPoly) (q : QEnc × QPoly × QPoly) => qpAdd q.2.1 (qZero :: q.2.2)) :=
    primrec_qpAdd.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.const qZero)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h : Primrec (fun p : QPoly =>
      List.recOn (motive := fun _ => QPoly) p ([] : QPoly) fun _ cs ih => qpAdd cs (qZero :: ih)) :=
    Primrec.list_rec Primrec.id (Primrec.const ([] : QPoly)) hstep
  refine h.of_eq fun p => ?_
  induction p with
  | nil => rfl
  | cons c cs ih => dsimp only [qpDeriv]; rw [← ih]

private lemma primrec_qpComposeZ : Primrec₂ qpComposeZ := by
  show Primrec (fun p : List ℤ × QPoly => qpComposeZ p.1 p.2)
  unfold qpComposeZ
  have hstep : Primrec₂ (fun (p : List ℤ × QPoly) (q : ℤ × QPoly) =>
      qpAdd [qOfInt q.1] (qpMul p.2 q.2)) :=
    primrec_qpAdd.comp
      (primrec_qpConst.comp (primrec_qOfInt.comp (Primrec.fst.comp Primrec.snd)))
      (primrec_qpMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.fst (Primrec.const ([] : QPoly)) hstep

private lemma primrec_algPosB :
    Primrec (fun p : (QEnc × QEnc) × QPoly => algPosB p.1.1 p.1.2 p.2) := by
  unfold algPosB
  have hlo : Primrec (fun p : (QEnc × QEnc) × QPoly => p.1.1) := Primrec.fst.comp Primrec.fst
  have hhi : Primrec (fun p : (QEnc × QEnc) × QPoly => p.1.2) := Primrec.snd.comp Primrec.fst
  have hg : Primrec (fun p : (QEnc × QEnc) × QPoly => p.2) := Primrec.snd
  have hB : Primrec (fun p : (QEnc × QEnc) × QPoly => qMax (qAbs p.1.1) (qAbs p.1.2)) :=
    primrec_qMax.comp (primrec_qAbs.comp hlo) (primrec_qAbs.comp hhi)
  have heps := primrec_qMul.comp (primrec_qSub.comp hhi hlo)
    (primrec_qpAbsEvalQ.comp (primrec_qpDeriv.comp hg) hB)
  exact primrec_qLtB.comp heps (primrec_qpEvalQ.comp hg hlo)

private lemma primrec_algNeZeroB :
    Primrec (fun p : (QEnc × QEnc) × QPoly => algNeZeroB p.1.1 p.1.2 p.2) := by
  have h1 : Primrec (fun p : (QEnc × QEnc) × QPoly => algPosB p.1.1 p.1.2 p.2) := primrec_algPosB
  have h2 : Primrec (fun p : (QEnc × QEnc) × QPoly => algPosB p.1.1 p.1.2 (qpNeg p.2)) :=
    primrec_algPosB.comp (Primrec.pair Primrec.fst (primrec_qpNeg.comp Primrec.snd))
  exact (primrec_bool_or.comp h1 h2).of_eq fun _ => rfl

private lemma primrec_algZeroB :
    Primrec (fun p : QPoly × QPoly × QPoly => algZeroB p.1 p.2.1 p.2.2) := by
  have h : Primrec (fun p : QPoly × QPoly × QPoly => qpEqB p.2.1 (qpMul p.2.2 p.1)) :=
    primrec_qpEqB.comp (Primrec.fst.comp Primrec.snd)
      (primrec_qpMul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  exact h.of_eq fun _ => rfl

private lemma primrec_algPosB_comp {α : Type*} [Primcodable α]
    {lo hi : α → QEnc} {g : α → QPoly}
    (hlo : Primrec lo) (hhi : Primrec hi) (hg : Primrec g) :
    Primrec (fun a => algPosB (lo a) (hi a) (g a)) := by
  have h := primrec_algPosB.comp (Primrec.pair (Primrec.pair hlo hhi) hg)
  exact h

private lemma primrec_algNeZeroB_comp {α : Type*} [Primcodable α]
    {lo hi : α → QEnc} {g : α → QPoly}
    (hlo : Primrec lo) (hhi : Primrec hi) (hg : Primrec g) :
    Primrec (fun a => algNeZeroB (lo a) (hi a) (g a)) := by
  have h := primrec_algNeZeroB.comp (Primrec.pair (Primrec.pair hlo hhi) hg)
  exact h

private lemma primrec_algZeroB_comp {α : Type*} [Primcodable α]
    {M g q : α → QPoly} (hM : Primrec M) (hg : Primrec g) (hq : Primrec q) :
    Primrec (fun a => algZeroB (M a) (g a) (q a)) := by
  have h := primrec_algZeroB.comp (Primrec.pair hM (Primrec.pair hg hq))
  exact h

private lemma primrec_algNonnegB_comp {α : Type*} [Primcodable α]
    {M g : α → QPoly} {lo hi : α → QEnc} {w : α → Option QPoly}
    (hM : Primrec M) (hlo : Primrec lo) (hhi : Primrec hi) (hg : Primrec g) (hw : Primrec w) :
    Primrec (fun a => algNonnegB (M a) (lo a) (hi a) (g a) (w a)) := by
  have hf : Primrec (fun a => algPosB (lo a) (hi a) (g a)) := primrec_algPosB_comp hlo hhi hg
  have hgx : Primrec₂ (fun (a : α) (q : QPoly) => algZeroB (M a) (g a) q) :=
    primrec_algZeroB_comp (hM.comp Primrec.fst) (hg.comp Primrec.fst) Primrec.snd
  have h := Primrec.option_casesOn hw hf hgx
  exact h

private lemma primrec_algInIooB_comp {α : Type*} [Primcodable α]
    {lo hi a b : α → QEnc} {g : α → QPoly}
    (hlo : Primrec lo) (hhi : Primrec hi) (ha : Primrec a) (hb : Primrec b) (hg : Primrec g) :
    Primrec (fun x => algInIooB (lo x) (hi x) (a x) (b x) (g x)) := by
  have h1 := primrec_algPosB_comp hlo hhi (primrec_qpSub.comp hg (primrec_qpConst.comp ha))
  have h2 := primrec_algPosB_comp hlo hhi (primrec_qpSub.comp (primrec_qpConst.comp hb) hg)
  have h := primrec_bool_and.comp h1 h2
  exact h

private lemma primrec_algAbsSign :
    Primrec (fun p : (QEnc × QEnc) × QPoly => algAbsSign p.1.1 p.1.2 p.2) := by
  have h := Primrec.ite (Primrec.eq.comp primrec_algPosB (Primrec.const true))
    Primrec.snd (primrec_qpNeg.comp Primrec.snd)
  exact h

private lemma primrec_algAbsSign_comp {α : Type*} [Primcodable α]
    {lo hi : α → QEnc} {g : α → QPoly}
    (hlo : Primrec lo) (hhi : Primrec hi) (hg : Primrec g) :
    Primrec (fun a => algAbsSign (lo a) (hi a) (g a)) := by
  have h := primrec_algAbsSign.comp (Primrec.pair (Primrec.pair hlo hhi) hg)
  exact h

private lemma primrec_isoCheckB :
    Primrec (fun a : AlgEnc => isoCheckB a.1 a.2.1 a.2.2) := by
  have hcs : Primrec (fun a : AlgEnc => a.1) := Primrec.fst
  have hlo : Primrec (fun a : AlgEnc => a.2.1) := Primrec.fst.comp Primrec.snd
  have hhi : Primrec (fun a : AlgEnc => a.2.2) := Primrec.snd.comp Primrec.snd
  have hp : Primrec (fun a : AlgEnc => zToQPoly a.1) := primrec_zToQPoly.comp hcs
  have hne0 : Primrec₂ (fun (_ : AlgEnc) (z : ℤ) => decide (z ≠ 0)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const (0 : ℤ))).not.decide
  have hany : Primrec (fun a : AlgEnc => a.1.any (· ≠ 0)) :=
    primrec_list_any_bool hcs hne0
  have h1 := primrec_bool_and.comp hany (primrec_qLtB.comp hlo hhi)
  have hprod := primrec_qLtB.comp
    (primrec_qMul.comp (primrec_qpEvalQ.comp hp hlo) (primrec_qpEvalQ.comp hp hhi))
    (Primrec.const qZero)
  have hdp := primrec_algNeZeroB_comp hlo hhi (primrec_qpDeriv.comp hp)
  have h := primrec_bool_and.comp (primrec_bool_and.comp h1 hprod) hdp
  exact h



/-! ### Section 3: Witness structures, computable verifier, and Primrec proof -/

private structure PVec3 where
  x : QPoly
  y : QPoly
  z : QPoly

private def PVec3.equiv : PVec3 ≃ QPoly × QPoly × QPoly where
  toFun v := (v.x, v.y, v.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable PVec3 := Primcodable.ofEquiv _ PVec3.equiv

private structure PTet where
  v0 : PVec3
  v1 : PVec3
  v2 : PVec3
  v3 : PVec3

private def PTet.equiv : PTet ≃ PVec3 × PVec3 × PVec3 × PVec3 where
  toFun t := (t.v0, t.v1, t.v2, t.v3)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable PTet := Primcodable.ofEquiv _ PTet.equiv

private structure PMat3 where
  r0 : PVec3
  r1 : PVec3
  r2 : PVec3

private def PMat3.equiv : PMat3 ≃ PVec3 × PVec3 × PVec3 where
  toFun m := (m.r0, m.r1, m.r2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable PMat3 := Primcodable.ofEquiv _ PMat3.equiv

private abbrev AlgCtx := QPoly × QEnc × QEnc
private abbrev AlgNonnegWit := Option QPoly

private structure SepWit where
  n : PVec3
  c : QPoly
  w10 : AlgNonnegWit
  w11 : AlgNonnegWit
  w12 : AlgNonnegWit
  w13 : AlgNonnegWit
  w20 : AlgNonnegWit
  w21 : AlgNonnegWit
  w22 : AlgNonnegWit
  w23 : AlgNonnegWit

private def SepWit.equiv : SepWit ≃
    (PVec3 × QPoly) ×
    (AlgNonnegWit × AlgNonnegWit × AlgNonnegWit × AlgNonnegWit) ×
    (AlgNonnegWit × AlgNonnegWit × AlgNonnegWit × AlgNonnegWit) where
  toFun w := ((w.n, w.c), (w.w10, w.w11, w.w12, w.w13), (w.w20, w.w21, w.w22, w.w23))
  invFun p := ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2,
    p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable SepWit := Primcodable.ofEquiv _ SepWit.equiv

private abbrev PairwiseSepWit := List (List SepWit)

private structure BaryWit where
  l0 : QPoly
  l1 : QPoly
  l2 : QPoly
  l3 : QPoly
  wn0 : AlgNonnegWit
  wn1 : AlgNonnegWit
  wn2 : AlgNonnegWit
  wn3 : AlgNonnegWit
  wSum : QPoly
  wc : PVec3

private def BaryWit.equiv : BaryWit ≃
    (QPoly × QPoly × QPoly × QPoly) ×
    (AlgNonnegWit × AlgNonnegWit × AlgNonnegWit × AlgNonnegWit) ×
    (QPoly × PVec3) where
  toFun w := ((w.l0, w.l1, w.l2, w.l3), (w.wn0, w.wn1, w.wn2, w.wn3), (w.wSum, w.wc))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2,
    p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable BaryWit := Primcodable.ofEquiv _ BaryWit.equiv

private structure SubTetWit where
  idx : ℕ
  b0 : BaryWit
  b1 : BaryWit
  b2 : BaryWit
  b3 : BaryWit

private def SubTetWit.equiv : SubTetWit ≃ ℕ × BaryWit × BaryWit × BaryWit × BaryWit where
  toFun w := (w.idx, w.b0, w.b1, w.b2, w.b3)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable SubTetWit := Primcodable.ofEquiv _ SubTetWit.equiv

private structure CommonRefWit where
  cs : List PTet
  sepC : PairwiseSepWit
  subA : List SubTetWit
  subB : List SubTetWit
  qVolA : QPoly
  qVolB : QPoly

private def CommonRefWit.equiv : CommonRefWit ≃
    List PTet × PairwiseSepWit × List SubTetWit × List SubTetWit × QPoly × QPoly where
  toFun w := (w.cs, w.sepC, w.subA, w.subB, w.qVolA, w.qVolB)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable CommonRefWit := Primcodable.ofEquiv _ CommonRefWit.equiv

private structure PieceLinkWit where
  pTet : PTet
  qTet : PTet
  pR : PMat3
  qR : PMat3
  pB : PVec3
  qB : PVec3
  qOrtho : PMat3

private def PieceLinkWit.equiv : PieceLinkWit ≃
    (PTet × PTet) × (PMat3 × PMat3) × (PVec3 × PVec3) × PMat3 where
  toFun w := ((w.pTet, w.qTet), (w.pR, w.qR), (w.pB, w.qB), w.qOrtho)
  invFun p := ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable PieceLinkWit := Primcodable.ofEquiv _ PieceLinkWit.equiv

private structure Witness where
  mInt : List ℤ
  lo : QEnc
  hi : QEnc
  pWits : List PieceLinkWit
  sepP : PairwiseSepWit
  sepQ : PairwiseSepWit
  sepA : PairwiseSepWit
  sepAImg : PairwiseSepWit
  refP : CommonRefWit
  refQ : CommonRefWit

private def Witness.equiv : Witness ≃
    (List ℤ × QEnc × QEnc) ×
    List PieceLinkWit ×
    PairwiseSepWit × PairwiseSepWit × PairwiseSepWit × PairwiseSepWit ×
    CommonRefWit × CommonRefWit where
  toFun w := ((w.mInt, w.lo, w.hi), w.pWits, w.sepP, w.sepQ, w.sepA, w.sepAImg, w.refP, w.refQ)
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
    p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Primcodable Witness := Primcodable.ofEquiv _ Witness.equiv

private def defaultPVec3 : PVec3 := ⟨[], [], []⟩
private def defaultPTet : PTet := ⟨defaultPVec3, defaultPVec3, defaultPVec3, defaultPVec3⟩
private def defaultPMat3 : PMat3 := ⟨defaultPVec3, defaultPVec3, defaultPVec3⟩
private def defaultSepWit : SepWit :=
  ⟨defaultPVec3, [], none, none, none, none, none, none, none, none⟩
private def defaultBaryWit : BaryWit :=
  ⟨[], [], [], [], none, none, none, none, [], defaultPVec3⟩
private def defaultSubTetWit : SubTetWit :=
  ⟨0, defaultBaryWit, defaultBaryWit, defaultBaryWit, defaultBaryWit⟩
private def defaultPieceLinkWit : PieceLinkWit :=
  ⟨defaultPTet, defaultPTet, defaultPMat3, defaultPMat3, defaultPVec3, defaultPVec3, defaultPMat3⟩
private def defaultAlgEnc : AlgEnc := ([], qZero, qZero)
private def defaultCertItem : AlgTet × AlgIso :=
  ((fun _ _ => defaultAlgEnc), ((fun _ _ => defaultAlgEnc), (fun _ => defaultAlgEnc)))

private def pVec3At (v : PVec3) : Fin 3 → QPoly
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z

private def pTetAt (t : PTet) : Fin 4 → PVec3
  | 0 => t.v0
  | 1 => t.v1
  | 2 => t.v2
  | 3 => t.v3

private def pMat3At (R : PMat3) : Fin 3 → PVec3
  | 0 => R.r0
  | 1 => R.r1
  | 2 => R.r2

private noncomputable def evalPVec3 (v : PVec3) (α : ℝ) : R3 :=
  fun j => qpEval (pVec3At v j) α

private noncomputable def evalPTet (t : PTet) (α : ℝ) : RTet :=
  fun i => evalPVec3 (pTetAt t i) α

private noncomputable def evalPMat3 (R : PMat3) (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => qpEval (pVec3At (pMat3At R i) j) α

private def qTetToPTet (t : QTet) : PTet :=
  let v (i : Fin 4) : PVec3 := ⟨qpConst (t i 0), qpConst (t i 1), qpConst (t i 2)⟩
  ⟨v 0, v 1, v 2, v 3⟩

private def pVec3Sub (u v : PVec3) : PVec3 :=
  ⟨qpSub u.x v.x, qpSub u.y v.y, qpSub u.z v.z⟩

private def pVec3Dot (u v : PVec3) : QPoly :=
  qpAdd (qpAdd (qpMul u.x v.x) (qpMul u.y v.y)) (qpMul u.z v.z)

private def pDet3 (r0 r1 r2 : PVec3) : QPoly :=
  let m0 := qpMul r0.x (qpSub (qpMul r1.y r2.z) (qpMul r1.z r2.y))
  let m1 := qpMul r0.y (qpSub (qpMul r1.x r2.z) (qpMul r1.z r2.x))
  let m2 := qpMul r0.z (qpSub (qpMul r1.x r2.y) (qpMul r1.y r2.x))
  qpAdd (qpSub m0 m1) m2

private def pTetDet (t : PTet) : QPoly :=
  pDet3 (pVec3Sub t.v1 t.v0) (pVec3Sub t.v2 t.v0) (pVec3Sub t.v3 t.v0)

private def pApplyIsoVec (R : PMat3) (b v : PVec3) : PVec3 :=
  ⟨qpAdd (pVec3Dot R.r0 v) b.x, qpAdd (pVec3Dot R.r1 v) b.y, qpAdd (pVec3Dot R.r2 v) b.z⟩

private def pApplyIsoTet (R : PMat3) (b : PVec3) (t : PTet) : PTet :=
  ⟨pApplyIsoVec R b t.v0, pApplyIsoVec R b t.v1, pApplyIsoVec R b t.v2, pApplyIsoVec R b t.v3⟩

private def pSumAbsDet (lo hi : QEnc) (ts : List PTet) : QPoly :=
  ts.foldr (fun t acc => qpAdd (algAbsSign lo hi (pTetDet t)) acc) []

private def checkAlgLink (ctx : AlgCtx) (a : AlgEnc) (g q : QPoly) : Bool :=
  let cs := stripZeros a.1
  isoCheckB cs a.2.1 a.2.2 &&
  algInIooB ctx.2.1 ctx.2.2 a.2.1 a.2.2 g &&
  algZeroB ctx.1 (qpComposeZ cs g) q

private def checkVecLink (ctx : AlgCtx) (enc : Fin 3 → AlgEnc) (g q : PVec3) : Bool :=
  checkAlgLink ctx (enc 0) g.x q.x &&
  checkAlgLink ctx (enc 1) g.y q.y &&
  checkAlgLink ctx (enc 2) g.z q.z

private def checkTetLink (ctx : AlgCtx) (enc : AlgTet) (g q : PTet) : Bool :=
  checkVecLink ctx (enc 0) g.v0 q.v0 &&
  checkVecLink ctx (enc 1) g.v1 q.v1 &&
  checkVecLink ctx (enc 2) g.v2 q.v2 &&
  checkVecLink ctx (enc 3) g.v3 q.v3

private def checkMatLink (ctx : AlgCtx) (enc : Fin 3 → Fin 3 → AlgEnc) (g q : PMat3) : Bool :=
  checkVecLink ctx (enc 0) g.r0 q.r0 &&
  checkVecLink ctx (enc 1) g.r1 q.r1 &&
  checkVecLink ctx (enc 2) g.r2 q.r2

private def pCol (R : PMat3) : Fin 3 → PVec3
  | 0 => ⟨R.r0.x, R.r1.x, R.r2.x⟩
  | 1 => ⟨R.r0.y, R.r1.y, R.r2.y⟩
  | 2 => ⟨R.r0.z, R.r1.z, R.r2.z⟩

private def checkOrtho (M : QPoly) (R qO : PMat3) : Bool :=
  let c0 := pCol R 0
  let c1 := pCol R 1
  let c2 := pCol R 2
  algZeroB M (qpSub (pVec3Dot c0 c0) (qpConst qOne)) qO.r0.x &&
  algZeroB M (pVec3Dot c0 c1) qO.r0.y &&
  algZeroB M (pVec3Dot c0 c2) qO.r0.z &&
  algZeroB M (pVec3Dot c1 c0) qO.r1.x &&
  algZeroB M (qpSub (pVec3Dot c1 c1) (qpConst qOne)) qO.r1.y &&
  algZeroB M (pVec3Dot c1 c2) qO.r1.z &&
  algZeroB M (pVec3Dot c2 c0) qO.r2.x &&
  algZeroB M (pVec3Dot c2 c1) qO.r2.y &&
  algZeroB M (qpSub (pVec3Dot c2 c2) (qpConst qOne)) qO.r2.z

private def checkPieceLink (ctx : AlgCtx) (item : AlgTet × AlgIso) (w : PieceLinkWit) : Bool :=
  checkTetLink ctx item.1 w.pTet w.qTet &&
  checkMatLink ctx item.2.1 w.pR w.qR &&
  checkVecLink ctx item.2.2 w.pB w.qB &&
  checkOrtho ctx.1 w.pR w.qOrtho

private def checkSep (ctx : AlgCtx) (t1 t2 : PTet) (w : SepWit) : Bool :=
  (algNeZeroB ctx.2.1 ctx.2.2 w.n.x || algNeZeroB ctx.2.1 ctx.2.2 w.n.y || algNeZeroB ctx.2.1 ctx.2.2 w.n.z) &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 (qpSub w.c (pVec3Dot w.n t1.v0)) w.w10 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 (qpSub w.c (pVec3Dot w.n t1.v1)) w.w11 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 (qpSub w.c (pVec3Dot w.n t1.v2)) w.w12 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 (qpSub w.c (pVec3Dot w.n t1.v3)) w.w13 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 (qpSub (pVec3Dot w.n t2.v0) w.c) w.w20 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 (qpSub (pVec3Dot w.n t2.v1) w.c) w.w21 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 (qpSub (pVec3Dot w.n t2.v2) w.c) w.w22 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 (qpSub (pVec3Dot w.n t2.v3) w.c) w.w23

private def checkPairwiseSep (ctx : AlgCtx) (ts : List PTet) (ws : PairwiseSepWit) : Bool :=
  decide (ws.length = ts.length) &&
  (List.range ts.length).all fun i =>
    let row := ws.getD i []
    decide (row.length = ts.length) &&
    (List.range ts.length).all fun j =>
      !(decide (i < j)) ||
        checkSep ctx (ts.getD i defaultPTet) (ts.getD j defaultPTet) (row.getD j defaultSepWit)

private def pLinComb4 (l0 l1 l2 l3 a0 a1 a2 a3 : QPoly) : QPoly :=
  qpAdd (qpAdd (qpMul l0 a0) (qpMul l1 a1)) (qpAdd (qpMul l2 a2) (qpMul l3 a3))

private def checkBary (ctx : AlgCtx) (A : PTet) (v : PVec3) (w : BaryWit) : Bool :=
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 w.l0 w.wn0 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 w.l1 w.wn1 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 w.l2 w.wn2 &&
  algNonnegB ctx.1 ctx.2.1 ctx.2.2 w.l3 w.wn3 &&
  algZeroB ctx.1 (qpSub (qpAdd (qpAdd w.l0 w.l1) (qpAdd w.l2 w.l3)) (qpConst qOne)) w.wSum &&
  algZeroB ctx.1 (qpSub (pLinComb4 w.l0 w.l1 w.l2 w.l3 A.v0.x A.v1.x A.v2.x A.v3.x) v.x) w.wc.x &&
  algZeroB ctx.1 (qpSub (pLinComb4 w.l0 w.l1 w.l2 w.l3 A.v0.y A.v1.y A.v2.y A.v3.y) v.y) w.wc.y &&
  algZeroB ctx.1 (qpSub (pLinComb4 w.l0 w.l1 w.l2 w.l3 A.v0.z A.v1.z A.v2.z A.v3.z) v.z) w.wc.z

private def checkSubTet (ctx : AlgCtx) (As : List PTet) (C : PTet) (w : SubTetWit) : Bool :=
  let A := As.getD w.idx defaultPTet
  decide (w.idx < As.length) &&
  checkBary ctx A C.v0 w.b0 &&
  checkBary ctx A C.v1 w.b1 &&
  checkBary ctx A C.v2 w.b2 &&
  checkBary ctx A C.v3 w.b3

private def checkCommonRef (ctx : AlgCtx) (As Bs : List PTet) (ref : CommonRefWit) : Bool :=
  ref.cs.all (fun c => algNeZeroB ctx.2.1 ctx.2.2 (pTetDet c)) &&
  checkPairwiseSep ctx ref.cs ref.sepC &&
  decide (ref.subA.length = ref.cs.length) &&
  (List.range ref.cs.length).all (fun i =>
    checkSubTet ctx As (ref.cs.getD i defaultPTet) (ref.subA.getD i defaultSubTetWit)) &&
  decide (ref.subB.length = ref.cs.length) &&
  (List.range ref.cs.length).all (fun i =>
    checkSubTet ctx Bs (ref.cs.getD i defaultPTet) (ref.subB.getD i defaultSubTetWit)) &&
  algZeroB ctx.1 (qpSub (pSumAbsDet ctx.2.1 ctx.2.2 ref.cs) (pSumAbsDet ctx.2.1 ctx.2.2 As)) ref.qVolA &&
  algZeroB ctx.1 (qpSub (pSumAbsDet ctx.2.1 ctx.2.2 ref.cs) (pSumAbsDet ctx.2.1 ctx.2.2 Bs)) ref.qVolB

private def checkWithWitness (P Q : List QTet) (cert : List (AlgTet × AlgIso)) (W : Witness) : Bool :=
  let ctx : AlgCtx := (zToQPoly W.mInt, W.lo, W.hi)
  let Ps := P.map qTetToPTet
  let Qs := Q.map qTetToPTet
  let As := W.pWits.map (fun w => w.pTet)
  let AImgs := W.pWits.map (fun w => pApplyIsoTet w.pR w.pB w.pTet)
  isoCheckB W.mInt W.lo W.hi &&
  decide (W.pWits.length = cert.length) &&
  (List.range cert.length).all (fun i =>
    checkPieceLink ctx (cert.getD i defaultCertItem) (W.pWits.getD i defaultPieceLinkWit)) &&
  Ps.all (fun t => algNeZeroB W.lo W.hi (pTetDet t)) &&
  Qs.all (fun t => algNeZeroB W.lo W.hi (pTetDet t)) &&
  As.all (fun t => algNeZeroB W.lo W.hi (pTetDet t)) &&
  AImgs.all (fun t => algNeZeroB W.lo W.hi (pTetDet t)) &&
  checkPairwiseSep ctx Ps W.sepP &&
  checkPairwiseSep ctx Qs W.sepQ &&
  checkPairwiseSep ctx As W.sepA &&
  checkPairwiseSep ctx AImgs W.sepAImg &&
  checkCommonRef ctx As Ps W.refP &&
  checkCommonRef ctx AImgs Qs W.refQ

private def checkCert (inp : List QTet × List QTet × List (AlgTet × AlgIso)) : Bool :=
  Option.casesOn inp.2.2[0]?
    (decide (inp.1 = []) && decide (inp.2.1 = []))
    (fun c0 =>
      Option.casesOn (Encodable.decode (α := Witness) (trailingZeros (c0.1 0 0).1))
        false
        (fun W => checkWithWitness inp.1 inp.2.1 inp.2.2 W))

/-! #### Primrec proofs for Section 3 -/

private lemma primrec_PVec3_x : Primrec PVec3.x := Primrec.fst.comp (Primrec.of_equiv (e := PVec3.equiv))
private lemma primrec_PVec3_y : Primrec PVec3.y := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := PVec3.equiv)))
private lemma primrec_PVec3_z : Primrec PVec3.z := Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := PVec3.equiv)))
private lemma primrec_PVec3_mk {α : Type*} [Primcodable α] {x y z : α → QPoly}
    (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :
    Primrec (fun a => PVec3.mk (x a) (y a) (z a)) := by
  have h := (Primrec.of_equiv_symm (e := PVec3.equiv)).comp (Primrec.pair hx (Primrec.pair hy hz))
  exact h

private lemma primrec_PTet_v0 : Primrec PTet.v0 := Primrec.fst.comp (Primrec.of_equiv (e := PTet.equiv))
private lemma primrec_PTet_v1 : Primrec PTet.v1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := PTet.equiv)))
private lemma primrec_PTet_v2 : Primrec PTet.v2 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := PTet.equiv))))
private lemma primrec_PTet_v3 : Primrec PTet.v3 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := PTet.equiv))))
private lemma primrec_PTet_mk {α : Type*} [Primcodable α] {v0 v1 v2 v3 : α → PVec3}
    (h0 : Primrec v0) (h1 : Primrec v1) (h2 : Primrec v2) (h3 : Primrec v3) :
    Primrec (fun a => PTet.mk (v0 a) (v1 a) (v2 a) (v3 a)) := by
  have h := (Primrec.of_equiv_symm (e := PTet.equiv)).comp
    (Primrec.pair h0 (Primrec.pair h1 (Primrec.pair h2 h3)))
  exact h

private lemma primrec_PMat3_r0 : Primrec PMat3.r0 := Primrec.fst.comp (Primrec.of_equiv (e := PMat3.equiv))
private lemma primrec_PMat3_r1 : Primrec PMat3.r1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := PMat3.equiv)))
private lemma primrec_PMat3_r2 : Primrec PMat3.r2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := PMat3.equiv)))

private lemma primrec_SepWit_n : Primrec SepWit.n := Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := SepWit.equiv)))
private lemma primrec_SepWit_c : Primrec SepWit.c := Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := SepWit.equiv)))
private lemma primrec_SepWit_w10 : Primrec SepWit.w10 := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := SepWit.equiv))))
private lemma primrec_SepWit_w11 : Primrec SepWit.w11 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := SepWit.equiv)))))
private lemma primrec_SepWit_w12 : Primrec SepWit.w12 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := SepWit.equiv))))))
private lemma primrec_SepWit_w13 : Primrec SepWit.w13 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := SepWit.equiv))))))
private lemma primrec_SepWit_w20 : Primrec SepWit.w20 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := SepWit.equiv))))
private lemma primrec_SepWit_w21 : Primrec SepWit.w21 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := SepWit.equiv)))))
private lemma primrec_SepWit_w22 : Primrec SepWit.w22 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := SepWit.equiv))))))
private lemma primrec_SepWit_w23 : Primrec SepWit.w23 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := SepWit.equiv))))))

private lemma primrec_BaryWit_l0 : Primrec BaryWit.l0 := Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := BaryWit.equiv)))
private lemma primrec_BaryWit_l1 : Primrec BaryWit.l1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := BaryWit.equiv))))
private lemma primrec_BaryWit_l2 : Primrec BaryWit.l2 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := BaryWit.equiv)))))
private lemma primrec_BaryWit_l3 : Primrec BaryWit.l3 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := BaryWit.equiv)))))
private lemma primrec_BaryWit_wn0 : Primrec BaryWit.wn0 := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := BaryWit.equiv))))
private lemma primrec_BaryWit_wn1 : Primrec BaryWit.wn1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := BaryWit.equiv)))))
private lemma primrec_BaryWit_wn2 : Primrec BaryWit.wn2 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := BaryWit.equiv))))))
private lemma primrec_BaryWit_wn3 : Primrec BaryWit.wn3 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := BaryWit.equiv))))))
private lemma primrec_BaryWit_wSum : Primrec BaryWit.wSum := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := BaryWit.equiv))))
private lemma primrec_BaryWit_wc : Primrec BaryWit.wc := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := BaryWit.equiv))))

private lemma primrec_SubTetWit_idx : Primrec SubTetWit.idx := Primrec.fst.comp (Primrec.of_equiv (e := SubTetWit.equiv))
private lemma primrec_SubTetWit_b0 : Primrec SubTetWit.b0 := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := SubTetWit.equiv)))
private lemma primrec_SubTetWit_b1 : Primrec SubTetWit.b1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := SubTetWit.equiv))))
private lemma primrec_SubTetWit_b2 : Primrec SubTetWit.b2 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := SubTetWit.equiv)))))
private lemma primrec_SubTetWit_b3 : Primrec SubTetWit.b3 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := SubTetWit.equiv)))))

private lemma primrec_CommonRefWit_cs : Primrec CommonRefWit.cs := Primrec.fst.comp (Primrec.of_equiv (e := CommonRefWit.equiv))
private lemma primrec_CommonRefWit_sepC : Primrec CommonRefWit.sepC := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := CommonRefWit.equiv)))
private lemma primrec_CommonRefWit_subA : Primrec CommonRefWit.subA := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := CommonRefWit.equiv))))
private lemma primrec_CommonRefWit_subB : Primrec CommonRefWit.subB := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := CommonRefWit.equiv)))))
private lemma primrec_CommonRefWit_qVolA : Primrec CommonRefWit.qVolA := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := CommonRefWit.equiv))))))
private lemma primrec_CommonRefWit_qVolB : Primrec CommonRefWit.qVolB := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := CommonRefWit.equiv))))))

private lemma primrec_PieceLinkWit_pTet : Primrec PieceLinkWit.pTet := Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := PieceLinkWit.equiv)))
private lemma primrec_PieceLinkWit_qTet : Primrec PieceLinkWit.qTet := Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := PieceLinkWit.equiv)))
private lemma primrec_PieceLinkWit_pR : Primrec PieceLinkWit.pR := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := PieceLinkWit.equiv))))
private lemma primrec_PieceLinkWit_qR : Primrec PieceLinkWit.qR := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := PieceLinkWit.equiv))))
private lemma primrec_PieceLinkWit_pB : Primrec PieceLinkWit.pB := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := PieceLinkWit.equiv)))))
private lemma primrec_PieceLinkWit_qB : Primrec PieceLinkWit.qB := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := PieceLinkWit.equiv)))))
private lemma primrec_PieceLinkWit_qOrtho : Primrec PieceLinkWit.qOrtho := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := PieceLinkWit.equiv))))

private lemma primrec_Witness_mInt : Primrec Witness.mInt := Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := Witness.equiv)))
private lemma primrec_Witness_lo : Primrec Witness.lo := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := Witness.equiv))))
private lemma primrec_Witness_hi : Primrec Witness.hi := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := Witness.equiv))))
private lemma primrec_Witness_pWits : Primrec Witness.pWits := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := Witness.equiv)))
private lemma primrec_Witness_sepP : Primrec Witness.sepP := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Witness.equiv))))
private lemma primrec_Witness_sepQ : Primrec Witness.sepQ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Witness.equiv)))))
private lemma primrec_Witness_sepA : Primrec Witness.sepA := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Witness.equiv))))))
private lemma primrec_Witness_sepAImg : Primrec Witness.sepAImg := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Witness.equiv)))))))
private lemma primrec_Witness_refP : Primrec Witness.refP := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Witness.equiv))))))))
private lemma primrec_Witness_refQ : Primrec Witness.refQ := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Witness.equiv))))))))

private lemma primrec_qTetToPTet : Primrec qTetToPTet := by
  have hv (i : Fin 4) : Primrec (fun t : QTet => PVec3.mk (qpConst (t i 0)) (qpConst (t i 1)) (qpConst (t i 2))) := by
    have h0 : Primrec (fun t : QTet => t i 0) :=
      Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i)) (Primrec.const 0)
    have h1 : Primrec (fun t : QTet => t i 1) :=
      Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i)) (Primrec.const 1)
    have h2 : Primrec (fun t : QTet => t i 2) :=
      Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i)) (Primrec.const 2)
    exact primrec_PVec3_mk (primrec_qpConst.comp h0) (primrec_qpConst.comp h1) (primrec_qpConst.comp h2)
  exact primrec_PTet_mk (hv 0) (hv 1) (hv 2) (hv 3)

private lemma primrec_pVec3Sub : Primrec₂ pVec3Sub := by
  show Primrec (fun p : PVec3 × PVec3 => pVec3Sub p.1 p.2)
  exact primrec_PVec3_mk
    (primrec_qpSub.comp (primrec_PVec3_x.comp Primrec.fst) (primrec_PVec3_x.comp Primrec.snd))
    (primrec_qpSub.comp (primrec_PVec3_y.comp Primrec.fst) (primrec_PVec3_y.comp Primrec.snd))
    (primrec_qpSub.comp (primrec_PVec3_z.comp Primrec.fst) (primrec_PVec3_z.comp Primrec.snd))

private lemma primrec_pVec3Dot : Primrec₂ pVec3Dot := by
  show Primrec (fun p : PVec3 × PVec3 => pVec3Dot p.1 p.2)
  exact primrec_qpAdd.comp
    (primrec_qpAdd.comp
      (primrec_qpMul.comp (primrec_PVec3_x.comp Primrec.fst) (primrec_PVec3_x.comp Primrec.snd))
      (primrec_qpMul.comp (primrec_PVec3_y.comp Primrec.fst) (primrec_PVec3_y.comp Primrec.snd)))
    (primrec_qpMul.comp (primrec_PVec3_z.comp Primrec.fst) (primrec_PVec3_z.comp Primrec.snd))

private lemma primrec_pDet3 : Primrec (fun p : PVec3 × PVec3 × PVec3 => pDet3 p.1 p.2.1 p.2.2) := by
  have r0 : Primrec (fun p : PVec3 × PVec3 × PVec3 => p.1) := Primrec.fst
  have r1 : Primrec (fun p : PVec3 × PVec3 × PVec3 => p.2.1) := Primrec.fst.comp Primrec.snd
  have r2 : Primrec (fun p : PVec3 × PVec3 × PVec3 => p.2.2) := Primrec.snd.comp Primrec.snd
  have m0 := primrec_qpMul.comp (primrec_PVec3_x.comp r0)
    (primrec_qpSub.comp (primrec_qpMul.comp (primrec_PVec3_y.comp r1) (primrec_PVec3_z.comp r2))
      (primrec_qpMul.comp (primrec_PVec3_z.comp r1) (primrec_PVec3_y.comp r2)))
  have m1 := primrec_qpMul.comp (primrec_PVec3_y.comp r0)
    (primrec_qpSub.comp (primrec_qpMul.comp (primrec_PVec3_x.comp r1) (primrec_PVec3_z.comp r2))
      (primrec_qpMul.comp (primrec_PVec3_z.comp r1) (primrec_PVec3_x.comp r2)))
  have m2 := primrec_qpMul.comp (primrec_PVec3_z.comp r0)
    (primrec_qpSub.comp (primrec_qpMul.comp (primrec_PVec3_x.comp r1) (primrec_PVec3_y.comp r2))
      (primrec_qpMul.comp (primrec_PVec3_y.comp r1) (primrec_PVec3_x.comp r2)))
  have h := primrec_qpAdd.comp (primrec_qpSub.comp m0 m1) m2
  exact h

private lemma primrec_pTetDet : Primrec pTetDet := by
  have e0 := primrec_pVec3Sub.comp primrec_PTet_v1 primrec_PTet_v0
  have e1 := primrec_pVec3Sub.comp primrec_PTet_v2 primrec_PTet_v0
  have e2 := primrec_pVec3Sub.comp primrec_PTet_v3 primrec_PTet_v0
  have h := primrec_pDet3.comp (Primrec.pair e0 (Primrec.pair e1 e2))
  exact h

private lemma primrec_pApplyIsoVec :
    Primrec (fun p : PMat3 × PVec3 × PVec3 => pApplyIsoVec p.1 p.2.1 p.2.2) := by
  have hR : Primrec (fun p : PMat3 × PVec3 × PVec3 => p.1) := Primrec.fst
  have hb : Primrec (fun p : PMat3 × PVec3 × PVec3 => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : PMat3 × PVec3 × PVec3 => p.2.2) := Primrec.snd.comp Primrec.snd
  exact primrec_PVec3_mk
    (primrec_qpAdd.comp (primrec_pVec3Dot.comp (primrec_PMat3_r0.comp hR) hv) (primrec_PVec3_x.comp hb))
    (primrec_qpAdd.comp (primrec_pVec3Dot.comp (primrec_PMat3_r1.comp hR) hv) (primrec_PVec3_y.comp hb))
    (primrec_qpAdd.comp (primrec_pVec3Dot.comp (primrec_PMat3_r2.comp hR) hv) (primrec_PVec3_z.comp hb))

private lemma primrec_pApplyIsoTet :
    Primrec (fun p : PMat3 × PVec3 × PTet => pApplyIsoTet p.1 p.2.1 p.2.2) := by
  have hR : Primrec (fun p : PMat3 × PVec3 × PTet => p.1) := Primrec.fst
  have hb : Primrec (fun p : PMat3 × PVec3 × PTet => p.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun p : PMat3 × PVec3 × PTet => p.2.2) := Primrec.snd.comp Primrec.snd
  have f0 := primrec_pApplyIsoVec.comp (Primrec.pair hR (Primrec.pair hb (primrec_PTet_v0.comp ht)))
  have f1 := primrec_pApplyIsoVec.comp (Primrec.pair hR (Primrec.pair hb (primrec_PTet_v1.comp ht)))
  have f2 := primrec_pApplyIsoVec.comp (Primrec.pair hR (Primrec.pair hb (primrec_PTet_v2.comp ht)))
  have f3 := primrec_pApplyIsoVec.comp (Primrec.pair hR (Primrec.pair hb (primrec_PTet_v3.comp ht)))
  exact primrec_PTet_mk f0 f1 f2 f3

private lemma primrec_pSumAbsDet :
    Primrec (fun p : (QEnc × QEnc) × List PTet => pSumAbsDet p.1.1 p.1.2 p.2) := by
  have hstep : Primrec₂ (fun (p : (QEnc × QEnc) × List PTet) (q : PTet × QPoly) =>
      qpAdd (algAbsSign p.1.1 p.1.2 (pTetDet q.1)) q.2) :=
    primrec_qpAdd.comp
      (primrec_algAbsSign_comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (primrec_pTetDet.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr Primrec.snd (Primrec.const ([] : QPoly)) hstep
  exact h

private lemma primrec_checkAlgLink :
    Primrec (fun p : AlgCtx × AlgEnc × QPoly × QPoly => checkAlgLink p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hM : Primrec (fun p : AlgCtx × AlgEnc × QPoly × QPoly => p.1.1) := Primrec.fst.comp Primrec.fst
  have hlo : Primrec (fun p : AlgCtx × AlgEnc × QPoly × QPoly => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hhi : Primrec (fun p : AlgCtx × AlgEnc × QPoly × QPoly => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec (fun p : AlgCtx × AlgEnc × QPoly × QPoly => p.2.1) := Primrec.fst.comp Primrec.snd
  have hcs := primrec_stripZeros.comp (Primrec.fst.comp ha)
  have hg : Primrec (fun p : AlgCtx × AlgEnc × QPoly × QPoly => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun p : AlgCtx × AlgEnc × QPoly × QPoly => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h1 := primrec_isoCheckB.comp (Primrec.pair hcs (Primrec.snd.comp ha))
  have h2 := primrec_algInIooB_comp hlo hhi (Primrec.fst.comp (Primrec.snd.comp ha))
    (Primrec.snd.comp (Primrec.snd.comp ha)) hg
  have h3 := primrec_algZeroB_comp hM (primrec_qpComposeZ.comp hcs hg) hq
  have h := primrec_bool_and.comp (primrec_bool_and.comp h1 h2) h3
  exact h

private lemma primrec_checkVecLink :
    Primrec (fun p : AlgCtx × (Fin 3 → AlgEnc) × PVec3 × PVec3 =>
      checkVecLink p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hctx : Primrec (fun p : AlgCtx × (Fin 3 → AlgEnc) × PVec3 × PVec3 => p.1) := Primrec.fst
  have henc (k : Fin 3) : Primrec (fun p : AlgCtx × (Fin 3 → AlgEnc) × PVec3 × PVec3 => p.2.1 k) :=
    Primrec.fin_app.comp (Primrec.fst.comp Primrec.snd) (Primrec.const k)
  have hg : Primrec (fun p : AlgCtx × (Fin 3 → AlgEnc) × PVec3 × PVec3 => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun p : AlgCtx × (Fin 3 → AlgEnc) × PVec3 × PVec3 => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h0 := primrec_checkAlgLink.comp (Primrec.pair hctx (Primrec.pair (henc 0)
    (Primrec.pair (primrec_PVec3_x.comp hg) (primrec_PVec3_x.comp hq))))
  have h1 := primrec_checkAlgLink.comp (Primrec.pair hctx (Primrec.pair (henc 1)
    (Primrec.pair (primrec_PVec3_y.comp hg) (primrec_PVec3_y.comp hq))))
  have h2 := primrec_checkAlgLink.comp (Primrec.pair hctx (Primrec.pair (henc 2)
    (Primrec.pair (primrec_PVec3_z.comp hg) (primrec_PVec3_z.comp hq))))
  have h := primrec_bool_and.comp (primrec_bool_and.comp h0 h1) h2
  exact h

private lemma primrec_checkTetLink :
    Primrec (fun p : AlgCtx × AlgTet × PTet × PTet => checkTetLink p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hctx : Primrec (fun p : AlgCtx × AlgTet × PTet × PTet => p.1) := Primrec.fst
  have henc (k : Fin 4) : Primrec (fun p : AlgCtx × AlgTet × PTet × PTet => p.2.1 k) :=
    Primrec.fin_app.comp (Primrec.fst.comp Primrec.snd) (Primrec.const k)
  have hg : Primrec (fun p : AlgCtx × AlgTet × PTet × PTet => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun p : AlgCtx × AlgTet × PTet × PTet => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h0 := primrec_checkVecLink.comp (Primrec.pair hctx (Primrec.pair (henc 0)
    (Primrec.pair (primrec_PTet_v0.comp hg) (primrec_PTet_v0.comp hq))))
  have h1 := primrec_checkVecLink.comp (Primrec.pair hctx (Primrec.pair (henc 1)
    (Primrec.pair (primrec_PTet_v1.comp hg) (primrec_PTet_v1.comp hq))))
  have h2 := primrec_checkVecLink.comp (Primrec.pair hctx (Primrec.pair (henc 2)
    (Primrec.pair (primrec_PTet_v2.comp hg) (primrec_PTet_v2.comp hq))))
  have h3 := primrec_checkVecLink.comp (Primrec.pair hctx (Primrec.pair (henc 3)
    (Primrec.pair (primrec_PTet_v3.comp hg) (primrec_PTet_v3.comp hq))))
  have h := primrec_bool_and.comp (primrec_bool_and.comp (primrec_bool_and.comp h0 h1) h2) h3
  exact h

private lemma primrec_checkMatLink :
    Primrec (fun p : AlgCtx × (Fin 3 → Fin 3 → AlgEnc) × PMat3 × PMat3 =>
      checkMatLink p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hctx : Primrec (fun p : AlgCtx × (Fin 3 → Fin 3 → AlgEnc) × PMat3 × PMat3 => p.1) := Primrec.fst
  have henc (k : Fin 3) : Primrec (fun p : AlgCtx × (Fin 3 → Fin 3 → AlgEnc) × PMat3 × PMat3 => p.2.1 k) :=
    Primrec.fin_app.comp (Primrec.fst.comp Primrec.snd) (Primrec.const k)
  have hg : Primrec (fun p : AlgCtx × (Fin 3 → Fin 3 → AlgEnc) × PMat3 × PMat3 => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun p : AlgCtx × (Fin 3 → Fin 3 → AlgEnc) × PMat3 × PMat3 => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h0 := primrec_checkVecLink.comp (Primrec.pair hctx (Primrec.pair (henc 0)
    (Primrec.pair (primrec_PMat3_r0.comp hg) (primrec_PMat3_r0.comp hq))))
  have h1 := primrec_checkVecLink.comp (Primrec.pair hctx (Primrec.pair (henc 1)
    (Primrec.pair (primrec_PMat3_r1.comp hg) (primrec_PMat3_r1.comp hq))))
  have h2 := primrec_checkVecLink.comp (Primrec.pair hctx (Primrec.pair (henc 2)
    (Primrec.pair (primrec_PMat3_r2.comp hg) (primrec_PMat3_r2.comp hq))))
  have h := primrec_bool_and.comp (primrec_bool_and.comp h0 h1) h2
  exact h

private lemma primrec_pCol (j : Fin 3) : Primrec (fun R : PMat3 => pCol R j) := by
  fin_cases j
  · exact primrec_PVec3_mk (primrec_PVec3_x.comp primrec_PMat3_r0)
      (primrec_PVec3_x.comp primrec_PMat3_r1) (primrec_PVec3_x.comp primrec_PMat3_r2)
  · exact primrec_PVec3_mk (primrec_PVec3_y.comp primrec_PMat3_r0)
      (primrec_PVec3_y.comp primrec_PMat3_r1) (primrec_PVec3_y.comp primrec_PMat3_r2)
  · exact primrec_PVec3_mk (primrec_PVec3_z.comp primrec_PMat3_r0)
      (primrec_PVec3_z.comp primrec_PMat3_r1) (primrec_PVec3_z.comp primrec_PMat3_r2)

private lemma primrec_checkOrtho :
    Primrec (fun p : QPoly × PMat3 × PMat3 => checkOrtho p.1 p.2.1 p.2.2) := by
  have hM : Primrec (fun p : QPoly × PMat3 × PMat3 => p.1) := Primrec.fst
  have hR : Primrec (fun p : QPoly × PMat3 × PMat3 => p.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun p : QPoly × PMat3 × PMat3 => p.2.2) := Primrec.snd.comp Primrec.snd
  have c0 := (primrec_pCol 0).comp hR
  have c1 := (primrec_pCol 1).comp hR
  have c2 := (primrec_pCol 2).comp hR
  have qr0 := primrec_PMat3_r0.comp hq
  have qr1 := primrec_PMat3_r1.comp hq
  have qr2 := primrec_PMat3_r2.comp hq
  have h00 := primrec_algZeroB_comp hM (primrec_qpSub.comp (primrec_pVec3Dot.comp c0 c0) (Primrec.const (qpConst qOne))) (primrec_PVec3_x.comp qr0)
  have h01 := primrec_algZeroB_comp hM (primrec_pVec3Dot.comp c0 c1) (primrec_PVec3_y.comp qr0)
  have h02 := primrec_algZeroB_comp hM (primrec_pVec3Dot.comp c0 c2) (primrec_PVec3_z.comp qr0)
  have h10 := primrec_algZeroB_comp hM (primrec_pVec3Dot.comp c1 c0) (primrec_PVec3_x.comp qr1)
  have h11 := primrec_algZeroB_comp hM (primrec_qpSub.comp (primrec_pVec3Dot.comp c1 c1) (Primrec.const (qpConst qOne))) (primrec_PVec3_y.comp qr1)
  have h12 := primrec_algZeroB_comp hM (primrec_pVec3Dot.comp c1 c2) (primrec_PVec3_z.comp qr1)
  have h20 := primrec_algZeroB_comp hM (primrec_pVec3Dot.comp c2 c0) (primrec_PVec3_x.comp qr2)
  have h21 := primrec_algZeroB_comp hM (primrec_pVec3Dot.comp c2 c1) (primrec_PVec3_y.comp qr2)
  have h22 := primrec_algZeroB_comp hM (primrec_qpSub.comp (primrec_pVec3Dot.comp c2 c2) (Primrec.const (qpConst qOne))) (primrec_PVec3_z.comp qr2)
  have h := primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp
            (primrec_bool_and.comp
              (primrec_bool_and.comp (primrec_bool_and.comp h00 h01) h02) h10) h11) h12) h20) h21) h22
  exact h

private lemma primrec_checkPieceLink :
    Primrec (fun p : AlgCtx × (AlgTet × AlgIso) × PieceLinkWit =>
      checkPieceLink p.1 p.2.1 p.2.2) := by
  have hctx : Primrec (fun p : AlgCtx × (AlgTet × AlgIso) × PieceLinkWit => p.1) := Primrec.fst
  have hitem : Primrec (fun p : AlgCtx × (AlgTet × AlgIso) × PieceLinkWit => p.2.1) := Primrec.fst.comp Primrec.snd
  have hw : Primrec (fun p : AlgCtx × (AlgTet × AlgIso) × PieceLinkWit => p.2.2) := Primrec.snd.comp Primrec.snd
  have h1 := primrec_checkTetLink.comp (Primrec.pair hctx
    (Primrec.pair (Primrec.fst.comp hitem)
      (Primrec.pair (primrec_PieceLinkWit_pTet.comp hw) (primrec_PieceLinkWit_qTet.comp hw))))
  have h2 := primrec_checkMatLink.comp (Primrec.pair hctx
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hitem))
      (Primrec.pair (primrec_PieceLinkWit_pR.comp hw) (primrec_PieceLinkWit_qR.comp hw))))
  have h3 := primrec_checkVecLink.comp (Primrec.pair hctx
    (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp hitem))
      (Primrec.pair (primrec_PieceLinkWit_pB.comp hw) (primrec_PieceLinkWit_qB.comp hw))))
  have h4 := primrec_checkOrtho.comp (Primrec.pair (Primrec.fst.comp hctx)
    (Primrec.pair (primrec_PieceLinkWit_pR.comp hw) (primrec_PieceLinkWit_qOrtho.comp hw)))
  have h := primrec_bool_and.comp (primrec_bool_and.comp (primrec_bool_and.comp h1 h2) h3) h4
  exact h

private lemma primrec_checkSep :
    Primrec (fun p : AlgCtx × PTet × PTet × SepWit => checkSep p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hM : Primrec (fun p : AlgCtx × PTet × PTet × SepWit => p.1.1) := Primrec.fst.comp Primrec.fst
  have hlo : Primrec (fun p : AlgCtx × PTet × PTet × SepWit => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hhi : Primrec (fun p : AlgCtx × PTet × PTet × SepWit => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ht1 : Primrec (fun p : AlgCtx × PTet × PTet × SepWit => p.2.1) := Primrec.fst.comp Primrec.snd
  have ht2 : Primrec (fun p : AlgCtx × PTet × PTet × SepWit => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw : Primrec (fun p : AlgCtx × PTet × PTet × SepWit => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hn := primrec_SepWit_n.comp hw
  have hc := primrec_SepWit_c.comp hw
  have hne := primrec_bool_or.comp
    (primrec_bool_or.comp (primrec_algNeZeroB_comp hlo hhi (primrec_PVec3_x.comp hn))
      (primrec_algNeZeroB_comp hlo hhi (primrec_PVec3_y.comp hn)))
    (primrec_algNeZeroB_comp hlo hhi (primrec_PVec3_z.comp hn))
  have a0 := primrec_algNonnegB_comp hM hlo hhi
    (primrec_qpSub.comp hc (primrec_pVec3Dot.comp hn (primrec_PTet_v0.comp ht1))) (primrec_SepWit_w10.comp hw)
  have a1 := primrec_algNonnegB_comp hM hlo hhi
    (primrec_qpSub.comp hc (primrec_pVec3Dot.comp hn (primrec_PTet_v1.comp ht1))) (primrec_SepWit_w11.comp hw)
  have a2 := primrec_algNonnegB_comp hM hlo hhi
    (primrec_qpSub.comp hc (primrec_pVec3Dot.comp hn (primrec_PTet_v2.comp ht1))) (primrec_SepWit_w12.comp hw)
  have a3 := primrec_algNonnegB_comp hM hlo hhi
    (primrec_qpSub.comp hc (primrec_pVec3Dot.comp hn (primrec_PTet_v3.comp ht1))) (primrec_SepWit_w13.comp hw)
  have b0 := primrec_algNonnegB_comp hM hlo hhi
    (primrec_qpSub.comp (primrec_pVec3Dot.comp hn (primrec_PTet_v0.comp ht2)) hc) (primrec_SepWit_w20.comp hw)
  have b1 := primrec_algNonnegB_comp hM hlo hhi
    (primrec_qpSub.comp (primrec_pVec3Dot.comp hn (primrec_PTet_v1.comp ht2)) hc) (primrec_SepWit_w21.comp hw)
  have b2 := primrec_algNonnegB_comp hM hlo hhi
    (primrec_qpSub.comp (primrec_pVec3Dot.comp hn (primrec_PTet_v2.comp ht2)) hc) (primrec_SepWit_w22.comp hw)
  have b3 := primrec_algNonnegB_comp hM hlo hhi
    (primrec_qpSub.comp (primrec_pVec3Dot.comp hn (primrec_PTet_v3.comp ht2)) hc) (primrec_SepWit_w23.comp hw)
  have h := primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp
            (primrec_bool_and.comp
              (primrec_bool_and.comp (primrec_bool_and.comp hne a0) a1) a2) a3) b0) b1) b2) b3
  exact h

private lemma primrec_checkPairwiseSep :
    Primrec (fun p : AlgCtx × List PTet × PairwiseSepWit => checkPairwiseSep p.1 p.2.1 p.2.2) := by
  have hts : Primrec (fun p : AlgCtx × List PTet × PairwiseSepWit => p.2.1) := Primrec.fst.comp Primrec.snd
  have hws : Primrec (fun p : AlgCtx × List PTet × PairwiseSepWit => p.2.2) := Primrec.snd.comp Primrec.snd
  have hlen := (Primrec.eq.comp (Primrec.list_length.comp hws) (Primrec.list_length.comp hts)).decide
  have hinner : Primrec₂ (fun (q : (AlgCtx × List PTet × PairwiseSepWit) × ℕ) (j : ℕ) =>
      !(decide (q.2 < j)) ||
        checkSep q.1.1 (q.1.2.1.getD q.2 defaultPTet) (q.1.2.1.getD j defaultPTet)
          ((q.1.2.2.getD q.2 []).getD j defaultSepWit)) := by
    let R := ((AlgCtx × List PTet × PairwiseSepWit) × ℕ) × ℕ
    have hq : Primrec (fun r : R => r.1.1) := Primrec.fst.comp Primrec.fst
    have hi : Primrec (fun r : R => r.1.2) := Primrec.snd.comp Primrec.fst
    have hj : Primrec (fun r : R => r.2) := Primrec.snd
    have hlt := primrec_bool_not.comp ((Primrec.nat_lt.comp hi hj).decide)
    have hti := (Primrec.list_getD defaultPTet).comp (Primrec.fst.comp (Primrec.snd.comp hq)) hi
    have htj := (Primrec.list_getD defaultPTet).comp (Primrec.fst.comp (Primrec.snd.comp hq)) hj
    have hrow := (Primrec.list_getD ([] : List SepWit)).comp (Primrec.snd.comp (Primrec.snd.comp hq)) hi
    have hwij := (Primrec.list_getD defaultSepWit).comp hrow hj
    have hsep := primrec_checkSep.comp (Primrec.pair (Primrec.fst.comp hq)
      (Primrec.pair hti (Primrec.pair htj hwij)))
    have h := primrec_bool_or.comp hlt hsep
    exact h
  have houter : Primrec₂ (fun (p : AlgCtx × List PTet × PairwiseSepWit) (i : ℕ) =>
      decide ((p.2.2.getD i []).length = p.2.1.length) &&
      (List.range p.2.1.length).all fun j =>
        !(decide (i < j)) ||
          checkSep p.1 (p.2.1.getD i defaultPTet) (p.2.1.getD j defaultPTet)
            ((p.2.2.getD i []).getD j defaultSepWit)) := by
    let Q := (AlgCtx × List PTet × PairwiseSepWit) × ℕ
    have hp : Primrec (fun q : Q => q.1) := Primrec.fst
    have hi : Primrec (fun q : Q => q.2) := Primrec.snd
    have hrowlen := (Primrec.eq.comp
      (Primrec.list_length.comp ((Primrec.list_getD ([] : List SepWit)).comp
        (Primrec.snd.comp (Primrec.snd.comp hp)) hi))
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp hp)))).decide
    have hallj := primrec_list_all_bool
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp hp))))
      hinner
    have h := primrec_bool_and.comp hrowlen hallj
    exact h
  have halli := primrec_list_all_bool (Primrec.list_range.comp (Primrec.list_length.comp hts)) houter
  have h := primrec_bool_and.comp hlen halli
  exact h

private lemma primrec_pLinComb4_comp {α : Type*} [Primcodable α]
    {l0 l1 l2 l3 a0 a1 a2 a3 : α → QPoly}
    (hl0 : Primrec l0) (hl1 : Primrec l1) (hl2 : Primrec l2) (hl3 : Primrec l3)
    (ha0 : Primrec a0) (ha1 : Primrec a1) (ha2 : Primrec a2) (ha3 : Primrec a3) :
    Primrec (fun x => pLinComb4 (l0 x) (l1 x) (l2 x) (l3 x) (a0 x) (a1 x) (a2 x) (a3 x)) := by
  have h := primrec_qpAdd.comp
    (primrec_qpAdd.comp (primrec_qpMul.comp hl0 ha0) (primrec_qpMul.comp hl1 ha1))
    (primrec_qpAdd.comp (primrec_qpMul.comp hl2 ha2) (primrec_qpMul.comp hl3 ha3))
  exact h

private lemma primrec_checkBary :
    Primrec (fun p : AlgCtx × PTet × PVec3 × BaryWit => checkBary p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hM : Primrec (fun p : AlgCtx × PTet × PVec3 × BaryWit => p.1.1) := Primrec.fst.comp Primrec.fst
  have hlo : Primrec (fun p : AlgCtx × PTet × PVec3 × BaryWit => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hhi : Primrec (fun p : AlgCtx × PTet × PVec3 × BaryWit => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hA : Primrec (fun p : AlgCtx × PTet × PVec3 × BaryWit => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : AlgCtx × PTet × PVec3 × BaryWit => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw : Primrec (fun p : AlgCtx × PTet × PVec3 × BaryWit => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hl0 := primrec_BaryWit_l0.comp hw
  have hl1 := primrec_BaryWit_l1.comp hw
  have hl2 := primrec_BaryWit_l2.comp hw
  have hl3 := primrec_BaryWit_l3.comp hw
  have hwc := primrec_BaryWit_wc.comp hw
  have hA0 := primrec_PTet_v0.comp hA
  have hA1 := primrec_PTet_v1.comp hA
  have hA2 := primrec_PTet_v2.comp hA
  have hA3 := primrec_PTet_v3.comp hA
  have n0 := primrec_algNonnegB_comp hM hlo hhi hl0 (primrec_BaryWit_wn0.comp hw)
  have n1 := primrec_algNonnegB_comp hM hlo hhi hl1 (primrec_BaryWit_wn1.comp hw)
  have n2 := primrec_algNonnegB_comp hM hlo hhi hl2 (primrec_BaryWit_wn2.comp hw)
  have n3 := primrec_algNonnegB_comp hM hlo hhi hl3 (primrec_BaryWit_wn3.comp hw)
  have hS := primrec_algZeroB_comp hM
    (primrec_qpSub.comp (primrec_qpAdd.comp (primrec_qpAdd.comp hl0 hl1) (primrec_qpAdd.comp hl2 hl3))
      (Primrec.const (qpConst qOne))) (primrec_BaryWit_wSum.comp hw)
  have c0 := primrec_algZeroB_comp hM
    (primrec_qpSub.comp (primrec_pLinComb4_comp hl0 hl1 hl2 hl3
      (primrec_PVec3_x.comp hA0) (primrec_PVec3_x.comp hA1) (primrec_PVec3_x.comp hA2) (primrec_PVec3_x.comp hA3))
      (primrec_PVec3_x.comp hv)) (primrec_PVec3_x.comp hwc)
  have c1 := primrec_algZeroB_comp hM
    (primrec_qpSub.comp (primrec_pLinComb4_comp hl0 hl1 hl2 hl3
      (primrec_PVec3_y.comp hA0) (primrec_PVec3_y.comp hA1) (primrec_PVec3_y.comp hA2) (primrec_PVec3_y.comp hA3))
      (primrec_PVec3_y.comp hv)) (primrec_PVec3_y.comp hwc)
  have c2 := primrec_algZeroB_comp hM
    (primrec_qpSub.comp (primrec_pLinComb4_comp hl0 hl1 hl2 hl3
      (primrec_PVec3_z.comp hA0) (primrec_PVec3_z.comp hA1) (primrec_PVec3_z.comp hA2) (primrec_PVec3_z.comp hA3))
      (primrec_PVec3_z.comp hv)) (primrec_PVec3_z.comp hwc)
  have h := primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp
            (primrec_bool_and.comp (primrec_bool_and.comp n0 n1) n2) n3) hS) c0) c1) c2
  exact h

private lemma primrec_checkSubTet :
    Primrec (fun p : AlgCtx × List PTet × PTet × SubTetWit =>
      checkSubTet p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hctx : Primrec (fun p : AlgCtx × List PTet × PTet × SubTetWit => p.1) := Primrec.fst
  have hAs : Primrec (fun p : AlgCtx × List PTet × PTet × SubTetWit => p.2.1) := Primrec.fst.comp Primrec.snd
  have hC : Primrec (fun p : AlgCtx × List PTet × PTet × SubTetWit => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw : Primrec (fun p : AlgCtx × List PTet × PTet × SubTetWit => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hidx := primrec_SubTetWit_idx.comp hw
  have hA := (Primrec.list_getD defaultPTet).comp hAs hidx
  have hlt := (Primrec.nat_lt.comp hidx (Primrec.list_length.comp hAs)).decide
  have b0 := primrec_checkBary.comp (Primrec.pair hctx (Primrec.pair hA
    (Primrec.pair (primrec_PTet_v0.comp hC) (primrec_SubTetWit_b0.comp hw))))
  have b1 := primrec_checkBary.comp (Primrec.pair hctx (Primrec.pair hA
    (Primrec.pair (primrec_PTet_v1.comp hC) (primrec_SubTetWit_b1.comp hw))))
  have b2 := primrec_checkBary.comp (Primrec.pair hctx (Primrec.pair hA
    (Primrec.pair (primrec_PTet_v2.comp hC) (primrec_SubTetWit_b2.comp hw))))
  have b3 := primrec_checkBary.comp (Primrec.pair hctx (Primrec.pair hA
    (Primrec.pair (primrec_PTet_v3.comp hC) (primrec_SubTetWit_b3.comp hw))))
  have h := primrec_bool_and.comp (primrec_bool_and.comp (primrec_bool_and.comp (primrec_bool_and.comp hlt b0) b1) b2) b3
  exact h

private lemma primrec_checkCommonRef :
    Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      checkCommonRef p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hctx : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit => p.1) := Primrec.fst
  have hM := Primrec.fst.comp hctx
  have hlo := Primrec.fst.comp (Primrec.snd.comp hctx)
  have hhi := Primrec.snd.comp (Primrec.snd.comp hctx)
  have hAs : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hBs : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have href : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hCs := primrec_CommonRefWit_cs.comp href
  have hsepC := primrec_CommonRefWit_sepC.comp href
  have hsubA := primrec_CommonRefWit_subA.comp href
  have hsubB := primrec_CommonRefWit_subB.comp href
  have hqA := primrec_CommonRefWit_qVolA.comp href
  have hqB := primrec_CommonRefWit_qVolB.comp href
  have hnondeg : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      p.2.2.2.cs.all (fun c => algNeZeroB p.1.2.1 p.1.2.2 (pTetDet c))) := by
    have hp : Primrec₂ (fun (p : AlgCtx × List PTet × List PTet × CommonRefWit) (c : PTet) =>
        algNeZeroB p.1.2.1 p.1.2.2 (pTetDet c)) :=
      primrec_algNeZeroB_comp (hlo.comp Primrec.fst) (hhi.comp Primrec.fst) (primrec_pTetDet.comp Primrec.snd)
    exact primrec_list_all_bool hCs hp
  have hsep : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      checkPairwiseSep p.1 p.2.2.2.cs p.2.2.2.sepC) := by
    have h := primrec_checkPairwiseSep.comp (Primrec.pair hctx (Primrec.pair hCs hsepC))
    exact h
  have hlenA : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      decide (p.2.2.2.subA.length = p.2.2.2.cs.length)) :=
    (Primrec.eq.comp (Primrec.list_length.comp hsubA) (Primrec.list_length.comp hCs)).decide
  have hallA : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      (List.range p.2.2.2.cs.length).all fun i =>
        checkSubTet p.1 p.2.1 (p.2.2.2.cs.getD i defaultPTet) (p.2.2.2.subA.getD i defaultSubTetWit)) := by
    have hp : Primrec₂ (fun (p : AlgCtx × List PTet × List PTet × CommonRefWit) (i : ℕ) =>
        checkSubTet p.1 p.2.1 (p.2.2.2.cs.getD i defaultPTet) (p.2.2.2.subA.getD i defaultSubTetWit)) := by
      have h := primrec_checkSubTet.comp (Primrec.pair (hctx.comp Primrec.fst)
        (Primrec.pair (hAs.comp Primrec.fst)
          (Primrec.pair ((Primrec.list_getD defaultPTet).comp (hCs.comp Primrec.fst) Primrec.snd)
            ((Primrec.list_getD defaultSubTetWit).comp (hsubA.comp Primrec.fst) Primrec.snd))))
      exact h
    exact primrec_list_all_bool (Primrec.list_range.comp (Primrec.list_length.comp hCs)) hp
  have hlenB : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      decide (p.2.2.2.subB.length = p.2.2.2.cs.length)) :=
    (Primrec.eq.comp (Primrec.list_length.comp hsubB) (Primrec.list_length.comp hCs)).decide
  have hallB : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      (List.range p.2.2.2.cs.length).all fun i =>
        checkSubTet p.1 p.2.2.1 (p.2.2.2.cs.getD i defaultPTet) (p.2.2.2.subB.getD i defaultSubTetWit)) := by
    have hp : Primrec₂ (fun (p : AlgCtx × List PTet × List PTet × CommonRefWit) (i : ℕ) =>
        checkSubTet p.1 p.2.2.1 (p.2.2.2.cs.getD i defaultPTet) (p.2.2.2.subB.getD i defaultSubTetWit)) := by
      have h := primrec_checkSubTet.comp (Primrec.pair (hctx.comp Primrec.fst)
        (Primrec.pair (hBs.comp Primrec.fst)
          (Primrec.pair ((Primrec.list_getD defaultPTet).comp (hCs.comp Primrec.fst) Primrec.snd)
            ((Primrec.list_getD defaultSubTetWit).comp (hsubB.comp Primrec.fst) Primrec.snd))))
      exact h
    exact primrec_list_all_bool (Primrec.list_range.comp (Primrec.list_length.comp hCs)) hp
  have hsumC : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      pSumAbsDet p.1.2.1 p.1.2.2 p.2.2.2.cs) := by
    have h := primrec_pSumAbsDet.comp (Primrec.pair (Primrec.snd.comp hctx) hCs)
    exact h
  have hsumA : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      pSumAbsDet p.1.2.1 p.1.2.2 p.2.1) := by
    have h := primrec_pSumAbsDet.comp (Primrec.pair (Primrec.snd.comp hctx) hAs)
    exact h
  have hsumB : Primrec (fun p : AlgCtx × List PTet × List PTet × CommonRefWit =>
      pSumAbsDet p.1.2.1 p.1.2.2 p.2.2.1) := by
    have h := primrec_pSumAbsDet.comp (Primrec.pair (Primrec.snd.comp hctx) hBs)
    exact h
  have hvA := primrec_algZeroB_comp hM (primrec_qpSub.comp hsumC hsumA) hqA
  have hvB := primrec_algZeroB_comp hM (primrec_qpSub.comp hsumC hsumB) hqB
  have h := primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp
            (primrec_bool_and.comp (primrec_bool_and.comp hnondeg hsep) hlenA) hallA) hlenB) hallB) hvA) hvB
  exact h

private lemma primrec_checkWithWitness :
    Primrec (fun p : (List QTet × List QTet × List (AlgTet × AlgIso)) × Witness =>
      checkWithWitness p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hP : Primrec (fun p : (List QTet × List QTet × List (AlgTet × AlgIso)) × Witness => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hQ : Primrec (fun p : (List QTet × List QTet × List (AlgTet × AlgIso)) × Witness => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcert : Primrec (fun p : (List QTet × List QTet × List (AlgTet × AlgIso)) × Witness => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hW : Primrec (fun p : (List QTet × List QTet × List (AlgTet × AlgIso)) × Witness => p.2) :=
    Primrec.snd
  have hMint := primrec_Witness_mInt.comp hW
  have hlo := primrec_Witness_lo.comp hW
  have hhi := primrec_Witness_hi.comp hW
  have hctx := Primrec.pair (primrec_zToQPoly.comp hMint) (Primrec.pair hlo hhi)
  have hpWits := primrec_Witness_pWits.comp hW
  have hsepP := primrec_Witness_sepP.comp hW
  have hsepQ := primrec_Witness_sepQ.comp hW
  have hsepA := primrec_Witness_sepA.comp hW
  have hsepAImg := primrec_Witness_sepAImg.comp hW
  have hrefP := primrec_Witness_refP.comp hW
  have hrefQ := primrec_Witness_refQ.comp hW
  let T := (List QTet × List QTet × List (AlgTet × AlgIso)) × Witness
  have hPs : Primrec (fun p : T => p.1.1.map qTetToPTet) :=
    Primrec.list_map hP (show Primrec₂ (fun (_ : T) (t : QTet) => qTetToPTet t) from primrec_qTetToPTet.comp Primrec.snd)
  have hQs : Primrec (fun p : T => p.1.2.1.map qTetToPTet) :=
    Primrec.list_map hQ (show Primrec₂ (fun (_ : T) (t : QTet) => qTetToPTet t) from primrec_qTetToPTet.comp Primrec.snd)
  have hAs : Primrec (fun p : T => p.2.pWits.map (fun w => w.pTet)) :=
    Primrec.list_map hpWits (show Primrec₂ (fun (_ : T) (w : PieceLinkWit) => w.pTet) from primrec_PieceLinkWit_pTet.comp Primrec.snd)
  have hAImgs : Primrec (fun p : T => p.2.pWits.map (fun w => pApplyIsoTet w.pR w.pB w.pTet)) :=
    Primrec.list_map hpWits (show Primrec₂ (fun (_ : T) (w : PieceLinkWit) => pApplyIsoTet w.pR w.pB w.pTet) from by
      have hw : Primrec (fun q : T × PieceLinkWit => q.2) := Primrec.snd
      have h := primrec_pApplyIsoTet.comp (Primrec.pair
        (primrec_PieceLinkWit_pR.comp hw)
        (Primrec.pair (primrec_PieceLinkWit_pB.comp hw)
          (primrec_PieceLinkWit_pTet.comp hw)))
      exact h)
  have c1 : Primrec (fun p : T => isoCheckB p.2.mInt p.2.lo p.2.hi) := by
    have h := primrec_isoCheckB.comp (Primrec.pair hMint (Primrec.pair hlo hhi)); exact h
  have c2 : Primrec (fun p : T => decide (p.2.pWits.length = p.1.2.2.length)) :=
    (Primrec.eq.comp (Primrec.list_length.comp hpWits) (Primrec.list_length.comp hcert)).decide
  have c3 : Primrec (fun p : T => (List.range p.1.2.2.length).all fun i =>
      checkPieceLink (zToQPoly p.2.mInt, p.2.lo, p.2.hi) (p.1.2.2.getD i defaultCertItem)
        (p.2.pWits.getD i defaultPieceLinkWit)) := by
    have hp : Primrec₂ (fun (p : T) (i : ℕ) =>
        checkPieceLink (zToQPoly p.2.mInt, p.2.lo, p.2.hi) (p.1.2.2.getD i defaultCertItem)
          (p.2.pWits.getD i defaultPieceLinkWit)) := by
      have h := primrec_checkPieceLink.comp (Primrec.pair (hctx.comp Primrec.fst)
        (Primrec.pair ((Primrec.list_getD defaultCertItem).comp (hcert.comp Primrec.fst) Primrec.snd)
          ((Primrec.list_getD defaultPieceLinkWit).comp (hpWits.comp Primrec.fst) Primrec.snd)))
      exact h
    exact primrec_list_all_bool (Primrec.list_range.comp (Primrec.list_length.comp hcert)) hp
  have hnd : Primrec₂ (fun (p : T) (t : PTet) => algNeZeroB p.2.lo p.2.hi (pTetDet t)) :=
    primrec_algNeZeroB_comp (hlo.comp Primrec.fst) (hhi.comp Primrec.fst) (primrec_pTetDet.comp Primrec.snd)
  have c4 := primrec_list_all_bool hPs hnd
  have c5 := primrec_list_all_bool hQs hnd
  have c6 := primrec_list_all_bool hAs hnd
  have c7 := primrec_list_all_bool hAImgs hnd
  have c8 : Primrec (fun p : T => checkPairwiseSep (zToQPoly p.2.mInt, p.2.lo, p.2.hi) (p.1.1.map qTetToPTet) p.2.sepP) := by
    have h := primrec_checkPairwiseSep.comp (Primrec.pair hctx (Primrec.pair hPs hsepP)); exact h
  have c9 : Primrec (fun p : T => checkPairwiseSep (zToQPoly p.2.mInt, p.2.lo, p.2.hi) (p.1.2.1.map qTetToPTet) p.2.sepQ) := by
    have h := primrec_checkPairwiseSep.comp (Primrec.pair hctx (Primrec.pair hQs hsepQ)); exact h
  have c10 : Primrec (fun p : T => checkPairwiseSep (zToQPoly p.2.mInt, p.2.lo, p.2.hi) (p.2.pWits.map (fun w => w.pTet)) p.2.sepA) := by
    have h := primrec_checkPairwiseSep.comp (Primrec.pair hctx (Primrec.pair hAs hsepA)); exact h
  have c11 : Primrec (fun p : T => checkPairwiseSep (zToQPoly p.2.mInt, p.2.lo, p.2.hi) (p.2.pWits.map (fun w => pApplyIsoTet w.pR w.pB w.pTet)) p.2.sepAImg) := by
    have h := primrec_checkPairwiseSep.comp (Primrec.pair hctx (Primrec.pair hAImgs hsepAImg)); exact h
  have c12 : Primrec (fun p : T => checkCommonRef (zToQPoly p.2.mInt, p.2.lo, p.2.hi) (p.2.pWits.map (fun w => w.pTet)) (p.1.1.map qTetToPTet) p.2.refP) := by
    have h := primrec_checkCommonRef.comp (Primrec.pair hctx (Primrec.pair hAs (Primrec.pair hPs hrefP))); exact h
  have c13 : Primrec (fun p : T => checkCommonRef (zToQPoly p.2.mInt, p.2.lo, p.2.hi) (p.2.pWits.map (fun w => pApplyIsoTet w.pR w.pB w.pTet)) (p.1.2.1.map qTetToPTet) p.2.refQ) := by
    have h := primrec_checkCommonRef.comp (Primrec.pair hctx (Primrec.pair hAImgs (Primrec.pair hQs hrefQ))); exact h
  have h := primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp
            (primrec_bool_and.comp
              (primrec_bool_and.comp
                (primrec_bool_and.comp
                  (primrec_bool_and.comp
                    (primrec_bool_and.comp
                      (primrec_bool_and.comp
                        (primrec_bool_and.comp c1 c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13
  exact h

private lemma primrec_checkCert : Primrec checkCert := by
  have hhead : Primrec (fun inp : List QTet × List QTet × List (AlgTet × AlgIso) => inp.2.2[0]?) :=
    Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
  have hempty : Primrec (fun inp : List QTet × List QTet × List (AlgTet × AlgIso) =>
      decide (inp.1 = []) && decide (inp.2.1 = [])) :=
    primrec_bool_and.comp
      ((Primrec.eq.comp Primrec.fst (Primrec.const ([] : List QTet))).decide)
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const ([] : List QTet))).decide)
  have hsome : Primrec₂ (fun (inp : List QTet × List QTet × List (AlgTet × AlgIso))
      (c0 : AlgTet × AlgIso) =>
      Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := Witness) (trailingZeros (c0.1 0 0).1))
        false
        (fun W => checkWithWitness inp.1 inp.2.1 inp.2.2 W)) := by
    have ha0 : Primrec (fun p : (List QTet × List QTet × List (AlgTet × AlgIso)) × (AlgTet × AlgIso) =>
        (p.2.1 0 0).1) :=
      Primrec.fst.comp (Primrec.fin_app.comp
        (Primrec.fin_app.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)) (Primrec.const 0))
    have hdec : Primrec (fun p : (List QTet × List QTet × List (AlgTet × AlgIso)) × (AlgTet × AlgIso) =>
        Encodable.decode (α := Witness) (trailingZeros (p.2.1 0 0).1)) :=
      Primrec.decode.comp (primrec_trailingZeros.comp ha0)
    have hrun : Primrec₂ (fun (p : (List QTet × List QTet × List (AlgTet × AlgIso)) × (AlgTet × AlgIso))
        (W : Witness) => checkWithWitness p.1.1 p.1.2.1 p.1.2.2 W) := by
      let S := ((List QTet × List QTet × List (AlgTet × AlgIso)) × (AlgTet × AlgIso)) × Witness
      have h1 : Primrec (fun s : S => s.1.1) := Primrec.fst.comp Primrec.fst
      have h2 : Primrec (fun s : S => s.2) := Primrec.snd
      have h := primrec_checkWithWitness.comp (Primrec.pair h1 h2)
      exact h
    exact Primrec.option_casesOn hdec (Primrec.const false) hrun
  have h := Primrec.option_casesOn hhead hempty hsome
  exact h

private lemma computable_checkCert : Computable checkCert :=
  primrec_checkCert.to_comp


/-! ### Section 4: Geometry, Lebesgue measure, and soundness of checkCert -/

private def stdSimplex3 : Set R3 :=
  {w | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ w 0 + w 1 + w 2 ≤ 1}

private def openSimplex3 : Set R3 :=
  {w | 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ w 0 + w 1 + w 2 < 1}

private lemma isOpen_openSimplex3 : IsOpen openSimplex3 := by
  have h0 : IsOpen {w : R3 | (0 : ℝ) < w 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h1 : IsOpen {w : R3 | (0 : ℝ) < w 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h2 : IsOpen {w : R3 | (0 : ℝ) < w 2} := isOpen_lt continuous_const (continuous_apply 2)
  have h3 : IsOpen {w : R3 | w 0 + w 1 + w 2 < (1 : ℝ)} :=
    isOpen_lt (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)) continuous_const
  exact h0.inter (h1.inter (h2.inter h3))

private lemma isClosed_stdSimplex3 : IsClosed stdSimplex3 := by
  have h0 : IsClosed {w : R3 | (0 : ℝ) ≤ w 0} := isClosed_le continuous_const (continuous_apply 0)
  have h1 : IsClosed {w : R3 | (0 : ℝ) ≤ w 1} := isClosed_le continuous_const (continuous_apply 1)
  have h2 : IsClosed {w : R3 | (0 : ℝ) ≤ w 2} := isClosed_le continuous_const (continuous_apply 2)
  have h3 : IsClosed {w : R3 | w 0 + w 1 + w 2 ≤ (1 : ℝ)} :=
    isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)) continuous_const
  exact h0.inter (h1.inter (h2.inter h3))

private lemma isCompact_stdSimplex3 : IsCompact stdSimplex3 := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_stdSimplex3 ?_
  intro w ⟨h0, h1, h2, h3⟩ i _
  fin_cases i
  · exact ⟨h0, by change w 0 ≤ 1; linarith⟩
  · exact ⟨h1, by change w 1 ≤ 1; linarith⟩
  · exact ⟨h2, by change w 2 ≤ 1; linarith⟩

private lemma interior_stdSimplex3 : interior stdSimplex3 = openSimplex3 := by
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
    have hmem : ∀ u : R3, (∀ i : Fin 3, |u i - w i| < ε) → u ∈ stdSimplex3 := by
      intro u hu
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      simpa [Real.dist_eq] using hu i
    have h0 : 0 < w 0 := by
      have hu := hmem (fun i => if i = 0 then w 0 - ε / 2 else w i) (fun i => by
        fin_cases i <;> simp [abs_of_pos (half_pos hε), hε])
      have := hu.1; simp at this; linarith
    have h1 : 0 < w 1 := by
      have hu := hmem (fun i => if i = 1 then w 1 - ε / 2 else w i) (fun i => by
        fin_cases i <;> simp [abs_of_pos (half_pos hε), hε])
      have := hu.2.1; simp at this; linarith
    have h2 : 0 < w 2 := by
      have hu := hmem (fun i => if i = 2 then w 2 - ε / 2 else w i) (fun i => by
        fin_cases i <;> simp [abs_of_pos (half_pos hε), hε])
      have := hu.2.2.1; simp at this; linarith
    have h3 : w 0 + w 1 + w 2 < 1 := by
      have hu := hmem (fun i => w i + ε / 2) (fun i => by
        simp [abs_of_pos (half_pos hε), hε])
      have := hu.2.2.2; simp at this; linarith
    exact ⟨h0, h1, h2, h3⟩
  · exact interior_maximal (fun w ⟨h0, h1, h2, h3⟩ => ⟨h0.le, h1.le, h2.le, h3.le⟩) isOpen_openSimplex3

private lemma closure_openSimplex3 : closure openSimplex3 = stdSimplex3 := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun w ⟨h0, h1, h2, h3⟩ => ⟨h0.le, h1.le, h2.le, h3.le⟩) isClosed_stdSimplex3
  · intro w ⟨h0, h1, h2, h3⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (1 / 2) (ε / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (half_pos hε)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let u : R3 := fun i => (1 - t) * w i + t * (1 / 4)
    refine ⟨u, ?_, ?_⟩
    · dsimp only [openSimplex3, Set.mem_ofPred_eq, u]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      have hwi : 0 ≤ w i ∧ w i ≤ 1 := by
        fin_cases i
        · exact ⟨h0, by change w 0 ≤ 1; linarith⟩
        · exact ⟨h1, by change w 1 ≤ 1; linarith⟩
        · exact ⟨h2, by change w 2 ≤ 1; linarith⟩
      have hdiff : w i - u i = t * (w i - 1 / 4) := by dsimp only [u]; ring
      rw [hdiff, abs_mul, abs_of_pos ht0]
      have habs : |w i - 1 / 4| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have htε : t ≤ ε / 2 := min_le_right _ _
      nlinarith

private lemma volume_openSimplex3_pos : 0 < MeasureTheory.volume openSimplex3 := by
  refine isOpen_openSimplex3.measure_pos MeasureTheory.volume ?_
  refine ⟨fun _ => 1 / 4, ?_⟩
  norm_num [openSimplex3]

private lemma volume_stdSimplex3_lt_top : MeasureTheory.volume stdSimplex3 < ⊤ :=
  isCompact_stdSimplex3.measure_lt_top

private lemma volume_stdSimplex3_diff_open :
    MeasureTheory.volume (stdSimplex3 \ openSimplex3) = 0 := by
  have hsub : stdSimplex3 \ openSimplex3 ⊆
      ({w : R3 | w 0 = 0} ∪ {w : R3 | w 1 = 0}) ∪
      ({w : R3 | w 2 = 0} ∪ {w : R3 | w 0 + w 1 + w 2 = 1}) := by
    intro w ⟨⟨h0, h1, h2, h3⟩, hnot⟩
    by_cases e0 : w 0 = 0
    · exact Or.inl (Or.inl e0)
    by_cases e1 : w 1 = 0
    · exact Or.inl (Or.inr e1)
    by_cases e2 : w 2 = 0
    · exact Or.inr (Or.inl e2)
    by_cases e3 : w 0 + w 1 + w 2 = 1
    · exact Or.inr (Or.inr e3)
    exfalso
    exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm e0), lt_of_le_of_ne h1 (Ne.symm e1),
      lt_of_le_of_ne h2 (Ne.symm e2), lt_of_le_of_ne h3 e3⟩
  have hker (k : Fin 3) : MeasureTheory.volume {w : R3 | w k = 0} = 0 := by
    let S : Submodule ℝ R3 := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
    have hne : S ≠ ⊤ := by
      intro htop
      have hmem : (fun _ : Fin 3 => (1 : ℝ)) ∈ S := by rw [htop]; trivial
      simp [S] at hmem
    have hset : {w : R3 | w k = 0} = (S : Set R3) := rfl
    rw [hset]
    exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S hne
  have hsum : MeasureTheory.volume {w : R3 | w 0 + w 1 + w 2 = 1} = 0 := by
    let f : R3 →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
    let S : Submodule ℝ R3 := LinearMap.ker f
    have hne : S ≠ ⊤ := by
      intro htop
      have hmem : (fun _ : Fin 3 => (1 : ℝ)) ∈ S := by rw [htop]; trivial
      simp [S, f] at hmem
      norm_num at hmem
    have hS0 : MeasureTheory.volume (S : Set R3) = 0 :=
      MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S hne
    let c : R3 := fun _ => -(1 / 3 : ℝ)
    have heq : {w : R3 | w 0 + w 1 + w 2 = 1} = (fun h => c + h) ⁻¹' (S : Set R3) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker, f,
        LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply, c]
      constructor <;> intro h <;> linarith
    rw [heq, MeasureTheory.measure_preimage_add, hS0]
  refine MeasureTheory.measure_mono_null hsub ?_
  refine MeasureTheory.measure_union_null (MeasureTheory.measure_union_null (hker 0) (hker 1))
    (MeasureTheory.measure_union_null (hker 2) hsum)

private lemma volume_openSimplex3_eq :
    MeasureTheory.volume openSimplex3 = MeasureTheory.volume stdSimplex3 := by
  have hsub : openSimplex3 ⊆ stdSimplex3 := fun w ⟨h0, h1, h2, h3⟩ => ⟨h0.le, h1.le, h2.le, h3.le⟩
  apply le_antisymm (MeasureTheory.measure_mono hsub)
  rw [← Set.union_sdiff_cancel hsub]
  calc MeasureTheory.volume (openSimplex3 ∪ (stdSimplex3 \ openSimplex3))
      ≤ MeasureTheory.volume openSimplex3 + MeasureTheory.volume (stdSimplex3 \ openSimplex3) :=
        MeasureTheory.measure_union_le _ _
    _ = MeasureTheory.volume openSimplex3 := by rw [volume_stdSimplex3_diff_open, add_zero]

private noncomputable def tetEdgeMat (t : RTet) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i => t i.succ j - t 0 j

private lemma det_tetEdgeMat (t : RTet) : (tetEdgeMat t).det = tetDet t := by
  unfold tetEdgeMat tetDet
  rw [← Matrix.det_transpose]
  congr 1

private noncomputable def tetAffine (t : RTet) (w : R3) : R3 :=
  t 0 + (tetEdgeMat t).mulVec w

private lemma tetAffine_apply (t : RTet) (w : R3) (j : Fin 3) :
    tetAffine t w j = t 0 j + ∑ i : Fin 3, (t i.succ j - t 0 j) * w i := by
  simp [tetAffine, tetEdgeMat, Matrix.mulVec, dotProduct]

private lemma tetSet_eq_image_stdSimplex3 (t : RTet) :
    tetSet t = tetAffine t '' stdSimplex3 := by
  have hconv : Convex ℝ (tetAffine t '' stdSimplex3) := by
    have haff : ∀ a b : ℝ, ∀ u v : R3, a + b = 1 →
        tetAffine t (a • u + b • v) = a • tetAffine t u + b • tetAffine t v := by
      intro a b u v hab
      ext j
      simp only [tetAffine_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc t 0 j + ∑ i : Fin 3, (t i.succ j - t 0 j) * (a * u i + b * v i)
          = (a + b) * t 0 j + a * ∑ i : Fin 3, (t i.succ j - t 0 j) * u i +
              b * ∑ i : Fin 3, (t i.succ j - t 0 j) * v i := by
            rw [hab, one_mul, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = a * (t 0 j + ∑ i : Fin 3, (t i.succ j - t 0 j) * u i) +
              b * (t 0 j + ∑ i : Fin 3, (t i.succ j - t 0 j) * v i) := by ring
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • v, ?_, haff a b u v hab⟩
    refine ⟨by simp; nlinarith [hu.1, hv.1], by simp; nlinarith [hu.2.1, hv.2.1],
      by simp; nlinarith [hu.2.2.1, hv.2.2.1], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hu.2.2.2, hv.2.2.2]
  apply Set.Subset.antisymm
  · apply convexHull_min _ hconv
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · refine ⟨0, ⟨le_rfl, le_rfl, le_rfl, by norm_num⟩, ?_⟩
      ext j; simp [tetAffine_apply]
    · refine ⟨fun i => if i = 0 then 1 else 0, by simp [stdSimplex3], ?_⟩
      ext j; simp [tetAffine_apply]
    · refine ⟨fun i => if i = 1 then 1 else 0, by simp [stdSimplex3], ?_⟩
      ext j; simp [tetAffine_apply]
    · refine ⟨fun i => if i = 2 then 1 else 0, by simp [stdSimplex3], ?_⟩
      ext j; simp [tetAffine_apply]
  · rintro _ ⟨w, ⟨h0, h1, h2, h3⟩, rfl⟩
    let lam : Fin 4 → ℝ := fun i => match i with
      | 0 => 1 - (w 0 + w 1 + w 2)
      | 1 => w 0
      | 2 => w 1
      | 3 => w 2
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ lam i := by
      intro i _; fin_cases i <;> simp [lam] <;> linarith
    have hsum : ∑ i : Fin 4, lam i = 1 := by
      rw [Fin.sum_univ_four]; simp [lam]; ring
    have hmem : ∑ i : Fin 4, lam i • t i ∈ tetSet t :=
      (convex_convexHull ℝ (Set.range t)).sum_mem hnonneg hsum fun i _ =>
        subset_convexHull ℝ (Set.range t) ⟨i, rfl⟩
    convert hmem using 1
    ext j
    rw [tetAffine_apply, Fin.sum_univ_three, Finset.sum_apply, Fin.sum_univ_four]
    simp [lam, Pi.smul_apply, smul_eq_mul]
    ring

private lemma continuous_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (fun v : R3 => A.mulVec v) :=
  continuous_pi fun i => by
    change Continuous (fun v : R3 => ∑ j : Fin 3, A i j * v j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private noncomputable def tetHomeo (t : RTet) (hdet : tetDet t ≠ 0) : R3 ≃ₜ R3 :=
  let M := tetEdgeMat t
  let hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [det_tetEdgeMat]; exact hdet)
  { toFun := tetAffine t
    invFun := fun y => M⁻¹.mulVec (y - t 0)
    left_inv := fun w => by
      simp only [tetAffine, add_sub_cancel_left, Matrix.mulVec_mulVec]
      change (M⁻¹ * M).mulVec w = w
      rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    right_inv := fun y => by
      simp only [tetAffine, Matrix.mulVec_mulVec]
      change t 0 + (M * M⁻¹).mulVec (y - t 0) = y
      rw [Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, add_sub_cancel]
    continuous_toFun := continuous_const.add (continuous_mulVec M)
    continuous_invFun := (continuous_mulVec M⁻¹).comp (continuous_id.sub continuous_const) }

private lemma tetHomeo_apply (t : RTet) (hdet : tetDet t ≠ 0) (w : R3) :
    tetHomeo t hdet w = tetAffine t w := by
  rfl

private lemma interior_tetSet_eq (t : RTet) (hdet : tetDet t ≠ 0) :
    interior (tetSet t) = tetAffine t '' openSimplex3 := by
  rw [tetSet_eq_image_stdSimplex3]
  have h1 : tetAffine t '' stdSimplex3 = tetHomeo t hdet '' stdSimplex3 := rfl
  rw [h1, ← (tetHomeo t hdet).image_interior, interior_stdSimplex3]
  rfl

private lemma closure_interior_tetSet (t : RTet) (hdet : tetDet t ≠ 0) :
    closure (interior (tetSet t)) = tetSet t := by
  rw [interior_tetSet_eq t hdet, tetSet_eq_image_stdSimplex3]
  have h1 : tetAffine t '' openSimplex3 = tetHomeo t hdet '' openSimplex3 := rfl
  rw [h1, ← (tetHomeo t hdet).image_closure, closure_openSimplex3]
  rfl

private lemma isClosed_tetSet (t : RTet) : IsClosed (tetSet t) := by
  rw [tetSet_eq_image_stdSimplex3]
  have hcont : Continuous (tetAffine t) := continuous_const.add (continuous_mulVec (tetEdgeMat t))
  exact (isCompact_stdSimplex3.image hcont).isClosed

private lemma volume_tetAffine_image (t : RTet) (s : Set R3) :
    MeasureTheory.volume (tetAffine t '' s) =
      ENNReal.ofReal |tetDet t| * MeasureTheory.volume s := by
  have hcomp : tetAffine t '' s = (fun x => -t 0 + x) ⁻¹' (Matrix.toLin' (tetEdgeMat t) '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, tetAffine, Matrix.toLin'_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, by simp⟩
    · rintro ⟨w, hw, heq⟩
      refine ⟨w, hw, ?_⟩
      have : t 0 + (tetEdgeMat t).mulVec w = t 0 + (-t 0 + y) := by rw [heq]
      simpa using this
  rw [hcomp, MeasureTheory.measure_preimage_add, MeasureTheory.Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', det_tetEdgeMat]

private lemma volume_tetSet (t : RTet) :
    MeasureTheory.volume (tetSet t) =
      ENNReal.ofReal |tetDet t| * MeasureTheory.volume stdSimplex3 := by
  rw [tetSet_eq_image_stdSimplex3, volume_tetAffine_image]

private lemma volume_interior_tetSet (t : RTet) (hdet : tetDet t ≠ 0) :
    MeasureTheory.volume (interior (tetSet t)) =
      ENNReal.ofReal |tetDet t| * MeasureTheory.volume stdSimplex3 := by
  rw [interior_tetSet_eq t hdet, volume_tetAffine_image, volume_openSimplex3_eq]

private lemma list_sum_map_eq_fin {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (a :: l).length => f (a :: l)[i])).symm

private lemma volume_biUnion_tetSet (ts : List RTet)
    (hdet : ∀ t ∈ ts, tetDet t ≠ 0)
    (hdisj : ts.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2))) :
    MeasureTheory.volume (⋃ t ∈ ts, tetSet t) =
      ENNReal.ofReal (ts.map fun t => |tetDet t|).sum * MeasureTheory.volume stdSimplex3 := by
  have hsum_eq : (∑ i : Fin ts.length, ENNReal.ofReal |tetDet ts[i]|) =
      ENNReal.ofReal (ts.map fun t => |tetDet t|).sum := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    congr 1
    rw [list_sum_map_eq_fin]
  have hle : MeasureTheory.volume (⋃ t ∈ ts, tetSet t) ≤
      ENNReal.ofReal (ts.map fun t => |tetDet t|).sum * MeasureTheory.volume stdSimplex3 := by
    have hun : (⋃ t ∈ ts, tetSet t) = ⋃ i ∈ (Finset.univ : Finset (Fin ts.length)), tetSet ts[i] := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨t, ht, hx⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        exact ⟨⟨i, hi⟩, hx⟩
      · rintro ⟨i, hx⟩
        exact ⟨ts[i], List.getElem_mem _, hx⟩
    rw [hun]
    calc MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset (Fin ts.length)), tetSet ts[i])
        ≤ ∑ i : Fin ts.length, MeasureTheory.volume (tetSet ts[i]) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ i : Fin ts.length, ENNReal.ofReal |tetDet ts[i]| * MeasureTheory.volume stdSimplex3 := by
          refine Finset.sum_congr rfl fun i _ => volume_tetSet ts[i]
      _ = (∑ i : Fin ts.length, ENNReal.ofReal |tetDet ts[i]|) * MeasureTheory.volume stdSimplex3 := by
          rw [Finset.sum_mul]
      _ = ENNReal.ofReal (ts.map fun t => |tetDet t|).sum * MeasureTheory.volume stdSimplex3 := by
          rw [hsum_eq]
  have hge : ENNReal.ofReal (ts.map fun t => |tetDet t|).sum * MeasureTheory.volume stdSimplex3 ≤
      MeasureTheory.volume (⋃ t ∈ ts, tetSet t) := by
    have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin ts.length)), interior (tetSet ts[i])) ⊆
        ⋃ t ∈ ts, tetSet t := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      exact ⟨ts[i], List.getElem_mem _, interior_subset hi⟩
    have hpd : ((Finset.univ : Finset (Fin ts.length)) : Set (Fin ts.length)).PairwiseDisjoint
        (fun i => interior (tetSet ts[i])) := by
      intro i _ j _ hij
      have hpw := List.pairwise_iff_getElem.mp hdisj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hpw i.1 j.1 i.2 j.2 hlt
      · exact (hpw j.1 i.1 j.2 i.2 hgt).symm
    have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin ts.length)), MeasurableSet (interior (tetSet ts[i])) :=
      fun _ _ => isOpen_interior.measurableSet
    calc ENNReal.ofReal (ts.map fun t => |tetDet t|).sum * MeasureTheory.volume stdSimplex3
        = (∑ i : Fin ts.length, ENNReal.ofReal |tetDet ts[i]|) * MeasureTheory.volume stdSimplex3 := by
          rw [hsum_eq]
      _ = ∑ i : Fin ts.length, ENNReal.ofReal |tetDet ts[i]| * MeasureTheory.volume stdSimplex3 := by
          rw [Finset.sum_mul]
      _ = ∑ i : Fin ts.length, MeasureTheory.volume (interior (tetSet ts[i])) := by
          refine Finset.sum_congr rfl fun i _ => (volume_interior_tetSet ts[i] (hdet _ (List.getElem_mem _))).symm
      _ = MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset (Fin ts.length)), interior (tetSet ts[i])) :=
          (MeasureTheory.measure_biUnion_finset hpd hmeas).symm
      _ ≤ MeasureTheory.volume (⋃ t ∈ ts, tetSet t) := MeasureTheory.measure_mono hsub
  exact le_antisymm hle hge

private lemma union_eq_of_sub_and_sum_det (Cs As : List RTet)
    (hCdet : ∀ c ∈ Cs, tetDet c ≠ 0)
    (hCdisj : Cs.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (hAdet : ∀ a ∈ As, tetDet a ≠ 0)
    (hAdisj : As.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (hsub : ∀ c ∈ Cs, ∃ a ∈ As, tetSet c ⊆ tetSet a)
    (hsum : (Cs.map fun c => |tetDet c|).sum = (As.map fun a => |tetDet a|).sum) :
    (⋃ c ∈ Cs, tetSet c) = (⋃ a ∈ As, tetSet a) := by
  have hCA : (⋃ c ∈ Cs, tetSet c) ⊆ (⋃ a ∈ As, tetSet a) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨a, ha, hca⟩ := hsub c hc
    exact ⟨a, ha, hca hxc⟩
  have hvolC := volume_biUnion_tetSet Cs hCdet hCdisj
  have hvolA := volume_biUnion_tetSet As hAdet hAdisj
  have hvolEq : MeasureTheory.volume (⋃ c ∈ Cs, tetSet c) =
      MeasureTheory.volume (⋃ a ∈ As, tetSet a) := by
    rw [hvolC, hvolA, hsum]
  have hCfin : MeasureTheory.volume (⋃ c ∈ Cs, tetSet c) ≠ ⊤ := by
    rw [hvolC]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_stdSimplex3_lt_top.ne
  have hCclosed : IsClosed (⋃ c ∈ Cs, tetSet c) := by
    have hun : (⋃ c ∈ Cs, tetSet c) = ⋃ c ∈ Cs.toFinset, tetSet c := by
      ext x; simp
    rw [hun]
    exact Cs.toFinset.finite_toSet.isClosed_biUnion fun c _ => isClosed_tetSet c
  have hdiff0 : MeasureTheory.volume ((⋃ a ∈ As, tetSet a) \ (⋃ c ∈ Cs, tetSet c)) = 0 := by
    rw [MeasureTheory.measure_sdiff hCA hCclosed.measurableSet.nullMeasurableSet hCfin,
      hvolEq, tsub_self]
  apply Set.Subset.antisymm hCA
  intro x hxA
  by_contra hxC
  simp only [Set.mem_iUnion] at hxA
  obtain ⟨a, ha, hxa⟩ := hxA
  have hclos : x ∈ closure (interior (tetSet a)) := by
    rw [closure_interior_tetSet a (hAdet a ha)]
    exact hxa
  have hUopen : IsOpen ((⋃ c ∈ Cs, tetSet c)ᶜ) := hCclosed.isOpen_compl
  obtain ⟨y, hyU, hyInt⟩ := mem_closure_iff.mp hclos _ hUopen hxC
  have hopen : IsOpen ((⋃ c ∈ Cs, tetSet c)ᶜ ∩ interior (tetSet a)) := hUopen.inter isOpen_interior
  have hne : ((⋃ c ∈ Cs, tetSet c)ᶜ ∩ interior (tetSet a)).Nonempty := ⟨y, hyU, hyInt⟩
  have hpos : 0 < MeasureTheory.volume ((⋃ c ∈ Cs, tetSet c)ᶜ ∩ interior (tetSet a)) :=
    hopen.measure_pos MeasureTheory.volume hne
  have hsubDiff : (⋃ c ∈ Cs, tetSet c)ᶜ ∩ interior (tetSet a) ⊆
      (⋃ a ∈ As, tetSet a) \ (⋃ c ∈ Cs, tetSet c) := by
    intro z ⟨hzU, hzInt⟩
    refine ⟨?_, hzU⟩
    exact Set.mem_biUnion ha (interior_subset hzInt)
  have hle0 : MeasureTheory.volume ((⋃ c ∈ Cs, tetSet c)ᶜ ∩ interior (tetSet a)) ≤ 0 :=
    hdiff0 ▸ MeasureTheory.measure_mono hsubDiff
  exact not_lt_of_ge hle0 hpos

/-! #### Algebraic evaluation and geometric soundness -/

private lemma evalPTet_qTetToPTet (t : QTet) (α : ℝ) :
    evalPTet (qTetToPTet t) α = evalQTet t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalPTet, evalPVec3, qTetToPTet, pTetAt, pVec3At, qpEval_qpConst, evalQTet]

private lemma qpEval_pVec3Dot (u v : PVec3) (α : ℝ) :
    qpEval (pVec3Dot u v) α = dot3 (evalPVec3 u α) (evalPVec3 v α) := by
  simp [pVec3Dot, qpEval_qpAdd, qpEval_qpMul, dot3, Fin.sum_univ_three, evalPVec3, pVec3At]

private lemma evalPVec3_pVec3Sub (u v : PVec3) (α : ℝ) :
    evalPVec3 (pVec3Sub u v) α = sub3 (evalPVec3 u α) (evalPVec3 v α) := by
  ext j; fin_cases j <;> simp [pVec3Sub, evalPVec3, pVec3At, qpEval_qpSub, sub3]

private lemma qpEval_pTetDet (t : PTet) (α : ℝ) :
    qpEval (pTetDet t) α = tetDet (evalPTet t α) := by
  unfold pTetDet pDet3 tetDet
  rw [Matrix.det_fin_three]
  have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [qpEval_qpAdd, qpEval_qpSub, qpEval_qpMul, pVec3Sub, evalPTet, evalPVec3, pTetAt, pVec3At,
    Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2]
  ring

private lemma evalPTet_pApplyIsoTet (R : PMat3) (b : PVec3) (t : PTet) (α : ℝ) :
    evalPTet (pApplyIsoTet R b t) α =
      fun i => applyIso (evalPMat3 R α) (evalPVec3 b α) (evalPTet t α i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalPTet, evalPVec3, evalPMat3, pApplyIsoTet, pApplyIsoVec, pTetAt, pMat3At, pVec3At,
      pVec3Dot, qpEval_qpAdd, qpEval_qpMul, applyIso, Fin.sum_univ_three]

private lemma applyIso_image_tetSet (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (t : RTet) :
    applyIso R b '' tetSet t = tetSet (fun i => applyIso R b (t i)) := by
  let f : R3 →ᵃ[ℝ] R3 :=
    { toFun := applyIso R b
      linear := Matrix.toLin' R
      map_vadd' := fun p v => by
        ext i
        simp only [vadd_eq_add, Pi.add_apply, applyIso, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          mul_add, Finset.sum_add_distrib]
        ring }
  have h : applyIso R b '' convexHull ℝ (Set.range t) = convexHull ℝ (applyIso R b '' Set.range t) :=
    f.image_convexHull (Set.range t)
  rw [tetSet, tetSet, h, ← Set.range_comp]
  rfl

private lemma qpEval_pSumAbsDet {lo hi : QEnc} {ts : List PTet} {α : ℝ}
    (hα : α ∈ Set.Icc (evalQ lo) (evalQ hi))
    (hne : ts.all (fun t => algNeZeroB lo hi (pTetDet t)) = true) :
    qpEval (pSumAbsDet lo hi ts) α = (ts.map fun t => |tetDet (evalPTet t α)|).sum := by
  induction ts with
  | nil => simp [pSumAbsDet, qpEval]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hne
    simp only [pSumAbsDet, List.foldr_cons, List.map_cons, List.sum_cons]
    rw [qpEval_qpAdd, algAbsSign_sound hα hne.1, qpEval_pTetDet]
    change _ + qpEval (pSumAbsDet lo hi ts) α = _
    rw [ih hne.2]

private lemma checkAlgLink_sound {ctx : AlgCtx} {a : AlgEnc} {g q : QPoly} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (h : checkAlgLink ctx a g q = true) :
    RepresentsAlg a (qpEval g α) := by
  unfold checkAlgLink at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hiso, hioo⟩, hzero⟩
  obtain ⟨x, hx⟩ := isoCheckB_sound hiso
  have hin : qpEval g α ∈ Set.Icc (evalQ a.2.1) (evalQ a.2.2) := algInIooB_sound hα hioo
  have hroot : evalPoly (stripZeros a.1) (qpEval g α) = 0 := by
    have := algZeroB_sound hM hzero
    rwa [qpEval_qpComposeZ] at this
  have heq : qpEval g α = x := hx.2.2.2.2 (qpEval g α) hin hroot
  rw [heq]
  exact (representsAlg_stripZeros a x).mp hx

private lemma checkVecLink_sound {ctx : AlgCtx} {enc : Fin 3 → AlgEnc} {g q : PVec3} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (h : checkVecLink ctx enc g q = true) :
    ∀ j : Fin 3, RepresentsAlg (enc j) (evalPVec3 g α j) := by
  unfold checkVecLink at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  intro j
  fin_cases j
  · exact checkAlgLink_sound hM hα h0
  · exact checkAlgLink_sound hM hα h1
  · exact checkAlgLink_sound hM hα h2

private lemma checkTetLink_sound {ctx : AlgCtx} {enc : AlgTet} {g q : PTet} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (h : checkTetLink ctx enc g q = true) :
    ∀ i j, RepresentsAlg (enc i j) (evalPTet g α i j) := by
  unfold checkTetLink at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  intro i j
  fin_cases i
  · exact checkVecLink_sound hM hα h0 j
  · exact checkVecLink_sound hM hα h1 j
  · exact checkVecLink_sound hM hα h2 j
  · exact checkVecLink_sound hM hα h3 j

private lemma checkMatLink_sound {ctx : AlgCtx} {enc : Fin 3 → Fin 3 → AlgEnc} {g q : PMat3} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (h : checkMatLink ctx enc g q = true) :
    ∀ i j, RepresentsAlg (enc i j) (evalPMat3 g α i j) := by
  unfold checkMatLink at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  intro i j
  fin_cases i
  · exact checkVecLink_sound hM hα h0 j
  · exact checkVecLink_sound hM hα h1 j
  · exact checkVecLink_sound hM hα h2 j

private lemma checkOrtho_sound {M : QPoly} {R qO : PMat3} {α : ℝ}
    (hM : qpEval M α = 0)
    (h : checkOrtho M R qO = true) :
    IsOrthogonal (evalPMat3 R α) := by
  unfold checkOrtho at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three,
      evalPMat3, Matrix.of_apply, pMat3At, pVec3At, ↓reduceIte]
  · have := algZeroB_sound hM h00
    simp only [qpEval_qpSub, qpEval_qpConst, evalQ_qOne, qpEval_pVec3Dot, dot3, Fin.sum_univ_three,
      evalPVec3, pCol, pVec3At] at this; linarith
  · have := algZeroB_sound hM h01
    simp only [qpEval_pVec3Dot, dot3, Fin.sum_univ_three, evalPVec3, pCol, pVec3At] at this; exact this
  · have := algZeroB_sound hM h02
    simp only [qpEval_pVec3Dot, dot3, Fin.sum_univ_three, evalPVec3, pCol, pVec3At] at this; exact this
  · have := algZeroB_sound hM h10
    simp only [qpEval_pVec3Dot, dot3, Fin.sum_univ_three, evalPVec3, pCol, pVec3At] at this; exact this
  · have := algZeroB_sound hM h11
    simp only [qpEval_qpSub, qpEval_qpConst, evalQ_qOne, qpEval_pVec3Dot, dot3, Fin.sum_univ_three,
      evalPVec3, pCol, pVec3At] at this; linarith
  · have := algZeroB_sound hM h12
    simp only [qpEval_pVec3Dot, dot3, Fin.sum_univ_three, evalPVec3, pCol, pVec3At] at this; exact this
  · have := algZeroB_sound hM h20
    simp only [qpEval_pVec3Dot, dot3, Fin.sum_univ_three, evalPVec3, pCol, pVec3At] at this; exact this
  · have := algZeroB_sound hM h21
    simp only [qpEval_pVec3Dot, dot3, Fin.sum_univ_three, evalPVec3, pCol, pVec3At] at this; exact this
  · have := algZeroB_sound hM h22
    simp only [qpEval_qpSub, qpEval_qpConst, evalQ_qOne, qpEval_pVec3Dot, dot3, Fin.sum_univ_three,
      evalPVec3, pCol, pVec3At] at this; linarith

private lemma disjoint_interior_of_sep_plane {t1 t2 : RTet} (n : R3) (c : ℝ)
    (hn : n ≠ 0)
    (h1 : ∀ i : Fin 4, dot3 n (t1 i) ≤ c)
    (h2 : ∀ i : Fin 4, c ≤ dot3 n (t2 i)) :
    Disjoint (interior (tetSet t1)) (interior (tetSet t2)) := by
  have h1all : ∀ x ∈ tetSet t1, dot3 n x ≤ c := by
    have hconv : Convex ℝ {x : R3 | dot3 n x ≤ c} := by
      intro x hx y hy a b ha hb hab
      change dot3 n x ≤ c at hx
      change dot3 n y ≤ c at hy
      change dot3 n (a • x + b • y) ≤ c
      have hlin : dot3 n (a • x + b • y) = a * dot3 n x + b * dot3 n y := by
        simp [dot3, Fin.sum_univ_three]; ring
      have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      rw [hlin]; nlinarith
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    exact h1 i
  have h2all : ∀ x ∈ tetSet t2, c ≤ dot3 n x := by
    have hconv : Convex ℝ {x : R3 | c ≤ dot3 n x} := by
      intro x hx y hy a b ha hb hab
      change c ≤ dot3 n x at hx
      change c ≤ dot3 n y at hy
      change c ≤ dot3 n (a • x + b • y)
      have hlin : dot3 n (a • x + b • y) = a * dot3 n x + b * dot3 n y := by
        simp [dot3, Fin.sum_univ_three]; ring
      have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      rw [hlin]; nlinarith
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    exact h2 i
  have hnn : 0 < dot3 n n := by
    have hne : ∃ k : Fin 3, n k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hn (funext hall)
    obtain ⟨k, hk⟩ := hne
    have hsq : ∀ j : Fin 3, 0 ≤ n j * n j := fun j => mul_self_nonneg (n j)
    have hkpos : 0 < n k * n k := mul_self_pos.mpr hk
    unfold dot3
    rw [Fin.sum_univ_three]
    fin_cases k
    · change 0 < n 0 * n 0 at hkpos; linarith [hsq 0, hsq 1, hsq 2]
    · change 0 < n 1 * n 1 at hkpos; linarith [hsq 0, hsq 1, hsq 2]
    · change 0 < n 2 * n 2 at hkpos; linarith [hsq 0, hsq 1, hsq 2]
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨ε1, hε1, hb1⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx1)
  obtain ⟨ε2, hε2, hb2⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx2)
  set M := max 1 (‖n‖)
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  set t := min (ε1 / (2 * M)) (ε2 / (2 * M))
  have ht : 0 < t := lt_min (div_pos hε1 (by linarith)) (div_pos hε2 (by linarith))
  have hnorm_le : ‖t • n‖ ≤ t * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    gcongr
    exact le_max_right _ _
  have h1mem : x + t • n ∈ tetSet t1 := by
    apply hb1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hle1 : t ≤ ε1 / (2 * M) := min_le_left _ _
    have h1 : t * M ≤ ε1 / 2 := by
      calc t * M ≤ (ε1 / (2 * M)) * M := by gcongr
        _ = ε1 / 2 := by field_simp [hM.ne']
    linarith
  have h2mem : x - t • n ∈ tetSet t2 := by
    apply hb2
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have hle2 : t ≤ ε2 / (2 * M) := min_le_right _ _
    have h2 : t * M ≤ ε2 / 2 := by
      calc t * M ≤ (ε2 / (2 * M)) * M := by gcongr
        _ = ε2 / 2 := by field_simp [hM.ne']
    linarith
  have hdot1 : dot3 n (x + t • n) ≤ c := h1all _ h1mem
  have hdot2 : c ≤ dot3 n (x - t • n) := h2all _ h2mem
  have heq1 : dot3 n (x + t • n) = dot3 n x + t * dot3 n n := by
    simp [dot3, Fin.sum_univ_three]; ring
  have heq2 : dot3 n (x - t • n) = dot3 n x - t * dot3 n n := by
    simp [dot3, Fin.sum_univ_three]; ring
  rw [heq1] at hdot1
  rw [heq2] at hdot2
  nlinarith

private lemma checkSep_sound {ctx : AlgCtx} {t1 t2 : PTet} {w : SepWit} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (h : checkSep ctx t1 t2 w = true) :
    Disjoint (interior (tetSet (evalPTet t1 α))) (interior (tetSet (evalPTet t2 α))) := by
  unfold checkSep at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hne, a0⟩, a1⟩, a2⟩, a3⟩, b0⟩, b1⟩, b2⟩, b3⟩
  apply disjoint_interior_of_sep_plane (evalPVec3 w.n α) (qpEval w.c α)
  · intro hn0
    simp only [Bool.or_eq_true] at hne
    rcases hne with (hx | hy) | hz
    · exact algNeZeroB_sound hx hα (congrFun hn0 0)
    · exact algNeZeroB_sound hy hα (congrFun hn0 1)
    · exact algNeZeroB_sound hz hα (congrFun hn0 2)
  · intro i
    fin_cases i <;> dsimp only [evalPTet, pTetAt]
    · have := algNonnegB_sound hM hα a0; rw [qpEval_qpSub, qpEval_pVec3Dot] at this; linarith
    · have := algNonnegB_sound hM hα a1; rw [qpEval_qpSub, qpEval_pVec3Dot] at this; linarith
    · have := algNonnegB_sound hM hα a2; rw [qpEval_qpSub, qpEval_pVec3Dot] at this; linarith
    · have := algNonnegB_sound hM hα a3; rw [qpEval_qpSub, qpEval_pVec3Dot] at this; linarith
  · intro i
    fin_cases i <;> dsimp only [evalPTet, pTetAt]
    · have := algNonnegB_sound hM hα b0; rw [qpEval_qpSub, qpEval_pVec3Dot] at this; linarith
    · have := algNonnegB_sound hM hα b1; rw [qpEval_qpSub, qpEval_pVec3Dot] at this; linarith
    · have := algNonnegB_sound hM hα b2; rw [qpEval_qpSub, qpEval_pVec3Dot] at this; linarith
    · have := algNonnegB_sound hM hα b3; rw [qpEval_qpSub, qpEval_pVec3Dot] at this; linarith

private lemma checkPairwiseSep_sound {ctx : AlgCtx} {ts : List PTet} {ws : PairwiseSepWit} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (h : checkPairwiseSep ctx ts ws = true) :
    (ts.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
      Disjoint (interior (tetSet t1)) (interior (tetSet t2)) := by
  unfold checkPairwiseSep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨_, halli⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map] at hi hj
  have hi_row := List.all_eq_true.mp halli i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hi_row
  have hj_ok := List.all_eq_true.mp hi_row.2 j (List.mem_range.mpr hj)
  simp only [hij, decide_true, Bool.not_true, Bool.false_or] at hj_ok
  have hsep := checkSep_sound hM hα hj_ok
  have hgi : ts.getD i defaultPTet = ts[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have hgj : ts.getD j defaultPTet = ts[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hgi, hgj] at hsep
  simpa using hsep

private lemma checkBary_sound {ctx : AlgCtx} {A : PTet} {v : PVec3} {w : BaryWit} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (h : checkBary ctx A v w = true) :
    evalPVec3 v α ∈ tetSet (evalPTet A α) := by
  unfold checkBary at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, hS⟩, c0⟩, c1⟩, c2⟩
  let lam : Fin 4 → ℝ := fun i => match i with
    | 0 => qpEval w.l0 α
    | 1 => qpEval w.l1 α
    | 2 => qpEval w.l2 α
    | 3 => qpEval w.l3 α
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ lam i := by
    intro i _
    fin_cases i
    · exact algNonnegB_sound hM hα n0
    · exact algNonnegB_sound hM hα n1
    · exact algNonnegB_sound hM hα n2
    · exact algNonnegB_sound hM hα n3
  have hsum : ∑ i : Fin 4, lam i = 1 := by
    have := algZeroB_sound hM hS
    simp only [qpEval_qpSub, qpEval_qpAdd, qpEval_qpConst, evalQ_qOne] at this
    rw [Fin.sum_univ_four]; dsimp only [lam]; linarith
  have hmem : ∑ i : Fin 4, lam i • evalPTet A α i ∈ tetSet (evalPTet A α) :=
    (convex_convexHull ℝ (Set.range (evalPTet A α))).sum_mem hnonneg hsum fun i _ =>
      subset_convexHull ℝ (Set.range (evalPTet A α)) ⟨i, rfl⟩
  convert hmem using 1
  ext j
  rw [Finset.sum_apply, Fin.sum_univ_four]
  fin_cases j
  · have := algZeroB_sound hM c0
    simp only [qpEval_qpSub, pLinComb4, qpEval_qpAdd, qpEval_qpMul] at this
    dsimp only [evalPVec3, evalPTet, pTetAt, pVec3At, lam, Pi.smul_apply, smul_eq_mul]
    linarith
  · have := algZeroB_sound hM c1
    simp only [qpEval_qpSub, pLinComb4, qpEval_qpAdd, qpEval_qpMul] at this
    dsimp only [evalPVec3, evalPTet, pTetAt, pVec3At, lam, Pi.smul_apply, smul_eq_mul]
    linarith
  · have := algZeroB_sound hM c2
    simp only [qpEval_qpSub, pLinComb4, qpEval_qpAdd, qpEval_qpMul] at this
    dsimp only [evalPVec3, evalPTet, pTetAt, pVec3At, lam, Pi.smul_apply, smul_eq_mul]
    linarith

private lemma checkSubTet_sound {ctx : AlgCtx} {As : List PTet} {C : PTet} {w : SubTetWit} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (h : checkSubTet ctx As C w = true) :
    ∃ a ∈ As.map (fun t => evalPTet t α), tetSet (evalPTet C α) ⊆ tetSet a := by
  unfold checkSubTet at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hlt, b0⟩, b1⟩, b2⟩, b3⟩
  have hget : As.getD w.idx defaultPTet = As[w.idx] := by simp [List.getD_eq_getElem?_getD, hlt]
  rw [hget] at b0 b1 b2 b3
  refine ⟨evalPTet As[w.idx] α, List.mem_map_of_mem (List.getElem_mem hlt), ?_⟩
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact checkBary_sound hM hα b0
  · exact checkBary_sound hM hα b1
  · exact checkBary_sound hM hα b2
  · exact checkBary_sound hM hα b3

private lemma checkCommonRef_sound {ctx : AlgCtx} {As Bs : List PTet} {ref : CommonRefWit} {α : ℝ}
    (hM : qpEval ctx.1 α = 0)
    (hα : α ∈ Set.Icc (evalQ ctx.2.1) (evalQ ctx.2.2))
    (hAdet : As.all (fun t => algNeZeroB ctx.2.1 ctx.2.2 (pTetDet t)) = true)
    (hBdet : Bs.all (fun t => algNeZeroB ctx.2.1 ctx.2.2 (pTetDet t)) = true)
    (hAdisj : (As.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
      Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (hBdisj : (Bs.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
      Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (h : checkCommonRef ctx As Bs ref = true) :
    (⋃ a ∈ As.map (fun t => evalPTet t α), tetSet a) =
      (⋃ b ∈ Bs.map (fun t => evalPTet t α), tetSet b) := by
  unfold checkCommonRef at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hCnd, hCsep⟩, _⟩, hsubA⟩, _⟩, hsubB⟩, hvA⟩, hvB⟩
  have hCdet' : ∀ c ∈ ref.cs.map (fun t => evalPTet t α), tetDet c ≠ 0 := by
    intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨t, ht, rfl⟩
    rw [← qpEval_pTetDet t α]
    exact algNeZeroB_sound (List.all_eq_true.mp hCnd t ht) hα
  have hAdet' : ∀ a ∈ As.map (fun t => evalPTet t α), tetDet a ≠ 0 := by
    intro a ha; rw [List.mem_map] at ha; rcases ha with ⟨t, ht, rfl⟩
    rw [← qpEval_pTetDet t α]
    exact algNeZeroB_sound (List.all_eq_true.mp hAdet t ht) hα
  have hBdet' : ∀ b ∈ Bs.map (fun t => evalPTet t α), tetDet b ≠ 0 := by
    intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨t, ht, rfl⟩
    rw [← qpEval_pTetDet t α]
    exact algNeZeroB_sound (List.all_eq_true.mp hBdet t ht) hα
  have hCdisj' := checkPairwiseSep_sound hM hα hCsep
  have hsubA' : ∀ c ∈ ref.cs.map (fun t => evalPTet t α),
      ∃ a ∈ As.map (fun t => evalPTet t α), tetSet c ⊆ tetSet a := by
    intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨t, ht, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hok := List.all_eq_true.mp hsubA i (List.mem_range.mpr hi)
    have hget : ref.cs.getD i defaultPTet = ref.cs[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget] at hok
    exact checkSubTet_sound hM hα hok
  have hsubB' : ∀ c ∈ ref.cs.map (fun t => evalPTet t α),
      ∃ b ∈ Bs.map (fun t => evalPTet t α), tetSet c ⊆ tetSet b := by
    intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨t, ht, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hok := List.all_eq_true.mp hsubB i (List.mem_range.mpr hi)
    have hget : ref.cs.getD i defaultPTet = ref.cs[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget] at hok
    exact checkSubTet_sound hM hα hok
  have hsumA : ((ref.cs.map fun t => evalPTet t α).map fun c => |tetDet c|).sum =
      ((As.map fun t => evalPTet t α).map fun a => |tetDet a|).sum := by
    have h0 := algZeroB_sound hM hvA
    rw [qpEval_qpSub, qpEval_pSumAbsDet hα hCnd, qpEval_pSumAbsDet hα hAdet] at h0
    simp only [List.map_map, Function.comp_def]
    linarith
  have hsumB : ((ref.cs.map fun t => evalPTet t α).map fun c => |tetDet c|).sum =
      ((Bs.map fun t => evalPTet t α).map fun b => |tetDet b|).sum := by
    have h0 := algZeroB_sound hM hvB
    rw [qpEval_qpSub, qpEval_pSumAbsDet hα hCnd, qpEval_pSumAbsDet hα hBdet] at h0
    simp only [List.map_map, Function.comp_def]
    linarith
  have hCA := union_eq_of_sub_and_sum_det _ _ hCdet' hCdisj' hAdet' hAdisj hsubA' hsumA
  have hCB := union_eq_of_sub_and_sum_det _ _ hCdet' hCdisj' hBdet' hBdisj hsubB' hsumB
  rw [← hCA, hCB]

private lemma checkWithWitness_sound {P Q : List QTet} {cert : List (AlgTet × AlgIso)} {W : Witness}
    (h : checkWithWitness P Q cert W = true) :
    ValidScissorsCert P Q cert := by
  unfold checkWithWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMiso, hlen⟩, hlinks⟩, hPnd⟩, hQnd⟩, hAnd⟩, hAImgnd⟩,
    hsepP⟩, hsepQ⟩, hsepA⟩, hsepAImg⟩, hrefP⟩, hrefQ⟩
  obtain ⟨α, hαRep⟩ := isoCheckB_sound hMiso
  have hαIcc : α ∈ Set.Icc (evalQ W.lo) (evalQ W.hi) := hαRep.2.2.1
  have hM0 : qpEval (zToQPoly W.mInt) α = 0 := by rw [qpEval_zToQPoly]; exact hαRep.2.2.2.1
  let pieces : List (RTet × Matrix (Fin 3) (Fin 3) ℝ × R3) :=
    W.pWits.map fun w => (evalPTet w.pTet α, evalPMat3 w.pR α, evalPVec3 w.pB α)
  refine ⟨pieces, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [pieces, hlen], fun i hi1 hi2 => ?_⟩
    have hok := List.all_eq_true.mp hlinks i (List.mem_range.mpr hi1)
    have hgc : cert.getD i defaultCertItem = cert[i] := by simp [List.getD_eq_getElem?_getD, hi1]
    have hgw : W.pWits.getD i defaultPieceLinkWit = W.pWits[i] := by
      simp [List.getD_eq_getElem?_getD, hlen, hi1]
    rw [hgc, hgw] at hok
    unfold checkPieceLink at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨ht, hm⟩, hv⟩, _⟩
    simp only [pieces, List.get_eq_getElem, List.getElem_map]
    exact ⟨checkTetLink_sound hM0 hαIcc ht, checkMatLink_sound hM0 hαIcc hm,
      checkVecLink_sound hM0 hαIcc hv⟩
  · intro p hp
    simp only [pieces, List.mem_map] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : i < cert.length := hlen ▸ hi
    have hok := List.all_eq_true.mp hlinks i (List.mem_range.mpr hi')
    have hgw : W.pWits.getD i defaultPieceLinkWit = W.pWits[i] := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hgw] at hok
    unfold checkPieceLink at hok
    simp only [Bool.and_eq_true] at hok
    have hdet : tetDet (evalPTet W.pWits[i].pTet α) ≠ 0 := by
      rw [← qpEval_pTetDet]
      exact algNeZeroB_sound (List.all_eq_true.mp hAnd _ (List.mem_map_of_mem (List.getElem_mem hi))) hαIcc
    exact ⟨hdet, checkOrtho_sound hM0 hok.2⟩
  · have hAdisj := checkPairwiseSep_sound hM0 hαIcc hsepA
    rw [List.pairwise_iff_getElem] at hAdisj ⊢
    intro i j hi hj hij
    simp only [pieces, List.length_map, List.getElem_map] at hi hj ⊢
    simpa [List.getElem_map] using hAdisj i j (by simpa using hi) (by simpa using hj) hij
  · have hImgdisj := checkPairwiseSep_sound hM0 hαIcc hsepAImg
    rw [List.pairwise_iff_getElem] at hImgdisj ⊢
    intro i j hi hj hij
    simp only [pieces, List.length_map, List.getElem_map] at hi hj ⊢
    have hsep := hImgdisj i j (by simpa using hi) (by simpa using hj) hij
    simp only [List.getElem_map, evalPTet_pApplyIsoTet] at hsep
    rwa [applyIso_image_tetSet, applyIso_image_tetSet]
  · have hPdisj := checkPairwiseSep_sound (ctx := (zToQPoly W.mInt, W.lo, W.hi)) hM0 hαIcc hsepP
    have hAdisj := checkPairwiseSep_sound (ctx := (zToQPoly W.mInt, W.lo, W.hi)) hM0 hαIcc hsepA
    have heq := checkCommonRef_sound (ctx := (zToQPoly W.mInt, W.lo, W.hi)) hM0 hαIcc hAnd hPnd hAdisj hPdisj hrefP
    have hL : (⋃ p ∈ pieces, tetSet p.1) =
        ⋃ a ∈ (W.pWits.map fun w => w.pTet).map (fun t => evalPTet t α), tetSet a := by
      ext x
      simp only [pieces, Set.mem_iUnion, List.mem_map, exists_prop]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩; exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hx⟩
      · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hx⟩; exact ⟨_, ⟨w, hw, rfl⟩, hx⟩
    have hR : polyUnion P = ⋃ b ∈ (P.map qTetToPTet).map (fun t => evalPTet t α), tetSet b := by
      ext x
      simp only [polyUnion, Set.mem_iUnion, List.mem_map, exists_prop]
      constructor
      · rintro ⟨t, ht, hx⟩; exact ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, by rwa [evalPTet_qTetToPTet]⟩
      · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hx⟩; rw [evalPTet_qTetToPTet] at hx; exact ⟨t, ht, hx⟩
    rw [hL, hR, heq]
  · have hQdisj := checkPairwiseSep_sound (ctx := (zToQPoly W.mInt, W.lo, W.hi)) hM0 hαIcc hsepQ
    have hImgdisj := checkPairwiseSep_sound (ctx := (zToQPoly W.mInt, W.lo, W.hi)) hM0 hαIcc hsepAImg
    have heq := checkCommonRef_sound (ctx := (zToQPoly W.mInt, W.lo, W.hi)) hM0 hαIcc hAImgnd hQnd hImgdisj hQdisj hrefQ
    have hL : (⋃ p ∈ pieces, applyIso p.2.1 p.2.2 '' tetSet p.1) =
        ⋃ a ∈ (W.pWits.map fun w => pApplyIsoTet w.pR w.pB w.pTet).map (fun t => evalPTet t α), tetSet a := by
      ext x
      simp only [pieces, Set.mem_iUnion, List.mem_map, exists_prop]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩
        rw [applyIso_image_tetSet] at hx
        refine ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
        rw [evalPTet_pApplyIsoTet]; exact hx
      · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hx⟩
        rw [evalPTet_pApplyIsoTet] at hx
        refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
        rw [applyIso_image_tetSet]
        exact hx
    have hR : polyUnion Q = ⋃ b ∈ (Q.map qTetToPTet).map (fun t => evalPTet t α), tetSet b := by
      ext x
      simp only [polyUnion, Set.mem_iUnion, List.mem_map, exists_prop]
      constructor
      · rintro ⟨t, ht, hx⟩; exact ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, by rwa [evalPTet_qTetToPTet]⟩
      · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hx⟩; rw [evalPTet_qTetToPTet] at hx; exact ⟨t, ht, hx⟩
    rw [hL, hR, heq]

private lemma checkCert_sound (P Q : List QTet) (cert : List (AlgTet × AlgIso))
    (h : checkCert (P, Q, cert) = true) :
    ValidScissorsCert P Q cert := by
  unfold checkCert at h
  cases cert with
  | nil =>
    simp only [List.getElem?_nil, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], List.Forall₂.nil, by simp, List.Pairwise.nil, List.Pairwise.nil,
      by simp [polyUnion], by simp [polyUnion]⟩
  | cons c0 cs =>
    simp only [List.getElem?_cons_zero] at h
    cases hdec : Encodable.decode (α := Witness) (trailingZeros (c0.1 0 0).1) with
    | none => rw [hdec] at h; simp at h
    | some W =>
      rw [hdec] at h
      exact checkWithWitness_sound h


/-! ### Section 5A: Number field K = Q(alpha), polynomial clearing, and uniform interval shrinking -/

private def qEncToRat (q : QEnc) : ℚ :=
  (q.1 : ℚ) / ((q.2 : ℚ) + 1)

private lemma qEncToRat_cast (q : QEnc) : (qEncToRat q : ℝ) = evalQ q := by
  simp [qEncToRat, evalQ]

private lemma qEncToRat_qZero : qEncToRat qZero = 0 := by simp [qEncToRat, qZero]

private lemma qEncToRat_qOfInt (z : ℤ) : qEncToRat (qOfInt z) = (z : ℚ) := by
  simp [qEncToRat, qOfInt]

private lemma qEncToRat_ratToQEnc (r : ℚ) : qEncToRat (ratToQEnc r) = r := by
  have hR : ((qEncToRat (ratToQEnc r) : ℚ) : ℝ) = (r : ℝ) := by
    rw [qEncToRat_cast, evalQ_ratToQEnc]
  exact_mod_cast hR

private lemma qEncToRat_qAdd (x y : QEnc) : qEncToRat (qAdd x y) = qEncToRat x + qEncToRat y := by
  have hR : ((qEncToRat (qAdd x y) : ℚ) : ℝ) = ((qEncToRat x + qEncToRat y : ℚ) : ℝ) := by
    push_cast; rw [qEncToRat_cast, qEncToRat_cast, qEncToRat_cast, evalQ_qAdd]
  exact_mod_cast hR

private lemma qEncToRat_qMul (x y : QEnc) : qEncToRat (qMul x y) = qEncToRat x * qEncToRat y := by
  have hR : ((qEncToRat (qMul x y) : ℚ) : ℝ) = ((qEncToRat x * qEncToRat y : ℚ) : ℝ) := by
    push_cast; rw [qEncToRat_cast, qEncToRat_cast, qEncToRat_cast, evalQ_qMul]
  exact_mod_cast hR

private noncomputable def qPolyToRatPoly : QPoly → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C (qEncToRat c) + Polynomial.X * qPolyToRatPoly cs

private noncomputable def ratPolyToQPoly (p : Polynomial ℚ) : QPoly :=
  (List.range (p.natDegree + 1)).map fun i => ratToQEnc (p.coeff i)

private lemma aeval_qPolyToRatPoly (g : QPoly) (x : ℝ) :
    Polynomial.aeval x (qPolyToRatPoly g) = qpEval g x := by
  induction g with
  | nil => simp [qPolyToRatPoly, qpEval]
  | cons c cs ih =>
    simp only [qPolyToRatPoly, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ih, qpEval]
    change (qEncToRat c : ℝ) + x * qpEval cs x = evalQ c + x * qpEval cs x; rw [qEncToRat_cast]

private lemma coeff_qPolyToRatPoly (g : QPoly) (i : ℕ) :
    (qPolyToRatPoly g).coeff i = qEncToRat (g.getD i qZero) := by
  induction g generalizing i with
  | nil => simp [qPolyToRatPoly, qEncToRat_qZero]
  | cons c cs ih =>
    cases i with
    | zero => simp [qPolyToRatPoly]
    | succ k =>
      simp only [qPolyToRatPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, List.getD_cons_succ]
      exact ih k

private lemma qpEval_ratPolyToQPoly (p : Polynomial ℚ) (x : ℝ) :
    qpEval (ratPolyToQPoly p) x = Polynomial.aeval x p := by
  rw [Polynomial.aeval_eq_sum_range]
  have hlen : (ratPolyToQPoly p).length ≤ p.natDegree + 1 := by simp [ratPolyToQPoly]
  rw [qpEval_sum_getD (ratPolyToQPoly p) (p.natDegree + 1) hlen x]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < p.natDegree + 1 := Finset.mem_range.mp hi
  have hget : (ratPolyToQPoly p).getD i qZero = ratToQEnc (p.coeff i) := by
    simp [ratPolyToQPoly, List.getD_eq_getElem?_getD, hi']
  rw [hget, evalQ_ratToQEnc, Algebra.smul_def]; rfl

private lemma qPolyToRatPoly_ratPolyToQPoly (p : Polynomial ℚ) :
    qPolyToRatPoly (ratPolyToQPoly p) = p := by
  ext i
  rw [coeff_qPolyToRatPoly]
  by_cases hi : i < p.natDegree + 1
  · have hget : (ratPolyToQPoly p).getD i qZero = ratToQEnc (p.coeff i) := by
      simp [ratPolyToQPoly, List.getD_eq_getElem?_getD, hi]
    rw [hget, qEncToRat_ratToQEnc]
  · have hget : (ratPolyToQPoly p).getD i qZero = qZero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [ratPolyToQPoly]; omega)]
      rfl
    rw [hget, qEncToRat_qZero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma qPolyToRatPoly_qpAdd (p q : QPoly) :
    qPolyToRatPoly (qpAdd p q) = qPolyToRatPoly p + qPolyToRatPoly q := by
  ext i
  rw [Polynomial.coeff_add, coeff_qPolyToRatPoly, coeff_qPolyToRatPoly, coeff_qPolyToRatPoly]
  by_cases hi : i < max p.length q.length
  · have hget : (qpAdd p q).getD i qZero = qAdd (p.getD i qZero) (q.getD i qZero) := by
      simp [qpAdd, List.getD_eq_getElem?_getD, hi]
    rw [hget, qEncToRat_qAdd]
  · have hge : max p.length q.length ≤ i := Nat.le_of_not_lt hi
    have h1 : (qpAdd p q).getD i qZero = qZero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [qpAdd]; exact ⟨le_trans (le_max_left _ _) hge, le_trans (le_max_right _ _) hge⟩)]; rfl
    have h2 : p.getD i qZero = qZero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_trans (le_max_left _ _) hge)]; rfl
    have h3 : q.getD i qZero = qZero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_trans (le_max_right _ _) hge)]; rfl
    rw [h1, h2, h3, qEncToRat_qZero, add_zero]

private lemma qPolyToRatPoly_map_qMul (c : QEnc) (q : QPoly) :
    qPolyToRatPoly (q.map (qMul c)) = Polynomial.C (qEncToRat c) * qPolyToRatPoly q := by
  induction q with
  | nil => simp [qPolyToRatPoly]
  | cons d ds ih =>
    simp only [List.map_cons, qPolyToRatPoly, ih, qEncToRat_qMul, map_mul]
    ring

private lemma qPolyToRatPoly_qpMul (p q : QPoly) :
    qPolyToRatPoly (qpMul p q) = qPolyToRatPoly p * qPolyToRatPoly q := by
  induction p with
  | nil => simp [qpMul, qPolyToRatPoly]
  | cons c cs ih =>
    simp only [qpMul, List.foldr_cons]
    rw [qPolyToRatPoly_qpAdd, qPolyToRatPoly_map_qMul, qPolyToRatPoly, qEncToRat_qZero, map_zero,
      zero_add]
    change Polynomial.C (qEncToRat c) * qPolyToRatPoly q + Polynomial.X * qPolyToRatPoly (qpMul cs q) =
      (Polynomial.C (qEncToRat c) + Polynomial.X * qPolyToRatPoly cs) * qPolyToRatPoly q
    rw [ih]; ring

private lemma qpEqB_of_ratPoly_eq {p q : QPoly} (h : qPolyToRatPoly p = qPolyToRatPoly q) :
    qpEqB p q = true := by
  unfold qpEqB
  rw [List.all_eq_true]
  intro i _
  rw [qEqB_iff, ← qEncToRat_cast, ← qEncToRat_cast]
  have hc : (qPolyToRatPoly p).coeff i = (qPolyToRatPoly q).coeff i := by rw [h]
  rw [coeff_qPolyToRatPoly, coeff_qPolyToRatPoly] at hc
  rw [hc]

private lemma isIntegral_of_representsAlg {a : AlgEnc} {x : ℝ} (h : RepresentsAlg a x) :
    IsIntegral ℚ x := by
  rcases h with ⟨hany, _, _, hroot, _⟩
  rw [← isAlgebraic_iff_isIntegral]
  refine ⟨qPolyToRatPoly (zToQPoly a.1), ?_, ?_⟩
  · intro h0
    rw [List.any_eq_true] at hany
    obtain ⟨c, hc, hne⟩ := hany
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hci : (qPolyToRatPoly (zToQPoly a.1)).coeff i = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [coeff_qPolyToRatPoly] at hci
    have hget : (zToQPoly a.1).getD i qZero = qOfInt a.1[i] := by
      simp [zToQPoly, List.getD_eq_getElem?_getD, hi]
    rw [hget, qEncToRat_qOfInt] at hci
    have hz : a.1[i] = 0 := by exact_mod_cast hci
    exact (decide_eq_true_eq.mp hne) hz
  · rw [aeval_qPolyToRatPoly, qpEval_zToQPoly]
    exact hroot

private lemma clearDenom (p : Polynomial ℚ) (hp : p ≠ 0) :
    ∃ cs : List ℤ, ∃ D : ℕ, 0 < D ∧
      (cs ≠ [] → cs.getLast? ≠ some 0) ∧
      cs.any (· ≠ 0) = true ∧
      (∀ y : ℝ, evalPoly cs y = (D : ℝ) * Polynomial.aeval y p) ∧
      qPolyToRatPoly (zToQPoly cs) = Polynomial.C (D : ℚ) * p := by
  set n := p.natDegree
  set D : ℕ := ∏ i ∈ Finset.range (n + 1), (p.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hdvd : ∀ i < n + 1, (p.coeff i).den ∣ D := fun i hi =>
    Finset.dvd_prod_of_mem (fun j => (p.coeff j).den) (Finset.mem_range.mpr hi)
  let cs : List ℤ := (List.range (n + 1)).map fun i => (p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)
  have hcs_coeff : ∀ i < n + 1, ((cs.getD i 0 : ℤ) : ℚ) = (D : ℚ) * p.coeff i := by
    intro i hi
    have hget : cs.getD i 0 = (p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ) := by
      simp [cs, List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hden_pos : (0 : ℚ) < ((p.coeff i).den : ℚ) := by exact_mod_cast (p.coeff i).pos
    have hdiv : ((D / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd i hi)
    push_cast
    have hnd : ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) = p.coeff i := Rat.num_div_den (p.coeff i)
    calc ((p.coeff i).num : ℚ) * ((D / (p.coeff i).den : ℕ) : ℚ)
        = (((p.coeff i).num : ℚ) * (((D / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ))) /
            ((p.coeff i).den : ℚ) := by field_simp [hden_pos.ne']
      _ = (((p.coeff i).num : ℚ) * (D : ℚ)) / ((p.coeff i).den : ℚ) := by rw [hdiv]
      _ = (D : ℚ) * (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) := by ring
      _ = (D : ℚ) * p.coeff i := by rw [hnd]
  have hrat : qPolyToRatPoly (zToQPoly cs) = Polynomial.C (D : ℚ) * p := by
    ext i
    rw [coeff_qPolyToRatPoly, Polynomial.coeff_C_mul]
    by_cases hi : i < n + 1
    · have hget : (zToQPoly cs).getD i qZero = qOfInt (cs.getD i 0) := by
        simp [zToQPoly, cs, List.getD_eq_getElem?_getD, hi]
      rw [hget, qEncToRat_qOfInt, hcs_coeff i hi]
    · have hget : (zToQPoly cs).getD i qZero = qZero := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [zToQPoly, cs]; omega)]; rfl
      rw [hget, qEncToRat_qZero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hlast_ne : cs.getD n 0 ≠ 0 := by
    intro h0
    have hq := hcs_coeff n (Nat.lt_succ_self n)
    rw [h0, Int.cast_zero] at hq
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hlead : p.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    exact mul_ne_zero hDne hlead hq.symm
  have hlen : cs.length = n + 1 := by simp [cs]
  have hlast : cs ≠ [] → cs.getLast? ≠ some 0 := by
    intro _ hgl
    have h1 : cs.getLast? = cs[n]? := by
      rw [List.getLast?_eq_getElem?, hlen]; simp
    rw [h1] at hgl
    have h2 : cs.getD n 0 = 0 := by rw [List.getD_eq_getElem?_getD, hgl]; rfl
    exact hlast_ne h2
  have hany : cs.any (· ≠ 0) = true := by
    rw [List.any_eq_true]
    refine ⟨cs[n]'(by omega), List.getElem_mem _, ?_⟩
    have hget : cs.getD n 0 = cs[n]'(by omega) := by simp [List.getD_eq_getElem?_getD, hlen]
    rw [← hget]
    exact decide_eq_true hlast_ne
  refine ⟨cs, D, hDpos, hlast, hany, fun y => ?_, hrat⟩
  rw [← qpEval_zToQPoly, ← aeval_qPolyToRatPoly, hrat, map_mul, Polynomial.aeval_C, map_natCast]

private lemma exists_primitive_field (S : Finset ℝ) (hS : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ (K : Subfield ℝ) (α : ℝ) (M_int : List ℤ),
      (∀ x ∈ S, x ∈ K) ∧
      M_int.any (· ≠ 0) = true ∧
      evalPoly M_int α = 0 ∧
      qpEval (qpDeriv (zToQPoly M_int)) α ≠ 0 ∧
      (∀ x ∈ K, ∃ g : QPoly, qpEval g α = x) ∧
      (∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true) := by
  let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (S : Set ℝ)
  have : Finite (S : Set ℝ) := Finset.finite_toSet S
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => hS x hx
  have : Algebra.IsSeparable ℚ L :=
    ⟨fun x => (minpoly.irreducible (IsIntegral.of_finite ℚ x)).separable⟩
  obtain ⟨αL, hαL⟩ := Field.exists_primitive_element ℚ L
  let α : ℝ := (αL : ℝ)
  have hα_intL : IsIntegral ℚ αL := IsIntegral.of_finite ℚ αL
  have hα_int : IsIntegral ℚ α := IsIntegral.map L.val hα_intL
  let μ : Polynomial ℚ := minpoly ℚ α
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero hα_int
  have hμ_irr : Irreducible μ := minpoly.irreducible hα_int
  have hμ_sep : μ.Separable := hμ_irr.separable
  obtain ⟨M_int, D, hDpos, _, hany, heval, hrat⟩ := clearDenom μ hμ_ne
  have hM_root : evalPoly M_int α = 0 := by
    rw [heval, minpoly.aeval, mul_zero]
  have hM_deriv : qpEval (qpDeriv (zToQPoly M_int)) α ≠ 0 := by
    have h1 : HasDerivAt (qpEval (zToQPoly M_int)) (qpEval (qpDeriv (zToQPoly M_int)) α) α :=
      hasDerivAt_qpEval (zToQPoly M_int) α
    have hfun : qpEval (zToQPoly M_int) = fun y : ℝ => (D : ℝ) * Polynomial.aeval y μ := by
      ext y; rw [qpEval_zToQPoly, heval]
    have h2 : HasDerivAt (fun y : ℝ => (D : ℝ) * Polynomial.aeval y μ)
        ((D : ℝ) * Polynomial.aeval α (Polynomial.derivative μ)) α :=
      (Polynomial.hasDerivAt_aeval μ α).const_mul (D : ℝ)
    rw [hfun] at h1
    have heq := h1.unique h2
    rw [heq]
    exact mul_ne_zero (by exact_mod_cast hDpos.ne')
      (hμ_sep.aeval_derivative_ne_zero (minpoly.aeval ℚ α))
  refine ⟨L.toSubfield, α, M_int, fun x hx => IntermediateField.subset_adjoin ℚ (S : Set ℝ) hx,
    hany, hM_root, hM_deriv, ?_, ?_⟩
  · intro x hx
    let xL : L := ⟨x, hx⟩
    have hxmem : xL ∈ IntermediateField.adjoin ℚ ({αL} : Set L) := by
      rw [hαL]; trivial
    have halgL : IsAlgebraic ℚ αL := isAlgebraic_iff_isIntegral.mpr hα_intL
    have hsub : xL ∈ Algebra.adjoin ℚ ({αL} : Set L) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halgL]
      exact hxmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hsub
    obtain ⟨p, hp⟩ := hsub
    refine ⟨ratPolyToQPoly p, ?_⟩
    rw [qpEval_ratPolyToQPoly]
    have hval : Polynomial.aeval (L.val αL) p = L.val xL := by
      rw [Polynomial.aeval_algHom_apply]; exact congrArg L.val hp
    exact hval
  · intro g hg
    have haeval : Polynomial.aeval α (qPolyToRatPoly g) = 0 := by
      rw [aeval_qPolyToRatPoly]; exact hg
    obtain ⟨qRat, hqRat⟩ := minpoly.dvd ℚ α haeval
    let qScaled : Polynomial ℚ := qRat * Polynomial.C ((D : ℚ)⁻¹)
    refine ⟨ratPolyToQPoly qScaled, ?_⟩
    unfold algZeroB
    apply qpEqB_of_ratPoly_eq
    rw [qPolyToRatPoly_qpMul, qPolyToRatPoly_ratPolyToQPoly, hrat, hqRat]
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hC : Polynomial.C ((D : ℚ)⁻¹) * Polynomial.C (D : ℚ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hDne, map_one]
    calc μ * qRat = (qRat * 1) * μ := by ring
      _ = qRat * (Polynomial.C ((D : ℚ)⁻¹) * Polynomial.C (D : ℚ)) * μ := by rw [hC]
      _ = qScaled * (Polynomial.C (D : ℚ) * μ) := by dsimp only [qScaled]; ring

private lemma exists_algEnc_for (α : ℝ) (M_int : List ℤ)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (x : ℝ) (hx : IsIntegral ℚ x) (g : QPoly) (hg : qpEval g α = x) :
    ∃ (cs : List ℤ) (a b : QEnc) (q : QPoly),
      (cs ≠ [] → cs.getLast? ≠ some 0) ∧
      isoCheckB cs a b = true ∧
      evalQ a < x ∧ x < evalQ b ∧
      algZeroB (zToQPoly M_int) (qpComposeZ cs g) q = true := by
  let μ : Polynomial ℚ := minpoly ℚ x
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero hx
  have hμ_sep : μ.Separable := (minpoly.irreducible hx).separable
  obtain ⟨cs, D, hDpos, hlast, hany, heval, _⟩ := clearDenom μ hμ_ne
  have hroot : evalPoly cs x = 0 := by rw [heval, minpoly.aeval, mul_zero]
  have hderiv : qpEval (qpDeriv (zToQPoly cs)) x ≠ 0 := by
    have h1 := hasDerivAt_qpEval (zToQPoly cs) x
    have hfun : qpEval (zToQPoly cs) = fun y : ℝ => (D : ℝ) * Polynomial.aeval y μ := by
      ext y; rw [qpEval_zToQPoly, heval]
    have h2 : HasDerivAt (fun y : ℝ => (D : ℝ) * Polynomial.aeval y μ)
        ((D : ℝ) * Polynomial.aeval x (Polynomial.derivative μ)) x :=
      (Polynomial.hasDerivAt_aeval μ x).const_mul (D : ℝ)
    rw [hfun] at h1
    rw [h1.unique h2]
    exact mul_ne_zero (by exact_mod_cast hDpos.ne')
      (hμ_sep.aeval_derivative_ne_zero (minpoly.aeval ℚ x))
  obtain ⟨δ, hδ, hiso⟩ := exists_delta_isoCheckB cs x hany hroot hderiv
  obtain ⟨qa, hqa1, hqa2⟩ := exists_rat_btwn (show x - δ / 2 < x by linarith)
  obtain ⟨qb, hqb1, hqb2⟩ := exists_rat_btwn (show x < x + δ / 2 by linarith)
  let a := ratToQEnc qa
  let b := ratToQEnc qb
  have ha : evalQ a < x := by rw [evalQ_ratToQEnc]; exact hqa2
  have hb : x < evalQ b := by rw [evalQ_ratToQEnc]; exact hqb1
  have hdiff : evalQ b - evalQ a < δ := by rw [evalQ_ratToQEnc, evalQ_ratToQEnc]; linarith
  have hcomp0 : qpEval (qpComposeZ cs g) α = 0 := by
    rw [qpEval_qpComposeZ, hg, hroot]
  obtain ⟨q, hq⟩ := hzero (qpComposeZ cs g) hcomp0
  exact ⟨cs, a, b, q, hlast, hiso a b ha hb hdiff, ha, hb, hq⟩

private lemma exists_tight_interval (α : ℝ) (M_int : List ℤ)
    (hany : M_int.any (· ≠ 0) = true)
    (hroot : evalPoly M_int α = 0)
    (hderiv : qpEval (qpDeriv (zToQPoly M_int)) α ≠ 0)
    (posList : List QPoly)
    (hpos : ∀ g ∈ posList, 0 < qpEval g α) :
    ∃ lo hi : QEnc,
      evalQ lo < α ∧ α < evalQ hi ∧
      isoCheckB M_int lo hi = true ∧
      (∀ g ∈ posList, algPosB lo hi g = true) := by
  obtain ⟨δ0, hδ0, hiso⟩ := exists_delta_isoCheckB M_int α hany hroot hderiv
  have hlist : ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ posList, ∀ lo hi : QEnc,
      evalQ lo < α → α < evalQ hi → evalQ hi - evalQ lo < δ → algPosB lo hi g = true := by
    induction posList with
    | nil => exact ⟨1, one_pos, fun _ h => by simp at h⟩
    | cons g gs ih =>
      obtain ⟨δg, hδg, hg⟩ := exists_delta_algPosB g α (hpos g List.mem_cons_self)
      obtain ⟨δs, hδs, hgs⟩ := ih (fun g' hg' => hpos g' (List.mem_cons_of_mem g hg'))
      refine ⟨min δg δs, lt_min hδg hδs, fun g' hg' lo hi hlo hhi hdiff => ?_⟩
      rcases List.mem_cons.mp hg' with rfl | hmem
      · exact hg lo hi hlo hhi (lt_of_lt_of_le hdiff (min_le_left _ _))
      · exact hgs g' hmem lo hi hlo hhi (lt_of_lt_of_le hdiff (min_le_right _ _))
  obtain ⟨δ1, hδ1, hposOk⟩ := hlist
  set δ := min δ0 δ1
  have hδ : 0 < δ := lt_min hδ0 hδ1
  obtain ⟨qlo, hqlo1, hqlo2⟩ := exists_rat_btwn (show α - δ / 2 < α by linarith)
  obtain ⟨qhi, hqhi1, hqhi2⟩ := exists_rat_btwn (show α < α + δ / 2 by linarith)
  let lo := ratToQEnc qlo
  let hi := ratToQEnc qhi
  have hlo : evalQ lo < α := by rw [evalQ_ratToQEnc]; exact hqlo2
  have hhi : α < evalQ hi := by rw [evalQ_ratToQEnc]; exact hqhi1
  have hdiff : evalQ hi - evalQ lo < δ := by rw [evalQ_ratToQEnc, evalQ_ratToQEnc]; linarith
  exact ⟨lo, hi, hlo, hhi, hiso lo hi hlo hhi (lt_of_lt_of_le hdiff (min_le_left _ _)),
    fun g hg => hposOk g hg lo hi hlo hhi (lt_of_lt_of_le hdiff (min_le_right _ _))⟩



/-! ### Section 5B: Strict Farkas, separating planes, and exact half-space slicing over K -/

private def vecInK (K : Subfield ℝ) (v : R3) : Prop := ∀ j : Fin 3, v j ∈ K
private def tetInK (K : Subfield ℝ) (t : RTet) : Prop := ∀ i : Fin 4, vecInK K (t i)

private lemma matrix_inv_inK (K : Subfield ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ i j, M i j ∈ K) (_hdet : M.det ≠ 0) :
    ∀ i j, M⁻¹ i j ∈ K := by
  have hD : M.det ∈ K := by
    rw [Matrix.det_fin_three]
    have h1 : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
        M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
        M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) ∈ K :=
      K.add_mem (K.sub_mem
        (K.mul_mem (hM 0 0) (K.sub_mem (K.mul_mem (hM 1 1) (hM 2 2)) (K.mul_mem (hM 1 2) (hM 2 1))))
        (K.mul_mem (hM 0 1) (K.sub_mem (K.mul_mem (hM 1 0) (hM 2 2)) (K.mul_mem (hM 1 2) (hM 2 0)))))
        (K.mul_mem (hM 0 2) (K.sub_mem (K.mul_mem (hM 1 0) (hM 2 1)) (K.mul_mem (hM 1 1) (hM 2 0))))
    convert h1 using 1
    ring
  have hadj : ∀ i j, M.adjugate i j ∈ K := by
    intro i j
    rw [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j
    · change M 1 1 * M 2 2 - M 1 2 * M 2 1 ∈ K
      exact K.sub_mem (K.mul_mem (hM 1 1) (hM 2 2)) (K.mul_mem (hM 1 2) (hM 2 1))
    · change -(M 0 1 * M 2 2) + M 0 2 * M 2 1 ∈ K
      exact K.add_mem (K.neg_mem (K.mul_mem (hM 0 1) (hM 2 2))) (K.mul_mem (hM 0 2) (hM 2 1))
    · change M 0 1 * M 1 2 - M 0 2 * M 1 1 ∈ K
      exact K.sub_mem (K.mul_mem (hM 0 1) (hM 1 2)) (K.mul_mem (hM 0 2) (hM 1 1))
    · change -(M 1 0 * M 2 2) + M 1 2 * M 2 0 ∈ K
      exact K.add_mem (K.neg_mem (K.mul_mem (hM 1 0) (hM 2 2))) (K.mul_mem (hM 1 2) (hM 2 0))
    · change M 0 0 * M 2 2 - M 0 2 * M 2 0 ∈ K
      exact K.sub_mem (K.mul_mem (hM 0 0) (hM 2 2)) (K.mul_mem (hM 0 2) (hM 2 0))
    · change -(M 0 0 * M 1 2) + M 0 2 * M 1 0 ∈ K
      exact K.add_mem (K.neg_mem (K.mul_mem (hM 0 0) (hM 1 2))) (K.mul_mem (hM 0 2) (hM 1 0))
    · change M 1 0 * M 2 1 - M 1 1 * M 2 0 ∈ K
      exact K.sub_mem (K.mul_mem (hM 1 0) (hM 2 1)) (K.mul_mem (hM 1 1) (hM 2 0))
    · change -(M 0 0 * M 2 1) + M 0 1 * M 2 0 ∈ K
      exact K.add_mem (K.neg_mem (K.mul_mem (hM 0 0) (hM 2 1))) (K.mul_mem (hM 0 1) (hM 2 0))
    · change M 0 0 * M 1 1 - M 0 1 * M 1 0 ∈ K
      exact K.sub_mem (K.mul_mem (hM 0 0) (hM 1 1)) (K.mul_mem (hM 0 1) (hM 1 0))
  intro i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact K.mul_mem (K.inv_mem hD) (hadj i j)

private noncomputable def tetBary (t : RTet) (x : R3) : Fin 4 → ℝ :=
  let w := (tetEdgeMat t)⁻¹.mulVec (x - t 0)
  fun s => match s with
  | 0 => 1 - (w 0 + w 1 + w 2)
  | 1 => w 0
  | 2 => w 1
  | 3 => w 2

private lemma tetBary_sum (t : RTet) (x : R3) : ∑ s : Fin 4, tetBary t x s = 1 := by
  rw [Fin.sum_univ_four]
  dsimp only [tetBary]
  ring

private lemma tetBary_comb (t : RTet) (hdet : tetDet t ≠ 0) (x : R3) :
    ∑ s : Fin 4, tetBary t x s • t s = x := by
  have hM : IsUnit (tetEdgeMat t).det := isUnit_iff_ne_zero.mpr (by rw [det_tetEdgeMat]; exact hdet)
  set w := (tetEdgeMat t)⁻¹.mulVec (x - t 0)
  have hinv : (tetEdgeMat t).mulVec w = x - t 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  ext j
  have hj := congrFun hinv j
  have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Fin.sum_univ_three] at hj
  simp only [tetEdgeMat, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2] at hj
  rw [Finset.sum_apply, Fin.sum_univ_four]
  change (1 - (w 0 + w 1 + w 2)) * t 0 j + w 0 * t 1 j + w 1 * t 2 j + w 2 * t 3 j = x j
  linarith

private lemma mem_tetSet_iff_bary (t : RTet) (hdet : tetDet t ≠ 0) (x : R3) :
    x ∈ tetSet t ↔ ∀ s : Fin 4, 0 ≤ tetBary t x s := by
  rw [tetSet_eq_image_stdSimplex3]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : (tetEdgeMat t)⁻¹.mulVec (tetAffine t w - t 0) = w :=
      (tetHomeo t hdet).left_inv w
    intro s
    fin_cases s <;> dsimp only [tetBary] <;> rw [hw']
    · linarith [hw.2.2.2]
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
  · intro h
    refine ⟨(tetEdgeMat t)⁻¹.mulVec (x - t 0), ?_, (tetHomeo t hdet).right_inv x⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    dsimp only [tetBary] at h0 h1 h2 h3
    exact ⟨h1, h2, h3, by linarith⟩

private lemma mem_interior_tetSet_iff_bary (t : RTet) (hdet : tetDet t ≠ 0) (x : R3) :
    x ∈ interior (tetSet t) ↔ ∀ s : Fin 4, 0 < tetBary t x s := by
  rw [interior_tetSet_eq t hdet]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : (tetEdgeMat t)⁻¹.mulVec (tetAffine t w - t 0) = w :=
      (tetHomeo t hdet).left_inv w
    intro s
    fin_cases s <;> dsimp only [tetBary] <;> rw [hw']
    · linarith [hw.2.2.2]
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
  · intro h
    refine ⟨(tetEdgeMat t)⁻¹.mulVec (x - t 0), ?_, (tetHomeo t hdet).right_inv x⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    dsimp only [tetBary] at h0 h1 h2 h3
    exact ⟨h1, h2, h3, by linarith⟩

private lemma tetBary_inK (K : Subfield ℝ) (t : RTet) (ht : tetInK K t) (hdet : tetDet t ≠ 0)
    (x : R3) (hx : vecInK K x) :
    ∀ s : Fin 4, tetBary t x s ∈ K := by
  have hM : ∀ i j, tetEdgeMat t i j ∈ K := fun i j => K.sub_mem (ht j.succ i) (ht 0 i)
  have hMinv : ∀ i j, (tetEdgeMat t)⁻¹ i j ∈ K :=
    matrix_inv_inK K (tetEdgeMat t) hM (by rw [det_tetEdgeMat]; exact hdet)
  have hw : ∀ k : Fin 3, ((tetEdgeMat t)⁻¹.mulVec (x - t 0)) k ∈ K := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact K.sum_mem fun j _ => K.mul_mem (hMinv k j) (K.sub_mem (hx j) (ht 0 j))
  intro s
  fin_cases s <;> dsimp only [tetBary]
  · exact K.sub_mem K.one_mem (K.add_mem (K.add_mem (hw 0) (hw 1)) (hw 2))
  · exact hw 0
  · exact hw 1
  · exact hw 2

private lemma tet_halfspaces_inK (K : Subfield ℝ) (t : RTet) (ht : tetInK K t) (hdet : tetDet t ≠ 0) :
    ∃ (a : Fin 4 → R3) (b : Fin 4 → ℝ),
      (∀ s, vecInK K (a s) ∧ b s ∈ K) ∧
      (∀ x s, tetBary t x s = b s - dot3 (a s) x) := by
  let A := (tetEdgeMat t)⁻¹
  have hM : ∀ i j, tetEdgeMat t i j ∈ K := fun i j => K.sub_mem (ht j.succ i) (ht 0 i)
  have hA : ∀ i j, A i j ∈ K := matrix_inv_inK K (tetEdgeMat t) hM (by rw [det_tetEdgeMat]; exact hdet)
  let a : Fin 4 → R3 := fun s j => match s with
    | 0 => A 0 j + A 1 j + A 2 j
    | 1 => -A 0 j
    | 2 => -A 1 j
    | 3 => -A 2 j
  let b : Fin 4 → ℝ := fun s => match s with
    | 0 => 1 + dot3 (a 0) (t 0)
    | 1 => dot3 (a 1) (t 0)
    | 2 => dot3 (a 2) (t 0)
    | 3 => dot3 (a 3) (t 0)
  have haK : ∀ s, vecInK K (a s) := by
    intro s j
    fin_cases s
    · exact K.add_mem (K.add_mem (hA 0 j) (hA 1 j)) (hA 2 j)
    · exact K.neg_mem (hA 0 j)
    · exact K.neg_mem (hA 1 j)
    · exact K.neg_mem (hA 2 j)
  have hbK : ∀ s, b s ∈ K := by
    intro s
    have hdot : ∀ r, dot3 (a r) (t 0) ∈ K := fun r =>
      K.sum_mem fun j _ => K.mul_mem (haK r j) (ht 0 j)
    fin_cases s
    · exact K.add_mem K.one_mem (hdot 0)
    · exact hdot 1
    · exact hdot 2
    · exact hdot 3
  refine ⟨a, b, fun s => ⟨haK s, hbK s⟩, fun x s => ?_⟩
  fin_cases s <;>
    simp only [tetBary, Matrix.mulVec, dotProduct, Pi.sub_apply, dot3, Fin.sum_univ_three, a, b, A] <;>
    ring

/-! #### Strict Farkas / Motzkin transposition over K -/

set_option maxHeartbeats 400000 in
private lemma strict_farkas_inK (K : Subfield ℝ) :
    ∀ (d : ℕ) (L : List ((Fin d → ℝ) × ℝ)),
      (∀ p ∈ L, (∀ k, p.1 k ∈ K) ∧ p.2 ∈ K) →
      (¬ ∃ x : Fin d → ℝ, ∀ p ∈ L, (∑ k : Fin d, p.1 k * x k) < p.2) →
      ∃ w : Fin L.length → ℝ,
        (∀ i, w i ∈ K) ∧
        (∀ i, 0 ≤ w i) ∧
        (∃ i, 0 < w i) ∧
        (∀ k : Fin d, ∑ i : Fin L.length, w i * L[i].1 k = 0) ∧
        (∑ i : Fin L.length, w i * L[i].2 ≤ 0) := by
  intro d
  induction d with
  | zero =>
    intro L _ hnosol
    have hle : ∃ i : Fin L.length, L[i].2 ≤ 0 := by
      by_contra hall
      push Not at hall
      refine hnosol ⟨Fin.elim0, fun p hp => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simpa using hall ⟨i, hi⟩
    obtain ⟨i0, hi0⟩ := hle
    refine ⟨fun i => if i = i0 then 1 else 0,
      fun i => by dsimp only; split_ifs <;> [exact K.one_mem; exact K.zero_mem],
      fun i => by dsimp only; split_ifs <;> norm_num,
      ⟨i0, by simp⟩,
      fun k => Fin.elim0 k,
      by simpa using hi0⟩
  | succ d ih =>
    intro L hLK hnosol
    let allIdx := List.finRange L.length
    let zIdx := allIdx.filter fun i => decide (L[i].1 0 = 0)
    let pIdx := allIdx.filter fun i => decide (0 < L[i].1 0)
    let nIdx := allIdx.filter fun i => decide (L[i].1 0 < 0)
    let zEntry (i : Fin L.length) : (Fin L.length → ℝ) × ((Fin d → ℝ) × ℝ) :=
      (fun m => if m = i then 1 else 0, (fun k => L[i].1 k.succ, L[i].2))
    let pnEntry (i j : Fin L.length) : (Fin L.length → ℝ) × ((Fin d → ℝ) × ℝ) :=
      (fun m => (if m = i then -L[j].1 0 else 0) + (if m = j then L[i].1 0 else 0),
       (fun k => -L[j].1 0 * L[i].1 k.succ + L[i].1 0 * L[j].1 k.succ,
        -L[j].1 0 * L[i].2 + L[i].1 0 * L[j].2))
    let orig : List ((Fin L.length → ℝ) × ((Fin d → ℝ) × ℝ)) :=
      zIdx.map zEntry ++ pIdx.flatMap (fun i => nIdx.map (fun j => pnEntry i j))
    let L' : List ((Fin d → ℝ) × ℝ) := orig.map Prod.snd
    have horig_prop : ∀ e ∈ orig,
        (∀ m, e.1 m ∈ K) ∧ (∀ m, 0 ≤ e.1 m) ∧ (∃ m, 0 < e.1 m) ∧
        (∑ m : Fin L.length, e.1 m * L[m].1 0 = 0) ∧
        (∀ k : Fin d, ∑ m : Fin L.length, e.1 m * L[m].1 k.succ = e.2.1 k) ∧
        (∑ m : Fin L.length, e.1 m * L[m].2 = e.2.2) ∧
        (∀ k : Fin d, e.2.1 k ∈ K) ∧ e.2.2 ∈ K := by
      intro e he
      simp only [orig, List.mem_append, List.mem_map, List.mem_flatMap] at he
      rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
      · have hi0 : L[i].1 0 = 0 := by
          simp only [zIdx, List.mem_filter, decide_eq_true_eq] at hi; exact hi.2
        have hLi := hLK L[i] (List.getElem_mem i.2)
        refine ⟨fun m => by dsimp only [zEntry]; split_ifs <;> [exact K.one_mem; exact K.zero_mem],
          fun m => by dsimp only [zEntry]; split_ifs <;> norm_num,
          ⟨i, by simp [zEntry]⟩,
          by dsimp only [zEntry]; simp; exact hi0,
          fun k => by dsimp only [zEntry]; simp,
          by dsimp only [zEntry]; simp,
          fun k => hLi.1 k.succ, hLi.2⟩
      · have hi0 : 0 < L[i].1 0 := by
          simp only [pIdx, List.mem_filter, decide_eq_true_eq] at hi; exact hi.2
        have hj0 : L[j].1 0 < 0 := by
          simp only [nIdx, List.mem_filter, decide_eq_true_eq] at hj; exact hj.2
        have hLi := hLK L[i] (List.getElem_mem i.2)
        have hLj := hLK L[j] (List.getElem_mem j.2)
        refine ⟨fun m => by
            dsimp only [pnEntry]
            apply K.add_mem <;> split_ifs
            · exact K.neg_mem (hLj.1 0)
            · exact K.zero_mem
            · exact hLi.1 0
            · exact K.zero_mem,
          fun m => by
            dsimp only [pnEntry]
            apply add_nonneg <;> split_ifs <;> linarith,
          ⟨i, by dsimp only [pnEntry]; simp only [↓reduceIte]; split_ifs <;> linarith⟩,
          by
            simp only [pnEntry, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            ring,
          fun k => by
            simp only [pnEntry, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte],
          by
            simp only [pnEntry, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte],
          fun k => K.add_mem (K.mul_mem (K.neg_mem (hLj.1 0)) (hLi.1 k.succ))
            (K.mul_mem (hLi.1 0) (hLj.1 k.succ)),
          K.add_mem (K.mul_mem (K.neg_mem (hLj.1 0)) hLi.2) (K.mul_mem (hLi.1 0) hLj.2)⟩
    have hL'K : ∀ p ∈ L', (∀ k, p.1 k ∈ K) ∧ p.2 ∈ K := by
      intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨e, he, rfl⟩
      exact ⟨(horig_prop e he).2.2.2.2.2.2.1, (horig_prop e he).2.2.2.2.2.2.2⟩
    have hnosol' : ¬ ∃ x' : Fin d → ℝ, ∀ p ∈ L', (∑ k : Fin d, p.1 k * x' k) < p.2 := by
      rintro ⟨x', hx'⟩
      let rhs (i : Fin L.length) : ℝ := L[i].2 - ∑ k : Fin d, L[i].1 k.succ * x' k
      let upper (i : Fin L.length) : ℝ := rhs i / L[i].1 0
      let lower (j : Fin L.length) : ℝ := rhs j / L[j].1 0
      have hpair : ∀ i ∈ pIdx, ∀ j ∈ nIdx, lower j < upper i := by
        intro i hi j hj
        have hi0 : 0 < L[i].1 0 := by
          simp only [pIdx, List.mem_filter, decide_eq_true_eq] at hi; exact hi.2
        have hj0 : L[j].1 0 < 0 := by
          simp only [nIdx, List.mem_filter, decide_eq_true_eq] at hj; exact hj.2
        have hmem : (pnEntry i j).2 ∈ L' := by
          apply List.mem_map_of_mem
          simp only [orig, List.mem_append, List.mem_flatMap, List.mem_map]
          exact Or.inr ⟨i, hi, j, hj, rfl⟩
        have hlt := hx' _ hmem
        dsimp only [pnEntry] at hlt
        have hsum : ∑ k : Fin d, (-L[j].1 0 * L[i].1 k.succ + L[i].1 0 * L[j].1 k.succ) * x' k =
            -L[j].1 0 * (∑ k : Fin d, L[i].1 k.succ * x' k) +
            L[i].1 0 * (∑ k : Fin d, L[j].1 k.succ * x' k) := by
          simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hsum] at hlt
        have hcomb : 0 < -L[j].1 0 * rhs i + L[i].1 0 * rhs j := by
          dsimp only [rhs]; linarith
        dsimp only [lower, upper]
        have hneg : rhs j / L[j].1 0 = -(rhs j / (-L[j].1 0)) := by field_simp [hj0.ne]
        rw [hneg, ← neg_div]
        have hpos1 : 0 < -L[j].1 0 := by linarith
        rw [div_lt_div_iff₀ hpos1 hi0]
        linarith
      have hx0 : ∃ x0 : ℝ, (∀ j ∈ nIdx, lower j < x0) ∧ (∀ i ∈ pIdx, x0 < upper i) := by
        by_cases hpE : pIdx = []
        · by_cases hnE : nIdx = []
          · exact ⟨0, by simp [hnE], by simp [hpE]⟩
          · let S := nIdx.toFinset
            have hSne : S.Nonempty := by
              obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil nIdx hnE
              exact ⟨j, List.mem_toFinset.mpr hj⟩
            let M := S.sup' hSne lower
            refine ⟨M + 1, fun j hj => ?_, by simp [hpE]⟩
            have hle : lower j ≤ M := Finset.le_sup' lower (List.mem_toFinset.mpr hj)
            linarith
        · by_cases hnE : nIdx = []
          · let S := pIdx.toFinset
            have hSne : S.Nonempty := by
              obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil pIdx hpE
              exact ⟨i, List.mem_toFinset.mpr hi⟩
            let m := S.inf' hSne upper
            refine ⟨m - 1, by simp [hnE], fun i hi => ?_⟩
            have hle : m ≤ upper i := Finset.inf'_le upper (List.mem_toFinset.mpr hi)
            linarith
          · let SP := pIdx.toFinset
            let SN := nIdx.toFinset
            have hSP : SP.Nonempty := by
              obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil pIdx hpE
              exact ⟨i, List.mem_toFinset.mpr hi⟩
            have hSN : SN.Nonempty := by
              obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil nIdx hnE
              exact ⟨j, List.mem_toFinset.mpr hj⟩
            let M := SN.sup' hSN lower
            let m := SP.inf' hSP upper
            have hMm : M < m := by
              rw [Finset.sup'_lt_iff]
              intro j hj
              rw [Finset.lt_inf'_iff]
              intro i hi
              exact hpair i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
            refine ⟨(M + m) / 2, fun j hj => ?_, fun i hi => ?_⟩
            · have hle : lower j ≤ M := Finset.le_sup' lower (List.mem_toFinset.mpr hj)
              linarith
            · have hle : m ≤ upper i := Finset.inf'_le upper (List.mem_toFinset.mpr hi)
              linarith
      obtain ⟨x0, hx0_lo, hx0_hi⟩ := hx0
      refine hnosol ⟨Fin.cons x0 x', fun p hp => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      let fi : Fin L.length := ⟨i, hi⟩
      have hfi : L[i] = L[fi] := rfl
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hfi]
      rcases lt_trichotomy (L[fi].1 0) 0 with hneg | hzero | hpos
      · have hmem : fi ∈ nIdx := by
          simp only [nIdx, allIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact hneg
        have hlt := hx0_lo fi hmem
        dsimp only [lower, rhs] at hlt
        have hmul : (L[fi].2 - ∑ k : Fin d, L[fi].1 k.succ * x' k) > x0 * L[fi].1 0 := by
          have h1 : (L[fi].2 - ∑ k : Fin d, L[fi].1 k.succ * x' k) / (-L[fi].1 0) > -x0 := by
            have : (L[fi].2 - ∑ k : Fin d, L[fi].1 k.succ * x' k) / L[fi].1 0 =
                -((L[fi].2 - ∑ k : Fin d, L[fi].1 k.succ * x' k) / (-L[fi].1 0)) := by
              field_simp [hneg.ne]
            linarith
          have hpos' : 0 < -L[fi].1 0 := by linarith
          have := (lt_div_iff₀ hpos').mp h1
          linarith
        linarith
      · have hmem : (zEntry fi).2 ∈ L' := by
          apply List.mem_map_of_mem
          simp only [orig, List.mem_append, List.mem_map]
          refine Or.inl ⟨fi, ?_, rfl⟩
          simp only [zIdx, allIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact hzero
        have hlt := hx' _ hmem
        dsimp only [zEntry] at hlt
        rw [hzero, zero_mul, zero_add]
        exact hlt
      · have hmem : fi ∈ pIdx := by
          simp only [pIdx, allIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact hpos
        have hlt := hx0_hi fi hmem
        dsimp only [upper, rhs] at hlt
        have := (lt_div_iff₀ hpos).mp hlt
        linarith
    obtain ⟨w', hw'K, hw'0, ⟨r0, hr0⟩, hw'eq, hw'le⟩ := ih L' hL'K hnosol'
    have hlen : L'.length = orig.length := List.length_map _
    let w : Fin L.length → ℝ := fun m =>
      ∑ r : Fin orig.length, w' (r.cast hlen.symm) * (orig[r].1 m)
    refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      exact K.sum_mem fun r _ => K.mul_mem (hw'K _) ((horig_prop orig[r] (List.getElem_mem r.2)).1 m)
    · intro m
      exact Finset.sum_nonneg fun r _ => mul_nonneg (hw'0 _) ((horig_prop orig[r] (List.getElem_mem r.2)).2.1 m)
    · let r0' : Fin orig.length := r0.cast hlen
      obtain ⟨m0, hm0⟩ := (horig_prop orig[r0'] (List.getElem_mem r0'.2)).2.2.1
      refine ⟨m0, ?_⟩
      have hterm : 0 < w' (r0'.cast hlen.symm) * (orig[r0'].1 m0) := by
        have : r0'.cast hlen.symm = r0 := by ext; rfl
        rw [this]
        exact mul_pos hr0 hm0
      have hle_sum : w' (r0'.cast hlen.symm) * (orig[r0'].1 m0) ≤ w m0 :=
        Finset.single_le_sum (f := fun r : Fin orig.length => w' (r.cast hlen.symm) * orig[r].1 m0)
          (fun r _ => mul_nonneg (hw'0 _) ((horig_prop orig[r] (List.getElem_mem r.2)).2.1 m0))
          (Finset.mem_univ r0')
      linarith
    · intro k
      refine Fin.cases ?_ ?_ k
      · calc ∑ m : Fin L.length, w m * L[m].1 0
            = ∑ r : Fin orig.length, w' (r.cast hlen.symm) *
                (∑ m : Fin L.length, orig[r].1 m * L[m].1 0) := by
              simp only [w, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ = ∑ r : Fin orig.length, w' (r.cast hlen.symm) * 0 := by
              refine Finset.sum_congr rfl fun r _ => by
                have h0 := (horig_prop orig[r] (List.getElem_mem r.2)).2.2.2.1
                rw [h0]
          _ = 0 := by simp
      · intro k'
        calc ∑ m : Fin L.length, w m * L[m].1 k'.succ
            = ∑ r : Fin orig.length, w' (r.cast hlen.symm) *
                (∑ m : Fin L.length, orig[r].1 m * L[m].1 k'.succ) := by
              simp only [w, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ = ∑ r : Fin orig.length, w' (r.cast hlen.symm) * orig[r].2.1 k' := by
              refine Finset.sum_congr rfl fun r _ => by
                have h0 := (horig_prop orig[r] (List.getElem_mem r.2)).2.2.2.2.1 k'
                rw [h0]
          _ = ∑ r : Fin L'.length, w' r * L'[r].1 k' := by
              refine Fintype.sum_equiv (Fin.castOrderIso hlen).symm.toEquiv _ _ fun r => ?_
              have hget : L'[(r.cast hlen.symm : Fin L'.length)] = orig[r].2 := by
                dsimp only [L']
                simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
              change w' (r.cast hlen.symm) * orig[r].2.1 k' =
                w' (r.cast hlen.symm) * L'[(r.cast hlen.symm : Fin L'.length)].1 k'
              rw [hget]
          _ = 0 := hw'eq k'
    · calc ∑ m : Fin L.length, w m * L[m].2
          = ∑ r : Fin orig.length, w' (r.cast hlen.symm) *
              (∑ m : Fin L.length, orig[r].1 m * L[m].2) := by
            simp only [w, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ r : Fin orig.length, w' (r.cast hlen.symm) * orig[r].2.2 := by
            refine Finset.sum_congr rfl fun r _ => by
              have h0 := (horig_prop orig[r] (List.getElem_mem r.2)).2.2.2.2.2.1
              rw [h0]
        _ = ∑ r : Fin L'.length, w' r * L'[r].2 := by
            refine Fintype.sum_equiv (Fin.castOrderIso hlen).symm.toEquiv _ _ fun r => ?_
            have hget : L'[(r.cast hlen.symm : Fin L'.length)] = orig[r].2 := by
              dsimp only [L']
              simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
            change w' (r.cast hlen.symm) * orig[r].2.2 =
              w' (r.cast hlen.symm) * L'[(r.cast hlen.symm : Fin L'.length)].2
            rw [hget]
        _ ≤ 0 := hw'le

private lemma exists_sep_plane_inK (K : Subfield ℝ) (t1 t2 : RTet)
    (ht1 : tetInK K t1) (ht2 : tetInK K t2)
    (hd1 : tetDet t1 ≠ 0) (hd2 : tetDet t2 ≠ 0)
    (hdisj : Disjoint (interior (tetSet t1)) (interior (tetSet t2))) :
    ∃ (n : R3) (c : ℝ),
      vecInK K n ∧ c ∈ K ∧ n ≠ 0 ∧
      (∀ i : Fin 4, dot3 n (t1 i) ≤ c) ∧
      (∀ i : Fin 4, c ≤ dot3 n (t2 i)) := by
  obtain ⟨a1, b1, hab1K, hbary1⟩ := tet_halfspaces_inK K t1 ht1 hd1
  obtain ⟨a2, b2, hab2K, hbary2⟩ := tet_halfspaces_inK K t2 ht2 hd2
  let L : List ((Fin 3 → ℝ) × ℝ) :=
    [(a1 0, b1 0), (a1 1, b1 1), (a1 2, b1 2), (a1 3, b1 3),
     (a2 0, b2 0), (a2 1, b2 1), (a2 2, b2 2), (a2 3, b2 3)]
  have hLK : ∀ p ∈ L, (∀ k, p.1 k ∈ K) ∧ p.2 ∈ K := by
    intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hab1K 0
    · exact hab1K 1
    · exact hab1K 2
    · exact hab1K 3
    · exact hab2K 0
    · exact hab2K 1
    · exact hab2K 2
    · exact hab2K 3
  have hnosol : ¬ ∃ x : Fin 3 → ℝ, ∀ p ∈ L, (∑ k : Fin 3, p.1 k * x k) < p.2 := by
    rintro ⟨x, hx⟩
    have hx1 : x ∈ interior (tetSet t1) := by
      rw [mem_interior_tetSet_iff_bary t1 hd1]
      intro s
      rw [hbary1 x s, sub_pos]
      have hmem : (a1 s, b1 s) ∈ L := by fin_cases s <;> simp [L]
      exact hx _ hmem
    have hx2 : x ∈ interior (tetSet t2) := by
      rw [mem_interior_tetSet_iff_bary t2 hd2]
      intro s
      rw [hbary2 x s, sub_pos]
      have hmem : (a2 s, b2 s) ∈ L := by fin_cases s <;> simp [L]
      exact hx _ hmem
    exact Set.disjoint_left.mp hdisj hx1 hx2
  obtain ⟨w, hwK, hw0, ⟨i0, hi0⟩, hweq, hwle⟩ := strict_farkas_inK K 3 L hLK hnosol
  have hLlen : L.length = 8 := rfl
  let w8 : Fin 8 → ℝ := fun i => w (i.cast hLlen.symm)
  let w1 : Fin 4 → ℝ := fun s => w8 ⟨s.1, by omega⟩
  let w2 : Fin 4 → ℝ := fun s => w8 ⟨s.1 + 4, by omega⟩
  let n : R3 := fun j => ∑ s : Fin 4, w1 s * a1 s j
  let c : ℝ := ∑ s : Fin 4, w1 s * b1 s
  have hne2 : ∀ j : Fin 3, (∑ s : Fin 4, w2 s * a2 s j) = -n j := by
    intro j
    have hj : ∑ i : Fin 8, w8 i * L[i.1].1 j = 0 := by
      have heq : (∑ i : Fin 8, w8 i * L[i.1].1 j) = ∑ i : Fin L.length, w i * L[i.1].1 j :=
        Fintype.sum_equiv (Fin.castOrderIso hLlen.symm).toEquiv _ _ fun _ => rfl
      rw [heq]; exact hweq j
    rw [Fin.sum_univ_eight] at hj
    change w8 0 * a1 0 j + w8 1 * a1 1 j + w8 2 * a1 2 j + w8 3 * a1 3 j +
      w8 4 * a2 0 j + w8 5 * a2 1 j + w8 6 * a2 2 j + w8 7 * a2 3 j = 0 at hj
    have hn_exp : n j = w8 0 * a1 0 j + w8 1 * a1 1 j + w8 2 * a1 2 j + w8 3 * a1 3 j := by
      dsimp only [n]; rw [Fin.sum_univ_four]; rfl
    have h2_exp : (∑ s : Fin 4, w2 s * a2 s j) =
        w8 4 * a2 0 j + w8 5 * a2 1 j + w8 6 * a2 2 j + w8 7 * a2 3 j := by
      rw [Fin.sum_univ_four]; rfl
    linarith
  have hc2 : (∑ s : Fin 4, w2 s * b2 s) ≤ -c := by
    have hle8 : ∑ i : Fin 8, w8 i * L[i.1].2 ≤ 0 := by
      have heq : (∑ i : Fin 8, w8 i * L[i.1].2) = ∑ i : Fin L.length, w i * L[i.1].2 :=
        Fintype.sum_equiv (Fin.castOrderIso hLlen.symm).toEquiv _ _ fun _ => rfl
      rw [heq]; exact hwle
    rw [Fin.sum_univ_eight] at hle8
    change w8 0 * b1 0 + w8 1 * b1 1 + w8 2 * b1 2 + w8 3 * b1 3 +
      w8 4 * b2 0 + w8 5 * b2 1 + w8 6 * b2 2 + w8 7 * b2 3 ≤ 0 at hle8
    have hc_exp : c = w8 0 * b1 0 + w8 1 * b1 1 + w8 2 * b1 2 + w8 3 * b1 3 := by
      dsimp only [c]; rw [Fin.sum_univ_four]; rfl
    have h2_exp : (∑ s : Fin 4, w2 s * b2 s) =
        w8 4 * b2 0 + w8 5 * b2 1 + w8 6 * b2 2 + w8 7 * b2 3 := by
      rw [Fin.sum_univ_four]; rfl
    linarith
  have hdot1 : ∀ x : R3, dot3 n x = ∑ s : Fin 4, w1 s * dot3 (a1 s) x := by
    intro x
    simp only [dot3, n, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hdot2 : ∀ x : R3, -dot3 n x = ∑ s : Fin 4, w2 s * dot3 (a2 s) x := by
    intro x
    have : -dot3 n x = dot3 (fun j => -n j) x := by simp [dot3, Fin.sum_univ_three]
    rw [this]
    simp_rw [← hne2]
    simp only [dot3, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hn_ne : n ≠ 0 := by
    intro hn0
    let m1 : R3 := tetAffine t1 (fun _ => 1 / 4)
    let m2 : R3 := tetAffine t2 (fun _ => 1 / 4)
    have hm1 : ∀ s : Fin 4, dot3 (a1 s) m1 < b1 s := by
      intro s
      have hmem : m1 ∈ interior (tetSet t1) := by
        rw [interior_tetSet_eq t1 hd1]
        exact ⟨fun _ => 1 / 4, by norm_num [openSimplex3], rfl⟩
      have := (mem_interior_tetSet_iff_bary t1 hd1 m1).mp hmem s
      rw [hbary1] at this; linarith
    have hm2 : ∀ s : Fin 4, dot3 (a2 s) m2 < b2 s := by
      intro s
      have hmem : m2 ∈ interior (tetSet t2) := by
        rw [interior_tetSet_eq t2 hd2]
        exact ⟨fun _ => 1 / 4, by norm_num [openSimplex3], rfl⟩
      have := (mem_interior_tetSet_iff_bary t2 hd2 m2).mp hmem s
      rw [hbary2] at this; linarith
    have h01 : ∑ s : Fin 4, w1 s * dot3 (a1 s) m1 = 0 := by
      rw [← hdot1 m1, hn0]; simp [dot3]
    have h02 : ∑ s : Fin 4, w2 s * dot3 (a2 s) m2 = 0 := by
      rw [← hdot2 m2, hn0]; simp [dot3]
    have hge1 : 0 ≤ ∑ s : Fin 4, w1 s * (b1 s - dot3 (a1 s) m1) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hw0 _) (le_of_lt (sub_pos.mpr (hm1 s)))
    have hge2 : 0 ≤ ∑ s : Fin 4, w2 s * (b2 s - dot3 (a2 s) m2) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hw0 _) (le_of_lt (sub_pos.mpr (hm2 s)))
    have hpos_either : 0 < (∑ s : Fin 4, w1 s * (b1 s - dot3 (a1 s) m1)) +
        (∑ s : Fin 4, w2 s * (b2 s - dot3 (a2 s) m2)) := by
      by_cases hi : i0.1 < 4
      · let s0 : Fin 4 := ⟨i0.1, hi⟩
        have hw1eq : w1 s0 = w i0 := by dsimp only [w1, w8]; congr 1
        have hlt : 0 < w1 s0 * (b1 s0 - dot3 (a1 s0) m1) :=
          mul_pos (hw1eq ▸ hi0) (sub_pos.mpr (hm1 s0))
        have hle1 : w1 s0 * (b1 s0 - dot3 (a1 s0) m1) ≤
            ∑ s : Fin 4, w1 s * (b1 s - dot3 (a1 s) m1) :=
          Finset.single_le_sum (f := fun s : Fin 4 => w1 s * (b1 s - dot3 (a1 s) m1))
            (fun s _ => mul_nonneg (hw0 _) (le_of_lt (sub_pos.mpr (hm1 s))))
            (Finset.mem_univ s0)
        linarith
      · have hi0lt : i0.1 < 8 := hLlen ▸ i0.2
        have hi2 : i0.1 - 4 < 4 := by omega
        let s0 : Fin 4 := ⟨i0.1 - 4, hi2⟩
        have hw2eq : w2 s0 = w i0 := by
          dsimp only [w2, w8]; congr 1; apply Fin.ext; change (i0.1 - 4) + 4 = i0.1; omega
        have hlt : 0 < w2 s0 * (b2 s0 - dot3 (a2 s0) m2) :=
          mul_pos (hw2eq ▸ hi0) (sub_pos.mpr (hm2 s0))
        have hle2 : w2 s0 * (b2 s0 - dot3 (a2 s0) m2) ≤
            ∑ s : Fin 4, w2 s * (b2 s - dot3 (a2 s) m2) :=
          Finset.single_le_sum (f := fun s : Fin 4 => w2 s * (b2 s - dot3 (a2 s) m2))
            (fun s _ => mul_nonneg (hw0 _) (le_of_lt (sub_pos.mpr (hm2 s))))
            (Finset.mem_univ s0)
        linarith
    have heq1 : (∑ s : Fin 4, w1 s * (b1 s - dot3 (a1 s) m1)) = c := by
      simp only [mul_sub, Finset.sum_sub_distrib, h01, sub_zero, c]
    have heq2 : (∑ s : Fin 4, w2 s * (b2 s - dot3 (a2 s) m2)) = ∑ s : Fin 4, w2 s * b2 s := by
      simp only [mul_sub, Finset.sum_sub_distrib, h02, sub_zero]
    linarith
  refine ⟨n, c,
    fun j => K.sum_mem fun s _ => K.mul_mem (hwK _) ((hab1K s).1 j),
    K.sum_mem fun s _ => K.mul_mem (hwK _) (hab1K s).2,
    hn_ne, ?_, ?_⟩
  · intro i
    rw [hdot1]
    refine Finset.sum_le_sum fun s _ => ?_
    have hmem : t1 i ∈ tetSet t1 := subset_convexHull ℝ (Set.range t1) ⟨i, rfl⟩
    have hb := (mem_tetSet_iff_bary t1 hd1 (t1 i)).mp hmem s
    rw [hbary1] at hb
    exact mul_le_mul_of_nonneg_left (by linarith) (hw0 _)
  · intro i
    have hneg : -dot3 n (t2 i) ≤ -c := by
      rw [hdot2]
      calc ∑ s : Fin 4, w2 s * dot3 (a2 s) (t2 i)
          ≤ ∑ s : Fin 4, w2 s * b2 s := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hmem : t2 i ∈ tetSet t2 := subset_convexHull ℝ (Set.range t2) ⟨i, rfl⟩
            have hb := (mem_tetSet_iff_bary t2 hd2 (t2 i)).mp hmem s
            rw [hbary2] at hb
            exact mul_le_mul_of_nonneg_left (by linarith) (hw0 _)
        _ ≤ -c := hc2
    linarith

/-! #### Exact half-space slicing of a tetrahedron over K -/

private lemma tetSet_perm (t : RTet) (σ : Equiv.Perm (Fin 4)) :
    tetSet (t ∘ σ) = tetSet t := by
  unfold tetSet
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

private lemma tetDet_perm_ne_zero (t : RTet) (σ : Equiv.Perm (Fin 4)) (h : tetDet t ≠ 0) :
    tetDet (t ∘ σ) ≠ 0 := by
  intro h0
  have hv1 := volume_tetSet (t ∘ σ)
  have hv2 := volume_tetSet t
  rw [tetSet_perm, h0, abs_zero, ENNReal.ofReal_zero, zero_mul] at hv1
  rw [hv1] at hv2
  have hpos : 0 < ENNReal.ofReal |tetDet t| * MeasureTheory.volume stdSimplex3 := by
    rw [← volume_openSimplex3_eq]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (abs_pos.mpr h)).ne' volume_openSimplex3_pos.ne'
  rw [← hv2] at hpos
  exact lt_irrefl 0 hpos

private lemma exists_sort_perm_fin4 (g : Fin 4 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 4),
      g (σ 0) ≤ g (σ 1) ∧ g (σ 1) ≤ g (σ 2) ∧ g (σ 2) ≤ g (σ 3) := by
  let σ : Equiv.Perm (Fin 4) := Tuple.sort g
  have hmono : Monotone (g ∘ σ) := Tuple.monotone_sort g
  exact ⟨σ, hmono (by decide : (0 : Fin 4) ≤ 1), hmono (by decide : (1 : Fin 4) ≤ 2),
    hmono (by decide : (2 : Fin 4) ≤ 3)⟩

private lemma mem_tetSet_of_bary_weights {S : RTet} {w : R3} (a0 a1 a2 a3 : ℝ)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hsum : a0 + a1 + a2 + a3 = 1)
    (hx0 : a0 * S 0 0 + a1 * S 1 0 + a2 * S 2 0 + a3 * S 3 0 = w 0)
    (hx1 : a0 * S 0 1 + a1 * S 1 1 + a2 * S 2 1 + a3 * S 3 1 = w 1)
    (hx2 : a0 * S 0 2 + a1 * S 1 2 + a2 * S 2 2 + a3 * S 3 2 = w 2) :
    w ∈ tetSet S := by
  let lam : Fin 4 → ℝ := fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
  have hmem : ∑ i : Fin 4, lam i • S i ∈ tetSet S :=
    (convex_convexHull ℝ (Set.range S)).sum_mem
      (fun i _ => by fin_cases i <;> assumption)
      (by rw [Fin.sum_univ_four]; exact hsum)
      (fun i _ => subset_convexHull ℝ (Set.range S) ⟨i, rfl⟩)
  convert hmem using 1
  ext j
  rw [Finset.sum_apply, Fin.sum_univ_four]
  fin_cases j
  · exact hx0.symm
  · exact hx1.symm
  · exact hx2.symm

private lemma convex_stdSimplex3_inter_le (f0 f1 f2 f3 : ℝ) :
    Convex ℝ {w : R3 | w ∈ stdSimplex3 ∧
      f0 * (1 - w 0 - w 1 - w 2) + f1 * w 0 + f2 * w 1 + f3 * w 2 ≤ 0} := by
  rintro x ⟨hxS, hxf⟩ y ⟨hyS, hyf⟩ a b ha hb hab
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hxS.1, hyS.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hxS.2.1, hyS.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hxS.2.2.1, hyS.2.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hxS.2.2.2, hyS.2.2.2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : f0 * (1 - (a * x 0 + b * y 0) - (a * x 1 + b * y 1) - (a * x 2 + b * y 2)) +
        f1 * (a * x 0 + b * y 0) + f2 * (a * x 1 + b * y 1) + f3 * (a * x 2 + b * y 2) =
        a * (f0 * (1 - x 0 - x 1 - x 2) + f1 * x 0 + f2 * x 1 + f3 * x 2) +
        b * (f0 * (1 - y 0 - y 1 - y 2) + f1 * y 0 + f2 * y 1 + f3 * y 2) := by
      calc _ = f0 * ((a + b) - (a * x 0 + b * y 0) - (a * x 1 + b * y 1) - (a * x 2 + b * y 2)) +
            f1 * (a * x 0 + b * y 0) + f2 * (a * x 1 + b * y 1) + f3 * (a * x 2 + b * y 2) := by rw [hab]
        _ = _ := by ring
    rw [hlin]; nlinarith

private lemma sliceStdSimplex_caseA (K : Subfield ℝ) (f0 f1 f2 f3 : ℝ)
    (hf0K : f0 ∈ K) (hf1K : f1 ∈ K) (hf2K : f2 ∈ K) (hf3K : f3 ∈ K)
    (hf0 : f0 < 0) (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) :
    let g (w : R3) : ℝ := f0 * (1 - w 0 - w 1 - w 2) + f1 * w 0 + f2 * w 1 + f3 * w 2
    ∃ L : List RTet,
      (∀ S ∈ L, tetInK K S ∧ tetDet S ≠ 0) ∧
      (L.Pairwise fun S1 S2 => Disjoint (interior (tetSet S1)) (interior (tetSet S2))) ∧
      (∀ S ∈ L, tetSet S ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0}) ∧
      ({w : R3 | w ∈ stdSimplex3 ∧ g w < 0} ⊆ ⋃ S ∈ L, tetSet S) := by
  intro g
  set u0 := -f0; set v1 := f1; set v2 := f2; set v3 := f3
  have hu0 : 0 < u0 := by linarith
  have hu0K : u0 ∈ K := K.neg_mem hf0K
  let e0 : R3 := fun _ => 0
  let p1 : R3 := fun j => if j = 0 then u0 / (u0 + v1) else 0
  let p2 : R3 := fun j => if j = 1 then u0 / (u0 + v2) else 0
  let p3 : R3 := fun j => if j = 2 then u0 / (u0 + v3) else 0
  let S1 : RTet := fun i => match i with | 0 => e0 | 1 => p1 | 2 => p2 | 3 => p3
  have hS1K : tetInK K S1 := by
    intro i j; fin_cases i
    · exact K.zero_mem
    · dsimp only [S1, p1]; split_ifs <;> [exact K.div_mem hu0K (K.add_mem hu0K hf1K); exact K.zero_mem]
    · dsimp only [S1, p2]; split_ifs <;> [exact K.div_mem hu0K (K.add_mem hu0K hf2K); exact K.zero_mem]
    · dsimp only [S1, p3]; split_ifs <;> [exact K.div_mem hu0K (K.add_mem hu0K hf3K); exact K.zero_mem]
  have hS1det : tetDet S1 ≠ 0 := by
    unfold tetDet; rw [Matrix.det_fin_three]
    have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, S1, e0, p1, p2, p3,
      ↓reduceIte, Fin.reduceEq, sub_zero, zero_mul, mul_zero, add_zero]
    positivity
  refine ⟨[S1], ?_, List.pairwise_singleton _ _, ?_, ?_⟩
  · intro S hS; simp only [List.mem_singleton] at hS; subst hS; exact ⟨hS1K, hS1det⟩
  · intro S hS; simp only [List.mem_singleton] at hS; subst hS
    refine convexHull_min ?_ (convex_stdSimplex3_inter_le f0 f1 f2 f3)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp [S1, e0, stdSimplex3, g]; linarith
    · refine ⟨⟨by simp [S1, p1]; positivity, by simp [S1, p1], by simp [S1, p1],
        by simp [S1, p1]; rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
      simp only [S1, p1, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
      have : f0 * (1 - u0 / (u0 + v1)) + f1 * (u0 / (u0 + v1)) = 0 := by
        field_simp [show u0 + v1 ≠ 0 by linarith]; dsimp only [u0, v1]; ring
      linarith
    · refine ⟨⟨by simp [S1, p2], by simp [S1, p2]; positivity, by simp [S1, p2],
        by simp [S1, p2]; rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
      simp only [S1, p2, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
      have : f0 * (1 - u0 / (u0 + v2)) + f2 * (u0 / (u0 + v2)) = 0 := by
        field_simp [show u0 + v2 ≠ 0 by linarith]; dsimp only [u0, v2]; ring
      linarith
    · refine ⟨⟨by simp [S1, p3], by simp [S1, p3], by simp [S1, p3]; positivity,
        by simp [S1, p3]; rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
      simp only [S1, p3, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
      have : f0 * (1 - u0 / (u0 + v3)) + f3 * (u0 / (u0 + v3)) = 0 := by
        field_simp [show u0 + v3 ≠ 0 by linarith]; dsimp only [u0, v3]; ring
      linarith
  · intro w ⟨hwS, hwg⟩
    refine Set.mem_biUnion (List.mem_singleton_self S1) ?_
    let a1 := w 0 * (u0 + v1) / u0
    let a2 := w 1 * (u0 + v2) / u0
    let a3 := w 2 * (u0 + v3) / u0
    let a0 := -g w / u0
    exact mem_tetSet_of_bary_weights a0 a1 a2 a3
      (div_nonneg (by linarith) hu0.le)
      (div_nonneg (mul_nonneg hwS.1 (by linarith)) hu0.le)
      (div_nonneg (mul_nonneg hwS.2.1 (by linarith)) hu0.le)
      (div_nonneg (mul_nonneg hwS.2.2.1 (by linarith)) hu0.le)
      (by dsimp only [a0, a1, a2, a3, g, u0, v1, v2, v3]; field_simp [hf0.ne]; ring)
      (by dsimp only [S1, e0, p1, p2, p3, a1]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu0.ne', show u0 + v1 ≠ 0 by linarith])
      (by dsimp only [S1, e0, p1, p2, p3, a2]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu0.ne', show u0 + v2 ≠ 0 by linarith])
      (by dsimp only [S1, e0, p1, p2, p3, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu0.ne', show u0 + v3 ≠ 0 by linarith])

private lemma sliceStdSimplex_caseB (K : Subfield ℝ) (f0 f1 f2 f3 : ℝ)
    (hf0K : f0 ∈ K) (hf1K : f1 ∈ K) (hf2K : f2 ∈ K) (hf3K : f3 ∈ K)
    (hf0 : f0 < 0) (hf1 : f1 ≤ 0) (hf2 : 0 < f2) (hf3 : 0 < f3) :
    let g (w : R3) : ℝ := f0 * (1 - w 0 - w 1 - w 2) + f1 * w 0 + f2 * w 1 + f3 * w 2
    ∃ L : List RTet,
      (∀ S ∈ L, tetInK K S ∧ tetDet S ≠ 0) ∧
      (L.Pairwise fun S1 S2 => Disjoint (interior (tetSet S1)) (interior (tetSet S2))) ∧
      (∀ S ∈ L, tetSet S ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0}) ∧
      ({w : R3 | w ∈ stdSimplex3 ∧ g w < 0} ⊆ ⋃ S ∈ L, tetSet S) := by
  intro g
  set u0 := -f0; set u1 := -f1; set v2 := f2; set v3 := f3
  have hu0 : 0 < u0 := by linarith
  have hu1 : 0 ≤ u1 := by linarith
  have hv2 : 0 < v2 := hf2
  have hv3 : 0 < v3 := hf3
  have hu0K : u0 ∈ K := K.neg_mem hf0K
  have hu1K : u1 ∈ K := K.neg_mem hf1K
  let e0 : R3 := fun _ => 0
  let e1 : R3 := fun j => if j = 0 then 1 else 0
  let p02 : R3 := fun j => if j = 1 then u0 / (u0 + v2) else 0
  let p03 : R3 := fun j => if j = 2 then u0 / (u0 + v3) else 0
  let p12 : R3 := fun j => if j = 0 then v2 / (u1 + v2) else if j = 1 then u1 / (u1 + v2) else 0
  let p13 : R3 := fun j => if j = 0 then v3 / (u1 + v3) else if j = 2 then u1 / (u1 + v3) else 0
  have he0K : vecInK K e0 := fun _ => K.zero_mem
  have he1K : vecInK K e1 := fun j => by dsimp only [e1]; split_ifs <;> [exact K.one_mem; exact K.zero_mem]
  have hp02K : vecInK K p02 := fun j => by
    dsimp only [p02]; split_ifs <;> [exact K.div_mem hu0K (K.add_mem hu0K hf2K); exact K.zero_mem]
  have hp03K : vecInK K p03 := fun j => by
    dsimp only [p03]; split_ifs <;> [exact K.div_mem hu0K (K.add_mem hu0K hf3K); exact K.zero_mem]
  have hp12K : vecInK K p12 := fun j => by
    dsimp only [p12]; split_ifs
    · exact K.div_mem hf2K (K.add_mem hu1K hf2K)
    · exact K.div_mem hu1K (K.add_mem hu1K hf2K)
    · exact K.zero_mem
  have hp13K : vecInK K p13 := fun j => by
    dsimp only [p13]; split_ifs
    · exact K.div_mem hf3K (K.add_mem hu1K hf3K)
    · exact K.div_mem hu1K (K.add_mem hu1K hf3K)
    · exact K.zero_mem
  have hconv := convex_stdSimplex3_inter_le f0 f1 f2 f3
  have htet_sub : ∀ S : RTet,
      (∀ i : Fin 4, S i ∈ stdSimplex3 ∧ g (S i) ≤ 0) →
      tetSet S ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0} := fun S hS =>
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hS i) hconv
  have hmem_e0 : e0 ∈ stdSimplex3 ∧ g e0 ≤ 0 := by simp [e0, stdSimplex3, g]; linarith
  have hmem_e1 : e1 ∈ stdSimplex3 ∧ g e1 ≤ 0 := by simp [e1, stdSimplex3, g]; linarith
  have hmem_p02 : p02 ∈ stdSimplex3 ∧ g p02 ≤ 0 := by
    refine ⟨⟨by simp [p02], by simp [p02]; positivity, by simp [p02],
      by simp [p02]; rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
    simp only [p02, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
    have : f0 * (1 - u0 / (u0 + v2)) + f2 * (u0 / (u0 + v2)) = 0 := by
      field_simp [show u0 + v2 ≠ 0 by linarith]; dsimp only [u0, v2]; ring
    linarith
  have hmem_p03 : p03 ∈ stdSimplex3 ∧ g p03 ≤ 0 := by
    refine ⟨⟨by simp [p03], by simp [p03], by simp [p03]; positivity,
      by simp [p03]; rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
    simp only [p03, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
    have : f0 * (1 - u0 / (u0 + v3)) + f3 * (u0 / (u0 + v3)) = 0 := by
      field_simp [show u0 + v3 ≠ 0 by linarith]; dsimp only [u0, v3]; ring
    linarith
  have hmem_p12 : p12 ∈ stdSimplex3 ∧ g p12 ≤ 0 := by
    refine ⟨⟨by simp [p12]; positivity, by simp [p12]; positivity, by simp [p12], ?_⟩, ?_⟩
    · simp only [p12, ↓reduceIte, Fin.reduceEq, add_zero]
      have : v2 / (u1 + v2) + u1 / (u1 + v2) = 1 := by field_simp [show u1 + v2 ≠ 0 by linarith]; ring
      linarith
    · simp only [p12, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
      have : f0 * (1 - v2 / (u1 + v2) - u1 / (u1 + v2)) + f1 * (v2 / (u1 + v2)) + f2 * (u1 / (u1 + v2)) = 0 := by
        field_simp [show u1 + v2 ≠ 0 by linarith]; dsimp only [u1, v2]; ring
      linarith
  have hmem_p13 : p13 ∈ stdSimplex3 ∧ g p13 ≤ 0 := by
    refine ⟨⟨by simp [p13]; positivity, by simp [p13], by simp [p13]; positivity, ?_⟩, ?_⟩
    · simp only [p13, ↓reduceIte, Fin.reduceEq, add_zero]
      have : v3 / (u1 + v3) + u1 / (u1 + v3) = 1 := by field_simp [show u1 + v3 ≠ 0 by linarith]; ring
      linarith
    · simp only [p13, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
      have : f0 * (1 - v3 / (u1 + v3) - u1 / (u1 + v3)) + f1 * (v3 / (u1 + v3)) + f3 * (u1 / (u1 + v3)) = 0 := by
        field_simp [show u1 + v3 ≠ 0 by linarith]; dsimp only [u1, v3]; ring
      linarith
  let S3 : RTet := fun i => match i with | 0 => e0 | 1 => p02 | 2 => p03 | 3 => p12
  have hS3det : tetDet S3 ≠ 0 := by
    unfold tetDet; rw [Matrix.det_fin_three]
    have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, S3, e0, p02, p03, p12,
      ↓reduceIte, Fin.reduceEq, sub_zero, zero_mul, mul_zero, sub_self, add_zero, zero_add]
    positivity
  have hS3sub : tetSet S3 ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0} :=
    htet_sub S3 (fun i => by fin_cases i <;> assumption)
  have hS3K : tetInK K S3 := fun i => by fin_cases i <;> assumption
  by_cases hu1z : u1 = 0
  · refine ⟨[S3], ?_, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro S hS; simp only [List.mem_singleton] at hS; subst hS; exact ⟨hS3K, hS3det⟩
    · intro S hS; simp only [List.mem_singleton] at hS; subst hS; exact hS3sub
    · intro w ⟨hwS, hwg⟩
      refine Set.mem_biUnion (List.mem_singleton_self S3) ?_
      have hf1z : f1 = 0 := by linarith
      let a3 := w 0
      let a1 := w 1 * (u0 + v2) / u0
      let a2 := w 2 * (u0 + v3) / u0
      let a0 := -g w / u0
      exact mem_tetSet_of_bary_weights a0 a1 a2 a3
        (div_nonneg (by linarith) hu0.le)
        (div_nonneg (mul_nonneg hwS.2.1 (by linarith)) hu0.le)
        (div_nonneg (mul_nonneg hwS.2.2.1 (by linarith)) hu0.le)
        hwS.1
        (by dsimp only [a0, a1, a2, a3, g, u0, v2, v3]; rw [hf1z]; field_simp [hf0.ne]; ring)
        (by dsimp only [S3, e0, p02, p03, p12, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero, hu1z]; field_simp [hv2.ne'])
        (by dsimp only [S3, e0, p02, p03, p12, a1]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero, hu1z, zero_div]; field_simp [hu0.ne', show u0 + v2 ≠ 0 by linarith])
        (by dsimp only [S3, e0, p02, p03, p12, a2]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu0.ne', show u0 + v3 ≠ 0 by linarith])
  · have hu1pos : 0 < u1 := lt_of_le_of_ne hu1 (Ne.symm hu1z)
    let S1 : RTet := fun i => match i with | 0 => e0 | 1 => e1 | 2 => p12 | 3 => p13
    let S2 : RTet := fun i => match i with | 0 => e0 | 1 => p03 | 2 => p12 | 3 => p13
    have hS1K : tetInK K S1 := fun i => by fin_cases i <;> assumption
    have hS2K : tetInK K S2 := fun i => by fin_cases i <;> assumption
    have hS1det : tetDet S1 ≠ 0 := by
      unfold tetDet; rw [Matrix.det_fin_three]
      have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, S1, e0, e1, p12, p13,
        ↓reduceIte, Fin.reduceEq, sub_zero, zero_mul, mul_zero, one_mul, add_zero]
      positivity
    have hS2det : tetDet S2 ≠ 0 := by
      unfold tetDet; rw [Matrix.det_fin_three]
      have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, S2, e0, p03, p12, p13,
        ↓reduceIte, Fin.reduceEq, sub_zero, zero_mul, mul_zero, sub_self, zero_sub, add_zero]
      have hpos : 0 < u0 / (u0 + v3) * (u1 / (u1 + v2) * (v3 / (u1 + v3))) := by positivity
      linarith
    have hS12 : Disjoint (interior (tetSet S1)) (interior (tetSet S2)) := by
      apply disjoint_interior_of_sep_plane (fun j => match j with | 0 => -u1 | 1 => v2 | 2 => v3) 0
      · intro h0; have := congrFun h0 1; change v2 = 0 at this; linarith
      · intro i; fin_cases i
        · simp [S1, e0, dot3]
        · simp [S1, e1, dot3]; linarith
        · simp [S1, p12, dot3, Fin.sum_univ_three]; field_simp [show u1 + v2 ≠ 0 by linarith]; ring_nf; linarith
        · simp [S1, p13, dot3, Fin.sum_univ_three]; field_simp [show u1 + v3 ≠ 0 by linarith]; ring_nf; linarith
      · intro i; fin_cases i
        · simp [S2, e0, dot3]
        · simp [S2, p03, dot3]; positivity
        · simp [S2, p12, dot3, Fin.sum_univ_three]; field_simp [show u1 + v2 ≠ 0 by linarith]; ring_nf; linarith
        · simp [S2, p13, dot3, Fin.sum_univ_three]; field_simp [show u1 + v3 ≠ 0 by linarith]; ring_nf; linarith
    have hS13 : Disjoint (interior (tetSet S1)) (interior (tetSet S3)) := by
      apply disjoint_interior_of_sep_plane (fun j => match j with | 0 => -u1 | 1 => v2 | 2 => v3) 0
      · intro h0; have := congrFun h0 1; change v2 = 0 at this; linarith
      · intro i; fin_cases i
        · simp [S1, e0, dot3]
        · simp [S1, e1, dot3]; linarith
        · simp [S1, p12, dot3, Fin.sum_univ_three]; field_simp [show u1 + v2 ≠ 0 by linarith]; ring_nf; linarith
        · simp [S1, p13, dot3, Fin.sum_univ_three]; field_simp [show u1 + v3 ≠ 0 by linarith]; ring_nf; linarith
      · intro i; fin_cases i
        · simp [S3, e0, dot3]
        · simp [S3, p02, dot3]; positivity
        · simp [S3, p03, dot3]; positivity
        · simp [S3, p12, dot3, Fin.sum_univ_three]; field_simp [show u1 + v2 ≠ 0 by linarith]; ring_nf; linarith
    have hS23 : Disjoint (interior (tetSet S2)) (interior (tetSet S3)) := by
      apply disjoint_interior_of_sep_plane (fun j => match j with | 0 => -u1 | 1 => v2 | 2 => 0) 0
      · intro h0; have := congrFun h0 1; change v2 = 0 at this; linarith
      · intro i; fin_cases i
        · simp [S2, e0, dot3]
        · simp [S2, p03, dot3]
        · simp [S2, p12, dot3, Fin.sum_univ_three]; field_simp [show u1 + v2 ≠ 0 by linarith]; ring_nf; linarith
        · simp [S2, p13, dot3, Fin.sum_univ_three]
          have : 0 ≤ u1 * (v3 / (u1 + v3)) := by positivity
          linarith
      · intro i; fin_cases i
        · simp [S3, e0, dot3]
        · simp [S3, p02, dot3]; positivity
        · simp [S3, p03, dot3]
        · simp [S3, p12, dot3, Fin.sum_univ_three]; field_simp [show u1 + v2 ≠ 0 by linarith]; ring_nf; linarith
    refine ⟨[S1, S2, S3], ?_, ?_, ?_, ?_⟩
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact ⟨hS1K, hS1det⟩
      · exact ⟨hS2K, hS2det⟩
      · exact ⟨hS3K, hS3det⟩
    · simp [hS12, hS13, hS23]
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact htet_sub S1 (fun i => by fin_cases i <;> assumption)
      · exact htet_sub S2 (fun i => by fin_cases i <;> assumption)
      · exact hS3sub
    · intro w ⟨hwS, hwg⟩
      have hgw : v2 * w 1 + v3 * w 2 ≤ u0 * (1 - w 0 - w 1 - w 2) + u1 * w 0 := by
        dsimp only [g, u0, u1, v2, v3] at hwg ⊢; linarith
      by_cases h1 : v2 * w 1 + v3 * w 2 ≤ u1 * w 0
      · refine Set.mem_biUnion (List.mem_cons_self) ?_
        let a0 := 1 - w 0 - w 1 - w 2
        let a1 := (u1 * w 0 - v2 * w 1 - v3 * w 2) / u1
        let a2 := w 1 * (u1 + v2) / u1
        let a3 := w 2 * (u1 + v3) / u1
        exact mem_tetSet_of_bary_weights a0 a1 a2 a3
          (by linarith [hwS.2.2.2])
          (div_nonneg (by linarith) hu1pos.le)
          (div_nonneg (mul_nonneg hwS.2.1 (by linarith)) hu1pos.le)
          (div_nonneg (mul_nonneg hwS.2.2.1 (by linarith)) hu1pos.le)
          (by dsimp only [a0, a1, a2, a3]; field_simp [hu1pos.ne']; ring)
          (by dsimp only [S1, e0, e1, p12, p13, a1, a2, a3]; simp only [↓reduceIte, mul_zero, zero_add, mul_one]; field_simp [hu1pos.ne', show u1 + v2 ≠ 0 by linarith, show u1 + v3 ≠ 0 by linarith]; ring)
          (by dsimp only [S1, e0, e1, p12, p13, a2]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu1pos.ne', show u1 + v2 ≠ 0 by linarith])
          (by dsimp only [S1, e0, e1, p12, p13, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu1pos.ne', show u1 + v3 ≠ 0 by linarith])
      · push Not at h1
        by_cases h2 : v2 * w 1 ≤ u1 * w 0
        · refine Set.mem_biUnion (List.mem_cons_of_mem S1 List.mem_cons_self) ?_
          let a0 := (u0 * (1 - w 0 - w 1 - w 2) + u1 * w 0 - v2 * w 1 - v3 * w 2) / u0
          let a1 := (v2 * w 1 + v3 * w 2 - u1 * w 0) * (u0 + v3) / (u0 * v3)
          let a2 := w 1 * (u1 + v2) / u1
          let a3 := (u1 * w 0 - v2 * w 1) * (u1 + v3) / (u1 * v3)
          exact mem_tetSet_of_bary_weights a0 a1 a2 a3
            (div_nonneg (by linarith) hu0.le)
            (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hu0 hv3).le)
            (div_nonneg (mul_nonneg hwS.2.1 (by linarith)) hu1pos.le)
            (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hu1pos hv3).le)
            (by dsimp only [a0, a1, a2, a3]; field_simp [hu0.ne', hu1pos.ne', hv3.ne']; ring)
            (by dsimp only [S2, e0, p03, p12, p13, a2, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu1pos.ne', hv3.ne', show u1 + v2 ≠ 0 by linarith, show u1 + v3 ≠ 0 by linarith]; ring)
            (by dsimp only [S2, e0, p03, p12, p13, a2]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu1pos.ne', show u1 + v2 ≠ 0 by linarith])
            (by dsimp only [S2, e0, p03, p12, p13, a1, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu0.ne', hu1pos.ne', hv3.ne', show u0 + v3 ≠ 0 by linarith, show u1 + v3 ≠ 0 by linarith]; ring)
        · push Not at h2
          refine Set.mem_biUnion (List.mem_cons_of_mem S1 (List.mem_cons_of_mem S2 List.mem_cons_self)) ?_
          let a0 := (u0 * (1 - w 0 - w 1 - w 2) + u1 * w 0 - v2 * w 1 - v3 * w 2) / u0
          let a1 := (v2 * w 1 - u1 * w 0) * (u0 + v2) / (u0 * v2)
          let a2 := w 2 * (u0 + v3) / u0
          let a3 := w 0 * (u1 + v2) / v2
          exact mem_tetSet_of_bary_weights a0 a1 a2 a3
            (div_nonneg (by linarith) hu0.le)
            (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hu0 hv2).le)
            (div_nonneg (mul_nonneg hwS.2.2.1 (by linarith)) hu0.le)
            (div_nonneg (mul_nonneg hwS.1 (by linarith)) hv2.le)
            (by dsimp only [a0, a1, a2, a3]; field_simp [hu0.ne', hv2.ne']; ring)
            (by dsimp only [S3, e0, p02, p03, p12, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hv2.ne', show u1 + v2 ≠ 0 by linarith])
            (by dsimp only [S3, e0, p02, p03, p12, a1, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu0.ne', hv2.ne', show u0 + v2 ≠ 0 by linarith, show u1 + v2 ≠ 0 by linarith]; ring)
            (by dsimp only [S3, e0, p02, p03, p12, a2]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu0.ne', show u0 + v3 ≠ 0 by linarith])

private lemma sliceStdSimplex_caseC (K : Subfield ℝ) (f0 f1 f2 f3 : ℝ)
    (hf0K : f0 ∈ K) (hf1K : f1 ∈ K) (hf2K : f2 ∈ K) (hf3K : f3 ∈ K)
    (hf0 : f0 < 0) (h12 : f1 ≤ f2) (hf2 : f2 ≤ 0) (hf3 : 0 < f3) :
    let g (w : R3) : ℝ := f0 * (1 - w 0 - w 1 - w 2) + f1 * w 0 + f2 * w 1 + f3 * w 2
    ∃ L : List RTet,
      (∀ S ∈ L, tetInK K S ∧ tetDet S ≠ 0) ∧
      (L.Pairwise fun S1 S2 => Disjoint (interior (tetSet S1)) (interior (tetSet S2))) ∧
      (∀ S ∈ L, tetSet S ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0}) ∧
      ({w : R3 | w ∈ stdSimplex3 ∧ g w < 0} ⊆ ⋃ S ∈ L, tetSet S) := by
  intro g
  set u0 := -f0; set u1 := -f1; set u2 := -f2; set v3 := f3
  have hu0 : 0 < u0 := by linarith
  have hu1 : 0 ≤ u1 := by linarith
  have hu2 : 0 ≤ u2 := by linarith
  have hv3 : 0 < v3 := hf3
  have hu1_ge_u2 : u2 ≤ u1 := by linarith
  have hu0K : u0 ∈ K := K.neg_mem hf0K
  have hu1K : u1 ∈ K := K.neg_mem hf1K
  have hu2K : u2 ∈ K := K.neg_mem hf2K
  let e0 : R3 := fun _ => 0
  let e1 : R3 := fun j => if j = 0 then 1 else 0
  let e2 : R3 := fun j => if j = 1 then 1 else 0
  let q0 : R3 := fun j => if j = 2 then u0 / (u0 + v3) else 0
  let q1 : R3 := fun j => if j = 0 then v3 / (u1 + v3) else if j = 2 then u1 / (u1 + v3) else 0
  let q2 : R3 := fun j => if j = 1 then v3 / (u2 + v3) else if j = 2 then u2 / (u2 + v3) else 0
  have he0K : vecInK K e0 := fun _ => K.zero_mem
  have he1K : vecInK K e1 := fun j => by dsimp only [e1]; split_ifs <;> [exact K.one_mem; exact K.zero_mem]
  have he2K : vecInK K e2 := fun j => by dsimp only [e2]; split_ifs <;> [exact K.one_mem; exact K.zero_mem]
  have hq0K : vecInK K q0 := fun j => by
    dsimp only [q0]; split_ifs <;> [exact K.div_mem hu0K (K.add_mem hu0K hf3K); exact K.zero_mem]
  have hq1K : vecInK K q1 := fun j => by
    dsimp only [q1]; split_ifs
    · exact K.div_mem hf3K (K.add_mem hu1K hf3K)
    · exact K.div_mem hu1K (K.add_mem hu1K hf3K)
    · exact K.zero_mem
  have hq2K : vecInK K q2 := fun j => by
    dsimp only [q2]; split_ifs
    · exact K.div_mem hf3K (K.add_mem hu2K hf3K)
    · exact K.div_mem hu2K (K.add_mem hu2K hf3K)
    · exact K.zero_mem
  have hconv := convex_stdSimplex3_inter_le f0 f1 f2 f3
  have htet_sub : ∀ S : RTet,
      (∀ i : Fin 4, S i ∈ stdSimplex3 ∧ g (S i) ≤ 0) →
      tetSet S ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0} := fun S hS =>
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hS i) hconv
  have hmem_e0 : e0 ∈ stdSimplex3 ∧ g e0 ≤ 0 := by simp [e0, stdSimplex3, g]; linarith
  have hmem_e1 : e1 ∈ stdSimplex3 ∧ g e1 ≤ 0 := by simp [e1, stdSimplex3, g]; linarith
  have hmem_e2 : e2 ∈ stdSimplex3 ∧ g e2 ≤ 0 := by simp [e2, stdSimplex3, g]; linarith
  have hmem_q0 : q0 ∈ stdSimplex3 ∧ g q0 ≤ 0 := by
    refine ⟨⟨by simp [q0], by simp [q0], by simp [q0]; positivity,
      by simp [q0]; rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
    simp only [q0, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
    have : f0 * (1 - u0 / (u0 + v3)) + f3 * (u0 / (u0 + v3)) = 0 := by
      field_simp [show u0 + v3 ≠ 0 by linarith]; dsimp only [u0, v3]; ring
    linarith
  have hmem_q1 : q1 ∈ stdSimplex3 ∧ g q1 ≤ 0 := by
    refine ⟨⟨by simp [q1]; positivity, by simp [q1], by simp [q1]; positivity, ?_⟩, ?_⟩
    · simp only [q1, ↓reduceIte, Fin.reduceEq, add_zero]
      have : v3 / (u1 + v3) + u1 / (u1 + v3) = 1 := by field_simp [show u1 + v3 ≠ 0 by linarith]; ring
      linarith
    · simp only [q1, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
      have : f0 * (1 - v3 / (u1 + v3) - u1 / (u1 + v3)) + f1 * (v3 / (u1 + v3)) + f3 * (u1 / (u1 + v3)) = 0 := by
        field_simp [show u1 + v3 ≠ 0 by linarith]; dsimp only [u1, v3]; ring
      linarith
  have hmem_q2 : q2 ∈ stdSimplex3 ∧ g q2 ≤ 0 := by
    refine ⟨⟨by simp [q2], by simp [q2]; positivity, by simp [q2]; positivity, ?_⟩, ?_⟩
    · simp only [q2, ↓reduceIte, Fin.reduceEq, zero_add]
      have : v3 / (u2 + v3) + u2 / (u2 + v3) = 1 := by field_simp [show u2 + v3 ≠ 0 by linarith]; ring
      linarith
    · simp only [q2, g, ↓reduceIte, Fin.reduceEq, sub_zero, mul_zero, add_zero]
      have : f0 * (1 - v3 / (u2 + v3) - u2 / (u2 + v3)) + f2 * (v3 / (u2 + v3)) + f3 * (u2 / (u2 + v3)) = 0 := by
        field_simp [show u2 + v3 ≠ 0 by linarith]; dsimp only [u2, v3]; ring
      linarith
  let T1 : RTet := fun i => match i with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => q2
  let T2 : RTet := fun i => match i with | 0 => e0 | 1 => e1 | 2 => q1 | 3 => q2
  let T3 : RTet := fun i => match i with | 0 => e0 | 1 => q0 | 2 => q1 | 3 => q2
  have hT1K : tetInK K T1 := fun i => by fin_cases i <;> assumption
  have hT2K : tetInK K T2 := fun i => by fin_cases i <;> assumption
  have hT3K : tetInK K T3 := fun i => by fin_cases i <;> assumption
  have hT1sub : tetSet T1 ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0} :=
    htet_sub T1 (fun i => by fin_cases i <;> assumption)
  have hT2sub : tetSet T2 ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0} :=
    htet_sub T2 (fun i => by fin_cases i <;> assumption)
  have hT3sub : tetSet T3 ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0} :=
    htet_sub T3 (fun i => by fin_cases i <;> assumption)
  have hT3det : tetDet T3 ≠ 0 := by
    unfold tetDet; rw [Matrix.det_fin_three]
    have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, T3, e0, q0, q1, q2,
      ↓reduceIte, Fin.reduceEq, sub_zero, zero_mul, mul_zero, sub_self, add_zero, zero_add]
    positivity
  have hT3cov : ∀ w ∈ stdSimplex3, g w ≤ 0 → u1 * w 0 + u2 * w 1 ≤ v3 * w 2 → w ∈ tetSet T3 := by
    intro w hwS hwg hlow
    have hgw : v3 * w 2 ≤ u0 * (1 - w 0 - w 1 - w 2) + u1 * w 0 + u2 * w 1 := by
      dsimp only [g, u0, u1, u2, v3] at hwg ⊢; linarith
    let a3 := w 1 * (u2 + v3) / v3
    let a2 := w 0 * (u1 + v3) / v3
    let a1 := (v3 * w 2 - u1 * w 0 - u2 * w 1) * (u0 + v3) / (u0 * v3)
    let a0 := (u0 * (1 - w 0 - w 1 - w 2) + u1 * w 0 + u2 * w 1 - v3 * w 2) / u0
    exact mem_tetSet_of_bary_weights a0 a1 a2 a3
      (div_nonneg (by linarith) hu0.le)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hu0 hv3).le)
      (div_nonneg (mul_nonneg hwS.1 (by linarith)) hv3.le)
      (div_nonneg (mul_nonneg hwS.2.1 (by linarith)) hv3.le)
      (by dsimp only [a0, a1, a2, a3]; field_simp [hu0.ne', hv3.ne']; ring)
      (by dsimp only [T3, e0, q0, q1, q2, a2]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hv3.ne', show u1 + v3 ≠ 0 by linarith])
      (by dsimp only [T3, e0, q0, q1, q2, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hv3.ne', show u2 + v3 ≠ 0 by linarith])
      (by dsimp only [T3, e0, q0, q1, q2, a1, a2, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add]; field_simp [hu0.ne', hv3.ne', show u0 + v3 ≠ 0 by linarith, show u1 + v3 ≠ 0 by linarith, show u2 + v3 ≠ 0 by linarith]; ring)
  have hT2cov : 0 < u1 → ∀ w ∈ stdSimplex3, u2 * w 1 ≤ v3 * w 2 → v3 * w 2 ≤ u1 * w 0 + u2 * w 1 → w ∈ tetSet T2 := by
    intro hu1p w hwS hlow hhi
    let a0 := 1 - w 0 - w 1 - w 2
    let a3 := w 1 * (u2 + v3) / v3
    let a2 := (v3 * w 2 - u2 * w 1) * (u1 + v3) / (u1 * v3)
    let a1 := (u1 * w 0 + u2 * w 1 - v3 * w 2) / u1
    exact mem_tetSet_of_bary_weights a0 a1 a2 a3
      (by linarith [hwS.2.2.2])
      (div_nonneg (by linarith) hu1p.le)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hu1p hv3).le)
      (div_nonneg (mul_nonneg hwS.2.1 (by linarith)) hv3.le)
      (by dsimp only [a0, a1, a2, a3]; field_simp [hu1p.ne', hv3.ne']; ring)
      (by dsimp only [T2, e0, e1, q1, q2, a1, a2]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero, mul_one]; field_simp [hu1p.ne', hv3.ne', show u1 + v3 ≠ 0 by linarith]; ring)
      (by dsimp only [T2, e0, e1, q1, q2, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hv3.ne', show u2 + v3 ≠ 0 by linarith])
      (by dsimp only [T2, e0, e1, q1, q2, a2, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu1p.ne', hv3.ne', show u1 + v3 ≠ 0 by linarith, show u2 + v3 ≠ 0 by linarith]; ring)
  have hT1cov : 0 < u2 → ∀ w ∈ stdSimplex3, v3 * w 2 ≤ u2 * w 1 → w ∈ tetSet T1 := by
    intro hu2p w hwS hhi
    let a0 := 1 - w 0 - w 1 - w 2
    let a1 := w 0
    let a3 := w 2 * (u2 + v3) / u2
    let a2 := (u2 * w 1 - v3 * w 2) / u2
    exact mem_tetSet_of_bary_weights a0 a1 a2 a3
      (by linarith [hwS.2.2.2])
      hwS.1
      (div_nonneg (by linarith) hu2p.le)
      (div_nonneg (mul_nonneg hwS.2.2.1 (by linarith)) hu2p.le)
      (by dsimp only [a0, a1, a2, a3]; field_simp [hu2p.ne']; ring)
      (by dsimp only [T1, e0, e1, e2, q2, a1]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero, mul_one])
      (by dsimp only [T1, e0, e1, e2, q2, a2, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero, mul_one]; field_simp [hu2p.ne', show u2 + v3 ≠ 0 by linarith]; ring)
      (by dsimp only [T1, e0, e1, e2, q2, a3]; simp only [↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]; field_simp [hu2p.ne', show u2 + v3 ≠ 0 by linarith])
  have hT12 : Disjoint (interior (tetSet T1)) (interior (tetSet T2)) := by
    apply disjoint_interior_of_sep_plane (fun j => match j with | 0 => 0 | 1 => -u2 | 2 => v3) 0
    · intro h0; have := congrFun h0 2; change v3 = 0 at this; linarith
    · intro i; fin_cases i
      · simp [T1, e0, dot3]
      · simp [T1, e1, dot3]
      · simp [T1, e2, dot3]; linarith
      · simp [T1, q2, dot3, Fin.sum_univ_three]; exact le_of_eq (by field_simp [show u2 + v3 ≠ 0 by linarith])
    · intro i; fin_cases i
      · simp [T2, e0, dot3]
      · simp [T2, e1, dot3]
      · simp [T2, q1, dot3, Fin.sum_univ_three]; positivity
      · simp [T2, q2, dot3, Fin.sum_univ_three]; exact le_of_eq (by field_simp [show u2 + v3 ≠ 0 by linarith])
  have hT13 : Disjoint (interior (tetSet T1)) (interior (tetSet T3)) := by
    apply disjoint_interior_of_sep_plane (fun j => match j with | 0 => 0 | 1 => -u2 | 2 => v3) 0
    · intro h0; have := congrFun h0 2; change v3 = 0 at this; linarith
    · intro i; fin_cases i
      · simp [T1, e0, dot3]
      · simp [T1, e1, dot3]
      · simp [T1, e2, dot3]; linarith
      · simp [T1, q2, dot3, Fin.sum_univ_three]; exact le_of_eq (by field_simp [show u2 + v3 ≠ 0 by linarith])
    · intro i; fin_cases i
      · simp [T3, e0, dot3]
      · simp [T3, q0, dot3]; positivity
      · simp [T3, q1, dot3, Fin.sum_univ_three]; positivity
      · simp [T3, q2, dot3, Fin.sum_univ_three]; exact le_of_eq (by field_simp [show u2 + v3 ≠ 0 by linarith])
  have hT23 : Disjoint (interior (tetSet T2)) (interior (tetSet T3)) := by
    apply disjoint_interior_of_sep_plane (fun j => match j with | 0 => -u1 | 1 => -u2 | 2 => v3) 0
    · intro h0; have := congrFun h0 2; change v3 = 0 at this; linarith
    · intro i; fin_cases i
      · simp [T2, e0, dot3]
      · simp [T2, e1, dot3]; linarith
      · simp [T2, q1, dot3, Fin.sum_univ_three]; exact le_of_eq (by field_simp [show u1 + v3 ≠ 0 by linarith])
      · simp [T2, q2, dot3, Fin.sum_univ_three]; exact le_of_eq (by field_simp [show u2 + v3 ≠ 0 by linarith])
    · intro i; fin_cases i
      · simp [T3, e0, dot3]
      · simp [T3, q0, dot3]; positivity
      · simp [T3, q1, dot3, Fin.sum_univ_three]; exact le_of_eq (by field_simp [show u1 + v3 ≠ 0 by linarith])
      · simp [T3, q2, dot3, Fin.sum_univ_three]; exact le_of_eq (by field_simp [show u2 + v3 ≠ 0 by linarith])
  by_cases hu2p : 0 < u2
  · have hu1p : 0 < u1 := lt_of_lt_of_le hu2p hu1_ge_u2
    have hT1det : tetDet T1 ≠ 0 := by
      unfold tetDet; rw [Matrix.det_fin_three]
      have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, T1, e0, e1, e2, q2,
        ↓reduceIte, Fin.reduceEq, sub_zero, zero_mul, mul_zero, one_mul, add_zero]
      positivity
    have hT2det : tetDet T2 ≠ 0 := by
      unfold tetDet; rw [Matrix.det_fin_three]
      have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, T2, e0, e1, q1, q2,
        ↓reduceIte, Fin.reduceEq, sub_zero, zero_mul, mul_zero, one_mul, zero_sub, add_zero]
      have hpos : 0 < u1 / (u1 + v3) * (v3 / (u2 + v3)) := by positivity
      linarith
    refine ⟨[T1, T2, T3], ?_, by simp [hT12, hT13, hT23], ?_, ?_⟩
    · intro S hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact ⟨hT1K, hT1det⟩
      · exact ⟨hT2K, hT2det⟩
      · exact ⟨hT3K, hT3det⟩
    · intro S hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl <;> assumption
    · intro w ⟨hwS, hwg⟩
      by_cases h1 : v3 * w 2 ≤ u2 * w 1
      · exact Set.mem_biUnion List.mem_cons_self (hT1cov hu2p w hwS h1)
      · by_cases h2 : v3 * w 2 ≤ u1 * w 0 + u2 * w 1
        · exact Set.mem_biUnion (List.mem_cons_of_mem T1 List.mem_cons_self) (hT2cov hu1p w hwS (by linarith) h2)
        · exact Set.mem_biUnion (List.mem_cons_of_mem T1 (List.mem_cons_of_mem T2 List.mem_cons_self))
            (hT3cov w hwS hwg.le (by linarith))
  · have hu2z : u2 = 0 := le_antisymm (le_of_not_gt hu2p) hu2
    by_cases hu1p : 0 < u1
    · have hT2det : tetDet T2 ≠ 0 := by
        unfold tetDet; rw [Matrix.det_fin_three]
        have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
        simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, T2, e0, e1, q1, q2,
          ↓reduceIte, Fin.reduceEq, sub_zero, zero_mul, mul_zero, one_mul, zero_sub, add_zero]
        have hpos : 0 < u1 / (u1 + v3) * (v3 / (u2 + v3)) := by positivity
        linarith
      refine ⟨[T2, T3], ?_, by simp [hT23], ?_, ?_⟩
      · intro S hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl
        · exact ⟨hT2K, hT2det⟩
        · exact ⟨hT3K, hT3det⟩
      · intro S hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl <;> assumption
      · intro w ⟨hwS, hwg⟩
        by_cases h2 : v3 * w 2 ≤ u1 * w 0 + u2 * w 1
        · exact Set.mem_biUnion List.mem_cons_self
            (hT2cov hu1p w hwS (by rw [hu2z, zero_mul]; exact mul_nonneg hv3.le hwS.2.2.1) h2)
        · exact Set.mem_biUnion (List.mem_cons_of_mem T2 List.mem_cons_self)
            (hT3cov w hwS hwg.le (by linarith))
    · have hu1z : u1 = 0 := le_antisymm (le_of_not_gt hu1p) hu1
      refine ⟨[T3], ?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · intro S hS; simp only [List.mem_singleton] at hS; subst hS; exact ⟨hT3K, hT3det⟩
      · intro S hS; simp only [List.mem_singleton] at hS; subst hS; exact hT3sub
      · intro w ⟨hwS, hwg⟩
        exact Set.mem_biUnion (List.mem_singleton_self T3)
          (hT3cov w hwS hwg.le (by rw [hu1z, hu2z]; simp; exact mul_nonneg hv3.le hwS.2.2.1))

private lemma sliceStdSimplex_inK (K : Subfield ℝ) (f0 f1 f2 f3 : ℝ)
    (hf0K : f0 ∈ K) (hf1K : f1 ∈ K) (hf2K : f2 ∈ K) (hf3K : f3 ∈ K)
    (h01 : f0 ≤ f1) (h12 : f1 ≤ f2) (h23 : f2 ≤ f3) :
    let g (w : R3) : ℝ := f0 * (1 - w 0 - w 1 - w 2) + f1 * w 0 + f2 * w 1 + f3 * w 2
    ∃ L : List RTet,
      (∀ S ∈ L, tetInK K S ∧ tetDet S ≠ 0) ∧
      (L.Pairwise fun S1 S2 => Disjoint (interior (tetSet S1)) (interior (tetSet S2))) ∧
      (∀ S ∈ L, tetSet S ⊆ {w : R3 | w ∈ stdSimplex3 ∧ g w ≤ 0}) ∧
      ({w : R3 | w ∈ stdSimplex3 ∧ g w < 0} ⊆ ⋃ S ∈ L, tetSet S) := by
  intro g
  by_cases hc1 : f3 ≤ 0
  · let e0 : R3 := fun _ => 0
    let e1 : R3 := fun j => if j = 0 then 1 else 0
    let e2 : R3 := fun j => if j = 1 then 1 else 0
    let e3 : R3 := fun j => if j = 2 then 1 else 0
    let T0 : RTet := fun i => match i with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3
    have hT0det : tetDet T0 ≠ 0 := by
      unfold tetDet; rw [Matrix.det_fin_three]
      have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, T0, e0, e1, e2, e3,
        ↓reduceIte, Fin.reduceEq]
      norm_num
    refine ⟨[T0], ?_, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro S hS; simp only [List.mem_singleton] at hS; subst hS
      refine ⟨fun i j => ?_, hT0det⟩
      fin_cases i
      · exact K.zero_mem
      · dsimp only [T0, e1]; split_ifs <;> [exact K.one_mem; exact K.zero_mem]
      · dsimp only [T0, e2]; split_ifs <;> [exact K.one_mem; exact K.zero_mem]
      · dsimp only [T0, e3]; split_ifs <;> [exact K.one_mem; exact K.zero_mem]
    · intro S hS; simp only [List.mem_singleton] at hS; subst hS
      refine convexHull_min ?_ (convex_stdSimplex3_inter_le f0 f1 f2 f3)
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [T0, e0, e1, e2, e3, stdSimplex3, g] <;> linarith
    · intro w ⟨hwS, _⟩
      refine Set.mem_biUnion (List.mem_singleton_self T0) ?_
      exact mem_tetSet_of_bary_weights (1 - w 0 - w 1 - w 2) (w 0) (w 1) (w 2)
        (by linarith [hwS.2.2.2]) hwS.1 hwS.2.1 hwS.2.2.1 (by ring)
        (by dsimp only [T0, e0, e1, e2, e3]; simp)
        (by dsimp only [T0, e0, e1, e2, e3]; simp)
        (by dsimp only [T0, e0, e1, e2, e3]; simp)
  push Not at hc1
  by_cases hc2 : 0 ≤ f0
  · refine ⟨[], by simp, List.Pairwise.nil, by simp, ?_⟩
    intro w ⟨hwS, hwg⟩
    have : 0 ≤ g w := by
      dsimp only [g]
      have ht0 : 0 ≤ 1 - w 0 - w 1 - w 2 := by linarith [hwS.2.2.2]
      have hf1 : 0 ≤ f1 := le_trans hc2 h01
      have hf2 : 0 ≤ f2 := le_trans hf1 h12
      have hf3 : 0 ≤ f3 := le_trans hf2 h23
      nlinarith [hwS.1, hwS.2.1, hwS.2.2.1]
    linarith
  push Not at hc2
  by_cases hcA : 0 < f1
  · exact sliceStdSimplex_caseA K f0 f1 f2 f3 hf0K hf1K hf2K hf3K hc2 hcA (lt_of_lt_of_le hcA h12) hc1
  push Not at hcA
  by_cases hcB : 0 < f2
  · exact sliceStdSimplex_caseB K f0 f1 f2 f3 hf0K hf1K hf2K hf3K hc2 hcA hcB hc1
  push Not at hcB
  exact sliceStdSimplex_caseC K f0 f1 f2 f3 hf0K hf1K hf2K hf3K hc2 h12 hcB hc1

private lemma sliceTet_inK (K : Subfield ℝ) (T : RTet) (hTK : tetInK K T) (hTdet : tetDet T ≠ 0)
    (a : R3) (b : ℝ) (haK : vecInK K a) (hbK : b ∈ K) :
    ∃ L : List RTet,
      (∀ S ∈ L, tetInK K S ∧ tetDet S ≠ 0) ∧
      (L.Pairwise fun S1 S2 => Disjoint (interior (tetSet S1)) (interior (tetSet S2))) ∧
      (∀ S ∈ L, tetSet S ⊆ tetSet T ∩ {x : R3 | dot3 a x ≤ b}) ∧
      (tetSet T ∩ {x : R3 | dot3 a x < b} ⊆ ⋃ S ∈ L, tetSet S) := by
  let f (x : R3) : ℝ := dot3 a x - b
  obtain ⟨σ, h01, h12, h23⟩ := exists_sort_perm_fin4 (fun i => f (T i))
  let T' : RTet := T ∘ σ
  have hT'K : tetInK K T' := fun i => hTK (σ i)
  have hT'det : tetDet T' ≠ 0 := tetDet_perm_ne_zero T σ hTdet
  have hT'set : tetSet T' = tetSet T := tetSet_perm T σ
  have hfK : ∀ i : Fin 4, f (T' i) ∈ K := fun i =>
    K.sub_mem (K.sum_mem fun j _ => K.mul_mem (haK j) (hT'K i j)) hbK
  obtain ⟨L0, hL0K, hL0disj, hL0sub, hL0cov⟩ :=
    sliceStdSimplex_inK K (f (T' 0)) (f (T' 1)) (f (T' 2)) (f (T' 3))
      (hfK 0) (hfK 1) (hfK 2) (hfK 3) h01 h12 h23
  let lift (S : RTet) : RTet := fun i => tetAffine T' (S i)
  have haff_f : ∀ w : R3, f (tetAffine T' w) =
      f (T' 0) * (1 - w 0 - w 1 - w 2) + f (T' 1) * w 0 + f (T' 2) * w 1 + f (T' 3) * w 2 := by
    intro w
    have h2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    simp only [f, dot3, tetAffine_apply, Fin.sum_univ_three, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, h2]
    ring
  have hlift_set : ∀ S : RTet, tetSet (lift S) = tetAffine T' '' tetSet S := by
    intro S
    let aff : R3 →ᵃ[ℝ] R3 :=
      { toFun := tetAffine T'
        linear := Matrix.toLin' (tetEdgeMat T')
        map_vadd' := fun p v => by
          ext j
          simp only [vadd_eq_add, Pi.add_apply, tetAffine, Matrix.toLin'_apply, Matrix.mulVec_add]
          ring }
    have h1 : tetAffine T' '' convexHull ℝ (Set.range S) = convexHull ℝ (tetAffine T' '' Set.range S) :=
      aff.image_convexHull (Set.range S)
    rw [tetSet, tetSet, h1, ← Set.range_comp]
    rfl
  have hlift_det : ∀ S : RTet, tetDet (lift S) = tetDet T' * tetDet S := by
    intro S
    rw [← det_tetEdgeMat, ← det_tetEdgeMat, ← det_tetEdgeMat, ← Matrix.det_mul]
    congr 1
    ext j i
    simp only [tetEdgeMat, Matrix.of_apply, Matrix.mul_apply, lift, tetAffine_apply]
    have : (T' 0 j + ∑ k : Fin 3, (T' k.succ j - T' 0 j) * S i.succ k) -
        (T' 0 j + ∑ k : Fin 3, (T' k.succ j - T' 0 j) * S 0 k) =
        ∑ k : Fin 3, (T' k.succ j - T' 0 j) * (S i.succ k - S 0 k) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    exact this
  refine ⟨L0.map lift, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [List.mem_map] at hS
    rcases hS with ⟨S0, hS0, rfl⟩
    obtain ⟨hS0K, hS0det⟩ := hL0K S0 hS0
    refine ⟨fun i j => ?_, by rw [hlift_det]; exact mul_ne_zero hT'det hS0det⟩
    dsimp only [lift]
    rw [tetAffine_apply]
    exact K.add_mem (hT'K 0 j)
      (K.sum_mem fun k _ => K.mul_mem (K.sub_mem (hT'K k.succ j) (hT'K 0 j)) (hS0K i k))
  · rw [List.pairwise_map]
    refine hL0disj.imp fun {S1 S2} h12 => ?_
    rw [hlift_set, hlift_set]
    have h1 : tetAffine T' '' tetSet S1 = tetHomeo T' hT'det '' tetSet S1 := rfl
    have h2 : tetAffine T' '' tetSet S2 = tetHomeo T' hT'det '' tetSet S2 := rfl
    rw [h1, h2, ← (tetHomeo T' hT'det).image_interior, ← (tetHomeo T' hT'det).image_interior]
    exact Set.disjoint_image_of_injective (tetHomeo T' hT'det).injective h12
  · intro S hS
    rw [List.mem_map] at hS
    rcases hS with ⟨S0, hS0, rfl⟩
    rw [hlift_set, ← hT'set]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hwStd, hwg⟩ := hL0sub S0 hS0 hw
    refine ⟨by rw [tetSet_eq_image_stdSimplex3]; exact ⟨w, hwStd, rfl⟩, ?_⟩
    have := haff_f w
    dsimp only [f] at this
    change dot3 a (tetAffine T' w) ≤ b
    linarith
  · intro x ⟨hxT, hxf⟩
    rw [← hT'set, tetSet_eq_image_stdSimplex3] at hxT
    obtain ⟨w, hwStd, rfl⟩ := hxT
    have hwg : f (T' 0) * (1 - w 0 - w 1 - w 2) + f (T' 1) * w 0 + f (T' 2) * w 1 + f (T' 3) * w 2 < 0 := by
      rw [← haff_f w]; dsimp only [f]; change dot3 a (tetAffine T' w) < b at hxf; linarith
    have hmem := hL0cov ⟨hwStd, hwg⟩
    simp only [Set.mem_iUnion] at hmem ⊢
    obtain ⟨S0, hS0, hwS0⟩ := hmem
    exact ⟨lift S0, List.mem_map_of_mem hS0, by rw [hlift_set]; exact ⟨w, hwS0, rfl⟩⟩

private lemma sliceList_inK (K : Subfield ℝ) (L : List RTet)
    (hLK : ∀ S ∈ L, tetInK K S ∧ tetDet S ≠ 0)
    (hLdisj : L.Pairwise fun S1 S2 => Disjoint (interior (tetSet S1)) (interior (tetSet S2)))
    (a : R3) (b : ℝ) (haK : vecInK K a) (hbK : b ∈ K) :
    ∃ L' : List RTet,
      (∀ S ∈ L', tetInK K S ∧ tetDet S ≠ 0) ∧
      (L'.Pairwise fun S1 S2 => Disjoint (interior (tetSet S1)) (interior (tetSet S2))) ∧
      (∀ S ∈ L', ∃ T ∈ L, tetSet S ⊆ tetSet T ∩ {x : R3 | dot3 a x ≤ b}) ∧
      ((⋃ T ∈ L, tetSet T) ∩ {x : R3 | dot3 a x < b} ⊆ ⋃ S ∈ L', tetSet S) := by
  induction L with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp⟩
  | cons T ts ih =>
    have hTK := hLK T List.mem_cons_self
    have htsK : ∀ S ∈ ts, tetInK K S ∧ tetDet S ≠ 0 := fun S hS => hLK S (List.mem_cons_of_mem T hS)
    rcases List.pairwise_cons.mp hLdisj with ⟨hTdisj, htsDisj⟩
    obtain ⟨L1, hL1K, hL1disj, hL1sub, hL1cov⟩ := sliceTet_inK K T hTK.1 hTK.2 a b haK hbK
    obtain ⟨L2, hL2K, hL2disj, hL2sub, hL2cov⟩ := ih htsK htsDisj
    refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
    · intro S hS
      rcases List.mem_append.mp hS with h1 | h2
      · exact hL1K S h1
      · exact hL2K S h2
    · rw [List.pairwise_append]
      refine ⟨hL1disj, hL2disj, fun S1 hS1 S2 hS2 => ?_⟩
      obtain ⟨T2, hT2, hS2sub⟩ := hL2sub S2 hS2
      have h1 : interior (tetSet S1) ⊆ interior (tetSet T) :=
        interior_mono (fun x hx => (hL1sub S1 hS1 hx).1)
      have h2 : interior (tetSet S2) ⊆ interior (tetSet T2) :=
        interior_mono (fun x hx => (hS2sub hx).1)
      exact (hTdisj T2 hT2).mono h1 h2
    · intro S hS
      rcases List.mem_append.mp hS with h1 | h2
      · exact ⟨T, List.mem_cons_self, hL1sub S h1⟩
      · obtain ⟨T2, hT2, hsub⟩ := hL2sub S h2
        exact ⟨T2, List.mem_cons_of_mem T hT2, hsub⟩
    · intro x ⟨hxU, hxf⟩
      simp only [Set.mem_iUnion, List.mem_cons] at hxU
      rcases hxU with ⟨U, rfl | hU, hxU⟩
      · have h1 := hL1cov ⟨hxU, hxf⟩
        simp only [Set.mem_iUnion] at h1 ⊢
        obtain ⟨S, hS, hxS⟩ := h1
        exact ⟨S, List.mem_append_left L2 hS, hxS⟩
      · have h2 := hL2cov ⟨Set.mem_biUnion hU hxU, hxf⟩
        simp only [Set.mem_iUnion] at h2 ⊢
        obtain ⟨S, hS, hxS⟩ := h2
        exact ⟨S, List.mem_append_right L1 hS, hxS⟩

private lemma intersectTet_inK (K : Subfield ℝ) (A B : RTet)
    (hAK : tetInK K A) (hAdet : tetDet A ≠ 0)
    (hBK : tetInK K B) (hBdet : tetDet B ≠ 0) :
    ∃ L : List RTet,
      (∀ S ∈ L, tetInK K S ∧ tetDet S ≠ 0) ∧
      (L.Pairwise fun S1 S2 => Disjoint (interior (tetSet S1)) (interior (tetSet S2))) ∧
      (∀ S ∈ L, tetSet S ⊆ tetSet A ∧ tetSet S ⊆ tetSet B) ∧
      (tetSet A ∩ interior (tetSet B) ⊆ ⋃ S ∈ L, tetSet S) := by
  obtain ⟨a, b, habK, hbary⟩ := tet_halfspaces_inK K B hBK hBdet
  obtain ⟨L0, hL0K, hL0d, hL0s, hL0c⟩ :=
    sliceTet_inK K A hAK hAdet (a 0) (b 0) (habK 0).1 (habK 0).2
  obtain ⟨L1, hL1K, hL1d, hL1s, hL1c⟩ :=
    sliceList_inK K L0 hL0K hL0d (a 1) (b 1) (habK 1).1 (habK 1).2
  obtain ⟨L2, hL2K, hL2d, hL2s, hL2c⟩ :=
    sliceList_inK K L1 hL1K hL1d (a 2) (b 2) (habK 2).1 (habK 2).2
  obtain ⟨L3, hL3K, hL3d, hL3s, hL3c⟩ :=
    sliceList_inK K L2 hL2K hL2d (a 3) (b 3) (habK 3).1 (habK 3).2
  refine ⟨L3, hL3K, hL3d, ?_, ?_⟩
  · intro S hS
    obtain ⟨S2, hS2, hs3⟩ := hL3s S hS
    obtain ⟨S1, hS1, hs2⟩ := hL2s S2 hS2
    obtain ⟨S0, hS0, hs1⟩ := hL1s S1 hS1
    have hs0 := hL0s S0 hS0
    refine ⟨fun x hx => (hs0 (hs1 (hs2 (hs3 hx).1).1).1).1, fun x hx => ?_⟩
    rw [mem_tetSet_iff_bary B hBdet]
    intro s
    rw [hbary x s]
    fin_cases s
    · have := (hs0 (hs1 (hs2 (hs3 hx).1).1).1).2; change dot3 (a 0) x ≤ b 0 at this; change 0 ≤ b 0 - dot3 (a 0) x; linarith
    · have := (hs1 (hs2 (hs3 hx).1).1).2; change dot3 (a 1) x ≤ b 1 at this; change 0 ≤ b 1 - dot3 (a 1) x; linarith
    · have := (hs2 (hs3 hx).1).2; change dot3 (a 2) x ≤ b 2 at this; change 0 ≤ b 2 - dot3 (a 2) x; linarith
    · have := (hs3 hx).2; change dot3 (a 3) x ≤ b 3 at this; change 0 ≤ b 3 - dot3 (a 3) x; linarith
  · intro x ⟨hxA, hxB⟩
    have hlt : ∀ s : Fin 4, dot3 (a s) x < b s := fun s => by
      have := (mem_interior_tetSet_iff_bary B hBdet x).mp hxB s
      rw [hbary x s] at this; linarith
    have h0 : x ∈ ⋃ S ∈ L0, tetSet S := hL0c ⟨hxA, hlt 0⟩
    have h1 : x ∈ ⋃ S ∈ L1, tetSet S := hL1c ⟨h0, hlt 1⟩
    have h2 : x ∈ ⋃ S ∈ L2, tetSet S := hL2c ⟨h1, hlt 2⟩
    exact hL3c ⟨h2, hlt 3⟩

private lemma intersectTetList_inK (K : Subfield ℝ) (A : RTet)
    (hAK : tetInK K A) (hAdet : tetDet A ≠ 0) (Bs : List RTet)
    (hBK : ∀ B ∈ Bs, tetInK K B ∧ tetDet B ≠ 0)
    (hBd : Bs.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2))) :
    ∃ Ls : List RTet,
      (∀ C ∈ Ls, tetInK K C ∧ tetDet C ≠ 0) ∧
      (Ls.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2))) ∧
      (∀ C ∈ Ls, tetSet C ⊆ tetSet A) ∧
      (∀ C ∈ Ls, ∃ B ∈ Bs, tetSet C ⊆ tetSet B) ∧
      (tetSet A ∩ (⋃ B ∈ Bs, interior (tetSet B)) ⊆ ⋃ C ∈ Ls, tetSet C) := by
  induction Bs with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp, by simp⟩
  | cons B bs ih =>
    rcases List.pairwise_cons.mp hBd with ⟨hBdisj, hbsDisj⟩
    have hBK1 := hBK B List.mem_cons_self
    have hbsK : ∀ B' ∈ bs, tetInK K B' ∧ tetDet B' ≠ 0 := fun B' h => hBK B' (List.mem_cons_of_mem B h)
    obtain ⟨L1, hL1K, hL1d, hL1sub, hL1cov⟩ := intersectTet_inK K A B hAK hAdet hBK1.1 hBK1.2
    obtain ⟨L2, hL2K, hL2d, hL2A, hL2B, hL2cov⟩ := ih hbsK hbsDisj
    refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_, ?_⟩
    · intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · exact hL1K C h1
      · exact hL2K C h2
    · rw [List.pairwise_append]
      refine ⟨hL1d, hL2d, fun C1 hC1 C2 hC2 => ?_⟩
      obtain ⟨B2, hB2, hC2B⟩ := hL2B C2 hC2
      exact (hBdisj B2 hB2).mono (interior_mono (hL1sub C1 hC1).2) (interior_mono hC2B)
    · intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · exact (hL1sub C h1).1
      · exact hL2A C h2
    · intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · exact ⟨B, List.mem_cons_self, (hL1sub C h1).2⟩
      · obtain ⟨B2, hB2, hsub⟩ := hL2B C h2
        exact ⟨B2, List.mem_cons_of_mem B hB2, hsub⟩
    · intro x ⟨hxA, hxB⟩
      simp only [Set.mem_iUnion, List.mem_cons] at hxB
      rcases hxB with ⟨B', rfl | hB', hxB'⟩
      · have h1 := hL1cov ⟨hxA, hxB'⟩
        simp only [Set.mem_iUnion] at h1 ⊢
        obtain ⟨C, hC, hxC⟩ := h1
        exact ⟨C, List.mem_append_left L2 hC, hxC⟩
      · have h2 := hL2cov ⟨hxA, Set.mem_biUnion hB' hxB'⟩
        simp only [Set.mem_iUnion] at h2 ⊢
        obtain ⟨C, hC, hxC⟩ := h2
        exact ⟨C, List.mem_append_right L1 hC, hxC⟩

private lemma intersectListList_inK (K : Subfield ℝ) (As Bs : List RTet)
    (hAK : ∀ A ∈ As, tetInK K A ∧ tetDet A ≠ 0)
    (hAd : As.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (hBK : ∀ B ∈ Bs, tetInK K B ∧ tetDet B ≠ 0)
    (hBd : Bs.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2))) :
    ∃ Cs : List RTet,
      (∀ C ∈ Cs, tetInK K C ∧ tetDet C ≠ 0) ∧
      (Cs.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2))) ∧
      (∀ C ∈ Cs, ∃ A ∈ As, tetSet C ⊆ tetSet A) ∧
      (∀ C ∈ Cs, ∃ B ∈ Bs, tetSet C ⊆ tetSet B) ∧
      ((⋃ A ∈ As, tetSet A) ∩ (⋃ B ∈ Bs, interior (tetSet B)) ⊆ ⋃ C ∈ Cs, tetSet C) := by
  induction As with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp, by simp⟩
  | cons A as ih =>
    rcases List.pairwise_cons.mp hAd with ⟨hAdisj, hasDisj⟩
    have hAK1 := hAK A List.mem_cons_self
    have hasK : ∀ A' ∈ as, tetInK K A' ∧ tetDet A' ≠ 0 := fun A' h => hAK A' (List.mem_cons_of_mem A h)
    obtain ⟨L1, hL1K, hL1d, hL1A, hL1B, hL1cov⟩ := intersectTetList_inK K A hAK1.1 hAK1.2 Bs hBK hBd
    obtain ⟨L2, hL2K, hL2d, hL2A, hL2B, hL2cov⟩ := ih hasK hasDisj
    refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_, ?_⟩
    · intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · exact hL1K C h1
      · exact hL2K C h2
    · rw [List.pairwise_append]
      refine ⟨hL1d, hL2d, fun C1 hC1 C2 hC2 => ?_⟩
      obtain ⟨A2, hA2, hC2A⟩ := hL2A C2 hC2
      exact (hAdisj A2 hA2).mono (interior_mono (hL1A C1 hC1)) (interior_mono hC2A)
    · intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · exact ⟨A, List.mem_cons_self, hL1A C h1⟩
      · obtain ⟨A2, hA2, hsub⟩ := hL2A C h2
        exact ⟨A2, List.mem_cons_of_mem A hA2, hsub⟩
    · intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · exact hL1B C h1
      · exact hL2B C h2
    · intro x ⟨hxA, hxB⟩
      simp only [Set.mem_iUnion, List.mem_cons] at hxA
      rcases hxA with ⟨A', rfl | hA', hxA'⟩
      · have h1 := hL1cov ⟨hxA', hxB⟩
        simp only [Set.mem_iUnion] at h1 ⊢
        obtain ⟨C, hC, hxC⟩ := h1
        exact ⟨C, List.mem_append_left L2 hC, hxC⟩
      · have h2 := hL2cov ⟨Set.mem_biUnion hA' hxA', hxB⟩
        simp only [Set.mem_iUnion] at h2 ⊢
        obtain ⟨C, hC, hxC⟩ := h2
        exact ⟨C, List.mem_append_right L1 hC, hxC⟩

private lemma common_refinement_inK (K : Subfield ℝ) (As Bs : List RTet)
    (hAK : ∀ A ∈ As, tetInK K A ∧ tetDet A ≠ 0)
    (hAd : As.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (hBK : ∀ B ∈ Bs, tetInK K B ∧ tetDet B ≠ 0)
    (hBd : Bs.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (hun : (⋃ A ∈ As, tetSet A) = (⋃ B ∈ Bs, tetSet B)) :
    ∃ Cs : List RTet,
      (∀ C ∈ Cs, tetInK K C ∧ tetDet C ≠ 0) ∧
      (Cs.Pairwise fun t1 t2 => Disjoint (interior (tetSet t1)) (interior (tetSet t2))) ∧
      (∀ C ∈ Cs, ∃ A ∈ As, tetSet C ⊆ tetSet A) ∧
      (∀ C ∈ Cs, ∃ B ∈ Bs, tetSet C ⊆ tetSet B) ∧
      (Cs.map fun C => |tetDet C|).sum = (As.map fun A => |tetDet A|).sum ∧
      (Cs.map fun C => |tetDet C|).sum = (Bs.map fun B => |tetDet B|).sum := by
  obtain ⟨Cs, hCK, hCd, hCA, hCB, hcov⟩ := intersectListList_inK K As Bs hAK hAd hBK hBd
  have hsubB : (⋃ C ∈ Cs, tetSet C) ⊆ (⋃ B ∈ Bs, tetSet B) := by
    intro x hx; simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨C, hC, hxC⟩ := hx
    obtain ⟨B, hB, hsub⟩ := hCB C hC
    exact ⟨B, hB, hsub hxC⟩
  have hsupIntB : (⋃ B ∈ Bs, interior (tetSet B)) ⊆ (⋃ C ∈ Cs, tetSet C) := by
    intro x hx
    have hxB : x ∈ ⋃ B ∈ Bs, tetSet B := by
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨B, hB, hxB⟩ := hx
      exact ⟨B, hB, interior_subset hxB⟩
    rw [← hun] at hxB
    exact hcov ⟨hxB, hx⟩
  have hvolIntB : MeasureTheory.volume (⋃ B ∈ Bs, interior (tetSet B)) =
      ENNReal.ofReal (Bs.map fun B => |tetDet B|).sum * MeasureTheory.volume stdSimplex3 := by
    have hunI : (⋃ B ∈ Bs, interior (tetSet B)) =
        ⋃ i ∈ (Finset.univ : Finset (Fin Bs.length)), interior (tetSet Bs[i]) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨B, hB, hx⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB; exact ⟨⟨i, hi⟩, hx⟩
      · rintro ⟨i, hx⟩; exact ⟨Bs[i], List.getElem_mem _, hx⟩
    have hpd : ((Finset.univ : Finset (Fin Bs.length)) : Set (Fin Bs.length)).PairwiseDisjoint
        (fun i => interior (tetSet Bs[i])) := by
      intro i _ j _ hij
      have hpw := List.pairwise_iff_getElem.mp hBd
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hpw i.1 j.1 i.2 j.2 hlt
      · exact (hpw j.1 i.1 j.2 i.2 hgt).symm
    rw [hunI, MeasureTheory.measure_biUnion_finset hpd (fun _ _ => isOpen_interior.measurableSet)]
    calc ∑ i : Fin Bs.length, MeasureTheory.volume (interior (tetSet Bs[i]))
        = ∑ i : Fin Bs.length, ENNReal.ofReal |tetDet Bs[i]| * MeasureTheory.volume stdSimplex3 :=
          Finset.sum_congr rfl fun i _ => volume_interior_tetSet Bs[i] (hBK _ (List.getElem_mem _)).2
      _ = (∑ i : Fin Bs.length, ENNReal.ofReal |tetDet Bs[i]|) * MeasureTheory.volume stdSimplex3 :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (Bs.map fun B => |tetDet B|).sum * MeasureTheory.volume stdSimplex3 := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), list_sum_map_eq_fin]
  have hvolC := volume_biUnion_tetSet Cs (fun C hC => (hCK C hC).2) hCd
  have hvolB := volume_biUnion_tetSet Bs (fun B hB => (hBK B hB).2) hBd
  have hvolA := volume_biUnion_tetSet As (fun A hA => (hAK A hA).2) hAd
  have hvolCB : MeasureTheory.volume (⋃ C ∈ Cs, tetSet C) =
      MeasureTheory.volume (⋃ B ∈ Bs, tetSet B) :=
    le_antisymm (MeasureTheory.measure_mono hsubB)
      (by rw [hvolB, ← hvolIntB]; exact MeasureTheory.measure_mono hsupIntB)
  have hvolAB : MeasureTheory.volume (⋃ A ∈ As, tetSet A) =
      MeasureTheory.volume (⋃ B ∈ Bs, tetSet B) := by rw [hun]
  have hcpos : MeasureTheory.volume stdSimplex3 ≠ 0 := by
    rw [← volume_openSimplex3_eq]; exact volume_openSimplex3_pos.ne'
  have hctop : MeasureTheory.volume stdSimplex3 ≠ ⊤ := volume_stdSimplex3_lt_top.ne
  have hcancel : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal x * MeasureTheory.volume stdSimplex3 =
        ENNReal.ofReal y * MeasureTheory.volume stdSimplex3 → x = y := by
    intro x y hx hy heq
    have hof : ENNReal.ofReal x = ENNReal.ofReal y :=
      (ENNReal.mul_left_inj hcpos hctop).mp heq
    exact (ENNReal.ofReal_eq_ofReal_iff hx hy).mp hof
  have hsum_nonneg : ∀ L : List RTet, 0 ≤ (L.map fun T => |tetDet T|).sum := fun L =>
    List.sum_nonneg (by intro r hr; rw [List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hCBsum : (Cs.map fun C => |tetDet C|).sum = (Bs.map fun B => |tetDet B|).sum :=
    hcancel _ _ (hsum_nonneg Cs) (hsum_nonneg Bs) (by rw [← hvolC, ← hvolB, hvolCB])
  have hABsum : (As.map fun A => |tetDet A|).sum = (Bs.map fun B => |tetDet B|).sum :=
    hcancel _ _ (hsum_nonneg As) (hsum_nonneg Bs) (by rw [← hvolA, ← hvolB, hvolAB])
  exact ⟨Cs, hCK, hCd, hCA, hCB, hCBsum.trans hABsum.symm, hCBsum⟩


/-! ### Section 5C: Completeness assembly (`checkCert_complete`) and `OMA.solution` -/

private lemma evalQ_mem_subfield (K : Subfield ℝ) (q : QEnc) : evalQ q ∈ K := by
  unfold evalQ
  have hnat : (q.2 : ℝ) ∈ K := by simp
  exact K.div_mem (K.intCast_mem q.1) (K.add_mem hnat K.one_mem)

private lemma evalQTet_inK (K : Subfield ℝ) (t : QTet) : tetInK K (evalQTet t) :=
  fun i j => evalQ_mem_subfield K (t i j)

private lemma applyIso_tet_inK (K : Subfield ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (t : RTet)
    (hR : ∀ i j, R i j ∈ K) (hb : vecInK K b) (ht : tetInK K t) :
    tetInK K (fun i => applyIso R b (t i)) := by
  intro i j
  unfold applyIso
  exact K.add_mem (K.sum_mem fun k _ => K.mul_mem (hR j k) (ht i k)) (hb j)

private lemma tetDet_applyIso (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (t : RTet)
    (hO : IsOrthogonal R) (hd : tetDet t ≠ 0) :
    tetDet (fun i => applyIso R b (t i)) ≠ 0 := by
  have hRdet : R.det ≠ 0 := by
    intro h0
    have h1 : (R.transpose * R).det = 1 := by rw [hO, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hM : (Matrix.of fun i j : Fin 3 => applyIso R b (t i.succ) j - applyIso R b (t 0) j) =
      (Matrix.of fun i j : Fin 3 => t i.succ j - t 0 j) * R.transpose := by
    ext i j
    simp only [Matrix.of_apply, applyIso, Matrix.mul_apply, Matrix.transpose_apply]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  unfold tetDet
  rw [hM, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hd hRdet

private lemma liftVecK (K : Subfield ℝ) (α : ℝ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (v : R3) (hv : vecInK K v) :
    ∃ vp : PVec3, evalPVec3 vp α = v := by
  obtain ⟨gx, hgx⟩ := hrep (v 0) (hv 0)
  obtain ⟨gy, hgy⟩ := hrep (v 1) (hv 1)
  obtain ⟨gz, hgz⟩ := hrep (v 2) (hv 2)
  refine ⟨⟨gx, gy, gz⟩, ?_⟩
  ext j; fin_cases j <;> simp [evalPVec3, pVec3At, hgx, hgy, hgz]

private lemma liftTetK (K : Subfield ℝ) (α : ℝ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (t : RTet) (ht : tetInK K t) :
    ∃ tp : PTet, evalPTet tp α = t := by
  obtain ⟨v0, hv0⟩ := liftVecK K α hrep (t 0) (ht 0)
  obtain ⟨v1, hv1⟩ := liftVecK K α hrep (t 1) (ht 1)
  obtain ⟨v2, hv2⟩ := liftVecK K α hrep (t 2) (ht 2)
  obtain ⟨v3, hv3⟩ := liftVecK K α hrep (t 3) (ht 3)
  refine ⟨⟨v0, v1, v2, v3⟩, ?_⟩
  ext i j; fin_cases i <;> simp [evalPTet, pTetAt, hv0, hv1, hv2, hv3]

private lemma liftMatK (K : Subfield ℝ) (α : ℝ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : ∀ i j, R i j ∈ K) :
    ∃ Rp : PMat3, evalPMat3 Rp α = R := by
  obtain ⟨r0, hr0⟩ := liftVecK K α hrep (fun j => R 0 j) (fun j => hR 0 j)
  obtain ⟨r1, hr1⟩ := liftVecK K α hrep (fun j => R 1 j) (fun j => hR 1 j)
  obtain ⟨r2, hr2⟩ := liftVecK K α hrep (fun j => R 2 j) (fun j => hR 2 j)
  refine ⟨⟨r0, r1, r2⟩, ?_⟩
  ext i j
  fin_cases i
  · simpa [evalPMat3, pMat3At, evalPVec3] using congrFun hr0 j
  · simpa [evalPMat3, pMat3At, evalPVec3] using congrFun hr1 j
  · simpa [evalPMat3, pMat3At, evalPVec3] using congrFun hr2 j

private lemma liftTetListK (K : Subfield ℝ) (α : ℝ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (ts : List RTet) (hts : ∀ t ∈ ts, tetInK K t) :
    ∃ tps : List PTet, tps.map (fun tp => evalPTet tp α) = ts := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t rest ih =>
    obtain ⟨tp, htp⟩ := liftTetK K α hrep t (hts t List.mem_cons_self)
    obtain ⟨tps, htps⟩ := ih fun s hs => hts s (List.mem_cons_of_mem t hs)
    exact ⟨tp :: tps, by simp [htp, htps]⟩

private lemma mkAlgNonnegWit (α : ℝ) (M_int : List ℤ)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (g : QPoly) (hge : 0 ≤ qpEval g α) :
    ∃ (wit : AlgNonnegWit) (pos : List QPoly),
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ lo hi : QEnc, (∀ p ∈ pos, algPosB lo hi p = true) →
        algNonnegB (zToQPoly M_int) lo hi g wit = true) := by
  by_cases h0 : qpEval g α = 0
  · obtain ⟨q, hq⟩ := hzero g h0
    exact ⟨some q, [], fun _ h => absurd h List.not_mem_nil, fun _ _ _ => hq⟩
  · have hpos : 0 < qpEval g α := lt_of_le_of_ne hge (Ne.symm h0)
    refine ⟨none, [g], ?_, fun lo hi hok => ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hpos
    · exact hok g (List.mem_singleton_self g)

private lemma mkAlgNeZeroPos (α : ℝ) (g : QPoly) (hne : qpEval g α ≠ 0) :
    ∃ p : QPoly, 0 < qpEval p α ∧
      (∀ lo hi : QEnc, algPosB lo hi p = true → algNeZeroB lo hi g = true) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨qpNeg g, by rw [qpEval_qpNeg]; linarith, fun lo hi h => by simp [algNeZeroB, h]⟩
  · exact ⟨g, hgt, fun lo hi h => by simp [algNeZeroB, h]⟩

private lemma mkSumAbsDetPos (α : ℝ) (ts : List PTet)
    (hdet : ∀ t ∈ ts, tetDet (evalPTet t α) ≠ 0) :
    ∃ (sumPoly : QPoly) (pos : List QPoly),
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      qpEval sumPoly α = (ts.map fun t => |tetDet (evalPTet t α)|).sum ∧
      (∀ lo hi : QEnc, evalQ lo < α → α < evalQ hi →
        (∀ p ∈ pos, algPosB lo hi p = true) →
        ts.all (fun t => algNeZeroB lo hi (pTetDet t)) = true ∧
        pSumAbsDet lo hi ts = sumPoly) := by
  induction ts with
  | nil =>
    exact ⟨[], [], fun _ h => absurd h List.not_mem_nil, by simp [qpEval],
      fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  | cons t rest ih =>
    have ht : qpEval (pTetDet t) α ≠ 0 := by
      rw [qpEval_pTetDet]; exact hdet t List.mem_cons_self
    obtain ⟨sumR, posR, hposR, hsumR, hokR⟩ := ih fun s hs => hdet s (List.mem_cons_of_mem t hs)
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · refine ⟨qpAdd (qpNeg (pTetDet t)) sumR, qpNeg (pTetDet t) :: posR, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpR
        · rw [qpEval_qpNeg]; linarith
        · exact hposR p hpR
      · simp only [List.map_cons, List.sum_cons, qpEval_qpAdd, qpEval_qpNeg, hsumR, qpEval_pTetDet]
        rw [qpEval_pTetDet] at hlt
        rw [abs_of_neg hlt]
      · intro lo hi hlo hhi hok
        have hneg : algPosB lo hi (qpNeg (pTetDet t)) = true := hok _ List.mem_cons_self
        have hnotpos : algPosB lo hi (pTetDet t) = false := by
          cases h : algPosB lo hi (pTetDet t) with
          | false => rfl
          | true =>
            have hp := algPosB_sound h ⟨hlo.le, hhi.le⟩
            linarith
        have hneT : algNeZeroB lo hi (pTetDet t) = true := by simp [algNeZeroB, hneg]
        have hsign : algAbsSign lo hi (pTetDet t) = qpNeg (pTetDet t) := by
          simp [algAbsSign, hnotpos]
        obtain ⟨hallR, hsumEqR⟩ := hokR lo hi hlo hhi fun p hp => hok p (List.mem_cons_of_mem _ hp)
        refine ⟨by simp [hneT, hallR], ?_⟩
        simp only [pSumAbsDet, List.foldr_cons, hsign]
        change qpAdd (qpNeg (pTetDet t)) (pSumAbsDet lo hi rest) = qpAdd (qpNeg (pTetDet t)) sumR
        rw [hsumEqR]
    · refine ⟨qpAdd (pTetDet t) sumR, pTetDet t :: posR, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpR
        · exact hgt
        · exact hposR p hpR
      · simp only [List.map_cons, List.sum_cons, qpEval_qpAdd, hsumR, qpEval_pTetDet]
        rw [qpEval_pTetDet] at hgt
        rw [abs_of_pos hgt]
      · intro lo hi hlo hhi hok
        have hposT : algPosB lo hi (pTetDet t) = true := hok _ List.mem_cons_self
        have hneT : algNeZeroB lo hi (pTetDet t) = true := by simp [algNeZeroB, hposT]
        have hsign : algAbsSign lo hi (pTetDet t) = pTetDet t := by
          simp [algAbsSign, hposT]
        obtain ⟨hallR, hsumEqR⟩ := hokR lo hi hlo hhi fun p hp => hok p (List.mem_cons_of_mem _ hp)
        refine ⟨by simp [hneT, hallR], ?_⟩
        simp only [pSumAbsDet, List.foldr_cons, hsign]
        change qpAdd (pTetDet t) (pSumAbsDet lo hi rest) = qpAdd (pTetDet t) sumR
        rw [hsumEqR]

private lemma mkSepWit (K : Subfield ℝ) (α : ℝ) (M_int : List ℤ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (t1 t2 : PTet)
    (ht1 : tetInK K (evalPTet t1 α)) (ht2 : tetInK K (evalPTet t2 α))
    (hd1 : tetDet (evalPTet t1 α) ≠ 0) (hd2 : tetDet (evalPTet t2 α) ≠ 0)
    (hdisj : Disjoint (interior (tetSet (evalPTet t1 α))) (interior (tetSet (evalPTet t2 α)))) :
    ∃ (w : SepWit) (pos : List QPoly),
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ lo hi : QEnc, (∀ p ∈ pos, algPosB lo hi p = true) →
        checkSep (zToQPoly M_int, lo, hi) t1 t2 w = true) := by
  obtain ⟨nR, cR, hnK, hcK, hnne, hle1, hge2⟩ :=
    exists_sep_plane_inK K (evalPTet t1 α) (evalPTet t2 α) ht1 ht2 hd1 hd2 hdisj
  obtain ⟨nP, hnP⟩ := liftVecK K α hrep nR hnK
  obtain ⟨cP, hcP⟩ := hrep cR hcK
  have hneCoord : ∃ p0 : QPoly, 0 < qpEval p0 α ∧
      ∀ lo hi : QEnc, algPosB lo hi p0 = true →
        (algNeZeroB lo hi nP.x || algNeZeroB lo hi nP.y || algNeZeroB lo hi nP.z) = true := by
    have hj : ∃ j : Fin 3, nR j ≠ 0 := by
      by_contra h; push Not at h; exact hnne (funext h)
    obtain ⟨j, hjne⟩ := hj
    have hcoord : qpEval (pVec3At nP j) α ≠ 0 := by
      have := congrFun hnP j
      dsimp only [evalPVec3] at this
      rwa [this]
    fin_cases j
    · obtain ⟨p0, hp0, hok0⟩ := mkAlgNeZeroPos α nP.x hcoord
      exact ⟨p0, hp0, fun lo hi h => by simp [hok0 lo hi h]⟩
    · obtain ⟨p0, hp0, hok0⟩ := mkAlgNeZeroPos α nP.y hcoord
      exact ⟨p0, hp0, fun lo hi h => by simp [hok0 lo hi h]⟩
    · obtain ⟨p0, hp0, hok0⟩ := mkAlgNeZeroPos α nP.z hcoord
      exact ⟨p0, hp0, fun lo hi h => by simp [hok0 lo hi h]⟩
  obtain ⟨p0, hp0, hok0⟩ := hneCoord
  have h1ge : ∀ i : Fin 4, 0 ≤ qpEval (qpSub cP (pVec3Dot nP (pTetAt t1 i))) α := by
    intro i
    rw [qpEval_qpSub, hcP, qpEval_pVec3Dot, hnP]
    exact sub_nonneg.mpr (hle1 i)
  have h2ge : ∀ i : Fin 4, 0 ≤ qpEval (qpSub (pVec3Dot nP (pTetAt t2 i)) cP) α := by
    intro i
    rw [qpEval_qpSub, hcP, qpEval_pVec3Dot, hnP]
    exact sub_nonneg.mpr (hge2 i)
  obtain ⟨w10, pos10, hpos10, hok10⟩ := mkAlgNonnegWit α M_int hzero _ (h1ge 0)
  obtain ⟨w11, pos11, hpos11, hok11⟩ := mkAlgNonnegWit α M_int hzero _ (h1ge 1)
  obtain ⟨w12, pos12, hpos12, hok12⟩ := mkAlgNonnegWit α M_int hzero _ (h1ge 2)
  obtain ⟨w13, pos13, hpos13, hok13⟩ := mkAlgNonnegWit α M_int hzero _ (h1ge 3)
  obtain ⟨w20, pos20, hpos20, hok20⟩ := mkAlgNonnegWit α M_int hzero _ (h2ge 0)
  obtain ⟨w21, pos21, hpos21, hok21⟩ := mkAlgNonnegWit α M_int hzero _ (h2ge 1)
  obtain ⟨w22, pos22, hpos22, hok22⟩ := mkAlgNonnegWit α M_int hzero _ (h2ge 2)
  obtain ⟨w23, pos23, hpos23, hok23⟩ := mkAlgNonnegWit α M_int hzero _ (h2ge 3)
  let pos := p0 :: (pos10 ++ pos11 ++ pos12 ++ pos13 ++ pos20 ++ pos21 ++ pos22 ++ pos23)
  refine ⟨⟨nP, cP, w10, w11, w12, w13, w20, w21, w22, w23⟩, pos, ?_, ?_⟩
  · intro p hp
    simp only [pos, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact hp0
    · exact hpos10 p h
    · exact hpos11 p h
    · exact hpos12 p h
    · exact hpos13 p h
    · exact hpos20 p h
    · exact hpos21 p h
    · exact hpos22 p h
    · exact hpos23 p h
  · intro lo hi hok
    unfold checkSep
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hok0 lo hi (hok _ (by simp [pos])),
      hok10 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok11 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok12 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok13 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok20 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok21 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok22 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok23 lo hi fun p hp => hok p (by simp [pos, hp])⟩

private lemma mkPairwiseSepWit (K : Subfield ℝ) (α : ℝ) (M_int : List ℤ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (ts : List PTet)
    (hK : ∀ t ∈ ts, tetInK K (evalPTet t α) ∧ tetDet (evalPTet t α) ≠ 0)
    (hdisj : (ts.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
      Disjoint (interior (tetSet t1)) (interior (tetSet t2))) :
    ∃ (ws : PairwiseSepWit) (pos : List QPoly),
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ lo hi : QEnc, (∀ p ∈ pos, algPosB lo hi p = true) →
        checkPairwiseSep (zToQPoly M_int, lo, hi) ts ws = true) := by
  have hcell : ∀ i j : Fin ts.length,
      ∃ (w : SepWit) (pos : List QPoly),
        (∀ p ∈ pos, 0 < qpEval p α) ∧
        (i.1 < j.1 → ∀ lo hi : QEnc, (∀ p ∈ pos, algPosB lo hi p = true) →
          checkSep (zToQPoly M_int, lo, hi) ts[i] ts[j] w = true) := by
    intro i j
    by_cases hij : i.1 < j.1
    · have hpw := List.pairwise_iff_getElem.mp hdisj
      have hdij : Disjoint (interior (tetSet (evalPTet ts[i] α)))
          (interior (tetSet (evalPTet ts[j] α))) := by
        simpa [List.getElem_map] using hpw i.1 j.1 (by simp) (by simp) hij
      have hiK := hK ts[i] (List.getElem_mem i.2)
      have hjK := hK ts[j] (List.getElem_mem j.2)
      obtain ⟨w, pos, hpos, hok⟩ := mkSepWit K α M_int hrep hzero ts[i] ts[j]
        hiK.1 hjK.1 hiK.2 hjK.2 hdij
      exact ⟨w, pos, hpos, fun _ => hok⟩
    · exact ⟨defaultSepWit, [], fun _ h => absurd h List.not_mem_nil, fun h => absurd h hij⟩
  choose wCell posCell hcellPos hcellOk using hcell
  let ws : PairwiseSepWit :=
    (List.finRange ts.length).map fun i => (List.finRange ts.length).map fun j => wCell i j
  let pos : List QPoly :=
    (List.finRange ts.length).flatMap fun i => (List.finRange ts.length).flatMap fun j => posCell i j
  refine ⟨ws, pos, ?_, ?_⟩
  · intro p hp
    simp only [pos, List.mem_flatMap] at hp
    obtain ⟨i, _, j, _, hpij⟩ := hp
    exact hcellPos i j p hpij
  · intro lo hi hok
    unfold checkPairwiseSep
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨by simp [ws], fun i hiIdx => ?_⟩
    have hrow : ws.getD i [] = (List.finRange ts.length).map fun j => wCell ⟨i, hiIdx⟩ j := by
      simp [ws, List.getD_eq_getElem?_getD, hiIdx]
    rw [hrow]
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases hij : i < j
    · right
      have hg1 : ts.getD i defaultPTet = ts[i] := by simp [List.getD_eq_getElem?_getD, hiIdx]
      have hg2 : ts.getD j defaultPTet = ts[j] := by simp [List.getD_eq_getElem?_getD, hj]
      have hgw : ((List.finRange ts.length).map fun j' => wCell ⟨i, hiIdx⟩ j').getD j defaultSepWit =
          wCell ⟨i, hiIdx⟩ ⟨j, hj⟩ := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hg1, hg2, hgw]
      refine hcellOk ⟨i, hiIdx⟩ ⟨j, hj⟩ hij lo hi fun p hp => hok p ?_
      simp only [pos, List.mem_flatMap]
      exact ⟨⟨i, hiIdx⟩, List.mem_finRange _, ⟨j, hj⟩, List.mem_finRange _, hp⟩
    · left; exact hij

private lemma mkBaryWit (K : Subfield ℝ) (α : ℝ) (M_int : List ℤ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (A : PTet) (v : PVec3)
    (hAK : tetInK K (evalPTet A α)) (hAd : tetDet (evalPTet A α) ≠ 0)
    (hvK : vecInK K (evalPVec3 v α)) (hvA : evalPVec3 v α ∈ tetSet (evalPTet A α)) :
    ∃ (w : BaryWit) (pos : List QPoly),
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ lo hi : QEnc, (∀ p ∈ pos, algPosB lo hi p = true) →
        checkBary (zToQPoly M_int, lo, hi) A v w = true) := by
  let b := tetBary (evalPTet A α) (evalPVec3 v α)
  have hbK : ∀ s : Fin 4, b s ∈ K := tetBary_inK K (evalPTet A α) hAK hAd (evalPVec3 v α) hvK
  have hbnn : ∀ s : Fin 4, 0 ≤ b s := (mem_tetSet_iff_bary (evalPTet A α) hAd (evalPVec3 v α)).mp hvA
  obtain ⟨l0, hl0⟩ := hrep (b 0) (hbK 0)
  obtain ⟨l1, hl1⟩ := hrep (b 1) (hbK 1)
  obtain ⟨l2, hl2⟩ := hrep (b 2) (hbK 2)
  obtain ⟨l3, hl3⟩ := hrep (b 3) (hbK 3)
  obtain ⟨wn0, pos0, hpos0, hok0⟩ := mkAlgNonnegWit α M_int hzero l0 (hl0.symm ▸ hbnn 0)
  obtain ⟨wn1, pos1, hpos1, hok1⟩ := mkAlgNonnegWit α M_int hzero l1 (hl1.symm ▸ hbnn 1)
  obtain ⟨wn2, pos2, hpos2, hok2⟩ := mkAlgNonnegWit α M_int hzero l2 (hl2.symm ▸ hbnn 2)
  obtain ⟨wn3, pos3, hpos3, hok3⟩ := mkAlgNonnegWit α M_int hzero l3 (hl3.symm ▸ hbnn 3)
  have hsum0 : qpEval (qpSub (qpAdd (qpAdd l0 l1) (qpAdd l2 l3)) (qpConst qOne)) α = 0 := by
    rw [qpEval_qpSub, qpEval_qpAdd, qpEval_qpAdd, qpEval_qpAdd, qpEval_qpConst, evalQ_qOne,
      hl0, hl1, hl2, hl3]
    have hs := tetBary_sum (evalPTet A α) (evalPVec3 v α)
    rw [Fin.sum_univ_four] at hs
    dsimp only [b]; linarith
  obtain ⟨wSum, hwSum⟩ := hzero _ hsum0
  have hcomb := tetBary_comb (evalPTet A α) hAd (evalPVec3 v α)
  have hcombJ : ∀ j : Fin 3,
      qpEval (qpSub (pLinComb4 l0 l1 l2 l3
        (pVec3At A.v0 j) (pVec3At A.v1 j) (pVec3At A.v2 j) (pVec3At A.v3 j)) (pVec3At v j)) α = 0 := by
    intro j
    have hj := congrFun hcomb j
    rw [Finset.sum_apply, Fin.sum_univ_four] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    rw [qpEval_qpSub, pLinComb4, qpEval_qpAdd, qpEval_qpAdd, qpEval_qpAdd,
      qpEval_qpMul, qpEval_qpMul, qpEval_qpMul, qpEval_qpMul, hl0, hl1, hl2, hl3]
    change b 0 * evalPTet A α 0 j + b 1 * evalPTet A α 1 j +
      (b 2 * evalPTet A α 2 j + b 3 * evalPTet A α 3 j) - evalPVec3 v α j = 0
    dsimp only [b]; linarith
  obtain ⟨wcx, hwcx⟩ := hzero _ (hcombJ 0)
  obtain ⟨wcy, hwcy⟩ := hzero _ (hcombJ 1)
  obtain ⟨wcz, hwcz⟩ := hzero _ (hcombJ 2)
  let pos := pos0 ++ pos1 ++ pos2 ++ pos3
  refine ⟨⟨l0, l1, l2, l3, wn0, wn1, wn2, wn3, wSum, ⟨wcx, wcy, wcz⟩⟩, pos, ?_, ?_⟩
  · intro p hp
    simp only [pos, List.mem_append] at hp
    rcases hp with ((h | h) | h) | h
    · exact hpos0 p h
    · exact hpos1 p h
    · exact hpos2 p h
    · exact hpos3 p h
  · intro lo hi hok
    unfold checkBary
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨hok0 lo hi fun p hp => hok p (by simp [pos, hp]),
      hok1 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok2 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok3 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hwSum⟩, hwcx⟩, hwcy⟩, hwcz⟩

private lemma mkSubTetWit (K : Subfield ℝ) (α : ℝ) (M_int : List ℤ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (As : List PTet) (C : PTet)
    (hAK : ∀ A ∈ As, tetInK K (evalPTet A α) ∧ tetDet (evalPTet A α) ≠ 0)
    (hCK : tetInK K (evalPTet C α))
    (hsub : ∃ A ∈ As.map (fun t => evalPTet t α), tetSet (evalPTet C α) ⊆ tetSet A) :
    ∃ (w : SubTetWit) (pos : List QPoly),
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ lo hi : QEnc, (∀ p ∈ pos, algPosB lo hi p = true) →
        checkSubTet (zToQPoly M_int, lo, hi) As C w = true) := by
  obtain ⟨A, hA, hCA⟩ := hsub
  rw [List.mem_map] at hA
  obtain ⟨Ap, hAp, rfl⟩ := hA
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hAp
  have hAi := hAK As[idx] (List.getElem_mem hidx)
  have hvMem : ∀ k : Fin 4, evalPVec3 (pTetAt C k) α ∈ tetSet (evalPTet As[idx] α) := fun k =>
    hCA (subset_convexHull ℝ (Set.range (evalPTet C α)) ⟨k, rfl⟩)
  obtain ⟨b0, pos0, hpos0, hok0⟩ := mkBaryWit K α M_int hrep hzero As[idx] C.v0 hAi.1 hAi.2 (hCK 0) (hvMem 0)
  obtain ⟨b1, pos1, hpos1, hok1⟩ := mkBaryWit K α M_int hrep hzero As[idx] C.v1 hAi.1 hAi.2 (hCK 1) (hvMem 1)
  obtain ⟨b2, pos2, hpos2, hok2⟩ := mkBaryWit K α M_int hrep hzero As[idx] C.v2 hAi.1 hAi.2 (hCK 2) (hvMem 2)
  obtain ⟨b3, pos3, hpos3, hok3⟩ := mkBaryWit K α M_int hrep hzero As[idx] C.v3 hAi.1 hAi.2 (hCK 3) (hvMem 3)
  let pos := pos0 ++ pos1 ++ pos2 ++ pos3
  refine ⟨⟨idx, b0, b1, b2, b3⟩, pos, ?_, ?_⟩
  · intro p hp
    simp only [pos, List.mem_append] at hp
    rcases hp with ((h | h) | h) | h
    · exact hpos0 p h
    · exact hpos1 p h
    · exact hpos2 p h
    · exact hpos3 p h
  · intro lo hi hok
    unfold checkSubTet
    have hget : As.getD idx defaultPTet = As[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
    rw [hget]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hidx,
      hok0 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok1 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok2 lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      hok3 lo hi fun p hp => hok p (by simp [pos, hp])⟩

private lemma mkCommonRefWit (K : Subfield ℝ) (α : ℝ) (M_int : List ℤ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (As Bs : List PTet)
    (hAK : ∀ A ∈ As, tetInK K (evalPTet A α) ∧ tetDet (evalPTet A α) ≠ 0)
    (hAd : (As.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
      Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (hBK : ∀ B ∈ Bs, tetInK K (evalPTet B α) ∧ tetDet (evalPTet B α) ≠ 0)
    (hBd : (Bs.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
      Disjoint (interior (tetSet t1)) (interior (tetSet t2)))
    (hun : (⋃ A ∈ As.map (fun t => evalPTet t α), tetSet A) =
      (⋃ B ∈ Bs.map (fun t => evalPTet t α), tetSet B)) :
    ∃ (ref : CommonRefWit) (pos : List QPoly),
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ lo hi : QEnc, evalQ lo < α → α < evalQ hi →
        (∀ p ∈ pos, algPosB lo hi p = true) →
        As.all (fun t => algNeZeroB lo hi (pTetDet t)) = true ∧
        Bs.all (fun t => algNeZeroB lo hi (pTetDet t)) = true ∧
        checkCommonRef (zToQPoly M_int, lo, hi) As Bs ref = true) := by
  have hAKR : ∀ A ∈ As.map (fun t => evalPTet t α), tetInK K A ∧ tetDet A ≠ 0 := by
    intro A hA; rw [List.mem_map] at hA; rcases hA with ⟨t, ht, rfl⟩; exact hAK t ht
  have hBKR : ∀ B ∈ Bs.map (fun t => evalPTet t α), tetInK K B ∧ tetDet B ≠ 0 := by
    intro B hB; rw [List.mem_map] at hB; rcases hB with ⟨t, ht, rfl⟩; exact hBK t ht
  obtain ⟨CsR, hCsRK, hCsRd, hCA, hCB, hsumA, hsumB⟩ :=
    common_refinement_inK K (As.map fun t => evalPTet t α) (Bs.map fun t => evalPTet t α)
      hAKR hAd hBKR hBd hun
  obtain ⟨cs, hcsMap⟩ := liftTetListK K α hrep CsR fun C hC => (hCsRK C hC).1
  have hcsK : ∀ C ∈ cs, tetInK K (evalPTet C α) ∧ tetDet (evalPTet C α) ≠ 0 := by
    intro C hC
    exact hCsRK (evalPTet C α) (hcsMap ▸ List.mem_map_of_mem hC)
  have hcsDisj : (cs.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
      Disjoint (interior (tetSet t1)) (interior (tetSet t2)) := by
    rw [hcsMap]; exact hCsRd
  obtain ⟨sepC, posSep, hposSep, hokSep⟩ := mkPairwiseSepWit K α M_int hrep hzero cs hcsK hcsDisj
  have hsubACell : ∀ i : Fin cs.length,
      ∃ (w : SubTetWit) (pos : List QPoly),
        (∀ p ∈ pos, 0 < qpEval p α) ∧
        (∀ lo hi : QEnc, (∀ p ∈ pos, algPosB lo hi p = true) →
          checkSubTet (zToQPoly M_int, lo, hi) As cs[i] w = true) := fun i =>
    mkSubTetWit K α M_int hrep hzero As cs[i] hAK (hcsK cs[i] (List.getElem_mem i.2)).1
      (hCA (evalPTet cs[i] α) (hcsMap ▸ List.mem_map_of_mem (List.getElem_mem i.2)))
  choose subAF posAF hposAF hokAF using hsubACell
  have hsubBCell : ∀ i : Fin cs.length,
      ∃ (w : SubTetWit) (pos : List QPoly),
        (∀ p ∈ pos, 0 < qpEval p α) ∧
        (∀ lo hi : QEnc, (∀ p ∈ pos, algPosB lo hi p = true) →
          checkSubTet (zToQPoly M_int, lo, hi) Bs cs[i] w = true) := fun i =>
    mkSubTetWit K α M_int hrep hzero Bs cs[i] hBK (hcsK cs[i] (List.getElem_mem i.2)).1
      (hCB (evalPTet cs[i] α) (hcsMap ▸ List.mem_map_of_mem (List.getElem_mem i.2)))
  choose subBF posBF hposBF hokBF using hsubBCell
  let subA : List SubTetWit := (List.finRange cs.length).map subAF
  let subB : List SubTetWit := (List.finRange cs.length).map subBF
  let posSubA : List QPoly := (List.finRange cs.length).flatMap posAF
  let posSubB : List QPoly := (List.finRange cs.length).flatMap posBF
  obtain ⟨sumC, posC, hposC, hvalC, hokC⟩ := mkSumAbsDetPos α cs fun C hC => (hcsK C hC).2
  obtain ⟨sumA, posA, hposA, hvalA, hokA⟩ := mkSumAbsDetPos α As fun A hA => (hAK A hA).2
  obtain ⟨sumB, posB, hposB, hvalB, hokB⟩ := mkSumAbsDetPos α Bs fun B hB => (hBK B hB).2
  have hCA0 : qpEval (qpSub sumC sumA) α = 0 := by
    rw [qpEval_qpSub, hvalC, hvalA]
    have h1 : (cs.map fun t => |tetDet (evalPTet t α)|).sum = (CsR.map fun C => |tetDet C|).sum := by
      rw [← hcsMap, List.map_map]; rfl
    have h2 : (As.map fun t => |tetDet (evalPTet t α)|).sum =
        ((As.map fun t => evalPTet t α).map fun A => |tetDet A|).sum := by
      rw [List.map_map]; rfl
    rw [h1, h2, hsumA, sub_self]
  have hCB0 : qpEval (qpSub sumC sumB) α = 0 := by
    rw [qpEval_qpSub, hvalC, hvalB]
    have h1 : (cs.map fun t => |tetDet (evalPTet t α)|).sum = (CsR.map fun C => |tetDet C|).sum := by
      rw [← hcsMap, List.map_map]; rfl
    have h2 : (Bs.map fun t => |tetDet (evalPTet t α)|).sum =
        ((Bs.map fun t => evalPTet t α).map fun B => |tetDet B|).sum := by
      rw [List.map_map]; rfl
    rw [h1, h2, hsumB, sub_self]
  obtain ⟨qVolA, hqVolA⟩ := hzero _ hCA0
  obtain ⟨qVolB, hqVolB⟩ := hzero _ hCB0
  let pos := posSep ++ posSubA ++ posSubB ++ posC ++ posA ++ posB
  refine ⟨⟨cs, sepC, subA, subB, qVolA, qVolB⟩, pos, ?_, ?_⟩
  · intro p hp
    simp only [pos, List.mem_append] at hp
    rcases hp with ((((h | h) | h) | h) | h) | h
    · exact hposSep p h
    · simp only [posSubA, List.mem_flatMap] at h
      obtain ⟨i, _, hi⟩ := h; exact hposAF i p hi
    · simp only [posSubB, List.mem_flatMap] at h
      obtain ⟨i, _, hi⟩ := h; exact hposBF i p hi
    · exact hposC p h
    · exact hposA p h
    · exact hposB p h
  · intro lo hi hlo hhi hok
    obtain ⟨hCnd, hCsum⟩ := hokC lo hi hlo hhi fun p hp => hok p (by simp [pos, hp])
    obtain ⟨hAnd, hAsum⟩ := hokA lo hi hlo hhi fun p hp => hok p (by simp [pos, hp])
    obtain ⟨hBnd, hBsum⟩ := hokB lo hi hlo hhi fun p hp => hok p (by simp [pos, hp])
    refine ⟨hAnd, hBnd, ?_⟩
    unfold checkCommonRef
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨fun c hc => List.all_eq_true.mp hCnd c hc,
      hokSep lo hi fun p hp => hok p (by simp [pos, hp])⟩,
      by simp [subA]⟩,
      fun i hiIdx => ?_⟩,
      by simp [subB]⟩,
      fun i hiIdx => ?_⟩,
      by rw [hCsum, hAsum]; exact hqVolA⟩,
      by rw [hCsum, hBsum]; exact hqVolB⟩
    · have hg1 : cs.getD i defaultPTet = cs[i] := by simp [List.getD_eq_getElem?_getD, hiIdx]
      have hg2 : subA.getD i defaultSubTetWit = subAF ⟨i, hiIdx⟩ := by
        simp [subA, List.getD_eq_getElem?_getD, hiIdx]
      rw [hg1, hg2]
      refine hokAF ⟨i, hiIdx⟩ lo hi fun p hp => hok p ?_
      simp only [pos, posSubA, List.mem_append, List.mem_flatMap]
      left; left; left; left; right
      exact ⟨⟨i, hiIdx⟩, List.mem_finRange _, hp⟩
    · have hg1 : cs.getD i defaultPTet = cs[i] := by simp [List.getD_eq_getElem?_getD, hiIdx]
      have hg2 : subB.getD i defaultSubTetWit = subBF ⟨i, hiIdx⟩ := by
        simp [subB, List.getD_eq_getElem?_getD, hiIdx]
      rw [hg1, hg2]
      refine hokBF ⟨i, hiIdx⟩ lo hi fun p hp => hok p ?_
      simp only [pos, posSubB, List.mem_append, List.mem_flatMap]
      left; left; left; right
      exact ⟨⟨i, hiIdx⟩, List.mem_finRange _, hp⟩

private lemma mkAlgLink (α : ℝ) (M_int : List ℤ)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (x : ℝ) (hx : IsIntegral ℚ x) (g : QPoly) (hg : qpEval g α = x) :
    ∃ (enc : AlgEnc) (q : QPoly) (pos : List QPoly),
      (enc.1 ≠ [] → enc.1.getLast? ≠ some 0) ∧
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ (w : ℕ) (lo hi : QEnc), (∀ p ∈ pos, algPosB lo hi p = true) →
        checkAlgLink (zToQPoly M_int, lo, hi) (enc.1 ++ List.replicate w 0, enc.2) g q = true) := by
  obtain ⟨cs, a, b, q, hlast, hiso, ha, hb, hq⟩ := exists_algEnc_for α M_int hzero x hx g hg
  let p1 := qpSub g (qpConst a)
  let p2 := qpSub (qpConst b) g
  refine ⟨(cs, a, b), q, [p1, p2], hlast, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [p1, qpEval_qpSub, qpEval_qpConst, hg]; linarith
    · simp only [p2, qpEval_qpSub, qpEval_qpConst, hg]; linarith
  · intro w lo hi hok
    unfold checkAlgLink
    have hstrip : stripZeros (cs ++ List.replicate w 0) = cs :=
      stripZeros_append_replicate cs w hlast
    simp only [hstrip, Bool.and_eq_true, algInIooB]
    exact ⟨⟨hiso, hok p1 (by simp), hok p2 (by simp)⟩, hq⟩

private lemma mkVecLink (α : ℝ) (M_int : List ℤ)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (v : R3) (hv : ∀ j : Fin 3, IsIntegral ℚ (v j))
    (g : PVec3) (hg : evalPVec3 g α = v) :
    ∃ (enc : Fin 3 → AlgEnc) (q : PVec3) (pos : List QPoly),
      ((enc 0).1 ≠ [] → (enc 0).1.getLast? ≠ some 0) ∧
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ (w : ℕ) (lo hi : QEnc), (∀ p ∈ pos, algPosB lo hi p = true) →
        checkVecLink (zToQPoly M_int, lo, hi)
          (fun j => if j = 0 then ((enc 0).1 ++ List.replicate w 0, (enc 0).2) else enc j) g q = true) := by
  have hg0 : qpEval g.x α = v 0 := congrFun hg 0
  have hg1 : qpEval g.y α = v 1 := congrFun hg 1
  have hg2 : qpEval g.z α = v 2 := congrFun hg 2
  obtain ⟨e0, q0, pos0, hlast0, hpos0, hok0⟩ := mkAlgLink α M_int hzero (v 0) (hv 0) g.x hg0
  obtain ⟨e1, q1, pos1, _, hpos1, hok1⟩ := mkAlgLink α M_int hzero (v 1) (hv 1) g.y hg1
  obtain ⟨e2, q2, pos2, _, hpos2, hok2⟩ := mkAlgLink α M_int hzero (v 2) (hv 2) g.z hg2
  let enc : Fin 3 → AlgEnc := fun j => match j with | 0 => e0 | 1 => e1 | 2 => e2
  let pos := pos0 ++ pos1 ++ pos2
  refine ⟨enc, ⟨q0, q1, q2⟩, pos, hlast0, ?_, ?_⟩
  · intro p hp
    simp only [pos, List.mem_append] at hp
    rcases hp with (h | h) | h
    · exact hpos0 p h
    · exact hpos1 p h
    · exact hpos2 p h
  · intro w lo hi hok
    unfold checkVecLink
    simp only [Bool.and_eq_true, ↓reduceIte, Fin.reduceEq, enc]
    have h1 := hok1 0 lo hi fun p hp => hok p (by simp [pos, hp])
    have h2 := hok2 0 lo hi fun p hp => hok p (by simp [pos, hp])
    simp only [List.replicate_zero, List.append_nil] at h1 h2
    exact ⟨⟨hok0 w lo hi fun p hp => hok p (by simp [pos, hp]), h1⟩, h2⟩

private def patchCertItem (w : ℕ) (item : AlgTet × AlgIso) : AlgTet × AlgIso :=
  (fun i j => if i = 0 ∧ j = 0 then ((item.1 0 0).1 ++ List.replicate w 0, (item.1 0 0).2) else item.1 i j,
   item.2)

private lemma mkOrthoWit (α : ℝ) (M_int : List ℤ)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (pR : PMat3) (hO : IsOrthogonal (evalPMat3 pR α)) :
    ∃ qO : PMat3, checkOrtho (zToQPoly M_int) pR qO = true := by
  have hcol : ∀ a b : Fin 3,
      qpEval (pVec3Dot (pCol pR a) (pCol pR b)) α = (if a = b then 1 else 0) := by
    intro a b
    have hent := congrFun (congrFun hO a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, evalPMat3, Matrix.of_apply,
      Fin.sum_univ_three] at hent
    rw [qpEval_pVec3Dot]
    fin_cases a <;> fin_cases b <;>
      simpa [dot3, Fin.sum_univ_three, evalPVec3, pCol, pVec3At, pMat3At] using hent
  have hdiag : ∀ a : Fin 3,
      qpEval (qpSub (pVec3Dot (pCol pR a) (pCol pR a)) (qpConst qOne)) α = 0 := by
    intro a; rw [qpEval_qpSub, hcol a a, qpEval_qpConst, evalQ_qOne]; simp
  obtain ⟨q00, h00⟩ := hzero _ (hdiag 0)
  obtain ⟨q01, h01⟩ := hzero _ (by simpa using hcol 0 1)
  obtain ⟨q02, h02⟩ := hzero _ (by simpa using hcol 0 2)
  obtain ⟨q10, h10⟩ := hzero _ (by simpa using hcol 1 0)
  obtain ⟨q11, h11⟩ := hzero _ (hdiag 1)
  obtain ⟨q12, h12⟩ := hzero _ (by simpa using hcol 1 2)
  obtain ⟨q20, h20⟩ := hzero _ (by simpa using hcol 2 0)
  obtain ⟨q21, h21⟩ := hzero _ (by simpa using hcol 2 1)
  obtain ⟨q22, h22⟩ := hzero _ (hdiag 2)
  refine ⟨⟨⟨q00, q01, q02⟩, ⟨q10, q11, q12⟩, ⟨q20, q21, q22⟩⟩, ?_⟩
  unfold checkOrtho
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩

private lemma mkPieceLink (K : Subfield ℝ) (α : ℝ) (M_int : List ℤ)
    (hrep : ∀ x ∈ K, ∃ g : QPoly, qpEval g α = x)
    (hzero : ∀ g : QPoly, qpEval g α = 0 → ∃ q : QPoly, algZeroB (zToQPoly M_int) g q = true)
    (t : RTet) (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3)
    (htK : tetInK K t) (hRK : ∀ i j, R i j ∈ K) (hbK : vecInK K b)
    (htInt : ∀ i j, IsIntegral ℚ (t i j))
    (hRInt : ∀ i j, IsIntegral ℚ (R i j))
    (hbInt : ∀ i, IsIntegral ℚ (b i))
    (hO : IsOrthogonal R) :
    ∃ (item : AlgTet × AlgIso) (pw : PieceLinkWit) (pos : List QPoly),
      evalPTet pw.pTet α = t ∧
      evalPMat3 pw.pR α = R ∧
      evalPVec3 pw.pB α = b ∧
      ((item.1 0 0).1 ≠ [] → (item.1 0 0).1.getLast? ≠ some 0) ∧
      (∀ p ∈ pos, 0 < qpEval p α) ∧
      (∀ (w : ℕ) (lo hi : QEnc), (∀ p ∈ pos, algPosB lo hi p = true) →
        checkPieceLink (zToQPoly M_int, lo, hi) (patchCertItem w item) pw = true) := by
  obtain ⟨pTet, hpTet⟩ := liftTetK K α hrep t htK
  obtain ⟨pR, hpR⟩ := liftMatK K α hrep R hRK
  obtain ⟨pB, hpB⟩ := liftVecK K α hrep b hbK
  have htv : ∀ i : Fin 4, evalPVec3 (pTetAt pTet i) α = t i := fun i => congrFun hpTet i
  have hRv : ∀ i : Fin 3, evalPVec3 (pMat3At pR i) α = fun j => R i j := fun i => by
    ext j; have := congrFun (congrFun hpR i) j; simpa [evalPMat3, evalPVec3] using this
  obtain ⟨et0, qt0, post0, hlast0, hpost0, hokt0⟩ := mkVecLink α M_int hzero (t 0) (htInt 0) pTet.v0 (htv 0)
  obtain ⟨et1, qt1, post1, _, hpost1, hokt1⟩ := mkVecLink α M_int hzero (t 1) (htInt 1) pTet.v1 (htv 1)
  obtain ⟨et2, qt2, post2, _, hpost2, hokt2⟩ := mkVecLink α M_int hzero (t 2) (htInt 2) pTet.v2 (htv 2)
  obtain ⟨et3, qt3, post3, _, hpost3, hokt3⟩ := mkVecLink α M_int hzero (t 3) (htInt 3) pTet.v3 (htv 3)
  obtain ⟨eR0, qR0, posR0, _, hposR0, hokR0⟩ := mkVecLink α M_int hzero (fun j => R 0 j) (hRInt 0) pR.r0 (hRv 0)
  obtain ⟨eR1, qR1, posR1, _, hposR1, hokR1⟩ := mkVecLink α M_int hzero (fun j => R 1 j) (hRInt 1) pR.r1 (hRv 1)
  obtain ⟨eR2, qR2, posR2, _, hposR2, hokR2⟩ := mkVecLink α M_int hzero (fun j => R 2 j) (hRInt 2) pR.r2 (hRv 2)
  obtain ⟨eB, qB, posB, _, hposB, hokB⟩ := mkVecLink α M_int hzero b hbInt pB hpB
  obtain ⟨qOrtho, hqOrtho⟩ := mkOrthoWit α M_int hzero pR (hpR.symm ▸ hO)
  let eTet : AlgTet := fun i => match i with | 0 => et0 | 1 => et1 | 2 => et2 | 3 => et3
  let eR : Fin 3 → Fin 3 → AlgEnc := fun i => match i with | 0 => eR0 | 1 => eR1 | 2 => eR2
  let item : AlgTet × AlgIso := (eTet, (eR, eB))
  let pw : PieceLinkWit := ⟨pTet, ⟨qt0, qt1, qt2, qt3⟩, pR, ⟨qR0, qR1, qR2⟩, pB, qB, qOrtho⟩
  let pos := post0 ++ post1 ++ post2 ++ post3 ++ posR0 ++ posR1 ++ posR2 ++ posB
  refine ⟨item, pw, pos, hpTet, hpR, hpB, hlast0, ?_, ?_⟩
  · intro p hp
    simp only [pos, List.mem_append] at hp
    rcases hp with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact hpost0 p h
    · exact hpost1 p h
    · exact hpost2 p h
    · exact hpost3 p h
    · exact hposR0 p h
    · exact hposR1 p h
    · exact hposR2 p h
    · exact hposB p h
  · intro w lo hi hok
    have hvec0 : (fun j => if j = 0 then ((et0 0).1 ++ List.replicate w 0, (et0 0).2) else et0 j) =
        (patchCertItem w item).1 0 := by
      funext j; simp [patchCertItem, item, eTet]
    have hvecZ : ∀ (e : Fin 3 → AlgEnc),
        (fun j => if j = 0 then ((e 0).1 ++ List.replicate 0 0, (e 0).2) else e j) = e := by
      intro e; funext j; by_cases h : j = 0 <;> simp [h]
    have ht0ok : checkVecLink (zToQPoly M_int, lo, hi) ((patchCertItem w item).1 0) pTet.v0 qt0 = true := by
      rw [← hvec0]; exact hokt0 w lo hi fun p hp => hok p (by simp [pos, hp])
    have ht1ok : checkVecLink (zToQPoly M_int, lo, hi) ((patchCertItem w item).1 1) pTet.v1 qt1 = true := by
      have h := hokt1 0 lo hi fun p hp => hok p (by simp [pos, hp])
      rw [hvecZ] at h; simpa [patchCertItem, item, eTet] using h
    have ht2ok : checkVecLink (zToQPoly M_int, lo, hi) ((patchCertItem w item).1 2) pTet.v2 qt2 = true := by
      have h := hokt2 0 lo hi fun p hp => hok p (by simp [pos, hp])
      rw [hvecZ] at h; simpa [patchCertItem, item, eTet] using h
    have ht3ok : checkVecLink (zToQPoly M_int, lo, hi) ((patchCertItem w item).1 3) pTet.v3 qt3 = true := by
      have h := hokt3 0 lo hi fun p hp => hok p (by simp [pos, hp])
      rw [hvecZ] at h; simpa [patchCertItem, item, eTet] using h
    have hR0ok : checkVecLink (zToQPoly M_int, lo, hi) ((patchCertItem w item).2.1 0) pR.r0 qR0 = true := by
      have h := hokR0 0 lo hi fun p hp => hok p (by simp [pos, hp])
      rw [hvecZ] at h; exact h
    have hR1ok : checkVecLink (zToQPoly M_int, lo, hi) ((patchCertItem w item).2.1 1) pR.r1 qR1 = true := by
      have h := hokR1 0 lo hi fun p hp => hok p (by simp [pos, hp])
      rw [hvecZ] at h; exact h
    have hR2ok : checkVecLink (zToQPoly M_int, lo, hi) ((patchCertItem w item).2.1 2) pR.r2 qR2 = true := by
      have h := hokR2 0 lo hi fun p hp => hok p (by simp [pos, hp])
      rw [hvecZ] at h; exact h
    have hBok : checkVecLink (zToQPoly M_int, lo, hi) (patchCertItem w item).2.2 pB qB = true := by
      have h := hokB 0 lo hi fun p hp => hok p (by simp [pos, hp])
      rw [hvecZ] at h; exact h
    unfold checkPieceLink checkTetLink checkMatLink
    simp only [Bool.and_eq_true, pw]
    exact ⟨⟨⟨⟨⟨⟨ht0ok, ht1ok⟩, ht2ok⟩, ht3ok⟩, ⟨⟨hR0ok, hR1ok⟩, hR2ok⟩⟩, hBok⟩, hqOrtho⟩

private def pieceCoords (p : RTet × Matrix (Fin 3) (Fin 3) ℝ × R3) : List ℝ :=
  ((List.finRange 4).flatMap fun i => (List.finRange 3).map fun j => p.1 i j) ++
  ((List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => p.2.1 i j) ++
  ((List.finRange 3).map fun i => p.2.2 i)

private lemma checkCert_complete (P Q : List QTet) (hP : ValidPoly P) (hQ : ValidPoly Q)
    (hex : ∃ cert, ValidScissorsCert P Q cert) :
    ∃ cert, checkCert (P, Q, cert) = true := by
  classical
  obtain ⟨cert0, pieces, hF2, hPdetO, hAdisj, hImgDisj, hunP, hunQ⟩ := hex
  by_cases hPnil : P = []
  · subst hPnil
    have hpiecesNil : pieces = [] := by
      cases pieces with
      | nil => rfl
      | cons p ps =>
        have hx : p.1 0 ∈ ⋃ q ∈ p :: ps, tetSet q.1 :=
          Set.mem_biUnion List.mem_cons_self (subset_convexHull ℝ (Set.range p.1) ⟨0, rfl⟩)
        rw [hunP] at hx
        simp [polyUnion] at hx
    have hQnil : Q = [] := by
      cases Q with
      | nil => rfl
      | cons q qs =>
        have hx : evalQTet q 0 ∈ polyUnion (q :: qs) :=
          Set.mem_biUnion List.mem_cons_self (subset_convexHull ℝ (Set.range (evalQTet q)) ⟨0, rfl⟩)
        rw [← hunQ, hpiecesNil] at hx
        simp at hx
    subst hQnil
    exact ⟨[], by simp [checkCert]⟩
  · have hpiecesNe : pieces ≠ [] := by
      intro hnil
      cases P with
      | nil => exact hPnil rfl
      | cons t ts =>
        have hx : evalQTet t 0 ∈ polyUnion (t :: ts) :=
          Set.mem_biUnion List.mem_cons_self (subset_convexHull ℝ (Set.range (evalQTet t)) ⟨0, rfl⟩)
        rw [← hunP, hnil] at hx
        simp at hx
    have hF2idx := List.forall₂_iff_get.mp hF2
    have hPieceInt : ∀ p ∈ pieces,
        (∀ i j, IsIntegral ℚ (p.1 i j)) ∧
        (∀ i j, IsIntegral ℚ (p.2.1 i j)) ∧
        (∀ i, IsIntegral ℚ (p.2.2 i)) := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hrepk := hF2idx.2 k (hF2idx.1.symm ▸ hk) hk
      simp only [List.get_eq_getElem] at hrepk
      exact ⟨fun i j => isIntegral_of_representsAlg (hrepk.1 i j),
        fun i j => isIntegral_of_representsAlg (hrepk.2.1 i j),
        fun i => isIntegral_of_representsAlg (hrepk.2.2 i)⟩
    let S : Finset ℝ := (pieces.flatMap pieceCoords).toFinset
    have hSint : ∀ x ∈ S, IsIntegral ℚ x := by
      intro x hx
      simp only [S, List.mem_toFinset, List.mem_flatMap, pieceCoords, List.mem_append, List.mem_map] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      have hpInt := hPieceInt p hp
      rcases hxp with (⟨i, _, j, _, rfl⟩ | ⟨i, _, j, _, rfl⟩) | ⟨i, _, rfl⟩
      · exact hpInt.1 i j
      · exact hpInt.2.1 i j
      · exact hpInt.2.2 i
    obtain ⟨K, α, M_int, hSK, hMany, hMroot, hMderiv, hrep, hzero⟩ := exists_primitive_field S hSint
    have hPieceK : ∀ p ∈ pieces,
        tetInK K p.1 ∧ (∀ i j, p.2.1 i j ∈ K) ∧ vecInK K p.2.2 := by
      intro p hp
      refine ⟨fun i j => hSK _ ?_, fun i j => hSK _ ?_, fun i => hSK _ ?_⟩
      · simp only [S, List.mem_toFinset, List.mem_flatMap, pieceCoords, List.mem_append, List.mem_map]
        exact ⟨p, hp, Or.inl (Or.inl ⟨i, List.mem_finRange _, j, List.mem_finRange _, rfl⟩)⟩
      · simp only [S, List.mem_toFinset, List.mem_flatMap, pieceCoords, List.mem_append, List.mem_map]
        exact ⟨p, hp, Or.inl (Or.inr ⟨i, List.mem_finRange _, j, List.mem_finRange _, rfl⟩)⟩
      · simp only [S, List.mem_toFinset, List.mem_flatMap, pieceCoords, List.mem_append, List.mem_map]
        exact ⟨p, hp, Or.inr ⟨i, List.mem_finRange _, rfl⟩⟩
    have hPL : ∀ k : Fin pieces.length,
        ∃ (item : AlgTet × AlgIso) (pw : PieceLinkWit) (pos : List QPoly),
          evalPTet pw.pTet α = pieces[k].1 ∧
          evalPMat3 pw.pR α = pieces[k].2.1 ∧
          evalPVec3 pw.pB α = pieces[k].2.2 ∧
          ((item.1 0 0).1 ≠ [] → (item.1 0 0).1.getLast? ≠ some 0) ∧
          (∀ p ∈ pos, 0 < qpEval p α) ∧
          (∀ (w : ℕ) (lo hi : QEnc), (∀ p ∈ pos, algPosB lo hi p = true) →
            checkPieceLink (zToQPoly M_int, lo, hi) (patchCertItem w item) pw = true) := fun k => by
      have hmem := List.getElem_mem k.2
      have hK := hPieceK pieces[k] hmem
      have hI := hPieceInt pieces[k] hmem
      exact mkPieceLink K α M_int hrep hzero pieces[k].1 pieces[k].2.1 pieces[k].2.2
        hK.1 hK.2.1 hK.2.2 hI.1 hI.2.1 hI.2.2 (hPdetO pieces[k] hmem).2
    choose itemF pwF posPF hpwTet hpwR hpwB hlastF hposPF hokPF using hPL
    let pWits : List PieceLinkWit := (List.finRange pieces.length).map pwF
    let posPieces : List QPoly := (List.finRange pieces.length).flatMap posPF
    let Ps : List PTet := P.map qTetToPTet
    let Qs : List PTet := Q.map qTetToPTet
    let As : List PTet := pWits.map (fun w => w.pTet)
    let AImgs : List PTet := pWits.map (fun w => pApplyIsoTet w.pR w.pB w.pTet)
    have hPsMap : Ps.map (fun t => evalPTet t α) = P.map evalQTet := by
      simp [Ps, List.map_map, Function.comp_def, evalPTet_qTetToPTet]
    have hQsMap : Qs.map (fun t => evalPTet t α) = Q.map evalQTet := by
      simp [Qs, List.map_map, Function.comp_def, evalPTet_qTetToPTet]
    have hAsMap : As.map (fun t => evalPTet t α) = pieces.map Prod.fst := by
      apply List.ext_getElem (by simp [As, pWits])
      intro i hi1 hi2
      simp only [As, pWits, List.getElem_map, List.getElem_finRange]
      exact hpwTet ⟨i, by simpa [As, pWits] using hi1⟩
    have hAImgsMap : AImgs.map (fun t => evalPTet t α) =
        pieces.map (fun p => fun v => applyIso p.2.1 p.2.2 (p.1 v)) := by
      apply List.ext_getElem (by simp [AImgs, pWits])
      intro i hi1 hi2
      simp only [AImgs, pWits, List.getElem_map, List.getElem_finRange, evalPTet_pApplyIsoTet]
      rw [hpwTet _, hpwR _, hpwB _]
      rfl
    have hPsK : ∀ t ∈ Ps, tetInK K (evalPTet t α) ∧ tetDet (evalPTet t α) ≠ 0 := by
      intro t ht; simp only [Ps, List.mem_map] at ht; rcases ht with ⟨q, hq, rfl⟩
      rw [evalPTet_qTetToPTet]; exact ⟨evalQTet_inK K q, hP.1 q hq⟩
    have hQsK : ∀ t ∈ Qs, tetInK K (evalPTet t α) ∧ tetDet (evalPTet t α) ≠ 0 := by
      intro t ht; simp only [Qs, List.mem_map] at ht; rcases ht with ⟨q, hq, rfl⟩
      rw [evalPTet_qTetToPTet]; exact ⟨evalQTet_inK K q, hQ.1 q hq⟩
    have hAsK : ∀ t ∈ As, tetInK K (evalPTet t α) ∧ tetDet (evalPTet t α) ≠ 0 := by
      intro t ht
      have hmem : evalPTet t α ∈ pieces.map Prod.fst := hAsMap ▸ List.mem_map_of_mem ht
      rw [List.mem_map] at hmem; rcases hmem with ⟨p, hp, hpeq⟩
      rw [← hpeq]; exact ⟨(hPieceK p hp).1, (hPdetO p hp).1⟩
    have hAImgsK : ∀ t ∈ AImgs, tetInK K (evalPTet t α) ∧ tetDet (evalPTet t α) ≠ 0 := by
      intro t ht
      have hmem : evalPTet t α ∈ pieces.map (fun p => fun v => applyIso p.2.1 p.2.2 (p.1 v)) :=
        hAImgsMap ▸ List.mem_map_of_mem ht
      rw [List.mem_map] at hmem; rcases hmem with ⟨p, hp, hpeq⟩
      rw [← hpeq]
      have hK := hPieceK p hp
      have hD := hPdetO p hp
      exact ⟨applyIso_tet_inK K p.2.1 p.2.2 p.1 hK.2.1 hK.2.2 hK.1,
        tetDet_applyIso p.2.1 p.2.2 p.1 hD.2 hD.1⟩
    have hPsDisj : (Ps.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
        Disjoint (interior (tetSet t1)) (interior (tetSet t2)) := by
      rw [hPsMap, List.pairwise_map]; exact hP.2
    have hQsDisj : (Qs.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
        Disjoint (interior (tetSet t1)) (interior (tetSet t2)) := by
      rw [hQsMap, List.pairwise_map]; exact hQ.2
    have hAsDisj : (As.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
        Disjoint (interior (tetSet t1)) (interior (tetSet t2)) := by
      rw [hAsMap, List.pairwise_map]; exact hAdisj
    have hAImgsDisj : (AImgs.map fun t => evalPTet t α).Pairwise fun t1 t2 =>
        Disjoint (interior (tetSet t1)) (interior (tetSet t2)) := by
      rw [hAImgsMap, List.pairwise_map]
      exact hImgDisj.imp fun {p1 p2} h => by
        rwa [← applyIso_image_tetSet, ← applyIso_image_tetSet]
    have hunAsPs : (⋃ A ∈ As.map (fun t => evalPTet t α), tetSet A) =
        (⋃ B ∈ Ps.map (fun t => evalPTet t α), tetSet B) := by
      rw [hAsMap, hPsMap]
      have hL : (⋃ A ∈ pieces.map Prod.fst, tetSet A) = ⋃ p ∈ pieces, tetSet p.1 := by
        ext x; simp only [Set.mem_iUnion, List.mem_map, exists_prop]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩; exact ⟨p, hp, hx⟩
        · rintro ⟨p, hp, hx⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hx⟩
      have hR : (⋃ B ∈ P.map evalQTet, tetSet B) = polyUnion P := by
        ext x; simp only [polyUnion, Set.mem_iUnion, List.mem_map, exists_prop]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ht, hx⟩
        · rintro ⟨t, ht, hx⟩; exact ⟨evalQTet t, ⟨t, ht, rfl⟩, hx⟩
      rw [hL, hR, hunP]
    have hunAImgsQs : (⋃ A ∈ AImgs.map (fun t => evalPTet t α), tetSet A) =
        (⋃ B ∈ Qs.map (fun t => evalPTet t α), tetSet B) := by
      rw [hAImgsMap, hQsMap]
      have hL : (⋃ A ∈ pieces.map (fun p => fun v => applyIso p.2.1 p.2.2 (p.1 v)), tetSet A) =
          ⋃ p ∈ pieces, applyIso p.2.1 p.2.2 '' tetSet p.1 := by
        ext x; simp only [Set.mem_iUnion, List.mem_map, exists_prop]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩; exact ⟨p, hp, by rwa [applyIso_image_tetSet]⟩
        · rintro ⟨p, hp, hx⟩; rw [applyIso_image_tetSet] at hx; exact ⟨_, ⟨p, hp, rfl⟩, hx⟩
      have hR : (⋃ B ∈ Q.map evalQTet, tetSet B) = polyUnion Q := by
        ext x; simp only [polyUnion, Set.mem_iUnion, List.mem_map, exists_prop]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ht, hx⟩
        · rintro ⟨t, ht, hx⟩; exact ⟨evalQTet t, ⟨t, ht, rfl⟩, hx⟩
      rw [hL, hR, hunQ]
    obtain ⟨sepP, posSepP, hposSepP, hokSepP⟩ := mkPairwiseSepWit K α M_int hrep hzero Ps hPsK hPsDisj
    obtain ⟨sepQ, posSepQ, hposSepQ, hokSepQ⟩ := mkPairwiseSepWit K α M_int hrep hzero Qs hQsK hQsDisj
    obtain ⟨sepA, posSepA, hposSepA, hokSepA⟩ := mkPairwiseSepWit K α M_int hrep hzero As hAsK hAsDisj
    obtain ⟨sepAImg, posSepAImg, hposSepAImg, hokSepAImg⟩ :=
      mkPairwiseSepWit K α M_int hrep hzero AImgs hAImgsK hAImgsDisj
    obtain ⟨refP, posRefP, hposRefP, hokRefP⟩ :=
      mkCommonRefWit K α M_int hrep hzero As Ps hAsK hAsDisj hPsK hPsDisj hunAsPs
    obtain ⟨refQ, posRefQ, hposRefQ, hokRefQ⟩ :=
      mkCommonRefWit K α M_int hrep hzero AImgs Qs hAImgsK hAImgsDisj hQsK hQsDisj hunAImgsQs
    let allPos := posPieces ++ posSepP ++ posSepQ ++ posSepA ++ posSepAImg ++ posRefP ++ posRefQ
    have hallPos : ∀ g ∈ allPos, 0 < qpEval g α := by
      intro g hg
      simp only [allPos, List.mem_append] at hg
      rcases hg with (((((h | h) | h) | h) | h) | h) | h
      · simp only [posPieces, List.mem_flatMap] at h
        obtain ⟨k, _, hk⟩ := h; exact hposPF k g hk
      · exact hposSepP g h
      · exact hposSepQ g h
      · exact hposSepA g h
      · exact hposSepAImg g h
      · exact hposRefP g h
      · exact hposRefQ g h
    obtain ⟨lo, hi, hlo, hhi, hMiso, hallOk⟩ :=
      exists_tight_interval α M_int hMany hMroot hMderiv allPos hallPos
    let W : Witness := ⟨M_int, lo, hi, pWits, sepP, sepQ, sepA, sepAImg, refP, refQ⟩
    let w : ℕ := Encodable.encode W
    let cert : List (AlgTet × AlgIso) :=
      (List.finRange pieces.length).map fun k =>
        if k.1 = 0 then patchCertItem w (itemF k) else itemF k
    have hpiecesPos : 0 < pieces.length := List.length_pos_iff.mpr hpiecesNe
    have hcert0 : cert[0]? = some (patchCertItem w (itemF ⟨0, hpiecesPos⟩)) := by
      simp [cert, hpiecesPos]
    have htz : trailingZeros ((patchCertItem w (itemF ⟨0, hpiecesPos⟩)).1 0 0).1 = w := by
      simp only [patchCertItem, and_self, ↓reduceIte]
      exact trailingZeros_append_replicate _ w (hlastF ⟨0, hpiecesPos⟩)
    have hlinks : (List.range cert.length).all (fun i =>
        checkPieceLink (zToQPoly M_int, lo, hi)
          (cert.getD i defaultCertItem) (pWits.getD i defaultPieceLinkWit)) = true := by
      rw [List.all_eq_true]
      intro i hiIdx
      rw [List.mem_range] at hiIdx
      have hip : i < pieces.length := by simpa [cert] using hiIdx
      have hgc : cert.getD i defaultCertItem =
          if i = 0 then patchCertItem w (itemF ⟨i, hip⟩) else itemF ⟨i, hip⟩ := by
        simp [cert, List.getD_eq_getElem?_getD, hip]
      have hgw : pWits.getD i defaultPieceLinkWit = pwF ⟨i, hip⟩ := by
        simp [pWits, List.getD_eq_getElem?_getD, hip]
      rw [hgc, hgw]
      have hposK : ∀ p ∈ posPF ⟨i, hip⟩, algPosB lo hi p = true := fun p hp =>
        hallOk p (by
          simp only [allPos, posPieces, List.mem_append, List.mem_flatMap]
          left; left; left; left; left; left
          exact ⟨⟨i, hip⟩, List.mem_finRange _, hp⟩)
      by_cases hi0 : i = 0
      · rw [if_pos hi0]
        exact hokPF ⟨i, hip⟩ w lo hi hposK
      · simp only [hi0, ↓reduceIte]
        have h0 := hokPF ⟨i, hip⟩ 0 lo hi hposK
        have hp0 : patchCertItem 0 (itemF ⟨i, hip⟩) = itemF ⟨i, hip⟩ := by
          cases hitem : itemF ⟨i, hip⟩ with
          | mk t iso =>
            simp only [patchCertItem, Prod.mk.injEq, and_true]
            funext a b; by_cases hab : a = 0 ∧ b = 0
            · rcases hab with ⟨rfl, rfl⟩; simp
            · simp [hab]
        rwa [hp0] at h0
    obtain ⟨hAnd, hPnd, hrefPok⟩ := hokRefP lo hi hlo hhi fun p hp => hallOk p (by simp [allPos, hp])
    obtain ⟨hAImgnd, hQnd, hrefQok⟩ := hokRefQ lo hi hlo hhi fun p hp => hallOk p (by simp [allPos, hp])
    refine ⟨cert, ?_⟩
    unfold checkCert
    rw [hcert0]
    simp only [htz, w, Encodable.encodek]
    unfold checkWithWitness
    simp only [W, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMiso, by simp [pWits, cert]⟩, hlinks⟩,
      hPnd⟩, hQnd⟩, hAnd⟩, hAImgnd⟩,
      hokSepP lo hi fun p hp => hallOk p (by simp [allPos, hp])⟩,
      hokSepQ lo hi fun p hp => hallOk p (by simp [allPos, hp])⟩,
      hokSepA lo hi fun p hp => hallOk p (by simp [allPos, hp])⟩,
      hokSepAImg lo hi fun p hp => hallOk p (by simp [allPos, hp])⟩,
      hrefPok⟩, hrefQok⟩

end OMA.P_mo_370516_R1_H1

theorem OMA.solution : OMA.R_mo_370516_R1.H1 :=
  ⟨OMA.P_mo_370516_R1_H1.checkCert,
   OMA.P_mo_370516_R1_H1.computable_checkCert,
   OMA.P_mo_370516_R1_H1.checkCert_sound,
   OMA.P_mo_370516_R1_H1.checkCert_complete⟩
