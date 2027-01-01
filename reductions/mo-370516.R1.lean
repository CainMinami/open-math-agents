import OMAStatements.S_mo_370516

/-!
# Constructive reduction of Sydler's theorem on rational 3-polyhedra

Reduction `mo-370516.R1` of MathOverflow 370516 (https://mathoverflow.net/questions/370516).
Credit: @para1lel (the rational 12th-power Dehn-invariant decision criterion builds on the
verified Lean 4 `DehnTest` proof shared by @Cameron-Lyons in desk notes 3315354-3315360).

Inside this reduction we prove unconditionally:
1. Primitive-recursive arithmetic on `ℤ` and `QEnc = ℤ × ℕ`, including exact rational-square
   detection and square roots without denominator normalization.
2. `Computable` decidability of `ValidPoly P` via an exact affine-homeomorphism characterization
   of `interior (tetSet t)` as four strict rational half-spaces together with three-variable
   Fourier-Motzkin elimination.
3. `Computable` decidability of `polyVol P = polyVol Q` via rational `|tetDet|`.
4. `Computable` decidability of `polyDehn P = polyDehn Q` on valid rational tetrahedral meshes
   by grouping signed edges into rational-square length classes, proving `ℚ`-linear independence
   of class square roots via Galois sign characters, and applying Niven's theorem to the exact
   12th-power phase product in `ℚ(√(-d))`.
5. Kleene unbounded search (`Computable.find`) assembling a total `Computable` witness for
   `OMA.S_mo_370516.main` from two clean, independent mathematical hypotheses:
   - `H1`: existence of a sound and complete `Computable` verifier for `ValidScissorsCert`;
   - `H2`: algebraic Sydler existence (equal volume and Dehn invariant imply existence of a
     `ValidScissorsCert`).
-/

namespace OMA.R_mo_370516_R1

open OMA.S_mo_370516
open scoped BigOperators TensorProduct

/-! ### Section 1: Primrec toolkit for ℤ and QEnc -/

private def toRat (q : QEnc) : ℚ :=
  (q.1 : ℚ) / ((q.2 : ℚ) + 1)

private lemma toRat_cast (q : QEnc) : (toRat q : ℝ) = evalQ q := by
  simp [toRat, evalQ]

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
    have h2 : ¬ ((Int.ofNat n : ℤ) < 0) := by
      simp only [Int.ofNat_eq_natCast]; omega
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
  | ofNat n =>
    rw [encode_int_ofNat]
    simp
  | negSucc n =>
    rw [encode_int_negSucc]
    simp
    omega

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
    | zero => simp
    | succ k => simp [Int.negSucc_eq]; omega
  | negSucc n =>
    have hlt : decide (Int.negSucc n < 0) = true := decide_eq_true (Int.negSucc_lt_zero n)
    rw [if_pos hlt, Int.natAbs_negSucc, Int.ofNat_eq_natCast, Int.negSucc_eq]
    omega

private lemma primrec_nat_sub_int : Primrec₂ (fun a b : ℕ => (a : ℤ) - (b : ℤ)) := by
  have h : Primrec₂ (fun a b : ℕ =>
      if b ≤ a then Int.ofNat (a - b) else Int.negSucc (b - a - 1)) :=
    Primrec.ite
      (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (primrec_int_negSucc.comp
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine h.of_eq fun a b => ?_
  split_ifs with hab
  · simp only [Int.ofNat_eq_natCast]; omega
  · rw [Int.negSucc_eq]; omega

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec₂ (fun x y : ℤ =>
      if decide (x < 0) then
        if decide (y < 0) then -(Int.ofNat (x.natAbs + y.natAbs))
        else (y.natAbs : ℤ) - (x.natAbs : ℤ)
      else
        if decide (y < 0) then (x.natAbs : ℤ) - (y.natAbs : ℤ)
        else Int.ofNat (x.natAbs + y.natAbs)) := by
    refine Primrec.ite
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
  refine h.of_eq fun x y => ?_
  by_cases hx : x < 0
  · have hxa : (x.natAbs : ℤ) = -x := by omega
    by_cases hy : y < 0
    · have hya : (y.natAbs : ℤ) = -y := by omega
      simp only [hx, hy, decide_true, ↓reduceIte, Int.ofNat_eq_natCast]
      omega
    · have hya : (y.natAbs : ℤ) = y := by omega
      simp only [hx, hy, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  · have hxa : (x.natAbs : ℤ) = x := by omega
    by_cases hy : y < 0
    · have hya : (y.natAbs : ℤ) = -y := by omega
      simp only [hx, hy, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hya : (y.natAbs : ℤ) = y := by omega
      simp only [hx, hy, decide_false, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
      omega

private lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).of_eq fun p => by
    simp [sub_eq_add_neg]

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
  refine h.of_eq fun x y => ?_
  by_cases hx : x < 0
  · have hxa : (x.natAbs : ℤ) = -x := by omega
    by_cases hy : y < 0
    · have hya : (y.natAbs : ℤ) = -y := by omega
      simp only [hx, hy, decide_true, ↓reduceIte, Int.ofNat_eq_natCast, Nat.cast_mul, hxa, hya]
      ring
    · have hya : (y.natAbs : ℤ) = y := by omega
      simp only [hx, hy, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte,
        Int.ofNat_eq_natCast, Nat.cast_mul, hxa, hya]
      ring
  · have hxa : (x.natAbs : ℤ) = x := by omega
    by_cases hy : y < 0
    · have hya : (y.natAbs : ℤ) = -y := by omega
      simp only [hx, hy, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Int.ofNat_eq_natCast, Nat.cast_mul, hxa, hya]
      ring
    · have hya : (y.natAbs : ℤ) = y := by omega
      simp only [hx, hy, decide_false, ↓reduceIte, Int.ofNat_eq_natCast, Nat.cast_mul, hxa, hya]

private lemma primrec_int_ltB : Primrec₂ (fun x y : ℤ => decide (x < y)) :=
  (primrec_int_isNeg.comp primrec_int_sub).of_eq fun p => by simp

private lemma primrec_bool_and : Primrec₂ (fun a b : Bool => a && b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) Primrec.snd (Primrec.const false)).of_eq
    fun p => by
      rcases p with ⟨a, b⟩
      cases a <;> rfl

private lemma primrec_bool_or : Primrec₂ (fun a b : Bool => a || b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (Primrec.const true) Primrec.snd).of_eq
    fun p => by
      rcases p with ⟨a, b⟩
      cases a <;> rfl

private lemma primrec_list_filter_bool {α : Type*} [Primcodable α] {p : α → Bool}
    (hp : Primrec p) : Primrec (fun L : List α => L.filter p) := by
  have h : Primrec (fun L : List α =>
      L.foldr (fun a acc => if p a = true then a :: acc else acc) []) :=
    Primrec.list_foldr Primrec.id (Primrec.const [])
      (Primrec.to₂ <| Primrec.ite
        (Primrec.eq.comp (hp.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun L => ?_
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, List.filter_cons, ih]

private lemma primrec_list_filter_bool₂ {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h : Primrec (fun a =>
      (f a).foldr (fun b acc => if p a b = true then b :: acc else acc) []) :=
    Primrec.list_foldr hf (Primrec.const [])
      (Primrec.to₂ <| Primrec.ite
        (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons, List.filter_cons, ih]

private lemma primrec_list_all_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have h : Primrec (fun a => (f a).foldr (fun b acc => p a b && acc) true) :=
    Primrec.list_foldr hf (Primrec.const true)
      (Primrec.to₂ <| primrec_bool_and.comp
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons, List.all_cons, ih]

private lemma primrec_list_any_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have h : Primrec (fun a => (f a).foldr (fun b acc => p a b || acc) false) :=
    Primrec.list_foldr hf (Primrec.const false)
      (Primrec.to₂ <| primrec_bool_or.comp
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons, List.any_cons, ih]

/-! ### Section 2: Rational arithmetic on QEnc = ℤ × ℕ -/

private def qZero : QEnc := (0, 0)
private def qOne : QEnc := (1, 0)

private def qAdd (x y : QEnc) : QEnc :=
  (x.1 * Int.ofNat (y.2 + 1) + y.1 * Int.ofNat (x.2 + 1), (x.2 + 1) * (y.2 + 1) - 1)

private def qNeg (x : QEnc) : QEnc := (-x.1, x.2)

private def qSub (x y : QEnc) : QEnc := qAdd x (qNeg y)

private def qMul (x y : QEnc) : QEnc :=
  (x.1 * y.1, (x.2 + 1) * (y.2 + 1) - 1)

private def qAbs (x : QEnc) : QEnc := (Int.ofNat x.1.natAbs, x.2)

private def qDiv (x y : QEnc) : QEnc :=
  if decide (y.1 < 0) then
    (-(x.1 * Int.ofNat (y.2 + 1)), (x.2 + 1) * y.1.natAbs - 1)
  else if decide (0 < y.1) then
    (x.1 * Int.ofNat (y.2 + 1), (x.2 + 1) * y.1.natAbs - 1)
  else
    qZero

private def qEqB (x y : QEnc) : Bool :=
  decide (x.1 * Int.ofNat (y.2 + 1) = y.1 * Int.ofNat (x.2 + 1))

private def qLtB (x y : QEnc) : Bool :=
  decide (x.1 * Int.ofNat (y.2 + 1) < y.1 * Int.ofNat (x.2 + 1))

private def qIsPosSqB (x : QEnc) : Bool :=
  decide (0 < x.1) &&
    decide (Nat.sqrt (x.1.natAbs * (x.2 + 1)) * Nat.sqrt (x.1.natAbs * (x.2 + 1)) =
      x.1.natAbs * (x.2 + 1))

private def qSqrt (x : QEnc) : QEnc :=
  (Int.ofNat (Nat.sqrt (x.1.natAbs * (x.2 + 1))), x.2)

private lemma toRat_qZero : toRat qZero = 0 := by simp [toRat, qZero]
private lemma toRat_qOne : toRat qOne = 1 := by simp [toRat, qOne]

private lemma toRat_qAdd (x y : QEnc) : toRat (qAdd x y) = toRat x + toRat y := by
  unfold toRat qAdd
  have h1 : 1 ≤ (x.2 + 1) * (y.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hd : (((x.2 + 1) * (y.2 + 1) - 1 : ℕ) : ℚ) + 1 = ((x.2 : ℚ) + 1) * ((y.2 : ℚ) + 1) := by
    have : ((x.2 + 1) * (y.2 + 1) - 1) + 1 = (x.2 + 1) * (y.2 + 1) := Nat.sub_add_cancel h1
    exact_mod_cast this
  rw [hd]
  have hx : (x.2 : ℚ) + 1 ≠ 0 := by positivity
  have hy : (y.2 : ℚ) + 1 ≠ 0 := by positivity
  simp only [Int.ofNat_eq_natCast]
  push_cast
  field_simp

private lemma toRat_qNeg (x : QEnc) : toRat (qNeg x) = -toRat x := by
  simp [toRat, qNeg, neg_div]

private lemma toRat_qSub (x y : QEnc) : toRat (qSub x y) = toRat x - toRat y := by
  rw [qSub, toRat_qAdd, toRat_qNeg, sub_eq_add_neg]

private lemma toRat_qMul (x y : QEnc) : toRat (qMul x y) = toRat x * toRat y := by
  unfold toRat qMul
  have h1 : 1 ≤ (x.2 + 1) * (y.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hd : (((x.2 + 1) * (y.2 + 1) - 1 : ℕ) : ℚ) + 1 = ((x.2 : ℚ) + 1) * ((y.2 : ℚ) + 1) := by
    have : ((x.2 + 1) * (y.2 + 1) - 1) + 1 = (x.2 + 1) * (y.2 + 1) := Nat.sub_add_cancel h1
    exact_mod_cast this
  rw [hd]
  have hx : (x.2 : ℚ) + 1 ≠ 0 := by positivity
  have hy : (y.2 : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma toRat_qAbs (x : QEnc) : toRat (qAbs x) = |toRat x| := by
  unfold toRat qAbs
  have hpos : (0 : ℚ) < (x.2 : ℚ) + 1 := by positivity
  rw [abs_div, abs_of_pos hpos]
  congr 1
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  have h : ((x.1.natAbs : ℤ) : ℚ) = |(x.1 : ℚ)| := by
    rw [Int.natCast_natAbs, Int.cast_abs]
  simpa only [Int.cast_natCast] using h

private lemma toRat_qDiv (x y : QEnc) (hy : toRat y ≠ 0) :
    toRat (qDiv x y) = toRat x / toRat y := by
  have hy1 : y.1 ≠ 0 := by
    intro h0
    apply hy
    simp [toRat, h0]
  have hyabs : 0 < y.1.natAbs := Int.natAbs_pos.mpr hy1
  have h1 : 1 ≤ (x.2 + 1) * y.1.natAbs := Nat.mul_pos (Nat.succ_pos _) hyabs
  have hd : (((x.2 + 1) * y.1.natAbs - 1 : ℕ) : ℚ) + 1 = ((x.2 : ℚ) + 1) * (y.1.natAbs : ℚ) := by
    have : ((x.2 + 1) * y.1.natAbs - 1) + 1 = (x.2 + 1) * y.1.natAbs := Nat.sub_add_cancel h1
    exact_mod_cast this
  have hx : (x.2 : ℚ) + 1 ≠ 0 := by positivity
  have hy2 : (y.2 : ℚ) + 1 ≠ 0 := by positivity
  have hyq : (y.1 : ℚ) ≠ 0 := by exact_mod_cast hy1
  unfold qDiv
  rcases lt_or_gt_of_ne hy1 with hlt | hgt
  · simp only [hlt, decide_true, ↓reduceIte]
    unfold toRat
    rw [hd]
    have habs : (y.1.natAbs : ℚ) = -(y.1 : ℚ) := by
      have h : (y.1.natAbs : ℤ) = -y.1 := by omega
      have h' := congrArg (Int.cast : ℤ → ℚ) h
      simpa using h'
    rw [habs]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    field_simp
  · have hnotlt : ¬ (y.1 < 0) := by omega
    simp only [hnotlt, hgt, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    unfold toRat
    rw [hd]
    have habs : (y.1.natAbs : ℚ) = (y.1 : ℚ) := by
      have h : (y.1.natAbs : ℤ) = y.1 := by omega
      have h' := congrArg (Int.cast : ℤ → ℚ) h
      simpa using h'
    rw [habs]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    field_simp

private lemma qEqB_iff (x y : QEnc) : qEqB x y = true ↔ toRat x = toRat y := by
  unfold qEqB toRat
  have hx : (0 : ℚ) < (x.2 : ℚ) + 1 := by positivity
  have hy : (0 : ℚ) < (y.2 : ℚ) + 1 := by positivity
  rw [decide_eq_true_eq, div_eq_div_iff hx.ne' hy.ne']
  simp only [Int.ofNat_eq_natCast]
  constructor
  · intro h
    have hq : ((x.1 * ((y.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) = ((y.1 * ((x.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    exact hq
  · intro h
    have hq : ((x.1 * ((y.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) = ((y.1 * ((x.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      push_cast; exact h
    exact_mod_cast hq

private lemma qLtB_iff (x y : QEnc) : qLtB x y = true ↔ toRat x < toRat y := by
  unfold qLtB toRat
  have hx : (0 : ℚ) < (x.2 : ℚ) + 1 := by positivity
  have hy : (0 : ℚ) < (y.2 : ℚ) + 1 := by positivity
  rw [decide_eq_true_eq, div_lt_div_iff₀ hx hy]
  simp only [Int.ofNat_eq_natCast]
  constructor
  · intro h
    have hq : ((x.1 * ((y.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) < ((y.1 * ((x.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    exact hq
  · intro h
    have hq : ((x.1 * ((y.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) < ((y.1 * ((x.2 + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      push_cast; exact h
    exact_mod_cast hq

private lemma qIsPosSqB_iff (x : QEnc) :
    qIsPosSqB x = true ↔ 0 < toRat x ∧ ∃ q : ℚ, toRat x = q ^ 2 := by
  unfold qIsPosSqB
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  have hdpos : (0 : ℚ) < (x.2 : ℚ) + 1 := by positivity
  constructor
  · rintro ⟨hpos, hsq⟩
    have hxpos : 0 < toRat x := div_pos (by exact_mod_cast hpos) hdpos
    have hxa : (x.1.natAbs : ℚ) = (x.1 : ℚ) := by
      have : (x.1.natAbs : ℤ) = x.1 := by omega
      have h' := congrArg (Int.cast : ℤ → ℚ) this
      simpa using h'
    refine ⟨hxpos, toRat (qSqrt x), ?_⟩
    unfold toRat qSqrt
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have hsqq : (Nat.sqrt (x.1.natAbs * (x.2 + 1)) : ℚ) * (Nat.sqrt (x.1.natAbs * (x.2 + 1)) : ℚ) =
        (x.1.natAbs : ℚ) * ((x.2 : ℚ) + 1) := by
      exact_mod_cast hsq
    rw [div_pow, sq, hsqq, hxa]
    field_simp
  · rintro ⟨hxpos, q, hq⟩
    have hpos : 0 < x.1 := by
      have : (0 : ℚ) < (x.1 : ℚ) := (div_pos_iff_of_pos_right hdpos).mp hxpos
      exact_mod_cast this
    refine ⟨hpos, ?_⟩
    have hxa : (x.1.natAbs : ℚ) = (x.1 : ℚ) := by
      have : (x.1.natAbs : ℤ) = x.1 := by omega
      have h' := congrArg (Int.cast : ℤ → ℚ) this
      simpa using h'
    have hdenpos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have hcross : (x.1.natAbs : ℚ) * ((x.2 : ℚ) + 1) * ((q.den : ℚ) ^ 2) =
        ((q.num.natAbs : ℚ) * ((x.2 : ℚ) + 1)) ^ 2 := by
      have h1 : (x.1.natAbs : ℚ) / ((x.2 : ℚ) + 1) = (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 := by
        rw [hxa, ← toRat, hq, ← div_pow, Rat.num_div_den]
      have h2 : (q.num.natAbs : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
        have : ((q.num.natAbs : ℤ) : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
          rw [Int.natCast_natAbs, Int.cast_abs, sq_abs]
        simpa only [Int.cast_natCast] using this
      rw [mul_pow, h2]
      have := (div_eq_div_iff hdpos.ne' (pow_ne_zero 2 hdenpos.ne')).mp h1
      nlinarith
    have hnat : x.1.natAbs * (x.2 + 1) * q.den ^ 2 = (q.num.natAbs * (x.2 + 1)) ^ 2 := by
      exact_mod_cast hcross
    have hdvd2 : q.den ^ 2 ∣ (q.num.natAbs * (x.2 + 1)) ^ 2 :=
      ⟨x.1.natAbs * (x.2 + 1), by linarith⟩
    have hdvd : q.den ∣ q.num.natAbs * (x.2 + 1) :=
      (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2
    obtain ⟨k, hk⟩ := hdvd
    have hmul : x.1.natAbs * (x.2 + 1) * q.den ^ 2 = k ^ 2 * q.den ^ 2 := by
      rw [hnat, hk]; ring
    have hval : x.1.natAbs * (x.2 + 1) = k * k := by
      have hsqk := Nat.eq_of_mul_eq_mul_right (pow_pos q.den_pos 2) hmul
      simpa [sq] using hsqk
    rw [hval, Nat.sqrt_eq]

private lemma toRat_qSqrt_sq (x : QEnc) (h : qIsPosSqB x = true) :
    0 < toRat (qSqrt x) ∧ toRat (qSqrt x) ^ 2 = toRat x := by
  have hx := (qIsPosSqB_iff x).mp h
  unfold qIsPosSqB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have hdpos : (0 : ℚ) < (x.2 : ℚ) + 1 := by positivity
  have hxa : (x.1.natAbs : ℚ) = (x.1 : ℚ) := by
    have : (x.1.natAbs : ℤ) = x.1 := by omega
    have h' := congrArg (Int.cast : ℤ → ℚ) this
    simpa using h'
  have hsq : toRat (qSqrt x) ^ 2 = toRat x := by
    unfold toRat qSqrt
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have hsqq : (Nat.sqrt (x.1.natAbs * (x.2 + 1)) : ℚ) * (Nat.sqrt (x.1.natAbs * (x.2 + 1)) : ℚ) =
        (x.1.natAbs : ℚ) * ((x.2 : ℚ) + 1) := by
      exact_mod_cast h.2
    rw [div_pow, sq, hsqq, hxa]
    field_simp
  have hnn : 0 ≤ toRat (qSqrt x) := by
    unfold toRat qSqrt
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    positivity
  have hne : toRat (qSqrt x) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
    linarith [hx.1]
  exact ⟨lt_of_le_of_ne hnn hne.symm, hsq⟩

private lemma evalQ_qAdd (x y : QEnc) : evalQ (qAdd x y) = evalQ x + evalQ y := by
  rw [← toRat_cast, toRat_qAdd, Rat.cast_add, toRat_cast, toRat_cast]

private lemma evalQ_qNeg (x : QEnc) : evalQ (qNeg x) = -evalQ x := by
  rw [← toRat_cast, toRat_qNeg, Rat.cast_neg, toRat_cast]

private lemma evalQ_qSub (x y : QEnc) : evalQ (qSub x y) = evalQ x - evalQ y := by
  rw [← toRat_cast, toRat_qSub, Rat.cast_sub, toRat_cast, toRat_cast]

private lemma evalQ_qMul (x y : QEnc) : evalQ (qMul x y) = evalQ x * evalQ y := by
  rw [← toRat_cast, toRat_qMul, Rat.cast_mul, toRat_cast, toRat_cast]

private lemma evalQ_qAbs (x : QEnc) : evalQ (qAbs x) = |evalQ x| := by
  rw [← toRat_cast, toRat_qAbs, Rat.cast_abs, toRat_cast]

private lemma evalQ_qZero : evalQ qZero = 0 := by simp [evalQ, qZero]
private lemma evalQ_qOne : evalQ qOne = 1 := by simp [evalQ, qOne]

private lemma qEqB_iff_evalQ (x y : QEnc) : qEqB x y = true ↔ evalQ x = evalQ y := by
  rw [qEqB_iff, ← toRat_cast, ← toRat_cast, Rat.cast_inj]

private lemma qLtB_iff_evalQ (x y : QEnc) : qLtB x y = true ↔ evalQ x < evalQ y := by
  rw [qLtB_iff, ← toRat_cast, ← toRat_cast, Rat.cast_lt]

private lemma primrec_qAdd : Primrec₂ qAdd := by
  unfold qAdd
  refine Primrec.pair ?_ ?_
  · exact primrec_int_add.comp
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
        (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))))
  · exact Primrec.nat_sub.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))
      (Primrec.const 1)

private lemma primrec_qNeg : Primrec qNeg :=
  Primrec.pair (primrec_int_neg.comp Primrec.fst) Primrec.snd

private lemma primrec_qSub : Primrec₂ qSub :=
  primrec_qAdd.comp Primrec.fst (primrec_qNeg.comp Primrec.snd)

private lemma primrec_qMul : Primrec₂ qMul := by
  unfold qMul
  refine Primrec.pair ?_ ?_
  · exact primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  · exact Primrec.nat_sub.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))
      (Primrec.const 1)

private lemma primrec_qAbs : Primrec qAbs :=
  Primrec.pair (primrec_int_ofNat.comp (primrec_int_natAbs.comp Primrec.fst)) Primrec.snd

private lemma primrec_qDiv : Primrec₂ qDiv := by
  unfold qDiv
  have hnum : Primrec₂ (fun x y : QEnc => x.1 * Int.ofNat (y.2 + 1)) :=
    primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))
  have hden : Primrec₂ (fun x y : QEnc => (x.2 + 1) * y.1.natAbs - 1) :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
        (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const 1)
  exact Primrec.ite
    (Primrec.eq.comp (primrec_int_isNeg.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
    (Primrec.pair (primrec_int_neg.comp hnum) hden)
    (Primrec.ite
      (Primrec.eq.comp (primrec_int_ltB.comp (Primrec.const (0 : ℤ)) (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.pair hnum hden)
      (Primrec.const qZero))

private lemma primrec_qEqB : Primrec₂ qEqB :=
  (Primrec.eq.comp
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))))).decide

private lemma primrec_qLtB : Primrec₂ qLtB :=
  primrec_int_ltB.comp
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))))

private lemma primrec_qIsPosSqB : Primrec qIsPosSqB := by
  unfold qIsPosSqB
  have hprod : Primrec (fun x : QEnc => x.1.natAbs * (x.2 + 1)) :=
    Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  have hsq : Primrec (fun x : QEnc =>
      decide (Nat.sqrt (x.1.natAbs * (x.2 + 1)) * Nat.sqrt (x.1.natAbs * (x.2 + 1)) =
        x.1.natAbs * (x.2 + 1))) :=
    (Primrec.eq.comp
      (Primrec.nat_mul.comp (Primrec.nat_sqrt.comp hprod) (Primrec.nat_sqrt.comp hprod))
      hprod).decide
  have hpos : Primrec (fun x : QEnc => decide (0 < x.1)) :=
    primrec_int_ltB.comp (Primrec.const (0 : ℤ)) Primrec.fst
  exact Primrec.ite (Primrec.eq.comp hpos (Primrec.const true)) hsq (Primrec.const false) |>.of_eq fun x => by
    cases decide (0 < x.1) <;> simp

private lemma primrec_qSqrt : Primrec qSqrt := by
  unfold qSqrt
  have hprod : Primrec (fun x : QEnc => x.1.natAbs * (x.2 + 1)) :=
    Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  exact Primrec.pair (primrec_int_ofNat.comp (Primrec.nat_sqrt.comp hprod)) Primrec.snd

/-! ### Section 3: Rational determinant and volume equality -/

private def tetEdgeQ (t : QTet) (i j : Fin 3) : QEnc :=
  qSub (t i.succ j) (t 0 j)

private def det3Q (a00 a01 a02 a10 a11 a12 a20 a21 a22 : QEnc) : QEnc :=
  qAdd
    (qSub
      (qMul a00 (qSub (qMul a11 a22) (qMul a12 a21)))
      (qMul a01 (qSub (qMul a10 a22) (qMul a12 a20))))
    (qMul a02 (qSub (qMul a10 a21) (qMul a11 a20)))

private def tetDetQ (t : QTet) : QEnc :=
  det3Q
    (tetEdgeQ t 0 0) (tetEdgeQ t 0 1) (tetEdgeQ t 0 2)
    (tetEdgeQ t 1 0) (tetEdgeQ t 1 1) (tetEdgeQ t 1 2)
    (tetEdgeQ t 2 0) (tetEdgeQ t 2 1) (tetEdgeQ t 2 2)

private lemma evalQ_tetDetQ (t : QTet) : evalQ (tetDetQ t) = tetDet (evalQTet t) := by
  unfold tetDetQ det3Q tetEdgeQ tetDet evalQTet
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, evalQ_qAdd, evalQ_qSub, evalQ_qMul]
  ring

private lemma primrec_tetEdgeQ (i j : Fin 3) : Primrec (fun t : QTet => tetEdgeQ t i j) :=
  primrec_qSub.comp
    (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i.succ)) (Primrec.const j))
    (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const 0)) (Primrec.const j))

private lemma primrec_tetDetQ : Primrec tetDetQ := by
  unfold tetDetQ det3Q
  have e := primrec_tetEdgeQ
  exact primrec_qAdd.comp
    (primrec_qSub.comp
      (primrec_qMul.comp (e 0 0) (primrec_qSub.comp (primrec_qMul.comp (e 1 1) (e 2 2)) (primrec_qMul.comp (e 1 2) (e 2 1))))
      (primrec_qMul.comp (e 0 1) (primrec_qSub.comp (primrec_qMul.comp (e 1 0) (e 2 2)) (primrec_qMul.comp (e 1 2) (e 2 0)))))
    (primrec_qMul.comp (e 0 2) (primrec_qSub.comp (primrec_qMul.comp (e 1 0) (e 2 1)) (primrec_qMul.comp (e 1 1) (e 2 0))))

private def polyVol6Q (P : List QTet) : QEnc :=
  P.foldl (fun acc t => qAdd acc (qAbs (tetDetQ t))) qZero

private lemma evalQ_polyVol6Q_aux (P : List QTet) (acc : QEnc) :
    evalQ (P.foldl (fun a t => qAdd a (qAbs (tetDetQ t))) acc) =
      evalQ acc + 6 * polyVol P := by
  induction P generalizing acc with
  | nil => simp [polyVol]
  | cons t ts ih =>
    rw [List.foldl_cons, ih, evalQ_qAdd, evalQ_qAbs, evalQ_tetDetQ]
    simp [polyVol, tetVol]
    ring

private lemma evalQ_polyVol6Q (P : List QTet) : evalQ (polyVol6Q P) = 6 * polyVol P := by
  rw [polyVol6Q, evalQ_polyVol6Q_aux, evalQ_qZero, zero_add]

private def polyVolEqB (P Q : List QTet) : Bool :=
  qEqB (polyVol6Q P) (polyVol6Q Q)

private lemma polyVolEqB_iff (P Q : List QTet) :
    polyVolEqB P Q = true ↔ polyVol P = polyVol Q := by
  rw [polyVolEqB, qEqB_iff_evalQ, evalQ_polyVol6Q, evalQ_polyVol6Q]
  constructor <;> intro h <;> linarith

private lemma primrec_polyVol6Q : Primrec polyVol6Q :=
  Primrec.list_foldl Primrec.id (Primrec.const qZero)
    (Primrec.to₂ <| primrec_qAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_qAbs.comp (primrec_tetDetQ.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_polyVolEqB : Primrec₂ polyVolEqB :=
  primrec_qEqB.comp (primrec_polyVol6Q.comp Primrec.fst) (primrec_polyVol6Q.comp Primrec.snd)

/-! ### Section 4: Fourier-Motzkin elimination and ValidPoly decider -/

private def fmStep {α : Type*} (add : α → α → α) (scale : QEnc → α → α)
    (L : List (QEnc × α)) : List α :=
  (L.filter (fun p => qEqB p.1 qZero)).map Prod.snd ++
  (L.filter (fun p => qLtB qZero p.1)).flatMap fun p =>
    (L.filter (fun q => qLtB q.1 qZero)).map fun q =>
      add (scale (qNeg q.1) p.2) (scale p.1 q.2)

private lemma exists_mem_max_real (L : List ℝ) (hL : L ≠ []) :
    ∃ m ∈ L, ∀ x ∈ L, x ≤ m := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, by simp⟩
    | cons b t' =>
      obtain ⟨m, hm, hmax⟩ := ih (by simp)
      by_cases hab : a ≤ m
      · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hab
        · exact hmax x hx'
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact (hmax x hx').trans (le_of_not_ge hab)

private lemma exists_mem_min_real (L : List ℝ) (hL : L ≠ []) :
    ∃ m ∈ L, ∀ x ∈ L, m ≤ x := by
  obtain ⟨m, hm, hmax⟩ := exists_mem_max_real (L.map Neg.neg) (by simp [hL])
  rw [List.mem_map] at hm
  obtain ⟨a, ha, rfl⟩ := hm
  refine ⟨a, ha, fun x hx => ?_⟩
  have := hmax (-x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  linarith

private lemma fmStep_iff {α : Type*} (eval : α → ℝ)
    (add : α → α → α) (scale : QEnc → α → α)
    (hadd : ∀ u v, eval (add u v) = eval u + eval v)
    (hscale : ∀ c u, eval (scale c u) = evalQ c * eval u)
    (L : List (QEnc × α)) :
    (∃ z : ℝ, ∀ p ∈ L, 0 < evalQ p.1 * z + eval p.2) ↔
    (∀ r ∈ fmStep add scale L, 0 < eval r) := by
  constructor
  · rintro ⟨z, hz⟩ r hr
    simp only [fmStep, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at hr
    rcases hr with ⟨⟨c, u⟩, ⟨hmem, hcz⟩, rfl⟩ | ⟨⟨cp, up⟩, ⟨hpmem, hcp⟩, ⟨cq, uq⟩, ⟨hqmem, hcq⟩, rfl⟩
    · rw [qEqB_iff_evalQ, evalQ_qZero] at hcz
      have h := hz (c, u) hmem
      simpa [hcz] using h
    · rw [qLtB_iff_evalQ, evalQ_qZero] at hcp hcq
      have hp := hz (cp, up) hpmem
      have hq := hz (cq, uq) hqmem
      rw [hadd, hscale, hscale, evalQ_qNeg]
      nlinarith
  · intro h
    have hzero : ∀ p ∈ L, evalQ p.1 = 0 → 0 < eval p.2 := by
      intro p hp hc
      apply h p.2
      simp only [fmStep, List.mem_append, List.mem_map, List.mem_filter]
      left
      exact ⟨p, ⟨hp, (qEqB_iff_evalQ _ _).mpr (by rw [evalQ_qZero]; exact hc)⟩, rfl⟩
    have hpair : ∀ p ∈ L, 0 < evalQ p.1 → ∀ q ∈ L, evalQ q.1 < 0 →
        -(eval p.2) / evalQ p.1 < -(eval q.2) / evalQ q.1 := by
      intro p hp hcp q hq hcq
      have hr : 0 < eval (add (scale (qNeg q.1) p.2) (scale p.1 q.2)) := by
        apply h
        simp only [fmStep, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
        right
        exact ⟨p, ⟨hp, (qLtB_iff_evalQ _ _).mpr (by rw [evalQ_qZero]; exact hcp)⟩,
          q, ⟨hq, (qLtB_iff_evalQ _ _).mpr (by rw [evalQ_qZero]; exact hcq)⟩, rfl⟩
      rw [hadd, hscale, hscale, evalQ_qNeg] at hr
      have hqneg : 0 < -evalQ q.1 := by linarith
      have h1 : -(eval q.2) / evalQ q.1 = eval q.2 / (-evalQ q.1) := by field_simp
      rw [h1, div_lt_div_iff₀ hcp hqneg]
      linarith
    let posL := (L.filter (fun p => qLtB qZero p.1)).map (fun p => -(eval p.2) / evalQ p.1)
    let negL := (L.filter (fun q => qLtB q.1 qZero)).map (fun q => -(eval q.2) / evalQ q.1)
    have hpos_mem : ∀ p ∈ L, 0 < evalQ p.1 → -(eval p.2) / evalQ p.1 ∈ posL := by
      intro p hp hcp
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, (qLtB_iff_evalQ _ _).mpr (by rw [evalQ_qZero]; exact hcp)⟩, rfl⟩
    have hneg_mem : ∀ q ∈ L, evalQ q.1 < 0 → -(eval q.2) / evalQ q.1 ∈ negL := by
      intro q hq hcq
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, (qLtB_iff_evalQ _ _).mpr (by rw [evalQ_qZero]; exact hcq)⟩, rfl⟩
    have finish (z : ℝ)
        (hlo : ∀ p ∈ L, 0 < evalQ p.1 → -(eval p.2) / evalQ p.1 < z)
        (hhi : ∀ q ∈ L, evalQ q.1 < 0 → z < -(eval q.2) / evalQ q.1) :
        ∃ z : ℝ, ∀ p ∈ L, 0 < evalQ p.1 * z + eval p.2 := by
      refine ⟨z, fun p hp => ?_⟩
      rcases lt_trichotomy (evalQ p.1) 0 with hneg | hz0 | hpos
      · have h1 := hhi p hp hneg
        have hqneg : 0 < -evalQ p.1 := by linarith
        have h2 : -(eval p.2) / evalQ p.1 = eval p.2 / (-evalQ p.1) := by field_simp
        rw [h2, lt_div_iff₀ hqneg] at h1
        linarith
      · rw [hz0, zero_mul, zero_add]
        exact hzero p hp hz0
      · have h1 := hlo p hp hpos
        rw [div_lt_iff₀ hpos] at h1
        linarith
    by_cases hp0 : posL = []
    · by_cases hn0 : negL = []
      · exact finish 0
          (fun p hp hcp => absurd (hpos_mem p hp hcp) (by simp [hp0]))
          (fun q hq hcq => absurd (hneg_mem q hq hcq) (by simp [hn0]))
      · obtain ⟨u, _, hmin⟩ := exists_mem_min_real negL hn0
        exact finish (u - 1)
          (fun p hp hcp => absurd (hpos_mem p hp hcp) (by simp [hp0]))
          (fun q hq hcq => by linarith [hmin _ (hneg_mem q hq hcq)])
    · by_cases hn0 : negL = []
      · obtain ⟨l, _, hmax⟩ := exists_mem_max_real posL hp0
        exact finish (l + 1)
          (fun p hp hcp => by linarith [hmax _ (hpos_mem p hp hcp)])
          (fun q hq hcq => absurd (hneg_mem q hq hcq) (by simp [hn0]))
      · obtain ⟨l, hl, hmax⟩ := exists_mem_max_real posL hp0
        obtain ⟨u, hu, hmin⟩ := exists_mem_min_real negL hn0
        rw [List.mem_map] at hl hu
        obtain ⟨p0, hp0', rfl⟩ := hl
        obtain ⟨q0, hq0', rfl⟩ := hu
        rw [List.mem_filter] at hp0' hq0'
        have hcp0 : 0 < evalQ p0.1 := by
          have := (qLtB_iff_evalQ _ _).mp hp0'.2
          rwa [evalQ_qZero] at this
        have hcq0 : evalQ q0.1 < 0 := by
          have := (qLtB_iff_evalQ _ _).mp hq0'.2
          rwa [evalQ_qZero] at this
        have hlu := hpair p0 hp0'.1 hcp0 q0 hq0'.1 hcq0
        exact finish ((-(eval p0.2) / evalQ p0.1 + -(eval q0.2) / evalQ q0.1) / 2)
          (fun p hp hcp => by linarith [hmax _ (hpos_mem p hp hcp)])
          (fun q hq hcq => by linarith [hmin _ (hneg_mem q hq hcq)])

private lemma primrec_fmStep {α : Type*} [Primcodable α]
    {add : α → α → α} {scale : QEnc → α → α}
    (hadd : Primrec₂ add) (hscale : Primrec₂ scale) :
    Primrec (fmStep add scale) := by
  unfold fmStep
  have hzero : Primrec (fun L : List (QEnc × α) => (L.filter (fun p => qEqB p.1 qZero)).map Prod.snd) :=
    Primrec.list_map
      (primrec_list_filter_bool (primrec_qEqB.comp Primrec.fst (Primrec.const qZero)))
      (Primrec.snd.comp Primrec.snd)
  have hpos : Primrec (fun L : List (QEnc × α) => L.filter (fun p => qLtB qZero p.1)) :=
    primrec_list_filter_bool (primrec_qLtB.comp (Primrec.const qZero) Primrec.fst)
  have hneg : Primrec (fun L : List (QEnc × α) => L.filter (fun q => qLtB q.1 qZero)) :=
    primrec_list_filter_bool (primrec_qLtB.comp Primrec.fst (Primrec.const qZero))
  have hinner : Primrec₂ (fun (lp : List (QEnc × α) × (QEnc × α)) (q : QEnc × α) =>
      add (scale (qNeg q.1) lp.2.2) (scale lp.2.1 q.2)) :=
    Primrec.to₂ <| hadd.comp
      (hscale.comp (primrec_qNeg.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (hscale.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  have hmap : Primrec₂ (fun (L : List (QEnc × α)) (p : QEnc × α) =>
      (L.filter (fun q => qLtB q.1 qZero)).map fun q =>
        add (scale (qNeg q.1) p.2) (scale p.1 q.2)) :=
    Primrec.to₂ <| Primrec.list_map
      (hneg.comp (Primrec.fst (α := List (QEnc × α)) (β := QEnc × α))) hinner
  have hpairs : Primrec (fun L : List (QEnc × α) =>
      (L.filter (fun p => qLtB qZero p.1)).flatMap fun p =>
        (L.filter (fun q => qLtB q.1 qZero)).map fun q =>
          add (scale (qNeg q.1) p.2) (scale p.1 q.2)) :=
    Primrec.list_flatMap hpos hmap
  exact Primrec.list_append.comp hzero hpairs

private abbrev Ineq0 := QEnc
private abbrev Ineq1 := QEnc × Ineq0
private abbrev Ineq2 := QEnc × Ineq1
private abbrev Ineq3 := QEnc × Ineq2

private def add1 (u v : Ineq1) : Ineq1 := (qAdd u.1 v.1, qAdd u.2 v.2)
private def scale1 (c : QEnc) (u : Ineq1) : Ineq1 := (qMul c u.1, qMul c u.2)
private def add2 (u v : Ineq2) : Ineq2 := (qAdd u.1 v.1, add1 u.2 v.2)
private def scale2 (c : QEnc) (u : Ineq2) : Ineq2 := (qMul c u.1, scale1 c u.2)

private lemma primrec_add1 : Primrec₂ add1 :=
  Primrec.pair
    (primrec_qAdd.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec_qAdd.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private lemma primrec_scale1 : Primrec₂ scale1 :=
  Primrec.pair
    (primrec_qMul.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (primrec_qMul.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

private lemma primrec_add2 : Primrec₂ add2 :=
  Primrec.pair
    (primrec_qAdd.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec_add1.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private lemma primrec_scale2 : Primrec₂ scale2 :=
  Primrec.pair
    (primrec_qMul.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (primrec_scale1.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

private def fmSat3B (L : List Ineq3) : Bool :=
  let L2 := fmStep add2 scale2 L
  let L1 := fmStep add1 scale1 L2
  let L0 := fmStep qAdd qMul L1
  L0.all (fun d => qLtB qZero d)

private lemma primrec_fmSat3B : Primrec fmSat3B := by
  unfold fmSat3B
  have h1 : Primrec (fun L : List Ineq3 =>
      fmStep qAdd qMul (fmStep add1 scale1 (fmStep add2 scale2 L))) :=
    (primrec_fmStep primrec_qAdd primrec_qMul).comp
      ((primrec_fmStep primrec_add1 primrec_scale1).comp
        (primrec_fmStep primrec_add2 primrec_scale2))
  have hp : Primrec₂ (fun (_ : List Ineq3) (d : QEnc) => qLtB qZero d) :=
    Primrec.to₂ (primrec_qLtB.comp (Primrec.const (α := List Ineq3 × QEnc) qZero)
      (Primrec.snd (α := List Ineq3) (β := QEnc)))
  exact primrec_list_all_bool h1 hp

private lemma fmSat3B_iff (L : List Ineq3) :
    fmSat3B L = true ↔
      ∃ x : R3, ∀ p ∈ L,
        0 < evalQ p.1 * x 0 + evalQ p.2.1 * x 1 + evalQ p.2.2.1 * x 2 + evalQ p.2.2.2 := by
  have step0 (L0 : List Ineq0) :
      L0.all (fun d => qLtB qZero d) = true ↔ ∀ d ∈ L0, 0 < evalQ d := by
    rw [List.all_eq_true]
    constructor <;> intro h d hd
    · have := (qLtB_iff_evalQ _ _).mp (h d hd)
      rwa [evalQ_qZero] at this
    · exact (qLtB_iff_evalQ _ _).mpr (by rw [evalQ_qZero]; exact h d hd)
  have step1 (L1 : List Ineq1) :
      (∃ z : ℝ, ∀ p ∈ L1, 0 < evalQ p.1 * z + evalQ p.2) ↔
      (∀ d ∈ fmStep qAdd qMul L1, 0 < evalQ d) :=
    fmStep_iff evalQ qAdd qMul evalQ_qAdd evalQ_qMul L1
  unfold fmSat3B
  rw [step0, ← step1]
  have h12 :
      (∃ x2 : ℝ, ∀ p ∈ fmStep add1 scale1 (fmStep add2 scale2 L), 0 < evalQ p.1 * x2 + evalQ p.2) ↔
      (∃ x1 x2 : ℝ, ∀ p ∈ fmStep add2 scale2 L,
        0 < evalQ p.1 * x1 + (evalQ p.2.1 * x2 + evalQ p.2.2)) := by
    constructor
    · rintro ⟨x2, hx2⟩
      have hfm := (fmStep_iff (fun r : Ineq1 => evalQ r.1 * x2 + evalQ r.2) add1 scale1
        (fun u v => by simp [add1, evalQ_qAdd]; ring)
        (fun c u => by simp [scale1, evalQ_qMul]; ring) (fmStep add2 scale2 L)).mpr hx2
      obtain ⟨x1, hx1⟩ := hfm
      exact ⟨x1, x2, hx1⟩
    · rintro ⟨x1, x2, hx⟩
      refine ⟨x2, (fmStep_iff (fun r : Ineq1 => evalQ r.1 * x2 + evalQ r.2) add1 scale1
        (fun u v => by simp [add1, evalQ_qAdd]; ring)
        (fun c u => by simp [scale1, evalQ_qMul]; ring) (fmStep add2 scale2 L)).mp ⟨x1, hx⟩⟩
  rw [h12]
  have h23 :
      (∃ x1 x2 : ℝ, ∀ p ∈ fmStep add2 scale2 L,
        0 < evalQ p.1 * x1 + (evalQ p.2.1 * x2 + evalQ p.2.2)) ↔
      (∃ x0 x1 x2 : ℝ, ∀ p ∈ L,
        0 < evalQ p.1 * x0 + (evalQ p.2.1 * x1 + (evalQ p.2.2.1 * x2 + evalQ p.2.2.2))) := by
    constructor
    · rintro ⟨x1, x2, hx⟩
      have hfm := (fmStep_iff (fun r : Ineq2 => evalQ r.1 * x1 + (evalQ r.2.1 * x2 + evalQ r.2.2)) add2 scale2
        (fun u v => by simp [add2, add1, evalQ_qAdd]; ring)
        (fun c u => by simp [scale2, scale1, evalQ_qMul]; ring) L).mpr hx
      obtain ⟨x0, hx0⟩ := hfm
      exact ⟨x0, x1, x2, hx0⟩
    · rintro ⟨x0, x1, x2, hx⟩
      refine ⟨x1, x2, (fmStep_iff (fun r : Ineq2 => evalQ r.1 * x1 + (evalQ r.2.1 * x2 + evalQ r.2.2)) add2 scale2
        (fun u v => by simp [add2, add1, evalQ_qAdd]; ring)
        (fun c u => by simp [scale2, scale1, evalQ_qMul]; ring) L).mp ⟨x0, hx⟩⟩
  rw [h23]
  constructor
  · rintro ⟨x0, x1, x2, hx⟩
    refine ⟨![x0, x1, x2], fun p hp => ?_⟩
    simpa [add_assoc] using hx p hp
  · rintro ⟨x, hx⟩
    refine ⟨x 0, x 1, x 2, fun p hp => ?_⟩
    simpa [add_assoc] using hx p hp

private def cofMat (M : Fin 3 → Fin 3 → QEnc) : Fin 3 → Fin 3 → QEnc
  | 0, 0 => qSub (qMul (M 1 1) (M 2 2)) (qMul (M 1 2) (M 2 1))
  | 0, 1 => qNeg (qSub (qMul (M 1 0) (M 2 2)) (qMul (M 1 2) (M 2 0)))
  | 0, 2 => qSub (qMul (M 1 0) (M 2 1)) (qMul (M 1 1) (M 2 0))
  | 1, 0 => qNeg (qSub (qMul (M 0 1) (M 2 2)) (qMul (M 0 2) (M 2 1)))
  | 1, 1 => qSub (qMul (M 0 0) (M 2 2)) (qMul (M 0 2) (M 2 0))
  | 1, 2 => qNeg (qSub (qMul (M 0 0) (M 2 1)) (qMul (M 0 1) (M 2 0)))
  | 2, 0 => qSub (qMul (M 0 1) (M 1 2)) (qMul (M 0 2) (M 1 1))
  | 2, 1 => qNeg (qSub (qMul (M 0 0) (M 1 2)) (qMul (M 0 2) (M 1 0)))
  | 2, 2 => qSub (qMul (M 0 0) (M 1 1)) (qMul (M 0 1) (M 1 0))

private def qSign (q : QEnc) : QEnc :=
  if qLtB qZero q then qOne else qNeg qOne

private def tetHalfspaces (t : QTet) : List Ineq3 :=
  let M := tetEdgeQ t
  let A := cofMat M
  let s := qSign (tetDetQ t)
  let mkRow (k : Fin 3) : Ineq3 :=
    let a0 := qMul s (A k 0)
    let a1 := qMul s (A k 1)
    let a2 := qMul s (A k 2)
    let b := qNeg (qAdd (qAdd (qMul a0 (t 0 0)) (qMul a1 (t 0 1))) (qMul a2 (t 0 2)))
    (a0, a1, a2, b)
  let r0 := mkRow 0
  let r1 := mkRow 1
  let r2 := mkRow 2
  let r3 : Ineq3 :=
    (qNeg (qAdd (qAdd r0.1 r1.1) r2.1),
     qNeg (qAdd (qAdd r0.2.1 r1.2.1) r2.2.1),
     qNeg (qAdd (qAdd r0.2.2.1 r1.2.2.1) r2.2.2.1),
     qSub (qMul s (tetDetQ t)) (qAdd (qAdd r0.2.2.2 r1.2.2.2) r2.2.2.2))
  [r0, r1, r2, r3]

private lemma primrec_tetHalfspaces : Primrec tetHalfspaces := by
  unfold tetHalfspaces
  have hM := primrec_tetEdgeQ
  have hA : ∀ k j : Fin 3, Primrec (fun t : QTet => cofMat (tetEdgeQ t) k j) := by
    intro k j
    fin_cases k <;> fin_cases j <;> simp only [cofMat]
    · exact primrec_qSub.comp (primrec_qMul.comp (hM 1 1) (hM 2 2)) (primrec_qMul.comp (hM 1 2) (hM 2 1))
    · exact primrec_qNeg.comp (primrec_qSub.comp (primrec_qMul.comp (hM 1 0) (hM 2 2)) (primrec_qMul.comp (hM 1 2) (hM 2 0)))
    · exact primrec_qSub.comp (primrec_qMul.comp (hM 1 0) (hM 2 1)) (primrec_qMul.comp (hM 1 1) (hM 2 0))
    · exact primrec_qNeg.comp (primrec_qSub.comp (primrec_qMul.comp (hM 0 1) (hM 2 2)) (primrec_qMul.comp (hM 0 2) (hM 2 1)))
    · exact primrec_qSub.comp (primrec_qMul.comp (hM 0 0) (hM 2 2)) (primrec_qMul.comp (hM 0 2) (hM 2 0))
    · exact primrec_qNeg.comp (primrec_qSub.comp (primrec_qMul.comp (hM 0 0) (hM 2 1)) (primrec_qMul.comp (hM 0 1) (hM 2 0)))
    · exact primrec_qSub.comp (primrec_qMul.comp (hM 0 1) (hM 1 2)) (primrec_qMul.comp (hM 0 2) (hM 1 1))
    · exact primrec_qNeg.comp (primrec_qSub.comp (primrec_qMul.comp (hM 0 0) (hM 1 2)) (primrec_qMul.comp (hM 0 2) (hM 1 0)))
    · exact primrec_qSub.comp (primrec_qMul.comp (hM 0 0) (hM 1 1)) (primrec_qMul.comp (hM 0 1) (hM 1 0))
  have hs : Primrec (fun t : QTet => qSign (tetDetQ t)) :=
    Primrec.ite (Primrec.eq.comp (primrec_qLtB.comp (Primrec.const qZero) primrec_tetDetQ) (Primrec.const true))
      (Primrec.const qOne) (Primrec.const (qNeg qOne))
  have ht0 (j : Fin 3) : Primrec (fun t : QTet => t 0 j) :=
    Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const 0)) (Primrec.const j)
  have hrow (k : Fin 3) : Primrec (fun t : QTet =>
      let a0 := qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 0)
      let a1 := qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 1)
      let a2 := qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 2)
      let b := qNeg (qAdd (qAdd (qMul a0 (t 0 0)) (qMul a1 (t 0 1))) (qMul a2 (t 0 2)))
      ((a0, a1, a2, b) : Ineq3)) := by
    have ha0 := primrec_qMul.comp hs (hA k 0)
    have ha1 := primrec_qMul.comp hs (hA k 1)
    have ha2 := primrec_qMul.comp hs (hA k 2)
    have hb := primrec_qNeg.comp (primrec_qAdd.comp
      (primrec_qAdd.comp (primrec_qMul.comp ha0 (ht0 0)) (primrec_qMul.comp ha1 (ht0 1)))
      (primrec_qMul.comp ha2 (ht0 2)))
    exact Primrec.pair ha0 (Primrec.pair ha1 (Primrec.pair ha2 hb))
  have hr0 := hrow 0
  have hr1 := hrow 1
  have hr2 := hrow 2
  have hr3 : Primrec (fun t : QTet =>
      let r0 := (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 0),
        qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 1),
        qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 2),
        qNeg (qAdd (qAdd (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 0)) (t 0 0))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 1)) (t 0 1)))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 2)) (t 0 2))))
      let r1 := (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 0),
        qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 1),
        qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 2),
        qNeg (qAdd (qAdd (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 0)) (t 0 0))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 1)) (t 0 1)))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 2)) (t 0 2))))
      let r2 := (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 0),
        qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 1),
        qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 2),
        qNeg (qAdd (qAdd (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 0)) (t 0 0))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 1)) (t 0 1)))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 2)) (t 0 2))))
      ((qNeg (qAdd (qAdd r0.1 r1.1) r2.1),
        qNeg (qAdd (qAdd r0.2.1 r1.2.1) r2.2.1),
        qNeg (qAdd (qAdd r0.2.2.1 r1.2.2.1) r2.2.2.1),
        qSub (qMul (qSign (tetDetQ t)) (tetDetQ t)) (qAdd (qAdd r0.2.2.2 r1.2.2.2) r2.2.2.2)) : Ineq3)) := by
    refine Primrec.pair ?_ (Primrec.pair ?_ (Primrec.pair ?_ ?_))
    · exact primrec_qNeg.comp (primrec_qAdd.comp (primrec_qAdd.comp (Primrec.fst.comp hr0) (Primrec.fst.comp hr1)) (Primrec.fst.comp hr2))
    · exact primrec_qNeg.comp (primrec_qAdd.comp (primrec_qAdd.comp (Primrec.fst.comp (Primrec.snd.comp hr0)) (Primrec.fst.comp (Primrec.snd.comp hr1))) (Primrec.fst.comp (Primrec.snd.comp hr2)))
    · exact primrec_qNeg.comp (primrec_qAdd.comp (primrec_qAdd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr0))) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr1)))) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr2))))
    · exact primrec_qSub.comp (primrec_qMul.comp hs primrec_tetDetQ)
        (primrec_qAdd.comp (primrec_qAdd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hr0))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hr1)))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hr2))))
  exact Primrec.list_cons.comp hr0 (Primrec.list_cons.comp hr1 (Primrec.list_cons.comp hr2 (Primrec.list_cons.comp hr3 (Primrec.const []))))

private lemma interior_stdSimplex :
    interior {w : R3 | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ w 0 + w 1 + w 2 ≤ 1} =
      {w : R3 | 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ w 0 + w 1 + w 2 < 1} := by
  let S : Set R3 := {w | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ w 0 + w 1 + w 2 ≤ 1}
  let U : Set R3 := {w | 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ w 0 + w 1 + w 2 < 1}
  change interior S = U
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    replace hball : Metric.ball w ε ⊆ S := hball.trans interior_subset
    have hcoord (k : Fin 3) : 0 < w k := by
      let w' : R3 := Function.update w k (w k - ε / 2)
      have hdist : dist w' w < ε := by
        rw [dist_pi_lt_iff hε]
        intro i
        by_cases hik : i = k
        · subst hik; simp [w', abs_of_pos hε]; linarith
        · simp [w', hik, hε]
      have hmem := hball hdist
      have hge : 0 ≤ w' k := by
        fin_cases k
        · exact hmem.1
        · exact hmem.2.1
        · exact hmem.2.2.1
      simp only [w', Function.update_self] at hge
      linarith
    have hsum : w 0 + w 1 + w 2 < 1 := by
      let w' : R3 := fun i => w i + ε / 2
      have hdist : dist w' w < ε := by
        rw [dist_pi_lt_iff hε]
        intro i
        simp [w', abs_of_pos hε]
        linarith
      have hmem := hball hdist
      have hle := hmem.2.2.2
      dsimp only [w'] at hle
      linarith
    exact ⟨hcoord 0, hcoord 1, hcoord 2, hsum⟩
  · apply interior_maximal
    · intro w hw
      exact ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
    · have h0 : IsOpen {w : R3 | (0 : ℝ) < w 0} := isOpen_lt continuous_const (continuous_apply 0)
      have h1 : IsOpen {w : R3 | (0 : ℝ) < w 1} := isOpen_lt continuous_const (continuous_apply 1)
      have h2 : IsOpen {w : R3 | (0 : ℝ) < w 2} := isOpen_lt continuous_const (continuous_apply 2)
      have h3 : IsOpen {w : R3 | w 0 + w 1 + w 2 < (1 : ℝ)} :=
        isOpen_lt (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)) continuous_const
      exact h0.inter (h1.inter (h2.inter h3))

private lemma mem_interior_tetSet_iff (t : QTet) (hdet : tetDet (evalQTet t) ≠ 0) (x : R3) :
    x ∈ interior (tetSet (evalQTet t)) ↔
      ∀ p ∈ tetHalfspaces t,
        0 < evalQ p.1 * x 0 + evalQ p.2.1 * x 1 + evalQ p.2.2.1 * x 2 + evalQ p.2.2.2 := by
  let te := evalQTet t
  let D : ℝ := tetDet te
  have hD : D ≠ 0 := hdet
  let M : Fin 3 → Fin 3 → ℝ := fun i j => te i.succ j - te 0 j
  let A : Fin 3 → Fin 3 → ℝ := fun i j => evalQ (cofMat (tetEdgeQ t) i j)
  have hM_eq (i j : Fin 3) : evalQ (tetEdgeQ t i j) = M i j := by
    simp [tetEdgeQ, evalQ_qSub, M, te, evalQTet]
  have hAM (i k : Fin 3) :
      ∑ j : Fin 3, A i j * M k j = if i = k then D else 0 := by
    have hD' : D = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
        M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
        M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
      dsimp only [D, tetDet]
      rw [Matrix.det_fin_three]
      simp [M]; ring
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [A, cofMat, evalQ_qSub, evalQ_qMul, evalQ_qNeg, hM_eq, hD'] <;> ring
  have hMA (i k : Fin 3) :
      ∑ j : Fin 3, M j i * A j k = if i = k then D else 0 := by
    have hD' : D = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
        M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
        M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
      dsimp only [D, tetDet]
      rw [Matrix.det_fin_three]
      simp [M]; ring
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [A, cofMat, evalQ_qSub, evalQ_qMul, evalQ_qNeg, hM_eq, hD'] <;> ring
  let φFun : R3 → R3 := fun w j => te 0 j + ∑ i : Fin 3, w i * M i j
  let φInv : R3 → R3 := fun y i => (∑ j : Fin 3, A i j * (y j - te 0 j)) / D
  have hleft : Function.LeftInverse φInv φFun := by
    intro w
    ext i
    simp only [φInv, φFun, add_sub_cancel_left]
    have hsum : ∑ j : Fin 3, A i j * ∑ k : Fin 3, w k * M k j = w i * D := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ k : Fin 3, ∑ j : Fin 3, A i j * (w k * M k j)
          = ∑ k : Fin 3, w k * ∑ j : Fin 3, A i j * M k j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k : Fin 3, w k * (if i = k then D else 0) := by
              refine Finset.sum_congr rfl fun k _ => by rw [hAM]
        _ = w i * D := by simp
    rw [hsum, mul_div_cancel_right₀ _ hD]
  have hright : Function.RightInverse φInv φFun := by
    intro y
    ext j
    simp only [φInv, φFun]
    have hsum : ∑ i : Fin 3, ((∑ k : Fin 3, A i k * (y k - te 0 k)) / D) * M i j = y j - te 0 j := by
      have : ∑ i : Fin 3, ((∑ k : Fin 3, A i k * (y k - te 0 k)) / D) * M i j =
          (∑ k : Fin 3, (y k - te 0 k) * (∑ i : Fin 3, M i j * A i k)) / D := by
        have hstep : ∀ i : Fin 3, ((∑ k : Fin 3, A i k * (y k - te 0 k)) / D) * M i j =
            (∑ k : Fin 3, (y k - te 0 k) * (M i j * A i k)) / D := by
          intro i
          rw [div_mul_eq_mul_div, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hstep]
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      rw [this]
      simp_rw [hMA]
      simp [mul_div_cancel_right₀ _ hD]
    rw [hsum, add_sub_cancel]
  have hφCont : Continuous φFun :=
    continuous_pi fun j => continuous_const.add <|
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hψCont : Continuous φInv :=
    continuous_pi fun i =>
      (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).sub continuous_const)).div_const D
  let φ : R3 ≃ₜ R3 :=
    { toFun := φFun
      invFun := φInv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hφCont
      continuous_invFun := hψCont }
  let S : Set R3 := {w | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ w 0 + w 1 + w 2 ≤ 1}
  have htet : tetSet te = φ '' S := by
    apply Set.Subset.antisymm
    · apply convexHull_min
      · rintro _ ⟨k, rfl⟩
        fin_cases k
        · refine ⟨![0, 0, 0], by simp [S], ?_⟩
          ext j; simp [φ, φFun, Fin.sum_univ_three]
        · refine ⟨![1, 0, 0], by simp [S], ?_⟩
          ext j; simp [φ, φFun, Fin.sum_univ_three, M]
        · refine ⟨![0, 1, 0], by simp [S], ?_⟩
          ext j; simp [φ, φFun, Fin.sum_univ_three, M]
        · refine ⟨![0, 0, 1], by simp [S], ?_⟩
          ext j; simp [φ, φFun, Fin.sum_univ_three, M]
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
        refine ⟨a • u + b • v, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hu.1, hv.1]
          · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hu.2.1, hv.2.1]
          · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hu.2.2.1, hv.2.2.1]
          · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hu.2.2.2, hv.2.2.2]
        · ext j
          change φFun (a • u + b • v) j = a * φFun u j + b * φFun v j
          simp only [φFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          linear_combination -(te 0 j) * hab
    · rintro _ ⟨w, hw, rfl⟩
      have hconv : Convex ℝ (convexHull ℝ (Set.range te)) := convex_convexHull ℝ _
      let c : Fin 4 → ℝ := ![1 - w 0 - w 1 - w 2, w 0, w 1, w 2]
      have hmem := hconv.sum_mem (t := Finset.univ) (w := c) (z := te)
        (fun i _ => by fin_cases i <;> simp [c] <;> linarith [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2])
        (by simp [Fin.sum_univ_four, c]; ring)
        (fun i _ => subset_convexHull ℝ (Set.range te) ⟨i, rfl⟩)
      have heq : ∑ i : Fin 4, c i • te i = φ w := by
        ext j
        simp [Fin.sum_univ_four, Fin.sum_univ_three, c, φ, φFun, M]
        ring
      rwa [heq] at hmem
  have hint : x ∈ interior (tetSet te) ↔
      0 < φInv x 0 ∧ 0 < φInv x 1 ∧ 0 < φInv x 2 ∧ φInv x 0 + φInv x 1 + φInv x 2 < 1 := by
    rw [htet, ← φ.image_interior, interior_stdSimplex]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : φInv (φ w) = w := hleft w
      simpa [this] using hw
    · intro hx
      exact ⟨φInv x, hx, hright x⟩
  rw [hint]
  have hs_val : evalQ (qSign (tetDetQ t)) * D > 0 := by
    unfold qSign
    split_ifs with hlt
    · rw [qLtB_iff_evalQ, evalQ_qZero, evalQ_tetDetQ] at hlt
      rw [evalQ_qOne, one_mul]; exact hlt
    · have hle : D ≤ 0 := by
        by_contra hgt
        push Not at hgt
        exact hlt ((qLtB_iff_evalQ _ _).mpr (by rw [evalQ_qZero, evalQ_tetDetQ]; exact hgt))
      have hneg : D < 0 := lt_of_le_of_ne hle hD
      rw [evalQ_qNeg, evalQ_qOne]; linarith
  have hs_mul_div (v : ℝ) : 0 < v / D ↔ 0 < evalQ (qSign (tetDetQ t)) * v := by
    have h1 : evalQ (qSign (tetDetQ t)) * v = (evalQ (qSign (tetDetQ t)) * D) * (v / D) := by
      field_simp [hD]
    rw [h1]
    exact (mul_pos_iff_of_pos_left hs_val).symm
  have hrow_eq (k : Fin 3) :
      evalQ (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 0)) * x 0 +
      evalQ (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 1)) * x 1 +
      evalQ (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 2)) * x 2 +
      evalQ (qNeg (qAdd (qAdd
        (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 0)) (t 0 0))
        (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 1)) (t 0 1)))
        (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) k 2)) (t 0 2)))) =
      evalQ (qSign (tetDetQ t)) * (∑ j : Fin 3, A k j * (x j - te 0 j)) := by
    simp only [evalQ_qMul, evalQ_qNeg, evalQ_qAdd, Fin.sum_univ_three, A, te, evalQTet]
    ring
  simp only [tetHalfspaces, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [hrow_eq 0, hrow_eq 1, hrow_eq 2]
  have h3_eq :
      evalQ (qNeg (qAdd (qAdd
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 0))
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 0)))
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 0)))) * x 0 +
      evalQ (qNeg (qAdd (qAdd
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 1))
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 1)))
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 1)))) * x 1 +
      evalQ (qNeg (qAdd (qAdd
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 2))
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 2)))
        (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 2)))) * x 2 +
      evalQ (qSub (qMul (qSign (tetDetQ t)) (tetDetQ t)) (qAdd (qAdd
        (qNeg (qAdd (qAdd
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 0)) (t 0 0))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 1)) (t 0 1)))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 0 2)) (t 0 2))))
        (qNeg (qAdd (qAdd
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 0)) (t 0 0))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 1)) (t 0 1)))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 1 2)) (t 0 2)))))
        (qNeg (qAdd (qAdd
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 0)) (t 0 0))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 1)) (t 0 1)))
          (qMul (qMul (qSign (tetDetQ t)) (cofMat (tetEdgeQ t) 2 2)) (t 0 2)))))) =
      evalQ (qSign (tetDetQ t)) * (D - ((∑ j : Fin 3, A 0 j * (x j - te 0 j)) +
        (∑ j : Fin 3, A 1 j * (x j - te 0 j)) + (∑ j : Fin 3, A 2 j * (x j - te 0 j)))) := by
    simp only [evalQ_qNeg, evalQ_qAdd, evalQ_qSub, evalQ_qMul, evalQ_tetDetQ, Fin.sum_univ_three,
      D, A, te, evalQTet]
    ring
  rw [h3_eq]
  have hsum_iff : φInv x 0 + φInv x 1 + φInv x 2 < 1 ↔
      0 < evalQ (qSign (tetDetQ t)) * (D - ((∑ j : Fin 3, A 0 j * (x j - te 0 j)) +
        (∑ j : Fin 3, A 1 j * (x j - te 0 j)) + (∑ j : Fin 3, A 2 j * (x j - te 0 j)))) := by
    have : 1 - (φInv x 0 + φInv x 1 + φInv x 2) =
        (D - ((∑ j : Fin 3, A 0 j * (x j - te 0 j)) +
          (∑ j : Fin 3, A 1 j * (x j - te 0 j)) + (∑ j : Fin 3, A 2 j * (x j - te 0 j)))) / D := by
      dsimp only [φInv]
      field_simp [hD]
    rw [← sub_pos, this, hs_mul_div]
  simp only [φInv, hs_mul_div] at hsum_iff ⊢
  exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h2, hsum_iff.mp h3⟩,
    fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h2, hsum_iff.mpr h3⟩⟩

private def disjointIntB (t₁ t₂ : QTet) : Bool :=
  !(fmSat3B (tetHalfspaces t₁ ++ tetHalfspaces t₂))

private lemma disjointIntB_iff (t₁ t₂ : QTet)
    (h₁ : tetDet (evalQTet t₁) ≠ 0) (h₂ : tetDet (evalQTet t₂) ≠ 0) :
    disjointIntB t₁ t₂ = true ↔
      Disjoint (interior (tetSet (evalQTet t₁))) (interior (tetSet (evalQTet t₂))) := by
  rw [disjointIntB, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, fmSat3B_iff,
    Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x ⟨hx1, hx2⟩
    refine h ⟨x, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact (mem_interior_tetSet_iff t₁ h₁ x).mp hx1 p hp1
    · exact (mem_interior_tetSet_iff t₂ h₂ x).mp hx2 p hp2
  · rintro h ⟨x, hx⟩
    exact h x ⟨(mem_interior_tetSet_iff t₁ h₁ x).mpr (fun p hp => hx p (List.mem_append_left _ hp)),
      (mem_interior_tetSet_iff t₂ h₂ x).mpr (fun p hp => hx p (List.mem_append_right _ hp))⟩

private lemma primrec_disjointIntB : Primrec₂ disjointIntB :=
  Primrec.not.comp <| primrec_fmSat3B.comp <|
    Primrec.list_append.comp (primrec_tetHalfspaces.comp Primrec.fst)
      (primrec_tetHalfspaces.comp Primrec.snd)

private def validPolyB : List QTet → Bool
  | [] => true
  | t :: ts => !(qEqB (tetDetQ t) qZero) && ts.all (disjointIntB t) && validPolyB ts

private lemma validPolyB_iff (P : List QTet) :
    validPolyB P = true ↔ ValidPoly P := by
  induction P with
  | nil => simp [validPolyB, ValidPoly]
  | cons t ts ih =>
    simp only [validPolyB, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      qEqB_iff_evalQ, evalQ_tetDetQ, evalQ_qZero, List.all_eq_true, ih, ValidPoly,
      List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
    constructor
    · rintro ⟨⟨ht, hdisj⟩, ⟨hts_det, hts_pw⟩⟩
      exact ⟨⟨ht, hts_det⟩, ⟨fun t₂ ht₂ => (disjointIntB_iff t t₂ ht (hts_det t₂ ht₂)).mp (hdisj t₂ ht₂), hts_pw⟩⟩
    · rintro ⟨⟨ht, hts_det⟩, ⟨hdisj, hts_pw⟩⟩
      exact ⟨⟨ht, fun t₂ ht₂ => (disjointIntB_iff t t₂ ht (hts_det t₂ ht₂)).mpr (hdisj t₂ ht₂)⟩, ⟨hts_det, hts_pw⟩⟩

private lemma primrec_validPolyB : Primrec validPolyB := by
  have hall : Primrec₂ (fun (t : QTet) (ts : List QTet) => ts.all (disjointIntB t)) :=
    Primrec.to₂ <| primrec_list_all_bool Primrec.snd
      (Primrec.to₂ <| primrec_disjointIntB.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hstep : Primrec (fun p : List QTet × QTet × List QTet × Bool =>
      !(qEqB (tetDetQ p.2.1) qZero) && p.2.2.1.all (disjointIntB p.2.1) && p.2.2.2) :=
    primrec_bool_and.comp
      (primrec_bool_and.comp
        (Primrec.not.comp (primrec_qEqB.comp (primrec_tetDetQ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const qZero)))
        (hall.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrec : Primrec (fun P : List QTet =>
      List.recOn (motive := fun _ => Bool) P true
        (fun t ts ih => !(qEqB (tetDetQ t) qZero) && ts.all (disjointIntB t) && ih)) :=
    Primrec.list_rec Primrec.id (Primrec.const true) (Primrec.to₂ hstep)
  refine hrec.of_eq fun P => ?_
  induction P with
  | nil => rfl
  | cons t ts ih => simp [validPolyB, ih]

/-! ### Section 5: Exact 12th-power Dehn-invariant criterion (over ℚ and ℝ)
    Adapts the verified rational criterion from @Cameron-Lyons (desk notes 3315354-3315360). -/

private def period (a : ℝ) : Prop := ∃ q : ℚ, a = (q : ℝ) * Real.pi

private lemma bounded_test {a : ℝ} (hcos : ∃ r : ℚ, Real.cos (2 * a) = r) :
    period a ↔ Real.cos (24 * a) = 1 := by
  constructor
  · rintro ⟨r, hr⟩
    have hm := _root_.niven (θ := 2 * a) ⟨2 * r, by push_cast; rw [hr]; ring⟩ hcos
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rw [show 24 * a = 2 * (2 * (3 * (2 * a))) by ring,
      Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul]
    rcases hm with h | h | h | h | h <;> rw [h] <;> norm_num
  · intro h
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h
    refine ⟨(k : ℚ) / 12, ?_⟩
    push_cast
    linarith

private noncomputable abbrev arc (a : ℝ) : AngleModPi := QuotientAddGroup.mk a
private noncomputable abbrev linePi : Submodule ℚ ℝ := Submodule.span ℚ {Real.pi}

private noncomputable def widen : AngleModPi →ₗ[ℤ] (ℝ ⧸ linePi) :=
  (QuotientAddGroup.lift _ linePi.mkQ.toAddMonoidHom (by
    rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero linePi).2
      (Submodule.subset_span (Set.mem_singleton Real.pi)))).toIntLinearMap

private lemma widen_zero (a : ℝ) : widen (arc a) = 0 ↔ period a := by
  change Submodule.Quotient.mk (p := linePi) a = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, linePi, Submodule.mem_span_singleton]
  simp only [period, Rat.smul_def, eq_comm (b := a)]

private noncomputable def probe (f : ℝ →ₗ[ℚ] ℚ) : DehnSpace →ₗ[ℤ] (ℝ ⧸ linePi) :=
  TensorProduct.lift {
    toFun := fun x => f x • widen
    map_add' := by intro x y; simp [add_smul]
    map_smul' := by intro n x; rw [map_zsmul, smul_assoc]; rfl
  }

private lemma probe_arc (f : ℝ →ₗ[ℚ] ℚ) (x a : ℝ) :
    probe f (x ⊗ₜ[ℤ] arc a) = f x • widen (arc a) := rfl

private lemma coord {ι : Type*} [DecidableEq ι] {w : ι → ℝ}
    (hw : LinearIndependent ℚ w) (i : ι) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ j, f (w j) = if j = i then 1 else 0 := by
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Finsupp.lapply i).comp hw.repr)
  refine ⟨f, fun j => ?_⟩
  let x : Submodule.span ℚ (Set.range w) := ⟨w j, Submodule.subset_span (Set.mem_range_self j)⟩
  change (f.comp (Submodule.span ℚ (Set.range w)).subtype) x = _
  rw [hf, LinearMap.comp_apply, hw.repr_eq_single j x rfl]
  simp [Finsupp.single_apply, eq_comm]

private lemma tensor_of_period (x a : ℝ) (ha : period a) : x ⊗ₜ[ℤ] arc a = (0 : DehnSpace) := by
  obtain ⟨q, rfl⟩ := ha
  have hz : (q.den : ℤ) • arc ((q : ℝ) * Real.pi) = 0 := by
    unfold arc
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨q.num, ?_⟩
    change q.num • Real.pi = _
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast q.den_nz : (q.den : ℝ) ≠ 0)]
  have hx : (q.den : ℤ) • (x / q.den) = x := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀]
    exact_mod_cast q.den_nz
  calc
    _ = ((q.den : ℤ) • (x / q.den)) ⊗ₜ[ℤ] arc ((q : ℝ) * Real.pi) := by rw [hx]
    _ = 0 := by rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, hz, TensorProduct.tmul_zero]

private lemma separate {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : LinearIndependent ℚ w) (a : ι → ℝ) :
    (∑ i, w i ⊗ₜ[ℤ] arc (a i)) = (0 : DehnSpace) ↔ ∀ i, period (a i) := by
  classical
  constructor
  · intro h i
    obtain ⟨f, hf⟩ := coord hw i
    apply (widen_zero _).mp
    have h' := congrArg (probe f) h
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h'
    · simpa [probe_arc, hf] using h'
    · intro j _ hj
      simp [probe_arc, hf, hj]
    · simp
  · exact fun h => Finset.sum_eq_zero fun i _ => tensor_of_period _ _ (h i)

private def mixRat (d : ℚ) (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def iterRat (d : ℚ) (x : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => mixRat d (iterRat d x n) x

private def powerRat (d : ℚ) (x : ℚ × ℚ) : ℤ → ℚ × ℚ
  | .ofNat n => iterRat d x n
  | .negSucc n => let y := iterRat d x (n + 1); (y.1, -y.2)

private def tracks (d : ℚ) (x : ℚ × ℚ) (a : ℝ) : Prop :=
  Real.cos a = x.1 ∧ Real.sin a = x.2 * Real.sqrt d

private lemma tracks_mix {d : ℚ} (hd : 0 ≤ d) {x y : ℚ × ℚ} {a b : ℝ}
    (hx : tracks d x a) (hy : tracks d y b) : tracks d (mixRat d x y) (a + b) := by
  unfold tracks mixRat
  simp only [Real.cos_add, Real.sin_add, hx.1, hx.2, hy.1, hy.2]
  push_cast
  constructor
  · linear_combination -(x.2 : ℝ) * y.2 * Real.sq_sqrt (show 0 ≤ (d : ℝ) by exact_mod_cast hd)
  · ring

private lemma tracks_iter {d : ℚ} (hd : 0 ≤ d) {x : ℚ × ℚ} {a : ℝ}
    (hx : tracks d x a) (m : ℕ) : tracks d (iterRat d x m) (m * a) := by
  induction m with
  | zero => simp [iterRat, tracks]
  | succ m ih => simpa [iterRat, add_mul] using tracks_mix hd ih hx

private lemma tracks_power {d : ℚ} (hd : 0 ≤ d) {x : ℚ × ℚ} {a : ℝ}
    (hx : tracks d x a) (m : ℤ) : tracks d (powerRat d x m) (m * a) := by
  cases m with
  | ofNat n => simpa [powerRat] using tracks_iter hd hx n
  | negSucc n =>
    have hh : ((Int.negSucc n : ℤ) : ℝ) = -(((n + 1 : ℕ) : ℝ)) := by norm_num
    have h := tracks_iter hd hx (n + 1)
    rw [hh, neg_mul, powerRat]
    exact ⟨by rw [Real.cos_neg, h.1], by rw [Real.sin_neg, h.2]; simp⟩

private def runRat {E : Type*} (d : ℚ) (m : E → ℤ) (x : E → ℚ × ℚ) : List E → ℚ × ℚ
  | [] => (1, 0)
  | e :: es => mixRat d (powerRat d (x e) (m e)) (runRat d m x es)

private def totalAngle {E : Type*} (m : E → ℤ) (a : E → ℝ) (es : List E) : ℝ :=
  (es.map fun e => (m e : ℝ) * a e).sum

private noncomputable def contribution {E : Type*} (w : ℝ) (m : E → ℤ) (a : E → ℝ)
    (es : List E) : DehnSpace :=
  (es.map fun e => ((m e : ℝ) * w) ⊗ₜ[ℤ] arc (a e)).sum

private lemma tracks_run {E : Type*} {d : ℚ} (hd : 0 ≤ d) (m : E → ℤ)
    {x : E → ℚ × ℚ} {a : E → ℝ} {es : List E}
    (h : ∀ e ∈ es, tracks d (x e) (2 * a e)) :
    tracks d (runRat d m x es) (2 * totalAngle m a es) := by
  induction es with
  | nil => simp [runRat, totalAngle, tracks]
  | cons e es ih =>
    have h' := tracks_mix hd (tracks_power hd (h e (by simp)) (m e))
      (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))
    rw [show (m e : ℝ) * (2 * a e) + 2 * totalAngle m a es = 2 * totalAngle m a (e :: es) by
      simp [totalAngle]; ring] at h'
    exact h'

private lemma contribution_eq {E : Type*} (w : ℝ) (m : E → ℤ) (a : E → ℝ) (es : List E) :
    contribution w m a es = w ⊗ₜ[ℤ] arc (totalAngle m a es) := by
  induction es with
  | nil => simp [totalAngle, arc, contribution]
  | cons e es ih =>
    have this : ((m e : ℝ) * w) ⊗ₜ[ℤ] arc (a e) = w ⊗ₜ[ℤ] arc ((m e : ℝ) * a e) := by
      rw [← zsmul_eq_mul, ← zsmul_eq_mul, arc, arc, QuotientAddGroup.mk_zsmul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [show contribution w m a (e :: es) = ((m e : ℝ) * w) ⊗ₜ[ℤ] arc (a e) +
        contribution w m a es by simp [contribution], this, ih]
    simp [totalAngle, arc, TensorProduct.tmul_add, QuotientAddGroup.mk_add]

private lemma test_iff {E : Type*} {d : ℚ} (hd : 0 ≤ d) (m : E → ℤ)
    {x : E → ℚ × ℚ} {a : E → ℝ} {es : List E}
    (h : ∀ e ∈ es, tracks d (x e) (2 * a e)) :
    (iterRat d (runRat d m x es) 12).1 = 1 ↔ period (totalAngle m a es) := by
  have hr := tracks_run hd m h
  rw [bounded_test ⟨_, hr.1⟩]
  have ht := (tracks_iter hd hr 12).1
  norm_num at ht
  rw [show 24 * totalAngle m a es = 12 * (2 * totalAngle m a es) by ring, ht]
  exact_mod_cast Iff.rfl

private noncomputable def signChar {K : Type*} [Field K] [Algebra ℚ K]
    (w : K) (hw : w ≠ 0) (hs : ∃ q : ℚ, w ^ 2 = algebraMap ℚ K q) :
    (K ≃ₐ[ℚ] K) →* K where
  toFun σ := σ w / w
  map_one' := by simp [hw]
  map_mul' σ τ := by
    change σ (τ w) / w = σ w / w * (τ w / w)
    have he : τ w ^ 2 = w ^ 2 := by
      obtain ⟨q, hq⟩ := hs
      rw [← map_pow, hq, τ.commutes]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
    · rw [h, div_self hw, mul_one]
    · rw [h, map_neg, neg_div, neg_div, div_self hw, mul_neg, mul_one]

private lemma independent_in_field {K : Type*} [Field K] [Algebra ℚ K] [IsGalois ℚ K]
    {ι : Type*} [Fintype ι] (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (hs : ∀ i, ∃ q : ℚ, w i ^ 2 = algebraMap ℚ K q)
    (hp : ∀ i j, i ≠ j → w i / w j ∉ Set.range (algebraMap ℚ K)) :
    LinearIndependent ℚ w := by
  let χ := fun i => signChar (w i) (hw i) (hs i)
  have hi : Function.Injective χ := by
    intro i j he
    by_contra hn
    apply hp i j hn
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have he' : σ (w i) / w i = σ (w j) / w j := DFunLike.congr_fun he σ
    rw [map_div₀, div_eq_div_iff (by simp [hw]) (hw j)]
    rw [div_eq_div_iff (hw i) (hw j)] at he'
    exact he'.trans (mul_comm _ _)
  have hl := (linearIndependent_monoidHom (K ≃ₐ[ℚ] K) K).comp χ hi
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro g h i
  have hsum : ∑ j, (algebraMap ℚ K (g j) * w j) • (χ j : (K ≃ₐ[ℚ] K) → K) = 0 := by
    funext σ
    rw [Finset.sum_apply]
    have eq := congrArg σ h
    rw [map_sum, map_zero] at eq
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans eq
    change (algebraMap ℚ K (g j) * w j) * (σ (w j) / w j) = σ (g j • w j)
    rw [Algebra.smul_def, map_mul, σ.commutes, mul_assoc, mul_div_cancel₀ _ (hw j)]
  have hh := hl (fun j => algebraMap ℚ K (g j) * w j) hsum i
  exact (map_eq_zero_iff _ (algebraMap ℚ K).injective).mp ((mul_eq_zero.mp hh).resolve_right (hw i))

private lemma independent_lengths {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, w i ≠ 0) (hs : ∀ i, ∃ q : ℚ, w i ^ 2 = (q : ℝ))
    (hp : ∀ i j, i ≠ j → ∀ q : ℚ, w i / w j ≠ q) :
    LinearIndependent ℚ w := by
  let L := algebraicClosure ℚ ℂ
  have sq (i : ι) : ∃ q, (w i : ℂ) ^ 2 = algebraMap ℚ ℂ q := by
    obtain ⟨q, hq⟩ := hs i
    exact ⟨q, by rw [← Complex.ofReal_pow, hq]; simp⟩
  let v : ι → L := fun i => ⟨w i, by
    apply mem_algebraicClosure_iff.mpr
    obtain ⟨q, hq⟩ := sq i
    exact IsAlgebraic.of_pow (show 0 < 2 by decide) (hq.symm ▸ isAlgebraic_algebraMap q)⟩
  have cv (i : ι) : L.val (v i) = w i := rfl
  have hv : ∀ i, v i ≠ 0 := fun i h => by
    have := congrArg L.val h
    simp [cv, hw] at this
  have hinj : Function.Injective L.val := L.val.injective
  have hv2 : ∀ i, ∃ q : ℚ, v i ^ 2 = algebraMap ℚ L q := by
    intro i
    obtain ⟨q, hq⟩ := sq i
    refine ⟨q, hinj ?_⟩
    rw [map_pow, cv, hq]
    exact (L.val.commutes q).symm
  have hv3 : ∀ i j, i ≠ j → v i / v j ∉ Set.range (algebraMap ℚ L) := by
    rintro i j hij ⟨q, he⟩
    apply hp i j hij q
    have := congrArg L.val he.symm
    rw [map_div₀, cv, cv] at this
    exact Complex.ofReal_injective (by simpa using this.trans (L.val.commutes q))
  have : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
  have : Algebra.IsAlgebraic ℚ L := algebraicClosure.isAlgebraic ℚ ℂ
  have : IsGalois ℚ L := isGalois_iff.mpr
    ⟨Algebra.IsAlgebraic.isSeparable_of_perfectField, IsAlgClosure.normal _ _⟩
  have li := independent_in_field v hv hv2 hv3
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro g h
  refine li g (hinj ?_)
  rw [map_sum, map_zero]
  have he := congrArg Complex.ofReal h
  simpa [cv, Rat.smul_def, Complex.ofReal_sum] using he

private def phaseRat (x y D : ℚ) : ℚ × ℚ := ((2 * x ^ 2 - D) / D, 2 * x * y / D)

private lemma phase_correct (d x y D : ℚ) (hd : 0 ≤ d) (hy : 0 ≤ y) (hD : 0 < D)
    (he : D = x ^ 2 + d * y ^ 2) :
    tracks d (phaseRat x y D) (2 * Real.arccos ((x : ℝ) / Real.sqrt D)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have he' : (D : ℝ) = (x : ℝ) ^ 2 + (d : ℝ) * (y : ℝ) ^ 2 := by exact_mod_cast he
  have hh := Real.sq_sqrt hD'.le
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD'
  have hl : (x : ℝ) ^ 2 ≤ D := by nlinarith [mul_nonneg hd' (sq_nonneg (y : ℝ))]
  have hb : -1 ≤ (x : ℝ) / Real.sqrt D := by rw [le_div_iff₀ hs]; nlinarith
  have hc : (x : ℝ) / Real.sqrt D ≤ 1 := by rw [div_le_iff₀ hs]; nlinarith
  have hin : Real.sin (Real.arccos ((x : ℝ) / Real.sqrt D)) =
      (y : ℝ) * Real.sqrt d / Real.sqrt D := by
    rw [Real.sin_arccos]
    apply (Real.sqrt_eq_iff_eq_sq ?_ (by positivity)).mpr
    · rw [div_pow, div_pow, mul_pow, hh, Real.sq_sqrt hd']
      field_simp
      nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1 + (x : ℝ) / Real.sqrt D by linarith)]
  unfold tracks phaseRat
  simp only [Real.cos_two_mul, Real.sin_two_mul, hin, Real.cos_arccos hb hc]
  push_cast
  constructor
  · rw [div_pow, hh]
    field_simp
  · field_simp
    rw [hh]
    ring

/-! ### Section 6: Computable QEnc-level Dehn-invariant decider -/

private abbrev QVec3 := QEnc × QEnc × QEnc
private abbrev EdgeQ := List QEnc

private def edgeGet (E : EdgeQ) (k : ℕ) : QEnc := E.getD k qZero
private def edgeE (E : EdgeQ) : QVec3 := (edgeGet E 0, edgeGet E 1, edgeGet E 2)
private def edgeU (E : EdgeQ) : QVec3 := (edgeGet E 3, edgeGet E 4, edgeGet E 5)
private def edgeV (E : EdgeQ) : QVec3 := (edgeGet E 6, edgeGet E 7, edgeGet E 8)
private def edgeSgn (E : EdgeQ) : ℤ := (edgeGet E 9).1

private lemma primrec_edgeGet (k : ℕ) : Primrec (fun E : EdgeQ => edgeGet E k) :=
  (Primrec.list_getD qZero).comp Primrec.id (Primrec.const k)

private lemma primrec_edgeE : Primrec edgeE :=
  Primrec.pair (primrec_edgeGet 0) (Primrec.pair (primrec_edgeGet 1) (primrec_edgeGet 2))

private lemma primrec_edgeU : Primrec edgeU :=
  Primrec.pair (primrec_edgeGet 3) (Primrec.pair (primrec_edgeGet 4) (primrec_edgeGet 5))

private lemma primrec_edgeV : Primrec edgeV :=
  Primrec.pair (primrec_edgeGet 6) (Primrec.pair (primrec_edgeGet 7) (primrec_edgeGet 8))

private lemma primrec_edgeSgn : Primrec edgeSgn :=
  Primrec.fst.comp (primrec_edgeGet 9)

private def toRatVec (v : QVec3) : Fin 3 → ℚ := ![toRat v.1, toRat v.2.1, toRat v.2.2]
private noncomputable def toRealVec (v : QVec3) : R3 := fun k => (toRatVec v k : ℝ)

private def dotQ (a b : QVec3) : QEnc :=
  qAdd (qAdd (qMul a.1 b.1) (qMul a.2.1 b.2.1)) (qMul a.2.2 b.2.2)

private def crossQ (a b : QVec3) : QVec3 :=
  (qSub (qMul a.2.1 b.2.2) (qMul a.2.2 b.2.1),
   qSub (qMul a.2.2 b.1) (qMul a.1 b.2.2),
   qSub (qMul a.1 b.2.1) (qMul a.2.1 b.1))

private def dotRat (u v : Fin 3 → ℚ) : ℚ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
private def crossRat (u v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma toRat_dotQ (a b : QVec3) : toRat (dotQ a b) = dotRat (toRatVec a) (toRatVec b) := by
  simp [dotQ, dotRat, toRatVec, toRat_qAdd, toRat_qMul]

private lemma toRatVec_crossQ (a b : QVec3) :
    toRatVec (crossQ a b) = crossRat (toRatVec a) (toRatVec b) := by
  ext i
  fin_cases i <;> simp [crossQ, crossRat, toRatVec, toRat_qSub, toRat_qMul]

private lemma dot3_toRealVec (a b : QVec3) :
    dot3 (toRealVec a) (toRealVec b) = (dotRat (toRatVec a) (toRatVec b) : ℝ) := by
  simp [dot3, dotRat, toRealVec, Fin.sum_univ_three]

private lemma cross3_toRealVec (a b : QVec3) :
    cross3 (toRealVec a) (toRealVec b) = toRealVec (crossQ a b) := by
  ext i
  fin_cases i <;> simp [cross3, toRealVec, toRatVec_crossQ, crossRat]

private lemma gramRat (e u v : Fin 3 → ℚ) :
    dotRat (crossRat e u) (crossRat e u) * dotRat (crossRat e v) (crossRat e v) =
    (dotRat (crossRat e u) (crossRat e v)) ^ 2 +
      dotRat e e * (dotRat (crossRat e u) v) ^ 2 := by
  simp [dotRat, crossRat]
  ring

private lemma primrec_dotQ : Primrec₂ dotQ :=
  primrec_qAdd.comp
    (primrec_qAdd.comp
      (primrec_qMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_qMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (primrec_qMul.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

private lemma primrec_crossQ : Primrec₂ crossQ :=
  Primrec.pair
    (primrec_qSub.comp
      (primrec_qMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (primrec_qMul.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.pair
      (primrec_qSub.comp
        (primrec_qMul.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (primrec_qMul.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (primrec_qSub.comp
        (primrec_qMul.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_qMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))))

private def subVecQ (a b : Fin 3 → QEnc) : QVec3 :=
  (qSub (a 0) (b 0), qSub (a 1) (b 1), qSub (a 2) (b 2))

private def mkTetEdgeQ (sgn : ℤ) (i j : Fin 4) (t : QTet) : EdgeQ :=
  let cd := otherVertices i j
  [qSub (t j 0) (t i 0), qSub (t j 1) (t i 1), qSub (t j 2) (t i 2),
   qSub (t cd.1 0) (t i 0), qSub (t cd.1 1) (t i 1), qSub (t cd.1 2) (t i 2),
   qSub (t cd.2 0) (t i 0), qSub (t cd.2 1) (t i 1), qSub (t cd.2 2) (t i 2),
   (sgn, 0)]

private lemma edgeE_mkTetEdgeQ (sgn : ℤ) (i j : Fin 4) (t : QTet) :
    edgeE (mkTetEdgeQ sgn i j t) = subVecQ (t j) (t i) := rfl

private lemma edgeU_mkTetEdgeQ (sgn : ℤ) (i j : Fin 4) (t : QTet) :
    edgeU (mkTetEdgeQ sgn i j t) = subVecQ (t (otherVertices i j).1) (t i) := rfl

private lemma edgeV_mkTetEdgeQ (sgn : ℤ) (i j : Fin 4) (t : QTet) :
    edgeV (mkTetEdgeQ sgn i j t) = subVecQ (t (otherVertices i j).2) (t i) := rfl

private lemma edgeSgn_mkTetEdgeQ (sgn : ℤ) (i j : Fin 4) (t : QTet) :
    edgeSgn (mkTetEdgeQ sgn i j t) = sgn := rfl

private def tetEdgesQ (sgn : ℤ) (t : QTet) : List EdgeQ :=
  [mkTetEdgeQ sgn 0 1 t, mkTetEdgeQ sgn 0 2 t, mkTetEdgeQ sgn 0 3 t,
   mkTetEdgeQ sgn 1 2 t, mkTetEdgeQ sgn 1 3 t, mkTetEdgeQ sgn 2 3 t]

private def allEdgesQ (P Q : List QTet) : List EdgeQ :=
  P.flatMap (tetEdgesQ 1) ++ Q.flatMap (tetEdgesQ (-1))

private lemma primrec_mkTetEdgeQ (sgn : ℤ) (i j : Fin 4) :
    Primrec (mkTetEdgeQ sgn i j) := by
  unfold mkTetEdgeQ
  have hv (a b : Fin 4) (k : Fin 3) : Primrec (fun t : QTet => qSub (t a k) (t b k)) :=
    primrec_qSub.comp
      (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const a)) (Primrec.const k))
      (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const b)) (Primrec.const k))
  let c := (otherVertices i j).1
  let d := (otherVertices i j).2
  exact Primrec.list_cons.comp (hv j i 0)
    (Primrec.list_cons.comp (hv j i 1)
      (Primrec.list_cons.comp (hv j i 2)
        (Primrec.list_cons.comp (hv c i 0)
          (Primrec.list_cons.comp (hv c i 1)
            (Primrec.list_cons.comp (hv c i 2)
              (Primrec.list_cons.comp (hv d i 0)
                (Primrec.list_cons.comp (hv d i 1)
                  (Primrec.list_cons.comp (hv d i 2)
                    (Primrec.list_cons.comp (Primrec.const (sgn, 0)) (Primrec.const []))))))))))

private lemma primrec_tetEdgesQ (sgn : ℤ) : Primrec (tetEdgesQ sgn) := by
  unfold tetEdgesQ
  exact Primrec.list_cons.comp (primrec_mkTetEdgeQ sgn 0 1)
    (Primrec.list_cons.comp (primrec_mkTetEdgeQ sgn 0 2)
      (Primrec.list_cons.comp (primrec_mkTetEdgeQ sgn 0 3)
        (Primrec.list_cons.comp (primrec_mkTetEdgeQ sgn 1 2)
          (Primrec.list_cons.comp (primrec_mkTetEdgeQ sgn 1 3)
            (Primrec.list_cons.comp (primrec_mkTetEdgeQ sgn 2 3) (Primrec.const []))))))

private lemma primrec_allEdgesQ : Primrec₂ allEdgesQ :=
  Primrec.list_append.comp
    (Primrec.list_flatMap Primrec.fst (Primrec.to₂ <| (primrec_tetEdgesQ 1).comp Primrec.snd))
    (Primrec.list_flatMap Primrec.snd (Primrec.to₂ <| (primrec_tetEdgesQ (-1)).comp Primrec.snd))

private def edgeSqLen (E : EdgeQ) : QEnc := dotQ (edgeE E) (edgeE E)

private lemma primrec_edgeSqLen : Primrec edgeSqLen :=
  primrec_dotQ.comp primrec_edgeE primrec_edgeE

private def sameClassB (s₁ s₂ : QEnc) : Bool :=
  qIsPosSqB (qDiv s₁ s₂)

private lemma primrec_sameClassB : Primrec₂ sameClassB :=
  primrec_qIsPosSqB.comp primrec_qDiv

private lemma sameClassB_iff {s₁ s₂ : QEnc} (h₁ : 0 < toRat s₁) (h₂ : 0 < toRat s₂) :
    sameClassB s₁ s₂ = true ↔ ∃ q : ℚ, toRat s₁ = q ^ 2 * toRat s₂ := by
  rw [sameClassB, qIsPosSqB_iff, toRat_qDiv s₁ s₂ h₂.ne']
  constructor
  · rintro ⟨_, q, hq⟩
    exact ⟨q, (div_eq_iff h₂.ne').mp hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨div_pos h₁ h₂, q, (div_eq_iff h₂.ne').mpr hq⟩

private def addRep (reps : List QEnc) (s : QEnc) : List QEnc :=
  if reps.any (sameClassB s) then reps else s :: reps

private def classReps (es : List EdgeQ) : List QEnc :=
  es.foldl (fun reps E => addRep reps (edgeSqLen E)) []

private lemma primrec_addRep : Primrec₂ addRep := by
  unfold addRep
  have hany : Primrec₂ (fun (reps : List QEnc) (s : QEnc) => reps.any (sameClassB s)) :=
    Primrec.to₂ <| primrec_list_any_bool Primrec.fst
      (Primrec.to₂ <| primrec_sameClassB.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp hany (Primrec.const true))
    Primrec.fst (Primrec.list_cons.comp Primrec.snd Primrec.fst)

private lemma primrec_classReps : Primrec classReps :=
  Primrec.list_foldl Primrec.id (Primrec.const [])
    (Primrec.to₂ <| primrec_addRep.comp (Primrec.fst.comp Primrec.snd)
      (primrec_edgeSqLen.comp (Primrec.snd.comp Primrec.snd)))

private def mixQ (d : QEnc) (x y : QEnc × QEnc) : QEnc × QEnc :=
  (qSub (qMul x.1 y.1) (qMul d (qMul x.2 y.2)),
   qAdd (qMul x.1 y.2) (qMul x.2 y.1))

private def iterQ (d : QEnc) (x : QEnc × QEnc) (n : ℕ) : QEnc × QEnc :=
  (List.range n).foldl (fun acc _ => mixQ d acc x) (qOne, qZero)

private def powerQ (d : QEnc) (x : QEnc × QEnc) (m : ℤ) : QEnc × QEnc :=
  if decide (m < 0) then
    let y := iterQ d x m.natAbs
    (y.1, qNeg y.2)
  else
    iterQ d x m.natAbs

private lemma toRat_mixQ (d : QEnc) (x y : QEnc × QEnc) :
    (toRat (mixQ d x y).1, toRat (mixQ d x y).2) =
      mixRat (toRat d) (toRat x.1, toRat x.2) (toRat y.1, toRat y.2) := by
  simp [mixQ, mixRat, toRat_qSub, toRat_qAdd, toRat_qMul, mul_assoc]

private lemma toRat_iterQ (d : QEnc) (x : QEnc × QEnc) (n : ℕ) :
    (toRat (iterQ d x n).1, toRat (iterQ d x n).2) =
      iterRat (toRat d) (toRat x.1, toRat x.2) n := by
  unfold iterQ
  induction n with
  | zero => simp [iterRat, toRat_qOne, toRat_qZero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [toRat_mixQ, ih, iterRat]

private lemma toRat_powerQ (d : QEnc) (x : QEnc × QEnc) (m : ℤ) :
    (toRat (powerQ d x m).1, toRat (powerQ d x m).2) =
      powerRat (toRat d) (toRat x.1, toRat x.2) m := by
  unfold powerQ
  cases m with
  | ofNat n =>
    have h : ¬ (Int.ofNat n < 0) := by simp only [Int.ofNat_eq_natCast]; omega
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact toRat_iterQ d x n
  | negSucc n =>
    have h : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp only [h, decide_true, ↓reduceIte, Int.natAbs_negSucc, toRat_qNeg]
    have hi1 := congrArg Prod.fst (toRat_iterQ d x (n + 1))
    have hi2 := congrArg Prod.snd (toRat_iterQ d x (n + 1))
    dsimp only at hi1 hi2
    dsimp only [powerRat]
    rw [hi1, hi2]

private lemma primrec_mixQ : Primrec (fun p : QEnc × (QEnc × QEnc) × (QEnc × QEnc) => mixQ p.1 p.2.1 p.2.2) := by
  unfold mixQ
  let P := QEnc × (QEnc × QEnc) × (QEnc × QEnc)
  have hd : Primrec (fun p : P => p.1) := Primrec.fst
  have h2 : Primrec (fun p : P => p.2) := Primrec.snd
  have hx1 : Primrec (fun p : P => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp h2)
  have hx2 : Primrec (fun p : P => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp h2)
  have hy1 : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp h2)
  have hy2 : Primrec (fun p : P => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp h2)
  exact Primrec.pair
    (primrec_qSub.comp (primrec_qMul.comp hx1 hy1) (primrec_qMul.comp hd (primrec_qMul.comp hx2 hy2)))
    (primrec_qAdd.comp (primrec_qMul.comp hx1 hy2) (primrec_qMul.comp hx2 hy1))

private lemma primrec_iterQ : Primrec (fun p : QEnc × (QEnc × QEnc) × ℕ => iterQ p.1 p.2.1 p.2.2) := by
  unfold iterQ
  refine Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const (qOne, qZero))
    (Primrec.to₂ <| primrec_mixQ.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))

private lemma primrec_powerQ : Primrec (fun p : QEnc × (QEnc × QEnc) × ℤ => powerQ p.1 p.2.1 p.2.2) := by
  unfold powerQ
  have hit : Primrec (fun p : QEnc × (QEnc × QEnc) × ℤ => iterQ p.1 p.2.1 p.2.2.natAbs) :=
    primrec_iterQ.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (primrec_int_natAbs.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.ite
    (Primrec.eq.comp (primrec_int_isNeg.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
    (Primrec.pair (Primrec.fst.comp hit) (primrec_qNeg.comp (Primrec.snd.comp hit)))
    hit

private def classL (r : QEnc) (cls : List EdgeQ) : ℕ :=
  cls.foldl (fun acc E => acc * ((qSqrt (qDiv (edgeSqLen E) r)).2 + 1)) 1

private def edgeWeight (r : QEnc) (L : ℕ) (E : EdgeQ) : ℤ :=
  let rho := qSqrt (qDiv (edgeSqLen E) r)
  edgeSgn E * (rho.1 * Int.ofNat (L / (rho.2 + 1)))

private def edgePhaseQ (m : ℤ) (E : EdgeQ) : QEnc × QEnc :=
  let a := crossQ (edgeE E) (edgeU E)
  let b := crossQ (edgeE E) (edgeV E)
  let x := dotQ a b
  let y := qMul (Int.ofNat m.natAbs, 0) (qAbs (dotQ a (edgeV E)))
  let D := qMul (dotQ a a) (dotQ b b)
  (qDiv (qSub (qMul (2, 0) (qMul x x)) D) D,
   qDiv (qMul (2, 0) (qMul x y)) D)

private def runClassStep (q : (QEnc × ℕ × QEnc) × EdgeQ × (QEnc × QEnc)) : QEnc × QEnc :=
  let m := edgeWeight q.1.1 q.1.2.1 q.2.1
  mixQ q.1.2.2 (powerQ q.1.2.2 (edgePhaseQ m q.2.1) m) q.2.2

private def runClassQ (r : QEnc) (L : ℕ) (dBase : QEnc) (cls : List EdgeQ) : QEnc × QEnc :=
  cls.foldr (fun E acc => runClassStep ((r, L, dBase), E, acc)) (qOne, qZero)

private def testClassOfCls (r : QEnc) (cls : List EdgeQ) : Bool :=
  let L := classL r cls
  let dBase := qDiv r (Int.ofNat (L * L), 0)
  qEqB (iterQ dBase (runClassQ r L dBase cls) 12).1 qOne

private def testClassB (es : List EdgeQ) (r : QEnc) : Bool :=
  testClassOfCls r (es.filter (fun E => sameClassB (edgeSqLen E) r))

private def polyDehnEqB (P Q : List QTet) : Bool :=
  let es := allEdgesQ P Q
  (classReps es).all (testClassB es)

private lemma primrec_classL : Primrec₂ classL :=
  Primrec.list_foldl Primrec.snd (Primrec.const 1)
    (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp
        (Primrec.snd.comp (primrec_qSqrt.comp (primrec_qDiv.comp
          (primrec_edgeSqLen.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp Primrec.fst))))
        (Primrec.const 1)))

private lemma primrec_edgeWeight : Primrec (fun p : (QEnc × ℕ) × EdgeQ => edgeWeight p.1.1 p.1.2 p.2) := by
  unfold edgeWeight
  have hrho : Primrec (fun p : (QEnc × ℕ) × EdgeQ => qSqrt (qDiv (edgeSqLen p.2) p.1.1)) :=
    primrec_qSqrt.comp (primrec_qDiv.comp (primrec_edgeSqLen.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  exact primrec_int_mul.comp
    (primrec_edgeSgn.comp Primrec.snd)
    (primrec_int_mul.comp (Primrec.fst.comp hrho)
      (primrec_int_ofNat.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.snd.comp hrho) (Primrec.const 1)))))

private lemma primrec_edgePhaseQ : Primrec₂ edgePhaseQ := by
  unfold edgePhaseQ
  have he1 : Primrec (fun p : ℤ × EdgeQ => edgeE p.2) := primrec_edgeE.comp Primrec.snd
  have heu : Primrec (fun p : ℤ × EdgeQ => edgeU p.2) := primrec_edgeU.comp Primrec.snd
  have hev : Primrec (fun p : ℤ × EdgeQ => edgeV p.2) := primrec_edgeV.comp Primrec.snd
  have ha := primrec_crossQ.comp he1 heu
  have hb := primrec_crossQ.comp he1 hev
  have hx := primrec_dotQ.comp ha hb
  have hy := primrec_qMul.comp
    (Primrec.pair (primrec_int_ofNat.comp (primrec_int_natAbs.comp Primrec.fst)) (Primrec.const 0))
    (primrec_qAbs.comp (primrec_dotQ.comp ha hev))
  have hD := primrec_qMul.comp (primrec_dotQ.comp ha ha) (primrec_dotQ.comp hb hb)
  exact Primrec.pair
    (primrec_qDiv.comp (primrec_qSub.comp (primrec_qMul.comp (Primrec.const (2, 0)) (primrec_qMul.comp hx hx)) hD) hD)
    (primrec_qDiv.comp (primrec_qMul.comp (Primrec.const (2, 0)) (primrec_qMul.comp hx hy)) hD)

private lemma primrec_list_foldr_pair {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : α → γ} {step : α × β × γ → γ} (hg : Primrec g) (hstep : Primrec step) :
    Primrec (fun p : α × List β => p.2.foldr (fun b acc => step (p.1, b, acc)) (g p.1)) :=
  Primrec.list_foldr Primrec.snd (hg.comp Primrec.fst)
    (Primrec.to₂ <| hstep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))

private lemma primrec_runClassStep_gen {F E : Type*} [Primcodable F] [Primcodable E]
    {weight : (F × ℕ) × E → ℤ} {phase : ℤ → E → F × F}
    {power : F × (F × F) × ℤ → F × F} {mix : F × (F × F) × (F × F) → F × F}
    (hw : Primrec weight) (hph : Primrec₂ phase) (hpow : Primrec power) (hmix : Primrec mix) :
    Primrec (fun q : (F × ℕ × F) × E × (F × F) =>
      let m := weight ((q.1.1, q.1.2.1), q.2.1)
      mix (q.1.2.2, power (q.1.2.2, phase m q.2.1, m), q.2.2)) := by
  let Q := (F × ℕ × F) × E × (F × F)
  have hr : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hL : Primrec (fun q : Q => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hd : Primrec (fun q : Q => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hE : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have hm : Primrec (fun q : Q => weight ((q.1.1, q.1.2.1), q.2.1)) :=
    hw.comp (Primrec.pair (Primrec.pair hr hL) hE)
  have hph' : Primrec (fun q : Q => phase (weight ((q.1.1, q.1.2.1), q.2.1)) q.2.1) :=
    hph.comp hm hE
  have hpow' : Primrec (fun q : Q =>
      power (q.1.2.2, phase (weight ((q.1.1, q.1.2.1), q.2.1)) q.2.1, weight ((q.1.1, q.1.2.1), q.2.1))) :=
    hpow.comp (Primrec.pair hd (Primrec.pair hph' hm))
  exact hmix.comp (Primrec.pair hd (Primrec.pair hpow' hacc))

private lemma primrec_runClassStep : Primrec runClassStep :=
  (primrec_runClassStep_gen primrec_edgeWeight primrec_edgePhaseQ primrec_powerQ primrec_mixQ).of_eq
    fun _ => rfl

private lemma primrec_runClassQ :
    Primrec (fun p : (QEnc × ℕ × QEnc) × List EdgeQ => runClassQ p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  primrec_list_foldr_pair (Primrec.const (qOne, qZero)) primrec_runClassStep

private lemma primrec_testClassOfCls_gen {F E : Type*} [Primcodable F] [Primcodable E]
    {cL : F → List E → ℕ} {mkD : F × ℕ → F} {runC : (F × ℕ × F) × List E → F × F}
    {iter12 : F × (F × F) → F} {isOne : F → Bool}
    (hcL : Primrec₂ cL) (hmkD : Primrec mkD) (hrunC : Primrec runC)
    (hiter12 : Primrec iter12) (hisOne : Primrec isOne) :
    Primrec₂ (fun (r : F) (cls : List E) =>
      let L := cL r cls
      let dBase := mkD (r, L)
      isOne (iter12 (dBase, runC ((r, L, dBase), cls)))) := by
  let P := F × List E
  have hr : Primrec (fun p : P => p.1) := Primrec.fst
  have hcls : Primrec (fun p : P => p.2) := Primrec.snd
  have hL : Primrec (fun p : P => cL p.1 p.2) := hcL
  have hd : Primrec (fun p : P => mkD (p.1, cL p.1 p.2)) := hmkD.comp (Primrec.pair hr hL)
  have hrun : Primrec (fun p : P => runC ((p.1, cL p.1 p.2, mkD (p.1, cL p.1 p.2)), p.2)) :=
    hrunC.comp (Primrec.pair (Primrec.pair hr (Primrec.pair hL hd)) hcls)
  exact hisOne.comp (hiter12.comp (Primrec.pair hd hrun))

private lemma primrec_testClassOfCls : Primrec₂ testClassOfCls := by
  have hmkD : Primrec (fun p : QEnc × ℕ => qDiv p.1 (Int.ofNat (p.2 * p.2), 0)) :=
    primrec_qDiv.comp Primrec.fst
      (Primrec.pair (primrec_int_ofNat.comp (Primrec.nat_mul.comp Primrec.snd Primrec.snd)) (Primrec.const 0))
  have hiter12 : Primrec (fun p : QEnc × (QEnc × QEnc) => (iterQ p.1 p.2 12).1) :=
    Primrec.fst.comp (primrec_iterQ.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const 12))))
  have hisOne : Primrec (fun x : QEnc => qEqB x qOne) :=
    primrec_qEqB.comp Primrec.id (Primrec.const qOne)
  exact primrec_testClassOfCls_gen primrec_classL hmkD primrec_runClassQ hiter12 hisOne

private lemma primrec_testClassB : Primrec₂ testClassB := by
  let P := List EdgeQ × QEnc
  have hcls : Primrec (fun p : P => p.1.filter (fun E => sameClassB (edgeSqLen E) p.2)) :=
    primrec_list_filter_bool₂ (Primrec.fst (α := List EdgeQ) (β := QEnc))
      (Primrec.to₂ <| primrec_sameClassB.comp (primrec_edgeSqLen.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst (α := P) (β := EdgeQ))))
  exact primrec_testClassOfCls.comp (Primrec.snd (α := List EdgeQ) (β := QEnc)) hcls

private lemma primrec_polyDehnEqB : Primrec₂ polyDehnEqB := by
  let P := List QTet × List QTet
  have hes : Primrec (fun p : P => allEdgesQ p.1 p.2) := primrec_allEdgesQ
  have hreps : Primrec (fun p : P => classReps (allEdgesQ p.1 p.2)) :=
    primrec_classReps.comp hes
  have htest : Primrec₂ (fun (p : P) (r : QEnc) => testClassB (allEdgesQ p.1 p.2) r) :=
    Primrec.to₂ <| primrec_testClassB.comp (hes.comp (Primrec.fst (α := P) (β := QEnc)))
      (Primrec.snd (α := P) (β := QEnc))
  exact primrec_list_all_bool hreps htest

/-! ### Section 7: Correctness of polyDehnEqB -/

private noncomputable def edgeAngleR (E : EdgeQ) : ℝ :=
  let e := toRealVec (edgeE E)
  let u := toRealVec (edgeU E)
  let v := toRealVec (edgeV E)
  let a := if dot3 (cross3 e u) v < 0 then fun k => -(cross3 e u k) else cross3 e u
  let b := if dot3 (cross3 e v) u < 0 then fun k => -(cross3 e v k) else cross3 e v
  Real.arccos (-(dot3 a b) / (norm3 a * norm3 b))

private noncomputable def edgeTensor (E : EdgeQ) : DehnSpace :=
  ((edgeSgn E : ℝ) * norm3 (toRealVec (edgeE E))) ⊗ₜ[ℤ] arc (edgeAngleR E)

private lemma edgeAngleR_mkTetEdgeQ (sgn : ℤ) (i j : Fin 4) (t : QTet) :
    edgeAngleR (mkTetEdgeQ sgn i j t) = dihedralAngle (evalQTet t) i j := by
  unfold edgeAngleR dihedralAngle inwardNormal
  rw [edgeE_mkTetEdgeQ, edgeU_mkTetEdgeQ, edgeV_mkTetEdgeQ]
  have hsub (a b : Fin 4) : toRealVec (subVecQ (t a) (t b)) = sub3 (evalQTet t a) (evalQTet t b) := by
    ext k
    fin_cases k <;> simp [toRealVec, toRatVec, subVecQ, sub3, evalQTet, toRat_qSub, toRat_cast]
  simp only [hsub]

private lemma edgeTensor_mkTetEdgeQ (sgn : ℤ) (i j : Fin 4) (t : QTet) :
    edgeTensor (mkTetEdgeQ sgn i j t) =
      ((sgn : ℝ) * norm3 (sub3 (evalQTet t j) (evalQTet t i))) ⊗ₜ[ℤ] arc (dihedralAngle (evalQTet t) i j) := by
  have hsub : toRealVec (subVecQ (t j) (t i)) = sub3 (evalQTet t j) (evalQTet t i) := by
    ext k
    fin_cases k <;> simp [toRealVec, toRatVec, subVecQ, sub3, evalQTet, toRat_qSub, toRat_cast]
  unfold edgeTensor
  rw [edgeAngleR_mkTetEdgeQ, edgeE_mkTetEdgeQ, edgeSgn_mkTetEdgeQ, hsub]

private lemma sum_tetEdgesQ_pos (t : QTet) :
    ((tetEdgesQ 1 t).map edgeTensor).sum = tetDehn (evalQTet t) := by
  unfold tetEdgesQ tetDehn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    edgeTensor_mkTetEdgeQ, Int.cast_one, one_mul, Fin.sum_univ_four]
  simp only [Fin.isValue, show ¬ ((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
    show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
    show ¬ ((1 : Fin 4) < 0) by decide, show ¬ ((1 : Fin 4) < 1) by decide,
    show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
    show ¬ ((2 : Fin 4) < 0) by decide, show ¬ ((2 : Fin 4) < 1) by decide,
    show ¬ ((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
    show ¬ ((3 : Fin 4) < 0) by decide, show ¬ ((3 : Fin 4) < 1) by decide,
    show ¬ ((3 : Fin 4) < 2) by decide, show ¬ ((3 : Fin 4) < 3) by decide,
    ↓reduceIte, zero_add, add_zero, arc]
  abel

private lemma sum_tetEdgesQ_neg (t : QTet) :
    ((tetEdgesQ (-1) t).map edgeTensor).sum = -tetDehn (evalQTet t) := by
  have hneg (E : QTet) (i j : Fin 4) :
      edgeTensor (mkTetEdgeQ (-1) i j E) = -edgeTensor (mkTetEdgeQ 1 i j E) := by
    rw [edgeTensor_mkTetEdgeQ, edgeTensor_mkTetEdgeQ]
    simp [TensorProduct.neg_tmul]
  unfold tetEdgesQ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hneg]
  rw [← sum_tetEdgesQ_pos]
  unfold tetEdgesQ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  abel

private lemma sum_allEdgesQ (P Q : List QTet) :
    ((allEdgesQ P Q).map edgeTensor).sum = polyDehn P - polyDehn Q := by
  have hflat (sgn : ℤ) (L : List QTet) :
      ((L.flatMap (tetEdgesQ sgn)).map edgeTensor).sum =
        (L.map fun t => ((tetEdgesQ sgn t).map edgeTensor).sum).sum := by
    induction L with
    | nil => simp
    | cons t ts ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  unfold allEdgesQ polyDehn
  rw [List.map_append, List.sum_append, hflat, hflat]
  simp only [sum_tetEdgesQ_pos, sum_tetEdgesQ_neg]
  have hneg_sum : ∀ L : List QTet, (L.map fun t => -tetDehn (evalQTet t)).sum =
      -(L.map fun t => tetDehn (evalQTet t)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih => simp [ih]; abel
  rw [hneg_sum, sub_eq_add_neg]

private lemma edge_nondeg_of_tetDet (sgn : ℤ) (i j : Fin 4) (hij : i < j) (t : QTet)
    (hdet : tetDet (evalQTet t) ≠ 0) :
    let E := mkTetEdgeQ sgn i j t
    dotRat (crossRat (toRatVec (edgeE E)) (toRatVec (edgeU E))) (toRatVec (edgeV E)) ≠ 0 ∧
    0 < toRat (edgeSqLen E) := by
  have hvol : (dotRat (crossRat (toRatVec (edgeE (mkTetEdgeQ sgn i j t)))
      (toRatVec (edgeU (mkTetEdgeQ sgn i j t)))) (toRatVec (edgeV (mkTetEdgeQ sgn i j t))) : ℝ) =
      tetDet (evalQTet t) ∨
      (dotRat (crossRat (toRatVec (edgeE (mkTetEdgeQ sgn i j t)))
        (toRatVec (edgeU (mkTetEdgeQ sgn i j t)))) (toRatVec (edgeV (mkTetEdgeQ sgn i j t))) : ℝ) =
      -tetDet (evalQTet t) := by
    rw [edgeE_mkTetEdgeQ, edgeU_mkTetEdgeQ, edgeV_mkTetEdgeQ]
    unfold tetDet evalQTet
    rw [Matrix.det_fin_three]
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · left; simp [otherVertices, subVecQ, toRatVec, dotRat, crossRat, toRat_qSub, toRat_cast]; ring
    · right; simp [otherVertices, subVecQ, toRatVec, dotRat, crossRat, toRat_qSub, toRat_cast]; ring
    · left; simp [otherVertices, subVecQ, toRatVec, dotRat, crossRat, toRat_qSub, toRat_cast]; ring
    · left; simp [otherVertices, subVecQ, toRatVec, dotRat, crossRat, toRat_qSub, toRat_cast]; ring
    · right; simp [otherVertices, subVecQ, toRatVec, dotRat, crossRat, toRat_qSub, toRat_cast]; ring
    · left; simp [otherVertices, subVecQ, toRatVec, dotRat, crossRat, toRat_qSub, toRat_cast]; ring
  have hvne : dotRat (crossRat (toRatVec (edgeE (mkTetEdgeQ sgn i j t)))
      (toRatVec (edgeU (mkTetEdgeQ sgn i j t)))) (toRatVec (edgeV (mkTetEdgeQ sgn i j t))) ≠ 0 := by
    intro h0
    rcases hvol with h | h
    · exact hdet (by rw [← h, h0, Rat.cast_zero])
    · exact hdet (neg_eq_zero.mp (by rw [← h, h0, Rat.cast_zero]))
  refine ⟨hvne, ?_⟩
  rw [edgeSqLen, toRat_dotQ]
  have hnn : 0 ≤ dotRat (toRatVec (edgeE (mkTetEdgeQ sgn i j t))) (toRatVec (edgeE (mkTetEdgeQ sgn i j t))) :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hne : dotRat (toRatVec (edgeE (mkTetEdgeQ sgn i j t))) (toRatVec (edgeE (mkTetEdgeQ sgn i j t))) ≠ 0 := by
    intro h0
    have h00 : toRatVec (edgeE (mkTetEdgeQ sgn i j t)) 0 = 0 := by unfold dotRat at h0; nlinarith
    have h01 : toRatVec (edgeE (mkTetEdgeQ sgn i j t)) 1 = 0 := by unfold dotRat at h0; nlinarith
    have h02 : toRatVec (edgeE (mkTetEdgeQ sgn i j t)) 2 = 0 := by unfold dotRat at h0; nlinarith
    apply hvne
    simp [dotRat, crossRat, h00, h01, h02]
  exact lt_of_le_of_ne hnn hne.symm

private lemma allEdgesQ_valid {P Q : List QTet} (hP : ValidPoly P) (hQ : ValidPoly Q) :
    ∀ E ∈ allEdgesQ P Q,
      (edgeSgn E = 1 ∨ edgeSgn E = -1) ∧
      dotRat (crossRat (toRatVec (edgeE E)) (toRatVec (edgeU E))) (toRatVec (edgeV E)) ≠ 0 ∧
      0 < toRat (edgeSqLen E) := by
  intro E hE
  unfold allEdgesQ at hE
  simp only [List.mem_append, List.mem_flatMap] at hE
  rcases hE with ⟨t, ht, hEt⟩ | ⟨t, ht, hEt⟩
  · have hdet := hP.1 t ht
    unfold tetEdgesQ at hEt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hEt
    rcases hEt with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, edge_nondeg_of_tetDet 1 0 1 (by decide) t hdet⟩
    · exact ⟨Or.inl rfl, edge_nondeg_of_tetDet 1 0 2 (by decide) t hdet⟩
    · exact ⟨Or.inl rfl, edge_nondeg_of_tetDet 1 0 3 (by decide) t hdet⟩
    · exact ⟨Or.inl rfl, edge_nondeg_of_tetDet 1 1 2 (by decide) t hdet⟩
    · exact ⟨Or.inl rfl, edge_nondeg_of_tetDet 1 1 3 (by decide) t hdet⟩
    · exact ⟨Or.inl rfl, edge_nondeg_of_tetDet 1 2 3 (by decide) t hdet⟩
  · have hdet := hQ.1 t ht
    unfold tetEdgesQ at hEt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hEt
    rcases hEt with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr rfl, edge_nondeg_of_tetDet (-1) 0 1 (by decide) t hdet⟩
    · exact ⟨Or.inr rfl, edge_nondeg_of_tetDet (-1) 0 2 (by decide) t hdet⟩
    · exact ⟨Or.inr rfl, edge_nondeg_of_tetDet (-1) 0 3 (by decide) t hdet⟩
    · exact ⟨Or.inr rfl, edge_nondeg_of_tetDet (-1) 1 2 (by decide) t hdet⟩
    · exact ⟨Or.inr rfl, edge_nondeg_of_tetDet (-1) 1 3 (by decide) t hdet⟩
    · exact ⟨Or.inr rfl, edge_nondeg_of_tetDet (-1) 2 3 (by decide) t hdet⟩

private lemma edgeAngleR_tracks (d : ℚ) (hd : 0 < d) (m : ℤ) (E : EdgeQ)
    (hm : m ≠ 0)
    (hv : dotRat (crossRat (toRatVec (edgeE E)) (toRatVec (edgeU E))) (toRatVec (edgeV E)) ≠ 0)
    (he : toRat (edgeSqLen E) = (m : ℚ) ^ 2 * d) :
    tracks d (toRat (edgePhaseQ m E).1, toRat (edgePhaseQ m E).2) (2 * edgeAngleR E) := by
  let e := toRatVec (edgeE E)
  let u := toRatVec (edgeU E)
  let v := toRatVec (edgeV E)
  let a := crossRat e u
  let b := crossRat e v
  have hee : dotRat e e = (m : ℚ) ^ 2 * d := by
    rwa [edgeSqLen, toRat_dotQ] at he
  have hg : dotRat a a * dotRat b b =
      dotRat a b ^ 2 + d * (|(m : ℚ)| * |dotRat a v|) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
    have hall := gramRat e u v
    rw [hee] at hall
    dsimp only [a, b]
    rw [hall]
    ring
  have hD : 0 < dotRat a a * dotRat b b := by
    rw [hg]
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    positivity
  have hphase_eq : (toRat (edgePhaseQ m E).1, toRat (edgePhaseQ m E).2) =
      phaseRat (dotRat a b) (|(m : ℚ)| * |dotRat a v|) (dotRat a a * dotRat b b) := by
    unfold edgePhaseQ phaseRat
    have hDne : toRat (qMul (dotQ (crossQ (edgeE E) (edgeU E)) (crossQ (edgeE E) (edgeU E)))
        (dotQ (crossQ (edgeE E) (edgeV E)) (crossQ (edgeE E) (edgeV E)))) ≠ 0 := by
      rw [toRat_qMul, toRat_dotQ, toRat_dotQ, toRatVec_crossQ, toRatVec_crossQ]
      exact hD.ne'
    have hmabs : toRat (Int.ofNat m.natAbs, 0) = |(m : ℚ)| := by
      unfold toRat
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_zero, zero_add, div_one]
      have : ((m.natAbs : ℤ) : ℚ) = |(m : ℚ)| := by rw [Int.natCast_natAbs, Int.cast_abs]
      simpa only [Int.cast_natCast] using this
    rw [toRat_qDiv _ _ hDne, toRat_qDiv _ _ hDne]
    simp only [toRat_qSub, toRat_qMul, toRat_qAbs, toRat_dotQ, toRatVec_crossQ, hmabs]
    have h2 : toRat (2, 0) = 2 := by simp [toRat]
    rw [h2]
    ext <;> dsimp only [a, b, e, u, v] <;> ring
  rw [hphase_eq]
  have hangle : edgeAngleR E = Real.arccos ((dotRat a b : ℝ) / Real.sqrt (dotRat a a * dotRat b b : ℚ)) := by
    unfold edgeAngleR
    dsimp only
    have hc1 : cross3 (toRealVec (edgeE E)) (toRealVec (edgeU E)) = toRealVec (crossQ (edgeE E) (edgeU E)) := cross3_toRealVec _ _
    have hc2 : cross3 (toRealVec (edgeE E)) (toRealVec (edgeV E)) = toRealVec (crossQ (edgeE E) (edgeV E)) := cross3_toRealVec _ _
    rw [hc1, hc2]
    have hd1 : dot3 (toRealVec (crossQ (edgeE E) (edgeU E))) (toRealVec (edgeV E)) = (dotRat a v : ℝ) := by
      rw [dot3_toRealVec, toRatVec_crossQ]
    have hd2 : dot3 (toRealVec (crossQ (edgeE E) (edgeV E))) (toRealVec (edgeU E)) = -(dotRat a v : ℝ) := by
      rw [dot3_toRealVec, toRatVec_crossQ]
      have : dotRat b u = -dotRat a v := by simp [a, b, dotRat, crossRat]; ring
      rw [this, Rat.cast_neg]
    have haa_nn : 0 ≤ (dotRat a a : ℝ) := by
      have : 0 ≤ dotRat a a := add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
      exact_mod_cast this
    have hbb_nn : 0 ≤ (dotRat b b : ℝ) := by
      have : 0 ≤ dotRat b b := add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
      exact_mod_cast this
    have hdot_neg_left (w1 w2 : R3) : dot3 (fun k => -w1 k) w2 = -dot3 w1 w2 := by
      simp [dot3, Fin.sum_univ_three]
    have hdot_neg_right (w1 w2 : R3) : dot3 w1 (fun k => -w2 k) = -dot3 w1 w2 := by
      simp [dot3, Fin.sum_univ_three]
    have hnorm_neg (w : R3) : norm3 (fun k => -w k) = norm3 w := by
      unfold norm3
      congr 1
      simp [dot3, Fin.sum_univ_three]
    have hnorm_a : norm3 (toRealVec (crossQ (edgeE E) (edgeU E))) = Real.sqrt (dotRat a a : ℝ) := by
      unfold norm3
      rw [dot3_toRealVec, toRatVec_crossQ]
    have hnorm_b : norm3 (toRealVec (crossQ (edgeE E) (edgeV E))) = Real.sqrt (dotRat b b : ℝ) := by
      unfold norm3
      rw [dot3_toRealVec, toRatVec_crossQ]
    have hdab : dot3 (toRealVec (crossQ (edgeE E) (edgeU E))) (toRealVec (crossQ (edgeE E) (edgeV E))) = (dotRat a b : ℝ) := by
      rw [dot3_toRealVec, toRatVec_crossQ, toRatVec_crossQ]
    rw [hd1, hd2]
    have hv' : (dotRat a v : ℝ) ≠ 0 := by exact_mod_cast hv
    rcases lt_or_gt_of_ne hv' with hlt | hgt
    · have hnot : ¬ (-(dotRat a v : ℝ) < 0) := by linarith
      simp only [hlt, hnot, ↓reduceIte, hdot_neg_left, hnorm_neg, neg_neg, hdab, hnorm_a, hnorm_b]
      rw [← Real.sqrt_mul haa_nn, Rat.cast_mul]
    · have hnot : ¬ ((dotRat a v : ℝ) < 0) := by linarith
      have hneg : -(dotRat a v : ℝ) < 0 := by linarith
      simp only [hnot, hneg, ↓reduceIte, hdot_neg_right, hnorm_neg, neg_neg, hdab, hnorm_a, hnorm_b]
      rw [← Real.sqrt_mul haa_nn, Rat.cast_mul]
  rw [hangle]
  exact phase_correct d _ _ _ hd.le (by positivity) hD hg

private lemma classL_pos_and_dvd (r : QEnc) (cls : List EdgeQ) :
    0 < classL r cls ∧ ∀ E ∈ cls, ((qSqrt (qDiv (edgeSqLen E) r)).2 + 1) ∣ classL r cls := by
  have aux (acc : ℕ) (hacc : 0 < acc) (L : List EdgeQ) :
      0 < L.foldl (fun a E => a * ((qSqrt (qDiv (edgeSqLen E) r)).2 + 1)) acc ∧
      acc ∣ L.foldl (fun a E => a * ((qSqrt (qDiv (edgeSqLen E) r)).2 + 1)) acc ∧
      ∀ E ∈ L, ((qSqrt (qDiv (edgeSqLen E) r)).2 + 1) ∣
        L.foldl (fun a E => a * ((qSqrt (qDiv (edgeSqLen E) r)).2 + 1)) acc := by
    induction L generalizing acc with
    | nil => exact ⟨hacc, dvd_refl _, fun _ h => absurd h (List.not_mem_nil)⟩
    | cons e es ih =>
      simp only [List.foldl_cons]
      have hpos' : 0 < acc * ((qSqrt (qDiv (edgeSqLen e) r)).2 + 1) :=
        Nat.mul_pos hacc (Nat.succ_pos _)
      obtain ⟨h1, h2, h3⟩ := ih _ hpos'
      refine ⟨h1, dvd_trans (dvd_mul_right _ _) h2, fun E hE => ?_⟩
      rcases List.mem_cons.mp hE with rfl | hEs
      · exact dvd_trans (dvd_mul_left _ _) h2
      · exact h3 E hEs
  obtain ⟨h1, _, h3⟩ := aux 1 (by decide) cls
  exact ⟨h1, h3⟩

private lemma classReps_props (es : List EdgeQ) (hpos : ∀ E ∈ es, 0 < toRat (edgeSqLen E)) :
    (∀ r ∈ classReps es, 0 < toRat r) ∧
    (∀ E ∈ es, ∃ r ∈ classReps es, sameClassB (edgeSqLen E) r = true) ∧
    (classReps es).Pairwise (fun r₁ r₂ => ∀ q : ℚ, toRat r₁ ≠ q ^ 2 * toRat r₂) := by
  have aux (acc : List QEnc)
      (hacc_pos : ∀ r ∈ acc, 0 < toRat r)
      (hacc_pw : acc.Pairwise (fun r₁ r₂ => ∀ q : ℚ, toRat r₁ ≠ q ^ 2 * toRat r₂))
      (L : List EdgeQ) (hL_pos : ∀ E ∈ L, 0 < toRat (edgeSqLen E)) :
      let res := L.foldl (fun reps E => addRep reps (edgeSqLen E)) acc
      (∀ r ∈ res, 0 < toRat r) ∧
      (∀ r ∈ acc, r ∈ res) ∧
      (∀ E ∈ L, ∃ r ∈ res, sameClassB (edgeSqLen E) r = true) ∧
      res.Pairwise (fun r₁ r₂ => ∀ q : ℚ, toRat r₁ ≠ q ^ 2 * toRat r₂) := by
    induction L generalizing acc with
    | nil =>
      exact ⟨hacc_pos, fun _ h => h, fun _ h => absurd h List.not_mem_nil, hacc_pw⟩
    | cons e es ih =>
      simp only [List.foldl_cons]
      have he_pos : 0 < toRat (edgeSqLen e) := hL_pos e List.mem_cons_self
      have hL'_pos : ∀ E ∈ es, 0 < toRat (edgeSqLen E) :=
        fun E hE => hL_pos E (List.mem_cons_of_mem _ hE)
      by_cases hany : acc.any (sameClassB (edgeSqLen e)) = true
      · have hstep : addRep acc (edgeSqLen e) = acc := by simp [addRep, hany]
        rw [hstep]
        obtain ⟨h1, h2, h3, h4⟩ := ih acc hacc_pos hacc_pw hL'_pos
        refine ⟨h1, h2, fun E hE => ?_, h4⟩
        rcases List.mem_cons.mp hE with rfl | hEs
        · rw [List.any_eq_true] at hany
          obtain ⟨r, hr, hsame⟩ := hany
          exact ⟨r, h2 r hr, hsame⟩
        · exact h3 E hEs
      · have hstep : addRep acc (edgeSqLen e) = edgeSqLen e :: acc := by simp [addRep, hany]
        rw [hstep]
        have hpos' : ∀ r ∈ edgeSqLen e :: acc, 0 < toRat r := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact he_pos
          · exact hacc_pos r hr'
        have hpw' : (edgeSqLen e :: acc).Pairwise (fun r₁ r₂ => ∀ q : ℚ, toRat r₁ ≠ q ^ 2 * toRat r₂) := by
          rw [List.pairwise_cons]
          refine ⟨fun r hr q hq => ?_, hacc_pw⟩
          apply hany
          rw [List.any_eq_true]
          exact ⟨r, hr, (sameClassB_iff he_pos (hacc_pos r hr)).mpr ⟨q, hq⟩⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih (edgeSqLen e :: acc) hpos' hpw' hL'_pos
        refine ⟨h1, fun r hr => h2 r (List.mem_cons_of_mem _ hr), fun E hE => ?_, h4⟩
        rcases List.mem_cons.mp hE with rfl | hEs
        · refine ⟨edgeSqLen E, h2 _ List.mem_cons_self, (sameClassB_iff he_pos he_pos).mpr ⟨1, by ring⟩⟩
        · exact h3 E hEs
  obtain ⟨h1, _, h3, h4⟩ := aux [] (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil es hpos
  exact ⟨h1, h3, h4⟩

private lemma polyDehnEqB_iff {P Q : List QTet} (hP : ValidPoly P) (hQ : ValidPoly Q) :
    polyDehnEqB P Q = true ↔ polyDehn P = polyDehn Q := by
  let es := allEdgesQ P Q
  have hes_valid := allEdgesQ_valid hP hQ
  have hes_pos : ∀ E ∈ es, 0 < toRat (edgeSqLen E) := fun E hE => (hes_valid E hE).2.2
  let reps := classReps es
  obtain ⟨hreps_pos, hreps_cov, hreps_pw⟩ := classReps_props es hes_pos
  have hreps_neq : ∀ i j : Fin reps.length, i ≠ j →
      ∀ q : ℚ, toRat (reps[i.1]) ≠ q ^ 2 * toRat (reps[j.1]) := by
    intro i j hij q hq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hreps_pw i.1 j.1 i.2 j.2 hlt q hq
    · have hi := hreps_pos reps[i.1] (List.getElem_mem _)
      have hqne : q ≠ 0 := by
        intro h0
        rw [h0] at hq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hq
        linarith
      apply List.pairwise_iff_getElem.mp hreps_pw j.1 i.1 j.2 i.2 hgt q⁻¹
      change toRat reps[j.1] = q⁻¹ ^ 2 * toRat reps[i.1]
      rw [hq, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hqne), one_mul]
  let cls (i : Fin reps.length) : List EdgeQ := es.filter (fun E => sameClassB (edgeSqLen E) reps[i])
  let L (i : Fin reps.length) : ℕ := classL reps[i] (cls i)
  let dBase (i : Fin reps.length) : QEnc := qDiv reps[i] (Int.ofNat (L i * L i), 0)
  have hLpos (i : Fin reps.length) : 0 < L i := (classL_pos_and_dvd reps[i] (cls i)).1
  have hdBase_val (i : Fin reps.length) :
      toRat (dBase i) = toRat reps[i] / ((L i : ℚ) ^ 2) := by
    have hne : toRat (Int.ofNat (L i * L i), 0) ≠ 0 := by
      unfold toRat
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_zero, zero_add, div_one]
      have : 0 < L i * L i := Nat.mul_pos (hLpos i) (hLpos i)
      exact_mod_cast this.ne'
    rw [toRat_qDiv _ _ hne]
    congr 1
    unfold toRat
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_zero, zero_add, div_one, sq]
    push_cast
    rfl
  have hdBase_pos (i : Fin reps.length) : 0 < toRat (dBase i) := by
    rw [hdBase_val]
    have hri := hreps_pos reps[i] (List.getElem_mem _)
    have hLi : (0 : ℚ) < (L i : ℚ) := by exact_mod_cast hLpos i
    positivity
  let w (i : Fin reps.length) : ℝ := Real.sqrt (toRat (dBase i))
  have hw_sq (i : Fin reps.length) : w i ^ 2 = (toRat (dBase i) : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast (hdBase_pos i).le)
  have hw_ne (i : Fin reps.length) : w i ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast hdBase_pos i)).ne'
  have hw_li : LinearIndependent ℚ w := by
    refine independent_lengths w hw_ne (fun i => ⟨toRat (dBase i), hw_sq i⟩) ?_
    intro i j hij q he
    have hh := congrArg (fun z : ℝ => z ^ 2) ((div_eq_iff (hw_ne j)).mp he)
    rw [mul_pow, hw_sq, hw_sq] at hh
    have hq' : toRat (dBase i) = q ^ 2 * toRat (dBase j) := by exact_mod_cast hh
    rw [hdBase_val, hdBase_val] at hq'
    have hLi : (L i : ℚ) ≠ 0 := by exact_mod_cast (hLpos i).ne'
    have hLj : (L j : ℚ) ≠ 0 := by exact_mod_cast (hLpos j).ne'
    apply hreps_neq i j hij (q * (L i : ℚ) / (L j : ℚ))
    have h1 : toRat reps[i.1] = (q ^ 2 * (toRat reps[j.1] / (L j : ℚ) ^ 2)) * (L i : ℚ) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hLi)).mp hq'
    rw [h1]
    field_simp
  have hedge_info (i : Fin reps.length) (E : EdgeQ) (hE : E ∈ cls i) :
      let m := edgeWeight reps[i] (L i) E
      m ≠ 0 ∧
      toRat (edgeSqLen E) = (m : ℚ) ^ 2 * toRat (dBase i) ∧
      ((m : ℝ) * w i) = (edgeSgn E : ℝ) * norm3 (toRealVec (edgeE E)) ∧
      tracks (toRat (dBase i)) (toRat (edgePhaseQ m E).1, toRat (edgePhaseQ m E).2) (2 * edgeAngleR E) := by
    have hEmem : E ∈ es := (List.mem_filter.mp hE).1
    have hEsame : sameClassB (edgeSqLen E) reps[i] = true := (List.mem_filter.mp hE).2
    obtain ⟨hsgn, hvol, hsqpos⟩ := hes_valid E hEmem
    have hri := hreps_pos reps[i] (List.getElem_mem _)
    have hrho_sq := toRat_qSqrt_sq (qDiv (edgeSqLen E) reps[i]) hEsame
    rw [toRat_qDiv _ _ hri.ne'] at hrho_sq
    let rho := qSqrt (qDiv (edgeSqLen E) reps[i])
    have hdvd : (rho.2 + 1) ∣ L i := (classL_pos_and_dvd reps[i] (cls i)).2 E hE
    have hrat_eq : ((rho.1 * Int.ofNat (L i / (rho.2 + 1)) : ℤ) : ℚ) = toRat rho * (L i : ℚ) := by
      unfold toRat
      have hdpos : (0 : ℚ) < (rho.2 : ℚ) + 1 := by positivity
      have hdiv : ((L i / (rho.2 + 1) : ℕ) : ℚ) * ((rho.2 : ℚ) + 1) = (L i : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
      rw [div_mul_eq_mul_div, eq_div_iff hdpos.ne', mul_assoc, hdiv]
    have hmul_pos : 0 < ((rho.1 * Int.ofNat (L i / (rho.2 + 1)) : ℤ) : ℚ) := by
      rw [hrat_eq]
      have hLi : (0 : ℚ) < (L i : ℚ) := by exact_mod_cast hLpos i
      exact mul_pos hrho_sq.1 hLi
    have hm_eq : (edgeWeight reps[i] (L i) E : ℚ) = (edgeSgn E : ℚ) * (toRat rho * (L i : ℚ)) := by
      unfold edgeWeight
      change ((edgeSgn E * (rho.1 * Int.ofNat (L i / (rho.2 + 1))) : ℤ) : ℚ) = _
      rw [Int.cast_mul, hrat_eq]
    have hm_ne : edgeWeight reps[i] (L i) E ≠ 0 := by
      intro h0
      have h0q : (edgeWeight reps[i] (L i) E : ℚ) = 0 := by exact_mod_cast h0
      rw [hm_eq] at h0q
      have hLi : (0 : ℚ) < (L i : ℚ) := by exact_mod_cast hLpos i
      have h1 : (edgeSgn E : ℚ) ≠ 0 := by rcases hsgn with h | h <;> simp [h]
      have h2 : toRat rho * (L i : ℚ) ≠ 0 := (mul_pos hrho_sq.1 hLi).ne'
      exact mul_ne_zero h1 h2 h0q
    have hm_sq : toRat (edgeSqLen E) = (edgeWeight reps[i] (L i) E : ℚ) ^ 2 * toRat (dBase i) := by
      rw [hm_eq, hdBase_val]
      have hsgn2 : (edgeSgn E : ℚ) ^ 2 = 1 := by rcases hsgn with h | h <;> simp [h]
      have hLi : (L i : ℚ) ≠ 0 := by exact_mod_cast (hLpos i).ne'
      have hsq' : toRat rho ^ 2 * toRat reps[i] = toRat (edgeSqLen E) :=
        (eq_div_iff hri.ne').mp hrho_sq.2
      calc toRat (edgeSqLen E) = toRat rho ^ 2 * toRat reps[i] := hsq'.symm
        _ = ((edgeSgn E : ℚ) * (toRat rho * (L i : ℚ))) ^ 2 * (toRat reps[i] / (L i : ℚ) ^ 2) := by
            rw [mul_pow, hsgn2, one_mul, mul_pow]
            field_simp
    have hlen : ((edgeWeight reps[i] (L i) E : ℝ) * w i) = (edgeSgn E : ℝ) * norm3 (toRealVec (edgeE E)) := by
      have hm_r : (edgeWeight reps[i] (L i) E : ℝ) = (edgeSgn E : ℝ) * ((toRat rho : ℝ) * (L i : ℝ)) := by
        exact_mod_cast hm_eq
      rw [hm_r, mul_assoc]
      congr 1
      have hnn1 : 0 ≤ (toRat rho : ℝ) * (L i : ℝ) * w i := by
        have h1 : (0 : ℝ) < toRat rho := by exact_mod_cast hrho_sq.1
        have h2 : (0 : ℝ) < L i := by exact_mod_cast hLpos i
        have h3 : 0 ≤ w i := Real.sqrt_nonneg _
        positivity
      have hnn2 : 0 ≤ norm3 (toRealVec (edgeE E)) := Real.sqrt_nonneg _
      have hsq_eq : ((toRat rho : ℝ) * (L i : ℝ) * w i) ^ 2 = (norm3 (toRealVec (edgeE E))) ^ 2 := by
        rw [mul_pow, mul_pow, hw_sq, norm3, Real.sq_sqrt (by
          rw [dot3_toRealVec]; exact_mod_cast (by rw [← toRat_dotQ]; exact hsqpos.le))]
        rw [dot3_toRealVec, ← toRat_dotQ]
        have : toRat (edgeSqLen E) = toRat rho ^ 2 * (L i : ℚ) ^ 2 * toRat (dBase i) := by
          rw [hdBase_val]
          have hLi : (L i : ℚ) ≠ 0 := by exact_mod_cast (hLpos i).ne'
          have hsq' : toRat rho ^ 2 * toRat reps[i] = toRat (edgeSqLen E) :=
            (eq_div_iff hri.ne').mp hrho_sq.2
          rw [← hsq']; field_simp
        change ((toRat rho : ℝ) ^ 2 * (L i : ℝ) ^ 2) * (toRat (dBase i) : ℝ) = (toRat (edgeSqLen E) : ℝ)
        exact_mod_cast this.symm
      nlinarith
    exact ⟨hm_ne, hm_sq, hlen, edgeAngleR_tracks (toRat (dBase i)) (hdBase_pos i) _ E hm_ne hvol hm_sq⟩
  have hcls_contrib (i : Fin reps.length) :
      ((cls i).map edgeTensor).sum =
        contribution (w i) (edgeWeight reps[i] (L i)) edgeAngleR (cls i) := by
    unfold contribution
    congr 1
    apply List.map_congr_left
    intro E hE
    unfold edgeTensor
    rw [(hedge_info i E hE).2.2.1]
  have hsum_part :
      ∑ i : Fin reps.length, ((cls i).map edgeTensor).sum = (es.map edgeTensor).sum := by
    have huniq (E : EdgeQ) (hE : E ∈ es) :
        ∃! i : Fin reps.length, sameClassB (edgeSqLen E) reps[i] = true := by
      obtain ⟨r, hr, hsame⟩ := hreps_cov E hE
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      refine ⟨⟨i, hi⟩, hsame, fun j hj => ?_⟩
      by_contra hne
      have h1 := (sameClassB_iff (hes_pos E hE) (hreps_pos reps[i] (List.getElem_mem _))).mp hsame
      have h2 := (sameClassB_iff (hes_pos E hE) (hreps_pos reps[j.1] (List.getElem_mem _))).mp hj
      obtain ⟨q1, hq1⟩ := h1
      obtain ⟨q2, hq2⟩ := h2
      have hq2ne : q2 ≠ 0 := by
        intro h0; rw [h0] at hq2; simp at hq2; linarith [hes_pos E hE]
      apply hreps_neq j ⟨i, hi⟩ hne (q1 / q2)
      have h3 : q2 ^ 2 * toRat reps[j.1] = q1 ^ 2 * toRat reps[i] := by linarith
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hq2ne)]
      linarith
    have aux (L' : List EdgeQ) (hsub : ∀ E ∈ L', E ∈ es) :
        ∑ i : Fin reps.length, ((L'.filter (fun E => sameClassB (edgeSqLen E) reps[i])).map edgeTensor).sum =
          (L'.map edgeTensor).sum := by
      induction L' with
      | nil => simp
      | cons E t ih =>
        have hE : E ∈ es := hsub E List.mem_cons_self
        have ht : ∀ F ∈ t, F ∈ es := fun F hF => hsub F (List.mem_cons_of_mem _ hF)
        obtain ⟨i0, hi0, huniq0⟩ := huniq E hE
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have hsplit : ∀ i : Fin reps.length,
            (((if sameClassB (edgeSqLen E) reps[i] = true then
                E :: t.filter (fun F => sameClassB (edgeSqLen F) reps[i])
              else t.filter (fun F => sameClassB (edgeSqLen F) reps[i])).map edgeTensor).sum) =
            (if i = i0 then edgeTensor E else 0) +
              ((t.filter (fun F => sameClassB (edgeSqLen F) reps[i])).map edgeTensor).sum := by
          intro i
          by_cases hii0 : i = i0
          · subst hii0
            rw [if_pos hi0, if_pos rfl]
            simp
          · have hfalse : ¬ (sameClassB (edgeSqLen E) reps[i] = true) := fun h => hii0 (huniq0 i h)
            rw [if_neg hfalse, if_neg hii0, zero_add]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ih ht]
        simp
    exact aux es (fun _ h => h)
  have hrun_eq (i : Fin reps.length) :
      (toRat (runClassQ reps[i] (L i) (dBase i) (cls i)).1,
       toRat (runClassQ reps[i] (L i) (dBase i) (cls i)).2) =
      runRat (toRat (dBase i)) (edgeWeight reps[i] (L i))
        (fun E => (toRat (edgePhaseQ (edgeWeight reps[i] (L i) E) E).1,
                   toRat (edgePhaseQ (edgeWeight reps[i] (L i) E) E).2)) (cls i) := by
    unfold runClassQ
    induction cls i with
    | nil => simp [runRat, toRat_qOne, toRat_qZero]
    | cons E t ih =>
      have hstep : ∀ x acc, runClassStep ((reps[i], L i, dBase i), x, acc) =
          mixQ (dBase i) (powerQ (dBase i) (edgePhaseQ (edgeWeight reps[i] (L i) x) x)
            (edgeWeight reps[i] (L i) x)) acc := fun _ _ => rfl
      rw [List.foldr_cons, hstep, toRat_mixQ, toRat_powerQ, ih]
      rfl
  have htest_i (i : Fin reps.length) :
      testClassB es reps[i] = true ↔
        period (totalAngle (edgeWeight reps[i] (L i)) edgeAngleR (cls i)) := by
    unfold testClassB testClassOfCls
    change qEqB (iterQ (dBase i) (runClassQ reps[i] (L i) (dBase i) (cls i)) 12).1 qOne = true ↔ _
    rw [qEqB_iff, toRat_qOne]
    have hit := congrArg Prod.fst (toRat_iterQ (dBase i) (runClassQ reps[i] (L i) (dBase i) (cls i)) 12)
    dsimp only at hit
    rw [hit, hrun_eq i]
    exact test_iff (hdBase_pos i).le (edgeWeight reps[i] (L i))
      (fun E hE => (hedge_info i E hE).2.2.2)
  have hmain_iff :
      polyDehn P - polyDehn Q = 0 ↔ ∀ i : Fin reps.length, testClassB es reps[i] = true := by
    rw [← sum_allEdgesQ, ← hsum_part]
    simp_rw [hcls_contrib, contribution_eq, separate hw_li, ← htest_i]
  rw [← sub_eq_zero (a := polyDehn P) (b := polyDehn Q), hmain_iff]
  unfold polyDehnEqB
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact h reps[i] (List.getElem_mem _)
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact h ⟨i, hi⟩

/-! ### Section 8: Reduction hypotheses H1, H2 and Kleene search (`main`) -/

private def premB (p : List QTet × List QTet) : Bool :=
  validPolyB p.1 && validPolyB p.2 && polyVolEqB p.1 p.2 && polyDehnEqB p.1 p.2

private lemma premB_iff (P Q : List QTet) :
    premB (P, Q) = true ↔
      ValidPoly P ∧ ValidPoly Q ∧ polyVol P = polyVol Q ∧ polyDehn P = polyDehn Q := by
  unfold premB
  simp only [Bool.and_eq_true, validPolyB_iff, polyVolEqB_iff]
  constructor
  · rintro ⟨⟨⟨hP, hQ⟩, hvol⟩, hdehn⟩
    exact ⟨hP, hQ, hvol, (polyDehnEqB_iff hP hQ).mp hdehn⟩
  · rintro ⟨hP, hQ, hvol, hdehn⟩
    exact ⟨⟨⟨hP, hQ⟩, hvol⟩, (polyDehnEqB_iff hP hQ).mpr hdehn⟩

private lemma primrec_premB : Primrec premB :=
  primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_validPolyB.comp Primrec.fst)
        (primrec_validPolyB.comp Primrec.snd))
      primrec_polyVolEqB)
    primrec_polyDehnEqB

private lemma computable_search {α β : Type*} [Primcodable α] [Primcodable β]
    (d : β) (prem : α → Bool) (hprem : Computable prem)
    (check : α × β → Bool) (hcheck : Computable check)
    (hex : ∀ x, prem x = true → ∃ y : β, check (x, y) = true) :
    ∃ f : α → β, Computable f ∧ ∀ x, prem x = true → check (x, f x) = true := by
  let testN : α × ℕ → Bool := fun p =>
    if prem p.1 then
      Option.casesOn (Encodable.decode (α := β) p.2) false (fun y => check (p.1, y))
    else true
  have htestN_comp : Computable testN := by
    have hprem' : Computable (fun p : α × ℕ => prem p.1) := hprem.comp Computable.fst
    have hdec : Computable (fun p : α × ℕ => Encodable.decode (α := β) p.2) :=
      (Primrec.decode.comp Primrec.snd).to_comp
    have hmatch : Computable (fun p : α × ℕ =>
        Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := β) p.2) false
          (fun y => check (p.1, y))) :=
      Computable.option_casesOn hdec (Computable.const false)
        (Computable.to₂ <| hcheck.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
    exact (Computable.cond hprem' hmatch (Computable.const true)).of_eq fun p => by
      dsimp only [testN]
      cases prem p.1 <;> rfl
  let P_search (x : α) (n : ℕ) : Prop := testN (x, n) = true
  have : DecidableRel P_search := fun x n => inferInstanceAs (Decidable (testN (x, n) = true))
  have hP_comp : ComputablePred (fun p : α × ℕ => P_search p.1 p.2) :=
    ComputablePred.computable_iff.mpr ⟨testN, htestN_comp, funext fun _ => propext Iff.rfl⟩
  have hP_ex : ∀ x : α, ∃ n : ℕ, P_search x n := by
    intro x
    by_cases hpr : prem x = true
    · obtain ⟨y, hy⟩ := hex x hpr
      refine ⟨Encodable.encode y, ?_⟩
      simp [P_search, testN, hpr, hy]
    · refine ⟨0, ?_⟩
      have hfalse : prem x = false := Bool.eq_false_iff.mpr hpr
      simp [P_search, testN, hfalse]
  let idx : α → ℕ := fun x => Nat.find (hP_ex x)
  have hidx_comp : Computable idx := Computable.find hP_comp hP_ex
  let f : α → β := fun x => Option.casesOn (Encodable.decode (α := β) (idx x)) d id
  have hf_comp : Computable f :=
    Computable.option_casesOn (Primrec.decode.to_comp.comp hidx_comp) (Computable.const d)
      (Computable.to₂ Computable.snd)
  refine ⟨f, hf_comp, fun x hpr => ?_⟩
  have hspec : testN (x, idx x) = true := Nat.find_spec (hP_ex x)
  simp only [testN, hpr, ↓reduceIte] at hspec
  cases hdec : Encodable.decode (α := β) (idx x) with
  | none => rw [hdec] at hspec; simp at hspec
  | some y =>
    rw [hdec] at hspec
    have hfy : f x = y := by simp [f, hdec]
    rwa [hfy]

/-- Existence of a sound and complete computable verifier for algebraic scissors certificates. -/
def H1 : Prop :=
  ∃ check : List QTet × List QTet × List (AlgTet × AlgIso) → Bool,
    Computable check ∧
    (∀ P Q cert, check (P, Q, cert) = true → ValidScissorsCert P Q cert) ∧
    (∀ P Q, ValidPoly P → ValidPoly Q →
      (∃ cert, ValidScissorsCert P Q cert) →
      ∃ cert, check (P, Q, cert) = true)

/-- Algebraic Sydler theorem: equal volume and Dehn invariant imply an algebraic dissection. -/
def H2 : Prop :=
  ∀ P Q : List QTet,
    ValidPoly P → ValidPoly Q →
    polyVol P = polyVol Q → polyDehn P = polyDehn Q →
    ∃ cert : List (AlgTet × AlgIso), ValidScissorsCert P Q cert

theorem main : H1 → H2 → type_of% @OMA.S_mo_370516.main := by
  rintro ⟨check, hcheck_comp, hcheck_sound, hcheck_complete⟩ h2
  let check' : (List QTet × List QTet) × List (AlgTet × AlgIso) → Bool :=
    fun p => check (p.1.1, p.1.2, p.2)
  have hcheck'_comp : Computable check' :=
    hcheck_comp.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
  obtain ⟨f, hf_comp, hf_spec⟩ := computable_search (α := List QTet × List QTet)
    (β := List (AlgTet × AlgIso)) [] premB primrec_premB.to_comp check' hcheck'_comp (by
      rintro ⟨P, Q⟩ hpr
      obtain ⟨hP, hQ, hvol, hdehn⟩ := (premB_iff P Q).mp hpr
      obtain ⟨cert0, hcert0⟩ := h2 P Q hP hQ hvol hdehn
      exact hcheck_complete P Q hP hQ ⟨cert0, hcert0⟩)
  refine ⟨f, hf_comp, fun P Q hP hQ hvol hdehn => ?_⟩
  have hpr : premB (P, Q) = true := (premB_iff P Q).mpr ⟨hP, hQ, hvol, hdehn⟩
  exact hcheck_sound P Q (f (P, Q)) (hf_spec (P, Q) hpr)

end OMA.R_mo_370516_R1
