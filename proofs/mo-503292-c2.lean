import OMAStatements.S_mo_503292_c2
open OMA.S_mo_503292_c2

namespace WhiteheadProof
open Module.Relations
noncomputable section
variable {k : ℕ} {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma tu : t * u = 1 := by
  rw [t, u, ← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 by decide, LaurentPolynomial.T_zero]

lemma ut : u * t = 1 := by rw [mul_comm, tu]

/-- 逐个代入四次下穿。两股的平移量相同，所以上股记录尚未确定时，颜色差也保持不变。 -/
lemma cable_step (K : Companion k) (f : Gen k → M) (l : List (List (Move k)))
    (i : Fin k) (b : Bool) :
    run f (l ++ [cable K i]) b = run f l b +
      ((sign (K.positive i) : R) * (1 - t)) • (f (some (i,false)) - f (some (i,true))) := by
  unfold run
  cases h : K.positive i <;> cases b <;>
    simp [List.foldl_append, cable, h, step, cross, sign, sub_smul, smul_add, smul_sub,
      smul_smul, tu] <;> abel

lemma twist_step (f : Gen k → M) (l : List (List (Move k))) (s b : Bool) :
    run f (l ++ [twist s]) b = run f l b +
      ((sign s : R) * (1 - t)) • (run f l false - run f l true) := by
  unfold run
  cases s <;> cases b <;>
    simp [List.foldl_append, twist, step, cross, sign, sub_smul, smul_sub,
      smul_smul, ut] <;> abel

lemma gap (K : Companion k) (f : Gen k → M) (l : List (Fin k)) :
    run f (l.map (cable K)) false - run f (l.map (cable K)) true = f none := by
  induction l using List.reverseRecOn with
  | nil => simp [run, start]
  | append_singleton l i ih =>
    rw [List.map_append, List.map_singleton, cable_step, cable_step, add_sub_add_right_eq_sub, ih]

/-- 上穿读数位于补充扭转之前，故可直接取伴随结下穿序列的前缀。 -/
lemma reads (K : Companion k) (n : ℤ) (s : Bool) (i : Fin k) :
    (whitehead K n s).blocks.take ((whitehead K n s).readAt i) =
      (K.under.take (K.overAt i).val).map (cable K) := by
  have h : K.under.length = k := by simpa using K.once.length_eq
  simp only [whitehead]
  rw [List.take_append_of_le_length (by rw [List.length_map, h]; exact Nat.le_of_lt_succ (K.overAt i).isLt), ← List.map_take]

def track (w : ℤ) (d : M) (b : Bool) : M :=
  (if b then -d else 0) + ((w : R) * (1 - t)) • d

def Consistent (f : Gen k → M) : Prop :=
  ∀ i : Fin k, f (some (i,false)) - f (some (i,true)) = f none

/-- 读数满足颜色差条件时，各交叉的贡献按符号相加。 -/
lemma travel (K : Companion k) {f : Gen k → M} (hf : Consistent f)
    (l : List (Fin k)) (b : Bool) :
    run f (l.map (cable K)) b = track (writhe K l) (f none) b := by
  induction l using List.reverseRecOn with
  | nil => simp [run, start, writhe, track]
  | append_singleton l i ih =>
    rw [List.map_append, List.map_singleton, cable_step, ih, hf]
    simp [track, writhe, add_mul, add_smul, add_assoc]

lemma twisted (K : Companion k) {f : Gen k → M} (hf : Consistent f)
    (a : ℕ) (s b : Bool) :
    run f (K.under.map (cable K) ++ List.replicate a (twist s)) b =
      track (writhe K K.under + a * sign s) (f none) b := by
  induction a generalizing b with
  | zero => simpa using travel K hf K.under b
  | succ a ih =>
    rw [List.replicate_succ', ← List.append_assoc, twist_step, ih, ih, ih]
    simp only [track, Bool.false_eq_true, if_false, if_true, zero_add,
      Nat.cast_succ, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Int.cast_one]
    module

lemma finish (K : Companion k) {f : Gen k → M} (hf : Consistent f)
    (n : ℤ) (s b : Bool) :
    run f (whitehead K n s).blocks b = track n (f none) b := by
  let r := n - writhe K K.under
  have h : (r.natAbs : ℤ) * sign (decide (0 ≤ r)) = r := by
    rw [Int.natCast_natAbs]
    by_cases hr : 0 ≤ r
    · simp [sign, hr, abs_of_nonneg hr]
    · simp [sign, hr, abs_of_neg (lt_of_not_ge hr)]
  simp only [whitehead, twisted K hf]
  rw [h, show writhe K K.under + r = n by unfold r; omega]

def poly (n : ℤ) (s : Bool) : R := 1 + ((sign s * n : ℤ) : R) * (2 - t - u)

lemma poly_pos (n : ℤ) : t * poly n true = t - (1 - t) * (n * (1 - t)) := by
  simp [poly, sign]
  linear_combination -(n : R) * tu

lemma poly_neg (n : ℤ) : poly n false = 1 - (1 - u) * (n * (1 - t)) := by
  simp [poly, sign]
  linear_combination (n : R) * tu

/-- 闭合的两个关系互为相反数。正 clasp 的关系还带有可逆因子 t。 -/
lemma clasp_defect (K : Companion k) {f : Gen k → M} (hf : Consistent f)
    (n : ℤ) (s b : Bool) :
    defect (whitehead K n s) f (.inr b) =
      let a := (if s then t else (1 : R)) • (poly n s • f none)
      if b then -a else a := by
  have h : (whitehead K n s).closure = clasp s := rfl
  cases s <;> cases b <;>
    simp only [defect, h, clasp, portColor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true, finish K hf, track, start, cross, smul_smul,
      poly_pos, poly_neg] <;> module

def color (K : Companion k) (d : M) : Gen k → M
  | none => d
  | some (i,b) => track (writhe K (K.under.take (K.overAt i).val)) d b

lemma consistent_color (K : Companion k) (d : M) : Consistent (color K d) := by
  intro i
  simp [color, track]

/-- 在任意系数模中，给定起点差 d 后，全部读数唯一确定。存在解恰好要求多项式消去 d。 -/
lemma solve (K : Companion k) (n : ℤ) (s : Bool) (f : Gen k → M) :
    (∀ r, defect (whitehead K n s) f r = 0) ↔
      poly n s • f none = 0 ∧ f = color K (f none) := by
  constructor
  · intro h
    have read (i : Fin k) (b : Bool) :
        f (some (i,b)) = run f ((K.under.take (K.overAt i).val).map (cable K)) b := by
      simpa only [defect, reads, sub_eq_zero] using h (.inl (i,b))
    have hf : Consistent f := by
      intro i
      rw [read, read, gap]
    constructor
    · have e := h (.inr false)
      rw [clasp_defect K hf] at e
      cases s
      · simpa using e
      · have e' : t • (poly n true • f none) = 0 := e
        simpa only [smul_smul, ← mul_assoc, ut, one_mul, smul_zero] using congrArg (u • ·) e'
    · funext g
      rcases g with _ | ⟨i,b⟩
      · rfl
      · rw [read, travel K hf]; rfl
  · rintro ⟨hp, he⟩
    have hf : Consistent f := by rw [he]; exact consistent_color K _
    rintro (⟨i,b⟩ | b)
    · rw [defect, reads, travel K hf, sub_eq_zero]
      exact congrFun he (some (i,b))
    · rw [clasp_defect K hf, hp]
      simp

/-- 关系式与线性映射相容，因此上述计算也适用于自由模商中的通用解。 -/
lemma map_cross (L : M →ₗ[R] N) (s : Bool) (x y : M) :
    L (cross s x y) = cross s (L x) (L y) := by cases s <;> simp [cross]

lemma map_start (L : M →ₗ[R] N) (f : Gen k → M) (b : Bool) :
    L (start f b) = start (L ∘ f) b := by cases b <;> simp [start]

lemma map_step (L : M →ₗ[R] N) (f : Gen k → M) (p : Bool → M) (m : Move k) :
    L ∘ step f p m = step (L ∘ f) (L ∘ p) m := by
  funext b
  cases m <;> simp [step, apply_ite L, map_cross]

lemma map_run (L : M →ₗ[R] N) (f : Gen k → M) (l : List (List (Move k))) (b : Bool) :
    L (run f l b) = run (L ∘ f) l b := by
  have aux (w : List (Move k)) (p : Bool → M) :
      L ∘ w.foldl (step f) p = w.foldl (step (L ∘ f)) (L ∘ p) := by
    induction w generalizing p with
    | nil => rfl
    | cons m w ih => rw [List.foldl_cons, List.foldl_cons, ih, map_step]
  have hs : L ∘ start f = start (L ∘ f) := funext (map_start L f)
  simpa only [hs, Function.comp_apply, run] using congrFun (aux l.flatten (start f)) b

lemma map_port (L : M →ₗ[R] N) (f : Gen k → M) (D : Diagram k) (a : Port) :
    L (portColor D f a) = portColor D (L ∘ f) a := by
  simp [portColor, apply_ite L, map_run, map_start]

lemma map_defect (L : M →ₗ[R] N) (f : Gen k → M) (D : Diagram k) (r : Eqn k) :
    L (defect D f r) = defect D (L ∘ f) r := by
  rcases r with ⟨i,b⟩ | b <;> simp [defect, map_run, map_cross, map_port]

lemma eval_relation (D : Diagram k) (f : Gen k → M) (r : Eqn k) :
    Finsupp.linearCombination R f ((alexander D).relation r) = defect D f r := by
  let e : Gen k → Gen k →₀ R := fun g => Finsupp.single g 1
  have h : (Finsupp.linearCombination R f) ∘ e = f := by
    funext g
    simp [e]
  change Finsupp.linearCombination R f (defect D e r) = _
  rw [map_defect, h]

lemma solution_spec (K : Companion k) (n : ℤ) (s : Bool)
    (x : (alexander (whitehead K n s)).Solution M) :
    poly n s • x.var none = 0 ∧ x.var = color K (x.var none) := by
  apply (solve K n s x.var).mp
  intro r
  exact (eval_relation (whitehead K n s) x.var r).symm.trans (x.linearCombination_var_relation r)

def oneMatrix (p : R) : Matrix (Fin 1) (Fin 1) R := fun _ _ => p

lemma one_relation (p : R) (i : Fin 1) :
    (square (oneMatrix p)).relation i = Finsupp.single (0 : Fin 1) p := by
  change Finsupp.equivFunOnFinite.symm (oneMatrix p i) = _
  apply Finsupp.ext
  intro j
  rw [Subsingleton.elim j (0 : Fin 1)]
  simp [oneMatrix]

lemma one_eval (p : R) (f : Fin 1 → M) (i : Fin 1) :
    Finsupp.linearCombination R f ((square (oneMatrix p)).relation i) = p • f 0 := by
  exact (congrArg (Finsupp.linearCombination R f) (one_relation p i)).trans
    (Finsupp.linearCombination_single R p 0)

def toSingle (K : Companion k) (n : ℤ) (s : Bool)
    (x : (alexander (whitehead K n s)).Solution M) :
    (square (oneMatrix (poly n s))).Solution M where
  var _ := x.var none
  linearCombination_var_relation i :=
    (one_eval (poly n s) (fun _ => x.var none) i).trans (solution_spec K n s x).1

def toDiagram (K : Companion k) (n : ℤ) (s : Bool)
    (y : (square (oneMatrix (poly n s))).Solution M) :
    (alexander (whitehead K n s)).Solution M where
  var := color K (y.var (0 : Fin 1))
  linearCombination_var_relation r := by
    have h : poly n s • y.var (0 : Fin 1) = 0 :=
      (one_eval (poly n s) y.var (0 : Fin 1)).symm.trans (y.linearCombination_var_relation (0 : Fin 1))
    exact (eval_relation (whitehead K n s) (color K (y.var (0 : Fin 1))) r).trans
      ((solve K n s _).mpr ⟨h, rfl⟩ r)

lemma diagram_ext (K : Companion k) (n : ℤ) (s : Bool)
    (a b : (alexander (whitehead K n s)).Quotient →ₗ[R] M)
    (h : a ((Solution.ofQuotient (alexander (whitehead K n s))).var none) =
         b ((Solution.ofQuotient (alexander (whitehead K n s))).var none)) :
    a = b := by
  let x := Solution.ofQuotient (alexander (whitehead K n s))
  apply (Solution.ofQuotient_isPresentation _).postcomp_injective
  apply Solution.ext
  exact (solution_spec K n s (x.postcomp a)).2.trans
    ((congrArg (color K) h).trans (solution_spec K n s (x.postcomp b)).2.symm)

/-- 从两个表示的通用解构造互逆线性映射，实际给出一阶方阵表示。 -/
lemma cyclic (K : Companion k) (n : ℤ) (s : Bool) :
    Nonempty ((alexander (whitehead K n s)).Quotient ≃ₗ[R]
      (square (oneMatrix (poly n s))).Quotient) := by
  let A := alexander (whitehead K n s)
  let B := square (oneMatrix (poly n s))
  let x := Solution.ofQuotient A
  let y := Solution.ofQuotient B
  let a : A.Quotient →ₗ[R] B.Quotient := (toDiagram K n s y).fromQuotient
  let b : B.Quotient →ₗ[R] A.Quotient := (toSingle K n s x).fromQuotient
  have ha : a (x.var none) = y.var (0 : Fin 1) :=
    (toDiagram K n s y).π_single none
  have hb : b (y.var (0 : Fin 1)) = x.var none :=
    (toSingle K n s x).π_single (0 : Fin 1)
  have left : b.comp a = LinearMap.id := by
    apply diagram_ext K n s
    change b (a (x.var none)) = x.var none
    rw [ha, hb]
  have right : a.comp b = LinearMap.id := by
    apply Module.Relations.Quotient.linearMap_ext
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    change a (b (y.var i)) = y.var i
    rw [hi, hb, ha]
  exact ⟨LinearEquiv.ofLinearMap a b right left⟩

end
end WhiteheadProof

open WhiteheadProof

theorem OMA.solution : type_of% @OMA.S_mo_503292_c2.main := by
  intro k K n s
  refine ⟨1, oneMatrix (poly n s), cyclic K n s, ?_⟩
  rw [Matrix.det_fin_one]
  rfl
