import OMAStatements.S_mo_281163_c2

/-!
原题 https://mathoverflow.net/questions/281163，作者 fanfare。
齐次性及互补投影的论证参考原版 mo-281163（@connoranderson、@grp06）。
下面构造系数的反例多项式，再证明 SDP 转换及所有非零真子空间的实现。
-/

namespace OMA.S_mo_281163_c2

open Matrix MvPolynomial
open scoped MatrixOrder

variable {n q : ℕ} {I : Type} [Fintype I] {R : Type} [CommRing R]

private def gram (B G : Matrix I I R) : R :=
  ∑ i, ∑ j, (B i j - ∑ k, G k i * G k j) ^ 2

private def negDir (B : Matrix I I R) (v : I → R) (t : R) : R :=
  (1 + t ^ 2 * ∑ i, v i * ∑ j, B i j * v j) ^ 2

private lemma gram_nn (B G : Matrix I I ℝ) : 0 ≤ gram B G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma negDir_nn (B : Matrix I I ℝ) (v : I → ℝ) (t : ℝ) :
    0 ≤ negDir B v t := sq_nonneg _

private lemma gram_iff (B : Matrix I I ℝ) :
    (∃ G, gram B G = 0) ↔ B.PosSemidef := by
  classical
  have hg (G : Matrix I I ℝ) : gram B G = 0 ↔ B = Gᴴ * G := by
    unfold gram
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Finset.mem_univ, forall_const,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sq_eq_zero_iff,
      sub_eq_zero]
    constructor
    · intro h
      ext i j
      simpa only [Matrix.mul_apply, conjTranspose_apply, star_trivial] using h i j
    · rintro rfl i j
      simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial]
  simp_rw [hg]
  constructor
  · rintro ⟨G, rfl⟩
    exact posSemidef_conjTranspose_mul_self G
  · intro h
    obtain ⟨G, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    exact ⟨G, e⟩

private lemma negDir_iff {B : Matrix I I ℝ} (h : B.IsHermitian) :
    (∃ v t, negDir B v t = 0) ↔ ¬ B.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right h]
  simp only [star_trivial, dotProduct, mulVec, negDir, sq_eq_zero_iff]
  constructor
  · rintro ⟨v, t, ht⟩ hp
    exact (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg t) (hp v)))) ht
  · intro hn
    push Not at hn
    obtain ⟨v, hv⟩ := hn
    let d := ∑ i, v i * ∑ j, B i j * v j
    have hd : d < 0 := hv
    refine ⟨v, Real.sqrt (-d⁻¹), ?_⟩
    change 1 + Real.sqrt (-d⁻¹) ^ 2 * d = 0
    rw [Real.sq_sqrt (neg_nonneg.mpr (inv_nonpos.mpr hd.le)), neg_mul,
      inv_mul_cancel₀ hd.ne, add_neg_cancel]

private lemma symQuad {M : Tensor n q} (h : SymmetricCoeff M) (x : Vec n) :
    (-(quad M x)).IsHermitian := by
  apply IsHermitian.neg
  refine IsHermitian.ext fun a b => ?_
  simp only [quad, of_apply, star_trivial, h b a]

private lemma symPencil {A : Pencil n} (h : ∀ i, (A i).IsHermitian) (x : Vec n) :
    (pencil A x).IsHermitian := by
  refine IsHermitian.ext fun a b => ?_
  simp only [star_trivial, pencil, of_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·)
    (by simpa only [star_trivial] using (h i).apply a b)

private lemma scale_mem {M : Tensor n q} {x : Vec n} (hx : x ∈ feasible M)
    (r : ℝ) : r • x ∈ feasible M := by
  have e : quad M (r • x) = r ^ 2 • quad M x := by
    ext a b
    simp only [quad, of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  change (-(quad M (r • x))).PosSemidef
  rw [e, ← smul_neg]
  exact Matrix.PosSemidef.smul hx (sq_nonneg r)

private lemma add_iff (M : Tensor n q) :
    Convex ℝ (feasible M) ↔ ∀ x ∈ feasible M, ∀ y ∈ feasible M, x + y ∈ feasible M := by
  constructor
  · intro h x hx y hy
    have hm := scale_mem (h.midpoint_mem hx hy) 2
    rwa [midpoint_eq_smul_add, smul_smul, mul_invOf_self, one_smul] at hm
  · intro h x hx y hy a b _ _ _
    exact h _ (scale_mem hx a) _ (scale_mem hy b)

private inductive Aux (n q : ℕ)
  | x (i : Fin n)
  | y (i : Fin n)
  | g (i j : Fin q)
  | f (i j : Fin q)
  | h (i j : Idx n)
  | v (i : Fin q)
  | w (i : Idx n)
  | t
  deriving Fintype

private def pack (x y : Vec n) (G F : Matrix (Fin q) (Fin q) ℝ)
    (H : Matrix (Idx n) (Idx n) ℝ) (v : Vec q) (w : Idx n → ℝ) (t : ℝ) :
    Aux n q → ℝ
  | .x i => x i
  | .y i => y i
  | .g i j => G i j
  | .f i j => F i j
  | .h i j => H i j
  | .v i => v i
  | .w i => w i
  | .t => t

private def qForm (m : MC n q → R) (x : Fin n → R) : Matrix (Fin q) (Fin q) R :=
  Matrix.of fun a b => -(∑ i, ∑ j, x i * m (a,b,i,j) * x j)

private def lForm (a : AC n → R) (x : Fin n → R) : Matrix (Idx n) (Idx n) R :=
  Matrix.of fun i j => ∑ k, x k * a (k,i,j)

private def obstruction (m : MC n q → R) (u : Aux n q → R) : R :=
  let x := fun i => u (.x i)
  let y := fun i => u (.y i)
  gram (qForm m x) (Matrix.of fun i j => u (.g i j)) +
  gram (qForm m y) (Matrix.of fun i j => u (.f i j)) +
  negDir (qForm m (x + y)) (fun i => u (.v i)) (u .t)

private def mismatch (m : MC n q → R) (a : AC n → R) (u : Aux n q → R) : R :=
  let x := fun i => u (.x i)
  let B := qForm m x
  let D := lForm a x
  (gram B (Matrix.of fun i j => u (.g i j)) +
    negDir D (fun i => u (.w i)) (u .t)) *
  (gram D (Matrix.of fun i j => u (.h i j)) +
    negDir B (fun i => u (.v i)) (u .t))

private noncomputable def testP (n q : ℕ) : MvPolynomial (MC n q ⊕ Aux n q) ℝ :=
  obstruction (fun i => X (.inl i)) (fun i => X (.inr i))

private noncomputable def testQ (n q : ℕ) :
    MvPolynomial ((MC n q ⊕ AC n) ⊕ Aux n q) ℝ :=
  mismatch (fun i => X (.inl (.inl i))) (fun i => X (.inl (.inr i))) (fun i => X (.inr i))

private lemma evalP (M : Tensor n q) (u : Aux n q → ℝ) :
    MvPolynomial.eval (Sum.elim (entries M) u) (testP n q) = obstruction (entries M) u := by
  simp only [testP, obstruction, gram, negDir, qForm, of_apply, Pi.add_apply,
    map_add, map_mul, map_pow, map_sub, map_sum, map_neg, map_one, eval_X, Sum.elim_inl,
    Sum.elim_inr]

private lemma evalQ (M : Tensor n q) (A : Pencil n) (u : Aux n q → ℝ) :
    MvPolynomial.eval (Sum.elim (Sum.elim (entries M) (coeffs A)) u) (testQ n q) =
      mismatch (entries M) (coeffs A) u := by
  simp only [testQ, mismatch, gram, negDir, qForm, lForm, of_apply,
    map_add, map_mul, map_pow, map_sub, map_sum, map_neg, map_one, eval_X, Sum.elim_inl,
    Sum.elim_inr]

private lemma testP_iff {M : Tensor n q} (hM : SymmetricCoeff M) :
    RootFree (testP n q) (entries M) ↔ Convex ℝ (feasible M) := by
  rw [add_iff]
  constructor
  · intro hp x hx y hy
    by_contra hn
    obtain ⟨G, hG⟩ := (gram_iff (-(quad M x))).mpr hx
    obtain ⟨F, hF⟩ := (gram_iff (-(quad M y))).mpr hy
    obtain ⟨v, t, hvt⟩ := (negDir_iff (symQuad hM (x + y))).mpr hn
    apply hp (pack x y G F 0 v 0 t)
    rw [evalP]
    change gram (-(quad M x)) G + gram (-(quad M y)) F +
      negDir (-(quad M (x + y))) v t = 0
    rw [hG, hF, hvt, add_zero, add_zero]
  · intro hc u he
    rw [evalP] at he
    dsimp only [obstruction] at he
    rw [add_eq_zero_iff_of_nonneg (add_nonneg (gram_nn _ _) (gram_nn _ _)) (negDir_nn _ _ _),
      add_eq_zero_iff_of_nonneg (gram_nn _ _) (gram_nn _ _)] at he
    let x := fun i => u (.x i)
    let y := fun i => u (.y i)
    have hx : x ∈ feasible M := (gram_iff (-(quad M x))).mp ⟨_, he.1.1⟩
    have hy : y ∈ feasible M := (gram_iff (-(quad M y))).mp ⟨_, he.1.2⟩
    exact (negDir_iff (symQuad hM (x + y))).mp ⟨_, _, he.2⟩ (hc x hx y hy)

private lemma testQ_iff {M : Tensor n q} (hM : SymmetricCoeff M)
    (A : Pencil n) (hA : ∀ i, (A i).IsHermitian) :
    RootFree (testQ n q) (Sum.elim (entries M) (coeffs A)) ↔
      ∀ x, x ∈ feasible M ↔ (pencil A x).PosSemidef := by
  constructor
  · intro hp x
    constructor
    · intro hx
      by_contra hn
      obtain ⟨G, hG⟩ := (gram_iff (-(quad M x))).mpr hx
      obtain ⟨w, t, ht⟩ := (negDir_iff (symPencil hA x)).mpr hn
      apply hp (pack x 0 G 0 0 0 w t)
      rw [evalQ]
      apply mul_eq_zero_of_left
      change gram (-(quad M x)) G + negDir (pencil A x) w t = 0
      rw [hG, ht, add_zero]
    · intro hx
      by_contra hn
      obtain ⟨H, hH⟩ := (gram_iff (pencil A x)).mpr hx
      obtain ⟨v, t, ht⟩ := (negDir_iff (symQuad hM x)).mpr hn
      apply hp (pack x 0 0 0 H v 0 t)
      rw [evalQ]
      apply mul_eq_zero_of_right
      change gram (pencil A x) H + negDir (-(quad M x)) v t = 0
      rw [hH, ht, add_zero]
  · intro heq u he
    rw [evalQ] at he
    dsimp only [mismatch] at he
    let x := fun i => u (.x i)
    rcases mul_eq_zero.mp he with he | he
    · rw [add_eq_zero_iff_of_nonneg (gram_nn _ _) (negDir_nn _ _ _)] at he
      have hx : x ∈ feasible M := (gram_iff (-(quad M x))).mp ⟨_, he.1⟩
      exact (negDir_iff (symPencil hA x)).mp ⟨_, _, he.2⟩ ((heq x).mp hx)
    · rw [add_eq_zero_iff_of_nonneg (gram_nn _ _) (negDir_nn _ _ _)] at he
      have hx := (gram_iff (pencil A x)).mp ⟨_, he.1⟩
      exact (negDir_iff (symQuad hM x)).mp ⟨_, _, he.2⟩ ((heq x).mpr hx)

private lemma expand_coord (L : Vec n →ₗ[ℝ] Vec n) (x : Vec n) (j : Fin n) :
    ∑ i, x i * L (Pi.basisFun ℝ (Fin n) i) j = L x j := by
  have e := congrArg (fun y => L y j) ((Pi.basisFun ℝ (Fin n)).sum_repr x)
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.basisFun_repr] using e

private noncomputable def linearSDP (L : Vec n →ₗ[ℝ] Vec n) : Pencil n :=
  fun i => Matrix.diagonal fun a =>
    if a.2 then L (Pi.basisFun ℝ (Fin n) i) a.1 else -L (Pi.basisFun ℝ (Fin n) i) a.1

private lemma linearSDP_iff (L : Vec n →ₗ[ℝ] Vec n) (x : Vec n) :
    (pencil (linearSDP L) x).PosSemidef ↔ L x = 0 := by
  have he : pencil (linearSDP L) x =
      Matrix.diagonal (fun a : Idx n => if a.2 then L x a.1 else -L x a.1) := by
    ext a b
    by_cases hab : a = b
    · subst b
      cases ha : a.2 <;>
        simpa [linearSDP, pencil, ha, Finset.sum_neg_distrib] using expand_coord L x a.1
    · simp [pencil, linearSDP, diagonal_apply, hab]
  rw [he, posSemidef_diagonal_iff]
  constructor
  · intro h
    funext i
    have hp : 0 ≤ L x i := by simpa using h (i, true)
    have hn : 0 ≤ -L x i := by simpa using h (i, false)
    exact le_antisymm (nonpos_of_neg_nonneg hn) hp
  · intro h i
    simp [h]

private lemma sdp_exists (M : Tensor n q) (hc : Convex ℝ (feasible M)) :
    ∃ A : Pencil n, (∀ i, (A i).IsHermitian) ∧
      ∀ x, x ∈ feasible M ↔ (pencil A x).PosSemidef := by
  let W : Submodule ℝ (Vec n) :=
    { carrier := feasible M
      zero_mem' := by
        change (-(quad M 0)).PosSemidef
        have h : quad M 0 = 0 := by ext; simp [quad]
        rw [h, neg_zero]
        exact PosSemidef.zero
      add_mem' := fun {x y} hx hy => (add_iff M).mp hc x hx y hy
      smul_mem' := fun r _ hx => scale_mem hx r }
  obtain ⟨V, hV⟩ := W.exists_isCompl
  let L := V.projection W hV.symm
  refine ⟨linearSDP L, fun i => isHermitian_diagonal _, fun x => ?_⟩
  rw [linearSDP_iff]
  exact (Submodule.projection_apply_eq_zero_iff hV.symm).symm

private lemma cost_iff (M : Tensor n q) (c : Vec n →ₗ[ℝ] ℝ) :
    BddBelow (c '' feasible M) ↔ ∀ x ∈ feasible M, c x = 0 := by
  constructor
  · rintro ⟨b, hb⟩ x hx
    by_contra hne
    have h : b ≤ c (((b - 1) / c x) • x) :=
      hb ⟨_, scale_mem hx _, rfl⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
    linarith
  · intro h
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (h x hx).ge


private def energy (x : Vec n) : ℝ := ∑ i, x i ^ 2

private lemma energy_nn (x : Vec n) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_zero {x : Vec n} : energy x = 0 ↔ x = 0 := by
  rw [energy, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

private noncomputable def formCoeff (L : Vec n →ₗ[ℝ] Vec n) (i j : Fin n) : ℝ :=
  ∑ k, L (Pi.basisFun ℝ (Fin n) i) k * L (Pi.basisFun ℝ (Fin n) j) k

private lemma form_eval (L : Vec n →ₗ[ℝ] Vec n) (x : Vec n) :
    (∑ i, ∑ j, x i * formCoeff L i j * x j) = energy (L x) := by
  let b := Pi.basisFun ℝ (Fin n)
  calc
    _ = ∑ i, ∑ j, ∑ k, (x i * L (b i) k) * (x j * L (b j) k) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [formCoeff, Finset.mul_sum, Finset.sum_mul, b]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, ∑ j, (x i * L (b i) k) * (x j * L (b j) k) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (x i * L (b i) k) * (x j * L (b j) k) := Finset.sum_comm
    _ = energy (L x) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sq, ← expand_coord L x k, Finset.sum_mul]
      simp only [Finset.mul_sum, b]

private noncomputable def model (a₀ : Fin q) (L : Vec n →ₗ[ℝ] Vec n) : Tensor n q :=
  fun a b => Matrix.of fun i j =>
    if a = b then
      if a = a₀ then formCoeff L i j else -formCoeff (LinearMap.id : Vec n →ₗ[ℝ] Vec n) i j
    else 0

private lemma model_eval (a₀ : Fin q) (L : Vec n →ₗ[ℝ] Vec n) (x : Vec n) :
    quad (model a₀ L) x =
      Matrix.diagonal (fun a => if a = a₀ then energy (L x) else -energy x) := by
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases ha : a = a₀
    · simpa [quad, model, ha] using form_eval L x
    · simpa [quad, model, ha, Finset.sum_neg_distrib] using
        congrArg Neg.neg (form_eval (LinearMap.id : Vec n →ₗ[ℝ] Vec n) x)
  · simp [quad, model, hab]

private lemma realize (hq : 2 ≤ q) (W : Submodule ℝ (Vec n)) :
    ∃ M : Tensor n q, SymmetricCoeff M ∧ feasible M = (W : Set (Vec n)) ∧
      (∀ x : Vec n, x ≠ 0 → ¬ (quad M x).PosSemidef) ∧
      ∀ x ∉ W, ¬ (-(quad M x)).PosSemidef := by
  obtain ⟨V, hV⟩ := W.exists_isCompl
  let L := V.projection W hV.symm
  let a₀ : Fin q := ⟨0, by omega⟩
  let a₁ : Fin q := ⟨1, by omega⟩
  have hne : a₁ ≠ a₀ := by simp [a₁, a₀]
  have hker (x : Vec n) : L x = 0 ↔ x ∈ W := Submodule.projection_apply_eq_zero_iff hV.symm
  have he (x : Vec n) : (-(quad (model a₀ L) x)).PosSemidef ↔ x ∈ W := by
    rw [model_eval, Matrix.diagonal_neg, posSemidef_diagonal_iff, ← hker, ← energy_zero]
    constructor
    · intro h
      have hn : 0 ≤ -energy (L x) := by simpa using h a₀
      exact le_antisymm (nonpos_of_neg_nonneg hn) (energy_nn _)
    · intro h a
      by_cases ha : a = a₀
      · simp [ha, h]
      · simpa [ha] using energy_nn x
  refine ⟨model a₀ L, ?_, Set.ext he, ?_, fun x hx h => hx ((he x).mp h)⟩
  · intro a b
    by_cases h : a = b
    · rw [h]
    · ext i j
      simp [model, h, Ne.symm h]
  · intro x hx h
    rw [model_eval, posSemidef_diagonal_iff] at h
    have hn : 0 ≤ -energy x := by simpa [hne] using h a₁
    exact hx (energy_zero.mp (le_antisymm (nonpos_of_neg_nonneg hn) (energy_nn _)))

end OMA.S_mo_281163_c2

open OMA.S_mo_281163_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_281163_c2.main := by
  intro n q
  constructor
  · refine ⟨Aux n q, inferInstance, testP n q, testQ n q, ?_⟩
    intro M hM
    refine ⟨testP_iff hM, testQ_iff hM, ?_⟩
    intro hc
    obtain ⟨A, hA, he⟩ := sdp_exists M hc
    refine ⟨⟨A, hA, (testQ_iff hM A hA).mpr he, ?_⟩, cost_iff M⟩
    intro c
    exact congrArg (fun S => c '' S) (Set.ext he)
  · intro hq W _ _
    exact realize hq W
