import OMAStatements.S_mo_100854_c2

open OMA.S_mo_100854_c2
open scoped TensorProduct
open Finset.HasAntidiagonal

namespace DiagonalJets
noncomputable section
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/- 从经典表示中读出各阶的恒等式。 -/
def Laws {B : Type} [CommRing B] [Algebra A B] (d : ℕ → A → B) : Prop :=
  ∀ k : Fin (n+1),
    d k 1 = (if k.val = 0 then 1 else 0) ∧
    (∀ a b, d k (a + b) = d k a + d k b) ∧
    (∀ (r : R) a, d k (r • a) = algebraMap A B (algebraMap R A r) * d k a) ∧
    (∀ a b, d k (a * b) = ∑ p ∈ antidiagonal k.val, d p.1 a * d p.2 b)

lemma descends {B : Type} [CommRing B] [Algebra A B] (f : Symbols A n →ₐ[A] B) :
    equations R A n ≤ RingHom.ker f ↔ Laws R A n (fun k a => f (h A n k a)) := by
  simp only [equations, Ideal.span_le, Set.iUnion_subset_iff, Set.union_subset_iff,
    Set.singleton_subset_iff, Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
    map_sub, map_add, map_mul, map_sum, AlgHom.commutes, apply_ite f, map_one, map_zero,
    sub_eq_zero, Prod.forall, Laws]

lemma standard_laws : Laws R A n (standard R A n) := by
  apply (descends R A n (Ideal.Quotient.mkₐ A (equations R A n))).mp
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

lemma standard_zero (a : A) : standard R A n 0 a = algebraMap A (HS R A n) a := by
  unfold standard
  rw [h, AlgHom.commutes]

/- 对角差的正次幂展开。 -/
lemma expand_zero (x : Diag R A) :
    (expand R A n (SymmetricAlgebra.ι A _ x)).coeff 0 = 0 := by
  simp [expand, LinearMap.sum_apply]

lemma expand_succ (x : Diag R A) (i : Fin n) :
    (expand R A n (SymmetricAlgebra.ι A _ x)).coeff (i.val + 1) = slot R A n i x := by
  simp only [expand, SymmetricAlgebra.lift_ι_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Nat.add_right_cancel_iff, Fin.val_inj]
  simp

def right (a : A) : P R A :=
  algebraMap A (P R A) a + SymmetricAlgebra.ι A _ (delta R A a)

lemma diagonal_ι (x : Diag R A) :
    diagonal R A (SymmetricAlgebra.ι A _ x) = x.val := by
  exact SymmetricAlgebra.lift_ι_apply ((Diag R A).restrictScalars A).subtype x

lemma right_diag (a : A) : diagonal R A (right R A a) = (1 : A) ⊗ₜ[R] a := by
  rw [right, map_add, AlgHom.commutes, diagonal_ι]
  change a ⊗ₜ[R] (1 : A) + ((1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] 1) = _
  abel

def term (k : ℕ) (x : P R A) : Jet R A n :=
  Ideal.Quotient.mkₐ A (topImage R A n) ((expand R A n x).coeff k)

lemma term_zero (a : A) :
    term R A n 0 (right R A a) = algebraMap A (Jet R A n) a := by
  rw [term, right, map_add, Polynomial.coeff_add, expand_zero, add_zero, AlgHom.commutes,
    Polynomial.algebraMap_apply, Polynomial.coeff_C_zero, AlgHom.commutes]

lemma term_succ (a : A) (i : Fin n) :
    term R A n (i.val+1) (right R A a) = component R A n i a := by
  rw [term, right, map_add, Polynomial.coeff_add, expand_succ, AlgHom.commutes,
    Polynomial.algebraMap_apply, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero _), zero_add]
  rfl

/- 将低阶系数移到第 n 次，说明各阶系数都只依赖于对角映射的像。 -/
lemma term_congr (k : ℕ) (hk : k ≤ n) {x y : P R A}
    (he : diagonal R A x = diagonal R A y) : term R A n k x = term R A n k y := by
  unfold term
  rw [← sub_eq_zero, ← map_sub, ← Polynomial.coeff_sub, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hm : x - y ∈ RingHom.ker (diagonal R A) := by
    rw [RingHom.mem_ker, map_sub, he, sub_self]
  let t := expand R A n (x - y)
  refine ⟨t * Polynomial.X ^ (n - k), ?_, ?_⟩
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (expand R A n) hm)
  · change (t * Polynomial.X ^ (n-k)).coeff n = t.coeff k
    exact (congrArg (fun d => (t * Polynomial.X ^ (n-k)).coeff d)
      (Nat.add_sub_of_le hk).symm).trans (Polynomial.coeff_mul_X_pow t (n-k) k)

lemma right_laws : Laws R A n (fun k a => term R A n k (right R A a)) := by
  intro k
  have hk := Nat.le_of_lt_succ k.isLt
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [term_congr R A n k hk (x := right R A 1) (y := 1) (by rw [right_diag, map_one]; rfl)]
    rw [term, map_one, Polynomial.coeff_one, apply_ite (Ideal.Quotient.mkₐ A (topImage R A n)), map_one, map_zero]
  · intro a b
    rw [term_congr R A n k hk (x := right R A (a + b)) (y := right R A a + right R A b)
      (by rw [map_add, right_diag, right_diag, right_diag, TensorProduct.tmul_add])]
    rw [term, map_add, Polynomial.coeff_add, map_add]
    rfl
  · intro r a
    have he : diagonal R A (right R A (r • a)) =
        diagonal R A (algebraMap A (P R A) (algebraMap R A r) * right R A a) := by
      rw [map_mul, AlgHom.commutes, right_diag, right_diag, ← Algebra.smul_def,
        IsScalarTower.algebraMap_smul, TensorProduct.tmul_smul]
    rw [term_congr R A n k hk he, term, map_mul, AlgHom.commutes,
      Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, map_mul, AlgHom.commutes]
    rfl
  · intro a b
    have he : diagonal R A (right R A (a * b)) =
        diagonal R A (right R A a * right R A b) := by
      rw [map_mul, right_diag, right_diag, right_diag,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [term_congr R A n k hk he]
    simp only [term, map_mul, Polynomial.coeff_mul, map_sum]

def evalSlots : Symbols A n →ₐ[A] Jet R A n :=
  MvPolynomial.aeval (fun u => component R A n u.1 u.2)

lemma evalSlots_h (k : ℕ) (hk : k ≤ n) (a : A) :
    evalSlots R A n (h A n k a) = term R A n k (right R A a) := by
  cases k with
  | zero => rw [h, AlgHom.commutes, term_zero]
  | succ j =>
    have hj : j < n := hk
    rw [h, dif_pos hj, evalSlots, MvPolynomial.aeval_X]
    exact (term_succ R A n a ⟨j, hj⟩).symm

lemma evalSlots_ker : equations R A n ≤ RingHom.ker (evalSlots R A n) := by
  rw [descends]
  intro k
  have hk := Nat.le_of_lt_succ k.isLt
  obtain ⟨hu, ha, hr, hm⟩ := right_laws R A n k
  simp only [evalSlots_h R A n _ hk]
  refine ⟨hu, ha, hr, ?_⟩
  intro a b
  dsimp only at hm
  rw [hm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have he := mem_antidiagonal.mp hp
  rw [evalSlots_h R A n p.1 (by omega), evalSlots_h R A n p.2 (by omega)]

def fromHS : HS R A n →ₐ[A] Jet R A n :=
  Ideal.Quotient.liftₐ _ (evalSlots R A n) (fun _ hx => RingHom.mem_ker.mp (evalSlots_ker R A n hx))

lemma fromHS_standard (i : Fin n) (a : A) :
    fromHS R A n (standard R A n (i.val+1) a) = component R A n i a := by
  change evalSlots R A n (h A n (i.val+1) a) = _
  rw [evalSlots_h R A n (i.val+1) i.isLt, term_succ]

/- 经典系数族沿左因子作 A-线性延拓。 -/
def stdLinear (k : Fin (n+1)) : A →ₗ[R] HS R A n where
  toFun := standard R A n k
  map_add' := (standard_laws R A n k).2.1
  map_smul' r a := by
    rw [(standard_laws R A n k).2.2.1, RingHom.id_apply,
      ← Algebra.smul_def, IsScalarTower.algebraMap_smul]

def tensorCoeff (k : ℕ) : A ⊗[R] A →ₗ[A] HS R A n :=
  if hk : k ≤ n then
    TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul A (A →ₗ[R] HS R A n)).flip
        (stdLinear R A n ⟨k, Nat.lt_succ_of_le hk⟩))
  else 0

lemma tensorCoeff_tmul (k : ℕ) (hk : k ≤ n) (a b : A) :
    tensorCoeff R A n k (a ⊗ₜ[R] b) =
      algebraMap A (HS R A n) a * standard R A n k b := by
  rw [tensorCoeff, dif_pos hk, ← Algebra.smul_def]
  rfl

lemma tensorCoeff_zero (x : A ⊗[R] A) :
    tensorCoeff R A n 0 x =
      algebraMap A (HS R A n) (Algebra.TensorProduct.lmul' R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [tensorCoeff_tmul R A n 0 (Nat.zero_le _), standard_zero,
      Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
lemma tensorCoeff_left (k : ℕ) (hk : k ≤ n) (a : A) :
    tensorCoeff R A n k (a ⊗ₜ[R] (1 : A)) =
      if k = 0 then algebraMap A (HS R A n) a else 0 := by
  have hu : standard R A n k 1 = (if k = 0 then 1 else 0) :=
    (standard_laws R A n ⟨k, Nat.lt_succ_of_le hk⟩).1
  rw [tensorCoeff_tmul R A n k hk, hu, mul_ite, mul_one, mul_zero]

lemma tensorCoeff_mul (k : ℕ) (hk : k ≤ n) (x y : A ⊗[R] A) :
    tensorCoeff R A n k (x * y) =
      ∑ p ∈ antidiagonal k, tensorCoeff R A n p.1 x * tensorCoeff R A n p.2 y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz =>
    simp only [add_mul, map_add, hx, hz, Finset.sum_add_distrib]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      simp only [mul_add, map_add, hy, hz, Finset.sum_add_distrib]
    | tmul c d =>
      have hm : standard R A n k (b * d) =
          ∑ p ∈ antidiagonal k, standard R A n p.1 b * standard R A n p.2 d :=
        (standard_laws R A n ⟨k, Nat.lt_succ_of_le hk⟩).2.2.2 b d
      rw [Algebra.TensorProduct.tmul_mul_tmul, tensorCoeff_tmul R A n k hk, hm,
        map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have he := mem_antidiagonal.mp hp
      rw [tensorCoeff_tmul R A n p.1 (by omega), tensorCoeff_tmul R A n p.2 (by omega)]
      ac_rfl

def evaluate : S R A n →ₐ[A] HS R A n :=
  SymmetricAlgebra.lift (LinearMap.lsum A (fun _ : Fin n => Diag R A) A
    (fun i => (tensorCoeff R A n (i.val + 1)).comp ((Diag R A).restrictScalars A).subtype))

lemma evaluate_slot (i : Fin n) (x : Diag R A) :
    evaluate R A n (slot R A n i x) = tensorCoeff R A n (i.val+1) x.val := by
  rw [slot, LinearMap.comp_apply, LinearMap.single_apply, evaluate,
    SymmetricAlgebra.lift_ι_apply, LinearMap.lsum_piSingle]
  rfl

lemma evaluate_delta (i : Fin n) (a : A) :
    evaluate R A n (slot R A n i (delta R A a)) = standard R A n (i.val+1) a := by
  rw [evaluate_slot]
  change tensorCoeff R A n (i.val+1) ((1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] 1) = _
  rw [map_sub, tensorCoeff_left R A n (i.val+1) i.isLt, if_neg (Nat.succ_ne_zero _),
    sub_zero, tensorCoeff_tmul R A n (i.val+1) i.isLt, map_one, one_mul]

/- 展开后逐阶代入，结果等于先映到张量积再取相应的线性延拓。 -/
lemma evaluate_expand (x : P R A) : ∀ k ≤ n,
    evaluate R A n ((expand R A n x).coeff k) = tensorCoeff R A n k (diagonal R A x) := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap a =>
    intro k hk
    rw [AlgHom.commutes, AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C,
      apply_ite (evaluate R A n), AlgHom.commutes, map_zero]
    exact (tensorCoeff_left R A n k hk a).symm
  | ι x =>
    intro k hk
    rw [diagonal_ι]
    cases k with
    | zero =>
      have hx : Algebra.TensorProduct.lmul' R x.val = 0 := x.property
      rw [tensorCoeff_zero, hx, map_zero, expand_zero, map_zero]
    | succ j =>
      exact (congrArg (evaluate R A n) (expand_succ R A n x ⟨j, hk⟩)).trans
        (evaluate_slot R A n ⟨j, hk⟩ x)
  | mul x y hx hy =>
    intro k hk
    rw [map_mul, map_mul, tensorCoeff_mul R A n k hk, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have he := mem_antidiagonal.mp hp
    rw [map_mul, hx p.1 (by omega), hy p.2 (by omega)]
  | add x y hx hy =>
    intro k hk
    rw [map_add, map_add, Polynomial.coeff_add, map_add, hx k hk, hy k hk, map_add]

lemma extended_ker (p : Polynomial (S R A n))
    (hp : p ∈ (RingHom.ker (diagonal R A)).map (expand R A n)) :
    ∀ k ≤ n, evaluate R A n (p.coeff k) = 0 := by
  change p ∈ Submodule.span (Polynomial (S R A n))
    (expand R A n '' (RingHom.ker (diagonal R A) : Set (P R A))) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x, hx, rfl⟩ := hp
    have he : diagonal R A x = 0 := hx
    intro k hk
    rw [evaluate_expand R A n x k hk, he, map_zero]
  | zero => simp
  | add p q _ _ hp hq =>
    intro k hk
    rw [Polynomial.coeff_add, map_add, hp k hk, hq k hk, add_zero]
  | smul q p _ hp =>
    intro k hk
    rw [smul_eq_mul, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    have he := mem_antidiagonal.mp hu
    rw [map_mul, hp u.2 (by omega), mul_zero]

def toHS : Jet R A n →ₐ[A] HS R A n :=
  Ideal.Quotient.liftₐ _ (evaluate R A n) (by
    rintro _ ⟨p, hp, rfl⟩
    exact extended_ker R A n p hp n le_rfl)

lemma toHS_component (i : Fin n) (a : A) :
    toHS R A n (component R A n i a) = standard R A n (i.val+1) a :=
  evaluate_delta R A n i a

/- 对角差作为 A-模张成整个对角理想。 -/
lemma delta_span : Submodule.span A (Set.range (delta R A)) = ⊤ := by
  exact (Submodule.span_range_subtype_eq_top_iff ((Diag R A).restrictScalars A)
    (s := fun a : A => (1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] 1)
    (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R)).mpr
    (KaehlerDifferential.submodule_span_range_eq_ideal R A)

lemma jet_ext (f g : Jet R A n →ₐ[A] Jet R A n)
    (he : ∀ i a, f (component R A n i a) = g (component R A n i a)) : f = g := by
  apply Ideal.Quotient.algHom_ext A
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.pi_ext
  intro i x
  let q := Ideal.Quotient.mkₐ A (topImage R A n)
  let L := q.toLinearMap.comp (slot R A n i)
  have hL : f.toLinearMap.comp L = g.toLinearMap.comp L := by
    apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ (delta_span R A)).mpr
    rintro ⟨_, a, rfl⟩
    exact he i a
  exact LinearMap.congr_fun hL x

lemma hs_inverse : (toHS R A n).comp (fromHS R A n) = AlgHom.id A (HS R A n) := by
  apply Ideal.Quotient.algHom_ext A
  apply MvPolynomial.algHom_ext
  rintro ⟨i,a⟩
  have hx : h A n (i.val+1) a = MvPolynomial.X (i,a) := by
    rw [h, dif_pos i.isLt]
  rw [← hx]
  change toHS R A n (fromHS R A n (standard R A n (i.val+1) a)) = standard R A n (i.val+1) a
  rw [fromHS_standard, toHS_component]

lemma jet_inverse : (fromHS R A n).comp (toHS R A n) = AlgHom.id A (Jet R A n) := by
  apply jet_ext
  intro i a
  rw [AlgHom.comp_apply, toHS_component, fromHS_standard, AlgHom.id_apply]

end
end DiagonalJets

open DiagonalJets

theorem OMA.solution : type_of% @OMA.S_mo_100854_c2.main := by
  intro R A _ _ _ n
  exact ⟨AlgEquiv.ofAlgHom (toHS R A n) (fromHS R A n) (hs_inverse R A n)
    (jet_inverse R A n), toHS_component R A n⟩
