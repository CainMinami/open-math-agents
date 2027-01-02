import OMAStatements.S_mo_100854_c2

section
open OMA.S_mo_100854_c2
open Polynomial hiding expand
open TensorProduct Algebra.TensorProduct SymmetricAlgebra AdjoinRoot Ideal
open Finset.HasAntidiagonal

namespace DiagonalJets
noncomputable section
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/- 截断多项式环 B[X]/(X^(n+1))，及其各阶系数。 -/
abbrev T (B : Type) [CommRing B] := AdjoinRoot (X ^ (n+1) : B[X])

section
variable {B : Type} [CommRing B] [Algebra A B]

def c (k : ℕ) : T n B →ₗ[A] B :=
  ((lcoeff B k).comp (modByMonicHom (monic_X_pow (n+1)))).restrictScalars A

lemma c_mk {k : ℕ} (hk : k < n+1) (f : B[X]) : c A n k (AdjoinRoot.mk _ f) = f.coeff k := by
  conv_rhs => rw [← modByMonic_add_div f (X ^ (n+1))]
  rw [coeff_add, coeff_X_pow_mul', if_neg hk.not_ge, add_zero]
  rfl

lemma T_ext {x y : T n B} (e : ∀ k < n+1, c A n k x = c A n k y) : x = y := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  obtain ⟨g, rfl⟩ := mk_surjective y
  refine mk_eq_mk.mpr (X_pow_dvd_iff.mpr fun d hd => ?_)
  rw [coeff_sub, ← c_mk A n hd, ← c_mk A n hd, e d hd, sub_self]

lemma c_mul {k : ℕ} (hk : k < n+1) (x y : T n B) :
    c A n k (x * y) = ∑ p ∈ antidiagonal k, c A n p.1 x * c A n p.2 y := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  obtain ⟨g, rfl⟩ := mk_surjective y
  rw [← map_mul, c_mk A n hk, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := mem_antidiagonal.mp hp
  rw [c_mk A n (by omega), c_mk A n (by omega)]
end

/- 经典表示中各阶的恒等式。 -/
lemma descends {B : Type} [CommRing B] [Algebra A B] (f : Symbols A n →ₐ[A] B) :
    equations R A n ≤ RingHom.ker f ↔ ∀ k < n+1,
      f (h A n k 1) = (if k = 0 then 1 else 0) ∧
      (∀ a b, f (h A n k (a + b)) = f (h A n k a) + f (h A n k b)) ∧
      (∀ (r : R) a, f (h A n k (r • a)) = algebraMap A B (algebraMap R A r) * f (h A n k a)) ∧
      (∀ a b, f (h A n k (a * b)) = ∑ p ∈ antidiagonal k, f (h A n p.1 a) * f (h A n p.2 b)) := by
  simp only [equations, span_le, Set.iUnion_subset_iff, Set.union_subset_iff,
    Set.singleton_subset_iff, Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
    map_sub, map_add, map_mul, map_sum, AlgHom.commutes, apply_ite f, map_one, map_zero,
    sub_eq_zero, Prod.forall, Fin.forall_iff]

/- 经典系数族给出到截断环的 R-代数同态。 -/
def sf (a : A) : T n (HS R A n) :=
  AdjoinRoot.mk _ (∑ j ∈ Finset.range (n+1), monomial j (standard R A n j a))

lemma c_sf (a : A) {k : ℕ} (hk : k < n+1) : c A n k (sf R A n a) = standard R A n k a := by
  rw [sf, c_mk A n hk]
  simp [coeff_monomial, hk]

def D : A →ₐ[R] T n (HS R A n) :=
  have L := (descends R A n _).mp (Quotient.mkₐ_ker A (equations R A n)).ge
  AlgHom.ofLinearMap
    { toFun := sf R A n
      map_add' := fun a b => T_ext A n fun k hk => by
        simp only [map_add, c_sf R A n _ hk]
        exact (L k hk).2.1 a b
      map_smul' := fun r a => T_ext A n fun k hk => by
        rw [RingHom.id_apply, LinearMap.map_smul_of_tower, c_sf R A n _ hk,
          c_sf R A n _ hk, algebra_compatible_smul A r (standard R A n k a)]
        exact ((L k hk).2.2.1 r a).trans (Algebra.smul_def _ _).symm }
    (T_ext A n fun k hk => by
      rw [← map_one (AdjoinRoot.mk (X^(n+1))), c_mk A n hk, coeff_one]
      exact (c_sf R A n 1 hk).trans (L k hk).1)
    (fun a b => T_ext A n fun k hk => by
      show c A n k (sf R A n (a*b)) = c A n k (sf R A n a * sf R A n b)
      rw [c_sf R A n _ hk, c_mul A n hk]
      refine ((L k hk).2.2.2 a b).trans (Finset.sum_congr rfl fun p hp => ?_)
      have := mem_antidiagonal.mp hp
      rw [c_sf R A n a (by omega : p.1 < n+1), c_sf R A n b (by omega : p.2 < n+1)]
      rfl)

def Ψ : A ⊗[R] A →ₐ[A] T n (HS R A n) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (D R A n) (fun _ _ => Commute.all _ _)

lemma c_Ψ (a b : A) {k : ℕ} (hk : k < n+1) :
    c A n k (Ψ R A n (a ⊗ₜ b)) = a • standard R A n k b := by
  rw [Ψ, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def, map_smul]
  exact congrArg _ (c_sf R A n b hk)

lemma c_Ψ_zero (x : A ⊗[R] A) :
    c A n 0 (Ψ R A n x) = algebraMap A _ (lmul' R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [c_Ψ R A n a b n.succ_pos, lmul'_apply_tmul, map_mul]
    exact Algebra.smul_def a (standard R A n 0 b)
  | add x y hx hy => simp only [map_add, hx, hy]

def evaluate : S R A n →ₐ[A] HS R A n :=
  SymmetricAlgebra.lift (LinearMap.lsum A (fun _ : Fin n => Diag R A) A
    (fun i => (c A n (i.val+1)).comp ((Ψ R A n).toLinearMap.comp ((Diag R A).restrictScalars A).subtype)))

lemma evaluate_slot (i : Fin n) (x : Diag R A) :
    evaluate R A n (slot R A n i x) = c A n (i.val+1) (Ψ R A n x.val) := by
  rw [slot, LinearMap.comp_apply, LinearMap.single_apply, evaluate,
    lift_ι_apply, LinearMap.lsum_piSingle]
  rfl

/- 对角差的展开系数。 -/
lemma expand_zero (x : Diag R A) :
    (expand R A n (ι A _ x)).coeff 0 = 0 := by
  simp [expand, LinearMap.sum_apply]

lemma expand_succ (x : Diag R A) (i : Fin n) :
    (expand R A n (ι A _ x)).coeff (i.val + 1) = slot R A n i x := by
  simp [expand, LinearMap.sum_apply, coeff_monomial, Fin.val_inj]

lemma diagonal_ι (x : Diag R A) :
    diagonal R A (ι A _ x) = x.val :=
  lift_ι_apply _ _

def G {B : Type} [CommRing B] [Algebra A B] (e : S R A n →ₐ[A] B) : P R A →ₐ[A] T n B :=
  ((mkₐ _).restrictScalars A).comp ((Polynomial.mapAlgHom e).comp (expand R A n))

lemma c_G {B : Type} [CommRing B] [Algebra A B] (e : S R A n →ₐ[A] B) (y : P R A) {k : ℕ}
    (hk : k < n+1) : c A n k (G R A n e y) = e ((expand R A n y).coeff k) :=
  (c_mk A n hk _).trans (coeff_map _ _)

lemma G_eq : G R A n (evaluate R A n) = (Ψ R A n).comp (diagonal R A) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => T_ext A n fun k hk => ?_)
  change c A n k (G R A n _ (ι A _ x)) =
    c A n k (Ψ R A n (diagonal R A (ι A _ x)))
  rw [c_G R A n _ _ hk, diagonal_ι]
  cases k with
  | zero =>
    rw [expand_zero, map_zero, c_Ψ_zero, show lmul' R x.val = 0 from x.2,
      map_zero]
  | succ j =>
    exact (congrArg _ (expand_succ R A n x ⟨j, by omega⟩)).trans (evaluate_slot R A n _ x)

lemma surj : Function.Surjective (diagonal R A) := fun x =>
  ⟨algebraMap A _ (lmul' R x) + ι A (Diag R A)
    ⟨x - algebraMap A _ (lmul' R x), by simp⟩,
   by simp [diagonal_ι]⟩

/- Jet 侧的展开只依赖于对角映射的像。 -/
def Φ : A ⊗[R] A →ₐ[A] T n (Jet R A n) :=
  AlgHom.liftOfSurjective (diagonal R A) (surj R A)
    (G R A n (Quotient.mkₐ A (topImage R A n))) (fun y hy => by
    refine RingHom.mem_ker.mpr (T_ext A n fun k hk => ?_)
    rw [map_zero]
    refine (c_G R A n _ _ hk).trans (Quotient.eq_zero_iff_mem.mpr ?_)
    refine ⟨expand R A n y * X^(n-k), mul_mem_right _ _ (mem_map_of_mem _ hy), ?_⟩
    rw [lcoeff_apply, coeff_mul_X_pow', if_pos (n.sub_le k), Nat.sub_sub_self (by omega)])

def evalSlots : Symbols A n →ₐ[A] Jet R A n :=
  MvPolynomial.aeval fun u => component R A n u.1 u.2

lemma evalSlots_h (a : A) {k : ℕ} (hk : k < n+1) :
    evalSlots R A n (h A n k a) = c A n k (Φ R A n (1 ⊗ₜ a)) := by
  have e : diagonal R A (algebraMap A _ a + ι A _ (delta R A a)) = 1 ⊗ₜ[R] a := by
    rw [map_add, AlgHom.commutes, diagonal_ι]
    exact add_sub_cancel _ _
  rw [← e, Φ, AlgHom.liftOfSurjective_apply, c_G R A n _ _ hk, map_add, coeff_add, AlgHom.commutes]
  cases k with
  | zero => simp [h, evalSlots, expand_zero]
  | succ j =>
    have hj : j < n := by omega
    rw [expand_succ R A n _ ⟨j, hj⟩, h, dif_pos hj]
    simp [evalSlots, component]

lemma evalSlots_ker : equations R A n ≤ RingHom.ker (evalSlots R A n) := by
  refine (descends R A n _).mpr fun k hk => ?_
  simp only [evalSlots_h R A n _ hk]
  refine ⟨?_, fun a b => ?_, fun r a => ?_, fun a b => ?_⟩
  · rw [← one_def, map_one, ← map_one (AdjoinRoot.mk _), c_mk A n hk, coeff_one]
  · rw [tmul_add, map_add, map_add]
  · rw [tmul_smul, algebra_compatible_smul A r, map_smul, map_smul]
    exact Algebra.smul_def (A := Jet R A n) _ _
  · rw [show (1:A) ⊗ₜ[R] (a*b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) by simp, map_mul, c_mul A n hk]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := mem_antidiagonal.mp hp
    rw [evalSlots_h R A n _ (by omega : p.1 < n+1), evalSlots_h R A n _ (by omega : p.2 < n+1)]

def fromHS : HS R A n →ₐ[A] Jet R A n :=
  Quotient.liftₐ _ (evalSlots R A n) (fun _ hx => evalSlots_ker R A n hx)

lemma fromHS_c (x : A ⊗[R] A) {k : ℕ} (hk : k < n+1) :
    fromHS R A n (c A n k (Ψ R A n x)) = c A n k (Φ R A n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have e : a ⊗ₜ[R] b = a • (1 ⊗ₜ[R] b) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [c_Ψ R A n a b hk, map_smul, e, map_smul, map_smul]
    exact congrArg _ (evalSlots_h R A n b hk)
  | add x y hx hy => simp only [map_add, hx, hy]

def toHS : Jet R A n →ₐ[A] HS R A n :=
  Quotient.liftₐ _ (evaluate R A n) (by
    rintro _ ⟨p, hp, rfl⟩
    have : (RingHom.ker (diagonal R A)).map (expand R A n) ≤ RingHom.ker
        ((AdjoinRoot.mk (X^(n+1))).comp (mapRingHom (evaluate R A n : S R A n →+* HS R A n))) :=
      map_le_iff_le_comap.mpr fun y hy => by
        show G R A n (evaluate R A n) y = 0
        rw [G_eq, AlgHom.comp_apply, show diagonal R A y = 0 from hy, map_zero]
    simpa [c_mk A n n.lt_succ_self] using congrArg (c A n n) (this hp))

lemma toHS_component (i : Fin n) (a : A) :
    toHS R A n (component R A n i a) = standard R A n (i.val+1) a := by
  have hk : i.val+1 < n+1 := Nat.succ_lt_succ i.isLt
  have u : standard R A n (i.val+1) 1 = 0 :=
    ((descends R A n _).mp (Quotient.mkₐ_ker A (equations R A n)).ge _ hk).1
  refine (evaluate_slot R A n i _).trans ?_
  change c A n (i.val+1) (Ψ R A n (1 ⊗ₜ a - a ⊗ₜ 1)) = _
  rw [map_sub, map_sub, c_Ψ R A n _ _ hk, c_Ψ R A n _ _ hk, one_smul, u, smul_zero, sub_zero]

end
end DiagonalJets

open DiagonalJets

theorem OMA.solution : type_of% @OMA.S_mo_100854_c2.main := by
  intro R A _ _ _ n
  refine ⟨AlgEquiv.ofAlgHom (toHS R A n) (fromHS R A n) ?_ ?_, toHS_component R A n⟩
  · refine Quotient.algHom_ext A (MvPolynomial.algHom_ext fun u => ?_)
    exact (congrArg (toHS R A n) (MvPolynomial.aeval_X _ _)).trans
      ((toHS_component R A n _ _).trans (congrArg (Quotient.mkₐ A _) (dif_pos u.1.isLt)))
  · refine Quotient.algHom_ext A (SymmetricAlgebra.algHom_ext (LinearMap.pi_ext fun i x => ?_))
    have hk : i.val+1 < n+1 := Nat.succ_lt_succ i.isLt
    change fromHS R A n (evaluate R A n (slot R A n i x)) = Quotient.mkₐ A _ (slot R A n i x)
    rw [evaluate_slot, fromHS_c R A n _ hk, ← diagonal_ι R A x, Φ, AlgHom.liftOfSurjective_apply,
      c_G R A n _ _ hk, expand_succ]
end
