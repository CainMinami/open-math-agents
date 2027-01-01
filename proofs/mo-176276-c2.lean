import OMAStatements.S_mo_176276_c2

open TensorProduct MvPolynomial AdicCompletion Filter
noncomputable section
namespace Counter

/- Over B = ℤ[X], require the coefficient of Tₖ to lie in (2^(k+1), X^(k+1)).
The ring is a domain. For I = (2,X), the relation 2U = XV is obtained by
summing uₖ = 2^k X^(k+1) Tₖ and vₖ = X^k 2^(k+1) Tₖ. Each original relation
has finite variable support. Outside this support its first coordinate has
constant part divisible by X, forcing a divisibility condition on every
completed multiple. The coefficient of X^(k+1) Tₖ in U violates it for all k. -/

-- Restrict the linear coefficients of a polynomial ring in countably many variables.
abbrev B := Polynomial ℤ
abbrev R := MvPolynomial ℕ B
abbrev X₀ : B := Polynomial.X
def D (k : ℕ) (a : R) : B := constantCoeff (pderiv k a)
@[simp] lemma D_add (k : ℕ) (a b : R) : D k (a+b) = D k a + D k b := by simp [D]
@[simp] lemma D_C (k : ℕ) (a : B) : D k (C a) = 0 := by simp [D]
lemma D_mul (k : ℕ) (a b : R) :
    D k (a*b) = constantCoeff a * D k b + constantCoeff b * D k a := by
  simp [D, Derivation.leibniz, smul_eq_mul]

def M (k : ℕ) : Ideal B := Ideal.span {2^(k+1), X₀^(k+1)}
def S : Subring R where
  carrier := {a | ∀ k, D k a ∈ M k}
  zero_mem' := by intro k; simp [D]
  one_mem' := by intro k; simp [D]
  add_mem' := by
    intro a b ha hb k
    rw [D_add]
    exact (M k).add_mem (ha k) (hb k)
  neg_mem' := by
    intro a ha k
    simpa [D] using (M k).neg_mem (ha k)
  mul_mem' := by
    intro a b ha hb k
    rw [D_mul]
    exact (M k).add_mem (Ideal.mul_mem_left _ _ (hb k)) (Ideal.mul_mem_left _ _ (ha k))
abbrev A := ↥S
def c (a : B) : A := ⟨C a, by intro k; simp⟩
def p := c 2
def x := c X₀
def I : Ideal A := Ideal.span {p,x}


lemma pm : p ∈ I := Ideal.subset_span (by simp)
lemma xm : x ∈ I := Ideal.subset_span (by simp)

def term (k : ℕ) (a : B) (ha : a ∈ M k) : A :=
  ⟨C a * X k, by
    intro j
    by_cases e : k = j
    · subst j; simpa [D, pderiv_C_mul] using ha
    · simp [D, pderiv_X_of_ne e]⟩

def u (k : ℕ) := p^k * term k (X₀^(k+1)) (Ideal.subset_span (by simp))
def v (k : ℕ) := x^k * term k (2^(k+1)) (Ideal.subset_span (by simp))

lemma rel (k : ℕ) : p * u k = x * v k := by
  apply Subtype.ext
  change C (2 : B) * (C (2 : B)^k * (C (X₀^(k+1)) * X k)) =
    C X₀ * (C X₀^k * (C ((2 : B)^(k+1)) * X k))
  rw [map_pow, map_pow, pow_succ, pow_succ]
  ring

abbrev H := AdicCompletion I A

def series (f : ℕ → A) (hf : ∀ k, f k ∈ I^k) : H :=
  AdicCompletion.mk I A (AdicCauchySequence.mk I A
    (fun n => ∑ k ∈ Finset.range n, f k) (by
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Finset.sum_range_succ]
      simpa using (I^n).neg_mem (hf n)))

def U := series u fun k => Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow pm k)
def V := series v fun k => Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow xm k)

lemma completed : p • U = x • V := by
  apply AdicCompletion.ext
  intro n
  rw [val_smul_apply, val_smul_apply]
  change Submodule.Quotient.mk (p * ∑ j ∈ Finset.range n, u j) =
    Submodule.Quotient.mk (x * ∑ j ∈ Finset.range n, v j)
  simp only [Finset.mul_sum, rel]

lemma bound (n : ℕ) : I^n ≤ Ideal.span {p^n,x} := by
  induction n with
  | zero =>
    intro a _
    exact Ideal.mem_span_pair.mpr ⟨a,0,by simp⟩
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp (ih ha)
    obtain ⟨t,w,rfl⟩ := Ideal.mem_span_pair.mp hb
    exact Ideal.mem_span_pair.mpr ⟨r*t, r*p^n*w + s*(t*p+w*x), by rw [pow_succ]; ring⟩

def test (k : ℕ) (a : A) : ℤ := (D k a.val).coeff (k+1)
@[simp] lemma test_add (k : ℕ) (a b : A) :
    test k (a+b) = test k a + test k b := by
  simp [test]
lemma two_pow (k : ℕ) : (2 : B)^k = Polynomial.C ((2 : ℤ)^k) := by
  simp

lemma low (k : ℕ) (a : B) (ha : a ∈ M k) : (2:ℤ)^(k+1) ∣ a.coeff k := by
  obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp ha
  rw [Polynomial.coeff_add, two_pow, Polynomial.coeff_mul_C,
    Polynomial.coeff_mul_X_pow']
  simp

lemma test_deep (k : ℕ) (a : A) (ha : a ∈ I^(k+1)) :
    (2:ℤ)^(k+1) ∣ test k a := by
  obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp (bound _ ha)
  rw [test_add]
  apply dvd_add
  · change (2:ℤ)^(k+1) ∣ (D k (r.val * (C (2:B))^(k+1))).coeff (k+1)
    rw [← map_pow, D_mul, D_C, constantCoeff_C, two_pow, mul_zero, zero_add, Polynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  · change (2:ℤ)^(k+1) ∣ (D k (s.val * C X₀)).coeff (k+1)
    rw [D_mul, D_C, constantCoeff_C, mul_zero, zero_add, Polynomial.coeff_X_mul]
    exact low k _ (s.property k)

lemma test_partial (k : ℕ) :
    test k (∑ j ∈ Finset.range (k+1), u j) = (2:ℤ)^k := by
  have h : ∀ j, D k (u j).val =
      (2:B)^j * X₀^(j+1) * (if j = k then 1 else 0) := by
    intro j
    change D k (C (2:B)^j * (C (X₀^(j+1)) * X j)) = _
    rw [← map_pow]
    by_cases e : j = k
    · subst j; simp [D]
    · simp [D, pderiv_X_of_ne e, e]
  unfold test
  change (D k (S.subtype (∑ j ∈ Finset.range (k+1), u j))).coeff (k+1) = _
  rw [map_sum]
  have hd : D k (∑ j ∈ Finset.range (k+1), (u j).val) =
      ∑ j ∈ Finset.range (k+1), D k (u j).val := by simp [D]
  change (D k (∑ j ∈ Finset.range (k+1), (u j).val)).coeff (k+1) = _
  rw [hd, Finset.sum_eq_single k]
  · rw [h, if_pos rfl, mul_one, two_pow, Polynomial.coeff_C_mul]
    simp
  · intro j _ hj
    simp [h, hj]
  · simp

lemma regular_relation (a b : A) (hab : a*p+b*x = 0) :
    ∀ᶠ k in cofinite, ∀ z : A, (2:ℤ)^(k+1) ∣ test k (a*z) := by
  have eq := congrArg (fun t : A => Polynomial.eval 0 (constantCoeff t.val)) hab
  change Polynomial.eval 0 (constantCoeff (a.val*C (2:B)+b.val*C X₀)) =
    Polynomial.eval 0 (constantCoeff (0:R)) at eq
  have hd : X₀ ∣ constantCoeff a.val := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero] using eq
  obtain ⟨q,hq⟩ := hd
  filter_upwards [a.val.vars.eventually_cofinite_notMem] with k hk
  intro z
  have dz : D k a.val = 0 := by simp [D, pderiv_eq_zero_of_notMem_vars hk]
  change (2:ℤ)^(k+1) ∣ (D k (a.val*z.val)).coeff (k+1)
  rw [D_mul, dz, mul_zero, add_zero, hq, mul_assoc, Polynomial.coeff_X_mul]
  exact low k _ (Ideal.mul_mem_left _ _ (z.property k))

-- A finite sum of completed multiples of relations passes this test
-- outside a finite set of indices, while the diagonal series never does.
def Good (y : H) : Prop :=
  ∀ᶠ k in cofinite, ∃ a : A, y.val (k+1) = Submodule.Quotient.mk a ∧
    (2:ℤ)^(k+1) ∣ test k a

lemma bad : ¬ Good U := by
  intro h
  obtain ⟨k,a,ha,ha'⟩ := h.exists
  change Submodule.Quotient.mk (∑ j ∈ Finset.range (k+1), u j) = _ at ha
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top] at ha
  have hd := dvd_add (test_deep k _ ha) ha'
  rw [← test_add, sub_add_cancel, test_partial] at hd
  have h2 : ¬ IsUnit (2:ℤ) := by norm_num [Int.isUnit_iff]
  exact Nat.not_succ_le_self k ((pow_dvd_pow_iff (by norm_num : (2:ℤ) ≠ 0) h2).mp hd)

def g : (A × A) →ₗ[A] I :=
  (LinearMap.toSpanSingleton A I ⟨p,pm⟩).coprod
    (LinearMap.toSpanSingleton A I ⟨x,xm⟩)

lemma g_surj : Function.Surjective g := by
  intro a
  obtain ⟨r,s,h⟩ := Ideal.mem_span_pair.mp a.property
  exact ⟨(r,s), Subtype.ext h⟩

def proj : ((A × A) ⊗[A] H) →ₗ[A] H :=
  (TensorProduct.lid A H).toLinearMap ∘ₗ (LinearMap.fst A A A).rTensor H

@[simp] lemma proj_tmul (z : A × A) (y : H) :
    proj (z ⊗ₜ[A] y) = z.1 • y := by simp [proj]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
lemma good_rel (t : g.ker ⊗[A] H) :
    Good (proj (g.ker.subtype.rTensor H t)) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [_root_.map_zero, _root_.map_zero]
    exact Eventually.of_forall fun k => ⟨0,rfl,by simp [test,D]⟩
  | add t w ht hw =>
    rw [map_add, map_add]
    unfold Good at *
    filter_upwards [ht,hw] with k hk hl
    obtain ⟨a,ha,da⟩ := hk
    obtain ⟨b,hb,db⟩ := hl
    refine ⟨a+b,?_,by rw [test_add]; exact dvd_add da db⟩
    rw [val_add_apply, ha, hb]
    rfl
  | tmul z y =>
    rw [LinearMap.rTensor_tmul, proj_tmul]
    have hz : z.val.1*p + z.val.2*x = 0 :=
      congrArg (fun a : I => a.val) (show g z.val = 0 from z.property)
    obtain ⟨f,rfl⟩ := AdicCompletion.mk_surjective I A y
    unfold Good
    filter_upwards [regular_relation _ _ hz] with k hk
    exact ⟨z.val.1 * f (k+1),rfl,hk _⟩

lemma lift_relation {T : Type} [CommRing T] (L : Ideal T)
    (f : (T × T) →ₗ[T] L) (hf : Function.Surjective f)
    (y z : AdicCompletion L T)
    (he : (f (1,0)).val • y = (f (0,1)).val • z)
    (hi : Function.Injective
        (LinearMap.mul' T (AdicCompletion L T) ∘ₗ
          LinearMap.rTensor (AdicCompletion L T)
            (Algebra.linearMap T (AdicCompletion L T) ∘ₗ L.subtype))) :
    ∃ t : f.ker ⊗[T] AdicCompletion L T,
      f.ker.subtype.rTensor (AdicCompletion L T) t =
        ((1,0) : T × T) ⊗ₜ[T] y - ((0,1) : T × T) ⊗ₜ[T] z := by
  have ex := rTensor_exact (AdicCompletion L T) (LinearMap.exact_subtype_ker_map f) hf
  apply (ex _).mp
  rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, sub_eq_zero]
  apply hi
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    Algebra.linearMap_apply, Submodule.subtype_apply, ← Algebra.smul_def]
  exact he

end Counter

open Counter

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176276_c2.main) := by
  intro claim
  have fg : I.FG := Submodule.fg_span (Set.finite_singleton x |>.insert p)
  have inj := claim A I fg (fun _ _ h => mem_nonZeroDivisors_iff_ne_zero.mpr h)
  have gp : g (1,0) = ⟨p,pm⟩ := by simp [g]
  have gx : g (0,1) = ⟨x,xm⟩ := by simp [g]
  obtain ⟨t,ht⟩ := lift_relation (T := A) I g g_surj U V (by rw [gp,gx]; exact completed) inj
  have h := good_rel t
  rw [ht] at h
  apply bad
  simpa only [map_sub, proj_tmul, one_smul, zero_smul A V, sub_zero] using h
