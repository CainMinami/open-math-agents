import OMAReductions.R_mo_364658_R1
import Mathlib

/-!
mo-364658 step R1.H2.  Over a field `K`, in `R = MvPolynomial (Fin n) K` and its fraction
field `F`, a ring hom `σ : F →+* F` that on `R` is the power map `θ : X i ↦ X i ^ e i`
cannot satisfy a nontrivial relation `∑ σ(c a) * ∏ X i ^ (a i) = 0` with `0 ≤ a i < e i`.

Proof: write `c a = u a / v a` in the fraction field and multiply the relation by the
product `A = ∏ algebraMap (θ (v a))`. This clears all denominators and gives
`∑ algebraMap (θ (P a)) * algebraMap (M a) = 0` with `P a = u a * ∏_{b ≠ a} v b`; since
`algebraMap` is injective we get `∑ θ (P a) * M a = 0` in `R`. Expanding `θ (P a)` into
monomials, the exponent of the `d`-th summand of the `a`-th term is `e·d + a` (coordinatewise
`d i * e i + (a i).val`). This map is injective on pairs `(a, d)`: reducing modulo `e i`
recovers `a i`, then dividing by `e i` recovers `d i`. So no two summands share a monomial and
every coefficient of every `P a` vanishes. Hence `u a = 0` and `c a = 0`.
-/

open MvPolynomial

noncomputable section

namespace Aux

section Poly

variable {K : Type*} [Field K] {n : ℕ}

/-- Multiply the `i`-th exponent by `e i`. -/
def escale (e : Fin n → ℕ) (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d i * e i

@[simp] lemma escale_apply (e : Fin n → ℕ) (d : Fin n →₀ ℕ) (i : Fin n) :
    escale e d i = d i * e i := rfl

/-- `escale e` as an additive monoid homomorphism on exponent vectors. -/
def escaleAddHom (e : Fin n → ℕ) : (Fin n →₀ ℕ) →+ (Fin n →₀ ℕ) where
  toFun := escale e
  map_zero' := by ext i; simp
  map_add' := fun d d' => by ext i; simp [add_mul]

lemma escale_injective (e : Fin n → ℕ) (he : ∀ i, 0 < e i) :
    Function.Injective (escale e) := by
  intro d d' h
  ext i
  have hi : d i * e i = d' i * e i := by
    have := congrArg (fun f : Fin n →₀ ℕ => f i) h
    simpa using this
  exact Nat.eq_of_mul_eq_mul_right (he i) hi

/-- The power endomorphism `X i ↦ X i ^ e i` of the polynomial ring. -/
def theta (K : Type*) [Field K] (n : ℕ) (e : Fin n → ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  AddMonoidAlgebra.mapDomainAlgHom K K (escaleAddHom e)

lemma theta_monomial (e : Fin n → ℕ) (d : Fin n →₀ ℕ) (r : K) :
    theta K n e (monomial d r) = monomial (escale e d) r := by
  rw [theta, AddMonoidAlgebra.mapDomainAlgHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

lemma theta_X (e : Fin n → ℕ) (i : Fin n) :
    theta K n e (X i) = (X i : MvPolynomial (Fin n) K) ^ e i := by
  rw [MvPolynomial.X_pow_eq_monomial]
  change theta K n e (monomial (Finsupp.single i 1) 1) = monomial (Finsupp.single i (e i)) 1
  rw [theta_monomial, MvPolynomial.monomial_left_inj one_ne_zero]
  ext j
  by_cases h : i = j <;> simp [escale_apply, Finsupp.single_apply, h]

lemma aeval_eq_theta (e : Fin n → ℕ) :
    (MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin n) K) ^ e i) :
        MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K) = theta K n e := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [theta_X]
  simp

lemma coeff_theta (e : Fin n → ℕ) (P : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    (theta K n e P).coeff m = Finsupp.mapDomain (escale e) (AddMonoidAlgebra.coeff P) m := by
  rw [theta, AddMonoidAlgebra.mapDomainAlgHom_apply]
  rfl

lemma coeff_theta_escale (e : Fin n → ℕ) (he : ∀ i, 0 < e i)
    (P : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ) :
    (theta K n e P).coeff (escale e d) = P.coeff d := by
  rw [coeff_theta]
  exact Finsupp.mapDomain_apply (escale_injective e he) (AddMonoidAlgebra.coeff P) d

lemma coeff_theta_of_notMem (e : Fin n → ℕ) (P : MvPolynomial (Fin n) K)
    {m : Fin n →₀ ℕ} (h : m ∉ Set.range (escale e)) :
    (theta K n e P).coeff m = 0 := by
  rw [coeff_theta]
  exact Finsupp.mapDomain_of_notMem_range (AddMonoidAlgebra.coeff P) m h

lemma theta_injective (e : Fin n → ℕ) (he : ∀ i, 0 < e i) :
    Function.Injective (theta K n e) := by
  intro P Q h
  apply MvPolynomial.ext
  intro d
  have h' := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (escale e d)) h
  rw [coeff_theta_escale e he, coeff_theta_escale e he] at h'
  exact h'

/-- The exponent vector with coordinates `(a i).val`. -/
def aExp (e : Fin n → ℕ) (a : ∀ i, Fin (e i)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

@[simp] lemma aExp_apply (e : Fin n → ℕ) (a : ∀ i, Fin (e i)) (i : Fin n) :
    aExp e a i = (a i).val := rfl

lemma Xvec_eq_monomial (e : Fin n → ℕ) (a : ∀ i, Fin (e i)) :
    (∏ i, (X i : MvPolynomial (Fin n) K) ^ (a i).val) = monomial (aExp e a) 1 := by
  rw [MvPolynomial.prod_X_pow (fun i => (a i).val) Finset.univ,
    MvPolynomial.monomial_left_inj one_ne_zero]
  ext i
  simp [Finsupp.indicator_apply, aExp_apply]

/-- Distinct boxes give distinct exponent vectors `e·d + a`. -/
lemma pair_injective (e : Fin n → ℕ) (he : ∀ i, 0 < e i)
    (a a' : ∀ i, Fin (e i)) (d d' : Fin n →₀ ℕ)
    (h : escale e d + aExp e a = escale e d' + aExp e a') :
    a = a' ∧ d = d' := by
  have hcoord : ∀ i, d i * e i + (a i).val = d' i * e i + (a' i).val := by
    intro i
    have := congrArg (fun f : Fin n →₀ ℕ => f i) h
    simpa [escale_apply, aExp_apply] using this
  have ha : a = a' := by
    funext i
    apply Fin.ext
    have hmod := congrArg (fun x : ℕ => x % e i) (hcoord i)
    rw [Nat.add_comm (d i * e i) (a i).val, Nat.add_comm (d' i * e i) (a' i).val,
      mul_comm (d i) (e i), mul_comm (d' i) (e i),
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (a i).isLt, Nat.mod_eq_of_lt (a' i).isLt] at hmod
    exact hmod
  refine ⟨ha, ?_⟩
  ext i
  have hi := hcoord i
  rw [ha] at hi
  exact Nat.eq_of_mul_eq_mul_right (he i) (Nat.add_right_cancel hi)

/-- Coefficient of `θ P · X^a` at `m`. -/
lemma coeff_theta_mul_Xvec (e : Fin n → ℕ) (P : MvPolynomial (Fin n) K)
    (a : ∀ i, Fin (e i)) (m : Fin n →₀ ℕ) :
    (theta K n e P * (∏ i, (X i : MvPolynomial (Fin n) K) ^ (a i).val)).coeff m
      = ∑ d ∈ P.support, (if escale e d + aExp e a = m then P.coeff d else 0) := by
  have htheta : theta K n e P =
      ∑ d ∈ P.support, monomial (escale e d) (P.coeff d) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => theta_monomial e d (P.coeff d)
  rw [Xvec_eq_monomial, htheta, Finset.sum_mul,
    MvPolynomial.coeff_sum P.support
      (fun d => monomial (escale e d) (P.coeff d) * monomial (aExp e a) 1) m]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial]

/-- Monomials with exponents in the box `[0, e i)` are linearly independent over `θ`. -/
lemma key (e : Fin n → ℕ) (he : ∀ i, 0 < e i)
    (P : (∀ i, Fin (e i)) → MvPolynomial (Fin n) K)
    (hsum : ∑ a, theta K n e (P a) * (∏ i, (X i : MvPolynomial (Fin n) K) ^ (a i).val) = 0) :
    ∀ a, P a = 0 := by
  intro a0
  apply MvPolynomial.ext
  intro d0
  change (P a0).coeff d0 = (0 : MvPolynomial (Fin n) K).coeff d0
  rw [MvPolynomial.coeff_zero]
  set m : Fin n →₀ ℕ := escale e d0 + aExp e a0 with hm
  have hcoefsum : ∑ a, (theta K n e (P a) *
      (∏ i, (X i : MvPolynomial (Fin n) K) ^ (a i).val)).coeff m = 0 := by
    have hcs := MvPolynomial.coeff_sum Finset.univ
      (fun a => theta K n e (P a) * (∏ i, (X i : MvPolynomial (Fin n) K) ^ (a i).val)) m
    rw [← hcs, hsum]
    simp
  have hbig : (∑ a, ∑ d ∈ (P a).support,
      (if escale e d + aExp e a = m then (P a).coeff d else 0)) = 0 := by
    have hEq : (∑ a, ∑ d ∈ (P a).support,
        (if escale e d + aExp e a = m then (P a).coeff d else 0))
        = ∑ a, (theta K n e (P a) *
            (∏ i, (X i : MvPolynomial (Fin n) K) ^ (a i).val)).coeff m :=
      Finset.sum_congr rfl fun a _ => (coeff_theta_mul_Xvec e (P a) a m).symm
    rw [hEq]
    exact hcoefsum
  have hcollapse : (∑ a, ∑ d ∈ (P a).support,
      (if escale e d + aExp e a = m then (P a).coeff d else 0)) = (P a0).coeff d0 := by
    by_cases hd0 : d0 ∈ (P a0).support
    · rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single d0]
        · simp [hm]
        · intro d _ hne
          rw [if_neg]
          intro h
          rw [hm] at h
          exact hne (pair_injective e he a0 a0 d d0 h).2
        · intro hnot
          exact absurd hd0 hnot
      · intro a _ hne
        apply Finset.sum_eq_zero
        intro d _
        rw [if_neg]
        intro h
        rw [hm] at h
        exact hne (pair_injective e he a a0 d d0 h).1
      · intro hnot
        exact absurd (Finset.mem_univ a0) hnot
    · rw [MvPolynomial.notMem_support_iff] at hd0
      rw [hd0]
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro d hd
      rw [if_neg]
      intro h
      rw [hm] at h
      obtain ⟨rfl, rfl⟩ := pair_injective e he a a0 d d0 h
      exact (MvPolynomial.mem_support_iff.mp hd) hd0
  rw [← hcollapse]
  exact hbig

end Poly

section Fractions

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- If elements of the fraction field satisfy a relation with monomials whose independence
holds over the power map `θ`, then all coefficients vanish. -/
lemma fractions_independent
    (θ : R →+* R) (hθ : Function.Injective θ) (σ : F →+* F)
    (hσ : ∀ P : R, σ (algebraMap R F P) = algebraMap R F (θ P))
    {I : Type*} [Fintype I] (M : I → R)
    (hM : ∀ P : I → R, (∑ a, θ (P a) * M a = 0) → ∀ a, P a = 0)
    (c : I → F) (hsum : ∑ a, σ (c a) * algebraMap R F (M a) = 0) :
    ∀ a, c a = 0 := by
  classical
  have hdiv : ∀ a : I, ∃ x y : R, y ∈ nonZeroDivisors R ∧
      algebraMap R F x / algebraMap R F y = c a :=
    fun a => IsFractionRing.div_surjective R (c a)
  choose u v hv hc using hdiv
  have hv_ne : ∀ a, v a ≠ 0 := fun a => by simpa using hv a
  have hσc : ∀ a, σ (c a) = algebraMap R F (θ (u a)) / algebraMap R F (θ (v a)) := by
    intro a
    rw [← hc a, map_div₀, hσ, hσ]
  have hθv_ne : ∀ a, algebraMap R F (θ (v a)) ≠ 0 := by
    intro a h
    have h0 : θ (v a) = 0 := IsFractionRing.injective R F (by rw [h, map_zero])
    exact hv_ne a (hθ (by rw [h0, map_zero]))
  set A : F := ∏ a, algebraMap R F (θ (v a)) with hA
  have hmul : ∑ a, (A * σ (c a)) * algebraMap R F (M a) = 0 := by
    have h1 : A * (∑ a, σ (c a) * algebraMap R F (M a)) = 0 := by
      rw [hsum, mul_zero]
    calc ∑ a, (A * σ (c a)) * algebraMap R F (M a)
        = ∑ a, A * (σ (c a) * algebraMap R F (M a)) := by
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = A * ∑ a, σ (c a) * algebraMap R F (M a) := by rw [Finset.mul_sum]
      _ = 0 := h1
  set P : I → R := fun a => u a * ∏ b ∈ Finset.univ.erase a, v b with hP
  have hterm : ∀ a, A * σ (c a) = algebraMap R F (θ (P a)) := by
    intro a
    have hsplit : A = algebraMap R F (θ (v a)) *
        ∏ b ∈ Finset.univ.erase a, algebraMap R F (θ (v b)) := by
      rw [hA]
      exact (Finset.mul_prod_erase Finset.univ
        (fun b => algebraMap R F (θ (v b))) (Finset.mem_univ a)).symm
    have hmap : algebraMap R F (θ (P a)) =
        algebraMap R F (θ (u a)) *
          ∏ b ∈ Finset.univ.erase a, algebraMap R F (θ (v b)) := by
      simp only [hP, map_mul, map_prod]
    rw [hσc a, hsplit, hmap, div_eq_mul_inv]
    have hne := hθv_ne a
    calc (algebraMap R F (θ (v a)) * ∏ b ∈ Finset.univ.erase a, algebraMap R F (θ (v b))) *
          (algebraMap R F (θ (u a)) * (algebraMap R F (θ (v a)))⁻¹)
        = (algebraMap R F (θ (v a)) * (algebraMap R F (θ (v a)))⁻¹) *
            (algebraMap R F (θ (u a)) *
              ∏ b ∈ Finset.univ.erase a, algebraMap R F (θ (v b))) := by ring
      _ = algebraMap R F (θ (u a)) *
            ∏ b ∈ Finset.univ.erase a, algebraMap R F (θ (v b)) := by
          rw [mul_inv_cancel₀ hne, one_mul]
  have hsumP_alg : ∑ a, algebraMap R F (θ (P a)) * algebraMap R F (M a) = 0 := by
    rw [← hmul]
    exact Finset.sum_congr rfl fun a _ => by rw [hterm a]
  have hsumP : ∑ a, θ (P a) * M a = 0 := by
    apply IsFractionRing.injective R F
    rw [map_zero, map_sum, ← hsumP_alg]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul]
  have hPzero : ∀ a, P a = 0 := hM P hsumP
  intro a
  have hu : u a = 0 := by
    have hpa : u a * ∏ b ∈ Finset.univ.erase a, v b = 0 := by
      simpa [hP] using hPzero a
    rcases mul_eq_zero.mp hpa with h | h
    · exact h
    · exact absurd h (Finset.prod_ne_zero_iff.mpr fun b _ => hv_ne b)
  rw [← hc a, hu, map_zero, zero_div]

end Fractions

end Aux

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_364658_R1.H2 := by
  intro n e he K hK
  intro R F σ hσ c hsum a0
  have hσ' : ∀ P : R,
      σ (algebraMap R F P) = algebraMap R F ((Aux.theta K n e).toRingHom P) := by
    intro P
    rw [hσ P]
    exact congrArg (fun Q => algebraMap R F Q)
      (congrArg (fun f : R →ₐ[K] R => f P)
        (Aux.aeval_eq_theta (K := K) (n := n) (e := e)))
  have hsum' : ∑ a, σ (c a) * algebraMap R F
      (∏ i, (MvPolynomial.X i : R) ^ (a i).val) = 0 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun a _ => by
      congr 1
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow]
  exact Aux.fractions_independent (R := R) (F := F) (I := ∀ i, Fin (e i))
    (θ := (Aux.theta K n e).toRingHom) (Aux.theta_injective e he) σ hσ'
    (fun a => ∏ i, (MvPolynomial.X i : R) ^ (a i).val)
    (Aux.key e he) c hsum' a0

end
