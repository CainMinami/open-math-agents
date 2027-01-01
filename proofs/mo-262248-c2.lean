import OMAStatements.S_mo_262248_c2

open OMA.S_mo_262248_c2 Polynomial
open scoped TensorProduct

namespace HyperbolicExample
noncomputable section

abbrev R := Polynomial ℂ
abbrev D := DualNumber ℂ
def J : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def poly (A : Type) [CommRing A] [Algebra ℂ A] : A ⊗[ℂ] R →ₐ[ℂ] A[X] :=
  Algebra.TensorProduct.lift CAlgHom (aeval (X : A[X])) (fun _ _ => Commute.all _ _)

lemma tensor_one : (1 : A) ⊗ₜ[ℂ] (1 : R) = 1 := rfl

lemma naturality (f : A →ₐ[ℂ] B) (x : A ⊗[ℂ] R) :
    poly B (Algebra.TensorProduct.map f (AlgHom.id ℂ R) x) =
      mapAlgHom f (poly A x) := by
  suffices (poly B).comp (Algebra.TensorProduct.map f (AlgHom.id ℂ R)) =
      (mapAlgHom f).comp (poly A) from DFunLike.congr_fun this x
  ext
  all_goals simp [poly, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]

lemma constant_entry [IsDomain A] (M : Matrix (Fin 2) (Fin 2) (A ⊗[ℂ] R))
    (h : IsSU (AlgHom.id ℂ R) J M) : ∃ a : A, C a = poly A (M 0 0) := by
  obtain ⟨hd, hu⟩ := h
  rw [Matrix.det_fin_two] at hd
  have he := congrArg (fun N : Matrix (Fin 2) (Fin 2) (A ⊗[ℂ] R) => N 0 1) hu
  simp [Algebra.TensorProduct.map_id, Matrix.mul_apply, Fin.sum_univ_two, J, tensor_one] at he
  have hd' := congrArg (poly A) hd
  have he' := congrArg (poly A) he
  simp only [map_sub, map_add, map_mul, map_one] at hd' he'
  have hprod : poly A (M 0 0) * poly A (M 1 1) = 1 := by
    apply mul_left_cancel₀ (show (2 : A[X]) ≠ 0 by
      simpa only [map_ofNat, map_zero] using (algebraMap ℂ A[X]).injective.ne (show (2 : ℂ) ≠ 0 by norm_num))
    linear_combination hd' + he'
  have hunit : IsUnit (poly A (M 0 0)) :=
    ⟨⟨_, _, hprod, (mul_comm _ _).trans hprod⟩, rfl⟩
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp hunit
  exact ⟨a, ha⟩

def z : D ⊗[ℂ] R := DualNumber.eps ⊗ₜ[ℂ] X
def infinitesimal : Matrix (Fin 2) (Fin 2) (D ⊗[ℂ] R) := !![1 + z, 0; 0, 1 - z]

lemma valid : IsSU (AlgHom.id ℂ R) J infinitesimal := by
  have hz : z * z = 0 := by
    rw [z, Algebra.TensorProduct.tmul_mul_tmul, ← pow_two, DualNumber.eps_pow_two,
      TensorProduct.zero_tmul]
  have hp : (1 + z) * (1 - z) = 1 := by linear_combination -hz
  have hq : (1 - z) * (1 + z) = 1 := by linear_combination -hz
  constructor
  · simp [Matrix.det_fin_two, infinitesimal, hp]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.TensorProduct.map_id, J, infinitesimal, Matrix.mul_apply,
        Fin.sum_univ_two, tensor_one, hp, hq]

lemma varying : ¬ ∃ d : D, C d = poly D (infinitesimal 0 0) := by
  rintro ⟨d, hd⟩
  have hc := congrArg (fun p : D[X] => p.coeff 1) hd
  simp [infinitesimal, z, poly, Polynomial.coeff_one] at hc
  have hh := congrArg TrivSqZeroExt.snd hc
  change (0 : ℂ) = 1 at hh
  exact zero_ne_one hh

end
end HyperbolicExample

open HyperbolicExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262248_c2.main) := by
  intro h
  obtain ⟨P⟩ := h R (AlgHom.id ℂ R) (fun _ => rfl) 2 (by decide) J
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by simp [J, Matrix.det_fin_two])
  let := P.ringCoord
  let := P.algCoord
  obtain ⟨i, f, hf⟩ := P.covers D infinitesimal valid
  let := P.domain i
  obtain ⟨a, ha⟩ := constant_entry (P.point i) (P.valid i)
  apply varying
  refine ⟨f a, ?_⟩
  rw [← hf]
  change C (f a) = poly D (Algebra.TensorProduct.map f (AlgHom.id ℂ R) (P.point i 0 0))
  rw [naturality, ← ha]
  simp
