import OMAStatements.S_mo_19933_c2

open OMA.S_mo_19933_c2 MvPolynomial
namespace DensityProof
variable {L : Type} [Field L] [Algebra ℂ L] {H : Subgroup (Aut L)} {τ : Aut L}

/- 若 τ 固定 H 的不动域，则 H 上成立的每个有限线性关系在 τ 上也成立。
对最小反例消元，迫使所有非零系数之比都在不动域中。 -/
private theorem transfer (fixes : ∀ x : L, (∀ σ ∈ H, σ x = x) → τ x = x)
    {ι : Type} (s : Finset ι) (a b : ι → L)
    (rel : ∀ σ ∈ H, ∑ i ∈ s, a i * σ (b i) = 0) :
    ∑ i ∈ s, a i * τ (b i) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_contra bad
    have smaller (d : ι → L) (hd : ∀ σ ∈ H, ∑ i ∈ s, d i * σ (b i) = 0)
        (j : ι) (hj : j ∈ s) (hz : d j = 0) :
        ∑ i ∈ s, d i * τ (b i) = 0 := by
      have cut (σ : Aut L) : ∑ i ∈ s, d i * σ (b i) =
          ∑ i ∈ s.erase j, d i * σ (b i) := by
        rw [← Finset.add_sum_erase _ _ hj, hz, zero_mul, zero_add]
      rw [cut]
      apply ih _ (Finset.erase_ssubset hj)
      intro σ hσ
      rw [← cut, hd σ hσ]
    have unique (d : ι → L) (hd : ∀ σ ∈ H, ∑ i ∈ s, d i * σ (b i) = 0)
        (j : ι) (hj : j ∈ s) (hz : d j = 0) (i : ι) (hi : i ∈ s) : d i = 0 := by
      have expand (σ : Aut L) :
          ∑ k ∈ s, (d i * a k - a i * d k) * σ (b k) =
          d i * (∑ k ∈ s, a k * σ (b k)) - a i * (∑ k ∈ s, d k * σ (b k)) := by
        simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
      have h := smaller (fun k => d i * a k - a i * d k)
        (fun σ hσ => by rw [expand, rel σ hσ, hd σ hσ]; ring) i hi (by ring)
      rw [expand, smaller d hd j hj hz, mul_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_right bad
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ s, a j ≠ 0 := by
      by_contra! h
      exact bad (Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_mul])
    have ratio (i : ι) (hi : i ∈ s) : τ (a i / a j) = a i / a j := by
      apply fixes
      intro ρ hρ
      rw [map_div₀, div_eq_div_iff ((map_ne_zero ρ).mpr hj') hj']
      apply sub_eq_zero.mp
      refine unique (fun k => ρ (a k) * a j - a k * ρ (a j)) ?_ j hj (by ring) i hi
      intro σ hσ
      have tr := congrArg ρ (rel (ρ⁻¹ * σ) (H.mul_mem (H.inv_mem hρ) hσ))
      simp only [map_sum, map_mul, ← AlgEquiv.mul_apply, mul_inv_cancel_left, map_zero] at tr
      simp only [sub_mul, Finset.sum_sub_distrib]
      simp_rw [mul_right_comm _ (a j) (σ _), mul_right_comm _ (ρ (a j)) (σ _)]
      rw [← Finset.sum_mul, ← Finset.sum_mul, tr, rel σ hσ, zero_mul, zero_mul, sub_zero]
    have base := rel 1 H.one_mem
    change ∑ i ∈ s, a i * b i = 0 at base
    have h := congrArg τ (congrArg (fun x : L => x / a j) base)
    simp only [Finset.sum_div, mul_div_right_comm, map_sum, map_mul, zero_div, map_zero] at h
    apply bad
    refine (div_eq_zero_iff.mp ?_).resolve_right hj'
    rw [Finset.sum_div]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i hi
    rw [ratio i hi, mul_div_right_comm]

variable {n : ℕ} (S : System n L)

private theorem expandPoly (p : MvPolynomial (Idx n) L) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → L), ∀ σ : Aut L,
      eval (actionMatrix S σ) p = ∑ i, a i * σ (b i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Unit, inferInstance, fun _ => c, fun _ => 1, fun σ => by simp⟩
  | add p q hp hq =>
    obtain ⟨ι, fi, a, b, h⟩ := hp
    obtain ⟨κ, fk, c, d, g⟩ := hq
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, ?_⟩
    intro σ
    rw [map_add, h, g, Fintype.sum_sum_type]
    rfl
  | mul_X p k hp =>
    obtain ⟨ι, fi, a, b, h⟩ := hp
    refine ⟨ι × Fin n, inferInstance, fun ij => a ij.1 * S.B k.1 ij.2,
      fun ij => b ij.1 * S.Y ij.2 k.2, ?_⟩
    intro σ
    rw [map_mul, h, eval_X, Fintype.sum_prod_type, actionMatrix, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply, map_mul]
    ring


private theorem imagePoly (p : MvPolynomial (Option (Idx n)) ℂ) :
    ∃ P : MvPolynomial (Idx n) L, ∀ σ : Aut L, galois S σ →
      eval (actionMatrix S σ) P = σ (eval₂Hom (algebraMap ℂ L)
        (fun k : Option (Idx n) => k.elim S.z (fun ij => S.Y ij.1 ij.2)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (algebraMap ℂ L c), fun σ _ => ?_⟩
    rw [eval_C, eval₂Hom_C, σ.commutes]
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun σ h => by rw [map_add, hP σ h, hQ σ h, map_add, map_add]⟩
  | mul_X p k hp =>
    obtain ⟨P, hP⟩ := hp
    cases k with
    | none =>
      refine ⟨P * C S.z, fun σ h => ?_⟩
      rw [map_mul, hP σ h, eval_C, map_mul, eval₂Hom_X', map_mul]
      exact congrArg (_ * ·) h.1.symm
    | some k =>
      refine ⟨P * ∑ j, C (S.Y k.1 j) * X (j, k.2), fun σ h => ?_⟩
      rw [map_mul, hP σ h, map_sum, map_mul, eval₂Hom_X', map_mul]
      congr 1
      simp only [map_mul, eval_C, eval_X, actionMatrix]
      have e : S.Y * (S.B * S.Y.map σ) = S.Y.map σ := by
        rw [← Matrix.mul_assoc, S.rightInv, Matrix.one_mul]
      exact congrArg (fun m : Matrix (Fin n) (Fin n) L => m k.1 k.2) e

theorem criterion {H : Subgroup (Aut L)} (hm : isMonodromy S H) :
    monodromyDense S H ↔ ∀ x : L, (∀ σ ∈ H, σ x = x) → ∀ σ, galois S σ → σ x = x := by
  constructor
  · intro dense x hx
    obtain ⟨p, q, h⟩ := S.generated x
    let e := eval₂Hom (algebraMap ℂ L)
      (fun k : Option (Idx n) => k.elim S.z (fun ij => S.Y ij.1 ij.2))
    change e q ≠ 0 ∧ x = e p / e q at h
    obtain ⟨P, hP⟩ := imagePoly S p
    obtain ⟨Q, hQ⟩ := imagePoly S q
    have test (σ : Aut L) (hσ : galois S σ) :
        eval (actionMatrix S σ) (P - C x * Q) = 0 ↔ σ x = x := by
      rw [map_sub, map_mul, eval_C, hP σ hσ, hQ σ hσ, sub_eq_zero]
      have eq : σ x = σ (e p) / σ (e q) := by rw [h.2, map_div₀]
      rw [eq, div_eq_iff ((map_ne_zero σ).mpr h.1)]
    intro σ hσ
    exact (test σ hσ).mp (dense _ (fun ρ hρ => (test ρ (hm.1 ρ hρ)).mpr (hx ρ hρ)) σ hσ)
  · intro fixed p hp τ hτ
    obtain ⟨ι, fi, a, b, e⟩ := expandPoly S p
    rw [e]
    exact transfer (H := H) (fun x hx => fixed x hx τ hτ) Finset.univ a b
      (fun σ hσ => (e σ).symm.trans (hp σ hσ))

end DensityProof

theorem OMA.solution : type_of% @OMA.S_mo_19933_c2.main := by
  intro n L _ _ S H hm
  have crit := DensityProof.criterion S hm
  refine ⟨crit, fun hr => crit.mpr ?_⟩
  intro x hx σ hσ
  obtain ⟨p, q, _, rfl⟩ := hr x hx
  rw [map_div₀, ← Polynomial.aeval_algHom_apply σ S.z p,
    ← Polynomial.aeval_algHom_apply σ S.z q, hσ.1]

