import OMAStatements.S_mo_431810_c2
import Mathlib

open Matrix OMA.S_mo_431810_c2

namespace PeriodicSpec

theorem mulVec_T (n : ℕ) [NeZero n] (α β γ : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (T n α β γ *ᵥ v) i = β * v i + γ * v (i + 1) + α * v (i - 1) := by
  simp [T, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul]

theorem pow_mod_n {n : ℕ} {y : ℂ} (hy : y ^ n = 1) (m : ℕ) : y ^ (m % n) = y ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hy, one_pow, one_mul]

theorem pow_succ_fin {n : ℕ} [NeZero n] {y : ℂ} (hy : y ^ n = 1) (i : Fin n) :
    y ^ ((i + 1 : Fin n) : ℕ) = y ^ (i : ℕ) * y := by
  rw [Fin.val_add, pow_mod_n hy, pow_add, Fin.val_one', pow_mod_n hy, pow_one]

theorem pow_pred_fin {n : ℕ} [NeZero n] {y : ℂ} (hy : y ^ n = 1) (hy0 : y ≠ 0) (i : Fin n) :
    y ^ ((i - 1 : Fin n) : ℕ) = y ^ (i : ℕ) * y⁻¹ := by
  have h := pow_succ_fin hy (i - 1)
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, mul_inv_cancel₀ hy0, mul_one]

/-- The transform `S(y) = ∑ v_j y^j`. -/
noncomputable def S {n : ℕ} (v : Fin n → ℂ) (y : ℂ) : ℂ := ∑ j, v j * y ^ (j : ℕ)

theorem transform {n : ℕ} [NeZero n] (α β γ : ℂ) (v : Fin n → ℂ) (y : ℂ) (hy : y ^ n = 1)
    (hy0 : y ≠ 0) :
    ∑ i, (T n α β γ *ᵥ v) i * y ^ (i : ℕ) = (β + γ * y⁻¹ + α * y) * S v y := by
  simp only [mulVec_T, add_mul, Finset.sum_add_distrib, S, Finset.mul_sum]
  have e1 : ∑ i : Fin n, γ * v (i + 1) * y ^ (i : ℕ) = ∑ j : Fin n, γ * y⁻¹ * (v j * y ^ (j : ℕ)) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ (fun i => ?_)
    simp only [Equiv.coe_addRight]
    rw [pow_succ_fin hy]
    field_simp
  have e2 : ∑ i : Fin n, α * v (i - 1) * y ^ (i : ℕ) = ∑ j : Fin n, α * y * (v j * y ^ (j : ℕ)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ (fun i => ?_)
    simp only [Equiv.subRight_apply]
    rw [pow_pred_fin hy hy0]
    field_simp
  rw [e1, e2]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem eigvec {n : ℕ} [NeZero n] (α β γ : ℂ) (z : ℂ) (hz : z ^ n = 1) :
    T n α β γ *ᵥ (fun j : Fin n => z ^ (j : ℕ)) = (α / z + β + γ * z) • (fun j : Fin n => z ^ (j : ℕ)) := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, zero_pow (NeZero.ne n)] at hz; exact zero_ne_one hz
  funext i
  rw [mulVec_T, pow_succ_fin hz, pow_pred_fin hz hz0]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

end PeriodicSpec

open PeriodicSpec

theorem OMA.solution : type_of% @OMA.S_mo_431810_c2.main := by
  intro n _ α β γ μ
  constructor
  · rintro ⟨v, hv, he⟩
    have hn : n ≠ 0 := NeZero.ne n
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn
    by_contra hno
    push Not at hno
    -- every transform value vanishes
    have hS : ∀ k : Fin n, S v (ω ^ (k : ℕ)) = 0 := by
      intro k
      set y := ω ^ (k : ℕ)
      have hy : y ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      have hy0 : y ≠ 0 := by
        intro h; rw [h, zero_pow hn] at hy; exact zero_ne_one hy
      have ht := transform α β γ v y hy hy0
      have hl : ∑ i, (T n α β γ *ᵥ v) i * y ^ (i : ℕ) = μ * S v y := by
        rw [he, S, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hl] at ht
      have hne : μ ≠ β + γ * y⁻¹ + α * y := by
        have := hno y⁻¹ (by rw [inv_pow, hy, inv_one])
        intro h; apply this; rw [h, div_inv_eq_mul]; ring
      have := sub_eq_zero.mpr ht
      rw [← sub_mul] at this
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    have hinj : Function.Injective (fun k : Fin n => ω ^ (k : ℕ)) := by
      intro k l h
      exact Fin.ext (hω.pow_inj k.2 l.2 h)
    have hdet := (Matrix.det_vandermonde_ne_zero_iff).mpr hinj
    apply hv
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    funext k
    rw [Pi.zero_apply, ← hS k]
    simp [mulVec, dotProduct, Matrix.vandermonde, S, mul_comm]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun j => z ^ (j : ℕ), ?_, eigvec α β γ z hz⟩
    intro h
    have := congrFun h 0
    simp at this
