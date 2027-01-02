import OMAStatements.S_mo_309781_c2
import Mathlib

namespace Semi309781

/-- Inversion `n ↦ -n` as an automorphism of `ℤ` (written multiplicatively). -/
def σ : MulAut (Multiplicative ℤ) := MulEquiv.inv (Multiplicative ℤ)

lemma σ_apply (x : Multiplicative ℤ) : σ x = x⁻¹ := rfl

lemma σ_sq : σ * σ = 1 := by
  ext x
  simp [σ_apply]

lemma σ_zpow_two_mul (k : ℤ) : σ ^ (2 * k) = 1 := by
  rw [zpow_mul, zpow_two, σ_sq, one_zpow]

/-- The additive hom `ℤ → Aut ℤ`, `k ↦ σ ^ k`. -/
def f : ℤ →+ Additive (MulAut (Multiplicative ℤ)) :=
  MonoidHom.toAdditiveRight (zpowersHom (MulAut (Multiplicative ℤ)) σ)

lemma f_apply (k : ℤ) : f k = Additive.ofMul (σ ^ k) := rfl

lemma f_N (N : ℕ) (hN : Even N) : f (N : ℤ) = 0 := by
  obtain ⟨k, hk⟩ := hN
  rw [f_apply, hk, show ((k + k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring, σ_zpow_two_mul]
  rfl

/-- The action of `ℤ/N` (`N` even) through `k ↦ σ ^ k`. -/
noncomputable def act (N : ℕ) (hN : Even N) :
    Multiplicative (ZMod N) →* MulAut (Multiplicative ℤ) :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift N ⟨f, f_N N hN⟩)

lemma act_one (N : ℕ) (hN : Even N) :
    act N hN (Multiplicative.ofAdd (1 : ZMod N)) = σ := by
  have h := ZMod.lift_coe N ⟨f, f_N N hN⟩ (1 : ℤ)
  rw [Int.cast_one] at h
  change Additive.toMul (ZMod.lift N ⟨f, f_N N hN⟩ (1 : ZMod N)) = σ
  rw [h]
  change Additive.toMul (f 1) = σ
  rw [f_apply]
  simp

lemma σ_ne_one : σ ≠ 1 := by
  intro h
  have := congrArg (fun e : MulAut (Multiplicative ℤ) => Multiplicative.toAdd (e (Multiplicative.ofAdd 1))) h
  simp [σ_apply] at this

end Semi309781

open Semi309781 in
theorem OMA.solution : type_of% @OMA.S_mo_309781_c2.main := by
  intro N hN
  refine ⟨act N hN, ?_, ?_⟩
  · intro h
    apply σ_ne_one
    rw [← act_one N hN, h]
    rfl
  · refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1),
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod N)), ?_⟩
    intro h
    have hl := congrArg SemidirectProduct.left h
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left] at hl
    simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, mul_one, one_mul, act_one,
      σ_apply] at hl
    have := congrArg Multiplicative.toAdd hl
    simp at this
