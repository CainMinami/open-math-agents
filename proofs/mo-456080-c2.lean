import OMAStatements.S_mo_456080_c2
import Mathlib

open OMA.S_mo_456080_c2

namespace LiftAux

lemma lift (k G : Type) [Field k] [CharZero k] [Group G] [Fintype G] : InvariantsLift k G := by
  intro V W _ _ _ _ ρ σ f hf w ⟨u, hu⟩ hw
  have hc : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card G : k)⁻¹ • ∑ g, ρ g u, fun h => ?_, ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    simp [map_mul]
  · rw [map_smul, map_sum]
    simp only [hf, hu, hw, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Left translation on functions on `G`. -/
def transl (k G : Type) [Field k] [Group G] : Representation k G (G → k) where
  toFun g := LinearMap.funLeft k k fun x => g⁻¹ * x
  map_one' := by ext; simp [LinearMap.funLeft]
  map_mul' a b := by
    refine LinearMap.ext fun v => funext fun x => ?_
    simp [LinearMap.funLeft, mul_assoc]

lemma fail (k : Type) [Field k] (p : ℕ) (hp : p.Prime) [CharP k p] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (ρ : Representation k (Equiv.Perm (Fin p)) V)
      (f : V →ₗ[k] k), Function.Surjective f ∧ (∀ g v, f (ρ g v) = f v) ∧
      ∀ v, (∀ g, ρ g v = v) → f v = 0 := by
  refine ⟨Equiv.Perm (Fin p) → k, inferInstance, inferInstance, transl k _,
    ∑ g, LinearMap.proj g, fun c => ⟨Pi.single 1 c, ?_⟩, fun g v => ?_, fun v hv => ?_⟩
  · simp [LinearMap.sum_apply]
  · simp only [LinearMap.sum_apply, LinearMap.proj_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x => rfl
  · have h1 : ∀ g, v g = v 1 := fun g => by
      have := congrFun (hv g) g
      rw [← this]
      simp [transl, LinearMap.funLeft]
    simp only [LinearMap.sum_apply, LinearMap.proj_apply]
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, (CharP.cast_eq_zero_iff k p _).2 (Nat.dvd_factorial hp.pos le_rfl),
      zero_mul]

end LiftAux

open LiftAux in
theorem OMA.solution : type_of% @OMA.S_mo_456080_c2.main := by
  intro k _
  refine ⟨⟨fun h => ?_, fun h n => lift k _⟩, fun p hp _ => fail k p hp⟩
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with h1 | h1
  · obtain ⟨V, _, _, ρ, f, hs, hf, hz⟩ := fail k p h1
    obtain ⟨v, hv, hv1⟩ := h p V k ρ (Representation.trivial k _ k) f (fun g v => by simpa using hf g v) 1
      (hs 1) (fun g => by simp)
    exact absurd ((hz v hv).symm.trans hv1) zero_ne_one
  · subst h1
    exact CharP.charP_to_charZero k
