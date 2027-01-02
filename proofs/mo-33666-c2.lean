import OMAStatements.S_mo_33666_c2
import Mathlib

open OMA.S_mo_33666_c2 CategoryTheory MonoidalCategory Matrix

namespace P33666

variable {K : Type} [Field K] {n : ℕ}

lemma comm_scalar (a : Kˣ) (g : GL (Fin n) K) :
    GeneralLinearGroup.scalar (Fin n) a * g = g * GeneralLinearGroup.scalar (Fin n) a := by
  ext i j
  simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, mul_comm]

lemma char_det (ψ : Kˣ →* ℂˣ) (g : GL (Fin n) K) :
    (detRep n ψ).character g = (ψ (GeneralLinearGroup.det g) : ℂ) := by
  show LinearMap.trace ℂ ℂ (algebraMap ℂ (Module.End ℂ ℂ) (ψ (GeneralLinearGroup.det g) : ℂ)) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one]
  simp

lemma char_dualRep (V : FDRep ℂ (GL (Fin n) K)) (g : GL (Fin n) K) :
    (dualRep V).character g = V.character g⁻¹ := FDRep.char_dual V g

lemma schur (V : FDRep ℂ (GL (Fin n) K)) [Simple V] (a : Kˣ) :
    ∃ c : ℂ, V.ρ (GeneralLinearGroup.scalar (Fin n) a) = c • LinearMap.id := by
  let z := GeneralLinearGroup.scalar (Fin n) a
  let f : V ⟶ V := ⟨Action.ρ V z, fun g => by
    have h1 : Action.ρ V (z * g) = Action.ρ V (g * z) := by rw [comm_scalar]
    rw [map_mul, map_mul] at h1
    exact h1⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ f
  refine ⟨c, ?_⟩
  have := congrArg (fun h : V ⟶ V => h.hom.hom.hom) hc
  exact this.symm

lemma char_scalar {V : FDRep ℂ (GL (Fin n) K)} {ω : Kˣ →* ℂˣ} (h : HasCentralChar V ω) (a : Kˣ)
    (g : GL (Fin n) K) :
    V.character (GeneralLinearGroup.scalar (Fin n) a * g) = (ω a : ℂ) * V.character g := by
  show LinearMap.trace ℂ V (V.ρ (_ * g)) = _ * LinearMap.trace ℂ V (V.ρ g)
  have e : V.ρ (GeneralLinearGroup.scalar (Fin n) a * g) = (ω a : ℂ) • V.ρ g := by
    rw [map_mul, h a]; rfl
  rw [e, map_smul, smul_eq_mul]

variable [Fintype K]

noncomputable instance : Fintype (GL (Fin n) K) := Fintype.ofFinite _

lemma card_ne : (Nat.card (GL (Fin n) K) : ℂ) ≠ 0 := by
  exact_mod_cast Nat.card_pos.ne'

noncomputable instance : Invertible (Nat.card (GL (Fin n) K) : ℂ) := invertibleOfNonzero card_ne

lemma mult (U V : FDRep ℂ (GL (Fin n) K)) :
    (Module.finrank ℂ (U ⟶ V) : ℂ) =
      (Nat.card (GL (Fin n) K) : ℂ)⁻¹ * ∑ g, V.character g * U.character g⁻¹ :=
  (FDRep.scalar_product_char_eq_finrank_equivariant U V).symm

lemma char_norm (V : FDRep ℂ (GL (Fin n) K)) :
    Simple V ↔ ∑ g, V.character g * V.character g⁻¹ = (Nat.card (GL (Fin n) K) : ℂ) := by
  have := FDRep.simple_iff_char_is_norm_one (k := ℂ) V
  rw [this]

lemma dim_ne (V : FDRep ℂ (GL (Fin n) K)) (hV : Simple V) : (Module.finrank ℂ V : ℂ) ≠ 0 := by
  intro h
  have h0 : Module.finrank ℂ V = 0 := by exact_mod_cast h
  have hs : Subsingleton V := Module.finrank_zero_iff.1 h0
  have h1 := (char_norm V).1 hV
  have : ∀ g, V.character g = 0 := fun g => by
    show LinearMap.trace ℂ V (V.ρ g) = 0
    have : V.ρ g = 0 := Subsingleton.elim _ _
    rw [this, map_zero]
  simp only [this, zero_mul, Finset.sum_const_zero] at h1
  exact card_ne h1.symm

end P33666

open P33666 Classical in
theorem OMA.solution : type_of% @OMA.S_mo_33666_c2.main := by
  intro K _ _ n
  refine ⟨fun V hV => ?_, fun U V W ωU ωV ωW hU hV hW h => ?_, fun V W ψ hV hW => ?_,
    fun U V W ψ => ?_⟩
  · choose c hc using schur V
    have hd := dim_ne V hV
    have tr : ∀ (x : ℂ) (T : V →ₗ[ℂ] V), T = x • LinearMap.id →
        LinearMap.trace ℂ V T = x * (Module.finrank ℂ V : ℂ) := by
      intro x T hT
      rw [hT, map_smul, LinearMap.trace_id, smul_eq_mul]
    have inj : ∀ x y : ℂ, x • (LinearMap.id : V →ₗ[ℂ] V) = y • LinearMap.id → x = y := by
      intro x y h
      have h1 := tr x _ rfl
      rw [h, tr y _ rfl] at h1
      exact (mul_right_cancel₀ hd h1).symm
    let φ : Kˣ →* ℂ :=
      { toFun := c
        map_one' := inj _ _ (by rw [← hc, map_one, map_one, one_smul]; rfl)
        map_mul' := fun a b => inj _ _ (by
          rw [← hc, map_mul, map_mul, hc a, hc b]
          ext v
          simp [mul_smul, smul_comm (c a) (c b)]) }
    refine ⟨φ.toHomUnits, fun a => hc a, fun ω hω => ?_⟩
    ext a
    exact inj _ _ ((hω a).symm.trans (hc a))
  · by_contra hne
    obtain ⟨a, ha⟩ : ∃ a, ωU a ≠ ωV a * ωW a := by
      by_contra hcon
      push Not at hcon
      exact hne (MonoidHom.ext hcon)
    apply h
    have key : ∑ g, (V ⊗ W).character g * U.character g⁻¹ = 0 := by
      set S := ∑ g, (V ⊗ W).character g * U.character g⁻¹ with hS
      have h1 : S = ((ωV a : ℂ) * ωW a * (ωU a : ℂ)⁻¹) * S := by
        conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.mulLeft (GeneralLinearGroup.scalar (Fin n) a))]
        rw [hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        have e : U.character (GeneralLinearGroup.scalar (Fin n) a * g)⁻¹ =
            (ωU a : ℂ)⁻¹ * U.character g⁻¹ := by
          rw [_root_.mul_inv_rev, FDRep.char_mul_comm, ← map_inv, char_scalar hU, map_inv]
          simp
        rw [Equiv.coe_mulLeft, e, FDRep.char_tensor]
        simp only [Pi.mul_apply]
        rw [char_scalar hV, char_scalar hW]
        ring
      by_contra hS0
      have h2 : (ωV a : ℂ) * ωW a * (ωU a : ℂ)⁻¹ = 1 := by
        have : 1 * S = ((ωV a : ℂ) * ωW a * (ωU a : ℂ)⁻¹) * S := by rw [one_mul]; exact h1
        exact (mul_right_cancel₀ hS0 this).symm
      apply ha
      have hu : (ωU a : ℂ) ≠ 0 := (ωU a).ne_zero
      rw [← div_eq_mul_inv, div_eq_one_iff_eq hu] at h2
      ext
      rw [← h2]; simp
    have := mult U (V ⊗ W)
    rw [key, mul_zero] at this
    exact_mod_cast this
  · have hX : Simple (dualRep W ⊗ detRep n ψ) := by
      rw [char_norm]
      rw [← (char_norm W).1 hW, ← Equiv.sum_comp (Equiv.inv (GL (Fin n) K))]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hu : (ψ (GeneralLinearGroup.det g) : ℂ) ≠ 0 := Units.ne_zero _
      simp only [FDRep.char_tensor, Pi.mul_apply, char_dualRep, char_det, Equiv.inv_apply, inv_inv,
        map_inv, Units.val_inv_eq_inv_val]
      field_simp
    have h1 := FDRep.char_orthonormal V (dualRep W ⊗ detRep n ψ)
    have h2 := mult (detRep n ψ) (V ⊗ W)
    have h3 : (Module.finrank ℂ (detRep n ψ ⟶ V ⊗ W) : ℂ) =
        if Nonempty (V ≅ dualRep W ⊗ detRep n ψ) then 1 else 0 := by
      rw [h2, ← h1]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [FDRep.char_tensor, Pi.mul_apply, char_dualRep, inv_inv]
      ring
    split_ifs at h3 ⊢
    · exact_mod_cast h3
    · exact_mod_cast h3
  · have h1 := mult (U ⊗ detRep n ψ) ((V ⊗ detRep n ψ) ⊗ W)
    have h2 := mult U (V ⊗ W)
    have : (Module.finrank ℂ (U ⊗ detRep n ψ ⟶ (V ⊗ detRep n ψ) ⊗ W) : ℂ) =
        (Module.finrank ℂ (U ⟶ V ⊗ W) : ℂ) := by
      rw [h1, h2]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      have hu : (ψ (GeneralLinearGroup.det g) : ℂ) ≠ 0 := Units.ne_zero _
      simp only [FDRep.char_tensor, Pi.mul_apply, char_det, map_inv, Units.val_inv_eq_inv_val]
      field_simp
    exact_mod_cast this
