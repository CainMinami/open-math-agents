import OMAStatements.S_mo_261452_c2
import Mathlib

namespace W10_mo261452

abbrev F2 := FreeGroup (Fin 2)

/-- The substitution `a ↦ ab, b ↦ abb`. -/
def φ : F2 →* F2 :=
  FreeGroup.lift ![FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1 ^ 2]

/-- Its inverse `a ↦ a b⁻¹ a, b ↦ a⁻¹ b`. -/
def ψ : F2 →* F2 :=
  FreeGroup.lift ![FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0,
    (FreeGroup.of 0)⁻¹ * FreeGroup.of 1]

theorem ψφ : ψ.comp φ = MonoidHom.id F2 := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simp [φ, ψ]
  · simp [φ, ψ, pow_two, mul_assoc]

theorem φ_inj : Function.Injective φ := by
  intro u v h
  have := congrArg ψ h
  have e : ∀ w, ψ (φ w) = w := fun w => by
    rw [← MonoidHom.comp_apply, ψφ, MonoidHom.id_apply]
  rwa [e, e] at this

theorem lift_comp {G : Type} [Group G] (x y : G) :
    FreeGroup.lift ![x * y, x * y ^ 2] = (FreeGroup.lift ![x, y]).comp φ := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simp [φ]
  · simp [φ]

/-- The witness `g₂ g₁⁻¹ g₂ g₃⁻¹`. -/
def w : FreeGroup (Fin 3) :=
  FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹

theorem w_ne_one : w ≠ 1 := by
  intro h
  let f : FreeGroup (Fin 3) →* Multiplicative ℤ :=
    FreeGroup.lift ![1, 1, Multiplicative.ofAdd 1]
  have := congrArg f h
  simp [w, f] at this

end W10_mo261452

theorem OMA.solution : type_of% @OMA.S_mo_261452_c2.main := by
  intro G _ x y
  refine ⟨?_, ?_⟩
  · intro hinj
    apply W10_mo261452.w_ne_one
    apply hinj
    simp only [W10_mo261452.w, map_mul, map_inv, map_one, FreeGroup.lift_apply_of]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    group
  · intro h
    rw [W10_mo261452.lift_comp]
    exact h.comp W10_mo261452.φ_inj
