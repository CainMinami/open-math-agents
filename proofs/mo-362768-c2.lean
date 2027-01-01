import OMAStatements.S_mo_362768_c2
import Mathlib

namespace W2S3
open MonoidAlgebra
open scoped commutatorElement

def c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

lemma ord3 : ∀ σ : Equiv.Perm (Fin 3), σ ^ 3 = 1 → σ ≠ 1 → σ = c3 ∨ σ = c3⁻¹ := by decide
lemma c3_cube : c3 ^ 3 = 1 := by decide
lemma c3_ne_one : c3 ≠ 1 := by decide
lemma c3_not_central : Equiv.swap (0 : Fin 3) 1 * c3 ≠ c3 * Equiv.swap (0 : Fin 3) 1 := by decide

/-- A bialgebra isomorphism of group algebras over `ℂ` gives a group isomorphism. -/
noncomputable def toMulEquiv {G K : Type} [Group G] [Group K]
    (f : MonoidAlgebra ℂ G ≃ₐc[ℂ] MonoidAlgebra ℂ K) : G ≃* K :=
  MonoidHom.toMulEquiv (mapDomainOfBialgHom (f : MonoidAlgebra ℂ G →ₐc[ℂ] MonoidAlgebra ℂ K))
    (mapDomainOfBialgHom (f.symm : MonoidAlgebra ℂ K →ₐc[ℂ] MonoidAlgebra ℂ G))
    (by
      rw [← mapDomainOfBialgHom_comp, ← mapDomainOfBialgHom_id (R := ℂ)]
      congr 1
      ext x
      simp)
    (by
      rw [← mapDomainOfBialgHom_comp, ← mapDomainOfBialgHom_id (R := ℂ)]
      congr 1
      ext x
      simp)

/-- Neumann: `S_3` is not a commutator subgroup. -/
lemma not_comm (H : Type) [Group H] (e : commutator H ≃* Equiv.Perm (Fin 3)) : False := by
  set x : commutator H := e.symm c3 with hxdef
  have ex : e x = c3 := by simp [hxdef]
  set X : H := (x : H) with hXdef
  have hX3 : X ^ 3 = 1 := by
    have : x ^ 3 = 1 := e.injective (by rw [map_pow, ex, c3_cube, map_one])
    simpa [X] using congrArg Subtype.val this
  -- every conjugate of X is X or X⁻¹
  have hconj : ∀ h : H, ∃ s : ℤˣ, h * X * h⁻¹ = X ^ (s : ℤ) := by
    intro h
    have hm : h * X * h⁻¹ ∈ commutator H :=
      (inferInstance : (commutator H).Normal).conj_mem _ x.2 h
    set y : commutator H := ⟨_, hm⟩
    have hy3 : (e y) ^ 3 = 1 := by
      rw [← map_pow]
      have : y ^ 3 = 1 := Subtype.ext (by
        change (h * X * h⁻¹) ^ 3 = 1
        rw [conj_pow, hX3]; group)
      rw [this, map_one]
    have hy1 : e y ≠ 1 := by
      intro h1
      have : y = 1 := e.injective (by rw [h1, map_one])
      have h2 : h * X * h⁻¹ = 1 := congrArg Subtype.val this
      apply c3_ne_one
      rw [← ex]
      have : x = 1 := Subtype.ext (by
        change X = 1
        have : X = h⁻¹ * (h * X * h⁻¹) * h := by group
        rw [this, h2]; group)
      rw [this, map_one]
    rcases ord3 _ hy3 hy1 with h1 | h1
    · refine ⟨1, ?_⟩
      have : y = x := e.injective (by rw [h1, ex])
      rw [Units.val_one, zpow_one]; exact congrArg Subtype.val this
    · refine ⟨-1, ?_⟩
      have : y = x⁻¹ := e.injective (by rw [h1, map_inv, ex])
      rw [Units.val_neg, Units.val_one, zpow_neg_one]; exact congrArg Subtype.val this
  have hsq : ∀ s : ℤˣ, X ^ ((s : ℤ) * s) = X := by
    intro s; rw [← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hinv : ∀ (h : H) (s : ℤˣ), h * X * h⁻¹ = X ^ (s : ℤ) → h⁻¹ * X * h⁻¹⁻¹ = X ^ (s : ℤ) := by
    intro h s hs
    rw [inv_inv]
    have : h * X ^ (s : ℤ) * h⁻¹ = X := by rw [← conj_zpow, hs, ← zpow_mul, hsq]
    calc h⁻¹ * X * h = h⁻¹ * (h * X ^ (s : ℤ) * h⁻¹) * h := by rw [this]
      _ = X ^ (s : ℤ) := by group
  have hprod : ∀ (a b : H) (s t : ℤ), a * X * a⁻¹ = X ^ s → b * X * b⁻¹ = X ^ t →
      (a * b) * X * (a * b)⁻¹ = X ^ (s * t) := by
    intro a b s t ha hb
    calc (a * b) * X * (a * b)⁻¹ = a * (b * X * b⁻¹) * a⁻¹ := by group
      _ = X ^ (s * t) := by rw [hb, ← conj_zpow, ha, ← zpow_mul]
  -- commutators centralize X
  have hcomm : ∀ g h : H, ⁅g, h⁆ * X = X * ⁅g, h⁆ := by
    intro g h
    obtain ⟨s, hs⟩ := hconj g
    obtain ⟨t, ht⟩ := hconj h
    have h1 := hprod _ _ _ _ (hprod _ _ _ _ (hprod _ _ _ _ hs ht) (hinv g s hs)) (hinv h t ht)
    have e4 : (s : ℤ) * t * s * t = (s : ℤ) * s * (t * t) := by ring
    rw [e4, zpow_mul, hsq, hsq] at h1
    rw [commutatorElement_def]
    exact mul_inv_eq_iff_eq_mul.mp h1
  have hle : commutator H ≤ Subgroup.centralizer {X} := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro z rfl
    exact (hcomm g h).symm
  set k : commutator H := e.symm (Equiv.swap 0 1)
  have hk := Subgroup.mem_centralizer_iff.mp (hle k.2) X rfl
  have : x * k = k * x := Subtype.ext hk
  have := congrArg e this
  rw [map_mul, map_mul, ex, MulEquiv.apply_symm_apply] at this
  exact c3_not_central this.symm

end W2S3

theorem OMA.solution : type_of% @OMA.S_mo_362768_c2.main := by
  intro H _
  exact ⟨fun f => W2S3.not_comm H (W2S3.toMulEquiv f)⟩
