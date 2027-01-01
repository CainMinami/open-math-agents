import OMAStatements.S_arxiv_1906_01636_c2
import Mathlib

namespace FarjounTwo

variable {G H : Type} [Group G] [Group H]

private theorem cen (η : G →* H) (U : ∀ a b : H →* H, a.comp η = b.comp η → a = b)
    (g : G) (hg : g ∈ Subgroup.center G) : η g ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff] at hg ⊢
  have h := U (MulAut.conj (η g)).toMonoidHom (MonoidHom.id H) (by
    ext x
    have := hg x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.id_apply]
    rw [← map_mul, ← this, map_mul]; group)
  intro y
  have := DFunLike.congr_fun h y
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.id_apply] at this
  rw [mul_inv_eq_iff_eq_mul] at this
  exact this.symm

/-- a homomorphism which is central on the image of `η` is central -/
private theorem cenHom (η : G →* H) (U : ∀ a b : H →* H, a.comp η = b.comp η → a = b)
    (φ : H →* H) (hφ : ∀ g, φ (η g) ∈ Subgroup.center H) (h : H) : φ h ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro y
  have e := U ((MulAut.conj y).toMonoidHom.comp φ) φ (by
    ext x
    have := Subgroup.mem_center_iff.1 (hφ x) y
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [this]; group)
  have := DFunLike.congr_fun e h
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
  rwa [mul_inv_eq_iff_eq_mul] at this

/-- `x ↦ φ x * c x` for a central homomorphism `φ` -/
private def twist (φ c : H →* H) (hφ : ∀ h, φ h ∈ Subgroup.center H) : H →* H where
  toFun x := φ x * c x
  map_one' := by simp
  map_mul' x y := by
    have := Subgroup.mem_center_iff.1 (hφ y) (c x)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (φ y), ← this]; group

/-- `g ↦ u g * k * (u g)⁻¹ * k⁻¹` when all these values are central -/
private def comm (u : G →* H) (k : H)
    (hk : ∀ g, u g * k * (u g)⁻¹ * k⁻¹ ∈ Subgroup.center H) : G →* H where
  toFun g := u g * k * (u g)⁻¹ * k⁻¹
  map_one' := by simp
  map_mul' x y := by
    have h := Subgroup.mem_center_iff.1 (hk y) (u x)
    have e : u (x * y) * k * (u (x * y))⁻¹ * k⁻¹
        = u x * (u y * k * (u y)⁻¹ * k⁻¹) * (k * (u x)⁻¹ * k⁻¹) := by
      rw [map_mul]; group
    rw [e, h]
    have h2 := Subgroup.mem_center_iff.1 (hk y) (u x * k * (u x)⁻¹ * k⁻¹)
    rw [h2]; group

private theorem step (η : G →* H) (U : ∀ a b : H →* H, a.comp η = b.comp η → a = b)
    (X : ∀ φ : G →* H, ∃ ψ : H →* H, ψ.comp η = φ) (k : H)
    (hk : ∀ g, η g * k * (η g)⁻¹ * k⁻¹ ∈ Subgroup.center H) (h : H) :
    h * k * h⁻¹ * k⁻¹ ∈ Subgroup.center H := by
  obtain ⟨ψ, hψ⟩ := X (comm η k hk)
  have hv : ∀ g, ψ (η g) = η g * k * (η g)⁻¹ * k⁻¹ := fun g => DFunLike.congr_fun hψ g
  have hc := cenHom η U ψ (fun g => by rw [hv]; exact hk g)
  have e := U (twist ψ (MulAut.conj k).toMonoidHom hc) (MonoidHom.id H) (by
    ext g
    change ψ (η g) * (k * η g * k⁻¹) = η g
    rw [hv]; group)
  have e' : ψ h * (k * h * k⁻¹) = h := DFunLike.congr_fun e h
  have : h * k * h⁻¹ * k⁻¹ = ψ h := by
    calc h * k * h⁻¹ * k⁻¹ = (ψ h * (k * h * k⁻¹)) * k * h⁻¹ * k⁻¹ := by rw [e']
      _ = ψ h := by group
  rw [this]; exact hc h

private theorem two_iff (K : Type) [Group K] : Subgroup.upperCentralSeries K 2 = ⊤ ↔
    ∀ x y : K, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center K := by
  rw [Subgroup.eq_top_iff']
  refine forall_congr' fun x => ?_
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.mem_upperCentralSeries_succ_iff]
  simp only [Subgroup.upperCentralSeries_one, commutatorElement_def]

end FarjounTwo

open FarjounTwo in
theorem OMA.solution : type_of% @OMA.S_arxiv_1906_01636_c2.main := by
  intro L G H _ _ η hη
  have U : ∀ a b : H →* H, a.comp η = b.comp η → a = b := fun a b h =>
    (hη.2 H hη.1 (b.comp η)).unique h rfl
  have X : ∀ φ : G →* H, ∃ ψ : H →* H, ψ.comp η = φ := fun φ => (hη.2 H hη.1 φ).exists
  have C := cen η U
  refine ⟨fun h2 => ?_, fun hab => ?_, C⟩
  · rw [two_iff] at h2 ⊢
    have h1 : ∀ g h, h * η g * h⁻¹ * (η g)⁻¹ ∈ Subgroup.center H := fun g h =>
      step η U X (η g) (fun g' => by simpa using C _ (h2 g' g)) h
    intro h k
    refine step η U X k (fun g => ?_) h
    have := Subgroup.inv_mem _ (h1 g k)
    simpa [mul_assoc] using this
  · have hc : ∀ g, η g ∈ Subgroup.center H := fun g =>
      C g (Subgroup.mem_center_iff.2 fun x => hab x g)
    intro x y
    exact (Subgroup.mem_center_iff.1 (cenHom η U (MonoidHom.id H) hc y) x)
