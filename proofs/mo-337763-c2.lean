import OMAStatements.S_mo_337763_c2
import Mathlib

namespace InnSquareAux

variable {G : Type} [Group G]

lemma key (g : G) :
    MulAut.conj (MulAut.conj g) = 1 ↔ ∀ α : MulAut G, g⁻¹ * α g ∈ Subgroup.center G := by
  constructor
  · intro H α
    have H1 : MulAut.conj g * α * (MulAut.conj g)⁻¹ = α := by
      have := congrArg (fun φ : MulAut (MulAut G) => φ α) H
      simpa [MulAut.conj_apply] using this
    have H3 : ∀ y, g * ((α g)⁻¹ * y * α g) * g⁻¹ = y := by
      intro y
      have H2 := congrArg (fun φ : MulAut G => φ (α.symm y)) H1
      simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_inv_apply, map_mul, map_inv,
        MulEquiv.apply_symm_apply] at H2
      simpa [map_inv, mul_assoc] using H2
    rw [Subgroup.mem_center_iff]
    intro y
    calc y * (g⁻¹ * α g)
        = g⁻¹ * (g * ((α g)⁻¹ * (α g * y * (α g)⁻¹) * α g) * g⁻¹) * α g := by group
      _ = g⁻¹ * (α g * y * (α g)⁻¹) * α g := by rw [H3 (α g * y * (α g)⁻¹)]
      _ = g⁻¹ * α g * y := by group
  · intro hc
    ext α x
    have hz := hc α
    rw [Subgroup.mem_center_iff] at hz
    have hag : α g = g * (g⁻¹ * α g) := by group
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.conj_inv_apply, map_mul, map_inv,
      MulAut.one_apply]
    rw [hag]
    set c := g⁻¹ * α g
    have hc' : ∀ y, y * c⁻¹ = c⁻¹ * y := by
      intro y
      have := hz y
      calc y * c⁻¹ = c⁻¹ * (c * y) * c⁻¹ := by group
        _ = c⁻¹ * (y * c) * c⁻¹ := by rw [this]
        _ = c⁻¹ * y := by group
    calc (g * (g * c) * g⁻¹)⁻¹ * (g * α x * g⁻¹) * (g * (g * c) * g⁻¹)
        = g * (c⁻¹ * (g⁻¹ * α x * g)) * c * g⁻¹ := by group
      _ = g * ((g⁻¹ * α x * g) * c⁻¹) * c * g⁻¹ := by rw [hc']
      _ = α x := by group

end InnSquareAux

theorem OMA.solution : type_of% @OMA.S_mo_337763_c2.main := by
  intro G _
  have hiff : (MulAut.conj : MulAut G →* MulAut (MulAut G)).comp (MulAut.conj : G →* MulAut G) = 1 ↔
      ∀ (α : MulAut G) (g : G), g⁻¹ * α g ∈ Subgroup.center G := by
    constructor
    · intro H α g
      have := DFunLike.congr_fun H g
      exact (InnSquareAux.key g).1 (by simpa using this) α
    · intro H
      ext g : 1
      simpa using (InnSquareAux.key g).2 (fun α => H α g)
  refine ⟨hiff, fun H a b c => ?_⟩
  have hz : ∀ y, y * (b * (a⁻¹ * (b⁻¹ * a))) = b * (a⁻¹ * (b⁻¹ * a)) * y := by
    intro y
    have := Subgroup.mem_center_iff.1 (hiff.1 H (MulAut.conj a⁻¹) b⁻¹) y
    simpa [MulAut.conj_apply, mul_assoc] using this
  set k := b * (a⁻¹ * (b⁻¹ * a))
  have hcomm : a * b * a⁻¹ * b⁻¹ = k := by
    calc a * b * a⁻¹ * b⁻¹ = (a * k) * a⁻¹ := by simp only [k]; group
      _ = (k * a) * a⁻¹ := by rw [hz a]
      _ = k := by group
  rw [hcomm, hz c]
