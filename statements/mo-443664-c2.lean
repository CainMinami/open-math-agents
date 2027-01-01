-- corrects: mo-443664
import Mathlib

/-!
David Roberson, https://mathoverflow.net/questions/443664 (CC BY-SA 4.0).
We characterize all extreme points by a homogeneous real linear system.
The two blocks are M and χ* M χ, with χ normalized by the square root
of the group order. Each block contributes row and column equations,
reality equations, and one additional equation per zero entry.
-/
namespace OMA.S_mo_443664_c2
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

abbrev Side (G : Type) [AddCommGroup G] := G ⊕ AddChar G ℂ
abbrev Cell (G : Type) [AddCommGroup G] :=
  (G × G) ⊕ (AddChar G ℂ × AddChar G ℂ)

def entry (i : Cell G) : Matrix G G ℂ →ₗ[ℝ] ℂ :=
  match i with
  | .inl p => {
      toFun := fun M => M p.1 p.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  | .inr p => {
      toFun := fun M => (Fintype.card G : ℂ)⁻¹ *
        ∑ a, ∑ b, star (p.1 a) * M a b * p.2 b
      map_add' := by intros; simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [RingHom.id_apply, Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum] }

def row (i : Side G) : Matrix G G ℂ →ₗ[ℝ] ℂ :=
  match i with
  | .inl a => ∑ b : G, entry (Sum.inl (a,b))
  | .inr χ => ∑ ψ : AddChar G ℂ, entry (Sum.inr (χ,ψ))

def col (i : Side G) : Matrix G G ℂ →ₗ[ℝ] ℂ :=
  match i with
  | .inl b => ∑ a : G, entry (Sum.inl (a,b))
  | .inr ψ => ∑ χ : AddChar G ℂ, entry (Sum.inr (χ,ψ))

def poly (G : Type) [Fintype G] [AddCommGroup G] : Set (Matrix G G ℂ) :=
  {M | (∀ i : Side G, row i M = 1 ∧ col i M = 1) ∧
       ∀ j : Cell G, (entry j M).im = 0 ∧ 0 ≤ (entry j M).re}

theorem main : ∀ {G : Type} [Fintype G] [AddCommGroup G] (M : Matrix G G ℂ),
    M ∈ (poly G).extremePoints ℝ ↔ M ∈ poly G ∧
      ∀ D : Matrix G G ℂ, (∀ i : Side G, row i D = 0 ∧ col i D = 0) →
        (∀ j : Cell G, (entry j D).im = 0 ∧
          (entry j M = 0 → (entry j D).re = 0)) → D = 0 := by sorry

end
end OMA.S_mo_443664_c2
