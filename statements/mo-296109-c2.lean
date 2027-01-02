-- corrects: mo-296109
import Mathlib
namespace OMA.S_mo_296109_c2
abbrev Vertex (K L : Type) [Field K] [Field L] [Algebra K L] :=
  {E : IntermediateField K L // FiniteDimensional K E}
noncomputable def act {K L : Type} [Field K] [Field L] [Algebra K L]
    (g : L ≃ₐ[K] L) (E : Vertex K L) : Vertex K L :=
  ⟨E.val.map g.toAlgHom, by
    let := E.property
    exact (IntermediateField.equivMap E.val g.toAlgHom).toLinearEquiv.finiteDimensional⟩

/-! 每个有限链给出一个闭单形。几何实现取所有这些单形粘合的商拓扑。 -/
noncomputable section
variable (V : Type) [PartialOrder V]
abbrev Chain := {s : Finset V // ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a}
variable {V}
def Bary (s : Chain V) (x : V → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ (∀ v, v ∉ s.val → x v = 0) ∧ ∑ v ∈ s.val, x v = 1
abbrev Cell (s : Chain V) := {x : V → ℝ // Bary s x}
structure Space (W : Type) [PartialOrder W] where
  wt : W → ℝ
  mem : ∃ s : Chain W, Bary s wt
def glue (p : Σ s : Chain V, Cell s) : Space V :=
  ⟨p.2.val, p.1, p.2.property⟩
instance : TopologicalSpace (Space V) := TopologicalSpace.coinduced glue inferInstance

open Classical in
def delta (b v : V) : ℝ := if v = b then 1 else 0

theorem main : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsAlgClosure K L],
    ∃ (b : Vertex K L) (p : Space (Vertex K L))
      (A : (L ≃ₐ[K] L) → Space (Vertex K L) → Space (Vertex K L))
      (H : Space (Vertex K L) × Set.Icc (0 : ℝ) 1 → Space (Vertex K L)),
      b.val = ⊥ ∧ p.wt = delta b ∧
      (∀ g, Continuous (A g)) ∧
      (∀ g x v, (A g x).wt (act g v) = x.wt v) ∧
      (∀ x, A 1 x = x) ∧ (∀ g h x, A (g * h) x = A g (A h x)) ∧
      (∀ g, A g p = p) ∧ Continuous H ∧
      (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) = p) ∧ (∀ t, H (p, t) = p) ∧
      ∀ g x t, H (A g x, t) = A g (H (x, t)) := by sorry
end
end OMA.S_mo_296109_c2
