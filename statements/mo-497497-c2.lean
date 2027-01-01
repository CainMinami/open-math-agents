-- corrects: mo-497497
import Mathlib

/-!
MathOverflow 497497. We work in the generality of locally compact Hausdorff
groups with a compact open subgroup basis at the identity, including p-adic groups.
The criterion says that f ⊗ v has zero class in the H-coinvariants of the
space of compactly supported locally constant W-valued functions. We spell out
the relations on elementary sections supported on left cosets of compact open
subgroups. The span is algebraic, so the criterion requires only finite sums.
-/
namespace OMA.S_mo_497497_c2
open MeasureTheory

variable {G W : Type} [Group G] [TopologicalSpace G] [AddCommGroup W] [Module ℂ W]

def Good (K : Subgroup G) : Prop := IsOpen (K : Set G) ∧ IsCompact (K : Set G)

noncomputable def box (K : Subgroup G) (g : G) (w : W) : G → W :=
  {x | g⁻¹ * x ∈ K}.indicator (fun _ => w)

def relations (H : Subgroup G) (σ : Representation ℂ H W) : Set (G → W) :=
  {u | ∃ (K : Subgroup G) (_ : Good K) (g : G) (h : H) (w : W),
    u = box K (h.val * g) (σ h w) - box K g w}

/-- Right smoothness and contragredient covariance. Together these imply
that each F(g) is fixed by the open subgroup H ∩ gKg⁻¹ of H. -/
def Induced (H : Subgroup G) (σ : Representation ℂ H W)
    (F : G → Module.Dual ℂ W) : Prop :=
  (∃ K : Subgroup G, Good K ∧ ∀ g k, k ∈ K → F (g * k) = F g) ∧
  ∀ (h : H) g w, F (h.val * g) (σ h w) = F g w

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
    (∀ U : Set G, IsOpen U → 1 ∈ U → ∃ K : Subgroup G, Good K ∧ (K : Set G) ⊆ U) →
    ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
      (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W),
    (∀ w, IsLocallyConstant (fun h : H => σ h w)) →
    ∀ (f : G → ℂ) (v : W), IsLocallyConstant f → HasCompactSupport f → v ≠ 0 →
    ((∀ F, Induced H σ F → (∫ g, f g * F g v ∂μ) = 0) ↔
      (fun g => f g • v) ∈ Submodule.span ℂ (relations H σ)) := by sorry

end OMA.S_mo_497497_c2
