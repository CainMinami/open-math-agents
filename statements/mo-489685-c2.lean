-- corrects: mo-489685
import Mathlib

/-!
MathOverflow 489685. We address the proposed multiplication of a Schwartz
kernel by the distance function, over the reals. The product is interpreted
on test tensors by an absolutely summable smooth separated expansion.
The same expansion works for every bounded operator. No pointwise values
of the distribution, or unrestricted multiplication of distributions by
Lipschitz functions, are assumed.
-/
noncomputable section
namespace OMA.S_mo_489685_c2
open MeasureTheory Set TopologicalSpace
open scoped Distributions RealInnerProductSpace ContDiff

def interval : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
def square : Opens (ℝ × ℝ) :=
  ⟨Ioo 0 1 ×ˢ Ioo 0 1, isOpen_Ioo.prod isOpen_Ioo⟩
abbrev H := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
abbrev D := 𝓓(interval, ℝ)

def vec (u : D) : H :=
  (u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport).toLp u

def tensor (u v : D) : 𝓓(square, ℝ) := by
  let f := fun p : ℝ × ℝ => u p.1 * v p.2
  have h : tsupport f ⊆ tsupport u ×ˢ tsupport v := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro p hp
    change u p.1 * v p.2 ≠ 0 at hp
    exact ⟨subset_tsupport u (left_ne_zero_of_mul hp),
      subset_tsupport v (right_ne_zero_of_mul hp)⟩
  exact ⟨f, (u.contDiff.comp contDiff_fst).mul (v.contDiff.comp contDiff_snd),
    (IsCompact.prod u.hasCompactSupport v.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) h, h.trans (Set.prod_mono u.tsupport_subset v.tsupport_subset)⟩

structure Factor where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  bound : ∀ x, ‖val x‖ ≤ 1

def cut (a : Factor) (u : D) : D :=
  ⟨a.val * ⇑u, a.smooth.mul u.contDiff, u.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans u.tsupport_subset⟩

abbrev Idx := ℕ × Fin 5

/-- A smooth separated series for the distance lifts to a bounded operator
whose matrix elements are the corresponding sums of kernel pairings. -/
theorem main :
    ∃ (c : Idx → ℝ) (a b : Idx → Factor), Summable (fun i => ‖c i‖) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
        HasSum (fun i => c i * ((a i).val x * (b i).val y)) |x - y|) ∧
      ∀ (K : H →L[ℝ] H) (k : 𝓓'(square, ℝ)),
        (∀ u v : D, k (tensor u v) = ⟪K (vec u), vec v⟫) →
        ∃ T : H →L[ℝ] H, ∀ u v : D,
          HasSum (fun i => c i * k (tensor (cut (a i) u) (cut (b i) v)))
            ⟪T (vec u), vec v⟫ := by sorry

end OMA.S_mo_489685_c2
