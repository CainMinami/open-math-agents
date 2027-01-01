-- corrects: mo-333475-c2
import Mathlib

/-!
https://mathoverflow.net/questions/333475

This extends mo-333475-c2 by describing the generic plane and rank on each
connected component. The exceptional incidences are real analytic. On an
open connected set each incidence is either the whole set or relatively
closed, nowhere dense, and Lebesgue null. The dimension and plane loci
agree on a connected domain. On a disconnected domain each locus is empty
or comes from the generic locus on each component, according to its
generic rank or plane.
Holomorphic maps are expressed by complex analyticity on the open domain.
-/

namespace OMA.S_mo_333475_c3

abbrev Space (m : ℕ) := Fin m → ℂ

noncomputable def plane {m : ℕ} (b : Module.Basis (Fin (2*m)) ℝ (Space m))
    (s : Finset (Fin (2*m) → ℤ)) : Submodule ℝ (Space m) :=
  Submodule.span ℝ ((fun z : Fin (2*m) → ℤ => ∑ j, (z j : ℝ) • b j) '' (s : Set _))

def incidence {m k n : ℕ} (U : Set (Space k)) (f : Fin n → Space k → Space m)
    (W : Submodule ℝ (Space m)) : Set U :=
  {p | ∀ i, f i p.val ∈ W}

def FullMeasureIn {k : ℕ} (U : Set (Space k)) (A : Set U) : Prop :=
  MeasureTheory.volume (Subtype.val '' Aᶜ) = 0

def RealAnalyticZeroSetIn {k : ℕ} (U : Set (Space k)) (A : Set U) : Prop :=
  ∃ g : Space k → ℝ, AnalyticOnNhd ℝ g U ∧ A = {p | g p.val = 0}

theorem main : ∀ (m k n : ℕ) (b : Module.Basis (Fin (2*m)) ℝ (Space m))
    (U : Set (Space k)) (hU : IsOpen U) (f : Fin n → Space k → Space m)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (V : U → Submodule ℝ (Space m))
    (hrat : ∀ p, ∃ s, V p = plane b s)
    (hmem : ∀ p, p ∈ incidence U f (V p))
    (hleast : ∀ p s, p ∈ incidence U f (plane b s) → V p ≤ plane b s)
    (p₀ : U) (hmax : ∀ p, Module.finrank ℝ (V p) ≤ Module.finrank ℝ (V p₀)),
    let D := {p : U | Module.finrank ℝ (V p) = Module.finrank ℝ (V p₀)}
    let E := {p : U | V p = V p₀}
    D = (⋂ s : {s // Module.finrank ℝ (plane b s) < Module.finrank ℝ (V p₀)},
      (incidence U f (plane b s.val))ᶜ) ∧
    E = D ∩ incidence U f (V p₀) ∧ IsGδ D ∧ IsGδ E ∧
    (∀ W, RealAnalyticZeroSetIn U (incidence U f W)) ∧
    (∀ (C : Set (Space k)) (hCU : C ⊆ U), IsOpen C → IsConnected C →
      (∀ W, incidence C f W = Set.univ ∨
        (IsClosed (incidence C f W) ∧ IsNowhereDense (incidence C f W) ∧
          FullMeasureIn C (incidence C f W)ᶜ)) ∧
      ∃ q : C,
        let W := V (Set.inclusion hCU q)
        let G := {p : C | V (Set.inclusion hCU p) = W}
        (∀ p : C, V (Set.inclusion hCU p) ≤ W) ∧
        G = {p : C | Module.finrank ℝ (V (Set.inclusion hCU p)) = Module.finrank ℝ W} ∧
        IsGδ G ∧ Dense G ∧ FullMeasureIn C G ∧
        Set.inclusion hCU ⁻¹' D = {p | p ∈ G ∧ Module.finrank ℝ W = Module.finrank ℝ (V p₀)} ∧
        Set.inclusion hCU ⁻¹' E = {p | p ∈ G ∧ W = V p₀}) ∧
    (IsConnected U → E = D ∧ Dense D ∧ FullMeasureIn U D) := by sorry

end OMA.S_mo_333475_c3
