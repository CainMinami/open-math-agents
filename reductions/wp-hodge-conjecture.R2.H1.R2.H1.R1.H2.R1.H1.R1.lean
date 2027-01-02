import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H1.R2.H1.R1.H2.R1.H1.R1 of step
-- wp-hodge-conjecture.R2.H1.R2.H1.R1.H2.R1.H1

/-!
Quotient Extension Elimination of the Global Complex Cochain P

Separates OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1.H1 into two
independent obligations:
1. H1: Stokes period vanishing on smooth boundaries in X for closed
   pure-(a, b) forms.
2. H2: Smooth-cycle (a, b) Hodge decomposition of L without the global
   complex cochain witness P or continuous boundary vanishing.

Constructs P : Chain (2 * k) (HSpace n) ->ₗ[Q] C killing all continuous
boundaries in X unconditionally inline via LinearMap.exists_extend over Q
on the rational homology quotient.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1_H1_R1

open Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical

private theorem isSmoothChain_add {n k : ℕ} {c₁ c₂ : Chain k (HSpace n)}
    (h₁ : IsSmoothChain c₁) (h₂ : IsSmoothChain c₂) : IsSmoothChain (c₁ + c₂) := by
  intro s hs
  by_cases h : c₁ s = 0
  · apply h₂ s; intro h2; apply hs; rw [Finsupp.add_apply, h, h2, add_zero]
  · exact h₁ s h

private theorem isSmoothChain_smul {n k : ℕ} (q : ℚ) {c : Chain k (HSpace n)}
    (hc : IsSmoothChain c) : IsSmoothChain (q • c) := by
  intro s hs; apply hc s; intro h0; apply hs; rw [Finsupp.smul_apply, h0, smul_zero]

private theorem chainIn_smul {E : Type*} [TopologicalSpace E] {k : ℕ} {X : Set E}
    (q : ℚ) {c : Chain k E} (hc : ChainIn X c) : ChainIn X (q • c) := by
  intro s hs; apply hc s; intro h0; apply hs; rw [Finsupp.smul_apply, h0, smul_zero]

private theorem isCycle_add {E : Type*} [TopologicalSpace E] {k : ℕ} {c₁ c₂ : Chain k E}
    (h₁ : IsCycle c₁) (h₂ : IsCycle c₂) : IsCycle (c₁ + c₂) := by
  cases k with
  | zero => trivial
  | succ j => change boundary j (c₁ + c₂) = 0; rw [map_add, h₁, h₂, add_zero]

private theorem isCycle_smul {E : Type*} [TopologicalSpace E] {k : ℕ} (q : ℚ) {c : Chain k E}
    (hc : IsCycle c) : IsCycle (q • c) := by
  cases k with
  | zero => trivial
  | succ j => change boundary j (q • c) = 0; rw [map_smul, hc, smul_zero]

private theorem extend_weil_offdiag_killing_boundaries {n k t : ℕ} (X : Set (HSpace n))
    (a b : Fin t → ℕ) (eta : Fin t → AmbientForm (HSpace n) (2 * k))
    (hvan : ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
      (∃ b', ChainIn X b' ∧ boundary (2 * k) b' = c) →
      (∑ i : Fin t, if a i = b i then (0 : ℂ) else (-1 : ℂ) ^ (a i + k) * period (eta i) c) = 0) :
    ∃ P : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b', ChainIn X b' → P (boundary (2 * k) b') = 0) ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c →
        P c = ∑ i : Fin t, if a i = b i then (0 : ℂ) else (-1 : ℂ) ^ (a i + k) * period (eta i) c := by
  let periodLinearC : ∀ i : Fin t, Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ := fun i =>
    { toFun := fun c => period (eta i) c
      map_add' := fun c₁ c₂ => by
        unfold period
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ x y => by push_cast; ring)]
      map_smul' := fun q c => by
        unfold period
        rw [Finsupp.sum_smul_index' (fun _ => by simp), RingHom.id_apply, Rat.smul_def, Finsupp.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by
          simp only [smul_eq_mul, Rat.cast_mul]
          ring }
  let f : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ :=
    ∑ i : Fin t,
      if a i = b i then (0 : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ)
      else ((-1 : ℂ) ^ (a i + k)) • periodLinearC i
  have hf_eval : ∀ c : Chain (2 * k) (HSpace n),
      f c = ∑ i : Fin t, if a i = b i then (0 : ℂ) else (-1 : ℂ) ^ (a i + k) * period (eta i) c := by
    intro c
    simp only [f, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hab : a i = b i
    · simp [hab]
    · simp [hab, periodLinearC]
  let B : Submodule ℚ (Chain (2 * k) (HSpace n)) :=
    { carrier := {v | ∃ b' : Chain (2 * k + 1) (HSpace n), ChainIn X b' ∧ boundary (2 * k) b' = v}
      zero_mem' := ⟨0, fun _ h0 => absurd rfl h0, map_zero _⟩
      add_mem' := by
        rintro x y ⟨bx, hbx, rfl⟩ ⟨by', hby, rfl⟩
        refine ⟨bx + by', fun s hs t => ?_, map_add _ bx by'⟩
        by_cases hx : bx s = 0
        · exact hby s (fun hy => hs (by rw [Finsupp.add_apply, hx, hy, add_zero])) t
        · exact hbx s hx t
      smul_mem' := by
        rintro q x ⟨bx, hbx, rfl⟩
        exact ⟨q • bx, chainIn_smul q hbx, map_smul _ q bx⟩ }
  let S : Submodule ℚ (Chain (2 * k) (HSpace n)) :=
    { carrier := {c | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
      zero_mem' := ⟨fun _ h0 => absurd rfl h0, fun _ h0 => absurd rfl h0,
        by cases hk : 2 * k with
           | zero => trivial
           | succ j => exact map_zero (boundary j)⟩
      add_mem' := by
        rintro x y ⟨hxX, hxS, hxC⟩ ⟨hyX, hyS, hyC⟩
        refine ⟨fun s hs t => ?_, isSmoothChain_add hxS hyS, isCycle_add hxC hyC⟩
        by_cases hx : x s = 0
        · exact hyX s (fun hy => hs (by rw [Finsupp.add_apply, hx, hy, add_zero])) t
        · exact hxX s hx t
      smul_mem' := by
        rintro q x ⟨hxX, hxS, hxC⟩
        exact ⟨chainIn_smul q hxX, isSmoothChain_smul q hxS, isCycle_smul q hxC⟩ }
  let pMap : S →ₗ[ℚ] (Chain (2 * k) (HSpace n) ⧸ B) := B.mkQ.comp S.subtype
  have hker : LinearMap.ker pMap ≤ LinearMap.ker (f.comp S.subtype) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    change B.mkQ c.1 = 0 at hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    change f c.1 = 0
    rw [hf_eval]
    exact hvan c.1 c.2.1 c.2.2.1 c.2.2.2 hc
  let V : Submodule ℚ (Chain (2 * k) (HSpace n) ⧸ B) := LinearMap.range pMap
  let g₀ : V →ₗ[ℚ] ℂ :=
    (Submodule.liftQ (LinearMap.ker pMap) (f.comp S.subtype) hker).comp
      (pMap.quotKerEquivRange.symm.toLinearMap)
  obtain ⟨G, hG⟩ := g₀.exists_extend
  let P : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ := G.comp B.mkQ
  refine ⟨P, ?_, ?_⟩
  · intro b' hb'
    have hb_mem : boundary (2 * k) b' ∈ B := ⟨b', hb', rfl⟩
    change G (B.mkQ (boundary (2 * k) b')) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B).mpr hb_mem, map_zero]
  · intro c hcX hcS hcC
    let cs : S := ⟨c, hcX, hcS, hcC⟩
    let v : V := ⟨pMap cs, ⟨cs, rfl⟩⟩
    change G v.1 = _
    have hext : G v.1 = g₀ v := DFunLike.congr_fun hG v
    rw [hext]
    have hinv : pMap.quotKerEquivRange.symm v = Submodule.Quotient.mk cs := by
      apply pMap.quotKerEquivRange.injective
      ext
      simp [v]
    have hval : g₀ v = f c := by
      simp [g₀, hinv, cs]
    rw [hval, hf_eval]

/-- Stokes period vanishing on smooth cycles bounding in X for closed pure-(a, b) forms. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (k a b : ℕ) (η : AmbientForm (HSpace n) (2 * k)),
      1 ≤ k → k ≤ d → a + b = 2 * k → (∀ l : ℕ, ContDiff ℝ l η) →
      (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
        let f := fun τ => projPt (g τ)
        let D := fderiv ℝ f y
        (∀ v : Fin (2 * k + 1) → HChartSpace d,
          extDeriv η (f y) (fun j => D (v j)) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
          η (f y) (fun j => D (z • v j)) =
            (z ^ a * (star z) ^ b) * η (f y) (fun j => D (v j))) →
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (∃ b', ChainIn X b' ∧ boundary (2 * k) b' = c) → period η c = 0

/-- Smooth-cycle (a, b) Hodge decomposition without the global cochain witness P. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 1 ≤ k → k ≤ d →
    ∀ L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → L (boundary (2 * k) b) = 0) →
    ∃ (t : ℕ) (a b : Fin t → ℕ) (eta : Fin t → AmbientForm (HSpace n) (2 * k)),
      (∀ i, (∀ l : ℕ, ContDiff ℝ l (eta i)) ∧ a i + b i = 2 * k ∧
        ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
          let f := fun τ => projPt (g τ)
          let D := fderiv ℝ f y
          (∀ v : Fin (2 * k + 1) → HChartSpace d,
            extDeriv (eta i) (f y) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
            eta i (f y) (fun j => D (z • v j)) =
              (z ^ (a i) * (star z) ^ (b i)) * eta i (f y) (fun j => D (v j))) ∧
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (L c : ℂ) = ∑ i : Fin t, period (eta i) c

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1.H1 := by
  intro hStokes hDecomp n d X hX k hk hkd L hL
  obtain ⟨t, a, b, eta, heta, hEq⟩ := hDecomp n d X hX k hk hkd L hL
  have hvan : ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
      (∃ b', ChainIn X b' ∧ boundary (2 * k) b' = c) →
      (∑ i : Fin t, if a i = b i then (0 : ℂ) else (-1 : ℂ) ^ (a i + k) * period (eta i) c) = 0 := by
    intro c hcX hcS hcC hbd
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hab : a i = b i
    · simp [hab]
    · simp only [if_neg hab]
      obtain ⟨hcd, hsum, hhol⟩ := heta i
      rw [hStokes n d X hX k (a i) (b i) (eta i) hk hkd hsum hcd hhol c hcX hcS hcC hbd, mul_zero]
  obtain ⟨P, hPbd, hPeq⟩ := extend_weil_offdiag_killing_boundaries X a b eta hvan
  refine ⟨P, t, a, b, eta, hPbd, heta, ?_⟩
  intro c hcX hcS hcC
  exact ⟨hEq c hcX hcS hcC, hPeq c hcX hcS hcC⟩

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1_H1_R1
