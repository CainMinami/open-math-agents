import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H1.R2.H1.R1.H3.R1 of step
-- wp-hodge-conjecture.R2.H1.R2.H1.R1.H3
-- Separates finite smooth-cycle homology generation (purely topological, no forms)
-- from the Hodge-Riemann bilinear inequality and positive-definiteness test.

open OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H3_R1

private lemma isSmoothChain_add {n k : ℕ} {c₁ c₂ : Chain k (HSpace n)}
    (h₁ : IsSmoothChain c₁) (h₂ : IsSmoothChain c₂) : IsSmoothChain (c₁ + c₂) := by
  intro s hs
  by_cases h : c₁ s = 0
  · apply h₂ s
    intro h2
    apply hs
    rw [Finsupp.add_apply, h, h2, add_zero]
  · exact h₁ s h

private lemma isSmoothChain_smul {n k : ℕ} (q : ℚ) {c : Chain k (HSpace n)}
    (hc : IsSmoothChain c) : IsSmoothChain (q • c) := by
  intro s hs
  apply hc s
  intro h0
  apply hs
  rw [Finsupp.smul_apply, h0, smul_zero]

private lemma chainIn_smul {E : Type*} [TopologicalSpace E] {k : ℕ} {Z : Set E}
    (q : ℚ) {c : Chain k E} (hc : ChainIn Z c) : ChainIn Z (q • c) := by
  intro s hs
  apply hc s
  intro h0
  apply hs
  rw [Finsupp.smul_apply, h0, smul_zero]

private lemma isCycle_add {E : Type*} [TopologicalSpace E] {k : ℕ} {c₁ c₂ : Chain k E}
    (h₁ : IsCycle c₁) (h₂ : IsCycle c₂) : IsCycle (c₁ + c₂) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (c₁ + c₂) = 0
    rw [map_add, h₁, h₂, add_zero]

private lemma isCycle_smul {E : Type*} [TopologicalSpace E] {k : ℕ} (q : ℚ) {c : Chain k E}
    (hc : IsCycle c) : IsCycle (q • c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (q • c) = 0
    rw [map_smul, hc, smul_zero]

/-- Purely topological finite generation of smooth rational homology on Z. -/
def H1 : Prop :=
  ∀ (m h : ℕ) (Z : Set (HSpace m)), SmoothProj m h Z →
    ∀ k : ℕ, 1 ≤ k → k ≤ h →
    ∃ (M : ℕ) (s : Fin M → Chain (2 * k) (HSpace m)),
      (∀ i, ChainIn Z (s i) ∧ IsSmoothChain (s i) ∧ IsCycle (s i)) ∧
      ∀ u : Chain (2 * k) (HSpace m), ChainIn Z u → IsCycle u →
        ∃ (c : Fin M → ℚ) (b : Chain (2 * k + 1) (HSpace m)),
          ChainIn Z b ∧ boundary (2 * k) b = u - ∑ i, c i • s i

/-- Hodge-Riemann pairing positivity on any finite-dimensional smooth cycle basis of Z. -/
def H2 : Prop :=
  ∀ (m h : ℕ) (Z : Set (HSpace m)), SmoothProj m h Z →
    ∀ k : ℕ, 1 ≤ k → k ≤ h →
    ∃ Q : Chain (2 * k) (HSpace m) →ₗ[ℚ] Chain (2 * k) (HSpace m) →ₗ[ℚ] ℚ,
      ∀ (N : ℕ) (U : (Fin N → ℚ) →ₗ[ℚ] Chain (2 * k) (HSpace m)),
        (∀ v, ChainIn Z (U v) ∧ IsSmoothChain (U v) ∧ IsCycle (U v)) →
        (∀ u : Chain (2 * k) (HSpace m), ChainIn Z u → IsCycle u →
          ∃ v b, ChainIn Z b ∧ boundary (2 * k) b = u - U v) →
        ∀ (u : Chain (2 * k) (HSpace m)), ChainIn Z u → IsSmoothChain u → IsCycle u →
        ∀ (t : ℕ) (a b : Fin t → ℕ) (ω : Fin t → AmbientForm (HSpace m) (2 * k)),
        (∀ i, (∀ l : ℕ, ContDiff ℝ l (ω i)) ∧ a i + b i = 2 * k ∧
          ∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
            let f := fun τ => projPt (g τ)
            let D := fderiv ℝ f y
            (∀ v : Fin (2 * k + 1) → HChartSpace h,
              extDeriv (ω i) (f y) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace h,
              ω i (f y) (fun j => D (z • v j)) =
                (z ^ (a i) * (star z) ^ (b i)) * ω i (f y) (fun j => D (v j))) →
        (∀ y : Fin N → ℚ, (Q u (U y) : ℂ) = ∑ i, period (ω i) (U y)) →
        let D := (∑ i, if a i = b i then 0 else (-1 : ℂ) ^ (a i + k) * period (ω i) u).re
        0 ≤ D ∧ (D = 0 →
          (∀ η, OffDiagonalTest Z h k η → period η u = 0) ∧
          0 ≤ Q u u ∧ (Q u u = 0 → ∃ e, ChainIn Z e ∧ boundary (2 * k) e = u))

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1.H3 := by
  intro hGen hHR m h Z hZ k hk hkh
  obtain ⟨M, s, hs_good, hs_span⟩ := hGen m h Z hZ k hk hkh
  obtain ⟨Q, hQ⟩ := hHR m h Z hZ k hk hkh
  let B : Submodule ℚ (Chain (2 * k) (HSpace m)) :=
    { carrier := {v | ∃ e : Chain (2 * k + 1) (HSpace m), ChainIn Z e ∧ boundary (2 * k) e = v}
      zero_mem' := ⟨0, OMA.R_wp_hodge_conjecture_R2.chainIn_zero' Z, map_zero _⟩
      add_mem' := by
        rintro x y ⟨ex, hex, rfl⟩ ⟨ey, hey, rfl⟩
        exact ⟨ex + ey, OMA.R_wp_hodge_conjecture_R2.chainIn_add hex hey, map_add _ ex ey⟩
      smul_mem' := by
        rintro q x ⟨ex, hex, rfl⟩
        exact ⟨q • ex, chainIn_smul q hex, map_smul _ q ex⟩ }
  let S : Submodule ℚ (Chain (2 * k) (HSpace m)) := Submodule.span ℚ (Set.range s)
  let V : Submodule ℚ (Chain (2 * k) (HSpace m) ⧸ B) := S.map B.mkQ
  have hS_good : ∀ u ∈ S, ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      exact hs_good i
    · exact ⟨OMA.R_wp_hodge_conjecture_R2.chainIn_zero' Z,
        fun _ h0 => absurd rfl h0,
        OMA.R_wp_hodge_conjecture_R2.isCycle_zero'⟩
    · rintro x y _ _ ⟨hxZ, hxS, hxC⟩ ⟨hyZ, hyS, hyC⟩
      exact ⟨OMA.R_wp_hodge_conjecture_R2.chainIn_add hxZ hyZ,
        isSmoothChain_add hxS hyS, isCycle_add hxC hyC⟩
    · rintro q x _ ⟨hxZ, hxS, hxC⟩
      exact ⟨chainIn_smul q hxZ, isSmoothChain_smul q hxS, isCycle_smul q hxC⟩
  have hV_fin : Module.Finite ℚ V := by
    let ψ : (Fin M → ℚ) →ₗ[ℚ] (Chain (2 * k) (HSpace m) ⧸ B) :=
      { toFun := fun c => B.mkQ (∑ i : Fin M, c i • s i)
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        map_smul' := fun q c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
            RingHom.id_apply] }
    have hrange : LinearMap.range ψ = V := by
      ext q
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨∑ i : Fin M, c i • s i, ?_, rfl⟩
        exact Submodule.sum_mem S fun i _ =>
          S.smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩)
      · rintro ⟨u, hu, rfl⟩
        have huZ : ChainIn Z u := (hS_good u hu).1
        have huC : IsCycle u := (hS_good u hu).2.2
        obtain ⟨c, b, hbZ, hbd⟩ := hs_span u huZ huC
        refine ⟨c, ?_⟩
        change B.mkQ (∑ i, c i • s i) = B.mkQ u
        rw [← sub_eq_zero, ← map_sub]
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨-b, chainIn_smul (-1) hbZ |> fun hneg => by simpa using hneg, ?_⟩
        rw [map_neg, hbd]
        abel
    rw [← hrange]
    exact Module.Finite.range ψ
  have : Module.Finite ℚ V := hV_fin
  let N : ℕ := Module.finrank ℚ V
  let eb : Module.Basis (Fin N) ℚ V := Module.finBasis ℚ V
  have hlift : ∀ j : Fin N, ∃ w ∈ S, B.mkQ w = (eb j).val := fun j => (eb j).property
  choose w hwS hwQ using hlift
  let U : (Fin N → ℚ) →ₗ[ℚ] Chain (2 * k) (HSpace m) :=
    { toFun := fun v => ∑ j : Fin N, v j • w j
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun q v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  let G : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => (Q (U x)).comp U
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext; intro y
        change Q (U (x₁ + x₂)) (U y) = Q (U x₁) (U y) + Q (U x₂) (U y)
        rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun q x => by
        apply LinearMap.ext; intro y
        change Q (U (q • x)) (U y) = q * Q (U x) (U y)
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] }
  have hU_good : ∀ v : Fin N → ℚ, ChainIn Z (U v) ∧ IsSmoothChain (U v) ∧ IsCycle (U v) := by
    intro v
    apply hS_good
    change ∑ j : Fin N, v j • w j ∈ S
    exact Submodule.sum_mem S fun j _ => S.smul_mem (v j) (hwS j)
  have hU_span : ∀ u : Chain (2 * k) (HSpace m), ChainIn Z u → IsCycle u →
      ∃ v b, ChainIn Z b ∧ boundary (2 * k) b = u - U v := by
    intro u huZ huC
    obtain ⟨c, b₁, hb₁Z, hbd₁⟩ := hs_span u huZ huC
    have hmem : B.mkQ (∑ i : Fin M, c i • s i) ∈ V :=
      ⟨∑ i : Fin M, c i • s i,
        Submodule.sum_mem S fun i _ => S.smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩), rfl⟩
    let v : Fin N → ℚ := fun j => eb.repr ⟨B.mkQ (∑ i : Fin M, c i • s i), hmem⟩ j
    have hv_eq : B.mkQ (U v) = B.mkQ (∑ i : Fin M, c i • s i) := by
      have hrepr : ∑ j : Fin N, v j • eb j = ⟨B.mkQ (∑ i : Fin M, c i • s i), hmem⟩ :=
        eb.sum_repr ⟨B.mkQ (∑ i : Fin M, c i • s i), hmem⟩
      have hval := congrArg Subtype.val hrepr
      simpa [U, map_sum, map_smul, hwQ] using hval
    have hdiff_mem : (∑ i : Fin M, c i • s i) - U v ∈ B := by
      apply (Submodule.Quotient.mk_eq_zero B).mp
      change B.mkQ ((∑ i : Fin M, c i • s i) - U v) = 0
      rw [map_sub, hv_eq, sub_self]
    obtain ⟨b₂, hb₂Z, hbd₂⟩ := hdiff_mem
    refine ⟨v, b₁ + b₂, OMA.R_wp_hodge_conjecture_R2.chainIn_add hb₁Z hb₂Z, ?_⟩
    rw [map_add, hbd₁, hbd₂]
    abel
  refine ⟨N, U, G, hU_good, hU_span, ?_⟩
  intro x t a b ω hω hG
  have hres := hQ N U hU_good hU_span (U x) (hU_good x).1 (hU_good x).2.1 (hU_good x).2.2
    t a b ω hω (fun y => hG y)
  refine ⟨hres.1, fun hD => ?_⟩
  obtain ⟨hη, hnn, hzero⟩ := hres.2 hD
  refine ⟨hη, hnn, fun hGxx => ?_⟩
  have hUx_mem : U x ∈ B := by
    obtain ⟨e, heZ, hbd⟩ := hzero hGxx
    exact ⟨e, heZ, hbd⟩
  have hmk0 : B.mkQ (U x) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hUx_mem
  have hsum0 : ∑ j : Fin N, x j • eb j = 0 := by
    apply Subtype.ext
    simpa [U, map_sum, map_smul, hwQ] using hmk0
  have hlin := Fintype.linearIndependent_iff.mp eb.linearIndependent x hsum0
  funext j
  exact hlin j

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H3_R1
