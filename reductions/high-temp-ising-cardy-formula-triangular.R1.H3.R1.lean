import OMAReductions.R_high_temp_ising_cardy_formula_triangular_R1

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2611.35535 (Conjecture 1.1)
-- Temperature interpolation in the parent reduction by @TheBeems.
/-!
Center the energy instead of the crossing indicator, then average the
indicator over global spin reversal. After subtracting the constant half,
only two events remain. Both signs can cross the same pair of arcs, or
neither sign can cross. No independence of the two events is used.
-/

namespace OMA.R_high_temp_ising_cardy_formula_triangular_R1_H3_R1
open Filter Topology OMA.S_high_temp_ising_cardy_formula_triangular
open scoped Classical

theorem center {α : Type} [Fintype α] (w E : α → ℝ) (P : α → Prop)
    (hz : (∑ i, w i) ≠ 0) :
    let Z := ∑ i, w i
    let μ := (∑ i, w i * E i) / Z
    let p := (∑ i, if P i then w i else 0) / Z
    let C := fun i => w i * (E i - μ)
    (∑ i, C i) = 0 ∧
      (∑ i, w i * ((if P i then (1:ℝ) else 0) - p) * E i) =
        ∑ i, if P i then C i else 0 := by
  intro Z μ p C
  have hn : Z ≠ 0 := hz
  constructor
  · simp only [C, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ i, w i * E i) - Z * μ = 0
    dsimp only [μ]
    field_simp
    ring
  · calc
      _ = ∑ i, (((if P i then C i else 0) + (if P i then w i else 0) * μ)
            - w i * E i * p) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [C]
        split <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul]
        dsimp only [p, μ]
        ring

theorem pair {α : Type} [Fintype α] (C : α → ℝ) (P : α → Prop)
    (f : α ≃ α) (hc : ∀ i, C (f i) = C i) (h0 : (∑ i, C i) = 0) :
    2 * (∑ i, if P i then C i else 0) =
      (∑ i, if P i ∧ P (f i) then C i else 0) -
      (∑ i, if ¬ P i ∧ ¬ P (f i) then C i else 0) := by
  have perm : (∑ i, if P (f i) then C i else 0) =
      (∑ i, if P i then C i else 0) := by
    simpa only [hc] using f.sum_comp (fun i => if P i then C i else 0)
  rw [two_mul]
  calc
    _ = (∑ i, if P i then C i else 0) + (∑ i, if P (f i) then C i else 0) -
        (∑ i, C i) := by rw [perm, h0, sub_zero]
    _ = _ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases a : P i <;> by_cases b : P (f i) <;> simp [a,b]

theorem reverse_energy (G : Finset TriFace) (σ : {v // v ∈ domainVerts G} → Bool) :
    (∑ e ∈ domainEdges G, evalSpin G (fun v => !(σ v)) e.1 *
        evalSpin G (fun v => !(σ v)) e.2) =
      ∑ e ∈ domainEdges G, evalSpin G σ e.1 * evalSpin G σ e.2 := by
  have neg (v : LatPt) : evalSpin G (fun x => !(σ x)) v = -evalSpin G σ v := by
    unfold evalSpin
    by_cases h : v ∈ domainVerts G
    · cases hσ : σ ⟨v,h⟩ <;> simp [h,hσ]
    · simp [h]
  simp only [neg, neg_mul_neg]

theorem cancel (G : Finset TriFace) (u : ℝ) (A B : Set LatPt) :
    let E := fun σ => ∑ e ∈ domainEdges G, evalSpin G σ e.1 * evalSpin G σ e.2
    let Z := ∑ σ, isingWeight G u σ
    let μ := (∑ σ, isingWeight G u σ * E σ) / Z
    let C := fun σ => isingWeight G u σ * (E σ - μ)
    let P := HasPlusCrossing G A B
    (((∑ σ, if P σ ∧ P (fun v => !(σ v)) then C σ else 0) / Z -
      (∑ σ, if ¬ P σ ∧ ¬ P (fun v => !(σ v)) then C σ else 0) / Z) / 2) =
    (∑ σ : {v // v ∈ domainVerts G} → Bool,
      isingWeight G u σ *
        ((if HasPlusCrossing G A B σ then (1 : ℝ) else 0) - crossingProb G u A B) *
        (∑ e ∈ domainEdges G, evalSpin G σ e.1 * evalSpin G σ e.2)) /
      (∑ σ : {v // v ∈ domainVerts G} → Bool, isingWeight G u σ) := by
  intro E Z μ C P
  let f : Equiv.Perm ({v // v ∈ domainVerts G} → Bool) :=
    ⟨fun σ v => !(σ v), fun σ v => !(σ v),
      fun σ => by funext v; simp, fun σ => by funext v; simp⟩
  have hc : ∀ σ, C (f σ) = C σ := by
    intro σ
    have e : E (f σ) = E σ := reverse_energy G σ
    have w : isingWeight G u (f σ) = isingWeight G u σ := by
      change Real.exp (u * E (f σ)) = Real.exp (u * E σ)
      rw [e]
    dsimp only [C]
    rw [w, e]
  have hz : 0 < Z := Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  obtain ⟨h0,h1⟩ := center (isingWeight G u) E P hz.ne'
  have eq := pair C P f hc h0
  change _ = (∑ σ, isingWeight G u σ *
    ((if P σ then (1:ℝ) else 0) - crossingProb G u A B) * E σ) / Z
  change (∑ σ, isingWeight G u σ *
    ((if P σ then (1:ℝ) else 0) - crossingProb G u A B) * E σ) =
    ∑ σ, if P σ then C σ else 0 at h1
  rw [h1, ← sub_div]
  change ((∑ σ, if P σ ∧ P (f σ) then C σ else 0) -
    (∑ σ, if ¬ P σ ∧ ¬ P (f σ) then C σ else 0)) / Z / 2 = _
  rw [← eq]
  ring

-- Centered energy on configurations where both signs cross.
def H1 : Prop := ∀ (β : ℝ), 0 < β → β < Real.log 3 / 4 →
      ∀ (Ω : Set ℂ) (γ : ℝ → ℂ) (x1 b x2 x3 : ℂ) (Φ : ℂ → ℂ),
        IsJordanQuad Ω γ x1 b x2 x3 Φ →
        ∀ (δ : ℕ → ℝ) (F : ℕ → Finset TriFace) (L : ℕ → ℕ)
          (bdry : ∀ k, Fin (L k) → LatPt)
          (ib i2 i3 : ℕ → ℕ) (h : ℕ → ℝ → ℝ),
          (∀ k, 0 < δ k) →
          Tendsto δ atTop (𝓝 0) →
          (∀ k, IsDiscreteDomain (F k) (L k) (bdry k)) →
          (∀ k, 0 < ib k ∧ ib k < i2 k ∧ i2 k < i3 k ∧ i3 k < L k) →
          (∀ k, Continuous (h k) ∧ StrictMono (h k) ∧ ∀ t : ℝ, h k (t + 1) = h k t + 1) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ t : ℝ,
            ‖polyCurve (δ k) (L k) (bdry k) (h k t) - γ t‖ < ε) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) 0)) atTop (𝓝 x1) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (ib k))) atTop (𝓝 b) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i2 k))) atTop (𝓝 x2) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i3 k))) atTop (𝓝 x3) →
          ∀ t : ℕ → ℝ, (∀ k, t k ∈ Set.Ioo 0 β) →
            Tendsto (fun k =>
              let G := F k
              let A := bdryArc (L k) (bdry k) 0 (ib k)
              let B := bdryArc (L k) (bdry k) (i2 k) (i3 k)
              let u := t k
              let E := fun σ => ∑ e ∈ domainEdges G, evalSpin G σ e.1 * evalSpin G σ e.2
              let Z := ∑ σ, isingWeight G u σ
              let μ := (∑ σ, isingWeight G u σ * E σ) / Z
              let C := fun σ => isingWeight G u σ * (E σ - μ)
              let P := HasPlusCrossing G A B
              (∑ σ, if P σ ∧ P (fun v => !(σ v)) then C σ else 0) / Z) atTop (𝓝 0)

-- Centered energy on configurations where neither sign crosses.
def H2 : Prop := ∀ (β : ℝ), 0 < β → β < Real.log 3 / 4 →
      ∀ (Ω : Set ℂ) (γ : ℝ → ℂ) (x1 b x2 x3 : ℂ) (Φ : ℂ → ℂ),
        IsJordanQuad Ω γ x1 b x2 x3 Φ →
        ∀ (δ : ℕ → ℝ) (F : ℕ → Finset TriFace) (L : ℕ → ℕ)
          (bdry : ∀ k, Fin (L k) → LatPt)
          (ib i2 i3 : ℕ → ℕ) (h : ℕ → ℝ → ℝ),
          (∀ k, 0 < δ k) →
          Tendsto δ atTop (𝓝 0) →
          (∀ k, IsDiscreteDomain (F k) (L k) (bdry k)) →
          (∀ k, 0 < ib k ∧ ib k < i2 k ∧ i2 k < i3 k ∧ i3 k < L k) →
          (∀ k, Continuous (h k) ∧ StrictMono (h k) ∧ ∀ t : ℝ, h k (t + 1) = h k t + 1) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ t : ℝ,
            ‖polyCurve (δ k) (L k) (bdry k) (h k t) - γ t‖ < ε) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) 0)) atTop (𝓝 x1) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (ib k))) atTop (𝓝 b) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i2 k))) atTop (𝓝 x2) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i3 k))) atTop (𝓝 x3) →
          ∀ t : ℕ → ℝ, (∀ k, t k ∈ Set.Ioo 0 β) →
            Tendsto (fun k =>
              let G := F k
              let A := bdryArc (L k) (bdry k) 0 (ib k)
              let B := bdryArc (L k) (bdry k) (i2 k) (i3 k)
              let u := t k
              let E := fun σ => ∑ e ∈ domainEdges G, evalSpin G σ e.1 * evalSpin G σ e.2
              let Z := ∑ σ, isingWeight G u σ
              let μ := (∑ σ, isingWeight G u σ * E σ) / Z
              let C := fun σ => isingWeight G u σ * (E σ - μ)
              let P := HasPlusCrossing G A B
              (∑ σ, if ¬ P σ ∧ ¬ P (fun v => !(σ v)) then C σ else 0) / Z) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_high_temp_ising_cardy_formula_triangular_R1.H3 := by
  intro both neither β hβ hcrit Ω γ x1 b x2 x3 Φ hq δ F L bdry ib i2 i3 h
    hpos hmesh hdom hidx hparam hcurve hx1 hb hx2 hx3 t ht
  have a := both β hβ hcrit Ω γ x1 b x2 x3 Φ hq δ F L bdry ib i2 i3 h
    hpos hmesh hdom hidx hparam hcurve hx1 hb hx2 hx3 t ht
  have c := neither β hβ hcrit Ω γ x1 b x2 x3 Φ hq δ F L bdry ib i2 i3 h
    hpos hmesh hdom hidx hparam hcurve hx1 hb hx2 hx3 t ht
  have lim := (a.sub c).div_const 2
  rw [sub_zero, zero_div] at lim
  apply lim.congr'
  exact Eventually.of_forall fun k => cancel (F k) (t k)
    (bdryArc (L k) (bdry k) 0 (ib k)) (bdryArc (L k) (bdry k) (i2 k) (i3 k))

end OMA.R_high_temp_ising_cardy_formula_triangular_R1_H3_R1
