import OMAStatements.S_mo_150071

-- Reduction mo-150071.R1 of Characterizations of product groups under quasi-isometry
-- Credit: @adavidzh

namespace OMA.R_mo_150071_R1
open OMA.S_mo_150071

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), Nonempty G → IsFinGenSet S →
      (∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite →
        ∀ d : ℕ → ℝ, (∀ n, 0 < d n) → Filter.Tendsto d (ω : Filter ℕ) Filter.atTop →
          ConeIsTreeTimesLine S ω d) →
      ∃ (H : Type) (_ : Group H) (SH : Set H), IsFinGenSet SH ∧
        IsGromovHyperbolic (wordDist SH) ∧
        ∃ f : G → H × ℤ, IsQuasiIsometry (wordDist S)
          (fun p q : H × ℤ => wordDist SH p.1 q.1 + |((p.2 - q.2 : ℤ) : ℝ)|) f

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), ¬ Nonempty G → IsFinGenSet S →
      (∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite →
        ∀ d : ℕ → ℝ, (∀ n, 0 < d n) → Filter.Tendsto d (ω : Filter ℕ) Filter.atTop →
          ConeIsTreeTimesLine S ω d) →
      ∃ (H : Type) (_ : Group H) (SH : Set H), IsFinGenSet SH ∧
        IsGromovHyperbolic (wordDist SH) ∧
        ∃ f : G → H × ℤ, IsQuasiIsometry (wordDist S)
          (fun p q : H × ℤ => wordDist SH p.1 q.1 + |((p.2 - q.2 : ℤ) : ℝ)|) f

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_150071.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 S
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 S hc
  · exact @h2 G _inst1 S hc

end OMA.R_mo_150071_R1
