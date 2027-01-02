-- corrects: mo-250833
import Mathlib

/-!
MathOverflow 250833. The input laws are those of the original processes.
We work on any given Skorokhod representation. The coordinate sigma algebra
on D is the J₁ Borel sigma algebra. We use the time-change characterization
of J₁ convergence and bounded continuous tests for weak convergence.

The individual filtrations transfer martingale problems by law. For a
simultaneous solution one must test the joint past. For the limit alone
we characterize admissible filtrations by asymptotic integral identities
under an integrable envelope and a.s. continuity along J₁ sequences.
-/
namespace OMA.S_mo_250833_c2
open MeasureTheory Filter Set
open scoped Topology

abbrev Time (T : ℝ) := Icc (0 : ℝ) T

variable {T : ℝ}

abbrev D (T : ℝ) := {x : Time T → ℝ //
  (∀ t, ContinuousWithinAt x (Ici t) t) ∧
  ∀ t, ∃ a : ℝ, Tendsto x (𝓝[<] t) (𝓝 a)}

def J1 (x : ℕ → D T) (y : D T) : Prop :=
  ∃ l : ℕ → Time T ≃o Time T, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ t : Time T,
      |(l n t : ℝ) - (t : ℝ)| < ε ∧ |(x n).val (l n t) - y.val t| < ε

def WeakLimit (P : Option ℕ → Measure (D T)) : Prop :=
  ∀ f : D T → ℝ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
    (∀ x y, J1 x y → Tendsto (fun n => f (x n)) atTop (𝓝 (f y))) →
    Tendsto (fun n => ∫ x, f x ∂P (some n)) atTop (𝓝 (∫ x, f x ∂P none))

noncomputable def past (T : ℝ) : Filtration (Time T) (inferInstance : MeasurableSpace (D T)) :=
  Filtration.natural (fun t (x : D T) => x.val t)
    (fun t => ((measurable_pi_apply t).comp measurable_subtype_coe).stronglyMeasurable)

variable {Ω : Type} [m : MeasurableSpace Ω]

noncomputable def history (Y : Ω → D T) (h : Measurable Y) : Filtration (Time T) m where
  seq t := (past T t).comap Y
  mono' _ _ hst := MeasurableSpace.comap_mono ((past T).mono hst)
  le' t := (MeasurableSpace.comap_mono ((past T).le t)).trans h.comap_le

def evalOn (Y : Ω → D T) (M : Time T → D T → ℝ) : Time T → Ω → ℝ :=
  fun t ω => M t (Y ω)

/-- The same past event must work at both times. -/
def Tests (μ : Measure Ω) (F : Filtration (Time T) m) (Z : Time T → Ω → ℝ) : Prop :=
  ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
    (∫ ω in A, Z s ω ∂μ) = ∫ ω in A, Z t ω ∂μ

theorem main :
    ∀ (T : ℝ) (hT : 0 < T)
    (P : Option ℕ → Measure (D T)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Option ℕ → Ω → D T) (hY : ∀ i, Measurable (Y i))
    (law : ∀ i, μ.map (Y i) = P i)
    (rep : ∀ᵐ ω ∂μ, J1 (fun n => Y (some n) ω) (Y none ω))
    (M : Option ℕ → Time T → D T → ℝ)
    (adapt : ∀ i, StronglyAdapted (past T) (M i)),
    let H := fun i => history (Y i) (hY i)
    let Z := fun i => evalOn (Y i) (M i)
    let G := ⨆ i, H i
    WeakLimit P ∧
    (∀ i, Martingale (M i) (past T) (P i) ↔ Martingale (Z i) (H i) μ) ∧
    ((∀ i, Martingale (M i) (past T) (P i)) →
      ((∀ F : Filtration (Time T) m, G ≤ F →
        ((∀ i, Martingale (Z i) F μ) ↔ ∀ i, Tests μ F (Z i))) ∧
       ((∃ F : Filtration (Time T) m, G ≤ F ∧ ∀ i, Martingale (Z i) F μ) ↔
          ∀ i, Tests μ G (Z i)))) ∧
    ((∀ t, ∀ᵐ y ∂P none, ∀ x, J1 x y →
        Tendsto (fun n => M (some n) t (x n)) atTop (𝓝 (M none t y))) →
      (∀ t, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖Z (some n) t ω‖ ≤ b ω) →
      ∀ F : Filtration (Time T) m, H none ≤ F →
        (Martingale (Z none) F μ ↔
          ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
            Tendsto (fun n => (∫ ω in A, Z (some n) t ω ∂μ) -
              ∫ ω in A, Z (some n) s ω ∂μ) atTop (𝓝 0))) := by sorry

end OMA.S_mo_250833_c2
