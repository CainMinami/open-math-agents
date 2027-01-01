-- corrects: mo-243062
import Mathlib

/-!
Random walks in random environments on a countable graph, with fixed start.
The canonical environment is a sample of the joint law of the vertex-indexed
random probability measures. An enumeration of the vertices gives a sequence.
No independence between vertices is required. The transition identity is
stated without division for every measurable past event ending at v.
https://mathoverflow.net/questions/243062
-/
namespace OMA.S_mo_243062_c2
open MeasureTheory ProbabilityTheory

abbrev Environment {V : Type} [MeasurableSpace V] (E : V → V → Prop) :=
  (v : V) → ProbabilityMeasure {k : V // E v k}

noncomputable def transition {V : Type} [MeasurableSpace V] {E : V → V → Prop}
    (ω : Environment E) (v : V) : Measure V :=
  (ω v : Measure {k : V // E v k}).map Subtype.val

def past {V : Type} (n : ℕ) (x : ℕ → V) : Fin (n + 1) → V := fun i => x i

theorem main : ∀ (V : Type) [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    (E : V → V → Prop) (start : V)
    (P : Measure (Environment E)) [IsProbabilityMeasure P],
    (∀ v : V, Measurable (fun ω : Environment E => ω v)) ∧
    (∀ ω : Environment E, ∀ v B, MeasurableSet B →
      transition ω v B = (ω v : Measure {k : V // E v k}) {j | j.val ∈ B}) ∧
    (∀ n : ℕ, Measurable (fun x : ℕ → V => x n)) ∧
    (∀ n : ℕ, Measurable (fun z : Environment E × (ℕ → V) => z.2 n)) ∧
    ∃ Q : Kernel (Environment E) (ℕ → V), IsMarkovKernel Q ∧
      (∀ ω, Q ω {x | x 0 = start} = 1) ∧
      (∀ ω n v (C : Set (Fin (n + 1) → V)) B, MeasurableSet C → MeasurableSet B →
        (∀ y ∈ C, y (Fin.last n) = v) →
        Q ω (past n ⁻¹' C ∩ {x | x (n + 1) ∈ B}) =
          Q ω (past n ⁻¹' C) * transition ω v B) ∧
      (∀ A, MeasurableSet A →
        (P.compProd Q).map Prod.snd A = ∫⁻ ω, Q ω A ∂P) ∧
      (∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
          (Y : S → Environment E),
        (Measurable Y ↔ ∀ v, Measurable (fun s => Y s v)) ∧
        ((∀ v, Measurable (fun s => Y s v)) → μ.map Y = P →
          (∀ v, μ.map (fun s => Y s v) = P.map (fun ω => ω v)) ∧
          ∀ A, MeasurableSet A →
            (P.compProd Q).map Prod.snd A = ∫⁻ s, Q (Y s) A ∂μ)) := by sorry

end OMA.S_mo_243062_c2
