-- corrects: opg-turan-number-of-a-finite-family
import Mathlib
/-! Erdős–Simonovits 紧致性猜想（Erdős 180）。每个禁图都含环，排除森林退化情形。
定义改编自 OpenAI, ten-proofs/CompactnessAndDegeneracy.lean (Apache-2.0)，许可证附于证明文件。 -/
namespace OMA.S_opg_turan_number_of_a_finite_family_c2

noncomputable section Foundations

open Filter Finset SimpleGraph
open scoped Topology

structure FiniteGraph where
  order : ℕ
  graph : SimpleGraph (Fin order)

def FamilyFree (family : Finset FiniteGraph) {n : ℕ}
    (host : SimpleGraph (Fin n)) : Prop :=
  ∀ forbidden ∈ family, forbidden.graph.Free host

noncomputable def familyExtremal (family : Finset FiniteGraph)
    (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (FamilyFree family)).sup
    (fun host : SimpleGraph (Fin n) => host.edgeFinset.card)

def IsCyclicFamily (family : Finset FiniteGraph) : Prop :=
  ∀ forbidden ∈ family, ¬ forbidden.graph.IsAcyclic

def IsCompactFamily (family : Finset FiniteGraph) : Prop :=
  ∃ forbidden ∈ family, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop,
      (SimpleGraph.extremalNumber n forbidden.graph : ℝ) ≤
        C * (familyExtremal family n : ℝ)

def CompactnessConjectureStatement : Prop :=
  ∀ family : Finset FiniteGraph,
    family.Nonempty → IsCyclicFamily family → IsCompactFamily family
end Foundations

theorem main : CompactnessConjectureStatement := by sorry
end OMA.S_opg_turan_number_of_a_finite_family_c2
