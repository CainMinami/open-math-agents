-- corrects: mo-452562
import Mathlib

/-!
How much stronger than Löwenheim–Skolem is internal dLS?, https://mathoverflow.net/questions/452562
Credit: @pankajarm
Background result: the necessary condition behind the comment by ckpxgfnksd-max on the site. Model classes are
predicates on structures. If the class K of Σ-structures has an internal witness (the Σ-reducts along φ : Σ →ᴸ Π of a
hereditary class H of Π-structures, i.e. the model class of a ↓-sentence ψ), then every A ∈ K has, for every κ with
ℵ₀ ≤ κ, |Π| ≤ κ ≤ |A|, a substructure of size exactly κ lying in K. It does not give a natural logic that has dLS but
is not internally-dLS (the comment's L_{ω₁,ω₁} example is not covered), nor a theorem that the two properties coincide.
-/

namespace OMA.S_mo_452562_c2

open FirstOrder Language Cardinal

/-- A class of `L`-structures: a predicate on structures carried by types in `Type`. -/
def StructClass (L : FirstOrder.Language.{0, 0}) : Type 1 := ∀ (M : Type), L.Structure M → Prop

/-- The class is closed under substructures (the model class of a ↓-sentence). -/
def Hereditary {L : FirstOrder.Language.{0, 0}} (H : StructClass L) : Prop :=
  ∀ (M : Type) [L.Structure M] (S : L.Substructure M), H M ‹_› → H S inferInstance

/-- `K` is the class of `φ`-reducts of members of `H`: `A ∈ K` iff some expansion of `A` along `φ` lies in `H`. -/
def IsReductClass {Sig Pi : FirstOrder.Language.{0, 0}} (φ : Sig →ᴸ Pi) (K : StructClass Sig) (H : StructClass Pi) : Prop :=
  ∀ (A : Type) [Sig.Structure A],
    K A ‹_› ↔ ∃ inst : Pi.Structure A, (letI := inst; φ.IsExpansionOn A) ∧ H A inst

theorem main : ∀ (Sig Pi : FirstOrder.Language.{0, 0}) (φ : Sig →ᴸ Pi) (K : StructClass Sig) (H : StructClass Pi),
    Hereditary H → IsReductClass φ K H →
    ∀ (A : Type) [Sig.Structure A], K A ‹_› →
    ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → Pi.card ≤ κ → κ ≤ #A →
    ∃ S : Sig.Substructure A, #S = κ ∧ K S inferInstance := by sorry

end OMA.S_mo_452562_c2
