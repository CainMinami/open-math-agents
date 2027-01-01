-- corrects: mo-194133
import Mathlib

/-!
Is it possible that all ultrafilters are determined by the meet-semilattice of sub-ultrapowers?,
https://mathoverflow.net/questions/194133
Credit: @pankajarm
This is a partial answer: it proves in ZFC the easy half of the asked equivalence and the obstruction to the other half.
(1) Isomorphic filters (in particular Rudin-Keisler equivalent ultrafilters) have isomorphic meet-semilattices `P_Z`.
(2) For a nonprincipal ultrafilter `U`, `P_U` has exactly two elements if and only if `U` is selective.
(3) Any two nonprincipal selective ultrafilters have isomorphic `P_U`, so a model with a positive answer to the first
question has at most one nonprincipal selective ultrafilter up to isomorphism.
Whether such a model of ZFC exists is not covered. The remark on selective ultrafilters is from the question itself.
A partition is modelled by its equivalence relation (`Setoid X`), whose set of blocks is `P.classes`; `⊓` is the meet.
-/

namespace OMA.S_mo_194133_c2

/-- The trace `{S ∩ R | R ∈ P} \ {∅}` of a partition `P` on a set `S`. -/
def trace {X : Type} (S : Set X) (P : Setoid X) : Set (Set X) :=
  {A | ∃ R ∈ P.classes, A = S ∩ R} \ {∅}

/-- `P ≃_Z Q`: the partitions have the same trace on some member of the filter `Z`. -/
def PartEq {X : Type} (Z : Filter X) (P Q : Setoid X) : Prop :=
  ∃ S ∈ Z, trace S P = trace S Q

/-- The underlying set of `P_Z`, the partitions of `X` modulo `≃_Z`. -/
def PZ {X : Type} (Z : Filter X) : Type := Quot (PartEq Z)

/-- `P_Z` and `P_W` are isomorphic as meet-semilattices: some bijection carries the class of `P ⊓ Q` to the
class of `P' ⊓ Q'` whenever it carries the classes of `P`, `Q` to those of `P'`, `Q'`. -/
def PIso {X Y : Type} (Z : Filter X) (W : Filter Y) : Prop :=
  ∃ e : PZ Z ≃ PZ W, ∀ (P Q : Setoid X) (P' Q' : Setoid Y),
    e (Quot.mk _ P) = Quot.mk _ P' → e (Quot.mk _ Q) = Quot.mk _ Q' →
      e (Quot.mk _ (P ⊓ Q)) = Quot.mk _ (P' ⊓ Q')

/-- Isomorphism of filters: a map, injective on some member of `Z`, whose image filter is `W`.
For ultrafilters this is Rudin-Keisler equivalence. -/
def FIso {X Y : Type} (Z : Filter X) (W : Filter Y) : Prop :=
  ∃ f : X → Y, Filter.map f Z = W ∧ ∃ S ∈ Z, Set.InjOn f S

/-- No singleton belongs to `U`. -/
def Nonprincipal {X : Type} (U : Ultrafilter X) : Prop := ∀ x : X, {x} ∉ U

/-- `U` is selective: every partition has either a block in `U` or a selector in `U`, that is, a member of `U`
which meets each block in at most one point. -/
def Selective {X : Type} (U : Ultrafilter X) : Prop :=
  ∀ P : Setoid X, (∃ R ∈ P.classes, R ∈ U) ∨
    ∃ S ∈ U, ∀ R ∈ P.classes, (S ∩ R).Subsingleton

theorem main :
    (∀ (X Y : Type) (Z : Filter X) (W : Filter Y), FIso Z W → PIso Z W) ∧
    (∀ (X : Type) (U : Ultrafilter X), Nonprincipal U →
      (Nat.card (PZ (U : Filter X)) = 2 ↔ Selective U)) ∧
    (∀ (X Y : Type) (U : Ultrafilter X) (V : Ultrafilter Y), Nonprincipal U → Nonprincipal V →
      Selective U → Selective V → PIso (U : Filter X) (V : Filter Y)) := by sorry

end OMA.S_mo_194133_c2
