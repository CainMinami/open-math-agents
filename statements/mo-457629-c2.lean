-- corrects: mo-457629
import Mathlib

namespace OMA.S_mo_457629_c2
open scoped Sym2

abbrev Vertex (m : ℕ) := Fin (2 * m + 1)
abbrev Edge (m : ℕ) := Sym2 (Vertex m)
abbrev Graph (m : ℕ) := Multiset (Edge m)

def Simple {m : ℕ} (G : Graph m) : Prop :=
  G.Nodup ∧ ∀ e ∈ G, ¬e.IsDiag

def Distinct {m : ℕ} (x a b c : Vertex m) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c

def DeltaY {m : ℕ} (G H : Graph m) : Prop :=
  ∃ (x a b c : Vertex m) (r : Graph m), Distinct x a b c ∧
    (∀ e ∈ r, x ∉ e) ∧
    G = s(a,b) ::ₘ s(b,c) ::ₘ s(c,a) ::ₘ r ∧
    H = s(x,a) ::ₘ s(x,b) ::ₘ s(x,c) ::ₘ r

def Move {m : ℕ} (G H : Graph m) : Prop := DeltaY G H ∨ DeltaY H G

/-!
For m edges, 2m+1 labels suffice even when a fresh centre is needed.
Initially isolated vertices can be put aside since neither exchange uses them.
The test is a finite constraint problem on transition tables. All constraints
except the final evaluation depend only on m. No family or move graph is
constructed. The bound allows one state per edge subset and a sink.
-/
abbrev State (m : ℕ) := Fin (2 ^ Fintype.card (Edge m) + 1)
abbrev Table (m : ℕ) := Edge m → State m → State m

def Comm {m : ℕ} (T : Table m) : Prop :=
  ∀ e f q, T e (T f q) = T f (T e q)

def run {m : ℕ} (T : Table m) (h : Comm T) (i : State m) (G : Graph m) : State m :=
  letI : LeftCommutative T := ⟨h⟩
  Multiset.foldr T i G

/-- B x is a set of states closed under edges missing x. On these states
the two three-letter words must have identical acceptance bits. -/
def Laws {m : ℕ} (T : Table m) (i z : State m) (A : State m → Bool)
    (B : Vertex m → State m → Bool) : Prop :=
  A z = false ∧
  (∀ e, T e z = z) ∧
  (∀ e q, T e (T e q) = z) ∧
  (∀ e : Edge m, e.IsDiag → ∀ q, T e q = z) ∧
  (∀ x, B x i = true) ∧
  (∀ x e q, x ∉ e → B x q = true → B x (T e q) = true) ∧
  (∀ x a b c q, Distinct x a b c → B x q = true →
    A (T s(a,b) (T s(b,c) (T s(c,a) q))) =
    A (T s(x,a) (T s(x,b) (T s(x,c) q))))

instance {m : ℕ} (T : Table m) : Decidable (Comm T) := by
  unfold Comm
  infer_instance

instance {m : ℕ} (T : Table m) (i z : State m) (A : State m → Bool)
    (B : Vertex m → State m → Bool) : Decidable (Laws T i z A B) := by
  unfold Laws Distinct
  infer_instance

def Certificate {m : ℕ} (G : Graph m) : Prop :=
  ∃ (T : Table m) (i z : State m) (A : State m → Bool) (B : Vertex m → State m → Bool),
    Laws T i z A B ∧ (if h : Comm T then A (run T h i G) = true else False)


def passes {m : ℕ} (G : Graph m) : Bool := by
  refine @decide (Certificate G) ?_
  unfold Certificate
  refine @Fintype.decidableExistsFintype _ _ (fun T => ?_) inferInstance
  refine @Fintype.decidableExistsFintype _ _ (fun i => ?_) inferInstance
  refine @Fintype.decidableExistsFintype _ _ (fun z => ?_) inferInstance
  refine @Fintype.decidableExistsFintype _ _ (fun A => ?_) inferInstance
  refine @Fintype.decidableExistsFintype _ _ (fun B => ?_) inferInstance
  infer_instance

theorem main : ∀ (m : ℕ) (G : Graph m), G.card = m → Simple G →
    (passes G = true ↔ ∀ H, Relation.ReflTransGen Move G H → Simple H) := by
  sorry

end OMA.S_mo_457629_c2
