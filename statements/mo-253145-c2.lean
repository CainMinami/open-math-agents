-- corrects: mo-253145
import Mathlib

/-!
Exact enumeration for every labeled size, following the three-layer idea at
https://mathoverflow.net/questions/253145. Each diagram retains just the
edges participating in two-step paths. Its layers are intrinsic. Each
bottom-to-top pair without a two-step path contributes an independent bit.
-/

namespace OMA.S_mo_253145_c2
open scoped Classical

abbrev Reln (n : ℕ) := Fin n → Fin n → Prop
variable {n : ℕ}

def Covered (r : Reln n) : Prop :=
  ∀ x, ∃ a b c, r a b ∧ r b c ∧ (x = a ∨ x = b ∨ x = c)

def Short (r : Reln n) : Prop :=
  ∀ a b c d, r a b → r b c → r c d → False

def Valid (r : Reln n) : Prop :=
  (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ Covered r ∧ Short r

def InteriorEdge (r : Reln n) (x y : Fin n) : Prop :=
  (∃ a, r a x) ∨ (∃ b, r y b)

def Diagram (e : Reln n) : Prop :=
  Covered e ∧ Short e ∧ ∀ x y, e x y → InteriorEdge e x y

def Via (e : Reln n) (x y : Fin n) : Prop :=
  ∃ b, e x b ∧ e b y

def FreePair (e : Reln n) (p : Fin n × Fin n) : Prop :=
  ¬ InteriorEdge e p.1 p.2 ∧ ¬ Via e p.1 p.2

theorem main : ∀ n : ℕ, Fintype.card {r : Reln n // Valid r} =
    ∑ e : {e : Reln n // Diagram e}, 2 ^ Fintype.card {p // FreePair e.val p} := by sorry

end OMA.S_mo_253145_c2
