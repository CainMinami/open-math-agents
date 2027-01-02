-- corrects: mo-32329
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Logic.ExistsUnique

/-!
Fixed modular counting in MSO and WS1S, https://mathoverflow.net/questions/32329
Credit: @pankajarm
The earlier statement handles the parity example already given in the post. We extend
Michaël's alternating partition to every positive fixed modulus and every residue.
The certificate uses finitely many unary subsets of X, the order on X and a fixed
successor table on colors. Thus the same test works whether positions beyond a word
are present or absent. This partial answer omits formal syntax and a classification
of all additional relations preserving expressive equivalence.
-/

namespace OMA.S_mo_32329_c2

def color {m : ℕ} (hm : 0 < m) (n : ℕ) : Fin m := ⟨n % m, Nat.mod_lt n hm⟩

def Cyclic {m : ℕ} (hm : 0 < m) (S : Finset ℕ) (C : Fin m → Finset ℕ) : Prop :=
  (∀ i, C i ⊆ S) ∧ (∀ x ∈ S, ∃! i, x ∈ C i) ∧
  (∀ x ∈ S, (∀ y ∈ S, x ≤ y) → x ∈ C (color hm 1)) ∧
  ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → y ≤ z) →
    ∀ i : Fin m, x ∈ C i → y ∈ C (color hm (i.val + 1))

theorem main : ∀ (m : ℕ) (hm : 0 < m) (r : Fin m) (S : Finset ℕ),
    S.card % m = r.val ↔ ∃ C : Fin m → Finset ℕ, Cyclic hm S C ∧
      ((S = ∅ ∧ r.val = 0) ∨ ∃ x ∈ S, (∀ y ∈ S, y ≤ x) ∧ x ∈ C r) := by sorry

end OMA.S_mo_32329_c2
