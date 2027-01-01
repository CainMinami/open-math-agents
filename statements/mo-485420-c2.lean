-- corrects: mo-485420
import Mathlib

/-!
Matrix coefficient orthogonality over the ground field (MO 485420).
Use arbitrary K-coordinates on W, in particular those obtained by expanding
a D-realization in blocks. Inverse entries avoid any choice of involution.
The duality pairing on D = End_G(W) is the trace on W of the product.
-/
namespace OMA.S_mo_485420_c2
open Matrix
variable {G K n : Type} [Group G] [Fintype G] [Field K] [Fintype n] [DecidableEq n]

def D (T : G →* Matrix n n K) : Subalgebra K (Matrix n n K) :=
  Subalgebra.centralizer K (Set.range T)

noncomputable def correlation (T : G →* Matrix n n K) (j l : n) : Matrix n n K :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, T g * single j l 1 * T g⁻¹

theorem main : ∀ (T : G →* Matrix n n K) [Nonempty n] (hc : (Fintype.card G : K) ≠ 0)
    (irr : ∀ U : Submodule K (n → K),
      (∀ g (v : n → K), v ∈ U → (T g).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤),
    (∀ b : Module.Basis (Fin (Module.finrank K (D T))) K (D T),
      ∃ c : Fin (Module.finrank K (D T)) → D T,
        (∀ a r, ((b r).val * (c a).val).trace = if r = a then 1 else 0) ∧
        ∀ i j k l : n,
          (∑ g : G, T g i j * T g⁻¹ l k) / (Fintype.card G : K) =
            ∑ a, (b a).val i k * (c a).val l j) ∧
    ∀ j l : n, (correlation T j l = 0 ∧ ∀ B : D T, B.val l j = 0) ∨
      (correlation T j l).rank = Module.finrank K (n → K) := by sorry
end OMA.S_mo_485420_c2
