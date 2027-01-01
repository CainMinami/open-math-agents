-- corrects: mo-282404
import Mathlib

/-!
MathOverflow 282404. Index the n = m^t coordinates by multi-indices.
T is a rational linear functional's level set (an affine hyperplane
when the functional is nonzero). U is the inverse image of the integral
pure tensors under the row pairing map. The empty product is one.
-/
namespace OMA.S_mo_282404_c2

abbrev Idx (m t : ℕ) := Fin t → Fin m

variable {m t : ℕ}

def pairing (V : Matrix (Idx m t) (Idx m t) ℤ) (v : Idx m t → ℚ) :=
  (V.map (Int.castRingHom ℚ)).mulVec v

def T (V : Matrix (Idx m t) (Idx m t) ℤ) (w : Idx m t → ℤ) (a : ℤ) :=
  {v | pairing V v ⬝ᵥ (fun i => (w i : ℚ)) = (a : ℚ)}

def pureCoord (u : Fin t → Fin m → ℤ) (i : Idx m t) : ℤ :=
  ∏ j, u j (i j)

def U (V : Matrix (Idx m t) (Idx m t) ℤ) :=
  {v | ∃ u : Fin t → Fin m → ℤ, pairing V v = fun i => (pureCoord u i : ℚ)}

theorem main : ∀ (m t : ℕ) (a : ℤ) (V : Matrix (Idx m t) (Idx m t) ℤ)
    (w : Idx m t → ℤ), LinearIndependent ℤ V.row →
    (∀ i j, (V i - V j) ⬝ᵥ w = 0) →
    ((T V w a ∩ U V).Nonempty ↔
      (if t = 0 then (∑ i, w i) = a else Finset.univ.gcd w ∣ a)) := by sorry

end OMA.S_mo_282404_c2
