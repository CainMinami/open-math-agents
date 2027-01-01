-- corrects: mo-272981
import Mathlib

/-!
For arbitrary real or complex A, let D be the diagonal matrix of row factors.
The series below gives the correction to exp(A) after row scaling. Each
summand contains D - 1, so unchanged rows contribute zero at that factor.
No commutation or invertibility is required.

https://mathoverflow.net/questions/272981
-/

namespace OMA.S_mo_272981_c2

theorem main : ∀ (𝕂 : Type) [RCLike 𝕂] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) 𝕂) (r : Fin n → 𝕂),
    let D := Matrix.diagonal r
    let B := D * A
    HasSum (fun m : ℕ => (m.factorial : 𝕂)⁻¹ •
      ∑ k ∈ Finset.range m, B ^ k * (D - 1) * A ^ (m - k))
      (NormedSpace.exp B - NormedSpace.exp A) := by sorry

end OMA.S_mo_272981_c2
