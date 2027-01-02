-- corrects: mo-487375
import Mathlib

/-!
Integral Schur-Weyl duality: the symmetric group algebra acts faithfully on `V^{⊗ r}` exactly when `r ≤ n`
Source: https://mathoverflow.net/questions/487375
Credit: @pankajarm

`K` is any commutative ring and `V = Kⁿ` (`Fin n → K`). `V^{⊗ r}` is `PiTensorProduct` over
`Fin r`, and `σ ∈ S_r` acts by place permutation, `PiTensorProduct.reindex`. An element of the
group algebra `K S_r` is a coefficient family `c : S_r → K`, acting by `x ↦ ∑ σ, c σ • σ · x`.
`main` proves:
* if `r ≤ n`, an element of `K S_r` that acts as zero on `V^{⊗ r}` is zero, so the map
  `φ : K S_r → End_K(V^{⊗ r})` of the question is injective over every commutative ring (evaluate on
  the tensor `e₁ ⊗ ⋯ ⊗ e_r` of distinct basis vectors, whose permutations are distinct basis
  tensors);
* if `n < r` and `K` is nontrivial, the nonzero antisymmetrizer `∑ σ, sign σ • σ` acts as zero, so
  the bound `r ≤ n` is sharp.
This is a partial answer: together with Doty's theorem `Im φ = End_{GL(V)}(V^{⊗ r})` it gives
`K S_r ≅ End_{GL(V)}(V^{⊗ r})` for `n ≥ r`, but Doty's theorem itself, the image of `ψ`, and the
comparison of Weyl and cell filtrations are not covered. The earlier statement records that the
two actions commute, which the question takes as given; the question asks about the images and
kernels of `φ` and `ψ`.
-/

namespace OMA.S_mo_487375_c2

/-- The action of `c ∈ K S_r` on `(Kⁿ)^{⊗ r}` by place permutations. -/
noncomputable def act (K : Type) [CommRing K] (n r : ℕ) (c : Equiv.Perm (Fin r) → K)
    (x : PiTensorProduct K (fun _ : Fin r => Fin n → K)) :
    PiTensorProduct K (fun _ : Fin r => Fin n → K) :=
  ∑ σ : Equiv.Perm (Fin r), c σ • PiTensorProduct.reindex K (fun _ : Fin r => Fin n → K) σ x

theorem main : ∀ (K : Type) [CommRing K] (n r : ℕ),
    (r ≤ n → ∀ c : Equiv.Perm (Fin r) → K, (∀ x, act K n r c x = 0) → c = 0) ∧
    (n < r → Nontrivial K →
      (fun σ : Equiv.Perm (Fin r) => ((Equiv.Perm.sign σ : ℤ) : K)) ≠ 0 ∧
      ∀ x, act K n r (fun σ => ((Equiv.Perm.sign σ : ℤ) : K)) x = 0) := by
  sorry

end OMA.S_mo_487375_c2
