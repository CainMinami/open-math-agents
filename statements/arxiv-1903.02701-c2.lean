-- corrects: arxiv-1903.02701
import Mathlib

/-!
# Kähler-Einstein metric on flag manifolds `SU(r * m) / S(U(m)^r)`

Source: https://arxiv.org/abs/1903.02701
Lei Ni and Fangyang Zheng, *Kähler manifolds and cross quadratic bisectional curvature*,
Section 4 (Kähler C-spaces), generalizing the `M^{12} = (A_5, Φ)` example
`SU(6) / S(U(2) × U(2) × U(2))` (`r = 3, m = 2`).
Credit: @pankajarm, @yhay81

The parent statement `arxiv-1903.02701` only verified the single finite `Fin 6` table
(`r = 3, m = 2`) by `decide +kernel`. This corrected edition states the general
Kähler-Einstein root-sum identity for all equal-block type-`A` C-spaces
`SU(r * m) / S(U(m)^r)` (`r, m : ℕ`, `1 ≤ m`), where
`Δ^+_Φ = { α_{kl} | 0 ≤ k, l < r * m, k / m < l / m }` and
`B(H_{ij}, H_{kl}) = δ_{ik} + δ_{jl} - δ_{il} - δ_{jk}`:
1. `|Δ^+_Φ| = m^2 * (r * (r - 1) / 2)`;
2. for every `α_{kl} ∈ Δ^+_Φ`, the Einstein sum `∑_{β ∈ Δ^+_Φ} B(α_{kl}, β)` equals
   `2 * g_{kl}` where `g_{kl} = (l / m - k / m) * m`;
3. `g_{kl}` is the invariant Kähler metric with `c_j = m` for `1 ≤ j < r`, i.e.
   `g_{kl} = m * ∑_{j = 1}^{r - 1} n_j(α_{kl})`, where `n_j(α_{kl}) = 1` iff `k < j * m ≤ l`.

Not covered: the curvature estimates (`CQB > 0` and `^d CQB > 0`) of Theorem 1.8 and the
general unequal-block case.
-/

namespace OMA.S_arxiv_1903_02701_c2

/-- `α_{kl}` (0-indexed) lies in `Δ^+_Φ` for `r` equal blocks of size `m`. -/
def inPhi (r m : ℕ) (k l : Fin (r * m)) : Prop :=
  k.val / m < l.val / m

instance (r m : ℕ) (k l : Fin (r * m)) : Decidable (inPhi r m k l) :=
  inferInstanceAs (Decidable (k.val / m < l.val / m))

/-- Killing form on the coroots: `B(H_{ij}, H_{kl})`. -/
def killing {n : ℕ} (i j k l : Fin n) : ℤ :=
  (if i = k then 1 else 0) + (if j = l then 1 else 0) -
    (if i = l then 1 else 0) - (if j = k then 1 else 0)

/-- The Einstein sum `∑_{β ∈ Δ^+_Φ} B(α_{kl}, β)`. -/
def einsteinSum (r m : ℕ) (k l : Fin (r * m)) : ℤ :=
  ∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then killing k l a b else 0

/-- The Kähler-Einstein metric component `g_{kl} = (l / m - k / m) * m`. -/
def gTable (r m : ℕ) (k l : Fin (r * m)) : ℤ :=
  (((l.val / m - k.val / m) * m : ℕ) : ℤ)

theorem main :
    ∀ r m : ℕ, 1 ≤ m →
      ((Finset.univ : Finset (Fin (r * m) × Fin (r * m))).filter
          (fun p => inPhi r m p.1 p.2)).card = m ^ 2 * (r * (r - 1) / 2) ∧
      (∀ k l : Fin (r * m), inPhi r m k l → einsteinSum r m k l = 2 * gTable r m k l) ∧
      (∀ k l : Fin (r * m), inPhi r m k l →
        gTable r m k l = (m : ℤ) *
          ∑ j ∈ Finset.Ico 1 r, (if k.val < j * m ∧ j * m ≤ l.val then (1 : ℤ) else 0)) := by
  sorry

end OMA.S_arxiv_1903_02701_c2
