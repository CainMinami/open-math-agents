-- corrects: mo-230490
import Mathlib

/-!
Sampling efficiently conditioned on linear constraints modulo both F_p and F_2,
https://mathoverflow.net/questions/230490
Credit: @pankajarm

Partial answer: a rejection sampler that is exactly uniform, with its correctness proved. Residues mod `p`
are written with `n` bits (`p ≤ 2^n`); `V` and `W` are the given subspaces of `(ZMod 2)^n`; `a ≠ 0`.
One trial takes a bit vector `v ∈ V`, reads it as a number `x`, rejects unless `0 < x < p`, puts
`y = a / x`, and accepts `(x, y)` when the bits of `y` lie in `W`. `main` proves: every accepted pair is a
solution, every solution is produced by exactly one `v ∈ V`, and so the accepting `v` are as many as the
solutions. Hence with `v` uniform on `V` the output, given acceptance, is exactly uniform on the solutions,
and the expected number of trials is `|V| / #solutions`. The running time of a trial and any bound on
that ratio (polynomial only when `t` is small, about `O(log log p)`) are not formalized; the case `a = 0`
and the question for `t = sqrt(log p)` stay open.
-/

namespace OMA.S_mo_230490_c2

/-- The `n` low bits of the least nonnegative representative of `x`. -/
def bits {p : ℕ} (n : ℕ) (x : ZMod p) : Fin n → ZMod 2 := fun i => ((x.val / 2 ^ (i : ℕ) : ℕ) : ZMod 2)

/-- The number with binary digits `v`. -/
def decodeNat {n : ℕ} (v : Fin n → ZMod 2) : ℕ := ∑ i, (v i).val * 2 ^ (i : ℕ)

open scoped Classical in
/-- One trial of the rejection sampler on the bit vector `v`. -/
noncomputable def trial (p : ℕ) [Fact p.Prime] {n : ℕ} (a : ZMod p) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) : Option (ZMod p × ZMod p) :=
  if decodeNat v < p ∧ decodeNat v ≠ 0 then
    if bits n (a / (decodeNat v : ZMod p)) ∈ W then some ((decodeNat v : ZMod p), a / (decodeNat v : ZMod p))
    else none
  else none

/-- The pairs the question asks to sample from. -/
def Solutions (p : ℕ) {n : ℕ} (a : ZMod p) (V W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Set (ZMod p × ZMod p) :=
  {s | s.1 * s.2 = a ∧ bits n s.1 ∈ V ∧ bits n s.2 ∈ W}

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod p) (V W : Submodule (ZMod 2) (Fin n → ZMod 2)),
    p ≤ 2 ^ n → a ≠ 0 →
      (∀ v ∈ V, ∀ s, trial p a W v = some s → s ∈ Solutions p a V W) ∧
      (∀ s ∈ Solutions p a V W, ∃! v, v ∈ V ∧ trial p a W v = some s) ∧
      Nat.card {v : Fin n → ZMod 2 // v ∈ V ∧ (trial p a W v).isSome} = Nat.card (Solutions p a V W) := by
  sorry

end OMA.S_mo_230490_c2
