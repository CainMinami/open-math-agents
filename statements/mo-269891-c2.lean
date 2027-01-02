-- corrects: mo-269891
import Mathlib

/-!
https://mathoverflow.net/questions/269891

A finite closed formula using ternary words of length n+i. Each letter
chooses the leading, middle or constant term in a shifted trinomial.
Repeated exponents give zero. Otherwise the quotient of difference
products supplies the sign of the ordering of the chosen exponents.
-/

namespace OMA.S_mo_269891_c2

open Polynomial

def pick (d e b : ℕ) (t : Fin 3) : ℕ :=
  b + (if t = 0 then d else if t = 1 then e else 0)

def exponent (n s i j : ℕ) (k : Fin (n + i)) (t : Fin 3) : ℕ :=
  k.addCases (fun a => pick i j a.val t) (fun a => pick n s a.val t)

def weight (t : Fin 3) : ℤ := if t = 0 then 1 else -1

noncomputable def differences {N : ℕ} (v : Fin N → ℕ) : ℂ :=
  ∏ a, ∏ b ∈ Finset.Ioi a, ((v b : ℂ) - (v a : ℂ))

theorem main : ∀ (n s i j : ℕ) (_hs : s < n) (_hj : j < i),
    let f : ℂ[X] := X ^ n - X ^ s - 1
    let g : ℂ[X] := X ^ i - X ^ j - 1
    f.resultant g n i =
      (∑ w : Fin (n + i) → Fin 3,
        (∏ k, (weight (w k) : ℂ)) * differences (fun k => exponent n s i j k (w k))) /
      differences (fun k : Fin (n + i) => k.val) := by sorry

end OMA.S_mo_269891_c2
