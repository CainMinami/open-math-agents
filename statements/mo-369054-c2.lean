-- corrects: mo-369054
import Mathlib

/-!
# Truncated Nakayama Coxeter matrices, MathOverflow 369054, Question 1

A finite arithmetic classification for each fixed r. Compute the first return
modulo 2 and modulo 3 by bounded searches. Their lcm is the only possible
finite period, so a single integral equality decides membership. Zero denotes
absence of a period. The finite maximum uses the same test for each width.
-/

namespace OMA.S_mo_369054_c2

def C (n r : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.val ≤ j.val ∧ j.val < i.val + r then 1 else 0

noncomputable def M (n r : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  -((C n r)⁻¹ * (C n r).transpose)

def modMatrix (n p : ℕ) := (Int.castRingHom (ZMod p)).mapMatrix (m := Fin n)

def firstReturn {G : Type} [Monoid G] [Fintype G] [DecidableEq G] (x : G) : ℕ :=
  let s := (Finset.Icc 1 (Fintype.card G)).filter fun k => x ^ k = 1
  if h : s.Nonempty then s.min' h else 0

noncomputable def candidate (n r : ℕ) : ℕ :=
  Nat.lcm (firstReturn (modMatrix n 2 (M n r))) (firstReturn (modMatrix n 3 (M n r)))

noncomputable def period (n r : ℕ) : ℕ :=
  if M n r ^ candidate n r = 1 then candidate n r else 0

noncomputable def maximumPeriod (n : ℕ) : ℕ :=
  (Finset.Icc 3 n).sup (period n)

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ r : ℕ, 3 ≤ r →
      ((∃ q : ℕ, 0 < q ∧ M n r ^ q = 1) ↔ 0 < period n r) ∧
      (∀ q : ℕ, M n r ^ q = 1 ↔ period n r ∣ q) ∧
      period n r ≤ maximumPeriod n) ∧
    (∃ r ∈ Finset.Icc 3 n, period n r = maximumPeriod n) ∧
    maximumPeriod n ≤ 6 ^ (n * n) := by sorry

end OMA.S_mo_369054_c2
