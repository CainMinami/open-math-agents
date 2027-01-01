-- corrects: mo-23916
import Mathlib

/-!
MathOverflow 23916, https://mathoverflow.net/questions/23916

Use the positive magnitude of a nonzero modulus. For signed integer exponents we
use modular inversion for negative powers (requiring a unit). The inner power
must be integral, so a negative top exponent requires a middle base of ±1.
The generic binary powering routine reduces after every multiplication.
A candidate period (e.g. m-1 for a prime) is checked before bounded search.
-/
namespace OMA.S_mo_23916_c2

def binary {α : Type} (one : α) (mul : α → α → α) (x : α) (n : ℕ) : α :=
  if h : n = 0 then one else
    let y := binary one mul x (n / 2)
    if n % 2 = 0 then mul y y else mul (mul y y) x
termination_by n
decreasing_by omega

def fast {m : ℕ} (a : ZMod m) (n : ℕ) := binary 1 (· * ·) a n

def period (m : ℕ) [NeZero m] (a : ZMod m) (hint : ℕ) : ℕ :=
  let t := fast a m
  if 0 < hint ∧ hint ≤ m ∧ t * fast a hint = t then hint else
    ((Finset.Icc 1 m).filter fun d => t * fast a d = t).sup id

def smallExp (m d b c : ℕ) : ℕ :=
  let s := binary (min m 1) (fun u v => min m (u * v)) (min m b) c
  if s < m then s else
    m + (fast (b : ZMod d) c - (m : ZMod d)).val

def base (m : ℕ) (a b c : ℤ) : ZMod m :=
  if b < 0 ∧ Odd c.natAbs then (a : ZMod m)⁻¹ else (a : ZMod m)

def reduced (m : ℕ) [NeZero m] (a b c : ℤ) (hint : ℕ) : ℕ :=
  smallExp m (period m (base m a b c) hint) b.natAbs c.natAbs

def tower (m : ℕ) [NeZero m] (a b c : ℤ) (hint : ℕ) : ℕ :=
  (fast (base m a b c) (reduced m a b c hint)).val

theorem main : ∀ (m : ℕ) [NeZero m] (a b c : ℤ) (hint : ℕ),
    (c < 0 → b.natAbs = 1) →
    (b ^ c.natAbs < 0 → IsUnit (a : ZMod m)) →
    let e := b ^ c.natAbs
    let r := tower m a b c hint
    (b : ℚ) ^ c = (e : ℚ) ∧ reduced m a b c hint < 2*m ∧ r < m ∧
      (if e < 0 then (r : ZMod m) * (a : ZMod m)^e.natAbs = 1
       else (r : ZMod m) = (a : ZMod m)^e.natAbs) := by sorry

end OMA.S_mo_23916_c2
