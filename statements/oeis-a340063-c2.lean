-- corrects: oeis-a340063
import Mathlib

namespace OMA.S_oeis_a340063_c2

def digitSum (n : ℕ) := (Nat.digits 10 n).sum

/-- 严格大于 p 的最小素数。 -/
noncomputable def nextP (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1))

/-- q 是下一个应输出的素数，r 是输出前还须填入的十进制数位和。 -/
structure State where
  q : ℕ
  r : ℕ
  used : Finset ℕ

def start : State := ⟨2, 0, ∅⟩

noncomputable def step (s : State) (x : ℕ) : State :=
  if s.r = 0 then ⟨nextP s.q, nextP s.q - s.q, insert x s.used⟩
  else ⟨s.q, s.r - digitSum x, insert x s.used⟩

def Allowed (s : State) (x : ℕ) : Prop :=
  if s.r = 0 then x = s.q
  else 0 < x ∧ ¬ Nat.Prime x ∧ x ∉ s.used ∧ digitSum x ≤ s.r

noncomputable def before (a : ℕ → ℕ) : ℕ → State
  | 0 => start
  | n+1 => step (before a n) (a n)

/-- 自 2 起依序输出各素数，两个相邻素数间的数位和恰为其差。 -/
def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ p : ℕ, p.Prime → ∃ i, a i = p) ∧
  ∀ i, Allowed (before a i) (a i)

def IsA340063 (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b → ∀ i, (∀ j < i, a j = b j) → a i ≤ b i

theorem main :
    ∃ a : ℕ → ℕ, IsA340063 a ∧ Set.range a = Set.Ioi 0 := by sorry

end OMA.S_oeis_a340063_c2
