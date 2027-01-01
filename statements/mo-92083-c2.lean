-- corrects: mo-92083
import Mathlib
namespace OMA.S_mo_92083_c2

def interleave (n : ℕ) : Fin ((n+1)/2) ⊕ Fin (n/2) ≃ Fin n where
  toFun
    | .inl i => ⟨2*i.val, by omega⟩
    | .inr i => ⟨2*i.val+1, by omega⟩
  invFun i := if h : i.val % 2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩
  left_inv i := by
    rcases i with i|i
    · simp
    · simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.one_mod, Nat.one_ne_zero, ↓reduceDIte, Sum.inr.injEq]
      congr 1; omega
  right_inv i := by
    by_cases h : i.val % 2 = 0 <;> simp only [h, ↓reduceDIte] <;> apply Fin.ext <;> dsimp <;> omega

def indices : (n : ℕ) → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | n+2 =>
    let a := (n+2+1)/2
    let b := (n+2)/2
    let split : Fin (n+2) ≃ (Fin a ⊕ Fin b) :=
      (finCongr (show n+2 = a+b by dsimp [a,b]; omega)).trans finSumFinEquiv.symm
    (split.trans ((indices a).sumCongr (indices b))).trans (interleave (n+2))
termination_by n => n
decreasing_by all_goals omega

def reorder {n : ℕ} {α : Type} (s : Fin n → α) : Fin n → α := fun i => s (indices n i)

/-!
For a position with i letters to its left and d to its right, scan the
binary digits from low to high. Each set bit of i contributes the size
of the preceding block at that level. Both distances halve at each level.
The gcd uses only the first n steps, regardless of the global period.
https://mathoverflow.net/questions/92083
-/
def digitSum : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, i, d => (i % 2) * ((i + d + 2) / 2) + digitSum k (i/2) (d/2)

def move (n i : ℕ) := digitSum n i (n-1-i)

def answer (n : ℕ) : ℕ :=
  (Finset.range n).lcm fun i =>
    (Finset.range n).gcd fun k => if (move n)^[k+1] i = i then k+1 else 0

theorem main : ∀ n : ℕ, 0 < answer n ∧ ∀ t : ℕ,
    (∀ (α : Type) (s : Fin n → α), reorder^[t] s = s) ↔ answer n ∣ t := by sorry

end OMA.S_mo_92083_c2
