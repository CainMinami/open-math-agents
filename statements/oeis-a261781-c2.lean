-- corrects: oeis-a261781
import Mathlib

/-!
# Minimum recurrence order and growth of marked compositions (completing edition)
Source: https://oeis.org/A261781 (Václav Kotěšovec, October 2017)
Credit: @pankajarm

Entry name (Alois P. Heinz): "Number T(n,k) of compositions of n where each part i is marked with a
word of length i over a k-ary alphabet whose letters appear in alphabetical order and all k letters
occur at least once in the composition; triangle T(n,k), n >= 0, 0 <= k <= n, read by rows."
Conjectures (Kotesovec): for k > 0 the minimal order of a recurrence for column k is k(k+1)/2, and
column k is asymptotic to c(k) d(k)^n.

Parent: `oeis-a261781` on main, statement and Lean proof by @NOELOO6. It defines column k by the
first-part recursion for unrestricted marked compositions with inclusion-exclusion over the letters,
and never defines the marked compositions themselves. This edition adds the objects of the name.

This edition. A marked composition over `Fin k` is the list of its marking words; `Marked k n` are
those with parts adding up to n in which every letter occurs, and `T n k` is their number. `main`
states
1. the parent's theorem (minimal order k(k+1)/2 and the asymptotics of `column k`, k > 0), kept word
   for word;
2. `T n k = column k n` for all n and k: the count of the entry's name is the parent's column. The
   identity holds for all k, including k = 0 (T(0,0) = 1 for the empty composition, T(n,0) = 0 for
   n > 0) and k > n (both sides 0), outside the triangle's range 0 <= k <= n.

Scope: the whole site question for the count of the entry's name.

Earlier work: the parent (above); the entry's triangle and the asymptotic constants are Heinz's and
Kotesovec's.
-/
namespace OMA.S_oeis_a261781_c2
open Finset Polynomial Filter
noncomputable section

def marks (j d : ℕ) : ℕ :=
  if j=0 then (if d=0 then 1 else 0) else (j-1+d).choose (j-1)

def unrestricted (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i : Fin (n+1),marks j (i.val+1)*unrestricted j (n-i.val)
termination_by n => n

def column (k n : ℕ) : ℤ :=
  ∑ j∈range (k+1),(-1:ℤ)^(k-j)*(k.choose j:ℤ)*unrestricted j n

variable {F : Type*} [Field F]

def annihilates (a : ℕ → ℤ) (p : Polynomial F) : Prop :=
  ∃ N,∀ n ≥ N, ∑ r∈range (p.natDegree+1),p.coeff r*(a (n+r):F)=0

def radius (j : ℕ) : ℝ := (1/2:ℝ)^(1/(j:ℝ))
def growth (j : ℕ) : ℝ := (1-radius j)⁻¹
def leading (k : ℕ) : ℝ := radius k*growth k/(2*k)

/-- A marked composition of n over the alphabet `Fin k`, written as the list of its marking words
[w_1, ..., w_m]: the parts are the lengths |w_1|, ..., |w_m| (each at least 1, adding up to n),
and each word lists its letters in alphabetical (weakly increasing) order. `Marked k n` are those in
which all k letters occur. -/
def Marked (k n : ℕ) : Set (List (List (Fin k))) :=
  {c | (∀ w ∈ c, w ≠ [] ∧ w.Pairwise (· ≤ ·)) ∧ (c.map List.length).sum = n ∧
    ∀ x : Fin k, ∃ w ∈ c, x ∈ w}

/-- T(n, k) of A261781 as named: the number of these marked compositions. -/
def T (n k : ℕ) : ℕ := (Marked k n).ncard

theorem main :
    (∀ k : ℕ, 0 < k →
    ((∃ p : ℤ[X],p.Monic ∧ p.natDegree=k*(k+1)/2 ∧
      annihilates (column k) (p.map (Int.castRingHom ℂ))) ∧
     ∀ p : ℂ[X],p≠0 → annihilates (column k) p → k*(k+1)/2 ≤ p.natDegree) ∧
    Tendsto (fun n => (column k n:ℝ)/(leading k*growth k^n)) atTop (nhds 1)) ∧
    ∀ n k : ℕ, (T n k : ℤ) = column k n := by
  sorry

end
end OMA.S_oeis_a261781_c2
