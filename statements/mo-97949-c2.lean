-- corrects: mo-97949
import Mathlib

/-!
Generalised de Bruijn Graph, https://mathoverflow.net/questions/97949

Occurrences are ordered by start, with overlaps allowed. Factor exclusion
means that two dictionary occurrences nested on the same tape must be
the same word. We give a diameter bound and a uniform mixing bound.
-/
namespace OMA.S_mo_97949_c2

variable {A : Type}

def Occ (x : ℤ → A) (i : ℤ) (w : List A) : Prop :=
  ∀ k : ℕ, ∀ h : k < w.length, x (i + k) = w[k]

def FactorFree (S : Finset (List A)) : Prop :=
  ∀ (x : ℤ → A) (i j : ℤ) (u v : S), Occ x i u.val → Occ x j v.val →
    i ≤ j → j + v.val.length ≤ i + u.val.length → u = v

def Covers (S : Finset (List A)) : Prop :=
  ∀ (x : ℤ → A) (k : ℤ), ∃ (i : ℤ) (u : S),
    Occ x i u.val ∧ i ≤ k ∧ k < i + u.val.length

def Adj {S : Finset (List A)} (u v : S) : Prop :=
  ∃ (x : ℤ → A) (i j : ℤ), Occ x i u.val ∧ Occ x j v.val ∧ i < j ∧
    ∀ k : ℤ, i < k → k < j → ∀ w : S, ¬ Occ x k w.val

inductive Walk {S : Finset (List A)} : S → S → ℕ → Prop
  | nil (u : S) : Walk u u 0
  | cons {u v w : S} {n : ℕ} : Adj u v → Walk v w n → Walk u w (n + 1)

theorem main : ∀ (A : Type) [Fintype A] [Nonempty A] (S : Finset (List A)),
    FactorFree S → Covers S →
    ∀ u v : S, (∃ n ≤ u.val.length, Walk u v n) ∧
      ∀ n ≥ u.val.length + S.sup List.length, Walk u v n := by sorry

end OMA.S_mo_97949_c2
