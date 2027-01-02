-- corrects: mo-419698
import Mathlib

/-!
# A finite state recurrence for odd descent multiplicities

Read letters from left to right. Keep the set of letters seen, the
previous letter and the descent positions so far. A drop on reading
letter j+1 records position j (one-based). At length n full coverage
is equivalent to being a permutation. Equal states can be merged
and the additions can be performed modulo two for the parity test.
Source: https://mathoverflow.net/questions/419698
Credit: @lee-young-jik
-/

namespace OMA.S_mo_419698_c2
open Finset
def walk {A S : Type} (step : S → A → S) : ∀ {l : ℕ}, (Fin l → A) → S → S
  | 0, _, s => s
  | l+1, w, s => walk step (fun i : Fin l => w i.succ) (step s (w 0))

def dp {A S : Type} [Fintype A] (step : S → A → S) (finish : S → ℕ) : ℕ → S → ℕ
  | 0, s => finish s
  | l+1, s => ∑ a, dp step finish l (step s a)

structure State (n : ℕ) where
  seen : Finset (Fin n)
  prev : Option (Fin n)
  len : ℕ
  drops : Finset ℕ

def start (n : ℕ) : State n := ⟨∅, none, 0, ∅⟩
def readLetter {n : ℕ} (s : State n) (x : Fin n) : State n :=
  ⟨insert x s.seen, some x, s.len+1,
    if x < s.prev.getD x then insert s.len s.drops else s.drops⟩

def beta (n : ℕ) (D : Finset ℕ) :=
  (univ.filter fun w : Fin n → Fin n =>
    Function.Bijective w ∧ (walk readLetter w (start n)).drops = D).card

def terminal {n : ℕ} (D : Finset ℕ) (s : State n) : ℕ :=
  if s.seen = univ ∧ s.drops = D then 1 else 0

theorem main : ∀ n : ℕ,
    ((Ico 1 n).powerset.filter fun D => Odd (beta n D)).card =
    ((Ico 1 n).powerset.filter fun D =>
      Odd (dp readLetter (terminal D) n (start n))).card := by
  sorry
end OMA.S_mo_419698_c2
