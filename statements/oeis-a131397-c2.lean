-- corrects: oeis-a131397
import Mathlib

namespace OMA.S_oeis_a131397_c2

/-!
OEIS A131393 marks its original Rule 2 wording as defective. We use
Georg Fischer's recovered Rule 2.1 (a(1) = 1, d(1) = 0) from
https://teherba.org/tehowiki/index.php/OEIS/Negative-Positive .
The state at index n records the walk through OEIS position n + 1.
-/

structure Walk where
  a : ℤ
  d : ℤ
  visited : Finset ℤ
  used : Finset ℤ

/-- Try negative steps strictly below both zero and the previous step,
largest first, landing above 1. Otherwise take the least fresh positive
step to a fresh point. All sufficiently large positive steps qualify. -/
noncomputable def nextStep (w : Walk) : ℤ :=
  let neg := (Finset.Ioo (1 - w.a) (min 0 w.d)).filter
    fun h => h ∉ w.used ∧ w.a + h ∉ w.visited
  if hn : neg.Nonempty then neg.max' hn
  else (↑(sInf {k : ℕ | 0 < k ∧ (k : ℤ) ∉ w.used ∧ w.a + k ∉ w.visited}) : ℤ)

noncomputable def walk : ℕ → Walk
  | 0 => ⟨1, 0, {1}, {0}⟩
  | n + 1 =>
    let w := walk n
    let h := nextStep w
    ⟨w.a + h, h, insert (w.a + h) w.visited, insert h w.used⟩

noncomputable def A131394 (n : ℕ) : ℤ := (walk n).d

/-- Position of the (k+1)-st positive entry, minus one. -/
noncomputable def A131396 : ℕ → ℕ := Nat.nth fun n => 0 < A131394 n

/-- Position of the (k+1)-st negative entry, minus one. -/
noncomputable def A131397 : ℕ → ℕ := Nat.nth fun n => A131394 n < 0

theorem main : Function.Bijective A131394 →
    Set.range A131397 = Set.Ioi 0 \ Set.range A131396 := by
  sorry

end OMA.S_oeis_a131397_c2
