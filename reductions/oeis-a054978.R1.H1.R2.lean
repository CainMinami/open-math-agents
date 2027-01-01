import OMAReductions.R_oeis_a054978_R1
import Mathlib

/-!
An absolute difference can retain the maximum M for d steps only if
the entire interval of d+1 inputs consists of zeroes and copies of M.
Thus a bound on lucky gaps and the exclusion of such intervals on
spaced rows would force descent by two on each block of rows.
-/

open OMA.S_oeis_a054978
namespace OMA.R_oeis_a054978_R1_H1_R2

def H1 : Prop :=
  ∀ f : ℕ → ℕ → ℕ,
    (∀ r i, f (r+1) i = Int.natAbs ((f r (i+1) : ℤ) - f r i)) →
    (∀ r i, f r i % 2 = 0) →
    ∀ N b d : ℕ, b*d ≤ N →
    (∀ j ≤ N, f 0 j ≤ 2*(b+1)) →
    (∀ t < b, ∀ i, (t+1)*d+i ≤ N → ∀ M > 2,
      (∀ j ≤ d, f (t*d) (i+j) = 0 ∨ f (t*d) (i+j) = M) →
      ∀ j ≤ d, f (t*d) (i+j) ≠ M) →
    f N 0 ≤ 2

def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    let d := n.sqrt * 2 / 3 + 1
    ∀ j < n, Int.natAbs ((lucky (j+1) : ℤ) - lucky j) ≤ 2*((n-1)/d + 1)

def H3 : Prop :=
  ∀ n : ℕ, 200 < n →
    let d := n.sqrt * 2 / 3 + 1
    ∀ t < (n-1)/d, ∀ i, (t+1)*d+i < n → ∀ M > 2,
      (∀ j ≤ d, gilbreathRow (t*d+1) (i+j) = 0 ∨ gilbreathRow (t*d+1) (i+j) = M) →
      ∀ j ≤ d, gilbreathRow (t*d+1) (i+j) ≠ M

lemma parity (r i : ℕ) : gilbreathRow (r+1) i % 2 = 0 := by
  have odd (s j : ℕ) : luckySieve s j % 2 = 1 := by
    induction s generalizing j with
    | zero => rw [luckySieve]; omega
    | succ s ih => exact ih _
  induction r generalizing i with
  | zero =>
    change Int.natAbs ((luckySieve (i+1) (i+1) : ℤ) - luckySieve i i) % 2 = 0
    have := odd i i
    have := odd (i+1) (i+1)
    omega
  | succ r ih =>
    rw [gilbreathRow]
    have := ih i
    have := ih (i+1)
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a054978_R1.H1 := by
  intro h hg hb n hn
  let d := n.sqrt * 2 / 3 + 1
  have hle : (n-1)/d*d ≤ n-1 := Nat.div_mul_le_self _ _
  have out := h (fun r i => gilbreathRow (r+1) i)
    (fun r i => by rw [gilbreathRow]) parity (n-1) ((n-1)/d) d hle
    (fun j hj => hg n hn j (by omega))
    (fun t ht i hi => hb n hn t ht i (by change (t+1)*d+i < n; omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at out
  exact out

end OMA.R_oeis_a054978_R1_H1_R2
