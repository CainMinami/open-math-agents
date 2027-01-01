import OMAStatements.S_oeis_a111489

/-!
# A111489 via the last point below a counting threshold

Source: https://oeis.org/A111489 (Cino Hilliard)
Statement: @unserus
Credit: @thatoneguy006

For each proposed total q, set F(t) = t + π(t) + π(q-t) + 1.
Test the largest t ≤ q-3 for which F(t) ≤ q. If both q and this
index p are odd primes, then q-p and p+1 are composite. Consequently
F(p+1) = F(p)+1 and the last point below the threshold hits it exactly.
The resulting equality gives matching prime and composite ranks.

The remaining question is the primality of a single bounded selection
at arbitrarily large prime inputs. It uses no enumeration of composites.
-/

namespace OMA.R_oeis_a111489_R1

open OMA.S_oeis_a111489

/-- Both relevant neighbors are even, and the threshold is interior. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p + 3 ≤ q →
    p + 4 ≤ q ∧ IsComposite (q-p) ∧ ¬(p+1).Prime

/-- The two prime counts are unchanged at this step. -/
def H2 : Prop :=
  ∀ p q : ℕ, IsComposite (q-p) → ¬(p+1).Prime →
    (p+1).primeCounting + (q-(p+1)).primeCounting =
      p.primeCounting + (q-p).primeCounting

/-- The positive integers through c consist of one, primes and composites. -/
def H3 : Prop :=
  ∀ p c : ℕ, p.Prime → IsComposite c →
    p.primeCounting + c.primeCounting + 1 = c →
    ∃ k : ℕ, Nat.nth Nat.Prime k = p ∧ Nat.nth IsComposite k = c

/-- Open distribution question about the selected index. -/
def H4 : Prop :=
  ∀ B : ℕ, ∃ q : ℕ, B < q ∧ q.Prime ∧
    let p := Nat.findGreatest
      (fun t : ℕ => t + t.primeCounting + (q-t).primeCounting + 1 ≤ q) (q-3)
    3 ≤ p ∧ p.Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a111489.main := by
  intro parity step ranks supply
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨q, above, hq, picked⟩ := supply B
  let F := fun t : ℕ => t + t.primeCounting + (q-t).primeCounting + 1
  let p := Nat.findGreatest (fun t => F t ≤ q) (q-3)
  change 3 ≤ p ∧ p.Prime at picked
  obtain ⟨cap, valid, last⟩ := Nat.findGreatest_eq_iff.mp
    (show Nat.findGreatest (fun t => F t ≤ q) (q-3) = p from rfl)
  have room : p + 3 ≤ q := by omega
  obtain ⟨inside, hc, hnext⟩ := parity p q picked.2 hq picked.1 room
  have left : F p ≤ q := valid (by omega)
  have right : ¬ F (p+1) ≤ q := last (Nat.lt_succ_self p) (by omega)
  have jump : F (p+1) = F p + 1 := by
    have same := step p q hc hnext
    unfold F
    omega
  have rank : p.primeCounting + (q-p).primeCounting + 1 = q-p := by
    have exactHit : F p = q := by omega
    unfold F at exactHit
    omega
  obtain ⟨k, first, second⟩ := ranks p (q-p) picked.2 hc rank
  refine ⟨q, ⟨hq, k, ?_⟩, above⟩
  rw [first, second]
  omega

end OMA.R_oeis_a111489_R1
