import OMAStatements.S_oeis_a302393_c2
import Mathlib

/-!
Proof for A302393: even parts in the partitions of 3n into 3 parts, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `sum_parts3` re-indexes a sum over the triples x ≤ y ≤ z of `parts3 m` as the
double sum over k ≤ i, with the third part m - i - k (the maps are (x, y, z) ↦ (x, y) and back);
with m = 3n, and `evenParts` written with `(x + 1) % 2`, this is the former edition's double sum (`formula`). The count is then the former edition's sequence `P302393.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a302393.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P302393`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P302393
/-- A302393: the number of even parts, counted with multiplicity, over all partitions
`k + i + (3n - i - k)` of `3n` with `1 ≤ k ≤ i ≤ 3n - i - k`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k ((3 * n - k) / 2),
    ((k + 1) % 2 + (i + 1) % 2 + (3 * n - i - k + 1) % 2)
open Finset

/-!
# A302393: Barker's recurrence

Write a partition of m into 3 parts as (k, k + j, m - (k + j) - k). Adding 1 to every part maps the
partitions of m bijectively onto the partitions of m + 3 with smallest part at least 2, and it swaps
odd and even parts. Hence, with O(m) and E(m) the total numbers of odd and even parts and
GO(m), GE(m) the corresponding counts over the partitions with smallest part 1,
O(m + 3) = GO(m + 3) + E(m) and E(m + 3) = GE(m + 3) + O(m), so
a(n + 2) = a(n) + u(n) with a(n) = E(3n) and u(n) = GE(3n + 6) + GO(3n + 3). The partitions (1, 1 + j, m - 2 - j)
contribute periodically, giving GO(m + 12) = GO(m) + 12 and GE(m + 12) = GE(m) + 6, so
u(n + 4) = u(n) + 18. Barker's operator is (E^5 - E^4 - E + 1)(E^2 - 1), and these two relations
annihilate it.
-/

namespace PA302393

theorem icc_range (m : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Icc 1 m, f k = ∑ t ∈ range m, f (t + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem icc_range' (k X : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Icc k X, f i = ∑ j ∈ range (X + 1 - k), f (k + j) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]

/-- Number of odd parts among `x, y, z`. -/
def wo (x y z : ℕ) : ℕ := x % 2 + y % 2 + z % 2

/-- Number of even parts among `x, y, z`. -/
def we (x y z : ℕ) : ℕ := (x + 1) % 2 + (y + 1) % 2 + (z + 1) % 2

def GO (m k : ℕ) : ℕ :=
  ∑ j ∈ range ((m - k) / 2 + 1 - k), wo k (k + j) (m - (k + j) - k)

def GE (m k : ℕ) : ℕ :=
  ∑ j ∈ range ((m - k) / 2 + 1 - k), we k (k + j) (m - (k + j) - k)

def FO (m : ℕ) : ℕ := ∑ t ∈ range (m / 3), GO m (t + 1)

def FE (m : ℕ) : ℕ := ∑ t ∈ range (m / 3), GE m (t + 1)

def u (n : ℕ) : ℕ := GE (3 * n + 6) 1 + GO (3 * n + 3) 1

theorem a_eq (n : ℕ) : a n = FE (3 * n) := by
  unfold a FE
  rw [show 3 * n / 3 = n by omega, icc_range]
  refine sum_congr rfl fun t _ => ?_
  rw [icc_range']
  rfl

theorem GO_shift (m t : ℕ) : GO (m + 3) (t + 2) = GE m (t + 1) := by
  unfold GO GE
  rw [show (m + 3 - (t + 2)) / 2 + 1 - (t + 2) = (m - (t + 1)) / 2 + 1 - (t + 1) by omega]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  unfold wo we
  omega

theorem GE_shift (m t : ℕ) : GE (m + 3) (t + 2) = GO m (t + 1) := by
  unfold GO GE
  rw [show (m + 3 - (t + 2)) / 2 + 1 - (t + 2) = (m - (t + 1)) / 2 + 1 - (t + 1) by omega]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  unfold wo we
  omega

theorem FO_succ (m : ℕ) : FO (m + 3) = GO (m + 3) 1 + FE m := by
  unfold FO FE
  rw [show (m + 3) / 3 = m / 3 + 1 by omega, sum_range_succ', add_comm]
  congr 1
  exact sum_congr rfl fun t _ => GO_shift m t

theorem FE_succ (m : ℕ) : FE (m + 3) = GE (m + 3) 1 + FO m := by
  unfold FO FE
  rw [show (m + 3) / 3 = m / 3 + 1 by omega, sum_range_succ', add_comm]
  congr 1
  exact sum_congr rfl fun t _ => GE_shift m t

theorem step (n : ℕ) : FE (3 * n + 6) = FE (3 * n) + u n := by
  rw [show 3 * n + 6 = 3 * n + 3 + 3 by omega, FE_succ, FO_succ]
  unfold u
  rw [show 3 * n + 3 + 3 = 3 * n + 6 by omega]
  ring

theorem GO_twelve (m : ℕ) (hm : 1 ≤ m) : GO (m + 12) 1 = GO m 1 + 12 := by
  unfold GO
  rw [show (m + 12 - 1) / 2 + 1 - 1 = (m - 1) / 2 + 1 - 1 + 6 by omega]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ]
  have hs : ∑ x ∈ range ((m - 1) / 2 + 1 - 1), wo 1 (1 + x) (m + 12 - (1 + x) - 1) =
      ∑ x ∈ range ((m - 1) / 2 + 1 - 1), wo 1 (1 + x) (m - (1 + x) - 1) :=
    sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      unfold wo
      omega
  rw [hs]
  unfold wo
  omega

theorem GE_twelve (m : ℕ) (hm : 1 ≤ m) : GE (m + 12) 1 = GE m 1 + 6 := by
  unfold GE
  rw [show (m + 12 - 1) / 2 + 1 - 1 = (m - 1) / 2 + 1 - 1 + 6 by omega]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ]
  have hs : ∑ x ∈ range ((m - 1) / 2 + 1 - 1), we 1 (1 + x) (m + 12 - (1 + x) - 1) =
      ∑ x ∈ range ((m - 1) / 2 + 1 - 1), we 1 (1 + x) (m - (1 + x) - 1) :=
    sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      unfold we
      omega
  rw [hs]
  unfold we
  omega

theorem u_four (n : ℕ) : u (n + 4) = u n + 18 := by
  unfold u
  rw [show 3 * (n + 4) + 6 = 3 * n + 6 + 12 by ring, show 3 * (n + 4) + 3 = 3 * n + 3 + 12 by ring,
    GE_twelve _ (by omega), GO_twelve _ (by omega)]
  ring

theorem step_int (n : ℕ) : (FE (3 * n + 6) : ℤ) = (FE (3 * n) : ℤ) + (u n : ℤ) := by
  exact_mod_cast step n

theorem u_four_int (n : ℕ) : (u (n + 4) : ℤ) = (u n : ℤ) + 18 := by
  exact_mod_cast u_four n

end PA302393

theorem pmain : ∀ n : ℕ, 7 < n →
    (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) +
      a (n - 7) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [PA302393.a_eq]
  simp
  have r0 := PA302393.step_int (m + 1)
  have r1 := PA302393.step_int (m + 2)
  have r4 := PA302393.step_int (m + 5)
  have r5 := PA302393.step_int (m + 6)
  have q0 := PA302393.u_four_int (m + 1)
  have q1 := PA302393.u_four_int (m + 2)
  ring_nf at *
  linear_combination r0 - r1 - r4 + r5 + q1 - q0

end P302393

namespace Q302393
open Finset OMA.S_oeis_a302393_c2

lemma sum_parts3 {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ × ℕ → M) :
    ∑ t ∈ parts3 m, g t = ∑ k ∈ Icc 1 (m / 3), ∑ i ∈ Icc k ((m - k) / 2), g (k, i, m - i - k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => ⟨t.1, t.2.1⟩) (fun p _ => (p.1, p.2, m - p.2 - p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    simp only [mem_sigma, mem_Icc]
    omega
  · rintro ⟨k, i⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp only [parts3, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨k, i⟩ h
    rfl
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    have : z = m - y - x := by omega
    subst this
    rfl

lemma formula (n : ℕ) : a n = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k ((3 * n - k) / 2),
      ((k + 1) % 2 + (i + 1) % 2 + (3 * n - i - k + 1) % 2) := by
  unfold a
  rw [sum_parts3, show 3 * n / 3 = n by omega]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => ?_
  simp only [evenParts, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  split_ifs <;> omega

lemma a_fun : a = P302393.a := funext fun n => (formula n).trans rfl

end Q302393

theorem OMA.solution : type_of% @OMA.S_oeis_a302393_c2.main := by
  refine ⟨Q302393.formula, ?_⟩
  rw [Q302393.a_fun]
  exact P302393.pmain
