import OMAReductions.R_oeis_a000009_R3_H1_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a000009.R3.H1.R1.H2.R1.H2.R1.H1
-- by @BAIPIAOKER: https://github.com/lefttosolve2/open-math-agents/commit/407e0254a8ca4a5ad9165f85a89939657c8b2e2e

/-!
# Clean strict-partition values in the window (760344, 1520688]

Same certificate scheme as the proof of the sibling step
oeis-a000009.R3.H1.R1.H2.R1.H2.R1.H1: `q = strictPartitionCount` is recomputed
in the kernel from the recurrence table, and the chain q(108) = 855906 <
q(116) = 1611388 covers the window: every x with 760344 < x <= 1520688 has
x < q(m) <= 2 x for m = 108 or 116, and no smaller value s >= 18 with 2 s <= q(m)
divides q(m).
-/

open OMA.S_oeis_a000009

namespace CleanLeaf89

/-- Use Euler's identity and insert a part of size one on the odd side. -/
theorem q_mono : Monotone strictPartitionCount := by
  apply monotone_nat_of_le_succ
  intro n
  unfold strictPartitionCount
  rw [← Nat.Partition.card_odds_eq_card_distincts, ← Nat.Partition.card_odds_eq_card_distincts]
  let f : Nat.Partition n → Nat.Partition (n + 1) := fun p =>
    ⟨1 ::ₘ p.parts, by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | h
      · exact Nat.one_pos
      · exact p.parts_pos h, by rw [Multiset.sum_cons, p.parts_sum, add_comm]⟩
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    simp only [Finset.mem_coe, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | h
    · simp
    · exact hp _ h
  · intro p _ r _ e
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp
      (congrArg Nat.Partition.parts e))

def table (N : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
    (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) N

theorem read_q {m N : ℕ} (hm : m ≤ N) :
    strictPartitionCount m = (table N).getD m 0 :=
  OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec N m hm

theorem mem_table {m N : ℕ} (hm : m ≤ N) : strictPartitionCount m ∈ table N := by
  have hlen : (table N).length = N + 1 :=
    OMA.R_oeis_a000009_R3.tbl_length N (fun K =>
      Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
        (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K)
        rfl (fun _ => rfl) N
  rw [read_q hm, List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- At each step verify the upper endpoint and rule out all proper divisors in
the table above the cutoff. The next interval starts at this very endpoint. -/
def check (N : ℕ) (t : List ℕ) (hi : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (hi ≤ lo)
  | lo, m :: ms =>
    let a := t.getD m 0
    decide (0 < m ∧ m ≤ N ∧ a ≤ 2 * lo) &&
      t.all (fun s => decide (18 ≤ s → 2 * s ≤ a → ¬ s ∣ a)) &&
      check N t hi a ms

def Step (x : ℕ) : Prop :=
  ∃ a : ℕ, (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
    (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) →
      18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧ x < a ∧ a ≤ 2 * x

/-- Soundness for arbitrary consecutive intervals, with no restriction on
the index of a possible divisor. -/
theorem sound {N hi : ℕ} (ms : List ℕ) {lo : ℕ}
    (hc : check N (table N) hi lo ms = true) :
    ∀ x : ℕ, lo ≤ x → x < hi → Step x := by
  induction ms generalizing lo with
  | nil =>
    simp only [check, decide_eq_true_eq] at hc
    intro x hx hx'
    omega
  | cons m ms ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hm, hmN, hbound⟩, hclean⟩, hnext⟩ := hc
    intro x hx hx'
    by_cases hxq : x < (table N).getD m 0
    · refine ⟨_, ⟨m, hm, (read_q hmN).symm⟩, ?_, hxq, hbound.trans (by omega)⟩
      rintro s ⟨k, _, rfl⟩ hs hle
      by_cases hk : k ≤ N
      · exact hclean _ (mem_table hk) hs hle
      · rw [← read_q hmN] at hle
        have := q_mono (show m ≤ k by omega)
        omega
    · exact ih hnext x (le_of_not_gt hxq) hx'

theorem window : ∀ x : ℕ, 760345 ≤ x → x < 1520689 → Step x := by
  apply sound (N := 116) [108, 116]
  decide +kernel

end CleanLeaf89

theorem OMA.solution : OMA.R_oeis_a000009_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi
  exact CleanLeaf89.window x (by omega) (by omega)
