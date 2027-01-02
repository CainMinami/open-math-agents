import OMAStatements.S_erdos_689_c2
import Mathlib

namespace V5E689
open OMA.S_erdos_689_c2

private lemma class_card (n p : ℕ) (hp : 0 < p) (r : ZMod p) :
    ((Finset.Icc 1 n).filter (fun m : ℕ => (m : ZMod p) = r)).card ≤ (n - 1) / p + 1 := by
  rw [← Finset.card_range ((n - 1) / p + 1)]
  apply Finset.card_le_card_of_injOn (fun m => (m - 1) / p)
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hm
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro m1 h1 m2 h2 he
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at h1 h2
    have hm : m1 % p = m2 % p := by
      have := h1.2.trans h2.2.symm
      exact (ZMod.natCast_eq_natCast_iff' m1 m2 p).mp this
    have hm' : (m1 - 1) % p = (m2 - 1) % p := by
      have e1 : (m1 - 1 + 1) % p = (m2 - 1 + 1) % p := by
        rw [Nat.sub_add_cancel h1.1.1, Nat.sub_add_cancel h2.1.1]; exact hm
      exact Nat.ModEq.add_right_cancel' 1 e1
    have he' : (m1 - 1) / p = (m2 - 1) / p := he
    have a1 := Nat.div_add_mod (m1 - 1) p
    have a2 := Nat.div_add_mod (m2 - 1) p
    rw [he', hm'] at a1
    omega

private lemma obstruction (n : ℕ) (h : incidenceBound n < 2 * n) : ¬ TwoCoveringResidues n := by
  rintro ⟨a, ha⟩
  set P := (Finset.range (n + 1)).filter Nat.Prime
  have key : ∀ m ∈ Finset.Icc 1 n,
      ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ (m : ZMod p) = a p)) =
        P.filter (fun p => (m : ZMod p) = a p) := by
    intro m _
    rw [Finset.filter_filter]
  have h1 : 2 * n ≤ ∑ m ∈ Finset.Icc 1 n, (P.filter (fun p => (m : ZMod p) = a p)).card := by
    have : ∑ m ∈ Finset.Icc 1 n, 2 ≤
        ∑ m ∈ Finset.Icc 1 n, (P.filter (fun p => (m : ZMod p) = a p)).card :=
      Finset.sum_le_sum fun m hm => (key m hm) ▸ ha m hm
    simpa [Finset.sum_const, Nat.card_Icc, mul_comm] using this
  have h2 : ∑ m ∈ Finset.Icc 1 n, (P.filter (fun p => (m : ZMod p) = a p)).card =
      ∑ p ∈ P, ((Finset.Icc 1 n).filter (fun m : ℕ => (m : ZMod p) = a p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∑ p ∈ P, ((Finset.Icc 1 n).filter (fun m : ℕ => (m : ZMod p) = a p)).card ≤
      incidenceBound n := by
    apply Finset.sum_le_sum
    intro p hp
    exact class_card n p (Finset.mem_filter.mp hp).2.pos (a p)
  omega

private lemma small : ∀ n ∈ Finset.Icc 1 138, n ≠ 137 → incidenceBound n < 2 * n := by
  unfold incidenceBound
  decide +kernel

end V5E689

theorem OMA.solution : type_of% @OMA.S_erdos_689_c2.main := by
  refine ⟨V5E689.obstruction, fun n hn h7 => V5E689.obstruction n (V5E689.small n hn h7), ?_⟩
  unfold OMA.S_erdos_689_c2.incidenceBound
  decide +kernel
