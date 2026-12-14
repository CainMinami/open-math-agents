import OMAStatements.S_arxiv_2301_12823

/-!
# Successive angle statistics by centered sums

Center the final interval test by its observed one-coordinate frequency.
Only the starts passing the preceding interval tests contribute to the
sum. This avoids division by the number of such starts, even when a box
has zero limiting mass.
-/

namespace OMA.R_arxiv_2301_12823_R1

open OMA.S_arxiv_2301_12823 Filter Finset
open scoped Topology

/-- The marginal distribution, with no conditioning on preceding angles. -/
def H1 : Prop :=
  ∀ A B : ℤ, discriminant A B ≠ 0 → jInvariant A B ∉ cmJInvariants →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      Tendsto (boxFrequency (angle A B) (fun _ : Fin 1 => u) (fun _ => v))
        atTop (𝓝 (satoTateCDF v - satoTateCDF u))

/-- Cancellation against a preceding block, independent of the proposed density. -/
def H2 : Prop := by
  classical
  exact ∀ A B : ℤ, discriminant A B ≠ 0 → jInvariant A B ∉ cmJInvariants →
    ∀ n : ℕ, 0 < n → ∀ lo hi : Fin n → ℝ,
      (∀ i, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1) →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        Tendsto (fun K : ℕ =>
          (∑ k ∈ range K with ∀ i, angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i),
            ((if angle A B (k + n) ∈ Set.Icc u v then (1 : ℝ) else 0) -
              boxFrequency (angle A B) (fun _ : Fin 1 => u) (fun _ => v) K)) / K)
          atTop (𝓝 0)

open scoped Classical in
lemma splitLast (x : ℕ → ℝ) {n : ℕ} (l h : Fin (n + 1) → ℝ) (K : ℕ) (c : ℝ) :
    boxFrequency x l h K =
      (∑ k ∈ range K with ∀ i : Fin n, x (k + i.val) ∈ Set.Icc (l i.castSucc) (h i.castSucc),
        ((if x (k + n) ∈ Set.Icc (l (Fin.last n)) (h (Fin.last n)) then (1 : ℝ) else 0) -
          c)) / K + boxFrequency x (l ∘ Fin.castSucc) (h ∘ Fin.castSucc) K * c := by
  rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, sub_div, mul_div_right_comm]
  unfold boxFrequency
  simp only [Function.comp_apply, sub_add_cancel, filter_filter]
  congr 3
  ext k
  simp only [mem_filter, Fin.forall_fin_succ' (n := n), Fin.val_castSucc, Fin.val_last]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2301_12823.main := by
  intro marginal cancel A B hd hj s hs
  induction s with
  | zero => omega
  | succ n ih =>
    intro l h bounds
    obtain ⟨hu, huv, hv⟩ := bounds (Fin.last n)
    have one := marginal A B hd hj _ _ hu huv hv
    by_cases hn : 0 < n
    · have prev := ih hn (l ∘ Fin.castSucc) (h ∘ Fin.castSucc) (fun i => bounds i.castSucc)
      have err := cancel A B hd hj n hn (l ∘ Fin.castSucc) (h ∘ Fin.castSucc)
        (fun i => bounds i.castSucc) _ _ hu huv hv
      rw [Fin.prod_univ_castSucc]
      have total := err.add (prev.mul one)
      rw [zero_add] at total
      exact total.congr' (Eventually.of_forall fun K => (splitLast _ l h K _).symm)
    · obtain rfl : n = 0 := by omega
      rw [Fin.prod_univ_one]
      have constant (f : Fin 1 → ℝ) : (fun _ : Fin 1 => f (Fin.last 0)) = f :=
        funext fun i => congrArg f (Subsingleton.elim _ _)
      rw [constant l, constant h] at one
      exact one

end OMA.R_arxiv_2301_12823_R1
