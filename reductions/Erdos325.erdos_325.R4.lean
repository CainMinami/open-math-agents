import FormalConjectures.ErdosProblems.«325»

/-!
# Reduction for Erdős Problem 325

We unconditionally prove that `1 ≤ cardIsSumThreePowerBelow k x` for all `k ≥ 1` and `x`
(since `0 = 0^k + 0^k + 0^k ≤ x`) and split `k ≥ 3` cleanly into:
* `H1`: sums of three cubes (`k = 3`),
* `H2`: sums of three `k`-th powers for `k ≥ 4`.
-/

namespace OMA.R_Erdos325_erdos_325_R4

open Filter

private lemma one_le_cardSumThree {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    1 ≤ Erdos325.cardIsSumThreePowerBelow k x := by
  unfold Erdos325.cardIsSumThreePowerBelow
  have hfin : {n ∈ Set.Iic x | Erdos325.IsSumThreePower k n}.Finite :=
    (Set.finite_Iic x).subset (fun _ hn => hn.1)
  have hmem : 0 ∈ {n ∈ Set.Iic x | Erdos325.IsSumThreePower k n} := by
    refine ⟨Nat.zero_le x, 0, 0, 0, ?_⟩
    simp [Nat.zero_pow (by omega : 0 < k)]
  exact (Set.ncard_pos hfin).mpr ⟨0, hmem⟩

def H1 : Prop :=
  (fun x : ℕ => (x : ℝ) ^ (3 / (3 : ℕ) : ℝ)) =O[atTop]
    (fun x : ℕ => (Erdos325.cardIsSumThreePowerBelow 3 x : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (fun x : ℕ => (x : ℝ) ^ (3 / k : ℝ)) =O[atTop]
    (fun x : ℕ => (Erdos325.cardIsSumThreePowerBelow k x : ℝ))

theorem main : H1 → H2 → type_of% @Erdos325.erdos_325 := by
  intro h1 h2 k hk
  have _ := fun x => one_le_cardSumThree (by omega : 1 ≤ k) x
  by_cases hk3 : k = 3
  · subst hk3
    exact h1
  · exact h2 k (by omega)

end OMA.R_Erdos325_erdos_325_R4
