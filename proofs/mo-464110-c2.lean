import OMAStatements.S_mo_464110_c2
import Mathlib

open Matrix OMA.S_mo_464110_c2

private lemma tr {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (J : Finset (Fin N)) :
    trace (A * sel J * B * sel J) = ∑ i ∈ J, ∑ j ∈ J, A i j * B j i := by
  have h : ∀ i, (A * sel J * B * sel J) i i =
      if i ∈ J then ∑ j ∈ J, A i j * B j i else 0 := by
    intro i
    rw [sel, mul_diagonal, Matrix.mul_apply]
    split_ifs with hi
    · rw [mul_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
      simp only [mul_diagonal]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ J))]
      · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
      · intro j hj
        simp [(Finset.mem_filter.mp hj).2]
    · simp
  simp only [trace, diag_apply, h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma score {N : ℕ} (G : SimpleGraph (Fin N)) (J : Finset (Fin N)) :
    trace (shifted G * sel J * ones N * sel J) ≤ J.card * N + J.card * (J.card - 1) ∧
    (trace (shifted G * sel J * ones N * sel J) = J.card * N + J.card * (J.card - 1) ↔
      G.IsClique J) := by
  classical
  have e1 : (J.card * N + J.card * (J.card - 1) : ℝ) =
      ∑ i ∈ J, ∑ j ∈ J, ((if i = j then (0 : ℝ) else 1) + if i = j then (N : ℝ) else 0) := by
    have : ∀ i ∈ J, ∑ j ∈ J, ((if i = j then (0 : ℝ) else 1) + if i = j then (N : ℝ) else 0) =
        N + (J.card - 1) := by
      intro i hi
      have : ∀ j, ((if i = j then (0 : ℝ) else 1) + if i = j then (N : ℝ) else 0) =
          1 + if i = j then (N - 1 : ℝ) else 0 := by
        intro j; split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, hi, if_true]
      simp; ring
    rw [Finset.sum_congr rfl this]; simp
  have e2 : trace (shifted G * sel J * ones N * sel J) =
      ∑ i ∈ J, ∑ j ∈ J, ((if G.Adj i j then (1 : ℝ) else 0) + if i = j then (N : ℝ) else 0) := by
    rw [tr]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [shifted, ones, of_apply, mul_one]
  have le : ∀ i j, ((if G.Adj i j then (1 : ℝ) else 0) + if i = j then (N : ℝ) else 0) ≤
      ((if i = j then (0 : ℝ) else 1) + if i = j then (N : ℝ) else 0) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp only [h, if_false, add_zero]; split_ifs <;> norm_num
  rw [e1, e2]
  refine ⟨Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le i j, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun j _ => le i j]
  constructor
  · intro h i hi j hj hij
    have := (Finset.sum_eq_sum_iff_of_le fun j _ => le i j).mp (h i hi) j hj
    by_contra hn
    simp [hij, hn] at this
  · intro h i hi
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h hi hj hij]

private lemma psdShift {N : ℕ} (G : SimpleGraph (Fin N)) : (shifted G).PosSemidef := by
  classical
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [shifted, conjTranspose_apply, G.adj_comm, eq_comm]
  · intro x
    have e : star x ⬝ᵥ shifted G *ᵥ x =
        ∑ i, ∑ j, ((x i ^ 2 + x j ^ 2) / 2 + (if G.Adj i j then 1 else 0) * (x i * x j)) := by
      have l : star x ⬝ᵥ shifted G *ᵥ x =
          ∑ i, (N * x i ^ 2 + ∑ j, (if G.Adj i j then 1 else 0) * (x i * x j)) := by
        simp only [dotProduct, mulVec, shifted, of_apply, star_trivial]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [add_mul, Finset.sum_add_distrib, mul_add, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [add_comm]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      rw [l]
      simp only [Finset.sum_add_distrib]
      congr 1
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
      ring
    rw [e]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · nlinarith [sq_nonneg (x i + x j)]
    · nlinarith [sq_nonneg (x i), sq_nonneg (x j)]

private lemma psdOnes (N : ℕ) : (ones N).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [ones, conjTranspose_apply]
  · intro x
    have : star x ⬝ᵥ ones N *ᵥ x = (∑ i, x i) ^ 2 := by
      simp [dotProduct, mulVec, ones, sq, Finset.sum_mul]
    rw [this]; positivity

theorem OMA.solution : type_of% @OMA.S_mo_464110_c2.main := by
  refine ⟨fun N A B J => tr A B J, fun N G => ⟨psdShift G, psdOnes N, ?_⟩⟩
  rintro m M ⟨⟨J, hJ, rfl⟩, hmax⟩
  obtain ⟨a, b⟩ := score G J
  rw [hJ] at a b
  refine ⟨a, fun h => ⟨J, ⟨b.mp h, hJ⟩⟩, ?_⟩
  rintro ⟨s, hs, hc⟩
  refine le_antisymm a ?_
  have := (score G s).2.mpr hs
  rw [hc] at this
  rw [← this]
  exact hmax ⟨s, hc, rfl⟩
