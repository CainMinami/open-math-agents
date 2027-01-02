import OMAStatements.S_erdos_201

-- Credit: @Qwert-ly

/-!
# Erdős 201 via linear hashing

The Komlós–Sulyok–Szemerédi transfer separates the loss from collisions in a
one-dimensional hash from the density of the modular set. Avoiding differences
of 0 and ±1 in the progression equation accounts for rounding. The two losses
give a retained fraction of at least `(1 - ε) * (1 - ε / 2)` of the interval
Roth number, uniformly in the input set of integers.
-/

namespace OMA.R_erdos_201_R2

open OMA.S_erdos_201 Filter Topology

private lemma interval_card (N : ℕ) : (Finset.Icc (1 : ℤ) N).card = N := by
  rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]

private lemma interval_candidate (N : ℕ) :
    R3 N ∈ {r : ℕ | ∃ A : Finset ℤ, A.card = N ∧ addRothNumber A = r} :=
  ⟨Finset.Icc (1 : ℤ) N, interval_card N, rfl⟩

private lemma interval_bounds (N : ℕ) : G3 N ≤ R3 N ∧ R3 N ≤ N := by
  refine ⟨Nat.sInf_le (interval_candidate N), ?_⟩
  exact (addRothNumber_le (Finset.Icc (1 : ℤ) N)).trans (interval_card N).le

private lemma g3_attained (N : ℕ) :
    ∃ A : Finset ℤ, A.card = N ∧ addRothNumber A = G3 N := by
  have h : {r : ℕ | ∃ A : Finset ℤ, A.card = N ∧ addRothNumber A = r}.Nonempty :=
    ⟨R3 N, interval_candidate N⟩
  exact Nat.sInf_mem h

private lemma g3_mono : Monotone G3 := by
  intro n m hnm
  obtain ⟨A, hA, hmin⟩ := g3_attained m
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (hnm.trans hA.ge)
  calc
    G3 n ≤ addRothNumber B := by
      unfold G3
      exact Nat.sInf_le ⟨B, hB, rfl⟩
    _ ≤ addRothNumber A := addRothNumber.mono hBA
    _ = G3 m := hmin

private lemma g3_one : G3 1 = 1 := by
  obtain ⟨A, hA, hmin⟩ := g3_attained 1
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA
  exact hmin.symm.trans (addRothNumber_singleton a)

private lemma positive_bounds {N : ℕ} (hN : 1 ≤ N) : 1 ≤ G3 N ∧ 1 ≤ R3 N := by
  have h : 1 ≤ G3 N := g3_one.ge.trans (g3_mono hN)
  exact ⟨h, h.trans (interval_bounds N).1⟩

-- Factoring out N / M leaves the exact relative collision loss (N - 1) / (2M).
private lemma collision_bound {N M : ℕ} {ε : ℝ} (he : 0 < ε) (hm : 0 < (M : ℝ))
    (hsize : (N : ℝ) / ε ≤ M) :
    (N : ℝ) / M * (1 - ε / 2) ≤ (N : ℝ) / M - (N.choose 2 : ℝ) / (M : ℝ) ^ 2 := by
  have hratio : (N : ℝ) / M ≤ ε := by
    rw [div_le_iff₀ hm, mul_comm]
    exact (div_le_iff₀ he).mp hsize
  have hsmall : ((N : ℝ) - 1) / M ≤ ε :=
    (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hm.le).trans hratio
  have hloss : (N.choose 2 : ℝ) / (M : ℝ) ^ 2 =
      (N : ℝ) / M * (((N : ℝ) - 1) / M) / 2 := by
    rw [Nat.cast_choose_two ℝ, div_right_comm, pow_two, div_mul_div_comm]
  rw [hloss]
  linarith only [mul_le_mul_of_nonneg_left hsmall (div_nonneg (Nat.cast_nonneg N) hm.le)]

private lemma transfer {N M s : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hM : 3 ≤ M)
    (he : 0 < ε) (he' : ε < 1) (hsize : (N : ℝ) / ε ≤ M)
    (hdens : (1 - ε) * ((R3 N : ℝ) / N) ≤ (s : ℝ) / M)
    (hhash : (s : ℝ) * ((N : ℝ) / M - (N.choose 2 : ℝ) / (M : ℝ) ^ 2) ≤ G3 N) :
    (1 - ε) * (1 - ε / 2) * (R3 N : ℝ) ≤ G3 N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  calc
    (1 - ε) * (1 - ε / 2) * (R3 N : ℝ)
        = (1 - ε) * ((R3 N : ℝ) / N) * N * (1 - ε / 2) := by
          rw [mul_assoc (1 - ε) _ (N : ℝ), div_mul_cancel₀ _ hn.ne']
          ring
    _ ≤ (s : ℝ) / M * N * (1 - ε / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdens hn.le) (by linarith)
    _ = (s : ℝ) * ((N : ℝ) / M * (1 - ε / 2)) := by ring
    _ ≤ (s : ℝ) * ((N : ℝ) / M - (N.choose 2 : ℝ) / (M : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (collision_bound he hm hsize) (Nat.cast_nonneg s)
    _ ≤ G3 N := hhash

private lemma ratio_bounds {N : ℕ} {ε : ℝ} (hN : 1 ≤ N) (he : ε < 1)
    (h : (1 - ε) * (1 - ε / 2) * (R3 N : ℝ) ≤ G3 N) :
    1 ≤ (R3 N : ℝ) / G3 N ∧ (R3 N : ℝ) / G3 N ≤ 1 / ((1 - ε) * (1 - ε / 2)) := by
  have hg : 0 < (G3 N : ℝ) := by
    exact_mod_cast (show 0 < G3 N from (positive_bounds hN).1)
  have hp : 0 < (1 - ε) * (1 - ε / 2) := mul_pos (by linarith) (by linarith)
  constructor
  · apply (one_le_div hg).2
    exact_mod_cast (interval_bounds N).1
  · rw [div_le_div_iff₀ hg hp, one_mul, mul_comm (R3 N : ℝ)]
    exact h

private lemma reciprocal_bound {ε : ℝ} (he : 0 < ε) (hsmall : ε ≤ 1 / 4) :
    1 / ((1 - ε) * (1 - ε / 2)) ≤ 1 + 3 * ε := by
  have hlinear : 1 - 3 * ε / 2 ≤ (1 - ε) * (1 - ε / 2) := by
    nlinarith only [sq_nonneg ε]
  have hhalf : 1 / 2 ≤ (1 - ε) * (1 - ε / 2) := by linarith
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf)).2
  linarith only [hlinear, mul_le_mul_of_nonneg_left hhalf he.le]

def H1 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∀ N : ℕ, ∀ S : Finset (ZMod M),
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (a + c - 2 * b = 0 ∨ a + c - 2 * b = 1 ∨ a + c - 2 * b = -1) →
        a = b ∧ b = c) →
    (S.card : ℝ) * ((N : ℝ) / M - (N.choose 2 : ℝ) / (M : ℝ) ^ 2) ≤ (G3 N : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∃ M : ℕ, 3 ≤ M ∧ (N : ℝ) / ε ≤ (M : ℝ) ∧ ∃ S : Finset (ZMod M),
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        (a + c - 2 * b = 0 ∨ a + c - 2 * b = 1 ∨ a + c - 2 * b = -1) →
          a = b ∧ b = c) ∧
      (1 - ε) * ((R3 N : ℝ) / N) ≤ (S.card : ℝ) / M

theorem main : H1 → H2 → type_of% @OMA.S_erdos_201.main := by
  intro hhash hdense
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  let ε : ℝ := min (δ / 4) (1 / 4)
  have he : 0 < ε := lt_min (by positivity) (by norm_num)
  have hsmall : ε ≤ 1 / 4 := min_le_right _ _
  have he' : ε < 1 := by linarith
  have herr : 3 * ε < δ := by
    have : ε ≤ δ / 4 := min_le_left _ _
    linarith
  obtain ⟨N₀, hsets⟩ := hdense ε he he'
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  obtain ⟨hlarge, hpos⟩ := max_le_iff.mp hN
  obtain ⟨M, hM, hsize, S, hS, hdens⟩ := hsets N hlarge
  have h := transfer hpos hM he he' hsize hdens (hhash M hM N S hS)
  obtain ⟨hlo, hhi⟩ := ratio_bounds hpos he' h
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith only [hhi.trans (reciprocal_bound he hsmall), herr]

end OMA.R_erdos_201_R2
