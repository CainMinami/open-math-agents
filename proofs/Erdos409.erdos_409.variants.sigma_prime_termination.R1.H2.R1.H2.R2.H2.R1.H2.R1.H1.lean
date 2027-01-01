import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1_H2_R1
/-! Prime-power certificates for all eight twice-square starts in (812, 1624]. -/

namespace OMA.Sigma409
open ArithmeticFunction

abbrev Factors := List (ℕ × ℕ)

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)

lemma geom_eq (p i : ℕ) : geom p i = ∑ j ∈ Finset.range (i+1), p^j := by
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [geom, ih, Finset.sum_range_succ _ (i+1)]

def value : Factors → ℕ
  | [] => 1
  | (p,i)::l => p^i * value l

def total : Factors → ℕ
  | [] => 1
  | (p,i)::l => geom p i * total l

def valid : Factors → Bool
  | [] => true
  | (p,i)::l => decide p.Prime && Nat.gcd (p^i) (value l) == 1 && valid l

lemma eval_sum (l : Factors) (h : valid l = true) : sigma 1 (value l) = total l := by
  induction l with
  | nil => simp [value, total]
  | cons a l ih =>
    obtain ⟨p,i⟩ := a
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hc : Nat.Coprime (p^i) (value l) := h.1.2
    rw [value, total, isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_one_apply_prime_pow h.1.1, geom_eq, ih h.2]

def check : List Factors → ℕ → Bool
  | [], n => decide (2 ≤ n ∧ n.minFac = n)
  | l::ls, n => value l == n && valid l && check ls (total l - 1)

lemma reaches (ls : List Factors) (n : ℕ) (h : check ls n = true) :
    ∃ i, ((fun m => sigma 1 m - 1)^[i] n).Prime := by
  induction ls generalizing n with
  | nil =>
    exact ⟨0, Nat.prime_def_minFac.mpr (of_decide_eq_true h)⟩
  | cons l ls ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨i,hi⟩ := ih _ h.2
    refine ⟨i+1, ?_⟩
    rw [Function.iterate_succ_apply, ← h.1.1]
    simpa only [eval_sum l h.1.2] using hi

end OMA.Sigma409

open OMA.Sigma409 in
theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  rintro _ hlo hhi _ _ ⟨m, rfl⟩
  have hm : 21 ≤ m := by nlinarith
  have hu : m ≤ 28 := by nlinarith
  interval_cases m
  · exact reaches [[(2,1),(3,2),(7,2)],[(2,1),(11,1),(101,1)]] _ (by decide +kernel)
  · exact reaches [[(2,3),(11,2)],[(2,1),(997,1)],[(41,1),(73,1)],[(13,1),(239,1)]] _ (by decide +kernel)
  · exact reaches [[(2,1),(23,2)],[(2,1),(829,1)],[(19,1),(131,1)],[(7,1),(13,1),(29,1)]] _ (by decide +kernel)
  · exact reaches [[(2,7),(3,2)],[(2,1),(1657,1)]] _ (by decide +kernel)
  · exact reaches [[(2,1),(5,4)],[(2,1),(1171,1)],[(5,1),(19,1),(37,1)],[(47,1),(97,1)]] _ (by decide +kernel)
  · exact reaches [[(2,3),(13,2)],[(2,3),(7,3)],[(7,1),(857,1)]] _ (by decide +kernel)
  · exact reaches [[(2,1),(3,6)],[(2,1),(11,1),(149,1)]] _ (by decide +kernel)
  · exact reaches [[(2,5),(7,2)],[(2,1),(5,1),(359,1)],[(11,1),(19,1),(31,1)],[(7,1),(1097,1)]] _ (by decide +kernel)
