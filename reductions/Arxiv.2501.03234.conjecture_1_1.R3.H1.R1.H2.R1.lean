import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2501.03234v1, Berndt, Bhat, Meyer, Xie and Zaharescu
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4fd7385b4e07e66b5e6a6f003c4d5a83f3060cf/reductions/Arxiv.2501.03234.conjecture_1_1.R3.H1.R1.lean
/-
Use @BeiningWu's row and triangle identities. Instead of summing a
quadratic-size residue matrix, evaluate one Euclidean chain per row.
The recursion extracts the quotient, then transposes a lattice rectangle
with no points on its dividing line. The modulus decreases from m to
a % m. We prove the recurrence and its uniqueness on the relevant domain.
The remaining estimate is a strict mean bound for these chain values.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1_H2_R1
open Finset OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1

/-- Twice the partial floor sum obeys a signed Euclidean recursion. -/
def H1 : Prop :=
  let F (m a n : ℕ) := 2 * ∑ i ∈ Ico 1 (n+1), ((a*i/m : ℕ) : ℤ)
  ∀ m a n : ℕ, n < m → Nat.Coprime a m →
      let r := a % m
      let b := r * n / m
      F m a n = ((a/m : ℕ) : ℤ)*n*((n:ℤ)+1) +
        (if r = 0 then 0 else 2*(n:ℤ)*b - F r m b)

/-- A single sum with one Euclidean chain per numerator. -/
def H2 : Prop :=
  ∀ F : ℕ → ℕ → ℕ → ℤ,
    (∀ m a n : ℕ, n < m → Nat.Coprime a m →
      let r := a % m
      let b := r * n / m
      F m a n = ((a/m : ℕ) : ℤ)*n*((n:ℤ)+1) +
        (if r = 0 then 0 else 2*(n:ℤ)*b - F r m b)) →
    ∀ n : ℕ, (2*n+1).Prime → 250000 ≤ 2*n+1 →
      4 * (∑ s ∈ Ico 1 (n+1), F (2*n+1) (2*s) n) < (n:ℤ)^2*(2*n-1)

theorem countBelow {m X t : ℕ} (hm : 0 < m) (ht : X/m ≤ t) :
    (∑ j ∈ Ico 1 (t+1), if m*j ≤ X then (1:ℤ) else 0) = ((X/m : ℕ) : ℤ) := by
  have eq : (Ico 1 (t+1)).filter (fun j => m*j ≤ X) = Ico 1 (X/m+1) := by
    ext j
    rw [mem_filter,mem_Ico,mem_Ico,mul_comm m j,← Nat.le_div_iff_mul_le hm]
    omega
  rw [← sum_filter,eq]
  simp

theorem rectangle {m r n : ℕ} (hn : n < m) (hr : 0 < r) (cop : Nat.Coprime m r) :
    let b := r*n/m
    (∑ i ∈ Ico 1 (n+1), ((r*i/m : ℕ) : ℤ)) +
      (∑ j ∈ Ico 1 (b+1), ((m*j/r : ℕ) : ℤ)) = (n:ℤ)*b := by
  intro b
  have hm : 0 < m := by omega
  have row (i : ℕ) (hi : i ∈ Ico 1 (n+1)) :
      ((r*i/m : ℕ) : ℤ) = ∑ j ∈ Ico 1 (b+1), if m*j ≤ r*i then (1:ℤ) else 0 :=
    (countBelow hm (Nat.div_le_div_right (Nat.mul_le_mul_left r
      (Nat.le_of_lt_succ (mem_Ico.mp hi).2)))).symm
  have col (j : ℕ) (hj : j ∈ Ico 1 (b+1)) :
      ((m*j/r : ℕ) : ℤ) = ∑ i ∈ Ico 1 (n+1), if r*i ≤ m*j then (1:ℤ) else 0 := by
    have le : j ≤ r*n/m := Nat.le_of_lt_succ (mem_Ico.mp hj).2
    have lo := (Nat.le_div_iff_mul_le hm).mp le
    rw [mul_comm j m] at lo
    exact (countBelow hr ((Nat.div_le_div_right lo).trans
      (by rw [Nat.mul_div_cancel_left _ hr]))).symm
  rw [sum_congr rfl row, sum_congr rfl col, sum_comm (s := Ico 1 (b+1)), ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ Ico 1 (n+1), ∑ _j ∈ Ico 1 (b+1), (1:ℤ) := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      have ne : m*j ≠ r*i := by
        intro e
        have dvd := cop.dvd_of_dvd_mul_left (show m ∣ r*i from ⟨j,e.symm⟩)
        have h := mem_Ico.mp hi
        have := Nat.le_of_dvd h.1 dvd
        omega
      split_ifs <;> omega
    _ = _ := by simp

theorem cop_mod {a m : ℕ} (h : Nat.Coprime a m) : Nat.Coprime m (a%m) := by
  rw [Nat.coprime_comm]
  change Nat.gcd (a%m) m = 1
  rw [← Nat.gcd_rec]
  exact h.symm

theorem recurrence : H1 := by
  intro m a n hn h
  let r := a%m
  have hm : 0 < m := by omega
  have split (i : ℕ) :
      ((a*i/m : ℕ):ℤ) = ((a/m : ℕ):ℤ)*i + ((r*i/m : ℕ):ℤ) := by
    have eq : a*i = r*i + m*(a/m*i) := by
      calc
        _ = (r+m*(a/m))*i := by rw [show r+m*(a/m) = a from Nat.mod_add_div a m]
        _ = _ := by ring
    rw [eq,Nat.add_mul_div_left _ _ hm]
    push_cast
    ring
  dsimp only
  simp_rw [split]
  rw [sum_add_distrib,← mul_sum]
  have total := nat_total n
  by_cases hz : r = 0
  · rw [if_pos hz]
    simp only [hz,zero_mul,Nat.zero_div,Nat.cast_zero,sum_const_zero,add_zero]
    linear_combination ((a/m : ℕ):ℤ)*total
  · rw [if_neg hz]
    have eq := rectangle hn (Nat.pos_of_ne_zero hz) (cop_mod h)
    dsimp only at eq
    linear_combination ((a/m : ℕ):ℤ)*total + 2*eq

theorem unique_chain (F : ℕ → ℕ → ℕ → ℤ)
    (rule : ∀ m a n : ℕ, n < m → Nat.Coprime a m →
      let r := a % m
      let b := r * n / m
      F m a n = ((a/m : ℕ) : ℤ)*n*((n:ℤ)+1) +
        (if r = 0 then 0 else 2*(n:ℤ)*b - F r m b)) (m a n : ℕ)
    (hn : n < m) (cop : Nat.Coprime a m) :
    F m a n = 2 * ∑ i ∈ Ico 1 (n+1), ((a*i/m : ℕ) : ℤ) := by
  induction m using Nat.strong_induction_on generalizing a n with
  | h m ih =>
    have step := recurrence m a n hn cop
    dsimp only at step
    rw [rule m a n hn cop,step]
    by_cases hz : a%m = 0
    · simp [hz]
    · have hm : 0 < m := by omega
      have small : a%m * n / m < a%m :=
        (Nat.div_lt_iff_lt_mul hm).mpr
          (Nat.mul_lt_mul_of_pos_left hn (Nat.pos_of_ne_zero hz))
      rw [ih (a%m) (Nat.mod_lt _ hm) m _ small (cop_mod cop)]

theorem row_identity {n : ℕ} (hp : (2*n+1).Prime) :
    let F (m a t : ℕ) := 2 * ∑ i ∈ Ico 1 (t+1), ((a*i/m : ℕ) : ℤ)
    2 * (∑ s ∈ Ico 1 (n+1), (∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s))) + n =
      (n:ℤ)^2*(2*n-1) - 4 * (∑ s ∈ Ico 1 (n+1), F (2*n+1) (2*s) n) := by
  have row (s : ℕ) (hs : s ∈ Ico 1 (n+1)) :
      (∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s)) =
        ((2*n+1:ℕ):ℤ) * ((s:ℤ)-1) -
        2 * (2 * ∑ i ∈ Ico 1 (n+1), ((2*s*i/(2*n+1) : ℕ) : ℤ)) := by
    rw [lower_half_floor hp hs]
    simp_rw [show ∀ i : ℕ, 2*i*s = 2*s*i by intro i; ring]
    ring
  dsimp only
  rw [sum_congr rfl row,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
    sum_const,Nat.card_Ico,Nat.add_sub_cancel]
  push_cast
  simp only [nsmul_eq_mul,mul_one]
  linear_combination (2*(n:ℤ)+1)*nat_total n

theorem positive_iff {n : ℕ} (hp : (2*n+1).Prime) :
    (0 < 2 * (∑ s ∈ Ico 1 (n+1), (∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s))) + (n:ℤ)) ↔
    (n:ℤ)^2 * (4*((2*n+1:ℕ):ℤ)+1) <
      8 * (∑ s ∈ Ico 1 (n+1), ((2*s*s%(2*n+1) : ℕ) : ℤ)) +
      16 * ∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 s, ((2*i*s%(2*n+1) : ℕ) : ℤ) := by
  have pos : (0:ℤ) < ((2*n+1:ℕ):ℤ) := by positivity
  rw [← mul_pos_iff_of_pos_left pos, all_residue hp, sub_pos]
  have fold := fold_square (fun i s => ((2*i*s%(2*n+1) : ℕ) : ℤ))
    (fun i s => by rw [show 2*i*s = 2*s*i by ring]) n
  rw [fold,mul_add (8:ℤ),← mul_assoc (8:ℤ) 2,show (8:ℤ)*2 = 16 by norm_num]

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1.H2 := by
  intro recurs estimate n hp large
  apply (positive_iff hp).mp
  rw [row_identity hp]
  exact sub_pos.mpr (estimate _ recurs n hp large)

theorem necessary (h : OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1.H2) : H2 := by
  intro F rule n hp large
  have pos := (positive_iff hp).mpr (h n hp large)
  rw [row_identity hp,sub_pos] at pos
  have agree (s : ℕ) (hs : s ∈ Ico 1 (n+1)) :
      F (2*n+1) (2*s) n = 2 * ∑ i ∈ Ico 1 (n+1), ((2*s*i/(2*n+1) : ℕ) : ℤ) := by
    apply unique_chain F rule _ _ _ (by omega)
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    have := mem_Ico.mp hs
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [sum_congr rfl agree]
  exact pos

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1_H2_R1
