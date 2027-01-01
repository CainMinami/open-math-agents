import OMAStatements.S_oeis_a216151_c2
open OMA.S_oeis_a216151_c2
namespace CompareSeq

def P (x k : ℕ) := ∏ i : Fin (k+2), seq x (i+1)
def S (x k : ℕ) := ∑ i : Fin (k+2), seq x (i+1)

lemma stepP (x k : ℕ) : P x (k+1) = P x k * (P x k * S x k) := by
  unfold P S
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [seq.eq_4]

lemma stepS (x k : ℕ) : S x (k+1) = (P x k + 1) * S x k := by
  unfold S P
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [seq.eq_4, add_mul, one_mul, add_comm]

def T (x k : ℕ) := P x k * S x k

lemma stepT (x k : ℕ) : T x (k+1) = (P x k + 1) * T x k * T x k := by
  unfold T
  rw [stepP, stepS]
  ring

lemma combine {i j a b c d : ℕ} (h : 2^i * a ≤ b) (g : 2^j * c ≤ d) :
    2^(i+j) * (a*c) ≤ b*d := by
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul h g

lemma upper {i j a b c d : ℕ} (h : b ≤ 2^i * a) (g : d ≤ 2^j * c) :
    b*d ≤ 2^(i+j) * (a*c) := by
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul h g

open Nat (fib)

lemma initP (x : ℕ) : P x 0 = x := by
  change (∏ i : Fin 2, seq x (i+1)) = x
  rw [Fin.prod_univ_two]
  change seq x 1 * seq x 2 = x
  simp [seq]

lemma initS (x : ℕ) : S x 0 = 1+x := by
  change (∑ i : Fin 2, seq x (i+1)) = 1+x
  rw [Fin.sum_univ_two]
  change seq x 1 + seq x 2 = 1+x
  simp [seq]

lemma fib3 (n : ℕ) : fib (n+3) = fib n + fib (n+1) + fib (n+1) := by
  rw [show n+3 = n+1+2 by omega, Nat.fib_add_two, @Nat.fib_add_two n, add_comm]

lemma bounds (k : ℕ) :
    0 < P 1 k ∧ 0 < T 1 k ∧
    2^(fib (2*k)+1) * P 1 k ≤ P 2 k ∧
    2^fib (2*k+1) * T 1 k ≤ T 2 k ∧
    P 2 k ≤ 2^fib (2*k+2) * P 1 k ∧
    T 2 k ≤ 2^fib (2*k+3) * T 1 k := by
  induction k with
  | zero => norm_num [T, initP, initS, Nat.fib]
  | succ k ih =>
    obtain ⟨hp, ht, lp, lt, up, ut⟩ := ih
    have l : 2^fib (2*k) * (P 1 k + 1) ≤ P 2 k + 1 := by
      have h := Nat.mul_le_mul_left (2^fib (2*k)) (show P 1 k + 1 ≤ 2 * P 1 k by omega)
      rw [pow_succ, mul_assoc] at lp
      omega
    have u : P 2 k + 1 ≤ 2^fib (2*k+2) * (P 1 k + 1) := by
      rw [mul_add, mul_one]
      have h : 0 < 2^fib (2*k+2) := by positivity
      omega
    rw [stepT, stepT, stepP, stepP]
    change 0 < P 1 k * T 1 k ∧ _
    refine ⟨Nat.mul_pos hp ht, by positivity, ?_, ?_, ?_, ?_⟩
    · rw [show fib (2*(k+1))+1 = fib (2*k)+1 + fib (2*k+1) by
        rw [mul_add, mul_one, Nat.fib_add_two]; omega]
      exact combine lp lt
    · rw [show fib (2*(k+1)+1) = fib (2*k)+fib (2*k+1)+fib (2*k+1) by
        rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, Nat.fib_add_two,
          @Nat.fib_add_two (2*k)]; omega]
      exact combine (combine l lt) lt
    · rw [show fib (2*(k+1)+2) = fib (2*k+2)+fib (2*k+3) by
        rw [mul_add, mul_one, @Nat.fib_add_two (2*k+2)]]
      exact upper up ut
    · rw [show fib (2*(k+1)+3) = fib (2*k+2)+fib (2*k+3)+fib (2*k+3) by
        rw [show 2*(k+1)+3 = (2*k+2)+3 by omega]
        exact fib3 (2*k+2)]
      exact upper (upper u ut) ut

lemma term (x k : ℕ) : seq x (k+3) = T x k := seq.eq_4 x k

end CompareSeq
open CompareSeq

theorem OMA.solution : type_of% @OMA.S_oeis_a216151_c2.main := by
  unfold a b
  constructor
  · intro n hn
    by_cases h : n = 2
    · subst n
      norm_num [seq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [add_comm, term, term]
    obtain ⟨_, ht, _, lt, _, _⟩ := bounds k
    have hf : 0 < Nat.fib (2*k+1) := Nat.fib_pos.mpr (by omega)
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left ht (one_lt_pow₀ (by decide) hf.ne')) lt
  · intro k
    rw [term, term]
    obtain ⟨_, _, _, l, _, u⟩ := bounds k
    exact ⟨l, u⟩
