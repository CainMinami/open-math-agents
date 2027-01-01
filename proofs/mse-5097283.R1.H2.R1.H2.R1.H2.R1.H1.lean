import OMAReductions.R_mse_5097283_R1_H2_R1_H2_R1_H2_R1

namespace OMA.Residue5097283

def good (n : ℕ) : Bool :=
  let b := 2 ^ (n + 1)
  let r := 3 ^ (n + 1) % b
  decide (b ≤ 3*r → 3*r < 2*b → 3^(n+1) ≤ (2*b-3*r)*b)

-- Split intervals dyadically to keep the kernel stack shallow.
def verify : ℕ → ℕ → Bool
  | 0, a => good a
  | k+1, a => verify k a && verify k (a + 2^k)

lemma verified {n : ℕ} (a k : ℕ) (lo : a ≤ n) (hi : n < a + 2^k)
    (h : verify k a = true) : good n = true := by
  induction k generalizing a with
  | zero =>
    simp at hi
    rwa [show n = a by omega]
  | succ k ih =>
    rw [verify, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hc : n < a + 2^k
    · exact ih a lo hc h.1
    · exact ih _ (by omega) (by omega) h.2

end OMA.Residue5097283

open OMA.Residue5097283 in
theorem OMA.solution : OMA.R_mse_5097283_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu
  exact of_decide_eq_true (verified 6002 13 hn (by norm_num; omega) (by decide +kernel))
