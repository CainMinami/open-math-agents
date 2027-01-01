import OMAReductions.R_mse_2021539_R2

-- Step mse-2021539.R2.H1: hypothesis H1 of reduction mse-2021539.R2
-- Credit: @chrisneeley
-- H1 := ∀ n A : ℕ, 0 < n → 0 < A →   n.centralBinom / Nat.gcd n.centralBinom (n.factorial ^ 2 * A) =     ∏ p ∈ (Ioc n (2*n)).filter (fun p => p.Prime ∧ ¬ p ∣ A), p

theorem OMA.solution : OMA.R_mse_2021539_R2.H1 :=
  OMA.R_mse_2021539_R2.strip

