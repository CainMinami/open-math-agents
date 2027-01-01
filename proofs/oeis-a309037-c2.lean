import OMAStatements.S_oeis_a309037_c2

open OMA.S_oeis_a309037_c2 PowerSeries

private def value : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 10 * value ds

private theorem carries (ds : List ℕ) (c : ℕ) : carry ds c = value ds + c := by
  induction ds generalizing c with
  | nil => simp [carry, value]
  | cons d ds ih =>
    rw [carry, ih, value]
    have := Nat.mod_add_div (d + c) 10
    omega

private theorem layer (ds : List ℕ) :
    value (ds.map (2 * ·) ++ [2]) = 2 * value ds + 2 * 10 ^ ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

private theorem width (n : ℕ) : (columns (n + 1)).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [columns, List.length_cons, List.length_append, List.length_map, ih]
    simp
    omega

private theorem step (n : ℕ) :
    a (n + 2) = 2 + 20 * a (n + 1) + 2 * 100 ^ (n + 1) := by
  unfold a
  rw [carries, carries, columns, value, layer, width, pow_succ, pow_mul]
  rw [show (10 : ℕ)^2 = 100 by rfl, pow_succ]
  ring

private theorem closed (n : ℕ) :
    (a (n+1) : ℚ) = (-80 - 15 * 20 ^ (n+1) + 19 * 100 ^ (n+1)) / 760 := by
  induction n with
  | zero =>
    rw [show a 1 = 2 by rfl]
    norm_num
  | succ n ih =>
    rw [step]
    push_cast
    rw [ih, pow_succ 20 (n+1), pow_succ 100 (n+1)]
    ring

private theorem recQ (n : ℕ) :
    (a (n+4) : ℚ) - 121 * a (n+3) + 2120 * a (n+2) - 2000 * a (n+1) = 0 := by
  rw [closed (n+3), closed (n+2), closed (n+1), closed n]
  simp only [pow_succ]
  ring

set_option maxHeartbeats 800000 in
private theorem gf (F : PowerSeries ℚ) (h : ∀ n, coeff n F = (a n : ℚ)) :
    F * ((1 - X) * (1 - 20 * X) * (1 - 100 * X)) =
      2 * X * (1 - 10 * X) * (1 + 10 * X) := by
  rw [show F * ((1 - X) * (1 - 20 * X) * (1 - 100 * X)) =
      F - C (121 : ℚ) * (F * X) + C (2120 : ℚ) * (F * X * X) -
        C (2000 : ℚ) * (F * X * X * X) by simp only [map_ofNat]; ring,
      show (2 : PowerSeries ℚ) * X * (1 - 10 * X) * (1 + 10 * X) =
        C (2 : ℚ) * (1 * X) - C (200 : ℚ) * (1 * X * X * X) by simp only [map_ofNat]; ring]
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp only [map_sub, map_add, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X,
      h, coeff_one, Nat.succ_ne_zero, if_false, if_true]
  · norm_num [show a 0 = 0 by rfl]
  · norm_num [show a 0 = 0 by rfl, show a 1 = 2 by rfl]
  · norm_num [show a 0 = 0 by rfl, show a 1 = 2 by rfl, show a 2 = 242 by rfl]
  · norm_num [show a 0 = 0 by rfl, show a 1 = 2 by rfl, show a 2 = 242 by rfl,
      show a 3 = 24842 by rfl]
  · rw [mul_zero, mul_zero, sub_zero]
    exact recQ n

theorem OMA.solution : type_of% @OMA.S_oeis_a309037_c2.main := by
  refine ⟨gf _ (fun n => coeff_mk n _), ?_, ?_⟩
  · rintro (_ | n) hn
    · omega
    rw [closed, pow_add (5 : ℚ) 1, show (20 : ℚ) = 4 * 5 by norm_num, mul_pow]
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have e : (a (k+4) : ℚ) = 121 * a (k+3) - 2120 * a (k+2) + 2000 * a (k+1) := by
      linarith only [recQ k]
    simp only [show k+4-2 = k+2 by omega, show k+4-3 = k+1 by omega,
      show k+4-1 = k+3 by omega]
    exact_mod_cast e
