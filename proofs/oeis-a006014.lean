import OMAStatements.S_oeis_a006014

namespace OMA.A006014
open S_oeis_a006014 Finset PowerSeries

private lemma first_size (n : ℕ) : (firstTable n).size = n + 1 := by
  induction n using firstTable.induct <;> simp [firstTable, *]

private lemma second_size (n : ℕ) : (secondTable n).size = n + 1 := by
  induction n <;> simp [secondTable, apply_ite Array.size, *]

private lemma table_get (T : ℕ → Array ℕ) (hs : ∀ n, (T n).size = n + 1)
    (hT : ∀ n, ∃ x, T (n + 1) = (T n).push x) (i n : ℕ) (h : i ≤ n) :
    (T n).getD i 0 = (T i).getD i 0 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    obtain ⟨x, hx⟩ := hT m
    rw [← ih, hx]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hs, show i ≠ m + 1 by omega]

private lemma first_get (n i : ℕ) (h : i ≤ n) : (firstTable n).getD i 0 = a006014 i :=
  table_get _ first_size (fun n => by cases n <;> exact ⟨_, rfl⟩) i n h

private lemma second_get (n i : ℕ) (h : i ≤ n) : (secondTable n).getD i 0 = a379818 i :=
  table_get _ second_size (fun n => by rw [secondTable]; split <;> exact ⟨_, rfl⟩) i n h

private lemma a_recur (n : ℕ) : a006014 (n + 2) = (n + 2) * a006014 (n + 1) +
    ∑ i ∈ range n, a006014 (i + 1) * a006014 (n - i) := by
  rw [a006014, firstTable]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos (by rw [first_size]),
    Option.getD_some, first_get _ _ le_rfl]
  exact congrArg _ <| sum_congr rfl fun i hi => by
    have := mem_range.1 hi
    rw [first_get, first_get] <;> omega

private lemma f_odd (k : ℕ) : a379818 (2 * k + 1) = a379818 k := by
  rw [← second_get (2 * k) k (by omega), a379818, secondTable]
  simp [Array.getElem_push, second_size, Nat.mul_add_div]

private lemma a025_dyadic (j k : ℕ) : a025480 (2 ^ j * (2 * k + 1) - 1) = k := by
  induction j with
  | zero => rw [a025480]; simp
  | succ j ih =>
    have : 0 < 2 ^ j * (2 * k + 1) := by positivity
    rw [a025480, pow_succ', mul_assoc, if_neg (by omega)]
    convert ih using 2
    omega

private lemma f_dyadic (j k : ℕ) : a379818 (2 ^ (j + 1) * (2 * k + 1)) =
    a379818 (2 ^ j * (2 * k + 1)) + a379818 (2 ^ j * (2 * k)) +
    a379818 (2 ^ j * (2 * (2 * k) + 1)) + a379818 k := by
  have hk := Nat.le_mul_of_pos_left (2 * k + 1) (Nat.two_pow_pos j)
  have hp := Nat.two_pow_pos j
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ j * (2 * k + 1) = m + 1 := ⟨_, (Nat.succ_pred (by positivity)).symm⟩
  have hv : (m + 1).factorization 2 = j := by
    rw [← hm, Nat.factorization_mul (by positivity) (by omega)]
    simp [Nat.prime_two.factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * k + 1 by omega)]
  have ha : a025480 m = k := by
    rw [show m = 2 ^ j * (2 * k + 1) - 1 by omega, a025_dyadic]
  rw [show 2 ^ (j + 1) * (2 * k + 1) = 2 * m + 1 + 1 by linear_combination 2 * hm,
    show 2 ^ j * (2 * k) = m + 1 - 2 ^ j from eq_tsub_of_add_eq (by linear_combination hm),
    show 2 ^ j * (2 * (2 * k) + 1) = 2 * m + 1 + 1 - 2 ^ j from
      eq_tsub_of_add_eq (by linear_combination 2 * hm), hm, a379818, secondTable]
  simp only [show (2 * m + 1 + 1) % 2 ≠ 1 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    if_false, hv, add_tsub_cancel_right, ha]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos (by rw [second_size]),
    Option.getD_some, second_get _ _ (by omega), second_get _ _ (by omega),
    second_get _ _ (by omega), second_get _ _ (by omega)]

private def dyad (k j : ℕ) : ℚ := a379818 (2 ^ j * k)

-- `S j u` is the binomial recursion for the two children of `k`, and is linear by construction.
private def S : ℕ → (ℕ → ℚ) →ₗ[ℚ] ℚ
  | 0 => .proj 0 + .proj 1
  | j + 1 => S j + S j ∘ₗ .funLeft ℚ ℚ Nat.succ + .proj 0

private lemma dyad_step (j k : ℕ) : dyad (2 * k) j + dyad (2 * k + 1) j = S j (dyad k) := by
  induction j generalizing k with
  | zero => simp [S, dyad, f_odd]; ring
  | succ j ih =>
    have h : LinearMap.funLeft ℚ ℚ Nat.succ (dyad k) = dyad (2 * k) := by
      funext i; simp [dyad, pow_succ, mul_assoc, LinearMap.funLeft_apply]
    have h' : dyad (2 * k) (j + 1) = dyad (2 * (2 * k)) j := by simp [dyad, pow_succ, mul_assoc]
    simp only [S, LinearMap.add_apply, LinearMap.comp_apply, h, ← ih, h', LinearMap.proj_apply]
    simp [dyad, f_dyadic]
    ring

private def step : Module.End ℚ (ℕ → ℚ) := .pi S

private def run (n : ℕ) (t : ℚ) : ℚ := (step ^ n) (t ^ ·) 0

private lemma S_geo (t : ℚ) (ht : t ≠ 0) (j : ℕ) :
    S j (t ^ ·) = (t + 1 + 1 / t) * (t + 1) ^ j - 1 / t := by
  induction j with
  | zero => simp [S]; field_simp; ring
  | succ j ih =>
    have h : LinearMap.funLeft ℚ ℚ Nat.succ (t ^ ·) = t • fun i => t ^ i := by
      funext i; exact pow_succ' t i
    simp [S, h, ih]
    field_simp
    ring

private lemma run_succ (n : ℕ) (t : ℚ) (ht : t ≠ 0) :
    run (n + 1) t = (t + 1 + 1 / t) * run n (t + 1) - 1 / t * run n 1 := by
  have h : step (t ^ ·) =
      (t + 1 + 1 / t) • (fun i => (t + 1) ^ i) - (1 / t) • fun i => (1 : ℚ) ^ i := by
    funext j; simp [step, S_geo t ht]
  simp [run, pow_succ, h]

private def q : ℕ → ℚ
  | 0 => 1
  | n + 1 => q n * (n ^ 2 + n + 1) / (n + 1)

private lemma run_expansion (n t : ℕ) : (t + 1) * q (t + 1) * run n (t + 1) =
    (t + 1 + n) * q (t + 1 + n) - ∑ i ∈ range n, q (t + 1 + i) * run (n - (i + 1)) 1 := by
  induction n generalizing t with
  | zero => simp [run]
  | succ n ih =>
    have h : (t + 1) * q (t + 1) * run (n + 1) (t + 1) =
        ((t + 1 : ℕ) + 1) * q (t + 1 + 1) * run n ((t + 1 : ℕ) + 1) - q (t + 1) * run n 1 := by
      rw [run_succ _ _ (by positivity), q.eq_2 (t + 1)]
      push_cast
      field_simp
    rw [h, ih, sum_range_succ']
    simp [add_assoc, add_comm 1]
    ring

private noncomputable def F : PowerSeries ℚ := mk (run · 1)

private lemma derivative_q : derivative ℚ (mk q) = mk q * F := by
  ext n
  have h := run_expansion n 0
  rw [coeff_derivative, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk q) * coeff j F), sum_range_succ']
  simp [F, show q 1 = 1 by norm_num [q], show q 0 = 1 from rfl, add_comm 1] at h ⊢
  linear_combination -h

private lemma theta (f : PowerSeries ℚ) (n : ℕ) : coeff n (X * derivative ℚ f) = n * coeff n f := by
  cases n <;> simp [coeff_succ_X_mul, coeff_derivative, mul_comm]

private lemma f_equation : F = 1 + X * (2 * F + X * derivative ℚ F + X * F * F) := by
  have h : derivative ℚ (mk q) = mk q + X * derivative ℚ (mk q) +
      X * derivative ℚ (X * derivative ℚ (mk q)) := by
    ext n
    simp only [map_add, theta, coeff_derivative, coeff_mk, q]
    field_simp
    ring
  simp only [derivative_q, Derivation.leibniz, smul_eq_mul, derivative_X] at h
  refine mul_left_cancel₀ (a := mk q) (fun h0 => ?_) (by linear_combination h)
  simpa [q] using congr(coeff 0 $h0)

private lemma run_recur (n : ℕ) : run (n + 1) 1 = (n + 2) * run n 1 +
    ∑ i ∈ range n, run i 1 * run (n - (i + 1)) 1 := by
  have h := congr(coeff (n + 1) $f_equation)
  simp [F, coeff_succ_X_mul, theta, two_mul] at h
  rw [h, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
  simp
  ring

private lemma a_eq_run (n : ℕ) : (a006014 (n + 1) : ℚ) = run n 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a006014, firstTable, run]
    | succ n =>
      rw [a_recur, run_recur, ← ih n (by omega)]
      push_cast
      congr 1
      exact sum_congr rfl fun i hi => by
        have := mem_range.1 hi
        rw [← ih i (by omega), ← ih (n - (i + 1)) (by omega), show n - (i + 1) + 1 = n - i by omega]

private lemma pair_sum (u : ℕ → ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (2 * n), u i = ∑ i ∈ range n, (u (2 * i) + u (2 * i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mul_add, sum_range_succ, ih, add_assoc]

private lemma prefix_run (n : ℕ) : (step ^ n) ((1 : ℚ) ^ ·) = ∑ k ∈ range (2 ^ n), dyad k := by
  induction n with
  | zero => funext j; simp [dyad, a379818, secondTable]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum, pow_succ', pair_sum]
    exact sum_congr rfl fun k _ => funext fun j => (dyad_step j k).symm

end OMA.A006014

open OMA.A006014 OMA.S_oeis_a006014 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a006014.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (a_eq_run m).trans (congrFun (prefix_run m) 0)
  simp [dyad] at h
  exact_mod_cast h
