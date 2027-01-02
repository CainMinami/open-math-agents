import OMAStatements.S_mo_161705_c2

open Polynomial OMA.S_mo_161705_c2

namespace CyclotomicLog

lemma refineU {n m : ℕ} (h : n ∣ m) : u n ∣ u m := by
  obtain ⟨t, rfl⟩ := h
  unfold u
  rw [pow_mul]
  exact one_sub_dvd_one_sub_pow _ _

lemma upper (j n : ℕ) (h : ∀ i : ℕ, 0 < i → i ≤ j → i ∣ n) :
    habiro j ∣ u n ^ j := by
  induction j with
  | zero => simp [habiro]
  | succ j ih =>
    rw [habiro, pow_succ]
    change habiro j * u (j + 1) ∣ u n ^ j * u n
    have h₁ : habiro j ∣ u n ^ j := ih fun i hi hij => h i hi (Nat.le.step hij)
    have h₂ : u (j + 1) ∣ u n := refineU (h (j+1) (Nat.succ_pos j) le_rfl)
    exact mul_dvd_mul h₁ h₂

lemma grows {i j : ℕ} (h : i ≤ j) : habiro i ∣ habiro j := by
  induction h with
  | refl => exact dvd_refl (habiro i)
  | step h ih =>
    rw [habiro]
    exact ih.trans (dvd_mul_right _ _)

lemma lower {n : ℕ} (hn : 0 < n) (k : ℕ) : u n ^ k ∣ habiro (n * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : n * (k + 1) = (n * k + (n - 1)) + 1 := by rw [Nat.mul_succ]; omega
    have d : u n ∣ u ((n * k + (n - 1)) + 1) := refineU (e ▸ dvd_mul_right n (k+1))
    rw [e, habiro, pow_succ]
    exact mul_dvd_mul (ih.trans (grows (Nat.le_add_right _ _))) d

lemma invert {n : ℕ} (hn : 0 < n) (k : ℕ) :
    C (((n : ℚ) * (k + 1 : ℕ))⁻¹) * C ((n : ℚ) * (k + 1 : ℕ)) = (1 : ℚ[X]) := by
  rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]

lemma diff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    X * derivative (u n ^ (k + 1)) =
      C ((n : ℚ) * (k + 1 : ℕ)) * u n ^ k * (u n - 1) := by
  have hx : (X : ℚ[X]) ^ (n - 1) * X = X ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [derivative_pow, Nat.add_sub_cancel, map_mul]
  unfold u
  rw [map_sub, derivative_one, derivative_X_pow]
  linear_combination -C ((k + 1 : ℕ) : ℚ) * C (n : ℚ) * (1 - X ^ n) ^ k * hx

lemma formula {n : ℕ} (hn : 0 < n) (k : ℕ) :
    X * derivative (logarithm n k) = 1 - u n ^ k := by
  induction k with
  | zero => simp [logarithm]
  | succ k ih =>
    rw [logarithm, map_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      mul_sub, ih, mul_left_comm X, diff hn, pow_succ]
    linear_combination -u n ^ k * (u n - 1) * invert hn k

lemma vanishes (n k : ℕ) : u n ∣ logarithm n k := by
  induction k with
  | zero => simp [logarithm]
  | succ k ih =>
    rw [logarithm]
    exact dvd_sub ih (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)

lemma rigidity {n : ℕ} (hn : 0 < n) (k : ℕ) (p : ℚ[X])
    (hp : u n ∣ p) (hd : u n ^ k ∣ X * derivative p) :
    u n ^ (k + 1) ∣ p := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    obtain ⟨g, rfl⟩ := ih ((pow_dvd_pow (u n) (Nat.le_succ k)).trans hd)
    rw [derivative_mul, mul_add, ← mul_assoc, diff hn] at hd
    have h := (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right (u n ^ (k+1))
      (derivative g)) X)).mp hd
    let a := (n : ℚ) * (k + 1 : ℕ)
    have h' : u n ^ k * u n ∣ u n ^ k * (C a * (u n - 1) * g) := by
      rw [← pow_succ]
      convert h using 1
      unfold a
      ring
    have hu : u n ≠ 0 := by
      unfold u
      exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (by
        simpa using X_pow_sub_C_ne_zero hn (1 : ℚ))))
    have h'' := (mul_dvd_mul_iff_left (pow_ne_zero k hu)).mp h'
    have hg : u n ∣ g := by
      have hz := dvd_mul_of_dvd_left h'' (C a⁻¹)
      have he : C a * (u n - 1) * g * C a⁻¹ = u n * g - g := by
        have ha : C a⁻¹ * C a = (1 : ℚ[X]) := invert hn k
        linear_combination (u n - 1) * g * ha
      rw [he] at hz
      exact (dvd_sub_right (dvd_mul_right _ _)).mp hz
    rw [pow_succ (u n) (k+1)]
    exact mul_dvd_mul (dvd_refl _) hg

lemma compareLogs {n k : ℕ} (hn : 0 < n) (p : ℚ[X])
    (hp : u n ∣ p) (hd : u n ^ k ∣ X * derivative p - 1) :
    u n ^ (k + 1) ∣ p - logarithm n k := by
  apply rigidity hn k _ (dvd_sub hp (vanishes n k))
  rw [map_sub, mul_sub, formula hn, show X * derivative p - (1 - u n ^ k) = X * derivative p - 1 + u n ^ k by ring]
  exact dvd_add hd (dvd_refl _)

lemma errorTerm {n : ℕ} (hn : 0 < n) (k : ℕ) :
    u n ^ k ∣ X * derivative (logarithm n k) - 1 := by
  rw [formula hn, sub_right_comm, sub_self, zero_sub]
  exact dvd_neg.mpr (dvd_refl _)

end CyclotomicLog

open CyclotomicLog

theorem OMA.solution : type_of% @OMA.S_mo_161705_c2.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact ⟨j.factorial, j, Nat.factorial_pos _,
      (upper j _ fun _ hi hij => Nat.dvd_factorial hi hij).trans
        (pow_dvd_pow _ (Nat.le_succ j))⟩
  · intro n k hn
    exact ⟨_, lower hn (k+1)⟩
  · intro n m k l hn hm hnm hkl
    apply compareLogs hn _ ((refineU hnm).trans (vanishes m l))
    exact (pow_dvd_pow_of_dvd (refineU hnm) k).trans
      ((pow_dvd_pow _ hkl).trans (errorTerm hm l))
  · exact fun n k hn => ⟨vanishes n k, errorTerm hn k⟩
  · intro f hf n k hn
    exact compareLogs hn _ (hf.2 n k hn).1 (hf.2 n k hn).2
