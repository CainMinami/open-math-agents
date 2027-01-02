import OMAStatements.S_oeis_a191309_c2
import Mathlib

namespace OMA.P_oeis_a191309_c2

open OMA.S_oeis_a191309_c2 PowerSeries Classical

/-- All step lists of length `n`. -/
def ws : ℕ → Finset (List Step)
  | 0 => {[]}
  | n + 1 => (({.U, .H, .D} : Finset Step) ×ˢ ws n).image fun x => x.1 :: x.2

lemma mem_ws : ∀ n p, p ∈ ws n ↔ p.length = n
  | 0, p => by simp [ws]
  | n + 1, [] => by simp [ws]
  | n + 1, x :: p => by cases x <;> simp [ws, mem_ws n p]

/-- The sum of `f` over all step lists of length `n`. -/
def W (f : List Step → ℕ) (n : ℕ) : ℕ := ∑ p ∈ ws n, f p

lemma W_succ (f : List Step → ℕ) (n : ℕ) : W f (n + 1) =
    W (fun p => f (.U :: p)) n + W (fun p => f (.H :: p)) n + W (fun p => f (.D :: p)) n := by
  rw [W, ws, Finset.sum_image fun a _ b _ h => by simpa [Prod.ext_iff] using h, Finset.sum_product]
  simp [W, add_assoc]

lemma W_zero (f : List Step → ℕ) : W f 0 = f [] := Finset.sum_singleton _ _

lemma Wz (n : ℕ) : W (fun _ => 0) n = 0 := Finset.sum_const_zero

/-- The number of dispersed paths of length `m` from height `h`. -/
noncomputable def cD (m h : ℕ) : ℕ := W (fun p => if IsDispersed h p then 1 else 0) m

/-- The total number of peaks at height at least 2. -/
noncomputable def t (m h : ℕ) : ℕ := W (fun p => if IsDispersed h p then peaks2 h p else 0) m

/-- The same for the paths that start with an up step. -/
noncomputable def tU (m h : ℕ) : ℕ :=
  W (fun p => if IsDispersed h (.U :: p) then peaks2 h (.U :: p) else 0) m

lemma a_eq_t (n : ℕ) : a n = t n 0 := by
  rw [t, W, ← Finset.sum_filter, ← finsum_mem_coe_finset, a]
  exact finsum_mem_congr (by ext; simp [mem_ws]) fun _ _ => rfl

lemma t0 (h : ℕ) : t 0 h = 0 := by simp [t, W_zero, peaks2]

lemma tU0 (h : ℕ) : tU 0 h = 0 := by simp [tU, W_zero, IsDispersed]

lemma t_succ (m h : ℕ) : t (m + 1) h = tU m h + (if h = 0 then t m 0 else 0) +
    (if h = 0 then 0 else t m (h - 1)) := by
  rw [t, W_succ]
  cases h <;> simp [t, tU, W, IsDispersed, peaks2] <;> rfl

lemma tU_succ (m h : ℕ) : tU (m + 1) h = t (m + 1) (h + 1) + (if 1 ≤ h then cD m h else 0) := by
  rw [tU, W_succ, t_succ]
  by_cases h1 : 1 ≤ h <;>
    simp [h1, tU, t, cD, W, IsDispersed, peaks2, ite_add_zero, Finset.sum_add_distrib] <;> ring

noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := mk fun m => (cD m h : ℚ)

noncomputable def T (h : ℕ) : ℚ⟦X⟧ := mk fun m => (t m h : ℚ)

lemma Φ0 : Φ 0 = 1 + X * (Φ 1 + Φ 0) := by
  ext (_|m) <;> simp [Φ, cD, W_succ, W_zero, Wz, IsDispersed] <;> rfl

lemma Φs (h : ℕ) : Φ (h + 1) = X * (Φ (h + 2) + Φ h) := by
  ext (_|m) <;> simp [Φ, cD, W_succ, W_zero, Wz, IsDispersed] <;> rfl

lemma T0 : T 0 = X * (T 1 + T 0) := by
  ext (_|_|m) <;> simp [T, t_succ, tU_succ, t0, tU0]

lemma Ts (h : ℕ) : T (h + 1) = X * (T (h + 2) + T h + X * Φ (h + 1)) := by
  ext (_|_|m) <;> simp [T, Φ, t_succ, tU_succ, t0, tU0] <;> ring

lemma uniq (D : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * (D 1 + D 0))
    (hs : ∀ h, D (h + 1) = X * (D (h + 2) + D h)) (h : ℕ) : D h = 0 := by
  have hd : ∀ n h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rintro (_|h)
      on_goal 1 => rw [h0]
      on_goal 2 => rw [hs]
      all_goals
        rw [pow_succ']
        exact mul_dvd_mul_left _ (dvd_add (ih _) (ih _))
  ext n
  simpa using X_pow_dvd_iff.1 (hd (n + 1) h) n n.lt_succ_self

lemma S_sq : S ^ 2 = 1 - 4 * X ^ 2 := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_mul,
    ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  exact add_sub_cancel _ _

lemma S_const : constantCoeff S = 1 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have h := constantCoeff_subst_eq_zero (a := R - 1) (show constantCoeff (R - 1) = 0 by simp [R])
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  rw [← coe_substAlgHom u, map_sub, map_one, coe_substAlgHom, map_sub, map_one, sub_eq_zero] at h
  exact h

noncomputable def mu : ℚ⟦X⟧ := mk fun n => -coeff (n + 1) S / 2

lemma S_eq : S = 1 - 2 * (X * mu) := by
  ext (_|n)
  · simp [S_const]
  · simp [mu, ← map_ofNat C, coeff_C_mul]
    ring

lemma mu_quad : X * mu ^ 2 - mu + X = 0 := by
  have h := S_sq
  rw [S_eq] at h
  refine mul_left_cancel₀ (a := 4 * X) (by simp [← map_ofNat C, X_ne_zero]) ?_
  linear_combination h

lemma mu0 : constantCoeff mu = 0 := by simpa using congrArg constantCoeff mu_quad

noncomputable def K : ℚ⟦X⟧ := (1 - X - X * mu)⁻¹

lemma hK : (1 - X - X * mu) * K = 1 := PowerSeries.mul_inv_cancel _ (by simp)

noncomputable def Iv : ℚ⟦X⟧ := (1 - mu ^ 2)⁻¹

lemma hI : (1 - mu ^ 2) * Iv = 1 := PowerSeries.mul_inv_cancel _ (by simp [mu0])

noncomputable def β : ℚ⟦X⟧ := X * K * mu * Iv

noncomputable def α : ℚ⟦X⟧ := X * mu * K * β

lemma Φ_eq (h : ℕ) : Φ h = K * mu ^ h :=
  sub_eq_zero.1 <| uniq (fun h => Φ h - K * mu ^ h) (by linear_combination Φ0 - hK)
    (fun k => by linear_combination Φs k + K * mu ^ k * mu_quad) h

lemma T_eq (h : ℕ) : T h = (α + β * h) * mu ^ h :=
  sub_eq_zero.1 <| uniq (fun h => T h - (α + β * h) * mu ^ h)
    (by
      unfold α
      push_cast
      linear_combination T0 - X * mu * β * hK)
    (fun k => by
      have e := Ts k
      rw [Φ_eq] at e
      unfold β
      push_cast
      linear_combination e + mu ^ k * (α + X * K * mu * Iv * (k + 1)) * mu_quad
        - mu ^ k * X ^ 2 * K * mu * hI) h

lemma rel : (2 * ((1 - 2 * X) * α) + 1) * S = 1 - 2 * X ^ 2 := by
  rw [S_eq]
  unfold α β
  linear_combination
    (2 * X - 2 * X ^ 2 * mu ^ 2 * (X + (1 - 2 * X) * mu - X * mu ^ 2) * K ^ 2 * Iv) * mu_quad
      + 2 * X ^ 2 * mu ^ 2 * ((1 - X - X * mu) * K) ^ 2 * hI
      + 2 * X ^ 2 * mu ^ 2 * ((1 - X - X * mu) * K + 1) * hK

lemma G_eq : G = α := by
  rw [G, eq_comm, eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])]
  linear_combination (1 - 2 * X) * S * rel - (1 - 2 * X) * (2 * (1 - 2 * X) * α + 1) * S_sq

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [G_eq, a_eq_t, show α = T 0 by simp [T_eq]]
  simp [T]

lemma E (g : ℚ⟦X⟧) (r : (2 * g + 1) * S = 1 - 2 * X ^ 2) (m : ℕ) :
    ((m : ℚ) + 2) * (m - 2) * coeff (m + 2) g = 4 * (m * (m - 1)) * coeff m g := by
  have r' := congrArg (d⁄dX ℚ) r
  have s := congrArg (d⁄dX ℚ) S_sq
  simp [pow_two, ← map_ofNat C] at r' s
  simp only [map_ofNat] at r' s
  have q : 4 * (d⁄dX ℚ g * S ^ 3) = 16 * X ^ 3 := by
    linear_combination 2 * S ^ 2 * r' - 2 * S * d⁄dX ℚ S * r - 8 * X * S_sq - (1 - 2 * X ^ 2) * s
  have q' := congrArg (d⁄dX ℚ) q
  simp [pow_succ, ← map_ofNat C] at q'
  simp only [map_ofNat] at q'
  have o : X * (1 - 4 * X ^ 2) * d⁄dX ℚ (d⁄dX ℚ g) = 3 * d⁄dX ℚ g := by
    refine mul_left_cancel₀ (a := 4 * S ^ 3)
      (ne_of_apply_ne constantCoeff (by simp [S_const, map_ofNat])) ?_
    linear_combination X * (1 - 4 * X ^ 2) * q' + (12 * X ^ 2 - 3) * q
      - 6 * X * (1 - 4 * X ^ 2) * d⁄dX ℚ g * S * s - 48 * X ^ 2 * d⁄dX ℚ g * S * S_sq
  have c : ∀ (f : ℚ⟦X⟧) n, coeff n (X * d⁄dX ℚ f) = coeff n f * n := fun f n => by
    cases n <;> simp [coeff_derivative]
  have h := congrArg (coeff (m + 2)) (show X * d⁄dX ℚ (X * d⁄dX ℚ g) - 4 * (X * d⁄dX ℚ g) =
      X ^ 2 * (4 * (X * d⁄dX ℚ (X * d⁄dX ℚ g) - X * d⁄dX ℚ g)) by
    simp
    linear_combination X * o)
  simp only [map_sub, c, ← map_ofNat C, coeff_C_mul, coeff_X_pow_mul] at h
  push_cast at h
  linear_combination h

theorem core_result : type_of% @main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have b (m : ℕ) : coeff (m + 1) ((1 - 2 * X) * α) = (a (m + 1) - 2 * a m : ℚ) := by
    simp [← G_eq, sub_mul, mul_assoc, ← map_ofNat C, coeff_C_mul, a_eq_coeff]
  have e1 := E _ rel (k + 2)
  have e2 := E _ rel (k + 1)
  simp only [b] at e1 e2
  simp only [Nat.reduceSubDiff]
  push_cast at e1 e2 ⊢
  linear_combination e1 + 3 * e2

end OMA.P_oeis_a191309_c2

open OMA.S_oeis_a191309_c2 OMA.P_oeis_a191309_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191309_c2.main := core_result
