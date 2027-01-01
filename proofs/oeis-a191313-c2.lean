import OMAStatements.S_oeis_a191313_c2
import Mathlib

namespace OMA.P_oeis_a191313_c2

open OMA.S_oeis_a191313_c2 PowerSeries

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H) ++
      (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · simp only [List.disjoint_left, List.mem_append, List.mem_map]
      rintro a (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) ⟨c, -, hc⟩ <;> simp at hc

/-- The sum of `f` over all step lists of length `n`. -/
def W (f : List Step → ℕ) (n : ℕ) : ℕ := ((ws n).map f).sum

lemma W_succ (f : List Step → ℕ) (n : ℕ) : W f (n + 1) =
    W (fun p => f (Step.U :: p)) n + W (fun p => f (Step.H :: p)) n +
      W (fun p => f (Step.D :: p)) n := by
  simp [W, ws, List.map_map, Function.comp_def]
  omega

lemma W_zero_fun (n : ℕ) : W (fun _ => 0) n = 0 := by simp [W]

lemma W_add (f g : List Step → ℕ) (n : ℕ) : W (fun p => f p + g p) n = W f n + W g n := by
  simp [W, List.sum_map_add]

lemma W_congr (f g : List Step → ℕ) (h : ∀ p, f p = g p) (n : ℕ) : W f n = W g n := by
  rw [show f = g from funext h]

open Classical in
lemma a_eq_W (n : ℕ) : a n = W (fun p => if IsDispersed 0 p then ret 0 p else 0) n := by
  have hs : {p : List Step | p.length = n ∧ IsDispersed 0 p} =
      ↑((ws n).toFinset.filter (fun p => IsDispersed 0 p)) := by
    ext p
    simp [mem_ws]
  rw [a, hs, finsum_mem_coe_finset, Finset.sum_filter, List.sum_toFinset _ (nodup_ws n)]
  rfl

open Classical in
/-- The number of dispersed paths of length `m` from height `h`. -/
noncomputable def cD (m h : ℕ) : ℕ := W (fun p => if IsDispersed h p then 1 else 0) m

lemma cD_zero (h : ℕ) : cD 0 h = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0 <;> simp [cD, W, ws, IsDispersed, hh]

lemma cD_succ (m h : ℕ) : cD (m + 1) h = cD m (h + 1) + (if h = 0 then cD m 0 else 0) +
    (if h = 0 then 0 else cD m (h - 1)) := by
  classical
  rw [cD, W_succ]
  rcases h with _ | h
  · simp [IsDispersed, W_zero_fun, cD]
    rfl
  · simp [IsDispersed, W_zero_fun, cD]
    rfl


/-- The generating function of the dispersed paths from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (cD m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e0 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma Φ_rec (h : ℕ) :
    Φ h = e0 h + X * (Φ (h + 1) + e0 h * Φ h + c2 h * Φ (h - 1)) := by
  ext n
  rcases n with _ | m
  · by_cases h0 : h = 0 <;> simp [Φ, e0, cD_zero, h0]
  · rw [map_add, coeff_succ_X_mul]
    have he : coeff (m + 1) (e0 h) = 0 := by
      unfold e0
      split_ifs <;> simp
    rw [he, zero_add]
    simp only [Φ, coeff_mk, cD_succ]
    by_cases h0 : h = 0 <;> simp [c2, e0, h0]

lemma uniq (A B D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + A h * D h + B h * D (h - 1))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (ih (h + 1)) (Dvd.dvd.mul_left (ih h) _))
        (Dvd.dvd.mul_left (ih (h - 1)) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

/-- (1 - S)/(2x), the g.f. of the first passages from height 1 to height 0. -/
noncomputable def mu : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

lemma X_mu : X * mu = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [mu]

lemma S_eq : S = 1 - 2 * (X * mu) := by
  rw [X_mu, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma mu_quad : X * mu ^ 2 - mu + X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * mu ^ 2 - mu + X)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' X_ne_zero
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact h''

/-- The g.f. of the dispersed paths. -/
noncomputable def K : ℚ⟦X⟧ := (1 - X - X * mu)⁻¹

lemma hK : (1 - X - X * mu) * K = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma Φ_eq (h : ℕ) : Φ h = K * mu ^ h := by
  have e2 : ∀ h, K * mu ^ h = e0 h + X * (K * mu ^ (h + 1) + e0 h * (K * mu ^ h) +
      c2 h * (K * mu ^ (h - 1))) := by
    intro h
    rcases h with _ | k
    · simp only [e0, c2, if_true, zero_mul, add_zero, pow_zero, mul_one, one_mul]
      linear_combination hK
    · simp only [e0, c2, if_neg (show k + 1 ≠ 0 by omega), zero_mul, add_zero, one_mul,
        show k + 1 - 1 = k by omega]
      linear_combination (-(K * mu ^ k)) * mu_quad
  have := uniq e0 c2 (fun h => Φ h - K * mu ^ h) (fun h => by
    have e1 := Φ_rec h
    have e3 := e2 h
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)

lemma bump_eq_zero (r : ℕ) : bump r = 0 ↔ r = 0 := by
  unfold bump
  split_ifs with h <;> simp [h]

/-- From a positive height, a dispersed path has a first return. -/
theorem ret_pos : ∀ (p : List Step) (h : ℕ), 1 ≤ h → IsDispersed h p → ret h p ≠ 0
  | [], h, h1, hp => by simp only [IsDispersed] at hp; omega
  | Step.U :: p, h, _, hp => by
    have := ret_pos p (h + 1) (by omega) hp
    simp only [ret, ne_eq, bump_eq_zero]
    exact this
  | Step.H :: _, 0, h1, _ => by omega
  | Step.H :: _, _ + 1, _, hp => by simp [IsDispersed] at hp
  | Step.D :: _, 0, h1, _ => by omega
  | Step.D :: _, 1, _, _ => by simp [ret]
  | Step.D :: p, h + 2, _, hp => by
    have := ret_pos p (h + 1) (by omega) hp
    simp only [ret, ne_eq, bump_eq_zero]
    exact this

lemma bump_pos (r : ℕ) (hr : r ≠ 0) : bump r = r + 1 := by
  unfold bump
  rw [if_neg hr]

open Classical in
/-- Exactly one dispersed path of each length from height 0 has no return (all its steps are H). -/
lemma z_eq : ∀ m, W (fun p => if IsDispersed 0 p ∧ ret 0 p = 0 then 1 else 0) m = 1
  | 0 => by simp [W, ws, IsDispersed, ret]
  | m + 1 => by
    rw [W_succ]
    have eU : W (fun p => if IsDispersed 0 (Step.U :: p) ∧ ret 0 (Step.U :: p) = 0 then 1
        else 0) m = 0 := by
      rw [W_congr _ (fun _ => 0) (fun p => if_neg (by
        rintro ⟨hp, hr⟩
        simp only [IsDispersed] at hp
        simp only [ret, bump_eq_zero] at hr
        exact ret_pos p 1 le_rfl hp hr)), W_zero_fun]
    have eH : W (fun p => if IsDispersed 0 (Step.H :: p) ∧ ret 0 (Step.H :: p) = 0 then 1
        else 0) m = W (fun p => if IsDispersed 0 p ∧ ret 0 p = 0 then 1 else 0) m := by
      apply W_congr
      intro p
      simp only [IsDispersed, ret, bump_eq_zero]
    have eD : W (fun p => if IsDispersed 0 (Step.D :: p) ∧ ret 0 (Step.D :: p) = 0 then 1
        else 0) m = 0 := by
      rw [W_congr _ (fun _ => 0) (fun p => if_neg (by simp [IsDispersed])), W_zero_fun]
    rw [eU, eH, eD, z_eq m]

open Classical in
/-- The total of the first-return abscissae over the dispersed paths of length `m` from
height `h`. -/
noncomputable def t (m h : ℕ) : ℕ := W (fun p => if IsDispersed h p then ret h p else 0) m

lemma t_zero (h : ℕ) : t 0 h = 0 := by
  classical
  simp [t, W, ws, ret]

open Classical in
/-- A first step up (or down from height at least 2): the rest has a return. -/
lemma step_shift (h h' : ℕ) (s : Step) (hh : 1 ≤ h')
    (hd : ∀ p, IsDispersed h (s :: p) ↔ IsDispersed h' p)
    (hr : ∀ p, ret h (s :: p) = bump (ret h' p)) (m : ℕ) :
    W (fun p => if IsDispersed h (s :: p) then ret h (s :: p) else 0) m = t m h' + cD m h' := by
  rw [t, cD, ← W_add]
  apply W_congr
  intro p
  by_cases hp : IsDispersed h' p
  · rw [if_pos ((hd p).2 hp), if_pos hp, if_pos hp, hr, bump_pos _ (ret_pos p h' hh hp)]
  · rw [if_neg (fun e => hp ((hd p).1 e)), if_neg hp, if_neg hp]

open Classical in
lemma step_zero (h : ℕ) (s : Step) (hd : ∀ p, ¬ IsDispersed h (s :: p)) (m : ℕ) :
    W (fun p => if IsDispersed h (s :: p) then ret h (s :: p) else 0) m = 0 := by
  rw [W_congr _ (fun _ => 0) (fun p => if_neg (hd p)), W_zero_fun]

lemma t_succ0 (m : ℕ) : t (m + 1) 0 + 1 = t m 1 + cD m 1 + (t m 0 + cD m 0) := by
  classical
  rw [t, W_succ, step_shift 0 1 Step.U le_rfl (fun p => by simp [IsDispersed])
    (fun p => by simp [ret]) m, step_zero 0 Step.D (fun p => by simp [IsDispersed]) m]
  have eH : W (fun p => if IsDispersed 0 (Step.H :: p) then ret 0 (Step.H :: p) else 0) m +
      W (fun p => if IsDispersed 0 p ∧ ret 0 p = 0 then 1 else 0) m = t m 0 + cD m 0 := by
    rw [t, cD, ← W_add, ← W_add]
    apply W_congr
    intro p
    by_cases hp : IsDispersed 0 p
    · by_cases hr : ret 0 p = 0
      · simp [IsDispersed, ret, bump, hp, hr]
      · simp [IsDispersed, ret, bump, hp, hr]
    · simp [IsDispersed, hp]
  rw [z_eq] at eH
  omega

lemma t_succ1 (m : ℕ) : t (m + 1) 1 = t m 2 + cD m 2 + cD m 0 := by
  classical
  rw [t, W_succ, step_shift 1 2 Step.U (by omega) (fun p => by simp [IsDispersed])
    (fun p => by simp [ret]) m, step_zero 1 Step.H (fun p => by simp [IsDispersed]) m]
  have eD : W (fun p => if IsDispersed 1 (Step.D :: p) then ret 1 (Step.D :: p) else 0) m =
      cD m 0 := by
    rw [cD]
    apply W_congr
    intro p
    by_cases hp : IsDispersed 0 p <;> simp [IsDispersed, ret, hp]
  rw [eD]
  omega

lemma t_succ2 (m k : ℕ) :
    t (m + 1) (k + 2) = t m (k + 3) + cD m (k + 3) + (t m (k + 1) + cD m (k + 1)) := by
  classical
  rw [t, W_succ, step_shift (k + 2) (k + 3) Step.U (by omega) (fun p => by simp [IsDispersed])
    (fun p => by simp [ret]) m, step_zero (k + 2) Step.H (fun p => by simp [IsDispersed]) m,
    step_shift (k + 2) (k + 1) Step.D (by omega) (fun p => by simp [IsDispersed])
    (fun p => by simp [ret]) m]
  omega

/-- The generating function of the totals from height `h`. -/
noncomputable def T (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (t m h : ℚ)

/-- The geometric series 1/(1 - x). -/
noncomputable def O : ℚ⟦X⟧ := PowerSeries.mk fun _ => 1

lemma hO : (1 - X) * O = 1 := by
  ext n
  rcases n with _ | n
  · simp [O]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    simp [O]

noncomputable def c3 (h : ℕ) : ℚ⟦X⟧ := if 2 ≤ h then 1 else 0

lemma T_rec (h : ℕ) :
    T h = X * (T (h + 1) + e0 h * T h + c3 h * T (h - 1) + Φ (h + 1) + e0 h * Φ h +
      c2 h * Φ (h - 1) - e0 h * O) := by
  ext n
  rcases n with _ | m
  · simp [T, t_zero]
  · rw [coeff_succ_X_mul]
    rcases h with _ | _ | k
    · have e := t_succ0 m
      simp only [e0, c2, c3, if_true, show ¬ (2 ≤ 0) by omega, if_false, one_mul, zero_mul,
        add_zero]
      simp only [map_add, map_sub, T, Φ, O, coeff_mk]
      have e' : ((t (m + 1) 0 : ℕ) : ℚ) + 1 = t m 1 + cD m 1 + (t m 0 + cD m 0) := by
        exact_mod_cast e
      simp only [zero_add]
      linarith
    · have e := t_succ1 m
      simp only [e0, c2, c3, show ¬ (2 ≤ 0 + 1) by omega, show (0 + 1 ≠ 0) by omega, if_false,
        one_mul, zero_mul, add_zero, sub_zero]
      simp only [map_add, T, Φ, coeff_mk, show 0 + 1 + 1 = 2 by rfl, show 0 + 1 - 1 = 0 by rfl]
      exact_mod_cast e
    · have e := t_succ2 m k
      simp only [e0, c2, c3, show (2 ≤ k + 1 + 1) by omega, show (k + 1 + 1 ≠ 0) by omega,
        if_false, if_true, one_mul, zero_mul, add_zero, sub_zero]
      simp only [map_add, T, Φ, coeff_mk, show k + 1 + 1 + 1 = k + 3 by rfl,
        show k + 1 + 1 - 1 = k + 1 by omega]
      push_cast [e]
      ring

lemma S_one : coeff 1 S = 0 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

lemma mu0 : constantCoeff mu = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, mu, coeff_mk]
  simp [coeff_C_mul, S_one]

/-- The inverse of 1 - 2 x mu (that is, 1/S). -/
noncomputable def Iw : ℚ⟦X⟧ := (1 - 2 * X * mu)⁻¹

lemma hIw : (1 - 2 * X * mu) * Iw = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The slope of the totals in the height. -/
noncomputable def β : ℚ⟦X⟧ := K * Iw

/-- The total from height 0. -/
noncomputable def τ : ℚ⟦X⟧ := X * O * (β * mu + K * mu + K - O)

/-- The closed form of the totals. -/
noncomputable def Tc (h : ℕ) : ℚ⟦X⟧ := β * (h : ℚ⟦X⟧) * mu ^ h + e0 h * τ

lemma T_eq (h : ℕ) : T h = Tc h := by
  have e2 : ∀ h : ℕ, Tc h = X * (Tc (h + 1) + e0 h * Tc h + c3 h * Tc (h - 1) +
      K * mu ^ (h + 1) + e0 h * (K * mu ^ h) + c2 h * (K * mu ^ (h - 1)) - e0 h * O) := by
    intro h
    rcases h with _ | _ | k
    · simp only [Tc, e0, c2, c3, if_true, show ¬ (2 ≤ 0) by omega, show (0 + 1 ≠ 0) by omega,
        if_false, zero_mul, add_zero, one_mul, mul_one, pow_zero, Nat.cast_zero, mul_zero,
        zero_add, pow_one, Nat.cast_one]
      unfold τ
      linear_combination (X * (β * mu + K * mu + K - O)) * hO
    · simp only [Tc, e0, c2, c3, show ¬ (2 ≤ 0 + 1) by omega, show (0 + 1 ≠ 0) by omega,
        show (0 + 1 + 1 ≠ 0) by omega, if_false, if_true, zero_mul, add_zero, one_mul, mul_one,
        pow_zero, sub_zero, show 0 + 1 - 1 = 0 by rfl]
      push_cast
      unfold β
      linear_combination (K * mu) * hIw - K * mu_quad
    · simp only [Tc, e0, c2, c3, show (2 ≤ k + 1 + 1) by omega, show (k + 1 + 1 ≠ 0) by omega,
        show (k + 1 + 1 + 1 ≠ 0) by omega, if_false, if_true,
        zero_mul, add_zero, one_mul, sub_zero, show k + 1 + 1 - 1 = k + 1 by omega]
      push_cast
      unfold β
      linear_combination mu ^ (k + 1) * (K * mu) * hIw
        - mu ^ (k + 1) * (K * ((k : ℚ⟦X⟧) + 1) * Iw + K) * mu_quad
  have := uniq e0 c3 (fun h => T h - Tc h) (fun h => by
    have e1 := T_rec h
    have e3 := e2 h
    simp only [Φ_eq] at e1
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = τ := by
  have hd : (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6 :
      ℚ⟦X⟧) * (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6 :
      ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])
  have key : τ * (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6) =
      -1 + 4 * X + X ^ 2 - 16 * X ^ 3 + 12 * X ^ 4 + (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * S := by
    have w : ((1 - X) ^ 2 * (1 - 2 * X * mu) * (1 - X - X * mu) : ℚ⟦X⟧) ≠ 0 := by
      intro e
      have := congrArg constantCoeff e
      simp [mu0] at this
    apply mul_right_cancel₀ w
    rw [S_eq]
    unfold τ β
    linear_combination
      (-2 * X * (X - 1) ^ 4 * (2 * X - 1) ^ 2 * (2 * X + 1) *
        (2 * X * mu ^ 2 + 2 * X * mu - 2 * mu - 1)) * hK
      + (-2 * K * X * mu * (X - 1) ^ 4 * (2 * X - 1) ^ 2 * (2 * X + 1) * (X * mu + X - 1)) * hIw
      + (2 * X * (X - 1) ^ 3 * (2 * X - 1) ^ 2 * (2 * X + 1) * (2 * X * mu - 1) *
        (X * mu + X - 1) * (Iw * K * X * mu - Iw * K * mu + K * X * mu + K * X - K * mu - K
          - O * X + O + 1)) * hO
      + (-2 * X * (X - 1) ^ 4 * (2 * X - 1) * (2 * X * mu - 3)) * mu_quad
  rw [G, ← key, mul_assoc, hd, mul_one]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [G_eq]
  have h := congrArg (coeff n) (T_eq 0)
  simp only [T, Tc, coeff_mk, e0, if_true, one_mul, Nat.cast_zero, mul_zero, zero_mul,
    zero_add] at h
  rw [← h, a_eq_W]
  rfl

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- The coefficients of the g.f. -/
noncomputable def pa (n : ℕ) : ℚ := coeff n G

/-- The former edition's theorem: Mathar's recurrence for the coefficients of the g.f. (the proof
is the proof of oeis-a191313 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 5 ≤ n →
    (3 * (n : ℚ) ^ 2 - 13 * (n : ℚ)) * pa n
      + (-12 * (n : ℚ) ^ 2 + 58 * (n : ℚ) - 36) * pa (n - 1)
      + (3 * (n : ℚ) ^ 2 - 13 * (n : ℚ) + 24) * pa (n - 2)
      + (42 * (n : ℚ) ^ 2 - 248 * (n : ℚ) + 300) * pa (n - 3)
      + (-60 * (n : ℚ) ^ 2 + 368 * (n : ℚ) - 528) * pa (n - 4)
      + (24 * (n : ℚ) ^ 2 - 152 * (n : ℚ) + 240) * pa (n - 5) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 12 * D (D A) * X - C 48 * D (D A) * X ^ 2 + C 12 * D (D A) * X ^ 3
        + C 168 * D (D A) * X ^ 4 - C 240 * D (D A) * X ^ 5 + C 96 * D (D A) * X ^ 6
        - C 40 * D A + C 88 * D A * X + C 8 * D A * X ^ 2 + C 184 * D A * X ^ 3
        - C 688 * D A * X ^ 4 + C 448 * D A * X ^ 5 + C 40 * A + C 40 * A * X
        - C 264 * A * X ^ 2 - C 64 * A * X ^ 3 + C 320 * A * X ^ 4 =
      -C 112 * X := by
    refine mul_left_cancel₀ (a := (-1 + 6 * X - 6 * X ^ 2 - 32 * X ^ 3 + 87 * X ^ 4 - 30 * X ^ 5
        - 152 * X ^ 6 + 240 * X ^ 7 - 144 * X ^ 8 + 32 * X ^ 9 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3)
      (A * (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6)
        - (-1 + 4 * X + X ^ 2 - 16 * X ^ 3 + 12 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-3 * X + 3 * X ^ 2 + 12 * X ^ 3 - 12 * X ^ 4) * h2 + (10 - 22 * X
      - 70 * X ^ 2 + 100 * X ^ 3) * h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

theorem core_result :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 5 ≤ n →
      (3 * (n : ℚ) ^ 2 - 13 * (n : ℚ)) * (a n : ℚ)
        + (-12 * (n : ℚ) ^ 2 + 58 * (n : ℚ) - 36) * (a (n - 1) : ℚ)
        + (3 * (n : ℚ) ^ 2 - 13 * (n : ℚ) + 24) * (a (n - 2) : ℚ)
        + (42 * (n : ℚ) ^ 2 - 248 * (n : ℚ) + 300) * (a (n - 3) : ℚ)
        + (-60 * (n : ℚ) ^ 2 + 368 * (n : ℚ) - 528) * (a (n - 4) : ℚ)
        + (24 * (n : ℚ) ^ 2 - 152 * (n : ℚ) + 240) * (a (n - 5) : ℚ) = 0) := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn

end OMA.P_oeis_a191313_c2

open OMA.S_oeis_a191313_c2 OMA.P_oeis_a191313_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191313_c2.main := core_result
