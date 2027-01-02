import OMAStatements.S_oeis_a191309_c2
import Mathlib

namespace OMA.P_oeis_a191309_c2

open OMA.S_oeis_a191309_c2 PowerSeries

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
lemma a_eq_W (n : ℕ) : a n = W (fun p => if IsDispersed 0 p then peaks2 0 p else 0) n := by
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

lemma uniq (D : ℕ → ℚ⟦X⟧) (hD : ∀ h, D h = X * (D (h + 1) + e0 h * D h + c2 h * D (h - 1))) :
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

/-- (1 - S)/(2x), the g.f. of the elevated Dyck paths by half-lengths (in x). -/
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
  have := uniq (fun h => Φ h - K * mu ^ h) (fun h => by
    have e1 := Φ_rec h
    have e3 := e2 h
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)


open Classical in
/-- The total number of peaks at height at least 2 over the dispersed paths of length `m` from
height `h`. -/
noncomputable def t (m h : ℕ) : ℕ := W (fun p => if IsDispersed h p then peaks2 h p else 0) m

open Classical in
/-- The same for the paths that start with an up step. -/
noncomputable def tU (m h : ℕ) : ℕ :=
  W (fun p => if IsDispersed h (Step.U :: p) then peaks2 h (Step.U :: p) else 0) m

lemma t_zero (h : ℕ) : t 0 h = 0 := by
  classical
  simp [t, W, ws, peaks2]

lemma tU_zero (h : ℕ) : tU 0 h = 0 := by
  classical
  simp [tU, W, ws, IsDispersed]

lemma t_succ (m h : ℕ) : t (m + 1) h = tU m h + (if h = 0 then t m 0 else 0) +
    (if h = 0 then 0 else t m (h - 1)) := by
  classical
  rw [t, W_succ]
  rcases h with _ | k
  · have eH : W (fun p => if IsDispersed 0 (Step.H :: p) then peaks2 0 (Step.H :: p) else 0) m =
        t m 0 := by
      rw [t]; apply W_congr; intro p
      by_cases hp : IsDispersed 0 p
      · rw [if_pos (by simpa [IsDispersed] using hp), if_pos hp]; simp [peaks2]
      · rw [if_neg (by simpa [IsDispersed] using hp), if_neg hp]
    have eD : W (fun p => if IsDispersed 0 (Step.D :: p) then peaks2 0 (Step.D :: p) else 0) m =
        0 := by
      rw [W_congr _ (fun _ => 0) (fun p => if_neg (by simp [IsDispersed])), W_zero_fun]
    rw [eH, eD]
    simp only [if_true, add_zero]
    rfl
  · have eH : W (fun p => if IsDispersed (k + 1) (Step.H :: p) then peaks2 (k + 1) (Step.H :: p)
        else 0) m = 0 := by
      rw [W_congr _ (fun _ => 0) (fun p => if_neg (by simp [IsDispersed])), W_zero_fun]
    have eD : W (fun p => if IsDispersed (k + 1) (Step.D :: p) then peaks2 (k + 1) (Step.D :: p)
        else 0) m = t m k := by
      rw [t]; apply W_congr; intro p
      by_cases hp : IsDispersed k p
      · rw [if_pos (by simpa [IsDispersed] using hp), if_pos hp]; simp [peaks2]
      · rw [if_neg (by simpa [IsDispersed] using hp), if_neg hp]
    rw [eH, eD]
    simp only [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega, add_zero]
    rfl

lemma tU_succ (m h : ℕ) : tU (m + 1) h = t (m + 1) (h + 1) + (if 1 ≤ h then cD m h else 0) := by
  classical
  rw [tU, W_succ]
  have hr := t_succ m (h + 1)
  simp only [if_neg (show h + 1 ≠ 0 by omega), show h + 1 - 1 = h by omega, add_zero] at hr
  rw [hr]
  have eU : W (fun p => if IsDispersed h (Step.U :: Step.U :: p) then
      peaks2 h (Step.U :: Step.U :: p) else 0) m = tU m (h + 1) := by
    rw [tU]; apply W_congr; intro p
    by_cases hp : IsDispersed (h + 1) (Step.U :: p)
    · rw [if_pos (by simpa [IsDispersed] using hp), if_pos hp]; simp [peaks2]
    · rw [if_neg (by simpa [IsDispersed] using hp), if_neg hp]
  have eH : W (fun p => if IsDispersed h (Step.U :: Step.H :: p) then
      peaks2 h (Step.U :: Step.H :: p) else 0) m = 0 := by
    rw [W_congr _ (fun _ => 0) (fun p => if_neg (by simp [IsDispersed])), W_zero_fun]
  have eD : W (fun p => if IsDispersed h (Step.U :: Step.D :: p) then
      peaks2 h (Step.U :: Step.D :: p) else 0) m =
      (if 1 ≤ h then cD m h else 0) + t m h := by
    have e1 : W (fun p => if IsDispersed h (Step.U :: Step.D :: p) then
        peaks2 h (Step.U :: Step.D :: p) else 0) m =
        W (fun p => (if IsDispersed h p then (if 1 ≤ h then 1 else 0) else 0) +
          (if IsDispersed h p then peaks2 h p else 0)) m := by
      apply W_congr; intro p
      by_cases hp : IsDispersed h p
      · rw [if_pos (by simpa [IsDispersed] using hp), if_pos hp, if_pos hp]; simp [peaks2]
      · rw [if_neg (by simpa [IsDispersed] using hp), if_neg hp, if_neg hp]
    rw [e1, W_add]
    congr 1
    by_cases h1 : 1 ≤ h
    · simp only [h1, if_true]; rfl
    · simp only [h1, if_false]; simp [W_zero_fun]
  rw [eU, eH, eD]
  simp only [t]
  omega

/-- The generating function of the totals from height `h`. -/
noncomputable def T (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (t m h : ℚ)

lemma T_rec (h : ℕ) :
    T h = X * (T (h + 1) + e0 h * T h + c2 h * T (h - 1)) + c2 h * X ^ 2 * Φ h := by
  ext n
  rcases n with _ | _ | m
  · simp [T, t_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [T, coeff_mk, t_succ, tU_zero, t_zero]
    unfold e0 c2
    split_ifs <;> simp [coeff_X_pow, t_zero, coeff_X_pow_mul']
  · rw [map_add, coeff_succ_X_mul]
    simp only [T, coeff_mk]
    rw [t_succ, tU_succ]
    unfold e0 c2
    rcases h with _ | k
    · simp
    · simp only [show k + 1 ≠ 0 by omega, show 1 ≤ k + 1 by omega, if_true, if_false,
        show k + 1 - 1 = k by omega]
      rw [show (1 : ℚ⟦X⟧) * X ^ 2 * Φ (k + 1) = X * (X * Φ (k + 1)) by ring,
        coeff_succ_X_mul, coeff_succ_X_mul]
      simp [Φ]
      push_cast
      ring

lemma S_one : coeff 1 S = 0 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

lemma mu0 : constantCoeff mu = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, mu, coeff_mk]
  simp [coeff_C_mul, S_one]

/-- The inverse of 1 - mu^2. -/
noncomputable def Iv : ℚ⟦X⟧ := (1 - mu ^ 2)⁻¹

lemma hI : (1 - mu ^ 2) * Iv = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [mu0])

/-- The slope of the totals in the height. -/
noncomputable def β : ℚ⟦X⟧ := X * K * mu * Iv

/-- The total from height 0. -/
noncomputable def α : ℚ⟦X⟧ := X * mu * K * β

lemma T_eq (h : ℕ) : T h = (α + β * (h : ℚ⟦X⟧)) * mu ^ h := by
  have e2 : ∀ h : ℕ, (α + β * (h : ℚ⟦X⟧)) * mu ^ h =
      X * ((α + β * ((h + 1 : ℕ) : ℚ⟦X⟧)) * mu ^ (h + 1) + e0 h * ((α + β * (h : ℚ⟦X⟧)) * mu ^ h) +
        c2 h * ((α + β * ((h - 1 : ℕ) : ℚ⟦X⟧)) * mu ^ (h - 1))) + c2 h * X ^ 2 * (K * mu ^ h) := by
    intro h
    rcases h with _ | k
    · simp only [e0, c2, if_true, zero_mul, add_zero, pow_zero, mul_one, pow_one, Nat.cast_zero,
        Nat.cast_one, zero_add]
      unfold α
      linear_combination (X * mu * β) * hK
    · simp only [e0, c2, if_neg (show k + 1 ≠ 0 by omega), zero_mul, add_zero, one_mul, zero_add,
        show k + 1 - 1 = k by omega]
      push_cast
      unfold β
      linear_combination (-(mu ^ k * (α + X * K * mu * Iv * ((k : ℚ⟦X⟧) + 1)))) * mu_quad
        + (mu ^ k * X ^ 2 * K * mu) * hI
  have := uniq (fun h => T h - (α + β * (h : ℚ⟦X⟧)) * mu ^ h) (fun h => by
    have e1 := T_rec h
    have e3 := e2 h
    rw [Φ_eq h] at e1
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = α := by
  have hd : (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4 : ℚ⟦X⟧) *
      (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])
  have key : α * (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4) =
      -1 + 2 * X + 4 * X ^ 2 - 8 * X ^ 3 + (1 - 2 * X - 2 * X ^ 2 + 4 * X ^ 3) * S := by
    have w : ((1 - X - X * mu) ^ 2 * (1 - mu ^ 2) : ℚ⟦X⟧) ≠ 0 := by
      intro e
      have := congrArg constantCoeff e
      simp [mu0] at this
    apply mul_right_cancel₀ w
    rw [S_eq]
    unfold α β
    linear_combination
      (X ^ 2 * mu ^ 2 * (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4) *
        ((1 - X - X * mu) * K + 1) * ((1 - mu ^ 2) * Iv)) * hK
      + (X ^ 2 * mu ^ 2 * (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4)) * hI
      + (-2 * X * (2 * X - 1) * (2 * X ^ 3 * mu ^ 3 + 4 * X ^ 3 * mu ^ 2 - 2 * X ^ 3 * mu
        - X ^ 2 * mu ^ 2 + 2 * X ^ 2 * mu - X ^ 2 - X * mu ^ 3 - 2 * X * mu ^ 2 + 2 * X
        + mu ^ 2 - 1)) * mu_quad
  rw [G, ← key, mul_assoc, hd, mul_one]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [G_eq]
  have h := congrArg (coeff n) (T_eq 0)
  simp only [T, coeff_mk, Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one] at h
  rw [← h, a_eq_W]
  rfl

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- The coefficients of the g.f. -/
noncomputable def pa (n : ℕ) : ℚ := coeff n G

/-- The former edition's theorem: Mathar's recurrence for the coefficients of the g.f. (the proof
is the proof of oeis-a191309 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) ^ 2 - 4 * (n : ℚ)) * pa n + ((n : ℚ) ^ 2 - 10 * (n : ℚ) + 15) * pa (n - 1)
      + (-10 * (n : ℚ) ^ 2 + 56 * (n : ℚ) - 54) * pa (n - 2)
      + (-4 * (n : ℚ) ^ 2 + 44 * (n : ℚ) - 96) * pa (n - 3)
      + (24 * (n : ℚ) ^ 2 - 168 * (n : ℚ) + 288) * pa (n - 4) = 0 := by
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
      C 4 * D (D A) * X + C 4 * D (D A) * X ^ 2 - C 40 * D (D A) * X ^ 3
        - C 16 * D (D A) * X ^ 4 + C 96 * D (D A) * X ^ 5 - C 12 * D A - C 28 * D A * X
        + C 24 * D A * X ^ 2 + C 64 * D A * X ^ 3 + C 192 * D A * X ^ 4 + C 24 * A
        + C 72 * A * X =
      0 := by
    refine mul_left_cancel₀ (a := (-1 + 4 * X + 6 * X ^ 2 - 40 * X ^ 3 + 8 * X ^ 4 + 128 * X ^ 5 - 96 * X ^ 6 - 128 * X ^ 7
        + 128 * X ^ 8 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 2 * X - 2 * X ^ 2 + 4 * X ^ 3)
      (A * (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4) - (-1 + 2 * X + 4 * X ^ 2 - 8 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-X - 3 * X ^ 2 + 4 * X ^ 3 + 12 * X ^ 4) * h2 + (3 + 5 * X - 40 * X ^ 2
      - 84 * X ^ 3) * h
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

theorem core_result :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) ^ 2 - 4 * (n : ℚ)) * (a n : ℚ) + ((n : ℚ) ^ 2 - 10 * (n : ℚ) + 15) * (a (n - 1) : ℚ)
        + (-10 * (n : ℚ) ^ 2 + 56 * (n : ℚ) - 54) * (a (n - 2) : ℚ)
        + (-4 * (n : ℚ) ^ 2 + 44 * (n : ℚ) - 96) * (a (n - 3) : ℚ)
        + (24 * (n : ℚ) ^ 2 - 168 * (n : ℚ) + 288) * (a (n - 4) : ℚ) = 0) := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn

end OMA.P_oeis_a191309_c2

open OMA.S_oeis_a191309_c2 OMA.P_oeis_a191309_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191309_c2.main := core_result
