import OMAStatements.S_oeis_a182894_c2
import Mathlib

namespace OMA.P_oeis_a182894_c2

open OMA.S_oeis_a182894_c2 PowerSeries

/-- `ws (n+1)` lists every path of weight `n` exactly once. -/
def ws : ℕ → List (List Step)
  | 0 => []
  | 1 => [[]]
  | (n + 2) => (ws (n + 1)).map (List.cons Step.h) ++ (ws (n + 1)).map (List.cons Step.d) ++
      (ws n).map (List.cons Step.H) ++ (ws n).map (List.cons Step.u)

lemma pathWeight_nil : pathWeight [] = 0 := rfl
lemma pathWeight_cons (x : Step) (p : List Step) :
    pathWeight (x :: p) = x.weight + pathWeight p := by simp [pathWeight]
lemma endHeight_nil : endHeight [] = 0 := rfl
lemma endHeight_cons (x : Step) (p : List Step) :
    endHeight (x :: p) = x.rise + endHeight p := by simp [endHeight]

lemma ws_zero : ws 0 = [] := rfl

lemma ws_two (n : ℕ) : ws (n + 2) = (ws (n + 1)).map (List.cons Step.h) ++
    (ws (n + 1)).map (List.cons Step.d) ++ (ws n).map (List.cons Step.H) ++
    (ws n).map (List.cons Step.u) := rfl

lemma mem_ws (p : List Step) : ∀ n, p ∈ ws (n + 1) ↔ pathWeight p = n := by
  induction p with
  | nil =>
    intro n
    cases n with
    | zero => simp [ws, pathWeight_nil]
    | succ m => simp [ws_two, pathWeight_nil]
  | cons x q ih =>
    intro n
    rw [pathWeight_cons]
    cases n with
    | zero => cases x <;> simp [ws, Step.weight]
    | succ m =>
      rw [ws_two]
      cases m with
      | zero => cases x <;> simp [ws_zero, Step.weight, ih] <;> omega
      | succ m' => cases x <;> simp [Step.weight, ih] <;> omega

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | 1 => by simp [ws]
  | (n + 2) => by
    have h1 := nodup_ws (n + 1)
    have h0 := nodup_ws n
    rw [ws_two]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h1,
      List.Nodup.map List.cons_injective h0]
    constructor
    · rintro a - b (⟨c, -, rfl⟩ | ⟨c, -, rfl⟩) <;> simp
    · rintro a - b (⟨c, -, rfl⟩ | ⟨c, -, rfl⟩ | ⟨c, -, rfl⟩) <;> simp

/-- Paths drawn from height `k` that end on the axis and take no (1,0)-step at level 0. -/
def W (k : ℤ) (p : List Step) : Prop := k + endHeight p = 0 ∧ 0 ∉ levelHeights k p

lemma W_nil (k : ℤ) : W k [] ↔ k = 0 := by simp [W, endHeight_nil, levelHeights]

lemma W_h (k : ℤ) (p : List Step) : W k (Step.h :: p) ↔ k ≠ 0 ∧ W k p := by
  simp only [W, endHeight_cons, levelHeights, Step.rise, zero_add, List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e => h2 e.symm, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨h1, fun e => h2 e.symm, h3⟩

lemma W_H (k : ℤ) (p : List Step) : W k (Step.H :: p) ↔ k ≠ 0 ∧ W k p := by
  simp only [W, endHeight_cons, levelHeights, Step.rise, zero_add, List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e => h2 e.symm, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨h1, fun e => h2 e.symm, h3⟩

lemma W_u (k : ℤ) (p : List Step) : W k (Step.u :: p) ↔ W (k + 1) p := by
  simp only [W, endHeight_cons, levelHeights, Step.rise]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

lemma W_d (k : ℤ) (p : List Step) : W k (Step.d :: p) ↔ W (k - 1) p := by
  simp only [W, endHeight_cons, levelHeights, Step.rise]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by simpa [sub_eq_add_neg] using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by simpa [sub_eq_add_neg] using h2⟩

open Classical in
/-- The number of paths of weight `m - 1` counted from height `k`. -/
noncomputable def g (m : ℕ) (k : ℤ) : ℕ := (ws m).countP (fun p => decide (W k p))

lemma g_zero (k : ℤ) : g 0 k = 0 := by simp [g, ws]

lemma g_one (k : ℤ) : g 1 k = if k = 0 then 1 else 0 := by
  classical
  by_cases hk : k = 0 <;> simp [g, ws, W_nil, hk]

lemma g_two (n : ℕ) (k : ℤ) :
    g (n + 2) k = (if k = 0 then 0 else g (n + 1) k) + g (n + 1) (k - 1) +
      (if k = 0 then 0 else g n k) + g n (k + 1) := by
  classical
  simp only [g, ws_two, List.countP_append, List.countP_map, Function.comp_def]
  have e1 : List.countP (fun p => decide (W k (Step.h :: p))) (ws (n + 1)) =
      (if k = 0 then 0 else List.countP (fun p => decide (W k p)) (ws (n + 1))) := by
    by_cases hk : k = 0
    · simp [W_h, hk]
    · simp [W_h, hk]
  have e2 : (fun p => decide (W k (Step.d :: p))) = fun p => decide (W (k - 1) p) := by
    funext p
    simp [W_d]
  have e3 : List.countP (fun p => decide (W k (Step.H :: p))) (ws n) =
      (if k = 0 then 0 else List.countP (fun p => decide (W k p)) (ws n)) := by
    by_cases hk : k = 0
    · simp [W_H, hk]
    · simp [W_H, hk]
  have e4 : (fun p => decide (W k (Step.u :: p))) = fun p => decide (W (k + 1) p) := by
    funext p
    simp [W_u]
  rw [e1, e2, e3, e4]

/-- The generating function of the paths counted from height `k`. -/
noncomputable def Φ (k : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (g (n + 1) k : ℚ)

/-- The constant series 1 at height 0, and 0 elsewhere. -/
noncomputable def δ (k : ℤ) : ℚ⟦X⟧ := if k = 0 then 1 else 0
/-- The (1,0)-steps are allowed away from level 0. -/
noncomputable def c (k : ℤ) : ℚ⟦X⟧ := if k = 0 then 0 else 1

lemma Φ_rec (k : ℤ) :
    Φ k = δ k + X * (c k * Φ k + Φ (k - 1) + X * (c k * Φ k + Φ (k + 1))) := by
  ext n
  rcases n with _ | _ | m
  · by_cases hk : k = 0 <;> simp [Φ, δ, g_one, hk]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff 1 (δ k) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk, map_add, coeff_zero_X_mul, add_zero, zero_add]
    rw [g_two]
    by_cases hk : k = 0
    · simp [c, hk, g_zero]
    · simp [c, hk, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 2) (δ k) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk, map_add, coeff_succ_X_mul, zero_add]
    rw [g_two]
    by_cases hk : k = 0
    · simp [c, hk]
    · simp [c, hk]
      ring

lemma uniq (D : ℤ → ℚ⟦X⟧)
    (hD : ∀ k, D k = X * (c k * D k + D (k - 1) + X * (c k * D k + D (k + 1)))) :
    ∀ k, D k = 0 := by
  have hd : ∀ n : ℕ, ∀ k, X ^ n ∣ D k := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      rw [hD k, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (Dvd.dvd.mul_left (ih k) _) (ih (k - 1))) (Dvd.dvd.mul_left
        (dvd_add (Dvd.dvd.mul_left (ih k) _) (ih (k + 1))) _)
  intro k
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) k)) n (by omega)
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

lemma S_one : coeff 1 S = -1 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.antidiagonal_succ] at h
  simp [R, coeff_X_pow, S_const, ← map_ofNat C, coeff_C_mul, coeff_C] at h
  linarith

/-- The kernel polynomial. -/
noncomputable def A : ℚ⟦X⟧ := 1 - X - X ^ 2

lemma R_eq : R = A ^ 2 - 4 * X ^ 3 := by
  simp only [R, A]
  ring

/-- The small root of `ν ^ 2 - A ν + X ^ 3 = 0`. -/
noncomputable def nu : ℚ⟦X⟧ := PowerSeries.C (1 / 2 : ℚ) * (A - S)

lemma two_nu : 2 * nu = A - S := by
  rw [nu, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma nu_quad : nu ^ 2 - A * nu + X ^ 3 = 0 := by
  have h4 : (4 : ℚ⟦X⟧) * (nu ^ 2 - A * nu + X ^ 3) = 0 := by
    have h := S_sq
    rw [R_eq] at h
    linear_combination (2 * nu - A - S) * two_nu + h
  rcases mul_eq_zero.1 h4 with h | h
  · have h' := congrArg constantCoeff h
    rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at h'
    norm_num at h'
  · exact h

lemma nu_zero : constantCoeff nu = 0 := by
  simp [nu, A, S_const]

lemma nu_one : coeff 1 nu = 0 := by
  simp [nu, A, S_one, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]

/-- `ν / X`. -/
noncomputable def lam : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) nu
/-- `ν / X ^ 2`. -/
noncomputable def mu : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) nu

lemma nu_lam : nu = X * lam := by
  ext n
  rcases n with _ | n
  · simp [nu_zero]
  · simp [lam, coeff_succ_X_mul]

lemma nu_mu : nu = X ^ 2 * mu := by
  ext n
  rcases n with _ | _ | n
  · simp [nu_zero]
  · simp [nu_one, coeff_X_pow_mul']
  · simp [mu, coeff_X_pow_mul']

lemma lam_quad : X * lam ^ 2 - A * lam + X ^ 2 = 0 := by
  have h : X * (X * lam ^ 2 - A * lam + X ^ 2) = 0 := by
    have h0 := nu_quad
    rw [nu_lam] at h0
    linear_combination h0
  exact (mul_eq_zero.1 h).resolve_left X_ne_zero

lemma mu_quad : X ^ 2 * mu ^ 2 - A * mu + X = 0 := by
  have h : X ^ 2 * (X ^ 2 * mu ^ 2 - A * mu + X) = 0 := by
    have h0 := nu_quad
    rw [nu_mu] at h0
    linear_combination h0
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 X_ne_zero)

lemma lam_mu : A - X * lam - X ^ 2 * mu = S := by
  linear_combination -two_nu + nu_lam + nu_mu

/-- The value at height 0: 1/(S + x + x^2). -/
noncomputable def F : ℚ⟦X⟧ := (S + X + X ^ 2)⁻¹

lemma F_inv : (S + X + X ^ 2) * F = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [S_const])

/-- The candidate generating functions. -/
noncomputable def Ψ (k : ℤ) : ℚ⟦X⟧ :=
  if 0 ≤ k then F * mu ^ k.toNat else F * lam ^ (-k).toNat

lemma Ψ_nat (j : ℕ) : Ψ (j : ℤ) = F * mu ^ j := by
  simp [Ψ]

lemma Ψ_neg (j : ℕ) : Ψ (-((j + 1 : ℕ) : ℤ)) = F * lam ^ (j + 1) := by
  simp only [Ψ]
  rw [if_neg (by omega)]
  congr 2

lemma Ψ_rec (k : ℤ) :
    Ψ k = δ k + X * (c k * Ψ k + Ψ (k - 1) + X * (c k * Ψ k + Ψ (k + 1))) := by
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rcases j with _ | j
    · have e1 : Ψ ((0 : ℕ) : ℤ) = F := by rw [Ψ_nat]; simp
      have e2 : Ψ (((0 : ℕ) : ℤ) + 1) = F * mu := by
        rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by simp, Ψ_nat, pow_one]
      have e3 : Ψ (((0 : ℕ) : ℤ) - 1) = F * lam := by
        rw [show ((0 : ℕ) : ℤ) - 1 = -((0 + 1 : ℕ) : ℤ) by simp, Ψ_neg, zero_add, pow_one]
      have e4 : δ ((0 : ℕ) : ℤ) = 1 := by simp [δ]
      have e5 : c ((0 : ℕ) : ℤ) = 0 := by simp [c]
      rw [e1, e2, e3, e4, e5]
      have hl := lam_mu
      simp only [A] at hl
      linear_combination F_inv + F * hl
    · have e1 : Ψ (((j + 1 : ℕ) : ℤ) + 1) = F * mu ^ (j + 2) := by
        rw [show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by push_cast; ring, Ψ_nat]
      have e2 : Ψ (((j + 1 : ℕ) : ℤ) - 1) = F * mu ^ j := by
        rw [show ((j + 1 : ℕ) : ℤ) - 1 = ((j : ℕ) : ℤ) by push_cast; ring, Ψ_nat]
      have e3 : δ ((j + 1 : ℕ) : ℤ) = 0 := by simp [δ]; omega
      have e4 : c ((j + 1 : ℕ) : ℤ) = 1 := by simp [c]; omega
      rw [e1, e2, e3, e4, Ψ_nat]
      have hl := mu_quad
      simp only [A] at hl
      linear_combination (-(F * mu ^ j)) * hl
  · rcases j with _ | j
    · simp only [Nat.cast_zero, neg_zero]
      have e1 : Ψ 0 = F := by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by simp, Ψ_nat]; simp
      have e2 : Ψ (0 + 1) = F * mu := by
        rw [show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by simp, Ψ_nat, pow_one]
      have e3 : Ψ (0 - 1) = F * lam := by
        rw [show (0 : ℤ) - 1 = -((0 + 1 : ℕ) : ℤ) by simp, Ψ_neg, zero_add, pow_one]
      have e4 : δ 0 = 1 := by simp [δ]
      have e5 : c 0 = 0 := by simp [c]
      rw [e1, e2, e3, e4, e5]
      have hl := lam_mu
      simp only [A] at hl
      linear_combination F_inv + F * hl
    · have e1 : Ψ (-((j + 1 : ℕ) : ℤ) - 1) = F * lam ^ (j + 2) := by
        rw [show -((j + 1 : ℕ) : ℤ) - 1 = -((j + 1 + 1 : ℕ) : ℤ) by push_cast; ring, Ψ_neg]
      have e2 : Ψ (-((j + 1 : ℕ) : ℤ) + 1) = F * lam ^ j := by
        rcases j with _ | j
        · rw [show -(((0 : ℕ) + 1 : ℕ) : ℤ) + 1 = ((0 : ℕ) : ℤ) by simp, Ψ_nat]
          simp
        · rw [show -((j + 1 + 1 : ℕ) : ℤ) + 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, Ψ_neg]
      have e3 : δ (-((j + 1 : ℕ) : ℤ)) = 0 := by simp [δ]; omega
      have e4 : c (-((j + 1 : ℕ) : ℤ)) = 1 := by simp [c]; omega
      rw [e1, e2, e3, e4, Ψ_neg]
      have hl := lam_quad
      simp only [A] at hl
      linear_combination (-(F * lam ^ j)) * hl

lemma Φ_eq_Ψ (k : ℤ) : Φ k = Ψ k := by
  have := uniq (fun k => Φ k - Ψ k) (fun k => by
    have e1 := Φ_rec k
    have e2 := Ψ_rec k
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this k)

lemma a_eq_g (n : ℕ) : a n = g (n + 1) 0 := by
  classical
  let L := (ws (n + 1)).filter (fun p => decide (W 0 p))
  have e : {p : List Step // pathWeight p = n ∧ endHeight p = 0 ∧ 0 ∉ levelHeights 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by simp [L, mem_ws, W])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma G_eq : G = F := by
  have hQ : (1 - 2 * X - 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧) * (1 - 2 * X - 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hQe : (S - X - X ^ 2) * (S + X + X ^ 2) = 1 - 2 * X - 2 * X ^ 2 - 4 * X ^ 3 := by
    have := S_sq
    unfold R at this
    linear_combination this
  have hF := F_inv
  simp only [G]
  linear_combination (-((S - X - X ^ 2) * (1 - 2 * X - 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹)) * hF + F * hQ + (F * (1 - 2 * X - 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹) * hQe

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  rw [G_eq, a_eq_g]
  have e : Ψ 0 = F := by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by simp, Ψ_nat]; simp
  rw [e] at h
  simpa [Φ] using h

/-- The recurrence for the coefficients of the g.f. (the former edition's theorem; the argument
follows the proof of oeis-a182894 on upstream main). -/
theorem G_rec : ∀ n : ℕ, 7 ≤ n →
    (n : ℚ) * coeff n G + (-4 * (n : ℚ) + 3) * coeff (n - 1) G + ((n : ℚ) - 3) * coeff (n - 2) G
      + (-3) * coeff (n - 3) G + (15 * (n : ℚ) - 42) * coeff (n - 4) G
      + (6 * (n : ℚ) - 18) * coeff (n - 5) G + (6 * (n : ℚ) - 24) * coeff (n - 6) G
      + (-4 * (n : ℚ) + 24) * coeff (n - 7) G = 0 := by
  let D := d⁄dX ℚ
  have ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
      2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
    rw [q]; simp [D]; ring
  have s : S ^ 2 = R := S_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold G
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q : C 2 * D A - C 8 * D A * X + C 2 * D A * X ^ 2 + C 30 * D A * X ^ 4
      + C 12 * D A * X ^ 5 + C 12 * D A * X ^ 6 - C 8 * D A * X ^ 7 - C 2 * A - C 2 * A * X
      - C 6 * A * X ^ 2 + C 36 * A * X ^ 3 + C 24 * A * X ^ 4 + C 24 * A * X ^ 5
      - C 8 * A * X ^ 6 = -C 2 - C 2 * X + C 6 * X ^ 2 + C 4 * X ^ 4 := by
    have h := ode S (1) (A * (1 - 2 * X - 2 * X ^ 2 - 4 * X ^ 3) - (-X - X ^ 2)) (by
      rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [D, s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 6)) q
  rcases k with _ | k <;> simp [D, coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 2 * c

end OMA.P_oeis_a182894_c2

open OMA.P_oeis_a182894_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182894_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact G_rec n hn
