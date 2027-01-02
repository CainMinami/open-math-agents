import OMAStatements.S_oeis_a152225_c2
import Mathlib

namespace OMA.P_oeis_a152225_c2

open OMA.S_oeis_a152225_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsDyck h p ∧ NoBad h p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsDyck, NoBad]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsDyck]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsDyck]

lemma W_D1 (h : ℕ) : W (h + 1) [Step.D] ↔ h = 0 := by simp [W, IsDyck, NoBad]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsDyck, NoBad]

lemma W_UD (h : ℕ) (r : List Step) :
    W h (Step.U :: Step.D :: r) ↔ (h + 1) % 3 ≠ 0 ∧ W (h + 1) (Step.D :: r) := by
  simp only [W, IsDyck, NoBad]
  tauto

lemma W_DD (h : ℕ) (r : List Step) :
    W (h + 1) (Step.D :: Step.D :: r) ↔ W h (Step.D :: r) := by
  simp [W, IsDyck, NoBad]

lemma W_DU (h : ℕ) (r : List Step) :
    W (h + 1) (Step.D :: Step.U :: r) ↔ h % 3 ≠ 2 ∧ W h (Step.U :: r) := by
  simp only [W, IsDyck, NoBad, Nat.add_sub_cancel]
  tauto

lemma len_ge : ∀ (p : List Step) (h : ℕ), IsDyck h p → h ≤ p.length
  | [], h, hp => by simp only [IsDyck] at hp; simp [hp]
  | Step.U :: q, h, hp => by
    have := len_ge q (h + 1) hp
    simp only [List.length_cons]; omega
  | Step.D :: q, 0, _ => by simp
  | Step.D :: q, h + 1, hp => by
    have := len_ge q h hp
    simp only [List.length_cons]; omega

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.D)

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
    refine List.Nodup.append (h0.map List.cons_injective) (h0.map List.cons_injective) ?_
    simp [List.disjoint_left]

open Classical in
/-- The number of step lists of length `L` counted from height `h`. -/
noncomputable def g (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h p))

open Classical in
/-- Those that, after a U step from height `h`, are counted. -/
noncomputable def gU (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h (Step.U :: p)))

open Classical in
/-- Those that, after a D step down to height `h`, are counted. -/
noncomputable def gD (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W (h + 1) (Step.D :: p)))

/-- The weight of a peak at height `k`. -/
def cP (k : ℕ) : ℚ := if k % 3 = 0 then 0 else 1

/-- The weight of a valley at height `k`. -/
def cV (k : ℕ) : ℚ := if k % 3 = 2 then 0 else 1

lemma gU_lt (L h : ℕ) (hl : L < h + 1) : gU L h = 0 := by
  classical
  rw [gU, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p (h + 1) hw.1
  omega

lemma gD_lt (L h : ℕ) (hl : L < h) : gD L h = 0 := by
  classical
  rw [gD, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p h hw.1
  omega

lemma g_zero0 : g 0 0 = 1 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = gU L 0 := by
  classical
  simp [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_D0]

lemma gU_succ (L h : ℕ) : (gU (L + 1) h : ℚ) = gU L (h + 1) + cP (h + 1) * gD L h := by
  classical
  simp only [gD, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU, W_UD]
  by_cases hk : (h + 1) % 3 = 0
  · simp [hk, cP]
  · simp [hk, cP]

lemma gD_zero0 : gD 0 0 = 1 := by
  classical
  simp [gD, ws, W_D1]

lemma gD_succ0 (L : ℕ) : gD (L + 1) 0 = gU L 0 := by
  classical
  simp only [gD, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_DD, W_DU]
  simp [W_D0]

lemma gD_succ (L h : ℕ) : (gD (L + 1) (h + 1) : ℚ) = gD L h + cV (h + 1) * gU L (h + 1) := by
  classical
  simp only [gD, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_DD, W_DU]
  by_cases hk : (h + 1) % 3 = 2
  · simp [hk, cV]
  · simp [hk, cV]; ring

/-- The generating functions by semilength. -/
noncomputable def Φ : ℚ⟦X⟧ := PowerSeries.mk fun m => (g (2 * m) 0 : ℚ)
noncomputable def V (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gU (2 * m + h + 1) h : ℚ)
noncomputable def T (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gD (2 * m + h) h : ℚ)

lemma Φ_eq : Φ = 1 + X * V 0 := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero0]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, V, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (m + 1) = (2 * m + 0 + 1) + 1 by ring, g_succ0]

lemma V_rec (h : ℕ) : V h = X * V (h + 1) + C (cP (h + 1)) * T h := by
  ext n
  simp only [T, V, coeff_mk, map_add, coeff_C_mul]
  rw [show 2 * n + h + 1 = (2 * n + h) + 1 by ring, gU_succ]
  rcases n with _ | k
  · simpa using gU_lt h (h + 1) (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]

lemma T_zero : T 0 = 1 + X * V 0 := by
  ext n
  rcases n with _ | m
  · simp [T, gD_zero0]
  · rw [map_add, coeff_succ_X_mul]
    simp only [T, V, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (m + 1) + 0 = (2 * m + 0 + 1) + 1 by ring, gD_succ0]

lemma T_succ (h : ℕ) : T (h + 1) = T h + C (cV (h + 1)) * (X * V (h + 1)) := by
  ext n
  simp only [T, V, coeff_mk, map_add, coeff_C_mul]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, gD_succ]
  rcases n with _ | k
  · simp; right; exact gU_lt h (h + 1) (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]

lemma uniq (DV DT : ℕ → ℚ⟦X⟧) (c1 c2 : ℕ → ℚ)
    (hV : ∀ h, DV h = X * DV (h + 1) + C (c1 h) * DT h)
    (h0 : DT 0 = X * DV 0) (hs : ∀ h, DT (h + 1) = DT h + C (c2 h) * (X * DV (h + 1))) :
    ∀ h, DT h = 0 := by
  have hd : ∀ n : ℕ, (∀ h, X ^ n ∣ DT h) ∧ (∀ h, X ^ n ∣ DV h) := by
    intro n
    induction n with
    | zero => exact ⟨fun h => by simp, fun h => by simp⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      have hD : ∀ h, X ^ (n + 1) ∣ DT h := by
        intro h
        induction h with
        | zero => rw [h0]; exact xs _ (ih2 0)
        | succ h ih4 => rw [hs h]; exact dvd_add ih4 (Dvd.dvd.mul_left (xs _ (ih2 _)) _)
      refine ⟨hD, fun h => ?_⟩
      rw [hV h]
      exact dvd_add (xs _ (ih2 _)) (Dvd.dvd.mul_left (hD h) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 ((hd (n + 1)).1 h)) n (by omega)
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

lemma S_one : coeff 1 S = -2 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

/-- The numerator 1 - 2x + 2x^2 - S divided by x^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) (1 - 2 * X + 2 * X ^ 2 - S)

lemma X2M : X ^ 2 * M = 1 - 2 * X + 2 * X ^ 2 - S := by
  ext n
  rcases n with _ | _ | n
  · simp [S_const]
  · simp [S_one, coeff_X_pow_mul', coeff_X_pow, ← map_ofNat C]
  · simp [coeff_X_pow_mul', M, ← map_ofNat C, coeff_X_pow]

/-- The series of the entry. -/
noncomputable def F : ℚ⟦X⟧ := M * (2 : ℚ⟦X⟧)⁻¹

lemma hQ : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma FQ : F * 2 = M := by
  unfold F
  linear_combination M * hQ

lemma X2F : X ^ 2 * F = G := by
  unfold F G
  rw [← mul_assoc, X2M]

lemma S_eq : S = (1 - 2 * X + 2 * X ^ 2) - 2 * X ^ 2 * F := by
  linear_combination X2M + X ^ 2 * FQ

lemma hquad : X ^ 2 * F ^ 2 - (1 - 2 * X + 2 * X ^ 2) * F + (1 - X + X ^ 2) = 0 := by
  have h4 : (4 * X ^ 2) * (X ^ 2 * F ^ 2 - (1 - 2 * X + 2 * X ^ 2) * F + (1 - X + X ^ 2)) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 2) h'
    simp [← map_ofNat C, coeff_X_pow] at this
  · exact h'

/-- The three excursion series, by the height of their base modulo 3. -/
noncomputable def q0 : ℚ⟦X⟧ := F - 1
noncomputable def q2 : ℚ⟦X⟧ := 1 + X * (F - 1)
noncomputable def q1 : ℚ⟦X⟧ := (1 - X * q2)⁻¹

lemma hq1 : q1 * (1 - X * q2) = 1 := PowerSeries.inv_mul_cancel _ (by simp [q2])

lemma hF1 : F * (1 - X * q1) = 1 := by
  have h := hq1
  have hq := hquad
  unfold q2 at h
  linear_combination (-q1) * hq + (-(q1 * X * F) - (F * (1 - X * q1) - 1)) * h

noncomputable def qq (k : ℕ) : ℚ⟦X⟧ := if k % 3 = 0 then q0 else if k % 3 = 1 then q1 else q2
noncomputable def tt (k : ℕ) : ℚ⟦X⟧ := if k % 3 = 0 then F else if k % 3 = 1 then q1 else 1

lemma rel_q (k : ℕ) : qq k = X * qq (k + 1) * tt k + C (cP k) := by
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with hk | hk | hk
  · have hk' : (k + 1) % 3 = 1 := by omega
    simp only [qq, tt, cP, hk, hk', if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega), map_zero]
    simp only [q0]
    linear_combination hF1
  · have hk' : (k + 1) % 3 = 2 := by omega
    simp only [qq, tt, cP, hk, hk', if_neg (show (1 : ℕ) ≠ 0 by omega),
      if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega), if_pos, map_one]
    linear_combination hq1
  · have hk' : (k + 1) % 3 = 0 := by omega
    simp only [qq, tt, cP, hk, hk', if_neg (show (2 : ℕ) ≠ 0 by omega),
      if_neg (show (2 : ℕ) ≠ 1 by omega), if_pos, map_one]
    simp only [q0, q2]
    ring

lemma rel_t (k : ℕ) : tt k = 1 + C (cV k) * (X * qq (k + 1) * tt k) := by
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with hk | hk | hk
  · have hk' : (k + 1) % 3 = 1 := by omega
    simp only [qq, tt, cV, hk, hk', if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega),
      if_neg (show (0 : ℕ) ≠ 2 by omega), map_one]
    linear_combination hF1
  · have hk' : (k + 1) % 3 = 2 := by omega
    simp only [qq, tt, cV, hk, hk', if_neg (show (1 : ℕ) ≠ 0 by omega),
      if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega),
      if_neg (show (1 : ℕ) ≠ 2 by omega), if_pos, map_one]
    linear_combination hq1
  · simp only [qq, tt, cV, hk, if_neg (show (2 : ℕ) ≠ 0 by omega),
      if_neg (show (2 : ℕ) ≠ 1 by omega), if_pos, map_zero]
    ring

/-- The candidate solution. -/
noncomputable def ΨT (h : ℕ) : ℚ⟦X⟧ := ∏ j ∈ Finset.range (h + 1), tt j
noncomputable def ΨV (h : ℕ) : ℚ⟦X⟧ := qq (h + 1) * ΨT h

lemma ΨT_succ (h : ℕ) : ΨT (h + 1) = tt (h + 1) * ΨT h := by
  rw [ΨT, Finset.prod_range_succ, mul_comm, ΨT]

lemma T_eq (h : ℕ) : T h = ΨT h := by
  have key := uniq (fun h => V h - ΨV h) (fun h => T h - ΨT h) (fun h => cP (h + 1))
    (fun h => cV (h + 1))
    (fun h => by
      have e1 := V_rec h
      have e2 : ΨV h = X * ΨV (h + 1) + C (cP (h + 1)) * ΨT h := by
        have r := rel_q (h + 1)
        simp only [ΨV, ΨT_succ]
        linear_combination ΨT h * r
      linear_combination e1 - e2)
    (by
      have e1 := T_zero
      have e2 : ΨT 0 = 1 + X * ΨV 0 := by
        have r := rel_t 0
        have c0 : cV 0 = 1 := by simp [cV]
        simp only [c0, map_one, one_mul] at r
        simp only [ΨV, ΨT, zero_add, Finset.prod_range_one]
        linear_combination r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := T_succ h
      have e2 : ΨT (h + 1) = ΨT h + C (cV (h + 1)) * (X * ΨV (h + 1)) := by
        have r := rel_t (h + 1)
        simp only [ΨV, ΨT_succ]
        linear_combination ΨT h * r
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (key h)

lemma a_eq_g (n : ℕ) : a n = g (2 * n) 0 := by
  classical
  let L := (ws (2 * n)).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoBad 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 2) G := by
  have hΦ : Φ = F := by
    rw [Φ_eq, ← T_zero, T_eq]
    simp [ΨT, tt]
  have h := congrArg (coeff n) hΦ
  simp only [Φ, coeff_mk] at h
  rw [a_eq_g, h, ← X2F, coeff_X_pow_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2) G

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
argument is the proof of oeis-a152225 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 2) * pa n + (-4 * (n : ℚ) - 2) * pa (n - 1)
      + (4 * (n : ℚ) - 4) * pa (n - 2) + (-4 * (n : ℚ) + 10) * pa (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Apply the binomial identity before expanding the radicand.
  have hS : S ^ 2 = R := by
    rw [sq, S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold pa G
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- The polynomial differential equation encodes the recurrence.
  have key :
      (4 - 16 * X + 16 * X ^ 2 - 16 * X ^ 3) * d⁄dX ℚ G + (8 - 16 * X + 24 * X ^ 2) * G =
      8 * X - 12 * X ^ 2 + 8 * X ^ 3 - 8 * X ^ 4 := by
    linear_combination (2 - 8*X + 8*X^2 - 8*X^3)*h2 + (4 - 8*X + 12*X^2)*hG -
      S*h1 + 2*d⁄dX ℚ S*hS
  have h := congrArg (coeff (m+5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a152225_c2

open OMA.P_oeis_a152225_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a152225_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
