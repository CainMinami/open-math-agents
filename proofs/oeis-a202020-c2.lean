import OMAStatements.S_oeis_a202020_c2
import Mathlib

namespace OMA.P_oeis_a202020_c2

open OMA.S_oeis_a202020_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ 1 ∉ peakLevels h p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, peakLevels]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsMotzkin, peakLevels]

lemma W_UH (h : ℕ) (c : Fin 4) (r : List Step) :
    W h (Step.U :: Step.H c :: r) ↔ W (h + 1) (Step.H c :: r) := by
  simp [W, IsMotzkin, peakLevels]

lemma W_UD (h : ℕ) (r : List Step) : W h (Step.U :: Step.D :: r) ↔ h ≠ 0 ∧ W h r := by
  simp only [W, IsMotzkin, peakLevels, List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e => h2 (by omega), h1, h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨h1, fun e => h2 (by omega), h3⟩

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsMotzkin]

lemma W_H (h : ℕ) (c : Fin 4) (p : List Step) : W h (Step.H c :: p) ↔ W h p := by
  simp [W, IsMotzkin, peakLevels]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, peakLevels]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons (Step.H 0)) ++
      (ws n).map (List.cons (Step.H 1)) ++ (ws n).map (List.cons (Step.H 2)) ++
      (ws n).map (List.cons (Step.H 3)) ++ (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    rcases x with _ | c | _
    · simp [ws, ih]
    · fin_cases c <;> simp [ws, ih]
    · simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0]
    all_goals aesop

open Classical in
/-- The number of step lists of length `m` counted from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h p))

open Classical in
/-- Those that start with an up step. -/
noncomputable def gU (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h (Step.U :: p)))

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, ws, W_nil, hh]

open Classical in
lemma countP_H (m h : ℕ) (c : Fin 4) :
    (ws m).countP (fun p => decide (W h (Step.H c :: p))) = g m h := by
  classical
  simp only [g, W_H]

lemma g_succ (m h : ℕ) :
    g (m + 1) h = gU m h + 4 * g m h + (if h = 0 then 0 else g m (h - 1)) := by
  classical
  have e := countP_H m h
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def] at e ⊢
  have e3 : List.countP (fun p => decide (W h (Step.D :: p))) (ws m) =
      (if h = 0 then 0 else List.countP (fun p => decide (W (h - 1) p)) (ws m)) := by
    rcases h with _ | h
    · simp [W_D0]
    · simp [W_D]
  rw [e 0, e 1, e 2, e 3, e3]
  ring

lemma gU_zero (h : ℕ) : gU 0 h = 0 := by
  classical
  simp [gU, ws, W_U1]

lemma gU_succ (m h : ℕ) :
    gU (m + 1) h + (if h = 0 then g m h else 0) = g (m + 1) (h + 1) := by
  classical
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def]
  have e1 : (fun p => decide (W h (Step.U :: Step.U :: p))) =
      fun p => decide (W (h + 1) (Step.U :: p)) := by
    funext p
    simp [W_UU]
  have e2 : ∀ c : Fin 4, (fun p => decide (W h (Step.U :: Step.H c :: p))) =
      fun p => decide (W (h + 1) (Step.H c :: p)) := by
    intro c
    funext p
    simp [W_UH]
  have e3 : (fun p => decide (W (h + 1) (Step.D :: p))) = fun p => decide (W h p) := by
    funext p
    simp [W_D]
  rw [e1, e2 0, e2 1, e2 2, e2 3, e3]
  by_cases hh : h = 0
  · simp [W_UD, hh]
  · simp [W_UD, hh]

lemma g_one (h : ℕ) : g 1 h = 4 * g 0 h + (if h = 0 then 0 else g 0 (h - 1)) := by
  rw [g_succ, gU_zero, zero_add]

lemma g_two (m h : ℕ) :
    (g (m + 2) h : ℚ) = g (m + 1) (h + 1) + 4 * g (m + 1) h +
      (if h = 0 then 0 else (g (m + 1) (h - 1) : ℚ)) - (if h = 0 then (g m h : ℚ) else 0) := by
  have e1 := g_succ (m + 1) h
  have e2 := gU_succ m h
  by_cases h0 : h = 0 <;> simp [h0] at e1 e2 ⊢ <;>
    push_cast [e1, ← e2] <;> ring

/-- The generating function of the paths counted from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

/-- The coefficient series of the recurrence. -/
noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e0 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma Φ_rec (h : ℕ) :
    Φ h = δ h + X * (Φ (h + 1) + 4 * Φ h + c2 h * Φ (h - 1) - e0 h * (X * Φ h)) := by
  ext n
  rcases n with _ | _ | m
  · by_cases hh : h = 0 <;> simp [Φ, δ, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff 1 (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_one]
    by_cases h0 : h = 0
    · simp [c2, e0, h0, g_zero, ← map_ofNat PowerSeries.C]
    · simp [c2, e0, h0, g_zero, ← map_ofNat PowerSeries.C]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 2) (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_two]
    by_cases h0 : h = 0
    · simp [c2, e0, h0, ← map_ofNat PowerSeries.C]
    · simp [c2, e0, h0, ← map_ofNat PowerSeries.C]

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + 4 * D h + c2 h * D (h - 1) - e0 h * (X * D h))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_sub (dvd_add (dvd_add (ih (h + 1)) (Dvd.dvd.mul_left (ih h) _))
        (Dvd.dvd.mul_left (ih (h - 1)) _)) (Dvd.dvd.mul_left (Dvd.dvd.mul_left (ih h) _) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

/-- The radicand. -/
noncomputable def R : ℚ⟦X⟧ := 1 - 8 * X + 12 * X ^ 2

/-- The square root of the radicand with constant term 1. -/
noncomputable def S : ℚ⟦X⟧ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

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

/-- The square root with constant term 1 is unique. -/
lemma S_unique (T : ℚ⟦X⟧) (h1 : T ^ 2 = 1 - 8 * X + 12 * X ^ 2) (h2 : coeff 0 T = 1) : T = S := by
  have h : (T - S) * (T + S) = 0 := by
    have := S_sq
    unfold R at this
    linear_combination h1 - this
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    rw [map_add, S_const, ← coeff_zero_eq_constantCoeff_apply, h2, map_zero] at this
    norm_num at this

/-- Paths from height `h + 1` down to height `h`: (1 - 4x - S)/(2x). -/
noncomputable def lam : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - 4 * X - S))

lemma X_lam : X * lam = PowerSeries.C (1 / 2 : ℚ) * (1 - 4 * X - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [lam]

lemma S_eq : S = 1 - 4 * X - 2 * (X * lam) := by
  rw [X_lam, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma lam_quad : X * lam ^ 2 - (1 - 4 * X) * lam + X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * lam ^ 2 - (1 - 4 * X) * lam + X)) = 0 := by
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

/-- The value at height 0. -/
noncomputable def F : ℚ⟦X⟧ := (1 - 4 * X + X ^ 2 - X * lam)⁻¹

lemma F_inv : (1 - 4 * X + X ^ 2 - X * lam) * F = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := F * lam ^ h

lemma Ψ_rec (h : ℕ) :
    Ψ h = δ h + X * (Ψ (h + 1) + 4 * Ψ h + c2 h * Ψ (h - 1) - e0 h * (X * Ψ h)) := by
  rcases h with _ | k
  · simp only [Ψ, δ, c2, e0, if_true, zero_mul, add_zero, one_mul, pow_zero, mul_one]
    linear_combination F_inv
  · simp only [Ψ, δ, c2, e0, show ¬ (k + 1 = 0) by omega, if_false, zero_mul, sub_zero, one_mul,
      show k + 1 - 1 = k by omega, zero_add]
    linear_combination (-(F * lam ^ k)) * lam_quad

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => by
    have e1 := Φ_rec h
    have e2 := Ψ_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ 1 ∉ peakLevels 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma gf_eq : PowerSeries.mk (fun n => (a n : ℚ)) = F := by
  have h := Φ_eq_Ψ 0
  simp only [Ψ, pow_zero, mul_one] at h
  rw [← h]
  ext n
  simp [Φ, a_eq_g]

lemma gf_rel : PowerSeries.mk (fun n => (a n : ℚ)) * (2 * X ^ 4 - 8 * X ^ 3 + 4 * X ^ 2) =
    2 * X ^ 2 - 4 * X + 1 - S := by
  rw [gf_eq]
  linear_combination (2 * X * (X + lam)) * F_inv + (2 * X * F) * lam_quad + S_eq

/-- The recurrence for the coefficients of any such series (the former edition's theorem; the
argument follows the proof of oeis-a202020 on upstream main). -/
theorem rec_of (S G : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - 8 * X + 12 * X ^ 2)
    (h2 : G * (2 * X ^ 4 - 8 * X ^ 3 + 4 * X ^ 2) = 2 * X ^ 2 - 4 * X + 1 - S) :
    ∀ n : ℕ, 4 ≤ n →
      (4 + 2 * (n : ℚ)) * coeff n G + (-16 - 20 * (n : ℚ)) * coeff (n - 1) G +
        (-6 + 57 * (n : ℚ)) * coeff (n - 2) G + (44 - 56 * (n : ℚ)) * coeff (n - 3) G +
        (-12 + 12 * (n : ℚ)) * coeff (n - 4) G = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (16 * X ^ 4 - 64 * X ^ 5 + 80 * X ^ 6 - 32 * X ^ 7 + 4 * X ^ 8) * G =
      4 * X ^ 2 - 24 * X ^ 3 + 42 * X ^ 4 - 24 * X ^ 5 + 4 * X ^ 6
        + (-4 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4) * S := by
    linear_combination (4 * X ^ 2 - 8 * X ^ 3 + 2 * X ^ 4) * h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (2 * X - 20 * X ^ 2 + 57 * X ^ 3 - 56 * X ^ 4 + 12 * X ^ 5) +
      G * (4 - 36 * X + 108 * X ^ 2 - 124 * X ^ 3 + 36 * X ^ 4) = 4 - 12 * X + 12 * X ^ 2 :=
    mul_left_cancel₀ (show (X ^ 5 * (-64 + 256 * X - 320 * X ^ 2 + 128 * X ^ 3 - 16 * X ^ 4) :
        ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by
          simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by
      linear_combination (-8 * X ^ 2 + 80 * X ^ 3 - 228 * X ^ 4 + 224 * X ^ 5 - 48 * X ^ 6) * e2
        - (-16 * X + 208 * X ^ 2 - 752 * X ^ 3 + 912 * X ^ 4 - 240 * X ^ 5) * hD
        + (16 * X ^ 4 - 64 * X ^ 5 + 80 * X ^ 6 - 32 * X ^ 7 + 4 * X ^ 8) *
          (S * e1 - 2 * d⁄dX ℚ S * h1))
  have h := congrArg (coeff (m + 4)) h
  rcases m with _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith

end OMA.P_oeis_a202020_c2

open OMA.P_oeis_a202020_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a202020_c2.main := by
  refine ⟨fun T h1 h2 => ?_, fun n hn => ?_⟩
  · rw [S_unique T h1 h2]
    exact gf_rel
  · have hS : S ^ 2 = 1 - 8 * X + 12 * X ^ 2 := S_sq
    have h := rec_of S _ hS gf_rel n hn
    simpa using h
