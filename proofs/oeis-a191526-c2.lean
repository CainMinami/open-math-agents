import OMAStatements.S_oeis_a191526_c2
import Mathlib

namespace OMA.P_oeis_a191526_c2

open OMA.S_oeis_a191526_c2 PowerSeries

/-- Left factors from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsLeftFactor h p ∧ NoHill h p

lemma W_nil (h : ℕ) : W h [] := by simp [W, IsLeftFactor, NoHill]

lemma W_U1 (h : ℕ) : W h [Step.U] := by
  rcases h with _ | h <;> simp [W, IsLeftFactor, NoHill]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  rcases h with _ | h <;> simp [W, IsLeftFactor, NoHill]

lemma W_UD (h : ℕ) (r : List Step) : W h (Step.U :: Step.D :: r) ↔ h ≠ 0 ∧ W h r := by
  rcases h with _ | h <;> simp [W, IsLeftFactor, NoHill]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsLeftFactor]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsLeftFactor, NoHill]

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
/-- The number of step lists of length `m` counted from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h p))

open Classical in
/-- Those that start with an up step. -/
noncomputable def gU (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h (Step.U :: p)))

lemma g_zero (h : ℕ) : g 0 h = 1 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ (m h : ℕ) :
    g (m + 1) h = gU m h + (if h = 0 then 0 else g m (h - 1)) := by
  classical
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def]
  have e3 : List.countP (fun p => decide (W h (Step.D :: p))) (ws m) =
      (if h = 0 then 0 else List.countP (fun p => decide (W (h - 1) p)) (ws m)) := by
    rcases h with _ | h
    · simp [W_D0]
    · simp [W_D]
  rw [e3]

lemma gU_zero (h : ℕ) : gU 0 h = 1 := by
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
  have e3 : (fun p => decide (W (h + 1) (Step.D :: p))) = fun p => decide (W h p) := by
    funext p
    simp [W_D]
  rw [e1, e3]
  by_cases hh : h = 0
  · simp [W_UD, hh]
  · simp [W_UD, hh]

lemma g_one (h : ℕ) : g 1 h = 1 + (if h = 0 then 0 else 1) := by
  rw [g_succ, gU_zero]
  split_ifs <;> simp [g_zero]

lemma g_two (m h : ℕ) :
    (g (m + 2) h : ℚ) = g (m + 1) (h + 1) +
      (if h = 0 then 0 else (g (m + 1) (h - 1) : ℚ)) - (if h = 0 then (g m h : ℚ) else 0) := by
  have e1 := g_succ (m + 1) h
  have e2 := gU_succ m h
  by_cases h0 : h = 0 <;> simp [h0] at e1 e2 ⊢ <;> push_cast [e1, ← e2] <;> ring

/-- The generating function of the left factors counted from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

/-- The coefficient series of the recurrence. -/
noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e0 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma Φ_rec (h : ℕ) :
    Φ h = 1 + X * (Φ (h + 1) + c2 h * Φ (h - 1) - e0 h * (X * Φ h)) := by
  ext n
  rcases n with _ | _ | m
  · simp [Φ, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, coeff_mk]
    rw [g_one]
    by_cases h0 : h = 0
    · simp [c2, e0, h0, g_zero]
    · simp [c2, e0, h0, g_zero]
      norm_num
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, coeff_mk]
    rw [g_two]
    by_cases h0 : h = 0 <;> simp [c2, e0, h0, coeff_succ_X_mul]

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + c2 h * D (h - 1) - e0 h * (X * D h))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_sub (dvd_add (ih (h + 1)) (Dvd.dvd.mul_left (ih (h - 1)) _))
        (Dvd.dvd.mul_left (Dvd.dvd.mul_left (ih h) _) _)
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

/-- x times the Catalan g.f. at x^2: (1 - S)/(2x). -/
noncomputable def lam : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

lemma X_lam : X * lam = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [lam]

lemma S_eq : S = 1 - 2 * (X * lam) := by
  rw [X_lam, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma lam_quad : X * lam ^ 2 - lam + X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * lam ^ 2 - lam + X)) = 0 := by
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

/-- The factor 1 - x lam + x^2. -/
noncomputable def D3 : ℚ⟦X⟧ := 1 - X * lam + X ^ 2

lemma D3_inv : D3 * D3⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [D3])

/-- 1/(1 - 2x). -/
noncomputable def A : ℚ⟦X⟧ := (1 - 2 * X : ℚ⟦X⟧)⁻¹

lemma A_inv : (1 - 2 * X) * A = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])

/-- The coefficient of the decaying part. -/
noncomputable def B : ℚ⟦X⟧ := -(A * X * (1 + X)) * D3⁻¹

lemma B_D3 : B * D3 = -(A * X * (1 + X)) := by
  have := D3_inv
  simp only [B]
  linear_combination (-(A * X * (1 + X))) * this

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := A + B * lam ^ h

lemma Ψ_rec (h : ℕ) :
    Ψ h = 1 + X * (Ψ (h + 1) + c2 h * Ψ (h - 1) - e0 h * (X * Ψ h)) := by
  rcases h with _ | k
  · simp only [Ψ, c2, e0, if_true, zero_add, pow_zero, pow_one, zero_mul, add_zero, mul_one]
    have h1 := B_D3
    have h2 := A_inv
    unfold D3 at h1
    linear_combination h1 + h2
  · simp only [Ψ, c2, e0, show ¬ (k + 1 = 0) by omega, if_false, zero_mul, sub_zero, one_mul,
      show k + 1 - 1 = k by omega]
    have h2 := A_inv
    linear_combination h2 + (-(B * lam ^ k)) * lam_quad

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => by
    have e1 := Φ_rec h
    have e2 := Ψ_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = n ∧ IsLeftFactor 0 p ∧ NoHill 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma G_eq : G = X * Ψ 0 := by
  have hQ : (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧) *
      (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hD := D3_inv
  have hA := A_inv
  have key : (-1 + 3 * X - 2 * X ^ 2 + (1 + X) * S) * (1 - 2 * X) * D3 =
      X * (1 - X - X * lam) * (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3) := by
    unfold D3
    linear_combination ((1 + X) * (1 - 2 * X) * (1 - X * lam + X ^ 2)) * S_eq +
      (-2 * X * (X + 1) * (2 * X - 1)) * lam_quad
  simp only [G, Ψ, B, D3, pow_zero, mul_one]
  unfold D3 at hD key
  linear_combination
    (-((-1 + 3 * X - 2 * X ^ 2 + (1 + X) * S) *
      (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹) * ((1 - 2 * X) * A)) * hD +
    (-((-1 + 3 * X - 2 * X ^ 2 + (1 + X) * S) *
      (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹)) * hA +
    (A * (1 - X * lam + X ^ 2)⁻¹ * (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹) * key +
    (X * A * (1 - X - X * lam) * (1 - X * lam + X ^ 2)⁻¹) * hQ + (X * A) * hD

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  rw [G_eq, coeff_succ_X_mul, ← Φ_eq_Ψ, a_eq_g]
  simp [Φ]

/-- The recurrence for the coefficients of the series (the former edition's theorem; the argument
follows the proof of oeis-a191526 on upstream main). -/
theorem G_rec : ∀ n : ℕ, 4 ≤ n →
    (-6 * (n : ℚ) ^ 2 + 14 * (n : ℚ) + 20) * coeff (n + 1) G
      + (12 * (n : ℚ) - 60) * coeff (n - 1 + 1) G
      + (21 * (n : ℚ) ^ 2 - 97 * (n : ℚ) + 122) * coeff (n - 2 + 1) G
      + (6 * (n : ℚ) - 30) * coeff (n - 3 + 1) G
      + (12 * (n : ℚ) ^ 2 - 52 * (n : ℚ) + 56) * coeff (n - 4 + 1) G = 0 := by
  let D := d⁄dX ℚ
  have ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
      2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
    rw [q]; simp [D]; ring
  have s : S ^ 2 = R := S_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold G
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      -C 24 * D (D A) * X + C 84 * D (D A) * X ^ 3 + C 48 * D (D A) * X ^ 5 + C 80 * D A
        + C 48 * D A * X - C 136 * D A * X ^ 2 + C 24 * D A * X ^ 3 + C 128 * D A * X ^ 4
        - C 240 * A + C 184 * A * X - C 72 * A * X ^ 2 + C 32 * A * X ^ 3 =
      C 80 - C 80 * X := by
    refine mul_left_cancel₀ (a := (1 - 3 * X + 4 * X ^ 3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 + X)
      (A * (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3) - (-1 + 3 * X - 2 * X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [D, s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-3 * X + 6 * X ^ 2) * h2 + (10 - 26 * X) * h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;>
    simp [D, coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

end OMA.P_oeis_a191526_c2

open OMA.P_oeis_a191526_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191526_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact G_rec n hn
