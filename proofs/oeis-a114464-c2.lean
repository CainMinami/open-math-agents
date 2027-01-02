import OMAStatements.S_oeis_a114464_c2
import Mathlib

namespace OMA.P_oeis_a114464_c2

open OMA.S_oeis_a114464_c2 PowerSeries

/-- Paths from height `h`, after a run of `k` U steps, counted by the entry. -/
def W (h k : ℕ) (p : List Step) : Prop := IsDyck h p ∧ NoA2 h k p

lemma W_nil0 : W 0 0 [] := by simp [W, IsDyck, NoA2]

lemma W_nil (h k : ℕ) : ¬ W (h + 1) k [] := by simp [W, IsDyck]

lemma W_U (h k : ℕ) (q : List Step) : W h k (Step.U :: q) ↔ W (h + 1) (k + 1) q := by
  simp [W, IsDyck, NoA2]

lemma W_D0 (k : ℕ) (q : List Step) : ¬ W 0 k (Step.D :: q) := by simp [W, IsDyck]

lemma W_D (h k : ℕ) (q : List Step) :
    W (h + 1) k (Step.D :: q) ↔ ¬ (k = 2 ∧ (h + 1 - 2) % 2 = 0) ∧ W h 0 q := by
  simp only [W, IsDyck, NoA2, Nat.add_sub_cancel]
  tauto

lemma NoA2_big : ∀ (p : List Step) (h k : ℕ), NoA2 h (k + 3) p ↔ NoA2 h 3 p
  | [], h, k => by simp [NoA2]
  | Step.U :: q, h, k => by
    simp only [NoA2]
    rw [NoA2_big q (h + 1) (k + 1), ← NoA2_big q (h + 1) 1]
  | Step.D :: q, h, k => by simp [NoA2]

lemma W_big (h k : ℕ) (p : List Step) : W h (k + 3) p ↔ W h 3 p := by
  simp only [W, NoA2_big]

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
/-- The number of step lists of length `L` counted from height `h` after `k` U steps. -/
noncomputable def cnt (k L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h k p))

lemma cnt_lt (k L h : ℕ) (hl : L < h) : cnt k L h = 0 := by
  classical
  rw [cnt, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p h hw.1
  omega

lemma cnt_zero0 : cnt 0 0 0 = 1 := by
  classical
  simp [cnt, ws, W_nil0]

lemma cnt_big (L h : ℕ) : cnt 4 L h = cnt 3 L h := by
  classical
  simp only [cnt]
  congr 1
  funext p
  rw [show (4 : ℕ) = 1 + 3 by rfl, W_big]

lemma cnt_succ0 (k L : ℕ) : cnt k (L + 1) 0 = cnt (k + 1) L 1 := by
  classical
  simp [cnt, ws, List.countP_append, List.countP_map, Function.comp_def, W_U, W_D0]

lemma cnt_succ (k L h : ℕ) (hk : k ≠ 2) :
    cnt k (L + 1) (h + 1) = cnt (k + 1) L (h + 2) + cnt 0 L h := by
  classical
  simp [cnt, ws, List.countP_append, List.countP_map, Function.comp_def, W_U, W_D, hk]

lemma cnt_succ2 (L h : ℕ) :
    (cnt 2 (L + 1) (h + 2) : ℚ) = cnt 3 L (h + 3) + (if h % 2 = 0 then 0 else 1) * cnt 0 L (h + 1) := by
  classical
  simp only [cnt, ws, List.countP_append, List.countP_map, Function.comp_def, W_U, W_D,
    show h + 1 + 1 - 2 = h by omega]
  by_cases hh : h % 2 = 0
  · simp [hh]
  · simp [hh]

/-- The generating functions by semilength. -/
noncomputable def Zs (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (cnt 0 (2 * m + h) h : ℚ)
noncomputable def Os (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (cnt 1 (2 * m + h + 1) (h + 1) : ℚ)
noncomputable def Ts (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (cnt 2 (2 * m + h + 2) (h + 2) : ℚ)
noncomputable def Rs (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (cnt 3 (2 * m + h + 3) (h + 3) : ℚ)

/-- The weight of a D step after an ascent of length 2 ending at height `h + 2`. -/
noncomputable def cc (h : ℕ) : ℚ := if h % 2 = 0 then 0 else 1

lemma Z_zero : Zs 0 = 1 + X * Os 0 := by
  ext n
  rcases n with _ | m
  · simp [Zs, cnt_zero0]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Zs, Os, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (m + 1) + 0 = (2 * m + 0 + 1) + 1 by ring, cnt_succ0]

lemma Z_succ (h : ℕ) : Zs (h + 1) = X * Os (h + 1) + Zs h := by
  ext n
  simp only [Zs, Os, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, cnt_succ 0 _ _ (by omega)]
  rcases n with _ | k
  · simp; exact cnt_lt _ _ _ (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]
    push_cast; ring

lemma O_rec (h : ℕ) : Os h = X * Ts h + Zs h := by
  ext n
  simp only [Zs, Os, Ts, coeff_mk, map_add]
  rw [show 2 * n + h + 1 = (2 * n + h) + 1 by ring, cnt_succ 1 _ _ (by omega)]
  rcases n with _ | k
  · simp; exact cnt_lt _ _ _ (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + h + 2 by ring]
    push_cast; ring

lemma T_rec (h : ℕ) : Ts h = X * Rs h + C (cc h) * Zs (h + 1) := by
  ext n
  simp only [Zs, Rs, Ts, coeff_mk, map_add, coeff_C_mul]
  rw [show 2 * n + h + 2 = (2 * n + h + 1) + 1 by ring, cnt_succ2]
  rcases n with _ | k
  · simp [cc]; exact cnt_lt _ _ _ (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h + 1 = 2 * k + h + 3 by ring,
      show 2 * (k + 1) + (h + 1) = 2 * k + h + 3 by ring]
    simp [cc]

lemma R_rec (h : ℕ) : Rs h = X * Rs (h + 1) + Zs (h + 2) := by
  ext n
  simp only [Zs, Rs, coeff_mk, map_add]
  rw [show 2 * n + h + 3 = (2 * n + h + 2) + 1 by ring,
    show h + 3 = (h + 2) + 1 by ring, cnt_succ 3 _ _ (by omega), cnt_big]
  rcases n with _ | k
  · simp; exact cnt_lt _ _ _ (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h + 2 = 2 * k + (h + 1) + 3 by ring,
      show h + 2 + 2 = h + 1 + 3 by ring, show 2 * (k + 1) + (h + 2) = 2 * k + (h + 1) + 3 by ring]
    push_cast; ring

lemma uniq (DZ DO DT DR : ℕ → ℚ⟦X⟧) (c : ℕ → ℚ) (h0 : DZ 0 = X * DO 0)
    (hs : ∀ h, DZ (h + 1) = X * DO (h + 1) + DZ h)
    (hO : ∀ h, DO h = X * DT h + DZ h)
    (hT : ∀ h, DT h = X * DR h + C (c h) * DZ (h + 1))
    (hR : ∀ h, DR h = X * DR (h + 1) + DZ (h + 2)) :
    ∀ h, DZ h = 0 := by
  have hd : ∀ n : ℕ, (∀ h, X ^ n ∣ DZ h) ∧ (∀ h, X ^ n ∣ DO h) ∧ (∀ h, X ^ n ∣ DT h) ∧
      (∀ h, X ^ n ∣ DR h) := by
    intro n
    induction n with
    | zero => exact ⟨fun h => by simp, fun h => by simp, fun h => by simp, fun h => by simp⟩
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      have hD : ∀ h, X ^ (n + 1) ∣ DZ h := by
        intro h
        induction h with
        | zero => rw [h0]; exact xs _ (ih2 0)
        | succ h ih5 => rw [hs h]; exact dvd_add (xs _ (ih2 _)) ih5
      refine ⟨hD, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [hO h]; exact dvd_add (xs _ (ih3 _)) (hD h)
      · rw [hT h]; exact dvd_add (xs _ (ih4 _)) (Dvd.dvd.mul_left (hD _) _)
      · rw [hR h]; exact dvd_add (xs _ (ih4 _)) (hD _)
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

lemma hQ2 : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma G2 : G * 2 = 1 - X + 3 * X ^ 2 - X ^ 3 + (-1 + X) * S := by
  unfold G
  linear_combination (1 - X + 3 * X ^ 2 - X ^ 3 + (-1 + X) * S) * hQ2

lemma G_const : constantCoeff G = 0 := by
  have h := congrArg constantCoeff G2
  simp [S_const] at h
  rcases h with h | h
  · exact h
  · exfalso
    simp [← map_ofNat C] at h

/-- The paths from height 0: the entry's g.f. -/
noncomputable def E0 : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) G

lemma XE0 : X * E0 = G := by
  ext n
  rcases n with _ | n
  · simpa using G_const.symm
  · rw [coeff_succ_X_mul]
    simp [E0]

lemma quad : X * E0 ^ 2 - (1 - X + 3 * X ^ 2 - X ^ 3) * E0 + (1 - X + X ^ 2) = 0 := by
  have hS : (-1 + X) * S = 2 * (X * E0) - (1 - X + 3 * X ^ 2 - X ^ 3) := by
    rw [XE0]; linear_combination -G2
  have h4 : (4 * X) * (X * E0 ^ 2 - (1 - X + 3 * X ^ 2 - X ^ 3) * E0 + (1 - X + X ^ 2)) = 0 := by
    have hs := S_sq
    unfold R at hs
    linear_combination (-1 + X) ^ 2 * hs - (((-1 + X) * S) + (2 * (X * E0) -
      (1 - X + 3 * X ^ 2 - X ^ 3))) * hS
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 1) h'
    simp [← map_ofNat C] at this
  · exact h'

noncomputable def cden : ℚ⟦X⟧ := 1 - 2 * X + 2 * X ^ 2 - X ^ 3

/-- The paths from height 1 (after a D step): the odd-level excursions. -/
noncomputable def E1 : ℚ⟦X⟧ := (E0 + X ^ 2 - 2 * X) * cden⁻¹

lemma hE1 : E1 * cden = E0 + X ^ 2 - 2 * X := by
  unfold E1
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [cden]), mul_one]

noncomputable def r0 : ℚ⟦X⟧ := X + E1 * (1 - X + X ^ 2)

lemma ne_of_c (f : ℚ⟦X⟧) (h : constantCoeff f ≠ 0) : f ≠ 0 := fun e => h (by rw [e, map_zero])

lemma T1 : E1 * (1 - X * r0) = 1 := by
  have hq := quad
  have he := hE1
  unfold cden at he
  have k : ((X - 1) ^ 2 * (X ^ 2 - X + 1)) * (E1 * (1 - X * r0) - 1) = 0 := by
    unfold r0
    linear_combination (-1 : ℚ⟦X⟧) * hq + (-E0 * X + E1 * X ^ 4 - 2 * E1 * X ^ 3 + 2 * E1 * X ^ 2
      - E1 * X + X ^ 2 - X + 1) * he
  rcases mul_eq_zero.1 k with h' | h'
  · exact absurd h' (ne_of_c _ (by simp))
  · linear_combination h'

lemma T2 : r0 = 1 + X * E0 * E1 := by
  have hq := quad
  have he := hE1
  unfold cden at he
  have k : ((X - 1) * (X ^ 2 - X + 1)) * (r0 - 1 - X * E0 * E1) = 0 := by
    unfold r0
    linear_combination hq + (-(-E0 * X + X ^ 2 - X + 1)) * he
  rcases mul_eq_zero.1 k with h' | h'
  · exact absurd h' (ne_of_c _ (by simp))
  · linear_combination h'

lemma T3 : E0 * (1 - X * (1 - X) * E1) = 1 := by
  have hq := quad
  have he := hE1
  unfold cden at he
  have k : (X ^ 2 - X + 1) * (E0 * (1 - X * (1 - X) * E1) - 1) = 0 := by
    linear_combination (-1 : ℚ⟦X⟧) * hq + (-E0 * X) * he
  rcases mul_eq_zero.1 k with h' | h'
  · exact absurd h' (ne_of_c _ (by simp))
  · linear_combination h'

/-- The series by the parity of the height. -/
noncomputable def Ef (k : ℕ) : ℚ⟦X⟧ := if k % 2 = 0 then E0 else E1
noncomputable def ωf (k : ℕ) : ℚ⟦X⟧ := if k % 2 = 0 then r0 else (1 - X) * E1
noncomputable def τf (k : ℕ) : ℚ⟦X⟧ := if k % 2 = 0 then r0 - 1 else E1
noncomputable def ρf (k : ℕ) : ℚ⟦X⟧ := if k % 2 = 0 then r0 else E1

lemma Ef2 (k : ℕ) : Ef (k + 2) = Ef k := by simp [Ef, Nat.add_mod_right]
lemma ωf2 (k : ℕ) : ωf (k + 2) = ωf k := by simp [ωf, Nat.add_mod_right]
lemma ρf2 (k : ℕ) : ρf (k + 2) = ρf k := by simp [ρf, Nat.add_mod_right]

lemma par (k : ℕ) : (k % 2 = 0 ∧ (k + 1) % 2 = 1) ∨ (k % 2 = 1 ∧ (k + 1) % 2 = 0) := by omega

lemma relZ (k : ℕ) : Ef (k + 1) * (1 - X * ωf k) = 1 := by
  rcases par k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Ef, ωf, h1, h2, if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    exact T1
  · simp only [Ef, ωf, h1, h2, if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    linear_combination T3

lemma relO (k : ℕ) : ωf (k + 1) = X * Ef (k + 1) * τf k + 1 := by
  rcases par k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Ef, ωf, τf, h1, h2, if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    linear_combination T1
  · simp only [Ef, ωf, τf, h1, h2, if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    linear_combination T2

lemma relT (k : ℕ) : τf k = X * Ef k * ρf (k + 1) + C (cc k) := by
  rcases par k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Ef, ρf, τf, cc, h1, h2, if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega), map_zero]
    linear_combination T2
  · simp only [Ef, ρf, τf, cc, h1, h2, if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega), map_one]
    linear_combination T1

lemma relR (k : ℕ) : ρf (k + 1) = X * Ef (k + 1) * ρf k + 1 := by
  rcases par k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Ef, ρf, h1, h2, if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    linear_combination T1
  · simp only [Ef, ρf, h1, h2, if_pos, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    linear_combination T2

/-- The candidate solution. -/
noncomputable def Zc (h : ℕ) : ℚ⟦X⟧ := ∏ j ∈ Finset.range (h + 1), Ef j
noncomputable def Oc (h : ℕ) : ℚ⟦X⟧ := Zc h * ωf (h + 1)
noncomputable def Tc (h : ℕ) : ℚ⟦X⟧ := Zc (h + 1) * τf h
noncomputable def Rc (h : ℕ) : ℚ⟦X⟧ := Zc (h + 2) * ρf (h + 1)

lemma Zc_succ (h : ℕ) : Zc (h + 1) = Ef (h + 1) * Zc h := by
  rw [Zc, Finset.prod_range_succ, mul_comm, Zc]

lemma Z_eq (h : ℕ) : Zs h = Zc h := by
  have := uniq (fun h => Zs h - Zc h) (fun h => Os h - Oc h) (fun h => Ts h - Tc h)
    (fun h => Rs h - Rc h) cc
    (by
      have e1 := Z_zero
      have e2 : Zc 0 = 1 + X * Oc 0 := by
        have r := relZ 1
        rw [Ef2] at r
        simp only [Oc, Zc, zero_add, Finset.prod_range_one]
        linear_combination r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Z_succ h
      have e2 : Zc (h + 1) = X * Oc (h + 1) + Zc h := by
        have r := relZ h
        simp only [Oc, Zc_succ, ωf2]
        linear_combination Zc h * r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := O_rec h
      have e2 : Oc h = X * Tc h + Zc h := by
        have r := relO h
        simp only [Oc, Tc, Zc_succ]
        linear_combination Zc h * r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := T_rec h
      have e2 : Tc h = X * Rc h + C (cc h) * Zc (h + 1) := by
        have r := relT h
        simp only [Rc, Tc, Zc_succ, Ef2]
        linear_combination Ef (h + 1) * Zc h * r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := R_rec h
      have e2 : Rc h = X * Rc (h + 1) + Zc (h + 2) := by
        have r := relR h
        simp only [Rc, Zc_succ, Ef2, ρf2]
        linear_combination Ef h * (Ef (h + 1) * Zc h) * r
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_cnt (n : ℕ) : a n = cnt 0 (2 * n) 0 := by
  classical
  let L := (ws (2 * n)).filter (fun p => decide (W 0 0 p))
  have e : {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoA2 0 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), cnt, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  have h := congrArg (coeff n) (Z_eq 0)
  have hZ : Zc 0 = E0 := by simp [Zc, Ef]
  simp only [Zs, coeff_mk, add_zero] at h
  rw [a_eq_cnt, h, hZ, ← XE0, coeff_succ_X_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 1) G

noncomputable abbrev Dd := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main). -/
theorem pa_rec : ∀ n : ℕ, 5 ≤ n →
    ((n : ℚ) + 1) * pa n + (-5 * (n : ℚ) + 3) * pa (n - 1) + (6 * (n : ℚ) - 14) * pa (n - 2)
      + (-6 * (n : ℚ) + 22) * pa (n - 3) + (5 * (n : ℚ) - 27) * pa (n - 4)
      + (-(n : ℚ) + 7) * pa (n - 5) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [R, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  set A := (1 - X + 3 * X ^ 2 - X ^ 3 + (-1 + X) * S) * (2)⁻¹ with e
  have q : (-4+20 * X-24 * X ^ 2+24 * X ^ 3-20 * X ^ 4+4 * X ^ 5)*Dd A+(-12+32 * X-40 * X ^ 2+48 * X ^ 3-12 * X ^ 4)*A =
      -C 4 + C 24 * X ^ 2 - C 16 * X ^ 3 + C 12 * X ^ 4 := by
    have h := ode S (-1 + X) (A * (2) - (1 - X + 3 * X ^ 2 - X ^ 3)) (by rw [e, mul_assoc]; simp [map_ofNat])
    simp [s,R,←map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  ring_nf at q
  have c := congrArg (coeff (k + 5)) q
  simp [←map_ofNat C,coeff_X_pow_mul',coeff_X,coeff_X_pow,coeff_derivative] at c ⊢
  linear_combination -1 / 4 * c

end OMA.P_oeis_a114464_c2

open OMA.P_oeis_a114464_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a114464_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
