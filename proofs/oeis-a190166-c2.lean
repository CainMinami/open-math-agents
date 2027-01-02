import OMAStatements.S_oeis_a190166_c2
import Mathlib

namespace OMA.P_oeis_a190166_c2

open OMA.S_oeis_a190166_c2 PowerSeries

/-- All step lists of length `n`. -/
def ws : ℕ → Finset (List Step)
  | 0 => {[]}
  | n + 1 => (({.U, .H, .D} : Finset Step) ×ˢ ws n).image fun x => x.1 :: x.2

lemma mem_ws : ∀ n p, p ∈ ws n ↔ p.length = n
  | 0, p => by simp [ws]
  | n + 1, [] => by simp [ws]
  | n + 1, x :: q => by cases x <;> simp [ws, mem_ws n]

/-- Generating function of a weight on step lists. -/
noncomputable def F (f : List Step → ℚ) : ℚ⟦X⟧ := .mk fun n => ∑ p ∈ ws n, f p

/-- First step decomposition. -/
lemma F_succ (f : List Step → ℚ) : F f = C (f []) + X * (F (fun p => f (.U :: p))
    + F (fun p => f (.H :: p)) + F (fun p => f (.D :: p))) := by
  ext (_|n)
  · simp [F, ws]
  · simp only [F, ws, map_add, coeff_C, coeff_mk, coeff_succ_X_mul]
    rw [Finset.sum_image fun x _ y _ h => by simpa [Prod.ext_iff] using h, Finset.sum_product]
    simp [add_assoc]

lemma F_zero : (F fun _ => 0) = 0 := by ext; simp [F]

open Classical in
/-- The weight, restricted to peakless Motzkin paths from height `h`. -/
noncomputable def wgt (w : ℕ → List Step → ℚ) (h : ℕ) (p : List Step) : ℚ :=
  if IsMotzkin h p ∧ NoPeak p then w h p else 0

noncomputable abbrev V (w : ℕ → List Step → ℚ) (h : ℕ) : ℚ⟦X⟧ := F (wgt w h)

lemma hR : constantCoeff (R - 1) = 0 := by simp [R]

lemma u : HasSubst (R - 1) := .of_constantCoeff_zero' hR

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom u, ← map_mul, ← binomialSeries_add,
    show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  refine (constantCoeff_subst u _).trans ((finsum_eq_single _ 0 fun d hd => ?_).trans (by simp))
  rw [map_pow, show MvPowerSeries.constantCoeff (R - 1) = 0 from hR, zero_pow hd, smul_zero]

/-- `X * P` is the first passage series. -/
noncomputable def P : ℚ⟦X⟧ := 2 * (1 - X + X ^ 2 + S)⁻¹

lemma hP : P * (1 - X + X ^ 2 + S) = 2 := by
  rw [P, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [S_const, one_add_one_eq_two]), mul_one]

lemma Pq : X ^ 2 * P ^ 2 - (1 - X + X ^ 2) * P + 1 = 0 := by
  have h : (1 - X + X ^ 2 + S) ≠ 0 := fun h => by
    simpa [S_const, one_add_one_eq_two] using congrArg constantCoeff h
  refine (mul_eq_zero.1 ?_).resolve_right (pow_ne_zero 2 h)
  linear_combination (norm := (unfold R; ring))
    (X ^ 2 * (P * (1 - X + X ^ 2 + S) + 2) - (1 - X + X ^ 2) * (1 - X + X ^ 2 + S)) * hP + S_sq

lemma van {f : ℚ⟦X⟧} (h : ∀ n, X ^ n ∣ f) : f = 0 := by
  ext n
  simpa using X_pow_dvd_iff.1 (h (n + 1)) n n.lt_succ_self

/-- The first step recursion in the height, solved for one root of its characteristic equation. -/
lemma red (w : ℕ → List Step → ℚ) (c : ℕ → ℚ) (hU : ∀ h p, w h (.U :: p) = w (h + 1) p)
    (hH : ∀ h p, w h (.H :: p) = c h + w h p) (hD : ∀ h p, w (h + 1) (.D :: p) = w h p) :
    V w 0 = P * C (w 0 []) + X * P * (V w 1 - X * P * V w 0 + C (c 0) * V 1 0) ∧
    ∀ h, V w (h + 1) - X * P * V w h =
      X * P * (V w (h + 2) - X * P * V w (h + 1) + C (c (h + 1)) * V 1 (h + 1)) := by
  classical
  have eD : ∀ h, (fun p => wgt w (h + 1) (.D :: p)) = wgt w h := fun h =>
    funext fun p => if_congr .rfl (hD h p) rfl
  have z : ∀ h, wgt w (h + 1) [] = 0 := fun h => if_neg fun x => h.succ_ne_zero x.1
  have e : ∀ h, V w h = C (wgt w h []) + X * (V w (h + 1) - X * V w h + (C (c h) * V 1 h + V w h)
      + F (fun p => wgt w h (.D :: p))) := fun h => by
    have eU : F (fun p => wgt w h (.U :: p)) = V w (h + 1) - X * V w h := by
      have i : (fun p => wgt w h (.U :: .U :: p)) = fun p => wgt w (h + 1) (.U :: p) :=
        funext fun p => if_congr .rfl (hU h _) rfl
      have j : (fun p => wgt w h (.U :: .H :: p)) = fun p => wgt w (h + 1) (.H :: p) :=
        funext fun p => if_congr .rfl (hU h _) rfl
      have k : (fun p => wgt w h (.U :: .D :: p)) = fun _ => 0 := funext fun p => if_neg And.right
      rw [V, V, F_succ, F_succ (wgt w (h + 1)), eD, i, j, k, F_zero, z,
        show wgt w h [.U] = 0 from if_neg fun x => h.succ_ne_zero x.1]
      ring
    have eH : F (fun p => wgt w h (.H :: p)) = C (c h) * V 1 h + V w h := by
      rw [show (fun p => wgt w h (.H :: p)) = fun p => c h * wgt 1 h p + wgt w h p from
        funext fun p => by unfold wgt; split_ifs <;> simp_all [IsMotzkin, NoPeak]]
      ext
      simp [F, Finset.mul_sum, Finset.sum_add_distrib]
    conv_lhs => rw [V, F_succ, eU, eH]
  refine ⟨?_, fun h => ?_⟩
  · have h0 := e 0
    rw [show (fun p => wgt w 0 (.D :: p)) = fun _ => 0 from funext fun p => if_neg And.left,
      F_zero, show wgt w 0 [] = w 0 [] from if_pos ⟨rfl, trivial⟩] at h0
    linear_combination P * h0 + V w 0 * Pq
  · have h1 := e (h + 1)
    rw [eD, z, map_zero] at h1
    linear_combination P * h1 + V w (h + 1) * Pq

/-- The generating function of the totals. -/
noncomputable abbrev T := V fun h p => evenH h p

theorem core_result : type_of% @OMA.S_oeis_a190166_c2.main := by
  classical
  obtain ⟨b, s⟩ := red 1 0 (fun _ _ => rfl) (by simp) (fun _ _ => rfl)
  have E : ∀ n h, X ^ n ∣ V 1 (h + 1) - X * P * V 1 h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h
      rw [s, pow_succ']
      exact mul_dvd_mul (dvd_mul_right X P) (by simpa using ih (h + 1))
  have E0 : ∀ h, V 1 (h + 1) = X * P * V 1 h := fun h => sub_eq_zero.1 (van fun n => E n h)
  have Φ : ∀ h, V 1 h = P * (X * P) ^ h := fun h => by
    induction h with
    | zero => simpa [E0] using b
    | succ h ih => rw [E0, ih]; ring
  obtain ⟨t0, t⟩ := red (fun h p => evenH h p) (fun h => evenH h [.H]) (fun _ _ => rfl)
    (by simp [evenH]) (fun _ _ => rfl)
  simp [Φ, evenH] at t0
  have claim : ∀ m, T 0 * (1 - (X * P) ^ 4) - X * P ^ 2 = (X * P) ^ (2 * m + 1) *
      ((1 - (X * P) ^ 4) * (T (2 * m + 1) - X * P * T (2 * m)) - X * P ^ 2 * (X * P) ^ (2 * m + 3)) := by
    intro m
    induction m with
    | zero => simp only [mul_zero, zero_add]; linear_combination (1 - (X * P) ^ 4) * t0
    | succ m ih =>
      have h1 := t (2 * m)
      have h2 := t (2 * m + 1)
      simp [Φ, evenH, Nat.add_mod] at h1 h2
      ring_nf at h1 h2 ih ⊢
      linear_combination ih + (1 - (X * P) ^ 4) * (X * P) ^ (2 * m + 1) * h1
        + (1 - (X * P) ^ 4) * (X * P) ^ (2 * m + 2) * h2
  have hT : T 0 * (1 - (X * P) ^ 4) = X * P ^ 2 := sub_eq_zero.1 (van fun n => by
    rw [claim n]
    exact ((pow_dvd_pow_of_dvd (dvd_mul_right X P) n).trans (pow_dvd_pow _ (by omega))).mul_right _)
  have h2 : T 0 * (S * (1 - X + X ^ 2)) = X :=
    mul_right_cancel₀ (pow_ne_zero 2 fun h : P = 0 => by simpa [h] using Pq) (by
      linear_combination hT + T 0 * (1 - X + X ^ 2) * P * hP
        + T 0 * ((1 - X + X ^ 2) * P - 1 + (X * P) ^ 2) * Pq)
  have hG : T 0 = G := by
    rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    linear_combination (norm := (unfold R; ring)) S * h2 - T 0 * (1 - X + X ^ 2) * S_sq
  have A : ∀ n, (a n : ℚ) = coeff n G := fun n => by
    rw [← hG, a, show {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p} =
      (ws n).filter (fun p => IsMotzkin 0 p ∧ NoPeak p) by ext; simp [mem_ws],
      finsum_mem_coe_finset, Finset.sum_filter]
    simp [F, wgt]
  rw [hG] at h2
  refine ⟨A, fun n hn => ?_⟩
  simp only [A]
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  -- The coefficient of this differential equation gives the recurrence (the argument of the
  -- proof of the former edition, oeis-a190166).
  have q : C 2 * d⁄dX ℚ G * X - C 6 * d⁄dX ℚ G * X ^ 2 + C 4 * d⁄dX ℚ G * X ^ 3
      - C 6 * d⁄dX ℚ G * X ^ 4 + C 4 * d⁄dX ℚ G * X ^ 5 - C 6 * d⁄dX ℚ G * X ^ 6
      + C 2 * d⁄dX ℚ G * X ^ 7 - C 2 * G + C 2 * G * X + C 4 * G * X ^ 2 - C 6 * G * X ^ 3
      + C 4 * G * X ^ 4 - C 14 * G * X ^ 5 + C 6 * G * X ^ 6 = 0 := by
    have e1 := congrArg (d⁄dX ℚ) h2
    have e3 := congrArg (d⁄dX ℚ) S_sq
    simp [R, ← map_ofNat C] at e1 e3
    linear_combination (norm := (simp [R, map_ofNat]; ring))
      2 * X * S * e1 - 2 * S * h2 - X * (1 - X + X ^ 2) * G * e3
        + 2 * ((1 - X + X ^ 2) * G - X * (1 - X + X ^ 2) * d⁄dX ℚ G - X * (2 * X - 1) * G) * S_sq
  have c := congrArg (coeff (k + 6)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination -1 / 2 * c

end OMA.P_oeis_a190166_c2

open OMA.S_oeis_a190166_c2 OMA.P_oeis_a190166_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190166_c2.main := core_result
