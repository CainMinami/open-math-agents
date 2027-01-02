import OMAStatements.S_oeis_a190169_c2
import Mathlib

namespace OMA.P_oeis_a190169_c2

open OMA.S_oeis_a190169_c2 PowerSeries

instance : Fintype Step := ⟨{.U, .H, .D}, fun x => by cases x <;> simp⟩

/-- The sum of `g` over all step lists of length `n`. -/
def SW (g : List Step → ℚ) (n : ℕ) : ℚ := ∑ v : Fin n → Step, g (List.ofFn v)

lemma SW_succ (g : List Step → ℚ) (n : ℕ) : SW g (n + 1) =
    SW (fun p => g (.U :: p)) n + SW (fun p => g (.H :: p)) n + SW (fun p => g (.D :: p)) n := by
  rw [SW, ← (Fin.consEquiv fun _ => Step).sum_comp, Fintype.sum_prod_type]
  show ∑ x ∈ ({.U, .H, .D} : Finset Step), _ = _
  simp [Fin.consEquiv, SW, add_assoc]

open Classical in
/-- The weight `w` of `p`, drawn from height `h`, if `p` is a peakless Motzkin path, else 0. -/
noncomputable def f (w : ℕ → List Step → ℚ) (h : ℕ) (p : List Step) : ℚ :=
  if IsMotzkin h p ∧ NoPeak p then w h p else 0

/-- `Y w (h + 1)` is the g.f. of the totals of `w` from height `h`, and `Y w 0 = 0`. -/
noncomputable def Y (w : ℕ → List Step → ℚ) : ℕ → ℚ⟦X⟧
  | 0 => 0
  | h + 1 => mk (SW (f w h))

lemma Y_rec (w : ℕ → List Step → ℚ) (c : ℕ → ℚ) (hU : ∀ h p, w h (.U :: p) = w (h + 1) p)
    (hH : ∀ h p, w h (.H :: p) = c h + w h p) (hD : ∀ h p, w (h + 1) (.D :: p) = w h p) (h : ℕ) :
    Y w (h + 1) = C (f w h []) + X * (Y w (h + 2) + Y w (h + 1) + Y w h - X * Y w (h + 1))
      + C (c h) * (X * Y 1 (h + 1)) := by
  classical
  have eH : ∀ m, SW (fun p => f w h (.H :: p)) m = c h * SW (f 1 h) m + SW (f w h) m := fun m => by
    rw [SW, SW, SW, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [f, IsMotzkin, NoPeak, hH]
    split_ifs <;> simp [*]
  have eD : ∀ h m, SW (fun p => f w h (.D :: p)) m = coeff m (Y w h) := fun h m => by
    cases h <;> simp [Y, SW, f, IsMotzkin, NoPeak, hD]
  have eU : ∀ m, SW (fun p => f w h (.U :: p)) m + coeff m (X * Y w (h + 1))
      = SW (f w (h + 1)) m := by
    rintro (_ | m)
    · simp [SW, f, IsMotzkin, NoPeak]
    · rw [SW_succ, SW_succ (f w (h + 1)), eD, coeff_succ_X_mul]
      simp [Y, SW, f, IsMotzkin, NoPeak, hU]
      congr
  ext n
  rcases n with _ | n
  · simp [Y, SW]
  · have := eU n
    simp [Y, coeff_succ_X_mul, SW_succ (f w h), eH, eD] at this ⊢
    linear_combination this

lemma uniq (D : ℕ → ℚ⟦X⟧) (h0 : D 0 = 0)
    (hD : ∀ h, D (h + 1) = X * (D (h + 2) + D (h + 1) + D h - X * D (h + 1))) (h : ℕ) :
    D h = 0 := by
  have hd : ∀ n h, X ^ n ∣ D h := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro (_ | h)
      · simp [h0]
      · rw [hD, pow_succ']
        exact mul_dvd_mul_left _
          (dvd_sub (dvd_add (dvd_add (ih _) (ih _)) (ih _)) ((ih _).mul_left _))
  ext n
  exact X_pow_dvd_iff.1 (hd _ h) n n.lt_succ_self

lemma Φ_eq (u : ℚ⟦X⟧) (hu : (1 - X + X ^ 2) * u = X * (1 + u ^ 2)) (h : ℕ) :
    X * Y 1 (h + 1) = u ^ (h + 1) := by
  have := uniq (fun k => X * Y 1 k + (if k = 0 then 1 else 0) - u ^ k) (by simp [Y]) (fun h => by
    have e := Y_rec 1 0 (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => rfl) h
    simp [f, IsMotzkin, NoPeak, apply_ite C] at e ⊢
    linear_combination X * e - u ^ h * hu) (h + 1)
  simpa [sub_eq_zero] using this

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  classical
  have hS : constantCoeff S = 1 := by
    have h : constantCoeff (R - 1) = 0 := by simp [R]
    refine (constantCoeff_subst (.of_constantCoeff_zero' h) _).trans ?_
    rw [finsum_eq_single _ 0 fun d hd => by simp [R, X, hd]]
    simp
  obtain ⟨I, hI⟩ : ∃ I, (1 - X + X ^ 2 + S) * I = 1 :=
    ⟨_, PowerSeries.mul_inv_cancel _ (by norm_num [hS])⟩
  have hR := S_sq
  rw [R] at hR
  have e : S = 1 - X + X ^ 2 - 2 * X * (2 * X * I) := by
    linear_combination (1 - X + X ^ 2 - S) * hI + I * hR
  have hu : (1 - X + X ^ 2) * (2 * X * I) = X * (1 + (2 * X * I) ^ 2) := by
    linear_combination X * (1 + (S - (1 - X + X ^ 2)) * I) * hI - X * I ^ 2 * hR
  have h0 : constantCoeff (2 * X * I) = 0 := by simp
  generalize 2 * X * I = u at e hu h0
  have hT := uniq (fun k => (1 - u ^ 4) * (4 * (X * Y (fun h p => (oddH h p : ℚ)) k))
      - u ^ (k + 1) * (2 * (k : ℚ⟦X⟧) * (1 + u ^ 2) - (1 - u ^ 2) * (1 - (-1) ^ k))) (by simp [Y])
    (fun h => by
      have E := Y_rec (fun h p => (oddH h p : ℚ)) (fun h => ((h % 2 : ℕ) : ℚ)) (fun _ _ => rfl)
        (fun h p => by rcases Nat.mod_two_eq_zero_or_one h with e | e <;> simp [oddH, e])
        (fun _ _ => rfl) h
      rw [Φ_eq u hu] at E
      have hw : 2 * ((h % 2 : ℕ) : ℚ⟦X⟧) = 1 - (-1) ^ h := by
        rw [neg_one_pow_eq_pow_mod_two]
        rcases Nat.mod_two_eq_zero_or_one h with e | e <;> norm_num [e]
      simp [f, oddH] at E ⊢
      linear_combination (4 * (1 - u ^ 4) * X) * E + (2 * (1 - u ^ 4) * X * u ^ (h + 1)) * hw
        - (u ^ (h + 1) * (2 * (h + 1) * (1 + u ^ 2) - (1 - u ^ 2) * (1 + (-1) ^ h))) * hu) 1
  have key : X * Y (fun h p => (oddH h p : ℚ)) 1 = G := by
    refine (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [map_ofNat])).2 ?_
    have w : (2 * (1 - u ^ 4) : ℚ⟦X⟧) ≠ 0 :=
      ne_of_apply_ne constantCoeff (by simp [h0, map_ofNat])
    apply mul_right_cancel₀ w
    rw [e]
    simp at hT
    linear_combination (1 - 3 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 + X ^ 6) * hT
      + 4 * ((1 - X + X ^ 2) * (X + X * u ^ 2 + (1 - X + X ^ 2) * u ^ 3)
        + 2 * X ^ 2 * (u - u ^ 3)) * hu
  have hs : {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p} =
      List.ofFn '' {v : Fin n → Step | IsMotzkin 0 (List.ofFn v) ∧ NoPeak (List.ofFn v)} := by
    ext p
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨p.get, by simpa, List.ofFn_get p⟩
    · rintro ⟨v, h, rfl⟩
      exact ⟨List.length_ofFn, h⟩
  rw [← key, coeff_succ_X_mul, a, hs, finsum_mem_image List.ofFn_injective.injOn, finsum_mem_def,
    finsum_eq_sum_of_fintype]
  simp [Y, SW, f, Set.indicator_apply]

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

end OMA.P_oeis_a190169_c2

open OMA.S_oeis_a190169_c2 OMA.P_oeis_a190169_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a190169_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  simp only [a_eq_coeff]
  have g : G * _ = _ := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [map_ofNat])).1 rfl
  generalize G = A at g ⊢
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      -C 4 * D (D A) * X - C 4 * D (D A) * X ^ 2 + C 56 * D (D A) * X ^ 3
        - C 68 * D (D A) * X ^ 4 + C 72 * D (D A) * X ^ 5 - C 68 * D (D A) * X ^ 6
        + C 76 * D (D A) * X ^ 7 - C 64 * D (D A) * X ^ 8 + C 16 * D (D A) * X ^ 9 + C 4 * D A
        + C 72 * D A * X - C 208 * D A * X ^ 2 + C 184 * D A * X ^ 3 - C 8 * D A * X ^ 4
        + C 220 * D A * X ^ 6 - C 280 * D A * X ^ 7 + C 88 * D A * X ^ 8 + C 64 * A * X ^ 3 =
      -C 32 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4)
        * (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) ^ 2)
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) ((2 * A + 1) * ((1 - X + X ^ 2) * R))
      (by rw [R]; linear_combination g)
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [S_sq, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-X - 2 * X ^ 2 + 13 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - 12 * X ^ 6
      + 4 * X ^ 7) * h2 + (1 + 12 * X - 61 * X ^ 2 + 12 * X ^ 3 - 25 * X ^ 4 + 92 * X ^ 5
      - 34 * X ^ 6) * h
  have c := congrArg (coeff (k + 8)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
