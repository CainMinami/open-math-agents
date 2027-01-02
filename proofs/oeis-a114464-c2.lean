import OMAStatements.S_oeis_a114464_c2
import Mathlib

namespace OMA.P_oeis_a114464_c2

open OMA.S_oeis_a114464_c2 PowerSeries

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | n + 1 => (ws n).map (.U :: ·) ++ (ws n).map (.D :: ·)

lemma mem_ws : ∀ n p, p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | n + 1, [] => by simp [ws]
  | n + 1, x :: q => by cases x <;> simp [ws, mem_ws n q]

lemma nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | n + 1 => by
    rw [ws]
    exact ((nodup_ws n).map List.cons_injective).append ((nodup_ws n).map List.cons_injective)
      (by simp [List.disjoint_left])

lemma len_ge : ∀ p h, IsDyck h p → h ≤ p.length
  | [], _, hp => le_of_eq hp
  | .U :: q, _, hp => (Nat.le_of_succ_le (len_ge q _ hp)).trans (Nat.le_succ _)
  | .D :: _, 0, _ => Nat.zero_le _
  | .D :: q, h + 1, hp => Nat.succ_le_succ (len_ge q h hp)

open Classical in
/-- The number of step lists of length `L` with the property `Q`. -/
noncomputable def num (L : ℕ) (Q : List Step → Prop) : ℕ := (ws L).countP fun p => Q p

lemma num_cons (L : ℕ) (Q : List Step → Prop) :
    num (L + 1) Q = num L (fun q => Q (.U :: q)) + num L (fun q => Q (.D :: q)) := by
  simp [num, ws, List.countP_map, Function.comp_def]

/-- The number of step lists of length `L` counted from height `h` after `k` U steps. -/
noncomputable def cnt (k L h : ℕ) : ℕ := num L fun p => IsDyck h p ∧ NoA2 h k p

lemma cnt_lt (k L h : ℕ) (hl : L < h) : cnt k L h = 0 :=
  List.countP_eq_zero.2 fun p hp hw => by
    simp only [decide_eq_true_eq] at hw
    have := len_ge p h hw.1
    rw [mem_ws] at hp
    omega

lemma cnt_succ0 (k L : ℕ) : cnt k (L + 1) 0 = cnt (k + 1) L 1 :=
  (num_cons _ _).trans (Nat.add_eq_left.2 (List.countP_eq_zero.2 (by simp [IsDyck])))

lemma cnt_succ (k L h : ℕ) :
    cnt k (L + 1) (h + 1) = cnt (k + 1) L (h + 2) + if k = 2 ∧ (h - 1) % 2 = 0 then 0 else cnt 0 L h := by
  refine (num_cons _ _).trans (congrArg (cnt (k + 1) L (h + 2) + ·) ?_)
  split_ifs with c
  · exact List.countP_eq_zero.2 (by simp [IsDyck, NoA2, c])
  · exact congrArg (num L) (funext fun q => propext (by simp [IsDyck, NoA2, c]))

lemma a_eq_cnt (n : ℕ) : a n = cnt 0 (2 * n) 0 := by
  classical
  rw [cnt, num, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_ws _).filter _)]
  exact Nat.subtype_card _ (by simp [mem_ws])

/-- The generating functions by semilength, for the ascent length `k` and the height `j`. -/
noncomputable def F (k j : ℕ) : ℚ⟦X⟧ := mk fun m => cnt k (2 * m + j) j

/-- 0 where a D step from height `j + 1` after `k` U steps is forbidden, 1 otherwise. -/
noncomputable def e (k j : ℕ) : ℚ⟦X⟧ := if k = 2 ∧ (j - 1) % 2 = 0 then 0 else 1

lemma F_zero : F 0 0 = 1 + X * F 1 1 := by
  ext (_ | m)
  · simp [F, cnt, num, ws, IsDyck, NoA2]
  · simp [F, coeff_succ_X_mul, Nat.mul_succ, cnt_succ0]

lemma F_rec (k j : ℕ) : F k (j + 1) = X * F (k + 1) (j + 2) + e k j * F 0 j := by
  ext n
  have h : coeff n (X * F (k + 1) (j + 2)) = (cnt (k + 1) (2 * n + j) (j + 2) : ℚ) := by
    rcases n with _ | m
    · simp [F, cnt_lt]
    · simp only [coeff_succ_X_mul, F, coeff_mk]
      ring_nf
  rw [map_add, h, F, coeff_mk, ← add_assoc, cnt_succ, e]
  split_ifs <;> simp [F]

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  rw [S]
  refine (constantCoeff_subst (.of_constantCoeff_zero' hR) _).trans ?_
  rw [finsum_eq_single _ 0 fun d hd => by
    rw [map_pow, show MvPowerSeries.constantCoeff (R - 1) = 0 from hR, zero_pow hd, smul_zero]]
  simp

lemma G2 : G * 2 = 1 - X + 3 * X ^ 2 - X ^ 3 + (-1 + X) * S := by
  rw [G, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat C]), mul_one]

lemma G_const : constantCoeff G = 0 := by
  simp [G, S_const]

/-- The paths from height 0: the entry's g.f. -/
noncomputable def E0 : ℚ⟦X⟧ := mk fun n => coeff (n + 1) G

lemma XE0 : X * E0 = G := by
  simpa [G_const, E0] using (eq_X_mul_shift_add_const G).symm

lemma quad : X * E0 ^ 2 - (1 - X + 3 * X ^ 2 - X ^ 3) * E0 + (1 - X + X ^ 2) = 0 := by
  have h : (G * 2 - (1 - X + 3 * X ^ 2 - X ^ 3)) ^ 2 = (-1 + X) ^ 2 * R := by
    rw [G2, ← S_sq]; ring
  refine (mul_eq_zero.1 (?_ : 4 * X * _ = (0 : ℚ⟦X⟧))).resolve_left fun h => by
    simpa [← map_ofNat C] using congrArg (coeff 1) h
  rw [← XE0, R] at h
  linear_combination h

/-- The paths from height 1 (after a D step): the odd-level excursions. -/
noncomputable def E1 : ℚ⟦X⟧ := (E0 + X ^ 2 - 2 * X) * (1 - 2 * X + 2 * X ^ 2 - X ^ 3)⁻¹

lemma hE1 : E1 * (1 - 2 * X + 2 * X ^ 2 - X ^ 3) = E0 + X ^ 2 - 2 * X := by
  rw [E1, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

noncomputable def r0 : ℚ⟦X⟧ := X + E1 * (1 - X + X ^ 2)

lemma ne_of_c (f : ℚ⟦X⟧) (h : constantCoeff f ≠ 0) : f ≠ 0 := fun e => h (by rw [e, map_zero])

lemma T1 : E1 * (1 - X * r0) = 1 := by
  refine mul_left_cancel₀ (ne_of_c ((X - 1) ^ 2 * (X ^ 2 - X + 1)) (by simp)) ?_
  rw [r0]
  linear_combination -quad + (X ^ 2 - X + 1 - X * (E0 + E1 * (1 - 2 * X + 2 * X ^ 2 - X ^ 3))) * hE1

lemma T2 : r0 = 1 + X * E0 * E1 := by
  refine mul_left_cancel₀ (ne_of_c ((X - 1) * (X ^ 2 - X + 1)) (by simp)) ?_
  rw [r0]
  linear_combination quad - (X ^ 2 - X + 1 - E0 * X) * hE1

lemma T3 : E0 * (1 - X * (1 - X) * E1) = 1 := by
  refine mul_left_cancel₀ (ne_of_c (X ^ 2 - X + 1) (by simp)) ?_
  linear_combination -quad - E0 * X * hE1

/-- The candidate for `F k j` is `V k j = P j * g k j`; `g k j` depends only on `k` and the parity
of `j`, and `P j` is the product of the series `g 0 i` over the heights `i < j`. -/
noncomputable def g (k j : ℕ) : ℚ⟦X⟧ :=
  if j % 2 = 0 then if k = 0 then E0 else if k = 2 then r0 - 1 else r0
  else if k = 1 then (1 - X) * E1 else E1

noncomputable def P : ℕ → ℚ⟦X⟧
  | 0 => 1
  | j + 1 => P j * g 0 j

noncomputable def V (k j : ℕ) : ℚ⟦X⟧ := P j * g k j

lemma g_rec (k j : ℕ) (h : k ≤ j + 1) :
    g k (j + 1) = X * g 0 (j + 1) * g (k + 1) (j + 2) + e k j := by
  have c : (j + 1) % 2 = 1 - j % 2 ∧ (k = 2 → (j - 1) % 2 = 1 - j % 2) := by omega
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> rcases k with _ | _ | _ | k <;>
    simp [g, e, c, hj] <;> first | linear_combination T1 | linear_combination T2 | linear_combination T3

lemma V_rec (k j : ℕ) (h : k ≤ j + 1) : V k (j + 1) = X * V (k + 1) (j + 2) + e k j * V 0 j := by
  simp only [V, P]
  linear_combination P j * g 0 j * g_rec k j h

lemma key (n k j : ℕ) (h : k ≤ j) : X ^ n ∣ F k j - V k j := by
  induction n generalizing k j with
  | zero => simp
  | succ n ih =>
    have step : ∀ k j, k ≤ j + 1 → X ^ (n + 1) ∣ F 0 j - V 0 j →
        X ^ (n + 1) ∣ F k (j + 1) - V k (j + 1) := by
      intro k j hk h0
      rw [F_rec, V_rec k j hk, add_sub_add_comm, ← mul_sub, ← mul_sub]
      refine dvd_add ?_ (h0.mul_left _)
      rw [pow_succ']
      exact mul_dvd_mul_left X (ih _ _ (by omega))
    have zero : ∀ j, X ^ (n + 1) ∣ F 0 j - V 0 j := by
      intro j
      induction j with
      | zero =>
        rw [show F 0 0 - V 0 0 = X * (F 1 1 - V 1 1) by
          simp [V, P, g]; linear_combination F_zero - T3, pow_succ']
        exact mul_dvd_mul_left X (ih 1 1 le_rfl)
      | succ j ihj => exact step 0 j (Nat.zero_le _) ihj
    rcases j with _ | j
    · rw [Nat.le_zero.1 h]
      exact zero 0
    · exact step k j h (zero j)

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  have h := X_pow_dvd_iff.1 (key (n + 1) 0 0 le_rfl) n (by omega)
  rw [← XE0, coeff_succ_X_mul, a_eq_cnt]
  simpa [F, V, P, g, sub_eq_zero] using h

noncomputable abbrev Dd := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  rw [q]; simp; ring

end OMA.P_oeis_a114464_c2

open OMA.P_oeis_a114464_c2 OMA.S_oeis_a114464_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a114464_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  simp only [a_eq_coeff]
  have q : (-4+20 * X-24 * X ^ 2+24 * X ^ 3-20 * X ^ 4+4 * X ^ 5)*Dd G+(-12+32 * X-40 * X ^ 2+48 * X ^ 3-12 * X ^ 4)*G =
      -4 + 24 * X ^ 2 - 16 * X ^ 3 + 12 * X ^ 4 := by
    have h := ode S (-1 + X) (G * 2 - (1 - X + 3 * X ^ 2 - X ^ 3)) (by rw [G2]; ring)
    simp [S_sq,R,←map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination h
  ring_nf at q
  have c := congrArg (coeff (k + 5)) q
  simp [←map_ofNat C,coeff_X_pow_mul',coeff_X_pow,coeff_derivative] at c ⊢
  linear_combination -1 / 4 * c
