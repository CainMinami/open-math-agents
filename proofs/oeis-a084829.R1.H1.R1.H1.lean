import OMAReductions.R_oeis_a084829_R1_H1_R1

-- Proof of oeis-a084829.R1.H1.R1.H1 via explicit degree 1..4 real spherical harmonics,
-- Delsarte linear programming bounds (m = 11, 12), centroid bound (m = 2, 3, 4),
-- and elementary orthogonal-projection dimension reduction (m = 5, 6).

namespace OMA.TammesH1

open Finset

def P1 (t : ℝ) : ℝ := t
noncomputable def P2 (t : ℝ) : ℝ := (3 * t ^ 2 - 1) / 2
noncomputable def P3 (t : ℝ) : ℝ := (5 * t ^ 3 - 3 * t) / 2
noncomputable def P4 (t : ℝ) : ℝ := (35 * t ^ 4 - 30 * t ^ 2 + 3) / 8

lemma inner_eq_coords (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_coords {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have h : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  rw [inner_eq_coords] at h
  linarith

lemma sum_weighted_nonneg {m : ℕ} {w : ℝ} (hw : 0 ≤ w) (f : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, w * (f i * f j) := by
  have h : (∑ i : Fin m, ∑ j : Fin m, w * (f i * f j)) = w * (∑ i : Fin m, f i) ^ 2 := by
    calc (∑ i : Fin m, ∑ j : Fin m, w * (f i * f j))
        = ∑ i : Fin m, w * (f i * ∑ j : Fin m, f j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = w * (∑ i : Fin m, f i) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h]
  exact mul_nonneg hw (sq_nonneg _)

lemma P1_psd {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, P1 (inner ℝ (x i) (x j)) := by
  have hterm : ∀ i j : Fin m, P1 (inner ℝ (x i) (x j)) =
      1 * (x i 0 * x j 0) + 1 * (x i 1 * x j 1) + 1 * (x i 2 * x j 2) := by
    intro i j
    simp only [P1, inner_eq_coords]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact sum_weighted_nonneg (by norm_num) (fun i => x i 0)
  · exact sum_weighted_nonneg (by norm_num) (fun i => x i 1)
  · exact sum_weighted_nonneg (by norm_num) (fun i => x i 2)

lemma P2_hom_id (a b c A B C : ℝ) :
    let t := a * A + b * B + c * C
    let ru := a ^ 2 + b ^ 2 + c ^ 2
    let rv := A ^ 2 + B ^ 2 + C ^ 2
    (3 * t ^ 2 - ru * rv) / 2 =
      (1 / 4) * ((2 * c ^ 2 - a ^ 2 - b ^ 2) * (2 * C ^ 2 - A ^ 2 - B ^ 2)) +
      (3 / 4) * ((a ^ 2 - b ^ 2) * (A ^ 2 - B ^ 2)) +
      3 * ((a * b) * (A * B)) +
      3 * ((a * c) * (A * C)) +
      3 * ((b * c) * (B * C)) := by
  dsimp only
  ring

lemma P2_psd {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, P2 (inner ℝ (x i) (x j)) := by
  have hterm : ∀ i j : Fin m, P2 (inner ℝ (x i) (x j)) =
      (1 / 4) * ((2 * x i 2 ^ 2 - x i 0 ^ 2 - x i 1 ^ 2) * (2 * x j 2 ^ 2 - x j 0 ^ 2 - x j 1 ^ 2)) +
      (3 / 4) * ((x i 0 ^ 2 - x i 1 ^ 2) * (x j 0 ^ 2 - x j 1 ^ 2)) +
      3 * ((x i 0 * x i 1) * (x j 0 * x j 1)) +
      3 * ((x i 0 * x i 2) * (x j 0 * x j 2)) +
      3 * ((x i 1 * x i 2) * (x j 1 * x j 2)) := by
    intro i j
    have hid := P2_hom_id (x i 0) (x i 1) (x i 2) (x j 0) (x j 1) (x j 2)
    dsimp only at hid
    rw [norm_sq_coords (hx i), norm_sq_coords (hx j), mul_one] at hid
    simpa only [P2, inner_eq_coords] using hid
  simp_rw [hterm, Finset.sum_add_distrib]
  repeat' apply add_nonneg
  all_goals exact sum_weighted_nonneg (by norm_num) _

lemma P3_hom_id (a b c A B C : ℝ) :
    let t := a * A + b * B + c * C
    let ru := a ^ 2 + b ^ 2 + c ^ 2
    let rv := A ^ 2 + B ^ 2 + C ^ 2
    (5 * t ^ 3 - 3 * t * ru * rv) / 2 =
      (1 / 4) * ((c * (2 * c ^ 2 - 3 * (a ^ 2 + b ^ 2))) * (C * (2 * C ^ 2 - 3 * (A ^ 2 + B ^ 2)))) +
      (3 / 8) * ((a * (4 * c ^ 2 - (a ^ 2 + b ^ 2))) * (A * (4 * C ^ 2 - (A ^ 2 + B ^ 2)))) +
      (3 / 8) * ((b * (4 * c ^ 2 - (a ^ 2 + b ^ 2))) * (B * (4 * C ^ 2 - (A ^ 2 + B ^ 2)))) +
      (15 / 4) * ((c * (a ^ 2 - b ^ 2)) * (C * (A ^ 2 - B ^ 2))) +
      (15 / 4) * ((2 * a * b * c) * (2 * A * B * C)) +
      (5 / 8) * ((a * (a ^ 2 - 3 * b ^ 2)) * (A * (A ^ 2 - 3 * B ^ 2))) +
      (5 / 8) * ((b * (3 * a ^ 2 - b ^ 2)) * (B * (3 * A ^ 2 - B ^ 2))) := by
  dsimp only
  ring

lemma P3_psd {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, P3 (inner ℝ (x i) (x j)) := by
  have hterm : ∀ i j : Fin m, P3 (inner ℝ (x i) (x j)) =
      (1 / 4) * ((x i 2 * (2 * x i 2 ^ 2 - 3 * (x i 0 ^ 2 + x i 1 ^ 2))) *
                 (x j 2 * (2 * x j 2 ^ 2 - 3 * (x j 0 ^ 2 + x j 1 ^ 2)))) +
      (3 / 8) * ((x i 0 * (4 * x i 2 ^ 2 - (x i 0 ^ 2 + x i 1 ^ 2))) *
                 (x j 0 * (4 * x j 2 ^ 2 - (x j 0 ^ 2 + x j 1 ^ 2)))) +
      (3 / 8) * ((x i 1 * (4 * x i 2 ^ 2 - (x i 0 ^ 2 + x i 1 ^ 2))) *
                 (x j 1 * (4 * x j 2 ^ 2 - (x j 0 ^ 2 + x j 1 ^ 2)))) +
      (15 / 4) * ((x i 2 * (x i 0 ^ 2 - x i 1 ^ 2)) * (x j 2 * (x j 0 ^ 2 - x j 1 ^ 2))) +
      (15 / 4) * ((2 * x i 0 * x i 1 * x i 2) * (2 * x j 0 * x j 1 * x j 2)) +
      (5 / 8) * ((x i 0 * (x i 0 ^ 2 - 3 * x i 1 ^ 2)) * (x j 0 * (x j 0 ^ 2 - 3 * x j 1 ^ 2))) +
      (5 / 8) * ((x i 1 * (3 * x i 0 ^ 2 - x i 1 ^ 2)) * (x j 1 * (3 * x j 0 ^ 2 - x j 1 ^ 2))) := by
    intro i j
    have hid := P3_hom_id (x i 0) (x i 1) (x i 2) (x j 0) (x j 1) (x j 2)
    dsimp only at hid
    rw [norm_sq_coords (hx i), norm_sq_coords (hx j), mul_one, mul_one] at hid
    simpa only [P3, inner_eq_coords] using hid
  simp_rw [hterm, Finset.sum_add_distrib]
  repeat' apply add_nonneg
  all_goals exact sum_weighted_nonneg (by norm_num) _

lemma P4_hom_id (a b c A B C : ℝ) :
    let t := a * A + b * B + c * C
    let ru := a ^ 2 + b ^ 2 + c ^ 2
    let rv := A ^ 2 + B ^ 2 + C ^ 2
    (35 * t ^ 4 - 30 * t ^ 2 * ru * rv + 3 * ru ^ 2 * rv ^ 2) / 8 =
      (1 / 64) * ((8 * c ^ 4 - 24 * c ^ 2 * (a ^ 2 + b ^ 2) + 3 * (a ^ 2 + b ^ 2) ^ 2) *
                  (8 * C ^ 4 - 24 * C ^ 2 * (A ^ 2 + B ^ 2) + 3 * (A ^ 2 + B ^ 2) ^ 2)) +
      (5 / 8) * ((c * a * (4 * c ^ 2 - 3 * (a ^ 2 + b ^ 2))) *
                 (C * A * (4 * C ^ 2 - 3 * (A ^ 2 + B ^ 2)))) +
      (5 / 8) * ((c * b * (4 * c ^ 2 - 3 * (a ^ 2 + b ^ 2))) *
                 (C * B * (4 * C ^ 2 - 3 * (A ^ 2 + B ^ 2)))) +
      (5 / 16) * (((a ^ 2 - b ^ 2) * (6 * c ^ 2 - (a ^ 2 + b ^ 2))) *
                  ((A ^ 2 - B ^ 2) * (6 * C ^ 2 - (A ^ 2 + B ^ 2)))) +
      (5 / 16) * ((2 * a * b * (6 * c ^ 2 - (a ^ 2 + b ^ 2))) *
                  (2 * A * B * (6 * C ^ 2 - (A ^ 2 + B ^ 2)))) +
      (35 / 8) * ((c * a * (a ^ 2 - 3 * b ^ 2)) * (C * A * (A ^ 2 - 3 * B ^ 2))) +
      (35 / 8) * ((c * b * (3 * a ^ 2 - b ^ 2)) * (C * B * (3 * A ^ 2 - B ^ 2))) +
      (35 / 64) * ((a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) * (A ^ 4 - 6 * A ^ 2 * B ^ 2 + B ^ 4)) +
      (35 / 64) * ((4 * a * b * (a ^ 2 - b ^ 2)) * (4 * A * B * (A ^ 2 - B ^ 2))) := by
  dsimp only
  ring

lemma P4_psd {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, P4 (inner ℝ (x i) (x j)) := by
  have hterm : ∀ i j : Fin m, P4 (inner ℝ (x i) (x j)) =
      (1 / 64) * ((8 * x i 2 ^ 4 - 24 * x i 2 ^ 2 * (x i 0 ^ 2 + x i 1 ^ 2) + 3 * (x i 0 ^ 2 + x i 1 ^ 2) ^ 2) *
                  (8 * x j 2 ^ 4 - 24 * x j 2 ^ 2 * (x j 0 ^ 2 + x j 1 ^ 2) + 3 * (x j 0 ^ 2 + x j 1 ^ 2) ^ 2)) +
      (5 / 8) * ((x i 2 * x i 0 * (4 * x i 2 ^ 2 - 3 * (x i 0 ^ 2 + x i 1 ^ 2))) *
                 (x j 2 * x j 0 * (4 * x j 2 ^ 2 - 3 * (x j 0 ^ 2 + x j 1 ^ 2)))) +
      (5 / 8) * ((x i 2 * x i 1 * (4 * x i 2 ^ 2 - 3 * (x i 0 ^ 2 + x i 1 ^ 2))) *
                 (x j 2 * x j 1 * (4 * x j 2 ^ 2 - 3 * (x j 0 ^ 2 + x j 1 ^ 2)))) +
      (5 / 16) * (((x i 0 ^ 2 - x i 1 ^ 2) * (6 * x i 2 ^ 2 - (x i 0 ^ 2 + x i 1 ^ 2))) *
                  ((x j 0 ^ 2 - x j 1 ^ 2) * (6 * x j 2 ^ 2 - (x j 0 ^ 2 + x j 1 ^ 2)))) +
      (5 / 16) * ((2 * x i 0 * x i 1 * (6 * x i 2 ^ 2 - (x i 0 ^ 2 + x i 1 ^ 2))) *
                  (2 * x j 0 * x j 1 * (6 * x j 2 ^ 2 - (x j 0 ^ 2 + x j 1 ^ 2)))) +
      (35 / 8) * ((x i 2 * x i 0 * (x i 0 ^ 2 - 3 * x i 1 ^ 2)) * (x j 2 * x j 0 * (x j 0 ^ 2 - 3 * x j 1 ^ 2))) +
      (35 / 8) * ((x i 2 * x i 1 * (3 * x i 0 ^ 2 - x i 1 ^ 2)) * (x j 2 * x j 1 * (3 * x j 0 ^ 2 - x j 1 ^ 2))) +
      (35 / 64) * ((x i 0 ^ 4 - 6 * x i 0 ^ 2 * x i 1 ^ 2 + x i 1 ^ 4) *
                   (x j 0 ^ 4 - 6 * x j 0 ^ 2 * x j 1 ^ 2 + x j 1 ^ 4)) +
      (35 / 64) * ((4 * x i 0 * x i 1 * (x i 0 ^ 2 - x i 1 ^ 2)) *
                   (4 * x j 0 * x j 1 * (x j 0 ^ 2 - x j 1 ^ 2))) := by
    intro i j
    have hid := P4_hom_id (x i 0) (x i 1) (x i 2) (x j 0) (x j 1) (x j 2)
    dsimp only at hid
    rw [norm_sq_coords (hx i), norm_sq_coords (hx j)] at hid
    simp only [one_pow, mul_one] at hid
    simpa only [P4, inner_eq_coords] using hid
  simp_rw [hterm, Finset.sum_add_distrib]
  repeat' apply add_nonneg
  all_goals exact sum_weighted_nonneg (by norm_num) _

lemma delsarte_lp_bound {m : ℕ} (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (t0 c0 c1 c2 c3 c4 : ℝ) (f : ℝ → ℝ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hf_eq : ∀ t, f t = c0 + c1 * P1 t + c2 * P2 t + c3 * P3 t + c4 * P4 t)
    (hf_nonpos : ∀ t, -1 ≤ t → t < t0 → f t ≤ 0)
    (hgap : f 1 < (m : ℝ) * c0) :
    ∃ i j, i ≠ j ∧ t0 ≤ inner ℝ (x i) (x j) := by
  by_contra! hbad
  have hlower : (m : ℝ) ^ 2 * c0 ≤ ∑ i : Fin m, ∑ j : Fin m, f (inner ℝ (x i) (x j)) := by
    simp_rw [hf_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : (∑ _i : Fin m, ∑ _j : Fin m, c0) = (m : ℝ) ^ 2 * c0 := by
      simp [sq, mul_assoc]
    have h1 := mul_nonneg hc1 (P1_psd x)
    have h2 := mul_nonneg hc2 (P2_psd x hx)
    have h3 := mul_nonneg hc3 (P3_psd x hx)
    have h4 := mul_nonneg hc4 (P4_psd x hx)
    linarith
  have hupper : (∑ i : Fin m, ∑ j : Fin m, f (inner ℝ (x i) (x j))) ≤ (m : ℝ) * f 1 := by
    have hpoint : ∀ i j : Fin m,
        f (inner ℝ (x i) (x j)) ≤ if j = i then f 1 else 0 := by
      intro i j
      split_ifs with heq
      · rw [heq, real_inner_self_eq_norm_sq, hx i]
        norm_num
      · have habs : |inner ℝ (x i) (x j)| ≤ 1 := by
          simpa [hx i, hx j] using abs_real_inner_le_norm (x i) (x j)
        exact hf_nonpos _ (abs_le.mp habs).1 (hbad i j (Ne.symm heq))
    calc (∑ i : Fin m, ∑ j : Fin m, f (inner ℝ (x i) (x j)))
        ≤ ∑ i : Fin m, ∑ j : Fin m, (if j = i then f 1 else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
      _ = (m : ℝ) * f 1 := by simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmul : (m : ℝ) * f 1 < (m : ℝ) ^ 2 * c0 := by
    have := mul_lt_mul_of_pos_left hgap hm_pos
    nlinarith
  linarith

lemma simplex_bound {m : ℕ} (hm : 2 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ -(1 : ℝ) / ((m : ℝ) - 1) ≤ inner ℝ (x i) (x j) := by
  by_contra! hbad
  have hpsd := P1_psd x
  simp only [P1] at hpsd
  have hrow : ∀ i : Fin m, ∑ j : Fin m, inner ℝ (x i) (x j) < 0 := by
    intro i
    let S := (Finset.univ : Finset (Fin m)).erase i
    have hcard : S.card = m - 1 := by simp [S]
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : ∑ j ∈ S, inner ℝ (x i) (x j) < ∑ _j ∈ S, -(1 : ℝ) / ((m : ℝ) - 1) :=
      Finset.sum_lt_sum_of_nonempty hne fun j hj => hbad i j (Finset.mem_erase.mp hj).1.symm
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hsum : (∑ _j ∈ S, -(1 : ℝ) / ((m : ℝ) - 1)) = -1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hm1]
    rw [hsum] at hlt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hx i]
    change (1 : ℝ) ^ 2 + ∑ j ∈ S, inner ℝ (x i) (x j) < 0
    linarith
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have htot : ∑ i : Fin m, ∑ j : Fin m, inner ℝ (x i) (x j) < ∑ _i : Fin m, (0 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne_univ fun i _ => hrow i
  simp only [Finset.sum_const_zero] at htot
  linarith

lemma orth_proj_step {n : ℕ} {a : Fin (n + 2) → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i j, i ≠ j → inner ℝ (a i) (a j) < 0) :
    a 0 ≠ 0 ∧
    ∃ b : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
      (∀ i, inner ℝ (b i) (a 0) = 0) ∧
      (∀ p, (∀ k, inner ℝ (a k) p = 0) → ∀ i, inner ℝ (b i) p = 0) ∧
      (∀ i j, i ≠ j → inner ℝ (b i) (b j) < 0) := by
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have hlt := ha 0 1 Fin.zero_ne_one
    rw [h0, inner_zero_left] at hlt
    linarith
  have hnorm0 : 0 < inner ℝ (a 0) (a 0) := real_inner_self_pos.mpr ha0
  refine ⟨ha0, fun i => a i.succ - (inner ℝ (a i.succ) (a 0) / inner ℝ (a 0) (a 0)) • a 0, ?_, ?_, ?_⟩
  · intro i
    rw [inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    rw [div_mul_cancel₀ _ hnorm0.ne']
    ring
  · intro p hp i
    rw [inner_sub_left, inner_smul_left, hp i.succ, hp 0]
    simp
  · intro i j hij
    have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
    have hne_i : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hne_j : j.succ ≠ 0 := Fin.succ_ne_zero j
    have hi0 : inner ℝ (a i.succ) (a 0) < 0 := ha i.succ 0 hne_i
    have hj0 : inner ℝ (a j.succ) (a 0) < 0 := ha j.succ 0 hne_j
    have hij' : inner ℝ (a i.succ) (a j.succ) < 0 := ha i.succ j.succ hne
    have hcalc : inner ℝ (a i.succ - (inner ℝ (a i.succ) (a 0) / inner ℝ (a 0) (a 0)) • a 0)
        (a j.succ - (inner ℝ (a j.succ) (a 0) / inner ℝ (a 0) (a 0)) • a 0) =
        inner ℝ (a i.succ) (a j.succ) -
        (inner ℝ (a i.succ) (a 0) * inner ℝ (a j.succ) (a 0)) / inner ℝ (a 0) (a 0) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, real_inner_comm (a 0) (a j.succ)]
      simp only [conj_trivial]
      have hne0 : inner ℝ (a 0) (a 0) ≠ 0 := hnorm0.ne'
      field_simp [hne0]
      ring
    rw [hcalc]
    have hpos : 0 < (inner ℝ (a i.succ) (a 0) * inner ℝ (a j.succ) (a 0)) / inner ℝ (a 0) (a 0) :=
      div_pos (mul_pos_of_neg_of_neg hi0 hj0) hnorm0
    linarith

lemma no_four_orth_nonzero (f : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hne : ∀ i, f i ≠ 0) (horth : ∀ i j, i ≠ j → inner ℝ (f i) (f j) = 0) : False := by
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h0 : inner ℝ (∑ i : Fin 4, g i • f i) (f k) = 0 := by rw [hg, inner_zero_left]
    rw [sum_inner] at h0
    have hterm : ∀ i : Fin 4, inner ℝ (g i • f i) (f k) = if i = k then g k * inner ℝ (f k) (f k) else 0 := by
      intro i
      rw [inner_smul_left]
      simp only [conj_trivial]
      split_ifs with hik
      · subst hik; rfl
      · rw [horth i k hik, mul_zero]
    simp_rw [hterm] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    have hpos : inner ℝ (f k) (f k) ≠ 0 := (real_inner_self_pos.mpr (hne k)).ne'
    exact (mul_eq_zero.mp h0).resolve_right hpos
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

lemma orthoplex_bound {m : ℕ} (hm : 5 ≤ m) (x : Fin m → EuclideanSpace ℝ (Fin 3)) :
    ∃ i j, i ≠ j ∧ (0 : ℝ) ≤ inner ℝ (x i) (x j) := by
  by_contra! hbad
  let v : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun i => x ⟨i.val, by omega⟩
  have hv : ∀ i j, i ≠ j → inner ℝ (v i) (v j) < 0 := by
    intro i j hij
    exact hbad ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
  obtain ⟨hv0, w, hw_v0, _, hw_neg⟩ := orth_proj_step hv
  obtain ⟨hw0, u, hu_w0, hu_perp, hu_neg⟩ := orth_proj_step hw_neg
  have hu_v0 : ∀ i, inner ℝ (u i) (v 0) = 0 := hu_perp (v 0) hw_v0
  obtain ⟨hu0, z, hz_u0, hz_perp, hz_neg⟩ := orth_proj_step hu_neg
  have hz_v0 : ∀ i, inner ℝ (z i) (v 0) = 0 := hz_perp (v 0) hu_v0
  have hz_w0 : ∀ i, inner ℝ (z i) (w 0) = 0 := hz_perp (w 0) hu_w0
  have hz0 : z 0 ≠ 0 := by
    intro h0
    have hlt := hz_neg 0 1 Fin.zero_ne_one
    rw [h0, inner_zero_left] at hlt
    linarith
  refine no_four_orth_nonzero ![v 0, w 0, u 0, z 0] ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | exact absurd rfl hij
      | exact hw_v0 0
      | exact hu_v0 0
      | exact hz_v0 0
      | exact hu_w0 0
      | exact hz_w0 0
      | exact hz_u0 0
      | (rw [real_inner_comm]; exact hw_v0 0)
      | (rw [real_inner_comm]; exact hu_v0 0)
      | (rw [real_inner_comm]; exact hz_v0 0)
      | (rw [real_inner_comm]; exact hu_w0 0)
      | (rw [real_inner_comm]; exact hz_w0 0)
      | (rw [real_inner_comm]; exact hz_u0 0)

lemma bound_11 (x : Fin 11 → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ (2 : ℝ) / 5 ≤ inner ℝ (x i) (x j) := by
  refine delsarte_lp_bound (by omega) x hx (2 / 5)
    (1 / 4) (71 / 100) (61 / 70) (16 / 25) (8 / 35)
    (fun t => (t + 1) * (t + 1 / 2) ^ 2 * (t - 2 / 5))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro t
    simp only [P1, P2, P3, P4]
    ring
  · intro t ht1 ht2
    have h1 : 0 ≤ t + 1 := by linarith
    have h2 : 0 ≤ (t + 1 / 2) ^ 2 := sq_nonneg _
    have h3 : t - 2 / 5 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) h3
  · norm_num

lemma bound_12 (x : Fin 12 → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ (223 : ℝ) / 500 ≤ inner ℝ (x i) (x j) := by
  refine delsarte_lp_bound (by omega) x hx (223 / 500)
    (1247 / 6000) (6249 / 10000) (4253 / 5250) (777 / 1250) (8 / 35)
    (fun t => (t + 1) * (t + 1 / 2) ^ 2 * (t - 223 / 500))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro t
    simp only [P1, P2, P3, P4]
    ring
  · intro t ht1 ht2
    have h1 : 0 ≤ t + 1 := by linarith
    have h2 : 0 ≤ (t + 1 / 2) ^ 2 := sq_nonneg _
    have h3 : t - 223 / 500 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) h3
  · norm_num

end OMA.TammesH1

theorem OMA.solution : OMA.R_oeis_a084829_R1_H1_R1.H1 := by
  intro m hm hrange x hx
  by_cases h4 : m ≤ 4
  · simpa only [if_pos h4] using OMA.TammesH1.simplex_bound hm x hx
  · by_cases h6 : m ≤ 6
    · simpa only [if_neg h4, if_pos h6] using OMA.TammesH1.orthoplex_bound (by omega) x
    · rcases hrange with hle | rfl | rfl
      · omega
      · norm_num
        exact OMA.TammesH1.bound_11 x hx
      · norm_num
        exact OMA.TammesH1.bound_12 x hx
