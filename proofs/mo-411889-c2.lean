import OMAStatements.S_mo_411889_c2

open OMA.S_mo_411889_c2

private def hl2 {F : Type*} [Field F] (u v t : F) (a b : ℕ) : F :=
  u ^ a * v ^ b * ((u - t * v) / (u - v)) + v ^ a * u ^ b * ((v - t * u) / (v - u))

private lemma hl2_step {F : Type*} [Field F] (u v t : F) (huv : u ≠ v) (a b : ℕ) (h : 1 ≤ b) :
    hl2 u v t a b - t * hl2 u v t b a =
      t * (hl2 u v t (a + 1) (b - 1) - t * hl2 u v t (b - 1) (a + 1)) -
        (1 - t ^ 2) * hl2 u v t (b - 1) (a + 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h2 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  simp only [hl2, Nat.add_sub_cancel, pow_succ]
  field_simp [h1, h2]
  ring

private lemma hl2_straighten {F : Type*} [Field F] (u v t : F) (huv : u ≠ v) (ht : 1 + t ≠ 0) :
    ∀ d a : ℕ, 0 < d →
      hl2 u v t a (a + d) = t * hl2 u v t (a + d) a - (1 - t ^ 2) *
        ∑ j ∈ Finset.range (d / 2),
          t ^ j * (if d = 2 * j + 2 then (1 + t)⁻¹ else 1) *
            hl2 u v t (a + d - 1 - j) (a + 1 + j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd
    have h1 : u - v ≠ 0 := sub_ne_zero.mpr huv
    have h2 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    rcases d with _ | _ | _ | d'
    · omega
    · simp only [show (1 : ℕ) / 2 = 0 by omega, Finset.range_zero, Finset.sum_empty, mul_zero,
        sub_zero, hl2, pow_add, pow_one]
      field_simp [h1, h2]
      ring
    · simp only [show (2 : ℕ) / 2 = 1 by omega, Finset.range_one, Finset.sum_singleton, pow_zero,
        one_mul, ite_true, Nat.sub_zero, Nat.add_sub_cancel, show a + 2 - 1 = a + 1 by omega,
        hl2, pow_add, pow_one, pow_two]
      field_simp [h1, h2, ht]
      ring
    · have hstep := hl2_step u v t huv a (a + (d' + 3)) (by omega)
      have hsub : a + (d' + 3) - 1 = (a + 1) + (d' + 1) := by omega
      rw [hsub] at hstep
      have hih := ih (d' + 1) (by omega) (a + 1) (by omega)
      have hrange : (d' + 3) / 2 = (d' + 1) / 2 + 1 := by omega
      rw [hrange, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, show ¬ (d' + 3 = 2 * 0 + 2) by omega, ite_false,
        Nat.sub_zero, add_zero]
      have hsum : ∑ k ∈ Finset.range ((d' + 1) / 2),
          t ^ (k + 1) * (if d' + 3 = 2 * (k + 1) + 2 then (1 + t)⁻¹ else 1) *
            hl2 u v t (a + (d' + 3) - 1 - (k + 1)) (a + 1 + (k + 1)) =
          t * ∑ k ∈ Finset.range ((d' + 1) / 2),
            t ^ k * (if d' + 1 = 2 * k + 2 then (1 + t)⁻¹ else 1) *
              hl2 u v t (a + 1 + (d' + 1) - 1 - k) (a + 1 + 1 + k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcond : (d' + 3 = 2 * (k + 1) + 2) ↔ (d' + 1 = 2 * k + 2) := by omega
        have hi1 : a + (d' + 3) - 1 - (k + 1) = a + 1 + (d' + 1) - 1 - k := by omega
        have hi2 : a + 1 + (k + 1) = a + 1 + 1 + k := by omega
        simp only [hcond, hi1, hi2, pow_succ]
        ring
      rw [hsum, show a + (d' + 3) - 1 = a + 1 + (d' + 1) by omega]
      linear_combination hstep + t * hih

private lemma term_split {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (t : F)
    (l : Fin n → ℕ) (k : ℕ) (hk : k + 1 < n) (w : Equiv.Perm (Fin n)) (u v : ℕ) :
    let i0 : Fin n := ⟨k, by omega⟩
    let i1 : Fin n := ⟨k + 1, hk⟩
    (∏ i, x (w i) ^ upd2 l k hk u v i) *
      (∏ i : Fin n, ∏ j : Fin n, if i < j then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1) =
    ((∏ i ∈ (Finset.univ.erase i0).erase i1, x (w i) ^ l i) *
      (∏ i : Fin n, ∏ j : Fin n,
        if i < j ∧ ¬ (i = i0 ∧ j = i1) then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1)) *
    (x (w i0) ^ u * x (w i1) ^ v * ((x (w i0) - t * x (w i1)) / (x (w i0) - x (w i1)))) := by
  intro i0 i1
  have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
  have hlt : i0 < i1 := by simp [Fin.lt_def, i0, i1]
  have hmon : ∏ i, x (w i) ^ upd2 l k hk u v i =
      (∏ i ∈ (Finset.univ.erase i0).erase i1, x (w i) ^ l i) * (x (w i0) ^ u * x (w i1) ^ v) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, x (w i) ^ upd2 l k hk u v i =
        ∏ i ∈ (Finset.univ.erase i0).erase i1, x (w i) ^ l i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [upd2, i0, i1, hi0, hi1]
    rw [hrest]
    have hu : upd2 l k hk u v i0 = u := by
      simp [upd2, i0, i1, Function.update_of_ne h01]
    have hv : upd2 l k hk u v i1 = v := by
      simp [upd2, i1]
    rw [hu, hv]
    ring
  have hprod : (∏ i : Fin n, ∏ j : Fin n,
        if i < j then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1) =
      (∏ i : Fin n, ∏ j : Fin n,
        if i < j ∧ ¬ (i = i0 ∧ j = i1) then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1) *
      ((x (w i0) - t * x (w i1)) / (x (w i0) - x (w i1))) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => ∏ j : Fin n,
        if i < j ∧ ¬ (i = i0 ∧ j = i1) then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1)
      (Finset.mem_univ i0)]
    have houter : ∏ i ∈ Finset.univ.erase i0, ∏ j : Fin n,
          (if i < j then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1) =
        ∏ i ∈ Finset.univ.erase i0, ∏ j : Fin n,
          (if i < j ∧ ¬ (i = i0 ∧ j = i1) then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1) := by
      refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j _ => ?_
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [hi0]
    rw [houter]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i1)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if i0 < j ∧ ¬ (i0 = i0 ∧ j = i1) then (x (w i0) - t * x (w j)) / (x (w i0) - x (w j)) else 1)
      (Finset.mem_univ i1)]
    have hinner : ∏ j ∈ Finset.univ.erase i1,
          (if i0 < j then (x (w i0) - t * x (w j)) / (x (w i0) - x (w j)) else 1) =
        ∏ j ∈ Finset.univ.erase i1,
          (if i0 < j ∧ ¬ (i0 = i0 ∧ j = i1) then (x (w i0) - t * x (w j)) / (x (w i0) - x (w j)) else 1) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      simp [hj1]
    rw [hinner]
    simp only [hlt, ite_true, and_true, not_true_eq_false, and_false, ite_false, one_mul]
    ring
  rw [hmon, hprod]
  ring

private lemma coeff_swap_inv {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (t : F)
    (l : Fin n → ℕ) (k : ℕ) (hk : k + 1 < n) (w : Equiv.Perm (Fin n)) :
    let i0 : Fin n := ⟨k, by omega⟩
    let i1 : Fin n := ⟨k + 1, hk⟩
    let s : Equiv.Perm (Fin n) := Equiv.swap i0 i1
    (∏ i ∈ (Finset.univ.erase i0).erase i1, x ((w * s) i) ^ l i) *
      (∏ i : Fin n, ∏ j : Fin n,
        if i < j ∧ ¬ (i = i0 ∧ j = i1) then
          (x ((w * s) i) - t * x ((w * s) j)) / (x ((w * s) i) - x ((w * s) j)) else 1) =
    (∏ i ∈ (Finset.univ.erase i0).erase i1, x (w i) ^ l i) *
      (∏ i : Fin n, ∏ j : Fin n,
        if i < j ∧ ¬ (i = i0 ∧ j = i1) then
          (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1) := by
  intro i0 i1 s
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [s, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · rw [Fintype.prod_equiv s (fun i => ∏ j : Fin n,
        if i < j ∧ ¬ (i = i0 ∧ j = i1) then
          (x ((w * s) i) - t * x ((w * s) j)) / (x ((w * s) i) - x ((w * s) j)) else 1)
      (fun i => ∏ j : Fin n,
        if i < j ∧ ¬ (i = i0 ∧ j = i1) then
          (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1)]
    intro i
    rw [Fintype.prod_equiv s (fun j =>
        if i < j ∧ ¬ (i = i0 ∧ j = i1) then
          (x ((w * s) i) - t * x ((w * s) j)) / (x ((w * s) i) - x ((w * s) j)) else 1)
      (fun j =>
        if s i < j ∧ ¬ (s i = i0 ∧ j = i1) then
          (x (w (s i)) - t * x (w j)) / (x (w (s i)) - x (w j)) else 1)]
    intro j
    have hcond : (i < j ∧ ¬ (i = i0 ∧ j = i1)) ↔ (s i < s j ∧ ¬ (s i = i0 ∧ s j = i1)) := by
      have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
      by_cases hi0 : i = i0
      · subst hi0
        by_cases hj1 : j = i1
        · subst hj1; simp [s, Fin.lt_def, i0, i1]
        · by_cases hj0 : j = i0
          · subst hj0; simp [s]
          · simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj0 hj1,
              Fin.lt_def, i0, i1]
            have h1 : j.val ≠ k := fun h => hj0 (Fin.ext h)
            have h2 : j.val ≠ k + 1 := fun h => hj1 (Fin.ext h)
            constructor
            · intro h; refine ⟨by omega, fun h' => h01.symm h'.1⟩
            · intro h; refine ⟨by omega, fun h' => hj1 h'.2⟩
      · by_cases hi1 : i = i1
        · subst hi1
          by_cases hj0 : j = i0
          · subst hj0; simp [s, Fin.lt_def, i0, i1]
          · by_cases hj1 : j = i1
            · subst hj1; simp [s]
            · simp only [s, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj0 hj1,
                Fin.lt_def, i0, i1]
              have h1 : j.val ≠ k := fun h => hj0 (Fin.ext h)
              have h2 : j.val ≠ k + 1 := fun h => hj1 (Fin.ext h)
              constructor <;> intro h <;> refine ⟨by omega, fun h' => hj1 h'.2⟩
        · by_cases hj0 : j = i0
          · subst hj0
            simp only [s, Equiv.swap_apply_of_ne_of_ne hi0 hi1, Equiv.swap_apply_left,
              Fin.lt_def, i0, i1]
            have h1 : i.val ≠ k := fun h => hi0 (Fin.ext h)
            have h2 : i.val ≠ k + 1 := fun h => hi1 (Fin.ext h)
            constructor <;> intro h <;> refine ⟨by omega, fun h' => hi0 h'.1⟩
          · by_cases hj1 : j = i1
            · subst hj1
              simp only [s, Equiv.swap_apply_of_ne_of_ne hi0 hi1, Equiv.swap_apply_right,
                Fin.lt_def, i0, i1]
              have h1 : i.val ≠ k := fun h => hi0 (Fin.ext h)
              have h2 : i.val ≠ k + 1 := fun h => hi1 (Fin.ext h)
              constructor <;> intro h <;> refine ⟨by omega, fun h' => hi0 h'.1⟩
            · simp [s, Equiv.swap_apply_of_ne_of_ne hi0 hi1, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
    simp only [Equiv.Perm.mul_apply, hcond]

private lemma R_eq_half_sum {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (t : F)
    (l : Fin n → ℕ) (k : ℕ) (hk : k + 1 < n) (u v : ℕ) :
    let i0 : Fin n := ⟨k, by omega⟩
    let i1 : Fin n := ⟨k + 1, hk⟩
    R x t (upd2 l k hk u v) =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w i0 < w i1),
        ((∏ i ∈ (Finset.univ.erase i0).erase i1, x (w i) ^ l i) *
          (∏ i : Fin n, ∏ j : Fin n,
            if i < j ∧ ¬ (i = i0 ∧ j = i1) then
              (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1)) *
        hl2 (x (w i0)) (x (w i1)) t u v := by
  intro i0 i1
  let s : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
  let S := Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w i0 < w i1)
  let T := Finset.univ.filter (fun w : Equiv.Perm (Fin n) => ¬ (w i0 < w i1))
  rw [R, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun w : Equiv.Perm (Fin n) => w i0 < w i1)]
  have hT : ∑ w ∈ T,
      (∏ i, x (w i) ^ upd2 l k hk u v i) *
        (∏ i : Fin n, ∏ j : Fin n,
          if i < j then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1) =
      ∑ w ∈ S,
        (∏ i, x ((w * s) i) ^ upd2 l k hk u v i) *
          (∏ i : Fin n, ∏ j : Fin n,
            if i < j then (x ((w * s) i) - t * x ((w * s) j)) / (x ((w * s) i) - x ((w * s) j)) else 1) := by
    refine Finset.sum_nbij (fun w => w * s) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simp only [Equiv.Perm.mul_apply, s, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact lt_of_le_of_ne (not_lt.mp hw) (fun h => h01 (w.injective h.symm))
    · intro w₁ _ w₂ _ h
      exact mul_right_cancel h
    · intro w hw
      refine ⟨w * s, ?_, by simp [s, mul_assoc]⟩
      simp only [Finset.mem_coe, T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simp only [Equiv.Perm.mul_apply, s, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt.mpr hw.le
    · intro w _
      simp [s, mul_assoc]
  rw [hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [term_split x t l k hk w u v, term_split x t l k hk (w * s) u v, coeff_swap_inv x t l k hk w]
  change _ * (x (w i0) ^ u * x (w i1) ^ v * ((x (w i0) - t * x (w i1)) / (x (w i0) - x (w i1)))) +
    _ * (x ((w * s) i0) ^ u * x ((w * s) i1) ^ v * ((x ((w * s) i0) - t * x ((w * s) i1)) / (x ((w * s) i0) - x ((w * s) i1)))) = _
  simp only [Equiv.Perm.mul_apply, s, Equiv.swap_apply_left, Equiv.swap_apply_right, hl2]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_411889_c2.main := by
  intro F _ n x t hx ht l k hk hlt
  dsimp only
  set a := l ⟨k, by omega⟩
  set b := l ⟨k + 1, hk⟩
  have hl_eq : upd2 l k hk a b = l := by
    ext i
    by_cases hi1 : i = ⟨k + 1, hk⟩
    · subst hi1; simp [upd2, b]
    · by_cases hi0 : i = ⟨k, by omega⟩
      · subst hi0; simp [upd2, hi1, a]
      · simp [upd2, hi0, hi1]
  conv_lhs => rw [← hl_eq]
  rw [R_eq_half_sum x t l k hk a b, R_eq_half_sum x t l k hk b a]
  simp_rw [R_eq_half_sum x t l k hk]
  rw [Finset.mul_sum]
  have hswap : ∑ j ∈ Finset.range ((b - a) / 2),
      t ^ j * (if b - a = 2 * j + 2 then (1 + t)⁻¹ else 1) *
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w ⟨k, by omega⟩ < w ⟨k + 1, hk⟩),
          ((∏ i ∈ (Finset.univ.erase ⟨k, by omega⟩).erase ⟨k + 1, hk⟩, x (w i) ^ l i) *
            (∏ i : Fin n, ∏ j_1 : Fin n,
              if i < j_1 ∧ ¬ (i = ⟨k, by omega⟩ ∧ j_1 = ⟨k + 1, hk⟩) then
                (x (w i) - t * x (w j_1)) / (x (w i) - x (w j_1)) else 1)) *
          hl2 (x (w ⟨k, by omega⟩)) (x (w ⟨k + 1, hk⟩)) t (b - 1 - j) (a + 1 + j) =
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w ⟨k, by omega⟩ < w ⟨k + 1, hk⟩),
        ((∏ i ∈ (Finset.univ.erase ⟨k, by omega⟩).erase ⟨k + 1, hk⟩, x (w i) ^ l i) *
          (∏ i : Fin n, ∏ j_1 : Fin n,
            if i < j_1 ∧ ¬ (i = ⟨k, by omega⟩ ∧ j_1 = ⟨k + 1, hk⟩) then
              (x (w i) - t * x (w j_1)) / (x (w i) - x (w j_1)) else 1)) *
        ∑ j ∈ Finset.range ((b - a) / 2),
          t ^ j * (if b - a = 2 * j + 2 then (1 + t)⁻¹ else 1) *
            hl2 (x (w ⟨k, by omega⟩)) (x (w ⟨k + 1, hk⟩)) t (b - 1 - j) (a + 1 + j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hne : x (w ⟨k, by omega⟩) ≠ x (w ⟨k + 1, hk⟩) := by
    intro heq
    have h1 := w.injective (hx heq)
    have h2 := congr_arg Fin.val h1
    simp at h2
  have hst := hl2_straighten (x (w ⟨k, by omega⟩)) (x (w ⟨k + 1, hk⟩)) t hne ht (b - a) a (by omega)
  rw [show a + (b - a) = b by omega] at hst
  rw [hst]
  ring
