import OMAStatements.S_oeis_a278472_c2
import Mathlib

open PowerSeries OMA.S_oeis_a278472_c2

private noncomputable abbrev D := d⁄dX ℚ

private lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

private noncomputable def B (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((2 * n + k).choose n : ℚ)

private noncomputable def S0 : ℚ⟦X⟧ :=
  (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (-4 * X)

private noncomputable def Cat : ℚ⟦X⟧ := B 1 * S0

private lemma S0_sq : S0 ^ 2 = 1 - 4 * X := by
  have u : HasSubst (-4 * X : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  rw [S0, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma B0_mul_S0 : B 0 * S0 = 1 := by
  have hB0_ode : (1 - 4 * X) * D (B 0) = 2 * B 0 := by
    ext n
    have hch : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) * (n + 1 : ℚ) =
        (2 * (2 * n + 1) : ℚ) * ((2 * n).choose n : ℚ) := by
      have h1 : (2 * (n + 1)).choose (n + 1) * (n + 1) = (2 * n + 2) * (2 * n + 1).choose n := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
        simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq (2 * n + 1) n).symm
      have h4 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
        congr 1; omega
      have h2 : (2 * n + 1).choose n * (n + 1) = (2 * n + 1) * (2 * n).choose n := by
        have := Nat.add_one_mul_choose_eq (2 * n) n
        rw [h4] at this
        linarith
      have h3 : (2 * (n + 1)).choose (n + 1) * (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
        have h1' : (2 * (n + 1)).choose (n + 1) * (n + 1) =
            2 * ((2 * n + 1).choose n * (n + 1)) := by linarith
        rw [h1', h2]; ring
      exact_mod_cast h3
    cases n with
    | zero =>
      simp [sub_mul, mul_assoc, coeff_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff,
        coeff_derivative, B, ← map_ofNat C]
      simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, ← map_ofNat C,
        coeff_succ_X_mul, coeff_derivative, B, coeff_mk, add_zero]
      push_cast at hch ⊢
      linarith [hch]
  have hS0_ode : S0 * D S0 = -2 := by
    have h := congrArg D S0_sq
    simp [← map_ofNat C] at h
    simp only [map_ofNat] at h
    have h2 : (2 : ℚ⟦X⟧) * (S0 * D S0) = (2 : ℚ⟦X⟧) * (-2) := by linear_combination h
    exact mul_left_cancel₀ (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) h2
  have hD0 : D (B 0 * S0) = 0 := by
    have hS0_ne : S0 ≠ 0 := by
      intro h
      have := congrArg constantCoeff (h ▸ S0_sq)
      simp at this
    apply mul_left_cancel₀ hS0_ne
    have h1 : S0 * D (B 0 * S0) = D (B 0) * S0 ^ 2 + B 0 * (S0 * D S0) := by
      simp [D]; ring
    rw [h1, S0_sq, hS0_ode]
    linear_combination hB0_ode
  ext n
  cases n with
  | zero =>
    have hcc : constantCoeff S0 = 1 := by
      have u : HasSubst (-4 * X : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp)
      rw [S0]
      change MvPowerSeries.constantCoeff _ = 1
      rw [PowerSeries.constantCoeff_subst u]
      rw [finsum_eq_single _ 0]
      · simp [PowerSeries.binomialSeries]
      · intro d hd
        have hX0 : MvPowerSeries.constantCoeff (X : ℚ⟦X⟧) = 0 := PowerSeries.constantCoeff_X
        simp [hX0, zero_pow hd]
    simp [B, hcc]
  | succ n =>
    have h := congrArg (coeff n) hD0
    simp only [coeff_derivative, map_zero] at h
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h0 : coeff (n + 1) (B 0 * S0) = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · exact h1
      · exact absurd h2 hne
    simpa [coeff_one] using h0

private lemma two_X_Cat : 2 * X * Cat = 1 - S0 := by
  have h1 : 2 * X * B 1 = B 0 - 1 := by
    ext n
    cases n with
    | zero => simp [B]
    | succ n =>
      simp only [mul_assoc, coeff_succ_X_mul, map_sub, coeff_one, B, coeff_mk, coeff_C_mul,
        ← map_ofNat C]
      have hch : 2 * (2 * n + 1).choose n = (2 * (n + 1)).choose (n + 1) := by
        have h2 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
          rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
          congr 1; omega
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ, h2]
        ring
      have : n + 1 ≠ 0 := by omega
      simp [this]
      exact_mod_cast hch
  calc 2 * X * Cat = (2 * X * B 1) * S0 := by rw [Cat]; ring
    _ = (B 0 - 1) * S0 := by rw [h1]
    _ = B 0 * S0 - S0 := by ring
    _ = 1 - S0 := by rw [B0_mul_S0]

private lemma X_Cat_sq : X * Cat ^ 2 = Cat - 1 := by
  apply mul_left_cancel₀ (a := (4 * X : ℚ⟦X⟧)) (by
    exact mul_ne_zero (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) X_ne_zero)
  linear_combination (2 * X * Cat + 1 - S0) * two_X_Cat + S0_sq - 2 * two_X_Cat

private lemma B_eq_Cat_pow (k : ℕ) : B k = Cat ^ k * B 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pow_one, Cat, mul_assoc, mul_comm S0, B0_mul_S0, mul_one]
  | more k ih0 ih1 =>
    have hrec : X * B (k + 2) = B (k + 1) - B k := by
      ext n
      cases n with
      | zero => simp [B]
      | succ n =>
        simp only [coeff_succ_X_mul, map_sub, B, coeff_mk]
        have h1 : 2 * (n + 1) + (k + 1) = (2 * n + k + 2) + 1 := by omega
        have h2 : 2 * (n + 1) + k = 2 * n + k + 2 := by omega
        have h3 : 2 * n + (k + 2) = 2 * n + k + 2 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ]
        push_cast
        ring
    apply mul_left_cancel₀ X_ne_zero
    rw [hrec, ih1, ih0, pow_succ, pow_succ]
    linear_combination (Cat ^ k * B 0) * (-X_Cat_sq)

private lemma X_sq_mk_a :
    X ^ 2 * PowerSeries.mk a =
      (1 - 5 * X + 4 * X ^ 2 + (-1 + 3 * X + 2 * X ^ 2) * S0) *
        (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧)⁻¹ := by
  let F : ℚ⟦X⟧ := PowerSeries.mk fun i => (Nat.fib (i + 1) : ℚ)
  have hF : (1 - X - X ^ 2) * F = 1 := by
    ext n
    rcases n with _ | _ | n
    · simp [F]
    · simp [F, sub_mul, coeff_succ_X_mul, coeff_X_pow_mul']
    · simp only [sub_mul, one_mul, pow_two, mul_assoc, map_sub, coeff_succ_X_mul, coeff_one,
        F, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hfib : Nat.fib (n + 3) = Nat.fib (n + 1 + 1) + Nat.fib (n + 1) := by
        rw [show n + 3 = (n + 1) + 2 by omega, Nat.fib_add_two]; omega
      exact_mod_cast (by omega : (Nat.fib (n + 3) : ℤ) - Nat.fib (n + 1 + 1) - Nat.fib (n + 1) = 0)
  have hy : HasSubst (X * Cat) := .of_constantCoeff_zero' (by simp)
  have hA : PowerSeries.mk a = Cat ^ 2 * B 0 * F.subst (X * Cat) := by
    ext n
    rw [coeff_mk, a, mul_comm (Cat ^ 2 * B 0), PowerSeries.coeff_mul]
    have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff p.1 (F.subst (X * Cat)) * coeff p.2 (Cat ^ 2 * B 0) =
        ∑ i ∈ Finset.range (n + 1),
          ((Nat.fib (i + 1) : ℚ) * coeff p.1 ((X * Cat) ^ i)) * coeff p.2 (Cat ^ 2 * B 0) := by
      intro p hp
      rw [← Finset.sum_mul]
      congr 1
      have hcs := PowerSeries.coeff_subst hy F (Finsupp.single () p.1)
      change MvPowerSeries.coeff (Finsupp.single () p.1) (subst (X * Cat) F) = _
      rw [hcs, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
      · refine Finset.sum_congr rfl fun i _ => ?_
        change coeff i F • coeff p.1 ((X * Cat) ^ i) = _
        rw [smul_eq_mul, coeff_mk]
      · intro i hi
        simp only [Function.mem_support, ne_eq] at hi
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        apply hi
        have hp1 : p.1 < i := by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          omega
        change coeff i F • coeff p.1 ((X * Cat) ^ i) = 0
        rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    have hterm : coeff n ((X * Cat) ^ i * (Cat ^ 2 * B 0)) =
        ((2 * n - i + 2).choose (n + 2) : ℚ) := by
      have heq : (X * Cat) ^ i * (Cat ^ 2 * B 0) = X ^ i * B (i + 2) := by
        rw [B_eq_Cat_pow (i + 2), mul_pow, pow_add]; ring
      rw [heq, coeff_X_pow_mul', if_pos hi', B, coeff_mk]
      congr 1
      have h1 : 2 * (n - i) + (i + 2) = 2 * n - i + 2 := by omega
      rw [h1, ← Nat.choose_symm (by omega : n - i ≤ 2 * n - i + 2)]
      congr 1; omega
    calc (Nat.fib (i + 1) : ℚ) * ((2 * n - i + 2).choose (n + 2) : ℚ)
        = (Nat.fib (i + 1) : ℚ) * coeff n ((X * Cat) ^ i * (Cat ^ 2 * B 0)) := by rw [hterm]
      _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            (Nat.fib (i + 1) : ℚ) * coeff x.1 ((X * Cat) ^ i) * coeff x.2 (Cat ^ 2 * B 0) := by
          rw [PowerSeries.coeff_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
  have hFsub := congrArg (PowerSeries.substAlgHom hy) hF
  simp only [map_sub, map_one, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at hFsub
  have hden : (1 - X * Cat - (X * Cat) ^ 2) = S0 + X := by
    linear_combination -two_X_Cat - X * X_Cat_sq
  rw [hden] at hFsub
  have hrel : (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) * (X ^ 2 * PowerSeries.mk a) =
      1 - 5 * X + 4 * X ^ 2 + (-1 + 3 * X + 2 * X ^ 2) * S0 := by
    have hmul : (S0 + X) * S0 * (X ^ 2 * PowerSeries.mk a) = (X * Cat) ^ 2 := by
      rw [hA]
      calc (S0 + X) * S0 * (X ^ 2 * (Cat ^ 2 * B 0 * F.subst (X * Cat)))
          = (X * Cat) ^ 2 * (B 0 * S0) * ((S0 + X) * F.subst (X * Cat)) := by ring
        _ = (X * Cat) ^ 2 := by rw [B0_mul_S0, hFsub, mul_one, mul_one]
    have hxc2 : 4 * (X * Cat) ^ 2 = 2 - 4 * X - 2 * S0 := by
      linear_combination (2 * X * Cat + 1 - S0) * two_X_Cat + S0_sq
    have h1 : 4 * (1 - 4 * X - X * S0) * ((S0 + X) * S0) =
        2 * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) := by
      linear_combination (4 * (1 - 4 * X - X * S0) - 4 * X ^ 2) * S0_sq
    have h2 : (1 - 4 * X - X * S0) * (2 - 4 * X - 2 * S0) =
        2 * (1 - 5 * X + 4 * X ^ 2 + (-1 + 3 * X + 2 * X ^ 2) * S0) := by
      linear_combination 2 * X * S0_sq
    apply mul_left_cancel₀ (a := (2 : ℚ⟦X⟧)) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))
    linear_combination 4 * (1 - 4 * X - X * S0) * hmul
      + (1 - 4 * X - X * S0) * hxc2
      - (X ^ 2 * PowerSeries.mk a) * h1 + h2
  have hinv := PowerSeries.mul_inv_cancel (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧)
    (by simp [map_ofNat])
  calc X ^ 2 * PowerSeries.mk a
      = ((2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) * (X ^ 2 * PowerSeries.mk a)) *
          (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧)⁻¹ := by
        rw [mul_comm (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3), mul_assoc, hinv, mul_one]
    _ = _ := by rw [hrel]

theorem OMA.solution : type_of% @OMA.S_oeis_a278472_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  set A : ℚ⟦X⟧ := X ^ 2 * PowerSeries.mk a
  have ha (m : ℕ) : a m = coeff (m + 2) A := by
    simp [A, coeff_X_pow_mul']
  rw [ha (k + 3), ha (k + 3 - 1), ha (k + 3 - 2), ha (k + 3 - 3)]
  have e : A = (1 - 5 * X + 4 * X ^ 2 + (-1 + 3 * X + 2 * X ^ 2) * S0) *
      (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧)⁻¹ := X_sq_mk_a
  have q :
      C 4 * D (D (D A)) * X ^ 2 - C 32 * D (D (D A)) * X ^ 3 + C 60 * D (D (D A)) * X ^ 4
        + C 16 * D (D (D A)) * X ^ 5 - C 20 * D (D A) * X + C 72 * D (D A) * X ^ 2
        + C 28 * D (D A) * X ^ 3 + C 56 * D (D A) * X ^ 4 + C 24 * D A + C 24 * D A * X
        - C 128 * D A * X ^ 2 - C 24 * D A * X ^ 3 - C 72 * A + C 56 * A * X - C 24 * A * X ^ 2 =
      C 8 * X := by
    refine mul_left_cancel₀
      (a := (-1 + 18 * X - 125 * X ^ 2 + 400 * X ^ 3 - 484 * X ^ 4 - 208 * X ^ 5 + 576 * X ^ 6 + 256 * X ^ 7 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S0 (-1 + 3 * X + 2 * X ^ 2)
      (A * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) - (1 - 5 * X + 4 * X ^ 2))
      (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [S0_sq, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (X ^ 2 - 11 * X ^ 3 + 38 * X ^ 4 - 32 * X ^ 5 - 32 * X ^ 6) * h3
      + (-5 * X + 66 * X ^ 2 - 266 * X ^ 3 + 256 * X ^ 4 + 288 * X ^ 5) * h2 + (6 - 102 * X
      + 526 * X ^ 2 - 664 * X ^ 3 - 704 * X ^ 4) * h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
