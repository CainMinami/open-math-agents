import OMAStatements.S_arxiv_1803_10224_c2
import Mathlib

namespace C1803
open OMA.S_arxiv_1803_10224_c2
open scoped LaurentSeries

lemma qD_add (f g : ℂ⸨X⸩) : qDeriv (f + g) = qDeriv f + qDeriv g := by
  ext n; simp [qDeriv, mul_add]

lemma qD_smul (c : ℂ) (f : ℂ⸨X⸩) : qDeriv (c • f) = c • qDeriv f := by
  ext n; simp [qDeriv]; ring

lemma qD_supp (f : ℂ⸨X⸩) : (qDeriv f).support ⊆ f.support := by
  intro n hn
  simp only [HahnSeries.mem_support, qDeriv, ne_eq, mul_eq_zero, not_or] at hn ⊢
  exact hn.2

lemma qD_mul (f g : ℂ⸨X⸩) : qDeriv (f * g) = f * qDeriv g + g * qDeriv f := by
  ext n
  rw [HahnSeries.coeff_add, mul_comm g, HahnSeries.coeff_mul_left' f.isPWO_support (qD_supp f),
    HahnSeries.coeff_mul_right' g.isPWO_support (qD_supp g)]
  change (n : ℂ) * (f * g).coeff n = _
  rw [HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_addAntidiagonal] at hp
  rw [← hp.2.2]
  simp only [qDeriv]
  push_cast
  ring

lemma qD_int (c : ℤ) : qDeriv (c : ℂ⸨X⸩) = 0 := by
  have h1 : qDeriv (1 : ℂ⸨X⸩) = 0 := by
    have := qD_mul 1 1
    simp only [one_mul] at this
    linear_combination -this
  have := map_zsmul (AddMonoidHom.mk' qDeriv qD_add) c 1
  simp only [AddMonoidHom.mk'_apply, h1, smul_zero, zsmul_eq_mul, mul_one] at this
  exact this

noncomputable def D : ℂ⸨X⸩ →+ ℂ⸨X⸩ := AddMonoidHom.mk' qDeriv qD_add

lemma D_leib (f g : ℂ⸨X⸩) : D (f * g) = f * D g + g * D f := qD_mul f g

lemma D_int (c : ℤ) : D (c : ℂ⸨X⸩) = 0 := qD_int c

lemma D_one : D 1 = 0 := by exact_mod_cast D_int 1

lemma D_nat (n : ℕ) : D (n : ℂ⸨X⸩) = 0 := by exact_mod_cast D_int n

instance : CharZero ℂ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective

lemma D_eq (f : ℂ⸨X⸩) : qDeriv f = D f := rfl

noncomputable def ld (f : ℂ⸨X⸩) : ℂ⸨X⸩ := D f / f

lemma ld_mul {f g : ℂ⸨X⸩} (hf : f ≠ 0) (hg : g ≠ 0) : ld (f * g) = ld f + ld g := by
  unfold ld; rw [D_leib]; field_simp; ring

lemma ld_one : ld 1 = 0 := by simp [ld, D_one]

lemma ld_pow {f : ℂ⸨X⸩} (hf : f ≠ 0) (n : ℕ) : ld (f ^ n) = n * ld f := by
  induction n with
  | zero => simp [ld_one]
  | succ n ih => rw [pow_succ, ld_mul (pow_ne_zero _ hf) hf, ih]; push_cast; ring

lemma ld_inv {f : ℂ⸨X⸩} (hf : f ≠ 0) : ld f⁻¹ = - ld f := by
  have := ld_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ld_one] at this
  linear_combination -this

lemma ld_zpow {f : ℂ⸨X⸩} (hf : f ≠ 0) (n : ℤ) : ld (f ^ n) = n * ld f := by
  cases n with
  | ofNat n => simpa using ld_pow hf n
  | negSucc n => rw [zpow_negSucc, ld_inv (pow_ne_zero _ hf), ld_pow hf]; push_cast; ring

lemma D_sub_one (J : ℂ⸨X⸩) : D (J - 1) = D J := by rw [map_sub, D_one, sub_zero]

lemma ld_form {J : ℂ⸨X⸩} (h0 : J ≠ 0) (h1 : J - 1 ≠ 0) (h2 : D J ≠ 0) (m k : ℕ) :
    autForm m J k ≠ 0 ∧ ld (autForm m J k) = k * (D (D J) / D J)
      + ((⌈(k : ℚ) / m⌉ - (k : ℤ) : ℤ) : ℂ⸨X⸩) * (D J / J)
      + ((⌈(k : ℚ) / 2⌉ - (k : ℤ) : ℤ) : ℂ⸨X⸩) * (D J / (J - 1)) := by
  have a1 : ((-1 : ℂ⸨X⸩)) ^ k ≠ 0 := pow_ne_zero _ (by simp)
  have a2 : D J ^ k ≠ 0 := pow_ne_zero _ h2
  have a3 := zpow_ne_zero (⌈(k : ℚ) / m⌉ - (k : ℤ)) h0
  have a4 := zpow_ne_zero (⌈(k : ℚ) / 2⌉ - (k : ℤ)) h1
  have h3 : ld (-1 : ℂ⸨X⸩) = 0 := by simp [ld, D_one]
  unfold autForm
  rw [D_eq]
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero a1 a2) a3) a4, ?_⟩
  rw [ld_mul (mul_ne_zero (mul_ne_zero a1 a2) a3) a4, ld_mul (mul_ne_zero a1 a2) a3, ld_mul a1 a2,
    ld_pow (by simp), ld_pow h2, ld_zpow h0, ld_zpow h1, h3]
  simp only [ld, D_sub_one]
  ring

/-- The form `u` with `logDisc = L u`. -/
noncomputable def u (m : ℕ) (J : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  D (D J) / D J - (1 - 1 / m) * (D J / J) - 1 / 2 * (D J / (J - 1))

lemma logDisc_eq {J : ℂ⸨X⸩} (h0 : J ≠ 0) (h1 : J - 1 ≠ 0) (h2 : D J ≠ 0) (m : ℕ) (hm : 3 ≤ m) :
    logDisc m J = (Nat.lcm 2 m : ℂ⸨X⸩) * u m J := by
  have h := (ld_form h0 h1 h2 m (Nat.lcm 2 m)).2
  unfold logDisc
  rw [D_eq]
  change ld _ = _
  rw [h]
  obtain ⟨a, ha⟩ := Nat.dvd_lcm_left 2 m
  obtain ⟨b, hb⟩ := Nat.dvd_lcm_right 2 m
  have hmQ : (m : ℚ) ≠ 0 := by positivity
  have hmL : (m : ℂ⸨X⸩) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have c1 : ⌈((Nat.lcm 2 m : ℕ) : ℚ) / 2⌉ = a := by
    rw [ha]; push_cast; rw [mul_div_cancel_left₀ _ (by norm_num)]; exact_mod_cast Int.ceil_natCast a
  have c2 : ⌈((Nat.lcm 2 m : ℕ) : ℚ) / m⌉ = b := by
    rw [hb]; push_cast; rw [mul_div_cancel_left₀ _ hmQ]; exact_mod_cast Int.ceil_natCast b
  rw [c1, c2]
  have e1 : ((Nat.lcm 2 m : ℕ) : ℂ⸨X⸩) = 2 * a := by exact_mod_cast congrArg (Nat.cast (R := ℂ⸨X⸩)) ha
  have e2 : ((Nat.lcm 2 m : ℕ) : ℂ⸨X⸩) = m * b := by exact_mod_cast congrArg (Nat.cast (R := ℂ⸨X⸩)) hb
  have e3 : (b : ℂ⸨X⸩) = (Nat.lcm 2 m : ℕ) * (1 / m) := by rw [e2]; field_simp
  have e4 : (a : ℂ⸨X⸩) = (Nat.lcm 2 m : ℕ) * (1 / 2) := by rw [e1]; ring
  push_cast
  rw [e3, e4]
  unfold u
  ring

lemma D_u {J : ℂ⸨X⸩} (h0 : J ≠ 0) (h1 : J - 1 ≠ 0) (h2 : D J ≠ 0) (m : ℕ) (hm : 3 ≤ m)
    (hJ : IsHauptmodul m J) :
    D (u m J) = u m J ^ 2 / 2 - (1 / 2 - 1 / m) ^ 2 / 2 * (D J ^ 2 / (J * (J - 1))) := by
  have hmL : (m : ℂ⸨X⸩) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hS := hJ.2.2
  simp only [D_eq] at hS
  have hdiv : ∀ x y : ℂ⸨X⸩, y ≠ 0 → D (x / y) = (D x * y - x * D y) / y ^ 2 := by
    intro x y hy
    have h := D_leib (x / y) y
    rw [div_mul_cancel₀ _ hy] at h
    field_simp at h ⊢
    linear_combination -h
  have hc : D (1 - 1 / (m : ℂ⸨X⸩)) = 0 := by
    rw [map_sub, hdiv _ _ hmL]; simp [D_one, D_nat]
  have hc2 : D (1 / 2 : ℂ⸨X⸩) = 0 := by
    have : D (2 : ℂ⸨X⸩) = 0 := by exact_mod_cast D_nat 2
    rw [hdiv _ _ two_ne_zero, this]; simp [D_one]
  have h3 : D (D (D J)) = 3 / 2 * D (D J) ^ 2 / D J - D J ^ 3 / 2 * ((1 - 1 / (m : ℂ⸨X⸩) ^ 2) / J ^ 2 + (3 / 4) / (J - 1) ^ 2
        + (1 / (m : ℂ⸨X⸩) ^ 2 - 3 / 4) / (J * (J - 1))) := by
    have : D J * D (D (D J)) = D J * (3 / 2 * D (D J) ^ 2 / D J - D J ^ 3 / 2 * ((1 - 1 / (m : ℂ⸨X⸩) ^ 2) / J ^ 2 + (3 / 4) / (J - 1) ^ 2
        + (1 / (m : ℂ⸨X⸩) ^ 2 - 3 / 4) / (J * (J - 1)))) := by
      rw [mul_sub, mul_div_cancel₀ _ h2]
      linear_combination (-1 / 2) * hS
    exact mul_left_cancel₀ h2 this
  unfold u
  rw [map_sub, map_sub, D_leib, D_leib, hc, hc2, hdiv _ _ h2, hdiv _ _ h0, hdiv _ _ h1, h3, D_sub_one]
  generalize D (D J) = A
  generalize D J = B at *
  field_simp
  ring



/-! The power series side. -/

noncomputable def θ (U : PowerSeries ℂ) : PowerSeries ℂ := PowerSeries.X * PowerSeries.derivative ℂ U

noncomputable def ι : PowerSeries ℂ →+* ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ

noncomputable def T : ℂ⸨X⸩ := HahnSeries.single (-1) 1

lemma ι_coeff (U : PowerSeries ℂ) (n : ℕ) : (ι U).coeff n = PowerSeries.coeff n U :=
  HahnSeries.ofPowerSeries_apply_coeff U n

lemma ι_neg (U : PowerSeries ℂ) (n : ℤ) (hn : n < 0) : (ι U).coeff n = 0 := by
  unfold ι
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨k, hk⟩
  simp at hk
  omega

lemma θ_coeff (U : PowerSeries ℂ) (n : ℕ) : PowerSeries.coeff n (θ U) = n * PowerSeries.coeff n U := by
  unfold θ
  cases n with
  | zero => simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma D_ι (U : PowerSeries ℂ) : D (ι U) = ι (θ U) := by
  ext n
  change (n : ℂ) * (ι U).coeff n = _
  rcases lt_or_ge n 0 with h | h
  · rw [ι_neg _ _ h, ι_neg _ _ h, mul_zero]
  · lift n to ℕ using h
    rw [ι_coeff, ι_coeff, θ_coeff]; simp

lemma D_T : D T = -T := by
  ext n
  change (n : ℂ) * (T).coeff n = _
  unfold T
  by_cases h : n = -1
  · subst h; simp
  · simp [HahnSeries.coeff_single_of_ne h]

lemma T_mul : T * ι PowerSeries.X = 1 := by
  unfold T ι
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]; simp

lemma T_ne : T ≠ 0 := left_ne_zero_of_mul_eq_one T_mul

lemma ι_inj : Function.Injective ι := HahnSeries.ofPowerSeries_injective

noncomputable def V (U : PowerSeries ℂ) : PowerSeries ℂ := θ U - U

lemma D_TU (U : PowerSeries ℂ) : D (T * ι U) = T * ι (V U) := by
  rw [D_leib, D_ι, D_T, V, map_sub]; ring

noncomputable def G (α : ℂ) (U : PowerSeries ℂ) : PowerSeries ℂ :=
  (PowerSeries.C (-2) * (V (V (V U)) * V U) + PowerSeries.C 3 * (V (V U) * V (V U)))
      * ((U * U) * ((U - PowerSeries.X) * (U - PowerSeries.X)))
    - ((V U * V U) * (V U * V U)) * (PowerSeries.C (1 - α ^ 2) * ((U - PowerSeries.X) * (U - PowerSeries.X))
        + PowerSeries.C (3 / 4) * (U * U) + PowerSeries.C (α ^ 2 - 3 / 4) * (U * (U - PowerSeries.X)))

/-- `x = P + X^n A` with `A(0) = a`, and `P(0) = p`. -/
def R (n : ℕ) (x P : PowerSeries ℂ) (p a : ℂ) : Prop :=
  PowerSeries.constantCoeff P = p ∧ ∃ A, x = P + PowerSeries.X ^ n * A ∧ PowerSeries.constantCoeff A = a

lemma R.add {n x P p a y Q q b} (h : R n x P p a) (h' : R n y Q q b) : R n (x + y) (P + Q) (p + q) (a + b) := by
  obtain ⟨h1, A, h2, h3⟩ := h
  obtain ⟨h1', A', h2', h3'⟩ := h'
  exact ⟨by rw [map_add, h1, h1'], A + A', by rw [h2, h2']; ring, by rw [map_add, h3, h3']⟩

lemma R.sub {n x P p a y Q q b} (h : R n x P p a) (h' : R n y Q q b) : R n (x - y) (P - Q) (p - q) (a - b) := by
  obtain ⟨h1, A, h2, h3⟩ := h
  obtain ⟨h1', A', h2', h3'⟩ := h'
  exact ⟨by rw [map_sub, h1, h1'], A - A', by rw [h2, h2']; ring, by rw [map_sub, h3, h3']⟩

lemma R.mul {n x P p a y Q q b} (h : R n x P p a) (h' : R n y Q q b) (hn : n ≠ 0) :
    R n (x * y) (P * Q) (p * q) (a * q + p * b) := by
  obtain ⟨h1, A, h2, h3⟩ := h
  obtain ⟨h1', A', h2', h3'⟩ := h'
  exact ⟨by rw [map_mul, h1, h1'], A * Q + P * A' + PowerSeries.X ^ n * (A * A'), by rw [h2, h2']; ring, by
    simp [h1, h1', h3, h3', hn]⟩

lemma R.const (n : ℕ) (P : PowerSeries ℂ) (p : ℂ) (h : PowerSeries.constantCoeff P = p) : R n P P p 0 :=
  ⟨h, 0, by simp, by simp⟩

lemma θ_const (P : PowerSeries ℂ) : PowerSeries.constantCoeff (θ P) = 0 := by simp [θ]

lemma θ_Xmul (n : ℕ) (A : PowerSeries ℂ) :
    θ (PowerSeries.X ^ n * A) = PowerSeries.X ^ n * ((n : PowerSeries ℂ) * A + θ A) := by
  unfold θ
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, PowerSeries.derivative_X, mul_one]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel]; ring

lemma R.V {n x P p a} (h : R n x P p a) : R n (V x) (V P) (-p) ((n - 1) * a) := by
  obtain ⟨h1, A, h2, h3⟩ := h
  refine ⟨by rw [C1803.V, map_sub, θ_const, h1]; ring, (n : PowerSeries ℂ) * A + θ A - A, ?_, ?_⟩
  · have : θ x = θ P + θ (PowerSeries.X ^ n * A) := by rw [h2]; simp [θ, mul_add]
    rw [C1803.V, C1803.V, this, θ_Xmul, h2]; ring
  · simp [θ_const, h3]; ring

lemma R.ext' {n x P p a p' a'} (h : R n x P p a) (h1 : p = p') (h2 : a = a') : R n x P p' a' := by
  subst h1 h2; exact h

lemma R.G (α : ℂ) {n x P a} (h : R n x P 1 a) (hn : n ≠ 0) :
    R n (G α x) (G α P) 0 (2 * n ^ 3 * a) := by
  have hX := R.const n PowerSeries.X 0 (by simp)
  have c := fun z : ℂ => R.const n (PowerSeries.C z) z (by simp)
  have d := h.sub hX
  have dd := d.mul d hn
  have v1 := h.V
  have v2 := v1.V
  have v3 := v2.V
  have vv := v1.mul v1 hn
  have hh := h.mul h hn
  have := ((((c (-2)).mul (v3.mul v1 hn) hn).add ((c 3).mul (v2.mul v2 hn) hn)).mul (hh.mul dd hn) hn).sub
    ((vv.mul vv hn).mul ((((c (1 - α ^ 2)).mul dd hn).add ((c (3 / 4)).mul hh hn)).add
      ((c (α ^ 2 - 3 / 4)).mul (h.mul d hn) hn)) hn)
  exact this.ext' (by ring) (by ring)

lemma G_const (α : ℂ) {P} (h : PowerSeries.constantCoeff P = 1) : PowerSeries.constantCoeff (G α P) = 0 :=
  (R.G α (R.const 1 P 1 h) one_ne_zero).1

lemma step (α : ℂ) (n : ℕ) (P : PowerSeries ℂ) (h : PowerSeries.constantCoeff P = 1)
    (hG : PowerSeries.X ^ (n + 1) ∣ G α P) :
    ∃ Q, PowerSeries.constantCoeff Q = 1 ∧ PowerSeries.X ^ (n + 1 + 1) ∣ G α Q ∧ PowerSeries.X ^ (n + 1) ∣ Q - P := by
  obtain ⟨B, hB⟩ := hG
  set a : ℂ := -PowerSeries.constantCoeff B / (2 * (n + 1) ^ 3) with ha
  have hR : R (n + 1) (P + PowerSeries.X ^ (n + 1) * PowerSeries.C a) P 1 a := ⟨h, _, rfl, by simp⟩
  obtain ⟨_, A, h2, h3⟩ := R.G α hR (by omega)
  refine ⟨P + PowerSeries.X ^ (n + 1) * PowerSeries.C a, by simp [h], ?_, ⟨PowerSeries.C a, by ring⟩⟩
  rw [h2, hB, pow_succ, ← mul_add]
  refine mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 ?_)
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [map_add, h3, ha]
  push_cast
  field_simp
  ring

lemma exists_G (α : ℂ) : ∃ U, PowerSeries.constantCoeff U = 1 ∧ G α U = 0 := by
  let S := fun n : ℕ => {P : PowerSeries ℂ // PowerSeries.constantCoeff P = 1 ∧ PowerSeries.X ^ (n + 1) ∣ G α P}
  let s0 : S 0 := ⟨1, by simp, by
    rw [zero_add, pow_one]; exact PowerSeries.X_dvd_iff.2 (G_const α (by simp))⟩
  let nx : ∀ n, S n → S (n + 1) := fun n P =>
    ⟨(step α n P.1 P.2.1 P.2.2).choose, (step α n P.1 P.2.1 P.2.2).choose_spec.1, (step α n P.1 P.2.1 P.2.2).choose_spec.2.1⟩
  have hnx : ∀ n P, PowerSeries.X ^ (n + 1) ∣ (nx n P).1 - P.1 := fun n P =>
    (step α n P.1 P.2.1 P.2.2).choose_spec.2.2
  let s : ∀ n, S n := fun n => Nat.rec s0 nx n
  have hs : ∀ n, PowerSeries.X ^ (n + 1) ∣ (s (n + 1)).1 - (s n).1 := fun n => hnx n (s n)
  have hs' : ∀ n k, PowerSeries.coeff n (s (n + k)).1 = PowerSeries.coeff n (s n).1 := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih =>
      have := PowerSeries.X_pow_dvd_iff.1 (hs (n + k)) n (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [← ih, ← this]; rfl
  let U : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff n (s n).1
  have hU : ∀ n, PowerSeries.X ^ (n + 1) ∣ U - (s n).1 := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hi)
    rw [map_sub, PowerSeries.coeff_mk, hs', sub_self]
  have hU1 : PowerSeries.constantCoeff U = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (s 0).2.1
  refine ⟨U, hU1, ?_⟩
  ext n
  obtain ⟨A, hA⟩ := hU n
  have hR : R (n + 1) U (s n).1 1 (PowerSeries.constantCoeff A) := ⟨(s n).2.1, A, by rw [← hA]; ring, rfl⟩
  obtain ⟨_, B, h2, _⟩ := R.G α hR (by omega)
  have : PowerSeries.X ^ (n + 1) ∣ G α U := by
    rw [h2]; exact dvd_add (s n).2.2 (dvd_mul_right _ _)
  simpa using PowerSeries.X_pow_dvd_iff.1 this n (by omega)

lemma unique_G (α : ℂ) {U W : PowerSeries ℂ} (hU : PowerSeries.constantCoeff U = 1) (hW : PowerSeries.constantCoeff W = 1)
    (h1 : G α U = 0) (h2 : G α W = 0) : U = W := by
  have key : ∀ n, PowerSeries.X ^ (n + 1) ∣ U - W := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, hU, hW, sub_self]
    | succ n ih =>
      obtain ⟨A, hA⟩ := ih
      have hR : R (n + 1) U W 1 (PowerSeries.constantCoeff A) := ⟨hW, A, by rw [← hA]; ring, rfl⟩
      obtain ⟨_, B, h3, h4⟩ := R.G α hR (by omega)
      rw [h1, h2, zero_add] at h3
      have hB : B = 0 := by
        rcases mul_eq_zero.1 h3.symm with h | h
        · exact absurd h (pow_ne_zero _ PowerSeries.X_ne_zero)
        · exact h
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [hB, map_zero] at h4
      have hA0 : PowerSeries.constantCoeff A = 0 := by
        push_cast at h4
        simpa [this] using h4.symm
      rw [hA, pow_succ]
      exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 hA0)
  ext n
  have := PowerSeries.X_pow_dvd_iff.1 (key n) n (by omega)
  rwa [map_sub, sub_eq_zero] at this

lemma ne_of_const {U : PowerSeries ℂ} {c : ℂ} (h : PowerSeries.constantCoeff U = c) (hc : c ≠ 0) : ι U ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ ι_inj]
  rintro rfl
  exact hc (by simpa using h.symm)

lemma V_const {U : PowerSeries ℂ} {c : ℂ} (h : PowerSeries.constantCoeff U = c) :
    PowerSeries.constantCoeff (V U) = -c := by rw [V, map_sub, θ_const, h]; ring

lemma TU_sub (U : PowerSeries ℂ) : T * ι U - 1 = T * ι (U - PowerSeries.X) := by
  rw [map_sub, mul_sub, T_mul]

lemma T_coeff (U : PowerSeries ℂ) (n : ℤ) : (T * ι U).coeff n = (ι U).coeff (n + 1) := by
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ι U) (a := n + 1) (b := -1)
  rw [one_mul] at this
  rw [← this]; unfold T; congr 1; ring

lemma ι_C (z : ℂ) : ι (PowerSeries.C z) = HahnSeries.C z := HahnSeries.ofPowerSeries_C z

lemma haupt_iff (m : ℕ) (hm : 3 ≤ m) (U : PowerSeries ℂ) (h : PowerSeries.constantCoeff U = 1) :
    IsHauptmodul m (T * ι U) ↔ G (1 / m) U = 0 := by
  have hmL : (m : ℂ⸨X⸩) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hU := ne_of_const h one_ne_zero
  have hU' : ι (U - PowerSeries.X) ≠ 0 := ne_of_const (c := 1) (by simp [h]) one_ne_zero
  have hT := T_ne
  have e1 : (T * ι U).coeff (-1) = 1 := by
    rw [T_coeff]; simpa [h] using ι_coeff U 0
  have e2 : ∀ n < -1, (T * ι U).coeff n = 0 := fun n hn => by rw [T_coeff]; exact ι_neg _ _ (by omega)
  have c1 : ι (PowerSeries.C (-2)) = -2 := by
    rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, map_intCast, map_intCast]; norm_num
  have c2 : ι (PowerSeries.C 3) = 3 := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, map_natCast, map_natCast]; norm_num
  have c0 : ((ι.comp PowerSeries.C) (1 / m : ℂ)) = 1 / (m : ℂ⸨X⸩) := by
    rw [map_div₀, map_one, map_natCast]
  have c3 : ((ι.comp PowerSeries.C) (3 / 4 : ℂ)) = 3 / 4 := by
    rw [map_div₀, map_ofNat, map_ofNat]
  have c4 : ι (PowerSeries.C (1 - (1 / m : ℂ) ^ 2)) = 1 - 1 / (m : ℂ⸨X⸩) ^ 2 := by
    change (ι.comp PowerSeries.C) _ = _
    rw [map_sub, map_one, map_pow, c0]; ring
  have c5 : ι (PowerSeries.C ((1 / m : ℂ) ^ 2 - 3 / 4)) = 1 / (m : ℂ⸨X⸩) ^ 2 - 3 / 4 := by
    change (ι.comp PowerSeries.C) _ = _
    rw [map_sub, map_pow, c0, c3]; ring
  rw [← map_eq_zero_iff _ ι_inj]
  unfold IsHauptmodul
  simp only [e1, D_eq, D_TU, TU_sub, true_and]
  rw [and_iff_right e2]
  have : ι (G (1 / m) U) = ((-2 * (T * ι (V (V (V U)))) * (T * ι (V U)) + 3 * (T * ι (V (V U))) ^ 2) -
      (T * ι (V U)) ^ 4 * ((1 - 1 / (m : ℂ⸨X⸩) ^ 2) / (T * ι U) ^ 2 + (3 / 4) / (T * ι (U - PowerSeries.X)) ^ 2
        + (1 / (m : ℂ⸨X⸩) ^ 2 - 3 / 4) / ((T * ι U) * (T * ι (U - PowerSeries.X))))) *
        ((ι U) ^ 2 * (ι (U - PowerSeries.X)) ^ 2 / T ^ 2) := by
    change _ = _ at c3
    simp only [RingHom.comp_apply] at c3
    unfold G
    simp only [map_mul, map_add, map_sub ι (_ * _), c1, c2, c3, c4, c5]
    generalize ι (V (V (V U))) = A3
    generalize ι (V (V U)) = A2
    generalize ι (V U) = A1
    generalize ι (U - PowerSeries.X) = B at *
    generalize ι U = B0 at *
    generalize T = t at *
    field_simp
  rw [this, mul_eq_zero, or_iff_left (div_ne_zero (mul_ne_zero (pow_ne_zero _ hU) (pow_ne_zero _ hU')) (pow_ne_zero _ hT)),
    sub_eq_zero]

lemma shape_J (m : ℕ) (J : ℂ⸨X⸩) (hJ : IsHauptmodul m J) :
    ∃ U, PowerSeries.constantCoeff U = 1 ∧ J = T * ι U := by
  refine ⟨PowerSeries.mk fun n => J.coeff (n - 1), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simpa using hJ.1
  · ext n
    rw [T_coeff]
    rcases lt_or_ge n (-1) with h | h
    · rw [ι_neg _ _ (by omega), hJ.2.1 n h]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n + 1)
      rw [hk, ι_coeff, PowerSeries.coeff_mk]; congr 1; omega

lemma ι_inv (U : PowerSeries ℂ) (h : PowerSeries.constantCoeff U ≠ 0) : (ι U)⁻¹ = ι U⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, PowerSeries.mul_inv_cancel _ h, map_one]

lemma u_series (m : ℕ) (U : PowerSeries ℂ) (h : PowerSeries.constantCoeff U = 1) :
    ∃ W, u m (T * ι U) = ι W ∧ PowerSeries.constantCoeff W = 1 / 2 - 1 / m := by
  have h1 := V_const h
  have h2 := V_const h1
  have h3 : PowerSeries.constantCoeff (U - PowerSeries.X) = 1 := by simp [h]
  have c0 : ι (PowerSeries.C (1 - 1 / m : ℂ)) = 1 - 1 / (m : ℂ⸨X⸩) := by
    change (ι.comp PowerSeries.C) _ = _
    rw [map_sub, map_div₀, map_one, map_natCast]
  have c1 : ι (PowerSeries.C (1 / 2 : ℂ)) = 1 / 2 := by
    change (ι.comp PowerSeries.C) _ = _
    rw [map_div₀, map_one, map_ofNat]
  refine ⟨V (V U) * (V U)⁻¹ - PowerSeries.C (1 - 1 / m : ℂ) * (V U * U⁻¹)
    - PowerSeries.C (1 / 2 : ℂ) * (V U * (U - PowerSeries.X)⁻¹), ?_, ?_⟩
  · unfold u
    rw [TU_sub, D_TU, D_TU, mul_div_mul_left _ _ T_ne, mul_div_mul_left _ _ T_ne, mul_div_mul_left _ _ T_ne]
    simp only [map_sub ι (_ - _), map_sub ι (_ * _), map_mul, c0, c1]
    rw [← ι_inv _ (by rw [h1]; simp), ← ι_inv _ (by rw [h]; simp), ← ι_inv _ (by rw [h3]; simp)]
    simp only [div_eq_mul_inv]
  · simp only [map_sub, map_mul, PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_C, h1, h2, h,
      PowerSeries.constantCoeff_X]
    ring

lemma quasi_eq (m : ℕ) (hm : 3 ≤ m) (U : PowerSeries ℂ) (h : PowerSeries.constantCoeff U = 1)
    (hne : T * ι U - 1 ≠ 0) :
    quasiForm m (T * ι U) = (1 / 2 - 1 / (m : ℂ⸨X⸩))⁻¹ * u m (T * ι U) ∧
    (quasiForm m (T * ι U)).coeff 0 = 1 ∧ ∀ n < 0, (quasiForm m (T * ι U)).coeff n = 0 := by
  obtain ⟨W, hW, hW0⟩ := u_series m U h
  have hU := ne_of_const h one_ne_zero
  have hD : D (T * ι U) ≠ 0 := by
    rw [D_TU]; exact mul_ne_zero T_ne (ne_of_const (V_const h) (by simp))
  have hL := logDisc_eq (mul_ne_zero T_ne hU) hne hD m hm
  have hl : (Nat.lcm 2 m : ℂ) ≠ 0 := by
    have : Nat.lcm 2 m ≠ 0 := Nat.lcm_ne_zero two_ne_zero (by omega)
    exact_mod_cast this
  have hlL : (Nat.lcm 2 m : ℂ⸨X⸩) ≠ 0 := by
    have : Nat.lcm 2 m ≠ 0 := Nat.lcm_ne_zero two_ne_zero (by omega)
    exact_mod_cast this
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hs : (1 / 2 - 1 / m : ℂ) ≠ 0 := by
    have : (m : ℂ) - 2 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (by omega : m ≠ 2)
    have h2 : (1 / 2 - 1 / m : ℂ) = (m - 2) / (2 * m) := by field_simp
    rw [h2]; exact div_ne_zero this (mul_ne_zero two_ne_zero hmC)
  have hL' : logDisc m (T * ι U) = ι ((Nat.lcm 2 m : PowerSeries ℂ) * W) := by
    rw [hL, hW, map_mul, map_natCast]
  have hc0 : (logDisc m (T * ι U)).coeff 0 = (Nat.lcm 2 m : ℂ) * (1 / 2 - 1 / m) := by
    rw [hL']
    have := ι_coeff ((Nat.lcm 2 m : PowerSeries ℂ) * W) 0
    rw [Nat.cast_zero] at this
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hW0, map_natCast]
  have hq : quasiForm m (T * ι U) = (1 / 2 - 1 / (m : ℂ⸨X⸩))⁻¹ * u m (T * ι U) := by
    unfold quasiForm
    rw [hc0, hL, map_inv₀, map_mul, map_sub, map_div₀, map_div₀, map_one, map_natCast, map_natCast, map_ofNat]
    rw [mul_inv]
    field_simp
  refine ⟨hq, ?_, ?_⟩
  · unfold quasiForm
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hc0, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero hl hs)]
  · intro n hn
    unfold quasiForm
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hL', ι_neg _ _ hn, smul_zero]

lemma negpow_odd {A : Type*} [CommRing A] (j : ℕ) : (-1 : A) ^ (2 * j + 1) = -1 := by
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

lemma negpow_even {A : Type*} [CommRing A] (j : ℕ) : (-1 : A) ^ (2 * j) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

lemma conj1 (m : ℕ) (hm : 3 ≤ m) {J : ℂ⸨X⸩} (h0 : J ≠ 0) (h1 : J - 1 ≠ 0) (h2 : D J ≠ 0)
    (hJ : IsHauptmodul m J) (hq : quasiForm m J = (1 / 2 - 1 / (m : ℂ⸨X⸩))⁻¹ * u m J) :
    qDeriv (quasiForm m J) =
        1 / 4 * (((m : ℂ⸨X⸩) - 2) / m) * (quasiForm m J ^ 2 - autForm m J 2) := by
  have hmL : (m : ℂ⸨X⸩) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hm2 : (m : ℂ⸨X⸩) - 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : m ≠ 2)
  have hs : (1 / 2 - 1 / (m : ℂ⸨X⸩)) = (m - 2) / (2 * m) := by field_simp
  have hf : autForm m J 2 = D J ^ 2 / (J * (J - 1)) := by
    have c1 : ⌈((2 : ℕ) : ℚ) / m⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      have : (3 : ℚ) ≤ m := by exact_mod_cast hm
      constructor
      · push_cast; rw [sub_self]; positivity
      · push_cast; rw [div_le_one (by linarith)]; linarith
    have c2 : ⌈((2 : ℕ) : ℚ) / 2⌉ = 1 := by norm_num
    unfold autForm
    rw [c1, c2, D_eq]
    norm_num [zpow_neg]
    field_simp
  have hD : D ((1 / 2 - 1 / (m : ℂ⸨X⸩))⁻¹) = 0 := by
    have h : ((1 / 2 - 1 / (m : ℂ⸨X⸩))⁻¹) = HahnSeries.C ((1 / 2 - 1 / (m : ℂ))⁻¹) := by
      rw [map_inv₀, map_sub, map_div₀, map_div₀, map_one, map_natCast, map_ofNat]
    rw [h]
    generalize (1 / 2 - 1 / (m : ℂ))⁻¹ = z
    ext n
    change (n : ℂ) * (HahnSeries.C _ : ℂ⸨X⸩).coeff n = _
    by_cases hn : n = 0
    · subst hn; simp
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn, mul_zero]; rfl
  rw [hq, D_eq, D_leib, hD, D_u h0 h1 h2 m hm hJ, hf, hs]
  generalize u m J = w
  field_simp
  ring

lemma conj2 (m : ℕ) (hm : 3 ≤ m) {J : ℂ⸨X⸩} (h0 : J ≠ 0) (h1 : J - 1 ≠ 0) (h2 : D J ≠ 0)
    (hq : quasiForm m J = (1 / 2 - 1 / (m : ℂ⸨X⸩))⁻¹ * u m J) (k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) :
    qDeriv (autForm m J k) =
          (k : ℂ⸨X⸩) / 2 * (((m : ℂ⸨X⸩) - 2) / m) * (quasiForm m J * autForm m J k)
          + ((⌈((k : ℚ) + 2) / 2⌉ - ⌈((k : ℚ) + 1) / 2⌉ : ℤ) : ℂ⸨X⸩)
              * ((2 * (k : ℂ⸨X⸩) - 3 * m) / (2 * m)) * (autForm m J (k + 1) * J ^ ell m k)
          + (-1) ^ (k + 1) * (((m : ℂ⸨X⸩) - k) / m) * autForm m J (k + 1) := by
  have hmL : (m : ℂ⸨X⸩) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hm2 : (m : ℂ⸨X⸩) - 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : m ≠ 2)
  have hs : (1 / 2 - 1 / (m : ℂ⸨X⸩)) = (m - 2) / (2 * m) := by field_simp
  have hmQ : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hkQ : (k : ℚ) ≤ m := by exact_mod_cast hkm
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨hf0, hf⟩ := ld_form h0 h1 h2 m k
  have hDf : D (autForm m J k) = ld (autForm m J k) * autForm m J k := by
    unfold ld; rw [div_mul_cancel₀ _ hf0]
  have c1 : ⌈(k : ℚ) / m⌉ = 1 := by
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast; rw [sub_self]; positivity
    · push_cast; rw [div_le_one hmQ]; exact hkQ
  rw [D_eq, hDf, hf, hq, hs, c1]
  -- the quotient of two consecutive forms
  have hstep : ∀ a b : ℤ, ⌈((k + 1 : ℕ) : ℚ) / m⌉ = 1 + a → ⌈((k + 1 : ℕ) : ℚ) / 2⌉ = ⌈(k : ℚ) / 2⌉ + b →
      autForm m J (k + 1) = autForm m J k * (-(D J) * (J ^ a / J) * ((J - 1) ^ b / (J - 1))) := by
    intro a b ha hb
    unfold autForm
    rw [ha, hb, c1, D_eq, show (1 + a - ((k + 1 : ℕ) : ℤ)) = (1 - (k : ℤ)) + a - 1 by push_cast; ring,
      show (⌈(k : ℚ) / 2⌉ + b - ((k + 1 : ℕ) : ℤ)) = (⌈(k : ℚ) / 2⌉ - (k : ℤ)) + b - 1 by push_cast; ring,
      zpow_sub₀ h0, zpow_add₀ h0, zpow_sub₀ h1, zpow_add₀ h1, zpow_one, zpow_one, pow_succ, pow_succ]
    ring
  have hceil : ∀ j : ℕ, ⌈((2 * j : ℕ) : ℚ) / 2⌉ = j ∧ ⌈((2 * j + 1 : ℕ) : ℚ) / 2⌉ = j + 1 := by
    intro j
    constructor
    · rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    · rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  have hA : ⌈((k + 1 : ℕ) : ℚ) / m⌉ = 1 + (if k = m then 1 else 0) := by
    rw [Int.ceil_eq_iff]
    split_ifs with h
    · subst h
      push_cast
      have h3 : (3 : ℚ) ≤ k := by exact_mod_cast hm
      rw [lt_div_iff₀ hmQ, div_le_iff₀ hmQ]
      constructor <;> linarith
    · have : (k : ℚ) + 1 ≤ m := by exact_mod_cast (by omega : k + 1 ≤ m)
      push_cast
      rw [lt_div_iff₀ hmQ, div_le_iff₀ hmQ]
      constructor <;> linarith
  have e1 : ((k : ℚ) + 2) / 2 = ((k + 2 : ℕ) : ℚ) / 2 := by push_cast; ring
  have e2 : ((k : ℚ) + 1) / 2 = ((k + 1 : ℕ) : ℚ) / 2 := by push_cast; ring
  rw [e1, e2]
  generalize hF : autForm m J k = F at *
  rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
  · have hB : ⌈((k + 1 : ℕ) : ℚ) / 2⌉ = ⌈(k : ℚ) / 2⌉ + 1 := by
      rw [hj, (hceil j).1, (hceil j).2]
    have hC : ⌈((k + 2 : ℕ) : ℚ) / 2⌉ = j + 1 := by
      rw [hj, show 2 * j + 2 = 2 * (j + 1) by ring, (hceil (j + 1)).1]; push_cast; rfl
    have hB' : ⌈(k : ℚ) / 2⌉ = j := by rw [hj, (hceil j).1]
    rw [hstep _ _ hA hB, hC, hB, hB']
    have hp : (-1 : ℂ⸨X⸩) ^ (k + 1) = -1 := by rw [hj]; exact negpow_odd j
    have hjL : (k : ℂ⸨X⸩) = 2 * j := by rw [hj]; push_cast; ring
    rw [hp]
    by_cases h : k = m
    · rw [← h] at hmL hm2 ⊢
      rw [if_pos rfl]
      unfold u
      push_cast
      rw [hjL] at hmL hm2 ⊢
      have : (j : ℂ⸨X⸩) ≠ 0 := right_ne_zero_of_mul hmL
      have hj1 : (j : ℂ⸨X⸩) - 1 ≠ 0 := fun h' => hm2 (by linear_combination 2 * h')
      rw [show (2 * (j : ℂ⸨X⸩) - 2) = 2 * (j - 1) by ring]
      field_simp
      ring
    · rw [if_neg h]
      unfold u
      push_cast
      rw [hjL]
      field_simp
      ring
  · have hB : ⌈((k + 1 : ℕ) : ℚ) / 2⌉ = ⌈(k : ℚ) / 2⌉ + 0 := by
      rw [hj, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, (hceil j).2, (hceil (j + 1)).1]; push_cast; ring
    have hC : ⌈((k + 2 : ℕ) : ℚ) / 2⌉ = j + 2 := by
      rw [hj, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, (hceil (j + 1)).2]; push_cast; ring
    have hB' : ⌈(k : ℚ) / 2⌉ = j + 1 := by rw [hj, (hceil j).2]
    rw [hstep _ _ hA hB, hC, hB, hB']
    have hp : (-1 : ℂ⸨X⸩) ^ (k + 1) = 1 := by
      rw [hj, show 2 * j + 1 + 1 = 2 * (j + 1) by ring]; exact negpow_even (j + 1)
    have hjL : (k : ℂ⸨X⸩) = 2 * j + 1 := by rw [hj]; push_cast; ring
    rw [hp]
    by_cases h : k = m
    · have hl : ell m k = 0 := by
        unfold ell; rw [if_pos ⟨h, h ▸ ⟨j, hj⟩⟩]
      rw [hl]
      rw [← h] at hmL hm2 ⊢
      rw [if_pos rfl]
      unfold u
      push_cast
      rw [hjL] at hmL hm2 ⊢
      field_simp
      ring
    · have hl : ell m k = 1 := by
        unfold ell; rw [if_neg (fun h' => h h'.1)]
      rw [hl, if_neg h]
      unfold u
      push_cast
      rw [hjL]
      field_simp
      ring

end C1803

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224_c2.main := by
  intro m hm
  constructor
  · obtain ⟨U, h1, h2⟩ := C1803.exists_G (1 / m)
    refine ⟨C1803.T * C1803.ι U, (C1803.haupt_iff m hm U h1).2 h2, fun J hJ => ?_⟩
    obtain ⟨W, hW, rfl⟩ := C1803.shape_J m J hJ
    rw [C1803.unique_G _ hW h1 ((C1803.haupt_iff m hm W hW).1 hJ) h2]
  · intro J hJ
    obtain ⟨U, hU, rfl⟩ := C1803.shape_J m J hJ
    have h0 := mul_ne_zero C1803.T_ne (C1803.ne_of_const hU one_ne_zero)
    have h1 : C1803.T * C1803.ι U - 1 ≠ 0 := by
      rw [C1803.TU_sub]
      exact mul_ne_zero C1803.T_ne (C1803.ne_of_const (c := 1) (by simp [hU]) one_ne_zero)
    have h2 : C1803.D (C1803.T * C1803.ι U) ≠ 0 := by
      rw [C1803.D_TU]
      exact mul_ne_zero C1803.T_ne (C1803.ne_of_const (C1803.V_const hU) (by simp))
    obtain ⟨hq, hn⟩ := C1803.quasi_eq m hm U hU h1
    exact ⟨hn, C1803.conj1 m hm h0 h1 h2 hJ hq,
      fun k hk hkm => C1803.conj2 m hm h0 h1 h2 hq k hk hkm⟩
