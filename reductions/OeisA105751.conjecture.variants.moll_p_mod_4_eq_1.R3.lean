import FormalConjectures.OEIS.«105751»

/-! A Pascal column criterion for the valuation of the imaginary part. -/

-- Reduction OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R3 of Imaginary part of $\prod_{k=0}^n (1 + k \cdot i)$, $i = \sqrt{-1}$ — moll p mod 4 eq 1
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R3

open Filter Topology Finset

/- At precision k it is enough to know the root to k + floor(log_p n) digits.
   The first log_p(n^2+1) digits cover all possible carries. The remaining
   question concerns agreement past the first nonzero digit. -/

/-- No long coincidence of two units in the same Pascal column. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop,
    let k := Nat.log p (n^2 + 1) + 1 + n / d
    let m := k + Nat.log p n
    ∀ r : ℕ, n < r → r < p^m → p^m ∣ r^2 + 1 →
      ¬ p ∣ (r+n).choose n →
      (r-1).choose n ≡ (r+n).choose n [MOD p] →
      ¬ (r-1).choose n ≡ (r+n).choose n [MOD p^k]

/-- The positive carry case, restricted to equal carry counts and
    agreement of the first nonzero base p digit. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop,
    let k := Nat.log p (n^2 + 1) + 1 + n / d
    let m := k + Nat.log p n
    ∀ r : ℕ, n < r → r < p^m → p^m ∣ r^2 + 1 →
      ∀ v : ℕ, 0 < v → v ≤ Nat.log p (n^2 + 1) →
      padicValNat p ((r-1).choose n) = v → padicValNat p ((r+n).choose n) = v →
      (r-1).choose n ≡ (r+n).choose n [MOD p^(v+1)] →
      ¬ (r-1).choose n ≡ (r+n).choose n [MOD p^k]

/-- Vandermonde shortens the required lift, even when n! is a nonunit. -/
lemma choose_period {p k n x y : ℕ} (hp : p.Prime) (hxy : x ≤ y)
    (h : x ≡ y [MOD p^(k + Nat.log p n)]) :
    x.choose n ≡ y.choose n [MOD p^k] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hxy).mp h
  let z := p^(k + Nat.log p n) * t
  have hy : y = x + z := by dsimp [z]; omega
  rw [hy, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.choose_zero_right, mul_one]
  conv_lhs => rw [← zero_add (x.choose n)]
  apply Nat.ModEq.add_right
  symm
  apply Nat.modEq_zero_iff_dvd.mpr
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_right
  have hi' := mem_range.mp hi
  have hdiv : p^(k + Nat.log p n) ∣ z := dvd_mul_right _ _
  generalize he : n - i = j
  have hj : 0 < j := by omega
  have hjn : j ≤ n := by omega
  by_cases hz : z.choose j = 0
  · rw [hz]; exact dvd_zero _
  have hz0 : z ≠ 0 := by
    intro heq
    exact hz (Nat.choose_eq_zero_of_lt (by omega))
  have hm : p^(k + Nat.log p n) ∣ z.choose j * j := by
    have hmul := Nat.add_one_mul_choose_eq (z-1) (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z), Nat.sub_add_cancel hj] at hmul
    rw [← hmul]
    exact dvd_mul_of_dvd_left hdiv _
  rw [padicValNat_dvd_iff_le (mul_ne_zero hz hj.ne'), padicValNat.mul hz hj.ne'] at hm
  have hlog := (padicValNat_le_nat_log (p := p) j).trans (Nat.log_mono_right hjn)
  exact (padicValNat_dvd_iff_le hz).mpr (by omega)

/-- A carry at position i forces a number at most n whose square is
    congruent to -1 modulo p^i. -/
lemma carry_bound {p m n r : ℕ} (hp : p.Prime) (hr : r < p^m)
    (hn : n < p^m) (hroot : p^m ∣ r^2 + 1) (hn0 : 0 < n) :
    padicValNat p ((r+n).choose n) ≤ Nat.log p (n^2+1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt : Nat.log p (r+n) < m+1 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^m) hp.two_le
    omega
  rw [padicValNat_choose' hlt]
  let L := Nat.log p (n^2+1)
  have hc : (Ico 1 (L+1)).card = L := by simp
  change _ ≤ L
  rw [← hc]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hsum⟩ := mem_filter.mp hi
  obtain ⟨hi1, him⟩ := mem_Ico.mp hi
  refine mem_Ico.mpr ⟨hi1, Nat.lt_succ_of_le ?_⟩
  let j := p^i - r % p^i
  have hmod := Nat.mod_lt r (pow_pos hp.pos i)
  have hj : j ≤ n := by
    have := Nat.mod_le n (p^i)
    dsimp [j]
    omega
  have hcon : j ^ 2 ≡ r ^ 2 [MOD p^i] := by
    apply (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (j*r)))
    rw [sq, sq, ← mul_add, mul_comm j r, ← mul_add, add_comm r j]
    have hzero : j + r ≡ 0 [MOD p^i] := by
      have hh := (Nat.mod_modEq r (p^i)).symm.add_left j
      rw [show j + r % p^i = p^i from Nat.sub_add_cancel hmod.le] at hh
      exact hh.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    simpa using (hzero.mul_left j).trans (by simpa using (hzero.mul_left r).symm)
  have hdiv : p^i ∣ j^2 + 1 := (hcon.add_right 1).dvd_iff dvd_rfl |>.mpr
    ((pow_dvd_pow p (by omega : i ≤ m)).trans hroot)
  exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by positivity) hdiv).trans
    (by gcongr))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R2.lean (via LTS Wiki)
lemma prod_complex_eq_gaussianInt (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), ((1 : ℂ) + (k : ℂ) * Complex.I) =
      ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).re : ℂ) +
      ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im : ℂ) * Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ (n := n + 1), Finset.prod_range_succ (n := n + 1), ih]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im : ℂ) *
      ((n : ℂ) + 1) * hI2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R2.lean (via LTS Wiki)
lemma a_eq_gaussianInt_im (n : ℕ) :
    OeisA105751.a n = (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im := by
  unfold OeisA105751.a
  dsimp only
  rw [prod_complex_eq_gaussianInt]
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  exact Int.floor_intCast _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R2.lean (via LTS Wiki)
lemma gaussianInt_split_mod (n p M : ℕ) (r : ℤ)
    (hr : ((p ^ M : ℕ) : ℤ) ∣ r ^ 2 + 1) :
    ((p ^ M : ℕ) : ℤ) ∣
      ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).re +
        r * (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im) -
      ∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r) ∧
    ((p ^ M : ℕ) : ℤ) ∣
      ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).re -
        r * (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im) -
      ∏ k ∈ Finset.range (n + 1), (1 - (k : ℤ) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    set z := ∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
    set Pp := ∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)
    set Pm := ∏ k ∈ Finset.range (n + 1), (1 - (k : ℤ) * r)
    rw [Finset.prod_range_succ (n := n + 1), Finset.prod_range_succ (n := n + 1),
      Finset.prod_range_succ (n := n + 1)]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor
    · have hid :
          (z.re * 1 + -1 * z.im * ↑(n + 1) + r * (z.re * ↑(n + 1) + z.im * 1)) -
            Pp * (1 + ↑(n + 1) * r) =
          (1 + ↑(n + 1) * r) * (z.re + r * z.im - Pp) - ↑(n + 1) * z.im * (r ^ 2 + 1) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right ih1 _) (dvd_mul_of_dvd_right hr _)
    · have hid :
          (z.re * 1 + -1 * z.im * ↑(n + 1) - r * (z.re * ↑(n + 1) + z.im * 1)) -
            Pm * (1 - ↑(n + 1) * r) =
          (1 - ↑(n + 1) * r) * (z.re - r * z.im - Pm) - ↑(n + 1) * z.im * (r ^ 2 + 1) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right ih2 _) (dvd_mul_of_dvd_right hr _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R2.lean (via LTS Wiki)
lemma two_mul_r_mul_a_sub_split_dvd (n p M : ℕ) (r : ℤ)
    (hr : ((p ^ M : ℕ) : ℤ) ∣ r ^ 2 + 1) :
    ((p ^ M : ℕ) : ℤ) ∣
      2 * r * OeisA105751.a n -
        ((∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)) -
         (∏ k ∈ Finset.range (n + 1), (1 - (k : ℤ) * r))) := by
  rw [a_eq_gaussianInt_im]
  obtain ⟨h1, h2⟩ := gaussianInt_split_mod n p M r hr
  have hid :
      2 * r * (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im -
        ((∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)) -
         (∏ k ∈ Finset.range (n + 1), (1 - (k : ℤ) * r))) =
      (((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).re +
          r * (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im) -
        ∏ k ∈ Finset.range (n + 1), (1 + (k : ℤ) * r)) -
      (((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).re -
          r * (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im) -
        ∏ k ∈ Finset.range (n + 1), (1 - (k : ℤ) * r)) := by ring
  rw [hid]
  exact dvd_sub h1 h2


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R2.lean (via LTS Wiki)
lemma exists_sq_add_one_dvd_prime_pow (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) (M : ℕ) :
    ∃ r : ℤ, ((p ^ M : ℕ) : ℤ) ∣ r ^ 2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    by_cases hM : M = 0
    · subst hM
      obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
      refine ⟨(u.val : ℤ), ?_⟩
      rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      linear_combination -hu
    · obtain ⟨r, hr⟩ := ih
      obtain ⟨q, hq⟩ := hr
      have hp_dvd_r2 : (p : ℤ) ∣ r ^ 2 + 1 :=
        (dvd_pow_self (p : ℤ) hM).trans (by exact_mod_cast (⟨q, hq⟩ : ((p ^ M : ℕ) : ℤ) ∣ r ^ 2 + 1))
      have h2r_ne0 : ((2 * r : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpz.dvd_or_dvd h0 with h2 | hpr
        · have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2)
          have := hp.two_le
          omega
        · have hp1 : (p : ℤ) ∣ 1 := by
            have : (1 : ℤ) = (r ^ 2 + 1) - r * r := by ring
            rw [this]
            exact dvd_sub hp_dvd_r2 (dvd_mul_of_dvd_left hpr _)
          exact hpz.not_isUnit (isUnit_of_dvd_one hp1)
      set tz : ZMod p := -((q : ZMod p) * ((2 * r : ℤ) : ZMod p)⁻¹)
      set t : ℤ := (tz.val : ℤ)
      have ht_mod : (p : ℤ) ∣ q + 2 * r * t := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have ht_eq : (t : ZMod p) = tz := by simp [t]
        rw [ht_eq]
        have : ((2 : ZMod p) * (r : ZMod p)) * ((2 * r : ℤ) : ZMod p)⁻¹ = 1 := by
          push_cast at h2r_ne0 ⊢
          exact mul_inv_cancel₀ h2r_ne0
        simp only [tz]
        linear_combination (q : ZMod p) * (-this)
      obtain ⟨c, hc⟩ := ht_mod
      refine ⟨r + t * ((p ^ M : ℕ) : ℤ), ?_⟩
      refine ⟨c + t ^ 2 * ((p ^ (M - 1) : ℕ) : ℤ), ?_⟩
      have hpow1 : ((p ^ (M + 1) : ℕ) : ℤ) = ((p ^ M : ℕ) : ℤ) * (p : ℤ) := by
        push_cast; rw [pow_succ]
      have hpow2 : ((p ^ M : ℕ) : ℤ) = (p : ℤ) * ((p ^ (M - 1) : ℕ) : ℤ) := by
        have hM1 : M = (M - 1) + 1 := by omega
        conv_lhs => rw [hM1, pow_succ']
        push_cast; rfl
      have hpow_sq : ((p ^ M : ℕ) : ℤ) ^ 2 = ((p ^ M : ℕ) : ℤ) * (p : ℤ) * ((p ^ (M - 1) : ℕ) : ℤ) := by
        rw [sq]; conv_lhs => rhs; rw [hpow2]
        ring
      calc (r + t * ((p ^ M : ℕ) : ℤ)) ^ 2 + 1
          = (r ^ 2 + 1) + 2 * r * t * ((p ^ M : ℕ) : ℤ) + t ^ 2 * ((p ^ M : ℕ) : ℤ) ^ 2 := by ring
        _ = ((p ^ M : ℕ) : ℤ) * (q + 2 * r * t) + t ^ 2 * ((p ^ M : ℕ) : ℤ) ^ 2 := by rw [hq]; ring
        _ = ((p ^ M : ℕ) : ℤ) * ((p : ℤ) * c) +
            t ^ 2 * (((p ^ M : ℕ) : ℤ) * (p : ℤ) * ((p ^ (M - 1) : ℕ) : ℤ)) := by
            rw [hc, hpow_sq]
        _ = ((p ^ (M + 1) : ℕ) : ℤ) * (c + t ^ 2 * ((p ^ (M - 1) : ℕ) : ℤ)) := by rw [hpow1]; ring

lemma pascal_transfer {p M n r : ℕ} (h : p^M ∣ r^2+1) (hr : n < r) :
    2*(r:ℤ)*OeisA105751.a n ≡ (-(r:ℤ))^n*n.factorial*
      (((r-1).choose n:ℤ)-(r+n).choose n) [ZMOD (p:ℤ)^M] := by
  have hh : ((p^M : ℕ) : ℤ) ∣ (r:ℤ)^2 + 1 := by exact_mod_cast h
  have hh' : (p:ℤ)^M ∣ (r:ℤ)^2 + 1 := by exact_mod_cast h
  have hs := (Int.modEq_iff_dvd.mpr (two_mul_r_mul_a_sub_split_dvd n p M r hh)).symm
  rw [Nat.cast_pow] at hs
  have hp :
      (∏ k ∈ range (n+1), (1 + (k:ℤ)*r)) ≡
      (-(r:ℤ))^n * ((r-1).descFactorial n : ℤ) [ZMOD (p:ℤ)^M] := by
    clear hs
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, Nat.descFactorial_succ, pow_succ]
      push_cast [Nat.cast_sub (show n ≤ r-1 by omega), Nat.cast_sub (show 1 ≤ r by omega)]
      have hc : 1 + ((n:ℤ)+1)*r ≡ (-(r:ℤ)) * (r-1-n) [ZMOD (p:ℤ)^M] := by
        symm
        apply Int.modEq_iff_dvd.mpr
        convert hh' using 1
        ring
      convert (ih (by omega)).mul hc using 1
      ring
  have hm :
      (∏ k ∈ range (n+1), (1 - (k:ℤ)*r)) ≡
      (-(r:ℤ))^n * ((r+1).ascFactorial n : ℤ) [ZMOD (p:ℤ)^M] := by
    clear hs hp
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, Nat.ascFactorial_succ, pow_succ]
      push_cast
      have hc : 1 - ((n:ℤ)+1)*r ≡ (-(r:ℤ)) * (r+1+n) [ZMOD (p:ℤ)^M] := by
        symm
        apply Int.modEq_iff_dvd.mpr
        convert hh' using 1
        ring
      convert (ih (by omega)).mul hc using 1
      ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hp
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hm
  convert hs.trans (hp.sub hm) using 1
  ring

lemma no_collision (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    {d : ℕ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      let k := Nat.log p (n^2 + 1) + 1 + n / d
      let m := k + Nat.log p n
      ∀ R : ℕ, p^m ∣ R^2 + 1 → n < R ∧
        ¬ (R-1).choose n ≡ (R+n).choose n [MOD p^k] := by
  have : Fact p.Prime := ⟨hp⟩
  filter_upwards [h1 p hp h4 d hd, h2 p hp h4 d hd, eventually_gt_atTop 0] with n hu hc hn
  intro k m R hR
  let r := R % p^m
  have hrR : r ≡ R [MOD p^m] := Nat.mod_modEq _ _
  have hr : r < p^m := Nat.mod_lt _ (pow_pos hp.pos _)
  have hroot := (((hrR.pow 2).add_right 1).dvd_iff dvd_rfl).mpr hR
  have hbig : n^2 + 1 < p^m := by
    apply (Nat.log_lt_iff_lt_pow hp.one_lt (by positivity)).mp
    dsimp [m,k]
    exact Nat.lt_of_succ_le (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have hnr : n < r := by
    by_contra! hle
    have := Nat.le_of_dvd (by positivity) hroot
    exact hbig.not_ge (this.trans (by gcongr))
  have hrle : r ≤ R := Nat.mod_le _ _
  refine ⟨by omega, fun hbad => ?_⟩
  have hleft := choose_period (k := k) (n := n) hp (Nat.sub_le_sub_right hrle 1)
    (hrR.sub (by omega) (by omega) (Nat.ModEq.refl 1))
  have hright := choose_period (k := k) (n := n) hp (Nat.add_le_add_right hrle n)
    (hrR.add_right n)
  have hcol := hleft.trans (hbad.trans hright.symm)
  let v := padicValNat p ((r+n).choose n)
  have hv : v ≤ Nat.log p (n^2+1) := carry_bound hp hr (hnr.trans hr) hroot hn
  have hvk : v+1 ≤ k := (Nat.succ_le_succ hv).trans (Nat.le_add_right _ _)
  have hdigit := hcol.of_dvd (pow_dvd_pow p hvk)
  by_cases hv0 : v = 0
  · have hnot : ¬ p ∣ (r+n).choose n := by
      intro hh
      have := one_le_padicValNat_of_dvd (p := p) (Nat.choose_ne_zero (Nat.le_add_left _ _)) hh
      exact (Nat.not_lt_of_ge this) (show v < 1 by omega)
    rw [hv0, zero_add, pow_one] at hdigit
    exact hu r hnr hr hroot hnot hdigit hcol
  have he : padicValNat p ((r-1).choose n) = v := by
    have ha := Nat.choose_ne_zero (show n ≤ r-1 by omega)
    have hb := Nat.choose_ne_zero (show n ≤ r+n by omega)
    have hlow := hdigit.dvd_iff (pow_dvd_pow p (Nat.le_succ v))
    have hhigh := hdigit.dvd_iff dvd_rfl
    rw [padicValNat_dvd_iff_le ha, padicValNat_dvd_iff_le hb] at hlow hhigh
    dsimp [v] at *
    omega
  exact hc r hnr hr hroot v (Nat.pos_of_ne_zero hv0) hv he rfl hdigit hcol


lemma window (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    {d : ℕ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      padicValNat p n.factorial ≤ padicValInt p (OeisA105751.a n) ∧
      padicValInt p (OeisA105751.a n) ≤
        padicValNat p n.factorial + Nat.log p (n^2 + 1) + n / d := by
  have : Fact p.Prime := ⟨hp⟩
  filter_upwards [no_collision h1 h2 hp h4 hd] with n hn
  let k := Nat.log p (n^2 + 1) + 1 + n / d
  let m := k + Nat.log p n
  let s := padicValNat p n.factorial
  let M := s + m
  have hk : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)
  have hm : s + k ≤ M := Nat.add_le_add_left (Nat.le_add_right _ _) _
  obtain ⟨z,hz⟩ := exists_sq_add_one_dvd_prime_pow p hp h4 M
  let R := z.natAbs
  have hR : p^M ∣ R^2 + 1 := by
    have he : ((p^M:ℕ):ℤ) ∣ (R:ℤ)^2 + 1 := by rwa [Int.natAbs_sq]
    exact_mod_cast he
  obtain ⟨hr, hdiff⟩ := hn R ((pow_dvd_pow p (Nat.le_add_left m s)).trans hR)
  have hpr : ¬ p ∣ R := by
    intro hh
    have hpp := (dvd_pow_self p (by omega : M ≠ 0)).trans hR
    have hone := (Nat.dvd_add_iff_right (dvd_pow hh (by decide : 2 ≠ 0))).mpr hpp
    exact hp.not_dvd_one hone
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hprz : ¬ (p:ℤ) ∣ R := by exact_mod_cast hpr
  have hunit : ¬ (p:ℤ) ∣ 2 * R := by
    intro h
    rcases hpz.dvd_or_dvd h with h | h
    · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h)
      have := hp.two_le
      omega
    · exact hprz h
  let D := (((R-1).choose n:ℤ)-(R+n).choose n)
  have hD : ¬ (p:ℤ)^k ∣ D := by
    intro h
    apply hdiff
    symm
    apply Nat.modEq_iff_dvd.mpr
    rw [Nat.cast_pow]
    exact h
  have hD0 : D ≠ 0 := fun h => hD (by rw [h]; exact dvd_zero _)
  have hDk : padicValInt p D < k := Nat.lt_of_not_ge
    (fun h => hD ((padicValInt_dvd_iff _ _).mpr (Or.inr h)))
  have hR0 : (R:ℤ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hfac : (n.factorial:ℤ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  let B := (-(R:ℤ))^n * n.factorial * D
  have hB0 : B ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hR0)) hfac) hD0
  have hB : padicValInt p B = s + padicValInt p D := by
    have hpow : ¬ (p:ℤ) ∣ (-(R:ℤ))^n := fun h => hprz (dvd_neg.mp (hpz.dvd_of_dvd_pow h))
    unfold B
    rw [padicValInt.mul (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hR0)) hfac) hD0,
      padicValInt.mul (pow_ne_zero _ (neg_ne_zero.mpr hR0)) hfac,
      padicValInt.eq_zero_of_not_dvd hpow, zero_add, padicValInt.of_nat]
  have ht := pascal_transfer hR hr
  have hnot : ¬ (p:ℤ)^(s+k) ∣ 2 * R * OeisA105751.a n := by
    rw [(ht.of_dvd (pow_dvd_pow _ hm)).dvd_iff]
    change ¬ (p:ℤ)^(s+k) ∣ B
    rw [padicValInt_dvd_iff, hB]
    omega
  have ha : OeisA105751.a n ≠ 0 := by
    intro he
    exact hnot (by rw [he, mul_zero]; exact dvd_zero _)
  have hlo : (p:ℤ)^s ∣ 2 * R * OeisA105751.a n := by
    rw [(ht.of_dvd (pow_dvd_pow _ (show s ≤ M by omega))).dvd_iff]
    change (p:ℤ)^s ∣ B
    rw [padicValInt_dvd_iff, hB]
    omega
  have htwo : (2:ℤ) * R ≠ 0 := mul_ne_zero (by decide) hR0
  rw [padicValInt_dvd_iff, padicValInt.mul htwo ha,
    padicValInt.eq_zero_of_not_dvd hunit, zero_add] at hlo hnot
  have hz' := mul_ne_zero htwo ha
  change s ≤ _ ∧ _ ≤ s + _ + _
  dsimp [k] at hnot
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.lean (via LTS Wiki)
lemma digits_sum_le_mul (p n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    (p.digits n).sum ≤ (p - 1) * (Nat.log p n + 1) := by
  have h := List.sum_le_card_nsmul (p.digits n) (p - 1)
    (fun x hx => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp hx))
  rw [Nat.length_digits p n hp hn, smul_eq_mul] at h
  simpa [Nat.mul_comm] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R2.lean (via LTS Wiki)
lemma nat_log_div_small (p : ℕ) (hp : 2 ≤ p) (δ : ℚ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (((p - 1 : ℕ) : ℚ) * (Nat.log p (n ^ 2 + 1) : ℚ) + (p : ℚ)) / (n : ℚ) ≤ δ := by
  have hpow2_sq : ∀ u : ℕ, 4 ≤ u → u ^ 2 ≤ 2 ^ u := by
    intro u hu
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases hu4 : u < 4
      · have : u = 3 := by omega
        subst this; decide
      · calc (u + 1) ^ 2 ≤ 2 * u ^ 2 := by nlinarith
          _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 (ih (by omega))
          _ = 2 ^ (u + 1) := (pow_succ' 2 u).symm
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 * (p : ℚ)) / δ)
  set N := max 16 (2 ^ (max 4 (4 * K)))
  refine ⟨N, fun n hn => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  rw [div_le_iff₀ hn_pos]
  set u := Nat.log 2 n
  have hu4 : 4 ≤ u := by
    have : 2 ^ 4 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr this
  have hu_ge_4K : 4 * K ≤ u := by
    have hle : 2 ^ (max 4 (4 * K)) ≤ n := le_trans (le_max_right _ _) hn
    have := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hle
    exact le_trans (le_max_right _ _) this
  have hlogp_le : Nat.log p (n ^ 2 + 1) ≤ 2 * u + 2 := by
    have hlt1 : n < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hlt2 : n ^ 2 + 1 < 2 ^ (2 * u + 3) := by
      have hsq : n ^ 2 < (2 ^ (u + 1)) ^ 2 := Nat.pow_lt_pow_left hlt1 (by decide)
      have hpow : (2 ^ (u + 1)) ^ 2 = 2 ^ (2 * u + 2) := by rw [← pow_mul]; congr 1; omega
      rw [hpow] at hsq
      have hpos : 1 ≤ 2 ^ (2 * u + 2) := Nat.one_le_pow _ _ (by decide)
      calc n ^ 2 + 1 ≤ 2 ^ (2 * u + 2) := by omega
        _ < 2 * 2 ^ (2 * u + 2) := by omega
        _ = 2 ^ (2 * u + 3) := (pow_succ' 2 (2 * u + 2)).symm
    have hlt3 : n ^ 2 + 1 < p ^ (2 * u + 3) := hlt2.trans_le (Nat.pow_le_pow_left hp _)
    have := Nat.log_lt_of_lt_pow (by omega : n ^ 2 + 1 ≠ 0) hlt3
    omega
  have hu2_le_n : u ^ 2 ≤ n := (hpow2_sq u hu4).trans (Nat.pow_log_le_self 2 (by omega))
  have hK_le : 4 * K * u ≤ n := by
    calc 4 * K * u ≤ u * u := Nat.mul_le_mul_right u hu_ge_4K
      _ = u ^ 2 := (sq u).symm
      _ ≤ n := hu2_le_n
  have hnum_le : (p - 1) * Nat.log p (n ^ 2 + 1) + p ≤ 4 * p * u := by
    have h1 : (p - 1) * Nat.log p (n ^ 2 + 1) ≤ p * (2 * u + 2) :=
      Nat.mul_le_mul (by omega) hlogp_le
    nlinarith
  have hnum_q : (((p - 1 : ℕ) : ℚ) * (Nat.log p (n ^ 2 + 1) : ℚ) + (p : ℚ)) ≤
      4 * (p : ℚ) * (u : ℚ) := by exact_mod_cast hnum_le
  have hKu_q : 4 * (K : ℚ) * (u : ℚ) ≤ (n : ℚ) := by exact_mod_cast hK_le
  have h4p_lt : 4 * (p : ℚ) < δ * (K : ℚ) := by
    rw [div_lt_iff₀ hδ] at hK
    linarith
  have hu_nn : (0 : ℚ) ≤ (u : ℚ) := Nat.cast_nonneg u
  calc (((p - 1 : ℕ) : ℚ) * (Nat.log p (n ^ 2 + 1) : ℚ) + (p : ℚ))
      ≤ 4 * (p : ℚ) * (u : ℚ) := hnum_q
    _ ≤ (δ * (K : ℚ)) * (u : ℚ) := mul_le_mul_of_nonneg_right h4p_lt.le hu_nn
    _ = δ * ((K : ℚ) * (u : ℚ)) := by ring
    _ ≤ δ * (n : ℚ) := mul_le_mul_of_nonneg_left (by linarith) hδ.le

theorem main : H1 → H2 → type_of% @OeisA105751.conjecture.variants.moll_p_mod_4_eq_1 := by
  intro h1 h2 p hp h4
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpcast : ((p-1 : ℕ) : ℚ) = (p:ℚ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨N,hN⟩ := nat_log_div_small p hp.two_le ((1-c)/2) (by linarith)
    filter_upwards [window h1 h2 hp h4 (show 0 < 1 by decide), eventually_ge_atTop N,
      eventually_gt_atTop 0] with n hw hn hn0
    have hlog : Nat.log p n ≤ Nat.log p (n^2 + 1) := Nat.log_mono_right (by nlinarith)
    have hlow : n ≤ (p-1) * padicValInt p (OeisA105751.a n) +
        (p-1) * Nat.log p (n^2 + 1) + p := by
      have hf := sub_one_mul_padicValNat_factorial (p := p) n
      have hg := digits_sum_le_mul p n hp.one_lt hn0.ne'
      rw [mul_add, mul_one] at hg
      have hm := Nat.mul_le_mul_left (p-1) hw.1
      have hl := Nat.mul_le_mul_left (p-1) hlog
      omega
    have hl : (n:ℚ) ≤ ((p-1 : ℕ):ℚ) * padicValInt p (OeisA105751.a n) +
        ((p-1 : ℕ):ℚ) * Nat.log p (n^2 + 1) + p := by exact_mod_cast hlow
    have hnq : 0 < (n:ℚ) := by exact_mod_cast hn0
    have he := (div_le_iff₀ hnq).mp (hN n hn)
    rw [lt_div_iff₀ hnq, ← hpcast]
    linarith [mul_pos (sub_pos.mpr hc) hnq]
  · intro c hc
    let δ := (c-1)/3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨N,hN⟩ := nat_log_div_small p hp.two_le δ hδ
    obtain ⟨d,hd⟩ := exists_nat_gt (((p-1 : ℕ):ℚ) / δ)
    have hdq : 0 < (d:ℚ) := lt_of_le_of_lt (by positivity) hd
    have hd0 : 0 < d := by exact_mod_cast hdq
    filter_upwards [window h1 h2 hp h4 hd0, eventually_ge_atTop N, eventually_gt_atTop 0]
      with n hw hn hn0
    have hnq : 0 < (n:ℚ) := by exact_mod_cast hn0
    have hu : (p-1) * padicValInt p (OeisA105751.a n) ≤
        n + (p-1) * Nat.log p (n^2+1) + (p-1) * (n/d) := by
      have hm := Nat.mul_le_mul_left (p-1) hw.2
      rw [mul_add, mul_add, sub_one_mul_padicValNat_factorial (p := p)] at hm
      omega
    have huq : ((p-1 : ℕ):ℚ) * padicValInt p (OeisA105751.a n) ≤
        (n:ℚ) + ((p-1 : ℕ):ℚ) * Nat.log p (n^2+1) + ((p-1 : ℕ):ℚ) * ((n/d:ℕ):ℚ) := by
      exact_mod_cast hu
    have he := (div_le_iff₀ hnq).mp (hN n hn)
    have hdn : ((n/d:ℕ):ℚ) * d ≤ (n:ℚ) := by exact_mod_cast Nat.div_mul_le_self n d
    have hb : ((p-1 : ℕ):ℚ) * ((n/d:ℕ):ℚ) ≤ δ*n := by
      calc
        _ ≤ ((d:ℚ) * δ) * ((n/d:ℕ):ℚ) :=
          mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hd).le (by positivity)
        _ = δ * (((n/d:ℕ):ℚ) * d) := by ring
        _ ≤ δ*n := mul_le_mul_of_nonneg_left hdn hδ.le
    rw [div_lt_iff₀ hnq, ← hpcast]
    have hδc : c = 1 + 3 * δ := by unfold δ; ring
    rw [hδc]
    linarith [mul_pos hδ hnq, Nat.cast_nonneg (α := ℚ) p]

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R3

