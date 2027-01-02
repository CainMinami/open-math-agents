import OMAStatements.S_mo_485549_c2
import Mathlib

/-!
Proof of mo-485549-c2. The theorem is due to J. W. S. Cassels (Colloq. Math. 7, 1959, base 3) and
W. M. Schmidt (Pacific J. Math. 10, 1960, https://doi.org/10.2140/pjm.1960.10.661, two given
independent bases, and Acta Arith. 7, 1962, 299-309, all bases at once).

Argument (Cassels's random construction, with a mean square estimate). Put B = b^2 and choose the
base B digits of x independently and uniformly in {0, ..., B - 2}. The digit B - 1 never occurs,
so b^i x mod 1 stays away from 1 and the word of four digits b^n - 1 never occurs in base b^n: x
is not normal there. Let c be no power of b. For a suitable prime p dividing B one has
c^e = B^f t with t at least 2 and prime to p. The squared Fourier transforms of the first L digits,
summed over all residues mod B^L, give (B / (B - 1))^L exactly (Parseval), and by lifting the
exponent the numbers H t^m are spread over the residues mod p^L. With 2^L about N^2 this bounds
the mean square of (1/N) sum_(m < N) e(h c^m x) by a negative power of N. Hence these Weyl sums
tend to 0 almost surely, first along geometric subsequences, then along all N, and Weyl's
criterion gives normality in base c, for all such c at once.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace CS

lemma order_bound {p t d : ℕ} (hp : p.Prime) (ht : 2 ≤ t) (hpt : ¬ p ∣ t) (hd : 1 ≤ d) :
    p ^ padicValNat p (t ^ d - 1) ≤ t ^ (2 * (p - 1)) * d := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  set z := t ^ (2 * (p - 1)) with hz
  have hz1 : 1 < z := Nat.one_lt_pow (by omega) (by omega)
  have hzd : 1 < z ^ d := Nat.one_lt_pow (by omega) hz1
  have h1 : padicValNat p (t ^ d - 1) ≤ padicValNat p (z ^ d - 1) := by
    rw [← padicValNat_dvd_iff_le (by omega)]
    refine pow_padicValNat_dvd.trans ?_
    have h := Nat.sub_dvd_pow_sub_pow (t ^ d) 1 (2 * (p - 1))
    have h' : (t ^ d) ^ (2 * (p - 1)) = z ^ d := by rw [hz, ← pow_mul, ← pow_mul, mul_comm]
    rwa [h', one_pow] at h
  have h2 : padicValNat p (z ^ d - 1) = padicValNat p (z - 1) + padicValNat p d := by
    have hzp : ¬ p ∣ z := fun h => hpt (hp.dvd_of_dvd_pow h)
    have hpz : p ∣ z - 1 := by
      have h3 : t ^ (p - 1) ≡ 1 [MOD p] := by
        have h := Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt).symm
        rwa [Nat.totient_prime hp] at h
      have h4 : 1 ≡ z [MOD p] := by
        have h := (h3.pow 2).symm
        rwa [one_pow, ← pow_mul, mul_comm] at h
      exact (Nat.modEq_iff_dvd' hz1.le).1 h4
    rcases hp.eq_two_or_odd' with rfl | hodd
    · have h3 := padicValNat.pow_two_sub_one (x := t) (n := 2 * d) (by omega) hpt (by omega)
        (by simp)
      have h4 : padicValNat 2 (2 * d) = 1 + padicValNat 2 d := by
        rw [padicValNat.mul (by omega) (by omega)]; simp
      have h5 : padicValNat 2 (z - 1) = padicValNat 2 (t + 1) + padicValNat 2 (t - 1) := by
        have h : z - 1 = (t + 1) * (t - 1) := by
          have := Nat.sq_sub_sq t 1
          simpa [hz] using this
        rw [h, padicValNat.mul (by omega) (by omega)]
      have h6 : z ^ d = t ^ (2 * d) := by simp [hz, pow_mul]
      rw [h6]; omega
    · simpa using padicValNat.pow_sub_pow hodd hz1 hpz hzp (by omega : d ≠ 0)
  calc p ^ padicValNat p (t ^ d - 1) ≤ p ^ (padicValNat p (z - 1) + padicValNat p d) :=
        Nat.pow_le_pow_right (by omega) (h1.trans h2.le)
    _ = p ^ padicValNat p (z - 1) * p ^ padicValNat p d := pow_add _ _ _
    _ ≤ z * d := Nat.mul_le_mul
        ((Nat.le_of_dvd (by omega) pow_padicValNat_dvd).trans (by omega))
        (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)

lemma gap {p t H L Q m1 m2 : ℕ} (hp : p.Prime) (ht : 2 ≤ t) (hpt : ¬ p ∣ t) (hH : H ≠ 0)
    (hQ : p ^ L ∣ Q) (hm : m1 < m2) (h : H * t ^ m1 ≡ H * t ^ m2 [MOD Q]) :
    p ^ L ≤ p ^ padicValNat p H * t ^ (2 * (p - 1)) * (m2 - m1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : p ^ L ∣ H * t ^ m2 - H * t ^ m1 :=
    hQ.trans ((Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hm.le))).1 h)
  obtain ⟨d, rfl⟩ : ∃ d, m2 = m1 + d := ⟨m2 - m1, by omega⟩
  have hd : 1 ≤ d := by omega
  have htd : 1 < t ^ d := Nat.one_lt_pow (by omega) (by omega)
  have h2 : H * t ^ (m1 + d) - H * t ^ m1 = t ^ m1 * (H * (t ^ d - 1)) := by
    rw [← Nat.mul_sub, pow_add, ← Nat.mul_sub_one]; ring
  rw [h2] at h1
  have hcop : Nat.Coprime (p ^ L) (t ^ m1) :=
    Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
  have h3 := hcop.dvd_of_dvd_mul_left h1
  have hne : H * (t ^ d - 1) ≠ 0 := Nat.mul_ne_zero hH (by omega)
  rw [padicValNat_dvd_iff_le hne, padicValNat.mul hH (by omega)] at h3
  calc p ^ L ≤ p ^ (padicValNat p H + padicValNat p (t ^ d - 1)) :=
        Nat.pow_le_pow_right hp.pos h3
    _ = p ^ padicValNat p H * p ^ padicValNat p (t ^ d - 1) := pow_add _ _ _
    _ ≤ p ^ padicValNat p H * (t ^ (2 * (p - 1)) * d) :=
        Nat.mul_le_mul_left _ (order_bound hp ht hpt hd)
    _ = _ := by rw [Nat.add_sub_cancel_left, mul_assoc]

lemma fiber_card (S : Finset ℕ) (M A Q : ℕ) (hQ : 0 < Q) (hS : ∀ m ∈ S, m < M)
    (hg : ∀ m1 ∈ S, ∀ m2 ∈ S, m1 < m2 → Q ≤ A * (m2 - m1)) : S.card ≤ A * M / Q + 1 := by
  have key : ∀ m1 ∈ S, ∀ m2 ∈ S, m1 < m2 → A * m1 / Q < A * m2 / Q := by
    intro m1 h1 m2 h2 h
    have h3 := hg m1 h1 m2 h2 h
    have h4 : A * m1 + Q ≤ A * m2 := by
      calc A * m1 + Q ≤ A * m1 + A * (m2 - m1) := by omega
        _ = A * m2 := by rw [← mul_add]; congr 1; omega
    calc A * m1 / Q < A * m1 / Q + 1 := Nat.lt_succ_self _
      _ = (A * m1 + Q) / Q := (Nat.add_div_right _ hQ).symm
      _ ≤ _ := Nat.div_le_div_right h4
  rw [← Finset.card_range (A * M / Q + 1)]
  refine Finset.card_le_card_of_injOn (fun m => A * m / Q) ?_ ?_
  · intro m hm
    have := Nat.div_le_div_right (c := Q) (Nat.mul_le_mul_left A (hS m hm).le)
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro m1 h1 m2 h2 h
    simp only at h
    rcases lt_trichotomy m1 m2 with h3 | h3 | h3
    · exact absurd h (key m1 h1 m2 h2 h3).ne
    · exact h3
    · exact absurd h (key m2 h2 m1 h1 h3).ne'

lemma decomp {B c : ℕ} (hB : 2 ≤ B) (hc : 2 ≤ c) (hind : ∀ m n, 1 ≤ m → c ^ m ≠ B ^ n) :
    ∃ p e f t, p.Prime ∧ p ∣ B ∧ 1 ≤ e ∧ c ^ e = B ^ f * t ∧ ¬ p ∣ t ∧ 2 ≤ t := by
  have hne : B.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  obtain ⟨p, hpB, hmin⟩ := Finset.exists_min_image B.primeFactors
    (fun q => (c.factorization q : ℚ) / B.factorization q) hne
  have hpp := Nat.prime_of_mem_primeFactors hpB
  have hpd := Nat.dvd_of_mem_primeFactors hpB
  have hpos : ∀ q ∈ B.primeFactors, 0 < B.factorization q := fun q hq =>
    (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hq)
  have hdvd : B ^ c.factorization p ∣ c ^ B.factorization p := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega))]
    intro q
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ B.primeFactors
    · have h := hmin q hq
      rw [div_le_div_iff₀ (by exact_mod_cast hpos p hpB) (by exact_mod_cast hpos q hq)] at h
      have h' : c.factorization p * B.factorization q ≤ c.factorization q * B.factorization p := by
        exact_mod_cast h
      linarith [mul_comm (c.factorization q) (B.factorization p)]
    · have : B.factorization q = 0 := by
        rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
      simp [this]
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    omega
  refine ⟨p, B.factorization p, c.factorization p, t, hpp, hpd, hpos p hpB, ht, ?_, ?_⟩
  · intro hpt
    have h1 := congrArg (fun n => n.factorization p) ht
    simp only [Nat.factorization_mul (pow_ne_zero _ (show B ≠ 0 by omega)) ht0,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    have h2 := hpp.factorization_pos_of_dvd ht0 hpt
    nlinarith [mul_comm (c.factorization p) (B.factorization p)]
  · by_contra h
    have : t = 1 := by omega
    subst this
    exact hind _ _ (hpos p hpB) (by simpa using ht)

/-- `e s = exp (2 pi i s)`. -/
noncomputable def e (s : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * s)

lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma norm_e (s : ℝ) : ‖e s‖ = 1 := by
  have : (2 * Real.pi * Complex.I * s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, this, Complex.norm_exp_ofReal_mul_I]

lemma e_nat_mul (n : ℕ) (s : ℝ) : e (n * s) = e s ^ n := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma e_int (n : ℤ) : e n = 1 := by
  rw [e, Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

lemma e_nat (n : ℕ) : e n = 1 := by exact_mod_cast e_int n

lemma conj_e (s : ℝ) : (starRingEnd ℂ) (e s) = e (-s) := by
  rw [e, e, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; push_cast; ring

lemma e_eq_one {s : ℝ} (h : e s = 1) : ∃ n : ℤ, s = n := by
  rw [e, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (s : ℂ) = n := mul_left_cancel₀ h2 (by rw [hn]; ring)
  exact_mod_cast this

lemma continuous_e : Continuous e := by unfold e; fun_prop

/-- Fourier transform of the uniform distribution on `{0, ..., K - 1}`. -/
noncomputable def nu (K : ℕ) (s : ℝ) : ℂ := (∑ d ∈ Finset.range K, e (s * d)) / K

lemma nu_add_nat (K : ℕ) (s : ℝ) (n : ℕ) : nu K (s + n) = nu K s := by
  unfold nu
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [add_mul, e_add]
  have := e_nat (n * d)
  push_cast at this
  rw [this, mul_one]

lemma norm_nu_le (K : ℕ) (s : ℝ) : ‖nu K s‖ ≤ 1 := by
  unfold nu
  rw [norm_div, Complex.norm_natCast]
  refine div_le_one_of_le₀ ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

lemma orth {B d d' : ℕ} (hd : d < B) (hd' : d' < B) :
    ∑ a ∈ Finset.range B, e ((a : ℝ) * (((d : ℝ) - d') / B)) = if d = d' then (B : ℂ) else 0 := by
  have hB : (B : ℝ) ≠ 0 := by have : B ≠ 0 := by omega
                              exact_mod_cast this
  split_ifs with h
  · subst h; simp [e_zero]
  · simp_rw [e_nat_mul]
    set r := e (((d : ℝ) - d') / B) with hr
    have h1 : r ^ B = 1 := by
      rw [hr, ← e_nat_mul, mul_div_cancel₀ _ hB]
      have := e_int ((d : ℤ) - d')
      push_cast at this
      exact this
    have h2 : r ≠ 1 := by
      intro h2
      obtain ⟨n, hn⟩ := e_eq_one h2
      rw [div_eq_iff hB] at hn
      have hn' : (d : ℤ) - d' = n * B := by exact_mod_cast hn
      have h3 : n = 0 := by
        by_contra h0
        rcases lt_or_gt_of_ne h0 with h4 | h4
        · have : n * B ≤ -1 * B := by
            apply mul_le_mul_of_nonneg_right <;> omega
          omega
        · have : 1 * (B : ℤ) ≤ n * B := by
            apply mul_le_mul_of_nonneg_right <;> omega
          omega
      subst h3
      omega
    have h3 := mul_geom_sum r B
    rw [h1, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)

lemma parseval1 {B K : ℕ} (hK : 1 ≤ K) (hKB : K ≤ B) (s : ℝ) :
    ∑ a ∈ Finset.range B, ‖nu K (s + a / B)‖ ^ 2 = (B : ℝ) / K := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have h1 : ∀ a : ℕ, ((‖nu K (s + a / B)‖ ^ 2 : ℝ) : ℂ) =
      (∑ d ∈ Finset.range K, ∑ d' ∈ Finset.range K,
        e (s * ((d : ℝ) - d')) * e ((a : ℝ) * (((d : ℝ) - d') / B))) / (K : ℂ) ^ 2 := by
    intro a
    have h2 := Complex.mul_conj (nu K (s + a / B))
    rw [Complex.normSq_eq_norm_sq] at h2
    rw [← h2]
    unfold nu
    rw [map_div₀, map_sum, Complex.conj_natCast, div_mul_div_comm, Finset.sum_mul_sum, ← sq]
    congr 1
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
    rw [conj_e, ← e_add, ← e_add]
    congr 1
    ring
  have h3 : ((∑ a ∈ Finset.range B, ‖nu K (s + a / B)‖ ^ 2 : ℝ) : ℂ) = ((B : ℝ) / K : ℝ) := by
    rw [Complex.ofReal_sum]
    simp_rw [h1]
    rw [← Finset.sum_div, Finset.sum_comm]
    have h4 : ∀ d ∈ Finset.range K, ∑ a ∈ Finset.range B, ∑ d' ∈ Finset.range K,
        e (s * ((d : ℝ) - d')) * e ((a : ℝ) * (((d : ℝ) - d') / B)) = B := by
      intro d hd
      rw [Finset.sum_comm]
      have h5 : ∀ d' ∈ Finset.range K, ∑ a ∈ Finset.range B,
          e (s * ((d : ℝ) - d')) * e ((a : ℝ) * (((d : ℝ) - d') / B)) =
          if d = d' then (B : ℂ) else 0 := by
        intro d' hd'
        rw [← Finset.mul_sum, orth (by simp at hd; omega) (by simp at hd'; omega)]
        split_ifs with h
        · subst h; simp [e_zero]
        · simp
      rw [Finset.sum_congr rfl h5]
      simp [Finset.sum_ite_eq, Finset.mem_range.1 hd]
    rw [Finset.sum_congr rfl h4]
    push_cast
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  exact_mod_cast h3

/-- The squared Fourier product over `L` digits. -/
noncomputable def G (B K L : ℕ) (u : ℕ) : ℝ :=
  ∏ l ∈ Finset.range L, ‖nu K ((u : ℝ) / (B : ℝ) ^ (l + 1))‖ ^ 2

lemma G_nonneg (B K L u : ℕ) : 0 ≤ G B K L u := Finset.prod_nonneg fun _ _ => by positivity

lemma G_add {B : ℕ} (hB : 1 ≤ B) (K L u a : ℕ) : G B K L (u + B ^ L * a) = G B K L u := by
  unfold G
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl' : l + 1 ≤ L := Finset.mem_range.1 hl
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have h : ((u + B ^ L * a : ℕ) : ℝ) / (B : ℝ) ^ (l + 1) =
      (u : ℝ) / (B : ℝ) ^ (l + 1) + ((B ^ (L - (l + 1)) * a : ℕ) : ℝ) := by
    obtain ⟨j, rfl⟩ : ∃ j, L = l + 1 + j := ⟨L - (l + 1), by omega⟩
    rw [Nat.add_sub_cancel_left]
    push_cast
    rw [pow_add]
    field_simp
  rw [h, nu_add_nat]

lemma G_mod {B : ℕ} (hB : 1 ≤ B) (K L u : ℕ) : G B K L (u % B ^ L) = G B K L u := by
  conv_rhs => rw [← Nat.mod_add_div u (B ^ L)]
  rw [G_add hB]

lemma sum_range_mul' (F : ℕ → ℝ) (M B : ℕ) :
    ∑ u ∈ Finset.range (M * B), F u =
      ∑ a ∈ Finset.range B, ∑ u ∈ Finset.range M, F (u + M * a) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by rw [add_comm]

lemma G_sum {B K : ℕ} (hK : 1 ≤ K) (hKB : K ≤ B) (L : ℕ) :
    ∑ u ∈ Finset.range (B ^ L), G B K L u = ((B : ℝ) / K) ^ L := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  induction L with
  | zero => simp [G]
  | succ L ih =>
    rw [pow_succ, sum_range_mul', Finset.sum_comm, pow_succ, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← parseval1 hK hKB ((u : ℝ) / (B : ℝ) ^ (L + 1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : G B K (L + 1) (u + B ^ L * a) = G B K L (u + B ^ L * a) *
        ‖nu K (((u + B ^ L * a : ℕ) : ℝ) / (B : ℝ) ^ (L + 1))‖ ^ 2 := Finset.prod_range_succ _ _
    rw [h, G_add (by omega)]
    congr 4
    push_cast
    rw [pow_succ]
    field_simp

lemma orbit_sum {p t H L B K M : ℕ} (hp : p.Prime) (hpB : p ∣ B) (ht : 2 ≤ t) (hpt : ¬ p ∣ t)
    (hH : H ≠ 0) (hK : 1 ≤ K) (hKB : K ≤ B) :
    ∑ m ∈ Finset.range M, G B K L (H * t ^ m) ≤
      ((p ^ padicValNat p H * t ^ (2 * (p - 1)) * M / p ^ L + 1 : ℕ) : ℝ) * ((B : ℝ) / K) ^ L := by
  have hBL : 0 < B ^ L := by have : 0 < B := by omega
                             positivity
  rw [← G_sum hK hKB, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (B ^ L))
      (g := fun m => H * t ^ m % B ^ L) (fun m _ => Finset.mem_range.2 (Nat.mod_lt _ hBL))]
  refine Finset.sum_le_sum fun u _ => ?_
  have h1 : ∀ m ∈ (Finset.range M).filter (fun m => H * t ^ m % B ^ L = u),
      G B K L (H * t ^ m) = G B K L u := by
    intro m hm
    rw [← (Finset.mem_filter.1 hm).2, G_mod (by omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (G_nonneg _ _ _ _)
  rw [Nat.cast_le]
  refine fiber_card _ M _ _ (pow_pos hp.pos _)
    (fun m hm => Finset.mem_range.1 (Finset.mem_filter.1 hm).1) ?_
  intro m1 h1 m2 h2 h
  refine gap hp ht hpt hH (pow_dvd_pow_of_dvd hpB L) h ?_
  exact (Finset.mem_filter.1 h1).2.trans (Finset.mem_filter.1 h2).2.symm

/-- The product of the uniform distributions on `Fin K`. -/
noncomputable def P (K : ℕ) [NeZero K] : Measure (ℕ → Fin K) :=
  Measure.infinitePi (fun _ => (PMF.uniformOfFintype (Fin K)).toMeasure)

instance (K : ℕ) [NeZero K] : IsProbabilityMeasure (P K) := by unfold P; infer_instance

/-- The random number whose base `B` digits are the coordinates. -/
noncomputable def X {B K : ℕ} (h : K ≤ B) (ω : ℕ → Fin K) : ℝ :=
  Real.ofDigits (fun i => Fin.castLE h (ω i))

lemma continuous_X {B K : ℕ} (h : K ≤ B) : Continuous (X h) := by
  unfold X
  refine Real.continuous_ofDigits.comp ?_
  refine continuous_pi fun i => ?_
  exact (continuous_of_discreteTopology (f := Fin.castLE h)).comp (continuous_apply i)

lemma integral_uniform (K : ℕ) [NeZero K] (s : ℝ) :
    ∫ d : Fin K, e (s * (d : ℕ)) ∂(PMF.uniformOfFintype (Fin K)).toMeasure = nu K s := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.smul_sum, nu, Finset.sum_range (fun d => e (s * d))]
  simp [Algebra.smul_def, div_eq_inv_mul]

lemma integral_partial {B K : ℕ} [NeZero K] (h : K ≤ B) (θ : ℝ) (T : ℕ) :
    ∫ ω, e (θ * ∑ i ∈ Finset.range T, Real.ofDigitsTerm (fun i => Fin.castLE h (ω i)) i) ∂(P K) =
      ∏ i ∈ Finset.range T, nu K (θ / (B : ℝ) ^ (i + 1)) := by
  have h1 : ∀ ω : ℕ → Fin K,
      e (θ * ∑ i ∈ Finset.range T, Real.ofDigitsTerm (fun i => Fin.castLE h (ω i)) i) =
      ∏ i : Fin T, e (θ / (B : ℝ) ^ ((i : ℕ) + 1) * ((ω i : Fin K) : ℕ)) := by
    intro ω
    rw [← Finset.prod_range (fun i => e (θ / (B : ℝ) ^ (i + 1) * ((ω i : Fin K) : ℕ)))]
    induction T with
    | zero => simp [e_zero]
    | succ T ih =>
      rw [Finset.sum_range_succ, mul_add, e_add, ih, Finset.prod_range_succ]
      congr 2
      simp only [Real.ofDigitsTerm, Fin.val_castLE]
      ring
  simp_rw [h1]
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → Fin K) =>
      e (θ / (B : ℝ) ^ (i + 1) * ((ω i : Fin K) : ℕ))) (P K) := by
    unfold P
    exact iIndepFun_infinitePi (X := fun (i : ℕ) (d : Fin K) =>
      e (θ / (B : ℝ) ^ (i + 1) * ((d : Fin K) : ℕ))) (fun i => measurable_of_finite _)
  have hind' := hind.precomp (g := fun i : Fin T => (i : ℕ)) Fin.val_injective
  have h2 := hind'.integral_fun_prod_eq_prod_integral (fun i => by
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_of_finite (fun d : Fin K => e (θ / (B : ℝ) ^ ((i : ℕ) + 1) * (d : ℕ)))).comp
      (measurable_pi_apply _))
  rw [Finset.prod_range]
  refine h2.trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [← integral_uniform]
  have h3 := Measure.infinitePi_map_eval
    (fun _ : ℕ => (PMF.uniformOfFintype (Fin K)).toMeasure) (i : ℕ)
  conv_rhs => rw [← h3]
  rw [integral_map (measurable_pi_apply _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  rfl

lemma integrable_e {K : ℕ} [NeZero K] {f : (ℕ → Fin K) → ℝ} (hf : Continuous f) :
    Integrable (fun ω => e (f ω)) (P K) := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => (norm_e _).le)
  exact (continuous_e.comp hf).measurable.aestronglyMeasurable

lemma phi_bound {B K : ℕ} [NeZero K] (h : K ≤ B) (θ : ℝ) (I : Finset ℕ) :
    ‖∫ ω, e (θ * X h ω) ∂(P K)‖ ≤ ∏ i ∈ I, ‖nu K (θ / (B : ℝ) ^ (i + 1))‖ := by
  have hlim : Tendsto (fun T : ℕ => ∫ ω, e (θ * ∑ i ∈ Finset.range T,
      Real.ofDigitsTerm (fun i => Fin.castLE h (ω i)) i) ∂(P K)) atTop
      (𝓝 (∫ ω, e (θ * X h ω) ∂(P K))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · intro T
      refine Measurable.aestronglyMeasurable ?_
      refine continuous_e.measurable.comp (measurable_const.mul ?_)
      refine Finset.measurable_sum _ fun i _ => ?_
      exact (measurable_of_finite (fun d : Fin K =>
        ((Fin.castLE h d : Fin B) : ℝ) * ((B : ℝ) ^ (i + 1))⁻¹)).comp (measurable_pi_apply i)
    · exact fun T => ae_of_all _ fun ω => (norm_e _).le
    · refine ae_of_all _ fun ω => ?_
      refine (continuous_e.tendsto _).comp (Tendsto.const_mul _ ?_)
      exact Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat
  refine le_of_tendsto hlim.norm ?_
  obtain ⟨T0, hT0⟩ := I.exists_nat_subset_range
  filter_upwards [eventually_ge_atTop T0] with T hT
  rw [integral_partial, norm_prod]
  exact Finset.prod_le_prod_of_subset_of_le_one
    (hT0.trans (Finset.range_mono hT)) (fun _ _ => norm_nonneg _) (fun _ _ _ => norm_nu_le _ _)

lemma phi_sq_bound {B K : ℕ} [NeZero K] (h : K ≤ B) (hB : 1 ≤ B) (u w L : ℕ) :
    ‖∫ ω, e (((B ^ w * u : ℕ) : ℝ) * X h ω) ∂(P K)‖ ^ 2 ≤ G B K L u := by
  have h1 := phi_bound h ((B ^ w * u : ℕ) : ℝ) ((Finset.range L).map (addLeftEmbedding w))
  rw [Finset.prod_map] at h1
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have h2 : ∏ l ∈ Finset.range L, ‖nu K (((B ^ w * u : ℕ) : ℝ) /
      (B : ℝ) ^ ((addLeftEmbedding w) l + 1))‖ =
      ∏ l ∈ Finset.range L, ‖nu K ((u : ℝ) / (B : ℝ) ^ (l + 1))‖ := by
    refine Finset.prod_congr rfl fun l _ => ?_
    congr 2
    simp only [addLeftEmbedding_apply]
    push_cast
    rw [add_assoc, pow_add]
    field_simp
  rw [h2] at h1
  unfold G
  rw [Finset.prod_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma fourier_coe (h : ℤ) (y : ℝ) : fourier h (y : UnitAddCircle) = e (h * y) := by
  rw [fourier_coe_apply, e]; congr 1; push_cast; ring

/-- Weyl's criterion, for continuous functions on the circle. -/
lemma weyl_cont (y : ℕ → ℝ)
    (hy : ∀ h : ℕ, 1 ≤ h → Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, e (h * y n)) / N)
      atTop (𝓝 0)) (f : C(UnitAddCircle, ℂ)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f (y n)) / N) atTop
      (𝓝 (∫ t, f t ∂AddCircle.haarAddCircle)) := by
  have hint : ∀ g : C(UnitAddCircle, ℂ), Integrable g AddCircle.haarAddCircle := fun g =>
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ))),
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, g (y n)) / N) atTop
      (𝓝 (∫ t, g t ∂AddCircle.haarAddCircle)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨h, rfl⟩ := hg
      have hI : ∫ t, fourier h t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
          if h = 0 then 1 else 0 := by
        split_ifs with h0
        · subst h0; simp
        · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
            (fourier_add_half_inv_index h0 Fact.out)
      rw [hI]
      simp_rw [fourier_coe]
      split_ifs with h0
      · subst h0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        simp [e_zero, this]
      · rcases lt_or_gt_of_ne h0 with h1 | h1
        · have h2 := (Complex.continuous_conj.tendsto _).comp (hy h.natAbs (by omega))
          rw [map_zero] at h2
          refine h2.congr fun N => ?_
          simp only [Function.comp, map_div₀, map_sum, Complex.conj_natCast, conj_e]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          congr 1
          have : ((h.natAbs : ℕ) : ℝ) = -(h : ℝ) := by
            have : ((h.natAbs : ℕ) : ℤ) = -h := by omega
            rw [← Int.cast_natCast, this, Int.cast_neg]
          rw [this]; ring
        · have h2 := hy h.natAbs (by omega)
          refine h2.congr fun N => ?_
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          have : ((h.natAbs : ℕ) : ℝ) = (h : ℝ) := by
            have : ((h.natAbs : ℕ) : ℤ) = h := by omega
            rw [← Int.cast_natCast, this]
          rw [this]
    | zero => simp
    | add g1 g2 _ _ h1 h2 =>
      have h3 := h1.add h2
      rw [← integral_add (hint g1) (hint g2)] at h3
      refine h3.congr fun N => ?_
      simp [Finset.sum_add_distrib, add_div]
    | smul a g _ h1 =>
      have h3 := h1.const_mul a
      rw [← integral_const_mul] at h3
      refine h3.congr fun N => ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, mul_div_assoc]
  have hf : f ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf' : f ∈ closure (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) :
      Set C(UnitAddCircle, ℂ)) := hf
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf' (ε / 3) (by positivity)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (hspan g hg) (ε / 3) (by positivity)
  have hpt : ∀ t, ‖f t - g t‖ ≤ ε / 3 := fun t => by
    rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist t).trans hfg.le
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : ‖(∑ n ∈ Finset.range N, f (y n)) / N - (∑ n ∈ Finset.range N, g (y n)) / N‖ ≤ ε / 3 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hNpos]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hpt _).trans ?_)
    simp [mul_comm]
  have h2 : ‖∫ t, g t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) -
      ∫ t, f t ∂AddCircle.haarAddCircle‖ ≤ ε / 3 := by
    rw [← integral_sub (hint g) (hint f)]
    have := norm_integral_le_of_norm_le_const (μ := (AddCircle.haarAddCircle :
      Measure UnitAddCircle)) (f := fun t => g t - f t) (C := ε / 3)
      (ae_of_all _ fun t => by rw [norm_sub_rev]; exact hpt t)
    simpa using this
  have h3 := hN0 N (by omega)
  rw [dist_eq_norm] at h3 ⊢
  calc ‖(∑ n ∈ Finset.range N, f (y n)) / N - ∫ t, f t ∂AddCircle.haarAddCircle‖
      = ‖((∑ n ∈ Finset.range N, f (y n)) / N - (∑ n ∈ Finset.range N, g (y n)) / N) +
        ((∑ n ∈ Finset.range N, g (y n)) / N - ∫ t, g t ∂AddCircle.haarAddCircle) +
        (∫ t, g t ∂AddCircle.haarAddCircle - ∫ t, f t ∂AddCircle.haarAddCircle)‖ := by
          congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

lemma coe_mem_image {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (y : ℝ) :
    (y : UnitAddCircle) ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ico a b ↔ Int.fract y ∈ Set.Ico a b := by
  have hfr : ((Int.fract y : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
    rw [Int.fract, AddCircle.coe_sub]
    have : ((⌊y⌋ : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨⌊y⌋, by simp⟩
    rw [this, sub_zero]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have h1 : (z : UnitAddCircle) = ((Int.fract y : ℝ) : UnitAddCircle) := by rw [hzy, hfr]
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (x := z) (y := Int.fract y) ⟨ha.trans hz.1, by linarith [hz.2]⟩
      ⟨Int.fract_nonneg y, by linarith [Int.fract_lt_one y]⟩).1 h1
    rwa [← h2]
  · intro h
    exact ⟨_, h, hfr⟩

lemma haar_apply {E : Set UnitAddCircle} (hE : NullMeasurableSet E (volume : Measure UnitAddCircle)) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) E =
      volume (((↑) : ℝ → UnitAddCircle) ⁻¹' E ∩ Set.Ioc (0 : ℝ) 1) := by
  have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    have := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    simpa using this
  have h2 := (UnitAddCircle.measurePreserving_mk 0).measure_preimage hE
  rw [← h1, ← h2, Measure.restrict_apply₀']
  · simp
  · exact measurableSet_Ioc.nullMeasurableSet

lemma weyl_interval (y : ℕ → ℝ)
    (hy : ∀ h : ℕ, 1 ≤ h → Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, e (h * y n)) / N)
      atTop (𝓝 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => Int.fract (y n) ∈ Set.Ico a b).card : ℝ) / N)
      atTop (𝓝 (b - a)) := by
  classical
  set S : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ico a b with hS
  have hopen : IsOpen (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hclosed : IsClosed (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hfront : frontier S ⊆ {(a : UnitAddCircle), (b : UnitAddCircle)} := by
    intro z hz
    have h1 : z ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b :=
      closure_minimal (Set.image_mono Set.Ico_subset_Icc_self) hclosed hz.1
    obtain ⟨x, hx, rfl⟩ := h1
    have h2 : (x : UnitAddCircle) ∉ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b := fun h =>
      hz.2 (interior_maximal (Set.image_mono Set.Ioo_subset_Ico_self) hopen h)
    by_cases h3 : x = a
    · left; rw [h3]
    · by_cases h4 : x = b
      · right; rw [h4]; rfl
      · exact absurd ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm h3), lt_of_le_of_ne hx.2 h4⟩, rfl⟩ h2
  have hpt : ∀ r : ℝ, (AddCircle.haarAddCircle : Measure UnitAddCircle) {(r : UnitAddCircle)} = 0 := by
    intro r
    rw [haar_apply (measurableSet_singleton _).nullMeasurableSet]
    refine Set.Countable.measure_zero (Set.Countable.mono (s₂ := Set.range fun n : ℤ => r + n) ?_
      (Set.countable_range _)) _
    rintro z ⟨hz, -⟩
    have hz' : (z : UnitAddCircle) = (r : UnitAddCircle) := hz
    have h3 : ((z - r : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hz', sub_self]
    rw [AddCircle.coe_eq_zero_iff] at h3
    obtain ⟨n, hn⟩ := h3
    refine ⟨n, ?_⟩
    simp at hn
    simp only
    linarith
  have hnull : (AddCircle.haarAddCircle : Measure UnitAddCircle) (frontier S) = 0 := by
    refine measure_mono_null hfront ?_
    rw [Set.insert_eq]
    exact measure_union_null (hpt a) (hpt b)
  have hSm : NullMeasurableSet S (volume : Measure UnitAddCircle) := by
    have : S = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b ∪ {(a : UnitAddCircle)} := by
      rw [hS, ← Set.Ioo_union_left hab, Set.image_union, Set.image_singleton]
    rw [this]
    exact (hopen.measurableSet.union (measurableSet_singleton _)).nullMeasurableSet
  have hmeas : (AddCircle.haarAddCircle : Measure UnitAddCircle) S = ENNReal.ofReal (b - a) := by
    rw [haar_apply hSm]
    have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' S = {z | Int.fract z ∈ Set.Ico a b} := by
      ext z; exact coe_mem_image ha hb z
    rw [hpre]
    refine le_antisymm ?_ ?_
    · rw [← Real.volume_Icc]
      have : {z | Int.fract z ∈ Set.Ico a b} ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc a b ∪ {1} := by
        rintro z ⟨hz, hz2⟩
        by_cases h1 : z = 1
        · right; exact h1
        · left
          have : Int.fract z = z := Int.fract_eq_self.2 ⟨hz2.1.le, lt_of_le_of_ne hz2.2 h1⟩
          simp only [Set.mem_ofPred_eq, this] at hz
          exact ⟨hz.1, hz.2.le⟩
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      simp
    · rw [← Real.volume_Ioo]
      refine measure_mono ?_
      intro z hz
      have h0 : 0 < z := lt_of_le_of_lt ha hz.1
      have h1 : z < 1 := lt_of_lt_of_le hz.2 hb
      refine ⟨?_, h0, h1.le⟩
      have : Int.fract z = z := Int.fract_eq_self.2 ⟨h0.le, h1⟩
      simp only [Set.mem_ofPred_eq, this]
      exact ⟨hz.1.le, hz.2⟩
  let μs : ℕ → Measure UnitAddCircle := fun N =>
    ((N + 1 : ℕ) : ENNReal)⁻¹ • ∑ n ∈ Finset.range (N + 1), Measure.dirac ((y n : ℝ) : UnitAddCircle)
  have hprob : ∀ N, IsProbabilityMeasure (μs N) := by
    intro N
    constructor
    simp only [μs, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, smul_eq_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.succ_ne_zero N) (ENNReal.natCast_ne_top _)
  have hint : ∀ (N : ℕ) (g : UnitAddCircle → ℝ), Continuous g → ∫ t, g t ∂(μs N) =
      (∑ n ∈ Finset.range (N + 1), g (y n)) / ((N + 1 : ℕ) : ℝ) := by
    intro N g hg
    simp only [μs]
    rw [integral_smul_measure, integral_finsetSum_measure]
    · simp only [integral_dirac, div_eq_inv_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul]
    · intro n _
      exact integrable_dirac (by simp)
  let μp : ℕ → ProbabilityMeasure UnitAddCircle := fun N => ⟨μs N, hprob N⟩
  let μ0 : ProbabilityMeasure UnitAddCircle := ⟨AddCircle.haarAddCircle, inferInstance⟩
  have hweak : Tendsto μp atTop (𝓝 μ0) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h1 := weyl_cont y hy ⟨fun t => (f t : ℂ), by fun_prop⟩
    have h2 := (tendsto_add_atTop_iff_nat 1).2 h1
    have h3 := (Complex.continuous_re.tendsto _).comp h2
    simp only [ContinuousMap.coe_mk] at h3
    rw [integral_complex_ofReal, Complex.ofReal_re] at h3
    refine h3.congr fun N => ?_
    refine Eq.trans ?_ (hint N f f.continuous).symm
    simp only [Function.comp]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have h4 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak (E := S) hnull
  have h5 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h4
  simp only [μ0, ProbabilityMeasure.coe_mk] at h5
  rw [hmeas, ENNReal.toReal_ofReal (by linarith)] at h5
  refine (tendsto_add_atTop_iff_nat 1).1 (h5.congr fun N => ?_)
  simp only [Function.comp, μp, ProbabilityMeasure.coe_mk, μs, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  have h6 : ∀ n, (Measure.dirac ((y n : ℝ) : UnitAddCircle)) S =
      if Int.fract (y n) ∈ Set.Ico a b then 1 else 0 := by
    intro n
    have h7 : (Measure.dirac ((y n : ℝ) : UnitAddCircle)) S =
        S.indicator 1 ((y n : ℝ) : UnitAddCircle) := by
      refine Measure.dirac_apply _ _
    rw [h7, Set.indicator_apply]
    simp only [hS, coe_mem_image ha hb, Pi.one_apply]
  simp_rw [h6]
  rw [Finset.sum_boole, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_inv_mul]

lemma digit_val {c : ℕ} [NeZero c] (hc : 2 ≤ c) {x : ℝ} (hx : 0 ≤ x) (i k t : ℕ) (ht : t < k) :
    ((Real.digits x c (i + t) : Fin c) : ℕ) =
      ⌊Int.fract (x * (c : ℝ) ^ i) * (c : ℝ) ^ k⌋₊ / c ^ (k - 1 - t) % c := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  obtain ⟨j, rfl⟩ : ∃ j, k = t + 1 + j := ⟨k - (t + 1), by omega⟩
  have h1 : x * (c : ℝ) ^ (i + t + 1) =
      (Int.fract (x * (c : ℝ) ^ i) * (c : ℝ) ^ (t + 1 + j) +
        ((⌊x * (c : ℝ) ^ i⌋₊ * c ^ (t + 1 + j) : ℕ) : ℝ)) / ((c ^ j : ℕ) : ℝ) := by
    have h2 : ((⌊x * (c : ℝ) ^ i⌋₊ : ℕ) : ℝ) = (⌊x * (c : ℝ) ^ i⌋ : ℝ) :=
      natCast_floor_eq_intCast_floor (by positivity)
    push_cast
    rw [h2, ← add_mul, Int.fract_add_floor, eq_div_iff (by positivity)]
    ring
  have h3 : t + 1 + j - 1 - t = j := by omega
  rw [Real.digits, Fin.val_ofNat, h1, Nat.floor_div_natCast, h3, Nat.floor_add_natCast (by
    have := Int.fract_nonneg (x * (c : ℝ) ^ i); positivity)]
  have hcj : 0 < c ^ j := by have : 0 < c := by omega
                             positivity
  have h4 : ⌊x * (c : ℝ) ^ i⌋₊ * c ^ (t + 1 + j) = (⌊x * (c : ℝ) ^ i⌋₊ * c ^ t * c) * c ^ j := by ring
  rw [h4, Nat.add_mul_div_right _ _ hcj, Nat.add_mul_mod_self_right]

lemma word_iff {c k : ℕ} [NeZero c] (hc : 2 ≤ c) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) (w : Fin k → Fin c) :
    (∀ t : Fin k, Real.digits x c (i + t) = w t) ↔
      Int.fract (x * (c : ℝ) ^ i) ∈ Set.Ico
        (((finFunctionFinEquiv (w ∘ Fin.rev) : Fin (c ^ k)) : ℕ) / (c : ℝ) ^ k)
        ((((finFunctionFinEquiv (w ∘ Fin.rev) : Fin (c ^ k)) : ℕ) + 1) / (c : ℝ) ^ k) := by
  have hcp : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hck : (0 : ℝ) < (c : ℝ) ^ k := by positivity
  have hf0 := Int.fract_nonneg (x * (c : ℝ) ^ i)
  have hV : ⌊Int.fract (x * (c : ℝ) ^ i) * (c : ℝ) ^ k⌋₊ < c ^ k := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    have := Int.fract_lt_one (x * (c : ℝ) ^ i)
    nlinarith
  have h1 : (∀ t : Fin k, Real.digits x c (i + t) = w t) ↔
      finFunctionFinEquiv.symm ⟨_, hV⟩ = w ∘ Fin.rev := by
    constructor
    · intro h
      funext s
      have h2 := h (Fin.rev s)
      rw [Function.comp, ← h2]
      apply Fin.ext
      rw [digit_val hc hx i k _ (Fin.rev s).isLt, finFunctionFinEquiv_symm_apply_val]
      have : k - 1 - (Fin.rev s : ℕ) = s := by rw [Fin.val_rev]; omega
      rw [this]
    · intro h t
      have h2 := congrFun h (Fin.rev t)
      rw [Function.comp, Fin.rev_rev] at h2
      rw [← h2]
      apply Fin.ext
      rw [digit_val hc hx i k _ t.isLt, finFunctionFinEquiv_symm_apply_val]
      have : k - 1 - (t : ℕ) = (Fin.rev t : ℕ) := by rw [Fin.val_rev]; omega
      rw [this]
  rw [h1, Equiv.symm_apply_eq, Fin.ext_iff]
  simp only
  rw [Nat.floor_eq_iff (by positivity), Set.mem_Ico, div_le_iff₀ hck, lt_div_iff₀ hck]

/-- Modulus of the Fourier transform of the law of `X` at a natural number. -/
noncomputable def phi {B K : ℕ} [NeZero K] (h : K ≤ B) (u : ℕ) : ℝ :=
  ‖∫ ω, e ((u : ℝ) * X h ω) ∂(P K)‖

lemma phi_nonneg {B K : ℕ} [NeZero K] (h : K ≤ B) (u : ℕ) : 0 ≤ phi h u := norm_nonneg _

lemma norm_int_e_le_one {K : ℕ} [NeZero K] (f : (ℕ → Fin K) → ℝ) :
    ‖∫ ω, e (f ω) ∂(P K)‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := P K) (f := fun ω => e (f ω)) (C := 1)
    (ae_of_all _ fun ω => (norm_e _).le)
  simpa using this

lemma column {B K c p e₀ f t h₀ : ℕ} [NeZero K] (hKB : K ≤ B) (hBK : B ≤ K + 1) (hB4 : 4 ≤ B)
    (hp : p.Prime) (hpB : p ∣ B) (he : 1 ≤ e₀) (hce : c ^ e₀ = B ^ f * t) (hpt : ¬ p ∣ t)
    (ht : 2 ≤ t) (hc : 2 ≤ c) (hh : 1 ≤ h₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, 1 ≤ k → k < N →
      ∑ m ∈ Finset.range N, phi hKB (h₀ * (c ^ k - 1) * c ^ m) ^ 2 ≤
        C * (16 / 9 : ℝ) ^ Nat.log 2 N := by
  have hpf : Fact p.Prime := ⟨hp⟩
  set C0 : ℕ := h₀ * c ^ (2 * (p - 1)) * c ^ e₀ * t ^ (2 * (p - 1)) with hC0
  refine ⟨(e₀ * (4 * C0 + 1) : ℕ), by positivity, fun N k hk hkN => ?_⟩
  set ℓ := Nat.log 2 N with hℓ
  have hN0 : N ≠ 0 := by omega
  have hl1 : N < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hck : 1 < c ^ k := Nat.one_lt_pow (by omega) (by omega)
  have hv : p ^ padicValNat p (c ^ k - 1) ≤ c ^ (2 * (p - 1)) * k := by
    by_cases hpc : p ∣ c
    · have : ¬ p ∣ c ^ k - 1 := by
        intro h1
        have h2 : p ∣ c ^ k := hpc.trans (dvd_pow_self c (by omega))
        have h3 := Nat.dvd_sub h2 h1
        rw [Nat.sub_sub_self hck.le] at h3
        exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
      rw [padicValNat.eq_zero_of_not_dvd this, pow_zero]
      have : 0 < c ^ (2 * (p - 1)) * k := by
        have : 0 < c := by omega
        positivity
      omega
    · exact order_bound hp hc hpc hk
  have hrow : ∀ r ∈ Finset.range e₀, ∑ a ∈ Finset.range N,
      phi hKB (h₀ * (c ^ k - 1) * c ^ (r + e₀ * a)) ^ 2 ≤
        ((4 * C0 + 1 : ℕ) : ℝ) * (16 / 9 : ℝ) ^ ℓ := by
    intro r hr
    have hr' : r < e₀ := Finset.mem_range.1 hr
    set H := h₀ * (c ^ k - 1) * c ^ r with hH
    have hcr : c ^ r ≠ 0 := pow_ne_zero _ (by omega)
    have hhc : h₀ * (c ^ k - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hH0 : H ≠ 0 := Nat.mul_ne_zero hhc hcr
    have h1 : ∀ a ∈ Finset.range N, phi hKB (h₀ * (c ^ k - 1) * c ^ (r + e₀ * a)) ^ 2 ≤
        G B K (2 * ℓ) (H * t ^ a) := by
      intro a _
      have h2 : h₀ * (c ^ k - 1) * c ^ (r + e₀ * a) = B ^ (f * a) * (H * t ^ a) := by
        rw [hH, pow_add, pow_mul, hce, mul_pow, pow_mul]; ring
      rw [h2]
      exact phi_sq_bound hKB (by omega) _ _ _
    refine (Finset.sum_le_sum h1).trans ?_
    have hK1 : 1 ≤ K := by omega
    refine (orbit_sum hp hpB ht hpt hH0 hK1 hKB).trans ?_
    have hA : p ^ padicValNat p H ≤ h₀ * (c ^ (2 * (p - 1)) * k) * c ^ e₀ := by
      rw [hH, padicValNat.mul hhc hcr, padicValNat.mul (by omega) (by omega), pow_add, pow_add]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) hv) ?_
      exact (Nat.le_of_dvd (by omega) pow_padicValNat_dvd).trans
        (Nat.pow_le_pow_right (by omega) hr'.le)
    have hB' : p ^ padicValNat p H * t ^ (2 * (p - 1)) * N / p ^ (2 * ℓ) ≤ 4 * C0 := by
      refine Nat.div_le_of_le_mul ?_
      have h3 : N * N ≤ 4 * p ^ (2 * ℓ) := by
        calc N * N ≤ 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := Nat.mul_le_mul hl1.le hl1.le
          _ = 4 * 2 ^ (2 * ℓ) := by ring
          _ ≤ 4 * p ^ (2 * ℓ) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _)
      calc p ^ padicValNat p H * t ^ (2 * (p - 1)) * N
          ≤ h₀ * (c ^ (2 * (p - 1)) * k) * c ^ e₀ * t ^ (2 * (p - 1)) * N :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)
        _ = C0 * (k * N) := by rw [hC0]; ring
        _ ≤ C0 * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hkN.le)
        _ ≤ C0 * (4 * p ^ (2 * ℓ)) := Nat.mul_le_mul_left _ h3
        _ = p ^ (2 * ℓ) * (4 * C0) := by ring
    have hKr : (3 : ℝ) ≤ K := by exact_mod_cast (by omega : 3 ≤ K)
    have hBr : (B : ℝ) ≤ K + 1 := by exact_mod_cast hBK
    have hq : ((B : ℝ) / K) ^ (2 * ℓ) ≤ (16 / 9 : ℝ) ^ ℓ := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h4 : (B : ℝ) / K ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc ((B : ℝ) / K) ^ 2 ≤ (4 / 3) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
        _ = 16 / 9 := by norm_num
    refine mul_le_mul ?_ hq (by positivity) (by positivity)
    exact_mod_cast Nat.add_le_add_right hB' 1
  calc ∑ m ∈ Finset.range N, phi hKB (h₀ * (c ^ k - 1) * c ^ m) ^ 2
      ≤ ∑ m ∈ Finset.range (e₀ * N), phi hKB (h₀ * (c ^ k - 1) * c ^ m) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_mul_of_pos_left _ (by omega))) fun _ _ _ => by positivity
    _ = ∑ r ∈ Finset.range e₀, ∑ a ∈ Finset.range N,
          phi hKB (h₀ * (c ^ k - 1) * c ^ (r + e₀ * a)) ^ 2 := by
        rw [sum_range_mul', Finset.sum_comm]
    _ ≤ ∑ r ∈ Finset.range e₀, ((4 * C0 + 1 : ℕ) : ℝ) * (16 / 9 : ℝ) ^ ℓ :=
        Finset.sum_le_sum hrow
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma triangle_sum (N : ℕ) (Ψ : ℕ → ℕ → ℝ) (hΨ : ∀ k m, 0 ≤ Ψ k m) :
    ∑ m' ∈ Finset.range N, ∑ m ∈ Finset.range N, (if m' < m then Ψ (m - m') m' else 0) ≤
      ∑ q ∈ Finset.range N ×ˢ Finset.Ico 1 N, Ψ q.2 q.1 := by
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun m' _ => ?_
  rw [← Finset.sum_filter]
  have h1 : ∑ m ∈ (Finset.range N).filter (fun m => m' < m), Ψ (m - m') m' =
      ∑ k ∈ ((Finset.range N).filter (fun m => m' < m)).image (fun m => m - m'), Ψ k m' := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    have h2 := (Finset.mem_filter.1 ha).2
    have h3 := (Finset.mem_filter.1 hb).2
    simp only at hab
    omega
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hΨ _ _
  intro k hk
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
  have h2 := Finset.mem_filter.1 hm
  have h3 := Finset.mem_range.1 h2.1
  rw [Finset.mem_Ico]
  omega

lemma second_moment {B K c h₀ : ℕ} [NeZero K] (hKB : K ≤ B) (hc : 2 ≤ c) (N : ℕ) :
    ∫ ω, ‖∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))‖ ^ 2 ∂(P K) ≤
      N + 2 * ∑ q ∈ Finset.range N ×ˢ Finset.Ico 1 N, phi hKB (h₀ * (c ^ q.2 - 1) * c ^ q.1) := by
  have h1 : ∀ ω, ((‖∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m' ∈ Finset.range N, ∑ m ∈ Finset.range N,
        e (((h₀ : ℝ) * (c : ℝ) ^ m - (h₀ : ℝ) * (c : ℝ) ^ m') * X hKB ω) := by
    intro ω
    have h2 := Complex.mul_conj (∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m)))
    rw [Complex.normSq_eq_norm_sq] at h2
    rw [← h2, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
    rw [conj_e, ← e_add]
    congr 1
    ring
  have hXc := continuous_X hKB
  have h3 : ((∫ ω, ‖∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))‖ ^ 2 ∂(P K) : ℝ) : ℂ)
      = ∑ m' ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ∫ ω, e (((h₀ : ℝ) * (c : ℝ) ^ m - (h₀ : ℝ) * (c : ℝ) ^ m') * X hKB ω) ∂(P K) := by
    rw [← integral_complex_ofReal]
    simp_rw [h1]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun m' _ => ?_
      rw [integral_finsetSum]
      intro m _
      exact integrable_e (by fun_prop)
    · intro m' _
      refine integrable_finsetSum _ fun m _ => ?_
      exact integrable_e (by fun_prop)
  set Ψ : ℕ → ℕ → ℝ := fun k m => phi hKB (h₀ * (c ^ k - 1) * c ^ m) with hΨ
  have hΨ0 : ∀ k m, 0 ≤ Ψ k m := fun k m => phi_nonneg _ _
  have hF : ∀ m m', m' < m →
      ‖∫ ω, e (((h₀ : ℝ) * (c : ℝ) ^ m - (h₀ : ℝ) * (c : ℝ) ^ m') * X hKB ω) ∂(P K)‖ =
        Ψ (m - m') m' := by
    intro m m' h
    obtain ⟨k, rfl⟩ : ∃ k, m = m' + k := ⟨m - m', by omega⟩
    rw [Nat.add_sub_cancel_left, hΨ]
    simp only [phi]
    congr 2
    funext ω
    congr 2
    have : 1 ≤ c ^ k := Nat.one_le_pow _ _ (by omega)
    push_cast [this]
    ring
  have hF' : ∀ m m', m < m' →
      ‖∫ ω, e (((h₀ : ℝ) * (c : ℝ) ^ m - (h₀ : ℝ) * (c : ℝ) ^ m') * X hKB ω) ∂(P K)‖ =
        Ψ (m' - m) m := by
    intro m m' h
    rw [← hF m' m h, ← Complex.norm_conj, ← integral_conj]
    congr 2
    funext ω
    rw [conj_e]
    congr 1
    ring
  have h4 : ∀ m' ∈ Finset.range N, ∀ m ∈ Finset.range N,
      ‖∫ ω, e (((h₀ : ℝ) * (c : ℝ) ^ m - (h₀ : ℝ) * (c : ℝ) ^ m') * X hKB ω) ∂(P K)‖ ≤
      (if m' = m then 1 else 0) + (if m' < m then Ψ (m - m') m' else 0) +
        (if m < m' then Ψ (m' - m) m else 0) := by
    intro m' _ m _
    rcases lt_trichotomy m m' with h | h | h
    · rw [hF' m m' h]
      simp [h, h.not_gt, h.ne']
    · subst h
      simp [norm_e]
    · rw [hF m m' h]
      simp [h, h.not_gt, h.ne]
  have h5 : ∫ ω, ‖∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))‖ ^ 2 ∂(P K) ≤
      ∑ m' ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((if m' = m then 1 else 0) + (if m' < m then Ψ (m - m') m' else 0) +
        (if m < m' then Ψ (m' - m) m else 0)) := by
    have h6 : ∫ ω, ‖∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))‖ ^ 2 ∂(P K) =
        ‖((∫ ω, ‖∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))‖ ^ 2 ∂(P K) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      exact integral_nonneg fun ω => by positivity
    rw [h6, h3]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' hm' => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => h4 m' hm' m hm)
  refine h5.trans ?_
  simp_rw [Finset.sum_add_distrib]
  have h7 := triangle_sum N Ψ hΨ0
  have h8 : ∑ m' ∈ Finset.range N, ∑ m ∈ Finset.range N, (if m < m' then Ψ (m' - m) m else 0) =
      ∑ m' ∈ Finset.range N, ∑ m ∈ Finset.range N, (if m' < m then Ψ (m - m') m' else 0) :=
    Finset.sum_comm
  have h9 : ∑ m' ∈ Finset.range N, ∑ m ∈ Finset.range N, (if m' = m then (1 : ℝ) else 0) = N := by
    rw [Finset.sum_congr rfl (fun m' hm' => by
      rw [Finset.sum_ite_eq, if_pos hm'])]
    simp
  rw [h8, h9]
  linarith

lemma normalized {B K c p e₀ f t h₀ : ℕ} [NeZero K] (hKB : K ≤ B) (hBK : B ≤ K + 1) (hB4 : 4 ≤ B)
    (hp : p.Prime) (hpB : p ∣ B) (he : 1 ≤ e₀) (hce : c ^ e₀ = B ^ f * t) (hpt : ¬ p ∣ t)
    (ht : 2 ≤ t) (hc : 2 ≤ c) (hh : 1 ≤ h₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ‖(∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))) / N‖ ^ 2 ∂(P K) ≤
        D * (19 / 20 : ℝ) ^ Nat.log 2 N := by
  obtain ⟨C, hC, hcol⟩ := column hKB hBK hB4 hp hpB he hce hpt ht hc hh
  refine ⟨1 + 2 * √C, by positivity, fun N hN => ?_⟩
  set ℓ := Nat.log 2 N with hℓ
  have hl0 : 2 ^ ℓ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hl0' : (2 : ℝ) ^ ℓ ≤ N := by exact_mod_cast hl0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 := second_moment (h₀ := h₀) hKB hc N
  set T := ∑ q ∈ Finset.range N ×ˢ Finset.Ico 1 N, phi hKB (h₀ * (c ^ q.2 - 1) * c ^ q.1) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => phi_nonneg _ _
  have hT2 : T ^ 2 ≤ (N : ℝ) ^ 3 * (C * (16 / 9 : ℝ) ^ ℓ) := by
    have h2 : T ^ 2 ≤ ((Finset.range N ×ˢ Finset.Ico 1 N).card : ℝ) *
        ∑ q ∈ Finset.range N ×ˢ Finset.Ico 1 N,
          phi hKB (h₀ * (c ^ q.2 - 1) * c ^ q.1) ^ 2 := sq_sum_le_card_mul_sum_sq
    have h3 : ∑ q ∈ Finset.range N ×ˢ Finset.Ico 1 N,
          phi hKB (h₀ * (c ^ q.2 - 1) * c ^ q.1) ^ 2 ≤ N * (C * (16 / 9 : ℝ) ^ ℓ) := by
      rw [Finset.sum_product_right]
      refine (Finset.sum_le_sum fun k hk => hcol N k (Finset.mem_Ico.1 hk).1
        (Finset.mem_Ico.1 hk).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.sub_le _ _
    have h4 : ((Finset.range N ×ˢ Finset.Ico 1 N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [Finset.card_product, Finset.card_range, Nat.card_Ico]
      have : N * (N - 1) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast this
    calc T ^ 2 ≤ _ := h2
      _ ≤ (N : ℝ) ^ 2 * (N * (C * (16 / 9 : ℝ) ^ ℓ)) := by
        refine mul_le_mul h4 h3 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  have hρ : (16 / 9 : ℝ) ^ ℓ ≤ N * ((19 / 20 : ℝ) ^ ℓ) ^ 2 := by
    calc (16 / 9 : ℝ) ^ ℓ ≤ (2 * (19 / 20) ^ 2 : ℝ) ^ ℓ :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ ℓ * ((19 / 20 : ℝ) ^ ℓ) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 ℓ]
      _ ≤ _ := by gcongr
  have hT3 : T ≤ √C * ((N : ℝ) ^ 2 * (19 / 20 : ℝ) ^ ℓ) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine hT2.trans ?_
    rw [mul_pow, Real.sq_sqrt hC]
    calc (N : ℝ) ^ 3 * (C * (16 / 9 : ℝ) ^ ℓ) ≤ (N : ℝ) ^ 3 * (C * (N * ((19 / 20 : ℝ) ^ ℓ) ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hN1 : (N : ℝ) ≤ (N : ℝ) ^ 2 * (19 / 20 : ℝ) ^ ℓ := by
    have h5 : (1 : ℝ) ≤ N * (19 / 20 : ℝ) ^ ℓ := by
      calc (1 : ℝ) ≤ (2 * (19 / 20) : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
        _ = 2 ^ ℓ * (19 / 20 : ℝ) ^ ℓ := mul_pow _ _ _
        _ ≤ _ := by gcongr
    nlinarith
  have h6 : ∀ ω, ‖(∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))) / N‖ ^ 2 =
      ‖∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))‖ ^ 2 / (N : ℝ) ^ 2 := by
    intro ω
    rw [norm_div, div_pow, Complex.norm_natCast]
  simp_rw [h6]
  rw [integral_div, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h1
    _ ≤ (N : ℝ) ^ 2 * (19 / 20 : ℝ) ^ ℓ + 2 * (√C * ((N : ℝ) ^ 2 * (19 / 20 : ℝ) ^ ℓ)) := by
      linarith
    _ = _ := by ring

/-- The ratios `2 ^ (1 / (k + 1))` of the geometric subsequences. -/
noncomputable def rat (k : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (k + 1))

lemma one_lt_rat (k : ℕ) : 1 < rat k := Real.one_lt_rpow (by norm_num) (by positivity)

lemma tendsto_rat : Tendsto rat atTop (𝓝 1) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := (Real.continuous_const_rpow (a := 2) (by norm_num)).tendsto 0 |>.comp h
  rw [Real.rpow_zero] at h2
  exact h2

lemma rat_pow (k : ℕ) : rat k ^ (k + 1) = 2 := by
  rw [rat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have : (1 : ℝ) / (k + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [this, Real.rpow_one]

lemma summable_log (k : ℕ) : Summable fun n : ℕ => (19 / 20 : ℝ) ^ Nat.log 2 ⌊rat k ^ n⌋₊ := by
  set σ : ℝ := (19 / 20 : ℝ) ^ ((1 : ℝ) / (k + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hσp : σ ^ (k + 1) = 19 / 20 := by
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (1 : ℝ) / (k + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one hσ0.le hσ1).mul_left (σ ^ (k + 1))⁻¹)
  have h1 : n / (k + 1) ≤ Nat.log 2 ⌊rat k ^ n⌋₊ := by
    have h2 : 2 ^ (n / (k + 1)) ≤ ⌊rat k ^ n⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      rw [← rat_pow k, ← pow_mul]
      exact pow_le_pow_right₀ (one_lt_rat k).le (Nat.mul_div_le n (k + 1))
    exact Nat.le_log_of_pow_le (by norm_num) h2
  have h3 : n ≤ (k + 1) * (n / (k + 1)) + (k + 1) := by
    have := Nat.div_add_mod n (k + 1)
    have := Nat.mod_lt n (show 0 < k + 1 by omega)
    omega
  calc (19 / 20 : ℝ) ^ Nat.log 2 ⌊rat k ^ n⌋₊ ≤ (19 / 20 : ℝ) ^ (n / (k + 1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    _ = (σ ^ (k + 1))⁻¹ * σ ^ ((k + 1) * (n / (k + 1)) + (k + 1)) := by
        rw [pow_add σ ((k + 1) * (n / (k + 1))) (k + 1), pow_mul, hσp]; field_simp
    _ ≤ (σ ^ (k + 1))⁻¹ * σ ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_of_le_one hσ0.le hσ1.le h3

lemma ae_tendsto_zero {K : ℕ} [NeZero K] (F : ℕ → (ℕ → Fin K) → ℝ) (hF : ∀ n, Continuous (F n))
    (h0 : ∀ n ω, 0 ≤ F n ω) (g : ℕ → ℝ) (hg : Summable g) (hfg : ∀ n, ∫ ω, F n ω ∂(P K) ≤ g n) :
    ∀ᵐ ω ∂(P K), Tendsto (fun n => F n ω) atTop (𝓝 0) := by
  have hint : ∀ n, Integrable (F n) (P K) := fun n =>
    (hF n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg0 : ∀ n, 0 ≤ g n := fun n => (integral_nonneg (h0 n)).trans (hfg n)
  have h1 : ∫⁻ ω, ∑' n, ENNReal.ofReal (F n ω) ∂(P K) ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hF n).measurable.ennreal_ofReal.aemeasurable]
    have h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (F n ω) ∂(P K) ≤ ENNReal.ofReal (g n) := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ (h0 n))]
      exact ENNReal.ofReal_le_ofReal (hfg n)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    exact hg.tsum_ofReal_ne_top
  have h3 := ae_lt_top' (Measurable.tsum
    fun n => (hF n).measurable.ennreal_ofReal).aemeasurable h1
  filter_upwards [h3] with ω hω
  have h4 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
  refine h5.congr fun n => ?_
  simp [ENNReal.toReal_ofReal (h0 n ω)]

lemma fill (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    (h : ∀ k, Tendsto (fun n : ℕ => ‖(∑ m ∈ Finset.range ⌊rat k ^ n⌋₊, z m) /
      (⌊rat k ^ n⌋₊ : ℂ)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, z m) / (N : ℂ)) atTop (𝓝 0) := by
  have h' : ∀ k, Tendsto (fun n : ℕ => (∑ m ∈ Finset.range ⌊rat k ^ n⌋₊, z m) /
      (⌊rat k ^ n⌋₊ : ℂ)) atTop (𝓝 0) := by
    intro k
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (h k)
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hpos : ∀ k n : ℕ, (0 : ℝ) < ⌊rat k ^ n⌋₊ := fun k n => by
    exact_mod_cast Nat.floor_pos.2 (one_le_pow₀ (one_lt_rat k).le)
  have part : ∀ L : ℂ →L[ℝ] ℝ, (∀ w, |L w| ≤ ‖w‖) →
      Tendsto (fun N : ℕ => L ((∑ m ∈ Finset.range N, z m) / (N : ℂ))) atTop (𝓝 0) := by
    intro L hL
    have hdiv : ∀ (w : ℂ) (N : ℕ), L (w / (N : ℂ)) = L w / N := by
      intro w N
      have : w / (N : ℂ) = ((N : ℝ)⁻¹) • w := by
        rw [Complex.real_smul]; push_cast; rw [div_eq_inv_mul]
      rw [this, map_smul, smul_eq_mul, div_eq_inv_mul]
    have h2 := tendsto_div_of_monotone_of_tendsto_div_floor_pow
      (fun N => L (∑ m ∈ Finset.range N, z m) + N) 1
      (by
        refine monotone_nat_of_le_succ fun N => ?_
        rw [Finset.sum_range_succ, map_add]
        have := (abs_le.1 ((hL (z N)).trans (hz N))).1
        push_cast
        linarith)
      rat one_lt_rat tendsto_rat
      (by
        intro k
        have h3 := ((L.continuous.tendsto 0).comp (h' k)).add_const 1
        rw [map_zero, zero_add] at h3
        refine h3.congr fun n => ?_
        simp only [Function.comp]
        rw [hdiv, add_div, div_self (hpos k n).ne'])
    have h4 := h2.sub_const 1
    rw [sub_self] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [hdiv, add_div, div_self this, add_sub_cancel_right]
  have hre := part Complex.reCLM (fun w => Complex.abs_re_le_norm w)
  have him := part Complex.imCLM (fun w => Complex.abs_im_le_norm w)
  have h5 := (Complex.continuous_ofReal.tendsto 0 |>.comp hre).add
    ((Complex.continuous_ofReal.tendsto 0 |>.comp him).mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h5
  refine h5.congr fun N => ?_
  exact Complex.re_add_im _

lemma ae_weyl {B K c h₀ : ℕ} [NeZero K] (hKB : K ≤ B) (hBK : B ≤ K + 1) (hB4 : 4 ≤ B)
    (hc : 2 ≤ c) (hind : ∀ m n, 1 ≤ m → c ^ m ≠ B ^ n) (hh : 1 ≤ h₀) :
    ∀ᵐ ω ∂(P K), Tendsto (fun N : ℕ =>
      (∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))) / (N : ℂ)) atTop (𝓝 0) := by
  obtain ⟨p, e₀, f, t, hp, hpB, he, hce, hpt, ht⟩ := decomp (by omega) hc hind
  obtain ⟨D, hD, hbound⟩ := normalized (h₀ := h₀) hKB hBK hB4 hp hpB he hce hpt ht hc hh
  have h1 : ∀ᵐ ω ∂(P K), ∀ k : ℕ, Tendsto (fun n : ℕ => ‖(∑ m ∈ Finset.range ⌊rat k ^ n⌋₊,
      e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))) / (⌊rat k ^ n⌋₊ : ℂ)‖ ^ 2) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    have hXc := continuous_X hKB
    refine ae_tendsto_zero (fun n ω => ‖(∑ m ∈ Finset.range ⌊rat k ^ n⌋₊,
      e ((h₀ : ℝ) * (X hKB ω * (c : ℝ) ^ m))) / (⌊rat k ^ n⌋₊ : ℂ)‖ ^ 2) ?_
      (fun _ _ => by positivity) _ ((summable_log k).mul_left D) ?_
    · intro n
      refine Continuous.pow (Continuous.norm (Continuous.div_const ?_ _)) 2
      refine continuous_finsetSum _ fun m _ => ?_
      exact continuous_e.comp (by fun_prop)
    · intro n
      exact hbound _ (Nat.floor_pos.2 (one_le_pow₀ (one_lt_rat k).le))
  filter_upwards [h1] with ω hω
  exact fill _ (fun n => (norm_e _).le) hω

lemma X_nonneg {B K : ℕ} (h : K ≤ B) (ω : ℕ → Fin K) : 0 ≤ X h ω := Real.ofDigits_nonneg _

lemma X_le {B K : ℕ} (h : K ≤ B) (hKB : K + 1 ≤ B) (ω : ℕ → Fin K) : X h ω ≤ 1 - 1 / B := by
  have hB : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have h1 := Real.ofDigits_eq_sum_add_ofDigits (fun i => Fin.castLE h (ω i)) 1
  have h2 := Real.ofDigits_le_one (fun i => Fin.castLE h (ω (i + 1)))
  have h3 : ((ω 0 : Fin K) : ℕ) + 2 ≤ B := by have := (ω 0).isLt; omega
  have h4 : (((ω 0 : Fin K) : ℕ) : ℝ) + 2 ≤ B := by exact_mod_cast h3
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, Fin.val_castLE, zero_add, pow_one] at h1
  have h5 : X h ω = ((((ω 0 : Fin K) : ℕ) : ℝ) +
      Real.ofDigits (fun i => Fin.castLE h (ω (i + 1)))) / B := by
    unfold X; rw [h1]; ring
  have h6 : (1 : ℝ) - 1 / B = (B - 1) / B := by field_simp
  rw [h5, h6]
  gcongr
  linarith

lemma fract_X {B K : ℕ} (h : K ≤ B) (hKB : K + 1 ≤ B) (ω : ℕ → Fin K) (j : ℕ) :
    Int.fract (X h ω * (B : ℝ) ^ j) ≤ 1 - 1 / B := by
  have hB : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have h1 := Real.ofDigits_eq_sum_add_ofDigits (fun i => Fin.castLE h (ω i)) j
  have h2 : X h ω * (B : ℝ) ^ j = X h (fun i => ω (i + j)) +
      ((∑ i ∈ Finset.range j, ((ω i : Fin K) : ℕ) * B ^ (j - (i + 1)) : ℕ) : ℝ) := by
    unfold X
    rw [h1, add_mul, Finset.sum_mul, add_comm]
    congr 1
    · field_simp
    · push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨l, rfl⟩ : ∃ l, j = i + 1 + l := ⟨j - (i + 1), by have := Finset.mem_range.1 hi; omega⟩
      simp only [Real.ofDigitsTerm, Fin.val_castLE]
      rw [Nat.add_sub_cancel_left, pow_add _ (i + 1) l]
      field_simp
  have h3 := X_le h hKB (fun i => ω (i + j))
  have h4 := X_nonneg h (fun i => ω (i + j))
  rw [h2, Int.fract_add_natCast, Int.fract_eq_self.2 ⟨h4, by
    have : (0 : ℝ) < 1 / B := by positivity
    linarith⟩]
  exact h3

lemma indep_of_not_pow {b c : ℕ} (hb : 2 ≤ b) (hb' : ∀ a k : ℕ, b = a ^ k → k = 1) (hc : 2 ≤ c)
    (hcb : ¬ ∃ n : ℕ, 1 ≤ n ∧ c = b ^ n) (m n : ℕ) (hm : 1 ≤ m) : c ^ m ≠ (b ^ 2) ^ n := by
  intro h
  rw [← pow_mul] at h
  obtain ⟨d, h1, h2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega : m ≠ 0)) h
  have h3 := hb' _ _ h2
  rw [h3, pow_one] at h2
  subst h2
  refine hcb ⟨_, ?_, h1⟩
  by_contra h4
  have h5 : 2 * n / Nat.gcd m (2 * n) = 0 := Nat.eq_zero_of_not_pos h4
  rw [h5, pow_zero] at h1
  omega

lemma not_normal {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (hfr : ∀ j : ℕ, Int.fract (x * ((b ^ 2 : ℕ) : ℝ) ^ j) ≤ 1 - 1 / ((b ^ 2 : ℕ) : ℝ))
    [NeZero (b ^ n)] : ¬ OMA.S_mo_485549_c2.IsNormalIn (b ^ n) x := by
  intro hnorm
  set c := b ^ n with hc
  have hbc : b ≤ c := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ n := Nat.pow_le_pow_right (by omega) hn
  have hc2 : 2 ≤ c := hb.trans hbc
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h1 := hnorm 4 (fun _ => ⟨c - 1, by omega⟩)
  have h2 : ∀ i : ℕ, ¬ ∀ t : Fin 4, Real.digits x c (i + t) = (⟨c - 1, by omega⟩ : Fin c) := by
    intro i h
    have h3 := ((word_iff hc2 hx i (fun _ => ⟨c - 1, by omega⟩)).1 h).1
    have hW : (((finFunctionFinEquiv ((fun _ : Fin 4 => (⟨c - 1, by omega⟩ : Fin c)) ∘ Fin.rev) :
        Fin (c ^ 4)) : ℕ) : ℝ) = (c : ℝ) ^ 4 - 1 := by
      have : ((finFunctionFinEquiv ((fun _ : Fin 4 => (⟨c - 1, by omega⟩ : Fin c)) ∘ Fin.rev) :
        Fin (c ^ 4)) : ℕ) + 1 = c ^ 4 := by
        rw [finFunctionFinEquiv_apply, Fin.sum_univ_four]
        obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        simp only [Function.comp, hd, Nat.add_sub_cancel]
        simp
        ring
      have h4 : (((finFunctionFinEquiv ((fun _ : Fin 4 => (⟨c - 1, by omega⟩ : Fin c)) ∘ Fin.rev) :
        Fin (c ^ 4)) : ℕ) : ℝ) + 1 = (c : ℝ) ^ 4 := by exact_mod_cast this
      linarith
    rw [hW, sub_div, div_self (by positivity)] at h3
    obtain ⟨m, j, hm1, hmb, hmj⟩ : ∃ m j : ℕ, 1 ≤ m ∧ m ≤ b ∧ m * c ^ i = (b ^ 2) ^ j := by
      rcases Nat.even_or_odd' (n * i) with ⟨j, hj | hj⟩
      · exact ⟨1, j, le_rfl, by omega, by rw [one_mul, hc, ← pow_mul, ← pow_mul, hj]⟩
      · refine ⟨b, j + 1, by omega, le_rfl, ?_⟩
        rw [hc, ← pow_mul, ← pow_mul, hj]; ring
    have hmpos : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmb' : (m : ℝ) ≤ b := by exact_mod_cast hmb
    have hbc' : (b : ℝ) ≤ c := by exact_mod_cast hbc
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hbig : (b : ℝ) * (b : ℝ) ^ 2 < (c : ℝ) ^ 4 := by
      calc (b : ℝ) * (b : ℝ) ^ 2 < (b : ℝ) ^ 4 := by nlinarith [pow_pos hbpos 3]
        _ ≤ (c : ℝ) ^ 4 := pow_le_pow_left₀ hbpos.le hbc' 4
    have h5 := hfr j
    set y := Int.fract (x * (c : ℝ) ^ i) with hy
    have hy1 : y < 1 := Int.fract_lt_one _
    have h6 : x * ((b ^ 2 : ℕ) : ℝ) ^ j = (m * y - (m - 1)) +
        (((m : ℤ) * ⌊x * (c : ℝ) ^ i⌋ + ((m : ℤ) - 1) : ℤ) : ℝ) := by
      have h7 : ((b ^ 2 : ℕ) : ℝ) ^ j = m * (c : ℝ) ^ i := by exact_mod_cast hmj.symm
      have h8 := Int.fract_add_floor (x * (c : ℝ) ^ i)
      rw [h7]
      push_cast
      calc x * (m * (c : ℝ) ^ i) = m * (x * (c : ℝ) ^ i) := by ring
        _ = m * (Int.fract (x * (c : ℝ) ^ i) + ⌊x * (c : ℝ) ^ i⌋) := by rw [h8]
        _ = _ := by rw [← hy]; ring
    have h9 : (m : ℝ) * (1 / (c : ℝ) ^ 4) < 1 / ((b ^ 2 : ℕ) : ℝ) := by
      push_cast
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      refine lt_of_le_of_lt ?_ hbig
      gcongr
    have h10 : 1 / ((b ^ 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      nlinarith
    have h11 : (m : ℝ) * (1 - 1 / (c : ℝ) ^ 4) ≤ m * y :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h12 : (m : ℝ) * y < m * 1 := mul_lt_mul_of_pos_left hy1 (by linarith)
    rw [h6, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩] at h5
    linarith
  have h3 : ∀ N : ℕ, (((Finset.range N).filter fun i => ∀ t : Fin 4,
      Real.digits x c (i + t) = (⟨c - 1, by omega⟩ : Fin c)).card : ℝ) / N = 0 := by
    intro N
    rw [Finset.filter_false_of_mem fun i _ => h2 i]
    simp
  have h4 := tendsto_nhds_unique (h1.congr h3) tendsto_const_nhds
  have : (0 : ℝ) < 1 / (c : ℝ) ^ 4 := by positivity
  linarith

lemma normal_of_weyl {c : ℕ} [NeZero c] (hc : 2 ≤ c) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ h₀ : ℕ, 1 ≤ h₀ → Tendsto (fun N : ℕ =>
      (∑ m ∈ Finset.range N, e ((h₀ : ℝ) * (x * (c : ℝ) ^ m))) / (N : ℂ)) atTop (𝓝 0)) :
    OMA.S_mo_485549_c2.IsNormalIn c x := by
  intro k w
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  simp_rw [word_iff hc hx]
  set W : Fin (c ^ k) := finFunctionFinEquiv (w ∘ Fin.rev)
  have hW : ((W : ℕ) : ℝ) + 1 ≤ (c : ℝ) ^ k := by exact_mod_cast W.isLt
  have h1 := weyl_interval (fun n => x * (c : ℝ) ^ n) h
    (a := ((W : ℕ) : ℝ) / (c : ℝ) ^ k) (b := (((W : ℕ) : ℝ) + 1) / (c : ℝ) ^ k)
    (by positivity) (by gcongr; linarith) (by rw [div_le_one (by positivity)]; exact hW)
  have h2 : (((W : ℕ) : ℝ) + 1) / (c : ℝ) ^ k - ((W : ℕ) : ℝ) / (c : ℝ) ^ k = 1 / (c : ℝ) ^ k := by
    ring
  rwa [h2] at h1

end CS

theorem OMA.solution : type_of% @OMA.S_mo_485549_c2.main := by
  intro b hb hb'
  have hb4 : 4 ≤ b ^ 2 := by nlinarith
  have hne : NeZero (b ^ 2 - 1) := ⟨by omega⟩
  have hKB : b ^ 2 - 1 ≤ b ^ 2 := Nat.sub_le _ _
  have hae : ∀ᵐ ω ∂(CS.P (b ^ 2 - 1)), ∀ c h₀ : ℕ,
      (2 ≤ c ∧ (¬ ∃ n : ℕ, 1 ≤ n ∧ c = b ^ n) ∧ 1 ≤ h₀) →
      Filter.Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N,
        CS.e ((h₀ : ℝ) * (CS.X hKB ω * (c : ℝ) ^ m))) / (N : ℂ)) Filter.atTop (nhds 0) := by
    rw [MeasureTheory.ae_all_iff]
    intro c
    rw [MeasureTheory.ae_all_iff]
    intro h₀
    by_cases hyp : 2 ≤ c ∧ (¬ ∃ n : ℕ, 1 ≤ n ∧ c = b ^ n) ∧ 1 ≤ h₀
    · filter_upwards [CS.ae_weyl (c := c) (h₀ := h₀) hKB (by omega) hb4 hyp.1
        (CS.indep_of_not_pow hb hb' hyp.1 hyp.2.1) hyp.2.2] with ω hω _
      exact hω
    · exact MeasureTheory.ae_of_all _ fun ω h => absurd h hyp
  obtain ⟨ω, hω⟩ := hae.exists
  have hx0 := CS.X_nonneg hKB ω
  refine ⟨CS.X hKB ω, ⟨hx0, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt (CS.X_le hKB (by omega) ω) ?_
    have : (0 : ℝ) < ((b ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b ^ 2)
    have : (0 : ℝ) < 1 / ((b ^ 2 : ℕ) : ℝ) := by positivity
    linarith
  · intro c hc0 hc
    constructor
    · rintro hnorm ⟨n, hn, rfl⟩
      exact CS.not_normal hb hn hx0 (fun j => CS.fract_X hKB (by omega) ω j) hnorm
    · intro hcb
      exact CS.normal_of_weyl hc hx0 fun h₀ hh => hω c h₀ ⟨hc, hcb, hh⟩
