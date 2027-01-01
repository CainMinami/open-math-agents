import OMAStatements.S_oeis_a332759_c2

/-! The proof of the sharp constants below (everything up to `parent_main`) is the merged parent
proof `proofs/oeis-a332759.lean` on upstream main, copied with credit to its authors; only its
namespace was renamed and its final theorem became `parent_main`. The counting clause follows. -/

namespace A332759C2Proof

open OMA.S_oeis_a332759_c2

noncomputable def d (n : ℕ) : ℝ := (2 ^ (2 ^ n - 1) : ℕ) / (b n : ℝ) ^ 2

noncomputable def q (n : ℕ) : ℝ := (∏ i ∈ Finset.range n, (b i : ℝ)) / b n

lemma b_pos (n : ℕ) : 0 < (b n : ℝ) := by
  cases n with
  | zero => norm_num [b]
  | succ n =>
    rw [b]
    push_cast
    positivity

lemma d_pos (n : ℕ) : 0 < d n := by
  unfold d
  have := b_pos n
  positivity

lemma b_succ_real (n : ℕ) : (b (n+1) : ℝ) = (b n : ℝ)^2*(1+d n) := by
  have hb := (b_pos n).ne'
  rw [b]
  push_cast
  unfold d
  push_cast
  field_simp

lemma d_succ (n : ℕ) : d (n+1) = 2*(d n)^2/(1+d n)^2 := by
  have hb := (b_pos n).ne'
  have hd : 1 + d n ≠ 0 := by linarith [d_pos n]
  have hpow : 2 ^ (n + 1) - 1 = (2^n - 1) + (2^n - 1) + 1 := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^n := pow_pos (by decide) n
    omega
  change ((2 ^ (2 ^ (n+1) - 1) : ℕ) : ℝ) / (b (n+1) : ℝ)^2 = _
  rw [b_succ_real, hpow]
  push_cast
  rw [pow_add, pow_add]
  have hx : (2:ℝ)^(2^n-1) = (b n : ℝ)^2 * d n := by
    unfold d
    push_cast
    field_simp
  rw [hx]
  field_simp

lemma d_half (n : ℕ) : d (n+1) ≤ d n / 2 := by
  rw [d_succ, div_le_iff₀ (sq_pos_of_pos (by linarith [d_pos n] : 0 < 1+d n))]
  nlinarith [mul_nonneg (d_pos n).le (sq_nonneg (1-d n))]

lemma d_tendsto : Filter.Tendsto d Filter.atTop (nhds 0) := by
  have upper (n : ℕ) : d n ≤ (1/2:ℝ)^n := by
    induction n with
    | zero => norm_num [d, b]
    | succ n ih => rw [pow_succ]; linarith [d_half n]
  exact squeeze_zero (fun n => (d_pos n).le) upper
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end A332759C2Proof

namespace A332759C2Proof

open OMA.S_oeis_a332759_c2 Filter

lemma growth_constant : ∃ C : ℝ, 0 < C ∧
    (∀ n : ℕ, (b n : ℝ) < C ^ (2 ^ n : ℕ) ∧
      C ^ (2 ^ n : ℕ) ≤ (b n : ℝ) * (1 + d n)) ∧
    Tendsto (fun n : ℕ => (b n : ℝ) / C ^ (2 ^ n : ℕ)) atTop (nhds 1) := by
  let root (n : ℕ) (x : ℝ) := x ^ (((2 ^ n : ℕ) : ℝ)⁻¹)
  let lower (n : ℕ) := root n (b n)
  let upper (n : ℕ) := root n ((b n : ℝ) * (1 + d n))
  have hlo (n : ℕ) : 0 < lower n := Real.rpow_pos_of_pos (b_pos n) _
  have hu (n : ℕ) : 0 < (b n : ℝ) * (1 + d n) :=
    mul_pos (b_pos n) (by linarith [d_pos n])
  have hhi (n : ℕ) : 0 < upper n := Real.rpow_pos_of_pos (hu n) _
  have lower_pow (n : ℕ) : lower n ^ (2 ^ n : ℕ) = b n :=
    Real.rpow_inv_natCast_pow (b_pos n).le (by positivity)
  have upper_pow (n : ℕ) : upper n ^ (2 ^ n : ℕ) = (b n : ℝ) * (1 + d n) :=
    Real.rpow_inv_natCast_pow (hu n).le (by positivity)
  have increasing : StrictMono lower := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply lt_of_pow_lt_pow_left₀ (2 ^ (n + 1)) (hlo _).le
    rw [lower_pow (n + 1), pow_succ 2 n, pow_mul, lower_pow, b_succ_real]
    exact lt_mul_of_one_lt_right (sq_pos_of_pos (b_pos n)) (by linarith [d_pos n])
  have decreasing : Antitone upper := by
    apply antitone_nat_of_succ_le
    intro n
    apply le_of_pow_le_pow_left₀ (n := 2 ^ (n + 1)) (by positivity) (hhi n).le
    rw [upper_pow (n + 1), pow_succ 2 n, pow_mul, upper_pow, b_succ_real, mul_pow]
    have hd : 1 + d (n + 1) ≤ 1 + d n := by linarith [d_half n, d_pos n]
    calc
      _ ≤ (b n : ℝ) ^ 2 * (1 + d n) * (1 + d n) :=
        mul_le_mul_of_nonneg_left hd
          (mul_nonneg (sq_nonneg _) (by linarith [d_pos n]))
      _ = _ := by ring
  have inner (n : ℕ) : lower n ≤ upper n := by
    apply le_of_pow_le_pow_left₀ (n := 2 ^ n) (by positivity) (hhi n).le
    rw [lower_pow, upper_pow]
    exact le_mul_of_one_le_right (b_pos n).le (by linarith [d_pos n])
  have outer (m n : ℕ) : lower m ≤ upper n := by
    rcases le_total m n with h | h
    · exact (increasing.monotone h).trans (inner n)
    · exact (inner m).trans (decreasing h)
  have bounded : BddAbove (Set.range lower) :=
    ⟨upper 0, by rintro _ ⟨m, rfl⟩; exact outer m 0⟩
  let C := ⨆ n, lower n
  have lower_lt (n : ℕ) : lower n < C :=
    (increasing (Nat.lt_succ_self n)).trans_le (le_ciSup bounded (n + 1))
  have C_pos : 0 < C := (hlo 0).trans (lower_lt 0)
  have bounds (n : ℕ) : (b n : ℝ) < C ^ (2 ^ n : ℕ) ∧
      C ^ (2 ^ n : ℕ) ≤ (b n : ℝ) * (1 + d n) := by
    constructor
    · rw [← lower_pow n]
      exact pow_lt_pow_left₀ (lower_lt n) (hlo n).le (by positivity)
    · rw [← upper_pow n]
      exact pow_le_pow_left₀ C_pos.le (ciSup_le fun m => outer m n) _
  refine ⟨C, C_pos, bounds, ?_⟩
  have lowlimit : Tendsto (fun n : ℕ => 1 / (1 + d n)) atTop (nhds (1 : ℝ)) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    simpa only [Pi.div_def, Pi.add_def, add_zero, div_one] using!
      h1.div (h1.add d_tendsto) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lowlimit tendsto_const_nhds
  · intro n
    apply (div_le_div_iff₀ (by linarith [d_pos n]) (pow_pos C_pos _)).2
    simpa using (bounds n).2
  · intro n
    exact (div_le_one (pow_pos C_pos _)).2 (bounds n).1.le

end A332759C2Proof

namespace A332759C2Proof

open OMA.S_oeis_a332759_c2

lemma q_pos (n : ℕ) : 0 < q n :=
  div_pos (Finset.prod_pos (fun i _ => b_pos i)) (b_pos n)

lemma q_succ (n : ℕ) : q (n+1) = q n / (1+d n) := by
  have hb := (b_pos n).ne'
  have hd : 1+d n ≠ 0 := by linarith [d_pos n]
  unfold q
  rw [Finset.prod_range_succ, b_succ_real]
  field_simp

lemma q_limits : ∃ Q : ℝ, Filter.Tendsto q Filter.atTop (nhds Q) ∧
    q 9*(1-2*d 9) ≤ Q ∧ Q ≤ q 9 := by
  have dec : Antitone q := antitone_nat_of_succ_le fun n => by
    rw [q_succ, div_le_iff₀ (by linarith [d_pos n] : 0 < 1+d n)]
    nlinarith [mul_nonneg (q_pos n).le (d_pos n).le]
  -- Clearing the positive denominator in the successive lower bounds gives
  -- q n * d n * (1 + 5 * d n ^ 2 + 2 * d n ^ 3).
  have inc : Monotone (fun n => q n*(1-2*d n)) := monotone_nat_of_le_succ fun n => by
    rw [q_succ, d_succ]
    have hdpos := d_pos n
    have hd : 0 < 1 + d n := by linarith [d_pos n]
    field_simp
    nlinarith [mul_nonneg (q_pos n).le
      (mul_nonneg (d_pos n).le (show 0 ≤ 1+5*d n^2+2*d n^3 by positivity))]
  have bounded : BddBelow (Set.range q) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (q_pos n).le⟩
  have ht := tendsto_atTop_ciInf dec bounded
  refine ⟨_, ht, ge_of_tendsto ht ?_, ciInf_le bounded 9⟩
  filter_upwards [Filter.eventually_ge_atTop 9] with n hn
  exact (inc hn).trans (by
    change q n * (1-2*d n) ≤ q n
    nlinarith [mul_nonneg (q_pos n).le (d_pos n).le])

lemma numeric_limits {C : ℝ} (hC : 0 < C)
    (hbound : ∀ n : ℕ, (b n : ℝ) ≤ C^(2^n) ∧ C^(2^n) ≤ (b n:ℝ)*(1+d n)) :
    ∃ Q : ℝ, Filter.Tendsto q Filter.atTop (nhds Q) ∧
      16116626399 / 10^10 ≤ C ∧ C < 16116626400 / 10^10 ∧
      409091077245262341747187571213565366725933766222357989 / 10^54 ≤ C*Q ∧
      C*Q < 409091077245262341747187571213565366725933766222357990 / 10^54 := by
  -- At the ninth iterate, rational bounds on C to 56 places suffice to
  -- determine every published digit of the lower limiting constant.
  let u : ℝ := 161166263990964550557609468346240321326960134209195483858 / 10^56
  let v : ℝ := 161166263990964550557609468346240321326960134209195483859 / 10^56
  have hu : u^512 < (b 9 : ℝ) := by
    have hc : ((161166263990964550557609468346240321326960134209195483858 : ℚ) / 10^56)^512 < (b 9 : ℚ) := by decide +kernel
    simpa [u] using (Rat.cast_lt (K := ℝ)).2 hc
  have hv : (b 9 : ℝ)*(1+d 9) < v^512 := by
    have hc : (b 9 : ℚ)*(1+((2^(2^9-1):ℕ):ℚ)/(b 9 : ℚ)^2) <
        ((161166263990964550557609468346240321326960134209195483859 : ℚ) / 10^56)^512 := by decide +kernel
    simpa only [v,d,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_div,
      Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).2 hc
  have huc : u < C := by
    by_contra! hh
    exact (hu.trans_le (hbound 9).1).not_ge (pow_le_pow_left₀ hC.le hh 512)
  have hcv : C < v := by
    by_contra! hh
    exact ((hbound 9).2.trans_lt hv).not_ge (pow_le_pow_left₀ (by dsimp [v]; positivity) hh 512)
  obtain ⟨Q, ht, hlo, hhi⟩ := q_limits
  refine ⟨Q, ht, (show 16116626399 / 10^10 ≤ u by norm_num [u]).trans huc.le,
    hcv.trans_le (by norm_num [v]), ?_, ?_⟩
  · have cert : (409091077245262341747187571213565366725933766222357989 : ℚ) / 10^54 ≤
        (161166263990964550557609468346240321326960134209195483858 / 10^56) *
        (((∏ i ∈ Finset.range 9, (b i : ℚ)) / (b 9 : ℚ)) *
          (1-2*(((2^(2^9-1):ℕ):ℚ)/(b 9 : ℚ)^2))) := by decide +kernel
    have hd : 0 ≤ q 9 * (1-2*d 9) := by
      apply mul_nonneg (q_pos 9).le
      have hdec : Antitone d := antitone_nat_of_succ_le fun k =>
        (d_half k).trans (by linarith [d_pos k])
      have h1 : d 1 = 1/2 := by norm_num [d,b]
      linarith [hdec (show 1 ≤ 9 by decide)]
    apply le_trans _ (mul_le_mul huc.le hlo hd hC.le)
    simpa only [u,q,d,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,
      Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_prod] using (Rat.cast_le (K := ℝ)).2 cert
  · have cert : (161166263990964550557609468346240321326960134209195483859 / 10^56) *
        ((∏ i ∈ Finset.range 9, (b i : ℚ)) / (b 9 : ℚ)) <
        (409091077245262341747187571213565366725933766222357990 : ℚ) / 10^54 := by decide +kernel
    apply lt_of_le_of_lt (mul_le_mul hcv.le hhi (ge_of_tendsto' ht fun n => (q_pos n).le)
      (by dsimp [v]; positivity))
    simpa [v,q] using (Rat.cast_lt (K := ℝ)).2 cert

end A332759C2Proof

namespace A332759C2Proof

open Filter OMA.S_oeis_a332759_c2

lemma digit_ratio (C : ℝ) (n : ℕ) :
    (a n : ℝ) / C ^ n =
      ∏ i ∈ n.bitIndices.toFinset, (b i : ℝ) / C ^ (2 ^ i : ℕ) := by
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  simp [a]

lemma all_digits (m : ℕ) : (2 ^ m - 1 : ℕ).bitIndices.toFinset = Finset.range m := by
  ext i
  simp [Nat.mem_bitIndices]

lemma digit_bounds {C Q : ℝ} (hC : 0 < C)
    (hblt : ∀ n : ℕ, (b n : ℝ) < C ^ (2 ^ n : ℕ))
    (hr : Tendsto (fun n : ℕ => (b n : ℝ) / C ^ (2 ^ n : ℕ)) atTop (nhds 1))
    (hq : Tendsto q atTop (nhds Q)) :
    (∀ n : ℕ, 0 < n → C * Q < (a n : ℝ) / C ^ n ∧ (a n : ℝ) / C ^ n < 1) ∧
    Tendsto (fun m : ℕ => (a (2 ^ m) : ℝ) / C ^ (2 ^ m : ℕ)) atTop (nhds 1) ∧
    Tendsto (fun m : ℕ => (a (2 ^ m - 1) : ℝ) / C ^ (2 ^ m - 1 : ℕ))
      atTop (nhds (C * Q)) := by
  let r := fun i : ℕ => (b i : ℝ) / C ^ (2 ^ i : ℕ)
  let p := fun m : ℕ => ∏ i ∈ Finset.range m, r i
  have rpos (i : ℕ) : 0 < r i := div_pos (b_pos i) (pow_pos hC _)
  have rlt (i : ℕ) : r i < 1 := (div_lt_one (pow_pos hC _)).2 (hblt i)
  have ident (m : ℕ) : (a (2 ^ m - 1) : ℝ) / C ^ (2 ^ m - 1 : ℕ) = p m := by
    rw [digit_ratio, all_digits]
  have prodid (m : ℕ) : p m = C * q m * r m := by
    rw [← ident, a, all_digits]
    push_cast
    have hp : (2 ^ m - 1 : ℕ) + 1 = 2 ^ m := by
      have : 0 < (2 : ℕ) ^ m := by positivity
      omega
    have he : C ^ (2 ^ m : ℕ) = C ^ (2 ^ m - 1 : ℕ) * C := by
      rw [← pow_succ, hp]
    dsimp [q, r]
    rw [he]
    field_simp [(b_pos m).ne', hC.ne']
  have hpLim : Tendsto p atTop (nhds (C * Q)) := by
    have hfun : p = fun m => C * q m * r m := funext prodid
    rw [hfun]
    simpa only [mul_one] using ((tendsto_const_nhds (x := C)).mul hq).mul hr
  have hdec : StrictAnti p := by
    apply strictAnti_nat_of_succ_lt
    intro m
    change (∏ i ∈ Finset.range (m + 1), r i) < ∏ i ∈ Finset.range m, r i
    rw [Finset.prod_range_succ]
    exact mul_lt_of_lt_one_right (Finset.prod_pos fun i _ => rpos i) (rlt m)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [digit_ratio]
    change C * Q < ∏ i ∈ n.bitIndices.toFinset, r i ∧ ∏ i ∈ n.bitIndices.toFinset, r i < 1
    have hs : n.bitIndices.toFinset ⊆ Finset.range n := by
      intro i hi
      have hpow := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
      exact Finset.mem_range.mpr (i.lt_two_pow_self.trans_le hpow)
    have hne : n.bitIndices.toFinset.Nonempty := by
      by_contra! he
      have hsum := Finset.sum_toFinset_bitIndices_two_pow n
      rw [he, Finset.sum_empty] at hsum
      omega
    constructor
    · calc
        C * Q ≤ p (n + 1) := hdec.antitone.le_of_tendsto hpLim _
        _ < p n := hdec (Nat.lt_succ_self n)
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_le_one hs (fun i _ => (rpos i).le)
          (fun i _ _ => (rlt i).le)
    · simpa only [Finset.prod_const_one] using
        Finset.prod_lt_prod_of_nonempty (fun i _ => rpos i) (fun i _ => rlt i) hne
  · simpa [a] using hr
  · simpa only [ident] using hpLim

end A332759C2Proof

namespace A332759C2Proof

open Filter

theorem binary_extrema {u : ℕ → ℝ} {A : ℝ}
    (hb : ∀ n : ℕ, 0 < n → A < u n ∧ u n < 1)
    (hhi : Tendsto (fun k : ℕ => u (2 ^ k)) atTop (nhds 1))
    (hlo : Tendsto (fun k : ℕ => u (2 ^ k - 1)) atTop (nhds A)) :
    liminf u atTop = A ∧ limsup u atTop = 1 := by
  have pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have lo := pos.mono (fun n hn => (hb n hn).1.le)
  have hi := pos.mono (fun n hn => (hb n hn).2.le)
  have below : atTop.IsBoundedUnder (· ≥ ·) u := ⟨A, lo⟩
  have above : atTop.IsBoundedUnder (· ≤ ·) u := ⟨1, hi⟩
  have powlim : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop := by
    exact tendsto_atTop_mono (fun k : ℕ => k.lt_two_pow_self.le) tendsto_id
  have predlim : Tendsto (fun k : ℕ => (2 : ℕ) ^ k - 1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    have := k.lt_two_pow_self
    change k ≤ 2 ^ k - 1
    omega
  have bottom : MapClusterPt A atTop u := MapClusterPt.of_comp predlim hlo.mapClusterPt
  have top : MapClusterPt 1 atTop u := MapClusterPt.of_comp powlim hhi.mapClusterPt
  exact ⟨le_antisymm (bottom.liminf_le below) (le_liminf_of_le above.isCoboundedUnder_ge lo),
    le_antisymm (limsup_le_of_le below.isCoboundedUnder_le hi) (top.le_limsup above)⟩

end A332759C2Proof

open A332759C2Proof OMA.S_oeis_a332759_c2

private theorem parent_main :
    ∃ C A : ℝ,
      16116626399 / 10 ^ 10 ≤ C ∧ C < 16116626400 / 10 ^ 10 ∧
      409091077245262341747187571213565366725933766222357989 / 10 ^ 54 ≤ A ∧
      A < 409091077245262341747187571213565366725933766222357990 / 10 ^ 54 ∧
      (∀ n : ℕ, 0 < n → A * C ^ n < (a n : ℝ) ∧ (a n : ℝ) < C ^ n) ∧
      Filter.liminf (fun n : ℕ => (a n : ℝ) / C ^ n) Filter.atTop = A ∧
      Filter.limsup (fun n : ℕ => (a n : ℝ) / C ^ n) Filter.atTop = 1 := by
  obtain ⟨C, hC, hpow, hr⟩ := growth_constant
  obtain ⟨Q, hq, c₁, c₂, a₁, a₂⟩ :=
    numeric_limits hC (fun n => ⟨(hpow n).1.le, (hpow n).2⟩)
  obtain ⟨hb, hhi, hlo⟩ := digit_bounds hC (fun n => (hpow n).1) hr hq
  obtain ⟨hinf, hsup⟩ := binary_extrema hb hhi hlo
  refine ⟨C, C * Q, c₁, c₂, a₁, a₂, ?_, hinf, hsup⟩
  intro n hn
  exact ⟨(lt_div_iff₀ (pow_pos hC n)).mp (hb n hn).1,
    (div_lt_one (pow_pos hC n)).mp (hb n hn).2⟩

/-! The counting clause: elements with square one in every Sylow 2-subgroup of `Perm (Fin n)`.
On `2 ^ k` points every Sylow 2-subgroup is the iterated wreath product of `k` copies of a
group of order two (Mathlib's `Sylow.mulEquivIteratedWreathProduct`); in general one splits off
the top binary digit of `n`, and the product of Sylow subgroups of the two blocks is Sylow by
Legendre's formula. -/

open scoped Nat

namespace A332759C2Count

open OMA.S_oeis_a332759_c2

noncomputable def sq1 (G : Type*) [Monoid G] : ℕ := Nat.card {x : G // x ^ 2 = 1}

lemma sq1_congr {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) : sq1 G = sq1 H :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change x ^ 2 = 1 ↔ e x ^ 2 = 1
    rw [← map_pow, MulEquiv.map_eq_one_iff])

lemma sq1_prod (G H : Type*) [Monoid G] [Monoid H] [Finite G] [Finite H] :
    sq1 (G × H) = sq1 G * sq1 H := by
  unfold sq1
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight fun p => ?_).trans Equiv.subtypeProdEquivProd
  simp [Prod.ext_iff]

private abbrev G2 := Multiplicative (ZMod 2)

lemma G2_cases : ∀ y : G2, y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
lemma G2_sq : ∀ y : G2, y * y = 1 := by decide
lemma G2_ne : (Multiplicative.ofAdd 1 : G2) ≠ 1 := by decide
lemma G2_card : Nat.card G2 = 2 := by simp

lemma wreath_sq_iff {D : Type*} [Group D] (x : D ≀ᵣ G2) :
    x ^ 2 = 1 ↔ ∀ y, x.left y * x.left (x.right⁻¹ * y) = 1 := by
  rw [pow_two]
  constructor
  · intro h y
    have := congrArg (fun z => RegularWreathProduct.left z y) h
    simpa [RegularWreathProduct.mul_left, RegularWreathProduct.one_left] using this
  · intro h
    ext y
    · simpa [RegularWreathProduct.mul_left, RegularWreathProduct.one_left] using h y
    · simp [RegularWreathProduct.mul_right, RegularWreathProduct.one_right, G2_sq]

lemma sq1_wreath (D : Type*) [Group D] [Finite D] :
    sq1 (D ≀ᵣ G2) = sq1 D ^ 2 + Nat.card D := by
  classical
  let g : G2 := Multiplicative.ofAdd 1
  let P : G2 → (G2 → D) → Prop := fun q f => ∀ y, f y * f (q⁻¹ * y) = 1
  have e1 : {x : D ≀ᵣ G2 // x ^ 2 = 1} ≃ Σ q : G2, {f : G2 → D // P q f} :=
    ((RegularWreathProduct.equivProd D G2).subtypeEquiv fun x => by
      rw [wreath_sq_iff]; rfl).trans
    (((Equiv.prodComm _ _).subtypeEquiv fun _ => Iff.rfl).trans
      (Equiv.subtypeProdEquivSigmaSubtype P))
  have e0 : {f : G2 → D // P 1 f} ≃ (G2 → {d : D // d ^ 2 = 1}) :=
    (Equiv.subtypeEquivRight fun f => by simp [P, pow_two]).trans Equiv.subtypePiEquivPi
  have eg : {f : G2 → D // P g f} ≃ D :=
    { toFun := fun f => f.1 1
      invFun := fun d => ⟨fun y => if y = 1 then d else d⁻¹, by
        intro y
        have hgi : g⁻¹ = g := by decide
        rcases G2_cases y with rfl | rfl
        · simp [hgi, g]
        · have : g⁻¹ * g = 1 := by decide
          simp [this, g]⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        funext y
        rcases G2_cases y with rfl | rfl
        · simp
        · have h1 := hf 1
          have hgi : g⁻¹ * 1 = g := by decide
          rw [hgi] at h1
          simp only [G2_ne, if_false]
          exact (eq_inv_of_mul_eq_one_right h1).symm
      right_inv := fun d => by simp }
  unfold sq1
  rw [Nat.card_congr e1, Nat.card_sigma, Fintype.sum_eq_add 1 g G2_ne.symm]
  · rw [Nat.card_congr e0, Nat.card_congr eg, Nat.card_fun, G2_card]
  · intro x hx
    rcases G2_cases x with h | h
    · exact absurd h hx.1
    · exact absurd h hx.2


lemma card_iter (k : ℕ) : Nat.card (IteratedWreathProduct G2 k) = 2 ^ (2 ^ k - 1) := by
  rw [IteratedWreathProduct.card, G2_card, Nat.geomSum_eq le_rfl]
  simp

lemma sq1_iter : ∀ k : ℕ, sq1 (IteratedWreathProduct G2 k) = b k
  | 0 => by
    unfold sq1
    show _ = 1
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext rfl⟩, ⟨⟨1, one_pow 2⟩⟩⟩
  | k + 1 => by
    have h := sq1_wreath (IteratedWreathProduct G2 k)
    rw [sq1_iter k, card_iter k] at h
    exact h

lemma padic_fact (m : ℕ) : (m !).factorization 2 = m - (Nat.digits 2 m).sum := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have := sub_one_mul_padicValNat_factorial (p := 2) m
  simpa using this

lemma digsum_add (k r : ℕ) (hr : r < 2 ^ k) :
    (Nat.digits 2 (r + 2 ^ k)).sum = (Nat.digits 2 r).sum + 1 := by
  have hl : (Nat.digits 2 r).length ≤ k := (Nat.digits_length_le_iff (by norm_num) r).2 hr
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (k := k - (Nat.digits 2 r).length)
    (m := 1) (n := r) (by norm_num) (by norm_num)
  rw [Nat.add_sub_cancel' hl, mul_one] at h
  rw [← h]
  simp

lemma fact_split (k r : ℕ) (hr : r < 2 ^ k) :
    ((2 ^ k + r)!).factorization 2 = ((2 ^ k)!).factorization 2 + (r !).factorization 2 := by
  rw [padic_fact, padic_fact, padic_fact, add_comm (2 ^ k) r, digsum_add k r hr]
  have h0 := digsum_add k 0 (by positivity)
  simp only [zero_add, Nat.digits_zero, List.sum_nil] at h0
  rw [h0]
  have := Nat.digit_sum_le 2 r
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

lemma a_split (k r : ℕ) (hr : r < 2 ^ k) : a (2 ^ k + r) = b k * a r := by
  have hs : (2 ^ k + r).bitIndices.toFinset = insert k r.bitIndices.toFinset := by
    ext i
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_insert]
    rcases lt_trichotomy i k with h | rfl | h
    · rw [Nat.testBit_two_pow_add_gt h]
      simp [h.ne]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hr]
      simp
    · have h1 : 2 ^ k + r < 2 ^ i := by
        have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
        rw [pow_succ] at this
        omega
      have h2 : r < 2 ^ i := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) h.le)
      rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
      simp [h.ne']
  have hk : k ∉ r.bitIndices.toFinset := by
    simp only [List.mem_toFinset, Nat.mem_bitIndices]
    exact Nat.testBit_eq_false_of_lt hr ▸ Bool.false_ne_true
  rw [a, hs, Finset.prod_insert hk]
  rfl

lemma a_two_pow (k : ℕ) : a (2 ^ k) = b k := by
  simp [a]


lemma sq1_map {G H : Type*} [Group G] [Group H] (S : Subgroup G) (f : G →* H)
    (hf : Function.Injective f) : sq1 (S.map f) = sq1 S :=
  (sq1_congr (S.equivMapOfInjective f hf)).symm

lemma sylow_count (m : ℕ) : ∀ (α : Type) [Finite α], Nat.card α = m →
    ∀ P : Sylow 2 (Equiv.Perm α), sq1 P = a m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro α _ hα P
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have he : IsEmpty α :=
      (Nat.card_eq_zero.mp hα).resolve_right (not_infinite_iff_finite.mpr ‹_›)
    have h1 : sq1 P = 1 := by
      unfold sq1
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y => Subtype.ext (Subtype.ext (Equiv.ext fun z => isEmptyElim z))⟩,
        ⟨⟨1, one_pow 2⟩⟩⟩
    rw [h1]
    simp [a]
  set k := Nat.log 2 m with hkdef
  have hk1 : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm.ne'
  have hk2 : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  set r := m - 2 ^ k with hrdef
  have hsum : m = 2 ^ k + r := by omega
  have hr : r < 2 ^ k := by rw [pow_succ] at hk2; omega
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · have hα' : Nat.card α = 2 ^ k := by omega
    rw [sq1_congr (Sylow.mulEquivIteratedWreathProduct 2 k α hα' G2 G2_card P), sq1_iter,
      hsum, hr0, add_zero, a_two_pow]
  · let e : α ≃ Fin (2 ^ k) ⊕ Fin r :=
      (Finite.equivFinOfCardEq (hα.trans hsum)).trans finSumFinEquiv.symm
    let f : Equiv.Perm (Fin (2 ^ k)) × Equiv.Perm (Fin r) →* Equiv.Perm α :=
      e.symm.permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom _ _)
    have hf : Function.Injective f :=
      e.symm.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective
    let P1 : Sylow 2 (Equiv.Perm (Fin (2 ^ k))) := default
    let P2 : Sylow 2 (Equiv.Perm (Fin r)) := default
    let S1 : Subgroup (Equiv.Perm (Fin (2 ^ k))) := P1
    let S2 : Subgroup (Equiv.Perm (Fin r)) := P2
    let R : Subgroup (Equiv.Perm α) := (S1.prod S2).map f
    have hiso : R ≃* S1 × S2 :=
      ((S1.prod S2).equivMapOfInjective f hf).symm.trans (Subgroup.prodEquiv S1 S2)
    have hcard : Nat.card R = 2 ^ (Nat.card (Equiv.Perm α)).factorization 2 := by
      rw [Nat.card_congr hiso.toEquiv, Nat.card_prod, Sylow.card_eq_multiplicity,
        Sylow.card_eq_multiplicity, Nat.card_perm, Nat.card_perm, Nat.card_perm, Nat.card_fin,
        Nat.card_fin, hα, hsum, fact_split k r hr, pow_add]
    let R' : Sylow 2 (Equiv.Perm α) := Sylow.ofCard R hcard
    have h1 : sq1 P = sq1 P1 * sq1 P2 := by
      rw [sq1_congr (Sylow.equiv P R'), ← sq1_prod]
      exact sq1_congr hiso
    rw [h1, ih (2 ^ k) (by omega) _ (Nat.card_fin _) P1, ih r (by omega) _ (Nat.card_fin _) P2,
      hsum, a_split k r hr, a_two_pow]

theorem count_eq (n : ℕ) (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card {x : Equiv.Perm (Fin n) // x ∈ P ∧ x ^ 2 = 1} = a n := by
  rw [← sylow_count n (Fin n) (Nat.card_fin n) P]
  unfold sq1
  symm
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun x => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Equiv.Perm (Fin n) => x ∈ (P : Subgroup _))
      (fun x => x ^ 2 = 1)))
  rw [Subtype.ext_iff]
  simp

end A332759C2Count

theorem OMA.solution : type_of% @OMA.S_oeis_a332759_c2.main :=
  ⟨parent_main, A332759C2Count.count_eq⟩
