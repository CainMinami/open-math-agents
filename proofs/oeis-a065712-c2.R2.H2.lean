import OMAReductions.R_oeis_a065712_c2_R2

/-!
# Proof of oeis-a065712-c2.R2.H2

Proves by induction on `m` the strengthened residue-class bound:
for every `c : ℕ`, the sum of weights `w(v) = (1/2)^(count 1 (digits 10 v))` over
`v < 10^(2m)` with `v ≡ c (mod 4^m)` is at most `24^m`.
-/

open Finset

private lemma digits_count_split (v d : ℕ) :
    (Nat.digits 10 v).count 1 =
      (Nat.digits 10 (v % 10 ^ d)).count 1 + (Nat.digits 10 (v / 10 ^ d)).count 1 := by
  induction d generalizing v with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hdiv : v / 10 ^ (d + 1) = (v / 10) / 10 ^ d := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hmod_mod : (v % 10 ^ (d + 1)) % 10 = v % 10 := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have hmod_div : (v % 10 ^ (d + 1)) / 10 = (v / 10) % 10 ^ d := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hdv : Nat.digits 10 v = v % 10 :: Nat.digits 10 (v / 10) :=
      Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hv)
    rw [hdv, List.count_cons, ih (v / 10), hdiv]
    rcases eq_or_ne (v % 10 ^ (d + 1)) 0 with h0 | hne
    · have h0m : v % 10 = 0 := by rw [← hmod_mod, h0]
      have h0d : (v / 10) % 10 ^ d = 0 := by rw [← hmod_div, h0]
      simp [h0, h0m, h0d]
    · have hdm : Nat.digits 10 (v % 10 ^ (d + 1)) =
          (v % 10 ^ (d + 1)) % 10 :: Nat.digits 10 ((v % 10 ^ (d + 1)) / 10) :=
        Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hne)
      rw [hdm, hmod_mod, hmod_div, List.count_cons]
      omega

private def wRat (v : ℕ) : ℚ := (1 / 2 : ℚ) ^ ((Nat.digits 10 v).count 1)

private lemma base_bound_rat (c : Fin 4) :
    ∑ r ∈ (range 100).filter (fun r => r % 4 = c.val), wRat r ≤ 24 := by
  fin_cases c <;> decide +kernel

private lemma base_bound (c : ℕ) :
    ∑ r ∈ (range 100).filter (fun r => r % 4 = c % 4),
      (1 / 2 : ℝ) ^ ((Nat.digits 10 r).count 1) ≤ 24 := by
  have hq : ∑ r ∈ (range 100).filter (fun r => r % 4 = c % 4), wRat r ≤ 24 :=
    base_bound_rat ⟨c % 4, Nat.mod_lt c (by omega)⟩
  have hcast : ((∑ r ∈ (range 100).filter (fun r => r % 4 = c % 4), wRat r : ℚ) : ℝ) ≤ (24 : ℝ) := by
    exact_mod_cast hq
  simpa [wRat] using hcast

private lemma mod_eq_of_mul_add_mod_eq {m q q0 r c : ℕ}
    (hq : (100 * q + r) % 4 ^ (m + 1) = c % 4 ^ (m + 1))
    (hq0 : (100 * q0 + r) % 4 ^ (m + 1) = c % 4 ^ (m + 1)) :
    q % 4 ^ m = q0 % 4 ^ m := by
  have hmod : (100 * q + r) % 4 ^ (m + 1) = (100 * q0 + r) % 4 ^ (m + 1) := hq.trans hq0.symm
  have hdvd_z : ((4 ^ (m + 1) : ℕ) : ℤ) ∣ ((100 * q + r : ℕ) : ℤ) - ((100 * q0 + r : ℕ) : ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
    have : ((100 * q + r : ℕ) : ℤ) % ((4 ^ (m + 1) : ℕ) : ℤ) =
        ((100 * q0 + r : ℕ) : ℤ) % ((4 ^ (m + 1) : ℕ) : ℤ) := by
      exact_mod_cast hmod
    rw [this, sub_self, Int.zero_emod]
  have hdvd_4 : ((4 ^ m : ℕ) : ℤ) ∣ 25 * ((q : ℤ) - (q0 : ℤ)) := by
    obtain ⟨k, hk⟩ := hdvd_z
    refine ⟨k, ?_⟩
    push_cast [pow_succ'] at hk ⊢
    linarith
  have hcop : IsCoprime ((4 ^ m : ℕ) : ℤ) (25 : ℤ) := by
    have hnat : Nat.Coprime (4 ^ m) 25 := (by decide : Nat.Coprime 4 25).pow_left m
    exact_mod_cast hnat.isCoprime
  have hdvd_diff : ((4 ^ m : ℕ) : ℤ) ∣ (q : ℤ) - (q0 : ℤ) :=
    hcop.dvd_of_dvd_mul_left hdvd_4
  have hmod_z : (q : ℤ) % ((4 ^ m : ℕ) : ℤ) = (q0 : ℤ) % ((4 ^ m : ℕ) : ℤ) :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd_diff)
  exact_mod_cast hmod_z

private lemma residue_bound : ∀ (m c : ℕ),
    ∑ v ∈ (range (10 ^ (2 * m))).filter (fun v => v % 4 ^ m = c % 4 ^ m),
      (1 / 2 : ℝ) ^ ((Nat.digits 10 v).count 1) ≤ (24 : ℝ) ^ m := by
  intro m
  induction m with
  | zero =>
    intro c
    simp [Nat.mod_one]
  | succ m ih =>
    intro c
    let w : ℕ → ℝ := fun v => (1 / 2 : ℝ) ^ ((Nat.digits 10 v).count 1)
    let S := (range (10 ^ (2 * (m + 1)))).filter (fun v => v % 4 ^ (m + 1) = c % 4 ^ (m + 1))
    let R := (range 100).filter (fun r => r % 4 = c % 4)
    let Q (r : ℕ) := (range (10 ^ (2 * m))).filter (fun q => (100 * q + r) % 4 ^ (m + 1) = c % 4 ^ (m + 1))
    have hw_mul : ∀ q r : ℕ, r < 100 → w (100 * q + r) = w r * w q := by
      intro q r hr
      dsimp only [w]
      have hsp := digits_count_split (100 * q + r) 2
      have hmod100 : (100 * q + r) % 10 ^ 2 = r := by
        rw [show (10 : ℕ) ^ 2 = 100 by norm_num, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hdiv100 : (100 * q + r) / 10 ^ 2 = q := by
        rw [show (10 : ℕ) ^ 2 = 100 by norm_num, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt hr, add_zero]
      rw [hsp, hmod100, hdiv100, pow_add]
    have hbij : ∑ v ∈ S, w v = ∑ r ∈ R, ∑ q ∈ Q r, w (100 * q + r) := by
      rw [show (∑ r ∈ R, ∑ q ∈ Q r, w (100 * q + r)) = ∑ p ∈ R.sigma Q, w (100 * p.2 + p.1) from (Finset.sum_sigma R Q (fun p => w (100 * p.2 + p.1))).symm]
      refine Finset.sum_nbij (fun v => (⟨v % 100, v / 100⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [S, mem_filter, mem_range] at hv
        simp only [mem_sigma, R, Q, mem_filter, mem_range]
        have hlt100 : v % 100 < 100 := Nat.mod_lt v (by omega)
        have hdiv_lt : v / 100 < 10 ^ (2 * m) := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have : 10 ^ (2 * (m + 1)) = 10 ^ (2 * m) * 100 := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num
          omega
        have hmod4 : (v % 100) % 4 = c % 4 := by
          have h1 : (v % 100) % 4 = v % 4 := Nat.mod_mod_of_dvd v (by decide : 4 ∣ 100)
          have h2 : (v % 4 ^ (m + 1)) % 4 = v % 4 :=
            Nat.mod_mod_of_dvd v (dvd_pow_self 4 (by omega))
          have h3 : (c % 4 ^ (m + 1)) % 4 = c % 4 :=
            Nat.mod_mod_of_dvd c (dvd_pow_self 4 (by omega))
          rw [h1, ← h2, hv.2, h3]
        have hrec : 100 * (v / 100) + v % 100 = v := Nat.div_add_mod v 100
        exact ⟨⟨hlt100, hmod4⟩, ⟨hdiv_lt, by rw [hrec]; exact hv.2⟩⟩
      · intro v1 _ v2 _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        have := Nat.div_add_mod v1 100
        have := Nat.div_add_mod v2 100
        omega
      · intro ⟨r, q⟩ hp
        simp only [Finset.mem_coe, mem_sigma, R, Q, mem_filter, mem_range] at hp
        refine ⟨100 * q + r, ?_, ?_⟩
        · rw [Finset.mem_coe]
          simp only [S, mem_filter, mem_range]
          have h10 : 10 ^ (2 * (m + 1)) = 10 ^ (2 * m) * 100 := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num
          exact ⟨by nlinarith [hp.1.1, hp.2.1], hp.2.2⟩
        · have hm : (100 * q + r) % 100 = r := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.1.1]
          have hd : (100 * q + r) / 100 = q := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp.1.1, add_zero]
          simp [hm, hd]
      · intro v _
        simp [Nat.div_add_mod v 100]
    have hQ_bound : ∀ r ∈ R, ∑ q ∈ Q r, w q ≤ (24 : ℝ) ^ m := by
      intro r _
      rcases (Q r).eq_empty_or_nonempty with hemp | ⟨q0, hq0⟩
      · rw [hemp, sum_empty]; positivity
      · have hsub : Q r ⊆ (range (10 ^ (2 * m))).filter (fun q => q % 4 ^ m = q0 % 4 ^ m) := by
          intro q hq
          simp only [Q, mem_filter, mem_range] at hq hq0 ⊢
          exact ⟨hq.1, mod_eq_of_mul_add_mod_eq hq.2 hq0.2⟩
        exact le_trans
          (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp only [w]; positivity))
          (ih q0)
    calc ∑ v ∈ S, w v
        = ∑ r ∈ R, ∑ q ∈ Q r, w (100 * q + r) := hbij
      _ = ∑ r ∈ R, w r * ∑ q ∈ Q r, w q := by
          refine sum_congr rfl fun r hr => ?_
          rw [mul_sum]
          refine sum_congr rfl fun q _ => hw_mul q r (mem_range.mp (mem_filter.mp hr).1)
      _ ≤ ∑ r ∈ R, w r * (24 : ℝ) ^ m := by
          refine sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_left (hQ_bound r hr) (by dsimp only [w]; positivity)
      _ = (∑ r ∈ R, w r) * (24 : ℝ) ^ m := (sum_mul R w ((24 : ℝ) ^ m)).symm
      _ ≤ 24 * (24 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (base_bound c) (by positivity)
      _ = (24 : ℝ) ^ (m + 1) := by rw [pow_succ']

theorem OMA.solution : OMA.R_oeis_a065712_c2_R2.H2 := by
  intro m
  have h := residue_bound m 0
  have hfilt :
      (range (10 ^ (2 * m))).filter (fun v => 4 ^ m ∣ v) =
      (range (10 ^ (2 * m))).filter (fun v => v % 4 ^ m = 0 % 4 ^ m) :=
    Finset.filter_congr fun v _ => by simp [Nat.dvd_iff_mod_eq_zero]
  rw [hfilt]
  exact h
