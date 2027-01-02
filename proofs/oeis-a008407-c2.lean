import OMAStatements.S_oeis_a008407_c2
import Mathlib


namespace A8407
open OMA.S_oeis_a008407_c2

lemma adm_iff (B : Finset ℤ) : Admissible B ↔
    ∀ p : ℕ, p.Prime → p ≤ B.card → ∃ r : ZMod p, ∀ b ∈ B, (b : ZMod p) ≠ r := by
  refine ⟨fun h p hp _ => h p hp, fun h p hp => ?_⟩
  by_cases hc : p ≤ B.card
  · exact h p hp hc
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : (B.image (fun b : ℤ => (b : ZMod p))).card < Fintype.card (ZMod p) := by
    rw [ZMod.card]; exact lt_of_le_of_lt Finset.card_image_le (by omega)
  obtain ⟨r, hr⟩ : ∃ r, r ∉ B.image (fun b : ℤ => (b : ZMod p)) := by
    by_contra hcon
    push Not at hcon
    rw [Finset.eq_univ_of_forall hcon, Finset.card_univ] at h1
    exact lt_irrefl _ h1
  exact ⟨r, fun b hb he => hr (Finset.mem_image.2 ⟨b, hb, he⟩)⟩

lemma exists_adm (n : ℕ) : ∃ B : Finset ℤ, B.card = n ∧ Admissible B := by
  have hf : (n.factorial : ℤ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  let B : Finset ℤ := (Finset.range n).image (fun i : ℕ => (n.factorial : ℤ) * i)
  have hB : B.card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro x y h
    exact_mod_cast mul_left_cancel₀ hf h
  refine ⟨B, hB, (adm_iff B).2 fun p hp hle => ⟨1, fun b hb => ?_⟩⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hb
  have : Fact p.Prime := ⟨hp⟩
  have : ((n.factorial : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 ((hp.dvd_factorial).2 (hB ▸ hle))
  push_cast
  rw [this, zero_mul]
  exact zero_ne_one

lemma attained (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : Finset ℤ, B.card = n ∧ Admissible B ∧ Spans B (a n) := by
  obtain ⟨B, hB, hA⟩ := exists_adm n
  have hne : B.Nonempty := Finset.card_pos.1 (by omega)
  have h0 : 0 ≤ B.max' hne - B.min' hne := by
    have := B.min'_le _ (B.max'_mem hne); omega
  exact Nat.sInf_mem (s := {s : ℕ | ∃ B : Finset ℤ, B.card = n ∧ Admissible B ∧ Spans B s})
    ⟨(B.max' hne - B.min' hne).toNat, B, hB, hA, hne, (Int.toNat_of_nonneg h0).symm⟩

lemma crt (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (r : (p : ℕ) → ZMod p) :
    ∃ c : ℤ, ∀ p ∈ s, (c : ZMod p) = r p := by
  have hp : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
    intro p hp q hq h
    exact (Nat.coprime_primes (hs p hp) (hs q hq)).2 h
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun p => (r p).val) (fun p : ℕ => p) s
    (fun p hp => (hs p hp).ne_zero) hp
  refine ⟨c, fun p h => ?_⟩
  have : NeZero p := ⟨(hs p h).ne_zero⟩
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hc p h)
  rw [Int.cast_natCast, this, ZMod.natCast_zmod_val]

lemma count (B : Finset ℤ) (hA : Admissible B) (w : ℕ) (hw : Spans B w) (x : ℕ) :
    B.card ≤ (primorial x).totient * ((w + 1) / primorial x + 1) := by
  obtain ⟨hne, hw⟩ := hw
  choose! r hr using hA
  obtain ⟨c, hc⟩ := crt (Nat.primesLE x) (fun p hp => (Nat.mem_primesLE.1 hp).2) r
  set Q := primorial x with hQ
  have hQ0 : 0 < Q := primorial_pos x
  set m := B.min' hne with hm
  set z : ℤ := c - Q * (|c| + |m|) with hz
  have hzm : z ≤ m := by
    have h1 : (1 : ℤ) ≤ Q := by exact_mod_cast hQ0
    have h2 := abs_nonneg c
    have h3 := abs_nonneg m
    have h4 := le_abs_self c
    have h5 := neg_abs_le m
    have h6 : (|c| + |m|) ≤ Q * (|c| + |m|) := by nlinarith
    omega
  have hmB : ∀ b ∈ B, m ≤ b ∧ b ≤ m + w := by
    intro b hb
    have h1 := B.min'_le b hb
    have h2 := B.le_max' b hb
    constructor <;> omega
  refine le_trans ?_ (Nat.Ico_filter_coprime_le (m - z).toNat (w + 1) hQ0.ne')
  refine Finset.card_le_card_of_injOn (fun b => (b - z).toNat) ?_ ?_
  · intro b hb
    have hb' := hmB b hb
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hQ, primorial_eq_prod_primesLE]
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hpp := (Nat.mem_primesLE.1 hp).2
    refine (Nat.Prime.coprime_iff_not_dvd hpp).2 fun hd => ?_
    have h1 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    have h2 : (((b - z).toNat : ℤ) : ZMod p) = 0 := by exact_mod_cast h1
    rw [Int.toNat_of_nonneg (by omega)] at h2
    have h3 : ((Q : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 ((hpp.dvd_primorial_iff).2 (Nat.mem_primesLE.1 hp).1)
    rw [hz] at h2
    push_cast at h2
    rw [h3, hc p hp, zero_mul, sub_zero] at h2
    exact hr p hpp b hb (sub_eq_zero.1 h2)
  · intro b hb b' hb' h
    have h1 := hmB b hb
    have h2 := hmB b' hb'
    simp only at h
    omega

noncomputable def f : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' x y := by push_cast; rw [mul_inv]

lemma harm (x : ℕ) : Real.log (x + 1) ≤ ∏ p ∈ Nat.primesLE x, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hE := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun {p} hp => by
      show ‖(p : ℝ)⁻¹‖ < 1
      rw [norm_inv, Real.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (x + 1)
  have hP : Nat.primesBelow (x + 1) = Nat.primesLE x := by
    ext p; simp [Nat.mem_primesBelow, Nat.mem_primesLE, Nat.lt_succ_iff]
  rw [hP] at hE
  let g : Fin x → (x + 1).smoothNumbers := fun i =>
    ⟨i + 1, Nat.mem_smoothNumbers_of_lt (Nat.succ_pos _) (by omega)⟩
  have hg : Function.Injective g := by
    intro i j h
    have := congrArg Subtype.val h
    simp only [g] at this
    exact Fin.ext (by omega)
  have h1 := sum_le_hasSum (Finset.univ.map ⟨g, hg⟩)
    (fun m _ => (show 0 ≤ ((m : ℕ) : ℝ)⁻¹ by positivity)) hE.2
  rw [Finset.sum_map] at h1
  have h2 := log_add_one_le_harmonic x
  have h2 : Real.log ((x : ℝ) + 1) ≤ harmonic x := by exact_mod_cast h2
  refine h2.trans (le_trans (le_of_eq ?_) h1)
  rw [harmonic]
  push_cast
  rw [Finset.sum_range (fun i => ((i : ℝ) + 1)⁻¹)]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = (((i : ℕ) + 1 : ℕ) : ℝ)⁻¹
  push_cast; rfl

lemma harm' (x : ℕ) :
    Real.log (x + 1) * (primorial x).totient ≤ primorial x := by
  have h := harm x
  have h1 := Nat.totient_eq_mul_prod_factors (primorial x)
  rw [primeFactors_primorial] at h1
  have h2 : (((primorial x).totient : ℚ) : ℝ) = ((primorial x : ℚ) : ℝ) *
      ∏ p ∈ Nat.primesLE x, (1 - (p : ℝ)⁻¹) := by
    rw [h1]; push_cast; rfl
  have h3 : 0 < ∏ p ∈ Nat.primesLE x, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p hp => sub_pos.2 (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_lt
  have h2 : ((primorial x).totient : ℝ) = (primorial x : ℝ) *
      ∏ p ∈ Nat.primesLE x, (1 - (p : ℝ)⁻¹) := by exact_mod_cast h2
  rw [Finset.prod_inv_distrib] at h
  rw [h2]
  have h5 := mul_le_mul_of_nonneg_right h h3.le
  rw [inv_mul_cancel₀ h3.ne'] at h5
  have h4 : (0 : ℝ) ≤ primorial x := by positivity
  nlinarith

lemma low (n : ℕ) (hn : 1 ≤ n) (x : ℕ) :
    n * Real.log (x + 1) ≤ a n + 1 + 4 ^ x := by
  obtain ⟨B, hB, hA, hS⟩ := attained n hn
  have h := count B hA _ hS x
  rw [hB] at h
  have hQ0 : (0 : ℝ) < primorial x := by exact_mod_cast primorial_pos x
  have hQ4 : (primorial x : ℝ) ≤ 4 ^ x := by exact_mod_cast primorial_le_four_pow x
  have h1 : (n : ℝ) ≤ (primorial x).totient * ((a n + 1) / primorial x + 1) := by
    have h2 : (n : ℝ) ≤ (primorial x).totient * (((a n + 1) / primorial x : ℕ) + 1) := by
      exact_mod_cast h
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := @Nat.cast_div_le ℝ _ _ _ (a n + 1) (primorial x)
    push_cast at this
    linarith
  have hL : 0 ≤ Real.log (x + 1 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
  have h3 := harm' x
  have h6 : (0 : ℝ) ≤ (a n + 1) / primorial x + 1 := by positivity
  calc n * Real.log (x + 1)
      ≤ ((primorial x).totient * ((a n + 1) / primorial x + 1)) * Real.log (x + 1) :=
        mul_le_mul_of_nonneg_right h1 hL
    _ = (Real.log (x + 1) * (primorial x).totient) * ((a n + 1) / primorial x + 1) := by ring
    _ ≤ primorial x * ((a n + 1) / primorial x + 1) := mul_le_mul_of_nonneg_right h3 h6
    _ = a n + 1 + primorial x := by field_simp
    _ ≤ _ := by linarith

lemma explicit (n : ℕ) (hn : 2 ≤ n) :
    n * (Real.log (Real.log n) - 4) ≤ a n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  set y := Real.log n / Real.log 4 with hy
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hy0 : 0 < y := div_pos hln h4
  have h := low n (by omega) ⌊y⌋₊
  have h1 : (4 : ℝ) ^ ⌊y⌋₊ ≤ n := by
    rw [← Real.rpow_natCast]
    calc (4 : ℝ) ^ ((⌊y⌋₊ : ℕ) : ℝ) ≤ 4 ^ y :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hy0.le)
      _ = n := by
          rw [Real.rpow_def_of_pos (by norm_num), hy, mul_div_cancel₀ _ h4.ne',
            Real.exp_log (by linarith)]
  have h2 : Real.log y ≤ Real.log (⌊y⌋₊ + 1) :=
    Real.log_le_log hy0 (Nat.lt_floor_add_one y).le
  have h3 : Real.log y = Real.log (Real.log n) - Real.log (Real.log 4) :=
    Real.log_div hln.ne' h4.ne'
  have h5 : Real.log (Real.log 4) ≤ 2 := by
    have e1 := Real.log_le_sub_one_of_pos h4
    have e2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    linarith
  have h6 : (n : ℝ) * (Real.log (Real.log n) - 2) ≤ n * Real.log (⌊y⌋₊ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

lemma asym (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N < n →
    (1 - ε) * (n * Real.log (Real.log n)) < a n := by
  have ht : Filter.Tendsto (fun n : ℕ => Real.log (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_gt_atTop (4 / ε))
  refine ⟨max N 2, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := explicit n (by omega)
  have h3 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ hε] at h1
  nlinarith

lemma upper (n s : ℕ) (B : Finset ℤ) (h1 : B.card = n) (h2 : Admissible B) (h3 : Spans B s) :
    a n ≤ s := Nat.sInf_le ⟨B, h1, h2, h3⟩

lemma lower (n k : ℕ) (hn : 1 ≤ n)
    (H : ∀ r2 : ZMod 2, ∀ r3 : ZMod 3, ∀ r5 : ZMod 5, ∀ r7 : ZMod 7,
      ((Finset.range k).filter (fun j : ℕ => (j : ZMod 2) ≠ r2 ∧ (j : ZMod 3) ≠ r3 ∧
        (j : ZMod 5) ≠ r5 ∧ (j : ZMod 7) ≠ r7)).card < n) : k ≤ a n := by
  obtain ⟨B, hB, hA, hne, hw⟩ := attained n hn
  by_contra hlt
  have key : ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ b ∈ B,
      (((b - B.min' hne).toNat : ℕ) : ZMod p) ≠ r := by
    intro p hp
    obtain ⟨r, hr⟩ := hA p hp
    refine ⟨r - (B.min' hne : ZMod p), fun b hb he => hr b hb ?_⟩
    have h0 := B.min'_le b hb
    have h1 : (((b - B.min' hne).toNat : ℤ) : ZMod p) = r - (B.min' hne : ZMod p) := by
      rw [← he]; exact (Int.cast_natCast _)
    rw [Int.toNat_of_nonneg (by omega)] at h1
    push_cast at h1
    exact sub_left_injective h1
  obtain ⟨r2, h2⟩ := key 2 (by norm_num)
  obtain ⟨r3, h3⟩ := key 3 (by norm_num)
  obtain ⟨r5, h5⟩ := key 5 (by norm_num)
  obtain ⟨r7, h7⟩ := key 7 (by norm_num)
  refine absurd (H r2 r3 r5 r7) (not_lt.2 ?_)
  rw [← hB]
  refine Finset.card_le_card_of_injOn (fun b => (b - B.min' hne).toNat) ?_ ?_
  · intro b hb
    have e1 := B.min'_le b hb
    have e2 := B.le_max' b hb
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, h2 b hb, h3 b hb, h5 b hb, h7 b hb⟩
  · intro b hb b' hb' h
    have e1 := B.min'_le b hb
    have e2 := B.min'_le b' hb'
    simp only at h
    omega

lemma vals : a 1 = 0 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 8 ∧ a 5 = 12 ∧ a 6 = 16 := by
  refine ⟨le_antisymm (upper 1 0 {0} (by decide) ?_ ⟨by decide, by decide⟩) (Nat.zero_le _),
    le_antisymm (upper 2 2 {0,2} (by decide) ?_ ⟨by decide, by decide⟩) (lower _ _ (by decide) (by decide +kernel)),
    le_antisymm (upper 3 6 {0,2,6} (by decide) ?_ ⟨by decide, by decide⟩) (lower _ _ (by decide) (by decide +kernel)),
    le_antisymm (upper 4 8 {0,2,6,8} (by decide) ?_ ⟨by decide, by decide⟩) (lower _ _ (by decide) (by decide +kernel)),
    le_antisymm (upper 5 12 {0,2,6,8,12} (by decide) ?_ ⟨by decide, by decide⟩) (lower _ _ (by decide) (by decide +kernel)),
    le_antisymm (upper 6 16 {0,4,6,10,12,16} (by decide) ?_ ⟨by decide, by decide⟩) (lower _ _ (by decide) (by decide +kernel))⟩ <;>
  · rw [adm_iff]
    intro p hp hle
    have hle' : p ≤ 6 := hle.trans (by decide)
    have := hp.two_le
    interval_cases p <;> first | (exact absurd hle (by decide)) | (exact absurd hp (by decide)) | decide
end A8407

theorem OMA.solution : type_of% @OMA.S_oeis_a008407_c2.main :=
  ⟨A8407.attained, A8407.adm_iff, A8407.vals, A8407.explicit, A8407.asym⟩
