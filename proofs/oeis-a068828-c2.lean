import OMAStatements.S_oeis_a068828_c2
import Mathlib

namespace A068828c2
open OMA.S_oeis_a068828_c2

noncomputable abbrev P (k : ℕ) : ℕ := Nat.nth Nat.Prime k

lemma P_prime (j : ℕ) : (P j).Prime := Nat.prime_nth_prime j
lemma P_mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
lemma P_zero : P 0 = 2 := Nat.nth_prime_zero_eq_two
lemma P_surj {q : ℕ} (h : q.Prime) : ∃ k, P k = q := ⟨Nat.count Nat.Prime q, Nat.nth_count h⟩
lemma P_gt {k : ℕ} (hk : 1 ≤ k) : 2 < P k := P_zero ▸ P_mono hk
lemma P_odd {k : ℕ} (hk : 1 ≤ k) : P k % 2 = 1 :=
  ((P_prime k).eq_two_or_odd).resolve_left (P_gt hk).ne'

lemma geo_iff {k : ℕ} (hk : 1 ≤ k) : P k ∈ GeoWeak ↔ (P k) ^ 2 < P (k - 1) * P (k + 1) := by
  constructor
  · rintro (h | ⟨j, _, h, h2⟩)
    · exact absurd h (P_gt hk).ne'
    · obtain rfl := P_mono.injective h
      exact h2
  · exact fun h => Or.inr ⟨k, hk, rfl, h⟩

lemma weak_iff {k : ℕ} (hk : 1 ≤ k) : P k ∈ Weak ↔ 2 * P k < P (k - 1) + P (k + 1) := by
  constructor
  · rintro ⟨j, _, h, h2⟩
    obtain rfl := P_mono.injective h
    exact h2
  · exact fun h => ⟨k, hk, rfl, h⟩

lemma dir {k : ℕ} (h : (P k) ^ 2 < P (k - 1) * P (k + 1)) : 2 * P k < P (k - 1) + P (k + 1) := by
  by_contra hn
  push Not at hn
  have h1 : (P (k - 1) + P (k + 1)) ^ 2 ≤ (2 * P k) ^ 2 := Nat.pow_le_pow_left hn 2
  zify at h h1
  nlinarith [sq_nonneg ((P (k - 1) : ℤ) - P (k + 1))]

lemma clause1 : ∀ q ∈ GeoWeak, q ≠ 2 → q ∈ Weak := by
  rintro q (h | ⟨k, hk, rfl, h⟩) h2
  · exact absurd h h2
  · exact (weak_iff hk).2 (dir h)

lemma P_one : P 1 = 3 := Nat.nth_prime_one_eq_three

lemma P_two : P 2 = 5 := by
  have h5 : Nat.Prime 5 := by norm_num
  obtain ⟨k, hk⟩ := P_surj h5
  have h1 : 1 < k := P_mono.lt_iff_lt.1 (by rw [P_one, hk]; norm_num)
  have h2 : P 2 ≤ 5 := hk ▸ P_mono.monotone h1
  have h3 : 3 < P 2 := P_one ▸ P_mono (by norm_num : 1 < 2)
  have h4 := P_odd (k := 2) (by norm_num)
  omega

lemma gap {k : ℕ} (hk : 1 ≤ k) (h : ¬ (P k ∈ GeoWeak ↔ P k ∈ Weak)) :
    1 / 2 ≤ Real.sqrt (P k) - Real.sqrt (P (k - 1)) := by
  rw [geo_iff hk, weak_iff hk] at h
  have hw : 2 * P k < P (k - 1) + P (k + 1) := by
    by_contra hn
    exact h ⟨fun hg => absurd (dir hg) hn, fun hw => absurd hw hn⟩
  have hg : P (k - 1) * P (k + 1) ≤ P k ^ 2 := by
    by_contra hn
    exact h ⟨fun _ => hw, fun _ => not_le.1 hn⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    obtain rfl : k = 1 := by omega
    have e0 : P (1 - 1) = 2 := P_zero
    have e2 : P (1 + 1) = 5 := P_two
    rw [e0, e2, P_one] at hg
    norm_num at hg
  have o1 := P_odd (k := k - 1) (by omega)
  have o2 := P_odd hk
  have o3 := P_odd (k := k + 1) (by omega)
  have hlt : P (k - 1) < P k := P_mono (by omega)
  have hp := (P_prime (k - 1)).two_le
  have hr : 2 * P k + 2 ≤ P (k - 1) + P (k + 1) := by omega
  generalize P (k - 1) = p at *
  generalize P k = q at *
  generalize P (k + 1) = r at *
  obtain ⟨g, rfl⟩ : ∃ g, q = p + g := ⟨q - p, by omega⟩
  have h2 : 2 * p ≤ g ^ 2 := by nlinarith
  have h2' : 2 * (p : ℝ) ≤ (g : ℝ) ^ 2 := by exact_mod_cast h2
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hs1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have h3 : 5 / 4 * Real.sqrt p ≤ g := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have h4 : Real.sqrt p + 1 / 2 ≤ Real.sqrt ((p + g : ℕ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    push_cast
    nlinarith
  linarith


section
open scoped Classical

lemma sumbound (K : ℕ) :
    (((Finset.Icc 1 K).filter (fun k => ¬ (P k ∈ GeoWeak ↔ P k ∈ Weak))).card : ℝ) ≤ 2 * Real.sqrt (P K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hm : Real.sqrt (P K) ≤ Real.sqrt (P (K + 1)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (P_mono (Nat.lt_succ_self K)).le)
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
    split_ifs with h
    · linarith
    · have := gap (k := K + 1) (by omega) h
      rw [Nat.add_sub_cancel] at this
      have hc := Finset.card_insert_le (K + 1)
        ((Finset.Icc 1 K).filter (fun k => ¬ (P k ∈ GeoWeak ↔ P k ∈ Weak)))
      have hc' : ((insert (K + 1) ((Finset.Icc 1 K).filter
        (fun k => ¬ (P k ∈ GeoWeak ↔ P k ∈ Weak)))).card : ℝ) ≤
        (((Finset.Icc 1 K).filter (fun k => ¬ (P k ∈ GeoWeak ↔ P k ∈ Weak))).card : ℝ) + 1 := by
        exact_mod_cast hc
      linarith

end

lemma clause2 (X : ℕ) :
    ({q : ℕ | q.Prime ∧ 3 ≤ q ∧ q ≤ X ∧ ¬ (q ∈ GeoWeak ↔ q ∈ Weak)}.ncard : ℝ) ≤ 2 * Real.sqrt X := by
  classical
  by_cases hX : X < 2
  · have : {q : ℕ | q.Prime ∧ 3 ≤ q ∧ q ≤ X ∧ ¬ (q ∈ GeoWeak ↔ q ∈ Weak)} = ∅ := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [this]; simp
  -- the last prime up to X
  have hlast : ∃ K, P K ≤ X ∧ X < P (K + 1) := by
    have hex : ∃ t, X < P (t + 1) :=
      ⟨X, (Nat.lt_succ_self X).trans_le (P_mono.id_le (X + 1))⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases h : Nat.find hex with _ | t
    · rw [P_zero]; omega
    · exact not_lt.1 (Nat.find_min hex (m := t) (by omega))
  obtain ⟨K, h1, h2⟩ := hlast
  have hsub : {q : ℕ | q.Prime ∧ 3 ≤ q ∧ q ≤ X ∧ ¬ (q ∈ GeoWeak ↔ q ∈ Weak)} ⊆
      ((((Finset.Icc 1 K).filter (fun k => ¬ (P k ∈ GeoWeak ↔ P k ∈ Weak))).image P : Finset ℕ) : Set ℕ) := by
    rintro q ⟨hq, h3, hqX, hd⟩
    obtain ⟨k, rfl⟩ := P_surj hq
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hd⟩, rfl⟩)
    · by_contra h0
      obtain rfl : k = 0 := by omega
      rw [P_zero] at h3; omega
    · have := P_mono.lt_iff_lt.1 (lt_of_le_of_lt hqX h2)
      omega
  have hc := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
  have hc2 := hc.trans Finset.card_image_le
  calc _ ≤ (((Finset.Icc 1 K).filter (fun k => ¬ (P k ∈ GeoWeak ↔ P k ∈ Weak))).card : ℝ) := by exact_mod_cast hc2
    _ ≤ 2 * Real.sqrt (P K) := sumbound K
    _ ≤ _ := by
      have := Real.sqrt_le_sqrt (show ((P K : ℕ) : ℝ) ≤ X by exact_mod_cast h1)
      linarith

lemma clause3 (q : ℕ) (h5 : 5 ≤ q) (hq : q.Prime) (hq2 : (q + 2).Prime) :
    q + 2 ∈ GeoWeak ∧ q ∉ GeoWeak := by
  obtain ⟨k, rfl⟩ := P_surj hq
  obtain ⟨j, hj⟩ := P_surj hq2
  have hk : 2 ≤ k := by
    by_contra hlt
    have := P_mono.monotone (show k ≤ 1 by omega)
    rw [P_one] at this; omega
  have hkj : k < j := P_mono.lt_iff_lt.1 (by omega)
  have o1 := P_odd (k := k - 1) (by omega)
  have o2 := P_odd (k := k) (by omega)
  have o3 := P_odd (k := k + 1) (by omega)
  have o4 := P_odd (k := k + 2) (by omega)
  have l1 : P (k - 1) < P k := P_mono (by omega)
  have l2 : P k < P (k + 1) := P_mono (by omega)
  have l3 : P (k + 1) ≤ P j := P_mono.monotone hkj
  have l4 : P (k + 1) < P (k + 2) := P_mono (by omega)
  have e : P (k + 1) = P k + 2 := by omega
  constructor
  · rw [← e, geo_iff (by omega)]
    change _ < P k * P (k + 2)
    -- P k + 4 is divisible by 3 or P k is; so the next prime is at distance at least 4
    have h3 : P (k + 2) ≠ P k + 4 := by
      intro h
      have d : ∀ i, 1 < i → ¬ 3 ∣ P i := by
        intro i hi hd
        have h1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (P_prime i)).1 hd
        have h2 := P_mono hi
        rw [P_one] at h2; omega
      have d1 := d k (by omega)
      have d2 := d (k + 1) (by omega)
      have d3 := d (k + 2) (by omega)
      have h0 : P k % 3 = 0 ∨ P k % 3 = 1 ∨ P k % 3 = 2 := by omega
      rw [e] at d2
      rw [h] at d3
      rcases h0 with h0 | h0 | h0 <;> omega
    have h6 : P k + 6 ≤ P (k + 2) := by omega
    rw [e]
    nlinarith
  · rw [geo_iff (by omega), e, not_lt]
    have : P (k - 1) + 2 ≤ P k := by omega
    have : P (k - 1) * (P k + 2) ≤ (P k - 2) * (P k + 2) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨m, hm⟩ : ∃ m, P k = m + 2 := ⟨P k - 2, by omega⟩
    rw [hm] at this ⊢
    simp only [Nat.add_sub_cancel] at this
    nlinarith

end A068828c2

theorem OMA.solution : type_of% @OMA.S_oeis_a068828_c2.main :=
  ⟨A068828c2.clause1, A068828c2.clause2, A068828c2.clause3⟩
