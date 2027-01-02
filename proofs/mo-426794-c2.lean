import OMAStatements.S_mo_426794_c2
import Mathlib

namespace W426794
open OMA.S_mo_426794_c2 Filter Topology

private lemma mass_succ (a b : ℕ) (h : a ≤ b) : mass a (b + 1) = mass a b + 1 / ((b : ℝ) + 1) := by
  unfold mass
  rw [Finset.sum_Ioc_succ_top h]; push_cast; rfl

private lemma mass_self (a : ℕ) : mass a a = 0 := by simp [mass]

private lemma mass_mono {a b c : ℕ} (h : b ≤ c) : mass a b ≤ mass a c := by
  unfold mass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h) fun _ _ _ => by positivity

private lemma mass_one (a : ℕ) : mass a (a + 1) = 1 / ((a : ℝ) + 1) := by
  rw [mass_succ a a le_rfl, mass_self, zero_add]

private lemma mass_lt {a b : ℕ} (h : a < b) : mass b (b + 1) < mass a b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [mass_one, mass_succ a c (by omega)]
  have h1 : 0 ≤ mass a c := by unfold mass; positivity
  have h2 : 1 / (((c + 1 : ℕ) : ℝ) + 1) < 1 / ((c : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
  linarith

private lemma single_step {k l : ℕ} (hk : 1 ≤ k) (hl : k + 1 < l) (h : mass (k + 1) l < mass k (k + 1)) :
    l = k + 2 := by
  by_contra hne
  have h1 : mass (k + 1) (k + 1 + 1 + 1) ≤ mass (k + 1) l := mass_mono (by omega)
  rw [mass_succ _ _ (by omega), mass_one] at h1
  rw [mass_one k] at h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 1 / ((k : ℝ) + 1) < 1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (((k + 1 + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private lemma play_mono {K : ℕ → ℕ} (h : IsPlay K) : StrictMono K := strictMono_nat_of_lt_succ fun n => (h.2 n).1

private lemma forced {K : ℕ → ℕ} (h : IsPlay K) (n : ℕ) (hn : 1 ≤ n) (h1 : K (n + 1) = K n + 1) :
    ∀ m, n ≤ m → K (m + 1) = K m + 1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h1
  | succ m hm ih =>
    have hK : 1 ≤ K m := by
      have := play_mono h (show 0 < m by omega)
      omega
    have h2 := h.2 (m + 1)
    have h3 := h2.2 (by omega)
    simp only [Nat.add_sub_cancel] at h3
    rw [ih] at h3 ⊢
    exact single_step hK (by have := h2.1; rw [ih] at this; exact this) h3

private noncomputable def alt (n : ℕ) : ℝ := ∑ i ∈ Finset.Ioc 0 n, (-1) ^ (i + 1) / (i : ℝ)

private lemma alt_succ (n : ℕ) : alt (n + 1) = alt n + (-1) ^ n / ((n : ℝ) + 1) := by
  unfold alt
  rw [Finset.sum_Ioc_succ_top (by omega)]; push_cast; ring

private lemma alt_two (n : ℕ) : alt (2 * n) = (harmonic (2 * n) : ℝ) - harmonic n := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, alt_succ, alt_succ, ih, harmonic_succ, harmonic_succ, harmonic_succ]
    have e1 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; simp
    have e2 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, e1]; ring
    rw [e1, e2]; push_cast
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring

private lemma alt_tendsto : Tendsto alt atTop (𝓝 (Real.log 2)) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have h3 : Tendsto (fun n : ℕ => alt (2 * n)) atTop (𝓝 (Real.log 2)) := by
    have := ((h1.comp h2).sub h1).add_const (Real.log 2)
    rw [sub_self, zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    rw [alt_two]; push_cast
    rw [Real.log_mul (by norm_num) this]; ring
  have h4 : Tendsto (fun n : ℕ => alt (2 * n + 1)) atTop (𝓝 (Real.log 2)) := by
    have h5 : Tendsto (fun n : ℕ => 1 / (((2 * n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h2
    have := h3.add h5
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [alt_succ, pow_mul]; simp
  rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h3 ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp h4 ε hε
  refine ⟨2 * N + 2 * M + 1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
  · exact hN c (by omega)
  · exact hM c (by omega)

private lemma exists_sign {K : ℕ → ℕ} (h : IsPlay K) :
    ∃ s : ℕ → ℝ, ∀ n i, K n < i → i ≤ K (n + 1) → s i = (-1) ^ n := by
  classical
  refine ⟨fun i => if h : ∃ n, K n < i ∧ i ≤ K (n + 1) then (-1) ^ h.choose else 0, fun n i h1 h2 => ?_⟩
  have hex : ∃ n, K n < i ∧ i ≤ K (n + 1) := ⟨n, h1, h2⟩
  have hs := hex.choose_spec
  simp only [hex, dif_pos]
  have a1 := (play_mono h).lt_iff_lt.mp (h1.trans_le hs.2)
  have a2 := (play_mono h).lt_iff_lt.mp (hs.1.trans_le h2)
  congr 1; omega

private lemma value_tail {K : ℕ → ℕ} {s : ℕ → ℝ} (m : ℕ)
    (hs : ∀ n i, K n < i → i ≤ K (n + 1) → s i = (-1) ^ n) (h1 : ∀ n, m ≤ n → K (n + 1) = K n + 1) :
    Tendsto (fun N => ∑ i ∈ Finset.Ioc 0 N, s i / (i : ℝ)) atTop
      (𝓝 (∑ i ∈ Finset.Ioc 0 (K m), s i / (i : ℝ) + (-1) ^ (m + K m) * (Real.log 2 - alt (K m)))) := by
  have hK : ∀ j, K (m + j) = K m + j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, h1 _ (by omega), ih]; ring
  have key : ∀ j, ∑ i ∈ Finset.Ioc 0 (K m + j), s i / (i : ℝ) =
      ∑ i ∈ Finset.Ioc 0 (K m), s i / (i : ℝ) + (-1) ^ (m + K m) * (alt (K m + j) - alt (K m)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih, alt_succ,
        hs (m + j) (K m + j + 1) (by rw [hK]; omega) (by have := hK (j + 1); rw [← add_assoc] at this; omega)]
      have : (-1 : ℝ) ^ (m + j) = (-1) ^ (m + K m) * (-1) ^ (K m + j) := by
        rw [← pow_add, show m + K m + (K m + j) = 2 * K m + (m + j) by ring,
          pow_add _ (2 * K m), pow_mul]; simp
      rw [this]; push_cast; ring
  have h2 : Tendsto (fun N => ∑ i ∈ Finset.Ioc 0 (K m), s i / (i : ℝ) + (-1) ^ (m + K m) * (alt N - alt (K m)))
      atTop (𝓝 (∑ i ∈ Finset.Ioc 0 (K m), s i / (i : ℝ) + (-1) ^ (m + K m) * (Real.log 2 - alt (K m)))) :=
    ((alt_tendsto.sub_const _).const_mul _).const_add _
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (K m)] with N hN
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [key]

private def plus (l : List ℕ) : ℕ := l.getLast?.getD 0 + 1

private lemma plus_hist (K : ℕ → ℕ) (n : ℕ) : plus (history K n) = K n + 1 := by
  simp [plus, history, List.range_succ]

private lemma plus_legal (p : ℕ) : LegalStrategy p plus := by
  intro K n h0 h _
  rw [plus_hist]
  have e1 : Function.update K (n + 1) (K n + 1) n = K n := Function.update_of_ne (by omega) _ _
  have e2 : Function.update K (n + 1) (K n + 1) (n - 1) = K (n - 1) := Function.update_of_ne (by omega) _ _
  unfold LegalMove
  rw [e1, e2, Function.update_self]
  refine ⟨by omega, fun hn => mass_lt ?_⟩
  have := (h (n - 1) (by omega)).1
  rwa [Nat.sub_add_cancel hn] at this

private lemma value_r {K : ℕ → ℕ} (h : IsPlay K) (h1 : ∀ n, 1 ≤ n → K (n + 1) = K n + 1) (x : ℝ) :
    HasValue K x ↔ x = r (K 1) := by
  have key : ∀ s : ℕ → ℝ, (∀ n i, K n < i → i ≤ K (n + 1) → s i = (-1) ^ n) →
      Tendsto (fun N => ∑ i ∈ Finset.Ioc 0 N, s i / (i : ℝ)) atTop (𝓝 (r (K 1))) := by
    intro s hs
    have := value_tail 1 hs h1
    have e : ∑ i ∈ Finset.Ioc 0 (K 1), s i / (i : ℝ) = mass 0 (K 1) := by
      unfold mass
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ioc] at hi
      rw [hs 0 i (by rw [h.1]; exact hi.1) hi.2, pow_zero]
    rw [e, add_comm 1 (K 1)] at this
    exact this
  constructor
  · rintro ⟨s, hs, ht⟩
    exact tendsto_nhds_unique ht (key s hs)
  · rintro rfl
    obtain ⟨s, hs⟩ := exists_sign h
    exact ⟨s, hs, key s hs⟩

private lemma two_wins (A : Set ℝ) (hA : ∀ k, 1 ≤ k → r k ∉ A) : PlayerTwoWins A := by
  refine ⟨plus, plus_legal 1, fun K hK hf => ?_⟩
  rintro ⟨x, hx, hv⟩
  have h2 : K (1 + 1) = K 1 + 1 := by rw [hf 1 rfl, plus_hist]
  rw [value_r hK (forced hK 1 le_rfl h2)] at hv
  subst hv
  have := play_mono hK (show 0 < 1 by omega)
  exact hA _ (by omega) hx

private lemma one_wins (A : Set ℝ) (h1 : Real.log 2 ∈ A) (h2 : 1 - Real.log 2 ∈ A) : PlayerOneWins A := by
  refine ⟨plus, plus_legal 0, fun K hK hf => ?_⟩
  have k0 := hK.1
  have k1 : K 1 = 1 := by have := hf 0 rfl; rw [plus_hist, k0] at this; exact this
  have k3 : K (2 + 1) = K 2 + 1 := by rw [hf 2 rfl, plus_hist]
  obtain ⟨s, hs⟩ := exists_sign hK
  have ht := value_tail 2 hs (forced hK 2 (by omega) k3)
  have l1 := hK.2 1
  have l2 := l1.2 (by omega)
  have l1 := l1.1
  simp only [Nat.sub_self] at l2
  rw [show 1 + 1 = 2 by rfl] at l1 l2
  rw [k0, k1] at l2
  rw [k1] at l1
  have s1 : s 1 = 1 := by simpa using hs 0 1 (by omega) (by rw [zero_add, k1])
  have s2 : s 2 = -1 := by simpa using hs 1 2 (by omega) (by show 2 ≤ K 2; omega)
  have hle : K 2 ≤ 3 := by
    by_contra hc
    have := mass_mono (a := 1) (show 4 ≤ K 2 by omega)
    have e4 : mass 1 4 = 1 / 2 + 1 / 3 + 1 / 4 := by
      rw [mass_succ 1 3 (by omega), mass_succ 1 2 (by omega), mass_one]; norm_num
    have e1 : mass 0 1 = 1 := by rw [mass_one 0]; norm_num
    rw [e4] at this; rw [e1] at l2
    norm_num at this; linarith
  have hc : K 2 = 2 ∨ K 2 = 3 := by omega
  rcases hc with hc | hc
  · refine ⟨_, ?_, s, hs, ht⟩
    rw [hc]
    convert h1 using 1
    have : Finset.Ioc 0 2 = ({1, 2} : Finset ℕ) := by decide
    simp [alt, this, s1, s2]; ring
  · refine ⟨_, ?_, s, hs, ht⟩
    have s3 : s 3 = -1 := by simpa using hs 1 3 (by omega) (by show 3 ≤ K 2; omega)
    rw [hc]
    convert h2 using 1
    have : Finset.Ioc 0 3 = ({1, 2, 3} : Finset ℕ) := by decide
    simp [alt, this, s1, s2, s3]; ring

private lemma play_r (k : ℕ) (hk : 1 ≤ k) : IsPlay (fun n => if n = 0 then 0 else k + n - 1) := by
  refine ⟨by simp, fun n => ?_⟩
  unfold LegalMove
  rcases n with _ | n
  · simp; omega
  · refine ⟨by simp, fun _ => ?_⟩
    have e : k + (n + 1 + 1) - 1 = k + n + 1 := by omega
    have e' : k + (n + 1) - 1 = k + n := by omega
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, e, e']
    apply mass_lt
    split_ifs <;> omega

end W426794

open W426794 in
theorem OMA.solution : type_of% @OMA.S_mo_426794_c2.main := by
  refine ⟨fun K hK n hn h => forced hK n hn h, one_wins, fun k hk => ⟨play_r k hk, ?_⟩, two_wins⟩
  rw [value_r (play_r k hk) (by intro n hn; rcases n with _ | n <;> simp at hn ⊢ <;> omega)]
  simp
