import OMAStatements.S_mo_297153_c2
import Mathlib

namespace FredholmAux

lemma summ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun n : ℕ => r ^ (2 ^ n)) :=
  Summable.of_nonneg_of_le (fun _ => pow_nonneg hr0 _)
    (fun _ => pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_two_pow_self).le)
    (summable_geometric_of_lt_one hr0 hr1)

lemma tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (N : ℕ) :
    ∑' m : ℕ, r ^ (2 ^ (m + (N + 1))) ≤ 2 * r ^ (2 ^ (N + 1)) := by
  have hr1' : r < 1 := by linarith
  have hs1 : Summable (fun m : ℕ => r ^ (2 ^ (m + (N + 1)))) :=
    (summable_nat_add_iff (f := fun n : ℕ => r ^ (2 ^ n)) (N + 1)).2 (summ hr0 hr1')
  have hs2 : Summable (fun m : ℕ => r ^ (2 ^ (N + 1)) * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1').mul_left _
  have hterm : ∀ m : ℕ, r ^ (2 ^ (m + (N + 1))) ≤ r ^ (2 ^ (N + 1)) * r ^ m := by
    intro m
    rw [← pow_add]
    apply pow_le_pow_of_le_one hr0 hr1'.le
    have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
    rw [show 2 ^ (m + (N + 1)) = 2 ^ m * 2 ^ (N + 1) from pow_add 2 m (N + 1)]
    have h3 : m * 1 ≤ m * 2 ^ (N + 1) := Nat.mul_le_mul_left m h2
    have h4 : (m + 1) * 2 ^ (N + 1) ≤ 2 ^ m * 2 ^ (N + 1) := Nat.mul_le_mul_right _ h1
    rw [add_mul, one_mul] at h4
    omega
  calc ∑' m : ℕ, r ^ (2 ^ (m + (N + 1))) ≤ ∑' m : ℕ, r ^ (2 ^ (N + 1)) * r ^ m :=
        hs1.tsum_le_tsum hterm hs2
    _ = r ^ (2 ^ (N + 1)) * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1']
    _ ≤ 2 * r ^ (2 ^ (N + 1)) := by
        have h1 : (1 - r)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        have h2 : 0 ≤ r ^ (2 ^ (N + 1)) := pow_nonneg hr0 _
        calc r ^ (2 ^ (N + 1)) * (1 - r)⁻¹ ≤ r ^ (2 ^ (N + 1)) * 2 :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = 2 * r ^ (2 ^ (N + 1)) := mul_comm _ _

lemma irr (b : ℕ) (hb : 2 ≤ b) : Irrational (∑' n : ℕ, ((b : ℝ)⁻¹) ^ (2 ^ n)) := by
  set r : ℝ := (b : ℝ)⁻¹ with hr
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hr0 : 0 < r := inv_pos.2 hbpos
  have hr1 : r ≤ 1 / 2 := by
    rw [hr, inv_le_comm₀ hbpos (by norm_num)]
    norm_num
    linarith
  have hs := summ hr0.le (by linarith)
  rw [irrational_iff_ne_rational]
  intro p q hq hF
  set N := 2 * q.natAbs with hNdef
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  set S := ∑ i ∈ Finset.range (N + 1), r ^ (2 ^ i) with hSdef
  set T := ∑' i : ℕ, r ^ (2 ^ (i + (N + 1))) with hTdef
  have hT0 : 0 < T :=
    ((summable_nat_add_iff (f := fun n : ℕ => r ^ (2 ^ n)) (N + 1)).2 hs).tsum_pos (fun i => by positivity) 0 (by positivity)
  have hT1 : T ≤ 2 * r ^ (2 ^ (N + 1)) := tail_le hr0.le hr1 N
  set M : ℕ := b ^ (2 ^ N) with hMdef
  have hMr : (M : ℝ) * r ^ (2 ^ N) = 1 := by
    rw [hMdef, hr]
    push_cast
    rw [inv_pow]
    exact mul_inv_cancel₀ (by positivity)
  have hS : ∃ Z : ℤ, (M : ℝ) * S = Z := by
    refine ⟨∑ i ∈ Finset.range (N + 1), (b : ℤ) ^ (2 ^ N - 2 ^ i), ?_⟩
    push_cast
    rw [hSdef, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : 2 ^ i ≤ 2 ^ N :=
      Nat.pow_le_pow_right (by norm_num) (by simp at hi; omega)
    have e : (b : ℝ) ^ (2 ^ N) = (b : ℝ) ^ (2 ^ N - 2 ^ i) * (b : ℝ) ^ (2 ^ i) := by
      rw [← pow_add, Nat.sub_add_cancel hiN]
    rw [hMdef, hr]
    push_cast
    rw [e, inv_pow]
    field_simp
  obtain ⟨Z, hZ⟩ := hS
  have hF' : (q : ℝ) * ∑' n : ℕ, r ^ (2 ^ n) = p := by
    rw [hF]; field_simp
  set K : ℤ := p * M - q * Z with hKdef
  have hK : (K : ℝ) = q * M * T := by
    rw [hKdef]
    push_cast
    rw [← hF', ← hsplit, ← hZ]
    ring
  have hMpos : (0 : ℝ) < M := by positivity
  have hqpos : (0 : ℝ) < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have habs : |(K : ℝ)| = |(q : ℝ)| * M * T := by
    rw [hK, abs_mul, abs_mul, abs_of_pos hMpos, abs_of_pos hT0]
  have hlow : 0 < |(K : ℝ)| := by rw [habs]; positivity
  have hN : N < M := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ 2 ^ (2 ^ N) := Nat.pow_le_pow_right (by norm_num) h1.le
    have h3 : 2 ^ (2 ^ N) ≤ b ^ (2 ^ N) := Nat.pow_le_pow_left hb _
    omega
  have hqN : (2 : ℝ) * |(q : ℝ)| = N := by
    rw [hNdef, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    norm_num
  have hM : (2 : ℝ) * |(q : ℝ)| < M := by rw [hqN]; exact_mod_cast hN
  have hup : |(K : ℝ)| < 1 := by
    rw [habs]
    have e2 : r ^ (2 ^ (N + 1)) = r ^ (2 ^ N) * r ^ (2 ^ N) := by
      rw [pow_succ, pow_mul, sq]
    have hrN : 0 < r ^ (2 ^ N) := by positivity
    calc |(q : ℝ)| * M * T ≤ |(q : ℝ)| * M * (2 * r ^ (2 ^ (N + 1))) := by gcongr
      _ = 2 * |(q : ℝ)| * r ^ (2 ^ N) * ((M : ℝ) * r ^ (2 ^ N)) := by rw [e2]; ring
      _ = 2 * |(q : ℝ)| * r ^ (2 ^ N) := by rw [hMr, mul_one]
      _ < M * r ^ (2 ^ N) := by gcongr
      _ = 1 := hMr
  rw [← Int.cast_abs] at hlow hup
  have h1 : (0 : ℤ) < |K| := by exact_mod_cast hlow
  have h2 : |K| < 1 := by exact_mod_cast hup
  omega

lemma feq (β : ℂ) (hβ : ‖β‖ < 1) :
    ∑' n : ℕ, β ^ (2 ^ n) = β + ∑' n : ℕ, (β ^ 2) ^ (2 ^ n) := by
  have hs : Summable (fun n : ℕ => β ^ (2 ^ n)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hβ) (fun n => ?_)
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hβ.le (Nat.lt_two_pow_self).le
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, pow_one]
  congr 1
  apply tsum_congr
  intro n
  rw [← pow_mul, ← pow_succ']

end FredholmAux

theorem OMA.solution : type_of% @OMA.S_mo_297153_c2.main :=
  ⟨FredholmAux.irr, FredholmAux.feq⟩
