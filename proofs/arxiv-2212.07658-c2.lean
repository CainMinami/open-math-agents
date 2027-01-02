import OMAStatements.S_arxiv_2212_07658_c2
import Mathlib

namespace KC2_2212_07658

open OMA.S_arxiv_2212_07658_c2 Finset

/-- The monomial `∏_l y_{κ l}`. -/
def mono {d m : ℕ} (κ : Fin m → Fin d) (y : Fin d → ℝ) : ℝ := ∏ l, y (κ l)

lemma inner_pow {d : ℕ} (m : ℕ) (u v : Fin d → ℝ) :
    (∑ k, u k * v k) ^ m = ∑ κ : Fin m → Fin d, mono κ u * mono κ v := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, mono, ← Finset.prod_mul_distrib]

lemma quad {d N : ℕ} (p : ℕ) (a : ℝ) (x : Fin N → Fin d → ℝ) (c : Fin N → ℝ) :
    ∑ i, c i * (kernelMatrix p a x).mulVec c i =
      ∑ m ∈ range (p + 1), ∑ κ : Fin m → Fin d,
        (a ^ (p - m) * p.choose m) * (∑ i, c i * mono κ (x i)) ^ 2 := by
  have hK : ∀ i j, kernelMatrix p a x i j =
      ∑ m ∈ range (p + 1), ∑ κ : Fin m → Fin d,
        (a ^ (p - m) * p.choose m) * (mono κ (x i) * mono κ (x j)) := by
    intro i j
    simp only [kernelMatrix, Matrix.of_apply]
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    ring
  simp only [Matrix.mulVec, dotProduct, hK, sq, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ i, ∑ m ∈ range (p + 1), ∑ κ : Fin m → Fin d, ∑ j,
        c i * ((a ^ (p - m) * p.choose m) * (mono κ (x i) * mono κ (x j)) * c j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ m ∈ range (p + 1), ∑ κ : Fin m → Fin d, ∑ i, ∑ j,
        c i * ((a ^ (p - m) * p.choose m) * (mono κ (x i) * mono κ (x j)) * c j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

lemma mono_zero {d N : ℕ} (p : ℕ) (a : ℝ) (ha : 0 < a) (x : Fin N → Fin d → ℝ) (c : Fin N → ℝ)
    (hc : (kernelMatrix p a x).mulVec c = 0) :
    ∀ m ≤ p, ∀ κ : Fin m → Fin d, ∑ i, c i * mono κ (x i) = 0 := by
  have h0 := quad p a x c
  rw [hc] at h0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
  have hnn : ∀ m ∈ range (p + 1), 0 ≤ ∑ κ : Fin m → Fin d,
      (a ^ (p - m) * p.choose m) * (∑ i, c i * mono κ (x i)) ^ 2 := fun m _ =>
    Finset.sum_nonneg fun κ _ => mul_nonneg (by positivity) (sq_nonneg _)
  intro m hm κ
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0.symm m (by simp; omega)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun κ _ =>
    mul_nonneg (by positivity) (sq_nonneg _))).mp h1 κ (mem_univ _)
  have hpos : 0 < a ^ (p - m) * (p.choose m : ℝ) :=
    mul_pos (pow_pos ha _) (by exact_mod_cast Nat.choose_pos hm)
  have := (mul_eq_zero.mp h2).resolve_left hpos.ne'
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

lemma finset_mono {d N : ℕ} (p : ℕ) (x : Fin N → Fin d → ℝ) (c : Fin N → ℝ)
    (h : ∀ m ≤ p, ∀ κ : Fin m → Fin d, ∑ i, c i * mono κ (x i) = 0)
    (T : Finset (Fin N)) (k : Fin N → Fin d) (hT : T.card ≤ p) :
    ∑ i, c i * ∏ j ∈ T, x i (k j) = 0 := by
  have := h T.card hT (fun l => k (T.equivFin.symm l))
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold mono
  rw [← Finset.prod_coe_sort T]
  exact (Equiv.prod_comp T.equivFin.symm (fun j : T => x i (k j))).symm

theorem part1 {d N : ℕ} (p : ℕ) (a : ℝ) (ha : 0 < a) (x : Fin N → Fin d → ℝ)
    (hx : Function.Injective x) (hN : N ≤ p + 1) : (kernelMatrix p a x).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hc0
  funext i0
  have hz := mono_zero p a ha x c hc
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 := hz 0 (Nat.zero_le _) (fun l => l.elim0)
    simp only [mono, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    rw [Finset.sum_eq_single i0] at h0
    · exact h0
    · intro i _ hi; exact absurd (hx (funext fun k => k.elim0)) hi
    · intro h; exact absurd (mem_univ i0) h
  have hk : ∀ j, ∃ k, j ≠ i0 → x i0 k ≠ x j k := by
    intro j
    by_cases hj : j = i0
    · exact ⟨⟨0, hd⟩, fun h => absurd hj h⟩
    · have : x i0 ≠ x j := fun h => hj (hx h).symm
      obtain ⟨k, hk⟩ := Function.ne_iff.mp this
      exact ⟨k, fun _ => hk⟩
  choose k hk using hk
  set J := (univ : Finset (Fin N)).erase i0 with hJ
  have hsum : ∑ i, c i * ∏ j ∈ J, (x i (k j) + -x j (k j)) = 0 := by
    simp only [Finset.prod_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTJ : T ⊆ J := Finset.mem_powerset.mp hT
    have hcard : T.card ≤ p := by
      have := Finset.card_le_card hTJ
      rw [hJ, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      omega
    have := finset_mono p x c hz T k hcard
    calc ∑ i, c i * ((∏ j ∈ T, x i (k j)) * ∏ j ∈ J \ T, -x j (k j))
        = (∑ i, c i * ∏ j ∈ T, x i (k j)) * ∏ j ∈ J \ T, -x j (k j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = 0 := by rw [this, zero_mul]
  rw [Finset.sum_eq_single i0] at hsum
  · have hne : ∏ j ∈ J, (x i0 (k j) + -x j (k j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have := hk j (Finset.ne_of_mem_erase hj)
      intro h; apply this; linarith
    exact (mul_eq_zero.mp hsum).resolve_right hne
  · intro i _ hi
    have : ∏ j ∈ J, (x i (k j) + -x j (k j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, mem_univ _⟩) (by ring)
    rw [this, mul_zero]
  · intro h; exact absurd (mem_univ i0) h

theorem part2 {d N : ℕ} (a : ℝ) (hd : 0 < d) (hN : 2 ≤ N) :
    ∃ x : Fin N → Fin d → ℝ, Function.Injective x ∧ (kernelMatrix (N - 2) a x).det = 0 := by
  let k0 : Fin d := ⟨0, hd⟩
  let x : Fin N → Fin d → ℝ := fun i k => if k = k0 then (i : ℝ) else 0
  refine ⟨x, ?_, ?_⟩
  · intro i j h
    have := congrFun h k0
    simp only [x, if_pos rfl] at this
    exact Fin.ext (by exact_mod_cast this)
  · have hinner : ∀ i j : Fin N, ∑ k, x i k * x j k = (i : ℝ) * j := by
      intro i j
      rw [Finset.sum_eq_single k0]
      · simp [x]
      · intro b _ hb; simp [x, hb]
      · intro h; exact absurd (mem_univ _) h
    let A : Matrix (Fin N) (Fin (N - 1)) ℝ := Matrix.of fun i m =>
      (i : ℝ) ^ (m : ℕ) * a ^ (N - 2 - m) * ((N - 2).choose m)
    let B : Matrix (Fin (N - 1)) (Fin N) ℝ := Matrix.of fun m j => (j : ℝ) ^ (m : ℕ)
    have hAB : kernelMatrix (N - 2) a x = A * B := by
      ext i j
      simp only [kernelMatrix, Matrix.of_apply, hinner, Matrix.mul_apply, A, B]
      rw [add_comm, add_pow, show N - 2 + 1 = N - 1 by omega, Finset.sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    by_contra hdet
    have hunit : IsUnit (kernelMatrix (N - 2) a x) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have h1 := Matrix.rank_of_isUnit _ hunit
    have h2 : (kernelMatrix (N - 2) a x).rank ≤ N - 1 := by
      rw [hAB]
      exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
    rw [Fintype.card_fin] at h1
    omega

end KC2_2212_07658

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_07658_c2.main := by
  intro d N a ha
  exact ⟨fun p x hx hN => KC2_2212_07658.part1 p a ha x hx hN,
    fun hd hN => KC2_2212_07658.part2 a hd hN⟩
