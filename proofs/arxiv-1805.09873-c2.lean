import OMAStatements.S_arxiv_1805_09873_c2
import Mathlib

namespace OMA.P_arxiv_1805_09873_c2

open OMA.S_arxiv_1805_09873_c2 Pointwise

lemma image_shift {n : ℕ} (S : Set (Sample n)) (ℓ y : Sample n)
    (h1 : ∀ s ∈ S, s + ℓ ∈ S) (h2 : ∀ s ∈ S, s - ℓ ∈ S) :
    (fun s => ‖y + ℓ - s‖ ^ 2) '' S = (fun s => ‖y - s‖ ^ 2) '' S := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s - ℓ, h2 s hs, ?_⟩
    show ‖y - (s - ℓ)‖ ^ 2 = ‖y + ℓ - s‖ ^ 2
    congr 2
    abel
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + ℓ, h1 s hs, ?_⟩
    show ‖y + ℓ - (s + ℓ)‖ ^ 2 = ‖y - s‖ ^ 2
    congr 2
    abel

lemma image_scale {n : ℕ} (S : Set (Sample n)) (y : Sample n) (c : ℝ) (hc : 0 < c)
    (h1 : ∀ s ∈ S, c • s ∈ S) (h2 : ∀ s ∈ S, c⁻¹ • s ∈ S) :
    (fun s => ‖c • y - s‖ ^ 2) '' S = (c ^ 2) • ((fun s => ‖y - s‖ ^ 2) '' S) := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨‖y - c⁻¹ • s‖ ^ 2, ⟨c⁻¹ • s, h2 s hs, rfl⟩, ?_⟩
    show c ^ 2 • ‖y - c⁻¹ • s‖ ^ 2 = ‖c • y - s‖ ^ 2
    have e : c • y - s = c • (y - c⁻¹ • s) := by
      rw [smul_sub, smul_inv_smul₀ hc.ne']
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_eq_mul]
    ring
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨c • s, h1 s hs, ?_⟩
    show ‖c • y - c • s‖ ^ 2 = c ^ 2 • ‖y - s‖ ^ 2
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_eq_mul]
    ring

lemma conc_shift {n : ℕ} (x : Fin n → ℝ) (ℓ : Sample n) (a b : ℝ)
    (hℓ : ∀ i, ℓ i = a + b * x i) (s : Sample n) (hs : s ∈ concaveValues x) :
    s + ℓ ∈ concaveValues x := by
  intro i j k hij hjk
  have h := hs i j k hij hjk
  simp only [PiLp.add_apply, hℓ]
  have e : (s j + (a + b * x j) - (s i + (a + b * x i))) * (x k - x j) -
      (s k + (a + b * x k) - (s j + (a + b * x j))) * (x j - x i) =
      (s j - s i) * (x k - x j) - (s k - s j) * (x j - x i) := by ring
  linarith

lemma conc_scale {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) (s : Sample n)
    (hs : s ∈ concaveValues x) : t • s ∈ concaveValues x := by
  intro i j k hij hjk
  have h := mul_le_mul_of_nonneg_left (hs i j k hij hjk) ht.le
  simp only [PiLp.smul_apply, smul_eq_mul]
  have e1 : (t * s j - t * s i) * (x k - x j) = t * ((s j - s i) * (x k - x j)) := by ring
  have e2 : (t * s k - t * s j) * (x j - x i) = t * ((s k - s j) * (x j - x i)) := by ring
  rw [e1, e2]
  exact h

lemma neg_aff {n : ℕ} (x : Fin n → ℝ) (ℓ : Sample n) (a b : ℝ)
    (hℓ : ∀ i, ℓ i = a + b * x i) : ∀ i, (-ℓ) i = -a + -b * x i := by
  intro i
  rw [PiLp.neg_apply, hℓ]
  ring

end OMA.P_arxiv_1805_09873_c2

open OMA.S_arxiv_1805_09873_c2 OMA.P_arxiv_1805_09873_c2 Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09873_c2.main := by
  intro n x _ k₀ y
  refine ⟨?_, ?_, ?_⟩
  · unfold lrStat minRSS
    have hz : (0 : Sample (n + 1)) ∈ concaveValues x ∩ {r | r k₀ = 0} := by
      refine ⟨?_, ?_⟩
      · intro i j k _ _
        simp
      · simp
    have hb : BddBelow ((fun s => ‖y - s‖ ^ 2) '' concaveValues x) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      positivity
    have := csInf_le_csInf hb (Set.Nonempty.image _ ⟨0, hz⟩) (Set.image_mono Set.inter_subset_left)
    linarith
  · intro ℓ a b hℓ h0
    unfold lrStat minRSS
    have hK1 : ∀ s ∈ concaveValues x, s + ℓ ∈ concaveValues x := conc_shift x ℓ a b hℓ
    have hK2 : ∀ s ∈ concaveValues x, s - ℓ ∈ concaveValues x := by
      intro s hs
      rw [sub_eq_add_neg]
      exact conc_shift x (-ℓ) (-a) (-b) (neg_aff x ℓ a b hℓ) s hs
    rw [image_shift _ ℓ y hK1 hK2]
    rw [image_shift _ ℓ y]
    · rintro s ⟨hs, hs0⟩
      refine ⟨hK1 s hs, ?_⟩
      simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hs0 ⊢
      rw [hs0, h0]
      ring
    · rintro s ⟨hs, hs0⟩
      refine ⟨hK2 s hs, ?_⟩
      simp only [Set.mem_ofPred_eq, PiLp.sub_apply] at hs0 ⊢
      rw [hs0, h0]
      ring
  · intro c hc
    unfold lrStat minRSS
    have hci : 0 < c⁻¹ := inv_pos.mpr hc
    rw [image_scale _ y c hc (fun s hs => conc_scale x c hc s hs)
      (fun s hs => conc_scale x c⁻¹ hci s hs)]
    rw [image_scale _ y c hc]
    · rw [Real.sInf_smul_of_nonneg (by positivity), Real.sInf_smul_of_nonneg (by positivity),
        smul_eq_mul, smul_eq_mul]
      ring
    · rintro s ⟨hs, hs0⟩
      refine ⟨conc_scale x c hc s hs, ?_⟩
      simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hs0 ⊢
      rw [hs0, mul_zero]
    · rintro s ⟨hs, hs0⟩
      refine ⟨conc_scale x c⁻¹ hci s hs, ?_⟩
      simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hs0 ⊢
      rw [hs0, mul_zero]
