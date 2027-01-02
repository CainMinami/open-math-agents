import OMAStatements.S_arxiv_2307_02515_c2
import Mathlib

namespace P2307
open OMA.S_arxiv_2307_02515_c2 Filter Topology

section pos
variable {d : ℕ} {K : Set (Fin d → ℝ)} [CompactSpace K]

/-- the mean as an operator -/
noncomputable def M (a : ℕ → ℕ →₀ ℝ) (T : ℕ → C(K, ℝ) →ₗ[ℝ] C(K, ℝ)) (n : ℕ) : C(K, ℝ) →ₗ[ℝ] C(K, ℝ) :=
  ∑ k ∈ (a n).support, a n k • T k

lemma M_apply (a : ℕ → ℕ →₀ ℝ) (T : ℕ → C(K, ℝ) →ₗ[ℝ] C(K, ℝ)) (n : ℕ) (f : C(K, ℝ)) :
    M a T n f = mean a (fun k => T k f) n := by
  simp [M, mean, LinearMap.sum_apply]

lemma M_pos {a : ℕ → ℕ →₀ ℝ} {T : ℕ → C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} (ha : ∀ n k, 0 ≤ a n k) (hT : ∀ k, Pos (T k))
    (n : ℕ) : Pos (M a T n) := by
  intro f hf
  rw [M_apply, mean]
  exact Finset.sum_nonneg fun k _ => smul_nonneg (ha n k) (hT k f hf)

lemma dist_sq_le (x y : K) : dist x y ^ 2 ≤ ∑ j, (x.1 j - y.1 j) ^ 2 := by
  have h0 : 0 ≤ ∑ j, (x.1 j - y.1 j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : dist x y ≤ √(∑ j, (x.1 j - y.1 j) ^ 2) := by
    rw [Subtype.dist_eq, dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro j
    rw [Real.dist_eq]
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun j => (x.1 j - y.1 j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  calc dist x y ^ 2 ≤ √(∑ j, (x.1 j - y.1 j) ^ 2) ^ 2 := pow_le_pow_left₀ dist_nonneg this 2
    _ = _ := Real.sq_sqrt h0

/-- The modulus estimate. -/
lemma modulus (f : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ x y : K, |f y - f x| ≤ ε + C * ∑ j, (y.1 j - x.1 j) ^ 2 := by
  have huc := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  refine ⟨2 * ‖f‖ / δ ^ 2, by positivity, fun x y => ?_⟩
  have h0 : 0 ≤ ∑ j, (y.1 j - x.1 j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ 2 * ‖f‖ / δ ^ 2 * ∑ j, (y.1 j - x.1 j) ^ 2 := by positivity
  by_cases hd : dist y x < δ
  · have := h hd
    rw [Real.dist_eq] at this
    linarith
  · push Not at hd
    have h1 : |f y - f x| ≤ 2 * ‖f‖ := by
      have h2 := f.norm_coe_le_norm y
      have h3 := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at h2 h3
      linarith [abs_sub (f y) (f x)]
    have h4 : δ ^ 2 ≤ ∑ j, (y.1 j - x.1 j) ^ 2 := (pow_le_pow_left₀ hδ.le hd 2).trans (dist_sq_le y x)
    have h5 : 2 * ‖f‖ ≤ 2 * ‖f‖ / δ ^ 2 * ∑ j, (y.1 j - x.1 j) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith

/-- error function -/
noncomputable def D (S : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)) : C(K, ℝ) :=
  S (sumSq K) - (2 : ℝ) • ∑ j, coord K j * S (coord K j) + sumSq K * S 1

lemma Pos.mono {S : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} (hS : Pos S) {f g : C(K, ℝ)} (h : f ≤ g) (x : K) : S f x ≤ S g x := by
  have := hS (g - f) (sub_nonneg.2 h)
  rw [map_sub] at this
  have := this x
  simp at this; linarith

lemma est {S : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} (hS : Pos S) (f : C(K, ℝ)) {ε C : ℝ}
    (h : ∀ x y : K, |f y - f x| ≤ ε + C * ∑ j, (y.1 j - x.1 j) ^ 2) (x : K) :
    |S f x - f x * S 1 x| ≤ ε * S 1 x + C * D S x := by
  let g : C(K, ℝ) := ε • 1 + C • (sumSq K - (2 : ℝ) • ∑ j, x.1 j • coord K j + (sumSq K x) • 1)
  have hg : ∀ y, g y = ε + C * ∑ j, (y.1 j - x.1 j) ^ 2 := by
    intro y
    simp only [g, sumSq, coord, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_mk, smul_eq_mul, mul_one,
      ContinuousMap.coe_smul, Pi.smul_apply]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hSg : S g x = ε * S 1 x + C * D S x := by
    simp only [g, D, map_add, map_smul, map_sub, map_sum, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul, ContinuousMap.mul_apply]
    simp [coord]
  have h1 : f - f x • 1 ≤ g := by
    intro y; show (f - f x • 1) y ≤ g y; rw [hg]; simpa using (abs_le.1 (h x y)).2
  have h2 : f x • 1 - f ≤ g := by
    intro y; show (f x • 1 - f) y ≤ g y; rw [hg]
    have := (abs_le.1 (h x y)).1
    simp; linarith
  have h3 := Pos.mono hS h1 x
  have h4 := Pos.mono hS h2 x
  rw [hSg] at h3 h4
  simp only [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at h3 h4
  rw [abs_le]; constructor <;> linarith

lemma korovkin {l : Filter ℕ} {S : ℕ → C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} (hS : ∀ n, Pos (S n))
    (h1 : Tendsto (fun n => S n 1) l (𝓝 1)) (hc : ∀ j, Tendsto (fun n => S n (coord K j)) l (𝓝 (coord K j)))
    (hq : Tendsto (fun n => S n (sumSq K)) l (𝓝 (sumSq K))) (f : C(K, ℝ)) : Tendsto (fun n => S n f) l (𝓝 f) := by
  have hD : Tendsto (fun n => D (S n)) l (𝓝 0) := by
    have e : (0 : C(K, ℝ)) = sumSq K - (2 : ℝ) • ∑ j, coord K j * coord K j + sumSq K * 1 := by
      ext x
      simp only [sumSq, coord, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
        ContinuousMap.one_apply, ContinuousMap.zero_apply]
      simp only [← pow_two]
      ring
    rw [e]
    exact (hq.sub ((tendsto_finsetSum _ fun j _ => (hc j).const_mul _).const_smul _)).add (h1.const_mul _)
  have hm : Tendsto (fun n => S n f - f * S n 1) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨C, hC, h⟩ := modulus f (show 0 < η / 4 by linarith)
    have e1 : ∀ᶠ n in l, ‖S n 1 - 1‖ < 1 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 h1 1 one_pos
    have e2 : ∀ᶠ n in l, ‖D (S n)‖ < η / (4 * (C + 1)) := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hD (η / (4 * (C + 1))) (by positivity)
    filter_upwards [e1, e2] with n h1 h2
    rw [dist_zero_right, ContinuousMap.norm_lt_iff _ hη]
    intro x
    have h3 := est (hS n) f h x
    have h4 := (S n 1 - 1).norm_coe_le_norm x
    have h5 := (D (S n)).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h4 h5 ⊢
    have h6 := (abs_le.1 h4).2
    have h7 := (abs_le.1 h5).2
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.mul_apply] at h6 ⊢
    have h8 : C * D (S n) x ≤ η / 4 := by
      calc C * D (S n) x ≤ (C + 1) * (η / (4 * (C + 1))) := by
            apply (mul_le_mul_of_nonneg_left (h7.trans h2.le) hC).trans
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 4 := by field_simp
    have h9 : η / 4 * S n 1 x ≤ η / 4 * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h2 := hm.add (h1.const_mul f)
  simpa using h2
end pos

abbrev I := Set.Icc (0 : Fin 1 → ℝ) 1

def pt (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : I := ⟨fun _ => t, fun _ => h0, fun _ => h1⟩

def p0 : I := pt 0 le_rfl zero_le_one
noncomputable def p1 : I := pt (1/3) (by norm_num) (by norm_num)
noncomputable def p2 : I := pt (2/3) (by norm_num) (by norm_num)
def p3 : I := pt 1 zero_le_one le_rfl

noncomputable def U : C(I, ℝ) →ₗ[ℝ] C(I, ℝ) where
  toFun f := (1/2 : ℝ) • (f + (f p0 + 3 * f p2) • 1)
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp; ring

noncomputable def V : C(I, ℝ) →ₗ[ℝ] C(I, ℝ) where
  toFun f := (3 * f p1 + f p3) • 1
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp; ring

noncomputable def a (n : ℕ) : ℕ →₀ ℝ := Finsupp.single (2 * n) 2 + Finsupp.single (2 * n + 1) (-1)

noncomputable def T (k : ℕ) : C(I, ℝ) →ₗ[ℝ] C(I, ℝ) := if k % 2 = 0 then U else V

lemma mean_a {W : Type} [AddCommGroup W] [Module ℝ W] (s : ℕ → W) (n : ℕ) :
    mean a s n = (2 : ℝ) • s (2 * n) - s (2 * n + 1) := by
  have : mean a s n = (a n).sum fun k c => c • s k := rfl
  rw [this, a, Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  simp [sub_eq_add_neg]

lemma mean_T (f : C(I, ℝ)) (n : ℕ) : mean a (fun k => T k f) n = (2 : ℝ) • U f - V f := by
  rw [mean_a]
  simp [T, Nat.add_mod]

lemma val (f : C(I, ℝ)) (x : I) :
    ((2 : ℝ) • U f - V f) x = f x + (f p0 + 3 * f p2 - 3 * f p1 - f p3) := by
  simp [U, V]; ring

lemma counter : ∃ (a : ℕ → ℕ →₀ ℝ) (T : ℕ → C(I, ℝ) →ₗ[ℝ] C(I, ℝ)),
      Regular a ∧ (∀ k, Pos (T k)) ∧
      (∀ n, mean a (fun k => T k 1) n = 1 ∧ mean a (fun k => T k (coord _ 0)) n = coord _ 0 ∧
        mean a (fun k => T k (sumSq _)) n = sumSq _) ∧
      ∃ f, ¬ Filter.Tendsto (mean a fun k => T k f) Filter.atTop (nhds f) := by
  refine ⟨a, T, ?_, ?_, ?_, coord _ 0 ^ 3, ?_⟩
  · intro s L hs
    have h1 : Tendsto (fun n => 2 * n) atTop atTop := StrictMono.tendsto_atTop fun x y h => by omega
    have h2 : Tendsto (fun n => 2 * n + 1) atTop atTop := StrictMono.tendsto_atTop fun x y h => by omega
    have h3 := ((hs.comp h1).const_smul (2 : ℝ)).sub (hs.comp h2)
    have e : mean a s = fun n => (2 : ℝ) • s (2 * n) - s (2 * n + 1) := funext (mean_a s)
    rw [e]
    convert h3 using 2
    simp; ring
  · intro k f hf x
    have h : ∀ y, 0 ≤ f y := fun y => hf y
    have h0 := h p0; have h1 := h p1; have h2 := h p2; have h3 := h p3; have hx := h x
    show 0 ≤ T k f x
    unfold T
    split_ifs
    · simp [U]; linarith
    · simp [V]; linarith
  · intro n
    refine ⟨?_, ?_, ?_⟩ <;> rw [mean_T] <;> ext x <;> rw [val] <;>
      simp [coord, sumSq, p0, p1, p2, p3, pt] <;> norm_num
  · intro h
    have e : (mean a fun k => T k (coord I 0 ^ 3)) = fun _ => (2 : ℝ) • U (coord I 0 ^ 3) - V (coord I 0 ^ 3) :=
      funext (mean_T _)
    rw [e] at h
    have h1 := tendsto_nhds_unique h tendsto_const_nhds
    have h2 := congrArg (fun g : C(I, ℝ) => g p0) h1
    simp only [val] at h2
    simp [coord, p0, p1, p2, p3, pt] at h2
    norm_num at h2

end P2307

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515_c2.main := by
  refine ⟨?_, P2307.counter⟩
  intro d K _ a l T ha hT h1 hc hq f
  have e : ∀ g, (fun n => P2307.M a T n g) = OMA.S_arxiv_2307_02515_c2.mean a fun k => T k g :=
    fun g => funext fun n => P2307.M_apply a T n g
  have := P2307.korovkin (l := l) (S := P2307.M a T) (P2307.M_pos ha hT) (by rw [e]; exact h1)
    (fun j => by rw [e]; exact hc j) (by rw [e]; exact hq) f
  rw [e] at this
  exact this
