import OMAStatements.S_mo_496234_c2
import Mathlib

namespace LipW3
open OMA.S_mo_496234_c2

private lemma lipK_compact (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [CompactSpace Y] (K : NNReal) : IsCompact (LipK K X Y) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have : ContinuousMap.toFun '' (LipK K X Y) = {f : X → Y | LipschitzWith K f} := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hf
        exact ⟨⟨f, hf.continuous⟩, hf, rfl⟩
    rw [this]
    apply IsClosed.isCompact
    simp only [lipschitzWith_iff_dist_le_mul, Set.ofPred_forall]
    refine isClosed_iInter (fun x => isClosed_iInter (fun y => ?_))
    exact isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
  · exact (LipschitzWith.uniformEquicontinuous _ K (fun f => f.2)).equicontinuous

private lemma comp_cont (X Y Z : Type) [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [CompactSpace X]
    [CompactSpace Y] [CompactSpace Z] (K L : NNReal) :
    ∃ c : LipK L Y Z × LipK K X Y → LipK (L * K) X Z,
      Continuous c ∧ ∀ p x, (c p : C(X, Z)) x = (p.1 : C(Y, Z)) ((p.2 : C(X, Y)) x) := by
  refine ⟨fun p => ⟨(p.1 : C(Y, Z)).comp (p.2 : C(X, Y)),
    show LipschitzWith (L * K) ((p.1 : C(Y, Z)) ∘ (p.2 : C(X, Y))) from
      (show LipschitzWith L (p.1 : C(Y, Z)) from p.1.2).comp
        (show LipschitzWith K (p.2 : C(X, Y)) from p.2.2)⟩, ?_,
    fun p x => rfl⟩
  apply Continuous.subtype_mk
  exact ContinuousMap.continuous_comp'.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))

/-- Near every Lipschitz map of the interval there is a Lipschitz map with a larger constant. -/
private lemma steep (n : ℕ) (f : C(unitInterval, unitInterval)) (hf : LipschitzWith n f) (ε : ℝ)
    (hε : 0 < ε) : ∃ g ∈ Lip unitInterval unitInterval, dist g f < ε ∧ ¬ LipschitzWith n g := by
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e < ε ∧ e ≤ 1 / 4 :=
    ⟨min (ε / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, |s| = 1 ∧ ((s = 1 ∧ (f 0 : ℝ) ≤ 1 / 2) ∨ (s = -1 ∧ 1 / 2 ≤ (f 0 : ℝ))) := by
    rcases le_total (f 0 : ℝ) (1 / 2) with h | h
    · exact ⟨1, by simp, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-1, by simp, Or.inr ⟨rfl, h⟩⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set M : ℝ := 2 * n + 1 with hM
  let G : unitInterval → ℝ := fun x => f x + s * min e (M * x)
  let g : unitInterval → unitInterval := fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (G x)
  have hfl : ∀ x y : unitInterval, |(f x : ℝ) - f y| ≤ n * |(x : ℝ) - y| := by
    intro x y
    have := hf.dist_le_mul x y
    simpa [Subtype.dist_eq, Real.dist_eq] using this
  have hG : ∀ x y : unitInterval, |G x - G y| ≤ (n + M) * |(x : ℝ) - y| := by
    intro x y
    have h1 : |min e (M * x) - min e (M * y)| ≤ M * |(x : ℝ) - y| := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ M)]
      exact max_le (by positivity) le_rfl
    have h2 : G x - G y = (f x - f y) + s * (min e (M * x) - min e (M * y)) := by simp only [G]; ring
    rw [h2, add_mul (n : ℝ) M]
    refine (abs_add_le _ _).trans (add_le_add (hfl x y) ?_)
    rw [abs_mul, hs, one_mul]
    exact h1
  have hgl : LipschitzWith (n + (2 * n + 1)) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    refine (Set.abs_projIcc_sub_projIcc _).trans ((hG x y).trans (le_of_eq ?_))
    push_cast
    rfl
  refine ⟨⟨g, hgl.continuous⟩, ⟨_, hgl⟩, ?_, ?_⟩
  · refine lt_of_le_of_lt ((ContinuousMap.dist_le he0.le).2 (fun x => ?_)) he1
    have h1 : f x = Set.projIcc (0 : ℝ) 1 zero_le_one (f x) := (Set.projIcc_val zero_le_one (f x)).symm
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(g x : ℝ) - f x| ≤ e
    rw [h1]
    refine (Set.abs_projIcc_sub_projIcc _).trans ?_
    have h2 : 0 ≤ min e (M * x) := le_min he0.le (mul_nonneg (by positivity) x.2.1)
    simp only [G, add_sub_cancel_left]
    rw [abs_mul, hs, one_mul, abs_of_nonneg h2]
    exact min_le_left _ _
  · intro hl
    have hM0 : 0 < M := by positivity
    have hd1 : e / M ≤ 1 := by rw [div_le_one hM0]; linarith
    let d : unitInterval := ⟨e / M, by positivity, hd1⟩
    have hd : M * (d : ℝ) = e := by simp only [d]; field_simp
    have hdp : 0 < (d : ℝ) := by simp only [d]; positivity
    have hnd : 2 * (n * (d : ℝ)) < e := by rw [← hd, hM]; linarith
    have a1 := hfl d 0
    have a2 := hl.dist_le_mul d 0
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at a2
    change |(g d : ℝ) - g 0| ≤ n * |(d : ℝ) - ((0 : unitInterval) : ℝ)| at a2
    have z : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [z, sub_zero, abs_of_pos hdp] at a1 a2
    have g0 : (g 0 : ℝ) = f 0 := by
      have : G 0 = f 0 := by simp [G, he0.le]
      simp only [g, this, Set.projIcc_val]
    have Gd : G d = f d + s * e := by simp only [G]; rw [hd, min_self]
    have b := abs_le.1 a1
    have gd : (g d : ℝ) = f d + s * e := by
      have hm : f d + s * e ∈ Set.Icc (0 : ℝ) 1 := by
        have c1 := (f d).2.1
        have c2 := (f d).2.2
        rcases hs' with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · constructor <;> linarith
        · constructor <;> linarith
      simp only [g, Gd, Set.projIcc_of_mem zero_le_one hm]
    rw [gd, g0] at a2
    have c := abs_le.1 a2
    rcases hs' with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> linarith

private lemma not_baire : ¬ BaireSpace (Lip unitInterval unitInterval) := by
  intro hB
  let A : ℕ → Set (Lip unitInterval unitInterval) := fun n =>
    Subtype.val ⁻¹' (LipK n unitInterval unitInterval)
  have hA : ∀ n, IsClosed (A n) := fun n =>
    (lipK_compact unitInterval unitInterval n).isClosed.preimage continuous_subtype_val
  have hU : ⋃ n, A n = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    rintro ⟨f, K, hK⟩
    exact Set.mem_iUnion.2 ⟨⌈K⌉₊, hK.weaken (Nat.le_ceil K)⟩
  have : Nonempty (Lip unitInterval unitInterval) := ⟨⟨ContinuousMap.id _, 1, LipschitzWith.id⟩⟩
  obtain ⟨n, f, hf⟩ := nonempty_interior_of_iUnion_of_closed hA hU
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior f hf
  obtain ⟨g, hg, hd, hn⟩ := steep n f.1 (interior_subset hf) ε hε
  exact hn (interior_subset (hb (show (⟨g, hg⟩ : Lip unitInterval unitInterval) ∈ Metric.ball f ε from hd)))

private lemma mk_lip (u : unitInterval → unitInterval)
    (h : ∀ x y : unitInterval, |(u x : ℝ) - u y| ≤ |(x : ℝ) - y|) :
    ∃ v ∈ Lip unitInterval unitInterval, ∀ x, v x = u x := by
  have hl : LipschitzWith 1 u := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]; simpa using h x y)
  exact ⟨⟨u, hl.continuous⟩, ⟨1, hl⟩, fun x => rfl⟩

private lemma affine (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) :
    ∃ v ∈ Lip unitInterval unitInterval, ∀ x, (v x : ℝ) = x / 2 + 1 / 4 + t := by
  obtain ⟨v, hv, e⟩ := mk_lip (fun x => ⟨x / 2 + 1 / 4 + t, by linarith [x.2.1], by linarith [x.2.2]⟩)
    (fun x y => by
      have : ((x : ℝ) / 2 + 1 / 4 + t) - (y / 2 + 1 / 4 + t) = (x - y) / 2 := by ring
      simp only [this, abs_div, abs_two]
      linarith [abs_nonneg ((x : ℝ) - y)])
  exact ⟨v, hv, fun x => by rw [e]⟩

private lemma comp_disc : ∃ f ∈ Lip unitInterval unitInterval, ∃ g ∈ Lip unitInterval unitInterval,
    ∀ ε : ℝ, 0 < ε → ∃ h ∈ Lip unitInterval unitInterval,
      (∃ t : ℝ, |t| < ε ∧ ∀ x, (h x : ℝ) - g x = t) ∧
        ∀ K : NNReal, LipschitzWith K (fun x => (f (h x) : ℝ) - f (g x)) → 1 ≤ K := by
  obtain ⟨f, hf, ef⟩ := mk_lip (fun x => ⟨|(x : ℝ) - 1 / 2|, abs_nonneg _,
    abs_le.2 ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩) (fun x y => by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
      congr 1; ring)
  have ef' : ∀ x, (f x : ℝ) = |(x : ℝ) - 1 / 2| := fun x => by rw [ef]
  obtain ⟨g, hg, eg⟩ := affine 0 le_rfl (by norm_num)
  refine ⟨f, hf, g, hg, fun ε hε => ?_⟩
  obtain ⟨t, h0, h1, h2⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t ≤ 1 / 4 :=
    ⟨min (ε / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨h, hh, eh⟩ := affine t h0.le h2
  refine ⟨h, hh, ⟨t, by rwa [abs_of_pos h0], fun x => by rw [eh, eg]; ring⟩, fun K hK => ?_⟩
  let a : unitInterval := ⟨1 / 2 - 2 * t, by linarith, by linarith⟩
  let b : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h3 := hK.dist_le_mul b a
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at h3
  simp only [ef', eh, eg, a, b] at h3
  have e1 : (1 / 2 : ℝ) / 2 + 1 / 4 + t - 1 / 2 = t := by ring
  have e2 : (1 / 2 : ℝ) / 2 + 1 / 4 + 0 - 1 / 2 = 0 := by ring
  have e3 : (1 / 2 - 2 * t) / 2 + 1 / 4 + t - 1 / 2 = 0 := by ring
  have e4 : (1 / 2 - 2 * t) / 2 + 1 / 4 + 0 - 1 / 2 = -t := by ring
  have e5 : (1 / 2 : ℝ) - (1 / 2 - 2 * t) = 2 * t := by ring
  rw [e1, e2, e3, e4, e5, abs_neg, abs_zero, abs_of_pos h0, abs_of_pos (by linarith : 0 < 2 * t),
    sub_zero, zero_sub, sub_neg_eq_add, abs_of_pos (by linarith : 0 < t + t)] at h3
  have : (1 : ℝ) ≤ K := by
    by_contra hc
    nlinarith [not_le.1 hc]
  exact_mod_cast this

end LipW3

open LipW3 OMA.S_mo_496234_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_496234_c2.main := by
  refine ⟨?_, comp_cont, not_baire, comp_disc⟩
  intro X Y _ _ _ _ K
  refine ⟨lipK_compact X Y K, fun F hF => ?_⟩
  have h1 : CompactSpace (LipK K X Y) := isCompact_iff_compactSpace.1 (lipK_compact X Y K)
  have h2 : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  infer_instance
