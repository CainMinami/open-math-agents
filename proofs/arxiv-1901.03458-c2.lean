import OMAStatements.S_arxiv_1901_03458_c2
import Mathlib

/-!
Proof of arxiv-1901.03458-c2. The theorem is due to K. Filom and K. Pilgrim, On the non-monotonicity of
entropy for a class of real quadratic rational maps, https://arxiv.org/abs/1910.04705. As in their paper,
two period-five post-critically finite maps with rotation numbers 1/5 and 2/5 on the cycle have the same
entropy (the logarithm of the tetranacci number) and are separated by maps with rotation number 1/3, whose
entropy is smaller. The argument here is elementary: the separating arc is an explicit arc of the curve on
which a critical point has period three, the entropy is bounded above by counting cut points of Markov
covers and below by horseshoes with disjoint rational intervals, and the plane is separated by two explicit
polynomials in the coordinates of the moduli space.
-/

open Set Dynamics UniformSpace Filter Uniformity

namespace Iso

/-- Cut number. -/
def Cut (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (I : Set ℝ) (m : ℕ) : Prop :=
  ∃ S : Finset ℝ, S.card ≤ m ∧ ∀ x ∈ I, ∀ y ∈ I, x < y → (∀ s ∈ S, ¬ (x < s ∧ s < y)) →
    ∀ k < n, |f^[k] x - f^[k] y| < ε

theorem cut_union {ι : Type*} {f : ℝ → ℝ} {ε : ℝ} {n : ℕ} {I : Set ℝ} (hI : I.OrdConnected)
    (J : Finset ι) (K : ι → ℝ × ℝ) (hcov : ∀ x ∈ I, ∃ j ∈ J, x ∈ Icc (K j).1 (K j).2)
    (m : ι → ℕ) (hm : ∀ j ∈ J, Cut f ε n (Icc (K j).1 (K j).2) (m j)) :
    Cut f ε n I (∑ j ∈ J, (m j + 2)) := by
  classical
  choose! S hS using hm
  refine ⟨J.biUnion fun j => S j ∪ {(K j).1, (K j).2}, ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j hj => ?_)
    refine (Finset.card_union_le _ _).trans ?_
    have := (hS j hj).1
    have h2 : ({(K j).1, (K j).2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  · intro x hx y hy hxy hno k hk
    have hw : (x + y) / 2 ∈ I := hI.out hx hy ⟨by linarith, by linarith⟩
    obtain ⟨j, hj, h1, h2⟩ := hcov _ hw
    have hno' : ∀ s ∈ S j ∪ {(K j).1, (K j).2}, ¬ (x < s ∧ s < y) := fun s hs =>
      hno s (Finset.mem_biUnion.2 ⟨j, hj, hs⟩)
    have e1 : (K j).1 ≤ x := by
      by_contra h
      exact hno' (K j).1 (by simp) ⟨by linarith, by linarith⟩
    have e2 : y ≤ (K j).2 := by
      by_contra h
      exact hno' (K j).2 (by simp) ⟨by linarith, by linarith⟩
    exact (hS j hj).2 x ⟨e1, by linarith⟩ y ⟨by linarith, e2⟩ hxy
      (fun s hs => hno' s (Finset.mem_union_left _ hs)) k hk

theorem cut_pull {f : ℝ → ℝ} {ε : ℝ} {n m : ℕ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) (G : Finset ℝ)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → (∀ s ∈ G, ¬ (x < s ∧ s < y)) → |x - y| < ε)
    (h : Cut f ε n (f '' Icc a b) m) : Cut f ε (n + 1) (Icc a b) (m + G.card) := by
  classical
  obtain ⟨S, hS, hS2⟩ := h
  refine ⟨S.image (Function.invFunOn f (Icc a b)) ∪ G, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := S) (f := Function.invFunOn f (Icc a b)); omega)
  · intro x hx y hy hxy hno k hk
    rcases k with _ | k
    · simpa using hG x hx y hy hxy (fun s hs => hno s (Finset.mem_union_right _ hs))
    have hne : f x ≠ f y := fun h => hxy.ne (hinj hx hy h)
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hmid : ∀ s ∈ S, s ∈ uIcc (f x) (f y) → s ≠ f x → s ≠ f y → False := by
      intro s hs hs1 h1 h2
      have hc : ContinuousOn f (uIcc x y) := by rw [uIcc_of_le hxy.le]; exact hf.mono hsub
      obtain ⟨z, hz, hzs⟩ := intermediate_value_uIcc hc hs1
      rw [uIcc_of_le hxy.le] at hz
      have hzx : z ≠ x := fun h => h1 (by rw [← hzs, h])
      have hzy : z ≠ y := fun h => h2 (by rw [← hzs, h])
      have hz' : Function.invFunOn f (Icc a b) s = z := by
        rw [← hzs]; exact hinj.leftInvOn_invFunOn (hsub hz)
      exact hno z (Finset.mem_union_left _ (Finset.mem_image.2 ⟨s, hs, hz'⟩))
        ⟨lt_of_le_of_ne hz.1 hzx.symm, lt_of_le_of_ne hz.2 hzy⟩
    simp only [Function.iterate_succ, Function.comp]
    rcases lt_or_gt_of_ne hne with h | h
    · exact hS2 _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h (fun s hs hh => hmid s hs
        (by rw [uIcc_of_le h.le]; exact ⟨hh.1.le, hh.2.le⟩) hh.1.ne' hh.2.ne) k (by omega)
    · rw [abs_sub_comm]
      exact hS2 _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩ h (fun s hs hh => hmid s hs
        (by rw [uIcc_of_ge h.le]; exact ⟨hh.1.le, hh.2.le⟩) hh.2.ne hh.1.ne') k (by omega)

theorem grid {ε : ℝ} (hε : 0 < ε) : ∃ G : Finset ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, x < y →
    (∀ s ∈ G, ¬ (x < s ∧ s < y)) → |x - y| < ε := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨(Finset.range (2 * N + 1)).image (fun k : ℕ => -1 + (k : ℝ) / N), ?_⟩
  intro x hx y hy hxy hno
  by_contra hcon
  rw [not_lt, abs_sub_comm, abs_of_pos (by linarith)] at hcon
  have h2 : 2 < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at hN
  have hx0 : 0 ≤ (x + 1) * N := mul_nonneg (by linarith [hx.1]) hN0.le
  have hk1 := Nat.lt_floor_add_one ((x + 1) * N)
  have hk2 := Nat.floor_le hx0
  set k := ⌊(x + 1) * N⌋₊ with hk
  have hgap : 2 < (y - x) * N := lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right hcon hN0.le)
  have hyN : ((k : ℝ) + 1) < (y + 1) * N := by nlinarith
  have hle : ((k : ℝ) + 1) < 2 * N := by nlinarith [hy.2]
  have hkN : k + 1 < 2 * N + 1 := by
    have : ((k + 1 : ℕ) : ℝ) < ((2 * N : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 this
    omega
  refine hno (-1 + ((k + 1 : ℕ) : ℝ) / N) (Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 hkN, rfl⟩) ⟨?_, ?_⟩
  · have : x + 1 < ((k + 1 : ℕ) : ℝ) / N := by rw [lt_div_iff₀ hN0]; push_cast; linarith
    linarith
  · have : ((k + 1 : ℕ) : ℝ) / N < y + 1 := by rw [div_lt_iff₀ hN0]; push_cast; linarith
    linarith

theorem cut_cover {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {n m : ℕ} {I : Set ℝ} (h : Cut f ε n I m) :
    coverMincard f I {p : ℝ × ℝ | dist p.1 p.2 < ε} n ≤ ((m + 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨S, hS, hS2⟩ := h
  let g : ℝ → ℕ := fun y => (S.filter (fun s => s < y)).card
  let r : ℕ → ℝ := fun k => if h : ∃ y ∈ I, g y = k then h.choose else 0
  have hg : ∀ y, g y < m + 1 := fun y =>
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hS)
  have key : ∀ x ∈ I, ∀ y ∈ I, x < y → g x = g y → ∀ k < n, |f^[k] x - f^[k] y| < ε := by
    intro x hx y hy hxy hgxy
    refine hS2 x hx y hy hxy ?_
    intro s hs hh
    have hsub : S.filter (fun s => s < x) ⊆ S.filter (fun s => s < y) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans hxy⟩
    have := Finset.eq_of_subset_of_card_le hsub (le_of_eq hgxy.symm)
    have h1 : s ∈ S.filter (fun s => s < y) := Finset.mem_filter.2 ⟨hs, hh.2⟩
    rw [← this, Finset.mem_filter] at h1
    exact lt_asymm hh.1 h1.2
  have hcov : IsDynCoverOf f I {p : ℝ × ℝ | dist p.1 p.2 < ε} n
      (((Finset.range (m + 1)).image r : Finset ℝ) : Set ℝ) := by
    intro x hx
    have hex : ∃ y ∈ I, g y = g x := ⟨x, hx, rfl⟩
    refine ⟨r (g x), Finset.mem_coe.2 (Finset.mem_image.2 ⟨g x, Finset.mem_range.2 (hg x), rfl⟩), ?_⟩
    have hr : r (g x) = hex.choose := dif_pos hex
    have h1 := hex.choose_spec
    rw [← hr] at h1
    show (x, r (g x)) ∈ dynEntourage f _ n
    rw [mem_dynEntourage]
    intro k hk
    show dist (f^[k] x) (f^[k] (r (g x))) < ε
    rw [Real.dist_eq]
    rcases lt_trichotomy x (r (g x)) with h | h | h
    · exact key _ hx _ h1.1 h h1.2.symm k hk
    · rw [← h]; simpa using hε
    · rw [abs_sub_comm]; exact key _ h1.1 _ hx h h1.2 k hk
  refine (hcov.coverMincard_le_card).trans ?_
  exact_mod_cast Finset.card_image_le.trans (by simp)

theorem upper_slack {N : ℕ} {f : ℝ → ℝ} (K : Fin N → ℝ × ℝ) (J : Fin N → Finset (Fin N))
    (w : Fin N → ℝ) (ρ : ℝ) (hρ : 1 ≤ ρ) (hw : ∀ i, 0 < w i)
    (hsum : ∀ i, ∑ j ∈ J i, w j < ρ * w i)
    (hK : ∀ i, Icc (K i).1 (K i).2 ⊆ Icc (-1) 1)
    (hf : Continuous f) (hinj : ∀ i, InjOn f (Icc (K i).1 (K i).2))
    (hmap : ∀ i, ∀ x ∈ Icc (K i).1 (K i).2, ∃ j ∈ J i, f x ∈ Icc (K j).1 (K j).2)
    (hcov : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ i, x ∈ Icc (K i).1 (K i).2) :
    coverEntropy f (Icc (-1) 1) ≤ (Real.log ρ : EReal) := by
  classical
  have hρ0 : 0 < ρ := by linarith
  rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun ε hε => ?_
  obtain ⟨G, hG⟩ := grid hε
  -- constant
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (2 * N + G.card : ℝ) ≤ C * (ρ * w i - ∑ j ∈ J i, w j) := by
    refine ⟨∑ i, (2 * N + G.card : ℝ) / (ρ * w i - ∑ j ∈ J i, w j), ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => div_nonneg (by positivity) (by linarith [hsum i])
    · intro i
      have hpos : 0 < ρ * w i - ∑ j ∈ J i, w j := by linarith [hsum i]
      rw [← div_le_iff₀ hpos]
      exact Finset.single_le_sum (f := fun i => (2 * N + G.card : ℝ) / (ρ * w i - ∑ j ∈ J i, w j))
        (fun i _ => div_nonneg (by positivity) (by linarith [hsum i])) (Finset.mem_univ i)
  have main : ∀ n : ℕ, ∀ i, ∃ m : ℕ, Cut f ε n (Icc (K i).1 (K i).2) m ∧ (m : ℝ) ≤ C * w i * ρ ^ n := by
    intro n
    induction n with
    | zero =>
      intro i
      refine ⟨0, ⟨∅, by simp, fun _ _ _ _ _ _ k hk => absurd hk (by omega)⟩, ?_⟩
      have := hw i
      simp; positivity
    | succ n ih =>
      intro i
      choose m hm1 hm2 using ih
      have hI : (f '' Icc (K i).1 (K i).2).OrdConnected :=
        ((isPreconnected_Icc.image f hf.continuousOn)).ordConnected
      have hu := cut_union (f := f) (ε := ε) (n := n) hI (J i) K
        (by rintro _ ⟨x, hx, rfl⟩; exact hmap i x hx) m (fun j _ => hm1 j)
      have hp := cut_pull hf.continuousOn (hinj i) G
        (fun x hx y hy => hG x (hK i hx) y (hK i hy)) hu
      refine ⟨_, hp, ?_⟩
      have h1 : ((∑ j ∈ J i, (m j + 2) + G.card : ℕ) : ℝ) ≤
          (∑ j ∈ J i, C * w j * ρ ^ n) + (2 * N + G.card) := by
        push_cast
        rw [Finset.sum_add_distrib]
        have ha : ∑ j ∈ J i, (m j : ℝ) ≤ ∑ j ∈ J i, C * w j * ρ ^ n :=
          Finset.sum_le_sum fun j _ => hm2 j
        have hb : ∑ j ∈ J i, (2 : ℝ) ≤ 2 * N := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          have : ((J i).card : ℝ) ≤ N := by
            exact_mod_cast (Finset.card_le_univ (J i)).trans (by simp)
          linarith
        linarith
      refine h1.trans ?_
      have h2 : ∑ j ∈ J i, C * w j * ρ ^ n = C * (∑ j ∈ J i, w j) * ρ ^ n := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [h2, pow_succ]
      have h3 : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ hρ
      have h4 := hC i
      have h5 : 0 ≤ C * (ρ * w i - ∑ j ∈ J i, w j) := le_trans (by positivity) h4
      nlinarith [mul_le_mul_of_nonneg_left h3 h5]
  have htot : ∀ n : ℕ, (coverMincard f (Icc (-1) 1) {p : ℝ × ℝ | dist p.1 p.2 < ε} n : ENNReal) ≤
      ENNReal.ofReal (C * (∑ i, w i) + (2 * N + 1)) * (ENNReal.ofReal ρ) ^ n := by
    intro n
    choose m hm1 hm2 using main n
    have hu := cut_union (f := f) (ε := ε) (n := n) ordConnected_Icc Finset.univ K
      (fun x hx => by obtain ⟨i, hi⟩ := hcov x hx; exact ⟨i, Finset.mem_univ _, hi⟩) m (fun j _ => hm1 j)
    have hc := cut_cover hε hu
    have hc' : (coverMincard f (Icc (-1) 1) {p : ℝ × ℝ | dist p.1 p.2 < ε} n : ENNReal) ≤
        (((∑ j, (m j + 2)) + 1 : ℕ) : ENNReal) := by
      exact (ENat.toENNReal_mono hc).trans (le_of_eq (ENat.toENNReal_coe _))
    refine hc'.trans ?_
    rw [← ENNReal.ofReal_pow hρ0.le, ← ENNReal.ofReal_mul (by
      have : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw i).le
      positivity), ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [Finset.sum_add_distrib]
    have ha : ∑ j, (m j : ℝ) ≤ ∑ j, C * w j * ρ ^ n := Finset.sum_le_sum fun j _ => hm2 j
    have h2 : ∑ j, C * w j * ρ ^ n = C * (∑ j, w j) * ρ ^ n := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have h3 : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ hρ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : (0 : ℝ) ≤ 2 * N + 1 := by positivity
    nlinarith
  unfold coverEntropyEntourage
  refine (ExpGrowth.expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top
    (Eventually.of_forall htot)).trans ?_
  rw [ExpGrowth.expGrowthSup_pow, ENNReal.log_ofReal_of_pos hρ0]

theorem upper {N : ℕ} {f : ℝ → ℝ} (K : Fin N → ℝ × ℝ) (J : Fin N → Finset (Fin N))
    (w : Fin N → ℝ) (ρ : ℝ) (hρ : 1 ≤ ρ) (hw : ∀ i, 0 < w i)
    (hsum : ∀ i, ∑ j ∈ J i, w j ≤ ρ * w i)
    (hK : ∀ i, Icc (K i).1 (K i).2 ⊆ Icc (-1) 1)
    (hf : Continuous f) (hinj : ∀ i, InjOn f (Icc (K i).1 (K i).2))
    (hmap : ∀ i, ∀ x ∈ Icc (K i).1 (K i).2, ∃ j ∈ J i, f x ∈ Icc (K j).1 (K j).2)
    (hcov : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ i, x ∈ Icc (K i).1 (K i).2) :
    coverEntropy f (Icc (-1) 1) ≤ (Real.log ρ : EReal) := by
  have h : ∀ ρ' : ℝ, ρ < ρ' → coverEntropy f (Icc (-1) 1) ≤ (Real.log ρ' : EReal) := by
    intro ρ' h'
    exact upper_slack K J w ρ' (by linarith) hw
      (fun i => (hsum i).trans_lt (mul_lt_mul_of_pos_right h' (hw i))) hK hf hinj hmap hcov
  have hcont : Tendsto (fun r : ℝ => ((Real.log r : ℝ) : EReal)) (nhdsWithin ρ (Ioi ρ)) (nhds (Real.log ρ : EReal)) := by
    have : Tendsto Real.log (nhdsWithin ρ (Ioi ρ)) (nhds (Real.log ρ)) :=
      ((Real.continuousAt_log (by linarith : ρ ≠ 0)).tendsto).mono_left nhdsWithin_le_nhds
    exact (continuous_coe_real_ereal.tendsto _).comp this
  exact ge_of_tendsto hcont (by filter_upwards [self_mem_nhdsWithin] with r hr using h r hr)

theorem lower {N : ℕ} {f : ℝ → ℝ} {F : Set ℝ} (K : Fin N → ℝ × ℝ) (J : Fin N → Finset (Fin N))
    (w : Fin N → ℝ) (ρ W ε : ℝ) (hρ : 0 < ρ) (hW : 0 < W) (hε : 0 < ε) (hwW : ∀ i, w i ≤ W)
    (hsum : ∀ i, ρ * w i ≤ ∑ j ∈ J i, w j)
    (hne : ∀ i, (K i).1 ≤ (K i).2) (hKF : ∀ i, Icc (K i).1 (K i).2 ⊆ F)
    (hmap : ∀ i, ∀ j ∈ J i, Icc (K j).1 (K j).2 ⊆ f '' Icc (K i).1 (K i).2)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Icc (K i).1 (K i).2, ∀ y ∈ Icc (K j).1 (K j).2, ε ≤ |x - y|)
    (i₀ : Fin N) (hi₀ : 0 < w i₀) :
    (Real.log ρ : EReal) ≤ coverEntropy f F := by
  classical
  have main : ∀ n : ℕ, ∀ i, ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Icc (K i).1 (K i).2 ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ k < n + 1, ε ≤ |f^[k] x - f^[k] y|) ∧ w i * ρ ^ n ≤ W * S.card := by
    intro n
    induction n with
    | zero =>
      intro i
      refine ⟨{(K i).1}, by simpa using hne i, ?_, by simpa using hwW i⟩
      intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    | succ n ih =>
      intro i
      choose S hS1 hS2 hS3 using ih
      have hg : ∀ y ∈ (J i).biUnion S, ∃ x ∈ Icc (K i).1 (K i).2, f x = y := by
        intro y hy
        obtain ⟨j, hj, hy⟩ := Finset.mem_biUnion.1 hy
        exact hmap i j hj (hS1 j hy)
      choose! g hg1 hg2 using hg
      refine ⟨((J i).biUnion S).image g, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact hg1 y hy
      · intro x hx y hy hxy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
        have hne' : x' ≠ y' := fun h => hxy (by rw [h])
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx'
        obtain ⟨l, hl, hyl⟩ := Finset.mem_biUnion.1 hy'
        by_cases hjl : j = l
        · subst hjl
          obtain ⟨k, hk, hk2⟩ := hS2 j x' hxj y' hyl hne'
          refine ⟨k + 1, by omega, ?_⟩
          simp only [Function.iterate_succ, Function.comp, hg2 x' hx', hg2 y' hy']
          exact hk2
        · refine ⟨1, by omega, ?_⟩
          simp only [Function.iterate_one, hg2 x' hx', hg2 y' hy']
          exact hsep j l hjl x' (hS1 j hxj) y' (hS1 l hyl)
      · rw [Finset.card_image_of_injOn, Finset.card_biUnion]
        · push_cast
          rw [Finset.mul_sum, pow_succ]
          calc w i * (ρ ^ n * ρ) = (ρ * w i) * ρ ^ n := by ring
            _ ≤ (∑ j ∈ J i, w j) * ρ ^ n := mul_le_mul_of_nonneg_right (hsum i) (by positivity)
            _ = ∑ j ∈ J i, w j * ρ ^ n := by rw [Finset.sum_mul]
            _ ≤ _ := Finset.sum_le_sum fun j _ => hS3 j
        · intro j _ l _ hjl
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx hx'
          have := hsep j l hjl x (hS1 j hx) x (hS1 l hx')
          simp at this
          linarith
        · intro x hx y hy hxy
          rw [← hg2 x hx, ← hg2 y hy]
          exact congrArg f hxy
  have hU : {p : ℝ × ℝ | dist p.1 p.2 < ε / 2} ∈ 𝓤 ℝ := Metric.dist_mem_uniformity (by positivity)
  refine le_trans ?_ (netEntropyEntourage_le_coverEntropy f F hU)
  unfold netEntropyEntourage
  rw [← ENNReal.log_ofReal_of_pos hρ, ← ExpGrowth.expGrowthSup_pow]
  refine ExpGrowth.expGrowthSup_of_eventually_ge (b := ENNReal.ofReal (w i₀ / (W * ρ)))
    (by simpa using by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨S, h1, h2, h3⟩ := main n i₀
  have hnet : IsDynNetIn f F {p : ℝ × ℝ | dist p.1 p.2 < ε / 2} (n + 1) (S : Set ℝ) := by
    refine ⟨h1.trans (hKF i₀), ?_⟩
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨k, hk, hk2⟩ := h2 x hx y hy hxy
    have a1 : (x, z) ∈ dynEntourage f _ (n + 1) := hz1
    have a2 : (y, z) ∈ dynEntourage f _ (n + 1) := hz2
    rw [mem_dynEntourage] at a1 a2
    have b1 : dist (f^[k] x) (f^[k] z) < ε / 2 := a1 k hk
    have b2 : dist (f^[k] y) (f^[k] z) < ε / 2 := a2 k hk
    rw [← Real.dist_eq] at hk2
    have := dist_triangle_right (f^[k] x) (f^[k] y) (f^[k] z)
    linarith
  have hcard := ENat.toENNReal_mono hnet.card_le_netMaxcard
  refine le_trans ?_ hcard
  rw [← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (by positivity)]
  have : ((S.card : ℕ∞) : ENNReal) = ENNReal.ofReal (S.card : ℝ) := by simp
  rw [this]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_succ]
  nlinarith

end Iso

namespace Iso

noncomputable def nf (μ t : ℝ) (x : ℝ) : ℝ :=
  2 * μ * x * (t * x + 2) / (μ ^ 2 * x ^ 2 + (t * x + 2) ^ 2)

theorem den_pos {m t : ℝ} (hm : m ≠ 0) (x : ℝ) : 0 < m ^ 2 * x ^ 2 + (t * x + 2) ^ 2 := by
  by_cases hx : x = 0
  · subst hx; norm_num
  · have : 0 < m ^ 2 * x ^ 2 := by positivity
    positivity

theorem nf_cont {m t : ℝ} (hm : m ≠ 0) : Continuous (nf m t) := by
  unfold nf
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => (den_pos hm x).ne'

theorem nf_mem {m t : ℝ} (hm : m ≠ 0) (x : ℝ) : nf m t x ∈ Icc (-1 : ℝ) 1 := by
  have h := den_pos (t := t) hm x
  unfold nf
  constructor
  · rw [le_div_iff₀ h]; nlinarith [sq_nonneg (m * x + (t * x + 2))]
  · rw [div_le_iff₀ h]; nlinarith [sq_nonneg (m * x - (t * x + 2))]

theorem nf_sub {m t : ℝ} (hm : m ≠ 0) (x y : ℝ) : nf m t x - nf m t y =
    2 * m * (x - y) * ((2 + (t - m) * x) * (2 + (t + m) * y) + (2 + (t + m) * x) * (2 + (t - m) * y)) /
      ((m ^ 2 * x ^ 2 + (t * x + 2) ^ 2) * (m ^ 2 * y ^ 2 + (t * y + 2) ^ 2)) := by
  have h1 := (den_pos (t := t) hm x).ne'
  have h2 := (den_pos (t := t) hm y).ne'
  unfold nf
  rw [div_sub_div _ _ h1 h2]
  congr 1
  ring

theorem nf_lt {m t : ℝ} (hm : m < 0) {x y : ℝ} (hxy : x < y)
    (h : (2 + (t - m) * x) * (2 + (t + m) * y) + (2 + (t + m) * x) * (2 + (t - m) * y) < 0) :
    nf m t x < nf m t y := by
  have h1 := nf_sub (t := t) hm.ne x y
  have h2 := den_pos (t := t) hm.ne x
  have h3 := den_pos (t := t) hm.ne y
  have : nf m t x - nf m t y < 0 := by
    rw [h1]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have : 0 < 2 * m * (x - y) := by nlinarith
    exact mul_neg_of_pos_of_neg this h
  linarith

theorem nf_gt {m t : ℝ} (hm : m < 0) {x y : ℝ} (hxy : x < y)
    (h : 0 < (2 + (t - m) * x) * (2 + (t + m) * y) + (2 + (t + m) * x) * (2 + (t - m) * y)) :
    nf m t y < nf m t x := by
  have h1 := nf_sub (t := t) hm.ne x y
  have h2 := den_pos (t := t) hm.ne x
  have h3 := den_pos (t := t) hm.ne y
  have : 0 < nf m t x - nf m t y := by
    rw [h1]
    apply div_pos _ (by positivity)
    have : 0 < 2 * m * (x - y) := by nlinarith
    exact mul_pos this h
  linarith

theorem nf_deriv {m t : ℝ} (hm : m ≠ 0) (x : ℝ) : deriv (nf m t) x =
    4 * m * ((2 + (t - m) * x) * (2 + (t + m) * x)) / (m ^ 2 * x ^ 2 + (t * x + 2) ^ 2) ^ 2 := by
  have h1 := (den_pos (t := t) hm x).ne'
  have a0 : HasDerivAt (fun x : ℝ => t * x + 2) t x := by
    simpa using ((hasDerivAt_id x).const_mul t).add_const 2
  have a1 : HasDerivAt (fun x : ℝ => 2 * m * x) (2 * m) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * m)
  have a2 : HasDerivAt (fun x : ℝ => m ^ 2 * x ^ 2) (m ^ 2 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (m ^ 2)
  have h := ((a1.mul a0).div (a2.add (a0.pow 2)) h1)
  have h' : HasDerivAt (nf m t) _ x := h
  rw [h'.deriv]
  congr 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  push_cast
  ring

section laps
variable {m t : ℝ}

theorem nf_cp (hmt : m - t ≠ 0) (hm : m ≠ 0) : nf m t (2 / (m - t)) = 1 := by
  have h := (den_pos (t := t) hm (2 / (m - t))).ne'
  unfold nf
  rw [div_eq_one_iff_eq h]
  field_simp
  ring

theorem nf_cm (hmt : m + t ≠ 0) (hm : m ≠ 0) : nf m t (-2 / (m + t)) = -1 := by
  have h := (den_pos (t := t) hm (-2 / (m + t))).ne'
  unfold nf
  rw [div_eq_iff h]
  field_simp
  ring

/-- Standing data: `m, t < 0`, `m - t ≤ -2`. -/
structure Par (m t : ℝ) : Prop where
  hm : m < 0
  ht : t < 0
  hmt : m - t ≤ -2

theorem Par.cp_lo (h : Par m t) : -1 ≤ 2 / (m - t) := by
  rw [le_div_iff_of_neg (by linarith [h.hmt])]; linarith [h.hmt]
theorem Par.cp_neg (h : Par m t) : 2 / (m - t) < 0 :=
  div_neg_of_pos_of_neg (by norm_num) (by linarith [h.hmt])
theorem Par.cm_pos (h : Par m t) : 0 < -2 / (m + t) :=
  div_pos_of_neg_of_neg (by norm_num) (by linarith [h.hm, h.ht])
theorem Par.cm_lt (h : Par m t) : -2 / (m + t) < 1 := by
  rw [div_lt_iff_of_neg (by linarith [h.hm, h.ht])]; linarith [h.hmt, h.ht]

theorem Par.a_nonpos (h : Par m t) {x : ℝ} (hx : x ≤ 2 / (m - t)) : 2 + (t - m) * x ≤ 0 := by
  have h1 : m - t < 0 := by linarith [h.hmt]
  rw [le_div_iff_of_neg h1] at hx; linarith
theorem Par.a_nonneg (h : Par m t) {x : ℝ} (hx : 2 / (m - t) ≤ x) : 0 ≤ 2 + (t - m) * x := by
  have h1 : m - t < 0 := by linarith [h.hmt]
  rw [div_le_iff_of_neg h1] at hx; linarith
theorem Par.a_neg (h : Par m t) {x : ℝ} (hx : x < 2 / (m - t)) : 2 + (t - m) * x < 0 := by
  have h1 : m - t < 0 := by linarith [h.hmt]
  rw [lt_div_iff_of_neg h1] at hx; linarith
theorem Par.a_pos (h : Par m t) {x : ℝ} (hx : 2 / (m - t) < x) : 0 < 2 + (t - m) * x := by
  have h1 : m - t < 0 := by linarith [h.hmt]
  rw [div_lt_iff_of_neg h1] at hx; linarith
theorem Par.b_nonneg (h : Par m t) {x : ℝ} (hx : x ≤ -2 / (m + t)) : 0 ≤ 2 + (t + m) * x := by
  have h1 : m + t < 0 := by linarith [h.hm, h.ht]
  rw [le_div_iff_of_neg h1] at hx; linarith
theorem Par.b_pos (h : Par m t) {x : ℝ} (hx : x < -2 / (m + t)) : 0 < 2 + (t + m) * x := by
  have h1 : m + t < 0 := by linarith [h.hm, h.ht]
  rw [lt_div_iff_of_neg h1] at hx; linarith
theorem Par.b_nonpos (h : Par m t) {x : ℝ} (hx : -2 / (m + t) ≤ x) : 2 + (t + m) * x ≤ 0 := by
  have h1 : m + t < 0 := by linarith [h.hm, h.ht]
  rw [div_le_iff_of_neg h1] at hx; linarith
theorem Par.b_neg (h : Par m t) {x : ℝ} (hx : -2 / (m + t) < x) : 2 + (t + m) * x < 0 := by
  have h1 : m + t < 0 := by linarith [h.hm, h.ht]
  rw [div_lt_iff_of_neg h1] at hx; linarith

theorem Par.mono1 (h : Par m t) : StrictMonoOn (nf m t) (Icc (-1) (2 / (m - t))) := by
  intro x hx y hy hxy
  have hc : 2 / (m - t) < -2 / (m + t) := h.cp_neg.trans h.cm_pos
  apply nf_lt h.hm hxy
  have a1 := h.a_neg (lt_of_lt_of_le hxy hy.2)
  have a2 := h.a_nonpos hy.2
  have b1 := h.b_pos ((lt_of_lt_of_le hxy hy.2).trans hc)
  have b2 := h.b_pos (lt_of_le_of_lt hy.2 hc)
  nlinarith [mul_neg_of_neg_of_pos a1 b2, mul_nonpos_of_nonneg_of_nonpos b1.le a2]

theorem Par.anti (h : Par m t) : StrictAntiOn (nf m t) (Icc (2 / (m - t)) (-2 / (m + t))) := by
  intro x hx y hy hxy
  apply nf_gt h.hm hxy
  have a1 := h.a_nonneg hx.1
  have a2 := h.a_pos (lt_of_le_of_lt hx.1 hxy)
  have b1 := h.b_pos (lt_of_lt_of_le hxy hy.2)
  have b2 := h.b_nonneg hy.2
  nlinarith [mul_pos b1 a2, mul_nonneg a1 b2]

theorem Par.mono2 (h : Par m t) : StrictMonoOn (nf m t) (Icc (-2 / (m + t)) 1) := by
  intro x hx y hy hxy
  have hc : 2 / (m - t) < -2 / (m + t) := h.cp_neg.trans h.cm_pos
  apply nf_lt h.hm hxy
  have a1 := h.a_pos (lt_of_lt_of_le hc hx.1)
  have a2 := h.a_pos (lt_of_lt_of_le hc (hx.1.trans hxy.le))
  have b1 := h.b_nonpos hx.1
  have b2 := h.b_neg (lt_of_le_of_lt hx.1 hxy)
  nlinarith [mul_neg_of_pos_of_neg a1 b2, mul_nonpos_of_nonpos_of_nonneg b1 a2.le]

def PMP (f : ℝ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, -1 ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ 1 ∧ deriv f c₁ = 0 ∧ deriv f c₂ = 0 ∧
    StrictAntiOn f (Set.Icc c₁ c₂)

theorem Par.pmp (h : Par m t) : PMP (nf m t) := by
  have h1 : m - t ≠ 0 := by linarith [h.hmt]
  have h2 : m + t ≠ 0 := by linarith [h.hm, h.ht]
  refine ⟨2 / (m - t), -2 / (m + t), h.cp_lo, h.cp_neg.trans h.cm_pos, h.cm_lt.le, ?_, ?_, h.anti⟩
  · rw [nf_deriv h.hm.ne]
    have : 2 + (t - m) * (2 / (m - t)) = 0 := by field_simp; ring
    rw [this]; simp
  · rw [nf_deriv h.hm.ne]
    have : 2 + (t + m) * (-2 / (m + t)) = 0 := by field_simp; ring
    rw [this]; simp

theorem pmp_par (h0 : 0 < m * t) (h : PMP (nf m t)) : Par m t ∨ (0 < m ∧ m + 2 ≤ t) := by
  obtain ⟨c₁, c₂, h1, h12, h2, hd1, hd2, hanti⟩ := h
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  have key : ∀ x, deriv (nf m t) x = 0 → 2 + (t - m) * x = 0 ∨ 2 + (t + m) * x = 0 := by
    intro x hx
    rw [nf_deriv hm, div_eq_zero_iff] at hx
    rcases hx with hx | hx
    · rcases mul_eq_zero.1 hx with hx | hx
      · exact absurd hx (by simpa using hm)
      · exact mul_eq_zero.1 hx
    · exact absurd hx (pow_ne_zero 2 (den_pos hm x).ne')
  have val1 : ∀ x, 2 + (t - m) * x = 0 → nf m t x = 1 := by
    intro x hx
    have h3 : m - t ≠ 0 := by rintro h3; rw [show t - m = 0 by linarith] at hx; norm_num at hx
    have : x = 2 / (m - t) := by rw [eq_div_iff h3]; linarith
    rw [this]; exact nf_cp h3 hm
  have val2 : ∀ x, 2 + (t + m) * x = 0 → nf m t x = -1 := by
    intro x hx
    have h3 : m + t ≠ 0 := by rintro h3; rw [show t + m = 0 by linarith] at hx; norm_num at hx
    have : x = -2 / (m + t) := by rw [eq_div_iff h3]; linarith
    rw [this]; exact nf_cm h3 hm
  have hlt : nf m t c₂ < nf m t c₁ := hanti ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12
  have e1 : 2 + (t - m) * c₁ = 0 := by
    rcases key c₁ hd1 with h | h
    · exact h
    · have := (nf_mem (t := t) hm c₂).1
      rw [val2 c₁ h] at hlt; linarith
  have e2 : 2 + (t + m) * c₂ = 0 := by
    rcases key c₂ hd2 with h | h
    · have := (nf_mem (t := t) hm c₁).2
      rw [val1 c₂ h] at hlt; linarith
    · exact h
  rcases lt_or_gt_of_ne hm with hm | hm
  · have ht : t < 0 := by by_contra h; nlinarith
    left
    refine ⟨hm, ht, ?_⟩
    have hc2 : 0 < c₂ := by by_contra h; nlinarith
    have hc1 : c₁ < 0 := by
      by_contra h
      have hc1 : 0 < c₁ := lt_of_le_of_ne (not_lt.1 h) (by rintro h; rw [← h] at e1; norm_num at e1)
      have : t - m < 0 := by by_contra h; nlinarith
      nlinarith
    nlinarith
  · have ht : 0 < t := by by_contra h; nlinarith
    right
    refine ⟨hm, ?_⟩
    have hc2 : c₂ < 0 := by by_contra h; nlinarith
    have : 0 < t - m := by by_contra h; nlinarith
    nlinarith

end laps
end Iso

namespace Iso

def G (m t : ℝ) : ℝ := m^4*t + 2*m^4 + m^3*t^3 + 3*m^3*t^2 + 2*m^3*t - m^3 + 2*m^2*t^3 + 8*m^2*t^2 +
  11*m^2*t + 6*m^2 + 2*m*t^3 + 9*m*t^2 + 12*m*t + 4*m + t^3 + 6*t^2 + 12*t + 8

noncomputable def S1 (m t : ℝ) : ℝ := m - 2 + 4 / m - t ^ 2 / m
noncomputable def S2 (m t : ℝ) : ℝ := (m + 1 / m) * (m - 2 + 4 / m - t ^ 2 / m) - (m ^ 2 + 2 / m)
def Psi (X Y : ℝ) : ℝ := -2*X^3 - 5*X^2*Y + X^2 - 4*X*Y^2 + 2*X*Y - 12*X - Y^3 - 28

theorem Psi_F {m : ℝ} (hm : m ≠ 0) (t : ℝ) : Psi (S1 m t) (S2 m t) = -(G m (-t)) * G m t / m ^ 6 := by
  unfold Psi S1 S2 G
  field_simp
  ring

theorem param {m T : ℝ} (h1 : m ≠ 0) (h1' : m ≠ -1) (hn : m - T - 2 ≠ 0) (hG : G m T = 0) :
    ∃ y : ℝ, y ≠ 0 ∧ y ≠ 1 ∧ m = (-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)) ∧
      T = -(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)) ∧
      y * (m * (T + 2)) = (y - 1) * (m - T - 2) := by
  have hT : T + 2 ≠ 0 := by
    intro h
    have : T = -2 := by linarith
    subst this
    unfold G at hG
    have : m ^ 3 = 0 := by linear_combination -hG
    exact h1 (by simpa using this)
  obtain ⟨n, hn'⟩ : ∃ n, n = m - T - 2 := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w, w = m - T - 2 - m * (T + 2) := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by rw [hn']; exact hn
  have hGn : m * n ^ 2 * (n - w) + n ^ 3 - 3 * n ^ 2 * w + 2 * n * w ^ 2 - w ^ 3 = 0 := by
    rw [hn', hw']; unfold G at hG; linear_combination hG
  have hw : w ≠ 0 := by
    intro h
    rw [h] at hGn
    have : n ^ 3 * (m + 1) = 0 := by linear_combination hGn
    rcases mul_eq_zero.1 this with h | h
    · exact hn0 (by simpa using h)
    · exact h1' (by linarith)
  have hk : n - w ≠ 0 := by
    have : n - w = m * (T + 2) := by rw [hn', hw']; ring
    rw [this]; exact mul_ne_zero h1 hT
  have hy0 : n / w ≠ 0 := div_ne_zero hn0 hw
  have hy1 : n / w - 1 ≠ 0 := by
    have : n / w - 1 = (n - w) / w := by field_simp
    rw [this]; exact div_ne_zero hk hw
  have hrel : n / w * (m * (T + 2)) = (n / w - 1) * (m - T - 2) := by
    have e1 : m * (T + 2) = n - w := by rw [hn', hw']; ring
    rw [e1, ← hn']; field_simp
  have hm : m * ((n / w) ^ 2 * (n / w - 1)) = -(n / w)^3 + 3*(n / w)^2 - 2*(n / w) + 1 := by
    field_simp
    linear_combination hGn
  obtain ⟨y, hy⟩ : ∃ y, y = n / w := ⟨_, rfl⟩
  rw [← hy] at hy0 hy1 hrel hm
  have hQ : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  refine ⟨y, hy0, fun h => hy1 (by linarith), ?_, ?_, hrel⟩
  · rw [eq_div_iff (by positivity)]; exact hm
  · rw [eq_div_iff (by positivity)]
    linear_combination (y ^ 2 * (y - 1)) * hrel - (y * (T + 2) - (y - 1)) * hm

theorem sig1 {y : ℝ} (h0 : y ≠ 0) (h1 : y ≠ 1) (hN : -y^3 + 3*y^2 - 2*y + 1 ≠ 0) :
    S1 ((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) (-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1))) + 6 =
      (y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1)^2 / (y^2 * (y - 1) * (y^2 - y + 1)^2) := by
  have h1' : y - 1 ≠ 0 := sub_ne_zero.2 h1
  have hQ : y ^ 2 - y + 1 ≠ 0 := by nlinarith [sq_nonneg (y - 1 / 2)]
  obtain ⟨N, hN'⟩ : ∃ N, N = -y^3 + 3*y^2 - 2*y + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = y^4 - 2*y^3 + 3*y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = y - 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = y^2 - y + 1 := ⟨_, rfl⟩
  rw [← hN'] at hN ⊢
  rw [← hE'] at h1' ⊢
  rw [← hQ'] at hQ ⊢
  rw [← hq']
  unfold S1
  field_simp
  subst hN' hq' hE' hQ'
  ring

theorem sig2 {y : ℝ} (h0 : y ≠ 0) (h1 : y ≠ 1) (hN : -y^3 + 3*y^2 - 2*y + 1 ≠ 0) :
    S1 ((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) (-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1))) +
    S2 ((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) (-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1))) - 2 =
      -((y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1)) / (y * (y - 1) * (y^2 - y + 1)) := by
  have h1' : y - 1 ≠ 0 := sub_ne_zero.2 h1
  have hQ : y ^ 2 - y + 1 ≠ 0 := by nlinarith [sq_nonneg (y - 1 / 2)]
  obtain ⟨N, hN'⟩ : ∃ N, N = -y^3 + 3*y^2 - 2*y + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = y^4 - 2*y^3 + 3*y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = y - 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = y^2 - y + 1 := ⟨_, rfl⟩
  rw [← hN'] at hN ⊢
  rw [← hE'] at h1' ⊢
  rw [← hQ'] at hQ ⊢
  rw [← hq']
  unfold S1 S2
  field_simp
  subst hN' hq' hE' hQ'
  ring

/-- Combined information. -/
theorem param' {m T : ℝ} (hm : m ≤ -2) (hn : m - T - 2 < 0) (hG : G m T = 0) :
    ∃ y : ℝ, y ≠ 0 ∧ y ≠ 1 ∧ m = (-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)) ∧
      T = -(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)) ∧
      y * (m * (T + 2)) = (y - 1) * (m - T - 2) ∧
      S1 m T + 6 = (y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1)^2 / (y^2 * (y - 1) * (y^2 - y + 1)^2) ∧
      S1 m T + S2 m T - 2 = -((y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1)) / (y * (y - 1) * (y^2 - y + 1)) := by
  obtain ⟨y, h0, h1, h2, h3, h4⟩ := param (by linarith) (by linarith) hn.ne hG
  have hN : -y^3 + 3*y^2 - 2*y + 1 ≠ 0 := by
    intro h; rw [h, zero_div] at h2; linarith
  refine ⟨y, h0, h1, h2, h3, h4, ?_, ?_⟩
  · have := sig1 h0 h1 hN
    rw [← h2, ← h3] at this; exact this
  · have := sig2 h0 h1 hN
    rw [← h2, ← h3] at this; exact this

theorem s1_six {m t : ℝ} (h : Par m t) : S1 m t + 6 ≤ 0 := by
  have : S1 m t + 6 = (t - m - 2) * (-(m + t + 2)) / m := by
    have := h.hm.ne
    unfold S1; field_simp; ring
  rw [this]
  exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [h.hmt]) (by linarith [h.hmt, h.ht])) h.hm.le

theorem noH {m t : ℝ} (h : Par m t) (hG : G m (-t) = 0) (hl : S1 m t + S2 m t < 2) : False := by
  have hm2 : m ≤ -2 := by linarith [h.hmt, h.ht]
  obtain ⟨y, h0, h1, -, -, h4, h5, h6⟩ := param' hm2 (by linarith [h.ht]) hG
  have e1 : S1 m (-t) = S1 m t := by unfold S1; ring
  have e2 : S2 m (-t) = S2 m t := by unfold S2; ring
  rw [e1] at h5; rw [e1, e2] at h6
  have h7 := s1_six h
  have hQ : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have k1 : m * (-t + 2) < 0 := by nlinarith [h.ht]
  have k2 : m - -t - 2 < 0 := by linarith [h.ht]
  have hl' : S1 m t + S2 m t - 2 < 0 := by linarith
  rw [h6, neg_div, neg_lt_zero] at hl'
  rw [h5] at h7
  rcases lt_or_gt_of_ne h0 with hy | hy
  · have hp : 0 < y * (y - 1) * (y ^ 2 - y + 1) := mul_pos (mul_pos_of_neg_of_neg hy (by linarith)) hQ
    have hAB := (div_pos_iff_of_pos_right hp).1 hl'
    have hB : y^3 - y^2 + 2*y - 1 < 0 := by nlinarith [pow_pos (neg_pos.2 hy) 3, sq_nonneg y]
    have hA : y^3 - y^2 + 1 < 0 := by
      by_contra hc
      nlinarith [mul_nonneg (not_lt.1 hc) (neg_pos.2 hB).le]
    have : 0 < (y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1)^2 / (y^2 * (y - 1) * (y^2 - y + 1)^2) := by
      apply div_pos_of_neg_of_neg
      · exact mul_neg_of_neg_of_pos hA (by have := hB.ne; positivity)
      · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)
    linarith
  · have hy1 : 1 < y := by
      by_contra hc
      have : y < 1 := lt_of_le_of_ne (not_lt.1 hc) h1
      nlinarith [mul_neg_of_pos_of_neg hy k1, mul_pos_of_neg_of_neg (by linarith : y - 1 < 0) k2]
    have hA : 0 < y^3 - y^2 + 1 := by nlinarith [mul_pos (mul_pos hy hy) (sub_pos.2 hy1)]
    have hB : 0 < y^3 - y^2 + 2*y - 1 := by nlinarith [mul_pos (mul_pos hy hy) (sub_pos.2 hy1)]
    have hy2 : 0 < y - 1 := by linarith
    have : 0 < (y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1)^2 / (y^2 * (y - 1) * (y^2 - y + 1)^2) := by
      positivity
    linarith

theorem gammaY {m t : ℝ} (h : Par m t) (hG : G m t = 0) (hl : S1 m t + S2 m t ≤ 2) :
    ∃ y : ℝ, 0 < y ∧ y < 3 / 5 ∧ m = (-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)) ∧
      t = -(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)) ∧ y^3 - y^2 + 2*y - 1 ≤ 0 := by
  have hm2 : m ≤ -2 := by linarith [h.hmt, h.ht]
  obtain ⟨y, h0, h1, h2, h3, h4, h5, h6⟩ := param' hm2 (by linarith [h.hmt]) hG
  have h7 := s1_six h
  have hQ : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hl' : S1 m t + S2 m t - 2 ≤ 0 := by linarith
  rw [h6, neg_div, neg_nonpos] at hl'
  have hy : 0 < y := by
    by_contra hc
    have hy : y < 0 := lt_of_le_of_ne (not_lt.1 hc) h0
    have hp : 0 < y * (y - 1) * (y ^ 2 - y + 1) := mul_pos (mul_pos_of_neg_of_neg hy (by linarith)) hQ
    have hAB : 0 ≤ (y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1) := by
      by_contra hc2
      exact absurd hl' (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hc2) hp))
    have hB : y^3 - y^2 + 2*y - 1 < 0 := by nlinarith [pow_pos (neg_pos.2 hy) 3, sq_nonneg y]
    have hA : y^3 - y^2 + 1 ≤ 0 := by
      by_contra hc
      nlinarith [mul_pos (not_le.1 hc) (neg_pos.2 hB)]
    have : 0 ≤ (y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1)^2 / (y^2 * (y - 1) * (y^2 - y + 1)^2) := by
      apply div_nonneg_of_nonpos
      · exact mul_nonpos_of_nonpos_of_nonneg hA (by positivity)
      · exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)).le
    have hz : S1 m t + 6 = 0 := by linarith
    have hz2 : S1 m t + 6 = (t - m - 2) * (-(m + t + 2)) / m := by
      have := h.hm.ne
      unfold S1; field_simp; ring
    rw [hz2, div_eq_zero_iff] at hz
    have ht : t = m + 2 := by
      rcases hz with hz | hz
      · rcases mul_eq_zero.1 hz with hz | hz
        · linarith
        · linarith [h.hmt, h.ht]
      · linarith [h.hm]
    rw [ht] at h4
    have : y * (m + 2) ^ 2 = 4 := by linear_combination h4
    nlinarith [sq_nonneg (m + 2)]
  have hy1 : y < 1 := by
    by_contra hc
    have hy1 : 1 < y := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm h1)
    have hA : 0 < y^3 - y^2 + 1 := by nlinarith [mul_pos (mul_pos hy hy) (sub_pos.2 hy1)]
    have hB : 0 < y^3 - y^2 + 2*y - 1 := by nlinarith [mul_pos (mul_pos hy hy) (sub_pos.2 hy1)]
    have hy2 : 0 < y - 1 := by linarith
    have : 0 < (y^3 - y^2 + 1) * (y^3 - y^2 + 2*y - 1)^2 / (y^2 * (y - 1) * (y^2 - y + 1)^2) := by
      positivity
    linarith
  have hA : 0 < y^3 - y^2 + 1 := by nlinarith [mul_pos (mul_pos hy hy) (sub_pos.2 hy1)]
  have hB : y^3 - y^2 + 2*y - 1 ≤ 0 := by
    by_contra hc
    have hp : y * (y - 1) * (y ^ 2 - y + 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy (by linarith)) hQ
    exact absurd hl' (not_le.2 (div_neg_of_pos_of_neg (mul_pos hA (not_le.1 hc)) hp))
  refine ⟨y, hy, ?_, h2, h3, hB⟩
  by_contra hc
  have hc := not_lt.1 hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg y), mul_nonneg (sub_nonneg.2 hc) hy.le]

theorem polyN6 {y : ℝ} (hy0 : 0 < y) (hy1 : y < 3 / 5) : y^6 - 3*y^4 + 6*y^3 - 6*y^2 + 2*y - 1 < 0 := by
  have a : y ^ 4 * (y ^ 2 - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
  have b : 0 ≤ y ^ 2 * (3 / 5 - y) := mul_nonneg (by positivity) (by linarith)
  have c := sq_nonneg (y - 5 / 12)
  have e : y^6 - 3*y^4 + 6*y^3 - 6*y^2 + 2*y - 1 =
    y ^ 4 * (y ^ 2 - 3) - 6 * (y ^ 2 * (3 / 5 - y)) - 12 / 5 * (y - 5 / 12) ^ 2 - 7 / 12 := by ring
  rw [e]; linarith

theorem polyP8 {y : ℝ} (hy0 : 0 < y) (hy1 : y < 3 / 5) :
    0 < 2*y^8 - 4*y^7 + 5*y^6 - 4*y^5 + 5*y^4 - 8*y^3 + 8*y^2 - 4*y + 1 := by
  have a : 0 ≤ y ^ 6 * (y - 1) ^ 2 := by positivity
  have b : 1 / 2 ≤ 2 * y ^ 2 - 2 * y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have c : (1 / 2) ^ 2 ≤ (2 * y ^ 2 - 2 * y + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) b 2
  have d : y ^ 4 ≤ (3 / 5) ^ 4 := pow_le_pow_left₀ hy0.le hy1.le 4
  have e : -1 ≤ (1 - y) * (1 - 3 * y) := by nlinarith [sq_nonneg (y - 2 / 3)]
  have f : y ^ 4 * (-1) ≤ y ^ 4 * ((1 - y) * (1 - 3 * y)) := mul_le_mul_of_nonneg_left e (by positivity)
  have g : 2*y^8 - 4*y^7 + 5*y^6 - 4*y^5 + 5*y^4 - 8*y^3 + 8*y^2 - 4*y + 1 =
    2 * (y ^ 6 * (y - 1) ^ 2) + (2 * y ^ 2 - 2 * y + 1) ^ 2 + y ^ 4 * ((1 - y) * (1 - 3 * y)) := by ring
  rw [g]; norm_num at c d; linarith

theorem polyq6 (y : ℝ) : 0 < 3*y^6 - 6*y^5 + 9*y^4 - 6*y^3 + 4*y^2 - 2*y + 1 := by
  have g : 3*y^6 - 6*y^5 + 9*y^4 - 6*y^3 + 4*y^2 - 2*y + 1 =
    3 * (y ^ 2 * (y - 1)) ^ 2 + 6 * (y * (y - 1 / 2)) ^ 2 + 5 / 2 * (y - 2 / 5) ^ 2 + 3 / 5 := by ring
  rw [g]; positivity

theorem id_s {y : ℝ} (h0 : y ≠ 0) (h1 : y - 1 ≠ 0) (hQ : y ^ 2 - y + 1 ≠ 0) :
    ((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) + (-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1))) = -(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1) / (y^2 * (y - 1) * (y^2 - y + 1)) := by
  obtain ⟨N, hN'⟩ : ∃ N, N = -y^3 + 3*y^2 - 2*y + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = y^4 - 2*y^3 + 3*y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = y - 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 := ⟨_, rfl⟩
  rw [← hN', ← hq', ← hE', ← hQ', ← hC']
  rw [← hE'] at h1; rw [← hQ'] at hQ
  field_simp
  subst hN' hq' hE' hQ' hC'
  ring

theorem id_cm {m t y : ℝ} (h0 : y ≠ 0) (h1 : y - 1 ≠ 0) (hQ : y ^ 2 - y + 1 ≠ 0)
    (hC : y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 ≠ 0)
    (hs : m + t = -(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1) / (y^2 * (y - 1) * (y^2 - y + 1))) :
    -2 / (m + t) = 2 * y^2 * (y - 1) * (y^2 - y + 1) / (y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1) := by
  rw [hs]
  generalize (y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1) = C at *
  generalize y - 1 = E at *
  generalize y ^ 2 - y + 1 = Q at *
  field_simp

set_option maxHeartbeats 2000000 in
theorem id_1 {y : ℝ} (h0 : y ≠ 0) (h1 : y - 1 ≠ 0) (hQ : y ^ 2 - y + 1 ≠ 0) (hC : y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 ≠ 0) :
    2 * ((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) * ((-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1))) + 2) - (2 * y^2 * (y - 1) * (y^2 - y + 1) / (y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1)) * (((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) ^ 2 + ((-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1))) + 2) ^ 2) =
      2*(y^3 - 3*y^2 + 2*y - 1)^3*(y^3 - y^2 + 2*y - 1)/((y^3*(y - 1)*(y^2 - y + 1))*(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1)) := by
  obtain ⟨N, hN'⟩ : ∃ N, N = -y^3 + 3*y^2 - 2*y + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = y^4 - 2*y^3 + 3*y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = y - 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 := ⟨_, rfl⟩
  rw [← hN', ← hq', ← hE', ← hQ', ← hC']
  rw [← hE'] at h1; rw [← hQ'] at hQ; rw [← hC'] at hC
  field_simp
  subst hN' hq' hE' hQ' hC'
  ring

set_option maxHeartbeats 2000000 in
theorem id_2 {y : ℝ} (h0 : y ≠ 0) (h1 : y - 1 ≠ 0) (hQ : y ^ 2 - y + 1 ≠ 0) (hC : y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 ≠ 0) :
    -2 * ((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) * (2 - (-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))) - (2 * y^2 * (y - 1) * (y^2 - y + 1) / (y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1)) * (((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) ^ 2 + (2 - (-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))) ^ 2) =
      2*(-(y^6 - 3*y^4 + 6*y^3 - 6*y^2 + 2*y - 1))*(3*y^6 - 6*y^5 + 9*y^4 - 6*y^3 + 4*y^2 - 2*y + 1)/((y^3*(y - 1)*(y^2 - y + 1))*(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1)) := by
  obtain ⟨N, hN'⟩ : ∃ N, N = -y^3 + 3*y^2 - 2*y + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = y^4 - 2*y^3 + 3*y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = y - 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 := ⟨_, rfl⟩
  rw [← hN', ← hq', ← hE', ← hQ', ← hC']
  rw [← hE'] at h1; rw [← hQ'] at hQ; rw [← hC'] at hC
  field_simp
  subst hN' hq' hE' hQ' hC'
  ring

set_option maxHeartbeats 2000000 in
theorem id_3 {y : ℝ} (h0 : y ≠ 0) (h1 : y - 1 ≠ 0) (hQ : y ^ 2 - y + 1 ≠ 0) (hC : y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 ≠ 0) :
    2*((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)))*(-2*((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)))*(2-(-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))))*((-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))*(-2*((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)))*(2-(-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))))+2*(((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) ^ 2 + (2 - (-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))) ^ 2)) - (2 * y^2 * (y - 1) * (y^2 - y + 1) / (y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1))*(((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)))^2*(-2*((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)))*(2-(-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))))^2+((-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))*(-2*((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1)))*(2-(-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))))+2*(((-y^3 + 3*y^2 - 2*y + 1) / (y^2 * (y - 1))) ^ 2 + (2 - (-(y^4 - 2*y^3 + 3*y^2 - y + 1) / (y * (y^2 - y + 1)))) ^ 2))^2) =
      16*(y^3 - y^2 + 1)*(-(y^3 - y^2 + 2*y - 1))*(y^4 - 2*y^3 + 3*y^2 - y + 1)*(-(y^6 - 3*y^4 + 6*y^3 - 6*y^2 + 2*y - 1))*(2*y^8 - 4*y^7 + 5*y^6 - 4*y^5 + 5*y^4 - 8*y^3 + 8*y^2 - 4*y + 1)/(y^8*(y - 1)^4*(y^2 - y + 1)^2*(-(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1))) := by
  obtain ⟨N, hN'⟩ : ∃ N, N = -y^3 + 3*y^2 - 2*y + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = y^4 - 2*y^3 + 3*y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = y - 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = y^2 - y + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 := ⟨_, rfl⟩
  rw [← hN', ← hq', ← hE', ← hQ', ← hC']
  rw [← hE'] at h1; rw [← hQ'] at hQ; rw [← hC'] at hC
  field_simp
  subst hN' hq' hE' hQ' hC'
  ring

/-- The ordering facts used for the Markov cover. -/
theorem gammaFacts {m t : ℝ} (h : Par m t) (hG : G m t = 0) (hl : S1 m t + S2 m t ≤ 2) :
    nf m t (nf m t 1) = 2 / (m - t) ∧ -2 / (m + t) ≤ nf m t 1 ∧ -2 / (m + t) ≤ nf m t (-1) ∧
      -2 / (m + t) ≤ nf m t (nf m t (-1)) := by
  have hm0 := h.hm.ne
  have hmt1 : m - t ≠ 0 := by linarith [h.hmt]
  have hmt2 : m + t < 0 := by linarith [h.hm, h.ht]
  have hd1 : 0 < m ^ 2 + (t + 2) ^ 2 := by positivity
  have hd2 : 0 < m ^ 2 + (2 - t) ^ 2 := by positivity
  have e1 : nf m t 1 = 2 * m * (t + 2) / (m ^ 2 + (t + 2) ^ 2) := by unfold nf; ring_nf
  have e2 : nf m t (-1) = -2 * m * (2 - t) / (m ^ 2 + (2 - t) ^ 2) := by unfold nf; ring_nf
  have f1 : nf m t (nf m t 1) = 2 / (m - t) := by
    have hd := (den_pos (t := t) hm0 (nf m t 1)).ne'
    rw [nf, div_eq_div_iff hd hmt1, e1]
    field_simp
    unfold G at hG
    linear_combination (-(-m + t + 2)) * hG
  obtain ⟨y, hy0, hy1, hm, ht, hB⟩ := gammaY h hG hl
  have hQ : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hQne : y ^ 2 - y + 1 ≠ 0 := hQ.ne'
  have hy' : y - 1 < 0 := by linarith
  have hA : 0 < y^3 - y^2 + 1 := by nlinarith [mul_pos (mul_pos hy0 hy0) (neg_pos.2 hy')]
  have hq4 : 0 < y^4 - 2*y^3 + 3*y^2 - y + 1 := by nlinarith [sq_nonneg (y^2 - y), sq_nonneg (y - 1/2)]
  have hN6 := polyN6 hy0 hy1
  have hP8 := polyP8 hy0 hy1
  have hq6 := polyq6 y
  have hE3 : y^3 - 3*y^2 + 2*y - 1 < 0 := by nlinarith [mul_pos hy0 hy0, mul_pos (mul_pos hy0 hy0) (neg_pos.2 hy')]
  have hC2 : y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1 < 0 := by
    have hs : m + t = -(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1) / (y^2 * (y - 1) * (y^2 - y + 1)) := by
      rw [hm, ht]; exact id_s hy0.ne' hy'.ne hQne
    by_contra hc
    have : 0 ≤ m + t := by
      rw [hs]
      apply div_nonneg_of_nonpos (by linarith)
      exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hy') hQ).le
    linarith
  have hD3 : y^3 * (y - 1) * (y^2 - y + 1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hy') hQ
  have hcmne : m + t ≠ 0 := hmt2.ne
  have hcm : -2 / (m + t) = 2 * y^2 * (y - 1) * (y^2 - y + 1) / (y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1) := by
    refine id_cm hy0.ne' hy'.ne hQne hC2.ne ?_
    rw [hm, ht]; exact id_s hy0.ne' hy'.ne hQne
  have hc2 := hC2.ne
  have hy1' := hy'.ne
  have f2 : -2 / (m + t) ≤ nf m t 1 := by
    rw [e1, le_div_iff₀ hd1, ← sub_nonneg]
    have : 2 * m * (t + 2) - -2 / (m + t) * (m ^ 2 + (t + 2) ^ 2) =
        2*(y^3 - 3*y^2 + 2*y - 1)^3*(y^3 - y^2 + 2*y - 1)/((y^3*(y - 1)*(y^2 - y + 1))*(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1)) := by
      rw [hcm, hm, ht]; exact id_1 hy0.ne' hy'.ne hQne hC2.ne
    rw [this]
    apply div_nonneg _ (mul_pos_of_neg_of_neg hD3 hC2).le
    have : (y^3 - 3*y^2 + 2*y - 1)^3 < 0 := Odd.pow_neg (by decide) hE3
    nlinarith
  have f3 : -2 / (m + t) ≤ nf m t (-1) := by
    rw [e2, le_div_iff₀ hd2, ← sub_nonneg]
    have : -2 * m * (2 - t) - -2 / (m + t) * (m ^ 2 + (2 - t) ^ 2) =
        2*(-(y^6 - 3*y^4 + 6*y^3 - 6*y^2 + 2*y - 1))*(3*y^6 - 6*y^5 + 9*y^4 - 6*y^3 + 4*y^2 - 2*y + 1)/((y^3*(y - 1)*(y^2 - y + 1))*(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1)) := by
      rw [hcm, hm, ht]; exact id_2 hy0.ne' hy'.ne hQne hC2.ne
    rw [this]
    apply div_nonneg _ (mul_pos_of_neg_of_neg hD3 hC2).le
    have := neg_pos.2 hN6
    positivity
  refine ⟨f1, f2, f3, ?_⟩
  have hd := den_pos (t := t) hm0 (nf m t (-1))
  rw [nf, le_div_iff₀ hd, ← sub_nonneg]
  have : 0 ≤ (2 * m * nf m t (-1) * (t * nf m t (-1) + 2) - -2 / (m + t) * (m ^ 2 * nf m t (-1) ^ 2 + (t * nf m t (-1) + 2) ^ 2)) * (m ^ 2 + (2 - t) ^ 2) ^ 2 := by
    have e3 : nf m t (-1) * (m ^ 2 + (2 - t) ^ 2) = -2 * m * (2 - t) := by
      rw [e2]; field_simp
    have e4 : (2 * m * nf m t (-1) * (t * nf m t (-1) + 2) - -2 / (m + t) * (m ^ 2 * nf m t (-1) ^ 2 + (t * nf m t (-1) + 2) ^ 2)) * (m ^ 2 + (2 - t) ^ 2) ^ 2
        = 2*m*(-2*m*(2-t))*(t*(-2*m*(2-t))+2*(m ^ 2 + (2 - t) ^ 2)) - -2 / (m + t)*(m^2*(-2*m*(2-t))^2+(t*(-2*m*(2-t))+2*(m ^ 2 + (2 - t) ^ 2))^2) := by
      rw [← e3]; ring
    rw [e4]
    have e5 : 2*m*(-2*m*(2-t))*(t*(-2*m*(2-t))+2*(m ^ 2 + (2 - t) ^ 2)) - -2 / (m + t)*(m^2*(-2*m*(2-t))^2+(t*(-2*m*(2-t))+2*(m ^ 2 + (2 - t) ^ 2))^2) =
        16*(y^3 - y^2 + 1)*(-(y^3 - y^2 + 2*y - 1))*(y^4 - 2*y^3 + 3*y^2 - y + 1)*(-(y^6 - 3*y^4 + 6*y^3 - 6*y^2 + 2*y - 1))*(2*y^8 - 4*y^7 + 5*y^6 - 4*y^5 + 5*y^4 - 8*y^3 + 8*y^2 - 4*y + 1)/(y^8*(y - 1)^4*(y^2 - y + 1)^2*(-(y^6 - 2*y^5 + y^4 + 2*y^3 - 4*y^2 + 2*y - 1))) := by
      rw [hcm, hm, ht]
      exact id_3 hy0.ne' hy'.ne hQne hC2.ne
    rw [e5]
    have g1 := neg_pos.2 hN6
    have g2 : 0 ≤ -(y^3 - y^2 + 2*y - 1) := by linarith
    have g3 := neg_pos.2 hC2
    have g4 : 0 < (y - 1) ^ 4 := by positivity
    positivity
  by_contra hc
  exact absurd this (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hc) (by positivity)))

end Iso

namespace Iso

theorem tetra {f : ℝ → ℝ} (hf : Continuous f) (hmem : ∀ x, f x ∈ Icc (-1 : ℝ) 1)
    (K0 K1 K2 K3 L0 L1 L2 L3 : ℝ × ℝ)
    (hK : ∀ i, Icc ((![K0, K1, K2, K3] : Fin 4 → ℝ × ℝ) i).1 ((![K0, K1, K2, K3] : Fin 4 → ℝ × ℝ) i).2 ⊆ Icc (-1) 1)
    (i0 : InjOn f (Icc K0.1 K0.2)) (i1 : InjOn f (Icc K1.1 K1.2)) (i2 : InjOn f (Icc K2.1 K2.2))
    (i3 : InjOn f (Icc K3.1 K3.2))
    (m1 : ∀ x ∈ Icc K1.1 K1.2, f x ∈ Icc K0.1 K0.2) (m2 : ∀ x ∈ Icc K2.1 K2.2, f x ∈ Icc K1.1 K1.2)
    (m3 : ∀ x ∈ Icc K3.1 K3.2, f x ∈ Icc K2.1 K2.2)
    (hcov : ∀ x ∈ Icc (-1 : ℝ) 1, x ∈ Icc K0.1 K0.2 ∨ x ∈ Icc K1.1 K1.2 ∨ x ∈ Icc K2.1 K2.2 ∨ x ∈ Icc K3.1 K3.2)
    (hne : ∀ i, ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) i).1 ≤ ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) i).2)
    (hL : ∀ i, Icc ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) i).1 ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) i).2 ⊆ Icc (-1) 1)
    (s0 : ∀ i, Icc ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) i).1 ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) i).2 ⊆ f '' Icc L0.1 L0.2)
    (s1 : Icc L0.1 L0.2 ⊆ f '' Icc L1.1 L1.2) (s2 : Icc L1.1 L1.2 ⊆ f '' Icc L2.1 L2.2)
    (s3 : Icc L2.1 L2.2 ⊆ f '' Icc L3.1 L3.2)
    (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Icc ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) i).1 ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) i).2,
      ∀ y ∈ Icc ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) j).1 ((![L0, L1, L2, L3] : Fin 4 → ℝ × ℝ) j).2, ε ≤ |x - y|)
    (l : ℝ) (hl : 1 ≤ l) (hl4 : l ^ 4 = l ^ 3 + l ^ 2 + l + 1) :
    Dynamics.coverEntropy f (Icc (-1) 1) = (Real.log l : EReal) := by
  have hl0 : 0 < l := by linarith
  apply le_antisymm
  · refine upper ![K0, K1, K2, K3] ![Finset.univ, {0}, {1}, {2}] ![l ^ 3, l ^ 2, l, 1] l hl ?_ ?_ hK hf ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> positivity
    · intro i
      fin_cases i
      · simp [Fin.sum_univ_four]; nlinarith
      · simp; nlinarith
      · simp; nlinarith
      · simp
    · intro i
      fin_cases i
      · exact i0
      · exact i1
      · exact i2
      · exact i3
    · intro i x hx
      fin_cases i
      · rcases hcov _ (hmem x) with h | h | h | h
        · exact ⟨0, by simp, h⟩
        · exact ⟨1, by simp, h⟩
        · exact ⟨2, by simp, h⟩
        · exact ⟨3, by simp, h⟩
      · exact ⟨0, by simp, m1 x hx⟩
      · exact ⟨1, by simp, m2 x hx⟩
      · exact ⟨2, by simp, m3 x hx⟩
    · intro x hx
      rcases hcov x hx with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  · refine lower ![L0, L1, L2, L3] ![Finset.univ, {0}, {1}, {2}] ![l ^ 3, l ^ 2, l, 1] l (l ^ 3) ε hl0
      (by positivity) hε ?_ ?_ hne hL ?_ hsep 0 (by simp; positivity)
    · intro i
      have h2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
      have h3 : 1 ≤ l ^ 3 := one_le_pow₀ hl
      fin_cases i
      · simp
      · simp; nlinarith
      · simp; nlinarith
      · simpa using h3
    · intro i
      fin_cases i
      · simp [Fin.sum_univ_four]; nlinarith
      · simp; nlinarith
      · simp; nlinarith
      · simp
    · intro i j hj
      fin_cases i
      · exact s0 j
      · have : j = 0 := by simpa using hj
        subst this; exact s1
      · have : j = 1 := by simpa using hj
        subst this; exact s2
      · have : j = 2 := by simpa using hj
        subst this; exact s3

theorem nf_contOn {s : Set ℝ} {M T X : ℝ → ℝ} (hM : ContinuousOn M s) (hT : ContinuousOn T s)
    (hX : ContinuousOn X s) (h0 : ∀ r ∈ s, M r ≠ 0) : ContinuousOn (fun r => nf (M r) (T r) (X r)) s := by
  unfold nf
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => (den_pos (h0 r hr) _).ne'

theorem nf_le {m t x y : ℝ} (hm : m ≠ 0)
    (h : 2 * m * x * (t * x + 2) ≤ y * (m ^ 2 * x ^ 2 + (t * x + 2) ^ 2)) : nf m t x ≤ y := by
  unfold nf; rwa [div_le_iff₀ (den_pos hm x)]
theorem le_nf {m t x y : ℝ} (hm : m ≠ 0)
    (h : y * (m ^ 2 * x ^ 2 + (t * x + 2) ^ 2) ≤ 2 * m * x * (t * x + 2)) : y ≤ nf m t x := by
  unfold nf; rwa [le_div_iff₀ (den_pos hm x)]

theorem surj_inc {f : ℝ → ℝ} (hf : Continuous f) {a b c d : ℝ} (hab : a ≤ b) (h1 : f a ≤ c) (h2 : d ≤ f b) :
    Icc c d ⊆ f '' Icc a b :=
  (Icc_subset_Icc h1 h2).trans (intermediate_value_Icc hab hf.continuousOn)
theorem surj_dec {f : ℝ → ℝ} (hf : Continuous f) {a b c d : ℝ} (hab : a ≤ b) (h1 : f b ≤ c) (h2 : d ≤ f a) :
    Icc c d ⊆ f '' Icc a b :=
  (Icc_subset_Icc h1 h2).trans (intermediate_value_Icc' hab hf.continuousOn)

theorem sep_of (L : Fin 4 → ℝ × ℝ) {ε : ℝ}
    (h : ∀ i j, i ≠ j → (L i).2 + ε ≤ (L j).1 ∨ (L j).2 + ε ≤ (L i).1) :
    ∀ i j, i ≠ j → ∀ x ∈ Icc (L i).1 (L i).2, ∀ y ∈ Icc (L j).1 (L j).2, ε ≤ |x - y| := by
  intro i j hij x hx y hy
  rw [le_abs]
  rcases h i j hij with h | h
  · right; linarith [hx.2, hy.1]
  · left; linarith [hx.1, hy.2]

theorem gapA : ∀ i j : Fin 4, i ≠ j →
    ((![(-11/20, 2/25), (3/10, 23/50), (27/50, 67/100), (73/100, 97/100)] : Fin 4 → ℝ × ℝ) i).2 + 1/20 ≤
      ((![(-11/20, 2/25), (3/10, 23/50), (27/50, 67/100), (73/100, 97/100)] : Fin 4 → ℝ × ℝ) j).1 ∨
    ((![(-11/20, 2/25), (3/10, 23/50), (27/50, 67/100), (73/100, 97/100)] : Fin 4 → ℝ × ℝ) j).2 + 1/20 ≤
      ((![(-11/20, 2/25), (3/10, 23/50), (27/50, 67/100), (73/100, 97/100)] : Fin 4 → ℝ × ℝ) i).1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (left; norm_num; done) | (right; norm_num; done)

theorem gapB : ∀ i j : Fin 4, i ≠ j →
    ((![(-9/100, 3/50), (53/100, 22/25), (-21/25, -6/25), (3/20, 2/5)] : Fin 4 → ℝ × ℝ) i).2 + 1/20 ≤
      ((![(-9/100, 3/50), (53/100, 22/25), (-21/25, -6/25), (3/20, 2/5)] : Fin 4 → ℝ × ℝ) j).1 ∨
    ((![(-9/100, 3/50), (53/100, 22/25), (-21/25, -6/25), (3/20, 2/5)] : Fin 4 → ℝ × ℝ) j).2 + 1/20 ≤
      ((![(-9/100, 3/50), (53/100, 22/25), (-21/25, -6/25), (3/20, 2/5)] : Fin 4 → ℝ × ℝ) i).1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (left; norm_num; done) | (right; norm_num; done)

theorem numB {m t : ℝ} (hm1 : -18471/1000 ≤ m) (hm2 : m ≤ -18449/1000) (ht1 : -28676/10000 ≤ t)
    (ht2 : t ≤ -28673/10000) :
    2 / 5 ≤ nf m t (-1) ∧ nf m t (-1) ≤ 3 / 5 ∧ (22/25 : ℝ) ≤ nf m t (-9/100) ∧ nf m t (3/50) ≤ -21/25 ∧
    nf m t (53/100) ≤ -9/100 ∧ 3/50 ≤ nf m t (22/25) ∧ nf m t (-21/25) ≤ 53/100 ∧ 22/25 ≤ nf m t (-6/25) ∧
    nf m t (3/20) ≤ -21/25 ∧ -6/25 ≤ nf m t (2/5) := by
  have hm0 : m ≠ 0 := by intro h; rw [h] at hm2; norm_num at hm2
  have q1 := mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hm2)
  have q2 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht2)
  have q3 := mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 ht1)
  have q4 := mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 ht2)
  have q5 := mul_nonneg (sub_nonneg.2 hm2) (sub_nonneg.2 ht1)
  have q6 := mul_nonneg (sub_nonneg.2 hm2) (sub_nonneg.2 ht2)
  have r1 := sq_nonneg (m + 18471/1000)
  have r2 := sq_nonneg (t + 28676/10000)
  refine ⟨le_nf hm0 ?_, nf_le hm0 ?_, le_nf hm0 ?_, nf_le hm0 ?_, nf_le hm0 ?_, le_nf hm0 ?_, nf_le hm0 ?_,
    le_nf hm0 ?_, nf_le hm0 ?_, le_nf hm0 ?_⟩ <;> first | linarith | nlinarith

set_option maxHeartbeats 2000000 in
theorem pointA (l : ℝ) (hl : 1 ≤ l) (hl4 : l ^ 4 = l ^ 3 + l ^ 2 + l + 1) :
    ∃ m t : ℝ, Par m t ∧ Dynamics.coverEntropy (nf m t) (Icc (-1) 1) = (Real.log l : EReal) ∧
      S1 m t = -6 ∧ S2 m t < 8 := by
  have hc : ContinuousOn (fun m : ℝ => nf m (m + 2) (nf m (m + 2) (nf m (m + 2) 1)) + 2 / (m + (m + 2)))
      (Icc (-6657/1000 : ℝ) (-6656/1000)) := by
    have h0 : ∀ r ∈ Icc (-6657/1000 : ℝ) (-6656/1000), id r ≠ 0 := fun r hr => by
      have := hr.2; simp only [id]; intro h; rw [h] at this; norm_num at this
    have hT : ContinuousOn (fun m : ℝ => m + 2) (Icc (-6657/1000 : ℝ) (-6656/1000)) := by fun_prop
    have c1 := nf_contOn continuousOn_id hT continuousOn_const (X := fun _ => 1) h0
    have c2 := nf_contOn continuousOn_id hT c1 h0
    have c3 := nf_contOn continuousOn_id hT c2 h0
    refine c3.add (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro r hr h; have := hr.2; linarith
  have hroot := intermediate_value_Icc' (by norm_num : (-6657/1000 : ℝ) ≤ -6656/1000) hc
  have h0 : (0 : ℝ) ∈ Icc (nf (-6656/1000) ((-6656/1000) + 2) (nf (-6656/1000) ((-6656/1000) + 2) (nf (-6656/1000) ((-6656/1000) + 2) 1)) + 2 / ((-6656/1000) + ((-6656/1000) + 2)))
      (nf (-6657/1000) ((-6657/1000) + 2) (nf (-6657/1000) ((-6657/1000) + 2) (nf (-6657/1000) ((-6657/1000) + 2) 1)) + 2 / ((-6657/1000) + ((-6657/1000) + 2))) := by
    constructor <;> · unfold nf; norm_num
  obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ := hroot h0
  simp only at hm
  obtain ⟨t, ht⟩ : ∃ t, t = m + 2 := ⟨_, rfl⟩
  rw [← ht] at hm
  have hpar : Par m t := ⟨by linarith, by linarith, by linarith⟩
  have hm0 := hpar.hm.ne
  have hq := mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hm2)
  have hcp : 2 / (m - t) = -1 := by rw [ht]; norm_num
  have hcm0 := hpar.cm_pos
  have hcmlt : -2 / (m + t) < 1 / 5 := by
    rw [div_lt_iff_of_neg (by linarith)]; linarith
  have hfa : nf m t (nf m t (nf m t 1)) = -2 / (m + t) := by
    rw [neg_div]; linarith
  have hcont := nf_cont (t := t) hm0
  have hb1 : nf m t 1 ≤ 7 / 10 := nf_le hm0 (by rw [ht]; nlinarith)
  have hb2 : 68 / 100 ≤ nf m t 1 := le_nf hm0 (by rw [ht]; nlinarith)
  have hmono := hpar.mono2
  have ha1 : 2 / 5 ≤ nf m t (68 / 100) := le_nf hm0 (by rw [ht]; nlinarith)
  have hbmem : nf m t 1 ∈ Icc (-2 / (m + t)) 1 := ⟨by linarith, by linarith⟩
  have h1mem : (1 : ℝ) ∈ Icc (-2 / (m + t)) 1 := ⟨by linarith, le_rfl⟩
  have ha2 : 2 / 5 ≤ nf m t (nf m t 1) :=
    ha1.trans (hmono.monotoneOn ⟨by linarith, by norm_num⟩ hbmem hb2)
  have hab : nf m t (nf m t 1) < nf m t 1 := hmono hbmem h1mem (by linarith)
  have hamem : nf m t (nf m t 1) ∈ Icc (-2 / (m + t)) 1 := ⟨by linarith, by linarith⟩
  have hcmmem : -2 / (m + t) ∈ Icc (-2 / (m + t)) 1 := ⟨le_rfl, by linarith⟩
  have hfcm : nf m t (-2 / (m + t)) = -1 := nf_cm (by linarith) hm0
  generalize hb : nf m t 1 = b at *
  generalize ha : nf m t b = a at *
  refine ⟨m, t, hpar, ?_, ?_, ?_⟩
  · refine tetra hcont (nf_mem hm0) (-1, -2 / (m + t)) (-2 / (m + t), a) (a, b) (b, 1)
      (-11/20, 2/25) (3/10, 23/50) (27/50, 67/100) (73/100, 97/100) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (1/20) (by norm_num) ?_ l hl hl4
    · intro i; apply Icc_subset_Icc <;> fin_cases i <;> simp <;> linarith
    · have := hpar.anti.injOn; rw [hcp] at this; exact this
    · exact hmono.injOn.mono (Icc_subset_Icc le_rfl (by linarith))
    · exact hmono.injOn.mono (Icc_subset_Icc (by linarith) (by linarith))
    · exact hmono.injOn.mono (Icc_subset_Icc (by linarith) le_rfl)
    · intro x hx
      have hx1 : x ∈ Icc (-2 / (m + t)) 1 := ⟨hx.1, hx.2.trans (by linarith)⟩
      exact ⟨(nf_mem hm0 x).1, hfa ▸ hmono.monotoneOn hx1 hamem hx.2⟩
    · intro x hx
      have hx1 : x ∈ Icc (-2 / (m + t)) 1 := ⟨le_trans (by linarith) hx.1, hx.2.trans (by linarith)⟩
      exact ⟨hfa ▸ hmono.monotoneOn hamem hx1 hx.1, ha ▸ hmono.monotoneOn hx1 hbmem hx.2⟩
    · intro x hx
      have hx1 : x ∈ Icc (-2 / (m + t)) 1 := ⟨le_trans (by linarith) hx.1, hx.2⟩
      exact ⟨ha ▸ hmono.monotoneOn hbmem hx1 hx.1, hb ▸ hmono.monotoneOn hx1 h1mem hx.2⟩
    · intro x hx
      rcases le_total x (-2 / (m + t)) with h | h
      · exact Or.inl ⟨hx.1, h⟩
      rcases le_total x a with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      rcases le_total x b with h'' | h''
      · exact Or.inr (Or.inr (Or.inl ⟨h', h''⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h'', hx.2⟩))
    · intro i; fin_cases i <;> norm_num
    · intro i; apply Icc_subset_Icc <;> fin_cases i <;> norm_num
    · have e1 : (97/100 : ℝ) ≤ nf m t (-11/20) := le_nf hm0 (by rw [ht]; nlinarith)
      have e2 : nf m t (2/25) ≤ -11/20 := nf_le hm0 (by rw [ht]; nlinarith)
      intro i
      refine surj_dec hcont (by norm_num) ?_ ?_
      · refine e2.trans ?_; fin_cases i <;> norm_num
      · refine le_trans ?_ e1; fin_cases i <;> norm_num
    · exact surj_inc hcont (by norm_num) (nf_le hm0 (by rw [ht]; nlinarith)) (le_nf hm0 (by rw [ht]; nlinarith))
    · exact surj_inc hcont (by norm_num) (nf_le hm0 (by rw [ht]; nlinarith)) (le_nf hm0 (by rw [ht]; nlinarith))
    · exact surj_inc hcont (by norm_num) (nf_le hm0 (by rw [ht]; nlinarith)) (le_nf hm0 (by rw [ht]; nlinarith))
    · exact sep_of _ gapA
  · unfold S1; rw [ht]; field_simp; ring
  · have : S2 m t = -6 * m - m ^ 2 + 8 / (-m) := by unfold S2; rw [ht]; field_simp; ring
    rw [this]
    have h8 : 8 / (-m) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    nlinarith

set_option maxHeartbeats 2000000 in
theorem pointB (l : ℝ) (hl : 1 ≤ l) (hl4 : l ^ 4 = l ^ 3 + l ^ 2 + l + 1) :
    ∃ m t : ℝ, Par m t ∧ Dynamics.coverEntropy (nf m t) (Icc (-1) 1) = (Real.log l : EReal) ∧
      2 < S1 m t + S2 m t := by
  let M : ℝ → ℝ := fun r => -(r - 1) ^ 2 / (r + 1)
  let T : ℝ → ℝ := fun r => -(1 + 3 * r ^ 2) / (r * (r + 1))
  have bM : ∀ r ∈ Icc (2127/100 : ℝ) (2129/100), -18471/1000 ≤ M r ∧ M r ≤ -18449/1000 := by
    intro r hr
    have h1 : 0 < r + 1 := by linarith [hr.1]
    have hq := mul_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hr.2)
    constructor
    · rw [le_div_iff₀ h1]; nlinarith [sq_nonneg (r - 2127/100)]
    · rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (r - 2127/100)]
  have bT : ∀ r ∈ Icc (2127/100 : ℝ) (2129/100), -28676/10000 ≤ T r ∧ T r ≤ -28673/10000 := by
    intro r hr
    have h1 : 0 < r * (r + 1) := by have := hr.1; nlinarith
    have hq := mul_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hr.2)
    constructor
    · rw [le_div_iff₀ h1]; nlinarith [sq_nonneg (r - 2127/100)]
    · rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (r - 2127/100)]
  have hc : ContinuousOn (fun r : ℝ => nf (M r) (T r) (nf (M r) (T r) (-1)) - 2 / (M r - T r))
      (Icc (2127/100 : ℝ) (2129/100)) := by
    have h0 : ∀ r ∈ Icc (2127/100 : ℝ) (2129/100), M r ≠ 0 := fun r hr => by
      have := (bM r hr).2; intro h; rw [h] at this; norm_num at this
    have hM : ContinuousOn M (Icc (2127/100 : ℝ) (2129/100)) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => by linarith [hr.1]
    have hT : ContinuousOn T (Icc (2127/100 : ℝ) (2129/100)) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => by have := hr.1; positivity
    have c1 := nf_contOn hM hT continuousOn_const (X := fun _ => -1) h0
    have c2 := nf_contOn hM hT c1 h0
    refine c2.sub (ContinuousOn.div (by fun_prop) (hM.sub hT) ?_)
    intro r hr h; have := (bM r hr).2; have := (bT r hr).1; linarith
  have hroot := intermediate_value_Icc' (by norm_num : (2127/100 : ℝ) ≤ 2129/100) hc
  have h0 : (0 : ℝ) ∈ Icc (nf (M (2129/100)) (T (2129/100)) (nf (M (2129/100)) (T (2129/100)) (-1)) - 2 / (M (2129/100) - T (2129/100)))
      (nf (M (2127/100)) (T (2127/100)) (nf (M (2127/100)) (T (2127/100)) (-1)) - 2 / (M (2127/100) - T (2127/100))) := by
    constructor <;> · simp only [M, T]; unfold nf; norm_num
  obtain ⟨r, hr, hrr⟩ := hroot h0
  simp only at hrr
  obtain ⟨hm1, hm2⟩ := bM r hr
  obtain ⟨ht1, ht2⟩ := bT r hr
  have hf1 : nf (M r) (T r) 1 = -2 / (M r + T r) := by
    have hm0 : M r ≠ 0 := by intro h; rw [h] at hm2; norm_num at hm2
    have hd := (den_pos (t := T r) hm0 1).ne'
    have hs : M r + T r ≠ 0 := by intro h; linarith
    rw [nf, div_eq_div_iff hd hs]
    have h1 : r + 1 ≠ 0 := by linarith [hr.1]
    have h2 : r ≠ 0 := by linarith [hr.1]
    simp only [M, T]
    field_simp
    ring
  generalize M r = m at *
  generalize T r = t at *
  have hpar : Par m t := ⟨by linarith, by linarith, by linarith⟩
  have hm0 := hpar.hm.ne
  have hcont := nf_cont (t := t) hm0
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := numB hm1 hm2 ht1 ht2
  have hcp0 := hpar.cp_neg
  have hcp1 := hpar.cp_lo
  have hcm0 := hpar.cm_pos
  have hcmlt : -2 / (m + t) < 1 / 5 := by
    rw [div_lt_iff_of_neg (by linarith)]; linarith
  have hfp : nf m t (nf m t (-1)) = 2 / (m - t) := by linarith
  have hp1 : 2 / 5 ≤ nf m t (-1) := n1
  have hp2 : nf m t (-1) ≤ 3 / 5 := n2
  have hmono := hpar.mono2
  have hmono1 := hpar.mono1
  have hfcp : nf m t (2 / (m - t)) = 1 := nf_cp (by linarith) hm0
  have h1mem : (1 : ℝ) ∈ Icc (-2 / (m + t)) 1 := ⟨by linarith, le_rfl⟩
  have hpmem : nf m t (-1) ∈ Icc (-2 / (m + t)) 1 := ⟨by linarith, by linarith⟩
  generalize hp : nf m t (-1) = p at *
  refine ⟨m, t, hpar, ?_, ?_⟩
  · refine tetra hcont (nf_mem hm0) (2 / (m - t), -2 / (m + t)) (p, 1) (-1, 2 / (m - t)) (-2 / (m + t), p)
      (-9/100, 3/50) (53/100, 22/25) (-21/25, -6/25) (3/20, 2/5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (1/20) (by norm_num) ?_ l hl hl4
    · intro i; apply Icc_subset_Icc <;> fin_cases i <;> simp <;> linarith
    · exact hpar.anti.injOn
    · exact hmono.injOn.mono (Icc_subset_Icc (by linarith) le_rfl)
    · exact hmono1.injOn
    · exact hmono.injOn.mono (Icc_subset_Icc le_rfl (by linarith))
    · intro x hx
      have hx1 : x ∈ Icc (-2 / (m + t)) 1 := ⟨le_trans (by linarith) hx.1, hx.2⟩
      exact ⟨hfp ▸ hmono.monotoneOn hpmem hx1 hx.1, hf1 ▸ hmono.monotoneOn hx1 h1mem hx.2⟩
    · intro x hx
      exact ⟨hp ▸ hmono1.monotoneOn ⟨le_rfl, hcp1⟩ hx hx.1, (nf_mem hm0 x).2⟩
    · intro x hx
      have hx1 : x ∈ Icc (-2 / (m + t)) 1 := ⟨hx.1, hx.2.trans (by linarith)⟩
      exact ⟨(nf_mem hm0 x).1, hfp ▸ hmono.monotoneOn hx1 hpmem hx.2⟩
    · intro x hx
      rcases le_total x (2 / (m - t)) with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨hx.1, h⟩))
      rcases le_total x (-2 / (m + t)) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      rcases le_total x p with h'' | h''
      · exact Or.inr (Or.inr (Or.inr ⟨h', h''⟩))
      · exact Or.inr (Or.inl ⟨h'', hx.2⟩)
    · intro i; fin_cases i <;> norm_num
    · intro i; apply Icc_subset_Icc <;> fin_cases i <;> norm_num
    · have e1 : (22/25 : ℝ) ≤ nf m t (-9/100) := n3
      have e2 : nf m t (3/50) ≤ -21/25 := n4
      intro i
      refine surj_dec hcont (by norm_num) ?_ ?_
      · refine e2.trans ?_; fin_cases i <;> norm_num
      · refine le_trans ?_ e1; fin_cases i <;> norm_num
    · exact surj_inc hcont (by norm_num) n5 n6
    · exact surj_inc hcont (by norm_num) n7 n8
    · exact surj_inc hcont (by norm_num) n9 n10
    · exact sep_of _ gapB
  · have e : S1 m t + S2 m t - 2 = -(m^3 + m^2*t^2 - m^2 + m*t^2 + t^2 - 4) / m ^ 2 := by
      unfold S1 S2; field_simp; ring
    have hpos : 0 < S1 m t + S2 m t - 2 := by
      rw [e]
      apply div_pos _ (by positivity)
      have ht3 : t ^ 2 ≤ 9 := by nlinarith
      have hmm : 0 < m ^ 2 := by positivity
      have : m ^ 2 * (m + t ^ 2 - 1) ≤ m ^ 2 * (-10) := mul_le_mul_of_nonneg_left (by linarith) hmm.le
      nlinarith [sq_nonneg t, mul_nonneg (neg_nonneg.2 hpar.hm.le) (sq_nonneg t)]
    linarith

theorem entGamma {m t : ℝ} (h : Par m t) (hG : G m t = 0) (hl : S1 m t + S2 m t ≤ 2) :
    Dynamics.coverEntropy (nf m t) (Icc (-1) 1) ≤ (Real.log (9 / 5) : EReal) := by
  obtain ⟨g1, g2, g3, g4⟩ := gammaFacts h hG hl
  have hm0 := h.hm.ne
  have hcont := nf_cont (t := t) hm0
  have hcp0 := h.cp_neg
  have hcp1 := h.cp_lo
  have hcm0 := h.cm_pos
  have hcm1 := h.cm_lt
  have hmono := h.mono2
  have hmono1 := h.mono1
  have hfcp : nf m t (2 / (m - t)) = 1 := nf_cp (by linarith [h.hmt]) hm0
  have b1 := (nf_mem (t := t) hm0 1).2
  have b2 := (nf_mem (t := t) hm0 (-1)).2
  have h1mem : (1 : ℝ) ∈ Icc (-2 / (m + t)) 1 := ⟨hcm1.le, le_rfl⟩
  have hemem : nf m t 1 ∈ Icc (-2 / (m + t)) 1 := ⟨g2, b1⟩
  have hzmem : nf m t (-1) ∈ Icc (-2 / (m + t)) 1 := ⟨g3, b2⟩
  generalize he : nf m t 1 = e at *
  generalize hz : nf m t (-1) = z at *
  refine upper ![(-1, 2 / (m - t)), (z, 1), (-2 / (m + t), e), (2 / (m - t), -2 / (m + t)), (e, 1)]
    ![{1}, {2}, {0}, {0, 2, 3, 4}, {2, 3}] ![1, 1, 1, 20, 12] (9 / 5) (by norm_num) ?_ ?_ ?_ hcont ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i
    fin_cases i
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num
    · show ∑ j ∈ ({0, 2, 3, 4} : Finset (Fin 5)), _ ≤ _
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      show (1 : ℝ) + (1 + (20 + 12)) ≤ 9 / 5 * 20
      norm_num
    · show ∑ j ∈ ({2, 3} : Finset (Fin 5)), _ ≤ _
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      show (1 : ℝ) + 20 ≤ 9 / 5 * 12
      norm_num
  · intro i; apply Icc_subset_Icc <;> fin_cases i <;> simp <;> linarith
  · intro i
    fin_cases i
    · exact hmono1.injOn
    · exact hmono.injOn.mono (Icc_subset_Icc g3 le_rfl)
    · exact hmono.injOn.mono (Icc_subset_Icc le_rfl b1)
    · exact h.anti.injOn
    · exact hmono.injOn.mono (Icc_subset_Icc g2 le_rfl)
  · intro i x hx
    fin_cases i
    · exact ⟨1, by simp, hz ▸ hmono1.monotoneOn ⟨le_rfl, hcp1⟩ hx hx.1, (nf_mem hm0 x).2⟩
    · have hx1 : x ∈ Icc (-2 / (m + t)) 1 := ⟨g3.trans hx.1, hx.2⟩
      exact ⟨2, by simp, g4.trans (hmono.monotoneOn hzmem hx1 hx.1), he ▸ hmono.monotoneOn hx1 h1mem hx.2⟩
    · have hx1 : x ∈ Icc (-2 / (m + t)) 1 := ⟨hx.1, hx.2.trans b1⟩
      exact ⟨0, by simp, (nf_mem hm0 x).1, g1 ▸ hmono.monotoneOn hx1 hemem hx.2⟩
    · have hy := nf_mem (t := t) hm0 x
      rcases le_total (nf m t x) (2 / (m - t)) with h1 | h1
      · exact ⟨0, by simp, hy.1, h1⟩
      rcases le_total (nf m t x) (-2 / (m + t)) with h2 | h2
      · exact ⟨3, by simp, h1, h2⟩
      rcases le_total (nf m t x) e with h3 | h3
      · exact ⟨2, by simp, h2, h3⟩
      · exact ⟨4, by simp, h3, hy.2⟩
    · have hx1 : x ∈ Icc (-2 / (m + t)) 1 := ⟨g2.trans hx.1, hx.2⟩
      have h1 : 2 / (m - t) ≤ nf m t x := g1 ▸ hmono.monotoneOn hemem hx1 hx.1
      have h3 : nf m t x ≤ e := he ▸ hmono.monotoneOn hx1 h1mem hx.2
      rcases le_total (nf m t x) (-2 / (m + t)) with h2 | h2
      · exact ⟨3, by simp, h1, h2⟩
      · exact ⟨2, by simp, h2, h3⟩
  · intro x hx
    rcases le_total x (2 / (m - t)) with h1 | h1
    · exact ⟨0, hx.1, h1⟩
    rcases le_total x (-2 / (m + t)) with h2 | h2
    · exact ⟨3, h1, h2⟩
    rcases le_total x e with h3 | h3
    · exact ⟨2, h2, h3⟩
    · exact ⟨4, h3, hx.2⟩

end Iso

namespace Iso

theorem G_pos {m t : ℝ} (hm : 0 < m) (ht : m + 2 ≤ t) : 0 < -(G m (-t)) * G m t / m ^ 6 := by
  obtain ⟨T, hT, rfl⟩ : ∃ T, 0 < T ∧ t = T + 2 := ⟨t - 2, by linarith, by ring⟩
  apply div_pos _ (by positivity)
  apply mul_pos
  · have : -(G m (-(T + 2))) = m ^ 4 * T + m ^ 3 * (T ^ 3 + 3 * T ^ 2 + 2 * T + 1) +
        m ^ 2 * (2 * T ^ 3 + 4 * T ^ 2 + 3 * T) + m * (2 * T ^ 3 + 3 * T ^ 2) + T ^ 3 := by
      unfold G; ring
    rw [this]; positivity
  · have : G m (T + 2) = m ^ 4 * (T + 4) + m ^ 3 * (T ^ 3 + 9 * T ^ 2 + 26 * T + 23) +
        m ^ 2 * (2 * T ^ 3 + 20 * T ^ 2 + 67 * T + 76) + m * (2 * T ^ 3 + 21 * T ^ 2 + 72 * T + 80) +
        (T + 4) ^ 3 := by
      unfold G; ring
    rw [this]; positivity

theorem exists_l : ∃ l : ℝ, 19 / 10 < l ∧ l < 2 ∧ l ^ 4 = l ^ 3 + l ^ 2 + l + 1 := by
  have hc : ContinuousOn (fun l : ℝ => l ^ 4 - l ^ 3 - l ^ 2 - l - 1) (Icc (19 / 10) 2) := by fun_prop
  have := intermediate_value_Ioo (by norm_num : (19 / 10 : ℝ) ≤ 2) hc
  obtain ⟨l, hl, h⟩ := this (show (0 : ℝ) ∈ Ioo _ _ by constructor <;> norm_num)
  exact ⟨l, hl.1, hl.2, by simp only at h; linarith⟩

/-- The key dichotomy: a bimodal parameter whose class lies on the separating set has small entropy. -/
theorem dichotomy {m t : ℝ} (h0 : 0 < m * t) (hp : PMP (nf m t))
    (hbig : (Real.log (9 / 5) : EReal) < Dynamics.coverEntropy (nf m t) (Icc (-1) 1)) :
    (S1 m t + S2 m t < 2 ∧ 0 < Psi (S1 m t) (S2 m t)) ∨
      (2 < S1 m t + S2 m t ∨ Psi (S1 m t) (S2 m t) < 0) := by
  by_contra hcon
  rw [not_or, not_or, not_and_or, not_lt, not_lt, not_lt, not_lt] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hm0 : m ≠ 0 := by rintro rfl; simp at h0
  have hP := Psi_F hm0 t
  have hline : S1 m t + S2 m t = 2 → Psi (S1 m t) (S2 m t) = -(S1 m t + 6) ^ 2 := by
    intro h
    have : S2 m t = 2 - S1 m t := by linarith
    rw [this]; unfold Psi; ring
  rcases pmp_par h0 hp with hpar | ⟨hm, ht⟩
  · have hG : G m t = 0 := by
      by_cases hl : S1 m t + S2 m t = 2
      · have h4 := hline hl
        have h5 : S1 m t + 6 = 0 := by
          have : (S1 m t + 6) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
          exact pow_eq_zero_iff (by norm_num) |>.1 this
        have h6 : S1 m t + 6 = (t - m - 2) * (-(m + t + 2)) / m := by
          unfold S1; field_simp; ring
        rw [h6, div_eq_zero_iff] at h5
        have ht : t = m + 2 := by
          rcases h5 with hz | hz
          · rcases mul_eq_zero.1 hz with hz | hz
            · linarith
            · linarith [hpar.hmt, hpar.ht]
          · exact absurd hz hm0
        subst ht
        have h7 : S1 m (m + 2) + S2 m (m + 2) - 2 = -(m ^ 3 + 6 * m ^ 2 + 8 * m + 8) / m := by
          unfold S1 S2; field_simp; ring
        have h8 : m ^ 3 + 6 * m ^ 2 + 8 * m + 8 = 0 := by
          have : -(m ^ 3 + 6 * m ^ 2 + 8 * m + 8) / m = 0 := by rw [← h7]; linarith
          rcases div_eq_zero_iff.1 this with h | h
          · linarith
          · exact absurd h hm0
        have : G m (m + 2) = (m ^ 3 + 6 * m ^ 2 + 8 * m + 8) ^ 2 := by unfold G; ring
        rw [this, h8]; ring
      · have hlt : S1 m t + S2 m t < 2 := lt_of_le_of_ne h2 hl
        have hz : Psi (S1 m t) (S2 m t) = 0 := by
          rcases h1 with h | h
          · linarith
          · linarith
        rw [hP, div_eq_zero_iff] at hz
        rcases hz with hz | hz
        · rcases mul_eq_zero.1 hz with hz | hz
          · exact (noH hpar (by linarith) hlt).elim
          · exact hz
        · exact absurd hz (pow_ne_zero 6 hm0)
    exact absurd hbig (not_lt.2 (entGamma hpar hG h2))
  · have hpos := G_pos hm ht
    rw [← hP] at hpos
    rcases h1 with h | h
    · have := hline (le_antisymm h2 h)
      nlinarith [sq_nonneg (S1 m t + 6)]
    · linarith

end Iso

open OMA.S_arxiv_1901_03458_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03458_c2.main := by
  obtain ⟨l, hl1, hl2, hl4⟩ := Iso.exists_l
  refine ⟨Real.log l, Real.log_pos (by linarith), Real.log_lt_log (by linarith) hl2, ?_⟩
  intro hpre
  have hPsi : Continuous fun σ : ℝ × ℝ => Iso.Psi σ.1 σ.2 := by unfold Iso.Psi; fun_prop
  have hS : Continuous fun σ : ℝ × ℝ => σ.1 + σ.2 := by fun_prop
  have hbig : ((Real.log (9 / 5) : ℝ) : EReal) < ((Real.log l : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.2 (Real.log_lt_log (by norm_num) (by linarith))
  obtain ⟨a, b, hab, hent, hs1, hs2⟩ := Iso.pointA l (by linarith) hl4
  obtain ⟨a', b', hab', hent', hs'⟩ := Iso.pointB l (by linarith) hl4
  have hA : ((Iso.S1 a b, Iso.S2 a b) : ℝ × ℝ) ∈ bimodalIsentrope (Real.log l) :=
    ⟨a, b, mul_pos_of_neg_of_neg hab.hm hab.ht, hab.pmp, rfl, hent⟩
  have hB : ((Iso.S1 a' b', Iso.S2 a' b') : ℝ × ℝ) ∈ bimodalIsentrope (Real.log l) :=
    ⟨a', b', mul_pos_of_neg_of_neg hab'.hm hab'.ht, hab'.pmp, rfl, hent'⟩
  obtain ⟨σ, -, ⟨h1, h2⟩, h3⟩ := hpre
    ({σ : ℝ × ℝ | σ.1 + σ.2 < 2} ∩ {σ | 0 < Iso.Psi σ.1 σ.2})
    ({σ : ℝ × ℝ | 2 < σ.1 + σ.2} ∪ {σ | Iso.Psi σ.1 σ.2 < 0})
    ((isOpen_lt hS continuous_const).inter (isOpen_lt continuous_const hPsi))
    ((isOpen_lt continuous_const hS).union (isOpen_lt hPsi continuous_const))
    (by
      rintro σ ⟨μ, t, h0, hp, rfl, he⟩
      have he' : Dynamics.coverEntropy (Iso.nf μ t) (Set.Icc (-1) 1) = ((Real.log l : ℝ) : EReal) := he
      exact Iso.dichotomy h0 hp (he'.symm ▸ hbig))
    ⟨_, hA, show Iso.S1 a b + Iso.S2 a b < 2 by linarith, show 0 < Iso.Psi (Iso.S1 a b) (Iso.S2 a b) by
      rw [hs1]
      have : Iso.Psi (-6) (Iso.S2 a b) = (8 - Iso.S2 a b) ^ 3 := by unfold Iso.Psi; ring
      rw [this]
      have : 0 < 8 - Iso.S2 a b := by linarith
      positivity⟩
    ⟨_, hB, Or.inl hs'⟩
  have h1' : σ.1 + σ.2 < 2 := h1
  have h2' : 0 < Iso.Psi σ.1 σ.2 := h2
  rcases h3 with h3 | h3
  · have h3' : 2 < σ.1 + σ.2 := h3
    linarith
  · have h3' : Iso.Psi σ.1 σ.2 < 0 := h3
    linarith
