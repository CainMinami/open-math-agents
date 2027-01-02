import OMAStatements.S_mse_1795112_c2

open Filter OMA.S_mse_1795112_c2
open scoped Topology

namespace TaggedIntervals

variable {ι : Type} {f : ℝ → ℝ} {l r I B δ : ℝ} {a b t : ι → ℝ}

private lemma length_le (hlr : l ≤ r) (h : Separated l r a b t) (s : Finset ι) :
    ∑ i ∈ s, (b i - a i) ≤ r - l := by
  classical
  suffices ∀ x : ℝ, x ≤ r → (∀ i ∈ s, x ≤ a i) →
      ∑ i ∈ s, (b i - a i) ≤ r - x from this l hlr (fun i _ => (h.1 i).1)
  induction s using Finset.induction_on_min_value a with
  | empty => intro x hx _; simpa using sub_nonneg.mpr hx
  | insert i s hi hm ih =>
    intro x _ hx
    have ht : ∀ j ∈ s, b i ≤ a j := by
      intro j hj
      exact (h.2 (show i ≠ j from fun e => hi (e ▸ hj))).resolve_right
        (not_le.mpr ((hm j hj).trans_lt (h.1 j).2.1))
    rw [Finset.sum_insert hi]
    linarith [ih (b i) (h.1 i).2.2.1 ht, hx i (Finset.mem_insert_self i s)]

private lemma ordered_sep [LinearOrder ι]
    (hab : ∀ i, a i < b i) (ha : ∀ i, IsLUB (insert l (b '' Set.Iio i)) (a i))
    (hr : IsLUB (insert l (Set.range b)) r) (ht : ∀ i, t i ∈ Set.Icc (a i) (b i)) :
    Separated l r a b t := by
  refine ⟨fun i => ⟨(ha i).1 (Set.mem_insert l _), hab i,
    hr.1 (Set.mem_insert_of_mem _ (Set.mem_range_self i)), ht i⟩, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl ((ha j).1 (Set.mem_insert_of_mem _ ⟨i, h, rfl⟩))
  · exact Or.inr ((ha i).1 (Set.mem_insert_of_mem _ ⟨j, h, rfl⟩))

/- 用绝对收敛控制任意初段，取极限时逐项收敛。 -/
private lemma ordered_of_sum [LinearOrder ι] {g : ι → ℝ} {s : ℝ} (hs : HasSum g s) :
    OrderedSum g s := by
  let F := fun i j => if j ≤ i then g j else 0
  let p := fun i => ∑' j, F i j
  have hg : Summable (fun j => |g j|) := summable_abs_iff.mpr hs.summable
  have hbound (i j : ι) : ‖F i j‖ ≤ |g j| := by
    dsimp [F]
    split <;> simp
  refine ⟨p, ?_, ?_⟩
  · rw [← hs.tsum_eq]
    apply tendsto_tsum_of_dominated_convergence (f := F) hg _ (Eventually.of_forall hbound)
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with i hi
    exact (if_pos hi).symm
  intro i
  let G := fun j => if j < i then g j else 0
  have hG : Summable G := by
    apply summable_abs_iff.mp
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _ hg
    intro j
    dsimp [G]
    split <;> simp
  have hpi : p i = (∑' j, G j) + g i := by
    have e : F i = fun j => G j + (if j = i then g i else 0) := by
      funext j
      rcases lt_trichotomy j i with hj | rfl | hj
      · simp [F, G, hj, hj.le, hj.ne]
      · simp [F, G]
      · simp [F, G, hj.not_ge, hj.not_gt, hj.ne']
    unfold p
    rw [e]
    exact (hG.hasSum.add (hasSum_ite_eq i (g i))).tsum_eq
  constructor
  · intro hn
    have hz : G = fun _ => 0 := by
      funext j
      exact if_neg (fun h => hn ⟨j, h⟩)
    simp [hpi, hz]
  · intro _
    rw [hpi, add_sub_cancel_right]
    apply tendsto_tsum_of_dominated_convergence (f := fun j : Set.Iio i => F j)
      hg _ (Eventually.of_forall fun j => hbound j)
    intro k
    apply tendsto_const_nhds.congr'
    by_cases hk : k < i
    · filter_upwards [eventually_ge_atTop (⟨k, hk⟩ : Set.Iio i)] with j hj
      exact (if_pos hk).trans (if_pos (show k ≤ (j : ι) from hj)).symm
    · filter_upwards with j
      exact (if_neg hk).trans (if_neg (show ¬ k ≤ (j : ι) from
        fun h => hk (h.trans_lt j.property))).symm

private lemma ordered_iff [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    {g : ι → ℝ} (hg : Summable g) (s : ℝ) : OrderedSum g s ↔ HasSum g s := by
  refine ⟨?_, ordered_of_sum⟩
  rintro ⟨p, hp, hp'⟩
  obtain ⟨q, hq, hq'⟩ := ordered_of_sum hg.hasSum
  have he : p = q := by
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases h : (Set.Iio i).Nonempty
      · let _ : Nonempty (Set.Iio i) := h.to_subtype
        have e : (fun j : Set.Iio i => p j) = fun j : Set.Iio i => q j :=
          funext fun j => ih j j.property
        have ht := (hp' i).2 h
        rw [e] at ht
        exact sub_left_inj.mp (tendsto_nhds_unique ht ((hq' i).2 h))
      · exact ((hp' i).1 h).trans ((hq' i).1 h).symm
  subst q
  rw [tendsto_nhds_unique hp hq]
  exact hg.hasSum

/- 对任一初段，若其所有有限子和不超过 u，则该初段的长度也不超过 u。 -/
private lemma ordered_length (hlr : l < r) [LinearOrder ι] [WellFoundedLT ι]
    (hab : ∀ i, a i < b i) (ha : ∀ i, IsLUB (insert l (b '' Set.Iio i)) (a i))
    (hr : IsLUB (insert l (Set.range b)) r) :
    HasSum (fun i => b i - a i) (r - l) := by
  have hsep := ordered_sep (t := a) hab ha hr (fun i => ⟨le_rfl, (hab i).le⟩)
  apply hasSum_of_isLUB_of_nonneg _ (fun i => sub_nonneg.mpr (hab i).le)
  constructor
  · rintro _ ⟨s, rfl⟩
    exact length_le hlr.le hsep s
  intro u hu
  have bound (i : ι) : ∀ v : ℝ, (∀ s : Finset ι, (∀ j ∈ s, j ≤ i) →
      ∑ j ∈ s, (b j - a j) ≤ v) → b i ≤ l + v := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro v hv
      have prev (s : Finset ι) (hs : ∀ j ∈ s, j < i) :
          ∑ j ∈ s, (b j - a j) ≤ v - (b i - a i) := by
        have hn : i ∉ s := fun h => (lt_irrefl i) (hs i h)
        have hh := hv (insert i s) (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact (hs j hj).le)
        rw [Finset.sum_insert hn] at hh
        linarith
      have hi : a i ≤ l + (v - (b i - a i)) := by
        apply (ha i).2
        rintro _ (rfl | ⟨j, hj, rfl⟩)
        · have he := prev ∅ (by simp)
          rw [Finset.sum_empty] at he
          linarith
        · exact ih j hj _ (fun s hs => prev s (fun k hk => (hs k hk).trans_lt hj))
      linarith
  have hle : r ≤ l + u := by
    apply hr.2
    rintro _ (rfl | ⟨i, rfl⟩)
    · have he : ∑ j ∈ (∅ : Finset ι), (b j - a j) ≤ u := hu ⟨∅, rfl⟩
      rw [Finset.sum_empty] at he
      linarith
    · exact bound i u (fun s _ => hu ⟨s, rfl⟩)
  linarith

private lemma absolute (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    (h : Separated l r a b t) (hl : HasSum (fun i => b i - a i) (r - l)) :
    Summable (fun i => |f (t i) * (b i - a i)|) := by
  apply Summable.of_nonneg_of_le (fun i => abs_nonneg _) _ (hl.mul_left B).summable
  intro i
  obtain ⟨hl', hp, hr', ht, ht'⟩ := h.1 i
  rw [abs_mul, abs_of_pos (sub_pos.mpr hp)]
  exact mul_le_mul_of_nonneg_right (hf _ ⟨hl'.trans ht, ht'.trans hr'⟩) (sub_nonneg.mpr hp.le)

/- 用网格小于 δ 的有限个区间补齐空隙 [x,y]。 -/
private lemma fill (hd : 0 < δ) (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    {x y s : ℝ} (hl : l ≤ x) (hxy : x ≤ y) (hr : y ≤ r) (tail : FiniteSum f δ y r s) :
    ∃ w, FiniteSum f δ x r (w + s) ∧ |w| ≤ B * (y - x) := by
  have hp := half_pos hd
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (δ / 2))
  have hlen := (div_lt_iff₀ hp).mp hn
  clear hn
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero, zero_mul] at hlen; linarith
  | succ n ih =>
    rcases hxy.eq_or_lt with rfl | hlt
    · exact ⟨0, by simpa using tail, by simp⟩
    have hfx := hf x ⟨hl, hxy.trans hr⟩
    by_cases h : y - x < δ
    · refine ⟨f x * (y - x), .cons hlt h ⟨le_rfl, hxy⟩ tail, ?_⟩
      rw [abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hfx (sub_nonneg.mpr hxy)
    have hx : x + δ / 2 ≤ y := by linarith
    rw [Nat.cast_succ] at hlen
    obtain ⟨w, hw, hw'⟩ := ih (x := x + δ / 2) (by linarith) hx (by linarith)
    refine ⟨f x * (x + δ / 2 - x) + w, ?_, ?_⟩
    · rw [add_assoc]
      exact .cons (by linarith) (by linarith) ⟨le_rfl, by linarith⟩ hw
    · apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos (show 0 < x + δ / 2 - x by linarith)]
      linarith [mul_le_mul_of_nonneg_right hfx hp.le]

private lemma complete (hd : 0 < δ) (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    (h : Separated l r a b t) (hm : ∀ i, b i - a i < δ) (s : Finset ι)
    (x : ℝ) (hx : l ≤ x) (hr : x ≤ r) (hs : ∀ i ∈ s, x ≤ a i) :
    ∃ v, FiniteSum f δ x r v ∧
      |v - ∑ i ∈ s, f (t i) * (b i - a i)| ≤ B * (r - x - ∑ i ∈ s, (b i - a i)) := by
  classical
  induction s using Finset.induction_on_min_value a generalizing x with
  | empty =>
    obtain ⟨w, hw, hw'⟩ := fill hd hf hx hr le_rfl (.nil r)
    exact ⟨w, by simpa using hw, by simpa using hw'⟩
  | insert i s hi hmin ih =>
    obtain ⟨hl', hp, hr', ht⟩ := h.1 i
    have ht' : ∀ j ∈ s, b i ≤ a j := by
      intro j hj
      exact (h.2 (show i ≠ j from fun e => hi (e ▸ hj))).resolve_right
        (not_le.mpr ((hmin j hj).trans_lt (h.1 j).2.1))
    obtain ⟨v, hv, hv'⟩ := ih (b i) (hl'.trans hp.le) hr' ht'
    obtain ⟨w, hw, hw'⟩ := fill hd hf hx (hs i (Finset.mem_insert_self i s))
      (hp.le.trans hr') (.cons hp (hm i) ht hv)
    refine ⟨_, hw, ?_⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi, abs_le]
    constructor <;> linarith [(abs_le.mp hw').1, (abs_le.mp hw').2,
      (abs_le.mp hv').1, (abs_le.mp hv').2]

private lemma approx (hlr : l < r) (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    (h : Separated l r a b t) (hl : HasSum (fun i => b i - a i) (r - l))
    (hd : 0 < δ) (hm : ∀ i, b i - a i < δ) {ε : ℝ} (he : 0 < ε) :
    ∃ s, FiniteSum f δ l r s ∧ |s - (∑' i, f (t i) * (b i - a i))| < ε := by
  let g := fun i => f (t i) * (b i - a i)
  have hg : Summable g := summable_abs_iff.mp (absolute hf h hl)
  have h₁ : Tendsto (fun s : Finset ι => B * (r - l - ∑ i ∈ s, (b i - a i)))
      atTop (𝓝 0) := by
    simpa using (((show Tendsto (fun s : Finset ι => ∑ i ∈ s, (b i - a i))
      atTop (𝓝 (r - l)) from hl).const_sub (r - l)).const_mul B)
  have h₂ : Tendsto (fun s : Finset ι => ∑ i ∈ s, g i) atTop (𝓝 (∑' i, g i)) := hg.hasSum
  obtain ⟨s, hs, hs'⟩ := ((h₁.eventually (gt_mem_nhds (half_pos he))).and
    (Metric.tendsto_nhds.mp h₂ _ (half_pos he))).exists
  rw [Real.dist_eq] at hs'
  obtain ⟨v, hv, hv'⟩ := complete hd hf h hm s l le_rfl hlr.le (fun i _ => (h.1 i).1)
  refine ⟨v, hv, ?_⟩
  change |v - ∑' i, g i| < ε
  apply lt_of_le_of_lt (abs_sub_le v (∑ i ∈ s, g i) _)
  exact (add_lt_add (hv'.trans_lt hs) hs').trans_eq (add_halves ε)

private lemma toInfinite (hlr : l < r) (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    (hI : RiemannValue f l r I) : InfiniteValue f l r I := by
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := hI _ (half_pos he)
  refine ⟨δ, hd, ?_⟩
  intro ι _ a b t h hl hm
  have hg := summable_abs_iff.mp (absolute hf h hl)
  refine ⟨_, hg.hasSum, ?_⟩
  obtain ⟨s, hs, hs'⟩ := approx hlr hf h hl hd hm (half_pos he)
  apply (abs_sub_le _ s I).trans
  rw [abs_sub_comm _ s]
  exact (add_le_add hs'.le (hδ s hs)).trans_eq (add_halves ε)

private lemma fromSequence {p u : ℕ → ℝ} (h : SequencePartition l r p u) :
    Separated l r p (fun i => p (i + 1)) u ∧
      HasSum (fun i => p (i + 1) - p i) (r - l) := by
  obtain ⟨h0, hp, hlim, hu⟩ := h
  constructor
  · constructor
    · intro i
      exact ⟨h0 ▸ hp.monotone (Nat.zero_le i), hp (Nat.lt_succ_self i),
        ge_of_tendsto hlim (eventually_atTop.2 ⟨i + 1, fun j hj => hp.monotone hj⟩), hu i⟩
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl (hp.monotone h)
      · exact Or.inr (hp.monotone h)
  · apply (hasSum_iff_tendsto_nat_of_nonneg
      (fun i => sub_nonneg.mpr (hp (Nat.lt_succ_self i)).le) _).mpr
    simp only [Finset.sum_range_sub, h0]
    exact hlim.sub_const l

/- 取公比接近 1 的几何级数，首段长度不超过 δ/2。 -/
private lemma fineSequence (hlr : l < r) (hd : 0 < δ) :
    ∃ p u, SequencePartition l r p u ∧ ∀ i, p (i + 1) - p i < δ := by
  let d := min ((r - l) / 2) (δ / 2)
  have hd' : 0 < d := lt_min (half_pos (sub_pos.mpr hlr)) (half_pos hd)
  have hdl : d < r - l := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hlr))
  have hdd : d < δ := (min_le_right _ _).trans_lt (half_lt_self hd)
  let q := 1 - d / (r - l)
  have hq : 0 < q := sub_pos.mpr ((div_lt_one (sub_pos.mpr hlr)).mpr hdl)
  have hq' : q < 1 := sub_lt_self _ (div_pos hd' (sub_pos.mpr hlr))
  let p := fun i : ℕ => r - (r - l) * q ^ i
  have width (i : ℕ) : p (i + 1) - p i = d * q ^ i := by
    have hmul : (r - l) * q = r - l - d := by
      dsimp [q]
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (sub_pos.mpr hlr).ne']
    dsimp [p]
    rw [pow_succ, mul_comm (q ^ i) q, ← mul_assoc, hmul]
    ring
  have hstep (i : ℕ) : p i < p (i + 1) :=
    sub_pos.mp ((width i).symm ▸ mul_pos hd' (pow_pos hq i) : 0 < p (i + 1) - p i)
  refine ⟨p, p, ⟨by simp [p], strictMono_nat_of_lt_succ hstep, ?_,
    fun i => ⟨le_rfl, (hstep i).le⟩⟩, ?_⟩
  · simpa [p] using (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul
      (r - l)).const_sub r)
  · intro i
    rw [width]
    exact (mul_le_of_le_one_right hd'.le (pow_le_one₀ hq.le hq'.le)).trans_lt hdd

private lemma span {s : ℝ} (h : FiniteSum f δ l r s) :
    (l = r ∧ s = 0) ∨ l < r := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons h _ _ _ ih =>
    exact Or.inr (h.trans_le (ih.elim (fun e => e.1.le) le_of_lt))

private lemma smallTotal (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    {p u : ℕ → ℝ} (hp : SequencePartition l r p u) :
    ∃ v, HasSum (fun i => f (u i) * (p (i + 1) - p i)) v ∧ |v| ≤ B * (r - l) := by
  obtain ⟨h, hl⟩ := fromSequence hp
  have hg := (summable_abs_iff.mp (absolute hf h hl)).hasSum
  refine ⟨_, hg, ?_⟩
  apply le_of_tendsto_of_tendsto hg.tendsto_sum_nat.abs (hl.mul_left B).tendsto_sum_nat
  filter_upwards with n
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.1 i
  rw [abs_mul, abs_of_pos (sub_pos.mpr h₂)]
  exact mul_le_mul_of_nonneg_right (hf _ ⟨h₁.trans h₄, h₅.trans h₃⟩) (sub_nonneg.mpr h₂.le)

private def prepend (x : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | i + 1 => p i

private lemma addFirst {x y z v : ℝ} {p u : ℕ → ℝ}
    (hxy : x < y) (hd : y - x < δ) (hz : z ∈ Set.Icc x y)
    (hp : SequencePartition y r p u) (hm : ∀ i, p (i + 1) - p i < δ)
    (hv : HasSum (fun i => f (u i) * (p (i + 1) - p i)) v) :
    SequencePartition x r (prepend x p) (prepend z u) ∧
    (∀ i, prepend x p (i + 1) - prepend x p i < δ) ∧
    HasSum (fun i => f (prepend z u i) * (prepend x p (i + 1) - prepend x p i))
      (f z * (y - x) + v) := by
  obtain ⟨h0, hs, ht, hu⟩ := hp
  subst y
  refine ⟨⟨rfl, strictMono_nat_of_lt_succ ?_, (tendsto_add_atTop_iff_nat 1).mp ht, ?_⟩, ?_, ?_⟩
  · rintro (_ | i)
    · exact hxy
    · exact hs (Nat.lt_succ_self i)
  · rintro (_ | i)
    · exact hz
    · exact hu i
  · rintro (_ | i)
    · exact hd
    · exact hm i
  · rw [add_comm]
    simpa only [Finset.sum_range_one, prepend] using
      (hasSum_nat_add_iff (f := fun i => f (prepend z u i) *
        (prepend x p (i + 1) - prepend x p i)) (g := v) 1).mp hv

/- 保留前面每段及其标签，仅将末段换成严格递增的无限分割。 -/
private lemma extend (hd : 0 < δ) (hB : 0 ≤ B) {s : ℝ} (hs : FiniteSum f δ l r s)
    (hlr : l < r) (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B) :
    ∃ p u v, SequencePartition l r p u ∧ (∀ i, p (i + 1) - p i < δ) ∧
      HasSum (fun i => f (u i) * (p (i + 1) - p i)) v ∧ |s - v| ≤ 2 * B * δ := by
  induction hs with
  | nil => exact (lt_irrefl _ hlr).elim
  | @cons x y r z s hxy hw hz tail ih =>
    rcases span tail with ⟨rfl, rfl⟩ | htail
    · obtain ⟨p, u, hp, hm⟩ := fineSequence hxy hd
      obtain ⟨v, hv, hv'⟩ := smallTotal hf hp
      refine ⟨p, u, v, hp, hm, hv, ?_⟩
      rw [add_zero]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_pos (sub_pos.mpr hxy)]
      linarith [mul_le_mul_of_nonneg_right (hf z hz) (sub_nonneg.mpr hxy.le),
        mul_le_mul_of_nonneg_left hw.le hB]
    · obtain ⟨p, u, v, hp, hm, hv, he⟩ := ih htail
        (fun w h => hf w ⟨hxy.le.trans h.1, h.2⟩)
      obtain ⟨hp', hm', hv'⟩ := addFirst hxy hw hz hp hm hv
      exact ⟨_, _, _, hp', hm', hv', by simpa only [add_sub_add_left_eq_sub] using he⟩

private lemma toFinite (hlr : l < r) (hB : 0 ≤ B)
    (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B) (hI : SequenceValue f l r I) :
    RiemannValue f l r I := by
  intro ε he
  obtain ⟨d, hd, hd'⟩ := hI _ (half_pos he)
  let δ := min d (ε / 2 / (2 * B + 1))
  have hp : 0 < 2 * B + 1 := by linarith
  have hδ : 0 < δ := lt_min hd (div_pos (half_pos he) hp)
  have herr : 2 * B * δ ≤ ε / 2 := by
    have hh : δ ≤ ε / 2 / (2 * B + 1) := min_le_right _ _
    linarith [(le_div_iff₀ hp).mp hh]
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  obtain ⟨p, u, v, h, hm, hv, he'⟩ := extend hδ hB hs hlr hf
  obtain ⟨w, hw, hw'⟩ := hd' p u h (fun i => (hm i).trans_le (min_le_left _ _))
  have hvw := tendsto_nhds_unique hv.tendsto_sum_nat hw
  subst w
  exact (abs_sub_le s v I).trans ((add_le_add (he'.trans herr) hw').trans_eq (add_halves ε))

private lemma toOrdered (hlr : l < r) (hI : InfiniteValue f l r I) :
    OrderedValue f l r I := by
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := hI ε he
  refine ⟨δ, hd, ?_⟩
  intro ι _ _ _ a b t hab ha hr ht hm
  obtain ⟨s, hs, hs'⟩ := hδ ι a b t (ordered_sep hab ha hr ht)
    (ordered_length hlr hab ha hr) hm
  exact ⟨s, ordered_of_sum hs, hs'⟩

private lemma toSequence (hlr : l < r) (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    (hI : OrderedValue f l r I) : SequenceValue f l r I := by
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := hI ε he
  refine ⟨δ, hd, ?_⟩
  intro p u h hm
  obtain ⟨hs, hl⟩ := fromSequence h
  obtain ⟨h0, hp, hlim, hu⟩ := h
  have ha (i : ℕ) : IsLUB (insert l ((fun j => p (j + 1)) '' Set.Iio i)) (p i) := by
    constructor
    · rintro _ (rfl | ⟨j, hj, rfl⟩)
      · exact (hs.1 i).1
      · exact hp.monotone (show j + 1 ≤ i from hj)
    · intro v hv
      cases i with
      | zero => rw [h0]; exact hv (Set.mem_insert l _)
      | succ i => exact hv (Set.mem_insert_of_mem _ ⟨i, Nat.lt_succ_self i, rfl⟩)
  have hr : IsLUB (insert l (Set.range fun j => p (j + 1))) r := by
    constructor
    · rintro _ (rfl | ⟨j, rfl⟩)
      · exact hlr.le
      · exact (hs.1 j).2.2.1
    · intro v hv
      apply le_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr hlim)
      exact Eventually.of_forall fun j => hv (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  obtain ⟨s, hg, he'⟩ := hδ ℕ p (fun j => p (j + 1)) u
    (fun j => hp (Nat.lt_succ_self j)) ha hr hu hm
  have hsum := (ordered_iff (summable_abs_iff.mp (absolute hf hs hl)) s).mp hg
  exact ⟨s, hsum.tendsto_sum_nat, he'⟩

end TaggedIntervals

open TaggedIntervals

theorem OMA.solution : type_of% @OMA.S_mse_1795112_c2.main := by
  intro f l r I B hlr hB hf
  refine ⟨fun _ hd => fineSequence hlr hd, ?_, ?_, ?_⟩
  · intro ι _ _ _ a b hab ha hr
    have hl := ordered_length hlr hab ha hr
    refine ⟨hl, ?_⟩
    intro t ht s
    exact ordered_iff (summable_abs_iff.mp (absolute hf (ordered_sep hab ha hr ht) hl)) s
  · intro ι a b t h hl
    exact ⟨absolute hf h hl, fun _ hd hm _ he => approx hlr hf h hl hd hm he⟩
  · have h₁ : RiemannValue f l r I → InfiniteValue f l r I := toInfinite hlr hf
    have h₂ : InfiniteValue f l r I → OrderedValue f l r I := toOrdered hlr
    have h₃ : OrderedValue f l r I → SequenceValue f l r I := toSequence hlr hf
    have h₄ : SequenceValue f l r I → RiemannValue f l r I := toFinite hlr hB hf
    exact ⟨⟨fun h => h₃ (h₂ (h₁ h)), h₄⟩, ⟨fun h => h₂ (h₁ h), fun h => h₄ (h₃ h)⟩,
      ⟨h₁, fun h => h₄ (h₃ (h₂ h))⟩⟩
