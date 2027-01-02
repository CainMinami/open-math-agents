import OMAStatements.S_mo_471120

-- Reduction mo-471120.R2 of Are there isospectrally equivalent exotic spheres?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_471120_R2

open OMA.S_mo_471120 Bundle Manifold Filter Topology Finset
open scoped BigOperators ContDiff Manifold

/- The proposed dimension is seven. The number of unoriented exotic classes
   comes from the Kervaire-Milnor classification, used here only as a goal.
   See W. Ziller, Examples of Riemannian manifolds with non-negative sectional
   curvature, discussion of Theorem 2.10. -/
def H1 : Prop :=
  ∃ (X : Fin 14 → Type) (_ : ∀ i, TopologicalSpace (X i))
    (_ : ∀ i, ChartedSpace (Coordinates 7) (X i)) (_ : ∀ i, IsManifold (𝓡 7) ∞ (X i)),
    (∀ i, IsExoticSphere 7 (X i)) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (Diffeomorph (𝓡 7) (𝓡 7) (X i) (X j) ∞)

/-- Ordered heat weights and their stability under uniform metric comparison. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (Coordinates 7) X]
    [IsManifold (𝓡 7) ∞ X], IsExoticSphere 7 X →
  ∃ w : SmoothMetric 7 X → ℕ → ℝ,
    (∀ g, Antitone (w g) ∧ (∀ i, 0 < w g i) ∧ Tendsto (w g) atTop (𝓝 0) ∧
      ∀ t, eigenvalueMultiplicity g t = Cardinal.mk {i : ℕ // w g i = Real.exp (-t)}) ∧
    ∀ (g : ℕ → SmoothMetric 7 X) (g' : SmoothMetric 7 X),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ x : X, ∀ v : TangentSpace (𝓡 7) x,
        |(g m).inner x v v - g'.inner x v v| ≤ ε * g'.inner x v v) →
      ∀ i, Tendsto (fun m => w (g m) i) atTop (𝓝 (w g' i))

/-- Smooth compactness from bounds on increasing numbers of derivatives in charts. -/
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (Coordinates 7) X]
    [IsManifold (𝓡 7) ∞ X], IsExoticSphere 7 X →
  ∃ (A : Finset X) (K : X → Set (Coordinates 7)),
    (∀ x ∈ A, IsCompact (K x) ∧ K x ⊆ (chartAt (Coordinates 7) x).target) ∧
    ∀ (C : ℕ → ℝ) (g : ℕ → SmoothMetric 7 X),
      (∀ m, ∀ x ∈ A, ∀ z ∈ K x, 1 ≤ C 0 * (metricMatrix (g m) x z).det ∧
        ∀ k ≤ m, ∀ r s, ‖iteratedFDeriv ℝ k (fun y => metricMatrix (g m) x y r s) z‖ ≤ C k) →
      ∃ (u : ℕ → ℕ) (g' : SmoothMetric 7 X), StrictMono u ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ x : X, ∀ v : TangentSpace (𝓡 7) x,
          |(g (u m)).inner x v v - g'.inner x v v| ≤ ε * g'.inner x v v

/-- A finite prescription problem with bounds on the first m derivatives.
The pair and metrics can vary with m. For m+1 consecutive integer times, compare
the first N terms of the two heat traces. The sign of the one-sided test
alternates, and the tolerance uses only the two next terms. -/
def H4 : Prop :=
  ∀ (X : Fin 14 → Type) [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace (Coordinates 7) (X i)] [∀ i, IsManifold (𝓡 7) ∞ (X i)]
    (w : ∀ i, SmoothMetric 7 (X i) → ℕ → ℝ) (A : ∀ i, Finset (X i))
    (K : ∀ i, X i → Set (Coordinates 7)), (∀ i, IsExoticSphere 7 (X i)) →
    (∀ i, ∀ x ∈ A i, IsCompact (K i x) ∧ K i x ⊆ (chartAt (Coordinates 7) x).target) →
    (∀ i g, Antitone (w i g) ∧ (∀ j, 0 < w i g j) ∧ Tendsto (w i g) atTop (𝓝 0) ∧
      ∀ t, eigenvalueMultiplicity g t = Cardinal.mk {j : ℕ // w i g j = Real.exp (-t)}) →
    ∃ C : ℕ → ℝ, ∀ m : ℕ,
      let bounded := fun i (g : SmoothMetric 7 (X i)) =>
        ∀ x ∈ A i, ∀ z ∈ K i x, 1 ≤ C 0 * (metricMatrix g x z).det ∧
          ∀ k ≤ m, ∀ r s, ‖iteratedFDeriv ℝ k (fun y => metricMatrix g x y r s) z‖ ≤ C k
      ∃ (i j : Fin 14) (g : SmoothMetric 7 (X i)) (h : SmoothMetric 7 (X j)),
        i ≠ j ∧ bounded i g ∧ bounded j h ∧ ∃ N ≥ m, ∃ p ≥ N, ∀ l ≤ m, (-1:ℝ)^l *
          ((∑ k ∈ range N, w i g k ^ (p+l)) - ∑ k ∈ range N, w j h k ^ (p+l)) <
            N * (w i g N ^ (p+l) + w j h N ^ (p+l))

/-- Remove the summand with base r from F by forming r F(k) - F(k+1).
It inherits one fewer alternating estimate. For r > 1 we can propagate the
bounds backwards with a factor independent of p and of any root collisions. -/
lemma alt_bound {ι : Type} (S : Finset ι) (w c : ι → ℝ) (B δ : ℝ) (p : ℕ)
    (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ i ∈ S, 1 < w i ∧ 1 + w i ≤ (w i - 1) * B)
    (ha : ∀ j < S.card, (-1 : ℝ) ^ j * (∑ i ∈ S, c i * w i ^ (p+j)) ≤ δ) :
    ∀ k ≤ p, (∑ i ∈ S, c i * w i ^ k) ≤ B ^ S.card * δ := by
  classical
  induction S using Finset.induction_on generalizing c δ with
  | empty =>
    intro k _
    simpa using hd
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at ha ⊢
    obtain ⟨hr, hb⟩ := hw i (by simp)
    let f := fun k : ℕ => ∑ j ∈ insert i S, c j * w j ^ k
    let d := fun j => (w i - w j) * c j
    have recu (k : ℕ) : (∑ j ∈ S, d j * w j ^ k) = w i * f k - f (k+1) := by
      simp only [f, d, Finset.sum_insert hi, pow_succ, mul_add, Finset.mul_sum]
      rw [add_sub_add_comm, show w i * (c i * w i ^ k) - c i * (w i ^ k * w i) = 0 by ring,
        zero_add, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have step : ∀ j < S.card,
        (-1 : ℝ) ^ j * (∑ a ∈ S, d a * w a ^ (p+j)) ≤ (1 + w i) * δ := by
      intro j hj
      rw [recu]
      have h0 : (-1 : ℝ)^j * f (p+j) ≤ δ := ha j (by omega)
      have h1 : (-1 : ℝ)^(j+1) * f (p+(j+1)) ≤ δ := ha (j+1) (by omega)
      rw [pow_succ, ← Nat.add_assoc] at h1
      linarith [mul_le_mul_of_nonneg_left h0 (show 0 ≤ w i by linarith)]
    have hwi : 0 < w i := by linarith
    have hb' := ih d ((1+w i)*δ) (by positivity)
      (fun j hj => hw j (mem_insert_of_mem hj)) step
    intro k hk
    change f k ≤ _
    induction hk using Nat.decreasingInduction with
    | self =>
      have h0 : (-1 : ℝ)^0 * f (p+0) ≤ δ := ha 0 (by omega)
      simp only [pow_zero, one_mul, add_zero] at h0
      exact h0.trans (le_mul_of_one_le_left hd (one_le_pow₀ hB))
    | of_succ k hk ihk =>
      have ht := hb' k (by omega)
      rw [recu] at ht
      have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ B ^ S.card * δ by positivity)
      apply le_of_mul_le_mul_left _ (show 0 < w i by linarith)
      rw [pow_succ] at ihk ⊢
      linarith only [h, ht, ihk]

lemma tail_estimate (x : ℕ → ℝ) (a N p : ℕ) (d q : ℝ)
    (hp : N ≤ p) (ha : a ≤ N) (h0 : ∀ i, 0 ≤ x i) (hx : Antitone x)
    (hd : 0 < d) (hq : 0 ≤ q) (hq' : q ≤ 1) (haq : x a ≤ q * d) :
    |(∑ i ∈ range N, (x i / d) ^ p) - ∑ i ∈ range a, (x i / d) ^ p| ≤ N * q ^ N := by
  rw [← Finset.sum_range_add_sum_Ico (fun i => (x i / d) ^ p) ha, add_sub_cancel_left]
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (div_nonneg (h0 i) hd.le) p)]
  have hc : (Ico a N).card ≤ N := by
    exact (Finset.card_le_card (show Ico a N ⊆ range N from fun _ h =>
      mem_range.mpr (mem_Ico.mp h).2)).trans (by simp)
  have h := Finset.sum_le_card_nsmul (Ico a N) (fun i => (x i / d) ^ p) (q ^ N) (by
    intro i hi
    have hiq : x i / d ≤ q := (div_le_iff₀ hd).mpr ((hx (mem_Ico.mp hi).1).trans haq)
    exact (pow_le_pow_left₀ (div_nonneg (h0 i) hd.le) hiq p).trans
      (pow_le_pow_of_le_one hq hq' hp))
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

/-- Divide the weights by a cutoff d. The a and b high terms then have
bases at least s > 1, and the tails have bases at most q < 1. At time zero the
difference of the high sums counts the excess of terms with multiplicity. -/
lemma gap_bound (x y : ℕ → ℝ) (a b N p : ℕ) (d q s B : ℝ)
    (hp : N ≤ p) (ha : a ≤ N) (hb : b ≤ N)
    (hx : Antitone x) (hy : Antitone y) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hd : 0 < d) (hq : 0 ≤ q) (hq' : q ≤ 1) (hs : 1 < s)
    (hB : 1 ≤ B) (hsB : 1 + s ≤ (s - 1) * B)
    (hxl : x a ≤ q*d) (hyl : y b ≤ q*d)
    (hxh : ∀ i < a, s*d ≤ x i) (hyh : ∀ i < b, s*d ≤ y i)
    (halt : ∀ j < a+b, (-1:ℝ)^j *
      ((∑ i ∈ range N, x i ^ (p+j)) - ∑ i ∈ range N, y i ^ (p+j)) ≤
        N * (x N ^ (p+j) + y N ^ (p+j))) :
    (a : ℝ) - b ≤ B^(a+b) * (4 * (N * q^N)) := by
  let S := (range a).disjSum (range b)
  let w := Sum.elim (fun i => x i / d) (fun i => y i / d)
  let c : ℕ ⊕ ℕ → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hc : S.card = a+b := by simp [S]
  have hsum (t : ℕ) : (∑ i ∈ S, c i * w i ^ t) =
      (∑ i ∈ range a, (x i / d) ^ t) - ∑ i ∈ range b, (y i / d) ^ t := by
    simp [S, sum_disjSum, w, c, sub_eq_add_neg]
  have hw : ∀ i ∈ S, 1 < w i ∧ 1 + w i ≤ (w i - 1) * B := by
    intro i hi
    have hv : s ≤ w i := by
      rcases mem_disjSum.mp hi with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
      · exact (le_div_iff₀ hd).mpr (hxh k (mem_range.mp hk))
      · exact (le_div_iff₀ hd).mpr (hyh k (mem_range.mp hk))
    exact ⟨hs.trans_le hv, by nlinarith⟩
  have hstep : ∀ j < S.card,
      (-1:ℝ)^j * (∑ i ∈ S, c i * w i ^ (p+j)) ≤ 4 * (N * q^N) := by
    intro j hj
    rw [hsum]
    have hh := div_le_div_of_nonneg_right (halt j (by omega)) (pow_nonneg hd.le (p+j))
    rw [mul_div_assoc, sub_div, Finset.sum_div, Finset.sum_div, mul_div_assoc, add_div] at hh
    simp only [← div_pow] at hh
    have hnx : (x N / d) ^ (p+j) ≤ q ^ N :=
      (pow_le_pow_left₀ (div_nonneg (hx0 N) hd.le)
        ((div_le_iff₀ hd).mpr ((hx ha).trans hxl)) _).trans
          (pow_le_pow_of_le_one hq hq' (by omega))
    have hny : (y N / d) ^ (p+j) ≤ q ^ N :=
      (pow_le_pow_left₀ (div_nonneg (hy0 N) hd.le)
        ((div_le_iff₀ hd).mpr ((hy hb).trans hyl)) _).trans
          (pow_le_pow_of_le_one hq hq' (by omega))
    have herr := mul_le_mul_of_nonneg_left (add_le_add hnx hny) (Nat.cast_nonneg (α := ℝ) N)
    have ht (z : ℕ → ℝ) (l : ℕ) (hl : l ≤ N) (hz : Antitone z)
        (hz0 : ∀ i, 0 ≤ z i) (hzl : z l ≤ q*d) :
        |(-1:ℝ)^j * (∑ i ∈ range N, (z i / d) ^ (p+j)) -
         (-1:ℝ)^j * (∑ i ∈ range l, (z i / d) ^ (p+j))| ≤ N * q^N := by
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact tail_estimate z l N (p+j) d q (by omega) hl hz0 hz hd hq hq' hzl
    linarith only [hh, herr, (abs_le.mp (ht x a ha hx hx0 hxl)).1, (abs_le.mp (ht y b hb hy hy0 hyl)).2]
  have h := alt_bound S w c B (4 * (N * q^N)) p hB (by positivity) hw hstep 0 (Nat.zero_le _)
  rw [hc, hsum] at h
  simpa using h

lemma get_cut (x : ℕ → ℝ) (hx : Antitone x) (ht : Tendsto x atTop (𝓝 0))
    (t : ℝ) (ht0 : 0 < t) :
    ∃ a : ℕ, ∃ u : ℝ, t < u ∧ x a ≤ t ∧ ∀ i < a, u ≤ x i := by
  have he : ∃ i, x i ≤ t := (ht.eventually (ge_mem_nhds ht0)).exists
  let a := Nat.find he
  have h : x a ≤ t := Nat.find_spec he
  by_cases ha : a = 0
  · exact ⟨a, t+1, by linarith, h, fun i hi => by omega⟩
  have hi : a-1 < Nat.find he := by change a-1 < a; omega
  exact ⟨a, x (a-1), lt_of_not_ge (Nat.find_min he hi), h,
    fun i hii => hx (by omega)⟩

lemma cut_stable (x : ℕ → ℝ) (X : ℕ → ℕ → ℝ)
    (hc : ∀ k, Tendsto (fun m => X m k) atTop (𝓝 (x k))) (a : ℕ)
    (L U : ℝ) (hl : x a < L) (hu : ∀ i < a, U < x i) :
    ∀ᶠ m in atTop, X m a ≤ L ∧ ∀ i < a, U ≤ X m i := by
  have he : ∀ᶠ m in atTop, ∀ i ∈ range a, U ≤ X m i :=
    (Filter.eventually_all_finite (range a).finite_toSet).mpr (fun i hi =>
      (hc i).eventually (le_mem_nhds (hu i (mem_range.mp hi))))
  filter_upwards [(hc a).eventually (ge_mem_nhds hl), he] with m hm hh
  exact ⟨hm, fun i hi => hh i (mem_range.mpr hi)⟩

/-- A strict gap at index k would give more x terms above a cutoff just
above y k. The finite bound tends to zero for that fixed cutoff. -/
lemma ordered_le (x y : ℕ → ℝ) (X Y : ℕ → ℕ → ℝ)
    (hx : Antitone x) (hy : Antitone y) (hy0 : ∀ i, 0 < y i)
    (hxt : Tendsto x atTop (𝓝 0)) (hyt : Tendsto y atTop (𝓝 0))
    (hX : ∀ m, Antitone (X m)) (hY : ∀ m, Antitone (Y m))
    (hX0 : ∀ m i, 0 ≤ X m i) (hY0 : ∀ m i, 0 ≤ Y m i)
    (hxc : ∀ i, Tendsto (fun m => X m i) atTop (𝓝 (x i)))
    (hyc : ∀ i, Tendsto (fun m => Y m i) atTop (𝓝 (y i)))
    (hA : ∀ m : ℕ, ∃ N ≥ m, ∃ p ≥ N, ∀ j < m, (-1:ℝ)^j *
      ((∑ i ∈ range N, X m i ^ (p+j)) - ∑ i ∈ range N, Y m i ^ (p+j)) ≤
        N * (X m N ^ (p+j) + Y m N ^ (p+j))) :
    x ≤ y := by
  intro k
  by_contra! h
  obtain ⟨a,u,hu,hxa,hxu⟩ := get_cut x hx hxt (y k) (hy0 k)
  obtain ⟨b,v,hv,hyb,hyv⟩ := get_cut y hy hyt (y k) (hy0 k)
  have hka : k < a := by
    by_contra! hk
    exact h.not_ge ((hx hk).trans hxa)
  have hbk : b ≤ k := le_of_not_gt (fun hk => hv.not_ge (hyv k hk))
  obtain ⟨d,hkd,hdu⟩ := exists_between (lt_min hu hv)
  obtain ⟨L,hkL,hLd⟩ := exists_between hkd
  obtain ⟨U,hdU,hU⟩ := exists_between hdu
  have hd := (hy0 k).trans hkd
  let q := L/d
  let s := U/d
  have hq : 0 ≤ q := div_nonneg ((hy0 k).trans hkL).le hd.le
  have hq' : q < 1 := (div_lt_one hd).mpr hLd
  have hs : 1 < s := (one_lt_div hd).mpr hdU
  let B := (1+s)/(s-1)
  have hB : 1 ≤ B := (one_le_div (by linarith : 0 < s-1)).mpr (by linarith)
  have hsB : 1 + s ≤ (s - 1) * B := by
    rw [show (s - 1) * B = 1+s from mul_div_cancel₀ _ (by linarith : s-1 ≠ 0)]
  have hsm : ∀ᶠ N : ℕ in atTop, B^(a+b) * (4 * ((N:ℝ) * q^N)) < 1 := by
    have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hq hq').const_mul 4).const_mul (B^(a+b))
    simpa only [pow_one, mul_zero] using ht.eventually (gt_mem_nhds (by norm_num : B^(a+b) * (4 * (0:ℝ)) < 1))
  obtain ⟨n, hn⟩ := eventually_atTop.1 hsm
  have ha := cut_stable x X hxc a L U (hxa.trans_lt hkL)
    (fun i hi => (lt_min_iff.mp hU).1.trans_le (hxu i hi))
  have hb := cut_stable y Y hyc b L U (hyb.trans_lt hkL)
    (fun i hi => (lt_min_iff.mp hU).2.trans_le (hyv i hi))
  obtain ⟨m, ⟨⟨hxl,hxh⟩, ⟨hyl,hyh⟩⟩,hm⟩ :=
    ((ha.and hb).and (eventually_ge_atTop (n+a+b))).exists
  obtain ⟨N,hN,p,hp,halt⟩ := hA m
  have eq1 : q*d = L := div_mul_cancel₀ L hd.ne'
  have eq2 : s*d = U := div_mul_cancel₀ U hd.ne'
  have hh := gap_bound (X m) (Y m) a b N p d q s B hp (by omega) (by omega)
    (hX m) (hY m) (hX0 m) (hY0 m) hd hq hq'.le hs hB hsB
    (eq1.symm ▸ hxl) (eq1.symm ▸ hyl) (eq2.symm ▸ hxh) (eq2.symm ▸ hyh)
    (fun j hj => halt j (by omega))
  have h1 : (b:ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
  linarith only [hh,h1,hn N (by omega)]

/-- Shifting the time window one step lets us reverse the comparison. -/
lemma ordered_eq (x y : ℕ → ℝ) (X Y : ℕ → ℕ → ℝ)
    (hx : Antitone x) (hy : Antitone y) (hx0 : ∀ i, 0 < x i) (hy0 : ∀ i, 0 < y i)
    (hxt : Tendsto x atTop (𝓝 0)) (hyt : Tendsto y atTop (𝓝 0))
    (hX : ∀ m, Antitone (X m)) (hY : ∀ m, Antitone (Y m))
    (hX0 : ∀ m i, 0 ≤ X m i) (hY0 : ∀ m i, 0 ≤ Y m i)
    (hxc : ∀ i, Tendsto (fun m => X m i) atTop (𝓝 (x i)))
    (hyc : ∀ i, Tendsto (fun m => Y m i) atTop (𝓝 (y i)))
    (hA : ∀ m : ℕ, ∃ N ≥ m, ∃ p ≥ N, ∀ j ≤ m, (-1:ℝ)^j *
      ((∑ i ∈ range N, X m i ^ (p+j)) - ∑ i ∈ range N, Y m i ^ (p+j)) ≤
        N * (X m N ^ (p+j) + Y m N ^ (p+j))) :
    x = y := by
  apply le_antisymm
  · refine ordered_le x y X Y hx hy hy0 hxt hyt hX hY hX0 hY0 hxc hyc ?_
    intro m
    obtain ⟨N,hN,p,hp,ha⟩ := hA m
    exact ⟨N,hN,p,hp,fun j hj => ha j hj.le⟩
  · refine ordered_le y x Y X hy hx hx0 hyt hxt hY hX hY0 hX0 hyc hxc ?_
    intro m
    obtain ⟨N,hN,p,hp,ha⟩ := hA m
    refine ⟨N,hN,p+1,by omega,?_⟩
    intro j hj
    have h := ha (j+1) hj
    rw [pow_succ, show p+(j+1) = p+1+j by omega] at h
    linarith only [h]

/-- There are finitely many pairs and the finite tests are nested. -/
lemma fix_pair (P : Fin 14 → Fin 14 → ℕ → Prop)
    (down : ∀ i j a b, a ≤ b → P i j b → P i j a)
    (h : ∀ m, ∃ i j, i ≠ j ∧ P i j m) :
    ∃ i j, i ≠ j ∧ ∀ m, P i j m := by
  by_contra! hc
  have he : ∀ᶠ m : ℕ in atTop, ∀ i j, i ≠ j → ¬ P i j m := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => False.elim (hne hij)
    obtain ⟨a,ha⟩ := hc i j hij
    filter_upwards [eventually_ge_atTop a] with m hm _ hp
    exact ha (down i j a m hm hp)
  obtain ⟨m,hm⟩ := he.exists
  obtain ⟨i,j,hij,hp⟩ := h m
  exact hm i j hij hp

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_mo_471120.main := by
  classical
  intro h1 h2 h3 h4
  obtain ⟨X, top, charts, manifolds, exotic, distinct⟩ := h1
  choose w weights stable using fun i => h2 (X i) (exotic i)
  choose A K charts_ok compactness using fun i => h3 (X i) (exotic i)
  obtain ⟨C, tests⟩ := h4 X w A K exotic charts_ok weights
  let bounded := fun (i : Fin 14) (g : SmoothMetric 7 (X i)) (m : ℕ) =>
    ∀ x ∈ A i, ∀ z ∈ K i x, 1 ≤ C 0 * (metricMatrix g x z).det ∧
      ∀ k ≤ m, ∀ r s, ‖iteratedFDeriv ℝ k (fun y => metricMatrix g x y r s) z‖ ≤ C k
  have smaller (i : Fin 14) (g : SmoothMetric 7 (X i)) (a b : ℕ) (hab : a ≤ b)
      (h : bounded i g b) : bounded i g a := by
    intro x hx z hz
    obtain ⟨hd, hD⟩ := h x hx z hz
    exact ⟨hd, fun k hk => hD k (hk.trans hab)⟩
  let P := fun (i j : Fin 14) (m : ℕ) =>
    ∃ (g : SmoothMetric 7 (X i)) (h : SmoothMetric 7 (X j)),
      bounded i g m ∧ bounded j h m ∧ ∃ N ≥ m, ∃ p ≥ N, ∀ l ≤ m, (-1:ℝ)^l *
        ((∑ k ∈ range N, w i g k ^ (p+l)) - ∑ k ∈ range N, w j h k ^ (p+l)) <
            N * (w i g N ^ (p+l) + w j h N ^ (p+l))
  have down : ∀ i j a b, a ≤ b → P i j b → P i j a := by
    rintro i j a b hab ⟨g,h,hg,hh,N,hN,p,hp,ha⟩
    exact ⟨g,h,smaller i g a b hab hg,smaller j h a b hab hh,N,hab.trans hN,p,hp,
      fun l hl => ha l (hl.trans hab)⟩
  have alltests : ∀ m, ∃ i j, i ≠ j ∧ P i j m := by
    intro m
    obtain ⟨i,j,g,h,hij,ht⟩ := tests m
    exact ⟨i,j,hij,g,h,ht⟩
  obtain ⟨i,j,hij,ht⟩ := fix_pair P down alltests
  dsimp only [P] at ht
  choose g h hg hh rest using ht
  obtain ⟨u,g',hu,hg'⟩ := compactness i C g hg
  obtain ⟨v,h',hv,hh'⟩ := compactness j C (h ∘ u)
    (fun m => smaller j (h (u m)) m (u m) (hu.id_le m) (hh (u m)))
  let r := u ∘ v
  have hr : StrictMono r := hu.comp hv
  have hxc : ∀ k, Tendsto (fun m => w i (g (r m)) k) atTop (𝓝 (w i g' k)) :=
    fun k => (stable i (g ∘ u) g' hg' k).comp hv.tendsto_atTop
  have hyc : ∀ k, Tendsto (fun m => w j (h (r m)) k) atTop (𝓝 (w j h' k)) :=
    stable j ((h ∘ u) ∘ v) h' hh'
  obtain ⟨hx,hx0,hxt,hxmul⟩ := weights i g'
  obtain ⟨hy,hy0,hyt,hymul⟩ := weights j h'
  have heq : w i g' = w j h' := by
    refine ordered_eq _ _ (fun m => w i (g (r m))) (fun m => w j (h (r m)))
      hx hy hx0 hy0 hxt hyt (fun m => (weights i _).1) (fun m => (weights j _).1)
      (fun m k => ((weights i _).2.1 k).le) (fun m k => ((weights j _).2.1 k).le)
      hxc hyc ?_
    intro m
    obtain ⟨N,hN,p,hp,ha⟩ := rest (r m)
    have hm : m ≤ r m := hr.id_le m
    exact ⟨N,hm.trans hN,p,hp,fun l hl => (ha l (hl.trans hm)).le⟩
  refine ⟨7,X i,X j,top i,top j,charts i,charts j,manifolds i,manifolds j,
    g',h',exotic i,exotic j,distinct i j hij,?_⟩
  intro t
  rw [hxmul, hymul, heq]

end OMA.R_mo_471120_R2
