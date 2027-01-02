import OMAStatements.S_oeis_a049828_c2

open OMA.S_oeis_a049828_c2 Filter Topology Set Metric

namespace EuclidBlocks

private lemma bounds {z : ℝ × ℝ} (hz : z ∈ K) :
    0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 ∧ z.2 ≤ 2 * z.1 := by
  let S : Set (ℝ × ℝ) :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.2 ≤ 2 * p.1}
  have hc : IsClosed S := by
    unfold S
    simp only [Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
  suffices {p | Orbit p} ⊆ S from closure_minimal this hc hz
  intro p hp
  change Orbit p at hp
  induction hp with
  | origin => norm_num [S]
  | @left z _ ih =>
    obtain ⟨hx, _, hy, h1, h2⟩ := ih
    have hd : 0 < 1 + z.1 := by linarith
    simp only [S, Set.mem_ofPred_eq, L]
    refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
    all_goals (field_simp; linarith)
  | @right z _ ih =>
    obtain ⟨hx, hx', hy, h1, _⟩ := ih
    have hd : 0 < 1 + z.1 := by linarith
    simp only [S, Set.mem_ofPred_eq, R]
    refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
    all_goals (field_simp; linarith)

private lemma compactK : IsCompact K := by
  apply (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset
    isClosed_closure
  intro z hz
  obtain ⟨a, b, c, d, _⟩ := bounds hz
  exact ⟨⟨a, c⟩, ⟨b, d⟩⟩

private lemma contL {z : ℝ × ℝ} (hz : z ∈ K) : ContinuousAt L z := by
  have : 1 + z.1 ≠ 0 := by linarith [(bounds hz).1]
  unfold L
  fun_prop (disch := assumption)

private lemma contR {z : ℝ × ℝ} (hz : z ∈ K) : ContinuousAt R z := by
  have : 1 + z.1 ≠ 0 := by linarith [(bounds hz).1]
  unfold R
  fun_prop (disch := assumption)

private lemma splitK : K = L '' K ∪ R '' K := by
  have hl : ContinuousOn L K := fun _ h => (contL h).continuousWithinAt
  have hr : ContinuousOn R K := fun _ h => (contR h).continuousWithinAt
  apply Subset.antisymm
  · refine closure_minimal ?_ ((compactK.image_of_continuousOn hl).isClosed.union
      (compactK.image_of_continuousOn hr).isClosed)
    intro z hz
    change Orbit z at hz
    cases hz with
    | origin => exact Or.inl ⟨_, subset_closure Orbit.origin, by simp [L]⟩
    | left h => exact Or.inl ⟨_, subset_closure h, rfl⟩
    | right h => exact Or.inr ⟨_, subset_closure h, rfl⟩
  · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact (contL hz).continuousWithinAt.mem_closure (s := {p | Orbit p}) hz (fun _ h => Orbit.left h)
    · exact (contR hz).continuousWithinAt.mem_closure (s := {p | Orbit p}) hz (fun _ h => Orbit.right h)

private lemma ranges {z : ℝ × ℝ} (hz : z ∈ K) :
    (L z).1 ≤ 1 / 2 ∧ 1 / 2 ≤ (R z).1 := by
  obtain ⟨h, h', _⟩ := bounds hz
  have hd : 0 < 1 + z.1 := by linarith
  simp only [L, R]
  constructor <;> field_simp <;> linarith

private lemma endFiber (y : ℝ) : (1, y) ∈ K ↔ y = 0 := by
  constructor
  · intro h
    rw [splitK] at h
    rcases h with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · have := (ranges hz).1
      rw [e] at this
      norm_num at this
    · obtain ⟨hx, _, hy, _, hxy⟩ := bounds hz
      have hd : 0 < 1 + z.1 := by linarith
      simp only [R, Prod.mk.injEq] at e
      have ex : z.1 = 0 := by linarith [(div_eq_iff hd.ne').mp e.1]
      have ey : z.2 = 0 := by linarith
      simpa [ex, ey] using e.2.symm
  · rintro rfl
    have h : R (0, 0) ∈ K := subset_closure (Orbit.right Orbit.origin)
    simpa [R] using h

private lemma fibers {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (a / (a+b), t / (a+b)) ∈ K ↔
      (a ≤ b ∧ (a / b, t / b) ∈ K) ∨ (b ≤ a ∧ (b / a, (t-b) / a) ∈ K) := by
  have hp : 0 < a+b := by positivity
  constructor
  · intro h
    rw [splitK] at h
    rcases h with ⟨⟨x,y⟩, hz, e⟩ | ⟨⟨x,y⟩, hz, e⟩
    · have hx : 0 ≤ x := (bounds hz).1
      have hd : 0 < 1+x := by positivity
      simp only [L, Prod.mk.injEq] at e
      have ex : x = a / b := by
        apply (eq_div_iff hb.ne').mpr
        linarith [(div_eq_div_iff hd.ne' hp.ne').mp e.1]
      subst x
      have ey := e.2
      field_simp at ey
      have : y = t / b := by
        apply (eq_div_iff hb.ne').mpr
        exact mul_right_cancel₀ hp.ne' (by linarith)
      subst y
      exact Or.inl ⟨(div_le_one hb).mp (bounds hz).2.1, hz⟩
    · have hx : 0 ≤ x := (bounds hz).1
      have hd : 0 < 1+x := by positivity
      simp only [R, Prod.mk.injEq] at e
      have ex : x = b / a := by
        apply (eq_div_iff ha.ne').mpr
        linarith [(div_eq_div_iff hd.ne' hp.ne').mp e.1]
      subst x
      have ey := e.2
      field_simp at ey
      have : y = (t-b) / a := by apply (eq_div_iff ha.ne').mpr; linarith
      subst y
      exact Or.inr ⟨(div_le_one ha).mp (bounds hz).2.1, hz⟩
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> rw [splitK]
    · exact Or.inl ⟨_, h, by simp only [L, Prod.mk.injEq]; constructor <;> field_simp <;> ring⟩
    · exact Or.inr ⟨_, h, by simp only [R, Prod.mk.injEq]; constructor <;> field_simp; ring⟩

private lemma tmod (n k : ℕ) (hk : 0 < k) : T n k = n % k + T k (n % k) := by
  rw [T, dif_neg hk.ne']

private lemma diag (a : ℕ) (ha : 0 < a) : T a a = 0 := by
  rw [tmod a a ha, Nat.mod_self, T]
  simp

private lemma shift (a b : ℕ) (ha : 0 < a) : T (a+b) a = T b a := by
  rw [tmod _ _ ha, tmod b a ha, Nat.add_mod_left]

-- 用未归一化的纵坐标，两个子块分别对应减法与交换。
private lemma scaled (n : ℕ) (hn : 0 < n) (a : ℕ) (ha : 0 < a) (han : a ≤ n) (t : ℝ) :
    ((a : ℝ) / n, t / n) ∈ K ↔
      t = (T n a : ℝ) ∨ (a < n ∧ t = (T n a : ℝ) + Nat.gcd n a) := by
  induction n using Nat.strong_induction_on generalizing a t with
  | h n ih =>
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    rcases han.eq_or_lt with he | he
    · subst n
      rw [div_self ha'.ne', endFiber, diag a ha]
      simp [ha'.ne']
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le han
    have hb : 0 < b := by omega
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    rw [Nat.cast_add, fibers ha' hb', shift a b ha, Nat.add_comm a b,
        Nat.gcd_add_self_left, and_iff_right (show a < b+a by omega)]
    rcases lt_trichotomy a b with h | h | h
    · rw [ih b (by omega) hb a ha h.le t]
      simp [h, (show (a : ℝ) < b by exact_mod_cast h).le,
        not_le.mpr (show (a : ℝ) < b by exact_mod_cast h)]
    · subst b
      rw [diag a ha, Nat.gcd_self, div_self ha'.ne', endFiber, endFiber]
      simp [ha'.ne', sub_eq_zero]
    · rw [ih a (by omega) ha b hb h.le (t-b), tmod b a ha, Nat.mod_eq_of_lt h,
          Nat.gcd_comm b a, Nat.cast_add]
      have h' : (b : ℝ) < a := by exact_mod_cast h
      simp only [not_le.mpr h', false_and, false_or, h'.le, true_and, h]
      constructor <;> rintro (e | e)
      · left; linarith
      · right; linarith
      · left; linarith
      · right; linarith

private lemma grid (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ n) (y : ℝ) :
    ((k : ℝ) / n, y) ∈ K ↔ y = (T n k : ℝ) / n ∨
      (k < n ∧ y = ((T n k : ℝ) + Nat.gcd n k) / n) := by
  have h : (n : ℝ) ≠ 0 := by positivity
  simpa only [mul_div_cancel_right₀ _ h, eq_div_iff h] using
    scaled n hn k hk hle (y * n)

-- 每个有限变换词的像点附近，都能找到完全包含在该邻域内的整条纵截面。
private lemma narrow {z : ℝ × ℝ} (hz : Orbit z) (U : Set (ℝ × ℝ)) (hu : U ∈ 𝓝 z) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, (x,y) ∈ K → (x,y) ∈ U := by
  induction hz generalizing U with
  | origin =>
    obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨x, hx, hx'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1)
      (show 0 < ε / 2 by positivity))
    refine ⟨x, ⟨hx, (lt_min_iff.mp hx').1⟩, ?_⟩
    intro y hy
    obtain ⟨_, _, h, _, h'⟩ := bounds hy
    change 0 ≤ y at h
    change y ≤ 2 * x at h'
    apply hs
    simp only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hx,
      abs_of_nonneg h, max_lt_iff]
    constructor <;> linarith [(lt_min_iff.mp hx').2]
  | @left z hz ih =>
    obtain ⟨x, ⟨hx, hx'⟩, h⟩ := ih (L ⁻¹' U) (contL (subset_closure hz) hu)
    have hd : 0 < 1+x := by positivity
    refine ⟨x / (1+x), ⟨by positivity, (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
    intro y hy
    have hf := fibers hx zero_lt_one (y * (1+x))
    rw [add_comm x 1, mul_div_cancel_right₀ _ hd.ne', div_one, div_one] at hf
    have hm := ((hf.mp hy).resolve_right (fun he => hx'.not_ge he.1)).2
    have hu' : L (x, y * (1+x)) ∈ U := h _ hm
    simpa only [L, mul_div_cancel_right₀ _ hd.ne'] using hu'
  | @right z hz ih =>
    obtain ⟨x, ⟨hx, hx'⟩, h⟩ := ih (R ⁻¹' U) (contR (subset_closure hz) hu)
    have hd : 0 < 1+x := by positivity
    refine ⟨1 / (1+x), ⟨by positivity, (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
    intro y hy
    have hf := fibers zero_lt_one hx (y * (1+x))
    rw [mul_div_cancel_right₀ _ hd.ne', div_one, div_one] at hf
    have hm := ((hf.mp hy).resolve_left (fun he => hx'.not_ge he.1)).2
    have hu' : R (x, y * (1+x) - x) ∈ U := h _ hm
    simpa only [R, add_sub_cancel, mul_div_cancel_right₀ _ hd.ne'] using hu'

private lemma row_subset (n : ℕ) : row n ⊆ K := by
  rintro _ ⟨k, ⟨hk, hn⟩, rfl⟩
  exact (grid n (hk.trans hn) k hk hn _).mpr (Or.inl rfl)

-- 先投影 K 中不在目标开球内的部分，再用取整得到每一行的邻近点。
private lemma hit {z : ℝ × ℝ} (hz : z ∈ K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ w ∈ row n, dist z w < ε := by
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hz ε he
  let U := ball z ε
  have ho : IsOpen U := isOpen_ball
  have hpu : p ∈ U := by simpa only [U, mem_ball, dist_comm] using hd
  obtain ⟨x, hx, hf⟩ := narrow hp U (ho.mem_nhds hpu)
  let B := Prod.fst '' (K ∩ Uᶜ)
  have hc : IsClosed B :=
    ((compactK.inter_right ho.isClosed_compl).image continuous_fst).isClosed
  have hxb : x ∈ Bᶜ := by
    rintro ⟨⟨u,v⟩, ⟨h, h'⟩, e⟩
    change u = x at e
    subst u
    exact h' (hf v h)
  let k : ℕ → ℕ := fun n => ⌊x * (n : ℝ)⌋₊
  have ht : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.1.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (hc.isOpen_compl.mem_nhds hxb),
    ht.eventually (isOpen_Ioo.mem_nhds hx), eventually_gt_atTop (0 : ℕ)] with n hb hi hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < (k n : ℝ) := by simpa using (lt_div_iff₀ hn').mp hi.1
  have h2 : (k n : ℝ) < n := (div_lt_one hn').mp hi.2
  have hm : k n ∈ Icc 1 n := ⟨Nat.succ_le_of_lt (by exact_mod_cast h1), by exact_mod_cast h2.le⟩
  let w := ((k n : ℝ) / n, (T n (k n) : ℝ) / n)
  have hw : w ∈ row n := ⟨k n, hm, rfl⟩
  refine ⟨w, hw, ?_⟩
  rw [dist_comm]
  change w ∈ U
  by_contra h
  exact hb ⟨w, ⟨row_subset n hw, h⟩, rfl⟩

private lemma converge :
    Tendsto (fun n => hausdorffDist (row n) K) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h : 0 < ε / 3 := by positivity
  obtain ⟨s, hs, hcover⟩ := compactK.elim_nhds_subcover (fun z => ball z (ε/3))
    (fun _ _ => ball_mem_nhds _ h)
  have ha : ∀ᶠ n in atTop, ∀ z ∈ s, ∃ w ∈ row n, dist z w < ε/3 :=
    (eventually_all_finset s).mpr (fun z hz => hit (hs z hz) h)
  filter_upwards [ha] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (show 0 ≤ 2 * (ε/3) by positivity)
    ?_ ?_) (by linarith)
  · intro w hw
    exact ⟨w, row_subset n hw, by rw [dist_self]; positivity⟩
  · intro z hz
    obtain ⟨u, hu, hd⟩ := mem_iUnion₂.mp (hcover hz)
    obtain ⟨w, hw, hd'⟩ := hn u hu
    refine ⟨w, hw, ?_⟩
    have hzu : dist z u < ε / 3 := hd
    linarith [dist_triangle z u w]

end EuclidBlocks

open EuclidBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a049828_c2.main :=
  ⟨compactK, splitK, grid, converge⟩
