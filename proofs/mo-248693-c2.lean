import OMAStatements.S_mo_248693_c2

open Filter Topology Matrix
open OMA.S_mo_248693_c2

namespace HadamardSolver

variable {n : ℕ}

private def cube (n : ℕ) : Set (Vec n) := Set.Icc (-1) 1

private lemma in_cube {x : Vec n} : x ∈ cube n ↔ ∀ k, |x k| ≤ 1 := by
  constructor
  · intro h k
    exact abs_le.mpr ⟨h.1 k, h.2 k⟩
  · intro h
    exact ⟨fun k => (abs_le.mp (h k)).1, fun k => (abs_le.mp (h k)).2⟩

private lemma point_mem (m : ℕ) (g : Grid n m) : point m g ∈ cube n := by
  rw [in_cube]
  intro k
  have h : ((g k).val : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
    exact_mod_cast Nat.le_of_lt_succ (g k).isLt
  have hp : 0 < (m : ℝ) + 1 := by positivity
  unfold point
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · ring_nf
    positivity
  · linarith

private lemma round_grid {x : Vec n} (hx : x ∈ cube n) (m : ℕ) :
    ∃ g : Grid n m, ∀ k, |point m g k - x k| ≤ mesh m := by
  have hp : 0 < (m : ℝ) + 1 := by positivity
  let r := fun k => (x k + 1) * ((m : ℝ) + 1)
  have hf (k) : (⌊r k⌋₊ : ℝ) ≤ r k :=
    Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp (in_cube.mp hx k)).1]) hp.le)
  have hb (k) : ⌊r k⌋₊ < 2 * (m + 1) + 1 := by
    apply Nat.lt_succ_of_le
    have h : (⌊r k⌋₊ : ℝ) ≤ 2 * ((m : ℝ) + 1) :=
      (hf k).trans (mul_le_mul_of_nonneg_right (by
        linarith [(abs_le.mp (in_cube.mp hx k)).2]) hp.le)
    exact_mod_cast h
  refine ⟨fun k => ⟨_, hb k⟩, fun k => ?_⟩
  change |(⌊r k⌋₊ : ℝ) / (m + 1) - 1 - x k| ≤ 1 / (m + 1 : ℝ)
  have hl := Nat.lt_floor_add_one (r k)
  have hu := hf k
  unfold r at hl hu
  rw [abs_le, ← neg_div, div_le_iff₀ hp, le_div_iff₀ hp]
  constructor <;> field_simp <;> nlinarith

/- 两个因子都在闭区间 [-1,1] 内，因此乘积误差至多为两倍网格间距。 -/
private lemma prod_error {x y : Vec n} (hx : x ∈ cube n) (hy : y ∈ cube n)
    {d : ℝ} (h : ∀ k, |y k - x k| ≤ d) (a b : Key n) :
    |y a * y b - x a * x b| ≤ 2 * d := by
  rw [show y a * y b - x a * x b = (y a - x a) * y b + x a * (y b - x b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (h a) (in_cube.mp hy b) (abs_nonneg _) ((abs_nonneg _).trans (h a))
  have h₂ := mul_le_mul (in_cube.mp hx a) (h b) (abs_nonneg _) zero_le_one
  linarith

private def feasible (A B : Mat n) (s : List (Key n)) (v : Vec n) : Set (Vec n) :=
  cube n ∩ {x | (∀ i j, gap A B x i j = 0) ∧ ∀ k ∈ s, x k = v k}

variable {A B : Mat n} {s : List (Key n)} {v : Vec n}

private lemma approximate {x : Vec n} (hx : x ∈ feasible A B s v) (m : ℕ) :
    ∃ g ∈ samples A B s v m, ∀ k, |point m g k - x k| ≤ mesh m := by
  obtain ⟨g, hg⟩ := round_grid hx.1 m
  refine ⟨g, ⟨?_, ?_⟩, hg⟩
  · intro i j
    have he := prod_error hx.1 (point_mem m g) hg
    rw [← sub_zero (gap _ _ _ _ _), ← hx.2.1 i j]
    unfold gap weight
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (he _ _) (abs_nonneg _)
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (he _ _) (abs_nonneg _)
  · intro k hk
    rw [← hx.2.2 k hk]
    exact hg k

private lemma gap_cont (A B : Mat n) (i j : Fin n) :
    Continuous (fun x => gap A B x i j) := by
  unfold gap
  fun_prop

private lemma feasible_compact : IsCompact (feasible A B s v) := by
  apply IsCompact.inter_right (show IsCompact (cube n) from isCompact_Icc)
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (gap_cont A B i j) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply k) continuous_const

private lemma mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma peak_attained (hne : (feasible A B s v).Nonempty) (k : Key n) (m : ℕ) :
    ∃ g ∈ samples A B s v m, point m g k = peak A B s v k m := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨g, hg, _⟩ := approximate hx m
  exact ((Set.toFinite (samples A B s v m)).image (fun r => point m r k)).isCompact.sSup_mem
    ⟨_, g, hg, rfl⟩

private lemma limit_feasible {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (g : ∀ m, Grid n (u m)) (hg : ∀ m, g m ∈ samples A B s v (u m))
    {x : Vec n} (hx : x ∈ cube n) (ht : Tendsto (fun m => point (u m) (g m)) atTop (𝓝 x)) :
    x ∈ feasible A B s v := by
  have hm : Tendsto (fun m => mesh (u m)) atTop (𝓝 0) := mesh_zero.comp hu
  refine ⟨hx, ?_, ?_⟩
  · intro i j
    have h₁ := (((gap_cont A B i j).tendsto x).comp ht).abs
    have h₂ := (hm.const_mul 2).const_mul (weight A B i j)
    have hl := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun m => (hg m).1 i j)
    simpa using hl
  · intro k hk
    have h₁ := ((tendsto_pi_nhds.mp ht k).sub_const (v k)).abs
    have hl := le_of_tendsto_of_tendsto h₁ hm (Eventually.of_forall fun m => (hg m).2 k hk)
    simpa [sub_eq_zero] using hl

/- 下界来自对精确最大点取整。若上界失效，则可提取一列网格点，
其极限既可行又超过精确最大值。 -/
private lemma peak_limit (hne : (feasible A B s v).Nonempty) (k : Key n) :
    Tendsto (peak A B s v k) atTop (𝓝 (nextVal A B s v k)) ∧
    (∃ x ∈ feasible A B s v, x k = nextVal A B s v k) ∧
    ∀ x ∈ feasible A B s v, x k ≤ nextVal A B s v k := by
  obtain ⟨x, hx, hmax⟩ := feasible_compact.exists_isMaxOn hne
    (continuous_apply k).continuousOn
  have ht : Tendsto (peak A B s v k) atTop (𝓝 (x k)) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [mesh_zero.eventually (gt_mem_nhds (sub_pos.mpr ha))] with m hm
      obtain ⟨g, hg, he⟩ := approximate hx m
      have hle : point m g k ≤ peak A B s v k m :=
        le_csSup ((Set.toFinite _).image _).bddAbove ⟨g, hg, rfl⟩
      linarith [(abs_le.mp (he k)).1]
    · intro a ha
      by_contra h
      obtain ⟨u, hu, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
      choose g hg he using fun m => peak_attained hne k (u m)
      obtain ⟨y, hy, w, hw, ht⟩ := (show IsCompact (cube n) from isCompact_Icc).tendsto_subseq
        (x := fun m => point (u m) (g m)) (fun m => point_mem _ _)
      have hf := limit_feasible (hu.tendsto_atTop.comp hw.tendsto_atTop)
        (fun m => g (w m)) (fun m => hg (w m)) hy ht
      have hlow : a ≤ y k := by
        apply ge_of_tendsto (tendsto_pi_nhds.mp ht k)
        exact Eventually.of_forall fun m => (not_lt.mp (hbad (w m))).trans_eq (he (w m)).symm
      exact (not_le.mpr ha) (hlow.trans (hmax hf))
  rw [show nextVal A B s v k = x k from ht.limUnder_eq]
  exact ⟨ht, ⟨x, hx, rfl⟩, fun _ hz => hmax hz⟩

/- 归纳时保留已固定的坐标，保证每次调用 nextVal 都有非空的可行集。 -/
private lemma fill_correct (ks : List (Key n)) (hne : (feasible A B s v).Nonempty) :
    ∃ x ∈ feasible A B s v, ∀ k ∈ ks ++ s, x k = fill A B s v ks k := by
  induction ks generalizing s v with
  | nil =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x, hx, by simpa [fill] using hx.2.2⟩
  | cons k ks ih =>
    let v' := Function.update v k (nextVal A B s v k)
    obtain ⟨z, hz, hz'⟩ := (peak_limit hne k).2.1
    have hzv : ∀ j ∈ k :: s, z j = v' j := by
      intro j hj
      by_cases he : j = k
      · subst j
        simpa [v'] using hz'
      · rw [show v' j = v j from Function.update_of_ne he _ _]
        exact hz.2.2 j ((List.mem_cons.mp hj).resolve_left he)
    have hf : (feasible A B (k :: s) v').Nonempty := ⟨z, hz.1, hz.2.1, hzv⟩
    obtain ⟨x, hx, he⟩ := ih hf
    refine ⟨x, ⟨hx.1, hx.2.1, ?_⟩, ?_⟩
    · intro j hj
      have hj' := List.mem_cons_of_mem k hj
      exact (hx.2.2 j hj').trans ((hzv j hj').symm.trans (hz.2.2 j hj))
    · intro j hj
      apply he j
      simp only [List.mem_append, List.mem_cons] at hj ⊢
      tauto

private lemma expand_eq (A X : Mat n) (i j : Fin n) :
    (X * (Xᵀ.hadamard A) + (X.hadamard A) * Xᵀ) i j =
      ∑ k, (A i k + A k j) * (X i k * X j k) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.hadamard_apply,
    Matrix.transpose_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma initial (A B : Mat n) : (feasible A B [] 0).Nonempty := by
  refine ⟨0, in_cube.mpr (by simp), ?_, by simp⟩
  simp [gap]

/- 用最大元素绝对值加一作分母，把任意给定的解缩放至单位立方体。 -/
private lemma positive_of_solution {X : Mat n}
    (hX : X * (Xᵀ.hadamard A) + (X.hadamard A) * Xᵀ = B) : 0 < scale A B := by
  let u : Fin n × Fin n → ℝ := fun p => X p.1 p.2
  let d := ‖u‖ + 1
  have hd : 0 < d := by unfold d; positivity
  let z : Vec n := fun k => match k with
    | none => 1 / d
    | some p => u p / d
  have hz : z ∈ feasible A B [] 0 := by
    refine ⟨in_cube.mpr ?_, ?_, by simp⟩
    · intro a
      cases a with
      | none =>
        change |1 / d| ≤ 1
        rw [abs_div, abs_one, abs_of_pos hd, div_le_iff₀ hd, one_mul]
        exact le_add_of_nonneg_left (norm_nonneg u)
      | some p =>
        change |u p / d| ≤ 1
        rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul, ← Real.norm_eq_abs]
        exact (norm_le_pi_norm u p).trans (le_add_of_nonneg_right zero_le_one)
    · intro i j
      apply sub_eq_zero.mpr
      rw [← hX, expand_eq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      change (A i k + A k j) * (X i k / d * (X j k / d)) =
        (A i k + A k j) * (X i k * X j k) * (1 / d * (1 / d))
      ring
  exact lt_of_lt_of_le (show 0 < z none from one_div_pos.mpr hd)
    ((peak_limit (initial A B) none).2.2 z hz)

private lemma solve_correct (h : 0 < scale A B) :
    let X := solve A B
    X * (Xᵀ.hadamard A) + (X.hadamard A) * Xᵀ = B := by
  obtain ⟨z, hz, hzt⟩ := (peak_limit (initial A B) none).2.1
  have hne : (feasible A B [none] (fun _ => scale A B)).Nonempty := by
    refine ⟨z, hz.1, hz.2.1, ?_⟩
    simpa only [List.mem_singleton, forall_eq] using
      (show z none = scale A B from hzt)
  obtain ⟨x, hx, he⟩ := fill_correct (entries n) hne
  have heq (i j : Fin n) : solve A B i j = x (some (i,j)) / scale A B := by
    rw [he (some (i,j)) (by simp [entries])]
    rfl
  dsimp only
  ext i j
  rw [expand_eq]
  have hg := sub_eq_zero.mp (hx.2.1 i j)
  rw [hx.2.2 none (by simp)] at hg
  calc
    _ = (∑ k, (A i k + A k j) * (x (some (i,k)) * x (some (j,k)))) /
        (scale A B * scale A B) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [heq, heq, div_mul_div_comm, ← mul_div_assoc]
    _ = B i j := by rw [hg, mul_div_cancel_right₀ _ (mul_ne_zero h.ne' h.ne')]

end HadamardSolver

open HadamardSolver

theorem OMA.solution : type_of% @OMA.S_mo_248693_c2.main := by
  intro n A B
  refine ⟨?_, ⟨?_, fun h => ⟨solve A B, solve_correct h⟩⟩, solve_correct⟩
  · rintro s v k ⟨x, hx, hg, hv⟩
    have hne : (feasible A B s v).Nonempty := ⟨x, in_cube.mpr hx, hg, hv⟩
    exact (peak_limit hne k).1
  · rintro ⟨X, hX⟩
    exact positive_of_solution hX
