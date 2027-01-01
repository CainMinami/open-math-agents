import OMAStatements.S_mo_143882_c2

namespace HalfCycleBound

open OMA.S_mo_143882_c2 Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v w : Fin n}

def Ready (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
  v ∉ S ∧ ∃ u ∈ S, G.Adj v u

def Fresh (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
  v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u

lemma mem_moves : w ∈ moves G S v ↔ G.Adj v w ∧ w ∉ S := by simp [moves]

lemma after_move (hw : w ∈ moves G S v) : Ready G (insert v S) w := by
  rw [mem_moves] at hw
  exact ⟨by simp [hw.1.ne', hw.2], v, mem_insert_self .., hw.1.symm⟩

lemma count_step (m : ℕ) :
    (paths G S v (m + 1)).card = ∑ w ∈ moves G S v, (paths G (insert v S) w m).card := by
  rw [paths, card_biUnion fun x _ y _ h => by simp [disjoint_left, h.symm]]
  simp [card_image_of_injective]

lemma split_count (m d : ℕ) {B : ℝ}
    (h : ∀ T, S ⊆ T → ∀ u, Ready G T u → ((paths G T u m).card : ℝ) ≤ B) (hv : Ready G S v) :
    ((paths G S v (m + d)).card : ℝ) ≤ (paths G S v d).card * B := by
  induction d generalizing S v with
  | zero => simpa [paths] using h S subset_rfl v hv
  | succ d ih =>
    simp only [← Nat.add_assoc, count_step, Nat.cast_sum, sum_mul]
    exact sum_le_sum fun w hw => ih (fun T hT => h T ((subset_insert ..).trans hT)) (after_move hw)

lemma Fresh.anti {T} (h : S ⊆ T) (hw : Fresh G T w) : Fresh G S w :=
  ⟨mt (@h _) hw.1, fun u hu => hw.2 u (h hu)⟩

noncomputable def arcs (G : SimpleGraph (Fin n)) (S) :=
  univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ Fresh G S p.1 ∧ Fresh G S p.2

lemma arcs_anti {T} (h : S ⊆ T) : arcs G T ⊆ arcs G S :=
  monotone_filter_right _ fun _ _ => .imp_right (.imp (.anti h) (.anti h))

noncomputable abbrev a : ℝ := 383 / 200
noncomputable abbrev b : ℝ := 2011 / 2000
noncomputable def W (m r : ℕ) : ℝ := 6 / 5 * a ^ m * b ^ r

lemma W_pos (m r : ℕ) : 0 ≤ W m r := by unfold W; positivity

lemma W_mono {m r s : ℕ} (h : r ≤ s) : W m r ≤ W m s :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)

lemma W_step {c : ℝ} {m r} (j k : ℕ) (h : c ≤ a ^ j * b ^ k) : c * W m r ≤ W (m + j) (r + k) :=
  (mul_le_mul_of_nonneg_right h (W_pos ..)).trans_eq (by unfold W; ring)

variable (reg : ∀ x, (G.neighborFinset x).card = 3)
include reg

lemma choices_le (hv : Ready G S v) : (moves G S v).card ≤ 2 := by
  obtain ⟨u, hu, ha⟩ := hv.2
  have := card_sdiff_add_card_inter (G.neighborFinset v) S
  have := card_pos.2 (⟨u, by simp [ha, hu]⟩ : (G.neighborFinset v ∩ S).Nonempty)
  simp only [moves, reg] at *
  omega

lemma child_fresh (hv : v ∉ S) (hw : w ∈ moves G S v)
    (h : (moves G (insert v S) w).card = 2) : Fresh G S w := by
  rw [mem_moves] at hw
  refine ⟨hw.2, fun u hu hau => ?_⟩
  have := card_sdiff_add_card_inter (G.neighborFinset w) (insert v S)
  have := card_le_card (show {v, u} ⊆ G.neighborFinset w ∩ insert v S by
    simp [insert_subset_iff, hw.1.symm, hau, hu])
  rw [card_pair (ne_of_mem_of_not_mem hu hv).symm] at this
  simp only [moves, reg] at *
  omega

lemma binary_bound (hv : Ready G S v) (m : ℕ) : (paths G S v m).card ≤ 2 ^ m := by
  induction m generalizing S v with
  | zero => simp [paths]
  | succ m ih =>
    rw [count_step, pow_succ']
    exact (sum_le_card_nsmul _ _ _ fun _ hw => ih (after_move hw)).trans
      (Nat.mul_le_mul_right _ (choices_le reg hv))

lemma full_step (hv : Ready G S v) (m : ℕ) (h : (paths G S v (m + 1)).card = 2 ^ (m + 1)) :
    (moves G S v).card = 2 ∧ ∀ w ∈ moves G S v, (paths G (insert v S) w m).card = 2 ^ m := by
  have hb : ∀ w ∈ moves G S v, _ ≤ 2 ^ m := fun _ hw => binary_bound reg (after_move hw) m
  rw [count_step, pow_succ'] at h
  have hle := sum_le_card_nsmul _ _ _ hb
  rw [h, smul_eq_mul] at hle
  have he := (choices_le reg hv).antisymm (Nat.le_of_mul_le_mul_right hle (by positivity))
  exact ⟨he, (sum_eq_sum_iff_of_le hb).1 (by simp [h, he])⟩

lemma arcs_le (S) : (arcs G S).card ≤ n * 3 := by
  refine (card_le_card (monotone_filter_right _ fun _ _ h => h.1)).trans_eq ?_
  rw [← G.two_mul_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
  simp [← G.card_neighborFinset_eq_degree, reg]

/-- 三步的八种走法全部实现时，第二步的四条有向边及其反向边
在更新已访问集合后全部消失。即便不同分支抵达同一顶点，也可按起点区分。 -/
lemma spend (hv : Ready G S v) (h : (paths G S v 3).card = 2 ^ 3) :
    (arcs G (insert v S)).card + 8 ≤ (arcs G S).card := by
  obtain ⟨h₁, h₂⟩ := full_step reg hv 2 h
  have hchild := fun x (hx : x ∈ moves G S v) => full_step reg (after_move hx) 1 (h₂ x hx)
  let D := ((moves G S v).sigma (moves G (insert v S))).map (Equiv.sigmaEquivProd _ _).toEmbedding
  have hc : D.card = 4 := by simp +contextual [D, hchild, h₁]
  have hd : ∀ p ∈ D, p ∈ arcs G S ∧ G.Adj p.1 v ∧ ¬ G.Adj p.2 v := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_sigma.1 (mem_map_equiv.1 hp)
    have fx := child_fresh reg hv.1 hx (hchild _ hx).1
    have fy := child_fresh reg (after_move hx).1 hy
      (full_step reg (after_move hy) 0 ((hchild _ hx).2 _ hy)).1
    exact ⟨(mem_filter_univ _).2 ⟨(mem_moves.1 hy).1, fx, fy.anti (subset_insert ..)⟩,
      (mem_moves.1 hx).1.symm, fy.2 v (mem_insert_self ..)⟩
  have hr : Disjoint D (D.image Prod.swap) := disjoint_right.2 <|
    forall_mem_image.2 fun p hp h => (hd _ h).2.2 (hd p hp).2.1
  have hs : D ∪ D.image Prod.swap ⊆ arcs G S \ arcs G (insert v S) := by
    refine union_subset (fun p hp => ?_) (image_subset_iff.2 fun p hp => ?_)
    all_goals obtain ⟨ha, hx, -⟩ := hd p hp
    · exact mem_sdiff.2 ⟨ha, fun he => ((mem_filter_univ _).1 he).2.1.2 v (mem_insert_self ..) hx⟩
    · obtain ⟨he, fx, fy⟩ := (mem_filter_univ _).1 ha
      exact mem_sdiff.2 ⟨(mem_filter_univ _).2 ⟨he.symm, fy, fx⟩,
        fun h' => ((mem_filter_univ _).1 h').2.2.2 v (mem_insert_self ..) hx⟩
  have := card_le_card hs
  rw [card_union_of_disjoint hr, card_image_of_injective _ Prod.swap_injective, hc,
    card_sdiff_of_subset (arcs_anti (subset_insert v S))] at this
  omega

/- 每一步的因子为 a，每条仍可用的有向边的因子为 b。
系数 6/5 用来处理不足三步的尾段。 -/
lemma path_bound (m : ℕ) {S v} (hv : Ready G S v) :
    ((paths G S v m).card : ℝ) ≤ W m (arcs G S).card := by
  match m with
  | 0 | 1 | 2 =>
    refine (Nat.cast_le.2 (binary_bound reg hv _)).trans (le_trans ?_ (W_mono (Nat.zero_le _)))
    norm_num [W, a]
  | t + 3 =>
    by_cases hf : (paths G S v 3).card = 2 ^ 3
    · rw [count_step, Nat.cast_sum]
      refine le_trans (sum_le_card_nsmul _ _ _ fun _ hw => path_bound (t + 2) (after_move hw)) ?_
      rw [(full_step reg hv 2 hf).1, nsmul_eq_mul, Nat.cast_ofNat]
      exact (W_step 1 8 (by norm_num [a, b])).trans (W_mono (spend reg hv hf))
    · have := binary_bound reg hv 3
      calc
        _ ≤ ((paths G S v 3).card : ℝ) * W t (arcs G S).card :=
          split_count t 3 (fun T hT u hu =>
            (path_bound t hu).trans (W_mono (card_le_card (arcs_anti hT)))) hv
        _ ≤ 7 * W t (arcs G S).card := mul_le_mul_of_nonneg_right (by norm_cast; omega) (W_pos ..)
        _ ≤ _ := W_step 3 0 (by norm_num [a])

end HalfCycleBound

open OMA.S_mo_143882_c2 HalfCycleBound Finset in
theorem OMA.solution : type_of% @OMA.S_mo_143882_c2.main := by
  classical
  intro k G reg
  rw [halfCycles]
  split_ifs with hk
  · rw [Nat.cast_zero]; positivity
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  refine Nat.cast_div_le.trans (div_le_of_le_mul₀ (by positivity) (by positivity) ?_)
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ ((99 / 50 : ℝ) ^ (t + 2)) fun x _ => ?_).trans_eq (by simp [mul_comm])
  refine (Nat.cast_le.2 (card_filter_le _ _)).trans ?_
  rw [show t + 2 - 1 = t + 1 from rfl, count_step, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (W t (6 * (t + 2))) fun w hw =>
    (path_bound reg t (after_move hw)).trans (W_mono ?_)).trans ?_
  · have := arcs_le reg (insert x ∅)
    omega
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show a * b ^ 6 ≤ 99 / 50 by norm_num [a, b]) _)
  rw [show (moves G ∅ x).card = 3 by simp [moves, reg], nsmul_eq_mul, Nat.cast_ofNat, W, mul_pow,
    ← pow_mul, pow_add a]
  have := mul_le_mul_of_nonneg_right (show (18 / 5 : ℝ) ≤ a ^ 2 by norm_num [a])
    (show 0 ≤ a ^ t * b ^ (6 * (t + 2)) by positivity)
  linarith
