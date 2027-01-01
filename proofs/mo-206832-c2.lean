import OMAStatements.S_mo_206832_c2

open OMA.S_mo_206832_c2

namespace GridEstimate

variable {n k : ℕ} [NeZero k]

lemma valid (a : ChoiceGrid n k) : inside n (centres n k a) := by
  intro v i
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have h : ((a v i).val : ℝ) + 1 ≤ k := by exact_mod_cast (a v i).isLt
  change _ < ((v i).val : ℝ) + ((a v i).val + 1/2 : ℝ) / k ∧
    ((v i).val : ℝ) + ((a v i).val + 1/2 : ℝ) / k < _
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · exact add_lt_add_right ((div_lt_iff₀ hk).2 (by linarith)) _

lemma roundCoord (k : ℕ) [NeZero k] {b x : ℝ} (h : x ∈ Set.Ioo b (b+1)) :
    ∃ j : Fin k, |x - (b + (j.val + 1/2 : ℝ) / k)| ≤ (1/2 : ℝ) / k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hz := mul_nonneg (sub_nonneg.mpr h.1.le) hk.le
  have ha := Nat.floor_le hz
  have hb := Nat.lt_floor_add_one ((x-b)*k)
  have hc : (x-b)*k < k := by nlinarith [h.2]
  refine ⟨⟨⌊(x-b)*k⌋₊, (Nat.floor_lt hz).2 hc⟩, ?_⟩
  apply abs_le.mpr
  dsimp
  rw [mul_comm (x-b)] at ha hb ⊢
  constructor <;> field_simp <;> linarith

lemma roundGrid (k : ℕ) [NeZero k] {x : Cell n → Plane} (hx : inside n x) :
    ∃ a : ChoiceGrid n k, ∀ v, dist (x v) (centres n k a v) ≤ 1 / (k : ℝ) := by
  choose a ha using fun v i => roundCoord k (hx v i)
  refine ⟨a, fun v => ?_⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 2, ((1/2 : ℝ) / k)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg
      rw [Real.dist_eq]
      exact ha v i
    _ ≤ (1 / (k : ℝ))^2 := by
      simp only [Fin.sum_univ_two]
      have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
      field_simp; norm_num

lemma stable [NeZero n] (k : ℕ) [NeZero k] {x y : Cell n → Plane}
    (h : ∀ v, dist (x v) (y v) ≤ 1 / (k : ℝ)) :
    mst n x ≤ mst n y + 2 * (n : ℝ)^2 / k := by
  apply sub_le_iff_le_add.mp
  unfold mst
  apply Finset.le_inf'
  intro t ht
  apply sub_le_iff_le_add.mpr
  refine le_trans (Finset.inf'_le _ ht) ?_
  calc
    _ ≤ ∑ v, (dist (y v) (y (t.val v)) + 2 / (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro v _
      have hi := h (t.val v)
      rw [dist_comm] at hi
      rw [show (2 : ℝ) / k = 1 / (k : ℝ) + 1 / (k : ℝ) by ring]
      linarith [h v, dist_triangle (x v) (y v) (x (t.val v)),
        dist_triangle (y v) (y (t.val v)) (x (t.val v))]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [Cell]
      ring

lemma bounds (n k : ℕ) [NeZero n] [NeZero k] :
    low n k - 2 * (n : ℝ)^2 / k ∈ lowerBounds (lengths n) ∧
    high n k + 2 * (n : ℝ)^2 / k ∈ upperBounds (lengths n) := by
  suffices ∀ r ∈ lengths n, low n k - 2 * (n : ℝ)^2 / k ≤ r ∧
      r ≤ high n k + 2 * (n : ℝ)^2 / k from
    ⟨fun _ hr => (this _ hr).1, fun _ hr => (this _ hr).2⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := roundGrid k hx
  constructor
  · apply sub_le_iff_le_add.mpr
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ a))
      (stable k (x := centres n k a) (y := x) fun v => (dist_comm _ _).le.trans (ha v))
  · exact (stable k ha).trans (add_le_add_left (Finset.le_sup' (fun b => mst n (centres n k b)) (Finset.mem_univ a)) _)

end GridEstimate

open GridEstimate

theorem OMA.solution : type_of% @OMA.S_mo_206832_c2.main := by
  intro n hn
  have ne : (lengths n).Nonempty :=
    ⟨_, centres n 1 0, valid _, rfl⟩
  have gl := isGLB_csInf ne ⟨_, (bounds n 1).1⟩
  have gu := isLUB_csSup ne ⟨_, (bounds n 1).2⟩
  refine ⟨_, _, gl, gu, ?_⟩
  intro k hk
  refine ⟨⟨gl.2 (bounds n k).1, ?_⟩, ⟨?_, gu.2 (bounds n k).2⟩⟩
  · unfold low
    exact Finset.le_inf' _ _ fun a _ => gl.1 ⟨_, valid a, rfl⟩
  · unfold high
    exact Finset.sup'_le _ _ fun a _ => gu.1 ⟨_, valid a, rfl⟩
