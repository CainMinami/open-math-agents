import OMAStatements.S_mo_507990
import Mathlib

/-!
Disproof of the statement of mo-507990: there is NO sequence of positive integers with
liminf x(n+1)/x(n) = 3 for which the property Star fails.

Method. From some index N0 on, x(n+1)/x(n) >= 2999/1000. Fix a level N >= N0 with x(N) >= x(n) for all n <= N and
put y = alpha * x(n). The windows are [k + 1/1000, k + 1/2]. At every level n >= N we keep a set of admissible y of
one of two shapes: a piece of one window of length at least 0.4835, or the two window pieces cut out by an interval
[u, v] of length at least 1.449. Every interval of length 1.449 contains such a set (lemma `exW`).
Passing to the next level multiplies y by r = x(n+1)/x(n) >= 2.999 (theorem `step`):
* one piece: its image has length at least 1.449;
* two pieces and r >= 3.057: one of them has length at least 0.474, so its image has length at least 1.449;
* two pieces and r < 3.057: with X the image of k + 1/2 and X in [j + 0.001, j + 1.001), either the image of the
  first piece contains a long piece of window j (X >= j + 0.4845), or the image of the second one contains a long
  piece of window j + 2.
Nested nonempty compact sets then give alpha, and the terms before N are handled by starting in window 0 at level N.
-/

namespace OMA.Lac507990

def Shape (S : Set ℝ) : Prop :=
  (∃ (k : ℤ) (p q : ℝ), k + 1 / 1000 ≤ p ∧ q ≤ k + 1 / 2 ∧ p + 4835 / 10000 ≤ q ∧ S = Set.Icc p q) ∨
  ∃ (k : ℤ) (u v : ℝ), k + 1 / 1000 ≤ u ∧ v ≤ k + 3 / 2 ∧ u + 1449 / 1000 ≤ v ∧
    S = Set.Icc u (k + 1 / 2) ∪ Set.Icc (k + 1001 / 1000) v

lemma exW (u v : ℝ) (h : u + 1449 / 1000 ≤ v) : ∃ S, Shape S ∧ S ⊆ Set.Icc u v := by
  have h1 := Int.floor_le (u - 1 / 1000)
  have h2 := Int.lt_floor_add_one (u - 1 / 1000)
  set j := ⌊u - 1 / 1000⌋
  by_cases hc : (j : ℝ) + 3 / 2 ≤ v
  · refine ⟨_, Or.inl ⟨j + 1, j + 1001 / 1000, j + 3 / 2, ?_, ?_, ?_, rfl⟩, Set.Icc_subset_Icc ?_ hc⟩ <;>
      push_cast <;> linarith
  · exact ⟨_, Or.inr ⟨j, u, v, by linarith, by linarith, h, rfl⟩,
      Set.union_subset (Set.Icc_subset_Icc_right (by linarith)) (Set.Icc_subset_Icc_left (by linarith))⟩

theorem step (S : Set ℝ) (hS : Shape S) (r : ℝ) (hr : 2999 / 1000 ≤ r) :
    ∃ S', Shape S' ∧ ∀ y, r * y ∈ S' → y ∈ S := by
  have hr0 : 0 < r := by linarith
  have key : ∀ p q T, Set.Icc p q ⊆ S → Shape T → T ⊆ Set.Icc (r * p) (r * q) →
      ∃ S', Shape S' ∧ ∀ y, r * y ∈ S' → y ∈ S := fun p q T h hT hs =>
    ⟨T, hT, fun y hy => h ⟨le_of_mul_le_mul_left (hs hy).1 hr0, le_of_mul_le_mul_left (hs hy).2 hr0⟩⟩
  have long : ∀ p q, Set.Icc p q ⊆ S → r * p + 1449 / 1000 ≤ r * q →
      ∃ S', Shape S' ∧ ∀ y, r * y ∈ S' → y ∈ S := fun p q h hl =>
    let ⟨T, hT, hs⟩ := exW _ _ hl
    key p q T h hT hs
  rcases hS with ⟨k, p, q, -, -, h, rfl⟩ | ⟨k, u, v, hu', hv, h, rfl⟩
  · exact long p q subset_rfl (by nlinarith)
  by_cases hr' : 3057 / 1000 ≤ r
  · by_cases hu : u + 474 / 1000 ≤ k + 1 / 2
    · exact long _ _ Set.subset_union_left (by nlinarith)
    · exact long _ _ Set.subset_union_right
        (by nlinarith [mul_le_mul_of_nonneg_left (show k + 1475 / 1000 ≤ v by linarith) hr0.le])
  have h1 := Int.floor_le (r * (k + 1 / 2) - 1 / 1000)
  have h2 := Int.lt_floor_add_one (r * (k + 1 / 2) - 1 / 1000)
  set j := ⌊r * (k + 1 / 2) - 1 / 1000⌋
  by_cases hc : j + 4845 / 10000 ≤ r * (k + 1 / 2)
  · refine key u (k + 1 / 2) _ Set.subset_union_left
      (Or.inl ⟨j, j + 1 / 1000, min (r * (k + 1 / 2)) (j + 1 / 2), le_rfl, min_le_right _ _,
        le_min (by linarith) (by linarith), rfl⟩) (Set.Icc_subset_Icc ?_ (min_le_left _ _))
    nlinarith [mul_le_mul_of_nonneg_left (show u ≤ k + 51 / 1000 by linarith) hr0.le]
  · refine key (k + 1001 / 1000) v _ Set.subset_union_right
      (Or.inl ⟨j + 2, max (r * (k + 1001 / 1000)) (j + 2001 / 1000), j + 5 / 2, ?_, ?_, ?_, rfl⟩)
      (Set.Icc_subset_Icc (le_max_left _ _) ?_)
    · push_cast
      exact le_max_of_le_right (by linarith)
    · push_cast
      linarith
    · have := max_le (show r * (k + 1001 / 1000) ≤ j + 20165 / 10000 by linarith)
        (show (j : ℝ) + 2001 / 1000 ≤ j + 20165 / 10000 by linarith)
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left (show k + 29 / 20 ≤ v by linarith) hr0.le]

lemma good {S : Set ℝ} (hS : Shape S) :
    IsCompact S ∧ S.Nonempty ∧ ∀ y ∈ S, Int.fract y ∈ Set.Icc (1 / 1000) (1 / 2) := by
  have W : ∀ (k : ℤ) (p q : ℝ), k + 1 / 1000 ≤ p → q ≤ k + 1 / 2 → ∀ y ∈ Set.Icc p q,
      Int.fract y ∈ Set.Icc (1 / 1000) (1 / 2) := fun k p q h1 h2 y ⟨h3, h4⟩ => by
    rw [← Int.fract_sub_intCast y k, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    constructor <;> linarith
  rcases hS with ⟨k, p, q, h1, h2, h, rfl⟩ | ⟨k, u, v, h1, h2, h, rfl⟩
  · exact ⟨isCompact_Icc, Set.nonempty_Icc.2 (by linarith), W k p q h1 h2⟩
  · refine ⟨isCompact_Icc.union isCompact_Icc, ⟨u, Or.inl ⟨le_rfl, by linarith⟩⟩, ?_⟩
    rintro y (hy | hy)
    · exact W k u _ h1 le_rfl y hy
    · exact W (k + 1) _ v (by push_cast; linarith) (by push_cast; linarith) y hy

end OMA.Lac507990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507990.main) := by
  rintro ⟨x, hpos, hlim, hns⟩
  obtain ⟨N0, hrat⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf
    (u := fun n => (x (n + 1) : ℝ) / x n) (b := 2999 / 1000) (by rw [hlim]; norm_num)
    (Filter.isBoundedUnder_of ⟨0, fun n => by positivity⟩))
  have hone : ∀ n, (1 : ℝ) ≤ x n := fun n => mod_cast hpos n
  have hp : ∀ n, (0 : ℝ) < x n := fun n => mod_cast hpos n
  have hmono : StrictMono fun m => x (m + N0) := strictMono_nat_of_lt_succ fun m => by
    have h := (lt_div_iff₀ (hp _)).1 (hrat (m + N0) (Nat.le_add_left _ _))
    rw [Nat.add_right_comm m 1, ← Nat.cast_lt (α := ℝ)]
    linarith [hone (m + N0)]
  obtain ⟨N, hN0, hN⟩ :=
    Filter.high_scores ((Filter.tendsto_add_atTop_iff_nat N0).1 hmono.tendsto_atTop) N0
  choose f hf hsub using fun S (hS : Lac507990.Shape S) m =>
    Lac507990.step S hS _ (hrat (N + m) (by omega)).le
  let T : ℕ → {S // Lac507990.Shape S} := Nat.rec
    ⟨Set.Icc (1 / 1000) (1 / 2), Or.inl ⟨0, _, _, by norm_num, by norm_num, by norm_num, rfl⟩⟩
    fun m p => ⟨f p.1 p.2 m, hf p.1 p.2 m⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m => (· * (x (N + m) : ℝ)) ⁻¹' (T m).1)
    (fun m a ha => hsub (T m).1 (T m).2 m _ <| show _ ∈ (T (m + 1)).1 by
      rw [mul_left_comm, div_mul_cancel₀ _ (hp _).ne']; exact ha)
    (fun m =>
      let ⟨y, hy⟩ := (Lac507990.good (T m).2).2.1
      ⟨y / x (N + m), show _ / _ * _ ∈ (T m).1 by rwa [div_mul_cancel₀ _ (hp _).ne']⟩)
    ((Homeomorph.mulRight₀ _ (hp _).ne').isCompact_preimage.2 (Lac507990.good (T 0).2).1)
    (fun m => (Lac507990.good (T m).2).1.isClosed.preimage (continuous_id.mul continuous_const))
  rw [Set.mem_iInter] at ha
  have h0 : a * x N ∈ Set.Icc (1 / 1000 : ℝ) (1 / 2) := ha 0
  have ha0 : 0 < a := pos_of_mul_pos_left (by linarith [h0.1]) (hp N).le
  have h1 := le_mul_of_one_le_right ha0.le (hone N)
  refine hns ⟨a, ⟨ha0.le, by linarith [h0.2]⟩, min a (1 / 1000), lt_min ha0 (by norm_num), fun n => ?_⟩
  rcases le_total n N with hn | hn
  · have hx : x n ≤ x N := hn.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hN n h).le
    have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hx) ha0.le
    have h3 := le_mul_of_one_le_right ha0.le (hone n)
    rw [Int.fract_eq_self.2 ⟨by linarith, by linarith [h0.2]⟩]
    exact ⟨(min_le_left _ _).trans h3, h2.trans h0.2⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := (Lac507990.good (T m).2).2.2 _ (ha m)
    exact ⟨(min_le_right _ _).trans h.1, h.2⟩
