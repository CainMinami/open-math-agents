import OMAStatements.S_arxiv_2312_15845_c2
import Mathlib

namespace P2312
open OMA.S_arxiv_2312_15845_c2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

lemma prox_var {L : ℝ} {h : E → ℝ} (hc : ConvexOn ℝ Set.univ h) {z p : E} (hp : IsProx L h z p) (u : E) :
    h p + L * inner ℝ (z - p) (u - p) ≤ h u := by
  have key : ∀ t : ℝ, 0 < t → t < 1 →
      h p + L * inner ℝ (z - p) (u - p) - h u ≤ t * (L / 2 * ‖u - p‖ ^ 2) := by
    intro t h0 h1
    have h2 := hp (p + t • (u - p))
    have h3 := hc.2 (Set.mem_univ p) (Set.mem_univ u) (show 0 ≤ 1 - t by linarith) h0.le (by ring)
    rw [show (1 - t) • p + t • u = p + t • (u - p) by module] at h3
    rw [show p + t • (u - p) - z = (p - z) + t • (u - p) by abel, norm_add_sq_real, norm_smul, mul_pow,
      inner_smul_right, Real.norm_eq_abs, sq_abs, ← neg_sub z p, inner_neg_left] at h2
    simp only [smul_eq_mul] at h3
    have h4 : t * (h p + L * inner ℝ (z - p) (u - p) - h u) ≤ t * (t * (L / 2 * ‖u - p‖ ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left h4 h0
  by_contra hne
  push Not at hne
  set d := h p + L * inner ℝ (z - p) (u - p) - h u with hd
  set B := L / 2 * ‖u - p‖ ^ 2
  have hd0 : 0 < d := by linarith
  have hB : 0 < |B| + 1 := by positivity
  have ht0 : 0 < min (1 / 2) (d / (2 * (|B| + 1))) := by positivity
  have h1 := key _ ht0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have h2 : min (1 / 2) (d / (2 * (|B| + 1))) * B ≤ d / 2 := by
    calc min (1 / 2) (d / (2 * (|B| + 1))) * B ≤ min (1 / 2) (d / (2 * (|B| + 1))) * (|B| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) ht0.le
      _ ≤ d / (2 * (|B| + 1)) * (|B| + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = d / 2 := by field_simp
  linarith

lemma prox_unique {L : ℝ} (hL : 0 < L) {h : E → ℝ} (hc : ConvexOn ℝ Set.univ h) {z p q : E} (hp : IsProx L h z p)
    (hq : IsProx L h z q) : p = q := by
  have h1 := prox_var hc hp q
  have h2 := prox_var hc hq p
  have h3 : inner ℝ (z - p) (q - p) + inner ℝ (z - q) (p - q) = ‖q - p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← neg_sub q p, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    congr 1; abel
  have h4 : L * ‖q - p‖ ^ 2 ≤ 0 := by rw [← h3]; linarith
  have h5 : ‖q - p‖ ^ 2 ≤ 0 := by
    by_contra h6; push Not at h6; linarith [mul_pos hL h6]
  have h7 : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p)]
  rw [norm_eq_zero, sub_eq_zero] at h7
  exact h7.symm

/-- three point inequality -/
lemma three {L : ℝ} (hL : 0 < L) {φ : E → ℝ} {G : E → E} (hφ : Smooth L φ G) {h : E → ℝ}
    (hc : ConvexOn ℝ Set.univ h) {y p : E} (hp : IsProx L h (y - (1 / L : ℝ) • G y) p) (u : E) :
    (φ p + h p) - (φ u + h u) ≤ L / 2 * (‖y - u‖ ^ 2 - ‖p - u‖ ^ 2) := by
  have h1 := prox_var hc hp u
  have h2 := (hφ p y).2
  have h3 := (hφ u y).1
  have h4 : L * inner ℝ (y - (1 / L : ℝ) • G y - p) (u - p) = L * inner ℝ (y - p) (u - p) - inner ℝ (G y) (u - p) := by
    rw [show y - (1 / L : ℝ) • G y - p = (y - p) - (1 / L : ℝ) • G y by abel, inner_sub_left, inner_smul_left]
    simp; field_simp
  have h5 : inner ℝ (G y) (u - p) = inner ℝ (G y) (u - y) - inner ℝ (G y) (p - y) := by
    rw [← inner_sub_right]; congr 1; abel
  have h6 : ‖y - u‖ ^ 2 = ‖p - y‖ ^ 2 + ‖p - u‖ ^ 2 - 2 * inner ℝ (y - p) (u - p) := by
    rw [show y - u = (y - p) - (u - p) by abel, norm_sub_sq_real, norm_sub_rev p y, norm_sub_rev p u]; ring
  rw [h4, h5] at h1
  rw [h6]; nlinarith

lemma rate {L : ℝ} (hL : 0 < L) {φ : E → ℝ} {G : E → E} (hφ : Smooth L φ G) {h : E → ℝ}
    (hc : ConvexOn ℝ Set.univ h) {x0 xs : E} {x y : ℕ → E} (hx0 : x 0 = x0) (hy0 : y 0 = x0)
    (hmin : ∀ u, φ xs + h xs ≤ φ u + h u)
    (hp : ∀ k, IsProx L h (y k - (1 / L : ℝ) • G (y k)) (x (k + 1)))
    (hy : ∀ k : ℕ, y (k + 1) = x (k + 1) + (k / (k + 3) : ℝ) • (x (k + 1) - x k)) (k : ℕ) :
    ((k : ℝ) + 2) ^ 2 / 4 * ((φ (x (k + 1)) + h (x (k + 1))) - (φ xs + h xs)) +
      L / 2 * ‖x (k + 1) + (k / 2 : ℝ) • (x (k + 1) - x k) - xs‖ ^ 2 ≤ L / 2 * ‖x0 - xs‖ ^ 2 := by
  have hcφ : ∀ (a b : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
      φ ((1 - t) • a + t • b) + h ((1 - t) • a + t • b) ≤ (1 - t) * (φ a + h a) + t * (φ b + h b) := by
    intro a b t h0 h1
    have h2 := hc.2 (Set.mem_univ a) (Set.mem_univ b) (show 0 ≤ 1 - t by linarith) h0 (by ring)
    simp only [smul_eq_mul] at h2
    set c := (1 - t) • a + t • b
    have h3 := (hφ a c).1
    have h4 := (hφ b c).1
    have h5 : (1 - t) * inner ℝ (G c) (a - c) + t * inner ℝ (G c) (b - c) = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right]
      rw [show (1 - t) • (a - c) + t • (b - c) = ((1 - t) • a + t • b) - c by module]
      simp [c]
    have h6 := mul_nonneg (show 0 ≤ 1 - t by linarith) h3
    have h7 := mul_nonneg h0 h4
    nlinarith
  have stepk : ∀ k : ℕ, ((k : ℝ) + 2) ^ 2 / 4 * ((φ (x (k + 1)) + h (x (k + 1))) - (φ xs + h xs)) +
      L / 2 * ‖x (k + 1) + (k / 2 : ℝ) • (x (k + 1) - x k) - xs‖ ^ 2 ≤
      ((k : ℝ) + 2) * k / 4 * ((φ (x k) + h (x k)) - (φ xs + h xs)) +
      L / 2 * ‖(((k : ℝ) + 2) / 2) • y k - (k / 2 : ℝ) • x k - xs‖ ^ 2 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have ht1 : 2 / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hk]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    set t : ℝ := 2 / ((k : ℝ) + 2) with ht
    have h1 := three hL hφ hc (hp k) ((1 - t) • x k + t • xs)
    have h2 := hcφ (x k) xs t (by positivity) ht1
    have e : ∀ v : E, ((k : ℝ) + 2) ^ 2 / 4 * ‖v - ((1 - t) • x k + t • xs)‖ ^ 2 =
        ‖(((k : ℝ) + 2) / 2) • v - (k / 2 : ℝ) • x k - xs‖ ^ 2 := by
      intro v
      have : (((k : ℝ) + 2) / 2) • v - (k / 2 : ℝ) • x k - xs =
          (((k : ℝ) + 2) / 2) • (v - ((1 - t) • x k + t • xs)) := by
        rw [smul_sub, smul_add, smul_smul, smul_smul, show ((k : ℝ) + 2) / 2 * (1 - t) = k / 2 by rw [ht]; field_simp; ring,
          show ((k : ℝ) + 2) / 2 * t = 1 by rw [ht]; field_simp, one_smul]
        abel
      rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have e1 := e (y k)
    have e2 := e (x (k + 1))
    rw [show (((k : ℝ) + 2) / 2) • x (k + 1) - (k / 2 : ℝ) • x k - xs =
      x (k + 1) + (k / 2 : ℝ) • (x (k + 1) - x k) - xs by module] at e2
    rw [← e1, ← e2]
    have h3 : (φ (x (k + 1)) + h (x (k + 1))) - ((1 - t) * (φ (x k) + h (x k)) + t * (φ xs + h xs)) ≤
        L / 2 * (‖y k - ((1 - t) • x k + t • xs)‖ ^ 2 - ‖x (k + 1) - ((1 - t) • x k + t • xs)‖ ^ 2) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ((k : ℝ) + 2) ^ 2 / 4 by positivity)
    have h5 : ((k : ℝ) + 2) ^ 2 / 4 * ((φ (x (k + 1)) + h (x (k + 1))) -
        ((1 - t) * (φ (x k) + h (x k)) + t * (φ xs + h xs))) =
        ((k : ℝ) + 2) ^ 2 / 4 * ((φ (x (k + 1)) + h (x (k + 1))) - (φ xs + h xs)) -
        ((k : ℝ) + 2) * k / 4 * ((φ (x k) + h (x k)) - (φ xs + h xs)) := by
      rw [ht]; field_simp; ring
    rw [h5] at h4
    linarith
  induction k with
  | zero =>
    have h1 := stepk 0
    simpa [hx0, hy0] using h1
  | succ k ih =>
    have h1 := stepk (k + 1)
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have e : ((((k + 1 : ℕ) : ℝ) + 2) / 2) • y (k + 1) - (((k + 1 : ℕ) : ℝ) / 2) • x (k + 1) - xs =
        x (k + 1) + (k / 2 : ℝ) • (x (k + 1) - x k) - xs := by
      rw [hy k, smul_add, smul_smul, show (((k + 1 : ℕ) : ℝ) + 2) / 2 * (k / (k + 3)) = k / 2 by
        push_cast; field_simp; ring]
      push_cast; module
    rw [e] at h1
    have h2 := hmin (x (k + 1))
    have h3 : (((k + 1 : ℕ) : ℝ) + 2) * ((k + 1 : ℕ) : ℝ) / 4 * ((φ (x (k + 1)) + h (x (k + 1))) - (φ xs + h xs)) ≤
        ((k : ℝ) + 2) ^ 2 / 4 * ((φ (x (k + 1)) + h (x (k + 1))) - (φ xs + h xs)) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      push_cast; nlinarith
    linarith

lemma avg_smooth {L : ℝ} (hm : 0 < m) {f : Fin m → E → ℝ} {g : Fin m → E → E} (h : ∀ i, Smooth L (f i) (g i)) :
    Smooth L (fun x => (1 / m : ℝ) * ∑ i, f i x) (fun x => (1 / m : ℝ) • ∑ i, g i x) := by
  intro x y
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (1 / m : ℝ) * ∑ i, f i x - (1 / m : ℝ) * ∑ i, f i y - inner ℝ ((1 / m : ℝ) • ∑ i, g i y) (x - y) =
      (1 / m : ℝ) * ∑ i, (f i x - f i y - inner ℝ (g i y) (x - y)) := by
    rw [inner_smul_left, sum_inner, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp; ring
  simp only
  rw [e]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (h i x y).1)
  · calc (1 / m : ℝ) * ∑ i, (f i x - f i y - inner ℝ (g i y) (x - y)) ≤ (1 / m : ℝ) * ∑ i : Fin m, L / 2 * ‖x - y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i x y).2) (by positivity)
      _ = _ := by simp; field_simp

end P2312

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845_c2.main := by
  intro E _ _ m L f g h x0 xs X Y hL hf hc hmin hR
  have hcons : ∀ k, (∀ i j, X k i = X k j) ∧ ∀ i j, Y k i = Y k j := by
    intro k
    induction k with
    | zero => exact ⟨fun i j => (hR i).1.trans (hR j).1.symm, fun i j => (hR i).2.1.trans (hR j).2.1.symm⟩
    | succ k ih =>
      have h1 : ∀ i j, X (k + 1) i = X (k + 1) j := by
        intro i j
        have h2 := ((hR i).2.2 k).1
        rw [ih.2 i j] at h2
        exact P2312.prox_unique hL hc h2 ((hR j).2.2 k).1
      refine ⟨h1, fun i j => ?_⟩
      rw [((hR i).2.2 k).2, ((hR j).2.2 k).2, h1 i j, ih.1 i j]
  refine ⟨fun k => (hcons k).1, fun k i hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hm : 0 < m := i.pos
  have h1 := P2312.rate hL (P2312.avg_smooth hm hf) hc (x := fun k => X k i) (y := fun k => Y k i) (xs := xs)
    (hR i).1 (hR i).2.1 hmin (fun k => by
      have h2 := ((hR i).2.2 k).1
      rwa [Finset.sum_congr rfl fun j _ => by rw [(hcons k).2 j i]] at h2) (fun k => ((hR i).2.2 k).2) k
  have h3 : 0 ≤ L / 2 * ‖X (k + 1) i + (k / 2 : ℝ) • (X (k + 1) i - X k i) - xs‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  unfold OMA.S_arxiv_2312_15845_c2.obj
  push_cast
  nlinarith
