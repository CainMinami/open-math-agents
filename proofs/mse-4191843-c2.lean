import OMAStatements.S_mse_4191843_c2
import Mathlib

/-!
Proof of mse-4191843-c2. The isosceles case is singled out in the answer by sirous
(https://math.stackexchange.com/a/4193239), which gives a figure and no argument; the argument below is our own.

Idea. Put D at the origin and the axis of symmetry on the y-axis. Inversion at D turns the three circumscribed circles
into the side lines of a triangle A' B' C' and each inscribed circle into a circle again, so each orange point is
the smaller root of an explicit quadratic equation along a side line. By symmetry, the six points are concyclic as
soon as the two products of distances from B' along the lines B'A' and B'C' agree. After multiplication by a
positive factor the difference of these products is a continuous function G of the position of D on the closed
altitude; it is positive at the foot of the altitude and negative at the apex, so it vanishes strictly inside.
-/

open EuclideanGeometry OMA.S_mse_4191843_c2

namespace SixPt

/-- The point with coordinates `x, y` in the frame `D; e1, e2`. -/
noncomputable def ph (D e1 e2 : Plane) (x y : ℝ) : Plane := D + x • e1 + y • e2

/-- `e1, e2` are orthogonal of the same length `s`. -/
structure Fr (e1 e2 : Plane) (s : ℝ) : Prop where
  hs : 0 < s
  h1 : inner ℝ e1 e1 = s ^ 2
  h2 : inner ℝ e2 e2 = s ^ 2
  h12 : inner ℝ e1 e2 = 0

lemma Fr.neg {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) : Fr (-e1) e2 s :=
  ⟨fr.hs, by simpa using fr.h1, fr.h2, by simpa using fr.h12⟩

lemma ph_neg (D e1 e2 : Plane) (x y : ℝ) : ph D (-e1) e2 x y = ph D e1 e2 (-x) y := by
  simp [ph]

lemma inner_fr {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (x y x' y' : ℝ) :
    inner ℝ (x • e1 + y • e2) (x' • e1 + y' • e2) = s ^ 2 * (x * x' + y * y') := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact fr.h12
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    fr.h1, fr.h2, fr.h12, h21]
  ring

lemma ph_sub (D e1 e2 : Plane) (x y x' y' : ℝ) :
    ph D e1 e2 x y - ph D e1 e2 x' y' = (x - x') • e1 + (y - y') • e2 := by
  simp only [ph, sub_smul]; abel

lemma dist_sq_ph {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) (x y x' y' : ℝ) :
    dist (ph D e1 e2 x y) (ph D e1 e2 x' y') ^ 2 = s ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ph_sub, inner_fr fr]; ring

lemma dist_lt_ph {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {x y x' y' z w : ℝ}
    (h : (x - z) ^ 2 + (y - w) ^ 2 < (x' - z) ^ 2 + (y' - w) ^ 2) :
    dist (ph D e1 e2 x y) (ph D e1 e2 z w) < dist (ph D e1 e2 x' y') (ph D e1 e2 z w) := by
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [dist_sq_ph fr, dist_sq_ph fr]
  exact mul_lt_mul_of_pos_left h (pow_pos fr.hs 2)

lemma dist_eq_ph {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {x y x' y' z w : ℝ}
    (h : (x - z) ^ 2 + (y - w) ^ 2 = (x - x') ^ 2 + (y - y') ^ 2) :
    dist (ph D e1 e2 x y) (ph D e1 e2 z w) = dist (ph D e1 e2 x y) (ph D e1 e2 x' y') := by
  have := fr.hs
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_ph fr, dist_sq_ph fr, h]

lemma ph_inj {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) (x y x' y' : ℝ) :
    ph D e1 e2 x y = ph D e1 e2 x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have h0 := dist_sq_ph fr D x y x' y'
    rw [h, dist_self] at h0
    have hs := pow_pos fr.hs 2
    have h1 : (x - x') ^ 2 + (y - y') ^ 2 = 0 := by
      rcases mul_eq_zero.1 (show s ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) = 0 by rw [← h0]; ring) with h | h
      · exact absurd h hs.ne'
      · exact h
    constructor <;> nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]
  · rintro ⟨rfl, rfl⟩; rfl

lemma mem_ph {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {x y c1 c2 r : ℝ} (hr : 0 ≤ r)
    (h : (x - c1) ^ 2 + (y - c2) ^ 2 = r ^ 2) :
    ph D e1 e2 x y ∈ (⟨ph D e1 e2 c1 c2, s * r⟩ : Sphere Plane) := by
  rw [EuclideanGeometry.mem_sphere]
  have := fr.hs
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_ph fr, h]
  ring

lemma tangent_ph {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {x1 x2 y1 y2 c1 c2 r : ℝ}
    (hr : 0 ≤ r) (t : ℝ)
    (h : (x1 + t * (y1 - x1) - c1) ^ 2 + (x2 + t * (y2 - x2) - c2) ^ 2 = r ^ 2)
    (h' : (x1 + t * (y1 - x1) - c1) * (y1 - x1) + (x2 + t * (y2 - x2) - c2) * (y2 - x2) = 0) :
    (⟨ph D e1 e2 c1 c2, s * r⟩ : Sphere Plane).IsTangent
      line[ℝ, ph D e1 e2 x1 x2, ph D e1 e2 y1 y2] := by
  have key : ∀ t : ℝ, AffineMap.lineMap (ph D e1 e2 x1 x2) (ph D e1 e2 y1 y2) t =
      ph D e1 e2 (x1 + t * (y1 - x1)) (x2 + t * (y2 - x2)) := by
    intro t
    rw [AffineMap.lineMap_apply, vsub_eq_sub, ph_sub, vadd_eq_add]
    simp only [ph]; module
  refine ⟨ph D e1 e2 (x1 + t * (y1 - x1)) (x2 + t * (y2 - x2)), mem_ph fr D hr h, ?_, ?_⟩
  · rw [← key]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · intro z hz
    obtain ⟨w, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hz
    rw [Sphere.mem_orthRadius_iff_inner_left, key]
    simp only [vsub_eq_sub, ph_sub]
    rw [inner_fr fr]
    have : (x1 + w * (y1 - x1) - (x1 + t * (y1 - x1))) * (x1 + t * (y1 - x1) - c1) +
      (x2 + w * (y2 - x2) - (x2 + t * (y2 - x2))) * (x2 + t * (y2 - x2) - c2) = 0 := by
      linear_combination (w - t) * h'
    rw [this, mul_zero]

lemma inside_ph (D e1 e2 : Plane) {c1 c2 x1 x2 y1 y2 z1 z2 : ℝ} (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : x + y + z = 1) (h1 : c1 = x * x1 + y * y1 + z * z1)
    (h2 : c2 = x * x2 + y * y2 + z * z2) :
    StrictlyInside (ph D e1 e2 c1 c2) (ph D e1 e2 x1 x2) (ph D e1 e2 y1 y2) (ph D e1 e2 z1 z2) := by
  refine ⟨x, y, z, hx, hy, hz, h, ?_⟩
  have hz' : z = 1 - x - y := by linarith
  subst hz' h1 h2
  simp only [ph]; module

lemma incircle_swap {t : Sphere Plane} {X Y Z : Plane} (h : IsIncircle t X Y Z) : IsIncircle t Y X Z := by
  obtain ⟨h0, ⟨x, y, z, hx, hy, hz, hs, he⟩, h1, h2, h3⟩ := h
  refine ⟨h0, ⟨y, x, z, hy, hx, hz, by linarith, by rw [he]; abel⟩, ?_, ?_, ?_⟩
  · rwa [Set.pair_comm]
  · rwa [Set.pair_comm]
  · rwa [Set.pair_comm]

lemma inv_on {u v s1 s2 : ℝ} (h : 2 * (s1 * u + s2 * v) = 1) :
    0 < u ^ 2 + v ^ 2 ∧ (u / (u ^ 2 + v ^ 2) - s1) ^ 2 + (v / (u ^ 2 + v ^ 2) - s2) ^ 2 = s1 ^ 2 + s2 ^ 2 := by
  have hn : 0 < u ^ 2 + v ^ 2 := by
    by_contra hcon
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    subst hu hv; simp at h
  refine ⟨hn, ?_⟩
  have hn' := hn.ne'
  field_simp
  linear_combination (-(u ^ 2 + v ^ 2)) * h

lemma inv_in {u v c1 c2 r : ℝ} (hn : 0 < u ^ 2 + v ^ 2)
    (h : 1 - 2 * (c1 * u + c2 * v) + (c1 ^ 2 + c2 ^ 2 - r ^ 2) * (u ^ 2 + v ^ 2) = 0) :
    (u / (u ^ 2 + v ^ 2) - c1) ^ 2 + (v / (u ^ 2 + v ^ 2) - c2) ^ 2 = r ^ 2 := by
  have hn' := hn.ne'
  field_simp
  linear_combination (u ^ 2 + v ^ 2) * h

lemma inv_dist {N y1 y2 f1 f2 p : ℝ} (hN : N = y1 ^ 2 + y2 ^ 2) (hN0 : 0 < N)
    (hn : 0 < (y1 / N + p * f1) ^ 2 + (y2 / N + p * f2) ^ 2) :
    ((y1 / N + p * f1) / ((y1 / N + p * f1) ^ 2 + (y2 / N + p * f2) ^ 2) - y1) ^ 2 +
    ((y2 / N + p * f2) / ((y1 / N + p * f1) ^ 2 + (y2 / N + p * f2) ^ 2) - y2) ^ 2 =
      N * (f1 ^ 2 + f2 ^ 2) * (p ^ 2 / ((y1 / N + p * f1) ^ 2 + (y2 / N + p * f2) ^ 2)) := by
  have e : ∀ u v n : ℝ, n = u ^ 2 + v ^ 2 → 0 < n →
      (u / n - y1) ^ 2 + (v / n - y2) ^ 2 = (1 - 2 * (u * y1 + v * y2) + n * N) / n := by
    intro u v n h h0
    have := h0.ne'
    field_simp
    rw [hN]
    linear_combination (-1 : ℝ) * h
  rw [e _ _ _ rfl hn, mul_div_assoc', div_left_inj' hn.ne']
  have h1 : (y1 / N) ^ 2 + (y2 / N) ^ 2 = 1 / N := by
    field_simp; rw [hN]
  have h2 : y1 / N * y1 + y2 / N * y2 = 1 := by
    field_simp; rw [hN]
  have h3 : y1 / N * N = y1 := by field_simp
  have h4 : y2 / N * N = y2 := by field_simp
  have h5 : 1 / N * N = 1 := by field_simp
  linear_combination (-2 : ℝ) * h2 + N * h1 + 2 * p * f1 * h3 + 2 * p * f2 * h4 + h5

lemma crossing {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D Z : Plane)
    {x1 x2 y1 y2 s1 s2 c1 c2 r f1 f2 p q N : ℝ}
    (hN : N = y1 ^ 2 + y2 ^ 2) (hN0 : 0 < N)
    (hx : x1 ^ 2 + x2 ^ 2 = 2 * (s1 * x1 + s2 * x2)) (hy : N = 2 * (s1 * y1 + s2 * y2))
    (hf : s1 * f1 + s2 * f2 = 0) (hyf : 0 < y1 * f1 + y2 * f2) (hp : 0 < p) (hpq : p < q)
    (hr : 0 ≤ r) (hin : IsIncircle ⟨ph D e1 e2 c1 c2, s * r⟩ (ph D e1 e2 y1 y2) Z D)
    (hrt : ∀ τ : ℝ, τ = p ∨ τ = q → 1 - 2 * (c1 * (y1 / N + τ * f1) + c2 * (y2 / N + τ * f2)) +
      (c1 ^ 2 + c2 ^ 2 - r ^ 2) * ((y1 / N + τ * f1) ^ 2 + (y2 / N + τ * f2) ^ 2) = 0) :
    IsFirstCrossing (ph D e1 e2 x1 x2) (ph D e1 e2 y1 y2) Z D
      (ph D e1 e2 ((y1 / N + p * f1) / ((y1 / N + p * f1) ^ 2 + (y2 / N + p * f2) ^ 2))
        ((y2 / N + p * f2) / ((y1 / N + p * f1) ^ 2 + (y2 / N + p * f2) ^ 2))) := by
  have hl : ∀ τ : ℝ, 2 * (s1 * (y1 / N + τ * f1) + s2 * (y2 / N + τ * f2)) = 1 := by
    intro τ
    have : (s1 * y1 + s2 * y2) / N = 1 / 2 := by
      rw [div_eq_iff hN0.ne']; linarith
    have h2 : s1 * (y1 / N) + s2 * (y2 / N) = 1 / 2 := by rw [← this]; ring
    linear_combination 2 * h2 + 2 * τ * hf
  have hD : D = ph D e1 e2 0 0 := by simp [ph]
  have hsq : (√(s1 ^ 2 + s2 ^ 2)) ^ 2 = s1 ^ 2 + s2 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hnp, hsp⟩ := inv_on (hl p)
  obtain ⟨hnq, hsq'⟩ := inv_on (hl q)
  refine ⟨⟨ph D e1 e2 s1 s2, s * √(s1 ^ 2 + s2 ^ 2)⟩, ⟨ph D e1 e2 c1 c2, s * r⟩, ⟨?_, ?_, ?_⟩, hin, ?_, ?_,
    ph D e1 e2 ((y1 / N + q * f1) / ((y1 / N + q * f1) ^ 2 + (y2 / N + q * f2) ^ 2))
        ((y2 / N + q * f2) / ((y1 / N + q * f1) ^ 2 + (y2 / N + q * f2) ^ 2)), ?_, ?_, ?_⟩
  · exact mem_ph fr D (Real.sqrt_nonneg _) (by rw [hsq]; linarith)
  · exact mem_ph fr D (Real.sqrt_nonneg _) (by rw [hsq]; linarith)
  · rw [hD]
    have := mem_ph fr D (x := 0) (y := 0) (c1 := s1) (c2 := s2) (Real.sqrt_nonneg (s1 ^ 2 + s2 ^ 2)) (by rw [hsq]; ring)
    rw [← hD]; rwa [← hD] at this
  · exact mem_ph fr D (Real.sqrt_nonneg _) (by rw [hsq]; exact hsp)
  · exact mem_ph fr D hr (inv_in hnp (hrt p (Or.inl rfl)))
  · exact mem_ph fr D (Real.sqrt_nonneg _) (by rw [hsq]; exact hsq')
  · exact mem_ph fr D hr (inv_in hnq (hrt q (Or.inr rfl)))
  · apply dist_lt_ph fr
    rw [inv_dist hN hN0 hnp, inv_dist hN hN0 hnq]
    have hff : 0 < f1 ^ 2 + f2 ^ 2 := by
      by_contra hcon
      have q1 := sq_nonneg f1
      have q2 := sq_nonneg f2
      have hu : f1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
      have hv : f2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
      subst hu hv; simp at hyf
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [div_lt_div_iff₀ hnp hnq]
    have ex : ∀ τ : ℝ, (y1 / N + τ * f1) ^ 2 + (y2 / N + τ * f2) ^ 2 =
        1 / N + 2 * τ * ((y1 * f1 + y2 * f2) / N) + τ ^ 2 * (f1 ^ 2 + f2 ^ 2) := by
      intro τ
      have h1 : (y1 / N) ^ 2 + (y2 / N) ^ 2 = 1 / N := by
        field_simp; rw [hN]
      linear_combination h1
    rw [ex, ex]
    have g1 : 0 < 1 / N := by positivity
    have g2 : 0 < (y1 * f1 + y2 * f2) / N := by positivity
    have hq : 0 < q := hp.trans hpq
    have g3 : 0 < (q - p) * (q + p) * (1 / N) := by
      have := sub_pos.2 hpq
      positivity
    have g4 : 0 < (q - p) * (2 * p * q * ((y1 * f1 + y2 * f2) / N)) := by
      have := sub_pos.2 hpq
      positivity
    have g5 : q ^ 2 * (1 / N + 2 * p * ((y1 * f1 + y2 * f2) / N) + p ^ 2 * (f1 ^ 2 + f2 ^ 2)) -
        p ^ 2 * (1 / N + 2 * q * ((y1 * f1 + y2 * f2) / N) + q ^ 2 * (f1 ^ 2 + f2 ^ 2)) =
        (q - p) * (q + p) * (1 / N) + (q - p) * (2 * p * q * ((y1 * f1 + y2 * f2) / N)) := by ring
    linarith

end SixPt

namespace SixPt

/-- smaller root -/
noncomputable def lo (m u : ℝ) : ℝ := m - √(m ^ 2 - u ^ 2)
/-- larger root -/
noncomputable def hi (m u : ℝ) : ℝ := m + √(m ^ 2 - u ^ 2)

lemma lo_nonneg {m u : ℝ} (hm : 0 ≤ m) : 0 ≤ lo m u := by
  unfold lo
  have : √(m ^ 2 - u ^ 2) ≤ m := by
    rw [Real.sqrt_le_left hm]; nlinarith [sq_nonneg u]
  linarith

lemma lo_pos {m u : ℝ} (hm : 0 < m) (hu : 0 < u) : 0 < lo m u := by
  unfold lo
  have : √(m ^ 2 - u ^ 2) < m := by
    rw [Real.sqrt_lt' hm]; nlinarith [pow_pos hu 2]
  linarith

lemma lo_lt_hi {m u : ℝ} (hu : 0 < u) (hm : u < m) : lo m u < hi m u := by
  unfold lo hi
  have : 0 < √(m ^ 2 - u ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  linarith

lemma lohi_root {m u : ℝ} (hu : 0 < u) (hm : u < m) (τ : ℝ) (h : τ = lo m u ∨ τ = hi m u) :
    τ ^ 2 - 2 * m * τ + u ^ 2 = 0 := by
  have : √(m ^ 2 - u ^ 2) ^ 2 = m ^ 2 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  rcases h with rfl | rfl
  · unfold lo; linear_combination this
  · unfold hi; linear_combination this

/-- auxiliary quantity -/
noncomputable def m2 (a b d l : ℝ) : ℝ := (b + d) * ((a + b + l) * (b + d)) - a / b ^ 2
/-- auxiliary quantity -/
noncomputable def u2 (a b d l : ℝ) : ℝ := (a + b + l) * (b + d) - a / b
/-- auxiliary quantity -/
noncomputable def m3 (a b d l : ℝ) : ℝ :=
  (a * ((a + b + l) * (b + d)) * (b + d) + ((a + b + l) * (b + d) - 1) * (b ^ 2 + a * d)) / (l * b)
/-- auxiliary quantity -/
noncomputable def u3 (a b d l : ℝ) : ℝ := (a + b + l) * (b + d) - 1
/-- auxiliary quantity -/
noncomputable def W (a b d : ℝ) : ℝ := (a + d) * d + b + √(1 + 2 * (a + d) * d * b)
/-- auxiliary quantity -/
noncomputable def W' (a b d : ℝ) : ℝ := (a + d) * d + b - √(1 + 2 * (a + d) * d * b)
/-- the function whose zero gives the special point -/
noncomputable def G (a b d l : ℝ) : ℝ :=
  l * (b + 1) / b * a * (l / b + lo (m3 a b d l) (u3 a b d l)) -
    d * lo (m2 a b d l) (u2 a b d l) * (2 * a / b ^ 2 + lo (m2 a b d l) (u2 a b d l)) * W a b d

lemma exists_zero (h : ℝ) (hh : 0 < h) : ∃ a b d l : ℝ, 0 < a ∧ 1 < b ∧ 0 < d ∧ 1 < l ∧ a + d = h ∧
    b ^ 2 = 1 + d ^ 2 ∧ l ^ 2 = 1 + h ^ 2 ∧ G a b d l = 0 := by
  have hl2 : √(1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hl : 1 < √(1 + h ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [pow_pos hh 2]
  generalize √(1 + h ^ 2) = l at hl hl2
  have hl0 : 0 < l := by linarith
  have hb : ∀ d : ℝ, 0 < √(1 + d ^ 2) := fun d => Real.sqrt_pos.2 (by positivity)
  have hcont : Continuous (fun d : ℝ => G (h - d) (√(1 + d ^ 2)) d l) := by
    unfold G lo m2 u2 m3 u3 W
    have h1 : ∀ d : ℝ, √(1 + d ^ 2) ≠ 0 := fun d => (hb d).ne'
    have h2 : ∀ d : ℝ, √(1 + d ^ 2) ^ 2 ≠ 0 := fun d => pow_ne_zero 2 (h1 d)
    have h3 : ∀ d : ℝ, l * √(1 + d ^ 2) ≠ 0 := fun d => mul_ne_zero hl0.ne' (h1 d)
    have c1 : Continuous (fun d : ℝ => √(1 + d ^ 2)) := by fun_prop
    have c2 : Continuous (fun d : ℝ => (h - d) / √(1 + d ^ 2)) := by fun_prop (disch := assumption)
    fun_prop (disch := assumption)
  have h0 : 0 < G (h - 0) (√(1 + (0:ℝ) ^ 2)) 0 l := by
    have e1 : √(1 + (0:ℝ) ^ 2) = 1 := by norm_num
    rw [e1]
    unfold G
    have : 0 ≤ lo (m3 (h - 0) 1 0 l) (u3 (h - 0) 1 0 l) := by
      apply lo_nonneg
      unfold m3
      have : 0 ≤ (h - 0 + 1 + l) * (1 + 0) - 1 := by nlinarith
      have h4 : 0 < h - 0 := by linarith
      positivity
    have h4 : 0 < h - 0 := by linarith
    have : 0 < l * (1 + 1) / 1 * (h - 0) * (l / 1 + lo (m3 (h - 0) 1 0 l) (u3 (h - 0) 1 0 l)) := by positivity
    linarith
  have h1 : G (h - h) (√(1 + h ^ 2)) h l < 0 := by
    have hbh := hb h
    unfold G
    generalize √(1 + h ^ 2) = b at hbh
    have hm : 0 < m2 (h - h) b h l := by
      unfold m2; simp only [sub_self, zero_div, sub_zero, zero_add]; positivity
    have hu : 0 < u2 (h - h) b h l := by
      unfold u2; simp only [sub_self, zero_div, sub_zero, zero_add]; positivity
    have hlo := lo_pos hm hu
    have hW : 0 < W (h - h) b h := by
      unfold W; simp only [sub_self, zero_add]; positivity
    have : 0 < h * lo (m2 (h - h) b h l) (u2 (h - h) b h l) * (2 * (h - h) / b ^ 2 + lo (m2 (h - h) b h l) (u2 (h - h) b h l)) * W (h - h) b h := by
      have e : 2 * (h - h) / b ^ 2 = 0 := by simp
      rw [e]; positivity
    have e : l * (b + 1) / b * (h - h) * (l / b + lo (m3 (h - h) b h l) (u3 (h - h) b h l)) = 0 := by simp
    linarith
  obtain ⟨d, ⟨hd0, hdh⟩, hd⟩ := intermediate_value_Ioo' hh.le hcont.continuousOn ⟨h1, h0⟩
  refine ⟨h - d, √(1 + d ^ 2), d, l, by linarith, ?_, hd0, hl, by ring, Real.sq_sqrt (by positivity), hl2, hd⟩
  rw [Real.lt_sqrt (by norm_num)]; nlinarith [pow_pos hd0 2]

/-- Algebra at the two ends: the root conditions. -/
lemma rootK {a b d l q : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hl : 0 < l) (hbd : b ^ 2 = 1 + d ^ 2)
    (hq : q ^ 2 - 2 * m2 a b d l * q + u2 a b d l ^ 2 = 0) :
    1 - 2 * ((-a / (a + b + l)) * (-1 / b ^ 2 + q / a * (-1)) + (a * (b - d) / (a + b + l)) * (-d / b ^ 2 + q / a * 0)) +
      ((-a / (a + b + l)) ^ 2 + (a * (b - d) / (a + b + l)) ^ 2 - (a / (a + b + l)) ^ 2) *
        ((-1 / b ^ 2 + q / a * (-1)) ^ 2 + (-d / b ^ 2 + q / a * 0) ^ 2) = 0 := by
  unfold m2 u2 at hq
  have hS : 0 < a + b + l := by positivity
  field_simp at hq ⊢
  linear_combination b ^ 2 * (b - d) ^ 2 * hq + (-a^2*b^6 + a^2*b^4*d^2 + a^2*b^4 - 2*a^2*b^3*d + a^2*b^2 + 2*a^2*b*d - a^2*d^2 - 2*a*b^7 - 2*a*b^6*l + 2*a*b^6*q + 2*a*b^5*d^2 + 2*a*b^4*d^2*l - 2*a*b^4*d^2*q - 2*a*b^4*d + 2*a*b^4*q - 2*a*b^3*d*l + 2*a*b^3 + 2*a*b^2*l - b^8 - 2*b^7*l + 2*b^7*q + b^6*d^2 - b^6*l^2 + 2*b^6*l*q - b^6 + 2*b^5*d^2*l - 2*b^5*d^2*q - 2*b^5*l + 2*b^5*q + b^4*d^2*l^2 - 2*b^4*d^2*l*q - b^4*l^2 + 2*b^4*l*q) * hbd

lemma rootP {a b d l q : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hl : 0 < l) (hbd : b ^ 2 = 1 + d ^ 2)
    (hld : l ^ 2 = a ^ 2 + b ^ 2 + 2 * a * d)
    (hq : q ^ 2 - 2 * m3 a b d l * q + u3 a b d l ^ 2 = 0) :
    1 - 2 * ((-a / (a + b + l)) * (0 / a ^ 2 + q / (a * b * l) * (-a)) + (a * (b - d) / (a + b + l)) * (a / a ^ 2 + q / (a * b * l) * (b ^ 2 + a * d))) +
      ((-a / (a + b + l)) ^ 2 + (a * (b - d) / (a + b + l)) ^ 2 - (a / (a + b + l)) ^ 2) *
        ((0 / a ^ 2 + q / (a * b * l) * (-a)) ^ 2 + (a / a ^ 2 + q / (a * b * l) * (b ^ 2 + a * d)) ^ 2) = 0 := by
  unfold m3 u3 at hq
  have hS : 0 < a + b + l := by positivity
  field_simp at hq ⊢
  linear_combination a ^ 2 * b * l * (b - d) ^ 2 * hq + (-a^4*b^4*l^2 + 2*a^4*b^3*l*q + a^4*b^2*d^2*l^2 + 2*a^4*b^2*d*l*q - a^4*b^2*l^2 - 4*a^4*b*d^2*l*q + 2*a^4*b*l*q + a^4*d^2*q^2 + a^4*q^2 - 2*a^3*b^5*l^2 - 2*a^3*b^4*l^3 + 4*a^3*b^4*l*q + 2*a^3*b^3*d^2*l^2 + 2*a^3*b^3*l^2*q + 2*a^3*b^2*d^2*l^3 - 4*a^3*b^2*d^2*l*q + 2*a^3*b^2*d*l^2*q - 2*a^3*b^2*d*l^2 + 2*a^3*b^2*d*q^2 - 2*a^3*b^2*l^3 + 2*a^3*b^2*l*q - 4*a^3*b*d^2*l^2*q - 4*a^3*b*d^2*q^2 + 2*a^3*b*l^2*q + 4*a^3*d^3*q^2 + 2*a^3*d*q^2 - a^2*b^6*l^2 - 2*a^2*b^5*l^3 + 2*a^2*b^5*l*q + a^2*b^4*d^2*l^2 - 2*a^2*b^4*d*l*q - a^2*b^4*l^4 + 2*a^2*b^4*l^2*q + a^2*b^4*l^2 + a^2*b^4*q^2 + 2*a^2*b^3*d^2*l^3 - 2*a^2*b^3*d*l^2*q - 2*a^2*b^3*d*l^2 - 2*a^2*b^3*d*q^2 + a^2*b^2*d^2*l^4 + 2*a^2*b^2*d^2*q^2 - 2*a^2*b^2*d*l^3 - a^2*b^2*l^4 - a^2*b^2*l^2*q^2 + a^2*b^2*q^2 + 2*a^2*b*d*l^2*q^2 - 2*a^2*d^2*l^2*q^2 - a^2*l^2*q^2 ) * hbd + ( 2*a^2*b*d^3*q^2 + 2*a^2*b*d*q^2 - 2*a^2*d^4*q^2 - 3*a^2*d^2*q^2 - a^2*q^2) * hld

lemma rootL {a b d V : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hV : V ≠ 0) (hbd : b ^ 2 = 1 + d ^ 2)
    (hq : V ^ 2 - 2 * ((a + d) * d + b) * V + (1 + (a + d) ^ 2) * d ^ 2 = 0) :
    1 - 2 * (0 * (-1 / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-a)) + (-d * b / (1 + b)) * (-d / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-(b ^ 2 + a * d)))) +
      (0 ^ 2 + (-d * b / (1 + b)) ^ 2 - (d / (1 + b)) ^ 2) *
        ((-1 / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-a)) ^ 2 + (-d / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-(b ^ 2 + a * d))) ^ 2) = 0 := by
  field_simp at hq ⊢
  linear_combination d ^ 2 * b ^ 2 * (1 + b) ^ 2 * hq + (V^2*b^4*d^2 + 2*V^2*b^3*d^2 - V^2*b^2*d^4 + V^2*b^2*d^2 + V^2*d^4 - 2*V*a*b^3*d^3 - 2*V*a*b^2*d^3 + 2*V*a*b*d^3 + 2*V*a*d^3 - 2*V*b^5*d^2 - 4*V*b^4*d^2 - 2*V*b^3*d^2 + a^2*b^2*d^2 + 2*a^2*b*d^2 + a^2*d^2 + 2*a*b^4*d^3 + 4*a*b^3*d^3 + 2*a*b^2*d^3 + b^6*d^2 + 2*b^5*d^2 + b^4*d^4 + b^4*d^2 + 2*b^3*d^4 + b^2*d^4) * hbd

end SixPt

namespace SixPt

lemma incircle1 {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {a b d l : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hd : 0 < d) (hl : 0 < l) (hbd : b ^ 2 = 1 + d ^ 2) (hld : l ^ 2 = a ^ 2 + b ^ 2 + 2 * a * d) :
    IsIncircle ⟨ph D e1 e2 (-a / (a + b + l)) (a * (b - d) / (a + b + l)), s * (a / (a + b + l))⟩
      (ph D e1 e2 0 a) (ph D e1 e2 (-1) (-d)) D := by
  have hD : D = ph D e1 e2 0 0 := by simp [ph]
  have hb0 : 0 < b := by linarith
  have hS : 0 < a + b + l := by positivity
  have hr : 0 ≤ a / (a + b + l) := by positivity
  have hs := fr.hs
  refine ⟨by show 0 < s * (a / (a + b + l)); positivity, ?_, ?_, ?_, ?_⟩
  · have := inside_ph D e1 e2 (c1 := -a / (a + b + l)) (c2 := a * (b - d) / (a + b + l)) (x1 := 0) (x2 := a)
      (y1 := -1) (y2 := -d) (z1 := 0) (z2 := 0) (b / (a + b + l)) (a / (a + b + l)) (l / (a + b + l))
      (by positivity) (by positivity) (by positivity) (by field_simp; ring) (by ring) (by ring)
    rwa [← hD] at this
  · refine tangent_ph fr D hr ((a + l - b) / (2 * l)) ?_ ?_
    · field_simp
      linear_combination (-3*a ^ 4 - 4*a ^ 3*d + a ^ 2*b ^ 2 + a ^ 2*d ^ 2 + 3*a ^ 2*l ^ 2 + a ^ 2 + 2*a*b ^ 2*d + 2*a*d ^ 3 - 2*a*d*l ^ 2 + 2*a*d + b ^ 2*d ^ 2 + b ^ 2 - d ^ 2*l ^ 2 - l ^ 2) * hbd + (-a ^ 4 + 2*a ^ 2*d ^ 2 + a ^ 2*l ^ 2 + 2*a ^ 2 - 2*a*d*l ^ 2 - d ^ 4 + d ^ 2*l ^ 2 - 2*d ^ 2 + l ^ 2 - 1) * hld
    · field_simp
      linear_combination (-2*a ^ 2 - 2*a*d) * hbd + (-a ^ 2 + d ^ 2 + 1) * hld
  · have := tangent_ph fr D (x1 := -1) (x2 := -d) (y1 := 0) (y2 := 0) (c1 := -a / (a + b + l)) (c2 := a * (b - d) / (a + b + l)) hr (1 - a * (b - d) / ((a + b + l) * b)) ?_ ?_
    · rwa [← hD] at this
    · field_simp
      linear_combination (a ^ 2*b ^ 2 - a ^ 2*d ^ 2) * hbd
    · field_simp
      linear_combination (-a*d) * hbd
  · have := tangent_ph fr D (x1 := 0) (x2 := 0) (y1 := 0) (y2 := a) (c1 := -a / (a + b + l)) (c2 := a * (b - d) / (a + b + l)) hr ((b - d) / (a + b + l)) ?_ ?_
    · rwa [← hD] at this
    · ring
    · ring

lemma incircle2 {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {b d : ℝ} (hb : 1 < b)
    (hd : 0 < d) (hbd : b ^ 2 = 1 + d ^ 2) :
    IsIncircle ⟨ph D e1 e2 0 (-d * b / (1 + b)), s * (d / (1 + b))⟩
      (ph D e1 e2 (-1) (-d)) (ph D e1 e2 1 (-d)) D := by
  have hD : D = ph D e1 e2 0 0 := by simp [ph]
  have hb0 : 0 < b := by linarith
  have hr : 0 ≤ d / (1 + b) := by positivity
  have hs := fr.hs
  refine ⟨by show 0 < s * (d / (1 + b)); positivity, ?_, ?_, ?_, ?_⟩
  · have := inside_ph D e1 e2 (c1 := 0) (c2 := -d * b / (1 + b)) (x1 := -1) (x2 := -d)
      (y1 := 1) (y2 := -d) (z1 := 0) (z2 := 0) (b / (2 * (1 + b))) (b / (2 * (1 + b))) (1 / (1 + b))
      (by positivity) (by positivity) (by positivity) (by field_simp; ring) (by ring) (by field_simp; ring)
    rwa [← hD] at this
  · refine tangent_ph fr D hr (1 / 2) ?_ ?_
    · field_simp; ring
    · ring
  · have := tangent_ph fr D (x1 := 1) (x2 := -d) (y1 := 0) (y2 := 0) (c1 := 0) (c2 := -d * b / (1 + b)) hr (1 / b) ?_ ?_
    · rwa [← hD] at this
    · field_simp
      linear_combination (b ^ 2 - 1) * hbd
    · field_simp
      linear_combination (-1) * hbd
  · have := tangent_ph fr D (x1 := 0) (x2 := 0) (y1 := -1) (y2 := -d) (c1 := 0) (c2 := -d * b / (1 + b)) hr ((b - 1) / b) ?_ ?_
    · rwa [← hD] at this
    · field_simp
      linear_combination (b ^ 2 - 1) * hbd
    · field_simp
      linear_combination (1) * hbd

end SixPt

namespace SixPt

lemma left3 {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {a b d l kp kq pp pq V V' : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hd : 0 < d) (hl : 0 < l) (hbd : b ^ 2 = 1 + d ^ 2)
    (hld : l ^ 2 = a ^ 2 + b ^ 2 + 2 * a * d)
    (hk0 : 0 < kp) (hk1 : kp < kq) (hk : ∀ τ, τ = kp ∨ τ = kq → τ ^ 2 - 2 * m2 a b d l * τ + u2 a b d l ^ 2 = 0)
    (hp0 : 0 < pp) (hp1 : pp < pq) (hp : ∀ τ, τ = pp ∨ τ = pq → τ ^ 2 - 2 * m3 a b d l * τ + u3 a b d l ^ 2 = 0)
    (hV0 : 0 < V') (hV1 : V' < V) (hV : ∀ τ, τ = V ∨ τ = V' → τ ^ 2 - 2 * ((a + d) * d + b) * τ + (1 + (a + d) ^ 2) * d ^ 2 = 0) :
    IsFirstCrossing (ph D e1 e2 1 (-d)) (ph D e1 e2 (-1) (-d)) (ph D e1 e2 0 a) D
      (ph D e1 e2 ((-1 / b ^ 2 + kp / a * (-1)) / ((-1 / b ^ 2 + kp / a * (-1)) ^ 2 + (-d / b ^ 2 + kp / a * 0) ^ 2))
        ((-d / b ^ 2 + kp / a * 0) / ((-1 / b ^ 2 + kp / a * (-1)) ^ 2 + (-d / b ^ 2 + kp / a * 0) ^ 2))) ∧
    IsFirstCrossing (ph D e1 e2 0 a) (ph D e1 e2 (-1) (-d)) (ph D e1 e2 1 (-d)) D
      (ph D e1 e2 ((-1 / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-a)) / ((-1 / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-a)) ^ 2 + (-d / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-(b ^ 2 + a * d))) ^ 2))
        ((-d / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-(b ^ 2 + a * d))) / ((-1 / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-a)) ^ 2 + (-d / b ^ 2 + (b + 1) / (b ^ 2 * d * V) * (-(b ^ 2 + a * d))) ^ 2))) ∧
    IsFirstCrossing (ph D e1 e2 1 (-d)) (ph D e1 e2 0 a) (ph D e1 e2 (-1) (-d)) D
      (ph D e1 e2 ((0 / a ^ 2 + pp / (a * b * l) * (-a)) / ((0 / a ^ 2 + pp / (a * b * l) * (-a)) ^ 2 + (a / a ^ 2 + pp / (a * b * l) * (b ^ 2 + a * d)) ^ 2))
        ((a / a ^ 2 + pp / (a * b * l) * (b ^ 2 + a * d)) / ((0 / a ^ 2 + pp / (a * b * l) * (-a)) ^ 2 + (a / a ^ 2 + pp / (a * b * l) * (b ^ 2 + a * d)) ^ 2))) := by
  have hb0 : 0 < b := by linarith
  have hS : 0 < a + b + l := by positivity
  have hVp : 0 < V := hV0.trans hV1
  have i1 := incircle1 fr D ha hb hd hl hbd hld
  have i2 := incircle2 fr D hb hd hbd
  refine ⟨?_, ?_, ?_⟩
  · refine crossing fr D _ (s1 := 0) (s2 := -b ^ 2 / (2 * d)) (q := kq / a) (N := b ^ 2) (by rw [hbd]; ring) (by positivity) ?_ ?_ (by ring) (by norm_num)
      (by positivity) (by gcongr) (by positivity) (incircle_swap i1) ?_
    · field_simp; linear_combination (-1 : ℝ) * hbd
    · field_simp; ring
    · rintro τ hτ
      have hτ' : τ = (τ * a) / a := by field_simp
      rw [hτ']
      refine rootK ha hb0 hd hl hbd (hk _ ?_)
      rcases hτ with rfl | rfl
      · left; field_simp
      · right; field_simp
  · refine crossing fr D _ (s1 := -(b ^ 2 + a * d) / 2) (s2 := a / 2) (q := (b + 1) / (b ^ 2 * d * V')) (N := b ^ 2) (by rw [hbd]; ring) (by positivity) ?_ ?_ (by ring) (by nlinarith [mul_pos ha hd, mul_pos hd (pow_pos hb0 2), mul_pos hd (mul_pos ha hd)])
      (by positivity) (by gcongr) (by positivity) i2 ?_
    · ring
    · ring
    · rintro τ hτ
      rcases hτ with rfl | rfl
      · exact rootL ha hb0 hd hVp.ne' hbd (hV _ (Or.inl rfl))
      · exact rootL ha hb0 hd hV0.ne' hbd (hV _ (Or.inr rfl))
  · refine crossing fr D _ (s1 := (b ^ 2 + a * d) / 2) (s2 := a / 2) (q := pq / (a * b * l)) (N := a ^ 2) (by ring) (by positivity) ?_ ?_ (by ring) (by linarith [show 0 < a * (b ^ 2 + a * d) by positivity])
      (by positivity) (by gcongr) (by positivity) i1 ?_
    · linear_combination (-1 : ℝ) * hbd
    · ring
    · rintro τ hτ
      have hτ' : τ = (τ * (a * b * l)) / (a * b * l) := by field_simp
      rw [hτ']
      refine rootP ha hb0 hd hl hbd hld (hp _ ?_)
      rcases hτ with rfl | rfl
      · left; field_simp
      · right; field_simp

lemma conc {β y a g σ pL pK k c : ℝ} (h1 : (-β + σ * a) ^ 2 + (y + σ * g) ^ 2 - 2 * k * (y + σ * g) = c)
    (h2 : (-β - pK) ^ 2 + y ^ 2 - 2 * k * y = c) (hE : pL * σ * (a ^ 2 + g ^ 2) = pK * (2 * β + pK)) (hσ : 0 < σ) :
    (-β - pL * a) ^ 2 + (y - pL * g) ^ 2 - 2 * k * (y - pL * g) = c := by
  have : σ * ((-β - pL * a) ^ 2 + (y - pL * g) ^ 2 - 2 * k * (y - pL * g)) = σ * c := by
    linear_combination (σ + pL) * h2 + (σ + pL) * hE - pL * h1
  exact mul_left_cancel₀ hσ.ne' this

lemma on_c {u v k c : ℝ} (hc : 0 < c) (hn : 0 < u ^ 2 + v ^ 2) (h : u ^ 2 + v ^ 2 - 2 * k * v = c) :
    (u / (u ^ 2 + v ^ 2) - 0) ^ 2 + (v / (u ^ 2 + v ^ 2) - -k / c) ^ 2 = √(k ^ 2 / c ^ 2 + 1 / c) ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]
  have e : ∀ n : ℝ, 0 < n → u ^ 2 + v ^ 2 = n → n - 2 * k * v = c →
      (u / n - 0) ^ 2 + (v / n - -k / c) ^ 2 = k ^ 2 / c ^ 2 + 1 / c := by
    intro n hn h1 h2
    have e1 : (u / n - 0) ^ 2 + (v / n - -k / c) ^ 2 = (u ^ 2 + v ^ 2) / n ^ 2 + 2 * k * v / (n * c) + k ^ 2 / c ^ 2 := by
      field_simp; ring
    rw [e1, h1]
    have h3 : 2 * k * v = n - c := by linarith
    rw [h3]; field_simp; ring
  exact e _ hn rfl h

lemma nod {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {kx ky lx ly px py : ℝ}
    (h1 : kx < 0) (h2 : lx < 0) (h3 : px < 0) (h4 : ky < 0) (h5 : ly < 0) (h6 : 0 < py)
    (hne : ¬ (kx = lx ∧ ky = ly)) :
    [ph D e1 e2 kx ky, ph D e1 e2 lx ly, ph D e1 e2 (-lx) ly, ph D e1 e2 (-kx) ky, ph D e1 e2 (-px) py,
      ph D e1 e2 px py].Nodup := by
  have hne' : ¬ (-lx = -kx ∧ ly = ky) := fun h => hne ⟨by linarith [h.1], h.2.symm⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ph_inj fr, List.nodup_nil,
    and_true, not_false_eq_true]
  and_intros
  all_goals first
    | exact hne
    | exact hne'
    | (intro g; linarith)
    | (intro g; have g1 := g.1; linarith)

lemma npos {u v : ℝ} (h : u < 0) : 0 < u ^ 2 + v ^ 2 := by
  have := h.ne
  positivity

lemma ratio_ne {u v u' v' : ℝ} (hn : 0 < u ^ 2 + v ^ 2) (hn' : 0 < u' ^ 2 + v' ^ 2) (hv : v' < v) :
    ¬ (u / (u ^ 2 + v ^ 2) = u' / (u' ^ 2 + v' ^ 2) ∧ v / (u ^ 2 + v ^ 2) = v' / (u' ^ 2 + v' ^ 2)) := by
  rintro ⟨h1, h2⟩
  have e : ∀ u v : ℝ, 0 < u ^ 2 + v ^ 2 → (u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2 = 1 / (u ^ 2 + v ^ 2) := by
    intro u v h; field_simp
  have h3 := e u v hn
  rw [h1, h2, e u' v' hn'] at h3
  have h4 : u ^ 2 + v ^ 2 = u' ^ 2 + v' ^ 2 := by
    have := congrArg (fun x => 1 / x) h3
    simpa using this.symm
  rw [h4] at h2
  have := (div_left_inj' hn'.ne').1 h2
  linarith

end SixPt

namespace SixPt

lemma V_facts {a b d : ℝ} (ha : 0 < a) (hb : 1 < b) (hd : 0 < d) (hbd : b ^ 2 = 1 + d ^ 2) :
    0 < W' a b d ∧ W' a b d < W a b d ∧
    ∀ τ, τ = W a b d ∨ τ = W' a b d → τ ^ 2 - 2 * ((a + d) * d + b) * τ + (1 + (a + d) ^ 2) * d ^ 2 = 0 := by
  have hb0 : 0 < b := by linarith
  have h1 : √(1 + 2 * (a + d) * d * b) ^ 2 = 1 + 2 * (a + d) * d * b := Real.sq_sqrt (by positivity)
  have h2 : 0 < √(1 + 2 * (a + d) * d * b) := Real.sqrt_pos.2 (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · unfold W'
    have : √(1 + 2 * (a + d) * d * b) < (a + d) * d + b := by
      rw [Real.sqrt_lt' (by positivity)]
      have : 0 < ((a + d) * d) ^ 2 + d ^ 2 := by positivity
      nlinarith
    linarith
  · unfold W W'; linarith
  · rintro τ (rfl | rfl)
    · unfold W; linear_combination h1 - hbd
    · unfold W'; linear_combination h1 - hbd

lemma K_facts {a b d l : ℝ} (ha : 0 < a) (hb : 1 < b) (hd : 0 < d) (hl : 0 < l) :
    0 < u2 a b d l ∧ u2 a b d l < m2 a b d l := by
  have hb0 : 0 < b := by linarith
  have h1 : a / b < a := by rw [div_lt_iff₀ hb0]; nlinarith
  have h2 : a < (a + b + l) * (b + d) := by nlinarith [mul_pos ha hd, mul_pos hb0 hd, mul_pos hl hd, mul_pos hl hb0, mul_pos hb0 hb0]
  have h3 : a / b ^ 2 < a / b := by gcongr; nlinarith
  unfold u2 m2
  constructor
  · linarith
  · have : 0 < (b + d - 1) * ((a + b + l) * (b + d)) := mul_pos (by linarith) (by positivity)
    linarith

lemma P_facts {a b d l : ℝ} (ha : 0 < a) (hb : 1 < b) (hd : 0 < d) (hl : 0 < l) (hbd : b ^ 2 = 1 + d ^ 2)
    (hld : l ^ 2 = a ^ 2 + b ^ 2 + 2 * a * d) :
    0 < u3 a b d l ∧ u3 a b d l < m3 a b d l := by
  have hb0 : 0 < b := by linarith
  have h2 : 1 < (a + b + l) * (b + d) := by nlinarith [mul_pos ha hd, mul_pos hb0 hd, mul_pos hl hd, mul_pos hl hb0, mul_pos ha hb0]
  have h3 : l * b < a + (b ^ 2 + a * d) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have e : (l * b) ^ 2 = a ^ 2 + (b ^ 2 + a * d) ^ 2 := by
      linear_combination b ^ 2 * hld + a ^ 2 * hbd
    have : 0 < 2 * a * (b ^ 2 + a * d) := by positivity
    rw [e]; nlinarith
  unfold u3 m3
  refine ⟨by linarith, ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  generalize (a + b + l) * (b + d) = S at h2
  have h4 : (S - 1) * (l * b) < (S - 1) * (a + (b ^ 2 + a * d)) := mul_lt_mul_of_pos_left h3 (by linarith)
  have h5 : a * (S - 1) < a * S * (b + d) := by
    have : a * S < a * S * (b + d) := by
      have : 0 < a * S := by positivity
      nlinarith
    linarith
  linarith

set_option maxHeartbeats 2000000 in
lemma core {e1 e2 : Plane} {s : ℝ} (fr : Fr e1 e2 s) (D : Plane) {a b d l : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hd : 0 < d) (hl : 0 < l) (hbd : b ^ 2 = 1 + d ^ 2)
    (hld : l ^ 2 = a ^ 2 + b ^ 2 + 2 * a * d) (hG : G a b d l = 0) :
    ∃ c : Sphere Plane, StrictlyInside D (ph D e1 e2 0 a) (ph D e1 e2 (-1) (-d)) (ph D e1 e2 1 (-d)) ∧ 0 < c.radius ∧
      IsSixPointCircle (ph D e1 e2 0 a) (ph D e1 e2 (-1) (-d)) (ph D e1 e2 1 (-d)) D c ∧
      dist D (ph D e1 e2 (-1) (-d)) = dist D (ph D e1 e2 1 (-d)) ∧
      dist c.center (ph D e1 e2 (-1) (-d)) = dist c.center (ph D e1 e2 1 (-d)) := by
  have hD : D = ph D e1 e2 0 0 := by simp [ph]
  have hs := fr.hs
  have hb0 : 0 < b := by linarith
  obtain ⟨hV0, hV1, hV⟩ := V_facts ha hb hd hbd
  obtain ⟨hK0, hK1⟩ := K_facts ha hb hd hl
  obtain ⟨hP0, hP1⟩ := P_facts ha hb hd hl hbd hld
  have hkp := lo_pos (hK0.trans hK1) hK0
  have hpp := lo_pos (hP0.trans hP1) hP0
  have L := left3 fr D ha hb hd hl hbd hld hkp (lo_lt_hi hK0 hK1) (lohi_root hK0 hK1) hpp (lo_lt_hi hP0 hP1)
    (lohi_root hP0 hP1) hV0 hV1 hV
  have R := left3 fr.neg D ha hb hd hl hbd hld hkp (lo_lt_hi hK0 hK1) (lohi_root hK0 hK1) hpp (lo_lt_hi hP0 hP1)
    (lohi_root hP0 hP1) hV0 hV1 hV
  simp only [ph_neg, neg_neg, neg_zero] at R
  have hW : 0 < W a b d := hV0.trans hV1
  have hE : (b + 1) / (b ^ 2 * d * W a b d) * (lo (m3 a b d l) (u3 a b d l) / (a * b * l) + 1 / (a * b ^ 2)) *
      (a ^ 2 + (b ^ 2 + a * d) ^ 2) = lo (m2 a b d l) (u2 a b d l) / a * (2 * (1 / b ^ 2) + lo (m2 a b d l) (u2 a b d l) / a) := by
    have e : a ^ 2 + (b ^ 2 + a * d) ^ 2 = b ^ 2 * l ^ 2 := by
      linear_combination (-b ^ 2) * hld - a ^ 2 * hbd
    rw [e, ← sub_eq_zero]
    have : (b + 1) / (b ^ 2 * d * W a b d) * (lo (m3 a b d l) (u3 a b d l) / (a * b * l) + 1 / (a * b ^ 2)) *
      (b ^ 2 * l ^ 2) - lo (m2 a b d l) (u2 a b d l) / a * (2 * (1 / b ^ 2) + lo (m2 a b d l) (u2 a b d l) / a) =
      G a b d l / (d * W a b d * a ^ 2) := by
      unfold G
      generalize W a b d = V at hW
      field_simp
      ring
    rw [this, hG, zero_div]
  generalize W a b d = V at hV1 L R hW hE
  generalize lo (m3 a b d l) (u3 a b d l) = pp at hpp L R hE
  generalize lo (m2 a b d l) (u2 a b d l) = kp at hkp L R hE
  obtain ⟨L1, L2, L3⟩ := L
  obtain ⟨R1, R2, R3⟩ := R
  have hpK : 0 < kp / a := by positivity
  have hpP : 0 < pp / (a * b * l) := by positivity
  have hpL : 0 < (b + 1) / (b ^ 2 * d * V) := by positivity
  generalize kp / a = pK at hpK L1 R1 hE
  generalize pp / (a * b * l) = pP at hpP L3 R3 hE
  generalize (b + 1) / (b ^ 2 * d * V) = pL at hpL L2 R2 hE
  obtain ⟨uK, huK⟩ : ∃ x, x = -1 / b ^ 2 + pK * (-1) := ⟨_, rfl⟩
  obtain ⟨vK, hvK⟩ : ∃ x, x = -d / b ^ 2 + pK * 0 := ⟨_, rfl⟩
  obtain ⟨uL, huL⟩ : ∃ x, x = -1 / b ^ 2 + pL * (-a) := ⟨_, rfl⟩
  obtain ⟨vL, hvL⟩ : ∃ x, x = -d / b ^ 2 + pL * (-(b ^ 2 + a * d)) := ⟨_, rfl⟩
  obtain ⟨uP, huP⟩ : ∃ x, x = 0 / a ^ 2 + pP * (-a) := ⟨_, rfl⟩
  obtain ⟨vP, hvP⟩ : ∃ x, x = a / a ^ 2 + pP * (b ^ 2 + a * d) := ⟨_, rfl⟩
  rw [← huK, ← hvK] at L1 R1
  rw [← huL, ← hvL] at L2 R2
  rw [← huP, ← hvP] at L3 R3
  have a1 : 0 < 1 / b ^ 2 := by positivity
  have a2 : 0 < d / b ^ 2 := by positivity
  have a3 : 0 < pL * a := by positivity
  have a4 : 0 < pL * (b ^ 2 + a * d) := by positivity
  have a5 : 0 < pP * a := by positivity
  have a6 : 0 < a / a ^ 2 + pP * (b ^ 2 + a * d) := by positivity
  have s1 : uK < 0 := by rw [huK]; have : -1 / b ^ 2 = -(1 / b ^ 2) := by ring
                         linarith
  have s2 : uL < 0 := by rw [huL]; have : -1 / b ^ 2 = -(1 / b ^ 2) := by ring
                         linarith
  have s3 : uP < 0 := by rw [huP, zero_div]; linarith
  have s4 : vK < 0 := by rw [hvK]; have : -d / b ^ 2 = -(d / b ^ 2) := by ring
                         linarith
  have s5 : vL < vK := by rw [hvK, hvL]; linarith
  have s6 : 0 < vP := by rw [hvP]; exact a6
  have nK : 0 < uK ^ 2 + vK ^ 2 := npos s1
  have nL : 0 < uL ^ 2 + vL ^ 2 := npos s2
  have nP : 0 < uP ^ 2 + vP ^ 2 := npos s3
  obtain ⟨k, hk⟩ : ∃ k, k * (2 * (vP - vK)) = (uP ^ 2 + vP ^ 2) - (uK ^ 2 + vK ^ 2) :=
    ⟨_, div_mul_cancel₀ _ (by linarith : (2 * (vP - vK)) ≠ 0)⟩
  obtain ⟨c, hcP⟩ : ∃ c, uP ^ 2 + vP ^ 2 - 2 * k * vP = c := ⟨_, rfl⟩
  have hcK : uK ^ 2 + vK ^ 2 - 2 * k * vK = c := by linear_combination hcP + hk
  have hcL : uL ^ 2 + vL ^ 2 - 2 * k * vL = c := by
    have := conc (β := 1 / b ^ 2) (y := -d / b ^ 2) (a := a) (g := b ^ 2 + a * d) (σ := pP + 1 / (a * b ^ 2)) (pL := pL)
      (pK := pK) (k := k) (c := c) ?_ ?_ hE (by positivity)
    · rw [← this, huL, hvL]; ring
    · rw [← hcP, huP, hvP]
      have e1 : -(1 / b ^ 2) + (pP + 1 / (a * b ^ 2)) * a = pP * a := by field_simp; ring
      have e2 : -d / b ^ 2 + (pP + 1 / (a * b ^ 2)) * (b ^ 2 + a * d) = a / a ^ 2 + pP * (b ^ 2 + a * d) := by
        field_simp; ring
      rw [e1, e2, zero_div]; ring
    · rw [← hcK, huK, hvK]; ring
  have hc : 0 < c := by
    rcases le_total 0 k with h | h
    · have : 0 ≤ k * (-vL) := mul_nonneg h (by linarith)
      linarith
    · have : 0 ≤ (-k) * vP := mul_nonneg (by linarith) s6.le
      linarith
  have hR : 0 < √(k ^ 2 / c ^ 2 + 1 / c) := Real.sqrt_pos.2 (by positivity)
  have hmir : ∀ {x y z w r : ℝ}, (x - 0) ^ 2 + (y - w) ^ 2 = r ^ 2 → (-x - 0) ^ 2 + (y - w) ^ 2 = r ^ 2 := by
    intro x y z w r h; rw [← h]; ring
  refine ⟨⟨ph D e1 e2 0 (-k / c), s * √(k ^ 2 / c ^ 2 + 1 / c)⟩, ?_, mul_pos hs hR, ?_, ?_, ?_⟩
  · have := inside_ph D e1 e2 (c1 := 0) (c2 := 0) (x1 := 0) (x2 := a)
      (y1 := -1) (y2 := -d) (z1 := 1) (z2 := -d) (d / (a + d)) (a / (2 * (a + d))) (a / (2 * (a + d)))
      (by positivity) (by positivity) (by positivity) (by field_simp; ring) (by ring) (by field_simp; ring)
    rwa [← hD] at this
  · refine ⟨_, _, _, _, _, _, L1, L2, R2, R1, R3, L3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact nod fr D (div_neg_of_neg_of_pos s1 nK) (div_neg_of_neg_of_pos s2 nL) (div_neg_of_neg_of_pos s3 nP)
        (div_neg_of_neg_of_pos s4 nK) (div_neg_of_neg_of_pos (s5.trans s4) nL) (div_pos s6 nP) (ratio_ne nK nL s5)
    · exact mem_ph fr D hR.le (on_c hc nK hcK)
    · exact mem_ph fr D hR.le (on_c hc nL hcL)
    · exact mem_ph fr D hR.le (hmir (z := 0) (on_c hc nL hcL))
    · exact mem_ph fr D hR.le (hmir (z := 0) (on_c hc nK hcK))
    · exact mem_ph fr D hR.le (hmir (z := 0) (on_c hc nP hcP))
    · exact mem_ph fr D hR.le (on_c hc nP hcP)
  · have := dist_eq_ph fr D (x := 0) (y := 0) (z := -1) (w := -d) (x' := 1) (y' := -d) (by ring)
    rwa [← hD] at this
  · exact dist_eq_ph fr D (by ring)

end SixPt

theorem OMA.solution : type_of% @OMA.S_mse_4191843_c2.main := by
  intro A B C hABC hiso
  have hne : B ≠ C := fun h => by
    have := hABC.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    exact this h
  have hcol : ¬ Collinear ℝ {A, B, C} := affineIndependent_iff_not_collinear_set.1 hABC
  set M : Plane := (1 / 2 : ℝ) • (B + C) with hM
  have hAM : A - M ≠ 0 := by
    intro h
    apply hcol
    apply collinear_insert_of_mem_affineSpan_pair
    rw [sub_eq_zero.1 h]
    have : M = AffineMap.lineMap B C (1 / 2 : ℝ) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hM]; module
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  set e1 : Plane := (1 / 2 : ℝ) • (C - B) with he1
  have he10 : e1 ≠ 0 := by
    rw [he1]; exact smul_ne_zero (by norm_num) (sub_ne_zero.2 hne.symm)
  have hs : 0 < ‖e1‖ := norm_pos_iff.2 he10
  have hm : 0 < ‖A - M‖ := norm_pos_iff.2 hAM
  have hh : 0 < ‖A - M‖ / ‖e1‖ := by positivity
  have horth : inner ℝ e1 (A - M) = 0 := by
    have h1 : A - B = (A - M) + e1 := by rw [hM, he1]; module
    have h2 : A - C = (A - M) - e1 := by rw [hM, he1]; module
    rw [dist_eq_norm, dist_eq_norm, h1, h2] at hiso
    have h3 := norm_add_sq_real (A - M) e1
    have h4 := norm_sub_sq_real (A - M) e1
    rw [hiso] at h3
    rw [real_inner_comm]; linarith
  set h : ℝ := ‖A - M‖ / ‖e1‖ with hhdef
  have fr : SixPt.Fr e1 ((1 / h) • (A - M)) ‖e1‖ := by
    refine ⟨hs, real_inner_self_eq_norm_sq _, ?_, ?_⟩
    · rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity), hhdef]
      field_simp
    · rw [real_inner_smul_right, horth, mul_zero]
  obtain ⟨a, b, d, l, ha, hb, hd, hl, had, hbd, hl2, hG⟩ := SixPt.exists_zero h hh
  have hA' : A = M + (a + d) • ((1 / h) • (A - M)) := by
    rw [had, smul_smul, mul_one_div_cancel hh.ne', one_smul]; abel
  have hB' : B = M - e1 := by rw [hM, he1]; module
  have hC' : C = M + e1 := by rw [hM, he1]; module
  have hl3 : l ^ 2 = a ^ 2 + b ^ 2 + 2 * a * d := by rw [hl2, hbd, ← had]; ring
  generalize (1 / h) • (A - M) = e2 at fr hA'
  have hA : SixPt.ph (M + d • e2) e1 e2 0 a = A := by
    rw [hA']; simp only [SixPt.ph]; module
  have hB : SixPt.ph (M + d • e2) e1 e2 (-1) (-d) = B := by
    rw [hB']; simp only [SixPt.ph]; module
  have hC : SixPt.ph (M + d • e2) e1 e2 1 (-d) = C := by
    rw [hC']; simp only [SixPt.ph]; module
  have := SixPt.core fr (M + d • e2) ha hb hd (by linarith) hbd hl3 hG
  rw [hA, hB, hC] at this
  exact ⟨_, this⟩
