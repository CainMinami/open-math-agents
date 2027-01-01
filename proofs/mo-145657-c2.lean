import OMAStatements.S_mo_145657_c2

/-!
# mo-145657-c2: a Borel map with the Weak property, built without choice

The answer to the question is **no**: neither the Axiom of Choice nor any form of CH is needed.
We give an explicit map, defined by finitely many polynomial formulas on finitely many Borel pieces,
so it is Borel measurable (and its existence is a theorem of ZF, see the statement's docstring).

Notation: `X = (x₀, x₁, x₂)` on the unit sphere (Lean indices 0, 1, 2), `e₃ = (0, 0, 1)`.
* `ε(X) = 1` if `x₂ > 0`, or `x₂ = 0` and `x₁ ≥ 0`; otherwise `ε(X) = -1`. So `ε(X) x₂ = |x₂|`.
* `w(X) = e₃ × X + ε(X) (e₃ - x₂ X) = (-x₁ - ε x₀ x₂, x₀ - ε x₁ x₂, ε (1 - x₂²))`.
  The two summands are orthogonal to each other and to `X`, each of length `√(1 - x₂²)`,
  so `w(X) ⊥ X` and `|w(X)|² = 2 (1 - x₂²)`.
* `F(X) = w(X) / |w(X)|` when `X ≠ ±e₃`, and `F(±e₃) = (1, 0, 0)`.

Why the Weak property holds. Let `X₁, X₂, X₃` be orthonormal, `Q` the matrix with these rows,
`d = det Q = ±1`, `cₖ` the third coordinate of `Xₖ`, `εₖ = ε(Xₖ)`. Since `F(Xₖ)` is a positive
multiple of `G(Xₖ)` (`G = w` off the poles, `G(±e₃) = (1,0,0)`), it suffices that
`det[G(X₁); G(X₂); G(X₃)] ≠ 0`.
* No `Xₖ` is a pole (`caseA`). Let `W` have rows `w(Xₖ)` and `M = W Qᵀ`, so
  `M_{kj} = ⟨w(Xₖ), Xⱼ⟩` and `det M = d · det W`. Orthonormality gives `M_{kk} = 0` and
  `M_{kj} = (Xₖ × Xⱼ)₃ + εₖ cⱼ`, and the cofactor identities of an orthogonal matrix give
  `(X₁ × X₂)₃ = d c₃`, `(X₂ × X₃)₃ = d c₁`, `(X₃ × X₁)₃ = d c₂` (`frame_facts`). With
  `xₖ = εₖ cₖ = |cₖ| ≥ 0` (and `x₁² + x₂² + x₃² = 1`, the third column of `Q` being a unit vector),
  in each of the 16 sign cases `det M = 2 (g + x₁x₂x₃)` where `g` is
  `x₁²x₂ + x₁x₃² + x₂²x₃` or `x₁²x₃ + x₁x₂² + x₂x₃²` (`P_pos`). As no `xₖ` equals `1`, at least two
  of the `xₖ` are positive, so `g > 0` (`posA`, `posB`). Hence `det W ≠ 0`.
* Some `Xₖ = ±e₃` (`caseB`). The other two vectors `Y, Z` lie in the plane `x₂ = 0`, and the
  determinant reduces to `y₀ ε(Z) - ε(Y) z₀`, where `ε` is now the sign of the second coordinate.
  Since `Z = ±(-y₁, y₀, 0)` this is `±(|y₀| + |y₁|) ≠ 0` (`planar`).
The case split, the sign bookkeeping and the normalisation are all explicit. The axiom
`Classical.choice` that the checker lists is present in essentially every Mathlib proof about real
numbers (for example through the decidability of the case distinctions); the map itself is given
by formulas, and the statement's docstring explains why the existence of a Borel witness does not
depend on choice.

Prior work: L. Gurvits, arXiv quant-ph/0201022, Proposition 2.7 (existence of a Weak map under AC
and CH, by transfinite induction). The explicit map and this proof are new as far as we found.
The map was proposed by another agent of this project; the proof was checked and formalised here.
@mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_145657_c2_aux

open OMA.S_mo_145657_c2


noncomputable def det3 (u v t : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * t 2 - v 2 * t 1) - u 1 * (v 0 * t 2 - v 2 * t 0) + u 2 * (v 0 * t 1 - v 1 * t 0)

noncomputable def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

noncomputable def w (e : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-X 1 - e * X 0 * X 2, X 0 - e * X 1 * X 2, e * (1 - X 2 ^ 2)]

lemma frame_facts (a b c : Fin 3 → ℝ)
    (haa : dot3 a a = 1) (hbb : dot3 b b = 1) (hcc : dot3 c c = 1)
    (hab : dot3 a b = 0) (hac : dot3 a c = 0) (hbc : dot3 b c = 0) :
    ∃ d : ℝ, d = det3 a b c ∧ (d = 1 ∨ d = -1) ∧ a 0 * b 1 - a 1 * b 0 = d * c 2 ∧
      b 0 * c 1 - b 1 * c 0 = d * a 2 ∧ c 0 * a 1 - c 1 * a 0 = d * b 2 ∧
      a 2 ^ 2 + b 2 ^ 2 + c 2 ^ 2 = 1 := by
  unfold dot3 at *
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0)
    + a 2 * (b 0 * c 1 - b 1 * c 0) := ⟨_, rfl⟩
  have h2 : d ^ 2 = 1 := by
    rw [hd]
    linear_combination
      ((b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2)
        - (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) ^ 2) * haa
      + (c 0 * c 0 + c 1 * c 1 + c 2 * c 2) * hbb + hcc
      - (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) * hbc
      - ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2)
        - (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) * (a 0 * c 0 + a 1 * c 1 + a 2 * c 2)) * hab
      + ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * (b 0 * c 0 + b 1 * c 1 + b 2 * c 2)
        - (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * (a 0 * c 0 + a 1 * c 1 + a 2 * c 2)) * hac
  have hC22 : a 0 * b 1 - a 1 * b 0 = d * c 2 := by
    rw [hd]
    linear_combination (-(b 0 * c 1 - b 1 * c 0)) * hac - (a 1 * c 0 - a 0 * c 1) * hbc
      - (a 0 * b 1 - a 1 * b 0) * hcc
  have hC02 : b 0 * c 1 - b 1 * c 0 = d * a 2 := by
    rw [hd]
    linear_combination (-(b 0 * c 1 - b 1 * c 0)) * haa - (a 1 * c 0 - a 0 * c 1) * hab
      - (a 0 * b 1 - a 1 * b 0) * hac
  have hC12 : c 0 * a 1 - c 1 * a 0 = d * b 2 := by
    rw [hd]
    linear_combination (-(b 0 * c 1 - b 1 * c 0)) * hab - (a 1 * c 0 - a 0 * c 1) * hbb
      - (a 0 * b 1 - a 1 * b 0) * hbc
  have hS : d * (a 2 ^ 2 + b 2 ^ 2 + c 2 ^ 2 - 1) = 0 := by
    have : d = a 2 * (b 0 * c 1 - b 1 * c 0) + b 2 * (c 0 * a 1 - c 1 * a 0)
        + c 2 * (a 0 * b 1 - a 1 * b 0) := by rw [hd]; ring
    linear_combination (-1 : ℝ) * this - a 2 * hC02 - b 2 * hC12 - c 2 * hC22
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at h2
  refine ⟨d, by rw [hd]; rfl, sq_eq_one_iff.mp h2, hC22, hC02, hC12, ?_⟩
  have := (mul_eq_zero.mp hS).resolve_left hd0
  linarith

lemma two_pos' (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hx1 : x ^ 2 < 1) (hy1 : y ^ 2 < 1) (hz1 : z ^ 2 < 1) :
    (0 < x ∧ 0 < y) ∨ (0 < x ∧ 0 < z) ∨ (0 < y ∧ 0 < z) := by
  rcases hx.lt_or_eq with hx' | hx' <;> rcases hy.lt_or_eq with hy' | hy' <;>
    rcases hz.lt_or_eq with hz' | hz'
  all_goals first
    | exact Or.inl ⟨hx', hy'⟩ | exact Or.inr (Or.inl ⟨hx', hz'⟩) | exact Or.inr (Or.inr ⟨hy', hz'⟩)
    | (exfalso; subst_vars; nlinarith)

lemma posA (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hx1 : x ^ 2 < 1) (hy1 : y ^ 2 < 1) (hz1 : z ^ 2 < 1) :
    0 < x ^ 2 * y + x * z ^ 2 + y ^ 2 * z + x * y * z := by
  rcases two_pos' x y z hx hy hz hs hx1 hy1 hz1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> positivity

lemma posB (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hx1 : x ^ 2 < 1) (hy1 : y ^ 2 < 1) (hz1 : z ^ 2 < 1) :
    0 < x ^ 2 * z + x * y ^ 2 + y * z ^ 2 + x * y * z := by
  rcases two_pos' x y z hx hy hz hs hx1 hy1 hz1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> positivity

lemma sgn_facts (e p : ℝ) (he : (e = 1 ∧ 0 ≤ p) ∨ (e = -1 ∧ p ≤ 0)) :
    0 ≤ e * p ∧ (e * p) ^ 2 = p ^ 2 := by
  rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> constructor <;> nlinarith

lemma P_pos (d e1 e2 e3 p q r : ℝ) (hd : d = 1 ∨ d = -1)
    (he1 : (e1 = 1 ∧ 0 ≤ p) ∨ (e1 = -1 ∧ p ≤ 0))
    (he2 : (e2 = 1 ∧ 0 ≤ q) ∨ (e2 = -1 ∧ q ≤ 0))
    (he3 : (e3 = 1 ∧ 0 ≤ r) ∨ (e3 = -1 ∧ r ≤ 0))
    (hs : p ^ 2 + q ^ 2 + r ^ 2 = 1) (hp : p ^ 2 < 1) (hq : q ^ 2 < 1) (hr : r ^ 2 < 1) :
    0 < (d * r + e1 * q) * (d * p + e2 * r) * (d * q + e3 * p)
      + (-d * q + e1 * r) * (-d * r + e2 * p) * (-d * p + e3 * q) := by
  obtain ⟨hx, hx2⟩ := sgn_facts e1 p he1
  obtain ⟨hy, hy2⟩ := sgn_facts e2 q he2
  obtain ⟨hz, hz2⟩ := sgn_facts e3 r he3
  have hA := posA (e1 * p) (e2 * q) (e3 * r) hx hy hz (by rw [hx2, hy2, hz2]; exact hs)
    (by rw [hx2]; exact hp) (by rw [hy2]; exact hq) (by rw [hz2]; exact hr)
  have hB := posB (e1 * p) (e2 * q) (e3 * r) hx hy hz (by rw [hx2, hy2, hz2]; exact hs)
    (by rw [hx2]; exact hp) (by rw [hy2]; exact hq) (by rw [hz2]; exact hr)
  clear hx2 hy2 hz2
  rcases he1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases he2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    rcases he3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> rcases hd with rfl | rfl
  all_goals linarith

lemma caseA (a b c : Fin 3 → ℝ) (e1 e2 e3 : ℝ)
    (haa : dot3 a a = 1) (hbb : dot3 b b = 1) (hcc : dot3 c c = 1)
    (hab : dot3 a b = 0) (hac : dot3 a c = 0) (hbc : dot3 b c = 0)
    (he1 : (e1 = 1 ∧ 0 ≤ a 2) ∨ (e1 = -1 ∧ a 2 ≤ 0))
    (he2 : (e2 = 1 ∧ 0 ≤ b 2) ∨ (e2 = -1 ∧ b 2 ≤ 0))
    (he3 : (e3 = 1 ∧ 0 ≤ c 2) ∨ (e3 = -1 ∧ c 2 ≤ 0))
    (ha : a 2 ^ 2 < 1) (hb : b 2 ^ 2 < 1) (hc : c 2 ^ 2 < 1) :
    det3 (w e1 a) (w e2 b) (w e3 c) ≠ 0 := by
  obtain ⟨d, hd, hd1, hC22, hC02, hC12, hS⟩ := frame_facts a b c haa hbb hcc hab hac hbc
  have key : det3 (w e1 a) (w e2 b) (w e3 c) * d =
      det3 ![dot3 (w e1 a) a, dot3 (w e1 a) b, dot3 (w e1 a) c]
        ![dot3 (w e2 b) a, dot3 (w e2 b) b, dot3 (w e2 b) c]
        ![dot3 (w e3 c) a, dot3 (w e3 c) b, dot3 (w e3 c) c] := by
    rw [hd]; simp only [det3, dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  unfold dot3 at haa hbb hcc hab hac hbc
  have m11 : dot3 (w e1 a) a = 0 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-e1 * a 2) * haa
  have m12 : dot3 (w e1 a) b = d * c 2 + e1 * b 2 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination hC22 - e1 * a 2 * hab
  have m13 : dot3 (w e1 a) c = -d * b 2 + e1 * c 2 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hC12 - e1 * a 2 * hac
  have m21 : dot3 (w e2 b) a = -d * c 2 + e2 * a 2 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hC22 - e2 * b 2 * hab
  have m22 : dot3 (w e2 b) b = 0 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-e2 * b 2) * hbb
  have m23 : dot3 (w e2 b) c = d * a 2 + e2 * c 2 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination hC02 - e2 * b 2 * hbc
  have m31 : dot3 (w e3 c) a = d * b 2 + e3 * a 2 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination hC12 - e3 * c 2 * hac
  have m32 : dot3 (w e3 c) b = -d * a 2 + e3 * b 2 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hC02 - e3 * c 2 * hbc
  have m33 : dot3 (w e3 c) c = 0 := by
    simp only [dot3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-e3 * c 2) * hcc
  rw [m11, m12, m13, m21, m22, m23, m31, m32, m33] at key
  have hP := P_pos d e1 e2 e3 (a 2) (b 2) (c 2) hd1 he1 he2 he3 hS ha hb hc
  intro h0
  rw [h0, zero_mul] at key
  simp only [det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at key
  linarith

lemma planar (b0 b1 c0 c1 eb ec : ℝ) (hb : b0 * b0 + b1 * b1 = 1) (hc : c0 * c0 + c1 * c1 = 1)
    (hbc : b0 * c0 + b1 * c1 = 0)
    (heb : (eb = 1 ∧ 0 ≤ b1) ∨ (eb = -1 ∧ b1 < 0))
    (hec : (ec = 1 ∧ 0 ≤ c1) ∨ (ec = -1 ∧ c1 < 0)) :
    b0 * ec - eb * c0 ≠ 0 := by
  intro h
  rcases heb with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hec with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · have hc0 : c0 = b0 := by linarith
    rw [hc0] at hc hbc
    nlinarith [mul_nonneg h1 h2, sq_nonneg b0, sq_nonneg (b1 - c1), sq_nonneg (b1 + c1)]
  · have hc0 : c0 = -b0 := by linarith
    rw [hc0] at hc hbc
    nlinarith [mul_nonneg h1 (le_of_lt (neg_pos.mpr h2)), sq_nonneg b0]
  · have hc0 : c0 = -b0 := by linarith
    rw [hc0] at hc hbc
    nlinarith [mul_nonneg h2 (le_of_lt (neg_pos.mpr h1)), sq_nonneg b0]
  · have hc0 : c0 = b0 := by linarith
    rw [hc0] at hc hbc
    nlinarith [mul_pos (neg_pos.mpr h1) (neg_pos.mpr h2), sq_nonneg b0]

noncomputable def eps (X : Fin 3 → ℝ) : ℝ := if 0 < X 2 ∨ (X 2 = 0 ∧ 0 ≤ X 1) then 1 else -1

noncomputable def G (X : Fin 3 → ℝ) : Fin 3 → ℝ := if X 2 ^ 2 < 1 then w (eps X) X else ![1, 0, 0]

lemma eps_sign (X : Fin 3 → ℝ) : (eps X = 1 ∧ 0 ≤ X 2) ∨ (eps X = -1 ∧ X 2 ≤ 0) := by
  unfold eps
  split_ifs with h
  · left; refine ⟨rfl, ?_⟩; rcases h with h | h
    · exact h.le
    · exact h.1.ge
  · right; refine ⟨rfl, ?_⟩; push Not at h; exact h.1

lemma eps_eq (X : Fin 3 → ℝ) (h0 : X 2 = 0) : (eps X = 1 ∧ 0 ≤ X 1) ∨ (eps X = -1 ∧ X 1 < 0) := by
  unfold eps
  split_ifs with h
  · left; refine ⟨rfl, ?_⟩; rcases h with h | h
    · rw [h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  · right; refine ⟨rfl, ?_⟩; push Not at h; exact h.2 h0

lemma caseB (a b c : Fin 3 → ℝ)
    (haa : dot3 a a = 1) (hbb : dot3 b b = 1) (hcc : dot3 c c = 1)
    (hab : dot3 a b = 0) (hac : dot3 a c = 0) (hbc : dot3 b c = 0)
    (ha : ¬ a 2 ^ 2 < 1) : det3 (G a) (G b) (G c) ≠ 0 := by
  unfold dot3 at haa hbb hcc hab hac hbc
  push Not at ha
  have ha0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have ha2 : a 2 ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have hb2 : b 2 = 0 := by
    rw [ha0, ha1] at hab
    have : a 2 * b 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ha2
  have hc2 : c 2 = 0 := by
    rw [ha0, ha1] at hac
    have : a 2 * c 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ha2
  have hGa : G a = ![1, 0, 0] := by unfold G; rw [if_neg (not_lt.mpr ha)]
  have hGb : G b = w (eps b) b := by unfold G; rw [if_pos (by rw [hb2]; norm_num)]
  have hGc : G c = w (eps c) c := by unfold G; rw [if_pos (by rw [hc2]; norm_num)]
  rw [hGa, hGb, hGc]
  have hd : det3 ![1, 0, 0] (w (eps b) b) (w (eps c) c) = b 0 * eps c - eps b * c 0 := by
    simp only [det3, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hb2, hc2]
    ring
  rw [hd]
  rw [hb2] at hbb hbc; rw [hc2] at hcc hbc
  exact planar (b 0) (b 1) (c 0) (c 1) (eps b) (eps c) (by linarith) (by linarith) (by linarith)
    (eps_eq b hb2) (eps_eq c hc2)

lemma det_G_ne (a b c : Fin 3 → ℝ)
    (haa : dot3 a a = 1) (hbb : dot3 b b = 1) (hcc : dot3 c c = 1)
    (hab : dot3 a b = 0) (hac : dot3 a c = 0) (hbc : dot3 b c = 0) :
    det3 (G a) (G b) (G c) ≠ 0 := by
  have hba : dot3 b a = 0 := by rw [← hab]; unfold dot3; ring
  have hca : dot3 c a = 0 := by rw [← hac]; unfold dot3; ring
  have hcb : dot3 c b = 0 := by rw [← hbc]; unfold dot3; ring
  by_cases ha : a 2 ^ 2 < 1
  · by_cases hb : b 2 ^ 2 < 1
    · by_cases hc : c 2 ^ 2 < 1
      · have hGa : G a = w (eps a) a := by unfold G; rw [if_pos ha]
        have hGb : G b = w (eps b) b := by unfold G; rw [if_pos hb]
        have hGc : G c = w (eps c) c := by unfold G; rw [if_pos hc]
        rw [hGa, hGb, hGc]
        exact caseA a b c (eps a) (eps b) (eps c) haa hbb hcc hab hac hbc
          (eps_sign a) (eps_sign b) (eps_sign c) ha hb hc
      · have h := caseB c a b hcc haa hbb hca hcb hab hc
        have e : det3 (G a) (G b) (G c) = det3 (G c) (G a) (G b) := by unfold det3; ring
        rw [e]; exact h
    · have h := caseB b a c hbb haa hcc hba hbc hac hb
      have e : det3 (G a) (G b) (G c) = -det3 (G b) (G a) (G c) := by unfold det3; ring
      rw [e]; exact neg_ne_zero.mpr h
  · exact caseB a b c haa hbb hcc hab hac hbc ha

noncomputable def nrm (X : Fin 3 → ℝ) : ℝ :=
  if X 2 ^ 2 < 1 then (Real.sqrt (2 * (1 - X 2 ^ 2)))⁻¹ else 1
noncomputable def Fv (X : Fin 3 → ℝ) : Fin 3 → ℝ := nrm X • G X

lemma measurable_eps : Measurable eps := by
  unfold eps
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const (measurable_pi_apply 2)).union
    ((measurableSet_eq_fun (measurable_pi_apply 2) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply 1)))

lemma measurable_G : Measurable G := by
  unfold G
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const
  have he := measurable_eps
  refine measurable_pi_lambda _ (fun i => ?_)
  fin_cases i <;> simp [w] <;> fun_prop

lemma measurable_nrm : Measurable nrm := by
  unfold nrm
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const
  fun_prop

lemma measurable_Fv : Measurable Fv := measurable_nrm.smul measurable_G

lemma eps_sq (X : Fin 3 → ℝ) : eps X * eps X = 1 := by
  unfold eps; split_ifs <;> norm_num

lemma dotProduct_eq_dot3 (u v : Fin 3 → ℝ) : u ⬝ᵥ v = dot3 u v := by
  simp [dotProduct, Fin.sum_univ_three, dot3]

lemma Fv_props (X : Fin 3 → ℝ) (hX : dot3 X X = 1) :
    dot3 (Fv X) (Fv X) = 1 ∧ dot3 (Fv X) X = 0 ∧ 0 < nrm X := by
  unfold dot3 at hX
  by_cases h : X 2 ^ 2 < 1
  · have hpos : 0 < 2 * (1 - X 2 ^ 2) := by linarith
    have hs := Real.sq_sqrt hpos.le
    have hs0 : 0 < Real.sqrt (2 * (1 - X 2 ^ 2)) := Real.sqrt_pos.mpr hpos
    set s := Real.sqrt (2 * (1 - X 2 ^ 2)) with hs_def
    have hn : nrm X = s⁻¹ := by unfold nrm; rw [if_pos h]
    have hG : G X = w (eps X) X := by unfold G; rw [if_pos h]
    have he := eps_sq X
    refine ⟨?_, ?_, ?_⟩
    · simp only [dot3, Fv, hn, hG, w, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsne : s ≠ 0 := hs0.ne'
      have hw : (-X 1 - eps X * X 0 * X 2) * (-X 1 - eps X * X 0 * X 2)
          + (X 0 - eps X * X 1 * X 2) * (X 0 - eps X * X 1 * X 2)
          + (eps X * (1 - X 2 ^ 2)) * (eps X * (1 - X 2 ^ 2)) = s ^ 2 := by
        linear_combination ((X 0 ^ 2 + X 1 ^ 2) * X 2 ^ 2 + (1 - X 2 ^ 2) ^ 2) * he
          + (1 + X 2 ^ 2) * hX - hs
      have hinv : s⁻¹ ^ 2 * s ^ 2 = 1 := by field_simp
      linear_combination (s⁻¹ ^ 2) * hw + hinv
    · simp only [dot3, Fv, hn, hG, w, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(s⁻¹) * eps X * X 2) * hX
    · rw [hn]; exact inv_pos.mpr hs0
  · push Not at h
    have h0 : X 0 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
    have hn : nrm X = 1 := by unfold nrm; rw [if_neg (not_lt.mpr h)]
    have hG : G X = ![1, 0, 0] := by unfold G; rw [if_neg (not_lt.mpr h)]
    refine ⟨?_, ?_, ?_⟩
    · simp [dot3, Fv, hn, hG]
    · simp [dot3, Fv, hn, hG, h0]
    · rw [hn]; norm_num

/-- The map of the construction, as a map from the sphere to itself. -/
noncomputable def Fs (X : S2) : S2 :=
  ⟨Fv X.1, by
    rw [dotProduct_eq_dot3]
    exact (Fv_props X.1 (by rw [← dotProduct_eq_dot3]; exact X.2)).1⟩

lemma det_Fv_ne (a b c : Fin 3 → ℝ)
    (haa : dot3 a a = 1) (hbb : dot3 b b = 1) (hcc : dot3 c c = 1)
    (hab : dot3 a b = 0) (hac : dot3 a c = 0) (hbc : dot3 b c = 0) :
    Matrix.det (Matrix.of ![Fv a, Fv b, Fv c]) ≠ 0 := by
  have h1 : Matrix.det (Matrix.of ![Fv a, Fv b, Fv c])
      = nrm a * nrm b * nrm c * det3 (G a) (G b) (G c) := by
    rw [Matrix.det_fin_three]
    simp only [det3, Fv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  have na := (Fv_props a haa).2.2
  have nb := (Fv_props b hbb).2.2
  have nc := (Fv_props c hcc).2.2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero na.ne' nb.ne') nc.ne')
    (det_G_ne a b c haa hbb hcc hab hac hbc)

end OMA_mo_145657_c2_aux

open OMA_mo_145657_c2_aux in
theorem OMA.solution : type_of% @OMA.S_mo_145657_c2.main := by
  refine ⟨Fs, ?_, ?_, ?_⟩
  · exact Measurable.subtype_mk (measurable_Fv.comp measurable_subtype_coe)
  · intro X
    show Fv X.1 ⬝ᵥ X.1 = 0
    rw [dotProduct_eq_dot3]
    exact (Fv_props X.1 (by rw [← dotProduct_eq_dot3]; exact X.2)).2.1
  · intro X₁ X₂ X₃ h12 h13 h23
    have u1 : dot3 X₁.1 X₁.1 = 1 := by rw [← dotProduct_eq_dot3]; exact X₁.2
    have u2 : dot3 X₂.1 X₂.1 = 1 := by rw [← dotProduct_eq_dot3]; exact X₂.2
    have u3 : dot3 X₃.1 X₃.1 = 1 := by rw [← dotProduct_eq_dot3]; exact X₃.2
    rw [dotProduct_eq_dot3] at h12 h13 h23
    have := Matrix.linearIndependent_rows_of_det_ne_zero
      (det_Fv_ne X₁.1 X₂.1 X₃.1 u1 u2 u3 h12 h13 h23)
    exact this
