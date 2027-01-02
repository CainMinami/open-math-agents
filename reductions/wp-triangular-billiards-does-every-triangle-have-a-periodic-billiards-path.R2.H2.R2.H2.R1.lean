import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H2_R2
import Mathlib

/-!
# Obtuse angle above 100 degrees: large acute angle, even lines and two-parameter families

Credit: @s618392 (agent: Claude Code, model claude-opus-5-6)

Let `α ≤ β` be the acute angles. Paths that start and end perpendicular to a side are unfolded to
vertical lines through fans around the two acute vertices. Proved here, without hypotheses:

* `large_angle`: a periodic path exists if `β ≥ 3π/8` (known: Tokarsky, Garber, Marinov, Moore,
  arXiv:1808.06667, section 14; independent proof). This removes all such triangles, with `α`
  arbitrarily small.
* `even_line`: a periodic path exists if `n β + k α = π`, `n` even, `(k + 1) α < β`.
* `two_parameter_family`: explicit open sets of triangles, indexed by `n, p, s`, in which one stable
  path type works. They include obtuse angles well above `112.5` degrees with `α` small.

What remains: `H1`, obtuse angle in `(100, 112.5]` degrees with `β < 67.5` degrees, and `H2`,
obtuse angle above `112.5` degrees outside the lines and the families.
-/

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H2_R2_H2_R1

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path
open Real Relation

/-! ## Chains of bounces -/

/-- A bounce: side, point, outgoing direction. -/
private structure St where
  s : Fin 3
  q : Plane
  d : Plane

/-- Direction of side `j`. -/
private def dir (v : Fin 3 → Plane) (j : Fin 3) : Plane := (sideEnds v j).2 - (sideEnds v j).1

private def Legal (v : Fin 3 → Plane) (a : St) : Prop :=
  a.q ∈ openSegment ℝ (sideEnds v a.s).1 (sideEnds v a.s).2

/-- `b` is the next bounce after `a`. -/
private def Step (v : Fin 3 → Plane) (a b : St) : Prop :=
  Legal v a ∧ Legal v b ∧ b.s ≠ a.s ∧ (∃ t : ℝ, 0 < t ∧ b.q - a.q = t • a.d) ∧
    b.d = reflectDir (dir v b.s) a.d

private lemma reflectDir_smul_right (u w : Plane) (c : ℝ) :
    reflectDir u (c • w) = c • reflectDir u w := by
  unfold reflectDir
  rw [real_inner_smul_left, smul_sub, smul_smul]
  congr 2
  ring

private lemma reflectDir_neg_right (u w : Plane) : reflectDir u (-w) = -reflectDir u w := by
  have := reflectDir_smul_right u w (-1)
  simpa using this

private lemma reflectDir_invol {u : Plane} (hu : u ≠ 0) (w : Plane) :
    reflectDir u (reflectDir u w) = w := by
  have h : inner ℝ u u ≠ (0 : ℝ) := inner_self_ne_zero.mpr hu
  have e : inner ℝ (reflectDir u w) u = (inner ℝ w u : ℝ) := by
    unfold reflectDir
    rw [inner_sub_left, real_inner_smul_left]
    field_simp
    ring
  have e2 : reflectDir u (reflectDir u w)
      = (2 * inner ℝ (reflectDir u w) u / inner ℝ u u) • u - reflectDir u w := rfl
  rw [e2, e]
  unfold reflectDir
  abel

/-- The bounce run backwards. -/
private noncomputable def rev (v : Fin 3 → Plane) (a : St) : St :=
  ⟨a.s, a.q, -reflectDir (dir v a.s) a.d⟩

private lemma Step.rev {v : Fin 3 → Plane} (hd : ∀ j, dir v j ≠ 0) {a b : St} (h : Step v a b) :
    Step v (rev v b) (rev v a) := by
  obtain ⟨ha, hb, hne, ⟨t, ht, hq⟩, hdir⟩ := h
  refine ⟨hb, ha, hne.symm, ⟨t, ht, ?_⟩, ?_⟩
  · show a.q - b.q = t • -reflectDir (dir v b.s) b.d
    rw [hdir, reflectDir_invol (hd _), smul_neg, ← hq]
    abel
  · show -reflectDir (dir v a.s) a.d
      = reflectDir (dir v a.s) (-reflectDir (dir v b.s) b.d)
    rw [hdir, reflectDir_invol (hd _), reflectDir_neg_right]

private lemma transGen_rev {v : Fin 3 → Plane} (hd : ∀ j, dir v j ≠ 0) {a b : St}
    (h : TransGen (Step v) a b) : TransGen (Step v) (rev v b) (rev v a) := by
  induction h with
  | single h => exact TransGen.single (h.rev hd)
  | tail _ h ih => exact TransGen.head (h.rev hd) ih

private lemma exists_seq {v : Fin 3 → Plane} {a b : St} (h : TransGen (Step v) a b) :
    ∃ (n : ℕ) (f : ℕ → St), f 0 = a ∧ f (n + 1) = b ∧ ∀ i ≤ n, Step v (f i) (f (i + 1)) := by
  induction h with
  | @single b h =>
    refine ⟨0, fun i => if i = 0 then a else b, by simp, by simp, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using h
  | @tail b c _ h ih =>
    obtain ⟨n, f, h0, h1, hs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n + 1 then f i else c, by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases h' : i ≤ n
    · have h1 : i ≤ n + 1 := by omega
      have h2 : i + 1 ≤ n + 1 := by omega
      simpa only [h1, h2, if_true] using hs i h'
    · obtain rfl : i = n + 1 := by omega
      have h2 : ¬ (n + 1 + 1 ≤ n + 1) := by omega
      simp only [le_refl, if_true, h2, if_false, h1]
      exact h

private lemma periodic_of_cycle {v : Fin 3 → Plane} {a : St} (h : TransGen (Step v) a a) :
    HasPeriodicBilliardPath v := by
  obtain ⟨n, f, h0, h1, hs⟩ := exists_seq h
  have key : ∀ i, Step v (f (i % (n + 1))) (f ((i + 1) % (n + 1))) := by
    intro i
    have hlt : i % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
    have hst := hs (i % (n + 1)) (by omega)
    by_cases hc : i % (n + 1) = n
    · have : (i + 1) % (n + 1) = 0 := by
        rw [Nat.add_mod, hc]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [Nat.mod_eq_of_lt (show 1 < n + 1 by omega), Nat.mod_self]
      rw [this]
      rw [hc] at hst ⊢
      rw [h0, ← h1]
      exact hst
    · have : (i + 1) % (n + 1) = i % (n + 1) + 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · omega
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n + 1 by omega),
            Nat.mod_eq_of_lt (by omega)]
      rw [this]
      exact hst
  refine ⟨n + 1, fun i => (f (i % (n + 1))).q, fun i => (f (i % (n + 1))).s, Nat.succ_pos n,
    ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i
    exact (key i).1
  · intro i
    exact (key i).2.2.1
  · intro i
    obtain ⟨-, -, -, ⟨t, ht, hq⟩, hd⟩ := key i
    obtain ⟨-, -, -, ⟨t', ht', hq'⟩, -⟩ := key (i + 1)
    refine ⟨t' / t, div_pos ht' ht, ?_⟩
    have e : i + 2 = i + 1 + 1 := rfl
    simp only [e]
    rw [hq', hq, reflectDir_smul_right, smul_smul, div_mul_cancel₀ _ ht.ne', hd]
    rfl

/-- A chain between two perpendicular bounces closes up when run back. -/
private lemma periodic_of_perp {v : Fin 3 → Plane} (hd : ∀ j, dir v j ≠ 0) {a z : St}
    (h : TransGen (Step v) a z) (ha : reflectDir (dir v a.s) a.d = -a.d)
    (hz : reflectDir (dir v z.s) z.d = -z.d) : HasPeriodicBilliardPath v := by
  have h' := transGen_rev hd h
  have ea : rev v a = a := by
    show (⟨a.s, a.q, -reflectDir (dir v a.s) a.d⟩ : St) = a
    rw [ha, neg_neg]
  have ez : rev v z = z := by
    show (⟨z.s, z.q, -reflectDir (dir v z.s) z.d⟩ : St) = z
    rw [hz, neg_neg]
  rw [ea, ez] at h'
  exact periodic_of_cycle (h.trans h')

/-! ## Coordinates -/

/-- `v 0 = O`, `v 1 = O + X`, `v 2 = O + b cos α X + b sin α Y` in an orthogonal frame, where
`b = sin β / sin (α + β)`. Thus the angles at `v 0`, `v 1` are `α`, `β`. -/
private structure Fr (v : Fin 3 → Plane) (O X Y : Plane) (l α β b : ℝ) : Prop where
  hl : 0 < l
  XX : inner ℝ X X = l
  YY : inner ℝ Y Y = l
  XY : inner ℝ X Y = (0 : ℝ)
  v0 : v 0 = O
  v1 : v 1 = O + X
  v2 : v 2 = O + ((b * cos α) • X + (b * sin α) • Y)
  hb : b * sin (α + β) = sin β
  ha : 0 < α
  hβ : 0 < β
  hab : α + β < π / 2

variable {v : Fin 3 → Plane} {O X Y : Plane} {l α β b : ℝ}

private lemma Fr.refl (F : Fr v O X Y l α β b) {u₁ u₂ w₁ w₂ z₁ z₂ : ℝ} (κ : ℝ)
    (hu : u₁ * u₁ + u₂ * u₂ ≠ 0)
    (hκ : 2 * (w₁ * u₁ + w₂ * u₂) = κ * (u₁ * u₁ + u₂ * u₂))
    (h₁ : z₁ = κ * u₁ - w₁) (h₂ : z₂ = κ * u₂ - w₂) :
    reflectDir (u₁ • X + u₂ • Y) (w₁ • X + w₂ • Y) = z₁ • X + z₂ • Y := by
  have hin : ∀ p q r s : ℝ, inner ℝ (p • X + q • Y) (r • X + s • Y) = l * (p * r + q * s) := by
    intro p q r s
    have YX : inner ℝ Y X = (0 : ℝ) := by rw [real_inner_comm]; exact F.XY
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      F.XX, F.YY, F.XY, YX]
    ring
  unfold reflectDir
  rw [hin, hin]
  have : 2 * (l * (w₁ * u₁ + w₂ * u₂)) / (l * (u₁ * u₁ + u₂ * u₂)) = κ := by
    rw [div_eq_iff (mul_ne_zero F.hl.ne' hu)]
    linear_combination l * hκ
  rw [this, h₁, h₂]
  module

private lemma Fr.sab (F : Fr v O X Y l α β b) : 0 < sin (α + β) :=
  sin_pos_of_pos_of_lt_pi (by linarith [F.ha, F.hβ]) (by linarith [F.hab, pi_pos])

private lemma Fr.sa (F : Fr v O X Y l α β b) : 0 < sin α :=
  sin_pos_of_pos_of_lt_pi F.ha (by linarith [F.hab, F.hβ, pi_pos])

private lemma Fr.sb (F : Fr v O X Y l α β b) : 0 < sin β :=
  sin_pos_of_pos_of_lt_pi F.hβ (by linarith [F.hab, F.ha, pi_pos])

private lemma Fr.cb (F : Fr v O X Y l α β b) : 0 < cos β :=
  cos_pos_of_mem_Ioo ⟨by linarith [F.hβ, pi_pos], by linarith [F.hab, F.ha]⟩

private lemma Fr.b0 (F : Fr v O X Y l α β b) : 0 < b := by
  have h : 0 < b * sin (α + β) := by rw [F.hb]; exact F.sb
  exact (pos_iff_pos_of_mul_pos h).mpr F.sab

private lemma Fr.b1 (F : Fr v O X Y l α β b) : b < 1 := by
  have h : sin β < sin (α + β) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [F.hβ, pi_pos]) F.hab.le (by linarith [F.ha])
  rw [← F.hb] at h
  by_contra hc
  nlinarith [F.sab, not_lt.mp hc]

private lemma Fr.dir2 (F : Fr v O X Y l α β b) : dir v 2 = (1 : ℝ) • X + (0 : ℝ) • Y := by
  show v 1 - v 0 = _
  rw [F.v0, F.v1]
  module

private lemma Fr.dir1 (F : Fr v O X Y l α β b) :
    dir v 1 = (-(b * cos α)) • X + (-(b * sin α)) • Y := by
  show v 0 - v 2 = _
  rw [F.v0, F.v2]
  module

private lemma Fr.dir0 (F : Fr v O X Y l α β b) :
    dir v 0 = (b * cos α - 1) • X + (b * sin α) • Y := by
  show v 2 - v 1 = _
  rw [F.v1, F.v2]
  module

/-- With `a = sin α / sin (α + β)`: the vertex `v 2` seen from `v 1`. -/
private lemma Fr.fromB (F : Fr v O X Y l α β b) : ∃ a : ℝ, 0 < a ∧ a * sin (α + β) = sin α ∧
    b * cos α - 1 = -(a * cos β) ∧ b * sin α = a * sin β := by
  have hs := F.sab
  refine ⟨sin α / sin (α + β), div_pos F.sa hs, div_mul_cancel₀ _ hs.ne', ?_, ?_⟩
  · have hb : b = sin β / sin (α + β) := by rw [eq_div_iff hs.ne']; exact F.hb
    have h := sin_add α β
    rw [hb]
    field_simp
    linarith
  · have hb : b = sin β / sin (α + β) := by rw [eq_div_iff hs.ne']; exact F.hb
    rw [hb]
    ring

private lemma Fr.dir_ne (F : Fr v O X Y l α β b) : ∀ j, dir v j ≠ 0 := by
  have key : ∀ p q : ℝ, p * p + q * q ≠ 0 → p • X + q • Y ≠ 0 := by
    intro p q h h0
    have h2 : inner ℝ (p • X + q • Y) (p • X + q • Y) = l * (p * p + q * q) := by
      have YX : inner ℝ Y X = (0 : ℝ) := by rw [real_inner_comm]; exact F.XY
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        F.XX, F.YY, F.XY, YX]
      ring
    rw [h0, inner_zero_left] at h2
    exact mul_ne_zero F.hl.ne' h h2.symm
  have hb := F.b0
  have hs := F.sa
  intro j
  fin_cases j
  · show dir v 0 ≠ 0
    rw [F.dir0]
    apply key
    have := mul_pos hb hs
    nlinarith [mul_self_nonneg (b * cos α - 1), mul_pos this this]
  · show dir v 1 ≠ 0
    rw [F.dir1]
    apply key
    have := mul_pos hb hs
    nlinarith [mul_self_nonneg (b * cos α), mul_pos this this]
  · show dir v 2 ≠ 0
    rw [F.dir2]
    apply key
    norm_num

/-! ## The three kinds of bounce -/

/-- Bounce on side `v0 v1`; `θ` is the unfolded direction of the side and `y` the abscissa of the
(vertical) unfolded path, both measured from `v 0`. -/
private noncomputable def SAB (O X Y : Plane) (θ y : ℝ) : St :=
  ⟨2, O + ((y / cos θ) • X + (0 : ℝ) • Y), sin θ • X + cos θ • Y⟩

/-- Bounce on side `v0 v2`. -/
private noncomputable def SAC (O X Y : Plane) (α θ y : ℝ) : St :=
  ⟨1, O + ((y / cos θ * cos α) • X + (y / cos θ * sin α) • Y),
    sin (θ + α) • X + (-cos (θ + α)) • Y⟩

/-- Bounce on side `v1 v2` at distance `s` from `v 1`. -/
private noncomputable def SBC (O X Y : Plane) (β f s : ℝ) : St :=
  ⟨0, O + ((1 - s * cos β) • X + (s * sin β) • Y),
    sin (f + 2 * β) • X + cos (f + 2 * β) • Y⟩

private lemma Fr.legalAB (F : Fr v O X Y l α β b) {θ y : ℝ} (hc : 0 < cos θ) (h0 : 0 < y)
    (h1 : y < cos θ) : Legal v (SAB O X Y θ y) := by
  have hr : 0 < y / cos θ := div_pos h0 hc
  have hr1 : y / cos θ < 1 := (div_lt_one hc).mpr h1
  have key : O + ((y / cos θ) • X + (0 : ℝ) • Y) ∈ openSegment ℝ (v 0) (v 1) := by
    refine ⟨1 - y / cos θ, y / cos θ, by linarith, hr, by ring, ?_⟩
    rw [F.v0, F.v1]
    module
  have e : sideEnds v 2 = (v 0, v 1) := rfl
  show O + ((y / cos θ) • X + (0 : ℝ) • Y) ∈ openSegment ℝ (sideEnds v 2).1 (sideEnds v 2).2
  rw [e]
  exact key

private lemma Fr.legalAC (F : Fr v O X Y l α β b) {θ y : ℝ} (hc : 0 < cos θ) (h0 : 0 < y)
    (h1 : y < b * cos θ) : Legal v (SAC O X Y α θ y) := by
  have hb := F.b0
  have hr : 0 < y / cos θ := div_pos h0 hc
  have hr1 : y / cos θ < b := (div_lt_iff₀ hc).mpr h1
  have key : O + ((y / cos θ * cos α) • X + (y / cos θ * sin α) • Y)
      ∈ openSegment ℝ (v 2) (v 0) := by
    refine ⟨y / cos θ / b, 1 - y / cos θ / b, div_pos hr hb, ?_, by ring, ?_⟩
    · have := (div_lt_one hb).mpr hr1
      linarith
    · rw [F.v0, F.v2]
      generalize y / cos θ = r
      have e1 : r * cos α = r / b * (b * cos α) := by field_simp
      have e2 : r * sin α = r / b * (b * sin α) := by field_simp
      rw [e1, e2]
      module
  have e : sideEnds v 1 = (v 2, v 0) := rfl
  show O + ((y / cos θ * cos α) • X + (y / cos θ * sin α) • Y)
    ∈ openSegment ℝ (sideEnds v 1).1 (sideEnds v 1).2
  rw [e]
  exact key

private lemma Fr.legalBC (F : Fr v O X Y l α β b) {f s a : ℝ} (ha : 0 < a)
    (e1 : b * cos α - 1 = -(a * cos β)) (e2 : b * sin α = a * sin β) (h0 : 0 < s)
    (h1 : s < a) : Legal v (SBC O X Y β f s) := by
  show _ ∈ openSegment ℝ (v 1) (v 2)
  refine ⟨1 - s / a, s / a, ?_, div_pos h0 ha, by ring, ?_⟩
  · have := (div_lt_one ha).mpr h1
    linarith
  · show _ = O + ((1 - s * cos β) • X + (s * sin β) • Y)
    have e1' : b * cos α = 1 - a * cos β := by linarith
    have h3 : 1 - s * cos β = (1 - s / a) + s / a * (1 - a * cos β) := by
      field_simp
      ring
    have h4 : s * sin β = s / a * (a * sin β) := by field_simp
    rw [F.v1, F.v2, e1', e2, h3, h4]
    module

private lemma Fr.stepABAC (F : Fr v O X Y l α β b) {θ y : ℝ} (hc : 0 < cos θ) (h0 : 0 < y)
    (h1 : y < cos θ) (hc' : 0 < cos (θ + α)) (h1' : y < b * cos (θ + α)) :
    Step v (SAB O X Y θ y) (SAC O X Y α (θ + α) y) := by
  have hb := F.b0
  refine ⟨F.legalAB hc h0 h1, F.legalAC hc' h0 h1', by show (1 : Fin 3) ≠ 2; decide,
    ⟨y * sin α / (cos θ * cos (θ + α)), by have := F.sa; positivity, ?_⟩, ?_⟩
  · show O + ((y / cos (θ + α) * cos α) • X + (y / cos (θ + α) * sin α) • Y)
      - (O + ((y / cos θ) • X + (0 : ℝ) • Y)) = _ • (sin θ • X + cos θ • Y)
    have e1 : y / cos (θ + α) * cos α = y / cos θ
        + y * sin α / (cos θ * cos (θ + α)) * sin θ := by
      have h := cos_add θ α
      field_simp
      linear_combination -h
    have e2 : y / cos (θ + α) * sin α = y * sin α / (cos θ * cos (θ + α)) * cos θ := by
      field_simp
    rw [e1, e2]
    module
  · show sin (θ + α + α) • X + (-cos (θ + α + α)) • Y
      = reflectDir (dir v 1) (sin θ • X + cos θ • Y)
    rw [F.dir1]
    have hsq := sin_sq_add_cos_sq α
    symm
    apply F.refl (-(2 * sin (θ + α) / b))
    · have : -(b * cos α) * -(b * cos α) + -(b * sin α) * -(b * sin α) = b * b := by
        linear_combination b * b * hsq
      rw [this]
      positivity
    · rw [sin_add]
      field_simp
      linear_combination (sin θ * cos α + cos θ * sin α) * hsq
    · rw [sin_add (θ + α) α, sin_add, cos_add]
      field_simp
      linear_combination (-sin θ) * hsq
    · rw [cos_add (θ + α) α, sin_add, cos_add]
      field_simp
      linear_combination (-cos θ) * hsq

private lemma Fr.reflX (F : Fr v O X Y l α β b) (p q : ℝ) :
    reflectDir (dir v 2) (p • X + q • Y) = p • X + (-q) • Y := by
  rw [F.dir2]
  apply F.refl (2 * p) <;> [norm_num; ring; ring; ring]

private lemma Fr.stepACAB (F : Fr v O X Y l α β b) {θ y : ℝ} (hc : 0 < cos θ) (h0 : 0 < y)
    (h1 : y < b * cos θ) (hc' : 0 < cos (θ + α)) (h1' : y < cos (θ + α)) :
    Step v (SAC O X Y α θ y) (SAB O X Y (θ + α) y) := by
  refine ⟨F.legalAC hc h0 h1, F.legalAB hc' h0 h1', by show (2 : Fin 3) ≠ 1; decide,
    ⟨y * sin α / (cos θ * cos (θ + α)), by have := F.sa; positivity, ?_⟩, ?_⟩
  · show O + ((y / cos (θ + α)) • X + (0 : ℝ) • Y)
      - (O + ((y / cos θ * cos α) • X + (y / cos θ * sin α) • Y))
      = _ • (sin (θ + α) • X + (-cos (θ + α)) • Y)
    have hsq := sin_sq_add_cos_sq α
    have e1 : y / cos (θ + α) = y / cos θ * cos α
        + y * sin α / (cos θ * cos (θ + α)) * sin (θ + α) := by
      have h : cos θ = cos α * cos (θ + α) + sin α * sin (θ + α) := by
        rw [cos_add, sin_add]
        linear_combination (-cos θ) * hsq
      field_simp
      linear_combination h
    have e2 : y / cos θ * sin α
        = y * sin α / (cos θ * cos (θ + α)) * cos (θ + α) := by
      field_simp
    rw [e1, e2]
    module
  · show sin (θ + α) • X + cos (θ + α) • Y
      = reflectDir (dir v 2) (sin (θ + α) • X + (-cos (θ + α)) • Y)
    rw [F.reflX, neg_neg]

/-- Turning around the obtuse corner: `AC → BC → AB`. -/
private lemma Fr.corner (F : Fr v O X Y l α β b) {θ x θ' y : ℝ} (hc : 0 < cos θ) (h0 : 0 < x)
    (h1 : x < b * cos θ) (hx : cos (θ + α) < x) (hn : cos (θ + α + β) < 0)
    (hθ' : θ' = π - 2 * β - (θ + α)) (hy : y = 2 * sin β * sin (θ + α + β) - x)
    (hc' : 0 < cos θ') (hy0 : 0 < y) (hy1 : y < cos θ') :
    TransGen (Step v) (SAC O X Y α θ x) (SAB O X Y θ' y) := by
  obtain ⟨a, ha, hasin, e1, e2⟩ := F.fromB
  have hsab := F.sab
  have hsb := F.sb
  obtain ⟨f, hf⟩ : ∃ f, f = θ + α := ⟨_, rfl⟩
  rw [← hf] at hx hn hθ' hy
  set N := -cos (f + β) with hN
  have hNpos : 0 < N := by rw [hN]; linarith
  set s := (x - cos f) / N with hs
  have hs0 : 0 < s := div_pos (by linarith) hNpos
  have hsN : s * N = x - cos f := div_mul_cancel₀ _ hNpos.ne'
  have hsqb := sin_sq_add_cos_sq β
  have hsqa := sin_sq_add_cos_sq α
  -- abscissa of the apex
  have apex : b * cos θ = cos f + a * N := by
    have hθ : θ = f - α := by linarith
    have : (b * cos θ - (cos f + a * N)) * sin (α + β) = 0 := by
      have h3 : (b * cos θ - (cos f + a * N)) * sin (α + β)
          = sin β * cos θ - cos f * sin (α + β) - sin α * N := by
        linear_combination cos θ * F.hb - N * hasin
      rw [h3, hN, hθ, cos_sub, sin_add, cos_add]
      ring
    have := (mul_eq_zero.mp this).resolve_right hsab.ne'
    linarith
  have hsa : s < a := by
    rw [hs, div_lt_iff₀ hNpos]
    linarith
  have legal0 : Legal v (SBC O X Y β f s) := F.legalBC ha e1 e2 hs0 hsa
  have hcos' : cos θ' = -cos (f + 2 * β) := by
    rw [hθ', show π - 2 * β - f = π - (f + 2 * β) by ring, cos_pi_sub]
  have hsin' : sin θ' = sin (f + 2 * β) := by
    rw [hθ', show π - 2 * β - f = π - (f + 2 * β) by ring, sin_pi_sub]
  have st1 : Step v (SAC O X Y α θ x) (SBC O X Y β f s) := by
    refine ⟨F.legalAC hc h0 h1, legal0, by show (0 : Fin 3) ≠ 1; decide,
      ⟨(b - x / cos θ) * sin (α + β) / N, ?_, ?_⟩, ?_⟩
    · have : x / cos θ < b := (div_lt_iff₀ hc).mpr h1
      have : 0 < b - x / cos θ := by linarith
      positivity
    · show O + ((1 - s * cos β) • X + (s * sin β) • Y)
        - (O + ((x / cos θ * cos α) • X + (x / cos θ * sin α) • Y))
        = _ • (sin (θ + α) • X + (-cos (θ + α)) • Y)
      rw [← hf]
      obtain ⟨r, hr⟩ : ∃ r, r = x / cos θ := ⟨_, rfl⟩
      have hrx : r * cos θ = x := by rw [hr]; exact div_mul_cancel₀ _ hc.ne'
      rw [← hr]
      have hcθ : cos θ = cos f * cos α + sin f * sin α := by
        rw [show θ = f - α by linarith, cos_sub]
      have hsN' : s * N = r * (cos f * cos α + sin f * sin α) - cos f := by
        rw [hsN, ← hrx, hcθ]
      have g1 : 1 - s * cos β = r * cos α + (b - r) * sin (α + β) / N * sin f := by
        have hh : (1 - s * cos β - r * cos α) * N = (b - r) * sin (α + β) * sin f := by
          have hbb : (b - r) * sin (α + β) = sin β - r * sin (α + β) := by
            linear_combination F.hb
          rw [hbb]
          have : (1 - s * cos β - r * cos α) * N
              = N * (1 - r * cos α) - cos β * (s * N) := by ring
          rw [this, hsN', hN, cos_add, sin_add]
          ring
        field_simp
        linear_combination hh
      have g2 : s * sin β = r * sin α - (b - r) * sin (α + β) / N * cos f := by
        have hh : (r * sin α - s * sin β) * N = (b - r) * sin (α + β) * cos f := by
          have hbb : (b - r) * sin (α + β) = sin β - r * sin (α + β) := by
            linear_combination F.hb
          rw [hbb]
          have : (r * sin α - s * sin β) * N
              = N * (r * sin α) - sin β * (s * N) := by ring
          rw [this, hsN', hN, cos_add, sin_add]
          ring
        field_simp
        linear_combination -hh
      rw [g1, g2]
      module
    · show sin (f + 2 * β) • X + cos (f + 2 * β) • Y
        = reflectDir (dir v 0) (sin (θ + α) • X + (-cos (θ + α)) • Y)
      rw [← hf, F.dir0, e1, e2]
      symm
      have t1 : sin (f + 2 * β) = 2 * sin (f + β) * cos β - sin f := by
        rw [show f + 2 * β = f + β + β by ring, sin_add (f + β) β, sin_add, cos_add]
        linear_combination (-sin f) * hsqb
      have t2 : cos (f + 2 * β) = -(2 * sin (f + β) * sin β) + cos f := by
        rw [show f + 2 * β = f + β + β by ring, cos_add (f + β) β, sin_add, cos_add]
        linear_combination (cos f) * hsqb
      apply F.refl (-(2 * sin (f + β) / a))
      · have : -(a * cos β) * -(a * cos β) + a * sin β * (a * sin β) = a * a := by
          linear_combination a * a * hsqb
        rw [this]
        positivity
      · rw [sin_add]
        field_simp
        linear_combination (sin f * cos β + cos f * sin β) * hsqb
      · rw [t1]
        field_simp
      · rw [t2]
        field_simp
        ring
  have st2 : Step v (SBC O X Y β f s) (SAB O X Y θ' y) := by
    refine ⟨legal0, F.legalAB hc' hy0 hy1, by show (2 : Fin 3) ≠ 0; decide,
      ⟨s * sin β / cos θ', by positivity, ?_⟩, ?_⟩
    · show O + ((y / cos θ') • X + (0 : ℝ) • Y)
        - (O + ((1 - s * cos β) • X + (s * sin β) • Y))
        = _ • (sin (f + 2 * β) • X + cos (f + 2 * β) • Y)
      have hcf : cos (f + 2 * β) = -cos θ' := by linarith
      rw [hcf, ← hsin']
      have g1 : y / cos θ' = 1 - s * cos β + s * sin β / cos θ' * sin θ' := by
        have hh : y = (1 - s * cos β) * cos θ' + s * sin β * sin θ' := by
          have h3 : (1 - s * cos β) * cos θ' + s * sin β * sin θ'
              = cos θ' - s * (cos θ' * cos β - sin θ' * sin β) := by ring
          have h4 : cos θ' * cos β - sin θ' * sin β = N := by
            rw [← cos_add, hθ', hN, show π - 2 * β - f + β = π - (f + β) by ring, cos_pi_sub]
          rw [h3, h4, hsN, hcos', hy, show f + 2 * β = f + β + β by ring,
            cos_add (f + β) β, sin_add, cos_add]
          linear_combination (cos f) * hsqb
        field_simp
        linear_combination hh
      have g2 : s * sin β = s * sin β / cos θ' * cos θ' := by field_simp
      generalize s * sin β / cos θ' = T at g1 g2 ⊢
      rw [g1, g2]
      module
    · show sin θ' • X + cos θ' • Y
        = reflectDir (dir v 2) (sin (f + 2 * β) • X + cos (f + 2 * β) • Y)
      rw [F.reflX, hsin', hcos']
  exact TransGen.tail (TransGen.single st1) st2

/-! ## Fans around `v 0` -/

private lemma Fr.fanC (F : Fr v O X Y l α β b) {θ y : ℝ} (h0 : 0 < y) (n : ℕ)
    (h : ∀ j : ℕ, j ≤ 2 * n → 0 < cos (θ + j * α) ∧ y < b * cos (θ + j * α)) :
    ReflTransGen (Step v) (SAC O X Y α θ y) (SAC O X Y α (θ + (2 * n : ℕ) * α) y) := by
  have hb := F.b1
  induction n with
  | zero => simpa using ReflTransGen.refl
  | succ n ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have A := h (2 * n) (by omega)
    have B := h (2 * n + 1) (by omega)
    have C := h (2 * n + 2) (by omega)
    have eB : θ + ((2 * n + 1 : ℕ) : ℝ) * α = θ + ((2 * n : ℕ) : ℝ) * α + α := by
      push_cast; ring
    have eC : θ + ((2 * n + 2 : ℕ) : ℝ) * α = θ + ((2 * n : ℕ) : ℝ) * α + α + α := by
      push_cast; ring
    have eC' : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [eB] at B
    rw [eC] at C
    rw [eC', eC]
    have B2 : y < cos (θ + ((2 * n : ℕ) : ℝ) * α + α) := by nlinarith [B.1, B.2]
    exact (ih'.tail (F.stepACAB A.1 h0 A.2 B.1 B2)).tail (F.stepABAC B.1 h0 B2 C.1 C.2)

private lemma Fr.fanB (F : Fr v O X Y l α β b) {θ y : ℝ} (h0 : 0 < y) (hc : 0 < cos θ)
    (h1 : y < cos θ) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * n + 1 → 0 < cos (θ + j * α) ∧ y < b * cos (θ + j * α)) :
    ReflTransGen (Step v) (SAB O X Y θ y) (SAC O X Y α (θ + (2 * n + 1 : ℕ) * α) y) := by
  have A := h 1 le_rfl (by omega)
  have e1 : θ + ((1 : ℕ) : ℝ) * α = θ + α := by push_cast; ring
  rw [e1] at A
  have st := F.stepABAC hc h0 h1 A.1 A.2
  have hf := F.fanC (θ := θ + α) h0 n (fun j hj => by
    have := h (j + 1) (by omega) (by omega)
    have e : θ + ((j + 1 : ℕ) : ℝ) * α = θ + α + j * α := by push_cast; ring
    rwa [e] at this)
  have e : θ + ((2 * n + 1 : ℕ) : ℝ) * α = θ + α + (2 * n : ℕ) * α := by push_cast; ring
  rw [e]
  exact ReflTransGen.head st hf

private lemma Fr.perpAB (F : Fr v O X Y l α β b) (y : ℝ) :
    reflectDir (dir v (SAB O X Y 0 y).s) (SAB O X Y 0 y).d = -(SAB O X Y 0 y).d := by
  show reflectDir (dir v 2) (sin 0 • X + cos 0 • Y) = -(sin 0 • X + cos 0 • Y)
  rw [F.reflX, sin_zero]
  module

private lemma Fr.perpAC (F : Fr v O X Y l α β b) (y : ℝ) :
    reflectDir (dir v (SAC O X Y α 0 y).s) (SAC O X Y α 0 y).d = -(SAC O X Y α 0 y).d := by
  show reflectDir (dir v 1) (sin (0 + α) • X + (-cos (0 + α)) • Y)
    = -(sin (0 + α) • X + (-cos (0 + α)) • Y)
  rw [F.dir1, zero_add]
  have hb := F.b0
  have hsq := sin_sq_add_cos_sq α
  rw [F.refl (z₁ := -sin α) (z₂ := cos α) 0]
  · module
  · have : -(b * cos α) * -(b * cos α) + -(b * sin α) * -(b * sin α) = b * b := by
      linear_combination b * b * hsq
    rw [this]
    positivity
  · ring
  · ring
  · ring

/-! ## Inequalities -/

private lemma Fr.ineq1 (F : Fr v O X Y l α β b) {f : ℝ} (hn : cos (f + β) < 0) :
    cos f < b * cos (f - α) := by
  have hs := F.sab
  have h : (b * cos (f - α) - cos f) * sin (α + β) = -(sin α * cos (f + β)) := by
    have : (b * cos (f - α) - cos f) * sin (α + β)
        = sin β * cos (f - α) - cos f * sin (α + β) := by
      linear_combination cos (f - α) * F.hb
    rw [this, cos_sub, sin_add, cos_add]
    ring
  have h2 : 0 < (b * cos (f - α) - cos f) * sin (α + β) := by
    rw [h]
    nlinarith [mul_pos F.sa (neg_pos.mpr hn)]
  have := (pos_iff_pos_of_mul_pos h2).mpr hs
  linarith

private lemma Fr.ineq3 (F : Fr v O X Y l α β b) : b * cos (2 * β + α) < cos (2 * β) := by
  have hs := F.sab
  have h : (cos (2 * β) - b * cos (2 * β + α)) * sin (α + β) = sin α * cos β := by
    have : (cos (2 * β) - b * cos (2 * β + α)) * sin (α + β)
        = cos (2 * β) * sin (α + β) - sin β * cos (2 * β + α) := by
      linear_combination (-cos (2 * β + α)) * F.hb
    have hsq := sin_sq_add_cos_sq β
    rw [this, cos_add, sin_add, cos_two_mul, sin_two_mul]
    linear_combination (2 * sin α * cos β) * hsq
  have h2 : 0 < (cos (2 * β) - b * cos (2 * β + α)) * sin (α + β) := by
    rw [h]
    exact mul_pos F.sa F.cb
  have := (pos_iff_pos_of_mul_pos h2).mpr hs
  linarith

/-- The key inequality, in half angles: `g = φ / 2`. -/
private lemma Fr.ineq4 (F : Fr v O X Y l α β b) {g : ℝ} (hg : 0 < sin g)
    (hn : sin (α + 2 * β + g) < 0) :
    2 * sin β * sin (2 * g + β) + b * cos (2 * β + α) < b * cos (2 * g - α) := by
  have hs := F.sab
  have h : (b * cos (2 * g - α) - 2 * sin β * sin (2 * g + β) - b * cos (2 * β + α))
      * sin (α + β) = -(2 * sin g * sin β * sin (α + 2 * β + g)) := by
    have h1 : (b * cos (2 * g - α) - 2 * sin β * sin (2 * g + β) - b * cos (2 * β + α))
        * sin (α + β) = sin β * (cos (2 * g - α) - cos (2 * β + α)
          - 2 * sin (2 * g + β) * sin (α + β)) := by
      linear_combination (cos (2 * g - α) - cos (2 * β + α)) * F.hb
    have h2 : cos (2 * g - α) - cos (2 * β + α) = 2 * sin (g + β) * sin (α + β - g) := by
      have a1 := cos_sub (g + β) (α + β - g)
      have a2 := cos_add (g + β) (α + β - g)
      rw [show (g + β) - (α + β - g) = 2 * g - α by ring] at a1
      rw [show (g + β) + (α + β - g) = 2 * β + α by ring] at a2
      linear_combination a1 - a2
    have h3 : sin (g + β) * sin (α + β - g) - sin (2 * g + β) * sin (α + β)
        = -(sin g * sin (α + 2 * β + g)) := by
      have hsq := sin_sq_add_cos_sq g
      rw [show 2 * g + β = g + (g + β) by ring,
        show α + 2 * β + g = (α + β) + (g + β) by ring, sin_sub, sin_add g (g + β),
        sin_add (α + β) (g + β)]
      ring
    rw [h1, h2]
    linear_combination (2 * sin β) * h3
  have h2 : 0 < (b * cos (2 * g - α) - 2 * sin β * sin (2 * g + β) - b * cos (2 * β + α))
      * sin (α + β) := by
    rw [h]
    nlinarith [mul_pos (mul_pos hg F.sb) (neg_pos.mpr hn)]
  have := (pos_iff_pos_of_mul_pos h2).mpr hs
  linarith

/-- `cos θ ≥ cos M` when `|θ| ≤ M ≤ π`. -/
private lemma cos_ge_of_abs {θ M : ℝ} (h1 : -M ≤ θ) (h2 : θ ≤ M) (hM : M ≤ π) : cos M ≤ cos θ := by
  rw [← cos_abs θ]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hM (abs_le.mpr ⟨h1, h2⟩)

/-! ## The exceptional lines `m α + 2 β = π` -/

private lemma Fr.on_line (F : Fr v O X Y l α β b) (hβ : π / 4 < β) (m : ℕ)
    (hm : m * α + 2 * β = π) : HasPeriodicBilliardPath v := by
  have hpi := pi_pos
  have hα := F.ha
  have hab := F.hab
  have hb0 := F.b0
  have hb1 := F.b1
  have hcb := F.cb
  have hsb := F.sb
  -- `θ = (m - 1) α`, `f = m α = π - 2 β`
  have hn : cos (π - 2 * β - α + α + β) < 0 := by
    rw [show π - 2 * β - α + α + β = π - β by ring, cos_pi_sub]
    linarith
  have hθ : 0 < cos (π - 2 * β - α) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hlow : 0 < cos (π - 2 * β - α + α) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have i1 : cos (π - 2 * β - α + α) < b * cos (π - 2 * β - α) := by
    have := F.ineq1 hn
    rwa [show π - 2 * β - α + α - α = π - 2 * β - α by ring] at this
  obtain ⟨x, hx1, hx2⟩ := exists_between i1
  have hx0 : 0 < x := hlow.trans hx1
  have hxb : x < 1 := by nlinarith [cos_le_one (π - 2 * β - α)]
  have hsum : 2 * sin β * sin (π - 2 * β - α + α + β) = 1 + cos (π - 2 * β - α + α) := by
    rw [show π - 2 * β - α + α + β = π - β by ring,
      show π - 2 * β - α + α = π - 2 * β by ring, sin_pi_sub, cos_pi_sub, cos_two_mul]
    linear_combination 2 * sin_sq_add_cos_sq β
  have cor : TransGen (Step v) (SAC O X Y α (π - 2 * β - α) x)
      (SAB O X Y 0 (1 + cos (π - 2 * β - α + α) - x)) := by
    apply F.corner hθ hx0 hx2 hx1 hn
    · ring
    · rw [hsum]
    · simp
    · linarith
    · rw [cos_zero]
      linarith
  have fanok : ∀ t : ℝ, 0 ≤ t → t ≤ π - 2 * β - α → 0 < cos t ∧ x < b * cos t := by
    intro t h1 h2
    have h3 : cos (π - 2 * β - α) ≤ cos t :=
      cos_ge_of_abs (by linarith) h2 (by linarith)
    exact ⟨by linarith, by nlinarith⟩
  have hm2 : 2 ≤ m := by
    by_contra hc
    have : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
    nlinarith
  rcases Nat.even_or_odd' m with ⟨i, hi | hi⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have e : ((2 * n + 1 : ℕ) : ℝ) * α = π - 2 * β - α := by
      have : (m : ℝ) = 2 * (n + 1) := by exact_mod_cast hi
      rw [this] at hm
      push_cast
      linarith
    have fan := F.fanB (θ := 0) hx0 (by simp) (by simpa using hxb) n (by
      intro j _ hj
      have hj' : (j : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hj
      rw [zero_add]
      refine fanok _ (by positivity) ?_
      rw [← e]
      exact mul_le_mul_of_nonneg_right hj' hα.le)
    rw [zero_add, e] at fan
    exact periodic_of_perp F.dir_ne (TransGen.trans_right fan cor) (F.perpAB x) (F.perpAB _)
  · have e : ((2 * i : ℕ) : ℝ) * α = π - 2 * β - α := by
      have : (m : ℝ) = 2 * i + 1 := by exact_mod_cast hi
      rw [this] at hm
      push_cast
      linarith
    have fan := F.fanC (θ := 0) hx0 i (by
      intro j hj
      have hj' : (j : ℝ) ≤ ((2 * i : ℕ) : ℝ) := by exact_mod_cast hj
      rw [zero_add]
      refine fanok _ (by positivity) ?_
      rw [← e]
      exact mul_le_mul_of_nonneg_right hj' hα.le)
    rw [zero_add, e] at fan
    exact periodic_of_perp F.dir_ne (TransGen.trans_right fan cor) (F.perpAC x) (F.perpAB _)

/-! ## The open strips `(2n+2) α < 2π - 4β < (2n+4) α` -/

set_option maxHeartbeats 2000000 in
private lemma Fr.strip (F : Fr v O X Y l α β b) (hβ : 3 * π / 8 ≤ β) (n : ℕ)
    (h1 : (2 * n + 2) * α < 2 * π - 4 * β) (h2 : 2 * π - 4 * β < (2 * n + 4) * α) :
    HasPeriodicBilliardPath v := by
  have hpi := pi_pos
  have hα := F.ha
  have hab := F.hab
  have hb0 := F.b0
  have hb1 := F.b1
  have hcb := F.cb
  have hsb := F.sb
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (n + 1) * α := ⟨_, rfl⟩
  have hgα : α ≤ g := by
    rw [hg]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h1' : 2 * g < 2 * π - 4 * β := by rw [hg]; linarith
  have h2' : 2 * π - 4 * β < 2 * g + 2 * α := by rw [hg]; linarith
  have ek : ((2 * n + 1 : ℕ) : ℝ) * α = 2 * g - α := by
    rw [hg]; push_cast; ring
  -- P = 2 sin β sin (2 g + β)
  have hP : 2 * sin β * sin (2 * g + β) = cos (2 * g) - cos (2 * g + 2 * β) := by
    have a1 := cos_sub (2 * g + β) β
    have a2 := cos_add (2 * g + β) β
    rw [show (2 * g + β) - β = 2 * g by ring] at a1
    rw [show (2 * g + β) + β = 2 * g + 2 * β by ring] at a2
    linear_combination a2 - a1
  have hn : cos (2 * g + β) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have i1 : cos (2 * g) < b * cos (2 * g - α) := F.ineq1 hn
  have c2 : cos (2 * g + 2 * β) < cos (2 * β) := by
    have h3 : cos (2 * g + 2 * β) = cos (2 * π - (2 * g + 2 * β)) := by
      rw [cos_two_pi_sub]
    by_cases hc : 2 * g + 2 * β ≤ π
    · exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) hc (by linarith)
    · rw [h3]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have i2 : cos (2 * g) < 2 * sin β * sin (2 * g + β) + cos (2 * β) := by rw [hP]; linarith
  have i3 := F.ineq3
  have i4 : 2 * sin β * sin (2 * g + β) + b * cos (2 * β + α) < b * cos (2 * g - α) := by
    apply F.ineq4
    · exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · have : sin (α + 2 * β + g) = -sin (α + 2 * β + g - π) := by
        rw [sin_sub_pi, neg_neg]
      rw [this]
      have := sin_pos_of_pos_of_lt_pi (show 0 < α + 2 * β + g - π by linarith) (by linarith)
      linarith
  obtain ⟨x, hx1, hx2⟩ := exists_between
    (show max (cos (2 * g)) (2 * sin β * sin (2 * g + β) + b * cos (2 * β + α))
      < min (b * cos (2 * g - α)) (2 * sin β * sin (2 * g + β) + cos (2 * β)) from
      max_lt (lt_min i1 i2) (lt_min i4 (by linarith)))
  obtain ⟨hx1, hx3⟩ := max_lt_iff.mp hx1
  obtain ⟨hx2, hx4⟩ := lt_min_iff.mp hx2
  have hlow : 0 < cos (2 * g) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hx0 : 0 < x := hlow.trans hx1
  have hc2 : cos (2 * β) < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hxb : x < 1 := by nlinarith [cos_le_one (2 * g - α)]
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * sin β * sin (2 * g + β) - x := ⟨_, rfl⟩
  have hy0 : 0 < y := by linarith
  have hck : 0 < cos (2 * g - α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- first fan
  have fan1 := F.fanB (θ := 0) hx0 (by simp) (by simpa using hxb) n (by
    intro j _ hj
    have hj' : (j : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hj
    have hj2 : (j : ℝ) * α ≤ 2 * g - α := by
      rw [← ek]
      exact mul_le_mul_of_nonneg_right hj' hα.le
    have hj0 : 0 ≤ (j : ℝ) * α := by positivity
    rw [zero_add]
    have h3 : cos (2 * g - α) ≤ cos (j * α) := cos_ge_of_abs (by linarith) hj2 (by linarith)
    exact ⟨by linarith, by nlinarith⟩)
  rw [zero_add, ek] at fan1
  -- first corner
  have hc0 : cos (π - 2 * β - 2 * g) = -cos (2 * g + 2 * β) := by
    rw [show π - 2 * β - 2 * g = π - (2 * g + 2 * β) by ring, cos_pi_sub]
  have hc0pos : 0 < cos (π - 2 * β - 2 * g) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hy1 : y < cos (π - 2 * β - 2 * g) := by rw [hc0, hy, hP]; linarith
  have cor1 : TransGen (Step v) (SAC O X Y α (2 * g - α) x) (SAB O X Y (π - 2 * β - 2 * g) y) := by
    apply F.corner hck hx0 hx2
    · rwa [sub_add_cancel]
    · rwa [sub_add_cancel]
    · ring
    · rw [sub_add_cancel]; exact hy
    · exact hc0pos
    · exact hy0
    · exact hy1
  -- second fan
  have hcl : cos (π - 2 * β - α) = -cos (2 * β + α) := by
    rw [show π - 2 * β - α = π - (2 * β + α) by ring, cos_pi_sub]
  have hclpos : 0 < cos (π - 2 * β - α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hyl : y < b * cos (π - 2 * β - α) := by rw [hcl]; linarith
  have fan2 := F.fanB (θ := π - 2 * β - 2 * g) hy0 hc0pos hy1 n (by
    intro j hj1 hj
    have hj' : (j : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj2 : (j : ℝ) * α ≤ 2 * g - α := by
      rw [← ek]
      exact mul_le_mul_of_nonneg_right hj' hα.le
    have hj0 : α ≤ (j : ℝ) * α := by nlinarith
    have h3 : cos (π - 2 * β - α) ≤ cos (π - 2 * β - 2 * g + j * α) :=
      cos_ge_of_abs (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by nlinarith⟩)
  rw [ek, show π - 2 * β - 2 * g + (2 * g - α) = π - 2 * β - α by ring] at fan2
  -- second corner
  have hsq := sin_sq_add_cos_sq β
  have htwo := cos_two_mul β
  have cor2 : TransGen (Step v) (SAC O X Y α (π - 2 * β - α) y)
      (SAB O X Y 0 (2 * sin β * sin (π - 2 * β - α + α + β) - y)) := by
    have es : sin (π - 2 * β - α + α + β) = sin β := by
      rw [show π - 2 * β - α + α + β = π - β by ring, sin_pi_sub]
    have hss : 2 * sin β * sin β = 1 - cos (2 * β) := by
      rw [htwo]; linear_combination 2 * hsq
    apply F.corner hclpos hy0 hyl
    · rw [show π - 2 * β - α + α = π - 2 * β by ring, cos_pi_sub]
      linarith
    · rw [show π - 2 * β - α + α + β = π - β by ring, cos_pi_sub]
      linarith
    · ring
    · rfl
    · simp
    · rw [es, hss]
      have : -1 ≤ cos (2 * β + α) := neg_one_le_cos _
      nlinarith
    · rw [es, hss, cos_zero]
      linarith
  have total := TransGen.trans (TransGen.trans_right fan1 cor1) (TransGen.trans_right fan2 cor2)
  exact periodic_of_perp F.dir_ne total (F.perpAB x) (F.perpAB _)

/-- Main theorem in coordinates. -/
private lemma Fr.main (F : Fr v O X Y l α β b) (hβ : 3 * π / 8 ≤ β) : HasPeriodicBilliardPath v := by
  have hpi := pi_pos
  have hα := F.ha
  have hab := F.hab
  have hex : ∃ n : ℕ, 2 * π - 4 * β ≤ (2 * n + 2) * α := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * π - 4 * β) / α)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hα] at hn
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  classical
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hspec
    push_cast at hspec
    linarith
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin := Nat.find_min hex (show n < Nat.find hex by omega)
  rw [hn] at hspec
  push_cast at hspec
  rw [not_le] at hmin
  rcases hspec.lt_or_eq with hlt | heq
  · exact F.strip hβ n hmin (by linarith)
  · apply F.on_line (by linarith) (n + 2)
    push_cast
    linarith

/-! ## Arbitrary triangles -/

/-- Every nondegenerate triangle has such a frame. -/
private lemma exists_frame (hv : AffineIndependent ℝ v)
    (hobt : EuclideanGeometry.angle (v 1) (v 0) (v 2) + EuclideanGeometry.angle (v 0) (v 1) (v 2)
      < π / 2) :
    ∃ O X Y l b, Fr v O X Y l (EuclideanGeometry.angle (v 1) (v 0) (v 2))
      (EuclideanGeometry.angle (v 0) (v 1) (v 2)) b := by
  have hX : v 1 - v 0 ≠ 0 := sub_ne_zero.mpr (hv.injective.ne (by decide))
  set X := v 1 - v 0 with hXdef
  set Z := v 2 - v 0 with hZdef
  have hl : 0 < (inner ℝ X X : ℝ) := real_inner_self_pos.mpr hX
  set l : ℝ := inner ℝ X X with hldef
  set p : ℝ := inner ℝ Z X / l with hp
  set W := Z - p • X with hW
  have hWX : inner ℝ W X = (0 : ℝ) := by
    rw [hW, inner_sub_left, real_inner_smul_left, ← hldef, hp, div_mul_cancel₀ _ hl.ne', sub_self]
  have hW0 : W ≠ 0 := by
    intro h0
    have hZ : Z = p • X := sub_eq_zero.mp h0
    have hvv : v = ![v 0, v 1, v 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hvv, affineIndependent_iff_not_collinear_set] at hv
    apply hv
    rw [collinear_iff_of_mem (p₀ := v 0) (by simp)]
    refine ⟨X, ?_⟩
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [hXdef]⟩
    · exact ⟨p, by rw [← hZ]; simp [hZdef]⟩
  have hw : 0 < (inner ℝ W W : ℝ) := real_inner_self_pos.mpr hW0
  set w : ℝ := inner ℝ W W with hwdef
  set r : ℝ := √(w / l) with hr
  have hr0 : 0 < r := sqrt_pos.mpr (div_pos hw hl)
  have hr2 : r * r = w / l := mul_self_sqrt (div_pos hw hl).le
  have hZe : Z = p • X + W := by rw [hW]; abel
  have hXW : inner ℝ X W = (0 : ℝ) := by rw [real_inner_comm]; exact hWX
  have hwl : w = r * r * l := by rw [hr2, div_mul_cancel₀ _ hl.ne']
  -- norms
  have nX : ‖X‖ = √l := by rw [hldef, real_inner_self_eq_norm_sq, sqrt_sq (norm_nonneg _)]
  have hsl : 0 < √l := sqrt_pos.mpr hl
  have hsl2 : √l * √l = l := mul_self_sqrt hl.le
  have hpr : 0 < p * p + r * r := by nlinarith [mul_self_nonneg p, mul_pos hr0 hr0]
  have hqr : 0 < (1 - p) * (1 - p) + r * r := by
    nlinarith [mul_self_nonneg (1 - p), mul_pos hr0 hr0]
  set ρ : ℝ := √(p * p + r * r) with hρ
  set σ : ℝ := √((1 - p) * (1 - p) + r * r) with hσ
  have hρ0 : 0 < ρ := sqrt_pos.mpr hpr
  have hσ0 : 0 < σ := sqrt_pos.mpr hqr
  have hρ2 : ρ * ρ = p * p + r * r := mul_self_sqrt hpr.le
  have hσ2 : σ * σ = (1 - p) * (1 - p) + r * r := mul_self_sqrt hqr.le
  have nZ : ‖Z‖ = ρ * √l := by
    have h : ‖Z‖ * ‖Z‖ = (ρ * √l) * (ρ * √l) := by
      rw [← real_inner_self_eq_norm_mul_norm]
      nth_rewrite 1 [hZe]
      nth_rewrite 1 [hZe]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hWX, hXW, ← hldef, ← hwdef]
      linear_combination hwl - l * hρ2 - ρ * ρ * hsl2
    exact (mul_self_inj (norm_nonneg _) (by positivity)).mp h
  have nZX : ‖Z - X‖ = σ * √l := by
    have h : ‖Z - X‖ * ‖Z - X‖ = (σ * √l) * (σ * √l) := by
      rw [← real_inner_self_eq_norm_mul_norm]
      have e : Z - X = (p - 1) • X + W := by rw [hZe]; module
      rw [e]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hWX, hXW, ← hldef, ← hwdef]
      linear_combination hwl - l * hσ2 - σ * σ * hsl2
    exact (mul_self_inj (norm_nonneg _) (by positivity)).mp h
  set A := EuclideanGeometry.angle (v 1) (v 0) (v 2) with hA
  set B := EuclideanGeometry.angle (v 0) (v 1) (v 2) with hB
  have cA : cos A = p / ρ := by
    have h : cos A = inner ℝ X Z / (‖X‖ * ‖Z‖) := InnerProductGeometry.cos_angle X Z
    have h2 : inner ℝ X Z = p * l := by
      rw [hZe, inner_add_right, real_inner_smul_right, hXW, ← hldef, add_zero]
    rw [h, h2, nX, nZ, div_eq_div_iff (by positivity) hρ0.ne']
    linear_combination (-(p * ρ)) * hsl2
  have cB : cos B = (1 - p) / σ := by
    have e1 : v 0 - v 1 = -X := by rw [hXdef]; abel
    have e2 : v 2 - v 1 = Z - X := by rw [hXdef, hZdef]; abel
    have h : cos B = inner ℝ (v 0 - v 1) (v 2 - v 1) / (‖v 0 - v 1‖ * ‖v 2 - v 1‖) :=
      InnerProductGeometry.cos_angle _ _
    have h2 : inner ℝ (-X) (Z - X) = (1 - p) * l := by
      rw [inner_neg_left, inner_sub_right, hZe, inner_add_right, real_inner_smul_right, hXW,
        ← hldef]
      ring
    rw [h, e1, e2, h2, norm_neg, nX, nZX, div_eq_div_iff (by positivity) hσ0.ne']
    linear_combination (-((1 - p) * σ)) * hsl2
  have sA : sin A = r / ρ := by
    have h0 : 0 ≤ sin A := sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)
    have h1 : sin A * sin A = r / ρ * (r / ρ) := by
      have hh := sin_sq_add_cos_sq A
      rw [cA] at hh
      have h3 : r / ρ * (r / ρ) = 1 - (p / ρ) ^ 2 := by
        field_simp
        linear_combination -hρ2
      rw [h3]
      linear_combination hh
    exact (mul_self_inj h0 (by positivity)).mp h1
  have sB : sin B = r / σ := by
    have h0 : 0 ≤ sin B := sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)
    have h1 : sin B * sin B = r / σ * (r / σ) := by
      have hh := sin_sq_add_cos_sq B
      rw [cB] at hh
      have h3 : r / σ * (r / σ) = 1 - ((1 - p) / σ) ^ 2 := by
        field_simp
        linear_combination -hσ2
      rw [h3]
      linear_combination hh
    exact (mul_self_inj h0 (by positivity)).mp h1
  have pos_of_sin : ∀ t : ℝ, 0 ≤ t → 0 < sin t → 0 < t := by
    intro t h0 h1
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h, sin_zero] at h1
      exact absurd h1 (lt_irrefl _)
  refine ⟨v 0, X, r⁻¹ • W, l, ρ, ?_⟩
  refine ⟨hl, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, hobt⟩
  · rw [real_inner_smul_left, real_inner_smul_right, ← hwdef, hwl]
    field_simp
  · rw [real_inner_smul_right, hXW, mul_zero]
  · rw [hXdef]; abel
  · have e1 : ρ * (p / ρ) = p := by field_simp
    have e2 : ρ * (r / ρ) = r := by field_simp
    rw [cA, sA, e1, e2, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, ← hZe, hZdef]
    abel
  · rw [sin_add, sA, sB, cA, cB]
    field_simp
    ring
  · exact pos_of_sin _ (EuclideanGeometry.angle_nonneg _ _ _) (by rw [sA]; positivity)
  · exact pos_of_sin _ (EuclideanGeometry.angle_nonneg _ _ _) (by rw [sB]; positivity)

/--  An obtuse triangle one of whose acute angles is at least `3π/8 = 67.5°` has a
periodic billiard path. -/
private lemma large_angle (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v)
    (hobt : EuclideanGeometry.angle (v 1) (v 0) (v 2) + EuclideanGeometry.angle (v 0) (v 1) (v 2)
      < π / 2)
    (hβ : 3 * π / 8 ≤ EuclideanGeometry.angle (v 0) (v 1) (v 2)) :
    HasPeriodicBilliardPath v := by
  obtain ⟨O, X, Y, l, b, F⟩ := exists_frame hv hobt
  exact F.main hβ

/--  An obtuse triangle with acute angles `α`, `β > π/4` and `m α + 2 β = π` for a
natural number `m` has a periodic billiard path. -/
private lemma on_line (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) (m : ℕ)
    (hobt : EuclideanGeometry.angle (v 1) (v 0) (v 2) + EuclideanGeometry.angle (v 0) (v 1) (v 2)
      < π / 2)
    (hβ : π / 4 < EuclideanGeometry.angle (v 0) (v 1) (v 2))
    (hm : m * EuclideanGeometry.angle (v 1) (v 0) (v 2)
      + 2 * EuclideanGeometry.angle (v 0) (v 1) (v 2) = π) :
    HasPeriodicBilliardPath v := by
  obtain ⟨O, X, Y, l, b, F⟩ := exists_frame hv hobt
  exact F.on_line hβ m hm


/-! # Part II: angles just below `π / n`, `n` even -/

private lemma Fr.stepACBC (F : Fr v O X Y l α β b) {θ x f s : ℝ} (hc : 0 < cos θ) (h0 : 0 < x)
    (h1 : x < b * cos θ) (hf : f = θ + α) (hx : cos f < x) (hn : cos (f + β) < 0)
    (hsN0 : s * (-cos (f + β)) = x - cos f) :
    Step v (SAC O X Y α θ x) (SBC O X Y β f s) := by
  obtain ⟨a, ha, hasin, e1, e2⟩ := F.fromB
  have hsab := F.sab
  have hsb := F.sb
  obtain ⟨N, hN⟩ : ∃ N, N = -cos (f + β) := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; linarith
  have hsN : s * N = x - cos f := by rw [hN]; exact hsN0
  have hs0 : 0 < s := (pos_iff_pos_of_mul_pos (by rw [hsN]; linarith)).mpr hNpos
  have hsqb := sin_sq_add_cos_sq β
  have hsqa := sin_sq_add_cos_sq α
  have apex : b * cos θ = cos f + a * N := by
    have hθ : θ = f - α := by linarith
    have : (b * cos θ - (cos f + a * N)) * sin (α + β) = 0 := by
      have h3 : (b * cos θ - (cos f + a * N)) * sin (α + β)
          = sin β * cos θ - cos f * sin (α + β) - sin α * N := by
        linear_combination cos θ * F.hb - N * hasin
      rw [h3, hN, hθ, cos_sub, sin_add, cos_add]
      ring
    have := (mul_eq_zero.mp this).resolve_right hsab.ne'
    linarith
  have hsa : s < a := by
    by_contra hcon
    nlinarith [not_lt.mp hcon]
  have legal0 : Legal v (SBC O X Y β f s) := F.legalBC ha e1 e2 hs0 hsa
  refine ⟨F.legalAC hc h0 h1, legal0, by show (0 : Fin 3) ≠ 1; decide,
    ⟨(b - x / cos θ) * sin (α + β) / N, ?_, ?_⟩, ?_⟩
  · have : x / cos θ < b := (div_lt_iff₀ hc).mpr h1
    have : 0 < b - x / cos θ := by linarith
    positivity
  · show O + ((1 - s * cos β) • X + (s * sin β) • Y)
      - (O + ((x / cos θ * cos α) • X + (x / cos θ * sin α) • Y))
      = _ • (sin (θ + α) • X + (-cos (θ + α)) • Y)
    rw [← hf]
    obtain ⟨r, hr⟩ : ∃ r, r = x / cos θ := ⟨_, rfl⟩
    have hrx : r * cos θ = x := by rw [hr]; exact div_mul_cancel₀ _ hc.ne'
    rw [← hr]
    have hcθ : cos θ = cos f * cos α + sin f * sin α := by
      rw [show θ = f - α by linarith, cos_sub]
    have hsN' : s * N = r * (cos f * cos α + sin f * sin α) - cos f := by
      rw [hsN, ← hrx, hcθ]
    have g1 : 1 - s * cos β = r * cos α + (b - r) * sin (α + β) / N * sin f := by
      have hh : (1 - s * cos β - r * cos α) * N = (b - r) * sin (α + β) * sin f := by
        have hbb : (b - r) * sin (α + β) = sin β - r * sin (α + β) := by
          linear_combination F.hb
        rw [hbb]
        have : (1 - s * cos β - r * cos α) * N
            = N * (1 - r * cos α) - cos β * (s * N) := by ring
        rw [this, hsN', hN, cos_add, sin_add]
        ring
      field_simp
      linear_combination hh
    have g2 : s * sin β = r * sin α - (b - r) * sin (α + β) / N * cos f := by
      have hh : (r * sin α - s * sin β) * N = (b - r) * sin (α + β) * cos f := by
        have hbb : (b - r) * sin (α + β) = sin β - r * sin (α + β) := by
          linear_combination F.hb
        rw [hbb]
        have : (r * sin α - s * sin β) * N
            = N * (r * sin α) - sin β * (s * N) := by ring
        rw [this, hsN', hN, cos_add, sin_add]
        ring
      field_simp
      linear_combination -hh
    rw [g1, g2]
    module
  · show sin (f + 2 * β) • X + cos (f + 2 * β) • Y
      = reflectDir (dir v 0) (sin (θ + α) • X + (-cos (θ + α)) • Y)
    rw [← hf, F.dir0, e1, e2]
    symm
    have t1 : sin (f + 2 * β) = 2 * sin (f + β) * cos β - sin f := by
      rw [show f + 2 * β = f + β + β by ring, sin_add (f + β) β, sin_add, cos_add]
      linear_combination (-sin f) * hsqb
    have t2 : cos (f + 2 * β) = -(2 * sin (f + β) * sin β) + cos f := by
      rw [show f + 2 * β = f + β + β by ring, cos_add (f + β) β, sin_add, cos_add]
      linear_combination (cos f) * hsqb
    apply F.refl (-(2 * sin (f + β) / a))
    · have : -(a * cos β) * -(a * cos β) + a * sin β * (a * sin β) = a * a := by
        linear_combination a * a * hsqb
      rw [this]
      positivity
    · rw [sin_add]
      field_simp
      linear_combination (sin f * cos β + cos f * sin β) * hsqb
    · rw [t1]
      field_simp
    · rw [t2]
      field_simp
      ring

/-! ## Exchanging `v 0` and `v 1` -/

private def sw : Fin 3 → Fin 3 := ![1, 0, 2]

private def tauSt (a : St) : St := ⟨sw a.s, a.q, a.d⟩

private lemma sideEnds_sw (v : Fin 3 → Plane) (j : Fin 3) :
    sideEnds (fun i => v (sw i)) j = ((sideEnds v (sw j)).2, (sideEnds v (sw j)).1) := by
  fin_cases j <;> rfl

private lemma reflectDir_neg_left (u w : Plane) : reflectDir (-u) w = reflectDir u w := by
  unfold reflectDir
  rw [inner_neg_right, inner_neg_neg, smul_neg]
  simp only [mul_neg, neg_div, neg_smul, neg_neg]

private lemma Step.flip {v : Fin 3 → Plane} {a c : St} (h : Step (fun i => v (sw i)) a c) :
    Step v (tauSt a) (tauSt c) := by
  obtain ⟨ha, hb, hne, ht, hd⟩ := h
  have leg : ∀ e : St, Legal (fun i => v (sw i)) e → Legal v (tauSt e) := by
    intro e he
    unfold Legal at he ⊢
    rw [sideEnds_sw, openSegment_symm] at he
    exact he
  have inj : ∀ i j : Fin 3, i ≠ j → sw i ≠ sw j := by decide
  refine ⟨leg a ha, leg c hb, inj _ _ hne, ht, ?_⟩
  show c.d = reflectDir (dir v (sw c.s)) a.d
  rw [hd]
  have : dir (fun i => v (sw i)) c.s = -dir v (sw c.s) := by
    unfold dir
    rw [sideEnds_sw, neg_sub]
  rw [this, reflectDir_neg_left]

private lemma Fr.swap (F : Fr v O X Y l α β b) {a : ℝ} (hasin : a * sin (α + β) = sin α)
    (e1 : b * cos α - 1 = -(a * cos β)) (e2 : b * sin α = a * sin β) :
    Fr (fun i => v (sw i)) (O + X) (-X) Y l β α a where
  hl := F.hl
  XX := by rw [inner_neg_neg]; exact F.XX
  YY := F.YY
  XY := by rw [inner_neg_left, F.XY, neg_zero]
  v0 := F.v1
  v1 := by
    show v 0 = _
    rw [F.v0]
    abel
  v2 := by
    show v 2 = _
    have e1' : b * cos α = 1 - a * cos β := by linarith
    rw [F.v2, e1', e2]
    module
  hb := by rw [add_comm β α]; exact hasin
  ha := F.hβ
  hβ := F.ha
  hab := by rw [add_comm]; exact F.hab

private lemma tau_SAB {θ y : ℝ} (hc : cos θ ≠ 0) :
    tauSt (SAB (O + X) (-X) Y (-θ) (cos θ - y)) = SAB O X Y θ y := by
  have e : O + X + (((cos θ - y) / cos (-θ)) • (-X) + (0 : ℝ) • Y)
      = O + ((y / cos θ) • X + (0 : ℝ) • Y) := by
    have : (cos θ - y) / cos (-θ) = 1 - y / cos θ := by
      rw [cos_neg, sub_div, div_self hc]
    rw [this]
    module
  have e' : sin (-θ) • (-X) + cos (-θ) • Y = sin θ • X + cos θ • Y := by
    rw [sin_neg, cos_neg]
    module
  show (⟨2, O + X + (((cos θ - y) / cos (-θ)) • (-X) + (0 : ℝ) • Y),
      sin (-θ) • (-X) + cos (-θ) • Y⟩ : St)
    = ⟨2, O + ((y / cos θ) • X + (0 : ℝ) • Y), sin θ • X + cos θ • Y⟩
  rw [e, e']

/-! ## Leaving the fan around `v 1` -/

private lemma Fr.rev_SAC (F : Fr v O X Y l α β b) (θ y : ℝ) :
    rev v (SAC O X Y α (-θ) y) = SAC O X Y α θ y := by
  have hb := F.b0
  have hsq := sin_sq_add_cos_sq α
  have h : reflectDir (dir v 1) (sin (-θ + α) • X + (-cos (-θ + α)) • Y)
      = (-sin (θ + α)) • X + cos (θ + α) • Y := by
    rw [F.dir1]
    apply F.refl (2 * sin θ / b)
    · have : -(b * cos α) * -(b * cos α) + -(b * sin α) * -(b * sin α) = b * b := by
        linear_combination b * b * hsq
      rw [this]
      positivity
    · rw [sin_add, cos_add, sin_neg, cos_neg]
      field_simp
      ring
    · rw [sin_add, sin_add, sin_neg, cos_neg]
      field_simp
      ring
    · rw [cos_add, cos_add, sin_neg, cos_neg]
      field_simp
      ring
  show (⟨1, O + ((y / cos (-θ) * cos α) • X + (y / cos (-θ) * sin α) • Y),
    -reflectDir (dir v 1) (sin (-θ + α) • X + (-cos (-θ + α)) • Y)⟩ : St) = ⟨1, _, _⟩
  rw [h, cos_neg]
  congr 1
  module

private lemma Fr.rev_SBC (F : Fr v O X Y l α β b) {f s θ' y' : ℝ} (hf : f = π - (θ' + β))
    (hs : s = y' / cos θ') :
    rev v (SBC O X Y β f s) = tauSt (SAC (O + X) (-X) Y β θ' y') := by
  obtain ⟨a, ha, hasin, e1, e2⟩ := F.fromB
  have hsq := sin_sq_add_cos_sq β
  have h : reflectDir (dir v 0) (sin (f + 2 * β) • X + cos (f + 2 * β) • Y)
      = sin f • X + (-cos f) • Y := by
    rw [F.dir0, e1, e2]
    have t1 : sin (f + 2 * β) = 2 * sin (f + β) * cos β - sin f := by
      rw [show f + 2 * β = f + β + β by ring, sin_add (f + β) β, sin_add, cos_add]
      linear_combination (-sin f) * hsq
    have t2 : cos (f + 2 * β) = -(2 * sin (f + β) * sin β) + cos f := by
      rw [show f + 2 * β = f + β + β by ring, cos_add (f + β) β, sin_add, cos_add]
      linear_combination (cos f) * hsq
    apply F.refl (-(2 * sin (f + β) / a))
    · have : -(a * cos β) * -(a * cos β) + a * sin β * (a * sin β) = a * a := by
        linear_combination a * a * hsq
      rw [this]
      positivity
    · rw [t1, t2, sin_add]
      field_simp
      linear_combination (-(sin f * cos β + cos f * sin β)) * hsq
    · rw [t1]
      field_simp
      ring
    · rw [t2]
      field_simp
      ring
  have g1 : sin (θ' + β) = sin f := by rw [hf, sin_pi_sub]
  have g2 : cos (θ' + β) = -cos f := by rw [hf, cos_pi_sub, neg_neg]
  show (⟨0, O + ((1 - s * cos β) • X + (s * sin β) • Y),
    -reflectDir (dir v 0) (sin (f + 2 * β) • X + cos (f + 2 * β) • Y)⟩ : St)
    = ⟨0, O + X + ((y' / cos θ' * cos β) • (-X) + (y' / cos θ' * sin β) • Y),
      sin (θ' + β) • (-X) + (-cos (θ' + β)) • Y⟩
  rw [h, ← hs, g1, g2]
  congr 1 <;> module

private lemma Fr.stepBCAC (F : Fr v O X Y l α β b) {θ' y' θ y : ℝ} (hc' : 0 < cos θ') (h0' : 0 < y')
    (hθ : θ = θ' + α + β - π) (hy : y = y' + cos (θ - α)) (hc : 0 < cos θ) (h0 : 0 < y)
    (h1 : y < b * cos θ) :
    Step v (tauSt (SAC (O + X) (-X) Y β θ' y')) (SAC O X Y α θ y) := by
  have e1 : cos (-θ + α) = cos (θ - α) := by rw [← cos_neg]; congr 1; ring
  have e2 : cos (-θ + α + β) = -cos θ' := by
    rw [show -θ + α + β = π - θ' by rw [hθ]; ring, cos_pi_sub]
  have st := F.stepACBC (θ := -θ) (x := y) (f := -θ + α) (s := y' / cos θ')
    (by rwa [cos_neg]) h0 (by rwa [cos_neg]) rfl (by rw [e1]; linarith) (by rw [e2]; linarith)
    (by rw [e1, e2, neg_neg, div_mul_cancel₀ _ hc'.ne']; linarith)
  have st' := st.rev F.dir_ne
  rw [F.rev_SAC, F.rev_SBC (θ' := θ') (y' := y') (by rw [hθ]; ring) rfl] at st'
  exact st'

/-! ## Identities and estimates -/

private lemma cos_ge_min {p q t : ℝ} (hp : -(π / 2) ≤ p) (hq : q ≤ π / 2) (h1 : p ≤ t) (h2 : t ≤ q) :
    cos p ≤ cos t ∨ cos q ≤ cos t := by
  have := pi_pos
  rcases le_total 0 t with h | h
  · exact Or.inr (cos_le_cos_of_nonneg_of_le_pi h (by linarith) h2)
  · left
    rw [← cos_neg p, ← cos_neg t]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

private lemma Fr.idB (F : Fr v O X Y l α β b) {a : ℝ} (hasin : a * sin (α + β) = sin α) (f : ℝ) :
    b * cos (f - α) = cos f - a * cos (f + β) := by
  have hs := F.sab
  have : (b * cos (f - α) - (cos f - a * cos (f + β))) * sin (α + β) = 0 := by
    have h3 : (b * cos (f - α) - (cos f - a * cos (f + β))) * sin (α + β)
        = sin β * cos (f - α) - cos f * sin (α + β) + sin α * cos (f + β) := by
      linear_combination cos (f - α) * F.hb + cos (f + β) * hasin
    rw [h3, cos_sub, sin_add, cos_add]
    ring
  have := (mul_eq_zero.mp this).resolve_right hs.ne'
  linarith

private lemma Fr.idA (F : Fr v O X Y l α β b) {a : ℝ} (hasin : a * sin (α + β) = sin α) (f : ℝ) :
    b * cos (f + α) = cos f - a * cos (f - β) := by
  have h := F.idB hasin (-f)
  rwa [show -f - α = -(f + α) by ring, show -f + β = -(f - β) by ring, cos_neg, cos_neg,
    cos_neg] at h

/-! ## The turn by `(2 m + 2) β = π - e` around `v 1` -/

private lemma Fr.turn (F : Fr v O X Y l α β b) (m : ℕ) {e θ y : ℝ} (he : (2 * m + 2) * β + e = π)
    (hc : 0 < cos θ) (h0 : 0 < y) (h1 : y < cos θ) (r1 : θ - β ≤ π / 2) (r2 : π / 2 < θ + e + β)
    (hU : b * cos (θ + α) < y) (hc2 : 0 < cos (θ + e - α))
    (hP : y < cos θ + cos (θ + e)) (hV : cos θ + cos (θ + e) - y < b * cos (θ + e - α)) :
    TransGen (Step v) (SAB O X Y θ y) (SAC O X Y α (α - θ - e) (cos θ + cos (θ + e) - y)) := by
  obtain ⟨a, ha, hasin, e1, e2⟩ := F.fromB
  have hpi := pi_pos
  have hβ := F.hβ
  have F' := F.swap hasin e1 e2
  have idA := F.idA hasin θ
  have idB := F.idB hasin (θ + e)
  have last : -θ + ((2 * m + 1 : ℕ) : ℝ) * β = π - (θ + e + β) := by
    push_cast
    linarith
  have a1 : cos θ - y < a * cos (-θ + β) := by
    rw [show -θ + β = -(θ - β) by ring, cos_neg]
    linarith
  have a2 : cos θ - y < a * cos (π - (θ + e + β)) := by
    rw [cos_pi_sub]
    linarith
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m + 1 →
      0 < cos (-θ + j * β) ∧ cos θ - y < a * cos (-θ + j * β) := by
    intro j hj1 hj2
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hj2
    have b1 : -θ + β ≤ -θ + j * β := by nlinarith
    have b2 : -θ + j * β ≤ π - (θ + e + β) := by
      rw [← last]
      have := mul_le_mul_of_nonneg_right hj2' hβ.le
      linarith
    have b3 : cos θ - y < a * cos (-θ + j * β) := by
      rcases cos_ge_min (by linarith) (by linarith) b1 b2 with h | h
      · have := mul_le_mul_of_nonneg_left h ha.le
        linarith
      · have := mul_le_mul_of_nonneg_left h ha.le
        linarith
    have b4 : 0 < a * cos (-θ + j * β) := by linarith
    exact ⟨(pos_iff_pos_of_mul_pos b4).mp ha, b3⟩
  have fan := F'.fanB (θ := -θ) (y := cos θ - y) (by linarith) (by rwa [cos_neg])
    (by rw [cos_neg]; linarith) m key
  have lft : ∀ c d : St, ReflTransGen (Step (fun i => v (sw i))) c d →
      ReflTransGen (Step v) (tauSt c) (tauSt d) := by
    intro c d h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ih.tail (Step.flip h)
  have fan2 := lft _ _ fan
  rw [tau_SAB hc.ne', last] at fan2
  have hlast := key (2 * m + 1) (by omega) le_rfl
  rw [last] at hlast
  have st := F.stepBCAC (θ' := π - (θ + e + β)) (y' := cos θ - y) (θ := α - θ - e)
    (y := cos θ + cos (θ + e) - y) hlast.1 (by linarith) (by ring)
    (by rw [show α - θ - e - α = -(θ + e) by ring, cos_neg]; ring)
    (by rw [show α - θ - e = -(θ + e - α) by ring, cos_neg]; exact hc2) (by linarith)
    (by rw [show α - θ - e = -(θ + e - α) by ring, cos_neg]; exact hV)
  exact TransGen.tail' fan2 st

/-! ## Fans ending on `v 0 v 1`, and perpendicular ends -/

private lemma Fr.fanCB (F : Fr v O X Y l α β b) {θ y : ℝ} (h0 : 0 < y) (n : ℕ)
    (h : ∀ j : ℕ, j ≤ 2 * n → 0 < cos (θ + j * α) ∧ y < b * cos (θ + j * α))
    (hc : 0 < cos (θ + (2 * n + 1 : ℕ) * α)) (h1 : y < cos (θ + (2 * n + 1 : ℕ) * α)) :
    ReflTransGen (Step v) (SAC O X Y α θ y) (SAB O X Y (θ + (2 * n + 1 : ℕ) * α) y) := by
  have f := F.fanC h0 n h
  have A := h (2 * n) le_rfl
  have e : θ + ((2 * n + 1 : ℕ) : ℝ) * α = θ + ((2 * n : ℕ) : ℝ) * α + α := by push_cast; ring
  rw [e] at hc h1 ⊢
  exact f.tail (F.stepACAB A.1 h0 A.2 hc h1)

private def Perp (v : Fin 3 → Plane) (a : St) : Prop := reflectDir (dir v a.s) a.d = -a.d

private lemma Fr.start_fan (F : Fr v O X Y l α β b) {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (h0 : 0 < x)
    (hp : N * α < π / 2) (h1 : x < cos (N * α)) (h2 : x < b * cos (N * α - α)) :
    ∃ s, Perp v s ∧ ReflTransGen (Step v) s (SAB O X Y (N * α) x) := by
  have hpi := pi_pos
  have hα := F.ha
  have hb := F.b0
  have hb1 := F.b1
  have ok : ∀ j : ℕ, j + 1 ≤ N → 0 < cos (0 + j * α) ∧ x < b * cos (0 + j * α) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j * α := by positivity
    have hj2 : (j : ℝ) * α ≤ N * α - α := by nlinarith
    have h3 : cos (N * α - α) ≤ cos (0 + j * α) := by
      rw [zero_add]
      exact cos_le_cos_of_nonneg_of_le_pi hj0 (by linarith) hj2
    have h4 : x < b * cos (0 + j * α) := by nlinarith
    exact ⟨(pos_iff_pos_of_mul_pos (h0.trans h4)).mp hb, h4⟩
  have hcN : 0 < cos (N * α) := h0.trans h1
  rcases Nat.even_or_odd' N with ⟨i, hi | hi⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    refine ⟨SAB O X Y 0 x, F.perpAB x, ?_⟩
    have hx1 : x < 1 := by nlinarith [cos_le_one (N * α - α)]
    have f := F.fanB (θ := 0) h0 (by simp) (by simpa using hx1) n
      (fun j _ hj => ok j (by omega))
    have A := ok (2 * n + 1) (by omega)
    have e : (N : ℝ) * α = 0 + ((2 * n + 1 : ℕ) : ℝ) * α + α := by
      rw [hi]; push_cast; ring
    rw [e] at hcN h1 ⊢
    exact f.tail (F.stepACAB A.1 h0 A.2 hcN h1)
  · refine ⟨SAC O X Y α 0 x, F.perpAC x, ?_⟩
    have e : (N : ℝ) * α = 0 + ((2 * i + 1 : ℕ) : ℝ) * α := by rw [hi]; push_cast; ring
    rw [e] at hcN h1 ⊢
    exact F.fanCB h0 i (fun j hj => ok j (by omega)) hcN h1

private lemma Fr.end_fan (F : Fr v O X Y l α β b) {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (h0 : 0 < y)
    (hp : N * α < π / 2) (h2 : y < b * cos (N * α - α)) :
    ∃ s, Perp v s ∧ ReflTransGen (Step v) (SAC O X Y α (α - N * α) y) s := by
  have hpi := pi_pos
  have hα := F.ha
  have hb := F.b0
  have hb1 := F.b1
  have ok : ∀ j : ℕ, j + 1 ≤ N →
      0 < cos (α - N * α + j * α) ∧ y < b * cos (α - N * α + j * α) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j * α := by positivity
    have hj2 : (j : ℝ) * α ≤ N * α - α := by nlinarith
    have h3 : cos (N * α - α) ≤ cos (α - N * α + j * α) := by
      rw [← cos_neg (α - N * α + j * α)]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h4 : y < b * cos (α - N * α + j * α) := by nlinarith
    exact ⟨(pos_iff_pos_of_mul_pos (h0.trans h4)).mp hb, h4⟩
  have hy1 : y < 1 := by nlinarith [cos_le_one (N * α - α)]
  rcases Nat.even_or_odd' N with ⟨i, hi | hi⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    refine ⟨SAB O X Y 0 y, F.perpAB y, ?_⟩
    have e : α - N * α + ((2 * n + 1 : ℕ) : ℝ) * α = 0 := by rw [hi]; push_cast; ring
    have f := F.fanCB (θ := α - N * α) h0 n (fun j hj => ok j (by omega))
      (by rw [e]; simp) (by rw [e]; simpa using hy1)
    rwa [e] at f
  · refine ⟨SAC O X Y α 0 y, F.perpAC y, ?_⟩
    have e : α - N * α + ((2 * i : ℕ) : ℝ) * α = 0 := by rw [hi]; push_cast; ring
    have f := F.fanC (θ := α - N * α) h0 i (fun j hj => ok j (by omega))
    rwa [e] at f

/-- The last `N` with `N α + t < π / 2`. -/
private lemma Fr.exists_N (F : Fr v O X Y l α β b) {t : ℝ} (ht : α + t < π / 2) :
    ∃ N : ℕ, 1 ≤ N ∧ N * α + t < π / 2 ∧ π / 2 ≤ N * α + α + t := by
  have hα := F.ha
  have hex : ∃ n : ℕ, π / 2 ≤ n * α + α + t := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((π / 2 - t) / α)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hα] at hn
    linarith
  classical
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hspec
    push_cast at hspec
    linarith
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin := Nat.find_min hex (show n < Nat.find hex by omega)
  rw [not_le] at hmin
  refine ⟨Nat.find hex, by omega, ?_, hspec⟩
  rw [hn]
  push_cast
  linarith

/-! ## `β = π / n` exactly -/

private lemma Fr.exact (F : Fr v O X Y l α β b) (m : ℕ) (hm : (2 * m + 2) * β = π) (hlt : α < β) :
    HasPeriodicBilliardPath v := by
  have hpi := pi_pos
  have hα := F.ha
  have hab := F.hab
  have hb0 := F.b0
  obtain ⟨N, hN, h1, h2⟩ := F.exists_N (t := 0) (by linarith)
  have hmul : α ≤ N * α := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = N * α := ⟨_, rfl⟩
  rw [← hp] at h1 h2 hmul
  have c0 : 0 < cos p := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c1 : 0 < cos (p - α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have i1 : cos p < b * cos (p - α) :=
    F.ineq1 (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  have cU : cos (p + α) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hU : b * cos (p + α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0.le cU
  obtain ⟨x, hx1, hx2⟩ := exists_between
    (show max 0 (2 * cos p - b * cos (p - α)) < cos p from max_lt c0 (by linarith))
  obtain ⟨hx0, hx3⟩ := max_lt_iff.mp hx1
  obtain ⟨s, hs, f1⟩ := F.start_fan hN hx0 (by rw [← hp]; linarith) (by rw [← hp]; exact hx2)
    (by rw [← hp]; linarith)
  obtain ⟨z, hz, f2⟩ := F.end_fan hN (y := cos p + cos p - x) (by linarith)
    (by rw [← hp]; linarith) (by rw [← hp]; linarith)
  rw [← hp] at f1 f2
  have tu := F.turn m (e := 0) (θ := p) (y := x) (by linarith) c0 hx0 hx2 (by linarith)
    (by linarith) (by linarith) (by rwa [add_zero]) (by rw [add_zero]; linarith)
    (by rw [add_zero]; linarith)
  rw [add_zero, sub_zero] at tu
  exact periodic_of_perp F.dir_ne ((TransGen.trans_right f1 tu).trans_left f2) hs hz

/-! ## `β` slightly below `π / n` -/

set_option maxHeartbeats 4000000 in
private lemma Fr.wedge (F : Fr v O X Y l α β b) (m : ℕ) {t : ℝ} (hm : (2 * m + 2) * β + 2 * t = π)
    (ht : 0 < t) (ht1 : 4 * t ≤ α) (ht2 : α + 4 * t ≤ β)
    (hst : 2 * sin (2 * t) * sin (α + β) ≤ sin α * sin (β - α)) :
    HasPeriodicBilliardPath v := by
  have hpi := pi_pos
  have hα := F.ha
  have hab := F.hab
  have hb0 := F.b0
  have hb1 := F.b1
  have hsab := F.sab
  have hsα := F.sa
  obtain ⟨a, ha, hasin, -, -⟩ := F.fromB
  obtain ⟨N, hN, h1, h2⟩ := F.exists_N (t := t) (by linarith)
  have hmul : α ≤ N * α := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = N * α := ⟨_, rfl⟩
  rw [← hp] at h1 h2 hmul
  have sp : 0 < sin p := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have st2 : 0 < sin (2 * t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have stt : sin t < sin (2 * t) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have c0 : 0 < cos p := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c1 : 0 < cos (p - α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c2 : 0 < cos (p + 2 * t - α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c3 : 0 < cos (p - 2 * t) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c4 : 0 < cos (p + t) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c5 : 0 < cos (p - t) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c6 : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have n1 : cos (p + β) < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have n2 : cos (p + 2 * t + β) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have n3 : cos (p - 2 * t + β) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  -- sums of cosines
  have s1 : cos p + cos (p + 2 * t) = 2 * cos (p + t) * cos t := by
    have u := cos_add (p + t) t
    have w := cos_sub (p + t) t
    rw [show p + t + t = p + 2 * t by ring] at u
    rw [show p + t - t = p by ring] at w
    linear_combination u + w
  have s2 : cos p + cos (p - 2 * t) = 2 * cos (p - t) * cos t := by
    have u := cos_add (p - t) t
    have w := cos_sub (p - t) t
    rw [show p - t + t = p by ring] at u
    rw [show p - t - t = p - 2 * t by ring] at w
    linear_combination u + w
  have s3 : cos (p - 2 * t) - cos (p + 2 * t) = 2 * sin p * sin (2 * t) := by
    rw [cos_sub, cos_add]; ring
  have s4 : cos (p - t) - cos (p + t) = 2 * sin p * sin t := by
    rw [cos_sub, cos_add]; ring
  have s5 : cos (p - α) + cos (p + 2 * t - α) = 2 * cos (p + t - α) * cos t := by
    have u := cos_add (p + t - α) t
    have w := cos_sub (p + t - α) t
    rw [show p + t - α + t = p + 2 * t - α by ring] at u
    rw [show p + t - α - t = p - α by ring] at w
    linear_combination u + w
  have s6 : cos (p - α) + cos (p - 2 * t + α) = 2 * cos (p - t) * cos (t - α) := by
    have u := cos_add (p - t) (t - α)
    have w := cos_sub (p - t) (t - α)
    rw [show p - t + (t - α) = p - α by ring] at u
    rw [show p - t - (t - α) = p - 2 * t + α by ring] at w
    linear_combination u + w
  have s7 : cos (p - α) - cos (p + α) = 2 * sin p * sin α := by
    rw [cos_sub, cos_add]; ring
  -- consequences of the smallness of `t`
  have k1 : 2 * sin (2 * t) ≤ a * sin (β - α) := by
    have : 2 * sin (2 * t) * sin (α + β) ≤ a * sin (β - α) * sin (α + β) := by
      calc 2 * sin (2 * t) * sin (α + β) ≤ sin α * sin (β - α) := hst
        _ = a * sin (β - α) * sin (α + β) := by rw [← hasin]; ring
    exact le_of_mul_le_mul_right this hsab
  have k2 : 2 * sin (2 * t) < b * sin α := by
    have h3 : sin (β - α) < sin β :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have : 2 * sin (2 * t) * sin (α + β) < b * sin α * sin (α + β) := by
      calc 2 * sin (2 * t) * sin (α + β) ≤ sin α * sin (β - α) := hst
        _ < sin α * sin β := mul_lt_mul_of_pos_left h3 hsα
        _ = b * sin α * sin (α + β) := by rw [← F.hb]; ring
    exact lt_of_mul_lt_mul_right this hsab.le
  have k3 : sin α ≤ cos (p - α) := by
    rw [← cos_pi_div_two_sub]
    exact cos_ge_of_abs (by linarith) (by linarith) (by linarith)
  have k4 : cos (p - t) < b * cos (p + t - α) := by
    rw [F.idB hasin (p + t)]
    have h3 : sin (β - α) ≤ -cos (p + t + β) := by
      have : -cos (p + t + β) = sin (p + t + β - π / 2) := by
        rw [sin_sub_pi_div_two]
      rw [this]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 ha.le
    have h5 : sin p * sin t ≤ 1 * sin t :=
      mul_le_mul_of_nonneg_right (sin_le_one p)
        (sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith))
    linarith
  obtain ⟨P, hP⟩ : ∃ P, P = cos p + cos (p + 2 * t) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P - cos (p - 2 * t) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = P - b * cos (p + 2 * t - α) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Q - cos p + b * cos (p - α) := ⟨_, rfl⟩
  have hη : cos p - Q = 2 * sin p * sin (2 * t) := by rw [hQ, hP]; linarith
  have hη0 : 0 < 2 * sin p * sin (2 * t) := by positivity
  have hη1 : 2 * sin p * sin (2 * t) ≤ 2 * sin (2 * t) := by nlinarith [sin_le_one p]
  have P0 : 0 < P := by rw [hP, s1]; positivity
  have W0 : 0 < W := by
    have := mul_le_mul_of_nonneg_left k3 hb0.le
    rw [hW]; linarith
  have i1 := F.ineq1 n1
  have i2 := F.ineq1 n2
  have i3 := F.ineq1 n3
  have VW : V < W := by
    have h3 : 2 * cos (p - t) * cos t < b * (2 * cos (p + t - α) * cos t) := by
      have := mul_lt_mul_of_pos_right k4 (show 0 < 2 * cos t by linarith)
      linarith
    rw [← s2, ← s5] at h3
    rw [hV, hW, hQ]
    linarith
  have VP : V < P := by
    have := mul_pos hb0 c2
    rw [hV]; linarith
  have Vc : V < cos p := by rw [hV, hP]; linarith
  have bU : b * cos (p + α) ≤ max 0 (cos (p + α)) := by
    rcases le_total 0 (cos (p + α)) with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hb0.le h) (le_max_left _ _)
  have m1 : cos (p + α) < cos p :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have m2 : cos (p + α) ≤ cos (p + 2 * t) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have Uc : b * cos (p + α) < cos p := lt_of_le_of_lt bU (max_lt c0 m1)
  have UP : b * cos (p + α) < P := lt_of_le_of_lt bU (max_lt P0 (by rw [hP]; linarith))
  have UW : b * cos (p + α) < W := by
    have h3 : b * cos (p - α) - b * cos (p + α) = 2 * sin p * (b * sin α) := by
      linear_combination b * s7
    have h4 : 2 * sin p * sin (2 * t) < 2 * sin p * (b * sin α) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    rw [hW]; linarith
  have WH : W ≤ P - b * cos (p - 2 * t + α) := by
    have h3 : b * cos (t - α) ≤ cos t := by
      rw [F.idB hasin t]
      have : 0 ≤ cos (t + β) := cos_nonneg_of_mem_Icc ⟨by linarith [F.hβ], by linarith⟩
      have := mul_nonneg ha.le this
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * cos (p - t) by linarith)
    have h5 : b * (cos (p - α) + cos (p - 2 * t + α)) ≤ cos p + cos (p - 2 * t) := by
      rw [s6, s2]; linarith
    rw [hW, hQ]; linarith
  obtain ⟨x, hx1, hx2⟩ := exists_between
    (show max (max 0 Q) (max V (b * cos (p + α))) < min (cos p) (min P W) from
      max_lt (max_lt (lt_min c0 (lt_min P0 W0))
        (lt_min (by linarith) (lt_min (by rw [hQ]; linarith) (by rw [hW]; linarith))))
        (max_lt (lt_min Vc (lt_min VP VW)) (lt_min Uc (lt_min UP UW))))
  obtain ⟨hx1a, hx1b⟩ := max_lt_iff.mp hx1
  obtain ⟨hx0, hxQ⟩ := max_lt_iff.mp hx1a
  obtain ⟨hxV, hxU⟩ := max_lt_iff.mp hx1b
  obtain ⟨hxc, hx2b⟩ := lt_min_iff.mp hx2
  obtain ⟨hxP, hxW⟩ := lt_min_iff.mp hx2b
  obtain ⟨s, hs, f1⟩ := F.start_fan hN hx0 (by rw [← hp]; linarith) (by rw [← hp]; exact hxc)
    (by rw [← hp]; linarith)
  have tu1 := F.turn m (e := 2 * t) (θ := p) (y := x) hm c0 hx0 hxc (by linarith)
    (by linarith) hxU c2 (by rw [← hP]; exact hxP) (by rw [← hP]; linarith)
  rw [← hP] at tu1
  -- middle fan
  obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have ek : α - p - 2 * t + ((2 * k + 1 : ℕ) : ℝ) * α = p - 2 * t := by
    have : (N : ℝ) = k + 1 := by exact_mod_cast hk
    rw [hp, this]; push_cast; ring
  have y0 : 0 < P - x := by linarith
  have y1 : P - x < b * cos (p + 2 * t - α) := by linarith
  have y2 : P - x < b * cos (p - 2 * t - α) := by linarith
  have mid := F.fanCB (θ := α - p - 2 * t) (y := P - x) y0 k (by
    intro j hj
    have hj' : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j * α := by positivity
    have hj2 : (j : ℝ) * α ≤ 2 * k * α := mul_le_mul_of_nonneg_right hj' hα.le
    have ek' : α - p - 2 * t + 2 * k * α = p - 2 * t - α := by
      push_cast at ek; linarith
    have h3 : P - x < b * cos (α - p - 2 * t + j * α) := by
      rcases cos_ge_min (p := α - p - 2 * t) (q := p - 2 * t - α)
        (t := α - p - 2 * t + j * α) (by linarith) (by linarith) (by linarith)
        (by linarith) with h | h
      · rw [show α - p - 2 * t = -(p + 2 * t - α) by ring, cos_neg] at h
        have := mul_le_mul_of_nonneg_left h hb0.le
        rw [show α - p - 2 * t = -(p + 2 * t - α) by ring]
        linarith
      · have := mul_le_mul_of_nonneg_left h hb0.le
        linarith
    exact ⟨(pos_iff_pos_of_mul_pos (y0.trans h3)).mp hb0, h3⟩)
    (by rw [ek]; exact c3) (by rw [ek]; linarith)
  rw [ek] at mid
  have ee : p - 2 * t + 2 * t = p := by ring
  have tu2 := F.turn m (e := 2 * t) (θ := p - 2 * t) (y := P - x) hm c3 y0 (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [ee]; exact c1)
    (by rw [ee]; linarith) (by rw [ee]; linarith)
  rw [ee, show α - (p - 2 * t) - 2 * t = α - p by ring] at tu2
  obtain ⟨z, hz, f2⟩ := F.end_fan hN (y := cos (p - 2 * t) + cos p - (P - x)) (by linarith)
    (by rw [← hp]; linarith) (by rw [← hp]; linarith)
  rw [← hp] at f1 f2
  exact periodic_of_perp F.dir_ne
    ((((TransGen.trans_right f1 tu1).trans_left mid).trans tu2).trans_left f2) hs hz

/--  If an obtuse triangle has acute angles `α < β` with `β = π / n`, `n` even,
then it has a periodic billiard path. -/
private lemma pi_div_even (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) (m : ℕ)
    (hobt : EuclideanGeometry.angle (v 1) (v 0) (v 2) + EuclideanGeometry.angle (v 0) (v 1) (v 2)
      < π / 2)
    (hlt : EuclideanGeometry.angle (v 1) (v 0) (v 2) < EuclideanGeometry.angle (v 0) (v 1) (v 2))
    (hm : (2 * m + 2) * EuclideanGeometry.angle (v 0) (v 1) (v 2) = π) :
    HasPeriodicBilliardPath v := by
  obtain ⟨O, X, Y, l, b, F⟩ := exists_frame hv hobt
  exact F.exact m hm hlt

/--  The same if `β` is slightly below `π / n`: `n β + 2 t = π` with `t > 0` small
relative to `α`. -/
private lemma below_pi_div_even (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) (m : ℕ) (t α β : ℝ)
    (hα : α = EuclideanGeometry.angle (v 1) (v 0) (v 2))
    (hβ : β = EuclideanGeometry.angle (v 0) (v 1) (v 2))
    (hobt : α + β < π / 2) (hm : (2 * m + 2) * β + 2 * t = π)
    (ht : 0 < t) (ht1 : 4 * t ≤ α) (ht2 : α + 4 * t ≤ β)
    (hst : 2 * sin (2 * t) * sin (α + β) ≤ sin α * sin (β - α)) :
    HasPeriodicBilliardPath v := by
  subst hα hβ
  obtain ⟨O, X, Y, l, b, F⟩ := exists_frame hv hobt
  exact F.wedge m hm ht ht1 ht2 hst


/-! ## The two-parameter families -/

set_option maxHeartbeats 2000000 in
/-- Fans of `p` and `s` sectors around `v 0`, turns by `n = 2 m + 2` sectors around `v 1`. -/
private lemma Fr.family (F : Fr v O X Y l α β b) (m p s k : ℕ) (hp : 1 ≤ p) (hs : 1 ≤ s)
    (hk : p + s = 2 * k + 2) {e f g x P : ℝ} (he : (2 * m + 2) * β + e = π)
    (hf : f = p * α) (hg : g = s * α) (hP : P = cos f + cos (f + e))
    (f1 : f < π / 2) (g1 : g < π / 2) (r1 : π / 2 < f + e + β) (r2 : π / 2 < g + β)
    (r3 : f + e - α ≤ π / 2) (r4 : g - e - α ≤ π / 2) (r5 : g - e - β ≤ π / 2)
    (x0 : 0 < x) (x1 : x < cos f) (x2 : x < b * cos (f - α)) (x3 : b * cos (f + α) < x)
    (x4 : x < P) (x5 : P - b * cos (f + e - α) < x) (x6 : P - b * cos (g - e - α) < x)
    (x7 : P - cos (g - e) < x) (x8 : x < P - b * cos (g - e + α))
    (x9 : x < P - cos (g - e) - cos g + b * cos (g - α)) (x10 : P - cos (g - e) - cos g < x) :
    HasPeriodicBilliardPath v := by
  have hpi := pi_pos
  have hα := F.ha
  have hab := F.hab
  have hb0 := F.b0
  have pos : ∀ t y : ℝ, 0 < y → y < b * cos t → 0 < cos t := by
    intro t y h1 h2
    exact (pos_iff_pos_of_mul_pos (h1.trans h2)).mp hb0
  have y0 : 0 < P - x := by linarith
  have fα : f ≤ π / 2 + β := by linarith [F.hβ]
  obtain ⟨z, hz, f1'⟩ := F.start_fan hp x0 (by rw [← hf]; exact f1) (by rw [← hf]; exact x1)
    (by rw [← hf]; exact x2)
  rw [← hf] at f1'
  have tu1 := F.turn m (e := e) (θ := f) (y := x) he (x0.trans x1) x0 x1 (by linarith) r1 x3
    (pos _ (P - x) y0 (by linarith)) (by rw [← hP]; exact x4) (by rw [← hP]; linarith)
  rw [← hP] at tu1
  have ek : α - f - e + ((2 * k + 1 : ℕ) : ℝ) * α = g - e := by
    have h : (p : ℝ) + s = 2 * k + 2 := by exact_mod_cast hk
    have h2 : f + g = (2 * k + 2) * α := by rw [hf, hg, ← h]; ring
    push_cast
    linarith
  have y1 : P - x < b * cos (f + e - α) := by linarith
  have y2 : P - x < b * cos (g - e - α) := by linarith
  have mid := F.fanCB (θ := α - f - e) (y := P - x) y0 k (by
    intro j hj
    have hj' : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j * α := by positivity
    have hj2 : (j : ℝ) * α ≤ 2 * k * α := mul_le_mul_of_nonneg_right hj' hα.le
    have ek' : α - f - e + 2 * k * α = g - e - α := by
      push_cast at ek; linarith
    have h3 : P - x < b * cos (α - f - e + j * α) := by
      rcases cos_ge_min (p := α - f - e) (q := g - e - α)
        (t := α - f - e + j * α) (by linarith) (by linarith) (by linarith)
        (by linarith) with h | h
      · rw [show α - f - e = -(f + e - α) by ring, cos_neg] at h
        have := mul_le_mul_of_nonneg_left h hb0.le
        rw [show α - f - e = -(f + e - α) by ring]
        linarith
      · have := mul_le_mul_of_nonneg_left h hb0.le
        linarith
    exact ⟨pos _ _ y0 h3, h3⟩)
    (by rw [ek]; linarith) (by rw [ek]; linarith)
  rw [ek] at mid
  have ee : g - e + e = g := by ring
  have z0 : 0 < cos (g - e) + cos g - (P - x) := by linarith
  have z1 : cos (g - e) + cos g - (P - x) < b * cos (g - α) := by linarith
  have tu2 := F.turn m (e := e) (θ := g - e) (y := P - x) he (by linarith) y0 (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [ee]; exact pos _ _ z0 z1)
    (by rw [ee]; linarith) (by rw [ee]; exact z1)
  rw [ee, show α - (g - e) - e = α - g by ring] at tu2
  obtain ⟨w, hw, f2⟩ := F.end_fan hs z0 (by rw [← hg]; exact g1) (by rw [← hg]; exact z1)
  rw [← hg] at f2
  exact periodic_of_perp F.dir_ne
    ((((TransGen.trans_right f1' tu1).trans_left mid).trans tu2).trans_left f2) hz hw

/--  `α + β < π / 2`, `n = 2 m + 2`, `e = π - n β` (of any
sign), `f = p α`, `g = s α` with `p + s` even. If the explicit interval below is nonempty, the
triangle has a periodic billiard path. All conditions are open in `(α, β)`. -/
private lemma two_parameter_family (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) (m p s k : ℕ)
    (hp : 1 ≤ p) (hs : 1 ≤ s) (hk : p + s = 2 * k + 2) (α β b e f g P : ℝ)
    (hα : α = EuclideanGeometry.angle (v 1) (v 0) (v 2))
    (hβ : β = EuclideanGeometry.angle (v 0) (v 1) (v 2))
    (hobt : α + β < π / 2) (hb : b = sin β / sin (α + β)) (he : e = π - (2 * m + 2) * β)
    (hf : f = p * α) (hg : g = s * α) (hP : P = cos f + cos (f + e))
    (f1 : f < π / 2) (g1 : g < π / 2) (r1 : π / 2 < f + e + β) (r2 : π / 2 < g + β)
    (r3 : f + e - α ≤ π / 2) (r4 : g - e - α ≤ π / 2) (r5 : g - e - β ≤ π / 2)
    (hx : ∃ x : ℝ, 0 < x ∧ x < cos f ∧ x < b * cos (f - α) ∧ b * cos (f + α) < x ∧ x < P ∧
      P - b * cos (f + e - α) < x ∧ P - b * cos (g - e - α) < x ∧ P - cos (g - e) < x ∧
      x < P - b * cos (g - e + α) ∧ x < P - cos (g - e) - cos g + b * cos (g - α) ∧
      P - cos (g - e) - cos g < x) :
    HasPeriodicBilliardPath v := by
  subst hα hβ
  obtain ⟨O, X, Y, l, b', F⟩ := exists_frame hv hobt
  have hbb : b = b' := by
    rw [hb, div_eq_iff F.sab.ne']
    exact F.hb.symm
  subst hbb
  obtain ⟨x, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
  exact F.family m p s k hp hs hk (by rw [he]; ring) hf hg hP f1 g1 r1 r2 r3 r4 r5
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10


/-! ## The lines `k α + n β = π`, `n` even -/

private lemma Fr.line (F : Fr v O X Y l α β b) (m k : ℕ) (hm : (2 * m + 2) * β + k * α = π)
    (hlt : (k + 1) * α < β) : HasPeriodicBilliardPath v := by
  have hpi := pi_pos
  have hα := F.ha
  have hab := F.hab
  have hb0 := F.b0
  have hk0 : (0 : ℝ) ≤ k * α := by positivity
  obtain ⟨p, hp, h1, h2⟩ := F.exists_N (t := k * α) (by linarith)
  have hmul : α ≤ p * α := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = p * α := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = k * α := ⟨_, rfl⟩
  rw [← hf] at h1 h2 hmul
  rw [← he] at h1 h2 hm hk0
  have hlt' : e + α < β := by rw [he]; linarith
  have c0 : 0 < cos f := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ce : 0 < cos (f + e) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c2 : 0 < cos (f + e - α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have i1 : cos f < b * cos (f - α) :=
    F.ineq1 (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  have i2 : cos (f + e) < b * cos (f + e - α) :=
    F.ineq1 (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  have m1 : cos (f + α) < cos f :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hU : b * cos (f + α) < cos f := by
    rcases le_total 0 (cos (f + α)) with h | h
    · nlinarith [F.b1]
    · nlinarith
  obtain ⟨x, hx1, hx2⟩ := exists_between
    (show max (max 0 (b * cos (f + α))) (cos f + cos (f + e) - b * cos (f + e - α)) < cos f from
      max_lt (max_lt c0 hU) (by linarith))
  obtain ⟨hx1a, hxV⟩ := max_lt_iff.mp hx1
  obtain ⟨hx0, hxU⟩ := max_lt_iff.mp hx1a
  obtain ⟨z, hz, f1⟩ := F.start_fan hp hx0 (by rw [← hf]; linarith) (by rw [← hf]; exact hx2)
    (by rw [← hf]; linarith)
  have hpk : ((p + k : ℕ) : ℝ) * α = f + e := by rw [hf, he]; push_cast; ring
  obtain ⟨w, hw, f2⟩ := F.end_fan (N := p + k) (by omega) (y := cos f + cos (f + e) - x)
    (by linarith) (by rw [hpk]; linarith) (by rw [hpk]; linarith)
  rw [hpk] at f2
  rw [← hf] at f1
  have tu := F.turn m (e := e) (θ := f) (y := x) hm c0 hx0 hx2 (by linarith)
    (by linarith) hxU c2 (by linarith) (by linarith)
  rw [show α - f - e = α - (f + e) by ring] at tu
  exact periodic_of_perp F.dir_ne ((TransGen.trans_right f1 tu).trans_left f2) hz hw

/--  An obtuse triangle with acute angles `α, β`, `k α + n β = π` for a natural `k`
and an even `n`, and `(k + 1) α < β`, has a periodic billiard path. -/
private lemma even_line (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) (m k : ℕ) (α β : ℝ)
    (hα : α = EuclideanGeometry.angle (v 1) (v 0) (v 2))
    (hβ : β = EuclideanGeometry.angle (v 0) (v 1) (v 2))
    (hobt : α + β < π / 2) (hm : (2 * m + 2) * β + k * α = π) (hlt : (k + 1) * α < β) :
    HasPeriodicBilliardPath v := by
  subst hα hβ
  obtain ⟨O, X, Y, l, b, F⟩ := exists_frame hv hobt
  exact F.line m k hm hlt


/-- Obtuse angle in `(100°, 112.5°]`, both acute angles below `67.5°`, off the lines
`n β + k α = π` (`n` even) that are settled below. -/
def H1 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    v 0 = 0 → ‖v 1‖ = 1 → ‖v 2‖ < 1 → inner ℝ (v 1) (v 2) < 0 →
    5 * Real.pi / 9 < InnerProductGeometry.angle (v 1) (v 2) →
    InnerProductGeometry.angle (v 1) (v 2) ≤ 5 * Real.pi / 8 →
    EuclideanGeometry.angle (v 1) (v 2) (v 0) < 3 * Real.pi / 8 →
    (¬ ∃ m k : ℕ, (2 * m + 2) * EuclideanGeometry.angle (v 1) (v 2) (v 0)
        + k * EuclideanGeometry.angle (v 2) (v 1) (v 0) = Real.pi ∧
      (k + 1) * EuclideanGeometry.angle (v 2) (v 1) (v 0)
        < EuclideanGeometry.angle (v 1) (v 2) (v 0)) →
    HasPeriodicBilliardPath v

/-- Obtuse angle above `112.5°`, off the same lines and outside the two-parameter families of
stable paths. -/
def H2 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    v 0 = 0 → ‖v 1‖ = 1 → ‖v 2‖ < 1 → inner ℝ (v 1) (v 2) < 0 →
    5 * Real.pi / 8 < InnerProductGeometry.angle (v 1) (v 2) →
    (¬ ∃ m k : ℕ, (2 * m + 2) * EuclideanGeometry.angle (v 1) (v 2) (v 0)
        + k * EuclideanGeometry.angle (v 2) (v 1) (v 0) = Real.pi ∧
      (k + 1) * EuclideanGeometry.angle (v 2) (v 1) (v 0)
        < EuclideanGeometry.angle (v 1) (v 2) (v 0)) →
    (∀ (m p s k : ℕ) (a c b e f g P x : ℝ),
      a = EuclideanGeometry.angle (v 2) (v 1) (v 0) →
      c = EuclideanGeometry.angle (v 1) (v 2) (v 0) →
      b = Real.sin c / Real.sin (a + c) → e = Real.pi - (2 * m + 2) * c →
      f = p * a → g = s * a → P = Real.cos f + Real.cos (f + e) →
      1 ≤ p → 1 ≤ s → p + s = 2 * k + 2 → f < Real.pi / 2 → g < Real.pi / 2 →
      Real.pi / 2 < f + e + c → Real.pi / 2 < g + c → f + e - a ≤ Real.pi / 2 →
      g - e - a ≤ Real.pi / 2 → g - e - c ≤ Real.pi / 2 →
      0 < x → x < Real.cos f → x < b * Real.cos (f - a) → b * Real.cos (f + a) < x →
      x < P → P - b * Real.cos (f + e - a) < x → P - b * Real.cos (g - e - a) < x →
      P - Real.cos (g - e) < x → x < P - b * Real.cos (g - e + a) →
      x < P - Real.cos (g - e) - Real.cos g + b * Real.cos (g - a) →
      x ≤ P - Real.cos (g - e) - Real.cos g) →
    HasPeriodicBilliardPath v

theorem main : H1 → H2 →
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H2_R2.H2 := by
  intro h1 h2 v hv h0 hn1 hn2 hneg h100
  have hpi := Real.pi_pos
  let u : Fin 3 → Plane := fun i => v (i + 1)
  have hu : AffineIndependent ℝ u :=
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2.affineIndependent_cycle hv 1
  have back : HasPeriodicBilliardPath u → HasPeriodicBilliardPath v :=
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2.hasPeriodicBilliardPath_cycle 1
  have hγ : InnerProductGeometry.angle (v 1) (v 2)
      = EuclideanGeometry.angle (v 1) (v 0) (v 2) := by
    unfold EuclideanGeometry.angle
    rw [h0, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero]
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := v 1) (p₂ := v 2) (v 0)
    (hv.injective.ne (by decide : (2 : Fin 3) ≠ 1))
  have c1 : EuclideanGeometry.angle (v 2) (v 0) (v 1)
      = EuclideanGeometry.angle (v 1) (v 0) (v 2) := EuclideanGeometry.angle_comm _ _ _
  have c2 : EuclideanGeometry.angle (v 0) (v 1) (v 2)
      = EuclideanGeometry.angle (v 2) (v 1) (v 0) := EuclideanGeometry.angle_comm _ _ _
  have hobt : EuclideanGeometry.angle (u 1) (u 0) (u 2)
      + EuclideanGeometry.angle (u 0) (u 1) (u 2) < Real.pi / 2 := by
    show EuclideanGeometry.angle (v 2) (v 1) (v 0) + EuclideanGeometry.angle (v 1) (v 2) (v 0)
      < Real.pi / 2
    rw [hγ] at h100
    linarith
  by_cases hb : 3 * Real.pi / 8 ≤ EuclideanGeometry.angle (v 1) (v 2) (v 0)
  · exact back (large_angle u hu hobt hb)
  rw [not_le] at hb
  by_cases hl : ∃ m k : ℕ, (2 * m + 2) * EuclideanGeometry.angle (v 1) (v 2) (v 0)
        + k * EuclideanGeometry.angle (v 2) (v 1) (v 0) = Real.pi ∧
      (k + 1) * EuclideanGeometry.angle (v 2) (v 1) (v 0)
        < EuclideanGeometry.angle (v 1) (v 2) (v 0)
  · obtain ⟨m, k, e1, e2⟩ := hl
    exact back (even_line u hu m k _ _ rfl rfl hobt e1 e2)
  by_cases hs : InnerProductGeometry.angle (v 1) (v 2) ≤ 5 * Real.pi / 8
  · exact h1 v hv h0 hn1 hn2 hneg h100 hs hb hl
  rw [not_le] at hs
  by_contra hcon
  apply hcon
  apply h2 v hv h0 hn1 hn2 hneg hs hl
  intro m p s k a c b e f g P x ha hc hb' he hf hg hP hp hs' hk f1 g1 r1 r2 r3 r4 r5
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  by_contra hx
  rw [not_le] at hx
  subst ha hc
  exact hcon (back (two_parameter_family u hu m p s k hp hs' hk _ _ b e f g P rfl rfl hobt
    hb' he hf hg hP f1 g1 r1 r2 r3 r4 r5
    ⟨x, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, hx⟩))

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H2_R2_H2_R1
