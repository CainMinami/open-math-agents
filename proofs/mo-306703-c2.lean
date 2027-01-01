import OMAStatements.S_mo_306703_c2

open Complex Set OMA.S_mo_306703_c2
open scoped ComplexConjugate

namespace Shapes
noncomputable section

def w : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

lemma wi : 0 < w.im := by
  change 0 < Real.sqrt 3 / 2
  positivity

lemma wr : w.re = -1/2 := rfl

lemma wc : w * conj w = 1 := by
  rw [mul_conj, normSq_apply, wr]
  change ((-1/2 * (-1/2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) : ℝ) : ℂ) = 1
  rw [← ofReal_one]; apply congrArg Complex.ofReal
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma ws : w + conj w = -1 := by
  apply Complex.ext <;> simp [wr]

lemma ww : w * w = conj w := by
  linear_combination w * ws - wc - ws

lemma tri : Triangle 1 w (conj w) := by
  simp [Triangle, wr]
  linarith [wi]

def Fits (S : Set ℂ) : Prop := ∀ x y z : ℂ, Triangle x y z →
  ∃! T : Set ℂ, Copy S T ∧ x ∈ T ∧ y ∈ T ∧ z ∈ T

variable {S T : Set ℂ}

lemma stable (h : Fits S) (ht : Copy S T)
    {x y z : ℂ} (tr : Triangle x y z) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (f : ℂ → ℂ) (hf : Function.Surjective f)
    {r : ℝ} (hr : 0 < r) (hd : ∀ p q, dist (f p) (f q) = r * dist p q)
    (fx : x ∈ f '' T) (fy : y ∈ f '' T) (fz : z ∈ f '' T) :
    ∀ p, f p ∈ T ↔ p ∈ T := by
  have inj : Function.Injective f := by
    intro p q e
    have d := hd p q
    rw [e, dist_self] at d
    exact dist_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left hr.ne')
  have cp : Copy S (f '' T) := by
    obtain ⟨g, ⟨s, hs, hg⟩, rfl⟩ := ht
    refine ⟨g.trans (Equiv.ofBijective f ⟨inj, hf⟩), ⟨r*s, mul_pos hr hs, ?_⟩, ?_⟩
    · intro a b
      change dist (f (g a)) (f (g b)) = _
      rw [hd, hg, mul_assoc]
    · rw [image_image]
      rfl
  have eq := (h _ _ _ tr).unique ⟨cp, fx, fy, fz⟩ ⟨ht, hx, hy, hz⟩
  intro p
  conv_lhs => rw [← eq]
  exact inj.mem_set_image

lemma affine (h : Fits S) (ht : Copy S T)
    {x y z : ℂ} (tr : Triangle x y z) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    {a b : ℂ} (ha : a ≠ 0)
    (fx : x ∈ (fun p => a*p+b) '' T) (fy : y ∈ (fun p => a*p+b) '' T)
    (fz : z ∈ (fun p => a*p+b) '' T) :
    ∀ p, a*p+b ∈ T ↔ p ∈ T := by
  apply stable h ht tr hx hy hz (fun p => a*p+b) _ (norm_pos_iff.mpr ha) _ fx fy fz
  · intro q
    exact ⟨(q-b)/a, by field_simp; ring⟩
  · intro p q
    simp only [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]

structure Orbit (T : Set ℂ) : Prop where
  one : 1 ∈ T
  rot : ∀ p, w*p ∈ T ↔ p ∈ T
  mirror : ∀ p, conj p ∈ T ↔ p ∈ T
  scale : ∀ a ∈ T, a ≠ 0 → ∀ p, a*p ∈ T ↔ p ∈ T

lemma orbit (h : Fits S) (ht : Copy S T) (u : 1 ∈ T) (v : w ∈ T)
    (t : conj w ∈ T) : Orbit T := by
  have wn : w ≠ 0 := by intro e; have := wi; simp [e] at this
  have rot : ∀ p, w*p ∈ T ↔ p ∈ T := by
    simpa only [add_zero] using affine h ht tri u v t (a := w) (b := 0) wn
      ⟨_, t, by simp [wc]⟩ ⟨_, u, by simp⟩ ⟨_, v, by simp [ww]⟩
  refine ⟨u, rot, ?_, ?_⟩
  · apply stable h ht tri u v t (conj : ℂ → ℂ) _ zero_lt_one _
      ⟨_, u, by simp⟩ ⟨_, t, by simp⟩ ⟨_, v, rfl⟩
    · exact fun q => ⟨conj q, by simp⟩
    · intro p q
      simp [dist_eq_norm, ← map_sub]
  · intro a ha an
    have av := (rot a).2 ha
    have at' := (rot _).2 av
    rw [← mul_assoc, ww] at at'
    have inv := affine h ht tri u v t (a := a⁻¹) (b := 0) (inv_ne_zero an)
      ⟨_, ha, by simp [an]⟩ ⟨_, av, by simp [mul_comm w a, an]⟩
      ⟨_, at', by simp [mul_comm (conj w) a, an]⟩
    intro p
    simpa [an] using (inv (a*p)).symm

lemma Orbit.inv (o : Orbit T) {a : ℂ} (ha : a ∈ T) (an : a ≠ 0) : a⁻¹ ∈ T :=
  (o.scale a ha an _).mp (by simpa [an] using o.one)

lemma Orbit.large (o : Orbit T) (c : IsPreconnected T)
    (bad : ∃ p ∈ T, normSq p ≠ 1) : ∃ a ∈ T, 1 < normSq a := by
  obtain ⟨p, hp, hn⟩ := bad
  rcases lt_or_gt_of_ne hn with h | h
  · let r := (normSq p + 1)/2
    have rp : 0 < r := by unfold r; linarith [normSq_nonneg p]
    have rs : r < 1 := by unfold r; linarith
    obtain ⟨q, hq, eq⟩ := c.intermediate_value hp o.one continuous_normSq.continuousOn
      (show r ∈ Icc (normSq p) (normSq 1) from
        ⟨by unfold r; linarith, by rw [map_one]; exact rs.le⟩)
    refine ⟨_, o.inv hq (normSq_pos.mp (eq.symm ▸ rp)), ?_⟩
    rw [normSq_inv, eq]
    exact one_lt_inv₀ rp |>.mpr rs
  · exact ⟨_, hp, h⟩

lemma Orbit.reals (o : Orbit T) (c : IsPreconnected T)
    (bad : ∃ p ∈ T, normSq p ≠ 1) : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ T := by
  obtain ⟨a, ha, big⟩ := o.large c bad
  have segment : ∀ r : ℝ, 1 ≤ r → r ≤ normSq a → (r : ℂ) ∈ T := by
    intro r hr hr'
    obtain ⟨q, hq, eq⟩ := c.intermediate_value o.one ha continuous_normSq.continuousOn
      (show r ∈ Icc (normSq 1) (normSq a) from ⟨by rwa [map_one], hr'⟩)
    rw [← eq, ← mul_conj]
    exact (o.scale q hq (normSq_pos.mp (by rw [eq]; linarith)) _).2 ((o.mirror q).2 hq)
  have up : ∀ r : ℝ, 1 ≤ r → (r : ℂ) ∈ T := by
    intro r hr
    let b := normSq a
    have bp : 0 < b := zero_lt_one.trans big
    have hb := segment b big.le le_rfl
    obtain ⟨n, lo, hi⟩ := exists_nat_pow_near hr big
    have power : ∀ m : ℕ, ((b^m : ℝ) : ℂ) ∈ T := by
      intro m
      induction m with
      | zero => simpa using o.one
      | succ m ih =>
        rw [pow_succ', ofReal_mul]
        exact (o.scale _ hb (by exact_mod_cast bp.ne') _).2 ih
    have q := segment (r/b^n) ((one_le_div (by positivity)).2 lo)
      ((div_le_iff₀ (by positivity)).2 (by rw [pow_succ'] at hi; exact hi.le))
    have h := (o.scale _ (power n) (by exact_mod_cast (pow_pos bp n).ne') _).2 q
    rw [← ofReal_mul, mul_div_cancel₀ _ (pow_pos bp n).ne'] at h
    exact h
  intro r hr
  rcases le_total 1 r with h | h
  · exact up r h
  · have hi := up r⁻¹ ((one_le_inv₀ hr).2 h)
    simpa using o.inv hi (by exact_mod_cast (inv_pos.mpr hr).ne')

-- The affine map takes (2, conjugate w, 3/5) to (w, 2, 3/5).
-- Commuting it with doubling gives a nonzero period.
lemma period (h : Fits S) (ht : Copy S T) (o : Orbit T)
    (pos : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ T) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ p, p+b ∈ T ↔ p ∈ T := by
  have two : (2 : ℂ) ∈ T := by simpa using pos 2 (by norm_num)
  have small : (3/5 : ℂ) ∈ T := by simpa using pos (3/5) (by norm_num)
  have hw : w ∈ T := by simpa using (o.rot 1).2 o.one
  have tr : Triangle 2 w (3/5) := by
    norm_num [Triangle]
    linarith [wi]
  let a := (5*w-3)/7
  let b := (6-3*w)/7
  have an : a ≠ 0 := by
    intro e
    have d := congrArg Complex.re e
    norm_num [a, wr] at d
  have bn : b ≠ 0 := by
    intro e
    have d := congrArg Complex.re e
    norm_num [b, wr] at d
  have f := affine h ht tr two hw small (a := a) (b := b) an
    ⟨_, (o.mirror w).2 hw, by
      dsimp [a, b]
      linear_combination (5/7 : ℂ) * wc - (3/7 : ℂ) * ws⟩
    ⟨_, two, by dsimp [a, b]; ring⟩ ⟨_, small, by dsimp [a, b]; ring⟩
  have dbl := o.scale _ two (by norm_num)
  refine ⟨b, bn, ?_⟩
  intro p
  obtain ⟨x, rfl⟩ : ∃ x, a*(2*x)+b = p :=
    ⟨(p-b)/(2*a), by field_simp; ring⟩
  rw [show a*(2*x)+b+b = 2*(a*x+b) by ring, dbl, f, f, dbl]

lemma full (o : Orbit T) (pos : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ T)
    {b : ℂ} (bn : b ≠ 0) (per : ∀ p, p+b ∈ T ↔ p ∈ T) : T = univ := by
  have ray : ∀ (r : ℝ) (p : ℂ), 0 < r → (p+r*b ∈ T ↔ p ∈ T) := by
    intro r p hr
    have rn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have sc := o.scale _ (pos r hr) rn
    rw [show p+r*b = (r : ℂ)*(p/r+b) by field_simp, sc, per, ← sc (p/r),
        mul_div_cancel₀ _ rn]
  have line : ∀ (r : ℝ) (p : ℂ), p+r*b ∈ T ↔ p ∈ T := by
    intro r p
    rcases lt_trichotomy 0 r with hr | hr | hr
    · exact ray r p hr
    · simp [← hr]
    · simpa using (ray (-r) (p+r*b) (neg_pos.mpr hr)).symm
  have wn : w ≠ 0 := by intro e; have := wi; simp [e] at this
  have other : ∀ (r : ℝ) (p : ℂ), p+w*(r*b) ∈ T ↔ p ∈ T := by
    intro r p
    rw [show p+w*(r*b) = w*(p/w+r*b) by field_simp, o.rot, line,
        ← o.rot (p/w), mul_div_cancel₀ _ wn]
  apply eq_univ_of_forall
  intro q
  let z := (q-1)/b
  let t := z.im / w.im
  let s := z.re - w.re*t
  have dec : (s : ℂ) + w*t = z := by
    apply Complex.ext
    · simp [s]
    · simp [t, mul_div_cancel₀ _ wi.ne']
  have eq : 1+s*b+w*(t*b) = q := by
    calc
      _ = 1+((s : ℂ)+w*t)*b := by ring
      _ = q := by rw [dec]; unfold z; field_simp; ring
  rw [← eq, other, line]
  exact o.one

lemma unit (h : Fits S) (ht : Copy S T) (o : Orbit T) (c : IsPreconnected T)
    (proper : T ≠ univ) : ∀ p ∈ T, normSq p = 1 := by
  by_contra! bad
  have pos := o.reals c bad
  obtain ⟨b, bn, per⟩ := period h ht o pos
  exact proper (full o pos bn per)

-- Connectedness fills the right semicircle up to conjugation.
-- Among three points in a rotation orbit at least one has nonnegative real part.
lemma circle (o : Orbit T) (c : IsPreconnected T)
    (u : ∀ p ∈ T, normSq p = 1) : ∀ p : ℂ, p ∈ T ↔ ‖p‖ = 1 := by
  have hw : w ∈ T := by simpa using (o.rot 1).2 o.one
  have right : ∀ z : ℂ, normSq z = 1 → 0 ≤ z.re → z ∈ T := by
    intro z hz hr
    have le : z.re ≤ 1 := by
      rw [normSq_apply] at hz
      nlinarith [sq_nonneg z.im]
    obtain ⟨q, hq, eq⟩ := c.intermediate_value hw o.one continuous_re.continuousOn
      (show z.re ∈ Icc w.re (1 : ℂ).re from ⟨by rw [wr]; linarith, le⟩)
    have hq' := u q hq
    rw [normSq_apply, eq] at hq'
    rw [normSq_apply] at hz
    have prod : (q.im-z.im)*(q.im+z.im) = 0 := by nlinarith
    rcases mul_eq_zero.mp prod with e | e
    · rwa [← Complex.ext eq (sub_eq_zero.mp e)]
    · have he : conj q = z := Complex.ext (by simpa using eq) (by rw [conj_im]; linarith)
      exact he ▸ (o.mirror q).2 hq
  intro p
  constructor
  · intro hp
    have e := u p hp
    rw [normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg p]
  intro hp
  have n : normSq p = 1 := by rw [normSq_eq_norm_sq, hp, one_pow]
  by_cases r : 0 ≤ p.re
  · exact right p n r
  have m : normSq (w*p) = 1 := by rw [normSq_mul, u w hw, n, one_mul]
  by_cases s : 0 ≤ (w*p).re
  · exact (o.rot p).mp (right _ m s)
  apply (o.rot p).mp
  apply (o.rot _).mp
  apply right
  · rw [normSq_mul, u w hw, m, one_mul]
  · rw [← mul_assoc, ww]
    have e := congrArg Complex.re (congrArg (fun z : ℂ => z*p) ws)
    simp only [add_mul, add_re, neg_one_mul, neg_re] at e
    linarith

end
end Shapes

open Shapes

theorem OMA.solution : type_of% @OMA.S_mo_306703_c2.main := by
  intro S conn proper h
  obtain ⟨T, ⟨ht, u, v, t⟩, _⟩ := h _ _ _ tri
  have o := orbit h ht u v t
  obtain ⟨f, ⟨r, hr, hd⟩, eq⟩ := ht
  have cont : Continuous f := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨r, hr.le⟩) ?_).continuous
    intro x y
    exact (hd x y).le
  have c : IsPreconnected T := eq ▸ conn.isPreconnected.image f cont.continuousOn
  have mem : ∀ x, f x ∈ T ↔ x ∈ S := by
    intro x
    rw [← eq]
    exact f.injective.mem_set_image
  have pt : T ≠ univ := by
    intro e
    apply proper
    exact eq_univ_of_forall fun x => (mem x).mp (by rw [e]; trivial)
  have unitT := Shapes.unit h ⟨f, ⟨r, hr, hd⟩, eq⟩ o c pt
  refine ⟨f.symm 0, 1/r, by positivity, ?_⟩
  apply Set.ext
  intro x
  rw [← mem x, circle o c unitT, Metric.mem_sphere, eq_div_iff hr.ne', mul_comm,
    ← hd, f.apply_symm_apply, dist_zero_right]
