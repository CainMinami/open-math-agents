import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Flattening by radial changes in successive tubes

Use the relative interiors of the subfaces as tube bases, starting with
vertices. Each new factor acts first. A later tube misses the earlier
bases, so it preserves the estimates already obtained there. Smoothness
is required of the partial compositions, even where an individual radial
coordinate is singular. Only graphs on the complex enter the argument.
-/

namespace OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1

open Set Filter
open scoped Topology ContDiff Classical
open OMA.S_arxiv_2611_16672_c2

/-- The unit radial profile joins the identity at one. -/
def H1 : Prop :=
  let φ : ℝ → ℝ := fun u =>
    if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0
  ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Ici 0) ∧
    ∀ u : ℝ, 0 < u → ∃ d : ℝ, 0 < d ∧ HasDerivAt φ d u

/-- Ambient tube construction. The function p recovers the point at a
specified radius on a ray. The radius may be set to one on a fixed axis.
At each base point one tube has bounded rays and controlled radius. -/
def H2 : Prop :=
  let φ : ℝ → ℝ := fun u =>
    if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n), K.faces.Finite →
    ∀ t ∈ K.faces, ∃ (N : ℕ) (F G : ℕ → Space n → Space n),
      F 0 = id ∧ DefinableGraph true univ (fun x : K.space => F 0 x.val) ∧
      (∀ i ≤ N, ContDiff ℝ ∞ (F i)) ∧
      (∀ i < N, F (i + 1) = F i ∘ G i ∧
        DefinableGraph true univ (fun x : K.space => G i x.val) ∧
        (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (G i x) (G i y) ≤ L * dist x y) ∧
        ∃ (r : Space n → ℝ) (p : Space n × ℝ → Space n),
          (∀ x, 0 < r x ∧ r (G i x) = φ (r x) ∧ p (G i x, r x) = x) ∧
          ∀ s ∈ K.faces,
            let A := hull s
            let B := intrinsicInterior ℝ A
            (EqOn (G i) id A ∨ ∀ x ∈ B, DifferentiableAt ℝ (G i) x ∧
              DifferentiableAt ℝ r x ∧ DifferentiableAt ℝ p (G i x, r x)) ∧
            ∀ x ∈ A, (G i x = x ∨
              (r x ≤ 1 ∧ p (x, r x) = x ∧ ∀ u ∈ Ioc (0 : ℝ) 1,
                p (x, u) ∈ A ∧ (x ∈ B → p (x, u) ∈ B) ∧ G i (p (x, u)) = p (x, φ u)))) ∧
      ∀ x ∈ hull t, ∃ i < N, (∀ j, i < j → j < N → G j x = x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∃ z ∈ hull t, ∃ u ∈ Icc 0 (C * dist y x),
          ∃ v : Space n, ‖v‖ ≤ C ∧ G i y = z + φ u • v

section Helpers

private noncomputable def profile (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0

private lemma profile_zero : profile 0 = 0 := by simp [profile]

private lemma profile_one : profile 1 = 1 := by
  rw [profile, if_neg (show ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1) from
    fun h => (lt_irrefl _) h.2), max_eq_left zero_le_one]

private lemma radialRange (h : H1) :
    BijOn profile (Ioc 0 1) (Ioc 0 1) := by
  have mono : StrictMonoOn profile (Ici 0) := h.2.1
  have cont : ContinuousOn profile (Icc 0 1) := h.1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have a : x ∈ Ici (0 : ℝ) := hx.1.le
    have lo := mono (Set.mem_Ici.mpr le_rfl) a hx.1
    have hi := mono.monotoneOn a (Set.mem_Ici.mpr zero_le_one) hx.2
    rw [profile_zero] at lo
    rw [profile_one] at hi
    exact ⟨lo, hi⟩
  · intro x hx y hy e
    exact mono.injOn hx.1.le hy.1.le e
  · intro y hy
    have hy' : y ∈ Icc (profile 0) (profile 1) := by
      rw [profile_zero, profile_one]
      exact ⟨hy.1.le, hy.2⟩
    obtain ⟨x, hx, ex⟩ := intermediate_value_Icc zero_le_one cont hy'
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, hx.2⟩, ex⟩
    intro e
    exact hy.1.ne (profile_zero.symm.trans ((congrArg profile e).trans ex))

-- Split the exponent into k equal pieces and use the linear bound on exp.
private lemma expBound (k : ℕ) (hk : 0 < k) {a b u : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (hu : 0 < u) :
    Real.exp (-(a / u)) ≤ ((k : ℝ) / b * u) ^ k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let w := b / u / (k : ℝ)
  have hw : (k : ℝ) * -w = -(b / u) := by
    unfold w
    rw [mul_neg, mul_comm (k : ℝ), div_mul_cancel₀ _ hk'.ne']
  have bound : Real.exp (-w) ≤ (k : ℝ) / b * u := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos w)]
    calc
      (1 : ℝ) = (k : ℝ) / b * u * w := by
        unfold w
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp w))
        (mul_nonneg (div_nonneg hk'.le hb.le) hu.le)
  calc
    _ ≤ Real.exp (-(b / u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hba hu.le))
    _ = Real.exp (-w) ^ k := by rw [← Real.exp_nat_mul, hw]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le bound k

private lemma profileBound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ, 0 ≤ u → u < 1 / 2 → |profile u| ≤ D * u ^ (m + 1) := by
  let b := Real.exp (-2)
  have hb : 0 < b := Real.exp_pos _
  refine ⟨(((m + 1 : ℕ) : ℝ) / b) ^ (m + 1), by positivity, ?_⟩
  intro u hu small
  rcases hu.eq_or_lt with e | pos
  · subst u
    simp [profile_zero]
  have lt : u < 1 := by linarith
  have lower : b ≤ Real.exp (-1 / (1 - u)) := by
    unfold b
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (sub_pos.mpr lt)]
    linarith
  rw [profile, if_pos (show 0 < u ∧ u < 1 from ⟨pos, lt⟩),
    abs_of_pos (mul_pos pos (Real.exp_pos _)), ← mul_pow]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le lt.le).trans
    (expBound (m + 1) (Nat.succ_pos m) hb lower pos)

variable {n : ℕ} {K : OMA.S_arxiv_2611_16672_c2.Complex n}
variable {s : Finset (Space n)} {F G : Space n → Space n}
variable {r : Space n → ℝ} {p : Space n × ℝ → Space n}

private def Coordinates (G : Space n → Space n) (r : Space n → ℝ)
    (p : Space n × ℝ → Space n) : Prop :=
  ∀ x, 0 < r x ∧ r (G x) = profile (r x) ∧ p (G x, r x) = x

private def Rays (G : Space n → Space n) (r : Space n → ℝ)
    (p : Space n × ℝ → Space n) (A : Set (Space n)) : Prop :=
  ∀ x ∈ A, G x = x ∨
    (r x ≤ 1 ∧ p (x, r x) = x ∧ ∀ u ∈ Ioc (0 : ℝ) 1,
      p (x, u) ∈ A ∧ (x ∈ intrinsicInterior ℝ A → p (x, u) ∈ intrinsicInterior ℝ A) ∧
      G (p (x, u)) = p (x, profile u))

private lemma rayAction {A : Set (Space n)} (h : H1)
    (c : Coordinates G r p) (a : Rays G r p A) :
    BijOn G A A ∧ MapsTo G (intrinsicInterior ℝ A) (intrinsicInterior ℝ A) := by
  have preserve (x) (hx : x ∈ A) :
      G x ∈ A ∧ (x ∈ intrinsicInterior ℝ A → G x ∈ intrinsicInterior ℝ A) := by
    rcases a x hx with fixed | ⟨b, e, ray⟩
    · rw [fixed]
      exact ⟨hx, id⟩
    have hr : r x ∈ Ioc (0 : ℝ) 1 := ⟨(c x).1, b⟩
    have eq := (ray _ hr).2.2
    rw [e] at eq
    rw [eq]
    have step := ray _ ((radialRange h).mapsTo hr)
    exact ⟨step.1, step.2.1⟩
  refine ⟨⟨fun x hx => (preserve x hx).1, ?_, ?_⟩,
    fun x hx => (preserve x (intrinsicInterior_subset hx)).2 hx⟩
  · intro x _ y _ e
    have mono : StrictMonoOn profile (Ici 0) := h.2.1
    have er : r x = r y := by
      apply mono.injOn (c x).1.le (c y).1.le
      rw [← (c x).2.1, ← (c y).2.1, e]
    exact (c x).2.2.symm.trans (by rw [e, er, (c y).2.2])
  · intro x hx
    rcases a x hx with fixed | ⟨b, e, ray⟩
    · exact ⟨x, hx, fixed⟩
    obtain ⟨u, hu, eu⟩ := (radialRange h).surjOn (show r x ∈ Ioc (0 : ℝ) 1 from
      ⟨(c x).1, b⟩)
    refine ⟨p (x, u), (ray u hu).1, ?_⟩
    rw [(ray u hu).2.2, eu, e]

-- A vector lost by G is lost by the radius as well. Differentiating
-- reconstruction then shows that the vector was zero.
private lemma recoverVector (h : H1) (c : Coordinates G r p) {x v : Space n}
    (dg : DifferentiableAt ℝ G x) (dr : DifferentiableAt ℝ r x)
    (dr' : DifferentiableAt ℝ r (G x)) (dp : DifferentiableAt ℝ p (G x, r x))
    (e : fderiv ℝ G x v = 0) : v = 0 := by
  obtain ⟨d, pos, hd⟩ := h.2.2 (r x) (c x).1
  have er : r ∘ G = profile ∘ r := funext fun y => (c y).2.1
  have a := dr'.hasFDerivAt.comp x dg.hasFDerivAt
  rw [er] at a
  have b := hd.hasFDerivAt.comp x dr.hasFDerivAt
  have z := DFunLike.congr_fun (b.unique a) v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e, map_zero] at z
  change fderiv ℝ r x v * d = 0 at z
  have ez := (mul_eq_zero.mp z).resolve_right pos.ne'
  have pair : HasFDerivAt (fun y => (G y, r y))
      ((fderiv ℝ G x).prod (fderiv ℝ r x)) x :=
    dg.hasFDerivAt.prodMk dr.hasFDerivAt
  have recov : p ∘ (fun y => (G y, r y)) = id := funext fun y => (c y).2.2
  have deriv := dp.hasFDerivAt.comp x pair
  rw [recov] at deriv
  have eq := DFunLike.congr_fun (deriv.unique (hasFDerivAt_id x)) v
  change fderiv ℝ p (G x, r x) (fderiv ℝ G x v, fderiv ℝ r x v) = v at eq
  rw [e, ez] at eq
  exact eq.symm.trans (map_zero (fderiv ℝ p (G x, r x)))

private lemma tangent {x v : Space n} (m : MapsTo F (hull s) (hull s))
    (d : DifferentiableAt ℝ F x) (hx : x ∈ intrinsicInterior ℝ (hull s))
    (hv : v ∈ (affineSpan ℝ (s : Set (Space n))).direction) :
    fderiv ℝ F x v ∈ (affineSpan ℝ (s : Set (Space n))).direction := by
  have eq : affineSpan ℝ (hull s) = affineSpan ℝ (s : Set (Space n)) :=
    by simp [hull]
  rw [← eq] at hv ⊢
  obtain ⟨p, hp, rfl⟩ := mem_intrinsicInterior.mp hx
  let L : ℝ → affineSpan ℝ (hull s) := fun r =>
    ⟨(p : Space n) + r • v, by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ (hull s)).direction.smul_mem r hv) p.property⟩
  have cont : Continuous L :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  have base : L 0 = p := Subtype.ext (by simp [L])
  have mem : ∀ᶠ r : ℝ in 𝓝 0, (p : Space n) + r • v ∈ hull s :=
    (show Tendsto L (𝓝 0) (𝓝 p) by simpa only [base] using cont.tendsto 0)
      (mem_interior_iff_mem_nhds.mp hp)
  have h0 := interior_subset hp
  let D := (affineSpan ℝ (hull s)).direction
  apply D.closed_of_finiteDimensional.mem_of_tendsto
    (d.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  have punct : ∀ᶠ r : ℝ in 𝓝[≠] 0, (p : Space n) + r • v ∈ hull s :=
    mem.filter_mono nhdsWithin_le_nhds
  filter_upwards [punct] with r hr
  exact D.smul_mem _ (AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ (m hr)) (subset_affineSpan ℝ _ (m h0)))

-- Quantify over the intermediate point on the complex.
private lemma graphComp (m : MapsTo G K.space K.space)
    (f : DefinableGraph true univ (fun x : K.space => F x.val))
    (g : DefinableGraph true univ (fun x : K.space => G x.val)) :
    DefinableGraph true univ (fun x : K.space => (F ∘ G) x.val) := by
  let a : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (fun i => .inl (.inl i)) Sum.inr
  let b : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n :=
    Sum.elim Sum.inr (fun j => .inl (.inr j))
  unfold DefinableGraph at *
  have d := ((g.preimage_comp a).inter (f.preimage_comp b)).exists_of_finite
  convert d using 1
  ext z
  change (∃ x : K.space, x.val ∈ univ ∧ (∀ i, z (.inl i) = x.val i) ∧
      ∀ j, z (.inr j) = F (G x.val) j) ↔
    ∃ y : Space n, (∃ x : K.space, x.val ∈ univ ∧
        (∀ i, z (.inl i) = x.val i) ∧ ∀ j, y j = G x.val j) ∧
      ∃ u : K.space, u.val ∈ univ ∧ (∀ i, y i = u.val i) ∧ ∀ j, z (.inr j) = F u.val j
  constructor
  · rintro ⟨x, hx, s, t⟩
    exact ⟨G x.val, ⟨x, hx, s, fun _ => rfl⟩, ⟨G x.val, m x.property⟩,
      mem_univ _, fun _ => rfl, t⟩
  · rintro ⟨y, ⟨x, hx, s, l⟩, u, _, t, e⟩
    have eq : u.val = G x.val := (funext t).symm.trans (funext l)
    exact ⟨x, hx, s, by rwa [eq] at e⟩

private def Lip (F : Space n → Space n) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (F x) (F y) ≤ L * dist x y

private def Acts (K : OMA.S_arxiv_2611_16672_c2.Complex n) (F : Space n → Space n) : Prop :=
  ContDiff ℝ ∞ F ∧ Lip F ∧ DefinableGraph true univ (fun x : K.space => F x.val) ∧
  ∀ s ∈ K.faces, BijOn F (hull s) (hull s) ∧
    ∀ x ∈ intrinsicInterior ℝ (hull s), F x ∈ intrinsicInterior ℝ (hull s) ∧
      ∀ v ∈ (affineSpan ℝ (s : Set (Space n))).direction, fderiv ℝ F x v = 0 → v = 0

private def Tube (K : OMA.S_arxiv_2611_16672_c2.Complex n) (G : Space n → Space n) : Prop :=
  DefinableGraph true univ (fun x : K.space => G x.val) ∧ Lip G ∧
    ∃ (r : Space n → ℝ) (p : Space n × ℝ → Space n), Coordinates G r p ∧
      ∀ s ∈ K.faces, (EqOn G id (hull s) ∨ ∀ x ∈ intrinsicInterior ℝ (hull s),
        DifferentiableAt ℝ G x ∧ DifferentiableAt ℝ r x ∧ DifferentiableAt ℝ p (G x, r x)) ∧
        Rays G r p (hull s)

private lemma addTube (h : H1) (f : Acts K F) (g : Tube K G)
    (smooth : ContDiff ℝ ∞ (F ∘ G)) : Acts K (F ∘ G) := by
  obtain ⟨df, ⟨L, hl, lf⟩, gf, af⟩ := f
  obtain ⟨gg, ⟨M, hm, lg⟩, r, p, c, data⟩ := g
  have act (s) (hs : s ∈ K.faces) := rayAction h c (data s hs).2
  refine ⟨smooth, ⟨L * M, mul_nonneg hl hm, ?_⟩, graphComp ?_ gf gg, ?_⟩
  · intro x y
    rw [mul_assoc]
    exact (lf _ _).trans (mul_le_mul_of_nonneg_left (lg x y) hl)
  · intro x hx
    obtain ⟨s, hs, u⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact Geometry.SimplicialComplex.convexHull_subset_space hs ((act s hs).1.mapsTo u)
  intro s hs
  refine ⟨(af s hs).1.comp (act s hs).1, ?_⟩
  intro x hx
  have inside := (act s hs).2 hx
  obtain ⟨image, inj⟩ := (af s hs).2 _ inside
  refine ⟨image, ?_⟩
  intro v hv z
  rcases (data s hs).1 with fixed | reg
  · have same : EqOn (F ∘ G) F (hull s) := by
      intro y hy
      exact congrArg F (fixed hy)
    have eq := OMA.R_arxiv_2611_16672_c2_R2.on_simplex (s := (s : Set (Space n)))
      hx hv same (smooth.differentiable (by simp) x) (df.differentiable (by simp) x)
    exact ((af s hs).2 x hx).2 v hv (eq.symm.trans z)
  · obtain ⟨dg, dr, dp⟩ := reg x hx
    rw [fderiv_comp x (df.differentiable (by simp) _) dg, ContinuousLinearMap.comp_apply] at z
    exact recoverVector h c dg dr (reg _ inside).2.1 dp
      (inj _ (tangent (act s hs).1.mapsTo dg hx hv) z)

private def FlatAt (F : Space n → Space n) (A : Set (Space n)) (x : Space n) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x,
    ∃ z ∈ A, dist (F y) z ≤ C * dist y x ^ (m + 1)

variable {A : Set (Space n)} {x : Space n}

private lemma flatRay {C : ℝ} (hc : 0 ≤ C)
    (ray : ∀ᶠ y in 𝓝 x, ∃ z ∈ A, ∃ u ∈ Icc 0 (C * dist y x),
      ∃ v : Space n, ‖v‖ ≤ C ∧ G y = z + profile u • v) : FlatAt G A x := by
  intro m
  obtain ⟨D, hd, bound⟩ := profileBound m
  refine ⟨D * C ^ (m + 1) * C, by positivity, ?_⟩
  have cont : Continuous (fun y => C * dist y x) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  have atBase : C * dist x x < 1 / 2 := by
    rw [dist_self, mul_zero]
    norm_num
  have small : ∀ᶠ y in 𝓝 x, C * dist y x < 1 / 2 :=
    (cont.tendsto x).eventually (gt_mem_nhds atBase)
  filter_upwards [ray, small] with y hy lt
  obtain ⟨z, hz, u, hu, v, hv, e⟩ := hy
  refine ⟨z, hz, ?_⟩
  rw [e, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ D * (C * dist y x) ^ (m + 1) * C := by
      have b := (bound u hu.1 (hu.2.trans_lt lt)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 _) hd)
      exact mul_le_mul b hv (norm_nonneg _) ((abs_nonneg _).trans b)
    _ = _ := by rw [mul_pow]; ring

private lemma postFlat (hf : Lip F) (ma : MapsTo F A A) (hg : FlatAt G A x) :
    FlatAt (F ∘ G) A x := by
  obtain ⟨L, hl, lf⟩ := hf
  intro m
  obtain ⟨C, hc, b⟩ := hg m
  refine ⟨L * C, mul_nonneg hl hc, ?_⟩
  filter_upwards [b] with y hy
  obtain ⟨z, hz, e⟩ := hy
  refine ⟨F z, ma hz, ?_⟩
  rw [Function.comp_apply, mul_assoc]
  exact (lf _ _).trans (mul_le_mul_of_nonneg_left e hl)

private lemma preFlat (hf : FlatAt F A x) (hg : Lip G) (fixed : G x = x) :
    FlatAt (F ∘ G) A x := by
  obtain ⟨L, hl, lg⟩ := hg
  have b (y) : dist (G y) x ≤ L * dist y x := by
    simpa only [fixed] using lg y x
  have tend : Tendsto G (𝓝 x) (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have cont : Continuous (fun y => L * dist y x) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    have atBase : L * dist x x < ε := by simpa using he
    have small : ∀ᶠ y in 𝓝 x, L * dist y x < ε :=
      (cont.tendsto x).eventually (gt_mem_nhds atBase)
    exact small.mono fun y hy => (b y).trans_lt hy
  intro m
  obtain ⟨C, hc, k⟩ := hf m
  refine ⟨C * L ^ (m + 1), mul_nonneg hc (pow_nonneg hl _), ?_⟩
  filter_upwards [tend.eventually k] with y hy
  obtain ⟨z, hz, e⟩ := hy
  refine ⟨z, hz, e.trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (b y) _) hc

private lemma start (graph : DefinableGraph true univ (fun x : K.space => id x.val)) :
    Acts K id := by
  refine ⟨contDiff_id, ⟨1, zero_le_one, by simp⟩, graph, ?_⟩
  intro s _
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact hx
    · intro x _ y _ e
      exact e
    · intro x hx
      exact ⟨x, hx, rfl⟩
  intro x hx
  refine ⟨hx, ?_⟩
  intro v _ e
  simpa using e

private lemma iterateTubes (h : H1) (N : ℕ) (P Q : ℕ → Space n → Space n)
    (base : P 0 = id) (graph : DefinableGraph true univ (fun x : K.space => P 0 x.val))
    (smooth : ∀ i ≤ N, ContDiff ℝ ∞ (P i))
    (step : ∀ i < N, P (i + 1) = P i ∘ Q i ∧ Tube K (Q i)) :
    ∀ i ≤ N, Acts K (P i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [base] at graph ⊢
    exact start graph
  | succ i ih =>
    intro hi
    obtain ⟨e, g⟩ := step i hi
    rw [e]
    apply addTube h (ih (Nat.le_of_succ_le hi)) g
    rw [← e]
    exact smooth _ hi

private lemma retain (N : ℕ) (P Q : ℕ → Space n → Space n)
    (step : ∀ i < N, P (i + 1) = P i ∘ Q i ∧ Tube K (Q i))
    (i : ℕ) (flat : FlatAt (P (i + 1)) A x)
    (fixed : ∀ j, i < j → j < N → Q j x = x) :
    ∀ j ≤ N, i < j → FlatAt (P j) A x := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
    intro hj lt
    by_cases e : i = j
    · subst j
      exact flat
    have l : i < j := by omega
    obtain ⟨eq, tube⟩ := step j hj
    rw [eq]
    exact preFlat (ih (Nat.le_of_succ_le hj) l) tube.2.1 (fixed j l hj)

end Helpers

theorem main : H1 → H2 → OMA.R_arxiv_2611_16672_c2_R2_H2_R1.H1 := by
  intro h tubes n K fin t ht
  obtain ⟨N, P, Q, base, graph, smooth, data, cover⟩ := tubes n K fin t ht
  have step : ∀ i < N, P (i + 1) = P i ∘ Q i ∧ Tube K (Q i) := data
  have act := iterateTubes h N P Q base graph smooth step
  obtain ⟨df, lip, gf, faces⟩ := act N le_rfl
  refine ⟨P N, df, lip, gf, faces, ?_⟩
  intro x hx
  obtain ⟨i, hi, fixed, C, hc, ray⟩ := cover x hx
  have atStep : FlatAt (P (i + 1)) (hull t) x := by
    rw [(step i hi).1]
    have a := act i hi.le
    exact postFlat a.2.1 (a.2.2.2 t ht).1.mapsTo (flatRay hc ray)
  exact retain N P Q step i atStep fixed N le_rfl hi

end OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1
