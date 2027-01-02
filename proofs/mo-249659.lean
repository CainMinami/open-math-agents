import OMAStatements.S_mo_249659

/-!
# Piecewise-affine approximation in the Lipschitz norm

Source: https://mathoverflow.net/questions/249659
Credit: @thomasharvey94
Source: Qiaochu Yuan's triangulation suggestion at https://mathoverflow.net/questions/249659
Source: https://github.com/lefttosolve2/open-math-agents/blob/99f2098de859a48bd80744b7a36c1f4b812ffba1/proofs/mo-249659.lean

The nodal interpolant on the diagonally divided square mesh is written globally as a sum of hat
functions, so it is continuous. On a cell it is the corner value plus the two edge increments times
the local coordinates plus the mixed difference times their minimum. Subtracting the derivative at
one corner and using the mean value theorem bounds the increments of the error, and a fencing lemma
glues the cell estimates along segments.
-/

namespace OMA.S_mo_249659

open Set Filter Topology AffineMap

noncomputable def hat (s t : ℝ) : ℝ := max 0 (1 - max (max |s| |t|) |s-t|)

noncomputable def tent (a h : ℝ) (n : ℕ) (f : Plane → ℝ) (p : Plane) : ℝ :=
  ∑ k ∈ Finset.range (n+2), ∑ l ∈ Finset.range (n+2),
    f (a+k*h, a+l*h) * hat ((p.1-a)/h - k) ((p.2-a)/h - l)

theorem far {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {i k : ℕ} (h : k ≠ i ∧ k ≠ i+1) : 1 ≤ |i+u-k| := by
  rw [le_abs]
  rcases (by omega : k+1 ≤ i ∨ i+2 ≤ k) with h | h <;> rify at h <;> [left; right] <;> linarith [hu.1, hu.2]

theorem tent_eq {a h u v : ℝ} (hh : h ≠ 0) {n i j : ℕ} (hi : i < n+1) (hj : j < n+1) (f : Plane → ℝ)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    tent a h n f (a+i*h+h*u, a+j*h+h*v) = linearPatch f (a+i*h) (a+j*h) h u v := by
  have e (m : ℕ) (w : ℝ) : (a+m*h+h*w-a)/h = m+w := by field_simp; ring
  have z (s t : ℝ) (H : 1 ≤ |s| ∨ 1 ≤ |t|) : hat s t = 0 :=
    max_eq_left (sub_nonpos.2 (le_max_of_le_left (le_max_iff.2 H)))
  unfold tent
  rw [← Finset.sum_product', ← Finset.sum_subset (s₁ := {i,i+1} ×ˢ {j,j+1})
    (fun x hx => by simp at hx ⊢; omega) (fun x _ hx => by
      simp only [Finset.mem_product, not_and_or, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [e, e, z _ _ (hx.imp (far hu) (far hv)), mul_zero])]
  simp [Finset.sum_product, e, add_one_mul, ← add_assoc]
  unfold hat linearPatch
  split_ifs <;> simp (disch := grind) only [abs_of_nonneg, abs_of_nonpos, max_eq_left, max_eq_right] <;> ring

theorem cell_est {a h t M α β : ℝ} (hh : 0 < h) {n i j : ℕ} (hi : i < n+1) (hj : j < n+1) {f r : Plane → ℝ}
    (hf : ∀ z, f z = r z + z.1*α + z.2*β) {p q : Plane}
    (hp : p ∈ Icc (a+i*h, a+j*h) (a+i*h+h, a+j*h+h)) (hq : q ∈ Icc (a+i*h, a+j*h) (a+i*h+h, a+j*h+h))
    (hd : dist p q ≤ t*h)
    (hM : ∀ z ∈ Icc (a+i*h, a+j*h) (a+i*h+h, a+j*h+h), ∀ w ∈ Icc (a+i*h, a+j*h) (a+i*h+h, a+j*h+h),
      |r z - r w| ≤ M) :
    |(tent a h n f p - f p) - (tent a h n f q - f q)| ≤ 4*t*M + |r p - r q| := by
  set x := a+i*h
  set y := a+j*h
  have key : ∀ z ∈ Icc (x,y) (x+h,y+h), tent a h n f z - f z =
      r (x,y) + (z.1-x)/h * (r (x+h,y) - r (x,y)) + (z.2-y)/h * (r (x,y+h) - r (x,y))
      + min ((z.1-x)/h) ((z.2-y)/h) * ((r (x+h,y+h) - r (x+h,y)) - (r (x,y+h) - r (x,y))) - r z := by
    intro z hz
    have c (s : ℝ) : h*(s/h) = s := mul_div_cancel₀ s hh.ne'
    have m (s w : ℝ) (h1 : w ≤ s) (h2 : s ≤ w+h) : (s-w)/h ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 h1) hh.le, (div_le_one hh).2 (sub_le_iff_le_add'.2 h2)⟩
    have E : _ = linearPatch f x y h _ _ := tent_eq (a := a) hh.ne' hi hj f (m _ _ hz.1.1 hz.2.1) (m _ _ hz.1.2 hz.2.2)
    rw [c, c, add_sub_cancel, add_sub_cancel, Prod.mk.eta] at E
    rw [E, linearPatch, min_comm, min_def]
    split_ifs <;> simp only [hf] <;> field_simp <;> ring
  rw [key p hp, key q hq]
  have u (c d e : ℝ) (H : |c-d| ≤ t*h) : |(c-e)/h - (d-e)/h| ≤ t := by
    rwa [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have T {c d N : ℝ} (hc : |c| ≤ t) (hd : |d| ≤ N) : |c*d| ≤ t*N := by
    rw [abs_mul]; exact mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)
  have c : (x,y) ∈ Icc (x,y) (x+h,y+h) ∧ (x+h,y) ∈ Icc (x,y) (x+h,y+h) ∧
      (x,y+h) ∈ Icc (x,y) (x+h,y+h) ∧ (x+h,y+h) ∈ Icc (x,y) (x+h,y+h) := by
    simp [Prod.le_def, hh.le]
  have h1 := u _ _ x ((le_max_left _ _).trans hd)
  have h2 := u _ _ y ((le_max_right _ _).trans hd)
  have e1 := abs_le.1 (T h1 (hM _ c.2.1 _ c.1))
  have e2 := abs_le.1 (T h2 (hM _ c.2.2.1 _ c.1))
  have e3 := abs_le.1 (T ((abs_min_sub_min_le_max ..).trans (max_le h1 h2))
    ((abs_sub _ _).trans (add_le_add (hM _ c.2.2.2 _ c.2.1) (hM _ c.2.2.1 _ c.1))))
  rw [abs_le]
  constructor <;> linarith [le_abs_self (r p - r q), neg_abs_le (r p - r q)]

theorem glue {ι : Type} [Finite ι] {a b L : ℝ} {C : ι → Set Plane} (hc : ∀ i, IsClosed (C i))
    (hv : ∀ z ∈ square a b, ∃ i, z ∈ C i) {F : Plane → ℝ} (hF : ContinuousOn F (square a b))
    (hL : ∀ i, ∀ z ∈ C i, ∀ w ∈ C i, |F z - F w| ≤ L * dist z w) {x y : Plane}
    (hx : x ∈ square a b) (hy : y ∈ square a b) : |F x - F y| ≤ L * dist x y := by
  let p : ℝ → Plane := lineMap x y
  have hm : MapsTo p (Icc 0 1) (square a b) := fun _ => (convex_Icc _ _).lineMap_mem hx hy
  have hp : Continuous p := (lipschitzWith_lineMap x y).continuous
  have := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => |F x - F (p t)|) (a := 0) (b := 1)
    (B := fun t => t * (L * dist x y)) (continuousOn_const.sub (hF.comp hp.continuousOn hm)).abs
    (by simp [p]) (by fun_prop) (fun _ _ => (hasDerivWithinAt_id ..).mul_const _) ?_ (right_mem_Icc.2 zero_le_one)
  · simpa [p] using this
  intro t ht r hr
  refine Eventually.frequently ?_
  filter_upwards [nhdsWithin_le_nhds (hp.continuousAt ((locallyFinite_of_finite C).iInter_compl_mem_nhds hc _)),
    self_mem_nhdsWithin, Ioo_mem_nhdsGT ht.2] with s H hs h1
  have d : 0 < s - t := sub_pos.2 hs
  obtain ⟨i,hi⟩ := hv _ (hm ⟨ht.1.trans hs.le, h1.2.le⟩)
  have := hL i _ (by_contra fun h => mem_iInter₂.1 H i h hi) _ hi
  rw [dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm t, abs_of_pos d] at this
  rw [slope_def_field, div_lt_iff₀ d]
  have := abs_sub_abs_le_abs_sub (F x - F (p s)) (F x - F (p t))
  rw [sub_sub_sub_cancel_left] at this
  nlinarith [mul_lt_mul_of_pos_right (show L * dist x y < r by simpa using hr) d]

end OMA.S_mo_249659

section
open Set Filter Topology OMA.S_mo_249659

theorem OMA.solution : type_of% @OMA.S_mo_249659.main := by
  intro a b hab f hf
  let h := fun n : ℕ => (b-a)/(n+1 : ℕ)
  have hh n : 0 < h n := div_pos (sub_pos.2 hab) (by positivity)
  have e n : a+(n+1)*h n = b := by simp [h]; field_simp; ring
  let C := fun n (ij : Fin (n+1) × Fin (n+1)) =>
    Icc (a+ij.1*h n, a+ij.2*h n) (a+ij.1*h n+h n, a+ij.2*h n+h n)
  have B n (i : Fin (n+1)) : a ≤ a+i*h n ∧ a+i*h n+h n ≤ b := by
    have : (i+1 : ℝ) ≤ n+1 := mod_cast i.isLt
    have := mul_le_mul_of_nonneg_right this (hh n).le
    have : 0 ≤ i * h n := mul_nonneg (by positivity) (hh n).le
    constructor <;> linarith [e n]
  have sub n ij : C n ij ⊆ square a b :=
    Icc_subset_Icc ⟨(B n ij.1).1, (B n ij.2).1⟩ ⟨(B n ij.1).2, (B n ij.2).2⟩
  have cov n : ∀ p ∈ square a b, ∃ ij, p ∈ C n ij := by
    have one (m : ℕ) (s : ℝ) (h1 : a ≤ s) (h2 : s ≤ a+(m+1)*h n) :
        ∃ i ≤ m, s ∈ Icc (a+i*h n) (a+i*h n+h n) := by
      induction m with
      | zero => exact ⟨0, le_rfl, by simpa, by simpa using h2⟩
      | succ m ih =>
        rcases le_total s (a+(m+1)*h n) with H | H
        · obtain ⟨i,hi,hm⟩ := ih H; exact ⟨i, by omega, hm⟩
        · exact ⟨m+1, le_rfl, by simpa, by push_cast at h2 ⊢; linarith⟩
    intro p hp
    obtain ⟨i,hi,h1⟩ := one n p.1 hp.1.1 ((e n).symm ▸ hp.2.1)
    obtain ⟨j,hj,h2⟩ := one n p.2 hp.1.2 ((e n).symm ▸ hp.2.2)
    exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ⟨h1.1, h2.1⟩, h1.2, h2.2⟩
  have diam n ij : ∀ z ∈ C n ij, ∀ w ∈ C n ij, dist z w ≤ h n := fun z hz w hw => by
    simpa [Prod.dist_eq] using max_le_max (Real.dist_le_of_mem_Icc ⟨hz.1.1, hz.2.1⟩ ⟨hw.1.1, hw.2.1⟩)
      (Real.dist_le_of_mem_Icc ⟨hz.1.2, hz.2.2⟩ ⟨hw.1.2, hw.2.2⟩)
  have var {E : Type} [PseudoMetricSpace E] (F : Plane → E) (hF : ContinuousOn F (square a b)) (d : ℝ)
      (hd : 0 < d) : ∀ᶠ n in atTop, ∀ ij, ∀ z ∈ C n ij, ∀ w ∈ C n ij, dist (F z) (F w) ≤ d := by
    obtain ⟨r, hr, H⟩ := Metric.uniformContinuousOn_iff_le.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hF) d hd
    have L : Tendsto h atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [L.eventually (ge_mem_nhds hr)] with n hn ij z hz w hw
    exact H z (sub n ij hz) w (sub n ij hw) ((diam n ij z hz w hw).trans hn)
  have hc n ij : (a+ij.1*h n, a+ij.2*h n) ∈ C n ij := by
    simp [C, Prod.le_def, (hh n).le]
  refine ⟨fun n => tent a (h n) n f, fun n => ⟨fun i j u hu v hv => tent_eq (hh n).ne' i.isLt j.isLt f hu hv,
    (by unfold tent hat; fun_prop : Continuous (tent a (h n) n f)).continuousOn⟩,
    fun ε hε => ?_, fun h1 ε hε => ?_⟩
  · filter_upwards [var f hf (ε/5) (by positivity)] with n H p hp
    obtain ⟨ij, hij⟩ := cov n p hp
    have A := cell_est (α := 0) (β := 0) (t := 1) (hh n) ij.1.isLt ij.2.isLt (f := f) (r := f) (by simp) hij
      (hc n ij) ((diam n ij _ hij _ (hc n ij)).trans_eq (one_mul _).symm) (H ij)
    have E : tent a (h n) n f (a+ij.1*h n, a+ij.2*h n) = f (a+ij.1*h n, a+ij.2*h n) := by
      simpa [linearPatch] using tent_eq (a := a) (u := 0) (v := 0) (hh n).ne' ij.1.isLt ij.2.isLt f
        (by simp) (by simp)
    rw [E, sub_self, sub_zero] at A
    have : |f p - f (a+ij.1*h n, a+ij.2*h n)| ≤ ε/5 := H ij p hij _ (hc n ij)
    linarith
  · let D := fderivWithin ℝ f (square a b)
    have hs : UniqueDiffOn ℝ (square a b) := by
      rw [square, ← Icc_prod_Icc]; exact (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hab)
    filter_upwards [var D (h1.continuousOn_fderivWithin hs le_rfl) (ε/5) (by positivity)] with n H p hp q hq
    refine glue (C := C n) (F := fun p => tent a (h n) n f p - f p) (fun _ => isClosed_Icc) (cov n)
      ((by unfold tent hat; fun_prop : Continuous (tent a (h n) n f)).continuousOn.sub hf)
      (fun ij p hp q hq => ?_) hp hq
    let c : Plane := (a+ij.1*h n, a+ij.2*h n)
    have A (z : Plane) : D c z = z.1 * D c (1,0) + z.2 * D c (0,1) := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; simp
    have l : ∀ z ∈ C n ij, ∀ w ∈ C n ij, |(f z - D c z) - (f w - D c w)| ≤ ε/5 * dist z w := by
      intro z hz w hw
      have := (convex_Icc _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (f' := D) (φ := D c)
        (C := ε/5) (fun z hz => (h1.differentiableOn one_ne_zero z (sub n ij hz)).hasFDerivWithinAt.mono
          (sub n ij)) (fun z hz => by simpa only [dist_eq_norm] using H ij z hz c (hc n ij)) hw hz
      rwa [map_sub, sub_sub_sub_comm, ← dist_eq_norm] at this
    have B := cell_est (α := D c (1,0)) (β := D c (0,1)) (t := dist p q / h n) (M := ε/5 * h n) (hh n)
      ij.1.isLt ij.2.isLt (f := f) (r := fun z => f z - D c z) (fun z => by rw [A z]; ring) hp hq
      (div_mul_cancel₀ _ (hh n).ne').ge
      (fun z hz w hw => (l z hz w hw).trans (mul_le_mul_of_nonneg_left (diam n ij z hz w hw) (by positivity)))
    have : 4 * (dist p q / h n) * (ε/5 * h n) = 4*(ε/5)*dist p q := by
      have := (hh n).ne'
      field_simp
    linarith [l p hp q hq]

end
