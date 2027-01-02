import OMAStatements.S_mo_29586_c2

open OMA.S_mo_29586_c2
open scoped ComplexConjugate
noncomputable section
namespace Magnetic

variable {V : Type} [Fintype V]

private lemma hermitian (G : Network V) (f g : V → ℂ) :
    ∑ i, conj (f i) * lap G g i = ∑ i, conj (lap G f i) * g i := by
  simp only [lap, map_sum, map_mul, map_sub, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.symm j i, ← G.rev i j]
    ring

private lemma edge (a b : ℂ) (w : ℝ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (conj a * (w * (a - b))).re = w * ‖a - b‖ ^ 2 / 2 := by
  have eq : Complex.normSq a = Complex.normSq b := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, ha, hb]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im] at *
  linarith only [congrArg (fun r : ℝ => w * r) eq]

private lemma cut [DecidableEq V] (G : Network V) (S : Finset V) (p : V → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    (∑ i, conj (label S p i) * lap G (label S p) i).re =
        boundary G S + mismatch G S p / 2 := by
  rw [Complex.re_sum, ← Finset.sum_subset (Finset.subset_univ S)
    (fun i _ hi => by simp [label, hi])]
  unfold boundary mismatch
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lap, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_sum_compl S,
    add_comm, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_compl.mp hj
    simp only [label, Set.indicator_of_mem (show i ∈ (↑S : Set V) from hi),
      Set.indicator_of_notMem (show j ∉ (↑S : Set V) from hj'), mul_zero, sub_zero]
    rw [mul_left_comm, mul_comm (conj _), Complex.mul_conj, ← Complex.sq_norm, hp]
    simp
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [label, Set.indicator_of_mem (show i ∈ (↑S : Set V) from hi),
      Set.indicator_of_mem (show j ∈ (↑S : Set V) from hj)]
    exact edge _ _ _ (hp i) (by rw [norm_mul, G.unit, hp, one_mul])

private def wave (k : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  (Real.sin (k * (1-x)) : ℂ) * a + (Real.sin (k*x) : ℂ) * b

private def slope (k : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  (Real.cos (k * (1-x)) : ℂ) * (-k : ℂ) * a + (Real.cos (k*x) : ℂ) * k * b

private lemma dwave (k : ℝ) (a b : ℂ) (x : ℝ) :
    HasDerivAt (wave k a b) (slope k a b x) x := by
  have l := (((hasDerivAt_id' x).const_sub 1).const_mul k).sin.ofReal_comp
  have r := ((hasDerivAt_id' x).const_mul k).sin.ofReal_comp
  simpa only [slope, mul_one, mul_neg, Complex.ofReal_mul, Complex.ofReal_neg] using! (l.mul_const a).add (r.mul_const b)

private lemma dslope (k : ℝ) (a b : ℂ) (x : ℝ) :
    HasDerivAt (slope k a b) (-(k : ℂ)^2 * wave k a b x) x := by
  have l := (((hasDerivAt_id' x).const_sub 1).const_mul k).cos.ofReal_comp
  have r := ((hasDerivAt_id' x).const_mul k).cos.ofReal_comp
  convert ((l.mul_const (-k : ℂ)).mul_const a).add
    ((r.mul_const (k : ℂ)).mul_const b) using 1 <;> try rfl
  unfold wave
  push_cast
  ring

private def temp (r t : ℝ) : ℂ := Real.exp (-r * t)

private lemma dtemp (r t : ℝ) : HasDerivAt (temp r) (temp r t * (-r : ℂ)) t := by
  simpa only [temp, mul_one, Complex.ofReal_mul, Complex.ofReal_neg] using! ((hasDerivAt_id' t).const_mul (-r)).exp.ofReal_comp

private lemma heat (k : ℝ) (a b c : ℂ) (t x : ℝ) :
    DifferentiableAt ℝ (fun s => temp (k^2) s * c * wave k a b x) t ∧
    ContDiff ℝ 2 (fun y => temp (k^2) t * c * wave k a b y) ∧
    deriv (fun s => temp (k^2) s * c * wave k a b x) t =
      deriv (deriv (fun y => temp (k^2) t * c * wave k a b y)) x := by
  have dt := ((dtemp (k^2) t).mul_const c).mul_const (wave k a b x)
  refine ⟨dt.differentiableAt, ?_, ?_⟩
  · unfold wave
    simp only [← Complex.ofRealCLM_apply]
    fun_prop
  · have dx : deriv (fun y => temp (k^2) t * c * wave k a b y) =
        fun y => temp (k^2) t * c * slope k a b y :=
      funext fun y => ((dwave k a b y).const_mul _).deriv
    rw [dt.deriv, dx, ((dslope k a b x).const_mul (temp (k^2) t * c)).deriv]
    push_cast
    ring

private lemma scaleLap (G : Network V) (f : V → ℂ) (z : ℂ) (i : V) :
    lap G (fun j => z * f j) i = z * lap G f i := by
  unfold lap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma flux (G : Network V) (k : ℝ) (f : V → ℂ) (i : V)
    (he : lap G f i = ((1 - Real.cos k) * mass G i : ℝ) * (f i : ℂ)) (z : ℂ) :
    ∑ j, (G.w i j : ℂ) * deriv (fun x => z * wave k (f i) (G.phase i j * f j) x) 0 = 0 := by
  calc
    _ = z * k * (((1 - Real.cos k) * mass G i : ℝ) * (f i : ℂ) - lap G f i) := by
      unfold lap mass
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [((dwave k (f i) (G.phase i j * f j) 0).const_mul z).deriv]
      simp [slope]
      ring
    _ = 0 := by rw [he, sub_self, mul_zero]

end Magnetic
open Magnetic

theorem OMA.solution : type_of% @OMA.S_mo_29586_c2.main := by
  intro V inst dec G
  refine ⟨hermitian G, ?_, ?_⟩
  · intro S p hp
    have hc := cut G S p hp
    refine ⟨hc, ?_⟩
    intro u hu h0
    have hd (i : V) (_ : i ∈ Finset.univ) :
        HasDerivAt (fun t => conj (label S p i) * ((mass G i : ℂ) * u t i))
          (-(conj (label S p i) * lap G (label S p) i)) (0 : ℝ) := by
      obtain ⟨hd, he⟩ := hu 0 i
      rw [h0] at he
      rw [← mul_neg, ← he]
      exact (hd.hasDerivAt.const_mul _).const_mul _
    have hs := HasDerivAt.fun_sum hd
    rw [Finset.sum_neg_distrib] at hs
    rw [← hc, ← Complex.neg_re]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hs
  intro k f hk _hf he
  let c := (Real.sin k : ℂ)⁻¹
  refine ⟨fun t i => temp (1 - Real.cos k) t * f i,
    fun t i j x => temp (k^2) t * c * wave k (f i) (G.phase i j * f j) x,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [temp]
  · intro t i
    have dt := (dtemp (1 - Real.cos k) t).mul_const (f i)
    refine ⟨dt.differentiableAt, ?_⟩
    rw [dt.deriv, scaleLap, he]
    push_cast
    ring
  · intro t i j
    have hs : (Real.sin k : ℂ) ≠ 0 := by exact_mod_cast hk
    rw [Complex.ofReal_sin] at hs
    constructor <;> simp [temp, wave, c] <;> field_simp
  · intro t i j x
    have hu : G.phase i j * G.phase j i = 1 := by
      rw [G.rev i j, Complex.mul_conj, ← Complex.sq_norm, G.unit]
      simp
    unfold wave
    simp only [sub_sub_cancel]
    linear_combination -(temp (k^2) t * c * (Real.sin (k * (1-x)) : ℂ) * f i) * hu
  · exact fun t i => flux G k f i (he i) _
  · exact fun t i j x => heat k (f i) (G.phase i j * f j) c t x

end
