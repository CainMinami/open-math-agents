import OMAStatements.S_mo_81933_c2

open OMA.S_mo_81933_c2 Polynomial Set Metric
open scoped Real
noncomputable section
namespace CosProof

def θ (x : ℝ) := (x + 1) * (π / 2)
def g : E := ⟨fun x => Real.cos (θ x), by unfold θ; fun_prop⟩
def L := (aeval g : ℝ[X] →ₐ[ℝ] E).toLinearMap
def V (n : ℕ) := (degreeLT ℝ (n+1)).map L

lemma onto (t : ℝ) (ht : t ∈ J) : ∃ x : ↥J, g x = t := by
  obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := Real.surjOn_cos ht
  have hp := Real.pi_pos
  refine ⟨⟨y * 2 / π - 1, ?_⟩, ?_⟩
  · constructor
    · linarith [div_nonneg (show 0 ≤ y * 2 by linarith) hp.le]
    · linarith [(div_le_iff₀ hp).2 (show y * 2 ≤ 2 * π by linarith)]
  · change Real.cos ((y * 2 / π - 1 + 1) * (π / 2)) = _
    congr 1
    field_simp
    ring

lemma inj : Function.Injective L := by
  intro p q h
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono
  intro t ht
  obtain ⟨x, rfl⟩ := onto t ht
  change p.eval (g x) = q.eval (g x)
  simpa [L] using congrArg (fun f : E => f x) h

lemma dims (n : ℕ) : FiniteDimensional ℝ (V n) ∧ Module.finrank ℝ (V n) = n+1 := by
  let e := ((degreeLT ℝ (n+1)).equivMapOfInjective L inj).symm.trans
    (degreeLTEquiv ℝ (n+1))
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective, by
    simpa [V] using! e.finrank_eq⟩

lemma dense : Dense (⋃ n, (V n : Set E)) := by
  have sep : (aeval g : ℝ[X] →ₐ[ℝ] E).range.SeparatesPoints := by
    intro x y h
    refine ⟨g, ⟨g, ⟨X, aeval_X g⟩, rfl⟩, ?_⟩
    intro he
    have ht (u : ↥J) : θ u ∈ Icc 0 π := by
      obtain ⟨hu, hv⟩ := u.property
      unfold θ
      constructor <;> nlinarith [Real.pi_pos]
    have he' := Real.injOn_cos (ht x) (ht y) he
    exact h (Subtype.ext (by
      unfold θ at he'
      linarith [mul_right_cancel₀ (show π / 2 ≠ 0 by positivity) he']))
  intro f
  apply closure_mono _ (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    (aeval g : ℝ[X] →ₐ[ℝ] E).range sep f : f ∈ closure (↑(aeval g : ℝ[X] →ₐ[ℝ] E).range : Set E))
  rintro _ ⟨p, rfl⟩
  refine mem_iUnion.mpr ⟨p.natDegree, p, mem_degreeLT.mpr ?_, rfl⟩
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self p.natDegree)

variable {N : ℕ}

def P (a : Fin N → ℝ) (z : ℂ) := ∑ i, (a i : ℂ) * z ^ (i : ℕ)
def Q (a : Fin N → ℝ) (w : ℂ) :=
  ∑ i, (a i : ℂ) * ((w^2 + 1) / 2) ^ (i : ℕ) * w ^ (N - (i : ℕ))

lemma identityQ (a : Fin N → ℝ) {w : ℂ} (hw : w ≠ 0) :
    Q a w = P a ((w + w⁻¹) / 2) * w ^ N := by
  unfold P Q
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (w^2 + 1) / 2 = (w + w⁻¹) / 2 * w by field_simp, mul_pow,
    mul_assoc (a i : ℂ) _ _ |>.symm, mul_assoc, ← pow_add, Nat.add_sub_of_le i.isLt.le]

lemma disk (a : Fin N → ℝ) (M : ℝ) (h : ∀ t ∈ J, ‖P a t‖ ≤ M)
    {w : ℂ} (hw : w ≠ 0) (hw' : ‖w‖ ≤ 1) :
    ‖P a ((w + w⁻¹) / 2)‖ * ‖w‖ ^ N ≤ M := by
  rw [← norm_pow, ← norm_mul, ← identityQ a hw]
  have hd : Differentiable ℂ (Q a) := by unfold Q; fun_prop
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) hd.diffContOnCl
  · rw [frontier_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]
    intro u hu
    have hu' : ‖u‖ = 1 := by simpa using hu
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu']; norm_num)
    rw [identityQ a hu0, norm_mul, norm_pow, hu', one_pow, mul_one,
      Complex.inv_eq_conj hu', show (u + (starRingEnd ℂ) u) / 2 = (u.re : ℂ) by
        rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
    exact h _ (abs_le.mp ((Complex.abs_re_le_norm u).trans_eq hu'))
  · rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]
    simpa using hw'

lemma growth (a : Fin N → ℝ) (M : ℝ) (h : ∀ t ∈ J, ‖P a t‖ ≤ M)
    (u : ℂ) (hu : |u.re| * N ≤ π / 2) :
    ‖P a ((Complex.exp u + Complex.exp (-u)) / 2)‖ ≤ Real.exp (π / 2) * M := by
  have aux (v : ℂ) (hv : v.re ≤ 0) (hl : -(π / 2) ≤ (N : ℝ) * v.re) :
      ‖P a ((Complex.exp v + Complex.exp (-v)) / 2)‖ ≤ Real.exp (π / 2) * M := by
    have d := disk a M h (Complex.exp_ne_zero v)
      (by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hv)
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Complex.exp_neg] at d
    rw [mul_comm (Real.exp _), ← div_inv_eq_mul, le_div_iff₀ (by positivity),
      ← Real.exp_neg]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) (norm_nonneg _)) d
  rcases le_total u.re 0 with h1|h1
  · exact aux u h1 (by rw [abs_of_nonpos h1] at hu; nlinarith)
  · rw [add_comm]
    simpa only [neg_neg] using aux (-u) (by simpa) (by
      rw [abs_of_nonneg h1] at hu
      rw [Complex.neg_re]
      nlinarith)

def F (a : Fin N → ℝ) (z : ℂ) := P a (Complex.cos ((z + 1) * (π / 2 : ℂ)))

lemma circle (a : Fin N → ℝ) (M : ℝ) (h : ∀ t ∈ J, ‖P a t‖ ≤ M)
    (hN : 0 < (N : ℝ)) (x : ℝ) (z : ℂ) (hz : z ∈ sphere (x : ℂ) (N : ℝ)⁻¹) :
    ‖F a z‖ ≤ Real.exp (π / 2) * M := by
  unfold F Complex.cos
  rw [neg_mul]
  apply growth a M h
  have him := Complex.abs_im_le_norm (z - (x : ℂ))
  rw [mem_sphere_iff_norm.mp hz, Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  simp [Complex.mul_re, Complex.mul_im, abs_mul, abs_of_pos (show 0 < π / 2 by positivity)]
  calc
    _ ≤ ((N : ℝ)⁻¹ * (π / 2)) * N := by
      gcongr
    _ = _ := by field_simp

lemma realDerivs (f : ℂ → ℂ) (hf : Differentiable ℂ f) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (f x).re) = fun x : ℝ => (iteratedDeriv k f x).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd : Differentiable ℂ (iteratedDeriv k f) :=
      ContDiff.differentiable_iteratedDeriv' k hf.contDiff
    exact (hd (x : ℂ)).hasDerivAt.real_of_complex.deriv

lemma castP (p : ℝ[X]) (hp : p ∈ degreeLT ℝ N) (t : ℝ) :
    P (degreeLTEquiv ℝ N ⟨p, hp⟩) t = ((p.eval t : ℝ) : ℂ) := by
  rw [eval_eq_sum_degreeLTEquiv hp]
  simp [P]

lemma Freal (p : ℝ[X]) (hp : p ∈ degreeLT ℝ N) (x : ↥J) :
    F (degreeLTEquiv ℝ N ⟨p, hp⟩) x.val = (L p x : ℂ) := by
  rw [show L p x = p.eval (g x) by simp [L], ← castP p hp]
  simp [F, g, θ]

end CosProof
open CosProof

theorem OMA.solution : type_of% @OMA.S_mo_81933_c2.main := by
  intro α hα
  refine ⟨V, fun k => (k.factorial : ℝ) * Real.exp (π / 2), dims,
    fun n => Submodule.map_mono (degreeLT_mono (Nat.le_succ _)), CosProof.dense,
    fun k => by positivity, ?_⟩
  intro n p hp
  obtain ⟨q, hq, rfl⟩ := hp
  let a := degreeLTEquiv ℝ (n+1) ⟨q, hq⟩
  have hd : Differentiable ℂ (F a) := by unfold F P; fun_prop
  have hc : ContDiff ℝ ⊤ (fun x : ℝ => (F a x).re) :=
    ContDiff.real_of_complex hd.contDiff
  refine ⟨fun x => (F a x).re, fun x => ?_, hc.contDiffOn, ?_⟩
  · change (F (degreeLTEquiv ℝ (n+1) ⟨q, hq⟩) x.val).re = _
    rw [Freal, Complex.ofReal_re]
  have hm : ∀ t ∈ J, ‖P a t‖ ≤ ‖L q‖ := by
    intro t ht
    obtain ⟨x, rfl⟩ := onto t ht
    unfold a
    rw [castP, Complex.norm_real]
    simpa [L] using (L q).norm_coe_le_norm x
  intro k x hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))
    (hd.contDiff.real_of_complex.contDiffAt) hx, realDerivs _ hd]
  have hn : 0 < (↑(n + 1) : ℝ) := by positivity
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (inv_pos.mpr hn) hd.diffContOnCl (circle a _ hm hn x)
  refine (Complex.abs_re_le_norm _).trans (hb.trans ?_)
  rw [inv_pow, div_inv_eq_mul]
  have hpow : (↑(n + 1) : ℝ) ^ k ≤ (↑(n + 1) : ℝ) ^ (α * (k : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by simp)
      (le_mul_of_one_le_left (by positivity) hα)
  calc
    _ = (k.factorial : ℝ) * Real.exp (π / 2) * (↑(n + 1) : ℝ) ^ k * ‖L q‖ := by ring
    _ ≤ _ := by gcongr

end
