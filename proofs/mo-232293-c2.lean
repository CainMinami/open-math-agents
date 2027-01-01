import OMAStatements.S_mo_232293_c2

open OMA.S_mo_232293_c2 Filter Topology Function
namespace MO232293

variable {B : Type} [NonUnitalCStarAlgebra B]

private lemma approx (y : B) (hy : IsSelfAdjoint y) :
    y ∈ closure (Set.range fun z : B => y * y * z) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  let f : ℝ → ℝ := fun t => t / (t^2 + d^2)
  have hf : Continuous f := by
    unfold f
    exact continuous_id.div (by fun_prop) (fun t => by positivity)
  refine ⟨_, ⟨cfcₙ f y, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have h : cfcₙ (fun t : ℝ => t - t * t * f t) y = y - y * y * cfcₙ f y := by
    rw [cfcₙ_sub (fun t : ℝ => t) (fun t => t * t * f t) y (by fun_prop) rfl (by fun_prop) (by simp),
      cfcₙ_mul (fun t => t * t) f y (by fun_prop) (by simp) hf.continuousOn (by simp [f]),
      cfcₙ_mul (fun t : ℝ => t) (fun t => t) y]
    have hi : cfcₙ (fun t : ℝ => t) y = y := cfcₙ_id ℝ y hy
    rw [hi]
  rw [← h]
  refine lt_of_le_of_lt (norm_cfcₙ_le (c := d) ?_) (half_lt_self hε)
  intro t _
  have hp : 0 < t^2 + d^2 := by positivity
  rw [Real.norm_eq_abs, abs_le]
  dsimp [f]
  constructor <;> field_simp <;>
    nlinarith [mul_nonneg hd.le (sq_nonneg (t - d)), mul_nonneg hd.le (sq_nonneg (t + d)),
      mul_nonneg hd.le (sq_nonneg t), pow_pos hd 3]

private lemma sameNorm {u v : B} (h : star u * u = star v * v) : ‖u‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, h]

private lemma transfer {a b : B} (h : star a * a = star b * b) (z : B) :
    ‖a * z‖ = ‖b * z‖ := by
  apply sameNorm
  simp only [star_mul, mul_assoc]
  rw [← mul_assoc (star a) a, ← mul_assoc (star b) b, h]

private lemma offset {a b : B} (h : star a * a = star b * b) (z : B) :
    ‖a * z - a‖ = ‖b * z - b‖ := by
  apply sameNorm
  simp only [star_sub, star_mul, sub_mul, mul_sub, mul_assoc]
  rw [← mul_assoc (star a) a, ← mul_assoc (star b) b, h]

private lemma factor [PartialOrder B] [StarOrderedRing B] (a : B) :
    ∃ x y : B, a = x * y ∧ x ∈ closure (Set.range (a * ·)) ∧
      ∀ z : B, a * z = 0 → y * z = 0 := by
  let b := CFC.abs a
  let y := CFC.sqrt b
  have hb : 0 ≤ b := CFC.abs_nonneg _
  have hy : 0 ≤ y := CFC.sqrt_nonneg _
  have hyy : y * y = b := CFC.sqrt_mul_sqrt_self _ hb
  have hab : star a * a = star b * b := by
    rw [hb.star_eq]
    exact (CFC.abs_mul_abs a).symm
  have hc := approx y hy.isSelfAdjoint
  rw [hyy] at hc
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp hc
  choose z hz using hu
  have ht : Tendsto (fun n => b * z n) atTop (𝓝 y) := by
    simpa only [hz] using lim
  have ca : CauchySeq (fun n => a * z n) := by
    rw [Metric.cauchySeq_iff]
    simpa only [dist_eq_norm, ← mul_sub, transfer hab] using
      (Metric.cauchySeq_iff.mp ht.cauchySeq)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ca
  refine ⟨x, y, ?_, mem_closure_iff_seq_limit.mpr ⟨_, fun n => ⟨z n, rfl⟩, hx⟩, ?_⟩
  · have ht' := ht.mul_const y
    rw [hyy] at ht'
    have ha : Tendsto (fun n => a * z n * y) atTop (𝓝 a) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at ht' ⊢
      simpa only [mul_assoc, offset hab] using ht'
    exact tendsto_nhds_unique ha (hx.mul_const y)
  · intro w hw
    have hw' : b * w = 0 := norm_eq_zero.mp (by rw [← transfer hab, hw, norm_zero])
    apply norm_eq_zero.mp
    apply mul_self_eq_zero.mp
    rw [← CStarRing.norm_star_mul_self, star_mul, hy.star_eq, mul_assoc,
      ← mul_assoc y y, hyy, hw', mul_zero, norm_zero]

private lemma iter_right (a u v : B) (n : ℕ) :
    (a * ·)^[n] (u * v) = (a * ·)^[n] u * v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, mul_assoc]

private lemma iter_swap (x y : B) (n : ℕ) :
    (y * x * ·)^[n] (y * x) = y * (x * y * ·)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp only [mul_assoc]

private lemma collapse [PartialOrder B] [StarOrderedRing B] (a : B) (h : Nil a) :
    Chain a 0 := by
  obtain ⟨n, h⟩ := h
  induction n generalizing a with
  | zero =>
    change a = 0 at h
    subst a
    exact .refl _
  | succ n ih =>
    rw [iterate_succ_apply'] at h
    obtain ⟨x, y, he, hx, hy⟩ := factor a
    refine .trans _ (y * x) _ (.rel _ _ ⟨x, y, he, rfl⟩) (ih _ ?_)
    rw [iter_swap, ← he]
    apply hy
    have ct : Continuous ((a * ·)^[n]) := (continuous_const.mul continuous_id).iterate n
    refine (show closure (Set.range (a * ·)) ⊆ {w | a * (a * ·)^[n] w = 0} from
      closure_minimal ?_ (isClosed_eq (continuous_const.mul ct) continuous_const)) hx
    rintro _ ⟨w, rfl⟩
    change a * (a * ·)^[n] (a * w) = 0
    rw [iter_right, ← mul_assoc, h, zero_mul]

open FreeAbelianGroup

private lemma pad_self {A : Type} [NonUnitalCStarAlgebra A] (a : Rep A) :
    pad a.size a = a.mat := by
  apply CStarMatrix.ext
  intro i j
  change (if hi : i.val < a.size then
    if hj : j.val < a.size then a.mat ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0) = a.mat i j
  simp [i.isLt, j.isLt]

private lemma vanishes (A : Type) [NonUnitalCStarAlgebra A] : Subsingleton (NK A) := by
  let N := AddSubgroup.closure {r | Rel (A := A) r}
  have hq : QuotientAddGroup.mk' N = 0 := by
    apply FreeAbelianGroup.lift_ext
    intro a
    change (↑(of a) : FreeAbelianGroup (Rep A) ⧸ N) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    let b : Rep A := ⟨a.size, a.pos, 0, ⟨0, rfl⟩⟩
    have hs : Stable a b := by
      refine ⟨a.size, le_rfl, le_rfl, ?_⟩
      change Chain (pad a.size a) (pad b.size b)
      rw [pad_self, pad_self]
      letI : PartialOrder A := CStarAlgebra.spectralOrder A
      letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
      exact collapse a.mat a.nil
    have h₁ : of a - of b ∈ N := AddSubgroup.subset_closure (Rel.stable a b hs)
    have h₂ : of b ∈ N := AddSubgroup.subset_closure (Rel.zero b rfl)
    simpa using N.add_mem h₁ h₂
  constructor
  intro u v
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective N u
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective N v
  rw [hq]
  rfl

end MO232293

theorem OMA.solution : type_of% @OMA.S_mo_232293_c2.main := by
  refine ⟨MO232293.vanishes, ?_⟩
  rintro ⟨A, inst, h⟩
  obtain ⟨x, y, hxy⟩ := h
  exact hxy ((MO232293.vanishes A).allEq x y)
