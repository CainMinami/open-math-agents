import OMAStatements.S_mo_376529
import Mathlib

-- Credit: @kumagi

/-!
# A compactness criterion using representatives closed under pointwise limits

It suffices to choose representatives of the unparametrized surfaces
which form a closed subset of the product of copies of the compact
ambient manifold, with a common bound at each positive derivative order.
Only values, not derivatives, enter the closure condition.

H1 (proved) extracts one subsequence for the entire tower of ambient jets.
The derivative identities hold on the interior by uniform differentiation.
The use of a slightly enlarged box avoids any issue with boundary points
of the angular fundamental domain.

H2 (open) contains the geometric estimates, geodesic choice and exclusion
of degenerations, including changes in the intersection component count.
No passage from an area bound alone is assumed to be automatic.
-/

namespace OMA.R_mo_376529_R1

open OMA.S_mo_376529 Filter Set
open scoped ContDiff Topology NNReal

def H1 : Prop :=
  ∀ (K : Set (ℝ × ℝ)), IsCompact K → Convex ℝ K →
  ∀ (u : ℕ → ℝ × ℝ → E 3 × ℂ), (∀ j, ContDiff ℝ ∞ (u j)) →
    (∀ k : ℕ, ∃ C : ℝ≥0, ∀ j, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (u j) x‖₊ ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ L : (k : ℕ) → ℝ × ℝ → (ℝ × ℝ) [×k]→L[ℝ] (E 3 × ℂ),
        ∀ k, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (u (φ j))) (L k) atTop K

def H2 : Prop :=
  ∀ n : ℕ, ∃ U : ℕ → Set SmoothMetric, (∀ j, IsOpenDense (U j)) ∧
    ∀ g : SmoothMetric, (∀ j, g ∈ U j) →
      ∃ c : Circle → Sphere, IsSimpleClosedGeodesic g c ∧
      ∃ P : Set (Circle × Circle → Sphere × Circle), IsClosed P ∧
        (∀ f ∈ P, InFamily g c n f) ∧
        (∀ f, InFamily g c n f → ∃ p ∈ P, range p = range f) ∧
        (∀ f ∈ P, ContDiff ℝ ∞ (ambientMap f)) ∧
        (∀ k : ℕ, ∃ C : ℝ≥0, ∀ f ∈ P, ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) (2*Real.pi+1),
          ‖iteratedFDeriv ℝ (k+1) (ambientMap f) x‖₊ ≤ C)

lemma jet_finite (k : ℕ) :
    FiniteDimensional ℝ ((ℝ × ℝ) [×k]→L[ℝ] (E 3 × ℂ)) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (E 3 × ℂ)).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    let := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => ℝ × ℝ)
      (E 3 × ℂ)).symm.toLinearEquiv.finiteDimensional

lemma smooth_jet {u : ℝ × ℝ → E 3 × ℂ} (h : ContDiff ℝ ∞ u) (k : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ k u) :=
  h.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))

lemma compact_images {K : Set (ℝ × ℝ)} [CompactSpace K] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (u : ℕ → BoundedContinuousFunction K V) (B C : ℝ≥0)
    (hb : ∀ j x, ‖u j x‖₊ ≤ B) (hc : ∀ j, LipschitzWith C (u j)) :
    IsCompact (closure (range u)) := by
  let := FiniteDimensional.proper_real V
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (B : ℝ))
    (isCompact_closedBall ..) _ ?_ (LipschitzWith.uniformEquicontinuous _ C ?_).equicontinuous
  · rintro _ x ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hb j x
  · rintro ⟨_, j, rfl⟩
    exact hc j

lemma diagonal {W : ℕ → Type} [∀ k, MetricSpace (W k)] (J : ℕ → (k : ℕ) → W k)
    (S : (k : ℕ) → Set (W k)) (hs : ∀ k, IsCompact (S k))
    (hm : ∀ j k, J j k ∈ S k) :
    ∃ l : (k : ℕ) → W k, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, Tendsto (fun i => J (φ i) k) atTop (𝓝 (l k)) := by
  obtain ⟨l, _, φ, hφ, hl⟩ := (isCompact_pi_infinite hs).tendsto_subseq (x := J) hm
  exact ⟨l, φ, hφ, tendsto_pi_nhds.mp hl⟩

set_option maxHeartbeats 800000 in
theorem extract_jets : H1 := by
  intro K hk hconv u hu hb
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  choose M hM using hb
  let V := fun k : ℕ => (ℝ × ℝ) [×k]→L[ℝ] (E 3 × ℂ)
  let J : ℕ → (k : ℕ) → BoundedContinuousFunction K (V k) :=
    fun j k => BoundedContinuousFunction.mkOfCompact
      ⟨fun x => iteratedFDeriv ℝ k (u j) x.val,
        (smooth_jet (hu j) k).continuous.comp continuous_subtype_val⟩
  let S := fun k => closure (range (fun j => J j k))
  have hS (k : ℕ) : IsCompact (S k) := by
    let : FiniteDimensional ℝ (V k) := jet_finite k
    refine compact_images (fun j => J j k) (M k) (M (k+1))
      (fun j x => hM k j x x.property) ?_
    intro j
    have lip : LipschitzOnWith (M (k+1)) (iteratedFDeriv ℝ k (u j)) K := by
      refine hconv.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x _ => smooth_jet (hu j) k x) ?_
      intro x hx
      change ‖fderiv ℝ (iteratedFDeriv ℝ k (u j)) x‖ ≤ (M (k+1) : ℝ)
      rw [norm_fderiv_iteratedFDeriv]
      exact hM (k+1) j x hx
    exact fun x y => lip x.property y.property
  obtain ⟨l, φ, hφ, hl⟩ := diagonal (W := fun k => BoundedContinuousFunction K (V k))
    J S hS (fun j k => subset_closure (mem_range_self (f := fun i => J i k) j))
  classical
  let L := fun k (x : ℝ × ℝ) => if hx : x ∈ K then l k ⟨x, hx⟩ else (0 : V k)
  refine ⟨φ, hφ, L, fun k => ?_⟩
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hl k)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε he] with j hj x hx
  dsimp only [L]
  rw [dif_pos hx]
  exact hj ⟨x, hx⟩

lemma iso_limit {A B : Type} [PseudoMetricSpace A] [PseudoMetricSpace B] {O : Set (ℝ × ℝ)}
    {f : ℕ → ℝ × ℝ → A} {g : ℝ × ℝ → A} {e : A → B}
    (he : Isometry e) (hl : TendstoUniformlyOn f g atTop O) :
    TendstoUniformlyOn (fun i => e ∘ f i) (e ∘ g) atTop O := by
  rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
  simpa only [Function.comp_apply, he.dist_eq] using hl

lemma identify {u : ℕ → ℝ × ℝ → E 3 × ℂ} {h : ℝ × ℝ → E 3 × ℂ}
    {L : (k : ℕ) → ℝ × ℝ → (ℝ × ℝ) [×k]→L[ℝ] (E 3 × ℂ)}
    {O : Set (ℝ × ℝ)} (ho : IsOpen O) (hu : ∀ j, ContDiff ℝ ∞ (u j))
    (hl : ∀ k, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (u j)) (L k) atTop O)
    (h0 : EqOn (L 0) (iteratedFDeriv ℝ 0 h) O) :
    ∀ k, EqOn (L k) (iteratedFDeriv ℝ k h) O := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => ℝ × ℝ) (E 3 × ℂ)
    have hd : TendstoUniformlyOn
        (fun j => fderiv ℝ (iteratedFDeriv ℝ k (u j))) (e ∘ L (k+1)) atTop O := by
      exact iso_limit (e := ⇑e) e.isometry (hl (k+1))
    intro x hx
    have der := hasFDerivAt_of_tendstoUniformlyOn ho hd
      (fun j y _ => (smooth_jet (hu j) k y).hasFDerivAt)
      (fun y hy => ((hl k).congr_right ih).tendsto_at hy) hx
    exact e.injective der.fderiv.symm

lemma realize {P : Set (Circle × Circle → Sphere × Circle)} (hp : IsClosed P)
    {K : Set (ℝ × ℝ)} {f : ℕ → Circle × Circle → Sphere × Circle} (hf : ∀ j, f j ∈ P)
    {l : ℝ × ℝ → (ℝ × ℝ) [×0]→L[ℝ] (E 3 × ℂ)}
    (hl : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ 0 (ambientMap (f j))) l atTop K) :
    ∃ h ∈ P, EqOn l (iteratedFDeriv ℝ 0 (ambientMap h)) K := by
  let R := fun (p : Circle × Circle → Sphere × Circle) (x : K) =>
    iteratedFDeriv ℝ 0 (ambientMap p) x.val
  have hr : Continuous R := by
    refine continuous_pi fun x => ?_
    have he := continuous_apply (A := fun _ : Circle × Circle => Sphere × Circle)
      (fromAngles x.val)
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (E 3 × ℂ)).symm.continuous.comp
      ((continuous_subtype_val.comp he.fst).prodMk (continuous_subtype_val.comp he.snd))
  have ht : Tendsto (fun j => R (f j)) atTop (𝓝 (fun x : K => l x.val)) :=
    tendsto_pi_nhds.mpr fun x => hl.tendsto_at x.property
  obtain ⟨h, hh, e⟩ := (hp.isCompact.image hr).isClosed.mem_of_tendsto ht
    (Eventually.of_forall (fun j => mem_image_of_mem R (hf j)))
  exact ⟨h, hh, fun x hx => (congrFun e ⟨x, hx⟩).symm⟩

lemma order_zero (f : Circle × Circle → Sphere × Circle) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ 0 (ambientMap f) x‖₊ ≤ 1 := by
  change ‖iteratedFDeriv ℝ 0 (ambientMap f) x‖ ≤ (1 : ℝ)
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map]
  have h := (f (fromAngles x)).1.property
  change (f (fromAngles x)).1.val ∈ Metric.sphere (0 : E 3) 1 at h
  rw [Metric.mem_sphere, dist_zero_right] at h
  simp [ambientMap, Prod.norm_def, h]
  exact (Circle.norm_coe _).le

lemma angular_interior :
    Icc (0 : ℝ) (2*Real.pi) ×ˢ Icc (0 : ℝ) (2*Real.pi) ⊆
      Metric.ball (0 : ℝ × ℝ) (2*Real.pi+1) := by
  rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩, hy,hy'⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy] using
    (show x < 2*Real.pi + 1 ∧ y < 2*Real.pi + 1 from ⟨by linarith, by linarith⟩)

theorem compact_representatives (ha : H1)
    (P : Set (Circle × Circle → Sphere × Circle)) (hp : IsClosed P)
    (hs : ∀ f ∈ P, ContDiff ℝ ∞ (ambientMap f))
    (hb : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ f ∈ P, ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) (2*Real.pi+1),
      ‖iteratedFDeriv ℝ (k+1) (ambientMap f) x‖₊ ≤ C)
    (f : ℕ → Circle × Circle → Sphere × Circle) (hf : ∀ j, f j ∈ P) :
    ∃ (φ : ℕ → ℕ) (h : Circle × Circle → Sphere × Circle),
      StrictMono φ ∧ h ∈ P ∧ ToriConverge (f ∘ φ) h := by
  let K := Metric.closedBall (0 : ℝ × ℝ) (2*Real.pi+1)
  let O := Metric.ball (0 : ℝ × ℝ) (2*Real.pi+1)
  have sub : O ⊆ K := Metric.ball_subset_closedBall
  let u := fun j => ambientMap (f j)
  have hu : ∀ j, ContDiff ℝ ∞ (u j) := fun j => hs _ (hf j)
  have bound : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ j, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (u j) x‖₊ ≤ C := by
    rintro (_|k)
    · exact ⟨1, fun j x _ => order_zero (f j) x⟩
    · obtain ⟨C, hc⟩ := hb k
      exact ⟨C, fun j => hc _ (hf j)⟩
  obtain ⟨φ, hφ, L, hL⟩ := ha K (isCompact_closedBall ..) (convex_closedBall ..) u hu bound
  obtain ⟨h, hh, e⟩ := realize hp (K := K) (f := f ∘ φ) (fun j => hf (φ j)) (hL 0)
  have eid := identify (u := u ∘ φ) (h := ambientMap h) (O := O) (L := L)
    Metric.isOpen_ball (fun j => hu (φ j)) (fun k => (hL k).mono sub) (e.mono sub)
  exact ⟨φ, h, hφ, hh, fun k =>
    (((hL k).mono sub).congr_right (eid k)).mono angular_interior⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_376529.main := by
  intro ha hg n
  obtain ⟨U, hu, h⟩ := hg n
  refine ⟨U, hu, fun g hmem => ?_⟩
  obtain ⟨c, hc, P, hp, hin, cov, hs, hb⟩ := h g hmem
  refine ⟨c, hc, fun f hf => ?_⟩
  choose p hp' ep using fun j => cov _ (hf j)
  obtain ⟨φ, t, hφ, ht, conv⟩ := compact_representatives ha P hp hs hb p hp'
  exact ⟨φ, t, p ∘ φ, hφ, hin _ ht, fun j => ⟨hin _ (hp' (φ j)), ep (φ j)⟩, conv⟩

end OMA.R_mo_376529_R1

