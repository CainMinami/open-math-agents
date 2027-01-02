import OMAReductions.R_mo_515087_R1
import Mathlib

/-!
# Algebraicity at a singular limit of roots-of-unity product equations

Assume that a transcendental limit is attained on the circle. Reflection
makes the rational function real there. Factoring the sample product gives
a growth factor and a product of oscillating terms. Simultaneous recurrence
turns the uniform bound on the number of solutions into an upper bound
for these oscillations at a single point.

At the proposed limit the growth factor must be one. An inversion of the
fiber would force the wrong sign or size for some oscillation. Without
an inversion the two endpoint polynomials are constant multiples of
squares. Their square roots distinguish two signs on the fiber. We use
logarithms after field automorphisms to produce balanced phase shifts.
Parity of finite sets of roots then gives one such shift violating the
upper bound.
-/

/- ## Automorphisms, generic fibers, simultaneous recurrence and the exact sample product -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open Cardinal
open scoped Cardinal

abbrev K := algebraicClosure ℚ ℂ

def Gen (z : ℂ) := z ∉ K

abbrev Aut := ℂ ≃ₐ[K] ℂ

theorem move {x y : ℂ} (hx : Gen x) (hy : Gen y) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ x = y := by
  classical
  have step (z : ℂ) (hz : Gen z) :
      ∃ s : Set ℂ, z ∈ s ∧ IsTranscendenceBasis K ((↑) : s → ℂ) := by
    have h : AlgebraicIndependent K ((↑) : ({z} : Set ℂ) → ℂ) :=
      by
        rw [algebraicIndependent_singleton_iff ⟨z, rfl⟩]
        exact Transcendental.algebraicClosure (show Transcendental ℚ z from fun h => hz (mem_algebraicClosure_iff.mpr h))
    obtain ⟨s, hs, ht⟩ := exists_isTranscendenceBasis_superset h
    exact ⟨s, hs rfl, ht⟩
  obtain ⟨s, hs, h⟩ := step x hx
  obtain ⟨t, ht, k⟩ := step y hy
  have hc : #K ≤ ℵ₀ := by
    have hcard := @Algebra.IsAlgebraic.cardinalMk_le_max ℚ _ _ ↥K _ _ _ _
      (algebraicClosure.isAlgebraic ℚ ℂ)
    simpa using hcard
  have hu : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  obtain ⟨e⟩ := Cardinal.eq.mp
    ((IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h hc hu).symm.trans
       (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ k hc hu))
  let a : s := ⟨x, hs⟩
  let b : t := ⟨y, ht⟩
  let f := e.trans (Equiv.swap (e a) b)
  have hf : f a = b := by simp [f]
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ h
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ k
  let r : MvPolynomial s K ≃ₐ[K] MvPolynomial t K :=
    AlgEquiv.ofAlgHom (MvPolynomial.rename f) (MvPolynomial.rename f.symm)
      (by ext; simp) (by ext; simp)
  let A := h.1.aevalEquiv.symm.trans (r.trans k.1.aevalEquiv)
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ A.toRingEquiv
  have hs' (z : Algebra.adjoin K (Set.range ((↑) : s → ℂ))) :
      σ z = (A z : ℂ) := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ _ z
  refine ⟨{ σ with commutes' := ?_ }, ?_⟩
  · intro c
    exact (hs' (algebraMap K _ c)).trans (congrArg Subtype.val (A.commutes c))
  · have h1 := hs' (h.1.aevalEquiv (MvPolynomial.X a))
    simp [A, r, hf] at h1
    exact h1

theorem fixedK {z : ℂ} (h : z ∈ K) (σ : Aut) : σ z = z := σ.commutes ⟨z,h⟩

theorem Gen.ne {z : ℂ} (hz : Gen z) : z ≠ 0 := fun h => hz (h ▸ K.zero_mem)

theorem Gen.add {z : ℂ} (hz : Gen z) {c : ℂ} (hc : c ∈ K) : Gen (z+c) := by
  intro h
  exact hz (by simpa using K.sub_mem h hc)

theorem Gen.inv {z : ℂ} (hz : Gen z) : Gen z⁻¹ := by
  intro h
  exact hz (by simpa using K.inv_mem h)

theorem Gen.aut {z : ℂ} (hz : Gen z) (σ : Aut) : Gen (σ z) := by
  intro h
  exact hz ((σ.injective (fixedK h σ).symm) ▸ h)

def RatP (p : ℂ[X]) := ∀ σ : Aut, p.map σ.toRingEquiv.toRingHom = p

theorem RatP.eval_map {p : ℂ[X]} (hp : RatP p) (σ : Aut) (z : ℂ) :
    σ (p.eval z) = p.eval (σ z) := by
  simpa only [hp σ] using!
    (Polynomial.eval_map_apply (f := σ.toRingEquiv.toRingHom) (x := z) (p := p)).symm

theorem RatP.vanish {p : ℂ[X]} (hp : RatP p) {z : ℂ} (hz : Gen z)
    (he : p.eval z = 0) : p = 0 := by
  apply p.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective (show Function.Injective (fun n : ℕ => z + n) from ?_)).mono ?_
  · intro i j hij
    exact_mod_cast add_left_cancel hij
  rintro _ ⟨i,rfl⟩
  obtain ⟨σ,hσ⟩ := move hz (hz.add (K.natCast_mem i))
  change p.eval (z+i) = 0
  rw [← hσ, ← hp.eval_map, he, map_zero]

theorem RatP.of_coeff {p : ℂ[X]} (h : ∀ i, IsAlgebraic ℚ (p.coeff i)) : RatP p := by
  intro σ
  ext i
  rw [coeff_map]
  exact fixedK (mem_algebraicClosure_iff.mpr (h i)) σ

theorem RatP.coeff {p : ℂ[X]} (h : RatP p) (i : ℕ) : p.coeff i ∈ K := by
  by_contra hn
  have hg : Gen (p.coeff i) := hn
  obtain ⟨σ,hσ⟩ := move hg (hg.add K.one_mem)
  have hh := congrArg (fun r : ℂ[X] => r.coeff i) (h σ)
  simp only [coeff_map] at hh
  change σ (p.coeff i) = _ at hh
  exact one_ne_zero (add_left_cancel (hσ.symm.trans (hh.trans (add_zero _).symm)))

theorem rat_iff {p : ℂ[X]} : RatP p ↔ ∀ i, p.coeff i ∈ K :=
  ⟨RatP.coeff, fun h => RatP.of_coeff fun i => mem_algebraicClosure_iff.mp (h i)⟩

structure MapData where
  p : ℂ[X]
  q : ℂ[X]
  hp : RatP p
  hq : RatP q
  hcop : IsCoprime p q
  hnc : ∀ c, p ≠ C c * q
  hden : ∀ z : ℂ, ‖z‖ = 1 → q.eval z ≠ 0

theorem normalize {p q : ℂ[X]} (hp : RatP p) (hq : RatP q)
    (hnc : ∀ c, p ≠ C c * q) (hd : ∀ z : ℂ, ‖z‖ = 1 → q.eval z ≠ 0) :
    ∃ D : MapData, ∀ z : ℂ, ‖z‖ = 1 → p.eval z / q.eval z = D.p.eval z / D.q.eval z := by
  classical
  have hq0 : q ≠ 0 := fun h => hd 1 (norm_one) (by rw [h, eval_zero])
  let _ := EuclideanDomain.gcdMonoid ℂ[X]
  let g := EuclideanDomain.gcd p q
  have hg : RatP g := by
    intro σ
    unfold g
    rw [← gcd_map,hp σ,hq σ]
  have g0 : g ≠ 0 := gcd_ne_zero_of_right hq0
  have he : g * (p/g) = p := EuclideanDomain.mul_div_cancel' g0 (gcd_dvd_left p q)
  have hf : g * (q/g) = q := EuclideanDomain.mul_div_cancel' g0 (gcd_dvd_right p q)
  have hn (z : ℂ) (hz : ‖z‖ = 1) : g.eval z ≠ 0 ∧ (q/g).eval z ≠ 0 := by
    rw [← mul_ne_zero_iff, ← eval_mul,hf]
    exact hd z hz
  refine ⟨⟨p/g,q/g,?_,?_,isCoprime_div_gcd_div_gcd hq0,?_,fun z hz => (hn z hz).2⟩,?_⟩
  · intro σ
    rw [Polynomial.map_div, hp σ, hg σ]
  · intro σ
    rw [Polynomial.map_div, hq σ, hg σ]
  · intro c h
    apply hnc c
    exact he.symm.trans (by rw [h,mul_left_comm,hf])
  · intro z hz
    have eq1 := congrArg (eval z) he
    have eq2 := congrArg (eval z) hf
    rw [eval_mul] at eq1 eq2
    exact (congrArg₂ (· / ·) eq1 eq2).symm.trans (mul_div_mul_left _ _ (hn z hz).1)

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData
variable (D : MapData)

def A (t : ℂ) := D.p + C t * D.q
def val (z : ℂ) := - (D.p.eval z / D.q.eval z)
def d := max D.p.natDegree D.q.natDegree
def lead (t : ℂ) := D.p.coeff D.d + t * D.q.coeff D.d

theorem q0 : D.q ≠ 0 := fun h => D.hden 1 (norm_one) (by simp [h])

theorem A0 (t : ℂ) : D.A t ≠ 0 := by
  intro h
  exact D.hnc (-t) (by rw [map_neg, neg_mul]; exact eq_neg_of_add_eq_zero_left h)

theorem evalA (t z : ℂ) : (D.A t).eval z = D.p.eval z + t * D.q.eval z := by
  simp [A]

theorem clear {t z : ℂ} (hz : (D.A t).eval z = 0) : D.q.eval z ≠ 0 := by
  intro hk
  rw [evalA,hk,mul_zero,add_zero] at hz
  obtain ⟨a,b,h⟩ := D.hcop
  have hh := congrArg (eval z) h
  simp [hz,hk] at hh

theorem root_iff {t z : ℂ} : (D.A t).eval z = 0 ↔ D.q.eval z ≠ 0 ∧ D.val z = t := by
  by_cases h : D.q.eval z = 0
  · exact iff_of_false (fun e => D.clear e h) (fun e => e.1 h)
  rw [evalA, val, ← neg_div, div_eq_iff h, and_iff_right h]
  constructor <;> intro e <;> linear_combination -e

theorem val_aut (σ : Aut) (z : ℂ) : D.val (σ z) = σ (D.val z) := by
  rw [val,val,map_neg,map_div₀,D.hp.eval_map,D.hq.eval_map]

theorem generic {t z : ℂ} (ht : Gen t) (hz : (D.A t).eval z = 0) : Gen z := by
  intro h
  obtain ⟨σ,hσ⟩ := move ht (ht.add K.one_mem)
  have he := (D.root_iff.mp hz).2
  have hc := D.val_aut σ z
  rw [fixedK h, he, hσ] at hc
  exact one_ne_zero (add_left_cancel (hc.symm.trans (add_zero _).symm))

theorem move_root {t z w : ℂ} (ht : Gen t)
    (hz : (D.A t).eval z = 0) (hw : (D.A t).eval w = 0) :
    ∃ σ : Aut, σ t = t ∧ σ z = w := by
  obtain ⟨σ,hσ⟩ := move (D.generic ht hz) (D.generic ht hw)
  have he := D.val_aut σ z
  rw [hσ,(D.root_iff.mp hw).2,(D.root_iff.mp hz).2] at he
  exact ⟨σ,he.symm,hσ⟩

theorem root_aut {t z : ℂ} (σ : Aut) (hz : (D.A t).eval z = 0) :
    (D.A (σ t)).eval (σ z) = 0 := by
  rw [evalA, ← D.hp.eval_map, ← D.hq.eval_map, ← map_mul, ← map_add, ← evalA, hz,map_zero]

theorem natBound (t : ℂ) : (D.A t).natDegree ≤ D.d :=
  natDegree_add_le_of_degree_le (le_max_left ..)
    ((natDegree_C_mul_le _ _).trans (le_max_right ..))

theorem deg_eq {t : ℂ} (ht : D.lead t ≠ 0) :
    (D.A t).natDegree = D.d ∧ (D.A t).leadingCoeff = D.lead t := by
  have he : (D.A t).coeff D.d = D.lead t := by simp [A,lead]
  have hh := (D.natBound t).antisymm (le_natDegree_of_ne_zero (he.symm ▸ ht))
  exact ⟨hh, by rw [leadingCoeff,hh,he]⟩

theorem lead_ne {t : ℂ} (h : Gen t) : D.lead t ≠ 0 := by
  intro e
  unfold lead at e
  by_cases hq : D.q.coeff D.d = 0
  · rw [hq,mul_zero,add_zero] at e
    rcases max_choice D.p.natDegree D.q.natDegree with h1|h2
    · change D.d = _ at h1
      rw [h1] at e
      have hp := (leadingCoeff_eq_zero.mp e)
      exact D.hnc 0 (by simp [hp])
    · change D.d = _ at h2
      rw [h2] at hq
      exact D.q0 (leadingCoeff_eq_zero.mp hq)
  apply h
  have ht : t = -(D.p.coeff D.d) / D.q.coeff D.d :=
    (eq_div_iff hq).mpr (by linear_combination e)
  rw [ht]
  exact K.div_mem (K.neg_mem (D.hp.coeff _)) (D.hq.coeff _)

theorem wronskian :
    derivative D.p * D.q - D.p * derivative D.q ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have hw : D.q ∣ derivative D.q :=
    D.hcop.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
  have hq : derivative D.q = 0 := by
    by_contra hh
    exact (natDegree_derivative_lt (derivative_ne_zero.mp hh)).not_ge
      (natDegree_le_of_dvd hw hh)
  rw [hq,mul_zero] at he
  have hp := (mul_eq_zero.mp he).resolve_right D.q0
  have hc := eq_C_of_derivative_eq_zero hq
  have h0 : D.q.coeff 0 ≠ 0 := fun h0 => D.q0 (hc.trans (by simp [h0]))
  apply D.hnc (D.p.coeff 0 / D.q.coeff 0)
  exact (eq_C_of_derivative_eq_zero hp).trans (by
    conv_rhs => rhs; rw [hc]
    rw [← map_mul, div_mul_cancel₀ _ h0])

theorem simple {t : ℂ} (ht : Gen t) : (D.A t).roots.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.mpr ?_
  intro z
  rw [count_roots]
  by_contra! h
  obtain ⟨hr,he⟩ := (one_lt_rootMultiplicity_iff_isRoot (D.A0 t)).mp h
  apply D.wronskian
  refine RatP.vanish ?_ (D.generic ht hr) ?_
  · intro σ
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,← derivative_map,
        D.hp σ,D.hq σ]
  change (D.A t).eval z = 0 at hr
  change (derivative (D.A t)).eval z = 0 at he
  rw [evalA] at hr
  simp only [A,map_add,derivative_C_mul,eval_add,eval_mul,eval_C] at he
  rw [eval_sub,eval_mul,eval_mul]
  linear_combination D.q.eval z * he - (derivative D.q).eval z * hr

end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open Set
variable {ι : Type} [Fintype ι]

def charAt (m : ι → ℤ) : C(ι → Circle, ℂ) where
  toFun g := ∏ i, ((g i : ℂ) ^ m i)
  continuous_toFun := continuous_finsetProd _ fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).zpow₀ _ (fun _ => Or.inl (Circle.coe_ne_zero _))

theorem charAt_mul (m : ι → ℤ) (g h : ι → Circle) :
    charAt m (g*h) = charAt m g * charAt m h := by
  simp [charAt, mul_zpow, Finset.prod_mul_distrib]

theorem charAt_span :
    (Submodule.span ℂ (range (charAt (ι := ι)))).topologicalClosure = ⊤ := by
  classical
  let S : StarSubalgebra ℂ C(ι → Circle, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (range charAt)
      star_mem' := by
        change Algebra.adjoin ℂ (range charAt) ≤ star (Algebra.adjoin ℂ (range charAt))
        apply Algebra.adjoin_le
        rintro _ ⟨n,rfl⟩
        refine Algebra.subset_adjoin ⟨-n, ?_⟩
        ext1 x
        rw [ContinuousMap.star_apply, ← starRingEnd_apply]
        simp only [charAt, ContinuousMap.coe_mk, Pi.neg_apply, map_prod, map_zpow₀,
          ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg] }
  have hs : S.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    have hc (z : ι → Circle) : charAt (Pi.single i 1) z = z i := by
      change (∏ j, (z j : ℂ) ^ ((Pi.single i 1 : ι → ℤ) j)) = _
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    refine ⟨_, ⟨charAt (Pi.single i 1), Algebra.subset_adjoin ⟨_,rfl⟩,rfl⟩, ?_⟩
    change charAt _ x ≠ charAt _ y
    rw [hc,hc]
    exact mt Subtype.ext hi
  have he : S.toSubalgebra.toSubmodule = Submodule.span ℂ (range charAt) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_) Submodule.subset_span
    · ext1 z
      simp [charAt]
    · rintro _ _ _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
      refine ⟨m+n, ?_⟩
      ext1 z
      simp [charAt, zpow_add₀ (Circle.coe_ne_zero _), Finset.prod_mul_distrib]
  rw [← he]
  exact congrArg (fun A => (StarSubalgebra.toSubalgebra A).toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hs)

theorem phaseCluster (g y : ι → Circle)
    (h : ∀ m : ι → ℤ, charAt m g = 1 → charAt m y = 1) :
    MapClusterPt y atTop (fun n : ℕ => g ^ n) := by
  classical
  rw [mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers]
  let H := (Subgroup.zpowers g).topologicalClosure
  change y ∈ H
  by_contra hn
  have hc : IsCompact (H : Set (ι → Circle)) :=
    (Subgroup.isClosed_topologicalClosure _).isCompact
  have hd : Disjoint (H : Set (ι → Circle)) ((y * ·) '' (H : Set (ι → Circle))) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h1 ⟨z,hz,rfl⟩
    exact hn (by simpa using H.div_mem h1 hz)
  obtain ⟨F,h0,h1,-⟩ := exists_continuous_zero_one_of_isClosed hc.isClosed
    (hc.image (continuous_const.mul continuous_id)).isClosed hd
  let G : C(ι → Circle,ℂ) := ⟨fun z => F z, by fun_prop⟩
  have hdense : G ∈ closure ((Submodule.span ℂ (range (charAt (ι := ι)))) : Set C(ι → Circle,ℂ)) := by
    change G ∈ (Submodule.span ℂ (range (charAt (ι := ι)))).topologicalClosure
    rw [charAt_span]
    exact Submodule.mem_top
  obtain ⟨f,hf,hfg⟩ := Metric.mem_closure_iff.mp hdense (1/4) (by norm_num)
  have step : ∃ u : C(ι → Circle,ℂ), ∀ z, f (y*z) - f z = u (g*z) - u z := by
    change f ∈ Submodule.span ℂ (range (charAt (ι := ι))) at hf
    clear hfg
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨m,rfl⟩ := hf
      by_cases hh : charAt m g = 1
      · exact ⟨0,fun z => by simp [charAt_mul,h m hh]⟩
      refine ⟨((charAt m y - 1) / (charAt m g - 1)) • charAt m, fun z => ?_⟩
      simp only [ContinuousMap.smul_apply, smul_eq_mul, charAt_mul]
      field_simp [sub_ne_zero.mpr hh]
    | zero => exact ⟨0,fun z => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      exact ⟨u+v,fun z => by simp only [ContinuousMap.add_apply]; linear_combination hu z + hv z⟩
    | smul c a _ ha =>
      obtain ⟨u,hu⟩ := ha
      exact ⟨c • u,fun z => by simp only [ContinuousMap.smul_apply, ← smul_sub,hu]⟩
  obtain ⟨u,hu⟩ := step
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨1,H.one_mem⟩
    (show ContinuousOn (fun v => (u v).re) _ from (Complex.continuous_re.comp u.continuous).continuousOn)
  have hg : g ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hi : (u (g*z)).re ≤ (u z).re := hm (H.mul_mem hg hz)
  have he (v : ι → Circle) : |F v - (f v).re| < 1/4 := by
    rw [dist_eq_norm] at hfg
    exact lt_of_le_of_lt (Complex.abs_re_le_norm ((G-f) v)) ((ContinuousMap.norm_coe_le_norm _ _).trans_lt hfg)
  have he0 := he z
  have he1 := he (y*z)
  rw [show F z = 0 from h0 hz] at he0
  rw [show F (y*z) = 1 from h1 (mem_image_of_mem _ hz)] at he1
  have hr := congrArg Complex.re (hu z)
  simp only [Complex.sub_re] at hr
  linarith [abs_lt.mp he0, abs_lt.mp he1]

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

theorem conjK {z : ℂ} (h : z ∈ K) : conj z ∈ K :=
  (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr h

def sharp (d : ℕ) (p : ℂ[X]) := (p.map (conj : ℂ →+* ℂ)).reflect d

theorem RatP.sharp {p : ℂ[X]} (hp : RatP p) (d : ℕ) : RatP (Grid.sharp d p) := by
  apply rat_iff.mpr
  intro i
  rw [Grid.sharp, coeff_reflect,coeff_map]
  exact conjK (hp.coeff _)

theorem eval_sharp {p : ℂ[X]} {d : ℕ} (h : p.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    (sharp d p).eval z = conj (p.eval (conj z⁻¹)) * z^d := by
  let _ := invertibleOfNonzero (inv_ne_zero hz)
  have e := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d (p.map (conj : ℂ →+* ℂ))
    ((natDegree_map_le).trans h)
  rw [invOf_eq_inv,inv_inv] at e
  change (sharp d p).eval z * z⁻¹ ^ d = (p.map (conj : ℂ →+* ℂ)).eval z⁻¹ at e
  have hh : (p.map (conj : ℂ →+* ℂ)).eval z⁻¹ = conj (p.eval (conj z⁻¹)) := by
    simpa using eval_map_apply (p := p) (conj : ℂ →+* ℂ) (conj z⁻¹)
  rw [hh,inv_pow] at e
  exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero d hz)).mp e

theorem unit_conj {z : ℂ} (h : ‖z‖ = 1) : conj z⁻¹ = z := by
  have he : conj z = z⁻¹ := (Circle.coe_inv_eq_conj ⟨z,mem_sphere_zero_iff_norm.mpr h⟩).symm
  rw [map_inv₀,he,inv_inv]

namespace MapData
variable (D : MapData)

def RealOn : Prop := ∀ z : ℂ, z ≠ 0 →
  D.p.eval z * conj (D.q.eval (conj z⁻¹)) =
    D.q.eval z * conj (D.p.eval (conj z⁻¹))

theorem realOn {a : ℝ} (ha : Gen (a : ℂ)) {z : ℂ} (hz : ‖z‖ = 1)
    (hv : D.val z = a) : D.RealOn := by
  have hr := D.root_iff.mpr ⟨D.hden _ hz,hv⟩
  have hg := D.generic ha hr
  have hh : RatP (D.p * sharp D.d D.q - D.q * sharp D.d D.p) := by
    intro σ
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      D.hp σ, D.hq σ, D.hp.sharp _ σ, D.hq.sharp _ σ]
  have he : D.p * sharp D.d D.q - D.q * sharp D.d D.p = 0 := by
    apply hh.vanish hg
    rw [eval_sub,eval_mul,eval_mul,eval_sharp (show D.q.natDegree ≤ D.d from le_max_right ..) hg.ne,
        eval_sharp (show D.p.natDegree ≤ D.d from le_max_left ..) hg.ne, unit_conj hz]
    rw [evalA] at hr
    have hr' := congrArg (starRingEnd ℂ) hr
    simp only [map_add,map_zero,map_mul,Complex.conj_ofReal] at hr'
    linear_combination conj (D.q.eval z) * z^D.d * hr - D.q.eval z * z^D.d * hr'
  intro w hw
  have eq := congrArg (eval w) he
  rw [eval_sub,eval_mul,eval_mul,eval_sharp (show D.q.natDegree ≤ D.d from le_max_right ..) hw,
    eval_sharp (show D.p.natDegree ≤ D.d from le_max_left ..) hw, eval_zero, ← mul_assoc, ← mul_assoc] at eq
  exact mul_right_cancel₀ (pow_ne_zero _ hw) (sub_eq_zero.mp eq)

theorem real_val (h : D.RealOn) {z : ℂ} (hz : ‖z‖ = 1) :
    ((D.val z).re : ℂ) = D.val z := by
  have h0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have he := h z h0
  rw [unit_conj hz] at he
  have hv : conj (D.val z) = D.val z := by
    rw [val,map_neg,map_div₀,neg_inj,div_eq_div_iff ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (D.hden _ hz)) (D.hden _ hz)]
    exact (mul_comm _ _).trans he.symm
  exact Complex.conj_eq_iff_re.mp hv

theorem pair (h : D.RealOn) {a : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hr : (D.A a).eval z = 0) : (D.A a).eval (conj z⁻¹) = 0 := by
  have hd := D.clear hr
  rw [evalA] at hr ⊢
  apply (starRingEnd ℂ).injective
  rw [map_add,map_mul,Complex.conj_ofReal,map_zero]
  apply mul_left_cancel₀ hd
  linear_combination conj (D.q.eval (conj z⁻¹)) * hr - h z hz

end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open Finset

def outer (z : ℂ) := if 1 < ‖z‖ then z else 1
def inner (z : ℂ) := if 1 < ‖z‖ then z⁻¹ else z
def parity (z : ℂ) : ℂ := if 1 < ‖z‖ then 1 else -1

theorem norm_outer (z : ℂ) : ‖outer z‖ = max 1 ‖z‖ := by
  unfold outer
  split
  · exact (max_eq_right (le_of_lt ‹_›)).symm
  · rw [norm_one,max_eq_left (not_lt.mp ‹_›)]

theorem outer_ne (z : ℂ) : outer z ≠ 0 := by
  rw [← norm_ne_zero_iff,norm_outer]
  exact (zero_lt_one.trans_le (le_max_left ..)).ne'

theorem norm_inner (z : ℂ) : ‖inner z‖ ≤ 1 := by
  unfold inner
  split
  · rw [norm_inv]
    exact (inv_lt_one_of_one_lt₀ ‹_›).le
  · exact not_lt.mp ‹_›

theorem inner_lt {z : ℂ} (hz : ‖z‖ ≠ 1) : ‖inner z‖ < 1 := by
  rcases hz.lt_or_gt with h|h
  · simpa [inner,not_lt.mpr h.le] using h
  · simpa [inner,h] using inv_lt_one_of_one_lt₀ h

theorem norm_parity (z : ℂ) : ‖parity z‖ = 1 := by
  unfold parity
  split <;> simp

theorem split_power (z : ℂ) (n : ℕ) :
    (-1 : ℂ)^n * (z^n - 1) =
    parity z * (-outer z)^n * (1 - inner z ^ n) := by
  by_cases h : 1 < ‖z‖
  · have hz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
    simp only [parity, outer, inner,if_pos h,inv_pow,one_mul,neg_eq_neg_one_mul z,mul_pow]
    field_simp
  · simp only [parity,outer,inner,if_neg h]
    ring

theorem primitive_prod {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (z : ℂ) :
    (∏ k : Fin n, (ζ ^ k.val - z)) =
      parity z * (-outer z)^n * (1 - inner z ^ n) := by
  have h := congrArg (eval z) (X_pow_sub_C_eq_prod hζ hn (one_pow n))
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,mul_one] at h
  rw [← split_power,h,← Fin.prod_univ_eq_prod_range]
  rw [show (-1 : ℂ)^n = ∏ _ : Fin n, (-1:ℂ) by simp, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by simp

variable {ι : Type} [Fintype ι]
def lambda (c : ℂ) (r : ι → ℂ) := c * ∏ i, -outer (r i)
def eps (r : ι → ℂ) := ∏ i, parity (r i)
def tailProd (r : ι → ℂ) (n : ℕ) := ∏ i, (1 - inner (r i) ^ n)

theorem eval_roots (p : ℂ[X]) (z : ℂ) :
    p.eval z = p.leadingCoeff * ∏ i : p.roots, (z - (i : ℂ)) := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots]
  exact congrArg (p.leadingCoeff * ·) (congrArg Multiset.prod
    (p.roots.map_univ (fun x => z - x))).symm

theorem factor_store {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (p : ℂ[X]) (c : ℂ) (r : ι → ℂ)
    (he : ∀ z, p.eval z = c * ∏ i, (z - r i)) :
    (∏ k : Fin n, p.eval (ζ ^ k.val)) = eps r * lambda c r ^ n * tailProd r n := by
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Finset.prod_comm]
  simp_rw [primitive_prod hn hζ]
  simp only [prod_mul_distrib,eps,lambda,tailProd,mul_pow,Finset.prod_pow]
  ring

theorem norm_lambda (c : ℂ) (r : ι → ℂ) :
    ‖lambda c r‖ = ‖c‖ * ∏ i, max 1 ‖r i‖ := by
  simp only [lambda,norm_mul,norm_prod,norm_neg,norm_outer]

theorem norm_eps (r : ι → ℂ) : ‖eps r‖ = 1 := by
  simp [eps,norm_prod,norm_parity]

theorem tendsto_tailProd {r : ι → ℂ} (hr : ∀ i, ‖r i‖ ≠ 1) :
    Tendsto (tailProd r) atTop (𝓝 1) := by
  have h (i : ι) (_ : i ∈ (univ : Finset ι)) :
      Tendsto (fun n : ℕ => 1 - inner (r i)^n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℂ))).sub
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (inner_lt (hr i)))
  simpa using! tendsto_finsetProd univ h

theorem norm_tailProd_le (r : ι → ℂ) (n : ℕ) :
    ‖tailProd r n‖ ≤ (2:ℝ)^Fintype.card ι := by
  rw [tailProd,norm_prod]
  have h (i : ι) (_ : i ∈ (univ : Finset ι)) : ‖1 - inner (r i) ^ n‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_pow]
    linarith [pow_le_one₀ (norm_nonneg _) (norm_inner (r i)) (n := n)]
  simpa using prod_le_prod (fun _ _ => norm_nonneg _) h

namespace MapData
variable (D : MapData)

abbrev poles := D.q.roots
def pole (i : D.poles) : ℂ := i

theorem pole_eval (i : D.poles) : D.q.eval (D.pole i) = 0 :=
  (mem_roots D.q0).mp (Multiset.coe_mem (x := i))

theorem pole_off (i : D.poles) : ‖D.pole i‖ ≠ 1 :=
  fun h => D.hden _ h (D.pole_eval i)

theorem pole_K (i : D.poles) : D.pole i ∈ K := by
  by_contra h
  exact D.q0 (D.hq.vanish h (D.pole_eval i))

def base := lambda D.q.leadingCoeff D.pole

theorem base_ne : D.base ≠ 0 := by
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr D.q0)
    (prod_ne_zero_iff.mpr fun _ _ => neg_ne_zero.mpr (outer_ne _))

theorem base_K : D.base ∈ K := by
  apply K.mul_mem (D.hq.coeff _)
  apply prod_mem
  intro i _
  apply K.neg_mem
  unfold outer
  split
  · exact D.pole_K i
  · exact K.one_mem

def sample (n : ℕ) (ζ t : ℂ) :=
  ∏ k : Fin n, (t + D.p.eval (ζ ^ k.val) / D.q.eval (ζ ^ k.val))

theorem sample_fact {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (t c : ℂ) (r : ι → ℂ) (he : ∀ z, (D.A t).eval z = c * ∏ i, (z - r i)) :
    D.sample n ζ t = (eps r / eps D.pole) * (lambda c r / D.base)^n *
      (tailProd r n / tailProd D.pole n) := by
  have h (k : Fin n) :
      t + D.p.eval (ζ ^ k.val) / D.q.eval (ζ ^ k.val) =
        (D.A t).eval (ζ ^ k.val) / D.q.eval (ζ ^ k.val) := by
    have hd := D.hden (ζ ^ k.val) (by rw [norm_pow,hζ.norm'_eq_one hn.ne',one_pow])
    rw [evalA,add_div,mul_div_cancel_right₀ _ hd,add_comm]
  unfold sample
  simp_rw [h]
  rw [prod_div_distrib,factor_store hn hζ _ _ _ he,
    factor_store hn hζ D.q _ D.pole (eval_roots D.q),div_pow,div_mul_div_comm,
    div_mul_div_comm]
  rfl

end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData

variable (D : MapData)

theorem d_pos : 0 < D.d := by
  by_contra! h
  have hp := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((le_max_left ..).trans h))
  have hq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((le_max_right ..).trans h))
  have hne : D.q.coeff 0 ≠ 0 := fun h0 => D.q0 (hq.trans (by simp [h0]))
  apply D.hnc (D.p.coeff 0 / D.q.coeff 0)
  exact hp.trans (by
    conv_rhs => rhs; rw [hq]
    rw [← map_mul, div_mul_cancel₀ _ hne])

theorem lead_cont : Continuous (fun t : ℝ => D.lead t) := by
  unfold lead
  fun_prop

theorem regular {a : ℝ} (h : D.lead a ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 a, (D.A t).natDegree = D.d ∧ (D.A t).leadingCoeff = D.lead t :=
  (D.lead_cont.continuousAt.eventually_ne h).mono fun _ he => D.deg_eq he

theorem roots_card {a : ℝ} (h : D.lead a ≠ 0) :
    (D.A a).roots.card = D.d := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, (D.deg_eq h).1]

theorem near {a : ℝ} (ha : D.lead a ≠ 0) {z : ℂ} (hz : (D.A a).eval z = 0) :
    ∃ r : ℝ → ℂ, Tendsto r (𝓝 a) (𝓝 z) ∧
      ∀ᶠ t : ℝ in 𝓝 a, r t ∈ (D.A t).roots := by
  have pick (t : ℝ) : ∃ u : ℂ, D.lead t ≠ 0 →
      u ∈ (D.A t).roots ∧ ∀ v ∈ (D.A t).roots, ‖z-u‖ ≤ ‖z-v‖ := by
    by_cases h : D.lead t ≠ 0
    · have hn : (D.A t).roots ≠ 0 := by
        intro h0
        have he := D.roots_card h
        rw [h0, Multiset.card_zero] at he
        exact D.d_pos.ne he
      obtain ⟨u,hu,hmin⟩ := Multiset.exists_min_image (fun u : ℂ => ‖z-u‖) hn
      exact ⟨u, fun _ => ⟨hu,hmin⟩⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose r hr using pick
  have hev : ∀ᶠ t : ℝ in 𝓝 a, D.lead t ≠ 0 := D.lead_cont.continuousAt.eventually_ne ha
  refine ⟨r, Metric.tendsto_nhds.mpr ?_, hev.mono fun t h => (hr t h).1⟩
  intro ε hε
  have h0 : ‖(D.A a).eval z‖ < ‖D.lead a‖ * ε ^ D.d := by
    rw [hz,norm_zero]
    exact mul_pos (norm_pos_iff.mpr ha) (pow_pos hε _)
  have hcont : Continuous (fun t : ℝ => (D.A t).eval z) := by
    simp only [evalA]
    fun_prop
  filter_upwards [hev, (isOpen_lt hcont.norm
    (D.lead_cont.norm.mul continuous_const)).mem_nhds h0] with t ht h
  rw [dist_eq_norm,norm_sub_rev]
  by_contra! hh
  change ‖(D.A t).eval z‖ < ‖D.lead t‖ * ε ^ D.d at h
  rw [eval_roots, norm_mul, norm_prod, (D.deg_eq ht).2] at h
  apply h.not_ge
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hh' (i : (D.A t).roots) (_ : i ∈ (Finset.univ : Finset (D.A t).roots)) :
      ε ≤ ‖z - (i : ℂ)‖ := hh.trans ((hr t ht).2 i Multiset.coe_mem)
  simpa only [Finset.prod_const,Finset.card_univ,Multiset.card_coe,D.roots_card ht]
    using Finset.prod_le_prod (fun _ _ => hε.le) hh'

open scoped Classical in
abbrev Fib (a : ℝ) := ↥(D.A a).roots.toFinset

variable {D} {a : ℝ}
theorem fib_mem (i : D.Fib a) : i.val ∈ (D.A a).roots := Multiset.mem_toFinset.mp i.2

theorem fib_eval (i : D.Fib a) : (D.A a).eval i.val = 0 :=
  (mem_roots (D.A0 _)).mp (fib_mem i)

theorem fib_gen (ha : Gen (a : ℂ)) (i : D.Fib a) : Gen i.val :=
  D.generic ha (fib_eval i)

theorem fib_card (D : MapData) (ha : Gen (a : ℂ)) : Fintype.card (D.Fib a) = D.d := by
  classical
  unfold Fib
  rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (D.simple ha),D.roots_card (D.lead_ne ha)]

theorem label (h : D.RealOn) (ha : Gen (a : ℂ)) :
    ∃ r : D.Fib a → ℝ → ℂ, (∀ i, Tendsto (r i) (𝓝 a) (𝓝 i.val)) ∧
      ∀ᶠ t : ℝ in 𝓝 a,
        (∀ z, (D.A t).eval z = D.lead t * ∏ i, (z - r i t)) ∧
        (∀ i, ‖i.val‖ = 1 → ‖r i t‖ = 1) := by
  classical
  choose r ht hr using fun i : D.Fib a => D.near (D.lead_ne ha) (fib_eval i)
  have sep {f g : ℝ → ℂ} {x y : ℂ} (hf : Tendsto f (𝓝 a) (𝓝 x))
      (hg : Tendsto g (𝓝 a) (𝓝 y)) (hxy : x ≠ y) : ∀ᶠ t in 𝓝 a, f t ≠ g t := by
    simpa only [Ne,sub_eq_zero] using (hf.sub hg).eventually_ne (sub_ne_zero.mpr hxy)
  have hi : ∀ᶠ t : ℝ in 𝓝 a, Function.Injective (fun i => r i t) := by
    have hs : ∀ᶠ t : ℝ in 𝓝 a, ∀ i j, r i t = r j t → i = j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases e : i = j
      · exact Eventually.of_forall fun _ _ => e
      exact (sep (ht i) (ht j) (mt Subtype.ext e)).mono fun _ ne eq => (ne eq).elim
    exact hs.mono fun _ hs _ _ => hs _ _
  have hs : ∀ᶠ t : ℝ in 𝓝 a, ∀ i j, ‖i.val‖ = 1 →
      conj (r i t)⁻¹ = r j t → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : ‖i.val‖ = 1
    · by_cases e : i = j
      · exact Eventually.of_forall fun _ _ _ => e
      have hi' : Tendsto (fun t => conj (r i t)⁻¹) (𝓝 a) (𝓝 i.val) := by
        simpa only [unit_conj he] using!
          Complex.continuous_conj.continuousAt.tendsto.comp ((ht i).inv₀ (fib_gen ha i).ne)
      exact (sep hi' (ht j) (mt Subtype.ext e)).mono fun _ ne _ eq => (ne eq).elim
    exact Eventually.of_forall fun _ hc => (he hc).elim
  refine ⟨r,ht,?_⟩
  filter_upwards [hi,hs,eventually_all.mpr hr,D.regular (D.lead_ne ha),
    eventually_all.mpr fun i => (ht i).eventually_ne (fib_gen ha i).ne] with t hit hst hrt hd hne
  have hm : (Finset.univ.val.map (fun i => r i t)) = (D.A t).roots := by
    refine Multiset.eq_of_le_of_card_le
      ((Multiset.le_iff_subset (Finset.univ.nodup.map hit)).mpr ?_) ?_
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
      exact hrt i
    · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,hd.1,Multiset.card_map,
        ← Finset.card, Finset.card_univ, fib_card D ha]
  constructor
  · intro z
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots,hd.2,← hm,Multiset.map_map]
    rfl
  · intro i hi'
    have hri := (mem_roots (D.A0 _)).mp (hrt i)
    have h0 := hne i
    have hj := (mem_roots (D.A0 _)).mpr (D.pair h h0 hri)
    rw [← hm] at hj
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hj
    have he := hst i j hi' hj.symm
    subst j
    have hn := congrArg norm hj
    simp only [Complex.norm_conj,norm_inv] at hn
    have hpos := norm_pos_iff.mpr h0
    have hmul := mul_inv_cancel₀ hpos.ne'
    rw [← hn] at hmul
    nlinarith

end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

variable {ι : Type} [Fintype ι]

theorem lambda_lim {a : ℝ} {c : ℝ → ℂ} {b : ℂ}
    {r : ι → ℝ → ℂ} {u : ι → ℂ} (hc : Tendsto c (𝓝 a) (𝓝 b))
    (hr : ∀ i, Tendsto (r i) (𝓝 a) (𝓝 (u i))) :
    Tendsto (fun t => ‖lambda (c t) (fun i => r i t)‖) (𝓝 a) (𝓝 ‖lambda b u‖) := by
  simp only [norm_lambda]
  exact hc.norm.mul (tendsto_finsetProd _ fun i _ => tendsto_const_nhds.max (hr i).norm)

namespace MapData

variable (D : MapData)

def growth (a : ℝ) : ℝ := ‖lambda (D.lead a) (fun i : D.Fib a => i.val) / D.base‖

def Chosen (a : ℝ) : Prop :=
  ∃ (ζ : ℕ → ℂ) (x : ℕ → ℝ), (∀ n, IsPrimitiveRoot (ζ n) (n+1)) ∧
    Tendsto x atTop (𝓝 a) ∧ ∀ n, D.sample (n+1) (ζ n) (x n) = 1

variable {D} {a : ℝ}

theorem growth_ge (h : D.RealOn) (ha : Gen (a : ℂ)) (hx : D.Chosen a) :
    1 ≤ D.growth a := by
  obtain ⟨ζ,x,hζ,hx,he⟩ := hx
  obtain ⟨r,hr,hh⟩ := label h ha
  let L (b : ℝ) := ‖lambda (D.lead b) (fun i => r i b) / D.base‖
  have ht : Tendsto L (𝓝 a) (𝓝 (D.growth a)) := by
    simp only [L, growth, norm_div]
    exact (lambda_lim D.lead_cont.continuousAt.tendsto hr).div_const _
  by_contra! hg
  obtain ⟨δ,hgδ,hδ⟩ := exists_between hg
  have hpos : 0 ≤ δ := (norm_nonneg _).trans hgδ.le
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hpos hδ
  have hlim : Tendsto (fun n : ℕ => ‖tailProd D.pole (n+1)‖) atTop (𝓝 1) := by
    simpa using ((tendsto_tailProd D.pole_off).comp (tendsto_add_atTop_nat 1)).norm
  have hlim' : Tendsto (fun n : ℕ => δ^(n+1) * 2^D.d) atTop (𝓝 0) := by
    simpa using (hz.comp (tendsto_add_atTop_nat 1)).mul_const ((2:ℝ)^D.d)
  have hv : ∀ᶠ n : ℕ in atTop, ‖tailProd D.pole (n+1)‖ ≤ δ^(n+1) * 2^D.d := by
    filter_upwards [hx.eventually hh, (ht.comp hx).eventually (gt_mem_nhds hgδ)] with n hn hl
    have hs := he n
    rw [sample_fact D (Nat.succ_pos n) (hζ n) _ _ _ hn.1] at hs
    have hn' := congrArg norm hs
    rw [norm_mul,norm_mul,norm_div,norm_eps,norm_eps,div_one,one_mul,norm_pow,norm_div (tailProd _ _) _,
      norm_one,← mul_div_assoc] at hn'
    have hn0 : ‖tailProd D.pole (n+1)‖ ≠ 0 := by
      intro he0
      rw [he0,div_zero] at hn'
      exact zero_ne_one hn'
    have hmul := (div_eq_iff hn0).mp hn'
    rw [one_mul] at hmul
    rw [← hmul]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (show L (x n) < δ from hl).le _)
      ((norm_tailProd_le _ _).trans_eq (by rw [D.fib_card ha])) (norm_nonneg _)
        (pow_nonneg hpos _)
  exact one_pos.not_ge (le_of_tendsto_of_tendsto hlim hlim' hv)

end MapData

end Grid
end

/- ## Equality in the growth bound and rigidity of the two end coefficients -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

def reflectAut (σ : Aut) : Aut where
  toFun z := conj (σ (conj z))
  invFun z := conj (σ.symm (conj z))
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp
  map_mul' x y := by simp
  commutes' x := by
    change conj (σ (conj (x : ℂ))) = x
    rw [fixedK (conjK x.2),starRingEnd_self_apply]

theorem norm_trans {x y : ℂ} (hy : y ∈ K) (he : ‖x‖ = ‖y‖)
    (σ : Aut) : ‖σ x‖ * ‖reflectAut σ x‖ = ‖y‖ * ‖y‖ := by
  have h : x * conj x = y * conj y := by rw [Complex.mul_conj',Complex.mul_conj',he]
  have e := congrArg σ h
  rw [map_mul, fixedK (K.mul_mem hy (conjK hy))] at e
  change ‖σ x‖ * ‖conj (σ (conj x))‖ = _
  rw [Complex.norm_conj, ← norm_mul,e,norm_mul,Complex.norm_conj]

theorem affine_const {x y c : ℂ} {a : ℝ} (ha : Gen (a : ℂ))
    (hx : x ∈ K) (hy : y ∈ K) (hc : c ∈ K)
    (he : ‖x + a*y‖ = ‖c‖) : y = 0 := by
  have h0 : (x + a*y) * (conj x + a * conj y) = c * conj c := by
    simpa using (show (x + a*y) * conj (x + a*y) = c * conj c by
      rw [Complex.mul_conj',Complex.mul_conj',he])
  have step (u : ℂ) (hu : u ∈ K) :
      (x + (a+u)*y) * (conj x + (a+u)*conj y) = c * conj c := by
    obtain ⟨σ,hσ⟩ := move ha (ha.add hu)
    have hm := congrArg σ h0
    simp only [map_add,map_mul,fixedK hx,fixedK hy,fixedK (conjK hx),fixedK (conjK hy),
      fixedK hc,fixedK (conjK hc),hσ] at hm
    exact hm
  have hzero : y*conj y = 0 := by
    linear_combination (step 1 K.one_mem)/2 + (step (-1) (K.neg_mem K.one_mem))/2 - h0
  simpa using hzero

namespace MapData
variable {D : MapData} {a : ℝ}

def perm (σ : Aut) (h : σ a = a) : Equiv.Perm (D.Fib a) where
  toFun i := ⟨σ i.val,Multiset.mem_toFinset.mpr ((mem_roots (D.A0 _)).mpr
    (by simpa only [h] using! D.root_aut σ (fib_eval i)))⟩
  invFun i := ⟨σ.symm i.val,Multiset.mem_toFinset.mpr ((mem_roots (D.A0 _)).mpr
    (by simpa only [σ.symm_apply_eq.mpr h.symm] using! D.root_aut σ.symm (fib_eval i)))⟩
  left_inv i := Subtype.ext (σ.symm_apply_apply _)
  right_inv i := Subtype.ext (σ.apply_symm_apply _)

theorem sharp_cut (ha : Gen (a : ℂ)) (hg : D.growth a = 1)
    (s : D.Fib a → ℂ) (hs : ∀ i, s i = 1 ∨ s i = i.val)
    (hm : ∀ i, ‖s i‖ = max 1 ‖i.val‖) (σ : Aut) (hσ : σ a = a)
    (j : D.Fib a) : ‖σ (s j)‖ = max 1 ‖σ j.val‖ := by
  have hg' : ‖D.lead a‖ * (∏ i : D.Fib a, max 1 ‖i.val‖) = ‖D.base‖ := by
    rw [growth,norm_div,norm_lambda,div_eq_one_iff_eq (norm_ne_zero_iff.mpr D.base_ne)] at hg
    exact hg
  let P := D.lead a * ∏ i, s i
  have hp : ‖P‖ = ‖D.base‖ := by
    simp only [P,norm_mul,norm_prod,hm]
    exact hg'
  have hle (τ : Aut) (i : D.Fib a) : ‖τ (s i)‖ ≤ max 1 ‖τ i.val‖ := by
    rcases hs i with e|e
    · rw [e,map_one,norm_one]; exact le_max_left ..
    · rw [e]; exact le_max_right ..
  have haux (τ : Aut) (ht : τ a = a) :
      ‖τ P‖ = ‖D.lead a‖ * ∏ i, ‖τ (s i)‖ ∧
      ‖D.base‖ = ‖D.lead a‖ * ∏ i : D.Fib a, max 1 ‖τ i.val‖ := by
    have ht' : τ (D.lead a) = D.lead a := by
      rw [lead,map_add,map_mul,fixedK (D.hp.coeff _),fixedK (D.hq.coeff _),ht]
    constructor
    · simp only [P,map_mul,map_prod,ht',norm_mul,norm_prod]
    · exact hg'.symm.trans (congrArg (‖D.lead a‖ * ·)
        (Equiv.prod_comp (perm (D := D) τ ht) (fun i => max 1 ‖i.val‖)).symm)
  have hr : reflectAut σ a = a := by
    change conj (σ (conj (a:ℂ))) = _
    rw [Complex.conj_ofReal,hσ,Complex.conj_ofReal]
  have hr' : ‖reflectAut σ P‖ ≤ ‖D.base‖ := by
    obtain ⟨h1,h2⟩ := haux (reflectAut σ) hr
    rw [h1,h2]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hle _ i)) (norm_nonneg _)
  by_contra he
  have hp' (i : D.Fib a) : 0 < ‖σ (s i)‖ := by
    rw [norm_pos_iff, Ne, map_eq_zero_iff _ σ.injective]
    exact norm_pos_iff.mp (by rw [hm]; exact zero_lt_one.trans_le (le_max_left ..))
  have hlt : ‖σ P‖ < ‖D.base‖ := by
    obtain ⟨h1,h2⟩ := haux σ hσ
    rw [h1,h2]
    apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr (D.lead_ne ha))
    exact Finset.prod_lt_prod (fun i _ => hp' i) (fun i _ => hle σ i)
      ⟨j,Finset.mem_univ _, (hle σ j).lt_of_ne he⟩
  exact (norm_trans D.base_K hp σ).not_lt
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hr' (norm_nonneg _) (norm_pos_iff.mpr D.base_ne))

theorem rigid (ha : Gen (a : ℂ)) (hg : D.growth a = 1)
    (i : D.Fib a) (hi : ‖i.val‖ = 1) (j : D.Fib a) : ‖j.val‖ = 1 := by
  classical
  obtain ⟨σ,hσ,hij⟩ := D.move_root ha (fib_eval i) (fib_eval j)
  have hne (u : D.Fib a) : outer u.val = 1 ∨ outer u.val = u.val := by
    unfold outer
    split <;> simp
  have h0 := sharp_cut ha hg (fun u => outer u.val) hne (fun _ => norm_outer _) σ hσ i
  simp only [outer,hi,lt_self_iff_false,if_false,map_one,norm_one,hij] at h0
  have h1 := sharp_cut (D := D) ha hg (fun u => if u = i then u.val else outer u.val)
    (fun u => by split; exact Or.inr rfl; exact hne u)
    (fun u => by split; subst u; simp [hi]; exact norm_outer _) σ hσ i
  simpa only [if_true,hij,← h0] using h1

theorem fixed_factors (ha : Gen (a : ℂ)) (z : ℂ) :
    (D.A a).eval z = D.lead a * ∏ i : D.Fib a, (z - i.val) := by
  classical
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots,(D.deg_eq (D.lead_ne ha)).2]
  let S := (D.A a).roots.toFinset
  have he : S.val = (D.A a).roots := (D.simple ha).dedup
  have h : (∏ i : D.Fib a, (z - i.val)) = ∏ i ∈ S, (z - i) :=
    Finset.prod_coe_sort S (fun i => z-i)
  rw [h]
  exact congrArg (D.lead a * ·) (congrArg (fun m : Multiset ℂ =>
    (m.map fun i => z - i).prod) he.symm)

theorem flat_coeff (ha : Gen (a : ℂ)) (hg : D.growth a = 1)
    (hu : ∀ i : D.Fib a, ‖i.val‖ = 1) :
    D.q.coeff D.d = 0 ∧ D.q.coeff 0 = 0 ∧ ‖D.p.coeff D.d‖ = ‖D.base‖ := by
  have hL : ‖D.lead a‖ = ‖D.base‖ := by
    rw [growth,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr D.base_ne),
      norm_lambda] at hg
    simpa only [hu,max_self,Finset.prod_const_one,mul_one] using hg
  have hv : ‖D.p.coeff 0 + a * D.q.coeff 0‖ = ‖D.base‖ := by
    have he := congrArg norm (fixed_factors (D := D) ha 0)
    rw [evalA,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,norm_mul,norm_prod,hL] at he
    simpa only [zero_sub,norm_neg,hu,Finset.prod_const_one,mul_one] using he
  have hq := affine_const ha (D.hp.coeff D.d) (D.hq.coeff D.d) D.base_K hL
  exact ⟨hq,affine_const ha (D.hp.coeff _) (D.hq.coeff _) D.base_K hv,
    by simpa only [lead,hq,mul_zero,add_zero] using hL⟩

end MapData

end Grid
end

/- ## Using gaps in the sampled values and returning to a fixed power -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open Set
open scoped Real Interval

theorem near_grid {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 z) ∧ ∀ n, 0 < n → w n ^ n = 1 := by
  let a := (z.arg + 2*π) / (2*π)
  have ha : 0 ≤ a := div_nonneg (by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos])
    Real.two_pi_pos.le
  let m (n : ℕ) := ⌊a*n⌋₊
  let w (n : ℕ) := Circle.exp ((m n : ℝ)/n * (2*π))
  have e : (Circle.exp (a * (2*π)) : ℂ) = z := by
    rw [show a * (2*π) = z.arg + 2*π from div_mul_cancel₀ _ Real.two_pi_pos.ne',
      Circle.exp_add_two_pi]
    exact congrArg Subtype.val (Circle.exp_arg ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩)
  refine ⟨fun n => w n,?_,fun n hn => ?_⟩
  · have ht : Tendsto (fun n : ℕ => (m n : ℝ)/n) atTop (𝓝 a) :=
      (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
    have hcont : Continuous (fun t : ℝ => (Circle.exp (t * (2*π)) : ℂ)) := by fun_prop
    exact e ▸ hcont.continuousAt.tendsto.comp ht
  · have he : w n ^ n = 1 := by
      unfold w
      rw [← Circle.exp_natCast_mul, ← mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
        Circle.exp_natCast_mul,Circle.exp_two_pi,one_pow]
    rw [← Circle.coe_pow,he,Circle.coe_one]

namespace MapData

variable (D : MapData)

def Bounded (ζ : ℕ → ℂ) (B : ℕ) : Prop :=
  ∀ n, 0 < n → ∃ s : Finset ℝ, s.card ≤ B ∧ ∀ x : ℝ, x ∈ s ↔ D.sample n (ζ n) x = 1

def attained (b : ℝ) : Prop := ∃ z : ℂ, ‖z‖ = 1 ∧ D.val z = b

theorem contVal {z : ℂ} (hz : ‖z‖ = 1) : ContinuousAt D.val z :=
  (D.p.continuous.continuousAt.div D.q.continuous.continuousAt (D.hden z hz)).neg

theorem contSample (n : ℕ) (ζ : ℂ) : Continuous (fun x : ℝ => D.sample n ζ x) := by
  unfold sample
  fun_prop

variable {D} {ζ : ℕ → ℂ} {B : ℕ}
theorem realSample (h : D.RealOn) {n : ℕ} (hn : 0 < n)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n) (t : ℝ) :
    ((D.sample n ξ t).re : ℂ) = D.sample n ξ t := by
  apply Complex.conj_eq_iff_re.mp
  rw [sample,map_prod]
  apply Finset.prod_congr rfl
  intro k _
  have hu : ‖ξ ^ k.val‖ = 1 := by rw [norm_pow,hξ.norm'_eq_one hn.ne',one_pow]
  have e := Complex.conj_eq_iff_re.mpr (D.real_val h hu)
  rw [val,map_neg,neg_inj] at e
  rw [map_add, Complex.conj_ofReal,e]

theorem nearbyZero (h : D.RealOn) (hζ : ∀ n, 0 < n → IsPrimitiveRoot (ζ n) n)
    {b : ℝ} (hb : D.attained b) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 b) ∧ ∀ n, 0 < n → D.sample n (ζ n) (u n) = 0 := by
  obtain ⟨z,hz,he⟩ := hb
  obtain ⟨w,hw,hw'⟩ := near_grid hz
  refine ⟨fun n => (D.val (w n)).re, ?_, fun n hn => ?_⟩
  · have ht := Complex.continuous_re.continuousAt.tendsto.comp ((D.contVal hz).tendsto.comp hw)
    simpa only [he,Complex.ofReal_re] using! ht
  · let _ : NeZero n := ⟨hn.ne'⟩
    obtain ⟨k,hk,heq⟩ := (hζ n hn).eq_pow_of_pow_eq_one (hw' n hn)
    have hu : ‖w n‖ = 1 := by rw [← heq,norm_pow,(hζ n hn).norm'_eq_one hn.ne',one_pow]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨k,hk⟩ : Fin n)) ?_
    rw [D.real_val h hu]
    simp only [heq,val,neg_add_cancel]

theorem nearbySol (h : D.RealOn) (hζ : ∀ n, 0 < n → IsPrimitiveRoot (ζ n) n)
    {b : ℝ} (hb : D.attained b) {l : Filter ℕ} (hl : l ≤ atTop)
    (hh : ∀ᶠ n in l, 1 < (D.sample n (ζ n) b).re) :
    ∃ u : ℕ → ℝ, Tendsto u l (𝓝 b) ∧ ∀ᶠ n in l, D.sample n (ζ n) (u n) = 1 := by
  obtain ⟨v,hv,hv'⟩ := nearbyZero h hζ hb
  have hev : ∀ᶠ n in l, ∃ t ∈ [[v n,b]], D.sample n (ζ n) t = 1 := by
    filter_upwards [hh, (eventually_gt_atTop 0).filter_mono hl] with n hn hn'
    have hc := Complex.continuous_re.comp (D.contSample n (ζ n))
    have he : (1:ℝ) ∈ [[(D.sample n (ζ n) (v n)).re, (D.sample n (ζ n) b).re]] :=
      mem_uIcc_of_le (by rw [hv' n hn',Complex.zero_re]; exact zero_le_one) hn.le
    obtain ⟨u,hu,hu'⟩ := intermediate_value_uIcc hc.continuousOn he
    refine ⟨u,hu,?_⟩
    rw [← realSample h hn' (hζ n hn') u]
    exact (congrArg Complex.ofReal hu').trans Complex.ofReal_one
  have hsel (n : ℕ) : ∃ t : ℝ, (∃ t ∈ [[v n,b]], D.sample n (ζ n) t = 1) →
      t ∈ [[v n,b]] ∧ D.sample n (ζ n) t = 1 := by
    classical
    by_cases he : ∃ t ∈ [[v n,b]], D.sample n (ζ n) t = 1
    · obtain ⟨t,ht⟩ := he
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0,fun hh => (he hh).elim⟩
  choose u hu using hsel
  have hes : ∀ᶠ n in l, u n ∈ [[v n,b]] ∧ D.sample n (ζ n) (u n) = 1 :=
    hev.mono fun n he => hu n he
  have hvb := hv.mono_left hl
  refine ⟨u,?_,hes.mono fun _ hh => hh.2⟩
  have hlow := hvb.min (tendsto_const_nhds (x := b))
  have hupp := hvb.max (tendsto_const_nhds (x := b))
  rw [min_self] at hlow
  rw [max_self] at hupp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
    (hes.mono fun _ hh => hh.1.1) (hes.mono fun _ hh => hh.1.2)

theorem tooMany (h : D.RealOn) (hζ : ∀ n, 0 < n → IsPrimitiveRoot (ζ n) n)
    (hB : D.Bounded ζ B) (b : Fin (B+1) → ℝ) (hb : Function.Injective b)
    (ha : ∀ i, D.attained (b i)) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hh : ∀ i, ∀ᶠ n in l, 1 < (D.sample n (ζ n) (b i)).re) : False := by
  choose u hu he using fun i => nearbySol h hζ (ha i) hl (hh i)
  have hi : ∀ᶠ n in l, ∀ i j, u i n = u j n → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hj : i = j
    · exact Eventually.of_forall fun _ _ => hj
    have hne := ((hu i).sub (hu j)).eventually_ne (sub_ne_zero.mpr (mt (@hb i j) hj))
    exact hne.mono fun _ hn e => (hn (sub_eq_zero.mpr e)).elim
  obtain ⟨n,hn,hin,hsol⟩ := ((eventually_gt_atTop 0).filter_mono hl |>.and
    (hi.and (eventually_all.mpr he))).exists
  obtain ⟨s,hs,hs'⟩ := hB n hn
  let f : Fin (B+1) → s := fun i => ⟨u i n,(hs' _).mpr (hsol i)⟩
  have hi' : Function.Injective f := fun i j hh => hin i j (congrArg Subtype.val hh)
  have he' := Fintype.card_le_of_injective f hi'
  rw [Fintype.card_fin,Fintype.card_coe] at he'
  exact Nat.not_succ_le_self _ (he'.trans hs)

end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

theorem powerReturn (m : ℕ) : ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun n : ℕ => z ^ n) l (𝓝 (z ^ m)) := by
  have h := mapClusterPt_self_zpow_atTop_pow (id : Circle → Circle) (m : ℤ)
  rw [zpow_natCast,MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff] at h
  refine ⟨_, h,inf_le_right, fun z hz => ?_⟩
  let g := (id : Circle → Circle)
  let z' : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  have hc : Continuous (fun f : Circle → Circle => (f z' : ℂ)) :=
    continuous_subtype_val.comp (continuous_apply z')
  have ht : Tendsto (fun n : ℕ => g ^ n) (comap (fun n : ℕ => g ^ n) (𝓝 (g ^ m)) ⊓ atTop)
      (𝓝 (g ^ m)) := tendsto_iff_comap.mpr inf_le_left
  simpa only [Function.comp_def,Pi.pow_apply,Circle.coe_pow] using!
    (hc.tendsto _).comp ht

def dir (z : ℂ) := z / (‖z‖ : ℂ)
theorem norm_dir {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  simp [dir,norm_ne_zero_iff.mpr hz]
theorem dir_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt dir z :=
  continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
    (by exact_mod_cast norm_ne_zero_iff.mpr hz)

def term (m : ℕ) (z : ℂ) : ℂ := if ‖z‖ = 1 then 1 - z ^ m else 1

variable {ι : Type} [Fintype ι]
namespace MapData
variable (D : MapData)
def scale (c : ℂ) (r : ι → ℂ) := lambda c r / D.base
def model (m : ℕ) (c : ℂ) (r : ι → ℂ) :=
  (eps r / eps D.pole) * dir (D.scale c r) ^ m * ∏ i, term m (r i)

theorem scale_ne {c : ℂ} (hc : c ≠ 0) (r : ι → ℂ) : D.scale c r ≠ 0 := by
  apply div_ne_zero _ D.base_ne
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun _ _ => neg_ne_zero.mpr (outer_ne _))

theorem model_return {ζ : ℕ → ℂ} (hζ : ∀ n, 0 < n → IsPrimitiveRoot (ζ n) n)
    {t : ℝ} {c : ℂ} {r : ι → ℂ} (hc : c ≠ 0)
    (he : ∀ z, (D.A t).eval z = c * ∏ i, (z - r i))
    {l : Filter ℕ} (hl : l ≤ atTop) {m : ℕ}
    (hm : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun n : ℕ => z ^ n) l (𝓝 (z ^ m))) :
    Tendsto (fun n : ℕ => D.sample n (ζ n) t / ((‖D.scale c r‖ : ℂ) ^ n))
      l (𝓝 (D.model m c r)) := by
  have ht : Tendsto (tailProd r) l (𝓝 (∏ i, term m (r i))) := by
    unfold tailProd
    refine tendsto_finsetProd _ fun i _ => ?_
    by_cases hi : ‖r i‖ = 1
    · simp only [inner,hi,lt_self_iff_false,if_false, term, if_true]
      exact tendsto_const_nhds.sub (hm _ hi)
    · rw [term,if_neg hi]
      simpa using (tendsto_const_nhds (x := (1:ℂ))).sub
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (inner_lt hi)).mono_left hl)
  have hp := (tendsto_tailProd D.pole_off).mono_left hl
  have hu := hm _ (norm_dir (D.scale_ne hc r))
  have hv := ((tendsto_const_nhds (x := eps r / eps D.pole)).mul hu).mul (ht.div hp one_ne_zero)
  rw [div_one] at hv
  apply hv.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
  rw [D.sample_fact hn (hζ n hn) _ _ _ he,dir,div_pow,Pi.div_apply]
  unfold scale
  ring

theorem model_lim {a : ℝ} {c : ℝ → ℂ} {b : ℂ} {r : ι → ℝ → ℂ} {u : ι → ℂ}
    (hc : Tendsto c (𝓝 a) (𝓝 b)) (hb : b ≠ 0)
    (hr : ∀ i, Tendsto (r i) (𝓝 a) (𝓝 (u i)))
    (hs : ∀ᶠ t in 𝓝 a, ∀ i, ‖u i‖ = 1 → ‖r i t‖ = 1) (m : ℕ) :
    Tendsto (fun t => D.model m (c t) (fun i => r i t)) (𝓝 a) (𝓝 (D.model m b u)) := by
  have ht (i : ι) : ∀ᶠ t in 𝓝 a, (1 < ‖r i t‖ ↔ 1 < ‖u i‖) ∧
      (‖r i t‖ = 1 ↔ ‖u i‖ = 1) := by
    rcases lt_trichotomy 1 ‖u i‖ with h|h|h
    · filter_upwards [(hr i).norm.eventually (lt_mem_nhds h)] with t ht
      exact ⟨iff_of_true ht h,iff_of_false (ne_of_gt ht) h.ne'⟩
    · filter_upwards [hs] with t ht
      rw [ht _ h.symm,h]
      simp
    · filter_upwards [(hr i).norm.eventually (gt_mem_nhds h)] with t ht
      exact ⟨iff_of_false (not_lt.mpr (le_of_lt ht)) (not_lt.mpr h.le),
        iff_of_false (ne_of_lt ht) h.ne⟩
  have he : Tendsto (fun t => eps (fun i => r i t)) (𝓝 a) (𝓝 (eps u)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr ht] with t h
    exact Finset.prod_congr rfl fun i _ => by simp only [parity,(h i).1]
  have hsc : Tendsto (fun t => D.scale (c t) (fun i => r i t)) (𝓝 a) (𝓝 (D.scale b u)) := by
    unfold scale lambda
    refine (hc.mul (tendsto_finsetProd _ fun i _ => Tendsto.neg ?_)).div_const _
    by_cases h : 1 < ‖u i‖
    · rw [outer,if_pos h]
      exact (hr i).congr' ((ht i).mono fun t e => (if_pos (e.1.mpr h)).symm)
    rw [outer,if_neg h]
    exact tendsto_const_nhds.congr' ((ht i).mono fun t e => (if_neg (mt e.1.mp h)).symm)
  have hdir := (dir_cont (D.scale_ne hb u)).tendsto.comp hsc
  refine ((he.div_const _).mul (hdir.pow m)).mul (tendsto_finsetProd _ fun i _ => ?_)
  by_cases h : ‖u i‖ = 1
  · rw [term,if_pos h]
    exact (tendsto_const_nhds.sub ((hr i).pow m)).congr'
      ((ht i).mono fun t e => (if_pos (e.2.mpr h)).symm)
  rw [term,if_neg h]
  exact tendsto_const_nhds.congr' ((ht i).mono fun t e => (if_neg (mt e.2.mp h)).symm)

end MapData

end Grid
end

/- ## Bounds at generic real points from the uniform solution count -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData

structure Tests (D : MapData) where
  real : D.RealOn
  ζ : ℕ → ℂ
  prim : ∀ n, 0 < n → IsPrimitiveRoot (ζ n) n
  B : ℕ
  bound : D.Bounded ζ B

variable {D : MapData} {a : ℝ}

theorem Tests.upper (T : Tests D) (ha : Gen (a : ℂ))
    (i : D.Fib a) (hi : ‖i.val‖ = 1) {M : ℝ}
    (hg : (1 < D.growth a ∧ M = 0) ∨ (D.growth a = 1 ∧ M = 1))
    (m : ℕ) :
    (D.model m (D.lead a) (fun j : D.Fib a => j.val)).re ≤ M := by
  by_contra! hbad
  obtain ⟨r,hr,hs⟩ := label T.real ha
  let f (b : ℝ) (j : D.Fib a) := r j b
  let S (b : ℝ) := D.scale (D.lead b) (f b)
  have hg' : ∀ᶠ b : ℝ in 𝓝 a,
      (1 < ‖S b‖ ∧ M = 0) ∨ (‖S b‖ = 1 ∧ M = 1) := by
    rcases hg with ⟨h1,h2⟩|⟨h1,h2⟩
    · have ht : Tendsto (fun b => ‖S b‖) (𝓝 a) (𝓝 (D.growth a)) := by
        simp only [S,f,scale,growth,norm_div]
        exact (lambda_lim D.lead_cont.continuousAt.tendsto hr).div_const _
      exact (ht.eventually (lt_mem_nhds h1)).mono fun _ hh => Or.inl ⟨hh,h2⟩
    have hu := rigid ha h1 i hi
    obtain ⟨hq,_,he⟩ := flat_coeff ha h1 hu
    filter_upwards [hs] with b hb
    have hnorm (j : D.Fib a) : ‖f b j‖ = 1 := hb.2 _ (hu j)
    refine Or.inr ⟨?_,h2⟩
    unfold S scale
    rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr D.base_ne),norm_lambda]
    simp only [lead,hq,mul_zero,add_zero,he,hnorm,max_self,Finset.prod_const_one,mul_one]
  have ht := D.model_lim D.lead_cont.continuousAt.tendsto (D.lead_ne ha) hr
    (hs.mono fun _ hh => hh.2) m
  have he : ∀ᶠ b : ℝ in 𝓝 a, M < (D.model m (D.lead b) (f b)).re :=
    ((Complex.continuous_re.tendsto _).comp ht).eventually (lt_mem_nhds hbad)
  obtain ⟨l,hne,hl,hm⟩ := powerReturn m
  have hev : ∀ᶠ b : ℝ in 𝓝 a, D.attained b ∧
      ∀ᶠ n in l, 1 < (D.sample n (T.ζ n) b).re := by
    filter_upwards [he,hs,hg',D.lead_cont.continuousAt.eventually_ne (D.lead_ne ha)]
      with b hb hs' hg'' hd
    have hu := hs'.2 i hi
    have hz : (D.A b).eval (f b i) = 0 := by
      rw [hs'.1]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
    refine ⟨⟨f b i,hu,(D.root_iff.mp hz).2⟩,?_⟩
    have hret := D.model_return T.prim hd hs'.1 hl hm
    have hr' : Tendsto (fun n => (D.sample n (T.ζ n) b).re / ‖S b‖ ^ n) l
        (𝓝 (D.model m (D.lead b) (f b)).re) := by
      simpa only [Function.comp_def,← Complex.ofReal_pow,Complex.div_ofReal_re] using!
        (Complex.continuous_re.tendsto _).comp hret
    rcases hg'' with ⟨h1,rfl⟩|⟨h1,rfl⟩
    · have hv := ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h1)).mono_left hl)
      filter_upwards [hv.eventually_lt hr' hb] with n hn
      rw [inv_pow,← one_div] at hn
      exact (div_lt_div_iff_of_pos_right (pow_pos (zero_lt_one.trans h1) n)).mp hn
    filter_upwards [hr'.eventually (lt_mem_nhds hb)] with n hn
    simpa only [h1,one_pow,div_one] using hn
  let W := {b : ℝ | D.attained b ∧ ∀ᶠ n in l, 1 < (D.sample n (T.ζ n) b).re}
  let g : ℕ ↪ W := Set.Infinite.natEmbedding W (infinite_of_mem_nhds a hev)
  exact tooMany T.real T.prim T.bound (fun k => (g k.val).val)
    (fun _ _ h => Fin.ext (g.injective (Subtype.ext h)))
    (fun k => (g k.val).property.1) hl (fun k => (g k.val).property.2)

theorem Tests.isReal (T : Tests D) (ha : Gen (a : ℂ)) (m : ℕ) :
    conj (D.model m (D.lead a) (fun j : D.Fib a => j.val)) =
      D.model m (D.lead a) (fun j : D.Fib a => j.val) := by
  obtain ⟨l,hne,hl,hm⟩ := powerReturn m
  have hret := D.model_return T.prim (D.lead_ne ha) (fixed_factors ha) hl hm
  refine tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp hret) (hret.congr' ?_)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
  rw [Function.comp_apply,map_div₀,map_pow,Complex.conj_ofReal,
    Complex.conj_eq_iff_re.mpr (realSample T.real hn (T.prim n hn) a)]

end MapData

end Grid
end

/- ## Admissible phase directions and logarithms of conjugate roots -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

variable {ι : Type} [Fintype ι]

def moves (g : ι → Circle) (v : ι → ℝ) : Prop :=
  ∀ m : ι → ℤ, charAt m g = 1 → ∑ i, (m i : ℝ) * v i = 0

namespace moves

variable {g : ι → Circle} {v w : ι → ℝ}

theorem zero (g : ι → Circle) : moves g 0 := fun _ _ => by simp
theorem add (hv : moves g v) (hw : moves g w) : moves g (v+w) := by
  intro m hm
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hv m hm,hw m hm,add_zero]
theorem mul (hv : moves g v) (c : ℝ) : moves g (fun i => c * v i) := by
  intro m hm
  simp only [mul_left_comm (m _ : ℝ) c,← Finset.mul_sum,hv m hm,mul_zero]
theorem sub (hv : moves g v) (hw : moves g w) : moves g (v-w) := by
  intro m hm
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hv m hm,hw m hm,sub_zero]
theorem sum {α : Type} (s : Finset α) (u : α → ι → ℝ)
    (hu : ∀ j ∈ s, moves g (u j)) : moves g (fun i => ∑ j ∈ s, u j i) := by
  intro m hm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j hj => hu j hj m hm

theorem lim {α : Type} {l : Filter α} [l.NeBot] {u : α → ι → ℝ}
    (hu : ∀ n, moves g (u n)) (hlim : ∀ i, Tendsto (fun n => u n i) l (𝓝 (v i))) :
    moves g v := by
  intro m hm
  have ht := tendsto_finsetSum Finset.univ (fun i _ => (hlim i).const_mul (m i : ℝ))
  exact tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hu n m hm).symm))

theorem log (g : ι → Circle) (σ : Aut) : moves g (fun i => Real.log ‖σ (g i : ℂ)‖) := by
  intro m hm
  change ∏ i, ((g i : ℂ) ^ m i) = 1 at hm
  have h := congrArg (fun z : ℂ => Real.log ‖σ z‖) hm
  have hne (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : ‖σ (g i : ℂ) ^ m i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (zpow_ne_zero _ ((map_ne_zero_iff _ σ.injective).mpr (Circle.coe_ne_zero _)))
  simp only [map_one,map_prod,map_zpow₀,norm_one,Real.log_one,norm_prod] at h
  rw [Real.log_prod hne] at h
  simp only [norm_zpow,Real.log_zpow] at h
  exact h

theorem exp_char (m : ι → ℤ) (v : ι → ℝ) :
    charAt m (fun i => Circle.exp (v i)) = Circle.exp (∑ i, (m i : ℝ) * v i) := by
  have h (s : Finset ι) : (∏ i ∈ s, ((Circle.exp (v i) : ℂ) ^ m i)) =
      (Circle.exp (∑ i ∈ s, (m i : ℝ) * v i) : ℂ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,Circle.exp_add,Circle.exp_intCast_mul,
        Circle.coe_mul,Circle.coe_zpow]
  exact h _

theorem land (hv : moves g v) (k : ℕ) :
    MapClusterPt (fun i => g i ^ k * Circle.exp (v i)) atTop (fun n : ℕ => g ^ n) := by
  apply phaseCluster
  intro m hm
  have hk (n : ℕ) : charAt m (g ^ n) = 1 := by
    induction n with
    | zero => simp [charAt]
    | succ n ih => rw [pow_succ,charAt_mul,hm,ih,one_mul]
  change charAt m ((g^k) * (fun i => Circle.exp (v i))) = _
  rw [charAt_mul,hk,exp_char,hv m hm,Circle.exp_zero,Circle.coe_one,mul_one]

end moves

namespace MapData

variable (D : MapData)

def freq (a : ℝ) : Option (D.Fib a) → ℂ
  | none => dir (D.scale (D.lead a) (fun i : D.Fib a => i.val))
  | some i => if ‖i.val‖ = 1 then i.val else 1

def tone {a : ℝ} (ha : Gen (a : ℂ)) : Option (D.Fib a) → Circle := fun i =>
  ⟨D.freq a i,by
    apply mem_sphere_zero_iff_norm.mpr
    cases i with
    | none => exact norm_dir (D.scale_ne (D.lead_ne ha) _)
    | some i =>
      simp only [freq]
      split
      · assumption
      · exact norm_one⟩

def wave (a : ℝ) (x : Option (D.Fib a) → Circle) :=
  (eps (fun j : D.Fib a => j.val) / eps D.pole) * (x none : ℂ) *
    ∏ i : D.Fib a, if ‖i.val‖ = 1 then 1 - (x (some i) : ℂ) else 1

theorem wave_cont (a : ℝ) : Continuous (D.wave a) := by
  unfold wave
  refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun i _ => ?_)
  by_cases h : ‖i.val‖ = 1
  · simp only [if_pos h]; fun_prop
  · simp only [if_neg h]; exact continuous_const

variable {D} {a : ℝ}
theorem wave_pow (D : MapData) (ha : Gen (a : ℂ)) (n : ℕ) :
    D.wave a (D.tone ha ^ n) =
      D.model n (D.lead a) (fun i : D.Fib a => i.val) := by
  simp only [wave,tone,Pi.pow_apply,freq,term,model]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by split <;> rfl

theorem Tests.waves (T : Tests D) (ha : Gen (a : ℂ))
    (i : D.Fib a) (hi : ‖i.val‖ = 1) {M : ℝ}
    (hg : (1 < D.growth a ∧ M = 0) ∨ (D.growth a = 1 ∧ M = 1))
    {v : Option (D.Fib a) → ℝ} (hv : moves (D.tone ha) v) (k : ℕ) :
    let w := D.wave a (fun j => D.tone ha j ^ k * Circle.exp (v j))
    conj w = w ∧ w.re ≤ M := by
  let S := {z : ℂ | conj z = z ∧ z.re ≤ M}
  have hc : IsClosed S := (isClosed_eq Complex.continuous_conj continuous_id).inter
    (isClosed_le Complex.continuous_re continuous_const)
  apply hc.mem_of_mapClusterPt ((hv.land k).tendsto_comp (D.wave_cont a |>.tendsto _))
  refine Eventually.of_forall fun n => ?_
  rw [Function.comp_apply,D.wave_pow ha]
  exact ⟨T.isReal ha n,T.upper ha i hi hg n⟩

end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open scoped Real

theorem logShift {z : ℂ} (hz : Gen z) (hu : ‖z‖ = 1) :
    ∃ σ : Aut, 0 < Real.log ‖σ z‖ := by
  have hg : Gen (z+z) := by
    intro h
    have hc : (2:ℂ) ∈ K := by simp
    apply hz
    convert K.div_mem h hc using 1
    ring
  obtain ⟨σ,hσ⟩ := move hz hg
  exact ⟨σ,Real.log_pos (by rw [hσ,← two_mul,norm_mul,hu]; norm_num)⟩

namespace MapData

variable {D : MapData} {a : ℝ}

theorem tone_unit (ha : Gen (a : ℂ)) {i : D.Fib a} (hi : ‖i.val‖ = 1) :
    (D.tone ha (some i) : ℂ) = i.val := if_pos hi

theorem hits (ha : Gen (a : ℂ)) {i : D.Fib a} (hi : ‖i.val‖ = 1) :
    ∃ u, moves (D.tone ha) u ∧ u (some i) = 1 := by
  obtain ⟨σ,hσ⟩ := logShift (fib_gen ha i) hi
  refine ⟨_,(moves.log (D.tone ha) σ).mul (Real.log ‖σ i.val‖)⁻¹,?_⟩
  rw [tone_unit ha hi, inv_mul_cancel₀ hσ.ne']

theorem parallel_sign (ha : Gen (a : ℂ)) {i j : D.Fib a}
    (hi : ‖i.val‖ = 1) (hj : ‖j.val‖ = 1) {c : ℝ}
    (he : ∀ v, moves (D.tone ha) v → v (some j) = c * v (some i)) :
    c = 1 ∨ c = -1 := by
  classical
  obtain ⟨σ,hσ⟩ := logShift (fib_gen ha i) hi
  let f (x : ℂ) := |Real.log ‖σ x‖|
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k : D.Fib a => f k.val)
    ⟨i, Finset.mem_univ _⟩
  have hmax (z : D.Fib a) : f z.val ≤ f k.val := hk z (Finset.mem_univ _)
  have hpos : 0 < f k.val := (abs_pos.mpr hσ.ne').trans_le (hmax i)
  have hval (τ : Aut) : f (τ j.val) = |c| * f (τ i.val) := by
    have h := he _ (moves.log _ (τ.trans σ))
    rw [tone_unit ha hi,tone_unit ha hj] at h
    exact (congrArg abs h).trans (abs_mul ..)
  obtain ⟨τ,ht,hit⟩ := D.move_root ha (fib_eval i) (fib_eval k)
  obtain ⟨ρ,hr,hjr⟩ := D.move_root ha (fib_eval j) (fib_eval k)
  have h1 : |c| * f k.val ≤ f k.val := by
    rw [← hit,← hval,hit]
    exact hmax (perm τ ht j)
  have h2 : f k.val ≤ |c| * f k.val := by
    have h := hval ρ
    rw [hjr] at h
    exact h.le.trans (mul_le_mul_of_nonneg_left (hmax (perm ρ hr i)) (abs_nonneg _))
  have h3 := mul_right_cancel₀ hpos.ne' ((h1.antisymm h2).trans (one_mul _).symm)
  rcases le_total 0 c with h|h
  · exact Or.inl ((abs_of_nonneg h).symm.trans h3)
  · rw [abs_of_nonpos h] at h3
    exact Or.inr (by linarith)

theorem offset (ha : Gen (a : ℂ)) {i j : D.Fib a} (hi : ‖i.val‖ = 1)
    (hj : ‖j.val‖ = 1) (hne : j ≠ i) (hinv : j.val ≠ i.val⁻¹)
    {v : Option (D.Fib a) → ℝ} (hv : moves (D.tone ha) v)
    (h0 : D.tone ha (some i) * Circle.exp (v (some i)) = 1)
    (h1 : D.tone ha (some j) * Circle.exp (v (some j)) = 1) :
    ∃ w, moves (D.tone ha) w ∧ w (some i) = 0 ∧ w (some j) ≠ 0 := by
  by_contra! h
  obtain ⟨u,hu,hu'⟩ := hits ha hi
  have hp (w) (hw : moves (D.tone ha) w) : w (some j) = u (some j) * w (some i) := by
    have hh := h _ (hw.sub (hu.mul (w (some i)))) (by simp [hu'])
    exact (sub_eq_zero.mp hh).trans (mul_comm _ _)
  have e0 : D.tone ha (some i) = (Circle.exp (v (some i)))⁻¹ := eq_inv_of_mul_eq_one_left h0
  have e1 : D.tone ha (some j) = (Circle.exp (v (some j)))⁻¹ := eq_inv_of_mul_eq_one_left h1
  rcases parallel_sign ha hi hj hp with hc|hc
  · apply hne
    apply Subtype.ext
    rw [← tone_unit ha hj,← tone_unit ha hi,e0,e1,hp v hv,hc,one_mul]
  · apply hinv
    rw [← tone_unit ha hj,← tone_unit ha hi,e0,e1,hp v hv,hc,neg_one_mul,Circle.exp_neg,
      inv_inv,Circle.coe_inv,inv_inv]

theorem small_angle {w : ℝ} (hw : w ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Circle.exp (t*w) ≠ 1 := by
  have ht : Tendsto (fun t : ℝ => t*w) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using h.mul_const w
  filter_upwards [ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),
    self_mem_nhdsWithin] with t h hn
  intro he
  have hi := Circle.exp_injOn_Ioc (a := -π) (b := π) (by linarith)
  exact (mul_ne_zero hn hw)
    (hi ⟨h.1,h.2.le⟩ ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos.le⟩ (he.trans Circle.exp_zero.symm))

theorem simple_axis (ha : Gen (a : ℂ)) {i : D.Fib a} (hi : ‖i.val‖ = 1)
    (hinv : ∀ j : D.Fib a, j.val ≠ i.val⁻¹) (s : Finset (D.Fib a)) :
    ∃ v, moves (D.tone ha) v ∧ D.tone ha (some i) * Circle.exp (v (some i)) = 1 ∧
      ∀ j ∈ s, j ≠ i → ‖j.val‖ = 1 → D.tone ha (some j) * Circle.exp (v (some j)) ≠ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨u,hu,hui⟩ := hits ha hi
    refine ⟨_,hu.mul (-(D.tone ha (some i) : ℂ).arg),?_,by simp⟩
    rw [hui,mul_one,Circle.exp_neg,Circle.exp_arg,mul_inv_cancel]
  | @insert j s _ ih =>
    obtain ⟨v,hv,h0,hv'⟩ := ih
    by_cases hh : j ≠ i ∧ ‖j.val‖ = 1 ∧ D.tone ha (some j) * Circle.exp (v (some j)) = 1
    · obtain ⟨w,hw,hwi,hwj⟩ := offset ha hi hh.2.1 hh.1 (hinv j) hv h0 hh.2.2
      let V (t : ℝ) := v + fun k => t*w k
      have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k ∈ s, k ≠ i → ‖k.val‖ = 1 →
          D.tone ha (some k) * Circle.exp (V t (some k)) ≠ 1 := by
        refine (eventually_all_finset _).mpr fun k hk => ?_
        by_cases ht : k ≠ i ∧ ‖k.val‖ = 1
        · have hc : Continuous (fun t => D.tone ha (some k) * Circle.exp (V t (some k))) := by
            simp only [V,Pi.add_apply]
            fun_prop
          have hx := hc.continuousAt.eventually_ne
            (show D.tone ha (some k) * Circle.exp (V 0 (some k)) ≠ 1 by
              simpa [V] using hv' k hk ht.1 ht.2)
          exact hx.mono fun _ h _ _ => h
        exact Eventually.of_forall fun _ h1 h2 => (ht ⟨h1,h2⟩).elim
      obtain ⟨t,ht,hn⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and (small_angle hwj)).exists
      refine ⟨V t,hv.add (hw.mul t),by simpa [V,hwi] using h0,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · intro _ _
        simp only [V,Pi.add_apply,Circle.exp_add,← mul_assoc,hh.2.2,one_mul]
        exact hn
      exact ht k hk
    refine ⟨v,hv,h0,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact fun h1 h2 h3 => hh ⟨h1,h2,h3⟩
    exact hv' k hk

end MapData

end Grid
end

/- ## A single simple phase crossing -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData

theorem impossible_line (R : ℝ → ℂ) (hc : Continuous R) (h0 : R 0 ≠ 0)
    (hh : ∀ t, let u := R t * (1 - (Circle.exp t : ℂ))
               conj u = u ∧ u.re ≤ 0) : False := by
  let F (t : ℝ) := R t * (1 - (Circle.exp t : ℂ))
  let Q (t : ℝ) := -(Circle.exp t : ℂ) * R t / R (-t)
  have hq : ContinuousAt Q 0 := by
    unfold Q
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h0)
  have hn : (Q 0).re < 0 := by simp [Q,neg_div, h0]
  have hs : ∀ᶠ t : ℝ in 𝓝[≠] 0, Circle.exp (-t) ≠ 1 := by
    simpa only [mul_neg_one] using small_angle (w := -1) (by norm_num)
  have hne : ∀ᶠ t : ℝ in 𝓝 0, R (-t) ≠ 0 :=
    (hc.comp continuous_neg).continuousAt.eventually_ne (by simpa using h0)
  obtain ⟨t,ht,hr,hx⟩ := (hs.and ((hne.and
    ((Complex.continuous_re.continuousAt.comp hq).eventually
      (gt_mem_nhds hn))).filter_mono nhdsWithin_le_nhds)).exists
  have hf : F (-t) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr (Ne.symm
    (show (Circle.exp (-t) : ℂ) ≠ 1 from fun h => ht (Subtype.ext h))))
  have hreal : ((F (-t)).re : ℂ) = F (-t) := Complex.conj_eq_iff_re.mp (hh (-t)).1
  have hf' : (F (-t)).re < 0 :=
    lt_of_le_of_ne (hh (-t)).2 fun h => hf (hreal.symm.trans (by simp [h]))
  have he : F t = Q t * F (-t) := by
    unfold F Q
    rw [Circle.exp_neg,Circle.coe_inv,← mul_assoc,div_mul_cancel₀ _ hr]
    field_simp [Circle.coe_ne_zero]
    ring
  have hlt : 0 < (F t).re := by
    rw [he,← hreal,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
    exact mul_pos_of_neg_of_neg hx hf'
  exact hlt.not_ge (hh t).2

variable {D : MapData} {a : ℝ}
theorem Tests.stationary (T : Tests D) (ha : Gen (a : ℂ)) (hg : 1 < D.growth a)
    {i : D.Fib a} (hi : ‖i.val‖ = 1) : ∃ j : D.Fib a, j.val = i.val⁻¹ := by
  classical
  by_contra! h
  obtain ⟨v,hv,h0,hn⟩ := simple_axis ha hi h Finset.univ
  obtain ⟨u,hu,hui⟩ := hits ha hi
  let V (t : ℝ) := v + fun k => t * u k
  let W (t : ℝ) (j) := D.tone ha j * Circle.exp (V t j)
  let Y (t : ℝ) (j : D.Fib a) : ℂ := if ‖j.val‖ = 1 then 1 - (W t (some j) : ℂ) else 1
  let R (t : ℝ) := eps (fun j : D.Fib a => j.val) / eps D.pole * (W t none : ℂ) *
    ∏ j ∈ Finset.univ.erase i, Y t j
  have hw (j) : Continuous (fun t => W t j) := by
    simp only [V,W,Pi.add_apply]
    fun_prop
  apply impossible_line R
  · have hy (j : D.Fib a) : Continuous (fun t => Y t j) := by
      by_cases hj : ‖j.val‖ = 1
      · simp only [Y,if_pos hj]
        exact continuous_const.sub (continuous_subtype_val.comp (hw _))
      simp only [Y,if_neg hj]
      exact continuous_const
    exact (continuous_const.mul (continuous_subtype_val.comp (hw _))).mul
      (continuous_finsetProd _ fun j _ => hy j)
  · have hne {ι : Type} [Fintype ι] (r : ι → ℂ) : eps r ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eps]; exact one_ne_zero)
    refine mul_ne_zero (mul_ne_zero (div_ne_zero (hne _) (hne _)) (Circle.coe_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr ?_)
    intro j hj
    by_cases he : ‖j.val‖ = 1
    · simp only [Y,if_pos he]
      apply sub_ne_zero.mpr
      intro hstep
      apply hn j (Finset.mem_univ _) (Finset.mem_erase.mp hj).1 he
      have h1 : W 0 (some j) = 1 := Subtype.ext hstep.symm
      simpa only [W,V,Pi.add_apply,zero_mul,add_zero] using h1
    simp only [Y,if_neg he]
    exact one_ne_zero
  · intro t
    have hwaves := T.waves ha i hi (Or.inl ⟨hg,rfl⟩) (hv.add (hu.mul t)) 1
    simp only [pow_one] at hwaves
    have hF : D.wave a (W t) = R t * (1 - (Circle.exp t : ℂ)) := by
      have hj : W t (some i) = Circle.exp t := by
        simp only [W,V,Pi.add_apply,hui,mul_one,Circle.exp_add,← mul_assoc,h0,one_mul]
      change _ * (∏ j, Y t j) = _
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),← mul_assoc]
      rw [show Y t i = 1 - (Circle.exp t : ℂ) by simp only [Y,if_pos hi,hj]]
    rw [← hF]
    exact hwaves

end MapData

end Grid
end

/- ## Pairing reciprocal phases and excluding growth above one at the limit -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

theorem conj_prod {ι : Type} [Fintype ι] (g : ι → ι) (hg : Function.Involutive g)
    (f : ι → ℂ) (hf : ∀ i, f (g i) = conj (f i))
    (hpos : ∀ i, g i = i → f i = (‖f i‖ : ℂ)) :
    (∏ i, f i) = (‖∏ i, f i‖ : ℂ) := by
  by_cases h : (∏ i, f i) = 0
  · rw [h,norm_zero,Complex.ofReal_zero]
  apply (div_eq_one_iff_eq (by exact_mod_cast norm_ne_zero_iff.mpr h :
      (‖∏ i, f i‖ : ℂ) ≠ 0)).mp
  rw [norm_prod,Complex.ofReal_prod,← Finset.prod_div_distrib]
  have hn (i : ι) : f i ≠ 0 := fun hh => h (Finset.prod_eq_zero (Finset.mem_univ _) hh)
  have hd (i) : (‖f i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hn i)
  apply Finset.prod_ninvolution g _ _ (fun _ => Finset.mem_univ _) hg
  · intro i
    rw [hf,Complex.norm_conj,div_mul_div_comm,Complex.mul_conj',sq,div_self (mul_ne_zero (hd i) (hd i))]
  · intro i hh he
    exact hh ((div_eq_one_iff_eq (hd i)).mpr (hpos i he))

theorem pair_sample {n : ℕ} (hn : 0 < n) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n)
    (F : ℂ → ℂ) (he : ∀ z : ℂ, ‖z‖ = 1 → F (conj z) = conj (F z))
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → conj z = z → F z = (‖F z‖ : ℂ)) :
    (∏ k : Fin n, F (ξ ^ k.val)) = (‖∏ k : Fin n, F (ξ ^ k.val)‖ : ℂ) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let u (i : Fin n) := ξ ^ i.val
  have h (i : Fin n) : ∃ k : Fin n, u k = conj (u i) := by
    have hu : conj (u i) ^ n = 1 := by
      rw [← map_pow]
      unfold u
      rw [← pow_mul,mul_comm,pow_mul,hξ.pow_eq_one,one_pow,map_one]
    obtain ⟨k,hk,hk'⟩ := hξ.eq_pow_of_pow_eq_one hu
    exact ⟨⟨k,hk⟩,hk'⟩
  choose g hg using h
  have hi : Function.Injective u := fun i j h => Fin.ext (hξ.pow_inj i.isLt j.isLt h)
  have hu (i : Fin n) : ‖u i‖ = 1 := by
    unfold u
    rw [norm_pow,hξ.norm'_eq_one hn.ne',one_pow]
  exact conj_prod g (fun i => hi (by rw [hg,hg,starRingEnd_self_apply])) (fun i => F (u i))
    (fun i => by rw [hg,he _ (hu i)])
    (fun i hgi => hpos _ (hu i) ((hg i).symm.trans (congrArg u hgi)))

namespace MapData
variable {D : MapData} {a : ℝ}

def EvenVal (D : MapData) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → D.val (conj z) = D.val z

theorem evenVal (hr : D.RealOn) (ha : Gen (a : ℂ)) (i j : D.Fib a)
    (hi : ‖i.val‖ = 1) (hj : j.val = i.val⁻¹) : D.EvenVal := by
  let P (p : ℂ[X]) := p.map (conj : ℂ →+* ℂ)
  have hp (p : ℂ[X]) (h : RatP p) : RatP (P p) := by
    refine rat_iff.mpr fun k => ?_
    simp only [P,coeff_map]
    exact conjK (h.coeff k)
  have he (p : ℂ[X]) (z : ℂ) : (P p).eval z = conj (p.eval (conj z)) := by
    simpa using eval_map_apply (p := p) (conj : ℂ →+* ℂ) (conj z)
  have h : D.p * P D.q - D.q * P D.p = 0 := by
    refine RatP.vanish ?_ (fib_gen ha i) ?_
    · intro σ
      rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
        D.hp σ,D.hq σ,hp _ D.hp σ,hp _ D.hq σ]
    rw [eval_sub,eval_mul,eval_mul,he,he,
      show conj i.val = j.val by rw [hj]; exact
        (Circle.coe_inv_eq_conj ⟨i.val,mem_sphere_zero_iff_norm.mpr hi⟩).symm]
    have h1 := fib_eval i
    have h2 := fib_eval j
    rw [evalA] at h1 h2
    have hh := congrArg (starRingEnd ℂ) h2
    simp only [map_add,map_mul,Complex.conj_ofReal,map_zero] at hh
    linear_combination conj (D.q.eval j.val) * h1 - D.q.eval i.val * hh
  intro z hz
  have hu : ‖conj z‖ = 1 := by rw [Complex.norm_conj,hz]
  have he' := congrArg (eval z) h
  rw [eval_sub,eval_mul,eval_mul,he,he,eval_zero] at he'
  rw [← Complex.conj_eq_iff_re.mpr (D.real_val hr hu), val,val,map_neg,map_div₀,neg_inj]
  rw [div_eq_div_iff ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (D.hden _ hu))
    (D.hden _ hz)]
  exact (mul_comm ..).trans (sub_eq_zero.mp he').symm

theorem unit_fixed {z : ℂ} (hz : ‖z‖ = 1) (hc : conj z = z) : z = 1 ∨ z = -1 := by
  have h := Complex.mul_conj' z
  rw [hc,hz,Complex.ofReal_one,← sq] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem fixed_avoid (ha : Gen (a : ℂ)) (z : ℂ) (hz : ‖z‖ = 1) (he : conj z = z) :
    (a : ℂ) ≠ D.val z := by
  intro h
  have ht := D.generic ha (D.root_iff.mpr ⟨D.hden _ hz,h.symm⟩)
  rcases unit_fixed hz he with rfl|rfl
  · exact ht K.one_mem
  · exact ht (K.neg_mem K.one_mem)

theorem nonnegative_near (ha : Gen (a : ℂ)) (hr : D.RealOn) (he : D.EvenVal) :
    ∀ᶠ b : ℝ in 𝓝 a, ∀ n : ℕ, 0 < n → ∀ ξ, IsPrimitiveRoot ξ n →
      D.sample n ξ b = 1 → 0 ≤ (D.sample n ξ a).re := by
  have fixed (z : ℂ) (hz : ‖z‖ = 1) (he : conj z = z) :
      ∀ᶠ b : ℝ in 𝓝 a, 0 ≤ (a-(D.val z).re) * (b-(D.val z).re) := by
    have hn : a - (D.val z).re ≠ 0 := sub_ne_zero.mpr fun h =>
      fixed_avoid ha z hz he ((congrArg Complex.ofReal h).trans (D.real_val hr hz))
    have hh : ∀ᶠ b : ℝ in 𝓝 a, 0 < (a-(D.val z).re) * (b-(D.val z).re) :=
      (isOpen_lt continuous_const (show Continuous
      (fun b : ℝ => (a-(D.val z).re) * (b-(D.val z).re)) by fun_prop)).mem_nhds
      (mul_self_pos.mpr hn)
    exact hh.mono fun _ h => le_of_lt h
  filter_upwards [fixed 1 (norm_one) (map_one _),
    fixed (-1) (by simp) (by simp)] with b h1 h2
  intro n hn ξ hξ hs
  let F (z : ℂ) := ((a:ℂ)-D.val z) * ((b:ℂ)-D.val z)
  have hh (z : ℂ) (hz : ‖z‖ = 1) : F (conj z) = conj (F z) := by
    simp only [F,he z hz,map_mul,map_sub,Complex.conj_ofReal,
      Complex.conj_eq_iff_re.mpr (D.real_val hr hz)]
  have hp (z : ℂ) (hz : ‖z‖ = 1) (he : conj z = z) : F z = (‖F z‖ : ℂ) := by
    have hp' : 0 ≤ (a-(D.val z).re) * (b-(D.val z).re) := by
      rcases unit_fixed hz he with rfl|rfl
      · exact h1
      · exact h2
    have hr' : F z = ((↑((a-(D.val z).re) * (b-(D.val z).re))) : ℂ) := by
      simp only [F,Complex.ofReal_mul,Complex.ofReal_sub,D.real_val hr hz]
    rw [hr',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp']
  have h := pair_sample hn hξ F hh hp
  unfold sample at hs ⊢
  simp only [F,val,sub_neg_eq_add,Finset.prod_mul_distrib,hs,mul_one] at h
  have hx := congrArg Complex.re h
  rw [Complex.ofReal_re] at hx
  exact (norm_nonneg _).trans_eq hx.symm

end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData

variable {D : MapData} {a : ℝ}

theorem Chosen.orders (hx : D.Chosen a) :
    ∃ (ξ : ℕ → ℂ) (y : ℕ → ℝ), (∀ n, 0 < n → IsPrimitiveRoot (ξ n) n) ∧
      Tendsto y atTop (𝓝 a) ∧ ∀ n, 0 < n → D.sample n (ξ n) (y n) = 1 := by
  obtain ⟨ζ,x,hζ,hx,he⟩ := hx
  refine ⟨fun n => ζ (n-1),fun n => x (n-1), ?_,hx.comp (tendsto_sub_atTop_nat 1),?_⟩
  · rintro (_|n) hn
    · exact (lt_irrefl _ hn).elim
    · exact hζ n
  · rintro (_|n) hn
    · exact (lt_irrefl _ hn).elim
    · exact he n

theorem model_one_ne (D : MapData) (ha : Gen (a : ℂ)) :
    D.model 1 (D.lead a) (fun j : D.Fib a => j.val) ≠ 0 := by
  have hne {ι : Type} [Fintype ι] (r : ι → ℂ) : eps r ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eps]; exact one_ne_zero)
  unfold model
  rw [pow_one]
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (hne _) (hne _)) ?_)
    (Finset.prod_ne_zero_iff.mpr ?_)
  · exact norm_ne_zero_iff.mp (by rw [norm_dir (D.scale_ne (D.lead_ne ha) _)]; exact one_ne_zero)
  intro j _
  unfold term
  split
  · rw [pow_one]
    exact sub_ne_zero.mpr fun he => fib_gen ha j (by change 1 = j.val at he; rw [← he]; exact K.one_mem)
  exact one_ne_zero

theorem Tests.flat (T : Tests D) (ha : Gen (a : ℂ)) (hx : D.Chosen a)
    (i : D.Fib a) (hi : ‖i.val‖ = 1) : D.growth a = 1 := by
  refine le_antisymm ?_ (growth_ge T.real ha hx)
  by_contra! hg
  obtain ⟨j,hj⟩ := T.stationary ha hg hi
  have hn := nonnegative_near ha T.real (evenVal T.real ha i j hi hj)
  obtain ⟨ξ,y,hξ,hy,he⟩ := hx.orders
  obtain ⟨l,hne,hl,hm⟩ := powerReturn 1
  have hret := D.model_return hξ (D.lead_ne ha) (fixed_factors ha) hl hm
  have hnonneg : 0 ≤ (D.model 1 (D.lead a) (fun j : D.Fib a => j.val)).re := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hret) ?_
    filter_upwards [(hy.eventually hn).filter_mono hl,
      (eventually_gt_atTop 0).filter_mono hl] with n hu hpos
    rw [Function.comp_apply,← Complex.ofReal_pow,Complex.div_ofReal_re]
    exact div_nonneg (hu n hpos _ (hξ _ hpos) (he _ hpos)) (by positivity)
  have hzero := (T.upper ha i hi (Or.inl ⟨hg,rfl⟩) 1).antisymm hnonneg
  apply D.model_one_ne ha
  rw [← Complex.conj_eq_iff_re.mp (T.isReal ha 1),hzero,Complex.ofReal_zero]

theorem Tests.all_unit (T : Tests D) (ha : Gen (a : ℂ)) (hx : D.Chosen a)
    (i : D.Fib a) (hi : ‖i.val‖ = 1) :
    ∀ j : D.Fib a, ‖j.val‖ = 1 := rigid ha (T.flat ha hx i hi) i hi

end MapData

end Grid
end

/- ## Integer averages and the flat case -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem telescope {l : Filter ℕ} (hl : ∀ z : ℂ, ‖z‖ = 1 →
    Tendsto (fun n : ℕ => z^n) l (𝓝 1)) (y : ι → ℂ) (hy : ∀ i, ‖y i‖ = 1)
    (S : Finset ι) (a : ℂ) (ha : ‖a‖ = 1) :
    ∃ (k : ℤ) (f : ℕ → ℂ), Tendsto f l (𝓝 (f 0)) ∧
      ∀ n : ℕ, a^n * ∏ i ∈ S, (1 - y i ^ n) = k + (f (n+1) - f n) := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty =>
    by_cases h : a = 1
    · exact ⟨1,fun _ => 0,tendsto_const_nhds,fun n => by simp [h]⟩
    refine ⟨0,fun n => a^n / (a-1),?_,fun n => ?_⟩
    · simp only [pow_zero]
      exact (hl a ha).div_const _
    dsimp only
    rw [pow_succ,Finset.prod_empty,mul_one,Int.cast_zero,zero_add,← sub_div,
      eq_div_iff (sub_ne_zero.mpr h)]
    ring
  | @insert i s hi ih =>
    obtain ⟨k,f,hf,ef⟩ := ih a ha
    obtain ⟨j,g,hg,eg⟩ := ih (a * y i) (by rw [norm_mul,ha,hy,one_mul])
    refine ⟨k-j,fun n => f n - g n,hf.sub hg,fun n => ?_⟩
    rw [Finset.prod_insert hi,Int.cast_sub]
    have h := eg n
    rw [mul_pow] at h
    linear_combination ef n - h

theorem monotone_return {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {f : ℕ → ℝ} (hf : Tendsto f l (𝓝 (f 0))) (hm : Monotone f) (k : ℕ) :
    f k = f 0 :=
  le_antisymm (ge_of_tendsto hf (((eventually_ge_atTop k).filter_mono hl).mono
    fun _ h => hm h)) (hm (Nat.zero_le k))

theorem some_large [Nonempty ι] (y : ι → ℂ) (hy : ∀ i, ‖y i‖ = 1)
    (hne : ∀ i, y i ≠ 1)
    (hpos : ∀ n : ℕ, (∏ i, (1 - y i ^ n)) = (‖∏ i, (1-y i ^ n)‖ : ℂ)) :
    ∃ n : ℕ, 1 < (∏ i, (1 - y i ^ n)).re := by
  obtain ⟨l,hl,ht,he⟩ := powerReturn 0
  have hr (z : ℂ) (hz : ‖z‖ = 1) : Tendsto (fun n : ℕ => z^n) l (𝓝 1) := by
    simpa using he z hz
  obtain ⟨k,f,hf,hs⟩ := telescope hr y hy Finset.univ 1 norm_one
  let F (n : ℕ) := (f n).re
  have hF : Tendsto F l (𝓝 (F 0)) := (Complex.continuous_re.tendsto _).comp hf
  have hEq (n : ℕ) : (∏ i, (1 - y i ^ n)).re = k + (F (n+1) - F n) := by
    simpa only [one_pow,one_mul,Complex.add_re,Complex.sub_re,Complex.intCast_re] using!
      congrArg Complex.re (hs n)
  by_contra! hh
  by_cases hk : (k:ℝ) ≤ 0
  · have hmono : Monotone F := by
      apply monotone_nat_of_le_succ
      intro n
      have hp := hEq n
      rw [hpos,Complex.ofReal_re] at hp
      linarith [norm_nonneg (∏ i, (1 - y i ^ n))]
    have e := hEq 1
    rw [hpos,Complex.ofReal_re,monotone_return ht hF hmono 2,monotone_return ht hF hmono 1] at e
    have hp : 0 < ‖∏ i, (1 - y i ^ (1:ℕ))‖ :=
      norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by rw [pow_one]; exact sub_ne_zero.mpr (hne i).symm)
    linarith
  · have hk' : (1:ℝ) ≤ k := by
      have hk0 : 0 < k := by exact_mod_cast lt_of_not_ge hk
      exact_mod_cast (show 1 ≤ k by omega)
    have hmono : Monotone (fun n => -F n) := by
      apply monotone_nat_of_le_succ
      intro n
      linarith [hEq n,hh n]
    have ee := monotone_return ht hF.neg hmono 1
    have e := hEq 0
    have he0 : (∏ i, (1 - y i ^ (0:ℕ))) = 0 := Finset.prod_eq_zero
      (Finset.mem_univ (Classical.arbitrary ι)) (by simp)
    rw [he0,Complex.zero_re,zero_add] at e
    linarith

omit [Fintype ι] in
theorem simultaneous_move (P : (ι → ℝ) → Prop) (h0 : P 0)
    (hadd : ∀ v w, P v → P w → ∀ c : ℝ, P (v + fun i => c*w i)) (S : Finset ι)
    (h : ∀ i ∈ S, ∃ v, P v ∧ v i ≠ 0) :
    ∃ v, P v ∧ ∀ i ∈ S, Circle.exp (v i) ≠ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,h0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨v,hv,hv'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    by_cases hi : Circle.exp (v i) = 1
    · obtain ⟨w,hw,hwi⟩ := h i (Finset.mem_insert_self _ _)
      have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ S, Circle.exp (v j + t*w j) ≠ 1 := by
        refine (eventually_all_finset _).mpr fun j hj => ?_
        have hc : Continuous (fun t : ℝ => Circle.exp (v j + t*w j)) := by fun_prop
        exact hc.continuousAt.eventually_ne (by simpa using hv' j hj)
      obtain ⟨t,ht,he⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
        (MapData.small_angle hwi)).exists
      refine ⟨_,hadd v w hv hw t, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa only [Pi.add_apply,Circle.exp_add,hi,one_mul] using he
      exact ht _ hj
    refine ⟨v,hv,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    exact hv' j hj

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData

structure Case (D : MapData) (a : ℝ) extends Tests D where
  gen : Gen (a : ℂ)
  chosen : D.Chosen a
  root : D.Fib a
  unit : ‖root.val‖ = 1

variable {D : MapData} {a : ℝ}

def pref (D : MapData) : ℂ := (-1)^D.d / eps D.pole
def coeff (D : MapData) : ℂ := D.p.coeff D.d * (-1)^D.d / D.base

namespace Case
variable (T : D.Case a)
include T

theorem hu (i : D.Fib a) : ‖i.val‖ = 1 := T.toTests.all_unit T.gen T.chosen T.root T.unit i

theorem hg : D.growth a = 1 := T.toTests.flat T.gen T.chosen T.root T.unit

theorem degree : D.q.coeff D.d = 0 := (flat_coeff T.gen T.hg T.hu).1
theorem zeroPole : D.q.coeff 0 = 0 := (flat_coeff T.gen T.hg T.hu).2.1

theorem leading (b : ℂ) : D.lead b = D.p.coeff D.d := by
  rw [lead,T.degree,mul_zero,add_zero]

theorem norm_coeff : ‖D.coeff‖ = 1 := by
  rw [coeff,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,
    div_eq_one_iff_eq (norm_ne_zero_iff.mpr D.base_ne)]
  exact (flat_coeff T.gen T.hg T.hu).2.2

theorem scale_eq (b : ℂ) (r : D.Fib a → ℂ) (h : ∀ i, ‖r i‖ = 1) :
    D.scale (D.lead b) r = D.coeff := by
  simp only [scale,lambda,outer,h,lt_self_iff_false,if_false,Finset.prod_const,
    Finset.card_univ, fib_card D T.gen,T.leading,coeff]

theorem eps_eq (r : D.Fib a → ℂ) (h : ∀ i, ‖r i‖ = 1) :
    eps r / eps D.pole = D.pref := by
  simp only [eps,parity,h,lt_self_iff_false,if_false,Finset.prod_const,
    Finset.card_univ, fib_card D T.gen,pref]

theorem tone_none : (D.tone T.gen none : ℂ) = D.coeff := by
  change dir (D.scale _ _) = _
  rw [T.scale_eq _ _ T.hu,dir,T.norm_coeff,Complex.ofReal_one,div_one]

theorem bound_shift {v : Option (D.Fib a) → ℝ} (hv : moves (D.tone T.gen) v)
    (hn : v none = 0) :
    (D.pref * ∏ i : D.Fib a, (1 - (Circle.exp (v (some i)) : ℂ))).re ≤ 1 := by
  have h := (T.toTests.waves T.gen T.root T.unit (Or.inr ⟨T.hg,rfl⟩) hv 0).2
  simp only [wave,pow_zero,one_mul,hn,Circle.exp_zero,Circle.coe_one,mul_one,
    T.hu,if_true,T.eps_eq _ T.hu] at h
  exact h

theorem generic_invert {i j : D.Fib a} {c : ℂ} (h : c = i.val * j.val) (hc : c ∈ K)
    {z : ℂ} (hz : Gen z) : D.val (c/z) = D.val z := by
  obtain ⟨σ,hσ⟩ := move (fib_gen T.gen i) hz
  have he : c/z = σ j.val := by
    rw [div_eq_iff hz.ne,← hσ, ← map_mul, mul_comm j.val i.val,← h,fixedK hc]
  rw [he,← hσ,val_aut,val_aut,(D.root_iff.mp (fib_eval j)).2,(D.root_iff.mp (fib_eval i)).2]

theorem invert {i j : D.Fib a} {c : ℂ} (h : c = i.val * j.val) (hc : c ∈ K)
    {z : ℂ} (hz : ‖z‖ = 1) : D.val (c/z) = D.val z := by
  by_cases hg : Gen z
  · exact T.generic_invert h hc hg
  have hk : z ∈ K := not_not.mp hg
  let u (n : ℕ) : ℂ := (a:ℂ) / (n+1 : ℂ) + z
  have hu (n : ℕ) : Gen (u n) := by
    apply Gen.add _ hk
    intro ha
    have he : ((n:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply T.gen
    have hm := K.mul_mem ha (K.add_mem (K.natCast_mem n) K.one_mem)
    rwa [div_mul_cancel₀ _ he] at hm
  have ht : Tendsto u atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ => (a:ℂ) / (n + 1 : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((tendsto_const_div_atTop_nhds_zero_nat (a : ℂ)).comp
        (tendsto_add_atTop_nat 1))
    simpa using h0.add_const z
  have ho : ‖c/z‖ = 1 := by rw [h,norm_div,norm_mul,T.hu,T.hu,hz,one_mul,div_one]
  have h0 := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hz];exact one_ne_zero)
  exact tendsto_nhds_unique ((D.contVal ho).tendsto.comp (tendsto_const_nhds.div ht h0))
    (((D.contVal hz).tendsto.comp ht).congr' (Eventually.of_forall fun n =>
      (T.generic_invert h hc (hu n)).symm))

end Case
end MapData

end Grid
end

/- ## A symmetry exchanging pairs of roots contradicts the phase bound -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData

structure Mirror (D : MapData) (a : ℝ) where
  g : D.Fib a → D.Fib a
  c : ℂ
  alg : c ∈ K
  rel : ∀ i, i.val * (g i).val = c
  inv : Function.Involutive g
  free : ∀ i, g i ≠ i

variable {D : MapData} {a : ℝ}

namespace Case
variable (T : D.Case a)
include T

theorem mirror (i j : D.Fib a) (h : i.val * j.val ∈ K) : Nonempty (D.Mirror a) := by
  let c := i.val * j.val
  have ex (u : D.Fib a) : ∃ v : D.Fib a, u.val * v.val = c := by
    obtain ⟨σ,hσ,he⟩ := D.move_root T.gen (fib_eval i) (fib_eval u)
    refine ⟨perm σ hσ j,?_⟩
    change u.val * σ j.val = c
    rw [← he,← map_mul,fixedK h]
  choose g hg using ex
  refine ⟨⟨g,c,h,hg,?_,?_⟩⟩
  · intro k
    apply Subtype.ext
    apply mul_left_cancel₀ (fib_gen T.gen (g k)).ne
    exact (hg (g k)).trans ((hg k).symm.trans (mul_comm _ _))
  · intro k hk
    obtain ⟨σ,hσ⟩ := move (fib_gen T.gen k) ((fib_gen T.gen k).add K.one_mem)
    have he := hg k
    rw [hk] at he
    have eq := congrArg σ he
    rw [map_mul,hσ,fixedK h] at eq
    have he' : k.val = -(1:ℂ)/2 := by linear_combination (eq - he) / 2
    exact fib_gen T.gen k (he'.symm ▸ K.div_mem (K.neg_mem K.one_mem)
      (show (2:ℂ) ∈ K by simp))

theorem positive_impossible (M : D.Mirror a) (he : D.pref = 1) : False := by
  classical
  let P (v : Option (D.Fib a) → ℝ) := moves (D.tone T.gen) v ∧ v none = 0 ∧
    ∀ j, v (some j) + v (some (M.g j)) = 0
  have h0 : P 0 := ⟨moves.zero _,rfl,by simp⟩
  have hadd (v w) (hv : P v) (hw : P w) (c : ℝ) :
      P (v + fun i => c*w i) := by
    refine ⟨hv.1.add (hw.1.mul c),by simp [hv.2.1,hw.2.1],fun j => ?_⟩
    simp only [Pi.add_apply]
    linear_combination hv.2.2 j + c * hw.2.2 j
  have halg : D.coeff ∈ K :=
    K.div_mem (K.mul_mem (D.hp.coeff _) (by exact pow_mem (K.neg_mem K.one_mem) D.d)) D.base_K
  have hlog (σ : Aut) : P (fun k => Real.log ‖σ (D.tone T.gen k : ℂ)‖) := by
    refine ⟨moves.log _ _,?_,fun j => ?_⟩
    · dsimp only
      rw [T.tone_none,fixedK halg,T.norm_coeff,Real.log_one]
    dsimp only
    rw [tone_unit T.gen (T.hu j), tone_unit T.gen (T.hu (M.g j))]
    have hn (i : D.Fib a) : ‖σ i.val‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero_iff _ σ.injective).mpr (fib_gen T.gen i).ne)
    rw [← Real.log_mul (hn j) (hn (M.g j)),← norm_mul,← map_mul,M.rel,
      fixedK M.alg,← M.rel j,norm_mul,T.hu,T.hu,mul_one,Real.log_one]
  let S := Finset.univ.image (some : D.Fib a → Option (D.Fib a))
  have hh (k) (hk : k ∈ S) : ∃ v, P v ∧ v k ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨σ,hσ⟩ := logShift (fib_gen T.gen i) (T.hu i)
    refine ⟨_,hlog σ,?_⟩
    rw [tone_unit T.gen (T.hu i)]
    exact hσ.ne'
  obtain ⟨v,hv,hs⟩ := simultaneous_move P h0 hadd S hh
  let Y (i : D.Fib a) := (Circle.exp (v (some i)) : ℂ)
  have hy (i : D.Fib a) : ‖Y i‖ = 1 := Circle.norm_coe _
  have hne (i : D.Fib a) : Y i ≠ 1 := fun eq =>
    hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (Subtype.ext eq)
  have hpos (n : ℕ) : (∏ i, (1 - Y i ^ n)) = (‖∏ i, (1-Y i ^ n)‖ : ℂ) := by
    refine conj_prod M.g M.inv _ ?_ (fun i hi => (M.free i hi).elim)
    intro i
    have hx : v (some (M.g i)) = -v (some i) := by linarith [hv.2.2 i]
    simp only [Y,hx,Circle.exp_neg,Circle.coe_inv_eq_conj,map_sub,map_one,map_pow]
  have : Nonempty (D.Fib a) := ⟨T.root⟩
  obtain ⟨n,hn⟩ := some_large Y hy hne hpos
  apply hn.not_ge
  have hu := T.bound_shift (hv.1.mul (n : ℝ)) (by simp [hv.2.1])
  simpa only [he,one_mul,Circle.exp_natCast_mul,Circle.coe_pow,Y] using! hu

end Case
end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData.Case

variable {D : MapData} {a : ℝ} (T : D.Case a) (M : D.Mirror a)
include T M

theorem roots_paired {r : D.Fib a → ℝ → ℂ}
    (hr : ∀ i, Tendsto (r i) (𝓝 a) (𝓝 i.val))
    (he : ∀ᶠ t : ℝ in 𝓝 a,
        (∀ z, (D.A t).eval z = D.lead t * ∏ i, (z - r i t)) ∧ (∀ i, ‖r i t‖ = 1)) :
    ∀ᶠ t : ℝ in 𝓝 a, ∀ i, r i t * r (M.g i) t = M.c := by
  refine eventually_all.mpr fun i => ?_
  have hc : ‖M.c‖ = 1 := by rw [← M.rel i,norm_mul,T.hu,T.hu,one_mul]
  have hlim : Tendsto (fun t => M.c / r i t) (𝓝 a) (𝓝 (M.g i).val) := by
    have h := tendsto_const_nhds (x := M.c) |>.div (hr i) (fib_gen T.gen i).ne
    rwa [← M.rel i,mul_div_cancel_left₀ _ (fib_gen T.gen i).ne,M.rel] at h
  have hs : ∀ᶠ t : ℝ in 𝓝 a, ∀ j, M.c / r i t = r j t → M.g i = j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hh : M.g i = j
    · exact Eventually.of_forall fun _ _ => hh
    have hg := (hlim.sub (hr j)).eventually_ne (sub_ne_zero.mpr (mt Subtype.ext hh))
    exact hg.mono fun _ hn eq => (hn (sub_eq_zero.mpr eq)).elim
  filter_upwards [he,hs,D.lead_cont.continuousAt.eventually_ne (D.lead_ne T.gen)]
    with t ht hst hd
  have hv : D.val (r i t) = t := (D.root_iff.mp (by
    rw [ht.1]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)))).2
  have hz : (D.A t).eval (M.c / r i t) = 0 :=
    D.root_iff.mpr ⟨D.hden _ (by rw [norm_div,hc,ht.2,div_one]),
      (T.invert (M.rel i).symm M.alg (ht.2 i)).trans hv⟩
  rw [ht.1] at hz
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hd)
  have hx := sub_eq_zero.mp hj
  rw [hst j hx,← hx,mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [ht.2];exact one_ne_zero))]

theorem pref_one : D.pref = 1 := by
  obtain ⟨ξ,x,hξ,hx,hsol⟩ := T.chosen.orders
  obtain ⟨r,hr,he⟩ := label T.real T.gen
  have he' := he.mono (fun t h => And.intro h.1 (show ∀ i, ‖r i t‖ = 1 from
    fun i => h.2 i (T.hu i)))
  have hp := T.roots_paired M hr he'
  obtain ⟨l,hl,hl',hm⟩ := powerReturn 0
  have hc : ‖M.c‖ = 1 := by rw [← M.rel T.root,norm_mul,T.hu,T.hu,one_mul]
  let u (n : ℕ) (i : D.Fib a) := r i (x n) ^ n
  have hmem : ∀ᶠ n in l, ∀ i, u n i ∈ Metric.sphere (0 : ℂ) 1 := by
    filter_upwards [(hx.eventually he').filter_mono hl'] with n hn i
    rw [mem_sphere_zero_iff_norm]
    simp only [u,norm_pow,hn.2,one_pow]
  have hcomp : IsCompact {z : D.Fib a → ℂ | ∀ i, z i ∈ Metric.sphere 0 1} :=
    isCompact_pi_infinite (fun _ => isCompact_sphere _ _)
  obtain ⟨y,hy,hy'⟩ := hcomp.exists_mapClusterPt (u := u)
    (le_principal_iff.mpr (mem_map.mpr hmem))
  rw [MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff] at hy'
  let L := comap u (𝓝 y) ⊓ l
  have hL : L.NeBot := hy'
  have ht : Tendsto u L (𝓝 y) := tendsto_iff_comap.mpr inf_le_left
  have htop : L ≤ atTop := inf_le_right.trans hl'
  have hpow (z : ℂ) (hz : ‖z‖ = 1) : Tendsto (fun n : ℕ => z ^ n) L (𝓝 1) := by
    simpa only [pow_zero] using (hm z hz).mono_left (show L ≤ l from inf_le_right)
  have hprod (i : D.Fib a) : y i * y (M.g i) = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_pi_nhds.mp ht i).mul (tendsto_pi_nhds.mp ht (M.g i))) (hpow M.c hc) ?_
    filter_upwards [(hx.eventually hp).filter_mono htop] with n hn
    simp only [u,← mul_pow,hn i]
  let Q := ∏ i, (1-y i)
  have hQ : Q = (‖Q‖ : ℂ) := by
    refine conj_prod M.g M.inv _ ?_ (fun i h => (M.free i h).elim)
    intro i
    rw [map_sub,map_one,eq_inv_of_mul_eq_one_right (hprod i)]
    exact congrArg (1 - ·) (Circle.coe_inv_eq_conj ⟨y i,hy i⟩)
  have hv : Tendsto (fun n => ∏ i, (1 - u n i)) L (𝓝 Q) :=
    tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (tendsto_pi_nhds.mp ht i)
  have hb := (tendsto_tailProd D.pole_off).mono_left htop
  have hlmt := ((tendsto_const_nhds (x := D.pref)).mul (hpow D.coeff T.norm_coeff)).mul
    (hv.div hb one_ne_zero)
  rw [mul_one,div_one] at hlmt
  have hfinal : D.pref * Q = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq hlmt tendsto_const_nhds ?_
    filter_upwards [(hx.eventually he').filter_mono htop,
      (eventually_gt_atTop 0).filter_mono htop] with n hn hpos
    have hs := hsol n hpos
    rw [D.sample_fact hpos (hξ n hpos) _ _ _ hn.1,T.eps_eq _ hn.2,
      show lambda (D.lead (x n)) (fun i => r i (x n)) / D.base = D.coeff from
        T.scale_eq _ _ hn.2] at hs
    simpa only [tailProd,inner,hn.2,lt_self_iff_false,if_false] using! hs
  have heps : ‖D.pref‖ = 1 := by simp [pref,norm_pow,norm_eps]
  have hh := congrArg norm hfinal
  rw [norm_mul,heps,one_mul,norm_one] at hh
  rwa [hQ,hh,Complex.ofReal_one,mul_one] at hfinal

theorem no_mirror : False := T.positive_impossible M (T.pref_one M)

end MapData.Case

end Grid
end

/- ## All fibers above the range on the circle -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open Set
open scoped Interval

namespace MapData

def values (D : MapData) := Set.range (fun z : Circle => (D.val z).re)

variable {D : MapData} {a : ℝ}
theorem val_cont (D : MapData) : Continuous (fun z : Circle => (D.val z).re) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact Complex.continuous_re.continuousAt.comp ((D.contVal (Circle.norm_coe z)).comp
    continuous_subtype_val.continuousAt)

theorem attained_iff (h : D.RealOn) {x : ℝ} : D.attained x ↔ x ∈ D.values := by
  constructor
  · rintro ⟨z,hz,hv⟩
    exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr hz⟩, (congrArg Complex.re hv).trans (Complex.ofReal_re _)⟩
  rintro ⟨z,rfl⟩
  exact ⟨z,Circle.norm_coe z,(D.real_val h (Circle.norm_coe z)).symm⟩

theorem val_mem (D : MapData) {z : ℂ} (hz : ‖z‖ = 1) : (D.val z).re ∈ D.values :=
  ⟨⟨z,mem_sphere_zero_iff_norm.mpr hz⟩,rfl⟩

theorem fib_of_val {x : ℝ} {z : ℂ} (hz : D.q.eval z ≠ 0) (hv : D.val z = x) :
    ∃ i : D.Fib x, i.val = z :=
  ⟨⟨z,Multiset.mem_toFinset.mpr ((mem_roots (D.A0 _)).mpr
    (D.root_iff.mpr ⟨hz,hv⟩))⟩,rfl⟩

namespace Case
variable (T : D.Case a)
include T

theorem at_mem : a ∈ D.values :=
  (attained_iff T.real).mp ⟨T.root.val,T.hu T.root,(D.root_iff.mp (fib_eval T.root)).2⟩

theorem full_degree (x : ℂ) : D.lead x ≠ 0 := by
  rw [T.leading,← T.leading a]
  exact D.lead_ne T.gen

theorem all_generic {b : ℝ} (hb : Gen (b:ℂ)) (hm : b ∈ D.values)
    (j : D.Fib b) : ‖j.val‖ = 1 := by
  obtain ⟨z,hz,hv⟩ := (attained_iff T.real).mpr hm
  obtain ⟨i,rfl⟩ := fib_of_val (D.hden z hz) hv
  have hle : 1 ≤ D.growth b := by
    rw [growth,norm_div,le_div_iff₀ (norm_pos_iff.mpr D.base_ne),norm_lambda,
      T.leading,(flat_coeff T.gen T.hg T.hu).2.2]
    exact (one_mul _).le.trans (by
      have hp : 1 ≤ ∏ i : D.Fib b, max 1 ‖i.val‖ :=
        Finset.one_le_prod (fun _ _ => le_max_left ..)
      exact le_mul_of_one_le_right (norm_nonneg _) hp)
  rcases hle.eq_or_lt with h|h
  · exact rigid hb h.symm i hz j
  obtain ⟨k,hk⟩ := T.toTests.stationary hb h hz
  obtain ⟨σ,hσ⟩ := move hb T.gen
  have liftRoot (u : D.Fib b) : ∃ w : D.Fib a, w.val = σ u.val := by
    refine ⟨⟨_,Multiset.mem_toFinset.mpr ((mem_roots (D.A0 _)).mpr ?_)⟩,rfl⟩
    rw [← hσ]
    exact D.root_aut σ (fib_eval u)
  obtain ⟨u,hu⟩ := liftRoot i
  obtain ⟨v,hv⟩ := liftRoot k
  have hc : u.val * v.val ∈ K := by
    rw [hu,hv,hk,map_inv₀,mul_inv_cancel₀ ((fib_gen hb i).aut σ).ne]
    exact K.one_mem
  exact (T.no_mirror (T.mirror u v hc).some).elim

theorem all_values {b : ℝ} (hm : b ∈ D.values) {z : ℂ} (hz : (D.A b).eval z = 0) :
    ‖z‖ = 1 := by
  have he {x : ℝ} (hx : Gen (x:ℂ)) (hw : x ∈ D.values)
      {u : ℂ} (hu : u ∈ (D.A x).roots) : ‖u‖ = 1 :=
    T.all_generic hx hw ⟨u,Multiset.mem_toFinset.mpr hu⟩
  by_cases hg : Gen (b:ℂ)
  · exact he hg hm ((mem_roots (D.A0 _)).mpr hz)
  have hk : (b:ℂ) ∈ K := not_not.mp hg
  let w (n : ℕ) : ℝ := (a-b)/n + b
  have hw : Tendsto w atTop (𝓝 b) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (a-b)).add_const b
  have hgen (n : ℕ) (hn : 0 < n) : Gen (w n : ℂ) := by
    intro hh
    apply T.gen
    simp only [w,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_natCast] at hh
    have h := K.add_mem (K.mul_mem (K.sub_mem hh hk) (K.natCast_mem n)) hk
    rwa [add_sub_cancel_right,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
      sub_add_cancel] at h
  have hm' (n : ℕ) (hn : 0 < n) : w n ∈ D.values := by
    have hord : D.values.OrdConnected := (isPreconnected_range D.val_cont).ordConnected
    apply hord.uIcc_subset hm T.at_mem
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold w
    rcases le_total b a with hab|hab
    · refine mem_uIcc_of_le (by linarith [div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg (α := ℝ) n)]) ?_
      linarith [div_le_self (sub_nonneg.mpr hab) hn']
    · refine mem_uIcc_of_ge ?_ ?_
      · have h := div_le_self (sub_nonneg.mpr hab) hn'
        rw [← neg_sub a b,neg_div] at h
        linarith
      · linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨r,hr,hs⟩ := D.near (T.full_degree b) hz
  refine tendsto_nhds_unique_of_eventuallyEq (hr.comp hw).norm tendsto_const_nhds ?_
  filter_upwards [hw.eventually hs,eventually_gt_atTop 0] with n hn hp
  exact he (hgen n hp) (hm' n hp) hn

theorem endpoints :
    ∃ l u : ℝ, l ∈ D.values ∧ u ∈ D.values ∧ l < u ∧ D.values ⊆ Icc l u := by
  have hc : IsCompact D.values := isCompact_range D.val_cont
  obtain ⟨l,hl,hmin⟩ := hc.exists_isMinOn ⟨a,T.at_mem⟩ continuous_id.continuousOn
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn ⟨a,T.at_mem⟩ continuous_id.continuousOn
  have hsub : D.values ⊆ Icc l u := fun _ hx => ⟨hmin hx,hmax hx⟩
  refine ⟨l,u,hl,hu,lt_of_le_of_ne (hsub hl).2 ?_,hsub⟩
  intro e
  have he : a = (D.val 1).re := by
    have ha := hsub T.at_mem
    have h1 := hsub (D.val_mem norm_one)
    exact le_antisymm (ha.2.trans (e.symm.le.trans h1.1)) (h1.2.trans (e.symm.le.trans ha.1))
  exact fixed_avoid (D := D) T.gen 1 norm_one (map_one _)
    ((congrArg Complex.ofReal he).trans (D.real_val T.real norm_one))

end Case
end MapData

end Grid
end

/- ## Even multiplicity at both extreme values -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData

variable {D : MapData} {a b : ℝ}

def edge (D : MapData) (b : ℝ) :=
  b ∈ D.values ∧ ( (∀ x ∈ D.values, b ≤ x) ∨ (∀ x ∈ D.values, x ≤ b) )

theorem edge_even (h : D.RealOn) (hb : D.edge b) {z : ℂ} (hz : ‖z‖ = 1) :
    Even (rootMultiplicity z (D.A b)) := by
  let m := rootMultiplicity z (D.A b)
  let H := D.A b /ₘ (X - C z)^m
  let u (t : ℝ) := z * (Circle.exp t : ℂ)
  let R (t : ℝ) := -(z^m * H.eval (u t) / D.q.eval (u t))
  let F (t : ℝ) := D.val (u t) - b
  have hn (t : ℝ) : ‖u t‖ = 1 := by simp [u,hz]
  have he (t : ℝ) : F t = R t * ((Circle.exp t : ℂ) - 1)^m := by
    have hp : (u t-z)^m * H.eval (u t) = D.p.eval (u t) + b * D.q.eval (u t) := by
      rw [← evalA,← pow_mul_divByMonic_rootMultiplicity_eq (D.A b) z,
        eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    rw [show u t-z = z*((Circle.exp t : ℂ)-1) by simp [u,mul_sub],mul_pow] at hp
    dsimp only [F,R,val]
    have hq := D.hden _ (hn t)
    field_simp
    linear_combination hp
  have hz0 := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hz]; exact one_ne_zero)
  have h0 : R 0 ≠ 0 := by
    have hs : u 0 = z := by simp [u]
    unfold R
    rw [hs]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hz0)
      (eval_divByMonic_pow_rootMultiplicity_ne_zero _ (D.A0 _))) (D.hden z hz))
  have hc : Continuous R := by
    have hu : Continuous u := by unfold u; fun_prop
    exact (Continuous.div (continuous_const.mul (H.continuous.comp hu))
      (D.q.continuous.comp hu) (fun t => D.hden _ (hn t))).neg
  by_contra ho
  have hm : Odd m := Nat.not_even_iff_odd.mp ho
  let Q (t : ℝ) := (-(Circle.exp t : ℂ))^m * R t / R (-t)
  have hq : ContinuousAt Q 0 := by
    unfold Q
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h0)
  have hlt : (Q 0).re < 0 := by simp [Q,hm.neg_one_pow,h0]
  have hs : ∀ᶠ t : ℝ in 𝓝[≠] 0, Circle.exp (-t) ≠ 1 := by
    simpa only [mul_neg_one] using small_angle (w := -1) (by norm_num)
  obtain ⟨t,ht,hr,hx⟩ := (hs.and ((((hc.comp continuous_neg).continuousAt.eventually_ne
    (show R (-0) ≠ 0 by simpa using h0)).and
    ((Complex.continuous_re.continuousAt.comp hq).eventually
      (gt_mem_nhds hlt))).filter_mono nhdsWithin_le_nhds)).exists
  have hf : F (-t) ≠ 0 := by
    rw [he]
    exact mul_ne_zero hr (pow_ne_zero _ (sub_ne_zero.mpr (fun h1 => ht (Subtype.ext h1))))
  have heq : F t = Q t * F (-t) := by
    rw [he,he]
    change R (-t) ≠ 0 at hr
    unfold Q
    rw [← mul_assoc,div_mul_cancel₀ _ hr,mul_comm _ (R t),mul_assoc,← mul_pow,
      Circle.exp_neg,Circle.coe_inv]
    congr 2
    field_simp [Circle.coe_ne_zero]
    ring
  let w (s : ℝ) := (D.val (u s)).re - b
  have hw (s : ℝ) : (w s : ℂ) = F s := by
    simp only [w,F,Complex.ofReal_sub,D.real_val h (hn s)]
  have hw0 : w (-t) ≠ 0 := fun e => hf (by rw [← hw,e,Complex.ofReal_zero])
  rw [← hw,← hw] at heq
  have hwq := congrArg Complex.re heq
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] at hwq
  have hp : 0 ≤ w t * w (-t) := by
    rcases hb.2 with l|r
    · exact mul_nonneg (sub_nonneg.mpr (l _ (D.val_mem (hn _))))
        (sub_nonneg.mpr (l _ (D.val_mem (hn _))))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (r _ (D.val_mem (hn _))))
      (sub_nonpos.mpr (r _ (D.val_mem (hn _))))
  rw [hwq,mul_assoc,← sq] at hp
  exact (mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero hw0)).not_ge hp

end MapData

end Grid
end

/- ## Monic square roots of the two endpoint polynomials -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData
variable {D : MapData} {a b : ℝ}

structure Half (D : MapData) (b : ℝ) where
  P : ℂ[X]
  monic : P.Monic
  rat : RatP P
  eq : D.A b = C (D.p.coeff D.d) * P^2
  unit : ∀ z ∈ P.roots, ‖z‖ = 1
  deg : P.natDegree * 2 = D.d

namespace Case
variable (T : D.Case a)
include T

theorem leading_ne : D.p.coeff D.d ≠ 0 := T.leading a ▸ T.full_degree a

theorem edgeK (hb : D.edge b) : (b:ℂ) ∈ K := by
  by_contra hg
  obtain ⟨z,hz,hv⟩ := (attained_iff T.real).mpr hb.1
  have hz' := (mem_roots (D.A0 _)).mpr (D.root_iff.mpr ⟨D.hden z hz,hv⟩)
  have he := edge_even T.real hb hz
  rw [← count_roots,Multiset.count_eq_one_of_mem (D.simple hg) hz'] at he
  exact Nat.not_even_one he

theorem half (hb : D.edge b) : Nonempty (D.Half b) := by
  classical
  let Q := D.A b
  let P := ∏ z ∈ Q.roots.toFinset, (X - C z)^(rootMultiplicity z Q / 2)
  have hu (z : ℂ) (hz : z ∈ Q.roots.toFinset) : ‖z‖ = 1 :=
    T.all_values hb.1 ((mem_roots (D.A0 _)).mp (Multiset.mem_toFinset.mp hz))
  have he : D.A b = C (D.p.coeff D.d) * P^2 := by
    have hh := (IsAlgClosed.splits Q).eq_prod_roots
    rw [prod_multiset_root_eq_finset_root,(D.deg_eq (T.full_degree b)).2,T.leading] at hh
    refine hh.trans (congrArg (C (D.p.coeff D.d) * ·) ?_)
    unfold P
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro z hz
    rw [← pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp (edge_even T.real hb (hu z hz)))]
  have hm : P.Monic := monic_prod_of_monic _ _ fun z _ => (monic_X_sub_C z).pow _
  refine ⟨P,hm,?_,he,?_,?_⟩
  · intro σ
    have hQ : RatP Q := by
      intro τ
      simp only [Q,A,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,D.hp τ,D.hq τ]
      rw [show τ.toRingEquiv.toRingHom (b:ℂ) = (b:ℂ) from fixedK (T.edgeK hb) τ]
    unfold P
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro z hz
    have hk : z ∈ K := by
      by_contra hg
      exact D.A0 b (hQ.vanish hg ((mem_roots (D.A0 _)).mp (Multiset.mem_toFinset.mp hz)))
    rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      show σ.toRingEquiv.toRingHom z = z from fixedK hk σ]
  · intro z hz
    apply T.all_values hb.1
    have hz' : P.eval z = 0 := (mem_roots hm.ne_zero).mp hz
    simp [he,hz']
  · have hd := (D.deg_eq (T.full_degree b)).1
    rw [he,natDegree_C_mul T.leading_ne,natDegree_pow] at hd
    simpa [Nat.mul_comm] using hd

end Case

namespace Half
variable (U : D.Half b)

theorem eval_zero : U.P.eval 0 ≠ 0 := by
  intro h
  simpa using U.unit _ ((mem_roots U.monic.ne_zero).mpr h)

end Half
end MapData

end Grid
end

/- ## A normalized ratio of the square roots labels the generic fiber by signs -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData
variable {D : MapData} {a b : ℝ}

structure Signs (D : MapData) (a : ℝ) where
  w : ℂ
  im : conj w = -w
  δ : D.Fib a → ℝ
  pm : ∀ i, δ i = 1 ∨ δ i = -1
  small : ∀ (l : Filter ℕ) (σ : ℕ → Aut) (i : D.Fib a),
    Tendsto (fun n => ‖σ n i.val‖) l (𝓝 0) →
    Tendsto (fun n => σ n w) l (𝓝 (δ i : ℂ))

theorem Half.fib_sq (U : D.Half b) (i : D.Fib a) :
    D.p.coeff D.d * U.P.eval i.val ^ 2 = ((b:ℂ) - a) * D.q.eval i.val := by
  have h := congrArg (eval i.val) U.eq
  rw [evalA,eval_mul,eval_C,eval_pow] at h
  have h' := fib_eval i
  rw [evalA] at h'
  linear_combination h' - h

theorem Case.signs (T : D.Case a) : Nonempty (D.Signs a) := by
  obtain ⟨l,u,hl,hu,_,hb⟩ := T.endpoints
  have hL : D.edge l := ⟨hl,Or.inl fun _ hx => (hb hx).1⟩
  have hU : D.edge u := ⟨hu,Or.inr fun _ hx => (hb hx).2⟩
  have hla := lt_of_le_of_ne (hb T.at_mem).1 (fun h => T.gen (h ▸ T.edgeK hL))
  have hau := lt_of_le_of_ne (hb T.at_mem).2 (fun h => T.gen (h.symm ▸ T.edgeK hU))
  obtain ⟨A⟩ := T.half hL
  obtain ⟨B⟩ := T.half hU
  let f (z : ℂ) := A.P.eval z / B.P.eval z
  have h0 : f 0 ^ 2 = 1 := by
    have he : (D.A l).eval 0 = (D.A u).eval 0 := by
      rw [evalA,evalA,← coeff_zero_eq_eval_zero D.q,T.zeroPole,mul_zero,mul_zero]
    rw [A.eq,B.eq,eval_mul,eval_C,eval_pow,eval_mul,eval_C,eval_pow] at he
    unfold f
    rw [div_pow,mul_left_cancel₀ T.leading_ne he,
      div_self (pow_ne_zero _ B.eval_zero)]
  have hf (i : D.Fib a) : f i.val ^ 2 = (((l-a)/(u-a) : ℝ) : ℂ) := by
    unfold f
    rw [div_pow,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_sub,
      ← mul_div_mul_left _ _ T.leading_ne,A.fib_sq i,B.fib_sq i,mul_div_mul_right _ _ (D.clear (fib_eval i))]
  let g (z : ℂ) := f z / f 0
  have hg (i : D.Fib a) : g i.val ^ 2 = (((l-a)/(u-a) : ℝ) : ℂ) := by
    rw [show g i.val = f i.val / f 0 from rfl,div_pow,hf i,h0,div_one]
  let w := g T.root.val
  have him : conj w = -w := by
    have he : conj w ^ 2 = w ^ 2 := by
      unfold w
      rw [← map_pow,hg,Complex.conj_ofReal]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · have hreal := Complex.conj_eq_iff_re.mp h
      have hw : w.re ^ 2 = (l-a)/(u-a) := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_pow,hreal]
        exact hg _
      exact ((div_neg_of_neg_of_pos (sub_neg.mpr hla) (sub_pos.mpr hau)).not_ge
        (hw ▸ sq_nonneg _)).elim
    exact h
  have step (i : D.Fib a) : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ w = d * g i.val := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hg T.root).trans (hg i).symm) with e|e
    · exact ⟨1,Or.inl rfl,by simpa [w] using e⟩
    exact ⟨-1,Or.inr rfl,by simpa [w] using e⟩
  choose δ hpm he using step
  refine ⟨w,him,δ,hpm,?_⟩
  intro L σ i hs
  have hne : f 0 ≠ 0 := div_ne_zero A.eval_zero B.eval_zero
  have hz := tendsto_zero_iff_norm_tendsto_zero.mpr hs
  have hcont : ContinuousAt g 0 :=
    (A.P.continuous.continuousAt.div B.P.continuous.continuousAt B.eval_zero).div_const _
  have hf0 : g 0 = 1 := div_self hne
  have ht := (hcont.tendsto.comp hz).const_mul (δ i : ℂ)
  rw [hf0,mul_one] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hk : σ n (δ i : ℂ) = δ i := by rcases hpm i with h|h <;> simp [h]
  simp only [Function.comp_apply,he i,map_mul,hk,g,f,map_div₀,A.rat.eval_map,
    B.rat.eval_map,map_zero]

end MapData

end Grid
end

/- ## Logarithmic asymptotics at the pole at zero -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

theorem log_trichotomy (L : Ultrafilter ℕ) (f : ℕ → ℝ) :
    Tendsto f L atBot ∨ Tendsto f L atTop ∨ ∃ c, Tendsto f L (𝓝 c) := by
  by_cases hl : Tendsto f L atBot
  · exact Or.inl hl
  by_cases hu : Tendsto f L atTop
  · exact Or.inr (Or.inl hu)
  rw [tendsto_atBot] at hl
  rw [tendsto_atTop] at hu
  obtain ⟨l,hl⟩ := not_forall.mp hl
  obtain ⟨u,hu⟩ := not_forall.mp hu
  have hI : Set.Icc l u ∈ Ultrafilter.map f L := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [Ultrafilter.eventually_not.mpr hl, Ultrafilter.eventually_not.mpr hu]
      with n hn hm using ⟨le_of_not_ge hn,le_of_not_ge hm⟩
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hI
  exact Or.inr (Or.inr ⟨c,hc⟩)

def logAbs (σ : Aut) (z : ℂ) := Real.log ‖σ z‖

namespace MapData
variable {D : MapData} {a : ℝ} {L : Filter ℕ} {σ : ℕ → Aut}

def order0 (D : MapData) := rootMultiplicity 0 D.q

theorem Case.order_pos (T : D.Case a) : 0 < (D.order0 : ℝ) := by
  apply Nat.cast_pos.mpr
  exact (rootMultiplicity_pos D.q0).mpr (by rw [IsRoot,← coeff_zero_eq_eval_zero,T.zeroPole])

theorem Case.log_small (T : D.Case a) (i : D.Fib a)
    (h : Tendsto (fun n => logAbs (σ n) i.val) L atBot) :
    Tendsto (fun n => logAbs (σ n) a) L atTop ∧
    ∃ c, Tendsto (fun n => D.order0 * logAbs (σ n) i.val + logAbs (σ n) a) L (𝓝 c) := by
  let R := D.q /ₘ (X - C 0)^D.order0
  have he (z : ℂ) : z^D.order0 * R.eval z = D.q.eval z := by
    have H := congrArg (eval z) (pow_mul_divByMonic_rootMultiplicity_eq D.q 0)
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_zero] at H
    exact H
  have hR : R.eval 0 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero _ D.q0
  have hp : D.p.eval 0 ≠ 0 := by
    intro e
    exact D.clear (t := 0) (z := 0) (by rw [evalA,e,zero_mul,add_zero])
      (by rw [← coeff_zero_eq_eval_zero,T.zeroPole])
  have hs : Tendsto (fun n => σ n i.val) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (Real.tendsto_exp_atBot.comp h).congr' (Eventually.of_forall fun n => ?_)
    exact Real.exp_log (norm_pos_iff.mpr ((fib_gen T.gen i).aut (σ n)).ne)
  have hc := ((D.p.continuous.continuousAt.div R.continuous.continuousAt hR).tendsto.comp hs).norm.log
    (norm_ne_zero_iff.mpr (div_ne_zero hp hR))
  have H : Tendsto (fun n => D.order0 * logAbs (σ n) i.val + logAbs (σ n) a)
      L (𝓝 (Real.log ‖D.p.eval 0 / R.eval 0‖)) := by
    refine hc.congr' (Eventually.of_forall fun n => ?_)
    have hz := ((fib_gen T.gen i).aut (σ n)).ne
    have ha := (T.gen.aut (σ n)).ne
    have hd := D.clear (D.root_aut (σ n) (fib_eval i))
    have heq : D.p.eval (σ n i.val) / R.eval (σ n i.val) =
        -((σ n i.val)^D.order0 * σ n a) := by
      have hn : R.eval (σ n i.val) ≠ 0 := by
        intro e
        exact hd (by rw [← he,e,mul_zero])
      rw [div_eq_iff hn]
      have ht := D.root_aut (σ n) (fib_eval i)
      rw [evalA,← he] at ht
      linear_combination ht
    change Real.log ‖D.p.eval (σ n i.val) / R.eval (σ n i.val)‖ = _
    rw [heq,norm_neg,norm_mul,norm_pow,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
      (norm_ne_zero_iff.mpr ha),Real.log_pow]
    rfl
  refine ⟨?_,_,H⟩
  have ht := H.add_atTop (tendsto_neg_atBot_atTop.comp (h.const_mul_atBot T.order_pos))
  exact ht.congr' (Eventually.of_forall fun n => by simp [add_comm])

end MapData

end Grid
end

/- ## Recording which conjugates approach zero or infinity -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData
variable {D : MapData} {a : ℝ} {L : Filter ℕ} {σ : ℕ → Aut}

def isBit (L : Filter ℕ) (σ : ℕ → Aut) (z : ℂ) (b : Bool) :=
  if b then Tendsto (fun n => logAbs (σ n) z) L atBot ∨
    Tendsto (fun n => logAbs (σ n) z) L atTop
  else ∃ c, Tendsto (fun n => logAbs (σ n) z) L (𝓝 c)

def row (b : D.Fib a → Bool) :=
  ∃ (L : Filter ℕ) (_ : L.NeBot) (σ : ℕ → Aut), ∀ i, isBit L σ i.val (b i)

theorem bits (σ : ℕ → Aut) :
    ∃ b : D.Fib a → Bool, ∀ i, isBit (Ultrafilter.of (atTop : Filter ℕ)) σ i.val (b i) := by
  apply Classical.axiomOfChoice
  intro i
  rcases log_trichotomy (Ultrafilter.of atTop) (fun n => logAbs (σ n) i.val)
    with hs|hs|hs
  · exact ⟨true,Or.inl hs⟩
  · exact ⟨true,Or.inr hs⟩
  · exact ⟨false,hs⟩

theorem row_perm {b : D.Fib a → Bool} (hb : row b) (τ : Aut) (hτ : τ a = a) :
    row (b ∘ perm τ hτ) := by
  obtain ⟨l,hl,s,h⟩ := hb
  exact ⟨l,hl,fun n => τ.trans (s n),fun i => h (perm τ hτ i)⟩

def bitVal (b : Bool) : ℝ := if b then 1 else 0

namespace Case
variable (T : D.Case a) (S : D.Signs a)
include T S

theorem end_limits (i : D.Fib a) (h : isBit L σ i.val true) :
    Tendsto (fun n => logAbs (σ n) a) L atTop ∧
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ Tendsto (fun n => σ n S.w) L (𝓝 (e:ℂ)) ∧
      ∃ c, Tendsto (fun n => D.order0 * logAbs (σ n) i.val +
        e * S.δ i * logAbs (σ n) a) L (𝓝 c) := by
  have hs (τ : ℕ → Aut) (hs' : Tendsto (fun n => logAbs (τ n) i.val) L atBot) :
      Tendsto (fun n => τ n S.w) L (𝓝 (S.δ i : ℂ)) := by
    apply S.small _ τ i
    exact (Real.tendsto_exp_atBot.comp hs').congr' (Eventually.of_forall fun n =>
      Real.exp_log (norm_pos_iff.mpr ((fib_gen T.gen i).aut (τ n)).ne))
  have hδ : S.δ i * S.δ i = 1 := by rcases S.pm i with h|h <;> simp [h]
  rcases h with h|h
  · obtain ⟨ht,hc⟩ := T.log_small i h
    exact ⟨ht,S.δ i,S.pm i,hs σ h,by simpa only [hδ,one_mul] using hc⟩
  let τ (n : ℕ) := reflectAut (σ n)
  have ha (n) : logAbs (τ n) a = logAbs (σ n) a := by
    change Real.log ‖conj (σ n (conj (a:ℂ)))‖ = _
    rw [Complex.conj_ofReal,Complex.norm_conj]
    rfl
  have hi (n) : logAbs (τ n) i.val = -logAbs (σ n) i.val := by
    change Real.log ‖conj (σ n (conj i.val))‖ = _
    rw [show conj i.val = i.val⁻¹ by simpa using congrArg Inv.inv (unit_conj (T.hu i)),
      Complex.norm_conj,map_inv₀,norm_inv,Real.log_inv]
    rfl
  have hr : Tendsto (fun n => logAbs (τ n) i.val) L atBot := by
    simp only [hi]
    exact tendsto_neg_atTop_atBot.comp h
  obtain ⟨ht,c,hc⟩ := T.log_small i hr
  simp only [ha,hi] at ht hc
  refine ⟨ht,-S.δ i,by rcases S.pm i with hh|hh <;> simp [hh],?_, -c,?_⟩
  · have H := ((Complex.continuous_conj.tendsto _).comp (hs τ hr)).neg
    rw [Complex.conj_ofReal,← Complex.ofReal_neg] at H
    refine H.congr' (Eventually.of_forall fun n => ?_)
    change -conj (conj (σ n (conj S.w))) = σ n S.w
    rw [starRingEnd_self_apply,S.im,map_neg,neg_neg]
  · simpa only [neg_mul,hδ,mul_neg,one_mul,neg_add,neg_neg] using hc.neg

theorem row_limits [L.NeBot] {b : D.Fib a → Bool} (h : ∀ i, isBit L σ i.val (b i))
    (hb : ∃ i, b i = true) :
    Tendsto (fun n => logAbs (σ n) a) L atTop ∧
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ i, ∃ c, Tendsto (fun n =>
      D.order0 * logAbs (σ n) i.val + e * S.δ i * bitVal (b i) * logAbs (σ n) a) L (𝓝 c) := by
  obtain ⟨j,hj⟩ := hb
  obtain ⟨ht,e,he,hw,_⟩ := T.end_limits S j (hj ▸ h j)
  refine ⟨ht,e,he,fun i => ?_⟩
  have hi := h i
  cases hbi : b i
  · rw [hbi] at hi
    obtain ⟨c,hc⟩ := hi
    exact ⟨D.order0 * c,by simpa [bitVal] using hc.const_mul (D.order0 : ℝ)⟩
  · rw [hbi] at hi
    obtain ⟨_,e',_,hw',hc⟩ := T.end_limits S i hi
    have heq := Complex.ofReal_injective (tendsto_nhds_unique hw hw')
    simpa only [heq,bitVal,if_true,mul_one] using hc

end Case
end MapData

end Grid
end

/- ## From binary rows to balanced phase shifts -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData

variable {D : MapData} {a : ℝ}
namespace Signs

def fits (S : D.Signs a) (v : D.Fib a → ℝ) : Prop :=
  ∀ m : D.Fib a → ℝ, (∀ σ : Aut, ∑ i, m i * logAbs σ i.val = 0) →
    ∑ i, m i * (S.δ i * v i) = 0

namespace fits
variable {S : D.Signs a} {v w : D.Fib a → ℝ}

theorem zero (S : D.Signs a) : S.fits 0 := by intro m _; simp

theorem add (hv : S.fits v) (hw : S.fits w) : S.fits (v+w) := by
  intro m hm
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hv m hm,hw m hm,add_zero]

theorem sub (hv : S.fits v) (hw : S.fits w) : S.fits (v-w) := by
  intro m hm
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hv m hm,hw m hm,sub_zero]

theorem mul (hv : S.fits v) (c : ℝ) : S.fits (fun i => c * v i) := by
  intro m hm
  simp only [mul_left_comm (S.δ _) c,mul_left_comm (m _) c,← Finset.mul_sum,hv m hm,mul_zero]

theorem sum {α : Type} (s : Finset α) (u : α → D.Fib a → ℝ)
    (hu : ∀ j ∈ s, S.fits (u j)) : S.fits (fun i => ∑ j ∈ s, u j i) := by
  intro m hm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j hj => hu j hj m hm

end fits
end Signs

namespace Case
variable (T : D.Case a) (S : D.Signs a)
include T

theorem prod_fixed (σ : Aut) : σ (∏ i : D.Fib a, -i.val) = ∏ i : D.Fib a, -i.val := by
  have h := fixed_factors (D := D) T.gen 0
  rw [evalA,← coeff_zero_eq_eval_zero D.q,T.zeroPole,mul_zero,add_zero,T.leading] at h
  simp only [zero_sub] at h
  apply fixedK
  rw [show (∏ i : D.Fib a, -i.val) = D.p.eval 0 / D.p.coeff D.d by
    rw [eq_div_iff T.leading_ne,mul_comm];exact h.symm]
  rw [← coeff_zero_eq_eval_zero]
  exact K.div_mem (D.hp.coeff _) (D.hp.coeff _)

theorem log_sum (σ : Aut) : ∑ i : D.Fib a, logAbs σ i.val = 0 := by
  have h := congrArg (fun z : ℂ => Real.log ‖z‖) (T.prod_fixed σ)
  simp only [map_prod,map_neg,norm_prod,norm_neg,T.hu,Finset.prod_const_one,Real.log_one] at h
  rw [Real.log_prod (fun i _ => norm_ne_zero_iff.mpr ((fib_gen T.gen i).aut σ).ne)] at h
  exact h

theorem balance {v : D.Fib a → ℝ} (hv : S.fits v) : ∑ i, S.δ i * v i = 0 := by
  simpa only [one_mul] using hv (fun _ => 1) (by intro σ; simpa only [one_mul] using T.log_sum σ)

theorem turn {v : D.Fib a → ℝ} (hv : S.fits v) :
    moves (D.tone T.gen) (fun j => Option.elim j 0 (fun i => S.δ i * v i)) := by
  intro m hm
  rw [Fintype.sum_option]
  simp only [Option.elim_none,Option.elim_some,mul_zero,zero_add]
  apply hv (fun i => (m (some i) : ℝ))
  intro σ
  have h := moves.log (D.tone T.gen) σ m hm
  have hk : D.coeff ∈ K := K.div_mem (K.mul_mem (D.hp.coeff _)
    (pow_mem (K.neg_mem K.one_mem) _)) D.base_K
  simp only [Fintype.sum_option,T.tone_none,fixedK hk,T.norm_coeff,Real.log_one,mul_zero,zero_add] at h
  simpa only [tone,freq,T.hu,if_true,logAbs] using h

theorem fit_row {b : D.Fib a → Bool} (hb : row b) : S.fits (bitVal ∘ b) := by
  by_cases h : ∃ i, b i = true
  · obtain ⟨L,hL,σ,hs⟩ := hb
    obtain ⟨ht,e,he,hc⟩ := T.row_limits S hs h
    have lim (i : D.Fib a) :
        Tendsto (fun n => ((D.order0 : ℝ) / logAbs (σ n) a) * logAbs (σ n) i.val)
          L (𝓝 (-(e * (S.δ i * bitVal (b i))))) := by
      obtain ⟨c,hc⟩ := hc i
      have HH := (hc.div_atTop ht).sub_const (e * (S.δ i * bitVal (b i)))
      rw [zero_sub] at HH
      refine HH.congr' ?_
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
      field_simp
      ring
    intro m hm
    have H := tendsto_finsetSum Finset.univ (fun i _ => (lim i).const_mul (m i))
    have H0 : (∑ i, m i * -(e * (S.δ i * bitVal (b i)))) = 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq H tendsto_const_nhds ?_
      refine Eventually.of_forall fun n => ?_
      simp only [mul_left_comm (m _) ((D.order0 : ℝ) / logAbs (σ n) a),
        ← Finset.mul_sum,hm,mul_zero]
    simp only [mul_neg,Finset.sum_neg_distrib,neg_eq_zero,mul_left_comm (m _) e,← Finset.mul_sum] at H0
    exact (mul_eq_zero.mp H0).resolve_left (by rcases he with h|h <;> simp [h])
  push Not at h
  rw [show bitVal ∘ b = 0 by funext i; simp [h i,bitVal]]
  exact Signs.fits.zero S

end Case
end MapData

end Grid
end

/- ## Averaging over the finite family of rows -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

abbrev tailU := Ultrafilter.of (atTop : Filter ℕ)

theorem log_escape {z : ℂ} (hz : Gen z) :
    ∃ σ : ℕ → Aut, Tendsto (fun n => logAbs (σ n) z) tailU atTop := by
  choose σ hσ using fun n : ℕ => move hz (hz.add (K.natCast_mem n))
  have ht : Tendsto (fun n => ‖σ n z‖) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => z.re + (n : ℝ)) (fun n => ?_)
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    rw [hσ]
    simpa using Complex.re_le_norm (z + n)
  exact ⟨σ,(Real.tendsto_log_atTop.comp ht).mono_left (Ultrafilter.of_le _)⟩

namespace MapData
variable {D : MapData} {a : ℝ}

theorem Case.cover (T : D.Case a) (i : D.Fib a) :
    ∃ b, row b ∧ b i = true := by
  obtain ⟨σ,hσ⟩ := log_escape (fib_gen T.gen i)
  obtain ⟨b,hb⟩ := bits (D := D) (a := a) σ
  refine ⟨b,⟨tailU,inferInstance,σ,hb⟩,?_⟩
  have h := hb i
  cases hi : b i
  · rw [hi] at h
    obtain ⟨_,ht⟩ := h
    exact (not_tendsto_atTop_of_tendsto_nhds ht hσ).elim
  rfl

theorem Case.constant (T : D.Case a) (S : D.Signs a) (x : ℝ) :
    S.fits (fun _ => x) := by
  classical
  let R := {b : D.Fib a → Bool // row b}
  let _ : Fintype R := Fintype.ofFinite _
  let F (i : D.Fib a) := ∑ b : R, bitVal (b.val i)
  have he (i : D.Fib a) : F i = F T.root := by
    obtain ⟨σ,hσ,he⟩ := D.move_root T.gen (fib_eval T.root) (fib_eval i)
    let g : R → R := fun b => ⟨_, row_perm b.property σ hσ⟩
    have hinj : Function.Injective g := by
      intro b c h
      apply Subtype.ext
      funext j
      obtain ⟨k,rfl⟩ := (perm σ hσ (D := D)).surjective j
      exact congrFun (congrArg Subtype.val h) k
    refine Fintype.sum_bijective g hinj.bijective_of_finite _ _ fun b => ?_
    have hi : (perm σ hσ (D := D)) T.root = i := Subtype.ext he
    change bitVal (b.val i) = bitVal (b.val ((perm σ hσ) T.root))
    rw [hi]
  have hpos : 0 < F T.root := by
    obtain ⟨b,hb,hi⟩ := T.cover T.root
    refine Finset.sum_pos' (fun b _ => ?_) ⟨⟨b,hb⟩,Finset.mem_univ _,?_⟩
    · unfold bitVal
      split <;> norm_num
    · change 0 < bitVal (b T.root)
      simp [hi,bitVal]
  have hf : S.fits F := Signs.fits.sum Finset.univ (fun b : R => bitVal ∘ b.val)
    (fun b _ => T.fit_row S b.property)
  convert hf.mul (x / F T.root) using 1
  funext i
  rw [he i,div_mul_cancel₀ _ hpos.ne']

end MapData

end Grid
end

/- ## Repeated columns, rotations and odd multiplicities -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData
variable {D : MapData} {a : ℝ}

def same (i j : D.Fib a) := ∀ b : D.Fib a → Bool, row b → b i = b j

namespace Case
variable (T : D.Case a)
include T

theorem col_K (S : D.Signs a) (i j : D.Fib a) (h : same i j) {s : ℝ}
    (he : S.δ i = s * S.δ j) {z : ℂ}
    (hz : ∀ τ, logAbs τ z = logAbs τ i.val - s * logAbs τ j.val) : z ∈ K := by
  by_contra hg
  obtain ⟨σ,hσ⟩ := log_escape hg
  obtain ⟨b,hb⟩ := bits (D := D) (a := a) σ
  have hij := h b ⟨tailU,inferInstance,σ,hb⟩
  cases hi : b i
  · have hi' := hb i
    have hj' := hb j
    rw [hi] at hi'
    rw [← hij,hi] at hj'
    obtain ⟨_,ht⟩ := hi'
    obtain ⟨_,hu⟩ := hj'
    apply not_tendsto_atTop_of_tendsto_nhds (ht.sub (hu.const_mul s))
    simpa only [hz] using hσ
  · obtain ⟨_,e,_,hc⟩ := T.row_limits S hb ⟨i,hi⟩
    obtain ⟨_,ht⟩ := hc i
    obtain ⟨_,hu⟩ := hc j
    refine not_tendsto_atTop_of_tendsto_nhds (ht.sub (hu.const_mul s))
      ((hσ.const_mul_atTop T.order_pos).congr' (Eventually.of_forall fun n => ?_))
    rw [hz,hij,he]
    ring

theorem col_ratio (i j : D.Fib a) (h : same i j) : i.val / j.val ∈ K := by
  obtain ⟨S⟩ := T.signs
  by_cases he : S.δ i = S.δ j
  · refine T.col_K S i j h (s := 1) (by rw [one_mul,he]) fun τ => ?_
    rw [one_mul]
    unfold logAbs
    rw [map_div₀,norm_div,Real.log_div (norm_ne_zero_iff.mpr ((fib_gen T.gen i).aut τ).ne)
      (norm_ne_zero_iff.mpr ((fib_gen T.gen j).aut τ).ne)]
  have hs : S.δ i = -1 * S.δ j := by
    rcases S.pm i with hi|hi <;> rcases S.pm j with hj|hj
    · exact (he (hi.trans hj.symm)).elim
    · rw [hi,hj]; norm_num
    · rw [hi,hj]; norm_num
    · exact (he (hi.trans hj.symm)).elim
  have hk : i.val * j.val ∈ K := by
    refine T.col_K S i j h hs fun τ => ?_
    unfold logAbs
    rw [map_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ((fib_gen T.gen i).aut τ).ne)
      (norm_ne_zero_iff.mpr ((fib_gen T.gen j).aut τ).ne),neg_one_mul,sub_neg_eq_add]
  exact (T.no_mirror (T.mirror i j hk).some).elim

theorem buddy (i j : D.Fib a) (h : same i j) :
    ∃ k : D.Fib a, same i k ∧ j.val * k.val = i.val^2 := by
  obtain ⟨σ,hσ,he⟩ := D.move_root T.gen (fib_eval j) (fib_eval i)
  refine ⟨perm σ hσ i,?_,?_⟩
  · intro b hb
    have H := h _ (row_perm hb σ hσ)
    have hji : perm σ hσ j = i := Subtype.ext he
    simpa only [Function.comp_apply,hji] using H.symm
  · have hq := fixedK (T.col_ratio i j h) σ
    rw [map_div₀,he,div_eq_div_iff (fib_gen T.gen i).ne (fib_gen T.gen j).ne] at hq
    change j.val * σ i.val = _
    rw [mul_comm,hq,sq]

theorem odd_class (i : D.Fib a) (hn : ∀ j : D.Fib a, j.val ≠ -i.val)
    (C : Finset (D.Fib a)) (hc : ∀ j, j ∈ C ↔ same i j) :
    ∏ _j ∈ C, (-1 : ℝ) = -1 := by
  classical
  have hi : i ∈ C := (hc i).mpr fun _ _ => rfl
  let R := C.erase i
  have H (j) (hj : j ∈ R) : ∃ k ∈ R, j.val * k.val = i.val^2 := by
    obtain ⟨hne,hjc⟩ := Finset.mem_erase.mp hj
    obtain ⟨k,hk,he⟩ := T.buddy i j ((hc _).mp hjc)
    refine ⟨k,Finset.mem_erase.mpr ⟨?_,(hc _).mpr hk⟩,he⟩
    intro h
    rw [h,sq] at he
    exact hne (Subtype.ext (mul_right_cancel₀ (fib_gen T.gen i).ne he))
  choose g hg he using H
  have hu : (∏ _j ∈ R, (-1:ℝ)) = 1 := by
    refine Finset.prod_involution g (fun _ _ => by norm_num) ?_ hg ?_
    · intro j hj _ heq
      have hsq := he j hj
      rw [heq,← sq] at hsq
      exact (Finset.mem_erase.mp hj).1 (Subtype.ext
        ((sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (hn j)))
    · intro j hj
      apply Subtype.ext
      apply mul_left_cancel₀ (fib_gen T.gen (g j hj)).ne
      rw [he,mul_comm _ j.val,he]
  rw [← Finset.prod_erase_mul C _ hi,hu,one_mul]

end Case
end MapData

end Grid
end

/- ## Even orders and the sign of the normalized product -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

namespace MapData
variable {D : MapData} {a : ℝ}
namespace Case
variable (T : D.Case a)
include T

theorem even_val (i j : D.Fib a) (h : j.val = -i.val) {z : ℂ} (hz : ‖z‖ = 1) :
    D.val (-z) = D.val z := by
  let P := D.p.comp (-X) * D.q - D.p * D.q.comp (-X)
  have hp : RatP P := by
    intro σ
    simp only [P,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_comp,
      Polynomial.map_neg,Polynomial.map_X,D.hp σ,D.hq σ]
  have he : P = 0 := by
    apply hp.vanish (fib_gen T.gen i)
    simp only [P,eval_sub,eval_mul,eval_comp,eval_neg,eval_X,← h]
    have h1 := fib_eval i
    have h2 := fib_eval j
    rw [evalA] at h1 h2
    linear_combination D.q.eval i.val * h2 - D.q.eval j.val * h1
  have H := congrArg (eval z) he
  simp only [P,eval_sub,eval_mul,eval_comp,eval_neg,eval_X,eval_zero,sub_eq_zero] at H
  rwa [val,val,neg_inj,div_eq_div_iff (D.hden _ (by rwa [norm_neg])) (D.hden z hz)]

theorem even_sample (i j : D.Fib a) (h : j.val = -i.val) (n : ℕ) (hn : 0 < n)
    (he : Even n) : 0 ≤ (D.sample n (T.ζ n) a).re := by
  let ζ := T.ζ n
  have hp : IsPrimitiveRoot ζ n := T.prim _ hn
  obtain ⟨m,hm⟩ := he
  have hs : ζ^m = -1 := by
    have heq : (ζ^m)^2 = 1 := by rw [sq,← pow_add,← hm,hp.pow_eq_one]
    exact (sq_eq_one_iff.mp heq).resolve_left (hp.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  let F (k : ℕ) := a - (D.val (ζ^k)).re
  have hu (k : ℕ) : ‖ζ^k‖ = 1 := by rw [norm_pow,hp.norm'_eq_one hn.ne',one_pow]
  have hx : D.sample n ζ a = ((∏ k ∈ Finset.range n, F k : ℝ) : ℂ) := by
    rw [sample,← Fin.prod_univ_eq_prod_range,Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro k _
    unfold F
    rw [Complex.ofReal_sub,D.real_val T.real (hu k.val),val,sub_neg_eq_add]
  change 0 ≤ (D.sample n ζ a).re
  rw [hx,Complex.ofReal_re,hm,Finset.prod_range_add]
  have hf (k : ℕ) : F (m + k) = F k := by
    unfold F
    rw [pow_add,hs,neg_one_mul,T.even_val i j h (hu _)]
  simp only [hf,← sq,sq_nonneg]

theorem even_model (i j : D.Fib a) (h : j.val = -i.val) (m : ℕ) :
    0 ≤ (D.wave a (D.tone T.gen ^ (m*2))).re := by
  rw [D.wave_pow]
  obtain ⟨l,hl,ht,hm⟩ := powerReturn (m*2)
  have hn : ∀ᶠ n in l, Even n := by
    have hu := hm (-1) (by simp)
    rw [show m*2 = 2*m by omega,pow_mul] at hu
    simp only [neg_sq,one_pow] at hu
    filter_upwards [hu.eventually_ne (show (1:ℂ) ≠ -1 by norm_num)] with n hne
    by_contra ho
    exact hne (Nat.not_even_iff_odd.mp ho).neg_one_pow
  have hr := D.model_return T.prim (D.lead_ne T.gen) (fixed_factors T.gen) ht hm
  have hnorm : ‖D.scale (D.lead a) (fun k : D.Fib a => k.val)‖ = 1 := T.hg
  simp only [hnorm,Complex.ofReal_one,one_pow,div_one] at hr
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hr) ?_
  filter_upwards [hn,(eventually_gt_atTop 0).filter_mono ht] with n he hp
  exact T.even_sample i j h n hp he

end Case
end MapData

end Grid
end

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open scoped Real

theorem exp_pm {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (Circle.exp (s*π) : ℂ) = -1 := by
  have h : (Circle.exp π : ℂ) = -1 := Complex.exp_pi_mul_I
  rcases hs with rfl|rfl
  · rw [one_mul,h]
  rw [neg_one_mul,Circle.exp_neg,Circle.coe_inv,h]
  simp

namespace MapData
variable {D : MapData} {a : ℝ}

theorem pref_pm (D : MapData) : D.pref = 1 ∨ D.pref = -1 := by
  apply sq_eq_one_iff.mp
  have he : eps D.pole ^ 2 = 1 := by
    rw [eps,← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    unfold parity
    split <;> norm_num
  rw [pref,div_pow,he,div_one,← pow_mul,mul_comm,pow_mul]
  simp

namespace Case
variable (T : D.Case a)
include T

theorem two_lt : 1 < (2:ℝ) ^ Fintype.card (D.Fib a) :=
  one_lt_pow₀ (by norm_num) (by rw [D.fib_card T.gen]; exact D.d_pos.ne')

theorem negative : D.pref = -1 := by
  refine D.pref_pm.resolve_left fun he => ?_
  obtain ⟨S⟩ := T.signs
  have h := T.bound_shift (T.turn S (T.constant S π)) rfl
  simp only [Option.elim_some,exp_pm (S.pm _),he,one_mul,sub_neg_eq_add,one_add_one_eq_two,
    Finset.prod_const,Finset.card_univ] at h
  apply T.two_lt.not_ge
  rw [← Complex.ofReal_re ((2:ℝ)^Fintype.card (D.Fib a)),Complex.ofReal_pow,Complex.ofReal_ofNat]
  exact h

theorem no_pair (i j : D.Fib a) (h : j.val = -i.val) : False := by
  obtain ⟨S⟩ := T.signs
  let v (k : Option (D.Fib a)) := Option.elim k 0 (fun r => S.δ r * (π / 2))
  have hv : moves (D.tone T.gen) v := T.turn S (T.constant S _)
  let y (k) := Circle.exp (v k)
  have hm : MapClusterPt y atTop (fun n : ℕ => D.tone T.gen ^ n) := by
    simpa only [pow_zero,one_mul] using hv.land 0
  let W (y' : Option (D.Fib a) → Circle) := D.wave a (y'^2)
  have hc : Continuous W := (D.wave_cont a).comp (continuous_id.pow 2)
  have hpos : 0 ≤ (W y).re := by
    have hcl : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    apply hcl.mem_of_mapClusterPt (hm.tendsto_comp (hc.tendsto _))
    refine Eventually.of_forall fun n => ?_
    change 0 ≤ (D.wave a ((D.tone T.gen ^ n)^2)).re
    rw [← pow_mul]
    exact T.even_model i j h n
  have hh (k : D.Fib a) : ((y^2) (some k) : ℂ) = -1 := by
    change ((Circle.exp (S.δ k * (π / 2)) ^ 2 : Circle) : ℂ) = _
    rw [sq,← Circle.exp_add,show S.δ k * (π / 2) + S.δ k * (π / 2) = S.δ k * π by ring,
      exp_pm (S.pm k)]
  have hn : ((y^2) none : ℂ) = 1 := by simp [y,v]
  simp only [W,wave,hh,hn,T.hu,if_true,T.eps_eq _ T.hu,T.negative,
    sub_neg_eq_add,one_add_one_eq_two,Finset.prod_const,Finset.card_univ,neg_one_mul,
    Complex.neg_re] at hpos
  rw [← show ((2:ℝ):ℂ) = 2 from by norm_num,← Complex.ofReal_pow,Complex.ofReal_re] at hpos
  linarith [T.two_lt]

end Case
end MapData

end Grid
end

/- ## A minimal selection of rows makes every pattern occur an odd number of times -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι]
def cell (s : Finset (ι → Bool)) (p : (ι → Bool) → Bool) : Finset ι :=
  Finset.univ.filter (fun i => ∀ b ∈ s, b i = p b)

theorem mem_cell {s : Finset (ι → Bool)} {p : (ι → Bool) → Bool} {i : ι} :
    i ∈ cell s p ↔ ∀ b ∈ s, b i = p b := by simp [cell]

def charge (s : Finset ι) : ℝ := ∏ _i ∈ s, (-1:ℝ)

theorem charge_mask (R : Finset (ι → Bool)) (p₀ : (ι → Bool) → Bool)
    (hp : charge (cell R p₀) = -1) :
    ∃ s ⊆ R, ∀ p, charge (cell s p) = -1 := by
  let F := R.powerset.filter fun s => ∃ p, charge (cell s p) = -1
  have hF : R ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),p₀,hp⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image F Finset.card ⟨R,hF⟩
  obtain ⟨hs',p,hp'⟩ := Finset.mem_filter.mp hs
  have hR := Finset.mem_powerset.mp hs'
  have step (b) (hb : b ∈ s) (q r : (ι → Bool) → Bool)
      (he : ∀ c ∈ s, c ≠ b → q c = r c) (hq : charge (cell s q) = -1) :
      charge (cell s r) = -1 := by
    by_cases h : q b = r b
    · have E : cell s r = cell s q := by
        ext i
        rw [mem_cell,mem_cell]
        apply forall_congr'
        intro c
        apply forall_congr'
        intro hc
        by_cases hc' : c = b
        · rw [hc',h]
        rw [he c hc hc']
      rwa [E]
    have hn : charge (cell (s.erase b) q) ≠ -1 := by
      intro hh
      have hh' : s.erase b ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset _ _).trans hR),q,hh⟩
      exact (Finset.card_erase_lt_of_mem hb).not_ge (hm _ hh')
    have hu : charge (cell (s.erase b) q) = 1 := by
      apply (sq_eq_one_iff.mp _).resolve_right hn
      rw [charge,← Finset.prod_pow]
      exact Finset.prod_eq_one fun _ _ => by norm_num
    have part (x : (ι → Bool) → Bool) (hx : ∀ c ∈ s, c ≠ b → q c = x c) :
        (cell (s.erase b) q).filter (fun i => b i = x b) = cell s x := by
      ext i
      simp only [Finset.mem_filter,mem_cell,Finset.mem_erase]
      constructor
      · rintro ⟨hi,hb'⟩ c hc
        by_cases hh : c = b
        · rwa [hh]
        exact (hi c ⟨hh,hc⟩).trans (hx c hc hh)
      exact fun hi => ⟨fun c hc => (hi c hc.2).trans (hx c hc.2 hc.1).symm,hi b hb⟩
    have hprod : charge (cell s q) * charge (cell s r) = charge (cell (s.erase b) q) := by
      rw [← part q (fun _ _ _ => rfl),← part r he]
      have e : (fun i => b i = r b) = (fun i => ¬ b i = q b) := by
        funext i
        revert h
        cases b i <;> cases q b <;> cases r b <;> simp
      have hf : (cell (s.erase b) q).filter (fun i => b i = r b) =
          (cell (s.erase b) q).filter (fun i => ¬ b i = q b) :=
        Finset.filter_congr fun i _ => Iff.of_eq (congrFun e i)
      rw [hf]
      exact Finset.prod_filter_mul_prod_filter_not _ _ (fun _ => (-1:ℝ))
    rw [hq,hu] at hprod
    linarith
  have reach (t : Finset (ι → Bool)) (ht : t ⊆ s) (r : (ι → Bool) → Bool)
      (he : ∀ b ∈ s, b ∉ t → p b = r b) : charge (cell s r) = -1 := by
    induction t using Finset.induction_on generalizing r with
    | empty =>
      have eq : cell s p = cell s r := by
        ext i
        simp only [mem_cell]
        exact forall_congr' fun b => forall_congr' fun hb => by rw [he b hb (Finset.notMem_empty _)]
      rwa [← eq]
    | @insert b t hb ih =>
      let q (c : ι → Bool) := if c = b then p b else r c
      refine step b (ht (Finset.mem_insert_self ..)) q r
        (fun c _ hc => by simp only [q,if_neg hc]) (ih (Finset.Subset.trans (Finset.subset_insert _ _) ht) q ?_)
      intro c hc hn
      by_cases h : c = b
      · simp [q,h]
      rw [show q c = r c from if_neg h]
      exact he c hc (by simp [h,hn])
  exact ⟨s,hR,fun r => reach s (Finset.Subset.refl _) r (fun _ h hn => (hn h).elim)⟩

end

end Grid
end

/- ## Real product formula for balanced angle changes -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open scoped Real

def weight (x : ℝ) := 2 * Real.cos ((x - π)/2)

theorem factor_phase {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    1 - (Circle.exp (s*x) : ℂ) =
      (weight x : ℂ) * (Circle.exp (s*((x-π)/2)) : ℂ) := by
  let y := s*((x-π)/2)
  have hy : Real.cos y = Real.cos ((x-π)/2) := by
    rcases hs with h|h <;> simp [y,h]
  have hc : (weight x : ℂ) = (Circle.exp y : ℂ) + (Circle.exp (-y) : ℂ) := by
    rw [weight,← hy,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.two_cos,
      Circle.coe_exp,Circle.coe_exp,Complex.ofReal_neg]
  change _ = _ * (Circle.exp y : ℂ)
  rw [hc,add_mul,← Circle.coe_mul,← Circle.coe_mul,← Circle.exp_add,← Circle.exp_add,
    neg_add_cancel,Circle.exp_zero,Circle.coe_one,
    show s*x = (y+y) + s*π by unfold y; ring,Circle.exp_add (y+y),Circle.coe_mul,exp_pm hs]
  ring

namespace MapData
variable {D : MapData} {a : ℝ}
def Signs.block (S : D.Signs a) (v : D.Fib a → ℝ) :=
  ∏ i, (1 - (Circle.exp (S.δ i * v i) : ℂ))

namespace Case
variable (T : D.Case a) (S : D.Signs a)
include T

theorem block_value {v : D.Fib a → ℝ} (hv : S.fits v) :
    S.block v = ((∏ i, weight (v i) : ℝ) : ℂ) := by
  let u (i : D.Fib a) := (v i - π)/2
  have hu : S.fits u := by
    convert (hv.sub (T.constant S π)).mul (1/2) using 1
    funext i
    simp only [u,Pi.sub_apply]
    ring
  have he : (∏ i, (Circle.exp (S.δ i * u i) : ℂ)) = 1 := by
    have h := moves.exp_char (fun _ : D.Fib a => (1:ℤ)) (fun i => S.δ i * u i)
    simpa only [charAt,ContinuousMap.coe_mk,zpow_one,Int.cast_one,one_mul,T.balance S hu,
      Circle.exp_zero,Circle.coe_one] using h
  unfold Signs.block
  simp only [factor_phase (S.pm _),Finset.prod_mul_distrib,Complex.ofReal_prod]
  exact (congrArg ((∏ i, (weight (v i):ℂ)) * ·) he).trans (mul_one _)

theorem block_bound {v : D.Fib a → ℝ} (hv : S.fits v) :
    -(∏ i, weight (v i)) ≤ 1 := by
  have H := T.bound_shift (T.turn S hv) rfl
  change (D.pref * S.block v).re ≤ 1 at H
  rwa [T.negative,T.block_value S hv,neg_one_mul,Complex.neg_re,Complex.ofReal_re] at H

end Case
end MapData

end Grid
end

/- ## Successive choices between the two halves of an angle -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open scoped Real

def divideAngle (x : ℝ) (t d : Bool) := x/2 + if t = d then 0 else π

theorem divide_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) (t : Bool) :
    (1 - (Circle.exp (s * divideAngle x t false) : ℂ)) *
    (1 - (Circle.exp (s * divideAngle x t true) : ℂ)) =
    (1 - (Circle.exp (s * x) : ℂ)) := by
  have he : (Circle.exp (s*x) : ℂ) = (Circle.exp (s*(x/2)) : ℂ)^2 := by
    rw [sq,← Circle.coe_mul,← Circle.exp_add,show s*(x/2)+s*(x/2)=s*x by ring]
  rw [he]
  cases t <;> simp [divideAngle,mul_add,Circle.exp_add,exp_pm hs] <;> ring

def between (x : ℝ) := -(2*π) < x ∧ x < 2*π ∧ x ≠ 0

theorem divide_between {x : ℝ} (hx : between x) (t d : Bool) :
    between (divideAngle x t d) ∧ (divideAngle x t d < 0 ↔ t = d ∧ x < 0) := by
  obtain ⟨h1,h2,h3⟩ := hx
  have hp := Real.pi_pos
  unfold divideAngle between
  split
  · rename_i h
    simp only [h,add_zero,true_and]
    exact ⟨⟨by linarith,by linarith,by exact div_ne_zero h3 (by norm_num)⟩,
      by constructor <;> intro <;> linarith⟩
  · rename_i h
    simp only [h,false_and,iff_false,not_lt]
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩

namespace MapData
variable {D : MapData} {a : ℝ}

namespace Case
variable (T : D.Case a) (S : D.Signs a)
include T

theorem halve {v : D.Fib a → ℝ} (hv : S.fits v) (b : D.Fib a → Bool) (hb : row b) (d : Bool) :
    S.fits (fun i => divideAngle (v i) (b i) d) := by
  have hu := hv.mul (1/2)
  have hm := (T.fit_row S hb).mul π
  cases d
  · convert hu.add hm using 1
    funext i
    cases h : b i <;> simp [Pi.add_apply,h,divideAngle,bitVal] <;> ring
  · convert hu.add ((T.constant S π).sub hm) using 1
    funext i
    cases h : b i <;> simp [Pi.add_apply,Pi.sub_apply,h,divideAngle,bitVal] <;> ring

theorem select (s : Finset (D.Fib a → Bool)) (hs : ∀ b ∈ s, row b) :
    ∃ (v : D.Fib a → ℝ) (p : (D.Fib a → Bool) → Bool),
      S.fits v ∧ 1 < ‖S.block v‖ ∧ ∀ i, between (v i) ∧ (v i < 0 ↔ i ∈ cell s p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => -π,fun _ => false,T.constant S _,?_,?_⟩
    · have he : weight (-π) = -2 := by
        rw [weight,show (-π-π)/2 = -π by ring,Real.cos_neg,Real.cos_pi]
        ring
      rw [T.block_value S (T.constant S _)]
      simp only [he,Finset.prod_const,Finset.card_univ,Complex.norm_real,norm_pow,norm_neg,
        Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      exact T.two_lt
    · intro i
      simp only [between,mem_cell,Finset.notMem_empty,false_implies,implies_true,iff_true]
      have := Real.pi_pos
      exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩
  | @insert b s hb ih =>
    obtain ⟨v,p,hv,hbnd,he⟩ := ih fun c hc => hs c (Finset.mem_insert_of_mem hc)
    let u (d : Bool) (i : D.Fib a) := divideAngle (v i) (b i) d
    have hmul : S.block (u false) * S.block (u true) = S.block v := by
      unfold Signs.block
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => divide_mul (S.pm i) _ _
    have hex : ∃ d, 1 < ‖S.block (u d)‖ := by
      rw [← hmul,norm_mul] at hbnd
      by_contra! h
      exact hbnd.not_ge (mul_le_one₀ (h false) (norm_nonneg _) (h true))
    obtain ⟨d,hd⟩ := hex
    let q (c : D.Fib a → Bool) := if c = b then d else p c
    refine ⟨u d,q,T.halve S hv b (hs b (Finset.mem_insert_self ..)) d,hd,fun i => ?_⟩
    obtain ⟨hi,hi'⟩ := divide_between (he i).1 (b i) d
    refine ⟨hi,?_⟩
    unfold u
    rw [hi',(he i).2,mem_cell,mem_cell,Finset.forall_mem_insert]
    have hq : q b = d := if_pos rfl
    rw [hq]
    apply and_congr_right'
    refine forall_congr' fun c => forall_congr' fun hc => ?_
    rw [show q c = p c from if_neg (fun hh : c = b => hb (hh ▸ hc))]

end Case
end MapData

end Grid
end

/- ## The sign and magnitude contradict the upper bound -/

noncomputable section
open Filter Topology Polynomial
open scoped ComplexConjugate
namespace Grid

open scoped Real
theorem signed_weight {x : ℝ} (hx : between x) :
    weight x = (if x < 0 then (-1 : ℝ) else 1) * |weight x| := by
  obtain ⟨h1,h2,h3⟩ := hx
  split
  · rename_i h
    have hc : weight x < 0 := by
      unfold weight
      rw [← Real.cos_neg]
      exact mul_neg_of_pos_of_neg (by norm_num)
        (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
    rw [abs_of_neg hc,neg_one_mul,neg_neg]
  · rename_i h
    have hp := lt_of_le_of_ne (le_of_not_gt h) h3.symm
    have hc : 0 < weight x := mul_pos (by norm_num)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)
    rw [abs_of_pos hc,one_mul]

theorem MapData.Case.impossible {D : MapData} {a : ℝ} (T : D.Case a) : False := by
  classical
  obtain ⟨S⟩ := T.signs
  let R := (Finset.univ : Finset (D.Fib a → Bool)).filter MapData.row
  let p₀ (b : D.Fib a → Bool) := b T.root
  have hc : charge (cell R p₀) = -1 := by
    refine T.odd_class T.root (T.no_pair T.root) _ fun j => ?_
    rw [mem_cell]
    constructor
    · exact fun e b hb => (e b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)).symm
    exact fun e b hb => (e b (Finset.mem_filter.mp hb).2).symm
  obtain ⟨s,hs,hp⟩ := charge_mask R p₀ hc
  obtain ⟨v,p,hv,hb,hi⟩ := T.select S s (fun b h => (Finset.mem_filter.mp (hs h)).2)
  have he : (∏ i, weight (v i)) = -∏ i, |weight (v i)| := by
    calc
      _ = ∏ i, (if i ∈ cell s p then (-1:ℝ) else 1) * |weight (v i)| :=
          Finset.prod_congr rfl fun i _ => by
            simpa only [(hi i).2] using signed_weight (hi i).1
      _ = _ := by
        rw [Finset.prod_mul_distrib,← Finset.prod_filter]
        have hq : Finset.univ.filter (fun i => i ∈ cell s p) = cell s p := by ext; simp
        rw [hq,show (∏ _i ∈ cell s p, (-1:ℝ)) = -1 from hp p,neg_one_mul]
  rw [T.block_value S hv,Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod] at hb
  have hu := T.block_bound S hv
  rw [he,neg_neg] at hu
  exact hb.not_ge hu

end Grid
end

/- ## The singular limit statement -/

open Filter Topology Grid
open OMA.S_mo_515087 (IsSolution)

theorem OMA.solution : OMA.R_mo_515087_R1.H3 := by
  intro p q hp hq hnc hd ζ hζ hbound x hx a ha hsing
  by_contra halg
  have hg : Grid.Gen (a : ℂ) := by
    intro h
    exact halg (mem_algebraicClosure_iff.mp
      ((map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) (x := a)).mp h))
  obtain ⟨D,hD⟩ := Grid.normalize (Grid.RatP.of_coeff hp) (Grid.RatP.of_coeff hq) hnc
    (fun z hz => hd z (by rw [Complex.normSq_eq_norm_sq,hz,one_pow]))
  have he (n : ℕ) (t : ℝ) :
      IsSolution p q n (ζ n) t ↔ D.sample (n+1) (ζ n) t = 1 := by
    unfold IsSolution Grid.MapData.sample
    have hu (k : Fin (n+1)) : ‖ζ n ^ k.val‖ = 1 := by
      rw [norm_pow,(hζ n).norm'_eq_one (Nat.succ_ne_zero n),one_pow]
    exact iff_of_eq (congrArg (· = (1:ℂ)) (Finset.prod_congr rfl fun k _ =>
      congrArg ((t:ℂ) + ·) (hD _ (hu k))))
  obtain ⟨z,hz,hv⟩ := hsing
  rw [mem_sphere_zero_iff_norm] at hz
  rw [hD z hz] at hv
  have hval : D.val z = a := (eq_neg_of_add_eq_zero_left hv).symm
  obtain ⟨i,hi⟩ := Grid.MapData.fib_of_val (D.hden _ hz) hval
  obtain ⟨B,hB⟩ := hbound
  let htest : Grid.MapData.Tests D := by
    refine ⟨D.realOn hg hz hval,fun n => ζ (n-1),?_,B,?_⟩
    · rintro (_|n) hn
      · exact (lt_irrefl _ hn).elim
      exact hζ n
    · rintro (_|n) hn
      · exact (lt_irrefl _ hn).elim
      obtain ⟨s,hs,hs'⟩ := hB n
      exact ⟨s,hs,fun t => (hs' t).trans (he n t)⟩
  have hc : D.Chosen a := ⟨ζ,x,hζ,ha,fun n => (he n _).mp (hx n)⟩
  exact Grid.MapData.Case.impossible (D := D) (a := a) ⟨htest,hg,hc,i,by rw [hi,hz]⟩
