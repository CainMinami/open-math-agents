import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R4_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R4.H1.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R4.H1.R1
-- Credit: @vince-gonzalez

/-!
# Lattice decay from an inequality about boxes of one fixed size

1. `lost`: for symmetric projections, what is still uneven after one pass is bounded by what the pass took away. The
   argument is that of the detectability lemma (Aharonov, Arad, Landau, Vazirani; Anshu, Arad, Vidick).
2. `avg`: the average over the links of a box is such a projection for the Wilson law (`avg_symm`, `comm`).
3. `decay`: with the box inequality each pass shrinks the variance by a fixed factor and moves the support by a fixed
   distance (`cone`), so two insertions far apart are independent up to an exponentially small error (`cov`).
4. `sites_of_boxes`, `means_of_sites`: this gives small steps at single sites, and then for smeared means.
-/


section
open MeasureTheory Set Filter Function
open scoped Topology InnerProductSpace
noncomputable section


namespace OMA.YMGap.BoxProj

section Color
variable {β : Type*} [Fintype β] [DecidableEq β]

open Classical in
/-- A finite graph with at most `G` neighbours at each vertex has a proper colouring with `G + 1` colours. -/
lemma coloring (R : β → β → Prop) (hR : ∀ a b, R a b → R b a) {G : ℕ}
    (hG : ∀ b, (Finset.univ.filter fun a => R a b).card ≤ G) :
    ∃ c : β → Fin (G + 1), ∀ a b, a ≠ b → R a b → c a ≠ c b := by
  have key : ∀ s : Finset β, ∃ c : β → Fin (G + 1), ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → c a ≠ c b := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun a ha => by simp at ha⟩
    | insert x s hx ih =>
      obtain ⟨c, hc⟩ := ih
      have h1 : ((Finset.univ.filter fun a => R a x).image c).card < (Finset.univ : Finset (Fin (G + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (Finset.card_image_le.trans (hG x))
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
      have hk' : ∀ a, R a x → c a ≠ k := fun a ha h =>
        hk (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, h⟩)
      refine ⟨Function.update c x k, fun a ha b hb hab hr => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · rw [Function.update_self, Function.update_of_ne hab.symm]
        exact (hk' b (hR _ _ hr)).symm
      · rw [Function.update_self, Function.update_of_ne hab]
        exact hk' a hr
      · rw [Function.update_of_ne (show a ≠ x from fun h => hx (by rwa [← h])), Function.update_of_ne (show b ≠ x from fun h => hx (by rwa [← h]))]
        exact hc a ha' b hb' hab hr
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨c, fun a b => hc a (Finset.mem_univ _) b (Finset.mem_univ _)⟩

open Classical in
/-- All vertices in `G + 1` groups without neighbours inside a group. -/
lemma groups (R : β → β → Prop) (hR : ∀ a b, R a b → R b a) {G : ℕ}
    (hG : ∀ b, (Finset.univ.filter fun a => R a b).card ≤ G) :
    ∃ L : List (List β), L.length = G + 1 ∧ (∀ l ∈ L, l.Pairwise fun a b => ¬ R a b) ∧ L.flatten.Nodup ∧ ∀ b, b ∈ L.flatten := by
  obtain ⟨c, hc⟩ := coloring R hR hG
  refine ⟨(List.finRange (G + 1)).map fun k => (Finset.univ.filter fun b => c b = k).toList, by simp, ?_, ?_, fun b => ?_⟩
  · intro l hl
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
    refine (Finset.nodup_toList _).imp_of_mem fun {a b} ha hb hab hr => ?_
    rw [Finset.mem_toList, Finset.mem_filter] at ha hb
    exact hc a b hab hr (ha.2.trans hb.2.symm)
  · rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
      exact Finset.nodup_toList _
    · rw [List.pairwise_map]
      refine (List.nodup_finRange _).imp fun {i j} hij => ?_
      intro b hb hb'
      rw [Finset.mem_toList, Finset.mem_filter] at hb hb'
      exact hij (hb.2.symm.trans hb'.2)
  · refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨c b, List.mem_finRange _, rfl⟩, ?_⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩

end Color

section Run
variable {β V : Type*}

/-- Apply the maps of a list, the last one first. -/
def run (E : β → V → V) : List β → V → V
  | [], f => f
  | b :: l, f => E b (run E l f)

lemma run_append (E : β → V → V) (l l' : List β) (f : V) : run E (l ++ l') f = run E l (run E l' f) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, run, ih]

end Run

section Bound
variable {β V H : Type*} [Fintype β] [DecidableEq β] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (J : V →ₗ[ℂ] H) (E : β → V →ₗ[ℂ] V)

/-- What each map of a list takes away. -/
def res : List β → V → β → ℝ
  | [], _, _ => 0
  | b :: l, f, j => if j = b then ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ else res l f j

lemma res_nonneg (l : List β) (f : V) (j : β) : 0 ≤ res J E l f j := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => unfold res; split_ifs; exacts [norm_nonneg _, ih]

lemma res_off (l : List β) (f : V) (j : β) (h : j ∉ l) : res J E l f j = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold res
    rw [if_neg (show ¬ j = b from fun e => h (by rw [e]; exact List.mem_cons_self)), ih fun e => h (List.mem_cons_of_mem _ e)]

variable (hs : ∀ b f g, ⟪J (E b f), J g⟫_ℂ = ⟪J f, J (E b g)⟫_ℂ) (hi : ∀ b f, E b (E b f) = E b f)
include hs hi

lemma pyth (b : β) (f : V) : ‖J f‖ ^ 2 = ‖J (E b f)‖ ^ 2 + ‖J (f - E b f)‖ ^ 2 := by
  have h : ⟪J (E b f), J (f - E b f)⟫_ℂ = 0 := by rw [hs, map_sub, hi, sub_self, map_zero, inner_zero_right]
  have := norm_add_sq (𝕜 := ℂ) (J (E b f)) (J (f - E b f))
  rw [h, ← map_add, add_sub_cancel] at this
  simpa using this

lemma contr (b : β) (f : V) : ‖J (E b f)‖ ≤ ‖J f‖ := by
  have := pyth J E hs hi b f
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖J (f - E b f)‖]) (norm_nonneg _)

lemma contr' (b : β) (f : V) : ‖J (f - E b f)‖ ≤ ‖J f‖ := by
  have := pyth J E hs hi b f
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖J (E b f)‖]) (norm_nonneg _)

lemma res_sum (l : List β) (hl : l.Nodup) (f : V) :
    ∑ j, res J E l f j ^ 2 = ‖J f‖ ^ 2 - ‖J (run (fun b => E b) l f)‖ ^ 2 := by
  induction l with
  | nil => simp [res, run]
  | cons b l ih =>
    have hb := (List.nodup_cons.1 hl).1
    have h1 : ∀ j, res J E (b :: l) f j ^ 2 = res J E l f j ^ 2 +
        if j = b then ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ ^ 2 else 0 := fun j => by
      by_cases h : j = b
      · subst h; rw [res_off J E l f j hb]; simp [res]
      · simp [res, h]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ih (List.nodup_cons.1 hl).2, Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ _)]
    have := pyth J E hs hi b (run (fun b => E b) l f)
    simp only [run]
    linarith

variable (R : β → β → Prop) [DecidableRel R] (hc : ∀ a b, ¬ R a b → ∀ f, J (E a (E b f)) = J (E b (E a f)))
include hc

lemma far (l : List β) (hl : l.Nodup) (f : V) (b : β) (hb : b ∈ l) :
    ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ ≤ ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E l f j := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    set ψ := run (fun b => E b) l f with hψ
    have hr : run (fun b => E b) (a :: l) f = E a ψ := rfl
    rw [hr]
    by_cases hab : b = a
    · subst hab
      rw [hi, sub_self, map_zero, norm_zero]
      exact Finset.sum_nonneg fun j _ => res_nonneg J E _ f j
    have hb' : b ∈ l := (List.mem_cons.1 hb).resolve_left hab
    have h0 := ih hl' hb'
    have hmono : ∀ j, res J E l f j ≤ res J E (a :: l) f j := fun j => by
      by_cases h : j = a
      · subst h; rw [res_off J E l f j ha]; exact res_nonneg J E _ f j
      · simp [res, h]
    by_cases hR : R a b
    · have h1 : ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E (a :: l) f j =
          (∑ j ∈ Finset.univ.filter (fun j => R j b), res J E l f j) + ‖J (ψ - E a ψ)‖ := by
        have h2 : ∀ j, res J E (a :: l) f j = res J E l f j + if j = a then ‖J (ψ - E a ψ)‖ else 0 := fun j => by
          by_cases h : j = a
          · subst h; rw [res_off J E l f j ha]; simp [res, hψ]
          · simp [res, h]
        simp_rw [h2]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ a, if_pos (by simp [hR])]
      rw [h1]
      have e : E a ψ - E b (E a ψ) = (ψ - E b ψ) - ((ψ - E a ψ) - E b (ψ - E a ψ)) := by rw [map_sub]; abel
      rw [e, map_sub]
      exact (norm_sub_le _ _).trans (add_le_add h0 (contr' J E hs hi b _))
    · have e : J (E a ψ - E b (E a ψ)) = J (E a (ψ - E b ψ)) := by
        rw [map_sub J, map_sub (E a), map_sub J, hc a b hR]
      rw [e]
      exact (contr J E hs hi a _).trans (h0.trans (Finset.sum_le_sum fun j _ => hmono j))

/-- **One pass through all boxes**: what is still uneven is bounded by what was lost. -/
theorem lost (hR : ∀ a b, R a b → R b a) {G : ℕ} (hG : ∀ b, (Finset.univ.filter fun a => R a b).card ≤ G)
    (l : List β) (hl : l.Nodup) (hm : ∀ b, b ∈ l) (f : V) :
    ∑ b, ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ ^ 2 ≤
      (G : ℝ) ^ 2 * (‖J f‖ ^ 2 - ‖J (run (fun b => E b) l f)‖ ^ 2) := by
  have h1 : ∀ b, ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ ^ 2 ≤
      G * ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E l f j ^ 2 := fun b => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (far J E hs hi R hc l hl f b (hm b)) 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
  rw [← Finset.mul_sum]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, ← res_sum J E hs hi l hl f, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : (Finset.univ.filter fun b => R j b) = Finset.univ.filter fun b => R b j := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hR _ _, hR _ _⟩
  rw [this]
  exact_mod_cast hG j

end Bound
end OMA.YMGap.BoxProj
end

section
open MeasureTheory Set Filter Function
open scoped Topology ComplexConjugate
noncomputable section

namespace OMA.YMGap.BoxAvg
variable {ι X : Type*} [Fintype ι]

open Classical in
/-- Replace the variables in a box. -/
def gl (b : Set ι) (U V : ι → X) : ι → X := fun e => if e ∈ b then V e else U e

lemma gl_in {b : Set ι} {e : ι} (h : e ∈ b) (U V : ι → X) : gl b U V e = V e := if_pos h
lemma gl_out {b : Set ι} {e : ι} (h : e ∉ b) (U V : ι → X) : gl b U V e = U e := if_neg h

/-- A function of the variables in `S` only. -/
def Dep {Y : Type*} (S : Set ι) (f : (ι → X) → Y) : Prop := ∀ U V, (∀ e ∈ S, U e = V e) → f U = f V

lemma Dep.mono {Y : Type*} {S S' : Set ι} {f : (ι → X) → Y} (h : Dep S f) (hS : S ⊆ S') : Dep S' f :=
  fun U V e => h U V fun i hi => e i (hS hi)

lemma dep_gl {Y : Type*} {b : Set ι} {f : (ι → X) → Y} (h : Dep bᶜ f) (U V : ι → X) : f (gl b U V) = f U :=
  h _ _ fun _ he => gl_out he U V

/-- Exchange the variables in a box. -/
def sw (b : Set ι) (q : (ι → X) × (ι → X)) : (ι → X) × (ι → X) := (gl b q.1 q.2, gl b q.2 q.1)

lemma gl_sw (b : Set ι) (U V : ι → X) : gl b (gl b U V) (gl b V U) = U := by
  funext e
  by_cases h : e ∈ b
  · rw [gl_in h, gl_in h]
  · rw [gl_out h, gl_out h]

variable [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]

lemma sw_pres (b : Set ι) : MeasurePreserving (sw b)
    ((Measure.pi fun _ : ι => m).prod (Measure.pi fun _ : ι => m)) ((Measure.pi fun _ : ι => m).prod (Measure.pi fun _ : ι => m)) := by
  classical
  have h1 := measurePreserving_arrowProdEquivProdArrow X X ι (fun _ => m) (fun _ => m)
  have h2 : MeasurePreserving (fun (a : ι → X × X) i => (if i ∈ b then Prod.swap else id) (a i))
      (Measure.pi fun _ : ι => m.prod m) (Measure.pi fun _ : ι => m.prod m) := by
    refine measurePreserving_pi (fun _ : ι => m.prod m) (fun _ : ι => m.prod m) (fun i => ?_)
    by_cases h : i ∈ b
    · simp only [h, if_true]; exact Measure.measurePreserving_swap
    · simp only [h, if_false]; exact MeasurePreserving.id _
  have h3 := (h1.comp h2).comp (h1.symm _)
  convert h3 using 1
  funext q
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change gl b q.1 q.2 i = ((if i ∈ b then Prod.swap else id) (q.1 i, q.2 i)).1
    by_cases h : i ∈ b
    · rw [gl_in h, if_pos h]; rfl
    · rw [gl_out h, if_neg h]; rfl
  · change gl b q.2 q.1 i = ((if i ∈ b then Prod.swap else id) (q.1 i, q.2 i)).2
    by_cases h : i ∈ b
    · rw [gl_in h, if_pos h]; rfl
    · rw [gl_out h, if_neg h]; rfl

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]

lemma gl_cont (b : Set ι) : Continuous fun q : (ι → X) × (ι → X) => gl b q.1 q.2 := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ b
  · simp only [gl_in h]; fun_prop
  · simp only [gl_out h]; fun_prop

lemma par_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → X) → (ι → X) → E) (hF : Continuous (uncurry F)) :
    Continuous fun U => ∫ V, F U V ∂(Measure.pi fun _ : ι => m) := by
  have := continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : ι => m) hF (isCompact_univ : IsCompact (univ : Set (ι → X)))
  simpa using this

lemma int_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {F : Z → E} (hF : Continuous F) : Integrable F μ := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  exact Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun z => hC _ ⟨z, rfl⟩)

variable (b : Set ι) (u : C(ι → X, ℝ)) (hu : ∀ U, 0 < u U)

/-- The total weight of a box. -/
def tot (U : ι → X) : ℝ := ∫ V, u (gl b U V) ∂(Measure.pi fun _ : ι => m)

lemma tot_cont : Continuous (tot m b u) := par_cont m (fun U V => u (gl b U V)) (u.continuous.comp (gl_cont b))

include hu in
lemma tot_pos (U : ι → X) : 0 < tot m b u U := by
  have hc : Continuous fun V => u (gl b U V) := u.continuous.comp ((gl_cont b).comp (Continuous.prodMk continuous_const continuous_id))
  refine (integral_pos_iff_support_of_nonneg (fun V => (hu _).le) (int_cont _ hc)).2 ?_
  rw [show (support fun V => u (gl b U V)) = univ from eq_univ_of_forall fun V => (hu _).ne', measure_univ]
  exact one_pos

lemma gl_gl (U V W : ι → X) : gl b (gl b U V) W = gl b U W := by
  funext e
  by_cases h : e ∈ b
  · rw [gl_in h, gl_in h]
  · rw [gl_out h, gl_out h, gl_out h]

lemma tot_gl (U V : ι → X) : tot m b u (gl b U V) = tot m b u U := by
  unfold tot; simp_rw [gl_gl]

/-- The average over the variables of a box, the others kept fixed. -/
def avg : C(ι → X, ℂ) →ₗ[ℂ] C(ι → X, ℂ) where
  toFun f := ⟨fun U => ((tot m b u U : ℝ) : ℂ)⁻¹ * ∫ V, f (gl b U V) * (u (gl b U V) : ℂ) ∂(Measure.pi fun _ : ι => m),
    ((Complex.continuous_ofReal.comp (tot_cont m b u)).inv₀ fun U => Complex.ofReal_ne_zero.2 (tot_pos m b u hu U).ne').mul
      (par_cont m (fun U V => f (gl b U V) * (u (gl b U V) : ℂ))
      ((f.continuous.comp (gl_cont b)).mul (Complex.continuous_ofReal.comp (u.continuous.comp (gl_cont b)))))⟩
  map_add' f g := by
    ext U
    have hc : ∀ f : C(ι → X, ℂ), Integrable (fun V => f (gl b U V) * (u (gl b U V) : ℂ)) (Measure.pi fun _ : ι => m) := fun f =>
      int_cont _ ((f.continuous.mul (Complex.continuous_ofReal.comp u.continuous)).comp ((gl_cont b).comp (Continuous.prodMk continuous_const continuous_id)))
    change _ * (∫ V, (f (gl b U V) + g (gl b U V)) * _ ∂_) = _ * (∫ V, _ ∂_) + _ * (∫ V, _ ∂_)
    simp_rw [add_mul]
    rw [integral_add (hc f) (hc g), mul_add]
  map_smul' c f := by
    ext U
    change _ * (∫ V, (c * f (gl b U V)) * _ ∂_) = c * (_ * (∫ V, _ ∂_))
    simp_rw [mul_assoc]
    rw [integral_const_mul]; ring

lemma avg_apply (f : C(ι → X, ℂ)) (U : ι → X) : avg m b u hu f U =
    ((tot m b u U : ℝ) : ℂ)⁻¹ * ∫ V, f (gl b U V) * (u (gl b U V) : ℂ) ∂(Measure.pi fun _ : ι => m) := rfl

lemma avg_mul {h : C(ι → X, ℂ)} (hh : Dep bᶜ h) (f : C(ι → X, ℂ)) : avg m b u hu (h * f) = h * avg m b u hu f := by
  ext U
  rw [ContinuousMap.mul_apply, avg_apply, avg_apply]
  simp_rw [ContinuousMap.mul_apply, dep_gl hh, mul_assoc]
  rw [integral_const_mul]; ring

lemma avg_one : avg m b u hu 1 = 1 := by
  ext U
  rw [avg_apply]
  simp_rw [ContinuousMap.one_apply, one_mul]
  rw [integral_complex_ofReal]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (tot_pos m b u hu U).ne')

lemma avg_off {h : C(ι → X, ℂ)} (hh : Dep bᶜ h) : avg m b u hu h = h := by
  have := avg_mul m b u hu hh 1
  rwa [mul_one, avg_one, mul_one] at this

lemma avg_star (f : C(ι → X, ℂ)) : avg m b u hu (star f) = star (avg m b u hu f) := by
  ext U
  rw [ContinuousMap.star_apply, avg_apply, avg_apply, star_mul']
  congr 1
  · simp
  · refine Eq.trans ?_ (integral_conj (f := fun V => f (gl b U V) * (u (gl b U V) : ℂ)))
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    change star (f (gl b U V)) * _ = (starRingEnd ℂ) (f (gl b U V) * _)
    rw [map_mul, Complex.conj_ofReal]; rfl

lemma avg_dep {S D : Set ι} {f : C(ι → X, ℂ)} (hf : Dep S f) (hD : Dep D u) : Dep ((S ∪ D) \ b) (avg m b u hu f) := fun U U' h => by
  have h1 : ∀ V, ∀ e ∈ S ∪ D, gl b U V e = gl b U' V e := fun V e he => by
    by_cases hb : e ∈ b
    · rw [gl_in hb, gl_in hb]
    · rw [gl_out hb, gl_out hb]; exact h e ⟨he, hb⟩
  have h2 : ∀ V, f (gl b U V) = f (gl b U' V) := fun V => hf _ _ fun e he => h1 V e (Or.inl he)
  have h3 : ∀ V, u (gl b U V) = u (gl b U' V) := fun V => hD _ _ fun e he => h1 V e (Or.inr he)
  rw [avg_apply, avg_apply, tot, tot]
  simp_rw [h2, h3]

lemma avg_dep_off (f : C(ι → X, ℂ)) : Dep bᶜ (avg m b u hu f) :=
  (avg_dep m b u hu (S := univ) (D := univ) (fun U V h => by rw [show U = V from funext fun e => h e trivial])
    (fun U V h => by rw [show U = V from funext fun e => h e trivial])).mono fun _ he => he.2

lemma avg_idem (f : C(ι → X, ℂ)) : avg m b u hu (avg m b u hu f) = avg m b u hu f := avg_off m b u hu (avg_dep_off m b u hu f)

/-- The average of a box is symmetric for a weight that splits. -/
lemma avg_symm {t : C(ι → X, ℝ)} (ht : Dep bᶜ t) (f g : C(ι → X, ℂ)) :
    ∫ U, avg m b u hu f U * g U * ((u U * t U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m) =
      ∫ U, f U * avg m b u hu g U * ((u U * t U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m) := by
  let Φ : C(ι → X, ℂ) → C(ι → X, ℂ) → (ι → X) × (ι → X) → ℂ := fun f g q =>
    ((tot m b u q.1 : ℝ) : ℂ)⁻¹ * (f (gl b q.1 q.2) * (u (gl b q.1 q.2) : ℂ)) * (g q.1 * ((u q.1 * t q.1 : ℝ) : ℂ))
  have hc : ∀ f g, Continuous (Φ f g) := fun f g => by
    have h1 : Continuous fun q : (ι → X) × (ι → X) => ((tot m b u q.1 : ℝ) : ℂ)⁻¹ :=
      (Complex.continuous_ofReal.comp ((tot_cont m b u).comp continuous_fst)).inv₀ fun q => Complex.ofReal_ne_zero.2 (tot_pos m b u hu q.1).ne'
    have h2 := (f.continuous.mul (Complex.continuous_ofReal.comp u.continuous)).comp (gl_cont (X := X) b)
    have h3 := (g.continuous.mul (Complex.continuous_ofReal.comp (u.continuous.mul t.continuous))).comp (continuous_fst (X := ι → X) (Y := ι → X))
    exact (h1.mul h2).mul h3
  have hi : ∀ f g, ∫ U, avg m b u hu f U * g U * ((u U * t U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m) =
      ∫ q, Φ f g q ∂((Measure.pi fun _ : ι => m).prod (Measure.pi fun _ : ι => m)) := fun f g => by
    rw [integral_prod _ (int_cont _ (hc f g))]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [Φ]
    rw [integral_mul_const, integral_const_mul, avg_apply, mul_assoc]
  have hr : ∀ U, f U * avg m b u hu g U * ((u U * t U : ℝ) : ℂ) = avg m b u hu g U * f U * ((u U * t U : ℝ) : ℂ) := fun U => by ring
  simp_rw [hr]
  rw [hi, hi]
  have hp := sw_pres m b
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (hc f g).aestronglyMeasurable, hp.map_eq]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Φ, sw]
  rw [gl_sw, tot_gl, dep_gl ht]
  push_cast
  ring

end OMA.YMGap.BoxAvg
end

section
open MeasureTheory Set Filter Function OMA.YMGap.BoxProj OMA.YMGap.BoxAvg
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section

namespace OMA.YMGap.BoxDecay
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι) (hBD : ∀ b, B b ⊆ D b)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))

/-- The average over a box. -/
abbrev E (b : β) : C(ι → X, ℂ) →ₗ[ℂ] C(ι → X, ℂ) := avg m (B b) (u b) (hu b)

/-- Two boxes that feel each other. -/
def R (a b : β) : Prop := (D a ∩ B b).Nonempty ∨ (D b ∩ B a).Nonempty

lemma R_symm (a b : β) (h : R B D a b) : R B D b a := h.symm

/-- Continuous functions as square integrable functions. -/
def J : C(ι → X, ℂ) →ₗ[ℂ] Lp ℂ 2 μ := (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap

lemma J_inner (f g : C(ι → X, ℂ)) : ⟪J μ f, J μ g⟫_ℂ = ∫ U, (g * star f) U ∂μ := ContinuousMap.inner_toLp (𝕜 := ℂ) μ f g

lemma J_norm (f : C(ι → X, ℂ)) : ‖J μ f‖ ^ 2 = ∫ U, ‖f U‖ ^ 2 ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (J μ f)
  rw [J_inner] at h
  have h1 : ∀ U, (f * star f) U = ((‖f U‖ ^ 2 : ℝ) : ℂ) := fun U => by
    change f U * (starRingEnd ℂ) (f U) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1] at h
  rw [integral_complex_ofReal] at h
  rw [← Complex.ofReal_inj, h]
  push_cast
  rfl

lemma Eoff (b : β) (f : C(ι → X, ℂ)) : Dep (B b)ᶜ (E m B u hu b f) := avg_dep_off m (B b) (u b) (hu b) f

/-- One pass through a list of boxes. -/
abbrev rn (l : List β) (f : C(ι → X, ℂ)) : C(ι → X, ℂ) := run (V := C(ι → X, ℂ)) (fun b f => E m B u hu b f) l f

include ht hμ in
lemma adj (b : β) (f g : C(ι → X, ℂ)) : ∫ U, (E m B u hu b f * g) U ∂μ = ∫ U, (f * E m B u hu b g) U ∂μ := by
  rw [hμ b, hμ b]
  exact avg_symm m (B b) (u b) (hu b) (ht b) f g

include ht hμ in
lemma symm (b : β) (f g : C(ι → X, ℂ)) : ⟪J μ (E m B u hu b f), J μ g⟫_ℂ = ⟪J μ f, J μ (E m B u hu b g)⟫_ℂ := by
  rw [J_inner, J_inner, ← avg_star]
  exact (adj m B u t hu ht μ hμ b g (star f)).symm

include ht hμ in
lemma mean_E (b : β) (f : C(ι → X, ℂ)) : ∫ U, E m B u hu b f U ∂μ = ∫ U, f U ∂μ := by
  have := adj m B u t hu ht μ hμ b f 1
  rw [avg_one, mul_one, mul_one] at this
  exact this

include huD in
lemma keep {a b : β} (h : ¬ R B D a b) {f : C(ι → X, ℂ)} (hf : Dep (B b)ᶜ f) : Dep (B b)ᶜ (E m B u hu a f) := by
  refine (avg_dep m (B a) (u a) (hu a) hf (huD a)).mono fun e he => ?_
  rcases he.1 with h1 | h1
  · exact h1
  · exact fun h2 => h (Or.inl ⟨e, h1, h2⟩)

include huD ht hμ in
/-- Averages over boxes that do not feel each other commute. -/
lemma comm (a b : β) (hab : ¬ R B D a b) (f : C(ι → X, ℂ)) :
    J μ (E m B u hu a (E m B u hu b f)) = J μ (E m B u hu b (E m B u hu a f)) := by
  have hba : ¬ R B D b a := fun h => hab h.symm
  have sub : ∀ (S : Set ι) (p q : C(ι → X, ℂ)), Dep S p → Dep S q → Dep S (p - q : C(ι → X, ℂ)) := fun S p q hp hq U V h => by
    rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hp U V h, hq U V h]
  set h := E m B u hu a (E m B u hu b f) - E m B u hu b (E m B u hu a f) with hh
  have ha : E m B u hu a h = h := avg_off _ _ _ _ (sub _ _ _ (Eoff m B u hu a _) (keep m B D u hu huD hba (Eoff m B u hu a _)))
  have hb : E m B u hu b h = h := avg_off _ _ _ _ (sub _ _ _ (keep m B D u hu huD hab (Eoff m B u hu b _)) (Eoff m B u hu b _))
  have s := symm m B u t hu ht μ hμ
  have h0 : ⟪J μ h, J μ h⟫_ℂ = 0 := by
    have w : ∀ p q z : C(ι → X, ℂ), ⟪J μ (p - q), J μ z⟫_ℂ = ⟪J μ p, J μ z⟫_ℂ - ⟪J μ q, J μ z⟫_ℂ := fun p q z => by
      rw [map_sub, inner_sub_left]
    refine (w _ _ h).trans ?_
    rw [s, s, s, s, ha, hb, ha, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  exact inner_self_eq_zero.1 h0

variable (τ : ι → ℕ) (q : ℕ) (hq : ∀ b h, (∃ e ∈ B b, τ e ≤ h) → ∀ e ∈ D b, τ e ≤ h + q)

include hBD huD ht hμ hq in
/-- A group of boxes that do not feel each other moves the support by one step. -/
lemma cone_group (l : List β) (hl : l.Pairwise fun a b => ¬ R B D a b) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + q < τ e) :
    Dep {e | τ e ≤ h + q} (rn m B u hu l f) ∧ ∫ U, (A * rn m B u hu l f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  have key : ∃ S : Set ι, Dep S (rn m B u hu l f) ∧ (∀ e ∈ S, τ e ≤ h + q) ∧
      (∀ b', (∀ b ∈ l, ¬ R B D b' b) → (∀ e ∈ B b', ¬ τ e ≤ h) → ∀ e ∈ B b', e ∉ S) ∧
      ∫ U, (A * rn m B u hu l f) U ∂μ = ∫ U, (A * f) U ∂μ := by
    induction l with
    | nil => exact ⟨_, hf, fun e he => le_trans he (Nat.le_add_right _ _), fun b' _ h2 e he => h2 e he, rfl⟩
    | cons a l ih =>
      obtain ⟨hla, hl'⟩ := List.pairwise_cons.1 hl
      obtain ⟨S, s1, s2, s3, s4⟩ := ih hl'
      by_cases hm : ∃ e ∈ B a, τ e ≤ h
      · have h5 := hq a h hm
        refine ⟨S ∪ D a, (avg_dep m (B a) (u a) (hu a) s1 (huD a)).mono fun e he => he.1, ?_, ?_, ?_⟩
        · rintro e (he | he)
          exacts [s2 e he, h5 e he]
        · rintro b' h1 h2 e he (h3 | h3)
          · exact s3 b' (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2 e he h3
          · exact h1 a List.mem_cons_self (Or.inr ⟨e, h3, he⟩)
        · refine Eq.trans ?_ s4
          have hA' : E m B u hu a A = A := avg_off _ _ _ _ (hA.mono fun e he hb => absurd (h5 e (hBD a hb)) (not_le.2 (hSA e he)))
          have := adj m B u t hu ht μ hμ a A (rn m B u hu l f)
          rw [hA'] at this
          exact this.symm
      · have h6 : E m B u hu a (rn m B u hu l f) = rn m B u hu l f :=
          avg_off _ _ _ _ (s1.mono fun e he hb => s3 a hla (fun e he h => hm ⟨e, he, h⟩) e hb he)
        refine ⟨S, ?_, s2, fun b' h1 h2 => s3 b' (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2, ?_⟩
        · change Dep S (E m B u hu a (rn m B u hu l f)); rw [h6]; exact s1
        · change ∫ U, (A * E m B u hu a (rn m B u hu l f)) U ∂μ = _; rw [h6]; exact s4
  obtain ⟨S, s1, s2, _, s4⟩ := key
  exact ⟨s1.mono s2, s4⟩

include hBD huD ht hμ hq in
lemma cone_pass (L : List (List β)) (hL : ∀ l ∈ L, l.Pairwise fun a b => ¬ R B D a b) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + L.length * q < τ e) :
    Dep {e | τ e ≤ h + L.length * q} (rn m B u hu L.flatten f) ∧
      ∫ U, (A * rn m B u hu L.flatten f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  induction L with
  | nil => exact ⟨hf.mono fun e he => le_trans he (Nat.le_add_right _ _), rfl⟩
  | cons l L ih =>
    have e1 : h + (l :: L).length * q = h + L.length * q + q := by rw [List.length_cons]; ring
    rw [e1] at hSA ⊢
    obtain ⟨a1, a2⟩ := ih (fun l hl => hL l (List.mem_cons_of_mem _ hl)) fun e he => (Nat.le_add_right _ _).trans_lt (hSA e he)
    rw [List.flatten_cons, show rn m B u hu (l ++ L.flatten) f = rn m B u hu l (rn m B u hu L.flatten f) from run_append _ _ _ _]
    obtain ⟨b1, b2⟩ := cone_group m B D hBD u t hu huD ht μ hμ τ q hq l (hL l List.mem_cons_self) a1 hA hSA
    exact ⟨b1, b2.trans a2⟩

include hBD huD ht hμ hq in
lemma cone (L : List (List β)) (hL : ∀ l ∈ L, l.Pairwise fun a b => ¬ R B D a b) (k : ℕ) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + k * (L.length * q) < τ e) :
    Dep {e | τ e ≤ h + k * (L.length * q)} ((rn m B u hu L.flatten)^[k] f) ∧
      ∫ U, (A * (rn m B u hu L.flatten)^[k] f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  induction k with
  | zero => exact ⟨hf.mono fun e he => le_trans he (Nat.le_add_right _ _), rfl⟩
  | succ k ih =>
    have e1 : h + (k + 1) * (L.length * q) = h + k * (L.length * q) + L.length * q := by ring
    rw [e1] at hSA ⊢
    obtain ⟨a1, a2⟩ := ih fun e he => (Nat.le_add_right _ _).trans_lt (hSA e he)
    rw [Function.iterate_succ_apply']
    obtain ⟨b1, b2⟩ := cone_pass m B D hBD u t hu huD ht μ hμ τ q hq L hL a1 hA hSA
    exact ⟨b1, b2.trans a2⟩

lemma run_sub (l : List β) (f g : C(ι → X, ℂ)) :
    rn m B u hu l (f - g) = rn m B u hu l f - rn m B u hu l g := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rn, run] at ih ⊢; rw [ih, map_sub]

lemma run_const (l : List β) (c : ℂ) : rn m B u hu l (ContinuousMap.const (ι → X) c) = ContinuousMap.const (ι → X) c := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rn, run] at ih ⊢; rw [ih]; exact avg_off _ _ _ _ fun _ _ _ => rfl

include ht hμ in
lemma run_mean (l : List β) (f : C(ι → X, ℂ)) : ∫ U, rn m B u hu l f U ∂μ = ∫ U, f U ∂μ := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rn, run] at ih ⊢; rw [mean_E m B u t hu ht μ hμ, ih]

open Classical in
include hBD hu huD ht hμ hq in
/-- **Decay from an inequality about boxes.** -/
theorem decay {G : ℕ} (hG : ∀ b, (Finset.univ.filter fun a => R B D a b).card ≤ G) {C : ℝ} (hC : 0 ≤ C)
    {h k : ℕ} (hP : ∀ (F : C(ι → X, ℂ)) (F' : β → C(ι → X, ℂ)), Dep {e | τ e ≤ h + k * ((G + 1) * q)} F → (∀ b, Dep (B b)ᶜ (F' b)) →
      ∫ U, ‖F U - ∫ V, F V ∂μ‖ ^ 2 ∂μ ≤ C * ∑ b, ∫ U, ‖F U - F' b U‖ ^ 2 ∂μ)
    {M : ℝ} (hM : 0 ≤ M) {A A' : C(ι → X, ℂ)} {b0 b1 : β}
    (h0 : ∀ F : C(ι → X, ℂ), Dep (B b0)ᶜ F → ‖∫ U, (A * F) U ∂μ‖ ^ 2 ≤ M * ∫ U, ‖F U‖ ^ 2 ∂μ)
    (h1 : ∀ F : C(ι → X, ℂ), Dep (B b1)ᶜ F → ‖∫ U, (A' * F) U ∂μ‖ ^ 2 ≤ M * ∫ U, ‖F U‖ ^ 2 ∂μ)
    {SA : Set ι} (hA : Dep SA A) (hA' : Dep {e | τ e ≤ h} A') (hb1 : ∀ e ∈ D b1, τ e ≤ h)
    (hs : ∀ e ∈ SA ∪ B b0, h + k * ((G + 1) * q) < τ e) :
    ‖∫ U, (A * A') U ∂μ - (∫ U, A U ∂μ) * ∫ U, A' U ∂μ‖ ^ 2 ≤ M ^ 2 * (C * G ^ 2 / (1 + C * G ^ 2)) ^ k := by
  obtain ⟨L, l1, l2, l3, l4⟩ := groups (R B D) (fun a b h => R_symm B D a b h) hG
  set T := rn m B u hu L.flatten with hT
  set f := E m B u hu b1 A' with hf
  set c := ∫ U, A' U ∂μ with hc
  have f1 : Dep {e | τ e ≤ h} f := (avg_dep m (B b1) (u b1) (hu b1) hA' (huD b1)).mono fun e he => he.1.elim id (hb1 e)
  have cA := cone m B D hBD u t hu huD ht μ hμ τ q hq L l2 k f1 hA (by rw [l1]; exact fun e he => hs e (Or.inl he))
  rw [l1, ← hT] at cA
  have off : Dep (B b0)ᶜ (T^[k] f) := cA.1.mono fun e he hb => absurd he (not_le.2 (hs e (Or.inr hb)))
  have pair : ∫ U, (A * T^[k] f) U ∂μ = ∫ U, (A * A') U ∂μ := by
    rw [cA.2]
    have hA1 : E m B u hu b1 A = A := avg_off _ _ _ _ (hA.mono fun e he hb =>
      absurd (hb1 e (hBD b1 hb)) (not_le.2 ((Nat.le_add_right _ _).trans_lt (hs e (Or.inl he)))))
    have := adj m B u t hu ht μ hμ b1 A A'
    rw [hA1] at this
    exact this.symm
  have it : ∀ k, T^[k] (f - ContinuousMap.const (ι → X) c) = T^[k] f - ContinuousMap.const (ι → X) c := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hT, run_sub, run_const, Function.iterate_succ_apply']
  have mean : ∀ k, ∫ U, (T^[k] (f - ContinuousMap.const (ι → X) c)) U ∂μ = 0 := fun k => by
    induction k with
    | zero =>
      change ∫ U, (f U - c) ∂μ = 0
      rw [integral_sub (int_cont μ f.continuous) (integrable_const c), mean_E m B u t hu ht μ hμ, integral_const]
      simp [hc]
    | succ k ih => rw [Function.iterate_succ_apply', hT, run_mean m B u t hu ht μ hμ, ← hT, ih]
  have sup : ∀ j, j ≤ k → Dep {e | τ e ≤ h + k * ((G + 1) * q)} (T^[j] (f - ContinuousMap.const (ι → X) c)) := fun j hj => by
    have a1 := (cone m B D hBD u t hu huD ht μ hμ τ q hq L l2 j f1 (A := 1) (SA := ∅) (fun _ _ _ => rfl) (fun e he => absurd he (notMem_empty e))).1
    rw [l1, ← hT] at a1
    have a2 := a1.mono (S' := {e | τ e ≤ h + k * ((G + 1) * q)}) fun e he => le_trans he (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
    rw [it j]
    exact fun U V h => by rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, a2 U V h]; rfl
  have one : ∀ ψ : C(ι → X, ℂ), Dep {e | τ e ≤ h + k * ((G + 1) * q)} (T ψ) → ∫ U, T ψ U ∂μ = 0 → ‖J μ (T ψ)‖ ^ 2 ≤ C * G ^ 2 / (1 + C * G ^ 2) * ‖J μ ψ‖ ^ 2 := fun ψ hd hψ => by
    have a1 := hP (T ψ) (fun b => E m B u hu b (T ψ)) hd fun b => Eoff m B u hu b _
    rw [hψ] at a1
    simp_rw [sub_zero] at a1
    have a2 : ∀ b, ∫ U, ‖T ψ U - E m B u hu b (T ψ) U‖ ^ 2 ∂μ = ‖J μ (T ψ - E m B u hu b (T ψ))‖ ^ 2 := fun b => (J_norm μ (T ψ - E m B u hu b (T ψ))).symm
    simp_rw [a2] at a1
    rw [← J_norm] at a1
    have a3 := lost (J μ) (fun b => E m B u hu b) (symm m B u t hu ht μ hμ) (fun b f => avg_idem ..) (R B D)
      (comm m B D u t hu huD ht μ hμ) (fun a b h => R_symm B D a b h) hG L.flatten l3 l4 ψ
    have a4 := a1.trans (mul_le_mul_of_nonneg_left a3 hC)
    have p : 0 < 1 + C * (G : ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ p]
    linarith
  have all : ∀ j, j ≤ k → ‖J μ (T^[j] (f - ContinuousMap.const (ι → X) c))‖ ^ 2 ≤ (C * G ^ 2 / (1 + C * G ^ 2)) ^ j * ‖J μ (f - ContinuousMap.const (ι → X) c)‖ ^ 2 := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := mean (j + 1)
      have hd := sup (j + 1) hj
      rw [Function.iterate_succ_apply'] at this hd ⊢
      refine (one _ hd this).trans ?_
      rw [pow_succ' (C * (G : ℝ) ^ 2 / (1 + C * G ^ 2)) j, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (by positivity)
  have start : ‖J μ (f - ContinuousMap.const (ι → X) c)‖ ^ 2 ≤ M := by
    have b1' : ‖J μ (f - ContinuousMap.const (ι → X) c)‖ ^ 2 ≤ ‖J μ f‖ ^ 2 := by
      have o : ⟪J μ (f - ContinuousMap.const (ι → X) c), J μ (ContinuousMap.const (ι → X) c)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, J_inner]
        have := mean 0
        have e : ∀ U, ((f - ContinuousMap.const (ι → X) c) * star (ContinuousMap.const (ι → X) c)) U = (f - ContinuousMap.const (ι → X) c) U * star c := fun U => rfl
        simp_rw [e]
        rw [integral_mul_const]
        simp only [Function.iterate_zero, id_eq] at this
        rw [this, zero_mul, map_zero]
      have := norm_add_sq (𝕜 := ℂ) (J μ (f - ContinuousMap.const (ι → X) c)) (J μ (ContinuousMap.const (ι → X) c))
      rw [o, ← map_add, sub_add_cancel] at this
      simp only [map_zero, mul_zero, add_zero] at this
      nlinarith [sq_nonneg ‖J μ (ContinuousMap.const (ι → X) c)‖]
    refine b1'.trans ?_
    have b2 := h1 (star f) (fun U V h => congrArg star (avg_dep_off m (B b1) (u b1) (hu b1) A' U V h))
    have b3 : ∫ U, (A' * star f) U ∂μ = ((‖J μ f‖ ^ 2 : ℝ) : ℂ) := by
      have e1 := adj m B u t hu ht μ hμ b1 A' (star f)
      rw [hf, ← avg_star, avg_idem, avg_star, ← hf] at e1
      rw [← e1, ← J_inner, inner_self_eq_norm_sq_to_K]
      norm_cast
    have b4 : ∫ U, ‖(star f) U‖ ^ 2 ∂μ = ‖J μ f‖ ^ 2 := by
      rw [J_norm]
      exact integral_congr_ae (Eventually.of_forall fun U => by change ‖star (f U)‖ ^ 2 = _; rw [norm_star])
    rw [b3, b4, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq (‖J μ f‖ ^ 2)] at b2
    by_cases z : ‖J μ f‖ ^ 2 = 0
    · rw [z]; exact hM
    · exact le_of_mul_le_mul_right b2 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm z))
  have fin := h0 (T^[k] (f - ContinuousMap.const (ι → X) c)) (by
    rw [it k]
    exact fun U V h => by rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, off U V h]; rfl)
  rw [← J_norm] at fin
  have e5 : ∫ U, (A * T^[k] (f - ContinuousMap.const (ι → X) c)) U ∂μ = ∫ U, (A * A') U ∂μ - (∫ U, A U ∂μ) * c := by
    rw [it k, mul_sub, ← pair]
    change ∫ U, ((A * T^[k] f) U - A U * c) ∂μ = _
    rw [integral_sub (int_cont μ (A * T^[k] f).continuous) ((int_cont μ A.continuous).mul_const c), integral_mul_const]
  rw [e5] at fin
  refine fin.trans ?_
  rw [sq M, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((all k le_rfl).trans (mul_le_mul_of_nonneg_left start (by positivity))).trans_eq (mul_comm _ _)) hM

end OMA.YMGap.BoxDecay
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function OMA.YMGap.BoxAvg
open scoped Topology
noncomputable section

namespace OMA.YMGap.BoxWilson

section Group
variable (g : GaugeGroup)

lemma unit_compact (n : ℕ) : IsCompact {A : Matrix (Fin n) (Fin n) ℂ | A ∈ Matrix.unitaryGroup (Fin n) ℂ} := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin n => Set.pi univ fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine h1.of_isClosed_subset ?_ fun A hA i _ j _ => ?_
  · have h2 : {A : Matrix (Fin n) (Fin n) ℂ | A ∈ Matrix.unitaryGroup (Fin n) ℂ} = {A : Matrix (Fin n) (Fin n) ℂ | A * star A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff
    rw [h2]
    have c : Continuous fun A : Matrix (Fin n) (Fin n) ℂ => A * star A := by
      change Continuous fun A : Matrix (Fin n) (Fin n) ℂ => A * A.conjTranspose
      fun_prop
    exact isClosed_eq c continuous_const
  · rw [mem_closedBall_zero_iff]; exact entry_norm_bound_of_unitary hA i j

instance : CompactSpace (UnitaryRepresentation g.n) := isCompact_iff_compactSpace.1 (unit_compact (g.n + 1))

instance : CompactSpace g.image := isCompact_iff_compactSpace.1 g.imageClosed.isCompact

instance : SecondCountableTopology g.image := by
  have h0 : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ))
  have h1 : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

end Group

section Near
variable {l : ℕ}

/-- The class of an integer of size at most `h`. -/
def near (h : ℤ) (z : ZMod l) : Prop := ∃ j : ℤ, |j| ≤ h ∧ z = (j : ZMod l)

lemma near.add {h h' : ℤ} {z z' : ZMod l} (a : near h z) (b : near h' z') : near (h + h') (z + z') := by
  obtain ⟨j, hj, rfl⟩ := a
  obtain ⟨i, hi, rfl⟩ := b
  exact ⟨j + i, (abs_add_le _ _).trans (add_le_add hj hi), by push_cast; rfl⟩

lemma near.neg {h : ℤ} {z : ZMod l} (a : near h z) : near h (-z) := by
  obtain ⟨j, hj, rfl⟩ := a
  exact ⟨-j, by rwa [abs_neg], by push_cast; rfl⟩

lemma near.mono {h h' : ℤ} {z : ZMod l} (a : near h z) (b : h ≤ h') : near h' z := by
  obtain ⟨j, hj, e⟩ := a
  exact ⟨j, hj.trans b, e⟩

lemma near_zero : near 0 (0 : ZMod l) := ⟨0, by simp, by simp⟩

lemma near_one : near 1 (1 : ZMod l) := ⟨1, by simp, by simp⟩

lemma abs_near [NeZero l] {h : ℕ} {z : ZMod l} (a : near (h : ℤ) z) : z.valMinAbs.natAbs ≤ h := by
  obtain ⟨j, hj, e⟩ := a
  have h1 := ZMod.natAbs_min_of_le_div_two l z.valMinAbs j (by rw [ZMod.coe_valMinAbs, e]) (ZMod.natAbs_valMinAbs_le z)
  refine h1.trans ?_
  zify; exact hj

lemma near_abs [NeZero l] {h : ℕ} {z : ZMod l} (a : z.valMinAbs.natAbs ≤ h) : near (h : ℤ) z :=
  ⟨z.valMinAbs, by zify at a; exact a, (ZMod.coe_valMinAbs z).symm⟩

end Near

section Lattice
variable {g : GaugeGroup} {l P D : ℕ+}

/-- A site in the box of radius `R` units around a grid point. -/
def inb (l P D : ℕ+) (R : ℕ) (w : Axis → ZMod P.val) (s : Site l) : Prop :=
  ∀ a, ∃ j : ℤ, |j| ≤ (R * D.val : ℕ) ∧ s a = (((w a).val * D.val : ℕ) : ZMod l.val) + (j : ZMod l.val)

/-- The links of a box. -/
def box (l P D : ℕ+) (R : ℕ) (w : Axis → ZMod P.val) : Set (Site l × Axis) := {e | inb l P D R w e.1}

/-- The links of a box and one more layer. -/
def big (l P D : ℕ+) (R : ℕ) (w : Axis → ZMod P.val) : Set (Site l × Axis) :=
  {e | ∀ a, near ((R * D.val : ℕ) + 1 : ℤ) (e.1 a - (((w a).val * D.val : ℕ) : ZMod l.val))}

lemma inb_near {R : ℕ} {w : Axis → ZMod P.val} {s : Site l} (h : inb l P D R w s) (a : Axis) :
    near ((R * D.val : ℕ) : ℤ) (s a - (((w a).val * D.val : ℕ) : ZMod l.val)) := by
  obtain ⟨j, hj, e⟩ := h a
  exact ⟨j, hj, by rw [e]; ring⟩

lemma box_big (R : ℕ) (w : Axis → ZMod P.val) : box l P D R w ⊆ big l P D R w :=
  fun _ he a => (inb_near he a).mono (by omega)

lemma near_inb {R : ℕ} {w : Axis → ZMod P.val} {s : Site l} (h : ∀ a, near ((R * D.val : ℕ) : ℤ) (s a - (((w a).val * D.val : ℕ) : ZMod l.val))) :
    inb l P D R w s := fun a => by
  obtain ⟨j, hj, e⟩ := h a
  exact ⟨j, hj, by rw [← e]; ring⟩

/-- The four links of a plaquette. -/
def links (p : Site l × Directions) : Set (Site l × Axis) :=
  {(p.1, p.2.val.1), (p.1 + Pi.single p.2.val.1 1, p.2.val.2), (p.1 + Pi.single p.2.val.2 1, p.2.val.1), (p.1, p.2.val.2)}

lemma links_near {p : Site l × Directions} {e e' : Site l × Axis} (h : e ∈ links p) (h' : e' ∈ links p) (a : Axis) :
    near 1 (e.1 a - e'.1 a) := by
  have s : ∀ i : Axis, (Pi.single i 1 : Site l) a = 0 ∨ (Pi.single i 1 : Site l) a = 1 := fun i => by
    by_cases hi : a = i
    · subst hi; exact Or.inr (Pi.single_eq_same _ _)
    · exact Or.inl (Pi.single_eq_of_ne hi _)
  have k : ∀ {e : Site l × Axis}, e ∈ links p → e.1 a = p.1 a ∨ e.1 a = p.1 a + 1 := fun {e} h => by
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases s p.2.val.1 with h | h
      · left; change p.1 a + (Pi.single _ 1 : Site l) a = _; rw [h, add_zero]
      · right; change p.1 a + (Pi.single _ 1 : Site l) a = _; rw [h]
    · rcases s p.2.val.2 with h | h
      · left; change p.1 a + (Pi.single _ 1 : Site l) a = _; rw [h, add_zero]
      · right; change p.1 a + (Pi.single _ 1 : Site l) a = _; rw [h]
    · exact Or.inl rfl
  rcases k h with h | h <;> rcases k h' with h' | h' <;> rw [h, h']
  · rw [sub_self]; exact near_zero.mono (by norm_num)
  · rw [show p.1 a - (p.1 a + 1) = -1 by ring]; exact near_one.neg
  · rw [show p.1 a + 1 - p.1 a = 1 by ring]; exact near_one
  · rw [sub_self]; exact near_zero.mono (by norm_num)

/-- The energy of one plaquette. -/
def en (p : Site l × Directions) (U : Configuration g l) : ℝ :=
  1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ)

lemma en_dep (p : Site l × Directions) : Dep (links p) (en (g := g) p) := fun U V h => by
  unfold en plaquette
  rw [h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr (Or.inl rfl))), h _ (Or.inr (Or.inr (Or.inr rfl)))]

lemma en_cont (p : Site l × Directions) : Continuous (en (g := g) p) := by
  have h1 : Continuous fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2 := by
    unfold plaquette; fun_prop
  have h2 : Continuous fun U : Configuration g l => (plaquette U p.1 p.2.val.1 p.2.val.2).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp h1)
  exact continuous_const.sub ((Complex.continuous_re.comp h2.matrix_trace).div_const _)

open Classical in
/-- The weight of the plaquettes that touch a set of links. -/
def wt (β : ℝ) (S : Set (Site l × Axis)) : C(Configuration g l, ℝ) :=
  ⟨fun U => Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p : Site l × Directions => (links p ∩ S).Nonempty), en p U),
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => en_cont p))⟩

variable (haar : Measure g.image) (β : ℝ)

/-- The total weight. -/
def Z : ℝ := ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂(Measure.pi fun _ => haar)

open Classical in
/-- The weight of the other plaquettes, normalized. -/
def rest (S : Set (Site l × Axis)) : C(Configuration g l, ℝ) :=
  ⟨fun U => Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p : Site l × Directions => ¬ (links p ∩ S).Nonempty), en p U) / Z (l := l) haar β,
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => en_cont p))).div_const _⟩

lemma split (S : Set (Site l × Axis)) (U : Configuration g l) :
    wt β S U * rest haar β S U = Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β := by
  classical
  change Real.exp _ * (Real.exp _ / _) = _
  rw [← mul_div_assoc, ← Real.exp_add, ← mul_add]
  congr 3
  convert Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Site l × Directions => (links p ∩ S).Nonempty) (fun p => en p U) using 1
  rfl

lemma wt_dep (R : ℕ) (w : Axis → ZMod P.val) : Dep (big l P D R w) (wt (g := g) β (box l P D R w)) := fun U V h => by
  classical
  change Real.exp _ = Real.exp _
  congr 2
  refine Finset.sum_congr rfl fun p hp => en_dep p U V fun e he => h e fun a => ?_
  obtain ⟨e', h1, h2⟩ := (Finset.mem_filter.1 hp).2
  have := (links_near he h1 a).add (inb_near h2 a)
  rw [sub_add_sub_cancel] at this
  exact this.mono (by omega)

lemma rest_dep (S : Set (Site l × Axis)) : Dep Sᶜ (rest (g := g) haar β S) := fun U V h => by
  classical
  change Real.exp _ / _ = Real.exp _ / _
  congr 3
  exact Finset.sum_congr rfl fun p hp => en_dep p U V fun e he => h e fun h2 => (Finset.mem_filter.1 hp).2 ⟨e, he, h2⟩

variable [IsProbabilityMeasure haar]

lemma energy_cont : Continuous (wilsonEnergy (g := g) (l := l)) := continuous_finsetSum _ fun p _ => en_cont p

lemma Z_pos : 0 < Z (g := g) (l := l) haar β := by
  have hc : Continuous fun V : Configuration g l => Real.exp (-β * wilsonEnergy V) := Real.continuous_exp.comp (continuous_const.mul energy_cont)
  refine (integral_pos_iff_support_of_nonneg (fun V => (Real.exp_pos _).le) (int_cont _ hc)).2 ?_
  rw [show (support fun V : Configuration g l => Real.exp (-β * wilsonEnergy V)) = univ from eq_univ_of_forall fun V => (Real.exp_pos _).ne', measure_univ]
  exact one_pos

lemma law_int (F : C(Configuration g l, ℂ)) : ∫ U, F U ∂(wilsonLaw g l β haar) =
    ∫ U, F U * ((Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β : ℝ) : ℂ) ∂(Measure.pi fun _ => haar) := by
  have hc : Continuous fun U : Configuration g l => Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β :=
    (Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _
  change ∫ U, F U ∂((Measure.pi fun _ => haar).withDensity fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (Z_pos haar β).le), Complex.real_smul, mul_comm]

instance law_prob : IsProbabilityMeasure (wilsonLaw g l β haar) := by
  have hc : Continuous fun U : Configuration g l => Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β :=
    (Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _
  refine ⟨?_⟩
  change ((Measure.pi fun _ => haar).withDensity fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (int_cont _ hc) (Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le (Z_pos haar β).le),
    integral_div]
  change ENNReal.ofReal (Z (l := l) haar β / Z (l := l) haar β) = 1
  rw [div_self (Z_pos haar β).ne', ENNReal.ofReal_one]

open Classical in
/-- Each box feels a bounded number of boxes. -/
lemma degree (hl : l.val = P.val * D.val) (R : ℕ) (w : Axis → ZMod P.val) :
    (Finset.univ.filter fun a => OMA.YMGap.BoxDecay.R (box l P D R) (big l P D R) a w).card ≤ (4 * R + 7) ^ 4 := by
  have : NeZero l.val := ⟨l.pos.ne'⟩
  let I : Axis → Finset (ZMod P.val) := fun i => (Finset.Icc (-(2 * R + 3 : ℤ)) (2 * R + 3)).image fun j : ℤ => w i + (j : ZMod P.val)
  have hI : ∀ i, (I i).card ≤ 4 * R + 7 := fun i => Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
  have hD : (1 : ℤ) ≤ D.val := by exact_mod_cast D.pos
  have sub : (Finset.univ.filter fun a => OMA.YMGap.BoxDecay.R (box l P D R) (big l P D R) a w) ⊆ Fintype.piFinset I := fun w' hw => by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have n1 : near ((R * D.val : ℕ) + 1 + (R * D.val : ℕ) : ℤ) ((((w' i).val * D.val : ℕ) : ZMod l.val) - (((w i).val * D.val : ℕ) : ZMod l.val)) := by
      rcases (Finset.mem_filter.1 hw).2 with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · have := (h1 i).neg.add (inb_near h2 i)
        rwa [neg_sub, sub_add_sub_cancel] at this
      · have := ((h1 i).add (inb_near h2 i).neg)
        rw [neg_sub] at this
        convert this using 1; ring
    obtain ⟨j, hj, e⟩ := n1
    have e1 : ((((w' i).val * D.val : ℕ) : ℤ) - (((w i).val * D.val : ℕ) : ℤ) - j : ℤ) = ((((w' i).val * D.val : ℕ) : ℤ) - (((w i).val * D.val : ℕ) : ℤ) - j : ℤ) := rfl
    have e2 : (((((w' i).val * D.val : ℕ) : ℤ) - (((w i).val * D.val : ℕ) : ℤ) - j : ℤ) : ZMod l.val) = 0 := by
      push_cast at e ⊢; rw [e, sub_self]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e2
    rw [hl] at hc
    push_cast at hc
    have e3 : j = D.val * (((w' i).val : ℤ) - (w i).val - P.val * c) := by linarith
    set z : ℤ := ((w' i).val : ℤ) - (w i).val - P.val * c with hz
    have b1 : |z| ≤ 2 * R + 3 := by
      rw [e3, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ D.val)] at hj
      push_cast at hj
      by_contra h
      have : (2 * R + 4 : ℤ) ≤ |z| := by omega
      nlinarith
    refine Finset.mem_image.2 ⟨z, Finset.mem_Icc.2 (abs_le.1 b1), ?_⟩
    have : NeZero P.val := ⟨P.pos.ne'⟩
    rw [hz]
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  refine (Finset.card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod' fun i _ => hI i).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {haar β}

/-- **Two insertions far apart in time** are independent up to an exponentially small error. -/
lemma cov (hl : l.val = P.val * D.val) (R n k : ℕ) {K : ℝ} (hK : 0 ≤ K) {w0 w1 : Axis → ZMod P.val}
    (hP : ∀ (F : C(Configuration g l, ℂ)) (F' : (Axis → ZMod P.val) → C(Configuration g l, ℂ)),
      Dep (box l P D n w1) F → (∀ w, Dep (box l P D R w)ᶜ (F' w)) → ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g l β haar)‖ ^ 2 ∂(wilsonLaw g l β haar) ≤
        K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g l β haar))
    {A A' : C(Configuration g l, ℂ)} {x y : Site l} (hx : inb l P D 1 w0 x) (hy : inb l P D 1 w1 y)
    (h0 : ∀ F : C(Configuration g l, ℂ), Dep (box l P D R w0)ᶜ F → ‖∫ U, A U * F U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤ K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g l β haar))
    (h1 : ∀ F : C(Configuration g l, ℂ), Dep (box l P D R w1)ᶜ F → ‖∫ U, A' U * F U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤ K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g l β haar))
    (hA : Dep {e | near (D.val : ℤ) (e.1 timeAxis - x timeAxis)} A) (hA' : Dep {e | ∀ a, near (D.val : ℤ) (e.1 a - y a)} A')
    {c : ℤ} (hc : y timeAxis - x timeAxis = (c : ZMod l.val)) (c1 : ((n : ℤ) - 2) * D.val ≤ c) (c2 : c ≤ (n + 3) * D.val)
    (hn : k * (((4 * R + 7) ^ 4 + 1) * (2 * R + 1)) + (2 * R + 6) ≤ n) (hPn : 2 * (n + R + 5) ≤ P.val) :
    ‖∫ U, A U * A' U ∂(wilsonLaw g l β haar) - (∫ U, A U ∂(wilsonLaw g l β haar)) * ∫ U, A' U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤
      K ^ 2 * (K * ((4 * R + 7) ^ 4 : ℕ) ^ 2 / (1 + K * ((4 * R + 7) ^ 4 : ℕ) ^ 2)) ^ k := by
  classical
  have : NeZero l.val := ⟨l.pos.ne'⟩
  have : NeZero P.val := ⟨P.pos.ne'⟩
  have hD : 1 ≤ D.val := D.pos
  let τ : Site l × Axis → ℕ := fun e => Finset.univ.sup fun a => (e.1 a - y a).valMinAbs.natAbs
  have τle : ∀ e h, τ e ≤ h ↔ ∀ a, (e.1 a - y a).valMinAbs.natAbs ≤ h := fun e h => by simp [τ, Finset.sup_le_iff]
  have hD0 : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
  have hn0 : (k * (((4 * R + 7) ^ 4 + 1) * (2 * R + 1)) + (2 * R + 6) : ℤ) ≤ n := by exact_mod_cast hn
  have m0 := mul_le_mul_of_nonneg_right hn0 (by omega : (0 : ℤ) ≤ D.val)
  have hsub : {e | τ e ≤ (R + 2) * D.val + k * (((4 * R + 7) ^ 4 + 1) * ((2 * R + 1) * D.val))} ⊆ box l P D n w1 := fun e he => near_inb fun a => by
    have := (near_abs ((τle e _).1 he a)).add (inb_near hy a)
    rw [sub_add_sub_cancel] at this
    refine this.mono ?_
    push_cast
    nlinarith
  refine OMA.YMGap.BoxDecay.decay haar (box l P D R) (big l P D R) (box_big R) (fun w => wt β (box l P D R w)) (fun w => rest haar β (box l P D R w))
    (fun w U => Real.exp_pos _) (wt_dep β R) (fun w => rest_dep haar β _) (wilsonLaw g l β haar) (fun w F => ?_) τ ((2 * R + 1) * D.val) ?_
    (G := (4 * R + 7) ^ 4) (degree hl R) hK (fun F F' hF => hP F F' (hF.mono hsub)) hK (b0 := w0) (b1 := w1) h0 h1 hA (h := (R + 2) * D.val) (k := k) ?_ ?_ ?_
  · rw [law_int]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [split]
  · rintro w h ⟨e, he, h2⟩ e' he'
    refine (τle e' _).2 fun a => abs_near ?_
    have := ((he' a).add (inb_near he a).neg).add (near_abs ((τle e h).1 h2 a))
    rw [show e'.1 a - (((w a).val * D.val : ℕ) : ZMod l.val) + -(e.1 a - (((w a).val * D.val : ℕ) : ZMod l.val)) +
      (e.1 a - y a) = e'.1 a - y a by ring] at this
    refine this.mono ?_
    have : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
    push_cast
    linarith
  · refine hA'.mono fun e he => (τle e _).2 fun a => abs_near (near.mono (he a) ?_)
    push_cast
    nlinarith
  · intro e he
    refine (τle e _).2 fun a => abs_near ?_
    have := (he a).add (inb_near hy a).neg
    rw [show e.1 a - (((w1 a).val * D.val : ℕ) : ZMod l.val) + -(y a - (((w1 a).val * D.val : ℕ) : ZMod l.val)) =
      e.1 a - y a by ring] at this
    refine this.mono ?_
    have : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
    push_cast
    linarith
  · intro e he
    have n1 : near (((R + 1) * D.val : ℕ) : ℤ) (e.1 timeAxis - x timeAxis) := by
      rcases he with he | he
      · refine near.mono he ?_
        push_cast; nlinarith
      · have := (inb_near he timeAxis).add (inb_near hx timeAxis).neg
        rw [show e.1 timeAxis - (((w0 timeAxis).val * D.val : ℕ) : ZMod l.val) + -(x timeAxis - (((w0 timeAxis).val * D.val : ℕ) : ZMod l.val)) =
          e.1 timeAxis - x timeAxis by ring] at this
        refine this.mono ?_
        push_cast; linarith
    obtain ⟨j, hj, ej⟩ := n1
    have hD' : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
    push_cast at hj
    have hj' := abs_le.1 hj
    have hPn' : (2 * (n + R + 5) : ℤ) ≤ P.val := by exact_mod_cast hPn
    have hn' : (k * (((4 * R + 7) ^ 4 + 1) * (2 * R + 1)) + (2 * R + 6) : ℤ) ≤ n := by exact_mod_cast hn
    have m1 : (2 * (n + R + 5) : ℤ) * D.val ≤ P.val * D.val := mul_le_mul_of_nonneg_right hPn' (by omega)
    have m2 := mul_le_mul_of_nonneg_right hn' (by omega : (0 : ℤ) ≤ D.val)
    have v : (e.1 timeAxis - y timeAxis).valMinAbs = j - c := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [← ej, ← hc]; ring
      · rw [hl]; push_cast
        nlinarith [hj'.1, hj'.2]
      · rw [hl]; push_cast
        nlinarith [hj'.1, hj'.2, (Nat.cast_nonneg n : (0 : ℤ) ≤ n), (Nat.cast_nonneg R : (0 : ℤ) ≤ R), mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (by omega : (0 : ℤ) ≤ D.val), mul_nonneg (Nat.cast_nonneg R : (0 : ℤ) ≤ R) (by omega : (0 : ℤ) ≤ D.val)]
    refine lt_of_lt_of_le ?_ ((τle e (τ e)).1 le_rfl timeAxis)
    rw [v]
    zify
    have : (j - c) ≤ |j - c| := le_abs_self _
    have : -(j - c) ≤ |j - c| := neg_le_abs _
    nlinarith [hj'.1, hj'.2]

end Lattice
end OMA.YMGap.BoxWilson
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace OMA.YMGap.Lattice


section Test
variable {n : ℕ}

lemma test_cont (t : WilsonFamily.SeparatedTest n) {f : Points n → ℂ} (hf : ContinuousOn f (WilsonFamily.separated n)) :
    Continuous fun x => t x * f x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport t
  · exact t.contDiff.continuous.continuousAt.mul (hf.continuousAt ((WilsonFamily.separated n).isOpen.mem_nhds (t.tsupport_subset hx)))
  · have h1 : (fun x => t x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport t).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact continuousAt_const.congr h1.symm

/-- A mean of a function over a small ball is near its value at the centre. -/
lemma mean_near (t : WilsonFamily.SeparatedTest n) {f : Points n → ℂ} (hf : ContinuousOn f (WilsonFamily.separated n))
    (ht : ∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) (h1 : ∫ x, t x = 1) {x0 : Points n} {δ ε : ℝ} (hs : tsupport t ⊆ Metric.ball x0 δ)
    (hε : ∀ x ∈ Metric.ball x0 δ, ‖f x - f x0‖ ≤ ε) : ‖(∫ x, t x * f x) - f x0‖ ≤ ε := by
  have hc := t.hasCompactSupport
  have i0 : Integrable (t : Points n → ℂ) := t.contDiff.continuous.integrable_of_hasCompactSupport hc
  have i1 : Integrable fun x => t x * f x := (test_cont t hf).integrable_of_hasCompactSupport hc.mul_right
  have e1 : (∫ x, t x * f x) - f x0 = ∫ x, t x * (f x - f x0) := by
    simp_rw [mul_sub]
    rw [integral_sub i1 (i0.mul_const _), integral_mul_const, h1, one_mul]
  have e2 : ∫ x, ‖t x‖ = 1 := by
    choose s s0 st using ht
    have h2 : ∀ x, ‖t x‖ = s x := fun x => by rw [st, Complex.norm_real, Real.norm_of_nonneg (s0 x)]
    simp_rw [h2]
    simp_rw [st] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  rw [e1]
  refine (norm_integral_le_of_norm_le (i0.norm.mul_const ε) (Eventually.of_forall fun x => ?_)).trans_eq (by rw [integral_mul_const, e2, one_mul])
  rw [norm_mul]
  by_cases hx : x ∈ tsupport t
  · exact mul_le_mul_of_nonneg_left (hε x (hs hx)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx]; simp

end Test

/-- A bound at infinitely many meshes in infinitely many boxes passes to the limit. -/
lemma limit_le {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} {W : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (hC : C.Converges order W) {n : ℕ} (v : Fin n → C.Token) (t t' : WilsonFamily.SeparatedTest n) {B : ℝ}
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ‖C.smear N (order k) v t - C.smear N (order k) v t'‖ ≤ B) :
    ‖(∫ x, t x * W v x) - ∫ x, t' x * W v x‖ ≤ B := by
  obtain ⟨a1, r1, b1, c1⟩ := hC n v t
  obtain ⟨a2, r2, b2, c2⟩ := hC n v t'
  refine le_of_tendsto_of_frequently (c1.sub c2).norm ((h.and_eventually (a1.and a2)).mono fun k ⟨hk, s1, s2⟩ => ?_)
  exact le_of_tendsto_of_frequently ((b1 _ s1).sub (b2 _ s2)).norm hk

lemma sep_line {n : ℕ} (hn : 1 ≤ n) : (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)] : Points 2) ∈ WilsonFamily.separated 2 := by
  have h : (EuclideanSpace.single timeAxis (n : ℝ) : Spacetime) ≠ 0 := fun h => by
    have := congrArg norm h
    rw [EuclideanSpace.norm_single, norm_zero, norm_eq_zero] at this
    exact (by omega : n ≠ 0) (by exact_mod_cast this)
  change Function.Injective ![(0 : Spacetime), EuclideanSpace.single timeAxis (n : ℝ)]
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij.symm h
  · exact absurd hij h
  · rfl

/-- **Small steps of lattice means give small steps in the selected vacuum**, if the other vacua do not cancel it. -/
theorem steps_of_lattice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) {order : ℕ → ℕ} (hp : T.Properties order) (c S : T.Tag)
    (hA : ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤
      A * ‖T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖)
    (hL : ∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ t t' : WilsonFamily.SeparatedTest 2,
        (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t' x = s) ∧ ∫ x, t x = 1 ∧ ∫ x, t' x = 1 ∧
        tsupport t ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) δ ∧
        tsupport t' ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) δ ∧
        ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ‖C.smear N (order k) v t - C.smear N (order k) v t'‖ ≤ Real.exp (-(κ * n))) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop,
      ‖T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤ Real.exp (-(κ * n)) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨v, hv, κ, hκ, hL⟩ := hL
  have hf : ContinuousOn (T.correlation none ![c, S]) (WilsonFamily.separated 2) := (hp.reconstruction.smooth none ![c, S]).continuousOn
  have near : ∀ x0 ∈ WilsonFamily.separated 2, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.ball x0 δ, ‖T.correlation none ![c, S] x - T.correlation none ![c, S] x0‖ ≤ ε := fun x0 h0 ε hε => by
    have h1 := hf.continuousAt ((WilsonFamily.separated 2).isOpen.mem_nhds h0)
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
    exact ⟨δ, hδ, fun x hx => by have := (h2 hx).le; rwa [dist_eq_norm] at this⟩
  have key : ∃ᶠ n : ℕ in atTop, ‖T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
      T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤ Real.exp (-(κ * n)) := by
    refine (hL.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨h, hn⟩ => le_of_forall_pos_le_add fun ε hε => ?_
    have s1 := sep_line hn
    have s2 := sep_line (show 1 ≤ n + 1 by omega)
    rw [Nat.cast_succ] at s2
    obtain ⟨d1, p1, q1⟩ := near _ s1 (ε / 2) (half_pos hε)
    obtain ⟨d2, p2, q2⟩ := near _ s2 (ε / 2) (half_pos hε)
    obtain ⟨t, t', a, a', b, b', u, u', hfr⟩ := h (min d1 d2) (lt_min p1 p2)
    have h1 := limit_le hp.wilson v t t' hfr
    rw [hv] at h1
    have h2 := mean_near t hf a b (u.trans (Metric.ball_subset_ball (min_le_left _ _))) q1
    have h3 := mean_near t' hf a' b' (u'.trans (Metric.ball_subset_ball (min_le_right _ _))) q2
    set X := ∫ x, t x * T.correlation none ![c, S] x
    set Y := ∫ x, t' x * T.correlation none ![c, S] x
    set a0 := T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)])
    set b0 := T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])
    have e : a0 - b0 = (X - Y) - (X - a0) + (Y - b0) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (X - Y) (X - a0)
    linarith
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  have hlim : Tendsto (fun n : ℕ => |A| * Real.exp (-(κ / 2 * n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => κ / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul |A|
    simpa [Function.comp_def] using this
  refine (key.and_eventually ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds one_pos)))).mono fun n ⟨h, hn, hs⟩ => ?_
  refine (hA n hn).trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left h (abs_nonneg A)).trans ?_))
  have e : |A| * Real.exp (-(κ * n)) = (|A| * Real.exp (-(κ / 2 * n))) * Real.exp (-(κ / 2 * n)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right hs.le (Real.exp_pos (-(κ / 2 * n))).le
  linarith

end OMA.YMGap.Lattice
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace OMA.YMGap.LatticePoint

lemma abs_add {l : ℕ} [NeZero l] (z : ZMod l) (D : ℤ) (h1 : -(l : ℤ) < (z.valMinAbs + D) * 2) (h2 : (z.valMinAbs + D) * 2 ≤ l) :
    (z + (D : ZMod l)).valMinAbs = z.valMinAbs + D := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨by simp, h1, h2⟩

lemma abs_sub {l : ℕ} [NeZero l] (z : ZMod l) (D : ℤ) (h1 : -(l : ℤ) < ((z + (D : ZMod l)).valMinAbs - D) * 2)
    (h2 : ((z + (D : ZMod l)).valMinAbs - D) * 2 ≤ l) :
    (z + (D : ZMod l)).valMinAbs = z.valMinAbs + D := by
  have : z.valMinAbs = (z + (D : ZMod l)).valMinAbs - D := by
    rw [ZMod.valMinAbs_spec]
    exact ⟨by simp, h1, h2⟩
  omega

section Shift
variable {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)

/-- The step of one unit of time on the lattice. -/
def unit : Site (C.period p * C.denominator N) :=
  Pi.single timeAxis (((C.denominator N).val : ℕ) : ZMod (C.period p * C.denominator N).val)

lemma unit_time (y : Site (C.period p * C.denominator N)) :
    (y + unit C N p) timeAxis = y timeAxis + (((C.denominator N).val : ℤ) : ZMod (C.period p * C.denominator N).val) := by
  change y timeAxis + (Pi.single timeAxis _ : Site (C.period p * C.denominator N)) timeAxis = _
  rw [Pi.single_eq_same, Int.cast_natCast]

lemma unit_ne (y : Site (C.period p * C.denominator N)) {i : Axis} (hi : i ≠ timeAxis) : (y + unit C N p) i = y i := by
  change y i + (Pi.single timeAxis _ : Site (C.period p * C.denominator N)) i = _
  rw [Pi.single_eq_of_ne hi, add_zero]

lemma place_add (y : Site (C.period p * C.denominator N))
    (h : |C.place N p y timeAxis| + 1 < (C.period p).val / 2 ∨ |C.place N p (y + unit C N p) timeAxis| + 1 < (C.period p).val / 2) :
    C.place N p (y + unit C N p) = C.place N p y + EuclideanSpace.single timeAxis 1 := by
  haveI : NeZero (C.period p * C.denominator N).val := ⟨(C.period p * C.denominator N).pos.ne'⟩
  have hD : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  have hl : (((C.period p * C.denominator N).val : ℤ) : ℝ) = (C.period p).val * (C.denominator N).val := by
    push_cast [PNat.mul_coe]; rfl
  have key : ∀ a : ℤ, |C.mesh N * (a : ℝ)| + 1 < (C.period p).val / 2 →
      |(a : ℝ)| * 2 + 2 * (C.denominator N).val < (C.period p).val * (C.denominator N).val := fun a ha => by
    have e : |C.mesh N * (a : ℝ)| = |(a : ℝ)| / (C.denominator N).val := by
      rw [abs_mul, WilsonFamily.mesh, abs_of_pos (inv_pos.2 hD)]; field_simp
    rw [e, div_add_one hD.ne', div_lt_iff₀ hD] at ha
    nlinarith
  have main : (y timeAxis + (((C.denominator N).val : ℤ) : ZMod (C.period p * C.denominator N).val)).valMinAbs =
      (y timeAxis).valMinAbs + ((C.denominator N).val : ℤ) := by
    rcases h with h | h
    · have h := key _ h
      have b := abs_le.1 (le_refl |((y timeAxis).valMinAbs : ℝ)|)
      refine abs_add _ _ ?_ ?_
      · have : -(((C.period p * C.denominator N).val : ℤ) : ℝ) < ((y timeAxis).valMinAbs + (C.denominator N).val) * 2 := by rw [hl]; nlinarith [b.1]
        exact_mod_cast this
      · have : ((y timeAxis).valMinAbs + (C.denominator N).val : ℝ) * 2 ≤ (((C.period p * C.denominator N).val : ℤ) : ℝ) := by rw [hl]; nlinarith [b.2]
        exact_mod_cast this
    · have e := unit_time C N p y
      have h := key ((y + unit C N p) timeAxis).valMinAbs h
      rw [e] at h
      set w := (y timeAxis + (((C.denominator N).val : ℤ) : ZMod (C.period p * C.denominator N).val)).valMinAbs with hw
      have b := abs_le.1 (le_refl |(w : ℝ)|)
      refine abs_sub _ _ ?_ ?_
      · rw [← hw]
        have : -(((C.period p * C.denominator N).val : ℤ) : ℝ) < ((w : ℝ) - (C.denominator N).val) * 2 := by rw [hl]; nlinarith [b.1]
        exact_mod_cast this
      · rw [← hw]
        have : ((w : ℝ) - (C.denominator N).val) * 2 ≤ (((C.period p * C.denominator N).val : ℤ) : ℝ) := by rw [hl]; nlinarith [b.2]
        exact_mod_cast this
  ext i
  by_cases hi : i = timeAxis
  · subst hi
    have e := unit_time C N p y
    change C.mesh N * (((y + unit C N p) timeAxis).valMinAbs : ℝ) = C.mesh N * ((y timeAxis).valMinAbs : ℝ) + (EuclideanSpace.single timeAxis (1 : ℝ) : Spacetime) timeAxis
    rw [e, main, show (EuclideanSpace.single timeAxis (1 : ℝ) : Spacetime) timeAxis = 1 by simp, WilsonFamily.mesh]
    push_cast
    rw [mul_add, inv_mul_cancel₀ hD.ne']
  · have e := unit_ne C N p y hi
    change C.mesh N * (((y + unit C N p) i).valMinAbs : ℝ) = C.mesh N * ((y i).valMinAbs : ℝ) + _
    rw [e]
    simp [PiLp.single_apply, hi]

/-- The places of two sites. -/
def two (x : Fin 2 → Site (C.period p * C.denominator N)) : Points 2 := WithLp.toLp 2 fun i => C.place N p (x i)

lemma coord_le (z w : Points 2) (i : Fin 2) (a : Axis) : |z i a - w i a| ≤ dist z w := by
  have h1 : ‖(z - w) i a‖ ≤ ‖(z - w) i‖ := PiLp.norm_apply_le _ a
  have h2 : ‖(z - w) i‖ ≤ ‖z - w‖ := PiLp.norm_apply_le _ i
  rw [dist_eq_norm]
  exact h1.trans h2

open Classical in
/-- The number of pairs of sites in a ball. -/
lemma count (x0 : Points 2) {ρ : ℝ} (h1 : 1 ≤ ρ * (C.denominator N).val) :
    ((Finset.univ.filter fun x => two C N p x ∈ Metric.ball x0 ρ).card : ℝ) ≤ (3 * (ρ * (C.denominator N).val)) ^ 8 := by
  have hD : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  set D : ℝ := ((C.denominator N).val : ℝ)
  let I : Fin 2 × Axis → Finset ℤ := fun q => Finset.Icc ⌈(x0 q.1 q.2 - ρ) * D⌉ ⌊(x0 q.1 q.2 + ρ) * D⌋
  have hc : ∀ q, ((I q).card : ℝ) ≤ 3 * (ρ * D) := fun q => by
    simp only [I, Int.card_Icc]
    have a := Int.le_ceil ((x0 q.1 q.2 - ρ) * D)
    have b := Int.floor_le ((x0 q.1 q.2 + ρ) * D)
    have : ((⌊(x0 q.1 q.2 + ρ) * D⌋ + 1 - ⌈(x0 q.1 q.2 - ρ) * D⌉).toNat : ℝ) = ((max (⌊(x0 q.1 q.2 + ρ) * D⌋ + 1 - ⌈(x0 q.1 q.2 - ρ) * D⌉) 0 : ℤ) : ℝ) := by
      rw [← Int.toNat_eq_max]; rfl
    rw [this, Int.cast_max]
    refine max_le ?_ (by push_cast; linarith)
    push_cast
    nlinarith
  have hle : (Finset.univ.filter fun x => two C N p x ∈ Metric.ball x0 ρ).card ≤ (Fintype.piFinset I).card := by
    refine Finset.card_le_card_of_injOn (fun x q => (x q.1 q.2).valMinAbs) ?_ ?_
    · intro x hx
      have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun q => ?_)
      have h2 := (coord_le (two C N p x) x0 q.1 q.2).trans_lt (Metric.mem_ball.1 hx)
      have e : two C N p x q.1 q.2 = D⁻¹ * ((x q.1 q.2).valMinAbs : ℝ) := rfl
      rw [e, abs_lt] at h2
      have e2 : ((x q.1 q.2).valMinAbs : ℝ) = D⁻¹ * ((x q.1 q.2).valMinAbs : ℝ) * D := by field_simp
      refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
      · rw [e2]; exact mul_le_mul_of_nonneg_right (by linarith [h2.1]) hD.le
      · rw [e2]; exact mul_le_mul_of_nonneg_right (by linarith [h2.2]) hD.le
    · intro x _ y _ h
      funext i a
      exact ZMod.injective_valMinAbs (congrFun h (i, a))
  have h8 : ((Fintype.piFinset I).card : ℝ) ≤ (3 * (ρ * D)) ^ 8 := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (Finset.prod_le_prod (fun q _ => Nat.cast_nonneg _) fun q _ => hc q).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (Nat.cast_le.2 hle).trans h8

/-- **A test moved by one unit of time**: the difference of the two means is a mean of steps of the lattice moments. -/
lemma smear_step (v : Fin 2 → C.Token) (t t' : WilsonFamily.SeparatedTest 2) {n : ℕ} {ρ B ε : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hs : ∀ z, t z ≠ 0 → z ∈ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) ρ)
    (hb : ∀ z, ‖t z‖ ≤ B) (ht : ∀ z, t' z = t (z - WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis 1]))
    (hP : (n : ℝ) + ρ + 2 < (C.period p).val / 2) (hD : 1 ≤ ρ * (C.denominator N).val)
    (h : ∀ x y : Site (C.period p * C.denominator N), ‖C.place N p x‖ < ρ → ‖C.place N p y - EuclideanSpace.single timeAxis (n : ℝ)‖ < ρ →
      ‖C.finiteMoment N p v ![x, y] - C.finiteMoment N p v ![x, y + unit C N p]‖ ≤ ε) :
    ‖C.smear N p v t - C.smear N p v t'‖ ≤ (3 * ρ) ^ 8 * B * ε := by
  classical
  have hD0 : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  set x0 : Points 2 := WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)] with hx0
  set a : Points 2 := WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis 1] with ha
  let s : Fin 2 → Site (C.period p * C.denominator N) := ![0, unit C N p]
  have x0t : x0 1 timeAxis = n := by simp [hx0]
  have a_t : a 1 timeAxis = 1 := by simp [ha]
  have move : ∀ x : Fin 2 → Site (C.period p * C.denominator N),
      (|C.place N p (x 1) timeAxis| + 1 < (C.period p).val / 2 ∨ |C.place N p (x 1 + unit C N p) timeAxis| + 1 < (C.period p).val / 2) →
      two C N p (x + s) = two C N p x + a := fun x hx => by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change C.place N p (x 0 + 0) = C.place N p (x 0) + 0
      rw [add_zero, add_zero]
    · exact place_add C N p (x 1) hx
  have same : ∀ x, t' (two C N p (x + s)) = t (two C N p x) := fun x => by
    rw [ht]
    by_cases h1 : t (two C N p x) = 0
    · rw [h1]
      by_contra h2
      have h3 := (coord_le _ x0 1 timeAxis).trans_lt (Metric.mem_ball.1 (hs _ h2))
      rw [x0t] at h3
      have e : (two C N p (x + s) - a) 1 timeAxis = C.place N p (x 1 + unit C N p) timeAxis - 1 := by
        rw [← a_t]; rfl
      rw [e, abs_lt] at h3
      have h4 := move x (Or.inr (by
        have : |C.place N p (x 1 + unit C N p) timeAxis| ≤ n + 1 + ρ := abs_le.2 ⟨by linarith [h3.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith [h3.2]⟩
        linarith))
      rw [h4, add_sub_cancel_right] at h2
      exact h2 h1
    · have h3 := (coord_le _ x0 1 timeAxis).trans_lt (Metric.mem_ball.1 (hs _ h1))
      rw [x0t] at h3
      change |C.place N p (x 1) timeAxis - n| < ρ at h3
      rw [abs_lt] at h3
      rw [move x (Or.inl (by
        have : |C.place N p (x 1) timeAxis| ≤ n + ρ := abs_le.2 ⟨by linarith [h3.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith [h3.2]⟩
        linarith)), add_sub_cancel_right]
  have e1 : C.smear N p v t - C.smear N p v t' = (C.mesh N : ℂ) ^ (4 * 2) *
      ∑ x, t (two C N p x) * (C.finiteMoment N p v x - C.finiteMoment N p v (x + s)) := by
    unfold WilsonFamily.smear
    rw [← mul_sub]
    congr 1
    rw [← Equiv.sum_comp (Equiv.addRight s) (fun x => t' (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p v x), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := same x
    change t (two C N p x) * _ - t' (two C N p (x + s)) * C.finiteMoment N p v (x + s) = _
    rw [this, mul_sub]
  have e2 : ‖∑ x, t (two C N p x) * (C.finiteMoment N p v x - C.finiteMoment N p v (x + s))‖ ≤
      (3 * (ρ * (C.denominator N).val)) ^ 8 * (B * ε) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => two C N p x ∈ Metric.ball x0 ρ)]
    have z : ∑ x ∈ Finset.univ.filter (fun x => ¬ two C N p x ∈ Metric.ball x0 ρ),
        ‖t (two C N p x) * (C.finiteMoment N p v x - C.finiteMoment N p v (x + s))‖ = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have : t (two C N p x) = 0 := by
          by_contra h0
          exact (Finset.mem_filter.1 hx).2 (hs _ h0)
        rw [this, zero_mul, norm_zero]
    rw [z, add_zero]
    refine (Finset.sum_le_card_nsmul _ _ (B * ε) fun x hx => ?_).trans ?_
    · have hx := Metric.mem_ball.1 (Finset.mem_filter.1 hx).2
      rw [norm_mul]
      refine mul_le_mul (hb _) ?_ (norm_nonneg _) hB
      have q : ∀ i, ‖(two C N p x - x0) i‖ < ρ := fun i => (PiLp.norm_apply_le _ i).trans_lt (by rwa [← dist_eq_norm])
      have q0 : ‖C.place N p (x 0)‖ < ρ := by
        have := q 0
        change ‖C.place N p (x 0) - 0‖ < ρ at this
        rwa [sub_zero] at this
      have r1 : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
      have r2 : ![x 0, x 1 + unit C N p] = x + s := by
        funext i; fin_cases i
        · change x 0 = x 0 + 0; rw [add_zero]
        · rfl
      have := h (x 0) (x 1) q0 (q 1)
      rwa [r1, r2] at this
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (count C N p x0 hD) (mul_nonneg hB hε)
  rw [e1, norm_mul]
  have e3 : ‖(C.mesh N : ℂ) ^ (4 * 2)‖ = ((C.denominator N).val : ℝ)⁻¹ ^ 8 := by
    rw [norm_pow, Complex.norm_real, WilsonFamily.mesh, Real.norm_of_nonneg (inv_pos.2 hD0).le]
  rw [e3]
  refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq ?_
  field_simp

end Shift

lemma rank : Module.finrank ℝ (Points 2) = 8 := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin 2 → Spacetime)).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Two tests, one the other moved by one unit of time, with a height that only depends on the radius. -/
lemma tests : ∃ V : ℝ, 0 < V ∧ ∀ (x0 a : Points 2) (ρ : ℝ), 0 < ρ → Metric.ball x0 ρ ⊆ WilsonFamily.separated 2 →
    Metric.ball (x0 + a) ρ ⊆ WilsonFamily.separated 2 → ∃ t t' : WilsonFamily.SeparatedTest 2,
      (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t' x = s) ∧ ∫ x, t x = 1 ∧ ∫ x, t' x = 1 ∧
      tsupport t ⊆ Metric.ball x0 ρ ∧ tsupport t' ⊆ Metric.ball (x0 + a) ρ ∧ (∀ z, t' z = t (z - a)) ∧
      ∀ z, ‖t z‖ ≤ 1 / ((ρ / 4) ^ 8 * V) := by
  refine ⟨volume.real (Metric.ball (0 : Points 2) 1), ?_, fun x0 a ρ hρ h1 h2 => ?_⟩
  · exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let b : ContDiffBump x0 := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let f : Points 2 → ℂ := fun z => ((b.normed volume z : ℝ) : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have s0 : ∀ z, f z ≠ 0 → z ∈ Metric.closedBall x0 (ρ / 2) := fun z hz => by
    have : b.normed volume z ≠ 0 := fun h => hz (by simp only [f, h, Complex.ofReal_zero])
    have h3 : z ∈ support (b.normed volume) := this
    rw [b.support_normed_eq] at h3
    exact Metric.ball_subset_closedBall h3
  have s1 : tsupport f ⊆ Metric.closedBall x0 (ρ / 2) := closure_minimal (fun z hz => s0 z hz) Metric.isClosed_closedBall
  have s2 : tsupport (fun z => f (z - a)) ⊆ Metric.closedBall (x0 + a) (ρ / 2) :=
    closure_minimal (fun z hz => by
      have := Metric.mem_closedBall.1 (s0 _ hz)
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [dist_eq_norm] at this
      rwa [show z - (x0 + a) = z - a - x0 by abel]) Metric.isClosed_closedBall
  have c1 : Metric.closedBall x0 (ρ / 2) ⊆ Metric.ball x0 ρ := Metric.closedBall_subset_ball (by linarith)
  have c2 : Metric.closedBall (x0 + a) (ρ / 2) ⊆ Metric.ball (x0 + a) ρ := Metric.closedBall_subset_ball (by linarith)
  have i1 : ∫ z, f z = 1 := by
    simp only [f]
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  refine ⟨⟨f, hf, (isCompact_closedBall x0 (ρ / 2)).of_isClosed_subset (isClosed_tsupport _) s1, s1.trans (c1.trans h1)⟩,
    ⟨fun z => f (z - a), hf.comp (contDiff_id.sub contDiff_const),
      (isCompact_closedBall (x0 + a) (ρ / 2)).of_isClosed_subset (isClosed_tsupport _) s2, s2.trans (c2.trans h2)⟩,
    fun x => ⟨_, b.nonneg_normed x, rfl⟩, fun x => ⟨_, b.nonneg_normed (x - a), rfl⟩, i1, ?_, s1.trans c1, s2.trans c2, fun z => rfl, fun z => ?_⟩
  · exact (integral_sub_right_eq_self f a).trans i1
  · change ‖((b.normed volume z : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed z)]
    refine (b.normed_le_div_measure_closedBall_rIn volume z).trans_eq ?_
    rw [Measure.addHaar_real_closedBall volume x0 (by positivity : (0 : ℝ) ≤ ρ / 4), rank]

/-- **Steps at single sites give steps of means.** -/
theorem means_of_sites {g : GaugeGroup} (C : WilsonFamily g) {order : ℕ → ℕ} (ho : StrictMono order) (v : Fin 2 → C.Token)
    (h : ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧ ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∀ x y : Site (C.period (order k) * C.denominator N), ‖C.place N (order k) x‖ < r →
        ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < r →
        ‖C.finiteMoment N (order k) v ![x, y] - C.finiteMoment N (order k) v ![x, y + unit C N (order k)]‖ ≤ Real.exp (-(κ * n))) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ t t' : WilsonFamily.SeparatedTest 2,
        (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t' x = s) ∧ ∫ x, t x = 1 ∧ ∫ x, t' x = 1 ∧
        tsupport t ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) δ ∧
        tsupport t' ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) δ ∧
        ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ‖C.smear N (order k) v t - C.smear N (order k) v t'‖ ≤ Real.exp (-(κ * n)) := by
  obtain ⟨κ, hκ, h⟩ := h
  obtain ⟨V, hV, mk⟩ := tests
  let K : ℝ := 12 ^ 8 / V
  have hK : 0 < K := by positivity
  have hlim : Tendsto (fun n : ℕ => K * Real.exp (-(κ / 2 * n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => κ / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul K
    simpa [Function.comp_def] using this
  refine ⟨κ / 2, half_pos hκ, (h.and_eventually ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds one_pos)))).mono
    fun n ⟨⟨r, hr, h⟩, hn, hs⟩ δ hδ => ?_⟩
  have s1 := OMA.YMGap.Lattice.sep_line hn
  have s2 := OMA.YMGap.Lattice.sep_line (show 1 ≤ n + 1 by omega)
  rw [Nat.cast_succ] at s2
  have ea : (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)] : Points 2) =
      WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)] + WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis 1] := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact (add_zero (0 : Spacetime)).symm
    · change (EuclideanSpace.single timeAxis ((n : ℝ) + 1) : Spacetime) = EuclideanSpace.single timeAxis (n : ℝ) + EuclideanSpace.single timeAxis 1
      ext i
      by_cases hi : i = timeAxis <;> simp [PiLp.single_apply, hi]
  obtain ⟨d1, p1, q1⟩ := Metric.isOpen_iff.1 (WilsonFamily.separated 2).isOpen _ s1
  obtain ⟨d2, p2, q2⟩ := Metric.isOpen_iff.1 (WilsonFamily.separated 2).isOpen _ s2
  let ρ := min (min d1 d2) (min r δ)
  have hρ : 0 < ρ := lt_min (lt_min p1 p2) (lt_min hr hδ)
  have l1 : ρ ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ρ ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ρ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  rw [ea] at q2 ⊢
  obtain ⟨t, t', a1, a2, b1, b2, u1, u2, ht, hb⟩ := mk _ _ ρ hρ ((Metric.ball_subset_ball l1).trans q1) ((Metric.ball_subset_ball l2).trans q2)
  refine ⟨t, t', a1, a2, b1, b2, u1.trans (Metric.ball_subset_ball l4), u2.trans (Metric.ball_subset_ball l4), ?_⟩
  have hP : ∀ᶠ k : ℕ in atTop, (n : ℝ) + ρ + 2 < (C.period (order k)).val / 2 := by
    have h1 : Tendsto (fun k => ((C.period (order k)).val : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (C.periodStrict.tendsto_atTop.comp ho.tendsto_atTop)
    filter_upwards [h1.eventually_gt_atTop (2 * ((n : ℝ) + ρ + 2))] with k hk
    linarith
  have hD : ∀ᶠ N : ℕ in atTop, 1 ≤ ρ * (C.denominator N).val := by
    have h1 : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
    exact (h1.const_mul_atTop hρ).eventually_ge_atTop 1
  refine (h.and_eventually hP).mono fun k ⟨hk, hPk⟩ => (hk.and_eventually hD).mono fun N ⟨hN, hDN⟩ => ?_
  refine (smear_step C N (order k) v t t' hρ (by positivity) (Real.exp_pos _).le (fun z hz => u1 (subset_tsupport _ hz)) hb ht hPk hDN
    fun x y hx hy => hN x y (hx.trans_le l3) (hy.trans_le l3)).trans ?_
  have e1 : (3 * ρ) ^ 8 * (1 / ((ρ / 4) ^ 8 * V)) = K := by
    simp only [K]; field_simp; norm_num
  have e2 : Real.exp (-(κ * n)) = Real.exp (-(κ / 2 * n)) * Real.exp (-(κ / 2 * n)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, ← mul_assoc]
  have := mul_le_mul_of_nonneg_right hs.le (Real.exp_pos (-(κ / 2 * n))).le
  linarith

end OMA.YMGap.LatticePoint
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function OMA.YMGap.BoxAvg OMA.YMGap.BoxWilson
open scoped Topology
noncomputable section

namespace OMA.YMGap.BoxSteps

lemma g1 {l : ℕ} (n D : ℕ) (j : ℤ) : (((n : ℤ) * D + j : ℤ) : ZMod l) + ((D : ℤ) : ZMod l) = ((((n + 1 : ℕ) : ℤ) * D + j : ℤ) : ZMod l) := by
  push_cast; ring

lemma g2 {l D : ℕ} (P : ℕ) (j : ℤ) : (j : ZMod l) = (((0 : ZMod P).val * D : ℕ) : ZMod l) + (j : ZMod l) := by simp

lemma g3 {l : ℕ} (m D : ℕ) (j : ℤ) : (((m : ℤ) * D + j : ℤ) : ZMod l) = ((m * D : ℕ) : ZMod l) + (j : ZMod l) := by push_cast; ring

lemma g4 {l : ℕ} (a b : ℤ) : (a : ZMod l) - (b : ZMod l) = ((a - b : ℤ) : ZMod l) := by push_cast; ring

/-- An insertion only sees links near its site, once one unit is longer than its stencil. -/
lemma ins_dep {g : GaugeGroup} {C : WilsonFamily g} (hr : WilsonRegularity C) (v : C.Token) :
    ∃ s : ℕ, ∀ N p (x : Site (C.period p * C.denominator N)), s ≤ (C.denominator N).val →
      Dep {e | ∀ a, near ((C.denominator N).val : ℤ) (e.1 a - x a)} (C.insertion N p v x) := by
  obtain ⟨S, hS⟩ := hr.localSupport v
  refine ⟨S.sup fun z => Finset.univ.sup fun a => (z a).natAbs, fun N p x hs U V h => hS N p x U V fun e he _ => h e fun a => ?_⟩
  obtain ⟨z, hz, e1⟩ := Finset.mem_image.1 he
  refine ⟨z a, ?_, ?_⟩
  · have h0 : (z a).natAbs ≤ Finset.univ.sup fun a => (z a).natAbs := Finset.le_sup (f := fun a => (z a).natAbs) (Finset.mem_univ a)
    have h1 := Finset.le_sup (f := fun z : Axis → ℤ => Finset.univ.sup fun a => (z a).natAbs) hz
    have h2 := (h0.trans h1).trans hs
    zify at h2
    exact h2
  · rw [← e1]
    exact add_sub_cancel_right _ _

/-- The place of a site as an integer. -/
lemma int_place {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) (y : Site (C.period p * C.denominator N)) (a : Axis) (m : ℤ)
    (h : |C.place N p y a - m| < 1) : ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧
      y a = ((m * (C.denominator N).val + j : ℤ) : ZMod (C.period p * C.denominator N).val) := by
  have hD : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  refine ⟨(y a).valMinAbs - m * (C.denominator N).val, ?_, by rw [add_sub_cancel, ZMod.coe_valMinAbs]⟩
  change |((C.denominator N).val : ℝ)⁻¹ * ((y a).valMinAbs : ℝ) - m| < 1 at h
  have e : ((C.denominator N).val : ℝ)⁻¹ * ((y a).valMinAbs : ℝ) - m = (((y a).valMinAbs : ℝ) - m * (C.denominator N).val) / (C.denominator N).val := by
    field_simp
  rw [e, abs_div, abs_of_pos hD, div_lt_one hD] at h
  have : |(((y a).valMinAbs - m * (C.denominator N).val : ℤ) : ℝ)| ≤ (((C.denominator N).val : ℤ) : ℝ) := by
    push_cast; exact h.le
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **Steps at single sites from an inequality about boxes.** -/
theorem sites_of_boxes {g : GaugeGroup} (C : WilsonFamily g) (hr : WilsonRegularity C) {order : ℕ → ℕ} (ho : StrictMono order) (v : Fin 2 → C.Token)
    (h : ∃ (R : ℕ) (K κ : ℝ), 0 < K ∧ 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧ ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      (∀ w' (F : C(Configuration g (C.period (order k) * C.denominator N), ℂ)) (F' : (Axis → ZMod (C.period (order k)).val) → C(Configuration g (C.period (order k) * C.denominator N), ℂ)),
        Dep (box _ (C.period (order k)) (C.denominator N) n w') F → (∀ w, Dep (box _ (C.period (order k)) (C.denominator N) R w)ᶜ (F' w)) →
        ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar) ≤
        K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)) ∧
      (∀ i w x, inb _ (C.period (order k)) (C.denominator N) 1 w x → ∀ F : C(Configuration g (C.period (order k) * C.denominator N), ℂ),
        Dep (box _ (C.period (order k)) (C.denominator N) R w)ᶜ F →
        ‖∫ U, C.insertion N (order k) (v i) x U * F U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ≤
          K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)) ∧
      ∀ x y : Site (C.period (order k) * C.denominator N), ‖C.place N (order k) x‖ < r →
        ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < r →
        ‖∫ U, C.insertion N (order k) (v 0) x U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ *
          ‖∫ U, C.insertion N (order k) (v 1) y U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar) -
            ∫ U, C.insertion N (order k) (v 1) (y + OMA.YMGap.LatticePoint.unit C N (order k)) U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ≤
          Real.exp (-(κ * n))) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧ ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∀ x y : Site (C.period (order k) * C.denominator N), ‖C.place N (order k) x‖ < r →
        ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < r →
        ‖C.finiteMoment N (order k) v ![x, y] - C.finiteMoment N (order k) v ![x, y + OMA.YMGap.LatticePoint.unit C N (order k)]‖ ≤ Real.exp (-(κ * n)) := by
  obtain ⟨R, K, κ, hK, hκ, h⟩ := h
  have := C.probability
  obtain ⟨s0, hs0⟩ := ins_dep hr (v 0)
  obtain ⟨s1, hs1⟩ := ins_dep hr (v 1)
  let G : ℕ := (4 * R + 7) ^ 4
  let Q : ℕ := (G + 1) * (2 * R + 1)
  have hQ : 0 < Q := by positivity
  let θ : ℝ := K * (G : ℝ) ^ 2 / (1 + K * (G : ℝ) ^ 2)
  have hG : (0 : ℝ) < G := by simp only [G]; positivity
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := by rw [div_lt_one (by positivity)]; linarith
  let L : ℝ := -Real.log θ
  have hL : 0 < L := neg_pos.2 (Real.log_neg θ0 θ1)
  have hθ : ∀ j : ℕ, θ ^ j = Real.exp (-(L * j)) := fun j => by
    rw [show -(L * j) = j * Real.log θ by simp only [L]; ring, Real.exp_nat_mul, Real.exp_log θ0]
  let c : ℕ := 2 * R + 6
  let a : ℝ := L / (2 * Q)
  have ha : 0 < a := by positivity
  let K' : ℝ := K * Real.exp (L * (c / (2 * Q) + 1))
  let b : ℝ := min κ a
  have hb : 0 < b := lt_min hκ ha
  have hlim : Tendsto (fun n : ℕ => (2 * K' + 1) * Real.exp (-(b / 2 * n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => b / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * K' + 1)
    simpa [Function.comp_def] using this
  refine ⟨b / 2, half_pos hb, (h.and_eventually ((eventually_ge_atTop c).and (hlim.eventually (gt_mem_nhds one_pos)))).mono
    fun n ⟨⟨r, hr0, h⟩, hn, hsm⟩ => ⟨min r 1, lt_min hr0 one_pos, ?_⟩⟩
  have eP : ∀ᶠ k : ℕ in atTop, 2 * (n + R + 5) ≤ (C.period (order k)).val :=
    (C.periodStrict.tendsto_atTop.comp ho.tendsto_atTop).eventually_ge_atTop _
  have eD : ∀ᶠ N : ℕ in atTop, s0 ≤ (C.denominator N).val ∧ s1 ≤ (C.denominator N).val :=
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop _).and (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop _)
  refine (h.and_eventually eP).mono fun k ⟨h, hP⟩ => (h.and_eventually eD).mono fun N ⟨⟨h1, h2, h3⟩, d0, d1⟩ x y hx hy => ?_
  have hx1 := hx.trans_le (min_le_right _ _)
  have hy1 := hy.trans_le (min_le_right _ _)
  set μ := wilsonLaw g (C.period (order k) * C.denominator N) (C.beta N (order k)) C.haar with hμ
  let I : Fin 2 → Site (C.period (order k) * C.denominator N) → C(Configuration g (C.period (order k) * C.denominator N), ℂ) :=
    fun i x => ⟨C.insertion N (order k) (v i) x, hr.continuous N (order k) (v i) x⟩
  have mom : ∀ y, C.finiteMoment N (order k) v ![x, y] = ∫ U, I 0 x U * I 1 y U ∂μ := fun y => by
    unfold WilsonFamily.finiteMoment
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [Fin.prod_univ_two]
    rfl
  have px : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧ x i = (j : ZMod (C.period (order k) * C.denominator N).val) := fun i => by
    obtain ⟨j, hj, e⟩ := int_place C N (order k) x i 0 (by
      have := (PiLp.norm_apply_le (C.place N (order k) x) i).trans_lt hx1
      simpa using this)
    exact ⟨j, hj, by rw [e]; simp⟩
  have py : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧
      y i = (((if i = timeAxis then (n : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val) := fun i =>
    int_place C N (order k) y i _ (by
      have := (PiLp.norm_apply_le (C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)) i).trans_lt hy1
      rw [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs] at this
      by_cases hi : i = timeAxis
      · simpa [hi] using this
      · simpa [hi] using this)
  have py' : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧
      (y + OMA.YMGap.LatticePoint.unit C N (order k)) i = (((if i = timeAxis then ((n + 1 : ℕ) : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val) := fun i => by
    obtain ⟨j, hj, e⟩ := py i
    refine ⟨j, hj, ?_⟩
    by_cases hi : i = timeAxis
    · subst hi
      rw [OMA.YMGap.LatticePoint.unit_time, e, if_pos rfl, if_pos rfl]; exact g1 _ _ _
    · rw [OMA.YMGap.LatticePoint.unit_ne _ _ _ _ hi, e, if_neg hi, if_neg hi]
  let j : ℕ := (n - c) / (2 * Q)
  have hj : 2 * j * Q + c ≤ n := by
    have := Nat.div_mul_le_self (n - c) (2 * Q)
    have e : 2 * j * Q = (n - c) / (2 * Q) * (2 * Q) := by simp only [j]; ring
    omega
  have hj2 : (n : ℝ) ≤ (j + 1) * (2 * Q) + c := by
    have := Nat.lt_div_mul_add (a := n - c) (b := 2 * Q) (by omega)
    have e : n ≤ (j + 1) * (2 * Q) + c := by
      have : (j + 1) * (2 * Q) = (n - c) / (2 * Q) * (2 * Q) + 2 * Q := by simp only [j]; ring
      omega
    exact_mod_cast e
  have est : ∀ m : ℕ, (m = n ∨ m = n + 1) → ∀ y : Site (C.period (order k) * C.denominator N),
      (∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧ y i = (((if i = timeAxis then (m : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val)) →
      ‖∫ U, I 0 x U * I 1 y U ∂μ - (∫ U, I 0 x U ∂μ) * ∫ U, I 1 y U ∂μ‖ ≤ K' * Real.exp (-(b * n)) := fun m hm y hy => by
    have : NeZero (C.period (order k)).val := ⟨(C.period (order k)).pos.ne'⟩
    have mP : m < (C.period (order k)).val := by omega
    have i0 : inb (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) 1 0 x := fun i => by
      obtain ⟨j, hj, e⟩ := px i
      exact ⟨j, by simpa using hj, by rw [e]; exact g2 _ _⟩
    have i1 : inb (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) 1 (fun i => if i = timeAxis then (m : ZMod (C.period (order k)).val) else 0) y := fun i => by
      obtain ⟨j, hj, e⟩ := hy i
      refine ⟨j, by simpa using hj, ?_⟩
      rw [e]
      by_cases hi : i = timeAxis
      · simp only [hi, if_true]
        rw [ZMod.val_natCast_of_lt mP]; exact g3 _ _ _
      · simp only [hi, if_false, zero_mul, zero_add]; exact g2 _ _
    obtain ⟨jx, hjx, ex⟩ := px timeAxis
    obtain ⟨jy, hjy, ey⟩ := hy timeAxis
    rw [if_pos rfl] at ey
    have q1 := abs_le.1 hjx
    have q2 := abs_le.1 hjy
    have hD : (1 : ℤ) ≤ (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
    have hm' : (n : ℤ) ≤ m ∧ (m : ℤ) ≤ n + 1 := by omega
    have r1 := mul_le_mul_of_nonneg_right hm'.1 (by omega : (0 : ℤ) ≤ (C.denominator N).val)
    have r2 := mul_le_mul_of_nonneg_right hm'.2 (by omega : (0 : ℤ) ≤ (C.denominator N).val)
    have main := cov (haar := C.haar) (β := C.beta N (order k)) (PNat.mul_coe _ _) R n (2 * j) hK.le (h1 _) i0 i1 (A := I 0 x) (A' := I 1 y)
      (h2 0 _ x i0) (h2 1 _ y i1) ((hs0 N (order k) x d0).mono fun e he => he timeAxis) (hs1 N (order k) y d1)
      (c := m * (C.denominator N).val + jy - jx) (by rw [ey, ex]; exact g4 _ _) (by nlinarith) (by nlinarith) hj hP
    have e2 : K ^ 2 * (K * ((4 * R + 7) ^ 4 : ℕ) ^ 2 / (1 + K * ((4 * R + 7) ^ 4 : ℕ) ^ 2)) ^ (2 * j) = (K * θ ^ j) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm j 2]
    rw [e2] at main
    have m2 := le_of_sq_le_sq main (by positivity)
    refine m2.trans ?_
    rw [hθ, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
    have b1 : b * n ≤ a * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    have b2 : a * n ≤ L * (j + 1 + c / (2 * Q)) := by
      have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
      have : a * n ≤ a * ((j + 1) * (2 * Q) + c) := mul_le_mul_of_nonneg_left hj2 ha.le
      refine this.trans_eq ?_
      simp only [a]; field_simp
    linarith
  have e1 := est n (Or.inl rfl) y py
  have e2 := est (n + 1) (Or.inr rfl) _ py'
  have e3 := h3 x y (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _))
  have e3' : ‖(∫ U, I 0 x U ∂μ) * (∫ U, I 1 y U ∂μ - ∫ U, I 1 (y + OMA.YMGap.LatticePoint.unit C N (order k)) U ∂μ)‖ ≤ Real.exp (-(b * n)) := by
    rw [norm_mul]
    exact e3.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))
  rw [mom, mom]
  set p := ∫ U, I 0 x U * I 1 y U ∂μ
  set p' := ∫ U, I 0 x U * I 1 (y + OMA.YMGap.LatticePoint.unit C N (order k)) U ∂μ
  set α := ∫ U, I 0 x U ∂μ
  set γ := ∫ U, I 1 y U ∂μ
  set γ' := ∫ U, I 1 (y + OMA.YMGap.LatticePoint.unit C N (order k)) U ∂μ
  have e : p - p' = (p - α * γ) - (p' - α * γ') + α * (γ - γ') := by ring
  rw [e]
  have f1 := norm_add_le ((p - α * γ) - (p' - α * γ')) (α * (γ - γ'))
  have f2 := norm_sub_le (p - α * γ) (p' - α * γ')
  have f3 : Real.exp (-(b * n)) = Real.exp (-(b / 2 * n)) * Real.exp (-(b / 2 * n)) := by rw [← Real.exp_add]; congr 1; ring
  have f4 : (2 * K' + 1) * Real.exp (-(b * n)) ≤ Real.exp (-(b / 2 * n)) := by
    rw [f3, ← mul_assoc]
    have := mul_le_mul_of_nonneg_right hsm.le (Real.exp_pos (-(b / 2 * n))).le
    linarith
  linarith

end OMA.YMGap.BoxSteps
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R4_H1_R1.H2 :=
  fun _ C _ hr ho v h => OMA.YMGap.LatticePoint.means_of_sites C ho v (OMA.YMGap.BoxSteps.sites_of_boxes C hr ho v h)
