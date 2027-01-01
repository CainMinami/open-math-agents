import OMAStatements.S_mo_444173
import Mathlib

-- Reduction mo-444173.R1 of Centralizers in diffeomorphism groups
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_444173_R1

open Set Filter Topology Asymptotics
open scoped ContDiff

/- All three conditions below are properties of f alone. The statement's
private definitions are repeated locally to keep the hypotheses independent.
The radial extension, area condition and topology are those of the statement
by @deepqntm.

H1 asks for separation of homoclinic orbits by their first order asymptotics.
The same linear map must fit both tails, send normal to normal and preserve
signed volume. At a saddle the two limiting tangent directions and the
normal thus constrain the product of the incoming and outgoing scales. -/
def H1 : Prop := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let R := fun (p : Equiv.Perm S) (x : E) =>
    if hx : x = 0 then 0 else
      ‖x‖ • (p ⟨‖x‖⁻¹ • x, by
        change dist (‖x‖⁻¹ • x) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩ : E)
  let A := {p : Equiv.Perm S // ContDiffOn ℝ ∞ (R p) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (R p.symm) {0}ᶜ ∧
    ∀ x : S, LinearMap.det (fderiv ℝ (R p) (x : E)).toLinearMap = 1}
  let T := TopologicalSpace.generateFrom {U | ∃ (f : A) (k : ℕ) (ε : ℝ), 0 < ε ∧
    U = {g : A | ∀ j ≤ k, ∀ x : S, ‖iteratedFDeriv ℝ j (R g.val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε}}
  let tag := fun (p : Equiv.Perm S) (y a : S) => y ≠ a ∧ ∃ q : ℕ, 0 < q ∧ (p ^ q) a = a ∧
    Tendsto (fun k : ℕ => (p ^ (q*k)) y) atTop (𝓝 a) ∧
    Tendsto (fun k : ℕ => (p⁻¹ ^ (q*k)) y) atTop (𝓝 a)
  let d := fun (f : A) (y a : S) (m : ℕ → ℤ) (i : ℕ) =>
    ((f.val ^ m i) y : E) - (a : E)
  exact {f : A | ∀ y a z b : S, tag f.val y a → tag f.val z b →
    ∀ L : E →L[ℝ] E, LinearMap.det L.toLinearMap = 1 → L (a : E) = (b : E) →
    (∀ m : ℕ → ℤ, Tendsto (fun i => (f.val ^ m i) y) atTop (𝓝 a) →
      (fun i => d f z b m i - L (d f y a m i)) =o[atTop] (d f y a m)) →
    ∃ n : ℤ, z = (f.val ^ n) y} ∈ @residual A T

/- H2 asks for approximations by homoclinic points with a bound on the
possible shift at a given derivative budget. Both the sequence used for
approximation and the cutoff may depend on the point and the budget.
For each long iterate one witness in the orbit closure suffices. At a
hyperbolic saddle the two asymptotic directions and radial rays motivate
the unique differentiability condition. Countably many individual points
and countably many proper minimal sets may be missed. -/
def H2 : Prop := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let R := fun (p : Equiv.Perm S) (x : E) =>
    if hx : x = 0 then 0 else
      ‖x‖ • (p ⟨‖x‖⁻¹ • x, by
        change dist (‖x‖⁻¹ • x) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩ : E)
  let A := {p : Equiv.Perm S // ContDiffOn ℝ ∞ (R p) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (R p.symm) {0}ᶜ ∧
    ∀ x : S, LinearMap.det (fderiv ℝ (R p) (x : E)).toLinearMap = 1}
  let T := TopologicalSpace.generateFrom {U | ∃ (f : A) (k : ℕ) (ε : ℝ), 0 < ε ∧
    U = {g : A | ∀ j ≤ k, ∀ x : S, ‖iteratedFDeriv ℝ j (R g.val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε}}
  let tag := fun (p : Equiv.Perm S) (y a : S) => y ≠ a ∧ ∃ q : ℕ, 0 < q ∧ (p ^ q) a = a ∧
    Tendsto (fun k : ℕ => (p ^ (q*k)) y) atTop (𝓝 a) ∧
    Tendsto (fun k : ℕ => (p⁻¹ ^ (q*k)) y) atTop (𝓝 a)
  let O := fun (f : A) (x : S) => closure (range fun n : ℤ => (f.val ^ n) x)
  exact {f : A | ∀ K : ℝ, 0 < K → ∃ C : Set (Set S), C.Countable ∧
    (∀ U ∈ C, U ≠ univ ∧ ∀ x ∈ U, O f x = U) ∧
    Set.Countable {x : S | x ∉ ⋃₀ C ∧ ¬ ∃ N : ℕ, x ∈ closure {y : S |
      (∃ a, tag f.val y a) ∧ ∀ n : ℤ, N < n.natAbs → ∃ z ∈ O f y,
      UniqueDiffWithinAt ℝ {v : E | ∃ u ∈ O f y, ∃ r : ℝ, 0 < r ∧ v = r • (u : E)} (z : E) ∧
      K < ‖fderiv ℝ (R (f.val ^ n)) (z : E)‖}}} ∈ @residual A T

/- H3 concerns one finite period at a time. -/
def H3 : Prop := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let R := fun (p : Equiv.Perm S) (x : E) =>
    if hx : x = 0 then 0 else
      ‖x‖ • (p ⟨‖x‖⁻¹ • x, by
        change dist (‖x‖⁻¹ • x) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩ : E)
  let A := {p : Equiv.Perm S // ContDiffOn ℝ ∞ (R p) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (R p.symm) {0}ᶜ ∧
    ∀ x : S, LinearMap.det (fderiv ℝ (R p) (x : E)).toLinearMap = 1}
  let T := TopologicalSpace.generateFrom {U | ∃ (f : A) (k : ℕ) (ε : ℝ), 0 < ε ∧
    U = {g : A | ∀ j ≤ k, ∀ x : S, ‖iteratedFDeriv ℝ j (R g.val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε}}
  letI : TopologicalSpace A := T
  exact ∀ q : ℕ, 0 < q → Dense (interior {f : A | {x : S | (f.val ^ q) x = x}.Finite})

/- Sierpinski's closed partition argument on the real line. If the
complement of the interiors is nonempty, Baire gives a neighborhood
where this complement belongs to a single piece. Connectedness then
forces the whole local component into that piece. -/
lemma countable_path_cover {ι : Type} [Countable ι] (A : ι → Set ℝ)
    (hc : ∀ i, IsClosed (A i)) (hu : ∀ x, ∃ i, x ∈ A i)
    (hd : ∀ i j x, x ∈ A i → x ∈ A j → i = j) :
    ∃ i, ∀ x, x ∈ A i := by
  let D := (⋃ i, interior (A i))ᶜ
  have hD : IsClosed D := (isOpen_iUnion fun i => isOpen_interior).isClosed_compl
  have reg : ∀ x : ℝ, ∃ i, x ∈ interior (A i) := by
    by_contra! hn
    obtain ⟨x,hx⟩ := hn
    have : Nonempty D := ⟨⟨x, by simpa [D] using hx⟩⟩
    have : CompleteSpace D := hD.completeSpace_coe
    let F := fun i => (Subtype.val : D → ℝ) ⁻¹' A i
    have cov : ⋃ i, F i = univ := eq_univ_of_forall (fun z => mem_iUnion.mpr (hu z.val))
    obtain ⟨i, z, hz⟩ := nonempty_interior_of_iUnion_of_closed
      (f:=F) (fun j => (hc j).preimage continuous_subtype_val) cov
    obtain ⟨U, hU, hUF⟩ := isOpen_induced_iff.mp
      (show IsOpen (interior (F i)) from isOpen_interior)
    have hzU : z.val ∈ U := by change z ∈ Subtype.val ⁻¹' U; rw [hUF]; exact hz
    have hloc : ∀ y ∈ U, y ∈ D → y ∈ A i := by
      intro y hy hdy
      have hmem : (⟨y,hdy⟩ : D) ∈ interior (F i) := by rw [← hUF]; exact hy
      exact (show (⟨y,hdy⟩ : D) ∈ F i from interior_subset hmem)
    have hzA := hloc z.val hzU z.property
    let V := connectedComponentIn U z.val
    have hzV : z.val ∈ V := mem_connectedComponentIn hzU
    have hVp : IsPreconnected V := isPreconnected_connectedComponentIn
    apply z.property
    refine mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (connectedComponentIn_mem_nhds (hU.mem_nhds hzU)) ?_)⟩
    intro y hy
    obtain ⟨j,hj⟩ := hu y
    by_cases hij : j = i
    · exact hij ▸ hj
    have hsub : V ⊆ A j ∪ (interior (A j))ᶜ := fun a _ => by
      by_cases h : a ∈ interior (A j)
      · exact Or.inl (interior_subset h)
      · exact Or.inr h
    obtain ⟨w,hwV,hwj,hwn⟩ := isPreconnected_closed_iff.mp hVp _ _ (hc j)
      isOpen_interior.isClosed_compl hsub ⟨y,hy,hj⟩
      ⟨z.val,hzV,fun h => hij (hd j i z.val (interior_subset h) hzA)⟩
    have hwD : w ∈ D := by
      intro hw
      obtain ⟨k,hk⟩ := mem_iUnion.mp hw
      have hkj := hd k j w (interior_subset hk) hwj
      exact hwn (hkj ▸ hk)
    exact (hij (hd j i w hwj (hloc w (connectedComponentIn_subset U z.val hwV) hwD))).elim
  obtain ⟨i,hi⟩ := hu 0
  have hop (j : ι) : IsOpen (A j) := by
    rw [← interior_eq_iff_isOpen]
    refine Subset.antisymm interior_subset (fun x hx => ?_)
    obtain ⟨k,hk⟩ := reg x
    exact (hd k j x (interior_subset hk) hx) ▸ hk
  have he := (show IsClopen (A i) from ⟨(hc i), hop i⟩).eq_univ ⟨0,hi⟩
  exact ⟨i,fun x => he.symm ▸ (mem_univ x)⟩

lemma path_uniqueness {X : Type} [TopologicalSpace X] {ι : Type} [Countable ι] (A : ι → Set X)
    (hc : ∀ i, IsClosed (A i)) {s : Set X}
    (hu : ∀ x ∈ s, ∃ i, x ∈ A i)
    (hd : ∀ i j x, x ∈ s → x ∈ A i → x ∈ A j → i = j)
    (hp : IsPathConnected s) : ∃ i, s ⊆ A i := by
  obtain ⟨x,hx⟩ := hp.nonempty
  obtain ⟨i,hi⟩ := hu x hx
  refine ⟨i, ?_⟩
  intro y hy
  obtain ⟨γ,hγ⟩ := hp.joinedIn x hx y hy
  obtain ⟨k,hk⟩ := countable_path_cover (fun j => γ.extend ⁻¹' A j)
    (fun j => (hc j).preimage γ.continuous_extend) (fun t => hu _ (hγ _))
    (fun j k t => hd j k _ (hγ _))
  have h0 : γ.extend 0 ∈ A k := hk 0
  have h1 : γ.extend 1 ∈ A k := hk 1
  rw [γ.extend_zero] at h0
  rw [γ.extend_one] at h1
  exact (hd k i x hx h0 hi) ▸ h1

/- It suffices to use a single stereographic chart and avoid the images
of all exceptional points in that chart. -/
lemma punctured_chart
    {B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hB : B.Countable) :
    ∃ s, IsPathConnected s ∧ Dense s ∧ s ⊆ Bᶜ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let P := EuclideanSpace ℝ (Fin 2)
  have hr : 1 < Module.rank ℝ E := by
    apply Module.one_lt_rank_of_one_lt_finrank
    norm_num [E]
  have hs : IsPathConnected S := isPathConnected_sphere hr 0 (by norm_num)
  obtain ⟨v,hv⟩ := hs.nonempty
  let p : S := ⟨v,hv⟩
  have : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by norm_num [E]⟩
  let e := stereographic' 2 p
  have ht : e.target = univ := stereographic'_target p
  have hd : e.source = {p}ᶜ := stereographic'_source p
  have hcont : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  let C : Set P := e '' B
  have hc : C.Countable := hB.image e
  have hp : IsPathConnected Cᶜ := hc.isPathConnected_compl_of_one_lt_rank (by
    apply Module.one_lt_rank_of_one_lt_finrank
    norm_num [P])
  refine ⟨e.symm '' Cᶜ, hp.image hcont, ?_, ?_⟩
  · have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hs.isConnected
    have : Nontrivial S := ⟨p, -p, by
      intro he
      have he' : v = -v := congrArg Subtype.val he
      have h0 : v = 0 := by
        have hzero : (2:ℝ) • v = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he'
        exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)
      simp [h0,S] at hv⟩
    have hsource : Dense e.source := hd.symm ▸ dense_compl_singleton p
    have hfull : e.source ⊆ closure (e.symm '' Cᶜ) := by
      intro x hx
      have hx' := image_closure_subset_closure_image hcont
        (mem_image_of_mem e.symm ((hc.dense_compl ℝ) (e x)))
      rwa [e.left_inv hx] at hx'
    exact fun x => (closure_minimal hfull isClosed_closure) (hsource x)
  · rintro _ ⟨y,hy,rfl⟩ h
    apply hy
    exact ⟨e.symm y,h,e.right_inv (ht.symm ▸ mem_univ y)⟩

lemma select_power {X : Type} [TopologicalSpace X] [T2Space X]
    (f : Equiv.Perm X) (g : X → X)
    (hf : ∀ n : ℤ, Continuous ⇑(f ^ n)) (hg : Continuous g)
    (M : X → Prop) (P : X → ℤ → Prop)
    (hs : ∀ y, M y → ∃ n : ℤ, g y = (f ^ n) y)
    (hb : ∀ y (n : ℤ), g y = (f ^ n) y → ¬ P y n)
    {x : X} {N : ℕ} (hx : x ∈ closure {y | M y ∧
      ∀ n : ℤ, N < n.natAbs → P y n}) :
    ∃ n : ℤ, g x = (f ^ n) x := by
  let F := fun n : ℤ => {y | g y = (f ^ n) y}
  have hc : IsClosed (⋃ n ∈ Icc (-(N:ℤ)) (N:ℤ), F n) :=
    (finite_Icc _ _).isClosed_biUnion fun i _ => isClosed_eq hg (hf i)
  have hin : x ∈ ⋃ n ∈ Icc (-(N:ℤ)) (N:ℤ), F n := by
    refine closure_minimal ?_ hc hx
    rintro y ⟨ha,hD⟩
    obtain ⟨n,hn⟩ := hs y ha
    have hle : n.natAbs ≤ N := le_of_not_gt (fun h => hb y n hn (hD n h))
    exact mem_biUnion (show n ∈ Icc (-(N:ℤ)) (N:ℤ) by
      rw [mem_Icc]; omega) hn
  obtain ⟨n,_,he⟩ := mem_iUnion₂.mp hin
  exact ⟨n,he⟩

lemma perm_powers_continuous {X : Type} [TopologicalSpace X] (f : Equiv.Perm X)
    (hf : Continuous ⇑f) (hi : Continuous ⇑f.symm) (n : ℤ) : Continuous ⇑(f ^ n) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
    exact hf.iterate k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact hi.iterate _

lemma orbit_agreement {X : Type} [TopologicalSpace X] [T2Space X]
    (f g : Equiv.Perm X) (hcomm : Commute g f)
    (hf : ∀ n : ℤ, Continuous ⇑(f ^ n)) (hg : Continuous ⇑g)
    {n : ℤ} {x : X} (hx : g x = (f ^ n) x) :
    EqOn g ⇑(f ^ n) (closure (range fun k : ℤ => (f ^ k) x)) := by
  refine EqOn.closure ?_ hg (hf n)
  rintro _ ⟨k,rfl⟩
  rw [← Equiv.Perm.mul_apply, (hcomm.zpow_right k).eq, Equiv.Perm.mul_apply, hx,
    ← Equiv.Perm.mul_apply, ((Commute.refl f).zpow_zpow k n).eq, Equiv.Perm.mul_apply]

/- An agreement on one point of a minimal set propagates throughout it.
Include each remaining minimal set as a separate piece of the partition. -/
lemma synchronize {X : Type} [TopologicalSpace X] [T2Space X]
    (f g : Equiv.Perm X) (hcomm : Commute g f)
    (hf : ∀ n : ℤ, Continuous ⇑(f ^ n)) (hg : Continuous ⇑g)
    {s : Set X} (hp : IsPathConnected s) (hd : Dense s)
    (hu : ∀ x ∈ s, ∀ i j : ℤ, (f ^ i) x = (f ^ j) x → i = j)
    (C : Set (Set X)) (hC : C.Countable)
    (hm : ∀ U ∈ C, U ≠ univ ∧ ∀ x ∈ U, closure (range fun k : ℤ => (f ^ k) x) = U)
    (hcov : ∀ x ∈ s, x ∉ ⋃₀ C → ∃ i : ℤ, g x = (f ^ i) x) :
    ∃ n : ℤ, g = f ^ n := by
  classical
  let D := {U ∈ C | ∀ x ∈ U, ∀ k : ℤ, g x ≠ (f ^ k) x}
  have : Countable D := countable_coe_iff.mpr (hC.mono (fun _ h => h.1))
  let A : ℤ ⊕ D → Set X := Sum.elim (fun i => {x | g x = (f ^ i) x}) Subtype.val
  have hclosed : ∀ i, IsClosed (A i) := by
    rintro (i|U)
    · exact isClosed_eq hg (hf i)
    · change IsClosed U.val
      rcases U.val.eq_empty_or_nonempty with e|⟨x,hx⟩
      · rw [e]; exact isClosed_empty
      · rw [← (hm U.val U.property.1).2 x hx]
        exact isClosed_closure
  have hcover : ∀ x ∈ s, ∃ i, x ∈ A i := by
    intro x hx
    by_cases he : ∃ i : ℤ, g x = (f ^ i) x
    · obtain ⟨i,hi⟩ := he
      exact ⟨Sum.inl i, hi⟩
    have hxc : x ∈ ⋃₀ C := Classical.byContradiction fun h => he (hcov x hx h)
    obtain ⟨U,hU,hxu⟩ := mem_sUnion.mp hxc
    have hD : U ∈ D := by
      refine ⟨hU, ?_⟩
      intro y hy k heq
      have h := orbit_agreement f g hcomm hf hg heq
      rw [(hm U hU).2 y hy] at h
      exact he ⟨k,h hxu⟩
    exact ⟨Sum.inr ⟨U,hD⟩, hxu⟩
  have heq : ∀ i j x, x ∈ s → x ∈ A i → x ∈ A j → i = j := by
    rintro (i|U) (j|V) x hx h1 h2
    · exact congrArg Sum.inl (hu x hx i j (Eq.trans (Eq.symm h1) h2))
    · exact (V.property.2 x h2 i h1).elim
    · exact (U.property.2 x h1 j h2).elim
    · exact congrArg Sum.inr (Subtype.ext (((hm _ U.property.1).2 x h1).symm.trans
        ((hm _ V.property.1).2 x h2)))
  obtain ⟨i,hi⟩ := path_uniqueness A hclosed hcover heq hp
  have hall : A i = univ := eq_univ_of_forall fun x => closure_minimal hi (hclosed i) (hd x)
  rcases i with n|U
  · exact ⟨n,Equiv.ext fun x => show x ∈ A (Sum.inl n) from hall.symm ▸ mem_univ x⟩
  · exact ((hm U.val U.property.1).1 hall).elim

/- On a set of unique differentiability agreement determines the derivative.
For the inequality it also suffices to use the zero default of fderiv. -/
lemma bound_on_cone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {u v : E → E} {z : E}
    (hd : DifferentiableAt ℝ u z)
    (hu : UniqueDiffWithinAt ℝ S z) (hz : z ∈ S) (he : EqOn u v S) :
    ‖fderiv ℝ v z‖ ≤ ‖fderiv ℝ u z‖ := by
  by_cases hv : DifferentiableAt ℝ v z
  · have heq : fderiv ℝ v z = fderiv ℝ u z :=
      hu.eq (hv.hasFDerivAt.hasFDerivWithinAt)
        (hd.hasFDerivAt.hasFDerivWithinAt.congr he.symm (he hz).symm)
    rw [heq]
  · rw [fderiv_zero_of_not_differentiableAt hv, norm_zero]
    exact norm_nonneg _

lemma radial_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hs : ∀ x : S, (x : E) ≠ 0)
    (p : Equiv.Perm S) (R : E → E)
    (hR : ∀ x : S, R (x : E) = (p x : E))
    (hd : ContinuousOn R {0}ᶜ) : Continuous ⇑p := by
  apply continuous_induced_rng.mpr
  have h := hd.comp_continuous (continuous_subtype_val (p := fun x => x ∈ S)) hs
  exact h.congr (fun x => hR x)

lemma radial_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hs : IsCompact S) (hx : ∀ x : S, (x : E) ≠ 0)
    (u : E → E) (hd : ContDiffOn ℝ ∞ u {0}ᶜ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : S, ‖fderiv ℝ u (z : E)‖ ≤ K := by
  have hsub : S ⊆ ({0}ᶜ : Set E) := fun x h => hx ⟨x,h⟩
  obtain ⟨M,hM⟩ := hs.bddAbove_image
    ((hd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).mono hsub).norm
  exact ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z =>
    le_trans (hM (mem_image_of_mem _ z.property)) (le_max_right _ _)⟩

lemma finitely_many_fixed {X Y : Type} [TopologicalSpace X] (F : X → Equiv.Perm Y)
    (h : ∀ q : ℕ, 0 < q → Dense (interior {f : X | {x : Y | (F f ^ q) x = x}.Finite})) :
    ∀ᶠ f in residual X, Set.Countable {x : Y | ∃ i j : ℤ, i ≠ j ∧
      (F f ^ i) x = (F f ^ j) x} := by
  have all : ∀ᶠ f in residual X, ∀ q : ℕ, 0 < q → {x : Y | (F f ^ q) x = x}.Finite := by
    refine eventually_countable_forall.mpr ?_
    intro q
    by_cases hq : 0 < q
    · exact Filter.mem_of_superset (residual_of_dense_open isOpen_interior (h q hq))
        (fun f hx _ => show f ∈ {w : X | {x : Y | (F w ^ q) x = x}.Finite} from interior_subset hx)
    · exact Eventually.of_forall (fun _ he => (hq he).elim)
  refine all.mono ?_
  intro f hf
  let B := fun q : ℕ => {x : Y | 0 < q ∧ (F f ^ q) x = x}
  have hB (q : ℕ) : (B q).Countable := by
    by_cases hq : 0 < q
    · exact (hf q hq).countable.mono (fun _ h => h.2)
    · simp [B,hq]
  refine (countable_iUnion hB).mono ?_
  rintro x ⟨i,j,hne,he⟩
  have diff (r s : ℤ) (hr : s < r) (hij : (F f ^ r) x = (F f ^ s) x) :
      x ∈ ⋃ q, B q := by
    refine mem_iUnion.mpr ⟨(r-s).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), show r - s = -s + r by omega,
      zpow_add, Equiv.Perm.mul_apply, hij, ← Equiv.Perm.mul_apply,
      ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact diff j i hlt he.symm
  · exact diff i j hgt he

lemma deriv_ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → E) (x y : E) (hd : DifferentiableAt ℝ u x)
    (h : ∀ r : ℝ, 0 < r → u (r • x) = r • y) :
    fderiv ℝ u x x = y := by
  have hd' : HasFDerivAt u (fderiv ℝ u x) ((fun r : ℝ => r • x) 1) := by
    simpa using hd.hasFDerivAt
  have hs : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have ht : HasDerivAt (fun r : ℝ => r • y) y 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const y
  exact (hd'.comp_hasDerivAt 1 hs).unique
    (ht.congr_of_eventuallyEq ((eventually_gt_nhds zero_lt_one).mono h))

/- Commutation transports every subsequence of returns. Differentiability
at the limit gives the same linear approximation for all these sequences. -/
lemma asymptotic_match {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (f g : Equiv.Perm S) (hcomm : Commute g f)
    (u : E → E) (hu : ∀ x : S, u (x : E) = (g x : E))
    (y a : S) (hd : DifferentiableAt ℝ u (a : E))
    (m : ℕ → ℤ) (hm : Tendsto (fun i => (f ^ m i) y) atTop (𝓝 a)) :
    (fun i => ((f ^ m i) (g y) : E) - (g a : E) -
      fderiv ℝ u (a : E) (((f ^ m i) y : E) - (a : E))) =o[atTop]
      (fun i => ((f ^ m i) y : E) - (a : E)) := by
  have ht := (continuous_subtype_val.tendsto a).comp hm
  have he (i : ℕ) : g ((f ^ m i) y) = (f ^ m i) (g y) :=
    DFunLike.congr_fun (hcomm.zpow_right (m i)).eq y
  have hh := hd.hasFDerivAt.isLittleO.comp_tendsto ht
  simpa only [Function.comp_def, hu, he] using hh

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_444173.main := by
  classical
  intro Hh Hg Hp
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let R := fun (p : Equiv.Perm S) (x : E) =>
    if hx : x = 0 then 0 else
      ‖x‖ • (p ⟨‖x‖⁻¹ • x, by
        change dist (‖x‖⁻¹ • x) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩ : E)
  let A := {p : Equiv.Perm S // ContDiffOn ℝ ∞ (R p) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (R p.symm) {0}ᶜ ∧
    ∀ x : S, LinearMap.det (fderiv ℝ (R p) (x : E)).toLinearMap = 1}
  let T := TopologicalSpace.generateFrom {U | ∃ (f : A) (k : ℕ) (ε : ℝ), 0 < ε ∧
    U = {g : A | ∀ j ≤ k, ∀ x : S, ‖iteratedFDeriv ℝ j (R g.val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε}}
  let tag := fun (p : Equiv.Perm S) (y a : S) => y ≠ a ∧ ∃ q : ℕ, 0 < q ∧ (p ^ q) a = a ∧
    Tendsto (fun k : ℕ => (p ^ (q*k)) y) atTop (𝓝 a) ∧
    Tendsto (fun k : ℕ => (p⁻¹ ^ (q*k)) y) atTop (𝓝 a)
  let d := fun (f : A) (y a : S) (m : ℕ → ℤ) (i : ℕ) =>
    ((f.val ^ m i) y : E) - (a : E)
  let O := fun (f : A) (x : S) => closure (range fun n : ℤ => (f.val ^ n) x)
  let cone := fun B : Set S => {v : E | ∃ u ∈ B, ∃ r : ℝ, 0 < r ∧ v = r • (u : E)}
  let escape := fun (f : A) (K : ℝ) (y : S) (n : ℤ) => ∃ z ∈ O f y,
    UniqueDiffWithinAt ℝ (cone (O f y)) (z : E) ∧ K < ‖fderiv ℝ (R (f.val ^ n)) (z : E)‖
  let good := fun (f : A) (K : ℝ) (x : S) => ∃ N : ℕ, x ∈ closure {y : S |
    (∃ a, tag f.val y a) ∧ ∀ n : ℤ, N < n.natAbs → escape f K y n}
  let repeats := fun f : A => {x : S | ∃ n m : ℤ, n ≠ m ∧ (f.val ^ n) x = (f.val ^ m) x}
  let L := @residual A T
  change ∀ᶠ f in L, ∀ y a z b : S, tag f.val y a → tag f.val z b →
    ∀ L : E →L[ℝ] E, LinearMap.det L.toLinearMap = 1 → L (a : E) = (b : E) →
    (∀ m : ℕ → ℤ, Tendsto (fun i => (f.val ^ m i) y) atTop (𝓝 a) →
      (fun i => d f z b m i - L (d f y a m i)) =o[atTop] (d f y a m)) →
    ∃ n : ℤ, z = (f.val ^ n) y at Hh
  change ∀ᶠ f in L, ∀ K : ℝ, 0 < K → ∃ C : Set (Set S), C.Countable ∧
    (∀ U ∈ C, U ≠ univ ∧ ∀ x ∈ U, O f x = U) ∧
    Set.Countable {x : S | x ∉ ⋃₀ C ∧ ¬ good f K x} at Hg
  have hfreq : ∀ᶠ f in L, (repeats f).Countable :=
    @finitely_many_fixed A S T (fun f : A => f.val) Hp
  change ∀ᶠ f in L, ∀ g : A, Commute g.val f.val → ∃ n : ℤ, g.val = f.val ^ n
  refine (Hh.and (Hg.and hfreq)).mono ?_
  rintro f ⟨hmark,hgrow,hper⟩ g hcomm
  have hunit (u : S) : ‖(u : E)‖ = 1 := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using u.property
  have hnz (u : S) : (u : E) ≠ 0 :=
    norm_ne_zero_iff.mp ((hunit u).symm ▸ one_ne_zero)
  have ray (p : Equiv.Perm S) (u : S) (r : ℝ) (hr : 0 < r) :
      R p (r • (u : E)) = r • (p u : E) := by
    have hnorm : ‖r • (u : E)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, hunit, mul_one]
    have hne : r • (u : E) ≠ 0 := smul_ne_zero hr.ne' (hnz u)
    dsimp only [R]
    rw [dif_neg hne]
    congr 1
    · apply congrArg (fun v : S => (p v : E))
      apply Subtype.ext
      change ‖r • (u : E)‖⁻¹ • r • (u : E) = (u : E)
      rw [hnorm, inv_smul_smul₀ hr.ne']
  have hon (p : Equiv.Perm S) (u : S) : R p (u : E) = (p u : E) := by
    simpa only [one_smul] using ray p u 1 zero_lt_one
  have hfc := perm_powers_continuous f.val
    (radial_continuous hnz _ _ (hon f.val) f.property.1.continuousOn)
    (radial_continuous hnz _ _ (hon f.val.symm) f.property.2.1.continuousOn)
  have hgc := radial_continuous hnz _ _ (hon g.val) g.property.1.continuousOn
  obtain ⟨K,hK,hbound⟩ := radial_bound (isCompact_sphere (0 : E) 1) hnz _ g.property.1
  obtain ⟨C,hC,hmin,hexc⟩ := hgrow K hK
  obtain ⟨s,hpath,hdense,hsub⟩ := punctured_chart (hper.union hexc)
  refine synchronize f.val g.val hcomm hfc hgc hpath hdense ?_ C hC hmin ?_
  · intro x hx i j hij
    by_contra hne
    exact hsub hx (Or.inl ⟨i,j,hne,hij⟩)
  intro x hx hout
  have hg : good f K x := Classical.byContradiction fun h =>
    hsub hx (Or.inr ⟨hout,h⟩)
  obtain ⟨N,hN⟩ := hg
  refine select_power f.val g.val hfc hgc (fun y => ∃ a, tag f.val y a)
    (escape f K) ?_ ?_ hN
  · rintro y ⟨a,ha⟩
    have hdiff : DifferentiableAt ℝ (R g.val) (a : E) :=
      (g.property.1.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (hnz a))
    have hga : tag f.val (g.val y) (g.val a) := by
      obtain ⟨hne,q,hq,hfix,hplus,hminus⟩ := ha
      have lift (p : Equiv.Perm S) (hc : Commute g.val p)
          (h : Tendsto (fun k : ℕ => (p ^ (q*k)) y) atTop (𝓝 a)) :
          Tendsto (fun k : ℕ => (p ^ (q*k)) (g.val y)) atTop (𝓝 (g.val a)) :=
        ((hgc.tendsto a).comp h).congr' (Eventually.of_forall
          fun k => Equiv.congr_fun (hc.pow_right (q*k)).eq y)
      refine ⟨g.val.injective.ne hne, q, hq, ?_, lift _ hcomm hplus,
        lift _ hcomm.inv_right hminus⟩
      rw [← Equiv.Perm.mul_apply, ← (hcomm.pow_right q).eq, Equiv.Perm.mul_apply, hfix]
    exact hmark y a (g.val y) (g.val a) ha hga (fderiv ℝ (R g.val) (a : E))
      (g.property.2.2 a) (deriv_ray _ _ _ hdiff (ray g.val a))
      (asymptotic_match _ _ hcomm _ (hon g.val) _ _ hdiff)
  intro y n heq hesc
  obtain ⟨z,hz,hd,hl⟩ := hesc
  have hO : EqOn g.val ⇑(f.val ^ n) (O f y) := orbit_agreement _ _ hcomm hfc hgc heq
  have hcone : EqOn (R g.val) (R (f.val ^ n)) (cone (O f y)) := by
    rintro _ ⟨u,hu,r,hr,rfl⟩
    rw [ray _ _ _ hr, ray _ _ _ hr, hO hu]
  have hz' : (z : E) ∈ cone (O f y) := ⟨z,hz,1,one_pos,(one_smul ℝ (z : E)).symm⟩
  have hdiff : DifferentiableAt ℝ (R g.val) (z : E) :=
    (g.property.1.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (hnz z))
  exact hl.not_ge ((bound_on_cone hdiff hd hz' hcone).trans (hbound z))

end OMA.R_mo_444173_R1
