import OMAStatements.S_arxiv_2611_34528
import Mathlib

/-!
First reduction for arxiv-2611.34528 (Chun-Yin Hui, Zhengyu Zhou, arXiv:2611.34528, a PREPRINT:
the Geyer--Jarden conjecture for non-CM abelian varieties with connected monodromy in positive
characteristic).  Write `G = Galois K` and, for a prime `l`,
`E_l = {s : G | exists x : Points A, x != 1, x^l = 1, galoisAction s x = x}`, so that
`l ∈ torsionPrimes A σ ↔ l.Prime ∧ σ ∈ E_l`.

* H1 (from Proposition 2.1 (A)-(D) and section 5.2 of the preprint): for all data of the theorem
  there are a subgroup `N` of `G`, a real `c > 0` and a set `S` of primes with `∑_{l ∈ S} 1/l = ∞`
  such that (a) every finite family `(n_l)_{l ∈ F}` of elements of `N` is matched on all
  `l`-torsion (`l ∈ F`) by one single `n ∈ N`; (b) for every `l ∈ S` there is a finite set `T_l`
  of elements of `N`, acting pairwise differently on the `l`-torsion and covering the action of
  `N` on it, such that for EVERY `s ∈ G` at least a fraction `c/l` of the `t ∈ T_l` satisfy
  `s * t ∈ E_l`.  (The preprint has `S` of positive natural density, which implies the
  non-summability used here; nothing else of `S` is used.)
* H2 (routine): every `E_l` is measurable for the Borel σ-algebra of the Krull topology.

Why they give the target: fix `N0` and a finite `F ⊆ S`.  By (a) every tuple `(t_l) ∈ ∏ T_l` is
realised by one `n(t) ∈ N`, so `n(t) * s ∈ E_l ↔ t_l * s ∈ E_l` for all `s`; and the order of a
product does not matter for `E_l` (`t * s ∈ E_l ↔ s * t ∈ E_l`).  Left invariance of Haar measure
gives, averaging over the tuples,
`measure(⋂_{l ∈ F} E_l^c) ≤ ∫_s ∏_{l ∈ F} (1 - #{t ∈ T_l | t*s ∈ E_l}/|T_l|) ≤ ∏ (1 - c/l) ≤
exp(-c ∑_{l ∈ F} 1/l)`; with H2 each `E_l` is measurable.  As the sum over `S` diverges, the union
`U_N0 = ⋃_{l ∈ S, l > N0} E_l` has measure 1, and the countable intersection over `N0` gives
infinitely many `l` with `σ ∈ E_l`, almost surely.  Everything here is the preprint's input
(Proposition 2.1 and section 5.2), not a new result.
-/

namespace OMA.R_arxiv_2611_34528_R2

open AlgebraicGeometry CategoryTheory MonoidalCategory MeasureTheory
open scoped BigOperators MeasureTheory CategoryTheory.MonObj
open OMA.S_arxiv_2611_34528

/-- H1: for all data of the theorem there are a subgroup `N` of `Galois K`, `c > 0` and a set `S`
of primes, with `∑_{l ∈ S} 1/l = ∞`, such that every finite family of elements of `N` is matched
on the `l`-torsion by one element of `N`, and for every `l ∈ S` there is a finite set `T` of
elements of `N` acting pairwise differently on the `l`-torsion and covering the action of `N` on
it, such that for every `s` at least a `c/l` fraction of the `t ∈ T` have `s * t ∈ E_l`. -/
def H1 : Prop := by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K]
    (hfg : ∃ S : Finset K, IntermediateField.adjoin (ZMod p) (S : Set K) = ⊤)
    (A : KGroup K) (g : ℕ) (hg : 0 < g)
    (hdim : topologicalKrullDim A.X.left = (g : WithBot ℕ∞))
    (hs : Smooth A.X.hom) (hproper : IsProper A.X.hom) (hgeo : GeometricallyConnected A.X.hom)
    (he : HasTrivialEndomorphisms A) (hm : HasConnectedMonodromy A g p),
    ∃ (N : Subgroup (Galois K)) (c : ℝ), 0 < c ∧ ∃ S : Set ℕ, (∀ l ∈ S, l.Prime) ∧
      ¬ Summable (fun l : S => (1 : ℝ) / ((l : ℕ) : ℝ)) ∧
      (∀ (F : Finset ℕ), (∀ l ∈ F, l ∈ S) → ∀ ν : (l : ↥F) → N,
        ∃ n : N, ∀ l : ↥F, ∀ x : Points A, x ^ (l : ℕ) = 1 →
          galoisAction (n : Galois K) x = galoisAction (ν l : Galois K) x) ∧
      (∀ l ∈ S, ∃ T : Finset (Galois K), (∀ t ∈ T, t ∈ N) ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ∃ x : Points A, x ^ l = 1 ∧
          galoisAction t₁ x ≠ galoisAction t₂ x) ∧
        (∀ n ∈ N, ∃ t ∈ T, ∀ x : Points A, x ^ l = 1 →
          galoisAction n x = galoisAction t x) ∧
        ∀ s : Galois K, c * (T.card : ℝ) ≤ (l : ℝ) *
          ((T.filter (fun t => ∃ x : Points A, x ≠ 1 ∧ x ^ l = 1 ∧
            galoisAction (s * t) x = x)).card : ℝ))

/-- H2 (routine): every `l`-torsion fixed-point set `E_l` is Borel-measurable for the Krull
σ-algebra of `Galois K`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K]
    (hfg : ∃ S : Finset K, IntermediateField.adjoin (ZMod p) (S : Set K) = ⊤)
    (A : KGroup K) (g : ℕ) (hg : 0 < g)
    (hdim : topologicalKrullDim A.X.left = (g : WithBot ℕ∞))
    (hs : Smooth A.X.hom) (hproper : IsProper A.X.hom) (hgeo : GeometricallyConnected A.X.hom)
    (he : HasTrivialEndomorphisms A) (hm : HasConnectedMonodromy A g p)
    (l : ℕ), l.Prime →
    MeasurableSet[borel (Galois K)]
      {σ : Galois K | ∃ x : Points A, x ≠ 1 ∧ x ^ l = 1 ∧ galoisAction σ x = x}

/-! ### Facts about the Galois action on the torsion points -/

lemma galoisAction_one {K : Type} [Field K] {A : KGroup K} (σ : Galois K) :
    galoisAction σ (1 : Points A) = 1 := by
  simp only [galoisAction]
  exact MonObj.comp_one _

lemma galoisAction_pow {K : Type} [Field K] {A : KGroup K} (σ : Galois K) (x : Points A) (n : ℕ) :
    galoisAction σ (x ^ n) = (galoisAction σ x) ^ n := by
  simp only [galoisAction]
  exact MonObj.comp_pow x n _

lemma galoisAction_mul {K : Type} [Field K] {A : KGroup K} (s t : Galois K) (x : Points A) :
    galoisAction (s * t) x = galoisAction s (galoisAction t x) := by
  simp only [galoisAction]
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change Spec.map (CommRingCat.ofHom (s * t).toRingHom)
      = Spec.map (CommRingCat.ofHom s.toRingHom) ≫ Spec.map (CommRingCat.ofHom t.toRingHom)
  rw [← Spec.map_comp]
  congr 1

lemma galoisAction_one_apply {K : Type} [Field K] {A : KGroup K} (x : Points A) :
    galoisAction (1 : Galois K) x = x := by
  simp only [galoisAction]
  have h : ∀ (w : Spec.map (CommRingCat.ofHom ((1 : Galois K)).toRingHom) ≫
      (geometricPoint K).hom = (geometricPoint K).hom),
      (Over.homMk (Spec.map (CommRingCat.ofHom ((1 : Galois K)).toRingHom)) w :
        geometricPoint K ⟶ geometricPoint K) = 𝟙 (geometricPoint K) := by
    intro w
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom ((1 : Galois K)).toRingHom) = 𝟙 _
    rw [show ((1 : Galois K)).toRingHom = RingHom.id _ from by ext a; rfl]
    simp
  rw [h _]
  exact Category.id_comp x

lemma mem_E_swap {K : Type} [Field K] {A : KGroup K} (l : ℕ) (s t : Galois K) :
    (t * s) ∈ {σ : Galois K | ∃ x : Points A, x ≠ 1 ∧ x ^ l = 1 ∧ galoisAction σ x = x}
      ↔ (s * t) ∈ {σ : Galois K | ∃ x : Points A, x ≠ 1 ∧ x ^ l = 1 ∧
          galoisAction σ x = x} := by
  have hinv1 : ∀ (g : Galois K) (y : Points A), galoisAction g (galoisAction g⁻¹ y) = y := by
    intro g y
    rw [← galoisAction_mul, mul_inv_cancel]
    exact galoisAction_one_apply y
  have hinv2 : ∀ (g : Galois K) (y : Points A), galoisAction g⁻¹ (galoisAction g y) = y := by
    intro g y
    rw [← galoisAction_mul, inv_mul_cancel]
    exact galoisAction_one_apply y
  have hpow : ∀ (g : Galois K) (y : Points A), y ^ l = 1 → (galoisAction g y) ^ l = 1 := by
    intro g y hy
    rw [← galoisAction_pow, hy, galoisAction_one]
  constructor
  · rintro ⟨x, hx1, hxl, hfix⟩
    have hfix' : galoisAction t (galoisAction s x) = x := by
      rw [← galoisAction_mul]; exact hfix
    refine ⟨galoisAction s x, ?_, hpow s x hxl, ?_⟩
    · intro h
      have h2 := hinv2 s x
      rw [h, galoisAction_one] at h2
      exact hx1 h2.symm
    · rw [galoisAction_mul, hfix']
  · rintro ⟨x, hx1, hxl, hfix⟩
    have hfix' : galoisAction s (galoisAction t x) = x := by
      rw [← galoisAction_mul]; exact hfix
    refine ⟨galoisAction t x, ?_, hpow t x hxl, ?_⟩
    · intro h
      have h2 := hinv2 t x
      rw [h, galoisAction_one] at h2
      exact hx1 h2.symm
    · rw [galoisAction_mul, hfix']

/-! ### Measure theory -/

/-- From a divergent series of non-negative reals, arbitrarily large finite sums in every tail. -/
lemma exists_finset_sum {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l)
    (hdiv : ¬ Summable (fun l : {l // P l} => f (l : ℕ))) (N : ℕ) (B : ℝ) :
    ∃ F : Finset ℕ, (∀ l ∈ F, P l ∧ N < l) ∧ B ≤ ∑ l ∈ F, f l := by
  classical
  by_contra hcon
  have hcon' : ∀ F : Finset ℕ, (∀ l ∈ F, P l ∧ N < l) → ∑ l ∈ F, f l < B := by
    intro F hF
    exact not_le.mp (fun hB => hcon ⟨F, hF, hB⟩)
  set C : ℝ := ∑ l ∈ (Finset.range (N + 1)).filter P, f l with hC
  apply hdiv
  refine summable_of_sum_le (c := B + C) (f := fun l : {l // P l} => f (l : ℕ))
    (fun l => hf (l : ℕ)) ?_
  intro s
  have himg : ∑ l ∈ s.image Subtype.val, f l = ∑ l ∈ s, f (l : ℕ) := by
    rw [Finset.sum_image]
    intro a _ b _ hab; exact Subtype.ext hab
  have hP : ∀ l ∈ s.image Subtype.val, P l := by
    intro l hl
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
    exact a.2
  have hsplit := Finset.sum_filter_add_sum_filter_not (s.image Subtype.val) (fun l => N < l) f
  have htail : ∑ l ∈ (s.image Subtype.val).filter (fun l => N < l), f l < B := by
    refine hcon' _ ?_
    intro l hl
    rw [Finset.mem_filter] at hl
    exact ⟨hP l hl.1, hl.2⟩
  have hhead : ∑ l ∈ (s.image Subtype.val).filter (fun l => ¬ N < l), f l ≤ C := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)
    intro l hl
    rw [Finset.mem_filter] at hl
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hP l hl.1⟩
  linarith

open scoped Classical in
/-- Averaging step.  Let `E l` be events (`P l`), let `T l` be non-empty finite sets of group
elements with `c * |T l| ≤ l * #{t ∈ T l | t * s ∈ E l}` for every `s`, and suppose that every
tuple in `∏ T l` is matched, for membership in all `E l` after left translation, by one group
element.  Then `measure (⋂_{l ∈ F} E lᶜ) ≤ exp (- c * ∑_{l ∈ F} 1/l)` for every finite `F`, and
if `∑_{l : P} 1/l` diverges then almost every `σ` lies in infinitely many `E l`. -/
lemma key_avg {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] (m : Measure G) [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
    {P : ℕ → Prop} [DecidablePred P] {E : ℕ → Set G} (hmeas : ∀ l, P l → MeasurableSet (E l))
    {c : ℝ} (hc : 0 < c) {T : ℕ → Finset G}
    (hPpos : ∀ l, P l → 0 < (l : ℝ))
    (hTne : ∀ l, P l → (T l).Nonempty)
    (hTcount : ∀ l, P l → ∀ s : G,
      c * ((T l).card : ℝ) ≤ (l : ℝ) * (((T l).filter (fun t => t * s ∈ E l)).card : ℝ))
    (hlift : ∀ (F : Finset ℕ), (∀ l ∈ F, P l) → ∀ (ν : ↥F → G),
      (∀ l : ↥F, ν l ∈ T (l : ℕ)) →
      ∃ n : G, ∀ (l : ↥F) (s : G), n * s ∈ E (l : ℕ) ↔ ν l * s ∈ E (l : ℕ))
    (hdiv : ¬ Summable (fun l : {l // P l} => (1 : ℝ) / ((l : ℕ) : ℝ))) :
    ∀ᵐ σ ∂m, {l | P l ∧ σ ∈ E l}.Infinite := by
  classical
  have hmulmeas : ∀ g : G, Measurable (fun s : G => g * s) := fun g =>
    (continuous_mul_left g).measurable
  have huniv : m.real (Set.univ : Set G) = 1 := by
    rw [Measure.real, measure_univ]; simp
  -- Step 1: bound for a finite set of primes
  have bound : ∀ F : Finset ℕ, (∀ l ∈ F, P l) →
      m.real (⋂ l ∈ F, (E l)ᶜ) ≤ Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ))) := by
    intro F hF
    have hAmeas : MeasurableSet (⋂ l ∈ F, (E l)ᶜ) :=
      Finset.measurableSet_biInter F (fun l hl => (hmeas l (hF l hl)).compl)
    have hcardpos : ∀ l : ↥F, (0 : ℝ) < ((T (l : ℕ)).card : ℝ) := by
      intro l
      have hpos : 0 < (T (l : ℕ)).card := Finset.card_pos.mpr (hTne l (hF l l.2))
      exact_mod_cast hpos
    set M : ℝ := ∏ l : ↥F, ((T (l : ℕ)).card : ℝ) with hMdef
    have hMpos : 0 < M := Finset.prod_pos (fun l _ => hcardpos l)
    set U : Finset (↥F → G) := Fintype.piFinset (fun l : ↥F => T (l : ℕ)) with hUdef
    have hUcard : ((U.card : ℕ) : ℝ) = M := by
      rw [hUdef, Fintype.card_piFinset, Nat.cast_prod, hMdef]
    have hexlift : ∀ ν : ↥F → G, ∃ n : G, ν ∈ U →
        ∀ (l : ↥F) (s : G), n * s ∈ E (l : ℕ) ↔ ν l * s ∈ E (l : ℕ) := by
      intro ν
      by_cases hν : ν ∈ U
      · obtain ⟨n, hn⟩ := hlift F hF ν (fun l => Fintype.mem_piFinset.mp hν l)
        exact ⟨n, fun _ => hn⟩
      · exact ⟨1, fun h => absurd h hν⟩
    choose n hn using hexlift
    have hB : ∀ ν ∈ U, m.real {s : G | ∀ l : ↥F, n ν * s ∉ E (l : ℕ)}
        = m.real (⋂ l ∈ F, (E l)ᶜ) := by
      intro ν hν
      have hset : {s : G | ∀ l : ↥F, n ν * s ∉ E (l : ℕ)}
          = (fun s : G => n ν * s) ⁻¹' (⋂ l ∈ F, (E l)ᶜ) := by
        ext s
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff]
        exact ⟨fun h l hl => h ⟨l, hl⟩, fun h l => h l.1 l.2⟩
      rw [hset]
      have hmap : Measure.map (fun s : G => n ν * s) m = m :=
        MeasureTheory.map_mul_left_eq_self m (n ν)
      calc m.real ((fun s : G => n ν * s) ⁻¹' (⋂ l ∈ F, (E l)ᶜ))
          = (Measure.map (fun s : G => n ν * s) m).real (⋂ l ∈ F, (E l)ᶜ) := by
            rw [map_measureReal_apply_of_aemeasurable (hmulmeas _).aemeasurable hAmeas]
        _ = m.real (⋂ l ∈ F, (E l)ᶜ) := by rw [hmap]
    have hBmeas : ∀ ν : ↥F → G, MeasurableSet {s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)} := by
      intro ν
      have hset : {s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)}
          = ⋂ i ∈ F.attach, (fun s : G => ν i * s) ⁻¹' (E (i : ℕ))ᶜ := by
        ext s
        simp [Set.mem_iInter, Set.mem_preimage]
      rw [hset]
      exact Finset.measurableSet_biInter F.attach (fun i _ =>
        ((hmeas (i : ℕ) (hF i i.2)).compl).preimage (hmulmeas (ν i)))
    have hind : ∀ ν : ↥F → G, ∀ s : G,
        (∏ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s))
          = ({s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)}).indicator (fun _ : G => (1 : ℝ)) s := by
      intro ν s
      by_cases hs : s ∈ {s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)}
      · have h1 : ∀ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s) = 1 :=
          fun l => Set.indicator_of_mem (hs l) _
        rw [Finset.prod_congr rfl (fun l _ => h1 l), Finset.prod_const_one]
        exact (Set.indicator_of_mem hs (fun _ : G => (1 : ℝ))).symm
      · simp only [Set.mem_setOf_eq, not_forall, not_not] at hs
        obtain ⟨l, hl⟩ := hs
        have h0 : ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s) = 0 :=
          Set.indicator_of_notMem (show ν l * s ∉ (E (l : ℕ))ᶜ from fun h => h hl) _
        rw [Finset.prod_eq_zero (Finset.mem_univ l) h0]
        exact (Set.indicator_of_notMem (show s ∉ {s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)} from
          fun h => (h l) hl) _).symm
    have hA : ∀ ν ∈ U, m.real {s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)}
        = m.real (⋂ l ∈ F, (E l)ᶜ) := by
      intro ν hν
      have hseteq : {s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)}
          = {s : G | ∀ l : ↥F, n ν * s ∉ E (l : ℕ)} := by
        ext s
        simp only [Set.mem_setOf_eq]
        constructor
        · intro h l hc
          exact h l ((hn ν hν l s).mp hc)
        · intro h l hc
          exact h l ((hn ν hν l s).mpr hc)
      rw [hseteq]
      exact hB ν hν
    have hIntF : ∀ ν ∈ U, Integrable
        (fun s : G => ∏ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s)) m := by
      intro ν hν
      have hfun : (fun s : G => ∏ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s))
          = ({s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)}).indicator (fun _ : G => (1 : ℝ)) := by
        funext s
        exact hind ν s
      rw [hfun]
      exact (integrable_const (1 : ℝ)).indicator (hBmeas ν)
    have hsum_int : M * m.real (⋂ l ∈ F, (E l)ᶜ)
        = ∫ s, (∑ ν ∈ U, ∏ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s)) ∂m := by
      rw [integral_finsetSum U (fun ν hν => hIntF ν hν)]
      have h1 : ∀ ν ∈ U, (∫ s : G, ∏ l : ↥F,
            ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s) ∂m)
          = m.real (⋂ l ∈ F, (E l)ᶜ) := by
        intro ν hν
        have h2 : (fun s : G => ∏ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s))
            = ({s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)}).indicator (fun _ : G => (1 : ℝ)) := by
          funext s
          exact hind ν s
        rw [h2]
        have h4 : (∫ x : G, ({s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)}).indicator
            (fun _ : G => (1 : ℝ)) x ∂m)
            = m.real {s : G | ∀ l : ↥F, ν l * s ∉ E (l : ℕ)} :=
          integral_indicator_one (hBmeas ν)
        rw [← hA ν hν]
        exact h4
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hUcard]
    have hpt : ∀ s : G, (∑ ν ∈ U, ∏ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s))
        = ∏ l : ↥F, ∑ t ∈ T (l : ℕ), ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (t * s) := by
      intro s
      rw [show (∏ l : ↥F, ∑ t ∈ T (l : ℕ), ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (t * s))
          = ∑ x ∈ Fintype.piFinset (fun l : ↥F => T (l : ℕ)),
              ∏ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (x l * s) from
            Finset.prod_univ_sum (fun l : ↥F => T (l : ℕ))
              (fun l t => ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (t * s))]
    have hfac : ∀ (l : ↥F) (s : G),
        ∑ t ∈ T (l : ℕ), ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (t * s)
          = ((T (l : ℕ)).card : ℝ)
            - (((T (l : ℕ)).filter (fun t => t * s ∈ E (l : ℕ))).card : ℝ) := by
      intro l s
      have h1 : ∀ t ∈ T (l : ℕ), ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (t * s)
          = 1 - (E (l : ℕ)).indicator (fun _ : G => (1 : ℝ)) (t * s) := by
        intro t _
        by_cases hc : t * s ∈ E (l : ℕ)
        · have hc' : t * s ∉ (E (l : ℕ))ᶜ := fun h => h hc
          rw [Set.indicator_of_notMem hc', Set.indicator_of_mem hc]
          norm_num
        · have hc' : t * s ∈ (E (l : ℕ))ᶜ := hc
          rw [Set.indicator_of_mem hc', Set.indicator_of_notMem hc]
          norm_num
      have h2 : ∑ t ∈ T (l : ℕ), (E (l : ℕ)).indicator (fun _ : G => (1 : ℝ)) (t * s)
          = (((T (l : ℕ)).filter (fun t => t * s ∈ E (l : ℕ))).card : ℝ) := by
        have h3 : ∀ t ∈ T (l : ℕ), (E (l : ℕ)).indicator (fun _ : G => (1 : ℝ)) (t * s)
            = if t * s ∈ E (l : ℕ) then (1 : ℝ) else 0 := by
          intro t _
          by_cases hc : t * s ∈ E (l : ℕ)
          · simp [Set.indicator_of_mem hc, hc]
          · simp [Set.indicator_of_notMem hc, hc]
        rw [Finset.sum_congr rfl h3, Finset.sum_boole]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, h2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hstep : ∀ (l : ↥F) (s : G),
        ((T (l : ℕ)).card : ℝ) - (((T (l : ℕ)).filter (fun t => t * s ∈ E (l : ℕ))).card : ℝ)
          ≤ ((T (l : ℕ)).card : ℝ) * Real.exp (-(c / ((l : ℕ) : ℝ))) := by
      intro l s
      have hlP : P (l : ℕ) := hF l l.2
      have hlpos : (0 : ℝ) < ((l : ℕ) : ℝ) := hPpos (l : ℕ) hlP
      have hle := hTcount (l : ℕ) hlP s
      set κ : ℝ := (((T (l : ℕ)).filter (fun t => t * s ∈ E (l : ℕ))).card : ℝ) with hκ
      set mm : ℝ := ((T (l : ℕ)).card : ℝ) with hm
      have hmpos : 0 < mm := hcardpos l
      have hcl : c * mm / ((l : ℕ) : ℝ) ≤ κ := by
        rw [div_le_iff₀ hlpos]
        nlinarith [hle, hm, hκ]
      have hexp : (1 : ℝ) - c / ((l : ℕ) : ℝ) ≤ Real.exp (-(c / ((l : ℕ) : ℝ))) := by
        have h := Real.add_one_le_exp (-(c / ((l : ℕ) : ℝ)))
        linarith [h]
      calc mm - κ ≤ mm - c * mm / ((l : ℕ) : ℝ) := by linarith [hcl]
        _ = mm * (1 - c / ((l : ℕ) : ℝ)) := by field_simp; try ring
        _ ≤ mm * Real.exp (-(c / ((l : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (le_of_lt hmpos)
    have hbound2 : ∀ s : G,
        (∑ ν ∈ U, ∏ l : ↥F, ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s))
          ≤ M * Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ))) := by
      intro s
      rw [hpt s]
      calc ∏ l : ↥F, ∑ t ∈ T (l : ℕ), ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (t * s)
          = ∏ l : ↥F, (((T (l : ℕ)).card : ℝ)
              - (((T (l : ℕ)).filter (fun t => t * s ∈ E (l : ℕ))).card : ℝ)) :=
              Finset.prod_congr rfl (fun l _ => hfac l s)
        _ ≤ ∏ l : ↥F, (((T (l : ℕ)).card : ℝ) * Real.exp (-(c / ((l : ℕ) : ℝ)))) :=
              Finset.prod_le_prod (fun l _ => sub_nonneg.mpr (by
                have hcl := Finset.card_filter_le (T (l : ℕ)) (fun t => t * s ∈ E (l : ℕ))
                exact_mod_cast hcl)) (fun l _ => hstep l s)
        _ = (∏ l : ↥F, ((T (l : ℕ)).card : ℝ))
              * (∏ l : ↥F, Real.exp (-(c / ((l : ℕ) : ℝ)))) := Finset.prod_mul_distrib
        _ = M * Real.exp (∑ l : ↥F, -(c / ((l : ℕ) : ℝ))) := by
              rw [hMdef, ← Real.exp_sum]
        _ = M * Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ))) := by
              have hsum_eq : (∑ l : ↥F, -(c / ((l : ℕ) : ℝ)))
                  = -(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ)) := by
                have hcongr : ∀ l : ↥F,
                    -(c / ((l : ℕ) : ℝ)) = -(c * ((1 : ℝ) / ((l : ℕ) : ℝ))) :=
                  fun l => by ring
                have hcoesort : (∑ l : ↥F, (1 : ℝ) / ((l : ℕ) : ℝ))
                    = ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ) :=
                  Finset.sum_coe_sort F (fun l : ℕ => (1 : ℝ) / ((l : ℕ) : ℝ))
                rw [Finset.sum_congr rfl (fun l _ => hcongr l), Finset.sum_neg_distrib,
                  ← Finset.mul_sum, hcoesort]
              rw [hsum_eq]
    have hInt1 : Integrable (fun s : G => ∑ ν ∈ U, ∏ l : ↥F,
        ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s)) m :=
      integrable_finsetSum U (fun ν hν => hIntF ν hν)
    have hInt2 : Integrable (fun _ : G => M * Real.exp
        (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ)))) m := integrable_const _
    have hchain : M * m.real (⋂ l ∈ F, (E l)ᶜ)
        ≤ M * Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ))) := by
      rw [hsum_int]
      calc ∫ s, (∑ ν ∈ U, ∏ l : ↥F,
            ((E (l : ℕ))ᶜ).indicator (fun _ : G => (1 : ℝ)) (ν l * s)) ∂m
          ≤ ∫ _ : G, (M * Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ)))) ∂m :=
            integral_mono hInt1 hInt2 hbound2
        _ = M * Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ))) * m.real (Set.univ : Set G) := by
            rw [integral_const, smul_eq_mul]; ring
        _ = M * Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ))) := by
            rw [huniv, mul_one]
    exact (mul_le_mul_iff_of_pos_left hMpos).mp hchain
  -- Step 2: the union of the events in a tail has measure one
  set Uset : ℕ → Set G := fun N => ⋃ l : ℕ, (if P l ∧ N < l then E l else ∅) with hUset
  have hUmeas : ∀ N, MeasurableSet (Uset N) := by
    intro N
    refine MeasurableSet.iUnion (fun l => ?_)
    by_cases h : P l ∧ N < l
    · simp only [hUset, if_pos h]; exact hmeas l h.1
    · simp only [hUset, if_neg h]; exact MeasurableSet.empty
  have hUmem : ∀ N σ, σ ∈ Uset N ↔ ∃ l, P l ∧ N < l ∧ σ ∈ E l := by
    intro N σ
    simp only [hUset, Set.mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩
      by_cases h : P l ∧ N < l
      · rw [if_pos h] at hl; exact ⟨l, h.1, h.2, hl⟩
      · rw [if_neg h] at hl; exact hl.elim
    · rintro ⟨l, h1, h2, h3⟩
      exact ⟨l, by rw [if_pos (⟨h1, h2⟩ : P l ∧ N < l)]; exact h3⟩
  have hUge : ∀ N : ℕ, ∀ δ : ℝ, 0 < δ → 1 - δ ≤ m.real (Uset N) := by
    intro N δ hδ
    by_cases hδ1 : 1 ≤ δ
    · have hnn : 0 ≤ m.real (Uset N) := measureReal_nonneg
      linarith
    · push_neg at hδ1
      obtain ⟨F, hFsub, hFsum⟩ := exists_finset_sum (P := P)
        (f := fun l => (1 : ℝ) / ((l : ℕ) : ℝ)) (fun l => by positivity) hdiv N
        (Real.log (1 / δ) / c)
      have hAsub : (Uset N)ᶜ ⊆ ⋂ l ∈ F, (E l)ᶜ := by
        intro σ hσ
        rw [Set.mem_compl_iff, hUmem N σ] at hσ
        refine Set.mem_iInter₂.mpr (fun l hl => ?_)
        rw [Set.mem_compl_iff]
        intro hmem
        exact hσ ⟨l, (hFsub l hl).1, (hFsub l hl).2, hmem⟩
      have h1 : m.real (Uset N)ᶜ ≤ m.real (⋂ l ∈ F, (E l)ᶜ) := measureReal_mono hAsub
      have h2 : m.real (⋂ l ∈ F, (E l)ᶜ)
          ≤ Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ))) :=
        bound F (fun l hl => (hFsub l hl).1)
      have h3 : Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ))) ≤ δ := by
        have hle : Real.log (1 / δ) ≤ c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ) := by
          have hlog : c * (Real.log (1 / δ) / c) = Real.log (1 / δ) := by
            field_simp
          rw [← hlog]
          exact mul_le_mul_of_nonneg_left hFsum (le_of_lt hc)
        calc Real.exp (-(c * ∑ l ∈ F, (1 : ℝ) / ((l : ℕ) : ℝ)))
            ≤ Real.exp (-(Real.log (1 / δ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (1 / δ)))⁻¹ := Real.exp_neg _
          _ = δ := by
              rw [Real.exp_log (by positivity)]
              field_simp
      have hcompl : m.real (Uset N)ᶜ = m.real (Set.univ : Set G) - m.real (Uset N) :=
        measureReal_compl (hUmeas N)
      linarith
  have hUone : ∀ N, m.real (Uset N) = 1 := by
    intro N
    refine le_antisymm measureReal_le_one ?_
    by_contra hcon
    push_neg at hcon
    have hδ : 0 < (1 - m.real (Uset N)) / 2 := by linarith
    have h := hUge N ((1 - m.real (Uset N)) / 2) hδ
    linarith
  have hae : ∀ᵐ σ ∂m, σ ∈ ⋂ N, Uset N := by
    rw [ae_iff]
    have hnull : ∀ N, m (Uset N)ᶜ = 0 := by
      intro N
      have h0 : m.real (Uset N)ᶜ = 0 := by
        rw [measureReal_compl (hUmeas N), huniv, hUone N]; norm_num
      exact (measureReal_eq_zero_iff (measure_ne_top m _)).mp h0
    have hset : {σ : G | σ ∉ ⋂ N, Uset N} = ⋃ N, (Uset N)ᶜ := Set.compl_iInter _
    rw [hset]
    exact measure_iUnion_null hnull
  refine hae.mono (fun σ hσ => ?_)
  rw [Set.mem_iInter] at hσ
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨l, hPl, hNl, hσl⟩ := (hUmem (B + 1) σ).mp (hσ (B + 1))
  have hlB : l ≤ B := hB ⟨hPl, hσl⟩
  omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_34528.main := by
  intro h1 h2
  intro p hp K hK hchar halg hfg A g hg hdim hsmooth hproper hgeom hend hmon measure hhaar hprob
  classical
  letI : MeasurableSpace (Galois K) := borel (Galois K)
  haveI : BorelSpace (Galois K) := ⟨rfl⟩
  haveI : Measure.IsHaarMeasure measure := hhaar
  haveI : IsProbabilityMeasure measure := hprob
  obtain ⟨N, c, hcpos, S, hSprime, hSsum, ha, hb⟩ :=
    @h1 p hp K hK hchar halg hfg A g hg hdim hsmooth hproper hgeom hend hmon
  set E : ℕ → Set (Galois K) :=
    fun l => {σ : Galois K | ∃ x : Points A, x ≠ 1 ∧ x ^ l = 1 ∧ galoisAction σ x = x}
    with hE
  have hmeas : ∀ l : ℕ, l ∈ S → MeasurableSet (E l) := by
    intro l hl
    exact @h2 p hp K hK hchar halg hfg A g hg hdim hsmooth hproper hgeom hend hmon l
      (hSprime l hl)
  have hb' : ∀ l : ℕ, ∃ T : Finset (Galois K), l ∈ S →
      (∀ t ∈ T, t ∈ N) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ∃ x : Points A, x ^ l = 1 ∧
        galoisAction t₁ x ≠ galoisAction t₂ x) ∧
      (∀ n ∈ N, ∃ t ∈ T, ∀ x : Points A, x ^ l = 1 →
        galoisAction n x = galoisAction t x) ∧
      ∀ s : Galois K, c * (T.card : ℝ) ≤ (l : ℝ) *
        ((T.filter (fun t => s * t ∈ E l)).card : ℝ) := by
    intro l
    by_cases hl : l ∈ S
    · obtain ⟨T, hT⟩ := hb l hl
      refine ⟨T, fun _ => ⟨hT.1, hT.2.1, hT.2.2.1, ?_⟩⟩
      intro s
      exact hT.2.2.2 s
    · exact ⟨∅, fun h => absurd h hl⟩
  choose T hT using hb'
  have hPpos : ∀ l : ℕ, l ∈ S → 0 < (l : ℝ) := by
    intro l hl
    have hpr := hSprime l hl
    have h2l : 2 ≤ l := hpr.two_le
    exact_mod_cast (by omega : 0 < l)
  have hTne : ∀ l : ℕ, l ∈ S → (T l).Nonempty := by
    intro l hl
    obtain ⟨t, ht, -⟩ := (hT l hl).2.2.1 1 N.one_mem
    exact ⟨t, ht⟩
  have hswap : ∀ l : ℕ, ∀ s t : Galois K, t * s ∈ E l ↔ s * t ∈ E l := by
    intro l s t
    exact mem_E_swap l s t
  have hlift : ∀ (F : Finset ℕ), (∀ l ∈ F, l ∈ S) → ∀ (ν : ↥F → Galois K),
      (∀ l : ↥F, ν l ∈ T (l : ℕ)) →
      ∃ n : Galois K, ∀ (l : ↥F) (s : Galois K), n * s ∈ E (l : ℕ) ↔ ν l * s ∈ E (l : ℕ) := by
    intro F hF ν hν
    have hmemN : ∀ l : ↥F, ν l ∈ N := fun l => (hT (l : ℕ) (hF l l.2)).1 (ν l) (hν l)
    let ν' : (l : ↥F) → N := fun l => ⟨ν l, hmemN l⟩
    obtain ⟨n, hn⟩ := ha F hF ν'
    refine ⟨(n : Galois K), fun l s => ?_⟩
    have hgal : ∀ x : Points A, x ^ (l : ℕ) = 1 →
        galoisAction ((n : Galois K) * s) x = galoisAction (ν l * s) x := by
      intro x hx
      rw [galoisAction_mul, galoisAction_mul]
      have hlt : (galoisAction s x) ^ (l : ℕ) = 1 := by
        rw [← galoisAction_pow, hx, galoisAction_one]
      rw [show galoisAction (n : Galois K) (galoisAction s x)
          = galoisAction (ν' l : Galois K) (galoisAction s x) from hn l (galoisAction s x) hlt]
    constructor
    · rintro ⟨x, hx1, hxl, hfix⟩
      exact ⟨x, hx1, hxl, by rw [← hgal x hxl]; exact hfix⟩
    · rintro ⟨x, hx1, hxl, hfix⟩
      exact ⟨x, hx1, hxl, by rw [hgal x hxl]; exact hfix⟩
  have hTcount : ∀ l : ℕ, l ∈ S → ∀ s : Galois K,
      c * ((T l).card : ℝ) ≤ (l : ℝ) * (((T l).filter (fun t => t * s ∈ E l)).card : ℝ) := by
    intro l hl s
    have h1 := (hT l hl).2.2.2 s
    have hset : (T l).filter (fun t => t * s ∈ E l) = (T l).filter (fun t => s * t ∈ E l) := by
      refine Finset.filter_congr (fun t _ => ?_)
      exact hswap l s t
    rw [hset]
    exact h1
  have hkey := key_avg (m := measure) (P := fun l : ℕ => l ∈ S) (E := E) hmeas hcpos
    (T := T) hPpos hTne hTcount hlift hSsum
  refine hkey.mono (fun σ hσ => ?_)
  exact Set.Infinite.mono (fun l hl => ⟨hSprime l hl.1, hl.2⟩) hσ

end OMA.R_arxiv_2611_34528_R2
