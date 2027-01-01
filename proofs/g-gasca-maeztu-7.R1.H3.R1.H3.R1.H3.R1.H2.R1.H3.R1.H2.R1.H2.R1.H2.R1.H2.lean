import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Repeat.R1.H2 (`repeated_peak`, 34 modules)
-/

/-! Inlined W30RepeatResult cone (34 modules) proving repeated_peak -/

/- === inlined module: W17FamBase === -/

/-!
# Carrier usage estimates

Interpolation, growth and bounds for the number of users are adapted from the
public proof of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents,
Apache-2.0), including lemmas by @drdedge. Original statement by @thatoneguy006.
-/

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
theorem cover_eq {X : Finset Point} {x : Point} {L : Fin 7 → Equation}
    (cover : ∀ p ∈ X, (∃ i, through (L i) p) ↔ p ≠ x) :
    (univ.biUnion fun i => lineSet X (L i)) = X.erase x := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, lineSet, mem_filter, mem_erase]
  constructor
  · rintro ⟨i, hp, hi⟩
    exact ⟨(cover p hp).mp ⟨i, hi⟩, hp⟩
  · rintro ⟨hne, hp⟩
    obtain ⟨i, hi⟩ := (cover p hp).mpr hne
    exact ⟨i, hp, hi⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e : j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
    ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i : Fin n, form (L i)
  have degree : F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx : valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z : valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]
theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem interpolation_inj {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
theorem vanishing_zero {n : ℕ} {A : Finset Point} (h : IsGC n A) (f : Curve)
    (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
  let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d : ℕ) (A : Finset Point) (h : A.card < (d+2)*(d+1)/2) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
  by_contra hh
  have hinj : Function.Injective (samples A d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
      f.property, ?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
  exact h.not_ge m
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem off_curve {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (n-d+2)*(n-d+1)/2 ≤ (A.filter fun p => valAt p f ≠ 0).card := by
  by_contra! small
  obtain ⟨g, ng, dg, zeros⟩ := small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z : valAt p f = 0
  · rw [z, zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩), mul_zero]
theorem curve_capacity {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2 := by
  rw [← h.1, ← card_filter_add_card_filter_not (s := A) (fun p => valAt p f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _
theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
theorem union_capacity {n : ℕ} {A : Finset Point} (h : IsGC n A)
    {ι : Type} (s : Finset ι) (L : ι → Equation)
    (good : ∀ i ∈ s, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e : s.card ≤ n) :
    (s.biUnion fun i => lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2 ≤ (n+2)*(n+1)/2 := by
  let f := ∏ i ∈ s, form (L i)
  have nn : f ≠ 0 := prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree : f.totalDegree ≤ s.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  obtain ⟨ha, z⟩ := mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha, ?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)
theorem exclusive_nodes {A : Finset Point} (h : IsGC 7 A)
    {x : Point} (hx : x ∈ A) {L : Fin 7 → Equation}
    (good : ∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov : ∀ y ∈ A, (∃ i, through (L i) y) ↔ y ≠ x)
    (i : Fin 7) :
    2 ≤ ((lineSet A (L i)) \ ((univ.erase i).biUnion fun j => lineSet A (L j))).card := by
  let B := (univ.erase i).biUnion fun j => lineSet A (L j)
  have en : (univ.erase i).card = 6 := by simp
  have p := union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b : B.card ≤ 33 := by unfold B; omega
  have ss : B ⊆ A.erase x := by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q : (A.erase x) \ B ⊆ lineSet A (L i) \ B := by
    intro y hy
    obtain ⟨he, no⟩ := mem_sdiff.mp hy
    obtain ⟨ne, ha⟩ := mem_erase.mp he
    obtain ⟨j,z⟩ := (cov y ha).mpr ne
    have ji : j = i := by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨a, mem_univ _⟩, mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩, no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss, card_erase_of_mem hx, h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x
theorem cover_as_sets {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A)
    {L : Fin 7 → Equation} (good : ∀ i, proper (L i))
    (cov : ∀ p ∈ A, (∃ i, through (L i) p) ↔ p ≠ x) :
    IsCover A x (univ.image (fun i => lineSet A (L i))) := by
  have inj : Function.Injective (fun i => lineSet A (L i)) := by
    intro i j eq
    change lineSet A (L i) = lineSet A (L j) at eq
    by_contra diff
    have cap := exclusive_nodes h hx good cov i
    have sub : lineSet A (L i) ⊆ ((univ.erase i).biUnion fun k => lineSet A (L k)) := by
      exact fun a ha => mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩, eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp, ?_, ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov
theorem obtain_cover {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A) :
    ∃ S, IsCover A x S := by
  obtain ⟨L,good,cov⟩ := h.2 x hx
  exact ⟨_,cover_as_sets (L := L) h hx good cov⟩
def users (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :=
  A.filter fun y => l ∈ S y
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def restrictLine (m b : ℝ) : Curve →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
def V (m b : ℝ) (R : Finset Point) (d : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  (I R d).map ((restrictLine m b).toLinearMap.comp (DSpace d).subtype)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
theorem mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ} :
    p ∈ V m b R d ↔ ∃ f : Curve, f.totalDegree ≤ d ∧
      (∀ x ∈ R, valAt x f = 0) ∧ restrictLine m b f = p := by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property,mem_I.mp hf,e⟩
  · rintro ⟨f,hf,z,e⟩
    exact ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩,mem_I.mpr z,e⟩
instance V_finite (m b : ℝ) (R : Finset Point) (d : ℕ) :
    Module.Finite ℝ (V m b R d) := by
  unfold V
  infer_instance
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def residualProduct (S : Point → Finset (Finset Point)) (l : Finset Point)
    (u : Finset Point → Equation) (y : Point) : Curve :=
  ∏ t ∈ (S y).erase l, form (u t)
theorem residual_separator {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point}
    {u : Finset Point → Equation} (line : ∀ t, IsLine A t → t = lineSet A (u t))
    {y : Point} (hy : y ∈ users A S l) :
    (residualProduct S l u y).totalDegree ≤ 6 ∧ valAt y (residualProduct S l u y) ≠ 0 ∧
      ∀ x ∈ A, x ∉ l → x ≠ y → valAt x (residualProduct S l u y) = 0 := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  have hh := cov y ha
  unfold residualProduct
  refine ⟨?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := (S y).erase l) (fun t _ => form_degree (u t))
    simpa [card_erase_of_mem hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k := (mem_erase.mp ht).2
    have a : y ∈ t := by
      rw [line t (hh.2.1 t k)]
      exact mem_filter.mpr ⟨ha,(form_through _ _).mp he⟩
    have b : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a : x ∈ (S y).biUnion id := by rw [hh.2.2]; exact mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp a
    change x ∈ t at hxt
    have neq : t ≠ l := fun e => hn (e ▸ hxt)
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨neq,ht⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mem_filter.mp hxt).2
theorem user_product {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (m b : ℝ)
    {u : Finset Point → Equation} (line : ∀ t, IsLine A t → t = lineSet A (u t))
    {y : Point} (hy : y ∈ users A S l) :
    (∏ t ∈ (S y).erase l, restrictLine m b (form (u t))) ∈ V m b (A \ (l ∪ users A S l)) 6 := by
  obtain ⟨hf,_,z⟩ := residual_separator cov line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
    exact z x xa (fun a => xn (mem_union_left _ a))
      (fun e => xn (mem_union_right _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem common_factor_count {A : Finset Point}
    {x y : Point} (hx : x ∈ A) (ne : x ≠ y) {S T : Finset (Finset Point)}
    (hs : IsCover A x S) (ht : IsCover A y T) : (S ∩ T).card ≤ 6 := by
  have sub : S ∩ T ⊆ S := inter_subset_left
  have sub' : S ∩ T ⊆ T := inter_subset_right
  by_contra! gt
  have es := eq_of_subset_of_card_le sub (by rw [hs.1]; omega)
  have et := eq_of_subset_of_card_le sub' (by rw [ht.1]; omega)
  have eq : A.erase x = A.erase y := by
    rw [← hs.2.2, ← ht.2.2, es.symm.trans et]
  have m : x ∈ A.erase y := mem_erase.mpr ⟨ne,hx⟩
  rw [← eq] at m
  exact notMem_erase _ _ m
open Polynomial
theorem linear_coprime_of_sep {P Q : ℝ[X]} (deg : P.natDegree = 1)
    (sep : ∀ r : ℝ, P.eval r = 0 → Q.eval r ≠ 0) : IsCoprime P Q := by
  have nz : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have d : P.degree = 1 := by rw [degree_eq_natDegree nz, deg]; rfl
  apply ((Polynomial.irreducible_of_degree_eq_one d).isCoprime_or_dvd Q).resolve_right
  obtain ⟨r,hr⟩ := Polynomial.exists_root_of_degree_eq_one d
  rintro ⟨F,rfl⟩
  have e : P.eval r = 0 := hr
  apply sep r e
  rw [eval_mul,e,zero_mul]
theorem common_dvd_prod_inter {α : Type*} [DecidableEq α]
    {B C : Finset α} {f : α → ℝ[X]}
    (co : ∀ u ∈ B, ∀ v ∈ C, u ≠ v → IsCoprime (f u) (f v))
    {g : ℝ[X]} (hB : g ∣ ∏ u ∈ B, f u) (hC : g ∣ ∏ u ∈ C, f u) :
    g ∣ ∏ u ∈ B ∩ C, f u := by
  have cop : IsCoprime (∏ u ∈ B, f u) (∏ v ∈ C \ (B ∩ C), f v) := by
    apply IsCoprime.prod_left
    intro u hu
    apply IsCoprime.prod_right
    intro v hv
    obtain ⟨hvc, hn⟩ := mem_sdiff.mp hv
    exact co u hu v hvc fun e => hn (mem_inter.mpr ⟨e ▸ hu,hvc⟩)
  apply (cop.of_isCoprime_of_dvd_left hB).dvd_of_dvd_mul_left
  rw [prod_sdiff (show B ∩ C ⊆ C from inter_subset_right)]
  exact hC
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical
theorem transverse_forms {A : Finset Point} (T : Finset (Finset Point))
    (u : Finset Point → Equation) (good : ∀ t ∈ T, proper (u t))
    (trace : ∀ t ∈ T, t = lineSet A (u t)) :
    ∃ m b : ℝ, (∀ p ∈ A, p.2 ≠ m*p.1+b) ∧
      (∀ t ∈ T, (restrictLine m b (form (u t))).natDegree = 1) ∧
      (∀ t ∈ T, ∀ w ∈ T, t ≠ w → ∀ r : ℝ,
        (restrictLine m b (form (u t))).eval r = 0 →
        (restrictLine m b (form (u w))).eval r ≠ 0) := by
  let slopes := T.image fun t => -(u t).1 / (u t).2.1
  obtain ⟨m,hm⟩ := slopes.exists_notMem
  have nz (t) (ht : t ∈ T) : (u t).1 + (u t).2.1*m ≠ 0 := by
    intro e
    by_cases c : (u t).2.1 = 0
    · exact (good t ht).elim (fun h => h (by simpa [c] using e)) (fun h => h c)
    apply hm
    exact mem_image.mpr ⟨t,ht,(div_eq_iff c).mpr (by linarith)⟩
  let bad (i : ↥(T ×ˢ T)) : Set ℝ :=
    {b | i.val.1 ≠ i.val.2 ∧ ∃ r : ℝ, through (u i.val.1) (r,m*r+b) ∧
      through (u i.val.2) (r,m*r+b)}
  have fin (i : ↥(T ×ˢ T)) : (bad i).Finite := by
    apply Set.Subsingleton.finite
    rintro b ⟨ne,r,hr,hr'⟩ c ⟨_,s,hs,hs'⟩
    have ht := (mem_product.mp i.property).1
    have hw := (mem_product.mp i.property).2
    by_contra bc
    have diff : (r,m*r+b) ≠ (s,m*s+c) := by
      simp only [Ne, Prod.mk.injEq]
      rintro ⟨rfl,e⟩
      exact bc (add_left_cancel e)
    apply ne
    refine (trace _ ht).trans (Eq.trans ?_ (trace _ hw).symm)
    unfold lineSet
    apply filter_congr
    intro z _
    exact ⟨through_of_shared (good _ ht) diff hr hs hr' hs',
      through_of_shared (good _ hw) diff hr' hs' hr hs⟩
  let pts := A.image fun p => p.2 - m*p.1
  obtain ⟨b,hb⟩ := (pts.finite_toSet.union (Set.finite_iUnion fin)).exists_notMem
  have val (t) : restrictLine m b (form (u t)) =
      C ((u t).1+(u t).2.1*m) * X + C ((u t).2.1*b+(u t).2.2) := by
    simp [restrictLine,form,Polynomial.algebraMap_eq]
    ring
  have root (t) (r : ℝ) (h : (restrictLine m b (form (u t))).eval r = 0) :
      through (u t) (r,m*r+b) := by
    simp only [val,eval_add,eval_mul,eval_C,eval_X] at h
    unfold through
    dsimp
    linear_combination h
  refine ⟨m,b,?_,?_,?_⟩
  · intro p hp e
    exact hb (.inl (mem_image.mpr ⟨p,hp,by linarith⟩))
  · intro t ht
    rw [val,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (nz t ht), natDegree_X]
    · rw [natDegree_C_mul (nz t ht), natDegree_X,natDegree_C]; decide
  · intro t ht w hw ne r hr hr'
    exact hb (.inr (Set.mem_iUnion.mpr ⟨⟨(t,w),mem_product.mpr ⟨ht,hw⟩⟩,
      ne,r,root t r hr,root w r hr'⟩))
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
noncomputable def timesX : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K X
abbrev Space (K : Type*) [Field K] := Submodule K K[X]
noncomputable def Up (V : Space K) := V ⊔ V.map timesX
noncomputable def Down (V : Space K) := V ⊓ V.comap timesX
theorem injX : Function.Injective (timesX (K := K)) := by
  intro f g h
  exact mul_left_cancel₀ X_ne_zero h
theorem map_dim (V : Space K) :
    finrank K (V.map timesX) = finrank K V :=
  (Submodule.equivMapOfInjective (timesX (K := K)) (injX (K := K)) V).finrank_eq.symm
theorem conservation (V : Space K) [FiniteDimensional K V] :
    finrank K (Up V) + finrank K (Down V) = 2 * finrank K V := by
  have h : (Down V).map timesX = V ⊓ V.map timesX := by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hq,p,hp,rfl⟩
      exact ⟨p,⟨hp,hq⟩,rfl⟩
  rw [← map_dim (Down V),h]
  unfold Up
  rw [Submodule.finrank_sup_add_finrank_inf_eq, map_dim, two_mul]
theorem ne_bot (V : Space K) (h : 0 < finrank K V) : V ≠ ⊥ := by
  intro eq
  subst V
  simp at h
theorem strict (V : Space K) (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d) : V < Up V := by
  refine lt_of_le_not_ge le_sup_left ?_
  intro incl
  obtain ⟨p,hp,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
  have aux (i : ℕ) : ∃ q ∈ V, q ≠ 0 ∧ i ≤ q.natDegree := by
    induction i with
    | zero => exact ⟨p,hp,hn,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨q,hq,nz,deg⟩ := ih
      refine ⟨X*q,incl ((show V.map timesX ≤ Up V from le_sup_right) (show timesX q ∈ V.map timesX from ⟨q,hq,rfl⟩)),
        mul_ne_zero X_ne_zero nz,?_⟩
      rw [natDegree_X_mul nz]
      exact Nat.succ_le_succ deg
  obtain ⟨q,hq,_,deg⟩ := aux (d+1)
  exact Nat.not_succ_le_self d (deg.trans (bound q hq))
instance finiteUp (V : Space K) [FiniteDimensional K V] : FiniteDimensional K (Up V) := by
  unfold Up
  infer_instance
theorem growth (V : Space K) [FiniteDimensional K V] (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d) :
    finrank K V + 1 ≤ finrank K (Up V) :=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)
theorem equality (V : Space K) [FiniteDimensional K V] (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d)
    (small : finrank K (Up V) ≤ finrank K V + 1) :
    ∃ g : K[X], g ≠ 0 ∧ ∀ p ∈ V, g ∣ p ∧ p.natDegree + 1 ≤ g.natDegree + finrank K V := by
  by_cases one : finrank K V = 1
  · obtain ⟨g,hg,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
    have e : (K ∙ g) = V := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)) ((finrank_span_singleton nz).trans one.symm)
    refine ⟨g,nz,?_⟩
    intro p hp
    rw [← e] at hp
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    rw [one]
    exact ⟨by rw [smul_eq_C_mul]; exact dvd_mul_left _ _,Nat.add_le_add_right (natDegree_smul_le a g) _⟩
  have hd : Down V ≤ V := inf_le_left
  let _ : FiniteDimensional K (Down V) := Submodule.finiteDimensional_of_le hd
  have size : finrank K (Down V) + 1 = finrank K V := by
    have := conservation V
    have := growth V h bound
    omega
  have pos : 0 < finrank K (Down V) := by omega
  have bd : ∀ p ∈ Down V, p.natDegree ≤ d := fun p hp => bound p (hd hp)
  have le : Up (Down V) ≤ V := by
    refine sup_le hd ?_
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have eq := Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) (size ▸ growth (Down V) pos bd))
  obtain ⟨g,gn,H⟩ := equality (Down V) pos bd (by rw [eq,size])
  refine ⟨g,gn,?_⟩
  intro p hp
  rw [←eq] at hp
  obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
  change g ∣ a + X*c ∧ (a + X*c).natDegree + 1 ≤ _
  refine ⟨dvd_add (H a ha).1 (dvd_mul_of_dvd_right (H c hc).1 _),?_⟩
  have d1 := (H a ha).2
  have d2 := (H c hc).2
  have := natDegree_add_le a (X*c)
  have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
  rw [natDegree_X] at hm
  omega
termination_by finrank K V
decreasing_by omega
end BinaryGrowth
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
def SliceData : Prop :=
  ∀ (m b : ℝ) (R : Finset Point), (∀ p ∈ R, p.2 ≠ m*p.1+b) →
    (∀ i, ∀ p ∈ V m b R i, p.natDegree ≤ i) ∧
    (∀ i, BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧
    (∀ i, finrank ℝ (V m b R (i+1)) + finrank ℝ (I R i) = finrank ℝ (I R (i+1))) ∧
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem mem_V_succ {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : p ∈ V m b R (d+1) := by
  obtain ⟨f,h,z,e⟩ := mem_V.mp hp
  exact mem_V.mpr ⟨f,h.trans (Nat.le_succ _),z,e⟩
theorem mul_X_mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : Polynomial.X * p ∈ V m b R (d+1) := by
  obtain ⟨f,h,z,rfl⟩ := mem_V.mp hp
  refine mem_V.mpr ⟨X 0 * f,?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x hx
    rw [map_mul,z x hx,mul_zero]
  · rw [map_mul]
    simp [restrictLine]
theorem natDegree_mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : p.natDegree ≤ d := by
  obtain ⟨f,h,_,rfl⟩ := mem_V.mp hp
  let x : Fin 2 → Polynomial ℝ := ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
  have dx (i : Fin 2) : (x i).natDegree ≤ 1 := by
    fin_cases i
    · exact le_of_eq Polynomial.natDegree_X
    · change (Polynomial.C m * Polynomial.X + Polynomial.C b).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  change (aeval x f).natDegree ≤ d
  rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_apply,Polynomial.natDegree_C,zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ ((le_totalDegree hi).trans h)
  apply sum_le_sum
  intro j _
  simpa using Polynomial.natDegree_pow_le_of_le (i j) (dx j)
private def axis (m b : ℝ) : Curve := X 1 - (C m * X 0 + C b)
private theorem axis_val (m b : ℝ) (p : Point) :
    valAt p (axis m b) = p.2 - (m*p.1 + b) := by
  simp [valAt,axis]
private theorem axis_ne (m b : ℝ) : axis m b ≠ 0 := by
  intro e
  have a := axis_val m b (0,b+1)
  simp [e] at a
private theorem axis_degree (m b : ℝ) : (axis m b).totalDegree = 1 := by
  have h : (axis m b).totalDegree ≤ 1 := by
    unfold axis
    exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))))
  by_contra ne
  have e := (totalDegree_eq_zero_iff_eq_C (p := axis m b)).mp (by omega)
  have a := axis_val m b (0,b)
  have c := axis_val m b (0,b+1)
  rw [e] at a c
  simp [valAt] at a c
  linarith
private theorem restrict_axis (m b : ℝ) : restrictLine m b (axis m b) = 0 := by
  simp [restrictLine,axis]
private theorem axis_dvd (m b : ℝ) {f : Curve} (h : restrictLine m b f = 0) :
    axis m b ∣ f := by
  let g : Curve →ₐ[ℝ] Curve :=
    (Polynomial.aeval (R := ℝ) (X 0 : Curve)).comp (restrictLine m b)
  have d (p : Curve) : axis m b ∣ p - g p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have eq : g (C a) = C a := g.commutes a
      rw [eq,sub_self]
      exact dvd_zero _
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi : axis m b ∣ (X i : Curve) - g (X i) := by
        fin_cases i
        · simp [g,restrictLine]
        · have eg : g (X 1) = C m * X 0 + C b := by
            simp [g,restrictLine,algebraMap_eq]
          change axis m b ∣ X 1 - g (X 1)
          rw [eg]
          exact dvd_refl _
      rw [map_mul,show p * X i - g p * g (X i) = (p-g p)*X i + g p*(X i-g (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  have e : g f = 0 := by simp only [g, AlgHom.comp_apply,h,map_zero]
  simpa only [e,sub_zero] using d f
private def axisMul (m b : ℝ) (R : Finset Point) (d : ℕ) :
    ↥(I R d) →ₗ[ℝ] ↥(I R (d+1)) where
  toFun p := ⟨⟨axis m b * p.val.val, by
    rw [mem_restrictTotalDegree]
    have pd := (mem_restrictTotalDegree _ _ _).mp p.val.property
    exact (totalDegree_mul _ _).trans (by rw [axis_degree]; omega)⟩, by
      apply mem_I.mpr
      intro x hx
      change valAt x (axis m b * p.val.val) = 0
      rw [map_mul,mem_I.mp p.property x hx,mul_zero]⟩
  map_add' p q := Subtype.ext (Subtype.ext (mul_add _ _ _))
  map_smul' a p := Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))
private def proj (m b : ℝ) (R : Finset Point) (d : ℕ) :
    ↥(I R d) →ₗ[ℝ] Polynomial ℝ :=
  ((restrictLine m b).toLinearMap.comp (DSpace d).subtype).comp (I R d).subtype
private theorem proj_range (m b : ℝ) (R : Finset Point) (d : ℕ) :
    LinearMap.range (proj m b R d) = V m b R d := by
  unfold proj V
  rw [LinearMap.range_comp,Submodule.range_subtype]
private theorem proj_ker (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    LinearMap.ker (proj m b R (d+1)) = LinearMap.range (axisMul m b R d) := by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change restrictLine m b p.val.val = 0 ↔ _
  constructor
  · intro h
    obtain ⟨g,e⟩ := axis_dvd m b h
    have dg : g.totalDegree ≤ d := by
      by_cases z : g = 0
      · simp [z]
      have t := (mem_restrictTotalDegree _ _ _).mp p.val.property
      rw [e,totalDegree_mul_of_isDomain (axis_ne m b) z,axis_degree] at t
      omega
    let q : DSpace d := ⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
    have qz : q ∈ I R d := by
      apply mem_I.mpr
      intro x hx
      have a := mem_I.mp p.property x hx
      rw [e,map_mul,axis_val] at a
      exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (avoid x hx))
    exact ⟨⟨q,qz⟩,Subtype.ext (Subtype.ext e.symm)⟩
  · rintro ⟨q,rfl⟩
    change restrictLine m b (axis m b * q.val.val) = 0
    rw [map_mul,restrict_axis,zero_mul]
private theorem rank_restriction {E F G : Type} [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module ℝ E] [Module ℝ F] [Module ℝ G] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] F) (g : G →ₗ[ℝ] E) (W : Submodule ℝ F)
    (inj : Function.Injective g) (hr : LinearMap.range f = W)
    (hk : LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E := by
  have t := f.finrank_range_add_finrank_ker
  rw [hr,hk,← (LinearEquiv.ofInjective g inj).finrank_eq] at t
  exact t
private theorem rank_restriction_real {E G : Type} [AddCommGroup E]
    [AddCommGroup G] [Module ℝ E] [Module ℝ G] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] Polynomial ℝ) (g : G →ₗ[ℝ] E) (W : Submodule ℝ (Polynomial ℝ))
    (inj : Function.Injective g) (hr : LinearMap.range f = W)
    (hk : LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E :=
  rank_restriction (F := Polynomial ℝ) f g W inj hr hk
theorem slice_dim (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    finrank ℝ (V m b R (d+1)) + finrank ℝ (I R d) = finrank ℝ (I R (d+1)) := by
  have inj : Function.Injective (axisMul m b R d) := by
    intro p q e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (axis_ne m b)
      (congrArg (fun x : ↥(I R (d+1)) => x.val.val) e)))
  have q := rank_restriction_real (E := ↥(I R (d+1))) (G := ↥(I R d)) (proj m b R (d+1)) (axisMul m b R d)
    (V m b R (d+1)) inj (proj_range m b R (d+1)) (proj_ker m b R d avoid)
  exact q
theorem slice_zero (m b : ℝ) (R : Finset Point) :
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0) := by
  have inj : Function.Injective (proj m b R 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have d := (mem_restrictTotalDegree _ _ _).mp p.val.property
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero d)
    change restrictLine m b p.val.val = 0 at hp
    rw [e] at hp
    simp [restrictLine] at hp
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val = 0
    exact e.trans (by rw [hp,map_zero])
  rw [← proj_range,← (LinearEquiv.ofInjective (proj m b R 0) inj).finrank_eq]
theorem slice_sum (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    (∑ i ∈ range (d+1), finrank ℝ (V m b R i)) = finrank ℝ (I R d) := by
  induction d with
  | zero => simpa using slice_zero m b R
  | succ d ih =>
    rw [sum_range_succ,ih,add_comm,slice_dim m b R d avoid]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
theorem all_slices : SliceData := by
  intro m b R avoid
  refine ⟨fun _ _ hp => natDegree_mem_V hp, ?_, fun d => slice_dim m b R d avoid,
    slice_zero m b R⟩
  intro i
  unfold BinaryGrowth.Up
  refine sup_le (fun _ hp => mem_V_succ hp) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact mul_X_mem_V hp
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem irreducible_crossing {u : Equation} {p q : Point}
    (hp : through u p) (hq : ¬ through u q) : Irreducible (form u) := by
  have e : (form u).totalDegree = 1 := by
    have a := (form_through _ _).mpr hp
    have b := mt (form_through _ _).mp hq
    have d := form_degree u
    by_contra hn
    have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply b
    rw [c] at a ⊢
    simpa only [valAt, aeval_C] using a
  apply irreducible_of_totalDegree_eq_one e
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have f : form u = 0 := by ext i; simpa [z] using ha i
  simp [f] at e
private theorem cp_factor {F : Curve} (hp : Prime F) {ι : Type} (s : Finset ι)
    (g : ι → Curve) (hd : F ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, F ∣ g i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a, mem_insert_self .., h⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j, mem_insert_of_mem hj, h⟩
private theorem cp_through {u v : Equation} (d : form u ∣ form v) {p : Point}
    (h : through u p) : through v p := by
  have a := (form_through _ _).mpr h
  have b := map_dvd (valAt p) d
  rw [a, zero_dvd_iff] at b
  exact (form_through _ _).mp b
theorem trace_factor {X : Finset Point} {u : Equation} {x : Point}
    (hu : (lineSet X u).Nonempty) (hx : ¬ through u x)
    {n : ℕ} {L : Fin n → Equation} (hL : ∀ j, ¬ through (L j) x)
    (d : form u ∣ ∏ j, form (L j)) :
    ∃ j, lineSet X (L j) = lineSet X u := by
  obtain ⟨y,hy⟩ := hu
  have hy' := (mem_filter.mp hy).2
  have hu' := irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩ := cp_factor hu'.prime univ (fun j => form (L j)) d
  have hr := hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i, ?_⟩
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨cp_through hr, cp_through hi⟩
noncomputable def offCarriers {s : ℕ} (X : Finset Point) (Q : Fin s → Equation) :=
  X \ univ.biUnion (fun i => lineSet X (Q i))
theorem mem_offCarriers {s : ℕ} {X : Finset Point} {Q : Fin s → Equation} {x : Point} :
    x ∈ offCarriers X Q ↔ x ∈ X ∧ ∀ i, ¬ through (Q i) x := by
  simp only [offCarriers, mem_sdiff, mem_biUnion, mem_univ, true_and, lineSet, mem_filter,
    not_exists]
  apply and_congr_right
  intro h
  simp [h]
theorem remove_trace_factors {s n : ℕ} {X : Finset Point} {Q : Fin s → Equation}
    (hdis : Function.Injective fun i => lineSet X (Q i))
    {x : Point} {L : Fin n → Equation} (good : ∀ j, (L j).1 ≠ 0 ∨ (L j).2.1 ≠ 0)
    (cover : ∀ p ∈ X, (∃ j, through (L j) p) ↔ p ≠ x)
    (hh : ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i)) :
    ∃ R : Fin (n-s) → Equation, (∀ i, (R i).1 ≠ 0 ∨ (R i).2.1 ≠ 0) ∧
      ∀ y ∈ offCarriers X Q, (∃ i, through (R i) y) ↔ y ≠ x := by
  choose f hf using hh
  have inj : Function.Injective f := by
    intro i j eq
    exact hdis (show lineSet X (Q i) = lineSet X (Q j) by rw [← hf, ← hf, eq])
  let U := (univ.image f)ᶜ
  have cardU : U.card = n-s := by
    simp only [U, card_compl, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq cardU).symm
  refine ⟨fun i => L (e i), fun _ => good _, ?_⟩
  intro y hy
  have h := (mem_offCarriers.mp hy)
  constructor
  · rintro ⟨i,hi⟩
    exact (cover y h.1).mp ⟨_,hi⟩
  intro ne
  obtain ⟨j,hj⟩ := (cover y h.1).mpr ne
  have mem : j ∈ U := by
    apply mem_compl.mpr
    intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hh' : y ∈ lineSet X (L (f i)) := mem_filter.mpr ⟨h.1,hj⟩
    rw [hf i] at hh'
    exact h.2 i (mem_filter.mp hh').2
  obtain ⟨i,hi⟩ := e.surjective ⟨j,mem⟩
  exact ⟨i, by change through (L (e i)) y; rw [hi]; exact hj⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem cp_degree {n : ℕ} (L : Fin n → Equation) :
    (∏ i, form (L i)).totalDegree ≤ n := by
  refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
  simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => form_degree (L i)))
private theorem cp_zero {n : ℕ} {L : Fin n → Equation} {y : Point}
    (h : ∃ i, through (L i) y) : valAt y (∏ i, form (L i)) = 0 := by
  obtain ⟨i,hi⟩ := h
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
theorem gc_separator_multiple {X : Finset Point} {n : ℕ} (h : IsGC n X)
    {x : Point} {P F : Curve} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
    (hn : F ≠ 0) (zp : ∀ y ∈ X, y ≠ x → valAt y P = 0)
    (zf : ∀ y ∈ X, y ≠ x → valAt y F = 0) : F ∣ P := by
  have nz : valAt x F ≠ 0 := by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e : y = x
    · subst y; exact hx
    exact zf y hy e
  let c := valAt x P / valAt x F
  refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases e : y = x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e, zf y hy e, zero_mul, sub_self]
theorem gc_complement {X : Finset Point} {n s : ℕ} (h : IsGC n X) (hs : s ≤ n)
    (Q : Fin s → Equation) (hne : ∀ i, (lineSet X (Q i)).Nonempty)
    (hdis : Function.Injective fun i => lineSet X (Q i))
    (hcard : (offCarriers X Q).card = (n-s+2)*(n-s+1)/2) :
    IsGC (n-s) (offCarriers X Q) := by
  refine ⟨hcard, ?_⟩
  intro x hx
  obtain ⟨hxX,havoid⟩ := mem_offCarriers.mp hx
  obtain ⟨L,good,cov⟩ := h.2 x hxX
  have cover : ∀ y ∈ X, (∃ i, through (L i) y) ↔ y ≠ x := cov
  have non : ∀ i, ¬ through (L i) x :=
    fun i hi => (cover x hxX).mp ⟨i,hi⟩ rfl
  have small : ((offCarriers X Q).erase x).card < (n-s+2)*(n-s+1)/2 := by
    rw [← hcard]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (n-s) _ small
  let B := ∏ i, form (Q i)
  have bn : B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact havoid i ((form_through _ _).mp (by rw [e,map_zero]))
  have bd : (B*T).totalDegree ≤ n := by
    refine (totalDegree_mul ..).trans ?_
    exact (Nat.add_le_add (cp_degree Q) td).trans (by omega)
  have bz : ∀ y ∈ X, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hl : ∃ i, through (Q i) y
    · exact mul_eq_zero_of_left (cp_zero hl) _
    · apply mul_eq_zero_of_right
      exact tz _ (mem_erase.mpr ⟨ne, mem_offCarriers.mpr ⟨hy,not_exists.mp hl⟩⟩)
  have pz : ∀ y ∈ X, y ≠ x → valAt y (∏ i, form (L i)) = 0 :=
    fun y hy ne => cp_zero ((cover y hy).mpr ne)
  have dv := gc_separator_multiple h (cp_degree L) bd (mul_ne_zero bn tn) pz bz
  apply remove_trace_factors hdis good cover
  intro i
  apply trace_factor (hne i) (havoid i) non
  have di : form (Q i) ∣ B :=
    dvd_prod_of_mem (fun j => form (Q j)) (mem_univ i)
  exact (dvd_mul_of_dvd_left di T).trans dv
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Separates (d : ℕ) (Y : Finset Point) (x : Point) (G : Curve) : Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0
def CanSep (d : ℕ) (Y : Finset Point) (x : Point) : Prop :=
  ∃ G, Separates d Y x G
theorem interpolate_users {Y : Finset Point} {d : ℕ} (g : ↥Y → ℝ)
    (h : ∀ x : ↥Y, g x ≠ 0 → CanSep d Y x.val) :
    ∃ G : DSpace d, samples Y d G = g := by
  have step (x : ↥Y) : ∃ G : DSpace d, ∀ y : ↥Y,
      samples Y d G y = if y = x then g x else 0 := by
    by_cases e : g x = 0
    · exact ⟨0, fun y => by simp [e]⟩
    obtain ⟨P, hp, hx, hz⟩ := h x e
    refine ⟨⟨(g x / valAt x.val P) • P, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩, ?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee => he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x, G x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp
theorem exists_nonuser {Y : Finset Point} {d : ℕ}
    (hcard : (d+2)*(d+1)/2 < Y.card) : ∃ x ∈ Y, ¬ CanSep d Y x := by
  by_contra! hh
  have hs : Function.Surjective (samples Y d) :=
    fun g => interpolate_users g (fun x _ => hh _ x.property)
  have : Module.Finite ℝ (DSpace d) := Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide : 0 < 2)
    nlinarith)
  have le := LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at le
  exact hcard.not_ge le
theorem second_nonuser {Y : Finset Point} {d : ℕ} {x : Point}
    (hx : x ∈ Y) (hn : ¬ CanSep d Y x) {G : Curve} (hd : G.totalDegree ≤ d)
    (hxG : valAt x G ≠ 0) :
    ∃ y ∈ Y, y ≠ x ∧ ¬ CanSep d Y y ∧ valAt y G ≠ 0 := by
  by_contra! hc
  let g : ↥Y → ℝ := fun y => if y.val = x then 0 else valAt y.val G
  have hc' (y : ↥Y) (hy : g y ≠ 0) : CanSep d Y y.val := by
    by_cases he : y.val = x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩ := interpolate_users g hc'
  have e (y : Point) (hy : y ∈ Y) : valAt y F.val = if y = x then 0 else valAt y G :=
    congrFun hF ⟨y,hy⟩
  apply hn
  refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
    ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
  · rw [map_sub,e x hx,if_pos rfl,sub_zero]
    exact hxG
  intro y hy ne
  rw [map_sub,e y hy,if_neg ne,sub_self]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem line_separates_two {p q : Point} (ne : q ≠ p) :
    ∃ L : Curve, L.totalDegree ≤ 1 ∧ valAt q L = 0 ∧ valAt p L ≠ 0 := by
  by_cases eq : q.1 = p.1
  · have e : p.2 ≠ q.2 := fun h => ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem user_away_gen {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} {y : Point}
    (hy : y ∈ users A S l) : y ∉ l := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  intro h
  have a : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A : Finset Point) :
    ∃ u : Finset Point → Equation, ∀ t, IsLine A t → t = lineSet A (u t) := by
  have e : ∀ t, IsLine A t → ∃ v, t = lineSet A v := by
    intro t h
    obtain ⟨v,_,hv⟩ := h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem user_rank_six_gen {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) :
    let U := users A S l
    let R := A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card := by
  intro U R
  let ev := (samples U 6).comp (I R 6).subtype
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩ := hl
    have d : f.val.val.totalDegree ≤ 6 := (mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero : form v * f.val.val = 0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) d)
      intro x hx
      rw [map_mul]
      by_cases xl : x ∈ l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mem_filter.mp xl).2,zero_mul]
      by_cases xu : x ∈ U
      · have z' : valAt x f.val.val = 0 := congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr : x ∈ R := mem_sdiff.mpr ⟨hx,fun a => (mem_union.mp a).elim xl xu⟩
      rw [mem_I.mp f.property x xr, mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (form_ne_zero gv)))
  have sur : Function.Surjective ev := by
    obtain ⟨u,line⟩ := equations_for_gen A
    have sep : ∀ y : ↥U, ∃ q : ↥(I R 6), ∀ x : ↥U, ev q x = if x = y then 1 else 0 := by
      intro y
      obtain ⟨d,nz,z⟩ := residual_separator cov line y.property
      let g : DSpace 6 := ⟨residualProduct S l u y.val, (mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem : g ∈ I R 6 := by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
        exact z x xa (fun a => xn (mem_union_left _ a))
          (fun e => xn (mem_union_right _ (e.symm ▸ y.property)))
      let t : ↥(I R 6) := ⟨g, mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t, ?_⟩
      intro x
      rw [map_smul, Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹ * valAt x.val g.val = _
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e : valAt x.val g.val = 0 := z _ (mem_filter.mp x.property).1
          (user_away_gen cov x.property) (fun a => ex (Subtype.ext a))
        rw [e,mul_zero]
    choose q hq using sep
    intro g
    refine ⟨∑ y : ↥U, g y • q y, ?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq,smul_eq_mul]
    simp
  have e := (LinearEquiv.ofBijective ev ⟨inj,sur⟩).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_coe] using e
theorem user_ranks_general {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) :
    let U := users A S l
    let R := A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card := by
  intro U R
  refine ⟨user_rank_six_gen h cov hl, ?_⟩
  have sur : Function.Surjective (samples R 7) := by
    intro f
    let g : ↥A → ℝ := fun p => if hp : p.val ∈ R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩ := interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax := (mem_sdiff.mp x.property).1
    have z := congrFun hq (⟨x.val,ax⟩ : ↥A)
    change valAt x.val q.val = _
    simpa [g,x.property,samples] using z
  have dim := (samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub : l ∪ U ⊆ A := union_subset hl.sub (filter_subset _ _)
  have dis : Disjoint l U := disjoint_left.mpr (fun _ hl hu => user_away_gen cov hu hl)
  have a := card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at a
  have c : R.card = (7+2)*(7+1)/2 - (l.card+U.card) := by
    unfold R
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,h.1]
  unfold I
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical
theorem common_dvd_subfamily {α β : Type*} [DecidableEq β] (S : α → Finset β) (f : β → ℝ[X])
    {U : Finset α} (co : ∀ a ∈ U.biUnion S, ∀ b ∈ U.biUnion S, a ≠ b →
      IsCoprime (f a) (f b))
    {g : ℝ[X]} (dv : ∀ x ∈ U, g ∣ ∏ u ∈ S x, f u)
    (V : Finset α) (sub : V ⊆ U) (hne : V.Nonempty) :
    ∃ W : Finset β, (∀ x ∈ V, W ⊆ S x) ∧ g ∣ ∏ u ∈ W, f u := by
  induction V using Finset.induction_on with
  | empty => simp at hne
  | @insert x V _ ih =>
    have xu : x ∈ U := sub (mem_insert_self x V)
    have vu : V ⊆ U := (subset_insert x V).trans sub
    by_cases hv : V.Nonempty
    · obtain ⟨W,ws,wd⟩ := ih vu hv
      refine ⟨W ∩ S x, ?_, common_dvd_prod_inter ?_ wd (dv x xu)⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact inter_subset_right
        · exact inter_subset_left.trans (ws y h)
      · intro a ha b hb ne
        obtain ⟨y,hy⟩ := hv
        exact co a (mem_biUnion.mpr ⟨y,vu hy,ws y hy ha⟩)
          b (mem_biUnion.mpr ⟨x,xu,hb⟩) ne
    · refine ⟨S x,?_,dv x xu⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact Subset.rfl
      · exact (hv ⟨y,h⟩).elim
theorem all_users_common {U : Finset Point} (hu : U.Nonempty)
    (S : Point → Finset (Finset Point)) {l : Finset Point} (hl : ∀ x ∈ U, l ∈ S x)
    (f : Finset Point → ℝ[X])
    (deg : ∀ u ∈ U.biUnion S, (f u).natDegree = 1)
    (sep : ∀ u ∈ U.biUnion S, ∀ v ∈ U.biUnion S, u ≠ v →
      ∀ r : ℝ, (f u).eval r = 0 → (f v).eval r ≠ 0)
    {g : ℝ[X]} (dv : ∀ x ∈ U, g ∣ ∏ u ∈ (S x).erase l, f u) :
    ∃ W : Finset (Finset Point), l ∈ W ∧ g.natDegree + 1 ≤ W.card ∧
      ∀ x ∈ U, W ⊆ S x := by
  let T (x : Point) := (S x).erase l
  have sub : U.biUnion T ⊆ U.biUnion S := by
    intro t ht
    obtain ⟨x,hx,tx⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨x,hx,(mem_erase.mp tx).2⟩
  have co : ∀ a ∈ U.biUnion T, ∀ b ∈ U.biUnion T, a ≠ b → IsCoprime (f a) (f b) :=
    fun a ha b hb ne => linear_coprime_of_sep (deg a (sub ha))
      (sep a (sub ha) b (sub hb) ne)
  obtain ⟨W,ws,wd⟩ := common_dvd_subfamily T f co dv U Subset.rfl hu
  obtain ⟨x,hx⟩ := hu
  have nl : l ∉ W := fun hw => notMem_erase _ _ (ws x hx hw)
  have d : ∀ u ∈ W, (f u).natDegree = 1 :=
    fun u h => deg u (sub (mem_biUnion.mpr ⟨x,hx,ws x hx h⟩))
  have nz : (∏ u ∈ W, f u) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u h
    exact ne_zero_of_natDegree_gt (show 0 < (f u).natDegree by rw [d u h]; decide)
  refine ⟨insert l W,mem_insert_self l W,?_,?_⟩
  · rw [card_insert_of_notMem nl]
    apply Nat.add_le_add_right
    refine (natDegree_le_of_dvd wd nz).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [sum_congr rfl d, sum_const, smul_eq_mul, mul_one]
  · intro y hy
    exact insert_subset (hl y hy) ((ws y hy).trans (erase_subset ..))
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
def Excess (m u : ℕ) : Prop :=
  (m ≤ 6 ∧ 8 ≤ u) ∨ (m ≤ 5 ∧ 5 ≤ u) ∨ (m ≤ 4 ∧ 3 ≤ u) ∨ (m ≤ 3 ∧ 2 ≤ u)
theorem strong_sextic (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up : ∀ i, Up (V i) ≤ V (i+1))
    (many : Excess (finrank K (V 7)) (∑ i ∈ Finset.range 7, finrank K (V i)))
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    ∃ g : K[X], 8 ≤ g.natDegree + finrank K (V 7) ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩ := six
  unfold Excess at many
  have h0 : 0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1) := step 0
  have h1 : 0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2) := step 1
  have h2 : 0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3) := step 2
  have h3 : 0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4) := step 3
  have h4 : 0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4
  have h5 : 0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5
  have h6 : 0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7) := step 6
  have pos : 0 < finrank K (V 6) := by
    by_contra! hn
    omega
  have last := h6 pos
  have upper : finrank K (V 6) ≤ 5 := by have := h6 pos; omega
  by_cases hi : finrank K (V 7) ≤ finrank K (V 6) + 1
  · have small : finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five : 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1 := by
    omega
  have s : finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5 (by omega)
  have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
  have eq : Up (V 5) = V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩ := equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 5) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1 := (hg a ha).2
    have d2 := (hg c hc).2
    have := natDegree_add_le a (X*c)
    have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem strong_users {A : Finset Point} (h : IsGC 7 A)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l)
    (excess : BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W : Finset (Finset Point), 9 ≤ W.card + l.card ∧ l ∈ W ∧ ∀ x ∈ users A S l, W ⊆ S x := by
  let U := users A S l
  have non : U.Nonempty := card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩ := non
  have base (y) (hy : y ∈ U) : y ∈ A := (mem_filter.mp hy).1
  have xl (y) (hy : y ∈ U) : l ∈ S y := (mem_filter.mp hy).2
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht : IsLine A t) := (hu t ht).2
  have all (t) (ht : t ∈ U.biUnion S) : IsLine A t := by
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩ := transverse_forms (A := A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R := A \ (l ∪ U)
  let f := fun t => restrictLine m b (form (u t))
  have px (y) (hy : y ∈ U) : (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 :=
    user_product cov m b line hy
  have av : ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks : finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top : finrank ℝ (V m b R 7) = l.card := by
    have s : finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many : BinaryGrowth.Excess (finrank ℝ (V m b R 7))
      (∑ i ∈ range 7, finrank ℝ (V m b R i)) := by
    rw [top,show (∑ i ∈ range 7, finrank ℝ (V m b R i)) = finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact excess
  have df (t) (ht : t ∈ (S x).erase l) : (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six : (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht : t ∈ (S x).erase l) : f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  obtain ⟨g,big,dvd⟩ := BinaryGrowth.strong_sextic (V m b R) bd up many ⟨_,px x hx,six⟩
  rw [top] at big
  obtain ⟨W,lW,lo,co⟩ := all_users_common (U := U) ⟨x,hx⟩ S xl f deg sep (g := g) (fun y hy => dvd _ (px y hy))
  exact ⟨W,by omega,lW,co⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem maximal_users_general {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {D : Finset (Finset Point)} (size : D.card ≤ 7)
    (lines : ∀ l ∈ D, IsLine A l ∧ l.Nonempty)
    (rich : (A \ D.biUnion id).card = (7-D.card+2)*(7-D.card+1)/2)
    (x : Point) (hx : x ∈ A \ D.biUnion id) : D ⊆ S x := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have hs := cov x xa
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht : t ∈ D) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq hs.1).symm
  let L : Fin 7 → Equation := fun i => u (e i).val
  have ls (i : Fin 7) : (e i).val = lineSet A (L i) :=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht : t ∈ D) : ¬ through (u t) x := by
    intro m
    have hit : x ∈ t := by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩
    exact avoid (mem_biUnion.mpr ⟨t,ht,hit⟩)
  have al (i : Fin 7) : ¬ through (L i) x := by
    intro m
    have hit : x ∈ (e i).val := by rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩
    have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small : ((A \ D.biUnion id).erase x).card < (7-D.card+2)*(7-D.card+1)/2 := by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (7-D.card) _ small
  let B := ∏ t ∈ D, form (u t)
  have bn : B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd : (B*T).totalDegree ≤ 7 := by
    have b : B.totalDegree ≤ D.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := D) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz : ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit : y ∈ D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,hit⟩⟩))
  have pd : (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz : ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit : y ∈ (S x).biUnion id := by rw [hs.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m : y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di : form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt : (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
theorem boundary_sextic (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up : ∀ i, Up (V i) ≤ V (i+1))
    (top : finrank K (V 7) = 6)
    (many : (∑ i ∈ Finset.range 7, finrank K (V i)) = 7)
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    ((∑ i ∈ Finset.range 4, finrank K (V i)) = 0 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 1 ∧
      (∑ i ∈ Finset.range 6, finrank K (V i)) = 3) ∨
    ∃ g : K[X], 8 ≤ g.natDegree + finrank K (V 7) ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩ := six
  by_cases caseA : finrank K (V 6) = 4 ∧ finrank K (V 5) = 2 ∧ finrank K (V 4) = 1
  · left
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  right
  have h0 : 0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1) := step 0
  have h1 : 0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2) := step 1
  have h2 : 0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3) := step 2
  have h3 : 0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4) := step 3
  have h4 : 0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4
  have h5 : 0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5
  have h6 : 0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7) := step 6
  have pos : 0 < finrank K (V 6) := by
    by_contra! hn
    omega
  have last := h6 pos
  have upper : finrank K (V 6) ≤ 5 := by have := h6 pos; omega
  by_cases hi : finrank K (V 7) ≤ finrank K (V 6) + 1
  · have small : finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five : 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1 := by
    omega
  have s : finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5 (by omega)
  have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
  have eq : Up (V 5) = V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩ := equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 5) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1 := (hg a ha).2
    have d2 := (hg c hc).2
    have := natDegree_add_le a (X*c)
    have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem partner_degree {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem partner_product {D : Finset (Finset Point)} {u : Finset Point → Equation}
    (good : ∀ L ∈ D, proper (u L)) :
    (∏ L ∈ D, form (u L)).totalDegree = D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have g := good a (mem_insert_self ..)
    have gs : ∀ L ∈ s, proper (u L) := fun L hl => good L (mem_insert_of_mem hl)
    have nz : (∏ L ∈ s, form (u L)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun L hl => form_ne_zero (gs L hl)
    rw [prod_insert ha,totalDegree_mul_of_isDomain (form_ne_zero g) nz,partner_degree g,
      ih gs,card_insert_of_notMem ha,add_comm]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
def traces (A : Finset Point) := A.powerset.filter (IsLine A)
def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
def cost (l : Finset Point) : ℕ :=
  (if l.card = 3 then 2 else 0) + (if l.card = 4 then 7 else 0) +
  (if l.card = 5 then 13 else 0) + (if l.card = 6 then 20 else 0)
theorem cost_eq (A : Finset Point) :
    ∑ l ∈ traces A, cost l = 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card := by
  simp only [cost, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, linesOf]
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {x : Point}
  {F : Finset (Finset Point)} {l : Finset Point}
theorem six_union_capacity (h : IsGC 7 A) (size : F.card = 6)
    (lines : ∀ k ∈ F, IsLine A k) : (F.biUnion id).card ≤ 33 := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have e : F.biUnion id = F.biUnion (fun t => lineSet A (u t)) := by
    ext p
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2 ▸ hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2.symm ▸ hp⟩
  have a := union_capacity h F u (fun t ht => (hu t (lines t ht)).1) (by omega)
  rw [← e,size] at a
  norm_num at a
  omega
theorem IsCover.erase_bound (h : IsGC 7 A) (hx : x ∈ A) (hs : IsCover A x F)
    (hl : l ∈ F) :
    ((F.erase l).biUnion id).card ≤ 33 ∧ 35 ≤ l.card + ((F.erase l).biUnion id).card := by
  have e : F.biUnion id = l ∪ (F.erase l).biUnion id := by
    conv_lhs => rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have b := card_union_le l ((F.erase l).biUnion id)
  rw [← e,hs.2.2,card_erase_of_mem hx,h.1] at b
  exact ⟨six_union_capacity h (by rw [card_erase_of_mem hl,hs.1])
    (fun k hk => hs.2.1 k (mem_erase.mp hk).2),b⟩
theorem IsCover.line_lower (h : IsGC 7 A) (hx : x ∈ A) (hs : IsCover A x F)
    (hl : l ∈ F) : 2 ≤ l.card := by
  obtain ⟨u,v⟩ := IsCover.erase_bound h hx hs hl
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem family_range {n : ℕ} {A Y : Finset Point} (h : IsGC n A) {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] Curve)
    (deg : ∀ v, (f v).totalDegree ≤ n) (van : ∀ v, ∀ p ∈ A, p ∉ Y → valAt p (f v) = 0) :
    (Y.card < finrank ℝ V → ∃ v ≠ 0, f v = 0) ∧
    (Function.Injective f → finrank ℝ V = Y.card → ∀ P : Curve, P.totalDegree ≤ n →
      (∀ p ∈ A, p ∉ Y → valAt p P = 0) → ∃ v, f v = P) := by
  let g : V →ₗ[ℝ] (↥Y → ℝ) := LinearMap.pi fun y => (valAt y.val).toLinearMap.comp f
  have ker (v : V) (w : Curve) (dw : w.totalDegree ≤ n) (zw : ∀ p ∈ A, p ∉ Y → valAt p w = 0)
      (e : ∀ y : ↥Y, valAt y.val (f v) = valAt y.val w) : f v = w := by
    rw [← sub_eq_zero]
    apply vanishing_zero h
    · exact (totalDegree_sub _ _).trans (max_le (deg v) dw)
    intro p hp
    rw [map_sub,sub_eq_zero]
    by_cases py : p ∈ Y
    · exact e ⟨p,py⟩
    rw [van v p hp py,zw p hp py]
  have dimY : finrank ℝ (↥Y → ℝ) = Y.card := by rw [finrank_fintype_fun_eq_card,Fintype.card_coe]
  constructor
  · intro lt
    have ni : ¬ Function.Injective g := fun i => by
      have := LinearMap.finrank_le_finrank_of_injective i
      omega
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff] at ni
    push Not at ni
    obtain ⟨v,hv,nz⟩ := ni
    refine ⟨v,nz,ker v 0 (by simp) (by simp) fun y => ?_⟩
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  intro inj e P dP zP
  have gi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro v hv
    refine (map_eq_zero_iff f inj).mp (ker v 0 (by simp) (by simp) fun y => ?_)
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.trans dimY.symm)).mp gi
    (fun y => valAt y.val P)
  exact ⟨v,ker v P dP zP fun y => congrFun hv y⟩
def mulBy (G : Curve) (d : ℕ) : DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype
theorem mulBy_inj {G : Curve} (nz : G ≠ 0) (d : ℕ) : Function.Injective (mulBy G d) := by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)
theorem deg_mem {d : ℕ} (w : DSpace d) : w.val.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp w.2
theorem tight_dvd {n d e : ℕ} {A Y : Finset Point} (h : IsGC n A) {G : Curve} (nz : G ≠ 0)
    (dg : G.totalDegree ≤ e) (le : e + d ≤ n) (zero : ∀ p ∈ A, p ∉ Y → valAt p G = 0)
    (size : Y.card = (d+2)*(d+1)/2) {P : Curve} (dP : P.totalDegree ≤ n)
    (zP : ∀ p ∈ A, p ∉ Y → valAt p P = 0) : G ∣ P := by
  obtain ⟨v,hv⟩ := (family_range h (mulBy G d)
    (fun v => (totalDegree_mul _ _).trans ((Nat.add_le_add dg (deg_mem v)).trans le))
    (fun v p hp py => by
      change valAt p (G * v.val) = 0
      rw [map_mul,zero p hp py,zero_mul])).2 (mulBy_inj nz d)
      ((dim_space d).trans size.symm) P dP zP
  exact ⟨v.val,hv.symm⟩
theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  simpa using partner_product (D := {∅}) (u := fun _ => u) (fun _ _ => hu)
theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
theorem linear_form {p : Curve} (hp : p.totalDegree ≤ 1) : ∃ u, p = form u := by
  let g : Equation →ₗ[ℝ] DSpace 1 :=
    { toFun := fun u => ⟨form u,(mem_restrictTotalDegree _ _ _).mpr (form_degree u)⟩
      map_add' := fun u v => Subtype.ext (by simp [form]; ring)
      map_smul' := fun a v => Subtype.ext (by simp [form,smul_eq_C_mul]; ring) }
  have inj : Function.Injective g := by
    intro u v e
    have q (z : Point) : valAt z (form u) = valAt z (form v) :=
      congrArg (fun w : DSpace 1 => valAt z w.val) e
    have a := q (0,0)
    have b := q (1,0)
    have d := q (0,1)
    simp [form,valAt] at a b d
    ext <;> linarith
  have dim : finrank ℝ Equation = finrank ℝ (DSpace 1) := by rw [dim_space]; simp
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  exact ⟨u,(congrArg Subtype.val hu).symm⟩
theorem split_dvd {F : Finset (Finset Point)} {f : Finset Point → Curve}
    (pr : ∀ t ∈ F, Prime (f t)) {c : Curve} (d : c ∣ ∏ t ∈ F, f t) :
    ∃ G ⊆ F, Associated c (∏ t ∈ G, f t) := by
  induction F using Finset.induction_on generalizing c with
  | empty =>
    rw [prod_empty] at d
    exact ⟨∅,Subset.rfl,by rw [prod_empty]; exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one d)⟩
  | @insert a s ha ih =>
    rw [prod_insert ha] at d
    obtain ⟨c₁,c₂,h₁,h₂,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨G,sub,as⟩ := ih (fun t ht => pr t (mem_insert_of_mem ht)) h₂
    rcases (pr a (mem_insert_self ..)).irreducible.dvd_iff.mp h₁ with un | eq
    · exact ⟨G,sub.trans (subset_insert ..),((associated_isUnit_mul_left_iff un).mpr (Associated.refl _)).trans as⟩
    refine ⟨insert a G,insert_subset_insert _ sub,?_⟩
    rw [prod_insert (fun m => ha (sub m))]
    exact eq.symm.mul_mul as
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def Eqs (A : Finset Point) (u : Finset Point → Equation) : Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u : Finset Point → Equation) (T : Finset (Finset Point)) : Curve := ∏ t ∈ T, form (u t)
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {T : Finset (Finset Point)} {L M : Finset Point}
theorem Eqs.mem (hu : Eqs A u) {t : Finset Point} (ht : IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu : Eqs A u) (hl : IsLine A L) (hm : IsLine A M)
    (d : form (u L) ∣ form (u M)) : L = M := by
  have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa := hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩ := d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa := hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩ := e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
theorem Eqs.dvd (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) (hl : IsLine A L)
    (d : form (u L) ∣ lp u T) : L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
theorem assoc_facts {F P : Curve} (nz : P ≠ 0) (as : Associated F P) :
    F.totalDegree = P.totalDegree ∧ (∀ p, valAt p F = 0 ↔ valAt p P = 0) := by
  obtain ⟨w,hw⟩ := as.dvd
  obtain ⟨v,hv⟩ := as.symm.dvd
  have nF : F ≠ 0 := fun e => nz (by rw [hw,e,zero_mul])
  have nw : w ≠ 0 := fun e => nz (by rw [hw,e,mul_zero])
  have nv : v ≠ 0 := fun e => nF (by rw [hv,e,mul_zero])
  have a := (congrArg totalDegree hw).trans (totalDegree_mul_of_isDomain nF nw)
  have b := (congrArg totalDegree hv).trans (totalDegree_mul_of_isDomain nz nv)
  exact ⟨by omega,fun p => ⟨fun z => by rw [hw,map_mul,z,zero_mul],
    fun z => by rw [hv,map_mul,z,zero_mul]⟩⟩
theorem Eqs.split (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {F : Curve} (d : F ∣ lp u T) :
    ∃ G ⊆ T, G.card = F.totalDegree ∧ (∀ p ∈ A, valAt p F = 0 ↔ p ∈ G.biUnion id) ∧
      ∀ t ∈ G, form (u t) ∣ F := by
  obtain ⟨G,sub,as⟩ := split_dvd (F := T) (f := fun t => form (u t)) (c := F)
    (fun t ht => form_prime (hu t (lines t ht)).1) d
  have good : ∀ t ∈ G, proper (u t) := fun t ht => (hu t (lines t (sub ht))).1
  have nz : lp u G ≠ 0 := prod_ne_zero_iff.mpr fun t ht => form_ne_zero (good t ht)
  obtain ⟨a,b⟩ := assoc_facts (P := lp u G) nz as
  have n : (lp u G).totalDegree = G.card := partner_product good
  refine ⟨G,sub,n.symm.trans a.symm,?_,?_⟩
  · intro p hp
    exact (b p).trans (hu.zero (fun t ht => lines t (sub ht)) hp)
  intro t ht
  have one : form (u t) ∣ lp u G := dvd_prod_of_mem _ ht
  exact one.trans as.symm.dvd
theorem cover_product (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u) {y : Point} (hy : y ∈ A) :
    (lp u (S y)).totalDegree ≤ 7 ∧ ∀ p ∈ A, valAt p (lp u (S y)) = 0 ↔ p ≠ y := by
  obtain ⟨n,lines,eq⟩ := cov y hy
  refine ⟨(partner_product fun t ht => (hu t (lines t ht)).1).le.trans n.le,fun p hp => ?_⟩
  rw [hu.zero lines hp,eq,mem_erase]
  exact ⟨And.left,fun e => ⟨e,hp⟩⟩
structure Quartic (A : Finset Point) (S : Point → Finset (Finset Point)) (L : Finset Point)
    (F : Curve) : Prop where
  nz : F ≠ 0
  deg : F.totalDegree = 4
  zero : ∀ p ∈ A, p ∉ L → p ∉ users A S L → valAt p F = 0
variable (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u)
include h c cov
omit h c cov in
theorem Quartic.off {F : Curve} (q : Quartic A S L F) (hu : Eqs A u) (hl : IsLine A L) :
    ∀ p ∈ A, p ∉ users A S L → valAt p (form (u L) * F) = 0 := by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a => q.zero p hp a no
include hu
omit h c in
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Aligned (x y z : Point) : Prop :=
  (y.1-x.1)*(z.2-x.2) = (y.2-x.2)*(z.1-x.1)
theorem Aligned.symm {x y z : Point} (h : Aligned x y z) : Aligned x z y := by
  unfold Aligned at *; linarith
theorem Aligned.trans {x y z w : Point} (ne : y ≠ x) (h : Aligned x y z) (g : Aligned x y w) :
    Aligned x z w := by
  unfold Aligned at *
  by_cases a : y.1 - x.1 = 0
  · have b : y.2 - x.2 ≠ 0 := fun b => ne (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b))
    apply mul_left_cancel₀ b
    linear_combination (z.2-x.2)*g - (w.2-x.2)*h
  · apply mul_left_cancel₀ a
    linear_combination (z.1-x.1)*g - (w.1-x.1)*h
def join (y z : Point) : Equation := (y.2-z.2, z.1-y.1, y.1*z.2-z.1*y.2)
theorem join_proper {y z : Point} (ne : y ≠ z) : proper (join y z) := by
  unfold proper join
  by_contra! h
  exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))
theorem join_left (y z : Point) : through (join y z) y := by unfold through join; ring
theorem join_right (y z : Point) : through (join y z) z := by unfold through join; ring
theorem join_through {x y z : Point} : through (join y z) x ↔ Aligned x y z := by
  unfold through join Aligned
  constructor <;> intro h <;> linarith
theorem pairing_separator (x : Point) : ∀ (d : ℕ) (E : Finset Point), x ∉ E → E.card ≤ 2*d →
    (∀ y ∈ E, (E.filter (Aligned x y)).card ≤ d) →
    ∃ G : Curve, G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 := by
  intro d
  induction d with
  | zero =>
    intro E _ c _
    have : E = ∅ := card_eq_zero.mp (by omega)
    subst this
    exact ⟨1,by simp,by simp,by simp⟩
  | succ d ih =>
    intro E xE c g
    rcases E.eq_empty_or_nonempty with rfl | non
    · exact ⟨1,by simp,by simp,by simp⟩
    have ref (y : Point) : Aligned x y y := by unfold Aligned; ring
    have ext (P : Curve) (E' : Finset Point) (dp : P.totalDegree ≤ 1) (xp : valAt x P ≠ 0)
        (sub : E' ⊆ E) (rest : ∀ y ∈ E, y ∉ E' → valAt y P = 0) (c' : E'.card ≤ 2*d)
        (g' : ∀ y ∈ E', (E'.filter (Aligned x y)).card ≤ d) :
        ∃ G : Curve, G.totalDegree ≤ d+1 ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 := by
      obtain ⟨G,dg,xg,zg⟩ := ih E' (fun h => xE (sub h)) c' g'
      refine ⟨P*G,(totalDegree_mul ..).trans (by omega),by rw [map_mul]; exact mul_ne_zero xp xg,?_⟩
      intro y hy
      rw [map_mul]
      by_cases m : y ∈ E'
      · rw [zg y m,mul_zero]
      · rw [rest y hy m,zero_mul]
    obtain ⟨y,hy,my⟩ := exists_max_image E (fun y => (E.filter (Aligned x y)).card) non
    have yx : y ≠ x := fun e => xE (e ▸ hy)
    by_cases all : ∀ z ∈ E, Aligned x y z
    · have eq : E.filter (Aligned x y) = E := filter_true_of_mem all
      have b := g y hy
      rw [eq] at b
      obtain ⟨P,dp,zp,xp⟩ := line_separates_two yx
      have k : (E.erase y).card ≤ d := by rw [card_erase_of_mem hy]; omega
      refine ext P (E.erase y) dp xp (erase_subset ..) ?_ (by omega)
        (fun w _ => (card_le_card (filter_subset ..)).trans k)
      intro w hw nw
      have : w = y := by by_contra q; exact nw (mem_erase.mpr ⟨q,hw⟩)
      exact this ▸ zp
    push Not at all
    obtain ⟨z₀,hz₀,nz₀⟩ := all
    obtain ⟨z,hz,mz⟩ := exists_max_image (E.filter fun z => ¬ Aligned x y z)
      (fun y => (E.filter (Aligned x y)).card) ⟨z₀,mem_filter.mpr ⟨hz₀,nz₀⟩⟩
    obtain ⟨zE,nz⟩ := mem_filter.mp hz
    have yz : y ≠ z := fun e => nz (e ▸ ref y)
    refine ext (form (join y z)) ((E.erase y).erase z) (form_degree _)
      (fun e => nz (join_through.mp ((form_through _ _).mp e)))
      ((erase_subset ..).trans (erase_subset ..)) ?_ ?_ ?_
    · intro w hw nw
      apply (form_through _ _).mpr
      by_cases q : w = y
      · exact q ▸ join_left y z
      · have : w = z := by by_contra r; exact nw (mem_erase.mpr ⟨r,mem_erase.mpr ⟨q,hw⟩⟩)
        exact this ▸ join_right y z
    · rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,zE⟩),card_erase_of_mem hy]; omega
    intro w hw
    have wE : w ∈ E := mem_of_mem_erase (mem_of_mem_erase hw)
    have mono : ((E.erase y).erase z).filter (Aligned x w) ⊆ E.filter (Aligned x w) :=
      filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))
    have drop (v : Point) (hv : v ∈ E) (a : Aligned x w v)
        (out : v ∉ (E.erase y).erase z) :
        (((E.erase y).erase z).filter (Aligned x w)).card ≤ d := by
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,fun e => by
        have m : v ∈ E.filter (Aligned x w) := mem_filter.mpr ⟨hv,a⟩
        rw [← e] at m
        exact out (mem_filter.mp m).1⟩)
      have := g w wE
      omega
    by_cases a : Aligned x w y
    · exact drop y hy a (by simp)
    by_cases b : Aligned x w z
    · exact drop z zE b (by simp)
    have dis {p q : Point} (n : ¬ Aligned x p q) :
        Disjoint (E.filter (Aligned x p)) (E.filter (Aligned x q)) := by
      refine disjoint_left.mpr fun v hv hv' => n ?_
      have a1 := (mem_filter.mp hv).2
      have a2 := (mem_filter.mp hv').2
      exact Aligned.trans (fun e => xE (e ▸ (mem_filter.mp hv).1)) a1.symm a2.symm
    have three := card_le_card (union_subset (union_subset
      (filter_subset (Aligned x w) E) (filter_subset (Aligned x y) E)) (filter_subset (Aligned x z) E))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis b,dis nz⟩),
      card_union_of_disjoint (dis a)] at three
    have h1 := my w wE
    have h2 := mz w (mem_filter.mpr ⟨wE,fun e => a e.symm⟩)
    have h3 := my z zE
    have h4 := card_le_card mono
    have h5 : 0 < (E.filter (Aligned x w)).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨wE,ref w⟩⟩
    omega
theorem small_separator {x : Point} {d : ℕ} {E : Finset Point} (xE : x ∉ E) (c : E.card ≤ d) :
    ∃ G : Curve, G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 :=
  pairing_separator x d E xE (by omega) (fun _ _ => (card_le_card (filter_subset ..)).trans c)
theorem collinear_of_dependent {D : Finset Point} {d : ℕ} (non : D.Nonempty)
    (dep : ∀ y ∈ D, ¬ CanSep d D y)
    (few : ∀ E ⊆ D, (∀ y ∈ E, CanSep d E y) → E.card ≤ 2*d) :
    ∃ u : Equation, proper u ∧ (∀ y ∈ D, through u y) ∧ d+2 ≤ D.card := by
  have bad : (D.powerset.filter fun E => ∃ y ∈ E, ¬ CanSep d E y).Nonempty := by
    obtain ⟨y,hy⟩ := non
    exact ⟨D,mem_filter.mpr ⟨mem_powerset_self D,y,hy,dep y hy⟩⟩
  obtain ⟨E,hE,least⟩ := exists_min_image _ card bad
  obtain ⟨ED,x,hx,nx⟩ := mem_filter.mp hE
  rw [mem_powerset] at ED
  have sep : ∀ y ∈ E.erase x, CanSep d (E.erase x) y := by
    by_contra! h
    have := least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x E).trans ED),h⟩)
    rw [card_erase_of_mem hx] at this
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have c := few _ ((erase_subset x E).trans ED) sep
  obtain ⟨y,hy,big⟩ : ∃ y ∈ E.erase x, d+1 ≤ ((E.erase x).filter (Aligned x y)).card := by
    by_contra! h
    obtain ⟨G,a,b,z⟩ := pairing_separator x d (E.erase x) (notMem_erase _ _) c
      (fun y hy => by have := h y hy; omega)
    exact nx ⟨G,a,b,fun y hy ne => z y (mem_erase.mpr ⟨ne,hy⟩)⟩
  have xy : x ≠ y := (ne_of_mem_erase hy).symm
  let u := join x y
  have pu : proper u := join_proper xy
  let P := D.filter (through u)
  have xP : x ∈ P := mem_filter.mpr ⟨ED hx,join_left x y⟩
  have onu {v : Point} (a : Aligned x y v) : through u v :=
    join_through.mpr (by unfold Aligned at *; linarith)
  have bigP : d+1 ≤ (P.erase x).card := big.trans (card_le_card fun v hv => by
    obtain ⟨m,a⟩ := mem_filter.mp hv
    obtain ⟨n,e⟩ := mem_erase.mp m
    exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨ED e,onu a⟩⟩)
  rw [card_erase_of_mem xP] at bigP
  refine ⟨u,pu,?_,(show d+2 ≤ P.card by omega).trans (card_le_card (filter_subset ..))⟩
  by_contra! h
  obtain ⟨w,hw,nw⟩ := h
  let Q := D.filter fun v => ¬ through u v
  have mQ {v : Point} : v ∈ Q ↔ v ∈ D ∧ ¬ through u v := mem_filter
  have off (B : Finset Point) (w : Point) (nw : ¬ through u w) (wB : w ∉ B) (c : B.card+1 ≤ d) :
      ∃ G : Curve, G.totalDegree ≤ d ∧ valAt w G ≠ 0 ∧
        (∀ y ∈ B, valAt y G = 0) ∧ ∀ y, through u y → valAt y G = 0 := by
    obtain ⟨G,dg,wg,zg⟩ := small_separator wB (le_refl B.card)
    refine ⟨form u * G,(totalDegree_mul ..).trans (by have := form_degree u; omega),?_,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e => nw ((form_through ..).mp e)) wg
    · intro y hy; rw [map_mul,zg y hy,mul_zero]
    · intro y hy; rw [map_mul,(form_through ..).mpr hy,zero_mul]
  by_cases many : d ≤ Q.card
  · obtain ⟨T,TQ,Tc⟩ := exists_subset_card_eq many
    obtain ⟨R,RP,Rc⟩ := exists_subset_card_eq (show d+1 ≤ P.card by omega)
    have dis : Disjoint T R := disjoint_left.mpr fun v a b =>
      (mQ.mp (TQ a)).2 (mem_filter.mp (RP b)).2
    have := few (T ∪ R) (union_subset (TQ.trans (filter_subset ..)) (RP.trans (filter_subset ..))) (by
      intro v hv
      rcases mem_union.mp hv with vT | vR
      · obtain ⟨G,a,b,z,z'⟩ := off (T.erase v) v (mQ.mp (TQ vT)).2 (notMem_erase _ _)
          (by rw [card_erase_of_mem vT]; have := card_pos.mpr ⟨v,vT⟩; omega)
        refine ⟨G,a,b,fun y hy ne => ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact z y (mem_erase.mpr ⟨ne,yT⟩)
        · exact z' y (mem_filter.mp (RP yR)).2
      · have vu : through u v := (mem_filter.mp (RP vR)).2
        have vT : v ∉ T := fun a => disjoint_left.mp dis a vR
        have dis' : Disjoint T (R.erase v) := dis.mono_right (erase_subset ..)
        have rc : (R.erase v).card = d := by rw [card_erase_of_mem vR]; omega
        have col {p q : Point} (pv : p ≠ v) (hp : through u p) (hq : Aligned v p q) :
            through u q :=
          through_of_shared (join_proper pv.symm) pv.symm (join_left v p) (join_right v p)
            vu hp (join_through.mpr (by unfold Aligned at *; linarith))
        obtain ⟨G,a,b,z⟩ := pairing_separator v d (T ∪ R.erase v)
          (fun e => (mem_union.mp e).elim vT (notMem_erase v R))
          (by rw [card_union_of_disjoint dis']; omega) (by
            intro p hp
            rcases mem_union.mp hp with pT | pR
            · refine (card_le_card (fun q hq => ?_)).trans Tc.le
              obtain ⟨m,a⟩ := mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact qT
              · exact ((mQ.mp (TQ pT)).2 (col (ne_of_mem_erase qR)
                  (mem_filter.mp (RP (mem_of_mem_erase qR))).2 a.symm)).elim
            · refine (card_le_card (fun q hq => ?_)).trans rc.le
              obtain ⟨m,a⟩ := mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact ((mQ.mp (TQ qT)).2 (col (ne_of_mem_erase pR)
                  (mem_filter.mp (RP (mem_of_mem_erase pR))).2 a)).elim
              · exact qR)
        refine ⟨G,a,b,fun y hy ne => z y ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact mem_union_left _ yT
        · exact mem_union_right _ (mem_erase.mpr ⟨ne,yR⟩))
    rw [card_union_of_disjoint dis] at this
    omega
  · have wQ : w ∈ Q := mQ.mpr ⟨hw,nw⟩
    obtain ⟨G,a,b,z,z'⟩ := off (Q.erase w) w nw (notMem_erase _ _)
      (by rw [card_erase_of_mem wQ]; have := card_pos.mpr ⟨w,wQ⟩; omega)
    refine dep w hw ⟨G,a,b,fun y hy ne => ?_⟩
    by_cases t : through u y
    · exact z' y t
    · exact z y (mem_erase.mpr ⟨ne,mQ.mpr ⟨hy,t⟩⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
abbrev tri (d : ℕ) : ℕ := (d+2)*(d+1)/2
def MaxUnion (A : Finset Point) (W : Finset (Finset Point)) : Prop :=
  (∀ t ∈ W, IsLine A t) ∧ (W.biUnion id).card + tri (7-W.card) = 36
theorem rest_separates {A : Finset Point} {x : Point} (hx : x ∈ A) {F W : Finset (Finset Point)}
    (cov : IsCover A x F) (sub : W ⊆ F) {u : Finset Point → Equation}
    (line : ∀ t, IsLine A t → t = lineSet A (u t)) :
    Separates (7-W.card) (A \ W.biUnion id) x (∏ t ∈ F \ W, form (u t)) := by
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := F \ W) (fun t _ => form_degree (u t))
    simpa [card_sdiff_of_subset sub,cov.1] using b
  · rw [map_prod]
    refine prod_ne_zero_iff.mpr fun t ht e => ?_
    have k := (mem_sdiff.mp ht).1
    have b : x ∈ F.biUnion id := mem_biUnion.mpr ⟨t,k,by
      change x ∈ t
      rw [line t (cov.2.1 t k)]
      exact mem_filter.mpr ⟨hx,(form_through _ _).mp e⟩⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  · intro y hy ne
    obtain ⟨ya,out⟩ := mem_sdiff.mp hy
    have a : y ∈ F.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,ya⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp a
    change y ∈ t at yt
    rw [map_prod]
    refine prod_eq_zero (mem_sdiff.mpr ⟨ht,fun w => out (mem_biUnion.mpr ⟨t,w,yt⟩)⟩)
      ((form_through _ _).mpr ?_)
    rw [line t (cov.2.1 t ht)] at yt
    exact (mem_filter.mp yt).2
theorem uses_of_separator {A : Finset Point} (h : IsGC 7 A) {x : Point}
    {F W : Finset (Finset Point)} (cov : IsCover A x F) (size : W.card ≤ 7)
    (lines : ∀ t ∈ W, IsLine A t ∧ t.Nonempty) (hx : x ∈ A \ W.biUnion id)
    (sep : CanSep (7-W.card) (A \ W.biUnion id) x) : W ⊆ F := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht : t ∈ W) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq cov.1).symm
  let L : Fin 7 → Equation := fun i => u (e i).val
  have ls (i : Fin 7) : (e i).val = lineSet A (L i) := (hu _ (cov.2.1 _ (e i).property)).2
  have av (t) (ht : t ∈ W) : ¬ through (u t) x := fun m =>
    avoid (mem_biUnion.mpr ⟨t,ht,by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩⟩)
  have al (i : Fin 7) : ¬ through (L i) x := by
    intro m
    have bad : x ∈ F.biUnion id := mem_biUnion.mpr ⟨_,(e i).property,by
      rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩⟩
    rw [cov.2.2] at bad
    exact notMem_erase _ _ bad
  obtain ⟨T,td,tn,tz⟩ := sep
  let B := ∏ t ∈ W, form (u t)
  have bn : valAt x B ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun t ht he => av t ht ((form_through _ _).mp he)
  have bd : (B*T).totalDegree ≤ 7 := by
    have b : B.totalDegree ≤ W.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := W) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz : ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit : y ∈ W.biUnion id
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      rw [map_prod]
      exact mul_eq_zero_of_left (prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)) _
    exact mul_eq_zero_of_right _ (tz _ (mem_sdiff.mpr ⟨hy,hit⟩) ne)
  have pd : (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz : ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit : y ∈ F.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m : y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (fun e => mul_ne_zero bn tn
    (by rw [← map_mul,e,map_zero])) pz bz
  intro t ht
  have di : form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt : (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
theorem union_lines_capacity {A : Finset Point} (h : IsGC 7 A) {W : Finset (Finset Point)}
    (size : W.card ≤ 7) (lines : ∀ t ∈ W, IsLine A t) :
    (W.biUnion id).card + tri (7-W.card) ≤ 36 := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have e : W.biUnion id = W.biUnion (fun t => lineSet A (u t)) :=
    biUnion_congr rfl fun t ht => (hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht => (hu t (lines t ht)).1) size
theorem canSep_of_rest {Y Z : Finset Point} {d : ℕ} {y : Point} (hy : y ∈ Z)
    (rest : ∀ z ∈ Z, z ∉ Y → CanSep d Z z) (sep : CanSep d Y y) : CanSep d Z y := by
  by_contra no
  obtain ⟨G,dg,gy,gz⟩ := sep
  obtain ⟨z,hz,ne,nz,gn⟩ := second_nonuser hy no dg gy
  by_cases m : z ∈ Y
  · exact gn (gz z m ne)
  · exact nz (rest z hz m)
theorem fixed_dichotomy {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} {d : ℕ} (pos : 1 ≤ d)
    (size : W.card + d = 7) (non : (A.filter fun x => W ⊆ S x).Nonempty)
    (big : tri d < (A.filter fun x => W ⊆ S x).card + 2*d + 1) :
    (MaxUnion A W ∧ (A.filter fun x => W ⊆ S x).card = tri d) ∨
    ∃ N, N ∉ W ∧ MaxUnion A (insert N W) ∧ (A.filter fun x => W ⊆ S x).card + (d+1) = tri d := by
  let U := A.filter fun x => W ⊆ S x
  let Z := W.biUnion id
  let D := A \ (Z ∪ U)
  obtain ⟨x₀,hx₀⟩ := non
  have ua {x} (hx : x ∈ U) : x ∈ A := (mem_filter.mp hx).1
  have common (x) (hx : x ∈ U) : W ⊆ S x := (mem_filter.mp hx).2
  have lines (t) (ht : t ∈ W) : IsLine A t := (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht : t ∈ W) : IsLine A t ∧ t.Nonempty := ⟨lines t ht,card_pos.mp (by
    have := IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA : Z ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx : x ∈ U) : x ∉ Z := by
    intro m
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
    have a : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed : 7 - W.card = d := by omega
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx : x ∈ U) : CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY : D ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY : U ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨ua hy,away hy⟩
  have dep : ∀ y ∈ D, ¬ CanSep d D y := by
    intro y hy sep
    have rest (z) (hz : z ∈ A \ Z) (nd : z ∉ D) : CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s := canSep_of_rest (DY hy) rest sep
    have ya := (mem_sdiff.mp hy).1
    have use := uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have indep (E) (ED : E ⊆ D) (sep : ∀ y ∈ E, CanSep d E y) : E.card + U.card ≤ tri d := by
    have dis : Disjoint E U := disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩ := exists_nonuser c
    have mono {z} (s : CanSep d (A \ Z) z) : CanSep d (E ∪ U) z := by
      obtain ⟨G,a,b,c⟩ := s
      exact ⟨G,a,b,fun y hy => c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  have count : Z.card + U.card + D.card = 36 := by
    have dis : Disjoint Z U := disjoint_left.mpr fun y a b => away b a
    have a := card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    omega
  have up : U.card ≤ tri d := by simpa using indep ∅ (empty_subset _) (by simp)
  have capW := union_lines_capacity h (by omega : W.card ≤ 7) lines
  rw [ed] at capW
  change Z.card + tri d ≤ 36 at capW
  rcases D.eq_empty_or_nonempty with e | nonD
  · left
    rw [e,card_empty] at count
    exact ⟨⟨lines,by rw [ed]; change Z.card + _ = 36; omega⟩,by change U.card = _; omega⟩
  right
  obtain ⟨v,pv,on,long⟩ := collinear_of_dependent nonD dep (fun E ED sep => by
    have := indep E ED sep
    change tri d < U.card + 2*d+1 at big
    omega)
  let N := lineSet A v
  have DN : D ⊆ N := fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,on y hy⟩
  have nW : N ∉ W := by
    intro m
    obtain ⟨y,hy⟩ := nonD
    exact (mem_sdiff.mp (DY hy)).2 (mem_biUnion.mpr ⟨N,m,DN hy⟩)
  have linesN : ∀ t ∈ insert N W, IsLine A t := by
    intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨v,pv,rfl⟩
    · exact lines t m
  have szN : (insert N W).card = W.card + 1 := card_insert_of_notMem nW
  have capN := union_lines_capacity h (by omega : (insert N W).card ≤ 7) linesN
  have cover : Z.card + D.card ≤ ((insert N W).biUnion id).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun y a b => (mem_sdiff.mp (DY b)).2 a)]
    refine card_le_card fun y hy => ?_
    rcases mem_union.mp hy with a | b
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
    · exact mem_biUnion.mpr ⟨N,mem_insert_self ..,DN b⟩
  obtain ⟨E,ED,Ec⟩ := exists_subset_card_eq (show d+1 ≤ D.card by omega)
  have ind := indep E ED (fun y hy => by
    obtain ⟨G,a,b,c⟩ := small_separator (d := d) (notMem_erase y E)
      (by rw [card_erase_of_mem hy]; omega)
    exact ⟨G,a,b,fun z hz ne => c z (mem_erase.mpr ⟨ne,hz⟩)⟩)
  have e : tri (7-(insert N W).card) + (d+1) = tri d := by
    rw [szN,show 7-(W.card+1) = d-1 by omega]
    obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
    have a : (k+1+2)*(k+1+1) = (k+2)*(k+1) + 2*(k+2) := by ring
    simp only [tri,Nat.add_sub_cancel]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  refine ⟨N,nW,⟨linesN,?_⟩,?_⟩
  · change Z.card + U.card + D.card = 36 at count
    omega
  · change U.card + (d+1) = tri d
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace BinaryGrowth
open Polynomial Module
variable {K : Type*} [Field K]
theorem seven_profile (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i) (up : ∀ i, Up (V i) ≤ V (i+1))
    (top : finrank K (V 7) = 7) (many : 10 ≤ ∑ i ∈ Finset.range 7, finrank K (V i))
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    (∃ g : K[X], 1 ≤ g.natDegree ∧ ∀ p ∈ V 6, g ∣ p) ∨
    ((∑ i ∈ Finset.range 7, finrank K (V i)) = 11 ∧ (∑ i ∈ Finset.range 4, finrank K (V i)) = 1 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 3 ∧ (∑ i ∈ Finset.range 6, finrank K (V i)) = 6) ∨
    ((∑ i ∈ Finset.range 7, finrank K (V i)) = 10 ∧ (∑ i ∈ Finset.range 4, finrank K (V i)) = 0 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 2 ∧ (∑ i ∈ Finset.range 6, finrank K (V i)) = 5) := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩ := six
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  have h5 := step 5
  have h6 := step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos : 0 < finrank K (V 6) := by by_contra! hn; omega
  have last := h6 pos
  by_cases hi : finrank K (V 6) = 6
  · have small : finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  by_cases five : 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1
  · have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
    have eq : Up (V 5) = V 6 := Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩ := equality (V 5) five.1 (bd 5) (by omega)
    have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧ q.natDegree ≤ g.natDegree + finrank K (V 5) := by
      rw [←eq] at hq
      obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
      change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
      refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
      have d1 := (hg a ha).2
      have d2 := (hg c hc).2
      have := natDegree_add_le a (X*c)
      have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
      rw [natDegree_X] at hm
      omega
    exact Or.inl ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem users_growth {A : Finset Point} (h : IsGC 7 A)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (non : (users A S l).Nonempty) :
    let R := A \ (l ∪ users A S l)
    ∃ m b : ℝ, (∀ i, ∀ p ∈ V m b R i, p.natDegree ≤ i) ∧
      (∀ i, BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧ finrank ℝ (V m b R 7) = l.card ∧
      (∀ d, ∑ i ∈ range (d+1), finrank ℝ (V m b R i) = finrank ℝ (I R d)) ∧
      finrank ℝ (I R 6) = (users A S l).card ∧ (∃ p ∈ V m b R 6, p.natDegree = 6) ∧
      ∀ g : ℝ[X], (∀ p ∈ V m b R 6, g ∣ p) → ∃ W : Finset (Finset Point),
        g.natDegree + 1 ≤ W.card ∧ l ∈ W ∧ ∀ x ∈ users A S l, W ⊆ S x := by
  let U := users A S l
  obtain ⟨x,hx⟩ := non
  have base (y) (hy : y ∈ U) : y ∈ A := (mem_filter.mp hy).1
  have xl (y) (hy : y ∈ U) : l ∈ S y := (mem_filter.mp hy).2
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht : IsLine A t) := (hu t ht).2
  have all (t) (ht : t ∈ U.biUnion S) : IsLine A t := by
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩ := transverse_forms (A := A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R := A \ (l ∪ U)
  let f := fun t => restrictLine m b (form (u t))
  have px (y) (hy : y ∈ U) : (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 := user_product cov m b line hy
  have av : ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks : finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top : finrank ℝ (V m b R 7) = l.card := by
    have s : finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have df (t) (ht : t ∈ (S x).erase l) : (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six : (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht : t ∈ (S x).erase l) : f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d => slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd => ?_⟩
  obtain ⟨W,lW,lo,co⟩ := all_users_common (U := U) ⟨x,hx⟩ S xl f deg sep (g := g)
    (fun y hy => dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩
theorem MaxUnion.off_users {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} (m : MaxUnion A W)
    (size : W.card ≤ 7) : (A \ W.biUnion id).card = tri (7-W.card) ∧
      ∀ x ∈ A \ W.biUnion id, W ⊆ S x := by
  have sub : W.biUnion id ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (m.1 t ht).sub yt
  have c : (A \ W.biUnion id).card = tri (7-W.card) := by
    have := m.2
    rw [card_sdiff_of_subset sub,h.1]
    omega
  refine ⟨c,maximal_users_general h cov (by omega) (fun t ht => ⟨m.1 t ht,?_⟩) c⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have e : W.biUnion id = (W.erase ∅).biUnion id := by
    ext y; simp only [mem_biUnion,id_eq,mem_erase]
    exact ⟨fun ⟨t,a,b⟩ => ⟨t,⟨ne_empty_of_mem b,a⟩,b⟩,fun ⟨t,a,b⟩ => ⟨t,a.2,b⟩⟩
  have cap := union_lines_capacity h (W := W.erase ∅) ((card_erase_le).trans (by omega))
    (fun t ht => m.1 t (mem_of_mem_erase ht))
  have p := card_pos.mpr ⟨_,ht⟩
  have q := m.2
  rw [← e,card_erase_of_mem ht] at cap
  have : tri (7-W.card) < tri (7-(W.card-1)) := by
    generalize W.card = k at *
    interval_cases k <;> decide
  omega
theorem fixed_union {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} (size : W.card ≤ 6)
    (non : (A.filter fun x => W ⊆ S x).Nonempty)
    (big : tri (7-W.card) < (A.filter fun x => W ⊆ S x).card + 2*(7-W.card) + 1) :
    ∃ E, W ⊆ E ∧ E.card ≤ W.card + 1 ∧ MaxUnion A E ∧
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id ∧
      (A.filter fun x => W ⊆ S x).card = tri (7-E.card) := by
  have finish {E : Finset (Finset Point)} (WE : W ⊆ E) (m : MaxUnion A E) (k : E.card ≤ 7)
      (u : (A.filter fun x => W ⊆ S x).card = tri (7-E.card)) :
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id := by
    obtain ⟨c,use⟩ := m.off_users h cov k
    exact (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) (by rw [c]; exact u.le)).symm
  rcases fixed_dichotomy h cov (d := 7-W.card) (by omega) (by omega) non big with
    ⟨m,u⟩ | ⟨N,nW,m,u⟩
  · exact ⟨W,Subset.rfl,by omega,m,finish Subset.rfl m (by omega) u,u⟩
  · have cN := card_insert_of_notMem nW
    have e : (A.filter fun x => W ⊆ S x).card = tri (7-(insert N W).card) := by
      rw [cN]
      generalize W.card = k at *
      interval_cases k <;> simp only [tri] at u ⊢ <;> omega
    exact ⟨insert N W,subset_insert ..,by omega,m,finish (subset_insert ..) m (by omega) e,e⟩
theorem excess_union {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (low : 3 ≤ l.card) (high : l.card ≤ 7)
    {W : Finset (Finset Point)} (lW : l ∈ W) (size : 9 ≤ W.card + l.card)
    (common : ∀ x ∈ users A S l, W ⊆ S x) (two : 2 ≤ (users A S l).card)
    (big : tri (l.card-2) < (users A S l).card + 2*(l.card-2) + 1) :
    ∃ W, l ∈ W ∧ MaxUnion A W ∧ (W.card + l.card = 9 ∨ W.card + l.card = 10 ∧ 4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id ∧ (users A S l).card = tri (7-W.card) := by
  obtain ⟨W',lW',W'W,sz⟩ := exists_subsuperset_card_eq (s := {l}) (t := W) (n := 9-l.card)
    (singleton_subset_iff.mpr lW) (by simp; omega) (by omega)
  have lm : l ∈ W' := singleton_subset_iff.mp lW'
  have eq : users A S l = A.filter fun x => W' ⊆ S x := by
    ext x
    exact ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,W'W.trans (common x hx)⟩,
      fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 lm⟩⟩
  rw [eq] at two big ⊢
  obtain ⟨E,WE,c,m,off,u⟩ := fixed_union h cov (W := W') (by omega) (card_pos.mp (by omega))
    (by rw [sz,show 7-(9-l.card) = l.card-2 by omega]; exact big)
  refine ⟨E,WE lm,m,?_,off,u⟩
  have := card_le_card WE
  by_cases s : E.card + l.card = 9
  · exact Or.inl s
  refine Or.inr ⟨by omega,?_⟩
  by_contra! three
  have : 7-E.card = 0 := by omega
  rw [u,this] at two
  exact absurd two (by decide)
theorem short_caps {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (hl : IsLine A l)
    (low : 3 ≤ l.card) (ex : BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W, l ∈ W ∧ MaxUnion A W ∧ (W.card + l.card = 9 ∨ W.card + l.card = 10 ∧ 4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id ∧ (users A S l).card = tri (7-W.card) := by
  obtain ⟨W,sz,lW,co⟩ := strong_users h S cov hl ex
  unfold BinaryGrowth.Excess at ex
  refine excess_union h cov low (by omega) lW sz co (by omega) ?_
  generalize l.card = k at *
  have : k ≤ 6 := by omega
  interval_cases k <;> simp only [tri] <;> omega
theorem two_cap {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (hl : IsLine A l)
    (small : l.card ≤ 2) : (users A S l).card ≤ 1 := by
  by_contra! two
  obtain ⟨W,sz,_,co⟩ := strong_users h S cov hl (by unfold BinaryGrowth.Excess; omega)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  have xa := (mem_filter.mp hx).1
  have ya := (mem_filter.mp hy).1
  have := common_factor_count xa ne (cov x xa) (cov y ya)
  have := card_le_card (subset_inter (co x hx) (co y hy))
  omega
theorem seven_caps {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (sz : l.card = 7) (many : 10 ≤ (users A S l).card) :
    let R := A \ (l ∪ users A S l)
    (∃ W, l ∈ W ∧ W.card = 3 ∧ MaxUnion A W ∧ users A S l = A \ W.biUnion id ∧
      (users A S l).card = 15) ∨
    ((users A S l).card = 11 ∧ finrank ℝ (I R 3) = 1 ∧ finrank ℝ (I R 4) = 3 ∧
      finrank ℝ (I R 5) = 6) ∨
    ((users A S l).card = 10 ∧ (finrank ℝ (I R 3) = 0 ∧ finrank ℝ (I R 4) = 2 ∧
      finrank ℝ (I R 5) = 5 ∨ ∃ N ≠ l, ∀ x ∈ users A S l, N ∈ S x)) := by
  intro R
  have non : (users A S l).Nonempty := card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩ := users_growth h S cov hl non
  have s6 := sum 6
  rcases BinaryGrowth.seven_profile _ bd up (top.trans sz) (by rw [s6,six]; exact many) poly with
    ⟨g,dg,dv⟩ | p | p
  · obtain ⟨W,c,lW,co⟩ := fac g dv
    by_cases ten : (users A S l).card = 10
    · right; right
      obtain ⟨N,hN,ne⟩ := exists_mem_ne (show 1 < W.card by omega) l
      exact ⟨ten,Or.inr ⟨N,ne,fun x hx => co x hx hN⟩⟩
    left
    obtain ⟨E,lE,mE,cE,eq,u⟩ := excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz]; simp [tri]; omega)
    have c3 : E.card = 3 := by
      rcases cE with e | e
      · exfalso
        have k : E.card = 2 := by omega
        have a := mE.2
        have b := (card_biUnion_le (s := E) (t := id)).trans
          (sum_le_sum fun t ht => (mE.1 t ht).le cap)
        rw [sum_const,smul_eq_mul,k] at b
        rw [k] at a
        simp [tri] at a
        omega
      · omega
    exact ⟨E,lE,c3,mE,eq,by rw [u,c3]⟩
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inl p)
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inr ⟨p.1,Or.inl p.2⟩)
end
end OMA.S_g_gasca_maeztu_7
end


/-!
# Projective bounds for exterior lines

Interpolation, growth and user counts are adapted from the public proof
of g-gasca-maeztu-7.R1.H3.R1.H1 (lefttosolve2/open-math-agents, Apache-2.0),
including lemmas by @drdedge. Arrangement, face-count and rectangular rank
lemmas are adapted from @drdedge, lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The original degree-seven statement is by @thatoneguy006.
-/

section
/-!
# Bounds on additional rich lines in the four-family case

The face inequality and line arrangement lemmas are adapted from the
public proof by @drdedge in lefttosolve2/open-math-agents PR #354602
(Apache-2.0). The degree-seven statement is by @thatoneguy006.
-/

section
namespace OMA.S_g_gasca_maeztu_7.XM
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
noncomputable def traces (A : Finset Point) := A.powerset.filter (IsLine A)
noncomputable def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
end OMA.S_g_gasca_maeztu_7.XM
end

/-!
# Covers in a nearly complete pair of five-line families

Interpolation and rectangular rank arguments adapted from @drdedge,
lefttosolve2/open-math-agents PR #354602, Apache-2.0. This allows
different line sizes and coincident nodes in the original families.
-/

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e : j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
    ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i : Fin n, form (L i)
  have degree : F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx : valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z : valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]
theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
def Eqs (A : Finset Point) (u : Finset Point → Equation) : Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u : Finset Point → Equation) (T : Finset (Finset Point)) : Curve := ∏ t ∈ T, form (u t)
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {T : Finset (Finset Point)} {L M : Finset Point}
theorem Eqs.mem (hu : Eqs A u) {t : Finset Point} (ht : IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu : Eqs A u) (hl : IsLine A L) (hm : IsLine A M)
    (d : form (u L) ∣ form (u M)) : L = M := by
  have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa := hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩ := d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa := hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩ := e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
theorem Eqs.dvd (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) (hl : IsLine A L)
    (d : form (u L) ∣ lp u T) : L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

private def fives_lin {Z : Finset Point} (F G : Curve)
    (f : F.totalDegree ≤ 5) (g : G.totalDegree ≤ 5)
    (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
    (DSpace 2 × DSpace 2) →ₗ[ℝ] ↥(I Z 7) where
  toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val) = 0
    rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

/-- The common nodes of two sets of five distinct lines cannot fill a whole
rectangle. The evaluation kernel would contain independent summands of
dimensions six and six. -/
theorem fives_bound {A : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : D.card = 5) (e : E.card = 5)
    (dl : ∀ l ∈ D, IsLine A l) (el : ∀ l ∈ E, IsLine A l)
    (se : Disjoint D E) : (D.biUnion id ∩ E.biUnion id).card ≤ 24 := by
  let Z := D.biUnion id ∩ E.biUnion id
  have za : Z ⊆ A := by
    intro x hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    exact (dl l hl).sub xl
  obtain ⟨u,hu⟩ := eqs_exist A
  let F := lp u D
  let G := lp u E
  have nf : F ≠ 0 := prod_ne_zero_iff.mpr fun l hl => form_ne_zero (hu l (dl l hl)).1
  have df : F.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := D) (fun t _ => form_degree (u t))).trans (by simp [d])
  have dg : G.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := E) (fun t _ => form_degree (u t))).trans (by simp [e])
  have fz (p) (hp : p ∈ Z) := (hu.zero dl (za hp)).mpr (mem_inter.mp hp).1
  have gz (p) (hp : p ∈ Z) := (hu.zero el (za hp)).mpr (mem_inter.mp hp).2
  let M := fives_lin F G df dg fz gz
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z : F*q.1.val + G*q.2.val = 0 :=
      congrArg (fun z : ↥(I Z 7) => z.val.val) eq
    have dv (l) (hl : l ∈ D) : form (u l) ∣ q.2.val := by
      have m : form (u l) ∣ F := dvd_prod_of_mem _ hl
      have n : form (u l) ∣ G*q.2.val := by
        rw [eq_neg_of_add_eq_zero_right z]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left m _)
      exact ((form_prime (hu l (dl l hl)).1).dvd_mul.mp n).resolve_left
        (fun g => disjoint_left.mp se hl (hu.dvd el (dl l hl) g))
    have a : q.2.val = 0 := by
      by_contra nz
      obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
      obtain ⟨w,hw⟩ := dv l hl
      have p := (hu l (dl l hl)).1
      have r := (hu m (dl m hm)).1
      have nw : w ≠ 0 := fun n => nz (by rw [hw,n,mul_zero])
      have mg := dv m hm
      rw [hw] at mg
      obtain ⟨t,ht⟩ := ((form_prime r).dvd_mul.mp mg).resolve_left
        (fun ml => ne (hu.same (dl m hm) (dl l hl) ml).symm)
      have nt : t ≠ 0 := fun n => nw (by rw [ht,n,mul_zero])
      have rem : (D \ {l,m}).Nonempty := by
        apply card_pos.mp
        have := card_sdiff_add_card_inter D {l,m}
        have b0 := card_le_card (inter_subset_right (s₁ := D) (s₂ := {l,m}))
        rw [card_pair ne] at b0
        omega
      obtain ⟨k,hk⟩ := rem
      obtain ⟨kd,notin⟩ := mem_sdiff.mp hk
      simp only [mem_insert,mem_singleton,not_or] at notin
      have qk := dv k kd
      rw [hw,ht] at qk
      have pk := (hu k (dl k kd)).1
      have kt := ((form_prime pk).dvd_mul.mp qk).resolve_left
        (fun kl => notin.1 (hu.same (dl k kd) (dl l hl) kl))
      obtain ⟨z,hz⟩ := ((form_prime pk).dvd_mul.mp kt).resolve_left
        (fun km => notin.2 (hu.same (dl k kd) (dl m hm) km))
      have nz' : z ≠ 0 := fun n => nt (by rw [hz,n,mul_zero])
      have bd := (mem_restrictTotalDegree _ _ _).mp q.2.property
      rw [hw,totalDegree_mul_of_isDomain (form_ne_zero p) nw,form_deg p,ht,
        totalDegree_mul_of_isDomain (form_ne_zero r) nt,form_deg r,hz,
        totalDegree_mul_of_isDomain (form_ne_zero pk) nz',form_deg pk] at bd
      omega
    rw [a,mul_zero,add_zero] at z
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nf)) (Subtype.ext a)
  have big := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space] at big
  have sur : Function.Surjective (samples Z 7) := by
    intro g
    obtain ⟨q,hq⟩ := interpolation_onto h (fun p => if hp : p.val ∈ Z then g ⟨p.val,hp⟩ else 0)
    refine ⟨q,?_⟩
    ext p
    have m := congrFun hq ⟨p.val,za p.property⟩
    simpa only [samples,LinearMap.coe_mk,AddHom.coe_mk,dif_pos p.property] using m
  have r := LinearMap.finrank_range_add_finrank_ker (samples Z 7)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  change Z.card ≤ 24
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

section
section
namespace XMGascaFaces
open Finset
def indicator (i r : ℕ) : ℕ := if r = i then 1 else 0
def penalty (r : ℕ) : ℕ :=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
lemma penalty_bound (r : ℕ) (le : r ≤ 7) : r*r + 3*r ≤ 14 + penalty r := by
  interval_cases r <;> decide
variable {β : Type*} (X : Finset β) (r : β → ℕ)
def number (i : ℕ) := (X.filter (fun x => r x = i)).card
lemma sum_indicator (i : ℕ) :
    (∑ x ∈ X, indicator i (r x)) = number X r i := by
  simp [indicator,number]
lemma sum_penalty :
    (∑ x ∈ X, penalty (r x)) = 4*number X r 3 + 14*number X r 4 + 26*number X r 5 +
       40*number X r 6 + 56*number X r 7 := by
  simp only [penalty,sum_add_distrib,← mul_sum,sum_indicator]
lemma second_moment {t : ℕ} (size : X.card = 36) (total : ∑ x ∈ X, r x = 6*t) :
    t*t ≤ ∑ x ∈ X, r x*r x := by
  have h : ∀ x ∈ X, 12*t*r x ≤ 36*(r x*r x) + t*t := by
    intro x _
    have hx : (12:ℤ)*t*r x ≤ 36*((r x : ℤ)*r x) + (t : ℤ)*t := by
      nlinarith only [sq_nonneg ((6:ℤ)*(r x)-t)]
    exact_mod_cast hx
  have le := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,total] at le
  nlinarith only [le]
end XMGascaFaces
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
def valency (L : Finset (Finset Point)) (x : Point) : ℕ :=
  (L.filter fun l => x ∈ l).card
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace XMGascaArr
open Finset
open scoped Classical Matrix
abbrev Vec := Fin 3 → ℝ
noncomputable def pencil (L : Finset Vec) (x : Vec) : Finset Vec :=
  L.filter fun l => l ⬝ᵥ x = 0
noncomputable def vertices (L : Finset Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun S => 2 ≤ S.card ∧ ∃ x : Vec, x ≠ 0 ∧ S = pencil L x
structure Arrangement (L : Finset Vec) : Prop where
  nonempty : L.Nonempty
  ne_zero : ∀ l ∈ L, l ≠ 0
  distinct : ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
  four : ∀ l ∈ L, 4 ≤ ((vertices L).filter fun S => l ∈ S).card
def FaceInequality : Prop :=
  ∀ L : Finset Vec, Arrangement L →
    (7 : ℤ) ≤ ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ))
end XMGascaArr
end
section
namespace XMGascaArr
namespace Face
open Finset
open scoped Classical Matrix
def Good (L : Finset Vec) : Prop :=
  (∀ l ∈ L, l ≠ 0) ∧ ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
lemma Good.mono {L M : Finset Vec} (h : Good M) (s : L ⊆ M) : Good L :=
  ⟨fun l hl => h.1 l (s hl), fun l hl m hm => h.2 l (s hl) m (s hm)⟩
def K (l : Vec) : Submodule ℝ Vec where
  carrier := {x | l ⬝ᵥ x = 0}
  add_mem' := by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all [dotProduct_smul]
lemma mem_K {l x : Vec} : x ∈ K l ↔ l ⬝ᵥ x = 0 := Iff.rfl
abbrev cr (l m : Vec) : Vec := crossProduct l m
lemma cr_ne {l m : Vec} (h : LinearIndependent ℝ ![l, m]) : cr l m ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h
lemma left_cr (l m : Vec) : l ⬝ᵥ cr l m = 0 := by
  simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]; ring
lemma right_cr (l m : Vec) : m ⬝ᵥ cr l m = 0 := dot_cross_self l m
lemma sq_pos {w : Vec} (h : w ≠ 0) : w ⬝ᵥ w ≠ 0 := fun e => h (dotProduct_self_eq_zero.1 e)
lemma para {l m x : Vec} (h : LinearIndependent ℝ ![l, m]) (hl : l ⬝ᵥ x = 0) (hm : m ⬝ᵥ x = 0) :
    ∃ c : ℝ, x = c • cr l m := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m), ?_⟩
  have key : (cr l m ⬝ᵥ cr l m) • x = (cr l m ⬝ᵥ x) • cr l m := by
    simp only [dotProduct, Fin.sum_univ_three] at hl hm
    ext i
    fin_cases i <;> simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    · linear_combination ((l 2*m 0-l 0*m 2)*l 2-(l 0*m 1-l 1*m 0)*l 1)*hm
        -((l 2*m 0-l 0*m 2)*m 2-(l 0*m 1-l 1*m 0)*m 1)*hl
    · linear_combination ((l 0*m 1-l 1*m 0)*l 0-(l 1*m 2-l 2*m 1)*l 2)*hm
        -((l 0*m 1-l 1*m 0)*m 0-(l 1*m 2-l 2*m 1)*m 2)*hl
    · linear_combination ((l 1*m 2-l 2*m 1)*l 1-(l 2*m 0-l 0*m 2)*l 0)*hm
        -((l 1*m 2-l 2*m 1)*m 1-(l 2*m 0-l 0*m 2)*m 0)*hl
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ w, one_smul]
lemma solve {l m : Vec} (h : LinearIndependent ℝ ![l, m]) (a b : ℝ) :
    ∃ v : Vec, l ⬝ᵥ v = a ∧ m ⬝ᵥ v = b := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m) + b • cr (cr l m) l), ?_, ?_⟩ <;>
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ w]
    simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
lemma same {l m x y : Vec} (h : LinearIndependent ℝ ![l, m]) (hx : x ≠ 0)
    (lx : l ⬝ᵥ x = 0) (mx : m ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (my : m ⬝ᵥ y = 0) :
    ∃ c : ℝ, y = c • x := by
  obtain ⟨a, rfl⟩ := para h lx mx
  obtain ⟨b, rfl⟩ := para h ly my
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩
lemma nudge (L : Finset Vec) (p v : Vec) :
    ∃ e : ℝ, 0 < e ∧ ∀ l ∈ L, ∀ s : ℝ, 0 < s * (l ⬝ᵥ p) → 0 < s * (l ⬝ᵥ (p + e • v)) := by
  have h : ∀ l ∈ L, ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p ≠ 0 → 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by
    intro l _
    by_cases z : l ⬝ᵥ p = 0
    · simp [z]
    have c : Continuous fun e : ℝ => (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by fun_prop
    have t := (c.tendsto 0).eventually (lt_mem_nhds (a := (0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _ => q
  obtain ⟨e, he, pos⟩ := (((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e, pos, fun l hl s hs => ?_⟩
  have z : l ⬝ᵥ p ≠ 0 := by rintro z; simp [z] at hs
  have q := mul_pos hs (he l hl z)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have sq : 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p) := mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C : Finset Vec) (l : Vec) : ℝ := if l ∈ C then 1 else -1
lemma sg_congr {C D : Finset Vec} {l : Vec} (h : l ∈ C ↔ l ∈ D) : sg C l = sg D l := by
  simp [sg, h]
lemma sg_mem {C : Finset Vec} {l : Vec} (h : l ∈ C) : sg C l = 1 := if_pos h
lemma sg_not {C : Finset Vec} {l : Vec} (h : l ∉ C) : sg C l = -1 := if_neg h
lemma sg_or (C : Finset Vec) (l : Vec) : sg C l = 1 ∨ sg C l = -1 := by
  unfold sg; split <;> simp
noncomputable def topes (L : Finset Vec) (U : Submodule ℝ Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun C => ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
lemma mem_topes {L : Finset Vec} {U : Submodule ℝ Vec} {C : Finset Vec} :
    C ∈ topes L U ↔ C ⊆ L ∧ ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [topes]
theorem topes_insert {L : Finset Vec} {U : Submodule ℝ Vec} {m : Vec} (hm : m ∉ L)
    (hU : ∃ v ∈ U, m ⬝ᵥ v ≠ 0) :
    (topes (insert m L) U).card = (topes L U).card + (topes L (U ⊓ K m)).card := by
  let A : ℝ → Finset (Finset Vec) := fun s => L.powerset.filter fun C =>
    ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
  have memA (s C) : C ∈ A s ↔ C ⊆ L ∧ ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧
      ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by simp [A]
  have ne {l} (hl : l ∈ L) : l ≠ m := fun e => hm (e ▸ hl)
  have h1 : topes (insert m L) U = (A 1).image (insert m) ∪ A (-1) := by
    ext C
    simp only [mem_topes, mem_union, mem_image, memA, forall_mem_insert]
    constructor
    · rintro ⟨sub, x, hx, h0, h⟩
      by_cases c : m ∈ C
      · refine Or.inl ⟨C.erase m, ⟨by rwa [← subset_insert_iff], x, hx, ?_, fun l hl => ?_⟩,
          insert_erase c⟩
        · rwa [sg_mem c] at h0
        · rw [sg_congr (D := C) (by simp [ne hl])]; exact h l hl
      · exact Or.inr ⟨(subset_insert_iff_of_notMem c).1 sub, x, hx, by rwa [sg_not c] at h0, h⟩
    · rintro (⟨D, ⟨sub, x, hx, h0, h⟩, rfl⟩ | ⟨sub, x, hx, h0, h⟩)
      · refine ⟨insert_subset_insert _ sub, x, hx, by rwa [sg_mem (mem_insert_self _ _)],
          fun l hl => ?_⟩
        rw [sg_congr (D := D) (by simp [ne hl])]; exact h l hl
      · exact ⟨sub.trans (subset_insert _ _), x, hx, by rwa [sg_not fun c => hm (sub c)], h⟩
  have dis : Disjoint ((A 1).image (insert m)) (A (-1)) := by
    rw [disjoint_left]
    rintro _ h c
    obtain ⟨D, _, rfl⟩ := mem_image.1 h
    exact hm (((memA _ _).1 c).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert m) (A 1 : Set (Finset Vec)) := by
    intro C hC D hD e
    have c : m ∉ C := fun h => hm (((memA _ _).1 hC).1 h)
    have d : m ∉ D := fun h => hm (((memA _ _).1 hD).1 h)
    rw [← erase_insert c, ← erase_insert d]
    exact congrArg (fun S => S.erase m) e
  have h2 : A 1 ∪ A (-1) = topes L U := by
    ext C
    simp only [mem_topes, mem_union, memA]
    constructor
    · rintro (⟨s, x, hx, _, h⟩ | ⟨s, x, hx, _, h⟩) <;> exact ⟨s, x, hx, h⟩
    · rintro ⟨s, x, hx, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      obtain ⟨e, pos, he⟩ := nudge (insert m L) x v
      have z : m ⬝ᵥ (x + e • v) ≠ 0 ∨ m ⬝ᵥ x ≠ 0 := by
        by_contra n
        push Not at n
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, n.2, zero_add] at n
        exact mul_ne_zero pos.ne' mv n.1
      obtain ⟨y, hy, my, k⟩ : ∃ y ∈ U, m ⬝ᵥ y ≠ 0 ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        rcases z with z | z
        · exact ⟨_, U.add_mem hx (U.smul_mem e hv), z,
            fun l hl => he l (mem_insert_of_mem hl) _ (h l hl)⟩
        · exact ⟨x, hx, z, h⟩
      rcases lt_or_gt_of_ne my with q | q
      · exact Or.inr ⟨s, y, hy, by linarith, k⟩
      · exact Or.inl ⟨s, y, hy, by linarith, k⟩
  have h3 : A 1 ∩ A (-1) = topes L (U ⊓ K m) := by
    ext C
    simp only [mem_topes, mem_inter, memA, Submodule.mem_inf, mem_K]
    constructor
    · rintro ⟨⟨s, x, hx, mx, h⟩, _, y, hy, my, k⟩
      refine ⟨s, (-(m ⬝ᵥ y)) • x + (m ⬝ᵥ x) • y,
        ⟨U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy), ?_⟩, fun l hl => ?_⟩
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have := h l hl; have := k l hl
        have a := mul_pos (by linarith : 0 < -(m ⬝ᵥ y)) (h l hl)
        have b := mul_pos (by linarith : 0 < m ⬝ᵥ x) (k l hl)
        linarith
    · rintro ⟨s, x, ⟨hx, mx⟩, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      have go (t : ℝ) (ht : t ≠ 0) : ∃ y ∈ U, 0 < t * (m ⬝ᵥ y) ∧
          ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        obtain ⟨e, pos, he⟩ := nudge L x ((t * (m ⬝ᵥ v)) • v)
        refine ⟨_, U.add_mem hx (U.smul_mem e (U.smul_mem _ hv)), ?_, fun l hl => he l hl _ (h l hl)⟩
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, mx, zero_add]
        have : 0 < e * ((t * (m ⬝ᵥ v)) * (t * (m ⬝ᵥ v))) :=
          mul_pos pos (mul_self_pos.2 (mul_ne_zero ht mv))
        linarith
      exact ⟨⟨s, go 1 (by norm_num)⟩, s, go (-1) (by norm_num)⟩
  rw [h1, card_union_of_disjoint dis, card_image_of_injOn inj, ← h2, ← h3,
    card_union_add_card_inter]
lemma mem_pencil {L : Finset Vec} {x k : Vec} : k ∈ pencil L x ↔ k ∈ L ∧ k ⬝ᵥ x = 0 := by
  simp [pencil]
noncomputable def pts (L : Finset Vec) (U : Submodule ℝ Vec) (c : ℕ) : Finset (Finset Vec) :=
  L.powerset.filter fun S => c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x
lemma mem_pts {L : Finset Vec} {U : Submodule ℝ Vec} {c : ℕ} {S : Finset Vec} :
    S ∈ pts L U c ↔ c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x := by
  simp only [pts, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, x, _, _, rfl⟩
  exact filter_subset _ _
lemma vertices_eq (L : Finset Vec) : vertices L = pts L ⊤ 2 := by
  ext S; simp [vertices, pts]
lemma mem_vertices {L S : Finset Vec} :
    S ∈ vertices L ↔ 2 ≤ S.card ∧ ∃ x : Vec, x ≠ 0 ∧ S = pencil L x := by
  simp [vertices_eq, mem_pts]
lemma pencil_erase {L : Finset Vec} {m : Vec} (hm : m ∉ L) (x : Vec) :
    (pencil (insert m L) x).erase m = pencil L x := by
  ext k
  simp only [mem_erase, mem_pencil, mem_insert]
  constructor
  · rintro ⟨n, h | h, z⟩
    · exact absurd h n
    · exact ⟨h, z⟩
  · rintro ⟨h, z⟩
    exact ⟨fun e => hm (e ▸ h), Or.inr h, z⟩
lemma pencil_eq {l k x y : Vec} (h : LinearIndependent ℝ ![l, k]) (hx : x ≠ 0) (hy : y ≠ 0)
    (lx : l ⬝ᵥ x = 0) (kx : k ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (ky : k ⬝ᵥ y = 0) (M : Finset Vec) :
    pencil M x = pencil M y := by
  obtain ⟨c, rfl⟩ := same h hx lx kx ly ky
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  ext j; simp [mem_pencil, hc]
theorem pts_insert {L : Finset Vec} {U : Submodule ℝ Vec} {c : ℕ} {m : Vec} (hm : m ∉ L)
    (rigid : ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → pencil L x = pencil L y →
      c ≤ (pencil L x).card → pencil (insert m L) x = pencil (insert m L) y)
    (f : Finset Vec → ℕ) :
    ∑ S ∈ (pts (insert m L) U c).filter (fun S => c ≤ (S.erase m).card), f (S.erase m) =
      ∑ S ∈ pts L U c, f S := by
  refine sum_nbij (fun S => S.erase m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S h
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    exact mem_pts.2 ⟨n, x, hx, z, pencil_erase hm x⟩
  · intro S h T k e
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨k, _⟩ := mem_filter.1 k
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    obtain ⟨_, y, hy, w, rfl⟩ := mem_pts.1 k
    simp only [pencil_erase hm] at e n
    exact rigid x hx y hy z w e n
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    refine ⟨pencil (insert m L) x, ?_, pencil_erase hm x⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pts, pencil_erase hm]
    exact ⟨⟨n.trans ((pencil_erase hm x) ▸ card_erase_le), x, hx, z, rfl⟩, n⟩
lemma topes_empty (U : Submodule ℝ Vec) : (topes ∅ U).card = 1 := by
  have : topes ∅ U = {∅} := by
    ext C; simp only [mem_topes, subset_empty, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, 0, U.zero_mem, by simp⟩⟩
  rw [this, card_singleton]
lemma topes_single {U : Submodule ℝ Vec} {k : Vec} (h : ∃ v ∈ U, k ⬝ᵥ v ≠ 0) :
    (topes {k} U).card = 2 := by
  have := topes_insert (notMem_empty k) h
  rwa [topes_empty, topes_empty] at this
lemma topes_point {L : Finset Vec} (ne : L.Nonempty) {l m : Vec}
    (h : LinearIndependent ℝ ![l, m]) (off : ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0) :
    (topes L (K l ⊓ K m)).card = 2 := by
  have e : topes L (K l ⊓ K m) =
      {L.filter fun k => 0 < k ⬝ᵥ cr l m, L.filter fun k => k ⬝ᵥ cr l m < 0} := by
    ext C
    simp only [mem_topes, Submodule.mem_inf, mem_K, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, x, ⟨hl, hm⟩, hx⟩
      obtain ⟨c, rfl⟩ := para h hl hm
      simp only [dotProduct_smul, smul_eq_mul] at hx
      have c0 : c ≠ 0 := by
        obtain ⟨k, hk⟩ := ne
        rintro rfl; simpa using hx k hk
      rcases lt_or_gt_of_ne c0 with q | q
      · right
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
      · left
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
    · rintro (rfl | rfl)
      · refine ⟨filter_subset _ _, cr l m, ⟨left_cr l m, right_cr l m⟩, fun k hk => ?_⟩
        by_cases p : 0 < k ⬝ᵥ cr l m
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk); linarith
      · refine ⟨filter_subset _ _, -cr l m, ⟨by simp, by simp⟩, fun k hk => ?_⟩
        rw [dotProduct_neg]
        by_cases p : k ⬝ᵥ cr l m < 0
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk).symm; linarith
  rw [e, card_pair]
  obtain ⟨k, hk⟩ := ne
  intro q
  have := congrArg (k ∈ ·) q
  simp only [mem_filter, hk, true_and, eq_iff_iff] at this
  rcases lt_or_gt_of_ne (off k hk) with r | r
  · linarith [this.2 r]
  · linarith [this.1 r]
theorem line_topes {l : Vec} {L : Finset Vec} (ne : L.Nonempty) (hl : l ∉ L)
    (good : Good (insert l L)) : (topes L (K l)).card = 2 * (pts L (K l) 1).card := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have ind : LinearIndependent ℝ ![l, k] := good.2 l (by simp) k (by simp) (by simpa using hl)
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_single ⟨v, a, by rw [b]; norm_num⟩]
    have : pts {k} (K l) 1 = {{k}} := by
      ext S
      rw [mem_pts, mem_singleton]
      constructor
      · rintro ⟨n, x, _, _, rfl⟩
        exact (subset_singleton_iff.1 (filter_subset _ _)).resolve_left
          (card_pos.1 n).ne_empty
      · rintro rfl
        refine ⟨by simp, cr l k, left_cr l k, cr_ne ind, ?_⟩
        ext j; simp only [mem_pencil, mem_singleton]
        exact ⟨fun h => ⟨h, h ▸ right_cr l j⟩, fun h => h.1⟩
    rw [this]; rfl
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have lm : l ≠ m := fun e => hl (by simp [e])
    have hl' : l ∉ L := fun e => hl (mem_insert_of_mem e)
    have ind : LinearIndependent ℝ ![l, m] := good.2 l (by simp) m (by simp) lm
    have good' : Good (insert l L) := good.mono (insert_subset_insert _ (subset_insert _ _))
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_insert hm ⟨v, a, by rw [b]; norm_num⟩, ih hl' good']
    have E := pts_insert (U := K l) (c := 1) hm (by
      intro x hx y hy x0 y0 e n
      obtain ⟨k, hk⟩ := card_pos.1 n
      have hk' := e ▸ hk
      rw [mem_pencil] at hk hk'
      exact pencil_eq (good'.2 l (by simp) k (by simp [hk.1]) (fun e => hl' (e ▸ hk.1)))
        x0 y0 hx hk.2 hy hk'.2 _) (fun _ => 1)
    rw [← card_eq_sum_ones, ← card_eq_sum_ones] at E
    rw [← E, ← card_filter_add_card_filter_not (s := pts (insert m L) (K l) 1)
      (fun S => 1 ≤ (S.erase m).card), mul_add]
    congr 1
    by_cases off : ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0
    · rw [topes_point ne ind off]
      have : (pts (insert m L) (K l) 1).filter (fun S => ¬ 1 ≤ (S.erase m).card) = {{m}} := by
        ext S
        rw [mem_filter, mem_singleton, mem_pts]
        constructor
        · rintro ⟨⟨n, _⟩, q⟩
          have : S.erase m = ∅ := by rw [← card_eq_zero]; omega
          exact ((erase_eq_empty_iff _ _).1 this).resolve_left (card_pos.1 n).ne_empty
        · rintro rfl
          refine ⟨⟨by simp, cr l m, left_cr l m, cr_ne ind, ?_⟩, by simp⟩
          ext j
          simp only [mem_pencil, mem_singleton, mem_insert]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl, right_cr l j⟩
          · rintro ⟨h | h, z⟩
            · exact h
            · exact absurd z (off j h)
      rw [this]; rfl
    · push Not at off
      obtain ⟨k, hk, z⟩ := off
      rw [card_eq_zero.2, card_eq_zero.2]
      · rw [filter_eq_empty_iff]
        intro S hS q
        obtain ⟨n, x, hx, x0, rfl⟩ := mem_pts.1 hS
        rw [pencil_erase hm] at q
        have none : pencil L x = ∅ := by rw [← card_eq_zero]; omega
        obtain ⟨j, hj⟩ := card_pos.1 n
        rw [mem_pencil, mem_insert] at hj
        rcases hj with ⟨rfl | hj, jx⟩
        · obtain ⟨c, rfl⟩ := para ind hx jx
          have : k ∈ pencil L (c • cr l j) := mem_pencil.2 ⟨hk, by rw [dotProduct_smul, z, smul_zero]⟩
          rw [none] at this; exact notMem_empty _ this
        · have := mem_pencil.2 ⟨hj, jx⟩
          rw [none] at this; exact notMem_empty _ this
      · rw [eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨_, x, ⟨hx, mx⟩, h⟩ := mem_topes.1 hC
        obtain ⟨c, rfl⟩ := para ind hx mx
        have := h k hk
        rw [dotProduct_smul, z] at this
        simp at this
lemma line_pts {l : Vec} {L : Finset Vec} (hl : l ∉ L) :
    ((vertices (insert l L)).filter (l ∈ ·)).card = (pts L (K l) 1).card := by
  refine card_nbij (fun S => S.erase l) ?_ ?_ ?_
  · intro S h
    obtain ⟨h, m⟩ := mem_filter.1 h
    obtain ⟨n, x, z, rfl⟩ := mem_vertices.1 h
    refine mem_pts.2 ⟨?_, x, (mem_pencil.1 m).2, z, pencil_erase hl x⟩
    rw [card_erase_of_mem m]; omega
  · intro S h T k e
    rw [← insert_erase (mem_filter.1 h).2, ← insert_erase (mem_filter.1 k).2]
    exact congrArg (insert l) e
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    have m : l ∈ pencil (insert l L) x := mem_pencil.2 ⟨mem_insert_self _ _, hx⟩
    refine ⟨pencil (insert l L) x, mem_filter.2 ⟨mem_vertices.2 ⟨?_, x, z, rfl⟩, m⟩,
      pencil_erase hl x⟩
    rw [← pencil_erase hl, card_erase_of_mem m] at n; omega
theorem euler {L : Finset Vec} (ne : L.Nonempty) (good : Good L) :
    (topes L ⊤).card = 2 + 2 * ∑ S ∈ vertices L, (S.card - 1) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have k0 := good.1 k (by simp)
    rw [topes_single ⟨k, Submodule.mem_top, sq_pos k0⟩, sum_eq_zero]
    · rfl
    intro S hS
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 hS
    have := card_le_card (filter_subset (fun l : Vec => l ⬝ᵥ x = 0) {k})
    rw [card_singleton] at this
    change 2 ≤ (filter (fun l : Vec => l ⬝ᵥ x = 0) {k}).card at n
    omega
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have good' := good.mono (subset_insert m L)
    rw [topes_insert hm ⟨m, Submodule.mem_top, sq_pos (good.1 m (by simp))⟩, ih good', top_inf_eq,
      line_topes ne hm good, ← line_pts hm]
    have E := pts_insert (U := ⊤) (c := 2) hm (by
      intro x _ y _ x0 y0 e n
      obtain ⟨j, hj, k, hk, jk⟩ := one_lt_card.1 n
      have hj' := e ▸ hj
      have hk' := e ▸ hk
      rw [mem_pencil] at hj hk hj' hk'
      exact pencil_eq (good'.2 j hj.1 k hk.1 jk) x0 y0 hj.2 hk.2 hj'.2 hk'.2 _)
      (fun S => S.card - 1)
    rw [← vertices_eq, ← vertices_eq, sum_filter] at E
    rw [← E, card_filter, add_assoc, ← mul_add, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun S hS => ?_
    have n := (mem_vertices.1 hS).1
    by_cases h : m ∈ S
    · rw [card_erase_of_mem h, if_pos h]; split <;> omega
    · rw [erase_eq_of_notMem h, if_neg h, if_pos n]; rfl
noncomputable def fl (C : Finset Vec) (l : Vec) : Finset Vec := symmDiff C {l}
lemma mem_fl {C : Finset Vec} {l k : Vec} : k ∈ fl C l ↔ (k ∈ C ∧ k ≠ l) ∨ (k = l ∧ k ∉ C) := by
  simp [fl, mem_symmDiff]
lemma fl_fl (C : Finset Vec) (l : Vec) : fl (fl C l) l = C := by
  simp [fl]
lemma sg_fl (C : Finset Vec) (l : Vec) : sg (fl C l) l = -sg C l := by
  by_cases h : l ∈ C <;> simp [sg, mem_fl, h]
lemma sg_fl_ne (C : Finset Vec) {l k : Vec} (h : k ≠ l) : sg (fl C l) k = sg C k :=
  sg_congr (by simp [mem_fl, h])
lemma sg_sq (C : Finset Vec) (l : Vec) : sg C l * sg C l = 1 := by
  rcases sg_or C l with h | h <;> simp [h]
lemma fl_sub {L C : Finset Vec} {l : Vec} (h : C ⊆ L) (hl : l ∈ L) : fl C l ⊆ L := by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L : Finset Vec) : Finset (Finset Vec) := topes L ⊤
lemma mem_T {L C : Finset Vec} : C ∈ T L ↔ C ⊆ L ∧ ∃ x : Vec, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [T, mem_topes]
noncomputable def walls (L C : Finset Vec) : Finset Vec := L.filter fun l => fl C l ∈ T L
lemma mem_walls {L C : Finset Vec} {l : Vec} : l ∈ walls L C ↔ l ∈ L ∧ fl C l ∈ T L := by
  simp [walls]
theorem walls_suffice {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) {z : Vec}
    (hz : ∀ l ∈ walls L C, 0 < sg C l * (l ⬝ᵥ z)) : ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ z) := by
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  let P : Finset (Finset Vec) := L.powerset.filter fun W =>
    ∀ y : Vec, (∀ l ∈ W, 0 < sg C l * (l ⬝ᵥ y)) → ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y)
  obtain ⟨W, hW, min⟩ := P.exists_min_image card ⟨L, by simp [P]⟩
  obtain ⟨WL, suff⟩ := mem_filter.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn => hz n (mem_walls.2 ⟨WL hn, ?_⟩)
  have bad : W.erase n ∉ P := fun h => by
    have := min _ h
    rw [card_erase_of_mem hn] at this
    have := card_pos.2 ⟨n, hn⟩
    omega
  simp only [P, mem_filter, mem_powerset, (erase_subset n W).trans WL, true_and, not_forall] at bad
  obtain ⟨y, hy, k, hk, nk⟩ := bad
  have ny : sg C n * (n ⬝ᵥ y) ≤ 0 := by
    by_contra q
    refine nk (suff y (fun l hl => ?_) k hk)
    by_cases e : l = n
    · subst e; exact not_le.1 q
    · exact hy l (mem_erase.2 ⟨e, hl⟩)
  have nx := hx n (WL hn)
  have ns := sg_sq C n
  set p : Vec := (-(sg C n * (n ⬝ᵥ y))) • x + (sg C n * (n ⬝ᵥ x)) • y with hp
  have np : n ⬝ᵥ p = 0 := by
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have wp : ∀ l ∈ W, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have a := mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b := mul_pos nx (hy l (mem_erase.2 ⟨e, hl⟩))
    linarith
  have lp : ∀ l ∈ L, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    by_contra q
    obtain ⟨v, v1, v2⟩ := solve (good.2 n (WL hn) l hl e.symm) (sg C n) (-sg C l)
    obtain ⟨t, pos, ht⟩ := nudge W p v
    have := suff (p + t • v) (fun j hj => ?_) l hl
    · rw [dotProduct_add, dotProduct_smul, v2, smul_eq_mul] at this
      have := sg_sq C l
      nlinarith
    · by_cases e : j = n
      · subst e
        rw [dotProduct_add, dotProduct_smul, v1, np, smul_eq_mul]
        nlinarith
      · exact ht j hj _ (wp j hj e)
  obtain ⟨t, pos, ht⟩ := nudge L p (-x)
  refine mem_T.2 ⟨fl_sub sub (WL hn), p + t • (-x), fun l hl => ?_⟩
  by_cases e : l = n
  · subst e
    rw [sg_fl, dotProduct_add, dotProduct_smul, dotProduct_neg, np, smul_eq_mul]
    nlinarith [mul_pos pos nx]
  · rw [sg_fl_ne C e]; exact ht l hl _ (lp l hl e)
lemma common_zero {B : Finset Vec} (h : B.card ≤ 2) : ∃ u : Vec, u ≠ 0 ∧ ∀ b ∈ B, b ⬝ᵥ u = 0 := by
  let f : Vec →ₗ[ℝ] (B → ℝ) := (Matrix.of fun b : B => (b : Vec)).mulVecLin
  have : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨u, u0, fun b hb => congrFun (LinearMap.mem_ker.1 hu) ⟨b, hb⟩⟩
lemma _root_.XMGascaArr.Arrangement.good {L : Finset Vec} (h : Arrangement L) : Good L := ⟨h.ne_zero, h.distinct⟩
theorem blocked {L C A B : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L)
    (cA : A.card ≤ 2) (cB : B.card ≤ 2) (hW : ∀ l ∈ walls L C, l ∈ A ∨ l ∈ B)
    (hA : ∀ a ∈ A, a ∈ walls L C ∧ ∀ l ∈ walls L (fl C a), l = a ∨ l ∈ B) : False := by
  have good := arr.good
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  obtain ⟨u, u0, hu⟩ := common_zero cB
  have conc : ∀ k ∈ L, k ∉ A → k ⬝ᵥ u = 0 := by
    intro k hk kA
    by_contra ku
    obtain ⟨t, pos, ht⟩ := nudge L ((-(sg C k * (k ⬝ᵥ u))) • u) x
    set z := (-(sg C k * (k ⬝ᵥ u))) • u + t • x with hz
    have kz : 0 < -sg C k * (k ⬝ᵥ z) := by
      refine ht k hk _ ?_
      rw [dotProduct_smul, smul_eq_mul]
      nlinarith [sg_sq C k, mul_self_pos.2 ku]
    have van : ∀ l ∈ L, l ⬝ᵥ u = 0 → 0 < sg C l * (l ⬝ᵥ z) := by
      intro l hl e
      rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, e, smul_zero, zero_add, smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz : ∀ l ∈ L, l ⬝ᵥ z ≠ 0 := by
      intro l hl e
      by_cases q : l ⬝ᵥ u = 0
      · have := van l hl q; simp [e] at this
      · have := ht l hl (l ⬝ᵥ ((-(sg C k * (k ⬝ᵥ u))) • u)) (mul_self_pos.2 (by
          rw [dotProduct_smul, smul_eq_mul]
          have : sg C k ≠ 0 := fun h => by have := sg_sq C k; simp [h] at this
          exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero this ku)) q))
        rw [e] at this; simp at this
    by_cases all : ∀ a ∈ A, 0 < sg C a * (a ⬝ᵥ z)
    · have := walls_suffice good hC (z := z) (fun l hl => (hW l hl).elim (all l)
        fun b => van l (mem_walls.1 hl).1 (hu l b)) k hk
      linarith
    · push Not at all
      obtain ⟨a, ha, na⟩ := all
      obtain ⟨wa, h⟩ := hA a ha
      obtain ⟨aL, aT⟩ := mem_walls.1 wa
      have na' : 0 < sg (fl C a) a * (a ⬝ᵥ z) := by
        rw [sg_fl]
        have : sg C a * (a ⬝ᵥ z) ≠ 0 := mul_ne_zero
          (fun h => by have := sg_sq C a; simp [h] at this) (nz a aL)
        have := lt_of_le_of_ne na this
        linarith
      have := walls_suffice good aT (z := z) (fun l hl => ?_) k hk
      · rw [sg_fl_ne C (fun e : k = a => kA (e.symm ▸ ha))] at this; linarith
      · by_cases e : l = a
        · rw [e]; exact na'
        · rw [sg_fl_ne C e]
          exact van l (mem_walls.1 hl).1 (hu l ((h l hl).resolve_left e))
  obtain ⟨m, hm, mA⟩ : ∃ m ∈ L, m ∈ A → L ⊆ A := by
    by_cases h : L ⊆ A
    · obtain ⟨m, hm⟩ := arr.nonempty; exact ⟨m, hm, fun _ => h⟩
    · obtain ⟨m, hm, n⟩ := not_subset.1 h; exact ⟨m, hm, fun q => absurd q n⟩
  have cover : (vertices L).filter (m ∈ ·) ⊆
      insert (pencil L u) (A.image fun k => pencil L (cr m k)) := by
    intro S hS
    obtain ⟨hS, mS⟩ := mem_filter.1 hS
    obtain ⟨n, y, y0, rfl⟩ := mem_vertices.1 hS
    obtain ⟨k, kS, km⟩ := exists_mem_ne (Nat.lt_of_succ_le n) m
    rw [mem_pencil] at mS kS
    have ind := good.2 m hm k kS.1 km.symm
    by_cases kA : k ∈ A
    · exact mem_insert_of_mem (mem_image.2 ⟨k, kA,
        pencil_eq ind (cr_ne ind) y0 (left_cr _ _) (right_cr _ _) mS.2 kS.2 _⟩)
    · rw [mem_insert]; left
      exact pencil_eq ind y0 u0 mS.2 kS.2 (conc m hm fun h => kA (mA h kS.1)) (conc k kS.1 kA) _
  have := arr.four m hm
  have := card_le_card cover
  have := card_insert_le (pencil L u) (A.image fun k => pencil L (cr m k))
  have := card_image_le (s := A) (f := fun k => pencil L (cr m k))
  omega
noncomputable def dbl (L C : Finset Vec) : Finset (Finset Vec) :=
  (vertices L).filter fun S => S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)
lemma mem_dbl {L C S : Finset Vec} : S ∈ dbl L C ↔ S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x) := by
  simp only [dbl, mem_filter, mem_vertices, and_iff_right_iff_imp]
  rintro ⟨h, x, x0, e, _⟩
  exact ⟨h.ge, x, x0, e⟩
lemma dbl_tope {L C S : Finset Vec} (good : Good L) (sub : C ⊆ L) (h : S ∈ dbl L C) : C ∈ T L := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  obtain ⟨l, m, lm, e⟩ := card_eq_two.1 c
  have hl : l ∈ pencil L x := by simp [e]
  have hm : m ∈ pencil L x := by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v, v1, v2⟩ := solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t, pos, ht⟩ := nudge L x v
  refine mem_T.2 ⟨sub, x + t • v, fun k hk => ?_⟩
  by_cases z : k ⬝ᵥ x = 0
  · have : k ∈ ({l, m} : Finset Vec) := e ▸ mem_pencil.2 ⟨hk, z⟩
    rw [mem_insert, mem_singleton] at this
    rw [dotProduct_add, dotProduct_smul, z, smul_eq_mul]
    have := sg_sq C k
    rcases this with _
    rcases ‹k = l ∨ k = m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have := sg_sq C k; simp [h] at this
lemma dbl_fl {L C S : Finset Vec} {l : Vec} (h : S ∈ dbl L C) (hl : l ∈ S) : S ∈ dbl L (fl C l) := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  refine mem_dbl.2 ⟨c, x, x0, rfl, fun k hk => ?_⟩
  by_cases e : k = l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk
lemma dbl_sub {L C S : Finset Vec} (h : S ∈ dbl L C) : S ⊆ L := by
  obtain ⟨_, x, _, rfl, _⟩ := mem_dbl.1 h
  exact filter_subset _ _
lemma dbl_walls {L C S : Finset Vec} (good : Good L) (hC : C ∈ T L) (h : S ∈ dbl L C) :
    S ⊆ walls L C := fun _ hl => mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C : Finset Vec) (l : Vec) : ℕ := ((dbl L C).filter (l ∈ ·)).card
lemma deg_fl (L C : Finset Vec) (l : Vec) : deg L (fl C l) l = deg L C l := by
  unfold deg
  congr 1
  ext S
  simp only [mem_filter, and_congr_left_iff]
  exact fun hl => ⟨fun h => fl_fl C l ▸ dbl_fl h hl, fun h => dbl_fl h hl⟩
lemma dep {l x y z : Vec} (l0 : l ≠ 0) (hx : l ⬝ᵥ x = 0) (hy : l ⬝ᵥ y = 0) (hz : l ⬝ᵥ z = 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ m : Vec,
      a * (m ⬝ᵥ x) + b * (m ⬝ᵥ y) + c * (m ⬝ᵥ z) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![x, y, z]
  have d : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨l, l0, by
    ext i; fin_cases i <;> simpa [M, Matrix.mulVec, dotProduct_comm] using by assumption⟩
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  refine ⟨v 0, v 1, v 2, ?_, fun m => ?_⟩
  · by_contra n
    push Not at n
    exact v0 (by ext i; fin_cases i <;> simp [n])
  · have h i := congrFun hv i
    simp only [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply,
      Matrix.cons_val] at h
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination m 0 * h 0 + m 1 * h 1 + m 2 * h 2
lemma deg_le {L : Finset Vec} (good : Good L) (C : Finset Vec) {l : Vec} (hl : l ∈ L) :
    deg L C l ≤ 2 := by
  by_contra n
  obtain ⟨S₁, h₁, S₂, h₂, S₃, h₃, n₁₂, n₁₃, n₂₃⟩ := two_lt_card.1 (not_le.1 n)
  have get : ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ (m x : Vec), m ∈ L ∧ l ⬝ᵥ x = 0 ∧ m ⬝ᵥ x = 0 ∧
      (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)) ∧ S = pencil L x ∧ S = {l, m} := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1 (by rw [card_erase_of_mem lS, c] : ((pencil L x).erase l).card = 1)
    have mS := mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m, x, mS.1, (mem_pencil.1 lS).2, mS.2, w, rfl, by rw [← hm, insert_erase lS]⟩
  obtain ⟨a, x, aL, lx, ax, wx, ex, e₁⟩ := get _ h₁
  obtain ⟨b, y, bL, ly, hby, wy, ey, e₂⟩ := get _ h₂
  obtain ⟨c, z, cL, lz, cz, wz, ez, e₃⟩ := get _ h₃
  have str : ∀ {S R : Finset Vec} {m w : Vec}, S ≠ R → S = {l, m} → R.card = 2 → S.card = 2 →
      l ∈ R → R = pencil L w → m ∈ L → (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ w)) →
      0 < sg C m * (m ⬝ᵥ w) := by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q => ne ?_))
    · intro h; have := sg_sq C m; simp [h] at this
    · refine eq_of_subset_of_card_le ?_ (by omega)
      rw [e, insert_subset_iff, singleton_subset_iff]
      exact ⟨lR, eR ▸ mem_pencil.2 ⟨mL, q⟩⟩
  have c₁ := (mem_dbl.1 (mem_filter.1 h₁).1).1
  have c₂ := (mem_dbl.1 (mem_filter.1 h₂).1).1
  have c₃ := (mem_dbl.1 (mem_filter.1 h₃).1).1
  have l₁ := (mem_filter.1 h₁).2
  have l₂ := (mem_filter.1 h₂).2
  have l₃ := (mem_filter.1 h₃).2
  have ay := str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az := str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx := str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz := str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx := str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy := str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p, q, r, nz, rel⟩ := dep (good.1 l hl) lx ly lz
  have ra : q * (sg C a * (a ⬝ᵥ y)) + r * (sg C a * (a ⬝ᵥ z)) = 0 := by
    linear_combination sg C a * rel a - sg C a * p * ax
  have rb : p * (sg C b * (b ⬝ᵥ x)) + r * (sg C b * (b ⬝ᵥ z)) = 0 := by
    linear_combination sg C b * rel b - sg C b * q * hby
  have rc : p * (sg C c * (c ⬝ᵥ x)) + q * (sg C c * (c ⬝ᵥ y)) = 0 := by
    linear_combination sg C c * rel c - sg C c * r * cz
  have two : ∀ {s t u v : ℝ}, 0 < u → 0 < v → s * u + t * v = 0 →
      (0 < s → t < 0) ∧ (s < 0 → 0 < t) ∧ (s = 0 → t = 0) := by
    intro s t u v hu hv h
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · by_contra n; nlinarith [mul_pos hs hu, mul_nonneg (not_lt.1 n) hv.le]
    · by_contra n; nlinarith [mul_pos (neg_pos.2 hs) hu, mul_nonneg (neg_nonneg.2 (not_lt.1 n)) hv.le]
    · subst hs; simpa [hv.ne'] using h
  have A := two ay az ra
  have B := two bx bz rb
  have D := two cx cy rc
  rcases lt_trichotomy p 0 with h | h | h
  · linarith [B.2.1 h, A.1 (D.2.1 h)]
  · simp [h, D.2.2 h, B.2.2 h] at nz
  · linarith [B.1 h, A.2.1 (D.1 h)]
lemma eight {L S : Finset Vec} (arr : Arrangement L) (hS : S ∈ vertices L) (c : S.card = 2) :
    8 ≤ ((T L).filter (S ∈ dbl L ·)).card := by
  have good := arr.good
  obtain ⟨_, x, x0, e⟩ := mem_vertices.1 hS
  obtain ⟨k, kL, kx⟩ : ∃ k ∈ L, k ⬝ᵥ x ≠ 0 := by
    by_contra n
    push Not at n
    have eq : S = L := by rw [e]; exact filter_true_of_mem n
    obtain ⟨l, hl⟩ := arr.nonempty
    have h : (vertices L).filter (l ∈ ·) ⊆ {S} := by
      intro R hR
      obtain ⟨n, y, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hR).1
      rw [mem_singleton]
      exact eq_of_subset_of_card_le (eq ▸ filter_subset _ _) (by omega)
    have := card_le_card h
    have := arr.four l hl
    simp at *; omega
  let F : Vec → Finset (Finset Vec) := fun y =>
    S.powerset.image fun R => (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
  have hF : ∀ y : Vec, y ≠ 0 → S = pencil L y →
      (F y).card = 4 ∧ F y ⊆ (T L).filter (S ∈ dbl L ·) := by
    intro y y0 ey
    constructor
    · rw [card_image_of_injOn, card_powerset, c]
      · rfl
      intro R hR Q hQ eq
      have key : ∀ R ∈ S.powerset, ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) ∩ S = R := by
        intro R hR
        ext j
        simp only [mem_inter, mem_union, mem_filter]
        constructor
        · rintro ⟨h | h, jS⟩
          · rw [ey, mem_pencil] at jS; linarith [h.2, jS.2]
          · exact h
        · exact fun h => ⟨Or.inr h, mem_powerset.1 hR h⟩
      rw [← key R hR, ← key Q hQ]
      exact congrArg (· ∩ S) eq
    · intro C hC
      obtain ⟨R, hR, rfl⟩ := mem_image.1 hC
      rw [mem_powerset] at hR
      have sub : (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R ⊆ L :=
        union_subset (filter_subset _ _) (hR.trans (ey ▸ filter_subset _ _))
      have d : S ∈ dbl L ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) := by
        refine mem_dbl.2 ⟨c, y, y0, ey, fun j hj => ?_⟩
        by_cases h : j ∈ (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
        · rw [sg_mem h]
          rcases mem_union.1 h with h | h
          · linarith [(mem_filter.1 h).2]
          · have := hR h; rw [ey, mem_pencil] at this; simp [this.2]
        · rw [sg_not h]
          have : ¬ 0 < j ⬝ᵥ y := fun q => h (mem_union_left _ (mem_filter.2 ⟨hj, q⟩))
          linarith
      exact mem_filter.2 ⟨dbl_tope good sub d, d⟩
  obtain ⟨a₁, b₁⟩ := hF x x0 e
  obtain ⟨a₂, b₂⟩ := hF (-x) (neg_ne_zero.2 x0) (by rw [e]; ext j; simp [mem_pencil])
  have dis : Disjoint (F x) (F (-x)) := by
    rw [disjoint_left]
    intro C h h'
    obtain ⟨R, hR, rfl⟩ := mem_image.1 h
    obtain ⟨Q, hQ, eq⟩ := mem_image.1 h'
    have kS : ∀ R ∈ S.powerset, k ∉ R := fun R hR h => by
      have := mem_powerset.1 hR h; rw [e, mem_pencil] at this; exact kx this.2
    have := congrArg (k ∈ ·) eq
    simp only [mem_union, mem_filter, kL, true_and, kS R hR, kS Q hQ, or_false, dotProduct_neg,
      eq_iff_iff] at this
    rcases lt_or_gt_of_ne kx with q | q
    · linarith [this.1 (by linarith)]
    · linarith [this.2 q]
  have := card_le_card (union_subset b₁ b₂)
  rw [card_union_of_disjoint dis, a₁, a₂] at this
  exact this
lemma sides {L : Finset Vec} (arr : Arrangement L) {l : Vec} (hl : l ∈ L) :
    ((T L).filter (fl · l ∈ T L)).card ≤ 4 * ((vertices L).filter (l ∈ ·)).card := by
  have ne : (L.erase l).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at n
    have e : L = {l} := n.resolve_left (ne_empty_of_mem hl)
    have h := arr.four l hl
    obtain ⟨S, hS⟩ := card_pos.1 (by omega : 0 < ((vertices L).filter (l ∈ ·)).card)
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hS).1
    have := card_le_card (filter_subset (fun k : Vec => k ⬝ᵥ x = 0) L)
    have c : L.card = 1 := by rw [e, card_singleton]
    change 2 ≤ (L.filter fun k : Vec => k ⬝ᵥ x = 0).card at n
    omega
  have h := line_topes ne (notMem_erase l L) (by rw [insert_erase hl]; exact arr.good)
  rw [← line_pts (notMem_erase l L), insert_erase hl] at h
  have sub : (T L).filter (fl · l ∈ T L) ⊆
      topes (L.erase l) (K l) ∪ (topes (L.erase l) (K l)).image (insert l) := by
    intro C hC
    obtain ⟨hC, hD⟩ := mem_filter.1 hC
    obtain ⟨s, x, hx⟩ := mem_T.1 hC
    obtain ⟨_, y, hy⟩ := mem_T.1 hD
    have Z : C.erase l ∈ topes (L.erase l) (K l) := by
      refine mem_topes.2 ⟨erase_subset_erase _ s,
        (sg (fl C l) l * (l ⬝ᵥ y)) • x + (sg C l * (l ⬝ᵥ x)) • y, ?_, fun k hk => ?_⟩
      · rw [mem_K, sg_fl]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · obtain ⟨kl, kL⟩ := mem_erase.1 hk
        rw [sg_congr (D := C) (by simp [kl])]
        have a := mul_pos (hy l hl) (hx k kL)
        have b := hy k kL
        rw [sg_fl_ne C kl] at b
        have b := mul_pos (hx l hl) b
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
    by_cases c : l ∈ C
    · exact mem_union_right _ (mem_image.2 ⟨_, Z, insert_erase c⟩)
    · rw [erase_eq_of_notMem c] at Z; exact mem_union_left _ Z
  have a := card_le_card sub
  have b := card_union_le (topes (L.erase l) (K l)) ((topes (L.erase l) (K l)).image (insert l))
  have c := card_image_le (s := topes (L.erase l) (K l)) (f := insert l)
  omega
noncomputable def send (L C : Finset Vec) (l : Vec) : ℕ :=
  if (walls L C).card = 3 ∧ deg L C l = 2 then 1 else 0
lemma handshake {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) :
    ∑ l ∈ walls L C, deg L C l = 2 * (dbl L C).card := by
  simp only [deg, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1
lemma nbrs {L C : Finset Vec} {l : Vec} (h : deg L C l = 2) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C := by
  obtain ⟨S, R, ne, e⟩ := card_eq_two.1 h
  have get : ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ m, l ≠ m ∧ S = {l, m} ∧ {l, m} ∈ dbl L C := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1
      (by rw [card_erase_of_mem lS, (mem_dbl.1 h).1] : (S.erase l).card = 1)
    have eS : S = {l, m} := by rw [← hm, insert_erase lS]
    exact ⟨m, (mem_erase.1 (hm ▸ mem_singleton_self m)).1.symm, eS, eS ▸ h⟩
  obtain ⟨m, lm, eS, hm⟩ := get S (by rw [e]; simp)
  obtain ⟨n, ln, eR, hn⟩ := get R (by rw [e]; simp)
  exact ⟨m, n, lm, ln, fun q => ne (by rw [eS, eR, q]), hm, hn⟩
lemma across {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) {l : Vec} (hl : l ∈ walls L C)
    (h : send L (fl C l) l = 1) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C ∧
      m ∈ walls L C ∧ n ∈ walls L C ∧ walls L (fl C l) = {l, m, n} := by
  have q : (walls L (fl C l)).card = 3 ∧ deg L (fl C l) l = 2 := by
    by_contra n; simp [send, n] at h
  obtain ⟨m, n, lm, ln, mn, hm, hn⟩ := nbrs (deg_fl L C l ▸ q.2)
  have hD := (mem_walls.1 hl).2
  refine ⟨m, n, lm, ln, mn, hm, hn, dbl_walls good hC hm (by simp), dbl_walls good hC hn (by simp),
    (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · have a := dbl_walls good hD (dbl_fl hm (by simp : l ∈ ({l, m} : Finset Vec)))
    have b := dbl_walls good hD (dbl_fl hn (by simp : l ∈ ({l, n} : Finset Vec)))
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1, card_eq_three.2 ⟨l, m, n, lm, ln, mn, rfl⟩]
lemma adjacent {L C : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L) (four : (walls L C).card = 4)
    {a c : Vec} (ha : a ∈ walls L C) (hc : c ∈ walls L C) (ac : a ≠ c)
    (sa : send L (fl C a) a = 1) (sc : send L (fl C c) c = 1) : {a, c} ∈ dbl L C := by
  by_contra no
  have cB : (((walls L C).erase a).erase c).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm, hc⟩), card_erase_of_mem ha, four]
  refine blocked (A := {a, c}) (B := ((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl => ?_) fun b hb => ?_
  · simp only [mem_insert, mem_singleton, mem_erase]; tauto
  · have go : ∀ {a c : Vec}, a ∈ walls L C → send L (fl C a) a = 1 → {a, c} ∉ dbl L C →
        ∀ l ∈ walls L (fl C a), l = a ∨ (l ≠ a ∧ l ≠ c ∧ l ∈ walls L C) := by
      intro a c ha sa no l hl
      obtain ⟨m, n, am, an, _, hm, hn, wm, wn, e⟩ := across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm, fun q => no (q ▸ hm), wm⟩
      · exact Or.inr ⟨an.symm, fun q => no (q ▸ hn), wn⟩
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha, fun l hl => (go ha sa no l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
    · refine ⟨hc, fun l hl => (go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
theorem cell {L C : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L) :
    (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14 ≤
      5 * (walls L C).card + ∑ l ∈ walls L C, send L C l := by
  have good := arr.good
  have three : 3 ≤ (walls L C).card := by
    by_contra n
    exact blocked (A := ∅) (B := walls L C) arr hC (by simp) (by omega) (fun _ h => Or.inr h)
      (by simp)
  have H := handshake good hC
  have dl : ∀ l ∈ walls L C, deg L C l ≤ 2 := fun l hl => deg_le good C (mem_walls.1 hl).1
  have recv : ∀ l, send L (fl C l) l ≤ if deg L C l = 2 then 1 else 0 := by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R := sum_le_sum (s := walls L C) fun l _ => recv l
  have E₁ : ∑ l ∈ walls L C, deg L C l ≤
      ∑ l ∈ walls L C, (1 + if deg L C l = 2 then 1 else 0) :=
    sum_le_sum fun l hl => by have := dl l hl; split_ifs <;> omega
  have E₂ : ∑ l ∈ walls L C, 2 * (if deg L C l = 2 then 1 else 0) ≤ ∑ l ∈ walls L C, deg L C l :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  have E₃ : ∑ l ∈ walls L C, (if deg L C l = 2 then 1 else 0) ≤ ∑ _l ∈ walls L C, 1 :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  rw [sum_add_distrib, ← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄ := sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri : (walls L C).card = 3
  · have s : ∑ l ∈ walls L C, send L C l = ∑ l ∈ walls L C, if deg L C l = 2 then 1 else 0 :=
      sum_congr rfl fun l _ => by simp [send, tri]
    have r : ∑ l ∈ walls L C, send L (fl C l) l = 0 := by
      refine sum_eq_zero fun l hl => ?_
      by_contra n
      have one : send L (fl C l) l = 1 := by
        have := recv l; split_ifs at this <;> omega
      obtain ⟨m, k, lm, lk, mk, _, _, wm, wk, e⟩ := across good hC hl one
      refine blocked (A := {l}) (B := (walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl, tri]) (fun j hj => ?_) fun a ha => ?_
      · simp only [mem_singleton, mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl, fun j hj => ?_⟩
        rw [e] at hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm, wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm, wk⟩)
    omega
  by_cases quad : (walls L C).card = 4
  · suffices (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l ≤ 6 by omega
    by_contra big
    have d4 : (dbl L C).card = 4 := by omega
    have card : ∑ l ∈ walls L C, send L (fl C l) l =
        ((walls L C).filter fun l => send L (fl C l) l = 1).card := by
      rw [card_filter]
      refine sum_congr rfl fun l _ => ?_
      have := recv l; split_ifs at * <;> omega
    obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.1
      (by omega : 2 < ((walls L C).filter fun l => send L (fl C l) l = 1).card)
    rw [mem_filter] at ha hb hc
    have hab := adjacent arr hC quad ha.1 hb.1 ab ha.2 hb.2
    have hac := adjacent arr hC quad ha.1 hc.1 ac ha.2 hc.2
    have hbc := adjacent arr hC quad hb.1 hc.1 bc hb.2 hc.2
    obtain ⟨S, hS, nS⟩ := exists_mem_notMem_of_card_lt_card
      (s := {{a, b}, {a, c}, {b, c}}) (t := dbl L C) (by
        have := card_le_three (a := ({a, b} : Finset Vec)) (b := {a, c}) (c := {b, c}); omega)
    simp only [mem_insert, mem_singleton, not_or] at nS
    have c2 := (mem_dbl.1 hS).1
    have full : ∀ {p q r : Vec}, p ∈ walls L C → q ≠ r → p ≠ q → p ≠ r → {p, q} ∈ dbl L C →
        {p, r} ∈ dbl L C → S ≠ {p, q} → S ≠ {p, r} → p ∉ S := by
      intro p q r hp qr pq pr h₁ h₂ n₁ n₂ pS
      have := dl p hp
      have : ({{p, q}, {p, r}, S} : Finset (Finset Vec)) ⊆ (dbl L C).filter (p ∈ ·) := by
        intro R hR
        simp only [mem_insert, mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> simp [*]
      have := card_le_card this
      rw [card_eq_three.2 ⟨_, _, _, fun h => ?_, n₁.symm, n₂.symm, rfl⟩] at this
      · unfold deg at *; omega
      · have : q ∈ ({p, r} : Finset Vec) := h ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        exact this.elim pq.symm qr
    have na := full ha.1 bc ab ac hab hac nS.1 nS.2.1
    have nb := full hb.1 ac ab.symm bc (pair_comm a b ▸ hab) hbc (pair_comm a b ▸ nS.1) nS.2.2
    have nc := full hc.1 ab ac.symm bc.symm (pair_comm a c ▸ hac) (pair_comm b c ▸ hbc)
      (pair_comm a c ▸ nS.2.1) (pair_comm b c ▸ nS.2.2)
    have sub : S ⊆ (((walls L C).erase a).erase b).erase c := by
      intro k hk
      simp only [mem_erase]
      exact ⟨fun e => nc (e ▸ hk), fun e => nb (e ▸ hk), fun e => na (e ▸ hk),
        dbl_walls good hC hS hk⟩
    have := card_le_card sub
    rw [card_erase_of_mem (by simp [mem_erase, ac.symm, bc.symm, hc.1]),
      card_erase_of_mem (by simp [mem_erase, ab.symm, hb.1]), card_erase_of_mem ha.1] at this
    omega
  omega
end Face
open Finset Face
open scoped Classical Matrix
theorem faceInequality : FaceInequality := by
  intro L arr
  have good := arr.good
  have loc := sum_le_sum fun C (hC : C ∈ T L) => cell arr hC
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at loc
  have swap : ∑ C ∈ T L, ∑ l ∈ walls L C, send L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, send L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩
  have E : (T L).card = _ := euler arr.nonempty good
  have W : ∑ C ∈ T L, (walls L C).card ≤ 4 * ∑ S ∈ vertices L, S.card := by
    calc _ = ∑ l ∈ L, ((T L).filter (fl · l ∈ T L)).card := by
          simp only [walls, card_filter]; exact sum_comm
      _ ≤ ∑ l ∈ L, 4 * ((vertices L).filter (l ∈ ·)).card := sum_le_sum fun l hl => sides arr hl
      _ = _ := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨_, x, _, rfl⟩ := mem_vertices.1 hS
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x ⊆ L from filter_subset _ _)]
  have D : 8 * ((vertices L).filter (·.card = 2)).card ≤ ∑ C ∈ T L, (dbl L C).card := by
    calc _ = ∑ S ∈ (vertices L).filter (·.card = 2), 8 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ (vertices L).filter (·.card = 2), ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum fun S hS => eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _ ≤ ∑ S ∈ vertices L, ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _ => ?_
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C ⊆ vertices L from filter_subset _ _)]
  have V : ∑ S ∈ vertices L, (S.card - 1) + (vertices L).card = ∑ S ∈ vertices L, S.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun S hS => Nat.sub_add_cancel (by have := (mem_vertices.1 hS).1; omega)
  have key : ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) =
      7 * (vertices L).card - 2 * ((∑ S ∈ vertices L, S.card : ℕ) : ℤ)
        - 2 * (((vertices L).filter (·.card = 2)).card : ℤ) := by
    rw [card_filter, card_eq_sum_ones]
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have := (mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key]
  omega
end XMGascaArr
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def Distinct (L : Finset Vec) : Prop :=
  ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
theorem zero_iff_cross {l m x : Vec} (ind : LinearIndependent ℝ ![l, m]) (nx : x ≠ 0)
    (hl : l ⬝ᵥ x = 0) (hm : m ⬝ᵥ x = 0) (k : Vec) : k ⬝ᵥ x = 0 ↔ k ⬝ᵥ (l ⨯₃ m) = 0 := by
  have nc := crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have z : x ⨯₃ (l ⨯₃ m) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm x m, hl, hm, zero_smul, zero_smul,
      sub_zero]
  have e := cross_cross_eq_smul_sub_smul' k x (l ⨯₃ m)
  rw [z, map_zero, dotProduct_comm x k] at e
  have e := (sub_eq_zero.mp e.symm)
  constructor <;> intro h <;> rw [h, zero_smul] at e
  · exact (smul_eq_zero.mp e).resolve_right nx
  · exact (smul_eq_zero.mp e.symm).resolve_right nc
theorem pencil_unique {L : Finset Vec} (dis : Distinct L) {x y l m : Vec} (nx : x ≠ 0)
    (ny : y ≠ 0) (ne : l ≠ m) (lx : l ∈ pencil L x) (mx : m ∈ pencil L x)
    (ly : l ∈ pencil L y) (my : m ∈ pencil L y) : pencil L x = pencil L y := by
  simp only [pencil, mem_filter] at lx mx ly my
  have ind := dis l lx.1 m mx.1 ne
  exact filter_congr fun k _ => (zero_iff_cross ind nx lx.2 mx.2 k).trans
    (zero_iff_cross ind ny ly.2 my.2 k).symm
theorem pencil_vertex {L : Finset Vec} {x : Vec} (nx : x ≠ 0) (two : 2 ≤ (pencil L x).card) :
    pencil L x ∈ vertices L :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), two, x, nx, rfl⟩
theorem joined {L : Finset Vec} (dis : Distinct L) {l m : Vec} (hl : l ∈ L) (hm : m ∈ L)
    (ne : l ≠ m) : ∃ S ∈ vertices L, l ∈ S ∧ m ∈ S := by
  have a : l ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hl, dot_self_cross l m⟩
  have b : m ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hm, dot_cross_self l m⟩
  exact ⟨_, pencil_vertex (crossProduct_ne_zero_iff_linearIndependent.mpr (dis l hl m hm ne))
    (one_lt_card.mpr ⟨l, a, m, b, ne⟩), a, b⟩
theorem pair_count {L : Finset Vec} (dis : Distinct L) :
    ∑ S ∈ vertices L, S.card * S.card ≤ L.card * L.card - L.card + ∑ S ∈ vertices L, S.card := by
  have d : (vertices L : Set (Finset Vec)).PairwiseDisjoint offDiag := by
    intro S hS T hT ne
    refine disjoint_left.mpr fun p ps pt => ne ?_
    obtain ⟨_, _, x, nx, rfl⟩ := mem_filter.mp hS
    obtain ⟨_, _, y, ny, rfl⟩ := mem_filter.mp hT
    rw [mem_offDiag] at ps pt
    exact XMGascaBudget.pencil_unique dis nx ny ps.2.2 ps.1 ps.2.1 pt.1 pt.2.1
  have sub : (vertices L).biUnion offDiag ⊆ L.offDiag := by
    intro p hp
    obtain ⟨S, hS, hp⟩ := mem_biUnion.mp hp
    have s := mem_powerset.mp (mem_filter.mp hS).1
    rw [mem_offDiag] at hp ⊢
    exact ⟨s hp.1, s hp.2.1, hp.2.2⟩
  have c := card_le_card sub
  rw [card_biUnion d, offDiag_card] at c
  have e : ∑ S ∈ vertices L, S.card * S.card =
      ∑ S ∈ vertices L, S.offDiag.card + ∑ S ∈ vertices L, S.card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S _ => by
      rw [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  omega
theorem weighted (face : FaceInequality) {L : Finset Vec} (dis : Distinct L)
    (big : 20 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 7) :
    ∑ S ∈ vertices L, penalty S.card + 14 + L.card ≤ L.card * L.card := by
  have size : ∀ S ∈ vertices L, 2 ≤ S.card ∧ S.card ≤ 7 := by
    intro S hS
    obtain ⟨_, two, x, nx, rfl⟩ := mem_filter.mp hS
    exact ⟨two, cap x nx⟩
  have arr : Arrangement L := by
    refine ⟨card_pos.mp (by omega), fun l hl => ?_, dis, fun l hl => ?_⟩
    · obtain ⟨m, hm, ne⟩ := exists_mem_ne (by omega : 1 < L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub : L.erase l ⊆ ((vertices L).filter fun S => l ∈ S).biUnion (·.erase l) := by
        intro m hm
        obtain ⟨ne, hm⟩ := mem_erase.mp hm
        obtain ⟨S, hS, ls, ms⟩ := joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hS, ls⟩, mem_erase.mpr ⟨ne, ms⟩⟩
      have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 6 fun S hS => by
        have := size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f := face L arr
  have e : 2 * ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) +
      ∑ S ∈ vertices L, (penalty S.card : ℤ) + ∑ S ∈ vertices L, (S.card : ℤ) =
      ∑ S ∈ vertices L, (S.card : ℤ) * S.card := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨lo, hi⟩ := size S hS
    generalize S.card = j at lo hi
    interval_cases j <;> norm_num [penalty, indicator]
  have p := pair_count dis
  have q := Nat.le_mul_self L.card
  zify [q] at p ⊢
  linarith only [p, e, f]
theorem indexed {ι : Type*} {I : Finset ι} {f : ι → Finset Vec} {V : Finset (Finset Vec)}
    (mem : ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j) :
    ∑ i ∈ I, penalty (f i).card ≤ ∑ S ∈ V, penalty S.card := by
  have e : ∑ i ∈ I, penalty (f i).card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card := by
    refine (sum_filter_of_ne fun i _ ne => ?_).symm
    by_contra lt
    have : (f i).card < 2 := not_le.mp lt
    generalize (f i).card = j at this ne
    interval_cases j <;> exact ne (by decide)
  have im : ∑ S ∈ (I.filter fun i => 2 ≤ (f i).card).image f, penalty S.card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card :=
    sum_image fun i hi j hj eq =>
      inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 eq
  rw [e, ← im]
  refine sum_le_sum_of_subset fun S hS => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
  exact mem i (mem_filter.mp hi).1 (mem_filter.mp hi).2
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
def nodeForm (p : Point) : Vec := ![p.1, p.2, 1]
def lineForm (u : Equation) : Vec := ![u.1, u.2.1, u.2.2]
theorem nodeForm_ne (p : Point) : nodeForm p ≠ 0 := fun h => one_ne_zero (congrFun h 2)
theorem nodeForm_inj : Function.Injective nodeForm := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)
theorem lineForm_node (u : Equation) (p : Point) : lineForm u ⬝ᵥ nodeForm p = 0 ↔ through u p := by
  simp [lineForm, nodeForm, through, add_assoc]
theorem nodes_distinct (A : Finset Point) : Distinct (A.image nodeForm) := by
  intro l hl m hm ne
  obtain ⟨p, _, rfl⟩ := mem_image.mp hl
  obtain ⟨q, _, rfl⟩ := mem_image.mp hm
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 : a * p.1 + b * q.1 = 0 := by simpa [nodeForm] using congrFun h 0
  have h1 : a * p.2 + b * q.2 = 0 := by simpa [nodeForm] using congrFun h 1
  have h2 : a + b = 0 := by simpa [nodeForm] using congrFun h 2
  have hb : b = -a := by linarith only [h2]
  subst hb
  have a0 : a = 0 := by
    by_contra na
    refine ne (congrArg nodeForm (Prod.ext ?_ ?_))
    · exact mul_left_cancel₀ na (by linarith only [h0])
    · exact mul_left_cancel₀ na (by linarith only [h1])
  simp [a0]
theorem node_pencil (A : Finset Point) (u : Equation) :
    pencil (A.image nodeForm) (lineForm u) = (lineSet A u).image nodeForm := by
  unfold pencil lineSet
  rw [filter_image]
  congr 1
  exact filter_congr fun p _ => by rw [dotProduct_comm, lineForm_node]
theorem incidence_budget_seven (face : FaceInequality) {A : Finset Point} (h : IsGC 7 A)
    (cap : Capped A 7) :
    2*(linesOf A 3).card + 7*(linesOf A 4).card + 13*(linesOf A 5).card +
      20*(linesOf A 6).card + 28*(linesOf A 7).card ≤ 623 := by
  have size : (A.image nodeForm).card = 36 := by
    rw [card_image_of_injective _ nodeForm_inj, h.1]
  have w := weighted face (nodes_distinct A) (by omega) (by
    intro x nx
    have ex : x = lineForm (x 0, x 1, x 2) := by
      ext i; fin_cases i <;> rfl
    rw [ex, node_pencil, card_image_of_injective _ nodeForm_inj]
    by_cases g : proper (x 0, x 1, x 2)
    · exact cap _ g
    · obtain ⟨a, b⟩ := not_or.mp g
      have a : x 0 = 0 := not_not.mp a
      have b : x 1 = 0 := not_not.mp b
      have c : x 2 ≠ 0 := fun c => nx (by ext i; fin_cases i <;> assumption)
      have em : lineSet A (x 0, x 1, x 2) = ∅ :=
        filter_eq_empty_iff.mpr fun p _ t => c (by simpa [through, a, b] using t)
      rw [em]; decide)
  have i := indexed (I := traces A) (f := fun l => l.image nodeForm) (V := vertices (A.image nodeForm))
    (fun l hl two => by
      obtain ⟨u, g, rfl⟩ := trace_mem.mp hl
      rw [← node_pencil] at two ⊢
      refine pencil_vertex (fun z => ?_) two
      rcases g with g | g
      · exact g (congrFun z 0)
      · exact g (congrFun z 1))
    (fun l _ m _ _ e => image_injective nodeForm_inj e)
  simp only [card_image_of_injective _ nodeForm_inj] at i
  rw [sum_penalty] at i
  change 4*(linesOf A 3).card + 14*(linesOf A 4).card + 26*(linesOf A 5).card +
    40*(linesOf A 6).card + 56*(linesOf A 7).card ≤ _ at i
  rw [size] at w
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end
end


/- === inlined module: W24ESat === -/
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem line_dvd_zeros {u : Equation} (hu : proper u) {d : ℕ} {F : Curve}
    (dF : F.totalDegree ≤ d) {R : Finset Point} (size : d < R.card) (on : ∀ p ∈ R, through u p)
    (zero : ∀ p ∈ R, valAt p F = 0) : form u ∣ F := by
  obtain ⟨R',sub,size'⟩ := exists_subset_card_eq (show d+1 ≤ R.card from size)
  replace on : ∀ p ∈ R', through u p := fun p hp => on p (sub hp)
  replace zero : ∀ p ∈ R', valAt p F = 0 := fun p hp => zero p (sub hp)
  clear sub size
  cases d with
  | zero =>
    have e := (totalDegree_eq_zero_iff_eq_C (p := F)).mp (by omega)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < R'.card by omega)
    have z := zero p hp
    rw [e] at z ⊢
    have : coeff 0 F = 0 := by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d =>
  have sep (x) (hx : x ∈ R') : CanSep (d+1) R' x := by
    choose! l dl zl nl using fun q (hq : q ≠ x) => line_separates_two hq
    refine ⟨∏ q ∈ R'.erase x, l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a := sum_le_sum (s := R'.erase x) (fun q hq => dl q (mem_erase.mp hq).1)
      rw [sum_const,card_erase_of_mem hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq => nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
  have sur : Function.Surjective (samples R' (d+1)) := fun g => interpolate_users g fun x _ => sep x x.2
  have rk := LinearMap.finrank_range_add_finrank_ker (samples R' (d+1))
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size',
    dim_space] at rk
  let g : DSpace d →ₗ[ℝ] ↥(LinearMap.ker (samples R' (d+1))) :=
    LinearMap.codRestrict _ ((mulBy (form u) d).codRestrict (DSpace (d+1)) fun v =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (form_degree u) (deg_mem v)).trans (by omega)))) (fun v => mem_I.mpr fun p hp => by
        change valAt p (form u * v.val) = 0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj : Function.Injective g := fun a b e => mulBy_inj (form_ne_zero hu) d
    (congrArg (fun w : ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) e)
  have dim : finrank ℝ (DSpace d) = finrank ℝ ↥(LinearMap.ker (samples R' (d+1))) := by
    rw [dim_space]
    have e : (d+1+2)*(d+1+1) = (d+2)*(d+1) + 2*(d+2) := by ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)] at rk
    omega
  let z : ↥(LinearMap.ker (samples R' (d+1))) :=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w : ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) hv).symm⟩

namespace Saturated

variable {A R l m : Finset Point} {S : Point → Finset (Finset Point)}
  {u : Finset Point → Equation} {F Q G : Curve}

theorem common_dvd {d : ℕ} (nF : F ≠ 0) (dF : F.totalDegree + d ≤ 6)
    (zF : ∀ p ∈ R, valAt p F = 0) (dQ : Q.totalDegree ≤ 6)
    (zQ : ∀ p ∈ R, valAt p Q = 0) (nd : ¬ F ∣ Q)
    (rank : finrank ℝ (I R 6) = (d+2)*(d+1)/2 + 1)
    (g : G ∣ F) (h : G ∣ Q) {P : Curve} (dP : P.totalDegree ≤ 6)
    (zP : ∀ p ∈ R, valAt p P = 0) : G ∣ P := by
  let f : (DSpace d × ℝ) →ₗ[ℝ] ↥(I R 6) :=
    { toFun := fun v => ⟨⟨F * v.1.val + C v.2 * Q, by
        rw [mem_restrictTotalDegree]
        exact (totalDegree_add ..).trans (max_le
          ((totalDegree_mul ..).trans ((Nat.add_le_add_left (deg_mem v.1) _).trans dF))
          ((totalDegree_mul ..).trans (by simpa using dQ)))⟩,
        mem_I.mpr (by
          intro p hp
          change valAt p (F * v.1.val + C v.2 * Q) = 0
          rw [map_add,map_mul,map_mul,zF p hp,zQ p hp,zero_mul,mul_zero,zero_add])⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        apply Subtype.ext
        change F * (v.1.val+w.1.val) + C (v.2+w.2) * Q =
          F * v.1.val + C v.2 * Q + (F * w.1.val + C w.2 * Q)
        rw [map_add]
        ring
      map_smul' := by
        intro a v
        apply Subtype.ext
        apply Subtype.ext
        change F * (a • v.1.val) + C (a*v.2) * Q = a • (F * v.1.val + C v.2 * Q)
        rw [map_mul,mul_smul_comm,smul_add,mul_assoc (C a),MvPolynomial.C_mul'] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have z : F * v.1.val + C v.2 * Q = 0 := congrArg (fun z : ↥(I R 6) => z.val.val) hv
    have b : v.2 = 0 := by
      by_contra h
      apply nd
      have a : F ∣ C v.2 * Q := by
        rw [eq_neg_of_add_eq_zero_right z]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      have c := dvd_mul_of_dvd_right a (C (v.2)⁻¹)
      rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul] at c
    rw [b,map_zero,zero_mul,add_zero] at z
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nF)) b
  have dim : finrank ℝ (DSpace d × ℝ) = finrank ℝ (I R 6) := by
    rw [finrank_prod,dim_space,Module.finrank_self,rank]
  let a : ↥(I R 6) := ⟨⟨P,(mem_restrictTotalDegree _ _ _).mpr dP⟩,mem_I.mpr zP⟩
  obtain ⟨v,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj a
  have w : F * v.1.val + C v.2 * Q = P := congrArg (fun z : ↥(I R 6) => z.val.val) e
  rw [← w]
  exact dvd_add (dvd_mul_of_dvd_left g _) (dvd_mul_of_dvd_right h _)

theorem no_common (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (sl : l.card = 6) (sat : (users A S l).card = 7)
    {W : Finset (Finset Point)} (lw : l ∈ W) (size : 3 ≤ W.card)
    (all : ∀ x ∈ users A S l, W ⊆ S x) : False := by
  obtain ⟨T,_,_,k,_,n⟩ := excess_union h cov (by omega) (by omega) lw (by omega) all
    (by omega) (by rw [sl,sat]; decide)
  have t : T.card = 3 ∨ T.card = 4 := by omega
  rcases t with e | e <;> rw [e,sat] at n <;> revert n <;> decide

theorem ranks (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (hl : IsLine A l) (sl : l.card = 6) (sat : (users A S l).card = 7) :
    let R := A \ (l ∪ users A S l)
    finrank ℝ (I R 3) = 0 ∧ finrank ℝ (I R 4) = 1 ∧ finrank ℝ (I R 5) = 3 := by
  intro R
  obtain ⟨a,b,bd,up,top,sum,six,poly,fac⟩ := users_growth h S cov hl (card_pos.mp (by omega))
  rcases BinaryGrowth.boundary_sextic _ bd up (top.trans sl)
    (by rw [sum 6,six,sat]) poly with p | ⟨g,dg,dv⟩
  · rw [sum 3,sum 4,sum 5] at p
    exact p
  · obtain ⟨W,c,lW,co⟩ := fac g dv
    exact (no_common h cov sl sat lW (by omega) co).elim

theorem residual (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (hl : IsLine A l) (sl : l.card = 6) (sat : (users A S l).card = 7) :
    let R := A \ (l ∪ users A S l)
    R.card = 23 ∧ ∃ F : Curve, F ≠ 0 ∧ F.totalDegree = 4 ∧ ∀ p ∈ R, valAt p F = 0 := by
  intro R
  have z := ranks h cov hl sl sat
  have a : l ∪ users A S l ⊆ A := union_subset hl.sub (filter_subset _ _)
  have b : Disjoint l (users A S l) := by
    rw [disjoint_left]
    intro x xl xu
    obtain ⟨xA,lx⟩ := mem_filter.mp xu
    have t : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l,lx,xl⟩
    rw [(cov x xA).2.2] at t
    exact (notMem_erase _ _) t
  constructor
  · unfold R
    rw [card_sdiff_of_subset a,card_union_of_disjoint b,h.1,sl,sat]
  have p : 0 < finrank ℝ (I R 4) := by rw [z.2.1]; decide
  let _ : Nontrivial ↥(I R 4) := (finrank_pos_iff (R := ℝ) (M := ↥(I R 4))).mp p
  obtain ⟨f,nf⟩ := exists_ne (0 : ↥(I R 4))
  have nz : f.val.val ≠ 0 := fun hz => nf (Subtype.ext (Subtype.ext hz))
  refine ⟨f.val.val,nz,?_,mem_I.mp f.2⟩
  have ub := deg_mem f.val
  by_contra ne
  let g : ↥(I R 3) := ⟨⟨f.val.val,(mem_restrictTotalDegree _ _ _).mpr (by omega)⟩,
    mem_I.mpr (mem_I.mp f.2)⟩
  have sub : Subsingleton ↥(I R 3) := (finrank_zero_iff (R := ℝ) (M := ↥(I R 3))).mp z.1
  exact nz (congrArg (fun a : ↥(I R 3) => a.val.val) (sub.elim g 0))

theorem large_factor {T : Finset (Finset Point)} {d : ℕ}
    (hu : Eqs A u) (lines : ∀ m ∈ T, IsLine A m) (ra : R ⊆ A)
    (cover : R ⊆ T.biUnion id) (sz : T.card * d < R.card)
    (dF : F.totalDegree ≤ d) (zF : ∀ p ∈ R, valAt p F = 0) :
    ∃ m ∈ T, form (u m) ∣ F := by
  by_contra! none
  have small (m) (hm : m ∈ T) : (m ∩ R).card ≤ d := by
    by_contra! big
    refine none m hm (line_dvd_zeros (hu m (lines m hm)).1 dF big ?_ ?_)
    · intro p hp
      exact (form_through ..).mp ((hu.mem (lines m hm) (ra (mem_inter.mp hp).2)).mpr (mem_inter.mp hp).1)
    exact fun p hp => zF p (mem_inter.mp hp).2
  have s : R ⊆ T.biUnion fun m => m ∩ R := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp (cover hp)
    exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨pm,hp⟩⟩
  exact (not_le_of_gt sz) ((card_le_card s).trans (card_biUnion_le_card_mul _ _ _ small))

theorem vanishing {x : Point} (cov : ∀ y ∈ A, IsCover A y (S y))
    (hx : x ∈ users A S l) :
    (A \ (l ∪ users A S l)) ⊆ ((S x).erase l).biUnion id := by
  intro p hp
  obtain ⟨pa,pn⟩ := mem_sdiff.mp hp
  have ne : p ≠ x := fun e => pn (mem_union_right _ (e.symm ▸ hx))
  have py : p ∈ (S x).biUnion id := by
    rw [(cov x (mem_filter.mp hx).1).2.2]
    exact mem_erase.mpr ⟨ne,pa⟩
  obtain ⟨m,hm,pm⟩ := mem_biUnion.mp py
  have ml : m ≠ l := fun e => pn (mem_union_left _ (e ▸ (show p ∈ m from pm)))
  exact mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ml,hm⟩,pm⟩

theorem criterion (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l)
    (sl : l.card = 6) (sat : (users A S l).card = 7)
    (hu : Eqs A u) {x : Point} (hx : x ∈ users A S l)
    (nF : F ≠ 0) (dF : F.totalDegree = 4)
    (zF : ∀ p ∈ A \ (l ∪ users A S l), valAt p F = 0)
    (big : ∃ m ∈ (S x).erase l, form (u m) ∣ F) :
    F ∣ lp u ((S x).erase l) := by
  by_contra nd
  let R := A \ (l ∪ users A S l)
  let T := (S x).erase l
  have ra : R ⊆ A := sdiff_subset
  have nr : R.card = 23 := (residual h cov hl sl sat).1
  have cover : R ⊆ T.biUnion id := vanishing cov hx
  have lines (m) (hm : m ∈ T) := (cov x (mem_filter.mp hx).1).2.1 m (mem_erase.mp hm).2
  have deg (y) (hy : y ∈ users A S l) : (lp u ((S y).erase l)).totalDegree ≤ 6 := by
    have sy := cov y (mem_filter.mp hy).1
    have g (m) (hm : m ∈ (S y).erase l) := (hu m (sy.2.1 m (mem_erase.mp hm).2)).1
    rw [show (lp u ((S y).erase l)).totalDegree = _ from partner_product g,
      card_erase_of_mem (mem_filter.mp hy).2,sy.1]
  have van (y) (hy : y ∈ users A S l) (p) (hp : p ∈ R) :
      valAt p (lp u ((S y).erase l)) = 0 := by
    exact (hu.zero (fun m hm => (cov y (mem_filter.mp hy).1).2.1 m (mem_erase.mp hm).2)
      (ra hp)).mpr (vanishing cov hy hp)
  have rk : finrank ℝ (I R 6) = 7 := (user_ranks_general h cov hl).1.trans sat
  have co (m) (hm : m ∈ T) (dvd : form (u m) ∣ F) (y) (hy : y ∈ users A S l) :
      m ∈ S y := by
    have d : form (u m) ∣ lp u ((S y).erase l) :=
      common_dvd (d := 2) nF (by omega) zF (deg x hx) (van x hx) nd rk dvd
        (dvd_prod_of_mem _ hm) (deg y hy) (van y hy)
    exact mem_of_mem_erase (hu.dvd
      (fun k h => (cov y (mem_filter.mp hy).1).2.1 k (mem_erase.mp h).2) (lines m hm) d)
  obtain ⟨m,hm,dm⟩ := big
  obtain ⟨P,hP⟩ := (show form (u m) ∣ F from dm)
  have dP : P.totalDegree ≤ 3 := by
    have nz : P ≠ 0 := fun e => nF (by rw [hP,e,mul_zero])
    have pr := (hu m (lines m hm)).1
    rw [hP,totalDegree_mul_of_isDomain (form_ne_zero pr) nz,form_deg pr] at dF
    omega
  have zm (p) (hp : p ∈ R \ m) : valAt p P = 0 := by
    obtain ⟨pr,pn⟩ := mem_sdiff.mp hp
    have a := zF p pr
    rw [hP,map_mul,mul_eq_zero,hu.mem (lines m hm) (ra pr)] at a
    exact a.resolve_left pn
  have c : R \ m ⊆ (T.erase m).biUnion id := by
    intro p hp
    obtain ⟨pr,pn⟩ := mem_sdiff.mp hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (cover pr)
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => pn (e ▸ (show p ∈ t from pt)),ht⟩,pt⟩
  have sz : (T.erase m).card * 3 < (R \ m).card := by
    have := (lines m hm).le cap
    have e := card_le_card (inter_subset_left (s₁ := m) (s₂ := R))
    rw [card_erase_of_mem hm,show T.card = 6 by
      unfold T
      rw [card_erase_of_mem (mem_filter.mp hx).2,(cov x (mem_filter.mp hx).1).1],card_sdiff]
    omega
  obtain ⟨k,hk,dk⟩ := large_factor hu (fun q h => lines q (mem_erase.mp h).2)
    (sdiff_subset.trans ra) c sz dP zm
  obtain ⟨km,kt⟩ := mem_erase.mp hk
  have kl := (mem_erase.mp kt).1
  have ml := (mem_erase.mp hm).1
  have dk' : form (u k) ∣ F := by rw [hP]; exact dvd_mul_of_dvd_right dk _
  refine no_common h cov sl sat (W := {k,m,l}) (by simp) (by simp [km,kl,ml]) ?_
  intro y hy t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact co _ kt dk' y hy
  · exact co _ hm dm y hy
  · exact (mem_filter.mp hy).2

theorem high_dvd (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l)
    (sl : l.card = 6) (sat : (users A S l).card = 7)
    (hu : Eqs A u) {x : Point} (hx : x ∈ users A S l)
    (nF : F ≠ 0) (dF : F.totalDegree = 4)
    (zF : ∀ p ∈ A \ (l ∪ users A S l), valAt p F = 0)
    (big : ∃ m ∈ (S x).erase l, 5 ≤ (m ∩ (A \ (l ∪ users A S l))).card) :
    F ∣ lp u ((S x).erase l) := by
  obtain ⟨m,hm,c⟩ := big
  have line := (cov x (mem_filter.mp hx).1).2.1 m (mem_erase.mp hm).2
  refine criterion h cap cov hl sl sat hu hx nF dF zF ⟨m,hm,?_⟩
  refine line_dvd_zeros (hu m line).1 dF.le (show 4 < _ from c) ?_
    (fun p hp => zF p (mem_inter.mp hp).2)
  intro p hp
  have a := (mem_sdiff.mp (mem_inter.mp hp).2).1
  exact (form_through ..).mp ((hu.mem line a).mpr (mem_inter.mp hp).1)

theorem high_pair (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l)
    (sl : l.card = 6) (sat : (users A S l).card = 7) :
    (∃ x ∈ users A S l, ∃ m ∈ (S x).erase l, 5 ≤ (m ∩ (A \ (l ∪ users A S l))).card) →
    ∃ H : Finset (Finset Point), H.card = 5 ∧ l ∈ H ∧
       (∀ x ∈ users A S l, (∃ m ∈ (S x).erase l,
          5 ≤ (m ∩ (A \ (l ∪ users A S l))).card) → H ⊆ S x) ∧
       (A \ H.biUnion id) ⊆ users A S l := by
  obtain ⟨_,F,nF,dF,zF⟩ := residual h cov hl sl sat
  obtain ⟨u,hu⟩ := eqs_exist A
  intro yes
  obtain ⟨x,hx,big⟩ := yes
  have f := high_dvd h cap cov hl sl sat hu hx nF dF zF big
  have lines (m) (hm : m ∈ (S x).erase l) := (cov x (mem_filter.mp hx).1).2.1 m (mem_erase.mp hm).2
  obtain ⟨G,sg,cg,eq,dv⟩ := hu.split lines f
  have no : l ∉ G := fun hl => notMem_erase _ _ (sg hl)
  refine ⟨insert l G,by rw [card_insert_of_notMem no,cg,dF],mem_insert_self ..,?_,?_⟩
  · intro y hy hyb
    have d := high_dvd h cap cov hl sl sat hu hy nF dF zF hyb
    refine insert_subset (mem_filter.mp hy).2 ?_
    intro m hm
    exact mem_of_mem_erase (hu.dvd
      (fun k hk => (cov y (mem_filter.mp hy).1).2.1 k (mem_erase.mp hk).2)
      (lines m (sg hm)) ((dv m hm).trans d))
  · intro y hy
    obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
    by_contra yu
    have ny : y ∉ l := fun yl => yn (mem_biUnion.mpr ⟨l,mem_insert_self ..,yl⟩)
    have yg := (eq y ya).mp (zF y (mem_sdiff.mpr ⟨ya,by simp [ny,yu]⟩))
    exact yn (biUnion_subset_biUnion_of_subset_left id (subset_insert l G) yg)

end Saturated
end
end OMA.S_g_gasca_maeztu_7
end


/- === inlined module: W24ESpread === -/
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
namespace Saturated
abbrev Line := Finset Point
abbrev Lines := Finset Line
variable {A l : Line} {S : Point → Lines} {x y : Point}

def high (A : Line) (S : Point → Lines) (l : Line) (x : Point) : Prop :=
  ∃ m ∈ (S x).erase l, 5 ≤ (m ∩ (A \ (l ∪ users A S l))).card

def regular (S : Point → Lines) (x : Point) : Prop :=
  (∀ W ⊆ S x, W.card = 5 → (W.biUnion id).card ≤ 29) ∧
  (∀ W ⊆ S x, W.card = 6 → (W.biUnion id).card ≤ 32)

theorem high_unique (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l)
    (sl : l.card = 6) (sat : (users A S l).card = 7)
    (hx : x ∈ users A S l) (rx : regular S x) (bx : high A S l x)
    (hy : y ∈ users A S l) (by' : high A S l y) : x = y := by
  obtain ⟨H,sz,_,co,_⟩ := high_pair h cap cov hl sl sat ⟨x,hx,bx⟩
  let U := A.filter fun z => H ⊆ S z
  have xu : x ∈ U := mem_filter.mpr ⟨(mem_filter.mp hx).1,co x hx bx⟩
  have yu : y ∈ U := mem_filter.mpr ⟨(mem_filter.mp hy).1,co y hy by'⟩
  by_contra xy
  have big := one_lt_card.mpr ⟨x,xu,y,yu,xy⟩
  obtain ⟨E,s,c,m,e,_⟩ := fixed_union h cov (W := H) (by omega) ⟨x,xu⟩
    (by rw [sz]; unfold U at big; simp only [tri]; omega)
  have le := card_le_card s
  have xe : x ∈ A \ E.biUnion id := by rw [← e]; exact xu
  have sub := (m.off_users h cov (by omega)).2 x xe
  have n := m.2
  rcases (show E.card = 5 ∨ E.card = 6 by omega) with e | e
  · have := rx.1 E sub e
    rw [e] at n
    simp only [tri] at n
    omega
  · have := rx.2 E sub e
    rw [e] at n
    simp only [tri] at n
    omega

theorem residual_spread (h : IsGC 7 A)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l)
    (sl : l.card = 6) (sat : (users A S l).card = 7)
    (hx : x ∈ users A S l) (low : ¬ high A S l x) :
    let R := A \ (l ∪ users A S l)
    let T := (S x).erase l
    (∀ m ∈ T, 3 ≤ (m ∩ R).card ∧ (m ∩ R).card ≤ 4) ∧
    (T.filter fun m => (m ∩ R).card ≤ 3).card ≤ 1 ∧
    (T.filter fun m => m.card = 3).card ≤ 1 := by
  intro R T
  have sz : R.card = 23 := (residual h cov hl sl sat).1
  have nt : T.card = 6 := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mp hx).2,(cov x (mem_filter.mp hx).1).1]
  have lo (m) (hm : m ∈ T) : (m ∩ R).card ≤ 4 :=
    Nat.le_of_not_gt (fun b => low ⟨m,hm,b⟩)
  have s : R ⊆ T.biUnion fun m => m ∩ R := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp (vanishing cov hx hp)
    exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨pm,hp⟩⟩
  have d : 23 ≤ ∑ m ∈ T, (m ∩ R).card := by
    rw [← sz]
    exact (card_le_card s).trans card_biUnion_le
  have one : (T.filter fun m => (m ∩ R).card ≤ 3).card ≤ 1 := by
    have a (m) (hm : m ∈ T) :
        (m ∩ R).card + (if (m ∩ R).card ≤ 3 then 1 else 0) ≤ 4 := by
      have := lo m hm
      split <;> omega
    have b := sum_le_sum a
    simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,nt] at b
    omega
  refine ⟨fun m hm => ⟨?_,lo m hm⟩,one,?_⟩
  · have b := sum_le_sum (s := T.erase m) (fun t ht => lo t (mem_erase.mp ht).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hm,nt] at b
    rw [← add_sum_erase _ _ hm] at d
    omega
  · refine (card_le_card ?_).trans one
    intro m hm
    obtain ⟨a,b⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨a,(card_le_card inter_subset_left).trans b.le⟩

theorem double_unique (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l)
    (sl : l.card = 6) (sat : (users A S l).card = 7) :
    ((users A S l).filter fun x => regular S x ∧
      2 ≤ ((S x).filter fun m => m.card = 3).card).card ≤ 1 := by
  have key (z : Point) (hz : z ∈ users A S l)
      (c : 2 ≤ ((S z).filter fun m => m.card = 3).card) : high A S l z := by
    by_contra low
    have d := (residual_spread h cov hl sl sat hz low).2.2
    have e : ((S z).erase l).filter (fun m => m.card = 3) =
        (S z).filter (fun m => m.card = 3) := by
      ext m
      simp only [mem_filter,mem_erase]
      exact ⟨fun t => ⟨t.1.2,t.2⟩,fun t => ⟨⟨fun eq => by rw [eq,sl] at t; omega,t.1⟩,t.2⟩⟩
    rw [e] at d
    omega
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨xu,rx,bx⟩ := mem_filter.mp hx
  obtain ⟨yu,_,by'⟩ := mem_filter.mp hy
  exact high_unique h cap cov hl sl sat xu rx (key x xu bx) yu (key y yu by')


end Saturated
end
end OMA.S_g_gasca_maeztu_7
end


/- === inlined module: W24ACharge === -/

/-!
A charge estimate for any subset in the common part of all maximal
five-line unions. The row accounting only uses five-line bounds on
members of that subset. The line estimates can use the full arrangement.
-/
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
namespace ClusterCharge

abbrev F := Finset Point
abbrev D := Finset F
variable {X : F} {R : F} {S : Point → D} {x : Point} {l : F}

structure Data (X : F) (R : F) (S : Point → D) : Prop where
  gc : IsGC 7 X
  cap : ∀ l, IsLine X l → l.card ≤ 7
  three : ∀ W : D, (∀ l ∈ W, IsLine X l) → W.card = 3 → (W.biUnion id).card ≤ 20
  four : ∀ W : D, (∀ l ∈ W, IsLine X l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25
  sub : R ⊆ X
  cov : ∀ x ∈ X, IsCover X x (S x)
  core : ∀ W : D, (∀ l ∈ W, IsLine X l) → W.card = 5 → (W.biUnion id).card = 30 → R ⊆ W.biUnion id

theorem Data.not_max (h : Data X R S) {T : D} (mt : MaxUnion X T)
    (size : T.card = 3 ∨ T.card = 4) : False := by
  have top := mt.2
  rcases size with e|e
  · have := h.three _ mt.1 e
    rw [e] at top
    simp only [tri] at top
    omega
  · have := h.four _ mt.1 e.le
    rw [e] at top
    simp only [tri] at top
    omega

theorem Data.lim (h : Data X R S) (l : F) (hl : IsLine X l) :
    (users X S l).card ≤
      if l.card = 7 then 11 else if l.card = 6 then 7 else if l.card = 5 then 6
      else if l.card = 4 then 3 else if l.card = 3 then 3 else 1 := by
  have c := h.cap _ hl
  by_cases a : l.card = 7
  · rw [if_pos a]
    by_contra! b
    rcases seven_caps h.gc (fun u p => h.cap _ ⟨u,p,rfl⟩) h.cov hl a (by omega) with
      ⟨W,_,e,m,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
    · exact h.not_max m (.inl e)
    · omega
    · omega
  by_cases short : l.card ≤ 2
  · have := two_cap h.gc h.cov hl short
    split_ifs <;> omega
  by_contra! big
  have ex : BinaryGrowth.Excess l.card (users X S l).card := by
    unfold BinaryGrowth.Excess
    split_ifs at big <;> omega
  obtain ⟨W,lw,m,n,_,u⟩ := short_caps h.gc h.cov hl (by omega) ex
  have lo : 5 ≤ W.card := by
    by_contra! low
    exact h.not_max m (by omega)
  by_cases f : W.card = 5
  · have a4 := h.four (W.erase l) (fun t ht => m.1 t (mem_of_mem_erase ht))
      (by rw [card_erase_of_mem lw,f])
    have a5 := m.2
    rw [f] at a5 u
    simp only [tri] at a5 u
    have v := card_union_le l ((W.erase l).biUnion id)
    change (id l ∪ _).card ≤ _ at v
    rw [← biUnion_insert,insert_erase lw] at v
    split_ifs at big <;> omega
  have f6 : W.card = 6 := by omega
  rw [f6] at u
  simp only [tri] at u
  split_ifs at big <;> omega

theorem Data.lim5 (h : Data X R S) (hl : IsLine X l) (ls : l.card = 5)
    (hy : x ∈ users R S l) : (users X S l).card ≤ 4 := by
  by_contra! big
  obtain ⟨W,_,m,n,e,_⟩ := short_caps h.gc h.cov hl (by omega) (by unfold BinaryGrowth.Excess; omega)
  have f : W.card = 5 := by
    by_contra no
    exact h.not_max m (by omega)
  have a := m.2
  rw [f] at a
  simp only [tri] at a
  obtain ⟨hz,b⟩ := mem_filter.mp hy
  have xx : x ∈ users X S l := mem_filter.mpr ⟨h.sub hz,b⟩
  rw [e] at xx
  exact (mem_sdiff.mp xx).2 (h.core W m.1 f (by omega) hz)

variable (h : Data X R S)
include h

theorem sub : R ⊆ X := h.sub

theorem fiveBound (hx : x ∈ R) {W : D} (ws : W ⊆ S x) (sz : W.card = 5) :
    (W.biUnion id).card ≤ 29 := by
  have cov := h.cov x (sub h hx)
  have ls : ∀ l ∈ W, IsLine X l := fun l hl => cov.2.1 l (ws hl)
  have b := union_lines_capacity h.gc (by omega : W.card ≤ 7) ls
  rw [sz] at b
  simp only [tri] at b
  by_contra! big
  have eq := h.core W ls sz (by omega) hx
  have hit := biUnion_subset_biUnion_of_subset_left id ws eq
  rw [cov.2.2] at hit
  exact notMem_erase _ _ hit

omit h in
theorem remBound {T W : D} (sw : W ⊆ T) {k : ℕ} (sm : ∀ l ∈ W, l.card ≤ k) :
    (T.biUnion id).card ≤ W.card * k + ((T \ W).biUnion id).card := by
  have c := (card_biUnion_le (s := W) (t := id)).trans (sum_le_sum sm)
  rw [sum_const, smul_eq_mul] at c
  calc
    _ = (W.biUnion id ∪ (T \ W).biUnion id).card := by
      rw [← union_biUnion, union_sdiff_of_subset sw]
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right c _)

def Special (T : D) : Prop := ∃ W ⊆ T, W.card = 6 ∧ (W.biUnion id).card = 33

theorem sixBound (hx : x ∈ R) {W : D} (ws : W ⊆ S x)
    (sz : W.card = 6) (big : (W.biUnion id).card = 33) :
    (∀ l ∈ W, 4 ≤ l.card) ∧ (W.filter fun l => l.card = 4).card ≤ 2 := by
  constructor
  · intro l hl
    have m := fiveBound h hx ((erase_subset l W).trans ws) (by rw [card_erase_of_mem hl,sz])
    have b := card_union_le l ((W.erase l).biUnion id)
    have e : (W.biUnion id).card = (l ∪ (W.erase l).biUnion id).card := by
      change _ = (id l ∪ (W.erase l).biUnion id).card
      rw [← biUnion_insert,insert_erase hl]
    omega
  · by_contra! many
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
    have st := ts.trans (filter_subset _ W)
    have a := remBound st (k := 4) (fun l hl => le_of_eq (mem_filter.mp (ts hl)).2)
    have b := h.three (W \ T) (fun l hl => (h.cov x (sub h hx)).2.1 l (ws (mem_sdiff.mp hl).1))
      (by rw [card_sdiff_of_subset st,sz,tc])
    omega

theorem smallThree (hl : IsLine X l) (sz : l.card = 3) :
    (users R S l).card ≤ 1 := by
  by_contra! many
  have su : users R S l ⊆ users X S l :=
    fun _ hy => mem_filter.mpr ⟨sub h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have b := card_le_card su
  obtain ⟨W,lw,m,n,e,_⟩ := short_caps h.gc h.cov hl (by omega) (by unfold BinaryGrowth.Excess; omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (users R S l).card by omega)
  have yy := su hy
  rw [e] at yy
  have w6 : W.card = 6 := by omega
  have sw := (m.off_users h.gc h.cov (by omega)).2 y yy
  have big := m.2
  rw [w6] at big
  simp only [tri] at big
  have lo := (sixBound h (mem_filter.mp hy).1 sw w6 (by omega)).1 l lw
  omega

theorem regular (hx : x ∈ R) (reg : ¬ Special (S x)) (hl : l ∈ S x) :
    3 ≤ l.card ∧ (l.card = 4 → (users R S l).card ≤ 2) := by
  obtain ⟨c,line,co⟩ := h.cov x (sub h hx)
  constructor
  · have w := card_erase_of_mem hl
    have cap := union_lines_capacity h.gc (W := (S x).erase l) (by omega)
      (fun m hm => line m (mem_erase.mp hm).2)
    rw [w,c] at cap
    simp only [tri] at cap
    have e : l ∪ ((S x).erase l).biUnion id = X.erase x := by
      change id l ∪ ((S x).erase l).biUnion id = _
      rw [← biUnion_insert,insert_erase hl,co]
    have b := card_union_le l (((S x).erase l).biUnion id)
    rw [e,card_erase_of_mem (sub h hx),h.gc.1] at b
    by_contra! low
    exact reg ⟨_,erase_subset l (S x),by omega,by omega⟩
  · intro sz
    by_contra! many
    have su : users R S l ⊆ users X S l :=
      fun _ hy => mem_filter.mpr ⟨sub h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    have b := card_le_card su
    obtain ⟨W,_,m,n,e,_⟩ := short_caps h.gc h.cov (line l hl) (by omega) (by unfold BinaryGrowth.Excess; omega)
    have xx : x ∈ users X S l := mem_filter.mpr ⟨sub h hx,hl⟩
    rw [e] at xx
    have sw := (m.off_users h.gc h.cov (by omega)).2 x xx
    have big := m.2
    by_cases w : W.card = 5
    · have := fiveBound h hx sw w
      rw [w] at big
      simp only [tri] at big
      omega
    have w6 : W.card = 6 := by omega
    rw [w6] at big
    simp only [tri] at big
    exact reg ⟨_,sw,w6,by omega⟩

end ClusterCharge
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
def hit (k : ℕ) (l : F) := if l.card = k then 1 else 0
theorem hits (T : D) (k : ℕ) :
    ∑ l ∈ T, hit k l = (T.filter fun l => l.card = k).card := by
  simp only [hit,card_filter]

def weight (l : F) := 2 * hit 3 l + 7 * hit 4 l + 13 * hit 5 l + 20 * hit 6 l + 28 * hit 7 l
end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-!
A rank criterion for common factors of line unions, and its consequence
for the eleven-user seven-point line in degree seven.
-/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l : F} {R : F} {W : D} {S : Point → D} {x : Point}

/-- If multiplying a single curve by all residual polynomials accounts
for the dimension of a vanishing space then every member is divisible. -/
theorem saturated_dvd {n d : ℕ} {P Q : Curve}
    (nz : P ≠ 0) (small : P.totalDegree + d ≤ n)
    (van : ∀ p ∈ Z, valAt p P = 0)
    (size : finrank ℝ (I Z n) = tri d)
    (degree : Q.totalDegree ≤ n) (vq : ∀ p ∈ Z, valAt p Q = 0) :
    P ∣ Q := by
  let f : DSpace d →ₗ[ℝ] ↥(I Z n) :=
    LinearMap.codRestrict _ ((mulBy P d).codRestrict (DSpace n) fun w =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add_left (deg_mem w) _).trans small))) (fun w =>
        mem_I.mpr fun p hp => by
          change valAt p (P * w.val) = 0
          rw [map_mul,van p hp,zero_mul])
  have inj : Function.Injective f := fun a b e => mulBy_inj nz d
    (congrArg (fun w : ↥(I Z n) => w.val.val) e)
  have dim : finrank ℝ (DSpace d) = finrank ℝ (I Z n) :=
    (dim_space d).trans size.symm
  let q : DSpace n := ⟨Q,(mem_restrictTotalDegree _ _ _).mpr degree⟩
  let z : ↥(I Z n) := ⟨q,mem_I.mpr vq⟩
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨w.val,(congrArg (fun w : ↥(I Z n) => w.val.val) hw).symm⟩

theorem remove_from_max (gc : IsGC 7 X) (cov : ∀ y ∈ X, IsCover X y (S y))
    (mw : MaxUnion X W) (w : W.card = 6) (lw : l ∈ W) :
    X \ (l ∪ users X S l) ⊆ (W.erase l).biUnion id := by
  obtain ⟨_,use⟩ := mw.off_users gc cov (by omega)
  intro y hy
  obtain ⟨yx,no⟩ := mem_sdiff.mp hy
  have yw : y ∈ W.biUnion id := by
    by_contra out
    exact no (mem_union_right _ (mem_filter.mpr ⟨yx,use y (mem_sdiff.mpr ⟨yx,out⟩) lw⟩))
  obtain ⟨r,hr,yr⟩ := mem_biUnion.mp yw
  have ne : r ≠ l := fun eq => no (mem_union_left _ (eq ▸ (show y ∈ r from yr)))
  exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨ne,hr⟩,yr⟩

theorem nonuser_card (gc : IsGC 7 X) (cov : ∀ y ∈ X, IsCover X y (S y))
    (hl : IsLine X l) :
    (X \ (l ∪ users X S l)).card + l.card + (users X S l).card = 36 := by
  have dis : Disjoint l (users X S l) := by
    apply disjoint_left.mpr
    intro y yl yu
    obtain ⟨yx,ly⟩ := mem_filter.mp yu
    have mem : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,ly,yl⟩
    rw [(cov y yx).2.2] at mem
    exact notMem_erase _ _ mem
  have sub : l ∪ users X S l ⊆ X := union_subset hl.sub (filter_subset _ _)
  have n := card_le_card sub
  rw [card_sdiff_of_subset sub, card_union_of_disjoint dis, gc.1]
  rw [card_union_of_disjoint dis, gc.1] at n
  omega

/-- The cubic accounts for all quintics through the eighteen
nonusers. This version is independent of the one-family hypotheses. -/
theorem eleven_cubic (gc : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ y ∈ X, IsCover X y (S y))
    (hl : IsLine X l) (ls : l.card = 7) (us : (users X S l).card = 11) :
    ∃ P : Curve, P.totalDegree = 3 ∧
      (∀ p ∈ X \ (l ∪ users X S l), valAt p P = 0) ∧
      ∀ Q : Curve, Q.totalDegree ≤ 5 →
        (∀ p ∈ X \ (l ∪ users X S l), valAt p Q = 0) → P ∣ Q := by
  let Z := X \ (l ∪ users X S l)
  have z : Z.card = 18 := by
    have n := nonuser_card gc cov hl
    unfold Z
    omega
  rcases seven_caps gc cap cov hl ls (by omega) with
    ⟨_,_,_,_,_,bad⟩ | ⟨_,c,_,q⟩ | ⟨bad,_⟩
  · omega
  · have pos : 0 < finrank ℝ (I Z 3) := by unfold Z; omega
    have : Nontrivial ↥(I Z 3) := finrank_pos_iff.mp pos
    obtain ⟨p,ne⟩ := exists_ne (0 : I Z 3)
    let P : Curve := p.val.val
    have nz : P ≠ 0 := fun eq => ne (Subtype.ext (Subtype.ext eq))
    have van : ∀ y ∈ Z, valAt y P = 0 := mem_I.mp p.property
    have d : P.totalDegree = 3 := by
      have lo : P.totalDegree ≤ 3 := deg_mem p.val
      by_contra bad
      have a := curve_capacity gc (d := 2) (by decide) nz (by omega)
      have sub : Z ⊆ X.filter (fun y => valAt y P = 0) :=
        fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,van y hy⟩
      have b := card_le_card sub
      omega
    exact ⟨P,d,van,fun _ deg vq => saturated_dvd (d := 2) nz (by omega) van q deg vq⟩
  · omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-!
A common cubic on the residual quintics forces a fixed four-line
subfamily. These lemmas work for either of the two one-family branches.
-/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l : F} {R : F} {W V T : D} {S : Point → D} {x : Point}

/-- A maximal six-line union, observed at a covered node. -/
def Witness (_X : F) (R : F) (S : Point → D) (l : F) (W : D) : Prop :=
  l ∈ W ∧ W.card = 6 ∧ (W.biUnion id).card = 33 ∧ ∃ x ∈ R, W ⊆ S x

/-- A cubic factor need not itself vanish at every nonuser. -/
def CommonCubic (X : F) (S : Point → D) (l : F) (P : Curve) : Prop :=
  P.totalDegree = 3 ∧ ∀ Q : Curve, Q.totalDegree ≤ 5 →
    (∀ p ∈ X \ (l ∪ users X S l), valAt p Q = 0) → P ∣ Q

theorem Witness.maximal (hw : Witness X R S l W) (h : Data X R S) : MaxUnion X W := by
  obtain ⟨_,w,c,x,hx,ws⟩ := hw
  exact ⟨fun t ht => (h.cov x (sub h hx)).2.1 t (ws ht),by rw [c,w]; decide⟩

theorem CommonCubic.factor {P : Curve} (hp : CommonCubic X S l P)
    (gc : IsGC 7 X) (cov : ∀ y ∈ X, IsCover X y (S y))
    {u : F → Equation} (hu : Eqs X u)
    (mw : MaxUnion X W) (w : W.card = 6) (lw : l ∈ W) :
    P ∣ lp u (W.erase l) := by
  have lines : ∀ t ∈ W.erase l, IsLine X t := fun t ht => mw.1 t (mem_of_mem_erase ht)
  apply hp.2
  · have p := partner_product (D := W.erase l) (u := u)
      (fun t ht => (hu t (lines t ht)).1)
    exact p.le.trans (by rw [card_erase_of_mem lw,w])
  intro y hy
  exact (hu.zero lines (mem_sdiff.mp hy).1).mpr (remove_from_max gc cov mw w lw hy)

theorem CommonCubic.four {P : Curve} (hp : CommonCubic X S l P)
    (gc : IsGC 7 X) (cov : ∀ y ∈ X, IsCover X y (S y))
    (mw : MaxUnion X W) (w : W.card = 6) (lw : l ∈ W) :
    ∃ G ⊆ W.erase l, G.card = 3 ∧
       (∀ p ∈ X, valAt p P = 0 ↔ p ∈ G.biUnion id) ∧
       ∀ V, MaxUnion X V → V.card = 6 → l ∈ V → insert l G ⊆ V := by
  obtain ⟨u,hu⟩ := eqs_exist X
  have lines : ∀ t ∈ W.erase l, IsLine X t := fun t ht => mw.1 t (mem_of_mem_erase ht)
  obtain ⟨G,gs,g,on,dvd⟩ := hu.split lines (hp.factor gc cov hu mw w lw)
  refine ⟨G,gs,g.trans hp.1,on,?_⟩
  intro V mv v lv
  have lines' : ∀ t ∈ V.erase l, IsLine X t := fun t ht => mv.1 t (mem_of_mem_erase ht)
  refine insert_subset_iff.mpr ⟨lv,?_⟩
  intro t ht
  exact mem_of_mem_erase (hu.dvd lines' (lines t (gs ht))
    ((dvd t ht).trans (hp.factor gc cov hu mv v lv)))

/-- Four common lines cannot admit four common users if one is on
the distinguished full family. Otherwise an impermissible maximal
quartic or a second maximal quintic follows. -/
theorem four_users (h : Data X R S) (hx : x ∈ R)
    (ts : T ⊆ S x) (tc : T.card = 4) :
    (X.filter fun y => T ⊆ S y).card ≤ 3 := by
  let A := X.filter fun y => T ⊆ S y
  have xa : x ∈ A := mem_filter.mpr ⟨sub h hx,ts⟩
  change A.card ≤ 3
  by_contra! big
  have bound : tri (7-T.card) < A.card + 2*(7-T.card)+1 := by
    rw [tc]; simp only [tri]; omega
  obtain ⟨E,te,lim,me,eq,_⟩ := fixed_union h.gc h.cov (by omega : T.card ≤ 6)
    ⟨x,xa⟩ bound
  have lo := card_le_card te
  have ct := me.2
  by_cases four : E.card = 4
  · have b := h.four E me.1 four.le
    rw [four] at ct
    simp only [tri] at ct
    omega
  have five : E.card = 5 := by omega
  have bx := (me.off_users h.gc h.cov (by omega)).2 x (eq ▸ xa)
  have lim5 := fiveBound h hx bx five
  rw [five] at ct
  simp only [tri] at ct
  omega

theorem fixed_three (h : Data X R S) (hw : Witness X R S l W)
    (tw : T ⊆ W) (tc : T.card = 4) :
    X \ W.biUnion id = X.filter fun y => T ⊆ S y := by
  have mw := hw.maximal h
  obtain ⟨_,w,_,x,hx,ws⟩ := hw
  obtain ⟨c,use⟩ := mw.off_users h.gc h.cov (by omega)
  rw [w] at c
  exact eq_of_subset_of_card_le (fun y hy =>
    mem_filter.mpr ⟨(mem_sdiff.mp hy).1, tw.trans (use y hy)⟩)
    ((four_users h hx (tw.trans ws) tc).trans c.ge)

theorem four_private_lower (h : Data X R S) (hw : Witness X R S l W)
    {m : F} (hm : m ∈ W) : 4 ≤ (m \ (W.erase m).biUnion id).card := by
  obtain ⟨_,w,c,x,hx,ws⟩ := hw
  have lim := fiveBound h hx ((erase_subset m W).trans ws)
    (by rw [card_erase_of_mem hm,w])
  have e : m ∪ (W.erase m).biUnion id = W.biUnion id := by
    change id m ∪ (W.erase m).biUnion id = W.biUnion id
    rw [← biUnion_insert,insert_erase hm]
  have eq := card_union_add_card_inter m ((W.erase m).biUnion id)
  rw [e] at eq
  rw [card_sdiff,inter_comm]
  omega

/-- Two six-line unions with four common factors coincide. Each private
trace has at least four points, so cannot fit inside two other lines. -/
theorem four_common_equal (h : Data X R S) (hw : Witness X R S l W)
    (hv : Witness X R S l V) (tw : T ⊆ W) (tv : T ⊆ V) (tc : T.card = 4) : W = V := by
  have mw := hw.maximal h
  have mv := hv.maximal h
  have eq := (fixed_three h hw tw tc).trans (fixed_three h hv tv tc).symm
  refine eq_of_subset_of_card_le ?_ (le_of_eq (hv.2.1.trans hw.2.1.symm))
  intro m hm
  by_contra no
  let P := m \ (W.erase m).biUnion id
  have lower : 4 ≤ P.card := four_private_lower h hw hm
  have inc : P ⊆ (V \ T).biUnion fun t => m ∩ t := by
    intro y hy
    obtain ⟨ym,out⟩ := mem_sdiff.mp hy
    have yv : y ∈ V.biUnion id := by
      by_contra yo
      have a : y ∈ X \ V.biUnion id := mem_sdiff.mpr ⟨(mw.1 m hm).sub ym,yo⟩
      rw [← eq] at a
      exact (mem_sdiff.mp a).2 (mem_biUnion.mpr ⟨m,hm,ym⟩)
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp yv
    have ne : t ≠ m := fun e => no (e ▸ ht)
    have nt : t ∉ T := fun tt => out (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,tw tt⟩,yt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,nt⟩,mem_inter.mpr ⟨ym,yt⟩⟩
  have one (t) (ht : t ∈ V \ T) : (m ∩ t).card ≤ 1 :=
    (mw.1 m hm).overlap (mv.1 t (mem_sdiff.mp ht).1) (fun e => no (e.symm ▸ (mem_sdiff.mp ht).1))
  have upper := (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum one))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset tv,hv.2.1,tc] at upper
  omega

theorem CommonCubic.unique {P : Curve} (hp : CommonCubic X S l P)
    (h : Data X R S) (hw : Witness X R S l W) (hv : Witness X R S l V) : W = V := by
  obtain ⟨G,gs,g,_,shared⟩ := hp.four h.gc h.cov (hw.maximal h) hw.2.1 hw.1
  exact four_common_equal h hw hv (shared W (hw.maximal h) hw.2.1 hw.1)
    (shared V (hv.maximal h) hv.2.1 hv.1)
    (by rw [card_insert_of_notMem (fun hl => notMem_erase _ _ (gs hl)),g])

theorem eleven_unique (h : Data X R S) (ls : l.card = 7) (us : (users X S l).card = 11)
    (hw : Witness X R S l W) (hv : Witness X R S l V) : W = V := by
  have cap : Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  obtain ⟨P,deg,_,fac⟩ := eleven_cubic h.gc cap h.cov ((hw.maximal h).1 l hw.1) ls us
  exact CommonCubic.unique (P := P) ⟨deg,fac⟩ h hw hv

/-- At least eighteen zeros off the distinguished seven-line force
the four common lines to cover exactly 25 nodes. -/
theorem CommonCubic.tight {P : Curve} (hp : CommonCubic X S l P)
    (h : Data X R S) (hw : Witness X R S l W) (ls : l.card = 7)
    (enough : 18 ≤ (X.filter fun p => p ∉ l ∧ valAt p P = 0).card) :
    ∃ T ⊆ W, l ∈ T ∧ T.card = 4 ∧ (T.biUnion id).card = 25 ∧
      (∀ V, MaxUnion X V → V.card = 6 → l ∈ V → T ⊆ V) := by
  have mw := hw.maximal h
  obtain ⟨G,gs,g,on,shared⟩ := hp.four h.gc h.cov mw hw.2.1 hw.1
  let T := insert l G
  have tw := shared W mw hw.2.1 hw.1
  have tc : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (fun hl => notMem_erase _ _ (gs hl)),g]
  refine ⟨T,tw,mem_insert_self ..,tc,?_,shared⟩
  have hi := h.four T (fun t ht => mw.1 t (tw ht)) tc.le
  let B := X.filter fun p => p ∉ l ∧ valAt p P = 0
  have dis : Disjoint l B := disjoint_left.mpr fun _ hl hb => (mem_filter.mp hb).2.1 hl
  have inc : l ∪ B ⊆ T.biUnion id := by
    unfold T
    rw [biUnion_insert,id_eq]
    exact union_subset_union (Subset.rfl) (fun p hp =>
      (on p (mem_filter.mp hp).1).mp (mem_filter.mp hp).2.2)
  have low := card_le_card inc
  rw [card_union_of_disjoint dis,ls] at low
  change 18 ≤ B.card at enough
  omega

/-- A tight four-line subfamily leaves two lines with exactly four
private nodes each. -/
theorem tight_private (h : Data X R S) (hw : Witness X R S l W)
    (tw : T ⊆ W) (tc : T.card = 4) (tu : (T.biUnion id).card = 25) :
    (W \ T).card = 2 ∧ ∀ m ∈ W \ T,
      (m \ (W.erase m).biUnion id).card = 4 ∧ (m \ T.biUnion id).card = 4 := by
  refine ⟨by rw [card_sdiff_of_subset tw,hw.2.1,tc],?_⟩
  intro m hm
  obtain ⟨mw,mt⟩ := mem_sdiff.mp hm
  have mw' : T ⊆ W.erase m := fun a ha =>
    mem_erase.mpr ⟨fun e => mt (e ▸ ha),tw ha⟩
  have lo := four_private_lower h hw mw
  have sub : m \ (W.erase m).biUnion id ⊆ m \ T.biUnion id :=
    sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left id mw')
  have mid := card_le_card sub
  obtain ⟨_,_,_,x,hx,ws⟩ := hw
  have top := fiveBound h hx ((insert_subset_iff.mpr ⟨mw,tw⟩).trans ws : insert m T ⊆ S x)
    (by rw [card_insert_of_notMem mt,tc])
  rw [biUnion_insert,id_eq] at top
  have eq := card_union_add_card_inter m (T.biUnion id)
  have upper : (m \ T.biUnion id).card ≤ 4 := by rw [card_sdiff,inter_comm]; omega
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-! The dependence argument is adapted from fixed_dichotomy in W17FamBase. -/
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset MvPolynomial

theorem residual_dep_count {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} {d : ℕ}
    (size : W.card + d = 7) (non : (A.filter fun x => W ⊆ S x).Nonempty) :
    let U := A.filter fun x => W ⊆ S x
    let Z := W.biUnion id
    let D := A \ (Z ∪ U)
    (∀ y ∈ D, ¬ CanSep d D y) ∧ Z.card + U.card + D.card = 36 := by
  let U := A.filter fun x => W ⊆ S x
  let Z := W.biUnion id
  let D := A \ (Z ∪ U)
  obtain ⟨x₀,hx₀⟩ := non
  have ua {x} (hx : x ∈ U) : x ∈ A := (mem_filter.mp hx).1
  have common (x) (hx : x ∈ U) : W ⊆ S x := (mem_filter.mp hx).2
  have lines (t) (ht : t ∈ W) : IsLine A t := (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht : t ∈ W) : IsLine A t ∧ t.Nonempty := ⟨lines t ht,card_pos.mp (by
    have := IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA : Z ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx : x ∈ U) : x ∉ Z := by
    intro m
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
    have a : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed : 7 - W.card = d := by omega
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx : x ∈ U) : CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY : D ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have dep : ∀ y ∈ D, ¬ CanSep d D y := by
    intro y hy sep
    have rest (z) (hz : z ∈ A \ Z) (nd : z ∉ D) : CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s := canSep_of_rest (DY hy) rest sep
    have ya := (mem_sdiff.mp hy).1
    have use := uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have count : Z.card + U.card + D.card = 36 := by
    have dis : Disjoint Z U := disjoint_left.mpr fun y a b => away b a
    have a := card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    omega
  exact ⟨dep,count⟩

theorem dep_remove_line {A D l : Finset Point} {d : ℕ}
    (sub : D ⊆ A) (hl : IsLine A l) (dep : ∀ y ∈ D, ¬ CanSep (d+1) D y) :
    ∀ y ∈ D \ l, ¬ CanSep d (D \ l) y := by
  obtain ⟨u,_,rfl⟩ := hl
  intro y hy sep
  obtain ⟨yd,off⟩ := mem_sdiff.mp hy
  apply dep y yd
  obtain ⟨G,a,b,c⟩ := sep
  refine ⟨G * form u, (totalDegree_mul ..).trans (Nat.add_le_add a (form_degree u)),?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero b fun e => off (mem_filter.mpr ⟨sub yd,(form_through _ _).mp e⟩)
  intro z hz ne
  rw [map_mul,mul_eq_zero]
  by_cases h : through u z
  · exact Or.inr ((form_through _ _).mpr h)
  exact Or.inl (c z (mem_sdiff.mpr ⟨hz,fun e => h (mem_filter.mp e).2⟩) ne)

theorem dependent_nine {A D : Finset Point} (sub : D ⊆ A)
    (non : D.Nonempty) (small : D.card ≤ 9) (dep : ∀ y ∈ D, ¬ CanSep 4 D y) :
    ∃ l, IsLine A l ∧ D ⊆ l := by
  have few : ∀ E ⊆ D, (∀ y ∈ E, CanSep 4 E y) → E.card ≤ 2*4 := by
    intro E s se
    by_contra! h
    have eq : E = D := eq_of_subset_of_card_le s (by omega)
    subst E
    obtain ⟨y,hy⟩ := non
    exact dep y hy (se y hy)
  obtain ⟨u,p,on,_⟩ := collinear_of_dependent non dep few
  exact ⟨lineSet A u,⟨u,p,rfl⟩,fun y hy => mem_filter.mpr ⟨sub hy,on y hy⟩⟩


theorem dep_seven {A D : Finset Point} (sub : D ⊆ A)
    (non : D.Nonempty) (small : D.card ≤ 7) (dep : ∀ y ∈ D, ¬ CanSep 3 D y) :
    ∃ l, IsLine A l ∧ D ⊆ l := by
  have few : ∀ E ⊆ D, (∀ y ∈ E, CanSep 3 E y) → E.card ≤ 2*3 := by
    intro E s se
    by_contra! h
    have eq : E = D := eq_of_subset_of_card_le s (by omega)
    subst E
    obtain ⟨y,hy⟩ := non
    exact dep y hy (se y hy)
  obtain ⟨u,p,on,_⟩ := collinear_of_dependent non dep few
  exact ⟨lineSet A u,⟨u,p,rfl⟩,fun y hy => mem_filter.mpr ⟨sub hy,on y hy⟩⟩

theorem rich_member {B : Finset Point} {T : Finset (Finset Point)}
    (ne : 0 < T.card) (cover : B ⊆ T.biUnion id) :
    ∃ m ∈ T, B.card ≤ T.card * (B ∩ m).card := by
  obtain ⟨m,hm,best⟩ := exists_max_image T (fun l => (B ∩ l).card) (card_pos.mp ne)
  refine ⟨m,hm,le_trans ?_ (card_biUnion_le_card_mul T (fun l => B ∩ l) (B ∩ m).card best)⟩
  apply card_le_card
  intro y hy
  obtain ⟨l,hl,yl⟩ := mem_biUnion.mp (cover hy)
  exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨hy,yl⟩⟩
namespace ClusterCharge
variable {X : F} {R : F} {S : Point → D}
theorem ten_pair_exclusion (h : Data X R S) {P : D}
    (two : P.card = 2) (big : 13 ≤ (P.biUnion id).card)
    (ten : (X.filter fun x => P ⊆ S x).card = 10)
    : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (X.filter fun x => P ⊆ S x).card by omega)
  obtain ⟨xa,sub⟩ := mem_filter.mp hx
  let W := S x
  obtain ⟨seven,maxi,covered⟩ := h.cov x xa
  change W.card = 7 at seven
  change W.biUnion id = _ at covered
  let U := X.filter fun x => P ⊆ S x
  let Z := P.biUnion id
  let B := X \ (Z ∪ U)
  have bs : B ⊆ X := sdiff_subset
  change U.card = 10 at ten
  obtain ⟨dep,count⟩ := residual_dep_count h.gc h.cov
    (W := P) (d := 5) (by omega) (card_pos.mp (by change 0 < U.card; omega))
  change Z.card + U.card + B.card = 36 at count
  change 13 ≤ Z.card at big
  have lines : ∀ l ∈ P, IsLine X l := fun l hl => maxi l (sub hl)
  have cover : B ⊆ (W \ P).biUnion id := by
    intro y hy
    obtain ⟨yx,notin⟩ := mem_sdiff.mp hy
    have yw : y ∈ W.biUnion id := by
      rw [covered]
      exact mem_erase.mpr ⟨fun e => notin (mem_union_right _ (e.symm ▸ hx)),yx⟩
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp yw
    exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,fun lp =>
      notin (mem_union_left _ (mem_biUnion.mpr ⟨l,lp,yl⟩))⟩,yl⟩
  have wc : (W \ P).card = 5 := by rw [card_sdiff_of_subset sub,seven,two]
  have sparse (m : F) (ml : IsLine X m) : 10 ≤ (B \ m).card := by
    by_contra! small
    have final (n : F) (nl : IsLine X n) (inc : B \ m ⊆ n) : False := by
      have lns : ∀ a ∈ insert n (insert m P), IsLine X a := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact nl
        rcases mem_insert.mp ha with rfl | ha
        · exact ml
        exact lines a ha
      have sz := card_insert_le n (insert m P)
      have := card_insert_le m P
      have limit := h.four _ lns (by omega)
      have ij : Z ∪ B ⊆ (insert n (insert m P)).biUnion id := by
        rw [biUnion_insert,biUnion_insert]
        refine union_subset (subset_union_right.trans subset_union_right) ?_
        intro x hx
        by_cases t : x ∈ m
        · exact mem_union_right _ (mem_union_left _ t)
        exact mem_union_left _ (inc (mem_sdiff.mpr ⟨hx,t⟩))
      have dis : Disjoint Z B := disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp hy).2 (mem_union_left _ hx)
      have lower := card_le_card ij
      rw [card_union_of_disjoint dis] at lower
      omega
    rcases (B \ m).eq_empty_or_nonempty with e | non
    · exact final m ml (by rw [e]; exact empty_subset _)
    obtain ⟨n,nl,inc⟩ := dependent_nine (sdiff_subset.trans bs) non (by omega)
      (dep_remove_line (d:=4) bs ml dep)
    exact final n nl inc
  have lim (m : F) (ml : IsLine X m) : (B ∩ m).card ≤ 3 := by
    have sp := sparse m ml
    have := card_sdiff_add_card_inter B m
    omega
  obtain ⟨m,hm,lo⟩ := rich_member (by omega : 0 < (W \ P).card) cover
  have ml := maxi m (mem_sdiff.mp hm).1
  rw [wc] at lo
  have cut := card_sdiff_add_card_inter B m
  have mn := sparse m ml
  have ub := lim m ml
  have eq : B.card = 13 := by omega
  have cover' : B \ m ⊆ ((W \ P).erase m).biUnion id := by
    intro x hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (cover (mem_sdiff.mp hx).1)
    exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ xl),hl⟩,xl⟩
  have wc' : ((W \ P).erase m).card = 4 := by rw [card_erase_of_mem hm,wc]
  obtain ⟨n,hn,lo'⟩ := rich_member (by omega : 0 < ((W \ P).erase m).card) cover'
  rw [wc'] at lo'
  have nl := maxi n (mem_sdiff.mp (mem_erase.mp hn).2).1
  have le := (card_le_card (show (B \ m) ∩ n ⊆ B ∩ n from subset_inter (inter_subset_left.trans sdiff_subset) inter_subset_right)).trans (lim n nl)
  have cut' := card_sdiff_add_card_inter (B \ m) n
  have dp := dep_remove_line (d:=3) (sdiff_subset.trans bs) nl (dep_remove_line (d:=4) bs ml dep)
  obtain ⟨l,hl,cl⟩ := dep_seven (sdiff_subset.trans (sdiff_subset.trans bs))
    (card_pos.mp (by omega)) (by omega) dp
  have := (card_le_card (subset_inter (sdiff_subset.trans sdiff_subset) cl)).trans (lim l hl)
  omega


theorem no_common_ten (h : Data X R S) {l : F} (hl : IsLine X l)
    (lc : l.card = 7) (u : (users X S l).card = 10)
    (common : ∃ n ≠ l, ∀ x ∈ users X S l, n ∈ S x) : False := by
  obtain ⟨n,ne,co⟩ := common
  have inc : users X S l ⊆ users X S n := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,co x hx⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (users X S l).card by omega)
  have nl := (h.cov x (mem_filter.mp hx).1).2.1 n (co x hx)
  have many := card_le_card inc
  have lim := h.lim n nl
  have nc : n.card = 7 := by split_ifs at lim <;> omega
  have big : 13 ≤ (({n,l} : D).biUnion id).card := by
    simp only [biUnion_insert,singleton_biUnion,id]
    have o := nl.overlap hl ne
    have := card_union_add_card_inter n l
    omega
  have eq : (X.filter fun x => ({n,l} : D) ⊆ S x) = users X S l := by
    ext y
    simp only [mem_filter,users,insert_subset_iff,singleton_subset_iff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,co y (mem_filter.mpr a),a.2⟩⟩
  exact ten_pair_exclusion h (by simp [ne]) big (by rw [eq,u])

end ClusterCharge
end OMA.S_g_gasca_maeztu_7

/-!
A pencil of quartics with only five quintics. Six linear multiples
force a linear relation, hence a common cubic. This uses only dimension,
not a general plane-curve intersection theorem.
-/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l : F} {R : F} {S : Point → D}

/-- A one-dimensional drop in the linear multiples of a pencil
guarantees a nontrivial linear relation. -/
theorem quartic_relation {P Q : Curve} (np : P ≠ 0) (nq : Q ≠ 0)
    (dp : P.totalDegree ≤ 4) (dq : Q.totalDegree ≤ 4)
    (vp : ∀ y ∈ Z, valAt y P = 0) (vq : ∀ y ∈ Z, valAt y Q = 0)
    (rk : finrank ℝ (I Z 5) ≤ 5) :
    ∃ a b : Curve, a ≠ 0 ∧ b ≠ 0 ∧ a.totalDegree ≤ 1 ∧ b.totalDegree ≤ 1 ∧
      P * a = Q * b := by
  let m : DSpace 1 × DSpace 1 →ₗ[ℝ] Curve :=
    (mulBy P 1).comp (LinearMap.fst ..) - (mulBy Q 1).comp (LinearMap.snd ..)
  let f : DSpace 1 × DSpace 1 →ₗ[ℝ] ↥(I Z 5) :=
    LinearMap.codRestrict _ (m.codRestrict (DSpace 5) fun w =>
      (mem_restrictTotalDegree _ _ _).mpr (show (P * w.1.val - Q * w.2.val).totalDegree ≤ 5 from
        (totalDegree_sub _ _).trans (max_le
          ((totalDegree_mul _ _).trans (Nat.add_le_add dp (deg_mem w.1)))
          ((totalDegree_mul _ _).trans (Nat.add_le_add dq (deg_mem w.2)))))) (fun w =>
        mem_I.mpr fun y hy => by
          change valAt y (P * w.1.val - Q * w.2.val) = 0
          rw [map_sub,map_mul,map_mul,vp y hy,vq y hy,zero_mul,zero_mul,sub_zero])
  have ni : ¬ Function.Injective f := by
    intro inj
    have dim := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod,dim_space] at dim
    omega
  rw [injective_iff_map_eq_zero f] at ni
  push Not at ni
  obtain ⟨w,hw,nw⟩ := ni
  have rel : P * w.1.val - Q * w.2.val = 0 :=
    congrArg (fun z : ↥(I Z 5) => z.val.val) hw
  rw [sub_eq_zero] at rel
  refine ⟨w.1.val,w.2.val,?_,?_,deg_mem w.1,deg_mem w.2,rel⟩
  · intro z
    rw [z,mul_zero] at rel
    exact nw (Prod.ext (Subtype.ext z) (Subtype.ext ((mul_eq_zero.mp rel.symm).resolve_left nq)))
  · intro z
    rw [z,mul_zero] at rel
    exact nw (Prod.ext (Subtype.ext ((mul_eq_zero.mp rel).resolve_left np)) (Subtype.ext z))

theorem degree_four (rk : finrank ℝ (I Z 3) = 0)
    (p : ↥(I Z 4)) (np : p ≠ 0) : p.val.val.totalDegree = 4 := by
  have d := deg_mem p.val
  by_contra n
  let q : DSpace 3 := ⟨p.val.val,(mem_restrictTotalDegree _ _ _).mpr (by omega)⟩
  let t : ↥(I Z 3) := ⟨q,mem_I.mpr (mem_I.mp p.property)⟩
  have nt : t ≠ 0 := fun h =>
    np (Subtype.ext (Subtype.ext (congrArg (fun z : ↥(I Z 3) => z.val.val) h)))
  have pos : 0 < finrank ℝ (I Z 3) := finrank_pos_iff.mpr ⟨t,0,nt⟩
  omega

theorem quartic_pair (gc : IsGC 7 X)
    (zero : finrank ℝ (I Z 3) = 0) (two : finrank ℝ (I Z 4) = 2) :
    ∃ P Q : Curve, ∃ x : Point, P ≠ 0 ∧ Q ≠ 0 ∧
      P.totalDegree = 4 ∧ Q.totalDegree = 4 ∧
      (∀ y ∈ Z, valAt y P = 0) ∧ (∀ y ∈ Z, valAt y Q = 0) ∧
      valAt x P ≠ 0 ∧ valAt x Q = 0 := by
  have : Nontrivial ↥(I Z 4) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ (I Z 4))
  obtain ⟨p,np⟩ := exists_ne (0 : I Z 4)
  have dp := degree_four zero p np
  have n : p.val.val ≠ 0 := fun e => np (Subtype.ext (Subtype.ext e))
  have some : ∃ x ∈ X, valAt x p.val.val ≠ 0 := by
    by_contra! vanish
    exact n (vanishing_zero gc p.val.val (by omega) vanish)
  obtain ⟨x,_,px⟩ := some
  let ev : ↥(I Z 4) →ₗ[ℝ] ℝ := (valAt x).toLinearMap.comp
    ((DSpace 4).subtype.comp (I Z 4).subtype)
  have ni : ¬ Function.Injective ev := by
    intro he
    have dim := LinearMap.finrank_le_finrank_of_injective he
    rw [Module.finrank_self] at dim
    omega
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨r,s,eq,diff⟩ := ni
  let q := r - s
  have nq : q ≠ 0 := sub_ne_zero.mpr diff
  have hq : ev q = 0 := by
    change valAt x (r.val.val - s.val.val) = 0
    rw [map_sub,sub_eq_zero]
    exact eq
  exact ⟨p.val.val,q.val.val,x,n,fun e => nq (Subtype.ext (Subtype.ext e)),dp,degree_four zero q nq,
    mem_I.mp p.property,mem_I.mp q.property,px,hq⟩

/-- A nontrivial pencil with a linear syzygy contains a cubic in
common. Away from the cubic at most one point lies on both quartics. -/
theorem cubic_base {P Q a b : Curve} {x : Point}
    (nq : Q ≠ 0) (dq : Q.totalDegree = 4)
    (px : valAt x P ≠ 0) (qx : valAt x Q = 0)
    (na : a ≠ 0) (da : a.totalDegree ≤ 1) (db : b.totalDegree ≤ 1)
    (rel : P * a = Q * b) (vp : ∀ y ∈ Z, valAt y P = 0)
    (vq : ∀ y ∈ Z, valAt y Q = 0) :
    ∃ H : Curve, H ≠ 0 ∧ H.totalDegree = 3 ∧
      (Z.filter fun y => valAt y H ≠ 0).card ≤ 1 := by
  have ax : valAt x a = 0 := by
    have h := congrArg (valAt x) rel
    rw [map_mul,map_mul,qx,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left px
  have da1 : a.totalDegree = 1 := by
    by_contra notOne
    have c := (totalDegree_eq_zero_iff_eq_C (p := a)).mp (by omega)
    have z : coeff 0 a = 0 := by
      rw [c] at ax
      simpa [valAt] using ax
    exact na (by rw [c,z,map_zero])
  have nodiv : ¬ a ∣ b := by
    rintro ⟨k,hk⟩
    have eq : P = Q*k := by
      apply mul_right_cancel₀ na
      rw [rel,hk,mul_assoc,mul_comm k a]
    exact px (by rw [eq,map_mul,qx,zero_mul])
  obtain ⟨H,hq⟩ := ((deg_prime da1).dvd_mul.mp
    (show a ∣ Q * b by rw [← rel]; exact dvd_mul_left ..)).resolve_right nodiv
  have nh : H ≠ 0 := fun z => nq (by rw [hq,z,mul_zero])
  have hp : P = b*H := by
    apply mul_right_cancel₀ na
    rw [rel,hq]
    ring
  have dh : H.totalDegree = 3 := by
    rw [hq,totalDegree_mul_of_isDomain na nh,da1] at dq
    omega
  obtain ⟨u,hu⟩ := linear_form da
  obtain ⟨v,hv⟩ := linear_form db
  have properU : proper u := by
    by_contra bad
    obtain ⟨ha,hb⟩ := not_or.mp bad
    have hu1 := not_not.mp ha
    have hu2 := not_not.mp hb
    rw [hu] at ax
    have hu3 := (form_through u x).mp ax
    simp [through,hu1,hu2] at hu3
    exact na (by rw [hu]; simp [form,hu1,hu2,hu3])
  have both (y) (hy : y ∈ Z.filter fun z => valAt z H ≠ 0) :
      through u y ∧ through v y := by
    obtain ⟨yz,ny⟩ := mem_filter.mp hy
    have np := vp y yz
    have n := vq y yz
    rw [hp,map_mul,hv] at np
    rw [hq,map_mul,hu] at n
    exact ⟨(form_through u y).mp ((mul_eq_zero.mp n).resolve_right ny),
      (form_through v y).mp ((mul_eq_zero.mp np).resolve_right ny)⟩
  refine ⟨H,nh,dh,card_le_one.mpr ?_⟩
  intro y hy z hz
  by_contra ne
  rw [hu] at ax
  have t := through_of_shared properU ne (both y hy).1 (both z hz).1
    (both y hy).2 (both z hz).2 ((form_through u x).mp ax)
  exact px (by rw [hp,hv,map_mul,(form_through v x).mpr t,zero_mul])

/-- A residual set with no degree-six separators cannot have these
three Hilbert-function values. -/
theorem no_quartic_pencil (gc : IsGC 7 X)
    (dep : ∀ p ∈ Z, ¬ CanSep 6 Z p)
    (zero : finrank ℝ (I Z 3) = 0) (two : finrank ℝ (I Z 4) = 2)
    (five : finrank ℝ (I Z 5) ≤ 5) : False := by
  obtain ⟨P,Q,x,np,nq,dp,dq,vp,vq,px,qx⟩ := quartic_pair gc zero two
  obtain ⟨a,b,na,_,da,db,rel⟩ := quartic_relation np nq dp.le dq.le vp vq five
  obtain ⟨H,nh,dh,one⟩ := cubic_base nq dq px qx na da db rel vp vq
  have vanish : ∀ p ∈ Z, valAt p H = 0 := by
    intro p hp
    by_contra nz
    refine dep p hp ⟨H,by omega,nz,?_⟩
    intro y hy ne
    by_contra ny
    exact ne (card_le_one.mp one y (mem_filter.mpr ⟨hy,ny⟩) p (mem_filter.mpr ⟨hp,nz⟩))
  let v : DSpace 3 := ⟨H,(mem_restrictTotalDegree _ _ _).mpr dh.le⟩
  let p : ↥(I Z 3) := ⟨v,mem_I.mpr vanish⟩
  have nz : p ≠ 0 := fun e => nh (congrArg (fun z : ↥(I Z 3) => z.val.val) e)
  have pos : 0 < finrank ℝ (I Z 3) := finrank_pos_iff.mpr ⟨p,0,nz⟩
  omega

theorem no_ten (h : Data X R S) (hl : IsLine X l) (lc : l.card = 7) :
    (users X S l).card ≠ 10 := by
  intro u
  have cap : Capped X 7 := fun v p => h.cap _ ⟨v,p,rfl⟩
  rcases seven_caps h.gc cap h.cov hl lc (by omega) with
    ⟨_,_,_,_,_,bad⟩ | ⟨bad,_⟩ | ⟨_,⟨zero,two,five⟩ | common⟩
  · omega
  · omega
  · have e : (X.filter fun y => ({l} : D) ⊆ S y) = users X S l := by
      ext y
      simp [users]
    have non : (X.filter fun y => ({l} : D) ⊆ S y).Nonempty := by
      rw [e]
      exact card_pos.mp (by omega)
    have dep := (residual_dep_count h.gc h.cov (W := {l}) (d := 6)
      (by simp) non).1
    rw [e,singleton_biUnion,id_eq] at dep
    exact no_quartic_pencil h.gc dep zero two five.le
  · exact no_common_ten h hl lc u common


end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X l : F} {R : F} {W V T : D} {S : Point → D}

/-- A saturated seven in an exceptional six-line union forces
two four-private factors. The remaining four lines cover precisely
the complement of the eleven users. -/
theorem eleven_structure (h : Data X R S)
    (ls : l.card = 7) (us : (users X S l).card = 11) (hw : Witness X R S l W) :
    ∃ T ⊆ W, l ∈ T ∧ T.card = 4 ∧ (T.biUnion id).card = 25 ∧
      T.biUnion id = X \ users X S l ∧
      (W \ T).card = 2 ∧ ∀ m ∈ W \ T,
        (m \ (W.erase m).biUnion id).card = 4 ∧ (m \ T.biUnion id).card = 4 := by
  have cap : Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have mw := hw.maximal h
  have hl := mw.1 l hw.1
  obtain ⟨P,deg,van,fac⟩ := eleven_cubic h.gc cap h.cov hl ls us
  have hp : CommonCubic X S l P := ⟨deg,fac⟩
  obtain ⟨G,gs,g,on,shared⟩ := hp.four h.gc h.cov mw hw.2.1 hw.1
  let T := insert l G
  have tw := shared W mw hw.2.1 hw.1
  have tc : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (fun hl => notMem_erase _ _ (gs hl)),g]
  have hi := h.four T (fun t ht => mw.1 t (tw ht)) tc.le
  have inc : X \ users X S l ⊆ T.biUnion id := by
    intro p hp
    obtain ⟨px,nu⟩ := mem_sdiff.mp hp
    unfold T
    rw [biUnion_insert,id_eq]
    by_cases pl : p ∈ l
    · exact mem_union_left _ pl
    exact mem_union_right _ ((on p px).mp (van p
      (mem_sdiff.mpr ⟨px,fun z => (mem_union.mp z).elim pl nu⟩)))
  have cnt : (X \ users X S l).card = 25 := by
    have incU : users X S l ⊆ X := filter_subset _ _
    rw [card_sdiff_of_subset incU,h.gc.1,us]
  have eq := eq_of_subset_of_card_le inc (hi.trans cnt.ge)
  have full : (T.biUnion id).card = 25 := eq ▸ cnt
  exact ⟨T,tw,mem_insert_self ..,tc,full,eq.symm,tight_private h hw tw tc full⟩

/-- Ten users are impossible, and eleven force the exceptional union
to be unique. -/
theorem many_unique (h : Data X R S) (us : 10 ≤ (users X S l).card)
    (hw : Witness X R S l W) (hv : Witness X R S l V) : W = V := by
  have hl := (hw.maximal h).1 l hw.1
  have lim := h.lim l hl
  have ls : l.card = 7 := by split_ifs at lim <;> omega
  have ten := no_ten h hl ls
  rw [if_pos ls] at lim
  exact eleven_unique h ls (by omega) hw hv


end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l : F} {R : F} {W T : D} {S : Point → D}

/-- No seven of the eighteen residual nodes are collinear. Removing
such a line would leave eleven nodes with no quintic separators, forcing
the eleven nodes onto a second line. -/
theorem eleven_trace_cap (h : Data X R S) (hl : IsLine X l)
    (ls : l.card = 7) (us : (users X S l).card = 11)
    (m : F) (ml : IsLine X m) :
    ((X \ (l ∪ users X S l)) ∩ m).card ≤ 6 := by
  let Z := X \ (l ∪ users X S l)
  have c : Z.card = 18 := by
    have eq := nonuser_card h.gc h.cov hl
    unfold Z; omega
  have zs : Z ⊆ X := sdiff_subset
  have e : (X.filter fun y => ({l} : D) ⊆ S y) = users X S l := by
    ext y
    simp [users]
  have non : (X.filter fun y => ({l} : D) ⊆ S y).Nonempty := by
    rw [e]
    exact card_pos.mp (by omega)
  have dep := (residual_dep_count h.gc h.cov (W := {l}) (d := 6)
    (by simp) non).1
  rw [e,singleton_biUnion,id_eq] at dep
  have cut := dep_remove_line (d := 5) zs ml dep
  change (Z ∩ m).card ≤ 6
  by_contra! large
  have hi := (card_le_card (inter_subset_right (s₁ := Z) (s₂ := m))).trans (h.cap m ml)
  have part := card_sdiff_add_card_inter Z m
  have n : (Z \ m).card = 11 := by omega
  have few : ∀ E ⊆ Z \ m, (∀ p ∈ E, CanSep 5 E p) → E.card ≤ 2*5 := by
    intro E s se
    by_contra! big
    have eq : E = Z \ m := eq_of_subset_of_card_le s (by omega)
    subst E
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Z \ m).card by omega)
    exact cut p hp (se p hp)
  obtain ⟨u,good,on,_⟩ := collinear_of_dependent (card_pos.mp (by omega : 0 < (Z \ m).card)) cut few
  have inc : Z \ m ⊆ lineSet X u := fun p hp =>
    mem_filter.mpr ⟨zs (mem_sdiff.mp hp).1,on p hp⟩
  have lim := (card_le_card inc).trans (h.cap _ ⟨u,good,rfl⟩)
  omega

/-- The three cubic factors each supply precisely six residual nodes,
and no two factors meet off the initial seven-point line. -/
theorem eleven_six (h : Data X R S) (hw : Witness X R S l W)
    (ls : l.card = 7) (us : (users X S l).card = 11)
    (tw : T ⊆ W) (lt : l ∈ T) (tc : T.card = 4)
    (eq : T.biUnion id = X \ users X S l) :
    ∀ m ∈ T.erase l, (m \ l).card = 6 ∧ (m \ (T.erase m).biUnion id) = m \ l := by
  have lines := (hw.maximal h).1
  have hl := lines l hw.1
  let Z := X \ (l ∪ users X S l)
  have c : Z.card = 18 := by
    have z := nonuser_card h.gc h.cov hl
    unfold Z; omega
  intro m hm
  obtain ⟨ne,mt⟩ := mem_erase.mp hm
  have upper : (m \ l).card ≤ 6 := by
    have inc : m \ l ⊆ Z ∩ m := by
      intro p hp
      obtain ⟨pm,pl⟩ := mem_sdiff.mp hp
      have pu : p ∈ T.biUnion id := mem_biUnion.mpr ⟨m,mt,pm⟩
      rw [eq] at pu
      obtain ⟨px,nu⟩ := mem_sdiff.mp pu
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨px,fun z => (mem_union.mp z).elim pl nu⟩,pm⟩
    exact (card_le_card inc).trans (eleven_trace_cap h hl ls us m (lines m (tw mt)))
  let B := (T.erase l).erase m
  have bc : B.card = 2 := by
    unfold B
    rw [card_erase_of_mem hm,card_erase_of_mem lt,tc]
  have small (t) (ht : t ∈ B) : (Z ∩ t).card ≤ 6 :=
    eleven_trace_cap h hl ls us t (lines t (tw (mem_of_mem_erase (mem_of_mem_erase ht))))
  have b := card_biUnion_le_card_mul B (fun t => Z ∩ t) 6 small
  let U := (T.erase m).biUnion id
  have inc : Z ⊆ (m \ U) ∪ B.biUnion (fun t => Z ∩ t) := by
    intro p hp
    obtain ⟨px,out⟩ := mem_sdiff.mp hp
    have pl : p ∉ l := fun hl => out (mem_union_left _ hl)
    by_cases pu : p ∈ U
    · obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pu
      have tl : t ≠ l := fun e => pl (e ▸ (show p ∈ t from pt))
      have tb : t ∈ B := mem_erase.mpr ⟨(mem_erase.mp ht).1,
        mem_erase.mpr ⟨tl,(mem_erase.mp ht).2⟩⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,tb,mem_inter.mpr ⟨hp,pt⟩⟩)
    have pt : p ∈ T.biUnion id := by
      rw [eq]
      exact mem_sdiff.mpr ⟨px,fun hu => out (mem_union_right _ hu)⟩
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pt
    have tm : t = m := by
      by_contra n
      exact pu (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨n,ht⟩,pt⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨tm ▸ (show p ∈ t from pt),pu⟩)
  have low := (card_le_card inc).trans (card_union_le _ _)
  have sub : m \ U ⊆ m \ l := sdiff_subset_sdiff Subset.rfl
    (fun _ hp => mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne.symm,lt⟩,hp⟩)
  have middle := card_le_card sub
  have hi : (m \ l).card ≤ (m \ U).card := by omega
  exact ⟨by omega,eq_of_subset_of_card_le sub hi⟩


end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-!
# A saturated six in a maximal sextuple

The five factors different from the six cover 23 residual nodes. Hence
every user in the complementary triple uses a factor meeting at least
five residual nodes. The common-quartic result fixes five of the six
factors, leaving one spare line with four private nodes.
-/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {R : F} {W : D} {S : Point → D}

/-- The high users are precisely the complementary triple, and their
common five factors separate the other four users from the nonusers. -/
theorem six_fixed (h : Data X R S) (hw : Witness X R S l W) (ls : l.card = 6)
    (us : (users X S l).card = 7) :
    ∃ H ⊆ W, H.card = 5 ∧ l ∈ H ∧ X \ H.biUnion id ⊆ users X S l ∧
      ∀ y ∈ users X S l, Saturated.high X S l y ↔ y ∈ X \ W.biUnion id := by
  let Z := X \ (l ∪ users X S l)
  have mw := hw.maximal h
  have lw := hw.1
  have wc := hw.2.1
  have line := mw.1 l lw
  have cap : Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have sz : Z.card = 23 := (Saturated.residual h.gc h.cov line ls us).1
  have cover := remove_from_max h.gc h.cov mw wc lw
  have wide : ∃ m ∈ W.erase l, 5 ≤ (m ∩ Z).card := by
    by_contra! no
    have inc : Z ⊆ (W.erase l).biUnion fun m => m ∩ Z := by
      intro x hx
      obtain ⟨m,hm,mem⟩ := mem_biUnion.mp (cover hx)
      exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨mem,hx⟩⟩
    have small (m) (hm : m ∈ W.erase l) : (m ∩ Z).card ≤ 4 := by
      have := no m hm
      omega
    have bound := (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum small))
    rw [sum_const,smul_eq_mul,card_erase_of_mem lw,wc,sz] at bound
    omega
  obtain ⟨c,use⟩ := mw.off_users h.gc h.cov (by omega)
  rw [wc] at c
  change (X \ W.biUnion id).card = 3 at c
  have member (x) (hx : x ∈ X \ W.biUnion id) : x ∈ users X S l :=
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,use x hx lw⟩
  have high (x) (hx : x ∈ X \ W.biUnion id) : Saturated.high X S l x := by
    obtain ⟨m,hm,wide⟩ := wide
    exact ⟨m,mem_erase.mpr ⟨(mem_erase.mp hm).1,use x hx (mem_of_mem_erase hm)⟩,wide⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (X \ W.biUnion id).card by omega)
  obtain ⟨H,hc,lh,co,inc⟩ :=
    Saturated.high_pair h.gc cap h.cov line ls us ⟨x,member x hx,high x hx⟩
  have hw' : H ⊆ W := by
    have xa := (mem_sdiff.mp hx).1
    have ya := (mem_sdiff.mp hy).1
    have eq : W = S x ∩ S y := eq_of_subset_of_card_le
      (subset_inter (use x hx) (use y hy))
      ((common_factor_count xa ne (h.cov x xa) (h.cov y ya)).trans wc.ge)
    rw [eq]
    exact subset_inter (co x (member x hx) (high x hx)) (co y (member y hy) (high y hy))
  refine ⟨H,hw',hc,lh,inc,?_⟩
  obtain ⟨T,th,tc⟩ := exists_subset_card_eq (show 4 ≤ H.card by omega)
  intro z hz
  refine ⟨fun b => ?_,high z⟩
  rw [fixed_three h hw (th.trans hw') tc]
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,th.trans (co z hz b)⟩

theorem six_low (h : Data X R S) (hw : Witness X R S l W) (ls : l.card = 6)
    (us : (users X S l).card = 7) :
    ∀ y ∈ users X S l, y ∈ W.biUnion id → ¬ Saturated.high X S l y := by
  obtain ⟨_,_,_,_,_,eq⟩ := six_fixed h hw ls us
  exact fun y hy yw hi => (mem_sdiff.mp ((eq y hy).mp hi)).2 yw

/-- There are four low users inside the union. Any one of their
six factors away from the saturated line must avoid rich components. -/
theorem six_limit (h : Data X R S) (hw : Witness X R S l W) (ls : l.card = 6)
    (us : (users X S l).card = 7) (m : F) (ml : IsLine X m) :
    (m ∩ (X \ (l ∪ users X S l))).card ≤ 6 := by
  let Z := X \ (l ∪ users X S l)
  have mw := hw.maximal h
  have wc := hw.2.1
  have some' : ∃ y ∈ users X S l, y ∈ W.biUnion id := by
    by_contra! notin
    have sub : users X S l ⊆ X \ W.biUnion id := fun y hy =>
      mem_sdiff.mpr ⟨(mem_filter.mp hy).1,notin y hy⟩
    have c := (mw.off_users h.gc h.cov (by omega)).1
    rw [wc] at c
    change (X \ W.biUnion id).card = 3 at c
    have := card_le_card sub
    omega
  obtain ⟨y,hy,yw⟩ := some'
  have low := six_low h hw ls us y hy yw
  let T := (S y).erase l
  have tc : T.card = 6 := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mp hy).2,(h.cov y (mem_filter.mp hy).1).1]
  by_contra! b
  have n : m ∉ T := fun ht => low ⟨m,ht,by omega⟩
  have co : m ∩ Z ⊆ T.biUnion fun t => m ∩ t := by
    intro p hp
    obtain ⟨t,ht,mem⟩ := mem_biUnion.mp (Saturated.vanishing h.cov hy (mem_inter.mp hp).2)
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨(mem_inter.mp hp).1,mem⟩⟩
  have bound (t) (ht : t ∈ T) : (m ∩ t).card ≤ 1 :=
    ml.overlap ((h.cov y (mem_filter.mp hy).1).2.1 t (mem_of_mem_erase ht))
      (fun e => n (e.symm ▸ ht))
  have upper := (card_le_card co).trans (card_biUnion_le.trans (sum_le_sum bound))
  rw [sum_const,smul_eq_mul,tc] at upper
  change 6 < (m ∩ Z).card at b
  omega

/-- The four other fixed lines together cover all 23 residual nodes.
Every one meets at least five and at most six of them. -/
theorem six_four (h : Data X R S) (hw : Witness X R S l W) (ls : l.card = 6)
    (us : (users X S l).card = 7) :
    let Z := X \ (l ∪ users X S l)
    ∃ q ∈ W.erase l, Z ⊆ ((W.erase l).erase q).biUnion id ∧
      (q \ (W.erase q).biUnion id).card = 4 ∧ q \ (W.erase q).biUnion id ⊆ users X S l ∧
      ∀ m ∈ (W.erase l).erase q, m \ l = m ∩ Z ∧ 5 ≤ (m ∩ Z).card ∧ (m ∩ Z).card ≤ 6 := by
  intro Z
  have mw := hw.maximal h
  have wc := hw.2.1
  have lw := hw.1
  have sz : Z.card = 23 := (Saturated.residual h.gc h.cov (mw.1 l lw) ls us).1
  obtain ⟨H,hs,hc,lh,inc,_⟩ := six_fixed h hw ls us
  obtain ⟨q,eq⟩ := card_eq_one.mp (show (W \ H).card = 1 by
    rw [card_sdiff_of_subset hs,wc,hc])
  have qh : q ∈ W \ H := by rw [eq]; exact mem_singleton_self _
  obtain ⟨qw,nq⟩ := mem_sdiff.mp qh
  have ne : q ≠ l := fun e => nq (e.symm ▸ lh)
  have he : W.erase q = H := eq_of_subset_of_card_le
    (fun m hm => by
      by_contra out
      have diff := mem_sdiff.mpr ⟨mem_of_mem_erase hm,out⟩
      rw [eq,mem_singleton] at diff
      exact (mem_erase.mp hm).1 diff)
    (by rw [hc,card_erase_of_mem qw,wc])
  have hu : X \ H.biUnion id = users X S l := by
    obtain ⟨x,hx,sx⟩ := hw.2.2.2
    have hb := fiveBound h hx (hs.trans sx) hc
    have subx : H.biUnion id ⊆ X := biUnion_subset.mpr fun m hm => (mw.1 m (hs hm)).sub
    apply eq_of_subset_of_card_le inc
    rw [card_sdiff_of_subset subx,h.gc.1,us]
    omega
  let G := (W.erase l).erase q
  have ge : G = H.erase l := by unfold G; rw [erase_right_comm,he]
  have gc : G.card = 4 := by rw [ge,card_erase_of_mem lh,hc]
  have gs : G ⊆ W := (erase_subset q (W.erase l)).trans (erase_subset l W)
  have zh : Z ⊆ H.biUnion id := by
    intro y hy
    by_contra out
    exact (mem_sdiff.mp hy).2 (mem_union_right _
      (inc (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,out⟩)))
  have cover : Z ⊆ G.biUnion id := by
    rw [ge]
    intro y hy
    obtain ⟨m,hm,ym⟩ := mem_biUnion.mp (zh hy)
    have ml : m ≠ l := fun e => (mem_sdiff.mp hy).2 (mem_union_left _
      (e ▸ (show y ∈ m from ym)))
    exact mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ml,hm⟩,ym⟩
  refine ⟨q,mem_erase.mpr ⟨ne,qw⟩,cover,?_,?_,?_⟩
  · have dis : Disjoint l Z := disjoint_left.mpr fun _ yl yz =>
      (mem_sdiff.mp yz).2 (mem_union_left _ yl)
    have low := card_le_card (union_subset (show l ⊆ H.biUnion id from
      fun _ yl => mem_biUnion.mpr ⟨l,lh,yl⟩) zh)
    rw [card_union_of_disjoint dis,ls,sz,← he] at low
    have e : q ∪ (W.erase q).biUnion id = W.biUnion id := by
      change id q ∪ (W.erase q).biUnion id = W.biUnion id
      rw [← biUnion_insert,insert_erase qw]
    have cl := card_union_add_card_inter q ((W.erase q).biUnion id)
    rw [e,hw.2.2.1] at cl
    refine le_antisymm ?_ (four_private_lower h hw qw)
    rw [card_sdiff,inter_comm]
    omega
  · rw [he]
    exact fun y hy => inc (mem_sdiff.mpr ⟨(mw.1 q qw).sub (mem_sdiff.mp hy).1,
      (mem_sdiff.mp hy).2⟩)
  · have bound (m) (hm : m ∈ G) : (m ∩ Z).card ≤ 6 :=
      six_limit h hw ls us m (mw.1 m (gs hm))
    have co : Z ⊆ G.biUnion fun t => t ∩ Z := by
      intro p hp
      obtain ⟨m,hm,mem⟩ := mem_biUnion.mp (cover hp)
      exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨mem,hp⟩⟩
    intro m hm
    change m ∈ G at hm
    refine ⟨?_,?_,bound m hm⟩
    · ext p
      simp only [Z,← hu,mem_sdiff,mem_inter,mem_union]
      have pm : p ∈ m → p ∈ H.biUnion id := fun t => mem_biUnion.mpr
        ⟨m,mem_of_mem_erase (ge ▸ hm),t⟩
      have px : p ∈ m → p ∈ X := fun h => (mw.1 m (gs hm)).sub h
      tauto
    have low : Z.card ≤ ∑ t ∈ G, (t ∩ Z).card := (card_le_card co).trans card_biUnion_le
    rw [← add_sum_erase _ _ hm,sz] at low
    have top := sum_le_sum (s := G.erase m) (fun t ht => bound t (mem_of_mem_erase ht))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hm,gc] at top
    omega

theorem six_spare (h : Data X R S) (hw : Witness X R S l W) (ls : l.card = 6)
    (us : (users X S l).card = 7) :
    ∃ q ∈ W.erase l, (q \ (W.erase q).biUnion id).card = 4 ∧
      q \ (W.erase q).biUnion id ⊆ users X S l ∧
      (∀ m ∈ (W.erase l).erase q, (m \ l).card ≤ 6) ∧
      ∀ m ∈ (W.erase l).erase q, 5 ≤ m.card ∧ ∀ y ∈ q \ (W.erase q).biUnion id, m ∉ S y := by
  obtain ⟨q,qw,_,four,inc,hits⟩ := six_four h hw ls us
  refine ⟨q,qw,four,inc,?_,?_⟩
  · intro m hm
    rw [(hits m hm).1]
    exact (hits m hm).2.2
  intro m hm
  refine ⟨(hits m hm).2.1.trans (card_le_card inter_subset_left),?_⟩
  intro y hy inS
  have yw : y ∈ W.biUnion id := mem_biUnion.mpr
    ⟨q,mem_of_mem_erase qw,(mem_sdiff.mp hy).1⟩
  exact six_low h hw ls us y (inc hy) yw
    ⟨m,mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hm)).1,inS⟩,(hits m hm).2.1⟩

theorem six_unique {V : D} (h : Data X R S) (ls : l.card = 6)
    (us : (users X S l).card = 7) (hw : Witness X R S l W) (hv : Witness X R S l V) :
    W = V := by
  obtain ⟨_,_,_,_,_,ew⟩ := six_fixed h hw ls us
  obtain ⟨_,_,_,_,_,ev⟩ := six_fixed h hv ls us
  obtain ⟨c,uw⟩ := (hw.maximal h).off_users h.gc h.cov (by rw [hw.2.1]; decide)
  have uv := ((hv.maximal h).off_users h.gc h.cov (by rw [hv.2.1]; decide)).2
  have shared (x) (hx : x ∈ X \ W.biUnion id) : V ⊆ S x := by
    have xl : x ∈ users X S l := mem_filter.mpr ⟨(mem_sdiff.mp hx).1,uw x hx hw.1⟩
    exact uv x ((ev x xl).mp ((ew x xl).mpr hx))
  rw [hw.2.1] at c
  change (X \ W.biUnion id).card = 3 at c
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (X \ W.biUnion id).card by omega)
  have xa := (mem_sdiff.mp hx).1
  have ya := (mem_sdiff.mp hy).1
  have lim := common_factor_count xa ne (h.cov x xa) (h.cov y ya)
  exact (eq_of_subset_of_card_le (subset_inter (uw x hx) (uw y hy))
    (lim.trans hw.2.1.ge)).trans (eq_of_subset_of_card_le
      (subset_inter (shared x hx) (shared y hy)) (lim.trans hv.2.1.ge)).symm


end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {R : F} {W : D} {S : Point → D} {x : Point}

theorem six_no_double (h : Data X R S) (hw : Witness X R S l W)
    (ls : l.card = 6) (us : (users X S l).card = 7)
    (hx : x ∈ users X S l) (reg : Saturated.regular S x) :
    ((S x).filter fun m => m.card = 3).card ≤ 1 := by
  have mw := hw.maximal h
  have xw : x ∈ W.biUnion id := by
    by_contra no
    have off := (mw.off_users h.gc h.cov (by rw [hw.2.1]; decide)).2 x
      (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,no⟩)
    have bad := reg.2 W off hw.2.1
    rw [hw.2.2.1] at bad
    omega
  have low := six_low h hw ls us x hx xw
  have d := (Saturated.residual_spread h.gc h.cov (mw.1 l hw.1) ls us hx low).2.2
  refine (card_le_card ?_).trans d
  intro m hm
  obtain ⟨m1,m2⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => by rw [e] at m2; omega,m1⟩,m2⟩


end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-!
If a maximal six-line family contains two four-node lines, no other
maximal six-line family can share one of its six-node lines. Count
intersections after the common lines have been removed.
-/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X : F} {R : F} {S : Point → D} {W V : D} {l : F}

theorem residual_intersections (mw : MaxUnion X W) (mv : MaxUnion X V) :
    (W.biUnion id ∩ V.biUnion id).card ≤ ((W ∩ V).biUnion id).card +
      ∑ t ∈ W \ V, min t.card (V \ W).card := by
  let D₁ := (W ∩ V).biUnion id
  let T := fun t : F => t ∩ (V \ W).biUnion id
  have inc : W.biUnion id ∩ V.biUnion id ⊆ D₁ ∪ (W \ V).biUnion T := by
    intro x hx
    obtain ⟨p,hp,xp⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    obtain ⟨q,hq,xq⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    by_cases pv : p ∈ V
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_inter.mpr ⟨hp,pv⟩,xp⟩)
    by_cases qw : q ∈ W
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_inter.mpr ⟨qw,hq⟩,xq⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨p,mem_sdiff.mpr ⟨hp,pv⟩,mem_inter.mpr
        ⟨xp,mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,qw⟩,xq⟩⟩⟩)
  have per (t) (ht : t ∈ W \ V) : (T t).card ≤ min t.card (V \ W).card := by
    refine le_min (card_le_card inter_subset_left) ?_
    have split : T t ⊆ (V \ W).biUnion fun u => t ∩ u := by
      intro x hx
      obtain ⟨xt,xv⟩ := mem_inter.mp hx
      obtain ⟨u,hu,xu⟩ := mem_biUnion.mp xv
      exact mem_biUnion.mpr ⟨u,hu,mem_inter.mpr ⟨xt,xu⟩⟩
    have o (u) (hu : u ∈ V \ W) : (t ∩ u).card ≤ 1 :=
      (mw.1 t (mem_sdiff.mp ht).1).overlap (mv.1 u (mem_sdiff.mp hu).1)
        (fun e => (mem_sdiff.mp ht).2 (e.symm ▸ (mem_sdiff.mp hu).1))
    simpa using (card_le_card split).trans (card_biUnion_le_card_mul (V \ W) (fun u => t ∩ u) 1 o)
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum per)) _))

theorem six_unshared (h : Data X R S)
    (hw : Witness X R S l W) (hv : Witness X R S l V) (ls : l.card = 6)
    (two : 2 ≤ (W.filter fun m => m.card = 4).card) : W = V := by
  by_contra neq
  have mw := hw.maximal h
  have mv := hv.maximal h
  have w := hw.2.1
  have v := hv.2.1
  let C := W ∩ V
  have a : (W \ V).card + C.card = 6 := (card_sdiff_add_card_inter W V).trans w
  have b : (V \ W).card + C.card = 6 := by
    rw [show C = V ∩ W from inter_comm _ _,card_sdiff_add_card_inter,v]
  have lm : l ∈ C := mem_inter.mpr ⟨hw.1,hv.1⟩
  have cl : ∀ t ∈ C, IsLine X t := fun t ht => mw.1 t (mem_inter.mp ht).1
  have pos := card_pos.mpr (show C.Nonempty from ⟨l,lm⟩)
  have up : C.card ≤ 3 := by
    by_contra! big
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 4 ≤ C.card by omega)
    exact neq (four_common_equal h hw hv (ts.trans inter_subset_left)
      (ts.trans inter_subset_right) tc)
  have xs : W.biUnion id ∪ V.biUnion id ⊆ X := union_subset
    (biUnion_subset.mpr fun t ht => (mw.1 t ht).sub)
    (biUnion_subset.mpr fun t ht => (mv.1 t ht).sub)
  have xlim := card_le_card xs
  rw [h.gc.1] at xlim
  change _ ≤ 36 at xlim
  have count := card_union_add_card_inter (W.biUnion id) (V.biUnion id)
  rw [hw.2.2.1,hv.2.2.1] at count
  let f := fun t : F => min t.card (V \ W).card
  have cost (Y : D) : ∑ t ∈ Y, f t ≤ Y.card * (V \ W).card := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := Y) (f := f) fun t _ => min_le_right t.card (V \ W).card)
  have cap : 30 ≤ (C.biUnion id).card + ∑ t ∈ W \ V, f t := by
    exact le_trans (by omega : 30 ≤ (W.biUnion id ∩ V.biUnion id).card)
      (residual_intersections mw mv)
  have short := cost (W \ V)
  have alt : C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
  rcases alt with e | e | e
  · obtain ⟨z,hz⟩ := card_eq_one.mp e
    have zl : l = z := mem_singleton.mp (hz ▸ lm)
    have top : (C.biUnion id).card = 6 := by rw [hz,← zl,singleton_biUnion]; exact ls
    let F₄ := W.filter fun t => t.card = 4
    have inc : F₄ ⊆ W \ V := by
      intro t ht
      obtain ⟨tw,tc⟩ := mem_filter.mp ht
      refine mem_sdiff.mpr ⟨tw,fun tv => ?_⟩
      have tm : t ∈ C := mem_inter.mpr ⟨tw,tv⟩
      have tl : t = l := (mem_singleton.mp (hz ▸ tm)).trans zl.symm
      rw [tl] at tc
      omega
    change 2 ≤ F₄.card at two
    have q := card_le_card inc
    have p : (V \ W).card = 5 := by omega
    have r := cost ((W \ V) \ F₄)
    rw [card_sdiff_of_subset inc,p] at r
    have s : ∑ t ∈ F₄, f t ≤ F₄.card * 4 := by
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum (s := F₄) (f := f) fun t ht =>
          (min_le_left t.card (V \ W).card).trans (le_of_eq (mem_filter.mp ht).2))
    rw [← sum_sdiff inc] at cap
    omega
  · have y : (C.erase l).card = 1 := by rw [card_erase_of_mem lm,e]
    have sz := (card_biUnion_le (s := C.erase l) (t := id)).trans
      (sum_le_sum fun t ht => h.cap t (cl t (mem_erase.mp ht).2))
    rw [sum_const,smul_eq_mul,y] at sz
    have le : (C.biUnion id).card ≤ l.card + ((C.erase l).biUnion id).card := by
      have eq : C.biUnion id = l ∪ (C.erase l).biUnion id := by
        change _ = id l ∪ _
        rw [← biUnion_insert,insert_erase lm]
      rw [eq]
      exact card_union_le _ _
    rw [show (V \ W).card = 4 by omega] at short
    omega
  · have := h.three C cl e
    rw [show (V \ W).card = 3 by omega] at short
    omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-! Two saturated seven-node lines in the same maximal sextuple cannot
share one of their two spare factors. -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l m q c : F} {R : F} {W T V : D} {S : Point → D}

theorem Q_three_users (h : Data X R S) (tc : T.card = 3) :
    (X.filter fun x => T ⊆ S x).card ≤ 6 := by
  by_contra! big
  obtain ⟨E,le,up,me,_,_⟩ := fixed_union h.gc h.cov (by omega : T.card ≤ 6)
    (card_pos.mp (by omega)) (by rw [tc]; simp only [tri]; omega)
  have lo := card_le_card le
  have sz := me.2
  by_cases t : E.card = 3
  · have b := h.three E me.1 t
    rw [t] at sz
    simp only [tri] at sz
    omega
  have f : E.card = 4 := by omega
  have b := h.four E me.1 f.le
  rw [f] at sz
  simp only [tri] at sz
  omega

theorem Q_disjoint_user (h : Data X R S) (ne : l ≠ m) (cl : IsLine X c)
    (cu : Disjoint c (users X S l)) (high : 7 ≤ (users X S l ∩ users X S m).card) :
    (c \ (l ∪ m)).card ≤ 5 := by
  by_contra! six
  have ne1 : c ≠ l := by
    intro e
    have su : c \ (l ∪ m) = ∅ := sdiff_eq_empty_iff_subset.mpr (e ▸ subset_union_left)
    simp [su] at six
  have ne2 : c ≠ m := by
    intro e
    have su : c \ (l ∪ m) = ∅ := sdiff_eq_empty_iff_subset.mpr (e ▸ subset_union_right)
    simp [su] at six
  have inc : users X S l ∩ users X S m ⊆ X.filter (fun x => ({c,l,m} : D) ⊆ S x) := by
    intro x hx
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    obtain ⟨xx,ls⟩ := mem_filter.mp xl
    have ms := (mem_filter.mp xm).2
    refine mem_filter.mpr ⟨xx,insert_subset_iff.mpr ⟨?_,insert_subset_iff.mpr ⟨ls,
      singleton_subset_iff.mpr ms⟩⟩⟩
    by_contra miss
    obtain ⟨sz,lines,co⟩ := h.cov x xx
    let C := S x \ {l,m}
    have card : C.card = 5 := by
      have sub : ({l,m} : D) ⊆ S x := insert_subset_iff.mpr ⟨ls,singleton_subset_iff.mpr ms⟩
      unfold C
      rw [card_sdiff_of_subset sub,sz]
      simp [ne]
    have sub : c \ (l ∪ m) ⊆ C.biUnion (fun a => c ∩ a) := by
      intro p hp
      obtain ⟨pc,out⟩ := mem_sdiff.mp hp
      have nx : p ≠ x := fun e => disjoint_left.mp cu (e ▸ pc) xl
      have inx : p ∈ (S x).biUnion id := by rw [co]; exact mem_erase.mpr ⟨nx,cl.sub pc⟩
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp inx
      have no : a ∉ ({l,m} : D) := by
        simp only [mem_insert,mem_singleton]
        rintro (rfl | rfl)
        · exact out (mem_union_left _ pa)
        · exact out (mem_union_right _ pa)
      exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,mem_inter.mpr ⟨pc,pa⟩⟩
    have bound (a) (ha : a ∈ C) : (c ∩ a).card ≤ 1 :=
      cl.overlap (lines a (mem_sdiff.mp ha).1) (fun e => miss (e.symm ▸ (mem_sdiff.mp ha).1))
    have d := (card_le_card sub).trans (card_biUnion_le_card_mul C (fun a => c ∩ a) 1 bound)
    omega
  have b := Q_three_users (T := {c,l,m}) h (by simp [ne,ne1,ne2])
  have := card_le_card inc
  omega

theorem Q_cover_loss (h : Data X R S) (ne : l ≠ m)
    (high : 7 ≤ (users X S l ∩ users X S m).card)
    (eq : T.biUnion id = X \ users X S l)
    (lines : ∀ a ∈ T, IsLine X a) (vt : V ⊆ T) :
    (V.biUnion id \ (l ∪ m)).card ≤ V.card * 5 := by
  have cover : V.biUnion id \ (l ∪ m) ⊆ V.biUnion (fun a => a \ (l ∪ m)) := by
    intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp mem
    exact mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨pa,out⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le_card_mul V _ 5 ?_)
  intro a ha
  apply Q_disjoint_user h ne (lines a (vt ha)) _ high
  refine disjoint_left.mpr ?_
  intro p pa up
  have pt : p ∈ T.biUnion id := mem_biUnion.mpr ⟨a,vt ha,pa⟩
  rw [eq] at pt
  exact (mem_sdiff.mp pt).2 up

theorem Q_no_same_core (h : Data X R S) (ne : l ≠ m)
    (hs : l.card = 7) (ms : m.card = 7) (high : 7 ≤ (users X S l ∩ users X S m).card)
    (eq : T.biUnion id = X \ users X S l)
    (lines : ∀ a ∈ T, IsLine X a) (lt : l ∈ T) (tc : T.card = 4)
    (size : (T.biUnion id).card = 25) : m ∉ T := by
  intro mt
  let V := T \ {l,m}
  have vt : V ⊆ T := sdiff_subset
  have vc : V.card = 2 := by
    have sub : ({l,m} : D) ⊆ T := insert_subset_iff.mpr ⟨lt,singleton_subset_iff.mpr mt⟩
    unfold V
    rw [card_sdiff_of_subset sub,tc]
    simp [ne]
  have inc : T.biUnion id \ (l ∪ m) ⊆ V.biUnion id \ (l ∪ m) := by
    intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp mem
    have no : a ∉ ({l,m} : D) := by
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact out (mem_union_left _ pa)
      · exact out (mem_union_right _ pa)
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,pa⟩,out⟩
  have low := (card_le_card inc).trans (Q_cover_loss h ne high eq lines vt)
  have ub := (card_le_card (show T.biUnion id ∩ (l ∪ m) ⊆ l ∪ m from inter_subset_right)).trans
    (card_union_le l m)
  have := card_sdiff_add_card_inter (T.biUnion id) (l ∪ m)
  omega

theorem Q_off (lt : l ∈ T) (hs : l.card = 7) (size : (T.biUnion id).card = 25) :
    ((T.erase l).biUnion id \ l).card = 18 := by
  have eq : T.biUnion id = l ∪ (T.erase l).biUnion id := by
    change T.biUnion id = id l ∪ _
    rw [← biUnion_insert,insert_erase lt]
  rw [eq] at size
  have cnt := card_union_add_card_inter l ((T.erase l).biUnion id)
  have s := card_sdiff_add_card_inter ((T.erase l).biUnion id) l
  rw [inter_comm] at s
  omega

theorem Q_no_shared_spare (h : Data X R S) (hw : Witness X R S l W)
    (ne : l ≠ m) (hs : l.card = 7) (ms : m.card = 7)
    (tw : T ⊆ W) (lt : l ∈ T) (tc : T.card = 4) (ts : (T.biUnion id).card = 25)
    (te : T.biUnion id = X \ users X S l)
    (vw : V ⊆ W) (mv : m ∈ V) (vc : V.card = 4) (vs : (V.biUnion id).card = 25)
    (ve : V.biUnion id = X \ users X S m)
    (qt : q ∈ W \ T) (qv : q ∈ W \ V) : False := by
  have mw := hw.maximal h
  have lines := mw.1
  obtain ⟨qw,nt⟩ := mem_sdiff.mp qt
  have nv := (mem_sdiff.mp qv).2
  have high : 7 ≤ (users X S l ∩ users X S m).card := by
    have inc : X \ (W.erase q).biUnion id ⊆ users X S l ∩ users X S m := by
      intro p hp
      obtain ⟨px,no⟩ := mem_sdiff.mp hp
      have ts' : T ⊆ W.erase q := fun a ha =>
        mem_erase.mpr ⟨fun e => nt (e ▸ ha),tw ha⟩
      have vs' : V ⊆ W.erase q := fun a ha =>
        mem_erase.mpr ⟨fun e => nv (e ▸ ha),vw ha⟩
      apply mem_inter.mpr
      constructor
      · by_contra neg
        apply no
        apply biUnion_subset_biUnion_of_subset_left id ts'
        rw [te]
        exact mem_sdiff.mpr ⟨px,neg⟩
      · by_contra neg
        apply no
        apply biUnion_subset_biUnion_of_subset_left id vs'
        rw [ve]
        exact mem_sdiff.mpr ⟨px,neg⟩
    obtain ⟨_,sz,_,x,hx,ws⟩ := hw
    have limit := fiveBound h hx ((erase_subset q W).trans ws)
      (by rw [card_erase_of_mem qw,sz])
    have cnt := card_sdiff_add_card_inter X ((W.erase q).biUnion id)
    have bound : (X ∩ (W.erase q).biUnion id).card ≤ 29 :=
      (card_le_card inter_subset_right).trans limit
    have low := card_le_card inc
    rw [h.gc.1] at cnt
    omega
  have ntm := Q_no_same_core h ne hs ms high te (fun a ha => lines a (tw ha)) lt tc ts
  have nvl := Q_no_same_core h ne.symm ms hs (by rw [inter_comm]; exact high) ve
    (fun a ha => lines a (vw ha)) mv vc vs
  have uni : insert q (insert l V) = W := by
    have nq : q ∉ insert l V := fun e => (mem_insert.mp e).elim (fun e => nt (e.symm ▸ lt)) nv
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨qw,insert_subset_iff.mpr ⟨tw lt,vw⟩⟩)
    rw [card_insert_of_notMem nq,card_insert_of_notMem nvl,vc,hw.2.1]
  have common : T.erase l = V.erase m := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨nal,at'⟩ := mem_erase.mp ha
      have aw := tw at'
      rw [← uni] at aw
      have av := (mem_insert.mp ((mem_insert.mp aw).resolve_left
        (fun e => nt (e ▸ at')))).resolve_left nal
      exact mem_erase.mpr ⟨fun e => ntm (e ▸ at'),av⟩
    · rw [card_erase_of_mem lt,card_erase_of_mem mv,tc,vc]
  have lo1 := Q_off lt hs ts
  have lo2 := Q_off mv ms vs
  rw [← common] at lo2
  let C := (T.erase l).biUnion id
  have c3 : (T.erase l).card = 3 := by rw [card_erase_of_mem lt,tc]
  have b : C.card ≤ 20 := h.three _ (fun a ha => lines a (tw (mem_of_mem_erase ha))) c3
  have loss := Q_cover_loss h ne high te (fun a ha => lines a (tw ha)) (erase_subset l T)
  rw [c3] at loss
  have ic : (C \ l) ∩ (C \ m) ⊆ C \ (l ∪ m) := by
    intro y hy
    obtain ⟨a,b'⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,fun z =>
      (mem_union.mp z).elim (mem_sdiff.mp a).2 (mem_sdiff.mp b').2⟩
  have c := (card_le_card ic).trans loss
  have d : ((C \ l) ∪ (C \ m)).card ≤ 20 :=
    (card_le_card (union_subset sdiff_subset sdiff_subset)).trans b
  have a := card_union_add_card_inter (C \ l) (C \ m)
  change (C \ l).card = 18 at lo1
  change (C \ m).card = 18 at lo2
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X l m n q : F} {R : F} {W T V : D} {S : Point → D}

theorem Q_erase_bound {f : F → F} (tc : T.card = 4) (bound : ∀ a ∈ T, (f a).card ≤ 6)
    (mt : m ∈ T) (nt : n ∈ T) (ne : n ≠ m) :
    (((T.erase m).erase n).biUnion f).card ≤ 12 := by
  have d := card_biUnion_le_card_mul ((T.erase m).erase n) f 6
    (fun a ha => bound a (mem_of_mem_erase (mem_of_mem_erase ha)))
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,nt⟩),card_erase_of_mem mt,tc] at d
  exact d

theorem Q_biU_pair {f : F → F} (tc : T.card = 4) (bound : ∀ a ∈ T, (f a).card ≤ 6)
    (cnt : (T.biUnion f).card = 23) (mt : m ∈ T) (nt : n ∈ T) (ne : n ≠ m)
    (mc : 18 ≤ ((T.erase m).biUnion f).card) (nc : 18 ≤ ((T.erase n).biUnion f).card) :
    (f n).card = 6 ∧ 13 ≤ ((T.erase m).biUnion f ∩ (T.erase n).biUnion f).card := by
  have rem := Q_erase_bound tc bound mt nt ne
  let C := (T.erase m).erase n
  have en : (T.erase m).biUnion f = f n ∪ C.biUnion f := by
    unfold C
    rw [← biUnion_insert,insert_erase (mem_erase.mpr ⟨ne,nt⟩)]
  have cap := card_union_le (f n) (C.biUnion f)
  rw [← en] at cap
  change (C.biUnion f).card ≤ 12 at rem
  have eq : (f n).card = 6 := by have := bound n nt; omega
  have inter : (T.erase m).biUnion f ∪ (T.erase n).biUnion f ⊆ T.biUnion f :=
    union_subset (biUnion_subset_biUnion_of_subset_left f (erase_subset m T))
      (biUnion_subset_biUnion_of_subset_left f (erase_subset n T))
  have u := card_le_card inter
  have ad := card_union_add_card_inter ((T.erase m).biUnion f) ((T.erase n).biUnion f)
  exact ⟨eq,by omega⟩

theorem Q_two_large {f : F → F} (tc : T.card = 4) (bound : ∀ a ∈ T, (f a).card ≤ 6)
    (cnt : (T.biUnion f).card = 23) (vt : V ⊆ T)
    (large : ∀ a ∈ V, 18 ≤ ((T.erase a).biUnion f).card) : V.card ≤ 2 := by
  by_contra! many
  obtain ⟨D',inc,sz⟩ := exists_subset_card_eq (show 3 ≤ V.card from many)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp sz
  have av := inc (show a ∈ ({a,b,c} : D) by simp)
  have bv := inc (show b ∈ ({a,b,c} : D) by simp)
  have cv := inc (show c ∈ ({a,b,c} : D) by simp)
  have at' := vt av
  have bt := vt bv
  have ct := vt cv
  have three := Q_biU_pair tc bound cnt at' bt ab.symm (large a av) (large b bv)
  have small := Q_erase_bound tc bound at' bt ab.symm
  let G := (T.erase a).erase b
  have ii : (T.erase a).biUnion f ∩ (T.erase b).biUnion f ⊆ G.biUnion f ∪ (f a ∩ f b) := by
    intro p hp
    obtain ⟨a',b'⟩ := mem_inter.mp hp
    obtain ⟨s,hs,ps⟩ := mem_biUnion.mp a'
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp b'
    by_cases sb : s = b
    · by_cases ta : t = a
      · exact mem_union_right _ (mem_inter.mpr ⟨ta ▸ pt,sb ▸ ps⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨(mem_erase.mp ht).1,
        mem_erase.mpr ⟨ta,mem_of_mem_erase ht⟩⟩,pt⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨sb,hs⟩,ps⟩)
  have upper := (card_le_card ii).trans (card_union_le _ _)
  change (G.biUnion f).card ≤ 12 at small
  have ints : 1 ≤ (f a ∩ f b).card := by omega
  have h1 := bound a at'
  have h2 := bound b bt
  have cover := card_union_add_card_inter (f a) (f b)
  have sub : ({a,b} : D) ⊆ T.erase c :=
    insert_subset_iff.mpr ⟨mem_erase.mpr ⟨ac,at'⟩,singleton_subset_iff.mpr (mem_erase.mpr ⟨bc,bt⟩)⟩
  have sz : ({a,b} : D).card = 2 := by simp [ab]
  have rem := card_biUnion_le_card_mul (T.erase c \ {a,b}) f 6
    (fun t ht => bound t (mem_of_mem_erase (mem_sdiff.mp ht).1))
  rw [card_sdiff_of_subset sub,card_erase_of_mem ct,sz,tc] at rem
  have total := card_union_le (({a,b} : D).biUnion f) ((T.erase c \ {a,b}).biUnion f)
  rw [← union_biUnion,union_sdiff_of_subset sub,biUnion_insert,singleton_biUnion] at total
  have := large c cv
  omega

noncomputable def Q_priv (W : D) (m : F) := m \ (W.erase m).biUnion id
noncomputable def Q_four (W : D) := W.filter fun m => (Q_priv W m).card = 4

theorem Q_tails (h : Data X R S) (hw : Witness X R S l W)
    (ls : l.card = 6) (qw : q ∈ W.erase l) (q4 : (Q_priv W q).card = 4)
    (bound : ∀ m ∈ (W.erase l).erase q, (m \ l).card ≤ 6) :
    let K := Q_four W
    let V := (K.erase l).erase q
    V.card ≤ 2 ∧ (∀ m ∈ V, ¬ Disjoint m q) ∧
    (2 ≤ V.card → ∀ m ∈ V, m.card = 6 → Disjoint m l) := by
  intro K V
  let T := (W.erase l).erase q
  let f : F → F := fun a => a \ l
  have vt : V ⊆ T := by
    intro a ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    obtain ⟨ne',ka⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨ne,mem_erase.mpr ⟨ne',(mem_filter.mp ka).1⟩⟩
  have tc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem qw,card_erase_of_mem hw.1,hw.2.1]
  have cnt : (T.biUnion f).card = 23 := by
    have eq : (T.biUnion f) = (W.erase q).biUnion id \ l := by
      ext p
      constructor
      · intro hp
        obtain ⟨a,ha,pa⟩ := mem_biUnion.mp hp
        obtain ⟨nq,hl⟩ := mem_erase.mp ha
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨nq,mem_of_mem_erase hl⟩,
          (mem_sdiff.mp pa).1⟩,(mem_sdiff.mp pa).2⟩
      intro hp
      obtain ⟨p',out⟩ := mem_sdiff.mp hp
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp p'
      obtain ⟨nq,aw⟩ := mem_erase.mp ha
      exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨nq,mem_erase.mpr ⟨fun e => out (e ▸ pa),aw⟩⟩,
        mem_sdiff.mpr ⟨pa,out⟩⟩
    have ls' : l ⊆ (W.erase q).biUnion id :=
      fun _ hy => mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨(mem_erase.mp qw).1.symm,hw.1⟩,hy⟩
    rw [eq,card_sdiff_of_subset ls',ls]
    have m : W.biUnion id = q ∪ (W.erase q).biUnion id := by
      change W.biUnion id = id q ∪ _
      rw [← biUnion_insert,insert_erase (mem_of_mem_erase qw)]
    have a := card_union_add_card_inter q ((W.erase q).biUnion id)
    rw [← m,hw.2.2.1] at a
    unfold Q_priv at q4
    rw [card_sdiff,inter_comm] at q4
    omega
  have info (m : F) (hm : m ∈ V) :
      18 ≤ ((T.erase m).biUnion f).card ∧ ¬ Disjoint m q := by
    have mt := vt hm
    have mw := mem_of_mem_erase (mem_of_mem_erase mt)
    have m4 : (Q_priv W m).card = 4 :=
      (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hm))).2
    have inc : T.biUnion f ⊆ (T.erase m).biUnion f ∪ (Q_priv W m ∪ (m ∩ q)) := by
      intro p hp
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp hp
      by_cases e : a = m
      · subst a
        obtain ⟨pm,nl⟩ := mem_sdiff.mp pa
        by_cases pq : p ∈ q
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨pm,pq⟩))
        by_cases out : p ∈ (W.erase m).biUnion id
        · obtain ⟨a,ha,pa⟩ := mem_biUnion.mp out
          obtain ⟨nm,aw⟩ := mem_erase.mp ha
          have at' : a ∈ T := mem_erase.mpr ⟨fun e => pq (e ▸ pa),
            mem_erase.mpr ⟨fun e => nl (e ▸ pa),aw⟩⟩
          exact mem_union_left _ (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨nm,at'⟩,
            mem_sdiff.mpr ⟨pa,nl⟩⟩)
        exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨pm,out⟩))
      exact mem_union_left _ (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨e,ha⟩,pa⟩)
    have ad := (card_le_card inc).trans (card_union_le _ _)
    have a := card_union_le (Q_priv W m) (m ∩ q)
    have lines := (hw.maximal h).1
    have b := (lines m mw).overlap (lines q (mem_of_mem_erase qw)) (mem_erase.mp mt).1
    have ub := card_biUnion_le_card_mul (T.erase m) f 6
      (fun t ht => bound t (mem_of_mem_erase ht))
    rw [card_erase_of_mem mt,tc] at ub
    refine ⟨by omega,fun d => ?_⟩
    have zero := disjoint_iff_inter_eq_empty.mp d
    have : (m ∩ q).card = 0 := card_eq_zero.mpr zero
    omega
  have large := fun a ha => (info a ha).1
  refine ⟨Q_two_large tc bound cnt vt large,fun m hm => (info m hm).2,?_⟩
  intro many m hm mc
  obtain ⟨n,hn,ne⟩ := exists_mem_ne (show 1 < V.card from many) m
  have eq : (m \ l).card = 6 :=
    (Q_biU_pair tc bound cnt (vt hn) (vt hm) ne.symm (large n hn) (large m hm)).1
  have := card_sdiff_add_card_inter m l
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

end OMA.S_g_gasca_maeztu_7.ClusterCharge



namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l m q : F} {R : F} {W T V : D} {S : Point → D}

def QHot (X : F) (S : Point → D) (m : F) : Prop :=
  (m.card = 6 ∧ (users X S m).card = 7) ∨
    (m.card = 7 ∧ (users X S m).card = 11)

structure QPack (X : F) (S : Point → D) (W : D) (l : F) (B : D) : Prop where
  mem : l ∈ W
  sub : B ⊆ W.erase l
  inside : B ⊆ Q_four W
  small : ∀ q ∈ W, q.card = 4 → q ∈ B
  used : ∀ q ∈ B, Q_priv W q ⊆ users X S l
  shape :
    (l.card = 6 ∧ B.card = 1 ∧ ∀ q ∈ B,
      (∀ m ∈ (W.erase l).erase q, (m \ l).card ≤ 6) ∧
        ∀ m ∈ (W.erase l).erase q, ∀ y ∈ Q_priv W q, m ∉ S y) ∨
    (l.card = 7 ∧ B.card = 2 ∧ (∀ q ∈ W, q.card = 5 → q ∈ B) ∧
      ∃ T ⊆ W, l ∈ T ∧ T.card = 4 ∧ (T.biUnion id).card = 25 ∧
        T.biUnion id = X \ users X S l ∧ B = W \ T)

theorem Q_exists (h : Data X R S) (hw : Witness X R S l W) (hot : QHot X S l) :
    ∃ B, QPack X S W l B := by
  rcases hot with ⟨ls,us⟩ | ⟨ls,us⟩
  · obtain ⟨q,qw,four,inc,bound,low⟩ := six_spare h hw ls us
    refine ⟨{q},hw.1,singleton_subset_iff.mpr qw,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_of_mem_erase qw,four⟩),?_,?_,
      Or.inl ⟨ls,card_singleton _,?_⟩⟩
    · intro a aw ac
      rw [mem_singleton]
      by_contra ne
      have al : a ≠ l := by intro e; rw [e,ls] at ac; contradiction
      have b := (low a (mem_erase.mpr ⟨ne,mem_erase.mpr ⟨al,aw⟩⟩)).1
      omega
    · intro a ha
      rw [mem_singleton.mp ha]
      exact inc
    · intro a ha
      rw [mem_singleton.mp ha]
      exact ⟨bound,fun m hm => (low m hm).2⟩
  obtain ⟨T,tw,lt,tc,ts,te,bc,priv⟩ := eleven_structure h ls us hw
  have core := eleven_six h hw ls us tw lt tc te
  have force (a) (aw : a ∈ W) (sz : a.card ≤ 5) : a ∈ W \ T := by
    refine mem_sdiff.mpr ⟨aw,fun at' => ?_⟩
    have ne : a ≠ l := by intro e; rw [e,ls] at sz; omega
    have ha := (core a (mem_erase.mpr ⟨ne,at'⟩)).1
    have : (a \ l).card ≤ a.card := card_le_card sdiff_subset
    omega
  refine ⟨W \ T,hw.1,?_,?_,(fun a aw eq => force a aw (by omega)),?_,
    Or.inr ⟨ls,bc,(fun a aw eq => force a aw eq.le),T,tw,lt,tc,ts,te,rfl⟩⟩
  · intro a ha
    obtain ⟨aw,nt⟩ := mem_sdiff.mp ha
    exact mem_erase.mpr ⟨fun e => nt (e.symm ▸ lt),aw⟩
  · intro a ha
    exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,(priv a ha).1⟩
  intro a ha y hy
  obtain ⟨aw,nt⟩ := mem_sdiff.mp ha
  obtain ⟨ya,out⟩ := mem_sdiff.mp hy
  by_contra no
  have sub : T ⊆ W.erase a := fun t ht =>
    mem_erase.mpr ⟨fun e => nt (e ▸ ht),tw ht⟩
  apply out
  apply biUnion_subset_biUnion_of_subset_left id sub
  rw [te]
  exact mem_sdiff.mpr ⟨((hw.maximal h).1 a aw).sub ya,no⟩

theorem Q_share_six (p : QPack X S W l T) (r : QPack X S W m V)
    (ne : l ≠ m) (qt : q ∈ T) (qv : q ∈ V)
    (none : ∀ a ∈ (W.erase l).erase q, ∀ y ∈ Q_priv W q, a ∉ S y) : False := by
  have q4 : (Q_priv W q).card = 4 := (mem_filter.mp (p.inside qt)).2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Q_priv W q).card by omega)
  have mq : m ≠ q := (mem_erase.mp (r.sub qv)).1.symm
  have mm := mem_erase.mpr ⟨mq,mem_erase.mpr ⟨ne.symm,r.mem⟩⟩
  exact none m mm y hy (mem_filter.mp (r.used q qv hy)).2

theorem Q_pack_disjoint (h : Data X R S) (hw : Witness X R S l W)
    (p : QPack X S W l T) (r : QPack X S W m V) (ne : l ≠ m) : Disjoint T V := by
  refine disjoint_left.mpr ?_
  intro q qt qv
  rcases p.shape with ⟨_,_,low⟩ | ⟨ls,_,_,A,aw,la,ac,az,ae,ta⟩
  · exact Q_share_six p r ne qt qv (low q qt).2
  rcases r.shape with ⟨_,_,low⟩ | ⟨ms,_,_,B,bw,mb,bc,bz,be,vb⟩
  · exact Q_share_six r p ne.symm qv qt (low q qv).2
  rw [ta] at qt
  rw [vb] at qv
  exact Q_no_shared_spare h hw ne ls ms aw la ac az ae bw mb bc bz be qt qv

theorem Q_pack_upper (h : Data X R S) (hw : Witness X R S l W) {H : D}
    {B : F → D} (packs : ∀ m ∈ H, QPack X S W m (B m)) :
    ∑ m ∈ H, (B m).card ≤ (Q_four W).card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun m hm => (packs m hm).inside)
  intro a ha b hb ne
  have wa : Witness X R S a W := ⟨(packs a ha).mem,hw.2⟩
  exact Q_pack_disjoint h wa (packs a ha) (packs b hb) ne

theorem Q_four_six (h : Data X R S) (hw : Witness X R S l W)
    (p : QPack X S W l T) (ls : l.card = 6) :
    (Q_four W).card ≤ 4 ∧ (4 ≤ (Q_four W).card → l ∈ Q_four W) := by
  rcases p.shape with ⟨_,tc,low⟩ | ⟨lc,_⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    have aw := p.sub ha
    have a4 : (Q_priv W a).card = 4 := (mem_filter.mp (p.inside ha)).2
    have bound := (Q_tails h hw ls aw a4 (low a ha).1).1
    have er : a ∈ (Q_four W).erase l := mem_erase.mpr ⟨(mem_erase.mp aw).1,p.inside ha⟩
    rw [card_erase_of_mem er] at bound
    by_cases lk : l ∈ Q_four W
    · rw [card_erase_of_mem lk] at bound
      exact ⟨by omega,fun _ => lk⟩
    rw [erase_eq_of_notMem lk] at bound
    exact ⟨by omega,by omega⟩
  omega

theorem Q_surplus (h : Data X R S) (hw : Witness X R S l W) {H : D}
    {B : F → D} (packs : ∀ m ∈ H, QPack X S W m (B m))
    (many : 4 ≤ H.card) :
    (Q_four W).card = 4 ∧ H = Q_four W ∧ ∀ m ∈ H, m.card = 6 := by
  have upper := Q_pack_upper h hw packs
  have cost (a : F) (ha : a ∈ H) : 1 ≤ (B a).card := by
    rcases (packs a ha).shape with ⟨_,s,_⟩ | ⟨_,s,_⟩ <;> omega
  have lower := sum_le_sum cost
  rw [sum_const,smul_eq_mul] at lower
  have some : ∃ a ∈ H, a.card = 6 := by
    by_contra! no
    have all (a : F) (ha : a ∈ H) : 2 ≤ (B a).card := by
      rcases (packs a ha).shape with ⟨s,_⟩ | ⟨_,s,_⟩
      · exact False.elim (no a ha s)
      exact s.ge
    have b := sum_le_sum all
    rw [sum_const,smul_eq_mul] at b
    have c : (Q_four W).card ≤ W.card := card_le_card (filter_subset _ _)
    have := hw.2.1
    omega
  obtain ⟨a,ha,ca⟩ := some
  have wa : Witness X R S a W := ⟨(packs a ha).mem,hw.2⟩
  have up := (Q_four_six h wa (packs a ha) ca).1
  have cnt : (Q_four W).card = 4 := by omega
  have six (a : F) (ha : a ∈ H) : a.card = 6 := by
    rcases (packs a ha).shape with ⟨s,_⟩ | ⟨_,s,_⟩
    · exact s
    have d := sum_le_sum (s := H.erase a) (fun b hb => cost b (mem_of_mem_erase hb))
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha] at d
    rw [← add_sum_erase _ _ ha,s] at upper
    omega
  have sub : H ⊆ Q_four W := by
    intro b hb
    have wb : Witness X R S b W := ⟨(packs b hb).mem,hw.2⟩
    exact (Q_four_six h wb (packs b hb) (six b hb)).2 cnt.ge
  exact ⟨cnt,eq_of_subset_of_card_le sub (by omega),six⟩

theorem Q_crowded (h : Data X R S) (hw : Witness X R S l W)
    (p : QPack X S W l T) (lk : l ∈ Q_four W) (ls : l.card = 6)
    (cnt : (Q_four W).card = 4) :
    ∃ q ∈ Q_four W, q ≠ l ∧
      (∀ m ∈ (Q_four W).erase l, m ≠ q → ¬ Disjoint m q) ∧
      ∀ m ∈ (Q_four W).erase l, m ≠ q → m.card = 6 → Disjoint m l := by
  rcases p.shape with ⟨_,tc,low⟩ | ⟨lc,_⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    have aw := p.sub ha
    have ak := p.inside ha
    have ne := (mem_erase.mp aw).1
    have a4 : (Q_priv W a).card = 4 := (mem_filter.mp ak).2
    have c : 2 ≤ (((Q_four W).erase l).erase a).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,ak⟩),card_erase_of_mem lk,cnt]
    obtain ⟨_,meet,dis⟩ := Q_tails h hw ls aw a4 (low a ha).1
    exact ⟨a,ak,ne,fun m hm ma => meet m (mem_erase.mpr ⟨ma,hm⟩),
      fun m hm ma => dis c m (mem_erase.mpr ⟨ma,hm⟩)⟩
  omega

theorem Q_card (h : Data X R S) (hw : Witness X R S l W) {H : D}
    {B : F → D} (packs : ∀ m ∈ H, QPack X S W m (B m)) : H.card ≤ 3 := by
  by_contra! many
  obtain ⟨cnt,e,six⟩ := Q_surplus h hw packs many
  subst H
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Q_four W).card by omega)
  have wa : Witness X R S a W := ⟨(packs a ha).mem,hw.2⟩
  obtain ⟨b,hb,ne,meet,_⟩ := Q_crowded h wa (packs a ha) ha (six a ha) cnt
  have wb : Witness X R S b W := ⟨(packs b hb).mem,hw.2⟩
  obtain ⟨c,_,_,_,dis⟩ := Q_crowded h wb (packs b hb) hb (six b hb) cnt
  have two : 1 < (((Q_four W).erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hb⟩),card_erase_of_mem ha,cnt]
    decide
  obtain ⟨m,hm,mc⟩ := exists_mem_ne two c
  obtain ⟨mb,ma⟩ := mem_erase.mp hm
  have mk := mem_of_mem_erase ma
  exact meet m ma mb (dis m (mem_erase.mpr ⟨mb,mk⟩) mc (six m mk))

theorem high_bounds (h : Data X R S) (hw : Witness X R S l W) :
    let H := W.filter fun m => (m.card = 6 ∧ (users X S m).card = 7) ∨
      (m.card = 7 ∧ (users X S m).card = 11)
    let K := W.filter fun m => m.card = 4
    H.card ≤ 3 ∧ (1 ≤ K.card → H.card ≤ 1) ∧
      (2 ≤ K.card → ∀ m ∈ H, m.card = 7 ∧ ∀ n ∈ W, n.card ≠ 5) := by
  intro H K
  have ex (m) (hm : m ∈ H) : ∃ B, QPack X S W m B :=
    Q_exists h ⟨(mem_filter.mp hm).1,hw.2⟩ (mem_filter.mp hm).2
  choose! B packs using ex
  have take (m) (hm : m ∈ H) : K ⊆ B m := by
    intro q hq
    exact (packs m hm).small q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  refine ⟨Q_card h hw packs,?_,?_⟩
  · intro low
    obtain ⟨q,hq⟩ := card_pos.mp low
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have wa : Witness X R S a W := ⟨(packs a ha).mem,hw.2⟩
    exact disjoint_left.mp (Q_pack_disjoint h wa (packs a ha) (packs b hb) ne)
      (take a ha hq) (take b hb hq)
  intro low m hm
  have c := card_le_card (take m hm)
  rcases (packs m hm).shape with ⟨_,sz,_⟩ | ⟨ms,sz,force,_⟩
  · omega
  have eq := eq_of_subset_of_card_le (take m hm) (by omega)
  refine ⟨ms,?_⟩
  intro n hn five
  have kn : n ∈ K := eq.symm ▸ force n hn five
  have four := (mem_filter.mp kn).2
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {R : F} {W : D} {S : Point → D} {x : Point}

def Hot (X : F) (S : Point → D) (m : F) : Prop :=
  (m.card = 6 ∧ (users X S m).card = 7) ∨ (m.card = 7 ∧ (users X S m).card = 11)

noncomputable def fours (W : D) : ℕ := (W.filter fun m => m.card = 4).card
noncomputable def active (S : Point → D) (x : Point) : D :=
  if w : Special (S x) then w.choose else S x

noncomputable def ecost (X : F) (S : Point → D) (W : D) (l : F) : ℕ :=
  if l.card = 4 then 2310 else if Hot X S l then (if l.card = 6 then 2940 else 3051)
  else if l.card = 7 ∨ (2 ≤ fours W ∧ l.card = 6) then 3593 else 3300

noncomputable def charge (X : F) (S : Point → D) (x : Point) (l : F) : ℕ :=
  if Special (S x) then ecost X S (active S x) l else
    if l.card = 3 then 1980 else
    if 2 ≤ ((S x).filter fun t => t.card = 3).card then 2898 else 2745

theorem active_sub : active S x ⊆ S x := by
  unfold active
  split
  · next w => exact w.choose_spec.1
  exact Subset.rfl

theorem active_info (hx : Special (S x)) :
    (active S x).card = 6 ∧ ((active S x).biUnion id).card = 33 := by
  rw [active,dif_pos hx]
  exact hx.choose_spec.2

def Shapes (X : F) (S : Point → D) (W : D) : Prop :=
  let H := W.filter (Hot X S)
  H.card ≤ 3 ∧ (1 ≤ fours W → H.card ≤ 1) ∧
    (2 ≤ fours W → ∀ m ∈ H, m.card = 7 ∧ ∀ n ∈ W, n.card ≠ 5)

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {R : F} {W V : D} {S : Point → D} {x : Point}

theorem regular_aux (h : Data X R S) (hx : x ∈ R) (reg : ¬ Special (S x)) :
    Saturated.regular S x := by
  refine ⟨fun W ws sz => fiveBound h hx ws sz,?_⟩
  intro W ws sz
  have b := union_lines_capacity h.gc (show W.card ≤ 7 by omega)
    (fun l hl => (h.cov x (sub h hx)).2.1 l (ws hl))
  rw [sz] at b
  simp only [tri] at b
  by_contra! big
  exact reg ⟨W,ws,sz,by omega⟩

theorem row_regular (h : Data X R S) (hx : x ∈ R) (reg : ¬ Special (S x)) :
    18450 ≤ ∑ l ∈ active S x, charge X S x l := by
  obtain ⟨sz,ls,co⟩ := h.cov x (sub h hx)
  have few : ((S x).filter fun l => l.card = 3).card ≤ 2 := by
    by_contra! many
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
    have st := ts.trans (filter_subset _ (S x))
    have a := remBound st (k := 3) (fun l hl => le_of_eq (mem_filter.mp (ts hl)).2)
    have b := h.four (S x \ T) (fun l hl => ls l (mem_sdiff.mp hl).1)
      (by rw [card_sdiff_of_subset st,sz,tc])
    rw [co,card_erase_of_mem (sub h hx),h.gc.1] at a
    omega
  rw [active,dif_neg reg]
  let v := if 2 ≤ ((S x).filter fun t => t.card = 3).card then 2898 else 2745
  have cg (l) (_hl : l ∈ S x) :
      v ≤ charge X S x l + (v - 1980) * (if l.card = 3 then 1 else 0) := by
    simp only [charge,reg,if_false,v]
    split_ifs <;> omega
  have s := sum_le_sum cg
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const,smul_eq_mul,sz] at s
  unfold v at s
  split at s <;> omega

noncomputable def paid (R : F) (S : Point → D) (l : F) : F := users R (active S) l

theorem paid_sub : paid R S l ⊆ users R S l := by
  intro y hy
  obtain ⟨a,b⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨a,active_sub b⟩

theorem paid_X (h : Data X R S) : paid R S l ⊆ users X S l := by
  intro y hy
  obtain ⟨a,b⟩ := mem_filter.mp (paid_sub hy)
  exact mem_filter.mpr ⟨sub h a,b⟩

theorem paid_witness (hx : x ∈ paid R S l) (sp : Special (S x)) :
    Witness X R S l (active S x) :=
  ⟨(mem_filter.mp hx).2,(active_info sp).1,(active_info sp).2,x,
    (mem_filter.mp hx).1,active_sub⟩

theorem off_paid (h : Data X R S) (hx : x ∈ paid R S l) :
    x ∈ X \ (active S x).biUnion id := by
  have ha := sub h (mem_filter.mp hx).1
  refine mem_sdiff.mpr ⟨ha,fun m => ?_⟩
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
  have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,active_sub ht,xt⟩
  rw [(h.cov x ha).2.2] at bad
  exact notMem_erase _ _ bad

theorem witness_triple (h : Data X R S) (hw : Witness X R S l W) :
    (X \ W.biUnion id).card = 3 ∧ X \ W.biUnion id ⊆ users X S l := by
  have sz := hw.2.1
  obtain ⟨n,use⟩ := (hw.maximal h).off_users h.gc h.cov (by omega)
  rw [sz] at n
  exact ⟨n,fun x hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,use x hx hw.1⟩⟩

theorem five_shared (h : Data X R S) (hw : Witness X R S l W) (hv : Witness X R S l V)
    (small : (users X S l).card ≤ 4) : X \ W.biUnion id = X \ V.biUnion id := by
  obtain ⟨wc,ws⟩ := witness_triple h hw
  obtain ⟨vc,vs⟩ := witness_triple h hv
  have joint := card_le_card (union_subset ws vs)
  have cut := card_union_add_card_inter (X \ W.biUnion id) (X \ V.biUnion id)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((X \ W.biUnion id) ∩ (X \ V.biUnion id)).card by omega)
  have w := hw.2.1
  have v := hv.2.1
  have sw := (hw.maximal h).off_users h.gc h.cov (by omega) |>.2 y (mem_inter.mp hy).1
  have sv := (hv.maximal h).off_users h.gc h.cov (by omega) |>.2 y (mem_inter.mp hy).2
  have s := card_le_card (union_subset sw sv)
  have a := (h.cov y (mem_sdiff.mp (mem_inter.mp hy).1).1).1
  have := card_union_add_card_inter W V
  obtain ⟨T,t,tc⟩ := exists_subset_card_eq (show 4 ≤ (W ∩ V).card by omega)
  exact (fixed_three h hw (t.trans inter_subset_left) tc).trans
    (fixed_three h hv (t.trans inter_subset_right) tc).symm

theorem special_limit (h : Data X R S) (hw : Witness X R S l W)
    (uniq : ∀ V, Witness X R S l V → X \ W.biUnion id = X \ V.biUnion id) :
    ((paid R S l).filter fun x => Special (S x)).card ≤ 3 := by
  rw [← (witness_triple h hw).1]
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  rw [uniq _ (paid_witness a b)]
  exact off_paid h a

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {R : F} {W : D} {S : Point → D} {x : Point}

theorem charge_ord (reg : ¬ Special (S x)) : charge X S x l ≤ 2898 := by
  simp only [charge,reg,if_false]
  split_ifs <;> omega

theorem total_cost {U : F} {f : Point → ℕ} {P : Point → Prop} [DecidablePred P]
    {a b : ℕ} (hb : a ≤ b)
    (one : ∀ y ∈ U, ¬ P y → f y ≤ a) (two : ∀ y ∈ U, P y → f y ≤ b) :
    ∑ y ∈ U, f y ≤ U.card * a + (U.filter P).card * (b-a) := by
  have aux (y) (hy : y ∈ U) : f y ≤ a + (if P y then 1 else 0) * (b-a) := by
    by_cases t : P y
    · rw [if_pos t,one_mul]
      have := two y hy t
      omega
    rw [if_neg t,zero_mul,add_zero]
    exact one y hy t
  have c := sum_le_sum aux
  simp only [sum_add_distrib,← sum_mul,← card_filter,sum_const,smul_eq_mul] at c
  exact c

theorem six_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 6) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 19800 := by
  let U := paid R S l
  have inc : U ⊆ users X S l := paid_X h
  have sz := card_le_card inc
  have lim := h.lim l hl
  simp only [ls,show (6:ℕ) ≠ 7 by decide, if_false,if_true] at lim
  change (∑ y ∈ U, charge X S y l) ≤ _
  by_cases high : (users X S l).card = 7
  · have hot : Hot X S l := Or.inl ⟨ls,high⟩
    by_cases seen : ∃ W, Witness X R S l W
    · obtain ⟨W,hw⟩ := seen
      have exceptional := special_limit h hw (fun V hv => by rw [six_unique h ls high hw hv])
      have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
        (by decide : 2745 ≤ 2940) (by
          intro y hy reg
          have reg' := regular_aux h (mem_filter.mp hy).1 reg
          have few := six_no_double h hw ls high (inc hy) reg'
          simp [charge,reg,ls,show ¬2 ≤ ((S y).filter fun t => t.card = 3).card by omega])
        (by intro y _ sp; simp [charge,sp,ecost,hot,ls])
      change (U.filter fun y => Special (S y)).card ≤ _ at exceptional
      omega
    have reg (y) (hy : y ∈ U) : ¬ Special (S y) := fun sp => seen ⟨_,paid_witness hy sp⟩
    have few := Saturated.double_unique h.gc (fun u p => h.cap _ ⟨u,p,rfl⟩) h.cov hl ls high
    let P := fun y => 2 ≤ ((S y).filter fun m => m.card = 3).card
    have low : (U.filter P).card ≤ 1 := by
      refine (card_le_card ?_).trans few
      intro y hy
      obtain ⟨mem,two⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨inc mem,regular_aux h (mem_filter.mp mem).1 (reg y mem),two⟩
    have c := total_cost (U := U) (P := P) (f := fun y => charge X S y l)
      (by decide : 2745 ≤ 2898) (by
        intro y hy nd
        unfold P at nd
        simp [charge,reg y hy,ls,nd]) (fun y hy _ => charge_ord (reg y hy))
    omega
  by_cases rare : ∃ W, Witness X R S l W ∧ 2 ≤ fours W
  · obtain ⟨W,hw,n⟩ := rare
    have ex := special_limit h hw (fun V hv => by rw [six_unshared h hw hv ls n])
    change (U.filter fun y => Special (S y)).card ≤ _ at ex
    have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
      (by decide : 2898 ≤ 3593) (fun y _ reg => charge_ord reg)
      (by
        intro y _ sp
        simp only [charge,sp,if_true,ecost]
        split_ifs <;> omega)
    omega
  have a (y) (hy : y ∈ U) : charge X S y l ≤ 3300 := by
    by_cases sp : Special (S y)
    · have no : ¬ 2 ≤ fours (active S y) := fun t => rare ⟨_,paid_witness hy sp,t⟩
      simp [charge, sp, ecost, no, ls, Hot, high]
    exact (charge_ord sp).trans (by decide)
  have c := sum_le_sum a
  rw [sum_const,smul_eq_mul] at c
  omega

theorem five_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 5) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 12870 := by
  let U := paid R S l
  have subU : U ⊆ users X S l := paid_X h
  rcases U.eq_empty_or_nonempty with e|⟨y,hy⟩
  · change (∑ y ∈ U, _) ≤ _
    simp [e]
  have small := h.lim5 hl ls (paid_sub hy)
  have size := (card_le_card subU).trans small
  have bd : (U.filter fun y => Special (S y)).card ≤ 3 := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U.filter fun y => Special (S y)).card by omega)
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have hw : Witness X R S l (active S x) := paid_witness a b
    exact (not_le.mpr big) (special_limit h hw (fun _ hv => five_shared h hw hv small))
  have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
    (by decide : 2898 ≤ 3300) (fun y _ reg => charge_ord reg)
    (by intro y _ sp; simp [charge,sp,ecost,Hot,ls])
  change (∑ y ∈ U, charge X S y l) ≤ _
  omega

theorem four_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 4) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 6930 := by
  let U := paid R S l
  have subU : U ⊆ users X S l := paid_X h
  have small := h.lim l hl
  simp [ls] at small
  have size := (card_le_card subU).trans small
  change (∑ y ∈ U, charge X S y l) ≤ _
  by_cases few : U.card ≤ 2
  · have a (y) (_hy : y ∈ U) : charge X S y l ≤ 2898 := by
      by_cases sp : Special (S y)
      · simp [charge,sp,ecost,ls]
      exact charge_ord sp
    have c := sum_le_sum a
    rw [sum_const,smul_eq_mul] at c
    omega
  have a (y) (hy : y ∈ U) : charge X S y l ≤ 2310 := by
    have sp : Special (S y) := by
      by_contra reg
      obtain ⟨a,b⟩ := mem_filter.mp (paid_sub hy)
      exact few ((card_le_card paid_sub).trans ((regular h a reg b).2 ls))
    simp [charge,sp,ecost,ls]
  have c := sum_le_sum a
  rw [sum_const,smul_eq_mul] at c
  omega

theorem short_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card ≤ 3) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 990 * weight l := by
  have ok (y) (hy : y ∈ paid R S l) : l.card = 3 ∧ charge X S y l = 1980 := by
    obtain ⟨a,b⟩ := mem_filter.mp (paid_sub hy)
    have reg : ¬ Special (S y) := by
      intro sp
      have := (sixBound h a active_sub (active_info sp).1 (active_info sp).2).1 l (mem_filter.mp hy).2
      omega
    have eq := le_antisymm ls (regular h a reg b).1
    exact ⟨eq,by simp [charge,reg,eq]⟩
  rcases (paid R S l).eq_empty_or_nonempty with e | ⟨y,hy⟩
  · simp [e]
  have eq := (ok y hy).1
  have n := (card_le_card (paid_sub (S:=S) (R:=R) (l:=l))).trans (smallThree h hl eq)
  have c := sum_le_sum (s := paid R S l) (fun t ht => (ok t ht).2.le)
  rw [sum_const,smul_eq_mul] at c
  simp [weight,hit,eq]
  omega
end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-!
The special-row estimate depends on the shape of the six active lines.
Two four-node lines force at most one five-node line, and no such line
when a hot factor occurs.
-/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X : F} {R : F} {W : D} {S : Point → D} {x : Point}

theorem row_special (h : Data X R S) (hx : x ∈ R) (sp : Special (S x))
    (shape : Shapes X S (active S x)) :
    18450 ≤ ∑ l ∈ active S x, charge X S x l := by
  simp only [charge,sp,if_true]
  let U := active S x
  have us : U ⊆ S x := active_sub
  obtain ⟨sz,big⟩ := active_info sp
  change U.card = 6 at sz
  change (U.biUnion id).card = 33 at big
  change 18450 ≤ ∑ l ∈ U, ecost X S U l
  obtain ⟨lo,few⟩ := sixBound h hx us sz big
  have up (l) (hl : l ∈ U) := h.cap l ((h.cov x (sub h hx)).2.1 l (us hl))
  change Shapes X S U at shape
  obtain ⟨hot3,hot1,only7⟩ := shape
  unfold fours at hot1 only7
  by_cases two : 2 ≤ (U.filter fun l => l.card = 4).card
  · have budget (l) (hl : l ∈ U) :
        l.card + 3 * (if l.card = 4 then 1 else 0) + 2 * (if l.card = 5 then 1 else 0) ≤ 7 := by
      have := up l hl
      split_ifs <;> omega
    have sum := sum_le_sum budget
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at sum
    have count := card_biUnion_le (s := U) (t := id)
    simp only [id_eq,big] at count
    have nf : (U.filter fun l => l.card = 5).card ≤ 1 := by omega
    have alt : (U.filter (Hot X S)).card = 0 ∨ (U.filter fun l => l.card = 5).card = 0 := by
      rcases (U.filter (Hot X S)).eq_empty_or_nonempty with he | ⟨m,hm⟩
      · exact Or.inl (by rw [he,card_empty])
      exact Or.inr (card_eq_zero.mpr (filter_eq_empty_iff.mpr (only7 two m hm).2))
    have pc (l) (hl : l ∈ U) :
        3593 ≤ ecost X S U l + 1283 * (if l.card = 4 then 1 else 0) +
          293 * (if l.card = 5 then 1 else 0) + 542 * (if Hot X S l then 1 else 0) := by
      have a := lo l hl
      have b := up l hl
      have c : Hot X S l → l.card = 7 := fun h' => (only7 two l (mem_filter.mpr ⟨hl,h'⟩)).1
      have f : 2 ≤ fours U := two
      by_cases hu : Hot X S l
      · have seven := c hu
        simp only [ecost,hu,if_true,seven]
        norm_num
      · simp only [ecost,f,true_and, hu, if_false]
        split_ifs <;> omega
    have hot := hot1 (by omega)
    have c := sum_le_sum pc
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at c
    change 6 * 3593 ≤ (∑ l ∈ U, ecost X S U l) +
      1283 * (U.filter fun l => l.card = 4).card + 293 * (U.filter fun l => l.card = 5).card +
      542 * (U.filter (Hot X S)).card at c
    omega
  · have pc (l) (_hl : l ∈ U) :
        3300 ≤ ecost X S U l + 990 * (if l.card = 4 then 1 else 0) +
          360 * (if Hot X S l then 1 else 0) := by
      unfold ecost
      split_ifs <;> omega
    have c := sum_le_sum pc
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at c
    change 6 * 3300 ≤ (∑ l ∈ U, ecost X S U l) +
      990 * (U.filter fun l => l.card = 4).card +
      360 * (U.filter (Hot X S)).card at c
    omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {R : F} {S : Point → D}

theorem seven_paid_split (h : Data X R S) :
    (paid R S l).card + (users (X \ R) S l).card ≤ (users X S l).card := by
  have dis : Disjoint (paid R S l) (users (X \ R) S l) :=
    disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_filter.mp a).1
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  exact union_subset (paid_X h) fun y hy =>
    mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩

theorem eleven_paid_bound (h : Data X R S) (ls : l.card = 7)
    (us : (users X S l).card = 11) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ (paid R S l).card * 2898 + 459 := by
  have few : ((paid R S l).filter fun x => Special (S x)).card ≤ 3 := by
    rcases ((paid R S l).filter fun x => Special (S x)).eq_empty_or_nonempty with e | non
    · rw [e,card_empty]
      decide
    obtain ⟨x,hx⟩ := non
    obtain ⟨xp,spec⟩ := mem_filter.mp hx
    have hw := paid_witness (X := X) xp spec
    refine special_limit h hw fun V hv => ?_
    rw [eleven_unique h ls us hw hv]
  have hot : Hot X S l := Or.inr ⟨ls,us⟩
  have point (x) (_hx : x ∈ paid R S l) :
      charge X S x l ≤ 2898 + 153 * (if Special (S x) then 1 else 0) := by
    simp only [charge,ecost,hot,if_true,ls]
    split_ifs <;> omega
  have b := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at b
  omega

theorem seven_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 7) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 27720 +
      (if (users (X \ R) S l).card ≤ 1 then 1719 else 0) +
      (if (users (X \ R) S l).card = 0 then 2898 else 0) := by
  have both := seven_paid_split (l := l) h
  by_cases hot : (users X S l).card = 11
  · have hi := eleven_paid_bound h ls hot
    split_ifs <;> omega
  have cap := h.lim l hl
  rw [if_pos ls] at cap
  have bad := no_ten h hl ls
  have point (x) (_hx : x ∈ paid R S l) : charge X S x l ≤ 3593 := by
    simp only [charge,ecost,ls]
    split_ifs <;> omega
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul] at b
  split_ifs <;> omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {R : F} {W : D} {S : Point → D} {x : Point}

noncomputable def fee (B : F) (S : Point → D) (l : F) :=
  (if (users B S l).card ≤ 1 then 1719 else 0) +
  (if (users B S l).card = 0 then 2898 else 0)

theorem external_cost (h : Data X R S) (hl : IsLine X l) :
    (∑ x ∈ paid R S l, charge X S x l) ≤ 990 * weight l +
      (if l.card = 7 then fee (X \ R) S l else 0) := by
  have c := h.cap l hl
  by_cases small : l.card ≤ 3
  · exact (short_cost h hl small).trans (Nat.le_add_right _ _)
  rcases (show l.card = 4 ∨ l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with a|a|a|a
  · simpa [weight,hit,a] using four_cost h hl a
  · simpa [weight,hit,a] using five_cost h hl a
  · simpa [weight,hit,a] using six_cost h hl a
  simpa [weight,hit,a,fee,add_assoc] using seven_cost h hl a

theorem account (h : Data X R S) :
    (∑ l ∈ XM.traces X, ∑ x ∈ paid R S l, charge X S x l) =
      ∑ x ∈ R, ∑ l ∈ active S x, charge X S x l := by
  simp only [paid,users,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have ss : active S x ⊆ XM.traces X := fun l hl =>
    XM.trace_mem.mpr ((h.cov x (sub h hx)).2.1 l (active_sub hl))
  rw [← sum_filter,filter_mem_eq_inter, inter_eq_right.mpr ss]

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {R : F} {W : D} {S : Point → D} {x : Point}

theorem charge_row (h : Data X R S) (hx : x ∈ R) :
    18450 ≤ ∑ l ∈ active S x, charge X S x l := by
  by_cases sp : Special (S x)
  · obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (active S x).card by rw [(active_info sp).1]; decide)
    have hw : Witness X R S m (active S x) := paid_witness (mem_filter.mpr ⟨hx,hm⟩) sp
    apply row_special h hx sp
    have eq : (active S x).filter (Hot X S) = (active S x).filter (fun m =>
        (m.card = 6 ∧ (users X S m).card = 7) ∨ (m.card = 7 ∧ (users X S m).card = 11)) := by
      ext m
      simp only [mem_filter,Hot]
    unfold Shapes
    rw [eq]
    exact high_bounds h hw
  exact row_regular h hx sp


theorem side_slack (h : Data X R S) (hl : IsLine X l)
    (sz : 3 ≤ l.card) (many : 3 ≤ (users (X \ R) S l).card) :
    (∑ x ∈ paid R S l, charge X S x l) + 1980 ≤ 990 * weight l := by
  have both := seven_paid_split (l := l) h
  have point (x) (_hx : x ∈ paid R S l) : charge X S x l ≤ 3593 := by
    simp only [charge,ecost]
    split_ifs <;> omega
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul] at b
  have lim := h.lim l hl
  have cap := h.cap l hl
  by_cases ls : l.card = 7
  · have ne := no_ten h hl ls
    rw [if_pos ls] at lim
    have pr : weight l = 28 := by simp [weight,hit,ls]
    rw [pr]
    by_cases hot : (users X S l).card = 11
    · have c := eleven_paid_bound h ls hot
      omega
    omega
  generalize (∑ x ∈ paid R S l, charge X S x l) = z at b ⊢
  rcases (show l.card = 3 ∨ l.card = 4 ∨ l.card = 5 ∨ l.card = 6 by omega) with a|a|a|a <;>
    simp [weight,hit,a] at lim ⊢ <;> omega

noncomputable def extra (X : F) (S : Point → D) (x : Point) :=
  (∑ l ∈ active S x, charge X S x l) - 18450

theorem charging (h : Data X R S) :
    18450 * R.card + (∑ x ∈ R, extra X S x) ≤
      ∑ l ∈ XM.traces X, ∑ x ∈ paid R S l, charge X S x l := by
  have lower := sum_le_sum (s := R) (fun x hx =>
    show 18450 + extra X S x ≤ ∑ l ∈ active S x, charge X S x l from by
      unfold extra
      have := charge_row h hx
      omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← account h] at lower
  exact lower

def Outside (C : D) (l : F) : Prop := l ∉ C ∧ l.card = 7

/-- Take C to be all carrier lines and T to be any further lines used by
at least three points outside the common region. -/
theorem mixed (h : Data X R S) {C T : D} (car : ∀ l ∈ C, IsLine X l)
    (side : ∀ l ∈ T, IsLine X l ∧ l ∉ C ∧ 3 ≤ l.card ∧ 3 ≤ (users (X \ R) S l).card) :
    18450 * R.card + (∑ x ∈ R, extra X S x) + 990 * (∑ l ∈ C, weight l) + 1980 * T.card ≤
      616770 + (∑ l ∈ C, ∑ x ∈ paid R S l, charge X S x l) +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  have cap : XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget : (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have cs : C ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (car l hl)
  have ts : T ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (side l hl).1
  have cost (l) (hl : l ∈ XM.traces X) :
      (∑ x ∈ paid R S l, charge X S x l) + (if l ∈ C then 990 * weight l else 0) +
          (if l ∈ T then 1980 else 0) ≤
        990 * weight l + (if l ∈ C then ∑ x ∈ paid R S l, charge X S x l else 0) +
          (if Outside C l then fee (X \ R) S l else 0) := by
    by_cases lt : l ∈ T
    · obtain ⟨line,ext,sz,us⟩ := side l lt
      rw [if_pos lt,if_neg ext,if_neg ext]
      have := side_slack h line sz us
      omega
    rw [if_neg lt,add_zero]
    by_cases lc : l ∈ C
    · rw [if_pos lc,if_pos lc]
      omega
    simpa [lc,Outside] using external_cost h (XM.trace_mem.mp hl)
  have bd := sum_le_sum cost
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr cs, inter_eq_right.mpr ts,
    ← mul_sum, sum_const, smul_eq_mul] at bd
  have arith (a b d e f i j k : ℕ)
      (q : a ≤ 623) (r : 18450 * b + d ≤ e)
      (s : e + 990 * f + i * 1980 ≤ 990 * a + j + k) :
      18450 * b + d + 990 * f + 1980 * i ≤ 616770 + j + k := by omega
  exact arith _ _ _ _ _ _ _ _ budget (charging h) bd

theorem mixed_plain (h : Data X R S) {C : D} (car : ∀ l ∈ C, IsLine X l) :
    18450 * R.card + (∑ x ∈ R, extra X S x) + 990 * (∑ l ∈ C, weight l) ≤
      616770 + (∑ l ∈ C, ∑ x ∈ paid R S l, charge X S x l) +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  simpa using mixed h (T := ∅) car (by simp)

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24ACarrier === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

structure Carrier (X : F) (C : D) : Prop where
  lines : ∀ l ∈ C, IsLine X l
  five : C.card = 5
  thirty : (C.biUnion id).card = 30

variable {X R l : F} {C W : D} {S : Point → D} {x : Point}

theorem Carrier.sub (c : Carrier X C) : C.biUnion id ⊆ X :=
  biUnion_subset.mpr fun _ ht => (c.lines _ ht).sub

theorem Carrier.maximal (c : Carrier X C) : MaxUnion X C :=
  ⟨c.lines,by rw [c.thirty,c.five]; decide⟩

theorem Carrier.core (h : Data X R S) (c : Carrier X C) : R ⊆ C.biUnion id :=
  h.core _ c.lines c.five c.thirty

theorem Carrier.cover (h : Data X R S) (c : Carrier X C) :
    ∀ y ∈ X \ C.biUnion id, C ⊆ S y :=
  (c.maximal.off_users h.gc h.cov (by rw [c.five]; decide)).2

theorem Carrier.out_count (h : Data X R S) (c : Carrier X C) :
    (X \ C.biUnion id).card = 6 := by
  rw [card_sdiff_of_subset c.sub,h.gc.1,c.thirty]

theorem Carrier.priv (h : Data X R S) (c : Carrier X C) (hl : l ∈ C) :
    5 ≤ (l \ (C.erase l).biUnion id).card := by
  have b := h.four (C.erase l) (fun t ht => c.lines _ (mem_of_mem_erase ht))
    (by rw [card_erase_of_mem hl,c.five])
  have e : l ∪ (C.erase l).biUnion id = C.biUnion id := by
    change id l ∪ _ = _
    rw [← biUnion_insert,insert_erase hl]
  have u := card_union_add_card_inter l ((C.erase l).biUnion id)
  rw [e,c.thirty] at u
  rw [card_sdiff,inter_comm]
  omega

theorem Carrier.share (h : Data X R S) (c : Carrier X C) (hx : x ∈ R) :
    (S x ∩ C).card ≤ 3 := by
  obtain ⟨m,hm,xm⟩ := mem_biUnion.mp (c.core h hx)
  have ml := c.lines _ hm
  have co := h.cov x (h.sub hx)
  have ms : m ∉ S x := by
    intro mm
    have t : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨m,mm,xm⟩
    rw [co.2.2] at t
    exact notMem_erase _ _ t
  let P := m \ (C.erase m).biUnion id
  have inc : P.erase x ⊆ (S x \ C).biUnion (fun t => m ∩ t) := by
    intro y hy
    obtain ⟨ne,yp⟩ := mem_erase.mp hy
    obtain ⟨ym,out⟩ := mem_sdiff.mp yp
    have ys : y ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,ml.sub ym⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ys
    have nt : t ≠ m := fun e => ms (e ▸ ht)
    have no : t ∉ C := fun tc => out (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨nt,tc⟩,yt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,no⟩,mem_inter.mpr ⟨ym,yt⟩⟩
  have count := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    ml.overlap (co.2.1 _ (mem_sdiff.mp ht).1) fun e => ms (e.symm ▸ (mem_sdiff.mp ht).1))
  have sz : 5 ≤ P.card := c.priv h hm
  have lower : P.card ≤ (P.erase x).card + 1 := by
    by_cases xp : x ∈ P
    · rw [card_erase_of_mem xp]
      omega
    rw [erase_eq_of_notMem xp]
    omega
  rw [card_sdiff,inter_comm,co.1] at count
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-! A seven-point carrier with eleven users determines one omitted
carrier. Its additional users are precisely five private nodes on
that carrier. -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X l : F} {Z : F} {R W T : D} {S : Point → D}

theorem eleven_fourset (h : Data X Z S) (lines : ∀ t ∈ W, IsLine X t)
    (ls : l.card = 7) (us : (users X S l).card = 11)
    (tw : T ⊆ W) (lt : l ∈ T) (tc : T.card = 4)
    (eq : T.biUnion id = X \ users X S l) :
    ∀ m ∈ T.erase l, (m \ l).card = 6 ∧ (m \ (T.erase m).biUnion id) = m \ l := by
  have hl := lines l (tw lt)
  let Z := X \ (l ∪ users X S l)
  have c : Z.card = 18 := by
    have z := nonuser_card h.gc h.cov hl
    unfold Z; omega
  intro m hm
  obtain ⟨ne,mt⟩ := mem_erase.mp hm
  have upper : (m \ l).card ≤ 6 := by
    have inc : m \ l ⊆ Z ∩ m := by
      intro p hp
      obtain ⟨pm,pl⟩ := mem_sdiff.mp hp
      have pu : p ∈ T.biUnion id := mem_biUnion.mpr ⟨m,mt,pm⟩
      rw [eq] at pu
      obtain ⟨px,nu⟩ := mem_sdiff.mp pu
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨px,fun z => (mem_union.mp z).elim pl nu⟩,pm⟩
    exact (card_le_card inc).trans (eleven_trace_cap h hl ls us m (lines m (tw mt)))
  let B := (T.erase l).erase m
  have bc : B.card = 2 := by
    unfold B
    rw [card_erase_of_mem hm,card_erase_of_mem lt,tc]
  have small (t) (ht : t ∈ B) : (Z ∩ t).card ≤ 6 :=
    eleven_trace_cap h hl ls us t (lines t (tw (mem_of_mem_erase (mem_of_mem_erase ht))))
  have b := card_biUnion_le_card_mul B (fun t => Z ∩ t) 6 small
  let U := (T.erase m).biUnion id
  have inc : Z ⊆ (m \ U) ∪ B.biUnion (fun t => Z ∩ t) := by
    intro p hp
    obtain ⟨px,out⟩ := mem_sdiff.mp hp
    have pl : p ∉ l := fun hl => out (mem_union_left _ hl)
    by_cases pu : p ∈ U
    · obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pu
      have tl : t ≠ l := fun e => pl (e ▸ (show p ∈ t from pt))
      have tb : t ∈ B := mem_erase.mpr ⟨(mem_erase.mp ht).1,
        mem_erase.mpr ⟨tl,(mem_erase.mp ht).2⟩⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,tb,mem_inter.mpr ⟨hp,pt⟩⟩)
    have pt : p ∈ T.biUnion id := by
      rw [eq]
      exact mem_sdiff.mpr ⟨px,fun hu => out (mem_union_right _ hu)⟩
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pt
    have tm : t = m := by
      by_contra n
      exact pu (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨n,ht⟩,pt⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨tm ▸ (show p ∈ t from pt),pu⟩)
  have low := (card_le_card inc).trans (card_union_le _ _)
  have sub : m \ U ⊆ m \ l := sdiff_subset_sdiff Subset.rfl
    (fun _ hp => mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne.symm,lt⟩,hp⟩)
  have middle := card_le_card sub
  have hi : (m \ l).card ≤ (m \ U).card := by omega
  exact ⟨by omega,eq_of_subset_of_card_le sub hi⟩

theorem eleven_carrier (h : Data X Z S) (car : Carrier X R)
    (lr : l ∈ R) (ls : l.card = 7) (us : (users X S l).card = 11) :
    ∃ q ∈ R, q ≠ l ∧ ((R.erase q).biUnion id = X \ users X S l) ∧
      (q \ (R.erase q).biUnion id).card = 5 ∧
      users (R.biUnion id) S l = q \ (R.erase q).biUnion id ∧
      ∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧
        m \ ((R.erase q).erase m).biUnion id = m \ l := by
  have hl := car.lines l lr
  have cap : Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  obtain ⟨P,d,van,_⟩ := eleven_cubic h.gc cap h.cov hl ls us
  have np : P ≠ 0 := fun e => by rw [e] at d; simp at d
  have rk : finrank ℝ (I (X \ (l ∪ users X S l)) 4) = 3 := by
    rcases seven_caps h.gc cap h.cov hl ls (by omega) with
      ⟨_,_,_,_,_,bad⟩ | ⟨_,_,good,_⟩ | ⟨bad,_⟩
    · omega
    · exact good
    · omega
  obtain ⟨u,hu⟩ := eqs_exist X
  have lines : ∀ t ∈ R.erase l, IsLine X t := fun t ht => car.lines t (mem_of_mem_erase ht)
  have fac : P ∣ lp u (R.erase l) := by
    apply saturated_dvd (d := 1) (n := 4) np (by omega) van rk
    · have s := partner_product (D := R.erase l) (u := u)
        (fun t ht => (hu t (lines t ht)).1)
      exact s.le.trans (by rw [card_erase_of_mem lr,car.five])
    intro p hp
    obtain ⟨px,no⟩ := mem_sdiff.mp hp
    have pa : p ∈ R.biUnion id := by
      by_contra na
      exact no (mem_union_right _ (mem_filter.mpr ⟨px,car.cover h p (mem_sdiff.mpr ⟨px,na⟩) lr⟩))
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp pa
    have ne : m ≠ l := fun e => no (mem_union_left _ (e ▸ (show p ∈ m from pm)))
    exact (hu.zero lines px).mpr (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ne,hm⟩,pm⟩)
  obtain ⟨G,gs,g,on,_⟩ := hu.split lines fac
  let T := insert l G
  have tr : T ⊆ R := insert_subset_iff.mpr ⟨lr,gs.trans (erase_subset ..)⟩
  have tc : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (fun hl => notMem_erase _ _ (gs hl)),g,d]
  have lt : l ∈ T := mem_insert_self ..
  have hi := h.four T (fun t ht => car.lines t (tr ht)) tc.le
  have inc : X \ users X S l ⊆ T.biUnion id := by
    intro p hp
    obtain ⟨px,nu⟩ := mem_sdiff.mp hp
    unfold T
    rw [biUnion_insert,id_eq]
    by_cases pl : p ∈ l
    · exact mem_union_left _ pl
    exact mem_union_right _ ((on p px).mp (van p
      (mem_sdiff.mpr ⟨px,fun z => (mem_union.mp z).elim pl nu⟩)))
  have cnt : (X \ users X S l).card = 25 := by
    have incU : users X S l ⊆ X := filter_subset _ _
    rw [card_sdiff_of_subset incU,h.gc.1,us]
  have eq := eq_of_subset_of_card_le inc (hi.trans cnt.ge)
  have full : (T.biUnion id).card = 25 := eq ▸ cnt
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (R \ T).card = 1 by
    rw [card_sdiff_of_subset tr,car.five,tc])
  obtain ⟨qr,qt⟩ := mem_sdiff.mp (show q ∈ R \ T by rw [hq];simp)
  have te : T = R.erase q :=
    eq_of_subset_of_card_le (fun t ht =>
      mem_erase.mpr ⟨fun a => qt (a ▸ ht),tr ht⟩)
      (by rw [card_erase_of_mem qr,car.five,tc])
  refine ⟨q,qr,fun e => qt (e.symm ▸ lt),?_⟩
  rw [← te]
  have all : R.biUnion id = q ∪ T.biUnion id := by
    change R.biUnion id = id q ∪ T.biUnion id
    rw [te,← biUnion_insert,insert_erase qr]
  have pc : (q \ T.biUnion id).card = 5 := by
    have a := card_union_add_card_inter q (T.biUnion id)
    rw [← all, car.thirty] at a
    rw [card_sdiff,inter_comm]
    omega
  refine ⟨eq.symm,pc,?_,eleven_fourset h car.lines ls us tr lt tc eq.symm⟩
  ext p
  constructor
  · intro hp
    obtain ⟨pa,used⟩ := mem_filter.mp hp
    have pu : p ∈ users X S l := mem_filter.mpr ⟨car.sub pa,used⟩
    have out : p ∉ T.biUnion id := by
      rw [← eq]; exact fun z => (mem_sdiff.mp z).2 pu
    rw [all] at pa
    exact mem_sdiff.mpr ⟨(mem_union.mp pa).resolve_right out,out⟩
  intro hp
  obtain ⟨pq,out⟩ := mem_sdiff.mp hp
  have pa : p ∈ R.biUnion id := mem_biUnion.mpr ⟨q,qr,pq⟩
  have pu : p ∈ users X S l := by
    by_contra no
    exact out (inc (mem_sdiff.mpr ⟨car.sub pa,no⟩))
  exact mem_filter.mpr ⟨pa,(mem_filter.mp pu).2⟩


end OMA.S_g_gasca_maeztu_7.ClusterCharge

/-!
A saturated seven-node carrier cannot participate in any exceptional
six-line witness. Its users within the covered set lie on one other
carrier. A sixth-degree maximal union leaves a noncollinear triple.
-/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l : F} {Z : F} {R W : D} {S : Point → D} {x : Point}

theorem witness_inside (h : Data X Z S) (car : Carrier X R)
 (hw : Witness X Z S l W) :
    X \ W.biUnion id ⊆ R.biUnion id := by
  intro y hy
  by_contra out
  have ys := (hw.maximal h).off_users h.gc h.cov (by rw [hw.2.1]; decide) |>.2 y hy
  have u := card_le_card (union_subset ys (car.cover h y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,out⟩)))
  obtain ⟨_,w,_,z,hz,ws⟩ := hw
  have i := card_le_card (inter_subset_inter ws (Subset.rfl : R ⊆ R))
  have e := card_union_add_card_inter W R
  have a := car.share h hz
  have b := (h.cov y (mem_sdiff.mp hy).1).1
  have c := car.five
  omega

theorem no_hot_carrier_witness (h : Data X Z S) (car : Carrier X R)

    (lr : l ∈ R) (ls : l.card = 7) (us : (users X S l).card = 11)
    (hw : Witness X Z S l W) : False := by
  obtain ⟨q,qr,_,_,_,eq,_⟩ := eleven_carrier h car lr ls us
  have mw := hw.maximal h
  have inc : X ⊆ (insert q W).biUnion id := by
    rw [biUnion_insert,id_eq]
    intro y hy
    by_cases yw : y ∈ W.biUnion id
    · exact mem_union_right _ yw
    have miss := mem_sdiff.mpr ⟨hy,yw⟩
    have ya := witness_inside h car hw miss
    have used := (witness_triple h hw).2 miss
    have yu : y ∈ users (R.biUnion id) S l :=
      mem_filter.mpr ⟨ya,(mem_filter.mp used).2⟩
    rw [eq] at yu
    exact mem_union_left _ (mem_sdiff.mp yu).1
  have low := card_le_card inc
  rw [h.gc.1] at low
  have nq : q ∉ W := by
    intro qw
    rw [insert_eq_of_mem qw,hw.2.2.1] at low
    omega
  have sz : (insert q W).card = 7 := by rw [card_insert_of_notMem nq,hw.2.1]
  have cap := union_lines_capacity h.gc sz.le (by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact car.lines _ qr
    exact mw.1 _ ha)
  rw [sz] at cap
  change _ + 1 ≤ 36 at cap
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l : F} {C W : D} {S : Point → D} {x : Point}

theorem Carrier.users_inside (h : Data X R S) (c : Carrier X C) (hl : l ∈ C) :
    (users (C.biUnion id) S l).card + 6 ≤ (users X S l).card := by
  have inc : users (C.biUnion id) S l ∪ (X \ C.biUnion id) ⊆ users X S l := by
    refine union_subset ?_ (fun _ hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,c.cover h _ hy hl⟩)
    exact fun _ hy => mem_filter.mpr ⟨c.sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have dis : Disjoint (users (C.biUnion id) S l) (X \ C.biUnion id) :=
    disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hz).2 (mem_filter.mp hy).1
  have sz := card_le_card inc
  rw [card_union_of_disjoint dis,c.out_count h] at sz
  exact sz

theorem Carrier.paid_split (h : Data X R S) (c : Carrier X C) (hl : l ∈ C) :
    (paid R S l).card + (users (C.biUnion id \ R) S l).card + 6 ≤ (users X S l).card := by
  have inc : paid R S l ∪ users (C.biUnion id \ R) S l ⊆ users (C.biUnion id) S l := by
    refine union_subset ?_ (fun _ hy =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩)
    exact fun _ hy => mem_filter.mpr ⟨c.core h (mem_filter.mp hy).1,active_sub (mem_filter.mp hy).2⟩
  have dis : Disjoint (paid R S l) (users (C.biUnion id \ R) S l) :=
    disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hy).1
  rw [← card_union_of_disjoint dis]
  exact (Nat.add_le_add (card_le_card inc) (Nat.le_refl 6)).trans (c.users_inside h hl)

theorem Carrier.six_regular (h : Data X R S) (c : Carrier X C) (hl : l ∈ C)
    (sz : l.card = 6) (hy : x ∈ paid R S l) : ¬ Special (S x) := by
  intro sp
  have hw : Witness X R S l (active S x) := paid_witness hy sp
  obtain ⟨n,w⟩ := witness_triple h hw
  have inc : X \ (active S x).biUnion id ⊆ users (C.biUnion id) S l :=
    fun _ hz => mem_filter.mpr ⟨witness_inside h c hw hz,(mem_filter.mp (w hz)).2⟩
  have lo := card_le_card inc
  have hi := c.users_inside h hl
  have lim := h.lim l (c.lines _ hl)
  simp [sz] at lim
  omega

theorem Carrier.five_cost (h : Data X R S) (c : Carrier X C) (hl : l ∈ C)
    (sz : l.card = 5) : (∑ y ∈ paid R S l, charge X S y l) = 0 := by
  have lim := h.lim l (c.lines _ hl)
  simp [sz] at lim
  have pay := c.paid_split h hl
  have e := card_eq_zero.mp (show (paid R S l).card = 0 by omega)
  rw [e,sum_empty]

theorem Carrier.six_cost (h : Data X R S) (c : Carrier X C) (hl : l ∈ C)
    (sz : l.card = 6) : (∑ y ∈ paid R S l, charge X S y l) +
      2898 * (users (C.biUnion id \ R) S l).card ≤ 2898 := by
  have lim := h.lim l (c.lines _ hl)
  simp [sz] at lim
  have pay := c.paid_split h hl
  have b := sum_le_sum (s := paid R S l) (fun y hy =>
    charge_ord (X := X) (l := l) (c.six_regular h hl sz hy))
  rw [sum_const,smul_eq_mul] at b
  omega

theorem Carrier.seven_hot (h : Data X R S) (c : Carrier X C) (hl : l ∈ C)
    (sz : l.card = 7) (us : (users X S l).card = 11) :
    (∑ y ∈ paid R S l, charge X S y l) + 2898 * (users (C.biUnion id \ R) S l).card ≤ 14490 := by
  have pay := c.paid_split h hl
  have reg (y) (hy : y ∈ paid R S l) : ¬ Special (S y) :=
    fun sp => no_hot_carrier_witness h c hl sz us (paid_witness hy sp)
  have b := sum_le_sum (s := paid R S l) (fun y hy =>
    charge_ord (X := X) (l := l) (reg y hy))
  rw [sum_const,smul_eq_mul] at b
  omega

theorem Carrier.seven_cold (h : Data X R S) (c : Carrier X C) (hl : l ∈ C)
    (sz : l.card = 7) (us : (users X S l).card ≠ 11) :
    (∑ y ∈ paid R S l, charge X S y l) + 3593 * (users (C.biUnion id \ R) S l).card ≤ 10779 := by
  have pay := c.paid_split h hl
  have n := no_ten h (c.lines _ hl) sz
  have lim := h.lim l (c.lines _ hl)
  rw [if_pos sz] at lim
  have top (y) (_hy : y ∈ paid R S l) : charge X S y l ≤ 3593 := by
    simp only [charge,ecost]
    split_ifs <;> omega
  have b := sum_le_sum top
  rw [sum_const,smul_eq_mul] at b
  omega

noncomputable def price (X : F) (S : Point → D) (l : F) : ℕ :=
  if l.card = 7 then (if (users X S l).card = 11 then 14490 else 10779)
  else if l.card = 6 then 2898 else 0

theorem Carrier.cost (h : Data X R S) (c : Carrier X C) (hl : l ∈ C) :
    (∑ y ∈ paid R S l, charge X S y l) + 2898 * (users (C.biUnion id \ R) S l).card ≤ price X S l := by
  have hi := h.cap _ (c.lines _ hl)
  have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
  rcases (show l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with a|a|a
  · have lim := h.lim l (c.lines _ hl)
    simp [a] at lim
    have pay := c.paid_split h hl
    have e := c.five_cost h hl a
    have n : (users (C.biUnion id \ R) S l).card = 0 := by omega
    rw [e,n]
    simp
  · simpa [price,a] using c.six_cost h hl a
  by_cases hot : (users X S l).card = 11
  · simpa [price,a,hot] using c.seven_hot h hl a hot
  have lim := c.seven_cold h hl a hot
  simp [price,a,hot]
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24ASecant === -/

/-!
# Counting external secants of the missed six

Each of the six missed points uses two extra lines. Every triple side has
three users and every ordinary pair at most one. Thus the lines with some
user account for at least twelve of the fifteen pairs. In addition, three
distinct triple sides account for nine of the fifteen pairs.
-/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X B : F} {R : D} {S : Point → D}

namespace Secants

theorem pair_budget (six : B.card = 6) (L : D)
    (lines : ∀ l ∈ L, IsLine X l) :
    (∑ l ∈ L, (l ∩ B).card.choose 2) ≤ 15 := by
  let pairs := fun l : F => (l ∩ B).powersetCard 2
  have dis : Set.PairwiseDisjoint (↑L : Set F) pairs := by
    intro l hl m hm ne
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨ps,sz⟩ := mem_powersetCard.mp hp
    obtain ⟨qs,_⟩ := mem_powersetCard.mp hq
    have pm : p ⊆ l ∩ m :=
      subset_inter (ps.trans inter_subset_left) (qs.trans inter_subset_left)
    have b := (card_le_card pm).trans ((lines l hl).overlap (lines m hm) ne)
    omega
  have sub : L.biUnion pairs ⊆ B.powersetCard 2 := by
    intro p hp
    obtain ⟨l,_,pl⟩ := mem_biUnion.mp hp
    obtain ⟨s,sz⟩ := mem_powersetCard.mp pl
    exact mem_powersetCard.mpr ⟨s.trans inter_subset_right,sz⟩
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  simp only [pairs,card_powersetCard,six] at le
  exact le

theorem charge (six : B.card = 6) (L T : D)
    (lines : ∀ l ∈ L, IsLine X l)
    (sec : ∀ l ∈ T, IsLine X l ∧ 2 ≤ (l ∩ B).card)
    (dis : Disjoint L T) :
    (∑ l ∈ L, (l ∩ B).card.choose 2) + T.card ≤ 15 := by
  have all : ∀ l ∈ L ∪ T, IsLine X l := fun l hl =>
    (mem_union.mp hl).elim (lines l) fun e => (sec l e).1
  have cost := pair_budget six _ all
  rw [sum_union dis] at cost
  have pos (l) (hl : l ∈ T) : 1 ≤ (l ∩ B).card.choose 2 :=
    Nat.choose_pos (sec l hl).2
  have le := sum_le_sum pos
  rw [sum_const,smul_eq_mul,mul_one] at le
  omega

theorem triple_users {l : F} (h : Data X Z S) (car : Carrier X R)

    (six : (X \ R.biUnion id).card = 6)
    (ll : IsLine X l) (sz : (l ∩ (X \ R.biUnion id)).card = 3) :
    (users (X \ R.biUnion id) S l).card = 3 := by
  let Y := X \ R.biUnion id
  have eq : users Y S l = Y \ l := by
    ext x
    simp only [users,mem_filter,mem_sdiff]
    refine and_congr_right fun hx => ?_
    have xy : x ∈ X := (mem_sdiff.mp hx).1
    obtain ⟨sc,sl,cov⟩ := h.cov x xy
    constructor
    · intro used xl
      have m : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l,used,xl⟩
      rw [cov] at m
      exact notMem_erase _ _ m
    intro off
    by_contra missing
    have sub : l ∩ Y ⊆ (S x \ R).biUnion (fun t => l ∩ t) := by
      intro y hy
      obtain ⟨yl,yy⟩ := mem_inter.mp hy
      have ym : y ∈ (S x).biUnion id := by
        rw [cov]
        exact mem_erase.mpr ⟨fun e => off (e ▸ yl),(mem_sdiff.mp yy).1⟩
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ym
      have tr : t ∉ R := fun a => (mem_sdiff.mp yy).2 (mem_biUnion.mpr ⟨t,a,yt⟩)
      exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,tr⟩,mem_inter.mpr ⟨yl,yt⟩⟩
    have small (t) (ht : t ∈ S x \ R) : (l ∩ t).card ≤ 1 := by
      have u := (mem_sdiff.mp ht).1
      exact ll.overlap (sl t u) fun e => missing (e.symm ▸ u)
    have cnt := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum small)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (car.cover h x hx),sc,car.five] at cnt
    change (l ∩ Y).card = 3 at sz
    omega
  change (users Y S l).card = 3
  rw [eq]
  have cnt := card_sdiff_add_card_inter Y l
  rw [inter_comm] at cnt
  change Y.card = 6 at six
  change (l ∩ Y).card = 3 at sz
  omega

theorem companion (h : Data X Z S) (car : Carrier X R)
    {l : F} (lr : l ∉ R) {x : Point} (hx : x ∈ users (X \ R.biUnion id) S l) :
    x ∈ (X \ R.biUnion id) \ l ∧
    ∃ m, IsLine X m ∧ x ∉ m ∧ (((X \ R.biUnion id) \ l).erase x) ⊆ m := by
  obtain ⟨xb,lx⟩ := mem_filter.mp hx
  obtain ⟨sc,sl,cov⟩ := h.cov x (mem_sdiff.mp xb).1
  have off (t) (ht : t ∈ S x) : x ∉ t := by
    intro a
    have m : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,ht,a⟩
    rw [cov] at m
    exact notMem_erase _ _ m
  have le : insert l R ⊆ S x := insert_subset lx (car.cover h x xb)
  have one : (S x \ insert l R).card = 1 := by
    rw [card_sdiff_of_subset le,sc,card_insert_of_notMem lr,car.five]
  obtain ⟨m,e⟩ := card_eq_one.mp one
  have mx : m ∈ S x := (mem_sdiff.mp (show m ∈ S x \ insert l R by rw [e]; simp)).1
  refine ⟨mem_sdiff.mpr ⟨xb,off l lx⟩,m,sl m mx,off m mx,?_⟩
  intro y hy
  obtain ⟨ne,hb⟩ := mem_erase.mp hy
  obtain ⟨yy,yl⟩ := mem_sdiff.mp hb
  obtain ⟨yx,ya⟩ := mem_sdiff.mp yy
  have ym : y ∈ (S x).biUnion id := by rw [cov]; exact mem_erase.mpr ⟨ne,yx⟩
  obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ym
  have ts : t ∈ S x \ insert l R := by
    refine mem_sdiff.mpr ⟨ht,fun a => ?_⟩
    rcases mem_insert.mp a with eq | r
    · exact yl (eq ▸ (show y ∈ t from yt))
    exact ya (mem_biUnion.mpr ⟨t,r,yt⟩)
  rw [e,mem_singleton] at ts
  exact ts ▸ (show y ∈ t from yt)

theorem charge_user (h : Data X Z S) (car : Carrier X R)
    (six : (X \ R.biUnion id).card = 6)
    (cap : ∀ l, IsLine X l → (l ∩ (X \ R.biUnion id)).card ≤ 3)
    {l : F} (lr : l ∉ R) (ll : IsLine X l) :
    (users (X \ R.biUnion id) S l).card ≤ (l ∩ (X \ R.biUnion id)).card.choose 2 := by
  let Y := X \ R.biUnion id
  have c : (l ∩ Y).card ≤ 3 := cap l ll
  by_cases sz : (l ∩ Y).card = 3
  · rw [triple_users h car six ll sz,sz]
    decide
  have lower {x} (hx : x ∈ users Y S l) : (Y \ l).card = 4 := by
    obtain ⟨xd,m,ml,_,sub⟩ := companion h car lr hx
    have cnt := card_sdiff_add_card_inter Y l
    rw [inter_comm] at cnt
    have ip : ((Y \ l).erase x) ⊆ m ∩ Y :=
      subset_inter sub ((erase_subset _ _).trans sdiff_subset)
    have a := (card_le_card ip).trans (cap m ml)
    rw [card_erase_of_mem xd] at a
    change Y.card = 6 at six
    change (Y \ l).card - 1 ≤ 3 at a
    omega
  rcases (users Y S l).eq_empty_or_nonempty with e | non
  · rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz⟩ := non
  have ds := lower hz
  have two : (l ∩ Y).card = 2 := by
    have cnt := card_sdiff_add_card_inter Y l
    rw [inter_comm] at cnt
    change Y.card = 6 at six
    omega
  rw [two,Nat.choose_self]
  refine card_le_one.mpr ?_
  intro x hx y hy
  by_contra xy
  obtain ⟨xd,m,ml,_,subm⟩ := companion h car lr hx
  obtain ⟨yd,n,nl,yn,subn⟩ := companion h car lr hy
  have small : (((Y \ l).erase x).erase y) ⊆ m ∩ n := by
    refine subset_inter ((erase_subset _ _).trans subm) ?_
    intro w hw
    obtain ⟨wy,wx⟩ := mem_erase.mp hw
    exact subn (mem_erase.mpr ⟨wy,(mem_erase.mp wx).2⟩)
  have ym := mem_erase.mpr ⟨Ne.symm xy,yd⟩
  have ne : m ≠ n := fun e => yn (e ▸ subm ym)
  have b := (card_le_card small).trans (ml.overlap nl ne)
  rw [card_erase_of_mem ym,card_erase_of_mem xd,ds] at b
  omega

theorem twelve (h : Data X Z S) (car : Carrier X R)
    (six : (X \ R.biUnion id).card = 6)
    (cap : ∀ l, IsLine X l → (l ∩ (X \ R.biUnion id)).card ≤ 3) :
    let Y := X \ R.biUnion id
    let E := Y.biUnion fun x => S x \ R
    (∀ l ∈ E, IsLine X l) ∧
    (∀ l ∈ E, 0 < (users Y S l).card) ∧
    12 ≤ ∑ l ∈ E, (l ∩ Y).card.choose 2 := by
  intro Y E
  have facts (l) (hl : l ∈ E) : IsLine X l ∧ l ∉ R ∧ 0 < (users Y S l).card := by
    obtain ⟨x,hx,tl⟩ := mem_biUnion.mp hl
    obtain ⟨lx,lr⟩ := mem_sdiff.mp tl
    exact ⟨(h.cov x (mem_sdiff.mp hx).1).2.1 l lx,lr,
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,lx⟩⟩⟩
  refine ⟨fun l hl => (facts l hl).1,fun l hl => (facts l hl).2.2,?_⟩
  have count : (∑ l ∈ E, (users Y S l).card) = 12 := by
    simp only [users,card_filter]
    rw [sum_comm]
    have eq (x) (hx : x ∈ Y) : E.filter (fun l => l ∈ S x) = S x \ R := by
      ext l
      rw [mem_filter,mem_sdiff]
      exact ⟨fun a => ⟨a.2,(facts l a.1).2.1⟩,fun a =>
        ⟨mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr a⟩,a.1⟩⟩
    calc
      _ = ∑ _ ∈ Y, (2 : ℕ) := by
        refine sum_congr rfl fun x hx => ?_
        rw [← card_filter,eq x hx,card_sdiff_of_subset (car.cover h x hx),
          (h.cov x (mem_sdiff.mp hx).1).1,car.five]
      _ = 12 := by rw [sum_const,smul_eq_mul,six]
  rw [← count]
  exact sum_le_sum fun l hl => charge_user h car six cap (facts l hl).2.1 (facts l hl).1

theorem triples (h : Data X Z S) (car : Carrier X R) :
    let Y := X \ R.biUnion id
    let M := (traces X).filter fun l => (l ∩ Y).card = 3
    (∀ l, IsLine X l → (l ∩ Y).card ≤ 3) ∧
    9 ≤ ∑ l ∈ M, (l ∩ Y).card.choose 2 := by
  intro Y M
  have non (l) (hl : l ∈ R) : l.Nonempty := by
    have a := (car.priv h hl).trans (card_le_card sdiff_subset)
    exact card_pos.mp (by omega)
  obtain ⟨_,cap,low,_⟩ :=
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual
      h.gc R car.five car.thirty car.lines non
  refine ⟨cap,?_⟩
  let T := Y.powerset.filter fun l => IsLine Y l ∧ l.card = 3
  have lower : 3 ≤ T.card := low.1
  have sub : T ⊆ M.image (fun l => l ∩ Y) := by
    intro l hl
    obtain ⟨_,⟨u,hu,eq⟩,size⟩ := mem_filter.mp hl
    have e : lineSet X u ∩ Y = l := by
      rw [eq]
      ext x
      simp only [lineSet,mem_inter,mem_filter]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨(mem_sdiff.mp a.1).1,a.2⟩,a.1⟩⟩
    exact mem_image.mpr ⟨lineSet X u,mem_filter.mpr
      ⟨trace_mem.mpr ⟨u,hu,rfl⟩,by rw [e,size]⟩,e⟩
  have le := lower.trans ((card_le_card sub).trans card_image_le)
  calc
    9 ≤ ∑ _ ∈ M, (3 : ℕ) := by rw [sum_const,smul_eq_mul]; omega
    _ = _ := by
      refine sum_congr rfl fun l hl => ?_
      rw [(mem_filter.mp hl).2]
      decide
end Secants

theorem Carrier.cross_le (car : Carrier X R) {l : F} (hl : IsLine X l) (lr : l ∉ R) :
    (l ∩ R.biUnion id).card ≤ 5 := by
  have inc : l ∩ R.biUnion id ⊆ R.biUnion (fun t => l ∩ t) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨t,tr,xt⟩ := mem_biUnion.mp b
    exact mem_biUnion.mpr ⟨t,tr,mem_inter.mpr ⟨a,xt⟩⟩
  have le := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    hl.overlap (car.lines _ ht) fun e => lr (e.symm ▸ ht))
  simpa [car.five] using le

theorem Carrier.sec (car : Carrier X R) {l : F} (hl : IsLine X l) (lr : l ∉ R)
    (ls : l.card = 7) : 2 ≤ (l ∩ (X \ R.biUnion id)).card := by
  have hi := car.cross_le hl lr
  have sz := card_sdiff_add_card_inter l (R.biUnion id)
  have inc : l \ R.biUnion id ⊆ l ∩ (X \ R.biUnion id) :=
    fun _ hx => mem_inter.mpr ⟨(mem_sdiff.mp hx).1,
      mem_sdiff.mpr ⟨hl.sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩⟩
  exact le_trans (by omega : 2 ≤ (l \ R.biUnion id).card) (card_le_card inc)

theorem secant_cost (h : Data X Z S) (car : Carrier X R)


    (T : D) (gd : ∀ l ∈ T, IsLine X l ∧ l ∉ R ∧ l.card = 7) :
    (T.filter fun l => (users (X \ R.biUnion id) S l).card ≤ 1).card ≤ 6 ∧
    (T.filter fun l => (users (X \ R.biUnion id) S l).card = 0).card ≤ 3 := by
  let Y := X \ R.biUnion id
  let M := (traces X).filter fun l => (l ∩ Y).card = 3
  let E := Y.biUnion fun x => S x \ R
  have six : Y.card = 6 := car.out_count h
  have good (l) (hl : l ∈ T) : IsLine X l ∧ 2 ≤ (l ∩ Y).card :=
    ⟨(gd l hl).1,car.sec (gd l hl).1 (gd l hl).2.1 (gd l hl).2.2⟩
  obtain ⟨cap,trip⟩ := Secants.triples h car
  obtain ⟨lines,pos,mass⟩ := Secants.twelve h car six cap
  constructor
  · let P := T.filter fun l => (users Y S l).card ≤ 1
    have lin (l) (hl : l ∈ M) : IsLine X l := trace_mem.mp (mem_filter.mp hl).1
    have dis : Disjoint M P := by
      refine disjoint_left.mpr fun l lm lp => ?_
      have a : (users Y S l).card = 3 :=
        Secants.triple_users h car six (lin l lm) (mem_filter.mp lm).2
      have b := (mem_filter.mp lp).2
      omega
    have cost := Secants.charge six M P lin (fun l hl => good l (mem_filter.mp hl).1) dis
    change 9 ≤ ∑ l ∈ M, (l ∩ Y).card.choose 2 at trip
    change P.card ≤ 6
    omega
  · let P := T.filter fun l => (users Y S l).card = 0
    have dis : Disjoint E P := by
      refine disjoint_left.mpr fun l le lp => ?_
      have a : 0 < (users Y S l).card := pos l le
      have b := (mem_filter.mp lp).2
      omega
    have cost := Secants.charge six E P lines (fun l hl => good l (mem_filter.mp hl).1) dis
    change 12 ≤ ∑ l ∈ E, (l ∩ Y).card.choose 2 at mass
    change P.card ≤ 3
    omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X : F} {R : D} {S : Point → D}

theorem three_sides (h : Data X Z S) (car : Carrier X R)
     :
    ∃ T : D, T.card = 3 ∧ ∀ l ∈ T,
      IsLine X l ∧ l ∉ R ∧ 3 ≤ l.card ∧ 3 ≤ (users (X \ R.biUnion id) S l).card := by
  let Y := X \ R.biUnion id
  let M := (traces X).filter fun l => (l ∩ Y).card = 3
  have six : Y.card = 6 := car.out_count h
  obtain ⟨_,trip⟩ := Secants.triples h car
  change 9 ≤ ∑ l ∈ M, (l ∩ Y).card.choose 2 at trip
  have val (l) (hl : l ∈ M) : (l ∩ Y).card.choose 2 = 3 := by
    rw [(mem_filter.mp hl).2]
    decide
  rw [sum_congr rfl val,sum_const,smul_eq_mul] at trip
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
  refine ⟨T,tc,?_⟩
  intro l hl
  obtain ⟨lt,eq⟩ := mem_filter.mp (ts hl)
  have ll := trace_mem.mp lt
  have outside : l ∉ R := by
    intro lr
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (l ∩ Y).card by rw [eq]; decide)
    obtain ⟨xl,xy⟩ := mem_inter.mp hx
    exact (mem_sdiff.mp xy).2 (mem_biUnion.mpr ⟨l,lr,xl⟩)
  exact ⟨ll,outside,eq.ge.trans (card_le_card inter_subset_left),
    (Secants.triple_users h car six ll eq).ge⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24LGCPair === -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X Y a b : F} {R C T : D} {S : Point → D}

/-- A two-point trace with no residual users must meet every triple side:
otherwise the pair and the triple complete the five carriers to a cover. -/
theorem idle_meets (h : Data X Z S) (car : Carrier X R)
    (al : IsLine X a) (out : a ∉ R) (ca : (a ∩ (X \ R.biUnion id)).card = 2)
    (zero : (users (X \ R.biUnion id) S a).card = 0)
    (bl : IsLine X b) (cb : (b ∩ (X \ R.biUnion id)).card = 3) :
    ∃ y ∈ X \ R.biUnion id, y ∈ a ∧ y ∈ b := by
  let Y := X \ R.biUnion id
  by_contra! bad
  have dis : Disjoint (a ∩ Y) (b ∩ Y) :=
    disjoint_left.mpr fun y ha hb => bad y (mem_inter.mp ha).2
      (mem_inter.mp ha).1 (mem_inter.mp hb).1
  have br : b ∉ R := by
    intro hb
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (b ∩ Y).card from by rw [show (b ∩ Y).card = 3 from cb]; decide)
    exact (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_biUnion.mpr ⟨b,hb,(mem_inter.mp hx).1⟩)
  have ne : a ≠ b := fun e => by rw [e] at ca; omega
  let P := insert a (insert b R)
  have pc : P.card = 7 := by
    unfold P
    rw [card_insert_of_notMem (by simp [ne,out]),card_insert_of_notMem br,car.five]
  have eq : P.biUnion id = R.biUnion id ∪ ((a ∩ Y) ∪ (b ∩ Y)) := by
    simp only [P,biUnion_insert,id_eq]
    ext y
    have asub : y ∈ a → y ∈ X := fun e => al.sub e
    have bsub : y ∈ b → y ∈ X := fun e => bl.sub e
    simp only [Y,mem_union,mem_inter,mem_sdiff]
    tauto
  have dis' : Disjoint (R.biUnion id) ((a ∩ Y) ∪ (b ∩ Y)) := by
    refine disjoint_left.mpr fun y yr hu => ?_
    rcases mem_union.mp hu with hy|hy <;> exact (mem_sdiff.mp (mem_inter.mp hy).2).2 yr
  have m : MaxUnion X P := by
    constructor
    · intro l hl
      simp only [P,mem_insert] at hl
      rcases hl with rfl|rfl|e
      · exact al
      · exact bl
      exact car.lines _ e
    rw [eq,card_union_of_disjoint dis',card_union_of_disjoint dis,pc,car.thirty]
    change 30 + ((a ∩ (X \ R.biUnion id)).card + (b ∩ (X \ R.biUnion id)).card) + _ = _
    rw [ca,cb]
    decide
  obtain ⟨count,use⟩ := m.off_users h.gc h.cov pc.le
  rw [pc] at count
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (X \ P.biUnion id).card by rw [count]; decide)
  have sub : R.biUnion id ⊆ P.biUnion id := by rw [eq]; exact subset_union_left
  have inY : y ∈ Y := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun e => (mem_sdiff.mp hy).2 (sub e)⟩
  have pos := card_pos.mpr (show (users (X \ R.biUnion id) S a).Nonempty from
    ⟨y,mem_filter.mpr ⟨inY,use y hy (mem_insert_self ..)⟩⟩)
  omega

/-- Two distinct ordinary pairs meeting every triple side of a six-set
are disjoint. At a shared point there would be at most one triple side
through that point and at most one avoiding it. -/
theorem pair_apart (yc : Y.card = 6)
    (al : IsLine X a) (ca : (a ∩ Y).card = 2)
    (bl : IsLine X b) (cb : (b ∩ Y).card = 2) (ab : a ≠ b)
    (tc : 3 ≤ T.card) (sides : ∀ l ∈ T, IsLine X l ∧ (l ∩ Y).card = 3 ∧
      (∃ y ∈ Y, y ∈ a ∧ y ∈ l) ∧ (∃ y ∈ Y, y ∈ b ∧ y ∈ l)) :
    Disjoint (a ∩ Y) (b ∩ Y) := by
  apply disjoint_left.mpr
  intro y ha hb
  obtain ⟨ya,yy⟩ := mem_inter.mp ha
  have yb := (mem_inter.mp hb).1
  let N := (a ∩ Y) ∪ (b ∩ Y)
  have ns : N ⊆ Y := union_subset inter_subset_right inter_subset_right
  have yn : y ∈ N := mem_union_left _ ha
  have nc : N.card = 3 := by
    have pos : 0 < ((a ∩ Y) ∩ (b ∩ Y)).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨ha,hb⟩⟩
    have inc : (a ∩ Y) ∩ (b ∩ Y) ⊆ a ∩ b :=
      subset_inter (inter_subset_left.trans inter_subset_left)
        (inter_subset_right.trans inter_subset_left)
    have hi := (card_le_card inc).trans (al.overlap bl ab)
    have eq := card_union_add_card_inter (a ∩ Y) (b ∩ Y)
    unfold N
    omega
  have large (l) (hl : l ∈ T) (yl : y ∈ l) : 2 ≤ ((l ∩ Y) \ N).card := by
    obtain ⟨ll,lc,_⟩ := sides l hl
    have la : l ≠ a := fun e => by rw [e] at lc; omega
    have lb : l ≠ b := fun e => by rw [e] at lc; omega
    have ss : (l ∩ Y) ∩ N ⊆ {y} := by
      intro x hx
      obtain ⟨xm,xn⟩ := mem_inter.mp hx
      apply mem_singleton.mpr
      rcases mem_union.mp xn with xa|xb
      · exact card_le_one.mp (ll.overlap al la) x
          (mem_inter.mpr ⟨(mem_inter.mp xm).1,(mem_inter.mp xa).1⟩) y (mem_inter.mpr ⟨yl,ya⟩)
      exact card_le_one.mp (ll.overlap bl lb) x
        (mem_inter.mpr ⟨(mem_inter.mp xm).1,(mem_inter.mp xb).1⟩) y (mem_inter.mpr ⟨yl,yb⟩)
    have hi := card_le_card ss
    rw [card_singleton] at hi
    have := card_sdiff_add_card_inter (l ∩ Y) N
    omega
  have few : (T.filter fun l => y ∈ l).card ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    obtain ⟨lt,yl⟩ := mem_filter.mp hl
    obtain ⟨mt,ym⟩ := mem_filter.mp hm
    by_contra ne
    have dis : Disjoint ((l ∩ Y) \ N) ((m ∩ Y) \ N) := by
      apply disjoint_left.mpr
      intro z zl zm
      have overlap := (sides l lt).1.overlap (sides m mt).1 ne
      have e := card_le_one.mp overlap z (mem_inter.mpr
        ⟨(mem_inter.mp (mem_sdiff.mp zl).1).1,(mem_inter.mp (mem_sdiff.mp zm).1).1⟩)
        y (mem_inter.mpr ⟨yl,ym⟩)
      exact (mem_sdiff.mp zl).2 (e.symm ▸ yn)
    have inc : ((l ∩ Y) \ N) ∪ ((m ∩ Y) \ N) ⊆ Y \ N := union_subset
      (sdiff_subset_sdiff inter_subset_right Subset.rfl)
      (sdiff_subset_sdiff inter_subset_right Subset.rfl)
    have hi := card_le_card inc
    rw [card_union_of_disjoint dis,card_sdiff_of_subset ns,yc,nc] at hi
    have h1 := large l lt yl
    have h2 := large m mt ym
    omega
  have outside (l) (hl : l ∈ T) (no : y ∉ l) : N.erase y ⊆ l := by
    obtain ⟨_,_,⟨u,uy,ua,ul⟩,⟨v,vy,vb,vl⟩⟩ := sides l hl
    have aa : (a ∩ Y).erase y ⊆ l := by
      have eq : (a ∩ Y).erase y = {u} := Eq.symm (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨fun e => no (e ▸ ul),mem_inter.mpr ⟨ua,uy⟩⟩))
        (by rw [card_erase_of_mem ha,ca,card_singleton]))
      rw [eq]; exact singleton_subset_iff.mpr ul
    have bb : (b ∩ Y).erase y ⊆ l := by
      have eq : (b ∩ Y).erase y = {v} := Eq.symm (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨fun e => no (e ▸ vl),mem_inter.mpr ⟨vb,vy⟩⟩))
        (by rw [card_erase_of_mem hb,cb,card_singleton]))
      rw [eq]; exact singleton_subset_iff.mpr vl
    intro z hz
    obtain ⟨ne,zz⟩ := mem_erase.mp hz
    rcases mem_union.mp zz with xa|xb
    · exact aa (mem_erase.mpr ⟨ne,xa⟩)
    exact bb (mem_erase.mpr ⟨ne,xb⟩)
  have also : (T.filter fun l => y ∉ l).card ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    obtain ⟨lt,nl⟩ := mem_filter.mp hl
    obtain ⟨mt,nm⟩ := mem_filter.mp hm
    by_contra ne
    have hi := (card_le_card (subset_inter (outside l lt nl) (outside m mt nm))).trans
      ((sides l lt).1.overlap (sides m mt).1 ne)
    rw [card_erase_of_mem yn,nc] at hi
    omega
  have cnt := card_filter_add_card_filter_not (s := T) (fun l => y ∈ l)
  have arith (d e : ℕ) (f : d ≤ 1) (g : e ≤ 1) (eq : d + e = T.card) : False := by omega
  exact arith _ _ few also cnt

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24LGCPeak === -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X Y a b : F} {R C T : D} {S : Point → D}

theorem idle_two (h : Data X Z S) (car : Carrier X R)
    (al : IsLine X a) (ar : a ∉ R) (az : a.card = 7)
    (au : (users (X \ R.biUnion id) S a).card = 0) :
    (a ∩ (X \ R.biUnion id)).card = 2 := by
  have lo := car.sec al ar az
  have hi := (Secants.triples h car).1 a al
  by_contra bad
  have too := Secants.triple_users h car (car.out_count h) al (by omega)
  omega

theorem idle_apart (h : Data X Z S) (car : Carrier X R)
    (al : IsLine X a) (ar : a ∉ R) (az : a.card = 7)
    (au : (users (X \ R.biUnion id) S a).card = 0)
    (bl : IsLine X b) (br : b ∉ R) (bz : b.card = 7)
    (bu : (users (X \ R.biUnion id) S b).card = 0)
    (ab : a ≠ b) :
    Disjoint (a ∩ (X \ R.biUnion id)) (b ∩ (X \ R.biUnion id)) := by
  let Y := X \ R.biUnion id
  let M := (traces X).filter fun l => (l ∩ Y).card = 3
  obtain ⟨_,trip⟩ := Secants.triples h car
  change 9 ≤ ∑ l ∈ M, (l ∩ Y).card.choose 2 at trip
  have val (l) (hl : l ∈ M) : (l ∩ Y).card.choose 2 = 3 := by
    rw [(mem_filter.mp hl).2]
    decide
  rw [sum_congr rfl val,sum_const,smul_eq_mul] at trip
  have ca := idle_two h car al ar az au
  have cb := idle_two h car bl br bz bu
  refine pair_apart (car.out_count h) al ca bl cb ab (show 3 ≤ M.card by omega) ?_
  intro l hl
  obtain ⟨lt,eq⟩ := mem_filter.mp hl
  have ll := trace_mem.mp lt
  exact ⟨ll,eq,idle_meets h car al ar ca au ll eq,idle_meets h car bl br cb bu ll eq⟩

/-- The 24 common nodes allow the loss of at most one of the 25 cells. -/
theorem cross_once (h : Data X Z S) (car : Carrier X R) (other : Carrier X C)
    (dif : Disjoint R C) (large : 24 ≤ Z.card)
    {l m n : F} (lr : l ∈ R) (mr : m ∈ R) (nr : n ∈ R)
    (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (pm : ∃ x ∈ l ∩ m, x ∈ C.biUnion id)
    (pn : ∃ x ∈ l ∩ n, x ∈ C.biUnion id) : False := by
  let V := C.biUnion id
  let U := (R.erase m).erase n
  have uc : U.card = 3 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨mn.symm,nr⟩),card_erase_of_mem mr,car.five]
  have lu : l ∈ U := mem_erase.mpr ⟨ln,mem_erase.mpr ⟨lm,lr⟩⟩
  have cap (t) (tr : t ∈ R) : (t ∩ V).card ≤ 5 :=
    other.cross_le (car.lines _ tr) (disjoint_left.mp dif tr)
  have rem (t) (tr : t ∈ R) (pt : ∃ x ∈ l ∩ t, x ∈ V) : ((t ∩ V) \ l).card ≤ 4 := by
    obtain ⟨x,hx,xv⟩ := pt
    have pos := card_pos.mpr (show ((t ∩ V) ∩ l).Nonempty from
      ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx).2,xv⟩,(mem_inter.mp hx).1⟩⟩)
    have hi := cap t tr
    have eq := card_sdiff_add_card_inter (t ∩ V) l
    omega
  let A := U.biUnion fun t => t ∩ V
  have bound : A.card ≤ 15 := by
    have hi := card_biUnion_le_card_mul U (fun t => t ∩ V) 5
      (fun t ht => cap t (mem_of_mem_erase (mem_of_mem_erase ht)))
    rw [uc] at hi
    exact hi
  have sub : Z ⊆ A ∪ (((m ∩ V) \ l) ∪ ((n ∩ V) \ l)) := by
    intro x hx
    have xv : x ∈ V := other.core h hx
    by_cases xl : x ∈ l
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,lu,mem_inter.mpr ⟨xl,xv⟩⟩)
    obtain ⟨t,tr,xt⟩ := mem_biUnion.mp (car.core h hx)
    by_cases tm : t = m
    · subst t
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xt,xv⟩,xl⟩))
    by_cases tn : t = n
    · subst t
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xt,xv⟩,xl⟩))
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨t,mem_erase.mpr ⟨tn,mem_erase.mpr ⟨tm,tr⟩⟩,mem_inter.mpr ⟨xt,xv⟩⟩)
  have hi := (card_le_card sub).trans (card_union_le _ _)
  have hi' := card_union_le ((m ∩ V) \ l) ((n ∩ V) \ l)
  have p := rem m mr pm
  have q := rem n nr pn
  omega


/-- Every high member meets all other sevens except at most one.
A set of three with no residual users would lose at least two cells. -/
theorem idle_peak_le_two (h : Data X Z S) (car : Carrier X R) (other : Carrier X C)
    (dif : Disjoint R C) (large : 24 ≤ Z.card) (ts : T ⊆ R)
    (peak : ∀ l ∈ T, l.card = 7 ∧ (users X S l).card = 11 ∧
      (users (X \ C.biUnion id) S l).card = 0) : T.card ≤ 2 := by
  have touches (l m n) (lt : l ∈ T) (mt : m ∈ T) (nt : n ∈ T)
      (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n) :
      ¬ Disjoint l m ∨ ¬ Disjoint l n := by
    obtain ⟨ls,us,_⟩ := peak l lt
    obtain ⟨q,_,_,_,_,_,rest⟩ := eleven_carrier h car (ts lt) ls us
    have meet (k) (kt : k ∈ T) (lk : l ≠ k) (kq : k ≠ q) : ¬ Disjoint l k := by
      intro d
      have c := (rest k (mem_erase.mpr ⟨lk.symm,mem_erase.mpr ⟨kq,ts kt⟩⟩)).1
      rw [sdiff_eq_self_of_disjoint d.symm,(peak k kt).1] at c
      contradiction
    by_cases e : m = q
    · exact Or.inr (meet n nt ln (fun e' => mn (e.trans e'.symm)))
    exact Or.inl (meet m mt lm e)
  have within (l m) (lt : l ∈ T) (mt : m ∈ T) (lm : l ≠ m) (d : ¬ Disjoint l m) :
      ∃ x ∈ l ∩ m, x ∈ C.biUnion id := by
    obtain ⟨x,xl,xm⟩ := not_disjoint_iff.mp d
    refine ⟨x,mem_inter.mpr ⟨xl,xm⟩,?_⟩
    by_contra no
    have lo := car.lines l (ts lt)
    have mo := car.lines m (ts mt)
    obtain ⟨ls,_,lu⟩ := peak l lt
    obtain ⟨ms,_,mu⟩ := peak m mt
    have dis := idle_apart h other lo (disjoint_left.mp dif (ts lt)) ls lu
      mo (disjoint_left.mp dif (ts mt)) ms mu lm
    have xy : x ∈ X \ C.biUnion id := mem_sdiff.mpr ⟨lo.sub xl,no⟩
    exact disjoint_left.mp dis (mem_inter.mpr ⟨xl,xy⟩) (mem_inter.mpr ⟨xm,xy⟩)
  have isolated (l m n) (lt : l ∈ T) (mt : m ∈ T) (nt : n ∈ T)
      (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n) (d : ¬ Disjoint l m) : False := by
    rcases touches n l m nt lt mt ln.symm mn.symm lm with nl|nm
    · exact cross_once h car other dif large (ts lt) (ts mt) (ts nt) lm ln mn
        (within l m lt mt lm d) (within l n lt nt ln (fun e => nl e.symm))
    exact cross_once h car other dif large (ts mt) (ts lt) (ts nt) lm.symm mn ln
      (within m l mt lt lm.symm (fun e => d e.symm)) (within m n mt nt mn (fun e => nm e.symm))
  by_contra! many
  obtain ⟨U,ut,uc⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
  obtain ⟨l,m,n,lm,ln,mn,rfl⟩ := card_eq_three.mp uc
  have lt : l ∈ T := ut (by simp)
  have mt : m ∈ T := ut (by simp)
  have nt : n ∈ T := ut (by simp)
  exact (touches l m n lt mt nt lm ln mn).elim
    (isolated l m n lt mt nt lm ln mn) (isolated l n m lt nt mt ln lm mn.symm)


end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24LGCPin === -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X Y a b : F} {R C T : D} {S : Point → D}

variable {l m q r : F} {x : Point}
theorem eleven_forbids_partner (h : Data X Z S) (ls : l.card = 7)
    (us : (users X S l).card = 11) (ne : l ≠ m)
    (co : ∀ x ∈ users X S l, m ∈ S x) : False := by
  let B : D := {l,m}
  have common (x) (hx : x ∈ users X S l) : B ⊆ S x :=
    insert_subset_iff.mpr ⟨(mem_filter.mp hx).2,singleton_subset_iff.mpr (co x hx)⟩
  have cnt : B.card = 2 := card_pair ne
  obtain ⟨V,_,_,sz,_,n⟩ := excess_union h.gc h.cov (by omega) (by omega)
    (show l ∈ B from mem_insert_self ..) (by omega) common (by omega) (by rw [ls,us];decide)
  have t : V.card = 2 ∨ V.card = 3 := by omega
  rcases t with e | e <;> rw [e,us] at n <;> revert n <;> decide

theorem eleven_distinct (h : Data X Z S) (_hl : IsLine X l) (ls : l.card = 7)
    (us : (users X S l).card = 11) (_hm : IsLine X m) (_ms : m.card = 7)
    (_vs : (users X S m).card = 11) (ne : l ≠ m)
    (eq : X \ users X S l = X \ users X S m) : False := by
  apply eleven_forbids_partner h ls us ne
  intro x hx
  by_contra bad
  have out : x ∈ X \ users X S m :=
    mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun p => bad (mem_filter.mp p).2⟩
  rw [← eq] at out
  exact (mem_sdiff.mp out).2 hx

theorem six_alone (h : Data X Z S) (car : Carrier X R) (hx : x ∈ R.biUnion id)
    (lr : l ∈ R) (ls : l.card = 6) (lx : l ∈ S x) : S x ∩ R = {l} := by
  obtain ⟨sz,lines,cov⟩ := h.cov x (car.sub hx)
  have flat (a : F) (ha : a ∈ R) (b : F) (hb : b ∈ R) (d : F) (hd : d ∈ R)
      (asize : a.card = 7) (bsize : b.card = 7) (dsize : d.card = 7)
      (ab : Disjoint a b) (ad : Disjoint a d) (bd : Disjoint b d) : False := by
    have ne (p q : F) (pos : p.card = 7) (dis : Disjoint p q) : p ≠ q := by
      rintro rfl
      rw [disjoint_iff_inter_eq_empty,inter_self] at dis
      rw [dis,card_empty] at pos
      omega
    have tt : ({a,b,d} : D).card = 3 := card_eq_three.mpr
      ⟨a,b,d,ne a b asize ab,ne a d asize ad,ne b d bsize bd,rfl⟩
    have lim := h.three _ (fun m hm => car.lines _ ((insert_subset_iff.mpr
      ⟨ha,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hd⟩⟩ : ({a,b,d} : D) ⊆ R) hm)) tt
    rw [biUnion_insert,biUnion_insert,singleton_biUnion,id_eq,id_eq,id_eq,
      card_union_of_disjoint (disjoint_union_right.mpr ⟨ab,ad⟩),
      card_union_of_disjoint bd] at lim
    omega
  obtain ⟨le,ub⟩ := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction
    car.five car.thirty hx sz cov (fun m hm => h.cap _ (car.lines m hm))
    (fun T ts tc => h.four T (fun t ht => car.lines t (ts ht)) tc) flat
    (fun r hr t ht ne => (car.lines r hr).overlap (lines t ht) ne) car.sub
  have mem : l ∈ S x ∩ R := mem_inter.mpr ⟨lx,lr⟩
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr mem)
  rw [card_singleton]
  by_contra! many
  have big := ub (by omega)
  have sm : ((S x ∩ R).erase l).card = 1 := by rw [card_erase_of_mem mem]; omega
  have cap := (card_biUnion_le (s := (S x ∩ R).erase l) (t := id)).trans
    (sum_le_sum fun t ht => h.cap t (lines t (mem_inter.mp (mem_erase.mp ht).2).1))
  rw [sum_const,smul_eq_mul,sm] at cap
  have join := card_union_le (id l) (((S x ∩ R).erase l).biUnion id)
  rw [← biUnion_insert,insert_erase mem,id_eq] at join
  omega

theorem six_seven_hit (h : Data X Z S) (car : Carrier X R) (hx : x ∈ R.biUnion id)
    (lr : l ∈ R) (ls : l.card = 6) (lx : l ∈ S x) {m : F} (mr : m ∈ R)
    (ms : m.card = 7) (dis : Disjoint l m) : x ∈ m := by
  by_contra off
  obtain ⟨sz,lines,cov⟩ := h.cov x (car.sub hx)
  have out : m ∉ S x := by
    intro mx
    have mem : m ∈ S x ∩ R := mem_inter.mpr ⟨mx,mr⟩
    rw [six_alone h car hx lr ls lx,mem_singleton] at mem
    rw [mem] at ms
    omega
  have inc : m ⊆ ((S x).erase l).biUnion fun t => m ∩ t := by
    intro y hy
    have mem : y ∈ (S x).biUnion id := by
      rw [cov]
      exact mem_erase.mpr ⟨fun e => off (e ▸ hy),(car.lines m mr).sub hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp mem
    have ne : t ≠ l := fun e => disjoint_left.mp dis (e ▸ yt) hy
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ht⟩,mem_inter.mpr ⟨hy,yt⟩⟩
  have cap := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1
    fun t ht => (car.lines m mr).overlap (lines t (mem_erase.mp ht).2)
      (fun e => out (e.symm ▸ (mem_erase.mp ht).2)))
  rw [card_erase_of_mem lx,sz] at cap
  omega


/-- The carrier omitted by an eleven-user seven. -/
structure Pin (X : F) (R : D) (S : Point → D) (l q : F) : Prop where
  lr : l ∈ R
  ls : l.card = 7
  us : (users X S l).card = 11
  qr : q ∈ R
  ql : q ≠ l
  complement : (R.erase q).biUnion id = X \ users X S l
  privateSize : (q \ (R.erase q).biUnion id).card = 5
  privateEq : users (R.biUnion id) S l = q \ (R.erase q).biUnion id
  other : ∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧
    m \ ((R.erase q).erase m).biUnion id = m \ l

theorem pin_exists (h : Data X Z S) (car : Carrier X R)
    (lr : l ∈ R) (ls : l.card = 7) (us : (users X S l).card = 11) :
    ∃ q, Pin X R S l q := by
  obtain ⟨q,qr,ql,e,p,u,o⟩ := eleven_carrier h car lr ls us
  exact ⟨q,lr,ls,us,qr,ql,e,p,u,o⟩

theorem pin_distinct (h : Data X Z S) (car : Carrier X R)
    (p : Pin X R S l q) (w : Pin X R S m r) (ne : l ≠ m) : q ≠ r := by
  rintro rfl
  exact eleven_distinct h (car.lines _ p.lr) p.ls p.us (car.lines _ w.lr) w.ls w.us
    ne (p.complement.symm.trans w.complement)

theorem Pin.drop (p : Pin X R S l q) (mr : m ∈ R) (ml : m ≠ l) (mq : m ≠ q) :
    (m \ l).card = 6 := (p.other m (mem_erase.mpr ⟨ml,mem_erase.mpr ⟨mq,mr⟩⟩)).1

theorem Pin.meet (p : Pin X R S l q) (mr : m ∈ R) (ml : m ≠ l) (mq : m ≠ q)
    (ms : m.card = 7) : ¬ Disjoint l m := by
  intro d
  have hi := p.drop mr ml mq
  rw [sdiff_eq_self_of_disjoint d.symm,ms] at hi
  contradiction

theorem Pin.apart (p : Pin X R S l q) (mr : m ∈ R) (mq : m ≠ q)
    (ms : m.card = 6) : Disjoint l m := by
  have ml : m ≠ l := fun e => by rw [e,p.ls] at ms; contradiction
  have eq := eq_of_subset_of_card_le (sdiff_subset : m \ l ⊆ m)
    (ms.trans (p.drop mr ml mq).symm).le
  exact disjoint_left.mpr fun _ xl xm => (mem_sdiff.mp (show _ ∈ m \ l by rw [eq];exact xm)).2 xl

theorem Pin.only (p : Pin X R S l q) {t : F} (mr : m ∈ R) (tr : t ∈ R)
    (ml : m ≠ l) (mq : m ≠ q) (tq : t ≠ q) (tm : t ≠ m)
    (xm : x ∈ m) (xt : x ∈ t) : x ∈ l := by
  by_contra no
  have w := mem_sdiff.mpr ⟨xm,no⟩
  rw [← (p.other m (mem_erase.mpr ⟨ml,mem_erase.mpr ⟨mq,mr⟩⟩)).2] at w
  exact (mem_sdiff.mp w).2 (mem_biUnion.mpr
    ⟨t,mem_erase.mpr ⟨tm,mem_erase.mpr ⟨tq,tr⟩⟩,xt⟩)

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24AAggregate === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l : F} {C W T : D} {S : Point → D}

theorem Carrier.outside (h : Data X R S) (c : Carrier X C) (hl : l ∈ C) :
    (users (X \ R) S l).card = (users (C.biUnion id \ R) S l).card + 6 := by
  have e : users (X \ R) S l = users (C.biUnion id \ R) S l ∪ (X \ C.biUnion id) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨px,out⟩ := mem_sdiff.mp a
      by_cases inside : x ∈ C.biUnion id
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨inside,out⟩,b⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨px,inside⟩)
    intro hx
    rcases mem_union.mp hx with a|a
    · obtain ⟨v,w⟩ := mem_filter.mp a
      obtain ⟨p,q⟩ := mem_sdiff.mp v
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨c.sub p,q⟩,w⟩
    obtain ⟨p,q⟩ := mem_sdiff.mp a
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨p,fun hx => q (c.core h hx)⟩,c.cover h _ a hl⟩
  have dis : Disjoint (users (C.biUnion id \ R) S l) (X \ C.biUnion id) :=
    disjoint_left.mpr fun _ hy hz =>
      (mem_sdiff.mp hz).2 (mem_sdiff.mp (mem_filter.mp hy).1).1
  rw [e,card_union_of_disjoint dis,c.out_count h]

noncomputable def surplus (B : F) (S : Point → D) (l : F) := (users B S l).card - 6

def Peak (X : F) (S : Point → D) (l : F) := l.card = 7 ∧ (users X S l).card = 11

theorem Carrier.net (h : Data X R S) (c : Carrier X C) (hl : l ∈ C) :
    16902 + 39 * hit 7 l + 2898 * surplus (X \ R) S l + (∑ y ∈ paid R S l, charge X S y l) ≤
      990 * weight l + 4032 * hit 5 l + 3711 * (if Peak X S l then 1 else 0) := by
  have bound := c.cost h hl
  have hi := h.cap _ (c.lines _ hl)
  have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
  rw [surplus,c.outside h hl,Nat.add_sub_cancel]
  have ar : 16902 + 39 * hit 7 l + price X S l ≤
      990 * weight l + 4032 * hit 5 l + 3711 * (if Peak X S l then 1 else 0) := by
    rcases (show l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with a|a|a
    · simp [Peak,hit,price,weight,a]
    · simp [Peak,hit,price,weight,a]
    by_cases b : (users X S l).card = 11 <;> simp [Peak,hit,price,weight,a,b]
  omega

theorem side_units (h : Data X R S) (hl : IsLine X l)
    (sz : 3 ≤ l.card) (many : 3 ≤ (users (X \ R) S l).card) :
    (∑ x ∈ paid R S l, charge X S x l) + 660 * (users (X \ R) S l).card ≤ 990 * weight l := by
  have both := seven_paid_split (l := l) h
  have point (x) (_hx : x ∈ paid R S l) : charge X S x l ≤ 3593 := by
    simp only [charge,ecost]
    split_ifs <;> omega
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul] at b
  have lim := h.lim l hl
  have cap := h.cap l hl
  by_cases ls : l.card = 7
  · have ne := no_ten h hl ls
    rw [if_pos ls] at lim
    have pr : weight l = 28 := by simp [weight,hit,ls]
    rw [pr]
    by_cases hot : (users X S l).card = 11
    · have c := eleven_paid_bound h ls hot
      omega
    omega
  generalize (∑ x ∈ paid R S l, charge X S x l) = z at b ⊢
  rcases (show l.card = 3 ∨ l.card = 4 ∨ l.card = 5 ∨ l.card = 6 by omega) with a|a|a|a <;>
    simp [weight,hit,a] at lim ⊢ <;> omega

def Carriers (X : F) (C : D) := ∀ l ∈ C, ∃ A, Carrier X A ∧ l ∈ A

def Sides (X R : F) (S : Point → D) (C T : D) :=
    ∀ l ∈ T, IsLine X l ∧ l ∉ C ∧ 3 ≤ l.card ∧ 3 ≤ (users (X \ R) S l).card

theorem aggregate (h : Data X R S) (car : Carriers X C) (side : Sides X R S C T) :
    18450 * R.card + (∑ x ∈ R, extra X S x) +
      16902 * C.card + 39 * (C.filter fun l => l.card = 7).card +
      2898 * (∑ l ∈ C, surplus (X \ R) S l) + 660 * (∑ l ∈ T, (users (X \ R) S l).card) ≤
      616770 + 4032 * (C.filter fun l => l.card = 5).card + 3711 * (C.filter (Peak X S)).card +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  have cap : XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget : (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have cs : C ⊆ XM.traces X := by
    intro l hl
    obtain ⟨_,a,b⟩ := car l hl
    exact XM.trace_mem.mpr (a.lines _ b)
  have ts : T ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (side l hl).1
  have cost (l) (hl : l ∈ XM.traces X) :
      (∑ x ∈ paid R S l, charge X S x l) +
        (if l ∈ C then 16902 + 39 * hit 7 l + 2898 * surplus (X \ R) S l else 0) +
        (if l ∈ T then 660 * (users (X \ R) S l).card else 0) ≤
        990 * weight l +
          (if l ∈ C then 4032 * hit 5 l + 3711 * (if Peak X S l then 1 else 0) else 0) +
          (if Outside C l then fee (X \ R) S l else 0) := by
    by_cases lt : l ∈ T
    · obtain ⟨line,ext,sz,us⟩ := side l lt
      rw [if_pos lt,if_neg ext,if_neg ext]
      have := side_units h line sz us
      omega
    rw [if_neg lt,add_zero]
    by_cases lc : l ∈ C
    · obtain ⟨_,a,b⟩ := car l lc
      rw [if_pos lc,if_pos lc]
      have := a.net h b
      omega
    simpa [lc,Outside] using external_cost h (XM.trace_mem.mp hl)
  have bd := sum_le_sum cost
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr cs, inter_eq_right.mpr ts,
    ← mul_sum, sum_const, smul_eq_mul, hits, mul_one] at bd
  have arith (a b d e f g i j k m n : ℕ)
      (q : a ≤ 623) (r : 18450 * b + d ≤ e)
      (s : e + (f * 16902 + 39 * g + 2898 * i) + 660 * j ≤ 990 * a + (4032 * k + 3711 * m) + n) :
      18450 * b + d + 16902 * f + 39 * g + 2898 * i + 660 * j ≤ 616770 + 4032 * k + 3711 * m + n := by omega
  exact arith _ _ _ _ _ _ _ _ _ _ _ budget (charging h) bd

variable {G : Finset D}

theorem carriers_of (m : ∀ A ∈ G, Carrier X A) : Carriers X (G.biUnion id) := by
  intro l hl
  obtain ⟨A,ha,la⟩ := mem_biUnion.mp hl
  exact ⟨A,m A ha,la⟩

def Apart (X : F) (G : Finset D) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (X \ A.biUnion id) (X \ B.biUnion id)

theorem side_total (h : Data X R S) (m : ∀ A ∈ G, Carrier X A) (dis : Apart X G) :
    ∃ T, Sides X R S (G.biUnion id) T ∧
      9 * G.card ≤ (∑ l ∈ G.biUnion id, surplus (X \ R) S l) + ∑ l ∈ T, (users (X \ R) S l).card := by
  choose! Y size good using fun A (ha : A ∈ G) => three_sides h (m A ha)
  let C := G.biUnion id
  let U := G.biUnion Y
  let T := U \ C
  let P := fun l => G.filter fun A => l ∈ Y A
  let B := fun A : D => X \ A.biUnion id
  have out (A) (ha : A ∈ G) : B A ⊆ X \ R := by
    intro x hx
    obtain ⟨p,q⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨p,fun r => q ((m A ha).core h r)⟩
  have inc (A) (ha : A ∈ G) (l) : users (B A) S l ⊆ users (X \ R) S l :=
    fun _ hy => mem_filter.mpr ⟨out A ha (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have side : Sides X R S C T := by
    intro l hl
    obtain ⟨lu,lc⟩ := mem_sdiff.mp hl
    obtain ⟨A,ha,la⟩ := mem_biUnion.mp lu
    obtain ⟨p,_,q,b⟩ := good A ha l la
    exact ⟨p,lc,q,b.trans (card_le_card (inc A ha l))⟩
  refine ⟨T,side,?_⟩
  have each (l) (hl : l ∈ U ∪ C) : 3 * (P l).card ≤
      (if l ∈ C then surplus (X \ R) S l else 0) +
      (if l ∈ T then (users (X \ R) S l).card else 0) := by
    let V := (P l).biUnion fun A => users (B A) S l
    have inside : V ⊆ users (X \ R) S l :=
      biUnion_subset.mpr fun A ha => inc A (mem_filter.mp ha).1 l
    have many : 3 * (P l).card ≤ V.card := by
      have d : Set.PairwiseDisjoint (P l : Set D) (fun A => users (B A) S l) := by
        intro A ha D' hd ne
        exact (dis A (mem_filter.mp ha).1 D' (mem_filter.mp hd).1 ne).mono
          (filter_subset _ _) (filter_subset _ _)
      unfold V
      rw [card_biUnion d]
      have count := sum_le_sum (s := P l) (fun A ha =>
        (good A (mem_filter.mp ha).1 l (mem_filter.mp ha).2).2.2.2)
      rw [sum_const,smul_eq_mul,mul_comm] at count
      exact count
    by_cases lc : l ∈ C
    · rw [if_pos lc]
      refine le_trans ?_ (Nat.le_add_right _ _)
      obtain ⟨D',hd,ld⟩ := mem_biUnion.mp lc
      have c := m D' hd
      have dv : Disjoint V (B D') := by
        rw [disjoint_left]
        intro x hx xd
        obtain ⟨A,ha,xa⟩ := mem_biUnion.mp hx
        obtain ⟨ag,la⟩ := mem_filter.mp ha
        have ne : A ≠ D' := by
          intro eq
          subst D'
          exact (good A ag l la).2.1 ld
        exact disjoint_left.mp (dis A ag D' hd ne) (mem_filter.mp xa).1 xd
      have vs : V ∪ B D' ⊆ users (X \ R) S l :=
        union_subset inside fun _ hx => mem_filter.mpr ⟨out D' hd hx,c.cover h _ hx ld⟩
      have z := card_le_card vs
      have six : (B D').card = 6 := c.out_count h
      rw [card_union_of_disjoint dv,six] at z
      unfold surplus
      omega
    have lt : l ∈ T := mem_sdiff.mpr ⟨(mem_union.mp hl).resolve_right lc,lc⟩
    rw [if_neg lc,if_pos lt,zero_add]
    exact many.trans (card_le_card inside)
  have total : (∑ l ∈ U ∪ C, (P l).card) = G.card * 3 := by
    simp only [P,card_filter]
    rw [sum_comm]
    have count (A) (ha : A ∈ G) : (∑ l ∈ U ∪ C, if l ∈ Y A then 1 else 0) = 3 := by
      have sub : Y A ⊆ U ∪ C :=
        fun _ hx => mem_union_left _ (mem_biUnion.mpr ⟨A,ha,hx⟩)
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,size A ha]
    rw [sum_congr rfl count,sum_const,smul_eq_mul]
  have ct : C ⊆ U ∪ C := subset_union_right
  have tt : T ⊆ U ∪ C := sdiff_subset.trans subset_union_left
  have count := sum_le_sum each
  rw [← mul_sum,total,sum_add_distrib,← sum_filter,← sum_filter] at count
  simp only [filter_mem_eq_inter,inter_eq_right.mpr ct,inter_eq_right.mpr tt] at count
  exact le_trans (by omega : 9 * G.card ≤ 3 * (G.card * 3)) count

theorem total (h : Data X R S) (m : ∀ A ∈ G, Carrier X A) (dis : Apart X G) :
    let C := G.biUnion id
    18450 * R.card + (∑ x ∈ R, extra X S x) +
      16902 * C.card + 39 * (C.filter fun l => l.card = 7).card +
      2238 * (∑ l ∈ C, surplus (X \ R) S l) + 5940 * G.card ≤
      616770 + 4032 * (C.filter fun l => l.card = 5).card + 3711 * (C.filter (Peak X S)).card +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  obtain ⟨T,side,co⟩ := side_total h m dis
  have bd := aggregate h (carriers_of m) side
  intro C
  have arith (n r s k v u : ℕ) (a : n + 2898 * r + 660 * s ≤ v) (b : 9 * u ≤ r + s)
      (e : k = n) : k + 2238 * r + 5940 * u ≤ v := by omega
  exact arith _ _ _ _ _ _ bd co rfl

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24RootMass === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X R l : F} {C : D} {G : Finset D} {S : Point → D}
structure Blocks (X : F) (G : Finset D) : Prop where
  car : ∀ A ∈ G, Carrier X A
  gc : ∀ A ∈ G, IsGC 2 (X \ A.biUnion id)
  apart : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (X \ A.biUnion id) (X \ B.biUnion id)

noncomputable def emptyBlocks (X : F) (G : Finset D) (S : Point → D) (l : F) :=
  (G.filter fun A => (users (X \ A.biUnion id) S l).card = 0).card

theorem count_blocks (h : Data X R S) (bg : Blocks X G) (l : F) :
    G.card + (if l ∈ G.biUnion id then 5 else 0) ≤ emptyBlocks X G S l + (users (X \ R) S l).card := by
  let u (A : D) := users (X \ A.biUnion id) S l
  have dis : Set.PairwiseDisjoint (↑G : Set D) u := by
    intro A ha B hb ne
    exact (bg.apart _ ha _ hb ne).mono (filter_subset _ _) (filter_subset _ _)
  have sub : G.biUnion u ⊆ users (X \ R) S l := by
    intro p hp
    obtain ⟨A,ha,hu⟩ := mem_biUnion.mp hp
    obtain ⟨hx,hs⟩ := mem_filter.mp hu
    obtain ⟨px,pa⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨px,fun pr => pa ((bg.car _ ha).core h pr)⟩,hs⟩
  have bd := card_le_card sub
  rw [card_biUnion dis] at bd
  have point (A : D) (ha : A ∈ G) :
      1 + (if l ∈ A then 5 else 0) ≤ (if (u A).card = 0 then 1 else 0) + (u A).card := by
    by_cases hl : l ∈ A
    · have eq : u A = X \ A.biUnion id :=
        filter_eq_self.mpr fun x hx => (bg.car _ ha).cover h x hx hl
      rw [eq,(bg.car _ ha).out_count h,if_pos hl]
      decide
    rw [if_neg hl]
    split <;> omega
  have b := sum_le_sum point
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at b
  have low : (if l ∈ G.biUnion id then 5 else 0) ≤ (G.filter fun A => l ∈ A).card * 5 := by
    split
    · next hl =>
        obtain ⟨A,ha,al⟩ := mem_biUnion.mp hl
        have := card_pos.mpr (show (G.filter fun A => l ∈ A).Nonempty from ⟨A,mem_filter.mpr ⟨ha,al⟩⟩)
        omega
    · exact Nat.zero_le _
  exact le_trans (Nat.add_le_add_left low _) (b.trans (Nat.add_le_add_left bd _))

theorem external_fee (h : Data X R S) (bg : Blocks X G) (many : 2 ≤ G.card)
    (l : F) : G.card * fee (X \ R) S l ≤ 4617 * emptyBlocks X G S l := by
  have bd := count_blocks h bg l
  unfold fee
  split_ifs <;> omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24RootFees === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l : F} {C : D} {G : Finset D} {S : Point → D}

theorem block_budget (h : Data X R S) (bg : Blocks X G) (T : D)
    (gd : ∀ l ∈ T, IsLine X l ∧ l.card = 7) :
    (∑ l ∈ T, emptyBlocks X G S l) ≤ G.card * 3 := by
  have one (A : D) (ha : A ∈ G) :
      (∑ l ∈ T, if (users (X \ A.biUnion id) S l).card = 0 then 1 else 0) ≤ 3 := by
    rw [← sum_filter, sum_const,smul_eq_mul,mul_one]
    have good (l) (hl : l ∈ T \ A) : IsLine X l ∧ l ∉ A ∧ l.card = 7 :=
      ⟨(gd l (mem_sdiff.mp hl).1).1,(mem_sdiff.mp hl).2,(gd l (mem_sdiff.mp hl).1).2⟩
    apply le_trans _ (secant_cost h (bg.car _ ha) _ good).2
    apply card_le_card
    intro l hl
    obtain ⟨lt,e⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨lt,?_⟩,e⟩
    intro la
    have eq : users (X \ A.biUnion id) S l = X \ A.biUnion id :=
      filter_eq_self.mpr fun x hx => (bg.car _ ha).cover h x hx la
    rw [eq,(bg.car _ ha).out_count h] at e
    contradiction
  have b := sum_le_sum one
  rw [sum_const,smul_eq_mul,sum_comm] at b
  simpa only [emptyBlocks,← sum_filter,sum_const,smul_eq_mul,mul_one] using b

theorem common_fees (h : Data X R S) (bg : Blocks X G) (many : 2 ≤ G.card)
    (eq : C = G.biUnion id) :
    G.card * (∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l) +
      4617 * ((C.filter fun l => l.card = 7).card * (G.card - 1)) ≤
      13851 * G.card + 4617 * (∑ l ∈ C, ((users (X \ R) S l).card - 6)) := by
  let T := (XM.traces X).filter (Outside C)
  let U := C.filter fun l => l.card = 7
  have dis : Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_filter.mp ht).2.1 (mem_filter.mp hu).1
  have gd (l) (hl : l ∈ T ∪ U) : IsLine X l ∧ l.card = 7 := by
    rcases mem_union.mp hl with t | u
    · exact ⟨XM.trace_mem.mp (mem_filter.mp t).1,(mem_filter.mp t).2.2⟩
    obtain ⟨lc,ls⟩ := mem_filter.mp u
    rw [eq] at lc
    obtain ⟨A,ha,al⟩ := mem_biUnion.mp lc
    exact ⟨(bg.car _ ha).lines _ al,ls⟩
  have bd := block_budget h bg _ gd
  rw [sum_union dis] at bd
  have ext := sum_le_sum (s:=T) (fun l _ => external_fee h bg many l)
  rw [← mul_sum,← mul_sum] at ext
  have point (l) (hl : l ∈ U) : G.card - 1 ≤ emptyBlocks X G S l + ((users (X \ R) S l).card - 6) := by
    have lc := (mem_filter.mp hl).1
    have c := count_blocks h bg l
    rw [← eq,if_pos lc] at c
    omega
  have sub : U ⊆ C := filter_subset _ _
  have inc := sum_le_sum_of_subset (f := fun l => (users (X \ R) S l).card - 6) sub
  have car := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib] at car
  have arith (a b c d e f g : ℕ) (p : a + b ≤ c * 3)
      (q : d ≤ 4617 * a) (r : e ≤ b + f) (s : f ≤ g) :
      d + 4617 * e ≤ 13851 * c + 4617 * g := by omega
  exact arith _ _ _ _ _ _ _ bd ext car inc

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24ASixAll === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X Z l : F} {C D₁ D₂ : D} {S : Point → D} {x : Point}

theorem Carrier.six_threes (h : Data X Z S) (c : Carrier X C)
    (hl : l ∈ C) (sz : l.card = 6) (hx : x ∈ Z) (lx : l ∈ S x) :
    ((S x).filter fun t => t.card = 3).card ≤ 1 := by
  let I := S x ∩ C
  let J := S x \ I
  let K := C \ I
  have li : l ∈ I := mem_inter.mpr ⟨lx,hl⟩
  have pos : 0 < I.card := card_pos.mpr ⟨l,li⟩
  have small : I.card ≤ 3 := c.share h hx
  have co := h.cov x (h.sub hx)
  have cs : I ⊆ C := inter_subset_right
  have ss : I ⊆ S x := inter_subset_left
  have jn : J.card = 7 - I.card := by unfold J; rw [card_sdiff_of_subset ss,co.1]
  have kn : K.card = 5 - I.card := by unfold K; rw [card_sdiff_of_subset cs,c.five]
  have top := card_biUnion_le_card_mul (I.erase l) id 7
    (fun t ht => h.cap _ (c.lines _ (cs (mem_of_mem_erase ht))))
  rw [card_erase_of_mem li] at top
  have first : (I.biUnion id).card ≤ 6 + (I.card - 1) * 7 := by
    have eq : l ∪ (I.erase l).biUnion id = I.biUnion id := by
      change id l ∪ _ = _
      rw [← biUnion_insert,insert_erase li]
    rw [← eq]
    exact (card_union_le ..).trans (Nat.add_le_add sz.le top)
  have inc : (C.biUnion id).erase x ⊆ (I.biUnion id) ∪ J.biUnion (fun t => t ∩ K.biUnion id) := by
    intro y hy
    obtain ⟨ne,yc⟩ := mem_erase.mp hy
    by_cases yi : y ∈ I.biUnion id
    · exact mem_union_left _ yi
    obtain ⟨m,mc,ym⟩ := mem_biUnion.mp yc
    have mk : m ∈ K := mem_sdiff.mpr ⟨mc,fun mi => yi (mem_biUnion.mpr ⟨m,mi,ym⟩)⟩
    have ys : y ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,c.sub yc⟩
    obtain ⟨t,ts,yt⟩ := mem_biUnion.mp ys
    have tj : t ∈ J := mem_sdiff.mpr ⟨ts,fun ti => yi (mem_biUnion.mpr ⟨t,ti,yt⟩)⟩
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨t,tj,mem_inter.mpr ⟨yt,mem_biUnion.mpr ⟨m,mk,ym⟩⟩⟩)
  have lower := (card_le_card inc).trans ((card_union_le ..).trans
    (Nat.add_le_add first card_biUnion_le))
  rw [card_erase_of_mem (c.core h hx),c.thirty] at lower
  have each (t) (ht : t ∈ J) : (t ∩ K.biUnion id).card ≤ K.card := by
    obtain ⟨ts,ti⟩ := mem_sdiff.mp ht
    have a : t ∩ K.biUnion id ⊆ K.biUnion (fun m => t ∩ m) := by
      intro p hp
      obtain ⟨pt,pk⟩ := mem_inter.mp hp
      obtain ⟨m,mk,pm⟩ := mem_biUnion.mp pk
      exact mem_biUnion.mpr ⟨m,mk,mem_inter.mpr ⟨pt,pm⟩⟩
    have b := (card_le_card a).trans (card_biUnion_le_card_mul _ _ 1 fun m hm =>
      (co.2.1 t ts).overlap (c.lines _ (mem_sdiff.mp hm).1) (by
        intro eq
        subst m
        exact ti (mem_inter.mpr ⟨ts,(mem_sdiff.mp hm).1⟩)))
    simpa only [mul_one] using b
  have k := sum_le_sum each
  rw [sum_const,smul_eq_mul,jn,kn] at k
  have i1 : I.card = 1 := by
    rcases (show I.card = 1 ∨ I.card = 2 ∨ I.card = 3 by omega) with a|a|a
    · exact a
    · rw [a] at k
      omega
    · rw [a] at k
      omega
  have tally (t) (ht : t ∈ J) :
      (t ∩ K.biUnion id).card + (if t.card = 3 then 1 else 0) ≤ 4 := by
    have := each t ht
    have inc : (t ∩ K.biUnion id).card ≤ t.card := card_le_card inter_subset_left
    split <;> omega
  have n := sum_le_sum tally
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,jn,i1] at n
  have sub : ((S x).filter fun t => t.card = 3) ⊆ (J.filter fun t => t.card = 3) := by
    intro t ht
    obtain ⟨ts,t3⟩ := mem_filter.mp ht
    have ne : t ∉ I := by
      intro ti
      have e := card_le_one.mp i1.le t ti l li
      rw [e] at t3
      omega
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ts,ne⟩,t3⟩
  exact (card_le_card sub).trans (by omega)

theorem Carrier.six_tight (h : Data X Z S) (c : Carrier X C)
    (hl : l ∈ C) (sz : l.card = 6) :
    (∑ y ∈ paid Z S l, charge X S y l) + 2745 * (users (C.biUnion id \ Z) S l).card ≤ 2745 := by
  have lim := h.lim l (c.lines _ hl)
  simp [sz] at lim
  have pay := c.paid_split h hl
  have bound (y) (hy : y ∈ paid Z S l) : charge X S y l ≤ 2745 := by
    obtain ⟨yz,ly⟩ := mem_filter.mp (paid_sub hy)
    have few := c.six_threes h hl sz yz ly
    simp [charge,c.six_regular h hl sz hy,sz,show ¬ 2 ≤ ((S y).filter fun t => t.card = 3).card by omega]
  have b := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at b
  omega

theorem Carrier.six_side_miss (h : Data X Z S) (c : Carrier X C)
    (hl : l ∈ C) (sz : l.card = 6) : (users (X \ Z) S l).card ≤ 7 := by
  have sub : users (X \ Z) S l ⊆ users X S l :=
    fun _ hx => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have b := h.lim l (c.lines _ hl)
  simp [sz] at b
  exact (card_le_card sub).trans b

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l : F} {C D₁ D₂ : D} {S : Point → D}

theorem Carrier.three_spare (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (six : ∀ l ∈ D₂, l.card = 6) :
    ∃ T, T.card = 3 ∧ Sides X Z S (D₁ ∪ D₂) T ∧
      ∀ l ∈ T, 3 ≤ (users (X \ D₁.biUnion id) S l).card := by
  obtain ⟨T,ts,ok⟩ := three_sides h d
  refine ⟨T,ts,?_,fun l hl => (ok l hl).2.2.2⟩
  intro l hl
  obtain ⟨ln,nd,sz,us⟩ := ok l hl
  have ne : l ∉ D₂ := by
    intro le
    have inc : users (X \ D₁.biUnion id) S l ⊆ users (D₂.biUnion id) S l := by
      intro y hy
      obtain ⟨p,q⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,q⟩
      by_contra out
      exact disjoint_left.mp apart p (mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,out⟩)
    have a := card_le_card inc
    have b := e.users_inside h le
    have lim := h.lim _ ln
    simp [six l le] at lim
    omega
  refine ⟨ln,fun a => (mem_union.mp a).elim nd ne,sz,us.trans (card_le_card ?_)⟩
  intro y hy
  obtain ⟨p,q⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,
    fun hz => (mem_sdiff.mp p).2 (d.core h hz)⟩,q⟩

theorem spare_mass (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (six : ∀ l ∈ D₁ ∪ D₂, l.card = 6) :
    ∃ T, Sides X Z S (D₁ ∪ D₂) T ∧ 18 ≤ ∑ l ∈ T, (users (X \ Z) S l).card := by
  obtain ⟨P,p3,ps,pu⟩ := d.three_spare h e apart (fun _ h => six _ (mem_union_right _ h))
  obtain ⟨Q,q3,qs,qu⟩ := e.three_spare h d apart.symm (fun _ h => six _ (mem_union_left _ h))
  rw [union_comm] at qs
  refine ⟨P ∪ Q,fun l hl => (mem_union.mp hl).elim (ps l) (qs l),?_⟩
  have count (l) (hl : l ∈ P ∪ Q) : (if l ∈ P then 3 else 0) + (if l ∈ Q then 3 else 0) ≤
      (users (X \ Z) S l).card := by
    by_cases lp : l ∈ P
    · have a := (ps l lp).2.2.2
      by_cases lq : l ∈ Q
      · let U := users (X \ D₁.biUnion id) S l
        let V := users (X \ D₂.biUnion id) S l
        have dis : Disjoint U V := apart.mono (filter_subset _ _) (filter_subset _ _)
        have sub (C : D) (c : Carrier X C) :
            users (X \ C.biUnion id) S l ⊆ users (X \ Z) S l := by
          intro y hy
          obtain ⟨p,q⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,
            fun hz => (mem_sdiff.mp p).2 (c.core h hz)⟩,q⟩
        have both := card_le_card (union_subset (sub D₁ d) (sub D₂ e))
        rw [card_union_of_disjoint dis] at both
        rw [if_pos lp,if_pos lq]
        exact (Nat.add_le_add (pu l lp) (qu l lq)).trans both
      simpa [lp,lq] using a
    have lq := (mem_union.mp hl).resolve_left lp
    simpa [lp,lq] using (qs l lq).2.2.2
  have a := sum_le_sum count
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (show P ⊆ P ∪ Q from subset_union_left),
    inter_eq_right.mpr (show Q ⊆ P ∪ Q from subset_union_right),sum_const,smul_eq_mul,p3,q3] at a
  exact a

theorem Carrier.charged (h : Data X Z S) (c : Carrier X C) (six : ∀ l ∈ C, l.card = 6)
    (a : F) (ha : a ∈ C) (none : ∀ x ∈ Z, a ∉ S x) :
    (∑ l ∈ C, ∑ y ∈ paid Z S l, charge X S y l) ≤ 10980 := by
  have empty : paid Z S a = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    none x (mem_filter.mp hx).1 (mem_filter.mp (paid_sub hx)).2
  have b := sum_le_sum (s := C.erase a) (fun l hl =>
    show (∑ y ∈ paid Z S l, charge X S y l) ≤ 2745 from
      le_trans (Nat.le_add_right _ _) (c.six_tight h (mem_of_mem_erase hl) (six _ (mem_of_mem_erase hl))))
  rw [sum_const,smul_eq_mul,card_erase_of_mem ha,c.five] at b
  rw [← add_sum_erase _ _ ha,empty,sum_empty,zero_add]
  exact b

theorem Carrier.residual (h : Data X Z S) (c : Carrier X C) : IsGC 2 (X \ C.biUnion id) :=
  (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual h.gc C c.five c.thirty c.lines
    (fun l hl => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5)
      ((c.priv h hl).trans (card_le_card sdiff_subset))))).1

theorem pair_fees (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) :
    (∑ l ∈ (XM.traces X).filter (Outside (D₁ ∪ D₂)), fee (X \ Z) S l) ≤ 13851 := by
  let G : Finset D := {D₁,D₂}
  have ne : D₁ ≠ D₂ := by
    intro a
    subst D₂
    rw [disjoint_self] at apart
    have := d.out_count h
    rw [apart] at this
    contradiction
  have n : G.card = 2 := by simp [G,ne]
  have bg : Blocks X G := by
    constructor
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d,e]
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d.residual h,e.residual h]
    · intro A ha B hb ab
      simp only [G,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact apart | exact apart.symm
  let T := (XM.traces X).filter (Outside (D₁ ∪ D₂))
  have b := block_budget h bg T fun _ hl =>
    ⟨XM.trace_mem.mp (mem_filter.mp hl).1,(mem_filter.mp hl).2.2⟩
  have f := sum_le_sum (s := T) (fun l _ => external_fee h bg n.ge l)
  rw [← mul_sum,← mul_sum,n] at f
  rw [n] at b
  have ar (a b : ℕ) (f : 2 * a ≤ 4617 * b) (g : b ≤ 2 * 3) : a ≤ 13851 := by omega
  exact ar _ _ f b

theorem mixed_units {R : F} (h : Data X R S) {C T : D} (car : ∀ l ∈ C, IsLine X l)
    (side : Sides X R S C T) :
    18450 * R.card + (∑ x ∈ R, extra X S x) + 990 * (∑ l ∈ C, weight l) + 660 * (∑ l ∈ T, (users (X \ R) S l).card) ≤
      616770 + (∑ l ∈ C, ∑ x ∈ paid R S l, charge X S x l) +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  have cap : XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget : (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have cs : C ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (car l hl)
  have ts : T ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (side l hl).1
  have cost (l) (hl : l ∈ XM.traces X) :
      (∑ x ∈ paid R S l, charge X S x l) + (if l ∈ C then 990 * weight l else 0) +
          (if l ∈ T then 660 * (users (X \ R) S l).card else 0) ≤
        990 * weight l + (if l ∈ C then ∑ x ∈ paid R S l, charge X S x l else 0) +
          (if Outside C l then fee (X \ R) S l else 0) := by
    by_cases lt : l ∈ T
    · obtain ⟨line,ext,sz,us⟩ := side l lt
      rw [if_pos lt,if_neg ext,if_neg ext]
      have := side_units h line sz us
      omega
    rw [if_neg lt,add_zero]
    by_cases lc : l ∈ C
    · rw [if_pos lc,if_pos lc]
      omega
    simpa [lc,Outside] using external_cost h (XM.trace_mem.mp hl)
  have bd := sum_le_sum cost
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr cs, inter_eq_right.mpr ts,
    ← mul_sum] at bd
  have arith (a b d e f i j k : ℕ)
      (q : a ≤ 623) (r : 18450 * b + d ≤ e)
      (s : e + 990 * f + 660 * i ≤ 990 * a + j + k) :
      18450 * b + d + 990 * f + 660 * i ≤ 616770 + j + k := by omega
  exact arith _ _ _ _ _ _ _ _ budget (charging h) bd



theorem all_six (h : Data X Z S) (z : Z.card = 24) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (six : ∀ l ∈ D₁ ∪ D₂, l.card = 6) (a b : F) (ha : a ∈ D₁) (hb : b ∈ D₂)
    (none : ∀ x ∈ Z, a ∉ S x ∧ b ∉ S x) : False := by
  obtain ⟨T,side,lo⟩ := spare_mass h d e apart six
  have lines (l) (hl : l ∈ D₁ ∪ D₂) : IsLine X l := (mem_union.mp hl).elim (d.lines _) (e.lines _)
  have c := mixed_units h lines side
  have costs := Nat.add_le_add
    (d.charged h (fun l hl => six _ (mem_union_left _ hl)) a ha fun x hx => (none x hx).1)
    (e.charged h (fun l hl => six _ (mem_union_right _ hl)) b hb fun x hx => (none x hx).2)
  have eq (l) (hl : l ∈ D₁ ∪ D₂) : weight l = 20 := by simp [weight,hit,six l hl]
  rw [z,sum_congr rfl eq,sum_const,smul_eq_mul,card_union_of_disjoint sep,d.five,e.five,
    sum_union sep] at c
  have ar (u v p q r : ℕ)
      (a : 18450 * 24 + u + 990 * ((5+5) * 20) + 660 * v ≤ 616770 + (p+q) + r)
      (b : p + q ≤ 10980 + 10980) (n : 18 ≤ v) (g : r ≤ 13851) : False := by omega
  exact ar _ _ _ _ _ c costs lo (pair_fees h d e apart)

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24RootTight === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l : F} {C : D} {G : Finset D} {S : Point → D}

theorem strict_fees (h : Data X R S) (bg : Blocks X G) (many : 2 ≤ G.card)
    (eq : C = G.biUnion id) :
    G.card * (∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l) +
      4617 * ((C.filter fun l => l.card = 7).card * (G.card - 1)) ≤
      13851 * G.card + 4617 * (∑ l ∈ C.filter (fun l => l.card = 7), ((users (X \ R) S l).card - 6)) := by
  let T := (XM.traces X).filter (Outside C)
  let U := C.filter fun l => l.card = 7
  have dis : Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_filter.mp ht).2.1 (mem_filter.mp hu).1
  have gd (l) (hl : l ∈ T ∪ U) : IsLine X l ∧ l.card = 7 := by
    rcases mem_union.mp hl with t | u
    · exact ⟨XM.trace_mem.mp (mem_filter.mp t).1,(mem_filter.mp t).2.2⟩
    obtain ⟨lc,ls⟩ := mem_filter.mp u
    rw [eq] at lc
    obtain ⟨A,ha,al⟩ := mem_biUnion.mp lc
    exact ⟨(bg.car _ ha).lines _ al,ls⟩
  have bd := block_budget h bg _ gd
  rw [sum_union dis] at bd
  have ext := sum_le_sum (s:=T) (fun l _ => external_fee h bg many l)
  rw [← mul_sum,← mul_sum] at ext
  have point (l) (hl : l ∈ U) : G.card - 1 ≤ emptyBlocks X G S l + ((users (X \ R) S l).card - 6) := by
    have lc := (mem_filter.mp hl).1
    have c := count_blocks h bg l
    rw [← eq,if_pos lc] at c
    omega
  have car := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib] at car
  have arith (a b c d e f g : ℕ) (p : a + b ≤ c * 3)
      (q : d ≤ 4617 * a) (r : e ≤ b + f) (s : f ≤ g) :
      d + 4617 * e ≤ 13851 * c + 4617 * g := by omega
  exact arith _ _ _ _ _ _ _ bd ext car le_rfl

theorem strict_sides (h : Data X R S) (m : ∀ A ∈ G, Carrier X A) (dis : Apart X G) :
    ∃ T, Sides X R S (G.biUnion id) T ∧
      9 * G.card ≤ (∑ l ∈ G.biUnion id, (if l.card = 7 then surplus (X \ R) S l else 0)) + ∑ l ∈ T, (users (X \ R) S l).card := by
  choose! Y size good using fun A (ha : A ∈ G) => three_sides h (m A ha)
  let C := G.biUnion id
  let U := G.biUnion Y
  let T := U \ C
  let P := fun l => G.filter fun A => l ∈ Y A
  let B := fun A : D => X \ A.biUnion id
  have out (A) (ha : A ∈ G) : B A ⊆ X \ R := by
    intro x hx
    obtain ⟨p,q⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨p,fun r => q ((m A ha).core h r)⟩
  have inc (A) (ha : A ∈ G) (l) : users (B A) S l ⊆ users (X \ R) S l :=
    fun _ hy => mem_filter.mpr ⟨out A ha (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have side : Sides X R S C T := by
    intro l hl
    obtain ⟨lu,lc⟩ := mem_sdiff.mp hl
    obtain ⟨A,ha,la⟩ := mem_biUnion.mp lu
    obtain ⟨p,_,q,b⟩ := good A ha l la
    exact ⟨p,lc,q,b.trans (card_le_card (inc A ha l))⟩
  refine ⟨T,side,?_⟩
  have each (l) (hl : l ∈ U ∪ C) : 3 * (P l).card ≤
      (if l ∈ C then (if l.card = 7 then surplus (X \ R) S l else 0) else 0) +
      (if l ∈ T then (users (X \ R) S l).card else 0) := by
    let V := (P l).biUnion fun A => users (B A) S l
    have inside : V ⊆ users (X \ R) S l :=
      biUnion_subset.mpr fun A ha => inc A (mem_filter.mp ha).1 l
    have many : 3 * (P l).card ≤ V.card := by
      have d : Set.PairwiseDisjoint (P l : Set D) (fun A => users (B A) S l) := by
        intro A ha D' hd ne
        exact (dis A (mem_filter.mp ha).1 D' (mem_filter.mp hd).1 ne).mono
          (filter_subset _ _) (filter_subset _ _)
      unfold V
      rw [card_biUnion d]
      have count := sum_le_sum (s := P l) (fun A ha =>
        (good A (mem_filter.mp ha).1 l (mem_filter.mp ha).2).2.2.2)
      rw [sum_const,smul_eq_mul,mul_comm] at count
      exact count
    by_cases lc : l ∈ C
    · rw [if_pos lc]
      refine le_trans ?_ (Nat.le_add_right _ _)
      obtain ⟨D',hd,ld⟩ := mem_biUnion.mp lc
      have c := m D' hd
      have dv : Disjoint V (B D') := by
        rw [disjoint_left]
        intro x hx xd
        obtain ⟨A,ha,xa⟩ := mem_biUnion.mp hx
        obtain ⟨ag,la⟩ := mem_filter.mp ha
        have ne : A ≠ D' := by
          intro eq
          subst D'
          exact (good A ag l la).2.1 ld
        exact disjoint_left.mp (dis A ag D' hd ne) (mem_filter.mp xa).1 xd
      have vs : V ∪ B D' ⊆ users (X \ R) S l :=
        union_subset inside fun _ hx => mem_filter.mpr ⟨out D' hd hx,c.cover h _ hx ld⟩
      have z := card_le_card vs
      have six : (B D').card = 6 := c.out_count h
      rw [card_union_of_disjoint dv,six] at z
      by_cases seven : l.card = 7
      · rw [if_pos seven]
        unfold surplus
        omega
      rw [if_neg seven]
      have cap := h.lim l (c.lines l ld)
      have sz := h.cap _ (c.lines l ld)
      have sub : users (X \ R) S l ⊆ users X S l := fun _ hp =>
        mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
      have b := card_le_card sub
      split_ifs at cap <;> omega
    have lt : l ∈ T := mem_sdiff.mpr ⟨(mem_union.mp hl).resolve_right lc,lc⟩
    rw [if_neg lc,if_pos lt,zero_add]
    exact many.trans (card_le_card inside)
  have total : (∑ l ∈ U ∪ C, (P l).card) = G.card * 3 := by
    simp only [P,card_filter]
    rw [sum_comm]
    have count (A) (ha : A ∈ G) : (∑ l ∈ U ∪ C, if l ∈ Y A then 1 else 0) = 3 := by
      have sub : Y A ⊆ U ∪ C :=
        fun _ hx => mem_union_left _ (mem_biUnion.mpr ⟨A,ha,hx⟩)
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,size A ha]
    rw [sum_congr rfl count,sum_const,smul_eq_mul]
  have ct : C ⊆ U ∪ C := subset_union_right
  have tt : T ⊆ U ∪ C := sdiff_subset.trans subset_union_left
  have count := sum_le_sum each
  rw [← mul_sum,total,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at count
  simp only [filter_mem_eq_inter,inter_eq_right.mpr ct,inter_eq_right.mpr tt] at count
  rw [← sum_filter]
  exact le_trans (by omega : 9 * G.card ≤ 3 * (G.card * 3)) count


end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24RootClip === -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X Z l : F} {C D₁ D₂ : D} {S : Point → D} {x : Point}

theorem shareA (h : Data X Z S) (c : Carrier X C) (hx : x ∈ C.biUnion id) :
    (S x ∩ C).card ≤ 3 := by
  obtain ⟨m,hm,xm⟩ := mem_biUnion.mp hx
  have ml := c.lines _ hm
  have co := h.cov x (c.sub hx)
  have ms : m ∉ S x := by
    intro mm
    have t : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨m,mm,xm⟩
    rw [co.2.2] at t
    exact notMem_erase _ _ t
  let P := m \ (C.erase m).biUnion id
  have inc : P.erase x ⊆ (S x \ C).biUnion (fun t => m ∩ t) := by
    intro y hy
    obtain ⟨ne,yp⟩ := mem_erase.mp hy
    obtain ⟨ym,out⟩ := mem_sdiff.mp yp
    have ys : y ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,ml.sub ym⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ys
    have nt : t ≠ m := fun e => ms (e ▸ ht)
    have no : t ∉ C := fun tc => out (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨nt,tc⟩,yt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,no⟩,mem_inter.mpr ⟨ym,yt⟩⟩
  have count := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    ml.overlap (co.2.1 _ (mem_sdiff.mp ht).1) fun e => ms (e.symm ▸ (mem_sdiff.mp ht).1))
  have sz : 5 ≤ P.card := c.priv h hm
  have lower : P.card ≤ (P.erase x).card + 1 := by
    by_cases xp : x ∈ P
    · rw [card_erase_of_mem xp]
      omega
    rw [erase_eq_of_notMem xp]
    omega
  rw [card_sdiff,inter_comm,co.1] at count
  omega


theorem Carrier.six_alone (h : Data X Z S) (c : Carrier X C)
    (hl : l ∈ C) (sz : l.card = 6) (hx : x ∈ C.biUnion id) (lx : l ∈ S x) :
    (S x ∩ C).card = 1 := by
  let I := S x ∩ C
  let J := S x \ I
  let K := C \ I
  have li : l ∈ I := mem_inter.mpr ⟨lx,hl⟩
  have pos : 0 < I.card := card_pos.mpr ⟨l,li⟩
  have small : I.card ≤ 3 := (show (S x ∩ C).card ≤ 3 from by exact shareA h c hx)
  have co := h.cov x (c.sub hx)
  have cs : I ⊆ C := inter_subset_right
  have ss : I ⊆ S x := inter_subset_left
  have jn : J.card = 7 - I.card := by unfold J; rw [card_sdiff_of_subset ss,co.1]
  have kn : K.card = 5 - I.card := by unfold K; rw [card_sdiff_of_subset cs,c.five]
  have top := card_biUnion_le_card_mul (I.erase l) id 7
    (fun t ht => h.cap _ (c.lines _ (cs (mem_of_mem_erase ht))))
  rw [card_erase_of_mem li] at top
  have first : (I.biUnion id).card ≤ 6 + (I.card - 1) * 7 := by
    have eq : l ∪ (I.erase l).biUnion id = I.biUnion id := by
      change id l ∪ _ = _
      rw [← biUnion_insert,insert_erase li]
    rw [← eq]
    exact (card_union_le ..).trans (Nat.add_le_add sz.le top)
  have inc : (C.biUnion id).erase x ⊆ (I.biUnion id) ∪ J.biUnion (fun t => t ∩ K.biUnion id) := by
    intro y hy
    obtain ⟨ne,yc⟩ := mem_erase.mp hy
    by_cases yi : y ∈ I.biUnion id
    · exact mem_union_left _ yi
    obtain ⟨m,mc,ym⟩ := mem_biUnion.mp yc
    have mk : m ∈ K := mem_sdiff.mpr ⟨mc,fun mi => yi (mem_biUnion.mpr ⟨m,mi,ym⟩)⟩
    have ys : y ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,c.sub yc⟩
    obtain ⟨t,ts,yt⟩ := mem_biUnion.mp ys
    have tj : t ∈ J := mem_sdiff.mpr ⟨ts,fun ti => yi (mem_biUnion.mpr ⟨t,ti,yt⟩)⟩
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨t,tj,mem_inter.mpr ⟨yt,mem_biUnion.mpr ⟨m,mk,ym⟩⟩⟩)
  have lower := (card_le_card inc).trans ((card_union_le ..).trans
    (Nat.add_le_add first card_biUnion_le))
  rw [card_erase_of_mem (hx),c.thirty] at lower
  have each (t) (ht : t ∈ J) : (t ∩ K.biUnion id).card ≤ K.card := by
    obtain ⟨ts,ti⟩ := mem_sdiff.mp ht
    have a : t ∩ K.biUnion id ⊆ K.biUnion (fun m => t ∩ m) := by
      intro p hp
      obtain ⟨pt,pk⟩ := mem_inter.mp hp
      obtain ⟨m,mk,pm⟩ := mem_biUnion.mp pk
      exact mem_biUnion.mpr ⟨m,mk,mem_inter.mpr ⟨pt,pm⟩⟩
    have b := (card_le_card a).trans (card_biUnion_le_card_mul _ _ 1 fun m hm =>
      (co.2.1 t ts).overlap (c.lines _ (mem_sdiff.mp hm).1) (by
        intro eq
        subst m
        exact ti (mem_inter.mpr ⟨ts,(mem_sdiff.mp hm).1⟩)))
    simpa only [mul_one] using b
  have k := sum_le_sum each
  rw [sum_const,smul_eq_mul,jn,kn] at k
  have i1 : I.card = 1 := by
    rcases (show I.card = 1 ∨ I.card = 2 ∨ I.card = 3 by omega) with a|a|a
    · exact a
    · rw [a] at k
      omega
    · rw [a] at k
      omega
  exact i1

theorem Carrier.clip (h : Data X Z S) (c : Carrier X C)
    (hl : l ∈ C) (sz : l.card = 6) (hx : x ∈ C.biUnion id) (lx : l ∈ S x) :
    (C.filter fun m => m.card = 5).card ≤ 1 := by
  have one := c.six_alone h hl sz hx lx
  let T := (S x).erase l
  have co := h.cov x (c.sub hx)
  have tc : T.card = 6 := by unfold T; rw [card_erase_of_mem lx,co.1]
  have small (m) (hm : m ∈ C.erase l) :
      (m ∩ T.biUnion id).card + (if m.card = 5 then 1 else 0) ≤ 6 := by
    split
    · next e => have a : (m ∩ T.biUnion id).card ≤ m.card := card_le_card inter_subset_left
                omega
    · obtain ⟨ne,mc⟩ := mem_erase.mp hm
      have mt : m ∉ S x := fun ms => ne (card_le_one.mp one.le m
        (mem_inter.mpr ⟨ms,mc⟩) l (mem_inter.mpr ⟨lx,hl⟩))
      have i : m ∩ T.biUnion id ⊆ T.biUnion fun n => m ∩ n := by
        intro y hy
        obtain ⟨ym,yt⟩ := mem_inter.mp hy
        obtain ⟨n,hn,yn⟩ := mem_biUnion.mp yt
        exact mem_biUnion.mpr ⟨n,hn,mem_inter.mpr ⟨ym,yn⟩⟩
      have bd := (card_le_card i).trans (card_biUnion_le_card_mul _ _ 1 fun n hn =>
        (c.lines m mc).overlap (co.2.1 n (mem_of_mem_erase hn)) fun e => mt (e ▸ mem_of_mem_erase hn))
      rw [tc] at bd
      exact bd
  have lo : (C.biUnion id).erase x ⊆ l ∪ (C.erase l).biUnion (fun m => m ∩ T.biUnion id) := by
    intro p hp
    obtain ⟨ne,pc⟩ := mem_erase.mp hp
    by_cases pl : p ∈ l
    · exact mem_union_left _ pl
    obtain ⟨m,mc,pm⟩ := mem_biUnion.mp pc
    have ps : p ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,c.sub pc⟩
    obtain ⟨n,ns,pn⟩ := mem_biUnion.mp ps
    exact mem_union_right _ (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨fun e => pl (e ▸ pm),mc⟩,
      mem_inter.mpr ⟨pm,mem_biUnion.mpr ⟨n,mem_erase.mpr ⟨fun e => pl (e ▸ pn),ns⟩,pn⟩⟩⟩)
  have le := (card_le_card lo).trans ((card_union_le ..).trans
    (Nat.add_le_add (le_refl _) card_biUnion_le))
  rw [card_erase_of_mem hx,c.thirty,sz] at le
  have up := sum_le_sum small
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_erase_of_mem hl,c.five] at up
  have same : (C.erase l).filter (fun t => t.card = 5) = C.filter (fun t => t.card = 5) := by
    ext m
    simp only [mem_filter,mem_erase]
    constructor
    · exact fun a => ⟨a.1.2,a.2⟩
    rintro ⟨mc,ms⟩
    exact ⟨⟨fun e => by rw [e] at ms; omega,mc⟩,ms⟩
  rw [same] at up
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24RootPrice === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l : F} {C : D} {S : Point → D}

noncomputable def toll (X Z : F) (S : Point → D) (l : F) :=
  1980 * weight l + (if l.card = 7 then 4617 else 0)
    - (2 * (∑ y ∈ paid Z S l, charge X S y l) +
      5937 * (if l.card = 7 then surplus (X \ Z) S l else 0))

theorem Carrier.toll_base (h : Data X Z S) (c : Carrier X C) (hl : l ∈ C) :
    (if l.card = 5 then 25740 else if l.card = 6 then
        (if (users Z S l).card = 0 ∨ 2 ≤ (C.filter fun m => m.card = 5).card then 39600 else 34110)
      else if Peak X S l then 30372 else if (users Z S l).card = 0 then 42246 else 38499)
      + (2 * (∑ y ∈ paid Z S l, charge X S y l) +
        5937 * (if l.card = 7 then surplus (X \ Z) S l else 0))
      ≤ 1980 * weight l + (if l.card = 7 then 4617 else 0) := by
  have pay : paid Z S l ⊆ users Z S l := fun _ hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,active_sub (mem_filter.mp hp).2⟩
  have zero (e : (users Z S l).card = 0) : (∑ y ∈ paid Z S l, charge X S y l) = 0 := by
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_card pay).trans e.le))
    rw [emp,sum_empty]
  have hi := h.cap _ (c.lines _ hl)
  have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
  rcases (show l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with sz|sz|sz
  · simp [sz,weight,hit,c.five_cost h hl sz]
  · simp only [sz,weight,hit]
    have six := c.six_tight h hl sz
    by_cases emp : (users Z S l).card = 0
    · rw [zero emp]
      split_ifs <;> omega
    have one : (C.filter fun m => m.card = 5).card ≤ 1 := by
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero emp)
      exact c.clip h hl sz (c.core h (mem_filter.mp hp).1) (mem_filter.mp hp).2
    split_ifs <;> omega
  · have out : surplus (X \ Z) S l = (users (C.biUnion id \ Z) S l).card := by
      rw [surplus,c.outside h hl,Nat.add_sub_cancel]
    rw [out]
    by_cases pk : (users X S l).card = 11
    · have hot := c.seven_hot h hl sz pk
      simp [sz,Peak,pk,weight,hit]
      omega
    have cold := c.seven_cold h hl sz pk
    simp [sz,Peak,pk,weight,hit]
    split
    · next e => have z := zero (card_eq_zero.mpr e)
                omega
    · omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24RootDual === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l : F} {C D₁ D₂ : D} {S : Point → D}

theorem Carrier.toll_exact (h : Data X Z S) (c : Carrier X C) (hl : l ∈ C) :
    toll X Z S l + (2 * (∑ y ∈ paid Z S l, charge X S y l) +
      5937 * (if l.card = 7 then surplus (X \ Z) S l else 0)) =
      1980 * weight l + (if l.card = 7 then 4617 else 0) :=
  Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (c.toll_base h hl))

theorem Carrier.no_peak_bill (h : Data X Z S) (c : Carrier X C)
    (a : F) (ha : a ∈ C) (none : ∀ x ∈ Z, a ∉ S x)
    (n : ∀ l ∈ C, l.card ≠ 5 ∧ ¬ Peak X S l) :
    176040 ≤ ∑ l ∈ C, toll X Z S l := by
  have bound (l : F) (hl : l ∈ C) : 34110 + (if l = a then 5490 else 0) ≤ toll X Z S l := by
    have z (e : l = a) : (users Z S l).card = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr fun x hx => e.symm ▸ none x hx
    have b := c.toll_base h hl
    rw [← c.toll_exact h hl] at b
    have d := Nat.le_of_add_le_add_right b
    rw [if_neg (n l hl).1,if_neg (n l hl).2] at d
    by_cases e : l = a
    · have small := z e
      rw [if_pos e]
      split_ifs at d <;> omega
    rw [if_neg e]
    split_ifs at d <;> omega
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,c.five,sum_ite_eq' _ a,if_pos ha] at total
  exact total

theorem two_tolls (h : Data X Z S) (z : Z.card = 24) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) :
    (∑ l ∈ D₁, toll X Z S l) + (∑ l ∈ D₂, toll X Z S l) ≤ 351882 := by
  let G : Finset D := {D₁,D₂}
  have ne : D₁ ≠ D₂ := by
    intro a
    subst D₂
    rw [disjoint_self] at apart
    have := d.out_count h
    rw [apart] at this
    contradiction
  have n : G.card = 2 := by simp [G,ne]
  have bg : Blocks X G := by
    constructor
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d,e]
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d.residual h,e.residual h]
    · intro A ha B hb ab
      simp only [G,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact apart | exact apart.symm
  have eq : D₁ ∪ D₂ = G.biUnion id := by simp [G]
  obtain ⟨T,ts,lo⟩ := strict_sides h bg.car bg.apart
  rw [← eq] at ts
  rw [← eq,n] at lo
  have f := strict_fees h bg n.ge eq
  rw [n,show 2 - 1 = (1 : ℕ) by decide,mul_one,sum_filter,sum_filter,← sum_filter] at f
  have lines (l) (hl : l ∈ D₁ ∪ D₂) : IsLine X l := (mem_union.mp hl).elim (d.lines _) (e.lines _)
  have c := mixed_units h lines ts
  rw [z] at c
  have per (l) (hl : l ∈ D₁ ∪ D₂) :
      toll X Z S l + (2 * (∑ y ∈ paid Z S l, charge X S y l) +
        5937 * (if l.card = 7 then surplus (X \ Z) S l else 0)) =
        1980 * weight l + (if l.card = 7 then 4617 else 0) :=
    (mem_union.mp hl).elim (d.toll_exact h) (e.toll_exact h)
  have t := sum_congr rfl per
  simp only [sum_add_distrib,← mul_sum] at t
  have hits : (∑ l ∈ D₁ ∪ D₂, if l.card = 7 then 4617 else 0) =
      ((D₁ ∪ D₂).filter fun l => l.card = 7).card * 4617 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
  rw [hits] at t
  rw [← sum_union sep]
  have ar (a b c d e f g k : ℕ)
      (p : 18450 * 24 + a + 990 * b + 660 * c ≤ 616770 + d + e)
      (q : 2 * e + 4617 * f ≤ 13851 * 2 + 4617 * g)
      (r : 9 * 2 ≤ g + c)
      (s : k + (2 * d + 5937 * g) = 1980 * b + f * 4617) : k ≤ 351882 := by omega
  exact ar _ _ _ _ _ _ _ _ c f lo t

theorem five_or_peak (h : Data X Z S) (z : Z.card = 24) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (a b : F) (ha : a ∈ D₁) (hb : b ∈ D₂)
    (none : ∀ x ∈ Z, a ∉ S x ∧ b ∉ S x) :
    ∃ l ∈ D₁ ∪ D₂, l.card = 5 ∨ Peak X S l := by
  by_contra! bad
  have p := d.no_peak_bill h a ha (fun x hx => (none x hx).1) (fun l hl => bad l (mem_union_left _ hl))
  have q := e.no_peak_bill h b hb (fun x hx => (none x hx).2) (fun l hl => bad l (mem_union_right _ hl))
  have := (Nat.add_le_add p q).trans (two_tolls h z d e sep apart)
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24RootParity === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l : F} {C : D} {G : Finset D} {S : Point → D}

theorem odd_fees (h : Data X R S) (bg : Blocks X G) (many : G.card = 2)
    (eq : C = G.biUnion id) :
    G.card * (∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l) +
      4617 * ((C.filter fun l => l.card = 7).card * (G.card - 1)) + 1179 * ((C.filter fun l => l.card = 7).card % 2) ≤
      13851 * G.card + 5796 * (∑ l ∈ C.filter (fun l => l.card = 7), ((users (X \ R) S l).card - 6)) := by
  let T := (XM.traces X).filter (Outside C)
  let U := C.filter fun l => l.card = 7
  have dis : Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_filter.mp ht).2.1 (mem_filter.mp hu).1
  have gd (l) (hl : l ∈ T ∪ U) : IsLine X l ∧ l.card = 7 := by
    rcases mem_union.mp hl with t | u
    · exact ⟨XM.trace_mem.mp (mem_filter.mp t).1,(mem_filter.mp t).2.2⟩
    obtain ⟨lc,ls⟩ := mem_filter.mp u
    rw [eq] at lc
    obtain ⟨A,ha,al⟩ := mem_biUnion.mp lc
    exact ⟨(bg.car _ ha).lines _ al,ls⟩
  have bd := block_budget h bg _ gd
  rw [sum_union dis] at bd
  let u (l : F) := (users (X \ R) S l).card
  have idle (l : F) (_ : l ∈ T) :
      (if u l ≤ 1 then 1 else 0) + (if u l = 0 then 1 else 0) ≤ emptyBlocks X G S l := by
    have a := count_blocks h bg l
    unfold u
    split_ifs <;> omega
  have ext := sum_le_sum idle
  rw [sum_add_distrib,← card_filter,← card_filter] at ext
  have ef : (∑ l ∈ T, fee (X \ R) S l) =
      (T.filter fun l => u l ≤ 1).card * 1719 + (T.filter fun l => u l = 0).card * 2898 := by
    simp only [fee,u,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  have small : (T.filter fun l => u l = 0).card ≤ (T.filter fun l => u l ≤ 1).card := by
    apply card_le_card
    intro l hl
    obtain ⟨lt,lu⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨lt,by omega⟩
  have point (l) (hl : l ∈ U) : 1 ≤ emptyBlocks X G S l + ((users (X \ R) S l).card - 6) := by
    have lc := (mem_filter.mp hl).1
    have c := count_blocks h bg l
    rw [← eq,if_pos lc] at c
    omega
  have car := sum_le_sum point
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at car
  rw [many] at bd ⊢
  have ar (a b i j k m p : ℕ) (d : a+b ≤ 2*3) (q : i+j ≤ a)
      (r : j ≤ i) (o : k ≤ b+m) (w : p = i*1719+j*2898) :
      2*p+4617*(k*(2-1))+1179*(k%2) ≤ 13851*2+5796*m := by
    by_cases u : m = 0
    · by_cases v : i = j <;> omega
    omega
  exact ar _ _ _ _ _ _ _ bd ext small car ef

variable {Z : F} {D₁ D₂ : D}
theorem odd_tolls (h : Data X Z S) (z : Z.card = 24) (d : Carrier X D₁) (e : Carrier X D₂)
    (_sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) :
    (∑ l ∈ D₁ ∪ D₂, toll X Z S l) +
      1179 * (((D₁ ∪ D₂).filter fun l => l.card = 7).card % 2) ≤ 351882 + 1179 * (∑ l ∈ D₁ ∪ D₂, if l.card = 7 then surplus (X \ Z) S l else 0) := by
  let G : Finset D := {D₁,D₂}
  have ne : D₁ ≠ D₂ := by
    intro a
    subst D₂
    rw [disjoint_self] at apart
    have := d.out_count h
    rw [apart] at this
    contradiction
  have n : G.card = 2 := by simp [G,ne]
  have bg : Blocks X G := by
    constructor
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d,e]
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d.residual h,e.residual h]
    · intro A ha B hb ab
      simp only [G,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact apart | exact apart.symm
  have eq : D₁ ∪ D₂ = G.biUnion id := by simp [G]
  obtain ⟨T,ts,lo⟩ := strict_sides h bg.car bg.apart
  rw [← eq] at ts
  rw [← eq,n] at lo
  have f := odd_fees h bg n eq
  rw [n,show 2 - 1 = (1 : ℕ) by decide,mul_one,sum_filter,sum_filter,← sum_filter] at f
  have lines (l) (hl : l ∈ D₁ ∪ D₂) : IsLine X l := (mem_union.mp hl).elim (d.lines _) (e.lines _)
  have c := mixed_units h lines ts
  rw [z] at c
  have per (l) (hl : l ∈ D₁ ∪ D₂) :
      toll X Z S l + (2 * (∑ y ∈ paid Z S l, charge X S y l) +
        5937 * (if l.card = 7 then surplus (X \ Z) S l else 0)) =
        1980 * weight l + (if l.card = 7 then 4617 else 0) :=
    (mem_union.mp hl).elim (d.toll_exact h) (e.toll_exact h)
  have t := sum_congr rfl per
  simp only [sum_add_distrib,← mul_sum] at t
  have hits : (∑ l ∈ D₁ ∪ D₂, if l.card = 7 then 4617 else 0) =
      ((D₁ ∪ D₂).filter fun l => l.card = 7).card * 4617 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
  rw [hits] at t
  
  have ar (a b c d e f g k : ℕ)
      (p : 18450 * 24 + a + 990 * b + 660 * c ≤ 616770 + d + e)
      (q : 2 * e + 4617 * f + 1179 * (f%2) ≤ 13851 * 2 + 5796 * g)
      (r : 9 * 2 ≤ g + c)
      (s : k + (2 * d + 5937 * g) = 1980 * b + f * 4617) : k + 1179*(f%2) ≤ 351882 + 1179*g := by omega
  exact ar _ _ _ _ _ _ _ _ c f lo t


end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24RootRepeat === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l : F} {D₁ D₂ : D} {S : Point → D}

theorem must (h : Data X Z S) (z : Z.card = 24) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (seven : ∃ a ∈ D₁, a.card = 7) (b : F) (hb : b ∈ D₂)
    (none : ∀ x ∈ Z, b ∉ S x) :
    ∃ m ∈ D₁ ∪ D₂, m.card = 5 ∨ (m.card = 7 ∧ (users X S m).card = 11) := by
  change ∃ m ∈ D₁ ∪ D₂, m.card = 5 ∨ Peak X S m
  by_contra! n
  let C := D₁ ∪ D₂
  have bc : b ∈ C := mem_union_right _ hb
  have sz : C.card = 10 := by rw [show C = D₁ ∪ D₂ from rfl,card_union_of_disjoint sep,d.five,e.five]
  obtain ⟨a,ha,sa⟩ := seven
  have pos : 0 < (C.filter fun l => l.card = 7).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_union_left _ ha,sa⟩⟩
  have point (l : F) (hl : l ∈ C) :
      34110 + (if l.card = 7 then 4389 else 0) +
        (if l = b then (if b.card = 7 then 3747 else 5490) else 0) +
        (if b.card = 7 then 0 else 1179) * (if l.card = 7 then surplus (X \ Z) S l else 0) ≤
      toll X Z S l := by
    obtain ⟨D,c,ld⟩ : ∃ D, Carrier X D ∧ l ∈ D :=
      (mem_union.mp hl).elim (fun hd => ⟨_,d,hd⟩) (fun he => ⟨_,e,he⟩)
    have t := c.toll_base h ld
    rw [← c.toll_exact h ld] at t
    have bd := Nat.le_of_add_le_add_right t
    rw [if_neg (n l hl).1,if_neg (n l hl).2] at bd
    by_cases eq : l = b
    · subst l
      have zero : (users Z S b).card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr none)
      rw [if_pos rfl]
      split_ifs at bd ⊢ <;> omega
    rw [if_neg eq]
    by_cases sevenL : l.card = 7
    · have cold := c.seven_cold h ld sevenL (fun u => (n l hl).2 ⟨sevenL,u⟩)
      have ident := c.toll_exact h ld
      have out : surplus (X \ Z) S l = (users (D.biUnion id \ Z) S l).card := by
        rw [surplus,c.outside h ld,Nat.add_sub_cancel]
      have wt : weight l = 28 := by simp [weight,hit,sevenL]
      simp only [if_pos sevenL,out,wt] at ident ⊢
      split <;> omega
    simp only [if_neg sevenL,mul_zero]
    split_ifs at bd <;> omega
  have low := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sz,
    sum_ite_eq' _ b,if_pos bc,← sum_filter,sum_const,smul_eq_mul] at low
  have high := odd_tolls h z d e sep apart
  by_cases eq : b.card = 7
  · have two : 2 ≤ (C.filter fun l => l.card = 7).card := by
      have ne := ne_of_mem_of_not_mem ha (disjoint_right.mp sep hb)
      have sub : ({a,b} : D) ⊆ C.filter fun l => l.card = 7 :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_union_left _ ha,sa⟩,
          singleton_subset_iff.mpr (mem_filter.mpr ⟨bc,eq⟩)⟩
      simpa [ne] using card_le_card sub
    simp only [if_pos eq,zero_mul,add_zero] at low
    have cap := two_tolls h z d e sep apart
    rw [← sum_union sep] at cap
    have := low.trans cap
    omega
  simp only [if_neg eq] at low
  have sm := (Nat.add_le_add_right low
    (1179 * ((C.filter fun l => l.card = 7).card % 2))).trans high
  have ar (n k : ℕ) (p : 0 < n) (le :
      10 * 34110 + n * 4389 + 5490 + 1179 * k + 1179 * (n % 2) ≤ 351882 + 1179 * k) :
      False := by omega
  exact ar _ _ pos sm

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W24EBase8 === -/

/-!
A common argument for the two choices of defect in the grid.
Any seven-node lines are assumed to have at most eight users.
-/
section
namespace OMA.S_g_gasca_maeztu_7.DualGrid
open Finset
open scoped Classical

abbrev F := Finset Point
abbrev D := Finset F

structure Data (X Z : F) (S : Point → D) : Prop where
  gc : IsGC 7 X
  cap : ∀ l, IsLine X l → l.card ≤ 7
  cheap : ∀ l, IsLine X l → l.card = 7 → (users X S l).card ≤ 8
  out : ∀ x ∈ X, x ∉ Z → ∃ W : D, MaxUnion X W ∧ W.card = 5 ∧ x ∉ W.biUnion id
  sub : Z ⊆ X
  cov : ∀ x ∈ X, IsCover X x (S x)
  core : ∀ W : D, (∀ l ∈ W, IsLine X l) → W.card = 5 →
    (W.biUnion id).card = 30 → Z ⊆ W.biUnion id

variable {X Z l : F} {W V : D} {S : Point → D} {x : Point}

theorem Data.cap7 (h : Data X Z S) : Capped X 7 :=
  fun u hu => (h.cap _ ⟨u,hu,rfl⟩).trans (by decide)

theorem five (h : Data X Z S) (hx : x ∈ Z) (ws : W ⊆ S x) (size : W.card = 5) :
    (W.biUnion id).card ≤ 29 := by
  have c := h.cov x (h.sub hx)
  have lines (l) (hl : l ∈ W) := c.2.1 l (ws hl)
  have top := union_lines_capacity h.gc (by omega : W.card ≤ 7) lines
  rw [size] at top
  simp only [tri] at top
  by_contra! big
  have mem := h.core W lines size (by omega) hx
  have hit := biUnion_subset_biUnion_of_subset_left id ws mem
  rw [c.2.2] at hit
  exact notMem_erase _ _ hit

theorem off_five (h : Data X Z S) (hx : x ∈ Z)
    (mw : MaxUnion X W) (size : W.card = 5) (off : x ∈ X \ W.biUnion id) : False := by
  have z := mw.2
  rw [size] at z
  simp only [tri] at z
  exact (mem_sdiff.mp off).2 (h.core W mw.1 size (by omega) hx)

theorem avoid_max (h : Data X Z S) (m : MaxUnion X W) (c : W.card = 3 ∨ W.card = 4) :
    False := by
  obtain ⟨n,use⟩ := m.off_users h.gc h.cov (by omega)
  have many : 8 < (X \ W.biUnion id).card := by
    rcases c with e | e <;> rw [n,e] <;> decide
  have top (l) (hl : l ∈ W) : l.card ≤ 6 := by
    by_contra! k
    have high := h.cap l (m.1 l hl)
    have li := h.cheap l (m.1 l hl) (by omega)
    have su : X \ W.biUnion id ⊆ users X S l := fun x hx =>
      mem_filter.mpr ⟨(mem_sdiff.mp hx).1,use x hx hl⟩
    have := card_le_card su
    omega
  have le := card_biUnion_le_card_mul W id 6 top
  have e := m.2
  rcases c with s | s <;> rw [s] at e le <;> simp only [tri] at e <;> omega

theorem four (h : Data X Z S) (lines : ∀ l ∈ W, IsLine X l) (wc : W.card = 4) :
    (W.biUnion id).card ≤ 25 := by
  have top := union_lines_capacity h.gc (by omega : W.card ≤ 7) lines
  rw [wc] at top
  simp only [tri] at top
  by_contra! b
  exact avoid_max h ⟨lines,by rw [wc]; simp only [tri]; omega⟩ (Or.inr wc)

theorem three (h : Data X Z S) (lines : ∀ l ∈ W, IsLine X l) (wc : W.card = 3) :
    (W.biUnion id).card ≤ 20 := by
  have top := union_lines_capacity h.gc (by omega : W.card ≤ 7) lines
  rw [wc] at top
  simp only [tri] at top
  by_contra! b
  exact avoid_max h ⟨lines,by rw [wc]; simp only [tri]; omega⟩ (Or.inl wc)

theorem floor5 (h : Data X Z S) (m : MaxUnion X W) (size : W.card = 5)
    (lw : l ∈ W) : 5 ≤ l.card := by
  have top := four h (W := W.erase l) (fun t ht => m.1 t (mem_of_mem_erase ht))
    (by rw [card_erase_of_mem lw,size])
  have e : l ∪ (W.erase l).biUnion id = W.biUnion id := by
    change id l ∪ _ = _
    rw [← biUnion_insert,insert_erase lw]
  have le := card_union_le l ((W.erase l).biUnion id)
  rw [e] at le
  have f := m.2
  rw [size] at f
  simp only [tri] at f
  omega

theorem small (h : Data X Z S) (hl : IsLine X l) (lo : 3 ≤ l.card)
    (u : BinaryGrowth.Excess l.card (users X S l).card) :
    ∃ W, l ∈ W ∧ MaxUnion X W ∧ (W.card = 5 ∨ W.card = 6) ∧
      users X S l = X \ W.biUnion id ∧ (users X S l).card = tri (7-W.card) ∧
      (W.card = 5 → 5 ≤ l.card) := by
  obtain ⟨T,lt,m,c,e,n⟩ := short_caps h.gc h.cov hl lo u
  have high : l.card ≤ 6 := by unfold BinaryGrowth.Excess at u; omega
  have ne : ¬ (T.card = 3 ∨ T.card = 4) := avoid_max h m
  exact ⟨T,lt,m,by omega,e,n,fun t => floor5 h m t lt⟩

theorem five_once (h : Data X Z S) (hl : IsLine X l) (hx : x ∈ Z) (lx : l ∈ S x)
    (lc : l.card = 5) : (users X S l).card ≤ 4 := by
  by_contra! many
  obtain ⟨T,_,m,c,e,n,_⟩ := small h hl (by omega)
    (by unfold BinaryGrowth.Excess; omega)
  have ux : x ∈ users X S l := mem_filter.mpr ⟨h.sub hx,lx⟩
  rw [e] at ux
  rcases c with c | c
  · exact off_five h hx m c ux
  rw [c] at n
  simp only [tri] at n
  omega

theorem limits (h : Data X Z S) (hl : IsLine X l) :
    let n := (users X S l).card
    (l.card = 3 → n ≤ 3) ∧ (l.card = 4 → n ≤ 3) ∧
    (l.card = 5 → n ≤ 6) ∧ (l.card = 6 → n ≤ 7) := by
  intro n
  by_cases low : l.card < 3
  · omega
  by_cases ex : BinaryGrowth.Excess l.card n
  · obtain ⟨T,_,_,c,_,nu,f⟩ := small h hl (by omega) ex
    change n = tri _ at nu
    rcases c with c | c <;> rw [c] at nu <;> simp only [tri] at nu <;> omega
  · unfold BinaryGrowth.Excess at ex
    omega

theorem six_floor (h : Data X Z S) (hx : x ∈ Z)
    (ws : W ⊆ S x) (size : W.card = 6) (big : (W.biUnion id).card = 33)
    (lw : l ∈ W) : 4 ≤ l.card := by
  have a := five h hx ((erase_subset l W).trans ws) (by rw [card_erase_of_mem lw,size])
  have eq : W.biUnion id = l ∪ (W.erase l).biUnion id := by
    change _ = id l ∪ _
    rw [← biUnion_insert,insert_erase lw]
  have add := card_union_le l ((W.erase l).biUnion id)
  rw [← eq,big] at add
  omega

theorem three_once (h : Data X Z S) (hl : IsLine X l) (hx : x ∈ Z) (lx : l ∈ S x)
    (lc : l.card = 3) : (users X S l).card ≤ 1 := by
  by_contra! many
  obtain ⟨T,lt,m,c,e,_,f⟩ := small h hl (by omega)
    (by unfold BinaryGrowth.Excess; omega)
  have ux : x ∈ users X S l := mem_filter.mpr ⟨h.sub hx,lx⟩
  rw [e] at ux
  have t : T.card = 6 := by omega
  have use := (m.off_users h.gc h.cov (by omega)).2 x ux
  have size := m.2
  rw [t] at size
  simp only [tri] at size
  have := six_floor h hx use t (by omega) lt
  omega

theorem high_max (h : Data X Z S) (hl : IsLine X l)
    (ls : l.card = 6) (us : (users X S l).card = 7) :
    ((users X S l).filter fun x => x ∈ Z ∧ Saturated.high X S l x).card ≤ 3 := by
  let U := (users X S l).filter fun x => x ∈ Z ∧ Saturated.high X S l x
  by_contra! many
  change 3 < U.card at many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨xu,xz,b⟩ := mem_filter.mp hx
  obtain ⟨T,ts,_,co,_⟩ := Saturated.high_pair h.gc h.cap7 h.cov hl ls us ⟨x,xu,b⟩
  let V := X.filter fun y => T ⊆ S y
  have sub : U ⊆ V := by
    intro y hy
    obtain ⟨yu,yz,a⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.sub yz,co y yu a⟩
  have big : 3 < V.card := many.trans_le (card_le_card sub)
  obtain ⟨E,te,c,m,e,ec⟩ := fixed_union h.gc h.cov (W := T) (by omega) ⟨x,sub hx⟩
    (by rw [ts]; unfold V at big; simp only [tri]; omega)
  have le := card_le_card te
  have ne : E.card ≠ 5 := fun f => off_five h xz m f (e ▸ sub hx)
  rw [show E.card = 6 by omega] at ec
  change V.card = 3 at ec
  omega

end OMA.S_g_gasca_maeztu_7.DualGrid
end
section
namespace OMA.S_g_gasca_maeztu_7.DualGrid
open Finset
open scoped Classical
variable {X Z l : F} {W V : D} {S : Point → D} {x : Point}

def Sat (X : F) (S : Point → D) (l : F) : Prop := l.card = 6 ∧ (users X S l).card = 7
def spare (W : D) (l : F) : Prop := ((W.erase l).biUnion id).card = 29

structure Block (X Z : F) (S : Point → D) (W : D) : Prop where
  size : W.card = 6
  full : (W.biUnion id).card = 33
  some : ∃ x ∈ Z, W ⊆ S x

theorem Block.max (h : Data X Z S) (b : Block X Z S W) : MaxUnion X W := by
  obtain ⟨x,hx,c⟩ := b.some
  exact ⟨fun l hl => (h.cov x (h.sub hx)).2.1 l (c hl),by rw [b.size,b.full]; decide⟩

theorem Block.sat_high (h : Data X Z S) (b : Block X Z S W) (lw : l ∈ W)
    (ls : Sat X S l) (xs : W ⊆ S x) : Saturated.high X S l x := by
  have mw := b.max h
  have wc := b.size
  let R := X \ (l ∪ users X S l)
  have sz : R.card = 23 := (Saturated.residual h.gc h.cov (mw.1 l lw) ls.1 ls.2).1
  have co : R ⊆ (W.erase l).biUnion id := by
    intro p hp
    obtain ⟨px,no⟩ := mem_sdiff.mp hp
    have pw : p ∈ W.biUnion id := by
      by_contra out
      have use := (mw.off_users h.gc h.cov (by omega)).2 p (mem_sdiff.mpr ⟨px,out⟩)
      exact no (mem_union_right _ (mem_filter.mpr ⟨px,use lw⟩))
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pw
    have ne : t ≠ l := fun e => no (mem_union_left _ (e ▸ (show p ∈ t from pt)))
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ht⟩,pt⟩
  by_contra no
  have inc : R ⊆ (W.erase l).biUnion fun t => t ∩ R := by
    intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (co hp)
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pt,hp⟩⟩
  have lim (t) (ht : t ∈ W.erase l) : (t ∩ R).card ≤ 4 := by
    by_contra! a
    exact no ⟨t,mem_erase.mpr ⟨(mem_erase.mp ht).1,xs (mem_of_mem_erase ht)⟩,a⟩
  have top := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ _ lim)
  rw [card_erase_of_mem lw,wc,sz] at top
  omega

theorem Block.spare (h : Data X Z S) (b : Block X Z S W) (lw : l ∈ W)
    (ls : Sat X S l) : ∃ q ∈ W, q ≠ l ∧ spare W q ∧
      X \ (W.erase q).biUnion id = users X S l := by
  have mw := b.max h
  have wc := b.size
  obtain ⟨c,use⟩ := mw.off_users h.gc h.cov (by omega)
  rw [wc] at c
  change (X \ W.biUnion id).card = 3 at c
  have user (p) (hp : p ∈ X \ W.biUnion id) : p ∈ users X S l :=
    mem_filter.mpr ⟨(mem_sdiff.mp hp).1,use p hp lw⟩
  obtain ⟨a,ha,d,hd,ad⟩ := one_lt_card.mp (show 1 < (X \ W.biUnion id).card by omega)
  obtain ⟨H,sz,lh,co,inc⟩ := Saturated.high_pair h.gc h.cap7 h.cov (mw.1 l lw) ls.1 ls.2
    ⟨a,user a ha,Block.sat_high h b lw ls (use a ha)⟩
  have hs : H ⊆ W := by
    have aa := (mem_sdiff.mp ha).1
    have da := (mem_sdiff.mp hd).1
    have eq : W = S a ∩ S d := eq_of_subset_of_card_le (subset_inter (use a ha) (use d hd))
      ((common_factor_count aa ad (h.cov a aa) (h.cov d da)).trans wc.ge)
    rw [eq]
    exact subset_inter (co a (user a ha) (Block.sat_high h b lw ls (use a ha)))
      (co d (user d hd) (Block.sat_high h b lw ls (use d hd)))
  obtain ⟨q,e⟩ := card_eq_one.mp (show (W \ H).card = 1 by rw [card_sdiff_of_subset hs,wc,sz])
  have qh : q ∈ W \ H := by rw [e]; exact mem_singleton_self _
  obtain ⟨qw,nq⟩ := mem_sdiff.mp qh
  have eq : W.erase q = H :=
    (eq_of_subset_of_card_le (show H ⊆ W.erase q from fun m hm =>
      mem_erase.mpr ⟨fun e => nq (e ▸ hm),hs hm⟩) (by rw [card_erase_of_mem qw,wc,sz])).symm
  obtain ⟨x,hx,wx⟩ := b.some
  have top := five h hx (hs.trans wx) sz
  have ss : H.biUnion id ⊆ X := biUnion_subset.mpr fun t ht => (mw.1 t (hs ht)).sub
  have le := card_le_card inc
  rw [card_sdiff_of_subset ss,h.gc.1,ls.2] at le
  refine ⟨q,qw,fun e => nq (e.symm ▸ lh),?_,?_⟩
  · unfold DualGrid.spare
    rw [eq]
    omega
  · rw [eq]
    exact eq_of_subset_of_card_le inc (by rw [card_sdiff_of_subset ss,h.gc.1,ls.2]; omega)

theorem residual_six (h : Data X Z S) (hl : IsLine X l)
    (ls : Sat X S l) {m : F} (ml : IsLine X m) :
    (m ∩ (X \ (l ∪ users X S l))).card ≤ 6 := by
  let U := users X S l
  let R := X \ (l ∪ U)
  have some : ∃ y ∈ U, ¬ Saturated.high X S l y := by
    by_contra! all
    have u : U.card = 7 := ls.2
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨T,tc,lt,co,_⟩ := Saturated.high_pair h.gc h.cap7 h.cov hl ls.1 ls.2 ⟨p,hp,all p hp⟩
    exact Saturated.no_common h.gc h.cov ls.1 ls.2 lt (by omega) (fun x hx => co x hx (all x hx))
  obtain ⟨y,hy,no⟩ := some
  let T := (S y).erase l
  have tc : T.card = 6 := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mp hy).2,(h.cov y (mem_filter.mp hy).1).1]
  by_contra! many
  change 6 < (m ∩ R).card at many
  have mn : m ∉ T := fun mt => no ⟨m,mt,by change 5 ≤ (m ∩ R).card; omega⟩
  have co : m ∩ R ⊆ T.biUnion fun t => m ∩ t := by
    intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (Saturated.vanishing h.cov hy (mem_inter.mp hp).2)
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨(mem_inter.mp hp).1,pt⟩⟩
  have bound (t) (ht : t ∈ T) : (m ∩ t).card ≤ 1 :=
    ml.overlap ((h.cov y (mem_filter.mp hy).1).2.1 t (mem_of_mem_erase ht))
      (fun e => mn (e.symm ▸ ht))
  have upper := (card_le_card co).trans (card_biUnion_le_card_mul _ _ _ bound)
  rw [tc] at upper
  omega

theorem fixed_rich (h : Data X Z S) (b : Block X Z S W)
    {q m : F} (qw : q ∈ W)
    (lw : l ∈ W) (ls : Sat X S l) (lq : q ≠ l)
    (mw : m ∈ W) (mq : q ≠ m) (lm : l ≠ m)
    (e : X \ (W.erase q).biUnion id = users X S l) :
    5 ≤ (m ∩ (X \ (l ∪ users X S l))).card := by
  have mx := b.max h
  let U := users X S l
  let R := X \ (l ∪ U)
  have sz : R.card = 23 := (Saturated.residual h.gc h.cov (mx.1 l lw) ls.1 ls.2).1
  let T := (W.erase q).erase l
  have tm : m ∈ T := mem_erase.mpr ⟨(Ne.symm lm),mem_erase.mpr ⟨mq.symm,mw⟩⟩
  have tc : T.card = 4 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨lq.symm,lw⟩),card_erase_of_mem qw,b.size]
  have co : R ⊆ T.biUnion fun t => t ∩ R := by
    intro p hp
    obtain ⟨px,no⟩ := mem_sdiff.mp hp
    have pw : p ∈ (W.erase q).biUnion id := by
      by_contra out
      exact no (mem_union_right _ (show p ∈ U by unfold U; rw [← e]; exact mem_sdiff.mpr ⟨px,out⟩))
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pw
    have ne : t ≠ l := fun e => no (mem_union_left _ (e ▸ (show p ∈ t from pt)))
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ht⟩,mem_inter.mpr ⟨pt,hp⟩⟩
  have hits : 5 ≤ (m ∩ R).card := by
    have top := (card_le_card co).trans card_biUnion_le
    have lim (t) (ht : t ∈ T.erase m) : (t ∩ R).card ≤ 6 :=
      residual_six h (mx.1 l lw) ls
        (mx.1 t (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ht))))
    have s := sum_le_sum lim
    rw [sum_const,smul_eq_mul,card_erase_of_mem tm,tc] at s
    rw [← add_sum_erase _ _ tm,sz] at top
    omega
  exact hits


theorem spare_inj (h : Data X Z S) (b : Block X Z S W)
    {q m : F} (qw : q ∈ W) 
    (lw : l ∈ W) (ls : Sat X S l) (lq : q ≠ l)
    (mw : m ∈ W) (mq : q ≠ m)
    (e : X \ (W.erase q).biUnion id = users X S l)
    (f : X \ (W.erase q).biUnion id = users X S m) : l = m := by
  by_contra lm
  have mx := b.max h
  let U := users X S l
  have hits := fixed_rich h b qw lw ls lq mw mq lm e
  have high (x) (hx : x ∈ U) : Saturated.high X S l x := by
    have hx' : x ∈ users X S m := by rw [← f,e]; exact hx
    exact ⟨m,mem_erase.mpr ⟨(Ne.symm lm),(mem_filter.mp hx').2⟩,hits⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by rw [show U.card = _ from ls.2]; decide)
  obtain ⟨H,c,lh,all,_⟩ := Saturated.high_pair h.gc h.cap7 h.cov (mx.1 l lw)
    ls.1 ls.2 ⟨x,hx,high x hx⟩
  exact Saturated.no_common h.gc h.cov ls.1 ls.2 lh (by omega) (fun y hy => all y hy (high y hy))

theorem count_sat (h : Data X Z S) (b : Block X Z S W) :
    ((W.filter fun i => Sat X S i)).card ≤ ((W.filter fun i => spare W i)).card := by
  let A := (W.filter fun i => Sat X S i)
  have get (l) (hl : l ∈ A) := Block.spare h b (mem_filter.mp hl).1 (mem_filter.mp hl).2
  choose! q qw nq sp eq using get
  have inj : Set.InjOn q ↑A := by
    intro l hl m hm e
    apply spare_inj h b (qw l hl) (mem_filter.mp hl).1 (mem_filter.mp hl).2
      (nq l hl) (mem_filter.mp hm).1 (by rw [e]; exact nq m hm) (eq l hl)
    rw [e]
    exact eq m hm
  rw [show (W.filter fun i => Sat X S i) = A from rfl,← card_image_of_injOn inj]
  refine card_le_card (image_subset_iff.mpr ?_)
  exact fun l hl => mem_filter.mpr ⟨qw l hl,sp l hl⟩

theorem incidence {α β : Type} [DecidableEq β] (T : Finset α) (A : Finset β) (f : α → Finset β)
    (inc : ∀ l ∈ T, f l ⊆ A) :
    (∑ l ∈ T, (f l).card) = ∑ p ∈ A, (T.filter fun l => p ∈ f l).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (inc l hl)]

theorem count_spares (b : Block X Z S W) (top : ∀ l ∈ W, l.card ≤ 6) :
    ((W.filter fun i => spare W i)).card ≤ 3 := by
  let U := W.biUnion id
  let V := fun l => (W.erase l).biUnion id
  have lower (l) (hl : l ∈ W) :
      27 + 2 * (if spare W l then 1 else 0) ≤ (V l).card := by
    have e : W.biUnion id = l ∪ V l := by
      change _ = id l ∪ (W.erase l).biUnion id
      rw [← biUnion_insert,insert_erase hl]
    have a := card_union_le l (V l)
    rw [← e,b.full] at a
    have := top l hl
    split
    · rename_i cp
      rw [show (V l).card = 29 from cp]
    · omega
  have point (p) (hp : p ∈ U) :
      (W.filter fun l => p ∈ V l).card ≤ 4 + (W.filter fun l => p ∈ l).card := by
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
    change p ∈ t at pt
    by_cases pv : p ∈ V t
    · obtain ⟨m,hm,pm⟩ := mem_biUnion.mp pv
      have gt : 1 < (W.filter fun l => p ∈ l).card := one_lt_card.mpr
        ⟨m,mem_filter.mpr ⟨mem_of_mem_erase hm,pm⟩,t,mem_filter.mpr ⟨ht,pt⟩,(mem_erase.mp hm).1⟩
      exact (card_filter_le _ _).trans (by rw [b.size]; omega)
    · have ss : (W.filter fun l => p ∈ V l) ⊆ W.erase t := by
        intro m hm
        obtain ⟨a,c⟩ := mem_filter.mp hm
        exact mem_erase.mpr ⟨fun e => pv (e ▸ c),a⟩
      have pos : 0 < (W.filter fun l => p ∈ l).card := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,pt⟩⟩
      exact (card_le_card ss).trans (by rw [card_erase_of_mem ht,b.size]; omega)
  have lo := sum_le_sum lower
  have hi := sum_le_sum top
  have mid := sum_le_sum point
  have ss (l) (_ : l ∈ W) : V l ⊆ U := biUnion_subset_biUnion_of_subset_left id (erase_subset _ _)
  have tt (l) (hl : l ∈ W) : id l ⊆ U := fun _ hp => mem_biUnion.mpr ⟨l,hl,hp⟩
  have e := incidence W U id tt
  simp only [id_eq] at e
  rw [← incidence W U V ss,sum_add_distrib,← e] at mid
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,b.size] at lo hi
  rw [sum_const,smul_eq_mul,show U.card = 33 from b.full] at mid
  omega


theorem fixed_four (h : Data X Z S) (b : Block X Z S W) {m : F}
    (mw : m ∈ W) (ms : m.card = 4)
    (lw : l ∈ W) (ls : Sat X S l) :
    X \ (W.erase m).biUnion id = users X S l := by
  obtain ⟨q,qw,ql,_,e⟩ := Block.spare h b lw ls
  have ne : l ≠ m := fun e => by have a := ls.1; rw [e] at a; omega
  by_cases qm : q = m
  · rw [← qm]; exact e
  have lo := fixed_rich h b qw lw ls ql mw qm ne e
  exact absurd (lo.trans (card_le_card inter_subset_left)) (by omega)

theorem one_spare (h : Data X Z S) (b : Block X Z S W)
    (lw : l ∈ W) (ls : l.card = 4) :
    (W.filter fun i => Sat X S i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro p hp q hq
  obtain ⟨pw,ps⟩ := mem_filter.mp hp
  obtain ⟨qw,qs⟩ := mem_filter.mp hq
  have a := ps.1
  have c := qs.1
  exact spare_inj h b lw pw ps (fun e => by rw [e] at ls; omega)
    qw (fun e => by rw [e] at ls; omega) (fixed_four h b lw ls pw ps) (fixed_four h b lw ls qw qs)

theorem no_two (h : Data X Z S) (b : Block X Z S W)
    (lw : l ∈ W) (ls : l.card = 4) {m : F} (mw : m ∈ W) (ms : m.card = 4) (lm : l ≠ m) :
    (W.filter fun i => Sat X S i).card = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro p pw ps
  obtain ⟨q,qw,qp,_,e⟩ := Block.spare h b pw ps
  have pp := ps.1
  by_cases ql : q = l
  · have qm : q ≠ m := by rw [ql]; exact lm
    have k := fixed_rich h b qw pw ps qp mw qm (fun f => by rw [f] at pp; omega) e
    have := k.trans (card_le_card inter_subset_left)
    omega
  have k := fixed_rich h b qw pw ps qp lw ql (fun f => by rw [f] at pp; omega) e
  have := k.trans (card_le_card inter_subset_left)
  omega

theorem cut (h : Data X Z S) (b : Block X Z S W) (u : x ∈ X)
    (ws : W ⊆ S x) (vs : V ⊆ S x) (c : V.card = 5 ∨ V.card = 6)
    (lm : MaxUnion X V) (ne : W ≠ V) : False := by
  obtain ⟨n,ls,co⟩ := h.cov x u
  have wc := b.size
  have full := b.full
  have a := card_le_card (union_subset ws vs)
  have r := card_union_add_card_inter W V
  have lo : 4 ≤ (W ∩ V).card := by omega
  have lt : (W ∩ V).card < W.card := by
    by_contra! bad
    have e := eq_of_subset_of_card_le inter_subset_left bad
    exact ne (eq_of_subset_of_card_le (e ▸ (inter_subset_right (s₁ := W) (s₂ := V))) (by omega))
  let I := W ∩ V
  let T := W \ V
  let U := V \ W
  have ti : T.card = W.card - I.card := by unfold T I; rw [card_sdiff,inter_comm]
  have ui : U.card = V.card - I.card := by unfold U I; rw [card_sdiff]
  have cross (m) (hm : m ∈ T) : (m ∩ U.biUnion id).card ≤ U.card := by
    have sub : m ∩ U.biUnion id ⊆ U.biUnion fun p => m ∩ p := by
      intro y hy
      obtain ⟨p,hp,yp⟩ := mem_biUnion.mp (mem_inter.mp hy).2
      exact mem_biUnion.mpr ⟨p,hp,mem_inter.mpr ⟨(mem_inter.mp hy).1,yp⟩⟩
    have small (p) (hp : p ∈ U) : (m ∩ p).card ≤ 1 :=
      (ls m (ws (mem_sdiff.mp hm).1)).overlap (ls p (vs (mem_sdiff.mp hp).1))
        (fun e => (mem_sdiff.mp hm).2 (e.symm ▸ (mem_sdiff.mp hp).1))
    exact (card_le_card sub).trans (by simpa only [Nat.mul_one] using card_biUnion_le_card_mul _ _ _ small)
  have inc : W.biUnion id ∩ V.biUnion id ⊆ I.biUnion id ∪
      (T.biUnion fun m => m ∩ U.biUnion id) := by
    intro y hy
    obtain ⟨p,hp,yp⟩ := mem_biUnion.mp (mem_inter.mp hy).1
    obtain ⟨q,hq,yq⟩ := mem_biUnion.mp (mem_inter.mp hy).2
    by_cases pv : p ∈ V
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_inter.mpr ⟨hp,pv⟩,yp⟩)
    by_cases qw : q ∈ W
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_inter.mpr ⟨qw,hq⟩,yq⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,pv⟩,
      mem_inter.mpr ⟨yp,mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,qw⟩,yq⟩⟩⟩)
  have cut := (card_le_card inc).trans (card_union_le _ _)
  have cov : W.biUnion id ∪ V.biUnion id ⊆ (S x).biUnion id := by
    rw [← union_biUnion]
    exact biUnion_subset_biUnion_of_subset_left id (union_subset ws vs)
  have count := card_le_card cov
  rw [co,card_erase_of_mem u,h.gc.1] at count
  have eq := card_union_add_card_inter (W.biUnion id) (V.biUnion id)
  have d := card_biUnion_le_card_mul _ _ _ cross
  have l := lm.2
  obtain ⟨z,zx,wz⟩ := b.some
  change 4 ≤ I.card at lo
  change I.card < _ at lt
  have card : I.card + 7 ≥ W.card + V.card := by unfold I; omega
  rcases c with e | e <;> rw [e] at l <;> simp only [tri] at l
  · by_cases f : I.card = 4
    · have := four h (W := I) (fun t ht => ls t (ws (mem_inter.mp ht).1)) f
      rw [show T.card = 2 by omega,show U.card = 1 by omega] at d
      omega
    · have := five h (W := I) zx (inter_subset_left.trans wz) (by omega)
      have v : I = V := eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [v] at this
      omega
  · have := five h (W := I) zx (inter_subset_left.trans wz) (by omega)
    rw [show T.card = 1 by omega,show U.card = 1 by omega] at d
    omega

def Flag (X Z : F) (S : Point → D) (l : F) (x : Point) : Prop :=
  ∃ W, l ∈ W ∧ W ⊆ S x ∧ Block X Z S W

theorem flags (h : Data X Z S) (l : F) :
    let K := (users X S l).filter fun x => Flag X Z S l x
    3 ∣ K.card ∧ K ⊆ Z := by
  intro K
  let G := (XM.traces X).powerset.filter fun W => l ∈ W ∧ Block X Z S W
  let Y := fun W : D => X \ W.biUnion id
  have key (W) (hw : W ∈ G) :
      Block X Z S W ∧ (Y W).card = 3 ∧ ∀ y ∈ Y W, y ∈ Z ∧ W ⊆ S y := by
    obtain ⟨_,_,b⟩ := mem_filter.mp hw
    have sz := b.size
    obtain ⟨c,use⟩ := (b.max h).off_users h.gc h.cov (by omega)
    rw [sz] at c
    refine ⟨b,c,?_⟩
    intro y hy
    refine ⟨?_,use y hy⟩
    by_contra no
    have yx := (mem_sdiff.mp hy).1
    obtain ⟨V,m,v,off⟩ := h.out y yx no
    have vy := (m.off_users h.gc h.cov (by omega)).2 y (mem_sdiff.mpr ⟨yx,off⟩)
    exact cut h b yx (use y hy) vy (Or.inl v) m (fun e => by rw [e] at sz; omega)
  have eq : K = G.biUnion Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,W,lw,ws,b⟩ := mem_filter.mp hy
      have t : W ⊆ XM.traces X := fun m hm => XM.trace_mem.mpr ((b.max h).1 m hm)
      have yx := (mem_filter.mp u).1
      refine mem_biUnion.mpr ⟨W,mem_filter.mpr ⟨mem_powerset.mpr t,lw,b⟩,mem_sdiff.mpr ⟨yx,?_⟩⟩
      intro hit
      have i := biUnion_subset_biUnion_of_subset_left id ws hit
      rw [(h.cov y yx).2.2] at i
      exact notMem_erase _ _ i
    · intro hy
      obtain ⟨W,hw,yw⟩ := mem_biUnion.mp hy
      obtain ⟨b,_,use⟩ := key W hw
      have ws := (use y yw).2
      have lw := (mem_filter.mp hw).2.1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp yw).1,ws lw⟩,W,lw,ws,b⟩
  have dis : (G : Set D).PairwiseDisjoint Y := by
    intro W hw V hv ne
    apply disjoint_left.mpr
    intro y yw yv
    obtain ⟨b,_,uw⟩ := key W hw
    obtain ⟨c,_,uv⟩ := key V hv
    exact cut h b (mem_sdiff.mp yw).1 (uw y yw).2 (uv y yv).2 (Or.inr c.size) (c.max h) ne
  rw [eq]
  constructor
  · rw [card_biUnion dis,sum_congr rfl fun W hw => (key W hw).2.1,sum_const,smul_eq_mul]
    exact dvd_mul_left _ _
  · exact biUnion_subset.mpr fun W hw _ hy => ((key W hw).2.2 _ hy).1

end OMA.S_g_gasca_maeztu_7.DualGrid
end


/- === inlined module: W24EPrice8 === -/

section
namespace OMA.S_g_gasca_maeztu_7.DualGrid
open Finset
open scoped Classical
variable {X Z l : F} {W V : D} {S : Point → D} {x : Point}

def unitCost (l : F) : ℕ :=
  if l.card = 3 then 2 else if l.card = 4 then 7 else if l.card = 5 then 13
    else if l.card = 6 then 20 else if l.card = 7 then 28 else 0

def rate (mode : Bool) := if mode then 223 else 222
def base (mode : Bool) := if mode then 171 else 174
variable (mode : Bool)

noncomputable def price (mode : Bool) (X Z : F) (S : Point → D) (x : Point) (l : F) : ℕ :=
  if l.card ≤ 2 then 0
  else if l.card = 7 then
    if Flag X Z S l x then rate mode
    else if 6 ≤ (users X S l \ Z).card then 210 else base mode
  else if x ∉ Z then
    if l.card = 5 then 130 else
    if l.card = 6 ∧ 6 ≤ (users X S l \ Z).card then 170 else 40
  else if l.card = 3 then 120
  else if l.card = 4 then if (users X S l).card ≤ 2 then 175 else 140
  else if l.card = 5 then 195
  else if (users X S l).card ≤ 6 then 200
  else if Saturated.high X S l x then 178 else 166


theorem few_short {T : D} {k n c : ℕ} (size : T.card = n + 3)
    (low : 3*k + c < (T.biUnion id).card)
    (rest : ∀ W ⊆ T, W.card = n → (W.biUnion id).card ≤ c) :
    (T.filter fun l => l.card = k).card ≤ 2 := by
  by_contra! e
  obtain ⟨V,vf,vc⟩ := exists_subset_card_eq (show 3 ≤ (T.filter fun l => l.card = k).card by omega)
  have vt := vf.trans (filter_subset _ _)
  have a := card_biUnion_le_card_mul V id k (fun l hl => (mem_filter.mp (vf hl)).2.le)
  have r := rest (T \ V) sdiff_subset (by rw [card_sdiff_of_subset vt,vc,size]; omega)
  have u := card_union_le (V.biUnion id) ((T \ V).biUnion id)
  rw [← union_biUnion,union_sdiff_of_subset vt] at u
  rw [vc] at a
  omega

theorem block_cost (h : Data X Z S) (b : Block X Z S W)
    (xz : x ∈ Z) (ws : W ⊆ S x) :
    880 + rate mode ≤ ∑ l ∈ S x, price mode X Z S x l := by
  have mw := b.max h
  have slot (l) (hl : l ∈ W) :
      l.card + 2 * (if l.card = 4 then 1 else 0) + (if l.card = 5 then 1 else 0) ≤
        6 + (if l.card = 7 then 1 else 0) := by
    have := h.cap l (mw.1 l hl)
    split_ifs <;> omega
  have bound (l) (hl : l ∈ W) :
      200 + (rate mode - 200) * (if l.card = 7 then 1 else 0) ≤ price mode X Z S x l + 60 * (if l.card = 4 then 1 else 0) +
        5 * (if l.card = 5 then 1 else 0) + 22 * (if Sat X S l then 1 else 0) := by
    have high := h.cap l (mw.1 l hl)
    have low := six_floor h xz ws b.size b.full hl
    have c := (limits h (mw.1 l hl)).2.2.2
    have hi := fun a : Sat X S l => Block.sat_high h b hl a ws
    have flag : Flag X Z S l x := ⟨W,hl,ws,b⟩
    have rr : rate mode = 222 ∨ rate mode = 223 := by cases mode <;> decide
    by_cases sat : Sat X S l
    · have z := hi sat
      simp [price,xz,sat,z,sat.1,sat.2]
    · simp only [price,xz,sat,flag,if_true,not_true_eq_false,if_false]
      unfold Sat at sat
      split_ifs <;> omega
  have c := sum_le_sum slot
  have a := sum_le_sum bound
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,b.size] at c a
  have n : 33 ≤ ∑ l ∈ W, l.card := by
    rw [← b.full]
    exact card_biUnion_le
  have j := sum_le_sum_of_subset ws (f := price mode X Z S x)
  have k := few_short (n := 3) (c := 20) (k := 4) b.size (by rw [b.full]; decide)
    (fun V sub => three h (fun l hl => mw.1 l (sub hl)))
  have p (l) (_ : l ∈ W) :
      (if Sat X S l then 1 else 0) + (if l.card = 5 then 1 else 0) +
        (if l.card = 7 then 1 else 0) ≤ 1 := by
    unfold Sat
    split_ifs <;> omega
  have u := sum_le_sum p
  simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,b.size] at u
  have ra : rate mode = 222 ∨ rate mode = 223 := by cases mode <;> decide
  by_cases f : (W.filter fun l => l.card = 4).Nonempty
  · obtain ⟨l,hl⟩ := f
    have o := one_spare h b (mem_filter.mp hl).1 (mem_filter.mp hl).2
    by_cases two : 1 < (W.filter fun i => i.card = 4).card
    · obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp two
      have := no_two h b (mem_filter.mp hp).1 (mem_filter.mp hp).2
        (mem_filter.mp hq).1 (mem_filter.mp hq).2 pq
      rcases ra with r | r <;> rw [r] at a ⊢ <;> omega
    rcases ra with r | r <;> rw [r] at a ⊢ <;> omega
  · rw [not_nonempty_iff_eq_empty.mp f,card_empty] at a
    by_cases sev : (W.filter fun l => l.card = 7).Nonempty
    · have := card_pos.mpr sev
      rcases ra with r | r <;> rw [r] at a ⊢ <;> omega
    have top (l) (hl : l ∈ W) : l.card ≤ 6 := by
      have := h.cap l (mw.1 l hl)
      have ne : l.card ≠ 7 := fun e => sev ⟨l,mem_filter.mpr ⟨hl,e⟩⟩
      omega
    have s := count_sat h b
    have t := count_spares b top
    rcases ra with r | r <;> rw [r] at a ⊢ <;> omega

def Ordinary (S : Point → D) (x : Point) : Prop :=
  ∀ W ⊆ S x, W.card = 6 → (W.biUnion id).card ≠ 33

theorem ordinary_line (h : Data X Z S) (xz : x ∈ Z) (ord : Ordinary S x) (lx : l ∈ S x) :
    3 ≤ l.card ∧ (l.card = 4 → (users X S l).card ≤ 2) := by
  have xa := h.sub xz
  have cx := h.cov x xa
  constructor
  · have e := IsCover.erase_bound h.gc xa cx lx
    by_contra! bad
    exact ord _ (erase_subset l (S x)) (by rw [card_erase_of_mem lx,cx.1]) (by omega)
  · intro eq
    by_contra! big
    obtain ⟨T,_,m,c,e,_,f⟩ := small h (cx.2.1 l lx) (by omega)
      (by unfold BinaryGrowth.Excess; omega)
    have xu : x ∈ users X S l := mem_filter.mpr ⟨xa,lx⟩
    rw [e] at xu
    have tc : T.card = 6 := by omega
    have lim := m.2
    rw [tc] at lim
    simp only [tri] at lim
    exact ord T ((m.off_users h.gc h.cov (by omega)).2 x xu) tc (by omega)

theorem ordinary_cost (h : Data X Z S) (xz : x ∈ Z) (ord : Ordinary S x) :
    240 + 5 * base mode ≤ ∑ l ∈ S x, price mode X Z S x l := by
  have xa := h.sub xz
  have cx := h.cov x xa
  have d := few_short (n := 4) (c := 25) (k := 3) cx.1
    (by rw [cx.2.2,card_erase_of_mem xa,h.gc.1]; decide)
    (fun V sub => four h (fun l hl => cx.2.1 l (sub hl)))
  have ba : 171 ≤ base mode ∧ base mode ≤ 174 := by cases mode <;> decide
  have ra : 222 ≤ rate mode := by cases mode <;> decide
  let T := (S x).filter fun l => l.card = 3
  by_cases many : 2 ≤ T.card
  · have bound (l) (hl : l ∈ S x) :
        base mode ≤ price mode X Z S x l + (base mode - 120) * (if l.card = 3 then 1 else 0) := by
      obtain ⟨lo,lim⟩ := ordinary_line h xz ord hl
      have top := h.cap l (cx.2.1 l hl)
      have u := (limits h (cx.2.1 l hl)).2.2.2
      by_cases sat : Sat X S l
      · have hx : x ∈ users X S l := mem_filter.mpr ⟨xa,hl⟩
        have hi : Saturated.high X S l x := by
          by_contra no
          have a := (Saturated.residual_spread h.gc h.cov (cx.2.1 l hl) sat.1 sat.2 hx no).2.2
          have sub : T ⊆ ((S x).erase l).filter fun m => m.card = 3 := by
            intro m hm
            obtain ⟨m1,m2⟩ := mem_filter.mp hm
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => by rw [e,sat.1] at m2; omega,m1⟩,m2⟩
          exact (not_le_of_gt many) ((card_le_card sub).trans a)
        simp [price,xz,sat.1,sat.2,hi]; omega
      · unfold Sat at sat
        simp only [price,xz,not_true_eq_false,if_false]
        split_ifs <;> omega
    have b := sum_le_sum bound
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,cx.1] at b
    have bb : base mode = 171 ∨ base mode = 174 := by cases mode <;> decide
    rcases bb with e | e <;> rw [e] at b ⊢ <;> omega
  · have bound (l) (hl : l ∈ S x) :
        166 ≤ price mode X Z S x l + 46 * (if l.card = 3 then 1 else 0) := by
      obtain ⟨lo,lim⟩ := ordinary_line h xz ord hl
      simp only [price,xz,not_true_eq_false,if_false]
      split_ifs <;> omega
    have b := sum_le_sum bound
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,cx.1] at b
    unfold T at many
    omega


theorem extras {Y : F} (gc : IsGC 7 X) (cov : ∀ x ∈ X, IsCover X x (S x))
    (mw : MaxUnion X W) (size : W.card = 5) (ye : Y = X \ W.biUnion id)
    (p : Point → F → ℕ) (good : ∀ x ∈ Y, ∀ m : F, 3 ≤ m.card → 40 ≤ p x m) :
    360 ≤ ∑ x ∈ Y, ∑ m ∈ S x \ W, p x m := by
  obtain ⟨n,use⟩ := mw.off_users gc cov (by omega)
  rw [size,← ye] at n
  rw [← ye] at use
  change Y.card = 6 at n
  have sub : Y ⊆ X := by rw [ye]; exact sdiff_subset
  let C := ((XM.traces X) \ W).filter fun l => 3 ≤ (Y ∩ l).card
  have avoid (x) (hx : x ∈ Y) : ∃ l ∈ C, x ∉ l := by
    obtain ⟨c,ls,co⟩ := cov x (sub hx)
    have ws := use x hx
    have inc : Y.erase x ⊆ (S x \ W).biUnion fun l => Y ∩ l := by
      intro z hz
      obtain ⟨zx,zy⟩ := mem_erase.mp hz
      obtain ⟨l,hl,zl⟩ := mem_biUnion.mp (show z ∈ (S x).biUnion id by
        rw [co]; exact mem_erase.mpr ⟨zx,sub zy⟩)
      have not : l ∉ W := by
        intro lw
        rw [ye] at zy
        exact (mem_sdiff.mp zy).2 (mem_biUnion.mpr ⟨l,lw,zl⟩)
      exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,not⟩,mem_inter.mpr ⟨zy,zl⟩⟩
    by_contra! bad
    have two (l) (hl : l ∈ S x \ W) : (Y ∩ l).card ≤ 2 := by
      by_contra! e
      have h := mem_sdiff.mp hl
      have lc : l ∈ C := mem_filter.mpr ⟨mem_sdiff.mpr ⟨XM.trace_mem.mpr (ls l h.1),h.2⟩,e⟩
      have hit : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l,h.1,bad l lc⟩
      rw [co] at hit
      exact notMem_erase _ _ hit
    have k := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ _ two)
    rw [card_erase_of_mem hx,n,card_sdiff_of_subset ws,c,size] at k
    omega
  have lin (l) (hl : l ∈ C) := XM.trace_mem.mp (mem_sdiff.mp (mem_filter.mp hl).1).1
  have notin (l) (hl : l ∈ C) := (mem_sdiff.mp (mem_filter.mp hl).1).2
  have major (l) (hl : l ∈ C) := (mem_filter.mp hl).2
  have many : 3 ≤ C.card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by omega)
    obtain ⟨l,hl,_⟩ := avoid x hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Y ∩ l).card from lt_of_lt_of_le (by decide) (major l hl))
    obtain ⟨m,hm,ym⟩ := avoid y (mem_inter.mp hy).1
    have ml : m ≠ l := fun e => ym (e.symm ▸ (mem_inter.mp hy).2)
    have hit : (Y ∩ l ∩ m).Nonempty := by
      by_contra no
      have ds : Disjoint (Y ∩ l) (Y ∩ m) := disjoint_left.mpr fun z zl zm =>
        no ⟨z,mem_inter.mpr ⟨zl,(mem_inter.mp zm).2⟩⟩
      let T := insert m (insert l W)
      have tc : T.card = 7 := by
        have out : m ∉ insert l W := by simp [ml,notin m hm]
        unfold T
        rw [card_insert_of_notMem out,card_insert_of_notMem (notin l hl),size]
      have tr : ∀ t ∈ T, IsLine X t := by
        simp only [T,forall_mem_insert]
        exact ⟨lin m hm,lin l hl,mw.1⟩
      have upper := union_lines_capacity gc (show T.card ≤ 7 by omega) tr
      rw [tc] at upper
      simp only [tri] at upper
      have uv : Y ∩ l ∪ Y ∩ m = Y :=
        eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
          (by rw [card_union_of_disjoint ds,n]; exact Nat.add_le_add (major l hl) (major m hm))
      have inc : X ⊆ T.biUnion id := by
        intro z hz
        simp only [T,biUnion_insert,id_eq,mem_union]
        by_cases a : z ∈ W.biUnion id
        · exact Or.inr (Or.inr a)
        have zy : z ∈ Y := by rw [ye]; exact mem_sdiff.mpr ⟨hz,a⟩
        rw [← uv] at zy
        rcases mem_union.mp zy with zl | zm
        · exact Or.inr (Or.inl (mem_inter.mp zl).2)
        · exact Or.inl (mem_inter.mp zm).2
      have k := card_le_card inc
      rw [gc.1] at k
      omega
    obtain ⟨z,hz⟩ := hit
    obtain ⟨k,hk,zk⟩ := avoid z (mem_inter.mp (mem_inter.mp hz).1).1
    have kl : k ≠ l := fun e => zk (e.symm ▸ (mem_inter.mp (mem_inter.mp hz).1).2)
    have km : k ≠ m := fun e => zk (e.symm ▸ (mem_inter.mp hz).2)
    have a := card_le_card (show ({k,m,l} : D) ⊆ C by simp [insert_subset_iff,hk,hm,hl])
    simpa [kl,km,ml] using a
  have low (l) (hl : l ∈ C) :
      120 ≤ ∑ x ∈ Y, if l ∈ S x \ W then p x l else 0 := by
    let V := insert l W
    have vc : V.card = 6 := by unfold V; rw [card_insert_of_notMem (notin l hl),size]
    have tr : ∀ m ∈ V, IsLine X m := by
      simp only [V,forall_mem_insert]
      exact ⟨lin l hl,mw.1⟩
    have upper := union_lines_capacity gc (show V.card ≤ 7 by omega) tr
    have eq : X \ V.biUnion id = Y \ l := by
      rw [ye]
      ext; simp [V,biUnion_insert,and_comm,and_left_comm]
    have s : (Y \ l).card ≤ 3 := by
      have a := card_sdiff_add_card_inter Y l
      have := major l hl
      omega
    have sub : V.biUnion id ⊆ X := biUnion_subset.mpr fun t ht => (tr t ht).sub
    have c := s
    rw [← eq,card_sdiff_of_subset sub,gc.1] at c
    have mv : MaxUnion X V := by
      refine ⟨tr,?_⟩
      rw [vc] at upper ⊢
      simp only [tri] at upper ⊢
      omega
    obtain ⟨sz,uses⟩ := mv.off_users gc cov (by omega)
    rw [vc,eq] at sz
    change (Y \ l).card = 3 at sz
    rw [eq] at uses
    have st : Y \ l ⊆ Y.filter (fun x => l ∈ S x \ W) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
        mem_sdiff.mpr ⟨uses x hx (mem_insert_self _ _),notin l hl⟩⟩
    rw [← sum_filter]
    refine le_trans ?_ (sum_le_sum_of_subset st)
    have big := (major l hl).trans (card_le_card inter_subset_right)
    have le := sum_le_sum (s := Y \ l) fun x hx => good x (mem_sdiff.mp hx).1 l big
    rwa [sum_const,sz,smul_eq_mul] at le
  have lower := sum_le_sum low
  rw [sum_const,smul_eq_mul,sum_comm] at lower
  refine le_trans (show 360 ≤ C.card * 120 by omega) (lower.trans (sum_le_sum ?_))
  intro x _
  rw [← sum_filter]
  exact sum_le_sum_of_subset (fun _ hl => (mem_filter.mp hl).2)


theorem column (h : Data X Z S) (hl : IsLine X l) :
    (∑ x ∈ users X S l, price mode X Z S x l) ≤ 60 * unitCost l := by
  obtain ⟨t,f,v,s⟩ := limits h hl
  have cap := h.cap l hl
  let U := users X S l
  have bound (c : ℕ) (cost : ∀ x ∈ U, price mode X Z S x l ≤ c) :
      (∑ x ∈ U, price mode X Z S x l) ≤ U.card * c := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum cost
  by_cases low : l.card ≤ 2
  · exact (bound 0 (fun x _ => by simp [price,low])).trans (by simp)
  by_cases three : l.card = 3
  · by_cases hit : ∃ x ∈ U, x ∈ Z
    · obtain ⟨x,xu,xz⟩ := hit
      have one : U.card ≤ 1 := three_once h hl xz (mem_filter.mp xu).2 three
      apply (bound 120 (fun y _ => by simp [price,three]; split <;> decide)).trans
      simp only [unitCost,three,if_true]
      omega
    · push Not at hit
      have a : U.card ≤ 3 := t three
      apply (bound 40 (fun y hy => by simp [price,three,hit y hy])).trans
      simp only [unitCost,three,if_true]
      omega
  by_cases four : l.card = 4
  · have a : U.card ≤ 3 := f four
    by_cases u : U.card ≤ 2
    · apply (bound 175 (fun y _ => by simp only [price,four]; split_ifs <;> omega)).trans
      simp [unitCost,four]
      omega
    · change ¬ (users X S l).card ≤ 2 at u
      apply (bound 140 (fun y _ => by simp only [price,four,u,if_false]; split_ifs <;> omega)).trans
      simp [unitCost,four]
      unfold U
      omega
  by_cases five : l.card = 5
  · by_cases hit : ∃ x ∈ U, x ∈ Z
    · obtain ⟨x,xu,xz⟩ := hit
      have a : U.card ≤ 4 := five_once h hl xz (mem_filter.mp xu).2 five
      apply (bound 195 (fun y _ => by simp only [price,five]; split_ifs <;> omega)).trans
      simp [unitCost,five]
      omega
    · push Not at hit
      have a : U.card ≤ 6 := v five
      apply (bound 130 (fun y hy => by simp [price,five,hit y hy])).trans
      simp [unitCost,five]
      omega
  by_cases seven : l.card = 7
  · have a : U.card ≤ 8 := h.cheap l hl seven
    let K := U.filter fun x => Flag X Z S l x
    obtain ⟨d,sub⟩ := flags h l
    change 3 ∣ K.card at d
    have ku : K ⊆ U := filter_subset _ _
    have z : (U \ Z).card ≤ (U \ K).card :=
      card_le_card (sdiff_subset_sdiff (Subset.rfl) sub)
    rw [card_sdiff_of_subset ku] at z
    have kr := card_le_card ku
    by_cases out : 6 ≤ (users X S l \ Z).card
    · change 6 ≤ (U \ Z).card at out
      have ne : K.card = 0 := by omega
      apply (bound 210 ?_).trans
      · simp [unitCost,seven]; omega
      · intro x hx
        have no : ¬ Flag X Z S l x := fun fl =>
          (not_lt_of_ge ne.le) (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fl⟩⟩)
        have := show base mode ≤ 210 by cases mode <;> decide
        simp [price,seven,no]
        split <;> omega
    · have e (y : Point) : price mode X Z S y l ≤ base mode +
          (rate mode - base mode) * (if Flag X Z S l y then 1 else 0) := by
        simp [price,seven,out]
        split <;> omega
      have hi := sum_le_sum (s := U) (fun y _ => e y)
      rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter] at hi
      change _ ≤ U.card * base mode + (rate mode - base mode) * K.card at hi
      change (∑ y ∈ U, price mode X Z S y l) ≤ _
      simp [unitCost,seven]
      cases mode <;> simp [base,rate] at hi <;> omega
  have six : l.card = 6 := by omega
  have le : U.card ≤ 7 := s six
  by_cases sm : U.card ≤ 6
  · apply (bound 200 (fun y _ => by unfold price; split_ifs <;> omega)).trans
    simp [unitCost,six]
    omega
  have uc : U.card = 7 := by omega
  change (∑ x ∈ U, price mode X Z S x l) ≤ _
  have price6 (y : Point) : price mode X Z S y l ≤ 178 := by
    have a : (users X S l).card = 7 := uc
    simp only [price,six]
    split_ifs <;> omega
  by_cases many : 6 ≤ (U \ Z).card
  · have k (y) (_ : y ∈ U) :
        price mode X Z S y l + 8 * (if y ∉ Z then 1 else 0) ≤ 178 := by
      by_cases yz : y ∉ Z
      · change 6 ≤ (users X S l \ Z).card at many
        simp [price,six,yz,many]
      · simpa [yz] using price6 y
    have sum := sum_le_sum k
    have eq : (U.filter fun y => y ∉ Z) = U \ Z := by ext; simp
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,eq,uc] at sum
    simp [unitCost,six]
    omega
  · have k (y) (_ : y ∈ U) :
        price mode X Z S y l ≤ 166 + 12 * (if y ∈ Z ∧ Saturated.high X S l y then 1 else 0) := by
      change ¬ 6 ≤ (users X S l \ Z).card at many
      have a : (users X S l).card = 7 := uc
      by_cases yz : y ∈ Z
      · simp [price,six,yz,a]; split <;> decide
      · simp [price,six,yz,many]
    have sum := sum_le_sum k
    have hi := high_max h hl six uc
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,uc] at sum
    simp [unitCost,six]
    unfold U at *
    omega

end OMA.S_g_gasca_maeztu_7.DualGrid
end
section
namespace OMA.S_g_gasca_maeztu_7.DualGrid
open Finset
open scoped Classical
variable {X Z l : F} {W V : D} {S : Point → D} {x : Point} (mode : Bool)

theorem outer_cost (h : Data X Z S) (hx : x ∈ X) (no : x ∉ Z)
    (mw : MaxUnion X W) (size : W.card = 5) (off : x ∉ W.biUnion id) :
    850 ≤ ∑ l ∈ W, price mode X Z S x l := by
  have c := h.cov x hx
  have full : (W.biUnion id).card = 30 := by
    have := mw.2
    rw [size] at this
    simp only [tri] at this
    omega
  have zw := h.core W mw.1 size full
  obtain ⟨n,use⟩ := mw.off_users h.gc h.cov (by omega)
  rw [size] at n
  change (X \ W.biUnion id).card = 6 at n
  have ws := use x (mem_sdiff.mpr ⟨hx,off⟩)
  have carrier (l) (hl : l ∈ W) : 170 + 40*l.card ≤ price mode X Z S x l + 40*6 := by
    have ub := h.cap l (mw.1 l hl)
    have lo := floor5 h mw size hl
    have inc : X \ W.biUnion id ⊆ users X S l \ Z := by
      intro p hp
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hp).1,use p hp hl⟩,
        fun hz => (mem_sdiff.mp hp).2 (zw hz)⟩
    have six : 6 ≤ (users X S l \ Z).card := n.ge.trans (card_le_card inc)
    by_cases lc : l.card = 5
    · simp [price,no,lc]
    by_cases sc : l.card = 6
    · simp [price,no,sc,six]
    have : 210 ≤ rate mode := by cases mode <;> decide
    simp [price,show l.card = 7 by omega,six]
    split <;> omega
  have inside := sum_le_sum carrier
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size] at inside
  have bound : 30 ≤ ∑ l ∈ W, l.card := by rw [← full]; exact card_biUnion_le
  omega

theorem outer_all (h : Data X Z S) (mw : MaxUnion X W) (size : W.card = 5) :
    5460 ≤ ∑ x ∈ X \ W.biUnion id, ∑ l ∈ S x, price mode X Z S x l := by
  let Y := X \ W.biUnion id
  have full : (W.biUnion id).card = 30 := by
    have := mw.2
    rw [size] at this
    simp only [tri] at this
    omega
  have zw := h.core W mw.1 size full
  obtain ⟨n,use⟩ := mw.off_users h.gc h.cov (by omega)
  rw [size] at n
  change Y.card = 6 at n
  have off (x) (hx : x ∈ Y) : x ∉ Z := fun z => (mem_sdiff.mp hx).2 (zw z)
  have carriers := sum_le_sum (s := Y) (fun x hx => outer_cost mode h
    (mem_sdiff.mp hx).1 (off x hx) mw size (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,n] at carriers
  have big (x) (hx : x ∈ Y) (l : F) (hl : 3 ≤ l.card) : 40 ≤ price mode X Z S x l := by
    have a : 40 ≤ rate mode := by cases mode <;> decide
    have b : 40 ≤ base mode := by cases mode <;> decide
    simp only [price,off x hx]
    split_ifs <;> omega
  have bonus := extras h.gc h.cov mw size (Y := Y) rfl (price mode X Z S) big
  change 5460 ≤ ∑ x ∈ Y, ∑ l ∈ S x, price mode X Z S x l
  have e (x) (hx : x ∈ Y) :
      (∑ l ∈ S x, price mode X Z S x l) =
      (∑ l ∈ S x \ W, price mode X Z S x l) + (∑ l ∈ W, price mode X Z S x l) :=
    (sum_sdiff (use x hx)).symm
  rw [sum_congr rfl e,sum_add_distrib]
  omega

theorem incidence_bound (h : Data X Z S) : (∑ l ∈ XM.traces X, unitCost l) ≤ 623 := by
  have cap : XM.Capped X 7 := fun u p => h.cap7 u p
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have u (l : F) : unitCost l = 2 * (if l.card = 3 then 1 else 0) +
      7 * (if l.card = 4 then 1 else 0) + 13 * (if l.card = 5 then 1 else 0) +
      20 * (if l.card = 6 then 1 else 0) + 28 * (if l.card = 7 then 1 else 0) := by
    unfold unitCost
    split_ifs <;> omega
  simp only [u,sum_add_distrib,← mul_sum,← card_filter]
  unfold XM.linesOf at geom
  omega

theorem charge (h : Data X Z S) :
    (∑ x ∈ X, ∑ l ∈ S x, price mode X Z S x l) ≤ 60 * 623 := by
  have bound := sum_le_sum (s := XM.traces X) (fun l hl => column mode h (l := l) (XM.trace_mem.mp hl))
  have e : (∑ l ∈ XM.traces X, ∑ x ∈ users X S l, price mode X Z S x l) =
      ∑ x ∈ X, ∑ l ∈ S x, price mode X Z S x l := by
    simp only [users,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    have ss : S x ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr ((h.cov x hx).2.1 l hl)
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ss]
  rw [e,← mul_sum] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (incidence_bound h))


theorem regular_sum (h : Data X Z S) :
    ((Z.filter fun x => Ordinary S x).card * (240 + 5 * base mode)) +
    ((Z \ (Z.filter fun x => Ordinary S x)).card * (880 + rate mode)) ≤
      ∑ x ∈ Z, ∑ l ∈ S x, price mode X Z S x l := by
  let A := Z.filter fun x => Ordinary S x
  have a := sum_le_sum (s := A) (fun x hx =>
    ordinary_cost mode h (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have e (x) (hx : x ∈ Z \ A) : 880 + rate mode ≤ ∑ l ∈ S x, price mode X Z S x l := by
    obtain ⟨xz,no⟩ := mem_sdiff.mp hx
    have bad : ¬ Ordinary S x := fun yes => no (mem_filter.mpr ⟨xz,yes⟩)
    unfold Ordinary at bad
    push Not at bad
    obtain ⟨W,ws,c,f⟩ := bad
    exact block_cost mode h (W := W) ⟨c,f,x,xz,ws⟩ xz ws
  have b := sum_le_sum e
  rw [sum_const,smul_eq_mul] at a b
  rw [← sum_sdiff (show A ⊆ Z from filter_subset _ _),add_comm]
  exact Nat.add_le_add b a

theorem grid_cost (h : Data X Z S) (mw : MaxUnion X W) (sw : W.card = 5)
    (mv : MaxUnion X V) (sv : V.card = 5)
    (dis : Disjoint (X \ W.biUnion id) (X \ V.biUnion id))
    (z : Z = W.biUnion id ∩ V.biUnion id) :
    ((Z.filter fun x => Ordinary S x).card * (240 + 5 * base mode)) +
    ((Z \ (Z.filter fun x => Ordinary S x)).card * (880 + rate mode)) ≤ 26460 := by
  have e : X \ Z = (X \ W.biUnion id) ∪ (X \ V.biUnion id) := by
    ext; simp only [z,mem_sdiff,mem_inter,mem_union]; tauto
  have bound := charge mode h
  rw [← sum_sdiff h.sub,e,sum_union dis] at bound
  have a := outer_all mode h mw sw
  have b := outer_all mode h mv sv
  have c := regular_sum mode h
  omega

theorem many_grid (gc : IsGC 7 X) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (cov : ∀ x ∈ X, IsCover X x (S x))
    {G : Finset D} (few : G.card = 2)
    (exactG : ∀ T, T ∈ G ↔ (∀ l ∈ T, IsLine X l) ∧ T.card = 5 ∧ (T.biUnion id).card = 30)
    (wg : W ∈ G) (vg : V ∈ G) (ne : W ≠ V)
    (dis : Disjoint (X \ W.biUnion id) (X \ V.biUnion id))
    (big : (W.biUnion id ∩ V.biUnion id).card = 24) :
    ∃ l, IsLine X l ∧ l.card = 7 ∧ 9 ≤ (users X S l).card := by
  by_contra! sm
  have cheap (l) (hl : IsLine X l) (e : l.card = 7) : (users X S l).card ≤ 8 :=
    Nat.le_of_lt_succ (sm l hl e)
  let Z := W.biUnion id ∩ V.biUnion id
  obtain ⟨lw,sw,fw⟩ := (exactG W).mp wg
  obtain ⟨lv,sv,fv⟩ := (exactG V).mp vg
  have mw : MaxUnion X W := ⟨lw,by rw [sw,fw]; decide⟩
  have mv : MaxUnion X V := ⟨lv,by rw [sv,fv]; decide⟩
  have eg : ({W,V} : Finset D) = G :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,wg,vg]) (by simp [few,ne])
  have shared (T : D) (lines : ∀ l ∈ T, IsLine X l) (size : T.card = 5)
      (full : (T.biUnion id).card = 30) : Z ⊆ T.biUnion id := by
    have tg := (exactG T).mpr ⟨lines,size,full⟩
    rw [← eg,mem_insert,mem_singleton] at tg
    rcases tg with rfl | rfl
    · exact inter_subset_left
    · exact inter_subset_right
  have out (x) (_ : x ∈ X) (no : x ∉ Z) : ∃ T : D, MaxUnion X T ∧ T.card = 5 ∧ x ∉ T.biUnion id := by
    by_cases hit : x ∈ W.biUnion id
    · exact ⟨V,mv,sv,fun a => no (mem_inter.mpr ⟨hit,a⟩)⟩
    exact ⟨W,mw,sw,hit⟩
  have sub : Z ⊆ X := inter_subset_left.trans (biUnion_subset.mpr fun t ht => (lw t ht).sub)
  have h : Data X Z S := ⟨gc,cap,cheap,out,sub,cov,shared⟩
  have a := grid_cost true h mw sw mv sv dis rfl
  have b := grid_cost false h mw sw mv sv dis rfl
  change Z.card = 24 at big
  rw [card_sdiff_of_subset (filter_subset _ _),big] at a b
  simp [rate,base] at a b
  omega


end OMA.S_g_gasca_maeztu_7.DualGrid
end


/- === inlined module: W24ESyz === -/
section
namespace OMA.S_g_gasca_maeztu_7.TripleTest
open Finset Module MvPolynomial
open scoped Classical
noncomputable section

abbrev F := Finset Point
abbrev D := Finset F
abbrev Vec := Fin 3 → Curve
abbrev Coef := Fin 3 → DSpace 2

def relation (Q A : Vec) : Prop := ∑ i, Q i * A i = 0
def free (Q : Vec) : Prop := ∀ A, relation Q A → (∀ i, (A i).totalDegree ≤ 1) → ∀ i, A i = 0
def raw (a : Coef) : Vec := fun i => (a i).val

variable {X R : F} {Q A B : Vec}

theorem primitive (h : free Q) (ha : relation Q A) (da : ∀ i, (A i).totalDegree ≤ 2)
    (na : ∃ i, A i ≠ 0) {a : Curve} (dv : ∀ i, a ∣ A i) : a.totalDegree = 0 := by
  choose b e using dv
  obtain ⟨j,n⟩ := na
  have nz : a ≠ 0 := fun z => n (by rw [e j,z,zero_mul])
  by_contra pos
  have rel : relation Q b := by
    unfold relation
    apply mul_left_cancel₀ nz
    rw [mul_zero,mul_sum]
    unfold relation at ha
    exact (sum_congr rfl (fun i _ => by rw [e i]; ring)).trans ha
  have d (i) : (b i).totalDegree ≤ 1 := by
    by_cases nb : b i = 0
    · simp [nb]
    have k := da i
    rw [e i,totalDegree_mul_of_isDomain nz nb] at k
    omega
  exact n (by rw [e j,h b rel d j,mul_zero])

theorem incompatible (h : free Q) (hb : relation Q B)
    (db : ∀ i, (B i).totalDegree ≤ 2)
    (nb : ∃ i, B i ≠ 0) {j : Fin 3} {p : Point}
    (sep : valAt p (A j) ≠ 0) (van : valAt p (B j) = 0)
    (cross : ∀ k, A j * B k = B j * A k) : False := by
  have n : A j ≠ 0 := fun z => sep (by rw [z,map_zero])
  have nz : B j ≠ 0 := by
    obtain ⟨k,nk⟩ := nb
    exact fun z => mul_ne_zero n nk (by rw [cross k,z,zero_mul])
  obtain ⟨a,b,c,co,ea,eb⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ n (B j)
  have nc : c ≠ 0 := fun z => n (by rw [← ea,z,zero_mul])
  have e (k) : a * B k = b * A k := by
    apply mul_left_cancel₀ nc
    rw [← mul_assoc,← mul_assoc,ea,eb,cross]
  have div (k) : b ∣ B k := co.symm.dvd_of_dvd_mul_left (e k ▸ (dvd_mul_right b (A k)))
  have d := primitive h hb db nb div
  have c0 : valAt p c ≠ 0 := fun z => sep (by rw [← ea,map_mul,z,zero_mul])
  have b0 : valAt p b = 0 := by
    rw [← eb,map_mul] at van
    exact (mul_eq_zero.mp van).resolve_left c0
  have eq := totalDegree_eq_zero_iff_eq_C.mp d
  rw [eq] at b0
  simp [valAt] at b0
  exact nz (by rw [← eb,eq,b0,map_zero,mul_zero])

def det (A B : Vec) := A 1 * B 2 - B 1 * A 2
theorem identities (ha : relation Q A) (hb : relation Q B) :
    Q 1 * det A B = Q 0 * (B 0 * A 2 - A 0 * B 2) ∧
    Q 2 * det A B = Q 0 * (A 0 * B 1 - B 0 * A 1) := by
  simp only [relation,Fin.sum_univ_three] at ha hb
  unfold det
  constructor
  · linear_combination B 2 * ha - A 2 * hb
  · linear_combination A 1 * hb - B 1 * ha

theorem proportional (ha : relation Q A) (hb : relation Q B)
    (nz : Q 0 ≠ 0) (zero : det A B = 0) :
    ∀ i j, A i * B j = B i * A j := by
  obtain ⟨a,b⟩ := identities ha hb
  rw [zero,mul_zero] at a b
  have c := sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left nz)
  have d := sub_eq_zero.mp ((mul_eq_zero.mp b.symm).resolve_left nz)
  have e := sub_eq_zero.mp zero
  have rev (i j) (h : A i * B j = B i * A j) : A j * B i = B j * A i :=
    (mul_comm ..).trans (h.symm.trans (mul_comm ..))
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact c.symm | exact d | exact e | exact rev _ _ c.symm | exact rev _ _ d |
      exact rev _ _ e | exact mul_comm .. 

theorem divide {u : F → Equation} {T : Fin 3 → D} (hu : Eqs X u)
    (lines : ∀ i, ∀ l ∈ T i, IsLine X l)
    (none : ∀ l ∈ T 0, l ∈ T 1 → l ∉ T 2)
    (ha : relation (fun i => lp u (T i)) A)
    (hb : relation (fun i => lp u (T i)) B) :
    lp u (T 0) ∣ det A B := by
  have dv (l) (hl : l ∈ T 0) : form (u l) ∣ det A B := by
    obtain ⟨a,b⟩ := identities ha hb
    have pr := form_prime (hu l (lines 0 l hl)).1
    have d : form (u l) ∣ lp u (T 0) := dvd_prod_of_mem _ hl
    by_contra bad
    have m : form (u l) ∣ lp u (T 1) * det A B := by rw [a]; exact dvd_mul_of_dvd_left d _
    have n : form (u l) ∣ lp u (T 2) * det A B := by rw [b]; exact dvd_mul_of_dvd_left d _
    exact none l hl (hu.dvd (lines 1) (lines 0 l hl) ((pr.dvd_mul.mp m).resolve_right bad))
      (hu.dvd (lines 2) (lines 0 l hl) ((pr.dvd_mul.mp n).resolve_right bad))
  suffices ∀ t ⊆ T 0, lp u t ∣ det A B from this _ (Subset.rfl)
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simp [lp]
  | @insert l t out ih =>
    intro s
    obtain ⟨hl,st⟩ := insert_subset_iff.mp s
    obtain ⟨p,hp⟩ := ih st
    have d := dv l hl
    rw [hp] at d
    have n : ¬ form (u l) ∣ lp u t :=
      fun f => out (hu.dvd (fun m hm => lines 0 m (st hm)) (lines 0 l hl) f)
    obtain ⟨v,e⟩ := ((form_prime (hu l (lines 0 l hl)).1).dvd_mul.mp d).resolve_left n
    exact ⟨v,by rw [hp,e]; unfold lp; rw [prod_insert out]; ring⟩

def eqn (Q : Vec) : Coef →ₗ[ℝ] Curve where
  toFun a := ∑ i, Q i * (a i).val
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' r a := by simp [smul_sum]

theorem dim_pi (U : Type) [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U] :
    finrank ℝ (Fin 3 → U) = 3 * finrank ℝ U := by
  rw [Module.finrank_pi_fintype (R := ℝ) (M := fun _ : Fin 3 => U)]
  simp

theorem dim_pair (U V : Type) [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] [Module.Finite ℝ U] [Module.Finite ℝ V] :
    finrank ℝ (U × V) = finrank ℝ U + finrank ℝ V := Module.finrank_prod

theorem rank {d : ℕ}
    (gc : IsGC 7 X) (dd : d = 4 ∨ d = 5)
    (sz : ∀ i, (Q i).totalDegree = d)
    (zr : ∀ i, ∀ x ∈ R, valAt x (Q i) = 0)
    (dim : finrank ℝ (I R (d+2)) ≤ d+11)
    (f : free Q)
    (divide : ∀ A B, relation Q A → relation Q B → Q 0 ∣ det A B) : False := by
  let M : Coef →ₗ[ℝ] ↥(I R (d+2)) :=
    LinearMap.codRestrict _ ((eqn Q).codRestrict (DSpace (d+2)) (fun a =>
      (mem_restrictTotalDegree _ _ _).mpr (by
        change (∑ i, Q i * (a i).val).totalDegree ≤ d+2
        exact totalDegree_finsetSum_le (fun i _ =>
          (totalDegree_mul ..).trans (Nat.add_le_add (sz i).le (deg_mem (a i))))))) (fun a =>
        mem_I.mpr fun x hx => by
          change valAt x (∑ i, Q i * (a i).val) = 0
          rw [map_sum]
          exact sum_eq_zero fun i _ => by rw [map_mul,zr i x hx,zero_mul])
  have c : finrank ℝ Coef = 18 := by
    unfold Coef
    exact (dim_pi ↥(DSpace 2)).trans (by rw [dim_space])
  have rel (a : Coef) (ha : M a = 0) : relation Q (raw a) :=
    congrArg (fun z : ↥(I R (d+2)) => z.val.val) ha
  have dz (a : Coef) (i) : (raw a i).totalDegree ≤ 2 := deg_mem _
  have non (a : Coef) (nz : a ≠ 0) : ∃ i, raw a i ≠ 0 := by
    by_contra! no
    exact nz (funext fun i => Subtype.ext (no i))
  have ni : ¬ Function.Injective M := by
    intro inj
    have := LinearMap.finrank_le_finrank_of_injective inj
    omega
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨u,v,eq,ne⟩ := ni
  let a := u-v
  have na : a ≠ 0 := sub_ne_zero.mpr ne
  have ma : M a = 0 := by rw [show a = u-v from rfl,map_sub,eq,sub_self]
  obtain ⟨j,nj⟩ := non a na
  let A := raw a
  obtain ⟨x,_,ax⟩ : ∃ x ∈ X, valAt x (A j) ≠ 0 := by
    by_contra! bad
    exact nj (vanishing_zero gc _ ((dz a j).trans (by decide)) bad)
  have nz : Q 0 ≠ 0 := by
    intro bad
    have eq := sz 0
    rw [bad,totalDegree_zero] at eq
    omega
  obtain ⟨y,_,qy⟩ : ∃ y ∈ X, valAt y (Q 0) ≠ 0 := by
    by_contra! bad
    exact nz (vanishing_zero gc _ (by rw [sz]; omega) bad)
  let ev (x : Point) (i : Fin 3) : Coef →ₗ[ℝ] ℝ := {
    toFun := fun b => valAt x (raw b i)
    map_add' := by intro b c; simp [raw]
    map_smul' := by intro c b; simp [raw] }
  let w : Coef →ₗ[ℝ] ℝ := (ev y 1 a) • (ev y 2) - (ev y 2 a) • (ev y 1)
  have pick : ∃ b : Coef, b ≠ 0 ∧ M b = 0 ∧ ev x j b = 0 ∧ (d = 4 → w b = 0) := by
    rcases dd with e | e
    · let p := M.prod ((ev x j).prod w)
      have ni : ¬ Function.Injective p := by
        intro inj
        have r := LinearMap.finrank_le_finrank_of_injective inj
        have e1 := dim_pair ↥(I R (d+2)) (ℝ × ℝ)
        have e2 := dim_pair ℝ ℝ
        rw [Module.finrank_self] at e2
        replace r := r.trans e1.le
        rw [e2] at r
        omega
      unfold Function.Injective at ni
      push Not at ni
      obtain ⟨r,s,rs,n⟩ := ni
      have e : p (r-s) = 0 := by rw [map_sub,rs]; exact sub_self (p s)
      exact ⟨r-s,sub_ne_zero.mpr n,congrArg Prod.fst e,
        congrArg Prod.fst (congrArg Prod.snd e),fun _ => congrArg Prod.snd (congrArg Prod.snd e)⟩
    · let p := M.prod (ev x j)
      have ni : ¬ Function.Injective p := by
        intro inj
        have r := LinearMap.finrank_le_finrank_of_injective inj
        have e1 := dim_pair ↥(I R (d+2)) ℝ
        rw [Module.finrank_self] at e1
        replace r := r.trans e1.le
        omega
      unfold Function.Injective at ni
      push Not at ni
      obtain ⟨r,s,rs,n⟩ := ni
      have e' : p (r-s) = 0 := by rw [map_sub,rs]; exact sub_self (p s)
      exact ⟨r-s,sub_ne_zero.mpr n,congrArg Prod.fst e',congrArg Prod.snd e',by omega⟩
  obtain ⟨b,nb,mb,bx,wb⟩ := pick
  let B := raw b
  have zero : det A B = 0 := by
    by_contra nn
    have upper : (det A B).totalDegree ≤ 4 :=
      (totalDegree_sub ..).trans (max_le
        ((totalDegree_mul ..).trans (Nat.add_le_add (dz a 1) (dz b 2)))
        ((totalDegree_mul ..).trans (Nat.add_le_add (dz b 1) (dz a 2))))
    obtain ⟨p,hp⟩ := divide A B (rel a ma) (rel b mb)
    have np : p ≠ 0 := fun z => nn (by rw [hp,z,mul_zero])
    rw [hp,totalDegree_mul_of_isDomain nz np,sz] at upper
    have y0 : valAt y (det A B) = 0 := by
      unfold det
      rw [map_sub,map_mul,map_mul,mul_comm (valAt y (B 1))]
      exact wb (by omega)
    rw [hp,map_mul] at y0
    have null := (mul_eq_zero.mp y0).resolve_left qy
    have c := totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)
    rw [c] at null
    simp [valAt] at null
    exact np (by rw [c,null,map_zero])
  exact incompatible f (rel b mb) (dz b) (non b nb) ax bx
    (proportional (rel a ma) (rel b mb) nz zero j)


theorem thirteen (cap : Capped X 7) (sub : R ⊆ X) (c : R.card = 13) :
    finrank ℝ (I R 6) = 15 := by
  have sep (x) (hx : x ∈ R) : CanSep 6 R x := by
    have bound (y) (hy : y ∈ R.erase x) :
        ((R.erase x).filter (Aligned x y)).card ≤ 6 := by
      have good := join_proper (ne_of_mem_erase hy).symm
      have lim := cap (join x y) good
      have xp : x ∈ lineSet X (join x y) := mem_filter.mpr ⟨sub hx,join_left x y⟩
      have inc : ((R.erase x).filter (Aligned x y)) ⊆ (lineSet X (join x y)).erase x := by
        intro v hv
        obtain ⟨r,a⟩ := mem_filter.mp hv
        exact mem_erase.mpr ⟨ne_of_mem_erase r,mem_filter.mpr
          ⟨sub (mem_of_mem_erase r),join_through.mpr (by unfold Aligned at *; linarith)⟩⟩
      exact (card_le_card inc).trans (by rw [card_erase_of_mem xp]; omega)
    obtain ⟨g,d,n,z⟩ := pairing_separator x 6 (R.erase x) (notMem_erase _ _)
      (by rw [card_erase_of_mem hx,c]) bound
    exact ⟨g,d,n,fun y hy ne => z y (mem_erase.mpr ⟨ne,hy⟩)⟩
  have sur : Function.Surjective (samples R 6) :=
    fun g => interpolate_users g (fun x _ => sep x x.property)
  have dim := (samples R 6).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space,c] at dim
  unfold I
  omega

theorem off_linear (h : IsGC 7 X) {W : D} (mw : MaxUnion X W) (size : W.card = 6)
    {P : Curve} (deg : P.totalDegree ≤ 1) (z : ∀ x ∈ X \ W.biUnion id, valAt x P = 0) :
    P = 0 := by
  obtain ⟨u,hu⟩ := eqs_exist X
  have good := fun l hl => (hu l (mw.1 l hl)).1
  have nz : lp u W ≠ 0 := prod_ne_zero_iff.mpr fun l hl => form_ne_zero (good l hl)
  have degW : (lp u W).totalDegree = 6 := (partner_product good).trans size
  have d := (totalDegree_mul (lp u W) P).trans (Nat.add_le_add degW.le deg)
  have e : lp u W * P = 0 := by
    apply vanishing_zero h _ d
    intro x hx
    rw [map_mul]
    by_cases hit : x ∈ W.biUnion id
    · rw [(hu.zero mw.1 hx).mpr hit,zero_mul]
    rw [z x (mem_sdiff.mpr ⟨hx,hit⟩),mul_zero]
  exact (mul_eq_zero.mp e).resolve_left nz

theorem free_factors {W T : Fin 3 → D} (gc : IsGC 7 X)
    (mx : ∀ i, MaxUnion X (W i)) (size : ∀ i, (W i).card = 6)
    (sub : ∀ i, T i ⊆ W i)
    (hits : ∀ i j, i ≠ j → X \ (W i).biUnion id ⊆ (T j).biUnion id)
    {u} (hu : Eqs X u) : free (fun i => lp u (T i)) := by
  intro A ha da i
  apply off_linear gc (mx i) (size i) (da i)
  intro x hx
  have xx := (mem_sdiff.mp hx).1
  have ls (j) (l) (hl : l ∈ T j) := (mx j).1 l (sub j hl)
  have nz : valAt x (lp u (T i)) ≠ 0 := fun z =>
    (mem_sdiff.mp hx).2 (biUnion_subset_biUnion_of_subset_left id (sub i) ((hu.zero (ls i) xx).mp z))
  unfold relation at ha
  have k := congrArg (valAt x) ha
  rw [map_zero,map_sum,sum_eq_single i,map_mul] at k
  · exact (mul_eq_zero.mp k).resolve_left nz
  · intro j _ ne
    rw [map_mul,(hu.zero (ls j) xx).mpr (hits i j ne.symm hx),zero_mul]
  · intro f
    exact False.elim (f (mem_univ _))

variable {S : Point → D} {l : F} {W : Fin 3 → D}
theorem no_three_common (gc : IsGC 7 X) (cov : ∀ x ∈ X, IsCover X x (S x))
    (u : (users X S l).card = 9) {P : D} (lw : l ∈ P) (size : P.card = 3)
    (co : ∀ x ∈ users X S l, P ⊆ S x) : False := by
  have eq : X.filter (fun x => P ⊆ S x) = users X S l := by
    ext x
    simp only [mem_filter,users]
    exact ⟨fun a => ⟨a.1,a.2 lw⟩,fun a => ⟨a.1,co x (mem_filter.mpr a)⟩⟩
  obtain ⟨E,pe,c,_,_,n⟩ := fixed_union gc cov (W := P) (by omega)
    (card_pos.mp (by rw [eq,u]; decide)) (by rw [eq,u,size]; decide)
  have := card_le_card pe
  rw [eq,u] at n
  rcases (show E.card = 3 ∨ E.card = 4 by omega) with e | e <;> rw [e] at n <;> revert n <;> decide

theorem no_three_blocks (gc : IsGC 7 X) (cap : Capped X 7) (cov : ∀ x ∈ X, IsCover X x (S x))
    (seven : l.card = 7) (u : (users X S l).card = 9)
    (mx : ∀ i, MaxUnion X (W i)) (size : ∀ i, (W i).card = 6)
    (lw : ∀ i, l ∈ W i)
    (dis : ∀ i j, i ≠ j → Disjoint (X \ (W i).biUnion id) (X \ (W j).biUnion id)) :
    False := by
  let U := users X S l
  let Y := fun i => X \ (W i).biUnion id
  have use (i) := (mx i).off_users gc cov (by rw [size]; decide)
  have yc (i) : (Y i).card = 3 := by
    have c := (use i).1
    rw [size] at c
    exact c
  have part : univ.biUnion Y = U := by
    have sub : univ.biUnion Y ⊆ U := by
      refine biUnion_subset.mpr ?_
      intro i _ x hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,(use i).2 x hx (lw i)⟩
    refine eq_of_subset_of_card_le sub ?_
    have pairs : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint Y :=
      fun i _ j _ n => dis i j n
    rw [card_biUnion pairs,sum_congr rfl (fun i _ => yc i),sum_const,smul_eq_mul]
    unfold U
    rw [u]
    decide
  let P := (W 0 ∩ W 1) ∩ W 2
  have common (i) : P ⊆ W i := by
    fin_cases i
    · exact inter_subset_left.trans inter_subset_left
    · exact inter_subset_left.trans inter_subset_right
    · exact inter_subset_right
  have lp' : l ∈ P := mem_inter.mpr ⟨mem_inter.mpr ⟨lw 0,lw 1⟩,lw 2⟩
  have sm : P.card ≤ 2 := by
    by_contra! many
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show 2 ≤ (P.erase l).card by
      rw [card_erase_of_mem lp']; omega)
    have no : l ∉ A := fun a => notMem_erase _ _ (sub a)
    apply no_three_common gc cov u (P := insert l A) (mem_insert_self _ _)
      (by rw [card_insert_of_notMem no,sz])
    intro x hx
    change x ∈ U at hx
    rw [← part] at hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact (insert_subset_iff.mpr ⟨lp',sub.trans (erase_subset _ _)⟩).trans
      ((common i).trans ((use i).2 x xi))
  let T := fun i => W i \ P
  let R := X \ (P.biUnion id ∪ U)
  have ts (i) : T i ⊆ W i := sdiff_subset
  have none (m) (h0 : m ∈ T 0) (h1 : m ∈ T 1) (h2 : m ∈ T 2) : False :=
    (mem_sdiff.mp h0).2 (mem_inter.mpr ⟨mem_inter.mpr
      ⟨(mem_sdiff.mp h0).1,(mem_sdiff.mp h1).1⟩,(mem_sdiff.mp h2).1⟩)
  have hits (i j) (ne : i ≠ j) : Y i ⊆ (T j).biUnion id := by
    intro x hx
    obtain ⟨xx,miss⟩ := mem_sdiff.mp hx
    have v : x ∈ (W j).biUnion id := by
      by_contra n
      exact disjoint_left.mp (dis i j ne) hx (mem_sdiff.mpr ⟨xx,n⟩)
    obtain ⟨m,hm,xm⟩ := mem_biUnion.mp v
    exact mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨hm,fun mp =>
      miss (mem_biUnion.mpr ⟨m,common i mp,xm⟩)⟩,xm⟩
  have cover (i) : R ⊆ (T i).biUnion id := by
    intro x hx
    obtain ⟨xx,no⟩ := mem_sdiff.mp hx
    have v : x ∈ (W i).biUnion id := by
      by_contra n
      apply no
      apply mem_union_right
      rw [← part]
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨xx,n⟩⟩
    obtain ⟨m,hm,xm⟩ := mem_biUnion.mp v
    exact mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨hm,fun mp =>
      no (mem_union_left _ (mem_biUnion.mpr ⟨m,mp,xm⟩))⟩,xm⟩
  have lin (i) (m) (hm : m ∈ T i) := (mx i).1 m (ts i hm)
  obtain ⟨v,hv⟩ := eqs_exist X
  let Q := fun i => lp v (T i)
  have sz (i) : (Q i).totalDegree = 6 - P.card := by
    unfold Q
    rw [partner_product (fun m hm => (hv m (lin i m hm)).1)]
    unfold T
    rw [card_sdiff_of_subset (common i),size]
  have van (i) (x) (hx : x ∈ R) : valAt x (Q i) = 0 :=
    (hv.zero (lin i) (mem_sdiff.mp hx).1).mpr (cover i hx)
  have f : free Q := free_factors gc mx size ts hits hv
  have dv : ∀ A B, relation Q A → relation Q B → Q 0 ∣ det A B :=
    fun _ _ ha hb => divide hv lin none ha hb
  have pc := card_pos.mpr (show P.Nonempty from ⟨l,lp'⟩)
  rcases (show P.card = 1 ∨ P.card = 2 by omega) with e | e
  · have eq : ({l} : D) = P := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr lp') (by rw [e,card_singleton])
    have dim : finrank ℝ (I R 7) = 16 := by
      unfold R U
      rw [← eq,singleton_biUnion,id_eq,(user_ranks_general gc cov ((mx 0).1 l (lw 0))).2,seven,u]
    rw [e] at sz
    exact rank gc (Or.inr rfl) sz van dim.le f dv
  · have top := card_biUnion_le_card_mul P id 7 (fun m hm =>
      show m.card ≤ 7 by
        obtain ⟨a,p,e⟩ := (mx 0).1 m (common 0 hm)
        rw [e]; exact cap a p)
    have lim := (card_union_le (P.biUnion id) U).trans (Nat.add_le_add top u.le)
    obtain ⟨B,br,bc⟩ := exists_subset_card_eq (show 13 ≤ R.card by
      unfold R
      rw [card_sdiff,gc.1]
      have lt := (card_le_card (inter_subset_left (s₁ := P.biUnion id ∪ U) (s₂ := X))).trans lim
      omega)
    have dim := thirteen cap (br.trans sdiff_subset) bc
    rw [e] at sz
    exact rank gc (Or.inl rfl) sz (R := B) (fun i x hx => van i x (br hx)) dim.le f dv
end
end OMA.S_g_gasca_maeztu_7.TripleTest
end


/- === inlined module: W24EBound === -/

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l : F} {S : Point → D} {W V : D}

theorem distinct_off (h : Data X R S) (hw : Witness X R S l W)
    (hv : Witness X R S l V) (ne : W ≠ V) :
    Disjoint (X \ W.biUnion id) (X \ V.biUnion id) := by
  apply disjoint_left.mpr
  intro x hx hy
  have w := hw.2.1
  have v := hv.2.1
  have ws := ((hw.maximal h).off_users h.gc h.cov (by omega)).2 x hx
  have vs := ((hv.maximal h).off_users h.gc h.cov (by omega)).2 x hy
  have s := card_le_card (union_subset ws vs)
  have a := (h.cov x (mem_sdiff.mp hx).1).1
  have := card_union_add_card_inter W V
  obtain ⟨T,t,tc⟩ := exists_subset_card_eq (show 4 ≤ (W ∩ V).card by omega)
  exact ne (four_common_equal h hw hv (t.trans inter_subset_left) (t.trans inter_subset_right) tc)

noncomputable def marked (X R : F) (S : Point → D) (l : F) : F :=
  (users X S l).filter fun x => x ∈ R ∧
    ∃ W ⊆ S x, l ∈ W ∧ W.card = 6 ∧ (W.biUnion id).card = 33

theorem marked_bound (h : Data X R S) (hl : IsLine X l) (ls : l.card = 7)
    :
    ((users X S l).card ≤ 9 ∧ (marked X R S l).card ≤ 6) ∨
    ((users X S l).card = 11 ∧ (marked X R S l).card ≤ 3) := by
  let K := marked X R S l
  let Y (W : D) := X \ W.biUnion id
  have top := h.lim l hl
  rw [if_pos ls] at top
  have ne := no_ten h hl ls
  have get (T : F) (small : T.card < K.card) :
      ∃ W, Witness X R S l W ∧ ∃ x ∈ Y W, x ∉ T := by
    have bad : ¬ K ⊆ T := fun a => (not_le_of_gt small) (card_le_card a)
    obtain ⟨x,hx,nx⟩ := not_subset.mp bad
    obtain ⟨xu,xr,W,ws,lw,w,c⟩ := mem_filter.mp hx
    have xa := (mem_filter.mp xu).1
    refine ⟨W,⟨lw,w,c,x,xr,ws⟩,x,mem_sdiff.mpr ⟨xa,?_⟩,nx⟩
    intro hit
    have a := biUnion_subset_biUnion_of_subset_left id ws hit
    rw [(h.cov x xa).2.2] at a
    exact notMem_erase _ _ a
  have three {W} (hw : Witness X R S l W) : (Y W).card = 3 := by
    have wc := hw.2.1
    have a := ((hw.maximal h).off_users h.gc h.cov (by omega)).1
    rw [wc] at a
    exact a
  by_cases hot : (users X S l).card = 11
  · refine Or.inr ⟨hot,?_⟩
    change K.card ≤ 3
    by_contra! many
    obtain ⟨W,hw,_⟩ := get ∅ (by rw [card_empty]; omega)
    obtain ⟨V,hv,x,xv,xw⟩ := get (Y W) (by rw [three hw]; omega)
    exact xw ((eleven_unique h ls hot hw hv).symm ▸ xv)
  have nine : (users X S l).card ≤ 9 := by omega
  refine Or.inl ⟨nine,?_⟩
  change K.card ≤ 6
  by_contra! many
  obtain ⟨W,hw,_⟩ := get ∅ (by rw [card_empty]; omega)
  obtain ⟨V,hv,x,xv,xw⟩ := get (Y W) (by rw [three hw]; omega)
  obtain ⟨T,ht,y,yt,out⟩ := get (Y W ∪ Y V)
    ((card_union_le _ _).trans_lt (by rw [three hw,three hv]; omega))
  have wv : W ≠ V := fun e => xw (e.symm ▸ xv)
  have wt : W ≠ T := fun e => out (mem_union_left _ (e.symm ▸ yt))
  have vt : V ≠ T := fun e => out (mem_union_right _ (e.symm ▸ yt))
  let A := ![W,V,T]
  have wit (i : Fin 3) : Witness X R S l (A i) := by
    fin_cases i
    · exact hw
    · exact hv
    · exact ht
  have inj : Function.Injective A := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A,wv,wt,vt,wv.symm,wt.symm,vt.symm]
  have bound : 9 ≤ (users X S l).card := by
    have dis : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (fun i => Y (A i)) :=
      fun i _ j _ ij => distinct_off h (wit i) (wit j) (inj.ne ij)
    have su : univ.biUnion (fun i => Y (A i)) ⊆ users X S l := by
      refine biUnion_subset.mpr ?_
      intro i _ p hp
      have c := (wit i).2.1
      have use := (((wit i).maximal h).off_users h.gc h.cov (by omega)).2 p hp
      exact mem_filter.mpr ⟨(mem_sdiff.mp hp).1,use (wit i).1⟩
    have low := card_le_card su
    rw [card_biUnion dis,sum_congr rfl (fun i _ => three (wit i)),sum_const,smul_eq_mul] at low
    exact low
  exact TripleTest.no_three_blocks h.gc (fun u p => h.cap _ ⟨u,p,rfl⟩)
    h.cov ls (le_antisymm nine bound) (W := A) (fun i => (wit i).maximal h)
    (fun i => (wit i).2.1) (fun i => (wit i).1)
    (fun i j ij => distinct_off h (wit i) (wit j) (inj.ne ij))

theorem result (gc : IsGC 7 X) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (flat : ∀ a b c, IsLine X a → IsLine X b → IsLine X c →
      a.card = 7 → b.card = 7 → c.card = 7 → Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (four : ∀ F : D, (∀ l ∈ F, IsLine X l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25)
    (cov : ∀ x ∈ X, IsCover X x (S x))
    {G : Finset D} (few : G.card = 2)
    (exactG : ∀ T, T ∈ G ↔ (∀ l ∈ T, IsLine X l) ∧ T.card = 5 ∧ (T.biUnion id).card = 30)
    (wg : W ∈ G) (vg : V ∈ G) (ne : W ≠ V)
    (dis : Disjoint (X \ W.biUnion id) (X \ V.biUnion id))
    (big : (W.biUnion id ∩ V.biUnion id).card = 24) :
    ∃ l, IsLine X l ∧ l.card = 7 ∧
      (((users X S l).card = 9 ∧ (marked X (W.biUnion id ∩ V.biUnion id) S l).card ≤ 6) ∨
       ((users X S l).card = 11 ∧ (marked X (W.biUnion id ∩ V.biUnion id) S l).card ≤ 3)) := by
  obtain ⟨l,line,lc,us⟩ := DualGrid.many_grid gc cap cov few exactG wg vg ne dis big
  let Z := W.biUnion id ∩ V.biUnion id
  have eg : ({W,V} : Finset D) = G :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,wg,vg]) (by simp [few,ne])
  have shared (T : D) (lines : ∀ l ∈ T, IsLine X l) (size : T.card = 5)
      (full : (T.biUnion id).card = 30) : Z ⊆ T.biUnion id := by
    have tg := (exactG T).mpr ⟨lines,size,full⟩
    rw [← eg,mem_insert,mem_singleton] at tg
    rcases tg with rfl | rfl
    · exact inter_subset_left
    · exact inter_subset_right
  have three (T : D) (lines : ∀ m ∈ T, IsLine X m) (n : T.card = 3) :
      (T.biUnion id).card ≤ 20 := by
    obtain ⟨a,b,c,_,_,_,e⟩ := card_eq_three.mp n
    rw [e] at lines ⊢
    simp only [forall_mem_insert] at lines
    obtain ⟨la,lb,last⟩ := lines
    have lc := last c (mem_singleton_self _)
    rw [biUnion_insert,biUnion_insert,singleton_biUnion,id_eq,id_eq,id_eq]
    by_contra! large
    have A := cap a la
    have B := cap b lb
    have C := cap c lc
    have r := card_union_add_card_inter a (b ∪ c)
    have s := card_union_add_card_inter b c
    have d : Disjoint a (b ∪ c) := disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (by omega))
    exact flat a b c la lb lc (by omega) (by omega) (by omega)
      (d.mono_right subset_union_left) (d.mono_right subset_union_right)
      (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have sub : Z ⊆ X := inter_subset_left.trans
    (biUnion_subset.mpr fun t ht => (((exactG W).mp wg).1 t ht).sub)
  have h : Data X Z S := ⟨gc,cap,three,four,sub,cov,shared⟩
  refine ⟨l,line,lc,?_⟩
  rcases marked_bound h line lc with a | a
  · exact Or.inl ⟨le_antisymm a.1 us,a.2⟩
  exact Or.inr a


noncomputable def allowance (X R : F) (S : Point → D) (l : F) :=
  if (users X S l).card = 11 then fee (X \ R) S l
  else if (users X S l).card = 9 ∧ (users (X \ R) S l).card = 0 then 2532 else 0

theorem new_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 7) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 27720 + allowance X R S l := by
  have both := seven_paid_split (l := l) h
  by_cases hot : (users X S l).card = 11
  · rw [allowance,if_pos hot,fee,← add_assoc]
    exact seven_cost h hl ls
  rw [allowance,if_neg hot]
  obtain ⟨small,limit⟩ := (marked_bound h hl ls).resolve_right (fun t => hot t.1)
  have few : ((paid R S l).filter fun x => Special (S x)).card ≤ 6 := by
    refine (card_le_card ?_).trans limit
    intro x hx
    obtain ⟨xp,sp⟩ := mem_filter.mp hx
    have hw := paid_witness (X := X) xp sp
    exact mem_filter.mpr ⟨paid_X h xp,(mem_filter.mp xp).1,active S x,active_sub,hw.1,hw.2.1,hw.2.2.1⟩
  have point (x) (_hx : x ∈ paid R S l) :
      charge X S x l ≤ 2898 + 695 * (if Special (S x) then 1 else 0) := by
    simp only [charge,ecost,ls]
    split_ifs <;> omega
  have b := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at b
  split_ifs <;> omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end


/- === inlined module: W25EDual === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l : F} {C D₁ D₂ : D} {S : Point → D}

variable {R : F} {G : Finset D}

theorem sharp_cost (h : Data X R S) (hl : IsLine X l) :
    (∑ x ∈ paid R S l, charge X S x l) ≤ 990 * weight l +
      (if l.card = 7 then allowance X R S l else 0) := by
  by_cases e : l.card = 7
  · simpa [weight,hit,e] using new_cost h hl e
  simpa [e] using external_cost h hl

theorem sharp_units {R : F} (h : Data X R S) {C T : D} (car : ∀ l ∈ C, IsLine X l)
    (side : Sides X R S C T) :
    18450 * R.card + (∑ x ∈ R, extra X S x) + 990 * (∑ l ∈ C, weight l) + 660 * (∑ l ∈ T, (users (X \ R) S l).card) ≤
      616770 + (∑ l ∈ C, ∑ x ∈ paid R S l, charge X S x l) +
        ∑ l ∈ (XM.traces X).filter (Outside C), allowance X R S l := by
  have cap : XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget : (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have cs : C ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (car l hl)
  have ts : T ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (side l hl).1
  have cost (l) (hl : l ∈ XM.traces X) :
      (∑ x ∈ paid R S l, charge X S x l) + (if l ∈ C then 990 * weight l else 0) +
          (if l ∈ T then 660 * (users (X \ R) S l).card else 0) ≤
        990 * weight l + (if l ∈ C then ∑ x ∈ paid R S l, charge X S x l else 0) +
          (if Outside C l then allowance X R S l else 0) := by
    by_cases lt : l ∈ T
    · obtain ⟨line,ext,sz,us⟩ := side l lt
      rw [if_pos lt,if_neg ext,if_neg ext]
      have := side_units h line sz us
      omega
    rw [if_neg lt,add_zero]
    by_cases lc : l ∈ C
    · rw [if_pos lc,if_pos lc]
      omega
    simpa [lc,Outside] using sharp_cost h (XM.trace_mem.mp hl)
  have bd := sum_le_sum cost
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr cs, inter_eq_right.mpr ts,
    ← mul_sum] at bd
  have arith (a b d e f i j k : ℕ)
      (q : a ≤ 623) (r : 18450 * b + d ≤ e)
      (s : e + 990 * f + 660 * i ≤ 990 * a + j + k) :
      18450 * b + d + 990 * f + 660 * i ≤ 616770 + j + k := by omega
  exact arith _ _ _ _ _ _ _ _ budget (charging h) bd



noncomputable def credit (X R : F) (S : Point → D) (l : F) :=
  if l.card = 7 ∧ (users (X \ R) S l).card = 6 then 1266 else 0

def Cold (X : F) (S : Point → D) : Prop :=
  ∀ l, IsLine X l → l.card = 7 → (users X S l).card ≠ 11

theorem sharp_fees (h : Data X R S) (bg : Blocks X G) (many : G.card = 2)
    (eq : C = G.biUnion id) (cold : Cold X S) :
    (∑ l ∈ (XM.traces X).filter (Outside C), allowance X R S l) +
      (∑ l ∈ C, credit X R S l) ≤ 7596 := by
  let T := (XM.traces X).filter (Outside C)
  let U := C.filter fun l => l.card = 7
  have dis : Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_filter.mp ht).2.1 (mem_filter.mp hu).1
  have gd (l) (hl : l ∈ T ∪ U) : IsLine X l ∧ l.card = 7 := by
    rcases mem_union.mp hl with t | u
    · exact ⟨XM.trace_mem.mp (mem_filter.mp t).1,(mem_filter.mp t).2.2⟩
    obtain ⟨lc,ls⟩ := mem_filter.mp u
    rw [eq] at lc
    obtain ⟨A,ha,al⟩ := mem_biUnion.mp lc
    exact ⟨(bg.car _ ha).lines _ al,ls⟩
  have bd := block_budget h bg _ gd
  rw [sum_union dis] at bd
  have ext (l) (hl : l ∈ T) : allowance X R S l ≤ 1266 * emptyBlocks X G S l := by
    obtain ⟨line,seven⟩ := gd l (mem_union_left _ hl)
    have c := count_blocks h bg l
    rw [many] at c
    rw [allowance,if_neg (cold l line seven)]
    split_ifs <;> omega
  have car (l) (hl : l ∈ U) : credit X R S l ≤ 1266 * emptyBlocks X G S l := by
    have c := count_blocks h bg l
    rw [many,← eq,if_pos (mem_filter.mp hl).1] at c
    rw [credit]
    split_ifs <;> omega
  have eqc : (∑ l ∈ C, credit X R S l) = ∑ l ∈ U, credit X R S l := by
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro l _
    unfold credit
    by_cases a : l.card = 7 <;> simp [a]
  rw [eqc]
  have both := Nat.add_le_add (sum_le_sum ext) (sum_le_sum car)
  rw [← mul_sum,← mul_sum] at both
  rw [many] at bd
  exact both.trans (by omega)

noncomputable def ticket (X R : F) (S : Point → D) (l : F) :=
  990 * weight l + credit X R S l -
    ((∑ x ∈ paid R S l, charge X S x l) +
      660 * (if l.card = 7 then surplus (X \ R) S l else 0))

theorem Carrier.ticket_exact (h : Data X R S) (c : Carrier X C) (hl : l ∈ C)
    (cold : Cold X S) :
    ticket X R S l + ((∑ x ∈ paid R S l, charge X S x l) +
       660 * (if l.card = 7 then surplus (X \ R) S l else 0)) =
       990 * weight l + credit X R S l := by
  apply Nat.sub_add_cancel
  have p := c.toll_base h hl
  by_cases sz : l.card = 7
  · have u := cold _ (c.lines _ hl) sz
    simp only [Peak,sz,u,if_true] at p ⊢
    split_ifs at p <;> omega
  rw [if_neg sz] at p ⊢
  split_ifs at p <;> omega

theorem two_tickets (h : Data X Z S) (cold : Cold X S) (z : Z.card = 24) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) :
    (∑ l ∈ D₁, ticket X Z S l) + (∑ l ∈ D₂, ticket X Z S l) + (∑ x ∈ Z, extra X S x) ≤ 169686 := by
  let G : Finset D := {D₁,D₂}
  have ne : D₁ ≠ D₂ := by
    intro a
    subst D₂
    rw [disjoint_self] at apart
    have := d.out_count h
    rw [apart] at this
    contradiction
  have n : G.card = 2 := by simp [G,ne]
  have bg : Blocks X G := by
    constructor
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d,e]
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d.residual h,e.residual h]
    · intro A ha B hb ab
      simp only [G,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact apart | exact apart.symm
  have eq : D₁ ∪ D₂ = G.biUnion id := by simp [G]
  obtain ⟨T,ts,lo⟩ := strict_sides h bg.car bg.apart
  rw [← eq] at ts
  rw [← eq,n] at lo
  have f := sharp_fees h bg n eq cold
  have lines (l) (hl : l ∈ D₁ ∪ D₂) : IsLine X l := (mem_union.mp hl).elim (d.lines _) (e.lines _)
  have c := sharp_units h lines ts
  rw [z] at c
  have per (l) (hl : l ∈ D₁ ∪ D₂) :
      ticket X Z S l + ((∑ y ∈ paid Z S l, charge X S y l) +
        660 * (if l.card = 7 then surplus (X \ Z) S l else 0)) =
        990 * weight l + credit X Z S l :=
    (mem_union.mp hl).elim (fun a => d.ticket_exact h a cold) (fun a => e.ticket_exact h a cold)
  have t := sum_congr rfl per
  simp only [sum_add_distrib,← mul_sum] at t
  rw [← sum_union sep]
  have ar (a b c d e f g k : ℕ)
      (p : 18450 * 24 + a + 990 * b + 660 * c ≤ 616770 + d + e)
      (q : e + f ≤ 7596)
      (r : 9 * 2 ≤ g + c)
      (s : k + (d + 660 * g) = 990 * b + f) : k + a ≤ 169686 := by omega
  exact ar _ _ _ _ _ _ _ _ c f lo t

end OMA.S_g_gasca_maeztu_7.ClusterCharge
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l : F} {C D₁ D₂ : D} {S : Point → D}

noncomputable def marks (Z : F) (S : Point → D) (l : F) :=
  if l.card = 7 then ((paid Z S l).filter fun x => Special (S x)).card else 0

theorem Carrier.marked_ticket (h : Data X Z S) (c : Carrier X C)
    (cold : Cold X S) (hl : l ∈ C) :
    (if l.card = 5 then 12870 else if l.card = 6 then
      (if (users Z S l).card = 0 ∨ 2 ≤ (C.filter fun m => m.card = 5).card then 19800 else 17055)
      else 20292) ≤ ticket X Z S l + 695 * marks Z S l := by
  have t := c.ticket_exact h hl cold
  have hi := h.cap _ (c.lines _ hl)
  have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
  by_cases sz : l.card = 7
  · have z := cold _ (c.lines _ hl) sz
    have splitL := c.paid_split h hl
    have n := no_ten h (c.lines _ hl) sz
    have lim := h.lim l (c.lines _ hl)
    rw [if_pos sz] at lim
    have point (x) (_hx : x ∈ paid Z S l) :
        charge X S x l ≤ 2898 + 695 * (if Special (S x) then 1 else 0) := by
      simp only [charge,ecost,sz]
      split_ifs <;> omega
    have b := sum_le_sum point
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at b
    rw [credit, surplus,c.outside h hl] at t
    simp only [marks,sz,if_true,show (7:ℕ) ≠ 5 by decide,show (7:ℕ) ≠ 6 by decide,if_false]
    split_ifs at t <;> simp [weight,hit,sz] at t <;> omega
  have b := c.toll_base h hl
  rw [if_neg sz] at t b
  split_ifs at b ⊢ <;> omega

theorem Carrier.overlap (c : Carrier X C) {a b : F}
    (ha : a ∈ C) (hb : b ∈ C) (ne : a ≠ b) (meet : ¬ Disjoint a b) :
    31 ≤ ∑ l ∈ C, l.card := by
  have mem : b ∈ C.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
  have sub : b ⊆ (C.erase a).biUnion id := subset_biUnion_of_mem id mem
  have pos : 0 < (a ∩ (C.erase a).biUnion id).card := by
    by_contra! z
    exact meet ((disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero z))).mono_right sub)
  have v := card_union_add_card_inter a ((C.erase a).biUnion id)
  have u : a ∪ (C.erase a).biUnion id = C.biUnion id := by
    rw [← show id a = a from rfl,← biUnion_insert,id_eq,insert_erase ha]
  rw [u,c.thirty] at v
  have bd : ((C.erase a).biUnion id).card ≤ ∑ l ∈ C.erase a, l.card := card_biUnion_le
  rw [← add_sum_erase C (fun l => l.card) ha]
  omega

theorem Carrier.ticket_total (h : Data X Z S) (c : Carrier X C)
    (cold : Cold X S) :
    84327 + (if 31 ≤ ∑ l ∈ C, l.card then 2289 else 0) ≤
      (∑ l ∈ C, ticket X Z S l) + 695 * (∑ l ∈ C, marks Z S l) := by
  have small (l) (hl : l ∈ C) : l.card = 5 ∨ l.card = 6 ∨ l.card = 7 := by
    have hi := h.cap _ (c.lines _ hl)
    have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
    omega
  have count (l) (hl : l ∈ C) :
      l.card + (if l.card = 5 then 1 else 0) = 6 + (if l.card = 7 then 1 else 0) := by
    rcases small _ hl with a|a|a <;> simp [a]
  have mx (l) (hl : l ∈ C) : l.card + 2 * (if l.card = 5 then 1 else 0) ≤ 7 := by
    rcases small _ hl with a|a|a <;> simp [a]
  let k := if 2 ≤ (C.filter fun l => l.card = 5).card then 2745 else 0
  have unit (l) (hl : l ∈ C) :
      17055 + k + 3237 * (if l.card = 7 then 1 else 0) ≤
      ticket X Z S l + 695 * marks Z S l +
      (4185 + k) * (if l.card = 5 then 1 else 0) +
      k * (if l.card = 7 then 1 else 0) := by
    have v := c.marked_ticket h cold hl
    have r := small _ hl
    unfold k
    split_ifs at v ⊢ <;> simp only [mul_one,mul_zero] <;> omega
  have eq := sum_congr rfl count
  have le := sum_le_sum mx
  have s := sum_le_sum unit
  have lo : 30 ≤ ∑ l ∈ C, l.card := by
    rw [← c.thirty]
    exact card_biUnion_le
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,c.five,← card_filter] at eq le s
  unfold k at s
  split_ifs at s ⊢ <;> omega


theorem sharp_marks (h : Data X Z S) (cold : Cold X S) (z : Z.card = 24)
    (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (repeated : 31 ≤ ∑ l ∈ D₁, l.card) :
    1257 + (∑ x ∈ Z, extra X S x) ≤ 695 * (∑ l ∈ D₁ ∪ D₂, marks Z S l) := by
  have b := two_tickets h cold z d e sep apart
  have r := d.ticket_total h cold
  have s := e.ticket_total h cold
  rw [if_pos repeated] at r
  rw [sum_union sep]
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W25ERate === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate
open Finset
open scoped Classical
variable {X R Z l : F} {W C D₁ D₂ : D} {S : Point → D} {x : Point}
noncomputable def ecost (X : F) (S : Point → D) (W : D) (l : F) : ℕ :=
  if l.card = 4 then 42 else if Hot X S l then (if l.card = 6 then 52 else 66)
  else if l.card = 7 ∨ (2 ≤ fours W ∧ l.card = 6) then 66 else 60

noncomputable def charge (X : F) (S : Point → D) (x : Point) (l : F) : ℕ :=
  if Special (S x) then ecost X S (active S x) l else
    if l.card = 3 then 36 else
    if 2 ≤ ((S x).filter fun t => t.card = 3).card then 54 else 51

theorem row_regular (h : Data X R S) (hx : x ∈ R) (reg : ¬ Special (S x)) :
    342 ≤ ∑ l ∈ active S x, charge X S x l := by
  obtain ⟨sz,ls,co⟩ := h.cov x (sub h hx)
  have few : ((S x).filter fun l => l.card = 3).card ≤ 2 := by
    by_contra! many
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
    have st := ts.trans (filter_subset _ (S x))
    have a := remBound st (k := 3) (fun l hl => le_of_eq (mem_filter.mp (ts hl)).2)
    have b := h.four (S x \ T) (fun l hl => ls l (mem_sdiff.mp hl).1)
      (by rw [card_sdiff_of_subset st,sz,tc])
    rw [co,card_erase_of_mem (sub h hx),h.gc.1] at a
    omega
  rw [active,dif_neg reg]
  let v := if 2 ≤ ((S x).filter fun t => t.card = 3).card then 54 else 51
  have cg (l) (_hl : l ∈ S x) :
      v ≤ charge X S x l + (v - 36) * (if l.card = 3 then 1 else 0) := by
    simp only [charge,reg,if_false,v]
    split_ifs <;> omega
  have s := sum_le_sum cg
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const,smul_eq_mul,sz] at s
  unfold v at s
  split at s <;> omega

theorem charge_ord (reg : ¬ Special (S x)) : charge X S x l ≤ 54 := by
  simp only [charge,reg,if_false]
  split_ifs <;> omega

theorem six_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 6) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 360 := by
  let U := paid R S l
  have inc : U ⊆ users X S l := paid_X h
  have sz := card_le_card inc
  have lim := h.lim l hl
  simp only [ls,show (6:ℕ) ≠ 7 by decide, if_false,if_true] at lim
  change (∑ y ∈ U, charge X S y l) ≤ _
  by_cases high : (users X S l).card = 7
  · have hot : Hot X S l := Or.inl ⟨ls,high⟩
    by_cases seen : ∃ W, Witness X R S l W
    · obtain ⟨W,hw⟩ := seen
      have exceptional := special_limit h hw (fun V hv => by rw [six_unique h ls high hw hv])
      have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
        (by decide : 51 ≤ 52) (by
          intro y hy reg
          have reg' := regular_aux h (mem_filter.mp hy).1 reg
          have few := six_no_double h hw ls high (inc hy) reg'
          simp [charge,reg,ls,show ¬2 ≤ ((S y).filter fun t => t.card = 3).card by omega])
        (by intro y _ sp; simp [charge,sp,ecost,hot,ls])
      change (U.filter fun y => Special (S y)).card ≤ _ at exceptional
      omega
    have reg (y) (hy : y ∈ U) : ¬ Special (S y) := fun sp => seen ⟨_,paid_witness hy sp⟩
    have few := Saturated.double_unique h.gc (fun u p => h.cap _ ⟨u,p,rfl⟩) h.cov hl ls high
    let P := fun y => 2 ≤ ((S y).filter fun m => m.card = 3).card
    have low : (U.filter P).card ≤ 1 := by
      refine (card_le_card ?_).trans few
      intro y hy
      obtain ⟨mem,two⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨inc mem,regular_aux h (mem_filter.mp mem).1 (reg y mem),two⟩
    have c := total_cost (U := U) (P := P) (f := fun y => charge X S y l)
      (by decide : 51 ≤ 54) (by
        intro y hy nd
        unfold P at nd
        simp [charge,reg y hy,ls,nd]) (fun y hy _ => charge_ord (reg y hy))
    omega
  by_cases rare : ∃ W, Witness X R S l W ∧ 2 ≤ fours W
  · obtain ⟨W,hw,n⟩ := rare
    have ex := special_limit h hw (fun V hv => by rw [six_unshared h hw hv ls n])
    change (U.filter fun y => Special (S y)).card ≤ _ at ex
    have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
      (by decide : 54 ≤ 66) (fun y _ reg => charge_ord reg)
      (by
        intro y _ sp
        simp only [charge,sp,if_true,ecost]
        split_ifs <;> omega)
    omega
  have a (y) (hy : y ∈ U) : charge X S y l ≤ 60 := by
    by_cases sp : Special (S y)
    · have no : ¬ 2 ≤ fours (active S y) := fun t => rare ⟨_,paid_witness hy sp,t⟩
      simp [charge, sp, ecost, no, ls, Hot, high]
    exact (charge_ord sp).trans (by decide)
  have c := sum_le_sum a
  rw [sum_const,smul_eq_mul] at c
  omega

theorem five_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 5) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 234 := by
  let U := paid R S l
  have subU : U ⊆ users X S l := paid_X h
  rcases U.eq_empty_or_nonempty with e|⟨y,hy⟩
  · change (∑ y ∈ U, _) ≤ _
    simp [e]
  have small := h.lim5 hl ls (paid_sub hy)
  have size := (card_le_card subU).trans small
  have bd : (U.filter fun y => Special (S y)).card ≤ 3 := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U.filter fun y => Special (S y)).card by omega)
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have hw : Witness X R S l (active S x) := paid_witness a b
    exact (not_le.mpr big) (special_limit h hw (fun _ hv => five_shared h hw hv small))
  have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
    (by decide : 54 ≤ 60) (fun y _ reg => charge_ord reg)
    (by intro y _ sp; simp [charge,sp,ecost,Hot,ls])
  change (∑ y ∈ U, charge X S y l) ≤ _
  omega

theorem four_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 4) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 126 := by
  let U := paid R S l
  have subU : U ⊆ users X S l := paid_X h
  have small := h.lim l hl
  simp [ls] at small
  have size := (card_le_card subU).trans small
  change (∑ y ∈ U, charge X S y l) ≤ _
  by_cases few : U.card ≤ 2
  · have a (y) (_hy : y ∈ U) : charge X S y l ≤ 54 := by
      by_cases sp : Special (S y)
      · simp [charge,sp,ecost,ls]
      exact charge_ord sp
    have c := sum_le_sum a
    rw [sum_const,smul_eq_mul] at c
    omega
  have a (y) (hy : y ∈ U) : charge X S y l ≤ 42 := by
    have sp : Special (S y) := by
      by_contra reg
      obtain ⟨a,b⟩ := mem_filter.mp (paid_sub hy)
      exact few ((card_le_card paid_sub).trans ((regular h a reg b).2 ls))
    simp [charge,sp,ecost,ls]
  have c := sum_le_sum a
  rw [sum_const,smul_eq_mul] at c
  omega

theorem short_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card ≤ 3) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 18 * weight l := by
  have ok (y) (hy : y ∈ paid R S l) : l.card = 3 ∧ charge X S y l = 36 := by
    obtain ⟨a,b⟩ := mem_filter.mp (paid_sub hy)
    have reg : ¬ Special (S y) := by
      intro sp
      have := (sixBound h a active_sub (active_info sp).1 (active_info sp).2).1 l (mem_filter.mp hy).2
      omega
    have eq := le_antisymm ls (regular h a reg b).1
    exact ⟨eq,by simp [charge,reg,eq]⟩
  rcases (paid R S l).eq_empty_or_nonempty with e | ⟨y,hy⟩
  · simp [e]
  have eq := (ok y hy).1
  have n := (card_le_card (paid_sub (S:=S) (R:=R) (l:=l))).trans (smallThree h hl eq)
  have c := sum_le_sum (s := paid R S l) (fun t ht => (ok t ht).2.le)
  rw [sum_const,smul_eq_mul] at c
  simp [weight,hit,eq]
  omega
theorem account (h : Data X R S) :
    (∑ l ∈ XM.traces X, ∑ x ∈ paid R S l, charge X S x l) =
      ∑ x ∈ R, ∑ l ∈ active S x, charge X S x l := by
  simp only [paid,users,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have ss : active S x ⊆ XM.traces X := fun l hl =>
    XM.trace_mem.mpr ((h.cov x (sub h hx)).2.1 l (active_sub hl))
  rw [← sum_filter,filter_mem_eq_inter, inter_eq_right.mpr ss]

theorem seven_cost (h : Data X R S) (hl : IsLine X l) (ls : l.card = 7) (cold : Cold X S) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 504 + (if (users (X \ R) S l).card = 0 then 54 else 0) := by
  have both := seven_paid_split (l := l) h
  have hot := cold l hl ls
  obtain ⟨small,limit⟩ := (marked_bound h hl ls).resolve_right (fun t => hot t.1)
  have few : ((paid R S l).filter fun x => Special (S x)).card ≤ 6 := by
    refine (card_le_card ?_).trans limit
    intro x hx
    obtain ⟨xp,sp⟩ := mem_filter.mp hx
    have hw := paid_witness (X := X) xp sp
    exact mem_filter.mpr ⟨paid_X h xp,(mem_filter.mp xp).1,active S x,active_sub,hw.1,hw.2.1,hw.2.2.1⟩
  have point (x) (_hx : x ∈ paid R S l) :
      charge X S x l ≤ 54 + 12 * (if Special (S x) then 1 else 0) := by
    simp only [charge,ecost,ls]
    split_ifs <;> omega
  have b := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at b
  split_ifs <;> omega
theorem side_units (cold : Cold X S) (h : Data X R S) (hl : IsLine X l)
    (sz : 3 ≤ l.card) (many : 3 ≤ (users (X \ R) S l).card) :
    (∑ x ∈ paid R S l, charge X S x l) + 12 * (users (X \ R) S l).card ≤ 18 * weight l := by
  have both := seven_paid_split (l := l) h
  have point (x) (_hx : x ∈ paid R S l) : charge X S x l ≤ 66 := by
    simp only [charge,ecost]
    split_ifs <;> omega
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul] at b
  have lim := h.lim l hl
  have cap := h.cap l hl
  by_cases ls : l.card = 7
  · have ne := no_ten h hl ls
    rw [if_pos ls] at lim
    have pr : weight l = 28 := by simp [weight,hit,ls]
    rw [pr]
    have := cold l hl ls
    omega
  generalize (∑ x ∈ paid R S l, charge X S x l) = z at b ⊢
  rcases (show l.card = 3 ∨ l.card = 4 ∨ l.card = 5 ∨ l.card = 6 by omega) with a|a|a|a <;>
    simp [weight,hit,a] at lim ⊢ <;> omega

theorem sharp_cost (cold : Cold X S) (h : Data X R S) (hl : IsLine X l) :
    (∑ x ∈ paid R S l, charge X S x l) ≤ 18 * weight l +
      (if l.card = 7 then (if (users (X \ R) S l).card = 0 then 54 else 0) else 0) := by
  have c := h.cap l hl
  by_cases small : l.card ≤ 3
  · exact (short_cost h hl small).trans (Nat.le_add_right _ _)
  rcases (show l.card = 4 ∨ l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with a|a|a|a
  · simpa [weight,hit,a] using four_cost h hl a
  · simpa [weight,hit,a] using five_cost h hl a
  · simpa [weight,hit,a] using six_cost h hl a
  simpa [weight,hit,a] using seven_cost h hl a cold

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate


/- === inlined module: W25ECross === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l : F} {C D₁ D₂ : D} {S : Point → D}

variable {W R H : D} {x : Point} {m : F}
theorem witness_congr (h : Data X Z S) {W V : D}
    (hw : Witness X Z S l W) (hv : Witness X Z S m V)
    (wx : x ∈ X \ W.biUnion id) (vx : x ∈ X \ V.biUnion id) : W = V := by
  have ws := (hw.maximal h).off_users h.gc h.cov (by rw [hw.2.1]; decide) |>.2 x wx
  have vs := (hv.maximal h).off_users h.gc h.cov (by rw [hv.2.1]; decide) |>.2 x vx
  have lim := card_le_card (union_subset ws vs)
  rw [(h.cov x (mem_sdiff.mp wx).1).1] at lim
  have count := card_union_add_card_inter W V
  rw [hw.2.1,hv.2.1] at count
  obtain ⟨T,inc,tc⟩ := exists_subset_card_eq (show 4 ≤ (W ∩ V).card by omega)
  obtain ⟨a,at'⟩ := card_pos.mp (show 0 < T.card by omega)
  have hw' : Witness X Z S a W := ⟨(mem_inter.mp (inc at')).1,hw.2⟩
  have hv' : Witness X Z S a V := ⟨(mem_inter.mp (inc at')).2,hv.2⟩
  exact four_common_equal h hw' hv' (inc.trans inter_subset_left)
    (inc.trans inter_subset_right) tc

theorem present_witness (h : Data X Z S) (xz : x ∈ Z) (sp : Special (S x)) :
    ∃ l, Witness X Z S l (active S x) ∧ x ∈ X \ (active S x).biUnion id := by
  obtain ⟨l,lx⟩ := card_pos.mp (show 0 < (active S x).card by rw [(active_info sp).1];decide)
  have p : x ∈ paid Z S l := mem_filter.mpr ⟨xz,lx⟩
  exact ⟨l,paid_witness p sp,off_paid h p⟩


theorem Carrier.wit_only (h : Data X Z S) (c : Carrier X R)
    (hw : Witness X Z S l W) : (W ∩ R).card ≤ 1 := by
  let A := W ∩ R
  let B := W \ R
  let C := R \ W
  have sub : R.biUnion id ⊆ (X \ W.biUnion id) ∪ A.biUnion id ∪
      B.biUnion (fun m => C.biUnion (fun n => m ∩ n)) := by
    intro y hy
    by_cases yx : y ∈ A.biUnion id
    · exact mem_union_left _ (mem_union_right _ yx)
    by_cases yw : y ∈ W.biUnion id
    · obtain ⟨m,hm,ym⟩ := mem_biUnion.mp yw
      obtain ⟨n,hn,yn⟩ := mem_biUnion.mp hy
      have mr : m ∉ R := fun a => yx (mem_biUnion.mpr ⟨m,mem_inter.mpr ⟨hm,a⟩,ym⟩)
      have nw : n ∉ W := fun a => yx (mem_biUnion.mpr ⟨n,mem_inter.mpr ⟨a,hn⟩,yn⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨hm,mr⟩,
        mem_biUnion.mpr ⟨n,mem_sdiff.mpr ⟨hn,nw⟩,mem_inter.mpr ⟨ym,yn⟩⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨c.sub hy,yw⟩))
  have cost (m) (hm : m ∈ B) :
      (C.biUnion (fun n => m ∩ n)).card ≤ C.card := by
    rw [← mul_one C.card]
    apply card_biUnion_le_card_mul
    intro n hn
    exact ((hw.maximal h).1 m (mem_sdiff.mp hm).1).overlap (c.lines _ (mem_sdiff.mp hn).1)
      (fun e => (mem_sdiff.mp hm).2 (e.symm ▸ (mem_sdiff.mp hn).1))
  have core : (A.biUnion id).card ≤ A.card * 7 := card_biUnion_le_card_mul _ _ 7
    (fun m hm => h.cap _ (c.lines _ (mem_inter.mp hm).2))
  have core3 : (A.biUnion id).card ≤ A.card * 7 := core
  have top : (A.biUnion id).card ≤ 20 := by
    by_cases sz : A.card = 3
    · exact h.three _ (fun m hm => c.lines _ (mem_inter.mp hm).2) sz
    obtain ⟨_,_,_,p,hp,wp⟩ := hw
    have le : A.card ≤ 3 := (card_le_card (inter_subset_inter wp (Subset.rfl : R ⊆ R))).trans (c.share h hp)
    omega
  have lim := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (card_biUnion_le_card_mul _ _ _ cost)))
  have bs : B.card = 6 - A.card := by unfold B A;rw [card_sdiff,inter_comm,hw.2.1]
  have cs : C.card = 5 - A.card := by unfold C A;rw [card_sdiff,c.five]
  rw [c.thirty,(witness_triple h hw).1,bs,cs] at lim
  obtain ⟨_,_,_,p,hp,wp⟩ := hw
  have le : A.card ≤ 3 := (card_le_card (inter_subset_inter wp (Subset.rfl : R ⊆ R))).trans (c.share h hp)
  change A.card ≤ 1
  by_contra! no
  rcases (show A.card = 2 ∨ A.card = 3 by omega) with t|t <;> rw [t] at lim core3 <;> omega


theorem special_disjoint (h : Data X Z S) (car : Carrier X R) (other : Carrier X C)
    (eq : Z = R.biUnion id ∩ C.biUnion id) (hl : l ∈ R) (ln : l.card = 7)
    (inc : H ⊆ R) (away : ∀ m ∈ H, m.card = 7 ∧ m ≠ l ∧ Disjoint m l) :
    (Z.filter fun x => Special (S x)).card + (∑ m ∈ H, marks Z S m) ≤
      (Z ∩ l).card * 3 + marks Z S l := by
  let P := Z.filter fun x => Special (S x)
  let B := fun y => P.filter fun x => y ∈ X \ (active S x).biUnion id
  have bound (y) (_hy : y ∈ Z ∩ l) : (B y).card ≤ 3 := by
    rcases (B y).eq_empty_or_nonempty with e|⟨t,ht⟩
    · rw [e,card_empty];decide
    obtain ⟨tp,ty⟩ := mem_filter.mp ht
    obtain ⟨tz,ts⟩ := mem_filter.mp tp
    obtain ⟨a,ha,_⟩ := present_witness h tz ts
    rw [← (witness_triple h ha).1]
    apply card_le_card
    intro x hx
    obtain ⟨xp,xy⟩ := mem_filter.mp hx
    obtain ⟨xz,xs⟩ := mem_filter.mp xp
    obtain ⟨b,hb,xx⟩ := present_witness h xz xs
    rw [witness_congr h ha hb ty xy]
    exact xx
  let F' := fun x => (Z ∩ l).filter fun y => y ∈ X \ (active S x).biUnion id
  have low (x) (hx : x ∈ P) :
      1 + (∑ m ∈ H, if m ∈ active S x then 1 else 0) ≤
        (F' x).card + (if l ∈ active S x then 1 else 0) := by
    obtain ⟨xz,sp⟩ := mem_filter.mp hx
    obtain ⟨b,hb,_⟩ := present_witness h xz sp
    by_cases lx : l ∈ active S x
    · have e (m) (hm : m ∈ H) : m ∉ active S x := by
        intro mx
        have w := car.wit_only h hb
        exact (not_lt_of_ge w) (one_lt_card.mpr ⟨m,mem_inter.mpr ⟨mx,inc hm⟩,l,
          mem_inter.mpr ⟨lx,hl⟩,(away m hm).2.1⟩)
      rw [sum_eq_zero fun m hm => if_neg (e m hm),if_pos lx]
      omega
    have p : l ⊆ F' x ∪ (active S x).biUnion (fun t => l ∩ t) := by
      intro y yl
      by_cases yo : y ∈ (active S x).biUnion id
      · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp yo
        exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yl,yt⟩⟩)
      have ay : y ∈ X \ (active S x).biUnion id := mem_sdiff.mpr ⟨(car.lines _ hl).sub yl,yo⟩
      have yz : y ∈ Z := by
        rw [eq]
        exact mem_inter.mpr ⟨witness_inside h car hb ay,witness_inside h other hb ay⟩
      exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨yz,yl⟩,ay⟩)
    have each (t) (ht : t ∈ active S x) : (l ∩ t).card + (if t ∈ H then 1 else 0) ≤ 1 := by
      by_cases mem : t ∈ H
      · rw [if_pos mem,disjoint_iff_inter_eq_empty.mp (away t mem).2.2.symm,card_empty]
      rw [if_neg mem,add_zero]
      exact (car.lines _ hl).overlap ((hb.maximal h).1 t ht) (fun e => lx (e.symm ▸ ht))
    have q := sum_le_sum each
    rw [sum_add_distrib,sum_const,smul_eq_mul,hb.2.1,← card_filter,filter_mem_eq_inter] at q
    have r := (card_le_card p).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
    rw [ln] at r
    rw [← card_filter,filter_mem_eq_inter,inter_comm H]
    omega
  have total := sum_le_sum low
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_comm] at total
  have lim := sum_le_sum bound
  have flip : (∑ x ∈ P, (F' x).card) = ∑ y ∈ Z ∩ l, (B y).card := by
    simp only [F',B,card_filter]
    rw [sum_comm]
  rw [sum_const,smul_eq_mul,← flip] at lim
  have hit (m : F) (ms : m.card = 7) :
      marks Z S m = ∑ x ∈ P, if m ∈ active S x then 1 else 0 := by
    rw [marks,if_pos ms,← card_filter]
    congr 1
    ext y
    simp only [P,paid,users,mem_filter]
    tauto
  rw [sum_congr rfl (fun m hm => hit m (away m hm).1),hit l ln]
  change P.card + _ ≤ _
  omega


theorem Carrier.mark_bound (h : Data X Z S) (car : Carrier X R)
    (hl : l ∈ R) (ln : l.card = 7) (cold : Cold X S) : marks Z S l ≤ 3 := by
  have lim := h.lim _ (car.lines _ hl)
  rw [if_pos ln] at lim
  have n := no_ten h (car.lines _ hl) ln
  have off := cold _ (car.lines _ hl) ln
  have p := car.paid_split h hl
  rw [marks,if_pos ln]
  exact (card_filter_le _ _).trans (by omega)

theorem special_pair (h : Data X Z S) (car : Carrier X R) (other : Carrier X C)
    (eq : Z = R.biUnion id ∩ C.biUnion id)
    (hl : l ∈ R) (ln : l.card = 7) (lc : (Z ∩ l).card ≤ 5)
    (hm : m ∈ R) (mn : m.card = 7) (mc : (Z ∩ m).card ≤ 5)
    (ne : m ≠ l) (di : Disjoint m l) :
    (Z.filter fun x => Special (S x)).card ≤ 15 := by
  have a := special_disjoint h car other eq hl ln (singleton_subset_iff.mpr hm)
    (by simpa only [mem_singleton,forall_eq] using And.intro mn (And.intro ne di))
  have b := special_disjoint h car other eq hm mn (singleton_subset_iff.mpr hl)
    (by simpa only [mem_singleton,forall_eq] using And.intro ln (And.intro ne.symm di.symm))
  rw [sum_singleton] at a b
  omega


theorem special_fork (h : Data X Z S) (car : Carrier X R) (other : Carrier X C)
    (eq : Z = R.biUnion id ∩ C.biUnion id)
    (hl : l ∈ R) (ln : l.card = 7) (lc : (Z ∩ l).card ≤ 5)
    (hm : m ∈ R) (mn : m.card = 7) (mc : (Z ∩ m).card ≤ 5)
    {n : F} (hn : n ∈ R) (nn : n.card = 7) (nc : (Z ∩ n).card ≤ 5)
    (ne : m ≠ l) (di : Disjoint m l) (ne' : n ≠ l) (di' : Disjoint n l)
    (mn' : m ≠ n) :
    3 * (Z.filter fun x => Special (S x)).card + marks Z S l ≤ 45 := by
  have away : ∀ r ∈ ({m,n} : D), r.card = 7 ∧ r ≠ l ∧ Disjoint r l := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    exacts [⟨mn,ne,di⟩,⟨nn,ne',di'⟩]
  have a := special_disjoint h car other eq hl ln
    (insert_subset_iff.mpr ⟨hm,singleton_subset_iff.mpr hn⟩) away
  have b := special_disjoint h car other eq hm mn (singleton_subset_iff.mpr hl)
    (by simpa only [mem_singleton,forall_eq] using And.intro ln (And.intro ne.symm di.symm))
  have c := special_disjoint h car other eq hn nn (singleton_subset_iff.mpr hl)
    (by simpa only [mem_singleton,forall_eq] using And.intro ln (And.intro ne'.symm di'.symm))
  rw [sum_singleton] at b c
  rw [sum_insert (by simpa using mn'),sum_singleton] at a
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W25ERow === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate
open Finset
open scoped Classical
variable {X R Z l : F} {W C D₁ D₂ : D} {S : Point → D} {x : Point}

theorem row_special (h : Data X R S) (hx : x ∈ R) (sp : Special (S x))
    (shape : Shapes X S (active S x)) {k : ℕ} (small : k ≤ 8)
    (limit : k ≤ 6 * ((active S x).filter fun t => t.card = 7).card) :
    334 + k ≤ ∑ l ∈ active S x, charge X S x l := by
  simp only [charge,sp,if_true]
  let U := active S x
  have us : U ⊆ S x := active_sub
  obtain ⟨sz,big⟩ := active_info sp
  change U.card = 6 at sz
  change (U.biUnion id).card = 33 at big
  change 334 + k ≤ ∑ l ∈ U, ecost X S U l
  obtain ⟨lo,few⟩ := sixBound h hx us sz big
  have up (l) (hl : l ∈ U) := h.cap l ((h.cov x (sub h hx)).2.1 l (us hl))
  change Shapes X S U at shape
  obtain ⟨hot3,hot1,only7⟩ := shape
  unfold fours at hot1 only7
  by_cases two : 2 ≤ (U.filter fun l => l.card = 4).card
  · have budget (l) (hl : l ∈ U) :
        l.card + 3 * (if l.card = 4 then 1 else 0) + 2 * (if l.card = 5 then 1 else 0) ≤ 7 := by
      have := up l hl
      split_ifs <;> omega
    have sum := sum_le_sum budget
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at sum
    have count := card_biUnion_le (s := U) (t := id)
    simp only [id_eq,big] at count
    have nf : (U.filter fun l => l.card = 5).card ≤ 1 := by omega
    have pc (l) (hl : l ∈ U) :
        66 ≤ ecost X S U l + 24 * (if l.card = 4 then 1 else 0) +
          6 * (if l.card = 5 then 1 else 0) := by
      have a := lo l hl
      have b := up l hl
      have c : Hot X S l → l.card = 7 := fun h' => (only7 two l (mem_filter.mpr ⟨hl,h'⟩)).1
      have f : 2 ≤ fours U := two
      by_cases hu : Hot X S l
      · simp [ecost,hu,c hu]
      simp only [ecost,f,true_and,hu,if_false]
      split_ifs <;> omega
    have c := sum_le_sum pc
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at c
    omega
  have point (l) (_hl : l ∈ U) :
      60 + 6 * (if l.card = 7 then 1 else 0) ≤ ecost X S U l +
        18 * (if l.card = 4 then 1 else 0) + 8 * (if Hot X S l then 1 else 0) := by
    unfold ecost
    split_ifs <;> omega
  have c := sum_le_sum point
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at c
  change k ≤ 6 * (U.filter fun t => t.card = 7).card at limit
  have hot : (U.filter (Hot X S)) = U.filter (fun l => Hot X S l) := by
    ext m
    simp only [mem_filter]
  rw [hot] at hot1 hot3
  by_cases a : 1 ≤ (U.filter fun t => t.card = 4).card
  · have := hot1 a
    omega
  omega

noncomputable def spot (S : Point → D) (x : Point) (C : D) :=
  if Special (S x) then ((active S x ∩ C).filter fun t => t.card = 7).card else 0

theorem spot_sum :
    (∑ x ∈ Z, spot S x C) = ∑ m ∈ C, marks Z S m := by
  have cash (x) (_hx : x ∈ Z) :
      spot S x C = ∑ m ∈ C, if m.card = 7 ∧ m ∈ active S x ∧ Special (S x) then 1 else 0 := by
    rw [spot,← card_filter]
    by_cases sp : Special (S x)
    · rw [if_pos sp]
      congr 1
      ext m
      simp only [mem_filter,mem_inter]
      tauto
    simp [sp]
  rw [sum_congr rfl cash,sum_comm]
  apply sum_congr rfl
  intro m _
  rw [marks,← card_filter]
  by_cases seven : m.card = 7
  · rw [if_pos seven]
    congr 1
    ext y
    simp only [paid,users,mem_filter]
    tauto
  simp [seven]

theorem charging (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) :
    342 * Z.card + 6 * (∑ m ∈ D₁, marks Z S m) + 2 * (∑ m ∈ D₂, marks Z S m) ≤
      (∑ l ∈ XM.traces X, ∑ x ∈ paid Z S l, charge X S x l) +
      8 * (Z.filter fun x => Special (S x)).card := by
  have point (x) (hx : x ∈ Z) :
      342 + 6 * spot S x D₁ + 2 * spot S x D₂ ≤
        (∑ l ∈ active S x, charge X S x l) + 8 * (if Special (S x) then 1 else 0) := by
    by_cases sp : Special (S x)
    · obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (active S x).card by rw [(active_info sp).1]; decide)
      have hw : Witness X Z S m (active S x) := paid_witness (mem_filter.mpr ⟨hx,hm⟩) sp
      have sh : Shapes X S (active S x) := by
        have eq : (active S x).filter (Hot X S) = (active S x).filter (fun m =>
            (m.card = 6 ∧ (users X S m).card = 7) ∨ (m.card = 7 ∧ (users X S m).card = 11)) := by
          ext m
          simp only [mem_filter,Hot]
        unfold Shapes
        rw [eq]
        exact high_bounds h hw
      let A := (active S x ∩ D₁).filter fun t => t.card = 7
      let B := (active S x ∩ D₂).filter fun t => t.card = 7
      have a : A.card ≤ 1 := (card_filter_le _ _).trans (d.wit_only h hw)
      have b : B.card ≤ 1 := (card_filter_le _ _).trans (e.wit_only h hw)
      have di : Disjoint A B := sep.mono ((filter_subset _ _).trans inter_subset_right)
        ((filter_subset _ _).trans inter_subset_right)
      have both : A ∪ B ⊆ (active S x).filter fun t => t.card = 7 :=
        union_subset (filter_subset_filter _ inter_subset_left) (filter_subset_filter _ inter_subset_left)
      have c := card_le_card both
      rw [card_union_of_disjoint di] at c
      have bill := row_special h hx sp sh (k:=6 * A.card + 2 * B.card) (by omega) (by omega)
      simp only [spot,sp,if_true]
      change 342 + 6 * A.card + 2 * B.card ≤ _
      omega
    simpa [spot,sp] using row_regular h hx sp
  have s := sum_le_sum point
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter,spot_sum] at s
  rw [account h,mul_comm 342]
  exact s

theorem sharp_units {R : F} (h : Data X R S) (cold : Cold X S)
    (d : Carrier X D₁) (e : Carrier X D₂) (sep : Disjoint D₁ D₂)
    {T : D} (car : ∀ l ∈ D₁ ∪ D₂, IsLine X l)
    (side : Sides X R S (D₁ ∪ D₂) T) :
    342 * R.card + 6 * (∑ l ∈ D₁, marks R S l) + 2 * (∑ l ∈ D₂, marks R S l) + 18 * (∑ l ∈ D₁ ∪ D₂, weight l) + 12 * (∑ l ∈ T, (users (X \ R) S l).card) ≤
      11214 + 8 * (R.filter fun x => Special (S x)).card + (∑ l ∈ D₁ ∪ D₂, ∑ x ∈ paid R S l, charge X S x l) +
        ∑ l ∈ (XM.traces X).filter (Outside (D₁ ∪ D₂)), (if (users (X \ R) S l).card = 0 then 54 else 0) := by
  have cap : XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget : (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have cs : D₁ ∪ D₂ ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (car l hl)
  have ts : T ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (side l hl).1
  have cost (l) (hl : l ∈ XM.traces X) :
      (∑ x ∈ paid R S l, charge X S x l) + (if l ∈ D₁ ∪ D₂ then 18 * weight l else 0) +
          (if l ∈ T then 12 * (users (X \ R) S l).card else 0) ≤
        18 * weight l + (if l ∈ D₁ ∪ D₂ then ∑ x ∈ paid R S l, charge X S x l else 0) +
          (if Outside (D₁ ∪ D₂) l then (if (users (X \ R) S l).card = 0 then 54 else 0) else 0) := by
    by_cases lt : l ∈ T
    · obtain ⟨line,ext,sz,us⟩ := side l lt
      rw [if_pos lt,if_neg ext,if_neg ext]
      have := side_units cold h line sz us
      omega
    rw [if_neg lt,add_zero]
    by_cases lc : l ∈ D₁ ∪ D₂
    · rw [if_pos lc,if_pos lc]
      omega
    simpa [lc,Outside] using sharp_cost cold h (XM.trace_mem.mp hl)
  have bd := sum_le_sum cost
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr cs, inter_eq_right.mpr ts,
    ← mul_sum] at bd
  have ch := charging h d e sep
  rw [← sum_filter]
  have ar (a b c d e f g i j k : ℕ)
      (p : a ≤ 623)
      (q : 342*b + 6*c + 2*d ≤ e + 8*f)
      (r : e + 18*g + 12*i ≤ 18*a + j + k) :
      342*b + 6*c + 2*d + 18*g + 12*i ≤ 11214 + 8*f + j + k := by omega
  exact ar _ _ _ _ _ _ _ _ _ _ budget ch bd

noncomputable def rebate (X R : F) (S : Point → D) (l : F) :=
  if l.card = 7 ∧ surplus (X \ R) S l = 0 then 54 else 0

theorem sharp_fees (h : Data X R S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂)
    (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) :
    (∑ l ∈ (XM.traces X).filter (Outside (D₁ ∪ D₂)),
      if (users (X \ R) S l).card = 0 then 54 else 0) +
      (∑ l ∈ D₁, rebate X R S l) ≤ 162 := by
  let T := (XM.traces X).filter (Outside (D₁ ∪ D₂))
  let U := D₁.filter fun l => l.card = 7
  let B := X \ D₂.biUnion id
  have di : Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_filter.mp ht).2.1 (mem_union_left _ (mem_filter.mp hu).1)
  have gd (l) (hl : l ∈ T ∪ U) : IsLine X l ∧ l ∉ D₂ ∧ l.card = 7 := by
    rcases mem_union.mp hl with t | u
    · obtain ⟨a,b,c⟩ := mem_filter.mp t
      exact ⟨XM.trace_mem.mp a, fun ld => b (mem_union_right _ ld), c⟩
    obtain ⟨a,b⟩ := mem_filter.mp u
    exact ⟨d.lines _ a,disjoint_left.mp sep a,b⟩
  have bd := (secant_cost h e _ gd).2
  have f : (∑ l ∈ T ∪ U, if (users B S l).card = 0 then 54 else 0) ≤ 162 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right 54 bd).trans (by decide)
  have sub : B ⊆ X \ R := fun _ hy =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun r => (mem_sdiff.mp hy).2 (e.core h r)⟩
  have ext (l) (_hl : l ∈ T) :
      (if (users (X \ R) S l).card = 0 then 54 else 0) ≤
      (if (users B S l).card = 0 then 54 else 0) := by
    have a : (users B S l).card ≤ (users (X \ R) S l).card := card_le_card
      (fun _ hy => mem_filter.mpr ⟨sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    split_ifs <;> omega
  have inc : B ⊆ D₁.biUnion id \ R := by
    intro x hx
    refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp (sub hx)).2⟩
    by_contra no
    exact disjoint_left.mp apart (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩) hx
  have car (l) (hl : l ∈ D₁) : rebate X R S l ≤
      (if l.card = 7 then if (users B S l).card = 0 then 54 else 0 else 0) := by
    have a : (users B S l).card ≤ (users (D₁.biUnion id \ R) S l).card := card_le_card
      (fun _ hy => mem_filter.mpr ⟨inc (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    rw [rebate,surplus,d.outside h hl,Nat.add_sub_cancel]
    split_ifs <;> omega
  rw [sum_union di] at f
  have v := sum_le_sum car
  rw [← sum_filter] at v
  exact (Nat.add_le_add (sum_le_sum ext) v).trans f

variable {G : Finset D}
theorem strict_sides (h : Data X R S) (m : ∀ A ∈ G, Carrier X A) (dis : Apart X G) :
    ∃ T, Sides X R S (G.biUnion id) T ∧
      9 * G.card ≤ (∑ l ∈ G.biUnion id, (if l.card = 7 ∧ 3 ≤ surplus (X \ R) S l then surplus (X \ R) S l else 0)) + ∑ l ∈ T, (users (X \ R) S l).card := by
  choose! Y size good using fun A (ha : A ∈ G) => three_sides h (m A ha)
  let C := G.biUnion id
  let U := G.biUnion Y
  let T := U \ C
  let P := fun l => G.filter fun A => l ∈ Y A
  let B := fun A : D => X \ A.biUnion id
  have out (A) (ha : A ∈ G) : B A ⊆ X \ R := by
    intro x hx
    obtain ⟨p,q⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨p,fun r => q ((m A ha).core h r)⟩
  have inc (A) (ha : A ∈ G) (l) : users (B A) S l ⊆ users (X \ R) S l :=
    fun _ hy => mem_filter.mpr ⟨out A ha (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have side : Sides X R S C T := by
    intro l hl
    obtain ⟨lu,lc⟩ := mem_sdiff.mp hl
    obtain ⟨A,ha,la⟩ := mem_biUnion.mp lu
    obtain ⟨p,_,q,b⟩ := good A ha l la
    exact ⟨p,lc,q,b.trans (card_le_card (inc A ha l))⟩
  refine ⟨T,side,?_⟩
  have each (l) (hl : l ∈ U ∪ C) : 3 * (P l).card ≤
      (if l ∈ C then (if l.card = 7 ∧ 3 ≤ surplus (X \ R) S l then surplus (X \ R) S l else 0) else 0) +
      (if l ∈ T then (users (X \ R) S l).card else 0) := by
    let V := (P l).biUnion fun A => users (B A) S l
    have inside : V ⊆ users (X \ R) S l :=
      biUnion_subset.mpr fun A ha => inc A (mem_filter.mp ha).1 l
    have many : 3 * (P l).card ≤ V.card := by
      have d : Set.PairwiseDisjoint (P l : Set D) (fun A => users (B A) S l) := by
        intro A ha D' hd ne
        exact (dis A (mem_filter.mp ha).1 D' (mem_filter.mp hd).1 ne).mono
          (filter_subset _ _) (filter_subset _ _)
      unfold V
      rw [card_biUnion d]
      have count := sum_le_sum (s := P l) (fun A ha =>
        (good A (mem_filter.mp ha).1 l (mem_filter.mp ha).2).2.2.2)
      rw [sum_const,smul_eq_mul,mul_comm] at count
      exact count
    by_cases lc : l ∈ C
    · by_cases enough : V.card < 3
      · have zero : (P l).card = 0 := by omega
        rw [zero,mul_zero]
        exact Nat.zero_le _
      rw [if_pos lc]
      refine le_trans ?_ (Nat.le_add_right _ _)
      obtain ⟨D',hd,ld⟩ := mem_biUnion.mp lc
      have c := m D' hd
      have dv : Disjoint V (B D') := by
        rw [disjoint_left]
        intro x hx xd
        obtain ⟨A,ha,xa⟩ := mem_biUnion.mp hx
        obtain ⟨ag,la⟩ := mem_filter.mp ha
        have ne : A ≠ D' := by
          intro eq
          subst D'
          exact (good A ag l la).2.1 ld
        exact disjoint_left.mp (dis A ag D' hd ne) (mem_filter.mp xa).1 xd
      have vs : V ∪ B D' ⊆ users (X \ R) S l :=
        union_subset inside fun _ hx => mem_filter.mpr ⟨out D' hd hx,c.cover h _ hx ld⟩
      have z := card_le_card vs
      have six : (B D').card = 6 := c.out_count h
      rw [card_union_of_disjoint dv,six] at z
      by_cases seven : l.card = 7
      · unfold surplus
        rw [if_pos ⟨seven,by omega⟩]
        omega
      rw [if_neg (fun a => seven a.1)]
      have cap := h.lim l (c.lines l ld)
      have sz := h.cap _ (c.lines l ld)
      have sub : users (X \ R) S l ⊆ users X S l := fun _ hp =>
        mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
      have b := card_le_card sub
      split_ifs at cap <;> omega
    have lt : l ∈ T := mem_sdiff.mpr ⟨(mem_union.mp hl).resolve_right lc,lc⟩
    rw [if_neg lc,if_pos lt,zero_add]
    exact many.trans (card_le_card inside)
  have total : (∑ l ∈ U ∪ C, (P l).card) = G.card * 3 := by
    simp only [P,card_filter]
    rw [sum_comm]
    have count (A) (ha : A ∈ G) : (∑ l ∈ U ∪ C, if l ∈ Y A then 1 else 0) = 3 := by
      have sub : Y A ⊆ U ∪ C :=
        fun _ hx => mem_union_left _ (mem_biUnion.mpr ⟨A,ha,hx⟩)
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,size A ha]
    rw [sum_congr rfl count,sum_const,smul_eq_mul]
  have ct : C ⊆ U ∪ C := subset_union_right
  have tt : T ⊆ U ∪ C := sdiff_subset.trans subset_union_left
  have count := sum_le_sum each
  rw [← mul_sum,total,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at count
  simp only [filter_mem_eq_inter,inter_eq_right.mpr ct,inter_eq_right.mpr tt] at count
  rw [← sum_filter]
  exact le_trans (by omega : 9 * G.card ≤ 3 * (G.card * 3)) count



end OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate
open Finset
open scoped Classical
variable {X R Z l : F} {W C D₁ D₂ : D} {S : Point → D} {x : Point}


noncomputable def invoice (X Z : F) (S : Point → D) (C : D) (b : Bool) (l : F) :=
  if l.card = 5 then 234 else if l.card = 6 then
    (if (paid Z S l).card = 0 ∨ 2 ≤ (C.filter fun t => t.card = 5).card then 360 else 309)
  else if b ∨ 0 < surplus (X \ Z) S l then 396 else 342

noncomputable def sideUse (X Z : F) (S : Point → D) (l : F) :=
  if l.card = 7 ∧ 3 ≤ surplus (X \ Z) S l then surplus (X \ Z) S l else 0

theorem invoice_cap (h : Data X Z S) (c : Carrier X C) (hl : l ∈ C)
    (cold : Cold X S) (b : Bool) :
    invoice X Z S C b l + (∑ x ∈ paid Z S l, charge X S x l) + 12 * sideUse X Z S l ≤
      18 * weight l + (if b then rebate X Z S l else 0) + 12 * marks Z S l := by
  have hi := h.cap _ (c.lines _ hl)
  have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
  have lim := h.lim l (c.lines _ hl)
  have pay := c.paid_split h hl
  rcases (show l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with sz|sz|sz
  · simp [sz] at lim
    have emp := card_eq_zero.mp (show (paid Z S l).card = 0 by omega)
    simp [invoice,sideUse,weight,hit,sz,emp,rebate,marks]
  · simp [sz] at lim
    have bound (y) (hy : y ∈ paid Z S l) : charge X S y l ≤ 51 := by
      obtain ⟨yz,ly⟩ := mem_filter.mp (paid_sub hy)
      have few := c.six_threes h hl sz yz ly
      simp [charge,c.six_regular h hl sz hy,sz,show ¬ 2 ≤ ((S y).filter fun t => t.card = 3).card by omega]
    have bill := sum_le_sum bound
    rw [sum_const,smul_eq_mul] at bill
    have zero (e : (paid Z S l).card = 0 ∨ 2 ≤ (C.filter fun t => t.card = 5).card) :
        (paid Z S l).card = 0 := by
      by_contra! ne
      obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      obtain ⟨yz,ly⟩ := mem_filter.mp (paid_sub hy)
      have f := c.clip h hl sz (c.core h yz) ly
      have p : 0 < (paid Z S l).card := card_pos.mpr ⟨y,hy⟩
      omega
    have cost : 18 * weight l = 360 := by simp [weight,hit,sz]
    rw [invoice,sideUse,cost]
    split_ifs <;> omega
  · rw [if_pos sz] at lim
    have n := no_ten h (c.lines _ hl) sz
    have pk := cold _ (c.lines _ hl) sz
    have point (x) (_hx : x ∈ paid Z S l) :
        charge X S x l ≤ 54 + 12 * (if Special (S x) then 1 else 0) := by
      simp only [charge,ecost,sz]
      split_ifs <;> omega
    have bill := sum_le_sum point
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at bill
    have cost : 18 * weight l = 504 := by simp [weight,hit,sz]
    have ss : surplus (X \ Z) S l = (users (C.biUnion id \ Z) S l).card := by
      rw [surplus,c.outside h hl,Nat.add_sub_cancel]
    rw [cost,invoice,sideUse,rebate,marks,ss]
    cases b <;> simp only [Bool.false_eq_true, false_or,true_or,if_true,if_false] <;> split_ifs <;> omega

theorem total_bill (h : Data X Z S) (cold : Cold X S) (z : Z.card = 24) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) :
    (∑ l ∈ D₁, invoice X Z S D₁ true l) + (∑ l ∈ D₂, invoice X Z S D₂ false l) ≤
      2952 + 8 * (Z.filter fun x => Special (S x)).card +
      6 * (∑ m ∈ D₁, marks Z S m) + 10 * (∑ m ∈ D₂, marks Z S m) := by
  let G : Finset D := {D₁,D₂}
  have ne : D₁ ≠ D₂ := by
    intro a
    subst D₂
    rw [disjoint_self] at apart
    have := d.out_count h
    rw [apart] at this
    contradiction
  have n : G.card = 2 := by simp [G,ne]
  have bg : Blocks X G := by
    constructor
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d,e]
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d.residual h,e.residual h]
    · intro A ha B hb ab
      simp only [G,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact apart | exact apart.symm
  have eq : D₁ ∪ D₂ = G.biUnion id := by simp [G]
  obtain ⟨T,ts,lo⟩ := strict_sides h bg.car bg.apart
  rw [← eq] at ts
  rw [← eq,n] at lo
  have f := sharp_fees h d e sep apart
  have lines (l) (hl : l ∈ D₁ ∪ D₂) : IsLine X l := (mem_union.mp hl).elim (d.lines _) (e.lines _)
  have c := sharp_units h cold d e sep lines ts
  rw [z,sum_union sep,sum_union sep] at c
  rw [sum_union sep] at lo
  have p := sum_le_sum fun l (hl : l ∈ D₁) => invoice_cap h d hl cold true
  have q := sum_le_sum fun l (hl : l ∈ D₂) => invoice_cap h e hl cold false
  simp only [if_true,Bool.false_eq_true,if_false,add_zero,sum_add_distrib,← mul_sum,sideUse] at p q
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate
open Finset
open scoped Classical
variable {X R Z l : F} {W C D₁ D₂ : D} {S : Point → D} {x : Point}
variable {m n p q a b : F}

theorem overlap_cost {a b : F}
    (ha : a ∈ C) (hb : b ∈ C) (ne : a ≠ b) (meet : ¬ Disjoint a b) :
    (C.biUnion id).card + 1 ≤ ∑ l ∈ C, l.card := by
  have mem : b ∈ C.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
  have sub : b ⊆ (C.erase a).biUnion id := subset_biUnion_of_mem id mem
  have pos : 0 < (a ∩ (C.erase a).biUnion id).card := by
    by_contra! z
    exact meet ((disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero z))).mono_right sub)
  have v := card_union_add_card_inter a ((C.erase a).biUnion id)
  have u : a ∪ (C.erase a).biUnion id = C.biUnion id := by
    rw [← show id a = a from rfl,← biUnion_insert,id_eq,insert_erase ha]
  rw [u] at v
  have bd : ((C.erase a).biUnion id).card ≤ ∑ l ∈ C.erase a, l.card := card_biUnion_le
  rw [← add_sum_erase C (fun l => l.card) ha]
  omega

theorem erase_apart (c : Carrier X C) (small : ∑ t ∈ C, t.card ≤ 31)
    (hl : l ∈ C) (hm : m ∈ C) (ne : l ≠ m) (meet : ¬ Disjoint l m)
    (ha : a ∈ C) (al : a ≠ l) (hb : b ∈ C) (bl : b ≠ l) (ab : a ≠ b) :
    Disjoint a b := by
  by_contra no
  have e := overlap_cost (mem_erase.mpr ⟨al,ha⟩) (mem_erase.mpr ⟨bl,hb⟩) ab no
  have sub : m ⊆ (C.erase l).biUnion id := subset_biUnion_of_mem id (mem_erase.mpr ⟨ne.symm,hm⟩)
  have pos : 0 < (l ∩ (C.erase l).biUnion id).card := by
    by_contra! z
    exact meet ((disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero z))).mono_right sub)
  have v := card_union_add_card_inter l ((C.erase l).biUnion id)
  have u : l ∪ (C.erase l).biUnion id = C.biUnion id := by
    change id l ∪ _ = _
    rw [← biUnion_insert,insert_erase hl]
  rw [u,c.thirty] at v
  rw [← add_sum_erase C (fun t => t.card) hl] at small
  omega

theorem active_one (h : Data X Z S) (c : Carrier X C)
    (small : ∑ t ∈ C, t.card ≤ 31)
    (hp : p ∈ C) (ps : p.card = 7) (hq : q ∈ C) (qs : q.card = 7) (pq : p ≠ q) :
    (C.filter fun t => t.card = 6 ∧ 0 < (paid Z S t).card).card ≤ 1 := by
  have both {t : F} (ht : t ∈ C) (ts : t.card = 6) (ut : 0 < (paid Z S t).card)
      (pt : Disjoint t p) (qt : Disjoint t q) :
      ∃ y ∈ p ∩ q, y ∈ paid Z S t := by
    obtain ⟨y,hy⟩ := card_pos.mp ut
    obtain ⟨yz,ty⟩ := mem_filter.mp (paid_sub hy)
    have u {m : F} (mC : m ∈ C) (ms : m.card = 7) (dis : Disjoint t m) : y ∈ m :=
      six_seven_hit h c (c.core h yz) ht ts ty mC ms dis
    exact ⟨y,mem_inter.mpr ⟨u hp ps pt,u hq qs qt⟩,hy⟩
  by_contra! many
  obtain ⟨l,hl,m,hm,lm⟩ := one_lt_card.mp many
  obtain ⟨lc,ls,lu⟩ := mem_filter.mp hl
  obtain ⟨mc,ms,mu⟩ := mem_filter.mp hm
  have lp : l ≠ p := fun a => by rw [a] at ls;omega
  have lq : l ≠ q := fun a => by rw [a] at ls;omega
  have mp : m ≠ p := fun a => by rw [a] at ms;omega
  have mq : m ≠ q := fun a => by rw [a] at ms;omega
  have no {t : F} (tc : t ∈ C) (tl : l ≠ t) (lt : ¬ Disjoint l t) : False := by
    obtain ⟨y,hy,_⟩ := both mc ms mu (erase_apart c small lc tc tl lt mc lm.symm hp lp.symm mp) (erase_apart c small lc tc tl lt mc lm.symm hq lq.symm mq)
    exact disjoint_left.mp (erase_apart c small lc tc tl lt hp lp.symm hq lq.symm pq) (mem_inter.mp hy).1 (mem_inter.mp hy).2
  obtain ⟨x,hx,ux⟩ := both lc ls lu (Classical.byContradiction fun u => no hp lp u) (Classical.byContradiction fun u => no hq lq u)
  have meet : ¬ Disjoint p q := fun d => disjoint_left.mp d (mem_inter.mp hx).1 (mem_inter.mp hx).2
  obtain ⟨y,hy,uy⟩ := both mc ms mu (erase_apart c small hq hp pq.symm (fun e => meet e.symm) mc mq hp pq mp)
    (erase_apart c small hp hq pq meet mc mp hq pq.symm mq)
  have same : x = y := by
    by_contra ne
    exact (not_lt_of_ge ((c.lines _ hp).overlap (c.lines _ hq) pq)) (one_lt_card.mpr ⟨x,hx,y,hy,ne⟩)
  subst y
  have count := c.six_alone h lc ls (c.core h (mem_filter.mp (paid_sub ux)).1) (mem_filter.mp (paid_sub ux)).2
  have big : 1 < (S x ∩ C).card := one_lt_card.mpr ⟨l,mem_inter.mpr ⟨(mem_filter.mp (paid_sub ux)).2,lc⟩,m,
    mem_inter.mpr ⟨(mem_filter.mp (paid_sub uy)).2,mc⟩,lm⟩
  omega

variable {H : D}
theorem special_core {R : D} (h : Data X Z S) (car : Carrier X R) (other : Carrier X C)
    (eq : Z = R.biUnion id ∩ C.biUnion id) (hl : l ∈ R) (ln : l.card = 7)
    (inc : H ⊆ R) (away : ∀ m ∈ H, m.card = 7 ∧ m ≠ l ∧ Disjoint m l) :
    (Z.filter fun x => Special (S x)).card + (∑ m ∈ H, marks Z S m) ≤
      ((Z.filter fun x => Special (S x)) ∩ l).card * 3 + marks Z S l := by
  let P := Z.filter fun x => Special (S x)
  let B := fun y => P.filter fun x => y ∈ X \ (active S x).biUnion id
  have bound (y) (_hy : y ∈ (Z.filter fun x => Special (S x)) ∩ l) : (B y).card ≤ 3 := by
    rcases (B y).eq_empty_or_nonempty with e|⟨t,ht⟩
    · rw [e,card_empty];decide
    obtain ⟨tp,ty⟩ := mem_filter.mp ht
    obtain ⟨tz,ts⟩ := mem_filter.mp tp
    obtain ⟨a,ha,_⟩ := present_witness h tz ts
    rw [← (witness_triple h ha).1]
    apply card_le_card
    intro x hx
    obtain ⟨xp,xy⟩ := mem_filter.mp hx
    obtain ⟨xz,xs⟩ := mem_filter.mp xp
    obtain ⟨b,hb,xx⟩ := present_witness h xz xs
    rw [witness_congr h ha hb ty xy]
    exact xx
  let F' := fun x => ((Z.filter fun x => Special (S x)) ∩ l).filter fun y => y ∈ X \ (active S x).biUnion id
  have low (x) (hx : x ∈ P) :
      1 + (∑ m ∈ H, if m ∈ active S x then 1 else 0) ≤
        (F' x).card + (if l ∈ active S x then 1 else 0) := by
    obtain ⟨xz,sp⟩ := mem_filter.mp hx
    obtain ⟨b,hb,_⟩ := present_witness h xz sp
    by_cases lx : l ∈ active S x
    · have e (m) (hm : m ∈ H) : m ∉ active S x := by
        intro mx
        have w := car.wit_only h hb
        exact (not_lt_of_ge w) (one_lt_card.mpr ⟨m,mem_inter.mpr ⟨mx,inc hm⟩,l,
          mem_inter.mpr ⟨lx,hl⟩,(away m hm).2.1⟩)
      rw [sum_eq_zero fun m hm => if_neg (e m hm),if_pos lx]
      omega
    have p : l ⊆ F' x ∪ (active S x).biUnion (fun t => l ∩ t) := by
      intro y yl
      by_cases yo : y ∈ (active S x).biUnion id
      · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp yo
        exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yl,yt⟩⟩)
      have ay : y ∈ X \ (active S x).biUnion id := mem_sdiff.mpr ⟨(car.lines _ hl).sub yl,yo⟩
      have yz : y ∈ Z := by
        rw [eq]
        exact mem_inter.mpr ⟨witness_inside h car hb ay,witness_inside h other hb ay⟩
      have sy : Special (S y) := ⟨active S x,((hb.maximal h).off_users h.gc h.cov (by rw [hb.2.1]; decide)).2 y ay,hb.2.1,hb.2.2.1⟩
      exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨yz,sy⟩,yl⟩,ay⟩)
    have each (t) (ht : t ∈ active S x) : (l ∩ t).card + (if t ∈ H then 1 else 0) ≤ 1 := by
      by_cases mem : t ∈ H
      · rw [if_pos mem,disjoint_iff_inter_eq_empty.mp (away t mem).2.2.symm,card_empty]
      rw [if_neg mem,add_zero]
      exact (car.lines _ hl).overlap ((hb.maximal h).1 t ht) (fun e => lx (e.symm ▸ ht))
    have q := sum_le_sum each
    rw [sum_add_distrib,sum_const,smul_eq_mul,hb.2.1,← card_filter,filter_mem_eq_inter] at q
    have r := (card_le_card p).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
    rw [ln] at r
    rw [← card_filter,filter_mem_eq_inter,inter_comm H]
    omega
  have total := sum_le_sum low
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_comm] at total
  have lim := sum_le_sum bound
  have flip : (∑ x ∈ P, (F' x).card) = ∑ y ∈ (Z.filter fun x => Special (S x)) ∩ l, (B y).card := by
    simp only [F',B,card_filter]
    rw [sum_comm]
  rw [sum_const,smul_eq_mul,← flip] at lim
  have hit (m : F) (ms : m.card = 7) :
      marks Z S m = ∑ x ∈ P, if m ∈ active S x then 1 else 0 := by
    rw [marks,if_pos ms,← card_filter]
    congr 1
    ext y
    simp only [P,paid,users,mem_filter]
    tauto
  rw [sum_congr rfl (fun m hm => hit m (away m hm).1),hit l ln]
  change P.card + _ ≤ _
  omega


theorem cross_small (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (hl : l ∈ D₁) : (Z ∩ l).card ≤ 5 := by
  rw [inter_comm]
  exact (card_le_card (inter_subset_inter (Subset.rfl : l ⊆ l) (e.core h))).trans
    (e.cross_le (d.lines _ hl) (disjoint_left.mp sep hl))

theorem special_at_seven (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (eq : Z = D₁.biUnion id ∩ D₂.biUnion id)
    (cold : Cold X S) (hl : l ∈ D₁) (ln : l.card = 7) :
    (Z.filter fun x => Special (S x)).card ≤ 18 ∧
    (15 < (Z.filter fun x => Special (S x)).card → ∀ x ∈ Z ∩ l, Special (S x)) := by
  let P := Z.filter fun x => Special (S x)
  have b := special_core h d e eq hl ln (empty_subset _) (by simp)
  have k := d.mark_bound h hl ln cold
  rw [sum_empty,add_zero] at b
  have sub : P ∩ l ⊆ Z ∩ l := inter_subset_inter (filter_subset _ _) (Subset.rfl)
  have lim := cross_small h d e sep hl
  have small := card_le_card sub
  change P.card ≤ (P ∩ l).card * 3 + marks Z S l at b
  change P.card ≤ 18 ∧ (15 < P.card → _)
  refine ⟨by omega,?_⟩
  intro many x hx
  have same : P ∩ l = Z ∩ l := eq_of_subset_of_card_le sub (by omega)
  rw [← same] at hx
  exact (mem_filter.mp (mem_inter.mp hx).1).2

theorem six_excludes (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (eq : Z = D₁.biUnion id ∩ D₂.biUnion id)
    (cold : Cold X S) (full : ∑ t ∈ D₁, t.card = 30)
    (hl : l ∈ D₁) (ln : l.card = 7) (us : 15 < (Z.filter fun x => Special (S x)).card) :
    (D₁.filter fun t => t.card = 6 ∧ 0 < (paid Z S t).card).card = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro t ht pair
  obtain ⟨six,pos⟩ := pair
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨xz,tx⟩ := mem_filter.mp (paid_sub hx)
  have ne : t ≠ l := fun a => by rw [a] at six; omega
  have di : Disjoint t l := by
    by_contra no
    have := d.overlap ht hl ne no
    omega
  have xl := six_seven_hit h d (d.core h xz) ht six tx hl ln di
  have sp := (special_at_seven h d e sep eq cold hl ln).2 us x (mem_inter.mpr ⟨xz,xl⟩)
  exact d.six_regular h ht six hx sp

theorem no_second (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (sz : Z.card = 24)
    {z : Point} (ha : a ∈ D₁) (hb : b ∈ D₁) (ne : a ≠ b)
    (zz' : z ∈ Z) (za : z ∈ a) (zb : z ∈ b)
    (hp : p ∈ D₂) (hq : q ∈ D₂) (pq : p ≠ q)
    (xp : x ∈ p) (xq : x ∈ q) (xd : x ∈ D₁.biUnion id) : False := by
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xd
  have few : (Z ∩ t).card ≤ 4 := by
    have sub : Z ∩ t ⊆ (D₂.erase q).biUnion fun r => t ∩ r := by
      intro y hy
      obtain ⟨yz,yt⟩ := mem_inter.mp hy
      obtain ⟨r,hr,yr⟩ := mem_biUnion.mp (e.core h yz)
      by_cases rq : r = q
      · subst r
        have same : x = y := by
          by_contra diff
          have overlap := (d.lines _ ht).overlap (e.lines _ hq)
            (fun e' => disjoint_left.mp sep ht (e'.symm ▸ hq))
          exact not_lt_of_ge overlap (one_lt_card.mpr ⟨x,mem_inter.mpr ⟨xt,xq⟩,y,
            mem_inter.mpr ⟨yt,yr⟩,diff⟩)
        subst y
        exact mem_biUnion.mpr ⟨p,mem_erase.mpr ⟨pq,hp⟩,mem_inter.mpr ⟨xt,xp⟩⟩
      exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨rq,hr⟩,mem_inter.mpr ⟨yt,yr⟩⟩
    have lim := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 fun r hr =>
      (d.lines _ ht).overlap (e.lines _ (mem_of_mem_erase hr))
        (fun e' => disjoint_left.mp sep ht (e'.symm ▸ mem_of_mem_erase hr)))
    rw [card_erase_of_mem hq,e.five,mul_one] at lim
    exact lim
  have sub : Z ⊆ (D₁.erase a).biUnion (fun r => Z ∩ r) ∪ (Z ∩ a).erase z := by
    intro y hy
    obtain ⟨r,hr,yr⟩ := mem_biUnion.mp (d.core h hy)
    by_cases eq : y = z
    · subst y
      exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ne.symm,hb⟩,mem_inter.mpr ⟨hy,zb⟩⟩)
    by_cases ra : r = a
    · subst r
      exact mem_union_right _ (mem_erase.mpr ⟨eq,mem_inter.mpr ⟨hy,yr⟩⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨ra,hr⟩,mem_inter.mpr ⟨hy,yr⟩⟩)
  have low := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_biUnion_le _))
  have point (r) (hr : r ∈ D₁) : (Z ∩ r).card + (if t = r then 1 else 0) ≤ 5 := by
    have v := cross_small h d e sep hr
    by_cases same : t = r
    · subst r
      rw [if_pos rfl]
      omega
    rw [if_neg same,add_zero]
    exact v
  have lim := sum_le_sum point
  rw [sum_add_distrib,sum_ite_eq,if_pos ht,sum_const,smul_eq_mul,d.five,
    ← add_sum_erase D₁ (fun r => (Z ∩ r).card) ha] at lim
  have zz : z ∈ Z ∩ a := mem_inter.mpr ⟨zz',za⟩
  rw [card_erase_of_mem zz] at low
  have pos : 0 < (Z ∩ a).card := card_pos.mpr ⟨z,zz⟩
  omega


theorem paid_seven (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) (sz : Z.card = 24)
    {z : Point} (ha : a ∈ D₁) (hb : b ∈ D₁) (ne : a ≠ b)
    (zz : z ∈ Z) (za : z ∈ a) (zb : z ∈ b)
    (many : 3 ≤ (D₂.filter fun m => m.card = 7).card) :
    1 ≤ (D₂.filter fun m => m.card = 7 ∧ 0 < surplus (X \ Z) S m).card := by
  by_contra! few
  have nil (t : F) (ht : t ∈ D₂) (ts : t.card = 7) :
      (users (X \ D₁.biUnion id) S t).card = 0 := by
    have u : surplus (X \ Z) S t = 0 := by
      by_contra! nonzero
      exact (not_le_of_gt few) (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,ts,Nat.pos_of_ne_zero nonzero⟩⟩)
    rw [surplus,e.outside h ht,Nat.add_sub_cancel] at u
    have sub : X \ D₁.biUnion id ⊆ D₂.biUnion id \ Z := by
      intro y hy
      refine mem_sdiff.mpr ⟨?_,fun yz => (mem_sdiff.mp hy).2 (d.core h yz)⟩
      by_contra no
      exact disjoint_left.mp apart hy (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,no⟩)
    exact Nat.eq_zero_of_le_zero ((card_le_card (show users (X \ D₁.biUnion id) S t ⊆
      users (D₂.biUnion id \ Z) S t from fun _ hy =>
      mem_filter.mpr ⟨sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)).trans u.le)
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq many
  have td : T ⊆ D₂ := sub.trans (filter_subset _ _)
  have dis : Set.PairwiseDisjoint (↑T : Set F) id := by
    intro l hl m hm lm
    have ls := (mem_filter.mp (sub hl)).2
    have ms := (mem_filter.mp (sub hm)).2
    have ap := idle_apart h d (e.lines _ (td hl)) (disjoint_left.mp sep.symm (td hl)) ls (nil _ (td hl) ls)
      (e.lines _ (td hm)) (disjoint_left.mp sep.symm (td hm)) ms (nil _ (td hm) ms) lm
    exact disjoint_left.mpr fun x xl xm => by
      by_cases xd : x ∈ D₁.biUnion id
      · exact no_second h d e sep sz ha hb ne zz za zb (td hl) (td hm) lm xl xm xd
      have ext : x ∈ X \ D₁.biUnion id := mem_sdiff.mpr ⟨(e.lines _ (td hl)).sub xl,xd⟩
      exact disjoint_left.mp ap (mem_inter.mpr ⟨xl,ext⟩) (mem_inter.mpr ⟨xm,ext⟩)
  have cap := h.three T (fun t ht => e.lines _ (td ht)) tc
  have val (t : F) (ht : t ∈ T) : (id t).card = 7 := (mem_filter.mp (sub ht)).2
  rw [card_biUnion dis,sum_congr rfl val,sum_const,smul_eq_mul,tc] at cap
  contradiction

theorem fork_cost (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (eq : Z = D₁.biUnion id ∩ D₂.biUnion id) (cold : Cold X S)
    (ha : a ∈ D₁) (hb : b ∈ D₁) (ne : a ≠ b) (meet : ¬ Disjoint a b)
    (sum : ∑ t ∈ D₁, t.card = 31) (three : (D₁.filter fun m => m.card = 7).card = 3) :
    8 * (Z.filter fun x => Special (S x)).card +
      6 * (∑ l ∈ D₁, marks Z S l) ≤ 155 := by
  let T := D₁.filter fun m => m.card = 7
  have miss : ¬ T ⊆ ({a,b} : D) := by
    intro sub
    have cap := card_le_card sub
    rw [show T.card = 3 from three,card_pair ne] at cap
    contradiction
  obtain ⟨l,hl,out⟩ := not_subset.mp miss
  obtain ⟨ld,ls⟩ := mem_filter.mp hl
  obtain ⟨m,n,mn,pair⟩ := card_eq_two.mp (show (T.erase l).card = 2 by
    rw [card_erase_of_mem hl,show T.card = 3 from three])
  have ma : m ∈ T.erase l := by rw [pair]; exact mem_insert_self _ _
  have na : n ∈ T.erase l := by rw [pair]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨ml,mt⟩ := mem_erase.mp ma
  obtain ⟨nl,nt⟩ := mem_erase.mp na
  obtain ⟨md,ms⟩ := mem_filter.mp mt
  obtain ⟨nd,ns⟩ := mem_filter.mp nt
  have la : l ≠ a := fun eq' => out (mem_insert.mpr (Or.inl eq'))
  have lb : l ≠ b := fun eq' => out (mem_insert_of_mem (mem_singleton.mpr eq'))
  have dis (r : F) (hr : r ∈ D₁) (rl : r ≠ l) : Disjoint r l := by
    by_contra no
    exact meet (erase_apart d sum.le ld hr rl.symm (fun e' => no e'.symm)
      ha la.symm hb lb.symm ne)
  have f := special_fork h d e eq ld ls (cross_small h d e sep ld)
    md ms (cross_small h d e sep md) nd ns (cross_small h d e sep nd)
    ml (dis _ md ml) nl (dis _ nd nl) mn
  have lim := d.mark_bound h ld ls cold
  have inc : T.erase l ⊆ D₁ := (erase_subset _ _).trans (filter_subset _ _)
  have one := special_disjoint h d e eq ld ls inc (fun t ht =>
    ⟨(mem_filter.mp (mem_of_mem_erase ht)).2,(mem_erase.mp ht).1,dis _ (inc ht) (mem_erase.mp ht).1⟩)
  have cc := cross_small h d e sep ld
  have reb : (∑ l ∈ D₁, marks Z S l) = ∑ l ∈ T, marks Z S l := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    by_cases s : r.card = 7 <;> simp [marks,s]
  rw [reb,← add_sum_erase T (marks Z S) hl]
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate
open Finset
open scoped Classical
variable {X R Z l : F} {W C D₁ D₂ : D} {S : Point → D} {x : Point}


structure Counts (p f s a u m i j : ℕ) : Prop where
  size : f + s + a ≤ 5
  five : f ≤ 2
  lines : f ≤ s
  few : 2 ≤ f → a = 0
  one : f = 1 → s = 2 → a ≤ 1
  many : 15 < p → f = 1 → s = 1 → a = 0
  marked : m ≤ 3 * s
  first : 1800 + 36 * s ≤ i + 126 * f + 51 * a
  second : 1800 + 54 * u ≤ j + 126 * f + 18 * s + 51 * a

theorem arithmetic {p f s a u m i j g t b v n k r : ℕ}
    (d : Counts p f s a u m i j) (e : Counts p g t b v n k r)
    (lt : f < s) (small : p ≤ 18)
    (paid : 3 ≤ t → 1 ≤ v)
    (fork : f = 2 → 8 * p + 6 * m ≤ 155)
    (one : i + r ≤ 2952 + 8 * p + 6 * m + 10 * n)
    (two : k + j ≤ 2952 + 8 * p + 6 * n + 10 * m) : False := by
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9⟩ := d
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := e
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 by omega) with h|h|h <;>
    rcases (show g = 0 ∨ g = 1 ∨ g = 2 by omega) with l|l|l <;> omega

noncomputable def fives (C : D) := (C.filter fun t => t.card = 5).card
noncomputable def sevens (C : D) := (C.filter fun t => t.card = 7).card
noncomputable def active6 (Z : F) (S : Point → D) (C : D) :=
  (C.filter fun t => t.card = 6 ∧ 0 < (paid Z S t).card).card
noncomputable def paid7 (X Z : F) (S : Point → D) (C : D) :=
  (C.filter fun t => t.card = 7 ∧ 0 < surplus (X \ Z) S t).card
noncomputable def spec (Z : F) (S : Point → D) := (Z.filter fun x => Special (S x)).card

theorem balance (h : Data X Z S) (c : Carrier X C) :
    (∑ l ∈ C, l.card) + fives C = 30 + sevens C := by
  have point (l) (hl : l ∈ C) : l.card + (if l.card = 5 then 1 else 0) =
      6 + (if l.card = 7 then 1 else 0) := by
    have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
    have hi := h.cap _ (c.lines _ hl)
    split_ifs <;> omega
  have b := sum_congr rfl point
  simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,c.five] at b
  exact b

theorem counts (h : Data X Z S) (cold : Cold X S) (d : Carrier X D₁)
    (e : Carrier X D₂) (sep : Disjoint D₁ D₂) (eq : Z = D₁.biUnion id ∩ D₂.biUnion id) :
    Counts (spec Z S) (fives D₁) (sevens D₁) (active6 Z S D₁) (paid7 X Z S D₁)
      (∑ t ∈ D₁, marks Z S t)
      (∑ t ∈ D₁, invoice X Z S D₁ true t)
      (∑ t ∈ D₁, invoice X Z S D₁ false t) := by
  have bal := balance h d
  have min : 30 ≤ ∑ l ∈ D₁, l.card := by rw [← d.thirty];exact card_biUnion_le
  have fs : fives D₁ ≤ sevens D₁ := by omega
  have sz : fives D₁ + sevens D₁ + active6 Z S D₁ ≤ 5 := by
    have point (l) (_hl : l ∈ D₁) : (if l.card = 5 then 1 else 0) +
        (if l.card = 7 then 1 else 0) +
        (if l.card = 6 ∧ 0 < (paid Z S l).card then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have b := sum_le_sum point
    simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,d.five] at b
    exact b
  have zero (many : 2 ≤ fives D₁) : active6 Z S D₁ = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro t ht pair
    obtain ⟨x,hx⟩ := card_pos.mp pair.2
    obtain ⟨xz,tx⟩ := mem_filter.mp (paid_sub hx)
    have cap := d.clip h ht pair.1 (d.core h xz) tx
    unfold fives at many
    omega
  refine ⟨sz,by omega,fs,zero,?_,?_,?_,?_,?_⟩
  · intro f s
    obtain ⟨l,m,ne,pair⟩ := card_eq_two.mp (show (D₁.filter fun t => t.card = 7).card = 2 from s)
    have ll : l ∈ D₁.filter fun t => t.card = 7 := by rw [pair]; exact mem_insert_self _ _
    have mm : m ∈ D₁.filter fun t => t.card = 7 := by rw [pair]; exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨ld,ls⟩ := mem_filter.mp ll
    obtain ⟨md,ms⟩ := mem_filter.mp mm
    exact active_one h d (by omega) ld ls md ms ne
  · intro us f s
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (D₁.filter fun t => t.card = 7).card from
      Nat.pos_of_ne_zero (by change sevens D₁ ≠ 0; omega))
    obtain ⟨ld,ls⟩ := mem_filter.mp hl
    exact six_excludes h d e sep eq cold (by omega) ld ls us
  · have point (l) (hl : l ∈ D₁) : marks Z S l ≤ 3 * (if l.card = 7 then 1 else 0) := by
      by_cases s : l.card = 7
      · rw [if_pos s,mul_one]
        exact d.mark_bound h hl s cold
      simp [marks,s]
    have b := sum_le_sum point
    rw [← mul_sum,← card_filter] at b
    exact b
  · have point (l) (hl : l ∈ D₁) :
        360 + 36 * (if l.card = 7 then 1 else 0) ≤
          invoice X Z S D₁ true l +
          126 * (if l.card = 5 then 1 else 0) +
          51 * (if l.card = 6 ∧ 0 < (paid Z S l).card then 1 else 0) := by
      have lo := (d.priv h hl).trans (card_le_card sdiff_subset)
      have hi := h.cap _ (d.lines _ hl)
      simp only [invoice,true_or,if_true]
      split_ifs <;> omega
    have b := sum_le_sum point
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,d.five] at b
    exact b
  · have point (l) (hl : l ∈ D₁) :
        360 + 54 * (if l.card = 7 ∧ 0 < surplus (X \ Z) S l then 1 else 0) ≤
          invoice X Z S D₁ false l +
          126 * (if l.card = 5 then 1 else 0) +
          18 * (if l.card = 7 then 1 else 0) +
          51 * (if l.card = 6 ∧ 0 < (paid Z S l).card then 1 else 0) := by
      have lo := (d.priv h hl).trans (card_le_card sdiff_subset)
      have hi := h.cap _ (d.lines _ hl)
      simp only [invoice,Bool.false_eq_true,false_or]
      split_ifs <;> omega
    have b := sum_le_sum point
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,d.five] at b
    exact b

theorem has_peak (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (eq : Z = D₁.biUnion id ∩ D₂.biUnion id)
    (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (sz : Z.card = 24) {a b : F} {z : Point} (ha : a ∈ D₁) (hb : b ∈ D₁)
    (ne : a ≠ b) (zz : z ∈ Z) (za : z ∈ a) (zb : z ∈ b) :
    ∃ l, IsLine X l ∧ l.card = 7 ∧ (users X S l).card = 11 := by
  by_contra! cold
  have d' := counts h cold d e sep eq
  have e' := counts h cold e d sep.symm (eq.trans (inter_comm _ _))
  have meet : ¬ Disjoint a b := fun no => disjoint_left.mp no za zb
  have bal := balance h d
  have large := d.overlap ha hb ne meet
  have lt : fives D₁ < sevens D₁ := by omega
  have small : spec Z S ≤ 18 := by
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (D₁.filter fun t => t.card = 7).card from
      Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    obtain ⟨ld,ls⟩ := mem_filter.mp hl
    exact (special_at_seven h d e sep eq cold ld ls).1
  have pay := paid_seven h d e sep apart sz ha hb ne zz za zb
  have fork (f : fives D₁ = 2) : 8 * spec Z S + 6 * (∑ l ∈ D₁, marks Z S l) ≤ 155 := by
    have lim := d'.size
    have n : sevens D₁ = 3 := by omega
    exact fork_cost h d e sep eq cold ha hb ne meet (by omega) n
  exact arithmetic d' e' lt small pay fork (total_bill h cold sz d e sep apart)
    (total_bill h cold sz e d sep.symm apart.symm)

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Rate


/- === inlined module: W25EPin === -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X Z l q a b c : F} {S : Point → D} {D₁ D₂ : D} {z : Point}

theorem Pin.private_total (eq : Z = D₁.biUnion id ∩ D₂.biUnion id)
    (d : Carrier X D₁)
    (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) (p : Pin X D₁ S l q) :
    (users (X \ D₂.biUnion id) S l).card + (Z ∩ (q \ (D₁.erase q).biUnion id)).card = 5 := by
  have sub : X \ D₂.biUnion id ⊆ D₁.biUnion id := by
    intro x hx
    by_contra out
    exact disjoint_left.mp apart (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,out⟩) hx
  let T := users (X \ D₂.biUnion id) S l
  let U := Z ∩ (q \ (D₁.erase q).biUnion id)
  have di : Disjoint T U := by
    rw [disjoint_left]
    intro x xt xu
    have xz : x ∈ Z := (mem_inter.mp xu).1
    rw [eq] at xz
    exact (mem_sdiff.mp (mem_filter.mp xt).1).2 (mem_inter.mp xz).2
  have union : T ∪ U = users (D₁.biUnion id) S l := by
    unfold U
    rw [← p.privateEq]
    apply Subset.antisymm
    · exact union_subset (fun _ hx => mem_filter.mpr
        ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩) inter_subset_right
    intro x hx
    by_cases xd : x ∈ D₂.biUnion id
    · exact mem_union_right _ (mem_inter.mpr ⟨by rw [eq];exact mem_inter.mpr ⟨(mem_filter.mp hx).1,xd⟩,hx⟩)
    obtain ⟨xp,xl⟩ := mem_filter.mp hx
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨d.sub xp,xd⟩,xl⟩)
  change T.card + U.card = 5
  rw [← card_union_of_disjoint di,union,p.privateEq,p.privateSize]

theorem exact_rows (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (sz : Z.card = 24)
    (ad : a ∈ D₁) (cd : c ∈ D₁) (ne : a ≠ c) (zz : z ∈ Z) (za : z ∈ a) (zc : z ∈ c) :
    (∀ t ∈ D₁, (Z ∩ t).card = 5) ∧
    (∀ x ∈ Z, (D₁.filter fun t => x ∈ t).card = 1 + if x = z then 1 else 0) := by
  have top (t) (ht : t ∈ D₁) := Rate.cross_small h d e sep ht
  have hit (x) (hx : x ∈ Z) :
      1 + (if x = z then 1 else 0) ≤ (D₁.filter fun t => x ∈ t).card := by
    by_cases yes : x = z
    · subst x
      rw [if_pos rfl]
      exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ad,za⟩,c,mem_filter.mpr ⟨cd,zc⟩,ne⟩
    rw [if_neg yes,add_zero]
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp (d.core h hx)
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,xt⟩⟩
  have cost := sum_le_sum top
  have low := sum_le_sum hit
  have flip : (∑ t ∈ D₁, (Z ∩ t).card) = ∑ x ∈ Z, (D₁.filter fun t => x ∈ t).card := by
    simp only [← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
  have low' := low
  have cost' := cost
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz,sum_ite_eq',if_pos zz] at low'
  rw [sum_const,smul_eq_mul,d.five] at cost'
  refine ⟨?_,?_⟩
  · apply (sum_eq_sum_iff_of_le top).mp
    rw [sum_const,smul_eq_mul,d.five]
    omega
  · intro x hx
    symm
    apply (sum_eq_sum_iff_of_le hit).mp ?_ x hx
    rw [sum_add_distrib,sum_const,smul_eq_mul,sz,sum_ite_eq',if_pos zz]
    omega

theorem Pin.repeat_rows (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (sz : Z.card = 24)
    (eq : Z = D₁.biUnion id ∩ D₂.biUnion id)
    (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (ad : a ∈ D₁) (cd : c ∈ D₁) (ne : a ≠ c) (zz : z ∈ Z) (za : z ∈ a) (zc : z ∈ c)
    (p : Pin X D₁ S l q) :
    (users (X \ D₂.biUnion id) S l).card = (if z ∈ q then 1 else 0) ∧ (z ∈ q ∨ z ∈ l) := by
  obtain ⟨size,unique⟩ := exact_rows h d e sep sz ad cd ne zz za zc
  have val := size q p.qr
  have extra := p.private_total eq d apart
  have own : Z ∩ (q \ (D₁.erase q).biUnion id) = (Z ∩ q).erase z := by
    ext x
    constructor
    · intro hx
      obtain ⟨xz,xo⟩ := mem_inter.mp hx
      obtain ⟨xq,xu⟩ := mem_sdiff.mp xo
      refine mem_erase.mpr ⟨?_,mem_inter.mpr ⟨xz,xq⟩⟩
      intro same
      subst x
      by_cases aq : a = q
      · exact xu (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨by rw [← aq];exact ne.symm,cd⟩,zc⟩)
      exact xu (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨aq,ad⟩,za⟩)
    intro hx
    obtain ⟨xz,xm⟩ := mem_erase.mp hx
    obtain ⟨xZ,xq⟩ := mem_inter.mp xm
    refine mem_inter.mpr ⟨xZ,mem_sdiff.mpr ⟨xq,?_⟩⟩
    intro u
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp u
    have one := unique x xZ
    rw [if_neg xz,add_zero] at one
    have two : 1 < (D₁.filter fun t => x ∈ t).card := one_lt_card.mpr
      ⟨t,mem_filter.mpr ⟨mem_of_mem_erase ht,xt⟩,q,mem_filter.mpr ⟨p.qr,xq⟩,(mem_erase.mp ht).1⟩
    omega
  constructor
  · rw [own] at extra
    by_cases xq : z ∈ q
    · rw [card_erase_of_mem (mem_inter.mpr ⟨zz,xq⟩)] at extra
      rw [if_pos xq]
      omega
    rw [erase_eq_of_notMem (fun m => xq (mem_inter.mp m).2)] at extra
    rw [if_neg xq]
    omega
  by_contra! out
  have aq : a ≠ q := fun u => out.1 (u ▸ za)
  have al : a ≠ l := fun u => out.2 (u ▸ za)
  have cq : c ≠ q := fun u => out.1 (u ▸ zc)
  have prog := (p.other a (mem_erase.mpr ⟨al,mem_erase.mpr ⟨aq,ad⟩⟩)).2
  have inside : z ∈ a \ l := mem_sdiff.mpr ⟨za,out.2⟩
  rw [← prog] at inside
  exact (mem_sdiff.mp inside).2 (mem_biUnion.mpr ⟨c,
    mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨cq,cd⟩⟩,zc⟩)


theorem exact_columns (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (sz : Z.card = 24)
    (ad : a ∈ D₁) (cd : c ∈ D₁) (ne : a ≠ c) (be : b ∈ D₂)
    (za : z ∈ a) (zc : z ∈ c) (zb : z ∈ b) :
    ∀ t ∈ D₂, (Z ∩ t).card + (if t = b then 1 else 0) = 5 := by
  have cap : (Z ∩ b).card ≤ 4 := by
    have sub : Z ∩ b ⊆ (D₁.erase a).biUnion fun t => b ∩ t := by
      intro x hx
      obtain ⟨xz,xb⟩ := mem_inter.mp hx
      obtain ⟨t,td,xt⟩ := mem_biUnion.mp (d.core h xz)
      by_cases same : t = a
      · subst t
        have xz' : x = z := by
          by_contra diff
          have lim := (e.lines _ be).overlap (d.lines _ ad) (fun u => disjoint_left.mp sep ad (u ▸ be))
          exact not_lt_of_ge lim (one_lt_card.mpr ⟨x,mem_inter.mpr ⟨xb,xt⟩,z,mem_inter.mpr ⟨zb,za⟩,diff⟩)
        subst x
        exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨ne.symm,cd⟩,mem_inter.mpr ⟨zb,zc⟩⟩
      exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨same,td⟩,mem_inter.mpr ⟨xb,xt⟩⟩
    have lim := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
      (e.lines _ be).overlap (d.lines _ (mem_of_mem_erase ht))
        (fun u => disjoint_left.mp sep (mem_of_mem_erase ht) (u ▸ be)))
    rw [card_erase_of_mem ad,d.five] at lim
    exact lim
  have sub : Z ⊆ D₂.biUnion fun t => Z ∩ t := by
    intro x hx
    obtain ⟨t,te,xt⟩ := mem_biUnion.mp (e.core h hx)
    exact mem_biUnion.mpr ⟨t,te,mem_inter.mpr ⟨hx,xt⟩⟩
  have low := (card_le_card sub).trans card_biUnion_le
  have top (t) (te : t ∈ D₂) : (Z ∩ t).card + (if t = b then 1 else 0) ≤ 5 := by
    by_cases same : t = b
    · subst t;rw [if_pos rfl];omega
    rw [if_neg same,add_zero]
    exact Rate.cross_small h e d sep.symm te
  apply (sum_eq_sum_iff_of_le top).mp
  apply le_antisymm (sum_le_sum top)
  rw [sum_add_distrib,sum_ite_eq' _ b,if_pos be,sum_const,smul_eq_mul,e.five]
  omega

theorem Pin.repeat_columns (h : Data X Z S) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (sz : Z.card = 24)
    (eq : Z = D₁.biUnion id ∩ D₂.biUnion id)
    (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (ad : a ∈ D₁) (cd : c ∈ D₁) (ne : a ≠ c) (be : b ∈ D₂)
    (za : z ∈ a) (zc : z ∈ c) (zb : z ∈ b)
    (p : Pin X D₂ S l q) :
    (users (X \ D₁.biUnion id) S l).card = (if q = b then 1 else 0) ∧ l ≠ b := by
  have zz : z ∈ Z := by
    rw [eq]
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,ad,za⟩,mem_biUnion.mpr ⟨b,be,zb⟩⟩
  have col := exact_columns h d e sep sz ad cd ne be za zc zb
  have own : Z ∩ (q \ (D₂.erase q).biUnion id) = Z ∩ q := by
    refine Subset.antisymm (inter_subset_inter Subset.rfl sdiff_subset) ?_
    intro x hx
    obtain ⟨xz,xq⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨xz,mem_sdiff.mpr ⟨xq,?_⟩⟩
    intro u
    obtain ⟨m,hm,xm⟩ := mem_biUnion.mp u
    exact Rate.no_second h d e sep sz ad cd ne zz za zc (mem_of_mem_erase hm) p.qr (mem_erase.mp hm).1 xm xq (d.core h xz)
  have extra := p.private_total (eq.trans (inter_comm _ _)) e apart.symm
  rw [own] at extra
  have count := col q p.qr
  refine ⟨by omega,?_⟩
  intro lb
  have low := col l p.lr
  rw [if_pos lb] at low
  have parts : l ⊆ Z ∩ l ∪ l ∩ (X \ D₁.biUnion id) := by
    intro x hx
    by_cases xd : x ∈ D₁.biUnion id
    · rw [eq]
      exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨xd,mem_biUnion.mpr ⟨l,p.lr,hx⟩⟩,hx⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨(e.lines _ p.lr).sub hx,xd⟩⟩)
  have ct := (card_le_card parts).trans (card_union_le ..)
  have hi := (Secants.triples h d).1 l (e.lines _ p.lr)
  have ls := p.ls
  have three := Secants.triple_users h d (d.out_count h) (e.lines _ p.lr) (by omega)
  split_ifs at count <;> omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W27RepeatThrough === -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l a c : F} {R C G : D} {S : Point → D} {z : Point}

/-- A line through a double point of the family loses one possible intersection. -/
theorem double_cross (d : Carrier X R) (hl : IsLine X l) (lr : l ∉ R)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c) (zl : z ∈ l) :
    (l ∩ R.biUnion id).card ≤ 4 := by
  have sub : l ∩ R.biUnion id ⊆ (R.erase a).biUnion fun t => l ∩ t := by
    intro x hx
    obtain ⟨xl,xr⟩ := mem_inter.mp hx
    obtain ⟨t,td,xt⟩ := mem_biUnion.mp xr
    by_cases same : t = a
    · subst t
      have xz : x = z := card_le_one.mp (hl.overlap (d.lines _ ad) (fun u => lr (u ▸ ad)))
        _ (mem_inter.mpr ⟨xl,xt⟩) _ (mem_inter.mpr ⟨zl,za⟩)
      subst x
      exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨ne.symm,cd⟩,mem_inter.mpr ⟨zl,zc⟩⟩
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨same,td⟩,mem_inter.mpr ⟨xl,xt⟩⟩
  have lim := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    hl.overlap (d.lines _ (mem_of_mem_erase ht)) (fun u => lr (u ▸ mem_of_mem_erase ht)))
  rw [card_erase_of_mem ad,d.five] at lim
  exact lim

/-- An external peak through three residual nodes determines three carriers
which together with the peak contain precisely all its non-users. -/
theorem external_cubic (h : Data X Z S) (d : Carrier X R)
    (hl : IsLine X l) (lr : l ∉ R) (ls : l.card = 7) (us : (users X S l).card = 11)
    (three : (l ∩ (X \ R.biUnion id)).card = 3) :
    ∃ G ⊆ R, G.card = 3 ∧ (l ∪ G.biUnion id) = X \ users X S l ∧
      (l ∪ G.biUnion id).card = 25 := by
  have six := d.out_count h
  have num := Secants.triple_users h d six hl three
  have sub : users (X \ R.biUnion id) S l ⊆ (X \ R.biUnion id) \ l := by
    intro y hy
    obtain ⟨yo,yl⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨yo,fun yL => ?_⟩
    have hit : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,yl,yL⟩
    rw [(h.cov y (mem_sdiff.mp yo).1).2.2] at hit
    exact notMem_erase _ _ hit
  have eq := eq_of_subset_of_card_le sub (by rw [card_sdiff,six,three,num])
  obtain ⟨P,deg,van,fac⟩ := eleven_cubic h.gc (fun u p => h.cap _ ⟨u,p,rfl⟩) h.cov hl ls us
  obtain ⟨u,hu⟩ := eqs_exist X
  have dvd : P ∣ lp u R := by
    apply fac
    · have s := partner_product (D := R) (u := u) (fun t ht => (hu t (d.lines t ht)).1)
      exact s.le.trans d.five.le
    intro p hp
    obtain ⟨px,no⟩ := mem_sdiff.mp hp
    apply (hu.zero d.lines px).mpr
    by_contra off
    have yp : p ∈ users (X \ R.biUnion id) S l := by
      rw [eq]
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨px,off⟩,fun pl => no (mem_union_left _ pl)⟩
    exact no (mem_union_right _ (mem_filter.mpr ⟨px,(mem_filter.mp yp).2⟩))
  obtain ⟨G,gs,g,on,_⟩ := hu.split d.lines dvd
  rw [deg] at g
  have hi := h.four (insert l G) (by
    intro t ht
    rcases mem_insert.mp ht with rfl|hm
    · exact hl
    exact d.lines t (gs hm))
    (by rw [card_insert_of_notMem (fun m => lr (gs m)),g])
  rw [biUnion_insert,id_eq] at hi
  have inc : X \ users X S l ⊆ l ∪ G.biUnion id := by
    intro p hp
    obtain ⟨px,nu⟩ := mem_sdiff.mp hp
    by_cases pl : p ∈ l
    · exact mem_union_left _ pl
    exact mem_union_right _ ((on p px).mp (van p
      (mem_sdiff.mpr ⟨px,fun w => (mem_union.mp w).elim pl nu⟩)))
  have cnt : (X \ users X S l).card = 25 := by
    rw [card_sdiff_of_subset (show users X S l ⊆ X from filter_subset _ _),h.gc.1,us]
  have same := eq_of_subset_of_card_le inc (hi.trans cnt.ge)
  exact ⟨G,gs,g,same.symm,by rw [← same,cnt]⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge


/- === inlined module: W28RepeatBase === -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z Y l a c : F} {R C G : D} {S : Point → D} {z : Point}

theorem reduced_cross (zl : z ∈ l) (zy : z ∈ Y) (each : ∀ t ∈ G, (t ∩ Y).card ≤ 5) :
    ((l ∪ G.biUnion id) ∩ Y).card + (G.filter fun t => z ∈ t).card ≤
      (l ∩ Y).card + G.card * 5 := by
  let T := fun t : F => (t ∩ Y).erase z
  have sub : (l ∪ G.biUnion id) ∩ Y ⊆ (l ∩ Y) ∪ G.biUnion T := by
    intro x hx
    obtain ⟨xm,xy⟩ := mem_inter.mp hx
    by_cases xl : x ∈ l
    · exact mem_union_left _ (mem_inter.mpr ⟨xl,xy⟩)
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp ((mem_union.mp xm).resolve_left xl)
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_erase.mpr
      ⟨fun e => xl (e.symm ▸ zl),mem_inter.mpr ⟨xt,xy⟩⟩⟩)
  have b := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le (s := G) (t := T)) _))
  have point (t) (ht : t ∈ G) : (T t).card + (if z ∈ t then 1 else 0) ≤ 5 := by
      unfold T
      by_cases zt : z ∈ t
      · have m : z ∈ t ∩ Y := mem_inter.mpr ⟨zt,zy⟩
        rw [card_erase_of_mem m,if_pos zt]
        have := each t ht
        omega
      rw [if_neg zt,add_zero]
      exact (card_le_card (erase_subset ..)).trans (each t ht)
  have lim := sum_le_sum point
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at lim
  omega

theorem double_must_belong (h : Data X Z S) (d : Carrier X R) (e : Carrier X C)
    (sep : Disjoint R C) (big : Z.card = 24) (zz : z ∈ Z)
    (hl : IsLine X l) (lr : l ∉ R) (gs : G ⊆ R) (g : G.card = 3)
    (full : (l ∪ G.biUnion id).card = 25)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c) (zl : z ∈ l) :
    a ∈ G := by
  by_contra ag
  let H := insert a G
  let T := insert l H
  have hr : H ⊆ R := insert_subset_iff.mpr ⟨ad,gs⟩
  have hc : H.card = 4 := by unfold H; rw [card_insert_of_notMem ag,g]
  have tc : T.card = 5 := by unfold T; rw [card_insert_of_notMem (fun p => lr (hr p)),hc]
  have tl (t) (ht : t ∈ T) : IsLine X t := by
    rcases mem_insert.mp ht with he|hm
    · exact he.symm ▸ hl
    exact d.lines t (hr hm)
  have low : 5 ≤ (a \ (l ∪ G.biUnion id)).card := by
    refine (d.priv h ad).trans (card_le_card ?_)
    intro x hx
    obtain ⟨xa,no⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨xa,fun u => ?_⟩
    rcases mem_union.mp u with xl|xg
    · have eq : x = z := card_le_one.mp (hl.overlap (d.lines _ ad) (fun u => lr (u ▸ ad)))
        _ (mem_inter.mpr ⟨xl,xa⟩) _ (mem_inter.mpr ⟨zl,za⟩)
      subst x
      exact no (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨ne.symm,cd⟩,zc⟩)
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xg
    exact no (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun eq => ag (eq ▸ ht),gs ht⟩,xt⟩)
  have hi := union_lines_capacity h.gc (by omega : T.card ≤ 7) tl
  rw [tc] at hi
  simp only [tri] at hi
  have eq : T.biUnion id = a ∪ (l ∪ G.biUnion id) := by
    simp only [T,H,biUnion_insert,id_eq,union_left_comm]
  have sz : (T.biUnion id).card = 30 := by
    have j := card_union_add_card_inter a (l ∪ G.biUnion id)
    rw [card_sdiff,inter_comm] at low
    rw [← eq] at j
    omega
  have inc := h.core T tl tc sz
  have card : ((l ∪ H.biUnion id) ∩ Z).card = 24 := by
    have join : T.biUnion id = l ∪ H.biUnion id := by unfold T; rw [biUnion_insert,id_eq]
    rw [← join,inter_eq_right.mpr inc,big]
  have cross := reduced_cross (G := H) zl zz (by
    intro t ht
    rw [inter_comm]
    exact Rate.cross_small h d e sep (hr ht))
  have one : 0 < (H.filter fun t => z ∈ t).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_insert_self ..,za⟩⟩
  have lim := (card_le_card (inter_subset_inter (Subset.rfl : l ⊆ l) (d.core h))).trans
    (double_cross d hl lr ad cd ne za zc zl)
  omega

/-- At a double row point, no seven-node line outside both families can have eleven users. -/
theorem double_exterior (h : Data X Z S) (d : Carrier X R) (e : Carrier X C)
    (sep : Disjoint R C) (big : Z.card = 24) (zz : z ∈ Z)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (hl : IsLine X l) (lr : l ∉ R) (lc : l ∉ C) (zl : z ∈ l) (ls : l.card = 7) :
    (users X S l).card ≠ 11 := by
  intro us
  have cut := double_cross d hl lr ad cd ne za zc zl
  have low := card_sdiff_add_card_inter l (R.biUnion id)
  have eq : l ∩ (X \ R.biUnion id) = l \ R.biUnion id := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,hl.sub p.1,p.2⟩⟩
  have cap := (Secants.triples h d).1 l hl
  obtain ⟨G,gs,g,_,full⟩ := external_cubic h d hl lr ls us (by rw [eq] at cap ⊢; omega)
  have ag := double_must_belong h d e sep big zz hl lr gs g full ad cd ne za zc zl
  have cg := double_must_belong h d e sep big zz hl lr gs g full cd ad ne.symm zc za zl
  have two : 1 < (G.filter fun t => z ∈ t).card :=
    one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ag,za⟩,c,mem_filter.mpr ⟨cg,zc⟩,ne⟩
  have cross := reduced_cross (G := G) zl (e.core h zz) (fun t ht =>
    e.cross_le (d.lines t (gs ht)) (disjoint_left.mp sep (gs ht)))
  have top := e.cross_le hl lc
  have inc : (l ∪ G.biUnion id) ∪ C.biUnion id ⊆ X :=
    union_subset (union_subset hl.sub (biUnion_subset.mpr fun _ ht => (d.lines _ (gs ht)).sub)) e.sub
  have hi := card_le_card inc
  have count := card_union_add_card_inter (l ∪ G.biUnion id) (C.biUnion id)
  rw [h.gc.1] at hi
  rw [e.thirty] at count
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l a c : F} {R C : D} {S : Point → D} {z : Point}

/-- The two repeated carriers are the only candidates for a peak passing through z. -/
theorem locate_peak (h : Data X Z S) (d : Carrier X R) (e : Carrier X C)
    (sep : Disjoint R C) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ C.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (hl : IsLine X l) (zl : z ∈ l) (ls : l.card = 7) (us : (users X S l).card = 11) :
    l = a ∨ l = c := by
  by_cases lr : l ∈ R
  · by_contra! diff
    have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
    rw [if_pos rfl] at n
    have m : ({l,a,c} : D) ⊆ R.filter fun t => z ∈ t := by
      exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨lr,zl⟩,
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
    have lb := card_le_card m
    rw [show ({l,a,c} : D).card = 3 from card_eq_three.mpr ⟨l,a,c,diff.1,diff.2,ne,rfl⟩] at lb
    omega
  by_cases lc : l ∈ C
  · obtain ⟨q,p⟩ := pin_exists h e lc ls us
    exact False.elim ((p.repeat_columns h d e sep big eq apart ad cd ne lc za zc zl).2 rfl)
  exact False.elim (double_exterior h d e sep big zz ad cd ne za zc hl lr lc zl ls us)

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Y Z l a b c : F} {R C H : D} {S : Point → D} {z : Point}

theorem pencil_nodes (lines : ∀ t ∈ H, IsLine X t) (through : ∀ t ∈ H, z ∈ t)
    (Y : F) : (∑ t ∈ H, ((t.erase z) ∩ Y).card) ≤ Y.card := by
  let U := fun t : F => t.erase z ∩ Y
  have pair : Set.PairwiseDisjoint (↑H : Set F) U := by
    intro u hu v hv ne
    refine disjoint_left.mpr ?_
    intro y yu yv
    obtain ⟨yz,yu⟩ := mem_erase.mp (mem_inter.mp yu).1
    have yv := (mem_erase.mp (mem_inter.mp yv).1).2
    exact yz (card_le_one.mp ((lines _ hu).overlap (lines _ hv) ne)
      _ (mem_inter.mpr ⟨yu,yv⟩) _ (mem_inter.mpr ⟨through _ hu,through _ hv⟩))
  have inc : H.biUnion U ⊆ Y := biUnion_subset.mpr fun _ _ => inter_subset_right
  have m := card_le_card inc
  rw [card_biUnion pair] at m
  exact m

theorem pencil_cost (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (hl : IsLine X l) (lr : l ∉ R) (zl : z ∈ l) (two : 2 ≤ l.card)
    (cold : l.card = 7 → (users X S l).card ≠ 11) :
    (users Z S l).card ≤ l.card - 1 + 2 * (if l.card = 6 then 1 else 0) := by
  have sub : users Z S l ⊆ users X S l :=
    fun _ hy => mem_filter.mpr ⟨h.sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have lo := card_le_card sub
  have lim := h.lim l hl
  have cap := h.cap _ hl
  by_cases seven : l.card = 7
  · have cut := double_cross d hl lr ad cd ne za zc zl
    have low := card_sdiff_add_card_inter l (R.biUnion id)
    have eq : l ∩ (X \ R.biUnion id) = l \ R.biUnion id := by
      ext x
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,hl.sub p.1,p.2⟩⟩
    have top := (Secants.triples h d).1 l hl
    have three : (l ∩ (X \ R.biUnion id)).card = 3 := by rw [eq] at top ⊢; omega
    have count := Secants.triple_users h d (d.out_count h) hl three
    have sep : Disjoint (users Z S l) (users (X \ R.biUnion id) S l) :=
      disjoint_left.mpr fun _ x y =>
        (mem_sdiff.mp (mem_filter.mp y).1).2 (d.core h (mem_filter.mp x).1)
    have both := card_le_card (union_subset sub (show users (X \ R.biUnion id) S l ⊆ users X S l from
      fun _ y => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp y).1).1,(mem_filter.mp y).2⟩))
    rw [card_union_of_disjoint sep,count] at both
    have ten := no_ten h hl seven
    have no := cold seven
    rw [if_pos seven] at lim
    omega
  by_cases five : l.card = 5
  · rcases (users Z S l).eq_empty_or_nonempty with u|⟨x,hx⟩
    · rw [u,card_empty]; exact Nat.zero_le _
    have := h.lim5 hl five hx
    omega
  by_cases three : l.card = 3
  · have := smallThree h hl three
    omega
  split_ifs at lim ⊢ <;> omega

theorem pencil_sixes (d : Carrier X R) (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c)
    (za : z ∈ a) (zc : z ∈ c) (through : ∀ t ∈ H, z ∈ t)
    (lines : ∀ t ∈ H, IsLine X t) (outside : ∀ t ∈ H, t ∉ R)
    (zb : z ∈ b) (bl : IsLine X b) (br : b ∉ R) (bh : b ∉ H) :
    2 * (H.filter fun t => t.card = 6).card + b.card ≤ (X \ R.biUnion id).card + 4 := by
  let A := H.filter fun t => t.card = 6
  let Y := X \ R.biUnion id
  have la (t) (ht : t ∈ insert b A) : IsLine X t := by
    rcases mem_insert.mp ht with he|ha
    · exact he.symm ▸ bl
    exact lines _ (mem_filter.mp ha).1
  have ta (t) (ht : t ∈ insert b A) : z ∈ t := by
    rcases mem_insert.mp ht with he|ha
    · exact he.symm ▸ zb
    exact through _ (mem_filter.mp ha).1
  have lower (t) (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t) :
      t.card ≤ (t.erase z ∩ Y).card + 4 := by
    have inc : t \ R.biUnion id ⊆ t.erase z ∩ Y := by
      intro x hx
      obtain ⟨xt,out⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => out (mem_biUnion.mpr
        ⟨a,ad,e.symm ▸ za⟩),xt⟩,mem_sdiff.mpr ⟨tl.sub xt,out⟩⟩
    have low := card_le_card inc
    have hi := double_cross d tl tr ad cd ne za zc zt
    have eq := card_sdiff_add_card_inter t (R.biUnion id)
    omega
  have point (t) (ht : t ∈ A) : 2 ≤ (t.erase z ∩ Y).card := by
    obtain ⟨th,sz⟩ := mem_filter.mp ht
    have := lower t (lines _ th) (outside _ th) (through _ th)
    omega
  have sum := sum_le_sum point
  rw [sum_const,smul_eq_mul] at sum
  have pay := pencil_nodes la ta Y
  rw [sum_insert (fun h => bh (mem_filter.mp h).1)] at pay
  change (b.erase z ∩ Y).card + ∑ t ∈ A, (t.erase z ∩ Y).card ≤ Y.card at pay
  have bd := lower b bl br zb
  change 2 * A.card + b.card ≤ Y.card + 4
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l a b c : F} {R C H : D} {S : Point → D} {z x : Point}

theorem pencil_min (h : Data X Z S) (hx : x ∈ X) (lx : l ∈ S x) : 2 ≤ l.card := by
  obtain ⟨sc,sl,cov⟩ := h.cov x hx
  have ec : ((S x).erase l).card = 6 := by rw [card_erase_of_mem lx,sc]
  have cap := union_lines_capacity h.gc (by omega : ((S x).erase l).card ≤ 7)
    (fun t ht => sl t (mem_of_mem_erase ht))
  rw [ec] at cap
  simp only [tri] at cap
  have b := card_union_le (id l) (((S x).erase l).biUnion id)
  rw [← biUnion_insert,insert_erase lx,cov,card_erase_of_mem hx,h.gc.1,id_eq] at b
  omega

theorem pencil_six_carrier (h : Data X Z S) (d : Carrier X R) (ad : a ∈ R) (sz : a.card = 6) :
    (users Z S a).card ≤ 1 := by
  have sub : users Z S a ⊆ users (R.biUnion id) S a := fun _ hy =>
    mem_filter.mpr ⟨d.core h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have n := card_le_card sub
  have higher := d.users_inside h ad
  have lim := h.lim a (d.lines _ ad)
  simp [sz] at lim
  omega

theorem pencil_total (h : Data X Z S) (d : Carrier X R) (e : Carrier X C)
    (sep : Disjoint R C) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ C.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ C) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y) :
    (23 + a.card + c.card + b.card ≤ 38 + (users Z S a).card + (users Z S c).card +
      2 * ((10 - b.card) / 2)) ∧
    (a.card = 6 → c.card = 6 → b.card = 7 →
      (users Z S a).card = 1 ∧ (users Z S c).card = 1 ∧
      ∃ t, IsLine X t ∧ z ∈ t ∧ t ∉ R ∧ t ∉ C ∧ t.card = 6 ∧ (users Z S t).card = 7) := by
  let M := (Z.erase z).biUnion S
  let T := M.filter fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b
  have data (t) (ht : t ∈ T) : IsLine X t ∧ 2 ≤ t.card := by
    obtain ⟨y,hy,ty⟩ := mem_biUnion.mp (mem_filter.mp ht).1
    have yx := h.sub (mem_of_mem_erase hy)
    exact ⟨(h.cov y yx).2.1 _ ty,pencil_min h yx ty⟩
  have lines (t) (ht : t ∈ T) := (data t ht).1
  have through (t) (ht : t ∈ T) := (mem_filter.mp ht).2.1
  have outside (t) (ht : t ∈ T) : t ∉ R := by
    intro tr
    obtain ⟨_,zt,ta,tc,_⟩ := mem_filter.mp ht
    have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
    rw [if_pos rfl] at n
    have sub : ({t,a,c} : D) ⊆ R.filter fun m => z ∈ m :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨tr,zt⟩,insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
    have lb := card_le_card sub
    rw [show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ne,rfl⟩] at lb
    omega
  have bh : b ∉ T := fun m => (mem_filter.mp m).2.2.2.2 rfl
  have br := disjoint_left.mp sep.symm be
  have six := pencil_sixes d ad cd ne za zc through lines outside zb (e.lines b be) br bh
  rw [d.out_count h] at six
  have charge (t) (ht : t ∈ T) : (users Z S t).card ≤ t.card - 1 +
      2 * (if t.card = 6 then 1 else 0) := by
    apply pencil_cost h d ad cd ne za zc (lines t ht) (outside t ht) (through t ht) (data t ht).2
    intro seven us
    rcases locate_peak h d e sep big zz eq apart ad cd ne za zc (lines t ht) (through t ht) seven us with u|u
    · exact (mem_filter.mp ht).2.2.1 u
    · exact (mem_filter.mp ht).2.2.2.1 u
  have used := sum_le_sum charge
  rw [sum_add_distrib,← mul_sum,← card_filter] at used
  have sub : Z.erase z ⊆ (users Z S a ∪ users Z S c) ∪ T.biUnion (users Z S) := by
    intro y hy
    obtain ⟨yz,yy⟩ := mem_erase.mp hy
    have hit : z ∈ (S y).biUnion id := by
      rw [(h.cov y (h.sub yy)).2.2]
      exact mem_erase.mpr ⟨yz.symm,h.sub zz⟩
    obtain ⟨t,ty,zt⟩ := mem_biUnion.mp hit
    by_cases ta : t = a
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨yy,ta ▸ ty⟩))
    by_cases tc : t = c
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yy,tc ▸ ty⟩))
    have tb : t ≠ b := fun u => off _ hy (u ▸ ty)
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨y,hy,ty⟩,zt,ta,tc,tb⟩,mem_filter.mpr ⟨yy,ty⟩⟩)
  have demand := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_biUnion_le))
  rw [card_erase_of_mem zz,big] at demand
  let U := insert a (insert c (insert b T))
  have info (t) (ht : t ∈ U) : IsLine X t ∧ z ∈ t := by
    simp only [U,mem_insert] at ht
    rcases ht with rfl|rfl|rfl|ht
    · exact ⟨d.lines _ ad,za⟩
    · exact ⟨d.lines _ cd,zc⟩
    · exact ⟨e.lines _ be,zb⟩
    exact ⟨lines _ ht,through _ ht⟩
  have total := pencil_nodes (H := U) (fun t ht => (info t ht).1) (fun t ht => (info t ht).2) (X.erase z)
  have point (t) (ht : t ∈ U) : (t.erase z ∩ X.erase z).card = t.card - 1 := by
    have inc : t.erase z ⊆ X.erase z := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,(info t ht).1.sub (mem_of_mem_erase hy)⟩
    rw [inter_eq_left.mpr inc,card_erase_of_mem (info t ht).2]
  have ca : c ∉ insert b T := by
    intro m
    exact (mem_insert.mp m).elim (fun u => br (u ▸ cd)) (fun u => (mem_filter.mp u).2.2.2.1 rfl)
  have aa : a ∉ insert c (insert b T) := by
    intro m
    have u := (mem_insert.mp m).resolve_left ne
    exact (mem_insert.mp u).elim (fun v => br (v ▸ ad)) (fun v => (mem_filter.mp v).2.2.1 rfl)
  rw [sum_congr rfl point,card_erase_of_mem (h.sub zz),h.gc.1] at total
  unfold U at total
  rw [sum_insert aa,sum_insert ca,sum_insert bh] at total
  constructor
  · omega
  intro sa sc sb
  have ua := pencil_six_carrier h d ad sa
  have uc := pencil_six_carrier h d cd sc
  have one : (T.filter fun t => t.card = 6).card = 1 := by omega
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (T.filter fun t => t.card = 6).card by omega)
  obtain ⟨tt,sixT⟩ := mem_filter.mp ht
  have tight : (∑ t ∈ T, (users Z S t).card) =
      ∑ t ∈ T, (t.card - 1 + 2 * (if t.card = 6 then 1 else 0)) := by
    rw [sum_add_distrib,← mul_sum,← card_filter]
    omega
  have counts := (sum_eq_sum_iff_of_le charge).mp tight t tt
  rw [if_pos sixT,sixT] at counts
  have cnt : (users Z S t).card = 7 := counts
  refine ⟨by omega,by omega,t,lines _ tt,through _ tt,outside _ tt,?_,sixT,cnt⟩
  intro tc
  have lim := pencil_six_carrier h e tc sixT
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge


namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l a b c n p : F} {R : D} {S : Point → D} {x y z w : Point}
  {u : F → Equation} {P Q : Curve}

/- Local versions of the normalisation lemmas from W25AResidue and W25ACI.
The earlier bundle and W25EPin have incompatible import graphs. -/
theorem extend_line {e : Equation} (pr : proper e) (L : F) :
    ∃ y : Point, y ∉ L ∧ through e y := by
  rcases pr with a | b
  · obtain ⟨v,hv⟩ := (L.image Prod.snd).exists_notMem
    refine ⟨((-(e.2.1*v+e.2.2))/e.1,v),fun p => hv (mem_image.mpr ⟨_,p,rfl⟩),?_⟩
    unfold through
    dsimp
    field_simp
    ring
  obtain ⟨v,hv⟩ := (L.image Prod.fst).exists_notMem
  refine ⟨(v,(-(e.1*v+e.2.2))/e.2.1),fun p => hv (mem_image.mpr ⟨_,p,rfl⟩),?_⟩
  unfold through
  dsimp
  field_simp
  ring

theorem canon_residue (hu : Eqs X u) (nl : IsLine X q)
    (dp : P.totalDegree ≤ q.card) (dq : Q.totalDegree ≤ q.card)
    (vp : ∀ z ∈ q, valAt z P = 0) (vq : ∀ z ∈ q, valAt z Q = 0)
    (np : ¬form (u q) ∣ P) :
    ∃ c : ℝ, form (u q) ∣ Q - C c * P := by
  have pr := (hu q nl).1
  obtain ⟨y,yn,on⟩ := extend_line pr q
  have allon (z) (hz : z ∈ insert y q) : through (u q) z := by
    rcases mem_insert.mp hz with rfl | zz
    · exact on
    exact (form_through ..).mp ((hu.mem nl (nl.sub zz)).mpr zz)
  have size : q.card < (insert y q).card := by rw [card_insert_of_notMem yn];omega
  have n : valAt y P ≠ 0 := by
    intro bad
    apply np
    refine line_dvd_zeros pr dp size allon ?_
    intro z hz
    rcases mem_insert.mp hz with rfl | zz
    · exact bad
    exact vp _ zz
  refine ⟨valAt y Q / valAt y P,line_dvd_zeros pr
    ((totalDegree_sub ..).trans (max_le dq ((totalDegree_mul ..).trans (by simpa using dp))))
      size allon ?_⟩
  intro z hz
  rw [map_sub,map_mul,show valAt z (C (valAt y Q / valAt y P)) = valAt y Q / valAt y P by simp [valAt]]
  rcases mem_insert.mp hz with rfl | zz
  · rw [div_mul_cancel₀ _ n,sub_self]
  rw [vq _ zz,vp _ zz,mul_zero,sub_self]

theorem erase_norm (h : Data X Z S) (hu : Eqs X u) (ww : w ∈ X)
    (nl : IsLine X n) (ns : n.card = 6) (nw : n ∉ S w)
    (lw : l ∈ S w) (hit : n ⊆ ((S w).erase l).biUnion id) :
    let P := lp u ((S w).erase l)
    P.totalDegree ≤ n.card ∧ (∀ z ∈ n, valAt z P = 0) ∧ ¬ form (u n) ∣ P := by
  have lines : ∀ t ∈ (S w).erase l, IsLine X t := fun t ht =>
    (h.cov w ww).2.1 t (mem_of_mem_erase ht)
  refine ⟨?_,fun z zn => (hu.zero lines (nl.sub zn)).mpr (hit zn),?_⟩
  · have d := partner_product (D:=(S w).erase l) (u:=u) (fun t ht => (hu _ (lines _ ht)).1)
    exact d.le.trans (by rw [card_erase_of_mem lw,(h.cov _ ww).1,ns])
  exact fun d => nw (mem_of_mem_erase (hu.dvd lines nl d))

theorem divide_through (hu : Eqs X u) (nl : IsLine X n)
    {d : ℕ} (deg : P.totalDegree ≤ d+1)
    (dv : form (u n) ∣ P) : ∃ V : Curve, P = form (u n) * V ∧ V.totalDegree ≤ d := by
  obtain ⟨V,hV⟩ := dv
  refine ⟨V,hV,?_⟩
  by_cases nz : V = 0
  · simp [nz]
  have pr := (hu _ nl).1
  rw [hV,totalDegree_mul_of_isDomain (form_ne_zero pr) nz,form_deg pr] at deg
  omega

theorem two_omissions (hu : Eqs X u)
    (nl : IsLine X n) (al : IsLine X a) (bl : IsLine X b)
    (ns : n.card = 6) (asix : a.card = 6)
    (na : Disjoint n a) (nb : Disjoint n b) (ab : Disjoint a b)
    (dp : P.totalDegree ≤ 6) (dq : Q.totalDegree ≤ 6)
    (vp : ∀ z ∈ n ∪ a, valAt z P = 0)
    (vq : ∀ z ∈ n ∪ a, valAt z Q = 0) (np : ¬form (u n) ∣ P)
    (bs : b.card = 7) (xb : x ∈ b) (yb : y ∈ b) (xy : x ≠ y)
    (px : ∀ z ∈ b, z ≠ x → valAt z P = 0)
    (qy : ∀ z ∈ b, z ≠ y → valAt z Q = 0) :
    valAt y Q = 0 := by
  obtain ⟨c,hc⟩ := canon_residue hu nl (P:=P) (Q:=Q) (ns.symm ▸ dp) (ns.symm ▸ dq)
    (fun _ zn => vp _ (mem_union_left _ zn))
    (fun _ zn => vq _ (mem_union_left _ zn)) np
  let F' := Q - C c * P
  have d : F'.totalDegree ≤ 6 := (totalDegree_sub ..).trans
    (max_le dq ((totalDegree_mul ..).trans (by simpa using dp)))
  obtain ⟨G,hG,dG⟩ := divide_through hu nl (d:=5) d hc
  have ga : form (u a) ∣ G := by
    apply line_dvd_zeros (hu _ al).1 dG (R:=a) (by omega)
      (fun p pa => (form_through ..).mp ((hu.mem al (al.sub pa)).mpr pa))
    intro z za
    have zero := congrArg (valAt z) hG
    unfold F' at zero
    rw [map_sub,map_mul,map_mul,vp _ (mem_union_right _ za),
      vq _ (mem_union_right _ za),mul_zero,sub_zero] at zero
    exact (mul_eq_zero.mp zero.symm).resolve_left (mt (hu.mem nl (al.sub za)).mp (disjoint_left.mp na.symm za))
  obtain ⟨H,hH,dH⟩ := divide_through hu al (d:=4) dG ga
  have half : 4 < ((b.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,yb⟩),card_erase_of_mem xb,bs]
    decide
  have gb : form (u b) ∣ H := by
    apply line_dvd_zeros (hu _ bl).1 dH half
      (fun p hp => (form_through ..).mp ((hu.mem bl (bl.sub (mem_of_mem_erase
        (mem_of_mem_erase hp)))).mpr (mem_of_mem_erase (mem_of_mem_erase hp))))
    intro z hz
    obtain ⟨zy,zx'⟩ := mem_erase.mp hz
    obtain ⟨zx,zb⟩ := mem_erase.mp zx'
    have zero := congrArg (valAt z) hG
    unfold F' at zero
    rw [hH,map_sub,map_mul,map_mul,map_mul,px z zb zx,qy z zb zy,mul_zero,sub_zero] at zero
    have aux := (mul_eq_zero.mp zero.symm).resolve_left (mt (hu.mem nl (bl.sub zb)).mp (disjoint_left.mp nb.symm zb))
    exact (mul_eq_zero.mp aux).resolve_left (mt (hu.mem al (bl.sub zb)).mp (disjoint_left.mp ab.symm zb))
  obtain ⟨V,hV⟩ := gb
  have zero := congrArg (valAt y) hG
  unfold F' at zero
  simp only [hH,hV,map_sub,map_mul,(hu.mem bl (bl.sub yb)).mpr yb,px y yb xy.symm,
    zero_mul,mul_zero,sub_zero] at zero
  exact zero

theorem erase_cover (h : Data X Z S) (hx : x ∈ X) (tl : IsLine X l)
    (al : Disjoint a l) :
    ∀ v ∈ l, v ≠ x → v ∈ ((S x).erase a).biUnion id := by
  intro v vl vx
  have cov : v ∈ (S x).biUnion id := by
    rw [(h.cov _ hx).2.2]
    exact mem_erase.mpr ⟨vx,tl.sub vl⟩
  obtain ⟨t,ht,vt⟩ := mem_biUnion.mp cov
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr
    ⟨fun e => disjoint_left.mp al (e ▸ (show v ∈ t from vt)) vl,ht⟩,vt⟩

theorem stripped (h : Data X Z S) (d : Carrier X R) (hu : Eqs X u)
    (aR : a ∈ R) (sa : a.card = 6) (ax : a ∈ S x) (xp : x ∈ p)
    (pR : p ∈ R) (nR : n ∈ R) (mR : m ∈ R) (sn : n.card = 6)
    (an : Disjoint a n) (am : Disjoint a m) (ap : Disjoint a p)
    (np : Disjoint n p) (mp : Disjoint m p) :
    let G := lp u ((S x).erase a)
    G.totalDegree ≤ 6 ∧ (∀ v ∈ n ∪ m, valAt v G = 0) ∧ ¬form (u n) ∣ G ∧
      (∀ v ∈ p, v ≠ x → valAt v G = 0) ∧ valAt x G ≠ 0 := by
  have hx := (d.lines _ pR).sub xp
  have nn : n ∉ S x := by
    intro nx
    have mem : n ∈ S x ∩ R := mem_inter.mpr ⟨nx,nR⟩
    rw [six_alone h d (mem_biUnion.mpr ⟨p,pR,xp⟩) aR sa ax,mem_singleton] at mem
    have e := an
    rw [← mem] at e
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < n.card by omega)
    exact disjoint_left.mp e hv hv
  have lines (t) (ht : t ∈ (S x).erase a) := (h.cov _ hx).2.1 _ (mem_of_mem_erase ht)
  have inc : n ⊆ ((S x).erase a).biUnion id := fun v hv =>
    erase_cover h hx (d.lines _ nR) an v hv (fun e => disjoint_left.mp np (e ▸ hv) xp)
  obtain ⟨deg,vn,nd⟩ := erase_norm h hu hx (d.lines _ nR) sn nn ax inc
  rw [sn] at deg
  refine ⟨deg,?_,nd,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with hit|hit
    · exact vn _ hit
    exact (hu.zero lines ((d.lines _ mR).sub hit)).mpr (erase_cover h hx (d.lines _ mR) am v hit
      (fun e => disjoint_left.mp mp (e ▸ hit) xp))
  · intro v vp vx
    exact (hu.zero lines ((d.lines _ pR).sub vp)).mpr (erase_cover h hx (d.lines _ pR) ap v vp vx)
  intro bad
  have hit := biUnion_subset_biUnion_of_subset_left id (erase_subset a (S x)) ((hu.zero lines hx).mp bad)
  rw [(h.cov _ hx).2.2] at hit
  exact notMem_erase _ _ hit

theorem far (h : Data X Z S) (d : Carrier X R) (ar : a ∈ R) (cr : c ∈ R)
    (ne : a ≠ c) (sa : a.card = 6) (za : z ∈ a) (zc : z ∈ c)
    (qr : q ∈ R) (qa : q ≠ a) (zq : z ∉ q) : Disjoint a q := by
  have lo := d.priv h ar
  rw [card_sdiff,inter_comm] at lo
  have lim : (a ∩ (R.erase a).biUnion id).card ≤ 1 := by omega
  apply disjoint_left.mpr
  intro v va vq
  have vz : v = z := card_le_one.mp lim _
    (mem_inter.mpr ⟨va,mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨qa,qr⟩,vq⟩⟩) _
    (mem_inter.mpr ⟨za,mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨ne.symm,cr⟩,zc⟩⟩)
  exact zq (vz ▸ vq)


/-- If the two repeated rows both have size six, at most one has a common user. -/
theorem no_two_users (h : Data X Z S) (d : Carrier X R)
    (ar : a ∈ R) (cr : c ∈ R) (ne : a ≠ c)
    (za : z ∈ a) (zc : z ∈ c) (sa : a.card = 6) (sc : c.card = 6)
    (unique : (R.filter fun v => z ∈ v).card = 2)
    (xu : x ∈ users Z S a) (yu : y ∈ users Z S c) : False := by
  obtain ⟨xz,ax⟩ := mem_filter.mp xu
  obtain ⟨yz,cy⟩ := mem_filter.mp yu
  have xy : x ≠ y := by
    intro same
    subst y
    have mem : c ∈ S x ∩ R := mem_inter.mpr ⟨cy,cr⟩
    rw [six_alone h d (d.core h xz) ar sa ax,mem_singleton] at mem
    exact ne mem.symm
  let U := (R.erase a).erase c
  have cc : c ∈ R.erase a := mem_erase.mpr ⟨ne.symm,cr⟩
  have uc : U.card = 3 := by unfold U; rw [card_erase_of_mem cc,card_erase_of_mem ar,d.five]
  have sub (t) (ht : t ∈ U) : t ∈ R := mem_of_mem_erase (mem_of_mem_erase ht)
  have tc (t) (ht : t ∈ U) : t ≠ c := (mem_erase.mp ht).1
  have ta (t) (ht : t ∈ U) : t ≠ a := (mem_erase.mp (mem_of_mem_erase ht)).1
  have outside (t) (ht : t ∈ U) : z ∉ t := by
    intro zt
    have s : ({t,a,c} : D) ⊆ R.filter fun v => z ∈ v :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨sub _ ht,zt⟩,insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨ar,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cr,zc⟩)⟩⟩
    have n := card_le_card s
    rw [show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta _ ht,tc _ ht,ne,rfl⟩] at n
    omega
  have da (t) (ht : t ∈ U) := far h d ar cr ne sa za zc (sub t ht) (ta t ht) (outside t ht)
  have dc (t) (ht : t ∈ U) := far h d cr ar ne.symm sc zc za (sub t ht) (tc t ht) (outside t ht)
  have meet : ¬Disjoint a c := fun ds => disjoint_left.mp ds za zc
  have total := Rate.overlap_cost ar cr ne meet
  rw [d.thirty] at total
  have sum : (∑ t ∈ R, t.card) = 12 + ∑ t ∈ U, t.card := by
    rw [← add_sum_erase R (fun t => t.card) ar,← add_sum_erase _ (fun t => t.card) cc,sa,sc]
    unfold U
    omega
  have cap (t) (ht : t ∈ U) := h.cap _ (d.lines _ (sub t ht))
  obtain ⟨p,pu,ps⟩ : ∃ p ∈ U, p.card = 7 := by
    by_contra! no
    have small (t) (ht : t ∈ U) : t.card ≤ 6 := by have := cap _ ht; have := no _ ht; omega
    have low := sum_le_sum small
    rw [sum_const,smul_eq_mul,uc] at low
    omega
  have both (t) (ht : t ∈ U) (st : t.card = 7) : x ∈ t ∧ y ∈ t :=
    ⟨six_seven_hit h d (d.core h xz) ar sa ax (sub _ ht) st (da _ ht),
      six_seven_hit h d (d.core h yz) cr sc cy (sub _ ht) st (dc _ ht)⟩
  obtain ⟨xp,yp⟩ := both _ pu ps
  have minor (t) (ht : t ∈ U.erase p) : t.card ≤ 6 := by
    obtain ⟨tp,tu⟩ := mem_erase.mp ht
    by_contra! big
    obtain ⟨xt,yt⟩ := both t tu (le_antisymm (cap t tu) big)
    exact xy (card_le_one.mp ((d.lines _ (sub _ tu)).overlap (d.lines _ (sub _ pu)) tp)
      _ (mem_inter.mpr ⟨xt,xp⟩) _ (mem_inter.mpr ⟨yt,yp⟩))
  have lc : (U.erase p).card = 2 := by rw [card_erase_of_mem pu,uc]
  have bound := sum_le_sum minor
  rw [sum_const,smul_eq_mul,lc] at bound
  rw [← add_sum_erase U (fun t => t.card) pu,ps] at sum
  have tight := (sum_eq_sum_iff_of_le minor).mp (by rw [sum_const,smul_eq_mul,lc]; omega)
  have small : (∑ t ∈ R, t.card) ≤ 31 := by omega
  obtain ⟨n,m,nm,pair⟩ := card_eq_two.mp lc
  have nu' : n ∈ U.erase p := by rw [pair];simp
  have mu' : m ∈ U.erase p := by rw [pair];simp
  have nu := mem_of_mem_erase nu'
  have mu := mem_of_mem_erase mu'
  have pairwise (v) (hv : v ∈ U) (w) (hw : w ∈ U) (vw : v ≠ w) :=
    Rate.erase_apart d small ar cr ne meet (sub _ hv) (ta _ hv) (sub _ hw) (ta _ hw) vw
  have np := pairwise _ nu _ pu (mem_erase.mp nu').1
  have mp := pairwise _ mu _ pu (mem_erase.mp mu').1
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨dp,vp,nd,px,_⟩ := stripped h d hu ar sa ax xp (sub _ pu) (sub _ nu) (sub _ mu)
    (tight _ nu') (da _ nu) (da _ mu) (da _ pu) np mp
  obtain ⟨dq,vq,_,qy,nz⟩ := stripped h d hu cr sc cy yp (sub _ pu) (sub _ nu) (sub _ mu)
    (tight _ nu') (dc _ nu) (dc _ mu) (dc _ pu) np mp
  exact nz (two_omissions hu (d.lines _ (sub _ nu)) (d.lines _ (sub _ mu)) (d.lines _ (sub _ pu))
    (tight _ nu') (tight _ mu') (pairwise _ nu _ mu nm) np mp dp dq vp vq nd ps xp yp xy px qy)

theorem exclude_667 {E : D} (h : Data X Z S) (d : Carrier X R) (e : Carrier X E)
    (sep : Disjoint R E) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ E.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ E.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ E) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y)
    (sa : a.card = 6) (sc : c.card = 6) (sb : b.card = 7) : False := by
  obtain ⟨ua,uc,_⟩ := (pencil_total h d e sep big zz eq apart ad cd ne za zc be zb off).2 sa sc sb
  have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
  rw [if_pos rfl] at n
  obtain ⟨x,xu⟩ := card_pos.mp (show 0 < (users Z S a).card by omega)
  obtain ⟨y,yu⟩ := card_pos.mp (show 0 < (users Z S c).card by omega)
  exact no_two_users h d ad cd ne za zc sa sc n xu yu


end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


/- === inlined module: W28RepeatMain === -/

/- Rank -/

/- The rank-one and tangent lemmas from W24ABase, lines 625–1132,
specialised to the W17FamBase import graph used by W25EPin.
W17FamBase already supplies line_separates_two. -/
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem pair_curve {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q : Point} (hp : p ∈ Y) (hq : q ∈ Y) (ne : q ≠ p)
    (hu : ¬ CanSep d Y q) :
    ∃ T : Curve, T.totalDegree ≤ d ∧ valAt p T ≠ 0 ∧
      ∀ z ∈ Y, z ≠ p → z ≠ q → valAt z T = 0 := by
  have hsize : ((Y.erase p).erase q).card < (d+2)*(d+1)/2 := by
    have qq := mem_erase.mpr ⟨ne,hq⟩
    have pos := card_pos.mpr ⟨q,qq⟩
    rw [card_erase_of_mem hp] at pos
    rw [card_erase_of_mem qq, card_erase_of_mem hp]
    omega
  obtain ⟨T, hn, hd, hz⟩ := small_vanishing d _ hsize
  have zT (z : Point) (hzy : z ∈ Y) (np : z ≠ p) (nq : z ≠ q) : valAt z T = 0 :=
    hz z (mem_erase.mpr ⟨nq,mem_erase.mpr ⟨np,hzy⟩⟩)
  refine ⟨T,hd,?_,zT⟩
  intro ep
  have eq : valAt q T = 0 := by
    by_contra eq
    apply hu
    refine ⟨T,hd,eq,?_⟩
    intro z hzy nq
    by_cases np : z = p
    · subst z; exact ep
    exact zT z hzy np nq
  apply mul_ne_zero nf hn
  apply vanishing_zero h
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left hd _).trans df)
  intro z hzx
  rw [map_mul]
  by_cases e : valAt z F = 0
  · rw [e,zero_mul]
  apply mul_eq_zero_of_right
  by_cases np : z = p
  · subst z; exact ep
  by_cases nq : z = q
  · subst z; exact eq
  exact zT z ((hy z).mpr ⟨hzx,e⟩) np nq
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem divisor_of_pair {X : Finset Point} {n : ℕ} {Z A B G : Curve} {p q : Point}
    (h : IsGC n X) (ha : Separates n X p A) (hb : Separates n X q B)
    (da : Z ∣ A) (db : Z ∣ B) (dg : G.totalDegree ≤ n)
    (zg : ∀ y ∈ X, y ≠ p → y ≠ q → valAt y G = 0) :
    Z ∣ G := by
  let c := valAt p G / valAt p A
  have dg' : (G - C c * A).totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le dg ?_)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have nb : B ≠ 0 := fun e => hb.2.1 (by rw [e,map_zero])
  have zz : ∀ y ∈ X, y ≠ q → valAt y (G - C c * A) = 0 := by
    intro y hy nq
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases np : y = p
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [zg y hy np nq, ha.2.2 y hy np, mul_zero, sub_self]
  have dvd := db.trans (gc_separator_multiple h dg' hb.1 nb zz hb.2.2)
  have plus := dvd_add dvd (dvd_mul_of_dvd_right da (C c))
  rwa [sub_add_cancel] at plus
private theorem lin_prime {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext i; simpa [z] using ha i
  simp [e] at h
theorem common_linear_factor {X Y : Finset Point} {n d : ℕ} {F Z : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1) (dz : Z.totalDegree = 1)
    (common : ∀ x ∈ Y, ¬ CanSep d Y x → ∃ A, Separates n X x A ∧ Z ∣ A) :
    Z ∣ F := by
  by_contra nd
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := d) (by omega)
  obtain ⟨q,hq,ne,nq,_⟩ := second_nonuser hp np (G := 1) (by simp) (by simp)
  obtain ⟨A,hA,dA⟩ := common p hp np
  obtain ⟨B,hB,dB⟩ := common q hq nq
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne nq
  have dft : (F*T).totalDegree ≤ n :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
  have zft (y : Point) (yx : y ∈ X) (np' : y ≠ p) (nq' : y ≠ q) :
      valAt y (F*T) = 0 := by
    rw [map_mul]
    by_cases e : valAt y F = 0
    · rw [e,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,e⟩) np' nq',mul_zero]
  have div := divisor_of_pair h hA hB dA dB dft zft
  obtain ⟨U,rfl⟩ := ((lin_prime dz).dvd_mul.mp div).resolve_left nd
  have nz : Z*U ≠ 0 := fun e => nt (by rw [e,map_zero])
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),dz] at dt
  obtain ⟨L,dl,ql,pl⟩ := line_separates_two ne
  have deg : (L*U).totalDegree ≤ d := (totalDegree_mul ..).trans
    ((Nat.add_le_add_right dl _).trans dt)
  rw [map_mul] at nt
  have pn : valAt p (L*U) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero pl (right_ne_zero_of_mul nt)
  obtain ⟨r,hr,rp,nr,rl⟩ := second_nonuser hp np deg pn
  have rq : r ≠ q := by
    rintro rfl
    exact rl (by rw [map_mul,ql,zero_mul])
  obtain ⟨D,hD,dD⟩ := common r hr nr
  have ez := zt r hr rp rq
  rw [map_mul] at ez rl
  have zr := (mul_eq_zero.mp ez).resolve_right (right_ne_zero_of_mul rl)
  have zD := map_dvd (valAt r) dD
  rw [zr, zero_dvd_iff] at zD
  exact hD.2.1 zD
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def jet (u : Equation) (z : Point) (P : Curve) : ℝ :=
  u.2.1 * valAt z (pderiv 0 P) - u.1 * valAt z (pderiv 1 P)
theorem jet_mul (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P*Q) = jet u z P * valAt z Q + valAt z P * jet u z Q := by
  unfold jet
  simp only [pderiv_mul,map_add,map_mul]
  ring
theorem jet_sub (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P-Q) = jet u z P - jet u z Q := by
  unfold jet
  simp only [map_sub]
  ring
theorem jet_form (u v : Equation) (z : Point) :
    jet u z (form v) = u.2.1 * v.1 - u.1 * v.2.1 := by
  simp [jet,form,pderiv_X,valAt]
theorem jet_scalar (u : Equation) (z : Point) (c : ℝ) (P : Curve) :
    jet u z (C c * P) = c * jet u z P := by
  simp only [jet,pderiv_C_mul,map_mul,show valAt z (C c) = c by simp [valAt]]
  ring
theorem line_dvd_form {u v : Equation} {z : Point}
    (hg : proper u) (hu : through u z) (hv : through v z)
    (hd : u.2.1 * v.1 - u.1 * v.2.1 = 0) :
    form u ∣ form v := by
  have ex : ∃ c : ℝ, v.1 = c*u.1 ∧ v.2.1 = c*u.2.1 := by
    rcases hg with h|h
    · refine ⟨v.1/u.1,(div_mul_cancel₀ _ h).symm,?_⟩
      field_simp
      nlinarith
    refine ⟨v.2.1/u.2.1,?_,(div_mul_cancel₀ _ h).symm⟩
    field_simp
    nlinarith
  obtain ⟨c,a,b⟩ := ex
  have e : v.2.2 = c*u.2.2 := by
    unfold through at hu hv
    rw [a,b] at hv
    linear_combination hv - c*hu
  refine ⟨C c, ?_⟩
  unfold form
  rw [a,b,e,map_mul,map_mul,map_mul]
  ring
theorem nonuser_jet {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q z : Point} {u : Equation} {A B : Curve}
    (hp : p ∈ Y) (hq : q ∈ Y) (ne : p ≠ q) (np : ¬ CanSep d Y p) (nq : ¬ CanSep d Y q)
    (ha : Separates n X p A) (hb : Separates n X q B)
    (fz : valAt z F = 0) (jf : jet u z F = 0) (ja : jet u z A = 0) :
    jet u z B = 0 := by
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne.symm nq
  let a := valAt p (F*T) / valAt p A
  let G := F*T - C a*A
  have gd : G.totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have gz (y : Point) (yx : y ∈ X) (n : y ≠ q) : valAt y G = 0 := by
    unfold G
    rw [map_sub,map_mul (valAt y) (C a),show valAt y (C a) = a by simp [valAt]]
    by_cases e : y = p
    · subst y; exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [ha.2.2 y yx e,mul_zero,sub_zero,map_mul]
    by_cases yy : valAt y F = 0
    · rw [yy,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,yy⟩) e n,mul_zero]
  have ng : valAt q G ≠ 0 := by
    unfold G
    rw [map_sub,map_mul (valAt q) (C a),ha.2.2 _ ((hy q).mp hq).1 ne.symm,mul_zero,
      sub_zero,map_mul]
    apply mul_ne_zero ((hy q).mp hq).2
    intro eq
    apply np
    refine ⟨T,dt,nt,?_⟩
    intro y yy ee
    by_cases e : y = q
    · subst y; exact eq
    exact zt y yy ee e
  let b := valAt q B / valAt q G
  have eq : B = C b * G := by
    refine sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)
    · refine (totalDegree_sub ..).trans (max_le hb.1 ?_)
      exact (totalDegree_mul ..).trans (by simpa using gd)
    intro y yx
    rw [map_sub,map_mul,show valAt y (C b) = b by simp [valAt]]
    by_cases yy : y = q
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ng).symm
    rw [hb.2.2 y yx yy,gz y yx yy,mul_zero,sub_self]
  rw [eq,jet_scalar]
  unfold G
  rw [jet_sub,jet_mul,jet_scalar,jf,fz,ja]
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem sep_of_cover {Y : Finset Point} {n : ℕ} {p : Point} (hp : p ∈ Y)
    (L : Fin n → Equation) (cov : ∀ y ∈ Y, (∃ i, through (L i) y) ↔ y ≠ p) :
    Separates n Y p (∏ i, form (L i)) := by
  refine ⟨(totalDegree_finsetProd univ (fun i => form (L i))).trans ?_,?_,?_⟩
  · simpa using (sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => form_degree (L i)))
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact ((cov p hp).mp ⟨i,(form_through ..).mp e⟩) rfl
  intro y hy ne
  obtain ⟨i,hi⟩ := (cov y hy).mpr ne
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through ..).mpr hi)
theorem simple_hits {X : Finset Point} {u : Equation} {p : Point}
    (g : proper u) (hu : (lineSet X u).card = 7) (hp : ¬ through u p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p)
    (nom : ∀ j, lineSet X (L j) ≠ lineSet X u) :
    (∀ j, ∃ y ∈ lineSet X u, through (L j) y) ∧
    ∀ z ∈ lineSet X u, ∃! j, through (L j) z := by
  let S := lineSet X u
  have sel (y : ↥S) : ∃ j, through (L j) y.val := by
    obtain ⟨hy,huy⟩ := mem_filter.mp y.property
    apply (cover y.val hy).mpr
    rintro he
    exact hp (he ▸ huy)
  choose f hf using sel
  have one (j : Fin 7) (x y : ↥S) (a : through (L j) x.val) (b : through (L j) y.val) :
      x = y := by
    have h1 : IsLine X (lineSet X (L j)) := ⟨_,good j,rfl⟩
    have h2 : IsLine X S := ⟨_,g,rfl⟩
    have h := h1.overlap h2 (nom j)
    apply Subtype.ext
    exact card_le_one.mp h x.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp x.property).1,a⟩,x.property⟩) y.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp y.property).1,b⟩,y.property⟩)
  have inj : Function.Injective f := by
    intro x y hxy
    exact one (f x) x y (hf x) (by rw [hxy];exact hf y)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa [S] using hu⟩).2
  constructor
  · intro j
    obtain ⟨x,rfl⟩ := sur j
    exact ⟨x.val,x.property,hf x⟩
  intro z hz
  let t : ↥S := ⟨z,hz⟩
  refine ⟨f t,hf t,?_⟩
  intro j hj
  obtain ⟨x,rfl⟩ := sur j
  exact congrArg f (one (f x) x t (hf x) hj)
theorem nonuser_omits_carriers {X : Finset Point} (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {p : Point} (hp : p ∈ offCarriers X Q)
    (hn : ¬ CanSep 4 (offCarriers X Q) p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p) :
    ∀ i j, lineSet X (L j) ≠ lineSet X (Q i) := by
  let used (i : Fin 3) := ∃ j, lineSet X (L j) = lineSet X (Q i)
  have force (i k : Fin 3) (d : Disjoint (lineSet X (Q i)) (lineSet X (Q k)))
      (hk : used k) : used i := by
    by_contra hu
    have hits := (simple_hits (properQ i) (rich i) ((mem_offCarriers.mp hp).2 i)
      good cover (not_exists.mp hu)).1
    obtain ⟨j,hj⟩ := hk
    obtain ⟨y,hy,ly⟩ := hits j
    apply disjoint_left.mp d hy
    rw [← hj]
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,ly⟩
  intro i j he
  have h1 : used 1 := by
    by_cases e : i = 1
    · subst i; exact ⟨j,he⟩
    exact force 1 i (missing i e).symm ⟨j,he⟩
  have allused (k : Fin 3) : used k := by
    by_cases e : k = 1
    · subst k; exact h1
    exact force k 1 (missing k e) h1
  obtain ⟨R,_,cov⟩ := remove_trace_factors inj good cover allused
  exact hn ⟨_,sep_of_cover hp R cov⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem nonuser_tangent {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {z : Point} (hz : z ∈ lineSet X (Q 0)) {p : Point}
    (hp : p ∈ offCarriers X Q) (np : ¬ CanSep 4 (offCarriers X Q) p) :
    ∃ (u : Equation) (R : Curve), proper u ∧ through u z ∧
      (∀ i, lineSet X u ≠ lineSet X (Q i)) ∧ valAt z R ≠ 0 ∧
        Separates 7 X p (form u * R) := by
  obtain ⟨hpX,hpQ⟩ := mem_offCarriers.mp hp
  obtain ⟨L,good,cov⟩ := h.2 p hpX
  have nom := nonuser_omits_carriers Q properQ rich inj missing hp np good cov
  have uniq := (simple_hits (properQ 0) (rich 0) (hpQ 0) good cov (nom 0)).2 z hz
  obtain ⟨i,hi,hu⟩ := uniq
  let R := ∏ j ∈ univ.erase i, form (L j)
  refine ⟨L i,R,good i,hi,fun k => nom k i,?_,?_⟩
  · unfold R
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj e
    exact (mem_erase.mp hj).1 (hu j ((form_through ..).mp e))
  unfold R
  rw [mul_prod_erase _ (fun j => form (L j)) (mem_univ i)]
  exact sep_of_cover hpX L cov
theorem off_three_card {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {z : Point} (h0 : z ∈ lineSet X (Q 0)) (h2 : z ∈ lineSet X (Q 2)) :
    (offCarriers X Q).card = 16 := by
  let A := lineSet X (Q 0)
  let B := lineSet X (Q 1)
  let D := lineSet X (Q 2)
  have U : univ.biUnion (fun i => lineSet X (Q i)) = (A ∪ D) ∪ B := by
    ext y
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hy⟩
      fin_cases i
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
      · exact Or.inl (Or.inr hy)
    rintro ((ha|hd)|hb)
    · exact ⟨0,ha⟩
    · exact ⟨2,hd⟩
    · exact ⟨1,hb⟩
  have sub : (A ∪ D) ∪ B ⊆ X := by
    rw [← U]
    intro y hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hj).1
  have di : Disjoint (A ∪ D) B := disjoint_union_left.mpr
    ⟨missing 0 (by decide),missing 2 (by decide)⟩
  have ha : IsLine X A := ⟨_,properQ 0,rfl⟩
  have hd : IsLine X D := ⟨_,properQ 2,rfl⟩
  have i : (A ∩ D).card = 1 :=
    Nat.le_antisymm (ha.overlap hd (fun e => (by decide : (0:Fin 3) ≠ 2) (inj e)))
      (card_pos.mpr ⟨z,mem_inter.mpr ⟨h0,h2⟩⟩)
  have tot := card_union_add_card_inter A D
  have aq : A.card = 7 := rich 0
  have bq : B.card = 7 := rich 1
  have dq : D.card = 7 := rich 2
  unfold offCarriers
  rw [U,card_sdiff_of_subset sub,card_union_of_disjoint di,h.1]
  omega
theorem missing_transitive {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1))) :
    Disjoint (lineSet X (Q 0)) (lineSet X (Q 2)) := by
  apply disjoint_left.mpr
  intro z h0 h2
  let Y := offCarriers X Q
  let F := ∏ i, form (Q i)
  have nf : F ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => form_ne_zero (properQ i))
  have df : F.totalDegree + 4 ≤ 7 := by
    have deg : F.totalDegree ≤ 3 := by
      refine (totalDegree_finsetProd univ (fun i => form (Q i))).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => form_degree (Q i)))
    omega
  have hy (y : Point) : y ∈ Y ↔ y ∈ X ∧ valAt y F ≠ 0 := by
    simp [Y,F,mem_offCarriers,map_prod,prod_ne_zero_iff,form_through]
  have hc : Y.card = (4+2)*(4+1)/2 + 1 :=
    off_three_card h Q properQ rich inj missing h0 h2
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := 4) (by omega)
  obtain ⟨u,R,g,hz,miss,nz,sep⟩ := nonuser_tangent h Q properQ rich inj missing h0 hp np
  have u0 := (form_through _ _).mpr hz
  have z0 := (form_through _ _).mpr (mem_filter.mp h0).2
  have z2 := (form_through _ _).mpr (mem_filter.mp h2).2
  have fz : valAt z F = 0 := by unfold F;rw [Fin.prod_univ_three,map_mul,map_mul,z0];ring
  have jf : jet u z F = 0 := by
    unfold F
    rw [Fin.prod_univ_three,jet_mul,jet_mul,map_mul,z0,z2]
    ring
  have ju : jet u z (form u * R) = 0 := by
    rw [jet_mul,jet_form,u0]
    ring
  have nup : valAt p (form u) ≠ 0 := by
    have hn := sep.2.1
    rw [map_mul] at hn
    exact left_ne_zero_of_mul hn
  have du : (form u).totalDegree = 1 := by
    have d := form_degree u
    by_contra ne
    have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply nup
    rw [e] at u0 ⊢
    simpa only [valAt,aeval_C] using u0
  have dv : form u ∣ F := by
    apply common_linear_factor h nf df hy hc du
    intro q hq nq
    by_cases eq : p = q
    · subst q; exact ⟨_,sep,dvd_mul_right ..⟩
    obtain ⟨v,S,_,vz,_,ns,sq⟩ := nonuser_tangent h Q properQ rich inj missing h0 hq nq
    have jv := nonuser_jet h nf df hy hc hp hq eq np nq sep sq fz jf ju
    rw [jet_mul,jet_form,(form_through _ _).mpr vz,zero_mul,add_zero] at jv
    have d := line_dvd_form g hz vz ((mul_eq_zero.mp jv).resolve_right ns)
    exact ⟨_,sq,dvd_mul_of_dvd_left d _⟩
  have uu : (lineSet X u).Nonempty := ⟨z,mem_filter.mpr ⟨(mem_filter.mp h0).1,hz⟩⟩
  obtain ⟨i,e⟩ := trace_factor uu (mt (form_through ..).mpr nup)
    (mem_offCarriers.mp hp).2 dv
  exact miss i e.symm
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
def SevenTrace (X A : Finset Point) : Prop := IsLine X A ∧ A.card = 7
def MissEq (A B : Finset Point) : Prop := A = B ∨ Disjoint A B
theorem MissEq.symm {A B : Finset Point} (e : MissEq A B) : MissEq B A :=
  e.elim (fun a => Or.inl a.symm) (fun b => Or.inr b.symm)
theorem MissEq.trans_gc7 {X A B D : Finset Point} (h : IsGC 7 X)
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hd : SevenTrace X D)
    (ea : MissEq A B) (ed : MissEq B D) : MissEq A D := by
  by_cases ab : A = B
  · subst B; exact ed
  by_cases bd : B = D
  · subst D; exact ea
  by_cases ad : A = D
  · exact Or.inl ad
  have dab := ea.resolve_left ab
  have dbd := ed.resolve_left bd
  obtain ⟨⟨a,ga,ta⟩,ca⟩ := ha
  obtain ⟨⟨b,gb,tb⟩,cb⟩ := hb
  obtain ⟨⟨d,gd,td⟩,cd⟩ := hd
  let Q : Fin 3 → Equation := ![a,b,d]
  have qa : lineSet X (Q 0) = A := ta.symm
  have qb : lineSet X (Q 1) = B := tb.symm
  have qd : lineSet X (Q 2) = D := td.symm
  have g (i : Fin 3) : proper (Q i) := by fin_cases i <;> assumption
  have seven (i : Fin 3) : (lineSet X (Q i)).card = 7 := by
    fin_cases i
    · exact (congrArg Finset.card qa).trans ca
    · exact (congrArg Finset.card qb).trans cb
    · exact (congrArg Finset.card qd).trans cd
  have inj : Function.Injective fun i => lineSet X (Q i) := by
    intro i j e
    change lineSet X (Q i) = lineSet X (Q j) at e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ab (qa.symm.trans (e.trans qb)))
      | exact False.elim (ab (qa.symm.trans (e.symm.trans qb)))
      | exact False.elim (bd (qb.symm.trans (e.trans qd)))
      | exact False.elim (bd (qb.symm.trans (e.symm.trans qd)))
      | exact False.elim (ad (qa.symm.trans (e.trans qd)))
      | exact False.elim (ad (qa.symm.trans (e.symm.trans qd)))
  have missing (i : Fin 3) (ne : i ≠ 1) :
      Disjoint (lineSet X (Q i)) (lineSet X (Q 1)) := by
    rw [qb]
    fin_cases i
    · exact qa.symm ▸ dab
    · exact (ne rfl).elim
    · exact qd.symm ▸ dbd.symm
  have m := missing_transitive h Q g seven inj missing
  rw [qa,qd] at m
  exact Or.inr m
end OMA.S_g_gasca_maeztu_7
end

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c l : F} {R : D} {S : Point → D} {z : Point}

theorem no_fork (h : Data X Z S)
    (al : IsLine X a) (cl : IsLine X c) (ll : IsLine X l)
    (sa : a.card = 7) (sc : c.card = 7) (sl : l.card = 7)
    (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (da : Disjoint a l) (dc : Disjoint c l) : False :=
  disjoint_left.mp ((MissEq.trans_gc7 h.gc ⟨al,sa⟩ ⟨ll,sl⟩ ⟨cl,sc⟩
    (.inr da) (.inr dc.symm)).resolve_left ne) za zc

theorem counts_five_seven (d : Carrier X R) : Rate.fives R + Rate.sevens R ≤ 5 := by
  have point (l) (_hl : l ∈ R) : (if l.card = 5 then 1 else 0) +
      (if l.card = 7 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have b := sum_le_sum point
  simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,d.five] at b
  exact b

theorem repeat_min (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c) :
    6 ≤ a.card := by
  have low := d.priv h ad
  have hit : z ∈ (R.erase a).biUnion id ∩ a :=
    mem_inter.mpr ⟨mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨ne.symm,cd⟩,zc⟩,za⟩
  have one := card_pos.mpr ⟨z,hit⟩
  rw [card_sdiff] at low
  omega

theorem repeated_fives (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c) :
    Rate.fives R ≤ 1 := by
  by_contra! two
  have meet : ¬Disjoint a c := fun dd => disjoint_left.mp dd za zc
  have low := Rate.overlap_cost ad cd ne meet
  rw [d.thirty] at low
  have cnt := counts_five_seven d
  have bal := Rate.balance h d
  have total : (∑ t ∈ R, t.card) = 31 := by omega
  have f : Rate.fives R = 2 := by omega
  have s : Rate.sevens R = 3 := by omega
  let T := R.filter fun t => t.card = 7
  have all (r) (rr : r ∈ R) (six : 6 ≤ r.card) : r.card = 7 := by
    by_contra notSeven
    have inc : insert r ((R.filter fun t => t.card = 5) ∪ T) ⊆ R :=
      insert_subset_iff.mpr ⟨rr,union_subset (filter_subset ..) (filter_subset ..)⟩
    have out : r ∉ (R.filter fun t => t.card = 5) ∪ T := by
      simp only [T,mem_union,mem_filter]
      omega
    have dis : Disjoint (R.filter fun t => t.card = 5) T := by
      apply disjoint_left.mpr
      intro w h₁ h₂
      have := (mem_filter.mp h₁).2
      have := (mem_filter.mp h₂).2
      omega
    have cap := card_le_card inc
    change (R.filter fun t => t.card = 5).card = 2 at f
    change T.card = 3 at s
    rw [card_insert_of_notMem out,card_union_of_disjoint dis,f,s,d.five] at cap
    omega
  have sa := all _ ad (repeat_min h d ad cd ne za zc)
  have sc := all _ cd (repeat_min h d cd ad ne.symm zc za)
  obtain ⟨l,hl,out⟩ := not_subset.mp (show ¬T ⊆ ({a,c} : D) by
    intro sub
    have cap := card_le_card sub
    change T.card = 3 at s
    rw [s,card_pair ne] at cap
    contradiction)
  obtain ⟨ld,sl⟩ := mem_filter.mp hl
  simp only [mem_insert,mem_singleton,not_or] at out
  have dis (r : F) (hr : r ∈ R) (rl : r ≠ l) : Disjoint r l := by
    by_contra no
    exact meet (Rate.erase_apart d total.le ld hr rl.symm (fun e => no e.symm)
      ad (Ne.symm out.1) cd (Ne.symm out.2) ne)
  exact no_fork h (d.lines _ ad) (d.lines _ cd) (d.lines _ ld)
    sa sc sl ne za zc (dis _ ad (Ne.symm out.1)) (dis _ cd (Ne.symm out.2))

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

/- Cubic -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z Y a b c l r s : F} {S : Point → D} {R T : D} {x y z : Point}
  {u : F → Equation} {P : Curve}

theorem full_cross (d : Carrier X R) (hl : IsLine X l) (lr : l ∉ R)
    (five : (l ∩ R.biUnion id).card = 5) (rr : r ∈ R) :
    (r ∩ l).Nonempty := by
  by_contra none
  have sub : l ∩ R.biUnion id ⊆ (R.erase r).biUnion fun t => l ∩ t := by
    intro p hp
    obtain ⟨pl,pr⟩ := mem_inter.mp hp
    obtain ⟨t,tr,pt⟩ := mem_biUnion.mp pr
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => none ⟨p,mem_inter.mpr
      ⟨e ▸ (show p ∈ t from pt),pl⟩⟩,tr⟩,mem_inter.mpr ⟨pl,pt⟩⟩
  have lim := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    hl.overlap (d.lines _ (mem_of_mem_erase ht)) (fun e => lr (e ▸ mem_of_mem_erase ht)))
  rw [five,card_erase_of_mem rr,d.five] at lim
  omega

theorem cut_factor (hu : Eqs X u) (lines : ∀ m ∈ T, IsLine X m)
    (xs : Y ⊆ X) (cover : Y ⊆ T.biUnion id) (rr : r ∈ T)
    {n : ℕ} (deg : P.totalDegree ≤ n+1) (dv : form (u r) ∣ P)
    (van : ∀ p ∈ Y, valAt p P = 0) :
    Y \ r ⊆ (T.erase r).biUnion id ∧
    ∃ Q : Curve, P = form (u r) * Q ∧ Q.totalDegree ≤ n ∧
      ∀ p ∈ Y \ r, valAt p Q = 0 := by
  constructor
  · intro p hp
    obtain ⟨py,pn⟩ := mem_sdiff.mp hp
    obtain ⟨m,mt,pm⟩ := mem_biUnion.mp (cover py)
    exact mem_biUnion.mpr ⟨m,mem_erase.mpr
      ⟨fun e => pn (e ▸ (show p ∈ m from pm)),mt⟩,pm⟩
  obtain ⟨Q,eq,dq⟩ := divide_through hu (lines _ rr) deg dv
  refine ⟨Q,eq,dq,?_⟩
  intro p hp
  obtain ⟨py,pn⟩ := mem_sdiff.mp hp
  have v := van _ py
  rw [eq,map_mul,mul_eq_zero,hu.mem (lines _ rr) (xs py)] at v
  exact v.resolve_left pn

theorem avoid_factor (hu : Eqs X u) (hl : IsLine X l) (xx : x ∈ X) (off : x ∉ l)
    (nz : P ≠ 0) (deg : P.totalDegree ≤ 1) (vx : valAt x P = 0) :
    ¬ form (u l) ∣ P := by
  intro dv
  obtain ⟨Q,e,d⟩ := divide_through hu hl (d:=0) deg dv
  rw [e,map_mul,mul_eq_zero,hu.mem hl xx] at vx
  have v := vx.resolve_left off
  have eq := totalDegree_eq_zero_iff_eq_C (p:=Q) |>.mp (Nat.eq_zero_of_le_zero d)
  rw [eq] at v
  simp [valAt] at v
  exact nz (by rw [e,eq,v,map_zero,mul_zero])

/-- A cubic has at most fifteen marked zeros on five carriers if six are allowed
per carrier and one more zero lies outside. A repeated zero in this count
forces two saturated carriers. -/
theorem fifteen (d : Carrier X R) (hu : Eqs X u)
    (deg : P.totalDegree = 3) (van : ∀ p ∈ Y, valAt p P = 0)
    (ys : Y ⊆ R.biUnion id) (lim : ∀ t ∈ R, (Y ∩ t).card ≤ 6)
    (xx : x ∈ X) (outside : x ∉ R.biUnion id) (vx : valAt x P = 0)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (zy : z ∈ Y) (many : 15 ≤ Y.card) :
    ∃ r ∈ R, ∃ s ∈ R, r ≠ s ∧ (Y ∩ r).card = 6 ∧ (Y ∩ s).card = 6 ∧
      Disjoint (Y ∩ r) (Y ∩ s) := by
  have overflowRow : ∃ r ∈ R, 3 < (Y ∩ r).card := by
    by_contra! low
    have sub : Y ⊆ Y ∩ a ∪ (R.erase a).biUnion fun t => (Y ∩ t).erase z := by
      intro p hp
      by_cases pa : p ∈ a
      · exact mem_union_left _ (mem_inter.mpr ⟨hp,pa⟩)
      obtain ⟨t,tr,pt⟩ := mem_biUnion.mp (ys hp)
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_erase.mpr
        ⟨fun e => pa (e ▸ (show p ∈ t from pt)),tr⟩,mem_erase.mpr
          ⟨fun e => pa (e.symm ▸ za),mem_inter.mpr ⟨hp,pt⟩⟩⟩)
    have b := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
      (low _ ad) card_biUnion_le))
    have c' : c ∈ R.erase a := mem_erase.mpr ⟨ac.symm,cd⟩
    rw [← add_sum_erase _ _ c',card_erase_of_mem (mem_inter.mpr ⟨zy,zc⟩)] at b
    have top := sum_le_sum (s:=(R.erase a).erase c)
      (fun t ht => (card_le_card (erase_subset z (Y ∩ t))).trans (low _
        (mem_of_mem_erase (mem_of_mem_erase ht))))
    rw [sum_const,smul_eq_mul,card_erase_of_mem c',card_erase_of_mem ad,d.five] at top
    have := low _ cd
    omega
  obtain ⟨m,mt,big⟩ := overflowRow
  have dv : form (u m) ∣ P := by
    apply line_dvd_zeros (hu m (d.lines m mt)).1 deg.le big
    · intro p hp
      obtain ⟨py,pm⟩ := mem_inter.mp hp
      exact (form_through ..).mp ((hu.mem (d.lines _ mt) (d.sub (ys py))).mpr pm)
    exact fun p hp => van _ (mem_inter.mp hp).1
  obtain ⟨yc,Q,eQ,dQ,vQ⟩ := cut_factor hu d.lines (ys.trans d.sub) ys mt (n:=2) deg.le dv van
  have hi := lim _ mt
  have sz : 8 < (Y \ m).card := by rw [card_sdiff,inter_comm];omega
  have lines (t) (ht : t ∈ R.erase m) := d.lines t (mem_of_mem_erase ht)
  obtain ⟨n,nt,dvQ⟩ := Saturated.large_factor hu lines (sdiff_subset.trans (ys.trans d.sub))
    yc (d:=2) (by rw [card_erase_of_mem mt,d.five];exact sz) dQ vQ
  obtain ⟨yc',V,eV,dV,vV⟩ := cut_factor hu lines (sdiff_subset.trans (ys.trans d.sub)) yc nt (n:=1) dQ dvQ vQ
  have nz : V ≠ 0 := by
    intro h
    rw [eQ,eV,h,mul_zero,mul_zero] at deg
    simp at deg
  have miss (t) (ht : t ∈ R) : x ∉ t :=
    fun xt => outside (mem_biUnion.mpr ⟨t,ht,xt⟩)
  have nr := mem_of_mem_erase nt
  rw [eQ,eV,map_mul,map_mul,mul_eq_zero,mul_eq_zero,hu.mem (d.lines _ mt) xx,
    hu.mem (d.lines _ nr) xx] at vx
  have vv := (vx.resolve_left (miss _ mt)).resolve_left (miss _ nr)
  have last : ((Y \ m) \ n).card ≤ 3 := by
    by_contra! many'
    obtain ⟨t,ht,bad⟩ := Saturated.large_factor hu (fun t ht => lines t (mem_of_mem_erase ht))
      (sdiff_subset.trans (sdiff_subset.trans (ys.trans d.sub))) yc' (d:=1)
      (by rw [card_erase_of_mem nt,card_erase_of_mem mt,d.five];exact many') dV vV
    exact avoid_factor hu (lines _ (mem_of_mem_erase ht)) xx
      (miss _ (mem_of_mem_erase (mem_of_mem_erase ht))) nz dV vv bad
  have lo := lim _ nr
  have l := card_le_card (show (Y \ m) ∩ n ⊆ Y ∩ n from inter_subset_inter sdiff_subset Subset.rfl)
  rw [card_sdiff,inter_comm,card_sdiff,inter_comm m] at last
  have same : (Y \ m) ∩ n = Y ∩ n := eq_of_subset_of_card_le
    (inter_subset_inter sdiff_subset Subset.rfl) (by omega)
  refine ⟨m,mt,n,nr,(mem_erase.mp nt).1.symm,by omega,by omega,disjoint_left.mpr ?_⟩
  intro p pm pn
  rw [← same] at pn
  exact (mem_sdiff.mp (mem_inter.mp pn).1).2 (mem_inter.mp pm).2

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


/- Location -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z Y a b c l r s : F} {S : Point → D} {R T : D} {x y z : Point}

theorem saturated_rows (h : Data X Z S) (d : Carrier X R)
    (hl : IsLine X l) (lr : l ∉ R) (five : (l ∩ R.biUnion id).card = 5)
    (lim : Y ⊆ X \ l)
    (rr : r ∈ R) (sr : s ∈ R) (rs : r ≠ s)
    (yr : (Y ∩ r).card = 6) (ys : (Y ∩ s).card = 6)
    (sep : Disjoint (Y ∩ r) (Y ∩ s)) :
    r.card = 7 ∧ s.card = 7 ∧ Disjoint r s := by
  have full (t) (tr : t ∈ R) (six : (Y ∩ t).card = 6) :
      t.card = 7 ∧ Y ∩ t = t \ l := by
    have sub : Y ∩ t ⊆ t \ l := fun _ p => mem_sdiff.mpr
      ⟨(mem_inter.mp p).2,(mem_sdiff.mp (lim (mem_inter.mp p).1)).2⟩
    have sz := card_le_card sub
    have n := card_pos.mpr (full_cross d hl lr five tr)
    have top := h.cap _ (d.lines _ tr)
    have m := card_sdiff_add_card_inter t l
    exact ⟨by omega,eq_of_subset_of_card_le sub (by omega)⟩
  obtain ⟨nr,er⟩ := full r rr yr
  obtain ⟨ns,es⟩ := full s sr ys
  rw [er,es] at sep
  refine ⟨nr,ns,disjoint_left.mpr ?_⟩
  intro p pr ps
  by_cases pl : p ∈ l
  · exact not_le_of_gt (by decide : 4 < 5)
      (five ▸ double_cross d hl lr rr sr rs pr ps pl : 5 ≤ 4)
  exact disjoint_left.mp sep (mem_sdiff.mpr ⟨pr,pl⟩) (mem_sdiff.mpr ⟨ps,pl⟩)

theorem pair_counts (h : Data X Z S) (d : Carrier X R)
    (hl : IsLine X l) (lr : l ∉ R)
    (ls : l.card = 7) (us : (users X S l).card = 11)
    (two : (l ∩ (X \ R.biUnion id)).card = 2)
    (xu : x ∈ users (X \ R.biUnion id) S l) :
    let M := X \ (l ∪ users X S l)
    (l ∩ R.biUnion id).card = 5 ∧ (M \ R.biUnion id).card = 3 ∧ (M ∩ R.biUnion id).card = 15 := by
  intro M
  let B := X \ R.biUnion id
  have xx := (mem_sdiff.mp (mem_filter.mp xu).1).1
  have bx : x ∈ B := (mem_filter.mp xu).1
  have px : x ∉ l := (mem_sdiff.mp (Secants.companion h d lr xu).1).2
  have only := Secants.charge_user h d (d.out_count h) (Secants.triples h d).1 lr hl
  rw [two] at only
  have uniq : users B S l = {x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr xu)
      (by rw [card_singleton]; exact only)).symm
  have out : M \ R.biUnion id = (B \ l).erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨ym,yr⟩ := mem_sdiff.mp hy
      obtain ⟨yx,nu⟩ := mem_sdiff.mp ym
      refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yx,yr⟩,
        fun yl => nu (mem_union_left _ yl)⟩⟩
      rintro rfl
      exact nu (mem_union_right _ (mem_filter.mpr ⟨xx,(mem_filter.mp xu).2⟩))
    intro hy
    obtain ⟨ny,hb⟩ := mem_erase.mp hy
    obtain ⟨yb,yl⟩ := mem_sdiff.mp hb
    obtain ⟨yx,yr⟩ := mem_sdiff.mp yb
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yx,?_⟩,yr⟩
    intro u
    have v : y ∈ users B S l := mem_filter.mpr
      ⟨yb,(mem_filter.mp ((mem_union.mp u).resolve_left yl)).2⟩
    rw [uniq,mem_singleton] at v
    exact ny v
  have cnt : (M \ R.biUnion id).card = 3 := by
    rw [out,card_erase_of_mem (mem_sdiff.mpr ⟨bx,px⟩),card_sdiff]
    unfold B
    rw [d.out_count h,two]
  have len : M.card = 18 := by
    have n := nonuser_card h.gc h.cov hl
    unfold M
    omega
  have eq : l ∩ (X \ R.biUnion id) = l \ R.biUnion id := by
    ext p
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,hl.sub m.1,m.2⟩⟩
  rw [eq] at two
  have cut := card_sdiff_add_card_inter l (R.biUnion id)
  have eqn := card_sdiff_add_card_inter M (R.biUnion id)
  exact ⟨by omega,cnt,by omega⟩

/-- A seven-node peak cutting just two residual nodes and used at one of
them off the line has to be used at the repeated point, unless there are two
disjoint seven-node carriers in the family. -/
theorem charged_pair (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (hl : IsLine X l) (lr : l ∉ R)
    (ls : l.card = 7) (us : (users X S l).card = 11)
    (two : (l ∩ (X \ R.biUnion id)).card = 2)
    (xu : x ∈ users (X \ R.biUnion id) S l) :
    l ∈ S z ∨ ∃ r ∈ R, ∃ s ∈ R, r.card = 7 ∧ s.card = 7 ∧ Disjoint r s := by
  let M := X \ (l ∪ users X S l)
  let Y := M ∩ R.biUnion id
  obtain ⟨five,three,many⟩ := pair_counts h d hl lr ls us two xu
  by_cases use : l ∈ S z
  · exact .inl use
  right
  have miss : z ∉ l := by
    intro zl
    have := double_cross d hl lr ad cd ac za zc zl
    omega
  have zy : z ∈ Y := mem_inter.mpr ⟨mem_sdiff.mpr ⟨(d.lines _ ad).sub za,fun m =>
    use (mem_filter.mp ((mem_union.mp m).resolve_left miss)).2⟩,mem_biUnion.mpr ⟨a,ad,za⟩⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (M \ R.biUnion id).card by rw [three];decide)
  obtain ⟨wm,wo⟩ := mem_sdiff.mp hw
  obtain ⟨P,deg,van,_⟩ := eleven_cubic h.gc (fun u p => h.cap _ ⟨u,p,rfl⟩) h.cov hl ls us
  obtain ⟨u,hu⟩ := eqs_exist X
  have ysub : Y ⊆ M := inter_subset_left
  have lim (t) (ht : t ∈ R) : (Y ∩ t).card ≤ 6 :=
    (card_le_card (inter_subset_inter ysub Subset.rfl)).trans
      (eleven_trace_cap h hl ls us t (d.lines _ ht))
  obtain ⟨r,rr,s,sr,rs,yr,ys,ds⟩ := fifteen d hu deg (fun _ y => van _ (ysub y))
    inter_subset_right lim (mem_sdiff.mp wm).1 wo (van w wm) ad cd ac za zc zy many.ge
  refine ⟨r,rr,s,sr,saturated_rows h d hl lr five ?_ rr sr rs yr ys ds⟩
  intro v hm
  obtain ⟨vx,no⟩ := mem_sdiff.mp (ysub hm)
  exact mem_sdiff.mpr ⟨vx,fun vl => no (mem_union_left _ vl)⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

/- Driven -/
/- Private-row residue identities adapted from W25APair, W25AResidue and W25ACI. -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l : F} {R C' : D} {S : Point → D} {x y : Point} {u : F → Equation}

noncomputable def privateRow (R : D) (q : F) := q \ (R.erase q).biUnion id

theorem private_part (_car : Carrier X R) (qr : q ∈ R) :
    R.biUnion id = (R.erase q).biUnion id ∪ privateRow R q := by
  have e : R.biUnion id = q ∪ (R.erase q).biUnion id := by
    change _ = id q ∪ _
    rw [← biUnion_insert,insert_erase qr]
  rw [e]
  ext p
  simp only [privateRow,mem_union,mem_sdiff]
  tauto

theorem private_sub (qr : q ∈ R) : privateRow R q ⊆ R.biUnion id :=
  fun _ p => mem_biUnion.mpr ⟨_,qr,(mem_sdiff.mp p).1⟩
variable {w : Point} {T : D} {P Q : Curve}
theorem spare_root (hu : Eqs X u) (nl : IsLine X q) (ml : IsLine X m) (tl : IsLine X l)
    (dp : P.totalDegree ≤ q.card) (dq : Q.totalDegree ≤ q.card)
    (vp : ∀ z ∈ q, valAt z P = 0) (vq : ∀ z ∈ q, valAt z Q = 0)
    (np : ¬form (u q) ∣ P) (nq : ¬form (u q) ∣ Q)
    {a b : ℝ} (nb : b ≠ 0)
    (rel : form (u q) ∣ C a * (form (u m) * P) + C b * (form (u l) * Q))
    (xt : x ∈ l) (xm : x ∈ m) (xn : x ∉ q) : l = m := by
  obtain ⟨c,hc⟩ := canon_residue hu nl dp dq vp vq np
  have nc : c ≠ 0 := by
    intro z
    rw [z,map_zero,zero_mul,sub_zero] at hc
    exact nq hc
  have dv : form (u q) ∣ (C a * form (u m) + C b * C c * form (u l)) * P := by
    convert dvd_sub rel (dvd_mul_of_dvd_right hc (C b * form (u l))) using 1
    ring
  let G := C a * form (u m) + C b * C c * form (u l)
  have pr := (hu q nl).1
  obtain ⟨V,hV⟩ := ((form_prime pr).dvd_mul.mp dv).resolve_right np
  change G = _ at hV
  have gx : valAt x G = 0 := by
    unfold G
    rw [map_add,map_mul,map_mul, (hu.mem ml (ml.sub xm)).mpr xm, (hu.mem tl (tl.sub xt)).mpr xt,
      mul_zero,mul_zero,add_zero]
  have gx' : valAt x V = 0 := by
    rw [hV,map_mul,mul_eq_zero] at gx
    exact gx.resolve_left (mt (hu.mem nl (ml.sub xm)).mp xn)
  have vg : V = 0 := by
    by_contra vn
    have d : G.totalDegree ≤ 1 := by
      unfold G
      refine (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans ?_)
        ((totalDegree_mul ..).trans ?_))
      · simp [form_deg (hu m ml).1]
      rw [← map_mul]
      rw [totalDegree_C,form_deg (hu l tl).1]
    rw [hV,totalDegree_mul_of_isDomain (form_ne_zero pr) vn,form_deg pr] at d
    have e := totalDegree_eq_zero_iff_eq_C (p:=V) |>.mp (by omega)
    rw [e] at gx' vn
    exact vn (by rw [show coeff 0 V = 0 by simpa [valAt] using gx',map_zero])
  rw [vg,mul_zero] at hV
  have dl : form (u m) ∣ C b * C c * form (u l) :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_refl (form (u m))) (C a))).mp
      (show form (u m) ∣ G by rw [hV];exact dvd_zero _)
  have prime := form_prime (hu m ml).1
  have unit : IsUnit (C b * C c : Curve) :=
    ((isUnit_iff_ne_zero.mpr nb).map C).mul ((isUnit_iff_ne_zero.mpr nc).map C)
  have f := (prime.dvd_mul.mp dl).resolve_left fun z => prime.not_isUnit (isUnit_of_dvd_unit z unit)
  have i : m ∈ ({l} : D) := hu.dvd (fun t ht => (mem_singleton.mp ht).symm ▸ tl)
    ml (by simpa [lp] using f)
  exact (mem_singleton.mp i).symm

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l : F} {R C' : D} {S : Point → D} {x y : Point} {u : F → Equation}

variable {w : Point}

theorem triple_cubic (h : Data X Z S) (car : Carrier X R) (qr : q ∈ R)
    (six : (privateRow R q).card = 6) (qx : x ∈ privateRow R q) (qy : y ∈ privateRow R q)
    (qw : w ∈ privateRow R q) (xy : x ≠ y) (wx : w ≠ x) (wy : w ≠ y) (hu : Eqs X u) :
    ∃ P : Curve, ∃ a b c : ℝ, c ≠ 0 ∧
      lp u (R.erase q) * P =
        C a * lp u (S x) + C b * lp u (S y) + C c * lp u (S w) := by
  let K := (((privateRow R q).erase x).erase y).erase w
  have num : K.card = 3 := by
    unfold K
    rw [card_erase_of_mem (mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wx,qw⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨xy.symm,qy⟩),card_erase_of_mem qx,six]
  have bound := card_union_le (X \ R.biUnion id) K
  rw [car.out_count h,num] at bound
  obtain ⟨P,ne,deg,van⟩ := small_vanishing 3 ((X \ R.biUnion id) ∪ K) (by omega)
  have on (p) (hp : p ∈ privateRow R q) (a : p ≠ x) (b : p ≠ y) (c : p ≠ w) : valAt p P = 0 :=
    van p (mem_union_right _ (mem_erase.mpr ⟨c,mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hp⟩⟩⟩))
  have off (p) (hp : p ∈ X \ R.biUnion id) : valAt p P = 0 := van p (mem_union_left _ hp)
  let G := lp u (R.erase q) * P
  have trs (t) (ht : t ∈ R.erase q) := car.lines t (mem_of_mem_erase ht)
  have gd : G.totalDegree ≤ 7 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [show (lp u (R.erase q)).totalDegree = _ from partner_product
      (fun t ht => (hu t (trs t ht)).1),card_erase_of_mem qr,car.five]
    omega
  have zv (p) (hp : p ∈ X) (a : p ≠ x) (b : p ≠ y) (c : p ≠ w) : valAt p G = 0 := by
    rw [show G = _ * P from rfl,map_mul,mul_eq_zero,hu.zero trs hp]
    by_cases pr : p ∈ R.biUnion id
    · rw [private_part car qr] at pr
      exact (mem_union.mp pr).imp_right fun e => on p e a b c
    exact .inr (off p (mem_sdiff.mpr ⟨hp,pr⟩))
  have xx := car.sub (private_sub qr qx)
  have yy := car.sub (private_sub qr qy)
  have ww := car.sub (private_sub qr qw)
  have pw : valAt w P ≠ 0 := by
    intro z
    let L := ((privateRow R q).erase x).erase y
    have four : L.card = 4 := by
      unfold L
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,qy⟩),card_erase_of_mem qx,six]
    have sq : L ⊆ privateRow R q := (erase_subset _ _).trans (erase_subset _ _)
    have dvd : form (u q) ∣ P := by
      apply line_dvd_zeros (hu q (car.lines _ qr)).1 deg (R:=L) (by omega)
      · intro p hp
        exact (form_through ..).mp ((hu.mem (car.lines _ qr)
          (car.sub (private_sub qr (sq hp)))).mpr (mem_sdiff.mp (sq hp)).1)
      intro p hp
      by_cases e : p = w
      · exact e.symm ▸ z
      exact on _ (sq hp) (mem_erase.mp (mem_of_mem_erase hp)).1 (mem_erase.mp hp).1 e
    obtain ⟨Q,hQ⟩ := dvd
    have nq : Q ≠ 0 := fun e => ne (by rw [hQ,e,mul_zero])
    have pr := (hu q (car.lines _ qr)).1
    rw [hQ,totalDegree_mul_of_isDomain (form_ne_zero pr) nq,form_deg pr] at deg
    apply nq
    apply vanishing_zero (car.residual h) Q (by omega)
    intro p hp
    have v := off _ hp
    rw [hQ,map_mul,mul_eq_zero,hu.mem (car.lines _ qr) (mem_sdiff.mp hp).1] at v
    exact v.resolve_left (fun qp => (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨_,qr,qp⟩))
  obtain ⟨dx,hx⟩ := cover_product h.cov hu xx
  obtain ⟨dy,hy⟩ := cover_product h.cov hu yy
  have vx := mt (hx x xx).mp (not_ne_iff.mpr rfl)
  have vy := mt (hy y yy).mp (not_ne_iff.mpr rfl)
  let a := valAt x G / valAt x (lp u (S x))
  let b := valAt y G / valAt y (lp u (S y))
  obtain ⟨dw,hw⟩ := cover_product h.cov hu ww
  have vw := mt (hw w ww).mp (not_ne_iff.mpr rfl)
  let c := valAt w G / valAt w (lp u (S w))
  have gw : valAt w G ≠ 0 := by
    unfold G;rw [ne_eq,map_mul,mul_eq_zero,hu.zero trs ww]
    exact not_or.mpr ⟨(mem_sdiff.mp qw).2,pw⟩
  refine ⟨P,a,b,c,div_ne_zero gw vw,?_⟩
  rw [← sub_eq_zero]
  apply vanishing_zero h.gc
  · refine (totalDegree_sub _ _).trans (max_le gd ((totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans
        (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)))
        ((totalDegree_mul _ _).trans ?_))))
    · simpa using dx
    · simpa using dy
    simpa using dw
  intro p hp
  change valAt p (G - _) = _
  rw [map_sub,sub_eq_zero,map_add,map_add,map_mul,map_mul,map_mul,map_mul,
    show valAt p (C a) = a by simp [valAt],show valAt p (C b) = b by simp [valAt],
    show valAt p (C c) = c by simp [valAt]]
  rw [← map_mul (valAt p)]
  change valAt p G = _
  by_cases ex : p = x
  · subst p
    rw [(hy x xx).mpr xy,(hw x xx).mpr wx.symm,mul_zero,mul_zero,add_zero,add_zero]
    exact (div_mul_cancel₀ _ vx).symm
  rw [(hx p hp).mpr ex,mul_zero,zero_add]
  by_cases ey : p = y
  · subst p
    rw [(hw y yy).mpr wy.symm,mul_zero,add_zero]
    exact (div_mul_cancel₀ _ vy).symm
  rw [(hy p hp).mpr ey,mul_zero,zero_add]
  by_cases ew : p = w
  · subst p; exact (div_mul_cancel₀ _ vw).symm
  rw [(hw p hp).mpr ew,mul_zero,zv p hp ex ey ew]

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l : F} {R C' : D} {S : Point → D} {x y : Point} {u : F → Equation}

variable {w : Point} {n : F}

theorem spare_six (h : Data X Z S) (ww : w ∈ X)
    (nl : IsLine X n) (ns : n.card = 6) (wn : w ∉ n) :
    ∃ t ∈ S w, n ⊆ ((S w).erase t).biUnion id := by
  have choose_line (z : Point) (zn : z ∈ n) : ∃ t ∈ S w, z ∈ t := by
    have c : z ∈ (S w).biUnion id := by
      rw [(h.cov _ ww).2.2]
      exact mem_erase.mpr ⟨fun e => wn (e ▸ zn),nl.sub zn⟩
    exact mem_biUnion.mp c
  choose! f fs cover using choose_line
  have small := card_image_le (s:=n) (f:=f)
  have d : ¬ S w ⊆ n.image f := fun inc => by
    have bound := card_le_card inc
    rw [(h.cov _ ww).1] at bound
    omega
  obtain ⟨t,tw,tn⟩ := not_subset.mp d
  refine ⟨t,tw,?_⟩
  intro z zn
  exact mem_biUnion.mpr ⟨f z,mem_erase.mpr
    ⟨fun e => tn (mem_image.mpr ⟨z,zn,e⟩),fs z zn⟩,cover z zn⟩

theorem triangle_avoid (h : Data X Z S) (car : Carrier X R) (qr : q ∈ R)
    (six : (privateRow R q).card = 6) (qx : x ∈ privateRow R q) (qy : y ∈ privateRow R q)
    (qw : w ∈ privateRow R q) (xy : x ≠ y) (wx : w ≠ x) (wy : w ≠ y)
    (mr : m ∈ R) (nr : n ∈ R) (nq : n ≠ q)
    (ns : n.card = 6) (mn : Disjoint m n) (mx : m ∈ S x) (ny : n ∈ S y)
    (nx : n ∉ S x) (nw : n ∉ S w) (mw : m ∉ S w) :
    ∃ t ∈ S w, Disjoint t m ∧ Disjoint t n := by
  have xx := car.sub (private_sub qr qx)
  have ww := car.sub (private_sub qr qw)
  have off (z : Point) (hz : z ∈ privateRow R q) : z ∉ n :=
    fun zn => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨n,mem_erase.mpr ⟨nq,nr⟩,zn⟩)
  have hit : n ⊆ ((S x).erase m).biUnion id := by
    intro z zn
    have yes : z ∈ (S x).biUnion id := by
      rw [(h.cov _ xx).2.2]
      exact mem_erase.mpr ⟨fun e => off _ qx (e ▸ zn),(car.lines _ nr).sub zn⟩
    obtain ⟨t,tx,zt⟩ := mem_biUnion.mp yes
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => disjoint_left.mp mn (e ▸ (show z ∈ t from zt)) zn,tx⟩,zt⟩
  obtain ⟨t,tw,cov⟩ := spare_six h ww (car.lines _ nr) ns (off _ qw)
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨P,a,b,c,nc,eq⟩ := triple_cubic h car qr six qx qy qw xy wx wy hu
  have dy : form (u n) ∣ C b * lp u (S y) :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ ny) _
  have dv : form (u n) ∣ C a * lp u (S x) + C c * lp u (S w) := by
    have d : form (u n) ∣ lp u (R.erase q) * P :=
      dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_erase.mpr ⟨nq,nr⟩)) _
    rw [eq,add_right_comm] at d
    exact (dvd_add_left dy).mp d
  obtain ⟨dx,vx,px⟩ := erase_norm h hu xx (car.lines _ nr) ns nx mx hit
  obtain ⟨dw,vw,pw⟩ := erase_norm h hu ww (car.lines _ nr) ns nw tw cov
  have rel : form (u n) ∣ C a * (form (u m) * lp u ((S x).erase m)) +
      C c * (form (u t) * lp u ((S w).erase t)) := by
    unfold lp at *
    rw [mul_prod_erase _ (fun k => form (u k)) mx,mul_prod_erase _ (fun k => form (u k)) tw]
    exact dv
  have tl := (h.cov _ ww).2.1 _ tw
  have disp : Disjoint t m := by
    apply disjoint_left.mpr
    intro p pt pm
    have eq := spare_root hu (car.lines _ nr) (car.lines _ mr) tl dx dw vx vw px pw nc rel pt pm
      (disjoint_left.mp mn pm)
    exact False.elim (mw (eq ▸ tw))
  have none : Disjoint t n := by
    refine disjoint_left.mpr ?_
    intro z zt zn
    have pr := (hu n (car.lines _ nr)).1
    obtain ⟨r,hr⟩ := canon_residue hu (car.lines _ nr) dx dw vx vw px
    have inv : a ≠ 0 := by
      intro e
      rw [e,map_zero,zero_mul,zero_add] at dv
      have z := (form_prime pr).dvd_mul.mp dv
      have unit : IsUnit (C c : Curve) := (isUnit_iff_ne_zero.mpr nc).map C
      exact nw (hu.dvd (h.cov _ ww).2.1 (car.lines _ nr)
        (z.resolve_left fun dd => (form_prime pr).not_isUnit (isUnit_of_dvd_unit dd unit)))
    have div : form (u n) ∣ (C a * form (u m) + C c * C r * form (u t)) * lp u ((S x).erase m) := by
      convert dvd_sub rel (dvd_mul_of_dvd_right hr (C c * form (u t))) using 1
      ring
    obtain ⟨V,hV⟩ := ((form_prime pr).dvd_mul.mp div).resolve_right px
    have zX := tl.sub zt
    have zero := congrArg (valAt z) hV
    simp only [map_add,map_mul,(hu.mem tl zX).mpr zt,
      (hu.mem (car.lines _ nr) zX).mpr zn,mul_zero,zero_mul,add_zero,show valAt z (C a) = a by simp [valAt]] at zero
    exact disjoint_left.mp mn ((hu.mem (car.lines _ mr) zX).mp ((mul_eq_zero.mp zero).resolve_left inv)) zn
  exact ⟨t,tw,disp,none⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l : F} {R C' : D} {S : Point → D} {x y : Point} {u : F → Equation}

variable {n a b : F} {T : D} {P Q : Curve}
structure Bar (R : D) (p m : F) : Prop where
  mem : m ∈ R
  diff : m ≠ p
  size : m.card = 6

structure Driven (R : D) (S : Point → D) (p m : F) (x : Point)  : Prop extends Bar R p m where
  mark : x ∈ privateRow R p
  used : m ∈ S x

variable {p : F} {v w : Point}

theorem Driven.one (h : Data X Z S) (car : Carrier X R) (pr : p ∈ R)
    (d : Driven R S p m x) (bar : Bar R p n) (ne : n ≠ m) : n ∉ S x := by
  intro nx
  have i : n ∈ S x ∩ R := mem_inter.mpr ⟨nx,bar.mem⟩
  rw [six_alone h car (private_sub pr d.mark) d.mem d.size d.used,mem_singleton] at i
  exact ne i

theorem Bar.notin (b : Bar R p m) (hw : w ∈ privateRow R p) : w ∉ m :=
  fun wm => (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨b.diff,b.mem⟩,wm⟩)

theorem Bar.different (b : Bar R p m) (d : Disjoint m n) : m ≠ n := by
  intro e
  subst n
  have t := b.size
  rw [show m = ∅ from disjoint_self.mp d,card_empty] at t
  contradiction

theorem Driven.avoids (h : Data X Z S) (car : Carrier X R) (pr : p ∈ R)
    (priv : (privateRow R p).card = 6) (dm : Driven R S p m x)
    (dn : Driven R S p n y) (mn : Disjoint m n)
    (zw : w ∈ privateRow R p) (mw : m ∉ S w) (nw : n ∉ S w) :
    ∃ t ∈ S w, Disjoint t m ∧ Disjoint t n := by
  have nx := dm.one h car pr dn.toBar (dm.toBar.different mn).symm
  exact triangle_avoid h car pr priv dm.mark dn.mark zw
    (by rintro rfl;exact nx dn.used) (by rintro rfl;exact mw dm.used)
    (by rintro rfl;exact nw dn.used) dm.mem dn.mem dn.diff dn.size mn dm.used dn.used nx nw mw


end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

/- Pair -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z p m n r t l : F} {R T : D} {S : Point → D} {u v w y x : Point}

theorem same_line (hl : IsLine X l) (ht : IsLine X t) (uv : u ≠ v)
    (ul : u ∈ l) (vl : v ∈ l) (ut : u ∈ t) (vt : v ∈ t) : l = t := by
  by_contra ne
  exact not_lt_of_ge (hl.overlap ht ne)
    (one_lt_card.mpr ⟨u,mem_inter.mpr ⟨ul,ut⟩,v,mem_inter.mpr ⟨vl,vt⟩,uv⟩)

theorem other_factor (h : Data X Z S) (e : Carrier X T)
    (hu : u ∈ X \ T.biUnion id) (hv : v ∈ X \ T.biUnion id)
    (hw : w ∈ X \ T.biUnion id) (uw : u ≠ w) (vw : v ≠ w)
    (tw : t ∈ S w) (nt : t ∉ T) (ut : u ∉ t) (vt : v ∉ t) :
    w ∉ t ∧ ∃ r, IsLine X r ∧ u ∈ r ∧ v ∈ r ∧ w ∉ r ∧
      ∀ z ∈ X \ T.biUnion id, z ≠ w → z ∉ r → z ∈ t := by
  obtain ⟨hw',r,rl,rw,cov⟩ := Secants.companion h e nt (mem_filter.mpr ⟨hw,tw⟩)
  exact ⟨(mem_sdiff.mp hw').2,r,rl,cov (mem_erase.mpr ⟨uw,mem_sdiff.mpr ⟨hu,ut⟩⟩),
    cov (mem_erase.mpr ⟨vw,mem_sdiff.mpr ⟨hv,vt⟩⟩),rw,
    fun _ hz zw zr => Classical.byContradiction fun zt => zr (cov (mem_erase.mpr ⟨zw,mem_sdiff.mpr ⟨hz,zt⟩⟩))⟩

theorem residual_meet (h : Data X Z S) (e : Carrier X T)
    (hu : u ∈ X \ T.biUnion id) (hv : v ∈ X \ T.biUnion id)
    (hw : w ∈ X \ T.biUnion id) (uv : u ≠ v)
    (rl : IsLine X r) (ur : u ∈ r) (vr : v ∈ r) (wr : w ∈ r)
    (uw : u ≠ w) (vw : v ≠ w) (tw : t ∈ S w) (nt : t ∉ T) :
    u ∈ t ∨ v ∈ t := by
  by_contra! no
  obtain ⟨_,l,ll,ul,vl,wl,_⟩ := other_factor h e hu hv hw uw vw tw nt no.1 no.2
  exact wl (same_line rl ll uv ur vr ul vl ▸ wr)

theorem residual_hit (h : Data X Z S) (_e : Carrier X T)
    (hw : w ∈ X \ T.biUnion id) (hx : x ∈ X \ T.biUnion id) (xw : x ≠ w) :
    ∃ t ∈ S w \ T, x ∈ t := by
  have cov : x ∈ (S w).biUnion id := by
    rw [(h.cov _ (mem_sdiff.mp hw).1).2.2]
    exact mem_erase.mpr ⟨xw,(mem_sdiff.mp hx).1⟩
  obtain ⟨t,tw,xt⟩ := mem_biUnion.mp cov
  exact ⟨t,mem_sdiff.mpr ⟨tw,fun ht => (mem_sdiff.mp hx).2
    (mem_biUnion.mpr ⟨t,ht,xt⟩)⟩,xt⟩

/-- Two points on the same residual secant cannot both spend a spare factor
avoiding both ends of a disjoint residual pair. -/
theorem spare_pair (h : Data X Z S) (e : Carrier X T)
    (hu : u ∈ X \ T.biUnion id) (hv : v ∈ X \ T.biUnion id)
    (hw : w ∈ X \ T.biUnion id) (hy : y ∈ X \ T.biUnion id)
    (uv : u ≠ v) (wy : w ≠ y)
    (pl : IsLine X p) (wp : w ∈ p) (yp : y ∈ p) (up : u ∉ p) (vp : v ∉ p)
    (tw : t ∈ S w) (nt : t ∉ T) (ut : u ∉ t) (vt : v ∉ t)
    (ly : l ∈ S y) (nl : l ∉ T) (ul : u ∉ l) (vl : v ∉ l) : False := by
  let B := X \ T.biUnion id
  obtain ⟨wt,r,rl,ur,vr,wr,cov⟩ := other_factor h e hu hv hw
    (fun eq => up (eq.symm ▸ wp)) (fun eq => vp (eq.symm ▸ wp)) tw nt ut vt
  obtain ⟨yl,a,al,ua,va,ya,sub⟩ := other_factor h e hu hv hy
    (fun eq => up (eq.symm ▸ yp)) (fun eq => vp (eq.symm ▸ yp)) ly nl ul vl
  have ra := same_line rl al uv ur vr ua va
  subst a
  have yt := cov _ hy wy.symm ya
  have wl := sub _ hw wy wr
  have tl := (h.cov w (mem_sdiff.mp hw).1).2.1 _ tw
  have ll := (h.cov y (mem_sdiff.mp hy).1).2.1 _ ly
  have six : B.card = 6 := e.out_count h
  have cap : (r ∩ B).card ≤ 3 := (Secants.triples h e).1 _ rl
  have bound := card_sdiff_add_card_inter B r
  rw [inter_comm] at bound
  have two := card_le_card (show B \ r ⊆ ({w,y} : F) ∪ (t ∩ l) from by
    intro z hz
    by_cases here : z ∈ ({w,y} : F)
    · exact mem_union_left _ here
    simp only [mem_insert,mem_singleton,not_or] at here
    obtain ⟨zb,zr⟩ := mem_sdiff.mp hz
    exact mem_union_right _ (mem_inter.mpr ⟨cov _ zb here.1 zr,sub _ zb here.2 zr⟩))
  have limit := two.trans (card_union_le ..)
  rw [card_pair wy] at limit
  have overflowRow := tl.overlap ll (fun eq => wt (eq.symm ▸ wl))
  obtain ⟨k,kb,koff⟩ := not_subset.mp (show ¬B \ r ⊆ ({w,y} : F) from by
    intro s
    have := card_le_card s
    rw [card_pair wy] at this
    omega)
  obtain ⟨j,jb,joff⟩ := not_subset.mp (show ¬r ∩ B ⊆ ({u,v} : F) from by
    intro s
    have := card_le_card s
    rw [card_pair uv] at this
    omega)
  simp only [mem_insert,mem_singleton,not_or] at koff joff
  obtain ⟨jr,jY⟩ := mem_inter.mp jb
  obtain ⟨kY,kr⟩ := mem_sdiff.mp kb
  obtain ⟨a,ah,wa⟩ := residual_hit h e jY hw (fun eq => wr (eq.symm ▸ jr))
  obtain ⟨b,bh,yb⟩ := residual_hit h e jY hy (fun eq => ya (eq.symm ▸ jr))
  obtain ⟨c,ch,kc⟩ := residual_hit h e jY kY (fun eq => kr (eq.symm ▸ jr))
  have diff {d f g : F} {i o : Point} (dh : d ∈ S j \ T) (id' : i ∈ d) (of' : o ∈ f)
      (io : i ≠ o) (gl : IsLine X g) (ig : i ∈ g) (og : o ∈ g) (ug : u ∉ g) (vg : v ∉ g) :
      d ≠ f := by
    rintro rfl
    have eq := same_line ((h.cov j (mem_sdiff.mp jY).1).2.1 _ (mem_sdiff.mp dh).1)
      gl io id' of' ig og
    have hit := residual_meet h e hu hv jY uv rl ur vr jr (Ne.symm joff.1) (Ne.symm joff.2)
      (mem_sdiff.mp dh).1 (mem_sdiff.mp dh).2
    rw [eq] at hit
    exact hit.elim ug vg
  have ab := diff ah wa yb wy pl wp yp up vp
  have ca := diff ch kc wa koff.1 ll (sub _ kY koff.2 kr) wl ul vl
  have cb := diff ch kc yb koff.2 tl (cov _ kY koff.1 kr) yt ut vt
  have lim := card_le_card (show ({c,a,b} : D) ⊆ S j \ T from
    insert_subset_iff.mpr ⟨ch,insert_subset_iff.mpr ⟨ah,singleton_subset_iff.mpr bh⟩⟩)
  rw [card_insert_of_notMem (by simp [ca,cb] : c ∉ ({a,b} : D)),card_pair ab,
    card_sdiff_of_subset (e.cover h _ jY),(h.cov j (mem_sdiff.mp jY).1).1,e.five] at lim
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z p m n q : F} {R T : D} {S : Point → D} {w y x z : Point}

theorem Driven.no_other (h : Data X Z S) (d : Carrier X R) (pr : p ∈ R)
    (dm : Driven R S p m x) (wx : w ≠ x) (wr : w ∈ privateRow R p) : m ∉ S w := by
  intro used
  have hi := d.users_inside h dm.mem
  have lim := h.lim m (d.lines _ dm.mem)
  simp [dm.size] at lim
  have two : 1 < (users (R.biUnion id) S m).card := one_lt_card.mpr
    ⟨w,mem_filter.mpr ⟨private_sub pr wr,used⟩,x,mem_filter.mpr ⟨private_sub pr dm.mark,dm.used⟩,wx⟩
  omega

theorem no_two_driven (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24)
    (pr : p ∈ R) (qr : q ∈ R) (pq : p ≠ q) (zz : z ∈ Z) (zp : z ∈ p) (zq : z ∈ q)
    (ps : p.card = 7) (six : (privateRow R p).card = 6)
    (dm : Driven R S p m x) (dn : Driven R S p n y)
    (mn : Disjoint m n) (xz : x ∈ Z) (yz : y ∈ Z) : False := by
  let B := X \ T.biUnion id
  have meet (l : F) (lr : l ∈ R) : (l ∩ T.biUnion id).card = 5 := by
    have f := (exact_rows h d e sep big pr qr pq zz zp zq).1 l lr
    rw [inter_comm] at f
    exact le_antisymm (e.cross_le (d.lines _ lr) (disjoint_left.mp sep lr))
      (f ▸ card_le_card (inter_subset_inter (Subset.rfl : l ⊆ l) (e.core h)))
  have off (l : F) (lr : l ∈ R) : (l \ T.biUnion id).card + 5 = l.card :=
    (meet l lr) ▸ card_sdiff_add_card_inter l (T.biUnion id)
  have pl := d.lines _ pr
  have eq : privateRow R p = p.erase z := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨ap,an⟩ := mem_sdiff.mp ha
      exact mem_erase.mpr ⟨fun az => an (mem_biUnion.mpr
        ⟨q,mem_erase.mpr ⟨pq.symm,qr⟩,az.symm ▸ zq⟩),ap⟩
    rw [card_erase_of_mem zp,ps,six]
  have pm {i : Point} (pi : i ∈ p) (ti : i ∉ T.biUnion id) : i ∈ privateRow R p := by
    rw [eq]
    exact mem_erase.mpr ⟨fun iz => ti (iz.symm ▸ e.core h zz),pi⟩
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (m \ T.biUnion id).card by
    have := off _ dm.mem
    rw [dm.size] at this
    omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (n \ T.biUnion id).card by
    have := off _ dn.mem
    rw [dn.size] at this
    omega)
  obtain ⟨um,uo⟩ := mem_sdiff.mp hu
  obtain ⟨vn,vo⟩ := mem_sdiff.mp hv
  have ub : u ∈ B := mem_sdiff.mpr ⟨(d.lines _ dm.mem).sub um,uo⟩
  have vb : v ∈ B := mem_sdiff.mpr ⟨(d.lines _ dn.mem).sub vn,vo⟩
  have avoid {i : Point} (hi : i ∈ p \ T.biUnion id) :
      i ∈ B ∧ i ∈ p ∧ ∃ t ∈ S i, t ∉ T ∧ u ∉ t ∧ v ∉ t := by
    obtain ⟨ip,io⟩ := mem_sdiff.mp hi
    have mark := pm ip io
    have bad {j : Point} (jz : j ∈ Z) : i ≠ j := fun ij => io (ij.symm ▸ e.core h jz)
    obtain ⟨t,ts,tm,tn⟩ := dm.avoids h d pr six dn mn mark
      (dm.no_other h d pr (bad xz) mark) (dn.no_other h d pr (bad yz) mark)
    refine ⟨mem_sdiff.mpr ⟨pl.sub ip,io⟩,ip,t,ts,?_,fun ut => disjoint_left.mp tm ut um,
      fun vt => disjoint_left.mp tn vt vn⟩
    intro yes
    obtain ⟨i',hi'⟩ := full_cross e (d.lines _ dm.mem) (disjoint_left.mp sep dm.mem)
      (meet _ dm.mem) yes
    exact disjoint_left.mp tm (mem_inter.mp hi').1 (mem_inter.mp hi').2
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (p \ T.biUnion id).card by
    have := off _ pr
    omega)
  obtain ⟨aw,ap,t,ta,nt,ut,vt⟩ := avoid ha
  obtain ⟨bw,bp,l,lb,nl,ul,vl⟩ := avoid hb
  exact spare_pair h e ub vb aw bw (fun uv => disjoint_left.mp mn (uv ▸ um) vn) ab pl ap bp
    (fun up => dm.toBar.notin (pm up uo) um) (fun vp => dn.toBar.notin (pm vp vo) vn)
    ta nt ut vt lb nl ul vl

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z p m n q : F} {R T : D} {S : Point → D} {z : Point}

/-- With a single overlap on a seven, at most one of the sixes
outside the overlapping pair can be used from the common set away from z. -/
theorem private_driver_limit (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24)
    (pr : p ∈ R) (qr : q ∈ R) (pq : p ≠ q) (zz : z ∈ Z) (zp : z ∈ p) (zq : z ∈ q)
    (ps : p.card = 7) (small : ∑ l ∈ R, l.card ≤ 31) :
    (((R.erase p).erase q).filter fun l =>
      l.card = 6 ∧ (users (Z.erase z) S l).Nonempty).card ≤ 1 := by
  let A := (R.erase p).erase q
  have meet : ¬Disjoint p q := fun dd => disjoint_left.mp dd zp zq
  have msub (l) (hl : l ∈ A) := mem_of_mem_erase (mem_of_mem_erase hl)
  have pm (l) (hl : l ∈ A) := Rate.erase_apart d small qr pr pq.symm
    (fun a => meet a.symm) (msub _ hl) (mem_erase.mp hl).1 pr pq
    (mem_erase.mp (mem_of_mem_erase hl)).1
  have eq : privateRow R p = p.erase z := by
    ext i
    constructor
    · intro h'
      obtain ⟨ip,i'⟩ := mem_sdiff.mp h'
      exact mem_erase.mpr ⟨fun iz => i' (mem_biUnion.mpr
        ⟨q,mem_erase.mpr ⟨pq.symm,qr⟩,iz.symm ▸ zq⟩),ip⟩
    intro h'
    obtain ⟨iz,ip⟩ := mem_erase.mp h'
    refine mem_sdiff.mpr ⟨ip,?_⟩
    intro bad
    obtain ⟨l,lr,il⟩ := mem_biUnion.mp bad
    by_cases lq : l = q
    · exact pq (same_line (d.lines _ pr) (d.lines _ qr) iz ip zp
        (lq ▸ (show i ∈ l from il)) zq)
    exact disjoint_left.mp (pm _ (mem_erase.mpr ⟨lq,lr⟩)) il ip
  have six : (privateRow R p).card = 6 := by rw [eq,card_erase_of_mem zp,ps]
  have get (l) (hl : l ∈ A) (sz : l.card = 6) (yes : (users (Z.erase z) S l).Nonempty) :
      ∃ i ∈ Z, Driven R S p l i := by
    obtain ⟨i,hi⟩ := yes
    obtain ⟨iz,li⟩ := mem_filter.mp hi
    obtain ⟨ne,ci⟩ := mem_erase.mp iz
    refine ⟨i,ci,⟨⟨msub _ hl,(mem_erase.mp (mem_of_mem_erase hl)).1,sz⟩,?_,li⟩⟩
    rw [eq]
    exact mem_erase.mpr ⟨ne,six_seven_hit h d (d.core h ci) (msub _ hl) sz li pr ps (pm _ hl)⟩
  by_contra! more
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp more
  obtain ⟨ar,sa,au⟩ := mem_filter.mp ha
  obtain ⟨br,sb,bu⟩ := mem_filter.mp hb
  obtain ⟨x,xz,dx⟩ := get _ ar sa au
  obtain ⟨y,yz,dy⟩ := get _ br sb bu
  have dis := Rate.erase_apart d small pr qr pq meet dx.mem dx.diff dy.mem dy.diff ab
  exact no_two_driven h d e sep big pr qr pq zz zp zq ps six dx dy dis xz yz

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


/- Profile -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a c l r m U : F} {R T : D} {S : Point → D} {z x : Point}

/-- A seven can be disjoint from at most one other seven. The rank-one
tangent argument forces pairwise disjointness, which costs 21 nodes. -/
theorem no_double_miss (h : Data X Z S)
    (al : SevenTrace X a) (cl : SevenTrace X c) (ll : SevenTrace X l)
    (ac : a ≠ c) (da : Disjoint l a) (dc : Disjoint l c) : False := by
  have dd := (MissEq.trans_gc7 h.gc al ll cl (.inr da.symm) (.inr dc)).resolve_left ac
  have diff (t : F) (dt : Disjoint l t) : l ≠ t := by
    rintro rfl
    have s := ll.2
    rw [show l = ∅ from disjoint_self.mp dt,card_empty] at s
    contradiction
  have three : ({l,a,c} : D).card = 3 := by
    rw [card_insert_of_notMem (by simp [diff _ da,diff _ dc] : l ∉ ({a,c} : D)),card_pair ac]
  have top := h.three ({l,a,c} : D) (by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ll.1
    · exact al.1
    exact cl.1) three
  simp only [biUnion_insert,singleton_biUnion,id_eq] at top
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨da,dc⟩),
    card_union_of_disjoint dd,al.2,cl.2,ll.2] at top
  omega

theorem unique_hit (small : (l ∩ U).card ≤ 1) (xl : x ∈ l) (xu : x ∈ U)
    (sub : r ⊆ U) (xr : x ∉ r) : Disjoint l r := by

  refine disjoint_left.mpr ?_
  intro y yl yr
  exact not_lt_of_ge small (one_lt_card.mpr ⟨x,mem_inter.mpr ⟨xl,xu⟩,y,
    mem_inter.mpr ⟨yl,sub yr⟩,fun e => xr (e.symm ▸ yr)⟩)

theorem one_hit_misses (_h : Data X Z S)
    (al : SevenTrace X a) (cl : SevenTrace X c) (_ll : SevenTrace X l)
    (ac : a ≠ c) (za : z ∈ a) (zc : z ∈ c) (zl : z ∉ l)
    (small : (l ∩ (a ∪ c ∪ r)).card ≤ 1) :
    Disjoint l a ∨ Disjoint l c := by
  by_cases da : Disjoint l a
  · exact .inl da
  obtain ⟨x,xl,xa⟩ := not_disjoint_iff.mp da
  have xc : x ∉ c := fun xc => ac (same_line al.1 cl.1 (show x ≠ z from fun e => zl (e ▸ xl)) xa za xc zc)
  exact .inr (unique_hit small xl (mem_union_left _ (mem_union_left _ xa))
    (subset_union_right.trans subset_union_left) xc)

/-- Two more sevens both spending only one node on the other three would
have to meet one another. The first pair then misses their common point on
at least one side. -/
theorem shared_cost (h : Data X Z S)
    (al : SevenTrace X a) (cl : SevenTrace X c) (ll : SevenTrace X l) (rl : SevenTrace X r)
    (ac : a ≠ c) (lr : l ≠ r) (ar : a ≠ r) (cr : c ≠ r)
    (za : z ∈ a) (zc : z ∈ c) (zl : z ∉ l)
    (s : (l ∩ (a ∪ c ∪ r)).card ≤ 1)
    (t : (r ∩ (a ∪ c ∪ l)).card ≤ 1) : False := by
  have meet : ¬Disjoint l r := by
    intro d
    rcases one_hit_misses h al cl ll ac za zc zl s with q|q
    · exact no_double_miss h al rl ll ar q d
    exact no_double_miss h cl rl ll cr q d
  obtain ⟨x,xl,xr⟩ := not_disjoint_iff.mp meet
  have need {u : F} (ul : SevenTrace X u) (su : u ⊆ a ∪ c) : x ∈ u := by
    by_contra out
    have dl := unique_hit s xl (mem_union_right _ xr) (su.trans subset_union_left) out
    have dr := unique_hit t xr (mem_union_right _ xl) (su.trans subset_union_left) out
    exact no_double_miss h ll rl ul lr dl.symm dr.symm
  exact ac (same_line al.1 cl.1 (show x ≠ z from fun e => zl (e ▸ xl))
    (need al subset_union_left) za (need cl subset_union_right) zc)

theorem four_overlap (h : Data X Z S)
    (al : SevenTrace X a) (cl : SevenTrace X c) (ll : SevenTrace X l) (rl : SevenTrace X r)
    (ac : a ≠ c) (lr : l ≠ r) (ar : a ≠ r) (cr : c ≠ r)
    (za : z ∈ a) (zc : z ∈ c) (zl : z ∉ l) :
    (a ∪ c ∪ l ∪ r).card ≤ 24 := by
  have first : (a ∪ c).card ≤ 13 := by
    have eq := card_union_add_card_inter a c
    rw [al.2,cl.2] at eq
    have pos : 0 < (a ∩ c).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨za,zc⟩⟩
    omega
  have triple {u : F} (ul : SevenTrace X u) : (a ∪ c ∪ u).card ≤ 19 := by
    have hit : 0 < (u ∩ (a ∪ c)).card := by
      by_contra! neg
      have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero neg))
      exact no_double_miss h al cl ul ac (d.mono_right subset_union_left)
        (d.mono_right subset_union_right)
    have eq := card_union_add_card_inter (a ∪ c) u
    rw [ul.2,inter_comm] at eq
    omega
  by_contra! many
  apply shared_cost h al cl ll rl ac lr ar cr za zc zl
  · have lim := triple rl
    have eq := card_union_add_card_inter (a ∪ c ∪ r) l
    rw [union_assoc,union_comm r l,← union_assoc,ll.2,inter_comm] at eq
    omega
  have lim := triple ll
  have eq := card_union_add_card_inter (a ∪ c ∪ l) r
  rw [rl.2,inter_comm] at eq
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a c l r m : F} {R T : D} {S : Point → D} {z : Point}

theorem last_row (h : Data X Z S)
    (al : SevenTrace X a) (cl : SevenTrace X c) (ll : SevenTrace X l) (rl : SevenTrace X r)
    (ac : a ≠ c) (lr : l ≠ r) (ar : a ≠ r) (cr : c ≠ r)
    (za : z ∈ a) (zc : z ∈ c) (zl : z ∉ l)
    (ml : IsLine X m) (eq : (a ∪ c ∪ l ∪ r ∪ m).card = 30) :
    6 ≤ m.card ∧ (m ∩ (a ∪ c ∪ l)).card ≤ 1 ∧
      (m.card = 6 → Disjoint m (a ∪ c ∪ l ∪ r)) := by
  have cap := h.cap _ ml
  have lim := four_overlap h al cl ll rl ac lr ar cr za zc zl
  have b := card_union_add_card_inter (a ∪ c ∪ l ∪ r) m
  rw [eq,inter_comm] at b
  have top := card_le_card (inter_subset_inter (Subset.rfl : m ⊆ m)
    (show a ∪ c ∪ l ⊆ a ∪ c ∪ l ∪ r from subset_union_left))
  exact ⟨by omega,by omega,fun _ => disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))⟩

theorem some_six (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (zz : z ∈ Z) (za : z ∈ a) (zc : z ∈ c) :
    ∃ l ∈ R, l.card = 6 := by
  by_contra! no
  have seven {l : F} (ld : l ∈ R) (lo : 6 ≤ l.card) : SevenTrace X l := by
    have := no _ ld
    have := h.cap _ (d.lines _ ld)
    exact ⟨d.lines _ ld,by omega⟩
  have al := seven ad (repeat_min h d ad cd ac za zc)
  have cl := seven cd (repeat_min h d cd ad ac.symm zc za)
  let A := (R.erase a).erase c
  have three : A.card = 3 := by
    unfold A
    rw [card_erase_of_mem (mem_erase.mpr ⟨ac.symm,cd⟩),card_erase_of_mem ad,d.five]
  have apart (t) (ht : t ∈ A) : t ≠ a ∧ t ≠ c ∧ t ∈ R ∧ z ∉ t := by
    obtain ⟨tc,et⟩ := mem_erase.mp ht
    obtain ⟨ta,tr⟩ := mem_erase.mp et
    refine ⟨ta,tc,tr,?_⟩
    intro zt
    have sz := (exact_rows h d e sep big ad cd ac zz za zc).2 z zz
    have sub := card_le_card (show ({t,a,c} : D) ⊆ R.filter (fun t => z ∈ t) from
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨tr,zt⟩,insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩)
    rw [sz,if_pos rfl,show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ac,rfl⟩] at sub
    omega
  have f := repeated_fives h d ad cd ac za zc
  have low := card_le_card (show A.filter (fun t => t.card = 5) ⊆ R.filter (fun t => t.card = 5)
    from fun _ ht => mem_filter.mpr ⟨(apart _ (mem_filter.mp ht).1).2.2.1,(mem_filter.mp ht).2⟩)
  have high : 1 < (A.filter (fun t => ¬ t.card = 5)).card := by
    have both := card_filter_add_card_filter_not (s:=A) (fun t => t.card = 5)
    unfold Rate.fives at f
    omega
  obtain ⟨l,hl,r,hr,lr⟩ := one_lt_card.mp high
  obtain ⟨la,ln⟩ := mem_filter.mp hl
  obtain ⟨ra,rn⟩ := mem_filter.mp hr
  have get {t : F} (ta : t ∈ A) (nf : t.card ≠ 5) : SevenTrace X t := by
    have tr := (apart _ ta).2.2.1
    have := (d.priv h tr).trans (card_le_card sdiff_subset)
    exact seven tr (by omega)
  have ll := get la ln
  have rl := get ra rn
  obtain ⟨m,hm,out⟩ := not_subset.mp (show ¬ A ⊆ ({l,r} : D) from by
    intro s
    have cap := card_le_card s
    rw [three,card_pair lr] at cap
    omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨dl,dl',_,zl⟩ := apart _ la
  obtain ⟨dr,dr',_,zr⟩ := apart _ ra
  obtain ⟨dm,dm',md,_⟩ := apart _ hm
  have shape : A = {l,r,m} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨la,insert_subset_iff.mpr
      ⟨ra,singleton_subset_iff.mpr hm⟩⟩)
      (by rw [three,show ({l,r,m} : D).card = 3 from card_eq_three.mpr ⟨l,r,m,lr,(Ne.symm out.1),(Ne.symm out.2),rfl⟩])
  have total : (a ∪ c ∪ l ∪ r ∪ m).card = 30 := by
    have eq : R = insert a (insert c A) := by
      unfold A
      rw [insert_erase (mem_erase.mpr ⟨ac.symm,cd⟩),insert_erase ad]
    have cnt := d.thirty
    rw [eq,shape] at cnt
    simpa only [biUnion_insert,singleton_biUnion,id_eq,union_assoc] using cnt
  obtain ⟨ms,mt,_⟩ := last_row h al cl ll rl ac lr dr.symm dr'.symm za zc zl (d.lines _ md) total
  have ml := seven md ms
  have alt : (a ∪ c ∪ m ∪ r ∪ l).card = 30 := by
    rw [show a ∪ c ∪ m ∪ r ∪ l = a ∪ c ∪ l ∪ r ∪ m from by simp only [union_left_comm,union_comm]]
    exact total
  have lt := (last_row h al cl ml rl ac out.2 dr.symm dr'.symm za zc
    (apart _ hm).2.2.2 ll.1 alt).2.1
  exact shared_cost h al cl ll ml ac (Ne.symm out.1) dm.symm dm'.symm za zc zl lt mt

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

/- Four -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a c l r m : F} {R T H : D} {S : Point → D} {z x : Point}

/-- A residual point of a family of five always lies on a three-node
residual secant. -/
theorem through_triple (h : Data X Z S) (e : Carrier X T)
    (xb : x ∈ X \ T.biUnion id) :
    ∃ t, IsLine X t ∧ x ∈ t ∧ (t ∩ (X \ T.biUnion id)).card = 3 := by
  let B := X \ T.biUnion id
  let M := (traces X).filter fun t => (t ∩ B).card = 3
  have six : B.card = 6 := e.out_count h
  obtain ⟨_,trip⟩ := Secants.triples h e
  change 9 ≤ ∑ t ∈ M, (t ∩ B).card.choose 2 at trip
  have val (t) (ht : t ∈ M) : (t ∩ B).card.choose 2 = 3 := by
    rw [(mem_filter.mp ht).2]
    decide
  rw [sum_congr rfl val,sum_const,smul_eq_mul] at trip
  obtain ⟨Q,qs,qc⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp qc
  have aa : a ∈ M := qs (by rw [eq]; simp)
  have bb : b ∈ M := qs (by rw [eq]; simp)
  have cc : c ∈ M := qs (by rw [eq]; simp)
  have line (t) (ht : t ∈ M) := trace_mem.mp (mem_filter.mp ht).1
  have size (t) (ht : t ∈ M) : (t ∩ B).card = 3 := (mem_filter.mp ht).2
  have bound {i j} (im : i ∈ M) (jm : j ∈ M) (ij : i ≠ j) :
      ((i ∩ B) ∩ (j ∩ B)).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
      ((line _ im).overlap (line _ jm) ij)
  have la := card_union_add_card_inter (a ∩ B) (b ∩ B)
  rw [size a aa,size b bb] at la
  have lb := card_union_add_card_inter (a ∩ B ∪ b ∩ B) (c ∩ B)
  have expand : (a ∩ B ∪ b ∩ B) ∩ (c ∩ B) = ((a ∩ B) ∩ (c ∩ B)) ∪ ((b ∩ B) ∩ (c ∩ B)) := by
    ext y
    simp only [mem_inter,mem_union]
    tauto
  rw [size c cc,expand] at lb
  have upper := (card_union_le ((a ∩ B) ∩ (c ∩ B)) ((b ∩ B) ∩ (c ∩ B))).trans
    (Nat.add_le_add (bound aa cc ac) (bound bb cc bc))
  have first := bound aa bb ab
  have full : a ∩ B ∪ b ∩ B ∪ c ∩ B = B := eq_of_subset_of_card_le
    (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
    (by omega)
  have hit : x ∈ a ∩ B ∪ b ∩ B ∪ c ∩ B := by rw [full];exact xb
  rcases mem_union.mp hit with hx|hx
  · rcases mem_union.mp hx with hx|hx
    · exact ⟨a,line _ aa,(mem_inter.mp hx).1,size _ aa⟩
    exact ⟨b,line _ bb,(mem_inter.mp hx).1,size _ bb⟩
  exact ⟨c,line _ cc,(mem_inter.mp hx).1,size _ cc⟩

theorem pencil_exact (lines : ∀ t ∈ H, IsLine X t) (through : ∀ t ∈ H, x ∈ t)
    {B : F} (xb : x ∈ B) :
    (∑ t ∈ H, ((t ∩ B).card - 1)) ≤ B.card - 1 := by
  have eq (t) (ht : t ∈ H) : (t ∩ B).card - 1 = (t.erase x ∩ B.erase x).card := by
    rw [← card_erase_of_mem (mem_inter.mpr ⟨through _ ht,xb⟩)]
    congr 1
    ext y
    simp only [mem_inter,mem_erase]
    tauto
  rw [sum_congr rfl eq,← card_erase_of_mem xb]
  exact pencil_nodes lines through _

/-- No four ordinary residual pairs in a GC₂ can be concurrent at a node
of the full set. -/
theorem no_concurrence (h : Data X Z S) (e : Carrier X T)
    (lines : ∀ t ∈ H, IsLine X t) (through : ∀ t ∈ H, x ∈ t)
    (pairs : ∀ t ∈ H, (t ∩ (X \ T.biUnion id)).card = 2)
    (sz : H.card = 4) : False := by
  let B := X \ T.biUnion id
  have six : B.card = 6 := e.out_count h
  by_cases xb : x ∈ B
  · obtain ⟨l,ll,xl,lh⟩ := through_triple h e xb
    have nl : l ∉ H := by intro p; rw [pairs _ p] at lh; contradiction
    have li (t) (ht : t ∈ insert l H) : IsLine X t := by
      rcases mem_insert.mp ht with rfl|ht
      · exact ll
      exact lines _ ht
    have th (t) (ht : t ∈ insert l H) : x ∈ t := by
      rcases mem_insert.mp ht with rfl|ht
      · exact xl
      exact through _ ht
    have bound := pencil_exact li th xb
    have cost (t) (ht : t ∈ H) : (t ∩ B).card - 1 = 1 := by
      rw [show (t ∩ B).card = 2 from pairs t ht]
    change (l ∩ B).card = 3 at lh
    rw [sum_insert nl,lh,sum_congr rfl cost,sum_const,smul_eq_mul,sz,six] at bound
    omega
  have bound := pencil_nodes lines through B
  have cost (t) (ht : t ∈ H) : (t.erase x ∩ B).card = 2 := by
    have eq : t.erase x ∩ B = t ∩ B := by
      ext y
      simp only [mem_inter,mem_erase]
      exact ⟨fun p => ⟨p.1.2,p.2⟩,fun p => ⟨⟨fun i => xb (i ▸ p.2),p.1⟩,p.2⟩⟩
    rw [eq]
    exact pairs _ ht
  rw [sum_congr rfl cost,sum_const,smul_eq_mul,sz,six] at bound
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a c : F} {R T H : D} {S : Point → D} {z : Point}

theorem four_ordinary (h : Data X Z S) (e : Carrier X T)
    (lines : ∀ t ∈ H, SevenTrace X t)
    (pairs : ∀ t ∈ H, (t ∩ (X \ T.biUnion id)).card = 2)
    (sz : H.card = 4) : (H.biUnion id).card ≤ 24 := by
  have meet : ∃ a ∈ H, ∃ c ∈ H, a ≠ c ∧ ¬Disjoint a c := by
    by_contra! apart
    obtain ⟨l,lh⟩ := card_pos.mp (show 0 < H.card by omega)
    obtain ⟨u,uh,v,vh,uv⟩ := one_lt_card.mp
      (show 1 < (H.erase l).card by rw [card_erase_of_mem lh,sz]; decide)
    obtain ⟨ul,uh⟩ := mem_erase.mp uh
    obtain ⟨vl,vh⟩ := mem_erase.mp vh
    exact no_double_miss h (lines _ uh) (lines _ vh) (lines _ lh) uv
      (apart _ lh _ uh ul.symm) (apart _ lh _ vh vl.symm)
  obtain ⟨u,uh,v,vh,uv,touch⟩ := meet
  obtain ⟨x,xu,xv⟩ := not_disjoint_iff.mp touch
  have ve : v ∈ H.erase u := mem_erase.mpr ⟨uv.symm,vh⟩
  have two : ((H.erase u).erase v).card = 2 := by
    rw [card_erase_of_mem ve,card_erase_of_mem uh,sz]
  obtain ⟨l,r,lr,rem⟩ := card_eq_two.mp two
  have decomp : H = {u,v,l,r} := by rw [← rem,insert_erase ve,insert_erase uh]
  obtain ⟨lv,lu,lh⟩ := (show l ≠ v ∧ l ≠ u ∧ l ∈ H from by
    have : l ∈ (H.erase u).erase v := by rw [rem];simp
    exact ⟨(mem_erase.mp this).1,mem_erase.mp (mem_of_mem_erase this)⟩)
  obtain ⟨rv,ru,rh⟩ := (show r ≠ v ∧ r ≠ u ∧ r ∈ H from by
    have : r ∈ (H.erase u).erase v := by rw [rem];simp
    exact ⟨(mem_erase.mp this).1,mem_erase.mp (mem_of_mem_erase this)⟩)
  by_cases xl : x ∈ l
  · by_cases xr : x ∈ r
    · exfalso
      refine no_concurrence h e (fun t ht => (lines _ ht).1) (x:=x) ?_ pairs sz
      intro t ht
      rw [decomp] at ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> assumption
    have cap := four_overlap h (lines _ uh) (lines _ vh) (lines _ rh) (lines _ lh)
      uv lr.symm lu.symm lv.symm xu xv xr
    rw [decomp]
    simpa only [biUnion_insert,singleton_biUnion,id_eq,union_assoc,union_left_comm,union_comm] using cap
  have cap := four_overlap h (lines _ uh) (lines _ vh) (lines _ lh) (lines _ rh)
    uv lr ru.symm rv.symm xu xv xl
  rw [decomp]
  simpa only [biUnion_insert,singleton_biUnion,id_eq,union_assoc] using cap

theorem four_sevens (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (zz : z ∈ Z) (za : z ∈ a) (zc : z ∈ c)
    (sz : Rate.sevens R = 4) :
    a.card = 7 ∧ c.card = 7 ∧ ∃ m ∈ R, m.card = 6 ∧ Disjoint m ((R.erase m).biUnion id) := by
  let H := R.filter (fun t => t.card = 7)
  change H.card = 4 at sz
  have lines (t) (ht : t ∈ H) : SevenTrace X t :=
    ⟨d.lines _ (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have pairs (t) (ht : t ∈ H) : (t ∩ (X \ T.biUnion id)).card = 2 := by
    obtain ⟨tr,ts⟩ := mem_filter.mp ht
    have low := (exact_rows h d e sep big ad cd ac zz za zc).1 t tr
    rw [inter_comm] at low
    have le := card_le_card (inter_subset_inter (Subset.rfl : t ⊆ t) (e.core h))
    have cap := e.cross_le (d.lines _ tr) (disjoint_left.mp sep tr)
    rw [show t ∩ (X \ T.biUnion id) = t \ T.biUnion id from by
      ext y
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,(d.lines _ tr).sub p.1,p.2⟩⟩]
    have := card_sdiff_add_card_inter t (T.biUnion id)
    omega
  have cost := four_ordinary h e lines pairs sz
  have sub : H ⊆ R := filter_subset ..
  obtain ⟨m,rem⟩ := card_eq_one.mp (show (R \ H).card = 1 by
    rw [card_sdiff_of_subset sub,d.five,sz])
  obtain ⟨mr,mn⟩ := mem_sdiff.mp (show m ∈ R \ H by rw [rem];simp)
  have eq : R.erase m = H := by
    symm
    exact eq_of_subset_of_card_le
      (fun t ht => mem_erase.mpr ⟨fun e => mn (e ▸ ht),sub ht⟩)
      (by rw [card_erase_of_mem mr,d.five,sz])
  have total : m ∪ H.biUnion id = R.biUnion id := by
    rw [← eq,← show id m = m from rfl,← biUnion_insert,id_eq,insert_erase mr]
  have sum := card_union_add_card_inter m (H.biUnion id)
  rw [total,d.thirty] at sum
  have top := h.cap _ (d.lines _ mr)
  have no : m.card ≠ 7 := fun s => mn (mem_filter.mpr ⟨mr,s⟩)
  have ms : m.card = 6 := by omega
  have dis : Disjoint m (H.biUnion id) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have get {u v : F} (ur : u ∈ R) (vr : v ∈ R) (uv : u ≠ v) (zu : z ∈ u) (zv : z ∈ v) :
      u.card = 7 := by
    have um : u ≠ m := by
      rintro rfl
      exact disjoint_left.mp dis zu (mem_biUnion.mpr ⟨v,eq ▸ mem_erase.mpr ⟨uv.symm,vr⟩,zv⟩)
    exact (lines _ (eq ▸ mem_erase.mpr ⟨um,ur⟩)).2
  exact ⟨get ad cd ac za zc,get cd ad ac.symm zc za,m,mr,ms,by rw [eq];exact dis⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

/- Tangent -/
/- Pair comparison and common-factor test adapted from W25APair. -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l : F} {R C' : D} {S : Point → D} {x y : Point} {u : F → Equation}
theorem private_F {P : Curve} (car : Carrier X R) (qr : q ∈ R)
    (five : (privateRow R q).card = 5) (qx : x ∈ privateRow R q)
    (degree : P.totalDegree ≤ 3)
    (zero : ∀ p ∈ privateRow R q, p ≠ x → valAt p P = 0) : valAt x P = 0 := by
  obtain ⟨e,good,hq⟩ := car.lines _ qr
  have throughq : ∀ p ∈ privateRow R q, through e p := by
    intro p hp
    have pq : p ∈ q := (mem_sdiff.mp hp).1
    rw [hq] at pq
    exact (mem_filter.mp pq).2
  have divides := line_dvd_zeros good degree (R:=(privateRow R q).erase x)
    (by rw [card_erase_of_mem qx,five];decide)
    (fun p hp => throughq _ (mem_of_mem_erase hp))
    (fun p hp => zero _ (mem_of_mem_erase hp) (mem_erase.mp hp).1)
  obtain ⟨r,hr⟩ := divides
  rw [hr,map_mul,(form_through ..).mpr (throughq _ qx),zero_mul]

/-- A defect-one normalisation for two private points of a row, allowing
intersections elsewhere in the family. -/
theorem pair_cubic (h : Data X Z S) (car : Carrier X R) (qr : q ∈ R)
    (five : (privateRow R q).card = 5) (qx : x ∈ privateRow R q) (qy : y ∈ privateRow R q)
    (xy : x ≠ y) (hu : Eqs X u) :
    ∃ P : Curve, P.totalDegree ≤ 3 ∧ valAt x P ≠ 0 ∧ valAt y P ≠ 0 ∧
      (∀ p ∈ X \ R.biUnion id, valAt p P = 0) ∧
      (∀ p ∈ privateRow R q, p ≠ x → p ≠ y → valAt p P = 0) ∧
      ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
        lp u (R.erase q) * P = MvPolynomial.C a * lp u (S x) + MvPolynomial.C b * lp u (S y) := by
  let K := ((privateRow R q).erase x).erase y
  have num : K.card = 3 := by
    unfold K
    rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,qy⟩),card_erase_of_mem qx,five]
  have bound := card_union_le (X \ R.biUnion id) K
  rw [car.out_count h,num] at bound
  obtain ⟨P,ne,deg,van⟩ := small_vanishing 3 ((X \ R.biUnion id) ∪ K) (by omega)
  have on (p) (hp : p ∈ privateRow R q) (a : p ≠ x) (b : p ≠ y) : valAt p P = 0 :=
    van p (mem_union_right _ (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hp⟩⟩))
  have off (p) (hp : p ∈ X \ R.biUnion id) : valAt p P = 0 := van p (mem_union_left _ hp)
  let G := lp u (R.erase q) * P
  have trs (t) (ht : t ∈ R.erase q) := car.lines t (mem_of_mem_erase ht)
  have gd : G.totalDegree ≤ 7 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [show (lp u (R.erase q)).totalDegree = _ from partner_product
      (fun t ht => (hu t (trs t ht)).1),card_erase_of_mem qr,car.five]
    omega
  have zv (p) (hp : p ∈ X) (a : p ≠ x) (b : p ≠ y) : valAt p G = 0 := by
    rw [show G = _ * P from rfl,map_mul,mul_eq_zero,hu.zero trs hp]
    by_cases pr : p ∈ R.biUnion id
    · rw [private_part car qr] at pr
      exact (mem_union.mp pr).imp_right fun e => on p e a b
    exact .inr (off p (mem_sdiff.mpr ⟨hp,pr⟩))
  have xx := car.sub (private_sub qr qx)
  have yy := car.sub (private_sub qr qy)
  have notboth (a : valAt x P = 0) (b : valAt y P = 0) : False := by
    have gg : G = 0 := by
      apply vanishing_zero h.gc G gd
      intro p hp
      by_cases px : p = x
      · subst p; unfold G; rw [map_mul,a,mul_zero]
      by_cases py : p = y
      · subst p; unfold G; rw [map_mul,b,mul_zero]
      exact zv p hp px py
    have gn : lp u (R.erase q) ≠ 0 :=
      prod_ne_zero_iff.mpr fun t ht => form_ne_zero (hu t (trs t ht)).1
    exact ne ((mul_eq_zero.mp gg).resolve_left gn)
  have px : valAt x P ≠ 0 := by
    intro e
    apply notboth e
    apply private_F car qr five qy deg
    intro p hp py
    by_cases xx : p = x
    · exact xx.symm ▸ e
    exact on _ hp xx py
  have py : valAt y P ≠ 0 := by
    intro e
    apply notboth _ e
    apply private_F car qr five qx deg
    intro p hp pxx
    by_cases yy : p = y
    · exact yy.symm ▸ e
    exact on _ hp pxx yy
  obtain ⟨dx,hx⟩ := cover_product h.cov hu xx
  obtain ⟨dy,hy⟩ := cover_product h.cov hu yy
  have vx := mt (hx x xx).mp (not_ne_iff.mpr rfl)
  have vy := mt (hy y yy).mp (not_ne_iff.mpr rfl)
  let a := valAt x G / valAt x (lp u (S x))
  let b := valAt y G / valAt y (lp u (S y))
  have gx : valAt x G ≠ 0 := by
    unfold G;rw [ne_eq,map_mul,mul_eq_zero,hu.zero trs xx]
    exact not_or.mpr ⟨(mem_sdiff.mp qx).2,px⟩
  have gy : valAt y G ≠ 0 := by
    unfold G;rw [ne_eq,map_mul,mul_eq_zero,hu.zero trs yy]
    exact not_or.mpr ⟨(mem_sdiff.mp qy).2,py⟩
  refine ⟨P,deg,px,py,off,on,a,b,div_ne_zero gx vx,div_ne_zero gy vy,?_⟩
  rw [← sub_eq_zero]
  apply vanishing_zero h.gc
  · refine (totalDegree_sub _ _).trans (max_le gd ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · simpa using dx
    simpa using dy
  intro p hp
  change valAt p (G - _) = _
  rw [map_sub,sub_eq_zero,map_add,map_mul,map_mul,map_mul,show valAt p (MvPolynomial.C a) = a by
    simp [valAt],show valAt p (MvPolynomial.C b) = b by simp [valAt]]
  rw [← map_mul (valAt p)]
  change valAt p G = _
  by_cases ex : p = x
  · subst p
    rw [(hy x xx).mpr xy,mul_zero,add_zero]
    exact (div_mul_cancel₀ _ vx).symm
  rw [(hx p hp).mpr ex,mul_zero,zero_add]
  by_cases ey : p = y
  · subst p; exact (div_mul_cancel₀ _ vy).symm
  rw [(hy p hp).mpr ey,mul_zero,zv p hp ex ey]
end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l : F} {R C' : D} {S : Point → D} {x y : Point} {u : F → Equation}

theorem private_all (h : Data X Z S) (car : Carrier X R) (qr : q ∈ R)
    (five : (privateRow R q).card = 5) (qx : x ∈ privateRow R q)
    (mr : m ∈ R) (mx : m ∈ S x) :
    privateRow R q ⊆ users (R.biUnion id) S m := by
  have xx := car.sub (private_sub qr qx)
  have ml := car.lines _ mr
  have mq : m ≠ q := by
    intro eq
    have yes : x ∈ (S x).biUnion id :=
      mem_biUnion.mpr ⟨m,mx,eq.symm ▸ (mem_sdiff.mp qx).1⟩
    rw [(h.cov x xx).2.2] at yes
    exact notMem_erase _ _ yes
  intro y qy
  refine mem_filter.mpr ⟨private_sub qr qy,?_⟩
  by_cases e : x = y
  · exact e ▸ mx
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨P,_,_,_,_,_,a,b,_,nb,eq⟩ := pair_cubic h car qr five qx qy e hu
  have dd : form (u m) ∣ lp u (R.erase q) * P :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_erase.mpr ⟨mq,mr⟩)) _
  rw [eq] at dd
  have bd : form (u m) ∣ MvPolynomial.C b * lp u (S y) :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_prod_of_mem _ mx) _)).mp dd
  have pr := form_prime (hu m ml).1
  have no : ¬form (u m) ∣ MvPolynomial.C b :=
    fun d => pr.not_isUnit (isUnit_of_dvd_unit d ((isUnit_iff_ne_zero.mpr nb).map MvPolynomial.C))
  exact hu.dvd (h.cov y (car.sub (private_sub qr qy))).2.1 ml ((pr.dvd_mul.mp bd).resolve_left no)

theorem private_peak (h : Data X Z S) (car : Carrier X R) (qr : q ∈ R)
    (five : (privateRow R q).card = 5) (qx : x ∈ privateRow R q)
    (mr : m ∈ R) (mx : m ∈ S x) : m.card = 7 ∧ (users X S m).card = 11 := by
  have cnt := card_le_card (private_all h car qr five qx mr mx)
  have lim := h.lim m (car.lines _ mr)
  have h1 := car.users_inside h mr
  split_ifs at lim <;> omega

theorem share_marks (h : Data X Z S) (car : Carrier X R) (qr : q ∈ R)
    (five : (privateRow R q).card = 5) (qx : x ∈ privateRow R q) (qy : y ∈ privateRow R q)
    (xy : x ≠ y) (mr : m ∉ R) (mx : m ∈ S x) (my : m ∈ S y) :
    (m ∩ privateRow R q).Nonempty ∧ (m ∩ (X \ R.biUnion id)).Nonempty := by
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨P,deg,px,_,vf,vq,a,b,_,_,eq⟩ := pair_cubic h car qr five qx qy xy hu
  have xx := car.sub (private_sub qr qx)
  have ml := (h.cov x xx).2.1 _ mx
  have dd : form (u m) ∣ lp u (R.erase q) * P := by
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_prod_of_mem _ mx) _)
      (dvd_mul_of_dvd_right (dvd_prod_of_mem _ my) _)
  have pm := (hu m ml).1
  have notT : ¬form (u m) ∣ lp u (R.erase q) :=
    fun d => mr (mem_of_mem_erase (hu.dvd (fun t ht => car.lines _ (mem_of_mem_erase ht)) ml d))
  obtain ⟨Q,pe⟩ := ((form_prime pm).dvd_mul.mp dd).resolve_left notT
  have nq : Q ≠ 0 := by
    intro z
    rw [pe,z,mul_zero,map_zero] at px
    contradiction
  have dq : Q.totalDegree ≤ 2 := by
    rw [pe,totalDegree_mul_of_isDomain (form_ne_zero pm) nq,form_deg pm] at deg
    omega
  have liftQ (p : Point) (hp : p ∈ X) (mp : p ∉ m) (vp : valAt p P = 0) :
      valAt p Q = 0 := by
    rw [pe,map_mul,mul_eq_zero,hu.mem ml hp] at vp
    exact vp.resolve_left mp
  constructor
  · by_contra none
    let K := ((privateRow R q).erase x).erase y
    have num : K.card = 3 := by
      unfold K
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,qy⟩),card_erase_of_mem qx,five]
    have qs : K ⊆ privateRow R q := (erase_subset _ _).trans (erase_subset _ _)
    have hits (p) (hp : p ∈ privateRow R q) : through (u q) p :=
      (form_through ..).mp ((hu.mem (car.lines _ qr) (car.sub (private_sub qr hp))).mpr
        (mem_sdiff.mp hp).1)
    have dv : form (u q) ∣ Q := by
      apply line_dvd_zeros (hu q (car.lines _ qr)).1 dq (R:=K) (by omega)
        (fun p hp => hits p (qs hp))
      intro p hp
      exact liftQ p (car.sub (private_sub qr (qs hp)))
        (fun mp => none ⟨p,mem_inter.mpr ⟨mp,qs hp⟩⟩)
        (vq p (qs hp) (mem_erase.mp (mem_of_mem_erase hp)).1 (mem_erase.mp hp).1)
    obtain ⟨T,t⟩ := dv
    rw [pe,t,map_mul,map_mul,(form_through ..).mpr (hits _ qx),zero_mul,mul_zero] at px
    contradiction
  by_contra none
  apply nq
  apply vanishing_zero (car.residual h) Q dq
  intro p hp
  exact liftQ p (mem_sdiff.mp hp).1 (fun mp => none ⟨p,mem_inter.mpr ⟨mp,hp⟩⟩) (vf _ hp)
end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z a c p t l : F} {R : D} {S : Point → D} {x y z w : Point} {u : F → Equation}

theorem add_jet (v : Equation) (z : Point) (P Q : Curve) :
    jet v z (P + Q) = jet v z P + jet v z Q := by
  unfold jet
  simp only [map_add]
  ring

theorem product_erase (u : F → Equation) (tr : t ∈ R) :
    lp u R = form (u t) * lp u (R.erase t) := by
  unfold lp
  exact (mul_prod_erase R (fun s => form (u s)) tr).symm

theorem repeated_jet (d : Carrier X R) (hu : Eqs X u)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (za : z ∈ a) (zc : z ∈ c) (zp : z ∉ p)
    (v : Equation) (P : Curve) :
    jet v z (lp u (R.erase p) * P) = 0 := by
  have zz := (d.lines _ ad).sub za
  have an : a ≠ p := fun e => zp (e ▸ za)
  have cn : c ≠ p := fun e => zp (e ▸ zc)
  have ar : a ∈ R.erase p := mem_erase.mpr ⟨an,ad⟩
  have cr : c ∈ (R.erase p).erase a := mem_erase.mpr ⟨ac.symm,mem_erase.mpr ⟨cn,cd⟩⟩
  rw [product_erase u ar,product_erase u cr,jet_mul,jet_mul,map_mul,map_mul,
    (hu.mem (d.lines _ ad) zz).mpr za,(hu.mem (d.lines _ cd) zz).mpr zc]
  ring

theorem own_jet (h : Data X Z S) (hu : Eqs X u) (xx : x ∈ X)
    (tx : t ∈ S x) (zt : z ∈ t) : jet (u t) z (lp u (S x)) = 0 := by
  have tl := (h.cov _ xx).2.1 _ tx
  rw [product_erase u tx,jet_mul,jet_form,(hu.mem tl (tl.sub zt)).mpr zt]
  ring

theorem use_of_jet (h : Data X Z S) (hu : Eqs X u) (xx : x ∈ X)
    (tl : IsLine X t) (zt : z ∈ t)
    (one : ((S x).filter (fun l => z ∈ l)).card = 1)
    (zero : jet (u t) z (lp u (S x)) = 0) : t ∈ S x := by
  obtain ⟨l,eq⟩ := card_eq_one.mp one
  obtain ⟨lx,zl⟩ := mem_filter.mp (show l ∈ (S x).filter (fun q => z ∈ q) by rw [eq]; simp)
  have ll := (h.cov _ xx).2.1 _ lx
  have zz := tl.sub zt
  have rem : valAt z (lp u ((S x).erase l)) ≠ 0 := by
    rw [Ne,hu.zero (fun m hm => (h.cov _ xx).2.1 _ (mem_of_mem_erase hm)) zz]
    intro hit
    obtain ⟨m,hm,zm⟩ := mem_biUnion.mp hit
    have here : m ∈ (S x).filter (fun q => z ∈ q) :=
      mem_filter.mpr ⟨mem_of_mem_erase hm,zm⟩
    rw [eq,mem_singleton] at here
    exact (mem_erase.mp hm).1 here
  rw [product_erase u lx,jet_mul,jet_form,(hu.mem ll zz).mpr zl,zero_mul,add_zero,
    mul_eq_zero] at zero
  have dvd := line_dvd_form (hu t tl).1 ((form_through ..).mp ((hu.mem tl zz).mpr zt))
    ((form_through ..).mp ((hu.mem ll zz).mpr zl)) (zero.resolve_right rem)
  exact (hu.same tl ll dvd).symm ▸ lx

theorem five_shared (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (za : z ∈ a) (zc : z ∈ c) (zp : z ∉ p)
    (pr : p ∈ R) (five : (privateRow R p).card = 5)
    (px : x ∈ privateRow R p) (py : y ∈ privateRow R p) (tx : t ∈ S x) (zt : z ∈ t)
    (one : ((S y).filter (fun l => z ∈ l)).card = 1) : t ∈ S y := by
  by_cases xy : x = y
  · exact xy ▸ tx
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨P,_,_,_,_,_,i,j,_,nj,eq⟩ := pair_cubic h d pr five px py xy hu
  have xx := d.sub (private_sub pr px)
  have yy := d.sub (private_sub pr py)
  have v := repeated_jet d hu ad cd ac za zc zp (u t) P
  rw [eq,add_jet,jet_scalar,jet_scalar,own_jet h hu xx tx zt,mul_zero,zero_add,
    mul_eq_zero] at v
  exact use_of_jet h hu yy ((h.cov _ xx).2.1 _ tx) zt one (v.resolve_left nj)

theorem six_shared (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (za : z ∈ a) (zc : z ∈ c) (zp : z ∉ p)
    (pr : p ∈ R) (six : (privateRow R p).card = 6)
    (px : x ∈ privateRow R p) (py : y ∈ privateRow R p) (pw : w ∈ privateRow R p)
    (xy : x ≠ y) (tx : t ∈ S x) (ty : t ∈ S y) (zt : z ∈ t)
    (one : ((S w).filter (fun l => z ∈ l)).card = 1) : t ∈ S w := by
  by_cases wx : w = x
  · exact wx.symm ▸ tx
  by_cases wy : w = y
  · exact wy.symm ▸ ty
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨P,i,j,k,nk,eq⟩ := triple_cubic h d pr six px py pw xy wx wy hu
  have xx := d.sub (private_sub pr px)
  have yy := d.sub (private_sub pr py)
  have ww := d.sub (private_sub pr pw)
  have v := repeated_jet d hu ad cd ac za zc zp (u t) P
  rw [eq,add_jet,add_jet,jet_scalar,jet_scalar,jet_scalar,own_jet h hu xx tx zt,
    own_jet h hu yy ty zt,mul_zero,mul_zero,zero_add,zero_add,mul_eq_zero] at v
  exact use_of_jet h hu ww ((h.cov _ xx).2.1 _ tx) zt one (v.resolve_left nk)

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a c p t l : F} {R T : D} {S : Point → D} {x y z w : Point}

theorem common_private (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (zz : z ∈ Z) (za : z ∈ a) (zc : z ∈ c)
    (pr : p ∈ R) (zp : z ∉ p) : Z ∩ p ⊆ privateRow R p := by
  intro i hi
  obtain ⟨iz,ip⟩ := mem_inter.mp hi
  have eq := (exact_rows h d e sep big ad cd ac zz za zc).2 i iz
  rw [if_neg (show i ≠ z from fun s => zp (s ▸ ip)),add_zero] at eq
  refine mem_sdiff.mpr ⟨ip,?_⟩
  intro more
  obtain ⟨q,qr,iq⟩ := mem_biUnion.mp more
  have two : 1 < (R.filter (fun t => i ∈ t)).card := one_lt_card.mpr
    ⟨q,mem_filter.mpr ⟨mem_of_mem_erase qr,iq⟩,p,mem_filter.mpr ⟨pr,ip⟩,(mem_erase.mp qr).1⟩
  omega

theorem private_pin (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (pr : p ∈ R) (zp : z ∉ p) (five : (privateRow R p).card = 5)
    (one : ∀ i ∈ privateRow R p, ((S i).filter (fun q => z ∈ q)).card = 1) :
    ∃ t, Pin X R S t p ∧ z ∈ t := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (privateRow R p).card by omega)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((S x).filter (fun q => z ∈ q)).card by
    rw [one _ hx]; decide)
  obtain ⟨tx,zt⟩ := mem_filter.mp ht
  have use (i) (hi : i ∈ privateRow R p) := five_shared h d ad cd ac za zc zp pr five
    hx hi tx zt (one _ hi)
  have tr : t ∈ R := by
    by_contra out
    obtain ⟨i,hit⟩ := (share_marks h d pr five hx hy xy out tx (use _ hy)).1
    obtain ⟨it,ip⟩ := mem_inter.mp hit
    have cov : i ∈ (S i).biUnion id := mem_biUnion.mpr ⟨t,use _ ip,it⟩
    rw [(h.cov _ (d.sub (private_sub pr ip))).2.2] at cov
    exact notMem_erase _ _ cov
  obtain ⟨sz,us⟩ := private_peak h d pr five hx tr tx
  obtain ⟨q,pin⟩ := pin_exists h d tr sz us
  have eq : p = q := by
    have hq : x ∈ users (R.biUnion id) S t := mem_filter.mpr ⟨private_sub pr hx,tx⟩
    rw [pin.privateEq] at hq
    by_contra ne
    exact (mem_sdiff.mp hq).2 (mem_biUnion.mpr
      ⟨p,mem_erase.mpr ⟨ne,pr⟩,(mem_sdiff.mp hx).1⟩)
  exact ⟨t,eq.symm ▸ pin,zt⟩

theorem both_seven (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (zz : z ∈ Z) (za : z ∈ a) (zc : z ∈ c)
    (pr : p ∈ R) (zp : z ∉ p) (five : (privateRow R p).card = 5)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1) :
    a.card = 7 ∧ c.card = 7 ∧ (Pin X R S a p ∨ Pin X R S c p) := by
  have num := (exact_rows h d e sep big ad cd ac zz za zc).1 p pr
  have sub : privateRow R p ⊆ Z ∩ p :=
    (eq_of_subset_of_card_le (common_private h d e sep big ad cd ac zz za zc pr zp)
      (by omega)).symm.subset
  obtain ⟨t,pin,zt⟩ := private_pin h d ad cd ac za zc pr zp five (fun i hi =>
    single _ (mem_erase.mpr ⟨fun e => zp (e ▸ (mem_inter.mp (sub hi)).2),(mem_inter.mp (sub hi)).1⟩))
  have high (m : F) (mr : m ∈ R) (zm : z ∈ m) (low : 6 ≤ m.card) : m.card = 7 := by
    have no : m.card ≠ 6 := fun ms => disjoint_left.mp
      (pin.apart mr (fun eq => zp (eq ▸ zm)) ms) zt zm
    have := h.cap _ (d.lines _ mr)
    omega
  refine ⟨high _ ad za (repeat_min h d ad cd ac za zc),
    high _ cd zc (repeat_min h d cd ad ac.symm zc za),?_⟩
  by_cases ta : t = a
  · exact .inl (ta ▸ pin)
  by_cases tc : t = c
  · exact .inr (tc ▸ pin)
  have n := (exact_rows h d e sep big ad cd ac zz za zc).2 z zz
  have b := card_le_card (show ({t,a,c} : D) ⊆ R.filter (fun q => z ∈ q) from
    insert_subset_iff.mpr ⟨mem_filter.mpr ⟨pin.lr,zt⟩,insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩)
  rw [n,if_pos rfl,show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ac,rfl⟩] at b
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

/- Quad -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial Module
open scoped Classical
variable {X Z B W t p a c : F} {R T : D} {S : Point → D} {x y z w : Point}

/-- Independent restrictions to a subset cost at least as many free samples
on a GC set, uniformly in the degree. -/
theorem free_samples {n : ℕ} (gc : IsGC n B)
    (sep : ∀ i ∈ W, ∃ P : Curve, P.totalDegree ≤ n ∧ valAt i P ≠ 0 ∧
      (∀ j ∈ W, j ≠ i → valAt j P = 0) ∧ ∀ j ∈ B \ t, valAt j P = 0) :
    W.card ≤ (B ∩ t).card := by
  choose P deg nz vanish off using fun i : ↥W => sep i.val i.property
  let g (i : ↥W) : DSpace n := ⟨P i,(mem_restrictTotalDegree _ _ _).mpr (deg i)⟩
  let L : (↥W → ℝ) →ₗ[ℝ] DSpace n := {
    toFun := fun f => ∑ i, f i • g i
    map_add' := by
      intro f k
      simp only [Pi.add_apply,add_smul,sum_add_distrib]
    map_smul' := by
      intro a f
      simp only [Pi.smul_apply,smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul] }
  have atPoint (f : ↥W → ℝ) (j : Point) :
      valAt j (L f).val = ∑ i, f i * valAt j (P i) := by
    change valAt j ((DSpace n).subtype (∑ i, f i • g i)) = _
    simp only [map_sum,map_smul,smul_eq_mul,g,Submodule.subtype_apply]
  have inj : Function.Injective ((samples (B ∩ t) n).comp L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have zero : L f = 0 := by
      apply interpolation_inj gc
      rw [map_zero]
      funext j
      change valAt j.val (L f).val = 0
      by_cases jt : j.val ∈ t
      · exact congrFun hf ⟨j.val,mem_inter.mpr ⟨j.property,jt⟩⟩
      rw [atPoint]
      exact sum_eq_zero fun i _ => by rw [off i _ (mem_sdiff.mpr ⟨j.property,jt⟩),mul_zero]
    funext i
    have s := atPoint f i.val
    rw [zero,Submodule.coe_zero,map_zero,sum_eq_single i] at s
    · exact (mul_eq_zero.mp s.symm).resolve_right (nz i)
    · intro j _ ji
      rw [vanish j _ i.property (fun eq => ji (Subtype.ext eq.symm)),mul_zero]
    simp
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi,Fintype.card_coe] using bound

theorem quad_private (h : Data X Z S) (d : Carrier X R)
    (pr : p ∈ R) (six : (privateRow R p).card = 6)
    (px : x ∈ privateRow R p) (py : y ∈ privateRow R p) (pw : w ∈ privateRow R p)
    (xy : x ≠ y) (wx : w ≠ x) (wy : w ≠ y) (tr : t ∉ R)
    (tx : t ∈ S x) (ty : t ∈ S y) (tw : t ∈ S w) :
    ∃ Q : Curve, Q.totalDegree ≤ 2 ∧ valAt w Q ≠ 0 ∧
      (∀ j ∈ privateRow R p, j ≠ x → j ≠ y → j ≠ w → j ∉ t → valAt j Q = 0) ∧
      ∀ j ∈ (X \ R.biUnion id) \ t, valAt j Q = 0 := by
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨P,i,j,k,nk,eq⟩ := triple_cubic h d pr six px py pw xy wx wy hu
  have xx := d.sub (private_sub pr px)
  have yy := d.sub (private_sub pr py)
  have ww := d.sub (private_sub pr pw)
  have tl := (h.cov _ xx).2.1 _ tx
  have lines (m) (hm : m ∈ R.erase p) := d.lines _ (mem_of_mem_erase hm)
  have dv : form (u t) ∣ lp u (R.erase p) * P := by
    rw [eq]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_prod_of_mem _ tx) _)
      (dvd_mul_of_dvd_right (dvd_prod_of_mem _ ty) _))
      (dvd_mul_of_dvd_right (dvd_prod_of_mem _ tw) _)
  obtain ⟨Q,hq⟩ := ((form_prime (hu _ tl).1).dvd_mul.mp dv).resolve_left
    (fun bad => tr (mem_of_mem_erase (hu.dvd lines tl bad)))
  let A := insert t (R.erase p)
  have outside : t ∉ R.erase p := fun ht => tr (mem_of_mem_erase ht)
  have al (m) (hm : m ∈ A) : IsLine X m := by
    rcases mem_insert.mp hm with rfl|hm
    · exact tl
    exact lines _ hm
  have rel : lp u A * Q = C i * lp u (S x) + C j * lp u (S y) + C k * lp u (S w) := by
    rw [← eq,hq]
    unfold A lp
    rw [prod_insert outside]
    ring
  obtain ⟨dx,hx⟩ := cover_product h.cov hu xx
  obtain ⟨dy,hy⟩ := cover_product h.cov hu yy
  obtain ⟨dw,hw⟩ := cover_product h.cov hu ww
  have nz : valAt w (lp u A * Q) ≠ 0 := by
    rw [rel,map_add,map_add,map_mul,map_mul,map_mul,(hx _ ww).mpr wx,(hy _ ww).mpr wy,
      mul_zero,mul_zero,add_zero,zero_add,show valAt w (C k) = k by simp [valAt]]
    exact mul_ne_zero nk (mt (hw w ww).mp (not_ne_iff.mpr rfl))
  have nf : lp u A * Q ≠ 0 := fun eq => nz (by rw [eq,map_zero])
  obtain ⟨na,nq⟩ := mul_ne_zero_iff.mp nf
  have val (v : Point) (vx : v ∈ X) (a : v ≠ x) (b : v ≠ y) (c : v ≠ w)
      (vo : v ∉ (R.erase p).biUnion id) (vt : v ∉ t) : valAt v Q = 0 := by
    have zero : valAt v (lp u A * Q) = 0 := by
      rw [rel,map_add,map_add,map_mul,map_mul,map_mul,(hx _ vx).mpr a,(hy _ vx).mpr b,
        (hw _ vx).mpr c,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
    rw [map_mul,mul_eq_zero,hu.zero al vx] at zero
    apply zero.resolve_left
    unfold A
    rw [biUnion_insert,id_eq]
    exact fun mem => vo ((mem_union.mp mem).resolve_left vt)
  refine ⟨Q,?_,fun e => nz (by rw [map_mul,e,mul_zero]),fun v hv a b c vt =>
    val v (d.sub (private_sub pr hv)) a b c (mem_sdiff.mp hv).2 vt,?_⟩
  · have deg : (lp u A * Q).totalDegree ≤ 7 := by
      rw [rel]
      refine (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans
        (max_le ((totalDegree_mul ..).trans ?_) ((totalDegree_mul ..).trans ?_)))
        ((totalDegree_mul ..).trans ?_))
      · simpa using dx
      · simpa using dy
      simpa using dw
    have size : (lp u A).totalDegree = 5 := by
      rw [show (lp u A).totalDegree = A.card from partner_product
        (fun m hm => (hu m (al _ hm)).1)]
      unfold A
      rw [card_insert_of_notMem outside,card_erase_of_mem pr,d.five]
    rw [totalDegree_mul_of_isDomain na nq,size] at deg
    omega
  intro v hv
  obtain ⟨vb,vt⟩ := mem_sdiff.mp hv
  obtain ⟨vx,vr⟩ := mem_sdiff.mp vb
  have ne {i} (hi : i ∈ privateRow R p) : v ≠ i :=
    fun eq => vr (eq.symm ▸ private_sub pr hi)
  exact val v vx (ne px) (ne py) (ne pw) (fun hit => by
    obtain ⟨m,hm,vm⟩ := mem_biUnion.mp hit
    exact vr (mem_biUnion.mpr ⟨m,mem_of_mem_erase hm,vm⟩)) vt

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z p a c t : F} {S : Point → D} {R T : D} {x y z : Point}

theorem cap_private_six (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (zz : z ∈ Z) (za : z ∈ a) (zc : z ∈ c)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1)
    (pr : p ∈ R) (zp : z ∉ p) (six : (privateRow R p).card = 6)
    (tr : t ∉ R) (zt : z ∈ t) (few : (t ∩ (X \ R.biUnion id)).card ≤ 2) :
    (users (Z ∩ p) S t).card ≤ 1 := by
  by_contra! two
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp two
  obtain ⟨ip,ti⟩ := mem_filter.mp hi
  obtain ⟨jp,tj⟩ := mem_filter.mp hj
  have sub := common_private h d e sep big ad cd ac zz za zc pr zp
  have used (k) (hk : k ∈ Z ∩ p) := six_shared h d ad cd ac za zc zp pr six (sub ip) (sub jp)
    (sub hk) ij ti tj zt (single k (mem_erase.mpr
      ⟨fun eq => zp (eq ▸ (mem_inter.mp hk).2),(mem_inter.mp hk).1⟩))
  have avoid (k) (hk : k ∈ Z ∩ p) : k ∉ t := by
    intro kt
    have hit : k ∈ (S k).biUnion id := mem_biUnion.mpr ⟨t,used _ hk,kt⟩
    rw [(h.cov _ (h.sub (mem_inter.mp hk).1)).2.2] at hit
    exact notMem_erase _ _ hit
  let W := ((Z ∩ p).erase i).erase j
  have cnt : W.card = 3 := by
    unfold W
    rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,jp⟩),card_erase_of_mem ip,
      (exact_rows h d e sep big ad cd ac zz za zc).1 _ pr]
  have hit : W.card ≤ ((X \ R.biUnion id) ∩ t).card := by
    apply free_samples (d.residual h)
    intro k hk
    obtain ⟨kj,ke⟩ := mem_erase.mp hk
    obtain ⟨ki,kp⟩ := mem_erase.mp ke
    obtain ⟨Q,deg,nz,van,off⟩ := quad_private h d pr six (sub ip) (sub jp) (sub kp)
      ij ki kj tr ti tj (used _ kp)
    refine ⟨Q,deg,nz,?_,off⟩
    intro w hw wk
    obtain ⟨wj,we⟩ := mem_erase.mp hw
    obtain ⟨wi,wp⟩ := mem_erase.mp we
    exact van _ (sub wp) wi wj wk (avoid _ wp)
  rw [inter_comm] at hit
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

/- Pencil -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c l p t : F} {R C : D} {S : Point → D} {x y z : Point}

theorem force_six (h : Data X Z S) (d : Carrier X R) (e : Carrier X C)
    (sep : Disjoint R C) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ C.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ C) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y)
    (sa : a.card = 6) (sc : c.card = 6) :
    ∃ t, IsLine X t ∧ t ∉ R ∧ z ∈ t ∧ t.card = 6 ∧ 6 ≤ (users Z S t).card ∧
      (t ∩ (X \ R.biUnion id)).card ≤ 2 := by
  by_contra neg
  let M := (Z.erase z).biUnion S
  let T := M.filter fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b
  have data (t) (ht : t ∈ T) : IsLine X t ∧ 2 ≤ t.card := by
    obtain ⟨y,hy,ty⟩ := mem_biUnion.mp (mem_filter.mp ht).1
    have yx := h.sub (mem_of_mem_erase hy)
    exact ⟨(h.cov y yx).2.1 _ ty,pencil_min h yx ty⟩
  have lines (t) (ht : t ∈ T) := (data t ht).1
  have through (t) (ht : t ∈ T) := (mem_filter.mp ht).2.1
  have outside (t) (ht : t ∈ T) : t ∉ R := by
    intro tr
    obtain ⟨_,zt,ta,tc,_⟩ := mem_filter.mp ht
    have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
    rw [if_pos rfl] at n
    have sub : ({t,a,c} : D) ⊆ R.filter fun m => z ∈ m :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨tr,zt⟩,insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
    have lb := card_le_card sub
    rw [show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ne,rfl⟩] at lb
    omega
  have bh : b ∉ T := fun m => (mem_filter.mp m).2.2.2.2 rfl
  have br := disjoint_left.mp sep.symm be
  have charge (t) (ht : t ∈ T) : (users Z S t).card ≤ t.card - 1 +
      2 * (if t.card = 6 then 1 else 0) := by
    apply pencil_cost h d ad cd ne za zc (lines t ht) (outside t ht) (through t ht) (data t ht).2
    intro seven us
    rcases locate_peak h d e sep big zz eq apart ad cd ne za zc (lines t ht) (through t ht) seven us with u|u
    · exact (mem_filter.mp ht).2.2.1 u
    · exact (mem_filter.mp ht).2.2.2.1 u
  have bound (t) (ht : t ∈ T) : (users Z S t).card ≤ t.card - 1 := by
    have cost := charge t ht
    by_cases st : t.card = 6
    · by_contra! many
      have high : 6 ≤ (users Z S t).card := by omega
      apply neg
      refine ⟨t,lines _ ht,outside _ ht,through _ ht,st,high,?_⟩
      have cap := (Secants.triples h d).1 t (lines _ ht)
      by_contra! more
      have num := Secants.triple_users h d (d.out_count h) (lines _ ht)
        (show (t ∩ (X \ R.biUnion id)).card = 3 by omega)
      have dis : Disjoint (users Z S t) (users (X \ R.biUnion id) S t) :=
        disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (mem_filter.mp hj).1).2
          (d.core h (mem_filter.mp hi).1)
      have inc := card_le_card (show users Z S t ∪ users (X \ R.biUnion id) S t ⊆ users X S t
        from union_subset (fun _ hi => mem_filter.mpr
          ⟨h.sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
          (fun _ hi => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,
            (mem_filter.mp hi).2⟩))
      rw [card_union_of_disjoint dis,num] at inc
      have lim := h.lim _ (lines _ ht)
      simp [st] at lim
      omega
    rw [if_neg st] at cost
    omega
  have used := sum_le_sum bound
  have sub : Z.erase z ⊆ (users Z S a ∪ users Z S c) ∪ T.biUnion (users Z S) := by
    intro y hy
    obtain ⟨yz,yy⟩ := mem_erase.mp hy
    have hit : z ∈ (S y).biUnion id := by
      rw [(h.cov y (h.sub yy)).2.2]
      exact mem_erase.mpr ⟨yz.symm,h.sub zz⟩
    obtain ⟨t,ty,zt⟩ := mem_biUnion.mp hit
    by_cases ta : t = a
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨yy,ta ▸ ty⟩))
    by_cases tc : t = c
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yy,tc ▸ ty⟩))
    have tb : t ≠ b := fun u => off _ hy (u ▸ ty)
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨y,hy,ty⟩,zt,ta,tc,tb⟩,mem_filter.mpr ⟨yy,ty⟩⟩)
  have demand := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_biUnion_le))
  rw [card_erase_of_mem zz,big] at demand
  let U := insert a (insert c (insert b T))
  have info (t) (ht : t ∈ U) : IsLine X t ∧ z ∈ t := by
    simp only [U,mem_insert] at ht
    rcases ht with rfl|rfl|rfl|ht
    · exact ⟨d.lines _ ad,za⟩
    · exact ⟨d.lines _ cd,zc⟩
    · exact ⟨e.lines _ be,zb⟩
    exact ⟨lines _ ht,through _ ht⟩
  have total := pencil_nodes (H := U) (fun t ht => (info t ht).1) (fun t ht => (info t ht).2) (X.erase z)
  have point (t) (ht : t ∈ U) : (t.erase z ∩ X.erase z).card = t.card - 1 := by
    have inc : t.erase z ⊆ X.erase z := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,(info t ht).1.sub (mem_of_mem_erase hy)⟩
    rw [inter_eq_left.mpr inc,card_erase_of_mem (info t ht).2]
  have ca : c ∉ insert b T := by
    intro m
    exact (mem_insert.mp m).elim (fun u => br (u ▸ cd)) (fun u => (mem_filter.mp u).2.2.2.1 rfl)
  have aa : a ∉ insert c (insert b T) := by
    intro m
    have u := (mem_insert.mp m).resolve_left ne
    exact (mem_insert.mp u).elim (fun v => br (v ▸ ad)) (fun v => (mem_filter.mp v).2.2.1 rfl)
  rw [sum_congr rfl point,card_erase_of_mem (h.sub zz),h.gc.1] at total
  unfold U at total
  rw [sum_insert aa,sum_insert ca,sum_insert bh] at total
  have lo := (e.priv h be).trans (card_le_card sdiff_subset)
  have ua := pencil_six_carrier h d ad sa
  have uc := pencil_six_carrier h d cd sc
  have both : (users Z S a).Nonempty ∧ (users Z S c).Nonempty :=
    ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩
  obtain ⟨⟨x,hx⟩,y,hy⟩ := both
  have uniq := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
  rw [if_pos rfl] at uniq
  exact no_two_users h d ad cd ne za zc sa sc uniq hx hy


theorem cap_repeated_six (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c) (sa : a.card = 6)
    (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t) :
    (users (Z ∩ a) S t).card ≤ 1 := by
  have sub : privateRow R a ⊆ a.erase z := by
    intro i hi
    obtain ⟨ia,io⟩ := mem_sdiff.mp hi
    exact mem_erase.mpr ⟨fun e => io (mem_biUnion.mpr
      ⟨c,mem_erase.mpr ⟨ne.symm,cd⟩,e.symm ▸ zc⟩),ia⟩
  have sz : (a.erase z).card = 5 := by rw [card_erase_of_mem za,sa]
  have eq := eq_of_subset_of_card_le sub (sz.le.trans (d.priv h ad))
  have pick (i) (hi : i ∈ users (Z ∩ a) S t) : i ∈ privateRow R a := by
    rw [eq]
    obtain ⟨iz,ti⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_,(mem_inter.mp iz).2⟩
    intro ze
    have cov : i ∈ (S i).biUnion id := mem_biUnion.mpr ⟨t,ti,ze.symm ▸ zt⟩
    rw [(h.cov _ (h.sub (mem_inter.mp iz).1)).2.2] at cov
    exact notMem_erase _ _ cov
  by_contra! many
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp many
  obtain ⟨w,hw⟩ := (share_marks h d ad (by rw [eq,sz]) (pick _ hx) (pick _ hy) xy tr
    (mem_filter.mp hx).2 (mem_filter.mp hy).2).1
  obtain ⟨wt,wa⟩ := mem_inter.mp hw
  rw [eq] at wa
  exact tr (same_line (d.lines _ ad) tl (mem_erase.mp wa).1 (mem_of_mem_erase wa) za wt zt ▸ ad)

theorem other_row (h : Data X Z S) (d : Carrier X R) (e : Carrier X C)
    (sep : Disjoint R C) (big : Z.card = 24) (zz : z ∈ Z)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (pr : p ∈ R) (pa : p ≠ a) (pc : p ≠ c) : z ∉ p := by
  intro zp
  have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
  have sub : ({p,a,c} : D) ⊆ R.filter fun m => z ∈ m :=
    insert_subset_iff.mpr ⟨mem_filter.mpr ⟨pr,zp⟩,insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
  have lb := card_le_card sub
  rw [n,if_pos rfl,show ({p,a,c} : D).card = 3 from card_eq_three.mpr ⟨p,a,c,pa,pc,ne,rfl⟩] at lb
  omega

/-- If both repeated rows are sixes, a disjoint seven must have at
least two common users of the same exterior six through the double point. -/
theorem free_seven (h : Data X Z S) (d : Carrier X R) (e : Carrier X C)
    (sep : Disjoint R C) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ C.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ C) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1)
    (sa : a.card = 6) (sc : c.card = 6) :
    ∃ p ∈ R, p.card = 7 ∧ Disjoint p ((R.erase p).biUnion id) ∧
      ∃ t, IsLine X t ∧ t ∉ R ∧ z ∈ t ∧ t.card = 6 ∧ 6 ≤ (users Z S t).card ∧
        (t ∩ (X \ R.biUnion id)).card ≤ 2 ∧ 1 < (users (Z ∩ p) S t).card := by
  obtain ⟨t,tl,tr,zt,st,hi,few⟩ := force_six h d e sep big zz eq apart ad cd ne za zc be zb off sa sc
  have overfull : ∃ p ∈ R, 1 < (users (Z ∩ p) S t).card := by
    by_contra! small
    have sub : users Z S t ⊆ R.biUnion (fun p => users (Z ∩ p) S t) := by
      intro i hi
      obtain ⟨iz,ti⟩ := mem_filter.mp hi
      obtain ⟨p,pr,ip⟩ := mem_biUnion.mp (d.core h iz)
      exact mem_biUnion.mpr ⟨p,pr,mem_filter.mpr ⟨mem_inter.mpr ⟨iz,ip⟩,ti⟩⟩
    have size := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 small)
    rw [d.five] at size
    omega
  obtain ⟨p,pr,many⟩ := overfull
  have pa : p ≠ a := by
    rintro rfl
    exact not_lt_of_ge (cap_repeated_six h d ad cd ne za zc sa tl tr zt) many
  have pc : p ≠ c := by
    rintro rfl
    exact not_lt_of_ge (cap_repeated_six h d cd ad ne.symm zc za sc tl tr zt) many
  have zp := other_row h d e sep big zz ad cd ne za zc pr pa pc
  have no5 : (privateRow R p).card ≠ 5 := by
    intro five
    have bad := (both_seven h d e sep big ad cd ne zz za zc pr zp five single).1
    omega
  have no6 : (privateRow R p).card ≠ 6 := fun six => not_lt_of_ge
    (cap_private_six h d e sep big ad cd ne zz za zc single pr zp six tr zt few) many
  have low : 5 ≤ (privateRow R p).card := d.priv h pr
  have upper := h.cap _ (d.lines _ pr)
  have le := card_le_card (show privateRow R p ⊆ p from sdiff_subset)
  have p7 : p.card = 7 := by omega
  have f : privateRow R p = p := eq_of_subset_of_card_le sdiff_subset (by omega)
  have free : Disjoint p ((R.erase p).biUnion id) :=
    disjoint_left.mpr fun j i => (mem_sdiff.mp (show j ∈ privateRow R p by rw [f];exact i)).2
  exact ⟨p,pr,p7,free,t,tl,tr,zt,st,hi,few,many⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c l p t : F} {R C : D} {S : Point → D} {x y z : Point}

theorem unique_seven (h : Data X Z S) (d : Carrier X R) (e : Carrier X C)
    (sep : Disjoint R C) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ C.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ C) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1)
    (sa : a.card = 6) (sc : c.card = 6) :
    ∃ p ∈ R, p.card = 7 ∧ Disjoint p ((R.erase p).biUnion id) ∧
      ∀ t ∈ R.erase p, t.card = 6 := by
  obtain ⟨p,pr,ps,free,_⟩ := free_seven h d e sep big zz eq apart ad cd ne za zc be zb off single sa sc
  refine ⟨p,pr,ps,free,?_⟩
  have low (r) (hr : r ∈ R) (ra : r ≠ a) (rc : r ≠ c) : 6 ≤ (privateRow R r).card := by
    have zr := other_row h d e sep big zz ad cd ne za zc hr ra rc
    have five : (privateRow R r).card ≠ 5 := by
      intro eq5
      have bad := (both_seven h d e sep big ad cd ne zz za zc hr zr eq5 single).1
      omega
    have le : 5 ≤ (privateRow R r).card := d.priv h hr
    omega
  intro q hq
  obtain ⟨qp,qr⟩ := mem_erase.mp hq
  by_cases qa : q = a
  · exact qa.symm ▸ sa
  by_cases qc : q = c
  · exact qc.symm ▸ sc
  have lo := (low _ qr qa qc).trans (card_le_card sdiff_subset)
  suffices q.card ≠ 7 by
    have := h.cap _ (d.lines _ qr)
    omega
  intro qs
  have ap : a ≠ p := fun e => by rw [e,ps] at sa;contradiction
  have cp : c ≠ p := fun e => by rw [e,ps] at sc;contradiction
  have zq := other_row h d e sep big zz ad cd ne za zc qr qa qc
  have aq := far h d ad cd ne sa za zc qr qa zq
  have cq := far h d cd ad ne.symm sc zc za qr qc zq
  have su : a ∪ c ∪ q ⊆ (R.erase p).biUnion id :=
    union_subset (union_subset (subset_biUnion_of_mem id (mem_erase.mpr ⟨ap,ad⟩))
      (subset_biUnion_of_mem id (mem_erase.mpr ⟨cp,cd⟩))) (subset_biUnion_of_mem id hq)
  have ac := card_union_add_card_inter a c
  have overlap := (d.lines _ ad).overlap (d.lines _ cd) ne
  have cost : 25 ≤ (p ∪ (a ∪ c ∪ q)).card := by
    rw [card_union_of_disjoint (free.mono_right su),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨aq,cq⟩)]
    omega
  let U : D := {a,c,p,q}
  obtain ⟨r,hr,out⟩ := not_subset.mp (show ¬R ⊆ U by
    intro s
    have le := card_le_card s
    have top : U.card ≤ 4 := by
      unfold U
      have b₁ := card_insert_le a ({c,p,q} : D)
      have b₂ := card_insert_le c ({p,q} : D)
      rw [card_pair qp.symm] at b₂
      omega
    rw [d.five] at le
    omega)
  simp only [U,mem_insert,mem_singleton,not_or] at out
  have sub : p ∪ (a ∪ c ∪ q) ⊆ (R.erase r).biUnion id :=
    union_subset (subset_biUnion_of_mem id (mem_erase.mpr ⟨(Ne.symm out.2.2.1),pr⟩))
      (union_subset (union_subset (subset_biUnion_of_mem id (mem_erase.mpr ⟨(Ne.symm out.1),ad⟩))
        (subset_biUnion_of_mem id (mem_erase.mpr ⟨(Ne.symm out.2.1),cd⟩)))
        (subset_biUnion_of_mem id (mem_erase.mpr ⟨(Ne.symm out.2.2.2),qr⟩)))
  have dis : Disjoint ((R.erase r).biUnion id) (privateRow R r) :=
    disjoint_left.mpr fun _ m k => (mem_sdiff.mp k).2 m
  have cnt := d.thirty
  rw [private_part d hr,card_union_of_disjoint dis] at cnt
  have ge := cost.trans (card_le_card sub)
  have enough := low _ hr out.1 out.2.1
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


/- === inlined module: W28RepeatB6 === -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c p q t : F} {R T H W V : D} {S : Point → D} {x y z : Point}

/- Witness uniqueness at a core point, adapted from W24E394584. -/
theorem unique_six (h : Data X Z S) (hx : x ∈ Z)
    (ws : W ⊆ S x) (w : W.card = 6) (a : (W.biUnion id).card = 33)
    (vs : V ⊆ S x) (v : V.card = 6) (b : (V.biUnion id).card = 33) : W = V := by
  by_contra ne
  obtain ⟨sz,ls,co⟩ := h.cov x (sub h hx)
  have le := card_le_card (union_subset ws vs)
  have eq := card_union_add_card_inter W V
  have lt : (W ∩ V).card < W.card := by
    by_contra! ge
    have ss : W ⊆ V := by
      have e := eq_of_subset_of_card_le inter_subset_left ge
      exact e ▸ (inter_subset_right (s₁ := W) (s₂ := V))
    exact ne (eq_of_subset_of_card_le ss (by omega))
  have five : (W ∩ V).card = 5 := by omega
  have lim := fiveBound h hx (inter_subset_left.trans ws) five
  obtain ⟨l,el⟩ := card_eq_one.mp (show (W \ V).card = 1 by rw [card_sdiff,inter_comm,w,five])
  obtain ⟨m,em⟩ := card_eq_one.mp (show (V \ W).card = 1 by rw [card_sdiff,v,five])
  have hl := mem_sdiff.mp (show l ∈ W \ V by rw [el]; simp)
  have hm := mem_sdiff.mp (show m ∈ V \ W by rw [em]; simp)
  have cross := (ls l (ws hl.1)).overlap (ls m (vs hm.1)) (fun e => hl.2 (e.symm ▸ hm.1))
  have inc : W.biUnion id ∩ V.biUnion id ⊆ (W ∩ V).biUnion id ∪ l ∩ m := by
    intro y hy
    obtain ⟨p,hp,yp⟩ := mem_biUnion.mp (mem_inter.mp hy).1
    obtain ⟨q,hq,yq⟩ := mem_biUnion.mp (mem_inter.mp hy).2
    by_cases pv : p ∈ V
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_inter.mpr ⟨hp,pv⟩,yp⟩)
    by_cases qw : q ∈ W
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_inter.mpr ⟨qw,hq⟩,yq⟩)
    have ep : p = l := mem_singleton.mp (el ▸ (mem_sdiff.mpr ⟨hp,pv⟩ : p ∈ W \ V))
    have eq' : q = m := mem_singleton.mp (em ▸ (mem_sdiff.mpr ⟨hq,qw⟩ : q ∈ V \ W))
    exact mem_union_right _ (mem_inter.mpr ⟨ep ▸ yp,eq' ▸ yq⟩)
  have cut := (card_le_card inc).trans (card_union_le _ _)
  have cov : W.biUnion id ∪ V.biUnion id ⊆ (S x).biUnion id := by
    rw [← union_biUnion]
    exact biUnion_subset_biUnion_of_subset_left id (union_subset ws vs)
  have count := card_le_card cov
  rw [co,card_erase_of_mem (sub h hx),h.gc.1] at count
  have := card_union_add_card_inter (W.biUnion id) (V.biUnion id)
  omega

theorem two_rest (h : Data X Z S) (xx : x ∈ X) (tx : t ∈ S x)
    (zt : z ∈ t) (st : t.card = 2) :
    let W := (S x).erase t
    W ⊆ S z ∧ W.card = 6 ∧ (W.biUnion id).card = 33 ∧
      z ∈ X \ W.biUnion id ∧ x ∈ X \ W.biUnion id := by
  intro W
  obtain ⟨sz,ls,co⟩ := h.cov x xx
  have line (m) (hm : m ∈ W) := ls _ (mem_of_mem_erase hm)
  have w : W.card = 6 := by unfold W; rw [card_erase_of_mem tx,sz]
  have lim := union_lines_capacity h.gc (show W.card ≤ 7 by omega) line
  rw [w] at lim
  simp only [tri] at lim
  have allX : t ∪ W.biUnion id = X.erase x := by
    change id t ∪ ((S x).erase t).biUnion id = _
    rw [← biUnion_insert,insert_erase tx,co]
  have cnt := card_union_add_card_inter t (W.biUnion id)
  rw [allX,card_erase_of_mem xx,h.gc.1] at cnt
  have dis := disjoint_iff_inter_eq_empty.mpr
    (show t ∩ W.biUnion id = ∅ from card_eq_zero.mp (by omega))
  have zw : z ∈ X \ W.biUnion id :=
    mem_sdiff.mpr ⟨(ls _ tx).sub zt,disjoint_left.mp dis zt⟩
  have n : (W.biUnion id).card = 33 := by omega
  have maxW : MaxUnion X W := ⟨line,by rw [w,n];decide⟩
  refine ⟨(maxW.off_users h.gc h.cov (by omega)).2 _ zw,w,n,zw,mem_sdiff.mpr ⟨xx,?_⟩⟩
  intro bad
  exact notMem_erase _ _ (allX ▸ mem_union_right t bad : x ∈ X.erase x)

theorem two_count (h : Data X Z S) (zz : z ∈ Z)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1)
    (through : ∀ t ∈ H, z ∈ t)
    (used : ∀ t ∈ H, ∃ i ∈ Z.erase z, t ∈ S i) :
    (H.filter (fun t => t.card = 2)).card ≤ 2 := by
  let K := H.filter (fun t => t.card = 2)
  choose! f member use using used
  have pick (t) (ht : t ∈ K) := two_rest h (h.sub (mem_of_mem_erase
    (member t (mem_filter.mp ht).1))) (use t (mem_filter.mp ht).1)
    (through _ (mem_filter.mp ht).1) (mem_filter.mp ht).2
  by_cases pos : K.Nonempty
  · obtain ⟨r,rk⟩ := pos
    let A := (S (f r)).erase r
    obtain ⟨az,na,ua,za,_⟩ := pick _ rk
    have maps (t) (ht : t ∈ K) : f t ∈ (X \ A.biUnion id).erase z := by
      obtain ⟨tz,nt,ut,_,ft⟩ := pick t ht
      have eq := unique_six h zz tz nt ut az na ua
      rw [eq] at ft
      exact mem_erase.mpr ⟨(mem_erase.mp (member t (mem_filter.mp ht).1)).1,ft⟩
    have le := card_le_card_of_injOn f maps (by
      intro t tk u uk eq
      have th := (mem_filter.mp (show t ∈ K from tk)).1
      have uh := (mem_filter.mp (show u ∈ K from uk)).1
      exact card_le_one.mp (single _ (member u uh)).le
        t (mem_filter.mpr ⟨eq ▸ use _ th,through _ th⟩)
        u (mem_filter.mpr ⟨use _ uh,through _ uh⟩))
    have sub : A.biUnion id ⊆ X := biUnion_subset.mpr
      fun l hl => ((h.cov _ (h.sub zz)).2.1 _ (az hl)).sub
    change (A.biUnion id).card = 33 at ua
    rw [card_erase_of_mem za,card_sdiff_of_subset sub,h.gc.1,ua] at le
    exact le
  rw [show H.filter (fun t => t.card = 2) = ∅ from not_nonempty_iff_eq_empty.mp pos]
  decide


structure Free (X Z : F) (R T : D) (S : Point → D) (a c p : F) (z : Point) : Prop where
  h : Data X Z S
  d : Carrier X R
  e : Carrier X T
  sep : Disjoint R T
  big : Z.card = 24
  ad : a ∈ R
  cd : c ∈ R
  ne : a ≠ c
  zz : z ∈ Z
  za : z ∈ a
  zc : z ∈ c
  sa : a.card = 6
  sc : c.card = 6
  pr : p ∈ R
  ps : p.card = 7
  free : Disjoint p ((R.erase p).biUnion id)
  all6 : ∀ t ∈ R.erase p, t.card = 6
  single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1

variable (f : Free X Z R T S a c p z)
include f

theorem Free.pa : a ≠ p := by
  intro eq
  have b := f.sa
  rw [eq,f.ps] at b
  contradiction

theorem Free.pc : c ≠ p := by
  intro eq
  have b := f.sc
  rw [eq,f.ps] at b
  contradiction

theorem Free.lone (qr : q ∈ R.erase p) : Disjoint q p :=
  (f.free.mono_right (subset_biUnion_of_mem id qr)).symm

theorem Free.cap (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t)
    (few : (t ∩ (X \ R.biUnion id)).card ≤ 2)
    (qr : q ∈ R.erase p) : (users (Z ∩ q) S t).card ≤ 1 := by
  by_cases qa : q = a
  · subst q
    exact cap_repeated_six f.h f.d f.ad f.cd f.ne f.za f.zc f.sa tl tr zt
  by_cases qc : q = c
  · subst q
    exact cap_repeated_six f.h f.d f.cd f.ad f.ne.symm f.zc f.za f.sc tl tr zt
  have qd := mem_of_mem_erase qr
  have zq := other_row f.h f.d f.e f.sep f.big f.zz f.ad f.cd f.ne f.za f.zc qd qa qc
  have low : 5 ≤ (privateRow R q).card := f.d.priv f.h qd
  have hi := card_le_card (show privateRow R q ⊆ q from sdiff_subset)
  rw [f.all6 q qr] at hi
  have neq : (privateRow R q).card ≠ 5 := by
    intro five
    have eq := (both_seven f.h f.d f.e f.sep f.big f.ad f.cd f.ne f.zz
      f.za f.zc qd zq five f.single).1
    rw [f.sa] at eq
    contradiction
  exact cap_private_six f.h f.d f.e f.sep f.big f.ad f.cd f.ne f.zz f.za f.zc f.single
    qd zq (by omega) tr zt few

theorem Free.non_p (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t)
    (few : (t ∩ (X \ R.biUnion id)).card ≤ 2) :
    (users (Z \ p) S t).card ≤ 4 := by
  have sub : users (Z \ p) S t ⊆ (R.erase p).biUnion (fun q => users (Z ∩ q) S t) := by
    intro i hi
    obtain ⟨iz,ti⟩ := mem_filter.mp hi
    obtain ⟨iz,ip⟩ := mem_sdiff.mp iz
    obtain ⟨q,qr,iq⟩ := mem_biUnion.mp (f.d.core f.h iz)
    exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨fun eq =>
      ip (eq ▸ (show i ∈ q from iq)),qr⟩,mem_filter.mpr ⟨mem_inter.mpr ⟨iz,iq⟩,ti⟩⟩
  have hi := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1
    (fun q qr => f.cap tl tr zt few qr))
  rw [card_erase_of_mem f.pr,f.d.five] at hi
  exact hi

/-- A four-node factor with three users must serve at least one user on
the disjoint seven. Otherwise its maximal sextuple contains the seven.
An internal user on either repeated six would make all users of the
seven lie on that same row. -/
theorem Free.four (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t)
    (few : (t ∩ (X \ R.biUnion id)).card ≤ 2) (sz : t.card = 4) :
    (users (Z \ p) S t).card ≤ 2 := by
  by_contra! many
  let U := users (Z \ p) S t
  have sub : U ⊆ users X S t := fun _ h => mem_filter.mpr
    ⟨f.h.sub (mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have lim := f.h.lim t tl
  simp [sz] at lim
  change 2 < U.card at many
  have eq := eq_of_subset_of_card_le sub (by omega)
  have high := card_le_card sub
  obtain ⟨W,_,maxW,bound,usersEq,_⟩ := short_caps f.h.gc f.h.cov tl (by omega)
    (by unfold BinaryGrowth.Excess;omega)
  have cover : p ⊆ W.biUnion id := by
    intro i ip
    by_contra no
    have iu : i ∈ U := by
      rw [eq,usersEq]
      exact mem_sdiff.mpr ⟨(f.d.lines _ f.pr).sub ip,no⟩
    exact (mem_sdiff.mp (mem_filter.mp iu).1).2 ip
  have pw : p ∈ W := by
    by_contra pp
    have subP : p ⊆ W.biUnion (fun q => p ∩ q) := by
      intro i ip
      obtain ⟨q,qw,iq⟩ := mem_biUnion.mp (cover ip)
      exact mem_biUnion.mpr ⟨q,qw,mem_inter.mpr ⟨ip,iq⟩⟩
    have le := (card_le_card subP).trans (card_biUnion_le_card_mul _ _ 1 fun q qw =>
      (f.d.lines _ f.pr).overlap (maxW.1 _ qw) (fun e => pp (e.symm ▸ qw)))
    rw [f.ps] at le
    omega
  have ui : U ⊆ users (R.biUnion id) S p := by
    intro i hi
    refine mem_filter.mpr ⟨f.d.core f.h (mem_sdiff.mp (mem_filter.mp hi).1).1,?_⟩
    rw [eq,usersEq] at hi
    exact (maxW.off_users f.h.gc f.h.cov (by omega)).2 _ hi pw
  have avoid {r s : F} (rr : r ∈ R) (sr : s ∈ R) (rs : r ≠ s) (zr : z ∈ r) (zs : z ∈ s)
      (six : r.card = 6) (rp : r ≠ p) (i) (hi : i ∈ U) : i ∉ r := by
    intro ir
    have inc : privateRow R r ⊆ r.erase z := fun _ hj => mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp hj).2 (mem_biUnion.mpr
        ⟨s,mem_erase.mpr ⟨rs.symm,sr⟩,e.symm ▸ zs⟩),(mem_sdiff.mp hj).1⟩
    have card : (r.erase z).card = 5 := by rw [card_erase_of_mem zr,six]
    have priv := eq_of_subset_of_card_le inc (card.le.trans (f.d.priv f.h rr))
    have privI : i ∈ privateRow R r := by
      rw [priv]
      refine mem_erase.mpr ⟨?_,ir⟩
      intro iz
      have ix := f.h.sub (mem_sdiff.mp (mem_filter.mp hi).1).1
      have hit : i ∈ (S i).biUnion id := mem_biUnion.mpr
        ⟨t,(mem_filter.mp hi).2,iz.symm ▸ zt⟩
      rw [(f.h.cov _ ix).2.2] at hit
      exact notMem_erase _ _ hit
    have allU := private_all f.h f.d rr (by rw [priv,card]) privI f.pr (mem_filter.mp (ui hi)).2
    have inP := f.d.users_inside f.h f.pr
    have hiP := f.h.lim _ (f.d.lines _ f.pr)
    rw [if_pos f.ps] at hiP
    have exactU : privateRow R r = users (R.biUnion id) S p :=
      eq_of_subset_of_card_le allU (by rw [priv,card];omega)
    have small := f.cap tl tr zt few (mem_erase.mpr ⟨rp,rr⟩)
    have le := card_le_card (show U ⊆ users (Z ∩ r) S t from by
      intro j hj
      have jr := ui hj
      rw [← exactU] at jr
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hj).1).1,
        (mem_sdiff.mp jr).1⟩,(mem_filter.mp hj).2⟩)
    omega
  let V := ((R.erase p).erase a).erase c
  have subV : U ⊆ V.biUnion (fun q => users (Z ∩ q) S t) := by
    intro i hi
    obtain ⟨iz,ti⟩ := mem_filter.mp hi
    obtain ⟨iz,ip⟩ := mem_sdiff.mp iz
    obtain ⟨q,qr,iq⟩ := mem_biUnion.mp (f.d.core f.h iz)
    have ia := avoid f.ad f.cd f.ne f.za f.zc f.sa f.pa i hi
    have ic := avoid f.cd f.ad f.ne.symm f.zc f.za f.sc f.pc i hi
    change i ∈ q at iq
    exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨fun e => ic (e ▸ iq),mem_erase.mpr
      ⟨fun e => ia (e ▸ iq),mem_erase.mpr ⟨fun e => ip (e ▸ iq),qr⟩⟩⟩,
      mem_filter.mpr ⟨mem_inter.mpr ⟨iz,iq⟩,ti⟩⟩
  have le := (card_le_card subV).trans (card_biUnion_le_card_mul _ _ 1
    (fun q qr => f.cap tl tr zt few (mem_of_mem_erase (mem_of_mem_erase qr))))
  unfold V at le
  rw [card_erase_of_mem (mem_erase.mpr ⟨f.ne.symm,mem_erase.mpr ⟨f.pc,f.cd⟩⟩),
    card_erase_of_mem (mem_erase.mpr ⟨f.pa,f.ad⟩),card_erase_of_mem f.pr,f.d.five] at le
  omega

theorem Free.weight (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t)
    (two : 2 ≤ t.card) (cold : t.card = 7 → (users X S t).card ≠ 11) :
    3 * (users (Z \ p) S t).card + 6 * (if t.card = 6 then 1 else 0) ≤
      2 * (t.card - 1) + 4 * (t ∩ (X \ R.biUnion id)).card +
        (if t.card = 2 then 1 else 0) := by
  have sub := card_le_card (show users (Z \ p) S t ⊆ users Z S t from
    fun _ hi => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
  have base := pencil_cost f.h f.d f.ad f.cd f.ne f.za f.zc tl tr zt two cold
  have top := f.h.cap _ tl
  have cross := double_cross f.d tl tr f.ad f.cd f.ne f.za f.zc zt
  have minR := card_sdiff_add_card_inter t (R.biUnion id)
  have out : t ∩ (X \ R.biUnion id) = t \ R.biUnion id := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun s => ⟨s.1,s.2.2⟩,fun s => ⟨s.1,tl.sub s.1,s.2⟩⟩
  rw [← out] at minR
  by_cases few : (t ∩ (X \ R.biUnion id)).card ≤ 2
  · have cap := f.non_p tl tr zt few
    by_cases three : t.card = 3
    · have small := smallThree f.h tl three
      simp [three]
      omega
    by_cases four : t.card = 4
    · have short := f.four tl tr zt few four
      simp [four]
      omega
    split_ifs at base ⊢ <;> omega
  have triple := Secants.triple_users f.h f.d (f.d.out_count f.h) tl
    (show (t ∩ (X \ R.biUnion id)).card = 3 from
      le_antisymm ((Secants.triples f.h f.d).1 _ tl) (by omega))
  have dis : Disjoint (users Z S t) (users (X \ R.biUnion id) S t) :=
    disjoint_left.mpr fun i hi hj =>
      (mem_sdiff.mp (mem_filter.mp hj).1).2 (f.d.core f.h (mem_filter.mp hi).1)
  have inc := card_le_card (show users Z S t ∪ users (X \ R.biUnion id) S t ⊆ users X S t
    from union_subset (fun _ hi => mem_filter.mpr
      ⟨f.h.sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
      (fun _ hi => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,
        (mem_filter.mp hi).2⟩))
  rw [card_union_of_disjoint dis,triple] at inc
  have lim := f.h.lim _ tl
  by_cases six : t.card = 6
  · simp [six] at lim ⊢
    omega
  rw [if_neg six] at base ⊢
  split_ifs <;> omega



theorem Free.five_only
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y) :
    b.card = 5 ∧
    ((((Z.erase z).biUnion S).filter (fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b)).filter
      (fun t => t.card = 6)).card = 1 := by
  have h := f.h
  have d := f.d
  have e := f.e
  have sep := f.sep
  have big := f.big
  have ad := f.ad
  have cd := f.cd
  have ne := f.ne
  have zz := f.zz
  have za := f.za
  have zc := f.zc
  let M := (Z.erase z).biUnion S
  let H := M.filter fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b
  have data (t) (ht : t ∈ H) : IsLine X t ∧ 2 ≤ t.card := by
    obtain ⟨y,hy,ty⟩ := mem_biUnion.mp (mem_filter.mp ht).1
    have yx := h.sub (mem_of_mem_erase hy)
    exact ⟨(h.cov y yx).2.1 _ ty,pencil_min h yx ty⟩
  have lines (t) (ht : t ∈ H) := (data t ht).1
  have through (t) (ht : t ∈ H) := (mem_filter.mp ht).2.1
  have outside (t) (ht : t ∈ H) : t ∉ R := by
    intro tr
    obtain ⟨_,zt,ta,tc,_⟩ := mem_filter.mp ht
    have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
    rw [if_pos rfl] at n
    have sub : ({t,a,c} : D) ⊆ R.filter fun m => z ∈ m :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨tr,zt⟩,insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
    have lb := card_le_card sub
    rw [show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ne,rfl⟩] at lb
    omega
  have bh : b ∉ H := fun m => (mem_filter.mp m).2.2.2.2 rfl
  have br := disjoint_left.mp sep.symm be
  let U := insert a (insert c (insert b H))
  have info (t) (ht : t ∈ U) : IsLine X t ∧ z ∈ t := by
    simp only [U,mem_insert] at ht
    rcases ht with rfl|rfl|rfl|ht
    · exact ⟨d.lines _ ad,za⟩
    · exact ⟨d.lines _ cd,zc⟩
    · exact ⟨e.lines _ be,zb⟩
    exact ⟨lines _ ht,through _ ht⟩
  have total := pencil_nodes (H := U) (fun t ht => (info t ht).1) (fun t ht => (info t ht).2) (X.erase z)
  have point (t) (ht : t ∈ U) : (t.erase z ∩ X.erase z).card = t.card - 1 := by
    have inc : t.erase z ⊆ X.erase z := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,(info t ht).1.sub (mem_of_mem_erase hy)⟩
    rw [inter_eq_left.mpr inc,card_erase_of_mem (info t ht).2]
  have ca : c ∉ insert b H := by
    intro m
    exact (mem_insert.mp m).elim (fun u => br (u ▸ cd)) (fun u => (mem_filter.mp u).2.2.2.1 rfl)
  have aa : a ∉ insert c (insert b H) := by
    intro m
    have u := (mem_insert.mp m).resolve_left ne
    exact (mem_insert.mp u).elim (fun v => br (v ▸ ad)) (fun v => (mem_filter.mp v).2.2.1 rfl)
  rw [sum_congr rfl point,card_erase_of_mem (h.sub zz),h.gc.1] at total
  unfold U at total
  rw [sum_insert aa,sum_insert ca,sum_insert bh] at total
  rw [f.sa,f.sc] at total
  have access (t) (ht : t ∈ H) : ∃ i ∈ Z.erase z, t ∈ S i :=
    mem_biUnion.mp (mem_filter.mp ht).1
  have two := two_count h zz f.single through access
  let B := X \ R.biUnion id
  have ln (t) (ht : t ∈ insert b H) : IsLine X t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).1
  have thr (t) (ht : t ∈ insert b H) : z ∈ t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).2
  have extra := pencil_nodes ln thr B
  have reduced (t) (_ht : t ∈ insert b H) : (t.erase z ∩ B).card = (t ∩ B).card := by
    have same : t.erase z ∩ B = t ∩ B := by
      ext j
      simp only [mem_inter,mem_erase]
      exact ⟨fun p => ⟨p.1.2,p.2⟩,fun p => ⟨⟨fun e =>
        (mem_sdiff.mp p.2).2 (e.symm ▸ d.core h zz),p.1⟩,p.2⟩⟩
    rw [same]
  rw [sum_congr rfl reduced,sum_insert bh,show B.card = 6 from d.out_count h] at extra
  have cross := double_cross d (e.lines _ be) br ad cd ne za zc zb
  have resid := card_sdiff_add_card_inter b (R.biUnion id)
  have diff : b \ R.biUnion id = b ∩ B := by
    ext j
    simp only [B,mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,(e.lines _ be).sub p.1,p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  rw [diff] at resid
  have low := (e.priv h be).trans (card_le_card sdiff_subset)
  have rate (t) (ht : t ∈ H) :
      3 * (users (Z \ p) S t).card + 6 * (if t.card = 6 then 1 else 0) ≤
      2 * (t.card - 1) + 4 * (t ∩ B).card + (if t.card = 2 then 1 else 0) := by
    apply f.weight (lines _ ht) (outside _ ht) (through _ ht) (data _ ht).2
    intro seven us
    rcases locate_peak h d e sep big zz eq apart ad cd ne za zc (lines t ht) (through t ht) seven us with u|u
    · exact (mem_filter.mp ht).2.2.1 u
    · exact (mem_filter.mp ht).2.2.2.1 u
  have charge := sum_le_sum rate
  simp only [sum_add_distrib,← mul_sum,← card_filter] at charge
  have zp := other_row h d e sep big zz ad cd ne za zc f.pr f.pa.symm f.pc.symm
  have all : (Z \ p).erase z ⊆ H.biUnion (users (Z \ p) S) := by
    intro i hi
    obtain ⟨iz,ip⟩ := mem_erase.mp hi
    obtain ⟨ic,out⟩ := mem_sdiff.mp ip
    have hit : z ∈ (S i).biUnion id := by
      rw [(h.cov i (h.sub ic)).2.2]
      exact mem_erase.mpr ⟨iz.symm,h.sub zz⟩
    obtain ⟨t,ti,zt⟩ := mem_biUnion.mp hit
    have edge : i ∈ Z.erase z := mem_erase.mpr ⟨iz,ic⟩
    have ta : t ≠ a := fun et => out (six_seven_hit h d (d.core h ic) ad f.sa
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pa,ad⟩)))
    have tc : t ≠ c := fun et => out (six_seven_hit h d (d.core h ic) cd f.sc
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pc,cd⟩)))
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,edge,ti⟩,zt,ta,tc,
      fun et => off i edge (et ▸ ti)⟩,mem_filter.mpr ⟨ip,ti⟩⟩
  have demand := (card_le_card all).trans card_biUnion_le
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨zz,zp⟩),card_sdiff,inter_comm,
    (exact_rows h d e sep big ad cd ne zz za zc).1 _ f.pr,big] at demand
  obtain ⟨t,_,tr,zt,st,many,_⟩ := force_six h d e sep big zz eq apart ad cd ne za zc be zb off f.sa f.sc
  have pos : 0 < (H.filter (fun t => t.card = 6)).card := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (users Z S t).card by omega)
    obtain ⟨ic,ti⟩ := mem_filter.mp hi
    have iz : i ≠ z := by
      intro ze
      have hit : i ∈ (S i).biUnion id := mem_biUnion.mpr ⟨t,ti,ze.symm ▸ zt⟩
      rw [(h.cov _ (h.sub ic)).2.2] at hit
      exact notMem_erase _ _ hit
    have edge := mem_erase.mpr ⟨iz,ic⟩
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨i,edge,ti⟩,zt,fun eq => tr (eq.symm ▸ ad),
        fun eq => tr (eq.symm ▸ cd),fun eq => off i edge (eq ▸ ti)⟩,st⟩⟩
  change b.card = 5 ∧ (H.filter (fun t => t.card = 6)).card = 1
  omega

omit f in
theorem repeated_sixes (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1)
    (sa : a.card = 6) (sc : c.card = 6) :
    b.card = 5 ∧ ∃ p ∈ R, p.card = 7 ∧ Disjoint p ((R.erase p).biUnion id) ∧
      ∀ t ∈ R.erase p, t.card = 6 := by
  obtain ⟨r,rd,rs,free,all6⟩ := unique_seven h d e sep big zz eq apart ad cd ne za zc be zb off single sa sc
  have fr : Free X Z R T S a c r z :=
    ⟨h,d,e,sep,big,ad,cd,ne,zz,za,zc,sa,sc,rd,rs,free,all6,single⟩
  exact ⟨(fr.five_only eq apart be zb off).1,r,rd,rs,free,all6⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


/- === inlined module: W29RepeatJoint === -/

/- Triple -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z U W a c p t : F} {R T : D} {S : Point → D} {z w : Point}
  {P : Curve} {u : F → Equation}

/-- Subtracting the fundamental polynomial at one point at a time preserves
a prescribed zero derivative if the prescribed factor is used throughout. -/
theorem jet_descend (h : Data X Z S) (hu : Eqs X u)
    (ww : w ∈ X) (outside : w ∉ W) (sub : W ⊆ X)
    (zt : z ∈ t) (used : ∀ i ∈ W, t ∈ S i)
    (deg : P.totalDegree ≤ 7) (zero : jet (u t) z P = 0) (nonzero : valAt w P ≠ 0)
    (van : ∀ j ∈ X, j ∉ W → j ≠ w → valAt j P = 0) :
    jet (u t) z (lp u (S w)) = 0 := by
  induction W using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨dx,hx⟩ := cover_product h.cov hu ww
    have vx := mt (hx w ww).mp (not_ne_iff.mpr rfl)
    let b := valAt w P / valAt w (lp u (S w))
    have bn : b ≠ 0 := div_ne_zero nonzero vx
    have eq : P - C b * lp u (S w) = 0 := by
      apply vanishing_zero h.gc
      · exact (totalDegree_sub ..).trans (max_le deg ((totalDegree_mul ..).trans (by simpa using dx)))
      intro i hi
      rw [map_sub,map_mul,show valAt i (C b) = b by simp [valAt]]
      by_cases iw : i = w
      · subst i
        unfold b
        rw [div_mul_cancel₀ _ vx,sub_self]
      rw [van _ hi (notMem_empty _) iw,(hx i hi).mpr iw,mul_zero,sub_zero]
    rw [sub_eq_zero] at eq
    rw [eq,jet_scalar,mul_eq_zero] at zero
    exact zero.resolve_left bn
  | @insert i V iv ih =>
    have ix := sub (mem_insert_self i _)
    have wi : w ≠ i := fun e => outside (e.symm ▸ mem_insert_self i V)
    obtain ⟨dx,hx⟩ := cover_product h.cov hu ix
    have vx := mt (hx i ix).mp (not_ne_iff.mpr rfl)
    let b := valAt i P / valAt i (lp u (S i))
    refine ih (P:=P-C b*lp u (S i)) (fun hv => outside (mem_insert_of_mem hv))
      (fun _ hv => sub (mem_insert_of_mem hv))
      (fun _ hv => used _ (mem_insert_of_mem hv)) ?_ ?_ ?_ ?_
    · exact (totalDegree_sub ..).trans (max_le deg ((totalDegree_mul ..).trans (by simpa using dx)))
    · rw [jet_sub,zero,jet_scalar,own_jet h hu ix (used i (mem_insert_self ..)) zt,mul_zero,sub_zero]
    · rw [map_sub,map_mul,(hx w ww).mpr wi,mul_zero,sub_zero]
      exact nonzero
    intro j hj jv jw
    rw [map_sub,map_mul,show valAt j (C b) = b by simp [valAt]]
    by_cases ji : j = i
    · subst j
      unfold b
      rw [div_mul_cancel₀ _ vx,sub_self]
    rw [van _ hj (fun q => jv ((mem_insert.mp q).resolve_left ji)) jw,
      (hx j hj).mpr ji,mul_zero,sub_zero]

/-- At most k−5 shared users, or all the simple users, for a row having
k private marks and missing a repeated intersection. -/
theorem tangent_saturation (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ac : a ≠ c) (za : z ∈ a) (zc : z ∈ c) (zp : z ∉ p)
    (pr : p ∈ R) (tl : IsLine X t) (zt : z ∈ t)
    (sub : U ⊆ privateRow R p) (used : ∀ i ∈ U, t ∈ S i)
    (cnt : (privateRow R p).card = U.card + 4)
    (pw : w ∈ privateRow R p) (one : ((S w).filter (fun q => z ∈ q)).card = 1) : t ∈ S w := by
  by_cases wu : w ∈ U
  · exact used _ wu
  let M := privateRow R p \ U
  have wm : w ∈ M := mem_sdiff.mpr ⟨pw,wu⟩
  have msize : M.card = 4 := by unfold M; rw [card_sdiff_of_subset sub]; omega
  have small : (M.erase w).card ≤ 3 := by rw [card_erase_of_mem wm,msize]
  have cost := card_union_le (X \ R.biUnion id) (M.erase w)
  rw [d.out_count h] at cost
  obtain ⟨Q,nq,dq,van⟩ := small_vanishing 3 ((X \ R.biUnion id) ∪ M.erase w) (by omega)
  obtain ⟨u,hu⟩ := eqs_exist X
  have off (i) (hi : i ∈ X \ R.biUnion id) : valAt i Q = 0 := van _ (mem_union_left _ hi)
  have hit (i) (hi : i ∈ M) (iw : i ≠ w) : valAt i Q = 0 :=
    van _ (mem_union_right _ (mem_erase.mpr ⟨iw,hi⟩))
  have nw : valAt w Q ≠ 0 := by
    intro bad
    have dv : form (u p) ∣ Q := by
      by_cases many : 3 < M.card
      · apply line_dvd_zeros (hu p (d.lines _ pr)).1 dq many
        · intro i hi
          have ip := (mem_sdiff.mp hi).1
          exact (form_through ..).mp ((hu.mem (d.lines _ pr)
            (d.sub (private_sub pr ip))).mpr (mem_sdiff.mp ip).1)
        intro i hi
        by_cases iw : i = w
        · exact iw.symm ▸ bad
        exact hit _ hi iw
      omega
    obtain ⟨V,eq,dv'⟩ := divide_through hu (d.lines _ pr) (d:=2) dq dv
    apply nq
    rw [eq]
    have nz : V = 0 := by
      apply vanishing_zero (d.residual h) _ dv'
      intro i hi
      have v := off _ hi
      rw [eq,map_mul,mul_eq_zero,hu.mem (d.lines _ pr) (mem_sdiff.mp hi).1] at v
      exact v.resolve_left (fun m => (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,pr,m⟩))
    rw [nz,mul_zero]
  have ww := d.sub (private_sub pr pw)
  have lines (l) (hl : l ∈ R.erase p) := d.lines _ (mem_of_mem_erase hl)
  apply use_of_jet h hu ww tl zt one
  refine jet_descend h hu ww wu (sub.trans ((private_sub pr).trans d.sub)) zt used ?_
    (repeated_jet d hu ad cd ac za zc zp (u t) Q) ?_ ?_
  · refine (totalDegree_mul ..).trans ?_
    rw [show (lp u (R.erase p)).totalDegree = _ from partner_product
      (fun l hl => (hu l (lines l hl)).1),card_erase_of_mem pr,d.five]
    omega
  · rw [Ne,map_mul,mul_eq_zero,hu.zero lines ww]
    exact not_or.mpr ⟨(mem_sdiff.mp pw).2,nw⟩
  intro i hi out iw
  rw [map_mul,mul_eq_zero,hu.zero lines hi]
  by_cases ir : i ∈ R.biUnion id
  · rw [private_part d pr] at ir
    exact (mem_union.mp ir).imp_right (fun ip => hit _ (mem_sdiff.mpr ⟨ip,out⟩) iw)
  exact .inr (off _ (mem_sdiff.mpr ⟨hi,ir⟩))

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c p q t : F} {R T : D} {S : Point → D} {z : Point}

variable (f : Free X Z R T S a c p z)
include f

theorem Free.on_seven (tl : IsLine X t) (zt : z ∈ t)
    (many : 3 ≤ (users (Z ∩ p) S t).card) :
    (users (Z ∩ p) S t).card = 5 := by
  have zz := f.zz
  have zp := other_row f.h f.d f.e f.sep f.big zz f.ad f.cd f.ne f.za f.zc f.pr f.pa.symm f.pc.symm
  have eq : privateRow R p = p := by
    ext i
    exact ⟨fun hi => (mem_sdiff.mp hi).1,fun ip => mem_sdiff.mpr ⟨ip,disjoint_left.mp f.free ip⟩⟩
  obtain ⟨U,sub,cnt⟩ := exists_subset_card_eq many
  have priv : U ⊆ privateRow R p := by
    rw [eq]
    exact fun _ hi => (mem_inter.mp (mem_filter.mp (sub hi)).1).2
  have all : users (Z ∩ p) S t = Z ∩ p := by
    apply Subset.antisymm (filter_subset ..)
    intro i hi
    obtain ⟨iz,ip⟩ := mem_inter.mp hi
    have one := f.single i (mem_erase.mpr ⟨fun e => zp (e ▸ ip),iz⟩)
    exact mem_filter.mpr ⟨hi,tangent_saturation f.h f.d f.ad f.cd f.ne f.za f.zc zp
      f.pr tl zt priv (fun _ hj => (mem_filter.mp (sub hj)).2)
      (by rw [eq,cnt,f.ps]) (by rw [eq];exact ip) one⟩
  rw [all]
  exact (exact_rows f.h f.d f.e f.sep f.big f.ad f.cd f.ne f.zz f.za f.zc).1 p f.pr

theorem Free.projective_price (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t)
    (two : 2 ≤ t.card) (cold : t.card = 7 → (users X S t).card ≠ 11) :
    3 * (users (Z \ p) S t).card + 6 * (users Z S t).card ≤
      8 * (t.card - 1) + 4 * (t ∩ (X \ R.biUnion id)).card +
        (if t.card = 2 then 1 else 0) := by
  have price := f.weight tl tr zt two cold
  have basic := pencil_cost f.h f.d f.ad f.cd f.ne f.za f.zc tl tr zt two cold
  by_cases six : t.card = 6
  · rw [if_pos six] at price basic
    rw [if_neg (show t.card ≠ 2 by omega)] at price ⊢
    by_cases sixU : (users Z S t).card ≤ 6
    · omega
    have cnt : (users (Z \ p) S t).card + (users (Z ∩ p) S t).card =
        (users Z S t).card := by
      have dis : Disjoint (users (Z \ p) S t) (users (Z ∩ p) S t) :=
        disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_filter.mp a).1).2
          (mem_inter.mp (mem_filter.mp b).1).2
      rw [← card_union_of_disjoint dis]
      congr 1
      ext i
      simp only [users,mem_union,mem_filter,mem_sdiff,mem_inter]
      tauto
    have out : t ∩ (X \ R.biUnion id) = t \ R.biUnion id := by
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun s => ⟨s.1,s.2.2⟩,fun s => ⟨s.1,tl.sub s.1,s.2⟩⟩
    have cross := double_cross f.d tl tr f.ad f.cd f.ne f.za f.zc zt
    have minR := card_sdiff_add_card_inter t (R.biUnion id)
    rw [← out] at minR
    have maxR := (Secants.triples f.h f.d).1 _ tl
    by_cases few : (t ∩ (X \ R.biUnion id)).card ≤ 2
    · have on := f.on_seven tl zt (by omega)
      omega
    have triple := Secants.triple_users f.h f.d (f.d.out_count f.h) tl
      (show (t ∩ (X \ R.biUnion id)).card = 3 by omega)
    have dis : Disjoint (users Z S t) (users (X \ R.biUnion id) S t) :=
      disjoint_left.mpr fun i hi hj =>
        (mem_sdiff.mp (mem_filter.mp hj).1).2 (f.d.core f.h (mem_filter.mp hi).1)
    have inc := card_le_card (show users Z S t ∪ users (X \ R.biUnion id) S t ⊆ users X S t
      from union_subset (fun _ hi => mem_filter.mpr
        ⟨f.h.sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
        (fun _ hi => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,
          (mem_filter.mp hi).2⟩))
    rw [card_union_of_disjoint dis,triple] at inc
    have lim := f.h.lim _ tl
    simp [six] at lim
    omega
  rw [if_neg six] at price basic
  omega


theorem Free.exactly_one
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y) :
    (users Z S a).card + (users Z S c).card = 1 := by
  have five := (f.five_only eq apart be zb off).1
  have h := f.h
  have d := f.d
  have e := f.e
  have sep := f.sep
  have big := f.big
  have ad := f.ad
  have cd := f.cd
  have ne := f.ne
  have zz := f.zz
  have za := f.za
  have zc := f.zc
  let M := (Z.erase z).biUnion S
  let H := M.filter fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b
  have data (t) (ht : t ∈ H) : IsLine X t ∧ 2 ≤ t.card := by
    obtain ⟨y,hy,ty⟩ := mem_biUnion.mp (mem_filter.mp ht).1
    have yx := h.sub (mem_of_mem_erase hy)
    exact ⟨(h.cov y yx).2.1 _ ty,pencil_min h yx ty⟩
  have lines (t) (ht : t ∈ H) := (data t ht).1
  have through (t) (ht : t ∈ H) := (mem_filter.mp ht).2.1
  have outside (t) (ht : t ∈ H) : t ∉ R := by
    intro tr
    obtain ⟨_,zt,ta,tc,_⟩ := mem_filter.mp ht
    have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
    rw [if_pos rfl] at n
    have sub : ({t,a,c} : D) ⊆ R.filter fun m => z ∈ m :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨tr,zt⟩,insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
    have lb := card_le_card sub
    rw [show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ne,rfl⟩] at lb
    omega
  have bh : b ∉ H := fun m => (mem_filter.mp m).2.2.2.2 rfl
  have br := disjoint_left.mp sep.symm be
  let U := insert a (insert c (insert b H))
  have info (t) (ht : t ∈ U) : IsLine X t ∧ z ∈ t := by
    simp only [U,mem_insert] at ht
    rcases ht with rfl|rfl|rfl|ht
    · exact ⟨d.lines _ ad,za⟩
    · exact ⟨d.lines _ cd,zc⟩
    · exact ⟨e.lines _ be,zb⟩
    exact ⟨lines _ ht,through _ ht⟩
  have total := pencil_nodes (H := U) (fun t ht => (info t ht).1) (fun t ht => (info t ht).2) (X.erase z)
  have point (t) (ht : t ∈ U) : (t.erase z ∩ X.erase z).card = t.card - 1 := by
    have inc : t.erase z ⊆ X.erase z := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,(info t ht).1.sub (mem_of_mem_erase hy)⟩
    rw [inter_eq_left.mpr inc,card_erase_of_mem (info t ht).2]
  have ca : c ∉ insert b H := by
    intro m
    exact (mem_insert.mp m).elim (fun u => br (u ▸ cd)) (fun u => (mem_filter.mp u).2.2.2.1 rfl)
  have aa : a ∉ insert c (insert b H) := by
    intro m
    have u := (mem_insert.mp m).resolve_left ne
    exact (mem_insert.mp u).elim (fun v => br (v ▸ ad)) (fun v => (mem_filter.mp v).2.2.1 rfl)
  rw [sum_congr rfl point,card_erase_of_mem (h.sub zz),h.gc.1] at total
  unfold U at total
  rw [sum_insert aa,sum_insert ca,sum_insert bh] at total
  rw [f.sa,f.sc] at total
  have access (t) (ht : t ∈ H) : ∃ i ∈ Z.erase z, t ∈ S i :=
    mem_biUnion.mp (mem_filter.mp ht).1
  have two := two_count h zz f.single through access
  let B := X \ R.biUnion id
  have ln (t) (ht : t ∈ insert b H) : IsLine X t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).1
  have thr (t) (ht : t ∈ insert b H) : z ∈ t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).2
  have extra := pencil_nodes ln thr B
  have reduced (t) (_ht : t ∈ insert b H) : (t.erase z ∩ B).card = (t ∩ B).card := by
    have same : t.erase z ∩ B = t ∩ B := by
      ext j
      simp only [mem_inter,mem_erase]
      exact ⟨fun p => ⟨p.1.2,p.2⟩,fun p => ⟨⟨fun e =>
        (mem_sdiff.mp p.2).2 (e.symm ▸ d.core h zz),p.1⟩,p.2⟩⟩
    rw [same]
  rw [sum_congr rfl reduced,sum_insert bh,show B.card = 6 from d.out_count h] at extra
  have cross := double_cross d (e.lines _ be) br ad cd ne za zc zb
  have resid := card_sdiff_add_card_inter b (R.biUnion id)
  have diff : b \ R.biUnion id = b ∩ B := by
    ext j
    simp only [B,mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,(e.lines _ be).sub p.1,p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  rw [diff] at resid
  have low := (e.priv h be).trans (card_le_card sdiff_subset)
  have rate (t) (ht : t ∈ H) :
      3 * (users (Z \ p) S t).card + 6 * (users Z S t).card ≤
      8 * (t.card - 1) + 4 * (t ∩ B).card + (if t.card = 2 then 1 else 0) := by
    apply f.projective_price (lines _ ht) (outside _ ht) (through _ ht) (data _ ht).2
    intro seven us
    rcases locate_peak h d e sep big zz eq apart ad cd ne za zc (lines t ht) (through t ht) seven us with u|u
    · exact (mem_filter.mp ht).2.2.1 u
    · exact (mem_filter.mp ht).2.2.2.1 u
  have charge := sum_le_sum rate
  simp only [sum_add_distrib,← mul_sum,← card_filter] at charge
  have zp := other_row h d e sep big zz ad cd ne za zc f.pr f.pa.symm f.pc.symm
  have all : (Z \ p).erase z ⊆ H.biUnion (users (Z \ p) S) := by
    intro i hi
    obtain ⟨iz,ip⟩ := mem_erase.mp hi
    obtain ⟨ic,out⟩ := mem_sdiff.mp ip
    have hit : z ∈ (S i).biUnion id := by
      rw [(h.cov i (h.sub ic)).2.2]
      exact mem_erase.mpr ⟨iz.symm,h.sub zz⟩
    obtain ⟨t,ti,zt⟩ := mem_biUnion.mp hit
    have edge : i ∈ Z.erase z := mem_erase.mpr ⟨iz,ic⟩
    have ta : t ≠ a := fun et => out (six_seven_hit h d (d.core h ic) ad f.sa
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pa,ad⟩)))
    have tc : t ≠ c := fun et => out (six_seven_hit h d (d.core h ic) cd f.sc
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pc,cd⟩)))
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,edge,ti⟩,zt,ta,tc,
      fun et => off i edge (et ▸ ti)⟩,mem_filter.mpr ⟨ip,ti⟩⟩
  have demand := (card_le_card all).trans card_biUnion_le
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨zz,zp⟩),card_sdiff,inter_comm,
    (exact_rows h d e sep big ad cd ne zz za zc).1 _ f.pr,big] at demand
  have sub : Z.erase z ⊆ (users Z S a ∪ users Z S c) ∪ H.biUnion (users Z S) := by
    intro y hy
    obtain ⟨yz,yy⟩ := mem_erase.mp hy
    have hit : z ∈ (S y).biUnion id := by
      rw [(h.cov y (h.sub yy)).2.2]
      exact mem_erase.mpr ⟨yz.symm,h.sub zz⟩
    obtain ⟨t,ty,zt⟩ := mem_biUnion.mp hit
    by_cases ta : t = a
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨yy,ta ▸ ty⟩))
    by_cases tc : t = c
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yy,tc ▸ ty⟩))
    have tb : t ≠ b := fun u => off _ hy (u ▸ ty)
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨y,hy,ty⟩,zt,ta,tc,tb⟩,mem_filter.mpr ⟨yy,ty⟩⟩)
  have load := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_biUnion_le))
  rw [card_erase_of_mem zz,big] at load
  have first := pencil_six_carrier h d ad f.sa
  have second := pencil_six_carrier h d cd f.sc
  by_contra bad
  have both : (users Z S a).Nonempty ∧ (users Z S c).Nonempty :=
    ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩
  obtain ⟨⟨x,hx⟩,y,hy⟩ := both
  have uniq := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
  rw [if_pos rfl] at uniq
  exact no_two_users h d ad cd ne za zc f.sa f.sc uniq hx hy

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

/- Five -/
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c p q t : F} {R T H : D} {S : Point → D} {z : Point}

def GoodFive (Z : F) (S : Point → D) (p t : F) : Prop :=
  t.card = 5 ∧ 4 ≤ (users (Z \ p) S t).card

variable (f : Free X Z R T S a c p z)
include f

theorem Free.tight (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t)
    (two : 2 ≤ t.card) (cold : t.card = 7 → (users X S t).card ≠ 11) :
    3 * (users (Z \ p) S t).card ≤
      2 * (t.card - 1) + (t ∩ (X \ R.biUnion id)).card + (if t.card = 2 then 1 else 0) +
      3 * (if GoodFive Z S p t ∨ t.card = 7 then 1 else 0) := by
  have sub := card_le_card (show users (Z \ p) S t ⊆ users Z S t from
    fun _ hi => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
  have base := pencil_cost f.h f.d f.ad f.cd f.ne f.za f.zc tl tr zt two cold
  have bound := f.weight tl tr zt two cold
  have top := f.h.cap _ tl
  have cross := double_cross f.d tl tr f.ad f.cd f.ne f.za f.zc zt
  have minR := card_sdiff_add_card_inter t (R.biUnion id)
  have out : t ∩ (X \ R.biUnion id) = t \ R.biUnion id := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun s => ⟨s.1,s.2.2⟩,fun s => ⟨s.1,tl.sub s.1,s.2⟩⟩
  rw [← out] at minR
  have cap := (Secants.triples f.h f.d).1 t tl
  by_cases six : t.card = 6
  · rw [if_pos six] at bound
    by_cases few : (t ∩ (X \ R.biUnion id)).card ≤ 2
    · omega
    have triple := Secants.triple_users f.h f.d (f.d.out_count f.h) tl
      (show (t ∩ (X \ R.biUnion id)).card = 3 by omega)
    have dis : Disjoint (users Z S t) (users (X \ R.biUnion id) S t) :=
      disjoint_left.mpr fun i hi hj =>
        (mem_sdiff.mp (mem_filter.mp hj).1).2 (f.d.core f.h (mem_filter.mp hi).1)
    have inc := card_le_card (show users Z S t ∪ users (X \ R.biUnion id) S t ⊆ users X S t
      from union_subset (fun _ hi => mem_filter.mpr
        ⟨f.h.sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
        (fun _ hi => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,
          (mem_filter.mp hi).2⟩))
    rw [card_union_of_disjoint dis,triple] at inc
    have lim := f.h.lim _ tl
    simp [six] at lim
    omega
  rw [if_neg six] at base bound
  by_cases small : t.card = 3
  · have := smallThree f.h tl small
    omega
  by_cases four : t.card = 4
  · by_cases few : (t ∩ (X \ R.biUnion id)).card ≤ 2
    · have := f.four tl tr zt few four
      omega
    omega
  unfold GoodFive
  split_ifs at bound ⊢ <;> omega

theorem Free.two_fives
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y) :
    2 ≤ ((((Z.erase z).biUnion S).filter (fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b)).filter
      (GoodFive Z S p)).card := by
  have h := f.h
  have d := f.d
  have e := f.e
  have sep := f.sep
  have big := f.big
  have ad := f.ad
  have cd := f.cd
  have ne := f.ne
  have zz := f.zz
  have za := f.za
  have zc := f.zc
  let M := (Z.erase z).biUnion S
  let H := M.filter fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b
  have data (t) (ht : t ∈ H) : IsLine X t ∧ 2 ≤ t.card := by
    obtain ⟨y,hy,ty⟩ := mem_biUnion.mp (mem_filter.mp ht).1
    have yx := h.sub (mem_of_mem_erase hy)
    exact ⟨(h.cov y yx).2.1 _ ty,pencil_min h yx ty⟩
  have lines (t) (ht : t ∈ H) := (data t ht).1
  have through (t) (ht : t ∈ H) := (mem_filter.mp ht).2.1
  have outside (t) (ht : t ∈ H) : t ∉ R := by
    intro tr
    obtain ⟨_,zt,ta,tc,_⟩ := mem_filter.mp ht
    have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
    rw [if_pos rfl] at n
    have sub : ({t,a,c} : D) ⊆ R.filter fun m => z ∈ m :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨tr,zt⟩,insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
    have lb := card_le_card sub
    rw [show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ne,rfl⟩] at lb
    omega
  have bh : b ∉ H := fun m => (mem_filter.mp m).2.2.2.2 rfl
  have br := disjoint_left.mp sep.symm be
  let U := insert a (insert c (insert b H))
  have info (t) (ht : t ∈ U) : IsLine X t ∧ z ∈ t := by
    simp only [U,mem_insert] at ht
    rcases ht with rfl|rfl|rfl|ht
    · exact ⟨d.lines _ ad,za⟩
    · exact ⟨d.lines _ cd,zc⟩
    · exact ⟨e.lines _ be,zb⟩
    exact ⟨lines _ ht,through _ ht⟩
  have total := pencil_nodes (H := U) (fun t ht => (info t ht).1) (fun t ht => (info t ht).2) (X.erase z)
  have point (t) (ht : t ∈ U) : (t.erase z ∩ X.erase z).card = t.card - 1 := by
    have inc : t.erase z ⊆ X.erase z := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,(info t ht).1.sub (mem_of_mem_erase hy)⟩
    rw [inter_eq_left.mpr inc,card_erase_of_mem (info t ht).2]
  have ca : c ∉ insert b H := by
    intro m
    exact (mem_insert.mp m).elim (fun u => br (u ▸ cd)) (fun u => (mem_filter.mp u).2.2.2.1 rfl)
  have aa : a ∉ insert c (insert b H) := by
    intro m
    have u := (mem_insert.mp m).resolve_left ne
    exact (mem_insert.mp u).elim (fun v => br (v ▸ ad)) (fun v => (mem_filter.mp v).2.2.1 rfl)
  rw [sum_congr rfl point,card_erase_of_mem (h.sub zz),h.gc.1] at total
  unfold U at total
  rw [sum_insert aa,sum_insert ca,sum_insert bh] at total
  rw [f.sa,f.sc] at total
  have access (t) (ht : t ∈ H) : ∃ i ∈ Z.erase z, t ∈ S i :=
    mem_biUnion.mp (mem_filter.mp ht).1
  have two := two_count h zz f.single through access
  let B := X \ R.biUnion id
  have ln (t) (ht : t ∈ insert b H) : IsLine X t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).1
  have thr (t) (ht : t ∈ insert b H) : z ∈ t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).2
  have extra := pencil_nodes ln thr B
  have reduced (t) (_ht : t ∈ insert b H) : (t.erase z ∩ B).card = (t ∩ B).card := by
    have same : t.erase z ∩ B = t ∩ B := by
      ext j
      simp only [mem_inter,mem_erase]
      exact ⟨fun p => ⟨p.1.2,p.2⟩,fun p => ⟨⟨fun e =>
        (mem_sdiff.mp p.2).2 (e.symm ▸ d.core h zz),p.1⟩,p.2⟩⟩
    rw [same]
  rw [sum_congr rfl reduced,sum_insert bh,show B.card = 6 from d.out_count h] at extra
  have cross := double_cross d (e.lines _ be) br ad cd ne za zc zb
  have resid := card_sdiff_add_card_inter b (R.biUnion id)
  have diff : b \ R.biUnion id = b ∩ B := by
    ext j
    simp only [B,mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,(e.lines _ be).sub p.1,p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  rw [diff] at resid
  have low := (e.priv h be).trans (card_le_card sdiff_subset)
  have rate (t) (ht : t ∈ H) :
      3 * (users (Z \ p) S t).card ≤
      2 * (t.card - 1) + (t ∩ B).card + (if t.card = 2 then 1 else 0) +
      3 * (if GoodFive Z S p t ∨ t.card = 7 then 1 else 0) := by
    apply f.tight (lines _ ht) (outside _ ht) (through _ ht) (data _ ht).2
    intro seven us
    rcases locate_peak h d e sep big zz eq apart ad cd ne za zc (lines t ht) (through t ht) seven us with u|u
    · exact (mem_filter.mp ht).2.2.1 u
    · exact (mem_filter.mp ht).2.2.2.1 u
  have charge := sum_le_sum rate
  simp only [sum_add_distrib,← mul_sum,← card_filter] at charge
  have zp := other_row h d e sep big zz ad cd ne za zc f.pr f.pa.symm f.pc.symm
  have all : (Z \ p).erase z ⊆ H.biUnion (users (Z \ p) S) := by
    intro i hi
    obtain ⟨iz,ip⟩ := mem_erase.mp hi
    obtain ⟨ic,out⟩ := mem_sdiff.mp ip
    have hit : z ∈ (S i).biUnion id := by
      rw [(h.cov i (h.sub ic)).2.2]
      exact mem_erase.mpr ⟨iz.symm,h.sub zz⟩
    obtain ⟨t,ti,zt⟩ := mem_biUnion.mp hit
    have edge : i ∈ Z.erase z := mem_erase.mpr ⟨iz,ic⟩
    have ta : t ≠ a := fun et => out (six_seven_hit h d (d.core h ic) ad f.sa
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pa,ad⟩)))
    have tc : t ≠ c := fun et => out (six_seven_hit h d (d.core h ic) cd f.sc
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pc,cd⟩)))
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,edge,ti⟩,zt,ta,tc,
      fun et => off i edge (et ▸ ti)⟩,mem_filter.mpr ⟨ip,ti⟩⟩
  have demand := (card_le_card all).trans card_biUnion_le
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨zz,zp⟩),card_sdiff,inter_comm,
    (exact_rows h d e sep big ad cd ne zz za zc).1 _ f.pr,big] at demand

  obtain ⟨bs,ns⟩ := f.five_only eq apart be zb off
  change (H.filter (fun t => t.card = 6)).card = 1 at ns
  have count : 2 ≤ (H.filter (fun t => GoodFive Z S p t ∨ t.card = 7)).card := by omega
  have cost (t) (ht : t ∈ H) :
      2 * (if t.card = 6 then 1 else 0) + 2 * (if t.card = 7 then 1 else 0) +
        (if GoodFive Z S p t ∨ t.card = 7 then 1 else 0) ≤ (t ∩ B).card := by
    have touch := double_cross d (lines _ ht) (outside _ ht) ad cd ne za zc (through _ ht)
    have diff : t ∩ B = t \ R.biUnion id := by
      ext i
      simp only [B,mem_inter,mem_sdiff]
      exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,(lines _ ht).sub q.1,q.2⟩⟩
    have out := card_sdiff_add_card_inter t (R.biUnion id)
    rw [← diff] at out
    unfold GoodFive
    split_ifs <;> omega
  have max := sum_le_sum cost
  simp only [sum_add_distrib,← mul_sum,← card_filter] at max
  have none : (H.filter (fun t => t.card = 7)).card = 0 := by omega
  have same : H.filter (fun t => GoodFive Z S p t ∨ t.card = 7) ⊆ H.filter (GoodFive Z S p) := by
    intro t ht
    obtain ⟨th,prop⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨th,prop.resolve_right (fun seven =>
      not_lt_of_ge none.le (card_pos.mpr ⟨t,mem_filter.mpr ⟨th,seven⟩⟩))⟩
  exact count.trans (card_le_card same)

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c p q t : F} {R T H : D} {S : Point → D} {z : Point}

def freq (H : D) (k : ℕ) := (H.filter (fun t => t.card = k)).card

variable (f : Free X Z R T S a c p z)
include f

theorem Free.strict_weight (tl : IsLine X t) (tr : t ∉ R) (zt : z ∈ t)
    (two : 2 ≤ t.card) (cold : t.card = 7 → (users X S t).card ≠ 11) :
    3 * (users (Z \ p) S t).card + 6 * (if t.card = 6 then 1 else 0) +
      6 * (if t.card = 6 ∧ 7 ≤ (users Z S t).card then 1 else 0) ≤
      2 * (t.card - 1) + 4 * (t ∩ (X \ R.biUnion id)).card +
        (if t.card = 2 then 1 else 0) := by
  have first := f.weight tl tr zt two cold
  by_cases bad : t.card = 6 ∧ 7 ≤ (users Z S t).card
  · have last := f.projective_price tl tr zt two cold
    rw [if_pos bad,if_pos bad.1]
    omega
  rw [if_neg bad,mul_zero,add_zero]
  exact first

/-- In the 6,6 case exactly two ordinary pencil size lists survive. -/
theorem Free.shapes
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y) :
    let L := ((Z.erase z).biUnion S).filter (fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b)
    (∀ t ∈ L, (users Z S t).card = t.card - 1 + (if t.card = 6 then 1 else 0)) ∧
    freq L 6 = 1 ∧ freq L 7 = 0 ∧ freq L 3 = 0 ∧
    ((freq L 5 = 2 ∧ freq L 4 = 2 ∧ freq L 2 = 2) ∨
      (freq L 5 = 3 ∧ freq L 4 = 1 ∧ freq L 2 = 1)) := by
  intro L
  obtain ⟨five,one⟩ := f.five_only eq apart be zb off
  have unique := f.exactly_one eq apart be zb off
  have good := f.two_fives eq apart be zb off
  have h := f.h
  have d := f.d
  have e := f.e
  have sep := f.sep
  have big := f.big
  have ad := f.ad
  have cd := f.cd
  have ne := f.ne
  have zz := f.zz
  have za := f.za
  have zc := f.zc
  let M := (Z.erase z).biUnion S
  let H := M.filter fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b
  have data (t) (ht : t ∈ H) : IsLine X t ∧ 2 ≤ t.card := by
    obtain ⟨y,hy,ty⟩ := mem_biUnion.mp (mem_filter.mp ht).1
    have yx := h.sub (mem_of_mem_erase hy)
    exact ⟨(h.cov y yx).2.1 _ ty,pencil_min h yx ty⟩
  have lines (t) (ht : t ∈ H) := (data t ht).1
  have through (t) (ht : t ∈ H) := (mem_filter.mp ht).2.1
  have outside (t) (ht : t ∈ H) : t ∉ R := by
    intro tr
    obtain ⟨_,zt,ta,tc,_⟩ := mem_filter.mp ht
    have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
    rw [if_pos rfl] at n
    have sub : ({t,a,c} : D) ⊆ R.filter fun m => z ∈ m :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨tr,zt⟩,insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
    have lb := card_le_card sub
    rw [show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ne,rfl⟩] at lb
    omega
  have bh : b ∉ H := fun m => (mem_filter.mp m).2.2.2.2 rfl
  have br := disjoint_left.mp sep.symm be
  let U := insert a (insert c (insert b H))
  have info (t) (ht : t ∈ U) : IsLine X t ∧ z ∈ t := by
    simp only [U,mem_insert] at ht
    rcases ht with rfl|rfl|rfl|ht
    · exact ⟨d.lines _ ad,za⟩
    · exact ⟨d.lines _ cd,zc⟩
    · exact ⟨e.lines _ be,zb⟩
    exact ⟨lines _ ht,through _ ht⟩
  have total := pencil_nodes (H := U) (fun t ht => (info t ht).1) (fun t ht => (info t ht).2) (X.erase z)
  have point (t) (ht : t ∈ U) : (t.erase z ∩ X.erase z).card = t.card - 1 := by
    have inc : t.erase z ⊆ X.erase z := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,(info t ht).1.sub (mem_of_mem_erase hy)⟩
    rw [inter_eq_left.mpr inc,card_erase_of_mem (info t ht).2]
  have ca : c ∉ insert b H := by
    intro m
    exact (mem_insert.mp m).elim (fun u => br (u ▸ cd)) (fun u => (mem_filter.mp u).2.2.2.1 rfl)
  have aa : a ∉ insert c (insert b H) := by
    intro m
    have u := (mem_insert.mp m).resolve_left ne
    exact (mem_insert.mp u).elim (fun v => br (v ▸ ad)) (fun v => (mem_filter.mp v).2.2.1 rfl)
  rw [sum_congr rfl point,card_erase_of_mem (h.sub zz),h.gc.1] at total
  unfold U at total
  rw [sum_insert aa,sum_insert ca,sum_insert bh] at total
  rw [f.sa,f.sc] at total
  have access (t) (ht : t ∈ H) : ∃ i ∈ Z.erase z, t ∈ S i :=
    mem_biUnion.mp (mem_filter.mp ht).1
  have two := two_count h zz f.single through access
  let B := X \ R.biUnion id
  have ln (t) (ht : t ∈ insert b H) : IsLine X t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).1
  have thr (t) (ht : t ∈ insert b H) : z ∈ t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).2
  have extra := pencil_nodes ln thr B
  have reduced (t) (_ht : t ∈ insert b H) : (t.erase z ∩ B).card = (t ∩ B).card := by
    have same : t.erase z ∩ B = t ∩ B := by
      ext j
      simp only [mem_inter,mem_erase]
      exact ⟨fun p => ⟨p.1.2,p.2⟩,fun p => ⟨⟨fun e =>
        (mem_sdiff.mp p.2).2 (e.symm ▸ d.core h zz),p.1⟩,p.2⟩⟩
    rw [same]
  rw [sum_congr rfl reduced,sum_insert bh,show B.card = 6 from d.out_count h] at extra
  have cross := double_cross d (e.lines _ be) br ad cd ne za zc zb
  have resid := card_sdiff_add_card_inter b (R.biUnion id)
  have diff : b \ R.biUnion id = b ∩ B := by
    ext j
    simp only [B,mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,(e.lines _ be).sub p.1,p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  rw [diff] at resid
  have low := (e.priv h be).trans (card_le_card sdiff_subset)
  let surplus : F → Prop := fun t => t.card = 6 ∧ 7 ≤ (users Z S t).card
  have rate (t) (ht : t ∈ H) :
      3 * (users (Z \ p) S t).card + 6 * (if t.card = 6 then 1 else 0) +
        6 * (if surplus t then 1 else 0) ≤
      2 * (t.card - 1) + 4 * (t ∩ B).card + (if t.card = 2 then 1 else 0) := by
    unfold surplus
    apply f.strict_weight (lines _ ht) (outside _ ht) (through _ ht) (data _ ht).2
    intro seven us
    rcases locate_peak h d e sep big zz eq apart ad cd ne za zc (lines t ht) (through t ht) seven us with u|u
    · exact (mem_filter.mp ht).2.2.1 u
    · exact (mem_filter.mp ht).2.2.2.1 u
  have charge := sum_le_sum rate
  simp only [sum_add_distrib,← mul_sum,← card_filter] at charge
  have zp := other_row h d e sep big zz ad cd ne za zc f.pr f.pa.symm f.pc.symm
  have all : (Z \ p).erase z ⊆ H.biUnion (users (Z \ p) S) := by
    intro i hi
    obtain ⟨iz,ip⟩ := mem_erase.mp hi
    obtain ⟨ic,out⟩ := mem_sdiff.mp ip
    have hit : z ∈ (S i).biUnion id := by
      rw [(h.cov i (h.sub ic)).2.2]
      exact mem_erase.mpr ⟨iz.symm,h.sub zz⟩
    obtain ⟨t,ti,zt⟩ := mem_biUnion.mp hit
    have edge : i ∈ Z.erase z := mem_erase.mpr ⟨iz,ic⟩
    have ta : t ≠ a := fun et => out (six_seven_hit h d (d.core h ic) ad f.sa
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pa,ad⟩)))
    have tc : t ≠ c := fun et => out (six_seven_hit h d (d.core h ic) cd f.sc
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pc,cd⟩)))
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,edge,ti⟩,zt,ta,tc,
      fun et => off i edge (et ▸ ti)⟩,mem_filter.mpr ⟨ip,ti⟩⟩
  have demand := (card_le_card all).trans card_biUnion_le
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨zz,zp⟩),card_sdiff,inter_comm,
    (exact_rows h d e sep big ad cd ne zz za zc).1 _ f.pr,big] at demand
  have sub : Z.erase z ⊆ (users Z S a ∪ users Z S c) ∪ H.biUnion (users Z S) := by
    intro y hy
    obtain ⟨yz,yy⟩ := mem_erase.mp hy
    have hit : z ∈ (S y).biUnion id := by
      rw [(h.cov y (h.sub yy)).2.2]
      exact mem_erase.mpr ⟨yz.symm,h.sub zz⟩
    obtain ⟨t,ty,zt⟩ := mem_biUnion.mp hit
    by_cases ta : t = a
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨yy,ta ▸ ty⟩))
    by_cases tc : t = c
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yy,tc ▸ ty⟩))
    have tb : t ≠ b := fun u => off _ hy (u ▸ ty)
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨y,hy,ty⟩,zt,ta,tc,tb⟩,mem_filter.mpr ⟨yy,ty⟩⟩)
  have load := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_biUnion_le))
  rw [card_erase_of_mem zz,big] at load

  change (H.filter (fun t => t.card = 6)).card = 1 at one
  change 2 ≤ (H.filter (GoodFive Z S p)).card at good
  have high := good.trans (card_le_card (show H.filter (GoodFive Z S p) ⊆
      H.filter (fun t => t.card = 5) from fun _ ht =>
        mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩))
  have costzero : (∑ i ∈ H, if surplus i then (1:ℕ) else 0) = 0 := by omega
  have no : (H.filter surplus).card = 0 := by
    rw [card_filter]
    exact costzero
  have cost (t) (ht : t ∈ H) :
      (if t.card = 5 then 1 else 0) + 2 * (if t.card = 6 then 1 else 0) +
        3 * (if t.card = 7 then 1 else 0) ≤ (t ∩ B).card := by
    have touch := double_cross d (lines _ ht) (outside _ ht) ad cd ne za zc (through _ ht)
    have diff : t ∩ B = t \ R.biUnion id := by
      ext i
      simp only [B,mem_inter,mem_sdiff]
      exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,(lines _ ht).sub q.1,q.2⟩⟩
    have out := card_sdiff_add_card_inter t (R.biUnion id)
    rw [← diff] at out
    split_ifs <;> omega
  have max := sum_le_sum cost
  simp only [sum_add_distrib,← mul_sum,← card_filter] at max
  have no7 : (H.filter (fun t => t.card = 7)).card = 0 := by omega
  have not7 (t) (ht : t ∈ H) : t.card ≠ 7 := fun seven =>
    not_lt_of_ge no7.le (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,seven⟩⟩)
  have lim (t) (ht : t ∈ H) :
      (users Z S t).card ≤ t.card - 1 + (if t.card = 6 then 1 else 0) := by
    by_cases six : t.card = 6
    · rw [if_pos six,six]
      have neg : ¬ 7 ≤ (users Z S t).card := fun size =>
        not_lt_of_ge no.le (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,six,size⟩⟩)
      omega
    have u := pencil_cost h d ad cd ne za zc (lines _ ht) (outside _ ht) (through _ ht)
      (data _ ht).2 (fun i => False.elim (not7 _ ht i))
    rw [if_neg six] at u ⊢
    omega
  have paid := sum_le_sum lim
  have paid' := paid
  rw [sum_add_distrib,← card_filter] at paid'
  have tight := (sum_eq_sum_iff_of_le lim).mp (le_antisymm paid (by
    rw [sum_add_distrib,← card_filter]
    omega))
  have not3 (t) (ht : t ∈ H) : t.card ≠ 3 := by
    intro st
    have s := smallThree h (lines _ ht) st
    have e := tight t ht
    rw [st] at e
    simp at e
    omega
  have no3 : (H.filter (fun t => t.card = 3)).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun t ht => not3 t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  have term (t) (ht : t ∈ H) :
      t.card - 1 = (if t.card = 2 then 1 else 0) + 3 * (if t.card = 4 then 1 else 0) +
        4 * (if t.card = 5 then 1 else 0) + 5 * (if t.card = 6 then 1 else 0) := by
    have low := (data _ ht).2
    have top := h.cap _ (lines _ ht)
    have non3 := not3 t ht
    have non7 := not7 t ht
    split_ifs <;> omega
  have sum := sum_congr rfl term
  simp only [sum_add_distrib,← mul_sum,← card_filter] at sum
  refine ⟨tight,one,no7,no3,?_⟩
  change ((freq H 5 = 2 ∧ freq H 4 = 2 ∧ freq H 2 = 2) ∨
      (freq H 5 = 3 ∧ freq H 4 = 1 ∧ freq H 2 = 1))
  unfold freq
  have three_or_two : (H.filter (fun t => t.card = 5)).card = 2 ∨
      (H.filter (fun t => t.card = 5)).card = 3 := by omega
  rcases three_or_two with nou|nou
  · left
    have k : (H.filter (fun t => t.card = 2)).card = 2 := by omega
    exact ⟨nou,by omega,k⟩
  · right
    have k : (H.filter (fun t => t.card = 2)).card = 1 := by omega
    exact ⟨nou,by omega,k⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c p q t : F} {R T H : D} {S : Point → D} {z : Point}

variable (f : Free X Z R T S a c p z)
include f

theorem Free.last
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y) :
    let L := ((Z.erase z).biUnion S).filter (fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b)
    freq L 5 = 3 ∧ freq L 4 = 1 ∧ freq L 2 = 1 := by
  intro L
  obtain ⟨_,one,no7,_,bad|good⟩ := f.shapes eq apart be zb off
  swap
  · exact good
  exfalso
  have five := (f.five_only eq apart be zb off).1
  have h := f.h
  have d := f.d
  have e := f.e
  have sep := f.sep
  have big := f.big
  have ad := f.ad
  have cd := f.cd
  have ne := f.ne
  have zz := f.zz
  have za := f.za
  have zc := f.zc
  let M := (Z.erase z).biUnion S
  let H := M.filter fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b
  have data (t) (ht : t ∈ H) : IsLine X t ∧ 2 ≤ t.card := by
    obtain ⟨y,hy,ty⟩ := mem_biUnion.mp (mem_filter.mp ht).1
    have yx := h.sub (mem_of_mem_erase hy)
    exact ⟨(h.cov y yx).2.1 _ ty,pencil_min h yx ty⟩
  have lines (t) (ht : t ∈ H) := (data t ht).1
  have through (t) (ht : t ∈ H) := (mem_filter.mp ht).2.1
  have outside (t) (ht : t ∈ H) : t ∉ R := by
    intro tr
    obtain ⟨_,zt,ta,tc,_⟩ := mem_filter.mp ht
    have n := (exact_rows h d e sep big ad cd ne zz za zc).2 z zz
    rw [if_pos rfl] at n
    have sub : ({t,a,c} : D) ⊆ R.filter fun m => z ∈ m :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨tr,zt⟩,insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨ad,za⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨cd,zc⟩)⟩⟩
    have lb := card_le_card sub
    rw [show ({t,a,c} : D).card = 3 from card_eq_three.mpr ⟨t,a,c,ta,tc,ne,rfl⟩] at lb
    omega
  have bh : b ∉ H := fun m => (mem_filter.mp m).2.2.2.2 rfl
  have br := disjoint_left.mp sep.symm be
  let U := insert a (insert c (insert b H))
  have info (t) (ht : t ∈ U) : IsLine X t ∧ z ∈ t := by
    simp only [U,mem_insert] at ht
    rcases ht with rfl|rfl|rfl|ht
    · exact ⟨d.lines _ ad,za⟩
    · exact ⟨d.lines _ cd,zc⟩
    · exact ⟨e.lines _ be,zb⟩
    exact ⟨lines _ ht,through _ ht⟩
  have total := pencil_nodes (H := U) (fun t ht => (info t ht).1) (fun t ht => (info t ht).2) (X.erase z)
  have point (t) (ht : t ∈ U) : (t.erase z ∩ X.erase z).card = t.card - 1 := by
    have inc : t.erase z ⊆ X.erase z := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,(info t ht).1.sub (mem_of_mem_erase hy)⟩
    rw [inter_eq_left.mpr inc,card_erase_of_mem (info t ht).2]
  have ca : c ∉ insert b H := by
    intro m
    exact (mem_insert.mp m).elim (fun u => br (u ▸ cd)) (fun u => (mem_filter.mp u).2.2.2.1 rfl)
  have aa : a ∉ insert c (insert b H) := by
    intro m
    have u := (mem_insert.mp m).resolve_left ne
    exact (mem_insert.mp u).elim (fun v => br (v ▸ ad)) (fun v => (mem_filter.mp v).2.2.1 rfl)
  rw [sum_congr rfl point,card_erase_of_mem (h.sub zz),h.gc.1] at total
  unfold U at total
  rw [sum_insert aa,sum_insert ca,sum_insert bh] at total
  rw [f.sa,f.sc] at total
  let B := X \ R.biUnion id
  have ln (t) (ht : t ∈ insert b H) : IsLine X t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).1
  have thr (t) (ht : t ∈ insert b H) : z ∈ t :=
    (info _ (mem_insert_of_mem (mem_insert_of_mem ht))).2
  have extra := pencil_nodes ln thr B
  have reduced (t) (_ht : t ∈ insert b H) : (t.erase z ∩ B).card = (t ∩ B).card := by
    have same : t.erase z ∩ B = t ∩ B := by
      ext j
      simp only [mem_inter,mem_erase]
      exact ⟨fun p => ⟨p.1.2,p.2⟩,fun p => ⟨⟨fun e =>
        (mem_sdiff.mp p.2).2 (e.symm ▸ d.core h zz),p.1⟩,p.2⟩⟩
    rw [same]
  rw [sum_congr rfl reduced,sum_insert bh,show B.card = 6 from d.out_count h] at extra
  have cross := double_cross d (e.lines _ be) br ad cd ne za zc zb
  have resid := card_sdiff_add_card_inter b (R.biUnion id)
  have diff : b \ R.biUnion id = b ∩ B := by
    ext j
    simp only [B,mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,(e.lines _ be).sub p.1,p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  rw [diff] at resid
  have zp := other_row h d e sep big zz ad cd ne za zc f.pr f.pa.symm f.pc.symm
  have all : (Z \ p).erase z ⊆ H.biUnion (users (Z \ p) S) := by
    intro i hi
    obtain ⟨iz,ip⟩ := mem_erase.mp hi
    obtain ⟨ic,out⟩ := mem_sdiff.mp ip
    have hit : z ∈ (S i).biUnion id := by
      rw [(h.cov i (h.sub ic)).2.2]
      exact mem_erase.mpr ⟨iz.symm,h.sub zz⟩
    obtain ⟨t,ti,zt⟩ := mem_biUnion.mp hit
    have edge : i ∈ Z.erase z := mem_erase.mpr ⟨iz,ic⟩
    have ta : t ≠ a := fun et => out (six_seven_hit h d (d.core h ic) ad f.sa
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pa,ad⟩)))
    have tc : t ≠ c := fun et => out (six_seven_hit h d (d.core h ic) cd f.sc
      (et ▸ ti) f.pr f.ps (f.lone (mem_erase.mpr ⟨f.pc,cd⟩)))
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,edge,ti⟩,zt,ta,tc,
      fun et => off i edge (et ▸ ti)⟩,mem_filter.mpr ⟨ip,ti⟩⟩
  have demand := (card_le_card all).trans card_biUnion_le
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨zz,zp⟩),card_sdiff,inter_comm,
    (exact_rows h d e sep big ad cd ne zz za zc).1 _ f.pr,big] at demand
  change freq H 5 = 2 ∧ freq H 4 = 2 ∧ freq H 2 = 2 at bad
  change freq H 6 = 1 at one
  change freq H 7 = 0 at no7
  unfold freq at one no7 bad
  have not7 (t) (ht : t ∈ H) : t.card ≠ 7 := fun seven =>
    not_lt_of_ge no7.le (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,seven⟩⟩)
  let fails : F → Prop := fun t => t.card = 2 ∧ (users (Z \ p) S t).card = 0
  have price (t) (ht : t ∈ H) :
      3 * (users (Z \ p) S t).card +
        3 * (if fails t then 1 else 0) ≤
      2 * (t.card - 1) + (t ∩ B).card + (if t.card = 2 then 1 else 0) +
        3 * (if t.card = 5 then 1 else 0) := by
    unfold fails
    have bound := f.tight (lines _ ht) (outside _ ht) (through _ ht) (data _ ht).2
      (fun seven => False.elim (not7 _ ht seven))
    change 3 * (users (Z \ p) S t).card ≤
      2 * (t.card - 1) + (t ∩ B).card + (if t.card = 2 then 1 else 0) +
      3 * (if GoodFive Z S p t ∨ t.card = 7 then 1 else 0) at bound
    have nt := not7 _ ht
    by_cases dead : t.card = 2 ∧ (users (Z \ p) S t).card = 0
    · rw [if_pos dead,if_pos dead.1]
      omega
    rw [if_neg dead]
    unfold GoodFive at bound
    split_ifs at bound ⊢ <;> omega
  have spend := sum_le_sum price
  simp only [sum_add_distrib,← mul_sum,← card_filter] at spend
  have costzero : (∑ i ∈ H, if fails i then (1:ℕ) else 0) = 0 := by omega
  have dead : (H.filter fails).card = 0 := by
    rw [card_filter]
    exact costzero
  have live (t) (ht : t ∈ H) (st : t.card = 2) :
      ∃ x ∈ Z.erase z, x ∉ p ∧ t ∈ S x := by
    have pos : 0 < (users (Z \ p) S t).card := Nat.pos_of_ne_zero (fun un =>
      not_lt_of_ge dead.le (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,st,un⟩⟩))
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨hx,tx⟩ := mem_filter.mp hx
    obtain ⟨xz,xp⟩ := mem_sdiff.mp hx
    refine ⟨x,mem_erase.mpr ⟨?_,xz⟩,xp,tx⟩
    intro q
    have hit : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,tx,q.symm ▸ through _ ht⟩
    rw [(h.cov _ (h.sub xz)).2.2] at hit
    exact notMem_erase _ _ hit
  have miss (t) (ht : t ∈ H) (st : t.card = 2) : Disjoint t p := by
    obtain ⟨x,xz,xp,tx⟩ := live t ht st
    let K := H.filter (fun t => t.card = 2)
    have tk : t ∈ K := mem_filter.mpr ⟨ht,st⟩
    have sz : (K.erase t).card = 1 := by unfold K; rw [card_erase_of_mem tk,bad.2.2]
    obtain ⟨u,uk⟩ := card_pos.mp (show 0 < (K.erase t).card by omega)
    obtain ⟨ut,uk⟩ := mem_erase.mp uk
    obtain ⟨uh,su⟩ := mem_filter.mp uk
    obtain ⟨y,yz,yp,uy⟩ := live u uh su
    have yx : y ≠ x := fun eq => ut (card_le_one.mp (f.single _ xz).le
      u (mem_filter.mpr ⟨eq ▸ uy,through _ uh⟩)
      t (mem_filter.mpr ⟨tx,through _ ht⟩))
    have xx := h.sub (mem_of_mem_erase xz)
    have yy := h.sub (mem_of_mem_erase yz)
    obtain ⟨xs,nx,mx,_,_⟩ := two_rest h xx tx (through _ ht) st
    obtain ⟨ys,ny,my,_,yw⟩ := two_rest h yy uy (through _ uh) su
    have pair := unique_six h zz ys ny my xs nx mx
    rw [pair] at yw
    have hit : y ∈ (S x).biUnion id := by
      rw [(h.cov _ xx).2.2]
      exact mem_erase.mpr ⟨yx,yy⟩
    obtain ⟨r,rx,yr⟩ := mem_biUnion.mp hit
    have rt : r = t := by
      by_contra diff
      exact (mem_sdiff.mp yw).2 (mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨diff,rx⟩,yr⟩)
    have inc : ({y,z} : F) ⊆ t := insert_subset_iff.mpr
      ⟨rt ▸ yr,singleton_subset_iff.mpr (through _ ht)⟩
    have same := eq_of_subset_of_card_le inc (st.le.trans (card_pair (mem_erase.mp yz).1).ge)
    rw [← same]
    exact disjoint_left.mpr fun i hi ip => by
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact yp ip
      · exact zp ip
  let Y := (X \ p).erase z
  have Ycard : Y.card = 28 := by
    unfold Y
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨h.sub zz,zp⟩),
      card_sdiff_of_subset (d.lines _ f.pr).sub,h.gc.1,f.ps]
  have upper := pencil_nodes (H := U) (fun t ht => (info t ht).1)
    (fun t ht => (info t ht).2) Y
  rw [Ycard] at upper
  unfold U at upper
  rw [sum_insert aa,sum_insert ca,sum_insert bh] at upper
  have count (t) (ht : t ∈ U) :
      (t.erase z ∩ Y).card + (t.erase z ∩ p).card = t.card - 1 := by
    have swap : t.erase z ∩ Y = t.erase z \ p := by
      ext i
      simp only [Y,mem_inter,mem_erase,mem_sdiff]
      exact ⟨fun m => ⟨m.1,m.2.2.2⟩,fun m =>
        ⟨m.1,m.1.1,(info t ht).1.sub m.1.2,m.2⟩⟩
    rw [swap,card_sdiff_add_card_inter,card_erase_of_mem (info _ ht).2]
  have zero (t : F) (dis : Disjoint t p) : (t.erase z ∩ p).card = 0 := by
    rw [disjoint_iff_inter_eq_empty.mp (dis.mono_left (erase_subset _ _)),card_empty]
  have small (t) (ht : t ∈ U) : (t.erase z ∩ p).card ≤ 1 :=
    (card_le_card (inter_subset_inter (erase_subset _ _ : t.erase z ⊆ t) (Subset.refl p))).trans
      ((info t ht).1.overlap (d.lines _ f.pr) (fun eq => zp (eq ▸ (info t ht).2)))
  have an := count a (mem_insert_self ..)
  have cn := count c (mem_insert_of_mem (mem_insert_self ..))
  have bu : b ∈ U := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))
  have bn := count b bu
  have bb := small b bu
  rw [zero _ (f.lone (mem_erase.mpr ⟨f.pa,ad⟩)),f.sa] at an
  rw [zero _ (f.lone (mem_erase.mpr ⟨f.pc,cd⟩)),f.sc] at cn
  have needed (t) (ht : t ∈ H) :
      (if t.card = 2 then 1 else 0) + 2 * (if t.card = 4 then 1 else 0) +
        3 * (if t.card = 5 then 1 else 0) + 4 * (if t.card = 6 then 1 else 0) ≤
          (t.erase z ∩ Y).card := by
    have hu : t ∈ U := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht))
    have eq := count t hu
    have le := small t hu
    by_cases st : t.card = 2
    · rw [zero _ (miss _ ht st),Nat.add_zero] at eq
      rw [eq,st]
      decide
    split_ifs <;> omega
  have last := sum_le_sum needed
  simp only [sum_add_distrib,← mul_sum,← card_filter] at last
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z a b c p t m n : F} {R T H W : D} {S : Point → D} {z w x : Point}

/-- A pencil whose line sizes already account for every point is exhaustive. -/
theorem full_pencil (h : Data X Z S) (lines : ∀ t ∈ H, IsLine X t)
    (through : ∀ t ∈ H, z ∈ t) (hit : z ∈ H.biUnion id)
    (cost : (∑ t ∈ H, (t.card - 1)) = 35) : H.biUnion id = X := by
  let Y := H.biUnion id
  have sub : Y ⊆ X := biUnion_subset.mpr fun t ht => (lines t ht).sub
  have count := pencil_nodes lines through (Y.erase z)
  have eq (t) (ht : t ∈ H) : (t.erase z ∩ Y.erase z).card = t.card - 1 := by
    have incl : t.erase z ⊆ Y.erase z := fun i hi =>
      mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_biUnion.mpr ⟨t,ht,mem_of_mem_erase hi⟩⟩
    rw [inter_eq_left.mpr incl,card_erase_of_mem (through t ht)]
  change z ∈ Y at hit
  rw [sum_congr rfl eq,cost,card_erase_of_mem hit] at count
  apply eq_of_subset_of_card_le sub
  rw [h.gc.1]
  omega

/-- Six dense rays plus two rows and one two-node ray. -/
structure Rays (X Z a b c : F) (S : Point → D) (z : Point) (H : D) (t : F) : Prop where
  card : H.card = 6
  lines : ∀ l ∈ H, IsLine X l
  through : ∀ l ∈ H, z ∈ l
  be : b ∈ H
  short : t.card = 2
  tl : IsLine X t
  zt : z ∈ t
  out : t ∉ H
  use : ∃ x ∈ Z.erase z, t ∈ S x
  cover : X = a ∪ (c ∪ (t ∪ H.biUnion id))

structure Dense (X Z : F) (R T : D) (S : Point → D) (a b c p : F) (z : Point)
    : Prop extends Free X Z R T S a c p z where
  eq : Z = R.biUnion id ∩ T.biUnion id
  apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id)
  be : b ∈ T
  zb : z ∈ b
  off : ∀ y ∈ Z.erase z, b ∉ S y

variable (g : Dense X Z R T S a b c p z)
include g

theorem Dense.swap : Dense X Z R T S c b a p z :=
  ⟨⟨g.h,g.d,g.e,g.sep,g.big,g.cd,g.ad,g.ne.symm,g.zz,g.zc,g.za,g.sc,g.sa,g.pr,
    g.ps,g.free,g.all6,g.single⟩,g.eq,g.apart,g.be,g.zb,g.off⟩

theorem Dense.five : b.card = 5 := (g.five_only g.eq g.apart g.be g.zb g.off).1

theorem Dense.rays : ∃ H t, Rays X Z a b c S z H t := by
  let L := ((Z.erase z).biUnion S).filter (fun t => z ∈ t ∧ t ≠ a ∧ t ≠ c ∧ t ≠ b)
  obtain ⟨_,six,seven,three,_⟩ := g.shapes g.eq g.apart g.be g.zb g.off
  obtain ⟨five,four,two⟩ := g.last g.eq g.apart g.be g.zb g.off
  change freq L 6 = 1 at six
  change freq L 7 = 0 at seven
  change freq L 3 = 0 at three
  change freq L 5 = 3 at five
  change freq L 4 = 1 at four
  change freq L 2 = 1 at two
  unfold freq at six seven three five four two
  have used (q) (hq : q ∈ L) : ∃ i ∈ Z.erase z, q ∈ S i :=
    mem_biUnion.mp (mem_filter.mp hq).1
  have line (q) (hq : q ∈ L) : IsLine X q := by
    obtain ⟨i,hi,qi⟩ := used q hq
    exact (g.h.cov i (g.h.sub (mem_of_mem_erase hi))).2.1 _ qi
  have possible (q) (hq : q ∈ L) :
      q.card = 2 ∨ q.card = 4 ∨ q.card = 5 ∨ q.card = 6 := by
    obtain ⟨i,hi,qi⟩ := used q hq
    have low := pencil_min g.h (g.h.sub (mem_of_mem_erase hi)) qi
    have top := g.h.cap q (line q hq)
    have no3 : q.card ≠ 3 := fun e => not_lt_of_ge three.le
      (card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,e⟩⟩)
    have no7 : q.card ≠ 7 := fun e => not_lt_of_ge seven.le
      (card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,e⟩⟩)
    omega
  have price (q) (hq : q ∈ L) :
      q.card - 1 = (if q.card = 2 then 1 else 0) + 3 * (if q.card = 4 then 1 else 0) +
        4 * (if q.card = 5 then 1 else 0) + 5 * (if q.card = 6 then 1 else 0) := by
    rcases possible q hq with u|u|u|u <;> simp [u]
  have units (q) (hq : q ∈ L) : (1:ℕ) = (if q.card = 2 then 1 else 0) +
      (if q.card = 4 then 1 else 0) + (if q.card = 5 then 1 else 0) +
      (if q.card = 6 then 1 else 0) := by
    rcases possible q hq with u|u|u|u <;> simp [u]
  have sc := sum_congr rfl price
  have nc := sum_congr rfl units
  simp only [sum_add_distrib,← mul_sum,← card_filter] at sc nc
  rw [sum_const,smul_eq_mul,mul_one] at nc
  have br := disjoint_left.mp g.sep.symm g.be
  have bh : b ∉ L := fun h => (mem_filter.mp h).2.2.2.2 rfl
  have ca : c ∉ insert b L := fun h => (mem_insert.mp h).elim
    (fun e => br (e ▸ g.cd)) (fun m => (mem_filter.mp m).2.2.2.1 rfl)
  have aa : a ∉ insert c (insert b L) := by
    intro h
    have i := (mem_insert.mp h).resolve_left g.ne
    exact (mem_insert.mp i).elim (fun e => br (e ▸ g.ad))
      (fun m => (mem_filter.mp m).2.2.1 rfl)
  let U := insert a (insert c (insert b L))
  have data (r) (hr : r ∈ U) : IsLine X r ∧ z ∈ r := by
    simp only [U,mem_insert] at hr
    rcases hr with rfl|rfl|rfl|hr
    · exact ⟨g.d.lines _ g.ad,g.za⟩
    · exact ⟨g.d.lines _ g.cd,g.zc⟩
    · exact ⟨g.e.lines _ g.be,g.zb⟩
    exact ⟨line _ hr,(mem_filter.mp hr).2.1⟩
  have cost : (∑ q ∈ U, (q.card - 1)) = 35 := by
    unfold U
    rw [sum_insert aa,sum_insert ca,sum_insert bh,g.sa,g.sc,g.five]
    omega
  have full := full_pencil g.h (fun r hr => (data r hr).1) (fun r hr => (data r hr).2)
    (mem_biUnion.mpr ⟨a,mem_insert_self ..,g.za⟩) cost
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (L.filter (fun q => q.card = 2)).card by omega)
  obtain ⟨tl,st⟩ := mem_filter.mp ht
  have tb : t ≠ b := (mem_filter.mp tl).2.2.2.2
  have ti : t ∈ insert b L := mem_insert_of_mem tl
  let H := (insert b L).erase t
  have map (r) (hr : r ∈ H) : r ∈ U :=
    mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hr))
  refine ⟨H,t,?_,fun r hr => (data _ (map r hr)).1,fun r hr => (data _ (map r hr)).2,
    mem_erase.mpr ⟨tb.symm,mem_insert_self ..⟩,st,line _ tl,(mem_filter.mp tl).2.1,
    notMem_erase _ _,used _ tl,?_⟩
  · unfold H
    rw [card_erase_of_mem ti,card_insert_of_notMem bh]
    omega
  unfold U at full
  rw [biUnion_insert,biUnion_insert] at full
  rw [← full]
  change a ∪ (c ∪ (insert b L).biUnion id) = _
  have cut : t ∪ H.biUnion id = (insert b L).biUnion id := by
    change id t ∪ H.biUnion id = _
    rw [← biUnion_insert]
    unfold H
    rw [insert_erase ti]
  rw [cut]

theorem Dense.no_p : z ∉ p := other_row g.h g.d g.e g.sep g.big g.zz g.ad g.cd g.ne
  g.za g.zc g.pr g.pa.symm g.pc.symm

theorem Dense.axes :
    ∃ m ∈ R, ∃ n ∈ R, m.card = 6 ∧ n.card = 6 ∧ Disjoint m n ∧ Disjoint m p ∧
    Disjoint n p ∧ Disjoint a m ∧ Disjoint c m ∧ Disjoint a n ∧ Disjoint c n := by
  let U := ((R.erase a).erase c).erase p
  have ce : c ∈ R.erase a := mem_erase.mpr ⟨g.ne.symm,g.cd⟩
  have pe : p ∈ (R.erase a).erase c := mem_erase.mpr ⟨g.pc.symm,
    mem_erase.mpr ⟨g.pa.symm,g.pr⟩⟩
  have sz : U.card = 2 := by
    unfold U
    rw [card_erase_of_mem pe,card_erase_of_mem ce,card_erase_of_mem g.ad,g.d.five]
  obtain ⟨m,n,mn,eq⟩ := card_eq_two.mp sz
  have data (r) (hr : r ∈ U) : r ∈ R ∧ r ≠ a ∧ Disjoint r p ∧ r.card = 6 ∧
      Disjoint a r ∧ Disjoint c r := by
    obtain ⟨rp,rr'⟩ := mem_erase.mp hr
    obtain ⟨rc,rr'⟩ := mem_erase.mp rr'
    obtain ⟨ra,rr⟩ := mem_erase.mp rr'
    have rz := other_row g.h g.d g.e g.sep g.big g.zz g.ad g.cd g.ne g.za g.zc rr ra rc
    have ru := mem_erase.mpr ⟨rp,rr⟩
    exact ⟨rr,ra,g.lone ru,g.all6 _ ru,far g.h g.d g.ad g.cd g.ne g.sa g.za g.zc rr ra rz,
      far g.h g.d g.cd g.ad g.ne.symm g.sc g.zc g.za rr rc rz⟩
  obtain ⟨mr,ma,mp,ms,am,cm⟩ := data m (by rw [eq];simp)
  obtain ⟨nr,na,np,ns,an,cn⟩ := data n (by rw [eq];simp)
  have sum : (∑ r ∈ R, r.card) ≤ 31 := by
    rw [← add_sum_erase R (fun r => r.card) g.pr,g.ps]
    have cut := sum_congr rfl g.all6
    rw [cut,sum_const,smul_eq_mul,card_erase_of_mem g.pr,g.d.five]
  exact ⟨m,mr,n,nr,ms,ns,Rate.erase_apart g.d sum g.ad g.cd g.ne
    (fun d => disjoint_left.mp d g.za g.zc) mr ma nr na mn,mp,np,am,cm,an,cn⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z a b c p t m n : F} {R T H W U : D} {S : Point → D} {z w x : Point}

theorem crosses_one (line : IsLine X p) (lines : ∀ l ∈ H, IsLine X l) (outside : p ∉ H) :
    (p ∩ H.biUnion id).card ≤ H.card := by
  have inc : p ∩ H.biUnion id ⊆ H.biUnion (fun q => p ∩ q) := by
    intro y hy
    obtain ⟨yp,yh⟩ := mem_inter.mp hy
    obtain ⟨q,hq,yq⟩ := mem_biUnion.mp yh
    exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨yp,yq⟩⟩
  have bound := card_biUnion_le_card_mul H (fun q => p ∩ q) 1
    (fun q hq => line.overlap (lines _ hq) (fun same => outside (same ▸ hq)))
  rw [mul_one] at bound
  exact (card_le_card inc).trans bound

/-- Isolating the second point on the short ray uses only the seven marks of p. -/
theorem short_pair (line : IsLine X p) (seven : p.card = 7)
    (ap : Disjoint a p) (cp : Disjoint c p) (za : z ∈ a)
    (r : Rays X Z a b c S z H t) :
    ∃ w ∈ p, w ∉ H.biUnion id ∧ t = {w,z} ∧ p.erase w ⊆ H.biUnion id := by
  have zp : z ∉ p := disjoint_left.mp ap za
  have notin : p ∉ H := fun ph => zp (r.through p ph)
  have cap := crosses_one line r.lines notin
  rw [r.card] at cap
  obtain ⟨w,wp,wo⟩ := not_subset.mp (show ¬ p ⊆ H.biUnion id by
    intro sub
    rw [inter_eq_left.mpr sub,seven] at cap
    contradiction)
  have reach (i) (ip : i ∈ p) : i ∈ t ∪ H.biUnion id := by
    have ix := line.sub ip
    rw [r.cover] at ix
    exact (mem_union.mp ((mem_union.mp ix).resolve_left (disjoint_left.mp ap.symm ip))).resolve_left
      (disjoint_left.mp cp.symm ip)
  have wt := (mem_union.mp (reach w wp)).resolve_right wo
  have wz : w ≠ z := fun u => zp (u ▸ wp)
  have sub : ({w,z} : F) ⊆ t :=
    insert_subset_iff.mpr ⟨wt,singleton_subset_iff.mpr r.zt⟩
  have pair := eq_of_subset_of_card_le sub (r.short.le.trans (card_pair wz).ge)
  refine ⟨w,wp,wo,pair.symm,?_⟩
  intro i hi
  obtain ⟨iw,ip⟩ := mem_erase.mp hi
  refine (mem_union.mp (reach i ip)).resolve_left ?_
  rw [← pair,mem_insert,mem_singleton]
  exact not_or.mpr ⟨iw,fun eq => zp (eq ▸ ip)⟩

theorem ray_cross (line : IsLine X m)
    (am : Disjoint a m) (cm : Disjoint c m) (mp : Disjoint m p)
    (za : z ∈ a) (wp : w ∈ p) (r : Rays X Z a b c S z H t)
    (pair : t = {w,z}) : m ⊆ H.biUnion id := by
  intro i im
  have ix := line.sub im
  rw [r.cover,pair] at ix
  have out := (mem_union.mp ((mem_union.mp ix).resolve_left (disjoint_left.mp am.symm im))).resolve_left
    (disjoint_left.mp cm.symm im)
  refine (mem_union.mp out).resolve_left ?_
  rw [mem_insert,mem_singleton]
  exact not_or.mpr ⟨fun iw => disjoint_left.mp mp (iw ▸ im) wp,
    fun iz => disjoint_left.mp am za (iz ▸ im)⟩

/-- Normalise two sextics first on m, then use all six points on n.
The last five common zeros on p force the omitted points to coincide. -/
theorem ray_omission (h : Data X Z S) (d : Carrier X R)
    (ad : a ∈ R) (sa : a.card = 6) (ax : a ∈ S x) (xp : x ∈ p)
    (pr : p ∈ R) (mr : m ∈ R) (nr : n ∈ R)
    (ms : m.card = 6) (ns : n.card = 6) (ps : p.card = 7)
    (mn : Disjoint m n) (am : Disjoint a m) (an : Disjoint a n) (ap : Disjoint a p)
    (mp : Disjoint m p) (np : Disjoint n p) (wp : w ∈ p)
    (lines : ∀ q ∈ H, IsLine X q) (hc : H.card = 6)
    (mc : m ⊆ H.biUnion id) (nc : n ⊆ H.biUnion id)
    (pc : p.erase w ⊆ H.biUnion id) (wo : w ∉ H.biUnion id) : x = w := by
  by_contra ne
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨dp,vp,nd,px,_⟩ := stripped h d hu ad sa ax xp pr mr nr ms am an ap mp np
  have dq : (lp u H).totalDegree ≤ 6 := by
    rw [show (lp u H).totalDegree = _ from partner_product
      (fun q hq => (hu q (lines _ hq)).1),hc]
  have vq (i) (hi : i ∈ m ∪ n) : valAt i (lp u H) = 0 := by
    have ix := (union_subset (d.lines _ mr).sub (d.lines _ nr).sub) hi
    exact (hu.zero lines ix).mpr (union_subset mc nc hi)
  have pw (i) (ip : i ∈ p) (iw : i ≠ w) : valAt i (lp u H) = 0 :=
    (hu.zero lines ((d.lines _ pr).sub ip)).mpr (pc (mem_erase.mpr ⟨iw,ip⟩))
  exact wo ((hu.zero lines ((d.lines _ pr).sub wp)).mp
    (two_omissions hu (d.lines _ mr) (d.lines _ nr) (d.lines _ pr) ms ns mn mp np
      dp dq vp vq nd ps xp wp ne px pw))

/-- The three points missed by a sextuple containing the two-node user's
other factors include its own user, the repeated point and the p mark. -/
theorem six_complement (h : Data X Z S) (xx : x ∈ X) (tx : t ∈ S x)
    (wz : w ≠ z) (pair : t = {w,z}) :
    let W := (S x).erase t
    W.card = 6 ∧ (∀ l ∈ W, IsLine X l) ∧ W ⊆ S w ∧
    X \ W.biUnion id = {x,w,z} := by
  intro W
  have wt : w ∈ t := by rw [pair];simp
  have zt : z ∈ t := by rw [pair];simp
  have size : t.card = 2 := by rw [pair,card_pair wz]
  obtain ⟨_,nc,uc,zc,xc⟩ := two_rest h xx tx zt size
  obtain ⟨sw,_,_,wc,_⟩ := two_rest h xx tx wt size
  have ls (q) (hq : q ∈ W) := (h.cov x xx).2.1 q (mem_of_mem_erase hq)
  have sub : W.biUnion id ⊆ X := biUnion_subset.mpr fun q hq => (ls _ hq).sub
  have xt : x ∉ t := by
    intro xt
    have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,tx,xt⟩
    rw [(h.cov _ xx).2.2] at bad
    exact notMem_erase _ _ bad
  have xw : x ≠ w := fun e => xt (e.symm ▸ wt)
  have xz : x ≠ z := fun e => xt (e.symm ▸ zt)
  refine ⟨nc,ls,sw,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset_iff.mpr ⟨xc,insert_subset_iff.mpr ⟨wc,singleton_subset_iff.mpr zc⟩⟩
  rw [card_sdiff_of_subset sub,h.gc.1,show (W.biUnion id).card = 33 from uc,
    show ({x,w,z}:F).card = 3 from card_eq_three.mpr ⟨x,w,z,xw,xz,wz,rfl⟩]

/-- If w uses a, the owner x of the short ray belongs to a. -/
theorem short_owner (h : Data X Z S) (ww : w ∈ X) (aw : a ∈ S w) (za : z ∈ a)
    (wc : W.card = 6) (sw : W ⊆ S w) (xc : x ∈ X \ W.biUnion id)
    (zc : z ∈ X \ W.biUnion id) (xw : x ≠ w) : x ∈ a := by
  have ao : a ∉ W := fun ai => (mem_sdiff.mp zc).2 (mem_biUnion.mpr ⟨a,ai,za⟩)
  have eq := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨aw,sw⟩)
    (by rw [card_insert_of_notMem ao,wc,(h.cov _ ww).1])
  have cov := (h.cov _ ww).2.2
  rw [← eq,biUnion_insert] at cov
  have yes : x ∈ id a ∪ W.biUnion id := cov.symm ▸ mem_erase.mpr ⟨xw,(mem_sdiff.mp xc).1⟩
  exact (mem_union.mp yes).resolve_right (mem_sdiff.mp xc).2

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z a b c p t m n : F} {R T H W U : D} {S : Point → D} {z w x : Point}

/-- Overlap budget for two different line collections. -/
theorem shared_bound (h : Data X Z S)
    (ul : ∀ l ∈ U, IsLine X l) (wl : ∀ l ∈ W, IsLine X l) :
    (U.biUnion id ∩ W.biUnion id).card ≤
      (U ∩ W).card * 7 + (U \ W).card * (W \ U).card := by
  have small : ((U ∩ W).biUnion id).card ≤ (U ∩ W).card * 7 :=
    card_biUnion_le_card_mul _ id _ (fun q hq => h.cap _ (ul _ (mem_inter.mp hq).1))
  have inc : U.biUnion id ∩ W.biUnion id ⊆ (U ∩ W).biUnion id ∪
      (U \ W).biUnion (fun r => r ∩ (W \ U).biUnion id) := by
    intro y hy
    obtain ⟨q,qu,yq⟩ := mem_biUnion.mp (mem_inter.mp hy).1
    obtain ⟨r,rw,yr⟩ := mem_biUnion.mp (mem_inter.mp hy).2
    by_cases qw : q ∈ W
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_inter.mpr ⟨qu,qw⟩,yq⟩)
    by_cases ru : r ∈ U
    · exact mem_union_left _ (mem_biUnion.mpr ⟨r,mem_inter.mpr ⟨ru,rw⟩,yr⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨qu,qw⟩,
      mem_inter.mpr ⟨yq,mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨rw,ru⟩,yr⟩⟩⟩)
  refine (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add small ?_))
  apply card_biUnion_le_card_mul
  intro l hl
  exact crosses_one (ul l (mem_sdiff.mp hl).1) (fun t ht => wl _ (mem_sdiff.mp ht).1)
    (fun hit => (mem_sdiff.mp hit).2 (mem_sdiff.mp hl).1)

theorem erase_short (h : Data X Z S) (e : Carrier X T) (be : b ∈ T) (bs : b.card = 5) :
    Disjoint b ((T.erase b).biUnion id) ∧ ((T.erase b).biUnion id).card = 25 := by
  have priv := e.priv h be
  rw [card_sdiff,bs] at priv
  have apart := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
    (show (b ∩ (T.erase b).biUnion id).card = 0 by rw [inter_comm];omega))
  have n := e.thirty
  have all : b ∪ (T.erase b).biUnion id = T.biUnion id := by
    change id b ∪ (T.erase b).biUnion id = _
    rw [← biUnion_insert,insert_erase be]
  rw [← all,card_union_of_disjoint apart,bs] at n
  exact ⟨apart,by omega⟩

/-- The sextuple meets 23 of the other four columns' 25 marks. It cannot contain a
column. In fact all but one of its 24 possible intersections are then required. -/
theorem columns_disjoint (h : Data X Z S) (e : Carrier X T) (be : b ∈ T)
    (bs : b.card = 5) (zb : z ∈ b) (xb : x ∉ b) (wb : w ∉ b)
    (wc : W.card = 6) (wl : ∀ l ∈ W, IsLine X l)
    (tail : X \ W.biUnion id = {x,w,z}) :
    Disjoint T W ∧ 23 ≤ ((T.erase b).biUnion id ∩ W.biUnion id).card := by
  let U := T.erase b
  obtain ⟨away,uc⟩ := erase_short h e be bs
  change Disjoint b (U.biUnion id) at away
  change (U.biUnion id).card = 25 at uc
  have zx : z ∈ X \ W.biUnion id := by rw [tail]; simp
  have bw : b ∉ W := fun bad => (mem_sdiff.mp zx).2 (mem_biUnion.mpr ⟨b,bad,zb⟩)
  have shortage : b.erase z ⊆ b ∩ (W \ U).biUnion id := by
    intro y hy
    obtain ⟨yz,yb⟩ := mem_erase.mp hy
    have hit : y ∈ W.biUnion id := by
      by_contra out
      have t := mem_sdiff.mpr ⟨(e.lines _ be).sub yb,out⟩
      rw [tail,mem_insert,mem_insert,mem_singleton] at t
      rcases t with t|t|t
      · exact xb (t ▸ yb)
      · exact wb (t ▸ yb)
      exact yz t
    obtain ⟨q,qw,yq⟩ := mem_biUnion.mp hit
    exact mem_inter.mpr ⟨yb,mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨qw,
      fun qu => disjoint_left.mp away yb (mem_biUnion.mpr ⟨q,qu,yq⟩)⟩,yq⟩⟩
  have need := (card_le_card shortage).trans (crosses_one (e.lines _ be)
    (fun q hq => wl _ (mem_sdiff.mp hq).1) (fun u => bw (mem_sdiff.mp u).1))
  rw [card_erase_of_mem zb,bs,card_sdiff,wc] at need
  have ul (q) (hq : q ∈ U) := e.lines _ (mem_of_mem_erase hq)
  have ux : U.biUnion id ⊆ X := biUnion_subset.mpr fun q hq => (ul _ hq).sub
  have rem : U.biUnion id \ W.biUnion id ⊆ ({x,w} : F) := by
    intro y hy
    obtain ⟨yu,yo⟩ := mem_sdiff.mp hy
    have t := mem_sdiff.mpr ⟨ux yu,yo⟩
    rw [tail,mem_insert,mem_insert,mem_singleton] at t
    rw [mem_insert,mem_singleton]
    exact t.elim Or.inl fun d => Or.inr (d.resolve_right (fun yz =>
      disjoint_left.mp away (yz.symm ▸ zb) yu))
  have width := (card_le_card rem).trans (card_insert_le ..)
  rw [card_singleton] at width
  have total := card_sdiff_add_card_inter (U.biUnion id) (W.biUnion id)
  have lower : 23 ≤ (U.biUnion id ∩ W.biUnion id).card := by omega
  have upper := lower.trans (shared_bound h ul wl)
  have sz : U.card = 4 := by unfold U;rw [card_erase_of_mem be,e.five]
  rw [card_sdiff,card_sdiff,sz,wc,inter_comm W U] at upper
  have none : (U ∩ W).card = 0 := by
    have two : (U ∩ W).card ≤ 2 := by omega
    by_contra no
    have alt : (U ∩ W).card = 1 ∨ (U ∩ W).card = 2 := by omega
    rcases alt with e'|e' <;> rw [e'] at upper <;> norm_num at upper
  refine ⟨disjoint_left.mpr ?_,lower⟩
  intro l lt lw
  have lu : l ∈ U := mem_erase.mpr ⟨fun same => bw (same ▸ lw),lt⟩
  exact not_lt_of_ge none.le (card_pos.mpr ⟨l,mem_inter.mpr ⟨lu,lw⟩⟩)

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset MvPolynomial
open scoped Classical
variable {X Z a b c p t m n : F} {R T H W : D} {S : Point → D} {z w x : Point}

/-- Three equal six-mark sets with one concurrent and one transverse cover. -/
structure Twin (X Z : F) (R T : D) (S : Point → D) (a b c p : F) (z : Point)
    (m n t : F) (H W : D) (w x : Point) : Prop extends Dense X Z R T S a b c p z where
  mr : m ∈ R
  nr : n ∈ R
  ms : m.card = 6
  ns : n.card = 6
  mn : Disjoint m n
  mp : Disjoint m p
  np : Disjoint n p
  am : Disjoint a m
  an : Disjoint a n
  cm : Disjoint c m
  cn : Disjoint c n
  rays : Rays X Z a b c S z H t
  pair : t = {w,z}
  wp : w ∈ p
  wz : w ∈ Z
  wo : w ∉ H.biUnion id
  mc : m ⊆ H.biUnion id
  nc : n ⊆ H.biUnion id
  pc : p.erase w ⊆ H.biUnion id
  xz : x ∈ Z.erase z
  xa : x ∈ a
  wc : W.card = 6
  lines : ∀ l ∈ W, IsLine X l
  miss : X \ W.biUnion id = {x,w,z}
  sepW : Disjoint T W
  high : 23 ≤ ((T.erase b).biUnion id ∩ W.biUnion id).card

def HasTwin (X Z : F) (R T : D) (S : Point → D) (a b c p : F) (z : Point) :=
  ∃ m n t H W w x, Twin X Z R T S a b c p z m n t H W w x

theorem Dense.twin (g : Dense X Z R T S a b c p z) (used : 0 < (users Z S a).card) :
    HasTwin X Z R T S a b c p z := by
  obtain ⟨H,t,r⟩ := g.rays
  obtain ⟨m,mr,n,nr,ms,ns,mn,mp,np,am,cm,an,cn⟩ := g.axes
  have ap := g.lone (mem_erase.mpr ⟨g.pa,g.ad⟩)
  have cp := g.lone (mem_erase.mpr ⟨g.pc,g.cd⟩)
  obtain ⟨w,wp,wo,pair,pc⟩ := short_pair (g.d.lines _ g.pr) g.ps ap cp g.za r
  have mc := ray_cross (g.d.lines _ mr) am cm mp g.za wp r pair
  have nc := ray_cross (g.d.lines _ nr) an cn np g.za wp r pair
  obtain ⟨y,yu⟩ := card_pos.mp used
  obtain ⟨yz,ay⟩ := mem_filter.mp yu
  have yp := six_seven_hit g.h g.d (g.d.core g.h yz) g.ad g.sa ay g.pr g.ps ap
  have same := ray_omission g.h g.d g.ad g.sa ay yp g.pr mr nr ms ns g.ps mn am an ap mp np wp
    r.lines r.card mc nc pc wo
  subst y
  obtain ⟨x,xz,tx⟩ := r.use
  have xx := g.h.sub (mem_of_mem_erase xz)
  have wz : w ≠ z := fun e => g.no_p (e ▸ wp)
  have xw : x ≠ w := by
    intro eq
    have xt : x ∈ t := by rw [pair,eq];simp
    have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,tx,xt⟩
    rw [(g.h.cov x xx).2.2] at bad
    exact notMem_erase _ _ bad
  let W := (S x).erase t
  obtain ⟨wc,lines,sw,miss⟩ := six_complement g.h xx tx wz pair
  change X \ W.biUnion id = {x,w,z} at miss
  have xa := short_owner g.h (g.h.sub yz) ay g.za wc sw
    (show x ∈ X \ W.biUnion id by rw [miss]; simp) (by rw [miss]; simp) xw
  have wb : w ∉ b := fun hit => wo (mem_biUnion.mpr ⟨b,r.be,hit⟩)
  have xb : x ∉ b := by
    intro hit
    have ne : a ≠ b := fun same => disjoint_left.mp g.sep (same ▸ g.ad) g.be
    exact (mem_erase.mp xz).1 (card_le_one.mp
      ((g.d.lines _ g.ad).overlap (g.e.lines _ g.be) ne) x (mem_inter.mpr ⟨xa,hit⟩)
      z (mem_inter.mpr ⟨g.za,g.zb⟩))
  obtain ⟨dis,high⟩ := columns_disjoint g.h g.e g.be g.five g.zb xb wb wc lines miss
  exact ⟨m,n,t,H,W,w,x,g,mr,nr,ms,ns,mn,mp,np,am,an,cm,cn,r,pair,wp,yz,wo,
    mc,nc,pc,xz,xa,wc,lines,miss,dis,high⟩

theorem pair_to_twin (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1)
    (sa : a.card = 6) (sc : c.card = 6) :
    ∃ p, HasTwin X Z R T S a b c p z ∨ HasTwin X Z R T S c b a p z := by
  obtain ⟨p,pr,ps,free,all6⟩ := unique_seven h d e sep big zz eq apart ad cd ne za zc be zb off single sa sc
  have g : Dense X Z R T S a b c p z :=
    ⟨⟨h,d,e,sep,big,ad,cd,ne,zz,za,zc,sa,sc,pr,ps,free,all6,single⟩,eq,apart,be,zb,off⟩
  have some := g.exactly_one eq apart be zb off
  refine ⟨p,?_⟩
  by_cases ua : 0 < (users Z S a).card
  · exact .inl (g.twin ua)
  exact .inr (g.swap.twin (by omega))

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


namespace W29RepeatPilot

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
abbrev Slot := ℕ × ℕ × ℕ

set_option maxHeartbeats 5000000 in
def Sat (t : ℕ → ℝ) : List Slot → Prop
  | [] => True
  | (k,i,j) :: s => ((1 + t k) * t i + (1 - t k) * t j - 2 * t k = 0) ∧ Sat t s

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def Separates (t : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < 6 → j < 6 → i ≠ j → t i ≠ t j

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def Reject (s : List Slot) : Prop :=
  ∀ t : ℕ → ℝ, Separates t → Sat t s → False

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def All : List (List Slot) → Prop
  | [] => True
  | x :: xs => Reject x ∧ All xs

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem sound {A : List (List Slot)} (h : All A) :
    ∀ s ∈ A, Reject s := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    rw [All] at h
    intro s hs
    rcases List.mem_cons.mp hs with e|e
    · exact e.symm ▸ h.1
    exact ih h.2 _ e

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem reject0 : Reject [(0,5,3),(1,4,2),(2,0,1),(3,1,4),(4,2,5),(5,3,0),(0,3,1),(3,0,5),(4,5,0)] := by
  intro t sep ok
  simp only [Sat] at ok
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_,h8,_⟩ := ok
  have bad : (312 : ℝ) * (t 0 - t 1) = 0 := by
    linear_combination
      (57 + (-30) * t 0 + 9 * t 0 * t 1 + (-16) * t 0 * t 2 + (-13) * t 0 * t 4 + (-53) * t 1 + (-9) * t 1 * t 1 + 48 * t 2 + 7 * t 4) * h0 +
      (85 + (-3) * t 0 + 25 * t 0 * t 0 + 3 * t 0 * t 1 + (-3) * t 0 * t 2 + (-19) * t 0 * t 3 + (-10) * t 0 * t 5 + 3 * t 1 * t 2 + (-6) * t 1 * t 5 + 6 * t 2 + (-21) * t 3 + (-28) * t 5) * h1 +
      (39 + (-122) * t 0 + (-3) * t 0 * t 1 + 12 * t 0 * t 3 + (-9) * t 0 * t 4 + 16 * t 0 * t 5 + (-22) * t 1 + (-3) * t 1 * t 2 + (-10) * t 1 * t 3 + 6 * t 1 * t 5 + 3 * t 2 + 54 * t 3 + t 4 + 10 * t 5) * h2 +
      ((-27) + (-122) * t 0 + 9 * t 0 * t 0 + (-9) * t 0 * t 1 + 3 * t 0 * t 2 + 19 * t 1 + (-10) * t 1 * t 2 + 3 * t 2 + 10 * t 5) * h3 +
      ((-7) + (-19) * t 0 + 9 * t 0 * t 0 + (-6) * t 0 * t 1 + 3 * t 0 * t 3 + 2 * t 1 + (-3) * t 1 * t 1 + (-10) * t 1 * t 3 + 3 * t 3) * h4 +
      (43 + (-5) * t 0 + 9 * t 0 * t 1 + (-22) * t 0 * t 4 + 19 * t 1 + 16 * t 4) * h5 +
      ((-154) + (-49) * t 0 + (-28) * t 0 * t 2 + 21 * t 0 * t 4 + 3 * t 1 + (-9) * t 1 * t 5 + 84 * t 2 + (-29) * t 4 + (-23) * t 5) * h6 +
      (36 + (-31) * t 0 + 4 * t 0 * t 1 + 25 * t 0 * t 3 + 36 * t 1 + 3 * t 1 * t 1 + (-10) * t 1 * t 3 + (-3) * t 3) * h8
  exact sep 0 1 (by decide) (by decide) (by decide)
    (sub_eq_zero.mp ((mul_eq_zero.mp bad).resolve_left (by norm_num)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem reject1 : Reject [(0,2,1),(1,5,4),(2,0,3),(3,4,2),(4,1,5),(5,3,0),(3,0,5),(4,5,0),(5,4,1)] := by
  intro t sep ok
  simp only [Sat] at ok
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,_,_⟩ := ok
  have bad : (56 : ℝ) * (t 1 - t 4) = 0 := by
    linear_combination
      (10 + t 0 + (-2) * t 0 * t 2 + (-1) * t 0 * t 3 + (-4) * t 0 * t 4 + 3 * t 1 + 3 * t 1 * t 3 + 6 * t 2 + (-20) * t 4 + 16 * t 5) * h0 +
      ((-16) + 12 * t 0 + (-2) * t 0 * t 0 + 3 * t 0 * t 1 + (-6) * t 0 * t 2 + t 0 * t 3 + 3 * t 1 + (-6) * t 2 + (-1) * t 3) * h1 +
      (6 + (-2) * t 0 * t 1 + 2 * t 0 * t 2 + (-2) * t 0 * t 4 + 8 * t 1 + 2 * t 2 + (-2) * t 4) * h2 +
      (2 + 3 * t 0 + (-1) * t 0 * t 0 + (-1) * t 0 * t 1 + (-2) * t 0 * t 2 + t 1 + (-2) * t 2) * h3 +
      (14 + 12 * t 0 + (-2) * t 0 * t 0 + 3 * t 0 * t 1 + (-6) * t 0 * t 2 + 2 * t 0 * t 3 + (-1) * t 0 * t 5 + 3 * t 1 + (-6) * t 2 + (-2) * t 3 + (-1) * t 5) * h4 +
      (4 + (-5) * t 0 + (-2) * t 0 * t 1 + 3 * t 0 * t 4 + 8 * t 1 + 3 * t 1 * t 1 + (-6) * t 1 * t 2 + (-2) * t 2 + (-1) * t 4 + (-2) * t 5) * h5 +
      (3 + (-4) * t 0 + (-1) * t 0 * t 1 + t 0 * t 4 + 7 * t 1 + 3 * t 1 * t 1 + (-6) * t 1 * t 2 + (-2) * t 2 + t 4 + (-2) * t 5) * h6 +
      (7 + 11 * t 0 + 4 * t 0 * t 1 + (-6) * t 0 * t 2 + (-1) * t 0 * t 5 + 4 * t 1 + (-6) * t 2 + (-1) * t 5) * h7
  exact sep 1 4 (by decide) (by decide) (by decide)
    (sub_eq_zero.mp ((mul_eq_zero.mp bad).resolve_left (by norm_num)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def tables : List (List Slot) := [
  [(0,5,3),(1,4,2),(2,0,1),(3,1,4),(4,2,5),(5,3,0),(0,3,1),(3,0,5),(4,5,0)],
  [(0,2,1),(1,5,4),(2,0,3),(3,4,2),(4,1,5),(5,3,0),(3,0,5),(4,5,0),(5,4,1)]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem blocked : All tables :=
  ⟨reject0,reject1,True.intro⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem impossible : ∀ s ∈ tables, Reject s := sound blocked

end W29RepeatPilot


/- === inlined module: W30RepeatResult === -/

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c p : F} {R T : D} {S : Point → D} {z : Point}

theorem private_budget (d : Carrier X R)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) :
    a.card + c.card + (∑ q ∈ (R.erase a).erase c, (privateRow R q).card) ≤ 31 := by
  let U := (R.erase a).erase c
  have sub (q) (hq : q ∈ U) : q ∈ R := mem_of_mem_erase (mem_of_mem_erase hq)
  have dis : Set.PairwiseDisjoint (↑U : Set F) (privateRow R) := by
    intro q hq r _hr qr
    exact disjoint_left.mpr fun _ x y =>
      (mem_sdiff.mp y).2 (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨qr,sub q hq⟩,(mem_sdiff.mp x).1⟩)
  have outer : Disjoint (a ∪ c) (U.biUnion (privateRow R)) := by
    apply disjoint_left.mpr
    intro x xa xu
    obtain ⟨q,qu,po⟩ := mem_biUnion.mp xu
    obtain ⟨qc,qr⟩ := mem_erase.mp qu
    have qa := (mem_erase.mp qr).1
    apply (mem_sdiff.mp po).2
    rcases mem_union.mp xa with yes|yes
    · exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨qa.symm,ad⟩,yes⟩
    exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨qc.symm,cd⟩,yes⟩
  have inside : (a ∪ c) ∪ U.biUnion (privateRow R) ⊆ R.biUnion id :=
    union_subset (union_subset (fun _ x => mem_biUnion.mpr ⟨a,ad,x⟩)
      (fun _ x => mem_biUnion.mpr ⟨c,cd,x⟩)) (biUnion_subset.mpr fun q hq => private_sub (sub q hq))
  have cnt := card_le_card inside
  rw [card_union_of_disjoint outer,card_biUnion dis,d.thirty] at cnt
  have overlap := (d.lines _ ad).overlap (d.lines _ cd) ne
  have both := card_union_add_card_inter a c
  change a.card + c.card + (∑ q ∈ U, (privateRow R q).card) ≤ 31
  omega

/-- The seven-seven case requires a carrier peak on a repeated row.
For six-seven each of the three remaining rows has precisely six private points. -/
theorem pair_alternatives (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24) (zz : z ∈ Z)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1) :
    (a.card = 7 ∧ c.card = 7 ∧ ∃ p, Pin X R S a p ∨ Pin X R S c p) ∨
    (a.card = 6 ∧ c.card = 6) ∨
    (a.card + c.card = 13 ∧
      ∀ p ∈ (R.erase a).erase c, (privateRow R p).card = 6) := by
  let U := (R.erase a).erase c
  by_cases small : ∃ p ∈ U, (privateRow R p).card = 5
  · obtain ⟨q,qu,five⟩ := small
    obtain ⟨qc,qr⟩ := mem_erase.mp qu
    obtain ⟨qa,qd⟩ := mem_erase.mp qr
    have zq := other_row h d e sep big zz ad cd ne za zc qd qa qc
    obtain ⟨sa,sc,pin⟩ := both_seven h d e sep big ad cd ne zz za zc qd zq five single
    exact .inl ⟨sa,sc,q,pin⟩
  have low (q) (hq : q ∈ U) : 6 ≤ (privateRow R q).card := by
    have n : (privateRow R q).card ≠ 5 := fun eq => small ⟨q,hq,eq⟩
    have lb : 5 ≤ (privateRow R q).card := d.priv h (mem_of_mem_erase (mem_of_mem_erase hq))
    omega
  have sz : U.card = 3 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,cd⟩),card_erase_of_mem ad,d.five]
  have lo := sum_le_sum low
  rw [sum_const,smul_eq_mul,sz] at lo
  have hi := private_budget d ad cd ne
  change a.card + c.card + (∑ q ∈ U, (privateRow R q).card) ≤ 31 at hi
  have sa := repeat_min h d ad cd ne za zc
  have sc := repeat_min h d cd ad ne.symm zc za
  right
  by_cases eq : a.card + c.card = 13
  · right
    refine ⟨eq,?_⟩
    intro q hq
    symm
    apply (sum_eq_sum_iff_of_le low).mp ?_ q hq
    rw [sum_const,smul_eq_mul,sz]
    omega
  exact .inl ⟨by omega,by omega⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c p q r : F} {R T : D} {S : Point → D} {z : Point}

theorem six_bill (h : Data X Z S) (d : Carrier X R) (qr : q ∈ R) (qs : q.card = 6) :
    34110 ≤ toll X Z S q ∧ (paid Z S q = ∅ → 39600 ≤ toll X Z S q) := by
  have b := d.toll_base h qr
  rw [← d.toll_exact h qr] at b
  have u := Nat.le_of_add_le_add_right b
  rw [if_neg (by omega : q.card ≠ 5),if_pos qs] at u
  constructor
  · split_ifs at u <;> omega
  intro none
  have v := d.toll_exact h qr
  simp [none,weight,hit,qs] at v
  omega

theorem seven_bill (h : Data X Z S) (d : Carrier X R) (qr : q ∈ R) (qs : q.card = 7)
    (low : ¬ Peak X S q) : 38499 ≤ toll X Z S q := by
  have b := d.toll_base h qr
  rw [← d.toll_exact h qr] at b
  have u := Nat.le_of_add_le_add_right b
  split_ifs at u <;> omega

/-- Every paid six outside the repeated pair must have a user on
the seven. If another seven exists, the same user must be on both. -/
theorem six_empty (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24) (zz : z ∈ Z)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (sa : a.card = 7) (pr : p ∈ R) (zp : z ∉ p) (ps : p.card = 7)
    (qr : q ∈ R) (qs : q.card = 6) (priv : (privateRow R q).card = 6) :
    paid Z S q = ∅ := by
  have eq : privateRow R q = q := eq_of_subset_of_card_le sdiff_subset (by omega)
  have far (l : F) (lr : l ∈ R) (ls : l.card = 7) : Disjoint q l := by
    apply disjoint_left.mpr
    intro i iq il
    have po : i ∈ privateRow R q := eq.symm ▸ iq
    exact (mem_sdiff.mp po).2 (mem_biUnion.mpr
      ⟨l,mem_erase.mpr ⟨fun same => by rw [same,qs] at ls; contradiction,lr⟩,il⟩)
  by_contra no
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr no
  obtain ⟨iz,qi⟩ := mem_filter.mp (paid_sub hi)
  have hit {m : F} := six_seven_hit (m:=m) h d (d.core h iz) qr qs qi
  have ia := hit ad sa (far a ad sa)
  have ip := hit pr ps (far p pr ps)
  have izz : i ≠ z := fun same => zp (same ▸ ip)
  have ap : a ≠ p := fun same => zp (same ▸ za)
  have more : 1 < (R.filter fun l => i ∈ l).card := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ad,ia⟩,p,mem_filter.mpr ⟨pr,ip⟩,ap⟩
  rw [(exact_rows h d e sep big ad cd ne zz za zc).2 i iz,if_neg izz] at more
  omega

theorem mixed_bill (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24) (zz : z ∈ Z)
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (sa : a.card = 7) (sc : c.card = 6)
    (priv : ∀ q ∈ (R.erase a).erase c, (privateRow R q).card = 6)
    (low : ∀ q ∈ R, ¬ Peak X S q) :
    180429 ≤ ∑ q ∈ R, toll X Z S q := by
  let U := (R.erase a).erase c
  have ce : c ∈ R.erase a := mem_erase.mpr ⟨ne.symm,cd⟩
  have card : U.card = 3 := by unfold U;rw [card_erase_of_mem ce,card_erase_of_mem ad,d.five]
  have sub (q) (hq : q ∈ U) : q ∈ R := mem_of_mem_erase (mem_of_mem_erase hq)
  have above (q) (hq : q ∈ U) : 6 ≤ q.card :=
    (priv q hq).ge.trans (card_le_card sdiff_subset)
  have bound : 107820 ≤ ∑ q ∈ U, toll X Z S q := by
    by_cases more : ∃ p ∈ U, p.card = 7
    · obtain ⟨m,mu,ms⟩ := more
      have zm := other_row h d e sep big zz ad cd ne za zc (sub _ mu)
        (mem_erase.mp (mem_of_mem_erase mu)).1 (mem_erase.mp mu).1
      have point (q) (hq : q ∈ U) : 38499 ≤ toll X Z S q := by
        have qr := sub _ hq
        by_cases qs : q.card = 7
        · exact seven_bill h d qr qs (low _ qr)
        have q6 : q.card = 6 := by
          have := above q hq
          have := h.cap _ (d.lines _ qr)
          omega
        have none := six_empty h d e sep big zz ad cd ne za zc sa (sub _ mu) zm ms qr q6 (priv _ hq)
        exact le_trans (by decide : 38499 ≤ 39600) ((six_bill h d qr q6).2 none)
      have v := sum_le_sum point
      rw [sum_const,smul_eq_mul,card] at v
      omega
    have size (q) (hq : q ∈ U) : q.card = 6 := by
      have n : q.card ≠ 7 := fun eq => more ⟨q,hq,eq⟩
      have := above q hq
      have := h.cap _ (d.lines _ (sub _ hq))
      omega
    have small : (∑ q ∈ R, q.card) ≤ 31 := by
      rw [← add_sum_erase _ _ ad,← add_sum_erase _ _ ce,sa,sc]
      change 7 + (6 + ∑ q ∈ U, q.card) ≤ 31
      rw [sum_congr rfl size,sum_const,smul_eq_mul,card]
    let paidOther := fun q : F => q.card = 6 ∧ (users (Z.erase z) S q).Nonempty
    let atZ := fun q : F => q ∈ S z
    have one : (U.filter paidOther).card ≤ 1 :=
      private_driver_limit h d e sep big ad cd ne zz za zc sa small
    have unique : (U.filter atZ).card ≤ 1 := by
      by_contra! two
      obtain ⟨m,hm,n,hn,mn⟩ := one_lt_card.mp two
      obtain ⟨mu,ms⟩ := mem_filter.mp hm
      obtain ⟨nu,ns⟩ := mem_filter.mp hn
      have bad : n ∈ S z ∩ R := mem_inter.mpr ⟨ns,sub _ nu⟩
      rw [six_alone h d (d.core h zz) (sub _ mu) (size _ mu) ms,mem_singleton] at bad
      exact mn bad.symm
    have point (q) (hq : q ∈ U) : 39600 ≤ toll X Z S q +
        5490 * (if paidOther q then 1 else 0) + 5490 * (if atZ q then 1 else 0) := by
      obtain ⟨base,full⟩ := six_bill h d (sub _ hq) (size _ hq)
      by_cases billing : paid Z S q = ∅
      · have := full billing
        omega
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr billing
      obtain ⟨xz,qx⟩ := mem_filter.mp (paid_sub hx)
      by_cases xz' : x = z
      · have hit : atZ q := show q ∈ S z from xz' ▸ qx
        rw [if_pos hit]
        omega
      have hit : paidOther q := ⟨size _ hq,x,mem_filter.mpr ⟨mem_erase.mpr ⟨xz',xz⟩,qx⟩⟩
      rw [if_pos hit]
      omega
    have u := sum_le_sum point
    rw [sum_const,smul_eq_mul,card,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      ← card_filter,← card_filter] at u
    change 3 * 39600 ≤ (∑ q ∈ U, toll X Z S q) +
      5490 * (U.filter paidOther).card + 5490 * (U.filter atZ).card at u
    omega
  have ca := seven_bill h d ad sa (low a ad)
  have cb := (six_bill h d cd sc).1
  rw [← add_sum_erase _ _ ad,← add_sum_erase _ _ ce]
  change 180429 ≤ toll X Z S a + (toll X Z S c + ∑ q ∈ U, toll X Z S q)
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated


namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open Finset
open scoped Classical
variable {X Z a b c p : F} {R T : D} {S : Point → D} {z : Point}

/-- Any common user of a repeated six is omitted by the sextuple from
the short ray. This makes it a special user, who cannot pay the six. -/
theorem Dense.unpaid (g : Dense X Z R T S a b c p z) : paid Z S a = ∅ := by
  by_contra no
  obtain ⟨y,yu⟩ := nonempty_iff_ne_empty.mpr no
  obtain ⟨yz,ay⟩ := mem_filter.mp (paid_sub yu)
  obtain ⟨H,t,r⟩ := g.rays
  obtain ⟨m,mr,n,nr,ms,ns,mn,mp,np,am,cm,an,cn⟩ := g.axes
  have ap := g.lone (mem_erase.mpr ⟨g.pa,g.ad⟩)
  have cp := g.lone (mem_erase.mpr ⟨g.pc,g.cd⟩)
  obtain ⟨w,wp,wo,pair,pc⟩ := short_pair (g.d.lines _ g.pr) g.ps ap cp g.za r
  have mc := ray_cross (g.d.lines _ mr) am cm mp g.za wp r pair
  have nc := ray_cross (g.d.lines _ nr) an cn np g.za wp r pair
  have yp := six_seven_hit g.h g.d (g.d.core g.h yz) g.ad g.sa ay g.pr g.ps ap
  have same := ray_omission g.h g.d g.ad g.sa ay yp g.pr mr nr ms ns g.ps mn am an ap mp np wp
    r.lines r.card mc nc pc wo
  subst y
  obtain ⟨x,xz,tx⟩ := r.use
  have wt : w ∈ t := by rw [pair];simp
  obtain ⟨sw,wc,uc,_⟩ := two_rest g.h (g.h.sub (mem_of_mem_erase xz)) tx wt r.short
  exact g.d.six_regular g.h g.ad g.sa yu ⟨_,sw,wc,uc⟩

theorem Dense.expensive (g : Dense X Z R T S a b c p z)
    (low : ∀ q ∈ R, ¬ Peak X S q) :
    185919 ≤ ∑ q ∈ R, toll X Z S q := by
  let U := ((R.erase a).erase c).erase p
  have ce : c ∈ R.erase a := mem_erase.mpr ⟨g.ne.symm,g.cd⟩
  have pe : p ∈ (R.erase a).erase c := mem_erase.mpr ⟨g.pc.symm,
    mem_erase.mpr ⟨g.pa.symm,g.pr⟩⟩
  have size : U.card = 2 := by
    unfold U
    rw [card_erase_of_mem pe,card_erase_of_mem ce,card_erase_of_mem g.ad,g.d.five]
  have point (q) (hq : q ∈ U) : 34110 ≤ toll X Z S q := by
    have qr := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq))
    exact (six_bill g.h g.d qr (g.all6 _ (mem_erase.mpr ⟨(mem_erase.mp hq).1,qr⟩))).1
  have total := sum_le_sum point
  rw [sum_const,smul_eq_mul,size] at total
  have ta := (six_bill g.h g.d g.ad g.sa).2 g.unpaid
  have tc := (six_bill g.h g.d g.cd g.sc).2 g.swap.unpaid
  have tp := seven_bill g.h g.d g.pr g.ps (low p g.pr)
  rw [← add_sum_erase _ _ g.ad,← add_sum_erase _ _ ce,← add_sum_erase _ _ pe]
  change 185919 ≤ toll X Z S a + (toll X Z S c + (toll X Z S p + ∑ q ∈ U, toll X Z S q))
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped
open Finset
open scoped Classical
variable {X Z a b m n p q g j k t l r : F} {R E T U W V C D₁ D₂ : D} {S : Point → D}
variable {u : F → Equation} {x y z : Point} {P Q : Curve} {G : Finset D}
theorem simpleSeven (h : Data X Z S) (hx : x ∈ X)
    (gl : IsLine X g) (xg : x ∉ g) (sz : g.card = 7)
    (no : g ∉ S x) (zg : z ∈ g) :
    ∃ r ∈ S x, z ∈ r ∧ z ∉ ((S x).erase r).biUnion id := by
  obtain ⟨sc,sl,cov⟩ := h.cov _ hx
  have cover (p) (hp : p ∈ g) : ∃ t ∈ (S x), p ∈ t := by
    have mem : p ∈ (S x).biUnion id := by
      rw [cov]
      exact mem_erase.mpr ⟨fun e => xg (e ▸ hp),gl.sub hp⟩
    obtain ⟨t,ts,pt⟩ := mem_biUnion.mp mem
    exact ⟨t,ts,pt⟩
  obtain ⟨r,rs,zr⟩ := cover _ zg
  refine ⟨r,rs,zr,?_⟩
  intro zhit
  obtain ⟨s,ss,zs⟩ := mem_biUnion.mp zhit
  let V := ((S x)).erase r
  have ss' : s ∈ V := ss
  have cap (t) (ht : t ∈ (S x)) : (g ∩ t).card ≤ 1 :=
    gl.overlap (sl t ht) (fun e => no (e.symm ▸ ht))
  have inc : g ⊆ V.biUnion fun t => g ∩ t := by
    intro p hp
    obtain ⟨t,ts,pt⟩ := cover _ hp
    by_cases tr : t = r
    · subst t
      have eq := card_le_one.mp (cap r rs) p (mem_inter.mpr ⟨hp,pt⟩)
        z (mem_inter.mpr ⟨zg,zr⟩)
      exact mem_biUnion.mpr ⟨s,ss',mem_inter.mpr ⟨hp,eq.symm ▸ zs⟩⟩
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tr,ts⟩,mem_inter.mpr ⟨hp,pt⟩⟩
  have cnt := (card_le_card inc).trans (card_biUnion_le_card_mul V _ 1
    (fun t ht => cap t (mem_of_mem_erase ht)))
  unfold V at cnt
  rw [card_erase_of_mem rs,sc,sz] at cnt
  omega

theorem fiveOmitted (p : Pin X R S g t) (mr : m ∈ R) (ms : m.card = 5) : m = t := by
  by_contra ne
  have mg : m ≠ g := fun e => by rw [e,p.ls] at ms; contradiction
  have lo := (p.drop mr mg ne).ge.trans (card_le_card sdiff_subset)
  omega

theorem fiveAvoid (h : Data X Z S) (car : Carrier X R) (mr : m ∈ R) (ms : m.card = 5)
    (no : ¬ ∃ t, Pin X R S t m) (xm : x ∈ m) : Disjoint (S x) R := by
  have eqm : privateRow R m = m := eq_of_subset_of_card_le sdiff_subset (ms.le.trans (car.priv h mr))
  apply disjoint_left.mpr
  intro t tx tr
  have peak := private_peak h car mr (by rw [eqm,ms]) (by rw [eqm];exact xm) tr tx
  obtain ⟨q,pin⟩ := pin_exists h car tr peak.1 peak.2
  exact no ⟨t,(fiveOmitted pin mr ms).symm ▸ pin⟩

theorem sevenApart (h : Data X Z S) (car : Carrier X R) (mr : m ∈ R) (ms : m.card = 5)
    (no : ¬ ∃ t, Pin X R S t m) (gr : g ∈ R) (gs : g.card = 7)
    (nr : n ∈ R) (ng : n ≠ g) : Disjoint g n := by
  have eqm : privateRow R m = m := eq_of_subset_of_card_le sdiff_subset (ms.le.trans (car.priv h mr))
  have gm : g ≠ m := fun e => by rw [e,ms] at gs; contradiction
  have ge : g ∈ R.erase m := mem_erase.mpr ⟨gm,gr⟩
  have off (v) (vm : v ∈ m) : v ∉ g := by
    have vp : v ∈ privateRow R m := by rw [eqm];exact vm
    exact fun vg => (mem_sdiff.mp vp).2 (mem_biUnion.mpr ⟨g,ge,vg⟩)
  apply disjoint_left.mpr
  intro z zg zn
  have nm : n ≠ m := fun e => off _ (e ▸ zn) zg
  obtain ⟨x,xm⟩ := card_pos.mp (show 0 < m.card by omega)
  have xx := (car.lines _ mr).sub xm
  have zx : z ≠ x := fun e => off _ xm (e ▸ zg)
  have hit : z ∈ (S x).biUnion id := by
    rw [(h.cov _ xx).2.2]
    exact mem_erase.mpr ⟨zx,(car.lines _ gr).sub zg⟩
  obtain ⟨l,lx,zl⟩ := mem_biUnion.mp hit
  have avoid := fiveAvoid h car mr ms no xm
  have all (y) (ym : y ∈ m) : l ∈ S y := by
    have yg := off y ym
    have gy : g ∉ S y := fun bad => disjoint_left.mp (fiveAvoid h car mr ms no ym) bad gr
    obtain ⟨r,rs,zr,miss⟩ := simpleSeven h ((car.lines _ mr).sub ym)
      (car.lines _ gr) yg gs gy zg
    have one : ((S y).filter (fun q => z ∈ q)).card = 1 := by
      apply card_eq_one.mpr
      refine ⟨r,eq_of_subset_of_card_le ?_ ?_⟩
      · intro v hv
        obtain ⟨vs,zv⟩ := mem_filter.mp hv
        exact mem_singleton.mpr (Classical.byContradiction fun ne =>
          miss (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,vs⟩,zv⟩))
      exact card_le_card (singleton_subset_iff.mpr (mem_filter.mpr ⟨rs,zr⟩))
    exact five_shared h car gr nr ng.symm zg zn (fun zm => off _ zm zg)
      mr (by rw [eqm,ms]) (by rw [eqm];exact xm) (by rw [eqm];exact ym) lx zl one
  obtain ⟨y,ym,yx⟩ := exists_mem_ne (show 1 < m.card by omega) x
  obtain ⟨v,hv⟩ := (share_marks h car mr (by rw [eqm,ms]) (by rw [eqm];exact xm)
    (by rw [eqm];exact ym) yx.symm (disjoint_left.mp avoid lx) lx (all _ ym)).1
  obtain ⟨vl,vp⟩ := mem_inter.mp hv
  rw [eqm] at vp
  have self : v ∈ (S v).biUnion id := mem_biUnion.mpr ⟨l,all v vp,vl⟩
  rw [(h.cov _ ((car.lines _ mr).sub vp)).2.2] at self
  exact notMem_erase _ _ self

theorem noThree (h : Data X Z S) (car : Carrier X R) (mr : m ∈ R) (ms : m.card = 5)
    (no : ¬ ∃ t, Pin X R S t m) :
    (R.filter fun g => g.card = 7).card ≤ 2 := by
  by_contra! big
  obtain ⟨U,us,uc⟩ := exists_subset_card_eq (show 3 ≤ _ from big)
  have inc : U ⊆ R := us.trans (filter_subset ..)
  have sz (g) (hg : g ∈ U) : g.card = 7 := (mem_filter.mp (us hg)).2
  have dis : Set.PairwiseDisjoint (↑U : Set F) id :=
    fun _ hg _ hn ne => sevenApart h car mr ms no (inc hg) (sz _ hg) (inc hn) ne.symm
  have cap := h.three U (fun _ hu => car.lines _ (inc hu)) uc
  rw [card_biUnion dis,show (∑ g ∈ U, (id g).card) = ∑ _g ∈ U, 7 from sum_congr rfl sz,
    sum_const,smul_eq_mul,uc] at cap
  omega

theorem length (h : Data X Z S) (car : Carrier X R) :
    (∑ l ∈ R, l.card) + (R.filter fun l => l.card = 5).card =
      30 + (R.filter fun l => l.card = 7).card := by
  have point (l) (lr : l ∈ R) :
      l.card + (if l.card = 5 then 1 else 0) = 6 + (if l.card = 7 then 1 else 0) := by
    have lo := (car.priv h lr).trans (card_le_card sdiff_subset)
    have hi := h.cap _ (car.lines _ lr)
    split_ifs <;> omega
  have v := sum_congr rfl point
  simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,car.five] at v
  exact v

theorem disjointOfSum (car : Carrier X R) (sum : (∑ t ∈ R, t.card) ≤ 30)
    (gr : g ∈ R) (nr : n ∈ R) (ng : n ≠ g) : Disjoint g n := by
  have hi := card_biUnion_le (s:=R.erase g) (t:=id)
  have eq : g ∪ (R.erase g).biUnion id = R.biUnion id := by
    change id g ∪ _ = _
    rw [← biUnion_insert,insert_erase gr]
  have v := card_union_add_card_inter g ((R.erase g).biUnion id)
  rw [eq,car.thirty] at v
  rw [← add_sum_erase R (fun t => t.card) gr] at sum
  simp only [id_eq] at hi
  have dis : Disjoint g ((R.erase g).biUnion id) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact dis.mono_right (subset_biUnion_of_mem id (mem_erase.mpr ⟨ng,nr⟩))

theorem twoFiveRows (h : Data X Z S) (car : Carrier X R)
    (mr : m ∈ R) (ms : m.card = 5) (nr : n ∈ R) (ns : n.card = 5) (mn : m ≠ n) :
    (R.filter fun l => l.card = 7).card = 2 ∧ (R.filter fun l => l.card = 5).card = 2 ∧
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint i j) ∧
    (∀ i ∈ R, ¬ Peak X S i) := by
  have no : ¬ ∃ t, Pin X R S t m := by
    rintro ⟨t,p⟩
    exact mn (fiveOmitted p nr ns).symm
  have cap := noThree h car mr ms no
  have count := length h car
  have hi : 30 ≤ ∑ l ∈ R, l.card := by rw [← car.thirty];exact card_biUnion_le
  have lo : 1 < (R.filter fun l => l.card = 5).card :=
    one_lt_card.mpr ⟨m,mem_filter.mpr ⟨mr,ms⟩,n,mem_filter.mpr ⟨nr,ns⟩,mn⟩
  refine ⟨by omega,by omega,fun _ ir _ jr ij => disjointOfSum car (by omega) ir jr ij.symm,?_⟩
  intro i ir peak
  obtain ⟨q,p⟩ := pin_exists h car ir peak.1 peak.2
  exact no ⟨i,(fiveOmitted p mr ms).symm ▸ p⟩




open Finset
open scoped Classical


/-- If a five-node carrier has no associated peak and its family overlaps,
the two seven-node lines preclude users on any six-node carrier. -/
theorem noSix (h : Data X Z S) (car : Carrier X R) (mr : m ∈ R) (ms : m.card = 5)
    (no : ¬ ∃ t, Pin X R S t m) (many : 2 ≤ (R.filter fun l => l.card = 7).card)
    (lr : l ∈ R) (ls : l.card = 6) : (users Z S l).card = 0 := by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp many
  obtain ⟨pr,ps⟩ := mem_filter.mp hp
  obtain ⟨qr,qs⟩ := mem_filter.mp hq
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro x xz lx
  have on (i) (ir : i ∈ R) (isz : i.card = 7) :=
    six_seven_hit h car (car.core h xz) lr ls lx ir isz
      (sevenApart h car mr ms no ir isz lr (fun e => by rw [e,isz] at ls;contradiction)).symm
  exact disjoint_left.mp (sevenApart h car mr ms no pr ps qr pq.symm) (on _ pr ps) (on _ qr qs)

theorem overlapCost (h : Data X Z S) (car : Carrier X R) (mr : m ∈ R) (ms : m.card = 5)
    (no : ¬ ∃ t, Pin X R S t m) (big : 31 ≤ ∑ l ∈ R, l.card) :
    176040 ≤ ∑ l ∈ R, toll X Z S l := by
  have count := length h car
  have top := noThree h car mr ms no
  have min : 0 < (R.filter fun l => l.card = 5).card := card_pos.mpr ⟨m,mem_filter.mpr ⟨mr,ms⟩⟩
  have cap (t) (tr : t ∈ R) :
      38499 ≤ toll X Z S t + 12759 * (if t.card = 5 then 1 else 0) := by
    have k := car.toll_base h tr
    rw [← car.toll_exact h tr] at k
    have r := Nat.le_of_add_le_add_right k
    have cold : ¬ Peak X S t := by
      intro peak
      obtain ⟨q,p⟩ := pin_exists h car tr peak.1 peak.2
      exact no ⟨t,(fiveOmitted p mr ms).symm ▸ p⟩
    have idle := noSix h car mr ms no (by omega) tr
    rw [if_neg cold] at r
    by_cases sz : t.card = 6
    · have zero := idle sz
      have any : (users Z S t).card = 0 ∨ 2 ≤ (R.filter fun m => m.card = 5).card := .inl zero
      rw [if_pos sz,if_pos any] at r
      split_ifs at r ⊢ <;> omega
    rw [if_neg sz] at r
    split_ifs at r ⊢ <;> omega
  have total := sum_le_sum cap
  rw [sum_const,smul_eq_mul,car.five,sum_add_distrib,← mul_sum,← card_filter] at total
  omega
theorem offSelf (h : Data X Z S) (hx : x ∈ X) (tx : t ∈ S x) : x ∉ t := by
  intro xt
  have v : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,tx,xt⟩
  rw [(h.cov x hx).2.2] at v
  exact notMem_erase _ _ v
theorem mustPartner (h : Data X Z S) (ql : IsLine X q) (qs : q.card = 7)
    (pq : Disjoint p q) (xx : x ∈ X) (xq : x ∉ q) (px : p ∈ S x) : q ∈ S x := by
  by_contra no
  obtain ⟨sc,sl,cov⟩ := h.cov x xx
  have inc : q ⊆ ((S x).erase p).biUnion fun t => q ∩ t := by
    intro z zq
    have hit : z ∈ (S x).biUnion id := by
      rw [cov]
      exact mem_erase.mpr ⟨fun e => xq (e ▸ zq),ql.sub zq⟩
    obtain ⟨t,ts,zt⟩ := mem_biUnion.mp hit
    have tp : t ≠ p := fun e => disjoint_left.mp pq (e ▸ (show z ∈ t from zt)) zq
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tp,ts⟩,mem_inter.mpr ⟨zq,zt⟩⟩
  have cap := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    ql.overlap (sl _ (mem_of_mem_erase ht)) (fun e => no (e.symm ▸ mem_of_mem_erase ht)))
  rw [card_erase_of_mem px,sc,qs] at cap
  omega

noncomputable def price (X Z : F) (S : Point → D) (l : F) : ℕ :=
  toll X Z S l + 4617 * (if l.card = 7 then surplus (X \ Z) S l - 1 else 0)

theorem old : toll X Z S l ≤ price X Z S l := Nat.le_add_right .. 

theorem exactPrice (h : Data X Z S) (c : Carrier X C) (hl : l ∈ C) :
    price X Z S l + (2 * (∑ y ∈ paid Z S l, ClusterCharge.charge X S y l) +
      1320 * (if l.card = 7 then surplus (X \ Z) S l else 0) +
      4617 * (if l.card = 7 then min 1 (surplus (X \ Z) S l) else 0)) =
      1980 * weight l + (if l.card = 7 then 4617 else 0) := by
  have k := c.toll_exact h hl
  unfold price
  split_ifs at k ⊢ <;> omega
theorem tightFees {R : F} (h : Data X R S) (bg : Blocks X G) (many : G.card = 2)
    (eq : C = G.biUnion id) :
    G.card * (∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l) +
      4617 * ((C.filter fun l => l.card = 7).card * (G.card - 1)) ≤
      13851 * G.card + 4617 * (∑ l ∈ C.filter (fun l => l.card = 7), min 1 (surplus (X \ R) S l)) := by
  let T := (XM.traces X).filter (Outside C)
  let U := C.filter fun l => l.card = 7
  have dis : Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_filter.mp ht).2.1 (mem_filter.mp hu).1
  have gd (l) (hl : l ∈ T ∪ U) : IsLine X l ∧ l.card = 7 := by
    rcases mem_union.mp hl with t | u
    · exact ⟨XM.trace_mem.mp (mem_filter.mp t).1,(mem_filter.mp t).2.2⟩
    obtain ⟨lc,ls⟩ := mem_filter.mp u
    rw [eq] at lc
    obtain ⟨A,ha,al⟩ := mem_biUnion.mp lc
    exact ⟨(bg.car _ ha).lines _ al,ls⟩
  have bd := block_budget h bg _ gd
  rw [sum_union dis] at bd
  have ext := sum_le_sum (s:=T) (fun l _ => external_fee h bg many.ge l)
  rw [← mul_sum,← mul_sum] at ext
  have point (l) (hl : l ∈ U) : G.card - 1 ≤ emptyBlocks X G S l + min 1 (surplus (X \ R) S l) := by
    have lc := (mem_filter.mp hl).1
    have c := count_blocks h bg l
    rw [← eq,if_pos lc] at c
    unfold surplus
    omega
  have car := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib] at car
  have arith (a b c d e f g : ℕ) (p : a + b ≤ c * 3)
      (q : d ≤ 4617 * a) (r : e ≤ b + f) (s : f ≤ g) :
      d + 4617 * e ≤ 13851 * c + 4617 * g := by omega
  exact arith _ _ _ _ _ _ _ bd ext car le_rfl
theorem cappedBudget (h : Data X Z S) (z : Z.card = 24) (d : Carrier X D₁) (e : Carrier X D₂)
    (sep : Disjoint D₁ D₂) (apart : Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) :
    ((∑ l ∈ D₁, price X Z S l) + (∑ l ∈ D₂, price X Z S l)) ≤ 351882 := by
  let G : Finset D := {D₁,D₂}
  have ne : D₁ ≠ D₂ := by
    intro a
    subst D₂
    rw [disjoint_self] at apart
    have := d.out_count h
    rw [apart] at this
    contradiction
  have n : G.card = 2 := by simp [G,ne]
  have bg : Blocks X G := by
    constructor
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d,e]
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d.residual h,e.residual h]
    · intro A ha B hb ab
      simp only [G,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact apart | exact apart.symm
  have eq : D₁ ∪ D₂ = G.biUnion id := by simp [G]
  obtain ⟨T,ts,lo⟩ := strict_sides h bg.car bg.apart
  rw [← eq] at ts
  rw [← eq,n] at lo
  have f := tightFees h bg n eq
  rw [n,show 2 - 1 = (1 : ℕ) by decide,mul_one,sum_filter,sum_filter,← sum_filter] at f
  have lines (l) (hl : l ∈ D₁ ∪ D₂) : IsLine X l := (mem_union.mp hl).elim (d.lines _) (e.lines _)
  have c := mixed_units h lines ts
  rw [z] at c
  have per (l) (hl : l ∈ D₁ ∪ D₂) :
      price X Z S l + (2 * (∑ y ∈ paid Z S l, ClusterCharge.charge X S y l) +
        1320 * (if l.card = 7 then surplus (X \ Z) S l else 0) +
        4617 * (if l.card = 7 then min 1 (surplus (X \ Z) S l) else 0)) =
        1980 * weight l + (if l.card = 7 then 4617 else 0) :=
    (mem_union.mp hl).elim (exactPrice h d) (exactPrice h e)
  have t := sum_congr rfl per
  simp only [sum_add_distrib,← mul_sum] at t
  have hits : (∑ l ∈ D₁ ∪ D₂, if l.card = 7 then 4617 else 0) =
      ((D₁ ∪ D₂).filter fun l => l.card = 7).card * 4617 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
  rw [hits] at t
  rw [← sum_union sep]
  have ar (a b c d e f g k m : ℕ)
      (p : 18450 * 24 + a + 990 * b + 660 * c ≤ 616770 + d + e)
      (q : 2 * e + 4617 * f ≤ 13851 * 2 + 4617 * m)
      (r : 9 * 2 ≤ g + c)
      (s : k + (2 * d + 1320 * g + 4617 * m) = 1980 * b + f * 4617) : k ≤ 351882 := by omega
  exact ar _ _ _ _ _ _ _ _ _ c f lo t


theorem agree (h : Data X Z S) {W V : D}
    (hw : Witness X Z S l W) (hv : Witness X Z S m V)
    (wx : x ∈ X \ W.biUnion id) (vx : x ∈ X \ V.biUnion id) : W = V := by
  have ws := (hw.maximal h).off_users h.gc h.cov (by rw [hw.2.1]; decide) |>.2 x wx
  have vs := (hv.maximal h).off_users h.gc h.cov (by rw [hv.2.1]; decide) |>.2 x vx
  have lim := card_le_card (union_subset ws vs)
  rw [(h.cov x (mem_sdiff.mp wx).1).1] at lim
  have count := card_union_add_card_inter W V
  rw [hw.2.1,hv.2.1] at count
  obtain ⟨T,inc,tc⟩ := exists_subset_card_eq (show 4 ≤ (W ∩ V).card by omega)
  obtain ⟨a,at'⟩ := card_pos.mp (show 0 < T.card by omega)
  have hw' : Witness X Z S a W := ⟨(mem_inter.mp (inc at')).1,hw.2⟩
  have hv' : Witness X Z S a V := ⟨(mem_inter.mp (inc at')).2,hv.2⟩
  exact four_common_equal h hw' hv' (inc.trans inter_subset_left)
    (inc.trans inter_subset_right) tc

def Plain (Z : F) (S : Point → D) (l : F) := ∀ x ∈ paid Z S l, ¬ Special (S x)

theorem cold (h : Data X Z S) (car : Carrier X R)
    (pr : p ∈ R) (ps : p.card = 7) (low : ¬ Peak X S p) :
    (users (R.biUnion id) S p).card ≤ 3 := by
  have n := h.lim p (car.lines _ pr)
  rw [if_pos ps] at n
  have no := no_ten h (car.lines _ pr) ps
  have n11 : (users X S p).card ≠ 11 := fun e => low ⟨ps,e⟩
  have b := car.users_inside h pr
  omega

theorem paidInside (h : Data X Z S) (car : Carrier X R) :
    paid Z S p ∪ users (R.biUnion id \ Z) S p ⊆ users (R.biUnion id) S p := by
  refine union_subset ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨car.core h (mem_filter.mp hy).1,active_sub (mem_filter.mp hy).2⟩
  intro y hy
  exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩

theorem charged (h : Data X Z S) (car : Carrier X R) (pr : p ∈ R) :
    (paid Z S p ∪ users (R.biUnion id \ Z) S p).card =
      (paid Z S p).card + surplus (X \ Z) S p := by
  have dis : Disjoint (paid Z S p) (users (R.biUnion id \ Z) S p) :=
    disjoint_left.mpr fun y hy hz => (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hy).1
  rw [card_union_of_disjoint dis,surplus,car.outside h pr,Nat.add_sub_cancel]

theorem bill (h : Data X Z S) (car : Carrier X R)
    (pr : p ∈ R) (ps : p.card = 7) (plain : Plain Z S p) :
    59916 ≤ price X Z S p + 5796 * ((paid Z S p).card + surplus (X \ Z) S p) := by
  have b := sum_le_sum fun y (hy : y ∈ paid Z S p) => charge_ord (X:=X) (l:=p) (plain _ hy)
  rw [sum_const,smul_eq_mul] at b
  have c := exactPrice h car pr
  simp [weight,hit,ps] at c
  omega

theorem basic (h : Data X Z S) (car : Carrier X R)
    (pr : p ∈ R) (ps : p.card = 7) (low : ¬ Peak X S p) : 38499 ≤ price X Z S p := by
  have b := car.toll_base h pr
  rw [← car.toll_exact h pr] at b
  have c := Nat.le_of_add_le_add_right b
  refine le_trans ?_ old
  split_ifs at c <;> omega

theorem normal (h : Data X Z S) (car : Carrier X R)
    (pr : p ∈ R) (ps : p.card = 7) (low : ¬ Peak X S p) (plain : Plain Z S p) :
    42528 ≤ price X Z S p := by
  have b := (card_le_card (paidInside (p:=p) h car)).trans (cold h car pr ps low)
  rw [charged h car pr] at b
  have c := bill h car pr ps plain
  omega

theorem unbilled (h : Data X Z S) (car : Carrier X R)
    (pr : p ∈ R) (ps : p.card = 7) (low : ¬ Peak X S p) (plain : Plain Z S p)
    (xz : x ∈ Z) (px : p ∈ S x) (off : p ∉ active S x) : 48324 ≤ price X Z S p := by
  have no : x ∉ paid Z S p ∪ users (R.biUnion id \ Z) S p := by
    intro hx
    rcases mem_union.mp hx with hx | hx
    · exact off (mem_filter.mp hx).2
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2 xz
  have sub := insert_subset (show x ∈ users (R.biUnion id) S p from
    mem_filter.mpr ⟨car.core h xz,px⟩) (paidInside h car)
  have b := (card_le_card sub).trans (cold h car pr ps low)
  rw [card_insert_of_notMem no,charged h car pr] at b
  have c := bill h car pr ps plain
  omega

/-- A special witness cannot omit three collinear marks. -/
theorem escapes (h : Data X Z S) (hw : Witness X Z S p W) (ql : IsLine X q) :
    ∃ y ∈ X \ W.biUnion id, y ∉ q := by
  by_contra! all
  have inc : X ⊆ (insert q W).biUnion id := by
    rw [biUnion_insert,id_eq]
    intro y hy
    by_cases yw : y ∈ W.biUnion id
    · exact mem_union_right _ yw
    exact mem_union_left _ (all _ (mem_sdiff.mpr ⟨hy,yw⟩))
  have low := card_le_card inc
  rw [h.gc.1] at low
  have nq : q ∉ W := by
    intro qw
    rw [insert_eq_of_mem qw,hw.2.2.1] at low
    omega
  have sz : (insert q W).card = 7 := by rw [card_insert_of_notMem nq,hw.2.1]
  have cap := union_lines_capacity h.gc sz.le (by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ql
    exact (hw.maximal h).1 _ ha)
  rw [sz] at cap
  change _ + 1 ≤ 36 at cap
  omega

theorem offWitness (h : Data X Z S) (car : Carrier X R)
    (hw : Witness X Z S p W) :
    X \ W.biUnion id ⊆ users (R.biUnion id) S p := fun _ hy =>
  mem_filter.mpr ⟨witness_inside h car hw hy,(mem_filter.mp ((witness_triple h hw).2 hy)).2⟩

theorem offUnique (h : Data X Z S) (car : Carrier X R)
    (pr : p ∈ R) (ps : p.card = 7) (low : ¬ Peak X S p) (hw : Witness X Z S p W) :
    X \ W.biUnion id = users (R.biUnion id) S p :=
  eq_of_subset_of_card_le (offWitness h car hw)
    ((cold h car pr ps low).trans (witness_triple h hw).1.ge)


/-- A witness for p with a disjoint second seven q forces a user of
q that cannot be charged to q. The other users of q are ordinary. -/
theorem force (h : Data X Z S) (car : Carrier X R) (other : Carrier X E)
    (common : R.biUnion id ∩ E.biUnion id ⊆ Z)
    (qr : q ∈ R) (qs : q.card = 7) (low : ¬ Peak X S q)
    (pq : Disjoint p q) (gl : IsLine X g)
    (off : ∀ y ∈ users (R.biUnion id) S p, y ∉ q → y ∈ g)
    (special : ¬ Plain Z S p) : 48324 ≤ price X Z S q := by
  unfold Plain at special
  push Not at special
  obtain ⟨u,up,sp⟩ := special
  let W := active S u
  have hw : Witness X Z S p W := paid_witness up sp
  have qw : q ∉ W := by
    intro qw
    obtain ⟨y,hy,ng⟩ := escapes h hw gl
    exact ng (off _ (offWitness h car hw hy) (fun yq =>
      (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨q,qw,yq⟩)))
  obtain ⟨y,hy,yq⟩ := escapes h hw (car.lines _ qr)
  have yr := witness_inside h car hw hy
  have yz := common (mem_inter.mpr ⟨yr,witness_inside h other hw hy⟩)
  have qy := mustPartner h (car.lines _ qr) qs pq (h.sub yz) yq
    (mem_filter.mp ((witness_triple h hw).2 hy)).2
  have normalQ : Plain Z S q := by
    intro z paidQ spec
    have hv : Witness X Z S q (active S z) := paid_witness paidQ spec
    have vy : y ∈ X \ (active S z).biUnion id := by
      rw [offUnique h car qr qs low hv]
      exact mem_filter.mpr ⟨yr,qy⟩
    have same := agree h hw hv hy vy
    exact qw (same.symm ▸ hv.1)
  refine unbilled h car qr qs low normalQ yz qy ?_
  intro qa
  have sub := (hw.maximal h).off_users h.gc h.cov (by rw [hw.2.1];decide) |>.2 y hy
  exact normalQ y (mem_filter.mpr ⟨yz,qa⟩) ⟨W,sub,hw.2.1,hw.2.2.1⟩

theorem pair (h : Data X Z S) (car : Carrier X R) (other : Carrier X E)
    (common : R.biUnion id ∩ E.biUnion id ⊆ Z)
    (pr : p ∈ R) (ps : p.card = 7) (pl : ¬ Peak X S p)
    (qr : q ∈ R) (qs : q.card = 7) (ql : ¬ Peak X S q)
    (pq : Disjoint p q) (gl : IsLine X g)
    (op : ∀ y ∈ users (R.biUnion id) S p, y ∉ q → y ∈ g)
    (oq : ∀ y ∈ users (R.biUnion id) S q, y ∉ p → y ∈ g) :
    85056 ≤ price X Z S p + price X Z S q := by
  by_cases np : Plain Z S p
  · by_cases nq : Plain Z S q
    · have := normal h car pr ps pl np
      have := normal h car qr qs ql nq
      omega
    have := force h car other common pr ps pl pq.symm gl oq nq
    have := basic h car qr qs ql
    omega
  have := force h car other common qr qs ql pq gl op np
  have := basic h car pr ps pl
  omega

theorem counts (h : Data X Z S) (car : Carrier X R) :
    (R.filter fun l => l.card = 5).card + (R.filter fun l => l.card = 6).card +
    (R.filter fun l => l.card = 7).card = 5 := by
  have point (l) (lr : l ∈ R) :
      (if l.card = 5 then 1 else 0) + (if l.card = 6 then 1 else 0) +
      (if l.card = 7 then 1 else 0) = 1 := by
    have lo := (car.priv h lr).trans (card_le_card sdiff_subset)
    have hi := h.cap _ (car.lines _ lr)
    split_ifs <;> omega
  have u := sum_congr rfl point
  simpa only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_one,car.five] using u

theorem onRest (h : Data X Z S) (car : Carrier X R)
    (pr : p ∈ R)
    (low : ∀ i ∈ R, ¬ Peak X S i)
    (sev : (R.filter fun l => l.card = 7) = {p,q})
    (six : (R.filter fun l => l.card = 6) = {g}) :
    ∀ y ∈ users (R.biUnion id) S p, y ∉ q → y ∈ g := by
  intro y hy yq
  obtain ⟨yr,py⟩ := mem_filter.mp hy
  obtain ⟨i,ir,yi⟩ := mem_biUnion.mp yr
  change y ∈ i at yi
  have five : i.card ≠ 5 := by
    intro sz
    have no : ¬ ∃ t, Pin X R S t i := by
      rintro ⟨t,w⟩
      exact low t w.lr ⟨w.ls,w.us⟩
    exact disjoint_left.mp (fiveAvoid h car ir sz no yi) py pr
  have seven : i.card ≠ 7 := by
    intro sz
    have e : i ∈ R.filter fun l => l.card = 7 := mem_filter.mpr ⟨ir,sz⟩
    rw [sev,mem_insert,mem_singleton] at e
    rcases e with rfl | rfl
    · exact offSelf h ((car.lines _ ir).sub yi) py yi
    exact yq yi
  have lo := (car.priv h ir).trans (card_le_card sdiff_subset)
  have hi := h.cap _ (car.lines _ ir)
  have e : i ∈ R.filter fun l => l.card = 6 := mem_filter.mpr ⟨ir,by omega⟩
  rw [six,mem_singleton] at e
  exact e ▸ yi

theorem floorFive (h : Data X Z S) (car : Carrier X R) (lr : l ∈ R) (ls : l.card = 5) :
    25740 ≤ price X Z S l := by
  have b := car.toll_base h lr
  rw [← car.toll_exact h lr,if_pos ls] at b
  exact (Nat.le_of_add_le_add_right b).trans old

theorem floorSix (h : Data X Z S) (car : Carrier X R) (lr : l ∈ R) (ls : l.card = 6) :
    34110 ≤ price X Z S l ∧
      ((users Z S l).card = 0 ∨ 2 ≤ (R.filter fun m => m.card = 5).card → 39600 ≤ price X Z S l) := by
  have b := car.toll_base h lr
  rw [← car.toll_exact h lr] at b
  have c := (Nat.le_of_add_le_add_right b).trans old
  rw [if_neg (by omega : l.card ≠ 5),if_pos ls] at c
  constructor
  · split_ifs at c <;> omega
  intro e
  rw [if_pos e] at c
  exact c

theorem divvy (h : Data X Z S) (car : Carrier X R) :
    (∑ l ∈ R, price X Z S l) =
    (∑ l ∈ R.filter (fun t => t.card = 5), price X Z S l) +
    (∑ l ∈ R.filter (fun t => t.card = 6), price X Z S l) +
    ∑ l ∈ R.filter (fun t => t.card = 7), price X Z S l := by
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun l lr => ?_
  have lo := (car.priv h lr).trans (card_le_card sdiff_subset)
  have hi := h.cap _ (car.lines _ lr)
  split_ifs <;> omega

/-- A family with two fives meets the required lower bound independently
of all exterior peaks. -/
theorem twins (h : Data X Z S) (car : Carrier X R) (other : Carrier X E)
    (common : R.biUnion id ∩ E.biUnion id ⊆ Z)
    (five : 2 ≤ (R.filter fun l => l.card = 5).card) :
    176136 ≤ ∑ l ∈ R, price X Z S l := by
  obtain ⟨m,hm,n,hn,mn⟩ := one_lt_card.mp five
  obtain ⟨mr,ms⟩ := mem_filter.mp hm
  obtain ⟨nr,ns⟩ := mem_filter.mp hn
  obtain ⟨sev,fiv,dis,low⟩ := twoFiveRows h car mr ms nr ns mn
  have all := counts h car
  have six : (R.filter fun l => l.card = 6).card = 1 := by omega
  obtain ⟨g,hg⟩ := card_eq_one.mp six
  have eg : g ∈ R.filter fun l => l.card = 6 := by rw [hg];simp
  obtain ⟨gr,gs⟩ := mem_filter.mp eg
  obtain ⟨p,q,pq,e⟩ := card_eq_two.mp sev
  have ep : p ∈ R.filter fun l => l.card = 7 := by rw [e];simp
  have eq : q ∈ R.filter fun l => l.card = 7 := by rw [e];simp
  obtain ⟨pr,ps⟩ := mem_filter.mp ep
  obtain ⟨qr,qs⟩ := mem_filter.mp eq
  have duo := pair h car other common pr ps (low _ pr) qr qs (low _ qr)
    (dis _ pr _ qr pq) (car.lines _ gr)
    (onRest h car pr low e hg)
    (onRest h car qr low (e.trans (pair_comm p q)) hg)
  have b6 := (floorSix h car gr gs).2 (Or.inr five)
  have b5 := sum_le_sum (s := R.filter fun l => l.card = 5) fun _ hl =>
    floorFive h car (mem_filter.mp hl).1 (mem_filter.mp hl).2
  rw [sum_const,smul_eq_mul,fiv] at b5
  rw [divvy h car,e,hg,sum_singleton,sum_pair pq]
  omega

noncomputable def idle (Z : F) (S : Point → D) (R : D) : D :=
  (R.filter fun l => l.card = 6).filter fun l => (users Z S l).card = 0

theorem idleCost (h : Data X Z S) (car : Carrier X R) :
    34110 * (R.filter fun l => l.card = 6).card + 5490 * (idle Z S R).card ≤
    ∑ l ∈ R.filter (fun t => t.card = 6), price X Z S l := by
  have point (l) (hl : l ∈ R.filter fun t => t.card = 6) :
      34110 + 5490 * (if (users Z S l).card = 0 then 1 else 0) ≤ price X Z S l := by
    obtain ⟨lr,ls⟩ := mem_filter.mp hl
    have ⟨i,j⟩ := floorSix h car lr ls
    split
    · next e => exact j (.inl e)
    simpa using i
  have c := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,mul_comm] at c
  exact c

theorem noCore (h : Data X Z S) (car : Carrier X R)
    (pr : p ∈ R) (ps : p.card = 7) (low : ¬ Peak X S p)
    (empty : (users Z S p).card = 0) :
    51480 ≤ price X Z S p := by
  have b := (card_le_card (paidInside (p:=p) h car)).trans (cold h car pr ps low)
  rw [charged h car pr] at b
  have cut := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    ((card_le_card (paid_sub (R:=Z) (S:=S) (l:=p))).trans empty.le))
  have c := exactPrice h car pr
  simp [weight,hit,ps,cut] at c
  omega
theorem strip (h : Data X Z S) (hu : Eqs X u)
    (xx : x ∈ X) (px : p ∈ S x) (sub : t ⊆ X) (xt : x ∉ t) (pt : Disjoint p t) :
    (lp u ((S x).erase p)).totalDegree ≤ 6 ∧
      ∀ z ∈ t, valAt z (lp u ((S x).erase p)) = 0 := by
  obtain ⟨sz,ln,cov⟩ := h.cov x xx
  have lines (s) (hs : s ∈ (S x).erase p) : IsLine X s := ln _ (mem_of_mem_erase hs)
  constructor
  · rw [show (lp u ((S x).erase p)).totalDegree = _ from
      partner_product (fun s hs => (hu _ (lines s hs)).1),card_erase_of_mem px,sz]
  intro z zt
  apply (hu.zero lines (sub zt)).mpr
  have hit : z ∈ (S x).biUnion id := by
    rw [cov]
    exact mem_erase.mpr ⟨fun e => xt (e ▸ zt),sub zt⟩
  obtain ⟨s,hs,zs⟩ := mem_biUnion.mp hit
  have sp : s ≠ p := fun e => disjoint_left.mp pt (e ▸ (show z ∈ s from zs)) zt
  exact mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨sp,hs⟩,zs⟩

section
open MvPolynomial
theorem commonAxis (hu : Eqs X u)
    (nl : IsLine X n) (al : IsLine X a) (bl : IsLine X b)
    (ns : n.card = 6) (asix : a.card = 6)
    (na : Disjoint n a) (nb : Disjoint n b) (ab : Disjoint a b)
    (dp : P.totalDegree ≤ 6) (dq : Q.totalDegree ≤ 6)
    (vp : ∀ z ∈ n ∪ a, valAt z P = 0)
    (vq : ∀ z ∈ n ∪ a, valAt z Q = 0) (np : ¬form (u n) ∣ P)
    (half : 5 ≤ (b.filter fun z => valAt z P = 0 ∧ valAt z Q = 0).card) :
    ∃ c : ℝ, form (u b) ∣ (Q - MvPolynomial.C c * P) := by
  obtain ⟨c,hc⟩ := canon_residue hu nl (P:=P) (Q:=Q) (ns.symm ▸ dp) (ns.symm ▸ dq)
    (fun _ zn => vp _ (mem_union_left _ zn))
    (fun _ zn => vq _ (mem_union_left _ zn)) np
  let F' := Q - MvPolynomial.C c * P
  have d : F'.totalDegree ≤ 6 := (totalDegree_sub ..).trans
    (max_le dq ((totalDegree_mul ..).trans (by simpa using dp)))
  obtain ⟨G,hG,dG⟩ := divide_through hu nl (d:=5) d hc
  have ga : form (u a) ∣ G := by
    apply line_dvd_zeros (hu _ al).1 dG (R:=a) (by omega)
      (fun p pa => (form_through ..).mp ((hu.mem al (al.sub pa)).mpr pa))
    intro z za
    have zero := congrArg (valAt z) hG
    unfold F' at zero
    rw [map_sub,map_mul,map_mul,vp _ (mem_union_right _ za),
      vq _ (mem_union_right _ za),mul_zero,sub_zero] at zero
    exact (mul_eq_zero.mp zero.symm).resolve_left (mt (hu.mem nl (al.sub za)).mp (disjoint_left.mp na.symm za))
  obtain ⟨H,hH,dH⟩ := divide_through hu al (d:=4) dG ga
  have gb : form (u b) ∣ H := by
    apply line_dvd_zeros (hu _ bl).1 dH half
      (fun p hp => (form_through ..).mp ((hu.mem bl (bl.sub (mem_filter.mp hp).1)).mpr (mem_filter.mp hp).1))
    intro z hz
    obtain ⟨zb,zp,zq⟩ := mem_filter.mp hz
    have zero := congrArg (valAt z) hG
    unfold F' at zero
    rw [hH,map_sub,map_mul,map_mul,map_mul,zp,zq,mul_zero,sub_zero] at zero
    have aux := (mul_eq_zero.mp zero.symm).resolve_left (mt (hu.mem nl (bl.sub zb)).mp (disjoint_left.mp nb.symm zb))
    exact (mul_eq_zero.mp aux).resolve_left (mt (hu.mem al (bl.sub zb)).mp (disjoint_left.mp ab.symm zb))
  refine ⟨c,?_⟩
  change form (u b) ∣ F'
  rw [hG,hH]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right gb _) _

end


/-- If a cover of an exterior mark can spare a factor while covering
two sixes, no common mark on the seven uses the third six. -/
theorem obstruct (h : Data X Z S) (hu : Eqs X u)
    (jl : IsLine X j) (kl : IsLine X k) (pl : IsLine X p)
    (js : j.card = 6) (ks : k.card = 6) (ps : p.card = 7)
    (jk : Disjoint j k) (pj : Disjoint p j) (pk : Disjoint p k)
    (gn : Disjoint g (j ∪ k ∪ p))
    (xx : x ∈ X) (xp : x ∉ p) (yy : y ∈ X) (yp : y ∈ p)
    (tx : t ∈ S x) (pt : p ≠ t) (jx : j ∉ S x) (gy : g ∈ S y)
    (cov : j ∪ k ⊆ ((S x).erase t).biUnion id)
    (yx : y ∈ ((S x).erase t).biUnion id) : False := by
  let P := lp u ((S x).erase t)
  let Q := lp u ((S y).erase g)
  obtain ⟨sz,ln,cc⟩ := h.cov x xx
  have lines (l) (hl : l ∈ (S x).erase t) : IsLine X l := ln _ (mem_of_mem_erase hl)
  have dp : P.totalDegree ≤ 6 := by
    unfold P
    rw [show (lp u ((S x).erase t)).totalDegree = _ from
      partner_product (fun s hs => (hu _ (lines s hs)).1),card_erase_of_mem tx,sz]
  have sub : j ∪ k ⊆ X := union_subset jl.sub kl.sub
  have zero : ∀ z ∈ j ∪ k, valAt z P = 0 :=
    fun _ hz => (hu.zero lines (sub hz)).mpr (cov hz)
  have nj : ¬form (u j) ∣ P := fun dv => jx (mem_of_mem_erase (hu.dvd lines jl dv))
  have sy : j ∪ k ∪ p.erase y ⊆ X := union_subset sub ((erase_subset y _).trans pl.sub)
  have ny : y ∉ j ∪ k ∪ p.erase y := by
    intro i
    rcases mem_union.mp i with yz|yz
    · exact disjoint_left.mp (disjoint_union_right.mpr ⟨pj,pk⟩) yp yz
    exact notMem_erase _ _ yz
  have gy' : Disjoint g (j ∪ k ∪ p.erase y) := by
    refine gn.mono_right ?_
    intro z hz
    rcases mem_union.mp hz with i|i
    · exact mem_union_left _ i
    exact mem_union_right _ (mem_of_mem_erase i)
  obtain ⟨dq,vq⟩ := strip h hu yy gy sy ny gy'
  have many : 5 ≤ (p.filter fun z => valAt z P = 0 ∧ valAt z Q = 0).card := by
    have d : ((p.erase y) ∩ t).card ≤ 1 :=
      (card_le_card (inter_subset_inter_right (u:=t) (erase_subset y p))).trans
        (pl.overlap (ln t tx) pt)
    refine le_trans (b:=(p.erase y \ t).card) ?_ ?_
    · rw [card_sdiff,inter_comm,card_erase_of_mem yp,ps]
      omega
    apply card_le_card
    intro z hz
    obtain ⟨zp,zt⟩ := mem_sdiff.mp hz
    have hzp : z ∈ p := mem_of_mem_erase zp
    refine mem_filter.mpr ⟨hzp,?_,vq _ (mem_union_right _ zp)⟩
    apply (hu.zero lines (pl.sub hzp)).mpr
    have hit : z ∈ (S x).biUnion id := by rw [cc];exact mem_erase.mpr ⟨fun e => xp (e ▸ hzp),pl.sub hzp⟩
    obtain ⟨l,lx,zl⟩ := mem_biUnion.mp hit
    exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun e => zt (e ▸ (show z ∈ l from zl)),lx⟩,zl⟩
  obtain ⟨c,G,cg⟩ := commonAxis hu jl kl pl js ks jk pj.symm pk.symm dp dq zero
    (fun z hz => vq z (mem_union_left _ hz)) nj many
  have eq := congrArg (valAt y) cg
  have zy : valAt y P = 0 := (hu.zero lines yy).mpr yx
  change valAt y (Q - MvPolynomial.C c * P) = _ at eq
  rw [map_sub,map_mul,zy,mul_zero,sub_zero,map_mul,(hu.mem pl yy).mpr yp,zero_mul] at eq
  obtain ⟨l,hl,yl⟩ := mem_biUnion.mp ((hu.zero (fun s hs => (h.cov y yy).2.1 s
    (mem_of_mem_erase hs)) yy).mp (show valAt y (lp u ((S y).erase g)) = 0 from eq))
  exact offSelf h yy (mem_of_mem_erase hl) yl


theorem share (h : Data X Z S) (other : Carrier X E)
    (xx : x ∈ X) (outside : x ∉ E.biUnion id)
    (six : W.card = 3)
    (one : ∀ i ∈ W, x ∉ i ∧ i ⊆ X ∧ (i ∩ (X \ E.biUnion id)).card = 1) :
    ∃ j ∈ W, ∃ k ∈ W, ∃ g ∈ W, j ≠ k ∧ j ≠ g ∧ k ≠ g ∧
      ∃ t ∈ S x, t ∉ E ∧ j ∪ k ⊆ ((S x).erase t).biUnion id := by
  have sub := other.cover h x (mem_sdiff.mpr ⟨xx,outside⟩)
  have ts : (S x \ E).card = 2 := by rw [card_sdiff_of_subset sub,other.five,(h.cov x xx).1]
  obtain ⟨t,s,ne,e⟩ := card_eq_two.mp ts
  have tm : t ∈ S x \ E := by rw [e];simp
  have sm : s ∈ S x \ E := by rw [e];simp
  obtain ⟨tx,te⟩ := mem_sdiff.mp tm
  obtain ⟨sx,se⟩ := mem_sdiff.mp sm
  let U := fun r => ((S x).erase r).biUnion id
  have slip {i r : F} (isub : i ⊆ X) (xi : x ∉ i) (re : r ∉ E)
      (bad : ¬ i ⊆ U r) :
      ∃ z ∈ i ∩ (X \ E.biUnion id), ∀ l ∈ S x, z ∈ l ↔ l = r := by
    obtain ⟨z,zi,miss⟩ := not_subset.mp bad
    have uniq (l) (lx : l ∈ S x) (zl : z ∈ l) : l = r :=
      Classical.byContradiction fun no => miss (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨no,lx⟩,zl⟩)
    have off : z ∉ E.biUnion id := by
      intro hz
      obtain ⟨l,le,zl⟩ := mem_biUnion.mp hz
      exact re (uniq _ (sub le) zl ▸ le)
    have hit : z ∈ (S x).biUnion id := by
      rw [(h.cov x xx).2.2]
      exact mem_erase.mpr ⟨fun e => xi (e ▸ zi),isub zi⟩
    obtain ⟨l,lx,zl⟩ := mem_biUnion.mp hit
    have zr : z ∈ r := uniq _ lx zl ▸ (show z ∈ l from zl)
    exact ⟨z,mem_inter.mpr ⟨zi,mem_sdiff.mpr ⟨isub zi,off⟩⟩,fun n nx =>
      ⟨uniq n nx,fun eq => eq.symm ▸ zr⟩⟩
  have choose (i) (iw : i ∈ W) : i ⊆ U t ∨ i ⊆ U s := by
    obtain ⟨xi,isub,limit⟩ := one i iw
    by_cases it : i ⊆ U t
    · exact .inl it
    right
    by_contra no
    obtain ⟨z,zm,zt⟩ := slip isub xi te it
    obtain ⟨y,ym,ys⟩ := slip isub xi se no
    have eq := card_le_one.mp limit.le z zm y ym
    exact ne ((ys t tx).mp (eq ▸ (zt t tx).mpr rfl))
  obtain ⟨j,k,g,jk,jg,kg,eq⟩ := card_eq_three.mp six
  have jw : j ∈ W := by rw [eq];simp
  have kw : k ∈ W := by rw [eq];simp
  have gw : g ∈ W := by rw [eq];simp
  rcases choose j jw with jt|js
  · rcases choose k kw with kt|ks
    · exact ⟨j,jw,k,kw,g,gw,jk,jg,kg,t,tx,te,union_subset jt kt⟩
    rcases choose g gw with gt|gs
    · exact ⟨j,jw,g,gw,k,kw,jg,jk,kg.symm,t,tx,te,union_subset jt gt⟩
    exact ⟨k,kw,g,gw,j,jw,kg,jk.symm,jg.symm,s,sx,se,union_subset ks gs⟩
  rcases choose k kw with kt|ks
  · rcases choose g gw with gt|gs
    · exact ⟨k,kw,g,gw,j,jw,kg,jk.symm,jg.symm,t,tx,te,union_subset kt gt⟩
    exact ⟨j,jw,g,gw,k,kw,jg,jk,kg.symm,s,sx,se,union_subset js gs⟩
  exact ⟨j,jw,k,kw,g,gw,jk,jg,kg,s,sx,se,union_subset js ks⟩



end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped
open Finset
open scoped Classical
variable {X Z a b m n p q g j k t l r : F} {R E T U W : D} {S : Point → D}
variable {u : F → Equation} {x y z : Point}

theorem widths (h : Data X Z S) (car : Carrier X R) (other : Carrier X E)
    (sep : Disjoint R E) (big : Z.card = 24)
    (mr : m ∈ R) (lim : (m ∩ E.biUnion id).card ≤ 4)
    {i : F} (ir : i ∈ R) :
    (i ∩ (X \ E.biUnion id)).card + 5 = i.card + (if i = m then 1 else 0) := by
  have point (q) (qr : q ∈ R) :
      (q ∩ E.biUnion id).card + (if q = m then 1 else 0) ≤ 5 := by
    by_cases qm : q = m
    · subst q
      rw [if_pos rfl]
      omega
    rw [if_neg qm,add_zero]
    exact other.cross_le (car.lines _ qr) (disjoint_left.mp sep qr)
  have sub : Z ⊆ R.biUnion (fun q => q ∩ E.biUnion id) := by
    intro w wz
    obtain ⟨q,qr,wq⟩ := mem_biUnion.mp (car.core h wz)
    exact mem_biUnion.mpr ⟨q,qr,mem_inter.mpr ⟨wq,other.core h wz⟩⟩
  have n := (card_le_card sub).trans card_biUnion_le
  rw [big] at n
  have upper := sum_le_sum point
  rw [sum_add_distrib,sum_ite_eq' _ m,if_pos mr,sum_const,smul_eq_mul,car.five] at upper
  have exactSum : ∑ q ∈ R, ((q ∩ E.biUnion id).card + (if q = m then 1 else 0)) =
      ∑ _q ∈ R, (5:ℕ) := by
    rw [sum_add_distrib,sum_ite_eq' _ m,if_pos mr,sum_const,smul_eq_mul,car.five]
    omega
  have eq := (sum_eq_sum_iff_of_le point).mp exactSum _ ir
  have seteq : i ∩ (X \ E.biUnion id) = i \ E.biUnion id := by
    ext w
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,(car.lines _ ir).sub p.1,p.2⟩⟩
  rw [seteq]
  have := card_sdiff_add_card_inter i (E.biUnion id)
  omega

theorem spare_idle (h : Data X Z S) (car : Carrier X R) (other : Carrier X E)
    (sep : Disjoint R E) (big : Z.card = 24)
    (mr : m ∈ R) (ms : m.card = 5) (lim : (m ∩ E.biUnion id).card ≤ 4)
    (pr : p ∈ R) (ps : p.card = 7)
    (dis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint i j)
    (low : ∀ i ∈ R, ¬ Peak X S i)
    (six : (R.filter fun i => i.card = 6).card = 3) :
    0 < (idle Z S R).card := by
  obtain ⟨u,hu⟩ := eqs_exist X
  have noPin : ¬ ∃ t, Pin X R S t m := by
    rintro ⟨t,w⟩
    exact low t w.lr ⟨w.ls,w.us⟩
  have off (i) (im : i ∈ m) := fiveAvoid h car mr ms noPin im
  by_contra! none
  have no (g) (gi : g ∈ idle Z S R) : False :=
    (Nat.not_lt.mpr none) (card_pos.mpr ⟨g,gi⟩)
  have ext {i : F} (ir : i ∈ R) := widths h car other sep big mr lim ir
  have outsideSize := ext mr
  rw [ms,if_pos rfl] at outsideSize
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (m ∩ (X \ E.biUnion id)).card by omega)
  obtain ⟨xm,xe⟩ := mem_inter.mp hx
  obtain ⟨xx,out⟩ := mem_sdiff.mp xe
  have avoid (t) (tx : t ∈ S x) : t ∉ R := disjoint_left.mp (off x xm) tx
  have one (i) (hi : i ∈ R.filter fun l => l.card = 6) :
      x ∉ i ∧ i ⊆ X ∧ (i ∩ (X \ E.biUnion id)).card = 1 := by
    obtain ⟨ir,si⟩ := mem_filter.mp hi
    have im : i ≠ m := fun e => by rw [e,ms] at si;contradiction
    have count := ext ir
    rw [si,if_neg im] at count
    exact ⟨disjoint_left.mp (dis _ mr _ ir im.symm) xm,(car.lines _ ir).sub,by omega⟩
  obtain ⟨j,hj,k,hk,g,hg,jk,jg,kg,t,tx,te,cov⟩ := share h other xx out six one
  obtain ⟨jr,js⟩ := mem_filter.mp hj
  obtain ⟨kr,ks⟩ := mem_filter.mp hk
  obtain ⟨gr,gs⟩ := mem_filter.mp hg
  have mem : 0 < (users Z S g).card :=
    Nat.pos_of_ne_zero fun e => no _ (mem_filter.mpr ⟨hg,e⟩)
  obtain ⟨y,hy⟩ := card_pos.mp mem
  obtain ⟨yz,gy⟩ := mem_filter.mp hy
  have gp := dis _ gr _ pr (fun e => by rw [e,ps] at gs;contradiction)
  have yp := six_seven_hit h car (car.core h yz) gr gs gy pr ps gp
  have xp := disjoint_left.mp (dis _ mr _ pr (fun e => by rw [e,ps] at ms;contradiction)) xm
  have yx : y ∈ ((S x).erase t).biUnion id := by
    obtain ⟨i,ie,yi⟩ := mem_biUnion.mp (other.core h yz)
    exact mem_biUnion.mpr ⟨i,mem_erase.mpr
      ⟨fun v => te (v ▸ ie),other.cover h x xe ie⟩,yi⟩
  exact obstruct h hu (car.lines _ jr) (car.lines _ kr) (car.lines _ pr)
    js ks ps (dis _ jr _ kr jk)
    (dis _ pr _ jr (fun e => by rw [e,js] at ps;contradiction))
    (dis _ pr _ kr (fun e => by rw [e,ks] at ps;contradiction))
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨dis _ gr _ jr jg.symm,dis _ gr _ kr kg.symm⟩,gp⟩)
    xx xp (h.sub yz) yp tx (fun e => avoid t tx (e ▸ pr)) (fun jx => avoid _ jx jr) gy cov yx

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped
open Finset
open scoped Classical
variable {X Z a b m n p q g j k t l c : F} {R E T U W : D} {S : Point → D}
variable {x y z : Point}

/-- An unused column with only four crossings incurs a definite cost even
when there is no missing intersection between the two carrier systems. -/
theorem columns_bill (h : Data X Z S) (car : Carrier X R) (other : Carrier X E)
    (sep : Disjoint R E) (big : Z.card = 24)
    (common : R.biUnion id ∩ E.biUnion id ⊆ Z)
    (br : b ∈ R) (lim : (b ∩ E.biUnion id).card ≤ 4)
    (none : ∀ x ∈ Z, b ∉ S x)
    (low : ∀ i ∈ R, ¬ Peak X S i) :
    172059 ≤ ∑ l ∈ R, price X Z S l := by
  by_cases some5 : ∃ m ∈ R, m.card = 5
  case neg =>
    have no (i) (ir : i ∈ R) : i.card ≠ 5 ∧ ¬ Peak X S i :=
      ⟨fun eq => some5 ⟨i,ir,eq⟩,low i ir⟩
    exact le_trans (by decide : 172059 ≤ 176040)
      ((car.no_peak_bill h b br none no).trans (sum_le_sum fun _ _ => old))
  obtain ⟨m,mr,ms⟩ := some5
  have noPin : ¬ ∃ t, Pin X R S t m := by
    rintro ⟨t,w⟩
    exact low t w.lr ⟨w.ls,w.us⟩
  by_cases overlap : 31 ≤ ∑ q ∈ R, q.card
  · exact le_trans (by decide : 172059 ≤ 176040)
      ((overlapCost h car mr ms noPin overlap).trans (sum_le_sum fun _ _ => old))
  by_cases two : 2 ≤ (R.filter fun l => l.card = 5).card
  · exact (show 172059 ≤ 176136 by decide).trans (twins h car other common two)
  have five : R.filter (fun l => l.card = 5) = {m} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mr,ms⟩))
      (by rw [card_singleton];omega)).symm
  have lengthR := length h car
  have minR : 30 ≤ ∑ q ∈ R, q.card := by rw [← car.thirty];exact card_biUnion_le
  have cnt := counts h car
  rw [five,card_singleton] at cnt lengthR
  have six : (R.filter fun q => q.card = 6).card = 3 := by omega
  obtain ⟨p,seven⟩ := card_eq_one.mp (show (R.filter fun q => q.card = 7).card = 1 by omega)
  have ep : p ∈ R.filter fun q => q.card = 7 := by rw [seven];simp
  obtain ⟨pr,ps⟩ := mem_filter.mp ep
  have dis (i) (ir : i ∈ R) (j) (jr : j ∈ R) (ij : i ≠ j) :=
    disjointOfSum car (by omega) ir jr ij.symm
  have b0 : (users Z S b).card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr none)
  have min5 := floorFive h car mr ms
  have min6 := idleCost h car
  have min7 := basic h car pr ps (low p pr)
  rw [six] at min6
  rw [divvy h car,five,seven,sum_singleton,sum_singleton]
  by_cases bs : b.card = 7
  · have bp : b ∈ R.filter fun q => q.card = 7 := mem_filter.mpr ⟨br,bs⟩
    rw [seven,mem_singleton] at bp
    have high := noCore h car pr ps (low p pr) (bp ▸ b0)
    omega
  have pos : 0 < (idle Z S R).card := by
    by_cases bs5 : b.card = 5
    · exact spare_idle h car other sep big br bs5 lim pr ps dis low six
    have sz : b.card = 6 := by
      have lo := (car.priv h br).trans (card_le_card sdiff_subset)
      have hi := h.cap _ (car.lines _ br)
      omega
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨br,sz⟩,b0⟩⟩
  omega

theorem rows_bill (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1)
    (low : ∀ i ∈ R, ¬ Peak X S i) :
    180429 ≤ ∑ q ∈ R, price X Z S q := by
  refine le_trans ?_ (sum_le_sum fun _ _ => old)
  rcases pair_alternatives h d e sep big zz ad cd ne za zc single with
    ⟨_,_,p,hp⟩|⟨sa,sc⟩|⟨sz,priv⟩
  · rcases hp with v|v
    · exact (low a ad ⟨v.ls,v.us⟩).elim
    exact (low c cd ⟨v.ls,v.us⟩).elim
  · obtain ⟨p,pr,ps,free,all6⟩ := unique_seven h d e sep big zz eq apart ad cd ne za zc be zb off single sa sc
    have g : Dense X Z R T S a b c p z :=
      ⟨⟨h,d,e,sep,big,ad,cd,ne,zz,za,zc,sa,sc,pr,ps,free,all6,single⟩,eq,apart,be,zb,off⟩
    exact (show 180429 ≤ 185919 by decide).trans (g.expensive low)
  have la := repeat_min h d ad cd ne za zc
  have lc := repeat_min h d cd ad ne.symm zc za
  by_cases sa : a.card = 7
  · exact mixed_bill h d e sep big zz ad cd ne za zc sa (by omega) priv low
  refine mixed_bill h d e sep big zz cd ad ne.symm zc za (by omega) (by omega) ?_ low
  intro q hq
  obtain ⟨qa,hq'⟩ := mem_erase.mp hq
  obtain ⟨qc,qr⟩ := mem_erase.mp hq'
  exact priv _ (mem_erase.mpr ⟨qc,mem_erase.mpr ⟨qa,qr⟩⟩)

/-- One of the two families must itself carry an eleven-user seven.
The earlier existence of an unspecified peak is unnecessary here. -/
theorem repeated_peak (h : Data X Z S) (d : Carrier X R) (e : Carrier X T)
    (sep : Disjoint R T) (big : Z.card = 24) (zz : z ∈ Z)
    (eq : Z = R.biUnion id ∩ T.biUnion id)
    (apart : Disjoint (X \ R.biUnion id) (X \ T.biUnion id))
    (ad : a ∈ R) (cd : c ∈ R) (ne : a ≠ c) (za : z ∈ a) (zc : z ∈ c)
    (be : b ∈ T) (zb : z ∈ b) (off : ∀ y ∈ Z.erase z, b ∉ S y)
    (single : ∀ i ∈ Z.erase z, ((S i).filter (fun q => z ∈ q)).card = 1) :
    (∃ p m, Pin X R S p m) ∨ (∃ p m, Pin X T S p m) := by
  by_contra neg
  have rows (i) (ir : i ∈ R) (peak : Peak X S i) :=
    neg (.inl ⟨i,pin_exists h d ir peak.1 peak.2⟩)
  have cols (i) (it : i ∈ T) (peak : Peak X S i) :=
    neg (.inr ⟨i,pin_exists h e it peak.1 peak.2⟩)
  have b4 := double_cross d (e.lines _ be) (disjoint_left.mp sep.symm be) ad cd ne za zc zb
  have none (x) (xz : x ∈ Z) : b ∉ S x := by
    by_cases same : x = z
    · exact fun bx => offSelf h (h.sub xz) bx (same.symm ▸ zb)
    exact off _ (mem_erase.mpr ⟨same,xz⟩)
  have common : T.biUnion id ∩ R.biUnion id ⊆ Z := by rw [inter_comm,← eq]
  have cost1 := rows_bill h d e sep big zz eq apart ad cd ne za zc be zb off single rows
  have cost2 := columns_bill h e d sep.symm big common be b4 none cols
  have budget := cappedBudget h big d e sep apart
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped
open Finset
open scoped Classical

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
    let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
    ∀ u : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ, (∀ l, line l →
      ((u l).1 ≠ 0 ∨ (u l).2.1 ≠ 0) ∧ l = X.filter (hit (u l))) →
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ F : Finset (Finset (ℝ × ℝ)), (∀ l ∈ F, line l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25) →
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 2 →
    (∀ F, F ∈ G ↔ (∀ l ∈ F, line l) ∧ F.card = 5 ∧ (F.biUnion id).card = 30) →
    (∀ F ∈ G, IsGC 2 (X \ F.biUnion id)) →
    ∀ D ∈ G, ∀ E ∈ G, D ≠ E → Disjoint D E → Disjoint (X \ D.biUnion id) (X \ E.biUnion id) →
    let Z := D.biUnion id ∩ E.biUnion id
    Z.card = 24 → ∀ a ∈ D, ∀ b ∈ E,
    ∀ c ∈ D, c ≠ a → ∀ z ∈ a, z ∈ c → z ∈ b →
    (∀ x ∈ Z.erase z, ∀ S, cov x S → b ∉ S ∧ (S.filter fun t => z ∈ t).card = 1) →
    (∀ x ∈ Z.erase z, ∀ S, cov x S →
      let Y := fun l => Z.erase x \ (S.erase l).biUnion id
      let n := ∑ l ∈ S, min 2 (Y l).card
      (∀ l ∈ S, 1 ≤ (Y l).card) ∧ 11 ≤ n ∧ (x ∉ a → x ∉ c → x ∉ b → 12 ≤ n)) →
    (∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
    (∃ m ∈ D ∪ E, m.card = 5 ∨
      (m.card = 7 ∧ (X.filter fun x => m ∈ S x).card = 11)) ∧
    ∃ l, line l ∧ l.card = 7 ∧
      let U := X.filter fun x => l ∈ S x
      let B := U.filter fun x => x ∈ D.biUnion id ∩ E.biUnion id ∧
        ∃ T ⊆ S x, l ∈ T ∧ T.card = 6 ∧ (T.biUnion id).card = 33
      (U.card = 9 ∧ B.card ≤ 6) ∨ (U.card = 11 ∧ B.card ≤ 3)) →
    (∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
    ∃ l, line l ∧ l.card = 7 ∧ (X.filter fun x => l ∈ S x).card = 11) → False

theorem three_from_flat {X : F}
    (cap: ∀ l, IsLine X l → l.card ≤ 7)
    (flat: ∀ a b c, IsLine X a → IsLine X b → IsLine X c → a.card = 7 → b.card = 7 →
      c.card = 7 → Disjoint a b → Disjoint a c → ¬Disjoint b c)
    (W: D) (ln: ∀ l ∈ W, IsLine X l) (size: W.card = 3) :
    (W.biUnion id).card ≤ 20 := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp size
  have la := ln a (by simp)
  have lb := ln b (by simp)
  have lc := ln c (by simp)
  have ca := cap a la
  have cb := cap b lb
  have cc := cap c lc
  simp only [biUnion_insert,singleton_biUnion,id_eq]
  by_contra! big
  have ab := card_union_add_card_inter a (b ∪ c)
  have bc := card_union_add_card_inter b c
  have da: Disjoint a (b ∪ c) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have db: Disjoint b c := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact flat a b c la lb lc (by omega) (by omega) (by omega)
    (da.mono_right subset_union_left) (da.mono_right subset_union_right) db



def NoPin : Prop :=
  ∀ X Z S R p m, Data X Z S → Carrier X R → Pin X R S p m → False

theorem close (exclusion : NoPin) : H2 := by
  intro X gc hit line cov _u _hu cap flat four G size full _gc2 D hd E he ne sep apart Z big a ha b hb c hc ca z za zc zb unique _priv _narrow _peak
  choose! S cs using fun x (hx : x ∈ X) => obtain_cover gc hx
  obtain ⟨ld,sd,nd⟩ := (full D).mp hd
  obtain ⟨le,se,ne'⟩ := (full E).mp he
  have d: Carrier X D := ⟨ld,sd,nd⟩
  have e: Carrier X E := ⟨le,se,ne'⟩
  have sub: Z ⊆ X := inter_subset_left.trans d.sub
  have pair: ({D,E}: Finset (Finset (Finset Point))) = G :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hd,he]) (by simp [size,ne])
  have common (W: Finset (Finset Point)) (lines: ∀ l ∈ W, IsLine X l) (sz: W.card = 5) (cover: (W.biUnion id).card = 30) :
      Z ⊆ W.biUnion id := by
    have mem := (full W).mpr ⟨lines,sz,cover⟩
    rw [← pair,mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact inter_subset_left
    · exact inter_subset_right
  have h: ClusterCharge.Data X Z S :=
    ⟨gc,cap,three_from_flat cap flat,four,sub,cs,common⟩
  have zz : z ∈ Z := mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,ha,za⟩,mem_biUnion.mpr ⟨b,hb,zb⟩⟩
  have cond (y) (hy : y ∈ Z.erase z) := unique y hy (S y) (cs y (sub (mem_of_mem_erase hy)))
  rcases repeated_peak h d e sep big zz rfl apart ha hc ca.symm za zc hb zb
      (fun y hy => (cond y hy).1) (fun y hy => (cond y hy).2) with
      ⟨p,m,pin⟩|⟨p,m,pin⟩
  · exact exclusion _ _ _ _ _ _ h d pin
  exact exclusion _ _ _ _ _ _ h e pin

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped



open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.ClusterCharge OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro X Z gc hit line cov pin cap three four S covers D E ld sd nd le se ne' zeq big sep apart a ha c hc ac b hb z zz za zc zb cond common
  have sub : Z ⊆ X := zeq.symm ▸ inter_subset_left.trans (biUnion_subset.mpr fun _ hl => by
    obtain ⟨u, _, rfl⟩ := ld _ hl; exact filter_subset _ _)
  have h : Data X Z S := ⟨gc, cap, three, four, sub, covers, common⟩
  have d : Carrier X D := ⟨ld, sd, nd⟩
  have e : Carrier X E := ⟨le, se, ne'⟩
  rcases OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Capped.repeated_peak h d e sep big zz zeq apart ha hc ac za zc hb zb
      (fun y hy => (cond y hy).1) (fun y hy => (cond y hy).2) with
    ⟨p, m, hp⟩ | ⟨p, m, hp⟩
  · exact Or.inl ⟨p, m, hp.lr, hp.ls, hp.us, hp.qr, hp.ql, hp.complement, hp.privateSize, hp.privateEq, hp.other⟩
  · exact Or.inr ⟨p, m, hp.lr, hp.ls, hp.us, hp.qr, hp.ql, hp.complement, hp.privateSize, hp.privateEq, hp.other⟩
