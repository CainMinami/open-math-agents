import OMAStatements.S_mo_330105_c2
import Mathlib

/-!
Proof of mo-330105-c2. Source of the argument: the SBI sequence argument of Beckmann and of Weibel and Geller, as
recorded by B. Keller, On the cyclic homology of ringed spaces and schemes, section 1.4,
https://arxiv.org/abs/math/9802007 (question: https://mathoverflow.net/questions/330105).

Let `T` be the cone of `ℤ[X] ⟶ ℤ[Y]` in the derived category. A morphism induces isomorphisms on `ℍ^n(-, L)` for all
`n` iff `Hom(T, L[n]) = 0` for all `n`. The short exact sequence `0 ⟶ C ⟶ CC ⟶ CC[2] ⟶ 0` gives a distinguished
triangle, so if `Hom(T, C[n]) = 0` for all `n` then `Hom(T, CC[n])` embeds into `Hom(T, CC[n+2])`, and it vanishes as
soon as it vanishes for large `n`. For schemes of cohomological dimension at most `d`, `ℍ^n(X, CC) = 0` for `n > d`:
a class is a map of complexes `ℤ[X] ⟶ L'` with `L'` quasi-isomorphic to `CC[n]`, hence exact in degrees `> -n`; it
factors through the brutal truncation of `L'` in degrees `≥ -n`, which is a sheaf placed in degree `-n`.
-/

open CategoryTheory Limits AlgebraicGeometry TensorProduct Opposite Pretriangulated

universe w u v

namespace OMA.S_mo_330105_c2

namespace MixedComplex
variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [HasCoproductsOfShape ℕ 𝒜] (M : MixedComplex 𝒜)

lemma ι_tot_d (i j : ℤ) (p : ℕ) :
    M.ι i p ≫ M.totd i j = M.K.d _ _ ≫ M.ι j p + M.totB i j p := by
  simp only [totd, Sigma.ι_desc]
lemma ι_tot_d_assoc (i j : ℤ) (p : ℕ) {Z : 𝒜} (h : M.totX j ⟶ Z) :
    M.ι i p ≫ M.totd i j ≫ h = (M.K.d _ _ ≫ M.ι j p + M.totB i j p) ≫ h := by
  rw [← Category.assoc, ι_tot_d]

/-- The inclusion of the summand `p = 0`. -/
noncomputable def incl : M.K ⟶ M.tot where
  f i := (M.K.XIsoOfEq (by simp)).hom ≫ M.ι i 0
  comm' i j h := by
    change ((M.K.XIsoOfEq _).hom ≫ M.ι i 0) ≫ M.totd i j = _
    rw [Category.assoc, ι_tot_d]
    simp only [totB, add_zero]
    rw [HomologicalComplex.XIsoOfEq_hom_comp_d_assoc]
    change _ = M.K.d i j ≫ (M.K.XIsoOfEq _).hom ≫ M.ι j 0
    rw [HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]

omit [HasCoproductsOfShape ℕ 𝒜] in
lemma B_cast {i j i' j' : ℤ} (hi : i = i') (hj : j = j') :
    M.B i j ≫ (M.K.XIsoOfEq hj).hom = (M.K.XIsoOfEq hi).hom ≫ M.B i' j' := by
  subst hi hj; simp

/-- Scomp -/
noncomputable def Sc (i : ℤ) : ∀ p : ℕ, M.K.X (i + 2 * (p : ℤ)) ⟶ M.totX (i + 2)
  | 0 => 0
  | q + 1 => (M.K.XIsoOfEq (by push_cast; ring)).hom ≫ M.ι (i + 2) q
/-- Sf -/
noncomputable def Sf (i : ℤ) : M.totX i ⟶ M.totX (i + 2) := Sigma.desc (M.Sc i)
lemma ι_Sf (i : ℤ) (p : ℕ) : M.ι i p ≫ M.Sf i = M.Sc i p := by
  simp only [Sf, Sigma.ι_desc]
lemma ι_Sf_assoc (i : ℤ) (p : ℕ) {Z : 𝒜} (h : M.totX (i + 2) ⟶ Z) :
    M.ι i p ≫ M.Sf i ≫ h = M.Sc i p ≫ h := by
  rw [← Category.assoc, ι_Sf]
/-- S -/
noncomputable def S : M.tot ⟶ (M.tot)⟦(2 : ℤ)⟧ where
  f i := M.Sf i
  comm' i j h := by
    have h : i + 1 = j := h
    have e : ((M.tot)⟦(2 : ℤ)⟧).d i j = M.tot.d (i + 2) (j + 2) := by
      rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_even 2 (by decide), one_smul]
    rw [e]
    apply Sigma.hom_ext
    rintro (_ | _ | q)
    · change M.ι i 0 ≫ M.Sf i ≫ M.totd _ _ = M.ι i 0 ≫ M.totd _ _ ≫ M.Sf j
      rw [ι_Sf_assoc, ι_tot_d_assoc]
      simp [totB, Sc, ι_Sf]
    · change M.ι i (0 + 1) ≫ M.Sf i ≫ M.totd _ _ = M.ι i (0 + 1) ≫ M.totd _ _ ≫ M.Sf j
      rw [ι_Sf_assoc, ι_tot_d_assoc]
      simp only [Sc, Category.assoc, ι_tot_d, totB, Preadditive.add_comp, ι_Sf, comp_zero, add_zero]
      rw [HomologicalComplex.XIsoOfEq_hom_comp_d_assoc, HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]
    · change M.ι i (q + 1 + 1) ≫ M.Sf i ≫ M.totd _ _ = M.ι i (q + 1 + 1) ≫ M.totd _ _ ≫ M.Sf j
      rw [ι_Sf_assoc, ι_tot_d_assoc]
      simp only [Sc, Category.assoc, ι_tot_d, totB, Preadditive.add_comp, ι_Sf, Preadditive.comp_add]
      rw [HomologicalComplex.XIsoOfEq_hom_comp_d_assoc, HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]
      congr 1
      rw [← Category.assoc, ← Category.assoc, B_cast]

omit [HasCoproductsOfShape ℕ 𝒜] in
lemma XIso_hom_trans {i j l : ℤ} (h : i = j) (h' : j = l) :
    (M.K.XIsoOfEq h).hom ≫ (M.K.XIsoOfEq h').hom = (M.K.XIsoOfEq (h.trans h')).hom := by
  subst h h'; simp
omit [HasCoproductsOfShape ℕ 𝒜] in
lemma XIso_hom_trans_assoc {i j l : ℤ} (h : i = j) (h' : j = l) {Z : 𝒜} (f : M.K.X l ⟶ Z) :
    (M.K.XIsoOfEq h).hom ≫ (M.K.XIsoOfEq h').hom ≫ f = (M.K.XIsoOfEq (h.trans h')).hom ≫ f := by
  subst h h'; simp
omit [HasCoproductsOfShape ℕ 𝒜] in
lemma XIso_self {i : ℤ} (h : i = i) : (M.K.XIsoOfEq h).hom = 𝟙 _ := by simp

/-- rc -/
noncomputable def rc (i : ℤ) : ∀ p : ℕ, M.K.X (i + 2 * (p : ℤ)) ⟶ M.K.X i
  | 0 => (M.K.XIsoOfEq (by simp)).hom
  | _ + 1 => 0
/-- rf -/
noncomputable def rf (i : ℤ) : M.totX i ⟶ M.K.X i := Sigma.desc (M.rc i)
lemma ι_rf (i : ℤ) (p : ℕ) : M.ι i p ≫ M.rf i = M.rc i p := by
  simp only [rf, Sigma.ι_desc]
lemma ι_rf_assoc (i : ℤ) (p : ℕ) {Z : 𝒜} (h : M.K.X i ⟶ Z) :
    M.ι i p ≫ M.rf i ≫ h = M.rc i p ≫ h := by
  rw [← Category.assoc, ι_rf]
/-- sf -/
noncomputable def sf (i : ℤ) : M.totX (i + 2) ⟶ M.totX i :=
  Sigma.desc (fun p => (M.K.XIsoOfEq (by push_cast; ring)).hom ≫ M.ι i (p + 1))
lemma ι_sf (i : ℤ) (p : ℕ) : M.ι (i + 2) p ≫ M.sf i =
    (M.K.XIsoOfEq (by push_cast; ring)).hom ≫ M.ι i (p + 1) := by
  simp only [sf, Sigma.ι_desc]
lemma ι_sf_assoc (i : ℤ) (p : ℕ) {Z : 𝒜} (h : M.totX i ⟶ Z) : M.ι (i + 2) p ≫ M.sf i ≫ h =
    (M.K.XIsoOfEq (by push_cast; ring)).hom ≫ M.ι i (p + 1) ≫ h := by
  rw [← Category.assoc, ι_sf, Category.assoc]

lemma incl_S : M.incl ≫ M.S = 0 := by
  ext i
  change ((M.K.XIsoOfEq _).hom ≫ M.ι i 0) ≫ M.Sf i = 0
  rw [Category.assoc, ι_Sf]; simp [Sc]

/-- sc -/
noncomputable def splitting (i : ℤ) : (ShortComplex.mk (M.incl.f i) (M.S.f i) (by
    rw [← HomologicalComplex.comp_f, incl_S]; rfl)).Splitting where
  r := M.rf i
  s := M.sf i
  f_r := by
    change ((M.K.XIsoOfEq _).hom ≫ M.ι i 0) ≫ M.rf i = 𝟙 _
    rw [Category.assoc, ι_rf, rc, XIso_hom_trans, XIso_self]
  s_g := by
    change M.sf i ≫ M.Sf i = 𝟙 (M.totX (i + 2))
    apply Sigma.hom_ext
    intro q
    change M.ι _ _ ≫ _ = M.ι _ _ ≫ _
    rw [ι_sf_assoc, ι_Sf, Sc, XIso_hom_trans_assoc, XIso_self, Category.id_comp, Category.comp_id]
  id := by
    change M.rf i ≫ ((M.K.XIsoOfEq _).hom ≫ M.ι i 0) + M.Sf i ≫ M.sf i = 𝟙 (M.totX i)
    apply Sigma.hom_ext
    rintro (_ | q)
    · change M.ι _ _ ≫ _ = M.ι _ _ ≫ _
      rw [Preadditive.comp_add, ι_rf_assoc, ι_Sf_assoc, rc, Sc, XIso_hom_trans_assoc, XIso_self]
      simp
    · change M.ι _ _ ≫ _ = M.ι _ _ ≫ _
      rw [Preadditive.comp_add, ι_rf_assoc, ι_Sf_assoc, rc, Sc, Category.assoc, ι_sf,
        XIso_hom_trans_assoc, XIso_self]
      simp

end MixedComplex
namespace MixedComplex
variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [HasCoproductsOfShape ℕ 𝒜] (M : MixedComplex 𝒜)
lemma shortExact : (ShortComplex.mk M.incl M.S M.incl_S).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i => (M.splitting i).shortExact)
end MixedComplex
section tri
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

theorem cone_zero {A A' T : D} {φ : A ⟶ A'} {π : A' ⟶ T} {δ : T ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk φ π δ ∈ distTriang D) (L : D) (m : ℤ)
    (h1 : ∀ x : A' ⟶ L⟦m + 1⟧, φ ≫ x = 0 → x = 0)
    (h2 : ∀ y : A ⟶ L⟦m⟧, ∃ x : A' ⟶ L⟦m⟧, φ ≫ x = y) (t : T ⟶ L⟦m + 1⟧) : t = 0 := by
  have hπ : π ≫ t = 0 := h1 _ (by
    have : φ ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [← Category.assoc, this, zero_comp])
  obtain ⟨c, hc⟩ : ∃ c : A⟦(1 : ℤ)⟧ ⟶ _, t = δ ≫ c := Triangle.yoneda_exact₃ _ hT t hπ
  let e : (L⟦m⟧)⟦(1 : ℤ)⟧ ≅ L⟦m + 1⟧ := ((shiftFunctorAdd' D m 1 (m + 1) rfl).app L).symm
  obtain ⟨y, hy⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (c ≫ e.inv)
  obtain ⟨x, hx⟩ := h2 y
  have h31 : δ ≫ φ⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have : c = φ⟦(1 : ℤ)⟧' ≫ x⟦(1 : ℤ)⟧' ≫ e.hom := by
    rw [← Category.assoc, ← Functor.map_comp, hx, hy, Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [hc, this, ← Category.assoc, h31, zero_comp]

theorem bij_of_zero {A A' T : D} {φ : A ⟶ A'} {π : A' ⟶ T} {δ : T ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk φ π δ ∈ distTriang D) (L : D) (h : ∀ (m : ℤ) (t : T ⟶ L⟦m⟧), t = 0) (m : ℤ) :
    Function.Bijective (fun x : A' ⟶ L⟦m⟧ => φ ≫ x) := by
  constructor
  · intro x y hxy
    have : φ ≫ (x - y) = 0 := by rw [Preadditive.comp_sub]; exact sub_eq_zero.2 hxy
    obtain ⟨c, hc⟩ : ∃ c : T ⟶ _, x - y = π ≫ c := Triangle.yoneda_exact₂ _ hT (x - y) this
    rw [h m c, comp_zero] at hc
    exact sub_eq_zero.1 hc
  · intro y
    let e : (L⟦m⟧)⟦(1 : ℤ)⟧ ≅ L⟦m + 1⟧ := ((shiftFunctorAdd' D m 1 (m + 1) rfl).app L).symm
    have h0 : δ ≫ y⟦(1 : ℤ)⟧' = 0 := by
      have := h (m + 1) (δ ≫ y⟦(1 : ℤ)⟧' ≫ e.hom)
      rw [← Category.assoc] at this
      rw [← cancel_mono e.hom, this, zero_comp]
    obtain ⟨c, hc⟩ : ∃ c : A'⟦(1 : ℤ)⟧ ⟶ _, y⟦(1 : ℤ)⟧' = (-φ⟦(1 : ℤ)⟧') ≫ c :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (y⟦(1 : ℤ)⟧') h0
    obtain ⟨x, hx⟩ := (shiftFunctor D (1 : ℤ)).map_surjective c
    refine ⟨-x, (shiftFunctor D (1 : ℤ)).map_injective ?_⟩
    rw [hc, ← hx]
    simp

/-- descending -/
theorem SBI_down {K C T : D} {i : K ⟶ C} {S : C ⟶ C⟦(2 : ℤ)⟧} {β : C⟦(2 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i S β ∈ distTriang D) (hK : ∀ (m : ℤ) (t : T ⟶ K⟦m⟧), t = 0)
    (N : ℤ) (hN : ∀ m ≥ N, ∀ t : T ⟶ C⟦m⟧, t = 0) : ∀ (m : ℤ) (t : T ⟶ C⟦m⟧), t = 0 := by
  have step : ∀ m : ℤ, (∀ t : T ⟶ C⟦m + 2⟧, t = 0) → ∀ t : T ⟶ C⟦m⟧, t = 0 := by
    intro m h t
    have hm := Triangle.shift_distinguished _ hT m
    let e : (C⟦(2 : ℤ)⟧)⟦m⟧ ≅ C⟦m + 2⟧ := ((shiftFunctorAdd' D 2 m (m + 2) (add_comm _ _)).app C).symm
    have h0 : t ≫ S⟦m⟧' = 0 := by
      have := h (t ≫ S⟦m⟧' ≫ e.hom)
      rw [← Category.assoc] at this
      rw [← cancel_mono e.hom, this, zero_comp]
    obtain ⟨c, hc⟩ : ∃ c : T ⟶ K⟦m⟧, t = c ≫ (m.negOnePow • i⟦m⟧') := Triangle.coyoneda_exact₂ _ hm t (by
      change t ≫ (m.negOnePow • S⟦m⟧') = 0
      rw [Linear.comp_units_smul, h0, smul_zero])
    have : c = 0 := hK m c
    rw [hc, this, zero_comp]
  have all : ∀ (r : ℕ) (m : ℤ), N ≤ m + 2 * r → ∀ t : T ⟶ C⟦m⟧, t = 0 := by
    intro r
    induction r with
    | zero => intro m hm; exact hN m (by simpa using hm)
    | succ r ih => intro m hm; exact step m (ih (m + 2) (by push_cast at hm; omega))
  intro m
  exact all (N - m).toNat m (by omega)

theorem SBI_up {K C T : D} {i : K ⟶ C} {S : C ⟶ C⟦(2 : ℤ)⟧} {β : C⟦(2 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i S β ∈ distTriang D) (hC : ∀ (m : ℤ) (t : T ⟶ C⟦m⟧), t = 0) :
    ∀ (m : ℤ) (t : T ⟶ K⟦m⟧), t = 0 := by
  intro m t
  have hm := Triangle.shift_distinguished _ hT (m - 1)
  let e : (K⟦m - 1⟧)⟦(1 : ℤ)⟧ ≅ K⟦m⟧ := ((shiftFunctorAdd' D (m - 1) 1 m (by omega)).app K).symm
  let e' : (C⟦m - 1⟧)⟦(1 : ℤ)⟧ ≅ C⟦m⟧ := ((shiftFunctorAdd' D (m - 1) 1 m (by omega)).app C).symm
  let e'' : (C⟦(2 : ℤ)⟧)⟦m - 1⟧ ≅ C⟦m + 1⟧ := ((shiftFunctorAdd' D 2 (m - 1) (m + 1) (by omega)).app C).symm
  have h1 : (t ≫ e.inv) ≫ ((m - 1).negOnePow • i⟦m - 1⟧')⟦(1 : ℤ)⟧' = 0 := by
    have := hC m (((t ≫ e.inv) ≫ ((m - 1).negOnePow • i⟦m - 1⟧')⟦(1 : ℤ)⟧') ≫ e'.hom)
    rw [← cancel_mono e'.hom, zero_comp]
    exact this
  obtain ⟨c, hc⟩ : ∃ c : T ⟶ (C⟦(2 : ℤ)⟧)⟦m - 1⟧, t ≫ e.inv = c ≫
      ((Triangle.shiftFunctor D (m - 1)).obj (Triangle.mk i S β)).mor₃ :=
    Triangle.coyoneda_exact₁ _ hm (t ≫ e.inv) h1
  have h0 : c = 0 := by
    have := hC (m + 1) (c ≫ e''.hom)
    rw [← cancel_mono e''.hom, zero_comp]
    exact this
  rw [h0] at hc
  rw [← cancel_mono e.inv, zero_comp]
  exact hc.trans zero_comp
end tri

section van
variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]
open DerivedCategory

open HomologicalComplex ComplexShape
open scoped Classical in
/-- sigma -/
noncomputable def sig (L : CochainComplex 𝒜 ℤ) (a : ℤ) : CochainComplex 𝒜 ℤ :=
  (L.restriction (embeddingUpIntGE a)).extend (embeddingUpIntGE a)
/-- iso -/
noncomputable def sigIso (L : CochainComplex 𝒜 ℤ) (a : ℤ) {i : ℤ} {n : ℕ}
    (h : (embeddingUpIntGE a).f n = i) : (sig L a).X i ≅ L.X i :=
  (L.restriction (embeddingUpIntGE a)).extendXIso _ h ≪≫ L.restrictionXIso _ h

lemma sigIso_d (L : CochainComplex 𝒜 ℤ) (a : ℤ) {i j : ℤ} {n m : ℕ}
    (h : (embeddingUpIntGE a).f n = i) (h' : (embeddingUpIntGE a).f m = j) :
    (sigIso L a h).hom ≫ L.d i j = (sig L a).d i j ≫ (sigIso L a h').hom := by
  have h1 := (L.restriction (embeddingUpIntGE a)).extend_d_eq (e := embeddingUpIntGE a) h h'
  have h2 := L.restriction_d_eq (e := embeddingUpIntGE a) h h'
  simp only [sig, sigIso, Iso.trans_hom, Category.assoc, h1, h2, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Category.comp_id]

open scoped Classical in
/-- incl -/
noncomputable def sigι (L : CochainComplex 𝒜 ℤ) (a : ℤ) : sig L a ⟶ L where
  f i := if h : ∃ n, (embeddingUpIntGE a).f n = i then (sigIso L a h.choose_spec).hom else 0
  comm' i j hij := by
    have hij : i + 1 = j := hij
    by_cases h : ∃ n, (embeddingUpIntGE a).f n = i
    · have h' : ∃ n, (embeddingUpIntGE a).f n = j := by
        obtain ⟨n, hn⟩ := h
        refine ⟨n + 1, ?_⟩
        simp only [embeddingUpIntGE_f] at hn ⊢
        push_cast; omega
      rw [dif_pos h, dif_pos h', sigIso_d]
    · apply IsZero.eq_of_src
      exact isZero_extend_X _ _ _ (fun n hn => h ⟨n, hn⟩)

lemma sigι_f (L : CochainComplex 𝒜 ℤ) (a : ℤ) {i : ℤ} {n : ℕ}
    (h : (embeddingUpIntGE a).f n = i) : (sigι L a).f i = (sigIso L a h).hom := by
  have h' : ∃ n, (embeddingUpIntGE a).f n = i := ⟨n, h⟩
  have : h'.choose = n := (embeddingUpIntGE a).injective_f (h'.choose_spec.trans h.symm)
  simp only [sigι, dif_pos h']
  congr

lemma sig_exact (L : CochainComplex 𝒜 ℤ) (a : ℤ) {i : ℤ} (hi : a < i) (hL : L.ExactAt i) :
    (sig L a).ExactAt i := by
  have h (j : ℤ) (hj : a ≤ j) : (embeddingUpIntGE a).f (j - a).toNat = j := by
    simp only [embeddingUpIntGE_f]; omega
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)] at hL ⊢
  refine (ShortComplex.exact_iff_of_iso ?_).2 hL
  exact ShortComplex.isoMk (sigIso L a (h (i - 1) (by omega))) (sigIso L a (h i (by omega)))
    (sigIso L a (h (i + 1) (by omega))) (sigIso_d _ _ _ _) (sigIso_d _ _ _ _)

theorem vanish (P : 𝒜) (d : ℕ)
    (h : ∀ (F : 𝒜) (i : ℤ), (d : ℤ) < i → ∀ t : (singleFunctor 𝒜 0).obj P ⟶ ((singleFunctor 𝒜 0).obj F)⟦i⟧, t = 0)
    (L : CochainComplex 𝒜 ℤ) (hL : ∀ i : ℤ, 0 < i → IsZero (L.X i)) (n : ℤ) (hn : (d : ℤ) < n)
    (t : (singleFunctor 𝒜 0).obj P ⟶ (Q.obj L)⟦n⟧) : t = 0 := by
  let e := (Q.commShiftIso n).app L
  obtain ⟨L', g, s, hs, ht⟩ := left_fac (X := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj P) (Y := L⟦n⟧) (t ≫ e.inv)
  have hLE : (L⟦n⟧).IsStrictlyLE (-n) := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact hL (i + n) (by omega)
  have hLE' : (Q.obj L').IsLE (-n) :=
    TStructure.t.isLE_of_iso (asIso (Q.map s)) (-n)
  rw [isLE_Q_obj_iff] at hLE'
  have h0 : (embeddingUpIntGE (-n)).f n.toNat = 0 := by
    simp only [embeddingUpIntGE_f]; omega
  have h1 : (embeddingUpIntGE (-n)).f (n.toNat + 1) = 1 := by
    simp only [embeddingUpIntGE_f]; push_cast; omega
  let g' : (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj P ⟶ sig L' (-n) :=
    mkHomFromSingle ((singleObjXSelf (ComplexShape.up ℤ) 0 P).inv ≫ g.f 0 ≫ (sigIso L' (-n) h0).inv) (by
      intro k hk
      have hk : k = 1 := by have : (0 : ℤ) + 1 = k := hk; omega
      subst hk
      rw [← cancel_mono (sigIso L' (-n) h1).hom, Category.assoc, Category.assoc, Category.assoc,
        ← sigIso_d L' (-n) h0 h1, Iso.inv_hom_id_assoc, g.comm]
      simp)
  have hg : g' ≫ sigι L' (-n) = g := by
    apply from_single_hom_ext
    rw [HomologicalComplex.comp_f, mkHomFromSingle_f, sigι_f _ _ h0]
    simp
  have hGE : (sig L' (-n)).IsStrictlyGE (-n) := by
    unfold sig; infer_instance
  have hLE2 : (sig L' (-n)).IsLE (-n) := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    exact sig_exact _ _ hi (CochainComplex.exactAt_of_isLE _ (-n) i hi)
  obtain ⟨Y, ⟨eY⟩⟩ := (Q.obj (sig L' (-n))).exists_iso_singleFunctor_obj_of_isGE_of_isLE (-n)
  let eS : ((singleFunctor 𝒜 0).obj Y)⟦n⟧ ≅ (singleFunctor 𝒜 (-n)).obj Y :=
    ((singleFunctors 𝒜).shiftIso n (-n) 0 (by omega)).app Y
  have hz : Q.map g' = 0 := by
    have := h Y n hn (Q.map g' ≫ eY.hom ≫ eS.inv)
    rw [← cancel_mono (eY.hom ≫ eS.inv), zero_comp]
    exact this
  apply (cancel_mono e.inv).1
  refine ht.trans ?_
  rw [← hg, Q.map_comp, hz, zero_comp, zero_comp]
  exact zero_comp.symm
end van

namespace MixedChain
variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] (M : MixedChain 𝒜)
open ComplexShape
lemma cochain_isZero (i : ℤ) (hi : 0 < i) : IsZero (M.toMixedComplex.K.X i) :=
  (ChainComplex.of M.X M.b M.b_b).isZero_extend_X embeddingDownNat _ (fun n hn => by
    simp only [embeddingDownNat_f] at hn; omega)
lemma tot_isZero [HasCoproductsOfShape ℕ 𝒜] (i : ℤ) (hi : 0 < i) : IsZero (M.toMixedComplex.tot.X i) :=
  (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ (fun p =>
    (M.cochain_isZero _ (by omega)).eq_of_src _ _))
end MixedChain

section glue
variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜] [HasCoproductsOfShape ℕ 𝒜]
open DerivedCategory

lemma sbi_triangle (M : MixedComplex 𝒜) : ∃ (S : Q.obj M.tot ⟶ (Q.obj M.tot)⟦(2 : ℤ)⟧)
    (β : (Q.obj M.tot)⟦(2 : ℤ)⟧ ⟶ (Q.obj M.K)⟦(1 : ℤ)⟧),
    Triangle.mk (Q.map M.incl) S β ∈ distTriang (DerivedCategory 𝒜) := by
  have h := triangleOfSES_distinguished M.shortExact
  let e : Q.obj ((M.tot)⟦(2 : ℤ)⟧) ≅ (Q.obj M.tot)⟦(2 : ℤ)⟧ := (Q.commShiftIso (2 : ℤ)).app M.tot
  refine ⟨Q.map M.S ≫ e.hom, e.inv ≫ triangleOfSESδ M.shortExact, ?_⟩
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (Q.map M.S ≫ e.hom) ≫ e.inv = 𝟙 _ ≫ Q.map M.S
    rw [Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  · change (e.inv ≫ triangleOfSESδ M.shortExact) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = e.inv ≫ triangleOfSESδ M.shortExact
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _

theorem glue (M : MixedComplex 𝒜) {P P' : 𝒜} (φ : P ⟶ P') :
    (∀ n : ℤ, Function.Bijective (fun x : (singleFunctor 𝒜 0).obj P' ⟶ (Q.obj M.tot)⟦n⟧ =>
      (singleFunctor 𝒜 0).map φ ≫ x)) ↔
    (∀ n : ℤ, Function.Bijective (fun x : (singleFunctor 𝒜 0).obj P' ⟶ (Q.obj M.K)⟦n⟧ =>
      (singleFunctor 𝒜 0).map φ ≫ x)) ∧
    ∃ N : ℤ, ∀ n ≥ N, Function.Bijective (fun x : (singleFunctor 𝒜 0).obj P' ⟶ (Q.obj M.tot)⟦n⟧ =>
      (singleFunctor 𝒜 0).map φ ≫ x) := by
  obtain ⟨T, π, δ, hT⟩ := distinguished_cocone_triangle ((singleFunctor 𝒜 0).map φ)
  obtain ⟨S, β, hS⟩ := sbi_triangle M
  constructor
  · intro h
    have hC : ∀ (m : ℤ) (t : T ⟶ (Q.obj M.tot)⟦m⟧), t = 0 := by
      intro m
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact cone_zero hT _ m
        (fun x hx => (h (m + 1)).1 (hx.trans comp_zero.symm)) (h m).2
    exact ⟨bij_of_zero hT _ (SBI_up hS hC), 0, fun n _ => h n⟩
  · rintro ⟨h, N, hN⟩
    have hK : ∀ (m : ℤ) (t : T ⟶ (Q.obj M.K)⟦m⟧), t = 0 := by
      intro m
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact cone_zero hT _ m
        (fun x hx => (h (m + 1)).1 (hx.trans comp_zero.symm)) (h m).2
    have hC : ∀ m ≥ N + 1, ∀ t : T ⟶ (Q.obj M.tot)⟦m⟧, t = 0 := by
      intro m hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact cone_zero hT _ m
        (fun x hx => (hN (m + 1) (by omega)).1 (hx.trans comp_zero.symm)) (hN m (by omega)).2
    exact bij_of_zero hT _ (SBI_down hS hK (N + 1) hC)
end glue

theorem second {k : Type u} [CommRing k] [HasDerivedCategory.{w} (Sh k)]
    {X Y : Over (Spec (.of k))} (f : X ⟶ Y) : (∀ n : ℤ, InducesIsoHC f n) ↔
      (∀ n : ℤ, InducesIsoHH f n) ∧ ∃ N : ℤ, ∀ n ≤ N, InducesIsoHC f n := by
  have h := glue (mixedSheaf k) (ZX.map f)
  constructor
  · intro H
    refine ⟨fun n => (h.1 (fun m => ?_)).1 (-n), 0, fun n _ => H n⟩
    have := H (-m)
    unfold InducesIsoHC at this
    rw [neg_neg] at this
    exact this
  · rintro ⟨H, N, hN⟩ n
    refine h.2 ⟨fun m => ?_, -N, fun m hm => ?_⟩ (-n)
    · have := H (-m)
      unfold InducesIsoHH at this
      rw [neg_neg] at this
      exact this
    · have := hN (-m) (by omega)
      unfold InducesIsoHC at this
      rw [neg_neg] at this
      exact this

theorem low_zero {k : Type u} [CommRing k] [HasDerivedCategory.{w} (Sh k)]
    {X : Over (Spec (.of k))} (hX : FiniteCohomologicalDimension X) :
    ∃ d : ℕ, ∀ n : ℤ, (d : ℤ) < n → ∀ x : Hyper (cyclicComplex k) X n, x = (0 : cell X ⟶ _) := by
  obtain ⟨d, hd⟩ := hX
  refine ⟨d, fun n hn x => ?_⟩
  exact vanish (ZX.obj X) d (fun F i hi t => @Subsingleton.elim _ (hd F i hi) t _) _
    (hochschild k).mixedChain.tot_isZero n hn x

theorem first {k : Type u} [CommRing k] [HasDerivedCategory.{w} (Sh k)]
    {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (hX : FiniteCohomologicalDimension X)
    (hY : FiniteCohomologicalDimension Y) (h : ∀ n : ℤ, InducesIsoHH f n) :
    ∀ n : ℤ, InducesIsoHC f n := by
  obtain ⟨d, hd⟩ := low_zero hX
  obtain ⟨d', hd'⟩ := low_zero hY
  refine (second f).2 ⟨h, -(max d d' : ℕ) - 1, fun n hn => ⟨fun x y _ => ?_, fun y => ?_⟩⟩
  · exact (hd' (-n) (by omega) x).trans (hd' (-n) (by omega) y).symm
  · exact ⟨(0 : cell Y ⟶ _), (hd (-n) (by omega) _).trans (hd (-n) (by omega) y).symm⟩

end OMA.S_mo_330105_c2

theorem OMA.solution : type_of% @OMA.S_mo_330105_c2.main := by
  intro k _ _ X Y f
  exact ⟨OMA.S_mo_330105_c2.first f, OMA.S_mo_330105_c2.second f⟩
