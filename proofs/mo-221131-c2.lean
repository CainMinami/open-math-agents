import OMAStatements.S_mo_221131_c2

namespace OMA.S_mo_221131_c2
open OrderDual
variable {A B : Type} [PartialOrder A] [PartialOrder B]

def flipSeg (T : Twist A B) (p : Seg (Total T)) : Seg (Total T.reverse) := by
  refine ⟨exchange T p.val.1 (ofDual p.val.2), p.property.1, ?_⟩
  let u := p.val.1
  let v := ofDual p.val.2
  let t := T.tr u.base v.base
  change t u.fiber ≤ t (t.symm v.fiber)
  rw [OrderIso.apply_symm_apply]
  exact p.property.2

lemma flip_twice (T : Twist A B) (p : Seg (Total T)) :
    flipSeg T.reverse (flipSeg T p) = p := by
  rcases p with ⟨⟨⟨a,x⟩,⟨b,y⟩⟩,h⟩
  apply Subtype.ext
  change (Total.mk a ((T.tr a b).symm (T.tr a b x)),
    toDual (Total.mk b (T.tr a b ((T.tr a b).symm y)))) = _
  rw [OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]
  rfl

lemma flip_mono (T : Twist A B) : Monotone (flipSeg T) := by
  rintro ⟨⟨⟨a,x⟩,⟨d,w⟩⟩,_⟩ ⟨⟨⟨b,y⟩,⟨c,z⟩⟩,hq⟩ h
  have hab : a ≤ b := h.1.1
  have hbc : b ≤ c := hq.1
  have hcd : c ≤ d := h.2.1
  have hx : T.tr a b x ≤ y := h.1.2
  have hz : T.tr c d z ≤ w := h.2.2
  refine ⟨⟨hab, ?_⟩, ⟨hcd, ?_⟩⟩
  · change (T.tr b c).symm z ≤ T.tr a b ((T.tr a d).symm w)
    rw [OrderIso.symm_apply_le, T.comp hab hbc, ← (T.tr c d).le_iff_le,
      T.comp (hab.trans hbc) hcd, OrderIso.apply_symm_apply]
    exact hz
  · change T.tr a d x ≤ T.tr c d (T.tr b c y)
    rw [T.comp hbc hcd, ← T.comp hab (hbc.trans hcd)]
    exact (T.tr b d).monotone hx

def flipIso (T : Twist A B) : Seg (Total T) ≃o Seg (Total T.reverse) where
  toFun := flipSeg T
  invFun := flipSeg T.reverse
  left_inv := flip_twice T
  right_inv := flip_twice T.reverse
  map_rel_iff' := by
    intro p q
    change flipSeg T p ≤ flipSeg T q ↔ p ≤ q
    refine ⟨fun h => ?_, fun h => flip_mono T h⟩
    have hh := flip_mono T.reverse h
    rw [flip_twice, flip_twice] at hh
    exact hh

section Incidence

variable {P K : Type} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [Field K]

/-- 区间矩阵单位，允许指定其唯一可能非零的系数。 -/
def entry {a b : P} (hab : a ≤ b) (c : K) : IncidenceAlgebra K P where
  toFun i j := if i = a ∧ j = b then c else 0
  eq_zero_of_not_le' := by
    intro i j hij
    exact if_neg (by rintro ⟨rfl, rfl⟩; exact hij hab)

omit [LocallyFiniteOrder P] in
lemma entry_apply {a b : P} (hab : a ≤ b) (c : K) (i j : P) :
    entry hab c i j = if i = a ∧ j = b then c else 0 := rfl

omit [LocallyFiniteOrder P] in
lemma coeff_entry (p q : Seg P) (c : K) :
    coeff (entry p.property c) q = if q = p then c else 0 := by
  rw [coeff, entry_apply]
  congr 1
  exact propext ⟨fun h => Subtype.ext (Prod.ext h.1 h.2), by rintro rfl; exact ⟨rfl,rfl⟩⟩

/-- 两侧卷积独立地移动两个端点。 -/
lemma sandwich {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (f : IncidenceAlgebra K P) (r : K) :
    entry hab r * f * entry hcd 1 = entry (hab.trans (hbc.trans hcd)) (r * f b c) := by
  apply IncidenceAlgebra.ext
  intro i j _
  rw [IncidenceAlgebra.mul_apply, entry_apply]
  by_cases hj : j = d
  · subst j
    by_cases hi : i = a
    · subst i
      rw [if_pos ⟨rfl,rfl⟩, Finset.sum_eq_single_of_mem c
        (Finset.mem_Icc.mpr ⟨hab.trans hbc,hcd⟩)]
      · rw [entry_apply, if_pos ⟨rfl,rfl⟩, mul_one, IncidenceAlgebra.mul_apply,
          Finset.sum_eq_single_of_mem b (Finset.mem_Icc.mpr ⟨hab,hbc⟩)]
        · rw [entry_apply, if_pos ⟨rfl,rfl⟩]
        · intro k _ hk
          simp [entry_apply, hk]
      · intro k _ hk
        simp [entry_apply, hk]
    · simp [IncidenceAlgebra.mul_apply, entry_apply, hi]
  · simp [entry_apply, hj]

lemma extract_entry (I : Ideals K P) {p q : Seg P} (hpq : p ≤ q)
    (hq : q ∈ supp I) (r : K) : entry p.property r ∈ I := by
  obtain ⟨f, hf, hn⟩ := hq
  have hu : p.val.1 ≤ q.val.1 := hpq.1
  have hv : ofDual q.val.2 ≤ ofDual p.val.2 := hpq.2
  have h := I.mul_mem_right _ (entry hv (1 : K))
    (I.mul_mem_left (entry hu (r / coeff f q)) _ hf)
  rw [sandwich hu q.property hv, ← show coeff f q = f q.val.1 (ofDual q.val.2) from rfl,
    div_mul_cancel₀ _ hn] at h
  exact h

lemma lower_supp (I : Ideals K P) : IsLowerSet (supp I) := by
  intro p q h hq
  exact ⟨_, extract_entry I h hq 1, by rw [coeff_entry, if_pos rfl]; exact one_ne_zero⟩

/-- 下集外系数全为零的函数构成双边理想。 -/
def supported (D : LowerSet (Seg P)) : Ideals K P :=
  TwoSidedIdeal.mk' {f | ∀ p : Seg P, p ∉ D → coeff f p = 0}
    (by intro p _; rfl)
    (by
      intro f g hf hg p hp
      change coeff f p + coeff g p = 0
      rw [hf p hp, hg p hp, add_zero])
    (by
      intro f hf p hp
      change -coeff f p = 0
      rw [hf p hp, neg_zero])
    (by
      intro f g hg p hp
      rw [coeff, IncidenceAlgebra.mul_apply]
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
      have h := hg ⟨(k,p.val.2),hr⟩ (fun hm => hp (D.lower
        (show p ≤ (⟨(k,p.val.2),hr⟩ : Seg P) from ⟨hl,le_rfl⟩) hm))
      exact mul_eq_zero_of_right _ h)
    (by
      intro f g hf p hp
      rw [coeff, IncidenceAlgebra.mul_apply]
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
      have h := hf ⟨(p.val.1,toDual k),hl⟩ (fun hm => hp (D.lower
        (show p ≤ (⟨(p.val.1,toDual k),hl⟩ : Seg P) from ⟨le_rfl,hr⟩) hm))
      exact mul_eq_zero_of_left h _)

lemma mem_supported (D : LowerSet (Seg P)) (f : IncidenceAlgebra K P) :
    f ∈ supported D ↔ ∀ p : Seg P, p ∉ D → coeff f p = 0 := by
  unfold supported
  erw [TwoSidedIdeal.mem_mk']
  rfl

lemma supp_supported (D : LowerSet (Seg P)) :
    supp (supported D : Ideals K P) = (D : Set (Seg P)) := by
  ext p
  constructor
  · rintro ⟨f,hf,hp⟩
    exact by_contra fun h => hp ((mem_supported D f).mp hf p h)
  · intro hp
    refine ⟨entry p.property 1, (mem_supported _ _).mpr ?_, ?_⟩
    · intro q hq
      rw [coeff_entry, if_neg (show q ≠ p by rintro rfl; exact hq hp)]
    · rw [coeff_entry, if_pos rfl]
      exact one_ne_zero

lemma recover (p q : Seg P) :
    p ≤ q ↔ ∀ I : Ideals K P, q ∈ supp I → p ∈ supp I := by
  refine ⟨fun h I hq => lower_supp I h hq, fun h => ?_⟩
  specialize h (supported (LowerSet.Iic q))
  rw [supp_supported] at h
  exact h (show q ≤ q from le_rfl)

lemma interpolation (I : Ideals K P) (f : IncidenceAlgebra K P) :
    (∀ p, coeff f p ≠ 0 → p ∈ supp I) ↔
    ∀ s : Finset (Seg P), ∃ g ∈ I, ∀ p ∈ s, coeff g p = coeff f p := by
  classical
  constructor
  · intro h s
    let term := fun p : Seg P => entry p.property (coeff f p)
    refine ⟨∑ p ∈ s, term p, I.finsetSum_mem s term ?_, ?_⟩
    · intro p _
      by_cases hp : coeff f p = 0
      · have ht : term p = 0 := by
          apply IncidenceAlgebra.ext
          intro a b _
          simp [term, entry_apply, hp]
        rw [ht]
        exact I.zero_mem
      · exact extract_entry I le_rfl (h p hp) _
    · intro p hp
      let ev : IncidenceAlgebra K P →+ K :=
        { toFun := fun g => coeff g p
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change ev _ = _
      rw [map_sum, Finset.sum_eq_single_of_mem p hp]
      · exact (coeff_entry p p _).trans (if_pos rfl)
      · intro q _ hq
        exact (coeff_entry q p _).trans (if_neg (Ne.symm hq))
  · intro h p hp
    obtain ⟨g,hg,he⟩ := h {p}
    exact ⟨g,hg,by rw [he p (Finset.mem_singleton_self _)]; exact hp⟩

lemma supp_le_iff [Finite P] (I J : Ideals K P) : supp I ⊆ supp J ↔ I ≤ J := by
  classical
  constructor
  · intro h f hf
    let := Fintype.ofFinite (Seg P)
    obtain ⟨g,hg,he⟩ := (interpolation J f).mp (fun p hp => h ⟨f,hf,hp⟩) Finset.univ
    have eq : g = f := by
      apply IncidenceAlgebra.ext
      intro a b hab
      exact he ⟨(a,toDual b),hab⟩ (Finset.mem_univ _)
    exact eq ▸ hg
  · rintro h p ⟨f,hf,hn⟩
    exact ⟨f,h hf,hn⟩

def supportIso (K P : Type) [Field K] [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] [Finite P] : Ideals K P ≃o LowerSet (Seg P) where
  toFun I := ⟨supp I, lower_supp I⟩
  invFun := supported
  left_inv I := by
    let D : LowerSet (Seg P) := ⟨supp I, lower_supp I⟩
    change supported D = I
    apply le_antisymm
    · rw [← supp_le_iff, supp_supported]
      exact Set.Subset.rfl
    · rw [← supp_le_iff, supp_supported]
      exact Set.Subset.rfl
  right_inv D := SetLike.coe_injective (supp_supported D)
  map_rel_iff' := by
    intro I J
    exact supp_le_iff I J

end Incidence

lemma finite_total [Finite A] [Finite B] (T : Twist A B) : Finite (Total T) :=
  Finite.of_injective (fun p : Total T => (p.base,p.fiber)) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    change (a,x) = (b,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl)

section Enveloping

open scoped TensorProduct
open MulOpposite

variable {P K : Type} [PartialOrder P] [Field K]

noncomputable def coord : IncidenceAlgebra K P ≃ₗ[K] (Seg P → K) := by
  classical
  exact {
    toFun := coeff
    invFun := fun F => ⟨fun a b => if h : a ≤ b then F ⟨(a,toDual b),h⟩ else 0,
      fun _ _ h => dif_neg h⟩
    left_inv := by
      intro f
      apply IncidenceAlgebra.ext
      intro a b h
      simp [h, coeff]
    right_inv := by
      intro F
      funext p
      simp [coeff,p.property]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def slice (f : IncidenceAlgebra K (P × Pᵒᵈ)) (p : Seg P) : IncidenceAlgebra K P where
  toFun a b := f (a,p.val.2) (b,toDual p.val.1)
  eq_zero_of_not_le' a b h := by
    apply IncidenceAlgebra.apply_eq_zero_of_not_le
    intro k
    exact h k.1

noncomputable def slices :
    IncidenceAlgebra K (P × Pᵒᵈ) ≃ₗ[K] (Seg P → IncidenceAlgebra K P) := by
  classical
  exact {
    toFun := slice
    invFun := fun F => {
      toFun := fun x y => if h : ofDual y.2 ≤ ofDual x.2 then
        F ⟨(ofDual y.2,x.2),h⟩ x.1 y.1 else 0
      eq_zero_of_not_le' := by
        intro x y h
        split
        · next k => exact IncidenceAlgebra.apply_eq_zero_of_not_le (fun l => h ⟨l,k⟩) _
        · rfl }
    left_inv := by
      intro f
      apply IncidenceAlgebra.ext
      intro x y h
      simp [slice, h.2]
    right_inv := by
      intro F
      funext p
      apply IncidenceAlgebra.ext
      intro a b _
      have hp : p.val.2 ≤ toDual p.val.1 := p.property
      simp [slice, hp]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def transpose (g : IncidenceAlgebra K P) : IncidenceAlgebra K Pᵒᵈ where
  toFun a b := g (ofDual b) (ofDual a)
  eq_zero_of_not_le' _ _ h := IncidenceAlgebra.apply_eq_zero_of_not_le (by exact h) g

variable [LocallyFiniteOrder P] [DecidableEq P]

omit [DecidableEq P] in
lemma transpose_mul (g h : IncidenceAlgebra K P) :
    transpose (g * h) = transpose h * transpose g := by
  apply IncidenceAlgebra.ext
  intro a b _
  simp [transpose, Finset.Icc_orderDual_def, mul_comm]

variable [DecidableLE P] [Fintype (Seg P)]

noncomputable def envelope :
    (IncidenceAlgebra K P ⊗[K] (IncidenceAlgebra K P)ᵐᵒᵖ) ≃ₗ[K]
      IncidenceAlgebra K (P × Pᵒᵈ) :=
  TensorProduct.congr (LinearEquiv.refl K _) ((opLinearEquiv K).symm.trans coord) ≪≫ₗ
    TensorProduct.piScalarRight K K (IncidenceAlgebra K P) (Seg P) ≪≫ₗ slices.symm

omit [LocallyFiniteOrder P] [DecidableLE P] in
lemma envelope_tmul (f : IncidenceAlgebra K P) (g : (IncidenceAlgebra K P)ᵐᵒᵖ) :
    envelope (f ⊗ₜ[K] g) = f.prod (transpose g.unop) := by
  apply slices.injective
  unfold envelope
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  funext p
  apply IncidenceAlgebra.ext
  intro a b _
  change g.unop p.val.1 (ofDual p.val.2) * f a b = f a b * g.unop p.val.1 (ofDual p.val.2)
  exact mul_comm _ _

lemma envelope_one :
    envelope (1 : IncidenceAlgebra K P ⊗[K] (IncidenceAlgebra K P)ᵐᵒᵖ) = 1 := by
  have h : transpose (1 : IncidenceAlgebra K P) = 1 := by
    apply IncidenceAlgebra.ext
    intro a b _
    simp [transpose, eq_comm]
  rw [Algebra.TensorProduct.one_def, envelope_tmul, unop_one, h, IncidenceAlgebra.one_prod_one]

lemma envelope_mul (x y : IncidenceAlgebra K P ⊗[K] (IncidenceAlgebra K P)ᵐᵒᵖ) :
    envelope (x * y) = envelope x * envelope y := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul]
  | tmul f g =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
    | tmul h k =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, envelope_tmul, envelope_tmul, envelope_tmul,
        unop_mul, transpose_mul, IncidenceAlgebra.prod_mul_prod]

end Enveloping
end OMA.S_mo_221131_c2

open OMA.S_mo_221131_c2

theorem OMA.solution : type_of% @OMA.S_mo_221131_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P K _ _ _ _ _ _
    let := Fintype.ofFinite (Seg P)
    refine ⟨AlgEquiv.ofLinearEquiv envelope envelope_one envelope_mul, ?_⟩
    intro f g x y
    rw [AlgEquiv.ofLinearEquiv_apply, envelope_tmul]
    rfl
  · intro P K _ _ _ _
    exact ⟨recover, fun D => ⟨supported D, supp_supported D⟩, interpolation,
      fun _ => ⟨supportIso K P, fun _ => rfl⟩⟩
  · intro A B _ _ T
    refine ⟨flipIso T, fun _ => rfl, ?_⟩
    intro K _ _ _ _ _ _ _
    let := finite_total T
    let := finite_total T.reverse
    let e := flipIso T
    let F := supportIso K (Total T)
    let G := supportIso K (Total T.reverse)
    refine ⟨(F.trans (LowerSet.map e)).trans G.symm, ?_⟩
    intro I p
    change e p ∈ G (G.symm (LowerSet.map e (F I))) ↔ p ∈ F I
    rw [OrderIso.apply_symm_apply, LowerSet.mem_map, OrderIso.symm_apply_apply]
