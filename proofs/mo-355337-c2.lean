import OMAStatements.S_mo_355337_c2
import Mathlib

namespace Place355337

open OMA.S_mo_355337_c2 AlgebraicGeometry CategoryTheory

lemma point_of_hom {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (φ : L →ₐ[ℚ] K)
    {Y : Scheme.{0}} {w : Y ⟶ Spec (.of ℚ)} (h : HasPoint w L) : HasPoint w K := by
  obtain ⟨f, hf⟩ := h
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f, ?_⟩
  rw [Category.assoc, hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact Subsingleton.elim _ _

/-- The valuative criterion: a `K`-point of a proper scheme specializes along every place. -/
lemma point_of_place {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (p : Place K L)
    {Y : Scheme.{0}} {w : Y ⟶ Spec (.of ℚ)} [IsProper w] (h : HasPoint w K) : HasPoint w L := by
  obtain ⟨f, hf⟩ := h
  let ι : ℚ →+* p.ring := (algebraMap ℚ K).codRestrict p.ring.toSubring p.rat_mem
  have hex : ValuativeCriterion.Existence w := by
    have h1 : ValuativeCriterion w := by
      have h2 : IsProper w := inferInstance
      rw [IsProper.eq_valuativeCriterion] at h2
      exact h2.1.1.1
    exact h1.existence
  have sq : CommSq f (Spec.map (CommRingCat.ofHom (algebraMap p.ring K))) w
      (Spec.map (CommRingCat.ofHom ι)) := by
    constructor
    rw [hf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  obtain ⟨⟨l⟩⟩ := hex { R := p.ring, K := K, i₁ := f, i₂ := Spec.map (CommRingCat.ofHom ι), commSq := sq }
  refine ⟨Spec.map (CommRingCat.ofHom p.toHom) ≫ l.l, ?_⟩
  have hr : l.l ≫ w = Spec.map (CommRingCat.ofHom ι) := l.fac_right
  rw [Category.assoc, hr, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact Subsingleton.elim _ _

section
variable {L : Type} [Field L]

open Polynomial in
/-- `f` is regular at `0`. -/
def Reg (f : RatFunc L) : Prop := f.denom.eval₂ (RingHom.id L) 0 ≠ 0

lemma reg_of_dvd {f : RatFunc L} {q : Polynomial L} (h : f.denom ∣ q)
    (hq : q.eval₂ (RingHom.id L) 0 ≠ 0) : Reg f := by
  obtain ⟨r, rfl⟩ := h
  rw [Polynomial.eval₂_mul] at hq
  exact left_ne_zero_of_mul hq

lemma reg_mul {f g : RatFunc L} (hf : Reg f) (hg : Reg g) : Reg (f * g) :=
  reg_of_dvd (RatFunc.denom_mul_dvd f g) (by rw [Polynomial.eval₂_mul]; exact mul_ne_zero hf hg)

lemma reg_add {f g : RatFunc L} (hf : Reg f) (hg : Reg g) : Reg (f + g) :=
  reg_of_dvd (RatFunc.denom_add_dvd f g) (by rw [Polynomial.eval₂_mul]; exact mul_ne_zero hf hg)

lemma reg_C (a : L) : Reg (RatFunc.C a) := by simp [Reg]

lemma reg_inv {f : RatFunc L} (h : f.num.eval₂ (RingHom.id L) 0 ≠ 0) : Reg f⁻¹ := by
  refine reg_of_dvd ?_ h
  have : f⁻¹ = algebraMap _ _ f.denom / algebraMap _ _ f.num := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [inv_div]
  rw [this]
  exact RatFunc.denom_div_dvd _ _

lemma num_ne_of_not_reg {f : RatFunc L} (h : ¬ Reg f) : f.num.eval₂ (RingHom.id L) 0 ≠ 0 := by
  unfold Reg at h
  push Not at h
  obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
  intro h0
  have := congrArg (Polynomial.eval₂ (RingHom.id L) 0) hab
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h, h0] at this
  simp at this

variable (L) in
/-- The place `t = 0` of `L(t)`. -/
noncomputable def zeroPlace [Algebra ℚ L] : Place (RatFunc L) L where
  ring :=
    { carrier := {f | Reg f}
      mul_mem' := reg_mul
      one_mem' := by simpa using reg_C (1 : L)
      add_mem' := reg_add
      zero_mem' := by simpa using reg_C (0 : L)
      neg_mem' := by
        intro f hf
        have := reg_mul (reg_C (-1 : L)) hf
        simpa using this
      mem_or_inv_mem' := by
        intro f
        by_cases h : Reg f
        · exact Or.inl h
        · exact Or.inr (reg_inv (num_ne_of_not_reg h)) }
  rat_mem r := by
    have : algebraMap ℚ (RatFunc L) r = RatFunc.C (algebraMap ℚ L r) := by
      have h : algebraMap ℚ (RatFunc L) = (RatFunc.C).comp (algebraMap ℚ L) := Subsingleton.elim _ _
      rw [h]; rfl
    rw [this]; exact reg_C _
  toHom :=
    { toFun := fun f => RatFunc.eval (RingHom.id L) 0 f.1
      map_one' := RatFunc.eval_one _ _
      map_zero' := RatFunc.eval_zero _ _
      map_mul' := fun f g => RatFunc.eval_mul _ _ f.2 g.2
      map_add' := fun f g => RatFunc.eval_add _ _ f.2 g.2 }
  map_inv := by
    intro f hf h
    change RatFunc.eval (RingHom.id L) 0 f⁻¹ = 0
    by_contra hne
    apply hf
    have h1 : f⁻¹.num.eval₂ (RingHom.id L) 0 ≠ 0 := by
      intro h0
      apply hne
      rw [RatFunc.eval, h0, zero_div]
    have := reg_inv h1
    rw [inv_inv] at this
    exact this
  surjective a := ⟨⟨RatFunc.C a, reg_C a⟩, RatFunc.eval_C _ _⟩

end

lemma trdeg_lt (L : Type) [Field L] [Algebra ℚ L] [Algebra.EssFiniteType ℚ L] :
    Algebra.trdeg ℚ L < Algebra.trdeg ℚ (RatFunc L) := by
  have h1 : Algebra.trdeg ℚ L < Cardinal.aleph0 := trdeg_lt_aleph0 ℚ L
  have h2 : Algebra.trdeg ℚ L + Algebra.trdeg L (RatFunc L) = Algebra.trdeg ℚ (RatFunc L) :=
    trdeg_add_eq ℚ L
  have : Algebra.Transcendental L (RatFunc L) := ⟨RatFunc.X, RatFunc.transcendental_X⟩
  have h3 : 0 < Algebra.trdeg L (RatFunc L) := trdeg_pos _ _
  rw [← h2]
  calc Algebra.trdeg ℚ L < Algebra.trdeg ℚ L + 1 := by
        obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 h1
        rw [hn]; exact_mod_cast Nat.lt_succ_self n
    _ ≤ _ := by gcongr; exact Cardinal.one_le_iff_pos.2 h3

end Place355337

open Place355337 OMA.S_mo_355337_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_355337_c2.main := by
  refine ⟨fun K L _ _ _ _ ⟨p⟩ Y w _ => ⟨point_of_place p, fun ⟨φ⟩ => ⟨point_of_place p, point_of_hom φ⟩⟩,
    fun L _ _ _ => ⟨trdeg_lt L, ⟨zeroPlace L⟩, fun Y w _ => not_congr ⟨point_of_place (zeroPlace L), ?_⟩⟩⟩
  exact point_of_hom
    { (RatFunc.C : L →+* RatFunc L) with
      commutes' := fun r => by
        have h : algebraMap ℚ (RatFunc L) = (RatFunc.C).comp (algebraMap ℚ L) := Subsingleton.elim _ _
        rw [h]; rfl }
