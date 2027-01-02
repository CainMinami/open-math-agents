import OMAStatements.S_mo_292414_c2

open AlgebraicGeometry TopologicalSpace CategoryTheory OMA.S_mo_292414_c2
noncomputable section
namespace PrincipalCriteria
variable {X : Scheme} [IsIntegral X] {U V : X.Opens}

def Separates (X : Scheme) : Prop :=
  ∀ (V : X.Opens) (x : X), x ∈ V →
    ∃ f : Γ(X, ⊤), x ∈ X.basicOpen f ∧ X.basicOpen f ≤ V

/-- No proper closed subset meets every nonempty global principal open. -/
def SmallOpens (X : Scheme) : Prop :=
  ∀ V : X.Opens, Nonempty V →
    ∃ f : Γ(X, ⊤), Nonempty (X.basicOpen f) ∧ X.basicOpen f ≤ V


lemma gp (U : X.Opens) [h : Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

lemma meet (U V : X.Opens) [Nonempty U] [Nonempty V] : Nonempty ↥(U ⊓ V : X.Opens) :=
  ⟨genericPoint X, gp U, gp V⟩

lemma res [Nonempty U] [Nonempty V] (i : U ⟶ V) (f : Γ(X, V)) :
    X.germToFunctionField U (X.presheaf.map i.op f) = X.germToFunctionField V f :=
  X.presheaf.germ_res_apply i (genericPoint X) (gp U) f

lemma restrictReg {a : X.functionField} (h : RegularOn X V a) (i : U ≤ V) :
    RegularOn X U a := by
  intro hU
  have hV : Nonempty V := ⟨_, i (gp U)⟩
  obtain ⟨s, hs⟩ := h hV
  exact ⟨X.presheaf.map (homOfLE i).op s, (res _ s).trans hs⟩

lemma glue {a : X.functionField}
    (h : ∀ x : U, ∃ V : X.Opens, x.val ∈ V ∧ V ≤ U ∧ RegularOn X V a) :
    RegularOn X U a := by
  intro hU
  choose W hw sub reg using h
  have ne (i : U) : Nonempty (W i) := ⟨_, hw i⟩
  choose s hs using fun i => reg i (ne i)
  have compat : X.presheaf.IsCompatible W s := by
    intro i j
    have hne : Nonempty ↥(W i ⊓ W j : X.Opens) := meet (W i) (W j)
    apply @Scheme.germToFunctionField_injective X _ _ hne
    exact (@res X _ _ _ hne (ne i) _ _).trans ((hs i).trans ((hs j).symm.trans (@res X _ _ _ hne (ne j) _ _).symm))
  have cov : U ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩, hw _⟩
  obtain ⟨f,hf,_⟩ := X.sheaf.existsUnique_gluing' W U (fun i => homOfLE (sub i)) cov s compat
  let i := Classical.choice hU
  exact ⟨f, (@res X _ _ _ (ne i) hU (homOfLE (sub i)) f).symm.trans
    ((congrArg (valAt X (W i) (ne i)) (hf i)).trans (hs i))⟩

lemma nz [Nonempty U] (f : Γ(X, U)) :
    Nonempty (X.basicOpen f) ↔ X.germToFunctionField U f ≠ 0 := by
  constructor
  · intro h
    exact isUnit_iff_ne_zero.mp ((X.mem_basicOpen f _ (gp U)).mp (gp _))
  · intro h
    exact ⟨_, (X.mem_basicOpen f _ (gp U)).mpr (isUnit_iff_ne_zero.mpr h)⟩

lemma bridge (L : Line X) (n : ℤ) (s : ∀ i, Γ(X, L.U i)) (j : X) :
    Glues L n s ↔ ∃ a : X.functionField, ∀ i, coeff L s i = L.g i j ^ n * a := by
  constructor
  · exact fun h => ⟨_, fun i => h i j⟩
  · rintro ⟨a, ha⟩ i k
    rw [ha i, ha k, ← mul_assoc, ← mul_zpow, L.cocycle]

lemma pointwise : Ample (unitLine X) ↔ Separates X := by
  constructor
  · intro h V x hx
    obtain ⟨n,_,s,_,W,_,hw,le,eq⟩ := h V x hx
    have e : W ⊓ ⊤ = X.basicOpen (s x) := eq x
    rw [inf_top_eq] at e
    exact ⟨s x, e ▸ hw, e ▸ le⟩
  · intro h V x hx
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
    obtain ⟨f,hf,le⟩ := h A x hxA
    have aff : IsAffineOpen (X.basicOpen f) := by
      have H := hA.basicOpen (X.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op f)
      rwa [X.basicOpen_res, inf_eq_right.mpr le] at H
    refine ⟨1, by decide, fun _ => f, ?_, X.basicOpen f, aff, hf, le.trans hAV, ?_⟩
    · intro i j
      simp [coeff, unitLine]
    · intro i
      exact inf_top_eq _

lemma neG (L : Line X) (i j : X) : L.g i j ≠ 0 := by
  intro h
  have e := L.cocycle i j i
  rw [h, zero_mul, L.diag] at e
  exact zero_ne_one e

local instance topNE (Y : Scheme) [IsIntegral Y] : Nonempty (⊤ : Y.Opens) :=
  ⟨genericPoint Y, trivial⟩

lemma dualToSmall (L : Line X) (ha : Ample L) (hd : HasDual L) : SmallOpens X := by
  obtain ⟨t,ht,j,hj⟩ := hd
  intro V hv
  obtain ⟨n,hn,s,hs,W,_,hw,le,eq⟩ := ha V _ (gp V)
  have ne (i : X) : Nonempty (L.U i) := ⟨i,L.mem i⟩
  let a := coeff L s j * coeff L t j ^ n
  let p := fun i => s i * t i ^ n
  have hp (i : X) : valAt X (L.U i) (ne i) (p i) = a := by
    unfold p valAt
    rw [map_mul (X.germToFunctionField (L.U i)).hom, map_pow]
    change coeff L s i * coeff L t i ^ n = a
    rw [hs i j, ht i j, zpow_natCast, zpow_neg_one, mul_pow, inv_pow]
    unfold a
    have h := pow_ne_zero n (neG L i j)
    field_simp
  have reg : RegularOn X ⊤ a := by
    apply glue
    intro x
    exact ⟨L.U x.val, L.mem _, le_top, fun _ => ⟨p _, hp _⟩⟩
  obtain ⟨f,hf⟩ := reg inferInstance
  refine ⟨f, (nz f).mpr ?_, ?_⟩
  · change valAt X ⊤ (topNE X) f ≠ 0
    rw [hf]
    have ns : Nonempty (X.basicOpen (s j)) := by
      rw [← eq j]
      exact ⟨_, hw, gp (L.U j)⟩
    refine mul_ne_zero ((nz (s j)).mp ns) (pow_ne_zero n ?_)
    intro h
    apply hj
    apply X.germToFunctionField_injective (L.U j)
    exact h.trans (map_zero (X.germToFunctionField (L.U j)).hom).symm
  · intro i hi
    let k := homOfLE (le_top : L.U i ≤ ⊤)
    have e : X.presheaf.map k.op f = p i :=
      X.germToFunctionField_injective _ ((res k f).trans (hf.trans (hp i).symm))
    have m : i ∈ X.basicOpen (X.presheaf.map k.op f) := by
      rw [X.basicOpen_res]
      exact ⟨L.mem _,hi⟩
    rw [e, show p i = s i * t i ^ n from rfl, X.basicOpen_mul, ← eq i] at m
    exact le m.1.1

lemma regMul {a b : X.functionField} (ha : RegularOn X U a) (hb : RegularOn X U b) :
    RegularOn X U (a * b) := by
  intro h
  obtain ⟨s,hs⟩ := ha h
  obtain ⟨t,ht⟩ := hb h
  exact ⟨s*t,(map_mul (X.germToFunctionField U).hom s t).trans (congrArg₂ (· * ·) hs ht)⟩

/-- Clear denominators on a single affine chart. -/
lemma clearChart [Nonempty U] (hu : IsAffineOpen U) (f : Γ(X, ⊤))
    (hf : Nonempty (X.basicOpen f)) (a : X.functionField)
    (ha : RegularOn X (U ⊓ X.basicOpen f) a) :
    ∃ n : ℕ, ∀ m ≥ n, RegularOn X U (a * X.germToFunctionField ⊤ f ^ m) := by
  let k := homOfLE (le_top : U ≤ ⊤)
  let b := X.presheaf.map k.op f
  have eq : X.basicOpen b = U ⊓ X.basicOpen f := X.basicOpen_res f k.op
  have nb : Nonempty (X.basicOpen b) := eq.symm ▸ meet U (X.basicOpen f)
  rw [← eq] at ha
  obtain ⟨z,hz⟩ := ha nb
  have loc := hu.isLocalization_basicOpen b
  obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj b z
  let r := homOfLE (X.basicOpen_le b)
  have e : a * X.germToFunctionField ⊤ f ^ n = X.germToFunctionField U c := by
    change z * (X.presheaf.map r.op b) ^ n = X.presheaf.map r.op c at hc
    have e := congrArg (X.germToFunctionField (X.basicOpen b)).hom hc
    rw [map_mul, map_pow] at e
    change X.germToFunctionField (X.basicOpen b) z *
      X.germToFunctionField (X.basicOpen b) (X.presheaf.map r.op b) ^ n =
      X.germToFunctionField (X.basicOpen b) (X.presheaf.map r.op c) at e
    rw [res r b, res r c, res k f] at e
    rw [← hz]
    exact e
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, ← mul_assoc, e]
  apply regMul
  · exact fun _ => ⟨c,rfl⟩
  · intro _
    exact ⟨b^d, (map_pow (X.germToFunctionField U).hom b d).trans
      (congrArg (· ^ d) (res k f))⟩

lemma quasi [CompactSpace X] : Separates X ↔ X.IsQuasiAffine := by
  constructor
  · intro h
    apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
    intro x
    obtain ⟨_,_,s,_,W,aff,hw,_,eq⟩ :=
      pointwise.mpr h ⊤ x trivial
    have e : W ⊓ ⊤ = X.basicOpen (s x) := eq x
    rw [inf_top_eq] at e
    exact ⟨s x, e ▸ aff, e ▸ hw⟩
  · intro h V x hx
    obtain ⟨_,⟨_,⟨f,_,rfl⟩,rfl⟩,hx',sub⟩ :=
      (Scheme.IsQuasiAffine.isBasis_basicOpen X).exists_subset_of_mem_open hx V.isOpen
    exact ⟨f,hx',sub⟩

/-- Extend a function on a principal open up to a power of its denominator. -/
lemma extendFunction [CompactSpace X] (f : Γ(X, ⊤)) (hf : Nonempty (X.basicOpen f))
    (z : Γ(X, X.basicOpen f)) :
    ∃ b : X.functionField, b ≠ 0 ∧ RegularOn X ⊤ b ∧
      RegularOn X ⊤ (X.germToFunctionField (X.basicOpen f) z * b) := by
  classical
  let a := X.germToFunctionField (X.basicOpen f) z
  let b := X.germToFunctionField ⊤ f
  have charts (i : X) : ∃ A : X.Opens, i ∈ A ∧ IsAffineOpen A := by
    obtain ⟨_, ⟨A, hA, rfl⟩, hi, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show i ∈ (⊤ : X.Opens) from trivial)
        (⊤ : X.Opens).isOpen
    exact ⟨A,hi,hA⟩
  choose A mem aff using charts
  have localExt (i : X) : ∃ n : ℕ, ∀ m ≥ n, RegularOn X (A i) (a * b ^ m) := by
    have ne : Nonempty (A i) := ⟨i, mem i⟩
    apply clearChart (aff i) f hf
    exact restrictReg (V := X.basicOpen f) (fun _ => ⟨z,rfl⟩) inf_le_right
  choose n hn using localExt
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (A i : Set X))
    (fun i => (A i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  let N := t.sup n
  have reg : RegularOn X ⊤ (a * b ^ N) := by
    apply glue
    intro x
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x.val))
    obtain ⟨hkt,hx⟩ := Set.mem_iUnion.mp hk
    exact ⟨A k,hx,le_top,hn k N (Finset.le_sup hkt)⟩
  exact ⟨b ^ N, pow_ne_zero N ((nz f).mp hf),
    fun _ => ⟨f ^ N, map_pow (X.germToFunctionField ⊤).hom f N⟩, reg⟩

lemma fractions [CompactSpace X] (h : SmallOpens X) : GlobalFractions X := by
  intro a
  obtain ⟨U,hu,z,hz⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) a
  have ne : Nonempty U := ⟨_,hu⟩
  obtain ⟨f,hf,sub⟩ := h U ne
  obtain ⟨w,hw⟩ := restrictReg (X := X) (a := a) (fun _ => ⟨z,hz⟩) sub hf
  change X.germToFunctionField (X.basicOpen f) w = a at hw
  rw [← hw]
  exact extendFunction f hf w

lemma common (h : GlobalFractions X) (a : X → X.functionField) (t : Finset X) :
    ∃ b : X.functionField, b ≠ 0 ∧ RegularOn X ⊤ b ∧
      ∀ i ∈ t, RegularOn X ⊤ (a i * b) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun _ => ⟨1,map_one (X.germToFunctionField ⊤).hom⟩,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨b,hb,rb,ht⟩ := ih
    obtain ⟨c,hc,rc,ri⟩ := h (a i)
    refine ⟨b*c,mul_ne_zero hb hc,regMul rb rc,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [mul_comm b c, ← mul_assoc]
      exact regMul ri rb
    · rw [← mul_assoc]
      exact regMul (ht k hk) rc

lemma allDual [CompactSpace X] (h : GlobalFractions X) (L : Line X) : HasDual L := by
  let j := genericPoint X
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (L.U i : Set X))
    (fun i => (L.U i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,L.mem x⟩)
  obtain ⟨b,hb,_,hr⟩ := common h (L.g j) t
  have reg (i : X) : RegularOn X (L.U i) (L.g j i * b) := by
    apply glue
    intro x
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x.val))
    obtain ⟨hkt,hx⟩ := Set.mem_iUnion.mp hk
    refine ⟨L.U k ⊓ L.U i, ⟨hx,x.property⟩, inf_le_right, ?_⟩
    rw [← L.cocycle j k i, mul_right_comm]
    exact regMul (restrictReg (hr k hkt) le_top) (L.reg k i)
  choose s hs using fun i => reg i ⟨i,L.mem i⟩
  refine ⟨s, (bridge L (-1) s j).mpr ⟨b, ?_⟩, j, ?_⟩
  · intro i
    have e : (L.g i j)⁻¹ = L.g j i := by
      apply inv_eq_of_mul_eq_one_right
      rw [L.cocycle, L.diag]
    rw [zpow_neg_one, e]
    exact hs i
  · intro h
    have ne : Nonempty (L.U j) := ⟨j,L.mem j⟩
    have e := hs j
    rw [h, L.diag, one_mul] at e
    exact hb (e.symm.trans (map_zero (X.germToFunctionField _).hom))

end PrincipalCriteria
open PrincipalCriteria

theorem OMA.solution : type_of% @OMA.S_mo_292414_c2.main := by
  intro X _ _ ample
  obtain ⟨M,hM⟩ := ample
  have forward (L : Line X) (ha : Ample L) (hd : HasDual L) :=
    fractions (dualToSmall L ha hd)
  refine ⟨pointwise.trans quasi, ?_, ?_, ?_, allDual⟩
  · constructor
    · rintro ⟨L,hL,hd⟩
      exact forward L hL hd
    · exact fun h => ⟨M,hM,allDual h M⟩
  · constructor
    · rintro ⟨L,_,hd⟩ h
      exact hd (allDual h L)
    · exact fun h => ⟨M,hM,fun hd => h (forward M hM hd)⟩
  · exact ⟨fun h hs => h M hM (allDual hs M), fun h L ha hd => h (forward L ha hd)⟩
