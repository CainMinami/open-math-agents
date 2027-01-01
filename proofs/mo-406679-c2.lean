import OMAStatements.S_mo_406679_c2

open OMA.S_mo_406679_c2 AddMonoidAlgebra
namespace Restricted
noncomputable section
variable {N M : Option ℕ} {n : ℕ}

def std (I : Ideal Coord) : Set Exponent := {d | mono d ∉ I}

lemma lower (I : Ideal Coord) : IsLowerSet (std I) := by
  intro b a h hb ha
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  apply hb
  simpa [mono, add_comm] using I.mul_mem_left (mono c) (show mono a ∈ I from ha)

lemma criterion (I : FixedHilb N M n) (f : Coord) :
    f ∈ I.val ↔ ∀ d ∈ std I.val, f.coeff d = 0 := by
  constructor
  · intro hf d hd
    by_contra h
    apply hd
    have hm := I.val.mul_mem_left (single (0 : Exponent) (f.coeff d)⁻¹)
      (I.property.2.2.1 f hf d)
    simpa [mono, h] using hm
  · intro h
    rw [← sum_coeff_single f, Finsupp.sum]
    apply I.val.sum_mem
    intro d hd
    have hm : mono d ∈ I.val := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp hd (h d hn)
    simpa [mono] using I.val.mul_mem_left (single (0 : Exponent) (f.coeff d)) hm

def standardBasis (I : Ideal Coord) (S : Set Exponent)
    (h : ∀ f : Coord, f ∈ I ↔ ∀ d ∈ S, f.coeff d = 0) :
    Module.Basis S ℂ (Coord ⧸ I.restrictScalars ℂ) := by
  let p : Coord →ₗ[ℂ] S →₀ ℂ :=
    (Finsupp.lsubtypeDomain S).comp (coeffLinearEquiv ℂ).toLinearMap
  have hs : Function.Surjective p := by
    intro g
    refine ⟨ofCoeff (g.embDomain (Function.Embedding.subtype (· ∈ S))), ?_⟩
    ext i
    exact Finsupp.embDomain_apply_self (Function.Embedding.subtype (· ∈ S)) g i
  have hk : I.restrictScalars ℂ = LinearMap.ker p := by
    ext f
    change f ∈ I ↔ p f = 0
    rw [h]
    constructor
    · intro hf
      ext d
      exact hf d d.property
    · intro hf d hd
      exact DFunLike.congr_fun hf (⟨d,hd⟩ : S)
  exact Module.Basis.ofRepr ((Submodule.quotEquivOfEq _ _ hk).trans
    (p.quotKerEquivOfSurjective hs))

def boxes (I : FixedHilb N M n) : Partitions N M n := by
  refine ⟨std I.val, lower _, ?_, ?_⟩
  · intro d hd
    constructor
    · intro a ha
      by_contra! h
      exact lower I.val (show (a,0,0) ≤ d from ⟨h, Nat.zero_le _, Nat.zero_le _⟩)
        hd (I.property.1 a ha)
    · intro b hb
      by_contra! h
      exact lower I.val (show (0,b,0) ≤ d from ⟨Nat.zero_le _, h, Nat.zero_le _⟩)
        hd (I.property.2.1 b hb)
  · exact ⟨(standardBasis I.val _ (criterion I)).indexEquiv I.property.2.2.2.some⟩

def vanishing (S : Set Exponent) (hl : IsLowerSet S) : Ideal Coord where
  carrier := {f | ∀ d ∈ S, f.coeff d = 0}
  zero_mem' := by intro d _; rfl
  add_mem' := by
    intro f g hf hg d hd
    change f.coeff d + g.coeff d = 0
    rw [hf d hd, hg d hd, add_zero]
  smul_mem' := by
    intro f g hg d hd
    change (f * g).coeff d = 0
    rw [coeff_mul, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro b _
    split
    · next he =>
        subst d
        rw [hg b (hl (le_add_self) hd), mul_zero]
    · rfl

def point (P : Partitions N M n) : FixedHilb N M n := by
  let I := vanishing P.val P.property.1
  have hm (a : Exponent) (ha : a ∉ P.val) : mono a ∈ I := by
    intro d hd
    have hn : a ≠ d := fun e => ha (e.symm ▸ hd)
    simp [mono, hn]
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact hm _ (fun h => Nat.lt_irrefl a ((P.property.2.1 _ h).1 a ha))
  · intro b hb
    exact hm _ (fun h => Nat.lt_irrefl b ((P.property.2.1 _ h).2 b hb))
  · intro f hf a d hd
    by_cases e : a = d
    · subst a
      simpa using (show f.coeff d = 0 from hf d hd)
    · simp [e]
  · exact ⟨(standardBasis I P.val (fun _ => Iff.rfl)).reindex P.property.2.2.some⟩

lemma bounded (P : Partitions N M n) : P.val ⊆ Set.Iic (n,n,n) := by
  intro d hd
  let e := P.property.2.2.some
  have bound (k : ℕ) (f : ℕ → Exponent) (hi : Function.Injective f)
      (hle : ∀ i ≤ k, f i ≤ d) : k ≤ n := by
    let g : Fin k → Fin n := fun i => e ⟨f i, P.property.1 (hle i i.isLt.le) hd⟩
    have hg : Function.Injective g := by
      intro i j h
      exact Fin.ext (hi (congrArg Subtype.val (e.injective h)))
    simpa using Fintype.card_le_of_injective g hg
  exact ⟨bound d.1 (fun i => (i,0,0)) (fun _ _ h => congrArg Prod.fst h)
      (fun _ h => ⟨h, Nat.zero_le _, Nat.zero_le _⟩),
    bound d.2.1 (fun i => (0,i,0)) (fun _ _ h => congrArg (fun x : Exponent => x.2.1) h)
      (fun _ h => ⟨Nat.zero_le _, h, Nat.zero_le _⟩),
    bound d.2.2 (fun i => (0,0,i)) (fun _ _ h => congrArg (fun x : Exponent => x.2.2) h)
      (fun _ h => ⟨Nat.zero_le _, Nat.zero_le _, h⟩)⟩
end
end Restricted

open Restricted in
theorem OMA.solution : type_of% @OMA.S_mo_406679_c2.main := by
  intro N M _ n
  constructor
  · have hf := (Set.finite_Iic ((n,n,n) : Exponent)).finite_subsets
    let g : Partitions N M n → {s : Set Exponent | s ⊆ Set.Iic (n,n,n)} :=
      fun P => ⟨P.val, bounded P⟩
    let _ := hf.to_subtype
    exact Finite.of_injective g (fun _ _ h => Subtype.ext (congrArg (fun s : {s : Set Exponent | s ⊆ Set.Iic (n,n,n)} => s.val) h))
  · have hi : Function.Injective (boxes (N := N) (M := M) (n := n)) := by
      intro I J h
      have he : std I.val = std J.val := congrArg Subtype.val h
      apply Subtype.ext
      ext f
      rw [criterion I, criterion J, he]
    have hs : Function.Surjective (boxes (N := N) (M := M) (n := n)) := by
      intro P
      refine ⟨point P, Subtype.ext ?_⟩
      ext a
      change (¬ ∀ d ∈ P.val, (mono a).coeff d = 0) ↔ a ∈ P.val
      constructor
      · intro h
        by_contra hn
        apply h
        intro d hd
        have hne : a ≠ d := fun e => hn (e.symm ▸ hd)
        simp [mono, hne]
      · intro ha h
        have hz := h a ha
        simp [mono] at hz
    exact ⟨Equiv.ofBijective boxes ⟨hi, hs⟩, fun _ _ => Iff.rfl⟩
