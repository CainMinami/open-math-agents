import OMAStatements.S_mo_349386_c2
open OMA.S_mo_349386_c2

namespace CubeCount
variable {n k : ℕ}

lemma transport (p : Perm k) (f : Cube n → Fin k) (hf : valid f) :
    valid (p ∘ f) ∧ output (p ∘ f) = rename p (output f) := by
  constructor
  · refine ⟨p.surjective.comp hf.1, ?_⟩
    intro x y h
    have e := hf.2 x y (p.injective h)
    clear h
    induction e with
    | refl => exact .refl
    | tail _ t ih => exact .tail ih ⟨t.1, congrArg p t.2⟩
  · funext i j
    simp [output, rename, Equiv.eq_symm_apply]

abbrev action (n k : ℕ) : MulAction (Perm k) (Targets n k) where
  smul p A := ⟨rename p A.val, by
    obtain ⟨f,h,e⟩ := A.property
    exact ⟨p ∘ f, (transport p f h).1, (transport p f h).2.trans (congrArg _ e)⟩⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma types (n k : ℕ) :
    Nat.card (Quotient (iso n k)) * k.factorial =
      ∑ p : Perm k, Nat.card { H : Targets n k // rename p H.val = H.val } := by
  classical
  let _ := action n k
  have eq : iso n k = MulAction.orbitRel (Perm k) (Targets n k) := by
    ext A B
    change (∃ p : Perm k, rename p B.val = A.val) ↔ ∃ p : Perm k, p • B = A
    exact exists_congr fun p => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [eq]
  let _ := Fintype.ofFinite (Targets n k)
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm k) (Targets n k)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card, ← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun A => Subtype.ext_iff)

lemma copies (n : ℕ) (H : Graph k) :
    Nat.card (Set.range (partitionOf (n := n) (H := H))) *
      Nat.card { p : Perm k // rename p H = H } =
    Nat.card (Models n H) := by
  classical
  let P := ↥(Set.range (partitionOf (n := n) (H := H)))
  let G := { p : Perm k // rename p H = H }
  have ex : ∀ a : P, ∃ f : Models n H, partitionOf f = a.val := fun a => a.property
  choose rep hr using ex
  let F : P × G → Models n H := fun z =>
    ⟨z.2.val ∘ (rep z.1).val, (transport z.2.val _ (rep z.1).property.1).1, by
      rw [(transport z.2.val _ (rep z.1).property.1).2, (rep z.1).property.2, z.2.property]⟩
  have part (a : P) (p : G) : partitionOf (F (a,p)) = a.val := by
    rw [← hr a]
    funext x y
    exact propext p.val.injective.eq_iff
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨a,p⟩ ⟨b,q⟩ h
    have hab : a = b := Subtype.ext ((part a p).symm.trans
      ((congrArg partitionOf h).trans (part b q)))
    subst b
    have hpq : p = q := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      obtain ⟨x,rfl⟩ := (rep a).property.1.1 i
      exact congrFun (congrArg Subtype.val h) x
    rw [hpq]
  · intro g
    let a : P := ⟨partitionOf g, g, rfl⟩
    let f := rep a
    have ker (x y : Cube n) : f.val x = f.val y ↔ g.val x = g.val y :=
      Iff.of_eq (congrFun (congrFun (hr a) x) y)
    let s := Function.surjInv f.property.1.1
    have hs (i : Fin k) : f.val (s i) = i := Function.surjInv_eq _ i
    let t := g.val ∘ s
    have ht (x : Cube n) : t (f.val x) = g.val x := (ker _ _).mp (hs _)
    have bij : Function.Bijective t := by
      constructor
      · intro i j e
        exact (hs i).symm.trans (((ker (s i) (s j)).mpr e).trans (hs j))
      · intro i
        obtain ⟨x,rfl⟩ := g.property.1.1 i
        exact ⟨f.val x, ht x⟩
    let p : Perm k := Equiv.ofBijective t bij
    have ep : p ∘ f.val = g.val := funext ht
    have aut : rename p H = H := by
      calc
        rename p H = rename p (output f.val) := congrArg (rename p) f.property.2.symm
        _ = output (p ∘ f.val) := (transport p _ f.property.1).2.symm
        _ = H := by rw [ep, g.property.2]
    exact ⟨(a, ⟨p, aut⟩), Subtype.ext ep⟩

end CubeCount

theorem OMA.solution : type_of% @OMA.S_mo_349386_c2.main := by
  intro n k
  exact ⟨CubeCount.types n k, CubeCount.copies n⟩
