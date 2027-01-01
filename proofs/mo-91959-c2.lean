import OMAStatements.S_mo_91959_c2

namespace OMA.S_mo_91959_c2
open Finset
variable {N : ℕ}

def valid (S : Finset (Fin N)) (C : Finset (Candidate N)) (f : Fin N → ℕ) :=
  C.filter fun c => ∀ x ∈ S, ∀ y ∈ S, before c x y → f x < f y

lemma peel {S : Finset (Fin N)} {p : Fin N} (hp : p ∈ S)
    (C : Finset (Candidate N)) (f g : Fin N → ℕ)
    (hmin : ∀ x ∈ S.erase p, f p < f x)
    (hord : ∀ x ∈ S.erase p, ∀ y ∈ S.erase p, f x < f y ↔ g x < g y) :
    valid S C f = valid (S.erase p) (step S C p) g := by
  ext c
  simp only [valid, step, mem_filter]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨⟨hc, ?_⟩, ?_⟩
    · intro x hx b
      have l := h x hx p hp b
      have ne : x ≠ p := fun e => (ne_of_lt l) (congrArg f e)
      exact (not_lt_of_ge (hmin x (mem_erase.mpr ⟨ne,hx⟩)).le) l
    · intro x hx y hy b
      exact (hord x hx y hy).mp (h x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) b)
  · rintro ⟨⟨hc,hp'⟩,h⟩
    refine ⟨hc, ?_⟩
    intro x hx y hy b
    have ey := mem_erase.mpr (show y ≠ p ∧ y ∈ S from
      ⟨fun e => hp' x hx (e ▸ b),hy⟩)
    by_cases e : x = p
    · subst x
      exact hmin y ey
    have ex := mem_erase.mpr ⟨e,hx⟩
    exact (hord x ex y ey).mpr (h x ex y ey b)

lemma spec (k : ℕ) (S : Finset (Fin N)) (C : Finset (Candidate N))
    (E : Finset (Fin N)) (hs : S.card = k) :
    E ∈ collect k S C ↔ ∃ f : Fin N → ℕ, Set.InjOn f ↑S ∧
      (valid S C f).image Prod.fst = {E} := by
  induction k generalizing S C with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp hs
    subst S
    have hv : ∀ f, valid ∅ C f = C := by intro f; ext; simp [valid]
    simp only [collect, hv, singletonsOnly]
    constructor
    · split
      · intro h
        rename_i hc
        obtain ⟨a,ha⟩ := card_eq_one.mp hc
        rw [ha, mem_singleton] at h
        exact ⟨fun _ => 0, by simp, h.symm ▸ ha⟩
      · simp
    · rintro ⟨f,_,h⟩
      simp [h]
  | succ k ih =>
    rw [collect, mem_biUnion]
    have size : ∀ p ∈ S, (S.erase p).card = k := by
      intro p hp
      rw [card_erase_of_mem hp, hs, Nat.add_sub_cancel]
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨g,hg,he⟩ := (ih _ _ (size p hp)).mp h
      let f := fun x => if x = p then 0 else g x + 1
      have hf : ∀ x ∈ S.erase p, f x = g x + 1 := by
        intro x hx
        simp [f,(mem_erase.mp hx).1]
      refine ⟨f, ?_, ?_⟩
      · intro x hx y hy hxy
        by_cases a : x = p
        · by_cases b : y = p
          · exact a.trans b.symm
          · simp [f,a,b] at hxy
        by_cases b : y = p
        · simp [f,a,b] at hxy
        apply hg (mem_erase.mpr ⟨a,hx⟩) (mem_erase.mpr ⟨b,hy⟩)
        simpa [f,a,b] using hxy
      · rw [peel hp C f g]
        · exact he
        · intro x hx
          rw [hf x hx]
          simp [f]
        · intro x hx y hy
          rw [hf x hx,hf y hy,Nat.add_lt_add_iff_right]
    · rintro ⟨f,hf,he⟩
      obtain ⟨p,hp,hm⟩ := S.exists_min_image f (card_pos.mp (by omega))
      refine ⟨p,hp,(ih _ _ (size p hp)).mpr ⟨f,?_,?_⟩⟩
      · intro x hx y hy
        exact hf (mem_of_mem_erase hx) (mem_of_mem_erase hy)
      · have hl : ∀ x ∈ S.erase p, f p < f x := by
          intro x hx
          obtain ⟨hne,hx'⟩ := mem_erase.mp hx
          exact lt_of_le_of_ne (hm x hx') (fun e => hne (hf hx' hp e.symm))
        rwa [← peel hp C f f hl (by intros; rfl)]

lemma rankPerm (f : Fin N → ℕ) (hf : Function.Injective f) :
    ∃ s : Equiv.Perm (Fin N), ∀ x y, f x < f y ↔ s x < s y := by
  let A := univ.image f
  let e := A.orderIsoOfFin (show A.card = N by
    rw [show A = univ.image f from rfl, card_image_of_injective _ hf,card_univ,Fintype.card_fin])
  let r := fun x => e.symm ⟨f x,mem_image_of_mem f (mem_univ x)⟩
  have hi : Function.Injective r := by
    intro x y h
    exact hf (congrArg Subtype.val (e.symm.injective h))
  refine ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hi,rfl⟩),?_⟩
  intro x y
  exact (e.symm.lt_iff_lt (x := ⟨f x,mem_image_of_mem f (mem_univ x)⟩)
    (y := ⟨f y,mem_image_of_mem f (mem_univ y)⟩)).symm

lemma project (k : ℕ) (f : Fin N → ℕ) (s : Equiv.Perm (Fin N))
    (h : ∀ x y, f x < f y ↔ s x < s y) (E : Finset (Fin N)) :
    E ∈ (valid univ (initial N k) f).image Prod.fst ↔ E.card = k ∧ monoAt s E := by
  simp only [mem_image, valid, mem_filter, initial, mem_product, mem_powersetCard,
    subset_univ, true_and, mem_univ, and_true, forall_const, h]
  constructor
  · rintro ⟨⟨F,b⟩,⟨hc,hb⟩,rfl⟩
    refine ⟨hc,?_⟩
    cases b
    · right
      intro x hx y hy l
      exact hb y x ⟨hy,hx,l⟩
    · left
      intro x hx y hy l
      exact hb x y ⟨hx,hy,l⟩
  · rintro ⟨hc,hm|hm⟩
    · refine ⟨(E,true),⟨hc,?_⟩,rfl⟩
      rintro x y ⟨hx,hy,l⟩
      exact hm hx hy l
    · refine ⟨(E,false),⟨hc,?_⟩,rfl⟩
      rintro x y ⟨hx,hy,l⟩
      exact hm hy hx l

lemma exactSets (N k : ℕ) :
    supports N k = collect N univ (initial N k) := by
  classical
  ext E
  rw [spec N _ _ _ (by simp), supports, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨_,hc⟩,s,hm,hu⟩
    let f := fun x => (s x).val
    have h : ∀ x y, f x < f y ↔ s x < s y := by intros; rfl
    refine ⟨f,?_,?_⟩
    · intro x _ y _ e
      exact s.injective (Fin.ext e)
    · ext F
      rw [project k f s h, mem_singleton]
      exact ⟨fun t => hu F t.1 t.2, fun e => e.symm ▸ And.intro hc hm⟩
  · rintro ⟨f,hf,he⟩
    obtain ⟨s,h⟩ := rankPerm f (by
      intro x y
      exact hf (mem_univ x) (mem_univ y))
    have ha (F : Finset (Fin N)) : F.card = k ∧ monoAt s F ↔ F = E := by
      rw [← project k f s h,he,mem_singleton]
    obtain ⟨hc,hm⟩ := (ha E).mpr rfl
    exact ⟨⟨subset_univ _,hc⟩,s,hm,fun F hF m => (ha F).mp ⟨hF,m⟩⟩

end OMA.S_mo_91959_c2

theorem OMA.solution : type_of% @OMA.S_mo_91959_c2.main := by
  intro n
  exact congrArg Finset.card (OMA.S_mo_91959_c2.exactSets (n^2+1) (n+1))

