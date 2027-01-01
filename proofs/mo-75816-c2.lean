import OMAStatements.S_mo_75816_c2

namespace OMA.S_mo_75816_c2
open Monoid PushoutI

section
variable {X Y C D : Type} [Group X] [Group Y] [Group C] [Group D]
  {f : C →* X} {g : C →* Y}

lemma glued (f : C →* X) (g : C →* Y) (c : C) : L f g (f c) = R f g (g c) :=
  (of_apply_eq_base (legs f g) false c).trans (of_apply_eq_base (legs f g) true c).symm

lemma injLegs (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ i, Function.Injective (legs f g i)
  | false => hf
  | true => hg

def joinHom (i : X →* D) (j : Y →* D) (h : ∀ c, i (f c) = j (g c)) : Am f g →* D :=
  PushoutI.lift (φ := legs f g) (fun b => match b with
    | false => i
    | true => j) (i.comp f) (by
      intro b
      cases b
      · rfl
      · exact MonoidHom.ext fun c => (h c).symm)

@[simp] lemma joinL (i : X →* D) (j : Y →* D) (h : ∀ c, i (f c) = j (g c)) (x : X) :
    joinHom i j h (L f g x) = i x := rfl
@[simp] lemma joinR (i : X →* D) (j : Y →* D) (h : ∀ c, i (f c) = j (g c)) (y : Y) :
    joinHom i j h (R f g y) = j y := rfl

lemma amExt {i j : Am f g →* D} (h : ∀ x, i (L f g x) = j (L f g x))
    (k : ∀ y, i (R f g y) = j (R f g y)) : i = j := by
  apply PushoutI.hom_ext_nonempty
  intro b
  cases b
  · exact MonoidHom.ext h
  · exact MonoidHom.ext k

lemma torsMap (i : X →* Y) (hi : Function.Injective i) : HasTorsion X → HasTorsion Y := by
  rintro ⟨x,hx,n,hn,h⟩
  exact ⟨i x, fun e => hx (hi (e.trans (map_one i).symm)), n, hn, by rw [← map_pow,h,map_one]⟩
end

section
variable {G H : Type} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H)
  (φ : B →* MulAut A)

lemma bridge (b : B) : leftP A B φ (middle A B φ (v A B φ b)) = rightP A B φ b :=
  glued (edge A B φ) B.subtype b

lemma bridgeA (a : A) : fromG A B φ a = leftP A B φ (middle A B φ (u A B φ a)) :=
  congrArg (leftP A B φ) (glued A.subtype (u A B φ) a)

def forward : K A B φ →* P A B φ :=
  QuotientGroup.lift _ (Coprod.lift (fromG A B φ) (rightP A B φ)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a,b,rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv]
    simp only [Coprod.lift_apply_inl, Coprod.lift_apply_inr]
    rw [bridgeA, bridgeA, ← bridge, ← map_inv, ← map_mul, ← map_mul,
      ← map_inv, ← map_mul, ← map_mul]
    exact congrArg (fun z => leftP A B φ (middle A B φ z))
      (by simp [u,v,SemidirectProduct.inl_aut]))

abbrev gi := (q A B φ).comp (Coprod.inl : G →* Coprod G H)
abbrev hi := (q A B φ).comp (Coprod.inr : H →* Coprod G H)

def semiBack : A ⋊[φ] B →* K A B φ :=
  SemidirectProduct.lift ((gi A B φ).comp A.subtype) ((hi A B φ).comp B.subtype) (by
    intro b
    apply MonoidHom.ext
    intro a
    have h := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (s := relators A B φ) (show
        Coprod.inr (b : H) * Coprod.inl (a : G) * (Coprod.inr (b : H))⁻¹ *
          (Coprod.inl (φ b a : G))⁻¹ ∈ relators A B φ from ⟨a,b,rfl⟩))
    change q A B φ _ = 1 at h
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv] at h
    exact h.symm)

def firstBack : PushoutI (first A B φ) →* K A B φ :=
  joinHom (f := A.subtype) (g := u A B φ) (gi A B φ) (semiBack A B φ)
    (by intro a; simp [semiBack,u])

def backward : P A B φ →* K A B φ :=
  joinHom (f := edge A B φ) (g := B.subtype) (firstBack A B φ) (hi A B φ) (by
    intro b
    change firstBack A B φ (R _ _ (v A B φ b)) = _
    unfold firstBack
    simp [semiBack,v])

lemma backG (x : G) : backward A B φ (fromG A B φ x) = gi A B φ x := by
  rfl

lemma backH (y : H) : backward A B φ (rightP A B φ y) = hi A B φ y := by
  simp only [backward, rightP, joinR]

lemma fwdG (x : G) : forward A B φ (gi A B φ x) = fromG A B φ x := by
  simp [forward, gi, q]

lemma fwdH (y : H) : forward A B φ (hi A B φ y) = rightP A B φ y := by
  simp [forward, hi, q]

def iso : K A B φ ≃* P A B φ :=
  MonoidHom.toMulEquiv (forward A B φ) (backward A B φ) (by
    apply QuotientGroup.monoidHom_ext
    apply Coprod.hom_ext
    · exact MonoidHom.ext fun x => (congrArg (backward A B φ) (fwdG A B φ x)).trans (backG A B φ x)
    · exact MonoidHom.ext fun y => (congrArg (backward A B φ) (fwdH A B φ y)).trans (backH A B φ y))
    (by
      let T := (forward A B φ).comp (backward A B φ)
      have hg (x : G) : T (fromG A B φ x) = fromG A B φ x := by
        unfold T; rw [MonoidHom.comp_apply, backG, fwdG]
      have hh (y : H) : T (rightP A B φ y) = rightP A B φ y := by
        unfold T; rw [MonoidHom.comp_apply, backH, fwdH]
      refine amExt ?_ hh
      suffices t : T.comp (leftP A B φ) = leftP A B φ from DFunLike.congr_fun t
      refine amExt hg ?_
      intro z
      change T (leftP A B φ (middle A B φ z)) = leftP A B φ (middle A B φ z)
      rw [← SemidirectProduct.inl_left_mul_inr_right z]
      change T (leftP A B φ (middle A B φ (u A B φ z.left * v A B φ z.right))) = _
      simp only [map_mul]
      rw [← bridgeA, bridge, hg, hh])
end

section
variable {M : Type} [Group M]

lemma cyclic (x y : M) : IsConj (x*y) (y*x) :=
  isConj_iff.mpr ⟨y, by group⟩

variable {F : Bool → Type} [∀ i, Group (F i)] {C : Type} [Group C]
  (f : ∀ i, C →* F i)

def letter (a : Σ i, F i) : PushoutI f := of a.1 a.2
def val (l : List (Σ i, F i)) := (l.map (letter f)).prod

@[simp] lemma valNil : val f [] = 1 := rfl
@[simp] lemma valCons (a : Σ i, F i) (l) : val f (a :: l) = letter f a * val f l := rfl
@[simp] lemma valApp (l m) : val f (l ++ m) = val f l * val f m := by
  simp [val]

lemma represent (x : PushoutI f) : ∃ l, val f l = x := by
  induction x using PushoutI.induction_on with
  | of i a => exact ⟨[⟨i,a⟩], by simp [letter]⟩
  | base c => exact ⟨[⟨false,f false c⟩], by simp [letter,of_apply_eq_base]⟩
  | mul x y hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨m,rfl⟩ := hy
    exact ⟨l ++ m, valApp _ _ _⟩

def adj (a b : Σ i, F i) : Prop := a.1 ≠ b.1 ∧ a.2 ∉ (f a.1).range

lemma shortChain (n : ℕ) (k : ℕ)
    (minimal : ∀ l, val f l ≠ 1 → val f l ^ n = 1 → k ≤ l.length)
    (l) (hl : l.length = k) (hne : val f l ≠ 1) (hp : val f l ^ n = 1) :
    l.IsChain (adj f) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  rintro ⟨i,a⟩ ⟨j,b⟩ p s rfl
  have bad (c) (hc : letter f c = letter f ⟨i,a⟩ * letter f ⟨j,b⟩) : False := by
    have e : val f (p ++ c :: s) = val f (p ++ ⟨i,a⟩ :: ⟨j,b⟩ :: s) := by
      simp only [valApp,valCons,hc,mul_assoc]
    have := minimal _ (by rw [e]; exact hne) (by rw [e,hp])
    simp only [List.length_append,List.length_cons] at hl this
    omega
  constructor
  · change i ≠ j
    rintro rfl
    exact bad ⟨i,a*b⟩ (map_mul _ _ _)
  · rintro ⟨c,hc⟩
    change f i c = a at hc
    subst a
    exact bad ⟨j,f j c * b⟩ (by simp [letter,of_apply_eq_base])

lemma outside {l : List (Σ i, F i)} {a} (h : (l ++ [a]).IsChain (adj f)) :
    ∀ x ∈ l, x.2 ∉ (f x.1).range := by
  induction l with
  | nil => simp
  | cons b t ih =>
    have hb : b.2 ∉ (f b.1).range := by
      cases t <;> exact (List.isChain_cons_cons.mp h).1.2
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact hb
    · exact ih (List.isChain_cons.mp h).2 x ht

lemma repeats {a : Σ i, F i} {t} (h : ((a :: t) ++ [a]).IsChain (adj f)) (n : ℕ) :
    ∃ l, (l ++ [a]).IsChain (adj f) ∧ val f l = val f (a :: t) ^ (n+1) ∧ l ≠ [] := by
  induction n with
  | zero => exact ⟨a :: t,h,by rw [pow_one],by simp⟩
  | succ n ih =>
    obtain ⟨l,hl,e,_⟩ := ih
    refine ⟨l ++ (a :: t), ?_, by rw [valApp,e,pow_succ _ (n+1)],by simp⟩
    rw [List.append_assoc]
    exact List.isChain_split.mpr ⟨hl,h⟩

lemma torsFactor (hf : ∀ i, Function.Injective (f i)) (ht : HasTorsion (PushoutI f)) :
    ∃ i, HasTorsion (F i) := by
  classical
  obtain ⟨x,hx,n,hn,hp⟩ := ht
  obtain ⟨w,rfl⟩ := represent f x
  have ex : ∃ k : ℕ, ∃ l : List (Σ i, F i), l.length = k ∧ val f l ≠ 1 ∧ val f l ^ n = 1 :=
    ⟨_,w,rfl,hx,hp⟩
  have hm (l) (h : val f l ≠ 1) (p : val f l ^ n = 1) : Nat.find ex ≤ l.length :=
    Nat.find_min' ex ⟨l,rfl,h,p⟩
  obtain ⟨l,hl,he,ep⟩ := Nat.find_spec ex
  cases l with
  | nil => exact (he rfl).elim
  | cons a t =>
    cases t with
    | nil =>
      simp only [valCons,valNil,mul_one,letter] at he ep
      exact ⟨a.1,a.2, fun e => he (by rw [e,map_one]), n,hn,
        of_injective hf a.1 (by rw [map_pow,ep,map_one])⟩
    | cons b t =>
      have h₁ := shortChain f n _ hm _ hl he ep
      have rot : IsConj (val f (a :: b :: t)) (val f ((b :: t) ++ [a])) := by
        simp only [valApp,valCons,valNil,mul_one]
        exact cyclic _ _
      have h₂ := shortChain f n _ hm ((b :: t) ++ [a]) (by simpa using hl)
        (fun e => he (isConj_one_left.mp (by rw [← e]; exact rot)))
        (isConj_one_right.mp (by have hh := rot.pow n; rw [ep] at hh; exact hh))
      have hc : ((a :: b :: t) ++ [a]).IsChain (adj f) :=
        List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h₁).1,h₂⟩
      obtain _ | n := n
      · exact (hn rfl).elim
      obtain ⟨r,hr,er,ne⟩ := repeats f hc n
      have ho := outside f hr
      let W : CoprodI.Word F := ⟨r, fun z hz e => ho z hz (e.symm ▸ (f z.1).range.one_mem),
        hr.left_of_append.imp (fun _ _ h => h.1)⟩
      have red : Reduced f W := ho
      have eq : ofCoprodI (φ := f) W.prod = val f r := by
        simp [W,CoprodI.Word.prod,map_list_prod,List.map_map,Function.comp_def,val]
        rfl
      have empty := red.eq_empty_of_mem_range hf (by rw [eq,er,ep]; exact Subgroup.one_mem _)
      exact (ne (congrArg CoprodI.Word.toList empty)).elim
end

lemma torsAm {X Y C : Type} [Group X] [Group Y] [Group C]
    {f : C →* X} {g : C →* Y} (hf : Function.Injective f) (hg : Function.Injective g) :
    HasTorsion (Am f g) ↔ HasTorsion X ∨ HasTorsion Y := by
  have h := injLegs hf hg
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := torsFactor _ h ht
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · intro ht
    cases ht with
    | inl t => exact torsMap _ (of_injective h false) t
    | inr t => exact torsMap _ (of_injective h true) t

section
variable {G H : Type} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H)
  (φ : B →* MulAut A)

lemma injFirst : ∀ i, Function.Injective (first A B φ i) :=
  injLegs A.subtype_injective SemidirectProduct.inl_injective

lemma injEdge : Function.Injective (edge A B φ) :=
  (of_injective (injFirst A B φ) true).comp SemidirectProduct.inr_injective

lemma torsSemi : HasTorsion (A ⋊[φ] B) → HasTorsion G ∨ HasTorsion H := by
  rintro ⟨x,hx,n,hn,hp⟩
  by_cases h : x.right = 1
  · have e : u A B φ x.left = x := by
      simpa [u,h] using SemidirectProduct.inl_left_mul_inr_right x
    refine Or.inl (torsMap A.subtype A.subtype_injective ⟨x.left,?_,n,hn,?_⟩)
    · intro l
      exact hx (e.symm.trans (by rw [l,map_one]))
    · apply (show Function.Injective (u A B φ) from SemidirectProduct.inl_injective)
      rw [map_pow,e,hp,map_one]
  · refine Or.inr (torsMap B.subtype B.subtype_injective ⟨x.right,h,n,hn,?_⟩)
    change (SemidirectProduct.rightHom x) ^ n = 1
    rw [← map_pow,hp,map_one]

lemma torsK : HasTorsion (K A B φ) ↔ HasTorsion G ∨ HasTorsion H := by
  let E := iso A B φ
  have h : HasTorsion (K A B φ) ↔ HasTorsion (P A B φ) :=
    ⟨torsMap E.toMonoidHom E.injective, torsMap E.symm.toMonoidHom E.symm.injective⟩
  rw [h, torsAm (injEdge A B φ) B.subtype_injective,
    torsAm (f := A.subtype) (g := u A B φ) A.subtype_injective SemidirectProduct.inl_injective]
  exact ⟨fun h => h.elim (fun t => t.elim Or.inl (torsSemi A B φ)) Or.inr,
    fun h => h.imp Or.inl id⟩

lemma moves (d : NormalWord.Transversal (first A B φ))
    (e : NormalWord.Transversal (second A B φ)) (s t : NormalWord e) :
    IsConj s.prod t.prod ↔ Relation.ReflTransGen (Move A B φ d e) s t := by
  classical
  let N : P A B φ ≃ NormalWord e := NormalWord.equiv
  let D : PushoutI (first A B φ) ≃ NormalWord d := NormalWord.equiv
  have pn (z) : (N z).prod = z := N.symm_apply_apply z
  have pd (z) : (D z).prod = z := D.symm_apply_apply z
  constructor
  · intro h
    obtain ⟨z,hz⟩ := isConj_iff.mp h
    obtain ⟨l,rfl⟩ := represent (second A B φ) z
    clear h
    induction l generalizing t with
    | nil =>
      have eq : s = t := NormalWord.prod_injective (by simpa using hz)
      rw [eq]
    | cons a l ih =>
      let y := val (second A B φ) l * s.prod * (val (second A B φ) l)⁻¹
      let z := letter (second A B φ) a
      refine .tail (ih (N y) (pn y).symm) ⟨z⁻¹,?_,N (z*y),?_,?_⟩
      · rcases a with ⟨_ | _,g⟩
        · left
          refine ⟨D ((g : PushoutI (first A B φ))⁻¹), ?_⟩
          rw [pd]
          exact (map_inv (leftP A B φ) g).symm
        · right
          refine ⟨(g : H)⁻¹, ?_⟩
          exact (map_inv (rightP A B φ) g).symm
      · rw [pn,pn,inv_mul_cancel_left]
      · rw [pn,← hz,valCons]
        unfold y z
        group
  · intro h
    induction h with
    | refl => exact IsConj.refl _
    | tail _ step ih =>
      obtain ⟨z,_,w,h₁,h₂⟩ := step
      apply ih.trans
      rw [h₁,h₂]
      exact cyclic _ _

end
end OMA.S_mo_75816_c2

open OMA.S_mo_75816_c2 Monoid Monoid.PushoutI

theorem OMA.solution : type_of% @OMA.S_mo_75816_c2.main := by
  classical
  intro G H _ _ A B φ
  let E := iso A B φ
  refine ⟨torsK A B φ,E,fwdG A B φ,fwdH A B φ,?_⟩
  obtain ⟨d⟩ := NormalWord.transversal_nonempty _ (injFirst A B φ)
  obtain ⟨e⟩ := NormalWord.transversal_nonempty (second A B φ)
    (injLegs (injEdge A B φ) B.subtype_injective)
  let D : PushoutI (first A B φ) ≃ NormalWord d := NormalWord.equiv
  let N : P A B φ ≃ NormalWord e := NormalWord.equiv
  let nf := E.toEquiv.trans N
  have pn (x) : (nf x).prod = E x := N.symm_apply_apply _
  refine ⟨d,e,?_,nf,pn,?_⟩
  · intro x
    exact ⟨D x,D.symm_apply_apply x,fun w hw =>
      NormalWord.prod_injective (hw.trans (D.symm_apply_apply x).symm)⟩
  intro x y
  constructor
  · rw [← moves,pn,pn]
    exact ⟨E.toMonoidHom.map_isConj,fun h => by
      have hh := E.symm.toMonoidHom.map_isConj h
      simpa using hh⟩
  · have pc (a b) : (combine A B φ e (nf a) (nf b)).prod = E (a*b) := by
      unfold combine
      rw [NormalWord.prod_smul,pn,pn,map_mul]
    rw [← NormalWord.prod_injective.eq_iff,pc,pc,E.injective.eq_iff]
    exact Iff.rfl
