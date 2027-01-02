import OMAStatements.S_mo_239382
import Mathlib

-- Credit: @kumagi
-- Source: https://mathoverflow.net/questions/239382

/-!
A line of a plane of order q has q+1 points. After choosing three centres off
the line, use its points as the shared labels of three pencils. The profile of
x records which rays contain x. At a centre the entire corresponding pencil
is recorded. The only permutation to search for then acts on q+1 labels.
-/

namespace OMA.R_mo_239382_R2

open OMA.S_mo_239382
open Configuration Configuration.Nondegenerate Configuration.HasLines Configuration.HasPoints


/-- Single-line labels suffice to distinguish all the points. -/
def H1 : Prop := ∀ A : IncidenceTable, IsPlane A →
  let ray := fun (C : IncidenceTable) (c : Fin 3 → Fin C.pointCount)
      (x : Fin C.pointCount) (i : Fin 3) (t : Fin C.pointCount) =>
    ∃ m, C.entry (c i) m = true ∧ C.entry t m = true ∧ C.entry x m = true
  ∃ (l : Fin A.lineCount) (c : Fin 3 → Fin A.pointCount),
    Function.Injective (fun x i (t : {p // A.entry p l = true}) => ray A c x i t.val)

/-- Find a match under a single relabelling of the common alphabet. The
conditions after fixing the source frame and guessing the target frame and e are scans of finite tables.
No simultaneous choice of a point permutation or line permutation is required. -/
def H2 : Prop :=
  ∃ test : List Bool → Bool,
    ∃ M : Turing.TM2ComputableInPolyTime (fun w : List Bool => w)
        (fun b : Bool => [b]) test,
      (∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
      ∀ A B : IncidenceTable, IsPlane A → IsPlane B →
        let ray := fun (C : IncidenceTable) (c : Fin 3 → Fin C.pointCount)
            (x : Fin C.pointCount) (i : Fin 3) (t : Fin C.pointCount) =>
          ∃ m, C.entry (c i) m = true ∧ C.entry t m = true ∧ C.entry x m = true
        ∀ (l : Fin A.lineCount) (c : Fin 3 → Fin A.pointCount),
          let F := fun x i (t : {p // A.entry p l = true}) => ray A c x i t.val
          Function.Injective F →
          (test (encode A ++ encode B) = true ↔
            A.pointCount = B.pointCount ∧ A.lineCount = B.lineCount ∧
            ∃ (m : Fin B.lineCount) (d : Fin 3 → Fin B.pointCount)
              (e : {p // A.entry p l = true} ≃ {p // B.entry p m = true}),
              let G := fun y i (t : {p // A.entry p l = true}) => ray B d y i (e t).val
              (∀ x, ∃ y, F x = G y) ∧
              ∀ r, ∃ s, ∀ x y, F x = G y → A.entry x r = B.entry y s)


section
variable {P L : Type} [Membership P L] [ProjectivePlane P L]

lemma three_on [Finite P] [Finite L] (l : L) (a b : P) : ∃ c : P, c ∈ l ∧ c ≠ a ∧ c ≠ b := by
  classical
  have h := ProjectivePlane.two_lt_pointCount P l
  change 2 < Nat.card {p : P // p ∈ l} at h
  let _ := Fintype.ofFinite {p : P // p ∈ l}
  rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff] at h
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,hxy,hxz,hyz⟩ := h
  simp only [Ne, Subtype.mk.injEq] at hxy hxz hyz
  by_contra! hn
  have f : ∀ p : P, p ∈ l → p = a ∨ p = b := fun p hp => or_iff_not_imp_left.mpr (hn p hp)
  rcases f x hx with h|h <;> rcases f y hy with g|g <;> rcases f z hz with t|t <;> grind

/-- A triangle entirely off an axis exists, including for the Fano plane.
Use a third point of the auxiliary line avoiding its two intersections. -/
lemma triangle (P L : Type) [Membership P L] [ProjectivePlane P L] [Finite P] [Finite L] :
    ∃ (l : L) (c : Fin 3 → P), (∀ i, c i ∉ l) ∧ ∀ m : L, ¬ ∀ i, c i ∈ m := by
  obtain ⟨_,a,b,l,m,r,_,_,hal,ham,har,hbl,hbm,hbr⟩ :=
    @ProjectivePlane.exists_config P L _ _
  have hrl : r ≠ l := fun e => hal (e ▸ har)
  have hrm : r ≠ m := fun e => hbr (e.symm ▸ hbm)
  obtain ⟨z,hzr,hza,hzu⟩ := three_on r a (mkPoint hrl)
  have hzl : z ∉ l := fun hz =>
    hzu ((eq_or_eq hzr (mkPoint_ax hrl).1 hz (mkPoint_ax hrl).2).resolve_right hrl)
  have hzm : z ∉ m := fun hz => hza ((eq_or_eq hzr har hz ham).resolve_right hrm)
  refine ⟨l, ![a,b,z], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hal
    · exact hbl
    · exact hzl
  · intro s hs
    have hab : a ≠ b := fun e => hbr (e ▸ har)
    have he : m = s := (eq_or_eq ham hbm (hs 0) (hs 1)).resolve_left hab
    apply hzm
    rw [he]
    exact hs 2

/-- A centre not on xy separates x and y. Intersect its ray to x with
the axis to get a label of a ray containing x but not y. -/
lemma separate {l : L} {a x y : P} (ha : a ∉ l) (hxy : x ≠ y)
    (hoff : a ∉ mkLine (L := L) hxy) :
    ∃ t : {t : P // t ∈ l},
      (∃ m : L, a ∈ m ∧ t.val ∈ m ∧ x ∈ m) ∧
      ¬ (∃ m : L, a ∈ m ∧ t.val ∈ m ∧ y ∈ m) := by
  have hax : a ≠ x := fun e => hoff (e.symm ▸ (mkLine_ax (L := L) hxy).1)
  let s := mkLine (L := L) hax
  have has : a ∈ s := (mkLine_ax hax).1
  have hxs : x ∈ s := (mkLine_ax hax).2
  have hsl : s ≠ l := fun e => ha (e ▸ has)
  let t := mkPoint (P := P) hsl
  have hts : t ∈ s := (mkPoint_ax hsl).1
  have htl : t ∈ l := (mkPoint_ax hsl).2
  refine ⟨⟨t,htl⟩, ⟨s,has,hts,hxs⟩, ?_⟩
  rintro ⟨m,ham,htm,hym⟩
  have hat : a ≠ t := fun e => ha (e.symm ▸ htl)
  have he : s = m := (eq_or_eq has hts ham htm).resolve_left hat
  have hys : y ∈ s := he.symm ▸ hym
  have eq : s = mkLine (L := L) hxy :=
    (eq_or_eq hxs hys (mkLine_ax hxy).1 (mkLine_ax hxy).2).resolve_left hxy
  exact hoff (eq ▸ has)
end


theorem frames : H1 := by
  intro A h
  let _ : Membership (Fin A.pointCount) (Fin A.lineCount) := ⟨fun l p => A.entry p l = true⟩
  let _ : ProjectivePlane (Fin A.pointCount) (Fin A.lineCount) := h.some
  obtain ⟨l,c,hc,hn⟩ := triangle (Fin A.pointCount) (Fin A.lineCount)
  refine ⟨l,c,?_⟩
  intro x y he
  by_contra hxy
  apply hn (mkLine hxy)
  intro i
  by_contra hoff
  obtain ⟨t,hx,hy⟩ := separate (hc i) hxy hoff
  exact hy ((congrFun (congrFun he i) t).mp hx)

/-- The alphabet has q+1 labels, compared with q²+q+1 points. -/
theorem label_count (A : IncidenceTable) (h : IsPlane A) (l : Fin A.lineCount) :
    ∃ q : ℕ, 1 < q ∧ A.pointCount = q^2 + q + 1 ∧
      Nat.card {p // A.entry p l = true} = q+1 := by
  let _ : Membership (Fin A.pointCount) (Fin A.lineCount) := ⟨fun s p => A.entry p s = true⟩
  let _ : ProjectivePlane (Fin A.pointCount) (Fin A.lineCount) := h.some
  refine ⟨ProjectivePlane.order (Fin A.pointCount) (Fin A.lineCount),
    ProjectivePlane.one_lt_order _ _, ?_, ProjectivePlane.pointCount_eq (Fin A.pointCount) l⟩
  simpa only [Fintype.card_fin] using
    ProjectivePlane.card_points (Fin A.pointCount) (Fin A.lineCount)

lemma line_ext (A : IncidenceTable) (h : IsPlane A) {l m : Fin A.lineCount}
    (he : ∀ x, A.entry x l = A.entry x m) : l = m := by
  let _ : Membership (Fin A.pointCount) (Fin A.lineCount) := ⟨fun s p => A.entry p s = true⟩
  let _ : ProjectivePlane (Fin A.pointCount) (Fin A.lineCount) := h.some
  obtain ⟨a,_,_,_,_,_,_⟩ := @ProjectivePlane.exists_config (Fin A.pointCount) (Fin A.lineCount) _ _
  obtain ⟨x,hx,_⟩ := three_on l a a
  obtain ⟨y,hy,hne,_⟩ := three_on l x x
  have tr : ∀ p : Fin A.pointCount, p ∈ l → p ∈ m := fun p hp =>
    (he p).symm.trans hp
  exact (eq_or_eq hy hx (tr y hy) (tr x hx)).resolve_left hne


/-- The local matching conditions produce a unique pair of global bijections.
This also applies to arbitrary profile types and arbitrary target tables. -/
theorem recover {A B : IncidenceTable} (h : IsPlane A)
    (hp : A.pointCount = B.pointCount) (hl : A.lineCount = B.lineCount)
    {α : Type} {F : Fin A.pointCount → α} {G : Fin B.pointCount → α}
    (hf : Function.Injective F) (ht : ∀ x, ∃ y, F x = G y)
    (hr : ∀ r, ∃ s, ∀ x y, F x = G y → A.entry x r = B.entry y s) :
    ∃! u : (Fin A.pointCount ≃ Fin B.pointCount) × (Fin A.lineCount ≃ Fin B.lineCount),
      (∀ x, F x = G (u.1 x)) ∧ ∀ x r, A.entry x r = B.entry (u.1 x) (u.2 r) := by
  choose p hP using ht
  choose l hL using hr
  have pi : Function.Injective p := by
    intro x y e
    apply hf
    rw [hP x, hP y, e]
  have li : Function.Injective l := by
    intro r s e
    apply line_ext A h
    intro x
    rw [hL r x _ (hP x), hL s x _ (hP x), e]
  have pb := (Fintype.bijective_iff_injective_and_card p).2
    ⟨pi, by simpa only [Fintype.card_fin] using hp⟩
  have lb := (Fintype.bijective_iff_injective_and_card l).2
    ⟨li, by simpa only [Fintype.card_fin] using hl⟩
  refine ⟨(Equiv.ofBijective p pb, Equiv.ofBijective l lb),
    ⟨hP, fun x r => hL r x _ (hP x)⟩, ?_⟩
  rintro ⟨q,m⟩ ⟨hq,hm⟩
  have same : ∀ x, q x = p x := by
    intro x
    obtain ⟨z,hz⟩ := pb.2 (q x)
    have he : F z = F x := (hP z).trans ((congrArg G hz).trans (hq x).symm)
    exact hz.symm.trans (congrArg p (hf he))
  apply Prod.ext (Equiv.ext same)
  apply Equiv.ext
  intro r
  obtain ⟨s,hs⟩ := lb.2 (m r)
  have he : s = r := by
    apply line_ext A h
    intro x
    exact (hL s x _ (hP x)).trans (by rw [hs, ← same]; exact (hm x r).symm)
  exact hs.symm.trans (congrArg l he)


lemma transported {A B : IncidenceTable}
    (p : Fin A.pointCount ≃ Fin B.pointCount) (l : Fin A.lineCount ≃ Fin B.lineCount)
    (he : ∀ x r, A.entry x r = B.entry (p x) (l r))
    (a : Fin A.lineCount) (c : Fin 3 → Fin A.pointCount) (x : Fin A.pointCount) :
    let ray := fun (C : IncidenceTable) (c : Fin 3 → Fin C.pointCount)
        (x : Fin C.pointCount) (i : Fin 3) (t : Fin C.pointCount) =>
      ∃ m, C.entry (c i) m = true ∧ C.entry t m = true ∧ C.entry x m = true
    (fun i (t : {z // A.entry z a = true}) => ray A c x i t.val) =
      (fun i t => ray B (p ∘ c) (p x) i (p t.val)) := by
  funext i t
  apply propext
  constructor
  · rintro ⟨m,h1,h2,h3⟩
    exact ⟨l m,(he _ _).symm.trans h1,(he _ _).symm.trans h2,(he _ _).symm.trans h3⟩
  · rintro ⟨s,h1,h2,h3⟩
    obtain ⟨m,rfl⟩ := l.surjective s
    exact ⟨m,(he _ _).trans h1,(he _ _).trans h2,(he _ _).trans h3⟩

/-- For a fixed separating frame, the images of its three centres and
of the points of its axis determine the entire isomorphism. -/
theorem rigid {A B : IncidenceTable} (h : IsPlane A)
    (a : Fin A.lineCount) (c : Fin 3 → Fin A.pointCount)
    (hf : Function.Injective (fun x i (t : {z // A.entry z a = true}) =>
      ∃ m, A.entry (c i) m = true ∧ A.entry t.val m = true ∧ A.entry x m = true))
    (p q : Fin A.pointCount ≃ Fin B.pointCount) (l m : Fin A.lineCount ≃ Fin B.lineCount)
    (hp : ∀ x r, A.entry x r = B.entry (p x) (l r))
    (hq : ∀ x r, A.entry x r = B.entry (q x) (m r))
    (hc : ∀ i, p (c i) = q (c i)) (ht : ∀ t, A.entry t a = true → p t = q t) :
    p = q ∧ l = m := by
  have he : p = q := by
    apply Equiv.ext
    intro x
    obtain ⟨y,hy⟩ := q.surjective (p x)
    have hxy : x = y := by
      apply hf
      refine (transported p l hp a c x).trans (Eq.trans ?_ (transported q m hq a c y).symm)
      funext i t
      simp only [Function.comp_apply, hc i, ht _ t.property, hy]
    exact hy.symm.trans (congrArg q hxy.symm)
  subst q
  refine ⟨rfl, ?_⟩
  apply Equiv.ext
  intro r
  obtain ⟨s,hs⟩ := l.surjective (m r)
  have es : s = r := line_ext A h fun x => (hp x s).trans (by rw [hs]; exact (hq x r).symm)
  exact (congrArg l es.symm).trans hs

theorem main : H1 → H2 → type_of% @OMA.S_mo_239382.main := by
  rintro hf ⟨test,M,hM,ht⟩
  refine ⟨test,M,hM,?_⟩
  intro A B ha hb
  obtain ⟨a,c,hc⟩ := hf A ha
  refine (ht A B ha hb a c hc).trans ?_
  constructor
  · rintro ⟨hp,hl,b,d,e,hp',hl'⟩
    obtain ⟨⟨p,l⟩,⟨_,h⟩,_⟩ := recover ha hp hl hc hp' hl'
    exact ⟨p,l,h⟩
  · rintro ⟨p,l,he⟩
    let e : {x // A.entry x a = true} ≃ {y // B.entry y (l a) = true} :=
      p.subtypeEquiv (fun x => by rw [he x a])
    refine ⟨by simpa only [Fintype.card_fin] using Fintype.card_congr p,
      by simpa only [Fintype.card_fin] using Fintype.card_congr l,
      l a,p ∘ c,e,⟨fun x => ⟨p x, transported p l he a c x⟩, ?_⟩⟩
    intro r
    refine ⟨l r,?_⟩
    intro x y hxy
    obtain ⟨z,rfl⟩ := p.surjective y
    have hx : x = z := hc (hxy.trans (transported p l he a c z).symm)
    exact hx.symm ▸ he x r

end OMA.R_mo_239382_R2

