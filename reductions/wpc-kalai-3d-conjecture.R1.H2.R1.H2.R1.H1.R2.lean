import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-! Reduce to ternary patterns on a subspace of a bounded coordinate
space. A minimal norming family removes all redundant coordinates. -/
-- Credit: @kumagi
namespace OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1_H1_R2
open Finset Module OMA.S_wpc_kalai_3d_conjecture
open scoped Classical


/-- Irredundancy supplies both signs on every singleton, and a full
space supplies every ternary word. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (L : Submodule ℝ (ι → ℝ)),
    (∀ i : ι, ∃ v ∈ L, v i = 1 ∧ ∀ j, j ≠ i → |v j| < 1) →
    let A := {a : ι → Option Bool | ∃ v ∈ L, (∀ i, |v i| ≤ 1) ∧
      ∀ i, a i = if v i = 1 then some true else if v i = -1 then some false else none}
    2 * Fintype.card ι + 1 ≤ A.ncard ∧
    (finrank ℝ L = Fintype.card ι → A.ncard = 3 ^ Fintype.card ι)

/-- A bounded subspace problem. Coordinates with redundant slab
inequalities are excluded, and the dimension is strictly less than
the number of coordinates. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (L : Submodule ℝ (ι → ℝ)),
    6 ≤ finrank ℝ L → finrank ℝ L ≤ 300 → finrank ℝ L < Fintype.card ι →
    2 * Fintype.card ι + 1 < 3 ^ finrank ℝ L →
    (∀ i : ι, ∃ v ∈ L, v i = 1 ∧ ∀ j, j ≠ i → |v j| < 1) →
    3 ^ finrank ℝ L ≤ ({a : ι → Option Bool | ∃ v ∈ L, (∀ i, |v i| ≤ 1) ∧
      ∀ i, a i = if v i = 1 then some true else if v i = -1 then some false else none}).ncard

lemma inactive {x : ℝ} (h : |x| < 1) :
    (if x = 1 then some true else if x = -1 then some false else none) = none := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  rw [if_neg b.ne, if_neg a.ne']

theorem elementary : H1 := by
  intro ι inst L h A
  constructor
  · let code : Option (ι × Bool) → ι → Option Bool
      | none => fun _ => none
      | some (i,b) => fun j => if j = i then some b else none
    have inj : Function.Injective code := by
      rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) e
      · rfl
      · simpa [code] using congrFun e j
      · simpa [code] using congrFun e i
      · by_cases ne : i = j
        · subst j
          have eq : b = c := by simpa [code] using congrFun e i
          rw [eq]
        · have := congrFun e i
          simp [code,ne] at this
    have sub : Set.range code ⊆ A := by
      rintro _ ⟨(_ | ⟨i,b⟩),rfl⟩
      · exact ⟨0,L.zero_mem,by simp,by simp [code]⟩
      obtain ⟨v,hv,a,hb⟩ := h i
      have bd (j) : |v j| ≤ 1 := by
        by_cases e : j = i
        · simp [e,a]
        exact (hb j e).le
      cases b
      · refine ⟨-v,L.neg_mem hv,by simpa using bd,?_⟩
        intro j
        by_cases e : j = i
        · norm_num [code,e,a]
        simp only [code, if_neg e, Pi.neg_apply]
        exact (inactive (by simpa using hb j e : |(-v j)| < 1)).symm
      · refine ⟨v,hv,bd,?_⟩
        intro j
        by_cases e : j = i
        · simp [code,e,a]
        simp only [code, if_neg e]
        exact (inactive (hb j e)).symm
    have n := Set.ncard_le_ncard sub
    rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card] at n
    simpa [mul_comm] using n
  intro full
  have top : L = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_pi,full])
  have all : A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    let v := fun i => match a i with
      | none => (0 : ℝ)
      | some true => 1
      | some false => -1
    refine ⟨v,by rw [top]; exact Submodule.mem_top,?_,?_⟩
    · intro i
      rcases e : a i with _ | (_|_) <;> norm_num [v,e]
    intro i
    rcases e : a i with _ | (_|_) <;> norm_num [v,e]
  rw [all,Set.ncard_univ,Nat.card_eq_fintype_card]
  simp


lemma select {V : Type} [AddCommGroup V] [Module ℝ V] (S : Finset V) :
    let P := convexHull ℝ (S : Set V)
    ∃ T ⊆ S,
      (∀ f : V →ₗ[ℝ] ℝ, ∀ t : ℝ, 0 ≤ t → (∀ x ∈ T, |f x| ≤ t) →
        ∀ y ∈ P, |f y| ≤ t) ∧
      (∀ x ∈ T, ∃ f : V →ₗ[ℝ] ℝ, f x = 1 ∧ ∀ y ∈ T, y ≠ x → |f y| < 1) := by
  intro P
  let good := fun T : Finset V => ∀ f : V →ₗ[ℝ] ℝ, ∀ t : ℝ, 0 ≤ t →
    (∀ x ∈ T, |f x| ≤ t) → ∀ y ∈ P, |f y| ≤ t
  have start : good S := by
    intro f t _ h y hy
    have sub : (S : Set V) ⊆ f ⁻¹' Set.Icc (-t) t := fun x hx => abs_le.mp (h x hx)
    exact abs_le.mpr (convexHull_min sub ((convex_Icc _ _).linear_preimage f) hy)
  obtain ⟨T,mem,low⟩ := exists_min_image (S.powerset.filter good) Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),start⟩⟩
  obtain ⟨sub,norm⟩ := mem_filter.mp mem
  have inc := mem_powerset.mp sub
  refine ⟨T,inc,norm,?_⟩
  intro x hx
  have bad : ¬good (T.erase x) := by
    intro h
    have b := low _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x T).trans inc),h⟩)
    exact (card_erase_lt_of_mem hx).not_ge b
  unfold good at bad
  push Not at bad
  obtain ⟨f,t,ht,hf,z,hz,gt⟩ := bad
  have dom : t < |f x| := by
    by_contra! le
    refine gt.not_ge (norm f t ht (fun y hy => ?_) z hz)
    by_cases e : y = x
    · exact e.symm ▸ le
    exact hf y (mem_erase.mpr ⟨e,hy⟩)
  have pos : 0 < |f x| := ht.trans_lt dom
  refine ⟨(f x)⁻¹ • f,?_,?_⟩
  · exact inv_mul_cancel₀ (abs_pos.mp pos)
  intro y hy ne
  change |(f x)⁻¹ * f y| < 1
  rw [abs_mul,abs_inv,inv_mul_lt_iff₀ pos,mul_one]
  exact (hf y (mem_erase.mpr ⟨ne,hy⟩)).trans_lt dom

lemma eval_inj {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hint : (interior P).Nonempty) (T : Finset (EuclideanSpace ℝ (Fin d)))
    (bound : ∀ f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, ∀ t : ℝ, 0 ≤ t →
      (∀ x ∈ T, |f x| ≤ t) → ∀ y ∈ P, |f y| ≤ t)
    (A : (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) →ₗ[ℝ] (T → ℝ))
    (ev : ∀ f i, A f i = f i.val) : Function.Injective A := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f h
  have van (x) (hx : x ∈ T) : |f x| ≤ 0 := by
    rw [← show A f ⟨x,hx⟩ = f x from ev f _,h]
    simp
  have sub : P ⊆ (LinearMap.ker f : Set _) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (abs_nonpos_iff.mp (bound f 0 le_rfl van x hx))
  exact LinearMap.ker_eq_top.mp ((LinearMap.ker f).eq_top_of_nonempty_interior'
    (hint.mono (interior_mono sub)))


/-- A norming set can be much smaller than the input list. Every word
on it is read off a face by testing membership of the signed generators.
The all-interior word uses the whole polytope. -/
lemma transfer {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (ne : P.Nonempty) (sym : ∀ x ∈ P, -x ∈ P) (fin : (nonemptyFaces P).Finite)
    {ι : Type} [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin d)) (mem : ∀ i, u i ∈ P)
    (L : Submodule ℝ (ι → ℝ))
    (lift : ∀ v ∈ L, (∀ i, |v i| ≤ 1) →
      ∃ f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, (∀ i, f (u i) = v i) ∧ ∀ y ∈ P, |f y| ≤ 1) :
    ({a : ι → Option Bool | ∃ v ∈ L, (∀ i, |v i| ≤ 1) ∧
      ∀ i, a i = if v i = 1 then some true else if v i = -1 then some false else none}).ncard ≤
      (nonemptyFaces P).ncard := by
  let read := fun F : Set (EuclideanSpace ℝ (Fin d)) => fun i : ι =>
    if F = P then none else if u i ∈ F then some true else if -u i ∈ F then some false else none
  refine le_trans (Set.ncard_le_ncard ?_ (fin.image read)) (Set.ncard_image_le fin)
  rintro a ⟨v,hv,hb,ha⟩
  obtain ⟨f,ev,bd⟩ := lift v hv hb
  by_cases hit : ∃ y ∈ P, f y = 1
  · obtain ⟨y,hy,one⟩ := hit
    let F := {x ∈ P | f x = 1}
    have face : F ∈ nonemptyFaces P := by
      refine ⟨⟨y,hy,one⟩,fun _ => ⟨LinearMap.toContinuousLinearMap f,?_⟩⟩
      ext x
      change (x ∈ P ∧ f x = 1) ↔ (x ∈ P ∧ ∀ z ∈ P, f z ≤ f x)
      constructor
      · rintro ⟨hx,e⟩
        exact ⟨hx,fun z hz => ((abs_le.mp (bd z hz)).2).trans_eq e.symm⟩
      rintro ⟨hx,mx⟩
      exact ⟨hx,le_antisymm (abs_le.mp (bd x hx)).2 (one ▸ mx y hy)⟩
    have proper : F ≠ P := by
      intro e
      have minus : -y ∈ F := e.symm ▸ sym y hy
      have hh : f (-y) = 1 := minus.2
      rw [map_neg,one] at hh
      norm_num at hh
    refine ⟨F,face,?_⟩
    funext i
    have pos : u i ∈ F ↔ v i = 1 := by simp [F,mem i,ev]
    have neg : -u i ∈ F ↔ v i = -1 := by
      simp [F,sym _ (mem i),ev,neg_eq_iff_eq_neg]
    simp only [read, if_neg proper, pos, neg, ha]
  push Not at hit
  refine ⟨P,⟨ne,IsExposed.refl _⟩,?_⟩
  funext i
  have a1 : v i ≠ 1 := by rw [← ev]; exact hit _ (mem i)
  have a2 : v i ≠ -1 := by
    intro h
    apply hit _ (sym _ (mem i))
    rw [map_neg,ev,h,neg_neg]
  simp [read,ha i,a1,a2]


/-- A norming family determines the original body even when the input
list S contains arbitrarily many interior points. -/
lemma reconstruct {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (cv : Convex ℝ P) (sym : ∀ x ∈ P, -x ∈ P)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (sub : (T : Set _) ⊆ P) (nt : T.Nonempty)
    (bd : ∀ f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, ∀ t : ℝ, 0 ≤ t →
      (∀ x ∈ T, |f x| ≤ t) → ∀ y ∈ P, |f y| ≤ t) :
    P = convexHull ℝ ((T : Set _) ∪ (fun x : EuclideanSpace ℝ (Fin d) => -x) '' (T : Set _)) := by
  let U := (T : Set _) ∪ (fun x : EuclideanSpace ℝ (Fin d) => -x) '' (T : Set _)
  have fu : U.Finite := T.finite_toSet.union (T.finite_toSet.image _)
  refine Set.Subset.antisymm ?_ (convexHull_min (Set.union_subset sub ?_) cv)
  · intro y hy
    by_contra bad
    obtain ⟨f,u,hf,gt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ U)
      (fu.isCompact_convexHull ℝ).isClosed bad
    have a (x) (hx : x ∈ T) : |f x| < u := by
      have l := hf x (subset_convexHull ℝ U (Or.inl hx))
      have r := hf (-x) (subset_convexHull ℝ U (Or.inr ⟨x,hx,rfl⟩))
      rw [map_neg] at r
      exact abs_lt.mpr ⟨by linarith,l⟩
    obtain ⟨x,hx⟩ := nt
    have b := bd f.toLinearMap u ((abs_nonneg _).trans (a x hx).le)
      (fun z hz => (a z hz).le) y hy
    exact gt.not_ge (abs_le.mp b).2
  · rintro _ ⟨x,hx,rfl⟩
    exact sym x (sub hx)

/-- On a convex hull, inclusion of traces on the generating set
already forces inclusion of the corresponding exposed faces. -/
lemma trace_le {d : ℕ} {P U F G : Set (EuclideanSpace ℝ (Fin d))}
    (gen : P = convexHull ℝ U) (cp : IsCompact P) (cv : Convex ℝ P)
    (hf : F ∈ nonemptyFaces P) (hg : G ∈ nonemptyFaces P)
    (incl : ∀ x ∈ U, x ∈ F → x ∈ G) : F ⊆ G := by
  have a : P.extremePoints ℝ ⊆ U := by rw [gen]; exact extremePoints_convexHull_subset
  have b : F.extremePoints ℝ ⊆ G :=
    fun x hx => incl x (a (hf.2.isExtreme.extremePoints_subset_extremePoints hx)) hx.1
  have r := closure_convexHull_extremePoints (hf.2.isCompact cp) (hf.2.convex cv)
  exact r ▸ (closure_minimal (convexHull_min b (hg.2.convex cv)) (hg.2.isCompact cp).isClosed)


/-- Normalize the exposing height of a proper face to one. -/
lemma normalize_face {d : ℕ} {P F : Set (EuclideanSpace ℝ (Fin d))}
    (sym : ∀ x ∈ P, -x ∈ P) (hf : F ∈ nonemptyFaces P) (ne : F ≠ P) :
    ∃ f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
      ∀ x ∈ P, |f x| ≤ 1 ∧ (x ∈ F ↔ f x = 1) := by
  obtain ⟨l,hl⟩ := hf.2 hf.1
  obtain ⟨y,hy⟩ := hf.1
  rw [hl] at hy
  have le (x) (hx : x ∈ P) : |l x| ≤ l y := by
    have h := hy.2 _ (sym _ hx)
    rw [map_neg] at h
    exact abs_le.mpr ⟨by linarith,hy.2 x hx⟩
  have pos : 0 < l y := by
    by_contra! b
    apply ne
    refine Set.Subset.antisymm hf.2.subset ?_
    intro x hx
    have z := abs_nonpos_iff.mp ((le x hx).trans b)
    rw [hl]
    exact ⟨hx, fun w hw => (hy.2 w hw).trans (b.trans_eq z.symm)⟩
  refine ⟨(l y)⁻¹ • l.toLinearMap,?_⟩
  intro x hx
  change |(l y)⁻¹ * l x| ≤ 1 ∧ (x ∈ F ↔ (l y)⁻¹ * l x = 1)
  rw [abs_mul,abs_inv,abs_of_pos pos,inv_mul_le_iff₀ pos,mul_one,mul_comm (l y)⁻¹ (l x),← div_eq_mul_inv,
    div_eq_one_iff_eq pos.ne',hl]
  exact ⟨le x hx,fun h => le_antisymm (hy.2 x hx) (h.2 y hy.1),
    fun e => ⟨hx,fun z hz => (hy.2 z hz).trans_eq e.symm⟩⟩

/-- The reverse count: all exposed faces read as distinct feasible
words, including the empty word of the improper face. -/
lemma reverse_count {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (cp : IsCompact P) (cv : Convex ℝ P) (sym : ∀ x ∈ P, -x ∈ P)
    {ι : Type} [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin d)) (mem : ∀ i, u i ∈ P)
    (gen : P = convexHull ℝ (Set.range u ∪ (fun x => -x) '' Set.range u))
    (L : Submodule ℝ (ι → ℝ))
    (ev : ∀ f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, (fun i => f (u i)) ∈ L) :
    (nonemptyFaces P).ncard ≤ ({a : ι → Option Bool | ∃ v ∈ L, (∀ i, |v i| ≤ 1) ∧
      ∀ i, a i = if v i = 1 then some true else if v i = -1 then some false else none}).ncard := by
  let read := fun F : Set (EuclideanSpace ℝ (Fin d)) => fun i : ι =>
    if F = P then none else if u i ∈ F then some true else if -u i ∈ F then some false else none
  have rel (F) (hf : F ∈ nonemptyFaces P) (i : ι) :
      (read F i = some true ↔ F ≠ P ∧ u i ∈ F) ∧
      (read F i = some false ↔ F ≠ P ∧ -u i ∈ F) := by
    by_cases e : F = P
    · simp [read,e]
    obtain ⟨f,h⟩ := normalize_face sym hf e
    have a := (h _ (mem i)).2
    have b := (h _ (sym _ (mem i))).2
    rw [map_neg] at b
    simp only [read,if_neg e,ne_eq,e,not_false_eq_true,true_and,a,b]
    split_ifs <;> simp_all only [Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true,
      false_iff, and_self]
    constructor <;> first | trivial | linarith
  have sub (F G) (hf : F ∈ nonemptyFaces P) (hg : G ∈ nonemptyFaces P)
      (eq : read F = read G) (ne : F ≠ P) : F ⊆ G ∧ G ≠ P := by
    let U := Set.range u ∪ (fun x => -x) '' Set.range u
    have aux (x) (hx : x ∈ U) (m : x ∈ F) : G ≠ P ∧ x ∈ G := by
      rcases hx with ⟨i,rfl⟩ | ⟨_,⟨i,rfl⟩,rfl⟩
      · exact (rel G hg i).1.mp ((congrFun eq i).symm.trans ((rel F hf i).1.mpr ⟨ne,m⟩))
      exact (rel G hg i).2.mp ((congrFun eq i).symm.trans ((rel F hf i).2.mpr ⟨ne,m⟩))
    obtain ⟨x,hx⟩ := (hf.2.isCompact cp).extremePoints_nonempty hf.1
    have ext : P.extremePoints ℝ ⊆ U := by rw [gen]; exact extremePoints_convexHull_subset
    exact ⟨trace_le gen cp cv hf hg (fun x hx m => (aux x hx m).2),
      (aux x (ext (hf.2.isExtreme.extremePoints_subset_extremePoints hx)) hx.1).1⟩
  apply Set.ncard_le_ncard_of_injOn read
  · intro F hf
    by_cases e : F = P
    · exact ⟨0,L.zero_mem,by simp,by simp [read,e]⟩
    obtain ⟨f,h⟩ := normalize_face sym hf e
    refine ⟨_,ev f,fun i => (h _ (mem i)).1,?_⟩
    intro i
    simp [read,e,(h _ (mem i)).2,(h _ (sym _ (mem i))).2,neg_eq_iff_eq_neg]
  · intro F hf G hg eq
    by_cases e : F = P
    · by_cases g : G = P
      · exact e.trans g.symm
      exact ((sub G F hg hf eq.symm g).2 e).elim
    obtain ⟨le,g⟩ := sub F G hf hg eq e
    exact Set.Subset.antisymm le (sub G F hg hf eq.symm g).1


/-- Exact signed-coordinate representation in every positive dimension.
The coordinates can be chosen from the original generating list. -/
theorem represent {d : ℕ} (lo : 0 < d) (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hint : (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty)
    (sym : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (fin : (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite) :
    ∃ T ⊆ S, ∃ L : Submodule ℝ (T → ℝ), finrank ℝ L = d ∧
      (∀ i : T, ∃ v ∈ L, v i = 1 ∧ ∀ j, j ≠ i → |v j| < 1) ∧
      (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard =
      ({a : T → Option Bool | ∃ v ∈ L, (∀ i, |v i| ≤ 1) ∧
      ∀ i, a i = if v i = 1 then some true else if v i = -1 then some false else none}).ncard := by
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨T,sub,bd,iso⟩ := select S
  let A : (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun f i => f i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj := eval_inj hint T bd A (fun _ _ => rfl)
  let L := LinearMap.range A
  have dim : finrank ℝ L = d := by
    rw [show L = LinearMap.range A from rfl, LinearMap.finrank_range_of_inj inj]
    change finrank ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) = d
    rw [Subspace.dual_finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
  have single : ∀ i : T, ∃ v ∈ L, v i = 1 ∧ ∀ j, j ≠ i → |v j| < 1 := by
    intro i
    obtain ⟨f,hf,h⟩ := iso i.val i.property
    exact ⟨A f,⟨f,rfl⟩,hf,fun j ne => h j.val j.property (fun e => ne (Subtype.ext e))⟩
  have mem (i : T) : i.val ∈ P := subset_convexHull ℝ _ (sub i.property)
  have ne : P.Nonempty := hint.mono interior_subset
  refine ⟨T,sub,L,dim,single,le_antisymm ?_ ?_⟩
  · have le := L.finrank_le
    rw [finrank_pi,dim,Fintype.card_coe] at le
    have nt : T.Nonempty := card_pos.mp (lo.trans_le le)
    have gen := reconstruct P (convex_convexHull ℝ _) sym T
      (fun _ h => subset_convexHull ℝ _ (sub h)) nt bd
    have ran : Set.range (fun i : T => i.val) = (T : Set _) := by ext; simp
    have cp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
    apply reverse_count cp (convex_convexHull ℝ _) sym (fun i : T => i.val) mem _ L
    · exact fun f => ⟨f,rfl⟩
    · rw [ran]
      exact gen
  · refine transfer ne sym fin (fun i : T => i.val) mem L ?_
    rintro v ⟨f,rfl⟩ hb
    exact ⟨f,fun _ => rfl,bd f 1 zero_le_one (fun x hx => hb ⟨x,hx⟩)⟩

theorem main : H1 → H2 → OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro easy core d hi lo S _ hint sym fin
  obtain ⟨T,_,L,dim,single,count⟩ := represent (by omega : 0 < d) S hint sym fin
  rw [count]
  obtain ⟨large,full⟩ := easy T L single
  have le := L.finrank_le
  rw [finrank_pi] at le
  conv_lhs => rw [← dim]
  rcases le.eq_or_lt with eq|lt
  · rw [eq]; exact (full eq).symm.le
  rcases le_or_gt (3 ^ finrank ℝ L) (2*Fintype.card T+1) with h | h
  · exact h.trans large
  exact core T L (by omega) (by omega) lt h single

end OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1_H1_R2

