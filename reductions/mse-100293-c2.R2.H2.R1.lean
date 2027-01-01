import OMAReductions.R_mse_100293_c2_R2

-- Reduction mse-100293-c2.R2.H2.R1
-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e7749555b3811e384c98f725ec0eaca5d8b2a79/reductions/mse-100293-c2.R2.lean
-- Original formalization by @Genbox. PolyPatch lemmas in R2 credited
-- there to @minimumnz. Apache-2.0.
-- Background on half-space determination in planar symbolic dynamics:
-- Franks and Kra, https://sites.math.northwestern.edu/~kra/papers/polygonal.pdf
-- The proofs below include the compactness and line arguments.

/-!
# Two kinds of disagreement on a supporting line

This reduces the high-ambiguity step. Both geometric implications
below are open. The bounded-defect conclusion follows from either
exact enlargement by restricting its tiling to finite windows.

At each cell x, f x lists the cells of its whole tile relative to x.
We select a shift family X with common uniformly recurrent patterns.
Any finite region saturated by two members has identical fillings,
by choosing a translation-compatible lexicographic preference before
passing to a minimal family. For two distinct configurations agreeing
on large disks, move a nearest disagreement to zero and take a limit.

Either a supporting-line disagreement changes the translation class
of a tile, or there is a finite test for that class from every open
half-plane. In the latter case differences in placement indicators on
the line satisfy one-dimensional homogeneous recurrences. They give a
common period for all nonmatching labels along the line.
-/

open OMA.S_mse_100293_c2 Finset Function

namespace OMA.R_mse_100293_c2_R2_H2_R1

open OMA.R_mse_100293_c2_R2 hiding H1 H2 main
open Filter Topology

/-- There is an actual change of shape on the supporting line.
On every finite region consisting of whole tiles of two members of X,
their partitions are identical. Thus an overlap component witnessing
the change at zero cannot end in a finite region. -/
def H1 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ W : Finset (ℤ × ℤ), ¬ ∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x ∈ W, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ), S ⊆ W →
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) →
    (∃ X : Set ((ℤ × ℤ) → Finset (ℤ × ℤ)),
      (∀ f ∈ X, ∀ t, (fun x => f (x+t)) ∈ X) ∧
      (∀ f ∈ X, ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
        ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x) ∧
      (∀ f ∈ X, ∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
        ∀ g ∈ X, ∃ v ∈ D, ∀ x ∈ S, g (x+v) = f x) ∧
      (∀ f ∈ X, ∀ g ∈ X, ∀ S : Finset (ℤ × ℤ),
        (∀ x ∈ S, ∀ r ∈ f x, x+r ∈ S) →
        (∀ x ∈ S, ∀ r ∈ g x, x+r ∈ S) → ∀ x ∈ S, f x = g x) ∧
      (∀ f ∈ X, ∀ v, v ≠ 0 → ¬ Periodic f v) ∧
      ∃ f ∈ X, ∃ g ∈ X, ∃ a b : ℝ, a^2+b^2 = 1 ∧
        (∀ x : ℤ × ℤ, 0 < a*x.1+b*x.2 → f x = g x) ∧
        ∀ t, g 0 ≠ (f 0).image (· + t)) →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

/-- A finite set of observations determines the orientation
up to translations, uniformly on X and in every direction. There are
two members agreeing on an open half-plane with a nonempty, periodic
pattern of disagreements on its boundary. The period is asserted only
on the disagreements. Neither member is periodic. -/
def H2 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ W : Finset (ℤ × ℤ), ¬ ∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x ∈ W, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ), S ⊆ W →
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) →
    (∃ X : Set ((ℤ × ℤ) → Finset (ℤ × ℤ)),
      (∀ f ∈ X, ∀ t, (fun x => f (x+t)) ∈ X) ∧
      (∀ f ∈ X, ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
        ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x) ∧
      (∀ f ∈ X, ∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
        ∀ g ∈ X, ∃ v ∈ D, ∀ x ∈ S, g (x+v) = f x) ∧
      (∀ f ∈ X, ∀ g ∈ X, ∀ S : Finset (ℤ × ℤ),
        (∀ x ∈ S, ∀ r ∈ f x, x+r ∈ S) →
        (∀ x ∈ S, ∀ r ∈ g x, x+r ∈ S) → ∀ x ∈ S, f x = g x) ∧
      (∀ f ∈ X, ∀ v, v ≠ 0 → ¬ Periodic f v) ∧
      (∃ D : Finset (ℤ × ℤ), ∀ f ∈ X, ∀ g ∈ X, ∀ a b : ℝ, a^2+b^2 = 1 →
        (∀ x ∈ D, 0 < a*x.1+b*x.2 → f x = g x) →
        ∃ t, g 0 = (f 0).image (· + t)) ∧
      ∃ f ∈ X, ∃ g ∈ X, ∃ a b : ℝ, a^2+b^2 = 1 ∧
        (∀ x : ℤ × ℤ, 0 < a*x.1+b*x.2 → f x = g x) ∧ f 0 ≠ g 0 ∧
        ∃ v : ℤ × ℤ, v ≠ 0 ∧ a*v.1+b*v.2 = 0 ∧
          ∀ k : ℤ, ∀ x : ℤ × ℤ, a*x.1+b*x.2 = 0 → f x ≠ g x →
            f (x+k • v) = f x ∧ g (x+k • v) = g x) →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

/-! Selecting a family in which common finite regions have unique fillings.
The order on cells and the priorities on tile marks are translation invariant. -/

lemma prefer (W : Finset (ℤ × ℤ))
    (ok : ((ℤ × ℤ) → Finset (ℤ × ℤ)) → Prop) (ne : ∃ f, ok f) :
    ∃ f, ok f ∧ ∀ g, ok g → ∀ y ∈ W,
      (∀ x ∈ W, toLex x < toLex y → f x = g x) →
      Encodable.encode (f y) ≤ Encodable.encode (g y) := by
  classical
  induction W using Finset.strongInductionOn generalizing ok with
  | _ W ih =>
    by_cases h : W.Nonempty
    · obtain ⟨p,hp,first⟩ := W.exists_min_image toLex h
      have ex : ∃ n : ℕ, ∃ f, ok f ∧ Encodable.encode (f p) = n := by
        obtain ⟨f,hf⟩ := ne
        exact ⟨_,f,hf,rfl⟩
      obtain ⟨f,⟨hf,ef⟩,small⟩ := ih (W.erase p) (erase_ssubset hp)
        (fun f => ok f ∧ Encodable.encode (f p) = Nat.find ex) (Nat.find_spec ex)
      refine ⟨f,hf,fun g hg y hy same => ?_⟩
      by_cases ey : y = p
      · subst y
        rw [ef]
        exact Nat.find_min' ex ⟨g,hg,rfl⟩
      have lt := lt_of_le_of_ne (first _ hy) (fun e => ey (toLex.injective e.symm))
      exact small g ⟨hg,(congrArg Encodable.encode (same _ hp lt)).symm.trans ef⟩
        y (mem_erase.mpr ⟨ey,hy⟩) (fun x hx => same x (mem_of_mem_erase hx))
    · obtain ⟨f,hf⟩ := ne
      exact ⟨f,hf,fun _ _ y hy => (h ⟨y,hy⟩).elim⟩

lemma fill_order {P : Finset (ℤ × ℤ)} (tiled : TilesBy P Set.univ) :
    ∃ f : (ℤ × ℤ) → Finset (ℤ × ℤ),
      (∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧ ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x) ∧
      ∀ g : (ℤ × ℤ) → Finset (ℤ × ℤ),
        (∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧ ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x) →
        ∀ S : Finset (ℤ × ℤ), (∀ x ∈ S, ∀ r ∈ f x, x+r ∈ S) →
          (∀ x ∈ S, ∀ r ∈ g x, x+r ∈ S) → ∀ y ∈ S,
          (∀ x ∈ S, toLex x < toLex y → f x = g x) →
          Encodable.encode (f y) ≤ Encodable.encode (g y) := by
  classical
  let ok := fun f : (ℤ × ℤ) → Finset (ℤ × ℤ) => ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
    ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x
  have ne : ∃ f, ok f := by
    obtain ⟨T,cp,cov⟩ := tiled
    obtain ⟨u,_,hz,hc,hm⟩ := PolyPatch.mark (v:=0)
      (fun A ha => (cp A ha).1) (fun x => cov x (Set.mem_univ x))
      (fun A ha => by simpa using ha)
    exact ⟨u,fun x => ⟨hz x,hc x,hm x⟩⟩
  choose a ca ha using fun W => prefer W ok ne
  obtain ⟨D,bound⟩ := PolyPatch.small_options P
  let b := fun W x => (⟨a W x,bound 0 _ (ca W x).1 (ca W x).2.1⟩ : ↥(D 0))
  obtain ⟨u,limit⟩ := rado_selection (β:=fun _ : ℤ × ℤ => ↥(D 0)) b
  let f := fun x => (u x).val
  have approx (S : Finset (ℤ × ℤ)) : ∃ W, S ⊆ W ∧ ∀ x ∈ S, f x = a W x := by
    obtain ⟨W,sub,agr⟩ := limit S
    exact ⟨W,sub,fun x hx => congrArg Subtype.val (agr x hx)⟩
  refine ⟨f,?_,?_⟩
  · intro x
    obtain ⟨W,_,agr⟩ := approx {x}
    have e := agr x (by simp)
    refine ⟨e.symm ▸ (ca W x).1,e.symm ▸ (ca W x).2.1,?_⟩
    intro r h z
    obtain ⟨V,_,ag⟩ := approx {x,x+r}
    rw [ag (x+r) (by simp), ag x (by simp)]
    exact (ca V x).2.2 r (by rwa [← ag x (by simp)])
      z
  intro g cg S sf sg y hy before
  obtain ⟨W,sub,agr⟩ := approx S
  let h := fun x => if x ∈ S then g x else a W x
  have ch : ok h := by
    intro x
    by_cases hx : x ∈ S
    · rw [show h x = g x from if_pos hx]
      refine ⟨(cg x).1,(cg x).2.1,fun r hr z => ?_⟩
      rw [show h (x+r) = g (x+r) from if_pos (sg x hx _ hr)]
      exact (cg x).2.2 r hr z
    · rw [show h x = a W x from if_neg hx]
      refine ⟨(ca W x).1,(ca W x).2.1,fun r hr z => ?_⟩
      have out : x+r ∉ S := by
        intro i
        have neg : -r ∈ a W (x+r) := ((ca W x).2.2 r hr _).mpr
          (by simpa using (ca W x).1)
        exact hx (by simpa using sf (x+r) i (-r) (by rwa [agr _ i]))
      rw [show h (x+r) = a W (x+r) from if_neg out]
      exact (ca W x).2.2 r hr z
  rw [agr y hy,show g y = h y from (if_pos hy).symm]
  apply ha W h ch _ (sub hy)
  intro x _ lt
  unfold h
  split
  · rename_i hx
    rw [← agr x hx,before x hx lt]
  · rfl

/-! Compact orbit selection. The Zorn argument is adapted from my
simultaneous periodic replacement proof at R1.H2.R1.H1. -/

section Dynamics

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]

lemma pattern_open (u : (ℤ × ℤ) → A) (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) :
    IsOpen {g : (ℤ × ℤ) → A | ∀ x ∈ S, g (x+v) = u x} := by
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun x _ =>
    (isOpen_discrete {u x}).preimage (show Continuous (fun g : (ℤ × ℤ) → A => g (x+v)) from continuous_apply _)

lemma recur_select {S : Set ((ℤ × ℤ) → A)} (ne : S.Nonempty)
    (cmp : IsCompact S) (st : ∀ v, ∀ f ∈ S, (fun x => f (x+v)) ∈ S) :
    ∃ X ⊆ S, X.Nonempty ∧ IsCompact X ∧
      (∀ f ∈ X, ∀ v, (fun x => f (x+v)) ∈ X) ∧
      ∀ f ∈ X, ∀ B : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
        ∀ g ∈ X, ∃ v ∈ D, ∀ x ∈ B, g (x+v) = f x := by
  let Stable := fun T : Set ((ℤ × ℤ) → A) => ∀ v, ∀ f ∈ T, (fun x => f (x+v)) ∈ T
  let Z := {T : Set ((ℤ × ℤ) → A) | T.Nonempty ∧ IsCompact T ∧ Stable T}
  have hs : S ∈ Z := ⟨ne,cmp,st⟩
  have chain : ∀ c ⊆ Z, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ l ∈ Z, ∀ s ∈ c, l ⊆ s := by
    intro c hc lin hne
    let I := ⋂ i : ↥c, i.val
    have aux (i : ↥c) : i.val.Nonempty ∧ IsCompact i.val ∧ Stable i.val := hc i.property
    have sub (i : ↥c) : I ⊆ i.val := Set.iInter_subset _ i
    have both : Directed (· ⊇ ·) (fun i : ↥c => i.val) := by
      intro i j
      by_cases eq : i.val = j.val
      · exact ⟨i,le_rfl,eq.le⟩
      rcases lin i.property j.property eq with le|le
      · exact ⟨i,le_rfl,le⟩
      · exact ⟨j,le,le_rfl⟩
    have cmps (i : ↥c) := (aux i).2.1
    have cls (i : ↥c) := (cmps i).isClosed
    obtain ⟨v,hv⟩ := hne
    have : Nonempty ↥c := ⟨⟨v,hv⟩⟩
    have ok : I.Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ both
        (fun i => (aux i).1) cmps cls
    refine ⟨I,⟨ok,(cmps ⟨v,hv⟩).of_isClosed_subset (isClosed_iInter cls) (sub _),?_⟩,
      fun i hi => sub ⟨i,hi⟩⟩
    exact fun x f hf => Set.mem_iInter.mpr fun i => (aux i).2.2 x f (sub i hf)
  obtain ⟨T,small,mt⟩ := zorn_superset_nonempty Z chain S hs
  have hT : T.Nonempty ∧ IsCompact T ∧ Stable T := mt.1
  refine ⟨T,small,hT.1,hT.2.1,fun f hf v => hT.2.2 v f hf,?_⟩
  intro f hf B
  let W := fun v : ℤ × ℤ => {g : (ℤ × ℤ) → A | ∀ x ∈ B, g (x+v) = f x}
  have op (v) : IsOpen (W v) := pattern_open f B v
  have cov : T ⊆ ⋃ v, W v := by
    intro g hg
    by_contra no
    let R := T ∩ (⋃ v, W v)ᶜ
    have cl : IsClosed R := hT.2.1.isClosed.inter (isOpen_iUnion op).isClosed_compl
    have sr : R ⊆ T := Set.inter_subset_left
    have rs : Stable R := by
      intro v k hk
      refine ⟨hT.2.2 v k hk.1,?_⟩
      intro hit
      obtain ⟨d,e⟩ := Set.mem_iUnion.mp hit
      exact hk.2 (Set.mem_iUnion.mpr ⟨d+v,fun x hx => by rw [← add_assoc];exact e x hx⟩)
    have incl : T ⊆ R :=
      mt.2 ⟨⟨g,hg,no⟩,hT.2.1.of_isClosed_subset cl sr,rs⟩ sr
    exact (incl hf).2 (Set.mem_iUnion.mpr ⟨0,fun x _ => by rw [add_zero]⟩)
  obtain ⟨D,sub⟩ := hT.2.1.elim_finite_subcover W op cov
  refine ⟨D,fun _ hg => ?_⟩
  obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp (sub hg)
  exact ⟨v,hv,h⟩

lemma recurrent_parts (f : (ℤ × ℤ) → A) {U : Finset A} (lim : ∀ x, f x ∈ U) :
    ∃ X : Set ((ℤ × ℤ) → A), X.Nonempty ∧ IsCompact X ∧
      (∀ g ∈ X, ∀ v, (fun x => g (x+v)) ∈ X) ∧
      (∀ g ∈ X, ∀ B : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
        ∀ k ∈ X, ∃ v ∈ D, ∀ x ∈ B, k (x+v) = g x) ∧
      ∀ g ∈ X, ∀ B : Finset (ℤ × ℤ), ∃ v, ∀ x ∈ B, f (x+v) = g x := by
  let O := Set.range (fun v : ℤ × ℤ => fun x => f (x+v))
  have hf : f ∈ closure O := subset_closure ⟨0,by simp⟩
  have closed : IsCompact (closure O) := by
    have c : IsCompact (Set.univ.pi fun _ : ℤ × ℤ => (U : Set A)) :=
      isCompact_univ_pi fun _ => U.finite_toSet.isCompact
    refine c.of_isClosed_subset isClosed_closure (closure_minimal ?_ c.isClosed)
    rintro _ ⟨v,rfl⟩ x _
    exact lim _
  have inv (v : ℤ × ℤ) (g) (hg : g ∈ closure O) : (fun x => g (x+v)) ∈ closure O := by
    let T := fun k : (ℤ × ℤ) → A => fun x => k (x+v)
    have c : Continuous T := continuous_pi fun x => continuous_apply _
    refine (show closure O ⊆ T ⁻¹' closure O from ?_) hg
    apply closure_minimal _ (isClosed_closure.preimage c)
    rintro _ ⟨a,rfl⟩
    exact subset_closure ⟨v+a,by funext x; exact congrArg f (add_assoc x v a).symm⟩
  obtain ⟨X,sub,ne,cmp,st,recurs⟩ := recur_select ⟨f,hf⟩ closed inv
  refine ⟨X,ne,cmp,st,recurs,fun g hg B => ?_⟩
  obtain ⟨_,ok,⟨v,rfl⟩⟩ := (mem_closure_iff.mp (sub hg)) _ (pattern_open g B 0)
    (fun x _ => by rw [add_zero])
  exact ⟨v,fun x hx => by simpa using ok x hx⟩

end Dynamics

section Fronts

variable [TopologicalSpace (Finset (ℤ × ℤ))] [DiscreteTopology (Finset (ℤ × ℤ))]

lemma choose_family {P : Finset (ℤ × ℤ)} (tiled : TilesBy P Set.univ) :
    ∃ X : Set ((ℤ × ℤ) → Finset (ℤ × ℤ)), X.Nonempty ∧ IsCompact X ∧
      (∀ f ∈ X, ∀ t, (fun x => f (x+t)) ∈ X) ∧
      (∀ f ∈ X, ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
        ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x) ∧
      (∀ f ∈ X, ∀ S : Finset (ℤ × ℤ), ∃ D : Finset (ℤ × ℤ),
        ∀ g ∈ X, ∃ v ∈ D, ∀ x ∈ S, g (x+v) = f x) ∧
      (∀ f ∈ X, ∀ g ∈ X, ∀ S : Finset (ℤ × ℤ),
        (∀ x ∈ S, ∀ r ∈ f x, x+r ∈ S) →
        (∀ x ∈ S, ∀ r ∈ g x, x+r ∈ S) → ∀ x ∈ S, f x = g x) := by
  classical
  obtain ⟨f,hf,ord⟩ := fill_order tiled
  obtain ⟨D,d⟩ := PolyPatch.small_options P
  obtain ⟨X,n,c,tr,recurs,seen⟩ := recurrent_parts f
    (fun x => d 0 _ (hf x).1 (hf x).2.1)
  have legal (g) (hg : g ∈ X) (x) : 0 ∈ g x ∧ IsCopy P (g x) ∧
      ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x := by
    obtain ⟨_,ag⟩ := seen g hg {x}
    have e := ag x (by simp)
    refine ⟨e ▸ (hf _).1,e ▸ (hf _).2.1,fun r hr z => ?_⟩
    obtain ⟨v,ev⟩ := seen g hg {x,x+r}
    rw [← ev (x+r) (by simp), ← ev x (by simp), add_right_comm x r v]
    exact (hf _).2.2 r (by rwa [ev x (by simp)]) z
  refine ⟨X,n,c,tr,legal,recurs,?_⟩
  have test (g) (hg : g ∈ X) (k) (hk : k ∈ X) (S : Finset (ℤ × ℤ))
      (sg : ∀ x ∈ S, ∀ r ∈ g x, x+r ∈ S)
      (sk : ∀ x ∈ S, ∀ r ∈ k x, x+r ∈ S)
      (y) (hy : y ∈ S) (pre : ∀ x ∈ S, toLex x < toLex y → g x = k x) :
      Encodable.encode (g y) ≤ Encodable.encode (k y) := by
    obtain ⟨v,ev⟩ := seen g hg S
    let T := S.image (· + v)
    let u := fun x => k (x + -v)
    have su (x) : u (x+v) = k x := by simp [u]
    have sf : ∀ x ∈ T, ∀ r ∈ f x, x+r ∈ T := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      rw [ev a ha]
      intro r hr
      rw [add_right_comm]
      exact mem_image_of_mem _ (sg a ha r hr)
    have sk' : ∀ x ∈ T, ∀ r ∈ u x, x+r ∈ T := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      rw [su]
      intro r hr
      rw [add_right_comm]
      exact mem_image_of_mem _ (sk a ha r hr)
    rw [← ev y hy,← su y]
    apply ord u (legal _ (tr k hk (-v))) T sf sk' _ (mem_image_of_mem _ hy)
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [toLex_add,toLex_add,add_lt_add_iff_right,ev a ha,su]
    exact pre a ha
  intro g hg k hk S sg sk x hx
  by_contra bad
  let B := S.filter fun y => g y ≠ k y
  have nb : B.Nonempty := ⟨x,mem_filter.mpr ⟨hx,bad⟩⟩
  obtain ⟨y,hy,first⟩ := B.exists_min_image toLex nb
  obtain ⟨hy,ne⟩ := mem_filter.mp hy
  have pre (a) (ha : a ∈ S) (lt : toLex a < toLex y) : g a = k a := by
    by_contra no
    exact (first _ (mem_filter.mpr ⟨ha,no⟩)).not_gt lt
  exact ne (Encodable.encode_injective (le_antisymm (test _ hg _ hk _ sg sk _ hy pre)
    (test _ hk _ hg _ sk sg _ hy fun a ha l => (pre a ha l).symm)))

/-! Passing from expanding disks or bounded tests to exact open half-planes. -/

lemma front_limit {X : Set ((ℤ × ℤ) → Finset (ℤ × ℤ))} (c : IsCompact X)
    (bad : Finset (ℤ × ℤ) → Finset (ℤ × ℤ) → Prop)
    (approx : ∀ n : ℕ, ∃ f ∈ X, ∃ g ∈ X, ∃ a b : ℝ, a^2+b^2 = 1 ∧
      bad (f 0) (g 0) ∧ ∀ x ∈ Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ),(n : ℤ)),
        (x.1 : ℝ)^2 + (x.2 : ℝ)^2 < n * (a*x.1+b*x.2) → f x = g x) :
    ∃ f ∈ X, ∃ g ∈ X, ∃ a b : ℝ, a^2+b^2 = 1 ∧
      (∀ x : ℤ × ℤ, 0 < a*x.1+b*x.2 → f x = g x) ∧ bad (f 0) (g 0) := by
  classical
  let U := {a : ℝ × ℝ | a.1^2+a.2^2 = 1}
  have cu : IsCompact U := by
    have cl : IsClosed U := isClosed_eq (by fun_prop) continuous_const
    apply (isCompact_Icc (a:=((-1:ℝ),(-1:ℝ))) (b:=(1,1))).of_isClosed_subset cl
    rintro ⟨a,b⟩ h
    change a^2+b^2 = 1 at h
    simp only [Set.mem_Icc, Prod.le_def]
    exact ⟨⟨by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a]⟩,
      by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a]⟩
  choose F hF G hG a b unit nok patch using approx
  let K := fun n => ((F n,G n),(a n,b n))
  have inK (n) : K n ∈ (X ×ˢ X) ×ˢ U := ⟨⟨hF n,hG n⟩,unit n⟩
  obtain ⟨⟨⟨f,g⟩,p,q⟩,⟨⟨hf,hg⟩,hp⟩,k,sk,lim⟩ := ((c.prod c).prod cu).tendsto_subseq inK
  have agree (x : ℤ × ℤ) :
      ∀ᶠ n in atTop, F (k n) x = f x ∧ G (k n) x = g x := by
    have e := lim.fst_nhds.fst_nhds.apply_nhds x
    have d := lim.fst_nhds.snd_nhds.apply_nhds x
    exact (e.eventually (p:=(· = f x)) (by rw [nhds_discrete]; simp)).and
      (d.eventually (p:=(· = g x)) (by rw [nhds_discrete]; simp))
  refine ⟨f,hf,g,hg,p,q,hp,?_,?_⟩
  · intro x hx
    have dot : Tendsto (fun n => a (k n)*x.1+b (k n)*x.2) atTop (𝓝 (p*x.1+q*x.2)) :=
      (lim.snd_nhds.fst_nhds.mul_const _).add (lim.snd_nhds.snd_nhds.mul_const _)
    obtain ⟨s,hs,hs'⟩ := exists_between hx
    let r := (x.1 : ℝ)^2 + (x.2 : ℝ)^2
    have ek : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp sk.tendsto_atTop
    obtain ⟨n,⟨e,d⟩,lt,wide,large⟩ :=
      ((agree x).and ((dot.eventually (lt_mem_nhds hs')).and
        ((sk.tendsto_atTop.eventually_gt_atTop (x.1.natAbs+x.2.natAbs)).and
          (ek.eventually_gt_atTop (r/s))))).exists
    rw [← e,← d]
    apply patch (k n) x (by simp only [mem_Icc,Prod.le_def];omega)
    exact ((div_lt_iff₀ hs).mp large).trans_le
      (mul_le_mul_of_nonneg_left lt.le (Nat.cast_nonneg _))
  · obtain ⟨n,h,k'⟩ := (agree 0).exists
    exact h ▸ k' ▸ nok (k n)

omit [TopologicalSpace (Finset (ℤ × ℤ))] [DiscreteTopology (Finset (ℤ × ℤ))] in
lemma nearest (f g : (ℤ × ℤ) → Finset (ℤ × ℤ)) (diff : f ≠ g) (n : ℕ)
    (same : ∀ x ∈ Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ),(n : ℤ)), f x = g x) :
    ∃ p, f p ≠ g p ∧ ∃ a b : ℝ, a^2+b^2 = 1 ∧ ∀ x : ℤ × ℤ,
      (x.1 : ℝ)^2 + (x.2 : ℝ)^2 < n * (a*x.1+b*x.2) → f (x+p) = g (x+p) := by
  classical
  let N := fun p : ℤ × ℤ => p.1^2+p.2^2
  have nn (p) : 0 ≤ N p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ex : ∃ m : ℕ, ∃ p, f p ≠ g p ∧ (N p).toNat = m := by
    obtain ⟨p,hp⟩ := not_forall.mp (mt funext diff)
    exact ⟨_,p,hp,rfl⟩
  obtain ⟨p,hp,eq⟩ := Nat.find_spec ex
  have far : (n : ℤ)^2 < N p := by
    have out := mt (same p) hp
    simp only [mem_Icc,Prod.le_def] at out
    have v : (n : ℤ) < |p.1| ∨ (n : ℤ) < |p.2| := by
      by_contra! e
      exact out ⟨⟨(abs_le.mp e.1).1,(abs_le.mp e.2).1⟩,(abs_le.mp e.1).2,(abs_le.mp e.2).2⟩
    unfold N
    rcases v with i|i
    · nlinarith [sq_abs p.1,sq_nonneg p.2,Nat.cast_nonneg (α:=ℤ) n]
    · nlinarith [sq_abs p.2,sq_nonneg p.1,Nat.cast_nonneg (α:=ℤ) n]
  let d := Real.sqrt (N p)
  have de : d^2 = (N p : ℝ) := Real.sq_sqrt (by exact_mod_cast nn p)
  have dn : (n : ℝ) < d := by
    have a : (n : ℝ)^2 < (N p : ℝ) := by exact_mod_cast far
    nlinarith [show 0 ≤ d from Real.sqrt_nonneg _]
  have dp : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg n) dn
  refine ⟨p,hp, -p.1/d,-p.2/d,?_,?_⟩
  · rw [div_pow,div_pow,← add_div, neg_sq, neg_sq, de]
    have he : (N p : ℝ) ≠ 0 := by rw [← de]; positivity
    unfold N at *
    push_cast at *
    exact div_self he
  intro x small
  by_contra nx
  have lt : (N p).toNat ≤ (N (x+p)).toNat := by rw [eq]; exact Nat.find_min' ex ⟨_,nx,rfl⟩
  have cmp : (N p : ℝ) ≤ (N (x+p) : ℝ) := by
    have := nn p
    have := nn (x+p)
    exact_mod_cast (show N p ≤ N (x+p) from by omega)
  have prod : 0 < -(p.1 : ℝ)/d*x.1 + -(p.2 : ℝ)/d*x.2 := by
    by_contra! no
    exact (not_lt_of_ge (add_nonneg (sq_nonneg (x.1 : ℝ)) (sq_nonneg (x.2 : ℝ))))
      (small.trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) no))
  have close := small.trans (mul_lt_mul_of_pos_right dn prod)
  rw [mul_add,← mul_assoc d _ (x.1 : ℝ), ← mul_assoc d _ (x.2 : ℝ),
    mul_div_cancel₀ _ dp.ne',mul_div_cancel₀ _ dp.ne'] at close
  unfold N at cmp
  simp only [Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_pow] at cmp
  nlinarith [sq_nonneg (x.1 : ℝ),sq_nonneg (x.2 : ℝ)]

lemma two_fronts {P : Finset (ℤ × ℤ)} {X : Set ((ℤ × ℤ) → Finset (ℤ × ℤ))}
    (ne : X.Nonempty) (cmp : IsCompact X) (inv : ∀ f ∈ X, ∀ t, (fun x => f (x+t)) ∈ X)
    (legal : ∀ f ∈ X, ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (aper : ∀ f ∈ X, ∀ v, v ≠ 0 → ¬ Periodic f v) :
    ∃ f ∈ X, ∃ g ∈ X, ∃ a b : ℝ, a^2+b^2 = 1 ∧
      (∀ x : ℤ × ℤ, 0 < a*x.1+b*x.2 → f x = g x) ∧ f 0 ≠ g 0 := by
  classical
  apply front_limit cmp (· ≠ ·)
  intro n
  obtain ⟨u,hu⟩ := ne
  obtain ⟨D,hd⟩ := PolyPatch.small_options P
  let S := Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ),(n : ℤ))
  let part := fun v : ℤ × ℤ => fun x : ↥S => (⟨u (x.val+v),hd 0 _
    (legal u hu (x.val+v)).1 (legal u hu (x.val+v)).2.1⟩ : ↥(D 0))
  obtain ⟨i,j,ij,m⟩ := Finite.exists_ne_map_eq_of_infinite part
  let f := fun x => u (x+i)
  let g := fun x => u (x+j)
  have fg : f ≠ g := by
    intro h
    refine aper _ hu (i-j) (sub_ne_zero.mpr ij) (fun x => ?_)
    simpa [f,g,show x-j+i=x+(i-j) by abel] using congrFun h (x-j)
  have agr (x) (hx : x ∈ S) : f x = g x := congrArg Subtype.val (congrFun m ⟨x,hx⟩)
  obtain ⟨p,hp,a,b,eq,small⟩ := nearest f g fg n agr
  refine ⟨_,inv f (inv _ hu i) p,_,inv g (inv _ hu j) p,a,b,eq,?_,fun x _ => small x⟩
  simpa using hp

lemma uniform_window {X : Set ((ℤ × ℤ) → Finset (ℤ × ℤ))} (c : IsCompact X) :
    (∃ f ∈ X, ∃ g ∈ X, ∃ a b : ℝ, a^2+b^2 = 1 ∧
      (∀ x : ℤ × ℤ, 0 < a*x.1+b*x.2 → f x = g x) ∧ ∀ t, g 0 ≠ (f 0).image (· + t)) ∨
    (∃ D : Finset (ℤ × ℤ), ∀ f ∈ X, ∀ g ∈ X, ∀ a b : ℝ, a^2+b^2 = 1 →
      (∀ x ∈ D, 0 < a*x.1+b*x.2 → f x = g x) → ∃ t, g 0 = (f 0).image (· + t)) := by
  classical
  by_cases h : ∃ D : Finset (ℤ × ℤ), ∀ f ∈ X, ∀ g ∈ X, ∀ a b : ℝ, a^2+b^2 = 1 →
      (∀ x ∈ D, 0 < a*x.1+b*x.2 → f x = g x) → ∃ t, g 0 = (f 0).image (· + t)
  · exact .inr h
  push Not at h
  left
  apply front_limit c (fun A B => ∀ t, B ≠ A.image (· + t))
  intro n
  obtain ⟨f,hf,g,hg,a,b,nrm,agr,fail⟩ := h (Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ),(n : ℤ)))
  refine ⟨f,hf,g,hg,a,b,nrm,fail,fun x hx hlt => agr x hx ?_⟩
  by_contra! no
  exact (not_lt_of_ge (add_nonneg (sq_nonneg (x.1 : ℝ)) (sq_nonneg (x.2 : ℝ))))
    (hlt.trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) no))

end Fronts

/-! A signed line recurrence, with no primitivity assumption on the parametrization. -/

lemma tangent_axis {a b : ℝ} (unit : a^2+b^2 = 1) :
    ∃ L : (ℤ × ℤ) →+ ℝ, (∀ x : ℤ × ℤ, L x = a*x.1+b*x.2) ∧
      ∃ K : (ℤ × ℤ) →+ ℤ, ∀ x y, L x = 0 → L y = 0 → K x = K y → x = y := by
  let L : (ℤ × ℤ) →+ ℝ :=
    { toFun := fun x => a*x.1+b*x.2
      map_zero' := by simp
      map_add' := by intro x y; simp; ring }
  refine ⟨L,fun _ => rfl,?_⟩
  by_cases nz : b = 0
  · refine ⟨AddMonoidHom.snd ℤ ℤ,fun x y hx hy eq => Prod.ext ?_ eq⟩
    have ha : a ≠ 0 := fun h => by simp [h,nz] at unit
    apply Int.cast_injective (α:=ℝ)
    apply mul_left_cancel₀ ha
    simp [L,nz] at hx hy
    simp [hx.resolve_left ha,hy.resolve_left ha]
  · refine ⟨AddMonoidHom.fst ℤ ℤ,fun x y hx hy eq => Prod.ext eq ?_⟩
    change x.1 = y.1 at eq
    apply Int.cast_injective (α:=ℝ)
    apply mul_left_cancel₀ nz
    change a*x.1+b*x.2 = 0 at hx
    change a*y.1+b*y.2 = 0 at hy
    rw [eq] at hx
    linarith

lemma line_repeat (L : (ℤ × ℤ) →+ ℝ) (K : (ℤ × ℤ) →+ ℤ)
    (inj : ∀ x y, L x = 0 → L y = 0 → K x = K y → x = y)
    (u : ℤ × ℤ) (hu : L u = 0)
    (A : Finset (ℤ × ℤ)) (ne : A.Nonempty) (front : ∀ p ∈ A, L p = 0)
    (h : (ℤ × ℤ) → ℤ) (ran : ∀ x, h x ∈ Icc (-1 : ℤ) 1)
    (zero : ∀ x, L x = 0 → ∑ y ∈ A, h (x-y) = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ n : ℤ, ∀ x, L x = 0 → h (x+n • (k • u)) = h x := by
  classical
  obtain ⟨p,hp,lo⟩ := A.exists_min_image K ne
  obtain ⟨q,hq,hi⟩ := A.exists_max_image K ne
  let S := {x | L x = 0 ∧ K x ∈ Set.Icc (K p-K q) (K q-K p)}
  have finite : S.Finite := Set.Finite.of_injOn (f:=K)
    (fun _ hx => hx.2) (fun x hx y hy => inj x y hx.1 hy.1) (Set.finite_Icc _ _)
  let := finite.to_subtype
  let word := fun i : ℤ => fun x : ↥S =>
    (⟨h (x.val + i • u),ran _⟩ : ↥(Icc (-1 : ℤ) 1))
  obtain ⟨i,j,ij,m⟩ := Finite.exists_ne_map_eq_of_infinite word
  have hit (x) (hx : L x = 0) : h (x+i • u) = h (x+j • u) := by
    generalize el : (K x).natAbs = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hs : x ∈ S
      · exact congrArg Subtype.val (congrFun m ⟨x,hs⟩)
      have out : K x < K p - K q ∨ K x > K q - K p := by
        by_contra! no
        exact hs ⟨hx,no.1,no.2⟩
      have extremal : ∃ r ∈ A, ∀ y ∈ A, y ≠ r → (K (x+r-y)).natAbs < n := by
        rcases out with small|big
        · refine ⟨q,hq,fun y hy neq => ?_⟩
          have a := lo y hy
          have b := lt_of_le_of_ne (hi y hy)
            (fun eq => neq (inj _ _ (front y hy) (front q hq) eq))
          rw [map_sub,map_add]
          omega
        · refine ⟨p,hp,fun y hy neq => ?_⟩
          have a := hi y hy
          have b := lt_of_le_of_ne (lo y hy)
            (fun eq => neq (inj _ _ (front y hy) (front p hp) eq.symm))
          rw [map_sub,map_add]
          omega
      obtain ⟨r,hr,less⟩ := extremal
      have tie (a : ℤ) : ∑ y ∈ A, h (x+r-y+a • u) = 0 := by
        simp_rw [show ∀ y, x+r-y+a • u = x+r+a • u-y from fun y => by abel]
        exact zero _ (by rw [map_add,map_zsmul,hu]; simp [hx,front r hr])
      have eq : ∑ y ∈ A, (h (x+r-y+i • u)-h (x+r-y+j • u)) = 0 := by
        rw [sum_sub_distrib,tie,tie,sub_zero]
      rw [sum_eq_single_of_mem r hr,add_sub_cancel_right,sub_eq_zero] at eq
      · exact eq
      · intro y hy ny
        exact sub_eq_zero.mpr (ih _ (less y hy ny) _ (by simp [hx,front r hr,front y hy]) rfl)
  let v := (i-j) • u
  have lv : L v = 0 := by rw [show v = (i-j) • u by rfl,map_zsmul,hu,smul_zero]
  refine ⟨i-j,sub_ne_zero.mpr ij,fun n x hx => ?_⟩
  have per : Periodic (fun k : ℤ => h (x+k • v)) 1 := by
    intro k
    have eq := hit (x+k • v-j • u) (by rw [map_sub,map_add,map_zsmul,lv,map_zsmul,hx,hu];simp)
    rw [sub_add_cancel] at eq
    change h (x+(k+1) • v) = h (x+k • v)
    rw [add_smul,one_smul,← add_assoc]
    convert eq using 2
    unfold v
    rw [sub_smul]
    abel
  change h (x+n • v) = h x
  simpa using (per.zsmul n) 0

lemma comparison_at {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (zf : ∀ x, 0 ∈ f x) (zg : ∀ x, 0 ∈ g x)
    (cf : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (cg : ∀ x, ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    (L : (ℤ × ℤ) →+ ℝ) (same : ∀ x, 0 < L x → f x = g x)
    (x : ℤ × ℤ) (hx : L x = 0) (tr : ∃ u, g x = (f x).image (· + u)) :
    ∃ u, L u = 0 ∧ g x = (f x).image (· + u) := by
  by_cases eq : f x = g x
  · exact ⟨0,map_zero _,by simp [eq]⟩
  have side (u v : (ℤ × ℤ) → Finset (ℤ × ℤ)) (z : ∀ a, 0 ∈ u a)
      (c : ∀ a, ∀ r ∈ u a, ∀ b, b ∈ u (a+r) ↔ r+b ∈ u a)
      (d : ∀ a, ∀ r ∈ v a, ∀ b, b ∈ v (a+r) ↔ r+b ∈ v a)
      (ne : u x ≠ v x) (agr : ∀ a, 0 < L a → u a = v a)
      (r) (hr : r ∈ u x) : L r ≤ 0 := by
    by_contra! pos
    have e := agr (x+r) (by rw [map_add,hx,zero_add];exact pos)
    have back : -r ∈ u (x+r) := (c x r hr _).mpr (by simpa using z x)
    have vr : -r ∈ v (x+r) := e ▸ back
    apply ne
    ext a
    rw [← add_neg_cancel_right x r, c _ _ back, d _ _ vr,e]
  obtain ⟨u,he⟩ := tr
  refine ⟨u,le_antisymm ?_ ?_,he⟩
  · apply side g f zg cg cf (Ne.symm eq) (fun a h => (same a h).symm)
    rw [he]
    simpa using mem_image_of_mem (fun x => x+u) (zf x)
  · have q := zg x
    rw [he] at q
    obtain ⟨p,hp,p0⟩ := mem_image.mp q
    have h := side f g zf cf cg eq same p hp
    have v := congrArg L p0
    rw [map_add,map_zero] at v
    linarith

lemma count_front {L : (ℤ × ℤ) →+ ℝ} {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (zg : ∀ x, 0 ∈ g x)
    (cf : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (cg : ∀ x, ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    {x u : ℤ × ℤ} (hu : L u = 0) (tr : g x = (f x).image (· + u))
    (A S : Finset (ℤ × ℤ)) (za : 0 ∈ A) (spec : ∀ r, r ∈ S ↔ r ∈ A ∧ L r = 0) :
    (S.filter fun p => f (x-p) = A).card ≤ (S.filter fun p => g (x-p) = A).card := by
  apply Finset.card_le_card_of_injOn (fun p => p-u) _ (fun p _ q _ h => sub_left_inj.mp h)
  intro p hp
  obtain ⟨h,e⟩ := mem_filter.mp hp
  obtain ⟨pa,lp⟩ := (spec p).mp h
  have cp : p ∈ f (x-p) := e.symm ▸ pa
  have link (z : ℤ × ℤ) : z ∈ g x ↔ p+(z-u) ∈ A := by
    rw [tr,mem_image]
    have k := cf (x-p) p cp (z-u)
    rw [sub_add_cancel,e] at k
    rw [← k]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
    · exact fun q => ⟨_,q,sub_add_cancel z u⟩
  have pm : p-u ∈ A := by simpa [sub_eq_add_neg] using (link 0).mp (zg x)
  refine mem_filter.mpr ⟨(spec _).mpr ⟨pm,by rw [map_sub,lp,hu,sub_zero]⟩,?_⟩
  have b : -(p-u) ∈ g x := (link _).mpr (by rw [show p+(-(p-u)-u) = 0 by abel];exact za)
  ext z
  rw [sub_eq_add_neg,cg _ _ b,link]
  rw [show p+(-(p-u)+z-u) = z by abel]

lemma all_marks_repeat {L : (ℤ × ℤ) →+ ℝ} {K : (ℤ × ℤ) →+ ℤ}
    (inj : ∀ x y, L x = 0 → L y = 0 → K x = K y → x = y)
    {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (zf : ∀ x, 0 ∈ f x) (zg : ∀ x, 0 ∈ g x)
    (cf : ∀ x, ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (cg : ∀ x, ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    (tr : ∀ x, L x = 0 → ∃ u, L u = 0 ∧ g x = (f x).image (· + u))
    (d : ℤ × ℤ) (hd : L d = 0)
    (A : Finset (ℤ × ℤ)) (za : 0 ∈ A) :
    let h := fun x => (if f x = A then (1 : ℤ) else 0)-(if g x = A then (1 : ℤ) else 0)
    ∃ k : ℤ, k ≠ 0 ∧ ∀ n : ℤ, ∀ x, L x = 0 → h (x+n • (k • d)) = h x := by
  classical
  let S := A.filter fun p => L p = 0
  have spec (r) : r ∈ S ↔ r ∈ A ∧ L r = 0 := mem_filter
  intro h
  refine line_repeat L K inj d hd S ⟨0,(spec _).mpr ⟨za,map_zero _⟩⟩
    (fun p hp => ((spec p).mp hp).2) h ?_ ?_
  · intro x
    rw [mem_Icc]
    unfold h
    split <;> split <;> omega
  intro x hx
  obtain ⟨u,hu,eq⟩ := tr x hx
  have rev : f x = (g x).image (· + -u) := by
    rw [eq,image_image]
    simp [Function.comp_def]
  have q := le_antisymm (count_front zg cf cg hu eq A S za spec)
    (count_front zf cg cf (show L (-u) = 0 by rw [map_neg,hu,neg_zero]) rev A S za spec)
  unfold h
  rw [sum_sub_distrib,sum_boole,sum_boole,q,sub_self]

lemma periodic_disagreements {P : Finset (ℤ × ℤ)} {f g : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (legf : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    (legg : ∀ x, 0 ∈ g x ∧ IsCopy P (g x) ∧
      ∀ r ∈ g x, ∀ z, z ∈ g (x+r) ↔ r+z ∈ g x)
    {a b : ℝ} (unit : a^2+b^2 = 1)
    (same : ∀ x : ℤ × ℤ, 0 < a*x.1+b*x.2 → f x = g x) (dif : f 0 ≠ g 0)
    (tr : ∀ x : ℤ × ℤ, a*x.1+b*x.2 = 0 → ∃ u, g x = (f x).image (· + u)) :
    ∃ v : ℤ × ℤ, v ≠ 0 ∧ a*v.1+b*v.2 = 0 ∧ ∀ k : ℤ, ∀ x : ℤ × ℤ,
      a*x.1+b*x.2 = 0 → f x ≠ g x → f (x+k • v) = f x ∧ g (x+k • v) = g x := by
  classical
  obtain ⟨L,val,K,inj⟩ := tangent_axis unit
  have zf (x) := (legf x).1
  have zg (x) := (legg x).1
  have cf (x) := (legf x).2.2
  have cg (x) := (legg x).2.2
  have tied (x) (hx : L x = 0) : ∃ u, L u = 0 ∧ g x = (f x).image (· + u) :=
    comparison_at zf zg cf cg L (fun y hy => same y (by rwa [← val])) x hx
      (tr x (by rwa [← val]))
  obtain ⟨d,hd,eq⟩ := tied 0 (map_zero _)
  have nd : K d ≠ 0 := by
    intro h
    have dz := inj d 0 hd (map_zero _) (by rw [h,map_zero])
    exact dif (by simpa [dz] using eq.symm)
  obtain ⟨options,bound⟩ := PolyPatch.small_options P
  let D := (options 0).filter fun A => 0 ∈ A
  let h := fun (A : ↥D) x =>
    (if f x = A.val then (1 : ℤ) else 0) - (if g x = A.val then (1 : ℤ) else 0)
  have pick (A : ↥D) :
      ∃ k : ℤ, k ≠ 0 ∧ ∀ n : ℤ, ∀ x, L x = 0 → h A (x+n • (k • d)) = h A x :=
    all_marks_repeat inj zf zg cf cg tied d hd A.val (mem_filter.mp A.property).2
  choose k nz step using pick
  let m := ∏ A, k A
  have nm : m ≠ 0 := prod_ne_zero_iff.mpr (fun A _ => nz A)
  have nv : m • d ≠ 0 := by
    intro e
    have r := congrArg K e
    rw [map_zsmul,map_zero] at r
    simp [nm,nd] at r
  refine ⟨m • d,nv,by rw [← val,map_zsmul,hd,smul_zero],?_⟩
  intro n x hx neq
  have e (A : ↥D) : h A (x+n • (m • d)) = h A x := by
    obtain ⟨r,er⟩ := show k A ∣ m from dvd_prod_of_mem k (mem_univ _)
    rw [er,mul_comm (k A),mul_smul,smul_smul n r]
    exact step _ _ _ (by rwa [val])
  have fx := e ⟨f x,mem_filter.mpr ⟨bound 0 _ (zf x) (legf x).2.1,zf x⟩⟩
  have gx := e ⟨g x,mem_filter.mpr ⟨bound 0 _ (zg x) (legg x).2.1,zg x⟩⟩
  simp only [h,↓reduceIte,neq,Ne.symm neq] at fx gx
  constructor
  · by_contra! no
    rw [if_neg no] at fx
    split at fx <;> omega
  · by_contra! no
    rw [if_neg no] at gx
    split at gx <;> omega

/-! Recover the two finite-window conditions needed at the end. -/

lemma finite_period {P : Finset (ℤ × ℤ)}
    {f : (ℤ × ℤ) → Finset (ℤ × ℤ)}
    (leg : ∀ x, 0 ∈ f x ∧ IsCopy P (f x) ∧
      ∀ r ∈ f x, ∀ z, z ∈ f (x+r) ↔ r+z ∈ f x)
    {v : ℤ × ℤ} (per : Periodic f v) (W : Finset (ℤ × ℤ)) :
    ∃ T : Finset (Finset (ℤ × ℤ)),
      (∀ A ∈ T, IsCopy P A) ∧ (∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A) ∧
      (∀ x ∈ W, x + v ∈ W → ∀ A ∈ T, x ∈ A → A.image (· + v) ∈ T) := by
  let tile := fun x => (f x).image (x + ·)
  let T := W.image tile
  have at_x (x) (A) (hA : A ∈ T) (hx : x ∈ A) : A = tile x := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hA
    exact PolyPatch.tile_eq (u:=f) (fun y => (leg y).2.2) hx
  refine ⟨T,?_,?_,?_⟩
  · intro A hA
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    exact PolyPatch.offset_copy (leg x).2.1 _
  · intro x hx
    have hit : x ∈ tile x := (PolyPatch.cell_spec f x x).mpr (by simpa using (leg x).1)
    exact ⟨_,⟨mem_image_of_mem tile hx,hit⟩,fun A h => at_x x A h.1 h.2⟩
  · intro x _ hy A hA hx
    rw [at_x x A hA hx]
    have e : (tile x).image (· + v) = tile (x+v) := by
      unfold tile
      rw [image_image,per x]
      apply image_congr
      intro z _
      exact add_right_comm x z v
    rw [e]
    exact mem_image_of_mem _ hy

lemma exact_windows {P : Finset (ℤ × ℤ)}
    (h : ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ) :
    ∃ B : ℕ, ∀ r : ℕ, 0 < r → ∃ n : ℕ, r ≤ n ∧
      ∃ (Q : Finset (ℤ × ℤ)) (T : Finset (Finset (ℤ × ℤ))), IsPolyomino Q ∧
        P.card < Q.card ∧ Q.card ≤ B ∧ TilesBy P ↑Q ∧ (∀ A ∈ T, IsCopy Q A) ∧
        r * ((Finset.Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ), (n : ℤ))).filter
          (fun x => (T.filter (fun A => x ∈ A)).card ≠ 1)).card < n * n := by
  classical
  obtain ⟨Q,q,big,c,t⟩ := h
  refine ⟨Q.card,fun r hr => ?_⟩
  let W := Finset.Icc (-(r : ℤ), -(r : ℤ)) ((r : ℤ), (r : ℤ))
  obtain ⟨T,ct,cov⟩ := PolyPatch.to_windows t W
  refine ⟨r,le_rfl,Q,T,q,big,le_rfl,c,ct,?_⟩
  have no : (W.filter fun x => (T.filter fun A => x ∈ A).card ≠ 1) = ∅ := by
    apply filter_false_of_mem
    intro x hx
    obtain ⟨A,hA,unique⟩ := cov x hx
    have e : (T.filter fun A => x ∈ A) = {A} := by
      ext B
      rw [mem_filter,mem_singleton]
      exact ⟨unique B,fun hb => hb.symm ▸ hA⟩
    rw [e,card_singleton]
    simp
  change r * (W.filter fun x => (T.filter fun A => x ∈ A).card ≠ 1).card < r*r
  rw [no,card_empty,mul_zero]
  exact Nat.mul_pos hr hr

theorem main : H1 → H2 → OMA.R_mse_100293_c2_R2.H2 := by
  intro rotate slide P poly windows obstruction ambiguous
  obtain ⟨T,ct,cov⟩ := PolyPatch.from_windows (P:=P) (allow:=IsCopy P) (fun _ h => h) windows
  have tiled : TilesBy P Set.univ :=
    ⟨T,fun A ha => ⟨ct A ha,Set.subset_univ _⟩,fun x _ => cov x⟩
  let _ : TopologicalSpace (Finset (ℤ × ℤ)) := ⊥
  let _ := discreteTopology_bot (Finset (ℤ × ℤ))
  obtain ⟨X,ne,cmp,inv,legal,recurs,rigid⟩ := choose_family tiled
  have aper (f) (hf : f ∈ X) (v) (hv : v ≠ 0) : ¬ Periodic f v := by
    obtain ⟨W,fail⟩ := obstruction v hv
    exact fun p => fail (finite_period (legal f hf) p W)
  apply exact_windows
  rcases uniform_window cmp with changed|⟨D,rule⟩
  · exact rotate P poly ambiguous ⟨X,inv,legal,recurs,rigid,aper,changed⟩
  obtain ⟨f,hf,g,hg,a,b,unit,same,neq⟩ :=
    two_fronts ne cmp inv legal aper
  apply slide P poly ambiguous
  refine ⟨X,inv,legal,recurs,rigid,aper,⟨D,rule⟩,f,hf,g,hg,a,b,unit,same,neq,?_⟩
  apply periodic_disagreements (legal f hf) (legal g hg) unit same neq
  intro x hx
  have eq := rule _ (inv f hf x) _ (inv g hg x) a b unit (by
    intro y _ hy
    apply same
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    linarith)
  simpa using eq

end OMA.R_mse_100293_c2_R2_H2_R1
