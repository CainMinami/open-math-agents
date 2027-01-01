import OMAStatements.S_oeis_a220167
import Mathlib

-- Reduction oeis-a220167.R1 of A220167: Number of simple squared rectangles of order n up to symmetry.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a220167_R1

open OMA.S_oeis_a220167 Filter Topology
open scoped BigOperators Classical

/-
n counts tiles throughout. Write C for the class count and M for
the number of rooted maps with n+1 edges. The argument bounds 8C
between M - d and M + 8d. Here d counts symmetric maps, maps with a
zero current and twice the number of maps with a zero current one
edge later. Only the last term needs a shift of the asymptotic scale.
The exact recurrence below will give M times n^2 divided by the
central binomial coefficient tending to 8/243.
-/

/-
Darts of n+1 edges with a fixed reversal a. The first dart of edge 0
is the root. The cycles of p and p*a give vertices and faces. The last
two conditions on the radial quadrangulation say that incidences are
simple and that every 4-cycle bounds an edge. Compare Fusy, Poulalhon
and Schaeffer on irreducible quadrangulations. M forgets dart labels.
The recurrence is Sean A. Irvine's in OEIS A000287 (2010), cleared
of denominators, with n+1 edges.
-/
def H1 : Prop :=
  let D (n : ℕ) := Bool × Fin (n+1)
  let a (n : ℕ) : Equiv.Perm (D n) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
  let M (n : ℕ) :=
    let e := a n
    let R := (false, (0 : Fin (n+1)))
    let P := {p : Equiv.Perm (D n) //
      let q := p * e
      let V := p.SameCycle
      let F := q.SameCycle
      (∀ s : D n → Prop, s R → (∀ i, s i → s (p i) ∧ s (e i)) → ∀ i, s i) ∧
      Nat.card (Quot V) + Nat.card (Quot F) = n+3 ∧
      (∀ i, p (p i) ≠ i ∧ q (q i) ≠ i) ∧
      (∀ i j, V i j → F i j → i = j) ∧
      ∀ i j k l, V i j → F j k → V k l → F l i → i ≠ j → j ≠ k → e i = k ∨ e j = l}
    Quot (fun p q : P => ∃ g : Equiv.Perm (D n), g R = R ∧ g*e = e*g ∧ g*p.val = q.val*g)
  let b (n : ℕ) := (Nat.card (M n) : ℝ) + 2 * (-1:ℝ)^n
  ∀ n : ℕ, 4 ≤ n →
    (54*((n:ℝ)+1)^2 - 90*(n+1) + 32)*b (n+1) +
      (27*((n:ℝ)+1)^2 + 9*(n+1) - 2)*b n = 2*((n+1).centralBinom : ℝ)

-- A zero drop on some edge under unit voltage across the root.
def H2 : Prop :=
  let D (n : ℕ) := Bool × Fin (n+1)
  let a (n : ℕ) : Equiv.Perm (D n) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
  let M (n : ℕ) :=
    let e := a n
    let R := (false, (0 : Fin (n+1)))
    let P := {p : Equiv.Perm (D n) //
      let q := p * e
      let V := p.SameCycle
      let F := q.SameCycle
      (∀ s : D n → Prop, s R → (∀ i, s i → s (p i) ∧ s (e i)) → ∀ i, s i) ∧
      Nat.card (Quot V) + Nat.card (Quot F) = n+3 ∧
      (∀ i, p (p i) ≠ i ∧ q (q i) ≠ i) ∧
      (∀ i j, V i j → F i j → i = j) ∧
      ∀ i j k l, V i j → F j k → V k l → F l i → i ≠ j → j ≠ k → e i = k ∨ e j = l}
    Quot (fun p q : P => ∃ g : Equiv.Perm (D n), g R = R ∧ g*e = e*g ∧ g*p.val = q.val*g)
  let Z (n : ℕ) (m : M n) :=
    let p := m.out.val
    let e := a n
    let r := (false, (0 : Fin (n+1)))
    ∃ h : D n → ℝ, h r = 0 ∧ h (e r) = 1 ∧ (∀ i, h (p i) = h i) ∧
      (∀ i, ¬ p.SameCycle i r → ¬ p.SameCycle i (e r) →
        ∑ j : D n, (if p.SameCycle i j then h (e j) - h j else 0) = 0) ∧
      ∃ i, h i = h (e i)
  Tendsto (fun n => (Nat.card {m // Z n m} : ℝ) / Nat.card (M n)) atTop (𝓝 0)

-- Symmetries preserving the root edge as a set, including dualities.
def H3 : Prop :=
  let D (n : ℕ) := Bool × Fin (n+1)
  let a (n : ℕ) : Equiv.Perm (D n) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
  let M (n : ℕ) :=
    let e := a n
    let R := (false, (0 : Fin (n+1)))
    let P := {p : Equiv.Perm (D n) //
      let q := p * e
      let V := p.SameCycle
      let F := q.SameCycle
      (∀ s : D n → Prop, s R → (∀ i, s i → s (p i) ∧ s (e i)) → ∀ i, s i) ∧
      Nat.card (Quot V) + Nat.card (Quot F) = n+3 ∧
      (∀ i, p (p i) ≠ i ∧ q (q i) ≠ i) ∧
      (∀ i j, V i j → F i j → i = j) ∧
      ∀ i j k l, V i j → F j k → V k l → F l i → i ≠ j → j ≠ k → e i = k ∨ e j = l}
    Quot (fun p q : P => ∃ g : Equiv.Perm (D n), g R = R ∧ g*e = e*g ∧ g*p.val = q.val*g)
  let U (n : ℕ) (m : M n) :=
    let p := m.out.val
    let e := a n
    let r := (false, (0 : Fin (n+1)))
    ∃ g : Equiv.Perm (D n), g*e = e*g ∧ (g r = r ∨ g r = e r) ∧
      ((g ≠ 1 ∧ g*p = p*g) ∨ g*p = p⁻¹*g ∨ g*p = (p*e)*g ∨ g*p = (p*e)⁻¹*g)
  Tendsto (fun n => (Nat.card {m // U n m} : ℝ) / Nat.card (M n)) atTop (𝓝 0)

/-
Finite correspondence. Use horizontal segments and the extra root
edge as in Brooks, Smith, Stone and Tutte and X. Nie, arXiv:2612.40591,
section 3. Among asymmetric maps with no zero drop, the ones
missed by this construction or yielding a symmetric tiling must
have a crossing. In a primal or dual face join
a pair of equal-potential corners. The diagonal is the unique zero
edge so its deletion and the side bit recover the input.
-/
def H4 : Prop :=
  let D (n : ℕ) := Bool × Fin (n+1)
  let a (n : ℕ) : Equiv.Perm (D n) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
  let M (n : ℕ) :=
    let e := a n
    let R := (false, (0 : Fin (n+1)))
    let P := {p : Equiv.Perm (D n) //
      let q := p * e
      let V := p.SameCycle
      let F := q.SameCycle
      (∀ s : D n → Prop, s R → (∀ i, s i → s (p i) ∧ s (e i)) → ∀ i, s i) ∧
      Nat.card (Quot V) + Nat.card (Quot F) = n+3 ∧
      (∀ i, p (p i) ≠ i ∧ q (q i) ≠ i) ∧
      (∀ i j, V i j → F i j → i = j) ∧
      ∀ i j k l, V i j → F j k → V k l → F l i → i ≠ j → j ≠ k → e i = k ∨ e j = l}
    Quot (fun p q : P => ∃ g : Equiv.Perm (D n), g R = R ∧ g*e = e*g ∧ g*p.val = q.val*g)
  let Z (n : ℕ) (m : M n) :=
    let p := m.out.val
    let e := a n
    let r := (false, (0 : Fin (n+1)))
    ∃ h : D n → ℝ, h r = 0 ∧ h (e r) = 1 ∧ (∀ i, h (p i) = h i) ∧
      (∀ i, ¬ p.SameCycle i r → ¬ p.SameCycle i (e r) →
        ∑ j : D n, (if p.SameCycle i j then h (e j) - h j else 0) = 0) ∧
      ∃ i, h i = h (e i)
  let U (n : ℕ) (m : M n) :=
    let p := m.out.val
    let e := a n
    let r := (false, (0 : Fin (n+1)))
    ∃ g : Equiv.Perm (D n), g*e = e*g ∧ (g r = r ∨ g r = e r) ∧
      ((g ≠ 1 ∧ g*p = p*g) ∨ g*p = p⁻¹*g ∨ g*p = (p*e)*g ∨ g*p = (p*e)⁻¹*g)
  let B (n : ℕ) (r : SquaredRect n) := ¬ Function.Injective (fun u : Bool × Bool × Bool =>
      ((if u.2.2 then r.height else r.width), (if u.2.2 then r.width else r.height),
        r.squares.image (applySymmetry r.width r.height u.1 u.2.1 u.2.2)))
  ∀ n ≥ 3, ∃ f : SquaredRect n ↪ M n,
    Nonempty ({m : M n // ¬ U n m ∧ ¬ Z n m ∧ ∀ r, f r = m → B n r} ↪
      (Bool × {m // Z (n+1) m}))

lemma tile_ext {n : ℕ} {r s : SquaredRect n}
    (h : (r.width, r.height, r.squares) = (s.width, s.height, s.squares)) : r = s := by
  cases r
  cases s
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

lemma in_box {n : ℕ} (r : SquaredRect n) (a b c : Bool)
    (q : ℕ × ℕ × ℕ) (hq : q ∈ r.squares) :
    let p := applySymmetry r.width r.height a b c q
    p.1 + p.2.2 ≤ (if c then r.height else r.width) ∧
    p.2.1 + p.2.2 ≤ (if c then r.width else r.height) := by
  have h := r.square_bound q hq
  cases c <;> simp [applySymmetry] <;> split_ifs <;> omega

lemma side_same (w h : ℕ) (a b c : Bool) (q : ℕ × ℕ × ℕ) :
    (applySymmetry w h a b c q).2.2 = q.2.2 := by
  cases c <;> rfl

lemma make_view {n : ℕ} (r : SquaredRect n) (u : Bool × Bool × Bool) :
    ∃ t : SquaredRect n, (t.width, t.height, t.squares) =
      ((if u.2.2 then r.height else r.width), (if u.2.2 then r.width else r.height),
       r.squares.image (applySymmetry r.width r.height u.1 u.2.1 u.2.2)) := by
  rcases u with ⟨a,b,c⟩
  let f := applySymmetry r.width r.height a b c
  have hinj : Set.InjOn f ↑r.squares := by
    intro p hp q hq e
    have P := r.square_bound p hp
    have Q := r.square_bound q hq
    cases c <;> simp [f, applySymmetry] at e <;> split_ifs at e <;>
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  have hcard := Finset.card_image_iff.mpr hinj
  have hside (q : ℕ × ℕ × ℕ) : (f q).2.2 = q.2.2 := side_same _ _ _ _ _ _
  refine ⟨{
    width := if c then r.height else r.width
    height := if c then r.width else r.height
    squares := r.squares.image f
    width_pos := by split <;> first | exact r.height_pos | exact r.width_pos
    height_pos := by split <;> first | exact r.height_pos | exact r.width_pos
    order_ge_two := r.order_ge_two
    card_squares := hcard.trans r.card_squares
    square_pos := ?_
    square_bound := ?_
    disjoint_interiors := ?_
    area_eq := ?_
    primitive := ?_
    simple := ?_
  }, rfl⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [hside]
    exact r.square_pos p hp
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact in_box r a b c p hp
  · intro p hp q hq ne
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
    have P := r.square_bound s hs
    have Q := r.square_bound t ht
    have D := r.disjoint_interiors s hs t ht (fun e => ne (congrArg f e))
    cases c <;> simp [f, applySymmetry] <;> split_ifs <;> omega
  · rw [Finset.sum_image hinj]
    simp only [hside, r.area_eq]
    split <;> simp [Nat.mul_comm]
  · rw [Finset.gcd_image]
    simpa only [Function.comp_def,hside] using r.primitive
  · intro tiles hsub h2 hn x X y Y bound
    obtain ⟨S,hS,rfl⟩ := Finset.subset_image_iff.mp hsub
    have J : Set.InjOn f ↑S := hinj.mono hS
    rw [Finset.card_image_iff.mpr J] at h2 hn
    rw [Finset.sum_image J]
    simp only [hside]
    let l := if c then y else x
    let L := if c then Y else X
    let d := if c then x else y
    let D := if c then X else Y
    apply lt_of_lt_of_le (r.simple S hS h2 hn
      (if a then r.width-L else l) (if a then r.width-l else L)
      (if b then r.height-D else d) (if b then r.height-d else D) ?_)
    · have hw : (if a then r.width-l else L) - (if a then r.width-L else l) ≤ L-l := by
        split <;> omega
      have hh : (if b then r.height-d else D) - (if b then r.height-D else d) ≤ D-d := by
        split <;> omega
      apply le_trans (Nat.mul_le_mul hw hh)
      cases c <;> simp [L,l,D,d,mul_comm]
    · intro q hq
      have h := bound (f q) (Finset.mem_image_of_mem f hq)
      have B := r.square_bound q (hS hq)
      cases c <;> simp [l,L,d,D,f,applySymmetry] at h ⊢ <;> split_ifs at * <;> omega

lemma flip_twice (a b : Bool) (w x s : ℕ) (h : x + s ≤ w) :
    (if b then w - (if a then w-x-s else x) - s else (if a then w-x-s else x)) =
    (if xor a b then w-x-s else x) := by
  cases a <;> cases b <;> simp
  omega

lemma trans_view {n : ℕ} {r s t : SquaredRect n}
    (e : SameDissection r s) (d : SameDissection s t) : SameDissection r t := by
  obtain ⟨a,b,c,hs,es⟩ := e
  obtain ⟨x,y,z,ht,et⟩ := d
  refine ⟨xor a (if c then y else x), xor b (if c then x else y), xor c z, ?_, ?_⟩
  · rw [← ht]
    cases c <;> cases z <;> simp at hs <;> simp [← hs.1, ← hs.2]
  · rw [et,es,Finset.image_image]
    apply Finset.image_congr
    intro q hq
    obtain ⟨hw,hh⟩ := r.square_bound q hq
    cases c <;> simp at hs <;> cases z <;>
      simp [applySymmetry, ← hs.1, ← hs.2, flip_twice _ _ _ _ _ hw, flip_twice _ _ _ _ _ hh]

lemma symm_view {n : ℕ} {r s : SquaredRect n}
    (e : SameDissection r s) : SameDissection s r := by
  obtain ⟨a,b,c,hs,es⟩ := e
  refine ⟨if c then b else a, if c then a else b, c, ?_, ?_⟩
  · cases c <;> simp at hs <;> simp [← hs.1, ← hs.2]
  · rw [es,Finset.image_image]
    symm
    refine Eq.trans (Finset.image_congr (g := id) ?_) Finset.image_id
    intro q hq
    obtain ⟨hw,hh⟩ := r.square_bound q hq
    rcases q with ⟨X,Y,S⟩
    dsimp only at hw hh
    have hx : r.width - (r.width-X-S) - S = X := by omega
    have hy : r.height - (r.height-Y-S) - S = Y := by omega
    cases c <;> simp at hs <;> cases a <;> cases b <;>
      simp only [Function.comp_apply, applySymmetry, ← hs.1, ← hs.2, Bool.false_eq_true,
        ↓reduceIte, hx, hy, id_eq]

lemma view_of_class {n : ℕ} (r s : SquaredRect n)
    (e : Quot.mk SameDissection r = Quot.mk SameDissection s) : SameDissection r s := by
  let P : Quot (@SameDissection n) → Prop :=
    Quot.lift (SameDissection r) (fun _ _ h => propext
      ⟨fun g => trans_view g h, fun g => trans_view g (symm_view h)⟩)
  change P (Quot.mk SameDissection s)
  rw [← e]
  exact ⟨false,false,false,rfl,by
    have h : applySymmetry r.width r.height false false false = id := rfl
    rw [h, Finset.image_id]⟩

lemma orbit_bounds (n : ℕ) [Finite (SquaredRect n)] :
    let E := {r : SquaredRect n // ¬ Function.Injective (fun u : Bool × Bool × Bool =>
      ((if u.2.2 then r.height else r.width), (if u.2.2 then r.width else r.height),
        r.squares.image (applySymmetry r.width r.height u.1 u.2.1 u.2.2)))}
    Nat.card (SquaredRect n) ≤ dissectionCount n * 8 ∧
    dissectionCount n * 8 ≤ Nat.card (SquaredRect n) + Nat.card E * 8 := by
  classical
  intro E
  let Q := Quot (@SameDissection n)
  let U := Bool × Bool × Bool
  let V := fun (q : Q) (u : U) => (make_view q.out u).choose
  have eqV (q : Q) (u : U) := (make_view q.out u).choose_spec
  have hV (q : Q) (u : U) : Quot.mk SameDissection (V q u) = q := by
    refine Eq.trans (Quot.sound ?_) q.out_eq
    apply symm_view
    refine ⟨u.1,u.2.1,u.2.2,?_⟩
    have h := eqV q u
    change ((V q u).width, (V q u).height, (V q u).squares) = _ at h
    cases u with
    | mk a u =>
      rcases u with ⟨b,c⟩
      cases c <;> simp at h ⊢ <;> exact ⟨⟨h.1.symm,h.2.1.symm⟩,h.2.2⟩
  have hU : Nat.card U = 8 := by simp [U, Nat.card_eq_fintype_card]
  change Nat.card (SquaredRect n) ≤ Nat.card Q * 8 ∧
    Nat.card Q * 8 ≤ Nat.card (SquaredRect n) + Nat.card E * 8
  rw [← hU, ← Nat.card_prod, ← Nat.card_prod]
  constructor
  · apply Nat.card_le_card_of_surjective (fun z : Q × U => V z.1 z.2)
    intro r
    let q : Q := Quot.mk SameDissection r
    obtain ⟨a,b,c,hd,he⟩ := view_of_class q.out r q.out_eq
    refine ⟨(q,a,b,c), tile_ext ?_⟩
    refine (eqV q (a,b,c)).trans ?_
    cases c <;> simp at hd ⊢ <;> exact ⟨hd.1,hd.2,he.symm⟩
  · let F : Q × U → SquaredRect n ⊕ (E × U) := fun z =>
      if h : ¬ Function.Injective (fun u => V z.1 u) then
        Sum.inr (⟨z.1.out, fun k => h (fun u v e => k (by
          dsimp only at e ⊢
          rw [← eqV z.1 u, ← eqV z.1 v]
          change ((V z.1 u).width,(V z.1 u).height,(V z.1 u).squares) =
            ((V z.1 v).width,(V z.1 v).height,(V z.1 v).squares)
          rw [e]))⟩, z.2)
      else Sum.inl (V z.1 z.2)
    rw [← Nat.card_sum]
    apply Nat.card_le_card_of_injective F
    rintro ⟨q,u⟩ ⟨p,v⟩ e
    dsimp only [F] at e
    by_cases h : ¬ Function.Injective (V q) <;> by_cases k : ¬ Function.Injective (V p) <;>
      simp only [h, k, ↓reduceDIte] at e
    · have d := Prod.mk.inj (Sum.inr.inj e)
      have a : q.out = p.out := congrArg Subtype.val d.1
      exact Prod.ext (q.out_eq.symm.trans ((congrArg (Quot.mk SameDissection) a).trans p.out_eq)) d.2
    · contradiction
    · contradiction
    · have a := Sum.inl.inj e
      have b : q = p := (hV q u).symm.trans ((congrArg (Quot.mk SameDissection) a).trans (hV p v))
      subst p
      exact Prod.ext rfl (not_not.mp h a)

lemma exceptional_bound {A X Y : Type} [Finite A] [Finite X] [Finite Y]
    (B : A → Prop) (U Z : X → Prop) (f : A ↪ X)
    (g : {x : X // ¬ U x ∧ ¬ Z x ∧ ∀ r, f r = x → B r} ↪ Bool × Y) :
    Nat.card X + Nat.card {a // B a} ≤
      Nat.card A + (Nat.card {x // U x} + Nat.card {x // Z x} + 2 * Nat.card Y) := by
  let W := {x : X // ¬ U x ∧ ¬ Z x ∧ ∀ r, f r = x → B r}
  let good := {a // ¬ B a}
  let T := good ⊕ ({x // U x} ⊕ {x // Z x}) ⊕ W
  let cover : T → X := Sum.elim (fun a => f a.val)
    (Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val)
  have onto : Function.Surjective cover := by
    intro x
    by_cases h : U x
    · exact ⟨.inr (.inl (.inl ⟨x,h⟩)),rfl⟩
    by_cases k : Z x
    · exact ⟨.inr (.inl (.inr ⟨x,k⟩)),rfl⟩
    by_cases d : ∀ a, f a = x → B a
    · exact ⟨.inr (.inr ⟨x,h,k,d⟩),rfl⟩
    push Not at d
    obtain ⟨a,e,ha⟩ := d
    exact ⟨.inl ⟨a,ha⟩,e⟩
  have C := Nat.card_le_card_of_surjective cover onto
  have G : Nat.card W ≤ 2 * Nat.card Y := by
    simpa only [Nat.card_prod, show Nat.card Bool = 2 by simp] using
      Nat.card_le_card_of_injective g g.injective
  have H : Nat.card {a // B a} + Nat.card good = Nat.card A := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl B)
  dsimp only [T] at C
  simp only [Nat.card_sum] at C
  omega

lemma central_ratio (n : ℕ) :
    (↑n+1 : ℝ) * (n+1).centralBinom = (4*(n : ℝ)+2) * n.centralBinom := by
  have h : ((n : ℝ) + 1) * (n+1).centralBinom =
      2 * (2 * (n : ℝ) + 1) * n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [h]
  ring

lemma contract_limit (x A B : ℕ → ℝ)
    (ha : Tendsto A atTop (𝓝 (1/27))) (hb : Tendsto B atTop (𝓝 (1/8)))
    (h : ∀ᶠ n in atTop, x (n+1) = A n - B n * x n) :
    Tendsto x atTop (𝓝 (8/243)) := by
  let L : ℝ := 8/243
  have hr : Tendsto (fun n => A n - B n * L - L) atTop (𝓝 0) := by
    convert (ha.sub (hb.mul_const L)).sub_const L using 2
    norm_num [L]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n in atTop, |x (n+1)-L| ≤ ε/4 + (1/2)*|x n-L| := by
    filter_upwards [h, (hr.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε/4 by
      rw [abs_zero]; linarith))), (hb.abs.eventually (gt_mem_nhds
        (show |(1/8 : ℝ)| < 1/2 by norm_num)))] with n hx he hc
    rw [hx, show A n - B n * x n - L = (A n - B n * L - L) - B n * (x n-L) by ring]
    have t := abs_sub_le (A n - B n * L - L) 0 (B n * (x n-L))
    rw [sub_zero, zero_sub, abs_neg] at t
    refine t.trans (add_le_add (le_of_lt he) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hc) (abs_nonneg _)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  have H (k : ℕ) : |x (N+k)-L| ≤ ε/2 + (1/2)^k * |x N-L| := by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ]
      linarith [hN (N+k) (by omega)]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).mul_const |x N-L|
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (show (0:ℝ) * |x N-L| < ε/2 by simp [hε])))
  refine ⟨N+K, ?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rw [Real.dist_eq]
  exact (H k).trans_lt (by linarith [show (1/2 : ℝ)^k * |x N-L| < ε/2 from hK k (by omega)])

lemma wallis_central (n : ℕ) :
    Real.Wallis.W n = ((4:ℝ)^n)^2 / ((n.centralBinom : ℝ)^2 * (2*n+1)) := by
  have h : (n.centralBinom : ℝ) * n.factorial * n.factorial = (2*n).factorial := by
    have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n = n by omega] at e
    exact_mod_cast e
  have hp : (0:ℝ) < n.factorial := by positivity
  have hc : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  rw [Real.Wallis.W_eq_factorial_ratio, ← h, pow_mul, ← pow_mul (4:ℝ), mul_comm n 2,
    pow_mul (4:ℝ) 2 n]
  norm_num
  field_simp

lemma normalized_binom :
    Tendsto (fun n : ℕ => (n.centralBinom : ℝ) * Real.sqrt n / 4^n)
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hi : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := Real.Wallis.tendsto_W_nhds_pi_div_two.mul (hi.const_add 2)
  have he : Tendsto (fun n : ℕ => Real.sqrt (1 / (Real.Wallis.W n * (2 + 1 / n))))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    have H := ((tendsto_const_nhds (x := (1:ℝ))).div h (by positivity)).sqrt
    rw [show Real.pi / 2 * (2 + 0) = Real.pi by ring, Real.sqrt_div (by norm_num), Real.sqrt_one] at H
    exact H
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  rw [wallis_central, show (2 + 1 / (n:ℝ)) = (2*n+1)/n by field_simp]
  rw [show (1:ℝ) / (((4:ℝ)^n)^2 / ((n.centralBinom : ℝ)^2 * (2*n+1)) * ((2*n+1)/n)) =
      ((n.centralBinom:ℝ) * Real.sqrt n / 4^n)^2 by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    field_simp]
  exact Real.sqrt_sq (by positivity)

-- On dividing the affine recurrence by the central binomial scale,
-- the multiplier of the preceding term tends to -1/8.
lemma recurrence_limit (b : ℕ → ℝ)
    (hb : ∀ n : ℕ, 4 ≤ n →
      (54*((n:ℝ)+1)^2 - 90*(n+1) + 32)*b (n+1) +
        (27*((n:ℝ)+1)^2 + 9*(n+1) - 2)*b n = 2*((n+1).centralBinom : ℝ)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * b n / n.centralBinom) atTop (𝓝 (8/243)) := by
  let i (n : ℕ) := (1:ℝ) / n
  let j (n : ℕ) := (1:ℝ) / (n+1)
  let D (n : ℕ) := 54 - 90 * j n + 32 * j n ^ 2
  let E (n : ℕ) := 27 + 63 * i n + 34 * i n ^ 2
  let T (n : ℕ) := (1+i n)/(4+2*i n)
  have hi : Tendsto i atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hj : Tendsto j atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Tendsto D atTop (𝓝 54) := by
    simpa using (((hj.const_mul 90).const_sub 54).add ((hj.pow 2).const_mul 32))
  have he : Tendsto E atTop (𝓝 27) := by
    simpa using (((hi.const_mul 63).const_add 27).add ((hi.pow 2).const_mul 34))
  have ht : Tendsto T atTop (𝓝 (1/4)) := by
    convert ((hi.const_add 1).div ((hi.const_mul 2).const_add 4) (by norm_num)) using 2 <;> norm_num
    rfl
  apply contract_limit _ (fun n => 2/D n) (fun n => E n*T n/D n)
  · convert (tendsto_const_nhds (x := (2:ℝ))).div hd (by norm_num) using 2 <;> norm_num
  · convert (he.mul ht).div hd (by norm_num) using 2 <;> norm_num
  filter_upwards [eventually_ge_atTop 4, hd.eventually (lt_mem_nhds
    (show (0:ℝ)<54 by norm_num))] with n hn hd'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have cp : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have cp' : (0:ℝ) < (n+1).centralBinom := by exact_mod_cast Nat.centralBinom_pos (n+1)
  have dt : T n * (n+1).centralBinom = (n.centralBinom:ℝ) := by
    dsimp only [T,i]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity : (4:ℝ)+2*(1/n) ≠ 0)]
    field_simp
    linarith [central_ratio n]
  have de : D n * ((n:ℝ)+1)^2 = 54*((n:ℝ)+1)^2 - 90*(n+1) + 32 := by
    dsimp only [D,j]
    field_simp
  have ee : E n * (n:ℝ)^2 = 27*((n:ℝ)+1)^2 + 9*(n+1) - 2 := by
    dsimp only [E,i]
    field_simp
    ring
  have hh := hb n hn
  rw [← de, ← ee] at hh
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination (n.centralBinom : ℝ) * hh + E n * (n:ℝ)^2 * b n * dt

lemma oscillation_small :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (2 * (-1:ℝ)^n) / n.centralBinom)
      atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<4)).const_mul 2
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ ht
  filter_upwards [eventually_ge_atTop 4] with n hn
  have h : (4:ℝ)^n < n * (n.centralBinom:ℝ) := by
    exact_mod_cast Nat.four_pow_lt_mul_centralBinom n hn
  have cp : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  simp only [sub_zero, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    Nat.abs_cast, abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp
  exact h.le

lemma maps_scaled (m : ℕ → ℕ)
    (hm : let b (n : ℕ) := (m n : ℝ) + 2 * (-1:ℝ)^n
          ∀ n : ℕ, 4 ≤ n →
            (54*((n:ℝ)+1)^2 - 90*(n+1) + 32)*b (n+1) +
              (27*((n:ℝ)+1)^2 + 9*(n+1) - 2)*b n = 2*((n+1).centralBinom : ℝ)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * m n / n.centralBinom) atTop (𝓝 (8/243)) := by
  let b (n : ℕ) := (m n : ℝ) + 2 * (-1:ℝ)^n
  have H := (recurrence_limit b hm).sub oscillation_small
  rw [sub_zero] at H
  refine H.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [b]
  ring

lemma one_edge_shift {z : ℕ → ℕ}
    (hz : Tendsto (fun n : ℕ => (n:ℝ)^2 * z n / n.centralBinom) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * z (n+1) / n.centralBinom) atTop (𝓝 0) := by
  have hj : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((hz.comp (tendsto_add_atTop_nat 1)).mul ((hj.const_sub 1).pow 2)).mul
    ((hj.const_mul 2).const_sub 4)
  rw [zero_mul, zero_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have cp : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have cq : (0:ℝ) < (n+1).centralBinom := by exact_mod_cast Nat.centralBinom_pos (n+1)
  dsimp only [Function.comp_apply]
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination - ((n:ℝ)^2 * z (n+1)) * central_ratio n

lemma small_scaled {m z : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ => (n:ℝ)^2 * m n / n.centralBinom) atTop (𝓝 (8/243)))
    (hz : Tendsto (fun n => (z n : ℝ) / m n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * z n / n.centralBinom) atTop (𝓝 0) := by
  have H := hm.mul hz
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [hm.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 8/243))] with n hn
  have h : (m n : ℝ) ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_div] at hn
    exact lt_irrefl _ hn
  field_simp

lemma dissection_squeeze (m z u c : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (n:ℝ)^2 * m n / n.centralBinom) atTop (𝓝 (8/243)))
    (hz : Tendsto (fun n => (z n : ℝ) / m n) atTop (𝓝 0))
    (hu : Tendsto (fun n => (u n : ℝ) / m n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop,
      let d := u n + z n + 2 * z (n+1)
      m n ≤ c n * 8 + d ∧ c n * 8 ≤ m n + 8*d) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * c n / n.centralBinom) atTop (𝓝 (1/243)) := by
  have hz' := small_scaled hm hz
  have he := ((small_scaled hm hu).add hz').add ((one_edge_shift hz').const_mul 2)
  have lo := (hm.sub he).div_const 8
  have hi := (hm.add (he.const_mul 8)).div_const 8
  norm_num at lo hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [h] with n hn
    have hy : (m n:ℝ) ≤ c n * (8:ℝ) + ((u n:ℝ) + z n + 2*z (n+1)) := by
      exact_mod_cast hn.1
    have hc : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
    field_simp
    linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (n:ℝ))]
  · filter_upwards [h] with n hn
    have hy : (c n:ℝ) * 8 ≤ (m n:ℝ) + 8 * ((u n:ℝ) + z n + 2*z (n+1)) := by
      exact_mod_cast hn.2
    have hc : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
    field_simp
    linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (n:ℝ))]

lemma final_scale (c : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2 * c n / n.centralBinom) atTop (𝓝 (1/243))) :
    Tendsto (fun n : ℕ => (c n : ℝ) /
        ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi)))
      atTop (𝓝 1) := by
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have H := (h.mul normalized_binom).mul_const (243 * Real.sqrt Real.pi)
  rw [show (1:ℝ)/243 * (1 / Real.sqrt Real.pi) * (243 * Real.sqrt Real.pi) = 1 by
    field_simp] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  rw [show (-(5:ℝ)/2) = -((↑(2:ℕ):ℝ) + 1/2) by norm_num, Real.rpow_neg h'.le,
      Real.rpow_add h', Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  field_simp

lemma combine (M : ℕ → Type) [∀ n, Finite (M n)]
    (U Z : (n : ℕ) → M n → Prop)
    (hm : let b (n : ℕ) := (Nat.card (M n) : ℝ) + 2 * (-1:ℝ)^n
          ∀ n : ℕ, 4 ≤ n →
            (54*((n:ℝ)+1)^2 - 90*(n+1) + 32)*b (n+1) +
              (27*((n:ℝ)+1)^2 + 9*(n+1) - 2)*b n = 2*((n+1).centralBinom : ℝ))
    (hz : Tendsto (fun n => (Nat.card {m // Z n m} : ℝ) / Nat.card (M n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => (Nat.card {m // U n m} : ℝ) / Nat.card (M n)) atTop (𝓝 0))
    (hf :
      let B (n : ℕ) (r : SquaredRect n) := ¬ Function.Injective (fun u : Bool × Bool × Bool =>
          ((if u.2.2 then r.height else r.width), (if u.2.2 then r.width else r.height),
            r.squares.image (applySymmetry r.width r.height u.1 u.2.1 u.2.2)))
      ∀ n ≥ 3, ∃ f : SquaredRect n ↪ M n,
        Nonempty ({m : M n // ¬ U n m ∧ ¬ Z n m ∧ ∀ r, f r = m → B n r} ↪
          (Bool × {m // Z (n+1) m}))) :
    Tendsto (fun n : ℕ => (dissectionCount n : ℝ) /
        ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi)))
      atTop (𝓝 1) := by
  apply final_scale
  apply dissection_squeeze (fun n => Nat.card (M n)) (fun n => Nat.card {m // Z n m})
    (fun n => Nat.card {m // U n m}) _ (maps_scaled _ hm) hz hu
  filter_upwards [eventually_ge_atTop 3] with n hn
  dsimp only
  obtain ⟨f,⟨g⟩⟩ := hf n hn
  let _ : Finite (SquaredRect n) := Finite.of_injective f f.injective
  have h1 := Nat.card_le_card_of_injective f f.injective
  have h2 := exceptional_bound _ (U n) (Z n) f g
  have h3 := orbit_bounds n
  dsimp only at h2 h3
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a220167.main := by
  intro hm hz hu hf
  unfold H4 at hf
  extract_lets D a M Z U B at hf
  exact combine M U Z hm hz hu hf

end OMA.R_oeis_a220167_R1
