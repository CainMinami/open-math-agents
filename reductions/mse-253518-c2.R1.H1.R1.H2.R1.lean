import OMAReductions.R_mse_253518_c2_R1_H1_R1
import Mathlib

-- Copyright 2027 Dirac-sea1. Licensed under the Apache License, Version 2.0.
-- Credit: @Dirac-sea1 with OpenAI Codex (GPT-6).
-- Source: Apple, https://math.stackexchange.com/questions/253518
-- Source: @mikkolaaks0, PR #414500, for flags and the parent.
-- Source: @jgsuresh, PR #422169, for cyclic packing and fan heights.
-- Source: @charlesbreeze, PR #422313, for corner separation.
-- Source: @Genbox, for the original formalization.
-- Source: @bigdegenenergy, PR #412795, for half-square conventions.
-- Source: @TheWaler's LTS notes 3383824 and 3383825 on balanced matchings.
-- Modifications: use one diagonal direction for source donors, separate
-- their bins before permuting the target, and allow several target roots.
-- The helper arguments from the two sibling files are incorporated here
-- since this reduction imports only its registered parent and Mathlib.

open Finset OMA.S_mse_253518_c2
namespace OMA.R_mse_253518_c2_R1_H1_R1_H2_R1

/-!
Dense branch. Write n for the number of cells and V for their set of
lattice corners. A packed corner carries its entire fan by one motion.
One can use a forest, with at most 2n+3-|V| roots, in place of a tree.
Each new target cell reached by a bridge saves a distinct source fan
root. This gives at most |V|-(n-|R|) <= n+3 flag roots.

H1 is a donor problem with no target contacts. Choose floor(n/2) or
more SW-NE diagonals with all their endpoint fans in different bins.
The fixed direction makes the candidate diagonals a union of paths.
The proof below permutes and rotates the bins to handle every target
matching of size at least |V|-n-3. It uses no compatibility between
different edges of the matching.

H2 asks for a rooted packing only when every target matching is too
small. It has no smaller-instance hypothesis, individual flag heights
or translations. Both H1 and H2 are open assumptions of this reduction.
-/

open Filter Topology in
set_option maxHeartbeats 3200000 in
private lemma regular (A : Finset Cell) :
    edgeConnected A → IsConnected (shape A)ᶜ →
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A := by
  classical
  let ray (p : Cell) (x y : ℤ) : ℤ :=
    if x = p.1 ∧ p.2 < y then 1 else 0

  let Walk (A : Finset Cell) (p q : Cell) (f : ℤ → ℤ → ℤ) : Prop :=
    (∀ x y : ℤ, (x, y) ∉ A ∨ (x, y - 1) ∉ A →
      f (x+1) y - f x y = ray q x y - ray p x y) ∧
    (∀ x y : ℤ, (x, y) ∉ A ∨ (x - 1, y) ∉ A → f x (y+1) = f x y)

  have reverseStep {p q : Cell} {f : ℤ → ℤ → ℤ} (h : Walk A p q f) : Walk A q p (fun x y => -f x y) := by
    constructor
    · intro x y he
      dsimp only
      have := h.1 x y he
      omega
    · intro x y he
      exact congrArg Neg.neg (h.2 x y he)

  have joinStep {p q r : Cell} {f g : ℤ → ℤ → ℤ} (h : Walk A p q f) (k : Walk A q r g) :
      Walk A p r (fun x y => f x y + g x y) := by
    constructor
    · intro x y he
      dsimp only
      have := h.1 x y he
      have := k.1 x y he
      omega
    · intro x y he
      dsimp only
      rw [h.2 x y he, k.2 x y he]

  have rightStep {a b : ℤ} (hp : (a,b) ∈ A) (hq : (a+1,b) ∈ A) :
      Walk A (a,b) (a+1,b) (fun x y => -ray (a+1,b) x y) := by
    constructor
    · intro x y _
      have e : ray (a+1,b) (x+1) y = ray (a,b) x y := by simp [ray]
      dsimp only
      rw [e]
      omega
    · intro x y he
      by_cases h : x = a+1 ∧ y = b
      · obtain ⟨rfl, rfl⟩ := h
        simp [hp, hq] at he
      · simp only [ray]
        split_ifs <;> omega

  have upStep {a b : ℤ} (hp : (a,b) ∈ A) (hq : (a,b+1) ∈ A) :
      Walk A (a,b) (a,b+1) (fun _ _ => 0) := by
    constructor
    · intro x y he
      by_cases h : x = a ∧ y = b+1
      · obtain ⟨rfl, rfl⟩ := h
        simp [hp, hq] at he
      · simp only [ray]
        split_ifs <;> omega
    · intro _ _ _
      rfl

  have oneStep {p q : Cell} (hp : p ∈ A) (hq : q ∈ A)
      (ha : |p.1-q.1| + |p.2-q.2| = 1) : ∃ g, Walk A p q g := by
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    change |a-c| + |b-d| = 1 at ha
    have cases : (c = a+1 ∧ d = b) ∨ (a = c+1 ∧ b = d) ∨
        (c = a ∧ d = b+1) ∨ (a = c ∧ b = d+1) := by
      rw [abs_eq_max_neg, abs_eq_max_neg] at ha
      omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(fun x y => -ray (a+1,d) x y), rightStep hp hq⟩
    · exact ⟨(fun x y => - -ray (c+1,b) x y), reverseStep (p := (c,b)) (q := (c+1,b)) (f := fun x y => -ray (c+1,b) x y) (rightStep hq hp)⟩
    · exact ⟨(fun _ _ => 0), upStep hp hq⟩
    · exact ⟨(fun _ _ => -0), reverseStep (p := (a,d)) (q := (a,d+1)) (f := fun _ _ => 0) (upStep hq hp)⟩

  have walkExists {p q : Cell} (hc : edgeConnected A) (hp : p ∈ A) (ht : q ∈ A) :
      ∃ f, Walk A p q f := by
    let B := A.filter fun w => ∃ f, Walk A p w f
    have hb : B ⊆ A := Finset.filter_subset _ _
    have pb : p ∈ B := by
      refine Finset.mem_filter.mpr ⟨hp, fun _ _ => 0, ?_⟩
      simp [Walk]
    have h : B = A := by
      by_contra h
      obtain ⟨s, hs, t, ht', he⟩ := hc B hb ⟨p,pb⟩ h
      obtain ⟨ta,tb⟩ := Finset.mem_sdiff.mp ht'
      obtain ⟨f,hf⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨g,hg⟩ := oneStep (hb hs) ta he
      exact tb (Finset.mem_filter.mpr ⟨ta, (fun x y => f x y + g x y), joinStep hf hg⟩)
    have qb : q ∈ B := h.symm ▸ ht
    exact (Finset.mem_filter.mp qb).2

  /-
  A colouring constant on edge-neighbouring vacant squares is constant
  throughout a connected complement. At a grid vertex outside the shape
  all four incident squares are vacant, so the same argument applies there.
  -/

  let Flat (A : Finset Cell) (c : ℤ → ℤ → ℤ) : Prop :=
    (∀ x y, (x,y) ∉ A → (x+1,y) ∉ A → c x y = c (x+1) y) ∧
    (∀ x y, (x,y) ∉ A → (x,y+1) ∉ A → c x y = c x (y+1))

  have nearFloor (a : ℝ) :
      ∀ᶠ w in 𝓝 a, (⌊w⌋ : ℝ) ≤ a ∧ a ≤ (⌊w⌋ : ℝ) + 1 := by
    have ev : Set.Ioo ((⌈a⌉ : ℝ)-1) ((⌊a⌋ : ℝ)+1) ∈ 𝓝 a :=
      Ioo_mem_nhds (by linarith [Int.ceil_lt_add_one a]) (Int.lt_floor_add_one a)
    filter_upwards [ev] with w hw
    have h1 : ⌊w⌋ < ⌊a⌋ + 1 := Int.floor_lt.mpr (by push_cast; exact hw.2)
    have h2 : ⌈a⌉ - 1 ≤ ⌊w⌋ := Int.le_floor.mpr (by push_cast; exact hw.1.le)
    have h3 : (⌊w⌋ : ℝ) ≤ (⌊a⌋ : ℝ) := Int.cast_le.mpr (by omega)
    have h4 : (⌈a⌉ : ℝ) ≤ (⌊w⌋ : ℝ)+1 := by
      exact_mod_cast (show ⌈a⌉ ≤ ⌊w⌋ + 1 by omega)
    exact ⟨h3.trans (Int.floor_le a), (Int.le_ceil a).trans h4⟩

  have onSide (a : ℝ) (j : ℤ) (hl : (j : ℝ) ≤ a) (hu : a ≤ (j : ℝ)+1) :
      ⌊a⌋ = j ∨ ⌊a⌋ = j+1 := by
    have h := Int.le_floor.mpr hl
    have k : ⌊a⌋ ≤ j+1 := by
      exact_mod_cast (Int.floor_le a).trans hu
    omega

  have nearColour {c : ℤ → ℤ → ℤ} (hc : Flat A c)
      (z : ℂ) (hz : z ∈ (shape A)ᶜ) :
      ∀ᶠ w : ℂ in 𝓝 z, c ⌊w.re⌋ ⌊w.im⌋ = c ⌊z.re⌋ ⌊z.im⌋ := by
    have vacant (x y : ℤ) (hx : (x : ℝ) ≤ z.re ∧ z.re ≤ (x : ℝ)+1)
        (hy : (y : ℝ) ≤ z.im ∧ z.im ≤ (y : ℝ)+1) : (x,y) ∉ A :=
      fun h => hz ⟨_,h,hx.1,hx.2,hy⟩
    have xr := And.intro (Int.floor_le z.re) (Int.lt_floor_add_one z.re).le
    have yi := And.intro (Int.floor_le z.im) (Int.lt_floor_add_one z.im).le
    filter_upwards [(Complex.continuous_re.tendsto z).eventually (nearFloor z.re),
      (Complex.continuous_im.tendsto z).eventually (nearFloor z.im)] with w hx hy
    apply Eq.trans (b := c ⌊z.re⌋ ⌊w.im⌋)
    · rcases onSide z.re ⌊w.re⌋ hx.1 hx.2 with h|h
      · rw [h]
      · rw [h]
        exact hc.1 _ _ (vacant _ _ hx hy) (h ▸ vacant _ _ xr hy)
    · rcases onSide z.im ⌊w.im⌋ hy.1 hy.2 with h|h
      · rw [h]
      · rw [h]
        exact hc.2 _ _ (vacant _ _ xr hy) (h ▸ vacant _ _ xr yi)

  have centreIndex {j k : ℤ}
      (hl : (j : ℝ) ≤ (k : ℝ) + 1/2) (hu : (k : ℝ)+1/2 ≤ (j : ℝ)+1) : j = k := by
    have lo : k < j+1 := by
      exact_mod_cast (show (k : ℝ) < (j : ℝ)+1 by linarith)
    have hi : j < k+1 := by
      exact_mod_cast (show (j : ℝ) < (k : ℝ)+1 by linarith)
    omega

  have vacantCentre {x y : ℤ} (he : (x,y) ∉ A) :
      ∃ z ∈ (shape A)ᶜ, ⌊z.re⌋ = x ∧ ⌊z.im⌋ = y := by
    let z : ℂ := ⟨(x : ℝ)+1/2, (y : ℝ)+1/2⟩
    refine ⟨z, ?_, centreIndex (Int.floor_le z.re) (Int.lt_floor_add_one z.re).le,
      centreIndex (Int.floor_le z.im) (Int.lt_floor_add_one z.im).le⟩
    rintro ⟨⟨j,k⟩, h, l, r, b, t⟩
    have : j = x := centreIndex l r
    have : k = y := centreIndex b t
    subst j k
    exact he h

  have sameColour {c : ℤ → ℤ → ℤ} (hc : Flat A c) (hs : IsConnected (shape A)ᶜ)
      {a b d e : ℤ} (hu : (a,b) ∉ A) (hv : (d,e) ∉ A) : c a b = c d e := by
    by_contra h
    let U := {z : ℂ | c ⌊z.re⌋ ⌊z.im⌋ = c a b}
    have cover : (shape A)ᶜ ⊆ interior U ∪ interior Uᶜ := by
      intro z hz
      by_cases hz' : c ⌊z.re⌋ ⌊z.im⌋ = c a b
      · left
        exact mem_interior_iff_mem_nhds.mpr ((nearColour hc z hz).mono fun _ hh => hh.trans hz')
      · right
        exact mem_interior_iff_mem_nhds.mpr ((nearColour hc z hz).mono
          fun _ hh h' => hz' (hh.symm.trans h'))
    have meet : ((shape A)ᶜ ∩ interior U).Nonempty := by
      obtain ⟨z,hz,hx,hy⟩ := vacantCentre hu
      have hm : z ∈ U := by simp [U,hx,hy]
      exact ⟨z,hz,(cover hz).resolve_right fun ht => interior_subset ht hm⟩
    have other : ((shape A)ᶜ ∩ interior Uᶜ).Nonempty := by
      obtain ⟨z,hz,hx,hy⟩ := vacantCentre hv
      have hm : z ∉ U := by simp [U,hx,hy,Ne.symm h]
      exact ⟨z,hz,(cover hz).resolve_left fun ht => hm (interior_subset ht)⟩
    obtain ⟨_,_,hi,hj⟩ := hs.isPreconnected _ _ isOpen_interior isOpen_interior cover meet other
    exact (interior_subset hj) (interior_subset hi)

  /-
  Order the occupied diagonal so that the left cell is (a,b) and the
  right one is (a+1,d). Move the right endpoint of the walk one step
  left on paper, by adding its ray to the potential. The two rays then
  cancel except on the common side of (a,b) and (a,d). Sample the lower
  left or upper left corner consistently, so the exceptional horizontal
  increment runs from (a,d) to (a+1,d), and any exceptional vertical
  increment also touches (a+1,d).
  -/

  have ordered {a b d : ℤ} (hc : edgeConnected A) (hs : IsConnected (shape A)ᶜ)
      (hp : (a,b) ∈ A) (ht : (a+1,d) ∈ A) (hd : d = b+1 ∨ b = d+1) :
      (a,d) ∈ A ∨ (a+1,b) ∈ A := by
    by_contra h
    obtain ⟨hu,hv⟩ := not_or.mp h
    obtain ⟨f,hf⟩ := walkExists hc hp ht
    let s : ℤ := if b < d then 0 else 1
    have hs' : (s = 0 ∧ d = b+1) ∨ (s = 1 ∧ b = d+1) := by
      dsimp [s]
      split <;> omega
    let c : ℤ → ℤ → ℤ := fun x y => f x (y+s) + ray (a+1,d) x (y+s)
    have row (x y : ℤ) (hxy : (x,y) ∉ A) :
        c (x+1) y - c x y = ray (a,d) x (y+s) - ray (a,b) x (y+s) := by
      have he : (x,y+s) ∉ A ∨ (x,y+s-1) ∉ A := by
        rcases hs' with ⟨e,_⟩ | ⟨e,_⟩ <;> simp [e,hxy]
      have hrow := hf.1 x (y+s) he
      have e : ray (a+1,d) (x+1) (y+s) = ray (a,d) x (y+s) := by simp [ray]
      dsimp only [c]
      rw [e]
      omega
    have col (x y : ℤ) (hxy : (x,y+s) ∉ A) : c x y = c x (y+1) := by
      have hn : ¬(x = a+1 ∧ y+s = d) := by
        rintro ⟨rfl,he⟩
        exact hxy (he.symm ▸ ht)
      dsimp only [c]
      rw [show y+1+s = y+s+1 by omega, hf.2 x (y+s) (Or.inl hxy)]
      simp only [ray]
      split_ifs <;> omega
    have flat : Flat A c := by
      constructor
      · intro x y hxy hx'
        have hn : ¬(x = a ∧ y = d) := by
          rintro ⟨rfl,rfl⟩
          exact hx' ht
        have e : ray (a,d) x (y+s) = ray (a,b) x (y+s) := by
          simp only [ray]
          split_ifs <;> omega
        exact (sub_eq_zero.mp ((row x y hxy).trans (sub_eq_zero.mpr e))).symm
      · intro x y hxy hy'
        apply col
        rcases hs' with ⟨e,_⟩ | ⟨e,_⟩
        · simpa [e] using hxy
        · rw [e]
          exact hy'
    have vt : c (a+1) b = c (a+1) d := by
      rcases hs' with ⟨e,hd'⟩ | ⟨e,hb'⟩
      · rw [hd']
        exact col _ _ (by simpa [e] using hv)
      · rw [hb']
        exact (col _ _ (by rw [e, ← hb']; exact hv)).symm
    have same := (sameColour flat hs hu hv).trans vt
    have jump := row a d hu
    rw [same, sub_self] at jump
    rcases hs' with ⟨e,hd'⟩ | ⟨e,hb'⟩
    · simp [ray, e, hd'] at jump
    · simp [ray, e, hb'] at jump
  rintro hc hs ⟨a,b⟩ hp ⟨c,d⟩ ht hx hy
  change |a-c| = 1 at hx
  change |b-d| = 1 at hy
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hx hy
  rcases (show c = a+1 ∨ a = c+1 by omega) with rfl|rfl
  · exact ordered hc hs hp ht (by omega)
  · exact (ordered hc hs ht hp (by omega)).symm

private lemma memFlags {A : Finset Cell} {x : (ℤ × ℤ × Fin 4)} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let flags (A : Finset Cell) := A.biUnion src
  x ∈ flags A ↔ base x ∈ A := by
  intro src base flags
  have hs (a : Cell) : x ∈ src a ↔ base x = a := by
    rcases a with ⟨a,b⟩
    rcases x with ⟨u,w,q⟩
    fin_cases q <;> simp [src,base]
  simp [flags,mem_biUnion,hs]

private lemma inv (x : (ℤ × ℤ × Fin 4)) :
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  sector (v x) x.2.2 = x := by
  intro v sector
  rcases x with ⟨x,y,q⟩
  simp [sector,v]

private lemma centerInj :
  let center (p : Cell) : Cell := (p.1-p.2,p.1+p.2+1)
  Function.Injective center := by
  intro center
  rintro ⟨u,w⟩ ⟨x,y⟩ h
  simp [center] at h ⊢
  omega

private lemma sectorInj {p t : Cell} {i j : Fin 4} :
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  ∀ (_e : sector p i = sector t j),
  p = t ∧ i = j := by
  intro sector e
  have h : i = j := congrArg (fun x : (ℤ × ℤ × Fin 4) => x.2.2) e
  subst j
  simp [sector] at e
  exact ⟨Prod.ext e.1 e.2,rfl⟩

private lemma fits {A : Finset Cell} {p : Cell} (hp : p ∈ A) (q : Fin 4) :
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
      A.biUnion fun p =>
        {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
         (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  let center (p : Cell) : Cell := (p.1-p.2,p.1+p.2+1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  sector (center p) q ∈ tgt A := by
  intro tgt center sector
  apply mem_biUnion.mpr
  refine ⟨p,hp,?_⟩
  fin_cases q <;> simp +decide [sector,center]

private lemma motion (k : Fin 4) (u c : Cell) :
  let _v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let rt : Fin 4 → ℤ × ℤ → (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
      let p := match k with
        | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
        | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
      (p.1, p.2, q + k)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  ∃ d : Cell, ∀ q, rt k d (sector u q) = sector c (q+k) := by
  intro v rt sector
  rcases u with ⟨x,y⟩
  rcases c with ⟨a,b⟩
  have qs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases qs k with (rfl|rfl|rfl|rfl)
  · refine ⟨(a-x,b-y), fun q => ?_⟩
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [sector,rt]
  · refine ⟨(a+y,b-x), fun q => ?_⟩
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [sector,rt] <;> omega
  · refine ⟨(a+x,b+y), fun q => ?_⟩
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [sector,rt] <;> omega
  · refine ⟨(a-y,b+x), fun q => ?_⟩
    rcases qs q with (rfl|rfl|rfl|rfl) <;> simp +decide [sector,rt] <;> omega

-- Equal quarter turns put the two diagonal halves under one motion.
private lemma glue (x y : (ℤ × ℤ × Fin 4)) :
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : (ℤ × ℤ × Fin 4) → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
      (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
      (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
      (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
      (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
      (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let _rt : Fin 4 → ℤ × ℤ → (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
      let p := match k with
        | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
        | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
      (p.1, p.2, q + k)
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let ray (q : Fin 4) : Cell :=
    match q with
    | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
  let center (p : Cell) : Cell := (p.1-p.2,p.1+p.2+1)
  let _sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  ∀ (_hb : base x = base y) (_hq : y.2.2 = x.2.2 + 2) (p : Cell) (k : Fin 4),
  let dx := (motion k (v x) (center p)).choose
    let dy := (motion k (v y) (center (p + ray (x.2.2+k)))).choose
    dx = dy ∧ col x = col y ∧ adj x y := by
  intro v col adj rt base ray center sector hb hq p k dx dy
  have ex := (motion k (v x) (center p)).choose_spec x.2.2
  have ey := (motion k (v y) (center (p + ray (x.2.2+k)))).choose_spec y.2.2
  rw [inv] at ex ey
  change rt k dx x = _ at ex
  change rt k dy y = _ at ey
  rcases x with ⟨a,b,i⟩
  rcases y with ⟨z,t,j⟩
  change (a,b) = (z,t) at hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
  change j = i + 2 at hq
  subst j
  generalize dx = e at ex ⊢
  generalize dy = f at ey ⊢
  rcases e with ⟨e1,e2⟩
  rcases f with ⟨f1,f2⟩
  fin_cases k <;> fin_cases i <;>
    simp +decide [rt,center,ray,col,v,adj] at ex ey ⊢ <;> omega

private lemma sameFan (x y : (ℤ × ℤ × Fin 4)) :
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
      (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
      (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
      (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
      (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
      (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  ∀ (_he : v x = v y) (_hn : x ≠ y) (_ha : ¬ adj x y),
  |(base x).1 - (base y).1| = 1 ∧ |(base x).2 - (base y).2| = 1 ∧
    ∀ z, z = ((base x).1,(base y).2) ∨ z = ((base y).1,(base x).2) →
      ∃ t, base t = z ∧ v t = v x ∧ adj x t ∧ adj t y := by
  intro v adj base he hn ha
  rcases x with ⟨a,b,i⟩
  rcases y with ⟨u,w,j⟩

  fin_cases i <;> fin_cases j <;>
    simp +decide [v,adj] at he hn ha <;> try omega
  all_goals
    refine ⟨by simp [base,abs_eq_max_neg]; omega,by simp [base,abs_eq_max_neg]; omega,?_⟩
    rintro z (rfl|rfl)
    all_goals
      first
      | refine ⟨(_,_,0),rfl,?_⟩; simp +decide [v,adj]; omega
      | refine ⟨(_,_,1),rfl,?_⟩; simp +decide [v,adj]; omega
      | refine ⟨(_,_,2),rfl,?_⟩; simp +decide [v,adj]; omega
      | refine ⟨(_,_,3),rfl,?_⟩; simp +decide [v,adj]; omega

private lemma collect (A : Finset Cell) (R : Finset Cell) (hr : R ⊆ A) (f : Cell → Cell) (k : Cell → Fin 4) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let ray (q : Fin 4) : Cell :=
    match q with
    | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let c := fun p : Cell => fun q : Fin 4 =>
    (p.1 + (if q = 1 ∨ q = 2 then 1 else 0),p.2 + (if q = 2 ∨ q = 3 then 1 else 0))
  let marked (A : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) (B : Finset Cell)
      (h : Cell → ℕ) (z : Cell) : Prop :=
    ∃ p ∈ B, ∃ t ∈ B, h p < h t ∧ ∃ x ∈ flags A, ∃ y ∈ flags A,
      base x = base y ∧ y.2.2 = x.2.2 + 2 ∧
      f (v x) = p ∧ f (v y) = t ∧ k (v x) = k (v y) ∧ t = p + ray (x.2.2 + k (v x)) ∧
      v y = z
  ∀ (_hb : ∀ X ⊆ A, X.Nonempty → Disjoint X R →
      ∃ a ∈ A, ∃ q : Fin 4,
        let z := c a q
        let w := c a (q+2)
        f z ∈ A \ X ∧ f w ∈ X ∧ k z = k w ∧ f w = f z + ray (q + k z)),
  ∃ (h : Cell → ℕ) (E : Finset Cell),
      A.card ≤ E.card+R.card ∧ E ⊆ verts A ∧ ∀ z ∈ E, marked A f k A h z := by
  intro src v base ray flags verts c marked hb
  classical
  let P := fun B : Finset Cell =>
    ∃ (h : Cell → ℕ) (E : Finset Cell),
      B.card ≤ E.card+R.card ∧ E ⊆ verts A ∧ ∀ z ∈ E, marked A f k B h z
  let D := A.powerset.filter fun B => R ⊆ B ∧ P B
  have hd : D.Nonempty :=
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr hr,Subset.rfl,fun _ => 0,∅,by simp⟩⟩
  obtain ⟨B,hB,hmax⟩ := D.exists_max_image (fun s => s.card) hd
  obtain ⟨hp,hRB,hprop⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hp
  by_cases e : B = A
  · subst B
    exact hprop
  have hx' : (A \ B).Nonempty := sdiff_nonempty.mpr (fun h => e (Subset.antisymm sub h))
  have hdis : Disjoint (A \ B) R :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 (hRB hv)
  obtain ⟨a,ha,q,hm⟩ := hb (A \ B) sdiff_subset hx' hdis
  let x : ℤ × ℤ × Fin 4 := (a.1,a.2,q)
  let y : ℤ × ℤ × Fin 4 := (a.1,a.2,q+2)
  let p := f (v x)
  let t := f (v y)
  have hx : x ∈ flags A := memFlags.mpr ha
  have hy : y ∈ flags A := memFlags.mpr ha
  change p ∈ A \ (A \ B) ∧ t ∈ A \ B ∧ k (v x) = k (v y) ∧ t = p + ray (q+k (v x)) at hm
  obtain ⟨hp',ht,hk,hray⟩ := hm
  have hpB : p ∈ B := by
    obtain ⟨hpA,hn⟩ := mem_sdiff.mp hp'
    by_contra hn'
    exact hn (mem_sdiff.mpr ⟨hpA,hn'⟩)
  obtain ⟨hta,htb⟩ := mem_sdiff.mp ht
  obtain ⟨h,E,hE,hs,hmark⟩ := hprop
  have fresh : v y ∉ E := by
    intro hyE
    obtain ⟨_,_,u,hu,_,_,_,y',_,_,_,_,e',_,_,ev⟩ := hmark _ hyE
    rw [ev] at e'
    change t = u at e'
    exact htb (e'.symm ▸ hu)
  let g := fun u => if u ∈ B then h u else B.sup h + 1
  have stay (u) (hu : u ∈ B) : g u = h u := if_pos hu
  have add : P (insert t B) := by
    refine ⟨g,insert (v y) E,?_,?_,?_⟩
    · rw [card_insert_of_notMem htb,card_insert_of_notMem fresh]
      omega
    · exact insert_subset (mem_image_of_mem v hy) hs
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz'
      · refine ⟨p,mem_insert_of_mem hpB,t,mem_insert_self _ _,?_,x,hx,y,hy,rfl,rfl,rfl,rfl,hk,hray,rfl⟩
        rw [stay p hpB,show g t = B.sup h + 1 from if_neg htb]
        exact Nat.lt_succ_of_le (le_sup hpB)
      · obtain ⟨u,hu,w,hw,huw,rest⟩ := hmark _ hz'
        refine ⟨u,mem_insert_of_mem hu,w,mem_insert_of_mem hw,?_,rest⟩
        rwa [stay u hu,stay w hw]
  have hnew : insert t B ∈ D := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hta sub),hRB.trans (subset_insert _ _),add⟩
  have := hmax _ hnew
  rw [card_insert_of_notMem htb] at this
  omega

-- Heights are three times the center level plus the distance to a fan anchor.

private lemma closePlacement (A : Finset Cell) (R : Finset Cell) (hr : R ⊆ A) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let col : (ℤ × ℤ × Fin 4) → Bool := fun x => decide (((v x).1 + (v x).2) % 2 = 0)
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
      (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
      (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
      (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
      (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
      (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
      let p := match k with
        | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
        | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
      (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
      A.biUnion fun p =>
        {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
         (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  let ok := fun A : Finset Cell =>
      let S := A.biUnion src
      ∃ (r : ℤ×ℤ×Fin 4 → Fin 4) (d : ℤ×ℤ×Fin 4 → Cell)
        (h : ℤ×ℤ×Fin 4 → ℕ) (T : Finset (ℤ×ℤ×Fin 4)),
        let f := fun x => rt (r x) (d x) x
        (∀ x ∈ S, f x ∈ tgt A) ∧ Set.InjOn f ↑S ∧ T.card ≤ A.card + 3 ∧
        ∀ x ∈ S, x ∉ T → ∃ y ∈ S, h y < h x ∧ (col y,r y,d y)=(col x,r x,d x) ∧ adj y x
  let _base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let ray (q : Fin 4) : Cell :=
    match q with
    | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
  let _center (p : Cell) : Cell := (p.1-p.2,p.1+p.2+1)
  let _sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let c := fun p : Cell => fun q : Fin 4 =>
    (p.1 + (if q = 1 ∨ q = 2 then 1 else 0),p.2 + (if q = 2 ∨ q = 3 then 1 else 0))
  let regular (A : Finset Cell) : Prop :=
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  ∀ (_hnp : regular A)
    (f : Cell → Cell)
    (k : Cell → Fin 4)
    (_hf : ∀ x ∈ flags A, f (v x) ∈ A)
    (_hi : Set.InjOn (slots f k) ↑(flags A))
    (_hc : (verts A).card + R.card ≤ 2*A.card + 3)
    (_hb : ∀ X ⊆ A, X.Nonempty → Disjoint X R →
      ∃ a ∈ A, ∃ q : Fin 4,
        let z := c a q
        let w := c a (q+2)
        f z ∈ A \ X ∧ f w ∈ X ∧ k z = k w ∧ f w = f z + ray (q + k z)),
  ok A := by
  intro src v col adj rt tgt ok base ray center sector flags verts c regular slots hnp f k hf hi hc hb
  classical
  obtain ⟨h,E,hcnt,hsub,hm⟩ := collect A R hr f k hb
  let r := fun x => k (v x)
  let d := fun x => (motion (k (v x)) (v x) (center (f (v x)))).choose
  have mp (x : (ℤ × ℤ × Fin 4)) :
      rt (r x) (d x) x = sector (center (f (v x))) (x.2.2 + k (v x)) := by
    have := (motion (k (v x)) (v x) (center (f (v x)))).choose_spec x.2.2
    rwa [inv] at this
  have pick (z : Cell) : ∃ t : (ℤ × ℤ × Fin 4), z ∈ verts A →
      t ∈ flags A ∧ v t = z ∧ (z ∈ E → ∃ s ∈ flags A, h (f (v s)) < h (f z) ∧
        (col s,r s,d s) = (col t,r t,d t) ∧ adj s t) := by
    by_cases hze : z ∈ E
    · obtain ⟨p,_,w,_,hlt,x,hx,y,hy,hs,hq,hp,hw,hk,hr,hz⟩ := hm z hze
      refine ⟨y,fun _ => ⟨hy,hz,fun _ => ⟨x,hx,?_,?_,?_⟩⟩⟩
      · rwa [← hz,hw,hp]
      · have hh := (glue x y hs hq p (k (v x)))
        dsimp only [d,r]
        have hh1 := hh.1
        have hh2 : col x = col y := hh.2.1
        rw [hp,hw,hr,← hk,hh2]
        exact congrArg (fun d : Cell => (col y,k (v x),d)) hh1
      exact (glue x y hs hq p (k (v x))).2.2
    by_cases hZ : z ∈ verts A
    · obtain ⟨x,hx,ex⟩ := mem_image.mp hZ
      exact ⟨x,fun _ => ⟨hx,ex,fun h' => (hze h').elim⟩⟩
    exact ⟨(0,0,0),fun h' => (hZ h').elim⟩
  choose a ha using pick
  let b := fun x => a (v x)
  let offset := fun x => if x = b x then 0 else if adj (b x) x then 1 else (2 : ℕ)
  let H := fun x => h (f (v x)) * 3 + offset x
  let T := (verts A \ E).image a
  refine ⟨r,d,H,T,?_,?_,?_,?_⟩
  · intro x hx
    change rt (r x) (d x) x ∈ tgt A
    rw [mp]
    exact fits (hf _ hx) _
  · intro x hx y hy ex
    change rt (r x) (d x) x = rt (r y) (d y) y at ex
    rw [mp,mp] at ex
    have e := sectorInj ex
    exact hi hx hy (Prod.ext (centerInj e.1) e.2)
  · have heq : (verts A \ E).card + E.card = (verts A).card := card_sdiff_add_card_eq_card hsub
    have hm' : T.card ≤ (verts A \ E).card := card_image_le
    omega
  · intro x hx hout
    have hxv : v x ∈ verts A := mem_image_of_mem v hx
    obtain ⟨hm',hv',ha'⟩ := ha _ hxv
    change b x ∈ flags A at hm'
    change v (b x) = v x at hv'
    have hv : ∀ t, v t = v x →
        (col t,r t,d t) = (col x,r x,d x) := by
      intro t ht
      simp only [col,r,d,ht]
    by_cases ez : x = b x
    · have hxE : v x ∈ E := by
        by_contra hn
        exact hout (mem_image.mpr ⟨v x,mem_sdiff.mpr ⟨hxv,hn⟩,ez.symm⟩)
      obtain ⟨s,hs,hlt,hmot,hax⟩ := ha' hxE
      refine ⟨s,hs,?_,hmot.trans (hv _ hv'),ez.symm ▸ hax⟩
      have ho : offset s ≤ 2 := by unfold offset; split_ifs <;> decide
      unfold H
      omega
    by_cases hb' : adj (b x) x
    · refine ⟨b x,hm',?_,hv _ hv',hb'⟩
      have eo : offset (b x) = 0 := by simp only [offset,b,hv',if_true]
      have ox : offset x = 1 := by simp [offset,ez,hb']
      unfold H
      rw [eo,ox,hv']
      omega
    · obtain ⟨h1,h2,hw⟩ := sameFan (b x) x hv' (Ne.symm ez) hb'
      obtain ⟨z,hz,hz'⟩ : ∃ z ∈ A, z = ((base (b x)).1, (base x).2) ∨
            z = ((base x).1,(base (b x)).2) := by
        rcases hnp _ (memFlags.mp hm') _ (memFlags.mp hx) h1 h2 with h|h
        · exact ⟨_,h,Or.inl rfl⟩
        · exact ⟨_,h,Or.inr rfl⟩
      obtain ⟨t,ht,vt,hat,htx⟩ := hw z hz'
      have tv : v t = v x := vt.trans hv'
      refine ⟨t,memFlags.mpr (ht.symm ▸ hz),?_,hv _ tv,htx⟩
      have ot : offset t ≤ 1 := by
        have et : b t = b x := congrArg a tv
        simp only [offset,et]
        split <;> simp
      have ox : offset x = 2 := by simp [offset,ez,hb']
      unfold H
      rw [tv,ox]
      omega

private lemma injectWithin (U V : Finset Cell) (h : U.card ≤ V.card) :
    ∃ f : Cell → Cell, Set.MapsTo f ↑U ↑V ∧ Set.InjOn f ↑U := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card V by simpa only [Fintype.card_coe] using h)
  let f := fun a : Cell => if ha : a ∈ U then (g ⟨a,ha⟩).val else a
  have hit {a : Cell} (ha : a ∈ U) : f a = (g ⟨a,ha⟩).val := dif_pos ha
  refine ⟨f,fun a ha => ?_,?_⟩
  · rw [hit ha]
    exact (g ⟨a,ha⟩).property
  · intro a ha b hb e
    rw [hit ha,hit hb] at e
    exact congrArg Subtype.val (g.injective (Subtype.ext e))

-- Extend the prescribed images of distinct donor bins. Both complements
-- have the same size, so this does not call for a choice of new sectors.
private lemma relabel (A : Finset Cell) (I : Finset (Cell × Bool))
    (u w : Cell × Bool → Cell) (hu : Set.MapsTo u ↑I ↑A) (hi : Set.InjOn u ↑I)
    (hw : Set.MapsTo w ↑I ↑A) (hj : Set.InjOn w ↑I) :
    ∃ σ : Cell → Cell, Set.MapsTo σ ↑A ↑A ∧ Set.InjOn σ ↑A ∧ ∀ i ∈ I, σ (u i) = w i := by
  classical
  have hU : I.image u ⊆ A := image_subset_iff.mpr fun _ h => hu h
  have hW : I.image w ⊆ A := image_subset_iff.mpr fun _ h => hw h
  obtain ⟨g,hg,hj'⟩ := injectWithin (A \ I.image u) (A \ I.image w) (by
    rw [card_sdiff_of_subset hU,card_sdiff_of_subset hW,
      card_image_iff.mpr hi,card_image_iff.mpr hj])
  let σ := fun x => if x ∈ I.image u then w (Function.invFunOn u ↑I x) else g x
  have hit (i) (h : i ∈ I) : σ (u i) = w i := by
    unfold σ
    rw [if_pos (mem_image_of_mem u h),hi.leftInvOn_invFunOn h]
  have miss (x : Cell) (hx : x ∈ A) (hn : x ∉ I.image u) :
      σ x = g x ∧ σ x ∈ A \ I.image w := by
    have e : σ x = g x := if_neg hn
    exact ⟨e,e.symm ▸ hg (mem_sdiff.mpr ⟨hx,hn⟩)⟩
  refine ⟨σ,?_,?_,hit⟩
  · intro x hx
    by_cases hn : x ∈ I.image u
    · obtain ⟨i,hi',rfl⟩ := mem_image.mp hn
      rw [hit i hi']
      exact hw hi'
    exact (mem_sdiff.mp (miss x hx hn).2).1
  · intro x hx y hy he
    by_cases h : x ∈ I.image u
    · obtain ⟨i,hix,rfl⟩ := mem_image.mp h
      rw [hit i hix] at he
      by_cases h' : y ∈ I.image u
      · obtain ⟨j,hjy,rfl⟩ := mem_image.mp h'
        rw [hit j hjy] at he
        exact congrArg u (hj hix hjy he)
      exact ((mem_sdiff.mp (miss y hy h').2).2 (he ▸ mem_image_of_mem w hix)).elim
    by_cases h' : y ∈ I.image u
    · obtain ⟨j,hjy,rfl⟩ := mem_image.mp h'
      rw [hit j hjy] at he
      exact ((mem_sdiff.mp (miss x hx h).2).2 (he.symm ▸ mem_image_of_mem w hjy)).elim
    rw [(miss x hx h).1,(miss y hy h').1] at he
    exact hj' (mem_sdiff.mpr ⟨hx,h⟩) (mem_sdiff.mpr ⟨hy,h'⟩) he

set_option maxHeartbeats 1500000 in
private lemma byMatching (A : Finset Cell) :
  let S := A.biUnion fun p => {(p.1,p.2,(0:Fin 4)),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)}
  let c := fun p : Cell => fun q : Fin 4 =>
    (p.1 + (if q = 1 ∨ q = 2 then 1 else 0),p.2 + (if q = 2 ∨ q = 3 then 1 else 0))
  let v := fun x : ℤ × ℤ × Fin 4 => c (x.1,x.2.1) x.2.2
  let ok := fun (f : Cell → Cell) (k : Cell → Fin 4) =>
    (∀ x ∈ S, f (v x) ∈ A) ∧ Set.InjOn (fun x : ℤ × ℤ × Fin 4 => (f (v x),x.2.2+k (v x))) ↑S
  let sw := fun x : Cell × Bool => if x.2 then (x.1.1+1,x.1.2+1) else x.1
  let ray := fun i : Fin 4 => match i with
    | 0 => ((1,0) : Cell) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
  let ends := fun (d : Cell → Fin 4) (x : Cell × Bool) =>
    if x.2 then x.1 + ray (d x.1) else x.1
  let matchable := fun (M : Finset Cell) (d : Cell → Fin 4) =>
    Set.MapsTo (ends d) ↑(M ×ˢ (univ : Finset Bool)) ↑A ∧ Set.InjOn (ends d) ↑(M ×ˢ (univ : Finset Bool))
  ∀ (L : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4),
    L ⊆ A → A.card ≤ 2 * L.card + 1 → ok f k →
    Set.InjOn (f ∘ sw) ↑(L ×ˢ (univ : Finset Bool)) →
    ∀ M d, matchable M d → (S.image v).card ≤ A.card + 3 + M.card →
  ∃ (f : Cell → Cell) (k : Cell → Fin 4) (R : Finset Cell),
    ok f k ∧ R ⊆ A ∧ (S.image v).card + R.card ≤ 2*A.card + 3 ∧
    ∀ X ⊆ A, X.Nonempty → Disjoint X R →
      ∃ a ∈ A, ∃ q : Fin 4,
        let z := c a q
        let w := c a (q+2)
        f z ∈ A \ X ∧ f w ∈ X ∧ k z = k w ∧ f w = f z + ray (q + k z) := by
  classical
  intro S c v ok sw ray ends matchable L f k hL hsize hf hsw M d hM hq
  let I := M ×ˢ (univ : Finset Bool)
  let J := L ×ˢ (univ : Finset Bool)
  have pairs : M.card * 2 ≤ A.card := by
    have := card_le_card_of_injOn (ends d) hM.1 hM.2
    simpa only [card_product,card_univ,Fintype.card_bool] using this
  obtain ⟨e,he,hie⟩ := injectWithin M L (by omega)
  let g := fun i : Cell × Bool => (e i.1,i.2)
  have hg : Set.MapsTo g ↑I ↑J := fun _ h =>
    mem_product.mpr ⟨he (mem_product.mp h).1,mem_univ _⟩
  have hig : Set.InjOn g ↑I := by
    intro x hx y hy hxy
    exact Prod.ext (hie (mem_product.mp hx).1 (mem_product.mp hy).1 (congrArg Prod.fst hxy))
      (show (g x).2 = (g y).2 from congrArg Prod.snd hxy)
  let b := sw ∘ g
  let u := f ∘ b
  have hu : Set.MapsTo u ↑I ↑A := by
    rintro ⟨p,i⟩ hi
    have hp : e p ∈ A := hL (he (mem_product.mp hi).1)
    have loc (q : Fin 4) : f (c (e p) q) ∈ A :=
      hf.1 ((e p).1,(e p).2,q) (memFlags.mpr hp)
    cases i
    · exact (show f (e p) ∈ A by simpa [c] using loc 0)
    · exact (show f ((e p).1+1,(e p).2+1) ∈ A by simpa [c] using loc 2)
  have hi : Set.InjOn u ↑I := hsw.comp hig hg
  obtain ⟨σ,hσ,hσ',hio⟩ := relabel A I u (ends d) hu hi hM.1 hM.2
  let α := fun z =>
    let i := Function.invFunOn u ↑I z
    d i.1 - k (b i)
  let F := σ ∘ f
  let K := fun z => k z + α (f z)
  have rotate (i) (h : i ∈ I) : K (b i) = d i.1 := by
    change k (b i) + α (u i) = _
    simp only [α,hi.leftInvOn_invFunOn h]
    abel
  have loc (i) (h : i ∈ I) : F (b i) = ends d i := hio i h
  have hFK : ok F K := by
    refine ⟨fun x hx => hσ (hf.1 x hx),?_⟩
    intro x hx y hy hxy
    have eq : f (v x) = f (v y) :=
      hσ' (hf.1 x hx) (hf.1 y hy) (congrArg Prod.fst hxy)
    have eq' : x.2.2 + K (v x) = y.2.2 + K (v y) := congrArg Prod.snd hxy
    simp only [K,← add_assoc,eq,add_left_inj] at eq'
    exact hf.2 hx hy (Prod.ext eq eq')
  let last := fun p : Cell => ends d (p,true)
  have mem (p : Cell) (hp : p ∈ M) (i : Bool) : (p,i) ∈ I :=
    mem_product.mpr ⟨hp,mem_univ _⟩
  have incl : M.image last ⊆ A := image_subset_iff.mpr fun p hp => hM.1 (mem p hp true)
  have inj : Set.InjOn last ↑M := by
    intro p hp t ht eq
    exact congrArg Prod.fst (hM.2 (mem p hp true) (mem t ht true) eq)
  let R := A \ M.image last
  refine ⟨F,K,R,hFK,sdiff_subset,?_,?_⟩
  · have heq := card_sdiff_add_card_eq_card incl
    rw [card_image_iff.mpr inj] at heq
    unfold R
    omega
  · rintro X hX ⟨t,ht⟩ hx
    have hlt : t ∈ M.image last := by
      by_contra hn
      exact disjoint_left.mp hx ht (mem_sdiff.mpr ⟨hX ht,hn⟩)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hlt
    have hpA : p ∈ A := hM.1 (mem p hp false)
    have hpX : p ∉ X := by
      intro ha
      apply disjoint_left.mp hx ha
      refine mem_sdiff.mpr ⟨hpA,?_⟩
      intro h
      obtain ⟨y,hy,hy'⟩ := mem_image.mp h
      have eq : (y,true) = (p,false) := hM.2 (mem y hy true) (mem p hp false) hy'
      exact Bool.noConfusion (congrArg Prod.snd eq)
    have h0 : b (p,false) = c (e p) 0 := by simp [b,sw,g,c]
    have h1 : b (p,true) = c (e p) (0+2) := by simp [b,sw,g,c]
    refine ⟨e p,hL (he hp),0,?_⟩
    dsimp only
    rw [← h0,← h1,loc _ (mem p hp false),loc _ (mem p hp true),
      rotate _ (mem p hp false),rotate _ (mem p hp true),zero_add]
    exact ⟨mem_sdiff.mpr ⟨hpA,hpX⟩,ht,rfl,rfl⟩

def H1 : Prop :=
  ∀ A : Finset Cell, A.Nonempty → edgeConnected A → IsConnected (shape A)ᶜ →
    let S := A.biUnion fun p => {(p.1,p.2,(0:Fin 4)),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)}
    let c := fun p : Cell => fun q : Fin 4 =>
      (p.1 + (if q = 1 ∨ q = 2 then 1 else 0),p.2 + (if q = 2 ∨ q = 3 then 1 else 0))
    let v := fun x : ℤ × ℤ × Fin 4 => c (x.1,x.2.1) x.2.2
    let ok := fun (f : Cell → Cell) (k : Cell → Fin 4) =>
      (∀ x ∈ S, f (v x) ∈ A) ∧ Set.InjOn (fun x : ℤ × ℤ × Fin 4 => (f (v x),x.2.2+k (v x))) ↑S
    let sw := fun x : Cell × Bool => if x.2 then (x.1.1+1,x.1.2+1) else x.1
    ∃ (L : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4),
      L ⊆ A ∧ A.card ≤ 2 * L.card + 1 ∧ ok f k ∧ Set.InjOn (f ∘ sw) ↑(L ×ˢ (univ : Finset Bool))

def H2 : Prop :=
  ∀ A : Finset Cell, 2 ≤ A.card → edgeConnected A → IsConnected (shape A)ᶜ →
    (∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A) →
    let S := A.biUnion fun p => {(p.1,p.2,(0:Fin 4)),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)}
    let c := fun p : Cell => fun q : Fin 4 =>
      (p.1 + (if q = 1 ∨ q = 2 then 1 else 0),p.2 + (if q = 2 ∨ q = 3 then 1 else 0))
    let v := fun x : ℤ × ℤ × Fin 4 => c (x.1,x.2.1) x.2.2
    let ok := fun (f : Cell → Cell) (k : Cell → Fin 4) =>
      (∀ x ∈ S, f (v x) ∈ A) ∧ Set.InjOn (fun x : ℤ × ℤ × Fin 4 => (f (v x),x.2.2+k (v x))) ↑S
    let ray := fun i : Fin 4 => match i with
      | 0 => ((1,0) : Cell) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
    let ends := fun (d : Cell → Fin 4) (x : Cell × Bool) =>
      if x.2 then x.1 + ray (d x.1) else x.1
    let matchable := fun (M : Finset Cell) (d : Cell → Fin 4) =>
      Set.MapsTo (ends d) ↑(M ×ˢ (univ : Finset Bool)) ↑A ∧ Set.InjOn (ends d) ↑(M ×ˢ (univ : Finset Bool))
    (∀ M d, matchable M d → A.card + 3 + M.card < (S.image v).card) →
    ∃ (f : Cell → Cell) (k : Cell → Fin 4) (R : Finset Cell),
      ok f k ∧ R ⊆ A ∧ (S.image v).card + R.card ≤ 2*A.card + 3 ∧
      ∀ X ⊆ A, X.Nonempty → Disjoint X R →
        ∃ a ∈ A, ∃ q : Fin 4,
          let z := c a q
          let w := c a (q+2)
          f z ∈ A \ X ∧ f w ∈ X ∧ k z = k w ∧ f w = f z + ray (q + k z)

section

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_mse_253518_c2_R1_H1_R1.H2 := by
  classical
  intro hs hw A hsize hc ht hfour _
  have hne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨L,f,k,hL,hb,hfit,hdis⟩ := hs A hne hc ht
  have pack :
    let S := A.biUnion fun p => {(p.1,p.2,(0:Fin 4)),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)}
    let c := fun p : Cell => fun q : Fin 4 =>
      (p.1 + (if q = 1 ∨ q = 2 then 1 else 0),p.2 + (if q = 2 ∨ q = 3 then 1 else 0))
    let v := fun x : ℤ × ℤ × Fin 4 => c (x.1,x.2.1) x.2.2
    let ok := fun (f : Cell → Cell) (k : Cell → Fin 4) =>
      (∀ x ∈ S, f (v x) ∈ A) ∧ Set.InjOn (fun x : ℤ × ℤ × Fin 4 => (f (v x),x.2.2+k (v x))) ↑S
    let ray := fun i : Fin 4 => match i with
      | 0 => ((1,0) : Cell) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
    let ends := fun (d : Cell → Fin 4) (x : Cell × Bool) =>
      if x.2 then x.1 + ray (d x.1) else x.1
    let matchable := fun (M : Finset Cell) (d : Cell → Fin 4) =>
      Set.MapsTo (ends d) ↑(M ×ˢ (univ : Finset Bool)) ↑A ∧ Set.InjOn (ends d) ↑(M ×ˢ (univ : Finset Bool))
    ∃ (f : Cell → Cell) (k : Cell → Fin 4) (R : Finset Cell),
      ok f k ∧ R ⊆ A ∧ (S.image v).card + R.card ≤ 2*A.card + 3 ∧
      ∀ X ⊆ A, X.Nonempty → Disjoint X R →
        ∃ a ∈ A, ∃ q : Fin 4,
          let z := c a q
          let w := c a (q+2)
          f z ∈ A \ X ∧ f w ∈ X ∧ k z = k w ∧ f w = f z + ray (q + k z) := by
    intro S c v' ok ray ends matchable
    by_cases hh : ∀ M d, matchable M d → A.card + 3 + M.card < (S.image v').card
    · exact hw A hsize hc ht hfour hh
    push Not at hh
    obtain ⟨M,d,hm,hl⟩ := hh
    exact byMatching A L f k hL hb hfit hdis M d hm hl
  obtain ⟨F,K,R,hFK,hr,hm,hx⟩ := pack
  exact closePlacement A R hr (regular A hc ht) F K hFK.1 hFK.2 hm hx

end

end OMA.R_mse_253518_c2_R1_H1_R1_H2_R1
