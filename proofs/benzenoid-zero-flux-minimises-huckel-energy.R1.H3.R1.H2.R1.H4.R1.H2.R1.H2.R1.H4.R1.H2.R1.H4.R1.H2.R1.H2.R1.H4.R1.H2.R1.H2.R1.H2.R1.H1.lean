import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Proof of benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @SimonkingCat
/-!
Eight cells with seven distinct full vertices. Classification via the
four equal-orientation triangles, a 13 by 14 biadjacency matrix, and an
integer certificate compensating the negative Fourier coefficients.
The final comparison holds simultaneously for every skew phase.

Uses the tiling of @nlhoahiep, gauge invariance by @derek1403 (#373139),
and the growth convention of @mrjohnson27 (#424231). The determinant
recursion, cosine estimate and analytic transfer adapt @damred's
six-cell proof, which builds on @yhay81 (links below). The geometric
classification, matrix data, minor values and compensation certificates
here are for the new eight-cell step.
-/
namespace CenterClass

open Finset OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H8 : Finset (ℤ × ℤ) :=
  {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)}

def rot (q : ℤ × ℤ) : ℤ × ℤ := (-q.2,q.1+q.2)

def forms (i : Fin 6) : Finset (ℤ × ℤ) := H8.image (rot^[i.val])

def triangle (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {p, (p.1+1,p.2), (p.1,p.2+1)}

def foot (A : Finset (ℤ × ℤ)) := A.biUnion triangle

def opposite (H : Finset (ℤ × ℤ)) :=
  H.filter (fun p => (p.1-1,p.2) ∈ H ∧ (p.1,p.2-1) ∈ H)

def steps : Finset (ℤ × ℤ) := {(1,0),(0,1),(-1,0),(0,-1),(1,-1),(-1,1)}

def border (A : Finset (ℤ × ℤ)) :=
  ((A.biUnion (fun p => steps.image (fun d => p+d))) \ A).filter
    (fun p => 0 < p.1 ∨ p.1 = 0 ∧ 0 ≤ p.2)

-- Offsets of the even rotations when the leftmost anchor is at (0,0).
def matchesH8 (U : Finset (ℤ × ℤ)) : Bool :=
  decide (U = forms 0 ∨ U = (forms 2).image (fun q => (3,-1) + q) ∨
    U = (forms 4).image (fun q => (0,2) + q))

set_option maxHeartbeats 1800000 in
lemma scan :
    ∀ a ∈ border {(0,0)}, ∀ b ∈ border {a,(0,0)}, ∀ c ∈ border {b,a,(0,0)},
      let U := foot {c,b,a,(0,0)}
      U.card = 8 → 3 ≤ (opposite U).card → matchesH8 U = true := by
  decide +kernel

set_option maxHeartbeats 500000 in
lemma halfturn :
    ∀ i : Fin 6, ∃ j : Fin 6, (forms i).image Neg.neg = forms j := by
  decide +kernel

lemma onFoot (A : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∈ A) :
    p ∈ foot A ∧ (p.1+1,p.2) ∈ foot A ∧ (p.1,p.2+1) ∈ foot A :=
  ⟨mem_biUnion.mpr ⟨p,hp,by simp [triangle]⟩,
   mem_biUnion.mpr ⟨p,hp,by simp [triangle]⟩,
   mem_biUnion.mpr ⟨p,hp,by simp [triangle]⟩⟩

-- Every nonempty set of anchors requires two extra cells.
-- Two different anchors require at least three.
lemma smallFoot (A : Finset (ℤ × ℤ)) (ha : A.Nonempty) :
    A.card + 2 ≤ (foot A).card ∧ (2 ≤ A.card → A.card + 3 ≤ (foot A).card) := by
  have sub : A ⊆ foot A := fun p hp => (onFoot A p hp).1
  have rx := (escape A (foot A) Prod.fst Prod.snd ha
    (fun p hp => ⟨_,(onFoot A p hp).2.2,rfl,lt_add_one _⟩)
    (fun p hp => ⟨_,(onFoot A p hp).2.1,lt_add_one _⟩)).trans card_image_le
  have ry := (escape A (foot A) Prod.snd Prod.fst ha
    (fun p hp => ⟨_,(onFoot A p hp).2.1,rfl,lt_add_one _⟩)
    (fun p hp => ⟨_,(onFoot A p hp).2.2,lt_add_one _⟩)).trans card_image_le
  have c := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr (ha.image Prod.fst)
  refine ⟨by omega, ?_⟩
  intro h
  by_contra bad
  have px : (A.image Prod.fst).card ≤ 1 := by omega
  have py : (A.image Prod.snd).card ≤ 1 := by omega
  have one : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact Prod.ext
      (card_le_one.mp px _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy))
      (card_le_one.mp py _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy))
  omega

lemma step_of_overlap (x y z : ℤ × ℤ) (ne : y ≠ x)
    (hx : z ∈ triangle x) (hy : z ∈ triangle y) :
    y - x ∈ steps := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  change (c-a,d-b) ∈ steps
  simp [triangle,steps] at hx hy ne ⊢
  omega

-- No cut can separate the four triangles. A separation would require
-- at least 3+6 or 5+5 cells.
lemma extend (S : Finset (ℤ × ℤ)) (hs : S.card = 4) (n : (foot S).card = 8)
    (low : ∀ p ∈ S, 0 < p.1 ∨ p.1 = 0 ∧ 0 ≤ p.2)
    (A : Finset (ℤ × ℤ)) (ha : A.Nonempty) (sub : A ⊆ S) (lt : A.card < 4) :
    ∃ y ∈ border A, y ∈ S ∧ y ∉ A := by
  have c := card_sdiff_add_card_eq_card sub
  have hb : (S \ A).Nonempty := card_pos.mp (by omega)
  have meet : ¬Disjoint (foot A) (foot (S \ A)) := by
    intro hd
    obtain ⟨a,b⟩ := smallFoot A ha
    obtain ⟨d,e⟩ := smallFoot _ hb
    have u := card_union_of_disjoint hd
    unfold foot at u
    rw [← union_biUnion,union_sdiff_of_subset sub] at u
    unfold foot at a b d e n
    omega
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp meet
  obtain ⟨x,hx,hxz⟩ := mem_biUnion.mp hz
  obtain ⟨y,hy,hyz⟩ := mem_biUnion.mp hz'
  obtain ⟨hyS,hya⟩ := mem_sdiff.mp hy
  have d := step_of_overlap x y z (fun h => hya (h.symm ▸ hx)) hxz hyz
  refine ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_,hya⟩,low y hyS⟩,hyS,hya⟩
  exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y-x,d,add_sub_cancel _ _⟩⟩

lemma from_scan (S : Finset (ℤ × ℤ)) (hs : S.card = 4) (n : (foot S).card = 8)
    (o : (0,0) ∈ S) (low : ∀ p ∈ S, 0 < p.1 ∨ p.1 = 0 ∧ 0 ≤ p.2)
    (d : 3 ≤ (opposite (foot S)).card) :
    ∃ p : ℤ × ℤ, ∃ i : Fin 6, foot S = (forms i).image (fun q => p + q) := by
  have next := extend S hs n low
  have sub₀ : {(0,0)} ⊆ S := singleton_subset_iff.mpr o
  obtain ⟨a,ha,as',a0⟩ := next _ (singleton_nonempty _) sub₀ (by simp)
  have sub₁ := insert_subset as' sub₀
  have n₁ : #({a,(0,0)} : Finset (ℤ × ℤ)) = 2 := by
    rw [card_insert_of_notMem a0,card_singleton]
  obtain ⟨b,hb,bs,b0⟩ := next _ (insert_nonempty _ _) sub₁ (by omega)
  have sub₂ := insert_subset bs sub₁
  have n₂ : #({b,a,(0,0)} : Finset (ℤ × ℤ)) = 3 := by
    rw [card_insert_of_notMem b0,n₁]
  obtain ⟨c,hc,cs,c0⟩ := next _ (insert_nonempty _ _) sub₂ (by omega)
  have eq := eq_of_subset_of_card_le (insert_subset cs sub₂)
    (by rw [card_insert_of_notMem c0,n₂,hs])
  have hit : matchesH8 (foot S) = true := by
    rw [← eq] at n d ⊢
    exact scan a ha b hb c hc n d
  unfold matchesH8 at hit
  rcases of_decide_eq_true hit with h | h | h
  · exact ⟨0,0,by simpa using h⟩
  · exact ⟨(3,-1),2,h⟩
  · exact ⟨(0,2),4,h⟩

lemma leftmost (S : Finset (ℤ × ℤ)) (hs : S.Nonempty) :
    ∃ p ∈ S, ∀ q ∈ S, 0 < (q-p).1 ∨ (q-p).1 = 0 ∧ 0 ≤ (q-p).2 := by
  obtain ⟨a,ha,hx⟩ := S.exists_min_image Prod.fst hs
  obtain ⟨p,hp,hy⟩ := (S.filter (fun p => p.1 = a.1)).exists_min_image Prod.snd
    ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨ps,pa⟩ := mem_filter.mp hp
  refine ⟨p,ps,fun q hq => ?_⟩
  have x := hx q hq
  change 0 < q.1 - p.1 ∨ q.1 - p.1 = 0 ∧ 0 ≤ q.2 - p.2
  by_cases h : q.1 = a.1
  · have y := hy q (mem_filter.mpr ⟨hq,h⟩)
    omega
  · omega

lemma majority (H S D : Finset (ℤ × ℤ)) (n : H.card = 8)
    (cnt : S.card + D.card = 7) (hs : 4 ≤ S.card)
    (u : ∀ p ∈ S, p ∈ H ∧ (p.1+1,p.2) ∈ H ∧ (p.1,p.2+1) ∈ H)
    (d : ∀ p ∈ D, p ∈ H.image Neg.neg ∧ (p.1+1,p.2) ∈ H.image Neg.neg ∧
      (p.1,p.2+1) ∈ H.image Neg.neg) :
    ∃ p : ℤ × ℤ, ∃ i : Fin 6, H = (forms i).image (fun q => p + q) := by
  have four := growth S H hs u
  obtain ⟨p,ps,pl⟩ := leftmost S (card_pos.mp (by omega))
  let R := S.image (fun q => q - p)
  let L := H.image (fun q => q - p)
  have rc : R.card = 4 := by
    unfold R
    rw [card_image_of_injective _ sub_left_injective]
    omega
  have lc : L.card = 8 := by
    unfold L
    rw [card_image_of_injective _ sub_left_injective, n]
  have castUp : ∀ q ∈ H, q - p ∈ L := fun _ hq => mem_image_of_mem _ hq
  have sub : foot R ⊆ L := by
    intro z hz
    obtain ⟨w,hw,hwz⟩ := mem_biUnion.mp hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    obtain ⟨a,b,c⟩ := u q hq
    simp only [triangle,mem_insert,mem_singleton] at hwz
    rcases hwz with rfl | rfl | rfl
    · exact castUp q a
    · convert castUp _ b using 1
      ext <;> dsimp
      omega
    · convert castUp _ c using 1
      ext <;> dsimp
      omega
  have rb := growth R (foot R) (by omega) (onFoot R)
  have eq : foot R = L := eq_of_subset_of_card_le sub (by omega)
  have castDn : ∀ q ∈ H.image Neg.neg, -q - p ∈ L := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    simpa only [neg_neg] using castUp w hw
  have back : D.image (fun q => -q - p) ⊆ opposite L := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b,c⟩ := d q hq
    refine mem_filter.mpr ⟨castDn q a,?_,?_⟩
    · convert castDn _ b using 1
      ext <;> dsimp
      omega
    · convert castDn _ c using 1
      ext <;> dsimp
      omega
  have bd := card_le_card back
  have di : Function.Injective (fun q : ℤ × ℤ => -q - p) :=
    fun _ _ h => neg_injective (sub_left_injective h)
  rw [card_image_of_injective _ di] at bd
  have low : ∀ q ∈ R, 0 < q.1 ∨ q.1 = 0 ∧ 0 ≤ q.2 := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    exact pl w hw
  have origin : (0,0) ∈ R := mem_image.mpr ⟨p,ps,sub_self p⟩
  obtain ⟨t,i,hi⟩ := from_scan R rc (eq ▸ lc) origin low (by rw [eq]; omega)
  rw [eq] at hi
  refine ⟨p+t,i,?_⟩
  have h := congrArg (fun U : Finset (ℤ × ℤ) => U.image (fun x => p+x)) hi
  simpa only [L,image_image,Function.comp_def,add_sub_cancel,image_id',← add_assoc] using h

lemma classify (H : Finset (ℤ × ℤ)) (n : H.card = 8)
    (f : Fin 7 → ℤ × ℤ × Bool) (inj : Function.Injective f)
    (hf : ∀ i, cellsOf (f i) ⊆ H) :
    ∃ p : ℤ × ℤ, ∃ i : Fin 6, H = (forms i).image (fun q => p + q) := by
  have h : ∀ v ∈ univ.image f, cellsOf v ⊆ H := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hf i
  obtain ⟨S,D,c,u,d⟩ := oriented_sets H _ h
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at c
  by_cases hu : 4 ≤ S.card
  · exact majority H S D n c hu u d
  · have neg : (H.image Neg.neg).card = 8 := by
      rw [card_image_of_injective _ neg_injective,n]
    have inv : (H.image Neg.neg).image Neg.neg = H := by
      simp only [image_image,Function.comp_def,neg_neg,image_id']
    obtain ⟨p,i,e⟩ := majority (H.image Neg.neg) D S neg (by omega)
      (by omega) d (by rw [inv]; exact u)
    obtain ⟨j,hj⟩ := halfturn i
    refine ⟨-p,j,?_⟩
    rw [← inv,e,← hj]
    simp only [image_image,Function.comp_def,neg_add]

end CenterClass

namespace HuckelEight
abbrev Exp8 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
def zeroVec : Exp8 := (0,0,0,0,0,0,0,0)
noncomputable def dotVec (v : Exp8) (φ : Fin 8 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 +
  (v.2.2.2.2.1 : ℝ) * φ 4 + (v.2.2.2.2.2.1 : ℝ) * φ 5 + (v.2.2.2.2.2.2.1 : ℝ) * φ 6 +
  (v.2.2.2.2.2.2.2 : ℝ) * φ 7
end HuckelEight

namespace HuckelEight
/-!
The phase matrix and spanning-tree gauge follow @damred and @yhay81.
Data are for the eight-cell shape, with rows indexed by false vertices,
columns by true vertices, and one independent positive phase per non-tree edge.
-/
noncomputable def phaseEntry (φ : Fin 8 → ℝ) (v : Exp8) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp8) (φ : Fin 8 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

def Adj (i : Fin 13) (j : Fin 14) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 3 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 4 => true
  | 2, 1 => true
  | 2, 2 => true
  | 2, 5 => true
  | 3, 2 => true
  | 3, 6 => true
  | 4, 3 => true
  | 4, 4 => true
  | 4, 7 => true
  | 5, 4 => true
  | 5, 5 => true
  | 5, 8 => true
  | 6, 5 => true
  | 6, 6 => true
  | 6, 9 => true
  | 7, 6 => true
  | 7, 10 => true
  | 8, 7 => true
  | 8, 8 => true
  | 8, 11 => true
  | 9, 8 => true
  | 9, 9 => true
  | 9, 12 => true
  | 10, 9 => true
  | 10, 10 => true
  | 10, 13 => true
  | 11, 11 => true
  | 11, 12 => true
  | 12, 12 => true
  | 12, 13 => true
  | _, _ => false

def Vec (i : Fin 13) (j : Fin 14) : Exp8 :=
  match i.val, j.val with
  | 4, 4 => (1, 0, 0, 0, 0, 0, 0, 0)
  | 5, 5 => (0, 1, 0, 0, 0, 0, 0, 0)
  | 6, 6 => (0, 0, 1, 0, 0, 0, 0, 0)
  | 8, 8 => (0, 0, 0, 1, 0, 0, 0, 0)
  | 9, 9 => (0, 0, 0, 0, 1, 0, 0, 0)
  | 10, 10 => (0, 0, 0, 0, 0, 1, 0, 0)
  | 11, 12 => (0, 0, 0, 0, 0, 0, 1, 0)
  | 12, 13 => (0, 0, 0, 0, 0, 0, 0, 1)
  | _, _ => zeroVec

end HuckelEight

set_option synthInstance.maxSize 4096 in
local instance decEqTupleH8 : DecidableEq HuckelEight.Exp8 := inferInstance
/-!
The sparse Laurent and cosine-gap machinery is adapted from @damred's
six-cell solution (see the original credits to @yhay81 and @nlhoahiep)
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.lean.
This instance uses eight independent variables throughout.
-/
section

/- Exact computational Laurent kernel, separated from its real/complex
analytical evaluation proof solely to verify actual integer certificates
under narrow genuine imports. -/
namespace HuckelEight

abbrev LPoly := List (ℤ × Exp8)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp8)
  deriving DecidableEq

def addVec (a b : Exp8) : Exp8 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2.1 + b.2.2.2.2.2.1, a.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2 + b.2.2.2.2.2.2.2)

def negVec (a : Exp8) : Exp8 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2.1, -a.2.2.2.2.2.1, -a.2.2.2.2.2.2.1, -a.2.2.2.2.2.2.2)

def ltVec (a b : Exp8) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else if a.2.2.2.2.1 != b.2.2.2.2.1 then a.2.2.2.2.1 < b.2.2.2.2.1
  else if a.2.2.2.2.2.1 != b.2.2.2.2.2.1 then a.2.2.2.2.2.1 < b.2.2.2.2.2.1
  else if a.2.2.2.2.2.2.1 != b.2.2.2.2.2.2.1 then a.2.2.2.2.2.2.1 < b.2.2.2.2.2.2.1
  else a.2.2.2.2.2.2.2 < b.2.2.2.2.2.2.2

def insertLP (c : ℤ) (v : Exp8) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

/-- Linear merge of two sorted sparse exact rows. Fuel also makes the
operation structurally recursive on raw integer data. Even for unsorted
inputs the fallback is an exact sum, so semantic correctness is general. -/
def mergeLPFuel : ℕ → LPoly → LPoly → LPoly
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(c,v)::p,(d,w)::q =>
    if v == w then
      let t := mergeLPFuel n p q
      if c+d == 0 then t else (c+d,v)::t
    else if ltVec v w then (c,v)::mergeLPFuel n p ((d,w)::q)
    else (d,w)::mergeLPFuel n ((c,v)::p) q

def addLP (p q : LPoly) : LPoly := mergeLPFuel (p.length+q.length) p q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

/-- Linear degree merge, with linear sparse-row merge on equal degrees. -/
def mergeUPFuel : ℕ → UPoly → UPoly → UPoly
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(k,p)::ps,(l,q)::qs =>
    if k == l then
      let s := addLP p q
      let t := mergeUPFuel n ps qs
      if s.isEmpty then t else (k,s)::t
    else if k<l then (k,p)::mergeUPFuel n ps ((l,q)::qs)
    else (l,q)::mergeUPFuel n ((k,p)::ps) qs

def addUP (p q : UPoly) : UPoly := mergeUPFuel (p.length+q.length) p q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp8) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0,0,0,0,0,0,0,0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0,0,0,0,0,0,0,0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows


end HuckelEight
end

section

/-! Sparse determinant engine adapted to eight phase coordinates from @yhay81 via @damred,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace HuckelEight
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

noncomputable def evalLP (φ : Fin 8 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 8 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 8 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 8 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp8) (φ : Fin 8 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp8) (φ : Fin 8 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 8 → ℝ) : dotVec (0,0,0,0,0,0,0,0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 8 → ℝ) (c : ℤ) (v : Exp8) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_append_fast (φ : Fin 8 → ℝ) (p q : LPoly) :
    evalLP φ (p++q) = evalLP φ p+evalLP φ q := by
  induction p with
  | nil => simp [evalLP]
  | cons a p ih => rcases a with ⟨c,v⟩; simp [evalLP,ih]; ring

lemma evalLP_mergeLPFuel (φ : Fin 8 → ℝ) (n : ℕ) (p q : LPoly) :
    evalLP φ (mergeLPFuel n p q)=evalLP φ p+evalLP φ q := by
  induction n generalizing p q with
  | zero => exact evalLP_append_fast φ p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeLPFuel,evalLP]
    | cons a p =>
      cases q with
      | nil => simp [mergeLPFuel,evalLP]
      | cons b q =>
        rcases a with ⟨c,v⟩;rcases b with ⟨d,w⟩
        by_cases hv : v=w
        · subst w
          by_cases h : c+d=0
          · simp [mergeLPFuel,h,evalLP,ih]
            have hz : (c:ℂ)+(d:ℂ)=0 := by exact_mod_cast h
            linear_combination -hz*Complex.exp (Complex.I*(dotVec v φ:ℝ))
          · simp [mergeLPFuel,h,evalLP,ih];push_cast;ring
        · by_cases hlt : ltVec v w=true
          · simp [mergeLPFuel,hv,hlt,ih,evalLP];ring
          · simp [mergeLPFuel,hv,hlt,ih,evalLP];ring

lemma evalLP_addLP (φ : Fin 8 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q :=
  evalLP_mergeLPFuel φ _ p q

lemma evalUP_insertUP (φ : Fin 8 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_append_fast (φ : Fin 8 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (p++q)=evalUP φ u p+evalUP φ u q := by
  induction p with
  | nil => simp [evalUP]
  | cons a p ih => rcases a with ⟨k,lp⟩; simp [evalUP,ih];ring

lemma evalUP_mergeUPFuel (φ : Fin 8 → ℝ) (u : ℂ) (n : ℕ) (p q : UPoly) :
    evalUP φ u (mergeUPFuel n p q)=evalUP φ u p+evalUP φ u q := by
  induction n generalizing p q with
  | zero => exact evalUP_append_fast φ u p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeUPFuel,evalUP]
    | cons a p =>
      cases q with
      | nil => simp [mergeUPFuel,evalUP]
      | cons b q =>
        rcases a with ⟨k,lp⟩;rcases b with ⟨l,lq⟩
        by_cases hk : k=l
        · subst l
          cases hs : addLP lp lq with
          | nil =>
            have h0 : evalLP φ lp+evalLP φ lq=0 := by rw [←evalLP_addLP,hs];rfl
            simp [mergeUPFuel,hs,evalUP,ih]
            linear_combination -u^k*h0
          | cons a t =>
            have h0 : evalLP φ (a::t)=evalLP φ lp+evalLP φ lq := by rw [←hs,evalLP_addLP]
            simp [mergeUPFuel,hs,evalUP,ih,h0];ring
        · by_cases hlt : k<l
          · simp [mergeUPFuel,hk,hlt,evalUP,ih];ring
          · simp [mergeUPFuel,hk,hlt,evalUP,ih];ring

lemma evalUP_addUP (φ : Fin 8 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q :=
  evalUP_mergeUPFuel φ u _ p q

lemma evalLP_neg (φ : Fin 8 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 8 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 8 → ℝ) (sc : ℤ) (e : Exp8) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 8 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp8) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

lemma evalUP_mulEntry (φ : Fin 8 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 8 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 8 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 8 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 8 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 8 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 8 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 8 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 8 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end HuckelEight
end

section

namespace HuckelEight


def gapCanon (v : Exp8) : Exp8 :=
  if ltVec v zeroVec then negVec v else v

def normGapSlow : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapSlow tl else insertLP c (gapCanon v) (normGapSlow tl)

/-- Balanced normalization of the actual cosine gap rows, with a
semantically exact structural fallback. Each leaf canonicalizes its true
phase, and linear merge combines distinct coefficient supports. -/
def normGapFuel : ℕ → LPoly → LPoly
  | 0,p => normGapSlow p
  | _+1,[] => []
  | _+1,[(c,v)] => if v=zeroVec ∨ c=0 then [] else [(c,gapCanon v)]
  | n+1,a::b::tl =>
    let p := a::b::tl
    let k := p.length/2
    addLP (normGapFuel n (p.take k)) (normGapFuel n (p.drop k))

def normGapLP (p : LPoly) : LPoly := normGapFuel p.length p

abbrev CompList := List (ℕ × Exp8 × Exp8)
abbrev Residual := List (ℕ × Exp8)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)


/-- A concrete decidable equality on the actual finite integer Laurent rows.
This explicit structural decision avoids polymorphic instance-search failure. -/
def lpDecEq : (a b : LPoly) → Decidable (a=b)
  | [], [] => isTrue rfl
  | a::as, [] => isFalse (by simp)
  | [], b::bs => isFalse (by simp)
  | a::as, b::bs =>
    if hab : a=b then
      match lpDecEq as bs with
      | isTrue h => isTrue (by rw [hab,h])
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
    else isFalse (fun e => hab (List.cons.inj e).1)
/-- Concrete structural decision for the outer polynomial table. -/
def upDecEq : (a b : UPoly) → Decidable (a=b)
  | [], [] => isTrue rfl
  | a::as, [] => isFalse (by simp)
  | [], b::bs => isFalse (by simp)
  | a::as, b::bs =>
    letI : DecidableEq LPoly := lpDecEq
    if hab : a=b then
      match upDecEq as bs with
      | isTrue h => isTrue (by rw [hab,h])
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
    else isFalse (fun e => hab (List.cons.inj e).1)

end HuckelEight
end

section

namespace HuckelEight

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



noncomputable def gap (φ : Fin 8 → ℝ) (v : Exp8) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 8 → ℝ) (v : Exp8) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 8 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 8 → ℝ) (v : Exp8) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 8 → ℝ) (a b : Exp8) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 8 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 8 → ℝ) (c : ℤ) (v : Exp8) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

lemma gapCanon_eq (φ : Fin 8 → ℝ) (v : Exp8) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

lemma evalGap_normSlow (φ : Fin 8 → ℝ) (p : LPoly) :
    evalGap φ (normGapSlow p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapSlow,hv,evalGap,gap_zero,ih]
    · simp [normGapSlow,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_append_fast (φ : Fin 8 → ℝ) (p q : LPoly) :
    evalGap φ (p++q)=evalGap φ p+evalGap φ q := by
  induction p with
  | nil => simp [evalGap]
  | cons a p ih => rcases a with ⟨c,v⟩;simp [evalGap,ih];ring

lemma evalGap_mergeLPFuel (φ : Fin 8 → ℝ) (n : ℕ) (p q : LPoly) :
    evalGap φ (mergeLPFuel n p q)=evalGap φ p+evalGap φ q := by
  induction n generalizing p q with
  | zero => exact evalGap_append_fast φ p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeLPFuel,evalGap]
    | cons a p =>
      cases q with
      | nil => simp [mergeLPFuel,evalGap]
      | cons b q =>
        rcases a with ⟨c,v⟩;rcases b with ⟨d,w⟩
        by_cases hv : v=w
        · subst w
          by_cases h : c+d=0
          · simp [mergeLPFuel,h,evalGap,ih]
            have hz : (c:ℝ)+(d:ℝ)=0 := by exact_mod_cast h
            linear_combination -hz*gap φ v
          · simp [mergeLPFuel,h,evalGap,ih];push_cast;ring
        · by_cases hlt : ltVec v w=true
          · simp [mergeLPFuel,hv,hlt,ih,evalGap];ring
          · simp [mergeLPFuel,hv,hlt,ih,evalGap];ring

lemma evalGap_addLP_fast (φ : Fin 8 → ℝ) (p q : LPoly) :
    evalGap φ (addLP p q)=evalGap φ p+evalGap φ q :=
  evalGap_mergeLPFuel φ _ p q

lemma evalGap_normFuel (φ : Fin 8 → ℝ) (n : ℕ) (p : LPoly) :
    evalGap φ (normGapFuel n p)=evalGap φ p := by
  induction n generalizing p with
  | zero => exact evalGap_normSlow φ p
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      cases p with
      | nil =>
        rcases a with ⟨c,v⟩
        by_cases hv : v=zeroVec
        · simp [normGapFuel,hv,evalGap,gap_zero]
        · by_cases hc : c=0 <;> simp [normGapFuel,hv,hc,evalGap,gapCanon_eq]
      | cons b tl =>
        change evalGap φ (addLP (normGapFuel n ((a::b::tl).take ((a::b::tl).length/2)))
          (normGapFuel n ((a::b::tl).drop ((a::b::tl).length/2))))=evalGap φ (a::b::tl)
        rw [evalGap_addLP_fast,ih,ih,←evalGap_append_fast,List.take_append_drop]

lemma evalGap_norm (φ : Fin 8 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := evalGap_normFuel φ _ p

lemma evalGap_eq (φ : Fin 8 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

lemma evalGap_residual (φ : Fin 8 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 8 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 8 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

lemma evalUPR_le_cert (φ : Fin 8 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end HuckelEight

end

namespace HuckelEight
def w0 : Exp8 := (-1,-1,-1,-1,-1,0,1,1)
def w1 : Exp8 := (-1,-1,-1,-1,-1,1,1,1)
def w2 : Exp8 := (-1,-1,-1,-1,0,0,1,0)
def w3 : Exp8 := (-1,-1,-1,-1,0,1,1,0)
def w4 : Exp8 := (-1,-1,-1,-1,0,1,1,1)
def w5 : Exp8 := (-1,-1,-1,-1,1,1,1,0)
def w6 : Exp8 := (-1,-1,-1,0,-1,0,0,1)
def w7 : Exp8 := (-1,-1,-1,0,-1,1,0,1)
def w8 : Exp8 := (-1,-1,-1,0,0,0,0,0)
def w9 : Exp8 := (-1,-1,-1,0,0,1,0,0)
def w10 : Exp8 := (-1,-1,-1,0,0,1,0,1)
def w11 : Exp8 := (-1,-1,-1,0,0,1,1,1)
def w12 : Exp8 := (-1,-1,-1,0,1,0,0,-1)
def w13 : Exp8 := (-1,-1,-1,0,1,1,0,0)
def w14 : Exp8 := (-1,-1,-1,0,1,1,1,0)
def w15 : Exp8 := (-1,-1,-1,1,0,0,-1,0)
def w16 : Exp8 := (-1,-1,-1,1,0,1,-1,0)
def w17 : Exp8 := (-1,-1,-1,1,0,1,0,1)
def w18 : Exp8 := (-1,-1,-1,1,1,0,-1,-1)
def w19 : Exp8 := (-1,-1,-1,1,1,1,0,0)
def w20 : Exp8 := (-1,-1,0,-1,-1,0,1,1)
def w21 : Exp8 := (-1,-1,0,-1,0,-1,1,0)
def w22 : Exp8 := (-1,-1,0,-1,0,0,1,0)
def w23 : Exp8 := (-1,-1,0,-1,0,0,1,1)
def w24 : Exp8 := (-1,-1,0,-1,0,1,1,1)
def w25 : Exp8 := (-1,-1,0,-1,1,0,1,0)
def w26 : Exp8 := (-1,-1,0,-1,1,1,1,0)
def w27 : Exp8 := (-1,-1,0,0,-1,0,0,1)
def w28 : Exp8 := (-1,-1,0,0,0,-1,0,0)
def w29 : Exp8 := (-1,-1,0,0,0,0,0,0)
def w30 : Exp8 := (-1,-1,0,0,0,0,0,1)
def w31 : Exp8 := (-1,-1,0,0,0,0,1,1)
def w32 : Exp8 := (-1,-1,0,0,0,1,0,1)
def w33 : Exp8 := (-1,-1,0,0,0,1,1,1)
def w34 : Exp8 := (-1,-1,0,0,1,-1,0,-1)
def w35 : Exp8 := (-1,-1,0,0,1,0,0,-1)
def w36 : Exp8 := (-1,-1,0,0,1,0,0,0)
def w37 : Exp8 := (-1,-1,0,0,1,0,1,0)
def w38 : Exp8 := (-1,-1,0,0,1,1,0,0)
def w39 : Exp8 := (-1,-1,0,0,1,1,1,0)
def w40 : Exp8 := (-1,-1,0,0,1,1,1,1)
def w41 : Exp8 := (-1,-1,0,1,0,-1,-1,0)
def w42 : Exp8 := (-1,-1,0,1,0,0,-1,0)
def w43 : Exp8 := (-1,-1,0,1,0,0,0,1)
def w44 : Exp8 := (-1,-1,0,1,0,1,0,1)
def w45 : Exp8 := (-1,-1,0,1,1,-1,-1,-1)
def w46 : Exp8 := (-1,-1,0,1,1,0,-1,-1)
def w47 : Exp8 := (-1,-1,0,1,1,0,0,0)
def w48 : Exp8 := (-1,-1,0,1,1,1,0,0)
def w49 : Exp8 := (-1,-1,1,-1,0,-1,1,0)
def w50 : Exp8 := (-1,-1,1,-1,0,0,1,1)
def w51 : Exp8 := (-1,-1,1,-1,1,0,1,0)
def w52 : Exp8 := (-1,-1,1,0,0,-1,0,0)
def w53 : Exp8 := (-1,-1,1,0,0,0,0,1)
def w54 : Exp8 := (-1,-1,1,0,0,0,1,1)
def w55 : Exp8 := (-1,-1,1,0,1,-1,0,-1)
def w56 : Exp8 := (-1,-1,1,0,1,0,0,0)
def w57 : Exp8 := (-1,-1,1,0,1,0,1,0)
def w58 : Exp8 := (-1,-1,1,1,0,-1,-1,0)
def w59 : Exp8 := (-1,-1,1,1,0,0,0,1)
def w60 : Exp8 := (-1,-1,1,1,1,-1,-1,-1)
def w61 : Exp8 := (-1,-1,1,1,1,0,0,0)
def w62 : Exp8 := (-1,0,-1,-1,-1,0,1,1)
def w63 : Exp8 := (-1,0,-1,-1,-1,1,1,1)
def w64 : Exp8 := (-1,0,-1,-1,0,0,1,0)
def w65 : Exp8 := (-1,0,-1,-1,0,1,1,0)
def w66 : Exp8 := (-1,0,-1,0,-1,0,0,0)
def w67 : Exp8 := (-1,0,-1,0,-1,0,0,1)
def w68 : Exp8 := (-1,0,-1,0,-1,0,1,1)
def w69 : Exp8 := (-1,0,-1,0,-1,1,0,1)
def w70 : Exp8 := (-1,0,-1,0,-1,1,1,1)
def w71 : Exp8 := (-1,0,-1,0,0,0,0,-1)
def w72 : Exp8 := (-1,0,-1,0,0,0,0,0)
def w73 : Exp8 := (-1,0,-1,0,0,0,1,0)
def w74 : Exp8 := (-1,0,-1,0,0,1,0,0)
def w75 : Exp8 := (-1,0,-1,0,0,1,1,0)
def w76 : Exp8 := (-1,0,-1,0,0,1,1,1)
def w77 : Exp8 := (-1,0,-1,0,1,0,0,-1)
def w78 : Exp8 := (-1,0,-1,0,1,1,1,0)
def w79 : Exp8 := (-1,0,-1,1,-1,0,-1,0)
def w80 : Exp8 := (-1,0,-1,1,-1,0,0,1)
def w81 : Exp8 := (-1,0,-1,1,-1,1,0,1)
def w82 : Exp8 := (-1,0,-1,1,0,0,-1,-1)
def w83 : Exp8 := (-1,0,-1,1,0,0,-1,0)
def w84 : Exp8 := (-1,0,-1,1,0,0,0,0)
def w85 : Exp8 := (-1,0,-1,1,0,1,-1,0)
def w86 : Exp8 := (-1,0,-1,1,0,1,0,0)
def w87 : Exp8 := (-1,0,-1,1,0,1,0,1)
def w88 : Exp8 := (-1,0,-1,1,1,0,-1,-1)
def w89 : Exp8 := (-1,0,-1,1,1,0,0,-1)
def w90 : Exp8 := (-1,0,-1,1,1,1,0,0)
def w91 : Exp8 := (-1,0,0,-1,-1,0,1,1)
def w92 : Exp8 := (-1,0,0,-1,-1,1,1,1)
def w93 : Exp8 := (-1,0,0,-1,0,-1,1,0)
def w94 : Exp8 := (-1,0,0,-1,0,0,1,0)
def w95 : Exp8 := (-1,0,0,-1,0,1,1,0)
def w96 : Exp8 := (-1,0,0,0,-1,-1,0,0)
def w97 : Exp8 := (-1,0,0,0,-1,0,0,0)
def w98 : Exp8 := (-1,0,0,0,-1,0,0,1)
def w99 : Exp8 := (-1,0,0,0,-1,0,1,1)
def w100 : Exp8 := (-1,0,0,0,-1,1,0,1)
def w101 : Exp8 := (-1,0,0,0,-1,1,1,1)
def w102 : Exp8 := (-1,0,0,0,0,-1,0,-1)
def w103 : Exp8 := (-1,0,0,0,0,-1,0,0)
def w104 : Exp8 := (-1,0,0,0,0,-1,1,0)
def w105 : Exp8 := (-1,0,0,0,0,0,0,-1)
def w106 : Exp8 := (-1,0,0,0,0,0,0,0)
def w107 : Exp8 := (-1,0,0,0,0,0,1,0)
def w108 : Exp8 := (-1,0,0,0,0,0,1,1)
def w109 : Exp8 := (-1,0,0,0,0,1,0,0)
def w110 : Exp8 := (-1,0,0,0,0,1,1,0)
def w111 : Exp8 := (-1,0,0,0,0,1,1,1)
def w112 : Exp8 := (-1,0,0,0,1,-1,0,-1)
def w113 : Exp8 := (-1,0,0,0,1,0,0,-1)
def w114 : Exp8 := (-1,0,0,0,1,0,1,0)
def w115 : Exp8 := (-1,0,0,0,1,1,1,0)
def w116 : Exp8 := (-1,0,0,1,-1,-1,-1,0)
def w117 : Exp8 := (-1,0,0,1,-1,0,-1,0)
def w118 : Exp8 := (-1,0,0,1,-1,0,0,1)
def w119 : Exp8 := (-1,0,0,1,-1,1,0,1)
def w120 : Exp8 := (-1,0,0,1,0,-1,-1,-1)
def w121 : Exp8 := (-1,0,0,1,0,-1,-1,0)
def w122 : Exp8 := (-1,0,0,1,0,-1,0,0)
def w123 : Exp8 := (-1,0,0,1,0,0,-1,-1)
def w124 : Exp8 := (-1,0,0,1,0,0,-1,0)
def w125 : Exp8 := (-1,0,0,1,0,0,0,0)
def w126 : Exp8 := (-1,0,0,1,0,0,0,1)
def w127 : Exp8 := (-1,0,0,1,0,1,-1,0)
def w128 : Exp8 := (-1,0,0,1,0,1,0,0)
def w129 : Exp8 := (-1,0,0,1,0,1,0,1)
def w130 : Exp8 := (-1,0,0,1,1,-1,-1,-1)
def w131 : Exp8 := (-1,0,0,1,1,-1,0,-1)
def w132 : Exp8 := (-1,0,0,1,1,0,-1,-1)
def w133 : Exp8 := (-1,0,0,1,1,0,0,-1)
def w134 : Exp8 := (-1,0,0,1,1,0,0,0)
def w135 : Exp8 := (-1,0,0,1,1,1,0,0)
def w136 : Exp8 := (-1,0,1,-1,-1,0,1,1)
def w137 : Exp8 := (-1,0,1,-1,0,-1,1,0)
def w138 : Exp8 := (-1,0,1,-1,0,0,1,0)
def w139 : Exp8 := (-1,0,1,0,-1,-1,0,0)
def w140 : Exp8 := (-1,0,1,0,-1,0,0,1)
def w141 : Exp8 := (-1,0,1,0,-1,0,1,1)
def w142 : Exp8 := (-1,0,1,0,0,-1,0,-1)
def w143 : Exp8 := (-1,0,1,0,0,-1,0,0)
def w144 : Exp8 := (-1,0,1,0,0,-1,1,0)
def w145 : Exp8 := (-1,0,1,0,0,0,0,0)
def w146 : Exp8 := (-1,0,1,0,0,0,1,0)
def w147 : Exp8 := (-1,0,1,0,0,0,1,1)
def w148 : Exp8 := (-1,0,1,0,1,-1,0,-1)
def w149 : Exp8 := (-1,0,1,0,1,0,0,-1)
def w150 : Exp8 := (-1,0,1,0,1,0,1,0)
def w151 : Exp8 := (-1,0,1,1,-1,-1,-1,0)
def w152 : Exp8 := (-1,0,1,1,-1,0,0,1)
def w153 : Exp8 := (-1,0,1,1,0,-1,-1,-1)
def w154 : Exp8 := (-1,0,1,1,0,-1,-1,0)
def w155 : Exp8 := (-1,0,1,1,0,-1,0,0)
def w156 : Exp8 := (-1,0,1,1,0,0,-1,0)
def w157 : Exp8 := (-1,0,1,1,0,0,0,0)
def w158 : Exp8 := (-1,0,1,1,0,0,0,1)
def w159 : Exp8 := (-1,0,1,1,1,-1,-1,-1)
def w160 : Exp8 := (-1,0,1,1,1,-1,0,-1)
def w161 : Exp8 := (-1,0,1,1,1,0,-1,-1)
def w162 : Exp8 := (-1,0,1,1,1,0,0,-1)
def w163 : Exp8 := (-1,0,1,1,1,0,0,0)
def w164 : Exp8 := (-1,1,-1,0,-1,0,0,0)
def w165 : Exp8 := (-1,1,-1,0,-1,1,1,1)
def w166 : Exp8 := (-1,1,-1,0,0,0,0,-1)
def w167 : Exp8 := (-1,1,-1,0,0,1,1,0)
def w168 : Exp8 := (-1,1,-1,1,-1,0,-1,0)
def w169 : Exp8 := (-1,1,-1,1,-1,1,0,1)
def w170 : Exp8 := (-1,1,-1,1,0,0,-1,-1)
def w171 : Exp8 := (-1,1,-1,1,0,1,0,0)
def w172 : Exp8 := (-1,1,0,0,-1,-1,0,0)
def w173 : Exp8 := (-1,1,0,0,-1,0,0,0)
def w174 : Exp8 := (-1,1,0,0,-1,0,1,1)
def w175 : Exp8 := (-1,1,0,0,-1,1,1,1)
def w176 : Exp8 := (-1,1,0,0,0,-1,0,-1)
def w177 : Exp8 := (-1,1,0,0,0,0,0,-1)
def w178 : Exp8 := (-1,1,0,0,0,0,1,0)
def w179 : Exp8 := (-1,1,0,0,0,1,1,0)
def w180 : Exp8 := (-1,1,0,1,-1,-1,-1,0)
def w181 : Exp8 := (-1,1,0,1,-1,0,-1,0)
def w182 : Exp8 := (-1,1,0,1,-1,0,0,1)
def w183 : Exp8 := (-1,1,0,1,-1,1,0,1)
def w184 : Exp8 := (-1,1,0,1,0,-1,-1,-1)
def w185 : Exp8 := (-1,1,0,1,0,0,-1,-1)
def w186 : Exp8 := (-1,1,0,1,0,0,0,0)
def w187 : Exp8 := (-1,1,0,1,0,1,0,0)
def w188 : Exp8 := (-1,1,0,1,1,0,0,-1)
def w189 : Exp8 := (-1,1,1,0,-1,-1,0,0)
def w190 : Exp8 := (-1,1,1,0,-1,0,1,1)
def w191 : Exp8 := (-1,1,1,0,0,-1,0,-1)
def w192 : Exp8 := (-1,1,1,0,0,-1,1,0)
def w193 : Exp8 := (-1,1,1,0,0,0,1,0)
def w194 : Exp8 := (-1,1,1,1,-1,-1,-1,0)
def w195 : Exp8 := (-1,1,1,1,-1,0,0,1)
def w196 : Exp8 := (-1,1,1,1,0,-1,-1,-1)
def w197 : Exp8 := (-1,1,1,1,0,-1,0,0)
def w198 : Exp8 := (-1,1,1,1,0,0,0,0)
def w199 : Exp8 := (-1,1,1,1,1,-1,0,-1)
def w200 : Exp8 := (-1,1,1,1,1,0,0,-1)
def w201 : Exp8 := (0,-1,-1,-1,-1,0,0,1)
def w202 : Exp8 := (0,-1,-1,-1,-1,0,1,1)
def w203 : Exp8 := (0,-1,-1,-1,-1,1,0,1)
def w204 : Exp8 := (0,-1,-1,-1,-1,1,1,1)
def w205 : Exp8 := (0,-1,-1,-1,0,0,0,0)
def w206 : Exp8 := (0,-1,-1,-1,0,0,1,0)
def w207 : Exp8 := (0,-1,-1,-1,0,1,0,0)
def w208 : Exp8 := (0,-1,-1,-1,0,1,1,0)
def w209 : Exp8 := (0,-1,-1,-1,0,1,1,1)
def w210 : Exp8 := (0,-1,-1,-1,1,0,0,-1)
def w211 : Exp8 := (0,-1,-1,-1,1,1,1,0)
def w212 : Exp8 := (0,-1,-1,0,-1,0,0,1)
def w213 : Exp8 := (0,-1,-1,0,-1,1,0,1)
def w214 : Exp8 := (0,-1,-1,0,0,0,-1,0)
def w215 : Exp8 := (0,-1,-1,0,0,0,0,0)
def w216 : Exp8 := (0,-1,-1,0,0,1,-1,0)
def w217 : Exp8 := (0,-1,-1,0,0,1,0,0)
def w218 : Exp8 := (0,-1,-1,0,0,1,0,1)
def w219 : Exp8 := (0,-1,-1,0,0,1,1,1)
def w220 : Exp8 := (0,-1,-1,0,1,0,-1,-1)
def w221 : Exp8 := (0,-1,-1,0,1,0,0,-1)
def w222 : Exp8 := (0,-1,-1,0,1,1,0,0)
def w223 : Exp8 := (0,-1,-1,0,1,1,1,0)
def w224 : Exp8 := (0,-1,-1,1,0,0,-1,0)
def w225 : Exp8 := (0,-1,-1,1,0,1,-1,0)
def w226 : Exp8 := (0,-1,-1,1,0,1,0,1)
def w227 : Exp8 := (0,-1,-1,1,1,0,-1,-1)
def w228 : Exp8 := (0,-1,-1,1,1,1,0,0)
def w229 : Exp8 := (0,-1,0,-1,-1,0,0,1)
def w230 : Exp8 := (0,-1,0,-1,-1,0,1,1)
def w231 : Exp8 := (0,-1,0,-1,0,-1,0,0)
def w232 : Exp8 := (0,-1,0,-1,0,-1,1,0)
def w233 : Exp8 := (0,-1,0,-1,0,0,0,0)
def w234 : Exp8 := (0,-1,0,-1,0,0,1,0)
def w235 : Exp8 := (0,-1,0,-1,0,0,1,1)
def w236 : Exp8 := (0,-1,0,-1,0,1,1,1)
def w237 : Exp8 := (0,-1,0,-1,1,-1,0,-1)
def w238 : Exp8 := (0,-1,0,-1,1,0,0,-1)
def w239 : Exp8 := (0,-1,0,-1,1,0,1,0)
def w240 : Exp8 := (0,-1,0,-1,1,1,1,0)
def w241 : Exp8 := (0,-1,0,0,-1,0,0,1)
def w242 : Exp8 := (0,-1,0,0,0,-1,-1,0)
def w243 : Exp8 := (0,-1,0,0,0,-1,0,0)
def w244 : Exp8 := (0,-1,0,0,0,0,-1,0)
def w245 : Exp8 := (0,-1,0,0,0,0,0,0)
def w246 : Exp8 := (0,-1,0,0,0,0,0,1)
def w247 : Exp8 := (0,-1,0,0,0,0,1,1)
def w248 : Exp8 := (0,-1,0,0,0,1,0,1)
def w249 : Exp8 := (0,-1,0,0,0,1,1,1)
def w250 : Exp8 := (0,-1,0,0,1,-1,-1,-1)
def w251 : Exp8 := (0,-1,0,0,1,-1,0,-1)
def w252 : Exp8 := (0,-1,0,0,1,0,-1,-1)
def w253 : Exp8 := (0,-1,0,0,1,0,0,-1)
def w254 : Exp8 := (0,-1,0,0,1,0,0,0)
def w255 : Exp8 := (0,-1,0,0,1,0,1,0)
def w256 : Exp8 := (0,-1,0,0,1,1,0,0)
def w257 : Exp8 := (0,-1,0,0,1,1,1,0)
def w258 : Exp8 := (0,-1,0,0,1,1,1,1)
def w259 : Exp8 := (0,-1,0,1,0,-1,-1,0)
def w260 : Exp8 := (0,-1,0,1,0,0,-1,0)
def w261 : Exp8 := (0,-1,0,1,0,0,0,1)
def w262 : Exp8 := (0,-1,0,1,0,1,0,1)
def w263 : Exp8 := (0,-1,0,1,1,-1,-1,-1)
def w264 : Exp8 := (0,-1,0,1,1,0,-1,-1)
def w265 : Exp8 := (0,-1,0,1,1,0,0,0)
def w266 : Exp8 := (0,-1,0,1,1,1,0,0)
def w267 : Exp8 := (0,-1,1,-1,0,-1,0,0)
def w268 : Exp8 := (0,-1,1,-1,0,-1,1,0)
def w269 : Exp8 := (0,-1,1,-1,0,0,1,1)
def w270 : Exp8 := (0,-1,1,-1,1,-1,0,-1)
def w271 : Exp8 := (0,-1,1,-1,1,0,1,0)
def w272 : Exp8 := (0,-1,1,0,0,-1,-1,0)
def w273 : Exp8 := (0,-1,1,0,0,-1,0,0)
def w274 : Exp8 := (0,-1,1,0,0,0,0,1)
def w275 : Exp8 := (0,-1,1,0,0,0,1,1)
def w276 : Exp8 := (0,-1,1,0,1,-1,-1,-1)
def w277 : Exp8 := (0,-1,1,0,1,-1,0,-1)
def w278 : Exp8 := (0,-1,1,0,1,0,0,0)
def w279 : Exp8 := (0,-1,1,0,1,0,1,0)
def w280 : Exp8 := (0,-1,1,1,0,-1,-1,0)
def w281 : Exp8 := (0,-1,1,1,0,0,0,1)
def w282 : Exp8 := (0,-1,1,1,1,-1,-1,-1)
def w283 : Exp8 := (0,-1,1,1,1,0,0,0)
def w284 : Exp8 := (0,0,-1,-1,-1,0,0,0)
def w285 : Exp8 := (0,0,-1,-1,-1,0,0,1)
def w286 : Exp8 := (0,0,-1,-1,-1,0,1,1)
def w287 : Exp8 := (0,0,-1,-1,-1,1,0,1)
def w288 : Exp8 := (0,0,-1,-1,-1,1,1,1)
def w289 : Exp8 := (0,0,-1,-1,0,0,0,-1)
def w290 : Exp8 := (0,0,-1,-1,0,0,0,0)
def w291 : Exp8 := (0,0,-1,-1,0,0,1,0)
def w292 : Exp8 := (0,0,-1,-1,0,1,0,0)
def w293 : Exp8 := (0,0,-1,-1,0,1,1,0)
def w294 : Exp8 := (0,0,-1,-1,0,1,1,1)
def w295 : Exp8 := (0,0,-1,-1,1,0,0,-1)
def w296 : Exp8 := (0,0,-1,-1,1,1,1,0)
def w297 : Exp8 := (0,0,-1,0,-1,0,-1,0)
def w298 : Exp8 := (0,0,-1,0,-1,0,0,0)
def w299 : Exp8 := (0,0,-1,0,-1,0,0,1)
def w300 : Exp8 := (0,0,-1,0,-1,0,1,1)
def w301 : Exp8 := (0,0,-1,0,-1,1,0,1)
def w302 : Exp8 := (0,0,-1,0,-1,1,1,1)
def w303 : Exp8 := (0,0,-1,0,0,0,-1,-1)
def w304 : Exp8 := (0,0,-1,0,0,0,-1,0)
def w305 : Exp8 := (0,0,-1,0,0,0,0,-1)
def w306 : Exp8 := (0,0,-1,0,0,0,0,0)
def w307 : Exp8 := (0,0,-1,0,0,0,1,0)
def w308 : Exp8 := (0,0,-1,0,0,1,-1,0)
def w309 : Exp8 := (0,0,-1,0,0,1,0,0)
def w310 : Exp8 := (0,0,-1,0,0,1,0,1)
def w311 : Exp8 := (0,0,-1,0,0,1,1,0)
def w312 : Exp8 := (0,0,-1,0,0,1,1,1)
def w313 : Exp8 := (0,0,-1,0,1,0,-1,-1)
def w314 : Exp8 := (0,0,-1,0,1,0,0,-1)
def w315 : Exp8 := (0,0,-1,0,1,1,0,0)
def w316 : Exp8 := (0,0,-1,0,1,1,1,0)
def w317 : Exp8 := (0,0,-1,1,-1,0,-1,0)
def w318 : Exp8 := (0,0,-1,1,-1,0,0,1)
def w319 : Exp8 := (0,0,-1,1,-1,1,0,1)
def w320 : Exp8 := (0,0,-1,1,0,0,-1,-1)
def w321 : Exp8 := (0,0,-1,1,0,0,-1,0)
def w322 : Exp8 := (0,0,-1,1,0,0,0,0)
def w323 : Exp8 := (0,0,-1,1,0,1,-1,0)
def w324 : Exp8 := (0,0,-1,1,0,1,0,0)
def w325 : Exp8 := (0,0,-1,1,0,1,0,1)
def w326 : Exp8 := (0,0,-1,1,1,0,-1,-1)
def w327 : Exp8 := (0,0,-1,1,1,0,0,-1)
def w328 : Exp8 := (0,0,-1,1,1,1,0,0)
def w329 : Exp8 := (0,0,0,-1,-1,-1,0,0)
def w330 : Exp8 := (0,0,0,-1,-1,0,0,0)
def w331 : Exp8 := (0,0,0,-1,-1,0,0,1)
def w332 : Exp8 := (0,0,0,-1,-1,0,1,1)
def w333 : Exp8 := (0,0,0,-1,-1,1,0,1)
def w334 : Exp8 := (0,0,0,-1,-1,1,1,1)
def w335 : Exp8 := (0,0,0,-1,0,-1,0,-1)
def w336 : Exp8 := (0,0,0,-1,0,-1,0,0)
def w337 : Exp8 := (0,0,0,-1,0,-1,1,0)
def w338 : Exp8 := (0,0,0,-1,0,0,0,-1)
def w339 : Exp8 := (0,0,0,-1,0,0,0,0)
def w340 : Exp8 := (0,0,0,-1,0,0,1,0)
def w341 : Exp8 := (0,0,0,-1,0,0,1,1)
def w342 : Exp8 := (0,0,0,-1,0,1,0,0)
def w343 : Exp8 := (0,0,0,-1,0,1,1,0)
def w344 : Exp8 := (0,0,0,-1,0,1,1,1)
def w345 : Exp8 := (0,0,0,-1,1,-1,0,-1)
def w346 : Exp8 := (0,0,0,-1,1,0,0,-1)
def w347 : Exp8 := (0,0,0,-1,1,0,1,0)
def w348 : Exp8 := (0,0,0,-1,1,1,1,0)
def w349 : Exp8 := (0,0,0,0,-1,-1,-1,-1)
def w350 : Exp8 := (0,0,0,0,-1,-1,-1,0)
def w351 : Exp8 := (0,0,0,0,-1,-1,0,0)
def w352 : Exp8 := (0,0,0,0,-1,0,-1,0)
def w353 : Exp8 := (0,0,0,0,-1,0,0,0)
def w354 : Exp8 := (0,0,0,0,-1,0,0,1)
def w355 : Exp8 := (0,0,0,0,-1,0,1,1)
def w356 : Exp8 := (0,0,0,0,-1,1,0,1)
def w357 : Exp8 := (0,0,0,0,-1,1,1,1)
def w358 : Exp8 := (0,0,0,0,0,-1,-1,-1)
def w359 : Exp8 := (0,0,0,0,0,-1,-1,0)
def w360 : Exp8 := (0,0,0,0,0,-1,0,-1)
def w361 : Exp8 := (0,0,0,0,0,-1,0,0)
def w362 : Exp8 := (0,0,0,0,0,-1,1,0)
def w363 : Exp8 := (0,0,0,0,0,0,-1,-1)
def w364 : Exp8 := (0,0,0,0,0,0,-1,0)
def w365 : Exp8 := (0,0,0,0,0,0,0,-1)
def w366 : Exp8 := (0,0,0,0,0,0,0,0)
def w367 : Exp8 := (0,0,0,0,0,0,0,1)
def w368 : Exp8 := (0,0,0,0,0,0,1,0)
def w369 : Exp8 := (0,0,0,0,0,0,1,1)
def w370 : Exp8 := (0,0,0,0,0,1,-1,0)
def w371 : Exp8 := (0,0,0,0,0,1,0,0)
def w372 : Exp8 := (0,0,0,0,0,1,0,1)
def w373 : Exp8 := (0,0,0,0,0,1,1,0)
def w374 : Exp8 := (0,0,0,0,0,1,1,1)
def w375 : Exp8 := (0,0,0,0,1,-1,-1,-1)
def w376 : Exp8 := (0,0,0,0,1,-1,0,-1)
def w377 : Exp8 := (0,0,0,0,1,0,-1,-1)
def w378 : Exp8 := (0,0,0,0,1,0,0,-1)
def w379 : Exp8 := (0,0,0,0,1,0,0,0)
def w380 : Exp8 := (0,0,0,0,1,0,1,0)
def w381 : Exp8 := (0,0,0,0,1,1,0,0)
def w382 : Exp8 := (0,0,0,0,1,1,1,0)
def w383 : Exp8 := (0,0,0,0,1,1,1,1)
def w384 : Exp8 := (0,0,0,1,-1,-1,-1,0)
def w385 : Exp8 := (0,0,0,1,-1,0,-1,0)
def w386 : Exp8 := (0,0,0,1,-1,0,0,1)
def w387 : Exp8 := (0,0,0,1,-1,1,0,1)
def w388 : Exp8 := (0,0,0,1,0,-1,-1,-1)
def w389 : Exp8 := (0,0,0,1,0,-1,-1,0)
def w390 : Exp8 := (0,0,0,1,0,-1,0,0)
def w391 : Exp8 := (0,0,0,1,0,0,-1,-1)
def w392 : Exp8 := (0,0,0,1,0,0,-1,0)
def w393 : Exp8 := (0,0,0,1,0,0,0,0)
def w394 : Exp8 := (0,0,0,1,0,0,0,1)
def w395 : Exp8 := (0,0,0,1,0,1,-1,0)
def w396 : Exp8 := (0,0,0,1,0,1,0,0)
def w397 : Exp8 := (0,0,0,1,0,1,0,1)
def w398 : Exp8 := (0,0,0,1,1,-1,-1,-1)
def w399 : Exp8 := (0,0,0,1,1,-1,0,-1)
def w400 : Exp8 := (0,0,0,1,1,0,-1,-1)
def w401 : Exp8 := (0,0,0,1,1,0,0,-1)
def w402 : Exp8 := (0,0,0,1,1,0,0,0)
def w403 : Exp8 := (0,0,0,1,1,1,0,0)
def w404 : Exp8 := (0,0,1,-1,-1,-1,0,0)
def w405 : Exp8 := (0,0,1,-1,-1,0,0,1)
def w406 : Exp8 := (0,0,1,-1,-1,0,1,1)
def w407 : Exp8 := (0,0,1,-1,0,-1,0,-1)
def w408 : Exp8 := (0,0,1,-1,0,-1,0,0)
def w409 : Exp8 := (0,0,1,-1,0,-1,1,0)
def w410 : Exp8 := (0,0,1,-1,0,0,0,0)
def w411 : Exp8 := (0,0,1,-1,0,0,1,0)
def w412 : Exp8 := (0,0,1,-1,0,0,1,1)
def w413 : Exp8 := (0,0,1,-1,1,-1,0,-1)
def w414 : Exp8 := (0,0,1,-1,1,0,0,-1)
def w415 : Exp8 := (0,0,1,-1,1,0,1,0)
def w416 : Exp8 := (0,0,1,0,-1,-1,-1,0)
def w417 : Exp8 := (0,0,1,0,-1,-1,0,0)
def w418 : Exp8 := (0,0,1,0,-1,0,0,1)
def w419 : Exp8 := (0,0,1,0,-1,0,1,1)
def w420 : Exp8 := (0,0,1,0,0,-1,-1,-1)
def w421 : Exp8 := (0,0,1,0,0,-1,-1,0)
def w422 : Exp8 := (0,0,1,0,0,-1,0,-1)
def w423 : Exp8 := (0,0,1,0,0,-1,0,0)
def w424 : Exp8 := (0,0,1,0,0,-1,1,0)
def w425 : Exp8 := (0,0,1,0,0,0,-1,0)
def w426 : Exp8 := (0,0,1,0,0,0,0,0)
def w427 : Exp8 := (0,0,1,0,0,0,0,1)
def w428 : Exp8 := (0,0,1,0,0,0,1,0)
def w429 : Exp8 := (0,0,1,0,0,0,1,1)
def w430 : Exp8 := (0,0,1,0,1,-1,-1,-1)
def w431 : Exp8 := (0,0,1,0,1,-1,0,-1)
def w432 : Exp8 := (0,0,1,0,1,0,-1,-1)
def w433 : Exp8 := (0,0,1,0,1,0,0,-1)
def w434 : Exp8 := (0,0,1,0,1,0,0,0)
def w435 : Exp8 := (0,0,1,0,1,0,1,0)
def w436 : Exp8 := (0,0,1,1,-1,-1,-1,0)
def w437 : Exp8 := (0,0,1,1,-1,0,0,1)
def w438 : Exp8 := (0,0,1,1,0,-1,-1,-1)
def w439 : Exp8 := (0,0,1,1,0,-1,-1,0)
def w440 : Exp8 := (0,0,1,1,0,-1,0,0)
def w441 : Exp8 := (0,0,1,1,0,0,-1,0)
def w442 : Exp8 := (0,0,1,1,0,0,0,0)
def w443 : Exp8 := (0,0,1,1,0,0,0,1)
def w444 : Exp8 := (0,0,1,1,1,-1,-1,-1)
def w445 : Exp8 := (0,0,1,1,1,-1,0,-1)
def w446 : Exp8 := (0,0,1,1,1,0,-1,-1)
def w447 : Exp8 := (0,0,1,1,1,0,0,-1)
def w448 : Exp8 := (0,0,1,1,1,0,0,0)
def w449 : Exp8 := (0,1,-1,-1,-1,0,0,0)
def w450 : Exp8 := (0,1,-1,-1,-1,1,1,1)
def w451 : Exp8 := (0,1,-1,-1,0,0,0,-1)
def w452 : Exp8 := (0,1,-1,-1,0,1,1,0)
def w453 : Exp8 := (0,1,-1,0,-1,0,-1,0)
def w454 : Exp8 := (0,1,-1,0,-1,0,0,0)
def w455 : Exp8 := (0,1,-1,0,-1,1,0,1)
def w456 : Exp8 := (0,1,-1,0,-1,1,1,1)
def w457 : Exp8 := (0,1,-1,0,0,0,-1,-1)
def w458 : Exp8 := (0,1,-1,0,0,0,0,-1)
def w459 : Exp8 := (0,1,-1,0,0,1,0,0)
def w460 : Exp8 := (0,1,-1,0,0,1,1,0)
def w461 : Exp8 := (0,1,-1,1,-1,0,-1,0)
def w462 : Exp8 := (0,1,-1,1,-1,1,0,1)
def w463 : Exp8 := (0,1,-1,1,0,0,-1,-1)
def w464 : Exp8 := (0,1,-1,1,0,1,-1,0)
def w465 : Exp8 := (0,1,-1,1,0,1,0,0)
def w466 : Exp8 := (0,1,0,-1,-1,-1,0,0)
def w467 : Exp8 := (0,1,0,-1,-1,0,0,0)
def w468 : Exp8 := (0,1,0,-1,-1,0,1,1)
def w469 : Exp8 := (0,1,0,-1,-1,1,1,1)
def w470 : Exp8 := (0,1,0,-1,0,-1,0,-1)
def w471 : Exp8 := (0,1,0,-1,0,0,0,-1)
def w472 : Exp8 := (0,1,0,-1,0,0,1,0)
def w473 : Exp8 := (0,1,0,-1,0,1,1,0)
def w474 : Exp8 := (0,1,0,0,-1,-1,-1,-1)
def w475 : Exp8 := (0,1,0,0,-1,-1,-1,0)
def w476 : Exp8 := (0,1,0,0,-1,-1,0,0)
def w477 : Exp8 := (0,1,0,0,-1,0,-1,0)
def w478 : Exp8 := (0,1,0,0,-1,0,0,0)
def w479 : Exp8 := (0,1,0,0,-1,0,0,1)
def w480 : Exp8 := (0,1,0,0,-1,0,1,1)
def w481 : Exp8 := (0,1,0,0,-1,1,0,1)
def w482 : Exp8 := (0,1,0,0,-1,1,1,1)
def w483 : Exp8 := (0,1,0,0,0,-1,-1,-1)
def w484 : Exp8 := (0,1,0,0,0,-1,0,-1)
def w485 : Exp8 := (0,1,0,0,0,0,-1,-1)
def w486 : Exp8 := (0,1,0,0,0,0,0,-1)
def w487 : Exp8 := (0,1,0,0,0,0,0,0)
def w488 : Exp8 := (0,1,0,0,0,0,1,0)
def w489 : Exp8 := (0,1,0,0,0,1,0,0)
def w490 : Exp8 := (0,1,0,0,0,1,1,0)
def w491 : Exp8 := (0,1,0,0,0,1,1,1)
def w492 : Exp8 := (0,1,0,0,1,0,0,-1)
def w493 : Exp8 := (0,1,0,0,1,1,1,0)
def w494 : Exp8 := (0,1,0,1,-1,-1,-1,0)
def w495 : Exp8 := (0,1,0,1,-1,0,-1,0)
def w496 : Exp8 := (0,1,0,1,-1,0,0,1)
def w497 : Exp8 := (0,1,0,1,-1,1,0,1)
def w498 : Exp8 := (0,1,0,1,0,-1,-1,-1)
def w499 : Exp8 := (0,1,0,1,0,0,-1,-1)
def w500 : Exp8 := (0,1,0,1,0,0,-1,0)
def w501 : Exp8 := (0,1,0,1,0,0,0,0)
def w502 : Exp8 := (0,1,0,1,0,1,-1,0)
def w503 : Exp8 := (0,1,0,1,0,1,0,0)
def w504 : Exp8 := (0,1,0,1,0,1,0,1)
def w505 : Exp8 := (0,1,0,1,1,0,-1,-1)
def w506 : Exp8 := (0,1,0,1,1,0,0,-1)
def w507 : Exp8 := (0,1,0,1,1,1,0,0)
def w508 : Exp8 := (0,1,1,-1,-1,-1,0,0)
def w509 : Exp8 := (0,1,1,-1,-1,0,1,1)
def w510 : Exp8 := (0,1,1,-1,0,-1,0,-1)
def w511 : Exp8 := (0,1,1,-1,0,-1,1,0)
def w512 : Exp8 := (0,1,1,-1,0,0,1,0)
def w513 : Exp8 := (0,1,1,0,-1,-1,-1,0)
def w514 : Exp8 := (0,1,1,0,-1,-1,0,0)
def w515 : Exp8 := (0,1,1,0,-1,0,0,1)
def w516 : Exp8 := (0,1,1,0,-1,0,1,1)
def w517 : Exp8 := (0,1,1,0,0,-1,-1,-1)
def w518 : Exp8 := (0,1,1,0,0,-1,0,-1)
def w519 : Exp8 := (0,1,1,0,0,-1,0,0)
def w520 : Exp8 := (0,1,1,0,0,-1,1,0)
def w521 : Exp8 := (0,1,1,0,0,0,0,0)
def w522 : Exp8 := (0,1,1,0,0,0,1,0)
def w523 : Exp8 := (0,1,1,0,1,-1,0,-1)
def w524 : Exp8 := (0,1,1,0,1,0,0,-1)
def w525 : Exp8 := (0,1,1,1,-1,-1,-1,0)
def w526 : Exp8 := (0,1,1,1,-1,0,0,1)
def w527 : Exp8 := (0,1,1,1,0,-1,-1,-1)
def w528 : Exp8 := (0,1,1,1,0,-1,-1,0)
def w529 : Exp8 := (0,1,1,1,0,-1,0,0)
def w530 : Exp8 := (0,1,1,1,0,0,-1,0)
def w531 : Exp8 := (0,1,1,1,0,0,0,0)
def w532 : Exp8 := (0,1,1,1,1,-1,-1,-1)
def w533 : Exp8 := (0,1,1,1,1,-1,0,-1)
def w534 : Exp8 := (0,1,1,1,1,0,-1,-1)
def w535 : Exp8 := (0,1,1,1,1,0,0,-1)
def w536 : Exp8 := (1,-1,-1,-1,-1,0,0,1)
def w537 : Exp8 := (1,-1,-1,-1,-1,1,0,1)
def w538 : Exp8 := (1,-1,-1,-1,0,0,0,0)
def w539 : Exp8 := (1,-1,-1,-1,0,1,0,0)
def w540 : Exp8 := (1,-1,-1,-1,0,1,1,1)
def w541 : Exp8 := (1,-1,-1,-1,1,0,0,-1)
def w542 : Exp8 := (1,-1,-1,-1,1,1,1,0)
def w543 : Exp8 := (1,-1,-1,0,0,0,-1,0)
def w544 : Exp8 := (1,-1,-1,0,0,1,-1,0)
def w545 : Exp8 := (1,-1,-1,0,0,1,0,1)
def w546 : Exp8 := (1,-1,-1,0,1,0,-1,-1)
def w547 : Exp8 := (1,-1,-1,0,1,1,0,0)
def w548 : Exp8 := (1,-1,0,-1,-1,0,0,1)
def w549 : Exp8 := (1,-1,0,-1,0,-1,0,0)
def w550 : Exp8 := (1,-1,0,-1,0,0,0,0)
def w551 : Exp8 := (1,-1,0,-1,0,0,1,1)
def w552 : Exp8 := (1,-1,0,-1,0,1,1,1)
def w553 : Exp8 := (1,-1,0,-1,1,-1,0,-1)
def w554 : Exp8 := (1,-1,0,-1,1,0,0,-1)
def w555 : Exp8 := (1,-1,0,-1,1,0,1,0)
def w556 : Exp8 := (1,-1,0,-1,1,1,1,0)
def w557 : Exp8 := (1,-1,0,0,0,-1,-1,0)
def w558 : Exp8 := (1,-1,0,0,0,0,-1,0)
def w559 : Exp8 := (1,-1,0,0,0,0,0,1)
def w560 : Exp8 := (1,-1,0,0,0,1,0,1)
def w561 : Exp8 := (1,-1,0,0,1,-1,-1,-1)
def w562 : Exp8 := (1,-1,0,0,1,0,-1,-1)
def w563 : Exp8 := (1,-1,0,0,1,0,0,0)
def w564 : Exp8 := (1,-1,0,0,1,1,0,0)
def w565 : Exp8 := (1,-1,1,-1,0,-1,0,0)
def w566 : Exp8 := (1,-1,1,-1,0,0,1,1)
def w567 : Exp8 := (1,-1,1,-1,1,-1,0,-1)
def w568 : Exp8 := (1,-1,1,-1,1,0,1,0)
def w569 : Exp8 := (1,-1,1,0,0,-1,-1,0)
def w570 : Exp8 := (1,-1,1,0,0,0,0,1)
def w571 : Exp8 := (1,-1,1,0,1,-1,-1,-1)
def w572 : Exp8 := (1,-1,1,0,1,0,0,0)
def w573 : Exp8 := (1,0,-1,-1,-1,0,0,0)
def w574 : Exp8 := (1,0,-1,-1,-1,0,0,1)
def w575 : Exp8 := (1,0,-1,-1,-1,0,1,1)
def w576 : Exp8 := (1,0,-1,-1,-1,1,0,1)
def w577 : Exp8 := (1,0,-1,-1,-1,1,1,1)
def w578 : Exp8 := (1,0,-1,-1,0,0,0,-1)
def w579 : Exp8 := (1,0,-1,-1,0,0,0,0)
def w580 : Exp8 := (1,0,-1,-1,0,0,1,0)
def w581 : Exp8 := (1,0,-1,-1,0,1,0,0)
def w582 : Exp8 := (1,0,-1,-1,0,1,1,0)
def w583 : Exp8 := (1,0,-1,-1,0,1,1,1)
def w584 : Exp8 := (1,0,-1,-1,1,0,0,-1)
def w585 : Exp8 := (1,0,-1,-1,1,1,1,0)
def w586 : Exp8 := (1,0,-1,0,-1,0,-1,0)
def w587 : Exp8 := (1,0,-1,0,-1,0,0,1)
def w588 : Exp8 := (1,0,-1,0,-1,1,0,1)
def w589 : Exp8 := (1,0,-1,0,0,0,-1,-1)
def w590 : Exp8 := (1,0,-1,0,0,0,-1,0)
def w591 : Exp8 := (1,0,-1,0,0,0,0,0)
def w592 : Exp8 := (1,0,-1,0,0,1,-1,0)
def w593 : Exp8 := (1,0,-1,0,0,1,0,0)
def w594 : Exp8 := (1,0,-1,0,0,1,0,1)
def w595 : Exp8 := (1,0,-1,0,1,0,-1,-1)
def w596 : Exp8 := (1,0,-1,0,1,0,0,-1)
def w597 : Exp8 := (1,0,-1,0,1,1,0,0)
def w598 : Exp8 := (1,0,-1,1,0,0,-1,0)
def w599 : Exp8 := (1,0,-1,1,0,1,-1,0)
def w600 : Exp8 := (1,0,-1,1,1,0,-1,-1)
def w601 : Exp8 := (1,0,0,-1,-1,-1,0,0)
def w602 : Exp8 := (1,0,0,-1,-1,0,0,0)
def w603 : Exp8 := (1,0,0,-1,-1,0,0,1)
def w604 : Exp8 := (1,0,0,-1,-1,0,1,1)
def w605 : Exp8 := (1,0,0,-1,-1,1,0,1)
def w606 : Exp8 := (1,0,0,-1,-1,1,1,1)
def w607 : Exp8 := (1,0,0,-1,0,-1,0,-1)
def w608 : Exp8 := (1,0,0,-1,0,-1,0,0)
def w609 : Exp8 := (1,0,0,-1,0,-1,1,0)
def w610 : Exp8 := (1,0,0,-1,0,0,0,-1)
def w611 : Exp8 := (1,0,0,-1,0,0,0,0)
def w612 : Exp8 := (1,0,0,-1,0,0,1,0)
def w613 : Exp8 := (1,0,0,-1,0,0,1,1)
def w614 : Exp8 := (1,0,0,-1,0,1,0,0)
def w615 : Exp8 := (1,0,0,-1,0,1,1,0)
def w616 : Exp8 := (1,0,0,-1,0,1,1,1)
def w617 : Exp8 := (1,0,0,-1,1,-1,0,-1)
def w618 : Exp8 := (1,0,0,-1,1,0,0,-1)
def w619 : Exp8 := (1,0,0,-1,1,0,1,0)
def w620 : Exp8 := (1,0,0,-1,1,1,1,0)
def w621 : Exp8 := (1,0,0,0,-1,-1,-1,0)
def w622 : Exp8 := (1,0,0,0,-1,0,-1,0)
def w623 : Exp8 := (1,0,0,0,-1,0,0,1)
def w624 : Exp8 := (1,0,0,0,-1,1,0,1)
def w625 : Exp8 := (1,0,0,0,0,-1,-1,-1)
def w626 : Exp8 := (1,0,0,0,0,-1,-1,0)
def w627 : Exp8 := (1,0,0,0,0,-1,0,0)
def w628 : Exp8 := (1,0,0,0,0,0,-1,-1)
def w629 : Exp8 := (1,0,0,0,0,0,-1,0)
def w630 : Exp8 := (1,0,0,0,0,0,0,0)
def w631 : Exp8 := (1,0,0,0,0,0,0,1)
def w632 : Exp8 := (1,0,0,0,0,1,-1,0)
def w633 : Exp8 := (1,0,0,0,0,1,0,0)
def w634 : Exp8 := (1,0,0,0,0,1,0,1)
def w635 : Exp8 := (1,0,0,0,1,-1,-1,-1)
def w636 : Exp8 := (1,0,0,0,1,-1,0,-1)
def w637 : Exp8 := (1,0,0,0,1,0,-1,-1)
def w638 : Exp8 := (1,0,0,0,1,0,0,-1)
def w639 : Exp8 := (1,0,0,0,1,0,0,0)
def w640 : Exp8 := (1,0,0,0,1,1,0,0)
def w641 : Exp8 := (1,0,0,1,0,-1,-1,0)
def w642 : Exp8 := (1,0,0,1,0,0,-1,0)
def w643 : Exp8 := (1,0,0,1,0,1,-1,0)
def w644 : Exp8 := (1,0,0,1,1,-1,-1,-1)
def w645 : Exp8 := (1,0,0,1,1,0,-1,-1)
def w646 : Exp8 := (1,0,1,-1,-1,-1,0,0)
def w647 : Exp8 := (1,0,1,-1,-1,0,0,1)
def w648 : Exp8 := (1,0,1,-1,-1,0,1,1)
def w649 : Exp8 := (1,0,1,-1,0,-1,0,-1)
def w650 : Exp8 := (1,0,1,-1,0,-1,0,0)
def w651 : Exp8 := (1,0,1,-1,0,-1,1,0)
def w652 : Exp8 := (1,0,1,-1,0,0,0,0)
def w653 : Exp8 := (1,0,1,-1,0,0,1,0)
def w654 : Exp8 := (1,0,1,-1,0,0,1,1)
def w655 : Exp8 := (1,0,1,-1,1,-1,0,-1)
def w656 : Exp8 := (1,0,1,-1,1,0,0,-1)
def w657 : Exp8 := (1,0,1,-1,1,0,1,0)
def w658 : Exp8 := (1,0,1,0,-1,-1,-1,0)
def w659 : Exp8 := (1,0,1,0,-1,0,0,1)
def w660 : Exp8 := (1,0,1,0,0,-1,-1,-1)
def w661 : Exp8 := (1,0,1,0,0,-1,-1,0)
def w662 : Exp8 := (1,0,1,0,0,-1,0,0)
def w663 : Exp8 := (1,0,1,0,0,0,-1,0)
def w664 : Exp8 := (1,0,1,0,0,0,0,0)
def w665 : Exp8 := (1,0,1,0,0,0,0,1)
def w666 : Exp8 := (1,0,1,0,1,-1,-1,-1)
def w667 : Exp8 := (1,0,1,0,1,-1,0,-1)
def w668 : Exp8 := (1,0,1,0,1,0,-1,-1)
def w669 : Exp8 := (1,0,1,0,1,0,0,-1)
def w670 : Exp8 := (1,0,1,0,1,0,0,0)
def w671 : Exp8 := (1,0,1,1,0,-1,-1,0)
def w672 : Exp8 := (1,0,1,1,0,0,-1,0)
def w673 : Exp8 := (1,0,1,1,1,-1,-1,-1)
def w674 : Exp8 := (1,0,1,1,1,0,-1,-1)
def w675 : Exp8 := (1,1,-1,-1,-1,0,0,0)
def w676 : Exp8 := (1,1,-1,-1,-1,1,1,1)
def w677 : Exp8 := (1,1,-1,-1,0,0,0,-1)
def w678 : Exp8 := (1,1,-1,-1,0,1,1,0)
def w679 : Exp8 := (1,1,-1,0,-1,0,-1,0)
def w680 : Exp8 := (1,1,-1,0,-1,0,0,0)
def w681 : Exp8 := (1,1,-1,0,-1,1,0,1)
def w682 : Exp8 := (1,1,-1,0,0,0,-1,-1)
def w683 : Exp8 := (1,1,-1,0,0,0,0,-1)
def w684 : Exp8 := (1,1,-1,0,0,1,0,0)
def w685 : Exp8 := (1,1,-1,1,-1,0,-1,0)
def w686 : Exp8 := (1,1,-1,1,0,0,-1,-1)
def w687 : Exp8 := (1,1,-1,1,0,1,-1,0)
def w688 : Exp8 := (1,1,0,-1,-1,-1,0,0)
def w689 : Exp8 := (1,1,0,-1,-1,0,0,0)
def w690 : Exp8 := (1,1,0,-1,-1,0,1,1)
def w691 : Exp8 := (1,1,0,-1,-1,1,1,1)
def w692 : Exp8 := (1,1,0,-1,0,-1,0,-1)
def w693 : Exp8 := (1,1,0,-1,0,0,0,-1)
def w694 : Exp8 := (1,1,0,-1,0,0,1,0)
def w695 : Exp8 := (1,1,0,-1,0,1,1,0)
def w696 : Exp8 := (1,1,0,0,-1,-1,-1,-1)
def w697 : Exp8 := (1,1,0,0,-1,-1,-1,0)
def w698 : Exp8 := (1,1,0,0,-1,-1,0,0)
def w699 : Exp8 := (1,1,0,0,-1,0,-1,0)
def w700 : Exp8 := (1,1,0,0,-1,0,0,0)
def w701 : Exp8 := (1,1,0,0,-1,0,0,1)
def w702 : Exp8 := (1,1,0,0,-1,1,0,1)
def w703 : Exp8 := (1,1,0,0,0,-1,-1,-1)
def w704 : Exp8 := (1,1,0,0,0,-1,0,-1)
def w705 : Exp8 := (1,1,0,0,0,0,-1,-1)
def w706 : Exp8 := (1,1,0,0,0,0,0,-1)
def w707 : Exp8 := (1,1,0,0,0,0,0,0)
def w708 : Exp8 := (1,1,0,0,0,1,0,0)
def w709 : Exp8 := (1,1,0,0,1,0,0,-1)
def w710 : Exp8 := (1,1,0,1,-1,-1,-1,0)
def w711 : Exp8 := (1,1,0,1,-1,0,-1,0)
def w712 : Exp8 := (1,1,0,1,0,-1,-1,-1)
def w713 : Exp8 := (1,1,0,1,0,0,-1,-1)
def w714 : Exp8 := (1,1,0,1,0,0,-1,0)
def w715 : Exp8 := (1,1,0,1,0,1,-1,0)
def w716 : Exp8 := (1,1,0,1,1,0,-1,-1)
def w717 : Exp8 := (1,1,1,-1,-1,-1,0,0)
def w718 : Exp8 := (1,1,1,-1,-1,0,1,1)
def w719 : Exp8 := (1,1,1,-1,0,-1,0,-1)
def w720 : Exp8 := (1,1,1,-1,0,-1,1,0)
def w721 : Exp8 := (1,1,1,-1,0,0,1,0)
def w722 : Exp8 := (1,1,1,0,-1,-1,-1,0)
def w723 : Exp8 := (1,1,1,0,-1,-1,0,0)
def w724 : Exp8 := (1,1,1,0,-1,0,0,1)
def w725 : Exp8 := (1,1,1,0,0,-1,-1,-1)
def w726 : Exp8 := (1,1,1,0,0,-1,0,-1)
def w727 : Exp8 := (1,1,1,0,0,-1,0,0)
def w728 : Exp8 := (1,1,1,0,0,0,0,0)
def w729 : Exp8 := (1,1,1,0,1,-1,0,-1)
def w730 : Exp8 := (1,1,1,0,1,0,0,-1)
def w731 : Exp8 := (1,1,1,1,-1,-1,-1,0)
def w732 : Exp8 := (1,1,1,1,0,-1,-1,-1)
def w733 : Exp8 := (1,1,1,1,0,-1,-1,0)
def w734 : Exp8 := (1,1,1,1,0,0,-1,0)
def w735 : Exp8 := (1,1,1,1,1,-1,-1,-1)
def w736 : Exp8 := (1,1,1,1,1,0,-1,-1)
def M (i j : Fin 13) : Entry :=
  match i.val,j.val with
  | 0,0 => Entry.diag 2
  | 0,1 => Entry.off w366
  | 0,4 => Entry.off w366
  | 1,0 => Entry.off w366
  | 1,1 => Entry.diag 3
  | 1,2 => Entry.off w366
  | 1,4 => Entry.off w106
  | 1,5 => Entry.off w366
  | 2,1 => Entry.off w366
  | 2,2 => Entry.diag 3
  | 2,3 => Entry.off w366
  | 2,5 => Entry.off w245
  | 2,6 => Entry.off w366
  | 3,2 => Entry.off w366
  | 3,3 => Entry.diag 2
  | 3,6 => Entry.off w306
  | 3,7 => Entry.off w366
  | 4,0 => Entry.off w366
  | 4,1 => Entry.off w630
  | 4,4 => Entry.diag 3
  | 4,5 => Entry.off w630
  | 4,8 => Entry.off w366
  | 5,1 => Entry.off w366
  | 5,2 => Entry.off w487
  | 5,4 => Entry.off w106
  | 5,5 => Entry.diag 3
  | 5,6 => Entry.off w487
  | 5,8 => Entry.off w339
  | 5,9 => Entry.off w366
  | 6,2 => Entry.off w366
  | 6,3 => Entry.off w426
  | 6,5 => Entry.off w245
  | 6,6 => Entry.diag 3
  | 6,7 => Entry.off w426
  | 6,9 => Entry.off w353
  | 6,10 => Entry.off w366
  | 7,3 => Entry.off w366
  | 7,6 => Entry.off w306
  | 7,7 => Entry.diag 2
  | 7,10 => Entry.off w361
  | 8,4 => Entry.off w366
  | 8,5 => Entry.off w393
  | 8,8 => Entry.diag 3
  | 8,9 => Entry.off w393
  | 8,11 => Entry.off w366
  | 9,5 => Entry.off w366
  | 9,6 => Entry.off w379
  | 9,8 => Entry.off w339
  | 9,9 => Entry.diag 3
  | 9,10 => Entry.off w379
  | 9,11 => Entry.off w364
  | 9,12 => Entry.off w366
  | 10,6 => Entry.off w366
  | 10,7 => Entry.off w371
  | 10,9 => Entry.off w353
  | 10,10 => Entry.diag 3
  | 10,12 => Entry.off w365
  | 11,8 => Entry.off w366
  | 11,9 => Entry.off w368
  | 11,11 => Entry.diag 2
  | 11,12 => Entry.off w368
  | 12,9 => Entry.off w366
  | 12,10 => Entry.off w367
  | 12,11 => Entry.off w364
  | 12,12 => Entry.diag 2
  | _,_ => Entry.zero
end HuckelEight

namespace HuckelEight
def F0 : LPoly := [(1,w366)]
def F1 : LPoly := [(34,w366)]
def F2 : LPoly := [(506,w366)]
def F3 : LPoly := [(1,w106),(1,w125),(1,w245),(1,w254),(1,w306),(1,w309),(1,w340),(1,w354),(4342,w366),(1,w378),(1,w392),(1,w423),(1,w426),(1,w478),(1,w487),(1,w611),(1,w630)]
def F4 : LPoly := [(25,w106),(23,w125),(23,w245),(22,w254),(24,w306),(24,w309),(24,w340),(24,w354),(23819,w366),(24,w378),(24,w392),(24,w423),(24,w426),(22,w478),(23,w487),(23,w611),(25,w630)]
def F5s0 : LPoly := [(1,w29),(1,w47),(261,w106),(1,w107),(222,w125),(1,w186),(1,w215),(1,w222),(1,w239),(222,w245),(1,w246),(206,w254),(1,w278),(1,w301),(241,w306),(241,w309),(1,w332),(1,w339),(241,w340),(1,w353),(241,w354),(1,w361),(87534,w366),(1,w371),(241,w378),(1,w379),(241,w392),(1,w393),(1,w400),(241,w423),(241,w426),(1,w431),(1,w454),(206,w478),(1,w486),(222,w487),(1,w495),(1,w514),(1,w521),(1,w550)]
def F5s1 : LPoly := [(222,w611),(1,w629),(261,w630),(1,w689),(1,w707)]
def F5 : LPoly := (F5s0 ++ F5s1)
def F6s0 : LPoly := [(19,w29),(1,w36),(-1,w37),(16,w47),(1,w72),(1,w74),(1,w84),(1,w86),(1,w94),(1,w98),(1483,w106),(18,w107),(1,w113),(1,w118),(1,w124),(1174,w125),(1,w133),(-1,w134),(1,w143),(1,w145),(1,w155),(1,w157),(1,w173),(17,w186),(18,w215),(1,w217),(-1,w218),(17,w222),(-1,w233),(1,w234),(-1,w235),(17,w239),(1,w241),(1174,w245),(17,w246),(1,w253),(1072,w254),(-1,w256),(1,w260),(1,w273)]
def F6s1 : LPoly := [(17,w278),(1,w291),(1,w293),(-1,w298),(1,w299),(19,w301),(1320,w306),(1321,w309),(1,w314),(1,w321),(1,w323),(19,w332),(19,w339),(1320,w340),(16,w353),(1321,w354),(19,w361),(219611,w366),(19,w371),(1321,w378),(16,w379),(1320,w392),(19,w393),(19,w400),(1,w409),(1,w411),(1,w418),(1321,w423),(1320,w426),(19,w431),(1,w433),(-1,w434),(1,w439),(1,w441),(17,w454),(1,w459),(1,w472),(-1,w476),(1072,w478),(1,w479)]
def F6s2 : LPoly := [(17,w486),(1174,w487),(1,w492),(17,w495),(-1,w499),(1,w500),(-1,w501),(17,w514),(-1,w518),(1,w519),(18,w521),(17,w550),(1,w563),(1,w579),(1,w581),(1,w591),(1,w593),(-1,w602),(1,w603),(1174,w611),(1,w612),(1,w618),(1,w623),(18,w629),(1483,w630),(1,w638),(1,w642),(1,w650),(1,w652),(1,w662),(1,w664),(16,w689),(-1,w699),(1,w700),(19,w707)]
def F6 : LPoly := (F6s0 ++ (F6s1 ++ F6s2))
def F7s0 : LPoly := [(1,w8),(1,w19),(144,w29),(1,w31),(14,w36),(-13,w37),(1,w43),(105,w47),(1,w61),(15,w72),(15,w74),(14,w84),(13,w86),(15,w94),(1,w97),(15,w98),(1,w99),(5011,w106),(130,w107),(15,w113),(1,w114),(14,w118),(15,w124),(3726,w125),(14,w133),(-12,w134),(15,w143),(15,w145),(13,w155),(14,w157),(1,w163),(14,w173),(1,w178),(115,w186),(1,w198),(1,w209),(1,w211),(130,w215),(14,w217),(-14,w218)]
def F7s1 : LPoly := [(117,w222),(-15,w233),(14,w234),(-14,w235),(117,w239),(13,w241),(1,w243),(3726,w245),(117,w246),(1,w248),(13,w253),(3395,w254),(-14,w256),(14,w260),(1,w265),(1,w271),(14,w273),(1,w274),(117,w278),(1,w288),(14,w291),(15,w293),(-13,w298),(15,w299),(144,w301),(4313,w306),(4326,w309),(15,w314),(1,w315),(14,w321),(15,w323),(1,w330),(144,w332),(144,w339),(4313,w340),(1,w347),(1,w351),(105,w353),(4326,w354),(1,w356)]
def F7s2 : LPoly := [(144,w361),(1,w364),(1,w365),(376354,w366),(1,w367),(1,w368),(144,w371),(1,w376),(4326,w378),(105,w379),(1,w381),(1,w385),(4313,w392),(144,w393),(144,w400),(1,w402),(15,w409),(14,w411),(1,w417),(15,w418),(4326,w423),(4313,w426),(144,w431),(15,w433),(-13,w434),(15,w439),(14,w441),(1,w444),(117,w454),(1,w458),(14,w459),(1,w461),(1,w467),(14,w472),(-14,w476),(3395,w478),(13,w479),(1,w484),(117,w486),(3726,w487)]
def F7s3 : LPoly := [(1,w489),(13,w492),(117,w495),(-14,w499),(14,w500),(-15,w501),(117,w514),(-14,w518),(14,w519),(130,w521),(1,w525),(1,w527),(1,w538),(115,w550),(1,w558),(14,w563),(1,w573),(14,w579),(13,w581),(15,w591),(15,w593),(-12,w602),(14,w603),(3726,w611),(15,w612),(14,w618),(1,w622),(15,w623),(130,w629),(5011,w630),(1,w637),(15,w638),(1,w639),(15,w642),(13,w650),(14,w652),(15,w662),(15,w664),(1,w675),(105,w689)]
def F7s4 : LPoly := [(1,w693),(-13,w699),(14,w700),(1,w705),(144,w707),(1,w717),(1,w728)]
def F7 : LPoly := ((F7s0 ++ F7s1) ++ (F7s2 ++ (F7s3 ++ F7s4)))
def F8s0 : LPoly := [(14,w8),(1,w9),(-1,w11),(1,w13),(-1,w14),(-1,w17),(11,w19),(1,w22),(1,w25),(1,w27),(559,w29),(1,w30),(11,w31),(1,w35),(78,w36),(-66,w37),(1,w42),(11,w43),(364,w47),(-1,w48),(1,w52),(1,w56),(-1,w57),(11,w61),(-1,w66),(1,w69),(84,w72),(1,w73),(86,w74),(1,w75),(1,w81),(76,w84),(65,w86),(-1,w90),(1,w91),(84,w94),(12,w97),(86,w98),(13,w99),(1,w103)]
def F8s1 : LPoly := [(10341,w106),(485,w107),(-1,w108),(1,w109),(86,w113),(10,w114),(76,w118),(1,w122),(84,w124),(7316,w125),(-1,w126),(1,w128),(1,w132),(76,w133),(-56,w134),(-1,w135),(86,w143),(1,w144),(84,w145),(1,w146),(1,w148),(-1,w150),(65,w155),(76,w157),(1,w160),(10,w163),(1,w164),(1,w171),(78,w173),(1,w177),(12,w178),(1,w181),(1,w182),(399,w186),(1,w188),(1,w189),(1,w197),(12,w198),(-1,w205),(1,w206)]
def F8s2 : LPoly := [(12,w209),(12,w211),(1,w212),(1,w213),(485,w215),(76,w217),(-75,w218),(1,w221),(420,w222),(1,w224),(1,w230),(-85,w233),(76,w234),(-75,w235),(-1,w236),(419,w239),(-1,w240),(65,w241),(13,w243),(-1,w244),(7316,w245),(420,w246),(12,w248),(65,w253),(6734,w254),(-1,w255),(-75,w256),(76,w260),(1,w264),(12,w265),(-1,w269),(12,w271),(76,w273),(12,w274),(1,w277),(419,w278),(-1,w284),(1,w286),(14,w288),(1,w290)]
def F8s3 : LPoly := [(74,w291),(1,w292),(86,w293),(-66,w298),(86,w299),(560,w301),(-1,w305),(8650,w306),(8717,w309),(-1,w310),(86,w314),(11,w315),(-1,w317),(74,w321),(1,w322),(86,w323),(1,w324),(1,w326),(11,w330),(1,w331),(559,w332),(1,w337),(559,w339),(8650,w340),(-1,w341),(1,w343),(1,w346),(11,w347),(11,w351),(-1,w352),(364,w353),(8717,w354),(14,w356),(-1,w360),(559,w361),(14,w364),(11,w365),(433988,w366),(11,w367),(14,w368)]
def F8s4 : LPoly := [(559,w371),(-1,w372),(14,w376),(8717,w378),(364,w379),(-1,w380),(11,w381),(11,w385),(1,w386),(1,w389),(-1,w391),(8650,w392),(559,w393),(1,w395),(559,w400),(1,w401),(11,w402),(1,w406),(1,w408),(86,w409),(1,w410),(74,w411),(-1,w415),(11,w417),(86,w418),(-1,w422),(8717,w423),(8650,w426),(-1,w427),(560,w431),(86,w433),(-66,w434),(86,w439),(1,w440),(74,w441),(1,w442),(14,w444),(1,w446),(-1,w448),(419,w454)]
def F8s5 : LPoly := [(1,w455),(12,w458),(76,w459),(12,w461),(-1,w463),(12,w467),(1,w468),(76,w472),(-75,w476),(-1,w477),(6734,w478),(65,w479),(12,w484),(420,w486),(7316,w487),(-1,w488),(13,w489),(65,w492),(-1,w494),(419,w495),(-1,w498),(-75,w499),(76,w500),(-85,w501),(1,w505),(1,w512),(420,w514),(1,w515),(-75,w518),(76,w519),(485,w521),(1,w523),(1,w524),(12,w525),(12,w527),(1,w530),(-1,w531),(12,w538),(1,w539),(1,w547)]
def F8s6 : LPoly := [(1,w548),(399,w550),(1,w554),(1,w555),(12,w558),(1,w559),(78,w563),(1,w565),(1,w572),(10,w573),(1,w576),(76,w579),(65,w581),(-1,w586),(1,w588),(1,w590),(84,w591),(1,w592),(86,w593),(-1,w601),(-56,w602),(76,w603),(1,w604),(1,w608),(-1,w610),(7316,w611),(84,w612),(1,w614),(76,w618),(10,w622),(86,w623),(1,w627),(-1,w628),(485,w629),(10341,w630),(1,w633),(13,w637),(86,w638),(12,w639),(84,w642)]
def F8s7 : LPoly := [(1,w645),(-1,w646),(65,w650),(76,w652),(1,w655),(1,w661),(86,w662),(1,w663),(84,w664),(1,w667),(-1,w670),(11,w675),(-1,w679),(1,w680),(1,w684),(-1,w688),(364,w689),(11,w693),(1,w694),(-66,w699),(78,w700),(1,w701),(11,w705),(1,w706),(559,w707),(1,w709),(1,w711),(1,w714),(11,w717),(-1,w719),(-1,w722),(1,w723),(-1,w725),(1,w727),(14,w728)]
def F8 : LPoly := (((F8s0 ++ F8s1) ++ (F8s2 ++ F8s3)) ++ ((F8s4 ++ F8s5) ++ (F8s6 ++ F8s7)))
def F9s0 : LPoly := [(72,w8),(10,w9),(-1,w10),(-9,w11),(9,w13),(-8,w14),(-8,w17),(46,w19),(10,w22),(-1,w23),(9,w25),(9,w27),(1,w28),(1188,w29),(9,w30),(46,w31),(1,w33),(9,w35),(220,w36),(-165,w37),(-1,w38),(1,w39),(10,w42),(46,w43),(1,w44),(715,w47),(-8,w48),(10,w52),(1,w54),(9,w56),(-8,w57),(1,w59),(46,w61),(1,w64),(1,w65),(-9,w66),(1,w67),(10,w69),(1,w70),(220,w72)]
def F9s1 : LPoly := [(9,w73),(238,w74),(9,w75),(1,w76),(1,w77),(1,w78),(1,w80),(9,w81),(1,w83),(204,w84),(1,w85),(158,w86),(1,w87),(1,w89),(-7,w90),(10,w91),(220,w94),(1,w96),(55,w97),(238,w98),(63,w99),(10,w103),(1,w105),(12915,w106),(1003,w107),(-8,w108),(10,w109),(1,w111),(238,w113),(38,w114),(1,w115),(1,w117),(205,w118),(9,w122),(220,w124),(8853,w125),(-7,w126),(9,w128),(1,w129),(10,w132)]
def F9s2 : LPoly := [(205,w133),(-128,w134),(-8,w135),(1,w137),(1,w138),(1,w139),(1,w140),(238,w143),(9,w144),(220,w145),(9,w146),(1,w147),(10,w148),(1,w149),(-8,w150),(1,w152),(1,w154),(158,w155),(1,w156),(204,w157),(1,w158),(9,w160),(1,w162),(38,w163),(9,w164),(8,w171),(-1,w172),(220,w173),(1,w174),(9,w177),(53,w178),(9,w181),(8,w182),(-1,w185),(763,w186),(1,w187),(8,w188),(9,w189),(-1,w191),(1,w193)]
def F9s3 : LPoly := [(8,w197),(53,w198),(-10,w205),(9,w206),(-1,w207),(1,w208),(53,w209),(53,w211),(9,w212),(9,w213),(1003,w215),(205,w217),(-194,w218),(9,w221),(843,w222),(9,w224),(1,w225),(1,w228),(-1,w229),(9,w230),(-229,w233),(204,w234),(-193,w235),(-10,w236),(-1,w238),(834,w239),(-9,w240),(158,w241),(63,w243),(-10,w244),(8853,w245),(843,w246),(1,w247),(53,w248),(1,w251),(158,w253),(8294,w254),(-9,w255),(-193,w256),(204,w260)]
def F9s4 : LPoly := [(1,w261),(9,w264),(55,w265),(-1,w267),(1,w268),(-9,w269),(53,w271),(205,w273),(53,w274),(9,w277),(834,w278),(1,w280),(1,w283),(-9,w284),(10,w286),(72,w288),(10,w290),(186,w291),(9,w292),(241,w293),(1,w294),(1,w296),(1,w297),(-165,w298),(241,w299),(1197,w301),(-8,w305),(10582,w306),(10758,w309),(-8,w310),(241,w314),(46,w315),(-8,w317),(1,w320),(186,w321),(10,w322),(241,w323),(9,w324),(10,w326),(1,w328)]
def F9s5 : LPoly := [(1,w329),(46,w330),(10,w331),(1189,w332),(1,w334),(10,w337),(1,w338),(1188,w339),(10582,w340),(-8,w341),(10,w343),(1,w344),(10,w346),(46,w347),(1,w348),(46,w351),(-9,w352),(715,w353),(10758,w354),(1,w355),(72,w356),(-9,w360),(1189,w361),(1,w363),(72,w364),(46,w365),(326130,w366),(46,w367),(72,w368),(1,w369),(1189,w371),(-9,w372),(72,w376),(1,w377),(10758,w378),(715,w379),(-9,w380),(46,w381),(1,w384),(46,w385)]
def F9s6 : LPoly := [(10,w386),(1,w388),(10,w389),(-8,w391),(10582,w392),(1188,w393),(1,w394),(10,w395),(1,w398),(1189,w400),(10,w401),(46,w402),(1,w403),(1,w404),(10,w406),(9,w408),(241,w409),(10,w410),(186,w411),(1,w412),(-8,w415),(46,w417),(241,w418),(-8,w422),(10758,w423),(10582,w426),(-8,w427),(1197,w431),(241,w433),(-165,w434),(1,w435),(1,w436),(1,w438),(241,w439),(9,w440),(186,w441),(10,w442),(72,w444),(10,w446),(-9,w448)]
def F9s7 : LPoly := [(1,w449),(1,w452),(834,w454),(9,w455),(53,w458),(205,w459),(53,w461),(-9,w463),(1,w464),(-1,w465),(55,w467),(9,w468),(1,w471),(204,w472),(-193,w476),(-9,w477),(8294,w478),(158,w479),(1,w481),(53,w484),(1,w485),(843,w486),(8853,w487),(-10,w488),(63,w489),(158,w492),(-9,w494),(834,w495),(-1,w496),(-10,w498),(-193,w499),(204,w500),(-229,w501),(9,w505),(-1,w506),(1,w508),(1,w511),(9,w512),(843,w514),(9,w515)]
def F9s8 : LPoly := [(-194,w518),(205,w519),(1003,w521),(9,w523),(9,w524),(53,w525),(53,w527),(1,w528),(-1,w529),(9,w530),(-10,w531),(53,w538),(8,w539),(1,w543),(-1,w545),(9,w547),(8,w548),(1,w549),(763,w550),(-1,w551),(8,w554),(9,w555),(53,w558),(9,w559),(1,w562),(220,w563),(-1,w564),(8,w565),(9,w572),(38,w573),(1,w574),(9,w576),(1,w578),(204,w579),(1,w580),(158,w581),(1,w582),(1,w584),(-8,w586),(1,w587)]
def F9s9 : LPoly := [(10,w588),(1,w589),(9,w590),(220,w591),(9,w592),(238,w593),(1,w596),(1,w597),(1,w598),(1,w599),(-8,w601),(-128,w602),(205,w603),(10,w604),(1,w607),(9,w608),(-7,w610),(8853,w611),(220,w612),(9,w614),(205,w618),(1,w619),(1,w621),(38,w622),(238,w623),(1,w625),(10,w627),(-8,w628),(1003,w629),(12915,w630),(1,w631),(10,w633),(63,w637),(238,w638),(55,w639),(1,w640),(220,w642),(10,w645),(-7,w646),(1,w647)]
def F9s10 : LPoly := [(1,w649),(158,w650),(1,w651),(204,w652),(1,w653),(9,w655),(1,w656),(1,w658),(1,w659),(1,w660),(9,w661),(238,w662),(9,w663),(220,w664),(1,w666),(10,w667),(1,w669),(-9,w670),(1,w671),(1,w672),(46,w675),(1,w677),(-8,w679),(9,w680),(1,w682),(10,w684),(-8,w688),(715,w689),(1,w692),(46,w693),(10,w694),(1,w697),(-1,w698),(-165,w699),(220,w700),(9,w701),(1,w703),(46,w705),(9,w706),(1188,w707)]
def F9s11 : LPoly := [(1,w708),(9,w709),(9,w711),(-1,w713),(10,w714),(46,w717),(-8,w719),(-8,w722),(9,w723),(-9,w725),(-1,w726),(10,w727),(72,w728)]
def F9 : LPoly := (((F9s0 ++ (F9s1 ++ F9s2)) ++ (F9s3 ++ (F9s4 ++ F9s5))) ++ ((F9s6 ++ (F9s7 ++ F9s8)) ++ (F9s9 ++ (F9s10 ++ F9s11))))
def F10s0 : LPoly := [(1,w2),(1,w4),(1,w5),(1,w6),(1,w7),(168,w8),(34,w9),(-6,w10),(-29,w11),(1,w12),(29,w13),(-22,w14),(1,w15),(-22,w17),(91,w19),(1,w20),(33,w22),(-6,w23),(28,w25),(27,w27),(9,w28),(1375,w29),(29,w30),(92,w31),(1,w32),(7,w33),(27,w35),(330,w36),(-210,w37),(-6,w38),(5,w39),(33,w42),(92,w43),(6,w44),(1,w46),(792,w47),(-22,w48),(1,w51),(34,w52),(1,w53)]
def F10s1 : LPoly := [(6,w54),(1,w55),(28,w56),(-22,w57),(6,w59),(91,w61),(1,w63),(5,w64),(6,w65),(-28,w66),(6,w67),(1,w68),(34,w69),(8,w70),(-1,w71),(278,w72),(28,w73),(333,w74),(28,w75),(6,w76),(6,w77),(5,w78),(-1,w79),(6,w80),(28,w81),(5,w83),(287,w84),(6,w85),(197,w86),(4,w87),(6,w89),(-17,w90),(32,w91),(278,w94),(7,w96),(120,w97),(333,w98),(142,w99),(1,w100),(-1,w102)]
def F10s2 : LPoly := [(32,w103),(1,w104),(7,w105),(9383,w106),(1149,w107),(-23,w108),(32,w109),(1,w110),(8,w111),(1,w112),(333,w113),(69,w114),(6,w115),(7,w117),(294,w118),(1,w119),(28,w122),(-1,w123),(278,w124),(6385,w125),(-17,w126),(28,w128),(6,w129),(1,w131),(32,w132),(294,w133),(-147,w134),(-23,w135),(6,w137),(5,w138),(7,w139),(6,w140),(1,w141),(-1,w142),(333,w143),(28,w144),(278,w145),(28,w146),(6,w147),(34,w148)]
def F10s3 : LPoly := [(6,w149),(-23,w150),(6,w152),(6,w154),(197,w155),(5,w156),(287,w157),(5,w158),(1,w159),(28,w160),(6,w162),(69,w163),(28,w164),(1,w166),(1,w167),(1,w168),(1,w169),(22,w171),(-6,w172),(330,w173),(7,w174),(1,w176),(29,w177),(108,w178),(28,w181),(22,w182),(-6,w185),(803,w186),(7,w187),(22,w188),(29,w189),(-6,w191),(1,w192),(7,w193),(1,w194),(1,w195),(1,w196),(22,w197),(108,w198),(1,w199)]
def F10s4 : LPoly := [(1,w200),(1,w202),(1,w204),(-33,w205),(28,w206),(-6,w207),(6,w208),(108,w209),(108,w211),(28,w212),(28,w213),(-1,w214),(1149,w215),(294,w217),(-250,w218),(-1,w219),(28,w221),(940,w222),(-1,w223),(28,w224),(6,w225),(-1,w226),(1,w227),(7,w228),(-6,w229),(28,w230),(-1,w231),(1,w232),(-305,w233),(287,w234),(-244,w235),(-34,w236),(-6,w238),(911,w239),(-26,w240),(197,w241),(142,w243),(-33,w244),(6385,w245),(940,w246)]
def F10s5 : LPoly := [(7,w247),(108,w248),(8,w251),(-1,w252),(197,w253),(6072,w254),(-28,w255),(-244,w256),(1,w259),(287,w260),(7,w261),(28,w264),(120,w265),(-1,w266),(-6,w267),(6,w268),(-26,w269),(106,w271),(294,w273),(108,w274),(28,w277),(911,w278),(-1,w279),(6,w280),(1,w282),(7,w283),(-29,w284),(33,w286),(1,w287),(169,w288),(-1,w289),(33,w290),(233,w291),(27,w292),(352,w293),(6,w294),(6,w296),(7,w297),(-210,w298),(352,w299)]
def F10s6 : LPoly := [(1401,w301),(-1,w303),(1,w304),(-22,w305),(7613,w306),(1,w307),(1,w308),(7867,w309),(-22,w310),(1,w311),(-1,w312),(352,w314),(92,w315),(-1,w316),(-22,w317),(1,w319),(5,w320),(233,w321),(33,w322),(352,w323),(27,w324),(-1,w325),(33,w326),(6,w328),(7,w329),(92,w330),(34,w331),(1379,w332),(9,w334),(-1,w335),(1,w336),(33,w337),(6,w338),(1375,w339),(7613,w340),(-22,w341),(1,w342),(33,w343),(7,w344),(34,w346)]
def F10s7 : LPoly := [(91,w347),(6,w348),(-1,w350),(92,w351),(-29,w352),(792,w353),(7867,w354),(9,w355),(169,w356),(-1,w358),(-29,w360),(1379,w361),(7,w363),(168,w364),(91,w365),(151087,w366),(91,w367),(168,w368),(7,w369),(1379,w371),(-29,w372),(-1,w374),(169,w376),(9,w377),(7867,w378),(792,w379),(-29,w380),(92,w381),(-1,w382),(6,w384),(91,w385),(34,w386),(7,w388),(33,w389),(1,w390),(-22,w391),(7613,w392),(1375,w393),(6,w394),(33,w395)]
def F10s8 : LPoly := [(1,w396),(-1,w397),(9,w398),(1379,w400),(34,w401),(92,w402),(7,w403),(6,w404),(33,w406),(-1,w407),(27,w408),(352,w409),(33,w410),(233,w411),(5,w412),(1,w413),(-22,w415),(-1,w416),(92,w417),(352,w418),(-1,w420),(1,w421),(-22,w422),(7867,w423),(1,w424),(1,w425),(7613,w426),(-22,w427),(1,w428),(-1,w429),(1401,w431),(352,w433),(-210,w434),(7,w435),(6,w436),(6,w438),(352,w439),(27,w440),(233,w441),(33,w442)]
def F10s9 : LPoly := [(-1,w443),(169,w444),(1,w445),(33,w446),(-29,w448),(7,w449),(1,w450),(6,w452),(-1,w453),(911,w454),(28,w455),(108,w458),(294,w459),(106,w461),(-26,w463),(6,w464),(-6,w465),(-1,w466),(120,w467),(28,w468),(7,w471),(287,w472),(1,w473),(-244,w476),(-28,w477),(6072,w478),(197,w479),(-1,w480),(8,w481),(108,w484),(7,w485),(940,w486),(6385,w487),(-33,w488),(142,w489),(197,w492),(-26,w494),(911,w495),(-6,w496),(-34,w498)]
def F10s10 : LPoly := [(-244,w499),(287,w500),(-305,w501),(1,w502),(-1,w503),(28,w505),(-6,w506),(7,w508),(1,w509),(-1,w510),(6,w511),(28,w512),(-1,w513),(940,w514),(28,w515),(-1,w517),(-250,w518),(294,w519),(1149,w521),(-1,w522),(28,w523),(28,w524),(108,w525),(108,w527),(6,w528),(-6,w529),(28,w530),(-33,w531),(1,w532),(1,w534),(1,w536),(1,w537),(108,w538),(22,w539),(1,w540),(1,w541),(1,w542),(7,w543),(1,w544),(-6,w545)]
def F10s11 : LPoly := [(29,w547),(22,w548),(7,w549),(803,w550),(-6,w551),(22,w554),(28,w555),(108,w558),(29,w559),(1,w560),(7,w562),(330,w563),(-6,w564),(22,w565),(1,w567),(1,w568),(1,w569),(1,w570),(28,w572),(69,w573),(6,w574),(28,w576),(1,w577),(5,w578),(287,w579),(5,w580),(197,w581),(6,w582),(6,w584),(-23,w586),(6,w587),(34,w588),(6,w589),(28,w590),(278,w591),(28,w592),(333,w593),(-1,w594),(1,w595),(6,w596)]
def F10s12 : LPoly := [(7,w597),(5,w598),(6,w599),(-23,w601),(-147,w602),(294,w603),(32,w604),(1,w605),(6,w607),(28,w608),(-17,w610),(6385,w611),(278,w612),(-1,w613),(28,w614),(1,w617),(294,w618),(7,w619),(6,w621),(69,w622),(333,w623),(1,w624),(8,w625),(1,w626),(32,w627),(-23,w628),(1149,w629),(9383,w630),(7,w631),(1,w632),(32,w633),(-1,w634),(1,w636),(142,w637),(333,w638),(120,w639),(7,w640),(278,w642),(32,w645),(-17,w646)]
def F10s13 : LPoly := [(6,w647),(4,w649),(197,w650),(6,w651),(287,w652),(5,w653),(28,w655),(6,w656),(-1,w657),(5,w658),(6,w659),(6,w660),(28,w661),(333,w662),(28,w663),(278,w664),(-1,w665),(8,w666),(34,w667),(1,w668),(6,w669),(-28,w670),(6,w671),(5,w672),(1,w673),(91,w675),(6,w677),(-22,w679),(28,w680),(1,w681),(6,w682),(1,w683),(34,w684),(1,w685),(-22,w688),(792,w689),(1,w690),(6,w692),(92,w693),(33,w694)]
def F10s14 : LPoly := [(5,w697),(-6,w698),(-210,w699),(330,w700),(27,w701),(7,w703),(1,w704),(92,w705),(29,w706),(1375,w707),(9,w708),(27,w709),(28,w711),(-6,w713),(33,w714),(1,w716),(91,w717),(-22,w719),(1,w721),(-22,w722),(29,w723),(1,w724),(-29,w725),(-6,w726),(34,w727),(168,w728),(1,w729),(1,w730),(1,w731),(1,w732),(1,w734)]
def F10 : LPoly := (((F10s0 ++ (F10s1 ++ F10s2)) ++ ((F10s3 ++ F10s4) ++ (F10s5 ++ F10s6))) ++ (((F10s7 ++ F10s8) ++ (F10s9 ++ F10s10)) ++ ((F10s11 ++ F10s12) ++ (F10s13 ++ F10s14))))
def F11s0 : LPoly := [(5,w2),(1,w3),(4,w4),(4,w5),(5,w6),(5,w7),(178,w8),(48,w9),(-11,w10),(-40,w11),(5,w12),(40,w13),(-25,w14),(5,w15),(1,w16),(-25,w17),(86,w19),(5,w20),(42,w22),(-10,w23),(-1,w24),(35,w25),(-1,w26),(31,w27),(25,w28),(820,w29),(40,w30),(91,w31),(4,w32),(16,w33),(1,w34),(31,w35),(252,w36),(-126,w37),(-10,w38),(7,w39),(42,w42),(91,w43),(12,w44),(5,w46)]
def F11s1 : LPoly := [(462,w47),(-24,w48),(1,w49),(-1,w50),(4,w51),(48,w52),(4,w53),(12,w54),(5,w55),(35,w56),(-24,w57),(1,w58),(12,w59),(86,w61),(1,w62),(5,w63),(5,w64),(10,w65),(-35,w66),(10,w67),(5,w68),(46,w69),(20,w70),(-4,w71),(162,w72),(36,w73),(231,w74),(37,w75),(12,w76),(10,w77),(9,w78),(-4,w79),(12,w80),(37,w81),(1,w82),(5,w83),(208,w84),(10,w85),(125,w86),(5,w87)]
def F11s2 : LPoly := [(1,w88),(12,w89),(-17,w90),(37,w91),(1,w93),(162,w94),(1,w95),(16,w96),(126,w97),(231,w98),(152,w99),(5,w100),(1,w101),(-5,w102),(37,w103),(5,w104),(16,w105),(3662,w106),(690,w107),(-28,w108),(37,w109),(5,w110),(21,w111),(5,w112),(231,w113),(61,w114),(12,w115),(1,w116),(15,w117),(223,w118),(5,w119),(1,w120),(1,w121),(36,w122),(-4,w123),(162,w124),(2544,w125),(-17,w126),(1,w127),(36,w128)]
def F11s3 : LPoly := [(12,w129),(5,w131),(37,w132),(223,w133),(-76,w134),(-28,w135),(1,w136),(10,w137),(5,w138),(16,w139),(10,w140),(5,w141),(-4,w142),(231,w143),(37,w144),(162,w145),(36,w146),(12,w147),(46,w148),(10,w149),(-28,w150),(1,w151),(12,w152),(1,w153),(10,w154),(125,w155),(5,w156),(208,w157),(9,w158),(5,w159),(37,w160),(1,w161),(12,w162),(61,w163),(35,w164),(1,w165),(4,w166),(4,w167),(4,w168),(4,w169)]
def F11s4 : LPoly := [(-1,w170),(26,w171),(-10,w172),(252,w173),(15,w174),(4,w176),(40,w177),(104,w178),(1,w179),(-1,w180),(35,w181),(26,w182),(1,w183),(-1,w184),(-10,w185),(435,w186),(15,w187),(26,w188),(40,w189),(1,w190),(-11,w191),(4,w192),(15,w193),(4,w194),(4,w195),(4,w196),(26,w197),(104,w198),(4,w199),(4,w200),(-1,w201),(5,w202),(-1,w203),(5,w204),(-42,w205),(36,w206),(-10,w207),(12,w208),(104,w209),(-1,w210)]
def F11s5 : LPoly := [(104,w211),(37,w212),(37,w213),(-5,w214),(690,w215),(-1,w216),(223,w217),(-148,w218),(-5,w219),(37,w221),(543,w222),(-4,w223),(36,w224),(12,w225),(-4,w226),(5,w227),(16,w228),(-10,w229),(36,w230),(-5,w231),(5,w232),(-193,w233),(208,w234),(-137,w235),(-46,w236),(-10,w238),(502,w239),(-28,w240),(125,w241),(152,w243),(-42,w244),(2544,w245),(543,w246),(16,w247),(104,w248),(1,w249),(20,w251),(-5,w252),(125,w253),(2409,w254)]
def F11s6 : LPoly := [(-35,w255),(-137,w256),(1,w257),(5,w259),(208,w260),(16,w261),(1,w262),(1,w263),(36,w264),(126,w265),(-4,w266),(-10,w267),(12,w268),(-28,w269),(-1,w270),(94,w271),(-1,w272),(223,w273),(104,w274),(1,w275),(37,w277),(502,w278),(-4,w279),(12,w280),(1,w281),(5,w282),(15,w283),(-40,w284),(1,w285),(44,w286),(5,w287),(183,w288),(-4,w289),(42,w290),(144,w291),(31,w292),(265,w293),(12,w294),(1,w295),(12,w296)]
def F11s7 : LPoly := [(15,w297),(-126,w298),(265,w299),(847,w301),(1,w302),(-5,w303),(5,w304),(-25,w305),(2971,w306),(5,w307),(5,w308),(3175,w309),(-25,w310),(5,w311),(-5,w312),(265,w314),(91,w315),(-4,w316),(-24,w317),(1,w318),(5,w319),(7,w320),(144,w321),(42,w322),(265,w323),(31,w324),(-3,w325),(44,w326),(1,w327),(12,w328),(16,w329),(91,w330),(48,w331),(822,w332),(24,w334),(-5,w335),(5,w336),(44,w337),(12,w338),(820,w339)]
def F11s8 : LPoly := [(2971,w340),(-24,w341),(5,w342),(44,w343),(16,w344),(48,w346),(86,w347),(12,w348),(-5,w350),(91,w351),(-40,w352),(462,w353),(3175,w354),(25,w355),(183,w356),(-7,w358),(-40,w360),(822,w361),(16,w363),(178,w364),(86,w365),(39228,w366),(86,w367),(178,w368),(16,w369),(822,w371),(-40,w372),(-7,w374),(183,w376),(25,w377),(3175,w378),(462,w379),(-40,w380),(91,w381),(-5,w382),(12,w384),(86,w385),(48,w386),(16,w388),(44,w389)]
def F11s9 : LPoly := [(5,w390),(-24,w391),(2971,w392),(820,w393),(12,w394),(44,w395),(5,w396),(-5,w397),(24,w398),(822,w400),(48,w401),(91,w402),(16,w403),(12,w404),(1,w405),(44,w406),(-3,w407),(31,w408),(265,w409),(42,w410),(144,w411),(7,w412),(5,w413),(1,w414),(-24,w415),(-4,w416),(91,w417),(265,w418),(-5,w420),(5,w421),(-25,w422),(3175,w423),(5,w424),(5,w425),(2971,w426),(-25,w427),(5,w428),(-5,w429),(1,w430),(847,w431)]
def F11s10 : LPoly := [(265,w433),(-126,w434),(15,w435),(12,w436),(1,w437),(12,w438),(265,w439),(31,w440),(144,w441),(42,w442),(-4,w443),(183,w444),(5,w445),(44,w446),(1,w447),(-40,w448),(15,w449),(5,w450),(1,w451),(12,w452),(-4,w453),(502,w454),(37,w455),(1,w457),(104,w458),(223,w459),(-1,w460),(94,w461),(-1,w462),(-28,w463),(12,w464),(-10,w465),(-4,w466),(126,w467),(36,w468),(1,w469),(1,w470),(16,w471),(208,w472),(5,w473)]
def F11s11 : LPoly := [(1,w475),(-137,w476),(-35,w477),(2409,w478),(125,w479),(-5,w480),(20,w481),(1,w483),(104,w484),(16,w485),(543,w486),(2544,w487),(-42,w488),(152,w489),(125,w492),(-28,w494),(502,w495),(-10,w496),(-46,w498),(-137,w499),(208,w500),(-193,w501),(5,w502),(-5,w503),(36,w505),(-10,w506),(16,w508),(5,w509),(-4,w510),(12,w511),(36,w512),(-4,w513),(543,w514),(37,w515),(-5,w517),(-148,w518),(223,w519),(-1,w520),(690,w521),(-5,w522)]
def F11s12 : LPoly := [(37,w523),(37,w524),(104,w525),(-1,w526),(104,w527),(12,w528),(-10,w529),(36,w530),(-42,w531),(5,w532),(-1,w533),(5,w534),(-1,w535),(4,w536),(4,w537),(104,w538),(26,w539),(4,w540),(4,w541),(4,w542),(15,w543),(4,w544),(-11,w545),(1,w546),(40,w547),(26,w548),(15,w549),(435,w550),(-10,w551),(-1,w552),(1,w553),(26,w554),(35,w555),(-1,w556),(1,w557),(104,w558),(40,w559),(4,w560),(15,w562),(252,w563)]
def F11s13 : LPoly := [(-10,w564),(26,w565),(-1,w566),(4,w567),(4,w568),(4,w569),(4,w570),(1,w571),(35,w572),(61,w573),(12,w574),(1,w575),(37,w576),(5,w577),(9,w578),(208,w579),(5,w580),(125,w581),(10,w582),(1,w583),(12,w584),(1,w585),(-28,w586),(10,w587),(46,w588),(12,w589),(36,w590),(162,w591),(37,w592),(231,w593),(-4,w594),(5,w595),(10,w596),(16,w597),(5,w598),(10,w599),(1,w600),(-28,w601),(-76,w602),(223,w603)]
def F11s14 : LPoly := [(37,w604),(5,w605),(12,w607),(36,w608),(1,w609),(-17,w610),(2544,w611),(162,w612),(-4,w613),(36,w614),(1,w615),(1,w616),(5,w617),(223,w618),(15,w619),(1,w620),(12,w621),(61,w622),(231,w623),(5,w624),(21,w625),(5,w626),(37,w627),(-28,w628),(690,w629),(3662,w630),(16,w631),(5,w632),(37,w633),(-5,w634),(1,w635),(5,w636),(152,w637),(231,w638),(126,w639),(16,w640),(1,w641),(162,w642),(1,w643),(37,w645)]
def F11s15 : LPoly := [(-17,w646),(12,w647),(1,w648),(5,w649),(125,w650),(10,w651),(208,w652),(5,w653),(1,w654),(37,w655),(12,w656),(-4,w657),(9,w658),(10,w659),(12,w660),(37,w661),(231,w662),(36,w663),(162,w664),(-4,w665),(20,w666),(46,w667),(5,w668),(10,w669),(-35,w670),(10,w671),(5,w672),(5,w673),(1,w674),(86,w675),(12,w677),(1,w678),(-24,w679),(35,w680),(5,w681),(12,w682),(4,w683),(48,w684),(4,w685),(-1,w686)]
def F11s16 : LPoly := [(1,w687),(-24,w688),(462,w689),(5,w690),(12,w692),(91,w693),(42,w694),(7,w697),(-10,w698),(-126,w699),(252,w700),(31,w701),(1,w702),(16,w703),(4,w704),(91,w705),(40,w706),(820,w707),(25,w708),(31,w709),(-1,w710),(35,w711),(-1,w712),(-10,w713),(42,w714),(5,w716),(86,w717),(-25,w719),(1,w720),(5,w721),(-25,w722),(40,w723),(5,w724),(-40,w725),(-11,w726),(48,w727),(178,w728),(5,w729),(5,w730),(4,w731)]
def F11s17 : LPoly := [(4,w732),(1,w733),(5,w734)]
def F11 : LPoly := ((((F11s0 ++ F11s1) ++ (F11s2 ++ F11s3)) ++ ((F11s4 ++ F11s5) ++ (F11s6 ++ (F11s7 ++ F11s8)))) ++ (((F11s9 ++ F11s10) ++ (F11s11 ++ F11s12)) ++ ((F11s13 ++ F11s14) ++ (F11s15 ++ (F11s16 ++ F11s17)))))
def F12s0 : LPoly := [(1,w0),(1,w1),(5,w2),(2,w3),(4,w4),(4,w5),(6,w6),(6,w7),(77,w8),(29,w9),(-6,w10),(-21,w11),(6,w12),(22,w13),(-11,w14),(5,w15),(2,w16),(-11,w17),(1,w18),(34,w19),(5,w20),(1,w21),(20,w22),(-4,w23),(-2,w24),(15,w25),(-1,w26),(14,w27),(23,w28),(219,w29),(22,w30),(41,w31),(4,w32),(13,w33),(4,w34),(14,w35),(84,w36),(-28,w37),(-4,w38),(3,w39)]
def F12s1 : LPoly := [(1,w40),(1,w41),(20,w42),(41,w43),(10,w44),(5,w46),(120,w47),(-9,w48),(2,w49),(-1,w50),(3,w51),(29,w52),(4,w53),(10,w54),(6,w55),(15,w56),(-9,w57),(2,w58),(10,w59),(1,w60),(34,w61),(1,w62),(5,w63),(1,w64),(6,w65),(-15,w66),(6,w67),(7,w68),(24,w69),(17,w70),(-4,w71),(37,w72),(19,w73),(73,w74),(21,w75),(9,w76),(6,w77),(7,w78),(-3,w79),(10,w80)]
def F12s2 : LPoly := [(21,w81),(1,w82),(1,w83),(68,w84),(6,w85),(37,w86),(2,w87),(1,w88),(10,w89),(-6,w90),(14,w91),(1,w92),(1,w93),(37,w94),(1,w95),(14,w96),(56,w97),(73,w98),(71,w99),(5,w100),(4,w101),(-7,w102),(14,w103),(7,w104),(13,w105),(658,w106),(187,w107),(-12,w108),(14,w109),(7,w110),(20,w111),(5,w112),(73,w113),(23,w114),(9,w115),(2,w116),(10,w117),(81,w118),(7,w119),(3,w120)]
def F12s3 : LPoly := [(1,w121),(19,w122),(-3,w123),(37,w124),(476,w125),(-6,w126),(1,w127),(19,w128),(9,w129),(1,w130),(7,w131),(14,w132),(81,w133),(-12,w134),(-12,w135),(1,w136),(6,w137),(1,w138),(14,w139),(6,w140),(7,w141),(-4,w142),(73,w143),(21,w144),(37,w145),(19,w146),(9,w147),(24,w148),(6,w149),(-12,w150),(2,w151),(10,w152),(2,w153),(6,w154),(37,w155),(1,w156),(68,w157),(7,w158),(5,w159),(21,w160)]
def F12s4 : LPoly := [(1,w161),(10,w162),(23,w163),(15,w164),(3,w165),(4,w166),(5,w167),(3,w168),(5,w169),(-1,w170),(13,w171),(-4,w172),(84,w173),(11,w174),(1,w175),(4,w176),(22,w177),(42,w178),(3,w179),(-1,w180),(15,w181),(13,w182),(3,w183),(-2,w184),(-4,w185),(101,w186),(11,w187),(13,w188),(22,w189),(3,w190),(-6,w191),(5,w192),(11,w193),(4,w194),(5,w195),(4,w196),(13,w197),(42,w198),(5,w199),(5,w200)]
def F12s5 : LPoly := [(-2,w201),(7,w202),(-2,w203),(7,w204),(-20,w205),(19,w206),(-6,w207),(10,w208),(43,w209),(-2,w210),(43,w211),(21,w212),(21,w213),(-5,w214),(187,w215),(-2,w216),(81,w217),(-33,w218),(-7,w219),(-1,w220),(21,w221),(139,w222),(-4,w223),(19,w224),(10,w225),(-4,w226),(7,w227),(13,w228),(-6,w229),(19,w230),(-5,w231),(7,w232),(-49,w233),(68,w234),(-25,w235),(-20,w236),(-1,w237),(-6,w238),(113,w239),(-10,w240)]
def F12s6 : LPoly := [(37,w241),(-1,w242),(71,w243),(-20,w244),(476,w245),(139,w246),(14,w247),(43,w248),(3,w249),(17,w251),(-5,w252),(37,w253),(430,w254),(-15,w255),(-25,w256),(1,w257),(7,w259),(68,w260),(14,w261),(2,w262),(4,w263),(19,w264),(56,w265),(-3,w266),(-6,w267),(10,w268),(-10,w269),(-2,w270),(30,w271),(-2,w272),(81,w273),(43,w274),(2,w275),(-1,w276),(21,w277),(113,w278),(-3,w279),(10,w280),(2,w281),(7,w282)]
def F12s7 : LPoly := [(10,w283),(-21,w284),(2,w285),(24,w286),(6,w287),(82,w288),(-5,w289),(20,w290),(40,w291),(14,w292),(92,w293),(10,w294),(2,w295),(10,w296),(9,w297),(-28,w298),(92,w299),(1,w300),(231,w301),(4,w302),(-6,w303),(5,w304),(-11,w305),(529,w306),(5,w307),(6,w308),(610,w309),(-11,w310),(6,w311),(-7,w312),(1,w313),(92,w314),(41,w315),(-5,w316),(-9,w317),(2,w318),(6,w319),(3,w320),(40,w321),(20,w322)]
def F12s8 : LPoly := [(92,w323),(14,w324),(-3,w325),(24,w326),(2,w327),(10,w328),(13,w329),(41,w330),(29,w331),(217,w332),(1,w333),(20,w334),(-7,w335),(5,w336),(24,w337),(10,w338),(219,w339),(529,w340),(-9,w341),(5,w342),(24,w343),(13,w344),(1,w345),(29,w346),(34,w347),(10,w348),(-6,w350),(41,w351),(-21,w352),(120,w353),(610,w354),(23,w355),(82,w356),(-13,w358),(1,w359),(-21,w360),(217,w361),(1,w362),(13,w363),(77,w364)]
def F12s9 : LPoly := [(34,w365),(4784,w366),(34,w367),(77,w368),(13,w369),(1,w370),(217,w371),(-21,w372),(1,w373),(-13,w374),(82,w376),(23,w377),(610,w378),(120,w379),(-21,w380),(41,w381),(-6,w382),(10,w384),(34,w385),(29,w386),(1,w387),(13,w388),(24,w389),(5,w390),(-9,w391),(529,w392),(219,w393),(10,w394),(24,w395),(5,w396),(-7,w397),(20,w398),(1,w399),(217,w400),(29,w401),(41,w402),(13,w403),(10,w404),(2,w405),(24,w406)]
def F12s10 : LPoly := [(-3,w407),(14,w408),(92,w409),(20,w410),(40,w411),(3,w412),(6,w413),(2,w414),(-9,w415),(-5,w416),(41,w417),(92,w418),(1,w419),(-7,w420),(6,w421),(-11,w422),(610,w423),(6,w424),(5,w425),(529,w426),(-11,w427),(5,w428),(-6,w429),(4,w430),(231,w431),(1,w432),(92,w433),(-28,w434),(9,w435),(10,w436),(2,w437),(10,w438),(92,w439),(14,w440),(40,w441),(20,w442),(-5,w443),(82,w444),(6,w445),(24,w446)]
def F12s11 : LPoly := [(2,w447),(-21,w448),(10,w449),(7,w450),(2,w451),(10,w452),(-3,w453),(113,w454),(21,w455),(-1,w456),(2,w457),(43,w458),(81,w459),(-2,w460),(30,w461),(-2,w462),(-10,w463),(10,w464),(-6,w465),(-3,w466),(56,w467),(19,w468),(4,w469),(2,w470),(14,w471),(68,w472),(7,w473),(1,w475),(-25,w476),(-15,w477),(430,w478),(37,w479),(-5,w480),(17,w481),(3,w483),(43,w484),(14,w485),(139,w486),(476,w487),(-20,w488)]
def F12s12 : LPoly := [(71,w489),(-1,w490),(37,w492),(-10,w494),(113,w495),(-6,w496),(-1,w497),(-20,w498),(-25,w499),(68,w500),(-49,w501),(7,w502),(-5,w503),(19,w505),(-6,w506),(13,w508),(7,w509),(-4,w510),(10,w511),(19,w512),(-4,w513),(139,w514),(21,w515),(-1,w516),(-7,w517),(-33,w518),(81,w519),(-2,w520),(187,w521),(-5,w522),(21,w523),(21,w524),(43,w525),(-2,w526),(43,w527),(10,w528),(-6,w529),(19,w530),(-20,w531),(7,w532)]
def F12s13 : LPoly := [(-2,w533),(7,w534),(-2,w535),(5,w536),(5,w537),(42,w538),(13,w539),(4,w540),(5,w541),(4,w542),(11,w543),(5,w544),(-6,w545),(3,w546),(22,w547),(13,w548),(11,w549),(101,w550),(-4,w551),(-2,w552),(3,w553),(13,w554),(15,w555),(-1,w556),(3,w557),(42,w558),(22,w559),(4,w560),(1,w561),(11,w562),(84,w563),(-4,w564),(13,w565),(-1,w566),(5,w567),(3,w568),(5,w569),(4,w570),(3,w571),(15,w572)]
def F12s14 : LPoly := [(23,w573),(10,w574),(1,w575),(21,w576),(5,w577),(7,w578),(68,w579),(1,w580),(37,w581),(6,w582),(2,w583),(10,w584),(2,w585),(-12,w586),(6,w587),(24,w588),(9,w589),(19,w590),(37,w591),(21,w592),(73,w593),(-4,w594),(7,w595),(6,w596),(14,w597),(1,w598),(6,w599),(1,w600),(-12,w601),(-12,w602),(81,w603),(14,w604),(7,w605),(1,w606),(9,w607),(19,w608),(1,w609),(-6,w610),(476,w611),(37,w612)]
def F12s15 : LPoly := [(-3,w613),(19,w614),(1,w615),(3,w616),(7,w617),(81,w618),(10,w619),(2,w620),(9,w621),(23,w622),(73,w623),(5,w624),(20,w625),(7,w626),(14,w627),(-12,w628),(187,w629),(658,w630),(13,w631),(7,w632),(14,w633),(-7,w634),(4,w635),(5,w636),(71,w637),(73,w638),(56,w639),(14,w640),(1,w641),(37,w642),(1,w643),(1,w644),(14,w645),(-6,w646),(10,w647),(1,w648),(2,w649),(37,w650),(6,w651),(68,w652)]
def F12s16 : LPoly := [(1,w653),(1,w654),(21,w655),(10,w656),(-3,w657),(7,w658),(6,w659),(9,w660),(21,w661),(73,w662),(19,w663),(37,w664),(-4,w665),(17,w666),(24,w667),(7,w668),(6,w669),(-15,w670),(6,w671),(1,w672),(5,w673),(1,w674),(34,w675),(1,w676),(10,w677),(2,w678),(-9,w679),(15,w680),(6,w681),(10,w682),(4,w683),(29,w684),(3,w685),(-1,w686),(2,w687),(-9,w688),(120,w689),(5,w690),(10,w692),(41,w693)]
def F12s17 : LPoly := [(20,w694),(1,w695),(1,w696),(3,w697),(-4,w698),(-28,w699),(84,w700),(14,w701),(4,w702),(13,w703),(4,w704),(41,w705),(22,w706),(219,w707),(23,w708),(14,w709),(-1,w710),(15,w711),(-2,w712),(-4,w713),(20,w714),(1,w715),(5,w716),(34,w717),(1,w718),(-11,w719),(2,w720),(5,w721),(-11,w722),(22,w723),(6,w724),(-21,w725),(-6,w726),(29,w727),(77,w728),(6,w729),(6,w730),(4,w731),(4,w732),(2,w733)]
def F12s18 : LPoly := [(5,w734),(1,w735),(1,w736)]
def F12 : LPoly := ((((F12s0 ++ F12s1) ++ (F12s2 ++ F12s3)) ++ ((F12s4 ++ F12s5) ++ (F12s6 ++ (F12s7 ++ F12s8)))) ++ (((F12s9 ++ F12s10) ++ (F12s11 ++ (F12s12 ++ F12s13))) ++ ((F12s14 ++ F12s15) ++ (F12s16 ++ (F12s17 ++ F12s18)))))
def F13s0 : LPoly := [(1,w0),(1,w1),(1,w2),(1,w3),(1,w4),(1,w5),(2,w6),(2,w7),(9,w8),(6,w9),(-1,w10),(-2,w11),(2,w12),(4,w13),(-1,w14),(1,w15),(1,w16),(-1,w17),(1,w18),(3,w19),(1,w20),(1,w21),(2,w22),(1,w25),(2,w27),(6,w28),(18,w29),(4,w30),(6,w31),(1,w32),(3,w33),(2,w34),(2,w35),(8,w36),(-1,w37),(2,w40),(1,w41),(2,w42),(6,w43),(3,w44)]
def F13s1 : LPoly := [(1,w45),(1,w46),(9,w47),(1,w49),(6,w52),(1,w53),(3,w54),(2,w55),(1,w56),(1,w58),(3,w59),(1,w60),(3,w61),(1,w63),(1,w65),(-1,w66),(1,w67),(3,w68),(4,w69),(4,w70),(-1,w71),(2,w72),(3,w73),(8,w74),(4,w75),(2,w76),(1,w77),(2,w78),(3,w80),(4,w81),(6,w84),(1,w85),(4,w86),(3,w89),(1,w91),(2,w94),(4,w96),(7,w97),(8,w98),(10,w99)]
def F13s2 : LPoly := [(1,w100),(3,w101),(-2,w102),(1,w103),(3,w104),(3,w105),(38,w106),(15,w107),(1,w109),(3,w110),(4,w111),(1,w112),(8,w113),(2,w114),(2,w115),(1,w116),(1,w117),(10,w118),(3,w119),(1,w120),(3,w122),(2,w124),(28,w125),(3,w128),(2,w129),(3,w131),(1,w132),(10,w133),(1,w137),(4,w139),(1,w140),(3,w141),(-1,w142),(8,w143),(4,w144),(2,w145),(3,w146),(2,w147),(4,w148),(1,w149)]
def F13s3 : LPoly := [(1,w151),(3,w152),(1,w153),(1,w154),(4,w155),(6,w157),(2,w158),(1,w159),(4,w160),(3,w162),(2,w163),(1,w164),(2,w165),(1,w166),(2,w167),(2,w169),(2,w171),(8,w173),(2,w174),(2,w175),(1,w176),(4,w177),(4,w178),(2,w179),(1,w181),(2,w182),(2,w183),(6,w186),(2,w187),(2,w188),(4,w189),(2,w190),(-1,w191),(2,w192),(2,w193),(1,w194),(2,w195),(1,w196),(2,w197),(4,w198)]
def F13s4 : LPoly := [(2,w199),(2,w200),(-1,w201),(3,w202),(-1,w203),(3,w204),(-2,w205),(3,w206),(-1,w207),(3,w208),(5,w209),(-1,w210),(5,w211),(4,w212),(4,w213),(-1,w214),(15,w215),(-1,w216),(10,w217),(-2,w218),(-2,w219),(-1,w220),(4,w221),(11,w222),(-1,w223),(3,w224),(3,w225),(-1,w226),(3,w227),(3,w228),(-1,w229),(3,w230),(-1,w231),(3,w232),(-3,w233),(6,w234),(-1,w237),(-1,w238),(5,w239),(4,w241)]
def F13s5 : LPoly := [(-1,w242),(10,w243),(-2,w244),(28,w245),(11,w246),(4,w247),(5,w248),(1,w249),(-1,w250),(4,w251),(-1,w252),(4,w253),(22,w254),(-1,w255),(-1,w258),(3,w259),(6,w260),(4,w261),(1,w262),(3,w263),(3,w264),(7,w265),(-1,w267),(3,w268),(-1,w270),(-1,w272),(10,w273),(5,w274),(1,w275),(-1,w276),(4,w277),(5,w278),(3,w280),(1,w281),(3,w282),(1,w283),(-2,w284),(1,w285),(4,w286),(2,w287)]
def F13s6 : LPoly := [(10,w288),(-2,w289),(2,w290),(4,w291),(2,w292),(10,w293),(3,w294),(1,w295),(3,w296),(-1,w298),(10,w299),(1,w300),(20,w301),(2,w302),(-2,w303),(1,w304),(-1,w305),(28,w306),(1,w307),(2,w308),(39,w309),(-1,w310),(2,w311),(-3,w312),(1,w313),(10,w314),(6,w315),(-2,w316),(1,w318),(2,w319),(4,w321),(2,w322),(10,w323),(2,w324),(-1,w325),(4,w326),(1,w327),(3,w328),(3,w329),(6,w330)]
def F13s7 : LPoly := [(6,w331),(17,w332),(1,w333),(4,w334),(-3,w335),(1,w336),(4,w337),(3,w338),(18,w339),(28,w340),(1,w342),(4,w343),(3,w344),(1,w345),(6,w346),(3,w347),(3,w348),(-2,w350),(6,w351),(-2,w352),(9,w353),(39,w354),(6,w355),(10,w356),(1,w357),(-5,w358),(1,w359),(-2,w360),(17,w361),(1,w362),(3,w363),(9,w364),(3,w365),(184,w366),(3,w367),(9,w368),(3,w369),(1,w370),(17,w371),(-2,w372)]
def F13s8 : LPoly := [(1,w373),(-5,w374),(1,w375),(10,w376),(6,w377),(39,w378),(9,w379),(-2,w380),(6,w381),(-2,w382),(3,w384),(3,w385),(6,w386),(1,w387),(3,w388),(4,w389),(1,w390),(28,w392),(18,w393),(3,w394),(4,w395),(1,w396),(-3,w397),(4,w398),(1,w399),(17,w400),(6,w401),(6,w402),(3,w403),(3,w404),(1,w405),(4,w406),(-1,w407),(2,w408),(10,w409),(2,w410),(4,w411),(2,w413),(1,w414),(-2,w416)]
def F13s9 : LPoly := [(6,w417),(10,w418),(1,w419),(-3,w420),(2,w421),(-1,w422),(39,w423),(2,w424),(1,w425),(28,w426),(-1,w427),(1,w428),(-2,w429),(2,w430),(20,w431),(1,w432),(10,w433),(-1,w434),(3,w436),(1,w437),(3,w438),(10,w439),(2,w440),(4,w441),(2,w442),(-2,w443),(10,w444),(2,w445),(4,w446),(1,w447),(-2,w448),(1,w449),(3,w450),(1,w451),(3,w452),(5,w454),(4,w455),(-1,w456),(1,w457),(5,w458)]
def F13s10 : LPoly := [(10,w459),(-1,w460),(-1,w462),(3,w464),(-1,w465),(7,w467),(3,w468),(3,w469),(1,w470),(4,w471),(6,w472),(3,w473),(-1,w474),(-1,w477),(22,w478),(4,w479),(-1,w480),(4,w481),(-1,w482),(1,w483),(5,w484),(4,w485),(11,w486),(28,w487),(-2,w488),(10,w489),(-1,w490),(4,w492),(5,w495),(-1,w496),(-1,w497),(6,w500),(-3,w501),(3,w502),(-1,w503),(3,w505),(-1,w506),(3,w508),(3,w509),(-1,w510)]
def F13s11 : LPoly := [(3,w511),(3,w512),(-1,w513),(11,w514),(4,w515),(-1,w516),(-2,w517),(-2,w518),(10,w519),(-1,w520),(15,w521),(-1,w522),(4,w523),(4,w524),(5,w525),(-1,w526),(5,w527),(3,w528),(-1,w529),(3,w530),(-2,w531),(3,w532),(-1,w533),(3,w534),(-1,w535),(2,w536),(2,w537),(4,w538),(2,w539),(1,w540),(2,w541),(1,w542),(2,w543),(2,w544),(-1,w545),(2,w546),(4,w547),(2,w548),(2,w549),(6,w550)]
def F13s12 : LPoly := [(2,w553),(2,w554),(1,w555),(2,w557),(4,w558),(4,w559),(1,w560),(2,w561),(2,w562),(8,w563),(2,w565),(2,w567),(2,w569),(1,w570),(2,w571),(1,w572),(2,w573),(3,w574),(4,w576),(1,w577),(2,w578),(6,w579),(4,w581),(1,w582),(1,w583),(3,w584),(1,w585),(1,w587),(4,w588),(2,w589),(3,w590),(2,w591),(4,w592),(8,w593),(-1,w594),(3,w595),(1,w596),(4,w597),(1,w599),(10,w603)]
def F13s13 : LPoly := [(1,w604),(3,w605),(2,w607),(3,w608),(28,w611),(2,w612),(3,w614),(1,w616),(3,w617),(10,w618),(1,w619),(1,w620),(2,w621),(2,w622),(8,w623),(1,w624),(4,w625),(3,w626),(1,w627),(15,w629),(38,w630),(3,w631),(3,w632),(1,w633),(-2,w634),(3,w635),(1,w636),(10,w637),(8,w638),(7,w639),(4,w640),(2,w642),(1,w645),(3,w647),(4,w650),(1,w651),(6,w652),(4,w655),(3,w656),(2,w658)]
def F13s14 : LPoly := [(1,w659),(2,w660),(4,w661),(8,w662),(3,w663),(2,w664),(-1,w665),(4,w666),(4,w667),(3,w668),(1,w669),(-1,w670),(1,w671),(1,w673),(3,w675),(1,w676),(3,w677),(1,w678),(1,w680),(2,w681),(3,w682),(1,w683),(6,w684),(1,w687),(9,w689),(1,w690),(1,w691),(3,w692),(6,w693),(2,w694),(1,w695),(2,w696),(-1,w699),(8,w700),(2,w701),(2,w702),(3,w703),(1,w704),(6,w705),(4,w706)]
def F13s15 : LPoly := [(18,w707),(6,w708),(2,w709),(1,w711),(2,w714),(1,w715),(1,w716),(3,w717),(1,w718),(-1,w719),(1,w720),(1,w721),(-1,w722),(4,w723),(2,w724),(-2,w725),(-1,w726),(6,w727),(9,w728),(2,w729),(2,w730),(1,w731),(1,w732),(1,w733),(1,w734),(1,w735),(1,w736)]
def F13 : LPoly := ((((F13s0 ++ F13s1) ++ (F13s2 ++ F13s3)) ++ ((F13s4 ++ F13s5) ++ (F13s6 ++ F13s7))) ++ (((F13s8 ++ F13s9) ++ (F13s10 ++ F13s11)) ++ ((F13s12 ++ F13s13) ++ (F13s14 ++ F13s15))))
def FinalPoly : UPoly := [(0,F0),(1,F1),(2,F2),(3,F3),(4,F4),(5,F5),(6,F6),(7,F7),(8,F8),(9,F9),(10,F10),(11,F11),(12,F12),(13,F13)]
end HuckelEight

namespace HuckelEight
local instance Final8decEq : DecidableEq UPoly := upDecEq

def D1023vu3 : LPoly := [(1,w125),(1,w245),(1,w254),(1,w306),(1,w309),(1,w340),(1,w354),(3512,w366),(1,w378),(1,w392),(1,w423),(1,w426),(1,w478),(1,w487),(1,w611)]
def D1023vu4 : LPoly := [(21,w125),(21,w245),(20,w254),(22,w306),(22,w309),(22,w340),(22,w354),(17515,w366),(22,w378),(22,w392),(22,w423),(22,w426),(20,w478),(21,w487),(21,w611)]
def D1023vu5 : LPoly := [(1,w47),(1,w107),(181,w125),(1,w186),(1,w215),(1,w222),(1,w239),(181,w245),(1,w246),(168,w254),(1,w278),(1,w301),(199,w306),(199,w309),(1,w332),(199,w340),(1,w353),(199,w354),(1,w361),(57520,w366),(1,w371),(199,w378),(1,w379),(199,w392),(1,w400),(199,w423),(199,w426),(1,w431),(1,w454),(168,w478),(1,w486),(181,w487),(1,w495),(1,w514),(1,w521),(1,w550),(181,w611),(1,w629),(1,w689)]
def D1023vu6s0 : LPoly := [(-1,w37),(14,w47),(1,w84),(1,w86),(16,w107),(1,w118),(831,w125),(1,w133),(-1,w134),(1,w155),(1,w157),(15,w186),(16,w215),(1,w217),(-1,w218),(15,w222),(1,w234),(-1,w235),(15,w239),(1,w241),(831,w245),(15,w246),(1,w253),(770,w254),(-1,w256),(1,w260),(1,w273),(15,w278),(1,w291),(1,w293),(-1,w298),(1,w299),(17,w301),(960,w306),(961,w309),(1,w314),(1,w321),(1,w323),(17,w332),(960,w340)]
def D1023vu6s1 : LPoly := [(14,w353),(961,w354),(17,w361),(126173,w366),(17,w371),(961,w378),(14,w379),(960,w392),(17,w400),(1,w409),(1,w411),(1,w418),(961,w423),(960,w426),(17,w431),(1,w433),(-1,w434),(1,w439),(1,w441),(15,w454),(1,w459),(1,w472),(-1,w476),(770,w478),(1,w479),(15,w486),(831,w487),(1,w492),(15,w495),(-1,w499),(1,w500),(15,w514),(-1,w518),(1,w519),(16,w521),(15,w550),(1,w579),(1,w581),(-1,w602),(1,w603)]
def D1023vu6s2 : LPoly := [(831,w611),(1,w618),(16,w629),(1,w650),(1,w652),(14,w689),(-1,w699)]
def D1023vu6 : LPoly := (D1023vu6s0 ++ (D1023vu6s1 ++ D1023vu6s2))
def D1023vu7s0 : LPoly := [(1,w19),(1,w31),(-11,w37),(1,w43),(78,w47),(1,w61),(12,w84),(11,w86),(1,w99),(99,w107),(1,w114),(12,w118),(2208,w125),(12,w133),(-10,w134),(11,w155),(12,w157),(1,w163),(1,w178),(85,w186),(1,w198),(1,w209),(1,w211),(99,w215),(12,w217),(-12,w218),(89,w222),(12,w234),(-12,w235),(89,w239),(11,w241),(1,w243),(2208,w245),(89,w246),(1,w248),(11,w253),(2093,w254),(-12,w256),(12,w260),(1,w271)]
def D1023vu7s1 : LPoly := [(12,w273),(1,w274),(89,w278),(1,w288),(12,w291),(13,w293),(-11,w298),(13,w299),(112,w301),(2682,w306),(2694,w309),(13,w314),(1,w315),(12,w321),(13,w323),(112,w332),(2682,w340),(1,w347),(1,w351),(78,w353),(2694,w354),(1,w356),(112,w361),(1,w365),(183728,w366),(1,w367),(112,w371),(1,w376),(2694,w378),(78,w379),(1,w381),(1,w385),(2682,w392),(112,w400),(13,w409),(12,w411),(1,w417),(13,w418),(2694,w423),(2682,w426)]
def D1023vu7s2 : LPoly := [(112,w431),(13,w433),(-11,w434),(13,w439),(12,w441),(1,w444),(89,w454),(1,w458),(12,w459),(1,w461),(12,w472),(-12,w476),(2093,w478),(11,w479),(1,w484),(89,w486),(2208,w487),(1,w489),(11,w492),(89,w495),(-12,w499),(12,w500),(89,w514),(-12,w518),(12,w519),(99,w521),(1,w525),(1,w527),(1,w538),(85,w550),(1,w558),(1,w573),(12,w579),(11,w581),(-10,w602),(12,w603),(2208,w611),(12,w618),(1,w622),(99,w629)]
def D1023vu7s3 : LPoly := [(1,w637),(11,w650),(12,w652),(1,w675),(78,w689),(1,w693),(-11,w699),(1,w705),(1,w717)]
def D1023vu7 : LPoly := ((D1023vu7s0 ++ D1023vu7s1) ++ (D1023vu7s2 ++ D1023vu7s3))
def D1023vu8s0 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(9,w19),(9,w31),(-45,w37),(9,w43),(220,w47),(-1,w48),(-1,w57),(9,w61),(1,w73),(1,w75),(1,w81),(53,w84),(44,w86),(-1,w90),(11,w99),(301,w107),(-1,w108),(8,w114),(53,w118),(1,w122),(3459,w125),(-1,w126),(1,w128),(53,w133),(-36,w134),(-1,w135),(1,w144),(1,w146),(-1,w150),(44,w155),(53,w157),(1,w160),(8,w163),(1,w171),(10,w178),(1,w182),(229,w186)]
def D1023vu8s1 : LPoly := [(1,w188),(1,w197),(10,w198),(1,w206),(10,w209),(10,w211),(1,w212),(1,w213),(301,w215),(53,w217),(-53,w218),(1,w221),(266,w222),(1,w224),(1,w230),(53,w234),(-53,w235),(-1,w236),(265,w239),(-1,w240),(44,w241),(11,w243),(3459,w245),(266,w246),(10,w248),(44,w253),(3432,w254),(-53,w256),(53,w260),(1,w264),(-1,w269),(10,w271),(53,w273),(10,w274),(1,w277),(265,w278),(1,w286),(12,w288),(52,w291),(62,w293)]
def D1023vu8s2 : LPoly := [(-45,w298),(62,w299),(364,w301),(-1,w305),(4417,w306),(4473,w309),(-1,w310),(62,w314),(9,w315),(-1,w317),(52,w321),(62,w323),(1,w326),(363,w332),(1,w337),(4417,w340),(-1,w341),(1,w343),(9,w347),(9,w351),(220,w353),(4473,w354),(12,w356),(-1,w360),(363,w361),(9,w365),(173160,w366),(9,w367),(363,w371),(-1,w372),(12,w376),(4473,w378),(220,w379),(9,w381),(9,w385),(1,w389),(-1,w391),(4417,w392),(1,w395),(363,w400)]
def D1023vu8s3 : LPoly := [(1,w406),(62,w409),(52,w411),(-1,w415),(9,w417),(62,w418),(-1,w422),(4473,w423),(4417,w426),(-1,w427),(364,w431),(62,w433),(-45,w434),(62,w439),(52,w441),(12,w444),(1,w446),(265,w454),(1,w455),(10,w458),(53,w459),(10,w461),(-1,w463),(1,w468),(53,w472),(-53,w476),(3432,w478),(44,w479),(10,w484),(266,w486),(3459,w487),(11,w489),(44,w492),(-1,w494),(265,w495),(-1,w498),(-53,w499),(53,w500),(1,w505),(1,w512)]
def D1023vu8s4 : LPoly := [(266,w514),(1,w515),(-53,w518),(53,w519),(301,w521),(1,w523),(1,w524),(10,w525),(10,w527),(1,w530),(10,w538),(1,w539),(1,w548),(229,w550),(1,w554),(10,w558),(1,w565),(8,w573),(1,w576),(53,w579),(44,w581),(-1,w586),(1,w590),(1,w592),(-1,w601),(-36,w602),(53,w603),(1,w608),(-1,w610),(3459,w611),(1,w614),(53,w618),(8,w622),(-1,w628),(301,w629),(11,w637),(-1,w646),(44,w650),(53,w652),(1,w655)]
def D1023vu8s5 : LPoly := [(1,w661),(1,w663),(9,w675),(-1,w679),(-1,w688),(220,w689),(9,w693),(-45,w699),(9,w705),(9,w717),(-1,w719),(-1,w722),(-1,w725)]
def D1023vu8 : LPoly := ((D1023vu8s0 ++ (D1023vu8s1 ++ D1023vu8s2)) ++ (D1023vu8s3 ++ (D1023vu8s4 ++ D1023vu8s5)))
def D1023vu9s0 : LPoly := [(-7,w11),(-6,w14),(-6,w17),(29,w19),(29,w31),(1,w33),(-84,w37),(1,w39),(29,w43),(1,w44),(330,w47),(-6,w48),(1,w54),(-6,w57),(1,w59),(29,w61),(1,w70),(7,w73),(7,w75),(1,w76),(1,w78),(1,w80),(7,w81),(108,w84),(79,w86),(1,w87),(1,w89),(-5,w90),(42,w99),(473,w107),(-6,w108),(1,w111),(22,w114),(1,w115),(109,w118),(7,w122),(3123,w125),(-5,w126),(7,w128),(1,w129)]
def D1023vu9s1 : LPoly := [(109,w133),(-56,w134),(-6,w135),(7,w144),(7,w146),(1,w147),(-6,w150),(1,w152),(79,w155),(108,w157),(1,w158),(7,w160),(1,w162),(22,w163),(6,w171),(1,w174),(33,w178),(6,w182),(305,w186),(1,w187),(6,w188),(1,w193),(6,w197),(33,w198),(7,w206),(1,w208),(35,w209),(35,w211),(7,w212),(7,w213),(473,w215),(109,w217),(-106,w218),(7,w221),(421,w222),(7,w224),(1,w225),(7,w230),(108,w234),(-105,w235)]
def D1023vu9s2 : LPoly := [(-8,w236),(413,w239),(-7,w240),(79,w241),(42,w243),(3123,w245),(421,w246),(35,w248),(1,w251),(79,w253),(3300,w254),(-105,w256),(108,w260),(7,w264),(1,w268),(-7,w269),(35,w271),(109,w273),(35,w274),(7,w277),(413,w278),(1,w280),(8,w286),(50,w288),(100,w291),(137,w293),(1,w294),(1,w296),(-84,w298),(137,w299),(615,w301),(-6,w305),(4186,w306),(4315,w309),(-6,w310),(137,w314),(29,w315),(-6,w317),(1,w320),(100,w321)]
def D1023vu9s3 : LPoly := [(137,w323),(8,w326),(608,w332),(1,w334),(8,w337),(4186,w340),(-6,w341),(8,w343),(1,w344),(29,w347),(1,w348),(29,w351),(330,w353),(4315,w354),(50,w356),(-7,w360),(608,w361),(29,w365),(100582,w366),(29,w367),(608,w371),(-7,w372),(50,w376),(4315,w378),(330,w379),(29,w381),(1,w384),(29,w385),(1,w388),(8,w389),(-6,w391),(4186,w392),(8,w395),(1,w398),(608,w400),(8,w406),(137,w409),(100,w411),(1,w412),(-6,w415)]
def D1023vu9s4 : LPoly := [(29,w417),(137,w418),(-6,w422),(4315,w423),(4186,w426),(-6,w427),(615,w431),(137,w433),(-84,w434),(1,w436),(1,w438),(137,w439),(100,w441),(50,w444),(8,w446),(1,w452),(413,w454),(7,w455),(35,w458),(109,w459),(35,w461),(-7,w463),(1,w464),(7,w468),(108,w472),(-105,w476),(3300,w478),(79,w479),(1,w481),(35,w484),(421,w486),(3123,w487),(42,w489),(79,w492),(-7,w494),(413,w495),(-8,w498),(-105,w499),(108,w500),(7,w505)]
def D1023vu9s5 : LPoly := [(1,w511),(7,w512),(421,w514),(7,w515),(-106,w518),(109,w519),(473,w521),(7,w523),(7,w524),(35,w525),(35,w527),(1,w528),(7,w530),(33,w538),(6,w539),(1,w543),(6,w548),(1,w549),(305,w550),(6,w554),(33,w558),(1,w562),(6,w565),(22,w573),(1,w574),(7,w576),(1,w578),(108,w579),(79,w581),(1,w584),(-6,w586),(1,w589),(7,w590),(7,w592),(-6,w601),(-56,w602),(109,w603),(1,w607),(7,w608),(-5,w610)]
def D1023vu9s6 : LPoly := [(3123,w611),(7,w614),(109,w618),(1,w621),(22,w622),(1,w625),(-6,w628),(473,w629),(42,w637),(-5,w646),(1,w647),(1,w649),(79,w650),(108,w652),(7,w655),(1,w656),(1,w658),(1,w660),(7,w661),(7,w663),(1,w666),(29,w675),(1,w677),(-6,w679),(1,w682),(-6,w688),(330,w689),(1,w692),(29,w693),(1,w697),(-84,w699),(1,w703),(29,w705),(29,w717),(-6,w719),(-6,w722),(-7,w725)]
def D1023vu9 : LPoly := ((D1023vu9s0 ++ (D1023vu9s1 ++ D1023vu9s2)) ++ ((D1023vu9s3 ++ D1023vu9s4) ++ (D1023vu9s5 ++ D1023vu9s6)))
def D1023vu10s0 : LPoly := [(-16,w11),(-11,w14),(-11,w17),(40,w19),(41,w31),(5,w33),(-70,w37),(3,w39),(41,w43),(4,w44),(252,w47),(-11,w48),(4,w54),(-11,w57),(4,w59),(40,w61),(1,w68),(6,w70),(15,w73),(15,w75),(4,w76),(3,w78),(4,w80),(15,w81),(104,w84),(66,w86),(2,w87),(4,w89),(-7,w90),(67,w99),(1,w104),(371,w107),(-11,w108),(1,w110),(6,w111),(25,w114),(4,w115),(110,w118),(1,w119),(15,w122)]
def D1023vu10s1 : LPoly := [(1514,w125),(-7,w126),(15,w128),(4,w129),(1,w131),(110,w133),(-35,w134),(-11,w135),(1,w141),(15,w144),(15,w146),(4,w147),(-11,w150),(4,w152),(66,w155),(104,w157),(3,w158),(15,w160),(4,w162),(25,w163),(1,w167),(1,w169),(10,w171),(5,w174),(42,w178),(10,w182),(193,w186),(5,w187),(10,w188),(1,w192),(5,w193),(1,w195),(10,w197),(42,w198),(1,w199),(1,w200),(1,w202),(1,w204),(15,w206),(4,w208)]
def D1023vu10s2 : LPoly := [(52,w209),(52,w211),(15,w212),(15,w213),(371,w215),(110,w217),(-94,w218),(15,w221),(338,w222),(15,w224),(4,w225),(1,w227),(15,w230),(1,w232),(104,w234),(-89,w235),(-20,w236),(316,w239),(-14,w240),(66,w241),(67,w243),(1514,w245),(338,w246),(52,w248),(6,w251),(66,w253),(1716,w254),(-89,w256),(1,w259),(104,w260),(15,w264),(4,w268),(-14,w269),(50,w271),(110,w273),(52,w274),(15,w277),(316,w278),(4,w280),(1,w282)]
def D1023vu10s3 : LPoly := [(19,w286),(87,w288),(87,w291),(147,w293),(4,w294),(4,w296),(-70,w298),(147,w299),(523,w301),(-11,w305),(2125,w306),(2278,w309),(-11,w310),(147,w314),(41,w315),(-11,w317),(3,w320),(87,w321),(147,w323),(19,w326),(507,w332),(7,w334),(19,w337),(2125,w340),(-11,w341),(19,w343),(5,w344),(40,w347),(4,w348),(41,w351),(252,w353),(2278,w354),(87,w356),(-16,w360),(507,w361),(40,w365),(33059,w366),(40,w367),(507,w371),(-16,w372)]
def D1023vu10s4 : LPoly := [(87,w376),(2278,w378),(252,w379),(41,w381),(4,w384),(40,w385),(5,w388),(19,w389),(-11,w391),(2125,w392),(19,w395),(7,w398),(507,w400),(19,w406),(147,w409),(87,w411),(3,w412),(-11,w415),(41,w417),(147,w418),(-11,w422),(2278,w423),(2125,w426),(-11,w427),(523,w431),(147,w433),(-70,w434),(4,w436),(4,w438),(147,w439),(87,w441),(87,w444),(19,w446),(1,w450),(4,w452),(316,w454),(15,w455),(52,w458),(110,w459),(50,w461)]
def D1023vu10s5 : LPoly := [(-14,w463),(4,w464),(15,w468),(104,w472),(1,w473),(-89,w476),(1716,w478),(66,w479),(6,w481),(52,w484),(338,w486),(1514,w487),(67,w489),(66,w492),(-14,w494),(316,w495),(-20,w498),(-89,w499),(104,w500),(1,w502),(15,w505),(1,w509),(4,w511),(15,w512),(338,w514),(15,w515),(-94,w518),(110,w519),(371,w521),(15,w523),(15,w524),(52,w525),(52,w527),(4,w528),(15,w530),(1,w532),(1,w534),(1,w536),(1,w537),(42,w538)]
def D1023vu10s6 : LPoly := [(10,w539),(1,w541),(5,w543),(1,w544),(10,w548),(5,w549),(193,w550),(10,w554),(42,w558),(5,w562),(10,w565),(1,w567),(1,w569),(25,w573),(4,w574),(15,w576),(3,w578),(104,w579),(66,w581),(4,w584),(-11,w586),(4,w589),(15,w590),(15,w592),(1,w595),(-11,w601),(-35,w602),(110,w603),(1,w605),(4,w607),(15,w608),(-7,w610),(1514,w611),(15,w614),(1,w617),(110,w618),(4,w621),(25,w622),(6,w625),(1,w626)]
def D1023vu10s7 : LPoly := [(-11,w628),(371,w629),(1,w632),(67,w637),(-7,w646),(4,w647),(2,w649),(66,w650),(104,w652),(15,w655),(4,w656),(3,w658),(4,w660),(15,w661),(15,w663),(6,w666),(1,w668),(40,w675),(4,w677),(-11,w679),(4,w682),(-11,w688),(252,w689),(4,w692),(41,w693),(3,w697),(-70,w699),(5,w703),(41,w705),(40,w717),(-11,w719),(-11,w722),(-16,w725)]
def D1023vu10 : LPoly := (((D1023vu10s0 ++ D1023vu10s1) ++ (D1023vu10s2 ++ D1023vu10s3)) ++ ((D1023vu10s4 ++ D1023vu10s5) ++ (D1023vu10s6 ++ D1023vu10s7)))
def D1023vu11s0 : LPoly := [(-13,w11),(-7,w14),(-7,w17),(22,w19),(25,w31),(7,w33),(-21,w37),(2,w39),(25,w43),(5,w44),(84,w47),(-6,w48),(5,w54),(-6,w57),(5,w59),(21,w61),(3,w68),(9,w70),(11,w73),(12,w75),(4,w76),(3,w78),(5,w80),(12,w81),(42,w84),(24,w86),(1,w87),(5,w89),(-3,w90),(43,w99),(1,w101),(3,w104),(126,w107),(-6,w108),(3,w110),(9,w111),(11,w114),(4,w115),(51,w118),(3,w119)]
def D1023vu11s1 : LPoly := [(11,w122),(336,w125),(-3,w126),(11,w128),(4,w129),(3,w131),(51,w133),(-6,w134),(-6,w135),(3,w141),(12,w144),(11,w146),(4,w147),(-6,w150),(5,w152),(24,w155),(42,w157),(3,w158),(12,w160),(5,w162),(11,w163),(1,w165),(2,w167),(2,w169),(6,w171),(5,w174),(20,w178),(1,w179),(6,w182),(1,w183),(49,w186),(5,w187),(6,w188),(1,w190),(2,w192),(5,w193),(2,w195),(6,w197),(20,w198),(2,w199)]
def D1023vu11s2 : LPoly := [(2,w200),(3,w202),(3,w204),(11,w206),(5,w208),(31,w209),(31,w211),(12,w212),(12,w213),(126,w215),(51,w217),(-30,w218),(12,w221),(119,w222),(11,w224),(5,w225),(3,w227),(11,w230),(3,w232),(42,w234),(-23,w235),(-16,w236),(95,w239),(-8,w240),(24,w241),(43,w243),(336,w245),(119,w246),(31,w248),(9,w251),(24,w253),(405,w254),(-23,w256),(3,w259),(42,w260),(1,w263),(11,w264),(5,w268),(-8,w269),(24,w271)]
def D1023vu11s3 : LPoly := [(51,w273),(31,w274),(12,w277),(95,w278),(5,w280),(3,w282),(16,w286),(60,w288),(32,w291),(71,w293),(5,w294),(5,w296),(-21,w298),(71,w299),(197,w301),(-7,w305),(492,w306),(582,w309),(-7,w310),(71,w314),(25,w315),(-6,w317),(2,w320),(32,w321),(71,w323),(16,w326),(184,w332),(12,w334),(16,w337),(492,w340),(-6,w341),(16,w343),(7,w344),(21,w347),(5,w348),(25,w351),(84,w353),(582,w354),(60,w356),(-13,w360)]
def D1023vu11s4 : LPoly := [(184,w361),(22,w365),(5268,w366),(22,w367),(184,w371),(-13,w372),(60,w376),(582,w378),(84,w379),(25,w381),(5,w384),(21,w385),(7,w388),(16,w389),(-6,w391),(492,w392),(16,w395),(12,w398),(184,w400),(16,w406),(71,w409),(32,w411),(2,w412),(-6,w415),(25,w417),(71,w418),(-7,w422),(582,w423),(492,w426),(-7,w427),(197,w431),(71,w433),(-21,w434),(5,w436),(5,w438),(71,w439),(32,w441),(60,w444),(16,w446),(3,w450)]
def D1023vu11s5 : LPoly := [(5,w452),(95,w454),(12,w455),(31,w458),(51,w459),(24,w461),(-8,w463),(5,w464),(11,w468),(1,w469),(42,w472),(3,w473),(-23,w476),(405,w478),(24,w479),(9,w481),(31,w484),(119,w486),(336,w487),(43,w489),(24,w492),(-8,w494),(95,w495),(-16,w498),(-23,w499),(42,w500),(3,w502),(11,w505),(3,w509),(5,w511),(11,w512),(119,w514),(12,w515),(-30,w518),(51,w519),(126,w521),(12,w523),(12,w524),(31,w525),(31,w527)]
def D1023vu11s6 : LPoly := [(5,w528),(11,w530),(3,w532),(3,w534),(2,w536),(2,w537),(20,w538),(6,w539),(2,w541),(5,w543),(2,w544),(1,w546),(6,w548),(5,w549),(49,w550),(1,w553),(6,w554),(1,w557),(20,w558),(5,w562),(6,w565),(2,w567),(2,w569),(1,w571),(11,w573),(5,w574),(12,w576),(3,w578),(42,w579),(24,w581),(5,w584),(-6,w586),(4,w589),(11,w590),(12,w592),(3,w595),(-6,w601),(-6,w602),(51,w603),(3,w605)]
def D1023vu11s7 : LPoly := [(4,w607),(11,w608),(-3,w610),(336,w611),(11,w614),(3,w617),(51,w618),(4,w621),(11,w622),(9,w625),(3,w626),(-6,w628),(126,w629),(3,w632),(1,w635),(43,w637),(-3,w646),(5,w647),(1,w649),(24,w650),(42,w652),(12,w655),(5,w656),(3,w658),(4,w660),(12,w661),(11,w663),(9,w666),(3,w668),(21,w675),(5,w677),(-6,w679),(5,w682),(-6,w688),(84,w689),(5,w692),(25,w693),(2,w697),(-21,w699),(7,w703)]
def D1023vu11s8 : LPoly := [(25,w705),(22,w717),(-7,w719),(-7,w722),(-13,w725)]
def D1023vu11 : LPoly := (((D1023vu11s0 ++ D1023vu11s1) ++ (D1023vu11s2 ++ D1023vu11s3)) ++ ((D1023vu11s4 ++ D1023vu11s5) ++ (D1023vu11s6 ++ (D1023vu11s7 ++ D1023vu11s8))))
def D1023vu12s0 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(5,w31),(2,w33),(-1,w37),(1,w40),(5,w43),(2,w44),(8,w47),(2,w54),(2,w59),(2,w61),(2,w68),(3,w70),(2,w73),(3,w75),(1,w76),(1,w78),(2,w80),(3,w81),(4,w84),(3,w86),(2,w89),(8,w99),(2,w101),(2,w104),(12,w107),(2,w110),(2,w111),(1,w114),(1,w115),(8,w118),(2,w119),(2,w122),(23,w125),(2,w128),(1,w129),(2,w131)]
def D1023vu12s1 : LPoly := [(8,w133),(2,w141),(3,w144),(2,w146),(1,w147),(2,w152),(3,w155),(4,w157),(1,w158),(3,w160),(2,w162),(1,w163),(1,w165),(1,w167),(1,w169),(1,w171),(1,w174),(1,w175),(2,w178),(1,w179),(1,w182),(1,w183),(3,w186),(1,w187),(1,w188),(1,w190),(1,w192),(1,w193),(1,w195),(1,w197),(2,w198),(1,w199),(1,w200),(2,w202),(2,w204),(2,w206),(2,w208),(5,w209),(5,w211),(3,w212)]
def D1023vu12s2 : LPoly := [(3,w213),(12,w215),(8,w217),(-3,w218),(3,w221),(14,w222),(2,w224),(2,w225),(2,w227),(2,w230),(2,w232),(4,w234),(5,w239),(3,w241),(8,w243),(23,w245),(14,w246),(5,w248),(3,w251),(3,w253),(28,w254),(2,w259),(4,w260),(2,w263),(2,w264),(2,w268),(8,w273),(5,w274),(3,w277),(5,w278),(2,w280),(2,w282),(4,w286),(11,w288),(4,w291),(11,w293),(2,w294),(2,w296),(-1,w298),(11,w299)]
def D1023vu12s3 : LPoly := [(25,w301),(-1,w305),(34,w306),(54,w309),(-1,w310),(11,w314),(5,w315),(4,w321),(11,w323),(4,w326),(21,w332),(4,w334),(4,w337),(34,w340),(4,w343),(2,w344),(2,w347),(2,w348),(5,w351),(8,w353),(54,w354),(11,w356),(-2,w360),(21,w361),(3,w365),(288,w366),(3,w367),(21,w371),(-2,w372),(11,w376),(54,w378),(8,w379),(5,w381),(2,w384),(2,w385),(2,w388),(4,w389),(34,w392),(4,w395),(4,w398)]
def D1023vu12s4 : LPoly := [(21,w400),(4,w406),(11,w409),(4,w411),(5,w417),(11,w418),(-1,w422),(54,w423),(34,w426),(-1,w427),(25,w431),(11,w433),(-1,w434),(2,w436),(2,w438),(11,w439),(4,w441),(11,w444),(4,w446),(2,w450),(2,w452),(5,w454),(3,w455),(5,w458),(8,w459),(2,w464),(2,w468),(2,w469),(4,w472),(2,w473),(28,w478),(3,w479),(3,w481),(5,w484),(14,w486),(23,w487),(8,w489),(3,w492),(5,w495),(4,w500)]
def D1023vu12s5 : LPoly := [(2,w502),(2,w505),(2,w509),(2,w511),(2,w512),(14,w514),(3,w515),(-3,w518),(8,w519),(12,w521),(3,w523),(3,w524),(5,w525),(5,w527),(2,w528),(2,w530),(2,w532),(2,w534),(1,w536),(1,w537),(2,w538),(1,w539),(1,w541),(1,w543),(1,w544),(1,w546),(1,w548),(1,w549),(3,w550),(1,w553),(1,w554),(1,w557),(2,w558),(1,w561),(1,w562),(1,w565),(1,w567),(1,w569),(1,w571),(1,w573)]
def D1023vu12s6 : LPoly := [(2,w574),(3,w576),(1,w578),(4,w579),(3,w581),(2,w584),(1,w589),(2,w590),(3,w592),(2,w595),(8,w603),(2,w605),(1,w607),(2,w608),(23,w611),(2,w614),(2,w617),(8,w618),(1,w621),(1,w622),(2,w625),(2,w626),(12,w629),(2,w632),(2,w635),(8,w637),(2,w647),(3,w650),(4,w652),(3,w655),(2,w656),(1,w658),(1,w660),(3,w661),(2,w663),(3,w666),(2,w668),(2,w675),(2,w677),(2,w682)]
def D1023vu12s7 : LPoly := [(8,w689),(2,w692),(5,w693),(1,w696),(-1,w699),(2,w703),(5,w705),(3,w717),(-1,w719),(-1,w722),(-2,w725)]
def D1023vu12 : LPoly := (((D1023vu12s0 ++ D1023vu12s1) ++ (D1023vu12s2 ++ D1023vu12s3)) ++ ((D1023vu12s4 ++ D1023vu12s5) ++ (D1023vu12s6 ++ D1023vu12s7)))
def D1023v : UPoly := [(0,[(1,w366)]),(1,[(32,w366)]),(2,[(444,w366)]),(3,D1023vu3),(4,D1023vu4),(5,D1023vu5),(6,D1023vu6),(7,D1023vu7),(8,D1023vu8),(9,D1023vu9),(10,D1023vu10),(11,D1023vu11),(12,D1023vu12)]
def D1366vu4 : LPoly := [(1,w125),(1,w254),(1,w306),(1,w309),(1,w340),(1,w354),(2508,w366),(1,w378),(1,w392),(-1,w393),(1,w423),(1,w426),(1,w478),(1,w611),(-261,w630),(-1,w707)]
def D1366vu5 : LPoly := [(19,w125),(17,w254),(19,w306),(19,w309),(19,w340),(19,w354),(10801,w366),(19,w378),(19,w392),(-19,w393),(19,w423),(19,w426),(17,w478),(1,w501),(-1,w563),(-1,w591),(-1,w593),(19,w611),(-1,w612),(-1,w623),(-1483,w630),(-1,w638),(-1,w642),(-1,w662),(-1,w664),(-1,w700),(-19,w707)]
def D1366vu6s0 : LPoly := [(1,w47),(1,w107),(144,w125),(1,w222),(1,w239),(1,w246),(119,w254),(-1,w265),(1,w278),(1,w301),(144,w306),(145,w309),(1,w332),(145,w340),(145,w354),(1,w361),(29860,w366),(-1,w368),(1,w371),(145,w378),(145,w392),(-144,w393),(1,w400),(-1,w402),(145,w423),(144,w426),(1,w431),(1,w454),(119,w478),(1,w486),(1,w495),(15,w501),(1,w514),(-14,w563),(-15,w591),(-15,w593),(144,w611),(-15,w612),(-15,w623),(1,w629)]
def D1366vu6s1 : LPoly := [(-5011,w630),(-15,w638),(-1,w639),(-15,w642),(-15,w662),(-15,w664),(1,w689),(-14,w700),(-144,w707),(-1,w728)]
def D1366vu6 : LPoly := (D1366vu6s0 ++ D1366vu6s1)
def D1366vu7s0 : LPoly := [(-1,w37),(12,w47),(1,w84),(1,w86),(14,w107),(1,w118),(559,w125),(1,w133),(1,w155),(1,w157),(-1,w218),(12,w222),(-1,w235),(12,w239),(12,w246),(442,w254),(1,w255),(-1,w256),(-12,w265),(12,w278),(1,w291),(1,w293),(1,w299),(14,w301),(559,w306),(572,w309),(1,w314),(1,w321),(-1,w322),(1,w323),(-1,w324),(14,w332),(572,w340),(572,w354),(14,w361),(53314,w366),(-14,w368),(14,w371),(572,w378),(1,w380)]
def D1366vu7s1 : LPoly := [(-1,w386),(572,w392),(-559,w393),(14,w400),(-1,w401),(-11,w402),(1,w409),(1,w411),(1,w418),(572,w423),(559,w426),(14,w431),(1,w433),(1,w439),(-1,w440),(1,w441),(-1,w442),(1,w448),(12,w454),(-1,w476),(442,w478),(12,w486),(1,w488),(12,w495),(-1,w499),(85,w501),(12,w514),(-1,w518),(1,w531),(-1,w547),(-1,w555),(-1,w559),(-78,w563),(-1,w572),(1,w579),(1,w581),(-1,w588),(-84,w591),(-86,w593),(1,w603)]
def D1366vu7s2 : LPoly := [(-1,w604),(559,w611),(-84,w612),(1,w618),(-86,w623),(-1,w627),(14,w629),(-10341,w630),(-1,w633),(-86,w638),(-12,w639),(-84,w642),(-1,w645),(1,w650),(1,w652),(-86,w662),(-84,w664),(-1,w667),(1,w670),(-1,w680),(-1,w684),(12,w689),(-1,w694),(-1,w699),(-78,w700),(-1,w701),(-1,w706),(-559,w707),(-1,w709),(-1,w711),(-1,w714),(-1,w723),(-1,w727),(-14,w728)]
def D1366vu7 : LPoly := (D1366vu7s0 ++ (D1366vu7s1 ++ D1366vu7s2))
def D1366vu8s0 : LPoly := [(1,w19),(1,w31),(-9,w37),(1,w43),(55,w47),(1,w61),(10,w84),(9,w86),(1,w99),(72,w107),(10,w118),(1188,w125),(10,w133),(9,w155),(10,w157),(1,w209),(1,w211),(-9,w218),(55,w222),(-1,w228),(-9,w235),(55,w239),(55,w246),(-1,w247),(1,w248),(935,w254),(9,w255),(-9,w256),(-1,w261),(-55,w265),(1,w271),(1,w274),(54,w278),(-1,w283),(1,w288),(9,w291),(10,w293),(10,w299),(73,w301),(1188,w306)]
def D1366vu8s1 : LPoly := [(1251,w309),(10,w314),(9,w321),(-10,w322),(10,w323),(-9,w324),(-1,w328),(73,w332),(1250,w340),(1252,w354),(-1,w355),(1,w356),(72,w361),(60386,w366),(-72,w368),(-1,w369),(72,w371),(1,w376),(1252,w378),(9,w380),(-10,w386),(1250,w392),(-1188,w393),(-1,w394),(73,w400),(-10,w401),(-46,w402),(-1,w403),(10,w409),(9,w411),(10,w418),(1251,w423),(1188,w426),(73,w431),(10,w433),(-1,w435),(10,w439),(-9,w440),(9,w441),(-10,w442)]
def D1366vu8s2 : LPoly := [(1,w444),(9,w448),(54,w454),(1,w458),(1,w461),(1,w465),(-9,w476),(935,w478),(1,w484),(55,w486),(10,w488),(55,w495),(1,w496),(-9,w499),(229,w501),(1,w506),(55,w514),(-9,w518),(1,w525),(1,w527),(1,w529),(10,w531),(1,w545),(-9,w547),(1,w551),(-9,w555),(-9,w559),(-220,w563),(1,w564),(-9,w572),(10,w579),(-1,w580),(9,w581),(-1,w582),(-1,w587),(-10,w588),(-220,w591),(-238,w593),(-1,w596),(-1,w597)]
def D1366vu8s3 : LPoly := [(-1,w598),(-1,w599),(10,w603),(-10,w604),(1188,w611),(-220,w612),(10,w618),(-1,w619),(-238,w623),(-10,w627),(72,w629),(-12915,w630),(-1,w631),(-10,w633),(1,w637),(-238,w638),(-55,w639),(-1,w640),(-220,w642),(-10,w645),(9,w650),(-1,w651),(10,w652),(-1,w653),(-1,w659),(-238,w662),(-220,w664),(-10,w667),(-1,w669),(9,w670),(-1,w671),(-1,w672),(1,w675),(-9,w680),(-10,w684),(55,w689),(1,w693),(-10,w694),(1,w698),(-9,w699)]
def D1366vu8s4 : LPoly := [(-220,w700),(-9,w701),(1,w705),(-9,w706),(-1188,w707),(-1,w708),(-9,w709),(-9,w711),(1,w713),(-10,w714),(1,w717),(-9,w723),(1,w726),(-10,w727),(-72,w728)]
def D1366vu8 : LPoly := ((D1366vu8s0 ++ D1366vu8s1) ++ (D1366vu8s2 ++ (D1366vu8s3 ++ D1366vu8s4)))
def D1366vu9s0 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(7,w19),(7,w31),(-28,w37),(7,w43),(120,w47),(-1,w48),(-1,w57),(7,w61),(1,w73),(1,w75),(1,w81),(33,w84),(27,w86),(9,w99),(168,w107),(34,w118),(1,w122),(1375,w125),(1,w128),(34,w133),(1,w144),(1,w146),(27,w155),(33,w157),(1,w160),(7,w209),(7,w211),(-28,w218),(1,w219),(120,w222),(1,w223),(1,w226),(-7,w228),(-28,w235),(-1,w236),(119,w239),(-1,w240)]
def D1366vu9s1 : LPoly := [(120,w246),(-7,w247),(7,w248),(1122,w254),(28,w255),(-27,w256),(-7,w261),(-120,w265),(1,w266),(-1,w269),(7,w271),(7,w274),(112,w278),(1,w279),(-7,w283),(1,w286),(9,w288),(27,w291),(35,w293),(34,w299),(176,w301),(1374,w306),(-1,w307),(1518,w309),(-1,w311),(1,w312),(34,w314),(1,w316),(-1,w319),(27,w321),(-33,w322),(35,w323),(-27,w324),(1,w325),(1,w326),(-6,w328),(176,w332),(1,w337),(1510,w340),(1,w343)]
def D1366vu9s2 : LPoly := [(1523,w354),(-9,w355),(9,w356),(168,w361),(41568,w366),(-168,w368),(-7,w369),(168,w371),(1,w374),(9,w376),(1523,w378),(29,w380),(1,w382),(-34,w386),(1,w389),(-1,w390),(1510,w392),(-1375,w393),(-6,w394),(1,w395),(-1,w396),(1,w397),(176,w400),(-34,w401),(-92,w402),(-7,w403),(1,w406),(35,w409),(27,w411),(34,w418),(1518,w423),(-1,w424),(1374,w426),(-1,w428),(1,w429),(176,w431),(34,w433),(-7,w435),(35,w439),(-27,w440)]
def D1366vu9s3 : LPoly := [(27,w441),(-33,w442),(1,w443),(9,w444),(-1,w445),(1,w446),(29,w448),(112,w454),(7,w458),(7,w461),(-1,w463),(6,w465),(-27,w476),(1122,w478),(1,w480),(7,w484),(120,w486),(33,w488),(-1,w494),(119,w495),(6,w496),(-1,w498),(-28,w499),(305,w501),(1,w503),(6,w506),(120,w514),(-28,w518),(1,w522),(7,w525),(7,w527),(6,w529),(33,w531),(-1,w540),(-1,w542),(6,w545),(-29,w547),(6,w551),(-28,w555),(-29,w559)]
def D1366vu9s4 : LPoly := [(-1,w560),(-330,w563),(6,w564),(-1,w568),(-1,w570),(-28,w572),(1,w576),(-1,w577),(33,w579),(-5,w580),(27,w581),(-6,w582),(-6,w587),(-34,w588),(1,w590),(-278,w591),(1,w592),(-333,w593),(1,w594),(-6,w596),(-7,w597),(-5,w598),(-6,w599),(34,w603),(-32,w604),(1,w608),(1375,w611),(-278,w612),(1,w613),(1,w614),(34,w618),(-7,w619),(-333,w623),(-1,w624),(-32,w627),(168,w629),(-9383,w630),(-7,w631),(-32,w633),(1,w634)]
def D1366vu9s5 : LPoly := [(-1,w636),(9,w637),(-333,w638),(-120,w639),(-7,w640),(-278,w642),(-32,w645),(27,w650),(-6,w651),(33,w652),(-5,w653),(1,w655),(1,w657),(-6,w659),(1,w661),(-333,w662),(1,w663),(-278,w664),(1,w665),(-34,w667),(-6,w669),(28,w670),(-6,w671),(-5,w672),(-1,w673),(7,w675),(-1,w679),(-28,w680),(-1,w681),(-1,w683),(-34,w684),(-1,w685),(-1,w688),(120,w689),(-1,w690),(7,w693),(-33,w694),(6,w698),(-28,w699),(-330,w700)]
def D1366vu9s6 : LPoly := [(-27,w701),(-1,w704),(7,w705),(-29,w706),(-1375,w707),(-9,w708),(-27,w709),(-28,w711),(6,w713),(-33,w714),(-1,w716),(7,w717),(-1,w719),(-1,w721),(-1,w722),(-29,w723),(-1,w724),(-1,w725),(6,w726),(-34,w727),(-168,w728),(-1,w729),(-1,w730),(-1,w731),(-1,w732),(-1,w734)]
def D1366vu9 : LPoly := ((D1366vu9s0 ++ (D1366vu9s1 ++ D1366vu9s2)) ++ ((D1366vu9s3 ++ D1366vu9s4) ++ (D1366vu9s5 ++ D1366vu9s6)))
def D1366vu10s0 : LPoly := [(-5,w11),(-4,w14),(-4,w17),(16,w19),(16,w31),(1,w33),(-35,w37),(1,w39),(16,w43),(1,w44),(126,w47),(-4,w48),(1,w54),(-4,w57),(1,w59),(15,w61),(1,w70),(5,w73),(5,w75),(1,w80),(5,w81),(42,w84),(31,w86),(1,w89),(25,w99),(178,w107),(48,w118),(5,w122),(820,w125),(5,w128),(48,w133),(5,w144),(5,w146),(1,w152),(31,w155),(42,w157),(5,w160),(1,w162),(16,w209),(16,w211)]
def D1366vu10s1 : LPoly := [(-35,w218),(5,w219),(126,w222),(4,w223),(4,w226),(-16,w228),(-34,w235),(-5,w236),(120,w239),(-4,w240),(126,w246),(-16,w247),(15,w248),(-1,w249),(714,w254),(35,w255),(-30,w256),(-1,w257),(-16,w261),(-1,w262),(-126,w265),(4,w266),(-4,w269),(15,w271),(15,w274),(-1,w275),(105,w278),(4,w279),(-1,w281),(-15,w283),(5,w286),(26,w288),(31,w291),(52,w293),(48,w299),(198,w301),(-1,w302),(815,w306),(-5,w307),(978,w309)]
def D1366vu10s2 : LPoly := [(-5,w311),(5,w312),(48,w314),(4,w316),(-1,w318),(-5,w319),(31,w321),(-42,w322),(52,w323),(-31,w324),(3,w325),(5,w326),(-1,w327),(-12,w328),(198,w332),(1,w334),(5,w337),(956,w340),(5,w343),(985,w354),(-25,w355),(25,w356),(178,w361),(16079,w366),(-178,w368),(-16,w369),(178,w371),(7,w374),(25,w376),(985,w378),(40,w380),(5,w382),(-48,w386),(5,w389),(-5,w390),(956,w392),(-820,w393),(-12,w394),(5,w395),(-5,w396)]
def D1366vu10s3 : LPoly := [(5,w397),(1,w398),(198,w400),(-48,w401),(-91,w402),(-16,w403),(5,w406),(52,w409),(31,w411),(48,w418),(978,w423),(-5,w424),(815,w426),(-5,w428),(5,w429),(198,w431),(48,w433),(-15,w435),(-1,w437),(52,w439),(-31,w440),(31,w441),(-42,w442),(4,w443),(26,w444),(-5,w445),(5,w446),(-1,w447),(40,w448),(105,w454),(15,w458),(1,w460),(15,w461),(1,w462),(-4,w463),(10,w465),(-30,w476),(714,w478),(5,w480),(15,w484)]
def D1366vu10s4 : LPoly := [(126,w486),(42,w488),(-4,w494),(120,w495),(10,w496),(-5,w498),(-34,w499),(193,w501),(5,w503),(10,w506),(126,w514),(-35,w518),(1,w520),(5,w522),(16,w525),(1,w526),(16,w527),(10,w529),(42,w531),(1,w533),(1,w535),(-4,w540),(-4,w542),(11,w545),(-40,w547),(10,w551),(1,w552),(-35,w555),(1,w556),(-40,w559),(-4,w560),(-252,w563),(10,w564),(1,w566),(-4,w568),(-4,w570),(-35,w572),(1,w574),(-1,w575),(5,w576)]
def D1366vu10s5 : LPoly := [(-5,w577),(42,w579),(-5,w580),(31,w581),(-10,w582),(-1,w583),(1,w584),(-1,w585),(-10,w587),(-46,w588),(5,w590),(-162,w591),(5,w592),(-231,w593),(4,w594),(-10,w596),(-16,w597),(-5,w598),(-10,w599),(-1,w600),(48,w603),(-37,w604),(5,w608),(-1,w609),(820,w611),(-162,w612),(4,w613),(5,w614),(-1,w615),(-1,w616),(48,w618),(-15,w619),(-1,w620),(-231,w623),(-5,w624),(-37,w627),(178,w629),(-3662,w630),(-16,w631),(-37,w633)]
def D1366vu10s6 : LPoly := [(5,w634),(-5,w636),(25,w637),(-231,w638),(-126,w639),(-16,w640),(-1,w641),(-162,w642),(-1,w643),(-37,w645),(1,w647),(-1,w648),(31,w650),(-10,w651),(42,w652),(-5,w653),(-1,w654),(5,w655),(1,w656),(4,w657),(-10,w659),(5,w661),(-231,w662),(5,w663),(-162,w664),(4,w665),(1,w666),(-46,w667),(-10,w669),(35,w670),(-10,w671),(-5,w672),(-5,w673),(-1,w674),(15,w675),(1,w677),(-1,w678),(-4,w679),(-35,w680),(-5,w681)]
def D1366vu10s7 : LPoly := [(1,w682),(-4,w683),(-48,w684),(-4,w685),(1,w686),(-1,w687),(-4,w688),(126,w689),(-5,w690),(1,w692),(16,w693),(-42,w694),(1,w697),(10,w698),(-35,w699),(-252,w700),(-31,w701),(-1,w702),(1,w703),(-4,w704),(16,w705),(-40,w706),(-820,w707),(-25,w708),(-31,w709),(1,w710),(-35,w711),(1,w712),(10,w713),(-42,w714),(-5,w716),(16,w717),(-4,w719),(-1,w720),(-5,w721),(-4,w722),(-40,w723),(-5,w724),(-5,w725),(11,w726)]
def D1366vu10s8 : LPoly := [(-48,w727),(-178,w728),(-5,w729),(-5,w730),(-4,w731),(-4,w732),(-1,w733),(-5,w734)]
def D1366vu10 : LPoly := (((D1366vu10s0 ++ D1366vu10s1) ++ (D1366vu10s2 ++ D1366vu10s3)) ++ ((D1366vu10s4 ++ D1366vu10s5) ++ (D1366vu10s6 ++ (D1366vu10s7 ++ D1366vu10s8))))
def D1366vu11s0 : LPoly := [(-7,w11),(-4,w14),(-4,w17),(13,w19),(14,w31),(3,w33),(-15,w37),(1,w39),(14,w43),(2,w44),(56,w47),(-3,w48),(2,w54),(-3,w57),(2,w59),(10,w61),(1,w68),(4,w70),(5,w73),(6,w75),(2,w80),(6,w81),(20,w84),(14,w86),(2,w89),(23,w99),(1,w104),(77,w107),(1,w110),(29,w118),(1,w119),(5,w122),(219,w125),(5,w128),(1,w131),(29,w133),(1,w141),(6,w144),(5,w146),(2,w152)]
def D1366vu11s1 : LPoly := [(14,w155),(20,w157),(6,w160),(2,w162),(13,w209),(13,w211),(-15,w218),(7,w219),(57,w222),(4,w223),(4,w226),(-13,w228),(-12,w235),(-6,w236),(46,w239),(-3,w240),(56,w246),(-14,w247),(11,w248),(-3,w249),(204,w254),(15,w255),(-9,w256),(-1,w257),(-14,w261),(-2,w262),(-56,w265),(3,w266),(-3,w269),(9,w271),(11,w274),(-2,w275),(36,w278),(3,w279),(-2,w281),(-10,w283),(6,w286),(26,w288),(14,w291),(33,w293)]
def D1366vu11s2 : LPoly := [(28,w299),(-1,w300),(94,w301),(-4,w302),(213,w306),(-5,w307),(302,w309),(-6,w311),(7,w312),(28,w314),(5,w316),(-2,w318),(-6,w319),(14,w321),(-20,w322),(33,w323),(-14,w324),(3,w325),(6,w326),(-2,w327),(-10,w328),(95,w332),(4,w334),(6,w337),(276,w340),(6,w343),(306,w354),(-23,w355),(23,w356),(77,w361),(-1,w362),(3020,w366),(-77,w368),(-13,w369),(77,w371),(-1,w373),(13,w374),(23,w376),(306,w378),(21,w380)]
def D1366vu11s3 : LPoly := [(6,w382),(-29,w386),(-1,w387),(6,w389),(-5,w390),(276,w392),(-219,w393),(-10,w394),(6,w395),(-5,w396),(7,w397),(4,w398),(-1,w399),(95,w400),(-29,w401),(-41,w402),(-13,w403),(6,w406),(33,w409),(14,w411),(28,w418),(-1,w419),(302,w423),(-6,w424),(213,w426),(-5,w428),(6,w429),(94,w431),(28,w433),(-9,w435),(-2,w437),(33,w439),(-14,w440),(14,w441),(-20,w442),(5,w443),(26,w444),(-6,w445),(6,w446),(-2,w447)]
def D1366vu11s4 : LPoly := [(21,w448),(36,w454),(1,w456),(11,w458),(2,w460),(9,w461),(2,w462),(-3,w463),(6,w465),(-9,w476),(204,w478),(5,w480),(11,w484),(56,w486),(20,w488),(1,w490),(-3,w494),(46,w495),(6,w496),(1,w497),(-6,w498),(-12,w499),(49,w501),(5,w503),(6,w506),(57,w514),(1,w516),(-15,w518),(2,w520),(5,w522),(13,w525),(2,w526),(13,w527),(6,w529),(20,w531),(2,w533),(2,w535),(-4,w540),(-4,w542),(6,w545)]
def D1366vu11s5 : LPoly := [(-22,w547),(4,w551),(2,w552),(-15,w555),(1,w556),(-22,w559),(-4,w560),(-84,w563),(4,w564),(1,w566),(-3,w568),(-4,w570),(-15,w572),(2,w574),(-1,w575),(6,w576),(-5,w577),(20,w579),(-1,w580),(14,w581),(-6,w582),(-2,w583),(2,w584),(-2,w585),(-6,w587),(-24,w588),(5,w590),(-37,w591),(6,w592),(-73,w593),(4,w594),(1,w595),(-6,w596),(-14,w597),(-1,w598),(-6,w599),(-1,w600),(29,w603),(-14,w604),(1,w605)]
def D1366vu11s6 : LPoly := [(-1,w606),(5,w608),(-1,w609),(219,w611),(-37,w612),(3,w613),(5,w614),(-1,w615),(-3,w616),(1,w617),(29,w618),(-10,w619),(-2,w620),(-73,w623),(-5,w624),(1,w626),(-14,w627),(77,w629),(-658,w630),(-13,w631),(1,w632),(-14,w633),(7,w634),(-5,w636),(23,w637),(-73,w638),(-56,w639),(-14,w640),(-1,w641),(-37,w642),(-1,w643),(-1,w644),(-14,w645),(2,w647),(-1,w648),(14,w650),(-6,w651),(20,w652),(-1,w653),(-1,w654)]
def D1366vu11s7 : LPoly := [(6,w655),(2,w656),(3,w657),(-6,w659),(6,w661),(-73,w662),(5,w663),(-37,w664),(4,w665),(4,w666),(-24,w667),(1,w668),(-6,w669),(15,w670),(-6,w671),(-1,w672),(-5,w673),(-1,w674),(10,w675),(-1,w676),(2,w677),(-2,w678),(-3,w679),(-15,w680),(-6,w681),(2,w682),(-4,w683),(-29,w684),(-3,w685),(1,w686),(-2,w687),(-3,w688),(56,w689),(-5,w690),(2,w692),(14,w693),(-20,w694),(-1,w695),(1,w697),(4,w698)]
def D1366vu11s8 : LPoly := [(-15,w699),(-84,w700),(-14,w701),(-4,w702),(3,w703),(-4,w704),(14,w705),(-22,w706),(-219,w707),(-23,w708),(-14,w709),(1,w710),(-15,w711),(2,w712),(4,w713),(-20,w714),(-1,w715),(-5,w716),(13,w717),(-1,w718),(-4,w719),(-2,w720),(-5,w721),(-4,w722),(-22,w723),(-6,w724),(-7,w725),(6,w726),(-29,w727),(-77,w728),(-6,w729),(-6,w730),(-4,w731),(-4,w732),(-2,w733),(-5,w734),(-1,w735),(-1,w736)]
def D1366vu11 : LPoly := (((D1366vu11s0 ++ D1366vu11s1) ++ (D1366vu11s2 ++ D1366vu11s3)) ++ ((D1366vu11s4 ++ D1366vu11s5) ++ (D1366vu11s6 ++ (D1366vu11s7 ++ D1366vu11s8))))
def D1366vu12s0 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(4,w31),(1,w33),(-1,w37),(4,w43),(1,w44),(7,w47),(1,w54),(1,w59),(1,w61),(1,w68),(2,w70),(1,w73),(2,w75),(1,w80),(2,w81),(2,w84),(2,w86),(1,w89),(6,w99),(1,w101),(1,w104),(9,w107),(1,w110),(6,w118),(1,w119),(1,w122),(18,w125),(1,w128),(1,w131),(6,w133),(1,w141),(2,w144),(1,w146),(1,w152),(2,w155),(2,w157)]
def D1366vu12s1 : LPoly := [(2,w160),(1,w162),(3,w209),(3,w211),(-2,w218),(2,w219),(9,w222),(1,w223),(1,w226),(-3,w228),(3,w239),(8,w246),(-4,w247),(2,w248),(-1,w249),(17,w254),(1,w255),(1,w258),(-4,w261),(-1,w262),(-7,w265),(2,w274),(-1,w275),(2,w278),(-1,w281),(-1,w283),(2,w286),(7,w288),(2,w291),(7,w293),(5,w299),(-1,w300),(15,w301),(-2,w302),(16,w306),(-1,w307),(34,w309),(-2,w311),(3,w312),(5,w314)]
def D1366vu12s2 : LPoly := [(2,w316),(-1,w318),(-2,w319),(2,w321),(-2,w322),(7,w323),(-2,w324),(1,w325),(2,w326),(-1,w327),(-3,w328),(15,w332),(2,w334),(2,w337),(24,w340),(2,w343),(35,w354),(-6,w355),(5,w356),(-1,w357),(10,w361),(-1,w362),(196,w366),(-9,w368),(-3,w369),(10,w371),(-1,w373),(5,w374),(5,w376),(35,w378),(2,w380),(2,w382),(-6,w386),(-1,w387),(2,w389),(-1,w390),(24,w392),(-18,w393),(-3,w394),(2,w395)]
def D1366vu12s3 : LPoly := [(-1,w396),(3,w397),(2,w398),(-1,w399),(15,w400),(-6,w401),(-6,w402),(-3,w403),(2,w406),(7,w409),(2,w411),(5,w418),(-1,w419),(34,w423),(-2,w424),(16,w426),(-1,w428),(2,w429),(15,w431),(5,w433),(-1,w437),(7,w439),(-2,w440),(2,w441),(-2,w442),(2,w443),(7,w444),(-2,w445),(2,w446),(-1,w447),(2,w448),(2,w454),(1,w456),(2,w458),(1,w460),(1,w462),(1,w465),(17,w478),(1,w480),(1,w482)]
def D1366vu12s4 : LPoly := [(2,w484),(8,w486),(2,w488),(1,w490),(3,w495),(1,w496),(1,w497),(3,w501),(1,w503),(1,w506),(9,w514),(1,w516),(-2,w518),(1,w520),(1,w522),(3,w525),(1,w526),(3,w527),(1,w529),(2,w531),(1,w533),(1,w535),(-1,w540),(-1,w542),(1,w545),(-4,w547),(-1,w555),(-4,w559),(-1,w560),(-8,w563),(-1,w570),(-1,w572),(1,w574),(2,w576),(-1,w577),(2,w579),(2,w581),(-1,w582),(-1,w583),(1,w584)]
def D1366vu12s5 : LPoly := [(-1,w585),(-1,w587),(-4,w588),(1,w590),(-2,w591),(2,w592),(-8,w593),(1,w594),(1,w595),(-1,w596),(-4,w597),(-1,w599),(6,w603),(-1,w604),(1,w605),(1,w608),(18,w611),(-2,w612),(1,w614),(-1,w616),(1,w617),(6,w618),(-1,w619),(-1,w620),(-8,w623),(-1,w624),(1,w626),(-1,w627),(9,w629),(-38,w630),(-3,w631),(1,w632),(-1,w633),(2,w634),(1,w635),(-1,w636),(6,w637),(-8,w638),(-7,w639),(-4,w640)]
def D1366vu12s6 : LPoly := [(-2,w642),(-1,w645),(1,w647),(2,w650),(-1,w651),(2,w652),(2,w655),(1,w656),(-1,w659),(2,w661),(-8,w662),(1,w663),(-2,w664),(1,w665),(2,w666),(-4,w667),(1,w668),(-1,w669),(1,w670),(-1,w671),(-1,w673),(1,w675),(-1,w676),(1,w677),(-1,w678),(-1,w680),(-2,w681),(1,w682),(-1,w683),(-6,w684),(-1,w687),(7,w689),(-1,w690),(-1,w691),(1,w692),(4,w693),(-2,w694),(-1,w695),(-1,w699),(-8,w700)]
def D1366vu12s7 : LPoly := [(-2,w701),(-2,w702),(1,w703),(-1,w704),(4,w705),(-4,w706),(-18,w707),(-6,w708),(-2,w709),(-1,w711),(-2,w714),(-1,w715),(-1,w716),(3,w717),(-1,w718),(-1,w719),(-1,w720),(-1,w721),(-1,w722),(-4,w723),(-2,w724),(-2,w725),(1,w726),(-6,w727),(-9,w728),(-2,w729),(-2,w730),(-1,w731),(-1,w732),(-1,w733),(-1,w734),(-1,w735),(-1,w736)]
def D1366vu12 : LPoly := (((D1366vu12s0 ++ D1366vu12s1) ++ (D1366vu12s2 ++ D1366vu12s3)) ++ ((D1366vu12s4 ++ D1366vu12s5) ++ (D1366vu12s6 ++ D1366vu12s7)))
def D1366v : UPoly := [(1,[(1,w366)]),(2,[(29,w366),(-1,w630)]),(3,[(360,w366),(-25,w630)]),(4,D1366vu4),(5,D1366vu5),(6,D1366vu6),(7,D1366vu7),(8,D1366vu8),(9,D1366vu9),(10,D1366vu10),(11,D1366vu11),(12,D1366vu12)]
def D1466vu4 : LPoly := [(1,w29),(261,w106),(-1,w245),(-1,w254),(-1,w306),(-1,w309),(1,w339),(-1,w340),(-1,w354),(-2508,w366),(-1,w378),(-1,w392),(-1,w423),(-1,w426),(-1,w478),(-1,w487)]
def D1466vu5 : LPoly := [(19,w29),(1,w36),(1,w72),(1,w74),(1,w94),(1,w98),(1483,w106),(1,w113),(1,w124),(1,w143),(1,w145),(1,w173),(-1,w233),(-19,w245),(-17,w254),(-19,w306),(-19,w309),(19,w339),(-19,w340),(-19,w354),(-10801,w366),(-19,w378),(-19,w392),(-19,w423),(-19,w426),(-17,w478),(-19,w487)]
def D1466vu6s0 : LPoly := [(1,w8),(144,w29),(14,w36),(15,w72),(15,w74),(15,w94),(1,w97),(15,w98),(5011,w106),(15,w113),(15,w124),(15,w143),(15,w145),(14,w173),(-1,w215),(-1,w222),(-15,w233),(-1,w239),(-144,w245),(-1,w246),(-119,w254),(-1,w278),(-1,w301),(-145,w306),(-145,w309),(1,w330),(-1,w332),(144,w339),(-144,w340),(-1,w353),(-145,w354),(-1,w361),(1,w364),(-29860,w366),(-1,w371),(-145,w378),(-1,w379),(-144,w392),(-1,w400),(-145,w423)]
def D1466vu6s1 : LPoly := [(-145,w426),(-1,w431),(-1,w454),(1,w467),(-119,w478),(-1,w486),(-144,w487),(-1,w495),(-1,w514),(-1,w521)]
def D1466vu6 : LPoly := (D1466vu6s0 ++ D1466vu6s1)
def D1466vu7s0 : LPoly := [(14,w8),(1,w9),(1,w13),(1,w22),(1,w25),(1,w27),(559,w29),(1,w30),(1,w35),(78,w36),(1,w42),(1,w52),(1,w56),(-1,w66),(1,w69),(84,w72),(86,w74),(1,w91),(84,w94),(12,w97),(86,w98),(1,w103),(10341,w106),(1,w109),(86,w113),(84,w124),(1,w132),(86,w143),(84,w145),(1,w148),(1,w164),(78,w173),(1,w177),(1,w181),(1,w189),(-1,w205),(-14,w215),(-1,w217),(1,w218),(-12,w222)]
def D1466vu7s1 : LPoly := [(-85,w233),(-1,w234),(1,w235),(-12,w239),(-1,w241),(-1,w244),(-559,w245),(-12,w246),(-1,w253),(-442,w254),(1,w256),(-1,w260),(-1,w273),(-12,w278),(-1,w284),(1,w290),(-1,w291),(1,w292),(-1,w293),(1,w298),(-1,w299),(-14,w301),(-572,w306),(-572,w309),(-1,w314),(-1,w321),(-1,w323),(11,w330),(1,w331),(-14,w332),(559,w339),(-559,w340),(1,w346),(-1,w352),(-12,w353),(-572,w354),(-14,w361),(14,w364),(-53314,w366),(-14,w371)]
def D1466vu7s2 : LPoly := [(-572,w378),(-12,w379),(-559,w392),(-14,w400),(1,w408),(-1,w409),(1,w410),(-1,w411),(-1,w418),(-572,w423),(-572,w426),(-14,w431),(-1,w433),(1,w434),(-1,w439),(-1,w441),(-12,w454),(-1,w459),(12,w467),(-1,w472),(1,w476),(-1,w477),(-442,w478),(-1,w479),(-12,w486),(-559,w487),(-1,w492),(-12,w495),(1,w499),(-1,w500),(-12,w514),(1,w518),(-1,w519),(-14,w521)]
def D1466vu7 : LPoly := (D1466vu7s0 ++ (D1466vu7s1 ++ D1466vu7s2))
def D1466vu8s0 : LPoly := [(72,w8),(10,w9),(-1,w10),(9,w13),(10,w22),(-1,w23),(9,w25),(9,w27),(1,w28),(1188,w29),(9,w30),(9,w35),(220,w36),(-1,w38),(10,w42),(10,w52),(9,w56),(1,w64),(1,w65),(-9,w66),(1,w67),(10,w69),(220,w72),(238,w74),(1,w77),(1,w83),(1,w85),(10,w91),(220,w94),(1,w96),(55,w97),(238,w98),(10,w103),(1,w105),(12915,w106),(10,w109),(238,w113),(1,w117),(220,w124),(10,w132)]
def D1466vu8s1 : LPoly := [(1,w137),(1,w138),(1,w139),(1,w140),(238,w143),(220,w145),(10,w148),(1,w149),(1,w154),(1,w156),(9,w164),(-1,w172),(220,w173),(9,w177),(9,w181),(-1,w185),(9,w189),(-1,w191),(-10,w205),(-1,w207),(-1,w209),(-1,w211),(-72,w215),(-10,w217),(9,w218),(-55,w222),(-1,w229),(-229,w233),(-10,w234),(9,w235),(-1,w238),(-54,w239),(-9,w241),(-1,w243),(-10,w244),(-1188,w245),(-55,w246),(-1,w248),(-9,w253),(-935,w254)]
def D1466vu8s2 : LPoly := [(9,w256),(-10,w260),(-1,w267),(-1,w271),(-10,w273),(-1,w274),(-55,w278),(-9,w284),(-1,w288),(10,w290),(-9,w291),(9,w292),(-10,w293),(1,w297),(9,w298),(-10,w299),(-73,w301),(-1250,w306),(-1252,w309),(-10,w314),(-1,w315),(-9,w321),(-10,w323),(1,w329),(46,w330),(10,w331),(-72,w332),(1,w338),(1188,w339),(-1188,w340),(10,w346),(-1,w347),(-1,w351),(-9,w352),(-55,w353),(-1251,w354),(-1,w356),(-73,w361),(1,w363),(72,w364)]
def D1466vu8s3 : LPoly := [(-1,w365),(-60386,w366),(-1,w367),(-73,w371),(-1,w376),(1,w377),(-1251,w378),(-55,w379),(-1,w381),(-1,w385),(-1188,w392),(-72,w400),(1,w404),(9,w408),(-10,w409),(10,w410),(-9,w411),(-1,w417),(-10,w418),(-1252,w423),(-1250,w426),(-73,w431),(-10,w433),(9,w434),(-10,w439),(-9,w441),(-1,w444),(1,w449),(-55,w454),(-1,w458),(-10,w459),(-1,w461),(55,w467),(1,w471),(-10,w472),(9,w476),(-9,w477),(-935,w478),(-9,w479),(-1,w484)]
def D1466vu8s4 : LPoly := [(1,w485),(-55,w486),(-1188,w487),(-1,w489),(-9,w492),(-54,w495),(9,w499),(-10,w500),(1,w508),(-55,w514),(9,w518),(-10,w519),(-72,w521),(-1,w525),(-1,w527)]
def D1466vu8 : LPoly := ((D1466vu8s0 ++ D1466vu8s1) ++ (D1466vu8s2 ++ (D1466vu8s3 ++ D1466vu8s4)))
def D1466vu9s0 : LPoly := [(1,w2),(1,w4),(1,w5),(1,w6),(1,w7),(168,w8),(34,w9),(-6,w10),(1,w12),(29,w13),(1,w15),(1,w20),(33,w22),(-6,w23),(28,w25),(27,w27),(9,w28),(1375,w29),(29,w30),(1,w32),(27,w35),(330,w36),(-6,w38),(33,w42),(1,w46),(1,w51),(34,w52),(1,w53),(1,w55),(28,w56),(1,w63),(5,w64),(6,w65),(-28,w66),(6,w67),(34,w69),(-1,w71),(278,w72),(333,w74),(6,w77)]
def D1466vu9s1 : LPoly := [(-1,w79),(5,w83),(6,w85),(32,w91),(278,w94),(7,w96),(120,w97),(333,w98),(1,w100),(-1,w102),(32,w103),(7,w105),(9383,w106),(32,w109),(1,w112),(333,w113),(7,w117),(-1,w123),(278,w124),(32,w132),(6,w137),(5,w138),(7,w139),(6,w140),(-1,w142),(333,w143),(278,w145),(34,w148),(6,w149),(6,w154),(5,w156),(1,w159),(28,w164),(1,w166),(1,w168),(-6,w172),(330,w173),(1,w176),(29,w177),(28,w181)]
def D1466vu9s2 : LPoly := [(-6,w185),(29,w189),(-6,w191),(1,w194),(1,w196),(-33,w205),(-1,w206),(-6,w207),(-7,w209),(-7,w211),(-1,w212),(-1,w213),(-1,w214),(-168,w215),(-34,w217),(28,w218),(-1,w221),(-120,w222),(-1,w224),(-6,w229),(-1,w230),(-1,w231),(-305,w233),(-33,w234),(27,w235),(1,w236),(-6,w238),(-112,w239),(1,w240),(-27,w241),(-9,w243),(-33,w244),(-1375,w245),(-120,w246),(-7,w248),(-1,w252),(-27,w253),(-1122,w254),(28,w256),(-33,w260)]
def D1466vu9s3 : LPoly := [(-1,w264),(-6,w267),(1,w269),(-7,w271),(-34,w273),(-7,w274),(-1,w277),(-119,w278),(-29,w284),(-1,w286),(1,w287),(-9,w288),(-1,w289),(33,w290),(-27,w291),(27,w292),(-34,w293),(7,w297),(28,w298),(-35,w299),(-176,w301),(-1,w303),(1,w304),(1,w305),(-1510,w306),(1,w308),(-1523,w309),(1,w310),(-35,w314),(-7,w315),(1,w317),(-27,w321),(-34,w323),(-1,w326),(7,w329),(92,w330),(34,w331),(-168,w332),(-1,w335),(1,w336)]
def D1466vu9s4 : LPoly := [(-1,w337),(6,w338),(1375,w339),(-1374,w340),(1,w341),(1,w342),(-1,w343),(34,w346),(-7,w347),(-1,w350),(-7,w351),(-29,w352),(-120,w353),(-1518,w354),(-9,w356),(-1,w358),(1,w360),(-176,w361),(7,w363),(168,w364),(-7,w365),(-41568,w366),(-7,w367),(-176,w371),(1,w372),(-9,w376),(9,w377),(-1518,w378),(-120,w379),(-7,w381),(-7,w385),(-1,w389),(1,w391),(-1374,w392),(-1,w395),(-168,w400),(6,w404),(-1,w406),(-1,w407),(27,w408)]
def D1466vu9s5 : LPoly := [(-34,w409),(33,w410),(-27,w411),(1,w413),(1,w415),(-1,w416),(-7,w417),(-35,w418),(-1,w420),(1,w421),(1,w422),(-1523,w423),(1,w425),(-1510,w426),(1,w427),(-176,w431),(-35,w433),(28,w434),(-34,w439),(-27,w441),(-9,w444),(-1,w446),(7,w449),(-1,w453),(-119,w454),(-1,w455),(-7,w458),(-34,w459),(-7,w461),(1,w463),(-1,w466),(120,w467),(-1,w468),(7,w471),(-33,w472),(28,w476),(-28,w477),(-1122,w478),(-27,w479),(-7,w484)]
def D1466vu9s6 : LPoly := [(7,w485),(-120,w486),(-1375,w487),(-9,w489),(-27,w492),(1,w494),(-112,w495),(1,w498),(27,w499),(-33,w500),(-1,w505),(7,w508),(-1,w510),(-1,w512),(-1,w513),(-120,w514),(-1,w515),(-1,w517),(28,w518),(-34,w519),(-168,w521),(-1,w523),(-1,w524),(-7,w525),(-7,w527),(-1,w530)]
def D1466vu9 : LPoly := ((D1466vu9s0 ++ (D1466vu9s1 ++ D1466vu9s2)) ++ ((D1466vu9s3 ++ D1466vu9s4) ++ (D1466vu9s5 ++ D1466vu9s6)))
def D1466vu10s0 : LPoly := [(5,w2),(1,w3),(4,w4),(4,w5),(5,w6),(5,w7),(178,w8),(48,w9),(-11,w10),(5,w12),(40,w13),(5,w15),(1,w16),(5,w20),(42,w22),(-10,w23),(-1,w24),(35,w25),(-1,w26),(31,w27),(25,w28),(820,w29),(40,w30),(4,w32),(1,w34),(31,w35),(252,w36),(-10,w38),(42,w42),(5,w46),(1,w49),(-1,w50),(4,w51),(48,w52),(4,w53),(5,w55),(35,w56),(1,w58),(1,w62),(5,w63)]
def D1466vu10s1 : LPoly := [(5,w64),(10,w65),(-35,w66),(10,w67),(46,w69),(-4,w71),(162,w72),(231,w74),(10,w77),(-4,w79),(1,w82),(5,w83),(10,w85),(1,w88),(37,w91),(1,w93),(162,w94),(1,w95),(16,w96),(126,w97),(231,w98),(5,w100),(-5,w102),(37,w103),(16,w105),(3662,w106),(37,w109),(5,w112),(231,w113),(1,w116),(15,w117),(1,w120),(1,w121),(-4,w123),(162,w124),(1,w127),(37,w132),(1,w136),(10,w137),(5,w138)]
def D1466vu10s2 : LPoly := [(16,w139),(10,w140),(-4,w142),(231,w143),(162,w145),(46,w148),(10,w149),(1,w151),(1,w153),(10,w154),(5,w156),(5,w159),(1,w161),(35,w164),(4,w166),(4,w168),(-1,w170),(-10,w172),(252,w173),(4,w176),(40,w177),(-1,w180),(35,w181),(-1,w184),(-10,w185),(40,w189),(-11,w191),(4,w194),(4,w196),(-1,w201),(-1,w203),(-42,w205),(-5,w206),(-10,w207),(-1,w208),(-15,w209),(-1,w210),(-15,w211),(-5,w212),(-5,w213)]
def D1466vu10s3 : LPoly := [(-5,w214),(-178,w215),(-1,w216),(-48,w217),(35,w218),(-5,w221),(-126,w222),(-5,w224),(-1,w225),(-10,w229),(-5,w230),(-5,w231),(-193,w233),(-42,w234),(30,w235),(5,w236),(-10,w238),(-105,w239),(4,w240),(-31,w241),(-25,w243),(-42,w244),(-820,w245),(-126,w246),(-16,w248),(-1,w251),(-5,w252),(-31,w253),(-714,w254),(34,w256),(-42,w260),(-5,w264),(-10,w267),(-1,w268),(4,w269),(-1,w270),(-15,w271),(-1,w272),(-48,w273),(-16,w274)]
def D1466vu10s4 : LPoly := [(-5,w277),(-120,w278),(-1,w280),(-40,w284),(1,w285),(-5,w286),(5,w287),(-25,w288),(-4,w289),(42,w290),(-31,w291),(31,w292),(-48,w293),(-1,w294),(1,w295),(-1,w296),(15,w297),(35,w298),(-52,w299),(-198,w301),(-5,w303),(5,w304),(4,w305),(-956,w306),(5,w308),(-985,w309),(4,w310),(-52,w314),(-16,w315),(4,w317),(-1,w320),(-31,w321),(-48,w323),(-5,w326),(16,w329),(91,w330),(48,w331),(-178,w332),(-1,w334),(-5,w335)]
def D1466vu10s5 : LPoly := [(5,w336),(-5,w337),(12,w338),(820,w339),(-815,w340),(4,w341),(5,w342),(-5,w343),(-1,w344),(48,w346),(-15,w347),(-1,w348),(-5,w350),(-16,w351),(-40,w352),(-126,w353),(-978,w354),(-26,w356),(-7,w358),(5,w360),(-198,w361),(16,w363),(178,w364),(-16,w365),(-16079,w366),(-16,w367),(-198,w371),(5,w372),(-26,w376),(25,w377),(-978,w378),(-126,w379),(-16,w381),(-1,w384),(-15,w385),(-1,w388),(-5,w389),(4,w391),(-815,w392),(-5,w395)]
def D1466vu10s6 : LPoly := [(-1,w398),(-178,w400),(12,w404),(1,w405),(-5,w406),(-3,w407),(31,w408),(-48,w409),(42,w410),(-31,w411),(-1,w412),(5,w413),(1,w414),(4,w415),(-4,w416),(-16,w417),(-52,w418),(-5,w420),(5,w421),(4,w422),(-985,w423),(5,w425),(-956,w426),(4,w427),(1,w430),(-198,w431),(-52,w433),(35,w434),(-1,w436),(-1,w438),(-48,w439),(-31,w441),(-25,w444),(-5,w446),(15,w449),(1,w451),(-1,w452),(-4,w453),(-120,w454),(-5,w455)]
def D1466vu10s7 : LPoly := [(1,w457),(-16,w458),(-48,w459),(-15,w461),(4,w463),(-1,w464),(-4,w466),(126,w467),(-5,w468),(1,w470),(16,w471),(-42,w472),(1,w475),(34,w476),(-35,w477),(-714,w478),(-31,w479),(-1,w481),(1,w483),(-16,w484),(16,w485),(-126,w486),(-820,w487),(-25,w489),(-31,w492),(4,w494),(-105,w495),(5,w498),(30,w499),(-42,w500),(-5,w505),(16,w508),(-4,w510),(-1,w511),(-5,w512),(-4,w513),(-126,w514),(-5,w515),(-5,w517),(35,w518)]
def D1466vu10s8 : LPoly := [(-48,w519),(-178,w521),(-5,w523),(-5,w524),(-15,w525),(-15,w527),(-1,w528),(-5,w530)]
def D1466vu10 : LPoly := (((D1466vu10s0 ++ D1466vu10s1) ++ (D1466vu10s2 ++ D1466vu10s3)) ++ ((D1466vu10s4 ++ D1466vu10s5) ++ (D1466vu10s6 ++ (D1466vu10s7 ++ D1466vu10s8))))
def D1466vu11s0 : LPoly := [(1,w0),(1,w1),(5,w2),(2,w3),(4,w4),(4,w5),(6,w6),(6,w7),(77,w8),(29,w9),(-6,w10),(6,w12),(22,w13),(5,w15),(2,w16),(1,w18),(5,w20),(1,w21),(20,w22),(-4,w23),(-2,w24),(15,w25),(-1,w26),(14,w27),(23,w28),(219,w29),(22,w30),(4,w32),(4,w34),(14,w35),(84,w36),(-4,w38),(1,w41),(20,w42),(5,w46),(2,w49),(-1,w50),(3,w51),(29,w52),(4,w53)]
def D1466vu11s1 : LPoly := [(6,w55),(15,w56),(2,w58),(1,w60),(1,w62),(5,w63),(1,w64),(6,w65),(-15,w66),(6,w67),(24,w69),(-4,w71),(37,w72),(73,w74),(6,w77),(-3,w79),(1,w82),(1,w83),(6,w85),(1,w88),(14,w91),(1,w92),(1,w93),(37,w94),(1,w95),(14,w96),(56,w97),(73,w98),(5,w100),(-7,w102),(14,w103),(13,w105),(658,w106),(14,w109),(5,w112),(73,w113),(2,w116),(10,w117),(3,w120),(1,w121)]
def D1466vu11s2 : LPoly := [(-3,w123),(37,w124),(1,w127),(1,w130),(14,w132),(1,w136),(6,w137),(1,w138),(14,w139),(6,w140),(-4,w142),(73,w143),(37,w145),(24,w148),(6,w149),(2,w151),(2,w153),(6,w154),(1,w156),(5,w159),(1,w161),(15,w164),(4,w166),(3,w168),(-1,w170),(-4,w172),(84,w173),(4,w176),(22,w177),(-1,w180),(15,w181),(-2,w184),(-4,w185),(22,w189),(-6,w191),(4,w194),(4,w196),(-2,w201),(-1,w202),(-2,w203)]
def D1466vu11s3 : LPoly := [(-1,w204),(-20,w205),(-5,w206),(-6,w207),(-2,w208),(-11,w209),(-2,w210),(-11,w211),(-6,w212),(-6,w213),(-5,w214),(-77,w215),(-2,w216),(-29,w217),(15,w218),(-1,w220),(-6,w221),(-56,w222),(-5,w224),(-2,w225),(-1,w227),(-6,w229),(-5,w230),(-5,w231),(-1,w232),(-49,w233),(-20,w234),(9,w235),(6,w236),(-1,w237),(-6,w238),(-36,w239),(3,w240),(-14,w241),(-1,w242),(-23,w243),(-20,w244),(-219,w245),(-57,w246),(-13,w248)]
def D1466vu11s4 : LPoly := [(-4,w251),(-5,w252),(-14,w253),(-204,w254),(12,w256),(-1,w259),(-20,w260),(-5,w264),(-6,w267),(-2,w268),(3,w269),(-2,w270),(-9,w271),(-2,w272),(-29,w273),(-13,w274),(-1,w276),(-6,w277),(-46,w278),(-2,w280),(-1,w282),(-21,w284),(2,w285),(-6,w286),(6,w287),(-23,w288),(-5,w289),(20,w290),(-14,w291),(14,w292),(-28,w293),(-2,w294),(2,w295),(-2,w296),(9,w297),(15,w298),(-33,w299),(-94,w301),(-6,w303),(5,w304)]
def D1466vu11s5 : LPoly := [(4,w305),(-276,w306),(6,w308),(-306,w309),(4,w310),(1,w313),(-33,w314),(-14,w315),(3,w317),(-1,w320),(-14,w321),(-28,w323),(-6,w326),(13,w329),(41,w330),(29,w331),(-77,w332),(1,w333),(-4,w334),(-7,w335),(5,w336),(-6,w337),(10,w338),(219,w339),(-213,w340),(3,w341),(5,w342),(-6,w343),(-3,w344),(1,w345),(29,w346),(-10,w347),(-2,w348),(-6,w350),(-14,w351),(-21,w352),(-56,w353),(-302,w354),(-26,w356),(-13,w358)]
def D1466vu11s6 : LPoly := [(1,w359),(7,w360),(-95,w361),(13,w363),(77,w364),(-13,w365),(-3020,w366),(-13,w367),(1,w370),(-95,w371),(7,w372),(-26,w376),(23,w377),(-302,w378),(-56,w379),(-14,w381),(-2,w384),(-10,w385),(-3,w388),(-6,w389),(3,w391),(-213,w392),(-6,w395),(-4,w398),(-77,w400),(10,w404),(2,w405),(-6,w406),(-3,w407),(14,w408),(-28,w409),(20,w410),(-14,w411),(-1,w412),(6,w413),(2,w414),(3,w415),(-5,w416),(-14,w417),(-33,w418)]
def D1466vu11s7 : LPoly := [(-7,w420),(6,w421),(4,w422),(-306,w423),(5,w425),(-276,w426),(4,w427),(4,w430),(-94,w431),(1,w432),(-33,w433),(15,w434),(-2,w436),(-2,w438),(-28,w439),(-14,w441),(-23,w444),(-6,w446),(10,w449),(-1,w450),(2,w451),(-2,w452),(-3,w453),(-46,w454),(-6,w455),(2,w457),(-13,w458),(-29,w459),(-9,w461),(3,w463),(-2,w464),(-3,w466),(56,w467),(-5,w468),(2,w470),(14,w471),(-20,w472),(-1,w473),(1,w475),(12,w476)]
def D1466vu11s8 : LPoly := [(-15,w477),(-204,w478),(-14,w479),(-4,w481),(3,w483),(-13,w484),(14,w485),(-57,w486),(-219,w487),(-23,w489),(-14,w492),(3,w494),(-36,w495),(6,w498),(9,w499),(-20,w500),(-1,w502),(-5,w505),(13,w508),(-1,w509),(-4,w510),(-2,w511),(-5,w512),(-4,w513),(-56,w514),(-6,w515),(-7,w517),(15,w518),(-29,w519),(-77,w521),(-6,w523),(-6,w524),(-11,w525),(-11,w527),(-2,w528),(-5,w530),(-1,w532),(-1,w534)]
def D1466vu11 : LPoly := (((D1466vu11s0 ++ D1466vu11s1) ++ (D1466vu11s2 ++ D1466vu11s3)) ++ ((D1466vu11s4 ++ D1466vu11s5) ++ (D1466vu11s6 ++ (D1466vu11s7 ++ D1466vu11s8))))
def D1466vu12s0 : LPoly := [(1,w0),(1,w1),(1,w2),(1,w3),(1,w4),(1,w5),(2,w6),(2,w7),(9,w8),(6,w9),(-1,w10),(2,w12),(4,w13),(1,w15),(1,w16),(1,w18),(1,w20),(1,w21),(2,w22),(1,w25),(2,w27),(6,w28),(18,w29),(4,w30),(1,w32),(2,w34),(2,w35),(8,w36),(1,w41),(2,w42),(1,w45),(1,w46),(1,w49),(6,w52),(1,w53),(2,w55),(1,w56),(1,w58),(1,w60),(1,w63)]
def D1466vu12s1 : LPoly := [(1,w65),(-1,w66),(1,w67),(4,w69),(-1,w71),(2,w72),(8,w74),(1,w77),(1,w85),(1,w91),(2,w94),(4,w96),(7,w97),(8,w98),(1,w100),(-2,w102),(1,w103),(3,w105),(38,w106),(1,w109),(1,w112),(8,w113),(1,w116),(1,w117),(1,w120),(2,w124),(1,w132),(1,w137),(4,w139),(1,w140),(-1,w142),(8,w143),(2,w145),(4,w148),(1,w149),(1,w151),(1,w153),(1,w154),(1,w159),(1,w164)]
def D1466vu12s2 : LPoly := [(1,w166),(8,w173),(1,w176),(4,w177),(1,w181),(4,w189),(-1,w191),(1,w194),(1,w196),(-1,w201),(-1,w202),(-1,w203),(-1,w204),(-2,w205),(-1,w206),(-1,w207),(-1,w208),(-2,w209),(-1,w210),(-2,w211),(-2,w212),(-2,w213),(-1,w214),(-9,w215),(-1,w216),(-6,w217),(2,w218),(-1,w220),(-2,w221),(-8,w222),(-1,w224),(-1,w225),(-1,w227),(-1,w229),(-1,w230),(-1,w231),(-1,w232),(-3,w233),(-2,w234),(-1,w237)]
def D1466vu12s3 : LPoly := [(-1,w238),(-2,w239),(-2,w241),(-1,w242),(-6,w243),(-2,w244),(-18,w245),(-9,w246),(-3,w248),(-1,w250),(-2,w251),(-1,w252),(-2,w253),(-17,w254),(-1,w259),(-2,w260),(-1,w263),(-1,w264),(-1,w267),(-1,w268),(-1,w270),(-1,w272),(-6,w273),(-3,w274),(-1,w276),(-2,w277),(-3,w278),(-1,w280),(-1,w282),(-2,w284),(1,w285),(-2,w286),(2,w287),(-5,w288),(-2,w289),(2,w290),(-2,w291),(2,w292),(-5,w293),(-1,w294)]
def D1466vu12s4 : LPoly := [(1,w295),(-1,w296),(1,w298),(-7,w299),(-15,w301),(-2,w303),(1,w304),(1,w305),(-24,w306),(2,w308),(-35,w309),(1,w310),(1,w313),(-7,w314),(-4,w315),(-2,w321),(-5,w323),(-2,w326),(3,w329),(6,w330),(6,w331),(-10,w332),(1,w333),(-2,w334),(-3,w335),(1,w336),(-2,w337),(3,w338),(18,w339),(-16,w340),(1,w342),(-2,w343),(-1,w344),(1,w345),(6,w346),(-1,w347),(-1,w348),(-2,w350),(-4,w351),(-2,w352)]
def D1466vu12s5 : LPoly := [(-7,w353),(-34,w354),(-7,w356),(-5,w358),(1,w359),(2,w360),(-15,w361),(3,w363),(9,w364),(-3,w365),(-196,w366),(-3,w367),(1,w370),(-15,w371),(2,w372),(1,w375),(-7,w376),(6,w377),(-34,w378),(-7,w379),(-4,w381),(-1,w384),(-1,w385),(-1,w388),(-2,w389),(-16,w392),(-2,w395),(-2,w398),(-10,w400),(3,w404),(1,w405),(-2,w406),(-1,w407),(2,w408),(-5,w409),(2,w410),(-2,w411),(2,w413),(1,w414),(-2,w416)]
def D1466vu12s6 : LPoly := [(-4,w417),(-7,w418),(-3,w420),(2,w421),(1,w422),(-35,w423),(1,w425),(-24,w426),(1,w427),(2,w430),(-15,w431),(1,w432),(-7,w433),(1,w434),(-1,w436),(-1,w438),(-5,w439),(-2,w441),(-5,w444),(-2,w446),(1,w449),(-1,w450),(1,w451),(-1,w452),(-3,w454),(-2,w455),(1,w457),(-3,w458),(-6,w459),(-1,w464),(7,w467),(-1,w468),(-1,w469),(1,w470),(4,w471),(-2,w472),(-1,w473),(-1,w474),(-1,w477),(-17,w478)]
def D1466vu12s7 : LPoly := [(-2,w479),(-2,w481),(1,w483),(-3,w484),(4,w485),(-9,w486),(-18,w487),(-6,w489),(-2,w492),(-2,w495),(-2,w500),(-1,w502),(-1,w505),(3,w508),(-1,w509),(-1,w510),(-1,w511),(-1,w512),(-1,w513),(-8,w514),(-2,w515),(-2,w517),(2,w518),(-6,w519),(-9,w521),(-2,w523),(-2,w524),(-2,w525),(-2,w527),(-1,w528),(-1,w530),(-1,w532),(-1,w534)]
def D1466vu12 : LPoly := (((D1466vu12s0 ++ D1466vu12s1) ++ (D1466vu12s2 ++ D1466vu12s3)) ++ ((D1466vu12s4 ++ D1466vu12s5) ++ (D1466vu12s6 ++ D1466vu12s7)))
def D1466v : UPoly := [(1,[(-1,w366)]),(2,[(1,w106),(-29,w366)]),(3,[(25,w106),(-360,w366)]),(4,D1466vu4),(5,D1466vu5),(6,D1466vu6),(7,D1466vu7),(8,D1466vu8),(9,D1466vu9),(10,D1466vu10),(11,D1466vu11),(12,D1466vu12)]
end HuckelEight

namespace HuckelEight
local instance Head8decEq : DecidableEq UPoly := upDecEq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
lemma rootEq : addUP (mulEntry (Entry.diag 2) (D1023v)) (addUP (negUP (mulEntry (Entry.off w366) (D1366v))) (addUP (mulEntry (Entry.off w366) (D1466v)) ([]))) = FinalPoly := by decide +kernel
end HuckelEight

namespace HuckelEight

open Finset
open scoped BigOperators Matrix ComplexConjugate

lemma phaseEntry_mul_star (φ : Fin 8 → ℝ) (v w : Exp8) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp8) (φ : Fin 8 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp8) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 8 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

lemma Diag : ∀ i, M i i = Entry.diag ((common Adj i i).card : ℤ) := by
  intro i;fin_cases i <;> decide +kernel

lemma OffRow0 : ∀ k, (0:Fin 13)≠k →
    (common Adj (0:Fin 13) k=∅ ∧ M (0:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (0:Fin 13) k={j} ∧ M (0:Fin 13) k=Entry.off (addVec (Vec (0:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow1 : ∀ k, (1:Fin 13)≠k →
    (common Adj (1:Fin 13) k=∅ ∧ M (1:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (1:Fin 13) k={j} ∧ M (1:Fin 13) k=Entry.off (addVec (Vec (1:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow2 : ∀ k, (2:Fin 13)≠k →
    (common Adj (2:Fin 13) k=∅ ∧ M (2:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (2:Fin 13) k={j} ∧ M (2:Fin 13) k=Entry.off (addVec (Vec (2:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow3 : ∀ k, (3:Fin 13)≠k →
    (common Adj (3:Fin 13) k=∅ ∧ M (3:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (3:Fin 13) k={j} ∧ M (3:Fin 13) k=Entry.off (addVec (Vec (3:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow4 : ∀ k, (4:Fin 13)≠k →
    (common Adj (4:Fin 13) k=∅ ∧ M (4:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (4:Fin 13) k={j} ∧ M (4:Fin 13) k=Entry.off (addVec (Vec (4:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow5 : ∀ k, (5:Fin 13)≠k →
    (common Adj (5:Fin 13) k=∅ ∧ M (5:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (5:Fin 13) k={j} ∧ M (5:Fin 13) k=Entry.off (addVec (Vec (5:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow6 : ∀ k, (6:Fin 13)≠k →
    (common Adj (6:Fin 13) k=∅ ∧ M (6:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (6:Fin 13) k={j} ∧ M (6:Fin 13) k=Entry.off (addVec (Vec (6:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow7 : ∀ k, (7:Fin 13)≠k →
    (common Adj (7:Fin 13) k=∅ ∧ M (7:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (7:Fin 13) k={j} ∧ M (7:Fin 13) k=Entry.off (addVec (Vec (7:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow8 : ∀ k, (8:Fin 13)≠k →
    (common Adj (8:Fin 13) k=∅ ∧ M (8:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (8:Fin 13) k={j} ∧ M (8:Fin 13) k=Entry.off (addVec (Vec (8:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow9 : ∀ k, (9:Fin 13)≠k →
    (common Adj (9:Fin 13) k=∅ ∧ M (9:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (9:Fin 13) k={j} ∧ M (9:Fin 13) k=Entry.off (addVec (Vec (9:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow10 : ∀ k, (10:Fin 13)≠k →
    (common Adj (10:Fin 13) k=∅ ∧ M (10:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (10:Fin 13) k={j} ∧ M (10:Fin 13) k=Entry.off (addVec (Vec (10:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow11 : ∀ k, (11:Fin 13)≠k →
    (common Adj (11:Fin 13) k=∅ ∧ M (11:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (11:Fin 13) k={j} ∧ M (11:Fin 13) k=Entry.off (addVec (Vec (11:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma OffRow12 : ∀ k, (12:Fin 13)≠k →
    (common Adj (12:Fin 13) k=∅ ∧ M (12:Fin 13) k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj (12:Fin 13) k={j} ∧ M (12:Fin 13) k=Entry.off (addVec (Vec (12:Fin 13) j) (negVec (Vec k j))) := by decide +kernel

lemma Off : ∀ i k, i≠k →
    (common Adj i k=∅ ∧ M i k=Entry.zero) ∨
    ∃ j : Fin 14, common Adj i k={j} ∧ M i k=Entry.off (addVec (Vec i j) (negVec (Vec k j))) := by
  intro i
  fin_cases i
  · exact OffRow0
  · exact OffRow1
  · exact OffRow2
  · exact OffRow3
  · exact OffRow4
  · exact OffRow5
  · exact OffRow6
  · exact OffRow7
  · exact OffRow8
  · exact OffRow9
  · exact OffRow10
  · exact OffRow11
  · exact OffRow12
lemma NoDiag (i k : Fin 13) (d : ℤ) (h : M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction


theorem re_det_eight (φ : Fin 8 → ℝ) (x : ℝ) :
    ((1 : Matrix (Fin 13) (Fin 13) ℂ) + (x : ℂ) •
      (codedB Adj Vec φ * (codedB Adj Vec φ)ᴴ)).det.re =
    evalUPR φ (detFuel 13 M (List.finRange 13) 0) x := by
  have H := detFuel_eq_det (M := M) (φ := φ) (u := (x : ℂ))
    (A := codedB Adj Vec φ * (codedB Adj Vec φ)ᴴ)
    (fun i => ⟨_, Diag i⟩) NoDiag
    (fun i k => BBH_eq Adj Vec M Diag Off φ i k)
  rw [← H, evalUP_re]
end HuckelEight


namespace HuckelEight
local instance DagFdecEq : DecidableEq UPoly := upDecEq


lemma mulE (e : Entry) {a b : UPoly} (h : a = b) : mulEntry e a = mulEntry e b := congrArg _ h
lemma negE {a b : UPoly} (h : a = b) : negUP a = negUP b := congrArg _ h
lemma addE {a b c d : UPoly} (h : a = c) (k : b = d) : addUP a b = addUP c d := congrArg₂ addUP h k

lemma layerStep (k : ℕ) (rows : List (Fin 13)) (j : ℕ) :
    detFuel (k+1) M rows j = detAuxGo (detFuel k M) M j [] rows := rfl
def D15v : UPoly := [(0,[(1,w366)]),(1,[(10,w366)]),(2,[(32,w366)]),(3,[(1,w354),(37,w366),(1,w378)]),(4,[(1,w354),(13,w366),(1,w378)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D15 : detFuel 4 M [9,10,11,12] 9 = D15v := by decide +kernel
def D23v : UPoly := [(1,[(1,w393)]),(2,[(-1,w368),(7,w393)]),(3,[(-4,w368),(14,w393)]),(4,[(-1,w355),(-2,w368),(7,w393)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D23 : detFuel 4 M [8,10,11,12] 9 = D23v := by decide +kernel
def D27v : UPoly := [(1,[(1,w366)]),(2,[(8,w366),(-1,w392)]),(3,[(18,w366),(-4,w392)]),(4,[(1,w354),(10,w366),(1,w378),(-2,w392),(-1,w400)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D27 : detFuel 4 M [8,9,10,12] 9 = D27v := by decide +kernel
def D36v : UPoly := [(1,[(-1,w361)]),(2,[(-7,w361)]),(3,[(-13,w361)]),(4,[(-7,w361)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D36 : detFuel 4 M [7,9,11,12] 9 = D36v := by decide +kernel
def D40v : UPoly := [(2,[(-1,w390)]),(3,[(1,w362),(-4,w390)]),(4,[(1,w362),(-3,w390)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D40 : detFuel 4 M [7,8,11,12] 9 = D40v := by decide +kernel
def D42v : UPoly := [(2,[(1,w361)]),(3,[(5,w361),(-1,w389)]),(4,[(5,w361),(-1,w389)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D42 : detFuel 4 M [7,8,9,12] 9 = D42v := by decide +kernel
def D52v : UPoly := [(1,[(-1,w366)]),(2,[(-6,w366)]),(3,[(-1,w354),(-9,w366)]),(4,[(-1,w354),(-4,w366)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D52 : detFuel 4 M [6,9,11,12] 9 = D52v := by decide +kernel
def D56v : UPoly := [(2,[(-1,w393)]),(3,[(1,w368),(-4,w393)]),(4,[(1,w355),(1,w368),(-3,w393)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D56 : detFuel 4 M [6,8,11,12] 9 = D56v := by decide +kernel
def D58v : UPoly := [(2,[(1,w366)]),(3,[(4,w366),(-1,w392)]),(4,[(1,w354),(3,w366),(-1,w392)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D58 : detFuel 4 M [6,8,9,12] 9 = D58v := by decide +kernel
def D64v : UPoly := [(2,[(-1,w351)]),(3,[(-4,w351),(1,w360)]),(4,[(-3,w351),(1,w360)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D64 : detFuel 4 M [7,10,11,12] 9 = D64v := by decide +kernel
def D66v : UPoly := [(3,[(1,w351)]),(4,[(2,w351),(-1,w360),(1,w388)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D66 : detFuel 4 M [7,8,10,12] 9 = D66v := by decide +kernel
def D71v : UPoly := [(1,[(1,w353)]),(2,[(6,w353)]),(3,[(10,w353),(1,w365)]),(4,[(4,w353),(1,w365)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D71 : detFuel 4 M [6,10,11,12] 9 = D71v := by decide +kernel
def D73v : UPoly := [(2,[(-1,w353)]),(3,[(-4,w353)]),(4,[(-3,w353),(-1,w365),(1,w391)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D73 : detFuel 4 M [6,8,10,12] 9 = D73v := by decide +kernel
def D78v : UPoly := [(2,[(1,w351)]),(3,[(4,w351)]),(4,[(3,w351)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D78 : detFuel 4 M [6,7,11,12] 9 = D78v := by decide +kernel
def D80v : UPoly := [(3,[(1,w351)]),(4,[(2,w351)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D80 : detFuel 4 M [6,7,8,12] 9 = D80v := by decide +kernel
def D86v : UPoly := [(2,[(1,w402)]),(3,[(-1,w369),(-1,w380),(-1,w394),(4,w402)]),(4,[(-2,w369),(-1,w380),(-1,w394),(3,w402)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D86 : detFuel 4 M [8,9,11,12] 9 = D86v := by decide +kernel
def D94v : UPoly := [(2,[(1,w379)]),(3,[(-1,w367),(4,w379)]),(4,[(-1,w367),(3,w379)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D94 : detFuel 4 M [5,9,11,12] 9 = D94v := by decide +kernel
def D98v : UPoly := [(4,[(1,w369)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D98 : detFuel 4 M [5,8,11,12] 9 = D98v := by decide +kernel
def D100v : UPoly := [(3,[(-1,w379)]),(4,[(1,w367),(-2,w379)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D100 : detFuel 4 M [5,8,9,12] 9 = D100v := by decide +kernel
def D106v : UPoly := [(1,[(1,w366)]),(2,[(7,w366)]),(3,[(14,w366)]),(4,[(7,w366)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D106 : detFuel 4 M [5,10,11,12] 9 = D106v := by decide +kernel
def D108v : UPoly := [(2,[(-1,w366)]),(3,[(-5,w366)]),(4,[(-5,w366)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D108 : detFuel 4 M [5,8,10,12] 9 = D108v := by decide +kernel
def D113v : UPoly := [(2,[(1,w361)]),(3,[(4,w361)]),(4,[(3,w361)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D113 : detFuel 4 M [5,7,11,12] 9 = D113v := by decide +kernel
def D115v : UPoly := [(3,[(1,w361)]),(4,[(2,w361)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D115 : detFuel 4 M [5,7,8,12] 9 = D115v := by decide +kernel
def D121v : UPoly := [(3,[(1,w350),(1,w358)]),(4,[(1,w350),(2,w358)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D121 : detFuel 4 M [7,9,10,12] 9 = D121v := by decide +kernel
def D124v : UPoly := [(2,[(-1,w352)]),(3,[(-3,w352),(1,w363)]),(4,[(-1,w352),(1,w363)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D124 : detFuel 4 M [6,9,10,12] 9 = D124v := by decide +kernel
def D127v : UPoly := [(3,[(1,w350)]),(4,[(1,w350)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D127 : detFuel 4 M [6,7,9,12] 9 = D127v := by decide +kernel
def D131v : UPoly := [(2,[(-1,w364)]),(3,[(-4,w364)]),(4,[(-2,w364),(-1,w377)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D131 : detFuel 4 M [5,9,10,12] 9 = D131v := by decide +kernel
def D134v : UPoly := [(3,[(1,w359)]),(4,[(1,w359)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D134 : detFuel 4 M [5,7,9,12] 9 = D134v := by decide +kernel
def D140v : UPoly := [(2,[(1,w366)]),(3,[(4,w366)]),(4,[(3,w366)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D140 : detFuel 4 M [5,6,11,12] 9 = D140v := by decide +kernel
def D142v : UPoly := [(3,[(1,w364)]),(4,[(1,w364)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D142 : detFuel 4 M [5,6,9,12] 9 = D142v := by decide +kernel
def D146v : UPoly := [(4,[(-1,w358)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D146 : detFuel 4 M [5,7,10,12] 9 = D146v := by decide +kernel
def D149v : UPoly := [(4,[(-1,w363)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D149 : detFuel 4 M [5,6,10,12] 9 = D149v := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D152 : detFuel 4 M [5,6,7,12] 9 = [] := by decide +kernel
def D158v : UPoly := [(3,[(1,w366)]),(4,[(2,w366)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D158 : detFuel 4 M [5,6,8,12] 9 = D158v := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D171 : detFuel 4 M [4,9,11,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D175 : detFuel 4 M [4,8,11,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D177 : detFuel 4 M [4,8,9,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D183 : detFuel 4 M [4,10,11,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D185 : detFuel 4 M [4,8,10,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D190 : detFuel 4 M [4,7,11,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D192 : detFuel 4 M [4,7,8,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D198 : detFuel 4 M [4,9,10,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D201 : detFuel 4 M [4,7,9,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D207 : detFuel 4 M [4,6,11,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D209 : detFuel 4 M [4,6,9,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D213 : detFuel 4 M [4,7,10,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D216 : detFuel 4 M [4,6,10,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D219 : detFuel 4 M [4,6,7,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D225 : detFuel 4 M [4,6,8,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D234 : detFuel 4 M [4,5,11,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D236 : detFuel 4 M [4,5,9,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D240 : detFuel 4 M [4,5,10,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D243 : detFuel 4 M [4,5,7,12] 9 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D249 : detFuel 4 M [4,5,6,12] 9 = [] := by decide +kernel
def D541v : UPoly := [(4,[(-1,w349)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D541 : detFuel 4 M [6,7,10,12] 9 = D541v := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D650 : detFuel 4 M [4,5,8,12] 9 = [] := by decide +kernel
def D28v : UPoly := [(0,[(1,w366)]),(1,[(13,w366)]),(2,[(60,w366)]),(3,[(1,w340),(1,w354),(118,w366),(1,w378),(1,w392)]),(4,[(4,w340),(4,w354),(92,w366),(4,w378),(4,w392)]),(5,[(1,w332),(2,w340),(2,w354),(22,w366),(2,w378),(2,w392),(1,w400)])]
lemma D28Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [9,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w339) (D [8,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [8,9,10,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D28 : detFuel 5 M [8,9,10,11,12] 8 = D28v :=
  Eq.trans (layerStep 4 [8,9,10,11,12] 8)
    (Eq.trans (D28Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D15) (addE (negE (mulE (Entry.off w339) D23)) (addE (negE (mulE (Entry.off w366) D27)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D43v : UPoly := [(1,[(1,w361)]),(2,[(10,w361)]),(3,[(32,w361)]),(4,[(1,w337),(37,w361),(1,w389)]),(5,[(1,w337),(13,w361),(1,w389)])]
lemma D43Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [7,8,9,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [7,9,11,12] 9))) (addUP (mulEntry (Entry.off w339) (D [7,8,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [7,8,9,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D43 : detFuel 5 M [7,8,9,11,12] 8 = D43v :=
  Eq.trans (layerStep 4 [7,8,9,11,12] 8)
    (Eq.trans (D43Expand (detFuel 4 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D36)) (addE (mulE (Entry.off w339) D40) (addE (negE (mulE (Entry.off w366) D42)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D59v : UPoly := [(1,[(1,w366)]),(2,[(9,w366)]),(3,[(1,w354),(25,w366)]),(4,[(1,w340),(4,w354),(23,w366),(1,w392)]),(5,[(1,w332),(1,w340),(2,w354),(6,w366),(1,w392)])]
lemma D59Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [6,8,9,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [6,9,11,12] 9))) (addUP (mulEntry (Entry.off w339) (D [6,8,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [6,8,9,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D59 : detFuel 5 M [6,8,9,11,12] 8 = D59v :=
  Eq.trans (layerStep 4 [6,8,9,11,12] 8)
    (Eq.trans (D59Expand (detFuel 4 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D52)) (addE (mulE (Entry.off w339) D56) (addE (negE (mulE (Entry.off w366) D58)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D67v : UPoly := [(2,[(1,w351)]),(3,[(7,w351),(-1,w360)]),(4,[(14,w351),(-4,w360)]),(5,[(7,w351),(-2,w360),(-1,w388)])]
lemma D67Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [7,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [7,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [7,8,10,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D67 : detFuel 5 M [7,8,10,11,12] 8 = D67v :=
  Eq.trans (layerStep 4 [7,8,10,11,12] 8)
    (Eq.trans (D67Expand (detFuel 4 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D64)) (addE (negE (mulE (Entry.off w366) D66)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D74v : UPoly := [(1,[(-1,w353)]),(2,[(-9,w353)]),(3,[(-27,w353),(-1,w365)]),(4,[(-30,w353),(-4,w365)]),(5,[(-9,w353),(-2,w365),(-1,w391)])]
lemma D74Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [6,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [6,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [6,8,10,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D74 : detFuel 5 M [6,8,10,11,12] 8 = D74v :=
  Eq.trans (layerStep 4 [6,8,10,11,12] 8)
    (Eq.trans (D74Expand (detFuel 4 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D71)) (addE (negE (mulE (Entry.off w366) D73)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D81v : UPoly := [(2,[(1,w351)]),(3,[(7,w351)]),(4,[(14,w351)]),(5,[(7,w351)])]
lemma D81Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [6,7,8,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [6,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [6,7,8,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D81 : detFuel 5 M [6,7,8,11,12] 8 = D81v :=
  Eq.trans (layerStep 4 [6,7,8,11,12] 8)
    (Eq.trans (D81Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D78) (addE (negE (mulE (Entry.off w366) D80)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D101v : UPoly := [(2,[(-1,w379)]),(3,[(1,w367),(-6,w379)]),(4,[(-1,w341),(-1,w347),(3,w367),(-10,w379)]),(5,[(-1,w341),(-1,w347),(1,w367),(-4,w379)])]
lemma D101Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,8,9,11,12] =
      addUP (mulEntry (Entry.off w339) (D [8,9,11,12] 9)) (addUP (negUP (mulEntry (Entry.diag 3) (D [5,9,11,12] 9))) (addUP (mulEntry (Entry.off w339) (D [5,8,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [5,8,9,12] 9))) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D101 : detFuel 5 M [5,8,9,11,12] 8 = D101v :=
  Eq.trans (layerStep 4 [5,8,9,11,12] 8)
    (Eq.trans (D101Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D86) (addE (negE (mulE (Entry.diag 3) D94)) (addE (mulE (Entry.off w339) D98) (addE (negE (mulE (Entry.off w366) D100)) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D109v : UPoly := [(1,[(-1,w366)]),(2,[(-9,w366)]),(3,[(-1,w340),(-27,w366)]),(4,[(-4,w340),(-30,w366)]),(5,[(-1,w332),(-2,w340),(-9,w366)])]
lemma D109Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,8,10,11,12] =
      addUP (mulEntry (Entry.off w339) (D [8,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.diag 3) (D [5,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [5,8,10,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D109 : detFuel 5 M [5,8,10,11,12] 8 = D109v :=
  Eq.trans (layerStep 4 [5,8,10,11,12] 8)
    (Eq.trans (D109Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D23) (addE (negE (mulE (Entry.diag 3) D106)) (addE (negE (mulE (Entry.off w366) D108)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D116v : UPoly := [(2,[(1,w361)]),(3,[(6,w361)]),(4,[(1,w337),(10,w361)]),(5,[(1,w337),(4,w361)])]
lemma D116Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,7,8,11,12] =
      addUP (mulEntry (Entry.off w339) (D [7,8,11,12] 9)) (addUP (mulEntry (Entry.diag 3) (D [5,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [5,7,8,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D116 : detFuel 5 M [5,7,8,11,12] 8 = D116v :=
  Eq.trans (layerStep 4 [5,7,8,11,12] 8)
    (Eq.trans (D116Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D40) (addE (mulE (Entry.diag 3) D113) (addE (negE (mulE (Entry.off w366) D115)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D122v : UPoly := [(3,[(1,w329)]),(4,[(4,w329),(-1,w335),(-1,w350),(-1,w358)]),(5,[(3,w329),(-1,w335),(-1,w350),(-2,w358)])]
lemma D122Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w339) (D [7,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [7,9,10,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D122 : detFuel 5 M [7,9,10,11,12] 8 = D122v :=
  Eq.trans (layerStep 4 [7,9,10,11,12] 8)
    (Eq.trans (D122Expand (detFuel 4 M))
      (Eq.trans (addE (negE (mulE (Entry.off w339) D64)) (addE (negE (mulE (Entry.off w366) D121)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D125v : UPoly := [(2,[(-1,w330)]),(3,[(-6,w330),(1,w352)]),(4,[(-10,w330),(-1,w338),(3,w352),(-1,w363)]),(5,[(-4,w330),(-1,w338),(1,w352),(-1,w363)])]
lemma D125Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w339) (D [6,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [6,9,10,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D125 : detFuel 5 M [6,9,10,11,12] 8 = D125v :=
  Eq.trans (layerStep 4 [6,9,10,11,12] 8)
    (Eq.trans (D125Expand (detFuel 4 M))
      (Eq.trans (addE (negE (mulE (Entry.off w339) D71)) (addE (negE (mulE (Entry.off w366) D124)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D128v : UPoly := [(3,[(1,w329)]),(4,[(4,w329),(-1,w350)]),(5,[(3,w329),(-1,w350)])]
lemma D128Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [6,7,9,11,12] =
      addUP (mulEntry (Entry.off w339) (D [6,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [6,7,9,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D128 : detFuel 5 M [6,7,9,11,12] 8 = D128v :=
  Eq.trans (layerStep 4 [6,7,9,11,12] 8)
    (Eq.trans (D128Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D78) (addE (negE (mulE (Entry.off w366) D127)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D132v : UPoly := [(1,[(1,w339)]),(2,[(9,w339)]),(3,[(25,w339),(1,w364)]),(4,[(1,w331),(23,w339),(1,w346),(4,w364)]),(5,[(1,w331),(6,w339),(1,w346),(2,w364),(1,w377)])]
lemma D132Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,9,10,11,12] =
      addUP (mulEntry (Entry.off w339) (D [9,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w339) (D [5,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [5,9,10,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D132 : detFuel 5 M [5,9,10,11,12] 8 = D132v :=
  Eq.trans (layerStep 4 [5,9,10,11,12] 8)
    (Eq.trans (D132Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D15) (addE (negE (mulE (Entry.off w339) D106)) (addE (negE (mulE (Entry.off w366) D131)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D135v : UPoly := [(2,[(-1,w336)]),(3,[(-6,w336)]),(4,[(-9,w336),(-1,w359)]),(5,[(-4,w336),(-1,w359)])]
lemma D135Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,7,9,11,12] =
      addUP (mulEntry (Entry.off w339) (D [7,9,11,12] 9)) (addUP (mulEntry (Entry.off w339) (D [5,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [5,7,9,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D135 : detFuel 5 M [5,7,9,11,12] 8 = D135v :=
  Eq.trans (layerStep 4 [5,7,9,11,12] 8)
    (Eq.trans (D135Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D36) (addE (mulE (Entry.off w339) D113) (addE (negE (mulE (Entry.off w366) D134)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D143v : UPoly := [(2,[(-1,w339)]),(3,[(-5,w339)]),(4,[(-1,w331),(-5,w339),(-1,w364)]),(5,[(-1,w331),(-1,w339),(-1,w364)])]
lemma D143Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,6,9,11,12] =
      addUP (mulEntry (Entry.off w339) (D [6,9,11,12] 9)) (addUP (mulEntry (Entry.off w339) (D [5,6,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [5,6,9,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D143 : detFuel 5 M [5,6,9,11,12] 8 = D143v :=
  Eq.trans (layerStep 4 [5,6,9,11,12] 8)
    (Eq.trans (D143Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D52) (addE (mulE (Entry.off w339) D140) (addE (negE (mulE (Entry.off w366) D142)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D147v : UPoly := [(3,[(-1,w329)]),(4,[(-4,w329),(1,w335)]),(5,[(-3,w329),(1,w335),(1,w358)])]
lemma D147Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,7,10,11,12] =
      addUP (mulEntry (Entry.off w339) (D [7,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [5,7,10,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D147 : detFuel 5 M [5,7,10,11,12] 8 = D147v :=
  Eq.trans (layerStep 4 [5,7,10,11,12] 8)
    (Eq.trans (D147Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D64) (addE (negE (mulE (Entry.off w366) D146)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D150v : UPoly := [(2,[(1,w330)]),(3,[(6,w330)]),(4,[(10,w330),(1,w338)]),(5,[(4,w330),(1,w338),(1,w363)])]
lemma D150Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,6,10,11,12] =
      addUP (mulEntry (Entry.off w339) (D [6,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [5,6,10,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D150 : detFuel 5 M [5,6,10,11,12] 8 = D150v :=
  Eq.trans (layerStep 4 [5,6,10,11,12] 8)
    (Eq.trans (D150Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D71) (addE (negE (mulE (Entry.off w366) D149)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D153v : UPoly := [(3,[(1,w329)]),(4,[(4,w329)]),(5,[(3,w329)])]
lemma D153Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,6,7,11,12] =
      addUP (mulEntry (Entry.off w339) (D [6,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [5,6,7,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D153 : detFuel 5 M [5,6,7,11,12] 8 = D153v :=
  Eq.trans (layerStep 4 [5,6,7,11,12] 8)
    (Eq.trans (D153Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D78) (addE (negE (mulE (Entry.off w366) D152)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D159v : UPoly := [(2,[(1,w366)]),(3,[(6,w366)]),(4,[(1,w340),(10,w366)]),(5,[(1,w332),(1,w340),(4,w366)])]
lemma D159Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [5,6,8,11,12] =
      addUP (mulEntry (Entry.off w339) (D [6,8,11,12] 9)) (addUP (mulEntry (Entry.diag 3) (D [5,6,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [5,6,8,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D159 : detFuel 5 M [5,6,8,11,12] 8 = D159v :=
  Eq.trans (layerStep 4 [5,6,8,11,12] 8)
    (Eq.trans (D159Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w339) D56) (addE (mulE (Entry.diag 3) D140) (addE (negE (mulE (Entry.off w366) D158)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D178v : UPoly := [(3,[(1,w402)]),(4,[(-1,w369),(-1,w380),(-1,w394),(4,w402)]),(5,[(-2,w369),(-1,w380),(-1,w394),(3,w402)])]
lemma D178Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,8,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [8,9,11,12] 9)) (addUP (negUP (mulEntry (Entry.diag 3) (D [4,9,11,12] 9))) (addUP (mulEntry (Entry.off w339) (D [4,8,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,8,9,12] 9))) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D178 : detFuel 5 M [4,8,9,11,12] 8 = D178v :=
  Eq.trans (layerStep 4 [4,8,9,11,12] 8)
    (Eq.trans (D178Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D86) (addE (negE (mulE (Entry.diag 3) D171)) (addE (mulE (Entry.off w339) D175) (addE (negE (mulE (Entry.off w366) D177)) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D186v : UPoly := [(2,[(1,w393)]),(3,[(-1,w368),(7,w393)]),(4,[(-4,w368),(14,w393)]),(5,[(-1,w355),(-2,w368),(7,w393)])]
lemma D186Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [8,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.diag 3) (D [4,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [4,8,10,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D186 : detFuel 5 M [4,8,10,11,12] 8 = D186v :=
  Eq.trans (layerStep 4 [4,8,10,11,12] 8)
    (Eq.trans (D186Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D23) (addE (negE (mulE (Entry.diag 3) D183)) (addE (negE (mulE (Entry.off w366) D185)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D193v : UPoly := [(3,[(-1,w390)]),(4,[(1,w362),(-4,w390)]),(5,[(1,w362),(-3,w390)])]
lemma D193Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,7,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [7,8,11,12] 9)) (addUP (mulEntry (Entry.diag 3) (D [4,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,7,8,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D193 : detFuel 5 M [4,7,8,11,12] 8 = D193v :=
  Eq.trans (layerStep 4 [4,7,8,11,12] 8)
    (Eq.trans (D193Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D40) (addE (mulE (Entry.diag 3) D190) (addE (negE (mulE (Entry.off w366) D192)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D199v : UPoly := [(1,[(1,w366)]),(2,[(10,w366)]),(3,[(32,w366)]),(4,[(1,w354),(37,w366),(1,w378)]),(5,[(1,w354),(13,w366),(1,w378)])]
lemma D199Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [9,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w339) (D [4,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [4,9,10,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D199 : detFuel 5 M [4,9,10,11,12] 8 = D199v :=
  Eq.trans (layerStep 4 [4,9,10,11,12] 8)
    (Eq.trans (D199Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D15) (addE (negE (mulE (Entry.off w339) D183)) (addE (negE (mulE (Entry.off w366) D198)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D202v : UPoly := [(2,[(-1,w361)]),(3,[(-7,w361)]),(4,[(-13,w361)]),(5,[(-7,w361)])]
lemma D202Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,7,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [7,9,11,12] 9)) (addUP (mulEntry (Entry.off w339) (D [4,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,7,9,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D202 : detFuel 5 M [4,7,9,11,12] 8 = D202v :=
  Eq.trans (layerStep 4 [4,7,9,11,12] 8)
    (Eq.trans (D202Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D36) (addE (mulE (Entry.off w339) D190) (addE (negE (mulE (Entry.off w366) D201)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D210v : UPoly := [(2,[(-1,w366)]),(3,[(-6,w366)]),(4,[(-1,w354),(-9,w366)]),(5,[(-1,w354),(-4,w366)])]
lemma D210Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,6,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,9,11,12] 9)) (addUP (mulEntry (Entry.off w339) (D [4,6,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,6,9,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D210 : detFuel 5 M [4,6,9,11,12] 8 = D210v :=
  Eq.trans (layerStep 4 [4,6,9,11,12] 8)
    (Eq.trans (D210Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D52) (addE (mulE (Entry.off w339) D207) (addE (negE (mulE (Entry.off w366) D209)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D214v : UPoly := [(3,[(-1,w351)]),(4,[(-4,w351),(1,w360)]),(5,[(-3,w351),(1,w360)])]
lemma D214Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [7,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,7,10,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D214 : detFuel 5 M [4,7,10,11,12] 8 = D214v :=
  Eq.trans (layerStep 4 [4,7,10,11,12] 8)
    (Eq.trans (D214Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D64) (addE (negE (mulE (Entry.off w366) D213)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D217v : UPoly := [(2,[(1,w353)]),(3,[(6,w353)]),(4,[(10,w353),(1,w365)]),(5,[(4,w353),(1,w365)])]
lemma D217Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,6,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,6,10,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D217 : detFuel 5 M [4,6,10,11,12] 8 = D217v :=
  Eq.trans (layerStep 4 [4,6,10,11,12] 8)
    (Eq.trans (D217Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D71) (addE (negE (mulE (Entry.off w366) D216)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D220v : UPoly := [(3,[(1,w351)]),(4,[(4,w351)]),(5,[(3,w351)])]
lemma D220Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,6,7,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,6,7,12] 9))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D220 : detFuel 5 M [4,6,7,11,12] 8 = D220v :=
  Eq.trans (layerStep 4 [4,6,7,11,12] 8)
    (Eq.trans (D220Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D78) (addE (negE (mulE (Entry.off w366) D219)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D226v : UPoly := [(3,[(-1,w393)]),(4,[(1,w368),(-4,w393)]),(5,[(1,w355),(1,w368),(-3,w393)])]
lemma D226Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,6,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,8,11,12] 9)) (addUP (mulEntry (Entry.diag 3) (D [4,6,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,6,8,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D226 : detFuel 5 M [4,6,8,11,12] 8 = D226v :=
  Eq.trans (layerStep 4 [4,6,8,11,12] 8)
    (Eq.trans (D226Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D56) (addE (mulE (Entry.diag 3) D207) (addE (negE (mulE (Entry.off w366) D225)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D237v : UPoly := [(3,[(1,w379)]),(4,[(-1,w367),(4,w379)]),(5,[(-1,w367),(3,w379)])]
lemma D237Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,5,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,9,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w339) (D [4,9,11,12] 9))) (addUP (mulEntry (Entry.off w339) (D [4,5,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,5,9,12] 9))) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D237 : detFuel 5 M [4,5,9,11,12] 8 = D237v :=
  Eq.trans (layerStep 4 [4,5,9,11,12] 8)
    (Eq.trans (D237Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D94) (addE (negE (mulE (Entry.off w339) D171)) (addE (mulE (Entry.off w339) D234) (addE (negE (mulE (Entry.off w366) D236)) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D241v : UPoly := [(2,[(1,w366)]),(3,[(7,w366)]),(4,[(14,w366)]),(5,[(7,w366)])]
lemma D241Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,5,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,10,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w339) (D [4,10,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [4,5,10,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D241 : detFuel 5 M [4,5,10,11,12] 8 = D241v :=
  Eq.trans (layerStep 4 [4,5,10,11,12] 8)
    (Eq.trans (D241Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D106) (addE (negE (mulE (Entry.off w339) D183)) (addE (negE (mulE (Entry.off w366) D240)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D244v : UPoly := [(3,[(1,w361)]),(4,[(4,w361)]),(5,[(3,w361)])]
lemma D244Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,5,7,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,7,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w339) (D [4,7,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [4,5,7,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D244 : detFuel 5 M [4,5,7,11,12] 8 = D244v :=
  Eq.trans (layerStep 4 [4,5,7,11,12] 8)
    (Eq.trans (D244Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D113) (addE (negE (mulE (Entry.off w339) D190)) (addE (negE (mulE (Entry.off w366) D243)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D250v : UPoly := [(3,[(1,w366)]),(4,[(4,w366)]),(5,[(3,w366)])]
lemma D250Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,5,6,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w339) (D [4,6,11,12] 9))) (addUP (negUP (mulEntry (Entry.off w366) (D [4,5,6,12] 9))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D250 : detFuel 5 M [4,5,6,11,12] 8 = D250v :=
  Eq.trans (layerStep 4 [4,5,6,11,12] 8)
    (Eq.trans (D250Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D140) (addE (negE (mulE (Entry.off w339) D207)) (addE (negE (mulE (Entry.off w366) D249)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D270 : detFuel 5 M [3,8,9,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D278 : detFuel 5 M [3,8,10,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D285 : detFuel 5 M [3,7,8,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D291 : detFuel 5 M [3,9,10,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D294 : detFuel 5 M [3,7,9,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D302 : detFuel 5 M [3,5,9,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D306 : detFuel 5 M [3,5,10,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D309 : detFuel 5 M [3,5,7,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D315 : detFuel 5 M [3,5,8,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D326 : detFuel 5 M [3,4,9,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D330 : detFuel 5 M [3,4,10,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D333 : detFuel 5 M [3,4,7,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D339 : detFuel 5 M [3,4,8,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D346 : detFuel 5 M [3,4,5,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D358 : detFuel 5 M [3,6,8,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D366 : detFuel 5 M [3,6,9,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D370 : detFuel 5 M [3,5,6,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D381 : detFuel 5 M [3,4,6,11,12] 8 = [] := by decide +kernel
def D542v : UPoly := [(5,[(1,w349)])]
lemma D542Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [6,7,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [6,7,10,12] 9))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D542 : detFuel 5 M [6,7,10,11,12] 8 = D542v :=
  Eq.trans (layerStep 4 [6,7,10,11,12] 8)
    (Eq.trans (D542Expand (detFuel 4 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D541)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D545 : detFuel 5 M [3,7,10,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D548 : detFuel 5 M [3,6,10,11,12] 8 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D551 : detFuel 5 M [3,6,7,11,12] 8 = [] := by decide +kernel
def D651v : UPoly := [(5,[(1,w369)])]
lemma D651Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 8 [] [4,5,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,8,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w339) (D [4,8,11,12] 9))) (addUP (mulEntry (Entry.diag 3) (D [4,5,11,12] 9)) (addUP (negUP (mulEntry (Entry.off w366) (D [4,5,8,12] 9))) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D651 : detFuel 5 M [4,5,8,11,12] 8 = D651v :=
  Eq.trans (layerStep 4 [4,5,8,11,12] 8)
    (Eq.trans (D651Expand (detFuel 4 M))
      (Eq.trans (addE (mulE (Entry.off w366) D98) (addE (negE (mulE (Entry.off w339) D175)) (addE (mulE (Entry.diag 3) D234) (addE (negE (mulE (Entry.off w366) D650)) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D44v : UPoly := [(0,[(1,w366)]),(1,[(15,w366)]),(2,[(85,w366)]),(3,[(1,w340),(1,w354),(228,w366),(1,w378),(1,w392)]),(4,[(6,w340),(6,w354),(296,w366),(6,w378),(6,w392)]),(5,[(1,w332),(9,w340),(10,w354),(169,w366),(10,w378),(9,w392),(1,w400)]),(6,[(2,w332),(3,w340),(4,w354),(31,w366),(4,w378),(3,w392),(2,w400)])]
lemma D44Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 2) (D [8,9,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [7,8,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D44 : detFuel 6 M [7,8,9,10,11,12] 7 = D44v :=
  Eq.trans (layerStep 5 [7,8,9,10,11,12] 7)
    (Eq.trans (D44Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.diag 2) D28) (addE (negE (mulE (Entry.off w371) D43)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D60v : UPoly := [(1,[(1,w426)]),(2,[(-1,w371),(13,w426)]),(3,[(-9,w371),(60,w426)]),(4,[(-1,w356),(-25,w371),(1,w411),(1,w418),(118,w426),(1,w433),(1,w441)]),(5,[(-1,w343),(-4,w356),(-23,w371),(-1,w395),(4,w411),(4,w418),(92,w426),(4,w433),(4,w441)]),(6,[(-1,w334),(-1,w343),(-2,w356),(-6,w371),(-1,w395),(1,w406),(2,w411),(2,w418),(22,w426),(2,w433),(2,w441),(1,w446)])]
lemma D60Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w426) (D [8,9,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [6,8,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D60 : detFuel 6 M [6,8,9,10,11,12] 7 = D60v :=
  Eq.trans (layerStep 5 [6,8,9,10,11,12] 7)
    (Eq.trans (D60Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w426) D28) (addE (negE (mulE (Entry.off w371) D59)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D82v : UPoly := [(1,[(1,w353)]),(2,[(11,w353)]),(3,[(44,w353),(1,w365),(1,w417)]),(4,[(77,w353),(6,w365),(7,w417),(-1,w422)]),(5,[(55,w353),(10,w365),(1,w391),(14,w417),(-4,w422)]),(6,[(11,w353),(4,w365),(2,w391),(7,w417),(-2,w422),(-1,w438)])]
lemma D82Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [6,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w426) (D [7,8,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [6,8,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [6,7,8,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D82 : detFuel 6 M [6,7,8,10,11,12] 7 = D82v :=
  Eq.trans (layerStep 5 [6,7,8,10,11,12] 7)
    (Eq.trans (D82Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w426) D67) (addE (negE (mulE (Entry.diag 2) D74)) (addE (negE (mulE (Entry.off w371) D81)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D83v : UPoly := [(1,[(-1,w366)]),(2,[(-11,w366),(1,w423)]),(3,[(-1,w354),(-43,w366),(10,w423)]),(4,[(-1,w340),(-6,w354),(-73,w366),(-1,w392),(32,w423)]),(5,[(-1,w332),(-3,w340),(-10,w354),(-52,w366),(-3,w392),(1,w409),(37,w423),(1,w439)]),(6,[(-2,w332),(-2,w340),(-4,w354),(-12,w366),(-2,w392),(1,w409),(13,w423),(1,w439)])]
lemma D83Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [6,7,8,9,11,12] =
      addUP (mulEntry (Entry.off w426) (D [7,8,9,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [6,8,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D83 : detFuel 6 M [6,7,8,9,11,12] 7 = D83v :=
  Eq.trans (layerStep 5 [6,7,8,9,11,12] 7)
    (Eq.trans (D83Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w426) D43) (addE (negE (mulE (Entry.diag 2) D59)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D102v : UPoly := [(3,[(1,w381)]),(4,[(-1,w372),(6,w381)]),(5,[(1,w344),(1,w348),(-3,w372),(10,w381)]),(6,[(1,w344),(1,w348),(-1,w372),(4,w381)])]
lemma D102Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w371) (D [5,8,9,11,12] 8))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D102 : detFuel 6 M [5,8,9,10,11,12] 7 = D102v :=
  Eq.trans (layerStep 5 [5,8,9,10,11,12] 7)
    (Eq.trans (D102Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w371) D101)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D117v : UPoly := [(1,[(1,w366)]),(2,[(11,w366)]),(3,[(1,w340),(44,w366)]),(4,[(6,w340),(78,w366)]),(5,[(1,w332),(9,w340),(59,w366)]),(6,[(2,w332),(3,w340),(14,w366)])]
lemma D117Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,7,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [5,8,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [5,7,8,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D117 : detFuel 6 M [5,7,8,10,11,12] 7 = D117v :=
  Eq.trans (layerStep 5 [5,7,8,10,11,12] 7)
    (Eq.trans (D117Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D109)) (addE (negE (mulE (Entry.off w371) D116)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D118v : UPoly := [(2,[(1,w379)]),(3,[(-1,w367),(8,w379)]),(4,[(1,w341),(1,w347),(-5,w367),(22,w379)]),(5,[(3,w341),(3,w347),(-7,w367),(24,w379)]),(6,[(2,w341),(2,w347),(-2,w367),(8,w379)])]
lemma D118Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,7,8,9,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [5,8,9,11,12] 8))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D118 : detFuel 6 M [5,7,8,9,11,12] 7 = D118v :=
  Eq.trans (layerStep 5 [5,7,8,9,11,12] 7)
    (Eq.trans (D118Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D101)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D129v : UPoly := [(2,[(1,w330)]),(3,[(8,w330),(-1,w352)]),(4,[(21,w330),(1,w338),(-5,w352),(1,w363),(1,w404)]),(5,[(20,w330),(3,w338),(-6,w352),(3,w363),(4,w404),(-1,w407),(-1,w416),(-1,w420)]),(6,[(5,w330),(2,w338),(-1,w352),(2,w363),(3,w404),(-1,w407),(-1,w416),(-2,w420)])]
lemma D129Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w426) (D [7,9,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [6,9,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [6,7,9,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D129 : detFuel 6 M [6,7,9,10,11,12] 7 = D129v :=
  Eq.trans (layerStep 5 [6,7,9,10,11,12] 7)
    (Eq.trans (D129Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w426) D122) (addE (negE (mulE (Entry.diag 2) D125)) (addE (negE (mulE (Entry.off w371) D128)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D136v : UPoly := [(1,[(-1,w339)]),(2,[(-11,w339)]),(3,[(-42,w339),(-1,w364)]),(4,[(-1,w331),(-67,w339),(-1,w346),(-6,w364)]),(5,[(-3,w331),(-43,w339),(-3,w346),(-9,w364),(-1,w377)]),(6,[(-2,w331),(-8,w339),(-2,w346),(-3,w364),(-2,w377)])]
lemma D136Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [5,9,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [5,7,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D136 : detFuel 6 M [5,7,9,10,11,12] 7 = D136v :=
  Eq.trans (layerStep 5 [5,7,9,10,11,12] 7)
    (Eq.trans (D136Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D132)) (addE (negE (mulE (Entry.off w371) D135)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D144v : UPoly := [(2,[(-1,w410)]),(3,[(1,w342),(-9,w410)]),(4,[(5,w342),(-25,w410),(-1,w425)]),(5,[(1,w333),(5,w342),(1,w370),(-1,w405),(-23,w410),(-1,w414),(-4,w425)]),(6,[(1,w333),(1,w342),(1,w370),(-1,w405),(-6,w410),(-1,w414),(-2,w425),(-1,w432)])]
lemma D144Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [5,9,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [5,6,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D144 : detFuel 6 M [5,6,9,10,11,12] 7 = D144v :=
  Eq.trans (layerStep 5 [5,6,9,10,11,12] 7)
    (Eq.trans (D144Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D132)) (addE (negE (mulE (Entry.off w371) D143)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D154v : UPoly := [(2,[(1,w330)]),(3,[(8,w330)]),(4,[(21,w330),(1,w338),(1,w404)]),(5,[(20,w330),(3,w338),(1,w363),(4,w404),(-1,w407)]),(6,[(5,w330),(2,w338),(2,w363),(3,w404),(-1,w407),(-1,w420)])]
lemma D154Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,6,7,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [5,7,10,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [5,6,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [5,6,7,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D154 : detFuel 6 M [5,6,7,10,11,12] 7 = D154v :=
  Eq.trans (layerStep 5 [5,6,7,10,11,12] 7)
    (Eq.trans (D154Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D147)) (addE (mulE (Entry.diag 2) D150) (addE (negE (mulE (Entry.off w371) D153)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D155v : UPoly := [(2,[(-1,w339)]),(3,[(-7,w339),(1,w408)]),(4,[(-1,w331),(-15,w339),(-1,w364),(6,w408)]),(5,[(-3,w331),(-11,w339),(-3,w364),(9,w408),(1,w421)]),(6,[(-2,w331),(-2,w339),(-2,w364),(4,w408),(1,w421)])]
lemma D155Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,6,7,9,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [5,7,9,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [5,6,9,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D155 : detFuel 6 M [5,6,7,9,11,12] 7 = D155v :=
  Eq.trans (layerStep 5 [5,6,7,9,11,12] 7)
    (Eq.trans (D155Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D135)) (addE (mulE (Entry.diag 2) D143) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D160v : UPoly := [(2,[(1,w426)]),(3,[(-1,w371),(9,w426)]),(4,[(-6,w371),(1,w411),(27,w426)]),(5,[(-1,w343),(-10,w371),(4,w411),(30,w426)]),(6,[(-1,w334),(-1,w343),(-4,w371),(1,w406),(2,w411),(9,w426)])]
lemma D160Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,6,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [5,8,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [5,6,8,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D160 : detFuel 6 M [5,6,8,10,11,12] 7 = D160v :=
  Eq.trans (layerStep 5 [5,6,8,10,11,12] 7)
    (Eq.trans (D160Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D109)) (addE (negE (mulE (Entry.off w371) D159)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D161v : UPoly := [(2,[(1,w366)]),(3,[(8,w366),(-1,w423)]),(4,[(1,w340),(22,w366),(-6,w423)]),(5,[(1,w332),(3,w340),(24,w366),(-1,w409),(-10,w423)]),(6,[(2,w332),(2,w340),(8,w366),(-1,w409),(-4,w423)])]
lemma D161Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,6,7,8,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [5,7,8,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [5,6,8,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D161 : detFuel 6 M [5,6,7,8,11,12] 7 = D161v :=
  Eq.trans (layerStep 5 [5,6,7,8,11,12] 7)
    (Eq.trans (D161Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D116)) (addE (mulE (Entry.diag 2) D159) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D179v : UPoly := [(4,[(-1,w403)]),(5,[(1,w374),(1,w382),(1,w397),(-4,w403)]),(6,[(2,w374),(1,w382),(1,w397),(-3,w403)])]
lemma D179Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w371) (D [4,8,9,11,12] 8))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D179 : detFuel 6 M [4,8,9,10,11,12] 7 = D179v :=
  Eq.trans (layerStep 5 [4,8,9,10,11,12] 7)
    (Eq.trans (D179Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w371) D178)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D194v : UPoly := [(2,[(-1,w393)]),(3,[(1,w368),(-9,w393)]),(4,[(6,w368),(-27,w393)]),(5,[(1,w355),(9,w368),(-31,w393)]),(6,[(2,w355),(3,w368),(-11,w393)])]
lemma D194Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,7,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [4,8,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [4,7,8,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D194 : detFuel 6 M [4,7,8,10,11,12] 7 = D194v :=
  Eq.trans (layerStep 5 [4,7,8,10,11,12] 7)
    (Eq.trans (D194Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D186)) (addE (negE (mulE (Entry.off w371) D193)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D195v : UPoly := [(3,[(-1,w402)]),(4,[(1,w369),(1,w380),(1,w394),(-6,w402)]),(5,[(4,w369),(3,w380),(3,w394),(-11,w402)]),(6,[(4,w369),(2,w380),(2,w394),(-6,w402)])]
lemma D195Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,7,8,9,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [4,8,9,11,12] 8))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D195 : detFuel 6 M [4,7,8,9,11,12] 7 = D195v :=
  Eq.trans (layerStep 5 [4,7,8,9,11,12] 7)
    (Eq.trans (D195Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D178)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D203v : UPoly := [(1,[(-1,w366)]),(2,[(-12,w366)]),(3,[(-51,w366)]),(4,[(-1,w354),(-94,w366),(-1,w378)]),(5,[(-3,w354),(-74,w366),(-3,w378)]),(6,[(-2,w354),(-19,w366),(-2,w378)])]
lemma D203Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [4,9,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [4,7,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D203 : detFuel 6 M [4,7,9,10,11,12] 7 = D203v :=
  Eq.trans (layerStep 5 [4,7,9,10,11,12] 7)
    (Eq.trans (D203Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D199)) (addE (negE (mulE (Entry.off w371) D202)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D211v : UPoly := [(2,[(-1,w426)]),(3,[(1,w371),(-10,w426)]),(4,[(6,w371),(-32,w426)]),(5,[(1,w356),(9,w371),(-1,w418),(-37,w426),(-1,w433)]),(6,[(1,w356),(4,w371),(-1,w418),(-13,w426),(-1,w433)])]
lemma D211Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [4,9,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [4,6,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D211 : detFuel 6 M [4,6,9,10,11,12] 7 = D211v :=
  Eq.trans (layerStep 5 [4,6,9,10,11,12] 7)
    (Eq.trans (D211Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D199)) (addE (negE (mulE (Entry.off w371) D210)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D221v : UPoly := [(2,[(1,w353)]),(3,[(8,w353)]),(4,[(21,w353),(1,w365),(1,w417)]),(5,[(20,w353),(3,w365),(4,w417),(-1,w422)]),(6,[(5,w353),(2,w365),(3,w417),(-1,w422)])]
lemma D221Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,6,7,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [4,7,10,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [4,6,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [4,6,7,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D221 : detFuel 6 M [4,6,7,10,11,12] 7 = D221v :=
  Eq.trans (layerStep 5 [4,6,7,10,11,12] 7)
    (Eq.trans (D221Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D214)) (addE (mulE (Entry.diag 2) D217) (addE (negE (mulE (Entry.off w371) D220)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D222v : UPoly := [(2,[(-1,w366)]),(3,[(-8,w366),(1,w423)]),(4,[(-1,w354),(-21,w366),(7,w423)]),(5,[(-3,w354),(-22,w366),(13,w423)]),(6,[(-2,w354),(-8,w366),(7,w423)])]
lemma D222Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,6,7,9,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [4,7,9,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [4,6,9,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D222 : detFuel 6 M [4,6,7,9,11,12] 7 = D222v :=
  Eq.trans (layerStep 5 [4,6,7,9,11,12] 7)
    (Eq.trans (D222Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D202)) (addE (mulE (Entry.diag 2) D210) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D227v : UPoly := [(3,[(-1,w442)]),(4,[(1,w396),(1,w428),(-7,w442)]),(5,[(-1,w373),(4,w396),(4,w428),(-14,w442)]),(6,[(-1,w357),(-1,w373),(3,w396),(1,w419),(2,w428),(-7,w442)])]
lemma D227Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,6,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [4,8,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [4,6,8,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D227 : detFuel 6 M [4,6,8,10,11,12] 7 = D227v :=
  Eq.trans (layerStep 5 [4,6,8,10,11,12] 7)
    (Eq.trans (D227Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D186)) (addE (negE (mulE (Entry.off w371) D226)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D228v : UPoly := [(3,[(-1,w393)]),(4,[(1,w368),(-6,w393),(1,w440)]),(5,[(1,w355),(3,w368),(-11,w393),(-1,w424),(4,w440)]),(6,[(2,w355),(2,w368),(-6,w393),(-1,w424),(3,w440)])]
lemma D228Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,6,7,8,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [4,7,8,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [4,6,8,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D228 : detFuel 6 M [4,6,7,8,11,12] 7 = D228v :=
  Eq.trans (layerStep 5 [4,6,7,8,11,12] 7)
    (Eq.trans (D228Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D193)) (addE (mulE (Entry.diag 2) D226) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D238v : UPoly := [(4,[(-1,w381)]),(5,[(1,w372),(-4,w381)]),(6,[(1,w372),(-3,w381)])]
lemma D238Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w371) (D [4,5,9,11,12] 8))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D238 : detFuel 6 M [4,5,9,10,11,12] 7 = D238v :=
  Eq.trans (layerStep 5 [4,5,9,10,11,12] 7)
    (Eq.trans (D238Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w371) D237)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D245v : UPoly := [(2,[(1,w366)]),(3,[(9,w366)]),(4,[(27,w366)]),(5,[(31,w366)]),(6,[(11,w366)])]
lemma D245Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,7,10,11,12] =
      addUP (mulEntry (Entry.diag 2) (D [4,5,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [4,5,7,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D245 : detFuel 6 M [4,5,7,10,11,12] 7 = D245v :=
  Eq.trans (layerStep 5 [4,5,7,10,11,12] 7)
    (Eq.trans (D245Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.diag 2) D241) (addE (negE (mulE (Entry.off w371) D244)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D246v : UPoly := [(3,[(1,w379)]),(4,[(-1,w367),(6,w379)]),(5,[(-3,w367),(11,w379)]),(6,[(-2,w367),(6,w379)])]
lemma D246Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,7,9,11,12] =
      addUP (mulEntry (Entry.diag 2) (D [4,5,9,11,12] 8)) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D246 : detFuel 6 M [4,5,7,9,11,12] 7 = D246v :=
  Eq.trans (layerStep 5 [4,5,7,9,11,12] 7)
    (Eq.trans (D246Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.diag 2) D237) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D251v : UPoly := [(3,[(1,w426)]),(4,[(-1,w371),(7,w426)]),(5,[(-4,w371),(14,w426)]),(6,[(-3,w371),(7,w426)])]
lemma D251Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,6,10,11,12] =
      addUP (mulEntry (Entry.off w426) (D [4,5,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [4,5,6,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D251 : detFuel 6 M [4,5,6,10,11,12] 7 = D251v :=
  Eq.trans (layerStep 5 [4,5,6,10,11,12] 7)
    (Eq.trans (D251Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w426) D241) (addE (negE (mulE (Entry.off w371) D250)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D252v : UPoly := [(3,[(-1,w366)]),(4,[(-6,w366),(1,w423)]),(5,[(-11,w366),(4,w423)]),(6,[(-6,w366),(3,w423)])]
lemma D252Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,6,7,11,12] =
      addUP (mulEntry (Entry.off w426) (D [4,5,7,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [4,5,6,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D252 : detFuel 6 M [4,5,6,7,11,12] 7 = D252v :=
  Eq.trans (layerStep 5 [4,5,6,7,11,12] 7)
    (Eq.trans (D252Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w426) D244) (addE (negE (mulE (Entry.diag 2) D250)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D271v : UPoly := [(1,[(1,w366)]),(2,[(13,w366)]),(3,[(60,w366)]),(4,[(1,w340),(1,w354),(118,w366),(1,w378),(1,w392)]),(5,[(4,w340),(4,w354),(92,w366),(4,w378),(4,w392)]),(6,[(1,w332),(2,w340),(2,w354),(22,w366),(2,w378),(2,w392),(1,w400)])]
lemma D271Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [8,9,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,8,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D271 : detFuel 6 M [3,8,9,10,11,12] 7 = D271v :=
  Eq.trans (layerStep 5 [3,8,9,10,11,12] 7)
    (Eq.trans (D271Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D28) (addE (negE (mulE (Entry.off w371) D270)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D286v : UPoly := [(3,[(1,w351)]),(4,[(7,w351),(-1,w360)]),(5,[(14,w351),(-4,w360)]),(6,[(7,w351),(-2,w360),(-1,w388)])]
lemma D286Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [7,8,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [3,8,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [3,7,8,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D286 : detFuel 6 M [3,7,8,10,11,12] 7 = D286v :=
  Eq.trans (layerStep 5 [3,7,8,10,11,12] 7)
    (Eq.trans (D286Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D67) (addE (negE (mulE (Entry.diag 2) D278)) (addE (negE (mulE (Entry.off w371) D285)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D287v : UPoly := [(2,[(1,w361)]),(3,[(10,w361)]),(4,[(32,w361)]),(5,[(1,w337),(37,w361),(1,w389)]),(6,[(1,w337),(13,w361),(1,w389)])]
lemma D287Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,7,8,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [7,8,9,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [3,8,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D287 : detFuel 6 M [3,7,8,9,11,12] 7 = D287v :=
  Eq.trans (layerStep 5 [3,7,8,9,11,12] 7)
    (Eq.trans (D287Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D43) (addE (negE (mulE (Entry.diag 2) D270)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D295v : UPoly := [(4,[(1,w329)]),(5,[(4,w329),(-1,w335),(-1,w350),(-1,w358)]),(6,[(3,w329),(-1,w335),(-1,w350),(-2,w358)])]
lemma D295Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [7,9,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [3,9,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [3,7,9,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D295 : detFuel 6 M [3,7,9,10,11,12] 7 = D295v :=
  Eq.trans (layerStep 5 [3,7,9,10,11,12] 7)
    (Eq.trans (D295Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D122) (addE (negE (mulE (Entry.diag 2) D291)) (addE (negE (mulE (Entry.off w371) D294)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D303v : UPoly := [(2,[(1,w339)]),(3,[(9,w339)]),(4,[(25,w339),(1,w364)]),(5,[(1,w331),(23,w339),(1,w346),(4,w364)]),(6,[(1,w331),(6,w339),(1,w346),(2,w364),(1,w377)])]
lemma D303Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,9,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,5,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D303 : detFuel 6 M [3,5,9,10,11,12] 7 = D303v :=
  Eq.trans (layerStep 5 [3,5,9,10,11,12] 7)
    (Eq.trans (D303Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D132) (addE (negE (mulE (Entry.off w371) D302)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D310v : UPoly := [(4,[(-1,w329)]),(5,[(-4,w329),(1,w335)]),(6,[(-3,w329),(1,w335),(1,w358)])]
lemma D310Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,7,10,11,12] 8)) (addUP (mulEntry (Entry.diag 2) (D [3,5,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,5,7,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D310 : detFuel 6 M [3,5,7,10,11,12] 7 = D310v :=
  Eq.trans (layerStep 5 [3,5,7,10,11,12] 7)
    (Eq.trans (D310Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D147) (addE (mulE (Entry.diag 2) D306) (addE (negE (mulE (Entry.off w371) D309)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D311v : UPoly := [(3,[(-1,w336)]),(4,[(-6,w336)]),(5,[(-9,w336),(-1,w359)]),(6,[(-4,w336),(-1,w359)])]
lemma D311Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,7,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,7,9,11,12] 8)) (addUP (mulEntry (Entry.diag 2) (D [3,5,9,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D311 : detFuel 6 M [3,5,7,9,11,12] 7 = D311v :=
  Eq.trans (layerStep 5 [3,5,7,9,11,12] 7)
    (Eq.trans (D311Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D135) (addE (mulE (Entry.diag 2) D302) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D316v : UPoly := [(2,[(-1,w366)]),(3,[(-9,w366)]),(4,[(-1,w340),(-27,w366)]),(5,[(-4,w340),(-30,w366)]),(6,[(-1,w332),(-2,w340),(-9,w366)])]
lemma D316Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,8,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,5,8,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D316 : detFuel 6 M [3,5,8,10,11,12] 7 = D316v :=
  Eq.trans (layerStep 5 [3,5,8,10,11,12] 7)
    (Eq.trans (D316Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D109) (addE (negE (mulE (Entry.off w371) D315)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D317v : UPoly := [(3,[(1,w361)]),(4,[(6,w361)]),(5,[(1,w337),(10,w361)]),(6,[(1,w337),(4,w361)])]
lemma D317Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,7,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,7,8,11,12] 8)) (addUP (mulEntry (Entry.diag 2) (D [3,5,8,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D317 : detFuel 6 M [3,5,7,8,11,12] 7 = D317v :=
  Eq.trans (layerStep 5 [3,5,7,8,11,12] 7)
    (Eq.trans (D317Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D116) (addE (mulE (Entry.diag 2) D315) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D327v : UPoly := [(2,[(1,w366)]),(3,[(10,w366)]),(4,[(32,w366)]),(5,[(1,w354),(37,w366),(1,w378)]),(6,[(1,w354),(13,w366),(1,w378)])]
lemma D327Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,9,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,4,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D327 : detFuel 6 M [3,4,9,10,11,12] 7 = D327v :=
  Eq.trans (layerStep 5 [3,4,9,10,11,12] 7)
    (Eq.trans (D327Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D199) (addE (negE (mulE (Entry.off w371) D326)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D334v : UPoly := [(4,[(-1,w351)]),(5,[(-4,w351),(1,w360)]),(6,[(-3,w351),(1,w360)])]
lemma D334Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,7,10,11,12] 8)) (addUP (mulEntry (Entry.diag 2) (D [3,4,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,4,7,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D334 : detFuel 6 M [3,4,7,10,11,12] 7 = D334v :=
  Eq.trans (layerStep 5 [3,4,7,10,11,12] 7)
    (Eq.trans (D334Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D214) (addE (mulE (Entry.diag 2) D330) (addE (negE (mulE (Entry.off w371) D333)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D335v : UPoly := [(3,[(-1,w361)]),(4,[(-7,w361)]),(5,[(-13,w361)]),(6,[(-7,w361)])]
lemma D335Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,7,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,7,9,11,12] 8)) (addUP (mulEntry (Entry.diag 2) (D [3,4,9,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D335 : detFuel 6 M [3,4,7,9,11,12] 7 = D335v :=
  Eq.trans (layerStep 5 [3,4,7,9,11,12] 7)
    (Eq.trans (D335Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D202) (addE (mulE (Entry.diag 2) D326) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D340v : UPoly := [(3,[(1,w393)]),(4,[(-1,w368),(7,w393)]),(5,[(-4,w368),(14,w393)]),(6,[(-1,w355),(-2,w368),(7,w393)])]
lemma D340Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,8,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,4,8,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D340 : detFuel 6 M [3,4,8,10,11,12] 7 = D340v :=
  Eq.trans (layerStep 5 [3,4,8,10,11,12] 7)
    (Eq.trans (D340Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D186) (addE (negE (mulE (Entry.off w371) D339)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D341v : UPoly := [(4,[(-1,w390)]),(5,[(1,w362),(-4,w390)]),(6,[(1,w362),(-3,w390)])]
lemma D341Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,7,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,7,8,11,12] 8)) (addUP (mulEntry (Entry.diag 2) (D [3,4,8,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D341 : detFuel 6 M [3,4,7,8,11,12] 7 = D341v :=
  Eq.trans (layerStep 5 [3,4,7,8,11,12] 7)
    (Eq.trans (D341Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D193) (addE (mulE (Entry.diag 2) D339) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D347v : UPoly := [(3,[(1,w366)]),(4,[(7,w366)]),(5,[(14,w366)]),(6,[(7,w366)])]
lemma D347Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,5,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,4,5,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D347 : detFuel 6 M [3,4,5,10,11,12] 7 = D347v :=
  Eq.trans (layerStep 5 [3,4,5,10,11,12] 7)
    (Eq.trans (D347Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D241) (addE (negE (mulE (Entry.off w371) D346)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D348v : UPoly := [(4,[(1,w361)]),(5,[(4,w361)]),(6,[(3,w361)])]
lemma D348Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,5,7,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,7,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [3,4,5,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D348 : detFuel 6 M [3,4,5,7,11,12] 7 = D348v :=
  Eq.trans (layerStep 5 [3,4,5,7,11,12] 7)
    (Eq.trans (D348Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D244) (addE (negE (mulE (Entry.diag 2) D346)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D359v : UPoly := [(2,[(-1,w353)]),(3,[(-9,w353)]),(4,[(-27,w353),(-1,w365)]),(5,[(-30,w353),(-4,w365)]),(6,[(-9,w353),(-2,w365),(-1,w391)])]
lemma D359Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,6,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,8,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w426) (D [3,8,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [3,6,8,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D359 : detFuel 6 M [3,6,8,10,11,12] 7 = D359v :=
  Eq.trans (layerStep 5 [3,6,8,10,11,12] 7)
    (Eq.trans (D359Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D74) (addE (negE (mulE (Entry.off w426) D278)) (addE (negE (mulE (Entry.off w371) D358)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D360v : UPoly := [(2,[(1,w366)]),(3,[(9,w366)]),(4,[(1,w354),(25,w366)]),(5,[(1,w340),(4,w354),(23,w366),(1,w392)]),(6,[(1,w332),(1,w340),(2,w354),(6,w366),(1,w392)])]
lemma D360Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,6,8,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,8,9,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w426) (D [3,8,9,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D360 : detFuel 6 M [3,6,8,9,11,12] 7 = D360v :=
  Eq.trans (layerStep 5 [3,6,8,9,11,12] 7)
    (Eq.trans (D360Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D59) (addE (negE (mulE (Entry.off w426) D270)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D362v : UPoly := [(3,[(-1,w379)]),(4,[(1,w367),(-6,w379)]),(5,[(-1,w341),(-1,w347),(3,w367),(-10,w379)]),(6,[(-1,w341),(-1,w347),(1,w367),(-4,w379)])]
lemma D362Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,8,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,8,9,11,12] 8)) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D362 : detFuel 6 M [3,5,8,9,11,12] 7 = D362v :=
  Eq.trans (layerStep 5 [3,5,8,9,11,12] 7)
    (Eq.trans (D362Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D101) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D367v : UPoly := [(3,[(-1,w330)]),(4,[(-6,w330),(1,w352)]),(5,[(-10,w330),(-1,w338),(3,w352),(-1,w363)]),(6,[(-4,w330),(-1,w338),(1,w352),(-1,w363)])]
lemma D367Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,9,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w426) (D [3,9,10,11,12] 8))) (addUP (negUP (mulEntry (Entry.off w371) (D [3,6,9,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D367 : detFuel 6 M [3,6,9,10,11,12] 7 = D367v :=
  Eq.trans (layerStep 5 [3,6,9,10,11,12] 7)
    (Eq.trans (D367Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D125) (addE (negE (mulE (Entry.off w426) D291)) (addE (negE (mulE (Entry.off w371) D366)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D371v : UPoly := [(3,[(1,w330)]),(4,[(6,w330)]),(5,[(10,w330),(1,w338)]),(6,[(4,w330),(1,w338),(1,w363)])]
lemma D371Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,6,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,10,11,12] 8)) (addUP (mulEntry (Entry.off w426) (D [3,5,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,5,6,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D371 : detFuel 6 M [3,5,6,10,11,12] 7 = D371v :=
  Eq.trans (layerStep 5 [3,5,6,10,11,12] 7)
    (Eq.trans (D371Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D150) (addE (mulE (Entry.off w426) D306) (addE (negE (mulE (Entry.off w371) D370)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D372v : UPoly := [(3,[(-1,w339)]),(4,[(-5,w339)]),(5,[(-1,w331),(-5,w339),(-1,w364)]),(6,[(-1,w331),(-1,w339),(-1,w364)])]
lemma D372Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,6,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,9,11,12] 8)) (addUP (mulEntry (Entry.off w426) (D [3,5,9,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D372 : detFuel 6 M [3,5,6,9,11,12] 7 = D372v :=
  Eq.trans (layerStep 5 [3,5,6,9,11,12] 7)
    (Eq.trans (D372Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D143) (addE (mulE (Entry.off w426) D302) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D374v : UPoly := [(3,[(1,w366)]),(4,[(6,w366)]),(5,[(1,w340),(10,w366)]),(6,[(1,w332),(1,w340),(4,w366)])]
lemma D374Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,6,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,8,11,12] 8)) (addUP (mulEntry (Entry.off w426) (D [3,5,8,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D374 : detFuel 6 M [3,5,6,8,11,12] 7 = D374v :=
  Eq.trans (layerStep 5 [3,5,6,8,11,12] 7)
    (Eq.trans (D374Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D159) (addE (mulE (Entry.off w426) D315) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D377v : UPoly := [(4,[(1,w402)]),(5,[(-1,w369),(-1,w380),(-1,w394),(4,w402)]),(6,[(-2,w369),(-1,w380),(-1,w394),(3,w402)])]
lemma D377Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,8,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,8,9,11,12] 8)) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D377 : detFuel 6 M [3,4,8,9,11,12] 7 = D377v :=
  Eq.trans (layerStep 5 [3,4,8,9,11,12] 7)
    (Eq.trans (D377Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D178) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D382v : UPoly := [(3,[(1,w353)]),(4,[(6,w353)]),(5,[(10,w353),(1,w365)]),(6,[(4,w353),(1,w365)])]
lemma D382Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,6,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,10,11,12] 8)) (addUP (mulEntry (Entry.off w426) (D [3,4,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,4,6,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D382 : detFuel 6 M [3,4,6,10,11,12] 7 = D382v :=
  Eq.trans (layerStep 5 [3,4,6,10,11,12] 7)
    (Eq.trans (D382Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D217) (addE (mulE (Entry.off w426) D330) (addE (negE (mulE (Entry.off w371) D381)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D383v : UPoly := [(3,[(-1,w366)]),(4,[(-6,w366)]),(5,[(-1,w354),(-9,w366)]),(6,[(-1,w354),(-4,w366)])]
lemma D383Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,6,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,9,11,12] 8)) (addUP (mulEntry (Entry.off w426) (D [3,4,9,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D383 : detFuel 6 M [3,4,6,9,11,12] 7 = D383v :=
  Eq.trans (layerStep 5 [3,4,6,9,11,12] 7)
    (Eq.trans (D383Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D210) (addE (mulE (Entry.off w426) D326) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D385v : UPoly := [(4,[(-1,w393)]),(5,[(1,w368),(-4,w393)]),(6,[(1,w355),(1,w368),(-3,w393)])]
lemma D385Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,6,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,8,11,12] 8)) (addUP (mulEntry (Entry.off w426) (D [3,4,8,11,12] 8)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D385 : detFuel 6 M [3,4,6,8,11,12] 7 = D385v :=
  Eq.trans (layerStep 5 [3,4,6,8,11,12] 7)
    (Eq.trans (D385Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D226) (addE (mulE (Entry.off w426) D339) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D388v : UPoly := [(4,[(1,w379)]),(5,[(-1,w367),(4,w379)]),(6,[(-1,w367),(3,w379)])]
lemma D388Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,5,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,9,11,12] 8)) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D388 : detFuel 6 M [3,4,5,9,11,12] 7 = D388v :=
  Eq.trans (layerStep 5 [3,4,5,9,11,12] 7)
    (Eq.trans (D388Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D237) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D390v : UPoly := [(4,[(1,w366)]),(5,[(4,w366)]),(6,[(3,w366)])]
lemma D390Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,5,6,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,6,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w426) (D [3,4,5,11,12] 8))) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D390 : detFuel 6 M [3,4,5,6,11,12] 7 = D390v :=
  Eq.trans (layerStep 5 [3,4,5,6,11,12] 7)
    (Eq.trans (D390Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D250) (addE (negE (mulE (Entry.off w426) D346)) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D410 : detFuel 6 M [2,8,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D425 : detFuel 6 M [2,7,8,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D426 : detFuel 6 M [2,7,8,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D434 : detFuel 6 M [2,7,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D442 : detFuel 6 M [2,5,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D449 : detFuel 6 M [2,5,7,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D450 : detFuel 6 M [2,5,7,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D455 : detFuel 6 M [2,5,8,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D456 : detFuel 6 M [2,5,7,8,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D466 : detFuel 6 M [2,4,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D473 : detFuel 6 M [2,4,7,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D474 : detFuel 6 M [2,4,7,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D479 : detFuel 6 M [2,4,8,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D480 : detFuel 6 M [2,4,7,8,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D486 : detFuel 6 M [2,4,5,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D487 : detFuel 6 M [2,4,5,7,11,12] 7 = [] := by decide +kernel
def D491v : UPoly := [(3,[(1,w434)]),(4,[(-1,w427),(6,w434)]),(5,[(1,w412),(1,w415),(-3,w427),(10,w434)]),(6,[(1,w412),(1,w415),(-1,w427),(4,w434)])]
lemma D491Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [5,6,8,9,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [5,8,9,11,12] 8))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D491 : detFuel 6 M [5,6,8,9,11,12] 7 = D491v :=
  Eq.trans (layerStep 5 [5,6,8,9,11,12] 7)
    (Eq.trans (D491Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D101)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D500 : detFuel 6 M [2,6,8,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D501 : detFuel 6 M [2,6,8,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D503 : detFuel 6 M [2,5,8,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D508 : detFuel 6 M [2,6,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D512 : detFuel 6 M [2,5,6,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D513 : detFuel 6 M [2,5,6,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D515 : detFuel 6 M [2,5,6,8,11,12] 7 = [] := by decide +kernel
def D518v : UPoly := [(4,[(-1,w448)]),(5,[(1,w429),(1,w435),(1,w443),(-4,w448)]),(6,[(2,w429),(1,w435),(1,w443),(-3,w448)])]
lemma D518Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,6,8,9,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [4,8,9,11,12] 8))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D518 : detFuel 6 M [4,6,8,9,11,12] 7 = D518v :=
  Eq.trans (layerStep 5 [4,6,8,9,11,12] 7)
    (Eq.trans (D518Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D178)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D520 : detFuel 6 M [2,4,8,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D525 : detFuel 6 M [2,4,6,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D526 : detFuel 6 M [2,4,6,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D528 : detFuel 6 M [2,4,6,8,11,12] 7 = [] := by decide +kernel
def D531v : UPoly := [(4,[(1,w434)]),(5,[(-1,w427),(4,w434)]),(6,[(-1,w427),(3,w434)])]
lemma D531Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,6,9,11,12] =
      addUP (mulEntry (Entry.off w426) (D [4,5,9,11,12] 8)) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D531 : detFuel 6 M [4,5,6,9,11,12] 7 = D531v :=
  Eq.trans (layerStep 5 [4,5,6,9,11,12] 7)
    (Eq.trans (D531Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w426) D237) (Eq.refl ([] : UPoly))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D533 : detFuel 6 M [2,4,5,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D535 : detFuel 6 M [2,4,5,6,11,12] 7 = [] := by decide +kernel
def D552v : UPoly := [(6,[(1,w349)])]
lemma D552Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,6,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,7,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w426) (D [3,7,10,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [3,6,10,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w371) (D [3,6,7,11,12] 8))) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D552 : detFuel 6 M [3,6,7,10,11,12] 7 = D552v :=
  Eq.trans (layerStep 5 [3,6,7,10,11,12] 7)
    (Eq.trans (D552Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D542) (addE (negE (mulE (Entry.off w426) D545)) (addE (mulE (Entry.diag 2) D548) (addE (negE (mulE (Entry.off w371) D551)) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D553v : UPoly := [(4,[(1,w329)]),(5,[(4,w329),(-1,w350)]),(6,[(3,w329),(-1,w350)])]
lemma D553Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,6,7,9,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,7,9,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w426) (D [3,7,9,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [3,6,9,11,12] 8)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D553 : detFuel 6 M [3,6,7,9,11,12] 7 = D553v :=
  Eq.trans (layerStep 5 [3,6,7,9,11,12] 7)
    (Eq.trans (D553Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D128) (addE (negE (mulE (Entry.off w426) D294)) (addE (mulE (Entry.diag 2) D366) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D555v : UPoly := [(3,[(1,w351)]),(4,[(7,w351)]),(5,[(14,w351)]),(6,[(7,w351)])]
lemma D555Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,6,7,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,7,8,11,12] 8)) (addUP (negUP (mulEntry (Entry.off w426) (D [3,7,8,11,12] 8))) (addUP (mulEntry (Entry.diag 2) (D [3,6,8,11,12] 8)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D555 : detFuel 6 M [3,6,7,8,11,12] 7 = D555v :=
  Eq.trans (layerStep 5 [3,6,7,8,11,12] 7)
    (Eq.trans (D555Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D81) (addE (negE (mulE (Entry.off w426) D285)) (addE (mulE (Entry.diag 2) D358) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D558v : UPoly := [(4,[(1,w351)]),(5,[(4,w351)]),(6,[(3,w351)])]
lemma D558Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,6,7,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,7,11,12] 8)) (addUP (mulEntry (Entry.off w426) (D [3,4,7,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [3,4,6,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D558 : detFuel 6 M [3,4,6,7,11,12] 7 = D558v :=
  Eq.trans (layerStep 5 [3,4,6,7,11,12] 7)
    (Eq.trans (D558Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D220) (addE (mulE (Entry.off w426) D333) (addE (negE (mulE (Entry.diag 2) D381)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D571 : detFuel 6 M [2,6,7,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D572 : detFuel 6 M [2,6,7,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D574 : detFuel 6 M [2,6,7,8,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D577 : detFuel 6 M [2,4,6,7,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D588 : detFuel 6 M [2,3,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D595 : detFuel 6 M [2,3,7,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D596 : detFuel 6 M [2,3,7,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D601 : detFuel 6 M [2,3,8,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D602 : detFuel 6 M [2,3,7,8,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D608 : detFuel 6 M [2,3,4,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D609 : detFuel 6 M [2,3,4,7,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D613 : detFuel 6 M [2,3,8,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D618 : detFuel 6 M [2,3,6,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D619 : detFuel 6 M [2,3,6,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D621 : detFuel 6 M [2,3,6,8,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D624 : detFuel 6 M [2,3,4,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D626 : detFuel 6 M [2,3,4,6,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D634 : detFuel 6 M [2,3,5,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D635 : detFuel 6 M [2,3,5,9,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D637 : detFuel 6 M [2,3,5,8,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D640 : detFuel 6 M [2,3,4,8,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D643 : detFuel 6 M [2,3,4,5,11,12] 7 = [] := by decide +kernel
def D652v : UPoly := [(6,[(-1,w374)])]
lemma D652Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w371) (D [4,5,8,11,12] 8))) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D652 : detFuel 6 M [4,5,8,10,11,12] 7 = D652v :=
  Eq.trans (layerStep 5 [4,5,8,10,11,12] 7)
    (Eq.trans (D652Expand (detFuel 5 M))
      (Eq.trans (addE (negE (mulE (Entry.off w371) D651)) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D653v : UPoly := [(5,[(1,w369)]),(6,[(2,w369)])]
lemma D653Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,7,8,11,12] =
      addUP (mulEntry (Entry.diag 2) (D [4,5,8,11,12] 8)) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D653 : detFuel 6 M [4,5,7,8,11,12] 7 = D653v :=
  Eq.trans (layerStep 5 [4,5,7,8,11,12] 7)
    (Eq.trans (D653Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.diag 2) D651) (Eq.refl ([] : UPoly))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D752 : detFuel 6 M [4,5,8,9,11,12] 7 = [] := by decide +kernel
def D754v : UPoly := [(6,[(1,w429)])]
lemma D754Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [4,5,6,8,11,12] =
      addUP (mulEntry (Entry.off w426) (D [4,5,8,11,12] 8)) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D754 : detFuel 6 M [4,5,6,8,11,12] 7 = D754v :=
  Eq.trans (layerStep 5 [4,5,6,8,11,12] 7)
    (Eq.trans (D754Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w426) D651) (Eq.refl ([] : UPoly))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D695 : detFuel 6 M [1,7,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D772 : detFuel 6 M [1,6,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D809 : detFuel 6 M [1,6,7,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D810 : detFuel 6 M [1,6,7,9,11,12] 7 = [] := by decide +kernel
def D869v : UPoly := [(6,[(1,w369)])]
lemma D869Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,4,5,8,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,8,11,12] 8)) ([]) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D869 : detFuel 6 M [3,4,5,8,11,12] 7 = D869v :=
  Eq.trans (layerStep 5 [3,4,5,8,11,12] 7)
    (Eq.trans (D869Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D651) (Eq.refl ([] : UPoly))) (by decide +kernel)))
def D890v : UPoly := [(4,[(1,w329)]),(5,[(4,w329)]),(6,[(3,w329)])]
lemma D890Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 7 [] [3,5,6,7,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,7,11,12] 8)) (addUP (mulEntry (Entry.off w426) (D [3,5,7,11,12] 8)) (addUP (negUP (mulEntry (Entry.diag 2) (D [3,5,6,11,12] 8))) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D890 : detFuel 6 M [3,5,6,7,11,12] 7 = D890v :=
  Eq.trans (layerStep 5 [3,5,6,7,11,12] 7)
    (Eq.trans (D890Expand (detFuel 5 M))
      (Eq.trans (addE (mulE (Entry.off w366) D153) (addE (mulE (Entry.off w426) D309) (addE (negE (mulE (Entry.diag 2) D370)) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D894 : detFuel 6 M [2,5,6,7,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D898 : detFuel 6 M [2,3,5,7,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D902 : detFuel 6 M [2,3,5,6,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1063 : detFuel 6 M [0,7,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1135 : detFuel 6 M [0,6,9,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1172 : detFuel 6 M [0,6,7,10,11,12] 7 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1173 : detFuel 6 M [0,6,7,9,11,12] 7 = [] := by decide +kernel
def D84vu6 : LPoly := [(1,w293),(4,w301),(23,w309),(1,w323),(4,w332),(23,w340),(20,w354),(339,w366),(20,w378),(23,w392),(4,w400),(1,w409),(23,w423),(4,w431),(1,w439)]
def D84vu7 : LPoly := [(1,w288),(1,w293),(2,w301),(6,w309),(1,w323),(3,w332),(5,w340),(6,w354),(48,w366),(6,w378),(5,w392),(3,w400),(1,w409),(6,w423),(2,w431),(1,w439),(1,w444)]
def D84v : UPoly := [(0,[(1,w366)]),(1,[(18,w366)]),(2,[(127,w366)]),(3,[(1,w309),(1,w340),(1,w354),(448,w366),(1,w378),(1,w392),(1,w423)]),(4,[(9,w309),(9,w340),(8,w354),(833,w366),(8,w378),(9,w392),(9,w423)]),(5,[(1,w301),(25,w309),(1,w332),(25,w340),(21,w354),(789,w366),(21,w378),(25,w392),(1,w400),(25,w423),(1,w431)]),(6,D84vu6),(7,D84vu7)]
lemma D84Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [7,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [6,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [6,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [6,7,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D84 : detFuel 7 M [6,7,8,9,10,11,12] 6 = D84v :=
  Eq.trans (layerStep 6 [6,7,8,9,10,11,12] 6)
    (Eq.trans (D84Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D44) (addE (negE (mulE (Entry.off w306) D60)) (addE (negE (mulE (Entry.off w379) D82)) (addE (mulE (Entry.off w366) D83) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D119vu6 : LPoly := [(-1,w294),(-1,w296),(3,w310),(-10,w315),(2,w341),(-6,w347),(-7,w367),(-35,w379),(1,w468),(9,w472),(10,w479),(169,w487),(10,w492),(9,w500),(1,w505)]
def D119vu7 : LPoly := [(-1,w294),(-1,w296),(1,w310),(-4,w315),(-1,w347),(-2,w367),(-6,w379),(2,w468),(3,w472),(4,w479),(31,w487),(4,w492),(3,w500),(2,w505)]
def D119v : UPoly := [(1,[(1,w487)]),(2,[(-1,w379),(15,w487)]),(3,[(-10,w379),(85,w487)]),(4,[(-1,w315),(-1,w347),(-1,w367),(-36,w379),(1,w472),(1,w479),(228,w487),(1,w492),(1,w500)]),(5,[(1,w310),(-6,w315),(1,w341),(-5,w347),(-5,w367),(-56,w379),(6,w472),(6,w479),(296,w487),(6,w492),(6,w500)]),(6,D119vu6),(7,D119vu7)]
lemma D119Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w487) (D [7,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [5,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [5,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [5,7,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D119 : detFuel 7 M [5,7,8,9,10,11,12] 6 = D119v :=
  Eq.trans (layerStep 6 [5,7,8,9,10,11,12] 6)
    (Eq.trans (D119Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w487) D44) (addE (negE (mulE (Entry.off w306) D102)) (addE (negE (mulE (Entry.off w379) D117)) (addE (mulE (Entry.off w366) D118) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D156vu6 : LPoly := [(1,w287),(5,w292),(1,w308),(7,w331),(83,w339),(7,w346),(23,w364),(4,w377),(5,w408),(1,w413),(1,w421),(20,w467),(3,w471),(-6,w477),(3,w485),(4,w508),(-1,w510),(-1,w513),(-1,w517)]
def D156vu7 : LPoly := [(1,w287),(1,w292),(1,w308),(3,w331),(11,w339),(3,w346),(5,w364),(3,w377),(1,w408),(1,w413),(1,w421),(1,w430),(5,w467),(2,w471),(-1,w477),(2,w485),(3,w508),(-1,w510),(-1,w513),(-2,w517)]
def D156v : UPoly := [(1,[(1,w339)]),(2,[(14,w339)]),(3,[(72,w339),(1,w364),(1,w467)]),(4,[(1,w292),(1,w331),(169,w339),(1,w346),(9,w364),(1,w408),(8,w467),(-1,w477)]),(5,[(5,w292),(5,w331),(183,w339),(5,w346),(25,w364),(1,w377),(5,w408),(21,w467),(1,w471),(-5,w477),(1,w485),(1,w508)]),(6,D156vu6),(7,D156vu7)]
lemma D156Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [5,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w487) (D [6,7,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [5,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [5,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [5,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [5,6,7,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D156 : detFuel 7 M [5,6,7,9,10,11,12] 6 = D156v :=
  Eq.trans (layerStep 6 [5,6,7,9,10,11,12] 6)
    (Eq.trans (D156Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w487) D129) (addE (negE (mulE (Entry.diag 3) D136)) (addE (mulE (Entry.off w306) D144) (addE (negE (mulE (Entry.off w379) D154)) (addE (mulE (Entry.off w366) D155) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D162vu7 : LPoly := [(-1,w288),(-1,w293),(-4,w309),(-3,w332),(-5,w340),(-25,w366),(-1,w409),(-4,w423),(11,w478),(4,w486),(2,w499),(7,w514),(-2,w518),(-1,w527)]
def D162v : UPoly := [(1,[(-1,w366)]),(2,[(-14,w366),(1,w478)]),(3,[(-1,w340),(-75,w366),(11,w478)]),(4,[(-1,w309),(-9,w340),(-193,w366),(-1,w423),(44,w478),(1,w486),(1,w514)]),(5,[(-6,w309),(-1,w332),(-25,w340),(-244,w366),(-6,w423),(77,w478),(6,w486),(7,w514),(-1,w518)]),(6,[(-1,w293),(-10,w309),(-4,w332),(-23,w340),(-137,w366),(-1,w409),(-10,w423),(55,w478),(10,w486),(1,w499),(14,w514),(-4,w518)]),(7,D162vu7)]
lemma D162Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [5,6,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w487) (D [6,7,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [5,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [5,6,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [5,6,7,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D162 : detFuel 7 M [5,6,7,8,10,11,12] 6 = D162v :=
  Eq.trans (layerStep 6 [5,6,7,8,10,11,12] 6)
    (Eq.trans (D162Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w487) D82) (addE (negE (mulE (Entry.diag 3) D117)) (addE (mulE (Entry.off w306) D160) (addE (mulE (Entry.off w366) D161) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D196v : UPoly := [(3,[(1,w402)]),(4,[(-1,w380),(8,w402)]),(5,[(1,w328),(1,w369),(-5,w380),(1,w394),(21,w402)]),(6,[(-1,w312),(-1,w316),(-1,w325),(4,w328),(3,w369),(-6,w380),(3,w394),(20,w402)]),(7,[(-2,w312),(-1,w316),(-1,w325),(3,w328),(2,w369),(-1,w380),(2,w394),(5,w402)])]
lemma D196Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w306) (D [4,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [4,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [4,7,8,9,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D196 : detFuel 7 M [4,7,8,9,10,11,12] 6 = D196v :=
  Eq.trans (layerStep 6 [4,7,8,9,10,11,12] 6)
    (Eq.trans (D196Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.off w306) D179)) (addE (negE (mulE (Entry.off w379) D194)) (addE (mulE (Entry.off w366) D195) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D223v : UPoly := [(1,[(1,w366)]),(2,[(15,w366)]),(3,[(84,w366)]),(4,[(1,w309),(1,w354),(221,w366),(1,w378),(1,w423)]),(5,[(6,w309),(5,w354),(282,w366),(5,w378),(6,w423)]),(6,[(1,w301),(9,w309),(7,w354),(162,w366),(7,w378),(9,w423),(1,w431)]),(7,[(1,w301),(4,w309),(3,w354),(31,w366),(3,w378),(4,w423),(1,w431)])]
lemma D223Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [4,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [4,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [4,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [4,6,7,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D223 : detFuel 7 M [4,6,7,9,10,11,12] 6 = D223v :=
  Eq.trans (layerStep 6 [4,6,7,9,10,11,12] 6)
    (Eq.trans (D223Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D203)) (addE (mulE (Entry.off w306) D211) (addE (negE (mulE (Entry.off w379) D221)) (addE (mulE (Entry.off w366) D222) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D229v : UPoly := [(2,[(1,w393)]),(3,[(-1,w368),(12,w393)]),(4,[(-9,w368),(52,w393)]),(5,[(1,w324),(-1,w355),(-25,w368),(99,w393),(1,w440)]),(6,[(-1,w311),(4,w324),(-4,w355),(-23,w368),(79,w393),(-1,w424),(4,w440)]),(7,[(-1,w302),(-1,w311),(3,w324),(-3,w355),(-5,w368),(20,w393),(-1,w424),(3,w440)])]
lemma D229Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,6,7,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [4,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [4,6,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [4,6,7,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D229 : detFuel 7 M [4,6,7,8,10,11,12] 6 = D229v :=
  Eq.trans (layerStep 6 [4,6,7,8,10,11,12] 6)
    (Eq.trans (D229Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D194)) (addE (mulE (Entry.off w306) D227) (addE (mulE (Entry.off w366) D228) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D247v : UPoly := [(2,[(1,w487)]),(3,[(-1,w379),(12,w487)]),(4,[(-8,w379),(51,w487)]),(5,[(-1,w315),(-1,w367),(-21,w379),(1,w479),(94,w487),(1,w492)]),(6,[(1,w310),(-4,w315),(-3,w367),(-20,w379),(3,w479),(74,w487),(3,w492)]),(7,[(1,w310),(-3,w315),(-2,w367),(-5,w379),(2,w479),(19,w487),(2,w492)])]
lemma D247Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,5,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w487) (D [4,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [4,5,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [4,5,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [4,5,7,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D247 : detFuel 7 M [4,5,7,9,10,11,12] 6 = D247v :=
  Eq.trans (layerStep 6 [4,5,7,9,10,11,12] 6)
    (Eq.trans (D247Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.off w487) D203)) (addE (mulE (Entry.off w306) D238) (addE (negE (mulE (Entry.off w379) D245)) (addE (mulE (Entry.off w366) D246) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D253v : UPoly := [(2,[(1,w366)]),(3,[(12,w366),(-1,w478)]),(4,[(52,w366),(-8,w478)]),(5,[(1,w309),(99,w366),(1,w423),(-21,w478),(-1,w486),(-1,w514)]),(6,[(4,w309),(79,w366),(4,w423),(-20,w478),(-3,w486),(-4,w514),(1,w518)]),(7,[(3,w309),(20,w366),(3,w423),(-5,w478),(-2,w486),(-3,w514),(1,w518)])]
lemma D253Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,5,6,7,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w487) (D [4,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [4,5,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [4,5,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [4,5,6,7,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D253 : detFuel 7 M [4,5,6,7,10,11,12] 6 = D253v :=
  Eq.trans (layerStep 6 [4,5,6,7,10,11,12] 6)
    (Eq.trans (D253Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.off w487) D221)) (addE (mulE (Entry.diag 3) D245) (addE (negE (mulE (Entry.off w306) D251)) (addE (mulE (Entry.off w366) D252) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D288v : UPoly := [(1,[(1,w306)]),(2,[(14,w306)]),(3,[(72,w306),(1,w361)]),(4,[(1,w291),(1,w299),(168,w306),(1,w314),(1,w321),(9,w361)]),(5,[(5,w291),(5,w299),(178,w306),(5,w314),(5,w321),(25,w361),(1,w376)]),(6,[(1,w286),(5,w291),(6,w299),(77,w306),(6,w314),(5,w321),(1,w326),(1,w337),(23,w361),(4,w376),(1,w389)]),(7,[(1,w286),(1,w291),(2,w299),(9,w306),(2,w314),(1,w321),(1,w326),(1,w337),(6,w361),(2,w376),(1,w389),(1,w398)])]
lemma D288Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [7,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [3,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [3,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,7,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D288 : detFuel 7 M [3,7,8,9,10,11,12] 6 = D288v :=
  Eq.trans (layerStep 6 [3,7,8,9,10,11,12] 6)
    (Eq.trans (D288Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D44) (addE (negE (mulE (Entry.off w306) D271)) (addE (negE (mulE (Entry.off w379) D286)) (addE (mulE (Entry.off w366) D287) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D312vu7 : LPoly := [(-1,w285),(-2,w290),(-1,w295),(-1,w304),(-1,w313),(-1,w336),(-1,w345),(-1,w359),(-1,w375),(-3,w466),(1,w470),(1,w475),(2,w483)]
def D312v : UPoly := [(2,[(-1,w290)]),(3,[(-10,w290)]),(4,[(-33,w290),(-1,w304),(-1,w336)]),(5,[(-1,w285),(-42,w290),(-1,w295),(-5,w304),(-5,w336),(-1,w466)]),(6,[(-2,w285),(-20,w290),(-2,w295),(-5,w304),(-1,w313),(-5,w336),(-1,w345),(-1,w359),(-4,w466),(1,w470),(1,w475),(1,w483)]),(7,D312vu7)]
lemma D312Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,5,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [5,7,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [3,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [3,5,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [3,5,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,5,7,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D312 : detFuel 7 M [3,5,7,9,10,11,12] 6 = D312v :=
  Eq.trans (layerStep 6 [3,5,7,9,10,11,12] 6)
    (Eq.trans (D312Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D136) (addE (negE (mulE (Entry.off w487) D295)) (addE (mulE (Entry.off w306) D303) (addE (negE (mulE (Entry.off w379) D310)) (addE (mulE (Entry.off w366) D311) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D318v : UPoly := [(2,[(1,w306)]),(3,[(10,w306)]),(4,[(1,w291),(35,w306),(1,w361),(-1,w476)]),(5,[(5,w291),(51,w306),(6,w361),(-7,w476),(1,w484)]),(6,[(1,w286),(5,w291),(29,w306),(1,w337),(10,w361),(-14,w476),(4,w484)]),(7,[(1,w286),(1,w291),(5,w306),(1,w337),(4,w361),(-7,w476),(2,w484),(1,w498)])]
lemma D318Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,5,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [5,7,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [3,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [3,5,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [3,5,7,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D318 : detFuel 7 M [3,5,7,8,10,11,12] 6 = D318v :=
  Eq.trans (layerStep 6 [3,5,7,8,10,11,12] 6)
    (Eq.trans (D318Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D117) (addE (negE (mulE (Entry.off w487) D286)) (addE (mulE (Entry.off w306) D316) (addE (mulE (Entry.off w366) D317) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D336v : UPoly := [(2,[(-1,w306)]),(3,[(-11,w306)]),(4,[(-41,w306),(-1,w361)]),(5,[(-1,w299),(-62,w306),(-1,w314),(-6,w361)]),(6,[(-2,w299),(-37,w306),(-2,w314),(-9,w361),(-1,w376)]),(7,[(-1,w299),(-6,w306),(-1,w314),(-4,w361),(-1,w376)])]
lemma D336Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,7,9,10,11,12] 7)) (addUP (mulEntry (Entry.off w306) (D [3,4,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [3,4,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,4,7,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D336 : detFuel 7 M [3,4,7,9,10,11,12] 6 = D336v :=
  Eq.trans (layerStep 6 [3,4,7,9,10,11,12] 6)
    (Eq.trans (D336Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D203) (addE (mulE (Entry.off w306) D327) (addE (negE (mulE (Entry.off w379) D334)) (addE (mulE (Entry.off w366) D335) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D342v : UPoly := [(3,[(-1,w322)]),(4,[(1,w307),(-8,w322)]),(5,[(5,w307),(-20,w322),(-1,w390)]),(6,[(1,w300),(5,w307),(-17,w322),(1,w362),(-4,w390)]),(7,[(1,w300),(1,w307),(-4,w322),(1,w362),(-3,w390)])]
lemma D342Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,7,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w306) (D [3,4,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [3,4,7,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D342 : detFuel 7 M [3,4,7,8,10,11,12] 6 = D342v :=
  Eq.trans (layerStep 6 [3,4,7,8,10,11,12] 6)
    (Eq.trans (D342Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D194) (addE (mulE (Entry.off w306) D340) (addE (mulE (Entry.off w366) D341) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D349v : UPoly := [(3,[(1,w306)]),(4,[(8,w306)]),(5,[(20,w306),(1,w361),(-1,w476)]),(6,[(17,w306),(4,w361),(-4,w476),(1,w484)]),(7,[(4,w306),(3,w361),(-3,w476),(1,w484)])]
lemma D349Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,5,7,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,5,7,10,11,12] 7)) (addUP (mulEntry (Entry.off w487) (D [3,4,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [3,4,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,4,5,7,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D349 : detFuel 7 M [3,4,5,7,10,11,12] 6 = D349v :=
  Eq.trans (layerStep 6 [3,4,5,7,10,11,12] 6)
    (Eq.trans (D349Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D245) (addE (mulE (Entry.off w487) D334) (addE (negE (mulE (Entry.off w306) D347)) (addE (mulE (Entry.off w366) D348) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D361v : UPoly := [(1,[(-1,w366)]),(2,[(-15,w366)]),(3,[(-1,w309),(-84,w366)]),(4,[(-9,w309),(-1,w340),(-1,w354),(-220,w366),(-1,w378),(-1,w392)]),(5,[(-1,w301),(-25,w309),(-6,w340),(-5,w354),(-276,w366),(-5,w378),(-6,w392)]),(6,[(-1,w293),(-4,w301),(-23,w309),(-1,w323),(-1,w332),(-9,w340),(-6,w354),(-153,w366),(-6,w378),(-9,w392),(-1,w400)]),(7,[(-1,w288),(-1,w293),(-2,w301),(-6,w309),(-1,w323),(-1,w332),(-3,w340),(-2,w354),(-29,w366),(-2,w378),(-3,w392),(-1,w400)])]
lemma D361Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [6,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [3,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [3,6,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,6,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D361 : detFuel 7 M [3,6,8,9,10,11,12] 6 = D361v :=
  Eq.trans (layerStep 6 [3,6,8,9,10,11,12] 6)
    (Eq.trans (D361Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D60) (addE (negE (mulE (Entry.diag 3) D271)) (addE (negE (mulE (Entry.off w379) D359)) (addE (mulE (Entry.off w366) D360) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D363vu6 : LPoly := [(1,w294),(1,w296),(-3,w310),(10,w315),(-1,w341),(3,w347),(3,w367),(20,w379),(-4,w472),(-4,w479),(-92,w487),(-4,w492),(-4,w500)]
def D363vu7 : LPoly := [(1,w294),(1,w296),(-1,w310),(4,w315),(1,w347),(1,w367),(5,w379),(-1,w468),(-2,w472),(-2,w479),(-22,w487),(-2,w492),(-2,w500),(-1,w505)]
def D363v : UPoly := [(2,[(-1,w487)]),(3,[(1,w379),(-13,w487)]),(4,[(1,w315),(8,w379),(-60,w487)]),(5,[(-1,w310),(6,w315),(1,w347),(1,w367),(21,w379),(-1,w472),(-1,w479),(-118,w487),(-1,w492),(-1,w500)]),(6,D363vu6),(7,D363vu7)]
lemma D363Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [5,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [3,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [3,5,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,5,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D363 : detFuel 7 M [3,5,8,9,10,11,12] 6 = D363v :=
  Eq.trans (layerStep 6 [3,5,8,9,10,11,12] 6)
    (Eq.trans (D363Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D102) (addE (negE (mulE (Entry.off w487) D271)) (addE (negE (mulE (Entry.off w379) D316)) (addE (mulE (Entry.off w366) D362) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D373v : UPoly := [(2,[(1,w339)]),(3,[(11,w339)]),(4,[(1,w292),(41,w339),(1,w364),(1,w467)]),(5,[(5,w292),(1,w331),(62,w339),(1,w346),(6,w364),(6,w467),(-1,w477)]),(6,[(1,w287),(5,w292),(1,w308),(2,w331),(37,w339),(2,w346),(9,w364),(1,w377),(10,w467),(1,w471),(-3,w477),(1,w485)]),(7,[(1,w287),(1,w292),(1,w308),(1,w331),(7,w339),(1,w346),(3,w364),(1,w377),(4,w467),(1,w471),(-1,w477),(1,w485)])]
lemma D373Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,5,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [5,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [3,6,9,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [3,5,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [3,5,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,5,6,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D373 : detFuel 7 M [3,5,6,9,10,11,12] 6 = D373v :=
  Eq.trans (layerStep 6 [3,5,6,9,10,11,12] 6)
    (Eq.trans (D373Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D144) (addE (negE (mulE (Entry.off w487) D367)) (addE (mulE (Entry.diag 3) D303) (addE (negE (mulE (Entry.off w379) D371)) (addE (mulE (Entry.off w366) D372) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D375v : UPoly := [(2,[(-1,w366)]),(3,[(-11,w366),(1,w478)]),(4,[(-1,w309),(-1,w340),(-44,w366),(9,w478)]),(5,[(-6,w309),(-6,w340),(-78,w366),(27,w478),(1,w486)]),(6,[(-1,w293),(-10,w309),(-1,w332),(-9,w340),(-59,w366),(30,w478),(4,w486)]),(7,[(-1,w288),(-1,w293),(-4,w309),(-1,w332),(-3,w340),(-14,w366),(9,w478),(2,w486),(1,w499)])]
lemma D375Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,5,6,8,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [5,6,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [3,6,8,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [3,5,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [3,5,6,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D375 : detFuel 7 M [3,5,6,8,10,11,12] 6 = D375v :=
  Eq.trans (layerStep 6 [3,5,6,8,10,11,12] 6)
    (Eq.trans (D375Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D160) (addE (negE (mulE (Entry.off w487) D359)) (addE (mulE (Entry.diag 3) D316) (addE (mulE (Entry.off w366) D374) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D378v : UPoly := [(4,[(-1,w402)]),(5,[(-1,w328),(1,w380),(-6,w402)]),(6,[(1,w312),(1,w316),(1,w325),(-4,w328),(-1,w369),(3,w380),(-1,w394),(-10,w402)]),(7,[(2,w312),(1,w316),(1,w325),(-3,w328),(-1,w369),(1,w380),(-1,w394),(-4,w402)])]
lemma D378Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [3,4,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,4,8,9,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D378 : detFuel 7 M [3,4,8,9,10,11,12] 6 = D378v :=
  Eq.trans (layerStep 6 [3,4,8,9,10,11,12] 6)
    (Eq.trans (D378Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D179) (addE (negE (mulE (Entry.off w379) D340)) (addE (mulE (Entry.off w366) D377) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D384v : UPoly := [(2,[(1,w366)]),(3,[(12,w366)]),(4,[(1,w309),(50,w366)]),(5,[(6,w309),(1,w354),(89,w366),(1,w378)]),(6,[(1,w301),(9,w309),(2,w354),(68,w366),(2,w378)]),(7,[(1,w301),(4,w309),(1,w354),(18,w366),(1,w378)])]
lemma D384Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,6,9,10,11,12] 7)) (addUP (mulEntry (Entry.diag 3) (D [3,4,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [3,4,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,4,6,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D384 : detFuel 7 M [3,4,6,9,10,11,12] 6 = D384v :=
  Eq.trans (layerStep 6 [3,4,6,9,10,11,12] 6)
    (Eq.trans (D384Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D211) (addE (mulE (Entry.diag 3) D327) (addE (negE (mulE (Entry.off w379) D382)) (addE (mulE (Entry.off w366) D383) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D386v : UPoly := [(3,[(1,w393)]),(4,[(-1,w368),(9,w393)]),(5,[(1,w324),(-6,w368),(27,w393)]),(6,[(-1,w311),(4,w324),(-1,w355),(-9,w368),(31,w393)]),(7,[(-1,w302),(-1,w311),(3,w324),(-1,w355),(-3,w368),(11,w393)])]
lemma D386Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,6,8,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,6,8,10,11,12] 7)) (addUP (mulEntry (Entry.diag 3) (D [3,4,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [3,4,6,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D386 : detFuel 7 M [3,4,6,8,10,11,12] 6 = D386v :=
  Eq.trans (layerStep 6 [3,4,6,8,10,11,12] 6)
    (Eq.trans (D386Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D227) (addE (mulE (Entry.diag 3) D340) (addE (mulE (Entry.off w366) D385) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D389v : UPoly := [(3,[(1,w487)]),(4,[(-1,w379),(10,w487)]),(5,[(-1,w315),(-6,w379),(32,w487)]),(6,[(1,w310),(-4,w315),(-1,w367),(-10,w379),(1,w479),(37,w487),(1,w492)]),(7,[(1,w310),(-3,w315),(-1,w367),(-4,w379),(1,w479),(13,w487),(1,w492)])]
lemma D389Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,5,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,5,9,10,11,12] 7)) (addUP (mulEntry (Entry.off w487) (D [3,4,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [3,4,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,4,5,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D389 : detFuel 7 M [3,4,5,9,10,11,12] 6 = D389v :=
  Eq.trans (layerStep 6 [3,4,5,9,10,11,12] 6)
    (Eq.trans (D389Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D238) (addE (mulE (Entry.off w487) D327) (addE (negE (mulE (Entry.off w379) D347)) (addE (mulE (Entry.off w366) D388) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D391v : UPoly := [(3,[(-1,w366)]),(4,[(-9,w366),(1,w478)]),(5,[(-1,w309),(-27,w366),(6,w478)]),(6,[(-4,w309),(-31,w366),(10,w478),(1,w486)]),(7,[(-3,w309),(-11,w366),(4,w478),(1,w486)])]
lemma D391Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,5,6,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,5,6,10,11,12] 7)) (addUP (mulEntry (Entry.off w487) (D [3,4,6,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [3,4,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,4,5,6,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D391 : detFuel 7 M [3,4,5,6,10,11,12] 6 = D391v :=
  Eq.trans (layerStep 6 [3,4,5,6,10,11,12] 6)
    (Eq.trans (D391Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D251) (addE (mulE (Entry.off w487) D382) (addE (negE (mulE (Entry.diag 3) D347)) (addE (mulE (Entry.off w366) D390) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D427v : UPoly := [(1,[(1,w366)]),(2,[(15,w366)]),(3,[(85,w366)]),(4,[(1,w340),(1,w354),(228,w366),(1,w378),(1,w392)]),(5,[(6,w340),(6,w354),(296,w366),(6,w378),(6,w392)]),(6,[(1,w332),(9,w340),(10,w354),(169,w366),(10,w378),(9,w392),(1,w400)]),(7,[(2,w332),(3,w340),(4,w354),(31,w366),(4,w378),(3,w392),(2,w400)])]
lemma D427Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [7,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [2,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,7,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D427 : detFuel 7 M [2,7,8,9,10,11,12] 6 = D427v :=
  Eq.trans (layerStep 6 [2,7,8,9,10,11,12] 6)
    (Eq.trans (D427Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D44) (addE (negE (mulE (Entry.off w306) D410)) (addE (negE (mulE (Entry.off w379) D425)) (addE (mulE (Entry.off w366) D426) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D451v : UPoly := [(2,[(-1,w339)]),(3,[(-11,w339)]),(4,[(-42,w339),(-1,w364)]),(5,[(-1,w331),(-67,w339),(-1,w346),(-6,w364)]),(6,[(-3,w331),(-43,w339),(-3,w346),(-9,w364),(-1,w377)]),(7,[(-2,w331),(-8,w339),(-2,w346),(-3,w364),(-2,w377)])]
lemma D451Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,5,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,7,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [2,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [2,5,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,5,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,5,7,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D451 : detFuel 7 M [2,5,7,9,10,11,12] 6 = D451v :=
  Eq.trans (layerStep 6 [2,5,7,9,10,11,12] 6)
    (Eq.trans (D451Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D136) (addE (negE (mulE (Entry.off w487) D434)) (addE (mulE (Entry.off w306) D442) (addE (negE (mulE (Entry.off w379) D449)) (addE (mulE (Entry.off w366) D450) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D457v : UPoly := [(2,[(1,w366)]),(3,[(11,w366)]),(4,[(1,w340),(44,w366)]),(5,[(6,w340),(78,w366)]),(6,[(1,w332),(9,w340),(59,w366)]),(7,[(2,w332),(3,w340),(14,w366)])]
lemma D457Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,5,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,7,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [2,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [2,5,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [2,5,7,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D457 : detFuel 7 M [2,5,7,8,10,11,12] 6 = D457v :=
  Eq.trans (layerStep 6 [2,5,7,8,10,11,12] 6)
    (Eq.trans (D457Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D117) (addE (negE (mulE (Entry.off w487) D425)) (addE (mulE (Entry.off w306) D455) (addE (mulE (Entry.off w366) D456) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D475v : UPoly := [(2,[(-1,w366)]),(3,[(-12,w366)]),(4,[(-51,w366)]),(5,[(-1,w354),(-94,w366),(-1,w378)]),(6,[(-3,w354),(-74,w366),(-3,w378)]),(7,[(-2,w354),(-19,w366),(-2,w378)])]
lemma D475Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,7,9,10,11,12] 7)) (addUP (mulEntry (Entry.off w306) (D [2,4,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,4,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,4,7,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D475 : detFuel 7 M [2,4,7,9,10,11,12] 6 = D475v :=
  Eq.trans (layerStep 6 [2,4,7,9,10,11,12] 6)
    (Eq.trans (D475Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D203) (addE (mulE (Entry.off w306) D466) (addE (negE (mulE (Entry.off w379) D473)) (addE (mulE (Entry.off w366) D474) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D481v : UPoly := [(3,[(-1,w393)]),(4,[(1,w368),(-9,w393)]),(5,[(6,w368),(-27,w393)]),(6,[(1,w355),(9,w368),(-31,w393)]),(7,[(2,w355),(3,w368),(-11,w393)])]
lemma D481Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,7,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w306) (D [2,4,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [2,4,7,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D481 : detFuel 7 M [2,4,7,8,10,11,12] 6 = D481v :=
  Eq.trans (layerStep 6 [2,4,7,8,10,11,12] 6)
    (Eq.trans (D481Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D194) (addE (mulE (Entry.off w306) D479) (addE (mulE (Entry.off w366) D480) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D488v : UPoly := [(3,[(1,w366)]),(4,[(9,w366)]),(5,[(27,w366)]),(6,[(31,w366)]),(7,[(11,w366)])]
lemma D488Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,5,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,7,10,11,12] 7)) (addUP (mulEntry (Entry.off w487) (D [2,4,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,4,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,4,5,7,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D488 : detFuel 7 M [2,4,5,7,10,11,12] 6 = D488v :=
  Eq.trans (layerStep 6 [2,4,5,7,10,11,12] 6)
    (Eq.trans (D488Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D245) (addE (mulE (Entry.off w487) D473) (addE (negE (mulE (Entry.off w306) D486)) (addE (mulE (Entry.off w366) D487) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D492vu5 : LPoly := [(-1,w344),(-1,w348),(6,w372),(-22,w381),(-1,w415),(-1,w427),(-21,w434),(-1,w481),(-25,w489),(1,w512),(1,w515),(118,w521),(1,w524),(1,w530)]
def D492vu6 : LPoly := [(-4,w344),(-3,w348),(10,w372),(-24,w381),(1,w412),(-3,w415),(-3,w427),(-20,w434),(-1,w473),(-4,w481),(-23,w489),(-1,w502),(4,w512),(4,w515),(92,w521),(4,w524),(4,w530)]
def D492vu7 : LPoly := [(-2,w344),(-2,w348),(3,w372),(-8,w381),(-1,w415),(-1,w427),(-5,w434),(-1,w469),(-1,w473),(-2,w481),(-6,w489),(-1,w502),(1,w509),(2,w512),(2,w515),(22,w521),(2,w524),(2,w530),(1,w534)]
def D492v : UPoly := [(2,[(1,w521)]),(3,[(-1,w381),(-1,w434),(-1,w489),(13,w521)]),(4,[(1,w372),(-8,w381),(-8,w434),(-9,w489),(60,w521)]),(5,D492vu5),(6,D492vu6),(7,D492vu7)]
lemma D492Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w487) (D [6,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [5,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [5,6,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [5,6,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D492 : detFuel 7 M [5,6,8,9,10,11,12] 6 = D492v :=
  Eq.trans (layerStep 6 [5,6,8,9,10,11,12] 6)
    (Eq.trans (D492Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w487) D60) (addE (negE (mulE (Entry.diag 3) D102)) (addE (negE (mulE (Entry.off w379) D160)) (addE (mulE (Entry.off w366) D491) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D502v : UPoly := [(2,[(1,w426)]),(3,[(-1,w371),(13,w426)]),(4,[(-9,w371),(60,w426)]),(5,[(-1,w356),(-25,w371),(1,w411),(1,w418),(118,w426),(1,w433),(1,w441)]),(6,[(-1,w343),(-4,w356),(-23,w371),(-1,w395),(4,w411),(4,w418),(92,w426),(4,w433),(4,w441)]),(7,[(-1,w334),(-1,w343),(-2,w356),(-6,w371),(-1,w395),(1,w406),(2,w411),(2,w418),(22,w426),(2,w433),(2,w441),(1,w446)])]
lemma D502Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [2,6,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,6,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D502 : detFuel 7 M [2,6,8,9,10,11,12] 6 = D502v :=
  Eq.trans (layerStep 6 [2,6,8,9,10,11,12] 6)
    (Eq.trans (D502Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D60) (addE (negE (mulE (Entry.diag 3) D410)) (addE (negE (mulE (Entry.off w379) D500)) (addE (mulE (Entry.off w366) D501) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D504v : UPoly := [(4,[(1,w381)]),(5,[(-1,w372),(6,w381)]),(6,[(1,w344),(1,w348),(-3,w372),(10,w381)]),(7,[(1,w344),(1,w348),(-1,w372),(4,w381)])]
lemma D504Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [2,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [2,5,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,5,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D504 : detFuel 7 M [2,5,8,9,10,11,12] 6 = D504v :=
  Eq.trans (layerStep 6 [2,5,8,9,10,11,12] 6)
    (Eq.trans (D504Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D102) (addE (negE (mulE (Entry.off w487) D410)) (addE (negE (mulE (Entry.off w379) D455)) (addE (mulE (Entry.off w366) D503) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D514v : UPoly := [(3,[(-1,w410)]),(4,[(1,w342),(-9,w410)]),(5,[(5,w342),(-25,w410),(-1,w425)]),(6,[(1,w333),(5,w342),(1,w370),(-1,w405),(-23,w410),(-1,w414),(-4,w425)]),(7,[(1,w333),(1,w342),(1,w370),(-1,w405),(-6,w410),(-1,w414),(-2,w425),(-1,w432)])]
lemma D514Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,5,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [2,6,9,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [2,5,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,5,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,5,6,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D514 : detFuel 7 M [2,5,6,9,10,11,12] 6 = D514v :=
  Eq.trans (layerStep 6 [2,5,6,9,10,11,12] 6)
    (Eq.trans (D514Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D144) (addE (negE (mulE (Entry.off w487) D508)) (addE (mulE (Entry.diag 3) D442) (addE (negE (mulE (Entry.off w379) D512)) (addE (mulE (Entry.off w366) D513) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D516v : UPoly := [(3,[(1,w426)]),(4,[(-1,w371),(9,w426)]),(5,[(-6,w371),(1,w411),(27,w426)]),(6,[(-1,w343),(-10,w371),(4,w411),(30,w426)]),(7,[(-1,w334),(-1,w343),(-4,w371),(1,w406),(2,w411),(9,w426)])]
lemma D516Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,5,6,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [2,6,8,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [2,5,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [2,5,6,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D516 : detFuel 7 M [2,5,6,8,10,11,12] 6 = D516v :=
  Eq.trans (layerStep 6 [2,5,6,8,10,11,12] 6)
    (Eq.trans (D516Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D160) (addE (negE (mulE (Entry.off w487) D500)) (addE (mulE (Entry.diag 3) D455) (addE (mulE (Entry.off w366) D515) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D519v : UPoly := [(4,[(1,w403),(1,w448)]),(5,[(-1,w374),(-1,w382),(-1,w397),(6,w403),(-1,w435),(6,w448)]),(6,[(-5,w374),(-3,w382),(-4,w397),(11,w403),(1,w429),(-3,w435),(1,w443),(10,w448)]),(7,[(-5,w374),(-2,w382),(-3,w397),(6,w403),(1,w429),(-1,w435),(1,w443),(4,w448)])]
lemma D519Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [4,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [4,6,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [4,6,8,9,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D519 : detFuel 7 M [4,6,8,9,10,11,12] 6 = D519v :=
  Eq.trans (layerStep 6 [4,6,8,9,10,11,12] 6)
    (Eq.trans (D519Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D179)) (addE (negE (mulE (Entry.off w379) D227)) (addE (mulE (Entry.off w366) D518) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D521v : UPoly := [(5,[(-1,w403)]),(6,[(1,w374),(1,w382),(1,w397),(-4,w403)]),(7,[(2,w374),(1,w382),(1,w397),(-3,w403)])]
lemma D521Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,4,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,4,8,9,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D521 : detFuel 7 M [2,4,8,9,10,11,12] 6 = D521v :=
  Eq.trans (layerStep 6 [2,4,8,9,10,11,12] 6)
    (Eq.trans (D521Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D179) (addE (negE (mulE (Entry.off w379) D479)) (addE (mulE (Entry.off w366) D520) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D527v : UPoly := [(3,[(-1,w426)]),(4,[(1,w371),(-10,w426)]),(5,[(6,w371),(-32,w426)]),(6,[(1,w356),(9,w371),(-1,w418),(-37,w426),(-1,w433)]),(7,[(1,w356),(4,w371),(-1,w418),(-13,w426),(-1,w433)])]
lemma D527Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,9,10,11,12] 7)) (addUP (mulEntry (Entry.diag 3) (D [2,4,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,4,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,4,6,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D527 : detFuel 7 M [2,4,6,9,10,11,12] 6 = D527v :=
  Eq.trans (layerStep 6 [2,4,6,9,10,11,12] 6)
    (Eq.trans (D527Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D211) (addE (mulE (Entry.diag 3) D466) (addE (negE (mulE (Entry.off w379) D525)) (addE (mulE (Entry.off w366) D526) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D529v : UPoly := [(4,[(-1,w442)]),(5,[(1,w396),(1,w428),(-7,w442)]),(6,[(-1,w373),(4,w396),(4,w428),(-14,w442)]),(7,[(-1,w357),(-1,w373),(3,w396),(1,w419),(2,w428),(-7,w442)])]
lemma D529Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,6,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,8,10,11,12] 7)) (addUP (mulEntry (Entry.diag 3) (D [2,4,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [2,4,6,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D529 : detFuel 7 M [2,4,6,8,10,11,12] 6 = D529v :=
  Eq.trans (layerStep 6 [2,4,6,8,10,11,12] 6)
    (Eq.trans (D529Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D227) (addE (mulE (Entry.diag 3) D479) (addE (mulE (Entry.off w366) D528) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D532v : UPoly := [(3,[(1,w521)]),(4,[(-1,w381),(-1,w434),(-1,w489),(10,w521)]),(5,[(1,w372),(-6,w381),(-6,w434),(-6,w489),(32,w521)]),(6,[(4,w372),(-11,w381),(-1,w427),(-10,w434),(-1,w481),(-9,w489),(1,w515),(37,w521),(1,w524)]),(7,[(3,w372),(-6,w381),(-1,w427),(-4,w434),(-1,w481),(-4,w489),(1,w515),(13,w521),(1,w524)])]
lemma D532Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,5,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w487) (D [4,6,9,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [4,5,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [4,5,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [4,5,6,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D532 : detFuel 7 M [4,5,6,9,10,11,12] 6 = D532v :=
  Eq.trans (layerStep 6 [4,5,6,9,10,11,12] 6)
    (Eq.trans (D532Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.off w487) D211)) (addE (mulE (Entry.diag 3) D238) (addE (negE (mulE (Entry.off w379) D251)) (addE (mulE (Entry.off w366) D531) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D534v : UPoly := [(5,[(-1,w381)]),(6,[(1,w372),(-4,w381)]),(7,[(1,w372),(-3,w381)])]
lemma D534Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,5,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,9,10,11,12] 7)) (addUP (mulEntry (Entry.off w487) (D [2,4,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,4,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,4,5,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D534 : detFuel 7 M [2,4,5,9,10,11,12] 6 = D534v :=
  Eq.trans (layerStep 6 [2,4,5,9,10,11,12] 6)
    (Eq.trans (D534Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D238) (addE (mulE (Entry.off w487) D466) (addE (negE (mulE (Entry.off w379) D486)) (addE (mulE (Entry.off w366) D533) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D536v : UPoly := [(4,[(1,w426)]),(5,[(-1,w371),(7,w426)]),(6,[(-4,w371),(14,w426)]),(7,[(-3,w371),(7,w426)])]
lemma D536Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,5,6,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,6,10,11,12] 7)) (addUP (mulEntry (Entry.off w487) (D [2,4,6,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,4,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,4,5,6,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D536 : detFuel 7 M [2,4,5,6,10,11,12] 6 = D536v :=
  Eq.trans (layerStep 6 [2,4,5,6,10,11,12] 6)
    (Eq.trans (D536Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D251) (addE (mulE (Entry.off w487) D525) (addE (negE (mulE (Entry.diag 3) D486)) (addE (mulE (Entry.off w366) D535) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D554v : UPoly := [(3,[(1,w284)]),(4,[(7,w284),(-1,w297),(-1,w329)]),(5,[(15,w284),(1,w289),(-4,w297),(1,w303),(-5,w329),(1,w335),(1,w350),(1,w358)]),(6,[(10,w284),(2,w289),(-3,w297),(2,w303),(-7,w329),(3,w335),(2,w350),(4,w358)]),(7,[(1,w284),(1,w289),(1,w303),(-3,w329),(2,w335),(1,w350),(3,w358)])]
lemma D554Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [6,7,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [3,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [3,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [3,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,6,7,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D554 : detFuel 7 M [3,6,7,9,10,11,12] 6 = D554v :=
  Eq.trans (layerStep 6 [3,6,7,9,10,11,12] 6)
    (Eq.trans (D554Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D129) (addE (negE (mulE (Entry.diag 3) D295)) (addE (mulE (Entry.off w306) D367) (addE (negE (mulE (Entry.off w379) D552)) (addE (mulE (Entry.off w366) D553) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D556v : UPoly := [(2,[(1,w298)]),(3,[(10,w298),(-1,w351)]),(4,[(35,w298),(1,w305),(-8,w351),(1,w360)]),(5,[(50,w298),(5,w305),(-21,w351),(6,w360)]),(6,[(25,w298),(6,w305),(1,w320),(-21,w351),(10,w360),(1,w388)]),(7,[(2,w298),(2,w305),(1,w320),(-7,w351),(4,w360),(2,w388)])]
lemma D556Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,6,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [6,7,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [3,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [3,6,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [3,6,7,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D556 : detFuel 7 M [3,6,7,8,10,11,12] 6 = D556v :=
  Eq.trans (layerStep 6 [3,6,7,8,10,11,12] 6)
    (Eq.trans (D556Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D82) (addE (negE (mulE (Entry.diag 3) D286)) (addE (mulE (Entry.off w306) D359) (addE (mulE (Entry.off w366) D555) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D559v : UPoly := [(3,[(1,w298)]),(4,[(7,w298),(-1,w351)]),(5,[(15,w298),(1,w305),(-5,w351),(1,w360)]),(6,[(10,w298),(2,w305),(-7,w351),(3,w360)]),(7,[(1,w298),(1,w305),(-3,w351),(2,w360)])]
lemma D559Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,6,7,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,6,7,10,11,12] 7)) (addUP (mulEntry (Entry.diag 3) (D [3,4,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [3,4,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,4,6,7,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D559 : detFuel 7 M [3,4,6,7,10,11,12] 6 = D559v :=
  Eq.trans (layerStep 6 [3,4,6,7,10,11,12] 6)
    (Eq.trans (D559Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D221) (addE (mulE (Entry.diag 3) D334) (addE (negE (mulE (Entry.off w306) D382)) (addE (mulE (Entry.off w366) D558) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D573v : UPoly := [(3,[(1,w330)]),(4,[(8,w330),(-1,w352)]),(5,[(21,w330),(1,w338),(-5,w352),(1,w363),(1,w404)]),(6,[(20,w330),(3,w338),(-6,w352),(3,w363),(4,w404),(-1,w407),(-1,w416),(-1,w420)]),(7,[(5,w330),(2,w338),(-1,w352),(2,w363),(3,w404),(-1,w407),(-1,w416),(-2,w420)])]
lemma D573Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,7,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [2,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,6,7,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D573 : detFuel 7 M [2,6,7,9,10,11,12] 6 = D573v :=
  Eq.trans (layerStep 6 [2,6,7,9,10,11,12] 6)
    (Eq.trans (D573Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D129) (addE (negE (mulE (Entry.diag 3) D434)) (addE (mulE (Entry.off w306) D508) (addE (negE (mulE (Entry.off w379) D571)) (addE (mulE (Entry.off w366) D572) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D575v : UPoly := [(2,[(1,w353)]),(3,[(11,w353)]),(4,[(44,w353),(1,w365),(1,w417)]),(5,[(77,w353),(6,w365),(7,w417),(-1,w422)]),(6,[(55,w353),(10,w365),(1,w391),(14,w417),(-4,w422)]),(7,[(11,w353),(4,w365),(2,w391),(7,w417),(-2,w422),(-1,w438)])]
lemma D575Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,6,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,7,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [2,6,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [2,6,7,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D575 : detFuel 7 M [2,6,7,8,10,11,12] 6 = D575v :=
  Eq.trans (layerStep 6 [2,6,7,8,10,11,12] 6)
    (Eq.trans (D575Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D82) (addE (negE (mulE (Entry.diag 3) D425)) (addE (mulE (Entry.off w306) D500) (addE (mulE (Entry.off w366) D574) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D578v : UPoly := [(3,[(1,w353)]),(4,[(8,w353)]),(5,[(21,w353),(1,w365),(1,w417)]),(6,[(20,w353),(3,w365),(4,w417),(-1,w422)]),(7,[(5,w353),(2,w365),(3,w417),(-1,w422)])]
lemma D578Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,4,6,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,7,10,11,12] 7)) (addUP (mulEntry (Entry.diag 3) (D [2,4,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,4,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,4,6,7,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D578 : detFuel 7 M [2,4,6,7,10,11,12] 6 = D578v :=
  Eq.trans (layerStep 6 [2,4,6,7,10,11,12] 6)
    (Eq.trans (D578Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D221) (addE (mulE (Entry.diag 3) D473) (addE (negE (mulE (Entry.off w306) D525)) (addE (mulE (Entry.off w366) D577) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D597v : UPoly := [(5,[(1,w329)]),(6,[(4,w329),(-1,w335),(-1,w350),(-1,w358)]),(7,[(3,w329),(-1,w335),(-1,w350),(-2,w358)])]
lemma D597Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,7,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [2,3,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,3,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,7,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D597 : detFuel 7 M [2,3,7,9,10,11,12] 6 = D597v :=
  Eq.trans (layerStep 6 [2,3,7,9,10,11,12] 6)
    (Eq.trans (D597Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D295) (addE (negE (mulE (Entry.off w306) D434)) (addE (mulE (Entry.off w306) D588) (addE (negE (mulE (Entry.off w379) D595)) (addE (mulE (Entry.off w366) D596) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D603v : UPoly := [(4,[(1,w351)]),(5,[(7,w351),(-1,w360)]),(6,[(14,w351),(-4,w360)]),(7,[(7,w351),(-2,w360),(-1,w388)])]
lemma D603Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,7,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,7,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [2,3,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [2,3,7,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D603 : detFuel 7 M [2,3,7,8,10,11,12] 6 = D603v :=
  Eq.trans (layerStep 6 [2,3,7,8,10,11,12] 6)
    (Eq.trans (D603Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D286) (addE (negE (mulE (Entry.off w306) D425)) (addE (mulE (Entry.off w306) D601) (addE (mulE (Entry.off w366) D602) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D610v : UPoly := [(5,[(-1,w351)]),(6,[(-4,w351),(1,w360)]),(7,[(-3,w351),(1,w360)])]
lemma D610Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,4,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,4,7,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w306) (D [2,3,4,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,7,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D610 : detFuel 7 M [2,3,4,7,10,11,12] 6 = D610v :=
  Eq.trans (layerStep 6 [2,3,4,7,10,11,12] 6)
    (Eq.trans (D610Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D334) (addE (negE (mulE (Entry.off w306) D473)) (addE (negE (mulE (Entry.off w306) D608)) (addE (mulE (Entry.off w366) D609) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D614v : UPoly := [(2,[(1,w366)]),(3,[(13,w366)]),(4,[(60,w366)]),(5,[(1,w340),(1,w354),(118,w366),(1,w378),(1,w392)]),(6,[(4,w340),(4,w354),(92,w366),(4,w378),(4,w392)]),(7,[(1,w332),(2,w340),(2,w354),(22,w366),(2,w378),(2,w392),(1,w400)])]
lemma D614Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,8,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [2,3,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,8,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D614 : detFuel 7 M [2,3,8,9,10,11,12] 6 = D614v :=
  Eq.trans (layerStep 6 [2,3,8,9,10,11,12] 6)
    (Eq.trans (D614Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D271) (addE (negE (mulE (Entry.off w306) D410)) (addE (negE (mulE (Entry.off w379) D601)) (addE (mulE (Entry.off w366) D613) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D620v : UPoly := [(4,[(-1,w330)]),(5,[(-6,w330),(1,w352)]),(6,[(-10,w330),(-1,w338),(3,w352),(-1,w363)]),(7,[(-4,w330),(-1,w338),(1,w352),(-1,w363)])]
lemma D620Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,6,9,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [2,3,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,3,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,6,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D620 : detFuel 7 M [2,3,6,9,10,11,12] 6 = D620v :=
  Eq.trans (layerStep 6 [2,3,6,9,10,11,12] 6)
    (Eq.trans (D620Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D367) (addE (negE (mulE (Entry.off w306) D508)) (addE (mulE (Entry.diag 3) D588) (addE (negE (mulE (Entry.off w379) D618)) (addE (mulE (Entry.off w366) D619) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D622v : UPoly := [(3,[(-1,w353)]),(4,[(-9,w353)]),(5,[(-27,w353),(-1,w365)]),(6,[(-30,w353),(-4,w365)]),(7,[(-9,w353),(-2,w365),(-1,w391)])]
lemma D622Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,6,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,6,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,6,8,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [2,3,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [2,3,6,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D622 : detFuel 7 M [2,3,6,8,10,11,12] 6 = D622v :=
  Eq.trans (layerStep 6 [2,3,6,8,10,11,12] 6)
    (Eq.trans (D622Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D359) (addE (negE (mulE (Entry.off w306) D500)) (addE (mulE (Entry.diag 3) D601) (addE (mulE (Entry.off w366) D621) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D625v : UPoly := [(3,[(1,w366)]),(4,[(10,w366)]),(5,[(32,w366)]),(6,[(1,w354),(37,w366),(1,w378)]),(7,[(1,w354),(13,w366),(1,w378)])]
lemma D625Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,4,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,4,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [2,3,4,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D625 : detFuel 7 M [2,3,4,9,10,11,12] 6 = D625v :=
  Eq.trans (layerStep 6 [2,3,4,9,10,11,12] 6)
    (Eq.trans (D625Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D327) (addE (negE (mulE (Entry.off w306) D466)) (addE (negE (mulE (Entry.off w379) D608)) (addE (mulE (Entry.off w366) D624) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D627v : UPoly := [(4,[(1,w353)]),(5,[(6,w353)]),(6,[(10,w353),(1,w365)]),(7,[(4,w353),(1,w365)])]
lemma D627Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,4,6,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,6,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,4,6,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,3,4,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,6,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D627 : detFuel 7 M [2,3,4,6,10,11,12] 6 = D627v :=
  Eq.trans (layerStep 6 [2,3,4,6,10,11,12] 6)
    (Eq.trans (D627Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D382) (addE (negE (mulE (Entry.off w306) D525)) (addE (negE (mulE (Entry.diag 3) D608)) (addE (mulE (Entry.off w366) D626) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D636v : UPoly := [(3,[(1,w339)]),(4,[(9,w339)]),(5,[(25,w339),(1,w364)]),(6,[(1,w331),(23,w339),(1,w346),(4,w364)]),(7,[(1,w331),(6,w339),(1,w346),(2,w364),(1,w377)])]
lemma D636Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,5,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,5,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w487) (D [2,3,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [2,3,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,5,9,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D636 : detFuel 7 M [2,3,5,9,10,11,12] 6 = D636v :=
  Eq.trans (layerStep 6 [2,3,5,9,10,11,12] 6)
    (Eq.trans (D636Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D303) (addE (negE (mulE (Entry.off w306) D442)) (addE (mulE (Entry.off w487) D588) (addE (negE (mulE (Entry.off w379) D634)) (addE (mulE (Entry.off w366) D635) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D638v : UPoly := [(3,[(-1,w366)]),(4,[(-9,w366)]),(5,[(-1,w340),(-27,w366)]),(6,[(-4,w340),(-30,w366)]),(7,[(-1,w332),(-2,w340),(-9,w366)])]
lemma D638Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,5,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,5,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w487) (D [2,3,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [2,3,5,8,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D638 : detFuel 7 M [2,3,5,8,10,11,12] 6 = D638v :=
  Eq.trans (layerStep 6 [2,3,5,8,10,11,12] 6)
    (Eq.trans (D638Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D316) (addE (negE (mulE (Entry.off w306) D455)) (addE (mulE (Entry.off w487) D601) (addE (mulE (Entry.off w366) D637) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D641v : UPoly := [(4,[(1,w393)]),(5,[(-1,w368),(7,w393)]),(6,[(-4,w368),(14,w393)]),(7,[(-1,w355),(-2,w368),(7,w393)])]
lemma D641Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,4,8,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,8,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,4,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D641 : detFuel 7 M [2,3,4,8,10,11,12] 6 = D641v :=
  Eq.trans (layerStep 6 [2,3,4,8,10,11,12] 6)
    (Eq.trans (D641Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D340) (addE (negE (mulE (Entry.off w306) D479)) (addE (mulE (Entry.off w366) D640) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D644v : UPoly := [(4,[(1,w366)]),(5,[(7,w366)]),(6,[(14,w366)]),(7,[(7,w366)])]
lemma D644Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,4,5,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,5,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,4,5,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w487) (D [2,3,4,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,5,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D644 : detFuel 7 M [2,3,4,5,10,11,12] 6 = D644v :=
  Eq.trans (layerStep 6 [2,3,4,5,10,11,12] 6)
    (Eq.trans (D644Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D347) (addE (negE (mulE (Entry.off w306) D486)) (addE (negE (mulE (Entry.off w487) D608)) (addE (mulE (Entry.off w366) D643) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D654v : UPoly := [(3,[(1,w501)]),(4,[(-1,w488),(9,w501)]),(5,[(-6,w488),(27,w501)]),(6,[(1,w369),(-1,w480),(-9,w488),(31,w501)]),(7,[(-1,w312),(2,w369),(-2,w480),(-3,w488),(11,w501)])]
lemma D654Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,5,7,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w487) (D [4,7,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [4,5,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [4,5,7,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D654 : detFuel 7 M [4,5,7,8,10,11,12] 6 = D654v :=
  Eq.trans (layerStep 6 [4,5,7,8,10,11,12] 6)
    (Eq.trans (D654Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.off w487) D194)) (addE (mulE (Entry.off w306) D652) (addE (mulE (Entry.off w366) D653) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D688 : detFuel 7 M [1,7,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D712 : detFuel 7 M [1,5,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D718 : detFuel 7 M [1,5,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D736 : detFuel 7 M [1,4,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D742 : detFuel 7 M [1,4,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D749 : detFuel 7 M [1,4,5,7,10,11,12] 6 = [] := by decide +kernel
def D753v : UPoly := [(5,[(1,w507)]),(6,[(-1,w491),(-1,w493),(-1,w504),(4,w507)]),(7,[(1,w383),(-2,w491),(-1,w493),(-1,w504),(3,w507)])]
lemma D753Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,5,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w487) (D [4,8,9,10,11,12] 7))) (addUP (negUP (mulEntry (Entry.off w379) (D [4,5,8,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [4,5,8,9,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D753 : detFuel 7 M [4,5,8,9,10,11,12] 6 = D753v :=
  Eq.trans (layerStep 6 [4,5,8,9,10,11,12] 6)
    (Eq.trans (D753Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.off w487) D179)) (addE (negE (mulE (Entry.off w379) D652)) (addE (mulE (Entry.off w366) D752) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D755v : UPoly := [(4,[(1,w531)]),(5,[(-1,w503),(-1,w522),(7,w531)]),(6,[(-1,w374),(1,w490),(-4,w503),(-4,w522),(14,w531)]),(7,[(-3,w374),(1,w429),(1,w482),(1,w490),(-3,w503),(-1,w516),(-2,w522),(7,w531)])]
lemma D755Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [4,5,6,8,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w487) (D [4,6,8,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [4,5,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [4,5,6,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D755 : detFuel 7 M [4,5,6,8,10,11,12] 6 = D755v :=
  Eq.trans (layerStep 6 [4,5,6,8,10,11,12] 6)
    (Eq.trans (D755Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.off w487) D227)) (addE (mulE (Entry.diag 3) D652) (addE (mulE (Entry.off w366) D754) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D766 : detFuel 7 M [1,6,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D768 : detFuel 7 M [1,5,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D778 : detFuel 7 M [1,5,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D780 : detFuel 7 M [1,5,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D783 : detFuel 7 M [1,4,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D789 : detFuel 7 M [1,4,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D791 : detFuel 7 M [1,4,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D794 : detFuel 7 M [1,4,5,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D796 : detFuel 7 M [1,4,5,6,10,11,12] 6 = [] := by decide +kernel
lemma D811Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [1,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [1,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [1,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [1,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [1,6,7,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D811 : detFuel 7 M [1,6,7,9,10,11,12] 6 = [] :=
  Eq.trans (layerStep 6 [1,6,7,9,10,11,12] 6)
    (Eq.trans (D811Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D695)) (addE (mulE (Entry.off w306) D772) (addE (negE (mulE (Entry.off w379) D809)) (addE (mulE (Entry.off w366) D810) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D813 : detFuel 7 M [1,6,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D816 : detFuel 7 M [1,4,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D835 : detFuel 7 M [1,3,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D841 : detFuel 7 M [1,3,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D848 : detFuel 7 M [1,3,4,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D852 : detFuel 7 M [1,3,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D858 : detFuel 7 M [1,3,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D860 : detFuel 7 M [1,3,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D863 : detFuel 7 M [1,3,4,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D865 : detFuel 7 M [1,3,4,6,10,11,12] 6 = [] := by decide +kernel
def D870v : UPoly := [(4,[(1,w501)]),(5,[(-1,w488),(7,w501)]),(6,[(-4,w488),(14,w501)]),(7,[(-1,w312),(1,w369),(-1,w480),(-2,w488),(7,w501)])]
lemma D870Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,4,5,8,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [4,5,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w487) (D [3,4,8,10,11,12] 7)) (addUP (mulEntry (Entry.off w366) (D [3,4,5,8,11,12] 7)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D870 : detFuel 7 M [3,4,5,8,10,11,12] 6 = D870v :=
  Eq.trans (layerStep 6 [3,4,5,8,10,11,12] 6)
    (Eq.trans (D870Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D652) (addE (mulE (Entry.off w487) D340) (addE (mulE (Entry.off w366) D869) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D877 : detFuel 7 M [1,3,5,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D879 : detFuel 7 M [1,3,5,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D882 : detFuel 7 M [1,3,4,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D885 : detFuel 7 M [1,3,4,5,10,11,12] 6 = [] := by decide +kernel
def D891v : UPoly := [(3,[(1,w284)]),(4,[(7,w284),(-1,w329)]),(5,[(15,w284),(1,w289),(-5,w329),(1,w335)]),(6,[(10,w284),(2,w289),(1,w303),(-7,w329),(3,w335),(1,w358)]),(7,[(1,w284),(1,w289),(1,w303),(-3,w329),(2,w335),(2,w358),(-1,w474)])]
lemma D891Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [3,5,6,7,10,11,12] =
      addUP (mulEntry (Entry.off w306) (D [5,6,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [3,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [3,5,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [3,5,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [3,5,6,7,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D891 : detFuel 7 M [3,5,6,7,10,11,12] 6 = D891v :=
  Eq.trans (layerStep 6 [3,5,6,7,10,11,12] 6)
    (Eq.trans (D891Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w306) D154) (addE (negE (mulE (Entry.off w487) D552)) (addE (mulE (Entry.diag 3) D310) (addE (negE (mulE (Entry.off w306) D371)) (addE (mulE (Entry.off w366) D890) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D895v : UPoly := [(3,[(1,w330)]),(4,[(8,w330)]),(5,[(21,w330),(1,w338),(1,w404)]),(6,[(20,w330),(3,w338),(1,w363),(4,w404),(-1,w407)]),(7,[(5,w330),(2,w338),(2,w363),(3,w404),(-1,w407),(-1,w420)])]
lemma D895Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,5,6,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w487) (D [2,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.diag 3) (D [2,5,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,5,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,5,6,7,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D895 : detFuel 7 M [2,5,6,7,10,11,12] 6 = D895v :=
  Eq.trans (layerStep 6 [2,5,6,7,10,11,12] 6)
    (Eq.trans (D895Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D154) (addE (negE (mulE (Entry.off w487) D571)) (addE (mulE (Entry.diag 3) D449) (addE (negE (mulE (Entry.off w306) D512)) (addE (mulE (Entry.off w366) D894) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D899v : UPoly := [(5,[(-1,w329)]),(6,[(-4,w329),(1,w335)]),(7,[(-3,w329),(1,w335),(1,w358)])]
lemma D899Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,5,7,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,5,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w487) (D [2,3,7,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,3,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,5,7,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D899 : detFuel 7 M [2,3,5,7,10,11,12] 6 = D899v :=
  Eq.trans (layerStep 6 [2,3,5,7,10,11,12] 6)
    (Eq.trans (D899Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D310) (addE (negE (mulE (Entry.off w306) D449)) (addE (mulE (Entry.off w487) D595) (addE (negE (mulE (Entry.off w306) D634)) (addE (mulE (Entry.off w366) D898) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D903v : UPoly := [(4,[(1,w330)]),(5,[(6,w330)]),(6,[(10,w330),(1,w338)]),(7,[(4,w330),(1,w338),(1,w363)])]
lemma D903Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [2,3,5,6,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,6,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w306) (D [2,5,6,10,11,12] 7))) (addUP (mulEntry (Entry.off w487) (D [2,3,6,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,3,5,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [2,3,5,6,11,12] 7)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D903 : detFuel 7 M [2,3,5,6,10,11,12] 6 = D903v :=
  Eq.trans (layerStep 6 [2,3,5,6,10,11,12] 6)
    (Eq.trans (D903Expand (detFuel 6 M))
      (Eq.trans (addE (mulE (Entry.off w366) D371) (addE (negE (mulE (Entry.off w306) D512)) (addE (mulE (Entry.off w487) D618) (addE (negE (mulE (Entry.diag 3) D634)) (addE (mulE (Entry.off w366) D902) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D908 : detFuel 7 M [1,5,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D912 : detFuel 7 M [1,3,5,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D916 : detFuel 7 M [1,3,5,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D936 : detFuel 7 M [1,2,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D942 : detFuel 7 M [1,2,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D949 : detFuel 7 M [1,2,5,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D953 : detFuel 7 M [1,2,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D959 : detFuel 7 M [1,2,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D961 : detFuel 7 M [1,2,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D964 : detFuel 7 M [1,2,5,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D966 : detFuel 7 M [1,2,5,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D971 : detFuel 7 M [1,3,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D975 : detFuel 7 M [1,2,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D983 : detFuel 7 M [1,2,3,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D987 : detFuel 7 M [1,2,3,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D989 : detFuel 7 M [1,2,3,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D994 : detFuel 7 M [1,2,3,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D997 : detFuel 7 M [1,2,3,5,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1007 : detFuel 7 M [1,2,4,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1011 : detFuel 7 M [1,2,4,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1013 : detFuel 7 M [1,2,4,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1018 : detFuel 7 M [1,2,3,4,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1056 : detFuel 7 M [0,7,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1080 : detFuel 7 M [0,5,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1086 : detFuel 7 M [0,5,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1104 : detFuel 7 M [0,4,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1110 : detFuel 7 M [0,4,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1117 : detFuel 7 M [0,4,5,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1129 : detFuel 7 M [0,6,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1131 : detFuel 7 M [0,5,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1141 : detFuel 7 M [0,5,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1143 : detFuel 7 M [0,5,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1146 : detFuel 7 M [0,4,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1152 : detFuel 7 M [0,4,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1154 : detFuel 7 M [0,4,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1157 : detFuel 7 M [0,4,5,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1159 : detFuel 7 M [0,4,5,6,10,11,12] 6 = [] := by decide +kernel
lemma D1174Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 6 [] [0,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [0,7,9,10,11,12] 7))) (addUP (mulEntry (Entry.off w306) (D [0,6,9,10,11,12] 7)) (addUP (negUP (mulEntry (Entry.off w379) (D [0,6,7,10,11,12] 7))) (addUP (mulEntry (Entry.off w366) (D [0,6,7,9,11,12] 7)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1174 : detFuel 7 M [0,6,7,9,10,11,12] 6 = [] :=
  Eq.trans (layerStep 6 [0,6,7,9,10,11,12] 6)
    (Eq.trans (D1174Expand (detFuel 6 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D1063)) (addE (mulE (Entry.off w306) D1135) (addE (negE (mulE (Entry.off w379) D1172)) (addE (mulE (Entry.off w366) D1173) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1176 : detFuel 7 M [0,6,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1179 : detFuel 7 M [0,4,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1198 : detFuel 7 M [0,3,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1204 : detFuel 7 M [0,3,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1211 : detFuel 7 M [0,3,4,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1215 : detFuel 7 M [0,3,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1221 : detFuel 7 M [0,3,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1223 : detFuel 7 M [0,3,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1226 : detFuel 7 M [0,3,4,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1228 : detFuel 7 M [0,3,4,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1237 : detFuel 7 M [0,3,5,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1239 : detFuel 7 M [0,3,5,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1242 : detFuel 7 M [0,3,4,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1245 : detFuel 7 M [0,3,4,5,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1251 : detFuel 7 M [0,5,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1255 : detFuel 7 M [0,3,5,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1259 : detFuel 7 M [0,3,5,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1279 : detFuel 7 M [0,2,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1285 : detFuel 7 M [0,2,7,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1292 : detFuel 7 M [0,2,5,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1296 : detFuel 7 M [0,2,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1302 : detFuel 7 M [0,2,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1304 : detFuel 7 M [0,2,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1307 : detFuel 7 M [0,2,5,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1309 : detFuel 7 M [0,2,5,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1314 : detFuel 7 M [0,3,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1318 : detFuel 7 M [0,2,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1326 : detFuel 7 M [0,2,3,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1330 : detFuel 7 M [0,2,3,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1332 : detFuel 7 M [0,2,3,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1337 : detFuel 7 M [0,2,3,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1340 : detFuel 7 M [0,2,3,5,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1350 : detFuel 7 M [0,2,4,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1354 : detFuel 7 M [0,2,4,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1356 : detFuel 7 M [0,2,4,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1361 : detFuel 7 M [0,2,3,4,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1383 : detFuel 7 M [0,1,7,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1396 : detFuel 7 M [0,1,5,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1400 : detFuel 7 M [0,1,8,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1406 : detFuel 7 M [0,1,6,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1408 : detFuel 7 M [0,1,6,8,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1411 : detFuel 7 M [0,1,5,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1413 : detFuel 7 M [0,1,5,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1418 : detFuel 7 M [0,1,6,7,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1430 : detFuel 7 M [0,1,3,9,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1432 : detFuel 7 M [0,1,3,6,10,11,12] 6 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1440 : detFuel 7 M [0,1,3,5,10,11,12] 6 = [] := by decide +kernel
def D163vu5 : LPoly := [(1,w222),(1,w239),(1,w246),(36,w254),(1,w301),(50,w309),(1,w332),(42,w340),(43,w354),(2698,w366),(43,w378),(42,w392),(1,w400),(50,w423),(1,w431),(36,w478),(1,w486),(1,w495),(1,w514)]
def D163vu6 : LPoly := [(-1,w218),(6,w222),(-1,w235),(5,w239),(5,w246),(56,w254),(1,w293),(7,w301),(87,w309),(1,w323),(6,w332),(67,w340),(72,w354),(1983,w366),(72,w378),(67,w392),(6,w400),(1,w409),(87,w423),(7,w431),(1,w439),(56,w478),(5,w486),(5,w495),(-1,w499),(6,w514),(-1,w518)]
def D163vu7 : LPoly := [(1,w209),(1,w211),(-3,w218),(10,w222),(-2,w235),(6,w239),(7,w246),(35,w254),(1,w288),(3,w293),(13,w301),(60,w309),(3,w323),(10,w332),(42,w340),(49,w354),(676,w366),(49,w378),(42,w392),(10,w400),(3,w409),(60,w423),(13,w431),(3,w439),(1,w444),(35,w478),(7,w486),(6,w495),(-2,w499),(10,w514),(-3,w518),(1,w525),(1,w527)]
def D163vu8 : LPoly := [(1,w209),(1,w211),(-1,w218),(4,w222),(1,w239),(2,w246),(6,w254),(2,w288),(2,w293),(5,w301),(13,w309),(2,w323),(4,w332),(7,w340),(11,w354),(77,w366),(11,w378),(7,w392),(4,w400),(2,w409),(13,w423),(5,w431),(2,w439),(2,w444),(6,w478),(2,w486),(1,w495),(4,w514),(-1,w518),(1,w525),(1,w527)]
def D163v : UPoly := [(0,[(1,w366)]),(1,[(21,w366)]),(2,[(178,w366)]),(3,[(1,w254),(1,w309),(1,w340),(1,w354),(786,w366),(1,w378),(1,w392),(1,w423),(1,w478)]),(4,[(10,w254),(12,w309),(11,w340),(11,w354),(1945,w366),(11,w378),(11,w392),(12,w423),(10,w478)]),(5,D163vu5),(6,D163vu6),(7,D163vu7),(8,D163vu8)]
lemma D163Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [6,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [5,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [5,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [5,6,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D163 : detFuel 8 M [5,6,7,8,9,10,11,12] 5 = D163v :=
  Eq.trans (layerStep 7 [5,6,7,8,9,10,11,12] 5)
    (Eq.trans (D163Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D84) (addE (negE (mulE (Entry.off w245) D119)) (addE (negE (mulE (Entry.off w393) D156)) (addE (mulE (Entry.off w366) D162) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D230vu5 : LPoly := [(1,w255),(-8,w265),(-1,w324),(-9,w368),(-1,w386),(-169,w393),(-1,w401),(-1,w440),(9,w593),(9,w612),(8,w623),(833,w630),(8,w638),(9,w642),(9,w662)]
def D230vu6 : LPoly := [(-1,w228),(-1,w247),(5,w255),(-1,w261),(-21,w265),(-5,w324),(-1,w355),(-25,w368),(-5,w386),(-183,w393),(-5,w401),(-5,w440),(1,w588),(25,w593),(1,w604),(25,w612),(21,w623),(789,w630),(21,w638),(25,w642),(1,w645),(25,w662),(1,w667)]
def D230vu7 : LPoly := [(1,w219),(1,w223),(1,w226),(-4,w228),(-3,w247),(6,w255),(-3,w261),(-20,w265),(-1,w311),(-1,w319),(-5,w324),(-4,w355),(-23,w368),(-7,w386),(-83,w393),(-7,w401),(-1,w424),(-5,w440),(-1,w445),(1,w582),(4,w588),(23,w593),(1,w599),(4,w604),(23,w612),(20,w623),(339,w630),(20,w638),(23,w642),(4,w645),(1,w651),(23,w662),(4,w667),(1,w671)]
def D230vu8 : LPoly := [(2,w219),(1,w223),(1,w226),(-3,w228),(-2,w247),(1,w255),(-2,w261),(-5,w265),(-1,w302),(-1,w311),(-1,w319),(-1,w324),(-3,w355),(-5,w368),(-3,w386),(-11,w393),(-3,w401),(-1,w424),(-1,w440),(-1,w445),(1,w577),(1,w582),(2,w588),(6,w593),(1,w599),(3,w604),(5,w612),(6,w623),(48,w630),(6,w638),(5,w642),(3,w645),(1,w651),(6,w662),(2,w667),(1,w671),(1,w673)]
def D230v : UPoly := [(1,[(1,w630)]),(2,[(-1,w393),(18,w630)]),(3,[(-14,w393),(127,w630)]),(4,[(-1,w265),(-1,w368),(-72,w393),(1,w593),(1,w612),(1,w623),(448,w630),(1,w638),(1,w642),(1,w662)]),(5,D230vu5),(6,D230vu6),(7,D230vu7),(8,D230vu8)]
lemma D230Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [4,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w630) (D [6,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [4,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [4,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [4,6,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D230 : detFuel 8 M [4,6,7,8,9,10,11,12] 5 = D230v :=
  Eq.trans (layerStep 7 [4,6,7,8,9,10,11,12] 5)
    (Eq.trans (D230Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w630) D84) (addE (negE (mulE (Entry.off w245) D196)) (addE (negE (mulE (Entry.off w393) D223)) (addE (mulE (Entry.off w366) D229) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D254vu5 : LPoly := [(-8,w254),(-9,w309),(-8,w354),(-842,w366),(-8,w378),(-9,w423),(-8,w478),(1,w581),(1,w603),(169,w611),(1,w618),(9,w629),(1,w650),(8,w689),(-1,w699)]
def D254vu6 : LPoly := [(-1,w222),(-1,w246),(-21,w254),(-1,w301),(-26,w309),(-21,w354),(-815,w366),(-21,w378),(-26,w423),(-1,w431),(-21,w478),(-1,w486),(-1,w514),(5,w581),(5,w603),(183,w611),(5,w618),(25,w629),(1,w637),(5,w650),(21,w689),(1,w693),(-5,w699),(1,w705),(1,w717)]
def D254vu7 : LPoly := [(1,w218),(-4,w222),(-3,w246),(-20,w254),(-4,w301),(-27,w309),(-21,w354),(-364,w366),(-21,w378),(-27,w423),(-4,w431),(-20,w478),(-3,w486),(-4,w514),(1,w518),(1,w576),(5,w581),(1,w592),(7,w603),(83,w611),(7,w618),(23,w629),(4,w637),(5,w650),(1,w655),(1,w661),(20,w689),(3,w693),(-6,w699),(3,w705),(4,w717),(-1,w719),(-1,w722),(-1,w725)]
def D254vu8 : LPoly := [(1,w218),(-3,w222),(-2,w246),(-5,w254),(-3,w301),(-9,w309),(-7,w354),(-54,w366),(-7,w378),(-9,w423),(-3,w431),(-5,w478),(-2,w486),(-3,w514),(1,w518),(1,w576),(1,w581),(1,w592),(3,w603),(11,w611),(3,w618),(5,w629),(3,w637),(1,w650),(1,w655),(1,w661),(1,w666),(5,w689),(2,w693),(-1,w699),(2,w705),(3,w717),(-1,w719),(-1,w722),(-2,w725)]
def D254v : UPoly := [(1,[(-1,w366)]),(2,[(-18,w366),(1,w611)]),(3,[(-127,w366),(14,w611)]),(4,[(-1,w254),(-1,w309),(-1,w354),(-449,w366),(-1,w378),(-1,w423),(-1,w478),(72,w611),(1,w629),(1,w689)]),(5,D254vu5),(6,D254vu6),(7,D254vu7),(8,D254vu8)]
lemma D254Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [4,5,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w630) (D [5,6,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [4,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [4,5,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [4,5,6,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D254 : detFuel 8 M [4,5,6,7,9,10,11,12] 5 = D254v :=
  Eq.trans (layerStep 7 [4,5,6,7,9,10,11,12] 5)
    (Eq.trans (D254Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w630) D156) (addE (negE (mulE (Entry.diag 3) D223)) (addE (mulE (Entry.off w245) D247) (addE (mulE (Entry.off w366) D253) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D319vu6 : LPoly := [(-1,w286),(-15,w291),(-20,w299),(-518,w306),(-20,w314),(-15,w321),(-1,w326),(-1,w337),(-87,w361),(-7,w376),(-1,w389),(-6,w476),(1,w484)]
def D319vu7 : LPoly := [(-3,w286),(-11,w291),(-18,w299),(-191,w306),(-18,w314),(-11,w321),(-3,w326),(-3,w337),(-60,w361),(-13,w376),(-3,w389),(-1,w398),(-10,w476),(3,w484),(-1,w494),(-1,w498)]
def D319vu8 : LPoly := [(-2,w286),(-2,w291),(-5,w299),(-20,w306),(-5,w314),(-2,w321),(-2,w326),(-2,w337),(-13,w361),(-5,w376),(-2,w389),(-2,w398),(-4,w476),(1,w484),(-1,w494),(-1,w498)]
def D319v : UPoly := [(1,[(-1,w306)]),(2,[(-17,w306)]),(3,[(-112,w306),(-1,w361)]),(4,[(-1,w291),(-1,w299),(-364,w306),(-1,w314),(-1,w321),(-12,w361)]),(5,[(-7,w291),(-8,w299),(-614,w306),(-8,w314),(-7,w321),(-50,w361),(-1,w376),(-1,w476)]),(6,D319vu6),(7,D319vu7),(8,D319vu8)]
lemma D319Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,5,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [3,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [3,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [3,5,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D319 : detFuel 8 M [3,5,7,8,9,10,11,12] 5 = D319v :=
  Eq.trans (layerStep 7 [3,5,7,8,9,10,11,12] 5)
    (Eq.trans (D319Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D288)) (addE (negE (mulE (Entry.off w393) D312)) (addE (mulE (Entry.off w366) D318) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D343vu7 : LPoly := [(1,w300),(5,w307),(2,w318),(20,w322),(2,w327),(1,w362),(5,w390),(1,w399),(-1,w575),(-5,w580),(-6,w587),(-77,w591),(-6,w596),(-5,w598),(-1,w600),(-1,w609),(-23,w627),(-4,w636),(-1,w641)]
def D343vu8 : LPoly := [(1,w300),(1,w307),(1,w318),(2,w322),(1,w327),(1,w362),(1,w390),(1,w399),(-1,w575),(-1,w580),(-2,w587),(-9,w591),(-2,w596),(-1,w598),(-1,w600),(-1,w609),(-6,w627),(-2,w636),(-1,w641),(-1,w644)]
def D343v : UPoly := [(2,[(-1,w591)]),(3,[(1,w322),(-14,w591)]),(4,[(10,w322),(-72,w591),(-1,w627)]),(5,[(1,w307),(33,w322),(1,w390),(-1,w580),(-1,w587),(-168,w591),(-1,w596),(-1,w598),(-9,w627)]),(6,[(5,w307),(1,w318),(42,w322),(1,w327),(5,w390),(-5,w580),(-5,w587),(-178,w591),(-5,w596),(-5,w598),(-25,w627),(-1,w636)]),(7,D343vu7),(8,D343vu8)]
lemma D343Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,4,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [3,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [3,4,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [3,4,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D343 : detFuel 8 M [3,4,7,8,9,10,11,12] 5 = D343v :=
  Eq.trans (layerStep 7 [3,4,7,8,9,10,11,12] 5)
    (Eq.trans (D343Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D288)) (addE (negE (mulE (Entry.off w393) D336)) (addE (mulE (Entry.off w366) D342) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D350vu7 : LPoly := [(-7,w299),(-100,w306),(-7,w314),(-27,w361),(-4,w376),(-4,w476),(1,w484),(2,w574),(20,w579),(2,w584),(5,w590),(1,w595),(5,w608),(1,w617),(1,w626),(4,w688),(-1,w692),(-1,w697),(-1,w703)]
def D350vu8 : LPoly := [(-3,w299),(-14,w306),(-3,w314),(-9,w361),(-3,w376),(-3,w476),(1,w484),(1,w574),(2,w579),(1,w584),(1,w590),(1,w595),(1,w608),(1,w617),(1,w626),(1,w635),(3,w688),(-1,w692),(-1,w697),(-2,w703)]
def D350v : UPoly := [(2,[(-1,w306)]),(3,[(-14,w306),(1,w579)]),(4,[(-73,w306),(-1,w361),(10,w579)]),(5,[(-1,w299),(-177,w306),(-1,w314),(-9,w361),(33,w579),(1,w590),(1,w608)]),(6,[(-5,w299),(-203,w306),(-5,w314),(-26,w361),(-1,w376),(-1,w476),(1,w574),(42,w579),(1,w584),(5,w590),(5,w608),(1,w688)]),(7,D350vu7),(8,D350vu8)]
lemma D350Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,4,5,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [3,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [3,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [3,4,5,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D350 : detFuel 8 M [3,4,5,7,9,10,11,12] 5 = D350v :=
  Eq.trans (layerStep 7 [3,4,5,7,9,10,11,12] 5)
    (Eq.trans (D350Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D312)) (addE (mulE (Entry.diag 3) D336) (addE (mulE (Entry.off w366) D349) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D376vu6 : LPoly := [(-1,w218),(6,w222),(1,w239),(1,w246),(21,w254),(1,w293),(7,w301),(87,w309),(1,w323),(1,w332),(20,w340),(19,w354),(723,w366),(19,w378),(20,w392),(1,w400),(21,w478),(1,w486),(1,w495)]
def D376vu7 : LPoly := [(1,w209),(1,w211),(-3,w218),(10,w222),(-1,w235),(3,w239),(3,w246),(20,w254),(1,w288),(3,w293),(13,w301),(60,w309),(3,w323),(3,w332),(17,w340),(14,w354),(300,w366),(14,w378),(17,w392),(3,w400),(20,w478),(3,w486),(3,w495),(-1,w499)]
def D376vu8 : LPoly := [(1,w209),(1,w211),(-1,w218),(4,w222),(1,w239),(1,w246),(5,w254),(2,w288),(2,w293),(5,w301),(13,w309),(2,w323),(1,w332),(4,w340),(3,w354),(44,w366),(3,w378),(4,w392),(1,w400),(5,w478),(1,w486),(1,w495)]
def D376v : UPoly := [(1,[(1,w366)]),(2,[(18,w366)]),(3,[(1,w309),(126,w366)]),(4,[(1,w254),(12,w309),(1,w340),(1,w354),(437,w366),(1,w378),(1,w392),(1,w478)]),(5,[(1,w222),(8,w254),(1,w301),(50,w309),(8,w340),(8,w354),(791,w366),(8,w378),(8,w392),(8,w478)]),(6,D376vu6),(7,D376vu7),(8,D376vu8)]
lemma D376Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,5,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [3,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [3,5,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [3,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [3,5,6,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D376 : detFuel 8 M [3,5,6,8,9,10,11,12] 5 = D376v :=
  Eq.trans (layerStep 7 [3,5,6,8,9,10,11,12] 5)
    (Eq.trans (D376Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D361)) (addE (mulE (Entry.off w245) D363) (addE (negE (mulE (Entry.off w393) D373)) (addE (mulE (Entry.off w366) D375) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D387vu6 : LPoly := [(-1,w228),(1,w255),(-6,w265),(-5,w324),(-6,w368),(-1,w386),(-62,w393),(-1,w401),(1,w588),(25,w593),(6,w612),(5,w623),(276,w630),(5,w638),(6,w642)]
def D387vu7 : LPoly := [(1,w219),(1,w223),(1,w226),(-4,w228),(-1,w247),(3,w255),(-1,w261),(-10,w265),(-1,w311),(-1,w319),(-5,w324),(-1,w355),(-9,w368),(-2,w386),(-37,w393),(-2,w401),(1,w582),(4,w588),(23,w593),(1,w599),(1,w604),(9,w612),(6,w623),(153,w630),(6,w638),(9,w642),(1,w645)]
def D387vu8 : LPoly := [(2,w219),(1,w223),(1,w226),(-3,w228),(-1,w247),(1,w255),(-1,w261),(-4,w265),(-1,w302),(-1,w311),(-1,w319),(-1,w324),(-1,w355),(-3,w368),(-1,w386),(-7,w393),(-1,w401),(1,w577),(1,w582),(2,w588),(6,w593),(1,w599),(1,w604),(3,w612),(2,w623),(29,w630),(2,w638),(3,w642),(1,w645)]
def D387v : UPoly := [(2,[(1,w630)]),(3,[(-1,w393),(15,w630)]),(4,[(-11,w393),(1,w593),(84,w630)]),(5,[(-1,w265),(-1,w324),(-1,w368),(-41,w393),(9,w593),(1,w612),(1,w623),(220,w630),(1,w638),(1,w642)]),(6,D387vu6),(7,D387vu7),(8,D387vu8)]
lemma D387Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,4,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [3,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [3,4,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [3,4,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [3,4,6,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D387 : detFuel 8 M [3,4,6,8,9,10,11,12] 5 = D387v :=
  Eq.trans (layerStep 7 [3,4,6,8,9,10,11,12] 5)
    (Eq.trans (D387Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D361)) (addE (mulE (Entry.off w245) D378) (addE (negE (mulE (Entry.off w393) D384)) (addE (mulE (Entry.off w366) D386) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D392vu6 : LPoly := [(1,w222),(6,w254),(1,w301),(26,w309),(5,w354),(276,w366),(5,w378),(6,w478),(-5,w581),(-1,w603),(-62,w611),(-1,w618),(-6,w629),(-6,w689),(1,w699)]
def D392vu7 : LPoly := [(-1,w218),(4,w222),(1,w246),(10,w254),(4,w301),(27,w309),(6,w354),(154,w366),(6,w378),(10,w478),(1,w486),(-1,w576),(-5,w581),(-1,w592),(-2,w603),(-37,w611),(-2,w618),(-9,w629),(-1,w637),(-10,w689),(-1,w693),(3,w699),(-1,w705)]
def D392vu8 : LPoly := [(-1,w218),(3,w222),(1,w246),(4,w254),(3,w301),(9,w309),(2,w354),(30,w366),(2,w378),(4,w478),(1,w486),(-1,w576),(-1,w581),(-1,w592),(-1,w603),(-7,w611),(-1,w618),(-3,w629),(-1,w637),(-4,w689),(-1,w693),(1,w699),(-1,w705)]
def D392v : UPoly := [(2,[(1,w366)]),(3,[(15,w366),(-1,w611)]),(4,[(1,w309),(84,w366),(-11,w611)]),(5,[(1,w254),(9,w309),(1,w354),(220,w366),(1,w378),(1,w478),(-1,w581),(-41,w611),(-1,w629),(-1,w689)]),(6,D392vu6),(7,D392vu7),(8,D392vu8)]
lemma D392Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,4,5,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [3,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [3,4,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [3,4,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [3,4,5,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D392 : detFuel 8 M [3,4,5,6,9,10,11,12] 5 = D392v :=
  Eq.trans (layerStep 7 [3,4,5,6,9,10,11,12] 5)
    (Eq.trans (D392Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D373)) (addE (mulE (Entry.diag 3) D384) (addE (negE (mulE (Entry.off w245) D389)) (addE (mulE (Entry.off w366) D391) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D458vu6 : LPoly := [(1,w218),(-6,w222),(1,w235),(-5,w239),(-5,w246),(-56,w254),(-1,w332),(-15,w340),(-21,w354),(-616,w366),(-21,w378),(-15,w392),(-1,w400)]
def D458vu7 : LPoly := [(-1,w209),(-1,w211),(3,w218),(-10,w222),(2,w235),(-6,w239),(-7,w246),(-35,w254),(-3,w332),(-12,w340),(-21,w354),(-267,w366),(-21,w378),(-12,w392),(-3,w400)]
def D458vu8 : LPoly := [(-1,w209),(-1,w211),(1,w218),(-4,w222),(-1,w239),(-2,w246),(-6,w254),(-2,w332),(-3,w340),(-6,w354),(-40,w366),(-6,w378),(-3,w392),(-2,w400)]
def D458v : UPoly := [(1,[(-1,w366)]),(2,[(-17,w366)]),(3,[(-1,w254),(-113,w366)]),(4,[(-10,w254),(-1,w340),(-1,w354),(-376,w366),(-1,w378),(-1,w392)]),(5,[(-1,w222),(-1,w239),(-1,w246),(-36,w254),(-7,w340),(-8,w354),(-666,w366),(-8,w378),(-7,w392)]),(6,D458vu6),(7,D458vu7),(8,D458vu8)]
lemma D458Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [5,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [2,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,5,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D458 : detFuel 8 M [2,5,7,8,9,10,11,12] 5 = D458v :=
  Eq.trans (layerStep 7 [2,5,7,8,9,10,11,12] 5)
    (Eq.trans (D458Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D119) (addE (negE (mulE (Entry.diag 3) D427)) (addE (negE (mulE (Entry.off w393) D451)) (addE (mulE (Entry.off w366) D457) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D482vu6 : LPoly := [(1,w228),(1,w247),(-5,w255),(1,w261),(21,w265),(6,w368),(1,w386),(67,w393),(1,w401),(-6,w612),(-6,w623),(-296,w630),(-6,w638),(-6,w642)]
def D482vu7 : LPoly := [(-1,w219),(-1,w223),(-1,w226),(4,w228),(3,w247),(-6,w255),(3,w261),(20,w265),(1,w355),(9,w368),(3,w386),(43,w393),(3,w401),(-1,w604),(-9,w612),(-10,w623),(-169,w630),(-10,w638),(-9,w642),(-1,w645)]
def D482vu8 : LPoly := [(-2,w219),(-1,w223),(-1,w226),(3,w228),(2,w247),(-1,w255),(2,w261),(5,w265),(2,w355),(3,w368),(2,w386),(8,w393),(2,w401),(-2,w604),(-3,w612),(-4,w623),(-31,w630),(-4,w638),(-3,w642),(-2,w645)]
def D482v : UPoly := [(2,[(-1,w630)]),(3,[(1,w393),(-15,w630)]),(4,[(1,w265),(11,w393),(-85,w630)]),(5,[(-1,w255),(8,w265),(1,w368),(42,w393),(-1,w612),(-1,w623),(-228,w630),(-1,w638),(-1,w642)]),(6,D482vu6),(7,D482vu7),(8,D482vu8)]
lemma D482Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,4,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [4,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [2,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [2,4,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,4,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D482 : detFuel 8 M [2,4,7,8,9,10,11,12] 5 = D482v :=
  Eq.trans (layerStep 7 [2,4,7,8,9,10,11,12] 5)
    (Eq.trans (D482Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D196) (addE (negE (mulE (Entry.off w630) D427)) (addE (negE (mulE (Entry.off w393) D475)) (addE (mulE (Entry.off w366) D481) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D489v : UPoly := [(2,[(-1,w366)]),(3,[(-14,w366),(1,w611)]),(4,[(-1,w254),(-74,w366),(11,w611)]),(5,[(-8,w254),(-1,w354),(-187,w366),(-1,w378),(42,w611),(1,w629)]),(6,[(-1,w222),(-1,w246),(-21,w254),(-5,w354),(-235,w366),(-5,w378),(1,w603),(67,w611),(1,w618),(6,w629)]),(7,[(1,w218),(-4,w222),(-3,w246),(-20,w254),(-8,w354),(-136,w366),(-8,w378),(3,w603),(43,w611),(3,w618),(9,w629),(1,w637)]),(8,[(1,w218),(-3,w222),(-2,w246),(-5,w254),(-4,w354),(-27,w366),(-4,w378),(2,w603),(8,w611),(2,w618),(3,w629),(2,w637)])]
lemma D489Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,4,5,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [4,5,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [2,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [2,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [2,4,5,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D489 : detFuel 8 M [2,4,5,7,9,10,11,12] 5 = D489v :=
  Eq.trans (layerStep 7 [2,4,5,7,9,10,11,12] 5)
    (Eq.trans (D489Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D247) (addE (negE (mulE (Entry.off w630) D451)) (addE (mulE (Entry.diag 3) D475) (addE (mulE (Entry.off w366) D488) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D517vu6 : LPoly := [(-1,w236),(-1,w240),(5,w248),(-16,w256),(-1,w271),(-1,w274),(-21,w278),(1,w343),(6,w356),(62,w371),(1,w395),(-5,w411),(-6,w418),(-276,w426),(-6,w433),(-5,w441)]
def D517vu7 : LPoly := [(-3,w236),(-2,w240),(7,w248),(-14,w256),(1,w269),(-3,w271),(-3,w274),(-20,w278),(1,w334),(2,w343),(9,w356),(37,w371),(2,w395),(-1,w406),(-6,w411),(-9,w418),(-153,w426),(-9,w433),(-6,w441),(-1,w446)]
def D517vu8 : LPoly := [(-1,w236),(-1,w240),(2,w248),(-4,w256),(-1,w271),(-1,w274),(-5,w278),(1,w334),(1,w343),(3,w356),(7,w371),(1,w395),(-1,w406),(-2,w411),(-3,w418),(-29,w426),(-3,w433),(-2,w441),(-1,w446)]
def D517v : UPoly := [(2,[(-1,w426)]),(3,[(1,w371),(-15,w426)]),(4,[(-1,w256),(-1,w278),(11,w371),(-84,w426)]),(5,[(1,w248),(-7,w256),(-8,w278),(1,w356),(41,w371),(-1,w411),(-1,w418),(-220,w426),(-1,w433),(-1,w441)]),(6,D517vu6),(7,D517vu7),(8,D517vu8)]
lemma D517Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [5,6,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [2,5,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [2,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,5,6,8,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D517 : detFuel 8 M [2,5,6,8,9,10,11,12] 5 = D517v :=
  Eq.trans (layerStep 7 [2,5,6,8,9,10,11,12] 5)
    (Eq.trans (D517Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D492) (addE (negE (mulE (Entry.diag 3) D502)) (addE (mulE (Entry.off w245) D504) (addE (negE (mulE (Entry.off w393) D514)) (addE (mulE (Entry.off w366) D516) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D530vu6 : LPoly := [(-1,w249),(-1,w257),(-1,w262),(5,w266),(-1,w279),(6,w283),(-5,w396),(1,w428),(25,w442),(1,w624),(25,w633),(-1,w653),(-1,w659),(-118,w664),(-1,w669),(-1,w672)]
def D530vu7 : LPoly := [(-4,w249),(-2,w257),(-3,w262),(7,w266),(1,w275),(-3,w279),(1,w281),(10,w283),(-1,w373),(-1,w387),(-5,w396),(4,w428),(1,w437),(23,w442),(1,w447),(1,w615),(4,w624),(23,w633),(1,w643),(-4,w653),(-4,w659),(-92,w664),(-4,w669),(-4,w672)]
def D530vu8 : LPoly := [(-3,w249),(-1,w257),(-2,w262),(3,w266),(1,w275),(-1,w279),(1,w281),(4,w283),(-1,w357),(-1,w373),(-1,w387),(-1,w396),(1,w419),(2,w428),(1,w437),(6,w442),(1,w447),(1,w606),(1,w615),(2,w624),(6,w633),(1,w643),(-1,w648),(-2,w653),(-2,w659),(-22,w664),(-2,w669),(-2,w672),(-1,w674)]
def D530v : UPoly := [(3,[(-1,w664)]),(4,[(1,w442),(1,w633),(-13,w664)]),(5,[(1,w266),(1,w283),(-1,w396),(9,w442),(9,w633),(-60,w664)]),(6,D530vu6),(7,D530vu7),(8,D530vu8)]
lemma D530Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,4,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [4,6,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [2,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [2,4,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [2,4,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,4,6,8,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D530 : detFuel 8 M [2,4,6,8,9,10,11,12] 5 = D530v :=
  Eq.trans (layerStep 7 [2,4,6,8,9,10,11,12] 5)
    (Eq.trans (D530Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D519) (addE (negE (mulE (Entry.off w630) D502)) (addE (mulE (Entry.off w245) D521) (addE (negE (mulE (Entry.off w393) D527)) (addE (mulE (Entry.off w366) D529) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D537vu7 : LPoly := [(3,w248),(-7,w256),(-1,w274),(-10,w278),(3,w356),(18,w371),(-3,w418),(-73,w426),(-3,w433),(-1,w605),(-5,w614),(-1,w632),(1,w647),(23,w652),(1,w656),(4,w663)]
def D537vu8 : LPoly := [(2,w248),(-3,w256),(-1,w274),(-4,w278),(2,w356),(5,w371),(-2,w418),(-19,w426),(-2,w433),(-1,w605),(-1,w614),(-1,w632),(1,w647),(6,w652),(1,w656),(2,w663),(1,w668)]
def D537v : UPoly := [(3,[(-1,w426)]),(4,[(1,w371),(-12,w426),(1,w652)]),(5,[(-1,w256),(-1,w278),(8,w371),(-51,w426),(-1,w614),(9,w652)]),(6,[(1,w248),(-5,w256),(-6,w278),(1,w356),(20,w371),(-1,w418),(-94,w426),(-1,w433),(-5,w614),(25,w652),(1,w663)]),(7,D537vu7),(8,D537vu8)]
lemma D537Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,4,5,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [4,5,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [2,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [2,4,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [2,4,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,4,5,6,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D537 : detFuel 8 M [2,4,5,6,9,10,11,12] 5 = D537v :=
  Eq.trans (layerStep 7 [2,4,5,6,9,10,11,12] 5)
    (Eq.trans (D537Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D532) (addE (negE (mulE (Entry.off w630) D514)) (addE (mulE (Entry.diag 3) D527) (addE (negE (mulE (Entry.off w245) D534)) (addE (mulE (Entry.off w366) D536) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D557vu6 : LPoly := [(-5,w206),(-5,w212),(-178,w215),(-5,w221),(-5,w224),(-25,w243),(-1,w251),(35,w298),(4,w305),(4,w317),(-1,w320),(-16,w351),(5,w360),(-1,w384),(-1,w388)]
def D557vu7 : LPoly := [(-1,w202),(-5,w206),(-6,w212),(-77,w215),(-6,w221),(-5,w224),(-1,w227),(-1,w232),(-23,w243),(-4,w251),(-1,w259),(15,w298),(4,w305),(3,w317),(-1,w320),(-14,w351),(7,w360),(-2,w384),(-3,w388)]
def D557vu8 : LPoly := [(-1,w202),(-1,w206),(-2,w212),(-9,w215),(-2,w221),(-1,w224),(-1,w227),(-1,w232),(-6,w243),(-2,w251),(-1,w259),(-1,w263),(1,w298),(1,w305),(-4,w351),(2,w360),(-1,w384),(-1,w388)]
def D557v : UPoly := [(2,[(-1,w215)]),(3,[(-14,w215),(1,w298)]),(4,[(-72,w215),(-1,w243),(9,w298),(-1,w351)]),(5,[(-1,w206),(-1,w212),(-168,w215),(-1,w221),(-1,w224),(-9,w243),(28,w298),(1,w305),(1,w317),(-7,w351),(1,w360)]),(6,D557vu6),(7,D557vu7),(8,D557vu8)]
lemma D557Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [3,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [3,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [3,6,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D557 : detFuel 8 M [3,6,7,8,9,10,11,12] 5 = D557v :=
  Eq.trans (layerStep 7 [3,6,7,8,9,10,11,12] 5)
    (Eq.trans (D557Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D288)) (addE (negE (mulE (Entry.off w393) D554)) (addE (mulE (Entry.off w366) D556) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D560vu6 : LPoly := [(-1,w212),(-62,w215),(-1,w221),(-6,w243),(15,w298),(1,w305),(-5,w351),(1,w360),(-15,w573),(-1,w578),(4,w586),(-1,w589),(5,w601),(-1,w607),(-1,w621),(-1,w625)]
def D560vu7 : LPoly := [(-2,w212),(-37,w215),(-2,w221),(-9,w243),(-1,w251),(10,w298),(2,w305),(-7,w351),(3,w360),(-10,w573),(-2,w578),(3,w586),(-2,w589),(7,w601),(-3,w607),(-2,w621),(-4,w625)]
def D560vu8 : LPoly := [(-1,w212),(-6,w215),(-1,w221),(-4,w243),(-1,w251),(1,w298),(1,w305),(-3,w351),(2,w360),(-1,w573),(-1,w578),(-1,w589),(3,w601),(-2,w607),(-1,w621),(-3,w625)]
def D560v : UPoly := [(3,[(-1,w215)]),(4,[(-11,w215),(1,w298),(-1,w573)]),(5,[(-41,w215),(-1,w243),(7,w298),(-1,w351),(-7,w573),(1,w586),(1,w601)]),(6,D560vu6),(7,D560vu7),(8,D560vu8)]
lemma D560Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,4,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [3,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [3,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [3,4,6,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D560 : detFuel 8 M [3,4,6,7,9,10,11,12] 5 = D560v :=
  Eq.trans (layerStep 7 [3,4,6,7,9,10,11,12] 5)
    (Eq.trans (D560Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D554)) (addE (mulE (Entry.off w245) D336) (addE (mulE (Entry.off w366) D559) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D576vu6 : LPoly := [(1,w213),(25,w217),(1,w230),(19,w234),(15,w241),(493,w245),(15,w253),(19,w260),(1,w264),(25,w273),(1,w277),(56,w353),(5,w365),(5,w385),(-1,w391),(6,w417),(-1,w422)]
def D576vu7 : LPoly := [(1,w208),(4,w213),(23,w217),(1,w225),(3,w230),(14,w234),(10,w241),(170,w245),(10,w253),(14,w260),(3,w264),(1,w268),(23,w273),(4,w277),(1,w280),(35,w353),(7,w365),(6,w385),(-2,w391),(10,w417),(-3,w422),(1,w436),(1,w438)]
def D576vu8 : LPoly := [(1,w204),(1,w208),(2,w213),(6,w217),(1,w225),(1,w230),(2,w234),(2,w241),(17,w245),(2,w253),(2,w260),(1,w264),(1,w268),(6,w273),(2,w277),(1,w280),(1,w282),(6,w353),(2,w365),(1,w385),(4,w417),(-1,w422),(1,w436),(1,w438)]
def D576v : UPoly := [(1,[(1,w245)]),(2,[(17,w245)]),(3,[(112,w245),(1,w353)]),(4,[(1,w217),(1,w234),(1,w241),(363,w245),(1,w253),(1,w260),(1,w273),(10,w353)]),(5,[(9,w217),(8,w234),(7,w241),(605,w245),(7,w253),(8,w260),(9,w273),(36,w353),(1,w365),(1,w385),(1,w417)]),(6,D576vu6),(7,D576vu7),(8,D576vu8)]
lemma D576Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [6,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [2,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [2,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,6,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D576 : detFuel 8 M [2,6,7,8,9,10,11,12] 5 = D576v :=
  Eq.trans (layerStep 7 [2,6,7,8,9,10,11,12] 5)
    (Eq.trans (D576Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D84) (addE (negE (mulE (Entry.off w245) D427)) (addE (negE (mulE (Entry.off w393) D573)) (addE (mulE (Entry.off w366) D575) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D579vu6 : LPoly := [(6,w217),(4,w241),(188,w245),(4,w253),(6,w273),(21,w353),(1,w365),(1,w417),(-21,w602),(-1,w610),(5,w622),(-1,w628),(-1,w646)]
def D579vu7 : LPoly := [(1,w213),(9,w217),(4,w241),(88,w245),(4,w253),(9,w273),(1,w277),(20,w353),(3,w365),(4,w417),(-1,w422),(-20,w602),(-3,w610),(6,w622),(-3,w628),(-4,w646),(1,w649),(1,w658),(1,w660)]
def D579vu8 : LPoly := [(1,w213),(4,w217),(1,w241),(12,w245),(1,w253),(4,w273),(1,w277),(5,w353),(2,w365),(3,w417),(-1,w422),(-5,w602),(-2,w610),(1,w622),(-2,w628),(-3,w646),(1,w649),(1,w658),(2,w660)]
def D579v : UPoly := [(2,[(1,w245)]),(3,[(14,w245)]),(4,[(72,w245),(1,w353),(-1,w602)]),(5,[(1,w217),(1,w241),(170,w245),(1,w253),(1,w273),(8,w353),(-8,w602),(1,w622)]),(6,D579vu6),(7,D579vu7),(8,D579vu8)]
lemma D579Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,4,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [4,6,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [2,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [2,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [2,4,6,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D579 : detFuel 8 M [2,4,6,7,9,10,11,12] 5 = D579v :=
  Eq.trans (layerStep 7 [2,4,6,7,9,10,11,12] 5)
    (Eq.trans (D579Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D223) (addE (negE (mulE (Entry.off w630) D573)) (addE (mulE (Entry.off w245) D475) (addE (mulE (Entry.off w366) D578) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D604vu7 : LPoly := [(1,w202),(5,w206),(6,w212),(77,w215),(6,w221),(5,w224),(1,w227),(1,w232),(23,w243),(4,w251),(1,w259),(10,w351),(-3,w360),(1,w384),(1,w388)]
def D604vu8 : LPoly := [(1,w202),(1,w206),(2,w212),(9,w215),(2,w221),(1,w224),(1,w227),(1,w232),(6,w243),(2,w251),(1,w259),(1,w263),(4,w351),(-1,w360),(1,w384),(1,w388)]
def D604v : UPoly := [(2,[(1,w215)]),(3,[(14,w215)]),(4,[(72,w215),(1,w243)]),(5,[(1,w206),(1,w212),(168,w215),(1,w221),(1,w224),(9,w243),(1,w351)]),(6,[(5,w206),(5,w212),(178,w215),(5,w221),(5,w224),(25,w243),(1,w251),(6,w351),(-1,w360)]),(7,D604vu7),(8,D604vu8)]
lemma D604Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [2,3,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,3,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D604 : detFuel 8 M [2,3,7,8,9,10,11,12] 5 = D604v :=
  Eq.trans (layerStep 7 [2,3,7,8,9,10,11,12] 5)
    (Eq.trans (D604Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D288) (addE (negE (mulE (Entry.off w393) D597)) (addE (mulE (Entry.off w366) D603) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D611v : UPoly := [(3,[(-1,w215)]),(4,[(-11,w215)]),(5,[(-41,w215),(-1,w243)]),(6,[(-1,w212),(-62,w215),(-1,w221),(-6,w243),(-1,w351),(1,w601)]),(7,[(-2,w212),(-37,w215),(-2,w221),(-9,w243),(-1,w251),(-4,w351),(1,w360),(4,w601),(-1,w607),(-1,w621),(-1,w625)]),(8,[(-1,w212),(-6,w215),(-1,w221),(-4,w243),(-1,w251),(-3,w351),(1,w360),(3,w601),(-1,w607),(-1,w621),(-2,w625)])]
lemma D611Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,4,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w630) (D [2,3,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [2,3,4,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D611 : detFuel 8 M [2,3,4,7,9,10,11,12] 5 = D611v :=
  Eq.trans (layerStep 7 [2,3,4,7,9,10,11,12] 5)
    (Eq.trans (D611Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D336) (addE (mulE (Entry.off w630) D597) (addE (mulE (Entry.off w366) D610) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D623vu7 : LPoly := [(-1,w208),(-4,w213),(-23,w217),(-1,w225),(-1,w230),(-5,w234),(-2,w241),(-61,w245),(-2,w253),(-5,w260),(-1,w264),(-20,w353),(-3,w365),(-3,w385),(1,w391)]
def D623v : UPoly := [(2,[(-1,w245)]),(3,[(-14,w245)]),(4,[(-1,w217),(-71,w245),(-1,w353)]),(5,[(-9,w217),(-1,w234),(-1,w241),(-160,w245),(-1,w253),(-1,w260),(-8,w353)]),(6,[(-1,w213),(-25,w217),(-5,w234),(-4,w241),(-158,w245),(-4,w253),(-5,w260),(-21,w353),(-1,w365),(-1,w385)]),(7,D623vu7),(8,[(-1,w204),(-1,w208),(-2,w213),(-6,w217),(-1,w225),(-1,w234),(-7,w245),(-1,w260),(-5,w353),(-1,w365),(-1,w385)])]
lemma D623Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,6,8,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w245) (D [2,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [2,3,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,3,6,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D623 : detFuel 8 M [2,3,6,8,9,10,11,12] 5 = D623v :=
  Eq.trans (layerStep 7 [2,3,6,8,9,10,11,12] 5)
    (Eq.trans (D623Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D361) (addE (mulE (Entry.off w245) D614) (addE (negE (mulE (Entry.off w393) D620)) (addE (mulE (Entry.off w366) D622) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D628v : UPoly := [(3,[(1,w245)]),(4,[(11,w245)]),(5,[(1,w217),(40,w245),(1,w353),(-1,w602)]),(6,[(6,w217),(1,w241),(57,w245),(1,w253),(6,w353),(-6,w602),(1,w622)]),(7,[(1,w213),(9,w217),(1,w241),(31,w245),(1,w253),(10,w353),(1,w365),(-10,w602),(-1,w610),(3,w622),(-1,w628)]),(8,[(1,w213),(4,w217),(5,w245),(4,w353),(1,w365),(-4,w602),(-1,w610),(1,w622),(-1,w628)])]
lemma D628Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,4,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,4,6,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w630) (D [2,3,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [2,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D628 : detFuel 8 M [2,3,4,6,9,10,11,12] 5 = D628v :=
  Eq.trans (layerStep 7 [2,3,4,6,9,10,11,12] 5)
    (Eq.trans (D628Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D384) (addE (mulE (Entry.off w630) D620) (addE (negE (mulE (Entry.off w245) D625)) (addE (mulE (Entry.off w366) D627) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D639vu7 : LPoly := [(1,w209),(1,w211),(-3,w218),(10,w222),(-1,w235),(3,w239),(3,w246),(20,w254),(1,w332),(6,w340),(9,w354),(153,w366),(9,w378),(6,w392),(1,w400)]
def D639vu8 : LPoly := [(1,w209),(1,w211),(-1,w218),(4,w222),(1,w239),(1,w246),(5,w254),(1,w332),(2,w340),(3,w354),(29,w366),(3,w378),(2,w392),(1,w400)]
def D639v : UPoly := [(2,[(1,w366)]),(3,[(15,w366)]),(4,[(1,w254),(84,w366)]),(5,[(1,w222),(8,w254),(1,w340),(1,w354),(220,w366),(1,w378),(1,w392)]),(6,[(-1,w218),(6,w222),(1,w239),(1,w246),(21,w254),(5,w340),(6,w354),(276,w366),(6,w378),(5,w392)]),(7,D639vu7),(8,D639vu8)]
lemma D639Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,5,8,9,10,11,12] 6)) (addUP (mulEntry (Entry.diag 3) (D [2,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [2,3,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,3,5,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D639 : detFuel 8 M [2,3,5,8,9,10,11,12] 5 = D639v :=
  Eq.trans (layerStep 7 [2,3,5,8,9,10,11,12] 5)
    (Eq.trans (D639Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D363) (addE (mulE (Entry.diag 3) D614) (addE (negE (mulE (Entry.off w393) D636)) (addE (mulE (Entry.off w366) D638) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D642vu7 : LPoly := [(1,w219),(1,w223),(1,w226),(-4,w228),(-1,w247),(3,w255),(-1,w261),(-10,w265),(-4,w368),(-1,w386),(-23,w393),(-1,w401),(4,w612),(4,w623),(92,w630),(4,w638),(4,w642)]
def D642vu8 : LPoly := [(2,w219),(1,w223),(1,w226),(-3,w228),(-1,w247),(1,w255),(-1,w261),(-4,w265),(-1,w355),(-2,w368),(-1,w386),(-6,w393),(-1,w401),(1,w604),(2,w612),(2,w623),(22,w630),(2,w638),(2,w642),(1,w645)]
def D642v : UPoly := [(3,[(1,w630)]),(4,[(-1,w393),(13,w630)]),(5,[(-1,w265),(-9,w393),(60,w630)]),(6,[(-1,w228),(1,w255),(-6,w265),(-1,w368),(-25,w393),(1,w612),(1,w623),(118,w630),(1,w638),(1,w642)]),(7,D642vu7),(8,D642vu8)]
lemma D642Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,4,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,4,8,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w630) (D [2,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [2,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D642 : detFuel 8 M [2,3,4,8,9,10,11,12] 5 = D642v :=
  Eq.trans (layerStep 7 [2,3,4,8,9,10,11,12] 5)
    (Eq.trans (D642Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D378) (addE (mulE (Entry.off w630) D614) (addE (negE (mulE (Entry.off w393) D625)) (addE (mulE (Entry.off w366) D641) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D645v : UPoly := [(3,[(-1,w366)]),(4,[(-12,w366),(1,w611)]),(5,[(-1,w254),(-51,w366),(9,w611)]),(6,[(-1,w222),(-6,w254),(-1,w354),(-94,w366),(-1,w378),(25,w611),(1,w629)]),(7,[(1,w218),(-4,w222),(-1,w246),(-10,w254),(-3,w354),(-73,w366),(-3,w378),(1,w603),(23,w611),(1,w618),(4,w629)]),(8,[(1,w218),(-3,w222),(-1,w246),(-4,w254),(-2,w354),(-19,w366),(-2,w378),(1,w603),(6,w611),(1,w618),(2,w629),(1,w637)])]
lemma D645Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,4,5,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,4,5,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w630) (D [2,3,5,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,5,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D645 : detFuel 8 M [2,3,4,5,9,10,11,12] 5 = D645v :=
  Eq.trans (layerStep 7 [2,3,4,5,9,10,11,12] 5)
    (Eq.trans (D645Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D389) (addE (mulE (Entry.off w630) D636) (addE (negE (mulE (Entry.diag 3) D625)) (addE (mulE (Entry.off w366) D644) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D655vu5 : LPoly := [(-1,w328),(-1,w369),(8,w380),(-1,w394),(-37,w402),(-1,w488),(-42,w501),(-1,w597),(-1,w619),(-1,w631),(-36,w639),(1,w694),(1,w701),(228,w707),(1,w709),(1,w714)]
def D655vu6 : LPoly := [(1,w312),(1,w316),(1,w325),(-6,w328),(-6,w369),(21,w380),(-5,w394),(-62,w402),(-6,w488),(-1,w496),(-67,w501),(-1,w506),(1,w594),(-6,w597),(1,w613),(-5,w619),(-5,w631),(-56,w639),(6,w694),(6,w701),(296,w707),(6,w709),(6,w714)]
def D655vu7 : LPoly := [(5,w312),(4,w316),(3,w325),(-11,w328),(-10,w369),(19,w380),(-8,w394),(-45,w402),(-1,w480),(-9,w488),(-3,w496),(-43,w501),(-3,w506),(-1,w583),(-1,w585),(3,w594),(-10,w597),(2,w613),(-6,w619),(-7,w631),(-35,w639),(1,w690),(9,w694),(10,w701),(169,w707),(10,w709),(9,w714),(1,w716)]
def D655vu8 : LPoly := [(5,w312),(3,w316),(2,w325),(-6,w328),(-4,w369),(3,w380),(-4,w394),(-10,w402),(-2,w480),(-3,w488),(-2,w496),(-8,w501),(-2,w506),(-1,w583),(-1,w585),(1,w594),(-4,w597),(-1,w619),(-2,w631),(-6,w639),(2,w690),(3,w694),(4,w701),(31,w707),(4,w709),(3,w714),(2,w716)]
def D655v : UPoly := [(2,[(1,w707)]),(3,[(-1,w402),(-1,w501),(-1,w639),(15,w707)]),(4,[(1,w380),(-10,w402),(-11,w501),(-10,w639),(85,w707)]),(5,D655vu5),(6,D655vu6),(7,D655vu7),(8,D655vu8)]
lemma D655Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [4,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w630) (D [5,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [4,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [4,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [4,5,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D655 : detFuel 8 M [4,5,7,8,9,10,11,12] 5 = D655v :=
  Eq.trans (layerStep 7 [4,5,7,8,9,10,11,12] 5)
    (Eq.trans (D655Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w630) D119) (addE (negE (mulE (Entry.diag 3) D196)) (addE (negE (mulE (Entry.off w393) D247)) (addE (mulE (Entry.off w366) D654) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D719vu7 : LPoly := [(-1,w294),(-1,w296),(3,w310),(-10,w315),(2,w341),(-6,w347),(-7,w367),(-35,w379),(1,w468),(9,w472),(10,w479),(169,w487),(10,w492),(9,w500),(1,w505)]
def D719vu8 : LPoly := [(-1,w294),(-1,w296),(1,w310),(-4,w315),(-1,w347),(-2,w367),(-6,w379),(2,w468),(3,w472),(4,w479),(31,w487),(4,w492),(3,w500),(2,w505)]
def D719v : UPoly := [(2,[(1,w487)]),(3,[(-1,w379),(15,w487)]),(4,[(-10,w379),(85,w487)]),(5,[(-1,w315),(-1,w347),(-1,w367),(-36,w379),(1,w472),(1,w479),(228,w487),(1,w492),(1,w500)]),(6,[(1,w310),(-6,w315),(1,w341),(-5,w347),(-5,w367),(-56,w379),(6,w472),(6,w479),(296,w487),(6,w492),(6,w500)]),(7,D719vu7),(8,D719vu8)]
lemma D719Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [1,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,5,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D719 : detFuel 8 M [1,5,7,8,9,10,11,12] 5 = D719v :=
  Eq.trans (layerStep 7 [1,5,7,8,9,10,11,12] 5)
    (Eq.trans (D719Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D119) (addE (negE (mulE (Entry.diag 3) D688)) (addE (negE (mulE (Entry.off w393) D712)) (addE (mulE (Entry.off w366) D718) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D743v : UPoly := [(4,[(1,w402)]),(5,[(-1,w380),(8,w402)]),(6,[(1,w328),(1,w369),(-5,w380),(1,w394),(21,w402)]),(7,[(-1,w312),(-1,w316),(-1,w325),(4,w328),(3,w369),(-6,w380),(3,w394),(20,w402)]),(8,[(-2,w312),(-1,w316),(-1,w325),(3,w328),(2,w369),(-1,w380),(2,w394),(5,w402)])]
lemma D743Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,4,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [1,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [1,4,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,4,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D743 : detFuel 8 M [1,4,7,8,9,10,11,12] 5 = D743v :=
  Eq.trans (layerStep 7 [1,4,7,8,9,10,11,12] 5)
    (Eq.trans (D743Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D196) (addE (negE (mulE (Entry.off w630) D688)) (addE (negE (mulE (Entry.off w393) D736)) (addE (mulE (Entry.off w366) D742) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D750v : UPoly := [(3,[(1,w487)]),(4,[(-1,w379),(12,w487)]),(5,[(-8,w379),(51,w487)]),(6,[(-1,w315),(-1,w367),(-21,w379),(1,w479),(94,w487),(1,w492)]),(7,[(1,w310),(-4,w315),(-3,w367),(-20,w379),(3,w479),(74,w487),(3,w492)]),(8,[(1,w310),(-3,w315),(-2,w367),(-5,w379),(2,w479),(19,w487),(2,w492)])]
lemma D750Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,4,5,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [1,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [1,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,4,5,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D750 : detFuel 8 M [1,4,5,7,9,10,11,12] 5 = D750v :=
  Eq.trans (layerStep 7 [1,4,5,7,9,10,11,12] 5)
    (Eq.trans (D750Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D247) (addE (negE (mulE (Entry.off w630) D712)) (addE (mulE (Entry.diag 3) D736) (addE (mulE (Entry.off w366) D749) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D756vu5 : LPoly := [(1,w374),(1,w382),(1,w397),(-8,w403),(1,w435),(-8,w448),(1,w503),(-9,w531),(1,w634),(-8,w640),(-8,w670),(-9,w708),(60,w728)]
def D756vu6 : LPoly := [(8,w374),(6,w382),(6,w397),(-22,w403),(-1,w429),(6,w435),(-1,w443),(-22,w448),(5,w503),(-1,w522),(-25,w531),(-1,w616),(-1,w620),(6,w634),(-22,w640),(-1,w657),(-1,w665),(-21,w670),(-1,w702),(-25,w708),(1,w721),(1,w724),(118,w728),(1,w730),(1,w734)]
def D756vu7 : LPoly := [(18,w374),(10,w382),(10,w397),(-24,w403),(-4,w429),(10,w435),(-3,w443),(-24,w448),(1,w490),(1,w497),(5,w503),(-4,w522),(-1,w526),(-23,w531),(-1,w535),(-4,w616),(-3,w620),(10,w634),(-24,w640),(1,w654),(-3,w657),(-3,w665),(-20,w670),(-1,w695),(-4,w702),(-23,w708),(-1,w715),(4,w721),(4,w724),(92,w728),(4,w730),(4,w734)]
def D756vu8 : LPoly := [(1,w258),(10,w374),(5,w382),(5,w397),(-9,w403),(-2,w429),(3,w435),(-2,w443),(-8,w448),(1,w482),(1,w490),(1,w497),(1,w503),(-1,w516),(-2,w522),(-1,w526),(-6,w531),(-1,w535),(-2,w616),(-2,w620),(3,w634),(-8,w640),(-1,w657),(-1,w665),(-5,w670),(-1,w691),(-1,w695),(-2,w702),(-6,w708),(-1,w715),(1,w718),(2,w721),(2,w724),(22,w728),(2,w730),(2,w734),(1,w736)]
def D756v : UPoly := [(3,[(1,w728)]),(4,[(-1,w403),(-1,w448),(-1,w531),(-1,w640),(-1,w670),(-1,w708),(13,w728)]),(5,D756vu5),(6,D756vu6),(7,D756vu7),(8,D756vu8)]
lemma D756Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [4,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w630) (D [5,6,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [4,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [4,5,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [4,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [4,5,6,8,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D756 : detFuel 8 M [4,5,6,8,9,10,11,12] 5 = D756v :=
  Eq.trans (layerStep 7 [4,5,6,8,9,10,11,12] 5)
    (Eq.trans (D756Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w630) D492) (addE (negE (mulE (Entry.diag 3) D519)) (addE (mulE (Entry.off w245) D753) (addE (negE (mulE (Entry.off w393) D532)) (addE (mulE (Entry.off w366) D755) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D781vu6 : LPoly := [(-1,w344),(-1,w348),(6,w372),(-22,w381),(-1,w415),(-1,w427),(-21,w434),(-1,w481),(-25,w489),(1,w512),(1,w515),(118,w521),(1,w524),(1,w530)]
def D781vu7 : LPoly := [(-4,w344),(-3,w348),(10,w372),(-24,w381),(1,w412),(-3,w415),(-3,w427),(-20,w434),(-1,w473),(-4,w481),(-23,w489),(-1,w502),(4,w512),(4,w515),(92,w521),(4,w524),(4,w530)]
def D781vu8 : LPoly := [(-2,w344),(-2,w348),(3,w372),(-8,w381),(-1,w415),(-1,w427),(-5,w434),(-1,w469),(-1,w473),(-2,w481),(-6,w489),(-1,w502),(1,w509),(2,w512),(2,w515),(22,w521),(2,w524),(2,w530),(1,w534)]
def D781v : UPoly := [(3,[(1,w521)]),(4,[(-1,w381),(-1,w434),(-1,w489),(13,w521)]),(5,[(1,w372),(-8,w381),(-8,w434),(-9,w489),(60,w521)]),(6,D781vu6),(7,D781vu7),(8,D781vu8)]
lemma D781Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [1,5,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [1,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,5,6,8,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D781 : detFuel 8 M [1,5,6,8,9,10,11,12] 5 = D781v :=
  Eq.trans (layerStep 7 [1,5,6,8,9,10,11,12] 5)
    (Eq.trans (D781Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D492) (addE (negE (mulE (Entry.diag 3) D766)) (addE (mulE (Entry.off w245) D768) (addE (negE (mulE (Entry.off w393) D778)) (addE (mulE (Entry.off w366) D780) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D792v : UPoly := [(5,[(1,w403),(1,w448)]),(6,[(-1,w374),(-1,w382),(-1,w397),(6,w403),(-1,w435),(6,w448)]),(7,[(-5,w374),(-3,w382),(-4,w397),(11,w403),(1,w429),(-3,w435),(1,w443),(10,w448)]),(8,[(-5,w374),(-2,w382),(-3,w397),(6,w403),(1,w429),(-1,w435),(1,w443),(4,w448)])]
lemma D792Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,4,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [1,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [1,4,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [1,4,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,4,6,8,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D792 : detFuel 8 M [1,4,6,8,9,10,11,12] 5 = D792v :=
  Eq.trans (layerStep 7 [1,4,6,8,9,10,11,12] 5)
    (Eq.trans (D792Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D519) (addE (negE (mulE (Entry.off w630) D766)) (addE (mulE (Entry.off w245) D783) (addE (negE (mulE (Entry.off w393) D789)) (addE (mulE (Entry.off w366) D791) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D797v : UPoly := [(4,[(1,w521)]),(5,[(-1,w381),(-1,w434),(-1,w489),(10,w521)]),(6,[(1,w372),(-6,w381),(-6,w434),(-6,w489),(32,w521)]),(7,[(4,w372),(-11,w381),(-1,w427),(-10,w434),(-1,w481),(-9,w489),(1,w515),(37,w521),(1,w524)]),(8,[(3,w372),(-6,w381),(-1,w427),(-4,w434),(-1,w481),(-4,w489),(1,w515),(13,w521),(1,w524)])]
lemma D797Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,4,5,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [1,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [1,4,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,4,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,4,5,6,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D797 : detFuel 8 M [1,4,5,6,9,10,11,12] 5 = D797v :=
  Eq.trans (layerStep 7 [1,4,5,6,9,10,11,12] 5)
    (Eq.trans (D797Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D532) (addE (negE (mulE (Entry.off w630) D778)) (addE (mulE (Entry.diag 3) D789) (addE (negE (mulE (Entry.off w245) D794)) (addE (mulE (Entry.off w366) D796) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D814vu7 : LPoly := [(1,w293),(4,w301),(23,w309),(1,w323),(4,w332),(23,w340),(20,w354),(339,w366),(20,w378),(23,w392),(4,w400),(1,w409),(23,w423),(4,w431),(1,w439)]
def D814vu8 : LPoly := [(1,w288),(1,w293),(2,w301),(6,w309),(1,w323),(3,w332),(5,w340),(6,w354),(48,w366),(6,w378),(5,w392),(3,w400),(1,w409),(6,w423),(2,w431),(1,w439),(1,w444)]
def D814v : UPoly := [(1,[(1,w366)]),(2,[(18,w366)]),(3,[(127,w366)]),(4,[(1,w309),(1,w340),(1,w354),(448,w366),(1,w378),(1,w392),(1,w423)]),(5,[(9,w309),(9,w340),(8,w354),(833,w366),(8,w378),(9,w392),(9,w423)]),(6,[(1,w301),(25,w309),(1,w332),(25,w340),(21,w354),(789,w366),(21,w378),(25,w392),(1,w400),(25,w423),(1,w431)]),(7,D814vu7),(8,D814vu8)]
lemma D814Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [6,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [1,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,6,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D814 : detFuel 8 M [1,6,7,8,9,10,11,12] 5 = D814v :=
  Eq.trans (layerStep 7 [1,6,7,8,9,10,11,12] 5)
    (Eq.trans (D814Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D84) (addE (negE (mulE (Entry.off w245) D688)) (addE (negE (mulE (Entry.off w393) D811)) (addE (mulE (Entry.off w366) D813) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D817v : UPoly := [(2,[(1,w366)]),(3,[(15,w366)]),(4,[(84,w366)]),(5,[(1,w309),(1,w354),(221,w366),(1,w378),(1,w423)]),(6,[(6,w309),(5,w354),(282,w366),(5,w378),(6,w423)]),(7,[(1,w301),(9,w309),(7,w354),(162,w366),(7,w378),(9,w423),(1,w431)]),(8,[(1,w301),(4,w309),(3,w354),(31,w366),(3,w378),(4,w423),(1,w431)])]
lemma D817Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,4,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w630) (D [1,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [1,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,4,6,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D817 : detFuel 8 M [1,4,6,7,9,10,11,12] 5 = D817v :=
  Eq.trans (layerStep 7 [1,4,6,7,9,10,11,12] 5)
    (Eq.trans (D817Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D223) (addE (negE (mulE (Entry.off w630) D811)) (addE (mulE (Entry.off w245) D736) (addE (mulE (Entry.off w366) D816) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D842v : UPoly := [(2,[(1,w306)]),(3,[(14,w306)]),(4,[(72,w306),(1,w361)]),(5,[(1,w291),(1,w299),(168,w306),(1,w314),(1,w321),(9,w361)]),(6,[(5,w291),(5,w299),(178,w306),(5,w314),(5,w321),(25,w361),(1,w376)]),(7,[(1,w286),(5,w291),(6,w299),(77,w306),(6,w314),(5,w321),(1,w326),(1,w337),(23,w361),(4,w376),(1,w389)]),(8,[(1,w286),(1,w291),(2,w299),(9,w306),(2,w314),(1,w321),(1,w326),(1,w337),(6,w361),(2,w376),(1,w389),(1,w398)])]
lemma D842Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [1,3,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,3,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D842 : detFuel 8 M [1,3,7,8,9,10,11,12] 5 = D842v :=
  Eq.trans (layerStep 7 [1,3,7,8,9,10,11,12] 5)
    (Eq.trans (D842Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D288) (addE (negE (mulE (Entry.off w393) D835)) (addE (mulE (Entry.off w366) D841) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D849v : UPoly := [(3,[(-1,w306)]),(4,[(-11,w306)]),(5,[(-41,w306),(-1,w361)]),(6,[(-1,w299),(-62,w306),(-1,w314),(-6,w361)]),(7,[(-2,w299),(-37,w306),(-2,w314),(-9,w361),(-1,w376)]),(8,[(-1,w299),(-6,w306),(-1,w314),(-4,w361),(-1,w376)])]
lemma D849Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,4,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w630) (D [1,3,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,3,4,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D849 : detFuel 8 M [1,3,4,7,9,10,11,12] 5 = D849v :=
  Eq.trans (layerStep 7 [1,3,4,7,9,10,11,12] 5)
    (Eq.trans (D849Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D336) (addE (mulE (Entry.off w630) D835) (addE (mulE (Entry.off w366) D848) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D861v : UPoly := [(2,[(-1,w366)]),(3,[(-15,w366)]),(4,[(-1,w309),(-84,w366)]),(5,[(-9,w309),(-1,w340),(-1,w354),(-220,w366),(-1,w378),(-1,w392)]),(6,[(-1,w301),(-25,w309),(-6,w340),(-5,w354),(-276,w366),(-5,w378),(-6,w392)]),(7,[(-1,w293),(-4,w301),(-23,w309),(-1,w323),(-1,w332),(-9,w340),(-6,w354),(-153,w366),(-6,w378),(-9,w392),(-1,w400)]),(8,[(-1,w288),(-1,w293),(-2,w301),(-6,w309),(-1,w323),(-1,w332),(-3,w340),(-2,w354),(-29,w366),(-2,w378),(-3,w392),(-1,w400)])]
lemma D861Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,6,8,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w245) (D [1,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [1,3,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,3,6,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D861 : detFuel 8 M [1,3,6,8,9,10,11,12] 5 = D861v :=
  Eq.trans (layerStep 7 [1,3,6,8,9,10,11,12] 5)
    (Eq.trans (D861Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D361) (addE (mulE (Entry.off w245) D852) (addE (negE (mulE (Entry.off w393) D858)) (addE (mulE (Entry.off w366) D860) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D866v : UPoly := [(3,[(1,w366)]),(4,[(12,w366)]),(5,[(1,w309),(50,w366)]),(6,[(6,w309),(1,w354),(89,w366),(1,w378)]),(7,[(1,w301),(9,w309),(2,w354),(68,w366),(2,w378)]),(8,[(1,w301),(4,w309),(1,w354),(18,w366),(1,w378)])]
lemma D866Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,4,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,6,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w630) (D [1,3,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,3,4,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D866 : detFuel 8 M [1,3,4,6,9,10,11,12] 5 = D866v :=
  Eq.trans (layerStep 7 [1,3,4,6,9,10,11,12] 5)
    (Eq.trans (D866Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D384) (addE (mulE (Entry.off w630) D858) (addE (negE (mulE (Entry.off w245) D863)) (addE (mulE (Entry.off w366) D865) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D871vu6 : LPoly := [(1,w312),(1,w316),(1,w325),(-6,w328),(-1,w369),(6,w380),(-1,w394),(-22,w402),(-1,w488),(-25,w501),(1,w594),(-6,w597),(-1,w619),(-1,w631),(-21,w639),(1,w694),(1,w701),(118,w707),(1,w709),(1,w714)]
def D871vu7 : LPoly := [(5,w312),(4,w316),(3,w325),(-11,w328),(-4,w369),(10,w380),(-3,w394),(-24,w402),(-4,w488),(-1,w496),(-23,w501),(-1,w506),(-1,w583),(-1,w585),(3,w594),(-10,w597),(1,w613),(-3,w619),(-3,w631),(-20,w639),(4,w694),(4,w701),(92,w707),(4,w709),(4,w714)]
def D871vu8 : LPoly := [(5,w312),(3,w316),(2,w325),(-6,w328),(-2,w369),(3,w380),(-2,w394),(-8,w402),(-1,w480),(-2,w488),(-1,w496),(-6,w501),(-1,w506),(-1,w583),(-1,w585),(1,w594),(-4,w597),(-1,w619),(-1,w631),(-5,w639),(1,w690),(2,w694),(2,w701),(22,w707),(2,w709),(2,w714),(1,w716)]
def D871v : UPoly := [(3,[(1,w707)]),(4,[(-1,w402),(-1,w501),(-1,w639),(13,w707)]),(5,[(-1,w328),(1,w380),(-8,w402),(-9,w501),(-1,w597),(-8,w639),(60,w707)]),(6,D871vu6),(7,D871vu7),(8,D871vu8)]
lemma D871Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,4,5,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [3,5,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [3,4,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [3,4,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [3,4,5,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D871 : detFuel 8 M [3,4,5,8,9,10,11,12] 5 = D871v :=
  Eq.trans (layerStep 7 [3,4,5,8,9,10,11,12] 5)
    (Eq.trans (D871Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D363)) (addE (mulE (Entry.diag 3) D378) (addE (negE (mulE (Entry.off w393) D389)) (addE (mulE (Entry.off w366) D870) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D880vu7 : LPoly := [(1,w294),(1,w296),(-3,w310),(10,w315),(-1,w341),(3,w347),(3,w367),(20,w379),(-4,w472),(-4,w479),(-92,w487),(-4,w492),(-4,w500)]
def D880vu8 : LPoly := [(1,w294),(1,w296),(-1,w310),(4,w315),(1,w347),(1,w367),(5,w379),(-1,w468),(-2,w472),(-2,w479),(-22,w487),(-2,w492),(-2,w500),(-1,w505)]
def D880v : UPoly := [(3,[(-1,w487)]),(4,[(1,w379),(-13,w487)]),(5,[(1,w315),(8,w379),(-60,w487)]),(6,[(-1,w310),(6,w315),(1,w347),(1,w367),(21,w379),(-1,w472),(-1,w479),(-118,w487),(-1,w492),(-1,w500)]),(7,D880vu7),(8,D880vu8)]
lemma D880Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,8,9,10,11,12] 6)) (addUP (mulEntry (Entry.diag 3) (D [1,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [1,3,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,3,5,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D880 : detFuel 8 M [1,3,5,8,9,10,11,12] 5 = D880v :=
  Eq.trans (layerStep 7 [1,3,5,8,9,10,11,12] 5)
    (Eq.trans (D880Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D363) (addE (mulE (Entry.diag 3) D852) (addE (negE (mulE (Entry.off w393) D877)) (addE (mulE (Entry.off w366) D879) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D883v : UPoly := [(5,[(-1,w402)]),(6,[(-1,w328),(1,w380),(-6,w402)]),(7,[(1,w312),(1,w316),(1,w325),(-4,w328),(-1,w369),(3,w380),(-1,w394),(-10,w402)]),(8,[(2,w312),(1,w316),(1,w325),(-3,w328),(-1,w369),(1,w380),(-1,w394),(-4,w402)])]
lemma D883Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,4,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,8,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w630) (D [1,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [1,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,3,4,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D883 : detFuel 8 M [1,3,4,8,9,10,11,12] 5 = D883v :=
  Eq.trans (layerStep 7 [1,3,4,8,9,10,11,12] 5)
    (Eq.trans (D883Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D378) (addE (mulE (Entry.off w630) D852) (addE (negE (mulE (Entry.off w393) D863)) (addE (mulE (Entry.off w366) D882) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D886v : UPoly := [(4,[(1,w487)]),(5,[(-1,w379),(10,w487)]),(6,[(-1,w315),(-6,w379),(32,w487)]),(7,[(1,w310),(-4,w315),(-1,w367),(-10,w379),(1,w479),(37,w487),(1,w492)]),(8,[(1,w310),(-3,w315),(-1,w367),(-4,w379),(1,w479),(13,w487),(1,w492)])]
lemma D886Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,4,5,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,5,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w630) (D [1,3,5,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,3,4,5,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D886 : detFuel 8 M [1,3,4,5,9,10,11,12] 5 = D886v :=
  Eq.trans (layerStep 7 [1,3,4,5,9,10,11,12] 5)
    (Eq.trans (D886Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D389) (addE (mulE (Entry.off w630) D877) (addE (negE (mulE (Entry.diag 3) D863)) (addE (mulE (Entry.off w366) D885) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D892vu6 : LPoly := [(-1,w201),(-42,w205),(-1,w210),(-5,w214),(-5,w231),(-40,w284),(-4,w289),(15,w297),(-5,w303),(16,w329),(-5,w335),(-5,w350),(-7,w358)]
def D892vu7 : LPoly := [(-2,w201),(-20,w205),(-2,w210),(-5,w214),(-1,w220),(-5,w231),(-1,w237),(-1,w242),(-21,w284),(-5,w289),(9,w297),(-6,w303),(13,w329),(-7,w335),(-6,w350),(-13,w358)]
def D892vu8 : LPoly := [(-1,w201),(-2,w205),(-1,w210),(-1,w214),(-1,w220),(-1,w231),(-1,w237),(-1,w242),(-1,w250),(-2,w284),(-2,w289),(-2,w303),(3,w329),(-3,w335),(-2,w350),(-5,w358),(-1,w474)]
def D892v : UPoly := [(3,[(-1,w205),(-1,w284)]),(4,[(-10,w205),(-9,w284),(1,w297),(1,w329)]),(5,[(-33,w205),(-1,w214),(-1,w231),(-29,w284),(-1,w289),(7,w297),(-1,w303),(7,w329),(-1,w335),(-1,w350),(-1,w358)]),(6,D892vu6),(7,D892vu7),(8,D892vu8)]
lemma D892Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [3,5,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [3,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [3,5,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [3,5,6,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D892 : detFuel 8 M [3,5,6,7,9,10,11,12] 5 = D892v :=
  Eq.trans (layerStep 7 [3,5,6,7,9,10,11,12] 5)
    (Eq.trans (D892Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D554)) (addE (mulE (Entry.off w245) D312) (addE (mulE (Entry.off w366) D891) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D896vu6 : LPoly := [(5,w207),(4,w229),(116,w233),(4,w238),(19,w244),(1,w252),(5,w267),(-41,w330),(-4,w338),(16,w352),(-5,w363),(-5,w404),(1,w407),(1,w416),(1,w420)]
def D896vu7 : LPoly := [(1,w203),(5,w207),(1,w216),(4,w229),(40,w233),(4,w238),(14,w244),(3,w252),(5,w267),(1,w270),(1,w272),(-25,w330),(-5,w338),(13,w352),(-7,w363),(-7,w404),(2,w407),(3,w416),(4,w420)]
def D896vu8 : LPoly := [(1,w203),(1,w207),(1,w216),(1,w229),(3,w233),(1,w238),(2,w244),(1,w252),(1,w267),(1,w270),(1,w272),(1,w276),(-5,w330),(-2,w338),(2,w352),(-2,w363),(-3,w404),(1,w407),(2,w416),(3,w420)]
def D896v : UPoly := [(2,[(1,w233)]),(3,[(13,w233),(-1,w330)]),(4,[(61,w233),(1,w244),(-9,w330),(1,w352)]),(5,[(1,w207),(1,w229),(127,w233),(1,w238),(8,w244),(1,w267),(-29,w330),(-1,w338),(7,w352),(-1,w363),(-1,w404)]),(6,D896vu6),(7,D896vu7),(8,D896vu8)]
lemma D896Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,5,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [5,6,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [2,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [2,5,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [2,5,6,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D896 : detFuel 8 M [2,5,6,7,9,10,11,12] 5 = D896v :=
  Eq.trans (layerStep 7 [2,5,6,7,9,10,11,12] 5)
    (Eq.trans (D896Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D156) (addE (negE (mulE (Entry.diag 3) D573)) (addE (mulE (Entry.off w245) D451) (addE (mulE (Entry.off w366) D895) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D900vu8 : LPoly := [(-1,w201),(-2,w205),(-1,w210),(-1,w214),(-1,w220),(-1,w231),(-1,w237),(-1,w242),(-1,w250),(3,w329),(-1,w335),(-2,w350),(-3,w358)]
def D900v : UPoly := [(3,[(-1,w205)]),(4,[(-10,w205)]),(5,[(-33,w205),(-1,w214),(-1,w231),(1,w329)]),(6,[(-1,w201),(-42,w205),(-1,w210),(-5,w214),(-5,w231),(5,w329),(-1,w335),(-1,w350),(-1,w358)]),(7,[(-2,w201),(-20,w205),(-2,w210),(-5,w214),(-1,w220),(-5,w231),(-1,w237),(-1,w242),(7,w329),(-2,w335),(-3,w350),(-4,w358)]),(8,D900vu8)]
lemma D900Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,5,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,5,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.diag 3) (D [2,3,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [2,3,5,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D900 : detFuel 8 M [2,3,5,7,9,10,11,12] 5 = D900v :=
  Eq.trans (layerStep 7 [2,3,5,7,9,10,11,12] 5)
    (Eq.trans (D900Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D312) (addE (mulE (Entry.diag 3) D597) (addE (mulE (Entry.off w366) D899) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D904v : UPoly := [(3,[(1,w233)]),(4,[(10,w233),(-1,w330)]),(5,[(1,w207),(32,w233),(1,w244),(-7,w330),(1,w352)]),(6,[(5,w207),(1,w229),(37,w233),(1,w238),(5,w244),(-16,w330),(-1,w338),(5,w352),(-1,w363)]),(7,[(1,w203),(5,w207),(1,w216),(1,w229),(14,w233),(1,w238),(5,w244),(1,w252),(-14,w330),(-2,w338),(7,w352),(-3,w363)]),(8,[(1,w203),(1,w207),(1,w216),(1,w233),(1,w244),(-4,w330),(-1,w338),(2,w352),(-1,w363)])]
lemma D904Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [2,3,5,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [3,5,6,9,10,11,12] 6)) (addUP (mulEntry (Entry.diag 3) (D [2,3,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [2,3,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [2,3,5,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D904 : detFuel 8 M [2,3,5,6,9,10,11,12] 5 = D904v :=
  Eq.trans (layerStep 7 [2,3,5,6,9,10,11,12] 5)
    (Eq.trans (D904Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D373) (addE (mulE (Entry.diag 3) D620) (addE (negE (mulE (Entry.off w245) D636)) (addE (mulE (Entry.off w366) D903) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D909vu7 : LPoly := [(1,w287),(5,w292),(1,w308),(7,w331),(83,w339),(7,w346),(23,w364),(4,w377),(5,w408),(1,w413),(1,w421),(20,w467),(3,w471),(-6,w477),(3,w485),(4,w508),(-1,w510),(-1,w513),(-1,w517)]
def D909vu8 : LPoly := [(1,w287),(1,w292),(1,w308),(3,w331),(11,w339),(3,w346),(5,w364),(3,w377),(1,w408),(1,w413),(1,w421),(1,w430),(5,w467),(2,w471),(-1,w477),(2,w485),(3,w508),(-1,w510),(-1,w513),(-2,w517)]
def D909v : UPoly := [(2,[(1,w339)]),(3,[(14,w339)]),(4,[(72,w339),(1,w364),(1,w467)]),(5,[(1,w292),(1,w331),(169,w339),(1,w346),(9,w364),(1,w408),(8,w467),(-1,w477)]),(6,[(5,w292),(5,w331),(183,w339),(5,w346),(25,w364),(1,w377),(5,w408),(21,w467),(1,w471),(-5,w477),(1,w485),(1,w508)]),(7,D909vu7),(8,D909vu8)]
lemma D909Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,5,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [1,5,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,5,6,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D909 : detFuel 8 M [1,5,6,7,9,10,11,12] 5 = D909v :=
  Eq.trans (layerStep 7 [1,5,6,7,9,10,11,12] 5)
    (Eq.trans (D909Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D156) (addE (negE (mulE (Entry.diag 3) D811)) (addE (mulE (Entry.off w245) D712) (addE (mulE (Entry.off w366) D908) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D913vu8 : LPoly := [(-1,w285),(-2,w290),(-1,w295),(-1,w304),(-1,w313),(-1,w336),(-1,w345),(-1,w359),(-1,w375),(-3,w466),(1,w470),(1,w475),(2,w483)]
def D913v : UPoly := [(3,[(-1,w290)]),(4,[(-10,w290)]),(5,[(-33,w290),(-1,w304),(-1,w336)]),(6,[(-1,w285),(-42,w290),(-1,w295),(-5,w304),(-5,w336),(-1,w466)]),(7,[(-2,w285),(-20,w290),(-2,w295),(-5,w304),(-1,w313),(-5,w336),(-1,w345),(-1,w359),(-4,w466),(1,w470),(1,w475),(1,w483)]),(8,D913vu8)]
lemma D913Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,5,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.diag 3) (D [1,3,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,3,5,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D913 : detFuel 8 M [1,3,5,7,9,10,11,12] 5 = D913v :=
  Eq.trans (layerStep 7 [1,3,5,7,9,10,11,12] 5)
    (Eq.trans (D913Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D312) (addE (mulE (Entry.diag 3) D835) (addE (mulE (Entry.off w366) D912) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D917v : UPoly := [(3,[(1,w339)]),(4,[(11,w339)]),(5,[(1,w292),(41,w339),(1,w364),(1,w467)]),(6,[(5,w292),(1,w331),(62,w339),(1,w346),(6,w364),(6,w467),(-1,w477)]),(7,[(1,w287),(5,w292),(1,w308),(2,w331),(37,w339),(2,w346),(9,w364),(1,w377),(10,w467),(1,w471),(-3,w477),(1,w485)]),(8,[(1,w287),(1,w292),(1,w308),(1,w331),(7,w339),(1,w346),(3,w364),(1,w377),(4,w467),(1,w471),(-1,w477),(1,w485)])]
lemma D917Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,5,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,6,9,10,11,12] 6)) (addUP (mulEntry (Entry.diag 3) (D [1,3,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,3,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,3,5,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D917 : detFuel 8 M [1,3,5,6,9,10,11,12] 5 = D917v :=
  Eq.trans (layerStep 7 [1,3,5,6,9,10,11,12] 5)
    (Eq.trans (D917Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D373) (addE (mulE (Entry.diag 3) D858) (addE (negE (mulE (Entry.off w245) D877)) (addE (mulE (Entry.off w366) D916) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D943v : UPoly := [(2,[(1,w366)]),(3,[(15,w366)]),(4,[(85,w366)]),(5,[(1,w340),(1,w354),(228,w366),(1,w378),(1,w392)]),(6,[(6,w340),(6,w354),(296,w366),(6,w378),(6,w392)]),(7,[(1,w332),(9,w340),(10,w354),(169,w366),(10,w378),(9,w392),(1,w400)]),(8,[(2,w332),(3,w340),(4,w354),(31,w366),(4,w378),(3,w392),(2,w400)])]
lemma D943Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,7,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [1,2,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,7,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D943 : detFuel 8 M [1,2,7,8,9,10,11,12] 5 = D943v :=
  Eq.trans (layerStep 7 [1,2,7,8,9,10,11,12] 5)
    (Eq.trans (D943Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D427) (addE (negE (mulE (Entry.off w245) D688)) (addE (negE (mulE (Entry.off w393) D936)) (addE (mulE (Entry.off w366) D942) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D950v : UPoly := [(3,[(-1,w339)]),(4,[(-11,w339)]),(5,[(-42,w339),(-1,w364)]),(6,[(-1,w331),(-67,w339),(-1,w346),(-6,w364)]),(7,[(-3,w331),(-43,w339),(-3,w346),(-9,w364),(-1,w377)]),(8,[(-2,w331),(-8,w339),(-2,w346),(-3,w364),(-2,w377)])]
lemma D950Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,5,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,5,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [1,2,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,2,5,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D950 : detFuel 8 M [1,2,5,7,9,10,11,12] 5 = D950v :=
  Eq.trans (layerStep 7 [1,2,5,7,9,10,11,12] 5)
    (Eq.trans (D950Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D451) (addE (negE (mulE (Entry.off w245) D712)) (addE (mulE (Entry.diag 3) D936) (addE (mulE (Entry.off w366) D949) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D962v : UPoly := [(3,[(1,w426)]),(4,[(-1,w371),(13,w426)]),(5,[(-9,w371),(60,w426)]),(6,[(-1,w356),(-25,w371),(1,w411),(1,w418),(118,w426),(1,w433),(1,w441)]),(7,[(-1,w343),(-4,w356),(-23,w371),(-1,w395),(4,w411),(4,w418),(92,w426),(4,w433),(4,w441)]),(8,[(-1,w334),(-1,w343),(-2,w356),(-6,w371),(-1,w395),(1,w406),(2,w411),(2,w418),(22,w426),(2,w433),(2,w441),(1,w446)])]
lemma D962Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,6,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [1,2,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [1,2,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,6,8,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D962 : detFuel 8 M [1,2,6,8,9,10,11,12] 5 = D962v :=
  Eq.trans (layerStep 7 [1,2,6,8,9,10,11,12] 5)
    (Eq.trans (D962Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D502) (addE (negE (mulE (Entry.off w245) D766)) (addE (mulE (Entry.off w245) D953) (addE (negE (mulE (Entry.off w393) D959)) (addE (mulE (Entry.off w366) D961) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D967v : UPoly := [(4,[(-1,w410)]),(5,[(1,w342),(-9,w410)]),(6,[(5,w342),(-25,w410),(-1,w425)]),(7,[(1,w333),(5,w342),(1,w370),(-1,w405),(-23,w410),(-1,w414),(-4,w425)]),(8,[(1,w333),(1,w342),(1,w370),(-1,w405),(-6,w410),(-1,w414),(-2,w425),(-1,w432)])]
lemma D967Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,5,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,5,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [1,2,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,2,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,5,6,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D967 : detFuel 8 M [1,2,5,6,9,10,11,12] 5 = D967v :=
  Eq.trans (layerStep 7 [1,2,5,6,9,10,11,12] 5)
    (Eq.trans (D967Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D514) (addE (negE (mulE (Entry.off w245) D778)) (addE (mulE (Entry.diag 3) D959) (addE (negE (mulE (Entry.off w245) D964)) (addE (mulE (Entry.off w366) D966) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D972v : UPoly := [(4,[(1,w284)]),(5,[(7,w284),(-1,w297),(-1,w329)]),(6,[(15,w284),(1,w289),(-4,w297),(1,w303),(-5,w329),(1,w335),(1,w350),(1,w358)]),(7,[(10,w284),(2,w289),(-3,w297),(2,w303),(-7,w329),(3,w335),(2,w350),(4,w358)]),(8,[(1,w284),(1,w289),(1,w303),(-3,w329),(2,w335),(1,w350),(3,w358)])]
lemma D972Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,3,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,6,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w245) (D [1,3,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,3,6,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D972 : detFuel 8 M [1,3,6,7,9,10,11,12] 5 = D972v :=
  Eq.trans (layerStep 7 [1,3,6,7,9,10,11,12] 5)
    (Eq.trans (D972Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D554) (addE (mulE (Entry.off w245) D835) (addE (mulE (Entry.off w366) D971) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D976v : UPoly := [(4,[(1,w330)]),(5,[(8,w330),(-1,w352)]),(6,[(21,w330),(1,w338),(-5,w352),(1,w363),(1,w404)]),(7,[(20,w330),(3,w338),(-6,w352),(3,w363),(4,w404),(-1,w407),(-1,w416),(-1,w420)]),(8,[(5,w330),(2,w338),(-1,w352),(2,w363),(3,w404),(-1,w407),(-1,w416),(-2,w420)])]
lemma D976Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,6,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [1,2,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,2,6,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D976 : detFuel 8 M [1,2,6,7,9,10,11,12] 5 = D976v :=
  Eq.trans (layerStep 7 [1,2,6,7,9,10,11,12] 5)
    (Eq.trans (D976Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D573) (addE (negE (mulE (Entry.off w245) D811)) (addE (mulE (Entry.off w245) D936) (addE (mulE (Entry.off w366) D975) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D984v : UPoly := [(6,[(1,w329)]),(7,[(4,w329),(-1,w335),(-1,w350),(-1,w358)]),(8,[(3,w329),(-1,w335),(-1,w350),(-2,w358)])]
lemma D984Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,3,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,3,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D984 : detFuel 8 M [1,2,3,7,9,10,11,12] 5 = D984v :=
  Eq.trans (layerStep 7 [1,2,3,7,9,10,11,12] 5)
    (Eq.trans (D984Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D597) (addE (negE (mulE (Entry.off w245) D835)) (addE (mulE (Entry.off w366) D983) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D990v : UPoly := [(5,[(-1,w330)]),(6,[(-6,w330),(1,w352)]),(7,[(-10,w330),(-1,w338),(3,w352),(-1,w363)]),(8,[(-4,w330),(-1,w338),(1,w352),(-1,w363)])]
lemma D990Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,3,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,3,6,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w245) (D [1,2,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D990 : detFuel 8 M [1,2,3,6,9,10,11,12] 5 = D990v :=
  Eq.trans (layerStep 7 [1,2,3,6,9,10,11,12] 5)
    (Eq.trans (D990Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D620) (addE (negE (mulE (Entry.off w245) D858)) (addE (negE (mulE (Entry.off w245) D987)) (addE (mulE (Entry.off w366) D989) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D995v : UPoly := [(3,[(1,w366)]),(4,[(13,w366)]),(5,[(60,w366)]),(6,[(1,w340),(1,w354),(118,w366),(1,w378),(1,w392)]),(7,[(4,w340),(4,w354),(92,w366),(4,w378),(4,w392)]),(8,[(1,w332),(2,w340),(2,w354),(22,w366),(2,w378),(2,w392),(1,w400)])]
lemma D995Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,3,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,3,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [1,2,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D995 : detFuel 8 M [1,2,3,8,9,10,11,12] 5 = D995v :=
  Eq.trans (layerStep 7 [1,2,3,8,9,10,11,12] 5)
    (Eq.trans (D995Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D614) (addE (negE (mulE (Entry.off w245) D852)) (addE (negE (mulE (Entry.off w393) D987)) (addE (mulE (Entry.off w366) D994) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D998v : UPoly := [(4,[(1,w339)]),(5,[(9,w339)]),(6,[(25,w339),(1,w364)]),(7,[(1,w331),(23,w339),(1,w346),(4,w364)]),(8,[(1,w331),(6,w339),(1,w346),(2,w364),(1,w377)])]
lemma D998Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,3,5,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,5,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,3,5,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,2,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,5,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D998 : detFuel 8 M [1,2,3,5,9,10,11,12] 5 = D998v :=
  Eq.trans (layerStep 7 [1,2,3,5,9,10,11,12] 5)
    (Eq.trans (D998Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D636) (addE (negE (mulE (Entry.off w245) D877)) (addE (negE (mulE (Entry.diag 3) D987)) (addE (mulE (Entry.off w366) D997) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1008v : UPoly := [(3,[(-1,w366)]),(4,[(-12,w366)]),(5,[(-51,w366)]),(6,[(-1,w354),(-94,w366),(-1,w378)]),(7,[(-3,w354),(-74,w366),(-3,w378)]),(8,[(-2,w354),(-19,w366),(-2,w378)])]
lemma D1008Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,4,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,4,7,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,4,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w630) (D [1,2,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [1,2,4,7,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1008 : detFuel 8 M [1,2,4,7,9,10,11,12] 5 = D1008v :=
  Eq.trans (layerStep 7 [1,2,4,7,9,10,11,12] 5)
    (Eq.trans (D1008Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D475) (addE (negE (mulE (Entry.off w245) D736)) (addE (mulE (Entry.off w630) D936) (addE (mulE (Entry.off w366) D1007) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1014v : UPoly := [(4,[(-1,w426)]),(5,[(1,w371),(-10,w426)]),(6,[(6,w371),(-32,w426)]),(7,[(1,w356),(9,w371),(-1,w418),(-37,w426),(-1,w433)]),(8,[(1,w356),(4,w371),(-1,w418),(-13,w426),(-1,w433)])]
lemma D1014Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,4,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,4,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,4,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w630) (D [1,2,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,2,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,4,6,10,11,12] 6)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1014 : detFuel 8 M [1,2,4,6,9,10,11,12] 5 = D1014v :=
  Eq.trans (layerStep 7 [1,2,4,6,9,10,11,12] 5)
    (Eq.trans (D1014Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D527) (addE (negE (mulE (Entry.off w245) D789)) (addE (mulE (Entry.off w630) D959) (addE (negE (mulE (Entry.off w245) D1011)) (addE (mulE (Entry.off w366) D1013) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D1019v : UPoly := [(4,[(1,w366)]),(5,[(10,w366)]),(6,[(32,w366)]),(7,[(1,w354),(37,w366),(1,w378)]),(8,[(1,w354),(13,w366),(1,w378)])]
lemma D1019Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [1,2,3,4,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,4,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [1,3,4,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w630) (D [1,2,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,4,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1019 : detFuel 8 M [1,2,3,4,9,10,11,12] 5 = D1019v :=
  Eq.trans (layerStep 7 [1,2,3,4,9,10,11,12] 5)
    (Eq.trans (D1019Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w366) D625) (addE (negE (mulE (Entry.off w245) D863)) (addE (negE (mulE (Entry.off w630) D987)) (addE (mulE (Entry.off w366) D1018) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1087Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,5,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [0,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [0,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,5,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1087 : detFuel 8 M [0,5,7,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,5,7,8,9,10,11,12] 5)
    (Eq.trans (D1087Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D1056)) (addE (negE (mulE (Entry.off w393) D1080)) (addE (mulE (Entry.off w366) D1086) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1111Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,4,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [0,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [0,4,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,4,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1111 : detFuel 8 M [0,4,7,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,4,7,8,9,10,11,12] 5)
    (Eq.trans (D1111Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D1056)) (addE (negE (mulE (Entry.off w393) D1104)) (addE (mulE (Entry.off w366) D1110) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1118Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,4,5,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [0,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [0,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,4,5,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1118 : detFuel 8 M [0,4,5,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,4,5,7,9,10,11,12] 5)
    (Eq.trans (D1118Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D1080)) (addE (mulE (Entry.diag 3) D1104) (addE (mulE (Entry.off w366) D1117) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1144Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,5,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [0,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [0,5,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [0,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,5,6,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1144 : detFuel 8 M [0,5,6,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,5,6,8,9,10,11,12] 5)
    (Eq.trans (D1144Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D1129)) (addE (mulE (Entry.off w245) D1131) (addE (negE (mulE (Entry.off w393) D1141)) (addE (mulE (Entry.off w366) D1143) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1155Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,4,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [0,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [0,4,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [0,4,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,4,6,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1155 : detFuel 8 M [0,4,6,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,4,6,8,9,10,11,12] 5)
    (Eq.trans (D1155Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D1129)) (addE (mulE (Entry.off w245) D1146) (addE (negE (mulE (Entry.off w393) D1152)) (addE (mulE (Entry.off w366) D1154) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1160Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,4,5,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [0,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [0,4,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [0,4,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,4,5,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1160 : detFuel 8 M [0,4,5,6,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,4,5,6,9,10,11,12] 5)
    (Eq.trans (D1160Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D1141)) (addE (mulE (Entry.diag 3) D1152) (addE (negE (mulE (Entry.off w245) D1157)) (addE (mulE (Entry.off w366) D1159) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1177Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [0,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,6,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1177 : detFuel 8 M [0,6,7,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,6,7,8,9,10,11,12] 5)
    (Eq.trans (D1177Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1056)) (addE (negE (mulE (Entry.off w393) D1174)) (addE (mulE (Entry.off w366) D1176) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1180Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,4,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w630) (D [0,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [0,4,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,4,6,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1180 : detFuel 8 M [0,4,6,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,4,6,7,9,10,11,12] 5)
    (Eq.trans (D1180Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w630) D1174)) (addE (mulE (Entry.off w245) D1104) (addE (mulE (Entry.off w366) D1179) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1205Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w393) (D [0,3,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,3,7,8,10,11,12] 6)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1205 : detFuel 8 M [0,3,7,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,7,8,9,10,11,12] 5)
    (Eq.trans (D1205Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w393) D1198)) (addE (mulE (Entry.off w366) D1204) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
lemma D1212Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,4,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w630) (D [0,3,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,3,4,7,10,11,12] 6)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1212 : detFuel 8 M [0,3,4,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,4,7,9,10,11,12] 5)
    (Eq.trans (D1212Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w630) D1198) (addE (mulE (Entry.off w366) D1211) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
lemma D1224Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [0,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [0,3,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,3,6,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1224 : detFuel 8 M [0,3,6,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,6,8,9,10,11,12] 5)
    (Eq.trans (D1224Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D1215) (addE (negE (mulE (Entry.off w393) D1221)) (addE (mulE (Entry.off w366) D1223) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1229Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,4,6,9,10,11,12] =
      addUP (mulEntry (Entry.off w630) (D [0,3,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [0,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,3,4,6,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1229 : detFuel 8 M [0,3,4,6,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,4,6,9,10,11,12] 5)
    (Eq.trans (D1229Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w630) D1221) (addE (negE (mulE (Entry.off w245) D1226)) (addE (mulE (Entry.off w366) D1228) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1240Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [0,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [0,3,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,3,5,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1240 : detFuel 8 M [0,3,5,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,5,8,9,10,11,12] 5)
    (Eq.trans (D1240Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D1215) (addE (negE (mulE (Entry.off w393) D1237)) (addE (mulE (Entry.off w366) D1239) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1243Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,4,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w630) (D [0,3,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [0,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,3,4,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1243 : detFuel 8 M [0,3,4,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,4,8,9,10,11,12] 5)
    (Eq.trans (D1243Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w630) D1215) (addE (negE (mulE (Entry.off w393) D1226)) (addE (mulE (Entry.off w366) D1242) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1246Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,4,5,9,10,11,12] =
      addUP (mulEntry (Entry.off w630) (D [0,3,5,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (D [0,3,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,3,4,5,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1246 : detFuel 8 M [0,3,4,5,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,4,5,9,10,11,12] 5)
    (Eq.trans (D1246Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w630) D1237) (addE (negE (mulE (Entry.diag 3) D1226)) (addE (mulE (Entry.off w366) D1245) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1252Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,5,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [0,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [0,5,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,5,6,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1252 : detFuel 8 M [0,5,6,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,5,6,7,9,10,11,12] 5)
    (Eq.trans (D1252Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D1174)) (addE (mulE (Entry.off w245) D1080) (addE (mulE (Entry.off w366) D1251) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1256Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,5,7,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [0,3,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,3,5,7,10,11,12] 6)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1256 : detFuel 8 M [0,3,5,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,5,7,9,10,11,12] 5)
    (Eq.trans (D1256Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D1198) (addE (mulE (Entry.off w366) D1255) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
lemma D1260Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,5,6,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [0,3,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [0,3,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,3,5,6,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1260 : detFuel 8 M [0,3,5,6,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,5,6,9,10,11,12] 5)
    (Eq.trans (D1260Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D1221) (addE (negE (mulE (Entry.off w245) D1237)) (addE (mulE (Entry.off w366) D1259) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1286Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,7,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [0,2,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,7,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1286 : detFuel 8 M [0,2,7,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,7,8,9,10,11,12] 5)
    (Eq.trans (D1286Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1056)) (addE (negE (mulE (Entry.off w393) D1279)) (addE (mulE (Entry.off w366) D1285) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1293Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,5,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [0,2,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,2,5,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1293 : detFuel 8 M [0,2,5,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,5,7,9,10,11,12] 5)
    (Eq.trans (D1293Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1080)) (addE (mulE (Entry.diag 3) D1279) (addE (mulE (Entry.off w366) D1292) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1305Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [0,2,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [0,2,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,6,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1305 : detFuel 8 M [0,2,6,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,6,8,9,10,11,12] 5)
    (Eq.trans (D1305Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1129)) (addE (mulE (Entry.off w245) D1296) (addE (negE (mulE (Entry.off w393) D1302)) (addE (mulE (Entry.off w366) D1304) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1310Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,5,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [0,2,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [0,2,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,5,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1310 : detFuel 8 M [0,2,5,6,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,5,6,9,10,11,12] 5)
    (Eq.trans (D1310Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1141)) (addE (mulE (Entry.diag 3) D1302) (addE (negE (mulE (Entry.off w245) D1307)) (addE (mulE (Entry.off w366) D1309) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1315Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,3,6,7,9,10,11,12] =
      addUP (mulEntry (Entry.off w245) (D [0,3,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,3,6,7,10,11,12] 6)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1315 : detFuel 8 M [0,3,6,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,3,6,7,9,10,11,12] 5)
    (Eq.trans (D1315Expand (detFuel 7 M))
      (Eq.trans (addE (mulE (Entry.off w245) D1198) (addE (mulE (Entry.off w366) D1314) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
lemma D1319Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [0,2,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,2,6,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1319 : detFuel 8 M [0,2,6,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,6,7,9,10,11,12] 5)
    (Eq.trans (D1319Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1174)) (addE (mulE (Entry.off w245) D1279) (addE (mulE (Entry.off w366) D1318) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1327Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,3,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,3,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,7,10,11,12] 6)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1327 : detFuel 8 M [0,2,3,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,3,7,9,10,11,12] 5)
    (Eq.trans (D1327Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1198)) (addE (mulE (Entry.off w366) D1326) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
lemma D1333Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,3,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,3,6,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w245) (D [0,2,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,6,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1333 : detFuel 8 M [0,2,3,6,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,3,6,9,10,11,12] 5)
    (Eq.trans (D1333Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1221)) (addE (negE (mulE (Entry.off w245) D1330)) (addE (mulE (Entry.off w366) D1332) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1338Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,3,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,3,8,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w393) (D [0,2,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,8,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1338 : detFuel 8 M [0,2,3,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,3,8,9,10,11,12] 5)
    (Eq.trans (D1338Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1215)) (addE (negE (mulE (Entry.off w393) D1330)) (addE (mulE (Entry.off w366) D1337) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1341Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,3,5,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,3,5,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.diag 3) (D [0,2,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,5,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1341 : detFuel 8 M [0,2,3,5,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,3,5,9,10,11,12] 5)
    (Eq.trans (D1341Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1237)) (addE (negE (mulE (Entry.diag 3) D1330)) (addE (mulE (Entry.off w366) D1340) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1351Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,4,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,4,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w630) (D [0,2,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,2,4,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1351 : detFuel 8 M [0,2,4,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,4,7,9,10,11,12] 5)
    (Eq.trans (D1351Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1104)) (addE (mulE (Entry.off w630) D1279) (addE (mulE (Entry.off w366) D1350) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1357Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,4,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,4,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w630) (D [0,2,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [0,2,4,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,4,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1357 : detFuel 8 M [0,2,4,6,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,4,6,9,10,11,12] 5)
    (Eq.trans (D1357Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1152)) (addE (mulE (Entry.off w630) D1302) (addE (negE (mulE (Entry.off w245) D1354)) (addE (mulE (Entry.off w366) D1356) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1362Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,2,3,4,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w245) (D [0,3,4,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w630) (D [0,2,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,4,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1362 : detFuel 8 M [0,2,3,4,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,2,3,4,9,10,11,12] 5)
    (Eq.trans (D1362Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w245) D1226)) (addE (negE (mulE (Entry.off w630) D1330)) (addE (mulE (Entry.off w366) D1361) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1390 : detFuel 8 M [0,1,7,8,9,10,11,12] 5 = [] := by decide +kernel
lemma D1397Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,1,5,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,5,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [0,1,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,1,5,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1397 : detFuel 8 M [0,1,5,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,1,5,7,9,10,11,12] 5)
    (Eq.trans (D1397Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1080)) (addE (mulE (Entry.diag 3) D1383) (addE (mulE (Entry.off w366) D1396) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
lemma D1409Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,1,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,6,8,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [0,1,8,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w393) (D [0,1,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,1,6,8,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1409 : detFuel 8 M [0,1,6,8,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,1,6,8,9,10,11,12] 5)
    (Eq.trans (D1409Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1129)) (addE (mulE (Entry.off w245) D1400) (addE (negE (mulE (Entry.off w393) D1406)) (addE (mulE (Entry.off w366) D1408) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1414Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,1,5,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,5,6,9,10,11,12] 6))) (addUP (mulEntry (Entry.diag 3) (D [0,1,6,9,10,11,12] 6)) (addUP (negUP (mulEntry (Entry.off w245) (D [0,1,5,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,1,5,6,10,11,12] 6)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1414 : detFuel 8 M [0,1,5,6,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,1,5,6,9,10,11,12] 5)
    (Eq.trans (D1414Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1141)) (addE (mulE (Entry.diag 3) D1406) (addE (negE (mulE (Entry.off w245) D1411)) (addE (mulE (Entry.off w366) D1413) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1419Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,1,6,7,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,6,7,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w245) (D [0,1,7,9,10,11,12] 6)) (addUP (mulEntry (Entry.off w366) (D [0,1,6,7,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1419 : detFuel 8 M [0,1,6,7,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,1,6,7,9,10,11,12] 5)
    (Eq.trans (D1419Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1174)) (addE (mulE (Entry.off w245) D1383) (addE (mulE (Entry.off w366) D1418) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1427 : detFuel 8 M [0,1,3,7,9,10,11,12] 5 = [] := by decide +kernel
lemma D1433Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,1,3,6,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,3,6,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.off w245) (D [0,1,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,1,3,6,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1433 : detFuel 8 M [0,1,3,6,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,1,3,6,9,10,11,12] 5)
    (Eq.trans (D1433Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1221)) (addE (negE (mulE (Entry.off w245) D1430)) (addE (mulE (Entry.off w366) D1432) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1438 : detFuel 8 M [0,1,3,8,9,10,11,12] 5 = [] := by decide +kernel
lemma D1441Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 5 [] [0,1,3,5,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,3,5,9,10,11,12] 6))) (addUP (negUP (mulEntry (Entry.diag 3) (D [0,1,3,9,10,11,12] 6))) (addUP (mulEntry (Entry.off w366) (D [0,1,3,5,10,11,12] 6)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1441 : detFuel 8 M [0,1,3,5,9,10,11,12] 5 = [] :=
  Eq.trans (layerStep 7 [0,1,3,5,9,10,11,12] 5)
    (Eq.trans (D1441Expand (detFuel 7 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1237)) (addE (negE (mulE (Entry.diag 3) D1430)) (addE (mulE (Entry.off w366) D1440) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1451 : detFuel 8 M [0,1,2,7,9,10,11,12] 5 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1457 : detFuel 8 M [0,1,2,6,9,10,11,12] 5 = [] := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma D1462 : detFuel 8 M [0,1,2,3,9,10,11,12] 5 = [] := by decide +kernel
def D255vu5 : LPoly := [(1,w47),(1,w107),(72,w125),(1,w222),(1,w239),(1,w246),(65,w254),(1,w301),(84,w309),(1,w332),(74,w340),(74,w354),(7636,w366),(74,w378),(74,w392),(1,w400),(84,w423),(1,w431),(65,w478),(1,w486),(1,w495),(1,w514),(72,w611),(1,w629),(1,w689)]
def D255vu6s0 : LPoly := [(-1,w37),(8,w47),(1,w86),(9,w107),(1,w118),(169,w125),(1,w133),(1,w155),(-1,w218),(9,w222),(-1,w235),(8,w239),(8,w246),(156,w254),(1,w293),(10,w301),(219,w309),(1,w323),(9,w332),(184,w340),(185,w354),(8402,w366),(185,w378),(184,w392),(9,w400),(1,w409),(219,w423),(10,w431),(1,w439),(156,w478),(8,w486),(8,w495),(-1,w499),(9,w514),(-1,w518),(1,w581),(1,w603),(169,w611),(1,w618),(9,w629)]
def D255vu6s1 : LPoly := [(1,w650),(8,w689),(-1,w699)]
def D255vu6 : LPoly := (D255vu6s0 ++ D255vu6s1)
def D255vu7s0 : LPoly := [(1,w19),(1,w31),(-5,w37),(1,w43),(21,w47),(5,w86),(1,w99),(25,w107),(5,w118),(183,w125),(5,w133),(5,w155),(1,w209),(1,w211),(-6,w218),(27,w222),(-5,w235),(21,w239),(21,w246),(182,w254),(1,w288),(6,w293),(32,w301),(270,w309),(6,w323),(27,w332),(218,w340),(223,w354),(5021,w366),(223,w378),(218,w392),(27,w400),(6,w409),(270,w423),(32,w431),(6,w439),(1,w444),(182,w478),(21,w486),(21,w495)]
def D255vu7s1 : LPoly := [(-5,w499),(27,w514),(-6,w518),(1,w525),(1,w527),(5,w581),(5,w603),(183,w611),(5,w618),(25,w629),(1,w637),(5,w650),(21,w689),(1,w693),(-5,w699),(1,w705),(1,w717)]
def D255vu7 : LPoly := (D255vu7s0 ++ D255vu7s1)
def D255vu8s0 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(4,w19),(3,w31),(-6,w37),(3,w43),(20,w47),(1,w75),(1,w81),(5,w86),(4,w99),(23,w107),(7,w118),(83,w125),(7,w133),(1,w144),(5,w155),(1,w160),(4,w209),(4,w211),(-9,w218),(30,w222),(-6,w235),(19,w239),(20,w246),(91,w254),(5,w288),(10,w293),(36,w301),(143,w309),(10,w323),(30,w332),(110,w340),(117,w354),(1402,w366),(117,w378),(110,w392),(30,w400),(10,w409)]
def D255vu8s1 : LPoly := [(143,w423),(36,w431),(10,w439),(5,w444),(91,w478),(20,w486),(19,w495),(-6,w499),(30,w514),(-9,w518),(4,w525),(4,w527),(1,w576),(5,w581),(1,w592),(7,w603),(83,w611),(7,w618),(23,w629),(4,w637),(5,w650),(1,w655),(1,w661),(20,w689),(3,w693),(-6,w699),(3,w705),(4,w717),(-1,w719),(-1,w722),(-1,w725)]
def D255vu8 : LPoly := (D255vu8s0 ++ D255vu8s1)
def D255vu9s0 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(2,w31),(-1,w37),(2,w43),(5,w47),(1,w70),(1,w75),(1,w81),(1,w86),(3,w99),(5,w107),(3,w118),(11,w125),(3,w133),(1,w144),(1,w155),(1,w160),(3,w209),(3,w211),(-2,w218),(9,w222),(3,w239),(4,w246),(13,w254),(5,w288),(5,w293),(10,w301),(24,w309),(5,w323),(9,w332),(16,w340),(20,w354),(129,w366),(20,w378),(16,w392),(9,w400),(5,w409)]
def D255vu9s1 : LPoly := [(24,w423),(10,w431),(5,w439),(5,w444),(13,w478),(4,w486),(3,w495),(9,w514),(-2,w518),(3,w525),(3,w527),(1,w576),(1,w581),(1,w592),(3,w603),(11,w611),(3,w618),(5,w629),(3,w637),(1,w650),(1,w655),(1,w661),(1,w666),(5,w689),(2,w693),(-1,w699),(2,w705),(3,w717),(-1,w719),(-1,w722),(-2,w725)]
def D255vu9 : LPoly := (D255vu9s0 ++ D255vu9s1)
def D255v : UPoly := [(0,[(1,w366)]),(1,[(24,w366)]),(2,[(239,w366)]),(3,[(1,w125),(1,w254),(1,w309),(1,w340),(1,w354),(1284,w366),(1,w378),(1,w392),(1,w423),(1,w478),(1,w611)]),(4,[(14,w125),(13,w254),(15,w309),(14,w340),(14,w354),(4049,w366),(14,w378),(14,w392),(15,w423),(13,w478),(14,w611)]),(5,D255vu5),(6,D255vu6),(7,D255vu7),(8,D255vu8),(9,D255vu9)]
lemma D255Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [4,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [5,6,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [4,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [4,5,6,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D255 : detFuel 9 M [4,5,6,7,8,9,10,11,12] 4 = D255v :=
  Eq.trans (layerStep 8 [4,5,6,7,8,9,10,11,12] 4)
    (Eq.trans (D255Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D163) (addE (negE (mulE (Entry.off w106) D230)) (addE (mulE (Entry.off w366) D254) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D351vu6 : LPoly := [(1,w73),(33,w84),(1,w122),(1,w286),(35,w291),(42,w299),(2015,w306),(42,w314),(35,w321),(1,w326),(1,w337),(219,w361),(10,w376),(1,w389),(9,w476),(-1,w484),(33,w579),(1,w590),(1,w608)]
def D351vu7 : LPoly := [(5,w73),(1,w80),(42,w84),(1,w89),(5,w122),(6,w286),(51,w291),(68,w299),(1364,w306),(68,w314),(51,w321),(6,w326),(6,w337),(270,w361),(32,w376),(6,w389),(1,w398),(27,w476),(-6,w484),(1,w494),(1,w498),(1,w574),(42,w579),(1,w584),(5,w590),(5,w608),(1,w688)]
def D351vu8 : LPoly := [(1,w68),(5,w73),(2,w80),(20,w84),(2,w89),(1,w104),(5,w122),(1,w131),(10,w286),(30,w291),(46,w299),(416,w306),(46,w314),(30,w321),(10,w326),(10,w337),(143,w361),(36,w376),(10,w389),(5,w398),(30,w476),(-9,w484),(4,w494),(4,w498),(2,w574),(20,w579),(2,w584),(5,w590),(1,w595),(5,w608),(1,w617),(1,w626),(4,w688),(-1,w692),(-1,w697),(-1,w703)]
def D351vu9 : LPoly := [(1,w68),(1,w73),(1,w80),(2,w84),(1,w89),(1,w104),(1,w122),(1,w131),(5,w286),(5,w291),(10,w299),(37,w306),(10,w314),(5,w321),(5,w326),(5,w337),(24,w361),(10,w376),(5,w389),(5,w398),(9,w476),(-2,w484),(3,w494),(3,w498),(1,w574),(2,w579),(1,w584),(1,w590),(1,w595),(1,w608),(1,w617),(1,w626),(1,w635),(3,w688),(-1,w692),(-1,w697),(-2,w703)]
def D351v : UPoly := [(1,[(1,w306)]),(2,[(20,w306)]),(3,[(161,w306),(1,w361)]),(4,[(1,w84),(1,w291),(1,w299),(672,w306),(1,w314),(1,w321),(15,w361),(1,w579)]),(5,[(10,w84),(10,w291),(11,w299),(1561,w306),(11,w314),(10,w321),(84,w361),(1,w376),(1,w476),(10,w579)]),(6,D351vu6),(7,D351vu7),(8,D351vu8),(9,D351vu9)]
lemma D351Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [3,4,5,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [3,5,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [3,4,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [3,4,5,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D351 : detFuel 9 M [3,4,5,7,8,9,10,11,12] 4 = D351v :=
  Eq.trans (layerStep 8 [3,4,5,7,8,9,10,11,12] 4)
    (Eq.trans (D351Expand (detFuel 8 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D319)) (addE (mulE (Entry.off w106) D343) (addE (mulE (Entry.off w366) D350) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D393vu6 : LPoly := [(-1,w47),(-1,w86),(-1,w107),(-41,w125),(1,w218),(-9,w222),(-1,w239),(-1,w246),(-44,w254),(-1,w293),(-10,w301),(-219,w309),(-1,w323),(-1,w332),(-43,w340),(-41,w354),(-2656,w366),(-41,w378),(-43,w392),(-1,w400),(-44,w478),(-1,w486),(-1,w495),(-1,w581),(-41,w611),(-1,w629),(-1,w689)]
def D393vu7 : LPoly := [(-1,w19),(1,w37),(-6,w47),(-5,w86),(-6,w107),(-1,w118),(-62,w125),(-1,w133),(-1,w209),(-1,w211),(6,w218),(-27,w222),(1,w235),(-6,w239),(-6,w246),(-77,w254),(-1,w288),(-6,w293),(-32,w301),(-270,w309),(-6,w323),(-6,w332),(-71,w340),(-61,w354),(-1917,w366),(-61,w378),(-71,w392),(-6,w400),(-77,w478),(-6,w486),(-6,w495),(1,w499),(-5,w581),(-1,w603),(-62,w611),(-1,w618),(-6,w629),(-6,w689),(1,w699)]
def D393vu8s0 : LPoly := [(1,w11),(1,w14),(1,w17),(-4,w19),(-1,w31),(3,w37),(-1,w43),(-10,w47),(-1,w75),(-1,w81),(-5,w86),(-1,w99),(-9,w107),(-2,w118),(-37,w125),(-2,w133),(-4,w209),(-4,w211),(9,w218),(-30,w222),(3,w235),(-10,w239),(-9,w246),(-55,w254),(-5,w288),(-10,w293),(-36,w301),(-143,w309),(-10,w323),(-9,w332),(-46,w340),(-33,w354),(-637,w366),(-33,w378),(-46,w392),(-9,w400),(-55,w478),(-9,w486),(-10,w495),(3,w499)]
def D393vu8s1 : LPoly := [(-1,w576),(-5,w581),(-1,w592),(-2,w603),(-37,w611),(-2,w618),(-9,w629),(-1,w637),(-10,w689),(-1,w693),(3,w699),(-1,w705)]
def D393vu8 : LPoly := (D393vu8s0 ++ D393vu8s1)
def D393vu9s0 : LPoly := [(2,w11),(1,w14),(1,w17),(-3,w19),(-1,w31),(1,w37),(-1,w43),(-4,w47),(-1,w70),(-1,w75),(-1,w81),(-1,w86),(-1,w99),(-3,w107),(-1,w118),(-7,w125),(-1,w133),(-3,w209),(-3,w211),(2,w218),(-9,w222),(-3,w239),(-2,w246),(-11,w254),(-5,w288),(-5,w293),(-10,w301),(-24,w309),(-5,w323),(-2,w332),(-9,w340),(-5,w354),(-73,w366),(-5,w378),(-9,w392),(-2,w400),(-11,w478),(-2,w486),(-3,w495),(-1,w576)]
def D393vu9s1 : LPoly := [(-1,w581),(-1,w592),(-1,w603),(-7,w611),(-1,w618),(-3,w629),(-1,w637),(-4,w689),(-1,w693),(1,w699),(-1,w705)]
def D393vu9 : LPoly := (D393vu9s0 ++ D393vu9s1)
def D393v : UPoly := [(1,[(-1,w366)]),(2,[(-21,w366)]),(3,[(-1,w309),(-178,w366)]),(4,[(-1,w125),(-1,w254),(-15,w309),(-1,w340),(-1,w354),(-785,w366),(-1,w378),(-1,w392),(-1,w478),(-1,w611)]),(5,[(-11,w125),(-1,w222),(-11,w254),(-1,w301),(-84,w309),(-11,w340),(-11,w354),(-1934,w366),(-11,w378),(-11,w392),(-11,w478),(-11,w611)]),(6,D393vu6),(7,D393vu7),(8,D393vu8),(9,D393vu9)]
lemma D393Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [3,4,5,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [3,5,6,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [3,4,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [3,4,5,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D393 : detFuel 9 M [3,4,5,6,8,9,10,11,12] 4 = D393v :=
  Eq.trans (layerStep 8 [3,4,5,6,8,9,10,11,12] 4)
    (Eq.trans (D393Expand (detFuel 8 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D376)) (addE (mulE (Entry.off w106) D387) (addE (mulE (Entry.off w366) D392) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D490vu6 : LPoly := [(-1,w37),(8,w47),(1,w107),(42,w125),(-1,w218),(9,w222),(-1,w235),(8,w239),(8,w246),(156,w254),(1,w332),(35,w340),(43,w354),(2199,w366),(43,w378),(35,w392),(1,w400),(42,w611),(1,w629)]
def D490vu7 : LPoly := [(1,w19),(1,w31),(-5,w37),(1,w43),(21,w47),(6,w107),(1,w118),(67,w125),(1,w133),(1,w209),(1,w211),(-6,w218),(27,w222),(-5,w235),(21,w239),(21,w246),(182,w254),(6,w332),(51,w340),(73,w354),(1584,w366),(73,w378),(51,w392),(6,w400),(1,w603),(67,w611),(1,w618),(6,w629)]
def D490vu8 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(4,w19),(3,w31),(-6,w37),(3,w43),(20,w47),(1,w99),(9,w107),(3,w118),(43,w125),(3,w133),(4,w209),(4,w211),(-9,w218),(30,w222),(-6,w235),(19,w239),(20,w246),(91,w254),(10,w332),(30,w340),(51,w354),(536,w366),(51,w378),(30,w392),(10,w400),(3,w603),(43,w611),(3,w618),(9,w629),(1,w637)]
def D490vu9 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(2,w31),(-1,w37),(2,w43),(5,w47),(2,w99),(3,w107),(2,w118),(8,w125),(2,w133),(3,w209),(3,w211),(-2,w218),(9,w222),(3,w239),(4,w246),(13,w254),(4,w332),(6,w340),(10,w354),(62,w366),(10,w378),(6,w392),(4,w400),(2,w603),(8,w611),(2,w618),(3,w629),(2,w637)]
def D490v : UPoly := [(1,[(1,w366)]),(2,[(20,w366)]),(3,[(1,w254),(162,w366)]),(4,[(1,w125),(13,w254),(1,w340),(1,w354),(686,w366),(1,w378),(1,w392),(1,w611)]),(5,[(1,w47),(11,w125),(1,w222),(1,w239),(1,w246),(65,w254),(10,w340),(11,w354),(1635,w366),(11,w378),(10,w392),(11,w611)]),(6,D490vu6),(7,D490vu7),(8,D490vu8),(9,D490vu9)]
lemma D490Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,4,5,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [2,5,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [2,4,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [2,4,5,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D490 : detFuel 9 M [2,4,5,7,8,9,10,11,12] 4 = D490v :=
  Eq.trans (layerStep 8 [2,4,5,7,8,9,10,11,12] 4)
    (Eq.trans (D490Expand (detFuel 8 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D458)) (addE (mulE (Entry.off w106) D482) (addE (mulE (Entry.off w366) D489) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D538vu6 : LPoly := [(1,w48),(1,w61),(-1,w128),(9,w157),(1,w236),(1,w240),(-8,w248),(36,w256),(1,w271),(1,w274),(44,w278),(-1,w343),(-9,w356),(-168,w371),(-1,w395),(8,w411),(9,w418),(825,w426),(9,w433),(8,w441),(-1,w614),(9,w652)]
def D538vu7 : LPoly := [(-1,w33),(-1,w39),(-1,w44),(5,w48),(-1,w57),(6,w61),(-5,w128),(1,w146),(25,w157),(6,w236),(5,w240),(-21,w248),(57,w256),(-1,w269),(6,w271),(6,w274),(77,w278),(-1,w334),(-5,w343),(-25,w356),(-178,w371),(-5,w395),(1,w406),(20,w411),(25,w418),(769,w426),(25,w433),(20,w441),(1,w446),(-5,w614),(25,w652),(1,w663)]
def D538vu8s0 : LPoly := [(-4,w33),(-2,w39),(-3,w44),(7,w48),(1,w54),(-3,w57),(1,w59),(10,w61),(-1,w110),(-1,w119),(-5,w128),(4,w146),(1,w152),(23,w157),(1,w162),(10,w236),(7,w240),(-20,w248),(39,w256),(-3,w269),(10,w271),(9,w274),(55,w278),(-4,w334),(-6,w343),(-23,w356),(-77,w371),(-6,w395),(4,w406),(16,w411),(23,w418),(323,w426),(23,w433),(16,w441),(4,w446),(-1,w605),(-5,w614),(-1,w632),(1,w647),(23,w652)]
def D538vu8s1 : LPoly := [(1,w656),(4,w663)]
def D538vu8 : LPoly := (D538vu8s0 ++ D538vu8s1)
def D538vu9s0 : LPoly := [(-3,w33),(-1,w39),(-2,w44),(3,w48),(1,w54),(-1,w57),(1,w59),(4,w61),(-1,w101),(-1,w110),(-1,w119),(-1,w128),(1,w141),(2,w146),(1,w152),(6,w157),(1,w162),(3,w236),(3,w240),(-4,w248),(9,w256),(3,w271),(2,w274),(11,w278),(-2,w334),(-2,w343),(-5,w356),(-10,w371),(-2,w395),(2,w406),(4,w411),(5,w418),(46,w426),(5,w433),(4,w441),(2,w446),(-1,w605),(-1,w614),(-1,w632),(1,w647)]
def D538vu9s1 : LPoly := [(6,w652),(1,w656),(2,w663),(1,w668)]
def D538vu9 : LPoly := (D538vu9s0 ++ D538vu9s1)
def D538v : UPoly := [(2,[(1,w426)]),(3,[(-1,w371),(18,w426)]),(4,[(1,w256),(1,w278),(-14,w371),(127,w426)]),(5,[(1,w157),(-1,w248),(10,w256),(11,w278),(-1,w356),(-72,w371),(1,w411),(1,w418),(447,w426),(1,w433),(1,w441),(1,w652)]),(6,D538vu6),(7,D538vu7),(8,D538vu8),(9,D538vu9)]
lemma D538Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,4,5,6,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [2,5,6,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [2,4,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [2,4,5,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D538 : detFuel 9 M [2,4,5,6,8,9,10,11,12] 4 = D538v :=
  Eq.trans (layerStep 8 [2,4,5,6,8,9,10,11,12] 4)
    (Eq.trans (D538Expand (detFuel 8 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D517)) (addE (mulE (Entry.off w106) D530) (addE (mulE (Entry.off w366) D537) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D561vu6 : LPoly := [(8,w206),(8,w212),(641,w215),(8,w221),(8,w224),(51,w243),(1,w251),(-112,w298),(-7,w305),(-7,w317),(1,w320),(36,w351),(-8,w360),(1,w384),(1,w388),(-7,w573),(1,w586),(1,w601)]
def D561vu7 : LPoly := [(1,w202),(20,w206),(20,w212),(549,w215),(20,w221),(20,w224),(1,w227),(1,w232),(92,w243),(7,w251),(1,w259),(-105,w298),(-15,w305),(-15,w317),(4,w320),(57,w351),(-21,w360),(5,w384),(6,w388),(-15,w573),(-1,w578),(4,w586),(-1,w589),(5,w601),(-1,w607),(-1,w621),(-1,w625)]
def D561vu8 : LPoly := [(4,w202),(16,w206),(18,w212),(203,w215),(18,w221),(16,w224),(4,w227),(4,w232),(66,w243),(13,w251),(4,w259),(1,w263),(-36,w298),(-11,w305),(-9,w317),(3,w320),(39,w351),(-20,w360),(7,w384),(10,w388),(-10,w573),(-2,w578),(3,w586),(-2,w589),(7,w601),(-3,w607),(-2,w621),(-4,w625)]
def D561vu9 : LPoly := [(3,w202),(3,w206),(5,w212),(21,w215),(5,w221),(3,w224),(3,w227),(3,w232),(14,w243),(5,w251),(3,w259),(3,w263),(-2,w298),(-2,w305),(9,w351),(-4,w360),(3,w384),(3,w388),(-1,w573),(-1,w578),(-1,w589),(3,w601),(-2,w607),(-1,w621),(-3,w625)]
def D561v : UPoly := [(2,[(1,w215)]),(3,[(17,w215),(-1,w298)]),(4,[(113,w215),(1,w243),(-12,w298),(1,w351)]),(5,[(1,w206),(1,w212),(373,w215),(1,w221),(1,w224),(12,w243),(-54,w298),(-1,w305),(-1,w317),(10,w351),(-1,w360),(-1,w573)]),(6,D561vu6),(7,D561vu7),(8,D561vu8),(9,D561vu9)]
lemma D561Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [3,4,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [3,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [3,4,6,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D561 : detFuel 9 M [3,4,6,7,8,9,10,11,12] 4 = D561v :=
  Eq.trans (layerStep 8 [3,4,6,7,8,9,10,11,12] 4)
    (Eq.trans (D561Expand (detFuel 8 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D557)) (addE (mulE (Entry.off w366) D560) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D580vu6 : LPoly := [(-1,w213),(-51,w217),(-1,w230),(-43,w234),(-35,w241),(-2138,w245),(-35,w253),(-43,w260),(-1,w264),(-51,w273),(-1,w277),(-156,w353),(-8,w365),(-8,w385),(1,w391),(-9,w417),(1,w422),(-8,w602),(1,w622)]
def D580vu7 : LPoly := [(-1,w208),(-7,w213),(-92,w217),(-1,w225),(-6,w230),(-71,w234),(-51,w241),(-1461,w245),(-51,w253),(-71,w260),(-6,w264),(-1,w268),(-92,w273),(-7,w277),(-1,w280),(-182,w353),(-21,w365),(-21,w385),(5,w391),(-27,w417),(6,w422),(-1,w436),(-1,w438),(-21,w602),(-1,w610),(5,w622),(-1,w628),(-1,w646)]
def D580vu8 : LPoly := [(-1,w204),(-4,w208),(-13,w213),(-66,w217),(-4,w225),(-10,w230),(-44,w234),(-28,w241),(-439,w245),(-28,w253),(-44,w260),(-10,w264),(-4,w268),(-66,w273),(-13,w277),(-4,w280),(-1,w282),(-91,w353),(-20,w365),(-19,w385),(6,w391),(-30,w417),(9,w422),(-4,w436),(-4,w438),(-20,w602),(-3,w610),(6,w622),(-3,w628),(-4,w646),(1,w649),(1,w658),(1,w660)]
def D580vu9 : LPoly := [(-3,w204),(-3,w208),(-5,w213),(-14,w217),(-3,w225),(-3,w230),(-6,w234),(-5,w241),(-39,w245),(-5,w253),(-6,w260),(-3,w264),(-3,w268),(-14,w273),(-5,w277),(-3,w280),(-3,w282),(-13,w353),(-4,w365),(-3,w385),(-9,w417),(2,w422),(-3,w436),(-3,w438),(-5,w602),(-2,w610),(1,w622),(-2,w628),(-3,w646),(1,w649),(1,w658),(2,w660)]
def D580v : UPoly := [(1,[(-1,w245)]),(2,[(-20,w245)]),(3,[(-162,w245),(-1,w353)]),(4,[(-1,w217),(-1,w234),(-1,w241),(-685,w245),(-1,w253),(-1,w260),(-1,w273),(-13,w353)]),(5,[(-12,w217),(-11,w234),(-10,w241),(-1622,w245),(-10,w253),(-11,w260),(-12,w273),(-65,w353),(-1,w365),(-1,w385),(-1,w417),(-1,w602)]),(6,D580vu6),(7,D580vu7),(8,D580vu8),(9,D580vu9)]
lemma D580Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,4,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [2,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [2,4,6,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D580 : detFuel 9 M [2,4,6,7,8,9,10,11,12] 4 = D580v :=
  Eq.trans (layerStep 8 [2,4,6,7,8,9,10,11,12] 4)
    (Eq.trans (D580Expand (detFuel 8 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D576)) (addE (mulE (Entry.off w366) D579) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D612vu7 : LPoly := [(1,w202),(20,w206),(20,w212),(549,w215),(20,w221),(20,w224),(1,w227),(1,w232),(92,w243),(7,w251),(1,w259),(27,w351),(-6,w360),(1,w384),(1,w388),(1,w601)]
def D612vu8 : LPoly := [(4,w202),(16,w206),(18,w212),(203,w215),(18,w221),(16,w224),(4,w227),(4,w232),(66,w243),(13,w251),(4,w259),(1,w263),(30,w351),(-9,w360),(4,w384),(4,w388),(4,w601),(-1,w607),(-1,w621),(-1,w625)]
def D612vu9 : LPoly := [(3,w202),(3,w206),(5,w212),(21,w215),(5,w221),(3,w224),(3,w227),(3,w232),(14,w243),(5,w251),(3,w259),(3,w263),(9,w351),(-2,w360),(3,w384),(3,w388),(3,w601),(-1,w607),(-1,w621),(-2,w625)]
def D612v : UPoly := [(2,[(1,w215)]),(3,[(17,w215)]),(4,[(113,w215),(1,w243)]),(5,[(1,w206),(1,w212),(373,w215),(1,w221),(1,w224),(12,w243),(1,w351)]),(6,[(8,w206),(8,w212),(641,w215),(8,w221),(8,w224),(51,w243),(1,w251),(9,w351),(-1,w360)]),(7,D612vu7),(8,D612vu8),(9,D612vu9)]
lemma D612Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,3,4,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [2,3,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [2,3,4,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D612 : detFuel 9 M [2,3,4,7,8,9,10,11,12] 4 = D612v :=
  Eq.trans (layerStep 8 [2,3,4,7,8,9,10,11,12] 4)
    (Eq.trans (D612Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D604) (addE (mulE (Entry.off w366) D611) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D629vu7 : LPoly := [(-1,w208),(-7,w213),(-92,w217),(-1,w225),(-1,w230),(-20,w234),(-13,w241),(-478,w245),(-13,w253),(-20,w260),(-1,w264),(-77,w353),(-6,w365),(-6,w385),(1,w391),(-6,w602),(1,w622)]
def D629vu8 : LPoly := [(-1,w204),(-4,w208),(-13,w213),(-66,w217),(-4,w225),(-3,w230),(-16,w234),(-5,w241),(-159,w245),(-5,w253),(-16,w260),(-3,w264),(-55,w353),(-9,w365),(-10,w385),(3,w391),(-10,w602),(-1,w610),(3,w622),(-1,w628)]
def D629vu9 : LPoly := [(-3,w204),(-3,w208),(-5,w213),(-14,w217),(-3,w225),(-3,w234),(-16,w245),(-3,w260),(-11,w353),(-2,w365),(-3,w385),(-4,w602),(-1,w610),(1,w622),(-1,w628)]
def D629v : UPoly := [(2,[(-1,w245)]),(3,[(-17,w245)]),(4,[(-1,w217),(-112,w245),(-1,w353)]),(5,[(-12,w217),(-1,w234),(-1,w241),(-362,w245),(-1,w253),(-1,w260),(-11,w353)]),(6,[(-1,w213),(-51,w217),(-8,w234),(-7,w241),(-598,w245),(-7,w253),(-8,w260),(-44,w353),(-1,w365),(-1,w385),(-1,w602)]),(7,D629vu7),(8,D629vu8),(9,D629vu9)]
lemma D629Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,3,4,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [2,3,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [2,3,4,6,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D629 : detFuel 9 M [2,3,4,6,8,9,10,11,12] 4 = D629v :=
  Eq.trans (layerStep 8 [2,3,4,6,8,9,10,11,12] 4)
    (Eq.trans (D629Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D623) (addE (mulE (Entry.off w366) D628) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D646vu6 : LPoly := [(1,w47),(9,w125),(-1,w218),(9,w222),(1,w239),(1,w246),(44,w254),(8,w340),(9,w354),(825,w366),(9,w378),(8,w392),(9,w611)]
def D646vu7 : LPoly := [(1,w19),(-1,w37),(6,w47),(1,w107),(25,w125),(1,w209),(1,w211),(-6,w218),(27,w222),(-1,w235),(6,w239),(6,w246),(77,w254),(1,w332),(20,w340),(25,w354),(769,w366),(25,w378),(20,w392),(1,w400),(25,w611),(1,w629)]
def D646vu8 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(4,w19),(1,w31),(-3,w37),(1,w43),(10,w47),(4,w107),(1,w118),(23,w125),(1,w133),(4,w209),(4,w211),(-9,w218),(30,w222),(-3,w235),(10,w239),(9,w246),(55,w254),(4,w332),(16,w340),(23,w354),(323,w366),(23,w378),(16,w392),(4,w400),(1,w603),(23,w611),(1,w618),(4,w629)]
def D646vu9 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(1,w31),(-1,w37),(1,w43),(4,w47),(1,w99),(2,w107),(1,w118),(6,w125),(1,w133),(3,w209),(3,w211),(-2,w218),(9,w222),(3,w239),(2,w246),(11,w254),(2,w332),(4,w340),(5,w354),(46,w366),(5,w378),(4,w392),(2,w400),(1,w603),(6,w611),(1,w618),(2,w629),(1,w637)]
def D646v : UPoly := [(2,[(1,w366)]),(3,[(18,w366)]),(4,[(1,w254),(127,w366)]),(5,[(1,w125),(1,w222),(11,w254),(1,w340),(1,w354),(447,w366),(1,w378),(1,w392),(1,w611)]),(6,D646vu6),(7,D646vu7),(8,D646vu8),(9,D646vu9)]
lemma D646Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,3,4,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [2,3,5,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [2,3,4,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,5,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D646 : detFuel 9 M [2,3,4,5,8,9,10,11,12] 4 = D646v :=
  Eq.trans (layerStep 8 [2,3,4,5,8,9,10,11,12] 4)
    (Eq.trans (D646Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D639) (addE (negE (mulE (Entry.off w106) D642)) (addE (mulE (Entry.off w366) D645) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D751vu6 : LPoly := [(-1,w90),(-1,w108),(7,w114),(-1,w126),(-29,w134),(-1,w178),(-42,w186),(-1,w310),(8,w315),(-1,w341),(7,w347),(7,w367),(120,w379),(-8,w472),(-8,w479),(-701,w487),(-8,w492),(-8,w500)]
def D751vu7 : LPoly := [(1,w76),(1,w78),(1,w87),(-5,w90),(-5,w108),(16,w114),(-4,w126),(-41,w134),(-6,w178),(-1,w182),(-67,w186),(-1,w188),(1,w294),(1,w296),(-5,w310),(21,w315),(-4,w341),(16,w347),(16,w367),(126,w379),(-1,w468),(-21,w472),(-21,w479),(-667,w487),(-21,w492),(-21,w500),(-1,w505)]
def D751vu8 : LPoly := [(4,w76),(3,w78),(2,w87),(-7,w90),(-7,w108),(13,w114),(-5,w126),(-25,w134),(-1,w174),(-9,w178),(-3,w182),(-43,w186),(-3,w188),(3,w294),(3,w296),(-6,w310),(20,w315),(-4,w341),(13,w347),(13,w367),(56,w379),(-4,w468),(-21,w472),(-21,w479),(-295,w487),(-21,w492),(-21,w500),(-4,w505)]
def D751vu9 : LPoly := [(3,w76),(2,w78),(1,w87),(-3,w90),(-2,w108),(2,w114),(-2,w126),(-5,w134),(-2,w174),(-3,w178),(-2,w182),(-8,w186),(-2,w188),(2,w294),(2,w296),(-1,w310),(5,w315),(2,w347),(2,w367),(7,w379),(-4,w468),(-6,w472),(-6,w479),(-43,w487),(-6,w492),(-6,w500),(-4,w505)]
def D751v : UPoly := [(2,[(-1,w487)]),(3,[(1,w379),(-17,w487)]),(4,[(-1,w134),(-1,w186),(12,w379),(-114,w487)]),(5,[(1,w114),(-9,w134),(-11,w186),(1,w315),(1,w347),(1,w367),(55,w379),(-1,w472),(-1,w479),(-386,w487),(-1,w492),(-1,w500)]),(6,D751vu6),(7,D751vu7),(8,D751vu8),(9,D751vu9)]
lemma D751Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,4,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [4,5,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,5,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [1,4,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,4,5,7,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D751 : detFuel 9 M [1,4,5,7,8,9,10,11,12] 4 = D751v :=
  Eq.trans (layerStep 8 [1,4,5,7,8,9,10,11,12] 4)
    (Eq.trans (D751Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D655) (addE (negE (mulE (Entry.diag 3) D719)) (addE (mulE (Entry.off w106) D743) (addE (mulE (Entry.off w366) D750) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D798vu6 : LPoly := [(1,w111),(1,w115),(1,w129),(-7,w135),(1,w150),(-7,w163),(1,w187),(-9,w198),(1,w344),(1,w348),(-8,w372),(37,w381),(1,w415),(1,w427),(36,w434),(1,w481),(42,w489),(-1,w512),(-1,w515),(-228,w521),(-1,w524),(-1,w530)]
def D798vu7 : LPoly := [(7,w111),(5,w115),(5,w129),(-16,w135),(-1,w147),(5,w150),(-1,w158),(-16,w163),(5,w187),(-1,w193),(-25,w198),(6,w344),(5,w348),(-21,w372),(62,w381),(-1,w412),(5,w415),(5,w427),(56,w434),(1,w473),(6,w481),(67,w489),(1,w502),(-6,w512),(-6,w515),(-296,w521),(-6,w524),(-6,w530)]
def D798vu8 : LPoly := [(13,w111),(7,w115),(6,w129),(-13,w135),(-3,w147),(7,w150),(-2,w158),(-14,w163),(1,w179),(1,w183),(5,w187),(-4,w193),(-1,w195),(-23,w198),(-1,w200),(10,w344),(8,w348),(-19,w372),(45,w381),(-2,w412),(7,w415),(6,w427),(35,w434),(1,w469),(3,w473),(9,w481),(43,w489),(3,w502),(-1,w509),(-10,w512),(-9,w515),(-169,w521),(-9,w524),(-10,w530),(-1,w534)]
def D798vu9 : LPoly := [(1,w40),(5,w111),(3,w115),(2,w129),(-3,w135),(-1,w147),(2,w150),(-1,w158),(-4,w163),(1,w175),(1,w179),(1,w183),(1,w187),(-1,w190),(-2,w193),(-1,w195),(-6,w198),(-1,w200),(4,w344),(4,w348),(-3,w372),(10,w381),(2,w415),(1,w427),(6,w434),(2,w469),(2,w473),(3,w481),(8,w489),(2,w502),(-2,w509),(-4,w512),(-3,w515),(-31,w521),(-3,w524),(-4,w530),(-2,w534)]
def D798v : UPoly := [(3,[(-1,w521)]),(4,[(1,w381),(1,w434),(1,w489),(-15,w521)]),(5,[(-1,w135),(-1,w163),(-1,w198),(-1,w372),(10,w381),(10,w434),(11,w489),(-85,w521)]),(6,D798vu6),(7,D798vu7),(8,D798vu8),(9,D798vu9)]
lemma D798Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,4,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [4,5,6,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,5,6,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [1,4,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,4,5,6,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D798 : detFuel 9 M [1,4,5,6,8,9,10,11,12] 4 = D798v :=
  Eq.trans (layerStep 8 [1,4,5,6,8,9,10,11,12] 4)
    (Eq.trans (D798Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D756) (addE (negE (mulE (Entry.diag 3) D781)) (addE (mulE (Entry.off w106) D792) (addE (mulE (Entry.off w366) D797) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D818vu6 : LPoly := [(1,w37),(-8,w47),(-1,w86),(-9,w107),(-1,w118),(-169,w125),(-1,w133),(-1,w155),(-1,w301),(-42,w309),(-1,w332),(-43,w340),(-36,w354),(-2234,w366),(-36,w378),(-43,w392),(-1,w400),(-42,w423),(-1,w431)]
def D818vu7 : LPoly := [(-1,w19),(-1,w31),(5,w37),(-1,w43),(-21,w47),(-5,w86),(-1,w99),(-25,w107),(-5,w118),(-183,w125),(-5,w133),(-5,w155),(-1,w293),(-6,w301),(-67,w309),(-1,w323),(-6,w332),(-73,w340),(-57,w354),(-1635,w366),(-57,w378),(-73,w392),(-6,w400),(-1,w409),(-67,w423),(-6,w431),(-1,w439)]
def D818vu8 : LPoly := [(1,w11),(1,w14),(1,w17),(-4,w19),(-3,w31),(6,w37),(-3,w43),(-20,w47),(-1,w75),(-1,w81),(-5,w86),(-4,w99),(-23,w107),(-7,w118),(-83,w125),(-7,w133),(-1,w144),(-5,w155),(-1,w160),(-1,w288),(-3,w293),(-9,w301),(-43,w309),(-3,w323),(-11,w332),(-51,w340),(-39,w354),(-564,w366),(-39,w378),(-51,w392),(-11,w400),(-3,w409),(-43,w423),(-9,w431),(-3,w439),(-1,w444)]
def D818vu9 : LPoly := [(2,w11),(1,w14),(1,w17),(-3,w19),(-2,w31),(1,w37),(-2,w43),(-5,w47),(-1,w70),(-1,w75),(-1,w81),(-1,w86),(-3,w99),(-5,w107),(-3,w118),(-11,w125),(-3,w133),(-1,w144),(-1,w155),(-1,w160),(-2,w288),(-2,w293),(-3,w301),(-8,w309),(-2,w323),(-6,w332),(-10,w340),(-9,w354),(-65,w366),(-9,w378),(-10,w392),(-6,w400),(-2,w409),(-8,w423),(-3,w431),(-2,w439),(-2,w444)]
def D818v : UPoly := [(1,[(-1,w366)]),(2,[(-20,w366)]),(3,[(-1,w125),(-162,w366)]),(4,[(-14,w125),(-1,w309),(-1,w340),(-1,w354),(-687,w366),(-1,w378),(-1,w392),(-1,w423)]),(5,[(-1,w47),(-1,w107),(-72,w125),(-11,w309),(-11,w340),(-10,w354),(-1645,w366),(-10,w378),(-11,w392),(-11,w423)]),(6,D818vu6),(7,D818vu7),(8,D818vu8),(9,D818vu9)]
lemma D818Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,4,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [4,6,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [1,4,6,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D818 : detFuel 9 M [1,4,6,7,8,9,10,11,12] 4 = D818v :=
  Eq.trans (layerStep 8 [1,4,6,7,8,9,10,11,12] 4)
    (Eq.trans (D818Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D230) (addE (negE (mulE (Entry.diag 3) D814)) (addE (mulE (Entry.off w366) D817) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D850vu7 : LPoly := [(5,w73),(1,w80),(42,w84),(1,w89),(5,w122),(1,w286),(15,w291),(15,w299),(371,w306),(15,w314),(15,w321),(1,w326),(1,w337),(67,w361),(6,w376),(1,w389)]
def D850vu8 : LPoly := [(1,w68),(5,w73),(2,w80),(20,w84),(2,w89),(1,w104),(5,w122),(1,w131),(3,w286),(11,w291),(12,w299),(126,w306),(12,w314),(11,w321),(3,w326),(3,w337),(43,w361),(9,w376),(3,w389),(1,w398)]
def D850vu9 : LPoly := [(1,w68),(1,w73),(1,w80),(2,w84),(1,w89),(1,w104),(1,w122),(1,w131),(2,w286),(2,w291),(3,w299),(12,w306),(3,w314),(2,w321),(2,w326),(2,w337),(8,w361),(3,w376),(2,w389),(2,w398)]
def D850v : UPoly := [(2,[(1,w306)]),(3,[(16,w306)]),(4,[(1,w84),(99,w306),(1,w361)]),(5,[(10,w84),(1,w291),(1,w299),(301,w306),(1,w314),(1,w321),(11,w361)]),(6,[(1,w73),(33,w84),(1,w122),(7,w291),(7,w299),(473,w306),(7,w314),(7,w321),(42,w361),(1,w376)]),(7,D850vu7),(8,D850vu8),(9,D850vu9)]
lemma D850Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,3,4,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [3,4,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [1,3,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,3,4,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D850 : detFuel 9 M [1,3,4,7,8,9,10,11,12] 4 = D850v :=
  Eq.trans (layerStep 8 [1,3,4,7,8,9,10,11,12] 4)
    (Eq.trans (D850Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D343) (addE (mulE (Entry.diag 3) D842) (addE (mulE (Entry.off w366) D849) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D867vu7 : LPoly := [(-1,w19),(1,w37),(-6,w47),(-5,w86),(-6,w107),(-1,w118),(-62,w125),(-1,w133),(-1,w293),(-6,w301),(-67,w309),(-1,w323),(-1,w332),(-21,w340),(-15,w354),(-616,w366),(-15,w378),(-21,w392),(-1,w400)]
def D867vu8 : LPoly := [(1,w11),(1,w14),(1,w17),(-4,w19),(-1,w31),(3,w37),(-1,w43),(-10,w47),(-1,w75),(-1,w81),(-5,w86),(-1,w99),(-9,w107),(-2,w118),(-37,w125),(-2,w133),(-1,w288),(-3,w293),(-9,w301),(-43,w309),(-3,w323),(-3,w332),(-21,w340),(-12,w354),(-267,w366),(-12,w378),(-21,w392),(-3,w400)]
def D867vu9 : LPoly := [(2,w11),(1,w14),(1,w17),(-3,w19),(-1,w31),(1,w37),(-1,w43),(-4,w47),(-1,w70),(-1,w75),(-1,w81),(-1,w86),(-1,w99),(-3,w107),(-1,w118),(-7,w125),(-1,w133),(-2,w288),(-2,w293),(-3,w301),(-8,w309),(-2,w323),(-2,w332),(-6,w340),(-3,w354),(-40,w366),(-3,w378),(-6,w392),(-2,w400)]
def D867v : UPoly := [(2,[(-1,w366)]),(3,[(-17,w366)]),(4,[(-1,w125),(-1,w309),(-113,w366)]),(5,[(-11,w125),(-11,w309),(-1,w340),(-1,w354),(-376,w366),(-1,w378),(-1,w392)]),(6,[(-1,w47),(-1,w86),(-1,w107),(-41,w125),(-1,w301),(-42,w309),(-8,w340),(-7,w354),(-666,w366),(-7,w378),(-8,w392)]),(7,D867vu7),(8,D867vu8),(9,D867vu9)]
lemma D867Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,3,4,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [3,4,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [1,3,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,3,4,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D867 : detFuel 9 M [1,3,4,6,8,9,10,11,12] 4 = D867v :=
  Eq.trans (layerStep 8 [1,3,4,6,8,9,10,11,12] 4)
    (Eq.trans (D867Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D387) (addE (mulE (Entry.diag 3) D861) (addE (mulE (Entry.off w366) D866) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D887vu6 : LPoly := [(-1,w90),(1,w114),(-7,w134),(-9,w186),(-1,w310),(8,w315),(1,w347),(1,w367),(36,w379),(-1,w472),(-1,w479),(-228,w487),(-1,w492),(-1,w500)]
def D887vu7 : LPoly := [(1,w76),(1,w78),(1,w87),(-5,w90),(-1,w108),(5,w114),(-1,w126),(-16,w134),(-1,w178),(-25,w186),(1,w294),(1,w296),(-5,w310),(21,w315),(-1,w341),(5,w347),(5,w367),(56,w379),(-6,w472),(-6,w479),(-296,w487),(-6,w492),(-6,w500)]
def D887vu8 : LPoly := [(4,w76),(3,w78),(2,w87),(-7,w90),(-3,w108),(7,w114),(-2,w126),(-14,w134),(-4,w178),(-1,w182),(-23,w186),(-1,w188),(3,w294),(3,w296),(-6,w310),(20,w315),(-2,w341),(7,w347),(6,w367),(35,w379),(-1,w468),(-10,w472),(-9,w479),(-169,w487),(-9,w492),(-10,w500),(-1,w505)]
def D887vu9 : LPoly := [(3,w76),(2,w78),(1,w87),(-3,w90),(-1,w108),(2,w114),(-1,w126),(-4,w134),(-1,w174),(-2,w178),(-1,w182),(-6,w186),(-1,w188),(2,w294),(2,w296),(-1,w310),(5,w315),(2,w347),(1,w367),(6,w379),(-2,w468),(-4,w472),(-3,w479),(-31,w487),(-3,w492),(-4,w500),(-2,w505)]
def D887v : UPoly := [(3,[(-1,w487)]),(4,[(1,w379),(-15,w487)]),(5,[(-1,w134),(-1,w186),(1,w315),(10,w379),(-85,w487)]),(6,D887vu6),(7,D887vu7),(8,D887vu8),(9,D887vu9)]
lemma D887Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,3,4,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [3,4,5,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [1,3,5,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [1,3,4,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [1,3,4,5,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D887 : detFuel 9 M [1,3,4,5,8,9,10,11,12] 4 = D887v :=
  Eq.trans (layerStep 8 [1,3,4,5,8,9,10,11,12] 4)
    (Eq.trans (D887Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D871) (addE (mulE (Entry.diag 3) D880) (addE (negE (mulE (Entry.off w106) D883)) (addE (mulE (Entry.off w366) D886) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D893vu6 : LPoly := [(1,w2),(1,w6),(168,w8),(1,w12),(1,w15),(9,w28),(-28,w66),(-1,w71),(-1,w79),(7,w96),(-1,w102),(-33,w205),(-1,w214),(-1,w231),(-29,w284),(-1,w289),(7,w297),(-1,w303),(7,w329),(-1,w335),(-1,w350),(-1,w358)]
def D893vu7 : LPoly := [(5,w2),(5,w6),(178,w8),(5,w12),(5,w15),(25,w28),(1,w34),(-35,w66),(-4,w71),(-4,w79),(1,w82),(16,w96),(-5,w102),(1,w116),(1,w120),(-1,w201),(-42,w205),(-1,w210),(-5,w214),(-5,w231),(-40,w284),(-4,w289),(15,w297),(-5,w303),(16,w329),(-5,w335),(-5,w350),(-7,w358)]
def D893vu8 : LPoly := [(1,w0),(5,w2),(6,w6),(77,w8),(6,w12),(5,w15),(1,w18),(1,w21),(23,w28),(4,w34),(1,w41),(-15,w66),(-4,w71),(-3,w79),(1,w82),(14,w96),(-7,w102),(2,w116),(3,w120),(-2,w201),(-20,w205),(-2,w210),(-5,w214),(-1,w220),(-5,w231),(-1,w237),(-1,w242),(-21,w284),(-5,w289),(9,w297),(-6,w303),(13,w329),(-7,w335),(-6,w350),(-13,w358)]
def D893vu9 : LPoly := [(1,w0),(1,w2),(2,w6),(9,w8),(2,w12),(1,w15),(1,w18),(1,w21),(6,w28),(2,w34),(1,w41),(1,w45),(-1,w66),(-1,w71),(4,w96),(-2,w102),(1,w116),(1,w120),(-1,w201),(-2,w205),(-1,w210),(-1,w214),(-1,w220),(-1,w231),(-1,w237),(-1,w242),(-1,w250),(-2,w284),(-2,w289),(-2,w303),(3,w329),(-3,w335),(-2,w350),(-5,w358),(-1,w474)]
def D893v : UPoly := [(3,[(1,w8)]),(4,[(14,w8),(-1,w66),(-1,w205),(-1,w284)]),(5,[(72,w8),(1,w28),(-9,w66),(1,w96),(-10,w205),(-9,w284),(1,w297),(1,w329)]),(6,D893vu6),(7,D893vu7),(8,D893vu8),(9,D893vu9)]
lemma D893Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [3,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w106) (D [3,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [3,5,6,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D893 : detFuel 9 M [3,5,6,7,8,9,10,11,12] 4 = D893v :=
  Eq.trans (layerStep 8 [3,5,6,7,8,9,10,11,12] 4)
    (Eq.trans (D893Expand (detFuel 8 M))
      (Eq.trans (addE (negE (mulE (Entry.off w106) D557)) (addE (mulE (Entry.off w366) D892) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D897vu6 : LPoly := [(-9,w9),(-8,w22),(-7,w27),(-605,w29),(-7,w35),(-8,w42),(-9,w52),(-36,w97),(-1,w105),(-1,w117),(-1,w139),(1,w207),(1,w229),(127,w233),(1,w238),(8,w244),(1,w267),(-29,w330),(-1,w338),(7,w352),(-1,w363),(-1,w404)]
def D897vu7 : LPoly := [(-1,w7),(-25,w9),(-1,w20),(-19,w22),(-15,w27),(-493,w29),(-15,w35),(-19,w42),(-1,w46),(-25,w52),(-1,w55),(-56,w97),(-5,w105),(-5,w117),(1,w123),(-6,w139),(1,w142),(5,w207),(4,w229),(116,w233),(4,w238),(19,w244),(1,w252),(5,w267),(-41,w330),(-4,w338),(16,w352),(-5,w363),(-5,w404),(1,w407),(1,w416),(1,w420)]
def D897vu8s0 : LPoly := [(-1,w3),(-4,w7),(-23,w9),(-1,w16),(-3,w20),(-14,w22),(-10,w27),(-170,w29),(-10,w35),(-14,w42),(-3,w46),(-1,w49),(-23,w52),(-4,w55),(-1,w58),(-35,w97),(-7,w105),(-6,w117),(2,w123),(-10,w139),(3,w142),(-1,w151),(-1,w153),(1,w203),(5,w207),(1,w216),(4,w229),(40,w233),(4,w238),(14,w244),(3,w252),(5,w267),(1,w270),(1,w272),(-25,w330),(-5,w338),(13,w352),(-7,w363),(-7,w404),(2,w407)]
def D897vu8s1 : LPoly := [(3,w416),(4,w420)]
def D897vu8 : LPoly := (D897vu8s0 ++ D897vu8s1)
def D897vu9s0 : LPoly := [(-1,w1),(-1,w3),(-2,w7),(-6,w9),(-1,w16),(-1,w20),(-2,w22),(-2,w27),(-17,w29),(-2,w35),(-2,w42),(-1,w46),(-1,w49),(-6,w52),(-2,w55),(-1,w58),(-1,w60),(-6,w97),(-2,w105),(-1,w117),(-4,w139),(1,w142),(-1,w151),(-1,w153),(1,w203),(1,w207),(1,w216),(1,w229),(3,w233),(1,w238),(2,w244),(1,w252),(1,w267),(1,w270),(1,w272),(1,w276),(-5,w330),(-2,w338),(2,w352),(-2,w363)]
def D897vu9s1 : LPoly := [(-3,w404),(1,w407),(2,w416),(3,w420)]
def D897vu9 : LPoly := (D897vu9s0 ++ D897vu9s1)
def D897v : UPoly := [(2,[(-1,w29)]),(3,[(-17,w29),(1,w233)]),(4,[(-112,w29),(-1,w97),(13,w233),(-1,w330)]),(5,[(-1,w9),(-1,w22),(-1,w27),(-363,w29),(-1,w35),(-1,w42),(-1,w52),(-10,w97),(61,w233),(1,w244),(-9,w330),(1,w352)]),(6,D897vu6),(7,D897vu7),(8,D897vu8),(9,D897vu9)]
lemma D897Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w106) (D [2,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [2,5,6,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D897 : detFuel 9 M [2,5,6,7,8,9,10,11,12] 4 = D897v :=
  Eq.trans (layerStep 8 [2,5,6,7,8,9,10,11,12] 4)
    (Eq.trans (D897Expand (detFuel 8 M))
      (Eq.trans (addE (negE (mulE (Entry.off w106) D576)) (addE (mulE (Entry.off w366) D896) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D901vu7 : LPoly := [(5,w2),(5,w6),(178,w8),(5,w12),(5,w15),(25,w28),(1,w34),(6,w96),(-1,w102),(-1,w201),(-42,w205),(-1,w210),(-5,w214),(-5,w231),(5,w329),(-1,w335),(-1,w350),(-1,w358)]
def D901vu8 : LPoly := [(1,w0),(5,w2),(6,w6),(77,w8),(6,w12),(5,w15),(1,w18),(1,w21),(23,w28),(4,w34),(1,w41),(10,w96),(-3,w102),(1,w116),(1,w120),(-2,w201),(-20,w205),(-2,w210),(-5,w214),(-1,w220),(-5,w231),(-1,w237),(-1,w242),(7,w329),(-2,w335),(-3,w350),(-4,w358)]
def D901vu9 : LPoly := [(1,w0),(1,w2),(2,w6),(9,w8),(2,w12),(1,w15),(1,w18),(1,w21),(6,w28),(2,w34),(1,w41),(1,w45),(4,w96),(-1,w102),(1,w116),(1,w120),(-1,w201),(-2,w205),(-1,w210),(-1,w214),(-1,w220),(-1,w231),(-1,w237),(-1,w242),(-1,w250),(3,w329),(-1,w335),(-2,w350),(-3,w358)]
def D901v : UPoly := [(3,[(1,w8)]),(4,[(14,w8),(-1,w205)]),(5,[(72,w8),(1,w28),(-10,w205)]),(6,[(1,w2),(1,w6),(168,w8),(1,w12),(1,w15),(9,w28),(1,w96),(-33,w205),(-1,w214),(-1,w231),(1,w329)]),(7,D901vu7),(8,D901vu8),(9,D901vu9)]
lemma D901Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,3,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,3,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [2,3,5,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D901 : detFuel 9 M [2,3,5,7,8,9,10,11,12] 4 = D901v :=
  Eq.trans (layerStep 8 [2,3,5,7,8,9,10,11,12] 4)
    (Eq.trans (D901Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D604) (addE (mulE (Entry.off w366) D900) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D905vu7 : LPoly := [(-1,w7),(-25,w9),(-5,w22),(-4,w27),(-158,w29),(-4,w35),(-5,w42),(-21,w97),(-1,w105),(-1,w117),(5,w207),(1,w229),(37,w233),(1,w238),(5,w244),(-16,w330),(-1,w338),(5,w352),(-1,w363)]
def D905vu8 : LPoly := [(-1,w3),(-4,w7),(-23,w9),(-1,w16),(-1,w20),(-5,w22),(-2,w27),(-61,w29),(-2,w35),(-5,w42),(-1,w46),(-20,w97),(-3,w105),(-3,w117),(1,w123),(1,w203),(5,w207),(1,w216),(1,w229),(14,w233),(1,w238),(5,w244),(1,w252),(-14,w330),(-2,w338),(7,w352),(-3,w363)]
def D905vu9 : LPoly := [(-1,w1),(-1,w3),(-2,w7),(-6,w9),(-1,w16),(-1,w22),(-7,w29),(-1,w42),(-5,w97),(-1,w105),(-1,w117),(1,w203),(1,w207),(1,w216),(1,w233),(1,w244),(-4,w330),(-1,w338),(2,w352),(-1,w363)]
def D905v : UPoly := [(3,[(-1,w29)]),(4,[(-14,w29),(1,w233)]),(5,[(-1,w9),(-71,w29),(-1,w97),(10,w233),(-1,w330)]),(6,[(-9,w9),(-1,w22),(-1,w27),(-160,w29),(-1,w35),(-1,w42),(-8,w97),(1,w207),(32,w233),(1,w244),(-7,w330),(1,w352)]),(7,D905vu7),(8,D905vu8),(9,D905vu9)]
lemma D905Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [2,3,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,3,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [2,3,5,6,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D905 : detFuel 9 M [2,3,5,6,8,9,10,11,12] 4 = D905v :=
  Eq.trans (layerStep 8 [2,3,5,6,8,9,10,11,12] 4)
    (Eq.trans (D905Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D623) (addE (mulE (Entry.off w366) D904) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D910vu6 : LPoly := [(1,w13),(1,w25),(1,w30),(36,w36),(1,w69),(41,w74),(1,w91),(33,w94),(35,w98),(1865,w106),(35,w113),(33,w124),(1,w132),(41,w143),(1,w148),(36,w173),(1,w177),(1,w181),(1,w189),(1,w292),(1,w331),(169,w339),(1,w346),(9,w364),(1,w408),(8,w467),(-1,w477)]
def D910vu7 : LPoly := [(-1,w10),(6,w13),(-1,w23),(5,w25),(5,w30),(56,w36),(1,w65),(6,w69),(62,w74),(1,w85),(5,w91),(42,w94),(51,w98),(1194,w106),(51,w113),(42,w124),(5,w132),(1,w137),(62,w143),(6,w148),(1,w154),(56,w173),(5,w177),(5,w181),(-1,w185),(6,w189),(-1,w191),(5,w292),(5,w331),(183,w339),(5,w346),(25,w364),(1,w377),(5,w408),(21,w467),(1,w471),(-5,w477),(1,w485),(1,w508)]
def D910vu8s0 : LPoly := [(1,w4),(1,w5),(-3,w10),(10,w13),(-2,w23),(6,w25),(7,w30),(35,w36),(1,w63),(2,w65),(9,w69),(37,w74),(2,w85),(6,w91),(19,w94),(29,w98),(337,w106),(29,w113),(19,w124),(6,w132),(2,w137),(37,w143),(9,w148),(2,w154),(1,w159),(35,w173),(7,w177),(6,w181),(-2,w185),(10,w189),(-3,w191),(1,w194),(1,w196),(1,w287),(5,w292),(1,w308),(7,w331),(83,w339),(7,w346),(23,w364)]
def D910vu8s1 : LPoly := [(4,w377),(5,w408),(1,w413),(1,w421),(20,w467),(3,w471),(-6,w477),(3,w485),(4,w508),(-1,w510),(-1,w513),(-1,w517)]
def D910vu8 : LPoly := (D910vu8s0 ++ D910vu8s1)
def D910vu9s0 : LPoly := [(1,w4),(1,w5),(-1,w10),(4,w13),(1,w25),(2,w30),(6,w36),(1,w63),(1,w65),(3,w69),(7,w74),(1,w85),(1,w91),(2,w94),(5,w98),(29,w106),(5,w113),(2,w124),(1,w132),(1,w137),(7,w143),(3,w148),(1,w154),(1,w159),(6,w173),(2,w177),(1,w181),(4,w189),(-1,w191),(1,w194),(1,w196),(1,w287),(1,w292),(1,w308),(3,w331),(11,w339),(3,w346),(5,w364),(3,w377),(1,w408)]
def D910vu9s1 : LPoly := [(1,w413),(1,w421),(1,w430),(5,w467),(2,w471),(-1,w477),(2,w485),(3,w508),(-1,w510),(-1,w513),(-2,w517)]
def D910vu9 : LPoly := (D910vu9s0 ++ D910vu9s1)
def D910v : UPoly := [(1,[(1,w106)]),(2,[(20,w106)]),(3,[(160,w106),(1,w339)]),(4,[(1,w36),(1,w74),(1,w94),(1,w98),(659,w106),(1,w113),(1,w124),(1,w143),(1,w173),(14,w339)]),(5,[(10,w36),(11,w74),(10,w94),(10,w98),(1497,w106),(10,w113),(10,w124),(11,w143),(10,w173),(72,w339),(1,w364),(1,w467)]),(6,D910vu6),(7,D910vu7),(8,D910vu8),(9,D910vu9)]
lemma D910Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [5,6,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [1,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [1,5,6,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D910 : detFuel 9 M [1,5,6,7,8,9,10,11,12] 4 = D910v :=
  Eq.trans (layerStep 8 [1,5,6,7,8,9,10,11,12] 4)
    (Eq.trans (D910Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D163) (addE (negE (mulE (Entry.off w106) D814)) (addE (mulE (Entry.off w366) D909) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D914vu7 : LPoly := [(-1,w62),(-10,w64),(-15,w67),(-340,w72),(-15,w77),(-10,w83),(-1,w88),(-1,w93),(-62,w103),(-6,w112),(-1,w121),(-6,w172),(1,w176),(-1,w285),(-42,w290),(-1,w295),(-5,w304),(-5,w336),(-1,w466)]
def D914vu8 : LPoly := [(-2,w62),(-6,w64),(-12,w67),(-114,w72),(-12,w77),(-6,w83),(-2,w88),(-2,w93),(-37,w103),(-9,w112),(-2,w121),(-1,w130),(-10,w172),(3,w176),(-1,w180),(-1,w184),(-2,w285),(-20,w290),(-2,w295),(-5,w304),(-1,w313),(-5,w336),(-1,w345),(-1,w359),(-4,w466),(1,w470),(1,w475),(1,w483)]
def D914vu9 : LPoly := [(-1,w62),(-1,w64),(-3,w67),(-11,w72),(-3,w77),(-1,w83),(-1,w88),(-1,w93),(-7,w103),(-3,w112),(-1,w121),(-1,w130),(-4,w172),(1,w176),(-1,w180),(-1,w184),(-1,w285),(-2,w290),(-1,w295),(-1,w304),(-1,w313),(-1,w336),(-1,w345),(-1,w359),(-1,w375),(-3,w466),(1,w470),(1,w475),(2,w483)]
def D914v : UPoly := [(2,[(-1,w72)]),(3,[(-16,w72)]),(4,[(-98,w72),(-1,w103),(-1,w290)]),(5,[(-1,w64),(-1,w67),(-292,w72),(-1,w77),(-1,w83),(-11,w103),(-10,w290)]),(6,[(-6,w64),(-7,w67),(-446,w72),(-7,w77),(-6,w83),(-41,w103),(-1,w112),(-1,w172),(-33,w290),(-1,w304),(-1,w336)]),(7,D914vu7),(8,D914vu8),(9,D914vu9)]
lemma D914Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,3,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [3,5,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w106) (D [1,3,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,3,5,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D914 : detFuel 9 M [1,3,5,7,8,9,10,11,12] 4 = D914v :=
  Eq.trans (layerStep 8 [1,3,5,7,8,9,10,11,12] 4)
    (Eq.trans (D914Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D319) (addE (mulE (Entry.off w106) D842) (addE (mulE (Entry.off w366) D913) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D918vu6 : LPoly := [(1,w13),(8,w36),(1,w69),(41,w74),(7,w94),(7,w98),(571,w106),(7,w113),(7,w124),(8,w173),(1,w292),(41,w339),(1,w364),(1,w467)]
def D918vu7 : LPoly := [(-1,w10),(6,w13),(1,w25),(1,w30),(21,w36),(1,w65),(6,w69),(62,w74),(1,w85),(1,w91),(14,w94),(14,w98),(447,w106),(14,w113),(14,w124),(1,w132),(21,w173),(1,w177),(1,w181),(5,w292),(1,w331),(62,w339),(1,w346),(6,w364),(6,w467),(-1,w477)]
def D918vu8 : LPoly := [(1,w4),(1,w5),(-3,w10),(10,w13),(-1,w23),(3,w25),(3,w30),(20,w36),(1,w63),(2,w65),(9,w69),(37,w74),(2,w85),(2,w91),(8,w94),(8,w98),(147,w106),(8,w113),(8,w124),(2,w132),(20,w173),(3,w177),(3,w181),(-1,w185),(1,w287),(5,w292),(1,w308),(2,w331),(37,w339),(2,w346),(9,w364),(1,w377),(10,w467),(1,w471),(-3,w477),(1,w485)]
def D918vu9 : LPoly := [(1,w4),(1,w5),(-1,w10),(4,w13),(1,w25),(1,w30),(5,w36),(1,w63),(1,w65),(3,w69),(7,w74),(1,w85),(1,w94),(1,w98),(15,w106),(1,w113),(1,w124),(5,w173),(1,w177),(1,w181),(1,w287),(1,w292),(1,w308),(1,w331),(7,w339),(1,w346),(3,w364),(1,w377),(4,w467),(1,w471),(-1,w477),(1,w485)]
def D918v : UPoly := [(2,[(1,w106)]),(3,[(17,w106)]),(4,[(1,w74),(111,w106),(1,w339)]),(5,[(1,w36),(11,w74),(1,w94),(1,w98),(353,w106),(1,w113),(1,w124),(1,w173),(11,w339)]),(6,D918vu6),(7,D918vu7),(8,D918vu8),(9,D918vu9)]
lemma D918Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,3,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [3,5,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w106) (D [1,3,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,3,5,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D918 : detFuel 9 M [1,3,5,6,8,9,10,11,12] 4 = D918v :=
  Eq.trans (layerStep 8 [1,3,5,6,8,9,10,11,12] 4)
    (Eq.trans (D918Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D376) (addE (mulE (Entry.off w106) D861) (addE (mulE (Entry.off w366) D917) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D951vu7 : LPoly := [(1,w10),(-6,w13),(1,w23),(-5,w25),(-5,w30),(-56,w36),(-1,w91),(-9,w94),(-15,w98),(-320,w106),(-15,w113),(-9,w124),(-1,w132),(-1,w331),(-67,w339),(-1,w346),(-6,w364)]
def D951vu8 : LPoly := [(-1,w4),(-1,w5),(3,w10),(-10,w13),(2,w23),(-6,w25),(-7,w30),(-35,w36),(-2,w91),(-3,w94),(-11,w98),(-98,w106),(-11,w113),(-3,w124),(-2,w132),(-3,w331),(-43,w339),(-3,w346),(-9,w364),(-1,w377)]
def D951vu9 : LPoly := [(-1,w4),(-1,w5),(1,w10),(-4,w13),(-1,w25),(-2,w30),(-6,w36),(-2,w98),(-9,w106),(-2,w113),(-2,w331),(-8,w339),(-2,w346),(-3,w364),(-2,w377)]
def D951v : UPoly := [(2,[(-1,w106)]),(3,[(-16,w106)]),(4,[(-1,w36),(-98,w106),(-1,w339)]),(5,[(-10,w36),(-1,w94),(-1,w98),(-291,w106),(-1,w113),(-1,w124),(-11,w339)]),(6,[(-1,w13),(-1,w25),(-1,w30),(-36,w36),(-6,w94),(-7,w98),(-438,w106),(-7,w113),(-6,w124),(-42,w339),(-1,w364)]),(7,D951vu7),(8,D951vu8),(9,D951vu9)]
lemma D951Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,5,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w106) (D [1,2,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,2,5,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D951 : detFuel 9 M [1,2,5,7,8,9,10,11,12] 4 = D951v :=
  Eq.trans (layerStep 8 [1,2,5,7,8,9,10,11,12] 4)
    (Eq.trans (D951Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D458) (addE (mulE (Entry.off w106) D943) (addE (mulE (Entry.off w366) D950) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D968vu7 : LPoly := [(-1,w24),(-1,w26),(5,w32),(-16,w38),(-1,w51),(-1,w53),(-21,w56),(1,w95),(5,w100),(37,w109),(1,w127),(-4,w138),(-5,w140),(-158,w145),(-5,w149),(-4,w156),(5,w342),(-25,w410),(-1,w425)]
def D968vu8 : LPoly := [(-3,w24),(-2,w26),(7,w32),(-14,w38),(1,w50),(-3,w51),(-3,w53),(-20,w56),(1,w92),(1,w95),(5,w100),(14,w109),(1,w127),(-1,w136),(-2,w138),(-5,w140),(-61,w145),(-5,w149),(-2,w156),(-1,w161),(1,w333),(5,w342),(1,w370),(-1,w405),(-23,w410),(-1,w414),(-4,w425)]
def D968vu9 : LPoly := [(-1,w24),(-1,w26),(2,w32),(-4,w38),(-1,w51),(-1,w53),(-5,w56),(1,w100),(1,w109),(-1,w140),(-7,w145),(-1,w149),(1,w333),(1,w342),(1,w370),(-1,w405),(-6,w410),(-1,w414),(-2,w425),(-1,w432)]
def D968v : UPoly := [(3,[(-1,w145)]),(4,[(1,w109),(-14,w145)]),(5,[(-1,w38),(-1,w56),(10,w109),(-71,w145),(-1,w410)]),(6,[(1,w32),(-7,w38),(-8,w56),(1,w100),(32,w109),(-1,w138),(-1,w140),(-160,w145),(-1,w149),(-1,w156),(1,w342),(-9,w410)]),(7,D968vu7),(8,D968vu8),(9,D968vu9)]
lemma D968Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,5,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w106) (D [1,2,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,2,5,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D968 : detFuel 9 M [1,2,5,6,8,9,10,11,12] 4 = D968v :=
  Eq.trans (layerStep 8 [1,2,5,6,8,9,10,11,12] 4)
    (Eq.trans (D968Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D517) (addE (mulE (Entry.off w106) D962) (addE (mulE (Entry.off w366) D967) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D973vu6 : LPoly := [(-1,w2),(-1,w6),(-168,w8),(-1,w12),(-1,w15),(-9,w28),(28,w66),(1,w71),(1,w79),(-7,w96),(1,w102),(7,w284),(-1,w297),(-1,w329)]
def D973vu7 : LPoly := [(-5,w2),(-5,w6),(-178,w8),(-5,w12),(-5,w15),(-25,w28),(-1,w34),(35,w66),(4,w71),(4,w79),(-1,w82),(-16,w96),(5,w102),(-1,w116),(-1,w120),(15,w284),(1,w289),(-4,w297),(1,w303),(-5,w329),(1,w335),(1,w350),(1,w358)]
def D973vu8 : LPoly := [(-1,w0),(-5,w2),(-6,w6),(-77,w8),(-6,w12),(-5,w15),(-1,w18),(-1,w21),(-23,w28),(-4,w34),(-1,w41),(15,w66),(4,w71),(3,w79),(-1,w82),(-14,w96),(7,w102),(-2,w116),(-3,w120),(10,w284),(2,w289),(-3,w297),(2,w303),(-7,w329),(3,w335),(2,w350),(4,w358)]
def D973vu9 : LPoly := [(-1,w0),(-1,w2),(-2,w6),(-9,w8),(-2,w12),(-1,w15),(-1,w18),(-1,w21),(-6,w28),(-2,w34),(-1,w41),(-1,w45),(1,w66),(1,w71),(-4,w96),(2,w102),(-1,w116),(-1,w120),(1,w284),(1,w289),(1,w303),(-3,w329),(2,w335),(1,w350),(3,w358)]
def D973v : UPoly := [(3,[(-1,w8)]),(4,[(-14,w8),(1,w66)]),(5,[(-72,w8),(-1,w28),(9,w66),(-1,w96),(1,w284)]),(6,D973vu6),(7,D973vu7),(8,D973vu8),(9,D973vu9)]
lemma D973Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,3,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [3,6,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,3,6,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D973 : detFuel 9 M [1,3,6,7,8,9,10,11,12] 4 = D973v :=
  Eq.trans (layerStep 8 [1,3,6,7,8,9,10,11,12] 4)
    (Eq.trans (D973Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D557) (addE (mulE (Entry.off w366) D972) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D977vu6 : LPoly := [(9,w9),(8,w22),(7,w27),(605,w29),(7,w35),(8,w42),(9,w52),(36,w97),(1,w105),(1,w117),(1,w139),(8,w330),(-1,w352)]
def D977vu7 : LPoly := [(1,w7),(25,w9),(1,w20),(19,w22),(15,w27),(493,w29),(15,w35),(19,w42),(1,w46),(25,w52),(1,w55),(56,w97),(5,w105),(5,w117),(-1,w123),(6,w139),(-1,w142),(21,w330),(1,w338),(-5,w352),(1,w363),(1,w404)]
def D977vu8 : LPoly := [(1,w3),(4,w7),(23,w9),(1,w16),(3,w20),(14,w22),(10,w27),(170,w29),(10,w35),(14,w42),(3,w46),(1,w49),(23,w52),(4,w55),(1,w58),(35,w97),(7,w105),(6,w117),(-2,w123),(10,w139),(-3,w142),(1,w151),(1,w153),(20,w330),(3,w338),(-6,w352),(3,w363),(4,w404),(-1,w407),(-1,w416),(-1,w420)]
def D977vu9 : LPoly := [(1,w1),(1,w3),(2,w7),(6,w9),(1,w16),(1,w20),(2,w22),(2,w27),(17,w29),(2,w35),(2,w42),(1,w46),(1,w49),(6,w52),(2,w55),(1,w58),(1,w60),(6,w97),(2,w105),(1,w117),(4,w139),(-1,w142),(1,w151),(1,w153),(5,w330),(2,w338),(-1,w352),(2,w363),(3,w404),(-1,w407),(-1,w416),(-2,w420)]
def D977v : UPoly := [(2,[(1,w29)]),(3,[(17,w29)]),(4,[(112,w29),(1,w97)]),(5,[(1,w9),(1,w22),(1,w27),(363,w29),(1,w35),(1,w42),(1,w52),(10,w97),(1,w330)]),(6,D977vu6),(7,D977vu7),(8,D977vu8),(9,D977vu9)]
lemma D977Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,6,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,2,6,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D977 : detFuel 9 M [1,2,6,7,8,9,10,11,12] 4 = D977v :=
  Eq.trans (layerStep 8 [1,2,6,7,8,9,10,11,12] 4)
    (Eq.trans (D977Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D576) (addE (mulE (Entry.off w366) D976) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D985vu8 : LPoly := [(1,w0),(5,w2),(6,w6),(77,w8),(6,w12),(5,w15),(1,w18),(1,w21),(23,w28),(4,w34),(1,w41),(10,w96),(-3,w102),(1,w116),(1,w120),(4,w329),(-1,w335),(-1,w350),(-1,w358)]
def D985vu9 : LPoly := [(1,w0),(1,w2),(2,w6),(9,w8),(2,w12),(1,w15),(1,w18),(1,w21),(6,w28),(2,w34),(1,w41),(1,w45),(4,w96),(-1,w102),(1,w116),(1,w120),(3,w329),(-1,w335),(-1,w350),(-2,w358)]
def D985v : UPoly := [(3,[(1,w8)]),(4,[(14,w8)]),(5,[(72,w8),(1,w28)]),(6,[(1,w2),(1,w6),(168,w8),(1,w12),(1,w15),(9,w28),(1,w96)]),(7,[(5,w2),(5,w6),(178,w8),(5,w12),(5,w15),(25,w28),(1,w34),(6,w96),(-1,w102),(1,w329)]),(8,D985vu8),(9,D985vu9)]
lemma D985Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,3,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,3,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,2,3,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D985 : detFuel 9 M [1,2,3,7,8,9,10,11,12] 4 = D985v :=
  Eq.trans (layerStep 8 [1,2,3,7,8,9,10,11,12] 4)
    (Eq.trans (D985Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D604) (addE (mulE (Entry.off w366) D984) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D991vu8 : LPoly := [(-1,w3),(-4,w7),(-23,w9),(-1,w16),(-1,w20),(-5,w22),(-2,w27),(-61,w29),(-2,w35),(-5,w42),(-1,w46),(-20,w97),(-3,w105),(-3,w117),(1,w123),(-10,w330),(-1,w338),(3,w352),(-1,w363)]
def D991vu9 : LPoly := [(-1,w1),(-1,w3),(-2,w7),(-6,w9),(-1,w16),(-1,w22),(-7,w29),(-1,w42),(-5,w97),(-1,w105),(-1,w117),(-4,w330),(-1,w338),(1,w352),(-1,w363)]
def D991v : UPoly := [(3,[(-1,w29)]),(4,[(-14,w29)]),(5,[(-1,w9),(-71,w29),(-1,w97)]),(6,[(-9,w9),(-1,w22),(-1,w27),(-160,w29),(-1,w35),(-1,w42),(-8,w97),(-1,w330)]),(7,[(-1,w7),(-25,w9),(-5,w22),(-4,w27),(-158,w29),(-4,w35),(-5,w42),(-21,w97),(-1,w105),(-1,w117),(-6,w330),(1,w352)]),(8,D991vu8),(9,D991vu9)]
lemma D991Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,3,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,3,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,2,3,6,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D991 : detFuel 9 M [1,2,3,6,8,9,10,11,12] 4 = D991v :=
  Eq.trans (layerStep 8 [1,2,3,6,8,9,10,11,12] 4)
    (Eq.trans (D991Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D623) (addE (mulE (Entry.off w366) D990) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D999vu8 : LPoly := [(1,w4),(1,w5),(-3,w10),(10,w13),(-1,w23),(3,w25),(3,w30),(20,w36),(1,w91),(2,w94),(5,w98),(61,w106),(5,w113),(2,w124),(1,w132),(1,w331),(23,w339),(1,w346),(4,w364)]
def D999vu9 : LPoly := [(1,w4),(1,w5),(-1,w10),(4,w13),(1,w25),(1,w30),(5,w36),(1,w98),(7,w106),(1,w113),(1,w331),(6,w339),(1,w346),(2,w364),(1,w377)]
def D999v : UPoly := [(3,[(1,w106)]),(4,[(14,w106)]),(5,[(1,w36),(71,w106),(1,w339)]),(6,[(1,w13),(8,w36),(1,w94),(1,w98),(160,w106),(1,w113),(1,w124),(9,w339)]),(7,[(-1,w10),(6,w13),(1,w25),(1,w30),(21,w36),(4,w94),(5,w98),(158,w106),(5,w113),(4,w124),(25,w339),(1,w364)]),(8,D999vu8),(9,D999vu9)]
lemma D999Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,3,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,3,5,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [1,2,3,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,5,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D999 : detFuel 9 M [1,2,3,5,8,9,10,11,12] 4 = D999v :=
  Eq.trans (layerStep 8 [1,2,3,5,8,9,10,11,12] 4)
    (Eq.trans (D999Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D639) (addE (negE (mulE (Entry.off w106) D995)) (addE (mulE (Entry.off w366) D998) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1009vu7 : LPoly := [(1,w19),(1,w31),(-5,w37),(1,w43),(21,w47),(6,w107),(1,w118),(67,w125),(1,w133),(1,w332),(21,w340),(21,w354),(667,w366),(21,w378),(21,w392),(1,w400)]
def D1009vu8 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(4,w19),(3,w31),(-6,w37),(3,w43),(20,w47),(1,w99),(9,w107),(3,w118),(43,w125),(3,w133),(4,w332),(21,w340),(21,w354),(295,w366),(21,w378),(21,w392),(4,w400)]
def D1009vu9 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(2,w31),(-1,w37),(2,w43),(5,w47),(2,w99),(3,w107),(2,w118),(8,w125),(2,w133),(4,w332),(6,w340),(6,w354),(43,w366),(6,w378),(6,w392),(4,w400)]
def D1009v : UPoly := [(2,[(1,w366)]),(3,[(17,w366)]),(4,[(1,w125),(114,w366)]),(5,[(1,w47),(11,w125),(1,w340),(1,w354),(386,w366),(1,w378),(1,w392)]),(6,[(-1,w37),(8,w47),(1,w107),(42,w125),(8,w340),(8,w354),(701,w366),(8,w378),(8,w392)]),(7,D1009vu7),(8,D1009vu8),(9,D1009vu9)]
lemma D1009Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,4,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,4,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [1,2,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,2,4,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1009 : detFuel 9 M [1,2,4,7,8,9,10,11,12] 4 = D1009v :=
  Eq.trans (layerStep 8 [1,2,4,7,8,9,10,11,12] 4)
    (Eq.trans (D1009Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D482) (addE (mulE (Entry.diag 3) D943) (addE (mulE (Entry.off w366) D1008) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1015vu7 : LPoly := [(-1,w33),(-1,w39),(-1,w44),(5,w48),(-1,w57),(6,w61),(-5,w128),(1,w146),(25,w157),(-1,w343),(-6,w356),(-67,w371),(-1,w395),(6,w411),(6,w418),(296,w426),(6,w433),(6,w441)]
def D1015vu8 : LPoly := [(-4,w33),(-2,w39),(-3,w44),(7,w48),(1,w54),(-3,w57),(1,w59),(10,w61),(-1,w110),(-1,w119),(-5,w128),(4,w146),(1,w152),(23,w157),(1,w162),(-1,w334),(-3,w343),(-9,w356),(-43,w371),(-3,w395),(1,w406),(10,w411),(9,w418),(169,w426),(9,w433),(10,w441),(1,w446)]
def D1015vu9 : LPoly := [(-3,w33),(-1,w39),(-2,w44),(3,w48),(1,w54),(-1,w57),(1,w59),(4,w61),(-1,w101),(-1,w110),(-1,w119),(-1,w128),(1,w141),(2,w146),(1,w152),(6,w157),(1,w162),(-2,w334),(-2,w343),(-3,w356),(-8,w371),(-2,w395),(2,w406),(4,w411),(3,w418),(31,w426),(3,w433),(4,w441),(2,w446)]
def D1015v : UPoly := [(3,[(1,w426)]),(4,[(-1,w371),(15,w426)]),(5,[(1,w157),(-11,w371),(85,w426)]),(6,[(1,w48),(1,w61),(-1,w128),(9,w157),(-1,w356),(-42,w371),(1,w411),(1,w418),(228,w426),(1,w433),(1,w441)]),(7,D1015vu7),(8,D1015vu8),(9,D1015vu9)]
lemma D1015Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,4,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,4,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [1,2,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [1,2,4,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1015 : detFuel 9 M [1,2,4,6,8,9,10,11,12] 4 = D1015v :=
  Eq.trans (layerStep 8 [1,2,4,6,8,9,10,11,12] 4)
    (Eq.trans (D1015Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D530) (addE (mulE (Entry.diag 3) D962) (addE (mulE (Entry.off w366) D1014) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1020vu8 : LPoly := [(1,w11),(1,w14),(1,w17),(-4,w19),(-1,w31),(3,w37),(-1,w43),(-10,w47),(-4,w107),(-1,w118),(-23,w125),(-1,w133),(-1,w332),(-10,w340),(-9,w354),(-169,w366),(-9,w378),(-10,w392),(-1,w400)]
def D1020vu9 : LPoly := [(2,w11),(1,w14),(1,w17),(-3,w19),(-1,w31),(1,w37),(-1,w43),(-4,w47),(-1,w99),(-2,w107),(-1,w118),(-6,w125),(-1,w133),(-2,w332),(-4,w340),(-3,w354),(-31,w366),(-3,w378),(-4,w392),(-2,w400)]
def D1020v : UPoly := [(3,[(-1,w366)]),(4,[(-15,w366)]),(5,[(-1,w125),(-85,w366)]),(6,[(-1,w47),(-9,w125),(-1,w340),(-1,w354),(-228,w366),(-1,w378),(-1,w392)]),(7,[(-1,w19),(1,w37),(-6,w47),(-1,w107),(-25,w125),(-6,w340),(-6,w354),(-296,w366),(-6,w378),(-6,w392)]),(8,D1020vu8),(9,D1020vu9)]
lemma D1020Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [1,2,3,4,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w106) (D [2,3,4,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,2,3,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,4,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1020 : detFuel 9 M [1,2,3,4,8,9,10,11,12] 4 = D1020v :=
  Eq.trans (layerStep 8 [1,2,3,4,8,9,10,11,12] 4)
    (Eq.trans (D1020Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w106) D642) (addE (negE (mulE (Entry.diag 3) D995)) (addE (mulE (Entry.off w366) D1019) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1119vu6 : LPoly := [(-1,w328),(-1,w369),(8,w380),(-1,w394),(-37,w402),(-1,w488),(-42,w501),(-1,w597),(-1,w619),(-1,w631),(-36,w639),(1,w694),(1,w701),(228,w707),(1,w709),(1,w714)]
def D1119vu7 : LPoly := [(1,w312),(1,w316),(1,w325),(-6,w328),(-6,w369),(21,w380),(-5,w394),(-62,w402),(-6,w488),(-1,w496),(-67,w501),(-1,w506),(1,w594),(-6,w597),(1,w613),(-5,w619),(-5,w631),(-56,w639),(6,w694),(6,w701),(296,w707),(6,w709),(6,w714)]
def D1119vu8 : LPoly := [(5,w312),(4,w316),(3,w325),(-11,w328),(-10,w369),(19,w380),(-8,w394),(-45,w402),(-1,w480),(-9,w488),(-3,w496),(-43,w501),(-3,w506),(-1,w583),(-1,w585),(3,w594),(-10,w597),(2,w613),(-6,w619),(-7,w631),(-35,w639),(1,w690),(9,w694),(10,w701),(169,w707),(10,w709),(9,w714),(1,w716)]
def D1119vu9 : LPoly := [(5,w312),(3,w316),(2,w325),(-6,w328),(-4,w369),(3,w380),(-4,w394),(-10,w402),(-2,w480),(-3,w488),(-2,w496),(-8,w501),(-2,w506),(-1,w583),(-1,w585),(1,w594),(-4,w597),(-1,w619),(-2,w631),(-6,w639),(2,w690),(3,w694),(4,w701),(31,w707),(4,w709),(3,w714),(2,w716)]
def D1119v : UPoly := [(3,[(1,w707)]),(4,[(-1,w402),(-1,w501),(-1,w639),(15,w707)]),(5,[(1,w380),(-10,w402),(-11,w501),(-10,w639),(85,w707)]),(6,D1119vu6),(7,D1119vu7),(8,D1119vu8),(9,D1119vu9)]
lemma D1119Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,4,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (D [0,5,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [0,4,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,4,5,7,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1119 : detFuel 9 M [0,4,5,7,8,9,10,11,12] 4 = D1119v :=
  Eq.trans (layerStep 8 [0,4,5,7,8,9,10,11,12] 4)
    (Eq.trans (D1119Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D655) (addE (negE (mulE (Entry.diag 3) D1087)) (addE (mulE (Entry.off w106) D1111) (addE (mulE (Entry.off w366) D1118) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1161vu6 : LPoly := [(1,w374),(1,w382),(1,w397),(-8,w403),(1,w435),(-8,w448),(1,w503),(-9,w531),(1,w634),(-8,w640),(-8,w670),(-9,w708),(60,w728)]
def D1161vu7 : LPoly := [(8,w374),(6,w382),(6,w397),(-22,w403),(-1,w429),(6,w435),(-1,w443),(-22,w448),(5,w503),(-1,w522),(-25,w531),(-1,w616),(-1,w620),(6,w634),(-22,w640),(-1,w657),(-1,w665),(-21,w670),(-1,w702),(-25,w708),(1,w721),(1,w724),(118,w728),(1,w730),(1,w734)]
def D1161vu8 : LPoly := [(18,w374),(10,w382),(10,w397),(-24,w403),(-4,w429),(10,w435),(-3,w443),(-24,w448),(1,w490),(1,w497),(5,w503),(-4,w522),(-1,w526),(-23,w531),(-1,w535),(-4,w616),(-3,w620),(10,w634),(-24,w640),(1,w654),(-3,w657),(-3,w665),(-20,w670),(-1,w695),(-4,w702),(-23,w708),(-1,w715),(4,w721),(4,w724),(92,w728),(4,w730),(4,w734)]
def D1161vu9 : LPoly := [(1,w258),(10,w374),(5,w382),(5,w397),(-9,w403),(-2,w429),(3,w435),(-2,w443),(-8,w448),(1,w482),(1,w490),(1,w497),(1,w503),(-1,w516),(-2,w522),(-1,w526),(-6,w531),(-1,w535),(-2,w616),(-2,w620),(3,w634),(-8,w640),(-1,w657),(-1,w665),(-5,w670),(-1,w691),(-1,w695),(-2,w702),(-6,w708),(-1,w715),(1,w718),(2,w721),(2,w724),(22,w728),(2,w730),(2,w734),(1,w736)]
def D1161v : UPoly := [(4,[(1,w728)]),(5,[(-1,w403),(-1,w448),(-1,w531),(-1,w640),(-1,w670),(-1,w708),(13,w728)]),(6,D1161vu6),(7,D1161vu7),(8,D1161vu8),(9,D1161vu9)]
lemma D1161Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,4,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,6,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (D [0,5,6,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [0,4,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,4,5,6,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1161 : detFuel 9 M [0,4,5,6,8,9,10,11,12] 4 = D1161v :=
  Eq.trans (layerStep 8 [0,4,5,6,8,9,10,11,12] 4)
    (Eq.trans (D1161Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D756) (addE (negE (mulE (Entry.diag 3) D1144)) (addE (mulE (Entry.off w106) D1155) (addE (mulE (Entry.off w366) D1160) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1181vu6 : LPoly := [(1,w255),(-8,w265),(-1,w324),(-9,w368),(-1,w386),(-169,w393),(-1,w401),(-1,w440),(9,w593),(9,w612),(8,w623),(833,w630),(8,w638),(9,w642),(9,w662)]
def D1181vu7 : LPoly := [(-1,w228),(-1,w247),(5,w255),(-1,w261),(-21,w265),(-5,w324),(-1,w355),(-25,w368),(-5,w386),(-183,w393),(-5,w401),(-5,w440),(1,w588),(25,w593),(1,w604),(25,w612),(21,w623),(789,w630),(21,w638),(25,w642),(1,w645),(25,w662),(1,w667)]
def D1181vu8 : LPoly := [(1,w219),(1,w223),(1,w226),(-4,w228),(-3,w247),(6,w255),(-3,w261),(-20,w265),(-1,w311),(-1,w319),(-5,w324),(-4,w355),(-23,w368),(-7,w386),(-83,w393),(-7,w401),(-1,w424),(-5,w440),(-1,w445),(1,w582),(4,w588),(23,w593),(1,w599),(4,w604),(23,w612),(20,w623),(339,w630),(20,w638),(23,w642),(4,w645),(1,w651),(23,w662),(4,w667),(1,w671)]
def D1181vu9 : LPoly := [(2,w219),(1,w223),(1,w226),(-3,w228),(-2,w247),(1,w255),(-2,w261),(-5,w265),(-1,w302),(-1,w311),(-1,w319),(-1,w324),(-3,w355),(-5,w368),(-3,w386),(-11,w393),(-3,w401),(-1,w424),(-1,w440),(-1,w445),(1,w577),(1,w582),(2,w588),(6,w593),(1,w599),(3,w604),(5,w612),(6,w623),(48,w630),(6,w638),(5,w642),(3,w645),(1,w651),(6,w662),(2,w667),(1,w671),(1,w673)]
def D1181v : UPoly := [(2,[(1,w630)]),(3,[(-1,w393),(18,w630)]),(4,[(-14,w393),(127,w630)]),(5,[(-1,w265),(-1,w368),(-72,w393),(1,w593),(1,w612),(1,w623),(448,w630),(1,w638),(1,w642),(1,w662)]),(6,D1181vu6),(7,D1181vu7),(8,D1181vu8),(9,D1181vu9)]
lemma D1181Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,4,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,6,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (D [0,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,4,6,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1181 : detFuel 9 M [0,4,6,7,8,9,10,11,12] 4 = D1181v :=
  Eq.trans (layerStep 8 [0,4,6,7,8,9,10,11,12] 4)
    (Eq.trans (D1181Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D230) (addE (negE (mulE (Entry.diag 3) D1177)) (addE (mulE (Entry.off w366) D1180) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1213vu8 : LPoly := [(1,w300),(5,w307),(2,w318),(20,w322),(2,w327),(1,w362),(5,w390),(1,w399),(-1,w575),(-5,w580),(-6,w587),(-77,w591),(-6,w596),(-5,w598),(-1,w600),(-1,w609),(-23,w627),(-4,w636),(-1,w641)]
def D1213vu9 : LPoly := [(1,w300),(1,w307),(1,w318),(2,w322),(1,w327),(1,w362),(1,w390),(1,w399),(-1,w575),(-1,w580),(-2,w587),(-9,w591),(-2,w596),(-1,w598),(-1,w600),(-1,w609),(-6,w627),(-2,w636),(-1,w641),(-1,w644)]
def D1213v : UPoly := [(3,[(-1,w591)]),(4,[(1,w322),(-14,w591)]),(5,[(10,w322),(-72,w591),(-1,w627)]),(6,[(1,w307),(33,w322),(1,w390),(-1,w580),(-1,w587),(-168,w591),(-1,w596),(-1,w598),(-9,w627)]),(7,[(5,w307),(1,w318),(42,w322),(1,w327),(5,w390),(-5,w580),(-5,w587),(-178,w591),(-5,w596),(-5,w598),(-25,w627),(-1,w636)]),(8,D1213vu8),(9,D1213vu9)]
lemma D1213Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,3,4,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [0,3,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,3,4,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1213 : detFuel 9 M [0,3,4,7,8,9,10,11,12] 4 = D1213v :=
  Eq.trans (layerStep 8 [0,3,4,7,8,9,10,11,12] 4)
    (Eq.trans (D1213Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D343) (addE (mulE (Entry.diag 3) D1205) (addE (mulE (Entry.off w366) D1212) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1230vu7 : LPoly := [(-1,w228),(1,w255),(-6,w265),(-5,w324),(-6,w368),(-1,w386),(-62,w393),(-1,w401),(1,w588),(25,w593),(6,w612),(5,w623),(276,w630),(5,w638),(6,w642)]
def D1230vu8 : LPoly := [(1,w219),(1,w223),(1,w226),(-4,w228),(-1,w247),(3,w255),(-1,w261),(-10,w265),(-1,w311),(-1,w319),(-5,w324),(-1,w355),(-9,w368),(-2,w386),(-37,w393),(-2,w401),(1,w582),(4,w588),(23,w593),(1,w599),(1,w604),(9,w612),(6,w623),(153,w630),(6,w638),(9,w642),(1,w645)]
def D1230vu9 : LPoly := [(2,w219),(1,w223),(1,w226),(-3,w228),(-1,w247),(1,w255),(-1,w261),(-4,w265),(-1,w302),(-1,w311),(-1,w319),(-1,w324),(-1,w355),(-3,w368),(-1,w386),(-7,w393),(-1,w401),(1,w577),(1,w582),(2,w588),(6,w593),(1,w599),(1,w604),(3,w612),(2,w623),(29,w630),(2,w638),(3,w642),(1,w645)]
def D1230v : UPoly := [(3,[(1,w630)]),(4,[(-1,w393),(15,w630)]),(5,[(-11,w393),(1,w593),(84,w630)]),(6,[(-1,w265),(-1,w324),(-1,w368),(-41,w393),(9,w593),(1,w612),(1,w623),(220,w630),(1,w638),(1,w642)]),(7,D1230vu7),(8,D1230vu8),(9,D1230vu9)]
lemma D1230Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,3,4,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [0,3,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,3,4,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1230 : detFuel 9 M [0,3,4,6,8,9,10,11,12] 4 = D1230v :=
  Eq.trans (layerStep 8 [0,3,4,6,8,9,10,11,12] 4)
    (Eq.trans (D1230Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D387) (addE (mulE (Entry.diag 3) D1224) (addE (mulE (Entry.off w366) D1229) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1247vu7 : LPoly := [(1,w312),(1,w316),(1,w325),(-6,w328),(-1,w369),(6,w380),(-1,w394),(-22,w402),(-1,w488),(-25,w501),(1,w594),(-6,w597),(-1,w619),(-1,w631),(-21,w639),(1,w694),(1,w701),(118,w707),(1,w709),(1,w714)]
def D1247vu8 : LPoly := [(5,w312),(4,w316),(3,w325),(-11,w328),(-4,w369),(10,w380),(-3,w394),(-24,w402),(-4,w488),(-1,w496),(-23,w501),(-1,w506),(-1,w583),(-1,w585),(3,w594),(-10,w597),(1,w613),(-3,w619),(-3,w631),(-20,w639),(4,w694),(4,w701),(92,w707),(4,w709),(4,w714)]
def D1247vu9 : LPoly := [(5,w312),(3,w316),(2,w325),(-6,w328),(-2,w369),(3,w380),(-2,w394),(-8,w402),(-1,w480),(-2,w488),(-1,w496),(-6,w501),(-1,w506),(-1,w583),(-1,w585),(1,w594),(-4,w597),(-1,w619),(-1,w631),(-5,w639),(1,w690),(2,w694),(2,w701),(22,w707),(2,w709),(2,w714),(1,w716)]
def D1247v : UPoly := [(4,[(1,w707)]),(5,[(-1,w402),(-1,w501),(-1,w639),(13,w707)]),(6,[(-1,w328),(1,w380),(-8,w402),(-9,w501),(-1,w597),(-8,w639),(60,w707)]),(7,D1247vu7),(8,D1247vu8),(9,D1247vu9)]
lemma D1247Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,3,4,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,5,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [0,3,5,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,3,4,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,3,4,5,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1247 : detFuel 9 M [0,3,4,5,8,9,10,11,12] 4 = D1247v :=
  Eq.trans (layerStep 8 [0,3,4,5,8,9,10,11,12] 4)
    (Eq.trans (D1247Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D871) (addE (mulE (Entry.diag 3) D1240) (addE (negE (mulE (Entry.off w106) D1243)) (addE (mulE (Entry.off w366) D1246) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1253vu6 : LPoly := [(1,w222),(1,w239),(1,w246),(36,w254),(1,w301),(50,w309),(1,w332),(42,w340),(43,w354),(2698,w366),(43,w378),(42,w392),(1,w400),(50,w423),(1,w431),(36,w478),(1,w486),(1,w495),(1,w514)]
def D1253vu7 : LPoly := [(-1,w218),(6,w222),(-1,w235),(5,w239),(5,w246),(56,w254),(1,w293),(7,w301),(87,w309),(1,w323),(6,w332),(67,w340),(72,w354),(1983,w366),(72,w378),(67,w392),(6,w400),(1,w409),(87,w423),(7,w431),(1,w439),(56,w478),(5,w486),(5,w495),(-1,w499),(6,w514),(-1,w518)]
def D1253vu8 : LPoly := [(1,w209),(1,w211),(-3,w218),(10,w222),(-2,w235),(6,w239),(7,w246),(35,w254),(1,w288),(3,w293),(13,w301),(60,w309),(3,w323),(10,w332),(42,w340),(49,w354),(676,w366),(49,w378),(42,w392),(10,w400),(3,w409),(60,w423),(13,w431),(3,w439),(1,w444),(35,w478),(7,w486),(6,w495),(-2,w499),(10,w514),(-3,w518),(1,w525),(1,w527)]
def D1253vu9 : LPoly := [(1,w209),(1,w211),(-1,w218),(4,w222),(1,w239),(2,w246),(6,w254),(2,w288),(2,w293),(5,w301),(13,w309),(2,w323),(4,w332),(7,w340),(11,w354),(77,w366),(11,w378),(7,w392),(4,w400),(2,w409),(13,w423),(5,w431),(2,w439),(2,w444),(6,w478),(2,w486),(1,w495),(4,w514),(-1,w518),(1,w525),(1,w527)]
def D1253v : UPoly := [(1,[(1,w366)]),(2,[(21,w366)]),(3,[(178,w366)]),(4,[(1,w254),(1,w309),(1,w340),(1,w354),(786,w366),(1,w378),(1,w392),(1,w423),(1,w478)]),(5,[(10,w254),(12,w309),(11,w340),(11,w354),(1945,w366),(11,w378),(11,w392),(12,w423),(10,w478)]),(6,D1253vu6),(7,D1253vu7),(8,D1253vu8),(9,D1253vu9)]
lemma D1253Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [5,6,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,5,6,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1253 : detFuel 9 M [0,5,6,7,8,9,10,11,12] 4 = D1253v :=
  Eq.trans (layerStep 8 [0,5,6,7,8,9,10,11,12] 4)
    (Eq.trans (D1253Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D163) (addE (negE (mulE (Entry.off w106) D1177)) (addE (mulE (Entry.off w366) D1252) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1257vu7 : LPoly := [(-1,w286),(-15,w291),(-20,w299),(-518,w306),(-20,w314),(-15,w321),(-1,w326),(-1,w337),(-87,w361),(-7,w376),(-1,w389),(-6,w476),(1,w484)]
def D1257vu8 : LPoly := [(-3,w286),(-11,w291),(-18,w299),(-191,w306),(-18,w314),(-11,w321),(-3,w326),(-3,w337),(-60,w361),(-13,w376),(-3,w389),(-1,w398),(-10,w476),(3,w484),(-1,w494),(-1,w498)]
def D1257vu9 : LPoly := [(-2,w286),(-2,w291),(-5,w299),(-20,w306),(-5,w314),(-2,w321),(-2,w326),(-2,w337),(-13,w361),(-5,w376),(-2,w389),(-2,w398),(-4,w476),(1,w484),(-1,w494),(-1,w498)]
def D1257v : UPoly := [(2,[(-1,w306)]),(3,[(-17,w306)]),(4,[(-112,w306),(-1,w361)]),(5,[(-1,w291),(-1,w299),(-364,w306),(-1,w314),(-1,w321),(-12,w361)]),(6,[(-7,w291),(-8,w299),(-614,w306),(-8,w314),(-7,w321),(-50,w361),(-1,w376),(-1,w476)]),(7,D1257vu7),(8,D1257vu8),(9,D1257vu9)]
lemma D1257Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,3,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w106) (D [0,3,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,3,5,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1257 : detFuel 9 M [0,3,5,7,8,9,10,11,12] 4 = D1257v :=
  Eq.trans (layerStep 8 [0,3,5,7,8,9,10,11,12] 4)
    (Eq.trans (D1257Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D319) (addE (mulE (Entry.off w106) D1205) (addE (mulE (Entry.off w366) D1256) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1261vu7 : LPoly := [(-1,w218),(6,w222),(1,w239),(1,w246),(21,w254),(1,w293),(7,w301),(87,w309),(1,w323),(1,w332),(20,w340),(19,w354),(723,w366),(19,w378),(20,w392),(1,w400),(21,w478),(1,w486),(1,w495)]
def D1261vu8 : LPoly := [(1,w209),(1,w211),(-3,w218),(10,w222),(-1,w235),(3,w239),(3,w246),(20,w254),(1,w288),(3,w293),(13,w301),(60,w309),(3,w323),(3,w332),(17,w340),(14,w354),(300,w366),(14,w378),(17,w392),(3,w400),(20,w478),(3,w486),(3,w495),(-1,w499)]
def D1261vu9 : LPoly := [(1,w209),(1,w211),(-1,w218),(4,w222),(1,w239),(1,w246),(5,w254),(2,w288),(2,w293),(5,w301),(13,w309),(2,w323),(1,w332),(4,w340),(3,w354),(44,w366),(3,w378),(4,w392),(1,w400),(5,w478),(1,w486),(1,w495)]
def D1261v : UPoly := [(2,[(1,w366)]),(3,[(18,w366)]),(4,[(1,w309),(126,w366)]),(5,[(1,w254),(12,w309),(1,w340),(1,w354),(437,w366),(1,w378),(1,w392),(1,w478)]),(6,[(1,w222),(8,w254),(1,w301),(50,w309),(8,w340),(8,w354),(791,w366),(8,w378),(8,w392),(8,w478)]),(7,D1261vu7),(8,D1261vu8),(9,D1261vu9)]
lemma D1261Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,3,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w106) (D [0,3,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,3,5,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1261 : detFuel 9 M [0,3,5,6,8,9,10,11,12] 4 = D1261v :=
  Eq.trans (layerStep 8 [0,3,5,6,8,9,10,11,12] 4)
    (Eq.trans (D1261Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D376) (addE (mulE (Entry.off w106) D1224) (addE (mulE (Entry.off w366) D1260) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1294vu7 : LPoly := [(1,w218),(-6,w222),(1,w235),(-5,w239),(-5,w246),(-56,w254),(-1,w332),(-15,w340),(-21,w354),(-616,w366),(-21,w378),(-15,w392),(-1,w400)]
def D1294vu8 : LPoly := [(-1,w209),(-1,w211),(3,w218),(-10,w222),(2,w235),(-6,w239),(-7,w246),(-35,w254),(-3,w332),(-12,w340),(-21,w354),(-267,w366),(-21,w378),(-12,w392),(-3,w400)]
def D1294vu9 : LPoly := [(-1,w209),(-1,w211),(1,w218),(-4,w222),(-1,w239),(-2,w246),(-6,w254),(-2,w332),(-3,w340),(-6,w354),(-40,w366),(-6,w378),(-3,w392),(-2,w400)]
def D1294v : UPoly := [(2,[(-1,w366)]),(3,[(-17,w366)]),(4,[(-1,w254),(-113,w366)]),(5,[(-10,w254),(-1,w340),(-1,w354),(-376,w366),(-1,w378),(-1,w392)]),(6,[(-1,w222),(-1,w239),(-1,w246),(-36,w254),(-7,w340),(-8,w354),(-666,w366),(-8,w378),(-7,w392)]),(7,D1294vu7),(8,D1294vu8),(9,D1294vu9)]
lemma D1294Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,5,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w106) (D [0,2,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,2,5,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1294 : detFuel 9 M [0,2,5,7,8,9,10,11,12] 4 = D1294v :=
  Eq.trans (layerStep 8 [0,2,5,7,8,9,10,11,12] 4)
    (Eq.trans (D1294Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D458) (addE (mulE (Entry.off w106) D1286) (addE (mulE (Entry.off w366) D1293) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1311vu7 : LPoly := [(-1,w236),(-1,w240),(5,w248),(-16,w256),(-1,w271),(-1,w274),(-21,w278),(1,w343),(6,w356),(62,w371),(1,w395),(-5,w411),(-6,w418),(-276,w426),(-6,w433),(-5,w441)]
def D1311vu8 : LPoly := [(-3,w236),(-2,w240),(7,w248),(-14,w256),(1,w269),(-3,w271),(-3,w274),(-20,w278),(1,w334),(2,w343),(9,w356),(37,w371),(2,w395),(-1,w406),(-6,w411),(-9,w418),(-153,w426),(-9,w433),(-6,w441),(-1,w446)]
def D1311vu9 : LPoly := [(-1,w236),(-1,w240),(2,w248),(-4,w256),(-1,w271),(-1,w274),(-5,w278),(1,w334),(1,w343),(3,w356),(7,w371),(1,w395),(-1,w406),(-2,w411),(-3,w418),(-29,w426),(-3,w433),(-2,w441),(-1,w446)]
def D1311v : UPoly := [(3,[(-1,w426)]),(4,[(1,w371),(-15,w426)]),(5,[(-1,w256),(-1,w278),(11,w371),(-84,w426)]),(6,[(1,w248),(-7,w256),(-8,w278),(1,w356),(41,w371),(-1,w411),(-1,w418),(-220,w426),(-1,w433),(-1,w441)]),(7,D1311vu7),(8,D1311vu8),(9,D1311vu9)]
lemma D1311Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,5,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w106) (D [0,2,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,2,5,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1311 : detFuel 9 M [0,2,5,6,8,9,10,11,12] 4 = D1311v :=
  Eq.trans (layerStep 8 [0,2,5,6,8,9,10,11,12] 4)
    (Eq.trans (D1311Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D517) (addE (mulE (Entry.off w106) D1305) (addE (mulE (Entry.off w366) D1310) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1316vu7 : LPoly := [(-5,w206),(-5,w212),(-178,w215),(-5,w221),(-5,w224),(-25,w243),(-1,w251),(35,w298),(4,w305),(4,w317),(-1,w320),(-16,w351),(5,w360),(-1,w384),(-1,w388)]
def D1316vu8 : LPoly := [(-1,w202),(-5,w206),(-6,w212),(-77,w215),(-6,w221),(-5,w224),(-1,w227),(-1,w232),(-23,w243),(-4,w251),(-1,w259),(15,w298),(4,w305),(3,w317),(-1,w320),(-14,w351),(7,w360),(-2,w384),(-3,w388)]
def D1316vu9 : LPoly := [(-1,w202),(-1,w206),(-2,w212),(-9,w215),(-2,w221),(-1,w224),(-1,w227),(-1,w232),(-6,w243),(-2,w251),(-1,w259),(-1,w263),(1,w298),(1,w305),(-4,w351),(2,w360),(-1,w384),(-1,w388)]
def D1316v : UPoly := [(3,[(-1,w215)]),(4,[(-14,w215),(1,w298)]),(5,[(-72,w215),(-1,w243),(9,w298),(-1,w351)]),(6,[(-1,w206),(-1,w212),(-168,w215),(-1,w221),(-1,w224),(-9,w243),(28,w298),(1,w305),(1,w317),(-7,w351),(1,w360)]),(7,D1316vu7),(8,D1316vu8),(9,D1316vu9)]
lemma D1316Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,3,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,6,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,3,6,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1316 : detFuel 9 M [0,3,6,7,8,9,10,11,12] 4 = D1316v :=
  Eq.trans (layerStep 8 [0,3,6,7,8,9,10,11,12] 4)
    (Eq.trans (D1316Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D557) (addE (mulE (Entry.off w366) D1315) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D1320vu7 : LPoly := [(1,w213),(25,w217),(1,w230),(19,w234),(15,w241),(493,w245),(15,w253),(19,w260),(1,w264),(25,w273),(1,w277),(56,w353),(5,w365),(5,w385),(-1,w391),(6,w417),(-1,w422)]
def D1320vu8 : LPoly := [(1,w208),(4,w213),(23,w217),(1,w225),(3,w230),(14,w234),(10,w241),(170,w245),(10,w253),(14,w260),(3,w264),(1,w268),(23,w273),(4,w277),(1,w280),(35,w353),(7,w365),(6,w385),(-2,w391),(10,w417),(-3,w422),(1,w436),(1,w438)]
def D1320vu9 : LPoly := [(1,w204),(1,w208),(2,w213),(6,w217),(1,w225),(1,w230),(2,w234),(2,w241),(17,w245),(2,w253),(2,w260),(1,w264),(1,w268),(6,w273),(2,w277),(1,w280),(1,w282),(6,w353),(2,w365),(1,w385),(4,w417),(-1,w422),(1,w436),(1,w438)]
def D1320v : UPoly := [(2,[(1,w245)]),(3,[(17,w245)]),(4,[(112,w245),(1,w353)]),(5,[(1,w217),(1,w234),(1,w241),(363,w245),(1,w253),(1,w260),(1,w273),(10,w353)]),(6,[(9,w217),(8,w234),(7,w241),(605,w245),(7,w253),(8,w260),(9,w273),(36,w353),(1,w365),(1,w385),(1,w417)]),(7,D1320vu7),(8,D1320vu8),(9,D1320vu9)]
lemma D1320Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,6,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,2,6,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1320 : detFuel 9 M [0,2,6,7,8,9,10,11,12] 4 = D1320v :=
  Eq.trans (layerStep 8 [0,2,6,7,8,9,10,11,12] 4)
    (Eq.trans (D1320Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D576) (addE (mulE (Entry.off w366) D1319) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D1328vu8 : LPoly := [(1,w202),(5,w206),(6,w212),(77,w215),(6,w221),(5,w224),(1,w227),(1,w232),(23,w243),(4,w251),(1,w259),(10,w351),(-3,w360),(1,w384),(1,w388)]
def D1328vu9 : LPoly := [(1,w202),(1,w206),(2,w212),(9,w215),(2,w221),(1,w224),(1,w227),(1,w232),(6,w243),(2,w251),(1,w259),(1,w263),(4,w351),(-1,w360),(1,w384),(1,w388)]
def D1328v : UPoly := [(3,[(1,w215)]),(4,[(14,w215)]),(5,[(72,w215),(1,w243)]),(6,[(1,w206),(1,w212),(168,w215),(1,w221),(1,w224),(9,w243),(1,w351)]),(7,[(5,w206),(5,w212),(178,w215),(5,w221),(5,w224),(25,w243),(1,w251),(6,w351),(-1,w360)]),(8,D1328vu8),(9,D1328vu9)]
lemma D1328Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,3,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,2,3,7,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1328 : detFuel 9 M [0,2,3,7,8,9,10,11,12] 4 = D1328v :=
  Eq.trans (layerStep 8 [0,2,3,7,8,9,10,11,12] 4)
    (Eq.trans (D1328Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D604) (addE (mulE (Entry.off w366) D1327) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D1334vu8 : LPoly := [(-1,w208),(-4,w213),(-23,w217),(-1,w225),(-1,w230),(-5,w234),(-2,w241),(-61,w245),(-2,w253),(-5,w260),(-1,w264),(-20,w353),(-3,w365),(-3,w385),(1,w391)]
def D1334v : UPoly := [(3,[(-1,w245)]),(4,[(-14,w245)]),(5,[(-1,w217),(-71,w245),(-1,w353)]),(6,[(-9,w217),(-1,w234),(-1,w241),(-160,w245),(-1,w253),(-1,w260),(-8,w353)]),(7,[(-1,w213),(-25,w217),(-5,w234),(-4,w241),(-158,w245),(-4,w253),(-5,w260),(-21,w353),(-1,w365),(-1,w385)]),(8,D1334vu8),(9,[(-1,w204),(-1,w208),(-2,w213),(-6,w217),(-1,w225),(-1,w234),(-7,w245),(-1,w260),(-5,w353),(-1,w365),(-1,w385)])]
lemma D1334Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,3,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,2,3,6,9,10,11,12] 5)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1334 : detFuel 9 M [0,2,3,6,8,9,10,11,12] 4 = D1334v :=
  Eq.trans (layerStep 8 [0,2,3,6,8,9,10,11,12] 4)
    (Eq.trans (D1334Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D623) (addE (mulE (Entry.off w366) D1333) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D1342vu8 : LPoly := [(1,w209),(1,w211),(-3,w218),(10,w222),(-1,w235),(3,w239),(3,w246),(20,w254),(1,w332),(6,w340),(9,w354),(153,w366),(9,w378),(6,w392),(1,w400)]
def D1342vu9 : LPoly := [(1,w209),(1,w211),(-1,w218),(4,w222),(1,w239),(1,w246),(5,w254),(1,w332),(2,w340),(3,w354),(29,w366),(3,w378),(2,w392),(1,w400)]
def D1342v : UPoly := [(3,[(1,w366)]),(4,[(15,w366)]),(5,[(1,w254),(84,w366)]),(6,[(1,w222),(8,w254),(1,w340),(1,w354),(220,w366),(1,w378),(1,w392)]),(7,[(-1,w218),(6,w222),(1,w239),(1,w246),(21,w254),(5,w340),(6,w354),(276,w366),(6,w378),(5,w392)]),(8,D1342vu8),(9,D1342vu9)]
lemma D1342Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,3,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,5,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,2,3,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,5,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1342 : detFuel 9 M [0,2,3,5,8,9,10,11,12] 4 = D1342v :=
  Eq.trans (layerStep 8 [0,2,3,5,8,9,10,11,12] 4)
    (Eq.trans (D1342Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D639) (addE (negE (mulE (Entry.off w106) D1338)) (addE (mulE (Entry.off w366) D1341) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1352vu7 : LPoly := [(1,w228),(1,w247),(-5,w255),(1,w261),(21,w265),(6,w368),(1,w386),(67,w393),(1,w401),(-6,w612),(-6,w623),(-296,w630),(-6,w638),(-6,w642)]
def D1352vu8 : LPoly := [(-1,w219),(-1,w223),(-1,w226),(4,w228),(3,w247),(-6,w255),(3,w261),(20,w265),(1,w355),(9,w368),(3,w386),(43,w393),(3,w401),(-1,w604),(-9,w612),(-10,w623),(-169,w630),(-10,w638),(-9,w642),(-1,w645)]
def D1352vu9 : LPoly := [(-2,w219),(-1,w223),(-1,w226),(3,w228),(2,w247),(-1,w255),(2,w261),(5,w265),(2,w355),(3,w368),(2,w386),(8,w393),(2,w401),(-2,w604),(-3,w612),(-4,w623),(-31,w630),(-4,w638),(-3,w642),(-2,w645)]
def D1352v : UPoly := [(3,[(-1,w630)]),(4,[(1,w393),(-15,w630)]),(5,[(1,w265),(11,w393),(-85,w630)]),(6,[(-1,w255),(8,w265),(1,w368),(42,w393),(-1,w612),(-1,w623),(-228,w630),(-1,w638),(-1,w642)]),(7,D1352vu7),(8,D1352vu8),(9,D1352vu9)]
lemma D1352Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,4,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,4,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [0,2,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,2,4,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1352 : detFuel 9 M [0,2,4,7,8,9,10,11,12] 4 = D1352v :=
  Eq.trans (layerStep 8 [0,2,4,7,8,9,10,11,12] 4)
    (Eq.trans (D1352Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D482) (addE (mulE (Entry.diag 3) D1286) (addE (mulE (Entry.off w366) D1351) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1358vu7 : LPoly := [(-1,w249),(-1,w257),(-1,w262),(5,w266),(-1,w279),(6,w283),(-5,w396),(1,w428),(25,w442),(1,w624),(25,w633),(-1,w653),(-1,w659),(-118,w664),(-1,w669),(-1,w672)]
def D1358vu8 : LPoly := [(-4,w249),(-2,w257),(-3,w262),(7,w266),(1,w275),(-3,w279),(1,w281),(10,w283),(-1,w373),(-1,w387),(-5,w396),(4,w428),(1,w437),(23,w442),(1,w447),(1,w615),(4,w624),(23,w633),(1,w643),(-4,w653),(-4,w659),(-92,w664),(-4,w669),(-4,w672)]
def D1358vu9 : LPoly := [(-3,w249),(-1,w257),(-2,w262),(3,w266),(1,w275),(-1,w279),(1,w281),(4,w283),(-1,w357),(-1,w373),(-1,w387),(-1,w396),(1,w419),(2,w428),(1,w437),(6,w442),(1,w447),(1,w606),(1,w615),(2,w624),(6,w633),(1,w643),(-1,w648),(-2,w653),(-2,w659),(-22,w664),(-2,w669),(-2,w672),(-1,w674)]
def D1358v : UPoly := [(4,[(-1,w664)]),(5,[(1,w442),(1,w633),(-13,w664)]),(6,[(1,w266),(1,w283),(-1,w396),(9,w442),(9,w633),(-60,w664)]),(7,D1358vu7),(8,D1358vu8),(9,D1358vu9)]
lemma D1358Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,4,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,4,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.diag 3) (D [0,2,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,2,4,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1358 : detFuel 9 M [0,2,4,6,8,9,10,11,12] 4 = D1358v :=
  Eq.trans (layerStep 8 [0,2,4,6,8,9,10,11,12] 4)
    (Eq.trans (D1358Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D530) (addE (mulE (Entry.diag 3) D1305) (addE (mulE (Entry.off w366) D1357) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1363vu8 : LPoly := [(1,w219),(1,w223),(1,w226),(-4,w228),(-1,w247),(3,w255),(-1,w261),(-10,w265),(-4,w368),(-1,w386),(-23,w393),(-1,w401),(4,w612),(4,w623),(92,w630),(4,w638),(4,w642)]
def D1363vu9 : LPoly := [(2,w219),(1,w223),(1,w226),(-3,w228),(-1,w247),(1,w255),(-1,w261),(-4,w265),(-1,w355),(-2,w368),(-1,w386),(-6,w393),(-1,w401),(1,w604),(2,w612),(2,w623),(22,w630),(2,w638),(2,w642),(1,w645)]
def D1363v : UPoly := [(4,[(1,w630)]),(5,[(-1,w393),(13,w630)]),(6,[(-1,w265),(-9,w393),(60,w630)]),(7,[(-1,w228),(1,w255),(-6,w265),(-1,w368),(-25,w393),(1,w612),(1,w623),(118,w630),(1,w638),(1,w642)]),(8,D1363vu8),(9,D1363vu9)]
lemma D1363Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,2,3,4,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,4,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (D [0,2,3,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,4,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1363 : detFuel 9 M [0,2,3,4,8,9,10,11,12] 4 = D1363v :=
  Eq.trans (layerStep 8 [0,2,3,4,8,9,10,11,12] 4)
    (Eq.trans (D1363Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D642) (addE (negE (mulE (Entry.diag 3) D1338)) (addE (mulE (Entry.off w366) D1362) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1398vu8 : LPoly := [(-1,w294),(-1,w296),(3,w310),(-10,w315),(2,w341),(-6,w347),(-7,w367),(-35,w379),(1,w468),(9,w472),(10,w479),(169,w487),(10,w492),(9,w500),(1,w505)]
def D1398vu9 : LPoly := [(-1,w294),(-1,w296),(1,w310),(-4,w315),(-1,w347),(-2,w367),(-6,w379),(2,w468),(3,w472),(4,w479),(31,w487),(4,w492),(3,w500),(2,w505)]
def D1398v : UPoly := [(3,[(1,w487)]),(4,[(-1,w379),(15,w487)]),(5,[(-10,w379),(85,w487)]),(6,[(-1,w315),(-1,w347),(-1,w367),(-36,w379),(1,w472),(1,w479),(228,w487),(1,w492),(1,w500)]),(7,[(1,w310),(-6,w315),(1,w341),(-5,w347),(-5,w367),(-56,w379),(6,w472),(6,w479),(296,w487),(6,w492),(6,w500)]),(8,D1398vu8),(9,D1398vu9)]
lemma D1398Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,5,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,5,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [0,1,7,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,1,5,7,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1398 : detFuel 9 M [0,1,5,7,8,9,10,11,12] 4 = D1398v :=
  Eq.trans (layerStep 8 [0,1,5,7,8,9,10,11,12] 4)
    (Eq.trans (D1398Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D719) (addE (negE (mulE (Entry.off w106) D1087)) (addE (mulE (Entry.off w106) D1390) (addE (mulE (Entry.off w366) D1397) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1415vu7 : LPoly := [(-1,w344),(-1,w348),(6,w372),(-22,w381),(-1,w415),(-1,w427),(-21,w434),(-1,w481),(-25,w489),(1,w512),(1,w515),(118,w521),(1,w524),(1,w530)]
def D1415vu8 : LPoly := [(-4,w344),(-3,w348),(10,w372),(-24,w381),(1,w412),(-3,w415),(-3,w427),(-20,w434),(-1,w473),(-4,w481),(-23,w489),(-1,w502),(4,w512),(4,w515),(92,w521),(4,w524),(4,w530)]
def D1415vu9 : LPoly := [(-2,w344),(-2,w348),(3,w372),(-8,w381),(-1,w415),(-1,w427),(-5,w434),(-1,w469),(-1,w473),(-2,w481),(-6,w489),(-1,w502),(1,w509),(2,w512),(2,w515),(22,w521),(2,w524),(2,w530),(1,w534)]
def D1415v : UPoly := [(4,[(1,w521)]),(5,[(-1,w381),(-1,w434),(-1,w489),(13,w521)]),(6,[(1,w372),(-8,w381),(-8,w434),(-9,w489),(60,w521)]),(7,D1415vu7),(8,D1415vu8),(9,D1415vu9)]
lemma D1415Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,5,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,5,6,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,5,6,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w106) (D [0,1,6,8,9,10,11,12] 5)) (addUP (mulEntry (Entry.off w366) (D [0,1,5,6,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1415 : detFuel 9 M [0,1,5,6,8,9,10,11,12] 4 = D1415v :=
  Eq.trans (layerStep 8 [0,1,5,6,8,9,10,11,12] 4)
    (Eq.trans (D1415Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D781) (addE (negE (mulE (Entry.off w106) D1144)) (addE (mulE (Entry.off w106) D1409) (addE (mulE (Entry.off w366) D1414) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1420vu8 : LPoly := [(1,w293),(4,w301),(23,w309),(1,w323),(4,w332),(23,w340),(20,w354),(339,w366),(20,w378),(23,w392),(4,w400),(1,w409),(23,w423),(4,w431),(1,w439)]
def D1420vu9 : LPoly := [(1,w288),(1,w293),(2,w301),(6,w309),(1,w323),(3,w332),(5,w340),(6,w354),(48,w366),(6,w378),(5,w392),(3,w400),(1,w409),(6,w423),(2,w431),(1,w439),(1,w444)]
def D1420v : UPoly := [(2,[(1,w366)]),(3,[(18,w366)]),(4,[(127,w366)]),(5,[(1,w309),(1,w340),(1,w354),(448,w366),(1,w378),(1,w392),(1,w423)]),(6,[(9,w309),(9,w340),(8,w354),(833,w366),(8,w378),(9,w392),(9,w423)]),(7,[(1,w301),(25,w309),(1,w332),(25,w340),(21,w354),(789,w366),(21,w378),(25,w392),(1,w400),(25,w423),(1,w431)]),(8,D1420vu8),(9,D1420vu9)]
lemma D1420Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,6,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,6,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,1,6,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1420 : detFuel 9 M [0,1,6,7,8,9,10,11,12] 4 = D1420v :=
  Eq.trans (layerStep 8 [0,1,6,7,8,9,10,11,12] 4)
    (Eq.trans (D1420Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D814) (addE (negE (mulE (Entry.off w106) D1177)) (addE (mulE (Entry.off w366) D1419) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1428v : UPoly := [(3,[(1,w306)]),(4,[(14,w306)]),(5,[(72,w306),(1,w361)]),(6,[(1,w291),(1,w299),(168,w306),(1,w314),(1,w321),(9,w361)]),(7,[(5,w291),(5,w299),(178,w306),(5,w314),(5,w321),(25,w361),(1,w376)]),(8,[(1,w286),(5,w291),(6,w299),(77,w306),(6,w314),(5,w321),(1,w326),(1,w337),(23,w361),(4,w376),(1,w389)]),(9,[(1,w286),(1,w291),(2,w299),(9,w306),(2,w314),(1,w321),(1,w326),(1,w337),(6,w361),(2,w376),(1,w389),(1,w398)])]
lemma D1428Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,3,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,3,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,3,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,1,3,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1428 : detFuel 9 M [0,1,3,7,8,9,10,11,12] 4 = D1428v :=
  Eq.trans (layerStep 8 [0,1,3,7,8,9,10,11,12] 4)
    (Eq.trans (D1428Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D842) (addE (negE (mulE (Entry.off w106) D1205)) (addE (mulE (Entry.off w366) D1427) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1434v : UPoly := [(3,[(-1,w366)]),(4,[(-15,w366)]),(5,[(-1,w309),(-84,w366)]),(6,[(-9,w309),(-1,w340),(-1,w354),(-220,w366),(-1,w378),(-1,w392)]),(7,[(-1,w301),(-25,w309),(-6,w340),(-5,w354),(-276,w366),(-5,w378),(-6,w392)]),(8,[(-1,w293),(-4,w301),(-23,w309),(-1,w323),(-1,w332),(-9,w340),(-6,w354),(-153,w366),(-6,w378),(-9,w392),(-1,w400)]),(9,[(-1,w288),(-1,w293),(-2,w301),(-6,w309),(-1,w323),(-1,w332),(-3,w340),(-2,w354),(-29,w366),(-2,w378),(-3,w392),(-1,w400)])]
lemma D1434Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,3,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,3,6,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,3,6,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,1,3,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1434 : detFuel 9 M [0,1,3,6,8,9,10,11,12] 4 = D1434v :=
  Eq.trans (layerStep 8 [0,1,3,6,8,9,10,11,12] 4)
    (Eq.trans (D1434Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D861) (addE (negE (mulE (Entry.off w106) D1224)) (addE (mulE (Entry.off w366) D1433) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1442vu8 : LPoly := [(1,w294),(1,w296),(-3,w310),(10,w315),(-1,w341),(3,w347),(3,w367),(20,w379),(-4,w472),(-4,w479),(-92,w487),(-4,w492),(-4,w500)]
def D1442vu9 : LPoly := [(1,w294),(1,w296),(-1,w310),(4,w315),(1,w347),(1,w367),(5,w379),(-1,w468),(-2,w472),(-2,w479),(-22,w487),(-2,w492),(-2,w500),(-1,w505)]
def D1442v : UPoly := [(4,[(-1,w487)]),(5,[(1,w379),(-13,w487)]),(6,[(1,w315),(8,w379),(-60,w487)]),(7,[(-1,w310),(6,w315),(1,w347),(1,w367),(21,w379),(-1,w472),(-1,w479),(-118,w487),(-1,w492),(-1,w500)]),(8,D1442vu8),(9,D1442vu9)]
lemma D1442Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,3,5,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,3,5,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,3,5,8,9,10,11,12] 5))) (addUP (negUP (mulEntry (Entry.off w106) (D [0,1,3,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,1,3,5,9,10,11,12] 5)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1442 : detFuel 9 M [0,1,3,5,8,9,10,11,12] 4 = D1442v :=
  Eq.trans (layerStep 8 [0,1,3,5,8,9,10,11,12] 4)
    (Eq.trans (D1442Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D880) (addE (negE (mulE (Entry.off w106) D1240)) (addE (negE (mulE (Entry.off w106) D1438)) (addE (mulE (Entry.off w366) D1441) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1452v : UPoly := [(3,[(1,w366)]),(4,[(15,w366)]),(5,[(85,w366)]),(6,[(1,w340),(1,w354),(228,w366),(1,w378),(1,w392)]),(7,[(6,w340),(6,w354),(296,w366),(6,w378),(6,w392)]),(8,[(1,w332),(9,w340),(10,w354),(169,w366),(10,w378),(9,w392),(1,w400)]),(9,[(2,w332),(3,w340),(4,w354),(31,w366),(4,w378),(3,w392),(2,w400)])]
lemma D1452Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,2,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,2,7,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,2,7,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,1,2,7,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1452 : detFuel 9 M [0,1,2,7,8,9,10,11,12] 4 = D1452v :=
  Eq.trans (layerStep 8 [0,1,2,7,8,9,10,11,12] 4)
    (Eq.trans (D1452Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D943) (addE (negE (mulE (Entry.off w106) D1286)) (addE (mulE (Entry.off w366) D1451) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1458v : UPoly := [(4,[(1,w426)]),(5,[(-1,w371),(13,w426)]),(6,[(-9,w371),(60,w426)]),(7,[(-1,w356),(-25,w371),(1,w411),(1,w418),(118,w426),(1,w433),(1,w441)]),(8,[(-1,w343),(-4,w356),(-23,w371),(-1,w395),(4,w411),(4,w418),(92,w426),(4,w433),(4,w441)]),(9,[(-1,w334),(-1,w343),(-2,w356),(-6,w371),(-1,w395),(1,w406),(2,w411),(2,w418),(22,w426),(2,w433),(2,w441),(1,w446)])]
lemma D1458Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,2,6,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,2,6,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,2,6,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,1,2,6,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1458 : detFuel 9 M [0,1,2,6,8,9,10,11,12] 4 = D1458v :=
  Eq.trans (layerStep 8 [0,1,2,6,8,9,10,11,12] 4)
    (Eq.trans (D1458Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D962) (addE (negE (mulE (Entry.off w106) D1305)) (addE (mulE (Entry.off w366) D1457) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1463v : UPoly := [(4,[(1,w366)]),(5,[(13,w366)]),(6,[(60,w366)]),(7,[(1,w340),(1,w354),(118,w366),(1,w378),(1,w392)]),(8,[(4,w340),(4,w354),(92,w366),(4,w378),(4,w392)]),(9,[(1,w332),(2,w340),(2,w354),(22,w366),(2,w378),(2,w392),(1,w400)])]
lemma D1463Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 4 [] [0,1,2,3,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,2,3,8,9,10,11,12] 5)) (addUP (negUP (mulEntry (Entry.off w106) (D [0,2,3,8,9,10,11,12] 5))) (addUP (mulEntry (Entry.off w366) (D [0,1,2,3,9,10,11,12] 5)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1463 : detFuel 9 M [0,1,2,3,8,9,10,11,12] 4 = D1463v :=
  Eq.trans (layerStep 8 [0,1,2,3,8,9,10,11,12] 4)
    (Eq.trans (D1463Expand (detFuel 8 M))
      (Eq.trans (addE (mulE (Entry.off w366) D995) (addE (negE (mulE (Entry.off w106) D1338)) (addE (mulE (Entry.off w366) D1462) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D394vu5 : LPoly := [(1,w47),(1,w107),(98,w125),(1,w222),(1,w239),(1,w246),(90,w254),(1,w301),(99,w309),(1,w332),(100,w340),(100,w354),(14277,w366),(100,w378),(100,w392),(1,w400),(99,w423),(1,w431),(90,w478),(1,w486),(1,w495),(1,w514),(98,w611),(1,w629),(1,w689)]
def D394vu6s0 : LPoly := [(-1,w37),(10,w47),(1,w86),(11,w107),(1,w118),(292,w125),(1,w133),(1,w155),(-1,w218),(10,w222),(-1,w235),(10,w239),(10,w246),(275,w254),(1,w293),(11,w301),(303,w309),(1,w323),(11,w332),(311,w340),(311,w354),(20179,w366),(311,w378),(311,w392),(11,w400),(1,w409),(303,w423),(11,w431),(1,w439),(275,w478),(10,w486),(10,w495),(-1,w499),(10,w514),(-1,w518),(1,w581),(1,w603),(292,w611),(1,w618),(11,w629)]
def D394vu6s1 : LPoly := [(1,w650),(10,w689),(-1,w699)]
def D394vu6 : LPoly := (D394vu6s0 ++ D394vu6s1)
def D394vu7s0 : LPoly := [(1,w19),(1,w31),(-7,w37),(1,w43),(36,w47),(6,w86),(1,w99),(41,w107),(7,w118),(447,w125),(7,w133),(6,w155),(1,w209),(1,w211),(-7,w218),(36,w222),(-7,w235),(36,w239),(36,w246),(450,w254),(1,w288),(7,w293),(42,w301),(489,w309),(7,w323),(43,w332),(508,w340),(510,w354),(17154,w366),(510,w378),(508,w392),(43,w400),(7,w409),(489,w423),(42,w431),(7,w439),(1,w444),(450,w478),(36,w486),(36,w495)]
def D394vu7s1 : LPoly := [(-7,w499),(36,w514),(-7,w518),(1,w525),(1,w527),(6,w581),(7,w603),(447,w611),(7,w618),(41,w629),(1,w637),(6,w650),(36,w689),(1,w693),(-7,w699),(1,w705),(1,w717)]
def D394vu7 : LPoly := (D394vu7s0 ++ D394vu7s1)
def D394vu8s0 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(5,w19),(5,w31),(-15,w37),(5,w43),(56,w47),(1,w75),(1,w81),(10,w86),(6,w99),(62,w107),(15,w118),(345,w125),(15,w133),(1,w144),(10,w155),(1,w160),(5,w209),(5,w211),(-15,w218),(57,w222),(-15,w235),(55,w239),(56,w246),(378,w254),(6,w288),(16,w293),(68,w301),(413,w309),(16,w323),(72,w332),(424,w340),(434,w354),(8163,w366),(434,w378),(424,w392),(72,w400),(16,w409)]
def D394vu8s1 : LPoly := [(413,w423),(68,w431),(16,w439),(6,w444),(378,w478),(56,w486),(55,w495),(-15,w499),(57,w514),(-15,w518),(5,w525),(5,w527),(1,w576),(10,w581),(1,w592),(15,w603),(345,w611),(15,w618),(62,w629),(6,w637),(10,w650),(1,w655),(1,w661),(56,w689),(5,w693),(-15,w699),(5,w705),(5,w717),(-1,w719),(-1,w722),(-1,w725)]
def D394vu8 : LPoly := (D394vu8s0 ++ D394vu8s1)
def D394vu9s0 : LPoly := [(-3,w11),(-2,w14),(-2,w17),(7,w19),(7,w31),(-10,w37),(7,w43),(35,w47),(1,w70),(2,w75),(2,w81),(6,w86),(9,w99),(37,w107),(13,w118),(120,w125),(13,w133),(2,w144),(6,w155),(2,w160),(7,w209),(7,w211),(-11,w218),(39,w222),(-9,w235),(31,w239),(35,w246),(140,w254),(10,w288),(15,w293),(46,w301),(167,w309),(15,w323),(50,w332),(160,w340),(175,w354),(1880,w366),(175,w378),(160,w392),(50,w400)]
def D394vu9s1 : LPoly := [(15,w409),(167,w423),(46,w431),(15,w439),(10,w444),(140,w478),(35,w486),(31,w495),(-9,w499),(39,w514),(-11,w518),(7,w525),(7,w527),(2,w576),(6,w581),(2,w592),(13,w603),(120,w611),(13,w618),(37,w629),(9,w637),(6,w650),(2,w655),(2,w661),(1,w666),(35,w689),(7,w693),(-10,w699),(7,w705),(7,w717),(-2,w719),(-2,w722),(-3,w725)]
def D394vu9 : LPoly := (D394vu9s0 ++ D394vu9s1)
def D394vu10s0 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(3,w31),(-1,w37),(3,w43),(6,w47),(1,w70),(1,w75),(1,w81),(1,w86),(4,w99),(6,w107),(4,w118),(13,w125),(4,w133),(1,w144),(1,w155),(1,w160),(3,w209),(3,w211),(-2,w218),(9,w222),(3,w239),(6,w246),(15,w254),(5,w288),(5,w293),(10,w301),(24,w309),(5,w323),(11,w332),(18,w340),(25,w354),(148,w366),(25,w378),(18,w392),(11,w400),(5,w409)]
def D394vu10s1 : LPoly := [(24,w423),(10,w431),(5,w439),(5,w444),(15,w478),(6,w486),(3,w495),(9,w514),(-2,w518),(3,w525),(3,w527),(1,w576),(1,w581),(1,w592),(4,w603),(13,w611),(4,w618),(6,w629),(4,w637),(1,w650),(1,w655),(1,w661),(1,w666),(6,w689),(3,w693),(-1,w699),(3,w705),(3,w717),(-1,w719),(-1,w722),(-2,w725)]
def D394vu10 : LPoly := (D394vu10s0 ++ D394vu10s1)
def D394v : UPoly := [(0,[(1,w366)]),(1,[(26,w366)]),(2,[(285,w366)]),(3,[(1,w125),(1,w254),(1,w309),(1,w340),(1,w354),(1721,w366),(1,w378),(1,w392),(1,w423),(1,w478),(1,w611)]),(4,[(16,w125),(15,w254),(16,w309),(16,w340),(16,w354),(6278,w366),(16,w378),(16,w392),(16,w423),(15,w478),(16,w611)]),(5,D394vu5),(6,D394vu6),(7,D394vu7),(8,D394vu8),(9,D394vu9),(10,D394vu10)]
lemma D394Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [3,4,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 2) (D [4,5,6,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.off w426) (D [3,4,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [3,4,5,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D394 : detFuel 10 M [3,4,5,6,7,8,9,10,11,12] 3 = D394v :=
  Eq.trans (layerStep 9 [3,4,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D394Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.diag 2) D255) (addE (negE (mulE (Entry.off w426) D351)) (addE (mulE (Entry.off w366) D393) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D539vu4 : LPoly := [(1,w125),(1,w254),(-1,w278),(1,w309),(1,w340),(1,w354),(1284,w366),(-1,w371),(1,w378),(1,w392),(1,w423),(-144,w426),(1,w478),(1,w611)]
def D539vu5 : LPoly := [(14,w125),(-1,w157),(13,w254),(1,w256),(-12,w278),(15,w309),(14,w340),(14,w354),(4049,w366),(-14,w371),(14,w378),(14,w392),(-1,w411),(-1,w418),(15,w423),(-559,w426),(-1,w433),(-1,w441),(13,w478),(14,w611),(-1,w652)]
def D539vu6 : LPoly := [(1,w47),(-1,w61),(1,w107),(72,w125),(-10,w157),(1,w222),(1,w239),(1,w246),(-1,w248),(65,w254),(9,w256),(-1,w271),(-1,w274),(-54,w278),(1,w301),(84,w309),(1,w332),(74,w340),(74,w354),(-1,w356),(7636,w366),(-72,w371),(74,w378),(74,w392),(1,w400),(-9,w411),(-10,w418),(84,w423),(-1188,w426),(1,w431),(-10,w433),(-9,w441),(65,w478),(1,w486),(1,w495),(1,w514),(72,w611),(1,w629),(-10,w652),(1,w689)]
def D539vu7s0 : LPoly := [(-1,w37),(8,w47),(1,w48),(1,w57),(-7,w61),(1,w86),(9,w107),(1,w118),(169,w125),(-1,w128),(1,w133),(-1,w146),(1,w155),(-33,w157),(-1,w218),(9,w222),(-1,w235),(1,w236),(8,w239),(1,w240),(8,w246),(-7,w248),(156,w254),(27,w256),(1,w269),(-7,w271),(-7,w274),(-112,w278),(1,w293),(10,w301),(219,w309),(1,w323),(9,w332),(184,w340),(-1,w343),(185,w354),(-9,w356),(8402,w366),(-168,w371),(185,w378)]
def D539vu7s1 : LPoly := [(184,w392),(-1,w395),(9,w400),(-1,w406),(1,w409),(-27,w411),(-34,w418),(219,w423),(-1374,w426),(10,w431),(-34,w433),(1,w439),(-27,w441),(-1,w446),(156,w478),(8,w486),(8,w495),(-1,w499),(9,w514),(-1,w518),(1,w581),(1,w603),(169,w611),(-1,w614),(1,w618),(9,w629),(1,w650),(-33,w652),(-1,w663),(8,w689),(-1,w699)]
def D539vu7 : LPoly := (D539vu7s0 ++ D539vu7s1)
def D539vu8s0 : LPoly := [(1,w19),(1,w31),(-1,w33),(-5,w37),(-1,w39),(1,w43),(-1,w44),(21,w47),(4,w48),(-1,w54),(4,w57),(-1,w59),(-15,w61),(5,w86),(1,w99),(25,w107),(5,w118),(183,w125),(-5,w128),(5,w133),(-5,w146),(-1,w152),(5,w155),(-42,w157),(-1,w162),(1,w209),(1,w211),(-6,w218),(27,w222),(-5,w235),(5,w236),(21,w239),(4,w240),(21,w246),(-15,w248),(182,w254),(30,w256),(4,w269),(-15,w271),(-15,w274)]
def D539vu8s1 : LPoly := [(-105,w278),(1,w288),(6,w293),(32,w301),(270,w309),(6,w323),(27,w332),(-1,w334),(218,w340),(-5,w343),(223,w354),(-25,w356),(5021,w366),(-178,w371),(223,w378),(218,w392),(-5,w395),(27,w400),(-5,w406),(6,w409),(-31,w411),(-48,w418),(270,w423),(-815,w426),(32,w431),(-48,w433),(6,w439),(-31,w441),(1,w444),(-5,w446),(182,w478),(21,w486),(21,w495),(-5,w499),(27,w514),(-6,w518),(1,w525),(1,w527),(5,w581),(5,w603)]
def D539vu8s2 : LPoly := [(183,w611),(-5,w614),(5,w618),(25,w629),(1,w637),(-1,w647),(5,w650),(-42,w652),(-1,w656),(-5,w663),(21,w689),(1,w693),(-5,w699),(1,w705),(1,w717)]
def D539vu8 : LPoly := (D539vu8s0 ++ (D539vu8s1 ++ D539vu8s2))
def D539vu9s0 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(4,w19),(3,w31),(-3,w33),(-6,w37),(-1,w39),(3,w43),(-2,w44),(20,w47),(3,w48),(-2,w54),(3,w57),(-2,w59),(-10,w61),(1,w75),(1,w81),(5,w86),(4,w99),(23,w107),(-1,w110),(7,w118),(-1,w119),(83,w125),(-5,w128),(7,w133),(-1,w141),(1,w144),(-5,w146),(-2,w152),(5,w155),(-20,w157),(1,w160),(-2,w162),(4,w209),(4,w211),(-9,w218),(30,w222),(-6,w235)]
def D539vu9s1 : LPoly := [(6,w236),(19,w239),(3,w240),(20,w246),(-11,w248),(91,w254),(9,w256),(3,w269),(-9,w271),(-11,w274),(-36,w278),(5,w288),(10,w293),(36,w301),(143,w309),(10,w323),(30,w332),(-4,w334),(110,w340),(-6,w343),(117,w354),(-23,w356),(1402,w366),(-77,w371),(117,w378),(110,w392),(-6,w395),(30,w400),(-6,w406),(10,w409),(-14,w411),(-28,w418),(143,w423),(-213,w426),(36,w431),(-28,w433),(10,w439),(-14,w441),(5,w444),(-6,w446)]
def D539vu9s2 : LPoly := [(91,w478),(20,w486),(19,w495),(-6,w499),(30,w514),(-9,w518),(4,w525),(4,w527),(1,w576),(5,w581),(1,w592),(7,w603),(-1,w605),(83,w611),(-5,w614),(7,w618),(23,w629),(-1,w632),(4,w637),(-2,w647),(5,w650),(-20,w652),(1,w655),(-2,w656),(1,w661),(-5,w663),(-1,w668),(20,w689),(3,w693),(-6,w699),(3,w705),(4,w717),(-1,w719),(-1,w722),(-1,w725)]
def D539vu9 : LPoly := (D539vu9s0 ++ (D539vu9s1 ++ D539vu9s2))
def D539vu10s0 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(2,w31),(-1,w33),(-1,w37),(2,w43),(-1,w44),(5,w47),(-1,w54),(-1,w59),(-1,w61),(1,w70),(1,w75),(1,w81),(1,w86),(3,w99),(-1,w101),(5,w107),(-1,w110),(3,w118),(-1,w119),(11,w125),(-1,w128),(3,w133),(-1,w141),(1,w144),(-1,w146),(-1,w152),(1,w155),(-2,w157),(1,w160),(-1,w162),(3,w209),(3,w211),(-2,w218),(9,w222),(3,w239),(4,w246)]
def D539vu10s1 : LPoly := [(-2,w248),(13,w254),(-2,w274),(-2,w278),(5,w288),(5,w293),(10,w301),(24,w309),(5,w323),(9,w332),(-2,w334),(16,w340),(-2,w343),(20,w354),(-5,w356),(129,w366),(-10,w371),(20,w378),(16,w392),(-2,w395),(9,w400),(-2,w406),(5,w409),(-2,w411),(-5,w418),(24,w423),(-16,w426),(10,w431),(-5,w433),(5,w439),(-2,w441),(5,w444),(-2,w446),(13,w478),(4,w486),(3,w495),(9,w514),(-2,w518),(3,w525),(3,w527)]
def D539vu10s2 : LPoly := [(1,w576),(1,w581),(1,w592),(3,w603),(-1,w605),(11,w611),(-1,w614),(3,w618),(5,w629),(-1,w632),(3,w637),(-1,w647),(1,w650),(-2,w652),(1,w655),(-1,w656),(1,w661),(-1,w663),(1,w666),(-1,w668),(5,w689),(2,w693),(-1,w699),(2,w705),(3,w717),(-1,w719),(-1,w722),(-2,w725)]
def D539vu10 : LPoly := (D539vu10s0 ++ (D539vu10s1 ++ D539vu10s2))
def D539v : UPoly := [(1,[(1,w366)]),(2,[(24,w366),(-1,w426)]),(3,[(239,w366),(-19,w426)]),(4,D539vu4),(5,D539vu5),(6,D539vu6),(7,D539vu7),(8,D539vu8),(9,D539vu9),(10,D539vu10)]
lemma D539Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [2,4,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [4,5,6,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.off w426) (D [2,4,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [2,4,5,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D539 : detFuel 10 M [2,4,5,6,7,8,9,10,11,12] 3 = D539v :=
  Eq.trans (layerStep 9 [2,4,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D539Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.off w366) D255) (addE (negE (mulE (Entry.off w426) D490)) (addE (mulE (Entry.off w366) D538) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D630vu5 : LPoly := [(113,w215),(13,w217),(13,w234),(12,w241),(1,w243),(2767,w245),(12,w253),(13,w260),(13,w273),(-12,w298),(1,w351),(90,w353),(1,w365),(1,w385),(1,w417),(1,w602)]
def D630vu6 : LPoly := [(1,w206),(1,w212),(1,w213),(373,w215),(63,w217),(1,w221),(1,w224),(1,w230),(63,w234),(53,w241),(12,w243),(4647,w245),(53,w253),(63,w260),(1,w264),(63,w273),(1,w277),(-54,w298),(-1,w305),(-1,w317),(10,w351),(275,w353),(-1,w360),(10,w365),(10,w385),(-1,w391),(10,w417),(-1,w422),(-1,w573),(10,w602),(-1,w622)]
def D630vu7s0 : LPoly := [(8,w206),(1,w208),(8,w212),(8,w213),(641,w215),(143,w217),(8,w221),(8,w224),(1,w225),(8,w230),(141,w234),(106,w241),(51,w243),(4498,w245),(1,w251),(106,w253),(141,w260),(8,w264),(1,w268),(143,w273),(8,w277),(1,w280),(-112,w298),(-7,w305),(-7,w317),(1,w320),(36,w351),(450,w353),(-8,w360),(36,w365),(1,w384),(36,w385),(1,w388),(-7,w391),(36,w417),(-7,w422),(1,w436),(1,w438),(-7,w573),(1,w586)]
def D630vu7s1 : LPoly := [(1,w601),(36,w602),(1,w610),(-7,w622),(1,w628),(1,w646)]
def D630vu7 : LPoly := (D630vu7s0 ++ D630vu7s1)
def D630vu8s0 : LPoly := [(1,w202),(1,w204),(20,w206),(5,w208),(20,w212),(20,w213),(549,w215),(158,w217),(20,w221),(20,w224),(5,w225),(1,w227),(20,w230),(1,w232),(146,w234),(97,w241),(92,w243),(2334,w245),(7,w251),(97,w253),(1,w259),(146,w260),(20,w264),(5,w268),(158,w273),(20,w277),(5,w280),(1,w282),(-105,w298),(-15,w305),(-15,w317),(4,w320),(57,w351),(378,w353),(-21,w360),(56,w365),(5,w384),(55,w385),(6,w388),(-15,w391)]
def D630vu8s1 : LPoly := [(57,w417),(-15,w422),(5,w436),(5,w438),(-15,w573),(-1,w578),(4,w586),(-1,w589),(5,w601),(56,w602),(-1,w607),(5,w610),(-1,w621),(-15,w622),(-1,w625),(5,w628),(5,w646),(-1,w649),(-1,w658),(-1,w660)]
def D630vu8 : LPoly := (D630vu8s0 ++ D630vu8s1)
def D630vu9s0 : LPoly := [(4,w202),(4,w204),(16,w206),(7,w208),(18,w212),(18,w213),(203,w215),(80,w217),(18,w221),(16,w224),(7,w225),(4,w227),(16,w230),(4,w232),(62,w234),(38,w241),(66,w243),(555,w245),(13,w251),(38,w253),(4,w259),(62,w260),(1,w263),(16,w264),(7,w268),(80,w273),(18,w277),(7,w280),(4,w282),(-36,w298),(-11,w305),(-9,w317),(3,w320),(39,w351),(140,w353),(-20,w360),(35,w365),(7,w384),(31,w385),(10,w388)]
def D630vu9s1 : LPoly := [(-9,w391),(39,w417),(-11,w422),(7,w436),(7,w438),(-10,w573),(-2,w578),(3,w586),(-2,w589),(7,w601),(35,w602),(-3,w607),(7,w610),(-2,w621),(-10,w622),(-4,w625),(7,w628),(7,w646),(-2,w649),(-2,w658),(-3,w660)]
def D630vu9 : LPoly := (D630vu9s0 ++ D630vu9s1)
def D630vu10s0 : LPoly := [(3,w202),(3,w204),(3,w206),(3,w208),(5,w212),(5,w213),(21,w215),(14,w217),(5,w221),(3,w224),(3,w225),(3,w227),(3,w230),(3,w232),(6,w234),(5,w241),(14,w243),(41,w245),(5,w251),(5,w253),(3,w259),(6,w260),(3,w263),(3,w264),(3,w268),(14,w273),(5,w277),(3,w280),(3,w282),(-2,w298),(-2,w305),(9,w351),(15,w353),(-4,w360),(6,w365),(3,w384),(3,w385),(3,w388),(9,w417),(-2,w422)]
def D630vu10s1 : LPoly := [(3,w436),(3,w438),(-1,w573),(-1,w578),(-1,w589),(3,w601),(6,w602),(-2,w607),(3,w610),(-1,w621),(-1,w622),(-3,w625),(3,w628),(3,w646),(-1,w649),(-1,w658),(-2,w660)]
def D630vu10 : LPoly := (D630vu10s0 ++ D630vu10s1)
def D630v : UPoly := [(1,[(1,w245)]),(2,[(22,w245)]),(3,[(1,w215),(200,w245),(1,w353)]),(4,[(17,w215),(1,w217),(1,w234),(1,w241),(975,w245),(1,w253),(1,w260),(1,w273),(-1,w298),(15,w353)]),(5,D630vu5),(6,D630vu6),(7,D630vu7),(8,D630vu8),(9,D630vu9),(10,D630vu10)]
lemma D630Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [2,3,4,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,6,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (D [2,4,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [2,3,4,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,6,8,9,10,11,12] 4)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D630 : detFuel 10 M [2,3,4,6,7,8,9,10,11,12] 3 = D630v :=
  Eq.trans (layerStep 9 [2,3,4,6,7,8,9,10,11,12] 3)
    (Eq.trans (D630Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.off w366) D561) (addE (negE (mulE (Entry.diag 2) D580)) (addE (negE (mulE (Entry.off w426) D612)) (addE (mulE (Entry.off w366) D629) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D647vu5 : LPoly := [(-1,w47),(1,w84),(-13,w125),(-1,w222),(-1,w239),(-1,w246),(-90,w254),(1,w291),(1,w299),(672,w306),(1,w314),(1,w321),(-12,w340),(-13,w354),(15,w361),(-2880,w366),(-13,w378),(-12,w392),(1,w579),(-13,w611)]
def D647vu6 : LPoly := [(1,w37),(-10,w47),(10,w84),(-1,w107),(-63,w125),(1,w218),(-10,w222),(1,w235),(-10,w239),(-10,w246),(-275,w254),(10,w291),(11,w299),(1561,w306),(11,w314),(10,w321),(-1,w332),(-54,w340),(-64,w354),(84,w361),(-5022,w366),(1,w376),(-64,w378),(-54,w392),(-1,w400),(1,w476),(10,w579),(-63,w611),(-1,w629)]
def D647vu7s0 : LPoly := [(-1,w19),(-1,w31),(7,w37),(-1,w43),(-36,w47),(1,w73),(33,w84),(-8,w107),(-1,w118),(1,w122),(-142,w125),(-1,w133),(-1,w209),(-1,w211),(7,w218),(-36,w222),(7,w235),(-36,w239),(-36,w246),(-450,w254),(1,w286),(35,w291),(42,w299),(2015,w306),(42,w314),(35,w321),(1,w326),(-8,w332),(1,w337),(-113,w340),(-150,w354),(219,w361),(-5157,w366),(10,w376),(-150,w378),(1,w389),(-113,w392),(-8,w400),(9,w476),(-1,w484)]
def D647vu7s1 : LPoly := [(33,w579),(1,w590),(-1,w603),(1,w608),(-142,w611),(-1,w618),(-8,w629)]
def D647vu7 : LPoly := (D647vu7s0 ++ D647vu7s1)
def D647vu8s0 : LPoly := [(1,w11),(1,w14),(1,w17),(-5,w19),(-5,w31),(15,w37),(-5,w43),(-56,w47),(5,w73),(1,w80),(42,w84),(1,w89),(-1,w99),(-20,w107),(-5,w118),(5,w122),(-152,w125),(-5,w133),(-5,w209),(-5,w211),(15,w218),(-57,w222),(15,w235),(-55,w239),(-56,w246),(-378,w254),(6,w286),(51,w291),(68,w299),(1364,w306),(68,w314),(51,w321),(6,w326),(-21,w332),(6,w337),(-112,w340),(-172,w354),(270,w361),(-2935,w366),(32,w376)]
def D647vu8s1 : LPoly := [(-172,w378),(6,w389),(-112,w392),(1,w398),(-21,w400),(27,w476),(-6,w484),(1,w494),(1,w498),(1,w574),(42,w579),(1,w584),(5,w590),(-5,w603),(5,w608),(-152,w611),(-5,w618),(-20,w629),(-1,w637),(1,w688)]
def D647vu8 : LPoly := (D647vu8s0 ++ D647vu8s1)
def D647vu9s0 : LPoly := [(3,w11),(2,w14),(2,w17),(-7,w19),(-7,w31),(10,w37),(-7,w43),(-35,w47),(1,w68),(5,w73),(2,w80),(20,w84),(2,w89),(-4,w99),(1,w104),(-17,w107),(-7,w118),(5,w122),(-71,w125),(1,w131),(-7,w133),(-7,w209),(-7,w211),(11,w218),(-39,w222),(9,w235),(-31,w239),(-35,w246),(-140,w254),(10,w286),(30,w291),(46,w299),(416,w306),(46,w314),(30,w321),(10,w326),(-20,w332),(10,w337),(-50,w340),(-89,w354)]
def D647vu9s1 : LPoly := [(143,w361),(-811,w366),(36,w376),(-89,w378),(10,w389),(-50,w392),(5,w398),(-20,w400),(30,w476),(-9,w484),(4,w494),(4,w498),(2,w574),(20,w579),(2,w584),(5,w590),(1,w595),(-7,w603),(5,w608),(-71,w611),(1,w617),(-7,w618),(1,w626),(-17,w629),(-4,w637),(4,w688),(-1,w692),(-1,w697),(-1,w703)]
def D647vu9 : LPoly := (D647vu9s0 ++ D647vu9s1)
def D647vu10s0 : LPoly := [(2,w11),(1,w14),(1,w17),(-3,w19),(-3,w31),(1,w37),(-3,w43),(-6,w47),(1,w68),(1,w73),(1,w80),(2,w84),(1,w89),(-3,w99),(1,w104),(-4,w107),(-3,w118),(1,w122),(-10,w125),(1,w131),(-3,w133),(-3,w209),(-3,w211),(2,w218),(-9,w222),(-3,w239),(-6,w246),(-15,w254),(5,w286),(5,w291),(10,w299),(37,w306),(10,w314),(5,w321),(5,w326),(-6,w332),(5,w337),(-8,w340),(-15,w354),(24,w361)]
def D647vu10s1 : LPoly := [(-78,w366),(10,w376),(-15,w378),(5,w389),(-8,w392),(5,w398),(-6,w400),(9,w476),(-2,w484),(3,w494),(3,w498),(1,w574),(2,w579),(1,w584),(1,w590),(1,w595),(-3,w603),(1,w608),(-10,w611),(1,w617),(-3,w618),(1,w626),(-4,w629),(1,w635),(-3,w637),(3,w688),(-1,w692),(-1,w697),(-2,w703)]
def D647vu10 : LPoly := (D647vu10s0 ++ D647vu10s1)
def D647v : UPoly := [(1,[(-1,w366)]),(2,[(1,w306),(-22,w366)]),(3,[(-1,w254),(20,w306),(-201,w366)]),(4,[(-1,w125),(-15,w254),(161,w306),(-1,w340),(-1,w354),(1,w361),(-992,w366),(-1,w378),(-1,w392),(-1,w611)]),(5,D647vu5),(6,D647vu6),(7,D647vu7),(8,D647vu8),(9,D647vu9),(10,D647vu10)]
lemma D647Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [2,3,4,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,5,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (D [2,4,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,5,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D647 : detFuel 10 M [2,3,4,5,7,8,9,10,11,12] 3 = D647v :=
  Eq.trans (layerStep 9 [2,3,4,5,7,8,9,10,11,12] 3)
    (Eq.trans (D647Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.off w366) D351) (addE (negE (mulE (Entry.diag 2) D490)) (addE (mulE (Entry.off w366) D646) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D799vu6 : LPoly := [(-1,w135),(-1,w150),(8,w163),(10,w198),(-1,w372),(9,w381),(-1,w415),(-1,w427),(-45,w434),(11,w489),(1,w512),(1,w515),(301,w521),(1,w524),(1,w530)]
def D799vu7 : LPoly := [(1,w111),(1,w115),(1,w129),(-6,w135),(1,w147),(-6,w150),(1,w158),(22,w163),(1,w187),(1,w193),(33,w198),(1,w344),(1,w348),(-7,w372),(29,w381),(1,w412),(-6,w415),(-6,w427),(-84,w434),(1,w481),(42,w489),(7,w512),(7,w515),(473,w521),(7,w524),(7,w530)]
def D799vu8 : LPoly := [(6,w111),(4,w115),(4,w129),(-11,w135),(4,w147),(-11,w150),(3,w158),(25,w163),(5,w187),(5,w193),(1,w195),(42,w198),(1,w200),(5,w344),(4,w348),(-16,w372),(41,w381),(3,w412),(-11,w415),(-11,w427),(-70,w434),(1,w473),(6,w481),(67,w489),(1,w502),(1,w509),(15,w512),(15,w515),(371,w521),(15,w524),(15,w530),(1,w534)]
def D799vu9 : LPoly := [(9,w111),(4,w115),(4,w129),(-6,w135),(4,w147),(-6,w150),(3,w158),(11,w163),(1,w179),(1,w183),(5,w187),(1,w190),(5,w193),(2,w195),(20,w198),(2,w200),(7,w344),(5,w348),(-13,w372),(25,w381),(2,w412),(-6,w415),(-7,w427),(-21,w434),(1,w469),(3,w473),(9,w481),(43,w489),(3,w502),(3,w509),(11,w512),(12,w515),(126,w521),(12,w524),(11,w530),(3,w534)]
def D799vu10 : LPoly := [(1,w40),(2,w111),(1,w115),(1,w129),(1,w147),(1,w158),(1,w163),(1,w175),(1,w179),(1,w183),(1,w187),(1,w190),(1,w193),(1,w195),(2,w198),(1,w200),(2,w344),(2,w348),(-2,w372),(5,w381),(-1,w427),(-1,w434),(2,w469),(2,w473),(3,w481),(8,w489),(2,w502),(2,w509),(2,w512),(3,w515),(12,w521),(3,w524),(2,w530),(2,w534)]
def D799v : UPoly := [(3,[(1,w521)]),(4,[(-1,w434),(16,w521)]),(5,[(1,w163),(1,w198),(1,w381),(-11,w434),(1,w489),(99,w521)]),(6,D799vu6),(7,D799vu7),(8,D799vu8),(9,D799vu9),(10,D799vu10)]
lemma D799Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,4,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [1,4,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [1,4,5,6,8,9,10,11,12] 4)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D799 : detFuel 10 M [1,4,5,6,7,8,9,10,11,12] 3 = D799v :=
  Eq.trans (layerStep 9 [1,4,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D799Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D751)) (addE (mulE (Entry.off w366) D798) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D868vu6 : LPoly := [(-1,w37),(10,w47),(1,w86),(11,w107),(1,w118),(292,w125),(1,w133),(1,w155),(1,w301),(53,w309),(1,w332),(63,w340),(54,w354),(4847,w366),(54,w378),(63,w392),(1,w400),(53,w423),(1,w431)]
def D868vu7 : LPoly := [(1,w19),(1,w31),(-7,w37),(1,w43),(36,w47),(6,w86),(1,w99),(41,w107),(7,w118),(447,w125),(7,w133),(6,w155),(1,w293),(7,w301),(109,w309),(1,w323),(8,w332),(144,w340),(115,w354),(4964,w366),(115,w378),(144,w392),(8,w400),(1,w409),(109,w423),(7,w431),(1,w439)]
def D868vu8 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(5,w19),(5,w31),(-15,w37),(5,w43),(56,w47),(1,w75),(1,w81),(10,w86),(6,w99),(62,w107),(15,w118),(345,w125),(15,w133),(1,w144),(10,w155),(1,w160),(1,w288),(4,w293),(15,w301),(110,w309),(4,w323),(21,w332),(161,w340),(123,w354),(2847,w366),(123,w378),(161,w392),(21,w400),(4,w409),(110,w423),(15,w431),(4,w439),(1,w444)]
def D868vu9 : LPoly := [(-3,w11),(-2,w14),(-2,w17),(7,w19),(7,w31),(-10,w37),(7,w43),(35,w47),(1,w70),(2,w75),(2,w81),(6,w86),(9,w99),(37,w107),(13,w118),(120,w125),(13,w133),(2,w144),(6,w155),(2,w160),(3,w288),(5,w293),(12,w301),(51,w309),(5,w323),(22,w332),(80,w340),(63,w354),(800,w366),(63,w378),(80,w392),(22,w400),(5,w409),(51,w423),(12,w431),(5,w439),(3,w444)]
def D868vu10 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(3,w31),(-1,w37),(3,w43),(6,w47),(1,w70),(1,w75),(1,w81),(1,w86),(4,w99),(6,w107),(4,w118),(13,w125),(4,w133),(1,w144),(1,w155),(1,w160),(2,w288),(2,w293),(3,w301),(8,w309),(2,w323),(8,w332),(12,w340),(12,w354),(78,w366),(12,w378),(12,w392),(8,w400),(2,w409),(8,w423),(3,w431),(2,w439),(2,w444)]
def D868v : UPoly := [(1,[(1,w366)]),(2,[(22,w366)]),(3,[(1,w125),(200,w366)]),(4,[(16,w125),(1,w309),(1,w340),(1,w354),(978,w366),(1,w378),(1,w392),(1,w423)]),(5,[(1,w47),(1,w107),(98,w125),(12,w309),(13,w340),(12,w354),(2807,w366),(12,w378),(13,w392),(12,w423)]),(6,D868vu6),(7,D868vu7),(8,D868vu8),(9,D868vu9),(10,D868vu10)]
lemma D868Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,3,4,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [1,4,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [1,3,4,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [1,3,4,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D868 : detFuel 10 M [1,3,4,6,7,8,9,10,11,12] 3 = D868v :=
  Eq.trans (layerStep 9 [1,3,4,6,7,8,9,10,11,12] 3)
    (Eq.trans (D868Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D818)) (addE (negE (mulE (Entry.off w426) D850)) (addE (mulE (Entry.off w366) D867) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D888vu6 : LPoly := [(1,w90),(1,w108),(-9,w114),(1,w126),(46,w134),(1,w178),(63,w186),(1,w310),(-9,w315),(1,w341),(-9,w347),(-9,w367),(-220,w379),(10,w472),(10,w479),(1388,w487),(10,w492),(10,w500)]
def D888vu7 : LPoly := [(-1,w76),(-1,w78),(-1,w87),(6,w90),(7,w108),(-29,w114),(6,w126),(92,w134),(8,w178),(1,w182),(142,w186),(1,w188),(-1,w294),(-1,w296),(6,w310),(-29,w315),(6,w341),(-29,w347),(-29,w367),(-330,w379),(1,w468),(36,w472),(36,w479),(1841,w487),(36,w492),(36,w500),(1,w505)]
def D888vu8 : LPoly := [(-5,w76),(-4,w78),(-3,w87),(12,w90),(16,w108),(-40,w114),(12,w126),(91,w134),(1,w174),(20,w178),(5,w182),(152,w186),(5,w188),(-4,w294),(-4,w296),(11,w310),(-41,w315),(11,w341),(-40,w347),(-40,w367),(-252,w379),(6,w468),(57,w472),(57,w479),(1333,w487),(57,w492),(57,w500),(6,w505)]
def D888vu9 : LPoly := [(-7,w76),(-5,w78),(-3,w87),(10,w90),(13,w108),(-21,w114),(10,w126),(41,w134),(4,w174),(17,w178),(7,w182),(71,w186),(7,w188),(-5,w294),(-5,w296),(7,w310),(-25,w315),(6,w341),(-21,w347),(-22,w367),(-84,w379),(11,w468),(38,w472),(39,w479),(464,w487),(39,w492),(38,w500),(11,w505)]
def D888vu10 : LPoly := [(-3,w76),(-2,w78),(-1,w87),(3,w90),(3,w108),(-2,w114),(3,w126),(6,w134),(3,w174),(4,w178),(3,w182),(10,w186),(3,w188),(-2,w294),(-2,w296),(1,w310),(-5,w315),(-2,w347),(-3,w367),(-8,w379),(6,w468),(8,w472),(9,w479),(55,w487),(9,w492),(8,w500),(6,w505)]
def D888v : UPoly := [(2,[(1,w487)]),(3,[(-1,w379),(19,w487)]),(4,[(1,w134),(1,w186),(-14,w379),(147,w487)]),(5,[(-1,w114),(11,w134),(13,w186),(-1,w315),(-1,w347),(-1,w367),(-78,w379),(1,w472),(1,w479),(599,w487),(1,w492),(1,w500)]),(6,D888vu6),(7,D888vu7),(8,D888vu8),(9,D888vu9),(10,D888vu10)]
lemma D888Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,3,4,5,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [1,4,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [1,3,4,5,8,9,10,11,12] 4)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D888 : detFuel 10 M [1,3,4,5,7,8,9,10,11,12] 3 = D888v :=
  Eq.trans (layerStep 9 [1,3,4,5,7,8,9,10,11,12] 3)
    (Eq.trans (D888Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D751)) (addE (mulE (Entry.off w366) D887) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D906vu5 : LPoly := [(14,w8),(1,w9),(1,w22),(1,w27),(559,w29),(1,w35),(1,w42),(1,w52),(-1,w66),(12,w97),(-1,w205),(-85,w233),(-1,w244),(-1,w284),(11,w330),(-1,w352)]
def D906vu6 : LPoly := [(72,w8),(10,w9),(10,w22),(9,w27),(1,w28),(1188,w29),(9,w35),(10,w42),(10,w52),(-9,w66),(1,w96),(55,w97),(1,w105),(1,w117),(1,w139),(-10,w205),(-1,w207),(-1,w229),(-229,w233),(-1,w238),(-10,w244),(-1,w267),(-9,w284),(1,w297),(1,w329),(46,w330),(1,w338),(-9,w352),(1,w363),(1,w404)]
def D906vu7s0 : LPoly := [(1,w2),(1,w6),(1,w7),(168,w8),(34,w9),(1,w12),(1,w15),(1,w20),(33,w22),(27,w27),(9,w28),(1375,w29),(27,w35),(33,w42),(1,w46),(34,w52),(1,w55),(-28,w66),(-1,w71),(-1,w79),(7,w96),(120,w97),(-1,w102),(7,w105),(7,w117),(-1,w123),(7,w139),(-1,w142),(-33,w205),(-6,w207),(-1,w214),(-6,w229),(-1,w231),(-305,w233),(-6,w238),(-33,w244),(-1,w252),(-6,w267),(-29,w284),(-1,w289)]
def D906vu7s1 : LPoly := [(7,w297),(-1,w303),(7,w329),(92,w330),(-1,w335),(6,w338),(-1,w350),(-29,w352),(-1,w358),(7,w363),(6,w404),(-1,w407),(-1,w416),(-1,w420)]
def D906vu7 : LPoly := (D906vu7s0 ++ D906vu7s1)
def D906vu8s0 : LPoly := [(5,w2),(1,w3),(5,w6),(5,w7),(178,w8),(48,w9),(5,w12),(5,w15),(1,w16),(5,w20),(42,w22),(31,w27),(25,w28),(820,w29),(1,w34),(31,w35),(42,w42),(5,w46),(1,w49),(48,w52),(5,w55),(1,w58),(-35,w66),(-4,w71),(-4,w79),(1,w82),(16,w96),(126,w97),(-5,w102),(16,w105),(1,w116),(15,w117),(1,w120),(-4,w123),(16,w139),(-4,w142),(1,w151),(1,w153),(-1,w201),(-1,w203)]
def D906vu8s1 : LPoly := [(-42,w205),(-10,w207),(-1,w210),(-5,w214),(-1,w216),(-10,w229),(-5,w231),(-193,w233),(-10,w238),(-42,w244),(-5,w252),(-10,w267),(-1,w270),(-1,w272),(-40,w284),(-4,w289),(15,w297),(-5,w303),(16,w329),(91,w330),(-5,w335),(12,w338),(-5,w350),(-40,w352),(-7,w358),(16,w363),(12,w404),(-3,w407),(-4,w416),(-5,w420)]
def D906vu8 : LPoly := (D906vu8s0 ++ D906vu8s1)
def D906vu9s0 : LPoly := [(1,w0),(1,w1),(5,w2),(2,w3),(6,w6),(6,w7),(77,w8),(29,w9),(6,w12),(5,w15),(2,w16),(1,w18),(5,w20),(1,w21),(20,w22),(14,w27),(23,w28),(219,w29),(4,w34),(14,w35),(1,w41),(20,w42),(5,w46),(2,w49),(29,w52),(6,w55),(2,w58),(1,w60),(-15,w66),(-4,w71),(-3,w79),(1,w82),(14,w96),(56,w97),(-7,w102),(13,w105),(2,w116),(10,w117),(3,w120),(-3,w123)]
def D906vu9s1 : LPoly := [(14,w139),(-4,w142),(2,w151),(2,w153),(-2,w201),(-2,w203),(-20,w205),(-6,w207),(-2,w210),(-5,w214),(-2,w216),(-1,w220),(-6,w229),(-5,w231),(-49,w233),(-1,w237),(-6,w238),(-1,w242),(-20,w244),(-5,w252),(-6,w267),(-2,w270),(-2,w272),(-1,w276),(-21,w284),(-5,w289),(9,w297),(-6,w303),(13,w329),(41,w330),(-7,w335),(10,w338),(-6,w350),(-21,w352),(-13,w358),(13,w363),(10,w404),(-3,w407),(-5,w416),(-7,w420)]
def D906vu9 : LPoly := (D906vu9s0 ++ D906vu9s1)
def D906vu10s0 : LPoly := [(1,w0),(1,w1),(1,w2),(1,w3),(2,w6),(2,w7),(9,w8),(6,w9),(2,w12),(1,w15),(1,w16),(1,w18),(1,w20),(1,w21),(2,w22),(2,w27),(6,w28),(18,w29),(2,w34),(2,w35),(1,w41),(2,w42),(1,w45),(1,w46),(1,w49),(6,w52),(2,w55),(1,w58),(1,w60),(-1,w66),(-1,w71),(4,w96),(7,w97),(-2,w102),(3,w105),(1,w116),(1,w117),(1,w120),(4,w139),(-1,w142)]
def D906vu10s1 : LPoly := [(1,w151),(1,w153),(-1,w201),(-1,w203),(-2,w205),(-1,w207),(-1,w210),(-1,w214),(-1,w216),(-1,w220),(-1,w229),(-1,w231),(-3,w233),(-1,w237),(-1,w238),(-1,w242),(-2,w244),(-1,w250),(-1,w252),(-1,w267),(-1,w270),(-1,w272),(-1,w276),(-2,w284),(-2,w289),(-2,w303),(3,w329),(6,w330),(-3,w335),(3,w338),(-2,w350),(-2,w352),(-5,w358),(3,w363),(3,w404),(-1,w407),(-2,w416),(-3,w420),(-1,w474)]
def D906vu10 : LPoly := (D906vu10s0 ++ D906vu10s1)
def D906v : UPoly := [(2,[(1,w29)]),(3,[(19,w29),(-1,w233)]),(4,[(1,w8),(144,w29),(1,w97),(-15,w233),(1,w330)]),(5,D906vu5),(6,D906vu6),(7,D906vu7),(8,D906vu8),(9,D906vu9),(10,D906vu10)]
lemma D906Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [2,3,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,5,6,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (D [2,5,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [2,3,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [2,3,5,6,8,9,10,11,12] 4)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D906 : detFuel 10 M [2,3,5,6,7,8,9,10,11,12] 3 = D906v :=
  Eq.trans (layerStep 9 [2,3,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D906Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.off w366) D893) (addE (negE (mulE (Entry.diag 2) D897)) (addE (negE (mulE (Entry.off w426) D901)) (addE (mulE (Entry.off w366) D905) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D919vu6 : LPoly := [(-1,w13),(-1,w25),(-1,w30),(-55,w36),(-1,w69),(-52,w74),(-1,w91),(-51,w94),(-53,w98),(-4214,w106),(-53,w113),(-51,w124),(-1,w132),(-52,w143),(-1,w148),(-55,w173),(-1,w177),(-1,w181),(-1,w189),(-1,w292),(-1,w331),(-292,w339),(-1,w346),(-11,w364),(-1,w408),(-10,w467),(1,w477)]
def D919vu7 : LPoly := [(1,w10),(-7,w13),(1,w23),(-7,w25),(-7,w30),(-120,w36),(-1,w65),(-7,w69),(-103,w74),(-1,w85),(-7,w91),(-95,w94),(-107,w98),(-3907,w106),(-107,w113),(-95,w124),(-7,w132),(-1,w137),(-103,w143),(-7,w148),(-1,w154),(-120,w173),(-7,w177),(-7,w181),(1,w185),(-7,w189),(1,w191),(-6,w292),(-7,w331),(-447,w339),(-7,w346),(-41,w364),(-1,w377),(-6,w408),(-36,w467),(-1,w471),(7,w477),(-1,w485),(-1,w508)]
def D919vu8s0 : LPoly := [(-1,w4),(-1,w5),(4,w10),(-16,w13),(4,w23),(-15,w25),(-16,w30),(-126,w36),(-1,w63),(-3,w65),(-15,w69),(-99,w74),(-3,w85),(-14,w91),(-79,w94),(-102,w98),(-1938,w106),(-102,w113),(-79,w124),(-14,w132),(-3,w137),(-99,w143),(-15,w148),(-3,w154),(-1,w159),(-126,w173),(-16,w177),(-15,w181),(4,w185),(-16,w189),(4,w191),(-1,w194),(-1,w196),(-1,w287),(-10,w292),(-1,w308),(-15,w331),(-345,w339),(-15,w346),(-62,w364)]
def D919vu8s1 : LPoly := [(-6,w377),(-10,w408),(-1,w413),(-1,w421),(-56,w467),(-5,w471),(15,w477),(-5,w485),(-5,w508),(1,w510),(1,w513),(1,w517)]
def D919vu8 : LPoly := (D919vu8s0 ++ D919vu8s1)
def D919vu9s0 : LPoly := [(-2,w4),(-2,w5),(4,w10),(-14,w13),(3,w23),(-10,w25),(-13,w30),(-56,w36),(-2,w63),(-3,w65),(-12,w69),(-44,w74),(-3,w85),(-9,w91),(-26,w94),(-43,w98),(-442,w106),(-43,w113),(-26,w124),(-9,w132),(-3,w137),(-44,w143),(-12,w148),(-3,w154),(-2,w159),(-56,w173),(-13,w177),(-10,w181),(3,w185),(-14,w189),(4,w191),(-2,w194),(-2,w196),(-2,w287),(-6,w292),(-2,w308),(-13,w331),(-120,w339),(-13,w346),(-37,w364)]
def D919vu9s1 : LPoly := [(-9,w377),(-6,w408),(-2,w413),(-2,w421),(-1,w430),(-35,w467),(-7,w471),(10,w477),(-7,w485),(-7,w508),(2,w510),(2,w513),(3,w517)]
def D919vu9 : LPoly := (D919vu9s0 ++ D919vu9s1)
def D919vu10s0 : LPoly := [(-1,w4),(-1,w5),(1,w10),(-4,w13),(-1,w25),(-3,w30),(-7,w36),(-1,w63),(-1,w65),(-3,w69),(-7,w74),(-1,w85),(-1,w91),(-2,w94),(-6,w98),(-32,w106),(-6,w113),(-2,w124),(-1,w132),(-1,w137),(-7,w143),(-3,w148),(-1,w154),(-1,w159),(-7,w173),(-3,w177),(-1,w181),(-4,w189),(1,w191),(-1,w194),(-1,w196),(-1,w287),(-1,w292),(-1,w308),(-4,w331),(-13,w339),(-4,w346),(-6,w364),(-4,w377),(-1,w408)]
def D919vu10s1 : LPoly := [(-1,w413),(-1,w421),(-1,w430),(-6,w467),(-3,w471),(1,w477),(-3,w485),(-3,w508),(1,w510),(1,w513),(2,w517)]
def D919vu10 : LPoly := (D919vu10s0 ++ D919vu10s1)
def D919v : UPoly := [(1,[(-1,w106)]),(2,[(-22,w106)]),(3,[(-198,w106),(-1,w339)]),(4,[(-1,w36),(-1,w74),(-1,w94),(-1,w98),(-946,w106),(-1,w113),(-1,w124),(-1,w143),(-1,w173),(-16,w339)]),(5,[(-12,w36),(-12,w74),(-12,w94),(-12,w98),(-2606,w106),(-12,w113),(-12,w124),(-12,w143),(-12,w173),(-98,w339),(-1,w364),(-1,w467)]),(6,D919vu6),(7,D919vu7),(8,D919vu8),(9,D919vu9),(10,D919vu10)]
lemma D919Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,3,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [1,5,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [1,3,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [1,3,5,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D919 : detFuel 10 M [1,3,5,6,7,8,9,10,11,12] 3 = D919v :=
  Eq.trans (layerStep 9 [1,3,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D919Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D910)) (addE (negE (mulE (Entry.off w426) D914)) (addE (mulE (Entry.off w366) D918) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D969vu5 : LPoly := [(-1,w36),(1,w56),(-1,w74),(-1,w94),(-1,w98),(-659,w106),(1,w109),(-1,w113),(-1,w124),(-1,w143),(84,w145),(-1,w173),(-14,w339),(1,w410)]
def D969vu6 : LPoly := [(-10,w36),(-1,w38),(9,w56),(-11,w74),(-10,w94),(-10,w98),(-1497,w106),(10,w109),(-10,w113),(-10,w124),(1,w138),(1,w140),(-11,w143),(220,w145),(1,w149),(1,w156),(-10,w173),(-72,w339),(-1,w364),(10,w410),(-1,w467)]
def D969vu7s0 : LPoly := [(-1,w13),(-1,w25),(-1,w30),(1,w32),(-36,w36),(-6,w38),(1,w51),(1,w53),(28,w56),(-1,w69),(-41,w74),(-1,w91),(-33,w94),(-35,w98),(1,w100),(-1865,w106),(32,w109),(-35,w113),(-33,w124),(-1,w132),(5,w138),(6,w140),(-41,w143),(278,w145),(-1,w148),(6,w149),(5,w156),(-36,w173),(-1,w177),(-1,w181),(-1,w189),(-1,w292),(-1,w331),(-169,w339),(1,w342),(-1,w346),(-9,w364),(-1,w408),(33,w410),(1,w425)]
def D969vu7s1 : LPoly := [(-8,w467),(1,w477)]
def D969vu7 : LPoly := (D969vu7s0 ++ D969vu7s1)
def D969vu8s0 : LPoly := [(1,w10),(-6,w13),(1,w23),(-1,w24),(-5,w25),(-1,w26),(-5,w30),(4,w32),(-56,w36),(-10,w38),(-1,w50),(4,w51),(4,w53),(35,w56),(-1,w65),(-6,w69),(-62,w74),(-1,w85),(-5,w91),(-42,w94),(1,w95),(-51,w98),(5,w100),(-1194,w106),(37,w109),(-51,w113),(-42,w124),(1,w127),(-5,w132),(1,w136),(-1,w137),(5,w138),(10,w140),(-62,w143),(162,w145),(-6,w148),(10,w149),(-1,w154),(5,w156),(1,w161)]
def D969vu8s1 : LPoly := [(-56,w173),(-5,w177),(-5,w181),(1,w185),(-6,w189),(1,w191),(-5,w292),(-5,w331),(-183,w339),(5,w342),(-5,w346),(-25,w364),(-1,w377),(1,w405),(-5,w408),(42,w410),(1,w414),(5,w425),(-21,w467),(-1,w471),(5,w477),(-1,w485),(-1,w508)]
def D969vu8 : LPoly := (D969vu8s0 ++ D969vu8s1)
def D969vu9s0 : LPoly := [(-1,w4),(-1,w5),(3,w10),(-10,w13),(2,w23),(-2,w24),(-6,w25),(-1,w26),(-7,w30),(4,w32),(-35,w36),(-4,w38),(-1,w50),(3,w51),(4,w53),(15,w56),(-1,w63),(-2,w65),(-9,w69),(-37,w74),(-2,w85),(-6,w91),(1,w92),(-19,w94),(1,w95),(-29,w98),(5,w100),(-337,w106),(14,w109),(-29,w113),(-19,w124),(1,w127),(-6,w132),(1,w136),(-2,w137),(1,w138),(6,w140),(-37,w143),(37,w145),(-9,w148)]
def D969vu9s1 : LPoly := [(6,w149),(-2,w154),(1,w156),(-1,w159),(1,w161),(-35,w173),(-7,w177),(-6,w181),(2,w185),(-10,w189),(3,w191),(-1,w194),(-1,w196),(-1,w287),(-5,w292),(-1,w308),(-7,w331),(1,w333),(-83,w339),(5,w342),(-7,w346),(-23,w364),(1,w370),(-4,w377),(2,w405),(-5,w408),(20,w410),(-1,w413),(2,w414),(-1,w421),(5,w425),(1,w432),(-20,w467),(-3,w471),(6,w477),(-3,w485),(-4,w508),(1,w510),(1,w513),(1,w517)]
def D969vu9 : LPoly := (D969vu9s0 ++ D969vu9s1)
def D969vu10s0 : LPoly := [(-1,w4),(-1,w5),(1,w10),(-4,w13),(-1,w25),(-2,w30),(1,w32),(-6,w36),(1,w53),(1,w56),(-1,w63),(-1,w65),(-3,w69),(-7,w74),(-1,w85),(-1,w91),(-2,w94),(-5,w98),(1,w100),(-29,w106),(1,w109),(-5,w113),(-2,w124),(-1,w132),(-1,w137),(1,w140),(-7,w143),(2,w145),(-3,w148),(1,w149),(-1,w154),(-1,w159),(-6,w173),(-2,w177),(-1,w181),(-4,w189),(1,w191),(-1,w194),(-1,w196),(-1,w287)]
def D969vu10s1 : LPoly := [(-1,w292),(-1,w308),(-3,w331),(1,w333),(-11,w339),(1,w342),(-3,w346),(-5,w364),(1,w370),(-3,w377),(1,w405),(-1,w408),(2,w410),(-1,w413),(1,w414),(-1,w421),(1,w425),(-1,w430),(1,w432),(-5,w467),(-2,w471),(1,w477),(-2,w485),(-3,w508),(1,w510),(1,w513),(2,w517)]
def D969vu10 : LPoly := (D969vu10s0 ++ D969vu10s1)
def D969v : UPoly := [(2,[(-1,w106)]),(3,[(-20,w106),(1,w145)]),(4,[(-160,w106),(15,w145),(-1,w339)]),(5,D969vu5),(6,D969vu6),(7,D969vu7),(8,D969vu8),(9,D969vu9),(10,D969vu10)]
lemma D969Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,2,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [1,5,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [1,2,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [1,2,5,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D969 : detFuel 10 M [1,2,5,6,7,8,9,10,11,12] 3 = D969v :=
  Eq.trans (layerStep 9 [1,2,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D969Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D910)) (addE (negE (mulE (Entry.off w426) D951)) (addE (mulE (Entry.off w366) D968) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D992vu6 : LPoly := [(72,w8),(10,w9),(10,w22),(9,w27),(1,w28),(1188,w29),(9,w35),(10,w42),(10,w52),(-9,w66),(1,w96),(55,w97),(1,w105),(1,w117),(1,w139),(-1,w284),(10,w330),(-1,w352)]
def D992vu7 : LPoly := [(1,w2),(1,w6),(1,w7),(168,w8),(34,w9),(1,w12),(1,w15),(1,w20),(33,w22),(27,w27),(9,w28),(1375,w29),(27,w35),(33,w42),(1,w46),(34,w52),(1,w55),(-28,w66),(-1,w71),(-1,w79),(7,w96),(120,w97),(-1,w102),(7,w105),(7,w117),(-1,w123),(7,w139),(-1,w142),(-7,w284),(1,w297),(1,w329),(36,w330),(1,w338),(-7,w352),(1,w363),(1,w404)]
def D992vu8s0 : LPoly := [(5,w2),(1,w3),(5,w6),(5,w7),(178,w8),(48,w9),(5,w12),(5,w15),(1,w16),(5,w20),(42,w22),(31,w27),(25,w28),(820,w29),(1,w34),(31,w35),(42,w42),(5,w46),(1,w49),(48,w52),(5,w55),(1,w58),(-35,w66),(-4,w71),(-4,w79),(1,w82),(16,w96),(126,w97),(-5,w102),(16,w105),(1,w116),(15,w117),(1,w120),(-4,w123),(16,w139),(-4,w142),(1,w151),(1,w153),(-15,w284),(-1,w289)]
def D992vu8s1 : LPoly := [(4,w297),(-1,w303),(5,w329),(56,w330),(-1,w335),(5,w338),(-1,w350),(-15,w352),(-1,w358),(5,w363),(5,w404),(-1,w407),(-1,w416),(-1,w420)]
def D992vu8 : LPoly := (D992vu8s0 ++ D992vu8s1)
def D992vu9s0 : LPoly := [(1,w0),(1,w1),(5,w2),(2,w3),(6,w6),(6,w7),(77,w8),(29,w9),(6,w12),(5,w15),(2,w16),(1,w18),(5,w20),(1,w21),(20,w22),(14,w27),(23,w28),(219,w29),(4,w34),(14,w35),(1,w41),(20,w42),(5,w46),(2,w49),(29,w52),(6,w55),(2,w58),(1,w60),(-15,w66),(-4,w71),(-3,w79),(1,w82),(14,w96),(56,w97),(-7,w102),(13,w105),(2,w116),(10,w117),(3,w120),(-3,w123)]
def D992vu9s1 : LPoly := [(14,w139),(-4,w142),(2,w151),(2,w153),(-10,w284),(-2,w289),(3,w297),(-2,w303),(7,w329),(35,w330),(-3,w335),(7,w338),(-2,w350),(-10,w352),(-4,w358),(7,w363),(7,w404),(-2,w407),(-2,w416),(-3,w420)]
def D992vu9 : LPoly := (D992vu9s0 ++ D992vu9s1)
def D992vu10s0 : LPoly := [(1,w0),(1,w1),(1,w2),(1,w3),(2,w6),(2,w7),(9,w8),(6,w9),(2,w12),(1,w15),(1,w16),(1,w18),(1,w20),(1,w21),(2,w22),(2,w27),(6,w28),(18,w29),(2,w34),(2,w35),(1,w41),(2,w42),(1,w45),(1,w46),(1,w49),(6,w52),(2,w55),(1,w58),(1,w60),(-1,w66),(-1,w71),(4,w96),(7,w97),(-2,w102),(3,w105),(1,w116),(1,w117),(1,w120),(4,w139),(-1,w142)]
def D992vu10s1 : LPoly := [(1,w151),(1,w153),(-1,w284),(-1,w289),(-1,w303),(3,w329),(6,w330),(-2,w335),(3,w338),(-1,w350),(-1,w352),(-3,w358),(3,w363),(3,w404),(-1,w407),(-1,w416),(-2,w420)]
def D992vu10 : LPoly := (D992vu10s0 ++ D992vu10s1)
def D992v : UPoly := [(2,[(1,w29)]),(3,[(19,w29)]),(4,[(1,w8),(144,w29),(1,w97)]),(5,[(14,w8),(1,w9),(1,w22),(1,w27),(559,w29),(1,w35),(1,w42),(1,w52),(-1,w66),(12,w97),(1,w330)]),(6,D992vu6),(7,D992vu7),(8,D992vu8),(9,D992vu9),(10,D992vu10)]
lemma D992Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,2,3,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [1,3,6,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.diag 2) (D [1,2,6,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.off w426) (D [1,2,3,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,6,8,9,10,11,12] 4)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D992 : detFuel 10 M [1,2,3,6,7,8,9,10,11,12] 3 = D992v :=
  Eq.trans (layerStep 9 [1,2,3,6,7,8,9,10,11,12] 3)
    (Eq.trans (D992Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D973)) (addE (mulE (Entry.diag 2) D977) (addE (negE (mulE (Entry.off w426) D985)) (addE (mulE (Entry.off w366) D991) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1000vu6 : LPoly := [(-1,w13),(-1,w25),(-1,w30),(-55,w36),(1,w64),(1,w67),(292,w72),(1,w77),(1,w83),(-8,w94),(-9,w98),(11,w103),(-949,w106),(-9,w113),(-8,w124),(10,w290),(-63,w339),(-1,w364)]
def D1000vu7 : LPoly := [(1,w10),(-7,w13),(1,w23),(-7,w25),(-7,w30),(-120,w36),(6,w64),(7,w67),(446,w72),(7,w77),(6,w83),(-1,w91),(-20,w94),(-28,w98),(41,w103),(-1036,w106),(1,w112),(-28,w113),(-20,w124),(-1,w132),(1,w172),(33,w290),(1,w304),(-1,w331),(1,w336),(-142,w339),(-1,w346),(-8,w364)]
def D1000vu8 : LPoly := [(-1,w4),(-1,w5),(4,w10),(-16,w13),(4,w23),(-15,w25),(-16,w30),(-126,w36),(1,w62),(10,w64),(15,w67),(340,w72),(15,w77),(10,w83),(1,w88),(-4,w91),(1,w93),(-17,w94),(-36,w98),(62,w103),(-580,w106),(6,w112),(-36,w113),(1,w121),(-17,w124),(-4,w132),(6,w172),(-1,w176),(1,w285),(42,w290),(1,w295),(5,w304),(-5,w331),(5,w336),(-152,w339),(-5,w346),(-20,w364),(-1,w377),(1,w466)]
def D1000vu9s0 : LPoly := [(-2,w4),(-2,w5),(4,w10),(-14,w13),(3,w23),(-10,w25),(-13,w30),(-56,w36),(2,w62),(6,w64),(12,w67),(114,w72),(12,w77),(6,w83),(2,w88),(-3,w91),(2,w93),(-4,w94),(-19,w98),(37,w103),(-144,w106),(9,w112),(-19,w113),(2,w121),(-4,w124),(1,w130),(-3,w132),(10,w172),(-3,w176),(1,w180),(1,w184),(2,w285),(20,w290),(2,w295),(5,w304),(1,w313),(-7,w331),(5,w336),(-71,w339),(1,w345)]
def D1000vu9s1 : LPoly := [(-7,w346),(1,w359),(-17,w364),(-4,w377),(4,w466),(-1,w470),(-1,w475),(-1,w483)]
def D1000vu9 : LPoly := (D1000vu9s0 ++ D1000vu9s1)
def D1000vu10s0 : LPoly := [(-1,w4),(-1,w5),(1,w10),(-4,w13),(-1,w25),(-3,w30),(-7,w36),(1,w62),(1,w64),(3,w67),(11,w72),(3,w77),(1,w83),(1,w88),(1,w93),(-3,w98),(7,w103),(-11,w106),(3,w112),(-3,w113),(1,w121),(1,w130),(4,w172),(-1,w176),(1,w180),(1,w184),(1,w285),(2,w290),(1,w295),(1,w304),(1,w313),(-3,w331),(1,w336),(-10,w339),(1,w345),(-3,w346),(1,w359),(-4,w364),(1,w375),(-3,w377)]
def D1000vu10s1 : LPoly := [(3,w466),(-1,w470),(-1,w475),(-2,w483)]
def D1000vu10 : LPoly := (D1000vu10s0 ++ D1000vu10s1)
def D1000v : UPoly := [(2,[(-1,w106)]),(3,[(1,w72),(-18,w106)]),(4,[(-1,w36),(16,w72),(-129,w106),(-1,w339)]),(5,[(-12,w36),(98,w72),(-1,w94),(-1,w98),(1,w103),(-473,w106),(-1,w113),(-1,w124),(1,w290),(-13,w339)]),(6,D1000vu6),(7,D1000vu7),(8,D1000vu8),(9,D1000vu9),(10,D1000vu10)]
lemma D1000Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,2,3,5,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [1,3,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.diag 2) (D [1,2,5,7,8,9,10,11,12] 4)) (addUP (mulEntry (Entry.off w366) (D [1,2,3,5,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1000 : detFuel 10 M [1,2,3,5,7,8,9,10,11,12] 3 = D1000v :=
  Eq.trans (layerStep 9 [1,2,3,5,7,8,9,10,11,12] 3)
    (Eq.trans (D1000Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D914)) (addE (mulE (Entry.diag 2) D951) (addE (mulE (Entry.off w366) D999) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1016vu6 : LPoly := [(1,w47),(-1,w61),(1,w107),(72,w125),(-10,w157),(11,w309),(11,w340),(10,w354),(1645,w366),(-11,w371),(10,w378),(11,w392),(-1,w411),(-1,w418),(11,w423),(-301,w426),(-1,w433),(-1,w441)]
def D1016vu7 : LPoly := [(-1,w37),(8,w47),(1,w48),(1,w57),(-7,w61),(1,w86),(9,w107),(1,w118),(169,w125),(-1,w128),(1,w133),(-1,w146),(1,w155),(-33,w157),(1,w301),(42,w309),(1,w332),(43,w340),(36,w354),(-1,w356),(2234,w366),(-42,w371),(36,w378),(43,w392),(1,w400),(-7,w411),(-7,w418),(42,w423),(-473,w426),(1,w431),(-7,w433),(-7,w441)]
def D1016vu8s0 : LPoly := [(1,w19),(1,w31),(-1,w33),(-5,w37),(-1,w39),(1,w43),(-1,w44),(21,w47),(4,w48),(-1,w54),(4,w57),(-1,w59),(-15,w61),(5,w86),(1,w99),(25,w107),(5,w118),(183,w125),(-5,w128),(5,w133),(-5,w146),(-1,w152),(5,w155),(-42,w157),(-1,w162),(1,w293),(6,w301),(67,w309),(1,w323),(6,w332),(73,w340),(-1,w343),(57,w354),(-6,w356),(1635,w366),(-67,w371),(57,w378),(73,w392),(-1,w395),(6,w400)]
def D1016vu8s1 : LPoly := [(-1,w406),(1,w409),(-15,w411),(-15,w418),(67,w423),(-371,w426),(6,w431),(-15,w433),(1,w439),(-15,w441),(-1,w446)]
def D1016vu8 : LPoly := (D1016vu8s0 ++ D1016vu8s1)
def D1016vu9s0 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(4,w19),(3,w31),(-3,w33),(-6,w37),(-1,w39),(3,w43),(-2,w44),(20,w47),(3,w48),(-2,w54),(3,w57),(-2,w59),(-10,w61),(1,w75),(1,w81),(5,w86),(4,w99),(23,w107),(-1,w110),(7,w118),(-1,w119),(83,w125),(-5,w128),(7,w133),(-1,w141),(1,w144),(-5,w146),(-2,w152),(5,w155),(-20,w157),(1,w160),(-2,w162),(1,w288),(3,w293),(9,w301),(43,w309),(3,w323)]
def D1016vu9s1 : LPoly := [(11,w332),(-1,w334),(51,w340),(-3,w343),(39,w354),(-9,w356),(564,w366),(-43,w371),(39,w378),(51,w392),(-3,w395),(11,w400),(-3,w406),(3,w409),(-11,w411),(-12,w418),(43,w423),(-126,w426),(9,w431),(-12,w433),(3,w439),(-11,w441),(1,w444),(-3,w446)]
def D1016vu9 : LPoly := (D1016vu9s0 ++ D1016vu9s1)
def D1016vu10s0 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(2,w31),(-1,w33),(-1,w37),(2,w43),(-1,w44),(5,w47),(-1,w54),(-1,w59),(-1,w61),(1,w70),(1,w75),(1,w81),(1,w86),(3,w99),(-1,w101),(5,w107),(-1,w110),(3,w118),(-1,w119),(11,w125),(-1,w128),(3,w133),(-1,w141),(1,w144),(-1,w146),(-1,w152),(1,w155),(-2,w157),(1,w160),(-1,w162),(2,w288),(2,w293),(3,w301),(8,w309),(2,w323),(6,w332)]
def D1016vu10s1 : LPoly := [(-2,w334),(10,w340),(-2,w343),(9,w354),(-3,w356),(65,w366),(-8,w371),(9,w378),(10,w392),(-2,w395),(6,w400),(-2,w406),(2,w409),(-2,w411),(-3,w418),(8,w423),(-12,w426),(3,w431),(-3,w433),(2,w439),(-2,w441),(2,w444),(-2,w446)]
def D1016vu10 : LPoly := (D1016vu10s0 ++ D1016vu10s1)
def D1016v : UPoly := [(2,[(1,w366)]),(3,[(20,w366),(-1,w426)]),(4,[(1,w125),(162,w366),(-16,w426)]),(5,[(14,w125),(-1,w157),(1,w309),(1,w340),(1,w354),(687,w366),(-1,w371),(1,w378),(1,w392),(1,w423),(-99,w426)]),(6,D1016vu6),(7,D1016vu7),(8,D1016vu8),(9,D1016vu9),(10,D1016vu10)]
lemma D1016Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,2,4,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [1,4,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [1,2,4,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [1,2,4,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1016 : detFuel 10 M [1,2,4,6,7,8,9,10,11,12] 3 = D1016v :=
  Eq.trans (layerStep 9 [1,2,4,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1016Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D818)) (addE (negE (mulE (Entry.off w426) D1009)) (addE (mulE (Entry.off w366) D1015) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1021vu6 : LPoly := [(-1,w37),(10,w47),(-10,w84),(1,w107),(63,w125),(-1,w291),(-1,w299),(-301,w306),(-1,w314),(-1,w321),(10,w340),(10,w354),(-11,w361),(1388,w366),(10,w378),(10,w392)]
def D1021vu7 : LPoly := [(1,w19),(1,w31),(-7,w37),(1,w43),(36,w47),(-1,w73),(-33,w84),(8,w107),(1,w118),(-1,w122),(142,w125),(1,w133),(-7,w291),(-7,w299),(-473,w306),(-7,w314),(-7,w321),(1,w332),(36,w340),(36,w354),(-42,w361),(1841,w366),(-1,w376),(36,w378),(36,w392),(1,w400)]
def D1021vu8 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(5,w19),(5,w31),(-15,w37),(5,w43),(56,w47),(-5,w73),(-1,w80),(-42,w84),(-1,w89),(1,w99),(20,w107),(5,w118),(-5,w122),(152,w125),(5,w133),(-1,w286),(-15,w291),(-15,w299),(-371,w306),(-15,w314),(-15,w321),(-1,w326),(6,w332),(-1,w337),(57,w340),(57,w354),(-67,w361),(1333,w366),(-6,w376),(57,w378),(-1,w389),(57,w392),(6,w400)]
def D1021vu9 : LPoly := [(-3,w11),(-2,w14),(-2,w17),(7,w19),(7,w31),(-10,w37),(7,w43),(35,w47),(-1,w68),(-5,w73),(-2,w80),(-20,w84),(-2,w89),(4,w99),(-1,w104),(17,w107),(7,w118),(-5,w122),(71,w125),(-1,w131),(7,w133),(-3,w286),(-11,w291),(-12,w299),(-126,w306),(-12,w314),(-11,w321),(-3,w326),(11,w332),(-3,w337),(38,w340),(39,w354),(-43,w361),(464,w366),(-9,w376),(39,w378),(-3,w389),(38,w392),(-1,w398),(11,w400)]
def D1021vu10 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(3,w31),(-1,w37),(3,w43),(6,w47),(-1,w68),(-1,w73),(-1,w80),(-2,w84),(-1,w89),(3,w99),(-1,w104),(4,w107),(3,w118),(-1,w122),(10,w125),(-1,w131),(3,w133),(-2,w286),(-2,w291),(-3,w299),(-12,w306),(-3,w314),(-2,w321),(-2,w326),(6,w332),(-2,w337),(8,w340),(9,w354),(-8,w361),(55,w366),(-3,w376),(9,w378),(-2,w389),(8,w392),(-2,w398),(6,w400)]
def D1021v : UPoly := [(2,[(1,w366)]),(3,[(-1,w306),(19,w366)]),(4,[(1,w125),(-16,w306),(147,w366)]),(5,[(1,w47),(-1,w84),(13,w125),(-99,w306),(1,w340),(1,w354),(-1,w361),(599,w366),(1,w378),(1,w392)]),(6,D1021vu6),(7,D1021vu7),(8,D1021vu8),(9,D1021vu9),(10,D1021vu10)]
lemma D1021Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [1,2,3,4,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [1,3,4,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.diag 2) (D [1,2,4,7,8,9,10,11,12] 4)) (addUP (mulEntry (Entry.off w366) (D [1,2,3,4,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1021 : detFuel 10 M [1,2,3,4,7,8,9,10,11,12] 3 = D1021v :=
  Eq.trans (layerStep 9 [1,2,3,4,7,8,9,10,11,12] 3)
    (Eq.trans (D1021Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D850)) (addE (mulE (Entry.diag 2) D1009) (addE (mulE (Entry.off w366) D1020) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1162vu7 : LPoly := [(1,w374),(1,w382),(1,w397),(-7,w403),(1,w429),(-7,w435),(1,w443),(29,w448),(1,w503),(1,w522),(33,w531),(1,w634),(-7,w640),(1,w657),(1,w665),(28,w670),(-9,w708),(-1,w721),(-1,w724),(-168,w728),(-1,w730),(-1,w734)]
def D1162vu8 : LPoly := [(7,w374),(5,w382),(5,w397),(-16,w403),(5,w429),(-15,w435),(4,w443),(40,w448),(5,w503),(5,w522),(1,w526),(42,w531),(1,w535),(-1,w616),(-1,w620),(5,w634),(-16,w640),(-1,w654),(4,w657),(4,w665),(35,w670),(-1,w702),(-25,w708),(-5,w721),(-5,w724),(-178,w728),(-5,w730),(-5,w734)]
def D1162vu9 : LPoly := [(13,w374),(6,w382),(7,w397),(-13,w403),(6,w429),(-9,w435),(5,w443),(21,w448),(1,w490),(1,w497),(5,w503),(1,w516),(5,w522),(2,w526),(20,w531),(2,w535),(-3,w616),(-2,w620),(7,w634),(-14,w640),(-1,w654),(3,w657),(4,w665),(15,w670),(-1,w695),(-4,w702),(-23,w708),(-1,w715),(-1,w718),(-5,w721),(-6,w724),(-77,w728),(-6,w730),(-5,w734),(-1,w736)]
def D1162vu10 : LPoly := [(1,w258),(5,w374),(2,w382),(3,w397),(-3,w403),(2,w429),(2,w443),(2,w448),(1,w482),(1,w490),(1,w497),(1,w503),(1,w516),(1,w522),(1,w526),(2,w531),(1,w535),(-1,w616),(-1,w620),(2,w634),(-4,w640),(1,w665),(1,w670),(-1,w691),(-1,w695),(-2,w702),(-6,w708),(-1,w715),(-1,w718),(-1,w721),(-2,w724),(-9,w728),(-2,w730),(-1,w734),(-1,w736)]
def D1162v : UPoly := [(4,[(-1,w728)]),(5,[(1,w448),(1,w531),(1,w670),(-14,w728)]),(6,[(-1,w403),(-1,w435),(9,w448),(10,w531),(-1,w640),(9,w670),(-1,w708),(-72,w728)]),(7,D1162vu7),(8,D1162vu8),(9,D1162vu9),(10,D1162vu10)]
lemma D1162Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,4,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [0,4,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,4,5,6,8,9,10,11,12] 4)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1162 : detFuel 10 M [0,4,5,6,7,8,9,10,11,12] 3 = D1162v :=
  Eq.trans (layerStep 9 [0,4,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1162Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D1119)) (addE (mulE (Entry.off w366) D1161) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D1231vu6 : LPoly := [(-1,w255),(10,w265),(1,w324),(11,w368),(1,w386),(292,w393),(1,w401),(1,w440),(-10,w593),(-11,w612),(-10,w623),(-1573,w630),(-10,w638),(-11,w642),(-10,w662)]
def D1231vu7 : LPoly := [(1,w228),(1,w247),(-7,w255),(1,w261),(36,w265),(6,w324),(1,w355),(41,w368),(7,w386),(447,w393),(7,w401),(6,w440),(-1,w588),(-34,w593),(-1,w604),(-41,w612),(-35,w623),(-2067,w630),(-35,w638),(-41,w642),(-1,w645),(-34,w662),(-1,w667)]
def D1231vu8 : LPoly := [(-1,w219),(-1,w223),(-1,w226),(5,w228),(5,w247),(-15,w255),(5,w261),(56,w265),(1,w311),(1,w319),(10,w324),(6,w355),(62,w368),(15,w386),(345,w393),(15,w401),(1,w424),(10,w440),(1,w445),(-1,w582),(-5,w588),(-48,w593),(-1,w599),(-6,w604),(-62,w612),(-52,w623),(-1463,w630),(-52,w638),(-62,w642),(-6,w645),(-1,w651),(-48,w662),(-5,w667),(-1,w671)]
def D1231vu9 : LPoly := [(-3,w219),(-2,w223),(-2,w226),(7,w228),(7,w247),(-10,w255),(7,w261),(35,w265),(1,w302),(2,w311),(2,w319),(6,w324),(9,w355),(37,w368),(13,w386),(120,w393),(13,w401),(2,w424),(6,w440),(2,w445),(-1,w577),(-2,w582),(-6,w588),(-29,w593),(-2,w599),(-9,w604),(-37,w612),(-34,w623),(-496,w630),(-34,w638),(-37,w642),(-9,w645),(-2,w651),(-29,w662),(-6,w667),(-2,w671),(-1,w673)]
def D1231vu10 : LPoly := [(-2,w219),(-1,w223),(-1,w226),(3,w228),(3,w247),(-1,w255),(3,w261),(6,w265),(1,w302),(1,w311),(1,w319),(1,w324),(4,w355),(6,w368),(4,w386),(13,w393),(4,w401),(1,w424),(1,w440),(1,w445),(-1,w577),(-1,w582),(-2,w588),(-6,w593),(-1,w599),(-4,w604),(-6,w612),(-8,w623),(-58,w630),(-8,w638),(-6,w642),(-4,w645),(-1,w651),(-6,w662),(-2,w667),(-1,w671),(-1,w673)]
def D1231v : UPoly := [(2,[(-1,w630)]),(3,[(1,w393),(-20,w630)]),(4,[(16,w393),(-161,w630)]),(5,[(1,w265),(1,w368),(98,w393),(-1,w593),(-1,w612),(-1,w623),(-673,w630),(-1,w638),(-1,w642),(-1,w662)]),(6,D1231vu6),(7,D1231vu7),(8,D1231vu8),(9,D1231vu9),(10,D1231vu10)]
lemma D1231Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,3,4,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [0,4,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [0,3,4,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,3,4,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1231 : detFuel 10 M [0,3,4,6,7,8,9,10,11,12] 3 = D1231v :=
  Eq.trans (layerStep 9 [0,3,4,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1231Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D1181)) (addE (negE (mulE (Entry.off w426) D1213)) (addE (mulE (Entry.off w366) D1230) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1248vu6 : LPoly := [(1,w328),(1,w369),(-10,w380),(1,w394),(56,w402),(1,w488),(63,w501),(1,w597),(1,w619),(1,w631),(55,w639),(-1,w694),(-1,w701),(-385,w707),(-1,w709),(-1,w714)]
def D1248vu7 : LPoly := [(-1,w312),(-1,w316),(-1,w325),(7,w328),(8,w369),(-36,w380),(7,w394),(128,w402),(8,w488),(1,w496),(142,w501),(1,w506),(-1,w594),(7,w597),(-1,w613),(7,w619),(7,w631),(120,w639),(-8,w694),(-8,w701),(-692,w707),(-8,w709),(-8,w714)]
def D1248vu8 : LPoly := [(-6,w312),(-5,w316),(-4,w325),(17,w328),(21,w369),(-55,w380),(17,w394),(147,w402),(1,w480),(20,w488),(5,w496),(152,w501),(5,w506),(1,w583),(1,w585),(-4,w594),(16,w597),(-4,w613),(15,w619),(16,w631),(126,w639),(-1,w690),(-20,w694),(-21,w701),(-643,w707),(-21,w709),(-20,w714),(-1,w716)]
def D1248vu9 : LPoly := [(-10,w312),(-7,w316),(-5,w325),(17,w328),(20,w369),(-31,w380),(17,w394),(76,w402),(4,w480),(17,w488),(7,w496),(71,w501),(7,w506),(2,w583),(2,w585),(-4,w594),(14,w597),(-3,w613),(10,w619),(13,w631),(56,w639),(-4,w690),(-17,w694),(-20,w701),(-277,w707),(-20,w709),(-17,w714),(-4,w716)]
def D1248vu10 : LPoly := [(-5,w312),(-3,w316),(-2,w325),(6,w328),(6,w369),(-3,w380),(6,w394),(12,w402),(3,w480),(4,w488),(3,w496),(10,w501),(3,w506),(1,w583),(1,w585),(-1,w594),(4,w597),(1,w619),(3,w631),(7,w639),(-3,w690),(-4,w694),(-6,w701),(-40,w707),(-6,w709),(-4,w714),(-3,w716)]
def D1248v : UPoly := [(3,[(-1,w707)]),(4,[(1,w402),(1,w501),(1,w639),(-17,w707)]),(5,[(-1,w380),(12,w402),(13,w501),(12,w639),(-114,w707)]),(6,D1248vu6),(7,D1248vu7),(8,D1248vu8),(9,D1248vu9),(10,D1248vu10)]
lemma D1248Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,3,4,5,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [0,4,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,3,4,5,8,9,10,11,12] 4)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1248 : detFuel 10 M [0,3,4,5,7,8,9,10,11,12] 3 = D1248v :=
  Eq.trans (layerStep 9 [0,3,4,5,7,8,9,10,11,12] 3)
    (Eq.trans (D1248Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D1119)) (addE (mulE (Entry.off w366) D1247) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D1262vu6 : LPoly := [(-1,w222),(-1,w239),(-1,w246),(-55,w254),(-1,w301),(-62,w309),(-1,w332),(-62,w340),(-63,w354),(-5787,w366),(-63,w378),(-62,w392),(-1,w400),(-62,w423),(-1,w431),(-55,w478),(-1,w486),(-1,w495),(-1,w514)]
def D1262vu7 : LPoly := [(1,w218),(-7,w222),(1,w235),(-7,w239),(-7,w246),(-120,w254),(-1,w293),(-8,w301),(-137,w309),(-1,w323),(-8,w332),(-136,w340),(-142,w354),(-5974,w366),(-142,w378),(-136,w392),(-8,w400),(-1,w409),(-137,w423),(-8,w431),(-1,w439),(-120,w478),(-7,w486),(-7,w495),(1,w499),(-7,w514),(1,w518)]
def D1262vu8 : LPoly := [(-1,w209),(-1,w211),(4,w218),(-16,w222),(4,w235),(-15,w239),(-16,w246),(-126,w254),(-1,w288),(-4,w293),(-20,w301),(-147,w309),(-4,w323),(-20,w332),(-141,w340),(-154,w354),(-3401,w366),(-154,w378),(-141,w392),(-20,w400),(-4,w409),(-147,w423),(-20,w431),(-4,w439),(-1,w444),(-126,w478),(-16,w486),(-15,w495),(4,w499),(-16,w514),(4,w518),(-1,w525),(-1,w527)]
def D1262vu9 : LPoly := [(-2,w209),(-2,w211),(4,w218),(-14,w222),(3,w235),(-10,w239),(-13,w246),(-56,w254),(-3,w288),(-5,w293),(-18,w301),(-73,w309),(-5,w323),(-18,w332),(-63,w340),(-77,w354),(-938,w366),(-77,w378),(-63,w392),(-18,w400),(-5,w409),(-73,w423),(-18,w431),(-5,w439),(-3,w444),(-56,w478),(-13,w486),(-10,w495),(3,w499),(-14,w514),(4,w518),(-2,w525),(-2,w527)]
def D1262vu10 : LPoly := [(-1,w209),(-1,w211),(1,w218),(-4,w222),(-1,w239),(-3,w246),(-7,w254),(-2,w288),(-2,w293),(-5,w301),(-13,w309),(-2,w323),(-5,w332),(-8,w340),(-14,w354),(-90,w366),(-14,w378),(-8,w392),(-5,w400),(-2,w409),(-13,w423),(-5,w431),(-2,w439),(-2,w444),(-7,w478),(-3,w486),(-1,w495),(-4,w514),(1,w518),(-1,w525),(-1,w527)]
def D1262v : UPoly := [(1,[(-1,w366)]),(2,[(-23,w366)]),(3,[(-218,w366)]),(4,[(-1,w254),(-1,w309),(-1,w340),(-1,w354),(-1107,w366),(-1,w378),(-1,w392),(-1,w423),(-1,w478)]),(5,[(-12,w254),(-13,w309),(-13,w340),(-13,w354),(-3279,w366),(-13,w378),(-13,w392),(-13,w423),(-12,w478)]),(6,D1262vu6),(7,D1262vu7),(8,D1262vu8),(9,D1262vu9),(10,D1262vu10)]
lemma D1262Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,3,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 2) (D [0,5,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [0,3,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,3,5,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1262 : detFuel 10 M [0,3,5,6,7,8,9,10,11,12] 3 = D1262v :=
  Eq.trans (layerStep 9 [0,3,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1262Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 2) D1253)) (addE (negE (mulE (Entry.off w426) D1257)) (addE (mulE (Entry.off w366) D1261) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1312vu6 : LPoly := [(-10,w254),(-1,w256),(9,w278),(-12,w309),(-11,w340),(-11,w354),(-1945,w366),(11,w371),(-11,w378),(-11,w392),(1,w411),(1,w418),(-12,w423),(292,w426),(1,w433),(1,w441),(-10,w478)]
def D1312vu7 : LPoly := [(-1,w222),(-1,w239),(-1,w246),(1,w248),(-36,w254),(-6,w256),(1,w271),(1,w274),(28,w278),(-1,w301),(-50,w309),(-1,w332),(-42,w340),(-43,w354),(1,w356),(-2698,w366),(41,w371),(-43,w378),(-42,w392),(-1,w400),(6,w411),(7,w418),(-50,w423),(446,w426),(-1,w431),(7,w433),(6,w441),(-36,w478),(-1,w486),(-1,w495),(-1,w514)]
def D1312vu8s0 : LPoly := [(1,w218),(-6,w222),(1,w235),(-1,w236),(-5,w239),(-1,w240),(-5,w246),(4,w248),(-56,w254),(-10,w256),(-1,w269),(4,w271),(4,w274),(35,w278),(-1,w293),(-7,w301),(-87,w309),(-1,w323),(-6,w332),(-67,w340),(1,w343),(-72,w354),(6,w356),(-1983,w366),(62,w371),(-72,w378),(-67,w392),(1,w395),(-6,w400),(1,w406),(-1,w409),(10,w411),(15,w418),(-87,w423),(340,w426),(-7,w431),(15,w433),(-1,w439),(10,w441),(1,w446)]
def D1312vu8s1 : LPoly := [(-56,w478),(-5,w486),(-5,w495),(1,w499),(-6,w514),(1,w518)]
def D1312vu8 : LPoly := (D1312vu8s0 ++ D1312vu8s1)
def D1312vu9s0 : LPoly := [(-1,w209),(-1,w211),(3,w218),(-10,w222),(2,w235),(-2,w236),(-6,w239),(-1,w240),(-7,w246),(4,w248),(-35,w254),(-4,w256),(-1,w269),(3,w271),(4,w274),(15,w278),(-1,w288),(-3,w293),(-13,w301),(-60,w309),(-3,w323),(-10,w332),(1,w334),(-42,w340),(2,w343),(-49,w354),(9,w356),(-676,w366),(37,w371),(-49,w378),(-42,w392),(2,w395),(-10,w400),(2,w406),(-3,w409),(6,w411),(12,w418),(-60,w423),(114,w426),(-13,w431)]
def D1312vu9s1 : LPoly := [(12,w433),(-3,w439),(6,w441),(-1,w444),(2,w446),(-35,w478),(-7,w486),(-6,w495),(2,w499),(-10,w514),(3,w518),(-1,w525),(-1,w527)]
def D1312vu9 : LPoly := (D1312vu9s0 ++ D1312vu9s1)
def D1312vu10s0 : LPoly := [(-1,w209),(-1,w211),(1,w218),(-4,w222),(-1,w239),(-2,w246),(1,w248),(-6,w254),(1,w274),(1,w278),(-2,w288),(-2,w293),(-5,w301),(-13,w309),(-2,w323),(-4,w332),(1,w334),(-7,w340),(1,w343),(-11,w354),(3,w356),(-77,w366),(7,w371),(-11,w378),(-7,w392),(1,w395),(-4,w400),(1,w406),(-2,w409),(1,w411),(3,w418),(-13,w423),(11,w426),(-5,w431),(3,w433),(-2,w439),(1,w441),(-2,w444),(1,w446),(-6,w478)]
def D1312vu10s1 : LPoly := [(-2,w486),(-1,w495),(-4,w514),(1,w518),(-1,w525),(-1,w527)]
def D1312vu10 : LPoly := (D1312vu10s0 ++ D1312vu10s1)
def D1312v : UPoly := [(2,[(-1,w366)]),(3,[(-21,w366),(1,w426)]),(4,[(-178,w366),(16,w426)]),(5,[(-1,w254),(1,w278),(-1,w309),(-1,w340),(-1,w354),(-786,w366),(1,w371),(-1,w378),(-1,w392),(-1,w423),(98,w426),(-1,w478)]),(6,D1312vu6),(7,D1312vu7),(8,D1312vu8),(9,D1312vu9),(10,D1312vu10)]
lemma D1312Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,2,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,5,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [0,2,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,2,5,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1312 : detFuel 10 M [0,2,5,6,7,8,9,10,11,12] 3 = D1312v :=
  Eq.trans (layerStep 9 [0,2,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1312Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1253)) (addE (negE (mulE (Entry.off w426) D1294)) (addE (mulE (Entry.off w366) D1311) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1335vu6 : LPoly := [(72,w215),(10,w217),(10,w234),(9,w241),(1,w243),(1188,w245),(9,w253),(10,w260),(10,w273),(-9,w298),(1,w351),(55,w353),(1,w365),(1,w385),(1,w417)]
def D1335vu7 : LPoly := [(1,w206),(1,w212),(1,w213),(168,w215),(34,w217),(1,w221),(1,w224),(1,w230),(33,w234),(27,w241),(9,w243),(1375,w245),(27,w253),(33,w260),(1,w264),(34,w273),(1,w277),(-28,w298),(-1,w305),(-1,w317),(7,w351),(120,w353),(-1,w360),(7,w365),(7,w385),(-1,w391),(7,w417),(-1,w422)]
def D1335vu8 : LPoly := [(5,w206),(1,w208),(5,w212),(5,w213),(178,w215),(48,w217),(5,w221),(5,w224),(1,w225),(5,w230),(42,w234),(31,w241),(25,w243),(820,w245),(1,w251),(31,w253),(42,w260),(5,w264),(1,w268),(48,w273),(5,w277),(1,w280),(-35,w298),(-4,w305),(-4,w317),(1,w320),(16,w351),(126,w353),(-5,w360),(16,w365),(1,w384),(15,w385),(1,w388),(-4,w391),(16,w417),(-4,w422),(1,w436),(1,w438)]
def D1335vu9s0 : LPoly := [(1,w202),(1,w204),(5,w206),(2,w208),(6,w212),(6,w213),(77,w215),(29,w217),(6,w221),(5,w224),(2,w225),(1,w227),(5,w230),(1,w232),(20,w234),(14,w241),(23,w243),(219,w245),(4,w251),(14,w253),(1,w259),(20,w260),(5,w264),(2,w268),(29,w273),(6,w277),(2,w280),(1,w282),(-15,w298),(-4,w305),(-3,w317),(1,w320),(14,w351),(56,w353),(-7,w360),(13,w365),(2,w384),(10,w385),(3,w388),(-3,w391)]
def D1335vu9s1 : LPoly := [(14,w417),(-4,w422),(2,w436),(2,w438)]
def D1335vu9 : LPoly := (D1335vu9s0 ++ D1335vu9s1)
def D1335vu10s0 : LPoly := [(1,w202),(1,w204),(1,w206),(1,w208),(2,w212),(2,w213),(9,w215),(6,w217),(2,w221),(1,w224),(1,w225),(1,w227),(1,w230),(1,w232),(2,w234),(2,w241),(6,w243),(18,w245),(2,w251),(2,w253),(1,w259),(2,w260),(1,w263),(1,w264),(1,w268),(6,w273),(2,w277),(1,w280),(1,w282),(-1,w298),(-1,w305),(4,w351),(7,w353),(-2,w360),(3,w365),(1,w384),(1,w385),(1,w388),(4,w417),(-1,w422)]
def D1335vu10s1 : LPoly := [(1,w436),(1,w438)]
def D1335vu10 : LPoly := (D1335vu10s0 ++ D1335vu10s1)
def D1335v : UPoly := [(2,[(1,w245)]),(3,[(19,w245)]),(4,[(1,w215),(144,w245),(1,w353)]),(5,[(14,w215),(1,w217),(1,w234),(1,w241),(559,w245),(1,w253),(1,w260),(1,w273),(-1,w298),(12,w353)]),(6,D1335vu6),(7,D1335vu7),(8,D1335vu8),(9,D1335vu9),(10,D1335vu10)]
lemma D1335Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,2,3,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,3,6,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.diag 2) (D [0,2,6,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.off w426) (D [0,2,3,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,6,8,9,10,11,12] 4)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1335 : detFuel 10 M [0,2,3,6,7,8,9,10,11,12] 3 = D1335v :=
  Eq.trans (layerStep 9 [0,2,3,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1335Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1316)) (addE (mulE (Entry.diag 2) D1320) (addE (negE (mulE (Entry.off w426) D1328)) (addE (mulE (Entry.off w366) D1334) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1343vu6 : LPoly := [(-1,w222),(-1,w239),(-1,w246),(-55,w254),(1,w291),(1,w299),(364,w306),(1,w314),(1,w321),(-9,w340),(-10,w354),(12,w361),(-1334,w366),(-10,w378),(-9,w392)]
def D1343vu7 : LPoly := [(1,w218),(-7,w222),(1,w235),(-7,w239),(-7,w246),(-120,w254),(7,w291),(8,w299),(614,w306),(8,w314),(7,w321),(-1,w332),(-28,w340),(-36,w354),(50,w361),(-1728,w366),(1,w376),(-36,w378),(-28,w392),(-1,w400),(1,w476)]
def D1343vu8 : LPoly := [(-1,w209),(-1,w211),(4,w218),(-16,w222),(4,w235),(-15,w239),(-16,w246),(-126,w254),(1,w286),(15,w291),(20,w299),(518,w306),(20,w314),(15,w321),(1,w326),(-5,w332),(1,w337),(-37,w340),(-57,w354),(87,w361),(-1223,w366),(7,w376),(-57,w378),(1,w389),(-37,w392),(-5,w400),(6,w476),(-1,w484)]
def D1343vu9 : LPoly := [(-2,w209),(-2,w211),(4,w218),(-14,w222),(3,w235),(-10,w239),(-13,w246),(-56,w254),(3,w286),(11,w291),(18,w299),(191,w306),(18,w314),(11,w321),(3,w326),(-7,w332),(3,w337),(-21,w340),(-39,w354),(60,w361),(-421,w366),(13,w376),(-39,w378),(3,w389),(-21,w392),(1,w398),(-7,w400),(10,w476),(-3,w484),(1,w494),(1,w498)]
def D1343vu10 : LPoly := [(-1,w209),(-1,w211),(1,w218),(-4,w222),(-1,w239),(-3,w246),(-7,w254),(2,w286),(2,w291),(5,w299),(20,w306),(5,w314),(2,w321),(2,w326),(-3,w332),(2,w337),(-4,w340),(-9,w354),(13,w361),(-51,w366),(5,w376),(-9,w378),(2,w389),(-4,w392),(2,w398),(-3,w400),(4,w476),(-1,w484),(1,w494),(1,w498)]
def D1343v : UPoly := [(2,[(-1,w366)]),(3,[(1,w306),(-19,w366)]),(4,[(-1,w254),(17,w306),(-146,w366)]),(5,[(-12,w254),(112,w306),(-1,w340),(-1,w354),(1,w361),(-587,w366),(-1,w378),(-1,w392)]),(6,D1343vu6),(7,D1343vu7),(8,D1343vu8),(9,D1343vu9),(10,D1343vu10)]
lemma D1343Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,2,3,5,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,3,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.diag 2) (D [0,2,5,7,8,9,10,11,12] 4)) (addUP (mulEntry (Entry.off w366) (D [0,2,3,5,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1343 : detFuel 10 M [0,2,3,5,7,8,9,10,11,12] 3 = D1343v :=
  Eq.trans (layerStep 9 [0,2,3,5,7,8,9,10,11,12] 3)
    (Eq.trans (D1343Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1257)) (addE (mulE (Entry.diag 2) D1294) (addE (mulE (Entry.off w366) D1342) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1359vu6 : LPoly := [(1,w265),(-1,w283),(1,w368),(72,w393),(-10,w442),(-1,w593),(-1,w612),(-1,w623),(-448,w630),(1,w633),(-1,w638),(-1,w642),(-1,w662),(72,w664)]
def D1359vu7 : LPoly := [(-1,w255),(8,w265),(1,w266),(1,w279),(-7,w283),(1,w324),(9,w368),(1,w386),(169,w393),(-1,w396),(1,w401),(-1,w428),(1,w440),(-33,w442),(-9,w593),(-9,w612),(-8,w623),(-833,w630),(9,w633),(-8,w638),(-9,w642),(1,w653),(1,w659),(-9,w662),(168,w664),(1,w669),(1,w672)]
def D1359vu8s0 : LPoly := [(1,w228),(1,w247),(-1,w249),(-5,w255),(-1,w257),(1,w261),(-1,w262),(21,w265),(4,w266),(-1,w275),(4,w279),(-1,w281),(-15,w283),(5,w324),(1,w355),(25,w368),(5,w386),(183,w393),(-5,w396),(5,w401),(-5,w428),(-1,w437),(5,w440),(-42,w442),(-1,w447),(-1,w588),(-25,w593),(-1,w604),(-25,w612),(-21,w623),(1,w624),(-789,w630),(25,w633),(-21,w638),(-25,w642),(-1,w645),(5,w653),(5,w659),(-25,w662),(178,w664)]
def D1359vu8s1 : LPoly := [(-1,w667),(5,w669),(5,w672)]
def D1359vu8 : LPoly := (D1359vu8s0 ++ D1359vu8s1)
def D1359vu9s0 : LPoly := [(-1,w219),(-1,w223),(-1,w226),(4,w228),(3,w247),(-3,w249),(-6,w255),(-1,w257),(3,w261),(-2,w262),(20,w265),(3,w266),(-2,w275),(3,w279),(-2,w281),(-10,w283),(1,w311),(1,w319),(5,w324),(4,w355),(23,w368),(-1,w373),(7,w386),(-1,w387),(83,w393),(-5,w396),(7,w401),(-1,w419),(1,w424),(-5,w428),(-2,w437),(5,w440),(-20,w442),(1,w445),(-2,w447),(-1,w582),(-4,w588),(-23,w593),(-1,w599),(-4,w604)]
def D1359vu9s1 : LPoly := [(-23,w612),(1,w615),(-20,w623),(4,w624),(-339,w630),(23,w633),(-20,w638),(-23,w642),(1,w643),(-4,w645),(1,w648),(-1,w651),(5,w653),(6,w659),(-23,w662),(77,w664),(-4,w667),(6,w669),(-1,w671),(5,w672),(1,w674)]
def D1359vu9 : LPoly := (D1359vu9s0 ++ D1359vu9s1)
def D1359vu10s0 : LPoly := [(-2,w219),(-1,w223),(-1,w226),(3,w228),(2,w247),(-1,w249),(-1,w255),(2,w261),(-1,w262),(5,w265),(-1,w275),(-1,w281),(-1,w283),(1,w302),(1,w311),(1,w319),(1,w324),(3,w355),(-1,w357),(5,w368),(-1,w373),(3,w386),(-1,w387),(11,w393),(-1,w396),(3,w401),(-1,w419),(1,w424),(-1,w428),(-1,w437),(1,w440),(-2,w442),(1,w445),(-1,w447),(-1,w577),(-1,w582),(-2,w588),(-6,w593),(-1,w599),(-3,w604)]
def D1359vu10s1 : LPoly := [(1,w606),(-5,w612),(1,w615),(-6,w623),(2,w624),(-48,w630),(6,w633),(-6,w638),(-5,w642),(1,w643),(-3,w645),(1,w648),(-1,w651),(1,w653),(2,w659),(-6,w662),(9,w664),(-2,w667),(2,w669),(-1,w671),(1,w672),(-1,w673),(1,w674)]
def D1359vu10 : LPoly := (D1359vu10s0 ++ D1359vu10s1)
def D1359v : UPoly := [(3,[(-1,w630)]),(4,[(1,w393),(-18,w630),(1,w664)]),(5,[(14,w393),(-1,w442),(-127,w630),(14,w664)]),(6,D1359vu6),(7,D1359vu7),(8,D1359vu8),(9,D1359vu9),(10,D1359vu10)]
lemma D1359Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,2,4,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,4,6,7,8,9,10,11,12] 4))) (addUP (negUP (mulEntry (Entry.off w426) (D [0,2,4,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,2,4,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1359 : detFuel 10 M [0,2,4,6,7,8,9,10,11,12] 3 = D1359v :=
  Eq.trans (layerStep 9 [0,2,4,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1359Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1181)) (addE (negE (mulE (Entry.off w426) D1352)) (addE (mulE (Entry.off w366) D1358) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1364vu7 : LPoly := [(1,w228),(1,w247),(-7,w255),(1,w261),(36,w265),(-1,w307),(-33,w322),(8,w368),(1,w386),(-1,w390),(142,w393),(1,w401),(1,w580),(1,w587),(168,w591),(1,w596),(1,w598),(-8,w612),(-8,w623),(9,w627),(-692,w630),(-8,w638),(-8,w642)]
def D1364vu8 : LPoly := [(-1,w219),(-1,w223),(-1,w226),(5,w228),(5,w247),(-15,w255),(5,w261),(56,w265),(-5,w307),(-1,w318),(-42,w322),(-1,w327),(1,w355),(20,w368),(5,w386),(-5,w390),(152,w393),(5,w401),(5,w580),(5,w587),(178,w591),(5,w596),(5,w598),(-1,w604),(-20,w612),(-21,w623),(25,w627),(-643,w630),(1,w636),(-21,w638),(-20,w642),(-1,w645)]
def D1364vu9 : LPoly := [(-3,w219),(-2,w223),(-2,w226),(7,w228),(7,w247),(-10,w255),(7,w261),(35,w265),(-1,w300),(-5,w307),(-2,w318),(-20,w322),(-2,w327),(4,w355),(-1,w362),(17,w368),(7,w386),(-5,w390),(71,w393),(-1,w399),(7,w401),(1,w575),(5,w580),(6,w587),(77,w591),(6,w596),(5,w598),(1,w600),(-4,w604),(1,w609),(-17,w612),(-20,w623),(23,w627),(-277,w630),(4,w636),(-20,w638),(1,w641),(-17,w642),(-4,w645)]
def D1364vu10 : LPoly := [(-2,w219),(-1,w223),(-1,w226),(3,w228),(3,w247),(-1,w255),(3,w261),(6,w265),(-1,w300),(-1,w307),(-1,w318),(-2,w322),(-1,w327),(3,w355),(-1,w362),(4,w368),(3,w386),(-1,w390),(10,w393),(-1,w399),(3,w401),(1,w575),(1,w580),(2,w587),(9,w591),(2,w596),(1,w598),(1,w600),(-3,w604),(1,w609),(-4,w612),(-6,w623),(6,w627),(-40,w630),(2,w636),(-6,w638),(1,w641),(-4,w642),(1,w644),(-3,w645)]
def D1364v : UPoly := [(3,[(-1,w630)]),(4,[(1,w393),(1,w591),(-17,w630)]),(5,[(1,w265),(-1,w322),(13,w393),(14,w591),(-114,w630)]),(6,[(-1,w255),(10,w265),(-10,w322),(1,w368),(63,w393),(72,w591),(-1,w612),(-1,w623),(1,w627),(-385,w630),(-1,w638),(-1,w642)]),(7,D1364vu7),(8,D1364vu8),(9,D1364vu9),(10,D1364vu10)]
lemma D1364Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,2,3,4,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,3,4,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.diag 2) (D [0,2,4,7,8,9,10,11,12] 4)) (addUP (mulEntry (Entry.off w366) (D [0,2,3,4,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1364 : detFuel 10 M [0,2,3,4,7,8,9,10,11,12] 3 = D1364v :=
  Eq.trans (layerStep 9 [0,2,3,4,7,8,9,10,11,12] 3)
    (Eq.trans (D1364Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1213)) (addE (mulE (Entry.diag 2) D1352) (addE (mulE (Entry.off w366) D1363) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1416vu8 : LPoly := [(-1,w344),(-1,w348),(5,w372),(-16,w381),(-1,w412),(4,w415),(4,w427),(35,w434),(-1,w481),(-25,w489),(-5,w512),(-5,w515),(-178,w521),(-5,w524),(-5,w530)]
def D1416vu9 : LPoly := [(-3,w344),(-2,w348),(7,w372),(-14,w381),(-1,w412),(3,w415),(4,w427),(15,w434),(-1,w473),(-4,w481),(-23,w489),(-1,w502),(-1,w509),(-5,w512),(-6,w515),(-77,w521),(-6,w524),(-5,w530),(-1,w534)]
def D1416vu10 : LPoly := [(-1,w344),(-1,w348),(2,w372),(-4,w381),(1,w427),(1,w434),(-1,w469),(-1,w473),(-2,w481),(-6,w489),(-1,w502),(-1,w509),(-1,w512),(-2,w515),(-9,w521),(-2,w524),(-1,w530),(-1,w534)]
def D1416v : UPoly := [(4,[(-1,w521)]),(5,[(1,w434),(-14,w521)]),(6,[(-1,w381),(9,w434),(-1,w489),(-72,w521)]),(7,[(1,w372),(-7,w381),(1,w415),(1,w427),(28,w434),(-9,w489),(-1,w512),(-1,w515),(-168,w521),(-1,w524),(-1,w530)]),(8,D1416vu8),(9,D1416vu9),(10,D1416vu10)]
lemma D1416Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,1,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w426) (D [0,1,5,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,1,5,6,8,9,10,11,12] 4)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1416 : detFuel 10 M [0,1,5,6,7,8,9,10,11,12] 3 = D1416v :=
  Eq.trans (layerStep 9 [0,1,5,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1416Expand (detFuel 9 M))
      (Eq.trans (addE (negE (mulE (Entry.off w426) D1398)) (addE (mulE (Entry.off w366) D1415) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D1435vu8 : LPoly := [(1,w293),(5,w301),(48,w309),(1,w323),(6,w332),(62,w340),(52,w354),(1463,w366),(52,w378),(62,w392),(6,w400),(1,w409),(48,w423),(5,w431),(1,w439)]
def D1435vu9 : LPoly := [(1,w288),(2,w293),(6,w301),(29,w309),(2,w323),(9,w332),(37,w340),(34,w354),(496,w366),(34,w378),(37,w392),(9,w400),(2,w409),(29,w423),(6,w431),(2,w439),(1,w444)]
def D1435vu10 : LPoly := [(1,w288),(1,w293),(2,w301),(6,w309),(1,w323),(4,w332),(6,w340),(8,w354),(58,w366),(8,w378),(6,w392),(4,w400),(1,w409),(6,w423),(2,w431),(1,w439),(1,w444)]
def D1435v : UPoly := [(2,[(1,w366)]),(3,[(20,w366)]),(4,[(161,w366)]),(5,[(1,w309),(1,w340),(1,w354),(673,w366),(1,w378),(1,w392),(1,w423)]),(6,[(10,w309),(11,w340),(10,w354),(1573,w366),(10,w378),(11,w392),(10,w423)]),(7,[(1,w301),(34,w309),(1,w332),(41,w340),(35,w354),(2067,w366),(35,w378),(41,w392),(1,w400),(34,w423),(1,w431)]),(8,D1435vu8),(9,D1435vu9),(10,D1435vu10)]
lemma D1435Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,1,3,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 2) (D [0,1,6,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.off w426) (D [0,1,3,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,1,3,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1435 : detFuel 10 M [0,1,3,6,7,8,9,10,11,12] 3 = D1435v :=
  Eq.trans (layerStep 9 [0,1,3,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1435Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.diag 2) D1420) (addE (negE (mulE (Entry.off w426) D1428)) (addE (mulE (Entry.off w366) D1434) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1443vu8 : LPoly := [(-1,w294),(-1,w296),(4,w310),(-16,w315),(4,w341),(-15,w347),(-16,w367),(-126,w379),(1,w468),(20,w472),(21,w479),(643,w487),(21,w492),(20,w500),(1,w505)]
def D1443vu9 : LPoly := [(-2,w294),(-2,w296),(4,w310),(-14,w315),(3,w341),(-10,w347),(-13,w367),(-56,w379),(4,w468),(17,w472),(20,w479),(277,w487),(20,w492),(17,w500),(4,w505)]
def D1443vu10 : LPoly := [(-1,w294),(-1,w296),(1,w310),(-4,w315),(-1,w347),(-3,w367),(-7,w379),(3,w468),(4,w472),(6,w479),(40,w487),(6,w492),(4,w500),(3,w505)]
def D1443v : UPoly := [(3,[(1,w487)]),(4,[(-1,w379),(17,w487)]),(5,[(-12,w379),(114,w487)]),(6,[(-1,w315),(-1,w347),(-1,w367),(-55,w379),(1,w472),(1,w479),(385,w487),(1,w492),(1,w500)]),(7,[(1,w310),(-7,w315),(1,w341),(-7,w347),(-7,w367),(-120,w379),(8,w472),(8,w479),(692,w487),(8,w492),(8,w500)]),(8,D1443vu8),(9,D1443vu9),(10,D1443vu10)]
lemma D1443Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,1,3,5,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 2) (D [0,1,5,7,8,9,10,11,12] 4)) (addUP (mulEntry (Entry.off w366) (D [0,1,3,5,8,9,10,11,12] 4)) ([])) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1443 : detFuel 10 M [0,1,3,5,7,8,9,10,11,12] 3 = D1443v :=
  Eq.trans (layerStep 9 [0,1,3,5,7,8,9,10,11,12] 3)
    (Eq.trans (D1443Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.diag 2) D1398) (addE (mulE (Entry.off w366) D1442) (Eq.refl ([] : UPoly)))) (by decide +kernel)))
def D1459vu7 : LPoly := [(9,w309),(9,w340),(8,w354),(833,w366),(-9,w371),(8,w378),(9,w392),(-1,w411),(-1,w418),(9,w423),(-168,w426),(-1,w433),(-1,w441)]
def D1459vu8 : LPoly := [(1,w301),(25,w309),(1,w332),(25,w340),(21,w354),(-1,w356),(789,w366),(-25,w371),(21,w378),(25,w392),(1,w400),(-5,w411),(-5,w418),(25,w423),(-178,w426),(1,w431),(-5,w433),(-5,w441)]
def D1459vu9 : LPoly := [(1,w293),(4,w301),(23,w309),(1,w323),(4,w332),(23,w340),(-1,w343),(20,w354),(-4,w356),(339,w366),(-23,w371),(20,w378),(23,w392),(-1,w395),(4,w400),(-1,w406),(1,w409),(-5,w411),(-6,w418),(23,w423),(-77,w426),(4,w431),(-6,w433),(1,w439),(-5,w441),(-1,w446)]
def D1459vu10 : LPoly := [(1,w288),(1,w293),(2,w301),(6,w309),(1,w323),(3,w332),(-1,w334),(5,w340),(-1,w343),(6,w354),(-2,w356),(48,w366),(-6,w371),(6,w378),(5,w392),(-1,w395),(3,w400),(-1,w406),(1,w409),(-1,w411),(-2,w418),(6,w423),(-9,w426),(2,w431),(-2,w433),(1,w439),(-1,w441),(1,w444),(-1,w446)]
def D1459v : UPoly := [(3,[(1,w366)]),(4,[(18,w366),(-1,w426)]),(5,[(127,w366),(-14,w426)]),(6,[(1,w309),(1,w340),(1,w354),(448,w366),(-1,w371),(1,w378),(1,w392),(1,w423),(-72,w426)]),(7,D1459vu7),(8,D1459vu8),(9,D1459vu9),(10,D1459vu10)]
lemma D1459Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,1,2,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [0,1,6,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.off w426) (D [0,1,2,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,1,2,6,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1459 : detFuel 10 M [0,1,2,6,7,8,9,10,11,12] 3 = D1459v :=
  Eq.trans (layerStep 9 [0,1,2,6,7,8,9,10,11,12] 3)
    (Eq.trans (D1459Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.off w366) D1420) (addE (negE (mulE (Entry.off w426) D1452)) (addE (mulE (Entry.off w366) D1458) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1464vu8 : LPoly := [(5,w291),(5,w299),(178,w306),(5,w314),(5,w321),(-1,w332),(-20,w340),(-21,w354),(25,w361),(-643,w366),(1,w376),(-21,w378),(-20,w392),(-1,w400)]
def D1464vu9 : LPoly := [(1,w286),(5,w291),(6,w299),(77,w306),(6,w314),(5,w321),(1,w326),(-4,w332),(1,w337),(-17,w340),(-20,w354),(23,w361),(-277,w366),(4,w376),(-20,w378),(1,w389),(-17,w392),(-4,w400)]
def D1464vu10 : LPoly := [(1,w286),(1,w291),(2,w299),(9,w306),(2,w314),(1,w321),(1,w326),(-3,w332),(1,w337),(-4,w340),(-6,w354),(6,w361),(-40,w366),(2,w376),(-6,w378),(1,w389),(-4,w392),(1,w398),(-3,w400)]
def D1464v : UPoly := [(3,[(-1,w366)]),(4,[(1,w306),(-17,w366)]),(5,[(14,w306),(-114,w366)]),(6,[(72,w306),(-1,w340),(-1,w354),(1,w361),(-385,w366),(-1,w378),(-1,w392)]),(7,[(1,w291),(1,w299),(168,w306),(1,w314),(1,w321),(-8,w340),(-8,w354),(9,w361),(-692,w366),(-8,w378),(-8,w392)]),(8,D1464vu8),(9,D1464vu9),(10,D1464vu10)]
lemma D1464Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 3 [] [0,1,2,3,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [0,1,3,7,8,9,10,11,12] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (D [0,1,2,7,8,9,10,11,12] 4))) (addUP (mulEntry (Entry.off w366) (D [0,1,2,3,8,9,10,11,12] 4)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1464 : detFuel 10 M [0,1,2,3,7,8,9,10,11,12] 3 = D1464v :=
  Eq.trans (layerStep 9 [0,1,2,3,7,8,9,10,11,12] 3)
    (Eq.trans (D1464Expand (detFuel 9 M))
      (Eq.trans (addE (mulE (Entry.off w366) D1428) (addE (negE (mulE (Entry.diag 2) D1452)) (addE (mulE (Entry.off w366) D1463) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D648vu3 : LPoly := [(1,w125),(1,w254),(1,w306),(1,w309),(1,w340),(1,w354),(2508,w366),(1,w378),(1,w392),(1,w423),(1,w426),(1,w478),(1,w611)]
def D648vu4 : LPoly := [(19,w125),(17,w254),(19,w306),(19,w309),(19,w340),(19,w354),(10801,w366),(19,w378),(19,w392),(19,w423),(19,w426),(17,w478),(19,w611)]
def D648vu5 : LPoly := [(1,w47),(1,w107),(144,w125),(1,w222),(1,w239),(1,w246),(119,w254),(1,w278),(1,w301),(144,w306),(145,w309),(1,w332),(145,w340),(145,w354),(1,w361),(29860,w366),(1,w371),(145,w378),(145,w392),(1,w400),(145,w423),(144,w426),(1,w431),(1,w454),(119,w478),(1,w486),(1,w495),(1,w514),(144,w611),(1,w629),(1,w689)]
def D648vu6s0 : LPoly := [(-1,w37),(12,w47),(1,w84),(1,w86),(14,w107),(1,w118),(559,w125),(1,w133),(1,w155),(1,w157),(-1,w218),(12,w222),(-1,w235),(12,w239),(12,w246),(442,w254),(-1,w256),(12,w278),(1,w291),(1,w293),(1,w299),(14,w301),(559,w306),(572,w309),(1,w314),(1,w321),(1,w323),(14,w332),(572,w340),(572,w354),(14,w361),(53314,w366),(14,w371),(572,w378),(572,w392),(14,w400),(1,w409),(1,w411),(1,w418),(572,w423)]
def D648vu6s1 : LPoly := [(559,w426),(14,w431),(1,w433),(1,w439),(1,w441),(12,w454),(-1,w476),(442,w478),(12,w486),(12,w495),(-1,w499),(12,w514),(-1,w518),(1,w579),(1,w581),(1,w603),(559,w611),(1,w618),(14,w629),(1,w650),(1,w652),(12,w689),(-1,w699)]
def D648vu6 : LPoly := (D648vu6s0 ++ D648vu6s1)
def D648vu7s0 : LPoly := [(1,w19),(1,w31),(-9,w37),(1,w43),(55,w47),(1,w61),(10,w84),(9,w86),(1,w99),(72,w107),(10,w118),(1188,w125),(10,w133),(9,w155),(10,w157),(1,w209),(1,w211),(-9,w218),(55,w222),(-9,w235),(55,w239),(55,w246),(1,w248),(935,w254),(-9,w256),(1,w271),(1,w274),(54,w278),(1,w288),(9,w291),(10,w293),(10,w299),(73,w301),(1188,w306),(1251,w309),(10,w314),(9,w321),(10,w323),(73,w332),(1250,w340)]
def D648vu7s1 : LPoly := [(1252,w354),(1,w356),(72,w361),(60386,w366),(72,w371),(1,w376),(1252,w378),(1250,w392),(73,w400),(10,w409),(9,w411),(10,w418),(1251,w423),(1188,w426),(73,w431),(10,w433),(10,w439),(9,w441),(1,w444),(54,w454),(1,w458),(1,w461),(-9,w476),(935,w478),(1,w484),(55,w486),(55,w495),(-9,w499),(55,w514),(-9,w518),(1,w525),(1,w527),(10,w579),(9,w581),(10,w603),(1188,w611),(10,w618),(72,w629),(1,w637),(9,w650)]
def D648vu7s2 : LPoly := [(10,w652),(1,w675),(55,w689),(1,w693),(-9,w699),(1,w705),(1,w717)]
def D648vu7 : LPoly := (D648vu7s0 ++ (D648vu7s1 ++ D648vu7s2))
def D648vu8s0 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(7,w19),(7,w31),(-28,w37),(7,w43),(120,w47),(-1,w48),(-1,w57),(7,w61),(1,w73),(1,w75),(1,w81),(33,w84),(27,w86),(9,w99),(168,w107),(34,w118),(1,w122),(1375,w125),(1,w128),(34,w133),(1,w144),(1,w146),(27,w155),(33,w157),(1,w160),(7,w209),(7,w211),(-28,w218),(120,w222),(-28,w235),(-1,w236),(119,w239),(-1,w240),(120,w246),(7,w248),(1122,w254),(-27,w256)]
def D648vu8s1 : LPoly := [(-1,w269),(7,w271),(7,w274),(112,w278),(1,w286),(9,w288),(27,w291),(35,w293),(34,w299),(176,w301),(1374,w306),(1518,w309),(34,w314),(27,w321),(35,w323),(1,w326),(176,w332),(1,w337),(1510,w340),(1,w343),(1523,w354),(9,w356),(168,w361),(41568,w366),(168,w371),(9,w376),(1523,w378),(1,w389),(1510,w392),(1,w395),(176,w400),(1,w406),(35,w409),(27,w411),(34,w418),(1518,w423),(1374,w426),(176,w431),(34,w433),(35,w439)]
def D648vu8s2 : LPoly := [(27,w441),(9,w444),(1,w446),(112,w454),(7,w458),(7,w461),(-1,w463),(-27,w476),(1122,w478),(7,w484),(120,w486),(-1,w494),(119,w495),(-1,w498),(-28,w499),(120,w514),(-28,w518),(7,w525),(7,w527),(1,w576),(33,w579),(27,w581),(1,w590),(1,w592),(34,w603),(1,w608),(1375,w611),(1,w614),(34,w618),(168,w629),(9,w637),(27,w650),(33,w652),(1,w655),(1,w661),(1,w663),(7,w675),(-1,w679),(-1,w688),(120,w689)]
def D648vu8s3 : LPoly := [(7,w693),(-28,w699),(7,w705),(7,w717),(-1,w719),(-1,w722),(-1,w725)]
def D648vu8 : LPoly := ((D648vu8s0 ++ D648vu8s1) ++ (D648vu8s2 ++ D648vu8s3))
def D648vu9s0 : LPoly := [(-5,w11),(-4,w14),(-4,w17),(16,w19),(16,w31),(1,w33),(-35,w37),(1,w39),(16,w43),(1,w44),(126,w47),(-4,w48),(1,w54),(-4,w57),(1,w59),(15,w61),(1,w70),(5,w73),(5,w75),(1,w80),(5,w81),(42,w84),(31,w86),(1,w89),(25,w99),(178,w107),(48,w118),(5,w122),(820,w125),(5,w128),(48,w133),(5,w144),(5,w146),(1,w152),(31,w155),(42,w157),(5,w160),(1,w162),(16,w209),(16,w211)]
def D648vu9s1 : LPoly := [(-35,w218),(126,w222),(-34,w235),(-5,w236),(120,w239),(-4,w240),(126,w246),(15,w248),(714,w254),(-30,w256),(-4,w269),(15,w271),(15,w274),(105,w278),(5,w286),(26,w288),(31,w291),(52,w293),(48,w299),(198,w301),(815,w306),(978,w309),(48,w314),(31,w321),(52,w323),(5,w326),(198,w332),(1,w334),(5,w337),(956,w340),(5,w343),(985,w354),(25,w356),(178,w361),(16079,w366),(178,w371),(25,w376),(985,w378),(5,w389),(956,w392)]
def D648vu9s2 : LPoly := [(5,w395),(1,w398),(198,w400),(5,w406),(52,w409),(31,w411),(48,w418),(978,w423),(815,w426),(198,w431),(48,w433),(52,w439),(31,w441),(26,w444),(5,w446),(105,w454),(15,w458),(15,w461),(-4,w463),(-30,w476),(714,w478),(15,w484),(126,w486),(-4,w494),(120,w495),(-5,w498),(-34,w499),(126,w514),(-35,w518),(16,w525),(16,w527),(1,w574),(5,w576),(42,w579),(31,w581),(1,w584),(5,w590),(5,w592),(48,w603),(5,w608)]
def D648vu9s3 : LPoly := [(820,w611),(5,w614),(48,w618),(178,w629),(25,w637),(1,w647),(31,w650),(42,w652),(5,w655),(1,w656),(5,w661),(5,w663),(1,w666),(15,w675),(1,w677),(-4,w679),(1,w682),(-4,w688),(126,w689),(1,w692),(16,w693),(1,w697),(-35,w699),(1,w703),(16,w705),(16,w717),(-4,w719),(-4,w722),(-5,w725)]
def D648vu9 : LPoly := ((D648vu9s0 ++ D648vu9s1) ++ (D648vu9s2 ++ D648vu9s3))
def D648vu10s0 : LPoly := [(-7,w11),(-4,w14),(-4,w17),(13,w19),(14,w31),(3,w33),(-15,w37),(1,w39),(14,w43),(2,w44),(56,w47),(-3,w48),(2,w54),(-3,w57),(2,w59),(10,w61),(1,w68),(4,w70),(5,w73),(6,w75),(2,w80),(6,w81),(20,w84),(14,w86),(2,w89),(23,w99),(1,w104),(77,w107),(1,w110),(29,w118),(1,w119),(5,w122),(219,w125),(5,w128),(1,w131),(29,w133),(1,w141),(6,w144),(5,w146),(2,w152)]
def D648vu10s1 : LPoly := [(14,w155),(20,w157),(6,w160),(2,w162),(13,w209),(13,w211),(-15,w218),(57,w222),(-12,w235),(-6,w236),(46,w239),(-3,w240),(56,w246),(11,w248),(204,w254),(-9,w256),(-3,w269),(9,w271),(11,w274),(36,w278),(6,w286),(26,w288),(14,w291),(33,w293),(28,w299),(94,w301),(213,w306),(302,w309),(28,w314),(14,w321),(33,w323),(6,w326),(95,w332),(4,w334),(6,w337),(276,w340),(6,w343),(306,w354),(23,w356),(77,w361)]
def D648vu10s2 : LPoly := [(3020,w366),(77,w371),(23,w376),(306,w378),(6,w389),(276,w392),(6,w395),(4,w398),(95,w400),(6,w406),(33,w409),(14,w411),(28,w418),(302,w423),(213,w426),(94,w431),(28,w433),(33,w439),(14,w441),(26,w444),(6,w446),(36,w454),(11,w458),(9,w461),(-3,w463),(-9,w476),(204,w478),(11,w484),(56,w486),(-3,w494),(46,w495),(-6,w498),(-12,w499),(57,w514),(-15,w518),(13,w525),(13,w527),(2,w574),(6,w576),(20,w579)]
def D648vu10s3 : LPoly := [(14,w581),(2,w584),(5,w590),(6,w592),(1,w595),(29,w603),(1,w605),(5,w608),(219,w611),(5,w614),(1,w617),(29,w618),(1,w626),(77,w629),(1,w632),(23,w637),(2,w647),(14,w650),(20,w652),(6,w655),(2,w656),(6,w661),(5,w663),(4,w666),(1,w668),(10,w675),(2,w677),(-3,w679),(2,w682),(-3,w688),(56,w689),(2,w692),(14,w693),(1,w697),(-15,w699),(3,w703),(14,w705),(13,w717),(-4,w719),(-4,w722)]
def D648vu10s4 : LPoly := [(-7,w725)]
def D648vu10 : LPoly := ((D648vu10s0 ++ D648vu10s1) ++ (D648vu10s2 ++ (D648vu10s3 ++ D648vu10s4)))
def D648vu11s0 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(4,w31),(1,w33),(-1,w37),(4,w43),(1,w44),(7,w47),(1,w54),(1,w59),(1,w61),(1,w68),(2,w70),(1,w73),(2,w75),(1,w80),(2,w81),(2,w84),(2,w86),(1,w89),(6,w99),(1,w101),(1,w104),(9,w107),(1,w110),(6,w118),(1,w119),(1,w122),(18,w125),(1,w128),(1,w131),(6,w133),(1,w141),(2,w144),(1,w146),(1,w152),(2,w155),(2,w157)]
def D648vu11s1 : LPoly := [(2,w160),(1,w162),(3,w209),(3,w211),(-2,w218),(9,w222),(3,w239),(8,w246),(2,w248),(17,w254),(2,w274),(2,w278),(2,w286),(7,w288),(2,w291),(7,w293),(5,w299),(15,w301),(16,w306),(34,w309),(5,w314),(2,w321),(7,w323),(2,w326),(15,w332),(2,w334),(2,w337),(24,w340),(2,w343),(35,w354),(5,w356),(10,w361),(196,w366),(10,w371),(5,w376),(35,w378),(2,w389),(24,w392),(2,w395),(2,w398)]
def D648vu11s2 : LPoly := [(15,w400),(2,w406),(7,w409),(2,w411),(5,w418),(34,w423),(16,w426),(15,w431),(5,w433),(7,w439),(2,w441),(7,w444),(2,w446),(2,w454),(2,w458),(17,w478),(2,w484),(8,w486),(3,w495),(9,w514),(-2,w518),(3,w525),(3,w527),(1,w574),(2,w576),(2,w579),(2,w581),(1,w584),(1,w590),(2,w592),(1,w595),(6,w603),(1,w605),(1,w608),(18,w611),(1,w614),(1,w617),(6,w618),(1,w626),(9,w629)]
def D648vu11s3 : LPoly := [(1,w632),(1,w635),(6,w637),(1,w647),(2,w650),(2,w652),(2,w655),(1,w656),(2,w661),(1,w663),(2,w666),(1,w668),(1,w675),(1,w677),(1,w682),(7,w689),(1,w692),(4,w693),(-1,w699),(1,w703),(4,w705),(3,w717),(-1,w719),(-1,w722),(-2,w725)]
def D648vu11 : LPoly := ((D648vu11s0 ++ D648vu11s1) ++ (D648vu11s2 ++ D648vu11s3))
def D648v : UPoly := [(0,[(1,w366)]),(1,[(29,w366)]),(2,[(360,w366)]),(3,D648vu3),(4,D648vu4),(5,D648vu5),(6,D648vu6),(7,D648vu7),(8,D648vu8),(9,D648vu9),(10,D648vu10),(11,D648vu11)]
lemma D648Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [2,3,4,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [3,4,5,6,7,8,9,10,11,12] 3)) (addUP (negUP (mulEntry (Entry.off w366) (D [2,4,5,6,7,8,9,10,11,12] 3))) (addUP (negUP (mulEntry (Entry.off w487) (D [2,3,4,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [2,3,4,5,7,8,9,10,11,12] 3)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D648 : detFuel 11 M [2,3,4,5,6,7,8,9,10,11,12] 2 = D648v :=
  Eq.trans (layerStep 10 [2,3,4,5,6,7,8,9,10,11,12] 2)
    (Eq.trans (D648Expand (detFuel 10 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D394) (addE (negE (mulE (Entry.off w366) D539)) (addE (negE (mulE (Entry.off w487) D630)) (addE (mulE (Entry.off w366) D647) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D889vu4 : LPoly := [(1,w125),(-1,w186),(1,w254),(1,w309),(1,w340),(1,w354),(1721,w366),(1,w378),(-1,w379),(1,w392),(1,w423),(1,w478),(-181,w487),(-1,w521),(1,w611)]
def D889vu5 : LPoly := [(16,w125),(1,w134),(-15,w186),(15,w254),(16,w309),(16,w340),(16,w354),(6278,w366),(16,w378),(-14,w379),(16,w392),(16,w423),(1,w434),(-1,w459),(-1,w472),(15,w478),(-1,w479),(-831,w487),(-1,w492),(-1,w500),(-1,w519),(-16,w521),(16,w611)]
def D889vu6s0 : LPoly := [(1,w47),(1,w107),(-1,w114),(98,w125),(10,w134),(-1,w163),(-1,w178),(-85,w186),(-1,w198),(1,w222),(1,w239),(1,w246),(90,w254),(1,w301),(99,w309),(-1,w315),(1,w332),(100,w340),(-1,w347),(100,w354),(14277,w366),(-1,w367),(100,w378),(-78,w379),(-1,w381),(100,w392),(1,w400),(99,w423),(1,w431),(11,w434),(-12,w459),(-12,w472),(90,w478),(-11,w479),(1,w486),(-2208,w487),(-1,w489),(-11,w492),(1,w495),(-12,w500)]
def D889vu6s1 : LPoly := [(1,w514),(-12,w519),(-99,w521),(98,w611),(1,w629),(1,w689)]
def D889vu6 : LPoly := (D889vu6s0 ++ D889vu6s1)
def D889vu7s0 : LPoly := [(-1,w37),(10,w47),(1,w86),(1,w90),(11,w107),(1,w108),(-8,w114),(1,w118),(292,w125),(1,w126),(1,w133),(36,w134),(1,w135),(1,w150),(1,w155),(-8,w163),(-1,w171),(-10,w178),(-1,w182),(-229,w186),(-1,w188),(-1,w197),(-10,w198),(-1,w218),(10,w222),(-1,w235),(10,w239),(10,w246),(275,w254),(1,w293),(11,w301),(303,w309),(1,w310),(-9,w315),(1,w323),(11,w332),(311,w340),(1,w341),(-9,w347),(311,w354)]
def D889vu7s1 : LPoly := [(20179,w366),(-9,w367),(1,w372),(311,w378),(-220,w379),(-9,w381),(311,w392),(11,w400),(1,w409),(1,w415),(303,w423),(1,w427),(11,w431),(45,w434),(1,w439),(-1,w455),(-53,w459),(-1,w468),(-53,w472),(275,w478),(-44,w479),(10,w486),(-3459,w487),(-11,w489),(-44,w492),(10,w495),(-1,w499),(-53,w500),(-1,w505),(-1,w512),(10,w514),(-1,w515),(-1,w518),(-53,w519),(-301,w521),(-1,w523),(-1,w524),(-1,w530),(1,w581),(1,w603)]
def D889vu7s2 : LPoly := [(292,w611),(1,w618),(11,w629),(1,w650),(10,w689),(-1,w699)]
def D889vu7 : LPoly := (D889vu7s0 ++ (D889vu7s1 ++ D889vu7s2))
def D889vu8s0 : LPoly := [(1,w19),(1,w31),(-7,w37),(1,w43),(36,w47),(-1,w76),(-1,w78),(6,w86),(-1,w87),(5,w90),(1,w99),(41,w107),(6,w108),(-1,w111),(-22,w114),(-1,w115),(7,w118),(447,w125),(5,w126),(-1,w129),(7,w133),(56,w134),(6,w135),(-1,w147),(6,w150),(6,w155),(-1,w158),(-22,w163),(-6,w171),(-1,w174),(-33,w178),(-6,w182),(-305,w186),(-1,w187),(-6,w188),(-1,w193),(-6,w197),(-33,w198),(1,w209),(1,w211)]
def D889vu8s1 : LPoly := [(-7,w218),(36,w222),(-7,w235),(36,w239),(36,w246),(450,w254),(1,w288),(7,w293),(-1,w294),(-1,w296),(42,w301),(489,w309),(6,w310),(-29,w315),(7,w323),(43,w332),(508,w340),(6,w341),(-1,w344),(-29,w347),(-1,w348),(510,w354),(17154,w366),(-29,w367),(7,w372),(510,w378),(-330,w379),(-29,w381),(508,w392),(43,w400),(7,w409),(-1,w412),(6,w415),(489,w423),(6,w427),(42,w431),(84,w434),(7,w439),(1,w444),(-1,w452)]
def D889vu8s2 : LPoly := [(-7,w455),(-109,w459),(-1,w464),(-7,w468),(-108,w472),(450,w478),(-79,w479),(-1,w481),(36,w486),(-3123,w487),(-42,w489),(-79,w492),(36,w495),(-7,w499),(-108,w500),(-7,w505),(-1,w511),(-7,w512),(36,w514),(-7,w515),(-7,w518),(-109,w519),(-473,w521),(-7,w523),(-7,w524),(1,w525),(1,w527),(-1,w528),(-7,w530),(6,w581),(7,w603),(447,w611),(7,w618),(41,w629),(1,w637),(6,w650),(36,w689),(1,w693),(-7,w699),(1,w705)]
def D889vu8s3 : LPoly := [(1,w717)]
def D889vu8 : LPoly := ((D889vu8s0 ++ D889vu8s1) ++ (D889vu8s2 ++ D889vu8s3))
def D889vu9s0 : LPoly := [(-1,w11),(-1,w14),(-1,w17),(5,w19),(5,w31),(-15,w37),(5,w43),(56,w47),(1,w75),(-4,w76),(-3,w78),(1,w81),(10,w86),(-2,w87),(7,w90),(6,w99),(62,w107),(11,w108),(-6,w111),(-25,w114),(-4,w115),(15,w118),(345,w125),(7,w126),(-4,w129),(15,w133),(35,w134),(11,w135),(1,w144),(-4,w147),(11,w150),(10,w155),(-3,w158),(1,w160),(-25,w163),(-1,w167),(-1,w169),(-10,w171),(-5,w174),(-42,w178)]
def D889vu9s1 : LPoly := [(-10,w182),(-193,w186),(-5,w187),(-10,w188),(-1,w192),(-5,w193),(-1,w195),(-10,w197),(-42,w198),(-1,w199),(-1,w200),(5,w209),(5,w211),(-15,w218),(57,w222),(-15,w235),(55,w239),(56,w246),(378,w254),(6,w288),(16,w293),(-4,w294),(-4,w296),(68,w301),(413,w309),(11,w310),(-41,w315),(16,w323),(72,w332),(424,w340),(11,w341),(-5,w344),(-40,w347),(-4,w348),(434,w354),(8163,w366),(-40,w367),(16,w372),(434,w378),(-252,w379)]
def D889vu9s2 : LPoly := [(-41,w381),(424,w392),(72,w400),(16,w409),(-3,w412),(11,w415),(413,w423),(11,w427),(68,w431),(70,w434),(16,w439),(6,w444),(-1,w450),(-4,w452),(-15,w455),(-110,w459),(-4,w464),(-15,w468),(-104,w472),(-1,w473),(378,w478),(-66,w479),(-6,w481),(56,w486),(-1514,w487),(-67,w489),(-66,w492),(55,w495),(-15,w499),(-104,w500),(-1,w502),(-15,w505),(-1,w509),(-4,w511),(-15,w512),(57,w514),(-15,w515),(-15,w518),(-110,w519),(-371,w521)]
def D889vu9s3 : LPoly := [(-15,w523),(-15,w524),(5,w525),(5,w527),(-4,w528),(-15,w530),(-1,w532),(-1,w534),(1,w576),(10,w581),(1,w592),(15,w603),(345,w611),(15,w618),(62,w629),(6,w637),(10,w650),(1,w655),(1,w661),(56,w689),(5,w693),(-15,w699),(5,w705),(5,w717),(-1,w719),(-1,w722),(-1,w725)]
def D889vu9 : LPoly := ((D889vu9s0 ++ D889vu9s1) ++ (D889vu9s2 ++ D889vu9s3))
def D889vu10s0 : LPoly := [(-3,w11),(-2,w14),(-2,w17),(7,w19),(7,w31),(-10,w37),(7,w43),(35,w47),(1,w70),(2,w75),(-4,w76),(-3,w78),(2,w81),(6,w86),(-1,w87),(3,w90),(9,w99),(37,w107),(6,w108),(-9,w111),(-11,w114),(-4,w115),(13,w118),(120,w125),(3,w126),(-4,w129),(13,w133),(6,w134),(6,w135),(2,w144),(-4,w147),(6,w150),(6,w155),(-3,w158),(2,w160),(-11,w163),(-1,w165),(-2,w167),(-2,w169),(-6,w171)]
def D889vu10s1 : LPoly := [(-5,w174),(-20,w178),(-1,w179),(-6,w182),(-1,w183),(-49,w186),(-5,w187),(-6,w188),(-1,w190),(-2,w192),(-5,w193),(-2,w195),(-6,w197),(-20,w198),(-2,w199),(-2,w200),(7,w209),(7,w211),(-11,w218),(39,w222),(-9,w235),(31,w239),(35,w246),(140,w254),(10,w288),(15,w293),(-5,w294),(-5,w296),(46,w301),(167,w309),(7,w310),(-25,w315),(15,w323),(50,w332),(160,w340),(6,w341),(-7,w344),(-21,w347),(-5,w348),(175,w354)]
def D889vu10s2 : LPoly := [(1880,w366),(-22,w367),(13,w372),(175,w378),(-84,w379),(-25,w381),(160,w392),(50,w400),(15,w409),(-2,w412),(6,w415),(167,w423),(7,w427),(46,w431),(21,w434),(15,w439),(10,w444),(-3,w450),(-5,w452),(-12,w455),(-51,w459),(-5,w464),(-11,w468),(-1,w469),(-42,w472),(-3,w473),(140,w478),(-24,w479),(-9,w481),(35,w486),(-336,w487),(-43,w489),(-24,w492),(31,w495),(-9,w499),(-42,w500),(-3,w502),(-11,w505),(-3,w509),(-5,w511)]
def D889vu10s3 : LPoly := [(-11,w512),(39,w514),(-12,w515),(-11,w518),(-51,w519),(-126,w521),(-12,w523),(-12,w524),(7,w525),(7,w527),(-5,w528),(-11,w530),(-3,w532),(-3,w534),(2,w576),(6,w581),(2,w592),(13,w603),(120,w611),(13,w618),(37,w629),(9,w637),(6,w650),(2,w655),(2,w661),(1,w666),(35,w689),(7,w693),(-10,w699),(7,w705),(7,w717),(-2,w719),(-2,w722),(-3,w725)]
def D889vu10 : LPoly := ((D889vu10s0 ++ D889vu10s1) ++ (D889vu10s2 ++ D889vu10s3))
def D889vu11s0 : LPoly := [(-2,w11),(-1,w14),(-1,w17),(3,w19),(3,w31),(-1,w37),(-1,w40),(3,w43),(6,w47),(1,w70),(1,w75),(-1,w76),(-1,w78),(1,w81),(1,w86),(4,w99),(6,w107),(-2,w111),(-1,w114),(-1,w115),(4,w118),(13,w125),(-1,w129),(4,w133),(1,w144),(-1,w147),(1,w155),(-1,w158),(1,w160),(-1,w163),(-1,w165),(-1,w167),(-1,w169),(-1,w171),(-1,w174),(-1,w175),(-2,w178),(-1,w179),(-1,w182),(-1,w183)]
def D889vu11s1 : LPoly := [(-3,w186),(-1,w187),(-1,w188),(-1,w190),(-1,w192),(-1,w193),(-1,w195),(-1,w197),(-2,w198),(-1,w199),(-1,w200),(3,w209),(3,w211),(-2,w218),(9,w222),(3,w239),(6,w246),(15,w254),(5,w288),(5,w293),(-2,w294),(-2,w296),(10,w301),(24,w309),(1,w310),(-5,w315),(5,w323),(11,w332),(18,w340),(-2,w344),(-2,w347),(-2,w348),(25,w354),(148,w366),(-3,w367),(2,w372),(25,w378),(-8,w379),(-5,w381),(18,w392)]
def D889vu11s2 : LPoly := [(11,w400),(5,w409),(24,w423),(1,w427),(10,w431),(1,w434),(5,w439),(5,w444),(-2,w450),(-2,w452),(-3,w455),(-8,w459),(-2,w464),(-2,w468),(-2,w469),(-4,w472),(-2,w473),(15,w478),(-3,w479),(-3,w481),(6,w486),(-23,w487),(-8,w489),(-3,w492),(3,w495),(-4,w500),(-2,w502),(-2,w505),(-2,w509),(-2,w511),(-2,w512),(9,w514),(-3,w515),(-2,w518),(-8,w519),(-12,w521),(-3,w523),(-3,w524),(3,w525),(3,w527)]
def D889vu11s3 : LPoly := [(-2,w528),(-2,w530),(-2,w532),(-2,w534),(1,w576),(1,w581),(1,w592),(4,w603),(13,w611),(4,w618),(6,w629),(4,w637),(1,w650),(1,w655),(1,w661),(1,w666),(6,w689),(3,w693),(-1,w699),(3,w705),(3,w717),(-1,w719),(-1,w722),(-2,w725)]
def D889vu11 : LPoly := ((D889vu11s0 ++ D889vu11s1) ++ (D889vu11s2 ++ D889vu11s3))
def D889v : UPoly := [(1,[(1,w366)]),(2,[(26,w366),(-1,w487)]),(3,[(285,w366),(-21,w487)]),(4,D889vu4),(5,D889vu5),(6,D889vu6),(7,D889vu7),(8,D889vu8),(9,D889vu9),(10,D889vu10),(11,D889vu11)]
lemma D889Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [1,3,4,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [3,4,5,6,7,8,9,10,11,12] 3)) (addUP (negUP (mulEntry (Entry.off w366) (D [1,4,5,6,7,8,9,10,11,12] 3))) (addUP (negUP (mulEntry (Entry.off w487) (D [1,3,4,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [1,3,4,5,7,8,9,10,11,12] 3)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D889 : detFuel 11 M [1,3,4,5,6,7,8,9,10,11,12] 2 = D889v :=
  Eq.trans (layerStep 10 [1,3,4,5,6,7,8,9,10,11,12] 2)
    (Eq.trans (D889Expand (detFuel 10 M))
      (Eq.trans (addE (mulE (Entry.off w366) D394) (addE (negE (mulE (Entry.off w366) D799)) (addE (negE (mulE (Entry.off w487) D868)) (addE (mulE (Entry.off w366) D888) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1001vu4 : LPoly := [(19,w29),(1,w36),(1,w72),(1,w74),(1,w94),(1,w98),(1483,w106),(1,w113),(1,w124),(1,w143),(1,w145),(1,w173),(-1,w233),(19,w339)]
def D1001vu5 : LPoly := [(1,w8),(144,w29),(14,w36),(15,w72),(15,w74),(15,w94),(1,w97),(15,w98),(5011,w106),(15,w113),(15,w124),(15,w143),(15,w145),(14,w173),(-15,w233),(1,w330),(144,w339),(1,w364),(1,w467)]
def D1001vu6s0 : LPoly := [(14,w8),(1,w9),(1,w13),(1,w22),(1,w25),(1,w27),(559,w29),(1,w30),(1,w35),(78,w36),(1,w42),(1,w52),(1,w56),(-1,w66),(1,w69),(84,w72),(86,w74),(1,w91),(84,w94),(12,w97),(86,w98),(1,w103),(10341,w106),(1,w109),(86,w113),(84,w124),(1,w132),(86,w143),(84,w145),(1,w148),(1,w164),(78,w173),(1,w177),(1,w181),(1,w189),(-1,w205),(-85,w233),(-1,w244),(-1,w284),(1,w290)]
def D1001vu6s1 : LPoly := [(1,w292),(11,w330),(1,w331),(559,w339),(1,w346),(-1,w352),(14,w364),(1,w408),(1,w410),(12,w467),(-1,w477)]
def D1001vu6 : LPoly := (D1001vu6s0 ++ D1001vu6s1)
def D1001vu7s0 : LPoly := [(72,w8),(10,w9),(-1,w10),(9,w13),(10,w22),(-1,w23),(9,w25),(9,w27),(1,w28),(1188,w29),(9,w30),(9,w35),(220,w36),(-1,w38),(10,w42),(10,w52),(9,w56),(1,w64),(1,w65),(-9,w66),(1,w67),(10,w69),(220,w72),(238,w74),(1,w77),(1,w83),(1,w85),(10,w91),(220,w94),(1,w96),(55,w97),(238,w98),(10,w103),(1,w105),(12915,w106),(10,w109),(238,w113),(1,w117),(220,w124),(10,w132)]
def D1001vu7s1 : LPoly := [(1,w137),(1,w138),(1,w139),(1,w140),(238,w143),(220,w145),(10,w148),(1,w149),(1,w154),(1,w156),(9,w164),(-1,w172),(220,w173),(9,w177),(9,w181),(-1,w185),(9,w189),(-1,w191),(-10,w205),(-1,w207),(-1,w229),(-229,w233),(-1,w238),(-10,w244),(-1,w267),(-9,w284),(10,w290),(9,w292),(1,w297),(1,w329),(46,w330),(10,w331),(1,w338),(1188,w339),(10,w346),(-9,w352),(1,w363),(72,w364),(1,w377),(1,w404)]
def D1001vu7s2 : LPoly := [(9,w408),(10,w410),(1,w449),(55,w467),(1,w471),(-9,w477),(1,w485),(1,w508)]
def D1001vu7 : LPoly := (D1001vu7s0 ++ (D1001vu7s1 ++ D1001vu7s2))
def D1001vu8s0 : LPoly := [(1,w2),(1,w4),(1,w5),(1,w6),(1,w7),(168,w8),(34,w9),(-6,w10),(1,w12),(29,w13),(1,w15),(1,w20),(33,w22),(-6,w23),(28,w25),(27,w27),(9,w28),(1375,w29),(29,w30),(1,w32),(27,w35),(330,w36),(-6,w38),(33,w42),(1,w46),(1,w51),(34,w52),(1,w53),(1,w55),(28,w56),(1,w63),(5,w64),(6,w65),(-28,w66),(6,w67),(34,w69),(-1,w71),(278,w72),(333,w74),(6,w77)]
def D1001vu8s1 : LPoly := [(-1,w79),(5,w83),(6,w85),(32,w91),(278,w94),(7,w96),(120,w97),(333,w98),(1,w100),(-1,w102),(32,w103),(7,w105),(9383,w106),(32,w109),(1,w112),(333,w113),(7,w117),(-1,w123),(278,w124),(32,w132),(6,w137),(5,w138),(7,w139),(6,w140),(-1,w142),(333,w143),(278,w145),(34,w148),(6,w149),(6,w154),(5,w156),(1,w159),(28,w164),(1,w166),(1,w168),(-6,w172),(330,w173),(1,w176),(29,w177),(28,w181)]
def D1001vu8s2 : LPoly := [(-6,w185),(29,w189),(-6,w191),(1,w194),(1,w196),(-33,w205),(-6,w207),(-1,w214),(-6,w229),(-1,w231),(-305,w233),(-6,w238),(-33,w244),(-1,w252),(-6,w267),(-29,w284),(1,w287),(-1,w289),(33,w290),(27,w292),(7,w297),(-1,w303),(1,w304),(1,w308),(7,w329),(92,w330),(34,w331),(-1,w335),(1,w336),(6,w338),(1375,w339),(1,w342),(34,w346),(-1,w350),(-29,w352),(-1,w358),(7,w363),(168,w364),(9,w377),(6,w404)]
def D1001vu8s3 : LPoly := [(-1,w407),(27,w408),(33,w410),(1,w413),(-1,w416),(-1,w420),(1,w421),(1,w425),(7,w449),(-1,w453),(-1,w466),(120,w467),(7,w471),(-28,w477),(7,w485),(7,w508),(-1,w510),(-1,w513),(-1,w517)]
def D1001vu8 : LPoly := ((D1001vu8s0 ++ D1001vu8s1) ++ (D1001vu8s2 ++ D1001vu8s3))
def D1001vu9s0 : LPoly := [(5,w2),(1,w3),(4,w4),(4,w5),(5,w6),(5,w7),(178,w8),(48,w9),(-11,w10),(5,w12),(40,w13),(5,w15),(1,w16),(5,w20),(42,w22),(-10,w23),(-1,w24),(35,w25),(-1,w26),(31,w27),(25,w28),(820,w29),(40,w30),(4,w32),(1,w34),(31,w35),(252,w36),(-10,w38),(42,w42),(5,w46),(1,w49),(-1,w50),(4,w51),(48,w52),(4,w53),(5,w55),(35,w56),(1,w58),(1,w62),(5,w63)]
def D1001vu9s1 : LPoly := [(5,w64),(10,w65),(-35,w66),(10,w67),(46,w69),(-4,w71),(162,w72),(231,w74),(10,w77),(-4,w79),(1,w82),(5,w83),(10,w85),(1,w88),(37,w91),(1,w93),(162,w94),(1,w95),(16,w96),(126,w97),(231,w98),(5,w100),(-5,w102),(37,w103),(16,w105),(3662,w106),(37,w109),(5,w112),(231,w113),(1,w116),(15,w117),(1,w120),(1,w121),(-4,w123),(162,w124),(1,w127),(37,w132),(1,w136),(10,w137),(5,w138)]
def D1001vu9s2 : LPoly := [(16,w139),(10,w140),(-4,w142),(231,w143),(162,w145),(46,w148),(10,w149),(1,w151),(1,w153),(10,w154),(5,w156),(5,w159),(1,w161),(35,w164),(4,w166),(4,w168),(-1,w170),(-10,w172),(252,w173),(4,w176),(40,w177),(-1,w180),(35,w181),(-1,w184),(-10,w185),(40,w189),(-11,w191),(4,w194),(4,w196),(-1,w201),(-1,w203),(-42,w205),(-10,w207),(-1,w210),(-5,w214),(-1,w216),(-10,w229),(-5,w231),(-193,w233),(-10,w238)]
def D1001vu9s3 : LPoly := [(-42,w244),(-5,w252),(-10,w267),(-1,w270),(-1,w272),(-40,w284),(1,w285),(5,w287),(-4,w289),(42,w290),(31,w292),(1,w295),(15,w297),(-5,w303),(5,w304),(5,w308),(16,w329),(91,w330),(48,w331),(-5,w335),(5,w336),(12,w338),(820,w339),(5,w342),(48,w346),(-5,w350),(-40,w352),(-7,w358),(16,w363),(178,w364),(25,w377),(12,w404),(1,w405),(-3,w407),(31,w408),(42,w410),(5,w413),(1,w414),(-4,w416),(-5,w420)]
def D1001vu9s4 : LPoly := [(5,w421),(5,w425),(1,w430),(15,w449),(1,w451),(-4,w453),(1,w457),(-4,w466),(126,w467),(1,w470),(16,w471),(1,w475),(-35,w477),(1,w483),(16,w485),(16,w508),(-4,w510),(-4,w513),(-5,w517)]
def D1001vu9 : LPoly := ((D1001vu9s0 ++ D1001vu9s1) ++ (D1001vu9s2 ++ (D1001vu9s3 ++ D1001vu9s4)))
def D1001vu10s0 : LPoly := [(1,w0),(1,w1),(5,w2),(2,w3),(4,w4),(4,w5),(6,w6),(6,w7),(77,w8),(29,w9),(-6,w10),(6,w12),(22,w13),(5,w15),(2,w16),(1,w18),(5,w20),(1,w21),(20,w22),(-4,w23),(-2,w24),(15,w25),(-1,w26),(14,w27),(23,w28),(219,w29),(22,w30),(4,w32),(4,w34),(14,w35),(84,w36),(-4,w38),(1,w41),(20,w42),(5,w46),(2,w49),(-1,w50),(3,w51),(29,w52),(4,w53)]
def D1001vu10s1 : LPoly := [(6,w55),(15,w56),(2,w58),(1,w60),(1,w62),(5,w63),(1,w64),(6,w65),(-15,w66),(6,w67),(24,w69),(-4,w71),(37,w72),(73,w74),(6,w77),(-3,w79),(1,w82),(1,w83),(6,w85),(1,w88),(14,w91),(1,w92),(1,w93),(37,w94),(1,w95),(14,w96),(56,w97),(73,w98),(5,w100),(-7,w102),(14,w103),(13,w105),(658,w106),(14,w109),(5,w112),(73,w113),(2,w116),(10,w117),(3,w120),(1,w121)]
def D1001vu10s2 : LPoly := [(-3,w123),(37,w124),(1,w127),(1,w130),(14,w132),(1,w136),(6,w137),(1,w138),(14,w139),(6,w140),(-4,w142),(73,w143),(37,w145),(24,w148),(6,w149),(2,w151),(2,w153),(6,w154),(1,w156),(5,w159),(1,w161),(15,w164),(4,w166),(3,w168),(-1,w170),(-4,w172),(84,w173),(4,w176),(22,w177),(-1,w180),(15,w181),(-2,w184),(-4,w185),(22,w189),(-6,w191),(4,w194),(4,w196),(-2,w201),(-2,w203),(-20,w205)]
def D1001vu10s3 : LPoly := [(-6,w207),(-2,w210),(-5,w214),(-2,w216),(-1,w220),(-6,w229),(-5,w231),(-49,w233),(-1,w237),(-6,w238),(-1,w242),(-20,w244),(-5,w252),(-6,w267),(-2,w270),(-2,w272),(-1,w276),(-21,w284),(2,w285),(6,w287),(-5,w289),(20,w290),(14,w292),(2,w295),(9,w297),(-6,w303),(5,w304),(6,w308),(1,w313),(13,w329),(41,w330),(29,w331),(1,w333),(-7,w335),(5,w336),(10,w338),(219,w339),(5,w342),(1,w345),(29,w346)]
def D1001vu10s4 : LPoly := [(-6,w350),(-21,w352),(-13,w358),(1,w359),(13,w363),(77,w364),(1,w370),(23,w377),(10,w404),(2,w405),(-3,w407),(14,w408),(20,w410),(6,w413),(2,w414),(-5,w416),(-7,w420),(6,w421),(5,w425),(4,w430),(1,w432),(10,w449),(2,w451),(-3,w453),(2,w457),(-3,w466),(56,w467),(2,w470),(14,w471),(1,w475),(-15,w477),(3,w483),(14,w485),(13,w508),(-4,w510),(-4,w513),(-7,w517)]
def D1001vu10 : LPoly := ((D1001vu10s0 ++ D1001vu10s1) ++ (D1001vu10s2 ++ (D1001vu10s3 ++ D1001vu10s4)))
def D1001vu11s0 : LPoly := [(1,w0),(1,w1),(1,w2),(1,w3),(1,w4),(1,w5),(2,w6),(2,w7),(9,w8),(6,w9),(-1,w10),(2,w12),(4,w13),(1,w15),(1,w16),(1,w18),(1,w20),(1,w21),(2,w22),(1,w25),(2,w27),(6,w28),(18,w29),(4,w30),(1,w32),(2,w34),(2,w35),(8,w36),(1,w41),(2,w42),(1,w45),(1,w46),(1,w49),(6,w52),(1,w53),(2,w55),(1,w56),(1,w58),(1,w60),(1,w63)]
def D1001vu11s1 : LPoly := [(1,w65),(-1,w66),(1,w67),(4,w69),(-1,w71),(2,w72),(8,w74),(1,w77),(1,w85),(1,w91),(2,w94),(4,w96),(7,w97),(8,w98),(1,w100),(-2,w102),(1,w103),(3,w105),(38,w106),(1,w109),(1,w112),(8,w113),(1,w116),(1,w117),(1,w120),(2,w124),(1,w132),(1,w137),(4,w139),(1,w140),(-1,w142),(8,w143),(2,w145),(4,w148),(1,w149),(1,w151),(1,w153),(1,w154),(1,w159),(1,w164)]
def D1001vu11s2 : LPoly := [(1,w166),(8,w173),(1,w176),(4,w177),(1,w181),(4,w189),(-1,w191),(1,w194),(1,w196),(-1,w201),(-1,w203),(-2,w205),(-1,w207),(-1,w210),(-1,w214),(-1,w216),(-1,w220),(-1,w229),(-1,w231),(-3,w233),(-1,w237),(-1,w238),(-1,w242),(-2,w244),(-1,w250),(-1,w252),(-1,w267),(-1,w270),(-1,w272),(-1,w276),(-2,w284),(1,w285),(2,w287),(-2,w289),(2,w290),(2,w292),(1,w295),(-2,w303),(1,w304),(2,w308)]
def D1001vu11s3 : LPoly := [(1,w313),(3,w329),(6,w330),(6,w331),(1,w333),(-3,w335),(1,w336),(3,w338),(18,w339),(1,w342),(1,w345),(6,w346),(-2,w350),(-2,w352),(-5,w358),(1,w359),(3,w363),(9,w364),(1,w370),(1,w375),(6,w377),(3,w404),(1,w405),(-1,w407),(2,w408),(2,w410),(2,w413),(1,w414),(-2,w416),(-3,w420),(2,w421),(1,w425),(2,w430),(1,w432),(1,w449),(1,w451),(1,w457),(7,w467),(1,w470),(4,w471)]
def D1001vu11s4 : LPoly := [(-1,w474),(-1,w477),(1,w483),(4,w485),(3,w508),(-1,w510),(-1,w513),(-2,w517)]
def D1001vu11 : LPoly := ((D1001vu11s0 ++ D1001vu11s1) ++ (D1001vu11s2 ++ (D1001vu11s3 ++ D1001vu11s4)))
def D1001v : UPoly := [(1,[(1,w106)]),(2,[(25,w106)]),(3,[(1,w29),(261,w106),(1,w339)]),(4,D1001vu4),(5,D1001vu5),(6,D1001vu6),(7,D1001vu7),(8,D1001vu8),(9,D1001vu9),(10,D1001vu10),(11,D1001vu11)]
lemma D1001Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [1,2,3,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,5,6,7,8,9,10,11,12] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,3,5,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [1,2,5,6,7,8,9,10,11,12] 3)) (addUP (negUP (mulEntry (Entry.off w487) (D [1,2,3,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,5,7,8,9,10,11,12] 3)) ([]))))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1001 : detFuel 11 M [1,2,3,5,6,7,8,9,10,11,12] 2 = D1001v :=
  Eq.trans (layerStep 10 [1,2,3,5,6,7,8,9,10,11,12] 2)
    (Eq.trans (D1001Expand (detFuel 10 M))
      (Eq.trans (addE (mulE (Entry.off w366) D906) (addE (negE (mulE (Entry.diag 3) D919)) (addE (mulE (Entry.off w366) D969) (addE (negE (mulE (Entry.off w487) D992)) (addE (mulE (Entry.off w366) D1000) (Eq.refl ([] : UPoly))))))) (by decide +kernel)))
def D1022vu4 : LPoly := [(-19,w125),(1,w215),(200,w245),(-1,w306),(-1,w309),(-1,w340),(1,w353),(-1,w354),(-1539,w366),(-1,w378),(-1,w392),(-1,w423),(-1,w426)]
def D1022vu5 : LPoly := [(-1,w47),(-1,w107),(-144,w125),(17,w215),(1,w217),(1,w234),(1,w241),(975,w245),(1,w253),(1,w260),(1,w273),(-1,w298),(-16,w306),(-15,w309),(-16,w340),(15,w353),(-15,w354),(-5432,w366),(-15,w378),(-16,w392),(-15,w423),(-16,w426)]
def D1022vu6s0 : LPoly := [(1,w37),(-12,w47),(-1,w84),(-1,w86),(-14,w107),(-1,w118),(-559,w125),(-1,w133),(-1,w155),(-1,w157),(113,w215),(13,w217),(13,w234),(12,w241),(1,w243),(2767,w245),(12,w253),(13,w260),(13,w273),(-12,w298),(-1,w301),(-99,w306),(-88,w309),(-1,w332),(-100,w340),(1,w351),(90,w353),(-88,w354),(-1,w361),(1,w365),(-11982,w366),(-1,w371),(-88,w378),(1,w385),(-100,w392),(-1,w400),(1,w417),(-88,w423),(-99,w426),(-1,w431)]
def D1022vu6s1 : LPoly := [(1,w602)]
def D1022vu6 : LPoly := (D1022vu6s0 ++ D1022vu6s1)
def D1022vu7s0 : LPoly := [(-1,w19),(-1,w31),(9,w37),(-1,w43),(-55,w47),(-1,w61),(-10,w84),(-9,w86),(-1,w99),(-72,w107),(-10,w118),(-1188,w125),(-10,w133),(-9,w155),(-10,w157),(1,w206),(1,w212),(1,w213),(373,w215),(63,w217),(1,w221),(1,w224),(1,w230),(63,w234),(53,w241),(12,w243),(4647,w245),(53,w253),(63,w260),(1,w264),(63,w273),(1,w277),(-1,w291),(-1,w293),(-54,w298),(-1,w299),(-10,w301),(-1,w305),(-301,w306),(-257,w309)]
def D1022vu7s1 : LPoly := [(-1,w314),(-1,w317),(-1,w321),(-1,w323),(-11,w332),(-312,w340),(10,w351),(275,w353),(-257,w354),(-1,w360),(-11,w361),(10,w365),(-16472,w366),(-11,w371),(-257,w378),(10,w385),(-1,w391),(-312,w392),(-11,w400),(-1,w409),(-1,w411),(10,w417),(-1,w418),(-1,w422),(-257,w423),(-301,w426),(-10,w431),(-1,w433),(-1,w439),(-1,w441),(-1,w573),(10,w602),(-1,w622)]
def D1022vu7 : LPoly := (D1022vu7s0 ++ D1022vu7s1)
def D1022vu8s0 : LPoly := [(1,w11),(1,w14),(1,w17),(-7,w19),(-7,w31),(28,w37),(-7,w43),(-120,w47),(1,w48),(1,w57),(-7,w61),(-1,w73),(-1,w75),(-1,w81),(-33,w84),(-27,w86),(-9,w99),(-168,w107),(-34,w118),(-1,w122),(-1375,w125),(-1,w128),(-34,w133),(-1,w144),(-1,w146),(-27,w155),(-33,w157),(-1,w160),(8,w206),(1,w208),(8,w212),(8,w213),(641,w215),(143,w217),(8,w221),(8,w224),(1,w225),(8,w230),(141,w234),(106,w241)]
def D1022vu8s1 : LPoly := [(51,w243),(4498,w245),(1,w251),(106,w253),(141,w260),(8,w264),(1,w268),(143,w273),(8,w277),(1,w280),(-1,w288),(-7,w291),(-7,w293),(-112,w298),(-7,w299),(-35,w301),(-7,w305),(-473,w306),(-395,w309),(-7,w314),(-7,w317),(1,w320),(-7,w321),(-7,w323),(-43,w332),(-514,w340),(36,w351),(450,w353),(-396,w354),(-1,w356),(-8,w360),(-42,w361),(36,w365),(-13664,w366),(-42,w371),(-1,w376),(-396,w378),(1,w384),(36,w385),(1,w388)]
def D1022vu8s2 : LPoly := [(-7,w391),(-514,w392),(-43,w400),(-7,w409),(-7,w411),(36,w417),(-7,w418),(-7,w422),(-395,w423),(-473,w426),(-35,w431),(-7,w433),(1,w436),(1,w438),(-7,w439),(-7,w441),(-1,w444),(-7,w573),(1,w586),(1,w601),(36,w602),(1,w610),(-7,w622),(1,w628),(1,w646)]
def D1022vu8 : LPoly := (D1022vu8s0 ++ (D1022vu8s1 ++ D1022vu8s2))
def D1022vu9s0 : LPoly := [(5,w11),(4,w14),(4,w17),(-16,w19),(-16,w31),(-1,w33),(35,w37),(-1,w39),(-16,w43),(-1,w44),(-126,w47),(4,w48),(-1,w54),(4,w57),(-1,w59),(-15,w61),(-1,w70),(-5,w73),(-5,w75),(-1,w80),(-5,w81),(-42,w84),(-31,w86),(-1,w89),(-25,w99),(-178,w107),(-48,w118),(-5,w122),(-820,w125),(-5,w128),(-48,w133),(-5,w144),(-5,w146),(-1,w152),(-31,w155),(-42,w157),(-5,w160),(-1,w162),(1,w202),(1,w204)]
def D1022vu9s1 : LPoly := [(20,w206),(5,w208),(20,w212),(20,w213),(549,w215),(158,w217),(20,w221),(20,w224),(5,w225),(1,w227),(20,w230),(1,w232),(146,w234),(97,w241),(92,w243),(2334,w245),(7,w251),(97,w253),(1,w259),(146,w260),(20,w264),(5,w268),(158,w273),(20,w277),(5,w280),(1,w282),(-1,w286),(-6,w288),(-15,w291),(-16,w293),(-105,w298),(-15,w299),(-51,w301),(-15,w305),(-371,w306),(-314,w309),(-15,w314),(-15,w317),(4,w320),(-15,w321)]
def D1022vu9s2 : LPoly := [(-16,w323),(-1,w326),(-73,w332),(-1,w337),(-433,w340),(-1,w343),(57,w351),(378,w353),(-318,w354),(-6,w356),(-21,w360),(-67,w361),(56,w365),(-6373,w366),(-67,w371),(-6,w376),(-318,w378),(5,w384),(55,w385),(6,w388),(-1,w389),(-15,w391),(-433,w392),(-1,w395),(-73,w400),(-1,w406),(-16,w409),(-15,w411),(57,w417),(-15,w418),(-15,w422),(-314,w423),(-371,w426),(-51,w431),(-15,w433),(5,w436),(5,w438),(-16,w439),(-15,w441),(-6,w444)]
def D1022vu9s3 : LPoly := [(-1,w446),(-15,w573),(-1,w578),(4,w586),(-1,w589),(5,w601),(56,w602),(-1,w607),(5,w610),(-1,w621),(-15,w622),(-1,w625),(5,w628),(5,w646),(-1,w649),(-1,w658),(-1,w660)]
def D1022vu9 : LPoly := ((D1022vu9s0 ++ D1022vu9s1) ++ (D1022vu9s2 ++ D1022vu9s3))
def D1022vu10s0 : LPoly := [(7,w11),(4,w14),(4,w17),(-13,w19),(-14,w31),(-3,w33),(15,w37),(-1,w39),(-14,w43),(-2,w44),(-56,w47),(3,w48),(-2,w54),(3,w57),(-2,w59),(-10,w61),(-1,w68),(-4,w70),(-5,w73),(-6,w75),(-2,w80),(-6,w81),(-20,w84),(-14,w86),(-2,w89),(-23,w99),(-1,w104),(-77,w107),(-1,w110),(-29,w118),(-1,w119),(-5,w122),(-219,w125),(-5,w128),(-1,w131),(-29,w133),(-1,w141),(-6,w144),(-5,w146),(-2,w152)]
def D1022vu10s1 : LPoly := [(-14,w155),(-20,w157),(-6,w160),(-2,w162),(4,w202),(4,w204),(16,w206),(7,w208),(18,w212),(18,w213),(203,w215),(80,w217),(18,w221),(16,w224),(7,w225),(4,w227),(16,w230),(4,w232),(62,w234),(38,w241),(66,w243),(555,w245),(13,w251),(38,w253),(4,w259),(62,w260),(1,w263),(16,w264),(7,w268),(80,w273),(18,w277),(7,w280),(4,w282),(-3,w286),(-10,w288),(-11,w291),(-14,w293),(-36,w298),(-12,w299),(-30,w301)]
def D1022vu10s2 : LPoly := [(-11,w305),(-126,w306),(-118,w309),(-12,w314),(-9,w317),(3,w320),(-11,w321),(-14,w323),(-3,w326),(-52,w332),(-1,w334),(-3,w337),(-163,w340),(-3,w343),(39,w351),(140,w353),(-123,w354),(-9,w356),(-20,w360),(-43,w361),(35,w365),(-1450,w366),(-43,w371),(-9,w376),(-123,w378),(7,w384),(31,w385),(10,w388),(-3,w389),(-9,w391),(-163,w392),(-3,w395),(-1,w398),(-52,w400),(-3,w406),(-14,w409),(-11,w411),(39,w417),(-12,w418),(-11,w422)]
def D1022vu10s3 : LPoly := [(-118,w423),(-126,w426),(-30,w431),(-12,w433),(7,w436),(7,w438),(-14,w439),(-11,w441),(-10,w444),(-3,w446),(-10,w573),(-2,w578),(3,w586),(-2,w589),(7,w601),(35,w602),(-3,w607),(7,w610),(-2,w621),(-10,w622),(-4,w625),(7,w628),(7,w646),(-2,w649),(-2,w658),(-3,w660)]
def D1022vu10 : LPoly := ((D1022vu10s0 ++ D1022vu10s1) ++ (D1022vu10s2 ++ D1022vu10s3))
def D1022vu11s0 : LPoly := [(2,w11),(1,w14),(1,w17),(-3,w19),(-4,w31),(-1,w33),(1,w37),(-4,w43),(-1,w44),(-7,w47),(-1,w54),(-1,w59),(-1,w61),(-1,w68),(-2,w70),(-1,w73),(-2,w75),(-1,w80),(-2,w81),(-2,w84),(-2,w86),(-1,w89),(-6,w99),(-1,w101),(-1,w104),(-9,w107),(-1,w110),(-6,w118),(-1,w119),(-1,w122),(-18,w125),(-1,w128),(-1,w131),(-6,w133),(-1,w141),(-2,w144),(-1,w146),(-1,w152),(-2,w155),(-2,w157)]
def D1022vu11s1 : LPoly := [(-2,w160),(-1,w162),(3,w202),(3,w204),(3,w206),(3,w208),(5,w212),(5,w213),(21,w215),(14,w217),(5,w221),(3,w224),(3,w225),(3,w227),(3,w230),(3,w232),(6,w234),(5,w241),(14,w243),(41,w245),(5,w251),(5,w253),(3,w259),(6,w260),(3,w263),(3,w264),(3,w268),(14,w273),(5,w277),(3,w280),(3,w282),(-2,w286),(-4,w288),(-2,w291),(-4,w293),(-2,w298),(-3,w299),(-6,w301),(-2,w305),(-12,w306)]
def D1022vu11s2 : LPoly := [(-16,w309),(-3,w314),(-2,w321),(-4,w323),(-2,w326),(-12,w332),(-2,w334),(-2,w337),(-18,w340),(-2,w343),(9,w351),(15,w353),(-18,w354),(-3,w356),(-4,w360),(-8,w361),(6,w365),(-114,w366),(-8,w371),(-3,w376),(-18,w378),(3,w384),(3,w385),(3,w388),(-2,w389),(-18,w392),(-2,w395),(-2,w398),(-12,w400),(-2,w406),(-4,w409),(-2,w411),(9,w417),(-3,w418),(-2,w422),(-16,w423),(-12,w426),(-6,w431),(-3,w433),(3,w436)]
def D1022vu11s3 : LPoly := [(3,w438),(-4,w439),(-2,w441),(-4,w444),(-2,w446),(-1,w573),(-1,w578),(-1,w589),(3,w601),(6,w602),(-2,w607),(3,w610),(-1,w621),(-1,w622),(-3,w625),(3,w628),(3,w646),(-1,w649),(-1,w658),(-2,w660)]
def D1022vu11 : LPoly := ((D1022vu11s0 ++ D1022vu11s1) ++ (D1022vu11s2 ++ D1022vu11s3))
def D1022v : UPoly := [(1,[(-1,w366)]),(2,[(1,w245),(-25,w366)]),(3,[(-1,w125),(22,w245),(-264,w366)]),(4,D1022vu4),(5,D1022vu5),(6,D1022vu6),(7,D1022vu7),(8,D1022vu8),(9,D1022vu9),(10,D1022vu10),(11,D1022vu11)]
lemma D1022Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [1,2,3,4,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,4,6,7,8,9,10,11,12] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (D [1,3,4,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [1,2,4,6,7,8,9,10,11,12] 3)) (addUP (mulEntry (Entry.off w366) (D [1,2,3,4,7,8,9,10,11,12] 3)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1022 : detFuel 11 M [1,2,3,4,6,7,8,9,10,11,12] 2 = D1022v :=
  Eq.trans (layerStep 10 [1,2,3,4,6,7,8,9,10,11,12] 2)
    (Eq.trans (D1022Expand (detFuel 10 M))
      (Eq.trans (addE (mulE (Entry.off w366) D630) (addE (negE (mulE (Entry.diag 3) D868)) (addE (mulE (Entry.off w366) D1016) (addE (mulE (Entry.off w366) D1021) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1249vu6 : LPoly := [(-1,w380),(11,w402),(-1,w448),(-1,w488),(-85,w501),(-1,w531),(12,w639),(-1,w670),(1,w684),(1,w694),(1,w701),(559,w707),(1,w709),(1,w714),(1,w727),(14,w728)]
def D1249vu7 : LPoly := [(1,w328),(1,w369),(-9,w380),(1,w394),(46,w402),(1,w403),(1,w435),(-9,w448),(-1,w465),(-10,w488),(-1,w496),(-229,w501),(-1,w506),(-1,w529),(-10,w531),(1,w597),(1,w619),(1,w631),(55,w639),(1,w640),(-9,w670),(10,w684),(10,w694),(9,w701),(1188,w707),(1,w708),(9,w709),(10,w714),(10,w727),(72,w728)]
def D1249vu8s0 : LPoly := [(-1,w312),(-1,w316),(-1,w325),(6,w328),(7,w369),(-1,w374),(-29,w380),(-1,w382),(6,w394),(-1,w397),(92,w402),(7,w403),(-1,w429),(7,w435),(-1,w443),(-29,w448),(-6,w465),(-1,w480),(-33,w488),(-6,w496),(-305,w501),(-1,w503),(-6,w506),(-1,w522),(-6,w529),(-33,w531),(-1,w594),(7,w597),(-1,w613),(7,w619),(7,w631),(-1,w634),(120,w639),(7,w640),(-1,w657),(-1,w665),(-28,w670),(1,w681),(34,w684),(1,w690)]
def D1249vu8s1 : LPoly := [(33,w694),(27,w701),(1375,w707),(9,w708),(27,w709),(33,w714),(1,w716),(1,w721),(1,w724),(34,w727),(168,w728),(1,w729),(1,w730),(1,w734)]
def D1249vu8 : LPoly := (D1249vu8s0 ++ D1249vu8s1)
def D1249vu9s0 : LPoly := [(-5,w312),(-4,w316),(-3,w325),(12,w328),(16,w369),(-7,w374),(-40,w380),(-5,w382),(12,w394),(-5,w397),(91,w402),(16,w403),(-5,w429),(15,w435),(-4,w443),(-40,w448),(-1,w460),(-1,w462),(-10,w465),(-5,w480),(-42,w488),(-10,w496),(-193,w501),(-5,w503),(-10,w506),(-1,w520),(-5,w522),(-1,w526),(-10,w529),(-42,w531),(-1,w533),(-1,w535),(1,w583),(1,w585),(-4,w594),(16,w597),(-4,w613),(1,w616),(15,w619),(1,w620)]
def D1249vu9s1 : LPoly := [(16,w631),(-5,w634),(126,w639),(16,w640),(1,w654),(-4,w657),(-4,w665),(-35,w670),(1,w678),(5,w681),(48,w684),(1,w687),(5,w690),(42,w694),(31,w701),(1,w702),(820,w707),(25,w708),(31,w709),(42,w714),(5,w716),(1,w720),(5,w721),(5,w724),(48,w727),(178,w728),(5,w729),(5,w730),(1,w733),(5,w734)]
def D1249vu9 : LPoly := (D1249vu9s0 ++ D1249vu9s1)
def D1249vu10s0 : LPoly := [(-7,w312),(-5,w316),(-3,w325),(10,w328),(13,w369),(-13,w374),(-21,w380),(-6,w382),(10,w394),(-7,w397),(41,w402),(13,w403),(-6,w429),(9,w435),(-5,w443),(-21,w448),(-1,w456),(-2,w460),(-2,w462),(-6,w465),(-5,w480),(-20,w488),(-1,w490),(-6,w496),(-1,w497),(-49,w501),(-5,w503),(-6,w506),(-1,w516),(-2,w520),(-5,w522),(-2,w526),(-6,w529),(-20,w531),(-2,w533),(-2,w535),(2,w583),(2,w585),(-4,w594),(14,w597)]
def D1249vu10s1 : LPoly := [(-3,w613),(3,w616),(10,w619),(2,w620),(13,w631),(-7,w634),(56,w639),(14,w640),(1,w654),(-3,w657),(-4,w665),(-15,w670),(1,w676),(2,w678),(6,w681),(29,w684),(2,w687),(5,w690),(20,w694),(1,w695),(14,w701),(4,w702),(219,w707),(23,w708),(14,w709),(20,w714),(1,w715),(5,w716),(1,w718),(2,w720),(5,w721),(6,w724),(29,w727),(77,w728),(6,w729),(6,w730),(2,w733),(5,w734),(1,w735),(1,w736)]
def D1249vu10 : LPoly := (D1249vu10s0 ++ D1249vu10s1)
def D1249vu11s0 : LPoly := [(-1,w258),(-3,w312),(-2,w316),(-1,w325),(3,w328),(3,w369),(-5,w374),(-2,w380),(-2,w382),(3,w394),(-3,w397),(6,w402),(3,w403),(-2,w429),(-2,w443),(-2,w448),(-1,w456),(-1,w460),(-1,w462),(-1,w465),(-1,w480),(-1,w482),(-2,w488),(-1,w490),(-1,w496),(-1,w497),(-3,w501),(-1,w503),(-1,w506),(-1,w516),(-1,w520),(-1,w522),(-1,w526),(-1,w529),(-2,w531),(-1,w533),(-1,w535),(1,w583),(1,w585),(-1,w594)]
def D1249vu11s1 : LPoly := [(4,w597),(1,w616),(1,w619),(1,w620),(3,w631),(-2,w634),(7,w639),(4,w640),(-1,w665),(-1,w670),(1,w676),(1,w678),(2,w681),(6,w684),(1,w687),(1,w690),(1,w691),(2,w694),(1,w695),(2,w701),(2,w702),(18,w707),(6,w708),(2,w709),(2,w714),(1,w715),(1,w716),(1,w718),(1,w720),(1,w721),(2,w724),(6,w727),(9,w728),(2,w729),(2,w730),(1,w733),(1,w734),(1,w735),(1,w736)]
def D1249vu11 : LPoly := (D1249vu11s0 ++ D1249vu11s1)
def D1249v : UPoly := [(3,[(1,w707)]),(4,[(-1,w501),(19,w707)]),(5,[(1,w402),(-15,w501),(1,w639),(144,w707),(1,w728)]),(6,D1249vu6),(7,D1249vu7),(8,D1249vu8),(9,D1249vu9),(10,D1249vu10),(11,D1249vu11)]
lemma D1249Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [0,3,4,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,4,5,6,7,8,9,10,11,12] 3))) (addUP (negUP (mulEntry (Entry.off w487) (D [0,3,4,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [0,3,4,5,7,8,9,10,11,12] 3)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1249 : detFuel 11 M [0,3,4,5,6,7,8,9,10,11,12] 2 = D1249v :=
  Eq.trans (layerStep 10 [0,3,4,5,6,7,8,9,10,11,12] 2)
    (Eq.trans (D1249Expand (detFuel 10 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1162)) (addE (negE (mulE (Entry.off w487) D1231)) (addE (mulE (Entry.off w366) D1248) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1344vu6 : LPoly := [(1,w222),(1,w239),(1,w246),(78,w254),(1,w278),(1,w301),(98,w306),(99,w309),(1,w332),(98,w340),(99,w354),(1,w361),(13692,w366),(1,w371),(99,w378),(98,w392),(1,w400),(99,w423),(98,w426),(1,w431),(1,w454),(78,w478),(1,w486),(1,w495),(1,w514)]
def D1344vu7s0 : LPoly := [(-1,w218),(9,w222),(-1,w235),(9,w239),(9,w246),(220,w254),(-1,w256),(9,w278),(1,w291),(1,w293),(1,w299),(11,w301),(292,w306),(301,w309),(1,w314),(1,w321),(1,w323),(11,w332),(292,w340),(301,w354),(11,w361),(18868,w366),(11,w371),(301,w378),(292,w392),(11,w400),(1,w409),(1,w411),(1,w418),(301,w423),(292,w426),(11,w431),(1,w433),(1,w439),(1,w441),(9,w454),(-1,w476),(220,w478),(9,w486),(9,w495)]
def D1344vu7s1 : LPoly := [(-1,w499),(9,w514),(-1,w518)]
def D1344vu7 : LPoly := (D1344vu7s0 ++ D1344vu7s1)
def D1344vu8s0 : LPoly := [(1,w209),(1,w211),(-6,w218),(29,w222),(-6,w235),(28,w239),(29,w246),(1,w248),(330,w254),(-6,w256),(1,w271),(1,w274),(28,w278),(1,w288),(6,w291),(7,w293),(7,w299),(42,w301),(446,w306),(474,w309),(7,w314),(6,w321),(7,w323),(41,w332),(446,w340),(474,w354),(1,w356),(41,w361),(15522,w366),(41,w371),(1,w376),(474,w378),(446,w392),(41,w400),(7,w409),(6,w411),(7,w418),(474,w423),(446,w426),(42,w431)]
def D1344vu8s1 : LPoly := [(7,w433),(7,w439),(6,w441),(1,w444),(28,w454),(1,w458),(1,w461),(-6,w476),(330,w478),(1,w484),(29,w486),(28,w495),(-6,w499),(29,w514),(-6,w518),(1,w525),(1,w527)]
def D1344vu8 : LPoly := (D1344vu8s0 ++ D1344vu8s1)
def D1344vu9s0 : LPoly := [(4,w209),(4,w211),(-11,w218),(40,w222),(-10,w235),(-1,w236),(35,w239),(-1,w240),(40,w246),(4,w248),(252,w254),(-10,w256),(-1,w269),(4,w271),(4,w274),(35,w278),(1,w286),(6,w288),(10,w291),(15,w293),(15,w299),(66,w301),(340,w306),(379,w309),(15,w314),(10,w321),(15,w323),(1,w326),(62,w332),(1,w337),(340,w340),(1,w343),(379,w354),(6,w356),(62,w361),(7115,w366),(62,w371),(6,w376),(379,w378),(1,w389)]
def D1344vu9s1 : LPoly := [(340,w392),(1,w395),(62,w400),(1,w406),(15,w409),(10,w411),(15,w418),(379,w423),(340,w426),(66,w431),(15,w433),(15,w439),(10,w441),(6,w444),(1,w446),(35,w454),(4,w458),(4,w461),(-1,w463),(-10,w476),(252,w478),(4,w484),(40,w486),(-1,w494),(35,w495),(-1,w498),(-10,w499),(40,w514),(-11,w518),(4,w525),(4,w527)]
def D1344vu9 : LPoly := (D1344vu9s0 ++ D1344vu9s1)
def D1344vu10s0 : LPoly := [(4,w209),(4,w211),(-6,w218),(22,w222),(-4,w235),(-2,w236),(15,w239),(-1,w240),(22,w246),(4,w248),(84,w254),(-4,w256),(-1,w269),(3,w271),(4,w274),(15,w278),(2,w286),(9,w288),(6,w291),(12,w293),(12,w299),(40,w301),(114,w306),(143,w309),(12,w314),(6,w321),(12,w323),(2,w326),(37,w332),(1,w334),(2,w337),(114,w340),(2,w343),(143,w354),(9,w356),(37,w361),(1588,w366),(37,w371),(9,w376),(143,w378)]
def D1344vu10s1 : LPoly := [(2,w389),(114,w392),(2,w395),(1,w398),(37,w400),(2,w406),(12,w409),(6,w411),(12,w418),(143,w423),(114,w426),(40,w431),(12,w433),(12,w439),(6,w441),(9,w444),(2,w446),(15,w454),(4,w458),(3,w461),(-1,w463),(-4,w476),(84,w478),(4,w484),(22,w486),(-1,w494),(15,w495),(-2,w498),(-4,w499),(22,w514),(-6,w518),(4,w525),(4,w527)]
def D1344vu10 : LPoly := (D1344vu10s0 ++ D1344vu10s1)
def D1344vu11s0 : LPoly := [(1,w209),(1,w211),(-1,w218),(4,w222),(1,w239),(4,w246),(1,w248),(8,w254),(1,w274),(1,w278),(1,w286),(3,w288),(1,w291),(3,w293),(3,w299),(8,w301),(11,w306),(20,w309),(3,w314),(1,w321),(3,w323),(1,w326),(7,w332),(1,w334),(1,w337),(11,w340),(1,w343),(20,w354),(3,w356),(7,w361),(124,w366),(7,w371),(3,w376),(20,w378),(1,w389),(11,w392),(1,w395),(1,w398),(7,w400),(1,w406)]
def D1344vu11s1 : LPoly := [(3,w409),(1,w411),(3,w418),(20,w423),(11,w426),(8,w431),(3,w433),(3,w439),(1,w441),(3,w444),(1,w446),(1,w454),(1,w458),(8,w478),(1,w484),(4,w486),(1,w495),(4,w514),(-1,w518),(1,w525),(1,w527)]
def D1344vu11 : LPoly := (D1344vu11s0 ++ D1344vu11s1)
def D1344v : UPoly := [(1,[(1,w366)]),(2,[(26,w366)]),(3,[(284,w366)]),(4,[(1,w254),(1,w306),(1,w309),(1,w340),(1,w354),(1702,w366),(1,w378),(1,w392),(1,w423),(1,w426),(1,w478)]),(5,[(14,w254),(16,w306),(16,w309),(16,w340),(16,w354),(6132,w366),(16,w378),(16,w392),(16,w423),(16,w426),(14,w478)]),(6,D1344vu6),(7,D1344vu7),(8,D1344vu8),(9,D1344vu9),(10,D1344vu10),(11,D1344vu11)]
lemma D1344Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [0,2,3,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [0,3,5,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [0,2,5,6,7,8,9,10,11,12] 3)) (addUP (negUP (mulEntry (Entry.off w487) (D [0,2,3,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,5,7,8,9,10,11,12] 3)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1344 : detFuel 11 M [0,2,3,5,6,7,8,9,10,11,12] 2 = D1344v :=
  Eq.trans (layerStep 10 [0,2,3,5,6,7,8,9,10,11,12] 2)
    (Eq.trans (D1344Expand (detFuel 10 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D1262)) (addE (mulE (Entry.off w366) D1312) (addE (negE (mulE (Entry.off w487) D1335)) (addE (mulE (Entry.off w366) D1343) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1365vu6 : LPoly := [(1,w255),(-12,w265),(-1,w322),(-1,w324),(-14,w368),(-1,w386),(-559,w393),(-1,w401),(-1,w440),(-1,w442),(14,w591),(13,w593),(14,w612),(13,w623),(3351,w630),(13,w638),(14,w642),(13,w662),(14,w664)]
def D1365vu7 : LPoly := [(-1,w228),(-1,w247),(9,w255),(-1,w261),(-55,w265),(-1,w283),(-10,w322),(-9,w324),(-1,w355),(-72,w368),(-10,w386),(-1188,w393),(-10,w401),(-9,w440),(-10,w442),(1,w588),(72,w591),(63,w593),(1,w604),(72,w612),(63,w623),(1,w627),(5953,w630),(1,w633),(63,w638),(72,w642),(1,w645),(63,w662),(72,w664),(1,w667)]
def D1365vu8s0 : LPoly := [(1,w219),(1,w223),(1,w226),(-7,w228),(-7,w247),(28,w255),(-7,w261),(-120,w265),(1,w266),(1,w279),(-7,w283),(-1,w307),(-1,w311),(-1,w319),(-33,w322),(-27,w324),(-9,w355),(-168,w368),(-34,w386),(-1,w390),(-1375,w393),(-1,w396),(-34,w401),(-1,w424),(-1,w428),(-27,w440),(-33,w442),(-1,w445),(1,w580),(1,w582),(1,w587),(8,w588),(168,w591),(141,w593),(1,w596),(1,w598),(1,w599),(9,w604),(168,w612),(141,w623)]
def D1365vu8s1 : LPoly := [(9,w627),(6139,w630),(9,w633),(141,w638),(168,w642),(9,w645),(1,w651),(1,w653),(1,w659),(141,w662),(168,w664),(8,w667),(1,w669),(1,w671),(1,w672)]
def D1365vu8 : LPoly := (D1365vu8s0 ++ D1365vu8s1)
def D1365vu9s0 : LPoly := [(5,w219),(4,w223),(4,w226),(-16,w228),(-16,w247),(-1,w249),(35,w255),(-1,w257),(-16,w261),(-1,w262),(-126,w265),(4,w266),(-1,w275),(4,w279),(-1,w281),(-15,w283),(-1,w302),(-5,w307),(-5,w311),(-1,w318),(-5,w319),(-42,w322),(-31,w324),(-1,w327),(-25,w355),(-178,w368),(-48,w386),(-5,w390),(-820,w393),(-5,w396),(-48,w401),(-5,w424),(-5,w428),(-1,w437),(-31,w440),(-42,w442),(-5,w445),(-1,w447),(1,w577),(5,w580)]
def D1365vu9s1 : LPoly := [(5,w582),(5,w587),(20,w588),(178,w591),(148,w593),(5,w596),(5,w598),(5,w599),(25,w604),(178,w612),(148,w623),(1,w624),(25,w627),(3453,w630),(25,w633),(1,w636),(148,w638),(178,w642),(25,w645),(5,w651),(5,w653),(5,w659),(148,w662),(178,w664),(20,w667),(5,w669),(5,w671),(5,w672),(1,w673)]
def D1365vu9 : LPoly := (D1365vu9s0 ++ D1365vu9s1)
def D1365vu10s0 : LPoly := [(7,w219),(4,w223),(4,w226),(-13,w228),(-14,w247),(-3,w249),(15,w255),(-1,w257),(-14,w261),(-2,w262),(-56,w265),(3,w266),(-2,w275),(3,w279),(-2,w281),(-10,w283),(-1,w300),(-4,w302),(-5,w307),(-6,w311),(-2,w318),(-6,w319),(-20,w322),(-14,w324),(-2,w327),(-23,w355),(-1,w362),(-77,w368),(-1,w373),(-29,w386),(-1,w387),(-5,w390),(-219,w393),(-5,w396),(-1,w399),(-29,w401),(-1,w419),(-6,w424),(-5,w428),(-2,w437)]
def D1365vu10s1 : LPoly := [(-14,w440),(-20,w442),(-6,w445),(-2,w447),(1,w575),(4,w577),(5,w580),(6,w582),(6,w587),(16,w588),(77,w591),(70,w593),(6,w596),(5,w598),(6,w599),(1,w600),(23,w604),(1,w609),(77,w612),(1,w615),(70,w623),(4,w624),(23,w627),(930,w630),(23,w633),(4,w636),(70,w638),(1,w641),(77,w642),(1,w643),(23,w645),(1,w648),(6,w651),(5,w653),(6,w659),(70,w662),(77,w664),(16,w667),(6,w669),(6,w671)]
def D1365vu10s2 : LPoly := [(5,w672),(4,w673),(1,w674)]
def D1365vu10 : LPoly := (D1365vu10s0 ++ (D1365vu10s1 ++ D1365vu10s2))
def D1365vu11s0 : LPoly := [(2,w219),(1,w223),(1,w226),(-3,w228),(-4,w247),(-1,w249),(1,w255),(-4,w261),(-1,w262),(-7,w265),(-1,w275),(-1,w281),(-1,w283),(-1,w300),(-2,w302),(-1,w307),(-2,w311),(-1,w318),(-2,w319),(-2,w322),(-2,w324),(-1,w327),(-6,w355),(-1,w357),(-1,w362),(-9,w368),(-1,w373),(-6,w386),(-1,w387),(-1,w390),(-18,w393),(-1,w396),(-1,w399),(-6,w401),(-1,w419),(-2,w424),(-1,w428),(-1,w437),(-2,w440),(-2,w442)]
def D1365vu11s1 : LPoly := [(-2,w445),(-1,w447),(1,w575),(2,w577),(1,w580),(2,w582),(2,w587),(4,w588),(9,w591),(12,w593),(2,w596),(1,w598),(2,w599),(1,w600),(6,w604),(1,w606),(1,w609),(9,w612),(1,w615),(12,w623),(2,w624),(6,w627),(86,w630),(6,w633),(2,w636),(12,w638),(1,w641),(9,w642),(1,w643),(1,w644),(6,w645),(1,w648),(2,w651),(1,w653),(2,w659),(12,w662),(9,w664),(4,w667),(2,w669),(2,w671)]
def D1365vu11s2 : LPoly := [(1,w672),(2,w673),(1,w674)]
def D1365vu11 : LPoly := (D1365vu11s0 ++ (D1365vu11s1 ++ D1365vu11s2))
def D1365v : UPoly := [(2,[(1,w630)]),(3,[(-1,w393),(23,w630)]),(4,[(-19,w393),(219,w630)]),(5,[(-1,w265),(-1,w368),(-144,w393),(1,w591),(1,w593),(1,w612),(1,w623),(1121,w630),(1,w638),(1,w642),(1,w662),(1,w664)]),(6,D1365vu6),(7,D1365vu7),(8,D1365vu8),(9,D1365vu9),(10,D1365vu10),(11,D1365vu11)]
lemma D1365Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [0,2,3,4,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.diag 3) (D [0,3,4,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [0,2,4,6,7,8,9,10,11,12] 3)) (addUP (mulEntry (Entry.off w366) (D [0,2,3,4,7,8,9,10,11,12] 3)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1365 : detFuel 11 M [0,2,3,4,6,7,8,9,10,11,12] 2 = D1365v :=
  Eq.trans (layerStep 10 [0,2,3,4,6,7,8,9,10,11,12] 2)
    (Eq.trans (D1365Expand (detFuel 10 M))
      (Eq.trans (addE (negE (mulE (Entry.diag 3) D1231)) (addE (mulE (Entry.off w366) D1359) (addE (mulE (Entry.off w366) D1364) (Eq.refl ([] : UPoly))))) (by decide +kernel)))
def D1444vu6 : LPoly := [(12,w254),(13,w309),(13,w340),(13,w354),(3279,w366),(13,w378),(-12,w379),(13,w392),(13,w423),(1,w434),(-1,w459),(-1,w472),(12,w478),(-1,w479),(-559,w487),(-1,w492),(-1,w500),(-1,w519),(-14,w521)]
def D1444vu7 : LPoly := [(1,w222),(1,w239),(1,w246),(55,w254),(1,w301),(62,w309),(-1,w315),(1,w332),(62,w340),(-1,w347),(63,w354),(5787,w366),(-1,w367),(63,w378),(-55,w379),(-1,w381),(62,w392),(1,w400),(62,w423),(1,w431),(9,w434),(-10,w459),(-10,w472),(55,w478),(-9,w479),(1,w486),(-1188,w487),(-1,w489),(-9,w492),(1,w495),(-10,w500),(1,w514),(-10,w519),(-72,w521)]
def D1444vu8s0 : LPoly := [(-1,w218),(7,w222),(-1,w235),(7,w239),(7,w246),(120,w254),(1,w293),(8,w301),(137,w309),(1,w310),(-7,w315),(1,w323),(8,w332),(136,w340),(1,w341),(-7,w347),(142,w354),(5974,w366),(-7,w367),(1,w372),(142,w378),(-120,w379),(-7,w381),(136,w392),(8,w400),(1,w409),(1,w415),(137,w423),(1,w427),(8,w431),(28,w434),(1,w439),(-1,w455),(-34,w459),(-1,w468),(-33,w472),(120,w478),(-27,w479),(7,w486),(-1375,w487)]
def D1444vu8s1 : LPoly := [(-9,w489),(-27,w492),(7,w495),(-1,w499),(-33,w500),(-1,w505),(-1,w512),(7,w514),(-1,w515),(-1,w518),(-34,w519),(-168,w521),(-1,w523),(-1,w524),(-1,w530)]
def D1444vu8 : LPoly := (D1444vu8s0 ++ D1444vu8s1)
def D1444vu9s0 : LPoly := [(1,w209),(1,w211),(-4,w218),(16,w222),(-4,w235),(15,w239),(16,w246),(126,w254),(1,w288),(4,w293),(-1,w294),(-1,w296),(20,w301),(147,w309),(4,w310),(-16,w315),(4,w323),(20,w332),(141,w340),(4,w341),(-1,w344),(-15,w347),(-1,w348),(154,w354),(3401,w366),(-16,w367),(5,w372),(154,w378),(-126,w379),(-16,w381),(141,w392),(20,w400),(4,w409),(-1,w412),(4,w415),(147,w423),(4,w427),(20,w431),(35,w434),(4,w439)]
def D1444vu9s1 : LPoly := [(1,w444),(-1,w452),(-5,w455),(-48,w459),(-1,w464),(-5,w468),(-42,w472),(126,w478),(-31,w479),(-1,w481),(16,w486),(-820,w487),(-25,w489),(-31,w492),(15,w495),(-4,w499),(-42,w500),(-5,w505),(-1,w511),(-5,w512),(16,w514),(-5,w515),(-4,w518),(-48,w519),(-178,w521),(-5,w523),(-5,w524),(1,w525),(1,w527),(-1,w528),(-5,w530)]
def D1444vu9 : LPoly := (D1444vu9s0 ++ D1444vu9s1)
def D1444vu10s0 : LPoly := [(2,w209),(2,w211),(-4,w218),(14,w222),(-3,w235),(10,w239),(13,w246),(56,w254),(3,w288),(5,w293),(-2,w294),(-2,w296),(18,w301),(73,w309),(4,w310),(-14,w315),(5,w323),(18,w332),(63,w340),(3,w341),(-3,w344),(-10,w347),(-2,w348),(77,w354),(938,w366),(-13,w367),(7,w372),(77,w378),(-56,w379),(-14,w381),(63,w392),(18,w400),(5,w409),(-1,w412),(3,w415),(73,w423),(4,w427),(18,w431),(15,w434),(5,w439)]
def D1444vu10s1 : LPoly := [(3,w444),(-1,w450),(-2,w452),(-6,w455),(-29,w459),(-2,w464),(-5,w468),(-20,w472),(-1,w473),(56,w478),(-14,w479),(-4,w481),(13,w486),(-219,w487),(-23,w489),(-14,w492),(10,w495),(-3,w499),(-20,w500),(-1,w502),(-5,w505),(-1,w509),(-2,w511),(-5,w512),(14,w514),(-6,w515),(-4,w518),(-29,w519),(-77,w521),(-6,w523),(-6,w524),(2,w525),(2,w527),(-2,w528),(-5,w530),(-1,w532),(-1,w534)]
def D1444vu10 : LPoly := (D1444vu10s0 ++ D1444vu10s1)
def D1444vu11s0 : LPoly := [(1,w209),(1,w211),(-1,w218),(4,w222),(1,w239),(3,w246),(7,w254),(2,w288),(2,w293),(-1,w294),(-1,w296),(5,w301),(13,w309),(1,w310),(-4,w315),(2,w323),(5,w332),(8,w340),(-1,w344),(-1,w347),(-1,w348),(14,w354),(90,w366),(-3,w367),(2,w372),(14,w378),(-7,w379),(-4,w381),(8,w392),(5,w400),(2,w409),(13,w423),(1,w427),(5,w431),(1,w434),(2,w439),(2,w444),(-1,w450),(-1,w452),(-2,w455)]
def D1444vu11s1 : LPoly := [(-6,w459),(-1,w464),(-1,w468),(-1,w469),(-2,w472),(-1,w473),(7,w478),(-2,w479),(-2,w481),(3,w486),(-18,w487),(-6,w489),(-2,w492),(1,w495),(-2,w500),(-1,w502),(-1,w505),(-1,w509),(-1,w511),(-1,w512),(4,w514),(-2,w515),(-1,w518),(-6,w519),(-9,w521),(-2,w523),(-2,w524),(1,w525),(1,w527),(-1,w528),(-1,w530),(-1,w532),(-1,w534)]
def D1444vu11 : LPoly := (D1444vu11s0 ++ D1444vu11s1)
def D1444v : UPoly := [(2,[(1,w366)]),(3,[(23,w366),(-1,w487)]),(4,[(218,w366),(-19,w487)]),(5,[(1,w254),(1,w309),(1,w340),(1,w354),(1107,w366),(1,w378),(-1,w379),(1,w392),(1,w423),(1,w478),(-144,w487),(-1,w521)]),(6,D1444vu6),(7,D1444vu7),(8,D1444vu8),(9,D1444vu9),(10,D1444vu10),(11,D1444vu11)]
lemma D1444Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [0,1,3,5,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,3,5,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [0,1,5,6,7,8,9,10,11,12] 3)) (addUP (negUP (mulEntry (Entry.off w487) (D [0,1,3,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [0,1,3,5,7,8,9,10,11,12] 3)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1444 : detFuel 11 M [0,1,3,5,6,7,8,9,10,11,12] 2 = D1444v :=
  Eq.trans (layerStep 10 [0,1,3,5,6,7,8,9,10,11,12] 2)
    (Eq.trans (D1444Expand (detFuel 10 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1262)) (addE (mulE (Entry.off w366) D1416) (addE (negE (mulE (Entry.off w487) D1435)) (addE (mulE (Entry.off w366) D1443) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
def D1465vu6 : LPoly := [(-14,w215),(-1,w217),(-1,w234),(-1,w241),(-559,w245),(-1,w253),(-1,w260),(-1,w273),(1,w298),(14,w306),(13,w309),(14,w340),(-12,w353),(13,w354),(3351,w366),(13,w378),(14,w392),(13,w423),(14,w426)]
def D1465vu7 : LPoly := [(-72,w215),(-10,w217),(-10,w234),(-9,w241),(-1,w243),(-1188,w245),(-9,w253),(-10,w260),(-10,w273),(9,w298),(1,w301),(72,w306),(63,w309),(1,w332),(72,w340),(-1,w351),(-55,w353),(63,w354),(1,w361),(-1,w365),(5953,w366),(1,w371),(63,w378),(-1,w385),(72,w392),(1,w400),(-1,w417),(63,w423),(72,w426),(1,w431)]
def D1465vu8s0 : LPoly := [(-1,w206),(-1,w212),(-1,w213),(-168,w215),(-34,w217),(-1,w221),(-1,w224),(-1,w230),(-33,w234),(-27,w241),(-9,w243),(-1375,w245),(-27,w253),(-33,w260),(-1,w264),(-34,w273),(-1,w277),(1,w291),(1,w293),(28,w298),(1,w299),(8,w301),(1,w305),(168,w306),(141,w309),(1,w314),(1,w317),(1,w321),(1,w323),(9,w332),(168,w340),(-7,w351),(-120,w353),(141,w354),(1,w360),(9,w361),(-7,w365),(6139,w366),(9,w371),(141,w378)]
def D1465vu8s1 : LPoly := [(-7,w385),(1,w391),(168,w392),(9,w400),(1,w409),(1,w411),(-7,w417),(1,w418),(1,w422),(141,w423),(168,w426),(8,w431),(1,w433),(1,w439),(1,w441)]
def D1465vu8 : LPoly := (D1465vu8s0 ++ D1465vu8s1)
def D1465vu9s0 : LPoly := [(-5,w206),(-1,w208),(-5,w212),(-5,w213),(-178,w215),(-48,w217),(-5,w221),(-5,w224),(-1,w225),(-5,w230),(-42,w234),(-31,w241),(-25,w243),(-820,w245),(-1,w251),(-31,w253),(-42,w260),(-5,w264),(-1,w268),(-48,w273),(-5,w277),(-1,w280),(1,w288),(5,w291),(5,w293),(35,w298),(5,w299),(20,w301),(4,w305),(178,w306),(148,w309),(5,w314),(4,w317),(-1,w320),(5,w321),(5,w323),(25,w332),(178,w340),(-16,w351),(-126,w353)]
def D1465vu9s1 : LPoly := [(148,w354),(1,w356),(5,w360),(25,w361),(-16,w365),(3453,w366),(25,w371),(1,w376),(148,w378),(-1,w384),(-15,w385),(-1,w388),(4,w391),(178,w392),(25,w400),(5,w409),(5,w411),(-16,w417),(5,w418),(4,w422),(148,w423),(178,w426),(20,w431),(5,w433),(-1,w436),(-1,w438),(5,w439),(5,w441),(1,w444)]
def D1465vu9 : LPoly := (D1465vu9s0 ++ D1465vu9s1)
def D1465vu10s0 : LPoly := [(-1,w202),(-1,w204),(-5,w206),(-2,w208),(-6,w212),(-6,w213),(-77,w215),(-29,w217),(-6,w221),(-5,w224),(-2,w225),(-1,w227),(-5,w230),(-1,w232),(-20,w234),(-14,w241),(-23,w243),(-219,w245),(-4,w251),(-14,w253),(-1,w259),(-20,w260),(-5,w264),(-2,w268),(-29,w273),(-6,w277),(-2,w280),(-1,w282),(1,w286),(4,w288),(5,w291),(6,w293),(15,w298),(6,w299),(16,w301),(4,w305),(77,w306),(70,w309),(6,w314),(3,w317)]
def D1465vu10s1 : LPoly := [(-1,w320),(5,w321),(6,w323),(1,w326),(23,w332),(1,w337),(77,w340),(1,w343),(-14,w351),(-56,w353),(70,w354),(4,w356),(7,w360),(23,w361),(-13,w365),(930,w366),(23,w371),(4,w376),(70,w378),(-2,w384),(-10,w385),(-3,w388),(1,w389),(3,w391),(77,w392),(1,w395),(23,w400),(1,w406),(6,w409),(5,w411),(-14,w417),(6,w418),(4,w422),(70,w423),(77,w426),(16,w431),(6,w433),(-2,w436),(-2,w438),(6,w439)]
def D1465vu10s2 : LPoly := [(5,w441),(4,w444),(1,w446)]
def D1465vu10 : LPoly := (D1465vu10s0 ++ (D1465vu10s1 ++ D1465vu10s2))
def D1465vu11s0 : LPoly := [(-1,w202),(-1,w204),(-1,w206),(-1,w208),(-2,w212),(-2,w213),(-9,w215),(-6,w217),(-2,w221),(-1,w224),(-1,w225),(-1,w227),(-1,w230),(-1,w232),(-2,w234),(-2,w241),(-6,w243),(-18,w245),(-2,w251),(-2,w253),(-1,w259),(-2,w260),(-1,w263),(-1,w264),(-1,w268),(-6,w273),(-2,w277),(-1,w280),(-1,w282),(1,w286),(2,w288),(1,w291),(2,w293),(1,w298),(2,w299),(4,w301),(1,w305),(9,w306),(12,w309),(2,w314)]
def D1465vu11s1 : LPoly := [(1,w321),(2,w323),(1,w326),(6,w332),(1,w334),(1,w337),(9,w340),(1,w343),(-4,w351),(-7,w353),(12,w354),(2,w356),(2,w360),(6,w361),(-3,w365),(86,w366),(6,w371),(2,w376),(12,w378),(-1,w384),(-1,w385),(-1,w388),(1,w389),(9,w392),(1,w395),(1,w398),(6,w400),(1,w406),(2,w409),(1,w411),(-4,w417),(2,w418),(1,w422),(12,w423),(9,w426),(4,w431),(2,w433),(-1,w436),(-1,w438),(2,w439)]
def D1465vu11s2 : LPoly := [(1,w441),(2,w444),(1,w446)]
def D1465vu11 : LPoly := (D1465vu11s0 ++ (D1465vu11s1 ++ D1465vu11s2))
def D1465v : UPoly := [(2,[(1,w366)]),(3,[(-1,w245),(23,w366)]),(4,[(-19,w245),(219,w366)]),(5,[(-1,w215),(-144,w245),(1,w306),(1,w309),(1,w340),(-1,w353),(1,w354),(1121,w366),(1,w378),(1,w392),(1,w423),(1,w426)]),(6,D1465vu6),(7,D1465vu7),(8,D1465vu8),(9,D1465vu9),(10,D1465vu10),(11,D1465vu11)]
lemma D1465Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 2 [] [0,1,2,3,6,7,8,9,10,11,12] =
      addUP (negUP (mulEntry (Entry.off w366) (D [0,2,3,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.diag 3) (D [0,1,3,6,7,8,9,10,11,12] 3)) (addUP (negUP (mulEntry (Entry.off w366) (D [0,1,2,6,7,8,9,10,11,12] 3))) (addUP (mulEntry (Entry.off w366) (D [0,1,2,3,7,8,9,10,11,12] 3)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1465 : detFuel 11 M [0,1,2,3,6,7,8,9,10,11,12] 2 = D1465v :=
  Eq.trans (layerStep 10 [0,1,2,3,6,7,8,9,10,11,12] 2)
    (Eq.trans (D1465Expand (detFuel 10 M))
      (Eq.trans (addE (negE (mulE (Entry.off w366) D1335)) (addE (mulE (Entry.diag 3) D1435) (addE (negE (mulE (Entry.off w366) D1459)) (addE (mulE (Entry.off w366) D1464) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1023Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 1 [] [1,2,3,4,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 3) (D [2,3,4,5,6,7,8,9,10,11,12] 2)) (addUP (negUP (mulEntry (Entry.off w366) (D [1,3,4,5,6,7,8,9,10,11,12] 2))) (addUP (negUP (mulEntry (Entry.off w630) (D [1,2,3,5,6,7,8,9,10,11,12] 2))) (addUP (mulEntry (Entry.off w366) (D [1,2,3,4,6,7,8,9,10,11,12] 2)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1023 : detFuel 12 M [1,2,3,4,5,6,7,8,9,10,11,12] 1 = D1023v :=
  Eq.trans (layerStep 11 [1,2,3,4,5,6,7,8,9,10,11,12] 1)
    (Eq.trans (D1023Expand (detFuel 11 M))
      (Eq.trans (addE (mulE (Entry.diag 3) D648) (addE (negE (mulE (Entry.off w366) D889)) (addE (negE (mulE (Entry.off w630) D1001)) (addE (mulE (Entry.off w366) D1022) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1366Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 1 [] [0,2,3,4,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [2,3,4,5,6,7,8,9,10,11,12] 2)) (addUP (negUP (mulEntry (Entry.off w366) (D [0,3,4,5,6,7,8,9,10,11,12] 2))) (addUP (negUP (mulEntry (Entry.off w630) (D [0,2,3,5,6,7,8,9,10,11,12] 2))) (addUP (mulEntry (Entry.off w366) (D [0,2,3,4,6,7,8,9,10,11,12] 2)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1366 : detFuel 12 M [0,2,3,4,5,6,7,8,9,10,11,12] 1 = D1366v :=
  Eq.trans (layerStep 11 [0,2,3,4,5,6,7,8,9,10,11,12] 1)
    (Eq.trans (D1366Expand (detFuel 11 M))
      (Eq.trans (addE (mulE (Entry.off w366) D648) (addE (negE (mulE (Entry.off w366) D1249)) (addE (negE (mulE (Entry.off w630) D1344)) (addE (mulE (Entry.off w366) D1365) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma D1466Expand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 1 [] [0,1,2,3,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.off w366) (D [1,2,3,5,6,7,8,9,10,11,12] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (D [0,2,3,5,6,7,8,9,10,11,12] 2))) (addUP (mulEntry (Entry.off w366) (D [0,1,3,5,6,7,8,9,10,11,12] 2)) (addUP (mulEntry (Entry.off w366) (D [0,1,2,3,6,7,8,9,10,11,12] 2)) ([])))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma D1466 : detFuel 12 M [0,1,2,3,5,6,7,8,9,10,11,12] 1 = D1466v :=
  Eq.trans (layerStep 11 [0,1,2,3,5,6,7,8,9,10,11,12] 1)
    (Eq.trans (D1466Expand (detFuel 11 M))
      (Eq.trans (addE (mulE (Entry.off w366) D1001) (addE (negE (mulE (Entry.diag 3) D1344)) (addE (mulE (Entry.off w366) D1444) (addE (mulE (Entry.off w366) D1465) (Eq.refl ([] : UPoly)))))) (by decide +kernel)))
lemma detEightEqExpand (D : List (Fin 13) → ℕ → UPoly) :
    detAuxGo D M 0 [] [0,1,2,3,4,5,6,7,8,9,10,11,12] =
      addUP (mulEntry (Entry.diag 2) (D [1,2,3,4,5,6,7,8,9,10,11,12] 1)) (addUP (negUP (mulEntry (Entry.off w366) (D [0,2,3,4,5,6,7,8,9,10,11,12] 1))) (addUP (mulEntry (Entry.off w366) (D [0,1,2,3,5,6,7,8,9,10,11,12] 1)) ([]))) := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma detEightEq : detFuel 13 M [0,1,2,3,4,5,6,7,8,9,10,11,12] 0 = FinalPoly :=
  Eq.trans (layerStep 12 [0,1,2,3,4,5,6,7,8,9,10,11,12] 0)
    (Eq.trans (detEightEqExpand (detFuel 12 M))
      (Eq.trans (addE (mulE (Entry.diag 2) D1023) (addE (negE (mulE (Entry.off w366) D1366)) (addE (mulE (Entry.off w366) D1466) (Eq.refl ([] : UPoly))))) rootEq))
end HuckelEight

namespace HuckelEight
theorem detFinalEq : detFuel 13 M (List.finRange 13) 0 = FinalPoly :=
  Eq.trans (congrArg (fun l => detFuel 13 M l 0)
    (show List.finRange 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide))
    detEightEq
end HuckelEight

namespace HuckelEight
local instance gapDecidable : DecidableEq LPoly := lpDecEq
def C0 : CertRow := ([],[])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC0 : normGapLP F0 = normGapLP (compLP C0.1 C0.2) := by decide +kernel
def C1 : CertRow := ([],[])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC1 : normGapLP F1 = normGapLP (compLP C1.1 C1.2) := by decide +kernel
def C2 : CertRow := ([],[])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC2 : normGapLP F2 = normGapLP (compLP C2.1 C2.2) := by decide +kernel
def C3 : CertRow := ([],[(2,w378),(2,w392),(2,w423),(2,w426),(2,w478),(2,w487),(2,w611),(2,w630)])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC3 : normGapLP F3 = normGapLP (compLP C3.1 C3.2) := by decide +kernel
def C4 : CertRow := ([],[(48,w378),(48,w392),(48,w423),(48,w426),(44,w478),(46,w487),(46,w611),(50,w630)])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC4 : normGapLP F4 = normGapLP (compLP C4.1 C4.2) := by decide +kernel
def C5 : CertRow := ([],[(2,w371),(482,w378),(2,w379),(482,w392),(2,w393),(2,w400),(482,w423),(482,w426),(2,w431),(2,w454),(412,w478),(2,w486),(444,w487),(2,w495),(2,w514),(2,w521),(2,w550),(444,w611),(2,w629),(522,w630),(2,w689),(2,w707)])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC5 : normGapLP F5 = normGapLP (compLP C5.1 C5.2) := by decide +kernel
def L6s0 : Residual := [(34,w371),(2642,w378),(32,w379),(2640,w392),(34,w393),(34,w400),(2,w409),(2,w411),(2,w418),(2642,w423),(2640,w426),(34,w431),(2,w433),(2,w439),(2,w441),(34,w454),(2,w459),(2,w472),(2120,w478),(2,w479),(34,w486),(2344,w487),(2,w492),(34,w495),(2,w500),(34,w514),(2,w519),(32,w521),(30,w550),(2,w563),(2,w579),(2,w581),(2,w591),(2,w593),(2,w603),(2348,w611),(2,w612),(2,w618),(2,w623),(32,w629)]
def L6s1 : Residual := [(2966,w630),(2,w638),(2,w642),(2,w650),(2,w652),(2,w662),(2,w664),(32,w689),(2,w700),(38,w707)]
def C6 : CertRow := ([(2,w478,w550),(2,w254,w521),(2,w478,w629),(2,w361,w478),(2,w400,w478),(2,w393,w487),(2,w431,w478)],(L6s0 ++ L6s1))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC6 : normGapLP F6 = normGapLP (compLP C6.1 C6.2) := by decide +kernel
def L7s0 : Residual := [(2,w367),(2,w368),(232,w371),(2,w376),(8652,w378),(210,w379),(2,w381),(2,w385),(8626,w392),(228,w393),(232,w400),(2,w402),(30,w409),(28,w411),(2,w417),(30,w418),(8652,w423),(8626,w426),(232,w431),(30,w433),(30,w439),(28,w441),(2,w444),(234,w454),(2,w458),(28,w459),(2,w461),(2,w467),(28,w472),(6470,w478),(26,w479),(2,w484),(234,w486),(7392,w487),(2,w489),(26,w492),(234,w495),(28,w500),(234,w514),(28,w519)]
def L7s1 : Residual := [(208,w521),(2,w525),(2,w527),(2,w538),(182,w550),(2,w558),(28,w563),(2,w573),(28,w579),(26,w581),(30,w591),(30,w593),(28,w603),(7452,w611),(30,w612),(28,w618),(2,w622),(30,w623),(208,w629),(10022,w630),(2,w637),(30,w638),(2,w639),(30,w642),(26,w650),(28,w652),(30,w662),(30,w664),(2,w675),(210,w689),(2,w693),(28,w700),(2,w705),(288,w707),(2,w717),(2,w728)]
def C7 : CertRow := ([(30,w393,w487),(28,w361,w478),(28,w400,w478),(28,w431,w478),(24,w478,w550),(26,w254,w521),(26,w478,w629)],(L7s0 ++ L7s1))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC7 : normGapLP F7 = normGapLP (compLP C7.1 C7.2) := by decide +kernel
def P8s0 : CompList := [(170,w393,w487),(150,w361,w478),(150,w400,w478),(150,w431,w478),(132,w254,w521),(132,w478,w629),(112,w478,w550),(2,w454,w558),(2,w353,w637),(2,w368,w379),(2,w243,w689),(2,w47,w728),(2,w356,w379),(2,w444,w689),(2,w392,w484),(2,w486,w550),(2,w514,w550),(2,w361,w689),(2,w431,w689),(2,w353,w400),(2,w353,w431),(2,w239,w521)]
def P8s1 : CompList := [(2,w246,w521),(2,w454,w629),(2,w514,w629),(2,w107,w707),(2,w393,w521),(2,w339,w495),(2,w400,w454),(2,w361,w495),(2,w278,w707)]
def L8s0 : Residual := [(22,w367),(24,w368),(810,w371),(24,w376),(17434,w378),(708,w379),(22,w381),(22,w385),(2,w386),(2,w389),(17296,w392),(770,w393),(2,w395),(810,w400),(2,w401),(22,w402),(2,w406),(2,w408),(172,w409),(2,w410),(148,w411),(22,w417),(172,w418),(17434,w423),(17300,w426),(812,w431),(172,w433),(172,w439),(2,w440),(148,w441),(2,w442),(24,w444),(2,w446),(822,w454),(2,w455),(24,w458),(152,w459),(24,w461),(24,w467),(2,w468)]
def L8s1 : Residual := [(152,w472),(11816,w478),(130,w479),(20,w484),(832,w486),(14292,w487),(22,w489),(130,w492),(826,w495),(152,w500),(2,w505),(2,w512),(832,w514),(2,w515),(152,w519),(694,w521),(2,w523),(2,w524),(24,w525),(24,w527),(2,w530),(24,w538),(2,w539),(2,w547),(2,w548),(566,w550),(2,w554),(2,w555),(20,w558),(2,w559),(156,w563),(2,w565),(2,w572),(20,w573),(2,w576),(152,w579),(130,w581),(2,w588),(2,w590),(168,w591)]
def L8s2 : Residual := [(2,w592),(172,w593),(152,w603),(2,w604),(2,w608),(14632,w611),(168,w612),(2,w614),(152,w618),(20,w622),(172,w623),(2,w627),(694,w629),(20682,w630),(2,w633),(22,w637),(172,w638),(24,w639),(168,w642),(2,w645),(130,w650),(152,w652),(2,w655),(2,w661),(172,w662),(2,w663),(168,w664),(2,w667),(22,w675),(2,w680),(2,w684),(708,w689),(22,w693),(2,w694),(156,w700),(2,w701),(22,w705),(2,w706),(1110,w707),(2,w709)]
def L8s3 : Residual := [(2,w711),(2,w714),(22,w717),(2,w723),(2,w727),(24,w728)]
def C8 : CertRow := ((P8s0 ++ P8s1),((L8s0 ++ L8s1) ++ (L8s2 ++ L8s3)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC8 : normGapLP F8 = normGapLP (compLP C8.1 C8.2) := by decide +kernel
def P9s0 : CompList := [(458,w393,w487),(388,w431,w478),(386,w361,w478),(386,w400,w478),(330,w254,w521),(330,w478,w629),(256,w478,w550),(18,w368,w379),(18,w47,w728),(20,w376,w495),(18,w246,w489),(16,w454,w558),(16,w514,w538),(16,w353,w637),(18,w444,w689),(20,w107,w707),(20,w393,w521),(18,w339,w495),(16,w239,w521),(16,w246,w521),(16,w454,w629),(16,w514,w629)]
def P9s1 : CompList := [(14,w486,w550),(14,w514,w550),(16,w361,w689),(16,w431,w689),(16,w353,w400),(16,w353,w431),(18,w361,w495),(18,w400,w454),(18,w278,w707),(2,w186,w593),(2,w186,w623),(2,w186,w638),(2,w186,w662),(2,w239,w623),(2,w278,w593),(2,w454,w662),(2,w495,w638),(2,w222,w623),(2,w486,w662)]
def L9s0 : Residual := [(92,w367),(108,w368),(2,w369),(1538,w371),(104,w376),(2,w377),(21516,w378),(1298,w379),(92,w381),(2,w384),(92,w385),(20,w386),(2,w388),(20,w389),(21164,w392),(1384,w393),(2,w394),(20,w395),(2,w398),(1538,w400),(20,w401),(92,w402),(2,w403),(2,w404),(20,w406),(18,w408),(482,w409),(20,w410),(372,w411),(2,w412),(92,w417),(482,w418),(21516,w423),(21164,w426),(1554,w431),(482,w433),(2,w435),(2,w436),(2,w438),(482,w439)]
def L9s1 : Residual := [(18,w440),(372,w441),(20,w442),(108,w444),(20,w446),(2,w449),(2,w452),(1524,w454),(18,w455),(106,w458),(410,w459),(106,w461),(2,w464),(110,w467),(18,w468),(2,w471),(408,w472),(12436,w478),(316,w479),(2,w481),(106,w484),(2,w485),(1586,w486),(16790,w487),(90,w489),(316,w492),(1516,w495),(408,w500),(18,w505),(2,w508),(2,w511),(18,w512),(1590,w514),(18,w515),(410,w519),(1242,w521),(18,w523),(18,w524),(106,w525),(106,w527)]
def L9s2 : Residual := [(2,w528),(18,w530),(74,w538),(16,w539),(2,w543),(18,w547),(16,w548),(2,w549),(942,w550),(16,w554),(18,w555),(74,w558),(18,w559),(2,w562),(440,w563),(16,w565),(18,w572),(76,w573),(2,w574),(18,w576),(2,w578),(408,w579),(2,w580),(316,w581),(2,w582),(2,w584),(2,w587),(20,w588),(2,w589),(18,w590),(440,w591),(18,w592),(468,w593),(2,w596),(2,w597),(2,w598),(2,w599),(410,w603),(20,w604),(2,w607)]
def L9s3 : Residual := [(18,w608),(17706,w611),(440,w612),(18,w614),(410,w618),(2,w619),(2,w621),(76,w622),(464,w623),(2,w625),(20,w627),(1242,w629),(25830,w630),(2,w631),(20,w633),(94,w637),(468,w638),(110,w639),(2,w640),(440,w642),(20,w645),(2,w647),(2,w649),(316,w650),(2,w651),(408,w652),(2,w653),(18,w655),(2,w656),(2,w658),(2,w659),(2,w660),(18,w661),(464,w662),(18,w663),(440,w664),(2,w666),(20,w667),(2,w669),(2,w671)]
def L9s4 : Residual := [(2,w672),(92,w675),(2,w677),(18,w680),(2,w682),(20,w684),(1294,w689),(2,w692),(92,w693),(20,w694),(2,w697),(440,w700),(18,w701),(2,w703),(92,w705),(18,w706),(2300,w707),(2,w708),(18,w709),(18,w711),(20,w714),(92,w717),(18,w723),(20,w727),(108,w728)]
def C9 : CertRow := ((P9s0 ++ P9s1),((L9s0 ++ L9s1) ++ (L9s2 ++ (L9s3 ++ L9s4))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC9 : normGapLP F9 = normGapLP (compLP C9.1 C9.2) := by decide +kernel
def P10s0 : CompList := [(610,w393,w487),(500,w431,w478),(488,w361,w478),(488,w400,w478),(420,w254,w521),(420,w478,w629),(294,w478,w550),(68,w376,w495),(58,w246,w489),(58,w368,w379),(58,w47,w728),(58,w444,w689),(46,w454,w558),(46,w514,w538),(46,w353,w637),(66,w107,w707),(66,w393,w521),(56,w339,w495),(52,w361,w495),(56,w278,w707),(52,w400,w454),(44,w239,w521)]
def P10s1 : CompList := [(44,w246,w521),(44,w454,w629),(44,w514,w629),(44,w361,w689),(44,w431,w689),(44,w353,w400),(44,w353,w431),(34,w486,w550),(34,w514,w550),(2,w355,w381),(12,w186,w623),(12,w186,w593),(12,w186,w638),(12,w186,w662),(12,w332,w563),(12,w278,w593),(12,w361,w700),(12,w495,w638),(12,w222,w623),(12,w486,w662),(2,w368,w381),(2,w31,w728)]
def P10s2 : CompList := [(2,w330,w444),(2,w356,w402),(2,w330,w431),(2,w364,w417),(2,w43,w728),(2,w86,w728),(2,w368,w479),(2,w368,w521),(2,w248,w707),(2,w444,w467),(2,w361,w467),(2,w332,w639),(2,w321,w467),(2,w411,w639),(2,w431,w467),(2,w301,w639),(2,w439,w467),(2,w418,w639)]
def L10s0 : Residual := [(182,w367),(204,w368),(14,w369),(1562,w371),(198,w376),(14,w377),(15734,w378),(1200,w379),(176,w381),(12,w384),(182,w385),(68,w386),(14,w388),(66,w389),(2,w390),(15226,w392),(1286,w393),(12,w394),(66,w395),(2,w396),(18,w398),(1562,w400),(68,w401),(172,w402),(14,w403),(12,w404),(66,w406),(54,w408),(704,w409),(66,w410),(458,w411),(10,w412),(2,w413),(180,w417),(700,w418),(2,w421),(15734,w423),(2,w424),(2,w425),(15226,w426)]
def L10s1 : Residual := [(2,w428),(1614,w431),(704,w433),(14,w435),(12,w436),(12,w438),(700,w439),(54,w440),(466,w441),(66,w442),(214,w444),(2,w445),(66,w446),(14,w449),(2,w450),(12,w452),(1402,w454),(56,w455),(216,w458),(588,w459),(212,w461),(12,w464),(220,w467),(56,w468),(14,w471),(574,w472),(2,w473),(6924,w478),(390,w479),(16,w481),(212,w484),(14,w485),(1584,w486),(11550,w487),(168,w489),(394,w492),(1358,w495),(574,w500),(2,w502),(56,w505)]
def L10s2 : Residual := [(14,w508),(2,w509),(12,w511),(56,w512),(1608,w514),(56,w515),(588,w519),(1146,w521),(56,w523),(56,w524),(216,w525),(216,w527),(12,w528),(56,w530),(2,w532),(2,w534),(2,w536),(2,w537),(124,w538),(44,w539),(2,w540),(2,w541),(2,w542),(14,w543),(2,w544),(58,w547),(44,w548),(14,w549),(786,w550),(44,w554),(56,w555),(124,w558),(58,w559),(2,w560),(14,w562),(636,w563),(44,w565),(2,w567),(2,w568),(2,w569)]
def L10s3 : Residual := [(2,w570),(56,w572),(138,w573),(12,w574),(56,w576),(2,w577),(10,w578),(574,w579),(10,w580),(394,w581),(12,w582),(12,w584),(12,w587),(68,w588),(12,w589),(56,w590),(556,w591),(56,w592),(618,w593),(2,w595),(12,w596),(14,w597),(10,w598),(12,w599),(588,w603),(64,w604),(2,w605),(12,w607),(56,w608),(12770,w611),(556,w612),(56,w614),(2,w617),(588,w618),(14,w619),(12,w621),(138,w622),(618,w623),(2,w624),(16,w625)]
def L10s4 : Residual := [(2,w626),(64,w627),(1150,w629),(18766,w630),(14,w631),(2,w632),(64,w633),(2,w636),(192,w637),(618,w638),(224,w639),(14,w640),(556,w642),(64,w645),(12,w647),(8,w649),(390,w650),(12,w651),(574,w652),(10,w653),(56,w655),(12,w656),(10,w658),(12,w659),(12,w660),(56,w661),(618,w662),(56,w663),(556,w664),(16,w666),(68,w667),(2,w668),(12,w669),(12,w671),(10,w672),(2,w673),(182,w675),(12,w677),(56,w680),(2,w681)]
def L10s5 : Residual := [(12,w682),(2,w683),(68,w684),(2,w685),(1176,w689),(2,w690),(12,w692),(180,w693),(66,w694),(10,w697),(636,w700),(54,w701),(14,w703),(2,w704),(180,w705),(58,w706),(2502,w707),(18,w708),(54,w709),(56,w711),(66,w714),(2,w716),(182,w717),(2,w721),(58,w723),(2,w724),(68,w727),(208,w728),(2,w729),(2,w730),(2,w731),(2,w732),(2,w734)]
def C10 : CertRow := ((P10s0 ++ (P10s1 ++ P10s2)),((L10s0 ++ (L10s1 ++ L10s2)) ++ (L10s3 ++ (L10s4 ++ L10s5))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC10 : normGapLP F10 = normGapLP (compLP C10.1 C10.2) := by decide +kernel
def P11s0 : CompList := [(386,w393,w487),(296,w431,w478),(274,w361,w478),(274,w400,w478),(252,w254,w521),(252,w478,w629),(92,w376,w495),(80,w368,w379),(80,w47,w728),(152,w478,w550),(80,w246,w489),(80,w444,w689),(56,w454,w558),(56,w514,w538),(56,w353,w637),(84,w393,w521),(84,w107,w707),(70,w339,w495),(70,w278,w707),(56,w361,w495),(48,w239,w521),(56,w400,w454)]
def P11s1 : CompList := [(50,w246,w521),(48,w454,w629),(50,w514,w629),(48,w361,w689),(50,w431,w689),(48,w353,w400),(50,w353,w431),(14,w355,w381),(34,w514,w550),(34,w486,w550),(10,w368,w381),(20,w118,w707),(10,w31,w728),(20,w393,w459),(20,w332,w563),(20,w371,w563),(10,w330,w444),(20,w133,w707),(20,w393,w519),(10,w356,w402),(22,w222,w623),(20,w361,w700)]
def P11s2 : CompList := [(20,w400,w700),(22,w514,w638),(10,w368,w521),(10,w99,w707),(10,w86,w728),(10,w248,w707),(10,w339,w527),(8,w364,w417),(8,w43,w728),(8,w321,w467),(8,w411,w639),(8,w361,w467),(8,w439,w467),(8,w332,w639),(8,w418,w639),(8,w431,w467),(8,w301,w639),(6,w330,w431),(2,w401,w519),(2,w118,w728),(2,w368,w459),(2,w368,w519)]
def P11s3 : CompList := [(2,w211,w664),(2,w274,w612),(2,w133,w728),(2,w386,w459),(2,w248,w612),(2,w458,w642),(2,w525,w591),(2,w527,w591)]
def L11s0 : Residual := [(172,w367),(132,w368),(32,w369),(792,w371),(162,w376),(22,w377),(6350,w378),(456,w379),(134,w381),(24,w384),(172,w385),(92,w386),(32,w388),(88,w389),(10,w390),(5942,w392),(460,w393),(24,w394),(88,w395),(10,w396),(48,w398),(792,w400),(92,w401),(130,w402),(32,w403),(24,w404),(2,w405),(88,w406),(62,w408),(530,w409),(84,w410),(256,w411),(14,w412),(10,w413),(2,w414),(166,w417),(514,w418),(10,w421),(6350,w423),(10,w424)]
def L11s1 : Residual := [(10,w425),(5942,w426),(10,w428),(2,w430),(858,w431),(530,w433),(30,w435),(24,w436),(2,w437),(24,w438),(514,w439),(62,w440),(288,w441),(84,w442),(186,w444),(10,w445),(88,w446),(2,w447),(30,w449),(10,w450),(2,w451),(24,w452),(544,w454),(74,w455),(2,w457),(200,w458),(398,w459),(188,w461),(24,w464),(188,w467),(72,w468),(2,w469),(2,w470),(32,w471),(416,w472),(10,w473),(2,w475),(1818,w478),(250,w479),(40,w481)]
def L11s2 : Residual := [(2,w483),(184,w484),(32,w485),(758,w486),(4316,w487),(144,w489),(250,w492),(472,w495),(416,w500),(10,w502),(72,w505),(32,w508),(10,w509),(24,w511),(72,w512),(718,w514),(74,w515),(398,w519),(492,w521),(74,w523),(74,w524),(200,w525),(184,w527),(24,w528),(72,w530),(10,w532),(10,w534),(8,w536),(8,w537),(96,w538),(52,w539),(8,w540),(8,w541),(8,w542),(30,w543),(8,w544),(2,w546),(80,w547),(52,w548),(30,w549)]
def L11s3 : Residual := [(430,w550),(2,w553),(52,w554),(70,w555),(2,w557),(96,w558),(80,w559),(8,w560),(30,w562),(424,w563),(52,w565),(8,w567),(8,w568),(8,w569),(8,w570),(2,w571),(70,w572),(122,w573),(24,w574),(2,w575),(74,w576),(10,w577),(18,w578),(416,w579),(10,w580),(250,w581),(20,w582),(2,w583),(24,w584),(2,w585),(20,w587),(92,w588),(24,w589),(72,w590),(316,w591),(74,w592),(462,w593),(10,w595),(20,w596),(32,w597)]
def L11s4 : Residual := [(10,w598),(20,w599),(2,w600),(402,w603),(74,w604),(10,w605),(24,w607),(72,w608),(2,w609),(5088,w611),(316,w612),(72,w614),(2,w615),(2,w616),(10,w617),(402,w618),(30,w619),(2,w620),(24,w621),(122,w622),(418,w623),(10,w624),(42,w625),(10,w626),(74,w627),(512,w629),(7324,w630),(32,w631),(10,w632),(74,w633),(2,w635),(10,w636),(172,w637),(418,w638),(188,w639),(32,w640),(2,w641),(320,w642),(2,w643),(74,w645)]
def L11s5 : Residual := [(24,w647),(2,w648),(10,w649),(230,w650),(20,w651),(416,w652),(10,w653),(2,w654),(74,w655),(24,w656),(18,w658),(20,w659),(24,w660),(74,w661),(462,w662),(72,w663),(320,w664),(40,w666),(92,w667),(10,w668),(20,w669),(20,w671),(10,w672),(10,w673),(2,w674),(172,w675),(24,w677),(2,w678),(70,w680),(10,w681),(24,w682),(8,w683),(96,w684),(8,w685),(2,w687),(408,w689),(10,w690),(24,w692),(166,w693),(84,w694)]
def L11s6 : Residual := [(14,w697),(424,w700),(62,w701),(2,w702),(32,w703),(8,w704),(162,w705),(80,w706),(1212,w707),(50,w708),(62,w709),(70,w711),(84,w714),(10,w716),(172,w717),(2,w720),(10,w721),(80,w723),(10,w724),(96,w727),(132,w728),(10,w729),(10,w730),(8,w731),(8,w732),(2,w733),(10,w734)]
def C11 : CertRow := (((P11s0 ++ P11s1) ++ (P11s2 ++ P11s3)),((L11s0 ++ (L11s1 ++ L11s2)) ++ ((L11s3 ++ L11s4) ++ (L11s5 ++ L11s6))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC11 : normGapLP F11 = normGapLP (compLP C11.1 C11.2) := by decide +kernel
def P12s0 : CompList := [(98,w393,w487),(42,w368,w379),(42,w47,w728),(42,w356,w379),(40,w444,w454),(42,w514,w637),(56,w254,w521),(23,w355,w381),(56,w478,w629),(66,w431,w478),(40,w107,w707),(40,w393,w521),(24,w495,w538),(50,w361,w478),(24,w243,w689),(30,w521,w563),(24,w486,w558),(30,w339,w495),(50,w400,w478),(22,w246,w521),(18,w278,w472),(22,w514,w629)]
def P12s1 : CompList := [(20,w361,w495),(18,w454,w629),(20,w392,w458),(22,w273,w486),(18,w260,w486),(22,w514,w618),(24,w478,w550),(18,w361,w689),(14,w330,w444),(14,w339,w527),(14,w356,w402),(14,w248,w707),(12,w111,w638),(12,w31,w728),(12,w514,w550),(12,w486,w550),(10,w163,w623),(12,w186,w662),(12,w118,w707),(12,w186,w593),(10,w364,w417),(10,w368,w521)]
def P12s2 : CompList := [(10,w99,w707),(12,w133,w707),(12,w301,w563),(12,w431,w700),(10,w393,w489),(8,w439,w467),(8,w418,w639),(8,w371,w563),(8,w239,w623),(8,w361,w700),(8,w400,w700),(6,w321,w467),(6,w411,w639),(8,w301,w639),(8,w431,w467),(6,w361,w467),(6,w332,w639),(6,w52,w693),(4,w386,w521),(4,w107,w727),(4,w107,w684),(4,w401,w519)]
def P12s3 : CompList := [(4,w248,w612),(4,w401,w521),(4,w527,w591),(4,w386,w459),(2,w271,w623),(2,w211,w664),(2,w461,w638),(2,w525,w591),(2,w99,w728),(3,w31,w708),(2,w81,w694),(2,w75,w728),(2,w386,w489)]
def L12s0 : Residual := [(68,w367),(30,w368),(26,w369),(2,w370),(214,w371),(2,w373),(52,w376),(1220,w378),(72,w379),(36,w381),(20,w384),(68,w385),(38,w386),(2,w387),(26,w388),(48,w389),(10,w390),(1018,w392),(54,w393),(20,w394),(48,w395),(10,w396),(40,w398),(2,w399),(306,w400),(42,w401),(26,w402),(26,w403),(20,w404),(4,w405),(48,w406),(28,w408),(184,w409),(40,w410),(56,w411),(6,w412),(12,w413),(4,w414),(62,w417),(168,w418)]
def L12s1 : Residual := [(2,w419),(12,w421),(1220,w423),(12,w424),(10,w425),(1058,w426),(10,w428),(8,w430),(250,w431),(2,w432),(184,w433),(18,w435),(20,w436),(4,w437),(20,w438),(168,w439),(28,w440),(80,w441),(40,w442),(56,w444),(12,w445),(48,w446),(4,w447),(20,w449),(14,w450),(4,w451),(20,w452),(74,w454),(42,w455),(4,w457),(46,w458),(110,w459),(52,w461),(20,w464),(56,w467),(38,w468),(8,w469),(4,w470),(28,w471),(64,w472)]
def L12s2 : Residual := [(14,w473),(2,w475),(256,w478),(74,w479),(34,w481),(6,w483),(50,w484),(28,w485),(82,w486),(756,w487),(70,w489),(74,w492),(62,w495),(136,w500),(14,w502),(38,w505),(26,w508),(14,w509),(20,w511),(38,w512),(82,w514),(42,w515),(154,w519),(42,w521),(42,w523),(42,w524),(78,w525),(50,w527),(20,w528),(38,w530),(14,w532),(14,w534),(10,w536),(10,w537),(36,w538),(26,w539),(8,w540),(10,w541),(8,w542),(22,w543)]
def L12s3 : Residual := [(10,w544),(6,w546),(44,w547),(26,w548),(22,w549),(58,w550),(6,w553),(26,w554),(30,w555),(6,w557),(36,w558),(44,w559),(8,w560),(2,w561),(22,w562),(68,w563),(26,w565),(10,w567),(6,w568),(10,w569),(8,w570),(6,w571),(30,w572),(26,w573),(20,w574),(2,w575),(42,w576),(10,w577),(14,w578),(136,w579),(2,w580),(74,w581),(12,w582),(4,w583),(20,w584),(4,w585),(12,w587),(48,w588),(18,w589),(38,w590)]
def L12s4 : Residual := [(62,w591),(42,w592),(122,w593),(14,w595),(12,w596),(28,w597),(2,w598),(12,w599),(2,w600),(138,w603),(28,w604),(14,w605),(2,w606),(18,w607),(38,w608),(2,w609),(952,w611),(66,w612),(38,w614),(2,w615),(6,w616),(14,w617),(94,w618),(20,w619),(4,w620),(18,w621),(46,w622),(106,w623),(10,w624),(16,w625),(14,w626),(28,w627),(86,w629),(1316,w630),(26,w631),(14,w632),(28,w633),(8,w635),(10,w636),(34,w637)]
def L12s5 : Residual := [(118,w638),(56,w639),(28,w640),(2,w641),(74,w642),(2,w643),(2,w644),(28,w645),(20,w647),(2,w648),(4,w649),(74,w650),(12,w651),(136,w652),(2,w653),(2,w654),(38,w655),(20,w656),(14,w658),(12,w659),(18,w660),(38,w661),(122,w662),(38,w663),(70,w664),(34,w666),(48,w667),(14,w668),(12,w669),(12,w671),(2,w672),(10,w673),(2,w674),(68,w675),(2,w676),(20,w677),(4,w678),(30,w680),(12,w681),(20,w682)]
def L12s6 : Residual := [(8,w683),(38,w684),(6,w685),(4,w687),(72,w689),(10,w690),(20,w692),(70,w693),(36,w694),(2,w695),(2,w696),(6,w697),(112,w700),(28,w701),(8,w702),(26,w703),(8,w704),(52,w705),(44,w706),(262,w707),(40,w708),(28,w709),(30,w711),(40,w714),(2,w715),(10,w716),(68,w717),(2,w718),(4,w720),(10,w721),(44,w723),(12,w724),(50,w727),(38,w728),(12,w729),(12,w730),(8,w731),(8,w732),(4,w733),(10,w734)]
def L12s7 : Residual := [(2,w735),(2,w736)]
def C12 : CertRow := (((P12s0 ++ P12s1) ++ (P12s2 ++ P12s3)),(((L12s0 ++ L12s1) ++ (L12s2 ++ L12s3)) ++ ((L12s4 ++ L12s5) ++ (L12s6 ++ L12s7))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC12 : normGapLP F12 = normGapLP (compLP C12.1 C12.2) := by decide +kernel
def P13s0 : CompList := [(6,w355,w381),(6,w330,w444),(6,w43,w708),(4,w261,w521),(4,w107,w640),(4,w364,w417),(4,w356,w639),(2,w173,w625),(4,w31,w728),(4,w339,w527),(4,w265,w521),(4,w368,w379),(2,w339,w525),(4,w514,w637),(4,w246,w489),(6,w125,w707),(4,w247,w489),(2,w274,w707),(2,w139,w618),(4,w393,w521),(4,w107,w707),(2,w133,w728)]
def P13s1 : CompList := [(2,w278,w707),(2,w173,w629),(2,w107,w727),(2,w178,w593),(2,w439,w689),(2,w379,w418),(2,w346,w514),(2,w393,w515),(2,w118,w684),(2,w459,w559),(2,w401,w519),(2,w246,w593),(2,w431,w700),(4,w431,w478),(2,w393,w473),(2,w99,w728),(2,w186,w662),(2,w401,w487),(2,w273,w486),(2,w99,w684),(2,w393,w481),(2,w186,w593)]
def P13s2 : CompList := [(2,w146,w707),(2,w386,w487),(2,w175,w630),(2,w403,w478),(2,w431,w689),(2,w248,w523),(2,w70,w727),(2,w392,w689)]
def L13s0 : Residual := [(6,w367),(2,w368),(6,w369),(2,w370),(34,w371),(2,w373),(2,w375),(12,w376),(78,w378),(6,w379),(6,w384),(6,w385),(4,w386),(2,w387),(6,w388),(8,w389),(2,w390),(52,w392),(4,w393),(6,w394),(8,w395),(2,w396),(8,w398),(2,w399),(34,w400),(4,w401),(2,w403),(6,w404),(2,w405),(8,w406),(4,w408),(20,w409),(4,w410),(8,w411),(4,w413),(2,w414),(4,w417),(16,w418),(2,w419),(4,w421)]
def L13s1 : Residual := [(78,w423),(4,w424),(2,w425),(56,w426),(2,w428),(4,w430),(24,w431),(2,w432),(20,w433),(6,w436),(2,w437),(6,w438),(16,w439),(4,w440),(8,w441),(4,w442),(8,w444),(4,w445),(8,w446),(2,w447),(2,w449),(6,w450),(2,w451),(6,w452),(6,w454),(8,w455),(2,w457),(6,w458),(12,w459),(6,w464),(6,w467),(6,w468),(6,w469),(2,w470),(12,w472),(2,w473),(32,w478),(8,w479),(4,w481),(2,w483)]
def L13s2 : Residual := [(6,w484),(6,w486),(48,w487),(4,w489),(8,w492),(10,w495),(12,w500),(6,w502),(6,w505),(6,w508),(6,w509),(6,w511),(6,w512),(10,w514),(4,w515),(16,w519),(6,w521),(4,w523),(8,w524),(6,w525),(2,w527),(6,w528),(6,w530),(6,w532),(6,w534),(4,w536),(4,w537),(8,w538),(4,w539),(2,w540),(4,w541),(2,w542),(4,w543),(4,w544),(4,w546),(8,w547),(4,w548),(4,w549),(4,w550),(4,w553)]
def L13s3 : Residual := [(4,w554),(2,w555),(4,w557),(4,w558),(4,w559),(2,w560),(4,w562),(8,w563),(4,w565),(4,w567),(4,w569),(2,w570),(4,w571),(2,w572),(4,w573),(6,w574),(8,w576),(2,w577),(4,w578),(12,w579),(8,w581),(2,w582),(2,w583),(6,w584),(2,w585),(2,w587),(8,w588),(4,w589),(2,w590),(4,w591),(8,w592),(4,w593),(6,w595),(2,w596),(4,w597),(2,w599),(16,w603),(2,w604),(6,w605),(4,w607)]
def L13s4 : Residual := [(6,w608),(44,w611),(4,w612),(6,w614),(2,w616),(6,w617),(12,w618),(2,w619),(2,w620),(4,w621),(4,w622),(16,w623),(2,w624),(4,w625),(6,w626),(2,w627),(6,w629),(72,w630),(6,w631),(6,w632),(2,w633),(6,w635),(2,w636),(4,w637),(16,w638),(6,w639),(4,w642),(2,w645),(6,w647),(8,w650),(2,w651),(12,w652),(8,w655),(6,w656),(4,w658),(2,w659),(4,w660),(8,w661),(12,w662),(6,w663)]
def L13s5 : Residual := [(4,w664),(4,w666),(8,w667),(6,w668),(2,w669),(2,w671),(2,w673),(6,w675),(2,w676),(6,w677),(2,w678),(2,w680),(4,w681),(6,w682),(2,w683),(4,w684),(2,w687),(6,w689),(2,w690),(2,w691),(6,w692),(4,w694),(2,w695),(4,w696),(12,w700),(4,w701),(4,w702),(6,w703),(2,w704),(4,w705),(8,w706),(4,w707),(4,w709),(2,w711),(4,w714),(2,w715),(2,w716),(6,w717),(2,w718),(2,w720)]
def L13s6 : Residual := [(2,w721),(8,w723),(4,w724),(4,w727),(2,w728),(4,w729),(4,w730),(2,w731),(2,w732),(2,w733),(2,w734),(2,w735),(2,w736)]
def C13 : CertRow := ((P13s0 ++ (P13s1 ++ P13s2)),((L13s0 ++ (L13s1 ++ L13s2)) ++ ((L13s3 ++ L13s4) ++ (L13s5 ++ L13s6))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma checkC13 : normGapLP F13 = normGapLP (compLP C13.1 C13.2) := by decide +kernel
def Certificates : List CertRow := [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13]
lemma gapComparison : normUP FinalPoly = normCert Certificates := by
  change [normGapLP F0,normGapLP F1,normGapLP F2,normGapLP F3,normGapLP F4,normGapLP F5,normGapLP F6,normGapLP F7,normGapLP F8,normGapLP F9,normGapLP F10,normGapLP F11,normGapLP F12,normGapLP F13] =
    [normGapLP (compLP C0.1 C0.2),normGapLP (compLP C1.1 C1.2),normGapLP (compLP C2.1 C2.2),normGapLP (compLP C3.1 C3.2),normGapLP (compLP C4.1 C4.2),normGapLP (compLP C5.1 C5.2),normGapLP (compLP C6.1 C6.2),normGapLP (compLP C7.1 C7.2),normGapLP (compLP C8.1 C8.2),normGapLP (compLP C9.1 C9.2),normGapLP (compLP C10.1 C10.2),normGapLP (compLP C11.1 C11.2),normGapLP (compLP C12.1 C12.2),normGapLP (compLP C13.1 C13.2)]
  rw [checkC0,checkC1,checkC2,checkC3,checkC4,checkC5,checkC6,checkC7,checkC8,checkC9,checkC10,checkC11,checkC12,checkC13]
end HuckelEight

/-!
Coulson comparison, spectral and lattice transport lemmas adapted from
@damred's proof for the six-cell shape
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.lean
which credits @yhay81's four-cell method and @nlhoahiep's formulation.
-/
section

/-! Coulson integral theorem adapted from @yhay81's public four-cell proof
fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace CenterBridge

open scoped BigOperators
open MeasureTheory Filter Topology

lemma coulson_integrable_and_eq (r : ℝ) :
    IntegrableOn (fun t : ℝ => Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2 = Real.pi * |r| := by
  by_cases hr : r = 0
  · subst hr; simp
  set a : ℝ := |r|
  have ha : 0 < a := abs_pos.mpr hr
  have hsq_eq : r ^ 2 = a ^ 2 := (sq_abs r).symm
  simp_rw [hsq_eq]
  let g : ℝ → ℝ := fun t => if t = 0 then 0 else -Real.log (1 + t ^ 2 * a ^ 2) / t + 2 * a * Real.arctan (a * t)
  let g' : ℝ → ℝ := fun t => Real.log (1 + t ^ 2 * a ^ 2) / t ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
    have hd_inner : HasDerivAt (fun x : ℝ => 1 + x ^ 2 * a ^ 2) (2 * t * a ^ 2) t := by
      have h := ((hasDerivAt_pow 2 t).mul_const (a ^ 2)).const_add 1
      simpa [mul_assoc] using h
    have hd_log : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2)) (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2))) t :=
      (hd_inner.log hpos.ne').neg
    have hd_q : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2) / x)
        ((-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2) t :=
      hd_log.div (hasDerivAt_id t) ht0
    have hd_at : HasDerivAt (fun x : ℝ => 2 * a * Real.arctan (a * x))
        (2 * a * (1 / (1 + (a * t) ^ 2) * a)) t := by
      have h := ((Real.hasDerivAt_arctan (a * t)).comp t ((hasDerivAt_id t).const_mul a)).const_mul (2 * a)
      simpa [mul_assoc] using h
    have hsum := hd_q.add hd_at
    have hval : (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2 +
        2 * a * (1 / (1 + (a * t) ^ 2) * a) = g' t := by
      dsimp only [g']
      have hden : 1 + t ^ 2 * a ^ 2 ≠ 0 := hpos.ne'
      have hden' : 1 + (a * t) ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      simp [g, ne_of_gt (show 0 < x from hx)])
  have hg'_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    apply div_nonneg
    · exact Real.log_nonneg (by nlinarith)
    · positivity
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun x : ℝ => a ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.const_mul (a ^ 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hl1 : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      have hl2 : Real.log (1 + t ^ 2 * a ^ 2) ≤ t ^ 2 * a ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t ^ 2 * a ^ 2)]
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)]
      rw [neg_div, neg_neg, div_le_iff₀ ht_pos]
      nlinarith
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => 2 * a * Real.arctan (a * t)) :=
        continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
      simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
    have hsum : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have h0 := h1.add h2
      rw [zero_add] at h0
      exact h0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [g, ne_of_gt (show 0 < t from ht)])
    rw [show Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 by ext x; simp [le_iff_lt_or_eq, eq_comm],
      nhdsWithin_union, tendsto_sup]
    refine ⟨?_, hsum⟩; rw [nhdsWithin_singleton]; simpa [g] using tendsto_pure_nhds g 0
  have htop : Tendsto g atTop (𝓝 (Real.pi * a)) := by
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) atTop (𝓝 0) := by
      have hlo : Tendsto (fun u : ℝ => Real.log u / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine squeeze_zero_norm' ?_ (by
        have hcomp : Tendsto (fun t : ℝ => Real.log (1 + t ^ 2 * a ^ 2) / (1 + t ^ 2 * a ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
          hlo.comp (by
            have : Tendsto (fun t : ℝ => t ^ 2 * a ^ 2) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const (by positivity)
            exact Filter.tendsto_atTop_add_const_left _ 1 this)
        simpa using hcomp.const_mul (a + 1))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have h1pos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
      have hl : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le),
        neg_div, neg_neg]
      have hsq : (1 + t ^ 2 * a ^ 2) ^ (2⁻¹ : ℝ) = Real.sqrt (1 + t ^ 2 * a ^ 2) := by
        rw [← one_div, ← Real.sqrt_eq_rpow]
      rw [hsq, mul_div_assoc', div_le_div_iff₀ ht_pos (Real.sqrt_pos.mpr h1pos)]
      have hrt : Real.sqrt (1 + t ^ 2 * a ^ 2) ≤ (a + 1) * t := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      exact (mul_le_mul_of_nonneg_left hrt hl).trans_eq (by ring)
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) atTop (𝓝 (Real.pi * a)) := by
      have ht : Tendsto (fun t : ℝ => Real.arctan (a * t)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.const_mul_atTop ha)
      have := ht.const_mul (2 * a)
      convert this using 1; ring
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [g, ne_of_gt ht])
  constructor
  · exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nonneg htop
  · have := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg'_nonneg htop
    simpa [g] using this

end CenterBridge
end

section

/-! Generic Gram determinant energy comparison adapted from @yhay81's actual
public four-cell proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace CenterBridge

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

noncomputable def spectralAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map fun z => ‖z‖).sum

lemma spectralAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : spectralAbs B = spectralAbs A := by
  unfold spectralAbs
  rw [← h, Matrix.charpoly_reindex]

lemma spectralAbs_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectralAbs A = ∑ i : ι, |hA.eigenvalues i| := by
  unfold spectralAbs
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Complex.norm_real, Real.norm_eq_abs]

lemma det_one_add_sq_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (1 + ((t ^ 2 : ℝ) : ℂ) • (A * A)).det = ∏ i : ι, ((1 + t ^ 2 * (hA.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star U
  let ev : ι → ℝ := hA.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hA.spectral_theorem
  have hsq : A * A = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
    calc A * A
        = (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) := by
            nth_rw 1 [hspec]; nth_rw 1 [hspec]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (V * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * V := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
  have hM : (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (A * A) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * V := by rw [Matrix.mul_one, hUV]
    rw [hsq]
    calc (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V)
        = U * (1 : Matrix ι ι ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← h1, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
  rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
    Matrix.det_diagonal]

lemma det_one_add_mul_conj_re_ge_one {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    1 ≤ ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ∧
    ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.im = 0 := by
  have hH : (B * Bᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
  let V : Matrix (Fin m) (Fin m) ℂ := star U
  let ev : Fin m → ℝ := hH.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : B * Bᴴ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hH.spectral_theorem
  have hM : (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V := by rw [Matrix.mul_one, hUV]
    calc (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)
        = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← h1, hspec, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
  have hdet : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det =
      ((∏ i : Fin m, (1 + t ^ 2 * ev i) : ℝ) : ℂ) := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
      Matrix.det_diagonal]
    push_cast; rfl
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  exact Finset.one_le_prod fun i _ => by
    have := Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
    nlinarith [sq_nonneg t]

lemma spectralAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    spectralAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    spectralAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) := by
  let H₁ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  let H₂ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  have hh₁ : H₁.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₁, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hh₂ : H₂.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₂, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hlog_eq : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian) (t : ℝ),
      2 * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re =
      ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
    intro B hh t
    set H := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B Bᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
    have hsq : H * H = Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by
      simp [H, Matrix.fromBlocks_multiply]
    have h1 := det_one_add_sq_hermitian hh t
    have h2 : (1 + ((t ^ 2 : ℝ) : ℂ) • (H * H)).det =
        ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2 := by
      rw [hsq]
      have hblk : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) +
          ((t ^ 2 : ℝ) : ℂ) • Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) =
          Matrix.fromBlocks (1 + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)) 0 0 (1 + ((t ^ 2 : ℝ) : ℂ) • (Bᴴ * B)) := by
        ext x y; rcases x with i | j <;> rcases y with k | l <;> simp [Matrix.fromBlocks, Matrix.one_apply]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂]
      have hcomm := Matrix.det_one_add_mul_comm (((t ^ 2 : ℝ) : ℂ) • Bᴴ) B
      rw [Matrix.smul_mul, Matrix.mul_smul] at hcomm
      rw [hcomm]; exact (sq _).symm
    have hre := det_one_add_mul_conj_re_ge_one B t
    have hd_eq : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2 =
        ∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
      have hc : (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2).re =
          (∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ)).re := by
        rw [← h2, h1]
      have hcast : ∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ) =
          ((∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re] at hc
      rw [sq, Complex.mul_re, hre.2, mul_zero, sub_zero] at hc
      rwa [sq]
    rw [show (2 : ℝ) * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re = Real.log (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2) by rw [Real.log_pow]; norm_num, hd_eq, Real.log_prod]
    intro i _; positivity
  have hint_eq' : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian),
      IntegrableOn (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2 =
      Real.pi * spectralAbs (Matrix.fromBlocks 0 B Bᴴ 0) := by
    intro B hh
    have heq : (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) =
        fun t : ℝ => ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) / t ^ 2 := by
      funext t; exact Finset.sum_div _ _ _
    rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).1, ?_⟩
    rw [spectralAbs_eq_sum_abs_eigenvalues hh, Finset.mul_sum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).2
    · intro i _; exact (coulson_integrable_and_eq (hh.eigenvalues i)).1
  have h1 := hint_eq' B₁ hh₁
  have h2 := hint_eq' B₂ hh₂
  have hle : Real.pi * spectralAbs H₁ ≤ Real.pi * spectralAbs H₂ := by
    rw [← h1.2, ← h2.2]
    refine setIntegral_mono_on h1.1 h2.1 measurableSet_Ioi fun t ht => ?_
    rw [← hlog_eq B₁ hh₁ t, ← hlog_eq B₂ hh₂ t]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.log_le_log (by linarith [(det_one_add_mul_conj_re_ge_one B₁ t).1]) (hdet t ht)
  exact le_of_mul_le_mul_left hle Real.pi_pos

end CenterBridge
end

section

/-! Adapted analytic and symmetry proof from @yhay81's actual public four-cell
proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569, with original credit. -/
namespace CenterBridge

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

local instance instDecIsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance


lemma traceAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : traceAbs B = traceAbs A :=
  spectralAbs_reindex_eq e h

lemma traceAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) :=
  spectralAbs_bipartite_le_of_det_le B₁ B₂ hdet

def transCell (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.1 + dx, c.2 + dy)
  invFun c := (c.1 - dx, c.2 - dy)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def transVert (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; simp
  right_inv v := by rcases v with ⟨a, b, s⟩; simp

lemma cellsOf_trans (dx dy : ℤ) (u : ℤ × ℤ × Bool) :
    cellsOf (transVert dx dy u) = (cellsOf u).image (transCell dx dy) := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, transVert, transCell] <;> omega

lemma mem_corners_iff (c : ℤ × ℤ) (u : ℤ × ℤ × Bool) :
    u ∈ corners c ↔ c ∈ cellsOf u := by
  rcases c with ⟨a, b⟩; rcases u with ⟨x, y, s⟩
  cases s <;> simp [corners, cellsOf] <;> omega

lemma traceAbs_perm_eq (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    traceAbs (hamiltonian (H.image fC) (fun x y => θ (fV.symm x) (fV.symm y))) =
    traceAbs (hamiltonian H θ) := by
  have hmem : ∀ u, u ∈ verts H ↔ fV u ∈ verts (H.image fC) := by
    intro u
    simp only [verts, Finset.mem_biUnion, Finset.mem_image, mem_corners_iff]
    constructor
    · rintro ⟨c, hc, hcu⟩
      exact ⟨fC c, ⟨c, hc, rfl⟩, by rw [hcells u]; exact Finset.mem_image_of_mem fC hcu⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, hcu⟩
      rw [hcells u] at hcu
      rcases Finset.mem_image.mp hcu with ⟨c', hc', heq⟩
      exact ⟨c, hc, by rwa [fC.injective heq] at hc'⟩
  let e : verts H ≃ verts (H.image fC) := {
    toFun u := ⟨fV u.1, (hmem u.1).mp u.2⟩
    invFun v := ⟨fV.symm v.1, (hmem (fV.symm v.1)).mpr (by simp [v.2])⟩
    left_inv u := Subtype.ext (by simp)
    right_inv v := Subtype.ext (by simp)
  }
  have hedge : ∀ u v, IsEdge (H.image fC) (fV u) (fV v) ↔ IsEdge H u v := by
    intro u v
    have hinter : (cellsOf u).image fC ∩ (cellsOf v).image fC = (cellsOf u ∩ cellsOf v).image fC := by
      ext d; simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩; exact ⟨a, ⟨ha, by rwa [fC.injective hab] at hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    simp only [IsEdge, fV.injective.ne_iff, hcells u, hcells v, hinter,
      Finset.card_image_of_injective _ fC.injective]
    constructor
    · rintro ⟨hne, hcard, d, hd, hH⟩
      rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hH with ⟨c', hc', heq⟩
      exact ⟨hne, hcard, c, hc, by rwa [fC.injective heq] at hc'⟩
    · rintro ⟨hne, hcard, c, hc, hH⟩
      exact ⟨hne, hcard, fC c, Finset.mem_image_of_mem fC hc, Finset.mem_image_of_mem fC hH⟩
  apply traceAbs_reindex_eq e
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, hamiltonian]
  have h1 : IsEdge (H.image fC) (fV u.1) (fV v.1) ↔ IsEdge H u.1 v.1 := hedge u.1 v.1
  by_cases he : IsEdge H u.1 v.1
  · simp [h1.mpr he, he]
  · simp [mt h1.mp he, he]
end CenterBridge
end


namespace CenterBridge
open CenterClass OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def Bound (H : Finset (ℤ × ℤ)) : Prop :=
  ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) →
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0)

lemma bound_image (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    {H : Finset (ℤ × ℤ)} (h : Bound H) : Bound (H.image fC) := by
  intro θ hθ
  have hi := traceAbs_perm_eq fC fV hcells H (fun x y => θ (fV x) (fV y))
  simp only [Equiv.apply_symm_apply] at hi
  rw [hi, traceAbs_perm_eq fC fV hcells H (fun _ _ => 0)]
  exact h _ (fun x y => hθ (fV x) (fV y))

def rotCell : Equiv.Perm (ℤ × ℤ) where
  toFun := rot
  invFun c := (c.1 + c.2, -c.1)
  left_inv c := by ext <;> simp [rot]
  right_inv c := by ext <;> simp [rot]

def rotVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.2.1-1, v.1+v.2.1 + if v.2.2 then 0 else 1, !v.2.2)
  invFun v := (v.1+v.2.1 + if v.2.2 then 0 else 1, -v.1-1, !v.2.2)
  left_inv v := by rcases v with ⟨a,b,s⟩; cases s <;> simp; omega
  right_inv v := by rcases v with ⟨a,b,s⟩; cases s <;> simp; omega

lemma cellsOf_rot (u : ℤ × ℤ × Bool) :
    cellsOf (rotVert u) = (cellsOf u).image rotCell := by
  rcases u with ⟨a,b,s⟩; cases s <;> ext ⟨x,y⟩ <;>
    simp [cellsOf, rotVert, rotCell, rot] <;> omega

lemma bound_rotate {H : Finset (ℤ × ℤ)} (h : Bound H) (n : ℕ) :
    Bound (H.image (rot^[n])) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ', ← Finset.image_image]
    exact bound_image rotCell rotVert cellsOf_rot ih

lemma bound_forms (h : Bound H8) (p : ℤ × ℤ) (i : Fin 6) :
    Bound ((forms i).image (fun q => p + q)) := by
  have he : (fun q => p + q) = ⇑(transCell p.1 p.2) := by
    funext q; rw [add_comm]; rfl
  rw [he]
  exact bound_image _ _ (cellsOf_trans _ _) (bound_rotate h i.val)

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma bound_reflect {H : Finset (ℤ × ℤ)} (h : Bound H) :
    Bound (H.image Prod.swap) := bound_image swapCell swapVert cellsOf_swap h

end CenterBridge

namespace CenterBridge
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy CenterClass HuckelEight

local instance instEdgeDecision (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

abbrev Site8 := ℤ × ℤ × Bool

def Lv : Fin 13 → Site8
  | ⟨0, _⟩ => (-1,-1,false)
  | ⟨1, _⟩ => (-1,0,false)
  | ⟨2, _⟩ => (-1,1,false)
  | ⟨3, _⟩ => (-1,2,false)
  | ⟨4, _⟩ => (0,-1,false)
  | ⟨5, _⟩ => (0,0,false)
  | ⟨6, _⟩ => (0,1,false)
  | ⟨7, _⟩ => (0,2,false)
  | ⟨8, _⟩ => (1,-1,false)
  | ⟨9, _⟩ => (1,0,false)
  | ⟨10, _⟩ => (1,1,false)
  | ⟨11, _⟩ => (2,-1,false)
  | ⟨12, _⟩ => (2,0,false)

def Rv : Fin 14 → Site8
  | ⟨0, _⟩ => (-1,0,true)
  | ⟨1, _⟩ => (-1,1,true)
  | ⟨2, _⟩ => (-1,2,true)
  | ⟨3, _⟩ => (0,-1,true)
  | ⟨4, _⟩ => (0,0,true)
  | ⟨5, _⟩ => (0,1,true)
  | ⟨6, _⟩ => (0,2,true)
  | ⟨7, _⟩ => (1,-1,true)
  | ⟨8, _⟩ => (1,0,true)
  | ⟨9, _⟩ => (1,1,true)
  | ⟨10, _⟩ => (1,2,true)
  | ⟨11, _⟩ => (2,-1,true)
  | ⟨12, _⟩ => (2,0,true)
  | ⟨13, _⟩ => (2,1,true)

def V8 : Fin 13 ⊕ Fin 14 → Site8
  | Sum.inl i => Lv i
  | Sum.inr j => Rv j

def code8 (v : Site8) : Fin 13 ⊕ Fin 14 :=
  if v = (-1,0,false) then Sum.inl 1 else
  if v = (-1,0,true) then Sum.inr 0 else
  if v = (-1,1,false) then Sum.inl 2 else
  if v = (-1,1,true) then Sum.inr 1 else
  if v = (-1,2,false) then Sum.inl 3 else
  if v = (-1,2,true) then Sum.inr 2 else
  if v = (0,-1,false) then Sum.inl 4 else
  if v = (0,-1,true) then Sum.inr 3 else
  if v = (0,0,false) then Sum.inl 5 else
  if v = (0,0,true) then Sum.inr 4 else
  if v = (0,1,false) then Sum.inl 6 else
  if v = (0,1,true) then Sum.inr 5 else
  if v = (0,2,false) then Sum.inl 7 else
  if v = (0,2,true) then Sum.inr 6 else
  if v = (1,-1,false) then Sum.inl 8 else
  if v = (1,-1,true) then Sum.inr 7 else
  if v = (1,0,false) then Sum.inl 9 else
  if v = (1,0,true) then Sum.inr 8 else
  if v = (1,1,false) then Sum.inl 10 else
  if v = (1,1,true) then Sum.inr 9 else
  if v = (1,2,true) then Sum.inr 10 else
  if v = (2,-1,false) then Sum.inl 11 else
  if v = (2,-1,true) then Sum.inr 11 else
  if v = (2,0,false) then Sum.inl 12 else
  if v = (2,0,true) then Sum.inr 12 else
  if v = (2,1,true) then Sum.inr 13 else
  Sum.inl 0

lemma left8 : Function.LeftInverse code8 V8 := by
  have h : ∀ x : Fin 13 ⊕ Fin 14, code8 (V8 x) = x := by decide
  exact h

lemma V8_mem (x : Fin 13 ⊕ Fin 14) : V8 x ∈ verts H8 := by
  have h : ∀ x : Fin 13 ⊕ Fin 14, V8 x ∈ verts H8 := by decide
  exact h x

lemma V8_card : Fintype.card (Fin 13 ⊕ Fin 14) = (verts H8).card := by decide

noncomputable def equiv8 : Fin 13 ⊕ Fin 14 ≃ verts H8 :=
  Equiv.ofBijective (fun x => ⟨V8 x, V8_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => left8.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact V8_card⟩)

lemma edge_LL (i j : Fin 13) : ¬ IsEdge H8 (Lv i) (Lv j) := by
  have h : ∀ i j : Fin 13, ¬ IsEdge H8 (Lv i) (Lv j) := by decide
  exact h i j
lemma edge_RR (i j : Fin 14) : ¬ IsEdge H8 (Rv i) (Rv j) := by
  have h : ∀ i j : Fin 14, ¬ IsEdge H8 (Rv i) (Rv j) := by decide
  exact h i j
lemma edge_LR (i : Fin 13) (j : Fin 14) : IsEdge H8 (Lv i) (Rv j) ↔ Adj i j=true := by
  have h : ∀ (i : Fin 13) (j : Fin 14), IsEdge H8 (Lv i) (Rv j) ↔ Adj i j=true := by decide
  exact h i j
lemma edge_RL (j : Fin 14) (i : Fin 13) : IsEdge H8 (Rv j) (Lv i) ↔ Adj i j=true := by
  have h : ∀ (i : Fin 13) (j : Fin 14), IsEdge H8 (Rv j) (Lv i) ↔ Adj i j=true := by decide
  exact h i j

end CenterBridge

namespace CenterBridge
open HuckelEight

abbrev Phase8 := Site8 → Site8 → ℝ

/-- Vertex potentials obtained by following the unique path in the selected
spanning tree from (-1,-1,false). The left-to-right phase of a tree edge
is cancelled by its endpoint potentials. -/
noncomputable def gauge8 (θ : Phase8) (v : Site8) : ℝ :=
  if v = (-1,0,false) then -θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)) else
  if v = (-1,0,true) then θ (Lv 0) (Rv 0) + (0) else
  if v = (-1,1,false) then -θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)))) else
  if v = (-1,1,true) then θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))) else
  if v = (-1,2,false) then -θ (Lv 3) (Rv 2) + (θ (Lv 2) (Rv 2) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)))))) else
  if v = (-1,2,true) then θ (Lv 2) (Rv 2) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))))) else
  if v = (0,-1,false) then -θ (Lv 4) (Rv 3) + (θ (Lv 0) (Rv 3) + (0)) else
  if v = (0,-1,true) then θ (Lv 0) (Rv 3) + (0) else
  if v = (0,0,false) then -θ (Lv 5) (Rv 4) + (θ (Lv 1) (Rv 4) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)))) else
  if v = (0,0,true) then θ (Lv 1) (Rv 4) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))) else
  if v = (0,1,false) then -θ (Lv 6) (Rv 5) + (θ (Lv 2) (Rv 5) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)))))) else
  if v = (0,1,true) then θ (Lv 2) (Rv 5) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))))) else
  if v = (0,2,false) then -θ (Lv 7) (Rv 6) + (θ (Lv 3) (Rv 6) + (-θ (Lv 3) (Rv 2) + (θ (Lv 2) (Rv 2) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)))))))) else
  if v = (0,2,true) then θ (Lv 3) (Rv 6) + (-θ (Lv 3) (Rv 2) + (θ (Lv 2) (Rv 2) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))))))) else
  if v = (1,-1,false) then -θ (Lv 8) (Rv 7) + (θ (Lv 4) (Rv 7) + (-θ (Lv 4) (Rv 3) + (θ (Lv 0) (Rv 3) + (0)))) else
  if v = (1,-1,true) then θ (Lv 4) (Rv 7) + (-θ (Lv 4) (Rv 3) + (θ (Lv 0) (Rv 3) + (0))) else
  if v = (1,0,false) then -θ (Lv 9) (Rv 8) + (θ (Lv 5) (Rv 8) + (-θ (Lv 5) (Rv 4) + (θ (Lv 1) (Rv 4) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)))))) else
  if v = (1,0,true) then θ (Lv 5) (Rv 8) + (-θ (Lv 5) (Rv 4) + (θ (Lv 1) (Rv 4) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))))) else
  if v = (1,1,false) then -θ (Lv 10) (Rv 9) + (θ (Lv 6) (Rv 9) + (-θ (Lv 6) (Rv 5) + (θ (Lv 2) (Rv 5) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)))))))) else
  if v = (1,1,true) then θ (Lv 6) (Rv 9) + (-θ (Lv 6) (Rv 5) + (θ (Lv 2) (Rv 5) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))))))) else
  if v = (1,2,true) then θ (Lv 7) (Rv 10) + (-θ (Lv 7) (Rv 6) + (θ (Lv 3) (Rv 6) + (-θ (Lv 3) (Rv 2) + (θ (Lv 2) (Rv 2) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))))))))) else
  if v = (2,-1,false) then -θ (Lv 11) (Rv 11) + (θ (Lv 8) (Rv 11) + (-θ (Lv 8) (Rv 7) + (θ (Lv 4) (Rv 7) + (-θ (Lv 4) (Rv 3) + (θ (Lv 0) (Rv 3) + (0)))))) else
  if v = (2,-1,true) then θ (Lv 8) (Rv 11) + (-θ (Lv 8) (Rv 7) + (θ (Lv 4) (Rv 7) + (-θ (Lv 4) (Rv 3) + (θ (Lv 0) (Rv 3) + (0))))) else
  if v = (2,0,false) then -θ (Lv 12) (Rv 12) + (θ (Lv 9) (Rv 12) + (-θ (Lv 9) (Rv 8) + (θ (Lv 5) (Rv 8) + (-θ (Lv 5) (Rv 4) + (θ (Lv 1) (Rv 4) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0)))))))) else
  if v = (2,0,true) then θ (Lv 9) (Rv 12) + (-θ (Lv 9) (Rv 8) + (θ (Lv 5) (Rv 8) + (-θ (Lv 5) (Rv 4) + (θ (Lv 1) (Rv 4) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))))))) else
  if v = (2,1,true) then θ (Lv 10) (Rv 13) + (-θ (Lv 10) (Rv 9) + (θ (Lv 6) (Rv 9) + (-θ (Lv 6) (Rv 5) + (θ (Lv 2) (Rv 5) + (-θ (Lv 2) (Rv 1) + (θ (Lv 1) (Rv 1) + (-θ (Lv 1) (Rv 0) + (θ (Lv 0) (Rv 0) + (0))))))))) else
  0

noncomputable def flux8 (θ : Phase8) : Fin 8 → ℝ
  | ⟨0, _⟩ => θ (Lv 4) (Rv 4) + gauge8 θ (Lv 4) - gauge8 θ (Rv 4)
  | ⟨1, _⟩ => θ (Lv 5) (Rv 5) + gauge8 θ (Lv 5) - gauge8 θ (Rv 5)
  | ⟨2, _⟩ => θ (Lv 6) (Rv 6) + gauge8 θ (Lv 6) - gauge8 θ (Rv 6)
  | ⟨3, _⟩ => θ (Lv 8) (Rv 8) + gauge8 θ (Lv 8) - gauge8 θ (Rv 8)
  | ⟨4, _⟩ => θ (Lv 9) (Rv 9) + gauge8 θ (Lv 9) - gauge8 θ (Rv 9)
  | ⟨5, _⟩ => θ (Lv 10) (Rv 10) + gauge8 θ (Lv 10) - gauge8 θ (Rv 10)
  | ⟨6, _⟩ => θ (Lv 11) (Rv 12) + gauge8 θ (Lv 11) - gauge8 θ (Rv 12)
  | ⟨7, _⟩ => θ (Lv 12) (Rv 13) + gauge8 θ (Lv 12) - gauge8 θ (Rv 13)

lemma dot_zero8 (φ : Fin 8 → ℝ) : dotVec zeroVec φ = 0 := by
  simp [zeroVec, dotVec]

lemma dot_single0 (φ : Fin 8 → ℝ) : dotVec (1, 0, 0, 0, 0, 0, 0, 0) φ = φ 0 := by
  simp [dotVec]

lemma dot_single1 (φ : Fin 8 → ℝ) : dotVec (0, 1, 0, 0, 0, 0, 0, 0) φ = φ 1 := by
  simp [dotVec]

lemma dot_single2 (φ : Fin 8 → ℝ) : dotVec (0, 0, 1, 0, 0, 0, 0, 0) φ = φ 2 := by
  simp [dotVec]

lemma dot_single3 (φ : Fin 8 → ℝ) : dotVec (0, 0, 0, 1, 0, 0, 0, 0) φ = φ 3 := by
  simp [dotVec]

lemma dot_single4 (φ : Fin 8 → ℝ) : dotVec (0, 0, 0, 0, 1, 0, 0, 0) φ = φ 4 := by
  simp [dotVec]

lemma dot_single5 (φ : Fin 8 → ℝ) : dotVec (0, 0, 0, 0, 0, 1, 0, 0) φ = φ 5 := by
  simp [dotVec]

lemma dot_single6 (φ : Fin 8 → ℝ) : dotVec (0, 0, 0, 0, 0, 0, 1, 0) φ = φ 6 := by
  simp [dotVec]

lemma dot_single7 (φ : Fin 8 → ℝ) : dotVec (0, 0, 0, 0, 0, 0, 0, 1) φ = φ 7 := by
  simp [dotVec]

lemma edge_phase0 (θ : Phase8) (j : Fin 14) (h : Adj 0 j = true) :
    θ (Lv 0) (Rv j) + gauge8 θ (Lv 0) - gauge8 θ (Rv j) =
      dotVec (Vec 0 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 0 j = true → j = 0 ∨ j = 3 := by decide
  rcases hs j h with rfl | rfl
  · exact (sub_self (θ (Lv 0) (Rv 0) + gauge8 θ (Lv 0))).trans (dot_zero8 _).symm
  · exact (sub_self (θ (Lv 0) (Rv 3) + gauge8 θ (Lv 0))).trans (dot_zero8 _).symm

lemma edge_phase1 (θ : Phase8) (j : Fin 14) (h : Adj 1 j = true) :
    θ (Lv 1) (Rv j) + gauge8 θ (Lv 1) - gauge8 θ (Rv j) =
      dotVec (Vec 1 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 1 j = true → j = 0 ∨ j = 1 ∨ j = 4 := by decide
  rcases hs j h with rfl | rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 1) (Rv 0)) (gauge8 θ (Rv 0)))).trans
      (dot_zero8 _).symm
  · exact (sub_self (θ (Lv 1) (Rv 1) + gauge8 θ (Lv 1))).trans (dot_zero8 _).symm
  · exact (sub_self (θ (Lv 1) (Rv 4) + gauge8 θ (Lv 1))).trans (dot_zero8 _).symm

lemma edge_phase2 (θ : Phase8) (j : Fin 14) (h : Adj 2 j = true) :
    θ (Lv 2) (Rv j) + gauge8 θ (Lv 2) - gauge8 θ (Rv j) =
      dotVec (Vec 2 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 2 j = true → j = 1 ∨ j = 2 ∨ j = 5 := by decide
  rcases hs j h with rfl | rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 2) (Rv 1)) (gauge8 θ (Rv 1)))).trans
      (dot_zero8 _).symm
  · exact (sub_self (θ (Lv 2) (Rv 2) + gauge8 θ (Lv 2))).trans (dot_zero8 _).symm
  · exact (sub_self (θ (Lv 2) (Rv 5) + gauge8 θ (Lv 2))).trans (dot_zero8 _).symm

lemma edge_phase3 (θ : Phase8) (j : Fin 14) (h : Adj 3 j = true) :
    θ (Lv 3) (Rv j) + gauge8 θ (Lv 3) - gauge8 θ (Rv j) =
      dotVec (Vec 3 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 3 j = true → j = 2 ∨ j = 6 := by decide
  rcases hs j h with rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 3) (Rv 2)) (gauge8 θ (Rv 2)))).trans
      (dot_zero8 _).symm
  · exact (sub_self (θ (Lv 3) (Rv 6) + gauge8 θ (Lv 3))).trans (dot_zero8 _).symm

lemma edge_phase4 (θ : Phase8) (j : Fin 14) (h : Adj 4 j = true) :
    θ (Lv 4) (Rv j) + gauge8 θ (Lv 4) - gauge8 θ (Rv j) =
      dotVec (Vec 4 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 4 j = true → j = 3 ∨ j = 4 ∨ j = 7 := by decide
  rcases hs j h with rfl | rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 4) (Rv 3)) (gauge8 θ (Rv 3)))).trans
      (dot_zero8 _).symm
  · exact (dot_single0 (flux8 θ)).symm
  · exact (sub_self (θ (Lv 4) (Rv 7) + gauge8 θ (Lv 4))).trans (dot_zero8 _).symm

lemma edge_phase5 (θ : Phase8) (j : Fin 14) (h : Adj 5 j = true) :
    θ (Lv 5) (Rv j) + gauge8 θ (Lv 5) - gauge8 θ (Rv j) =
      dotVec (Vec 5 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 5 j = true → j = 4 ∨ j = 5 ∨ j = 8 := by decide
  rcases hs j h with rfl | rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 5) (Rv 4)) (gauge8 θ (Rv 4)))).trans
      (dot_zero8 _).symm
  · exact (dot_single1 (flux8 θ)).symm
  · exact (sub_self (θ (Lv 5) (Rv 8) + gauge8 θ (Lv 5))).trans (dot_zero8 _).symm

lemma edge_phase6 (θ : Phase8) (j : Fin 14) (h : Adj 6 j = true) :
    θ (Lv 6) (Rv j) + gauge8 θ (Lv 6) - gauge8 θ (Rv j) =
      dotVec (Vec 6 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 6 j = true → j = 5 ∨ j = 6 ∨ j = 9 := by decide
  rcases hs j h with rfl | rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 6) (Rv 5)) (gauge8 θ (Rv 5)))).trans
      (dot_zero8 _).symm
  · exact (dot_single2 (flux8 θ)).symm
  · exact (sub_self (θ (Lv 6) (Rv 9) + gauge8 θ (Lv 6))).trans (dot_zero8 _).symm

lemma edge_phase7 (θ : Phase8) (j : Fin 14) (h : Adj 7 j = true) :
    θ (Lv 7) (Rv j) + gauge8 θ (Lv 7) - gauge8 θ (Rv j) =
      dotVec (Vec 7 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 7 j = true → j = 6 ∨ j = 10 := by decide
  rcases hs j h with rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 7) (Rv 6)) (gauge8 θ (Rv 6)))).trans
      (dot_zero8 _).symm
  · exact (sub_self (θ (Lv 7) (Rv 10) + gauge8 θ (Lv 7))).trans (dot_zero8 _).symm

lemma edge_phase8 (θ : Phase8) (j : Fin 14) (h : Adj 8 j = true) :
    θ (Lv 8) (Rv j) + gauge8 θ (Lv 8) - gauge8 θ (Rv j) =
      dotVec (Vec 8 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 8 j = true → j = 7 ∨ j = 8 ∨ j = 11 := by decide
  rcases hs j h with rfl | rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 8) (Rv 7)) (gauge8 θ (Rv 7)))).trans
      (dot_zero8 _).symm
  · exact (dot_single3 (flux8 θ)).symm
  · exact (sub_self (θ (Lv 8) (Rv 11) + gauge8 θ (Lv 8))).trans (dot_zero8 _).symm

lemma edge_phase9 (θ : Phase8) (j : Fin 14) (h : Adj 9 j = true) :
    θ (Lv 9) (Rv j) + gauge8 θ (Lv 9) - gauge8 θ (Rv j) =
      dotVec (Vec 9 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 9 j = true → j = 8 ∨ j = 9 ∨ j = 12 := by decide
  rcases hs j h with rfl | rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 9) (Rv 8)) (gauge8 θ (Rv 8)))).trans
      (dot_zero8 _).symm
  · exact (dot_single4 (flux8 θ)).symm
  · exact (sub_self (θ (Lv 9) (Rv 12) + gauge8 θ (Lv 9))).trans (dot_zero8 _).symm

lemma edge_phase10 (θ : Phase8) (j : Fin 14) (h : Adj 10 j = true) :
    θ (Lv 10) (Rv j) + gauge8 θ (Lv 10) - gauge8 θ (Rv j) =
      dotVec (Vec 10 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 10 j = true → j = 9 ∨ j = 10 ∨ j = 13 := by decide
  rcases hs j h with rfl | rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 10) (Rv 9)) (gauge8 θ (Rv 9)))).trans
      (dot_zero8 _).symm
  · exact (dot_single5 (flux8 θ)).symm
  · exact (sub_self (θ (Lv 10) (Rv 13) + gauge8 θ (Lv 10))).trans (dot_zero8 _).symm

lemma edge_phase11 (θ : Phase8) (j : Fin 14) (h : Adj 11 j = true) :
    θ (Lv 11) (Rv j) + gauge8 θ (Lv 11) - gauge8 θ (Rv j) =
      dotVec (Vec 11 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 11 j = true → j = 11 ∨ j = 12 := by decide
  rcases hs j h with rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 11) (Rv 11)) (gauge8 θ (Rv 11)))).trans
      (dot_zero8 _).symm
  · exact (dot_single6 (flux8 θ)).symm

lemma edge_phase12 (θ : Phase8) (j : Fin 14) (h : Adj 12 j = true) :
    θ (Lv 12) (Rv j) + gauge8 θ (Lv 12) - gauge8 θ (Rv j) =
      dotVec (Vec 12 j) (flux8 θ) := by
  have hs : ∀ j : Fin 14, Adj 12 j = true → j = 12 ∨ j = 13 := by decide
  rcases hs j h with rfl | rfl
  · exact (sub_eq_zero.mpr (add_neg_cancel_left (θ (Lv 12) (Rv 12)) (gauge8 θ (Rv 12)))).trans
      (dot_zero8 _).symm
  · exact (dot_single7 (flux8 θ)).symm

lemma edge_phase (θ : Phase8) (i : Fin 13) (j : Fin 14) (h : Adj i j = true) :
    θ (Lv i) (Rv j) + gauge8 θ (Lv i) - gauge8 θ (Rv j) =
      dotVec (Vec i j) (flux8 θ) := by
  fin_cases i
  · exact edge_phase0 θ j h
  · exact edge_phase1 θ j h
  · exact edge_phase2 θ j h
  · exact edge_phase3 θ j h
  · exact edge_phase4 θ j h
  · exact edge_phase5 θ j h
  · exact edge_phase6 θ j h
  · exact edge_phase7 θ j h
  · exact edge_phase8 θ j h
  · exact edge_phase9 θ j h
  · exact edge_phase10 θ j h
  · exact edge_phase11 θ j h
  · exact edge_phase12 θ j h

end CenterBridge

namespace CenterBridge
open CenterClass OMA.S_benzenoid_zero_flux_minimises_huckel_energy HuckelEight
open scoped Matrix

/-- The remaining finite matrix inequality, in the fixed phase coordinates. -/
def Det8 : Prop :=
  let B := codedB Adj Vec
  ∀ (φ : Fin 8 → ℝ) (t : ℝ), 0 < t →
    ((1 : Matrix (Fin 13) (Fin 13) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ)).det.re ≤
    ((1 : Matrix (Fin 13) (Fin 13) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B 0 * (B 0)ᴴ)).det.re

theorem bound_of_det8 (hd : Det8) : Bound H8 := by
  intro θ hskew
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge H8 θ (gauge8 θ)]
  let B := codedB Adj Vec
  have hrew : ∀ φ : Fin 8 → ℝ, ∀ θ' : Phase8,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, Adj i j = true → θ' (Lv i) (Rv j) = dotVec (Vec i j) φ) →
      traceAbs (hamiltonian H8 θ') = traceAbs (Matrix.fromBlocks
        (0 : Matrix (Fin 13) (Fin 13) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 14) (Fin 14) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq equiv8
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, equiv8, V8, hamiltonian, edge_LL]
    · change hamiltonian H8 θ' ⟨Lv i, V8_mem (Sum.inl i)⟩ ⟨Rv l, V8_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, edge_LR, B, codedB, phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian H8 θ' ⟨Rv j, V8_mem (Sum.inr j)⟩ ⟨Lv k, V8_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, edge_RL, B, codedB, phaseEntry]
      split_ifs with h
      · rw [hsk' (Lv k) (Rv j), hph' k j h, Complex.star_def, ← Complex.exp_conj]
        congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, equiv8, V8, hamiltonian, edge_RR]
  rw [hrew (flux8 θ) (fun u v => θ u v + gauge8 θ u - gauge8 θ v)
    (fun u v => by rw [hskew v u]; ring) (edge_phase θ)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  exact traceAbs_bipartite_le_of_det_le _ _ (hd (flux8 θ))

theorem H1_of_det8 (hd : Det8) : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro H _ hn f inj hf _ _ θ hθ _
  obtain ⟨p,i,rfl⟩ := classify H hn f inj hf
  exact bound_forms (bound_of_det8 hd) p i θ hθ

end CenterBridge

open CenterBridge HuckelEight in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  apply H1_of_det8
  intro φ t _
  rw [re_det_eight, re_det_eight, detFinalEq]
  exact evalUPR_le_cert φ FinalPoly Certificates (t ^ 2) (sq_nonneg t) gapComparison
