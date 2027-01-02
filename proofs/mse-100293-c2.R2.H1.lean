import OMAReductions.R_mse_100293_c2_R2

-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/453eef3c431d13409b614c21b06aef92c05600f6/reductions/mse-100293-c2.R2.lean
-- Original formalization by @Genbox. Apache-2.0.

/-!
# Neighbors with two possible relative motions

This proves only R2.H1, the exact binary case. The conclusion under the
no-period assumption is a tiling by pairs sharing an edge. There is no
claim here about the ambiguity bound in an arbitrary plane tiling.

* Flat gluings. Directed sides of cells on finitely many sheets carry an
  involution. If crossing, then turning, closes in four steps, the east and
  north moves commute. This gives a periodic tiling.
* Geometry. A balanced boundary subfamily integrates to a crossing potential.
  A whole copy cannot hide in a nonzero exterior level, by the diameter bound.
  Thus the oriented boundary is a simple polygon. Counting links between row
  intervals bounds the total signed turn independently of the tile size.
* Markings. Minimize the library of complete stars. Fixed contacts or opposite
  alternatives give pairs. Two stars give a period. In the remaining case
  there are two possibilities at each boundary unit edge. The matching
  across that edge reverses the whole maximal common seam.
* Endpoints. Each of the two choices contributes its signed turns. Those in
  the interior of seams cancel. At a junction three successive sectors have
  total angle at most four quarter turns. These facts force eight convex
  end occurrences and at most four straight ones. The ordering of local
  event frequencies uses finite counts up to an error linear in box size.
* Diagrams. The permutation circle follows seam ends round the tile.
  The permutation corner goes round a junction. Paired alternatives at
  flexible cuts are recorded by swap. A pattern on one or two sheets suffices
  for a periodic plane tiling. The two exceptional types violate closure of
  the chord vectors. This proves the implication finite_step.
* Finite verification. The table proofs use natural numbers as truth
  tables. Each bit is an assignment to an involution or a permutation of
  the bounded index set. All coverings by representatives, changes of
  labels, rejected assignments and sheet witnesses are checked by the
  kernel. The data are hints only.
-/

open OMA.S_mse_100293_c2 OMA.R_mse_100293_c2_R2
open Finset Relation Function
namespace BinaryAtlas

abbrev V := ℤ × ℤ
abbrev D := Fin 4

def spin (d : D) (x : V) : V := rot90^[d.val] x
def e (d : D) := spin d (1,0)

@[simp] lemma spin_zero (x : V) : spin 0 x = x := rfl

@[simp] lemma spin_one (x : V) : spin 1 x = (-x.2, x.1) := rfl

lemma spin_two (x : V) : spin 2 x = -x := by
  change (-x.1, -x.2) = -(x.1,x.2)
  rfl

lemma spin_sum (d i : D) (x : V) : spin (d+i) x = spin d (spin i x) := by
  rw [spin, Fin.val_add, turn_mod, iterate_add_apply]
  rfl

lemma spin_sub (d : D) (x y : V) : spin d (x-y) = spin d x - spin d y :=
  turn_sub _ _ _

lemma spin_add (d : D) (x y : V) : spin d (x+y) = spin d x + spin d y :=
  turn_add _ _ _

lemma spin_e (d i : D) : spin d (e i) = e (d+i) :=
  (spin_sum _ _ _).symm

@[simp] lemma e_zero : e 0 = (1,0) := rfl
@[simp] lemma e_one : e 1 = (0,1) := by decide +kernel
@[simp] lemma e_two : e 2 = (-1,0) := by decide +kernel
@[simp] lemma e_three : e 3 = (0,-1) := by decide +kernel
@[simp] lemma e_opp (d : D) : e (d + 2) = -e d := by
  rw [add_comm, ← spin_e, spin_two]

lemma adj_iff (x y : V) : Adj x y ↔ ∃ d, y = x + e d := by
  simp only [Adj, abs_eq_max_neg, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  constructor
  · intro h
    by_cases t : y.1 > x.1
    · exact ⟨0, by simp; omega⟩
    by_cases u : y.1 < x.1
    · exact ⟨2, by simp; omega⟩
    by_cases v : y.2 > x.2
    · exact ⟨1, by simp; omega⟩
    exact ⟨3, by simp; omega⟩
  rintro ⟨d,hd⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by fin_cases d <;> decide
  rcases this with rfl | rfl | rfl | rfl <;> simp at hd <;> omega


/-! A state is a sheet, intrinsic cell and intrinsic side. In the developed
    tiling the side in the state always points east. -/

abbrev Flag (P : Finset V) (F : Type) := F × ↥P × D

variable {P : Finset V} {F : Type}

def pivot (q : Flag P F) (d : D) : Flag P F := (q.1, q.2.1, q.2.2 + d)

@[simp] lemma pivot_zero (q : Flag P F) : pivot q 0 = q := by
  simp [pivot]

@[simp] lemma pivot_pivot (q : Flag P F) (i j : D) :
    pivot (pivot q i) j = pivot q (i+j) := by
  simp [pivot, add_assoc]

lemma d_two : (2 : D) + 2 = 0 := by decide

def walk (A : Flag P F → Flag P F) (q : Flag P F) := pivot (A q) 1

def step (A : Flag P F → Flag P F) (i : D) (q : Flag P F) :=
  pivot (A (pivot q i)) (2 - i)

lemma step_back {A : Flag P F → Flag P F} (ha : Involutive A)
    (i : D) (q : Flag P F) : step A (i+2) (step A i q) = q := by
  simp only [step, pivot_pivot, show (2-i)+(i+2) = 0 by rw [← add_assoc,
    sub_add_cancel, d_two], pivot_zero, ha (pivot q i)]
  rw [show i + (2-(i+2)) = 0 by abel, pivot_zero]

def advance {A : Flag P F → Flag P F} (ha : Involutive A) (i : D) :
    Equiv.Perm (Flag P F) where
  toFun := step A i
  invFun := step A (i+2)
  left_inv := step_back ha i
  right_inv q := by
    simpa only [add_assoc, d_two, add_zero] using step_back ha (i+2) q

lemma walk_inj {A : Flag P F → Flag P F} (ha : Involutive A) :
    Injective (walk A) := by
  intro a b e
  have h := congrArg (fun x => pivot x 3) e
  simpa only [walk, pivot_pivot, show (1:D)+3=0 by decide, pivot_zero, ha.injective.eq_iff] using h

lemma advance_commute {A : Flag P F → Flag P F} (ha : Involutive A)
    (flat : ∀ q, (walk A)^[4] q = q) : Commute (advance ha 0) (advance ha 1) := by
  apply Equiv.Perm.ext
  intro q
  have h : walk A (walk A (pivot q 1)) = A (pivot (A q) 3) := by
    apply walk_inj ha
    apply walk_inj ha
    rw [show walk A (walk A (walk A (walk A (pivot q 1)))) = _ from flat (pivot q 1)]
    simp only [walk, ha _, pivot_pivot, show (3:D)+1=0 by decide, pivot_zero]
  change step A 0 (step A 1 q) = step A 1 (step A 0 q)
  simpa only [step, walk, sub_zero, pivot_zero, pivot_pivot, show (2:D)-1=1 by decide,
    show (2:D)+1=3 by decide, show (1:D)+1=2 by decide] using
    congrArg (fun x => pivot x 1) h

lemma develop [Finite F] {A : Flag P F → Flag P F} (ha : Involutive A)
    (flat : ∀ q, (walk A)^[4] q = q) (q₀ : Flag P F) :
    ∃ g : V → Flag P F, (∀ x i, g (x + e i) = step A i (g x)) ∧
      ∃ v : V, v ≠ 0 ∧ ∀ x, g (x+v) = g x := by
  let act := fun x : V => advance ha 0 ^ x.1 * advance ha 1 ^ x.2
  have hom (x y : V) : act (x+y) = act x * act y := by
    simp only [act, Prod.fst_add, Prod.snd_add, zpow_add]
    exact ((advance_commute ha flat).zpow_zpow _ _).mul_mul_mul_comm _ _
  let g := fun x => act x q₀
  refine ⟨g, ?_, ?_⟩
  · intro x i
    change act (x+e i) q₀ = _
    rw [add_comm,hom,Equiv.Perm.mul_apply]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases this with rfl | rfl | rfl | rfl <;> simp [act,g] <;> rfl
  · obtain ⟨u,v,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite g
    refine ⟨u-v,sub_ne_zero.mpr ne, fun x => ?_⟩
    change act (x+(u-v)) q₀ = act x q₀
    rw [show x+(u-v) = (x-v)+u by abel, hom, Equiv.Perm.mul_apply]
    change act (x-v) (g u) = _
    rw [h]
    change act (x-v) (act v q₀) = _
    rw [← Equiv.Perm.mul_apply, ← hom, sub_add_cancel]

/-- Cross a side within one sheet whenever the next cell lies in the tile. -/
def Interior (A : Flag P F → Flag P F) : Prop :=
  ∀ (s : F) (a b : ↥P) (d : D), b.val = a.val + e d →
    A (s,a,d) = (s,b,d+2)

lemma interior_step {A : Flag P F → Flag P F} (inside : Interior A)
    {g : V → Flag P F} (mov : ∀ x i, g (x + e i) = step A i (g x))
    {z : V} {s : F} {a : ↥P} {j : D} (start : g z = (s,a,j))
    (b : ↥P) (adj : Adj a.val b.val) :
    g (z + spin (-j) (b.val-a.val)) = (s,b,j) := by
  obtain ⟨i,hi⟩ := (adj_iff _ _).mp adj
  rw [hi,add_sub_cancel_left,spin_e,mov,start]
  have cp : pivot (s,a,j) (-j+i) = (s,a,i) := by
    simp [pivot,← add_assoc]
  rw [step,cp,inside s a b i hi]
  unfold pivot
  dsimp only
  rw [show i+2+(2-(-j+i))=j by rw [show i+2+(2-(-j+i))=j+(2+2) by abel,d_two,add_zero]]

lemma global_tile (poly : IsPolyomino P)
    {A : Flag P F → Flag P F} (inside : Interior A)
    {g : V → Flag P F} (mov : ∀ x i, g (x + e i) = step A i (g x))
    {z : V} {s : F} {a : ↥P} {j : D} (start : g z = (s,a,j)) (b : ↥P) :
    g (z + spin (-j) (b.val-a.val)) = (s,b,j) := by
  suffices ∀ (y : V), ReflTransGen (fun c d => c ∈ P ∧ d ∈ P ∧ Adj c d) a.val y →
      ∀ hy : y ∈ P, g (z + spin (-j) (y-a.val)) = (s,⟨y,hy⟩,j) from
    this b.val (poly.2 a.val a.property b.val b.property) b.property
  intro y path
  induction path with
  | refl =>
    intro _
    simpa only [sub_self,spin,turn_zero,add_zero] using start
  | @tail x y _ last ih =>
    intro hy
    have h := interior_step inside mov (ih last.1) (⟨y,hy⟩ : ↥P) last.2.2
    rw [add_assoc,← spin_add,show x-a.val+(y-x) = y-a.val by abel] at h
    exact h

lemma develop_marks (poly : IsPolyomino P)
    {A : Flag P F → Flag P F} (inside : Interior A)
    {g : V → Flag P F} (mov : ∀ x i, g (x + e i) = step A i (g x)) :
    let f := fun z => (-(g z).2.2, (g z).2.1)
    ∀ x, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p) := by
  intro f z p
  have h := global_tile poly inside mov
    (show g z = ((g z).1,(g z).2.1,(g z).2.2) from rfl) p
  exact congrArg (fun q => (-q.2.2,q.2.1)) h

def Repeats (P : Finset V) : Prop :=
  ∃ (T : Set (Finset V)) (v : V), v ≠ 0 ∧ (∀ A ∈ T, IsCopy P A) ∧
    (∀ x, ∃! A, A ∈ T ∧ x ∈ A) ∧ (∀ A ∈ T, A.image (· + v) ∈ T)

def Coherent {P : Finset V} (f : V → D × ↥P) : Prop :=
  ∀ x, ∀ p : ↥P, f (x + spin (f x).1 (p.val - (f x).2.val)) = ((f x).1, p)

lemma marks_repeat (poly : IsPolyomino P) {f : V → D × ↥P} (coh : Coherent f)
    {v : V} (nv : v ≠ 0) (per : ∀ x, f (x+v) = f x) : Repeats P := by
  obtain ⟨a,ha⟩ := poly.1
  let M := {z : V // (f z).2.val = a}
  let tile := fun x : M => P.image (fun p => x.val + spin (f x.val).1 (p-a))
  have cv : ∀ z, ∃! x : M, z ∈ tile x := marked_cover ha _ coh
  refine ⟨Set.range tile, v, nv, ?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨(f x.val).1.val, x.val - spin (f x.val).1 a, ?_⟩
    apply image_congr
    intro c _
    dsimp only
    rw [spin_sub]
    unfold spin
    abel
  · intro z
    obtain ⟨x,hx,ux⟩ := cv z
    refine ⟨tile x, ⟨⟨x,rfl⟩,hx⟩, ?_⟩
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    rw [ux y hy]
  · rintro _ ⟨x,rfl⟩
    let y := (⟨x.val+v, by rw [per]; exact x.property⟩ : M)
    refine ⟨y, ?_⟩
    unfold tile
    rw [image_image]
    apply image_congr
    intro c _
    change (x.val+v)+spin (f (x.val+v)).1 (c-a) = _
    rw [per]
    dsimp only [comp_apply]
    abel

/-- Develop any finite flat gluing into a periodic tiling. -/
theorem flat_tiling [Finite F] [Nonempty F] (poly : IsPolyomino P)
    {A : Flag P F → Flag P F} (ha : Involutive A) (inside : Interior A)
    (flat : ∀ q, (walk A)^[4] q = q) : Repeats P := by
  obtain ⟨a,ha'⟩ := poly.1
  obtain ⟨g,mov,v,nv,per⟩ := develop ha flat (Classical.arbitrary F,⟨a,ha'⟩,0)
  exact marks_repeat poly (f := fun z => (-(g z).2.2, (g z).2.1))
    (develop_marks poly inside mov) nv (fun x => by rw [per])


/-! Boundary of one tile. The intrinsic wheel crosses interior sides, leaves
    boundary sides in place, then turns counterclockwise by a quarter. -/

abbrev Face (P : Finset V) := ↥P × D

def out (a : Face P) := a.1.val + e a.2
abbrev Outer (a : Face P) := out a ∉ P
abbrev Rim (P : Finset V) := {a : Face P // Outer a}

def mirror (a : Face P) : Face P :=
  if h : out a ∈ P then (⟨out a,h⟩, a.2+2) else a

def wheel (a : Face P) : Face P := ((mirror a).1,(mirror a).2+1)

lemma mirror_outer (a : Face P) (h : Outer a) : mirror a = a :=
  dif_neg h

lemma mirror_inner (a : Face P) (h : ¬Outer a) :
    mirror a = (⟨out a,not_not.mp h⟩, a.2+2) :=
  dif_pos _

lemma mirror_twice : Involutive (mirror (P:=P)) := by
  intro a
  by_cases h : Outer a
  · simp [mirror_outer a h]
  have hb : out (mirror a) = a.1.val := by
    rw [mirror_inner a h]
    simp [out]
  have hn : ¬Outer (mirror a) := not_not.mpr (hb.symm ▸ a.1.property)
  rw [mirror_inner _ hn]
  ext1
  · exact Subtype.ext hb
  · change (mirror a).2+2 = a.2
    rw [mirror_inner _ h]
    simp only [add_assoc,d_two,add_zero]

lemma wheel_inj : Injective (wheel (P:=P)) := by
  intro a b h
  apply mirror_twice.injective
  exact Prod.ext (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2)

lemma wheel_outer (a : Face P) (h : Outer a) : wheel a = (a.1,a.2+1) := by
  simp [wheel,mirror_outer a h]

lemma wheel_inner (a : Face P) (h : ¬Outer a) :
    (wheel a).1.val = out a ∧ (wheel a).2 = a.2-1 := by
  rw [wheel,mirror_inner a h]
  exact ⟨rfl, by change a.2+2+1 = a.2-1; rw [add_assoc,sub_eq_add_neg]; rfl⟩

lemma face_eq {a b : Face P} (p : a.1.val = b.1.val) (q : a.2 = b.2) : a = b :=
  Prod.ext (Subtype.ext p) q

lemma e_prev (i : D) : e (i-1) = -e (i+1) := by
  rw [← e_opp, add_assoc, sub_eq_add_neg]
  rfl

def start (a : Face P) := 2 • a.1.val + e a.2 - e (a.2+1)
def finish (a : Face P) := 2 • a.1.val + e a.2 + e (a.2+1)

lemma wheel_xy (a : Face P) : start (wheel a) = if Outer a then finish a else start a := by
  by_cases h : Outer a
  · rw [if_pos h,wheel_outer a h]
    simp only [start,finish,add_assoc,show (1:D)+1=2 by decide,e_opp]
    abel
  rw [if_neg h,start,(wheel_inner a h).1,(wheel_inner a h).2,e_prev,sub_add_cancel]
  unfold out start
  abel

open scoped Fin.CommRing

def sector (a : Rim P) : ℕ :=
  if Outer (wheel a.val) then 1 else if Outer (wheel (wheel a.val)) then 2 else 3

lemma sector_range (a : Rim P) : 1 ≤ sector a ∧ sector a ≤ 3 := by
  unfold sector
  split_ifs <;> decide

lemma sector_first (a : Rim P) {i : ℕ} (hi : 0 < i) (h : i < sector a) :
    ¬Outer (wheel^[i] a.val) := by
  unfold sector at h
  split_ifs at h with h1 h2
  · omega
  · obtain rfl : i = 1 := by omega
    exact h1
  rcases show i = 1 ∨ i = 2 by omega with rfl | rfl
  · exact h1
  · exact h2

lemma sector_last (a : Rim P) : Outer (wheel^[sector a] a.val) := by
  unfold sector
  split_ifs with h1 h2
  · exact h1
  · exact h2
  change Outer (wheel (wheel (wheel a.val)))
  apply not_not.mp
  intro h3
  apply a.property
  have h := (wheel (wheel (wheel (wheel a.val)))).1.property
  rw [(wheel_inner _ h3).1,out,(wheel_inner _ h2).1,(wheel_inner _ h2).2,
    out,(wheel_inner _ h1).1,(wheel_inner _ h1).2,out,wheel_outer a.val a.property] at h
  simpa only [out,add_sub_cancel_right,e_prev,← add_assoc,add_right_comm,add_neg_cancel_right] using h

def next (a : Rim P) : Rim P := ⟨_,sector_last a⟩
lemma next_val (a : Rim P) : (next a).val = wheel^[sector a] a.val := rfl

lemma sector_positions (a : Rim P) {i : ℕ} (hi : 0 < i) (h : i ≤ sector a) :
    start (wheel^[i] a.val) = finish a.val ∧
      (wheel^[i] a.val).2 = a.val.2 + 2 - (i : D) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [iterate_succ_apply', wheel_xy, Nat.cast_succ]
    by_cases hz : i = 0
    · subst i
      rw [iterate_zero_apply, if_pos a.property, wheel_outer a.val a.property]
      refine ⟨rfl,?_⟩
      dsimp only
      rw [Nat.cast_zero,zero_add,show (2:D)=1+1 by decide,← add_assoc,add_sub_cancel_right]
    have hk := sector_first a (i:=i) (by omega) h
    rw [if_neg hk,(wheel_inner _ hk).2]
    obtain ⟨hb,hc⟩ := ih (by omega) (by omega)
    rw [hc,← sub_sub]
    exact ⟨hb,rfl⟩

lemma start_next (a : Rim P) : start (next a).val = finish a.val :=
  (sector_positions a (i:=sector a) (sector_range a).1 le_rfl).1

lemma dir_next (a : Rim P) : (next a).val.2 = a.val.2 + 2 - (sector a : D) :=
  (sector_positions a (i:=sector a) (sector_range a).1 le_rfl).2

lemma next_inj : Injective (next (P:=P)) := by
  suffices ∀ a b : Rim P, next a = next b → sector a ≤ sector b by
    intro a b h
    have s := le_antisymm (this a b h) (this b a h.symm)
    have ht := congrArg Subtype.val h
    rw [next_val,next_val,s] at ht
    exact Subtype.ext (wheel_inj.iterate _ ht)
  intro a b h
  by_contra! lt
  have ht := congrArg Subtype.val h
  rw [next_val,next_val,show sector a = sector b + (sector a - sector b) by omega,
      iterate_add_apply] at ht
  have he := wheel_inj.iterate _ ht
  have hp := (sector_range b).1
  apply sector_first a (i:=sector a - sector b) (by omega) (by omega)
  exact he.symm ▸ b.property

noncomputable def around (P : Finset V) : Equiv.Perm (Rim P) :=
  Equiv.ofBijective next ⟨next_inj,Finite.surjective_of_injective next_inj⟩

def edgeFlag (a : F × Rim P) : Flag P F := (a.1,a.2.val)

def stitch (G : F × Rim P → F × Rim P) (q : Flag P F) : Flag P F :=
  if h : Outer q.2 then edgeFlag (G (q.1,⟨q.2,h⟩)) else (q.1,mirror q.2)

lemma stitch_edge (G : F × Rim P → F × Rim P) (a : F × Rim P) :
    stitch G (edgeFlag a) = edgeFlag (G a) := by
  exact dif_pos a.2.property

lemma stitch_inner (G : F × Rim P → F × Rim P) : Interior (stitch G) := by
  intro s a b i h
  have hi : ¬Outer (P:=P) (a,i) := not_not.mpr (show a.val + e i ∈ P from h ▸ b.property)
  simp only [stitch,dif_neg hi,mirror_inner _ hi]
  exact Prod.ext rfl (face_eq h.symm rfl)

lemma stitch_inv {G : F × Rim P → F × Rim P} (hg : Involutive G) : Involutive (stitch G) := by
  intro q
  by_cases h : Outer q.2
  · let a : F × Rim P := (q.1,⟨q.2,h⟩)
    change stitch G (stitch G (edgeFlag a)) = edgeFlag a
    rw [stitch_edge,stitch_edge,hg]
  have nh : ¬Outer (mirror q.2) := by
    apply not_not.mpr
    rw [mirror_inner _ h]
    simp [out]
  simp only [stitch,dif_neg h,dif_neg nh]
  exact Prod.ext rfl (mirror_twice q.2)

lemma walk_inner {G : F × Rim P → F × Rim P} {q : Flag P F} (h : ¬Outer q.2) :
    walk (stitch G) q = (q.1,wheel q.2) := by
  unfold walk
  rw [stitch,dif_neg h]
  rfl

def roundNext (G : F × Rim P → F × Rim P) (a : F × Rim P) := ((G a).1,next (G a).2)

lemma walk_to_next (G : F × Rim P → F × Rim P) (a : F × Rim P) :
    (walk (stitch G))^[sector (G a).2] (edgeFlag a) = edgeFlag (roundNext G a) := by
  generalize hd : G a = b
  have q (i : ℕ) (hi : 0 < i) (hu : i ≤ sector b.2) :
      (walk (stitch G))^[i] (edgeFlag a) = (b.1,wheel^[i] b.2.val) := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      by_cases hz : i = 0
      · subst i
        rw [iterate_zero_apply,iterate_zero_apply,walk,stitch_edge,hd,wheel_outer _ b.2.property]
        rfl
      rw [ih (by omega) (by omega), walk_inner (sector_first b.2 (by omega) hu)]
  rw [roundNext,hd]
  exact q _ (sector_range b.2).1 le_rfl

lemma wheel_square {a : Face P} (h1 : ¬Outer a) (h2 : ¬Outer (wheel a))
    (h3 : ¬Outer (wheel (wheel a))) (h4 : ¬Outer (wheel (wheel (wheel a)))) :
    wheel (wheel (wheel (wheel a))) = a := by
  have hstep {x : Face P} (h : ¬Outer x) : (wheel x).2 = x.2+3 := by
    rw [(wheel_inner x h).2, sub_eq_add_neg]
    rfl
  apply face_eq
  · simp only [(wheel_inner _ h4).1,(wheel_inner _ h3).1,(wheel_inner _ h2).1,
      (wheel_inner _ h1).1,out,hstep h3,hstep h2,hstep h1]
    rw [show a.2 + 3 + 3 + 3 = a.2 + 3 + 2 by rw [add_assoc,show (3:D)+3=2 by decide],
      show a.2 + 3 + 3 = a.2 + 2 by rw [add_assoc,show (3:D)+3=2 by decide], e_opp,e_opp]
    abel
  · simp only [hstep h4,hstep h3,hstep h2,hstep h1, add_assoc]
    rw [show (3:D)+(3+(3+3))=0 by decide,add_zero]

lemma check_edges {G : F × Rim P → F × Rim P} (hg : Involutive G)
    (flat : ∀ a : F × Rim P, (walk (stitch G))^[4] (edgeFlag a) = edgeFlag a) :
    ∀ q, (walk (stitch G))^[4] q = q := by
  let f := walk (stitch G)
  have outer (q) (h : Outer q.2) : f^[4] q = q :=
    flat (q.1,⟨q.2,h⟩)
  have back {q} (h : f^[4] (f q) = f q) : f^[4] q = q :=
    walk_inj (stitch_inv hg) (by
      change f (f^[4] q) = f q
      rw [← iterate_succ_apply' f, iterate_succ_apply, h])
  rintro ⟨s,a⟩
  by_cases h1 : Outer a
  · exact outer _ h1
  by_cases h2 : Outer (wheel a)
  · apply back
    rw [show f (s,a) = (s,wheel a) from walk_inner (q:=(s,a)) h1]
    exact outer _ h2
  by_cases h3 : Outer (wheel (wheel a))
  · apply back
    apply back
    rw [show f (s,a) = (s,wheel a) from walk_inner (q:=(s,a)) h1,
      show f (s,wheel a) = (s,wheel (wheel a)) from walk_inner (q:=(s,wheel a)) h2]
    exact outer _ h3
  by_cases h4 : Outer (wheel (wheel (wheel a)))
  · apply back
    apply back
    apply back
    unfold f
    rw [walk_inner (q:=(s,a)) h1,walk_inner (q:=(s,wheel a)) h2,walk_inner (q:=(s,wheel (wheel a))) h3]
    exact outer _ h4
  change f (f (f (f (s,a)))) = _
  unfold f
  rw [walk_inner (q:=(s,a)) h1,walk_inner (q:=(s,wheel a)) h2,walk_inner (q:=(s,wheel (wheel a))) h3,walk_inner (q:=(s,wheel (wheel (wheel a)))) h4,wheel_square h1 h2 h3 h4]

/-- Costs on arrival. -/
def cost {α : Type} (t : α → α) (w : α → ℕ) (a : α) : ℕ → ℕ
  | 0 => 0
  | n+1 => cost t w a n + w (t^[n+1] a)

def Good {α : Type} (t : α → α) (w : α → ℕ) : Prop :=
  ∀ a, ∃ n, t^[n] a = a ∧ cost t w a n = 4

/-- To glue whole seams, it suffices to test the cycles at their starts.
The other unit edges lie in the interior of seams. -/
theorem glue [Finite F] [Nonempty F] (poly : IsPolyomino P)
    {G : F × Rim P → F × Rim P} (hg : Involutive G)
    {α : Type} (a : α → F × Rim P) (t : α → α) (w : α → ℕ)
    (seams : ∀ i, roundNext G (a i) = a (t i))
    (angles : ∀ i, sector (G (a i)).2 = w (t i))
    (good : Good t w)
    (elsewhere : ∀ q, q ∉ Set.range a →
      roundNext G (roundNext G q) = q ∧
      sector (G (roundNext G q)).2 + sector (G q).2 = 4) :
    Repeats P := by
  apply flat_tiling poly (stitch_inv hg) (stitch_inner G) (check_edges hg ?_)
  intro q
  by_cases h : q ∈ Set.range a
  · obtain ⟨i,rfl⟩ := h
    obtain ⟨n,hn,c⟩ := good i
    have link (k : ℕ) : (walk (stitch G))^[cost t w i k] (edgeFlag (a i)) =
        edgeFlag (a (t^[k] i)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [cost,add_comm,iterate_add_apply,ih,iterate_succ_apply',← angles,
          walk_to_next,seams]
    simpa only [c,hn] using link n
  obtain ⟨r,u⟩ := elsewhere q h
  rw [← u,iterate_add_apply,walk_to_next,walk_to_next,r]

/-! A closed nonempty subfamily of the boundary must be the whole boundary.
We integrate its signed crossings by comparing two coordinate rays. -/

lemma d_cases (i : D) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

def sw (z p : V) : ℤ := if p.1 < 2*z.1 ∧ p.2 < 2*z.2 then 1 else 0

def west (z : V) (a : Face P) : ℤ :=
  if a.1.val.2 = z.2 then
    if a.2 = 0 ∧ a.1.val.1 < z.1 then 1 else if a.2 = 2 ∧ a.1.val.1 ≤ z.1 then -1 else 0
  else 0

def south (z : V) (a : Face P) : ℤ :=
  if a.1.val.1 = z.1 then
    if a.2 = 1 ∧ a.1.val.2 < z.2 then 1 else if a.2 = 3 ∧ a.1.val.2 ≤ z.2 then -1 else 0
  else 0

set_option maxHeartbeats 600000 in
lemma ray_delta (z : V) (a : Face P) :
    west z a - south z a = sw z (start a) - sw z (finish a) := by
  rcases a with ⟨a,i⟩
  rcases d_cases i with rfl | rfl | rfl | rfl <;>
    simp [west,south,sw,start,finish,two_smul,show (1:D)+1=2 by decide,
      show (2:D)+1=3 by decide,show (3:D)+1=0 by decide] <;>
    split_ifs <;> omega

def jump (a : Face P) (x y : V) : ℤ :=
  (if a.1.val = x ∧ out a = y then 1 else 0) -
  (if a.1.val = y ∧ out a = x then 1 else 0)

lemma jump_rev (a : Face P) (x y : V) : jump a y x = -jump a x y := by
  simp [jump]

lemma jump_west (a : Face P) (z : V) : west (z+e 0) a - west z a = jump a z (z+e 0) := by
  rcases a with ⟨a,i⟩
  rcases d_cases i with rfl | rfl | rfl | rfl <;>
    simp [west,jump,out,Prod.ext_iff] <;> split_ifs <;> omega

lemma jump_south (a : Face P) (z : V) : south (z+e 1) a - south z a = jump a z (z+e 1) := by
  rcases a with ⟨a,i⟩
  rcases d_cases i with rfl | rfl | rfl | rfl <;>
    simp [south,jump,out,Prod.ext_iff] <;> split_ifs <;> omega

def Balanced (s : Finset (Rim P)) : Prop :=
  ∀ f : V → ℤ, ∑ a ∈ s, f (start a.val) = ∑ a ∈ s, f (finish a.val)

def pot (s : Finset (Rim P)) (z : V) := ∑ a ∈ s, west z a.val

lemma pot_south {s : Finset (Rim P)} (hs : Balanced s) (z : V) :
    pot s z = ∑ a ∈ s, south z a.val := by
  rw [← sub_eq_zero,pot,← sum_sub_distrib]
  simp only [ray_delta,sum_sub_distrib,hs (sw z),sub_self]

lemma pot_diff {s : Finset (Rim P)} (hs : Balanced s) (x y : V) (adj : Adj x y) :
    pot s y - pot s x = ∑ a ∈ s, jump a.val x y := by
  have horiz (z : V) : pot s (z+e 0) - pot s z = ∑ a ∈ s, jump a.val z (z+e 0) := by
    simp only [pot,← sum_sub_distrib,jump_west]
  have vert (z : V) : pot s (z+e 1) - pot s z = ∑ a ∈ s, jump a.val z (z+e 1) := by
    simp only [pot_south hs,← sum_sub_distrib,jump_south]
  obtain ⟨i,rfl⟩ := (adj_iff x y).mp adj
  rcases d_cases i with rfl | rfl | rfl | rfl
  · exact horiz _
  · exact vert _
  · have b := horiz (x+e 2)
    rw [show x+e 2+e 0=x by rw [show e 2 = -e 0 from e_opp 0]; abel] at b
    rw [← neg_sub,b,← sum_neg_distrib]
    exact sum_congr rfl (fun a _ => (jump_rev _ _ _).symm)
  · have b := vert (x+e 3)
    rw [show x+e 3+e 1=x by rw [show e 3 = -e 1 from e_opp 1]; abel] at b
    rw [← neg_sub,b,← sum_neg_distrib]
    exact sum_congr rfl (fun a _ => (jump_rev _ _ _).symm)

lemma pot_constant {s : Finset (Rim P)} (hs : Balanced s) {x y : V}
    (ad : Adj x y) (same : x ∈ P ↔ y ∈ P) : pot s y = pot s x := by
  rw [← sub_eq_zero,pot_diff hs _ _ ad]
  apply sum_eq_zero
  intro a _
  have hx : ¬(a.val.1.val = x ∧ out a.val = y) := by
    rintro ⟨rfl,rfl⟩
    exact a.property (same.mp a.val.1.property)
  have hy : ¬(a.val.1.val = y ∧ out a.val = x) := by
    rintro ⟨rfl,rfl⟩
    exact a.property (same.mpr a.val.1.property)
  rw [jump,if_neg hx,if_neg hy,sub_zero]

lemma e_injective : Injective e := by
  intro i j h
  rcases d_cases i with rfl | rfl | rfl | rfl <;>
    rcases d_cases j with rfl | rfl | rfl | rfl <;> simp_all

lemma pot_at_edge {s : Finset (Rim P)} (hs : Balanced s) (a : Rim P) :
    pot s (out a.val) - pot s a.val.1.val = if a ∈ s then 1 else 0 := by
  have ad := (adj_iff a.val.1.val (out a.val)).mpr ⟨a.val.2,rfl⟩
  rw [pot_diff hs _ _ ad]
  have step (b : Rim P) : jump b.val a.val.1.val (out a.val) = if a = b then 1 else 0 := by
    have aux : ¬(b.val.1.val = out a.val ∧ out b.val = a.val.1.val) :=
      fun h => a.property (h.1 ▸ b.val.1.property)
    rw [jump,if_neg aux,sub_zero]
    split_ifs with h e' e'
    · rfl
    · apply False.elim
      apply e'
      apply Subtype.ext
      apply face_eq h.1.symm
      apply e_injective
      have d := h.2
      rw [out,out,h.1] at d
      exact (add_left_cancel d).symm
    · subst b
      exact (h ⟨rfl,rfl⟩).elim
    · rfl
  simp only [step,sum_ite_eq]

/-! Direct lattice motions. -/

structure Pose where
  k : D
  b : V
  deriving DecidableEq

namespace Pose

lemma ext {g h : Pose} (hk : g.k = h.k) (hb : g.b = h.b) : g = h := by
  cases g
  cases h
  congr

def put (g : Pose) (x : V) := spin g.k x + g.b

@[simp] lemma spin_origin (d : D) : spin d 0 = 0 := turn_zero _

lemma spin_neg (d : D) (x : V) : spin d (-x) = -spin d x := by
  simpa only [spin_origin,zero_sub] using spin_sub d 0 x

instance : Group Pose where
  one := ⟨0,0⟩
  mul g h := ⟨g.k + h.k, g.put h.b⟩
  inv g := ⟨-g.k,-spin (-g.k) g.b⟩
  mul_assoc g h l := by
    apply ext
    · exact add_assoc _ _ _
    · change spin (g.k + h.k) l.b + (spin g.k h.b + g.b) =
        spin g.k (spin h.k l.b + h.b) + g.b
      rw [spin_sum,spin_add,add_assoc]
  mul_one g := by
    apply ext
    · exact add_zero _
    · change spin g.k 0 + g.b = _
      rw [spin_origin,zero_add]
  one_mul g := by
    apply ext
    · exact zero_add _
    · exact add_zero _
  inv_mul_cancel g := by
    apply ext
    · exact neg_add_cancel _
    · exact add_neg_cancel _

@[simp] lemma ang_one : (1:Pose).k = 0 := rfl
@[simp] lemma ang_mul (f g : Pose) : (f*g).k = f.k + g.k := rfl
@[simp] lemma ang_inv (g : Pose) : g⁻¹.k = -g.k := rfl

@[simp] lemma put_one (x : V) : put 1 x = x := add_zero _
lemma put_mul (f g : Pose) (x : V) : (f*g).put x = f.put (g.put x) := by
  change spin (f.k+g.k) x + (spin f.k g.b + f.b) =
    spin f.k (spin g.k x + g.b) + f.b
  rw [spin_sum,spin_add,add_assoc]

@[simp] lemma unput (g : Pose) (x : V) : g⁻¹.put (g.put x) = x := by
  rw [← put_mul, inv_mul_cancel, put_one]

@[simp] lemma put_unput (g : Pose) (x : V) : g.put (g⁻¹.put x) = x := by
  rw [← put_mul, mul_inv_cancel, put_one]

lemma put_inj (g : Pose) : Injective g.put := (show LeftInverse g⁻¹.put g.put from unput g).injective

lemma put_add (g : Pose) (x y : V) : g.put (x+y) = g.put x + spin g.k y := by
  simp only [put,spin_add,add_right_comm]

lemma put_e (g : Pose) (x : V) (i : D) : g.put (x+e i) = g.put x + e (g.k+i) := by
  rw [put_add,spin_e]

lemma put_diff (g : Pose) (x y : V) : g.put x - g.put y = spin g.k (x-y) := by
  rw [put,put,spin_sub,add_sub_add_right_eq_sub]

def tile (g : Pose) (P : Finset V) := P.image g.put

lemma copy (g : Pose) (P : Finset V) : IsCopy P (g.tile P) := ⟨g.k.val,g.b,rfl⟩

lemma of_copy {B : Finset V} (h : IsCopy P B) : ∃ g : Pose, B = g.tile P := by
  obtain ⟨j,b,rfl⟩ := h
  refine ⟨⟨⟨j%4,Nat.mod_lt _ (by decide)⟩,b⟩,?_⟩
  apply image_congr
  intro x _
  change rot90^[j] x + b = rot90^[j%4] x + b
  rw [turn_mod]

@[simp] lemma tile_one (P : Finset V) : tile 1 P = P := by
  unfold tile
  rw [show put 1 = id from funext put_one,image_id]
lemma tile_mul (f g : Pose) (P : Finset V) : (f*g).tile P = f.tile (g.tile P) := by
  simp only [tile,image_image]
  exact image_congr fun p _ => put_mul f g p

@[simp] lemma put_mem (g : Pose) (x : V) : g.put x ∈ g.tile P ↔ x ∈ P :=
  by
    refine ⟨fun h => ?_,fun h => mem_image_of_mem g.put h⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact g.put_inj he ▸ hy

end Pose

lemma another {x : V} (hx : x ∉ P) (tiles : TilesBy P Set.univ) :
    ∃ g : Pose, x ∈ g.tile P ∧ Disjoint P (g.tile P) := by
  obtain ⟨T,ht,cv⟩ := tiles
  obtain ⟨A,⟨ha,_⟩,_⟩ := cv 0 (Set.mem_univ _)
  obtain ⟨g,rfl⟩ := Pose.of_copy (ht _ ha).1
  obtain ⟨B,⟨hb,hm⟩,_⟩ := cv (g.put x) (Set.mem_univ _)
  obtain ⟨q,rfl⟩ := Pose.of_copy (ht _ hb).1
  refine ⟨g⁻¹*q, (g.put_mem _).mp ?_,disjoint_left.mpr ?_⟩
  · rw [← Pose.tile_mul,mul_inv_cancel_left]
    exact hm
  intro z hz hz'
  have h₁ := (g.put_mem _).mpr hz
  have h₂ := (g.put_mem _).mpr hz'
  rw [← Pose.tile_mul,mul_inv_cancel_left] at h₂
  have e : q.tile P = g.tile P :=
    (cv (g.put z) (Set.mem_univ _)).unique ⟨hb,h₂⟩ ⟨ha,h₁⟩
  exact hx ((g.put_mem _).mp (e ▸ hm))

def radius (x : V) := max |x.1| |x.2|

lemma radius_spin (d : D) (x : V) : radius (spin d x) = radius x := by
  rcases d_cases d with rfl | rfl | rfl | rfl
  · rfl
  · simp [radius,max_comm]
  · simp [radius,spin_two]
  · change max (abs (- -x.2)) (abs (-x.1)) = _
    simp [radius,max_comm]

lemma further (x y : V) : ∃ z, Adj x z ∧ radius (x-y) < radius (z-y) := by
  by_cases h : |x.1-y.1| < |x.2-y.2|
  · by_cases h' : x.2 ≤ y.2
    · refine ⟨x+e 3, (adj_iff _ _).mpr ⟨3,rfl⟩,?_⟩
      simp only [radius,e_three,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at h ⊢
      omega
    refine ⟨x+e 1,(adj_iff _ _).mpr ⟨1,rfl⟩,?_⟩
    simp only [radius,e_one,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at h ⊢
    omega
  by_cases h' : x.1 ≤ y.1
  · refine ⟨x+e 2,(adj_iff _ _).mpr ⟨2,rfl⟩,?_⟩
    simp only [radius,e_two,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at h ⊢
    omega
  refine ⟨x+e 0,(adj_iff _ _).mpr ⟨0,rfl⟩,?_⟩
  simp only [radius,e_zero,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at h ⊢
  omega

def Projected (P : Finset V) (z : V) : Prop :=
  (∃ x ∈ P, x.1 = z.1) ∧ ∃ x ∈ P, x.2 = z.2

lemma projects {s : Finset (Rim P)} (hs : Balanced s) {x : V} (h : x ∈ P ∨ pot s x ≠ 0) :
    Projected P x := by
  rcases h with h|h
  · exact ⟨⟨x,h,rfl⟩,⟨x,h,rfl⟩⟩
  constructor
  · by_contra! hn
    apply h
    rw [pot_south hs]
    apply sum_eq_zero
    intro a _
    exact if_neg (hn _ a.val.1.property)
  by_contra! hn
  apply h
  apply sum_eq_zero
  intro a _
  exact if_neg (hn _ a.val.1.property)

lemma bounded {R : ℤ} (hr : ∀ x ∈ P, ∀ y ∈ P, radius (x-y) ≤ R)
    {x y : V} (hx : Projected P x) (hy : Projected P y) : radius (x-y) ≤ R := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := hx
  obtain ⟨⟨c,hc,hc'⟩,⟨d,hd,hd'⟩⟩ := hy
  apply max_le
  · rw [Prod.fst_sub,← ha',← hc']
    exact (le_max_left _ _).trans (hr a ha c hc)
  · rw [Prod.snd_sub,← hb',← hd']
    exact (le_max_right _ _).trans (hr b hb d hd)

lemma pot_same {s : Finset (Rim P)} (hs : Balanced s) {B : Finset V}
    (poly : IsPolyomino B) (const : ∀ a ∈ B, ∀ b ∈ B, a ∈ P ↔ b ∈ P)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) : pot s y = pot s x := by
  have h := poly.2 x hx y hy
  clear hy
  induction h with
  | refl => rfl
  | @tail a b _ hb ih =>
    exact (pot_constant hs hb.2.2 (const a hb.1 b hb.2.1)).trans ih

lemma pot_out {s : Finset (Rim P)} (hs : Balanced s)
    (poly : IsPolyomino P) (tiles : TilesBy P Set.univ)
    {x : V} (hx : x ∉ P) : pot s x = 0 := by
  by_contra h
  obtain ⟨g,hxg,hg⟩ := another hx tiles
  have fg (z : V) (hz : z ∈ P) : pot s (g.put z) ≠ 0 := by
    have con (a) (ha : a ∈ g.tile P) : a ∉ P := fun hp => disjoint_left.mp hg hp ha
    rw [pot_same hs (PolyPatch.copy_poly poly (g.copy P))
      (fun a ha b hb => iff_of_false (con a ha) (con b hb)) hxg ((g.put_mem _).mpr hz)]
    exact h
  obtain ⟨⟨a,b⟩,hk,hm⟩ := exists_max_image (P ×ˢ P)
    (fun q => radius (q.1-q.2)) (poly.1.product poly.1)
  obtain ⟨ha,hb⟩ := mem_product.mp hk
  obtain ⟨z,hz,hz'⟩ := further (g.put a) (g.put b)
  rw [g.put_diff, radius_spin] at hz'
  have has : Projected P z := by
    apply projects hs
    by_cases h' : z ∈ P
    · exact .inl h'
    right
    have n : g.put a ∉ P := fun h => disjoint_left.mp hg h ((g.put_mem _).mpr ha)
    rw [pot_constant hs hz (iff_of_false n h')]
    exact fg a ha
  exact hz'.not_ge (bounded (R:=radius (a-b))
    (fun u hu v hv => hm (u,v) (mem_product.mpr ⟨hu,hv⟩)) has
    (projects hs (.inr (fg b hb))))

lemma balanced_all (poly : IsPolyomino P) (tiles : TilesBy P Set.univ)
    {s : Finset (Rim P)} (hs : Balanced s) (hn : s.Nonempty) (b : Rim P) : b ∈ s := by
  obtain ⟨a,ha⟩ := hn
  have pa := pot_at_edge hs a
  have pb := pot_at_edge hs b
  rw [pot_out hs poly tiles a.property,if_pos ha] at pa
  have same := pot_same hs poly (fun _ h _ h' => iff_of_true h h') a.val.1.property b.val.1.property
  by_contra h
  rw [pot_out hs poly tiles b.property,if_neg h,same] at pb
  omega

lemma rim_nonempty (poly : IsPolyomino P) : Nonempty (Rim P) := by
  obtain ⟨a,ha,ma⟩ := exists_max_image P Prod.fst poly.1
  refine ⟨⟨(⟨a,ha⟩,0),?_⟩⟩
  intro h
  have t := ma _ h
  simp [out] at t

lemma boundary_tour (poly : IsPolyomino P) (tiles : TilesBy P Set.univ) (a b : Rim P) :
    ∃ n : ℕ, next^[n] a = b := by
  classical
  let s := univ.filter (fun c : Rim P => ∃ n, next^[n] a = c)
  have m (c : Rim P) : c ∈ s ↔ ∃ n, next^[n] a = c := by simp [s]
  have ha : a ∈ s := (m a).mpr ⟨0,rfl⟩
  have hi (c) (hc : c ∈ s) : next c ∈ s := by
    obtain ⟨n,rfl⟩ := (m c).mp hc
    exact (m _).mpr ⟨n+1,iterate_succ_apply' _ _ _⟩
  have hb : Balanced s := fun f => Eq.symm
    (sum_nbij next hi next_inj.injOn
      (surjOn_of_injOn_of_card_le next (fun x h => hi x h) next_inj.injOn le_rfl)
      (fun x _ => (congrArg f (start_next x)).symm))
  exact (m _).mp (balanced_all poly tiles hb ⟨a,ha⟩ b)

lemma before_hit {α : Type} {f : α → α} {a b : α} {n : ℕ} (hn : f^[n] a = b)
    (first : ∀ i, i < n → f^[i] a ≠ b) :
    Set.InjOn (fun i : ℕ => f^[i] a) ↑(range n) := by
  suffices ∀ i j : ℕ, i < j → j < n → f^[i] a ≠ f^[j] a by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (this i j lt (mem_range.mp hj) eq).elim
    · rfl
    exact (this j i gt (mem_range.mp hi) eq.symm).elim
  intro i j hij hj eq
  apply first (n-j+i) (by omega)
  rw [iterate_add_apply,eq,← iterate_add_apply, Nat.sub_add_cancel (by omega),hn]

lemma simple_polygon (poly : IsPolyomino P) (tiles : TilesBy P Set.univ) :
    Injective (fun a : Rim P => start a.val) := by
  intro a b eq
  let h := boundary_tour poly tiles a b
  let n := Nat.find h
  have hn : next^[n] a = b := Nat.find_spec h
  have first : ∀ i < n, next^[i] a ≠ b := fun _ hi => Nat.find_min h hi
  by_contra ne
  have pos : 0 < n := Nat.pos_of_ne_zero fun hz => ne (by rw [hz] at hn; exact hn)
  let seg := (range n).image (fun i => next^[i] a)
  have ha : a ∈ seg := mem_image.mpr ⟨0,mem_range.mpr pos,rfl⟩
  have bal : Balanced seg := by
    intro f
    symm
    rw [← sub_eq_zero,← sum_sub_distrib,sum_image (before_hit hn first)]
    let v := fun i => f (start (next^[i] a).val)
    have e (i : ℕ) : f (finish (next^[i] a).val) = v (i+1) := by
      rw [← start_next,← iterate_succ_apply' next]
    simp only [e]
    change ∑ i ∈ range n, (v (i+1) - v i) = 0
    rw [sum_range_sub]
    unfold v
    rw [hn,iterate_zero_apply,show start a.val = start b.val from eq,sub_self]
  obtain ⟨i,hi,ei⟩ := mem_image.mp (balanced_all poly tiles bal ⟨a,ha⟩ b)
  exact first i (mem_range.mp hi) ei

/-! Count signed turn from one pair of directions. The horizontal edges
    and a single vertical rung per overlap of two row intervals suffice
    for connectivity. -/

def rows (P : Finset V) := P.filter (fun x => x + e 0 ∈ P)

def rungs (P : Finset V) :=
  P.filter (fun x => x + e 1 ∈ P ∧ ¬(x + e 0 ∈ P ∧ x + e 0 + e 1 ∈ P))

lemma all_rungs {f : V → ZMod 2} (east : ∀ x ∈ rows P, f (x+e 0) = f x)
    (north : ∀ x ∈ rungs P, f (x+e 1) = f x) :
    ∀ x ∈ P, x + e 1 ∈ P → f (x+e 1) = f x := by
  intro x hx hx'
  by_contra ne
  let bad := P.filter (fun z => z + e 1 ∈ P ∧ f (z+e 1) ≠ f z)
  obtain ⟨y,hy,hm⟩ := exists_max_image bad Prod.fst ⟨x,mem_filter.mpr ⟨hx,hx',ne⟩⟩
  obtain ⟨hy,hy',hn⟩ := mem_filter.mp hy
  have good : y + e 0 ∈ P ∧ y + e 0 + e 1 ∈ P := by
    by_contra hg
    exact hn (north y (mem_filter.mpr ⟨hy,hy',hg⟩))
  have right : f (y+e 0+e 1) ≠ f (y+e 0) := by
    rw [add_right_comm,east _ (mem_filter.mpr ⟨hy,good.1⟩),
      east _ (mem_filter.mpr ⟨hy',by rw [add_right_comm]; exact good.2⟩)]
    exact hn
  have := hm (y+e 0) (mem_filter.mpr ⟨good.1,good.2,right⟩)
  simp at this

lemma row_connected (poly : IsPolyomino P) {f : V → ZMod 2}
    (east : ∀ x ∈ rows P, f (x+e 0) = f x)
    (north : ∀ x ∈ rungs P, f (x+e 1) = f x) {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    f y = f x := by
  have hor (z) (hz : z ∈ P) (hz' : z+e 0 ∈ P) := east z (mem_filter.mpr ⟨hz,hz'⟩)
  have ver := all_rungs east north
  have reach := poly.2 x hx y hy
  clear hy
  induction reach with
  | refl => rfl
  | @tail a b _ hb ih =>
    apply Eq.trans _ ih
    obtain ⟨ha,hb,adj⟩ := hb
    obtain ⟨i,rfl⟩ := (adj_iff a b).mp adj
    rcases d_cases i with rfl | rfl | rfl | rfl
    · exact hor a ha hb
    · exact ver a ha hb
    · have h : a+e 2+e 0 = a := by rw [show e 2 = -e 0 from e_opp 0]; abel
      exact (h ▸ (hor _ hb (h.symm ▸ ha))).symm
    · have h : a+e 3+e 1 = a := by rw [show e 3 = -e 1 from e_opp 1]; abel
      exact (h ▸ (ver _ hb (h.symm ▸ ha))).symm

lemma row_count (poly : IsPolyomino P) :
    P.card ≤ 1 + (rows P).card + (rungs P).card := by
  obtain ⟨c,hc⟩ := poly.1
  let lift := fun (f : ↥P → ZMod 2) (z : V) => if h : z ∈ P then f ⟨z,h⟩ else 0
  let enc := fun f => (lift f c,
    (fun x : ↥(rows P) => lift f (x.val+e 0) - lift f x.val),
    (fun x : ↥(rungs P) => lift f (x.val+e 1) - lift f x.val))
  have inj : Injective enc := by
    intro f g h
    have h₀ : lift f c = lift g c := (Prod.mk.inj h).1
    let q := fun z => lift f z - lift g z
    have r (x) (hx : x ∈ rows P) : q (x+e 0) = q x := by
      have d := congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 ⟨x,hx⟩
      exact sub_eq_sub_iff_sub_eq_sub.mp d
    have v (x) (hx : x ∈ rungs P) : q (x+e 1) = q x := by
      have d := congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 ⟨x,hx⟩
      exact sub_eq_sub_iff_sub_eq_sub.mp d
    funext z
    have e' := row_connected poly r v hc z.property
    unfold q at e'
    rw [h₀, sub_self, sub_eq_zero] at e'
    simpa only [lift,dif_pos z.property] using e'
  have sz := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,ZMod.card] at sz
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  rwa [pow_add,pow_add,pow_one,mul_assoc]

def highs (P : Finset V) := P.filter (fun x => x+e 0 ∉ P ∧ x+e 1 ∉ P)
def lows (P : Finset V) :=
  P.filter (fun x => x+e 0 ∈ P ∧ x+e 1 ∈ P ∧ x+e 0+e 1 ∉ P)

lemma row_char (P : Finset V) :
    ((highs P).card : ℤ) - (lows P).card =
      P.card - (rows P).card - (rungs P).card := by
  have local_count (z : V) :
      (if z+e 0 ∉ P ∧ z+e 1 ∉ P then (1:ℤ) else 0) -
        (if z+e 0 ∈ P ∧ z+e 1 ∈ P ∧ z+e 0+e 1 ∉ P then 1 else 0) =
      1 - (if z+e 0 ∈ P then 1 else 0) -
        (if z+e 1 ∈ P ∧ ¬(z+e 0 ∈ P ∧ z+e 0+e 1 ∈ P) then 1 else 0) := by
    by_cases x : z+e 0 ∈ P <;> by_cases y : z+e 1 ∈ P <;>
      by_cases w : z+e 0+e 1 ∈ P <;> simp [-e_zero,-e_one,x,y,w]
  have h := sum_congr (s₁:=P) rfl (fun z _ => local_count z)
  simpa only [highs,lows,rows,rungs,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_one] using h

abbrev high (a : Rim P) : Prop := a.val.2 = 0 ∧ sector a = 1
abbrev low (a : Rim P) : Prop := a.val.2 = 1 ∧ sector a = 3

lemma convex_iff (a : Rim P) : sector a = 1 ↔ a.val.1.val + e (a.val.2+1) ∉ P := by
  unfold sector
  rw [wheel_outer _ a.property]
  split_ifs <;> simp_all [Outer,out]

lemma hollow_iff (a : Rim P) : sector a = 3 ↔
    a.val.1.val + e (a.val.2+1) ∈ P ∧ a.val.1.val + e (a.val.2+1) + e a.val.2 ∈ P := by
  have eq : out (wheel a.val) = a.val.1.val + e (a.val.2+1) := by
    rw [wheel_outer _ a.property]; rfl
  unfold sector
  by_cases h : Outer (wheel a.val)
  · have nm : a.val.1.val + e (a.val.2+1) ∉ P := eq ▸ h
    simp [h,nm]
  have hm : a.val.1.val + e (a.val.2+1) ∈ P := eq ▸ not_not.mp h
  have eq' : out (wheel (wheel a.val)) = a.val.1.val + e (a.val.2+1) + e a.val.2 := by
    rw [out,(wheel_inner _ h).1,(wheel_inner _ h).2,eq,wheel_outer _ a.property]
    simp
  rw [if_neg h]
  simp only [Outer,eq',hm,true_and]
  split_ifs <;> tauto

lemma high_count (P : Finset V) : (univ.filter (high (P:=P))).card = (highs P).card := by
  apply card_bij (fun a _ => a.val.1.val)
  · intro a ha
    obtain ⟨i,h⟩ := (mem_filter.mp ha).2
    have h1 := a.property
    have h2 := (convex_iff a).mp h
    unfold Outer out at h1
    rw [i] at h1
    rw [i,zero_add] at h2
    exact mem_filter.mpr ⟨a.val.1.property,h1,h2⟩
  · intro a ha b hb eq
    exact Subtype.ext (face_eq eq ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm))
  intro z hz
  obtain ⟨h,hx,hy⟩ := mem_filter.mp hz
  let a := (⟨(⟨z,h⟩,0),hx⟩ : Rim P)
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,rfl,(convex_iff _).mpr hy⟩,rfl⟩

lemma low_count (P : Finset V) : (univ.filter (low (P:=P))).card = (lows P).card := by
  apply card_bij (fun a _ => a.val.1.val - e 0)
  · intro a ha
    obtain ⟨i,h⟩ := (mem_filter.mp ha).2
    have h1 := a.property
    have h2 := (hollow_iff a).mp h
    unfold Outer out at h1
    rw [i] at h1
    rw [i,show (1:D)+1=2 by decide,show e 2 = -e 0 from e_opp 0,← sub_eq_add_neg] at h2
    refine mem_filter.mpr ⟨h2.1, ?_, h2.2,?_⟩
    · rw [sub_add_cancel]; exact a.val.1.property
    rw [sub_add_cancel]; exact h1
  · intro a ha b hb eq
    exact Subtype.ext (face_eq (sub_left_inj.mp eq) ((mem_filter.mp ha).2.1.trans
      (mem_filter.mp hb).2.1.symm))
  intro z hz
  obtain ⟨h,hx,hy,hxy⟩ := mem_filter.mp hz
  let a := (⟨(⟨z+e 0,hx⟩,1),hxy⟩ : Rim P)
  have har : a.val.1.val + e (a.val.2+1) = z := by
    change z+e 0+e 2=z
    rw [show e 2 = -e 0 from e_opp 0]; abel
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,rfl,(hollow_iff a).mpr ?_⟩,add_sub_cancel_right _ _⟩
  rw [har]
  exact ⟨h,hy⟩

def turn (a : Rim P) : ℤ := 2 - sector a
def angle (i : D) : ℤ := (i+3).val

lemma turn_account (a : Rim P) : turn a = angle (next a).val.2 - angle a.val.2 +
    4 * ((if high a then 1 else 0) - (if low a then 1 else 0)) := by
  have s := sector_range a
  unfold turn high low
  rw [dir_next]
  rcases d_cases a.val.2 with d|d|d|d <;>
    rcases show sector a = 1 ∨ sector a = 2 ∨ sector a = 3 by omega with h|h|h <;>
    rw [d,h] <;> decide +kernel

theorem turn_bound (poly : IsPolyomino P) :
    ∃ t : ℤ, t ≤ 1 ∧ (∑ a : Rim P, turn a) = 4*t := by
  refine ⟨((highs P).card : ℤ) - (lows P).card,?_,?_⟩
  · rw [row_char]
    have h := row_count poly
    omega
  have shift : (∑ a : Rim P, angle (next a).val.2) = ∑ a : Rim P, angle a.val.2 :=
    Equiv.sum_comp (around P) (fun a => angle a.val.2)
  simp only [turn_account,sum_add_distrib,sum_sub_distrib,shift,sub_self,zero_add,
    ← mul_sum,sum_boole,high_count,low_count]

/-! Coherent plane markings and their finite libraries of stars. -/

abbrev Mark (P : Finset V) := V → D × ↥P
abbrev View (P : Finset V) := Rim P → D × ↥P

def readAt (f : Mark P) (x : V) : Pose :=
  ⟨(f x).1, x - spin (f x).1 (f x).2.val⟩

lemma head_put (f : Mark P) (x : V) (y : V) :
    (readAt f x).put y = x + spin (f x).1 (y - (f x).2.val) := by
  simp only [readAt,Pose.put,spin_sub]
  abel

lemma read_mem (f : Mark P) (x : V) : x ∈ (readAt f x).tile P := by
  apply mem_image.mpr
  exact ⟨(f x).2.val,(f x).2.property,by rw [head_put,sub_self,Pose.spin_origin,add_zero]⟩

lemma pose_at_cell {g h : Pose} (u : g.k = h.k) {x : V} (v : g.put x = h.put x) : g = h := by
  apply Pose.ext u
  rw [Pose.put,Pose.put,u] at v
  exact add_left_cancel v

lemma read_eq {f : Mark P} {x : V} {g : Pose} {p : ↥P}
    (px : g.put p.val = x) (atx : f x = (g.k,p)) : readAt f x = g := by
  apply pose_at_cell (x:=p.val) (congrArg Prod.fst atx)
  rw [head_put,atx]
  simp only [sub_self,Pose.spin_origin,add_zero,px]

def star (f : Mark P) (z : V) : View P := fun a =>
  let r := f ((readAt f z).put (out a.val))
  (r.1 - (f z).1, r.2)

def optionAt (a : Rim P) (s : View P) : Pose :=
  ⟨(s a).1, out a.val - spin (s a).1 (s a).2.val⟩

lemma reads_pair (f : Mark P) (x : V) (a : Rim P) :
    readAt f x * optionAt a (star f x) = readAt f ((readAt f x).put (out a.val)) := by
  let y := (readAt f x).put (out a.val)
  let h := optionAt a (star f x)
  have ang : (readAt f x * h).k = (readAt f y).k := by
    change (f x).1 + ((f y).1 - (f x).1) = _
    rw [add_sub_cancel]
    rfl
  apply pose_at_cell (x:=(f y).2.val) ang
  have v : h.put (f y).2.val = out a.val := add_sub_cancel _ _
  rw [Pose.put_mul,v,head_put f y]
  simp only [sub_self,Pose.spin_origin,add_zero]
  rfl

noncomputable def library (f : Mark P) : Finset (View P) := by
  classical
  exact univ.filter (fun s => ∃ z, star f z = s)

@[simp] lemma mem_library (f : Mark P) (s : View P) :
    s ∈ library f ↔ ∃ z, star f z = s := by
  classical
  simp [library]

lemma star_mem (f : Mark P) (z : V) : star f z ∈ library f :=
  (mem_library _ _).mpr ⟨z,rfl⟩

def moveMark (f : Mark P) (v : V) : Mark P := fun x => f (x+v)
lemma move_coh {f : Mark P} (h : Coherent f) (v : V) : Coherent (moveMark f v) := by
  intro x p
  unfold moveMark
  rw [add_right_comm,h]

lemma move_star (f : Mark P) (x v : V) : star (moveMark f v) x = star f (x+v) := by
  funext a
  simp only [star,head_put,moveMark]
  rw [add_right_comm x _ v]

lemma star_limit {K : Finset (View P)}
    (hb : ∀ W : Finset V, ∃ f : Mark P, Coherent f ∧ ∀ x ∈ W, star f x ∈ K) :
    ∃ f : Mark P, Coherent f ∧ library f ⊆ K := by
  classical
  choose f cf ok using hb
  obtain ⟨g,hg⟩ := rado_selection (β := fun _ : V => D × ↥P) f
  refine ⟨g,?_,?_⟩
  · intro x p
    let z := x + spin (g x).1 (p.val-(g x).2.val)
    obtain ⟨W,_,e⟩ := hg {x,z}
    apply (e z (by simp)).trans
    unfold z
    rw [e x (by simp),cf]
  intro s hs
  obtain ⟨x,rfl⟩ := (mem_library g _).mp hs
  let loc := fun a : Rim P => (readAt g x).put (out a.val)
  let B := insert x (univ.image loc)
  obtain ⟨W,sub,agree⟩ := hg B
  have hx : x ∈ B := mem_insert_self _ _
  have he : star g x = star (f W) x := by
    funext a
    have u := agree (loc a) (mem_insert_of_mem (mem_image_of_mem loc (mem_univ a)))
    unfold star
    unfold loc at u
    rw [u]
    simp only [head_put,agree x hx]
  rw [he]
  exact ok W x (sub hx)

def Recurrent (f : Mark P) : Prop :=
  ∀ s ∈ library f, ∃ W : Finset V, ∀ v : V, ∃ x ∈ W, star f (x+v) = s

lemma recurrent_sub {f : Mark P} (h : Coherent f) :
    ∃ g : Mark P, Coherent g ∧ library g ⊆ library f ∧ Recurrent g := by
  classical
  have exist : ∃ n : ℕ, ∃ g : Mark P,
      Coherent g ∧ library g ⊆ library f ∧ (library g).card = n :=
    ⟨_,f,h,Subset.rfl,rfl⟩
  obtain ⟨g,cg,sub,sz⟩ := Nat.find_spec exist
  refine ⟨g,cg,sub,fun s hs => ?_⟩
  by_contra! hn
  have local_ok (W : Finset V) :
      ∃ u : Mark P, Coherent u ∧ ∀ x ∈ W, star u x ∈ (library g).erase s := by
    obtain ⟨v,hv⟩ := hn W
    refine ⟨moveMark g v,move_coh cg v,fun x hx => ?_⟩
    rw [move_star]
    exact mem_erase.mpr ⟨hv x hx,star_mem _ _⟩
  obtain ⟨u,cu,su⟩ := star_limit local_ok
  have small := (card_le_card su).trans_lt (card_erase_lt_of_mem hs)
  exact Nat.find_min exist (small.trans_eq sz)
    ⟨u,cu,su.trans ((erase_subset s _).trans sub),rfl⟩

structure Floor (P : Finset V) where
  m : Mark P
  coh : Coherent m
  recurs : Recurrent m

namespace Floor
variable (T : Floor P)

def loc : Set Pose := Set.range (readAt T.m)

lemma here (x : V) : readAt T.m x ∈ T.loc := ⟨x,rfl⟩

lemma reads {g : Pose} (hg : g ∈ T.loc) (p : ↥P) :
    T.m (g.put p.val) = (g.k,p) := by
  obtain ⟨x,rfl⟩ := hg
  rw [head_put]
  exact T.coh x p

lemma unique {g : Pose} (hg : g ∈ T.loc) {x : V} (hx : x ∈ g.tile P) :
    readAt T.m x = g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact read_eq rfl (T.reads hg ⟨z,hz⟩)

lemma cover (x : V) : ∃! g, g ∈ T.loc ∧ x ∈ g.tile P :=
  ⟨readAt T.m x, ⟨T.here _,read_mem _ _⟩, fun _ h => (T.unique h.1 h.2).symm⟩

lemma separate {g h : Pose} (hg : g ∈ T.loc) (hh : h ∈ T.loc) (ne : g ≠ h) :
    Disjoint (g.tile P) (h.tile P) :=
  disjoint_left.mpr (fun _ a b => ne ((T.unique hg a).symm.trans (T.unique hh b)))

def evt (h : Pose) : Set Pose := {g | g ∈ T.loc ∧ g*h ∈ T.loc}

noncomputable def opts (a : Rim P) : Finset Pose := (library T.m).image (optionAt a)

lemma opt_at (a : Rim P) (x : V) : optionAt a (star T.m x) ∈ T.opts a :=
  mem_image_of_mem _ (star_mem _ _)

lemma leads (a : Rim P) (x : V) : readAt T.m x ∈ T.evt (optionAt a (star T.m x)) :=
  ⟨T.here x,by rw [reads_pair]; exact T.here _⟩

lemma coding {g h : Pose} (a : Rim P) (hg : g ∈ T.evt h) (ho : out a.val ∈ h.tile P)
    {x : V} (hx : readAt T.m x = g) : optionAt a (star T.m x) = h := by
  apply mul_left_cancel (a:=g)
  rw [← hx,reads_pair]
  rw [hx]
  apply T.unique hg.2
  rw [Pose.tile_mul,Pose.put_mem]
  exact ho

lemma placed (a : Rim P) (s : View P) : out a.val ∈ (optionAt a s).tile P := by
  apply mem_image.mpr
  exact ⟨(s a).2.val,(s a).2.property,add_sub_cancel _ _⟩

lemma possible (a : Rim P) (h : Pose) :
    h ∈ T.opts a ↔ out a.val ∈ h.tile P ∧ (T.evt h).Nonempty := by
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨x,rfl⟩ := (mem_library _ _).mp hs
    exact ⟨placed _ _,_,T.leads a x⟩
  rintro ⟨ho,g,hg⟩
  obtain ⟨x,hx⟩ := hg.1
  exact T.coding a hg ho hx ▸ T.opt_at a x

lemma evt_spec {a : Rim P} {h : Pose} (hh : h ∈ T.opts a) (x : V) :
    readAt T.m x ∈ T.evt h ↔ optionAt a (star T.m x) = h := by
  refine ⟨fun hg => T.coding a hg ((T.possible a h).mp hh).1 rfl,?_⟩
  rintro rfl
  exact T.leads a x

lemma relative_disjoint {a : Rim P} {h : Pose} (hh : h ∈ T.opts a) :
    Disjoint P (h.tile P) := by
  obtain ⟨ho,g,hg⟩ := (T.possible a h).mp hh
  have hn : g ≠ g*h := by
    intro e
    have : h = 1 := mul_left_cancel (e.symm.trans (mul_one g).symm)
    rw [this,Pose.tile_one] at ho
    exact a.property ho
  apply disjoint_left.mpr
  intro z hz hu
  exact disjoint_left.mp (T.separate hg.1 hg.2 hn)
    ((g.put_mem _).mpr hz) (by rw [Pose.tile_mul,Pose.put_mem]; exact hu)

end Floor

def Dimer (P : Finset V) : Prop :=
  ∃ A B : Finset V, IsCopy P A ∧ IsCopy P B ∧ Disjoint A B ∧
    (∃ x ∈ A, ∃ y ∈ B, Adj x y) ∧ TilesBy (A ∪ B) Set.univ

lemma touches {a : Rim P} {h : Pose} (ho : out a.val ∈ h.tile P) :
    ∃ x ∈ P, ∃ y ∈ h.tile P, Adj x y :=
  ⟨_,a.val.1.property,_,ho,(adj_iff _ _).mpr ⟨a.val.2,rfl⟩⟩

namespace Floor
variable (T : Floor P)

lemma evt_inv {g h : Pose} (hg : g ∈ T.evt h) : g*h ∈ T.evt h⁻¹ :=
  ⟨hg.2, by rw [mul_inv_cancel_right]; exact hg.1⟩

lemma unit_pair {a : Rim P} {h : Pose} (hh : h ∈ T.opts a)
    (exactly : ∀ g ∈ T.loc, g ∈ T.evt h ↔ g ∉ T.evt h⁻¹) : Dimer P := by
  let tile := fun g : Pose => g.tile P ∪ (g*h).tile P
  have ho := ((T.possible a h).mp hh).1
  refine ⟨P,h.tile P,⟨0,0,by simp⟩,h.copy _,T.relative_disjoint hh,
    touches (a:=a) ho, tile '' T.evt h, ?_, ?_⟩
  · rintro _ ⟨g,_,rfl⟩
    refine ⟨?_,Set.subset_univ _⟩
    have e : tile g = g.tile (P ∪ h.tile P) := by
      unfold tile
      rw [Pose.tile_mul]
      simp only [Pose.tile,image_union]
    rw [e]
    exact g.copy _
  intro x _
  obtain ⟨q,⟨hq,hx⟩,uq⟩ := T.cover x
  have aff {g} (hg : g ∈ T.evt h) (mem : x ∈ tile g) :
      (g = q ∧ q ∈ T.evt h) ∨ (g = q*h⁻¹ ∧ q ∈ T.evt h⁻¹) := by
    rcases mem_union.mp mem with t|t
    · have e := uq g ⟨hg.1,t⟩
      exact .inl ⟨e,e ▸ hg⟩
    have e := uq (g*h) ⟨hg.2,t⟩
    exact .inr ⟨by rw [← e,mul_inv_cancel_right],e ▸ T.evt_inv hg⟩
  by_cases hq' : q ∈ T.evt h
  · refine ⟨tile q,⟨⟨q,hq',rfl⟩,mem_union_left _ hx⟩,?_⟩
    rintro _ ⟨⟨g,hg,rfl⟩,hm⟩
    rcases aff hg hm with ⟨rfl,_⟩|⟨_,hb⟩
    · rfl
    exact ((exactly q hq).mp hq' hb).elim
  have hr : q ∈ T.evt h⁻¹ := by
    by_contra u
    exact hq' ((exactly q hq).mpr u)
  have hr' : q*h⁻¹ ∈ T.evt h := by simpa using T.evt_inv hr
  refine ⟨tile (q*h⁻¹),⟨⟨_,hr',rfl⟩,mem_union_right _ ?_⟩,?_⟩
  · rw [inv_mul_cancel_right]
    exact hx
  rintro _ ⟨⟨g,hg,rfl⟩,hm⟩
  rcases aff hg hm with ⟨_,hb⟩|⟨rfl,_⟩
  · exact (hq' hb).elim
  rfl

lemma fixed {a : Rim P} {h : Pose} (ho : out a.val ∈ h.tile P)
    (force : ∀ g ∈ T.loc, g*h ∈ T.loc) : Dimer P := by
  let z := a.val.1.val
  let q := fun g : ↥T.loc => (⟨g.val*h,force g.val g.property⟩ : ↥T.loc)
  let u := fun g : ↥T.loc => g.val.put z
  let k := fun g : ↥T.loc => g.val.k.val
  have hu : Injective u := by
    intro g l e
    apply Subtype.ext
    exact (T.cover (u g)).unique ⟨g.property,(g.val.put_mem _).mpr a.val.1.property⟩
      ⟨l.property, show u g ∈ l.val.tile P from e.symm ▸
        (show u l ∈ l.val.tile P from (l.val.put_mem _).mpr a.val.1.property)⟩
  have ident (g : ↥T.loc) :
      P.image (fun c => u g + rot90^[k g] (c-z)) = g.val.tile P := by
    apply image_congr
    intro c _
    change g.val.put z + spin g.val.k (c-z) = g.val.put c
    rw [← g.val.put_diff]
    abel
  have cv (x) : ∃! g : ↥T.loc, x ∈ P.image (fun c => u g + rot90^[k g] (c-z)) := by
    simp only [ident]
    obtain ⟨g,⟨hg,mem⟩,uniq⟩ := T.cover x
    exact ⟨⟨g,hg⟩,mem,fun y hy => Subtype.ext (uniq y.val ⟨y.property,hy⟩)⟩
  refine fixed_motion a.val.1.property a.property ((adj_iff _ _).mpr ⟨a.val.2,rfl⟩)
    q u k h.k.val (h.put z - z) hu (fun g => g.val.k.isLt) h.k.isLt cv ?_ ?_ ?_
  · intro g
    change (g.val*h).put z = g.val.put z + spin g.val.k (h.put z - z)
    rw [Pose.put_mul, ← Pose.put_diff]
    abel
  · intro g
    rfl
  obtain ⟨p,hp,eq⟩ := mem_image.mp ho
  refine ⟨p,hp,?_⟩
  change h.put z - z + spin h.k (p-z) = out a.val - z
  rw [← h.put_diff,eq]
  abel

lemma exact_pair {a : Rim P} (bound : (T.opts a).card ≤ 2) (nd : ¬Dimer P) :
    (T.opts a).card = 2 := by
  by_contra h
  have le : (T.opts a).card ≤ 1 := by omega
  apply nd
  apply T.fixed (a:=a) (placed a (star T.m 0))
  rintro _ ⟨x,rfl⟩
  rw [card_le_one.mp le _ (T.opt_at a 0) _ (T.opt_at a x)]
  exact (T.leads a x).2

end Floor

def Observed (f : Mark P) (a b x : V) : ℕ × V :=
  let y := x + rot90^[(f x).1.val] (b - a)
  (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val)

def Low (f : Mark P) : Prop :=
  ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset V,
    ((S.filter (fun x => (f x).2.val = a)).image (Observed f a b)).card ≤ 2

def labelAt (a : Rim P) (g : Pose) := (g.k.val, g⁻¹.put (out a.val))

lemma label_inj (a : Rim P) : Injective (labelAt a) := by
  intro g h eq
  have hk : g.k = h.k := Fin.ext (Prod.mk.inj eq).1
  apply inv_injective
  exact pose_at_cell (by rw [Pose.ang_inv,Pose.ang_inv,hk]) (Prod.mk.inj eq).2

lemma observed_label {f : Mark P} (coh : Coherent f) (a : Rim P) (x : V) :
    Observed f a.val.1.val (out a.val) ((readAt f x).put a.val.1.val) =
      labelAt a (optionAt a (star f x)) := by
  let g := readAt f x
  let y := g.put (out a.val)
  have v : f (g.put a.val.1.val) = (g.k,a.val.1) := by
    unfold g
    rw [head_put]
    exact coh x a.val.1
  have q : g.put a.val.1.val + rot90^[g.k.val] (out a.val-a.val.1.val) = y := by
    change _ + spin g.k (out a.val-a.val.1.val) = _
    rw [← g.put_diff]
    unfold y
    abel
  let h := optionAt a (star f x)
  have m : h.put (f y).2.val = out a.val := add_sub_cancel _ _
  unfold Observed
  rw [v]
  dsimp only
  rw [q]
  apply Prod.ext
  · change ((f y).1.val + 4 - g.k.val) % 4 = ((f y).1 - g.k).val
    rw [Fin.val_sub]
    omega
  change (f y).2.val = h⁻¹.put (out a.val)
  rw [← m,Pose.unput]

lemma low_opts {f : Mark P} (coh : Coherent f) (lowest : Low f)
    (T : Floor P) (sub : library T.m ⊆ library f) (a : Rim P) : (T.opts a).card ≤ 2 := by
  classical
  have exist (s : ↥(library f)) := (mem_library f s.val).mp s.property
  choose x hx using exist
  let u := fun s => (readAt f (x s)).put a.val.1.val
  let S := univ.image u
  have le := lowest a.val.1.val a.val.1.property _ a.property
    ((adj_iff _ _).mpr ⟨a.val.2,rfl⟩) S
  rw [← card_image_of_injective (T.opts a) (label_inj a)]
  apply le_trans (card_le_card ?_) le
  intro b hb
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hg
  let t : ↥(library f) := ⟨s,sub hs⟩
  have he : star f (x t) = s := hx t
  refine mem_image.mpr ⟨u t, mem_filter.mpr ⟨mem_image_of_mem u (mem_univ _),?_⟩, ?_⟩
  · unfold u
    rw [head_put,coh]
  rw [← he]
  exact observed_label coh a _

/-! A tip attaches a possible neighboring motion to one oriented side. -/

abbrev Tip {P : Finset V} (T : Floor P) := Σ a : Rim P, ↥(T.opts a)

variable {T : Floor P}

namespace Tip

abbrev edge (t : Tip T) := t.1
abbrev h (t : Tip T) := t.2.val
lemma ok (t : Tip T) : t.h ∈ T.opts t.edge := t.2.property

lemma ext {s t : Tip T} (ha : s.edge = t.edge) (hh : s.h = t.h) : s = t := by
  rcases s with ⟨a,h⟩
  rcases t with ⟨b,k⟩
  change a = b at ha
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext hh)

lemma exists_event (t : Tip T) : (T.evt t.h).Nonempty :=
  ((T.possible _ _).mp t.ok).2

lemma touch (t : Tip T) : out t.edge.val ∈ t.h.tile P :=
  ((T.possible _ _).mp t.ok).1

lemma far_in (t : Tip T) : t.h⁻¹.put (out t.edge.val) ∈ P := by
  rw [← t.h.put_mem,Pose.put_unput]
  exact t.touch

def side (t : Tip T) : Face P :=
  (⟨_,t.far_in⟩, -t.h.k + (t.edge.val.2+2))

lemma out_side (t : Tip T) : out t.side = t.h⁻¹.put t.edge.val.1.val := by
  change t.h⁻¹.put (t.edge.val.1.val + e t.edge.val.2) + e (-t.h.k + (t.edge.val.2+2)) = _
  rw [Pose.put_e,Pose.ang_inv,← add_assoc (-t.h.k), e_opp,add_neg_cancel_right]

lemma side_out (t : Tip T) : Outer t.side := by
  intro z
  rw [out_side] at z
  have u := (t.h.put_mem _).mpr z
  rw [Pose.put_unput] at u
  exact disjoint_left.mp (T.relative_disjoint t.ok) t.edge.val.1.property u

def back (t : Tip T) : Rim P := ⟨_,t.side_out⟩

lemma back_mem (t : Tip T) : t.h⁻¹ ∈ T.opts t.back := by
  apply (T.possible _ _).mpr
  obtain ⟨g,hg⟩ := t.exists_event
  refine ⟨?_,_,T.evt_inv hg⟩
  rw [show t.back.val = t.side by rfl,t.out_side,Pose.put_mem]
  exact t.edge.val.1.property

def rev (t : Tip T) : Tip T := ⟨_,_,t.back_mem⟩

@[simp] lemma rev_h (t : Tip T) : t.rev.h = t.h⁻¹ := rfl
@[simp] lemma rev_edge (t : Tip T) : t.rev.edge = t.back := rfl

lemma out_back (t : Tip T) : out t.back.val = t.h⁻¹.put t.edge.val.1.val := t.out_side
lemma cell_back (t : Tip T) : t.back.val.1.val = t.h⁻¹.put (out t.edge.val) := rfl
lemma dir_back (t : Tip T) : t.back.val.2 = -t.h.k+(t.edge.val.2+2) := rfl

@[simp] lemma rev_rev (t : Tip T) : t.rev.rev = t := by
  apply ext
  · apply Subtype.ext
    apply face_eq
    · rw [rev_edge,cell_back,rev_h,rev_edge,out_back,inv_inv,Pose.put_unput]
    rw [rev_edge,dir_back,rev_h,rev_edge,dir_back,Pose.ang_inv]
    rw [show - -t.h.k+(-t.h.k+(t.edge.val.2+2)+2)=t.edge.val.2+(2+2) by abel,d_two,add_zero]
  rw [rev_h,rev_h,inv_inv]

end Tip

def Binary (T : Floor P) := ∀ a, (T.opts a).card = 2

namespace Floor

def matching (T : Floor P) (g l : Pose) : Prop :=
  ∃ x y, readAt T.m x = g ∧ readAt T.m y = l ∧ star T.m x = star T.m y

lemma neighbor_match (bin : Binary T) (small : (library T.m).card ≤ 2)
    {a : Rim P} {g l h : Pose} (hh : h ∈ T.opts a)
    (hg : g ∈ T.evt h) (hl : l ∈ T.evt h) : T.matching g l := by
  obtain ⟨x,hx⟩ := hg.1
  obtain ⟨y,hy⟩ := hl.1
  have inj : Set.InjOn (optionAt a) ↑(library T.m) :=
    injOn_of_card_image_eq (le_antisymm card_image_le (small.trans_eq (bin a).symm))
  have ho := ((T.possible _ _).mp hh).1
  exact ⟨x,y,hx,hy,inj (star_mem _ _) (star_mem _ _)
    ((T.coding _ hg ho hx).trans (T.coding _ hl ho hy).symm)⟩

lemma match_across (bin : Binary T) (small : (library T.m).card ≤ 2)
    {g l : Pose} (hs : T.matching g l) (a : Rim P) :
    ∃ h, out a.val ∈ h.tile P ∧ T.matching (g*h) (l*h) := by
  obtain ⟨x,y,rfl,rfl,h⟩ := hs
  let t : Tip T := ⟨a,_,T.opt_at a x⟩
  have hy : readAt T.m y ∈ T.evt t.h := by
    change readAt T.m y ∈ T.evt (optionAt a (star T.m x))
    rw [h]
    exact T.leads a y
  exact ⟨t.h,t.touch,neighbor_match bin small t.back_mem
    (T.evt_inv (T.leads a x)) (T.evt_inv hy)⟩

lemma locate {g : Pose} {x y : V} (hx : x ∈ g.tile P) (hy : y ∉ g.tile P) (ad : Adj x y) :
    ∃ a : Rim P, g.put (out a.val) = y := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨i,rfl⟩ := (adj_iff _ _).mp ad
  have ht : g.put (z+e (i-g.k)) = g.put z + e i := by
    rw [Pose.put_e,add_sub_cancel]
  have hn : z+e (i-g.k) ∉ P := fun h => hy (ht ▸ (g.put_mem _).mpr h)
  exact ⟨⟨(⟨z,hz⟩,i-g.k),hn⟩,ht⟩

lemma repeat_from_match (bin : Binary T) (small : (library T.m).card ≤ 2)
    {d g : Pose} (hs : T.matching g (d*g)) (seed : V) (hm : seed ∈ g.tile P) :
    ∀ x : V, ∃ q : Pose, T.matching q (d*q) ∧ x ∈ q.tile P := by
  refine PolyPatch.all_cells (p:=fun x => ∃ q, T.matching q (d*q) ∧ x ∈ q.tile P)
    (a:=seed) ⟨g,hs,hm⟩ ?_
  rintro x y ⟨q,hq,mem⟩ ad
  by_cases h : y ∈ q.tile P
  · exact ⟨q,hq,h⟩
  obtain ⟨a,rfl⟩ := locate mem h ad
  obtain ⟨u,hu,hh⟩ := match_across bin small hq a
  exact ⟨q*u,mul_assoc d q u ▸ hh, by rw [Pose.tile_mul,Pose.put_mem]; exact hu⟩

lemma few (poly : IsPolyomino P) (bin : Binary T) (small : (library T.m).card ≤ 2) :
    Repeats P := by
  let code := fun x => (T.m x,star T.m x)
  obtain ⟨x,y,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite code
  have m : T.m x = T.m y := (Prod.mk.inj eq).1
  let v := y-x
  let d : Pose := ⟨0,v⟩
  have shift (z) : d.put z = z + v := rfl
  have e : readAt T.m y = d * readAt T.m x := by
    apply pose_at_cell (x:=(T.m x).2.val)
    · rw [Pose.ang_mul,show d.k=0 by rfl,zero_add]; exact (congrArg Prod.fst m).symm
    rw [Pose.put_mul,shift,head_put,head_put,m]
    simp only [sub_self,Pose.spin_origin,add_zero]
    unfold v
    abel
  have hs : T.matching (readAt T.m x) (d*readAt T.m x) :=
    ⟨x,y,rfl,e,(Prod.mk.inj eq).2⟩
  apply marks_repeat poly T.coh (show v ≠ 0 from sub_ne_zero.mpr ne.symm)
  intro z
  obtain ⟨q,⟨u,w,hu,hw,_⟩,mem⟩ := repeat_from_match bin small hs x (read_mem T.m x) z
  obtain ⟨c,hc,rfl⟩ := mem_image.mp mem
  rw [← shift,← Pose.put_mul, T.reads (g:=d*q) ⟨w,hw⟩ ⟨c,hc⟩,
    T.reads (g:=q) ⟨u,hu⟩ ⟨c,hc⟩,Pose.ang_mul,show d.k=0 by rfl,zero_add]

end Floor

/-- Data that would survive in a counterexample to R2.H1. -/
structure Obstruction (T : Floor P) : Prop where
  poly : IsPolyomino P
  tiles : TilesBy P Set.univ
  nr : ¬Repeats P
  nd : ¬Dimer P
  bin : Binary T
  large : 2 < (library T.m).card

theorem close (rule : ∀ {P : Finset V} {T : Floor P}, Obstruction T → False) :
    OMA.R_mse_100293_c2_R2.H1 := by
  intro P poly tiles nr hm
  obtain ⟨f,coh,tests⟩ := hm
  change Coherent f at coh
  change Dimer P
  by_contra nd
  have low : Low f := fun a ha b hb ad => (tests a ha b hb ad).1
  obtain ⟨g,cg,sub,recurs⟩ := recurrent_sub coh
  let T : Floor P := ⟨g,cg,recurs⟩
  have bin : Binary T := fun a => T.exact_pair (low_opts coh low T sub a) nd
  exact rule (T:=T) ⟨poly,tiles,nr,nd,bin,lt_of_not_ge fun h => nr (Floor.few poly bin h)⟩

/-! Reversal of seams in doubled vertex coordinates. -/

def vertex (g : Pose) (p : V) : V := spin g.k p + 2 • g.b

lemma spin_double (d : D) (p : V) : spin d (2 • p) = 2 • spin d p := by
  simp only [two_smul,spin_add]

lemma vertex_start (g : Pose) (a : Face P) : vertex g (start a) =
    2 • (g.put a.1.val) + e (g.k + a.2) - e (g.k + a.2 + 1) := by
  simp only [vertex,start,spin_sub,spin_add,spin_double,spin_e,Pose.put,
    add_assoc]
  abel

lemma vertex_finish (g : Pose) (a : Face P) : vertex g (finish a) =
    2 • (g.put a.1.val) + e (g.k + a.2) + e (g.k + a.2 + 1) := by
  simp only [vertex,finish,spin_add,spin_double,spin_e,Pose.put,
    add_assoc]
  abel

lemma vertex_inj (g : Pose) : Injective (vertex g) := by
  intro x y h
  exact turn_inj _ (add_right_cancel h)

namespace Tip

lemma start_reverse (t : Tip T) : vertex t.h (start t.back.val) = finish t.edge.val := by
  rw [vertex_start,t.cell_back,t.dir_back,Pose.put_unput,add_neg_cancel_left,
    show t.edge.val.2+2+1 = t.edge.val.2+1+2 by abel,e_opp,e_opp]
  unfold out finish
  abel

lemma end_reverse (t : Tip T) : vertex t.h (finish t.back.val) = start t.edge.val := by
  rw [vertex_finish,t.cell_back,t.dir_back,Pose.put_unput,add_neg_cancel_left,
    show t.edge.val.2+2+1 = t.edge.val.2+1+2 by abel,e_opp,e_opp]
  unfold out start
  abel

def Continues (s t : Tip T) : Prop := next s.edge = t.edge ∧ s.h = t.h

lemma backwards (o : Obstruction T) {s t : Tip T} (h : s.Continues t) :
    t.rev.Continues s.rev := by
  refine ⟨?_,congrArg Inv.inv h.2.symm⟩
  change next t.back = s.back
  apply simple_polygon o.poly o.tiles
  apply vertex_inj t.h
  change vertex _ (start (next t.back).val) = vertex _ (start s.back.val)
  rw [start_next,t.end_reverse,← h.2,s.start_reverse,← h.1,start_next]

lemma turns_cancel (o : Obstruction T) {s t : Tip T} (h : s.Continues t) :
    sector s.edge + sector t.back = 4 := by
  have k : next t.back = s.back := (backwards o h).1
  have eq := dir_next t.back
  rw [k,s.dir_back,t.dir_back,← h.2,← h.1,dir_next] at eq
  have r : (sector s.edge : D) + (sector t.back : D) = 0 := by
    have e' : (sector s.edge : D) + (sector t.back : D) =
        (-s.h.k+(s.edge.val.2+2)) -
        (-s.h.k+(s.edge.val.2+2-(sector s.edge:D)+2)+2-(sector t.back:D)) + (2+2) := by abel
    rw [e',d_two,add_zero]
    rw [eq,sub_self]
  have h0 : (sector s.edge + sector t.back) % 4 = 0 := by
    rw [← Nat.cast_add] at r
    exact congrArg Fin.val r
  have u := sector_range s.edge
  have v := sector_range t.back
  omega

def Ended (t : Tip T) := t.h ∉ T.opts (next t.edge)
def Begins (t : Tip T) := t.rev.Ended

lemma is_end (t : Tip T) : t.Ended ↔ ¬∃ s, t.Continues s := by
  constructor
  · rintro h ⟨s,e,f⟩
    exact h (by rw [f,e]; exact s.ok)
  intro h h'
  exact h ⟨⟨_,_,h'⟩,rfl,rfl⟩

lemma is_start (o : Obstruction T) (t : Tip T) : t.Begins ↔ ¬∃ s : Tip T, s.Continues t := by
  unfold Begins
  rw [is_end]
  apply not_congr
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s.rev,by simpa only [rev_rev] using backwards o h⟩
  rintro ⟨s,h⟩
  exact ⟨_,backwards o h⟩

end Tip

namespace Tip

lemma continues_unique {s t u : Tip T} (h : s.Continues t) (k : s.Continues u) : t = u :=
  ext (h.1.symm.trans k.1) (h.2.symm.trans k.2)

lemma together {s t : Tip T} (h : s.Continues t) : ¬s.Ended :=
  (s.is_end.not).mpr (not_not.mpr ⟨_,h⟩)

noncomputable def innerMate (s : Tip T) : Tip T := by
  classical
  exact if h : ∃ t, s.Continues t then h.choose.rev else s

lemma innerMate_eq {s t : Tip T} (h : s.Continues t) : s.innerMate = t.rev := by
  classical
  have ex : ∃ t, s.Continues t := ⟨_,h⟩
  rw [innerMate,dif_pos ex,continues_unique ex.choose_spec h]

lemma innerMate_end {s : Tip T} (h : s.Ended) : s.innerMate = s := by
  classical
  rw [innerMate,dif_neg (s.is_end.mp h)]

lemma innerMate_inv (o : Obstruction T) : Involutive (innerMate (T:=T)) := by
  classical
  intro s
  by_cases h : s.Ended
  · rw [innerMate_end h,innerMate_end h]
  obtain ⟨u,hu⟩ := not_not.mp (s.is_end.not.mp h)
  rw [innerMate_eq hu,innerMate_eq (backwards o hu),rev_rev]

noncomputable def debt (s : Tip T) : ℤ := by
  classical
  exact if s.Ended then 0 else turn s.edge

lemma debt_pair (o : Obstruction T) (s : Tip T) : debt s.innerMate = -debt s := by
  classical
  by_cases h : s.Ended
  · simp only [innerMate_end h,debt,if_pos h,neg_zero]
  obtain ⟨u,hu⟩ := not_not.mp (s.is_end.not.mp h)
  rw [innerMate_eq hu,debt,debt,if_neg (together (backwards o hu)),if_neg h,rev_edge]
  have ht := turns_cancel o hu
  unfold turn
  omega

lemma debt_sum (o : Obstruction T) : (∑ s : Tip T, debt s) = 0 := by
  have e := Equiv.sum_comp ((innerMate_inv o).toPerm innerMate) debt
  change (∑ s : Tip T, debt s.innerMate) = ∑ s : Tip T, debt s at e
  simp only [debt_pair o,sum_neg_distrib] at e
  omega

lemma total (o : Obstruction T) :
    (∑ s : Tip T, turn s.edge) = 2 * ∑ a : Rim P, turn a := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [edge,sum_const,card_univ,Fintype.card_coe,o.bin a,nsmul_eq_mul]
  norm_num

end Tip

/-! A turn about one physical vertex. -/

def world (g : Pose) (a : Face P) : V × D := (g.put a.1.val, g.k + a.2)
def cw (u : V × D) : V × D := (u.1 + e u.2,u.2-1)

lemma cw_four (u : V × D) : cw^[4] u = u := by
  rcases u with ⟨x,i⟩
  rw [show cw^[4] (x,i) = cw (cw (cw (cw (x,i)))) by rfl]
  apply Prod.ext
  · change x+e i+e (i-1)+e (i-1-1)+e (i-1-1-1) = x
    have eq (k : D) : k-1-1 = k+2 := by
      rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc]
      rfl
    rw [eq (i-1),eq i,e_opp,e_opp]
    abel
  change i-1-1-1-1 = i
  rw [sub_sub,sub_sub,sub_sub,show ((1:D)+(1+(1+1)))=0 by decide,sub_zero]

lemma world_inj {g l : Pose} (hg : g ∈ T.loc) (hl : l ∈ T.loc) {a b : Face P}
    (h : world g a = world l b) : g = l ∧ a = b := by
  have z : g.put a.1.val = l.put b.1.val := (Prod.mk.inj h).1
  have eq : g = l := (T.cover (l.put b.1.val)).unique
    ⟨hg, z ▸ (g.put_mem _).mpr a.1.property⟩ ⟨hl,(l.put_mem _).mpr b.1.property⟩
  subst l
  exact ⟨rfl,face_eq (g.put_inj z) (add_left_cancel (Prod.mk.inj h).2)⟩

lemma world_inside (g : Pose) (a : Face P) (hi : ¬Outer a) :
    world g (wheel a) = cw (world g a) := by
  simp only [world,cw,(wheel_inner _ hi).1,(wheel_inner _ hi).2,out,Pose.put_e,add_sub_assoc]

lemma world_turn (g : Pose) (t : Tip T) :
    world (g*t.h) (wheel t.back.val) = cw (world g t.edge.val) := by
  rw [wheel_outer _ t.back.property]
  apply Prod.ext
  · change (g*t.h).put t.back.val.1.val = g.put t.edge.val.1.val + e (g.k + t.edge.val.2)
    rw [Pose.put_mul,t.cell_back,Pose.put_unput,out,Pose.put_e]
  change (g*t.h).k + (t.back.val.2+1) = g.k + t.edge.val.2 - 1
  rw [Pose.ang_mul,t.dir_back,add_assoc g.k t.h.k,← add_assoc t.h.k,add_neg_cancel_left,
    add_assoc t.edge.val.2,show (2:D)+1=(-1) by decide,← add_assoc,sub_eq_add_neg]

abbrev Site {P : Finset V} (T : Floor P) := ↥T.loc × Rim P

namespace Site

noncomputable def rel (q : Site T) : Pose :=
  q.1.val⁻¹ * readAt T.m (q.1.val.put (out q.2.val))

lemma pair (q : Site T) : q.1.val * q.rel = readAt T.m (q.1.val.put (out q.2.val)) :=
  mul_inv_cancel_left _ _

lemma rel_ok (q : Site T) : q.rel ∈ T.opts q.2 := by
  obtain ⟨x,hx⟩ := q.1.property
  have eq : q.rel = optionAt q.2 (star T.m x) := by
    apply mul_left_cancel (a:=q.1.val)
    rw [q.pair,← hx,reads_pair]
  rw [eq]
  exact T.opt_at _ _

noncomputable def tip (q : Site T) : Tip T := ⟨_,_,q.rel_ok⟩

lemma real (q : Site T) : q.1.val ∈ T.evt q.tip.h :=
  ⟨q.1.property,by rw [show q.tip.h=q.rel by rfl,q.pair]; exact T.here _⟩

noncomputable def hop (q : Site T) : Site T := (⟨_,q.real.2⟩,next q.tip.back)

noncomputable def size (q : Site T) := sector q.tip.back

lemma sizes (q : Site T) : 1 ≤ q.size ∧ q.size ≤ 3 := sector_range _

def startAt (q : Site T) := world q.1.val q.2.val

lemma start_inj : Injective (startAt (T:=T)) := by
  intro q r h
  obtain ⟨e,e'⟩ := world_inj q.1.property r.1.property h
  exact Prod.ext (Subtype.ext e) (Subtype.ext e')

lemma physical (q : Site T) {i : ℕ} (hi : 0 < i) (hu : i ≤ q.size) :
    cw^[i] q.startAt = world (q.1.val * q.tip.h) (wheel^[i] q.tip.back.val) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i
      exact (world_turn q.1.val q.tip).symm
    rw [iterate_succ_apply',iterate_succ_apply' wheel,ih (by omega) (by omega)]
    exact (world_inside _ _ (sector_first _ (by omega) hu)).symm

lemma hop_eq (q : Site T) : cw^[q.size] q.startAt = q.hop.startAt :=
  physical q q.sizes.1 le_rfl

lemma no_jump (q r : Site T) {n : ℕ} (hn : 0 < n) (h : cw^[n] q.startAt = r.startAt) :
    q.size ≤ n := by
  by_contra! ht
  rw [q.physical hn ht.le] at h
  have e := (world_inj q.real.2 r.1.property h).2
  exact sector_first q.tip.back hn ht (e.symm ▸ r.2.property)

lemma back_path {q r : Site T} {n : ℕ} (hn : 0 < n)
    (h : cw^[n] q.startAt = r.startAt) :
    q.size ≤ n ∧ cw^[n-q.size] q.hop.startAt = r.startAt := by
  have le := no_jump _ _ hn h
  exact ⟨le,by rw [← q.hop_eq,← iterate_add_apply,Nat.sub_add_cancel le,h]⟩

lemma three_or_four (q : Site T) (cut : q.tip.Begins) :
    q.size + q.hop.size < 4 := by
  obtain ⟨_,h⟩ := back_path (q:=q) (r:=q) (by decide) (cw_four q.startAt)
  have h0 := q.sizes
  obtain ⟨u,v⟩ := back_path (q:=q.hop) (r:=q) (by omega) h
  by_contra! high
  rw [show 4-q.size-q.hop.size=0 by omega,iterate_zero_apply] at v
  have eq := start_inj v
  have e : q.1.val*q.tip.h*q.hop.tip.h = q.1.val :=
    congrArg (fun z => z.1.val) eq
  rw [mul_assoc] at e
  have c : q.hop.tip.h = q.tip.h⁻¹ :=
    eq_inv_of_mul_eq_one_right (mul_left_cancel (e.trans (mul_one _).symm))
  apply cut
  change q.tip.h⁻¹ ∈ T.opts q.hop.tip.edge
  rw [← c]
  exact q.hop.tip.ok


end Site

lemma Floor.one_choice {g h k : Pose} {a : Rim P}
    (hh : h ∈ T.opts a) (hk : k ∈ T.opts a) (u : g ∈ T.evt h) (v : g ∈ T.evt k) :
    h = k := by
  obtain ⟨x,hx⟩ := u.1
  exact (T.coding a u ((T.possible _ _).mp hh).1 hx).symm.trans
    (T.coding a v ((T.possible _ _).mp hk).1 hx)

namespace Site

lemma begins_imp (o : Obstruction T) (q : Site T) (cut : q.tip.Begins) : q.hop.tip.Begins := by
  by_contra hn
  obtain ⟨s,hs⟩ := not_not.mp ((q.hop.tip.is_start o).not.mp hn)
  have he : s.edge = q.tip.back := next_inj hs.1
  have hk : q.hop.tip.h ∈ T.opts q.tip.back := by rw [← he,← hs.2]; exact s.ok
  have e := Floor.one_choice hk q.tip.back_mem q.hop.real (T.evt_inv q.real)
  exact cut (by change q.tip.h⁻¹ ∈ T.opts q.hop.tip.edge; rw [← e]; exact q.hop.tip.ok)

lemma full (q : Site T) (cut : q.tip.Begins) :
    (q.size + q.hop.size + q.hop.hop.size = 4 ∧ q.hop.hop.hop = q) ∨
    (q.size + q.hop.size + q.hop.hop.size + q.hop.hop.hop.size = 4 ∧
      q.hop.hop.hop.hop = q) := by
  have bound := q.three_or_four cut
  obtain ⟨_,h₁⟩ := back_path (q:=q) (r:=q) (by decide) (cw_four q.startAt)
  obtain ⟨_,h₂⟩ := back_path (q:=q.hop) (r:=q) (by omega) h₁
  obtain ⟨u,h₃⟩ := back_path (q:=q.hop.hop) (r:=q) (by omega) h₂
  by_cases tri : q.size + q.hop.size + q.hop.hop.size = 4
  · left
    rw [show 4-q.size-q.hop.size-q.hop.hop.size=0 by omega,iterate_zero_apply] at h₃
    exact ⟨tri,start_inj h₃⟩
  right
  have a := q.sizes.1
  have b := q.hop.sizes.1
  have c := q.hop.hop.sizes.1
  have d := q.hop.hop.hop.sizes.1
  obtain ⟨v,h₄⟩ := back_path (q:=q.hop.hop.hop) (r:=q) (by omega) h₃
  rw [show 4-q.size-q.hop.size-q.hop.hop.size-q.hop.hop.hop.size=0 by omega,iterate_zero_apply] at h₄
  exact ⟨by omega,start_inj h₄⟩

end Site

lemma Tip.realized {g : Pose} (t : Tip T) (e : g ∈ T.evt t.h) :
    Site.tip ((⟨g,e.1⟩,t.edge) : Site T) = t := by
  refine Tip.ext ?_ ?_
  · rfl
  exact Floor.one_choice (a:=t.edge) (Site.tip ((⟨g,e.1⟩,t.edge) : Site T)).ok t.ok
    (Site.real ((⟨g,e.1⟩,t.edge) : Site T)) e

lemma Tip.small (t : Tip T) (h : t.Ended) : sector t.edge ≤ 2 := by
  obtain ⟨g,he⟩ := t.rev.exists_event
  let q : Site T := (⟨g,he.1⟩,t.rev.edge)
  have eq : q.tip = t.rev := Tip.realized _ he
  have cut : q.tip.Begins := by rw [eq,Tip.Begins,Tip.rev_rev]; exact h
  have sw : q.size = sector t.edge := by
    change sector q.tip.rev.edge = _
    rw [eq,Tip.rev_rev]
  have h₁ := q.three_or_four cut
  have h₂ := q.hop.sizes.1
  omega

/-! Match the two options before and after each vertex. The matching
    need not come from one star, but each individual pair is realized. -/

def Joint (T : Floor P) (h k : Pose) : Prop := ∃ g, g ∈ T.evt h ∧ g ∈ T.evt k

lemma joint_right {a b : Rim P} {h : Pose} (hh : h ∈ T.opts a) :
    ∃ k ∈ T.opts b, Joint T h k := by
  obtain ⟨_,g,hg⟩ := (T.possible _ _).mp hh
  obtain ⟨x,rfl⟩ := hg.1
  exact ⟨_,T.opt_at b x,_,hg,T.leads b x⟩

lemma joint_left {a b : Rim P} {k : Pose} (hk : k ∈ T.opts b) :
    ∃ h ∈ T.opts a, Joint T h k := by
  obtain ⟨h,hh,g,u,v⟩ := joint_right (b:=a) hk
  exact ⟨h,hh,g,v,u⟩

lemma match_opts (bin : Binary T) (a b : Rim P) :
    ∃ f : ↥(T.opts a) → ↥(T.opts b), Injective f ∧
      ∀ h, Joint T h.val (f h).val := by
  classical
  obtain ⟨h,k,hk,e⟩ := card_eq_two.mp (bin a)
  obtain ⟨l,m,lm,d⟩ := card_eq_two.mp (bin b)
  have ah : h ∈ T.opts a := by simp [e]
  have ak : k ∈ T.opts a := by simp [e]
  have bl : l ∈ T.opts b := by simp [d]
  have bm : m ∈ T.opts b := by simp [d]
  have either (x) (hx : x ∈ T.opts a) : Joint T x l ∨ Joint T x m := by
    obtain ⟨y,hy,hu⟩ := joint_right (b:=b) hx
    simp only [d,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact .inl hu
    exact .inr hu
  have other (y) (hy : y ∈ T.opts b) : Joint T h y ∨ Joint T k y := by
    obtain ⟨x,hx,hu⟩ := joint_left (a:=a) hy
    simp only [e,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact .inl hu
    exact .inr hu
  have two : ∃ u v : ↥(T.opts b), u ≠ v ∧ Joint T h u.val ∧ Joint T k v.val := by
    have alt : (Joint T h l ∧ Joint T k m) ∨ (Joint T h m ∧ Joint T k l) := by
      have h₁ := either h ah
      have h₂ := either k ak
      have h₃ := other l bl
      have h₄ := other m bm
      by_cases u : Joint T h l
      · by_cases v : Joint T k m
        · exact .inl ⟨u,v⟩
        exact .inr ⟨h₄.resolve_right v,h₂.resolve_right v⟩
      exact .inr ⟨h₁.resolve_left u,h₃.resolve_left u⟩
    rcases alt with ⟨c,z⟩|⟨c,z⟩
    · exact ⟨⟨l,bl⟩,⟨m,bm⟩,fun u => lm (congrArg Subtype.val u),c,z⟩
    exact ⟨⟨m,bm⟩,⟨l,bl⟩,fun u => lm (congrArg Subtype.val u.symm),c,z⟩
  obtain ⟨u,v,ne,ju,jv⟩ := two
  have alt (x : ↥(T.opts a)) : x.val = h ∨ x.val = k := by simpa [e] using x.property
  refine ⟨fun x => if x.val = h then u else v,?_,?_⟩
  · intro x y eq
    apply Subtype.ext
    dsimp only at eq
    split_ifs at eq with xt yt yt
    · exact xt.trans yt.symm
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    exact ((alt _).resolve_left xt).trans ((alt _).resolve_left yt).symm
  intro x
  rcases alt x with ex|ex
  · simpa only [ex,if_true] using ju
  simpa only [ex,if_neg (Ne.symm hk)] using jv

def Follows (s t : Tip T) := next s.edge = t.edge ∧ Joint T s.h t.h

structure Routing (T : Floor P) where
  forward : Equiv.Perm (Tip T)
  fit : ∀ s, Follows s (forward s)

lemma route (bin : Binary T) : Nonempty (Routing T) := by
  choose f inj joint using fun a => match_opts bin a (next a)
  let F := fun s : Tip T => (⟨next s.edge, f s.edge s.2⟩ : Tip T)
  have hi : Injective F := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have e : a = b := next_inj (congrArg Sigma.fst h)
    subst b
    have e' : f a u = f a v := Subtype.ext (congrArg Tip.h h)
    rw [inj a e']
  exact ⟨⟨Equiv.ofBijective F ⟨hi,Finite.surjective_of_injective hi⟩,
    fun s => ⟨rfl,joint s.edge s.2⟩⟩⟩

namespace Follows
variable {s t : Tip T}

lemma same (fit : Follows s t) (keep : ¬s.Ended) : s.h = t.h := by
  have opt := not_not.mp (show ¬s.h ∉ T.opts (next s.edge) from keep)
  rw [fit.1] at opt
  obtain ⟨_,hs,ht⟩ := fit.2
  exact Floor.one_choice opt t.ok hs ht

lemma cont (fit : Follows s t) (keep : ¬s.Ended) : s.Continues t :=
  ⟨fit.1,fit.same keep⟩

lemma boundary (o : Obstruction T) (fit : Follows s t) : s.Ended ↔ t.Begins := by
  constructor
  · intro he
    rw [Tip.is_start o]
    rintro ⟨u,hu⟩
    have k : u.edge = s.edge := next_inj (hu.1.trans fit.1.symm)
    have opt : t.h ∈ T.opts s.edge := by rw [← k,← hu.2]; exact u.ok
    obtain ⟨g,hg,hg'⟩ := fit.2
    have e := Floor.one_choice s.ok opt hg hg'
    exact he (by rw [e,fit.1]; exact t.ok)
  intro ht
  by_contra hs
  exact (t.is_start o).mp ht ⟨s,fit.cont hs⟩

lemma actual (fit : Follows s t) : ∃ q : Site T, q.tip = s.rev ∧ q.hop.tip = t := by
  obtain ⟨g,hg,hg'⟩ := fit.2
  let q : Site T := (⟨g*s.h,hg.2⟩,s.back)
  have e : q.tip = s.rev := s.rev.realized (T.evt_inv hg)
  have l : q.hop.1.val = g := by
    change q.1.val * q.tip.h = g
    rw [e,Tip.rev_h]
    exact mul_inv_cancel_right g s.h
  have k : q.hop.tip.edge = t.edge := by
    change next q.tip.rev.edge = _
    rw [e,Tip.rev_rev,fit.1]
  have w : q.hop.1.val ∈ T.evt t.h := l.symm ▸ hg'
  refine ⟨q,e,Tip.ext k ?_⟩
  have h : t.h ∈ T.opts q.hop.tip.edge := k.symm ▸ t.ok
  exact Floor.one_choice q.hop.tip.ok h q.hop.real w

lemma bound (fit : Follows s t) (he : s.Ended) {a : Rim P} (ha : next a = s.back) :
    sector a + sector s.edge + sector t.back ≤ 4 := by
  obtain ⟨q,hq,hr⟩ := fit.actual
  have h : q.tip.Begins := by rw [hq,Tip.Begins,Tip.rev_rev]; exact he
  have qs : q.size = sector s.edge := by change sector q.tip.rev.edge = _; rw [hq,Tip.rev_rev]
  have rs : q.hop.size = sector t.back := by rw [Site.size,hr]
  have pre (p : Site T) (hp : p.hop = q) : p.size = sector a := by
    have u : next p.tip.back = s.back := by
      change p.hop.tip.edge = _
      rw [hp,hq,Tip.rev_edge]
    exact congrArg sector (next_inj (u.trans ha.symm))
  rcases q.full h with ⟨sum,re⟩|⟨sum,re⟩
  · have := pre _ re
    omega
  have := pre _ re
  omega

end Follows

namespace Routing

variable (R : Routing T)

noncomputable def vertexMap : Equiv.Perm (Tip T) :=
  R.forward.trans ((show Involutive (Tip.rev (T:=T)) from Tip.rev_rev).toPerm Tip.rev)

lemma vertexMap_eq (s : Tip T) : R.vertexMap s = (R.forward s).rev := rfl

lemma next_edge (s : Tip T) : next s.edge = (R.forward s).edge := (R.fit s).1

lemma ends (o : Obstruction T) (s : Tip T) : (R.vertexMap s).Ended ↔ s.Ended :=
  ((R.fit s).boundary o).symm

lemma weight_bound (o : Obstruction T) {s : Tip T} (hs : s.Ended) :
    sector s.edge + sector (R.vertexMap s).edge +
      sector (R.vertexMap (R.vertexMap s)).edge ≤ 4 := by
  apply (R.fit (R.vertexMap s)).bound ((R.ends o s).mpr hs)
  change next s.edge = (R.forward s).rev.rev.edge
  rw [Tip.rev_rev,R.next_edge]

end Routing

noncomputable def cuts {P : Finset V} (T : Floor P) : Finset (Tip T) := by
  classical
  exact univ.filter Tip.Ended

@[simp] lemma mem_cuts (s : Tip T) : s ∈ cuts T ↔ s.Ended := by
  classical
  simp [cuts]

lemma end_turns (o : Obstruction T) :
    (∑ s ∈ cuts T, turn s.edge) = 2 * ∑ a : Rim P, turn a := by
  classical
  have h : (∑ s : Tip T, turn s.edge) =
      (∑ s ∈ cuts T, turn s.edge) + (∑ s : Tip T, s.debt) := by
    unfold cuts
    rw [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases v : s.Ended <;> simp only [Tip.debt, v, if_true, if_false, zero_add, add_zero]
  rw [Tip.debt_sum o,add_zero] at h
  rw [← h,Tip.total o]

lemma weight_sum (o : Obstruction T) :
    3 * (∑ s ∈ cuts T, (sector s.edge : ℤ)) ≤ 4 * (cuts T).card := by
  obtain ⟨R⟩ := route o.bin
  let w : Tip T → ℤ := fun s => sector s.edge
  let m := R.vertexMap
  have map (s) (h : s ∈ cuts T) : m s ∈ cuts T :=
    (mem_cuts _).mpr ((R.ends o _).mpr ((mem_cuts s).mp h))
  have sum (f : Tip T → ℤ) :
      (∑ s ∈ cuts T, f (m s)) = ∑ s ∈ cuts T, f s :=
    sum_nbij m map m.injective.injOn
      (surjOn_of_injOn_of_card_le m (fun a h => map a h) m.injective.injOn le_rfl)
      (fun _ _ => rfl)
  have ub : (∑ s ∈ cuts T, (w s + w (m s) + w (m (m s)))) ≤
      ∑ _s ∈ cuts T, (4:ℤ) := by
    apply sum_le_sum
    intro s hs
    have l := R.weight_bound o ((mem_cuts s).mp hs)
    unfold w m
    exact_mod_cast l
  rw [sum_add_distrib,sum_add_distrib,sum (fun x => w (m x)),sum w,sum_const,nsmul_eq_mul] at ub
  change 3 * (∑ s ∈ cuts T, w s) ≤ _
  omega

lemma cut_count (o : Obstruction T) :
    (cuts T).card ≤ 12 ∧
    ((cuts T).Nonempty → (∑ s ∈ cuts T, turn s.edge) = 8 ∧ 8 ≤ (cuts T).card) := by
  have ub := weight_sum o
  obtain ⟨k,le,eq⟩ := turn_bound o.poly
  have c := end_turns o
  rw [eq] at c
  have l : (∑ s ∈ cuts T, turn s.edge) =
      (cuts T).card * 2 - (∑ s ∈ cuts T, (sector s.edge : ℤ)) := by
    simp only [turn,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have r : ((cuts T).card : ℤ) ≤ (∑ s ∈ cuts T, (sector s.edge : ℤ)) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=cuts T) (f:=fun _ => (1:ℤ)) (g:=fun s => (sector s.edge : ℤ))
        (fun s _ => by exact_mod_cast (sector_range s.edge).1))
  refine ⟨by omega,fun hn => ?_⟩
  have pos := card_pos.mpr hn
  omega

/-! Compare event frequencies without choosing real limits. An error
    linear in the box side is allowed. -/

noncomputable def window (n : ℕ) : Finset V :=
  Icc (-(n:ℤ)) (n:ℤ) ×ˢ Icc (-(n:ℤ)) (n:ℤ)

lemma window_size (n : ℕ) : (window n).card = (2*n+1)^2 := by
  simp only [window,card_product,Int.card_Icc,sq]
  congr 1 <;> omega

lemma in_window (n : ℕ) (x : V) : x ∈ window n ↔ radius x ≤ n := by
  simp only [window,mem_product,mem_Icc,radius,abs_eq_max_neg]
  omega

lemma radius_add (x y : V) : radius (x+y) ≤ radius x + radius y := by
  simp only [radius,Prod.fst_add,Prod.snd_add,abs_eq_max_neg]
  omega

noncomputable def block (n : ℕ) : Finset Pose :=
  (univ ×ˢ window n).image (fun p : D × V => (⟨p.1,p.2⟩ : Pose))

lemma block_size (n : ℕ) : (block n).card = 4*(2*n+1)^2 := by
  unfold block
  rw [card_image_of_injective]
  · rw [card_product,window_size,card_univ,Fintype.card_fin]
  exact fun x y h => Prod.ext (congrArg Pose.k h) (congrArg Pose.b h)

lemma in_block (n : ℕ) (g : Pose) : g ∈ block n ↔ radius g.b ≤ n := by
  rw [← in_window]
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact (mem_product.mp hu).2
  intro h
  exact mem_image.mpr ⟨(g.k,g.b),mem_product.mpr ⟨mem_univ _,h⟩,rfl⟩

noncomputable def seen (X : Set Pose) (n : ℕ) : Finset Pose := by
  classical
  exact (block n).filter (· ∈ X)

lemma in_seen (n : ℕ) (g : Pose) (X : Set Pose) :
    g ∈ seen X n ↔ radius g.b ≤ n ∧ g ∈ X := by
  classical
  simp only [seen,mem_filter,in_block]

def NoMore (X Y : Set Pose) :=
  ∃ c : ℕ, ∀ n : ℕ, (seen X n).card ≤ (seen Y n).card + c*(n+1)

namespace NoMore
variable {X Y Z : Set Pose}

lemma of_subset (h : X ⊆ Y) : NoMore X Y := by
  refine ⟨0,fun n => ?_⟩
  rw [zero_mul,add_zero]
  exact card_le_card (fun g hg => (in_seen _ _ _).mpr
    ((in_seen n g X).mp hg |>.imp_right (fun u => h u)))

lemma trans (h : NoMore X Y) (l : NoMore Y Z) : NoMore X Z := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := l
  refine ⟨c+d,fun n => ?_⟩
  rw [add_mul]
  have := hc n
  have := hd n
  omega

lemma split (h : X ⊆ Y) (n : ℕ) :
    (seen X n).card + (seen (Y \ X) n).card = (seen Y n).card := by
  have sub : seen X n ⊆ seen Y n := by
    intro g hg
    rw [in_seen] at hg ⊢
    exact ⟨hg.1,h hg.2⟩
  have eq : seen (Y \ X) n = seen Y n \ seen X n := by
    ext g
    simp only [in_seen,Set.mem_sdiff,mem_sdiff]
    tauto
  rw [eq,add_comm,card_sdiff_add_card_eq_card sub]

lemma compl (h : NoMore X Y) (u : X ⊆ Z) (v : Y ⊆ Z) : NoMore (Z \ Y) (Z \ X) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun n => ?_⟩
  have := split u n
  have := split v n
  have := hc n
  omega

lemma expanded (X : Set Pose) (n d : ℕ) :
    (seen X (n+d)).card ≤ (seen X n).card + (32*d+16*d^2)*(n+1) := by
  have b : block n ⊆ block (n+d) := by
    intro g hg
    rw [in_block] at *
    omega
  have sub : seen X (n+d) ⊆ seen X n ∪ (block (n+d) \ block n) := by
    intro g hg
    rw [in_seen] at hg
    rw [mem_union,in_seen,mem_sdiff,in_block,in_block]
    exact or_iff_not_imp_left.mpr fun h => ⟨hg.1,fun l => h ⟨l,hg.2⟩⟩
  have de := card_sdiff_add_card_eq_card b
  rw [block_size,block_size] at de
  apply le_trans (card_le_card sub)
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add_left
  have he : (block (n+d) \ block n).card = 32*d*n + 16*d+16*d^2 := by
    apply Nat.add_right_cancel (m:=4*(2*n+1)^2)
    rw [de]
    ring
  rw [he,show (32*d+16*d^2)*(n+1) = 32*d*n+16*d+16*d^2 + (16*d+16*d^2*n) by ring]
  exact Nat.le_add_right _ _

lemma displace (h : Pose) (force : ∀ g ∈ X, g*h ∈ Y) : NoMore X Y := by
  let d := (radius h.b).toNat
  refine ⟨32*d+16*d^2, fun n => le_trans ?_ (expanded Y n d)⟩
  apply card_le_card_of_injOn (fun g => g*h) _ (mul_left_injective h).injOn
  intro g hg
  have ⟨hi,hg⟩ := (in_seen _ _ _).mp hg
  refine (in_seen _ _ _).mpr ⟨?_,force g hg⟩
  change radius (spin g.k h.b + g.b) ≤ _
  apply le_trans (radius_add _ _)
  rw [radius_spin]
  unfold d
  omega

lemma reciprocity (T : Floor P) (h : Pose) : NoMore (T.evt h) (T.evt h⁻¹) :=
  displace h (fun _ => T.evt_inv)

def Dense (X : Set Pose) := ∃ D : Finset V, ∀ v, ∃ z ∈ D, ∃ g ∈ X, g.b = z+v

lemma thick (h : Dense X) : ¬NoMore X ∅ := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨r,hr,hm⟩ := PolyPatch.bound A radius
  let d := r.toNat
  have lb (n : ℕ) : (2*n+1)^2 ≤ A.card * (seen X (n+d)).card := by
    rw [← window_size,← card_product]
    apply card_le_card_of_surjOn (fun p : V × Pose => p.2.b - p.1)
    intro v hv
    obtain ⟨z,hz,g,hg,eg⟩ := ha v
    refine ⟨(z,g), mem_product.mpr ⟨hz,(in_seen _ _ _).mpr ⟨?_,hg⟩⟩, ?_⟩
    · rw [eg]
      apply le_trans (radius_add _ _)
      have := hm z hz
      have hw := (in_window n v).mp hv
      unfold d
      omega
    change g.b-z = v
    rw [eg,add_sub_cancel_left]
  rintro ⟨c,hc⟩
  let n := A.card*c+d+1
  have h0 : seen ∅ (n+d) = ∅ := by ext g; simp [in_seen]
  have h₁ := hc (n+d)
  rw [h0,card_empty,zero_add] at h₁
  have h₂ := (lb n).trans (Nat.mul_le_mul_left A.card h₁)
  rw [← mul_assoc] at h₂
  have h₃ : A.card*c ≤ n := by unfold n; omega
  have h₄ : n+d+1 ≤ 2*n := by unfold n; omega
  have h₅ := h₂.trans (Nat.mul_le_mul h₃ h₄)
  nlinarith

lemma strict {X Y : Set Pose} (sub : X ⊆ Y) (h : Dense (Y \ X)) : ¬NoMore Y X := by
  rintro ⟨c,hc⟩
  apply thick h
  refine ⟨c,fun n => ?_⟩
  have he := split sub n
  have l := hc n
  omega

lemma dense_star {x : V} (T : Floor P) {X : Set Pose}
    (hx : ∀ y, star T.m y = star T.m x → readAt T.m y ∈ X) : Dense X := by
  obtain ⟨W,hW⟩ := T.recurs _ (star_mem T.m x)
  let d := fun p : V × (D × ↥P) => p.1 - spin p.2.1 p.2.2.val
  refine ⟨(W ×ˢ univ).image d,fun v => ?_⟩
  obtain ⟨u,hu,he⟩ := hW v
  let z := d (u,T.m (u+v))
  refine ⟨z, mem_image_of_mem _ (mem_product.mpr ⟨hu,mem_univ _⟩),_,hx _ he,?_⟩
  simp only [readAt,z,d]
  abel

lemma strict_evt {a b : Rim P} {h k : Pose}
    (hh : h ∈ T.opts a) (hk : k ∈ T.opts b)
    (sub : T.evt h ⊆ T.evt k) (ne : T.evt h ≠ T.evt k) :
    ¬NoMore (T.evt k) (T.evt h) := by
  have wh : ¬T.evt k ⊆ T.evt h := fun e => ne (Set.Subset.antisymm sub e)
  obtain ⟨g,hg,hn⟩ := Set.not_subset.mp wh
  obtain ⟨x,rfl⟩ := hg.1
  apply strict sub (dense_star (x:=x) T ?_)
  intro y eq
  rw [Set.mem_sdiff,T.evt_spec hh, T.evt_spec hk,eq,← T.evt_spec hk,← T.evt_spec hh]
  exact ⟨hg,hn⟩

end NoMore

/-! Flexible and deterministic cuts. A cut is addressed by its preceding
    boundary edge. -/

def Flexible (T : Floor P) (a : Rim P) : Prop :=
  ¬∃ h ∈ T.opts a, ∃ k ∈ T.opts (next a), T.evt h = T.evt k

lemma evt_sub (T : Floor P) (h : Pose) : T.evt h ⊆ T.loc := fun _ h' => h'.1

lemma different (bin : Binary T) {a : Rim P} {h k : Pose}
    (hh : h ∈ T.opts a) (hk : k ∈ T.opts a) (ne : h ≠ k) :
    T.evt k = T.loc \ T.evt h := by
  ext g
  constructor
  · intro u
    exact ⟨u.1,fun w => ne (Floor.one_choice hh hk w u)⟩
  rintro ⟨hg,w⟩
  obtain ⟨x,rfl⟩ := hg
  have e : T.opts a = {h,k} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset hh (singleton_subset_iff.mpr hk))
    (by rw [bin a,card_pair ne]))
  have hx := T.opt_at a x
  rw [e,mem_insert,mem_singleton] at hx
  rcases hx with f|f
  · exact (w ((T.evt_spec hh x).mpr f)).elim
  exact (T.evt_spec hk x).mpr f

lemma Follows.equal_events {s t : Tip T} (bin : Binary T)
    (fit : Follows s t) (rigid : ¬Flexible T s.edge) : T.evt s.h = T.evt t.h := by
  obtain ⟨h,hh,k,hk,e⟩ := not_not.mp rigid
  rw [fit.1] at hk
  obtain ⟨g,u,v⟩ := fit.2
  by_cases eh : h = s.h
  · rw [← eh,e]
    exact congrArg _ (Floor.one_choice hk t.ok (by rw [← e,eh]; exact u) v)
  have ek : k ≠ t.h := fun ek => eh (Floor.one_choice hh s.ok (by rw [e,ek]; exact v) u)
  rw [different bin hh s.ok eh,different bin hk t.ok ek,e]

lemma flex_end {a : Rim P} (flex : Flexible T a) {h : Pose} (hh : h ∈ T.opts a) :
    h ∉ T.opts (next a) := fun hn => flex ⟨_,hh,_,hn,rfl⟩

lemma slot_unique (a : Rim P) {s t : View P} (e : optionAt a s = optionAt a t) :
    s a = t a := by
  have p : (s a).1 = (t a).1 := congrArg Pose.k e
  have q : (optionAt a t).put (s a).2.val = out a.val := by
    rw [← e]; exact add_sub_cancel _ _
  exact Prod.ext p (Subtype.ext ((optionAt a t).put_inj (q.trans
    (show (optionAt a t).put (t a).2.val = out a.val from add_sub_cancel _ _).symm)))

lemma option_step (bin : Binary T) {a : Rim P} (rigid : ¬Flexible T a)
    {x y : V} (h : optionAt a (star T.m x) = optionAt a (star T.m y)) :
    optionAt (next a) (star T.m x) = optionAt (next a) (star T.m y) := by
  let s : Tip T := ⟨a,_,T.opt_at a x⟩
  let t : Tip T := ⟨next a,_,T.opt_at (next a) x⟩
  have f : Follows s t := ⟨rfl,_,T.leads a x,T.leads (next a) x⟩
  have hb : readAt T.m y ∈ T.evt t.h := by
    rw [← f.equal_events bin rigid]
    exact (T.evt_spec s.ok y).mpr h.symm
  exact ((T.evt_spec t.ok y).mp hb).symm

lemma other_flex (o : Obstruction T) (b : Rim P) :
    ∃ a : Rim P, Flexible T a ∧ a ≠ b := by
  by_contra! single
  have inj : Set.InjOn (optionAt (next b)) ↑(library T.m) := by
    intro s hs t ht eq
    obtain ⟨x,rfl⟩ := (mem_library _ _).mp hs
    obtain ⟨y,rfl⟩ := (mem_library _ _).mp ht
    funext u
    apply slot_unique
    obtain ⟨i,rfl⟩ := boundary_tour o.poly o.tiles (next b) u
    induction i with
    | zero => exact eq
    | succ i ih =>
      rw [iterate_succ_apply']
      by_cases h : Flexible T (next^[i] (next b))
      · rw [single _ h]
        exact eq
      exact option_step o.bin h ih
  have c := card_image_iff.mpr inj
  change (T.opts (next b)).card = _ at c
  have l := o.large
  rw [o.bin _] at c
  omega

lemma two_flex (o : Obstruction T) :
    ∃ a b : Rim P, Flexible T a ∧ Flexible T b ∧ a ≠ b := by
  obtain ⟨p⟩ := rim_nonempty o.poly
  obtain ⟨b,hb,_⟩ := other_flex o p
  obtain ⟨a,ha,ne⟩ := other_flex o b
  exact ⟨a,b,ha,hb,ne⟩

lemma positive_cuts (o : Obstruction T) : (cuts T).Nonempty := by
  obtain ⟨a,_,ha,_⟩ := two_flex o
  let s : Tip T := ⟨_,_,T.opt_at a 0⟩
  exact ⟨s,(mem_cuts _).mpr (flex_end ha s.ok)⟩

lemma exact_cuts (o : Obstruction T) :
    8 ≤ (cuts T).card ∧ (cuts T).card ≤ 12 ∧
      (∑ s ∈ cuts T, turn s.edge) = 8 := by
  obtain ⟨le,v⟩ := cut_count o
  exact ⟨(v (positive_cuts o)).2,le,(v (positive_cuts o)).1⟩

/-! Last tips of maximal seams. -/

abbrev Port {P : Finset V} (T : Floor P) := {s : Tip T // s.Ended}

noncomputable instance portFintype : Fintype (Port T) := by
  classical
  exact Subtype.fintype _

lemma port_count (o : Obstruction T) : 8 ≤ Fintype.card (Port T) ∧ Fintype.card (Port T) ≤ 12 := by
  classical
  have eq : Fintype.card (Port T) = (cuts T).card := Fintype.card_subtype _
  rw [eq]
  exact ⟨(exact_cuts o).1,(exact_cuts o).2.1⟩

namespace Routing
variable (R : Routing T)

lemma projects (t : Tip T) (n : ℕ) : (R.forward^[n] t).edge = next^[n] t.edge := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← R.next_edge,ih]

lemma reach_end (o : Obstruction T) (s : Tip T) :
    ∃ i : ℕ, (R.forward^[i] s).Ended := by
  obtain ⟨a,_,h,_⟩ := two_flex o
  obtain ⟨n,he⟩ := boundary_tour o.poly o.tiles s.edge a
  apply Exists.intro n
  apply flex_end _ (Tip.ok _)
  rw [R.projects,he]
  exact h

lemma propagates {s t : Tip T} (h : s.Continues t) : R.forward s = t := by
  have f := R.fit s
  exact Tip.continues_unique (f.cont (Tip.together h)) h

noncomputable def seek (o : Obstruction T) (s : Tip T) : Port T := by
  classical
  exact ⟨_,Nat.find_spec (R.reach_end o s)⟩

lemma seek_stop (o : Obstruction T) {s : Tip T} (h : s.Ended) :
    R.seek o s = ⟨s,h⟩ := by
  classical
  apply Subtype.ext
  change R.forward^[Nat.find (R.reach_end o s)] s = s
  rw [Nat.eq_zero_of_le_zero (Nat.find_min' (R.reach_end o s) (m:=0) h),iterate_zero_apply]

lemma seek_step (o : Obstruction T) {s : Tip T} (h : ¬s.Ended) :
    R.seek o s = R.seek o (R.forward s) := by
  classical
  let i := Nat.find (R.reach_end o s)
  let j := Nat.find (R.reach_end o (R.forward s))
  have p : R.forward^[i] s |>.Ended := Nat.find_spec (R.reach_end o s)
  have p' : (R.forward^[j] (R.forward s)).Ended := Nat.find_spec (R.reach_end o (R.forward s))
  have hi : i ≤ j+1 := Nat.find_min' (R.reach_end o s) p'
  have nz : i ≠ 0 := by intro z; rw [z] at p; exact h p
  have hj : j ≤ i-1 := Nat.find_min' (R.reach_end o (R.forward s))
    (by rw [← iterate_succ_apply,show (i-1).succ=i by omega]; exact p)
  apply Subtype.ext
  change R.forward^[i] s = R.forward^[j] (R.forward s)
  rw [show i=j+1 by omega,iterate_succ_apply]

lemma seek_ind (o : Obstruction T) {p : Tip T → Prop}
    (base : ∀ s, s.Ended → p s)
    (step : ∀ s, ¬s.Ended → p (R.forward s) → p s) (s : Tip T) : p s := by
  obtain ⟨n,h⟩ := R.reach_end o s
  induction n generalizing s with
  | zero => exact base s h
  | succ n ih =>
    by_cases he : s.Ended
    · exact base s he
    exact step _ he (ih _ h)

lemma seek_motion (o : Obstruction T) (t : Tip T) : (R.seek o t).val.h = t.h := by
  apply R.seek_ind o (p:=fun s => (R.seek o s).val.h = s.h) _ _ t
  · intro s h
    rw [R.seek_stop o h]
  intro s h ih
  rw [R.seek_step o h,ih,(R.fit s).same h]

lemma seek_reverse (o : Obstruction T) (t : Tip T) :
    R.seek o (R.seek o t).val.rev = R.seek o t.rev := by
  apply R.seek_ind o (p:=fun s => R.seek o (R.seek o s).val.rev = R.seek o s.rev) _ _ t
  · intro s h
    rw [R.seek_stop o h]
  intro s h ih
  have b := Tip.backwards o ((R.fit s).cont h)
  rw [R.seek_step o h,ih,R.seek_step o (Tip.together b),R.propagates b]

lemma pair_inv (o : Obstruction T) :
    Involutive (fun x : Port T => R.seek o x.val.rev) := by
  intro x
  dsimp only
  rw [R.seek_reverse o,Tip.rev_rev,R.seek_stop o x.property]

noncomputable def pairEnd (o : Obstruction T) : Equiv.Perm (Port T) :=
  (R.pair_inv o).toPerm _

noncomputable def vertexEnd (o : Obstruction T) : Equiv.Perm (Port T) :=
  R.vertexMap.subtypeEquiv (fun s => (R.ends o s).symm)

noncomputable def circle (o : Obstruction T) : Equiv.Perm (Port T) :=
  (R.vertexEnd o).trans (R.pairEnd o)

lemma vertexEnd_val (o : Obstruction T) (x : Port T) :
    (R.vertexEnd o x).val = (R.forward x.val).rev := rfl

lemma circle_seek (o : Obstruction T) (x : Port T) :
    R.circle o x = R.seek o (R.forward x.val) := by
  change R.seek o (R.forward x.val).rev.rev = _
  rw [Tip.rev_rev]

lemma circle_motion (o : Obstruction T) (x : Port T) :
    (R.circle o x).val.h = (R.forward x.val).h := by
  rw [circle_seek,seek_motion]

lemma reverse_circle (o : Obstruction T) (x : Port T) :
    R.pairEnd o (R.circle o x) = R.vertexEnd o x :=
  R.pair_inv o (R.vertexEnd o x)

end Routing

/-! Associate a diagram of directed junctions to a routing. -/

lemma twin_exists (b : Binary T) (s : Tip T) : ∃ t : Tip T, t.edge = s.edge ∧ t.h ≠ s.h := by
  obtain ⟨u,hu,h⟩ := exists_mem_ne (s:=T.opts s.edge) (by rw [b s.edge]; decide) s.h
  exact ⟨⟨_,_,hu⟩,rfl,h⟩

noncomputable def twin (b : Binary T) (s : Tip T) := (twin_exists b s).choose

lemma twin_edge (b : Binary T) (s : Tip T) : (twin b s).edge = s.edge :=
  (twin_exists b s).choose_spec.1

lemma twin_ne (b : Binary T) (s : Tip T) : (twin b s).h ≠ s.h :=
  (twin_exists b s).choose_spec.2

lemma twin_case (b : Binary T) {s t : Tip T} (he : t.edge = s.edge) :
    t = s ∨ t = twin b s := by
  have ok : (twin b s).h ∈ T.opts s.edge := twin_edge b s ▸ (twin b s).ok
  have eq : T.opts s.edge = {(twin b s).h,s.h} :=
    Eq.symm (eq_of_subset_of_card_le (insert_subset ok (singleton_subset_iff.mpr s.ok))
      (by rw [b _,card_pair (twin_ne b s)]))
  have ha := t.ok
  rw [he,eq,mem_insert,mem_singleton] at ha
  exact ha.elim (fun h => .inr (Tip.ext (he.trans (twin_edge _ _).symm) h))
    (fun h => .inl (Tip.ext he h))

lemma twin_twice (b : Binary T) : Involutive (twin b) := by
  intro s
  rcases twin_case b ((twin_edge b s).symm) with e|e
  · exact (twin_ne b s (congrArg Tip.h e.symm)).elim
  exact e.symm

lemma twin_evt (b : Binary T) (s : Tip T) :
    T.evt (twin b s).h = T.loc \ T.evt s.h :=
  different b s.ok (twin_edge b s ▸ (twin b s).ok) (twin_ne b s).symm

namespace Port

noncomputable def swap (o : Obstruction T) (p : Port T) : Port T := by
  classical
  refine if h : Flexible T p.val.edge then ⟨twin o.bin p.val,?_⟩ else p
  exact flex_end (by rw [twin_edge]; exact h) (twin o.bin p.val).ok

lemma swap_val (o : Obstruction T) {p : Port T} (h : Flexible T p.val.edge) :
    (swap o p).val = twin o.bin p.val := by
  classical
  exact congrArg Subtype.val (dif_pos h)

lemma swap_same (o : Obstruction T) {p : Port T} (h : ¬Flexible T p.val.edge) :
    swap o p = p := by
  classical
  exact dif_neg h

lemma swap_edge (o : Obstruction T) (p : Port T) : (swap o p).val.edge = p.val.edge := by
  by_cases h : Flexible T p.val.edge
  · rw [swap_val o h,twin_edge]
  rw [swap_same o h]

lemma swap_fixed (o : Obstruction T) (p : Port T) : swap o p = p ↔ ¬Flexible T p.val.edge := by
  refine ⟨fun e h => ?_,swap_same o⟩
  have u := swap_val o h
  rw [e] at u
  exact twin_ne o.bin p.val (congrArg Tip.h u.symm)

lemma swap_twice (o : Obstruction T) : Involutive (swap o) := by
  intro p
  by_cases h : Flexible T p.val.edge
  · apply Subtype.ext
    rw [swap_val o (by rw [swap_edge]; exact h),swap_val o h,twin_twice o.bin]
  rw [swap_same o h,swap_same o h]

end Port

structure Diagram (α : Type) where
  circle : Equiv.Perm α
  corner : Equiv.Perm α
  swap : α → α
  weight : α → ℕ

namespace Diagram
variable {α : Type} (D : Diagram α)

/-- Partner of the seam ending at an index. -/
def pair (p : α) := D.circle (D.corner.symm p)

/-- Partner of the seam starting at an index. -/
def partner (p : α) := D.circle.symm (D.corner p)

def arrival (p : α) := D.weight (D.corner.symm p)

/-- Reroute corners at flexible joins. Color the two boundary circles,
    using either one or both circles for a finite flat gluing. -/
structure Pattern where
  color : α → Bool
  apart : ∃ p, color (D.swap p) ≠ color p
  pick : α → α
  localChoice : ∀ p, pick p = p ∨ pick p = D.swap p
  along : ∀ p, color (D.circle (pick p)) = color p
  use : Bool → Prop
  someColor : ∃ c, use c
  closed : ∀ p, use (color p) → use (color (D.pair p))
  flat : ∀ p, use (color p) → ∃ n : ℕ,
    (D.corner ∘ pick)^[n] p = p ∧ cost (D.corner ∘ pick) D.arrival p n = 4

end Diagram

noncomputable def diagram (o : Obstruction T) (R : Routing T) : Diagram (Port T) where
  circle := R.circle o
  corner := R.vertexEnd o
  swap := Port.swap o
  weight p := sector p.val.edge

lemma diagram_pair (o : Obstruction T) (R : Routing T) (p : Port T) :
    (diagram o R).pair p = R.pairEnd o p := by
  change R.pairEnd o (R.vertexEnd o ((R.vertexEnd o).symm p)) = _
  rw [Equiv.apply_symm_apply]

lemma pair_seek (o : Obstruction T) (R : Routing T) (s : Tip T) :
    (diagram o R).pair (R.seek o s) = R.seek o s.rev := by
  rw [diagram_pair]
  exact R.seek_reverse _ _

lemma pairing_ends (o : Obstruction T) (R : Routing T) : Involutive (diagram o R).pair := by
  intro p
  rw [diagram_pair,diagram_pair]
  exact R.pair_inv o _

lemma pairing_starts (o : Obstruction T) (R : Routing T) :
    Involutive (diagram o R).partner := by
  intro p
  let L := diagram o R
  have u : ∀ a, L.partner a = L.corner.symm (L.pair (L.corner a)) := by
    intro a
    apply L.corner.injective
    rw [Equiv.apply_symm_apply]
    apply (show Involutive L.pair from pairing_ends o R).injective
    rw [show L.pair (L.pair _) = _ from pairing_ends o R (L.corner a)]
    simp [Diagram.pair,Diagram.partner]
  change L.partner (L.partner p) = _
  rw [u p,u,Equiv.apply_symm_apply,show L.pair (L.pair _) = _ from pairing_ends o R (L.corner p),
    Equiv.symm_apply_apply]

namespace Sheet

variable {o : Obstruction T} {R : Routing T} (G : (diagram o R).Pattern)

noncomputable def ink (s : Tip T) := G.color (R.seek o s)

lemma ink_end (p : Port T) : ink G p.val = G.color p := by
  unfold ink
  rw [R.seek_stop o p.property]

lemma ink_inside {s : Tip T} (h : ¬s.Ended) : ink G s = ink G (R.forward s) := by
  unfold ink
  rw [R.seek_step o h]

lemma pick_edge (p : Port T) : (G.pick p).val.edge = p.val.edge := by
  rcases G.localChoice p with h|h
  · rw [h]
  rw [h]
  exact Port.swap_edge o p

lemma ink_next (p : Port T) : ink G (R.forward (G.pick p).val) = G.color p := by
  unfold ink
  rw [← R.circle_seek]
  exact G.along _

lemma line (s : Tip T) : ∃ t : Tip T, t.edge = next s.edge ∧ ink G t = ink G s := by
  by_cases h : s.Ended
  · let p : Port T := ⟨s,h⟩
    refine ⟨R.forward (G.pick p).val, ?_,?_⟩
    · rw [← R.next_edge,pick_edge]
    rw [ink_next,show ink G s = _ from ink_end G p]
  exact ⟨R.forward s,(R.next_edge s).symm,(ink_inside G h).symm⟩

lemma all_ink (i : Bool) (a : Rim P) : ∃ t : Tip T, t.edge = a ∧ ink G t = i := by
  obtain ⟨p,h⟩ := G.apart
  have e : ((diagram o R).swap p).val.edge = p.val.edge := Port.swap_edge o p
  have first : ∃ t : Tip T, t.edge = p.val.edge ∧ ink G t = i := by
    by_cases v : G.color p = i
    · exact ⟨p.val,rfl,(ink_end G p).trans v⟩
    have both : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
    have eq : G.color ((diagram o R).swap p) = i := both _ _ _ h v
    exact ⟨_,e,(ink_end G _).trans eq⟩
  obtain ⟨n,rfl⟩ := boundary_tour o.poly o.tiles p.val.edge a
  induction n with
  | zero => exact first
  | succ n ih =>
    obtain ⟨s,hs,hi⟩ := ih
    obtain ⟨t,ht,hw⟩ := line G s
    exact ⟨t,by rw [ht,hs,iterate_succ_apply'],hw.trans hi⟩

noncomputable def read (i : Bool) (a : Rim P) := (all_ink G i a).choose

lemma read_edge (i : Bool) (a : Rim P) : (read G i a).edge = a :=
  (all_ink G i a).choose_spec.1
lemma read_ink (i : Bool) (a : Rim P) : ink G (read G i a) = i :=
  (all_ink G i a).choose_spec.2

lemma different_colors (s : Tip T) : ink G (twin o.bin s) ≠ ink G s := by
  intro eq
  obtain ⟨t,he,hi⟩ := all_ink G (!ink G s) s.edge
  have u : ink G t = ink G s := by
    rcases twin_case o.bin he with rfl|h
    · rfl
    rw [h,eq]
  rw [u] at hi
  exact (Bool.ne_not.mpr rfl) hi

lemma read_eq (s : Tip T) : read G (ink G s) s.edge = s := by
  rcases twin_case o.bin (read_edge G (ink G s) s.edge) with e|e
  · exact e
  exact (different_colors G s (e ▸ read_ink G (ink G s) s.edge)).elim

abbrev Layer := {i : Bool // G.use i}
abbrev Slot := Layer G × Rim P

noncomputable def get (q : Slot G) := read G q.1.val q.2

lemma get_ink (q : Slot G) : ink G (get G q) = q.1.val := read_ink _ _ _
lemma get_edge (q : Slot G) : (get G q).edge = q.2 := read_edge _ _ _

lemma get_inj : Injective (get G) := by
  intro a b e
  exact Prod.ext
    (Subtype.ext (by rw [← get_ink G a,e,get_ink]))
    (by rw [← get_edge G a,e,get_edge])

lemma flip_active {s : Tip T} (h : G.use (ink G s)) : G.use (ink G s.rev) := by
  have t := G.closed _ h
  rw [pair_seek] at t
  exact t

noncomputable def glueMap (q : Slot G) : Slot G :=
  let s := get G q
  let hs : G.use (ink G s) := by rw [show s = get G q by rfl,get_ink]; exact q.1.property
  (⟨ink G s.rev,flip_active G hs⟩,s.back)

lemma get_glue (q : Slot G) : get G (glueMap G q) = (get G q).rev :=
  read_eq _ _

lemma glue_inv : Involutive (glueMap G) := by
  intro q
  apply get_inj
  rw [get_glue,get_glue,Tip.rev_rev]

lemma glue_edge (q : Slot G) : (glueMap G q).2 = (get G q).back := rfl

lemma joint_sector (q : Slot G) {p : Port T} (h : get G q = p.val.rev) :
    sector (glueMap G q).2 = (diagram o R).arrival ((diagram o R).corner (G.pick p)) := by
  rw [glue_edge,h]
  change sector p.val.rev.rev.edge = _
  rw [Tip.rev_rev,Diagram.arrival,Equiv.symm_apply_apply]
  change _ = sector (G.pick p).val.edge
  rw [pick_edge]

lemma joint_step (q : Slot G) {p : Port T} (h : get G q = p.val.rev) :
    get G (roundNext (glueMap G) q) = ((diagram o R).corner (G.pick p)).val.rev := by
  change read G (ink G (get G q).rev) (next (get G q).rev.edge) =
    (R.forward (G.pick p).val).rev.rev
  rw [h,Tip.rev_rev,Tip.rev_rev,ink_end]
  have e : (R.forward (G.pick p).val).edge = next p.val.edge := by
    rw [← R.next_edge,pick_edge]
  rw [← e,← ink_next G p,read_eq]


lemma closed_joint (q : Slot G) (h : (get G q).rev.Ended) :
    (walk (stitch (glueMap G)))^[4] (edgeFlag q) = edgeFlag q := by
  let p : Port T := ⟨_,h⟩
  have eq : get G q = p.val.rev := (Tip.rev_rev _).symm
  have act : G.use (G.color p) := by
    rw [← ink_end G p]
    exact flip_active G (by rw [get_ink]; exact q.1.property)
  let u := (diagram o R).corner ∘ G.pick
  let w := (diagram o R).arrival
  have trace (i : ℕ) : ∃ r : Slot G, get G r = (u^[i] p).val.rev ∧
      (walk (stitch (glueMap G)))^[cost u w p i] (edgeFlag q) = edgeFlag r := by
    induction i with
    | zero => exact ⟨q,eq,rfl⟩
    | succ i ih =>
      obtain ⟨r,hr,he⟩ := ih
      refine ⟨roundNext (glueMap G) r,?_,?_⟩
      · rw [iterate_succ_apply']
        exact joint_step _ _ hr
      rw [cost,add_comm,iterate_add_apply,he,iterate_succ_apply']
      change (walk _)^[(diagram o R).arrival ((diagram o R).corner (G.pick _))] _ = _
      rw [← joint_sector G r hr,walk_to_next]
  obtain ⟨n,hn,c⟩ := G.flat p act
  obtain ⟨r,hr,he⟩ := trace n
  change u^[n] p = p at hn
  change cost u w p n = 4 at c
  rw [hn,← eq] at hr
  rw [c,get_inj G hr] at he
  exact he

lemma inside_step {q : Slot G} (h : ¬(get G q).rev.Ended) :
    get G (roundNext (glueMap G) q) = R.forward (get G q).rev := by
  change read G (ink G (get G q).rev) (next (get G q).rev.edge) = _
  rw [ink_inside G h,R.next_edge,read_eq]

lemma closed_inside (q : Slot G) (h : ¬(get G q).rev.Ended) :
    (walk (stitch (glueMap G)))^[4] (edgeFlag q) = edgeFlag q := by
  let r := roundNext (glueMap G) q
  have l : (get G q).rev.Continues (get G r) := by
    unfold r
    rw [inside_step G h]
    exact (R.fit _).cont h
  have m := Tip.backwards o l
  rw [Tip.rev_rev] at m
  have eq : roundNext (glueMap G) r = q := by
    apply get_inj
    rw [inside_step G (Tip.together m),R.propagates m]
  have a : sector (glueMap G r).2 + sector (glueMap G q).2 = 4 := by
    rw [glue_edge,glue_edge,add_comm]
    have a := Tip.turns_cancel o l
    rw [Tip.rev_edge] at a
    exact a
  rw [← a,iterate_add_apply,walk_to_next]
  change (walk (stitch (glueMap G)))^[sector (glueMap G r).2] (edgeFlag r) = edgeFlag q
  rw [walk_to_next,eq]

theorem excluded : ¬Nonempty ((diagram o R).Pattern) := by
  rintro ⟨H⟩
  obtain ⟨i,hi⟩ := H.someColor
  let : Nonempty (Layer H) := ⟨⟨i,hi⟩⟩
  apply o.nr
  apply flat_tiling o.poly (stitch_inv (glue_inv H)) (stitch_inner _)
  apply check_edges (glue_inv H)
  intro q
  by_cases h : (get H q).rev.Ended
  · exact closed_joint _ _ h
  exact closed_inside _ _ h

end Sheet

/-! Which turns at the junctions can actually occur? -/

namespace Diagram
variable {α : Type} (B : Diagram α)

def Same (p q : α) := q = p ∨ q = B.swap p

def Link (p q : α) := B.Same (B.corner p) q

def Possible (p q : α) :=
  B.Link p q ∧ (
    (∃ r, B.Link q r ∧ B.Link r p ∧ B.weight p + B.weight q + B.weight r = 4) ∨
    (∃ r s, B.Link q r ∧ B.Link r s ∧ B.Link s p ∧
      B.weight p + B.weight q + B.weight r + B.weight s = 4))

end Diagram

namespace Realization

variable (o : Obstruction T) (R : Routing T)

lemma same_edge {p q : Port T} (h : (diagram o R).Same p q) :
    q.val.edge = p.val.edge := by
  rcases h with h|h
  · rw [h]
  rw [h]
  exact Port.swap_edge o p

lemma same_given {p q : Port T} (h : q.val.edge = p.val.edge)
    (j : Joint T p.val.h (R.forward q.val).h) : (diagram o R).Same p q := by
  by_cases c : Flexible T p.val.edge
  · rcases twin_case o.bin h with k|k
    · exact .inl (Subtype.ext k)
    exact .inr (Subtype.ext (k.trans (Port.swap_val o c).symm))
  obtain ⟨g,hg,hg'⟩ := j
  have r := (R.fit q.val).equal_events o.bin (by rw [h]; exact c)
  have e : g ∈ T.evt q.val.h := r.symm ▸ hg'
  have mem : q.val.h ∈ T.opts p.val.edge := h ▸ q.val.ok
  exact .inl (Subtype.ext (Tip.ext h (Floor.one_choice mem p.val.ok e hg)))

lemma distinct {p q : Port T} (a : (diagram o R).Same p q)
    (b : (diagram o R).Same ((diagram o R).corner p) ((diagram o R).corner q)) :
    q = p := by
  have k : (R.forward q.val).edge = (R.forward p.val).edge := by
    rw [← R.next_edge,← R.next_edge,same_edge _ _ a]
  have v : (R.forward q.val).back = (R.forward p.val).back := same_edge _ _ b
  have aux (s t : Tip T) (e : s.edge = t.edge) (d : s.back = t.back) : s = t := by
    have ang := congrArg (fun z : Rim P => z.val.2) d
    rw [Tip.dir_back,Tip.dir_back,e] at ang
    have eq := neg_injective (add_right_cancel ang)
    have pos := congrArg (fun z : Rim P => z.val.1.val) d
    rw [Tip.cell_back,Tip.cell_back,e] at pos
    exact Tip.ext e (inv_injective (pose_at_cell (by rw [Pose.ang_inv,Pose.ang_inv,eq]) pos))
  exact Subtype.ext (R.forward.injective (aux _ _ k v))

def Key (R : Routing T) (x : Site T) (p : Port T) : Prop := x.tip = R.forward p.val

include o in
lemma Key.begins {x : Site T} {p : Port T} (k : Key R x p) :
    x.tip.Begins := by
  rw [show x.tip = _ from k]
  exact ((R.fit p.val).boundary o).mp p.property

include o in
lemma exists_key {x : Site T} (h : x.tip.Begins) : ∃ p, Key R x p := by
  let t := R.forward.symm x.tip
  have e : R.forward t = x.tip := R.forward.apply_symm_apply _
  have c : t.Ended := ((R.fit t).boundary o).mpr (e.symm ▸ h)
  exact ⟨⟨_,c⟩,e.symm⟩

lemma key_link {x : Site T} {p q : Port T} (u : Key R x p) (v : Key R x.hop q) :
    (diagram o R).Link p q ∧ x.size = (diagram o R).weight q := by
  have h : ((diagram o R).corner p).val = x.tip.rev :=
    congrArg Tip.rev (show R.forward p.val = _ from u.symm)
  have k : q.val.edge = x.tip.back := by
    apply next_inj
    rw [R.next_edge,← show x.hop.tip = _ from v]
    rfl
  refine ⟨same_given o R (by rw [h]; exact k) ?_,congrArg sector k.symm⟩
  rw [h,← show x.hop.tip = _ from v]
  exact ⟨_,T.evt_inv x.real,x.hop.real⟩

lemma possible {p q : Port T} (l : (diagram o R).Link p q)
    (j : Joint T ((diagram o R).corner p).val.h (R.forward q.val).h) :
    (diagram o R).Possible p q := by
  let t := ((diagram o R).corner p).val
  have fit : Follows t (R.forward q.val) := ⟨by rw [← R.next_edge,same_edge _ _ l], j⟩
  obtain ⟨x,hx,hy⟩ := fit.actual
  have a : Key R x p := hx.trans (Tip.rev_rev _)
  have b : Key R x.hop q := hy
  obtain ⟨r,c⟩ := exists_key o R (x.hop.begins_imp o (Key.begins o R b))
  obtain ⟨_,w₁⟩ := key_link o R a b
  obtain ⟨v₂,w₂⟩ := key_link o R b c
  refine ⟨l,?_⟩
  rcases x.full (Key.begins o R a) with ⟨k,h⟩|⟨k,h⟩
  · obtain ⟨v₃,w₃⟩ := key_link o R c (show Key R x.hop.hop.hop p by rw [h]; exact a)
    refine .inl ⟨r,v₂,v₃,?_⟩
    omega
  obtain ⟨s,d⟩ := exists_key o R (x.hop.hop.begins_imp o (Key.begins o R c))
  obtain ⟨v₃,w₃⟩ := key_link o R c d
  obtain ⟨v₄,w₄⟩ := key_link o R d (show Key R x.hop.hop.hop.hop p by rw [h]; exact a)
  refine .inr ⟨r,s,v₂,v₃,v₄,?_⟩
  omega

lemma forward_possible (p : Port T) :
    (diagram o R).Possible p ((diagram o R).corner p) :=
  possible o R (.inl rfl) (R.fit _).2

def literal (R : Routing T) (p : Port T) := T.evt (R.forward p.val).h

lemma on_circle (p : Port T) :
    T.evt ((diagram o R).circle p).val.h = literal R p :=
  congrArg T.evt (R.circle_motion o p)

lemma complement {p : Port T} (h : (diagram o R).swap p ≠ p) :
    literal R ((diagram o R).swap p) = T.loc \ literal R p := by
  have k : (R.forward (Port.swap o p).val).edge = (R.forward p.val).edge := by
    rw [← R.next_edge,← R.next_edge,Port.swap_edge]
  have m : (R.forward (Port.swap o p).val).h ∈ T.opts (R.forward p.val).edge :=
    k ▸ (R.forward (Port.swap o p).val).ok
  exact different o.bin (R.forward p.val).ok m
    (fun eq => h (Subtype.ext (R.forward.injective (Tip.ext k eq.symm))))

lemma missing {p : Port T} (flex : (diagram o R).swap p ≠ p)
    (fail : ¬(diagram o R).Possible ((diagram o R).corner.symm p) ((diagram o R).swap p)) :
    T.evt p.val.h ⊆ literal R p := by
  intro q hq
  by_contra h
  have u : q ∈ literal R ((diagram o R).swap p) := by
    rw [complement o R flex]
    exact ⟨hq.1,h⟩
  apply fail
  apply possible
  · unfold Diagram.Link
    rw [Equiv.apply_symm_apply]
    exact .inr rfl
  rw [Equiv.apply_symm_apply]
  exact ⟨q,hq,u⟩

lemma extra {p : Port T} (flex : (diagram o R).swap p ≠ p) :
    (diagram o R).Possible ((diagram o R).corner.symm p) ((diagram o R).swap p) ∨
    (diagram o R).Possible ((diagram o R).corner.symm ((diagram o R).swap p)) p := by
  by_contra! h
  have d : Flexible T p.val.edge := not_not.mp ((Port.swap_fixed o p).not.mp flex)
  have l := missing o R flex h.1
  apply d
  refine ⟨_,p.val.ok,_,?_,Set.Subset.antisymm l ?_⟩
  · rw [R.next_edge]
    exact (R.forward p.val).ok
  intro q hq
  by_contra hn
  have m : q ∈ T.evt ((diagram o R).swap p).val.h := by
    change q ∈ T.evt (Port.swap o p).val.h
    rw [Port.swap_val o d,twin_evt]
    exact ⟨hq.1,hn⟩
  apply h.2
  apply possible
  · unfold Diagram.Link
    rw [Equiv.apply_symm_apply]
    exact .inr (Port.swap_twice o p).symm
  rw [Equiv.apply_symm_apply]
  exact ⟨q,m,hq⟩

lemma steady {p : Port T} (h : (diagram o R).swap p = p) :
    T.evt p.val.h = literal R p :=
  (R.fit p.val).equal_events o.bin ((Port.swap_fixed o p).mp h)

lemma partners (p : Port T) : (R.forward ((diagram o R).partner p).val).h =
    (R.forward p.val).h⁻¹ := by
  rw [← R.circle_motion o]
  change ((diagram o R).circle ((diagram o R).partner p)).val.h = _
  rw [Diagram.partner,Equiv.apply_symm_apply]
  rfl

lemma not_opposite (p : Port T) :
    literal R ((diagram o R).partner p) ≠ T.loc \ literal R p := by
  intro h
  unfold literal at h
  rw [partners] at h
  apply o.nd
  apply T.unit_pair (R.forward p.val).ok
  intro g hg
  rw [h,Set.mem_sdiff]
  simp only [hg,true_and,not_not]

noncomputable def level (R : Routing T) (X : Set Pose) : ℤ := by
  classical
  exact Int.ofNat (univ.filter (fun p : Port T => NoMore (literal R p) X)).card

noncomputable def rank (R : Routing T) (X : Set Pose) :=
  level R X - level R (T.loc \ X)

lemma level_le {X Y : Set Pose} (h : NoMore X Y) : level R X ≤ level R Y := by
  classical
  apply Int.ofNat_le.mpr
  exact card_le_card fun p hp => mem_filter.mpr
    ⟨mem_univ _,((mem_filter.mp hp).2).trans h⟩

lemma rank_le {X Y : Set Pose} (h : NoMore X Y) (hx : X ⊆ T.loc) (hy : Y ⊆ T.loc) :
    rank R X ≤ rank R Y := by
  unfold rank
  exact sub_le_sub (level_le R h) (level_le R (h.compl hx hy))

lemma rank_lt {X : Set Pose} (hx : X ⊆ T.loc) (p : Port T)
    (sub : X ⊆ literal R p) (strict : ¬NoMore (literal R p) X) :
    rank R X < rank R (literal R p) := by
  classical
  have h := NoMore.of_subset sub
  have hy : literal R p ⊆ T.loc := evt_sub _ _
  suffices h' : level R X < level R (literal R p) by
    have := level_le R (h.compl hx hy)
    unfold rank
    omega
  apply Int.ofNat_lt.mpr
  refine card_lt_card ⟨?_,?_⟩
  · intro q hq
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hq).2).trans h⟩
  intro bad
  exact strict (mem_filter.mp (bad (mem_filter.mpr
    ⟨mem_univ p,NoMore.of_subset Set.Subset.rfl⟩))).2

lemma opposite_rank {p : Port T} (h : (diagram o R).swap p ≠ p) :
    rank R (literal R ((diagram o R).swap p)) = -rank R (literal R p) := by
  have e : T.loc \ (T.loc \ literal R p) = literal R p :=
    Set.sdiff_sdiff_cancel_left (evt_sub T _)
  rw [complement o R h,rank,e,rank,neg_sub]

lemma linked_rank (p : Port T) :
    rank R (literal R ((diagram o R).partner p)) = rank R (literal R p) := by
  unfold literal
  rw [partners]
  apply le_antisymm
  · apply rank_le R _ (evt_sub _ _) (evt_sub _ _)
    simpa only [inv_inv] using NoMore.reciprocity T (R.forward p.val).h⁻¹
  exact rank_le R (NoMore.reciprocity T _) (evt_sub _ _) (evt_sub _ _)

lemma forced_rank {p : Port T} (h : (diagram o R).swap p ≠ p)
    (fail : ¬(diagram o R).Possible ((diagram o R).corner.symm p) ((diagram o R).swap p)) :
    rank R (literal R ((diagram o R).circle.symm p)) < rank R (literal R p) := by
  rw [← on_circle o R,Equiv.apply_symm_apply]
  have l := missing o R h fail
  apply rank_lt R (evt_sub _ _) _ l
  apply NoMore.strict_evt p.val.ok (R.forward p.val).ok l
  intro eq
  have c : Flexible T p.val.edge := not_not.mp ((Port.swap_fixed o p).not.mp h)
  exact c ⟨_,p.val.ok,_,by rw [R.next_edge]; exact (R.forward p.val).ok,eq⟩

end Realization

namespace Diagram

variable {α : Type} (B : Diagram α)

def Flexible (p : α) := B.swap p ≠ p

inductive Within (p : α) : α → Prop where
  | here : Within p p
  | more {q : α} : Within p q → ¬B.Flexible (B.circle q) → Within p (B.circle q)

def Ends (p q : α) := B.Within p (B.circle.symm q) ∧ B.Flexible q

end Diagram

namespace Realization

variable (o : Obstruction T) (R : Routing T)

lemma flex (p : Port T) : (diagram o R).Flexible p ↔ Flexible T p.val.edge :=
  not_iff_comm.mp (Port.swap_fixed o p).symm

lemma fixed_witness :
    ∃ p q, (diagram o R).Flexible p ∧ (diagram o R).Flexible q ∧ ¬(diagram o R).Same p q := by
  obtain ⟨a,b,ha,hb,ne⟩ := two_flex o
  let p : Port T := ⟨⟨_,_,T.opt_at a 0⟩,flex_end ha (T.opt_at a 0)⟩
  let q : Port T := ⟨⟨_,_,T.opt_at b 0⟩,flex_end hb (T.opt_at b 0)⟩
  exact ⟨p,q,(flex o R p).mpr ha,(flex o R q).mpr hb,fun h => ne (same_edge _ _ h).symm⟩

lemma same_of_flex {p q : Port T} (hp : (diagram o R).Flexible p)
    (eq : q.val.edge = p.val.edge) : (diagram o R).Same p q := by
  obtain h|h := twin_case o.bin eq
  · exact .inl (Subtype.ext h)
  exact .inr (Subtype.ext (h.trans (Port.swap_val o ((flex o R p).mp hp)).symm))

lemma path_event {p q : Port T} (h : (diagram o R).Within p q) :
    literal R q = literal R p := by
  induction h with
  | here => rfl
  | @more q _ hn ih =>
    exact (steady o R (not_not.mp hn)).symm.trans ((on_circle o R q).trans ih)

lemma no_opposites {p q r : Port T} (h : (diagram o R).Flexible p)
    (l : (diagram o R).Within p q) (u : (diagram o R).Within ((diagram o R).swap p) r) :
    (diagram o R).partner q ≠ r := by
  intro e
  apply not_opposite o R q
  rw [e,path_event o R u,path_event o R l,complement o R h]

lemma reach_flex (p q : Port T) (h : (diagram o R).Flexible q) :
    ∃ n : ℕ, (diagram o R).Same q ((diagram o R).circle^[n] p) := by
  let B := diagram o R
  have access (i : ℕ) : ∃ n : ℕ, R.seek o (R.forward^[i] p.val) = B.circle^[n] p := by
    induction i with
    | zero => exact ⟨0, R.seek_stop o p.property⟩
    | succ i ih =>
      obtain ⟨n,h⟩ := ih
      rw [iterate_succ_apply']
      by_cases he : (R.forward^[i] p.val).Ended
      · rw [R.seek_stop o he] at h
        refine ⟨n+1,?_⟩
        rw [iterate_succ_apply',← h]
        exact (R.circle_seek o ⟨R.forward^[i] p.val,he⟩).symm
      exact ⟨n,(R.seek_step o he).symm.trans h⟩
  obtain ⟨i,eq⟩ := boundary_tour o.poly o.tiles p.val.edge q.val.edge
  have hi : (R.forward^[i] p.val).edge = q.val.edge := (R.projects _ _).trans eq
  have ht : (R.forward^[i] p.val).Ended :=
    flex_end (by rw [hi]; exact (flex o R q).mp h) (Tip.ok _)
  obtain ⟨n,hn⟩ := access i
  rw [R.seek_stop o ht] at hn
  refine ⟨n,?_⟩
  change B.Same q (B.circle^[n] p)
  rw [← hn]
  exact same_of_flex o R h hi

include o in
lemma encountered (a : Rim P) : ∃ n : ℕ, Flexible T (next^[n] a) := by
  obtain ⟨p,_,hp,_⟩ := two_flex o
  obtain ⟨n,eq⟩ := boundary_tour o.poly o.tiles a p
  exact ⟨n,eq.symm ▸ hp⟩

noncomputable def destination (o : Obstruction T) (a : Rim P) : Rim P := by
  classical
  exact next^[Nat.find (encountered o a)] a

lemma destination_hit {a : Rim P} (h : Flexible T a) : destination o a = a := by
  classical
  unfold destination
  rw [Nat.eq_zero_of_le_zero (Nat.find_min' (encountered o a) (m:=0) h),iterate_zero_apply]

lemma destination_next {a : Rim P} (h : ¬Flexible T a) :
    destination o a = destination o (next a) := by
  classical
  let i := Nat.find (encountered o a)
  let j := Nat.find (encountered o (next a))
  have p : Flexible T (next^[i] a) := Nat.find_spec (encountered o a)
  have p' : Flexible T (next^[j] (next a)) := Nat.find_spec (encountered o (next a))
  have hi : i ≤ j+1 := Nat.find_min' (encountered o a) p'
  have nz : i ≠ 0 := by intro z; rw [z] at p; exact h p
  have hj : j ≤ i-1 := Nat.find_min' (encountered o (next a))
    (by rw [← iterate_succ_apply,show (i-1).succ=i by omega]; exact p)
  change next^[i] a = next^[j] (next a)
  rw [show i=j+1 by omega,iterate_succ_apply]

lemma destination_seek (s : Tip T) :
    destination o (R.seek o s).val.edge = destination o s.edge := by
  apply R.seek_ind o
    (p:=fun t => destination o (R.seek o t).val.edge = destination o t.edge) _ _ s
  · intro t ht
    rw [R.seek_stop o ht]
  intro t ht ih
  have nf : ¬Flexible T t.edge := fun h => ht (flex_end h t.ok)
  rw [R.seek_step o ht,ih,← R.next_edge,destination_next o nf]

lemma first_stop (p : Port T) :
    destination o ((diagram o R).circle p).val.edge = destination o (next p.val.edge) := by
  change destination o (R.circle o p).val.edge = _
  rw [R.circle_seek,destination_seek,R.next_edge]

lemma along_path {p q : Port T} (h : (diagram o R).Within p q) :
    destination o (next q.val.edge) = destination o (next p.val.edge) := by
  induction h with
  | here => rfl
  | @more q _ hn ih =>
    have nf : ¬Flexible T ((diagram o R).circle q).val.edge :=
      fun h => hn ((flex o R _).mpr h)
    rw [← destination_next o nf,first_stop,ih]

lemma endpoint {p q : Port T} (h : (diagram o R).Ends p q) :
    destination o (next p.val.edge) = q.val.edge := by
  rw [← along_path _ _ h.1,← first_stop o R,Equiv.apply_symm_apply,
    destination_hit o ((flex o R _).mp h.2)]

lemma same_stop {p q r : Port T} (h : (diagram o R).Ends p q)
    (h' : (diagram o R).Ends ((diagram o R).swap p) r) :
    (diagram o R).Same q r := by
  apply same_of_flex o R h.2
  rw [← endpoint o R h,← endpoint o R h']
  change destination o (next (Port.swap o p).val.edge) = _
  rw [Port.swap_edge]

lemma weight_total : (∑ p : Port T, (2 - ((diagram o R).weight p : ℤ))) = 8 := by
  have h := (exact_cuts o).2.2
  rw [sum_subtype (p:=Tip.Ended) _ mem_cuts] at h
  exact h

end Realization

namespace Diagram
variable {α : Type} (B : Diagram α)

def Rates : Prop :=
  ∃ r : α → ℤ,
    (∀ p, r (B.partner p) = r p) ∧
    (∀ p, ¬B.Flexible p → r (B.circle.symm p) = r p) ∧
    (∀ p, B.Flexible p → r (B.swap p) = -r p) ∧
    (∀ p, B.Flexible p → ¬B.Possible (B.corner.symm p) (B.swap p) →
      r (B.circle.symm p) < r p)

structure Admissible [Fintype α] : Prop where
  size : 8 ≤ Fintype.card α ∧ Fintype.card α ≤ 12
  totals : (∑ p, (2 - (B.weight p : ℤ))) = 8
  sectors : ∀ p, 1 ≤ B.weight p ∧ B.weight p ≤ 2
  reverse : Involutive B.partner
  exchange : Involutive B.swap
  sameWeight : ∀ p, B.weight (B.swap p) = B.weight p
  many : ∃ p q, B.Flexible p ∧ B.Flexible q ∧ ¬B.Same p q
  distinct : ∀ p q, B.Same p q → B.Same (B.corner p) (B.corner q) → q = p
  base : ∀ p, B.Possible p (B.corner p)
  extra : ∀ p, B.Flexible p →
    B.Possible (B.corner.symm p) (B.swap p) ∨ B.Possible (B.corner.symm (B.swap p)) p
  visit : ∀ p q, B.Flexible q → ∃ n : ℕ, B.Same q (B.circle^[n] p)
  meet : ∀ p q r, B.Ends p q → B.Ends (B.swap p) r → B.Same q r
  opposite : ∀ p q r, B.Flexible p → B.Within p q → B.Within (B.swap p) r → B.partner q ≠ r
  ranks : B.Rates

end Diagram

namespace Realization
variable (o : Obstruction T) (R : Routing T)

lemma rates : (diagram o R).Rates := by
  refine ⟨fun p => rank R (literal R p),linked_rank o R,?_,
    fun _ => opposite_rank o R,fun _ => forced_rank o R⟩
  intro p hp
  dsimp only
  rw [← on_circle o R,Equiv.apply_symm_apply,steady o R (not_not.mp hp)]

theorem admissible : (diagram o R).Admissible where
  size := port_count o
  totals := weight_total o R
  sectors p := ⟨(sector_range _).1,p.val.small p.property⟩
  reverse := pairing_starts o R
  exchange := Port.swap_twice o
  sameWeight p := congrArg sector (Port.swap_edge o p)
  many := fixed_witness o R
  distinct _ _ := distinct o R
  base := forward_possible o R
  extra _ := extra o R
  visit := reach_flex o R
  meet _ _ _ := same_stop o R
  opposite _ _ _ := no_opposites o R
  ranks := rates o R

end Realization

/-! Information needed for the last chord obstructions. -/

namespace Diagram
variable {α : Type} (B : Diagram α)

structure Drawing where
  point : α → V
  dir : α → D
  k : α → D
  coincident : ∀ p, point (B.swap p) = point p
  parallel : ∀ p, dir (B.swap p) = dir p
  separate : ∀ p q, B.Flexible p → B.Flexible q → point p = point q → B.Same p q
  tangent : ∀ p, dir p = dir (B.corner p) + k p + (B.weight (B.corner p) : D)
  opposite : ∀ p, k (B.partner p) = -k p
  fixed : ∀ p, B.partner p = p → k p = 2
  chord : ∀ p, point (B.circle p) - point p =
    spin (k p) (point (B.partner p) - point (B.corner p))

end Diagram

lemma vertex_inv (g : Pose) (x : V) : vertex g (vertex g⁻¹ x) = x := by
  have h : spin g.k g⁻¹.b + g.b = 0 := congrArg Pose.b (mul_inv_cancel g)
  unfold vertex
  rw [spin_add,spin_double,← spin_sum,← Pose.ang_mul,mul_inv_cancel,Pose.ang_one,
    spin_zero,add_assoc,← smul_add,h,smul_zero,add_zero]

lemma fixed_motion_angle (t : Tip T) (h : t.h⁻¹ = t.h) : t.h.k = 2 := by
  have k : -t.h.k = t.h.k := congrArg Pose.k h
  suffices ne : t.h.k ≠ 0 by
    rcases d_cases t.h.k with i|i|i|i
    · exact (ne i).elim
    · rw [i] at k; contradiction
    · exact i
    rw [i] at k; contradiction
  intro c
  have b : -spin (-t.h.k) t.h.b = t.h.b := congrArg Pose.b h
  rw [c,neg_zero,spin_zero] at b
  have z : t.h.b = 0 := by
    simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero] at b ⊢
    omega
  have id : t.h = 1 := Pose.ext c z
  have hh := t.touch
  rw [id,Pose.tile_one] at hh
  exact t.edge.property hh

namespace Realization
variable (o : Obstruction T) (R : Routing T)

lemma vertex_at (p : Port T) :
    vertex (R.forward p.val).h (finish ((diagram o R).corner p).val.edge.val) =
    finish p.val.edge.val := by
  change vertex _ (finish (R.forward p.val).back.val) = _
  rw [Tip.end_reverse,← R.next_edge,start_next]

lemma opposite_vertex (p : Port T) :
    vertex (R.forward p.val).h (finish ((diagram o R).partner p).val.edge.val) =
    finish ((diagram o R).circle p).val.edge.val := by
  let B := diagram o R
  have hp : B.corner (B.partner p) = B.circle p := by
    have h : B.partner (B.partner p) = p := pairing_starts o R p
    have e := congrArg B.circle h
    rwa [show B.partner (B.partner p) = B.circle.symm (B.corner (B.partner p)) from rfl,
      Equiv.apply_symm_apply] at e
  have u := vertex_at o R (B.partner p)
  rw [partners o R] at u
  rw [← u,vertex_inv]
  rw [hp]

noncomputable def drawing : (diagram o R).Drawing where
  point p := finish p.val.edge.val
  dir p := (next p.val.edge).val.2
  k p := (R.forward p.val).h.k
  coincident p := congrArg (fun a : Rim P => finish a.val) (Port.swap_edge o p)
  parallel p := congrArg (fun a : Rim P => (next a).val.2) (Port.swap_edge o p)
  separate p q hp _ eq := by
    apply same_of_flex o R hp
    apply next_inj
    apply simple_polygon o.poly o.tiles
    dsimp only
    rw [start_next,start_next,eq]
  tangent p := by
    change (next p.val.edge).val.2 = (next (R.forward p.val).back).val.2 +
      (R.forward p.val).h.k + (sector (R.forward p.val).back : D)
    rw [dir_next (R.forward p.val).back, Tip.dir_back,R.next_edge]
    have sum_zero : (2:D)+2=0 := d_two
    set a := (R.forward p.val).edge.val.2
    set k := (R.forward p.val).h.k
    set w := (sector (R.forward p.val).back : D)
    rw [show -k+(a+2)+2-w+k+w = a+(2+2) by abel,sum_zero,add_zero]
  opposite p := by rw [partners,Pose.ang_inv]
  fixed p hp := by
    apply fixed_motion_angle
    have e := partners o R p
    rw [hp] at e
    exact e.symm
  chord p := by
    have diff (g : Pose) (x y) : spin g.k (x-y) = vertex g x - vertex g y := by
      rw [vertex,vertex,spin_sub,add_sub_add_right_eq_sub]
    rw [diff,vertex_at o R p,opposite_vertex o R p]

end Realization

theorem reduction
    (solve : ∀ {α : Type} [Fintype α] (B : Diagram α), B.Admissible → B.Drawing →
      Nonempty B.Pattern) : OMA.R_mse_100293_c2_R2.H1 := by
  apply close
  intro P T o
  obtain ⟨R⟩ := route o.bin
  exact Sheet.excluded (o:=o) (R:=R)
    (solve _ (Realization.admissible o R) (Realization.drawing o R))

/-! The two obstructions to the drawing of an abstract graph. -/

namespace Diagram
variable {α : Type} (B : Diagram α)

/-- One three-arc path faces both alternatives of the next section. -/
def Triple (a : α) : Prop :=
  let b := B.circle a
  let c := B.circle b
  let u := B.partner a
  let v := B.partner b
  let w := B.partner c
  B.Flexible a ∧ B.Flexible u ∧ ¬B.Same a u ∧
    B.Same u (B.circle c) ∧ B.Same u v ∧ B.circle u = w ∧
    B.Same a (B.circle v) ∧ B.Same a (B.circle w) ∧
    B.weight a = 1 ∧ B.weight b = 1 ∧ B.weight c = 1 ∧ B.weight u = 1 ∧ B.weight w = 1

/-- One two-arc path faces two alternatives across the polygon.
The two intervening sides are paired as wholes. -/
def Double (a b : α) : Prop :=
  let t := B.circle a
  let c := B.partner a
  let d := B.partner t
  let f := B.partner b
  B.Flexible a ∧ B.Flexible b ∧ ¬B.Same a b ∧
    B.Same b (B.circle t) ∧ B.Same c d ∧ B.Same c (B.circle b) ∧
    B.Same f (B.circle c) ∧ B.Same f (B.circle d) ∧ B.Same a (B.circle f) ∧
    B.weight a = 1 ∧ B.weight t = 2 ∧ B.weight b = 1 ∧ B.weight c = 1 ∧ B.weight f = 1

def Exceptional : Prop := (∃ a, B.Triple a) ∨ ∃ a b, B.Double a b

lemma mate (p : α) : B.circle (B.partner p) = B.corner p :=
  B.circle.apply_symm_apply _

lemma anti_stretch (x y : V) 
    (eq : radius x = radius y) (tw : x+x+y = 0) : y = 0 := by
  have e : y = -(x+x) := by rw [eq_neg_iff_add_eq_zero,add_comm,tw]
  rw [e] at eq ⊢
  simp only [radius,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
    Prod.fst_zero,Prod.snd_zero,abs_eq_max_neg] at eq ⊢
  omega

namespace Drawing
variable {B} (G : B.Drawing)

lemma pt {p q} (h : B.Same p q) : G.point q = G.point p := by
  rcases h with rfl|rfl
  · rfl
  exact G.coincident p

lemma dn {p q} (h : B.Same p q) : G.dir q = G.dir p := by
  rcases h with rfl|rfl
  · rfl
  exact G.parallel p

lemma wt [Fintype α] (v : B.Admissible) {p q} (h : B.Same p q) : B.weight q = B.weight p := by
  rcases h with rfl|rfl
  · rfl
  exact v.sameWeight p

lemma outK (p : α) : G.k p =
    G.dir p - G.dir (B.circle (B.partner p)) - (B.weight (B.circle (B.partner p)) : D) := by
  rw [B.mate p,G.tangent p]
  abel

lemma inK [Fintype α] (v : B.Admissible) (p : α) :
    G.k p = G.dir (B.circle p) + (B.weight (B.circle p) : D) - G.dir (B.partner p) := by
  have h := G.tangent (B.partner p)
  rw [← B.mate,v.reverse,G.opposite] at h
  rw [h]
  abel

def edgeVec (p : α) := G.point (B.circle p) - G.point p

lemma delta (p : α) : G.edgeVec p = -spin (G.k p) (G.edgeVec (B.partner p)) := by
  unfold edgeVec
  rw [G.chord p,B.mate,← Pose.spin_neg,neg_sub]

lemma size_pair (p : α) : radius (G.edgeVec p) = radius (G.edgeVec (B.partner p)) := by
  rw [G.delta p,← spin_two, radius_spin,radius_spin]

lemma next_sum (p : α) : G.edgeVec p + G.edgeVec (B.circle p) =
    G.point (B.circle (B.circle p)) - G.point p := by
  unfold edgeVec
  abel

set_option maxHeartbeats 5000000 in
lemma trio : ∀ (a b c u w : D),
    b+1-u = a-w-1 → c+1-u = b-a-1 → u+1-w = c-a-1 →
    b+1-u = c+1-u ∧ u+1-w = c+1-u := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma four : ∀ (a t b c f : D),
    t+2-c = a-f-1 → b+1-c = t-f-1 → c+1-f = b-a-1 →
    t+2-c = b+1-c ∧ c+1-f = 0 := by decide +kernel


include G in
lemma triple [Fintype α] (v : B.Admissible) (a : α) (h : B.Triple a) : False := by
  let b := B.circle a
  let c := B.circle b
  let u := B.partner a
  let d := B.partner b
  let w := B.partner c
  obtain ⟨fa,fu,ne,uc,ud,uw,av,aw,wa,wb,wc,wu,ww⟩ := h
  have la : G.k a = G.dir b + 1 - G.dir u := by
    rw [G.inK v,wb,Nat.cast_one]
  have lb : G.k b = G.dir c + 1 - G.dir u := by
    rw [G.inK v,wc,Nat.cast_one,G.dn ud]
  have lc : G.k c = G.dir u + 1 - G.dir w := by
    rw [G.inK v,G.dn uc,wt v uc,wu,Nat.cast_one]
  have ra : G.k a = G.dir a - G.dir w - 1 := by
    rw [G.outK,uw,ww,Nat.cast_one]
  have rb : G.k b = G.dir b - G.dir a - 1 := by
    rw [G.outK,G.dn av,wt v av,wa,Nat.cast_one]
  have rc : G.k c = G.dir c - G.dir a - 1 := by
    rw [G.outK,G.dn aw,wt v aw,wa,Nat.cast_one]
  obtain ⟨e1,e2⟩ := trio (G.dir a) (G.dir b) (G.dir c) (G.dir u) (G.dir w)
    (la.symm.trans ra) (lb.symm.trans rb) (lc.symm.trans rc)
  have eq1 := (la.trans e1).trans lb.symm
  have eq2 := (lc.trans e2).trans lb.symm
  have v₁ : G.edgeVec u + G.edgeVec w = G.edgeVec d := by
    change B.circle u = w at uw
    unfold edgeVec
    rw [uw, G.pt ud,G.pt av,G.pt aw]
    abel
  have v₂ : G.edgeVec a + G.edgeVec c = G.edgeVec b := by
    rw [G.delta a,G.delta c,G.delta b,eq1,eq2,← neg_add,← spin_add,v₁]
  have z : G.edgeVec b + G.edgeVec b + G.edgeVec d = 0 := by
    rw [← v₂]
    have y : G.edgeVec a + G.edgeVec b + G.edgeVec c + G.edgeVec d = 0 := by
      unfold edgeVec
      rw [G.pt uc,G.pt av,G.pt ud]
      unfold c b
      abel
    rw [← v₂] at y
    convert y using 1
    abel
  have eq : G.edgeVec d = 0 := anti_stretch _ _ (G.size_pair b) z
  unfold edgeVec at eq
  rw [G.pt av,G.pt ud,sub_eq_zero] at eq
  exact ne (G.separate a u fa fu eq)

include G in
lemma double [Fintype α] (v : B.Admissible) (a b : α) (h : B.Double a b) : False := by
  let t := B.circle a
  let c := B.partner a
  let d := B.partner t
  let f := B.partner b
  obtain ⟨fa,fb,ne,bt,cd,cb,fc,fd,af,wa,wt',wb,wc,wf⟩ := h
  have la : G.k a = G.dir t + 2 - G.dir c := by
    rw [G.inK v,wt',Nat.cast_ofNat]
  have lt : G.k t = G.dir b + 1 - G.dir c := by
    rw [G.inK v,G.dn bt,wt v bt,wb,Nat.cast_one,G.dn cd]
  have lb : G.k b = G.dir c + 1 - G.dir f := by
    rw [G.inK v,G.dn cb,wt v cb,wc,Nat.cast_one]
  have ra : G.k a = G.dir a - G.dir f - 1 := by
    rw [G.outK,G.dn fc,wt v fc,wf,Nat.cast_one]
  have rt : G.k t = G.dir t - G.dir f - 1 := by
    rw [G.outK,G.dn fd,wt v fd,wf,Nat.cast_one]
  have rb : G.k b = G.dir b - G.dir a - 1 := by
    rw [G.outK,G.dn af,wt v af,wa,Nat.cast_one]
  obtain ⟨e1,e2⟩ := four (G.dir a) (G.dir t) (G.dir b) (G.dir c) (G.dir f)
    (la.symm.trans ra) (lt.symm.trans rt) (lb.symm.trans rb)
  have eq1 := (la.trans e1).trans lt.symm
  have eq2 := lb.trans e2
  have h₁ : G.edgeVec t = G.edgeVec a := by
    rw [G.delta t,G.delta a,eq1]
    unfold edgeVec
    rw [G.pt cd,G.pt fd,G.pt fc]
  have h₂ : G.edgeVec b = -G.edgeVec f := by rw [G.delta b,eq2,spin_zero]
  have y : G.edgeVec a + G.edgeVec t + G.edgeVec b + G.edgeVec c + G.edgeVec f = 0 := by
    unfold edgeVec
    rw [G.pt bt,G.pt cb,G.pt fc,G.pt af]
    unfold t c f
    abel
  rw [h₁,h₂] at y
  have z : G.edgeVec a + G.edgeVec a + G.edgeVec c = 0 := by
    convert y using 1
    abel
  have he : G.edgeVec c = 0 := anti_stretch _ _ (G.size_pair a) z
  have eq : G.edgeVec a = 0 := by
    rw [G.delta a,show G.edgeVec (B.partner a) = 0 from he,Pose.spin_origin,neg_zero]
  rw [eq] at h₁
  unfold edgeVec at eq h₁
  rw [G.pt bt,sub_eq_zero] at h₁
  exact ne (G.separate a b fa fb ((sub_eq_zero.mp eq).symm.trans h₁.symm))

include G in
theorem excludes [Fintype α] (v : B.Admissible) : ¬B.Exceptional := by
  rintro (⟨a,h⟩|⟨a,b,h⟩)
  · exact G.triple v a h
  exact G.double v a b h

end Drawing
end Diagram

theorem finite_step (solve : ∀ {α : Type} [Fintype α] (B : Diagram α), B.Admissible →
    Nonempty B.Pattern ∨ B.Exceptional) : OMA.R_mse_100293_c2_R2.H1 := by
  apply reduction
  intro α _ B v G
  exact (solve B v).resolve_right (G.excludes v)

/-! Binary truth tables. An index is one simultaneous assignment.
Each combinator is read pointwise at the same bit. -/

namespace Tables

abbrev Matrix := ℕ → ℕ → ℕ
def lit (i : ℕ) (f : ℕ → ℕ) : ℕ := Nat.casesOn i (f 0) (fun n => f n.succ)
def cell (M : Matrix) (i j : ℕ) : ℕ := lit i (fun u => lit j (M u))
def allBits (n : ℕ) := Nat.sub (Nat.shiftLeft 1 n) 1

def anyOf : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => Nat.lor (anyOf n f) (f n)

def every (fill : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => fill
  | n+1,f => Nat.land (every fill n f) (f n)

def involCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => Nat.add (involCount (n+1)) (Nat.mul (n+1) (involCount n))

def unpair (a i : ℕ) : ℕ := bif Nat.ble i a then Nat.sub i 1 else Nat.sub i 2

def sectionM (width : ℕ) (M : Matrix) (i j a : ℕ) : ℕ :=
  bif Nat.beq i a.succ then
    (bif Nat.beq j 0 then allBits width else 0)
  else bif Nat.beq j a.succ then
    (bif Nat.beq i 0 then allBits width else 0)
  else bif Bool.or (Nat.beq i 0) (Nat.beq j 0) then 0
  else cell M (unpair a i) (unpair a j)

def topM (M : Matrix) (r i j : ℕ) : ℕ :=
  bif Nat.beq i 0 then (bif Nat.beq j 0 then allBits r else 0)
  else bif Nat.beq j 0 then 0
  else cell M (Nat.sub i 1) (Nat.sub j 1)

def bundle (base width : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  Nat.shiftLeft (f a) (Nat.add base (Nat.mul a width))

def inv : ℕ → Matrix
  | 0 => fun _ _ => 0
  | 1 => fun _ _ => 1
  | n+2 => fun i j =>
    let r := involCount (n+1)
    let w := involCount n
    Nat.lor (topM (inv (n+1)) r i j) (anyOf (n+1) (bundle r w (sectionM w (inv n) i j)))

def Hit (m k : ℕ) := m.testBit k = true

@[simp] lemma lit_eq (x : ℕ) (f : ℕ → ℕ) : lit x f = f x := by cases x <;> rfl
@[simp] lemma cell_eq (M : Matrix) (i j : ℕ) : cell M i j = M i j := by simp [cell]

@[simp] lemma hit_zero {k : ℕ} : ¬Hit 0 k := by simp [Hit]
@[simp] lemma hit_all {n k : ℕ} : Hit (allBits n) k ↔ k < n := by
  change (Nat.testBit ((1 <<< n)-1) k = true) ↔ _
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

@[simp] lemma hit_or {x y k : ℕ} : Hit (Nat.lor x y) k ↔ Hit x k ∨ Hit y k := by
  change (x ||| y).testBit k = true ↔ _
  simp [Nat.testBit_or,Hit]

@[simp] lemma hit_and {x y k : ℕ} : Hit (Nat.land x y) k ↔ Hit x k ∧ Hit y k := by
  change (x &&& y).testBit k = true ↔ _
  simp [Nat.testBit_and,Hit]

lemma hit_shift {x y k : ℕ} : Hit (Nat.shiftLeft x y) k ↔ y ≤ k ∧ Hit x (k-y) := by
  change (x <<< y).testBit k = true ↔ _
  simp [Nat.testBit_shiftLeft,Hit]

lemma hit_any {n k : ℕ} {f : ℕ → ℕ} :
    Hit (anyOf n f) k ↔ ∃ i < n, Hit (f i) k := by
  induction n with
  | zero => simp [anyOf]
  | succ n ih => rw [anyOf,hit_or,ih,Nat.exists_lt_succ_right]

lemma hit_every {n k z : ℕ} {f : ℕ → ℕ} :
    Hit (every z n f) k ↔ Hit z k ∧ ∀ i < n, Hit (f i) k := by
  induction n with
  | zero => simp [every]
  | succ n ih => rw [every,hit_and,ih,Nat.forall_lt_succ_right,and_assoc]

lemma hit_bundle {b w a k : ℕ} {f : ℕ → ℕ} :
    Hit (bundle b w f a) k ↔ b+a*w ≤ k ∧ Hit (f a) (k-(b+a*w)) :=
  hit_shift

def Bounded (n : ℕ) (M : Matrix) := ∀ i j k, Hit (M i j) k → k < n

lemma bounded_top {n : ℕ} {M : Matrix} (b : Bounded n M) : Bounded n (topM M n) := by
  intro i j k hit
  simp only [topM,cond_eq_ite,cell_eq] at hit
  split_ifs at hit <;> first | exact hit_all.mp hit | exact (hit_zero hit).elim | exact b _ _ _ hit

lemma bounded_part {w : ℕ} {M : Matrix} (b : Bounded w M) (i j a k : ℕ) :
    Hit (sectionM w M i j a) k → k < w := by
  intro hit
  simp only [sectionM,cond_eq_ite,cell_eq] at hit
  split_ifs at hit <;> first | exact hit_all.mp hit | exact (hit_zero hit).elim | exact b _ _ _ hit

lemma bounded_bundle {w n base : ℕ} {f : ℕ → ℕ} (b : ∀ i k, Hit (f i) k → k < w)
    {k : ℕ} (h : Hit (anyOf n (bundle base w f)) k) :
    base ≤ k ∧ k < base + n*w := by
  obtain ⟨i,hi,h⟩ := hit_any.mp h
  obtain ⟨u,v⟩ := hit_bundle.mp h
  have hn := Nat.mul_le_mul_right w (show i+1 ≤ n from hi)
  rw [Nat.add_mul,one_mul] at hn
  have := b _ _ v
  omega

lemma inv_bounded : ∀ n, Bounded (involCount n) (inv n)
  | 0 => fun _ _ _ h => (hit_zero h).elim
  | 1 => fun _ _ _ h => hit_all (n:=1) |>.mp h
  | n+2 => by
    intro i j k hit
    rw [inv, hit_or] at hit
    rw [involCount,Nat.add_eq,Nat.mul_eq]
    rcases hit with h|h
    · exact Nat.lt_add_right _ ((bounded_top (inv_bounded (n+1))) _ _ _ h)
    exact (bounded_bundle (bounded_part (inv_bounded n) i j) h).2

lemma single_part {w n base a k : ℕ} {f : ℕ → ℕ} (b : ∀ i l, Hit (f i) l → l < w)
    (ha : a < n) (hk : k < w) :
    Hit (anyOf n (bundle base w f)) (base+a*w+k) ↔ Hit (f a) k := by
  rw [hit_any]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨u,v⟩ := hit_bundle.mp h
    have hv := b _ _ v
    rcases lt_trichotomy i a with l|rfl|l
    · have := Nat.mul_le_mul_right w (show i+1 ≤ a from l)
      rw [Nat.add_mul,one_mul] at this
      omega
    · rwa [Nat.add_sub_cancel_left] at v
    have := Nat.mul_le_mul_right w (show a+1 ≤ i from l)
    rw [Nat.add_mul,one_mul] at this
    omega
  intro h
  refine ⟨a,ha,hit_bundle.mpr ⟨by omega,?_⟩⟩
  rwa [Nat.add_sub_cancel_left]

lemma inv_top (n i j k : ℕ) (hk : k < involCount (n+1)) :
    Hit (inv (n+2) i j) k ↔ Hit (topM (inv (n+1)) (involCount (n+1)) i j) k := by
  rw [inv,hit_or]
  refine or_iff_left ?_
  exact fun h => hk.not_ge (bounded_bundle (bounded_part (inv_bounded n) i j) h).1

lemma inv_lower {a n k : ℕ} (ha : a < n+1) (hk : k < involCount n) (i j : ℕ) :
    Hit (inv (n+2) i j) (involCount (n+1)+a*involCount n+k) ↔
      Hit (sectionM (involCount n) (inv n) i j a) k := by
  rw [inv,hit_or,single_part (bounded_part (inv_bounded n) i j) ha hk]
  refine or_iff_right ?_
  intro h
  have := bounded_top (inv_bounded (n+1)) i j _ h
  omega

def Reversal (n : ℕ) (f : ℕ → ℕ) :=
  ∀ i < n, f i < n ∧ f (f i) = i

def Records (n : ℕ) (M : Matrix) (k : ℕ) (f : ℕ → ℕ) :=
  ∀ i < n, ∀ j < n, Hit (M i j) k ↔ f i = j

lemma inverse_hit {n : ℕ} {f : ℕ → ℕ} (h : Reversal n f) {i j : ℕ} (hi : i < n) (hj : j < n) :
    f i = j ↔ f j = i :=
  ⟨fun e => e ▸ (h _ hi).2, fun e => e ▸ (h _ hj).2⟩

@[simp] lemma hit_ite {p : Prop} [Decidable p] {n k : ℕ} :
    Hit (if p then allBits n else 0) k ↔ p ∧ k < n := by
  by_cases h : p <;> simp [h]

lemma record_top {n : ℕ} {f : ℕ → ℕ} (h : Reversal (n+2) f) (hf : f 0 = 0)
    (ih : ∀ g, Reversal (n+1) g → ∃ k < involCount (n+1), Records (n+1) (inv (n+1)) k g) :
    ∃ k < involCount (n+2), Records (n+2) (inv (n+2)) k f := by
  let g := fun i => f (i+1)-1
  have np {i} (hi : i < n+2) (hne : i ≠ 0) : 0 < f i := by
    have : f i = 0 ↔ f 0 = i := inverse_hit h hi (by omega)
    omega
  have hg : Reversal (n+1) g := by
    intro i hi
    have e := np (i:=i+1) (by omega) (by omega)
    obtain ⟨l,p⟩ := h (i+1) (by omega)
    unfold g
    rw [Nat.sub_add_cancel e,p]
    omega
  obtain ⟨k,hk,c⟩ := ih _ hg
  refine ⟨k,?_,?_⟩
  · rw [involCount,Nat.add_eq]
    exact Nat.lt_add_right _ hk
  intro i hi j hj
  rw [inv_top n i j k hk]
  simp only [topM,cond_eq_ite,Nat.beq_eq,cell_eq,Nat.sub_eq]
  by_cases x : i = 0
  · subst i
    simp [hf,hk,eq_comm]
  have p := np hi x
  by_cases y : j = 0
  · subst j
    simp [x,show f i ≠ 0 by omega]
  rw [if_neg x,if_neg y,c _ (by omega) _ (by omega)]
  unfold g
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  omega

def place (a i : ℕ) := if i < a then i+1 else i+2

lemma unpair_place {a i : ℕ} : unpair a (place a i) = i := by
  simp only [unpair,place,cond_eq_ite,Nat.ble_eq,Nat.sub_eq]
  split_ifs <;> omega

lemma place_unpair {a i : ℕ} (h : i ≠ 0) (t : i ≠ a+1) : place a (unpair a i) = i := by
  simp only [unpair,place,cond_eq_ite,Nat.ble_eq,Nat.sub_eq]
  split_ifs <;> omega

lemma unpair_bound {a i n : ℕ} (h : i < n+2) (ha : a < n+1) (u : i ≠ 0)
    (v : i ≠ a+1) : unpair a i < n := by
  simp only [unpair,cond_eq_ite,Nat.ble_eq,Nat.sub_eq]
  split_ifs <;> omega

lemma record_part {n a : ℕ} {f : ℕ → ℕ} (h : Reversal (n+2) f) (hf : f 0 = a+1)
    (ih : ∀ g, Reversal n g → ∃ k < involCount n, Records n (inv n) k g) :
    ∃ k < involCount (n+2), Records (n+2) (inv (n+2)) k f := by
  let g := fun i => unpair a (f (place a i))
  have ha : a < n+1 := by have := (h 0 (by omega)).1; omega
  have swap : f (a+1) = 0 := (inverse_hit h (by omega) (by omega)).mp hf
  have ok (i) (hi : i < n+2) (x : i ≠ 0) (y : i ≠ a+1) : f i ≠ 0 ∧ f i ≠ a+1 :=
    ⟨fun e => y (((inverse_hit h hi (by omega)).mp e).symm.trans hf),
     fun e => x (((inverse_hit h hi (by omega)).mp e).symm.trans swap)⟩
  have rev : Reversal n g := by
    intro i hi
    have e : place a i < n+2 ∧ place a i ≠ 0 ∧ place a i ≠ a+1 := by
      unfold place; split <;> omega
    obtain ⟨l,m⟩ := ok _ e.1 e.2.1 e.2.2
    refine ⟨unpair_bound (h _ e.1).1 ha l m,?_⟩
    unfold g
    rw [place_unpair l m,(h _ e.1).2,unpair_place]
  obtain ⟨k,hk,t⟩ := ih _ rev
  refine ⟨involCount (n+1)+a*involCount n+k,?_,?_⟩
  · have l := Nat.mul_le_mul_right (involCount n) (show a+1 ≤ n+1 from ha)
    rw [Nat.add_mul,one_mul] at l
    rw [involCount,Nat.add_eq,Nat.mul_eq]
    omega
  intro i hi j hj
  rw [inv_lower ha hk]
  simp only [sectionM,cond_eq_ite,Nat.beq_eq,Bool.or_eq_true,cell_eq, Nat.succ_eq_add_one]
  by_cases x : i = 0
  · subst i
    simp [hf,hk,eq_comm]
  by_cases y : i = a+1
  · subst i
    simp [swap,hk,eq_comm]
  obtain ⟨u,v⟩ := ok _ hi x y
  by_cases s : j = 0
  · subst j
    simp [u,x,y]
  by_cases r : j = a+1
  · subst j
    simp [v,x,y]
  rw [if_neg y,if_neg r,if_neg (not_or.mpr ⟨x,s⟩),
    t _ (unpair_bound hi ha x y) _ (unpair_bound hj ha s r)]
  unfold g
  rw [place_unpair x y]
  exact ⟨fun eq => (place_unpair u v).symm.trans
    ((congrArg (place a) eq).trans (place_unpair s r)),congrArg _⟩

theorem inv_records : ∀ (n : ℕ) (f : ℕ → ℕ), Reversal n f →
    ∃ k < involCount n, Records n (inv n) k f
  | 0,_,_ => ⟨0,by decide,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | 1,f,h => by
    refine ⟨0,by decide,?_⟩
    intro i hi j hj
    have u := (h i hi).1
    exact iff_of_true (by rw [inv]; exact hit_all.mpr Nat.zero_lt_one) (by omega)
  | n+2,f,h => by
    cases hk : f 0 with
    | zero => exact record_top h hk (inv_records (n+1))
    | succ a => exact record_part h hk (inv_records n)

/-- Cartesian product of involutions on eight convex ports and the
remaining straight ports. -/
def swapCount (r : ℕ) := Nat.mul (involCount r) (involCount 8)

def segment (r i j a : ℕ) :=
  bif Nat.ble i 7 then
    (bif Nat.ble j 7 then cell (inv 8) i j else 0)
  else bif Nat.ble j 7 then 0
  else bif Nat.testBit (cell (inv r) (Nat.sub i 8) (Nat.sub j 8)) a then
    allBits (involCount 8) else 0

def swaps (r : ℕ) (i j : ℕ) : ℕ :=
  anyOf (involCount r) (bundle 0 (involCount 8) (segment r i j))

lemma segment_bound (r i j a k : ℕ) : Hit (segment r i j a) k → k < involCount 8 := by
  intro h
  simp only [segment,cond_eq_ite,cell_eq] at h
  split_ifs at h <;> first | exact hit_all.mp h | exact (hit_zero h).elim | exact inv_bounded 8 _ _ _ h

lemma swap_records {r : ℕ} {f : ℕ → ℕ} (rev : Reversal (8+r) f)
    (stab : ∀ i < 8+r, (f i < 8 ↔ i < 8)) :
    ∃ k < swapCount r, Records (8+r) (swaps r) k f := by
  have l : Reversal 8 f := by
    intro i hi
    exact ⟨(stab i (by omega)).mpr hi,(rev i (by omega)).2⟩
  let g := fun i => f (i+8) - 8
  have s : Reversal r g := by
    intro i hi
    obtain ⟨h,e⟩ := rev (i+8) (by omega)
    have := stab (i+8) (by omega)
    unfold g
    rw [Nat.sub_add_cancel (show 8 ≤ f (i+8) by omega),e]
    omega
  obtain ⟨a,ha,ra⟩ := inv_records 8 f l
  obtain ⟨b,hb,rb⟩ := inv_records r g s
  refine ⟨0+b*involCount 8+a,?_,?_⟩
  · have h := Nat.mul_le_mul_right (involCount 8) (show b+1 ≤ involCount r from hb)
    rw [Nat.add_mul,one_mul] at h
    rw [swapCount,Nat.mul_eq]
    omega
  intro i hi j hj
  rw [swaps,single_part (segment_bound r i j) hb ha]
  simp only [segment,cond_eq_ite,Nat.ble_eq,cell_eq,Nat.sub_eq]
  have h := stab i hi
  by_cases x : i ≤ 7
  · by_cases y : j ≤ 7
    · rw [if_pos x,if_pos y,ra _ (by omega) _ (by omega)]
    rw [if_pos x,if_neg y]
    exact iff_of_false hit_zero (by omega)
  by_cases y : j ≤ 7
  · rw [if_neg x,if_pos y]
    exact iff_of_false hit_zero (by omega)
  rw [if_neg x,if_neg y,hit_ite,and_iff_left ha]
  rw [show (inv r (i-8) (j-8)).testBit b = true ↔ _ from rb (i-8) (by omega) (j-8) (by omega)]
  unfold g
  rw [Nat.sub_add_cancel (by omega : 8 ≤ i)]
  omega

/-! Uniform finite labels. All indexing operations on naturals below are
    justified only inside the displayed bounded domains. -/

def digit (s i : ℕ) := Nat.land (Nat.shiftRight s (Nat.mul i 4)) 15
def flag (i : ℕ) := Nat.shiftLeft 1 i
def mass (i : ℕ) := bif Nat.ble i 7 then 1 else 2

def holds : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | n+1,f => Bool.and (holds n f) (f n)

def someTest : ℕ → (ℕ → Bool) → Bool
  | 0,_ => false
  | n+1,f => Bool.or (someTest n f) (f n)

def whereMask (n : ℕ) (f : ℕ → Bool) := anyOf n (fun i => bif f i then flag i else 0)
def coverTest (x y : ℕ) := Nat.beq (Nat.land x y) x

lemma holds_iff {n : ℕ} {f : ℕ → Bool} : holds n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [holds]
  | succ n ih => rw [holds, Bool.and_eq_true,ih,Nat.forall_lt_succ_right]

lemma some_iff {n : ℕ} {f : ℕ → Bool} : someTest n f = true ↔ ∃ i < n, f i = true := by
  induction n with
  | zero => simp [someTest]
  | succ n ih => rw [someTest, Bool.or_eq_true,ih,Nat.exists_lt_succ_right]

lemma covered {x y k : ℕ} (h : coverTest x y = true) (p : Hit x k) : Hit y k := by
  rw [coverTest,Nat.beq_eq] at h
  exact (hit_and.mp (show Hit (Nat.land x y) k from h.symm ▸ p)).2

@[simp] lemma hit_flag {n i : ℕ} : Hit (flag i) n ↔ i = n := by
  change (1 <<< i).testBit n = true ↔ _
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

lemma hit_where {n k : ℕ} {f : ℕ → Bool} : Hit (whereMask n f) k ↔ k < n ∧ f k = true := by
  rw [whereMask, hit_any]
  constructor
  · rintro ⟨i,hi,h⟩
    cases e : f i
    · simp only [e, Bool.cond_false,hit_zero] at h
    rw [e,Bool.cond_true,hit_flag] at h
    exact h ▸ And.intro hi e
  rintro ⟨h,e⟩
  exact ⟨_,h,by rw [e,Bool.cond_true,hit_flag]⟩

lemma hit_guard {b : Bool} {m k : ℕ} :
    Hit (bif b then m else 0) k ↔ b = true ∧ Hit m k := by
  cases b <;> simp

lemma hit_neg {n x k : ℕ} (h : k < n) :
    Hit (Nat.xor (allBits n) x) k ↔ ¬Hit x k := by
  change (allBits n ^^^ x).testBit k = true ↔ _
  rw [Nat.testBit_xor,show (allBits n).testBit k = true from hit_all.mpr h]
  simp [Hit]

structure Index (α : Type) (n : ℕ) where
  num : α → ℕ
  obj : ℕ → α
  small : ∀ a, num a < n
  left : ∀ a, obj (num a) = a
  right : ∀ i < n, num (obj i) = i

variable {α : Type} {n : ℕ}

namespace Index
variable (L : Index α n)

lemma inj : Injective L.num := (show LeftInverse L.obj L.num from L.left).injective
lemma pre {i} (h : i < n) : ∃ x, L.num x = i := ⟨_,L.right i h⟩

def project (f : α → α) (i : ℕ) := L.num (f (L.obj i))
def Codes (m : ℕ) (f : α → α) := ∀ a, digit m (L.num a) = L.num (f a)

lemma invol {f : α → α} (hf : Involutive f) : Reversal n (L.project f) := by
  intro i hi
  exact ⟨L.small _,by rw [project,project,L.left,hf,L.right _ hi]⟩

lemma rep_iff {f : α → α} {M : Matrix} {k : ℕ} (rec : Records n M k (L.project f)) (p q : α) :
    Hit (M (L.num p) (L.num q)) k ↔ f p = q := by
  rw [rec _ (L.small p) _ (L.small q),project,L.left,L.inj.eq_iff]

lemma through (g : ℕ → Bool) : holds n g = true ↔ ∀ x, g (L.num x) = true := by
  rw [holds_iff]
  exact ⟨fun h x => h _ (L.small x),fun h i hi => L.right i hi ▸ h (L.obj i)⟩

lemma reach (g : ℕ → Bool) : someTest n g = true ↔ ∃ x, g (L.num x) = true := by
  rw [some_iff]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨L.obj i,by rw [L.right i hi]; exact h⟩
  rintro ⟨x,h⟩
  exact ⟨_,L.small x,h⟩

lemma anyAt (g : ℕ → ℕ) (k : ℕ) : Hit (anyOf n g) k ↔ ∃ x, Hit (g (L.num x)) k := by
  rw [hit_any]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨L.obj i,by rw [L.right i hi]; exact h⟩
  rintro ⟨x,h⟩
  exact ⟨_,L.small x,h⟩

lemma everyAt (g : ℕ → ℕ) {k z : ℕ} (h : Hit z k) :
    Hit (every z n g) k ↔ ∀ x, Hit (g (L.num x)) k := by
  rw [hit_every,and_iff_right h]
  constructor
  · exact fun h x => h _ (L.small x)
  intro y i hi
  convert y (L.obj i) using 1
  rw [L.right i hi]

def eqv : α ≃ Fin n where
  toFun x := ⟨L.num x,L.small x⟩
  invFun i := L.obj i.val
  left_inv a := L.left a
  right_inv i := Fin.ext (L.right _ i.isLt)

include L in
lemma card [Fintype α] : Fintype.card α = n := by
  rw [Fintype.card_congr L.eqv,Fintype.card_fin]

end Index

def inverse (n f i : ℕ) :=
  anyOf n fun j => bif Nat.beq (digit f j) i then j else 0

lemma any_single {n k : ℕ} {f : ℕ → ℕ} (h : k < n) (z : ∀ i < n, i ≠ k → f i = 0) :
    anyOf n f = f k := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change Hit _ _ ↔ Hit _ _
  rw [hit_any]
  constructor
  · rintro ⟨j,hj,u⟩
    by_cases ne : j = k
    · exact ne ▸ u
    rw [z j hj ne] at u
    exact (hit_zero u).elim
  exact fun u => ⟨_,h,u⟩

variable {L : Index α n} {B : Diagram α} {m t : ℕ}

lemma inv_digit {f : Equiv.Perm α} (h : L.Codes m f) (x : α) :
    inverse n m (L.num x) = L.num (f.symm x) := by
  rw [inverse,any_single (L.small (f.symm x))]
  · rw [h,Equiv.apply_symm_apply,Nat.beq_refl,Bool.cond_true]
  intro i hi ne
  obtain ⟨y,rfl⟩ := L.pre hi
  simp only [h y,cond_eq_ite,Nat.beq_eq]
  rw [if_neg]
  intro eq
  exact ne (congrArg L.num (f.eq_symm_apply.mpr (L.inj eq)))

structure Frame (B : Diagram α) (L : Index α n) (m : ℕ) : Prop where
  weight : ∀ x, mass (L.num x) = B.weight x
  corner : L.Codes m B.corner

structure Fixed (B : Diagram α) (L : Index α n) (m t : ℕ) : Prop extends Frame B L m where
  swaps : L.Codes t B.swap

def Done (B : Diagram α) := Nonempty B.Pattern ∨ B.Exceptional
def Graph (n m t : ℕ) :=
  ∀ {α : Type} [Fintype α] {B : Diagram α} {L : Index α n},
    B.Admissible → Fixed B L m t → Done B
def Shape (n m : ℕ) :=
  ∀ {α : Type} [Fintype α] {B : Diagram α} {L : Index α n},
    B.Admissible → Frame B L m → Done B

/-! A witness for one or two sheets uses a subset of the flexible
    vertices at which to exchange the two outgoing paths. -/

def changeAt (t u i : ℕ) := bif u.testBit i then digit t i else i
def goTo (m t u i : ℕ) := digit m (changeAt t u i)
def reachAt (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => i
  | a+1 => f (reachAt f i a)
def charge (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => Nat.add (charge f i a) (mass (reachAt f i a))
def flat (m t u i : ℕ) : Bool :=
  let f := goTo m t u
  someTest 4 (fun a =>
    Bool.and (Nat.beq (reachAt f i a.succ) i) (Nat.beq (charge f i a.succ) 4))

def reroute (B : Diagram α) (L : Index α n) (u : ℕ) (x : α) :=
  bif u.testBit (L.num x) then B.swap x else x

lemma options (B : Diagram α) (L : Index α n) (u : ℕ) (x : α) :
    reroute B L u x = x ∨ reroute B L u x = B.swap x := by
  unfold reroute; cases u.testBit (L.num x) <;> simp

lemma changeAt_eq (d : Fixed B L m t) (u : ℕ) (x : α) :
    changeAt t u (L.num x) = L.num (reroute B L u x) := by
  unfold changeAt reroute
  rw [d.swaps]
  cases u.testBit (L.num x) <;> rfl

lemma goTo_eq (d : Fixed B L m t) (u : ℕ) (x : α) :
    goTo m t u (L.num x) = L.num ((B.corner ∘ reroute B L u) x) := by
  rw [goTo,changeAt_eq d,d.corner]
  rfl

lemma arrive_eq [Fintype α] (v : B.Admissible) (L : Index α n) (u : ℕ) (x : α) :
    B.arrival ((B.corner ∘ reroute B L u) x) = B.weight x := by
  simp only [Diagram.arrival,comp_apply,Equiv.symm_apply_apply]
  rcases options B L u x with h|h
  · rw [h]
  rw [h,v.sameWeight]

lemma reachAt_eq (d : Fixed B L m t) (u : ℕ) (x : α) (a : ℕ) :
    reachAt (goTo m t u) (L.num x) a = L.num ((B.corner ∘ reroute B L u)^[a] x) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [reachAt,ih,goTo_eq d,iterate_succ_apply']

lemma charge_eq [Fintype α] (v : B.Admissible) (d : Fixed B L m t) (u : ℕ) (x : α) (a : ℕ) :
    charge (goTo m t u) (L.num x) a = cost (B.corner ∘ reroute B L u) B.arrival x a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [charge,Nat.add_eq,ih,cost,iterate_succ_apply',arrive_eq v,reachAt_eq d,d.weight]

lemma flat_ok [Fintype α] (v : B.Admissible) (d : Fixed B L m t) {u : ℕ} {x : α}
    (h : flat m t u (L.num x) = true) :
    ∃ k : ℕ, (B.corner ∘ reroute B L u)^[k] x = x ∧
      cost (B.corner ∘ reroute B L u) B.arrival x k = 4 := by
  obtain ⟨a,_,q⟩ := some_iff.mp h
  rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq,reachAt_eq d,charge_eq v d] at q
  exact ⟨_,L.inj q.1,q.2⟩

def Singles (n m t c u : ℕ) : Bool :=
  Bool.and
    (someTest n fun i => Bool.xor (c.testBit (digit t i)) (c.testBit i))
    (holds n fun i =>
      let col := c.testBit i
      Bool.and (col == c.testBit (goTo m t u i)) (bif col then flat m t u i else true))

def Crossing (n m c : ℕ) : ℕ :=
  anyOf n fun i => anyOf n fun j =>
    bif Bool.xor (c.testBit (digit m i)) (c.testBit (digit m j)) then cell (inv n) i j else 0

lemma xor_iff {a b : Bool} : Bool.xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

def Jstate (B : Diagram α) (L : Index α n) (k : ℕ) :=
  k < involCount n ∧ Records n (inv n) k (L.project B.partner)

lemma state_exists [Fintype α] (v : B.Admissible) (L : Index α n) :
    ∃ k, Jstate B L k :=
  inv_records _ _ (L.invol v.reverse)

variable {k : ℕ}

lemma crossing [Fintype α] (v : B.Admissible) (d : Fixed B L m t) (r : Jstate B L k)
    (no : ¬Nonempty B.Pattern) {c u : ℕ} (h : Singles n m t c u = true) :
    Hit (Crossing n m c) k := by
  let col := fun x => c.testBit (L.num x)
  obtain ⟨first,second⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨p,hp⟩ := (L.reach _).mp first
  rw [d.swaps,xor_iff] at hp
  have each := (L.through _).mp second
  have same : ∀ x, col (B.corner (reroute B L u x)) = col x := by
    intro x
    have eq := (Bool.and_eq_true _ _).mp (each x)
    simp only [goTo_eq d,beq_iff_eq] at eq
    exact eq.1.symm
  by_contra miss
  have keep (x : α) : col (B.corner x) = col (B.circle x) := by
    by_contra ne
    apply miss
    rw [Crossing,L.anyAt]
    refine ⟨x,?_⟩
    rw [L.anyAt]
    refine ⟨B.partner x,?_⟩
    rw [hit_guard,xor_iff,d.corner,d.corner,cell_eq,L.rep_iff r.2]
    exact ⟨by rw [← B.mate (B.partner x),v.reverse]; exact ne, rfl⟩
  apply no
  refine ⟨⟨col,⟨p,hp⟩,reroute B L u,options _ _ _,fun x =>
    (keep _).symm.trans (same x), (fun b => b = true),⟨true,rfl⟩,?_,?_⟩⟩
  · intro x e
    rw [Diagram.pair,← keep,Equiv.apply_symm_apply]
    exact e
  intro x e
  have t' := ((Bool.and_eq_true _ _).mp (each x)).2
  change c.testBit (L.num x) = true at e
  rw [e,Bool.cond_true] at t'
  exact flat_ok v d t'

/-! For two sheets we only need to test transitivity of the boundary
    permutation. In a surviving diagram each good switching must give
    a single tour. -/

def Doubles (n m t u : ℕ) : Bool :=
  holds n fun i => Bool.and
    (Nat.beq (changeAt t u (changeAt t u i)) i)
    (flat m t u i)

lemma reroute_inv (d : Fixed B L m t) {u : ℕ} (h : Doubles n m t u = true) :
    Involutive (reroute B L u) := by
  intro x
  have q := ((Bool.and_eq_true _ _).mp ((L.through _).mp h x)).1
  rw [Nat.beq_eq,changeAt_eq d,changeAt_eq d] at q
  exact L.inj q

lemma all_color [Fintype α] (v : B.Admissible) (d : Fixed B L m t)
    (no : ¬Nonempty B.Pattern) {u : ℕ} (h : Doubles n m t u = true)
    (color : α → Bool) (along : ∀ x, color (B.circle (reroute B L u x)) = color x)
    (x y : α) : color x = color y := by
  have flip (p) : color (B.swap p) = color p := by
    by_contra diff
    apply no
    refine ⟨⟨color,⟨p,diff⟩,reroute B L u,options _ _ _,along,fun _ => True,
      ⟨true,trivial⟩,fun _ _ => trivial,fun z _ => ?_⟩⟩
    exact flat_ok v d (((Bool.and_eq_true _ _).mp ((L.through _).mp h z)).2)
  have regular (p) : color (B.circle p) = color p := by
    rw [← reroute_inv d h p,along,reroute_inv d h]
    rcases options B L u p with e|e
    · rw [e]
    rw [e,flip]
  obtain ⟨q,_,hq,_⟩ := v.many
  have each (z : α) : color z = color q := by
    obtain ⟨i,r⟩ := v.visit z q hq
    have move (j : ℕ) : color (B.circle^[j] z) = color z := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply',regular,ih]
    rw [← move i]
    rcases r with eq|eq
    · rw [eq]
    rw [eq,flip]
  exact (each x).trans (each y).symm

lemma no_short [Fintype α] (v : B.Admissible) (d : Fixed B L m t)
    (no : ¬Nonempty B.Pattern) {u : ℕ} (h : Doubles n m t u = true)
    {z : ℕ} (hz : 0 < z) (lt : z < n) (x : α) : (B.circle ∘ reroute B L u)^[z] x ≠ x := by
  classical
  let f := B.circle ∘ reroute B L u
  let arc := (range z).image (fun i => f^[i] x)
  intro e
  have inj : Injective f := B.circle.injective.comp (reroute_inv d h).injective
  have step (p : α) (hp : p ∈ arc) : f p ∈ arc := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := mem_range.mp hi
    by_cases eq : i.succ = z
    · rw [← iterate_succ_apply' f,eq,show f^[z] x = x from e]
      exact mem_image.mpr ⟨0,mem_range.mpr hz,rfl⟩
    exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),iterate_succ_apply' _ _ _⟩
  have back : Set.SurjOn f ↑arc ↑arc :=
    surjOn_of_injOn_of_card_le f (fun p hp => step p hp) inj.injOn le_rfl
  let col := fun p => decide (p ∈ arc)
  have ec (p : α) : col (f p) = col p := by
    have a : f p ∈ arc ↔ p ∈ arc := by
      refine ⟨fun hp => ?_,step p⟩
      obtain ⟨q,hq,he⟩ := back hp
      exact inj he ▸ hq
    simp only [col,a]
  have all : arc = univ := by
    apply eq_univ_of_forall
    intro p
    have he := all_color v d no h col ec p x
    have right : x ∈ arc := mem_image.mpr ⟨0,mem_range.mpr hz,rfl⟩
    exact of_decide_eq_true (he.trans (decide_eq_true right))
  have cs : arc.card ≤ z := card_image_le.trans (card_range _).le
  rw [all,card_univ,L.card] at cs
  omega

def nextMask (n m t u : ℕ) : Matrix :=
  fun i j => cell (inv n) (changeAt t u i) (inverse n m j)

def advanceSet (n : ℕ) (A : Matrix) (a : ℕ → ℕ) (j : ℕ) :=
  anyOf n fun i => Nat.land (lit i a) (cell A i j)

def orbit (n : ℕ) (A : Matrix) (start : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun j => cell A start j
  | b+1 => advanceSet n A (orbit n A start b)

def short (n m t u : ℕ) :=
  anyOf (Nat.sub n 1) fun b => orbit n (nextMask n m t u) 0 b 0

lemma short_bad [Fintype α] (v : B.Admissible) (d : Fixed B L m t)
    (r : Jstate B L k) (no : ¬Nonempty B.Pattern) {u : ℕ} (h : Doubles n m t u = true) :
    ¬Hit (short n m t u) k := by
  let f := B.circle ∘ reroute B L u
  let A := nextMask n m t u
  have code (p q : α) : Hit (A (L.num p) (L.num q)) k ↔ f p = q := by
    unfold A
    rw [nextMask,cell_eq,changeAt_eq d,
      inv_digit d.corner,L.rep_iff r.2,Equiv.eq_symm_apply]
    rw [← B.mate (B.partner _),v.reverse]
    rfl
  obtain ⟨b,hb⟩ := L.pre (i:=0) (by have := v.size.1; rw [L.card] at this; omega)
  have go (p : α) (j : ℕ) : Hit (orbit n A 0 j (L.num p)) k ↔ f^[j+1] b = p := by
    induction j generalizing p with
    | zero =>
      change Hit (cell A 0 (L.num p)) k ↔ f b = p
      rw [cell_eq,← hb,code]
    | succ j ih =>
      rw [orbit,advanceSet,L.anyAt]
      simp only [hit_and,lit_eq,cell_eq,ih,code,exists_eq_left']
      exact congrArg (· = p) (iterate_succ_apply' f (j+1) b).symm |>.to_iff
  intro z
  obtain ⟨b',l,e⟩ := hit_any.mp z
  rw [Nat.sub_eq] at l
  apply no_short v d no h (z:=b'+1) (by omega) (by omega) b
  apply (go b b').mp
  rwa [hb]

/-! Boolean transitive closure, allowing only the specified interior
    vertices. For rejecting diagrams we need soundness only. -/

def fill (allow : ℕ → Bool) (A : Matrix) : ℕ → Matrix
  | 0 => A
  | n+1 =>
    let M := fill allow A n
    bif allow n then
      fun i j => Nat.lor (cell M i j) (Nat.land (cell M i n) (cell M n j))
    else M

lemma fill_sound {A : Matrix} {allow : ℕ → Bool} (R : ℕ → ℕ → Prop)
    (base : ∀ i < n, ∀ j < n, Hit (A i j) k → R i j)
    (step : ∀ i < n, ∀ j < n, ∀ l < n, allow l = true → R i l → R l j → R i j)
    {r : ℕ} (hr : r ≤ n) : ∀ i < n, ∀ j < n, Hit (fill allow A r i j) k → R i j := by
  induction r with
  | zero => exact base
  | succ r ih =>
    intro i hi j hj h
    have u := ih (by omega)
    rw [fill] at h
    cases a : allow r with
    | false => rw [a,Bool.cond_false] at h; exact u _ hi _ hj h
    | true =>
      simp only [a,Bool.cond_true,hit_or,hit_and,cell_eq] at h
      rcases h with h|⟨x,y⟩
      · exact u _ hi _ hj h
      exact step i hi j hj r (by omega) a (u _ hi _ (by omega) x) (u _ (by omega) _ hj y)

lemma fill_index {A : Matrix} {allow : ℕ → Bool} (L : Index α n) (R : α → α → Prop)
    (base : ∀ p q, Hit (A (L.num p) (L.num q)) k → R p q)
    (step : ∀ p q x, allow (L.num x) = true → R p x → R x q → R p q)
    (p q : α) (h : Hit (fill allow A n (L.num p) (L.num q)) k) : R p q := by
  suffices e : R (L.obj (L.num p)) (L.obj (L.num q)) by simpa only [L.left] using e
  refine fill_sound (fun i j => R (L.obj i) (L.obj j)) ?_ ?_ le_rfl _ (L.small p) _ (L.small q) h
  · intro i hi j hj w
    apply base
    rw [L.right _ hi,L.right _ hj]
    exact w
  intro i _ j _ l hl v
  apply step
  rw [L.right _ hl]
  exact v

def free (t i : ℕ) := Bool.not (Nat.beq (digit t i) i)

lemma is_free (d : Fixed B L m t) (p : α) : free t (L.num p) = true ↔ B.Flexible p := by
  simp only [free,d.swaps p,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq,L.inj.eq_iff]
  rfl

def successor (n m : ℕ) : Matrix :=
  fun i j => cell (inv n) i (inverse n m j)

lemma successor_eq [Fintype α] (v : B.Admissible) (d : Frame B L m) (r : Jstate B L k) (x y : α) :
    Hit (successor n m (L.num x) (L.num y)) k ↔ B.circle x = y := by
  rw [successor,cell_eq,inv_digit d.corner,L.rep_iff r.2,Equiv.eq_symm_apply]
  rw [← B.mate (B.partner x),v.reverse]

def chain (n m t : ℕ) := fill (fun i => !(free t i)) (successor n m) n

lemma splice {a b c : α} (h : B.Within a b) (g : B.Within b c) : B.Within a c := by
  induction g with
  | here => exact h
  | more _ hn ih => exact .more ih hn

lemma chain_sound [Fintype α] (v : B.Admissible) (d : Fixed B L m t) (r : Jstate B L k)
    {a b : α} (h : Hit (chain n m t (L.num a) (L.num b)) k) :
    B.Within a (B.circle.symm b) := by
  refine fill_index L (fun x y => B.Within x (B.circle.symm y)) ?_ ?_ a b h
  · intro p q e
    rw [successor_eq v d.toFrame r] at e
    rw [← e,Equiv.symm_apply_apply]
    exact .here
  intro p q x nf u w
  have fx : ¬B.Flexible x := by
    intro hx
    simp only [(is_free d x).mpr hx] at nf
    contradiction
  apply splice _ w
  simpa only [Equiv.apply_symm_apply] using
    Diagram.Within.more u (by rw [Equiv.apply_symm_apply]; exact fx)

def onPath (n m t i j : ℕ) : ℕ :=
  bif Nat.beq i j then allBits (involCount n)
  else bif free t j then 0 else cell (chain n m t) i j

lemma on_path [Fintype α] (v : B.Admissible) (d : Fixed B L m t) (r : Jstate B L k)
    {a b : α} (h : Hit (onPath n m t (L.num a) (L.num b)) k) : B.Within a b := by
  simp only [onPath,cond_eq_ite,Nat.beq_eq,L.inj.eq_iff,is_free d b,cell_eq] at h
  split_ifs at h with e nf
  · rw [Nat.beq_eq,L.inj.eq_iff] at e
    rw [e]
    exact .here
  · exact (hit_zero h).elim
  rw [is_free d b] at nf
  have c := chain_sound v d r h
  simpa only [Equiv.apply_symm_apply] using
    Diagram.Within.more c (by rw [Equiv.apply_symm_apply]; exact nf)

def clash (n m t : ℕ) : ℕ :=
  anyOf n fun i =>
    bif free t i then
      anyOf n fun p => Nat.land (onPath n m t i p) (anyOf n fun q =>
        Nat.land (onPath n m t (digit t i) q) (cell (inv n) p q))
    else 0

def conflict (n m t : ℕ) : ℕ :=
  let E := chain n m t
  anyOf n fun i =>
    bif free t i then
      anyOf n fun j =>
        bif free t j then Nat.land (cell E i j) (anyOf n fun q =>
          bif Bool.and (free t q) (Bool.not (Bool.or (Nat.beq j q) (Nat.beq (digit t j) q)))
          then cell E (digit t i) q else 0)
        else 0
    else 0

lemma clash_excluded [Fintype α] (v : B.Admissible) (d : Fixed B L m t) (r : Jstate B L k) :
    ¬Hit (clash n m t) k := by
  intro hit
  simp only [clash,L.anyAt,hit_guard,hit_and,cell_eq] at hit
  obtain ⟨i,fi,p,wp,q,wq,e⟩ := hit
  rw [d.swaps] at wq
  exact v.opposite i p q ((is_free d _).mp fi) (on_path v d r wp) (on_path v d r wq)
    ((L.rep_iff r.2 _ _).mp e)

lemma conflict_excluded [Fintype α] (v : B.Admissible) (d : Fixed B L m t)
    (r : Jstate B L k) : ¬Hit (conflict n m t) k := by
  intro hit
  simp only [conflict,L.anyAt,hit_guard,hit_and,cell_eq,Bool.and_eq_true] at hit
  obtain ⟨i,_,j,fj,hj,q,⟨fq,ne⟩,hq⟩ := hit
  rw [d.swaps] at hq
  have hx := v.meet i j q ⟨chain_sound v d r hj,(is_free d _).mp fj⟩
    ⟨chain_sound v d r hq,(is_free d _).mp fq⟩
  simp only [Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true,Nat.beq_eq,d.swaps j,
    L.inj.eq_iff] at ne
  exact ne (Or.imp Eq.symm Eq.symm hx)

/-! A local return of weight four can use three or four sectors only.
Each successor may be tried on either side of its switch. -/

def links (m t i j : ℕ) : Bool :=
  let w := digit m i
  Bool.or (Nat.beq j w) (Nat.beq j (digit t w))

def eitherNext (m t i : ℕ) (test : ℕ → Bool) :=
  let w := digit m i
  Bool.or (test w) (test (digit t w))

def possible (m t i j : ℕ) : Bool :=
  Bool.and (links m t i j) (eitherNext m t j fun a =>
    let w := Nat.add (Nat.add (mass i) (mass j)) (mass a)
    Bool.or (Bool.and (links m t a i) (Nat.beq w 4))
      (eitherNext m t a fun b =>
        Bool.and (links m t b i) (Nat.beq (Nat.add w (mass b)) 4)))

def force (n m t p : ℕ) : Bool :=
  Bool.and (free t p)
    (Bool.not (possible m t (inverse n m p) (digit t p)))

lemma link_ok (d : Fixed B L m t) {p q : α} (h : B.Link p q) :
    links m t (L.num p) (L.num q) = true := by
  simp only [links,d.corner p,d.swaps (B.corner p),Bool.or_eq_true,Nat.beq_eq,L.inj.eq_iff]
  exact h

lemma either_ok (d : Fixed B L m t) {p q : α} (h : B.Link p q)
    {test : ℕ → Bool} (yes : test (L.num q) = true) :
    eitherNext m t (L.num p) test = true := by
  simp only [eitherNext,d.corner p,d.swaps (B.corner p),Bool.or_eq_true]
  rcases h with h|h
  · exact .inl (h ▸ yes)
  exact .inr (h ▸ yes)

lemma possible_ok (d : Fixed B L m t) {p q : α} (h : B.Possible p q) :
    possible m t (L.num p) (L.num q) = true := by
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨link_ok d h.1, ?_⟩
  rcases h.2 with ⟨r,a,b,w⟩|⟨r,s,a,b,c,w⟩
  · apply either_ok d a
    dsimp only
    apply (Bool.or_eq_true _ _).mpr
    left
    simp only [Bool.and_eq_true,link_ok d b,Nat.beq_eq,Nat.add_eq,d.weight,w,and_self]
  apply either_ok d a
  dsimp only
  apply (Bool.or_eq_true _ _).mpr
  right
  apply either_ok d b
  simp only [Bool.and_eq_true,link_ok d c,Nat.beq_eq,Nat.add_eq,d.weight,w,and_self]

structure OrderData (B : Diagram α) where
  r : α → ℤ
  mirror : ∀ x, r (B.partner x) = r x
  steady : ∀ x, ¬B.Flexible x → r (B.corner.symm x) = r x
  reverse : ∀ x, B.Flexible x → r (B.swap x) = -r x
  strict : ∀ x, B.Flexible x → ¬B.Possible (B.corner.symm x) (B.swap x) →
    r (B.corner.symm x) < r x

lemma orders [Fintype α] (v : B.Admissible) : Nonempty (OrderData B) := by
  obtain ⟨r,partner,steady,rev,strict⟩ := v.ranks
  have e (x : α) : r (B.corner.symm x) = r (B.circle.symm x) := by
    have h := partner (B.corner.symm x)
    rw [Diagram.partner,Equiv.apply_symm_apply] at h
    exact h.symm
  exact ⟨⟨r,partner,fun x h => (e x).trans (steady _ h),rev,
      fun x h l => (e x).trans_lt (strict _ h l)⟩⟩

lemma force_lt (s : OrderData B) (d : Fixed B L m t) {x : α}
    (h : force n m t (L.num x) = true) : s.r (B.corner.symm x) < s.r x := by
  obtain ⟨hf,nr⟩ := (Bool.and_eq_true _ _).mp h
  apply s.strict _ ((is_free d _).mp hf)
  intro a
  rw [inv_digit d.corner,d.swaps,possible_ok d a] at nr
  contradiction

def direct (n m t : ℕ) : Matrix := fun i j =>
  let f := Bool.and (Nat.beq (digit m i) j) (Bool.or (!(free t j)) (force n m t j))
  let g := Bool.and (Nat.beq (digit m j) i) (!(free t i))
  bif Bool.or f g then allBits (involCount n) else cell (inv n) i j

def reflected (n t i j : ℕ) :=
  bif Bool.and (free t i) (Nat.beq (digit t i) j) then allBits (involCount n) else 0

def inequalities (n m t : ℕ) : Matrix := fun i j =>
  bif Nat.ble n i then
    (bif Nat.ble n j then
       cell (direct n m t) (Nat.sub j n) (Nat.sub i n)
     else reflected n t (Nat.sub i n) j)
  else bif Nat.ble n j then reflected n t i (Nat.sub j n)
  else cell (direct n m t) i j

def badOrder (n m t : ℕ) :=
  let A := fill (fun _ => true) (inequalities n m t) (Nat.add n n)
  anyOf n fun i => bif force n m t i then cell A i (inverse n m i) else 0

lemma direct_ok (s : OrderData B) (d : Fixed B L m t) (r : Jstate B L k)
    {x y : α} (h : Hit (direct n m t (L.num x) (L.num y)) k) : s.r x ≤ s.r y := by
  simp only [direct,cond_eq_ite,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,
    d.corner x,d.corner y,L.inj.eq_iff,cell_eq] at h
  split_ifs at h with hc
  · simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,
      L.inj.eq_iff,Bool.not_eq_true',← Bool.not_eq_true,is_free d x,is_free d y] at hc
    rcases hc with ⟨eq,hf|hf⟩|⟨eq,hf⟩
    · have e := s.steady y hf
      rw [← eq,Equiv.symm_apply_apply] at e
      rw [← eq,e]
    · have e := force_lt s d hf
      rw [← eq,Equiv.symm_apply_apply] at e
      rw [← eq]
      exact e.le
    have e := s.steady x hf
    rw [← eq,Equiv.symm_apply_apply] at e
    rw [← eq,e]
  rw [← (L.rep_iff r.2 _ _).mp h,s.mirror]

lemma reflected_ok (s : OrderData B) (d : Fixed B L m t)
    {x y : α} (h : Hit (reflected n t (L.num x) (L.num y)) k) : s.r y = -s.r x := by
  obtain ⟨w,_⟩ := hit_guard.mp h
  rw [Bool.and_eq_true,is_free d x,Nat.beq_eq,d.swaps,L.inj.eq_iff] at w
  rw [← w.2,s.reverse _ w.1]

def rateAt (L : Index α n) (s : OrderData B) (i : ℕ) :=
  if n ≤ i then -s.r (L.obj (i-n)) else s.r (L.obj i)

lemma rate_pos (L : Index α n) (s : OrderData B) (x : α) :
    rateAt L s (L.num x) = s.r x := by
  rw [rateAt,if_neg (L.small x).not_ge,L.left]

lemma inequalities_ok (s : OrderData B) (d : Fixed B L m t) (r : Jstate B L k)
    (i : ℕ) (hi : i < n+n) (j : ℕ) (hj : j < n+n)
    (h : Hit (inequalities n m t i j) k) : rateAt L s i ≤ rateAt L s j := by
  simp only [inequalities,cond_eq_ite,Nat.ble_eq,Nat.sub_eq,cell_eq] at h
  unfold rateAt
  by_cases a : n ≤ i
  · have u := L.right (i-n) (by omega)
    by_cases b : n ≤ j
    · have v := L.right (j-n) (by omega)
      rw [if_pos a,if_pos b,neg_le_neg_iff]
      apply direct_ok s d r
      rw [u,v]
      simpa only [if_pos a,if_pos b] using h
    have v := L.right j (by omega)
    rw [if_pos a,if_neg b]
    exact (reflected_ok s d (x:=L.obj (i-n)) (y:=L.obj j) (k:=k)
      (by rw [u,v]; simpa only [if_pos a,if_neg b] using h)).symm.le
  have u := L.right i (by omega)
  by_cases b : n ≤ j
  · have v := L.right (j-n) (by omega)
    rw [if_neg a,if_pos b,reflected_ok s d (x:=L.obj i) (y:=L.obj (j-n)) (k:=k)
      (by rw [u,v]; simpa only [if_neg a,if_pos b] using h),neg_neg]
  have v := L.right j (by omega)
  rw [if_neg a,if_neg b]
  apply direct_ok s d r
  rw [u,v]
  simpa only [if_neg a,if_neg b] using h

lemma order_excluded [Fintype α] (v : B.Admissible) (d : Fixed B L m t) (r : Jstate B L k) :
    ¬Hit (badOrder n m t) k := by
  intro h
  obtain ⟨s⟩ := orders v
  rw [badOrder,L.anyAt] at h
  obtain ⟨p,hp⟩ := h
  rw [hit_guard,cell_eq,inv_digit d.corner,Nat.add_eq] at hp
  have g := force_lt s d hp.1
  have idx (x) : L.num x < n+n := Nat.lt_add_right _ (L.small x)
  have e := fill_sound (fun a b => rateAt L s a ≤ rateAt L s b)
    (inequalities_ok s d r) (fun _ _ _ _ _ _ _ x y => le_trans x y)
    le_rfl _ (idx p) _ (idx (B.corner.symm p)) hp.2
  rw [rate_pos,rate_pos] at e
  exact g.not_ge e

/-- An invariant subset incompatible with traversal of all flexible
vertices. Its code gives a subset of indices and one missed vertex. -/
def lost (n m t c p : ℕ) : ℕ :=
  let ok := (Nat.ble p n && !(Nat.beq p n)) && free t p &&
    !c.testBit p && !c.testBit (digit t p) && someTest n (Nat.testBit c)
  let full := allBits (involCount n)
  bif ok then
    every full n fun i =>
      bif c.testBit i then
        anyOf n fun j => bif c.testBit j then cell (successor n m) i j else 0
      else full
  else 0

lemma lost_excluded [Fintype α] (v : B.Admissible) (d : Fixed B L m t)
    (r : Jstate B L k) (c p : ℕ) : ¬Hit (lost n m t c p) k := by
  intro h
  simp only [lost,hit_guard,Bool.and_eq_true,Nat.ble_eq,
    Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq,L.reach] at h
  obtain ⟨⟨⟨⟨⟨⟨le,ne⟩,free1⟩,x⟩,y⟩,a,ha⟩,mask⟩ := h
  obtain ⟨b,rfl⟩ := L.pre (lt_of_le_of_ne le ne)
  have step (u : α) (hu : c.testBit (L.num u) = true) :
      c.testBit (L.num (B.circle u)) = true := by
    have z := (hit_every.mp mask).2 _ (L.small u)
    rw [hu,Bool.cond_true,L.anyAt] at z
    obtain ⟨w,hw⟩ := z
    rw [hit_guard,cell_eq,successor_eq v d.toFrame r] at hw
    rw [hw.2]
    exact hw.1
  obtain ⟨j,hj⟩ := v.visit a b ((is_free d b).mp free1)
  have keep (i) : c.testBit (L.num (B.circle^[i] a)) = true := by
    induction i with
    | zero => exact ha
    | succ i ih => rw [iterate_succ_apply']; exact step _ ih
  have e := keep j
  rcases hj with eq|eq
  · rw [eq] at e
    exact x e
  rw [eq,← d.swaps] at e
  exact y e

def nextAt (m j i : ℕ) := digit m (digit j i)
def sameAt (t p q : ℕ) := Bool.or (Nat.beq q p) (Nat.beq q (digit t p))

def tripleAt (m t j a : ℕ) : Bool :=
  let b := nextAt m j a
  let c := nextAt m j b
  let u := digit j a
  let v := digit j b
  let w := digit j c
  free t a && (free t u && (!(sameAt t a u) &&
    (sameAt t u (nextAt m j c) && (sameAt t u v && (Nat.beq (nextAt m j u) w &&
    (sameAt t a (nextAt m j v) && (sameAt t a (nextAt m j w) &&
    (Nat.beq (mass a) 1 && (Nat.beq (mass b) 1 && (Nat.beq (mass c) 1 &&
    (Nat.beq (mass u) 1 && Nat.beq (mass w) 1)))))))))))

def doubleAt (m t j a b : ℕ) : Bool :=
  let u := nextAt m j a
  let c := digit j a
  let d := digit j u
  let f := digit j b
  free t a && (free t b && (!(sameAt t a b) &&
    (sameAt t b (nextAt m j u) && (sameAt t c d && (sameAt t c (nextAt m j b) &&
    (sameAt t f (nextAt m j c) && (sameAt t f (nextAt m j d) &&
    (sameAt t a (nextAt m j f) && (Nat.beq (mass a) 1 && (Nat.beq (mass u) 2 &&
    (Nat.beq (mass b) 1 && (Nat.beq (mass c) 1 && Nat.beq (mass f) 1))))))))))))

def throws (n m t j : ℕ) :=
  (someTest n (tripleAt m t j)) || (someTest n fun a => someTest n (doubleAt m t j a))

lemma next_read [Fintype α] (v : B.Admissible) (d : Frame B L m)
    {j : ℕ} (h : L.Codes j B.partner) (p : α) :
    nextAt m j (L.num p) = L.num (B.circle p) := by
  rw [nextAt,h p,d.corner,← B.mate (B.partner p),v.reverse]

lemma same_read (d : Fixed B L m t) (p q : α) :
    sameAt t (L.num p) (L.num q) = true ↔ B.Same p q := by
  rw [sameAt,d.swaps,Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq,L.inj.eq_iff,L.inj.eq_iff]
  rfl

lemma detects [Fintype α] (v : B.Admissible) (d : Fixed B L m t)
    {j : ℕ} (h : L.Codes j B.partner) :
    throws n m t j = true ↔ B.Exceptional := by
  have codes (a : α) := h a
  simp only [throws,Diagram.Exceptional,Bool.or_eq_true,L.reach,tripleAt,doubleAt,
    next_read v d.toFrame h,codes,Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',
    ← Bool.not_eq_true,is_free d,same_read d,d.weight,L.inj.eq_iff]
  rfl

def demand (n : ℕ) (A : Matrix) (word : ℕ) :=
  every (allBits (involCount n)) n fun i =>
    let j := digit word i
    bif Nat.ble j (Nat.sub n 1) then cell A i j else 0

lemma demanded {A : Matrix} {word : ℕ} {f : α → α}
    (r : Records n A k (L.project f)) (h : Hit (demand n A word) k) : L.Codes word f := by
  intro x
  have e := (hit_every.mp h).2 _ (L.small x)
  dsimp only at e
  rw [hit_guard,Nat.ble_eq,Nat.sub_eq,cell_eq] at e
  have l : digit word (L.num x) < n := by have := L.small x; omega
  have p := (r _ (L.small x) _ l).mp e.2
  rw [Index.project,L.left] at p
  exact p.symm

def bag {β : Type} (f : β → ℕ) : List β → ℕ
  | [] => 0
  | a :: s => Nat.lor (f a) (bag f s)

lemma hit_bag {β : Type} {f : β → ℕ} {s : List β} :
    Hit (bag f s) k ↔ ∃ a ∈ s, Hit (f a) k := by
  induction s with
  | nil => simp [bag]
  | cons a s ih => rw [bag,hit_or,ih]; simp

structure Cases where
  t : ℕ
  two : List ℕ
  one : List (ℕ × ℕ)
  out : List (ℕ × ℕ)
  last : List ℕ

def goodTwo (n m t u : ℕ) := bif Doubles n m t u then short n m t u else 0
def goodOne (n m t : ℕ) (p : ℕ × ℕ) :=
  bif Singles n m t p.1 p.2 then Nat.xor (allBits (involCount n)) (Crossing n m p.1) else 0

def compatible (n m t : ℕ) (j : ℕ) :=
  bif throws n m t j then demand n (inv n) j else 0

def pass (n m : ℕ) (C : Cases) : Bool :=
  let t := C.t
  let full := allBits (involCount n)
  let a := bag (goodTwo n m t) C.two
  let b := Nat.lor a (Nat.lor (bag (goodOne n m t) C.one)
    (Nat.lor (conflict n m t) (clash n m t)))
  let c := Nat.lor b (Nat.lor (badOrder n m t) (Nat.lor
    (bag (fun q => lost n m t q.1 q.2) C.out) (bag (compatible n m t) C.last)))
  Bool.or (coverTest full a) (Bool.or (coverTest full b) (coverTest full c))

lemma pass_sound {C : Cases} (h : pass n m C = true) : Graph n m C.t := by
  intro α inst B L v d
  obtain ⟨k,r⟩ := state_exists v L
  have full := hit_all.mpr r.1
  by_contra! bad
  have np : ¬Nonempty B.Pattern := fun u => bad (.inl u)
  have ne : ¬B.Exceptional := fun u => bad (.inr u)
  have two : ¬Hit (bag (goodTwo n m C.t) C.two) k := by
    intro yes
    obtain ⟨u,_,p⟩ := hit_bag.mp yes
    obtain ⟨p,q⟩ := hit_guard.mp p
    exact short_bad v d r np p q
  have one : ¬Hit (bag (goodOne n m C.t) C.one) k := by
    intro yes
    obtain ⟨u,_,p⟩ := hit_bag.mp yes
    obtain ⟨p,q⟩ := hit_guard.mp p
    exact (hit_neg r.1).mp q (crossing v d r np p)
  have out : ¬Hit (bag (fun q => lost n m C.t q.1 q.2) C.out) k := by
    intro yes
    obtain ⟨u,_,p⟩ := hit_bag.mp yes
    exact lost_excluded v d r _ _ p
  have last : ¬Hit (bag (compatible n m C.t) C.last) k := by
    intro yes
    obtain ⟨j,_,u⟩ := hit_bag.mp yes
    obtain ⟨q,x⟩ := hit_guard.mp u
    exact ne ((detects v d (demanded r.2 x)).mp q)
  unfold pass at h
  simp only [Bool.or_eq_true] at h
  rcases h with a|b|c
  · exact two (covered a full)
  · have u := covered b full
    simp only [hit_or,two,one,conflict_excluded v d r,clash_excluded v d r,or_self] at u
  have u := covered c full
  simp only [hit_or,two,one,conflict_excluded v d r,clash_excluded v d r,
    order_excluded v d r,out,last,or_self] at u

/-! Simultaneous classification of the local switches for a fixed
    boundary corner permutation. -/

def eqSlot (r i j : ℕ) :=
  bif Nat.beq i j then allBits (swapCount r) else cell (swaps r) i j

def linkSlot (r m i j : ℕ) := eqSlot r (digit m i) j

def viaConvex (r m : ℕ) : Matrix := fun a b =>
  anyOf (Nat.add 8 r) fun u =>
    bif Nat.beq (mass u) 1 then Nat.land (linkSlot r m a u) (linkSlot r m u b)
    else 0

def legal (r m : ℕ) : Matrix := fun i j =>
  Nat.land (linkSlot r m i j) (anyOf (Nat.add 8 r) fun a =>
    let w := Nat.add (Nat.add (mass i) (mass j)) (mass a)
    Nat.land (linkSlot r m j a)
      (bif Nat.beq w 4 then linkSlot r m a i
       else bif Nat.beq w 3 then cell (viaConvex r m) a i else 0))

def Tstate (B : Diagram α) {r : ℕ} (L : Index α (8+r)) (k : ℕ) :=
  k < swapCount r ∧ Records (8+r) (swaps r) k (L.project B.swap)

section Switches
variable {r : ℕ} {I : Index α (8+r)}

lemma tRecording [Fintype α] (v : B.Admissible) (d : Frame B I m) :
    ∃ k, Tstate B I k := by
  apply swap_records (I.invol v.exchange)
  intro i hi
  obtain ⟨x,rfl⟩ := I.pre hi
  rw [Index.project,I.left]
  have h : mass (I.num (B.swap x)) = mass (I.num x) := by rw [d.weight,d.weight,v.sameWeight]
  simp only [mass,cond_eq_ite,Nat.ble_eq] at h
  split_ifs at h <;> omega

lemma eqSlot_ok (q : Tstate B I k) {x y : α} :
    Hit (eqSlot r (I.num x) (I.num y)) k ↔ B.Same x y := by
  simp only [eqSlot,cond_eq_ite,Nat.beq_eq,I.inj.eq_iff,cell_eq]
  by_cases e : x = y
  · subst y
    simp [hit_all,q.1,Diagram.Same]
  have ne : (I.num x).beq (I.num y) ≠ true := by
    intro h; rw [Nat.beq_eq,I.inj.eq_iff] at h; exact e h
  simp only [if_neg ne,I.rep_iff q.2,Diagram.Same,Ne.symm e,false_or]
  exact eq_comm

lemma linkSlot_ok (d : Frame B I m) (q : Tstate B I k) {x y : α} :
    Hit (linkSlot r m (I.num x) (I.num y)) k ↔ B.Link x y := by
  rw [linkSlot,d.corner,eqSlot_ok q]
  rfl

lemma via_ok (d : Frame B I m) (q : Tstate B I k) {x y z : α}
    (a : B.Link x z) (b : B.Link z y) (u : B.weight z = 1) :
    Hit (viaConvex r m (I.num x) (I.num y)) k := by
  rw [viaConvex,Nat.add_eq,I.anyAt]
  exact ⟨z, by rw [hit_guard,Nat.beq_eq,d.weight,hit_and,linkSlot_ok d q,linkSlot_ok d q]
               exact ⟨u,a,b⟩⟩

lemma legal_ok [Fintype α] (v : B.Admissible) (d : Frame B I m) (q : Tstate B I k)
    {x y : α} (a : B.Possible x y) : Hit (legal r m (I.num x) (I.num y)) k := by
  rw [legal,hit_and,linkSlot_ok d q,Nat.add_eq,I.anyAt]
  refine ⟨a.1,?_⟩
  rcases a.2 with ⟨z,h₁,h₂,w⟩|⟨z,u,h₁,h₂,h₃,w⟩
  · refine ⟨z,?_⟩
    simp only [Nat.add_eq,d.weight,w,Nat.beq_refl,Bool.cond_true,hit_and,linkSlot_ok d q]
    exact ⟨h₁,h₂⟩
  have hx := (v.sectors x).1
  have hy := (v.sectors y).1
  have hz := (v.sectors z).1
  have hu := (v.sectors u).1
  have l : B.weight x + B.weight y + B.weight z = 3 := by omega
  refine ⟨z,?_⟩
  simp only [Nat.add_eq,d.weight,l,show Nat.beq 3 4 = false by decide,Nat.beq_refl,
    Bool.cond_false,Bool.cond_true,hit_and,linkSlot_ok d q,cell_eq]
  exact ⟨h₁,via_ok d q h₂ h₃ (by omega)⟩

def off (r i j : ℕ) := Nat.xor (allBits (swapCount r)) (cell (swaps r) i j)

def many (r : ℕ) : ℕ :=
  let n := Nat.add 8 r
  anyOf n fun i =>
    Nat.land (off r i i) (anyOf n fun j =>
      bif Nat.beq i j then 0 else Nat.land (off r j j) (off r i j))

def crossed (r m i j : ℕ) :=
  let n := Nat.add 8 r
  let p := inverse n m i
  let q := inverse n m j
  Nat.land (cell (swaps r) i j)
    (Nat.land (off r (digit m i) (digit m j))
      (Nat.lor (cell (legal r m) p j) (cell (legal r m) q i)))

def feasible (r m : ℕ) : ℕ :=
  let n := Nat.add 8 r
  Nat.land (many r)
    (every (allBits (swapCount r)) n fun i =>
      Nat.land (cell (legal r m) i (digit m i))
        (Nat.lor (cell (swaps r) i i) (anyOf n (crossed r m i))))

lemma off_iff (q : Tstate B I k) {p z : α} :
    Hit (off r (I.num p) (I.num z)) k ↔ B.swap p ≠ z := by
  rw [off,hit_neg q.1,cell_eq,I.rep_iff q.2]

lemma many_hit [Fintype α] (v : B.Admissible) (q : Tstate B I k) : Hit (many r) k := by
  obtain ⟨x,y,fx,fy,ne⟩ := v.many
  simp only [many,Nat.add_eq,I.anyAt,hit_and]
  have distinct : (I.num x).beq (I.num y) ≠ true := by
    intro e
    rw [Nat.beq_eq,I.inj.eq_iff] at e
    exact ne (.inl e.symm)
  refine ⟨x,(off_iff q).mpr fx,y,?_⟩
  rw [cond_eq_ite,if_neg distinct,hit_and,off_iff q,off_iff q]
  exact ⟨fy,fun e => ne (.inr e.symm)⟩

lemma crossed_hit [Fintype α] (v : B.Admissible) (d : Frame B I m)
    (q : Tstate B I k) {p : α} (hp : B.Flexible p) :
    Hit (crossed r m (I.num p) (I.num (B.swap p))) k := by
  have lab (x) := d.corner x
  simp only [crossed,hit_and,cell_eq,I.rep_iff q.2,lab,off_iff q,hit_or,Nat.add_eq,
    inv_digit d.corner]
  refine ⟨trivial,?_,(v.extra _ hp).imp (legal_ok v d q) (legal_ok v d q)⟩
  intro e
  exact hp (v.distinct _ _ (.inr rfl) (.inr e.symm))

lemma feasible_hit [Fintype α] (v : B.Admissible) (d : Frame B I m)
    (q : Tstate B I k) : Hit (feasible r m) k := by
  have lab (x) := d.corner x
  simp only [feasible,Nat.add_eq,hit_and,I.everyAt (h:=hit_all.mpr q.1),cell_eq,
    hit_or,I.anyAt,lab,I.rep_iff q.2]
  refine ⟨many_hit v q,fun x => ⟨legal_ok v d q (v.base x),?_⟩⟩
  by_cases h : B.swap x = x
  · exact .inl h
  exact .inr ⟨_,crossed_hit v d q h⟩

end Switches

/-! Reindexing uses an explicitly checked permutation. The inverse is
    not needed in the certificate. -/

def permutes (n p : ℕ) :=
  Nat.beq (anyOf n (fun i => flag (digit p i))) (allBits n)

lemma reindex [Finite α] (L : Index α n) {p : ℕ} (ok : permutes n p = true) :
    ∃ K : Index α n, ∀ x, K.num x = digit p (L.num x) := by
  rw [permutes,Nat.beq_eq] at ok
  have hit (i : ℕ) : (∃ x, digit p (L.num x) = i) ↔ i < n := by
    rw [← hit_all,← ok,L.anyAt]
    simp only [hit_flag]
  let f := fun x => L.obj (digit p (L.num x))
  have sur : Surjective f := by
    intro x
    obtain ⟨y,h⟩ := (hit _).mpr (L.small x)
    exact ⟨y,by unfold f; rw [h,L.left]⟩
  let g := Equiv.ofBijective f ⟨(Finite.injective_iff_surjective).mpr sur,sur⟩
  let K : Index α n :=
    ⟨L.num ∘ g, g.symm ∘ L.obj, fun _ => L.small _,
     fun x => by simp only [comp_apply,L.left,Equiv.symm_apply_apply],
     fun i hi => by simp only [comp_apply,Equiv.apply_symm_apply,L.right i hi]⟩
  exact ⟨K,fun x => L.right _ ((hit _).mp ⟨x,rfl⟩)⟩

def aliasOK (n m t q p : ℕ) :=
  Bool.and (permutes n p) (holds n fun i =>
    let y := digit p i
    Nat.beq (mass y) (mass i) &&
      (Nat.beq (digit m y) (digit p (digit m i)) &&
      Nat.beq (digit t y) (digit p (digit q i))))

def aliasMask (r m t : ℕ) (labels : ℕ × ℕ) :=
  let n := Nat.add 8 r
  let q := labels.1
  let p := labels.2
  bif aliasOK n m t q p then demand n (swaps r) q else 0

lemma via_relabel {r : ℕ} [Fintype α] (v : B.Admissible)
    {I : Index α (8+r)} (d : Frame B I m) (q : Tstate B I k)
    (g : Graph (8+r) m t) (a : ℕ × ℕ) (h : Hit (aliasMask r m t a) k) : Done B := by
  unfold aliasMask at h
  obtain ⟨ok,read⟩ := hit_guard.mp h
  obtain ⟨p,good⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨K,e⟩ := reindex I p
  have key := demanded q.2 read
  have all (x) : mass (K.num x) = mass (I.num x) ∧
      digit m (K.num x) = K.num (B.corner x) ∧ digit t (K.num x) = K.num (B.swap x) := by
    have h' := (I.through _).mp good x
    simp only [Bool.and_eq_true,Nat.beq_eq,d.corner x,key x] at h'
    simp only [e]
    exact h'
  apply g (L:=K) v
  exact ⟨⟨fun x => (all x).1.trans (d.weight x),fun x => (all x).2.1⟩,fun x => (all x).2.2⟩

structure Class where
  data : Cases
  label : List (ℕ × ℕ)

def classify (r m : ℕ) (cs : List Class) :=
  Bool.and
    (cs.all (fun c => pass (Nat.add 8 r) m c.data))
    (coverTest (feasible r m)
      (bag (fun c => bag (aliasMask r m c.data.t) c.label) cs))

theorem classified {r : ℕ} {cs : List Class} (h : classify r m cs = true) : Shape (8+r) m := by
  intro α inst B I v d
  obtain ⟨i,q⟩ := tRecording v d
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨c,hc,z⟩ := hit_bag.mp (covered b (feasible_hit v d q))
  obtain ⟨j,_,hj⟩ := hit_bag.mp z
  exact via_relabel v d q (pass_sound (List.all_eq_true.mp a c hc)) j hj

/-! Number each cycle of the corner permutation consecutively, with
    arbitrary starting points and arbitrary order of cycles. -/

lemma order_steps (P : Equiv.Perm α) (e₀ : α ≃ Fin n) (r : ℕ) (hr : r ≤ n) :
    ∃ e : α ≃ Fin n, ∀ x, (e x).val < r → (e (P x)).val ≤ (e x).val + 1 := by
  induction r with
  | zero => exact ⟨e₀,fun x h => (Nat.not_lt_zero _ h).elim⟩
  | succ r ih =>
    obtain ⟨e,he⟩ := ih (by omega)
    let x := e.symm ⟨r,hr⟩
    have ex : (e x).val = r := by simp [x]
    have uni (z) (h : (e z).val = r) : z = x := e.injective (Fin.ext (h.trans ex.symm))
    by_cases h : (e (P x)).val ≤ r+1
    · refine ⟨e,fun z hz => ?_⟩
      by_cases l : (e z).val < r
      · exact he z l
      have q := uni z (by omega)
      rw [q,ex]
      exact h
    let u := (⟨r+1,by have := (e (P x)).isLt; omega⟩ : Fin n)
    let s := Equiv.swap u (e (P x))
    have keep (j : Fin n) (hj : j.val ≤ r) : s j = j := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro eq
        have := congrArg Fin.val eq
        change j.val = r+1 at this
        omega
      intro eq
      rw [eq] at hj
      omega
    refine ⟨e.trans s,?_⟩
    intro z hz
    change (s (e z)).val < r+1 at hz
    have ez : s (e z) = e z := by
      have this := keep _ (show (s (e z)).val ≤ r by omega)
      exact this.symm.trans (Equiv.swap_apply_self _ _ _)
    change (s (e (P z))).val ≤ (s (e z)).val + 1
    rw [ez] at hz ⊢
    by_cases l : (e z).val < r
    · rw [keep _ ((he z l).trans (by omega))]
      exact he z l
    have eq := uni z (by omega)
    rw [eq,ex,show s (e (P x)) = u from Equiv.swap_apply_right _ _]

def Ordered (P : Equiv.Perm α) (L : Index α n) : Prop :=
  ∀ a, L.num (P a) ≤ L.num a + 1

lemma ordered_index [Fintype α] (P : Equiv.Perm α) (eq : Fintype.card α = n) (nz : 0 < n) :
    ∃ L : Index α n, Ordered P L := by
  obtain ⟨e,he⟩ := order_steps P (Fintype.equivFinOfCardEq eq) n le_rfl
  let L : Index α n :=
    ⟨fun x => (e x).val,fun i => e.symm ⟨i%n,Nat.mod_lt i nz⟩,fun x => (e x).isLt,
      fun x => by
        rw [← Equiv.eq_symm_apply]
        exact Fin.ext (Nat.mod_eq_of_lt (e x).isLt),
      fun i hi => by rw [Equiv.apply_symm_apply]; exact Nat.mod_eq_of_lt hi⟩
  exact ⟨L,fun x => he x (e x).isLt⟩

lemma ordered_lower (P : Equiv.Perm α) (L : Index α n) (ord : Ordered P L)
    (p q : α) (hp : L.num (P p) ≤ L.num p) (hq : L.num p < L.num q) :
    L.num p < L.num (P q) := by
  classical
  let K := (range (L.num p+1)).image L.obj
  have mem (x : α) : x ∈ K ↔ L.num x ≤ L.num p := by
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [mem_range] at hi
      rw [L.right i (by have := L.small p; omega)]
      omega
    intro h
    exact mem_image.mpr ⟨L.num x,mem_range.mpr (by omega),L.left _⟩
  have step (u) (hu : u ∈ K) : P u ∈ K := by
    rw [mem] at hu ⊢
    by_cases e : L.num u = L.num p
    · rw [L.inj e]
      exact hp
    have := ord u
    omega
  have onto := surjOn_of_injOn_of_card_le P
    (s:=K) (t:=K) (fun u hu => step u hu) P.injective.injOn le_rfl
  by_contra! hn
  obtain ⟨z,hz,e⟩ := onto ((mem (P q)).mpr hn)
  have eq := P.injective e
  exact hq.not_ge ((mem _).mp (eq ▸ hz))

def width (n : ℕ) := Nat.shiftLeft 1 n

@[simp] lemma width_eq (n : ℕ) : width n = 2^n := by
  change 1 <<< n = _
  rw [Nat.shiftLeft_eq,one_mul]

lemma bounded_bits {w : ℕ} (h : ∀ j, Hit w j → j < n) : w < 2^n := by
  have eq : w % 2^n = w := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · simp [hi]
    have no : w.testBit i ≠ true := fun e => hi (h _ e)
    simp [hi,Bool.eq_false_iff.mpr no]
  exact eq ▸ Nat.mod_lt w (show 0 < 2^n by positivity)

lemma low_bit {i w : ℕ} (hi : i < n) (hw : w < 2^n) :
    (2^n+w).testBit i = w.testBit i := by
  have h := Nat.testBit_mod_two_pow (2^n+w) n i
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt hw,decide_eq_true hi,Bool.true_and] at h
  exact h.symm

lemma bit_high {w : ℕ} (hw : w < 2^n) : (2^n+w).testBit n = true := by
  rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hw]
  rfl

def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1,i =>
    let w := width n
    let a := column n i
    Nat.lor a (Nat.shiftLeft (bif Nat.beq i n then allBits w else a) w)

lemma hit_column (i : ℕ) : Hit (column n i) k ↔ k < 2^n ∧ k.testBit i = true := by
  induction n generalizing k with
  | zero =>
    rw [column]
    apply iff_of_false hit_zero
    rintro ⟨h,h'⟩
    have : k = 0 := by simpa using h
    simp [this] at h'
  | succ n ih =>
    rw [column]
    simp only [hit_or,hit_shift,width_eq,cond_eq_ite,Nat.beq_eq,ih,pow_succ]
    by_cases low : k < 2^n
    · simp [low,show ¬2^n ≤ k by omega,show k < 2^n * 2 by omega]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
    by_cases same : i = n
    · subst i
      simp only [if_true,hit_all,Nat.add_sub_cancel_left,le_add_iff_nonneg_right,
        zero_le,true_and]
      by_cases hd : d < 2^n
      · simp [bit_high hd,hd,show 2^n+d < 2^n*2 by omega]
      simp [hd,low,show ¬2^n+d < 2^n*2 by omega]
    rw [if_neg same,ih,Nat.add_sub_cancel_left]
    by_cases hd : d < 2^n
    · have hi : (2^n+d).testBit i = d.testBit i := by
        by_cases h : i < n
        · exact low_bit h hd
        have p := Nat.pow_le_pow_right (n:=2) (by decide) (show n+1 ≤ i by omega)
        rw [pow_succ] at p
        rw [Nat.testBit_lt_two_pow (show 2^n+d < 2^i by omega),
          Nat.testBit_lt_two_pow (show d < 2^i by omega)]
      simp [hi,low,hd,show 2^n+d < 2^n*2 by omega]
    simp [hd,low,show ¬2^n+d < 2^n*2 by omega]

def population (n w : ℕ) := ∑ i ∈ range n, (if w.testBit i then 1 else 0 : ℤ)

def layer : ℕ → ℕ → ℕ
  | 0,c => bif Nat.beq c 0 then 1 else 0
  | n+1,c =>
    Nat.lor (layer n c) (Nat.shiftLeft
      (bif Nat.beq c 0 then 0 else layer n (Nat.sub c 1)) (width n))

lemma layer_hit {w c : ℕ} (h : w < 2^n) (count : population n w = c) :
    Hit (layer n c) w := by
  induction n generalizing w c with
  | zero =>
    have hw : w = 0 := by simpa using h
    have hc : c = 0 := by simpa [population] using count.symm
    rw [hw,hc,layer]
    exact hit_all.mpr Nat.zero_lt_one
  | succ n ih =>
    rw [layer,hit_or]
    rw [population,sum_range_succ] at count
    by_cases low : w < 2^n
    · left
      apply ih low
      simpa only [population,Nat.testBit_lt_two_pow low,Bool.false_eq_true,if_false,add_zero] using count
    right
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
    rw [pow_succ] at h
    have hv : v < 2^n := by omega
    have swap : population n (2^n+v) = population n v :=
      sum_congr rfl (fun i hi => by rw [low_bit (mem_range.mp hi) hv])
    rw [bit_high hv,if_pos rfl] at count
    change population n (2^n+v) + 1 = c at count
    rw [swap] at count
    have pos : 0 ≤ population n v := by
      apply sum_nonneg
      intro i _
      split <;> decide
    have cn : c ≠ 0 := by omega
    rw [hit_shift,width_eq,Nat.add_sub_cancel_left]
    refine ⟨by omega,?_⟩
    simp only [cond_eq_ite,Nat.beq_eq,if_neg cn,Nat.sub_eq]
    exact ih hv (by omega)

def colors (B : Diagram α) (L : Index α n) :=
  whereMask n (fun i => Nat.beq (B.weight (L.obj i)) 1)

lemma colors_num (B : Diagram α) (L : Index α n) (x : α) :
    (colors B L).testBit (L.num x) = true ↔ B.weight x = 1 := by
  change Hit _ _ ↔ _
  rw [colors,hit_where,and_iff_right (L.small _),L.left,Nat.beq_eq]

lemma colors_hit [Fintype α] (v : B.Admissible) (L : Index α n) :
    Hit (layer n 8) (colors B L) := by
  apply layer_hit
  · apply bounded_bits
    exact fun _ h => (hit_where.mp h).1
  rw [population,← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp L.eqv]
  have t (x : α) : (if (colors B L).testBit (L.num x) then (1:ℤ) else 0) =
      2 - (B.weight x : ℤ) := by
    have := v.sectors x
    split_ifs with e
    · rw [(colors_num _ _ _).mp e]; norm_num
    have ne := (colors_num B L x).not.mp e
    omega
  exact (sum_congr rfl (fun x _ => t x)).trans v.totals

/-- The bit at i is one when the next label along its cycle is i+1.
Only n-1 bits are needed. -/
def steps (P : Equiv.Perm α) (L : Index α n) :=
  whereMask (n-1) (fun i => Nat.beq (L.num (P (L.obj i))) i.succ)

lemma step_lt (P : Equiv.Perm α) (L : Index α n) : steps P L < 2^(n-1) :=
  bounded_bits (fun _ h => (hit_where.mp h).1)

lemma rise_iff (P : Equiv.Perm α) (L : Index α n) (x : α) :
    Hit (steps P L) (L.num x) ↔ L.num (P x) = L.num x + 1 := by
  rw [steps,hit_where,L.left,Nat.beq_eq]
  have := L.small (P x)
  omega

def Jump (u i j : ℕ) :=
  (j = i+1 ∧ Hit u i) ∨
    (j ≤ i ∧ ¬Hit u i ∧ (j = 0 ∨ ¬Hit u (j-1)) ∧ ∀ a < i, j ≤ a → Hit u a)

lemma jump_unique {u i j l : ℕ} (h : Jump u i j) (e : Jump u i l) : j = l := by
  rcases h with ⟨x,y⟩|⟨h₁,h₂,h₃,h₄⟩
  · rcases e with ⟨t,_⟩|⟨_,t,_⟩
    · exact x.trans t.symm
    exact (t y).elim
  rcases e with ⟨_,y⟩|⟨e₁,_,e₃,e₄⟩
  · exact (h₂ y).elim
  rcases lt_trichotomy j l with lt|eq|gt
  · exact ((e₃.resolve_left (by omega)) (h₄ (l-1) (by omega) (by omega))).elim
  · exact eq
  exact ((h₃.resolve_left (by omega)) (e₄ (j-1) (by omega) (by omega))).elim

lemma jump_index {P : Equiv.Perm α} (ord : Ordered P L) (x : α) :
    Jump (steps P L) (L.num x) (L.num (P x)) := by
  by_cases h : L.num (P x) = L.num x + 1
  · exact .inl ⟨h,(rise_iff P L x).mpr h⟩
  have bound : L.num (P x) ≤ L.num x := by have := ord x; omega
  refine .inr ⟨bound,(rise_iff P L x).not.mpr h,?_,?_⟩
  · by_cases hz : L.num (P x) = 0
    · exact .inl hz
    right
    intro hu
    have sm := L.small (P x)
    obtain ⟨y,hy⟩ := L.pre (i:=L.num (P x)-1) (by omega)
    rw [← hy,rise_iff] at hu
    have eq : y = x := P.injective (L.inj (by omega))
    subst y
    omega
  intro i hi lo
  obtain ⟨y,rfl⟩ := L.pre (hi.trans (L.small x))
  rw [rise_iff]
  by_contra ne
  have lower : L.num (P y) ≤ L.num y := by have := ord y; omega
  exact (ordered_lower P L ord y x lower hi).not_ge lo

def skipBits (n i : ℕ) := Nat.xor (allBits (width n)) (column n i)

def cornerSlots (n : ℕ) : Matrix := fun i j =>
  let r := Nat.sub n 1
  let f := allBits (width r)
  bif Nat.beq j i.succ then column r i
  else bif Nat.ble j i then
    Nat.land (skipBits r i)
      (Nat.land (bif Nat.beq j 0 then f else skipBits r (Nat.sub j 1))
        (every f i (fun a => bif Nat.ble j a then column r a else f)))
  else 0

lemma bit_off {u i : ℕ} (hu : u < 2^n) :
    Hit (skipBits n i) u ↔ ¬Hit u i := by
  have h : u < width n := by rw [width_eq]; exact hu
  rw [skipBits,hit_neg h,hit_column,and_iff_right hu]
  rfl

lemma corner_jump {u i j : ℕ} (hu : u < 2^(n-1)) :
    Hit (cornerSlots n i j) u ↔ Jump u i j := by
  have full : Hit (allBits (width (n-1))) u := hit_all.mpr (by rw [width_eq]; exact hu)
  simp only [cornerSlots,Nat.sub_eq,cond_eq_ite,Nat.succ_eq_add_one,Nat.beq_eq,Nat.ble_eq]
  by_cases e : j = i+1
  · rw [if_pos e,hit_column,and_iff_right hu]
    simp only [Jump,e,not_le_of_gt (Nat.lt_succ_self i),false_and,or_false,true_and]
    rfl
  rw [if_neg e]
  by_cases h : j ≤ i
  · rw [if_pos h,hit_and,bit_off hu,hit_and,hit_every,and_iff_right full]
    have he : Hit (if j = 0 then allBits (width (n-1)) else skipBits (n-1) (j-1)) u ↔
        j = 0 ∨ ¬Hit u (j-1) := by
      split_ifs with l
      · simp only [full,l,true_or]
      rw [bit_off hu,or_iff_right l]
    rw [he]
    simp only [Jump,e,h,false_and,false_or,true_and]
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'
    intro a
    apply forall_congr'
    intro _
    by_cases l : j ≤ a
    · rw [if_pos l,hit_column,and_iff_right hu,imp_iff_right l]
      rfl
    rw [if_neg l]
    exact iff_of_true full (fun v => (l v).elim)
  simp only [if_false,hit_zero,Jump,e,h,false_and,or_self]

lemma corners {P : Equiv.Perm α} (ord : Ordered P L) (x y : α) :
    Hit (cornerSlots n (L.num x) (L.num y)) (steps P L) ↔ P x = y := by
  rw [corner_jump (step_lt P L)]
  exact ⟨fun u => L.inj (jump_unique (jump_index ord x) u),fun e => e ▸ jump_index ord x⟩

lemma triple_weight [Fintype α] (v : B.Admissible) (p : α) :
    B.weight p + B.weight (B.corner p) + B.weight (B.corner (B.corner p)) ≤ 4 := by
  have h (x : α) (l : B.Link (B.corner p) x) :
      B.weight x = B.weight (B.corner (B.corner p)) := by
    rcases l with rfl|rfl
    · rfl
    exact v.sameWeight _
  rcases (v.base p).2 with ⟨x,l,_,e⟩|⟨x,_,l,_,_,e⟩
  · rw [h x l] at e
    exact e.le
  rw [h x l] at e
  omega

def forbidden (n w : ℕ) :=
  let E := cornerSlots n
  anyOf n fun i => bif w.testBit i then 0 else
    anyOf n fun j =>
      Nat.land (cell E i j)
        (bif w.testBit j then
          anyOf n (fun k => bif w.testBit k then 0 else cell E j k)
        else allBits (width (Nat.sub n 1)))

def admissibleCorners (n w : ℕ) :=
  Nat.xor (allBits (width (Nat.sub n 1))) (forbidden n w)

lemma colors_straight [Fintype α] (v : B.Admissible) (L : Index α n) {x : α}
    (h : ¬(colors B L).testBit (L.num x) = true) : B.weight x = 2 := by
  have := v.sectors x
  rw [colors_num] at h
  omega

lemma safe_mask [Fintype α] (v : B.Admissible) (ord : Ordered B.corner L) :
    Hit (admissibleCorners n (colors B L)) (steps B.corner L) := by
  rw [admissibleCorners,Nat.sub_eq,
    hit_neg (show steps B.corner L < width (n-1) by rw [width_eq]; exact step_lt _ _)]
  intro bad
  rw [forbidden,L.anyAt] at bad
  obtain ⟨x,h⟩ := bad
  have w := triple_weight v x
  by_cases e : (colors B L).testBit (L.num x) = true
  · rw [e,Bool.cond_true] at h
    exact hit_zero h
  have a := colors_straight v L e
  rw [cond_eq_ite,if_neg e,L.anyAt] at h
  obtain ⟨y,g⟩ := h
  rw [hit_and,cell_eq,corners ord] at g
  obtain ⟨rfl,r⟩ := g
  have c := (v.sectors (B.corner (B.corner x))).1
  have b := (v.sectors (B.corner x)).1
  by_cases m : (colors B L).testBit (L.num (B.corner x)) = true
  · rw [m,Bool.cond_true,L.anyAt] at r
    obtain ⟨z,rz⟩ := r
    by_cases f : (colors B L).testBit (L.num z) = true
    · rw [f,Bool.cond_true] at rz
      exact hit_zero rz
    rw [cond_eq_ite,if_neg f,cell_eq,corners ord] at rz
    have h₂ := colors_straight v L f
    rw [← rz] at h₂
    omega
  have h₂ := colors_straight v L m
  omega

def Known (n : ℕ) (names : List ℕ) := ∀ m ∈ names, Shape n m

def identifies (n w p : ℕ) :=
  Bool.and (permutes n p) (holds n fun i => Nat.beq (mass (digit p i)) (bif w.testBit i then 1 else 2))

def aligned (n m p : ℕ) : ℕ :=
  every (allBits (width (Nat.sub n 1))) n fun i =>
    anyOf n fun j =>
      bif Nat.beq (digit m (digit p i)) (digit p j) then cell (cornerSlots n) i j else 0

def labelMask (n w : ℕ) (names : List ℕ) (a : ℕ × ℕ) :=
  bif Bool.and (names.contains a.1) (identifies n w a.2) then aligned n a.1 a.2 else 0

lemma shape_of_labels [Fintype α] (v : B.Admissible) {names : List ℕ} (h : Known n names)
    (ord : Ordered B.corner L) {a : ℕ × ℕ}
    (ok : Hit (labelMask n (colors B L) names a) (steps B.corner L)) : Done B := by
  obtain ⟨u,c⟩ := hit_guard.mp ok
  obtain ⟨member,eq⟩ := (Bool.and_eq_true _ _).mp u
  obtain ⟨p,g⟩ := (Bool.and_eq_true _ _).mp eq
  obtain ⟨K,e⟩ := reindex L p
  apply h a.1 (List.contains_iff_mem.mp member) (L:=K) v
  constructor
  · intro x
    rw [e]
    have s := (L.through _).mp g x
    rw [Nat.beq_eq] at s
    rw [s,cond_eq_ite]
    split_ifs with y
    · exact ((colors_num B L x).mp y).symm
    exact (colors_straight v L y).symm
  intro x
  rw [e,e]
  have t := (hit_every.mp c).2 _ (L.small x)
  obtain ⟨y,t⟩ := (L.anyAt _ _).mp t
  rw [hit_guard,Nat.beq_eq,cell_eq,corners ord] at t
  rw [t.2,t.1]

def rowCover (n : ℕ) (names : List ℕ) (a : ℕ × List (ℕ × ℕ)) :=
  bif coverTest (admissibleCorners n a.1) (bag (labelMask n a.1 names) a.2)
    then flag a.1 else 0

def complete (n : ℕ) (names : List ℕ) (rows : List (ℕ × List (ℕ × ℕ))) :=
  coverTest (layer n 8) (bag (rowCover n names) rows)

def Solved (n : ℕ) : Prop :=
  ∀ {α : Type} [Fintype α] (B : Diagram α), B.Admissible → Fintype.card α = n → Done B

theorem solve_size {names : List ℕ} {rows : List (ℕ × List (ℕ × ℕ))}
    (h : Known n names) (ok : complete n names rows = true) : Solved n := by
  intro α inst B v count
  have sz := v.size
  obtain ⟨L,ord⟩ := ordered_index B.corner count (by omega)
  obtain ⟨⟨w,items⟩,_,u⟩ := hit_bag.mp (covered ok (colors_hit v L))
  rw [rowCover,hit_guard,hit_flag] at u
  dsimp only at u
  obtain ⟨p,rfl⟩ := u
  obtain ⟨a,_,q⟩ := hit_bag.mp (covered p (safe_mask v ord))
  exact shape_of_labels v h ord q

theorem finite_classification (s₈ : Solved 8) (s₉ : Solved 9) (s₁₀ : Solved 10)
    (s₁₁ : Solved 11) (s₁₂ : Solved 12) : OMA.R_mse_100293_c2_R2.H1 := by
  apply finite_step
  intro α inst B v
  have h := v.size
  rcases show Fintype.card α = 8 ∨ Fintype.card α = 9 ∨ Fintype.card α = 10 ∨
      Fintype.card α = 11 ∨ Fintype.card α = 12 by omega with e|e|e|e|e
  · exact s₈ B v e
  · exact s₉ B v e
  · exact s₁₀ B v e
  · exact s₁₁ B v e
  exact s₁₂ B v e

lemma no_names : Known n [] := by
  intro m e
  simp only [List.not_mem_nil] at e

lemma add_name {ns : List ℕ} (p : Shape n m) (q : Known n ns) : Known n (m::ns) := by
  intro j e
  rcases List.mem_cons.mp e with h|h
  · exact h.symm ▸ p
  exact q j h

/-!
## Certificates

An n-digit hexadecimal word is a table of n indices, with index zero in
the least significant digit. Assignment masks on the n indices have one bit
per index. The families are grouped by the corner permutation.

For each graph theorem the entries list a swap representative, possible
two-sheet switches, single-sheet witnesses (color, switches), invariant
subsets with a missed vertex, and exceptional seam involutions. These
are followed by the pairs (swap word, relabeling) represented by that row.
The size theorems use rows (convex mask, list of (corner, relabeling)).
Nothing requires each candidate in these lists to be realized in a tiling.
-/

/-! ### 8 ports -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_0 : Shape 8 0x76543210 :=
  classified (r:=0) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_1 : Shape 8 0x67543210 :=
  classified (r:=0) (cs:=
    [⟨⟨0x54763210,[240],[(192,0),(193,0),(194,0),(195,0),(196,0),(197,0),(198,0),(199,0),(200,0),(201,0),(202,0),(203,0),(204,0),(205,0),(206,0),(207,0),(48,0),(49,0),(50,0),(51,0),(52,0),(53,0),(54,0),(55,0),(56,0),(57,0),(58,0),(59,0),(60,0),(61,0),(62,0),(63,0)],[],[]⟩,
       [(0x01543267,0x76012345),(0x02543617,0x76012435),(0x03546217,0x76014235),(0x04563217,0x76041235),
        (0x05643217,0x76401235),(0x10543276,0x67012345),(0x12543670,0x76012453),(0x13546270,0x76014253),
        (0x14563270,0x76041253),(0x15643270,0x76401253),(0x20543716,0x67012435),(0x21543760,0x67012453),
        (0x23546710,0x76014523),(0x24563710,0x76041523),(0x25643710,0x76401523),(0x30547216,0x67014235),
        (0x31547260,0x67014253),(0x32547610,0x67014523),(0x34567210,0x76045123),(0x35647210,0x76405123),
        (0x40573216,0x67041235),(0x41573260,0x67041253),(0x42573610,0x67041523),(0x43576210,0x67045123),
        (0x45673210,0x76450123),(0x50743216,0x67401235),(0x51743260,0x67401253),(0x52743610,0x67401523),
        (0x53746210,0x67405123),(0x54763210,0x67450123)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_2 : Shape 8 0x57643210 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[192],[(144,192),(145,192),(146,192),(147,192),(148,192),(149,192),(150,192),(151,192),(152,192),(153,192),(154,192),(155,192),(156,192),(157,192),(158,192),(159,192),(96,192),(97,192),(98,192),(99,192),(100,192),(101,192),(102,192),(103,192),(104,192),(105,192),(106,192),(107,192),(108,192),(109,192),(110,192),(111,192)],[],[]⟩,
       [(0x05643217,0x57601234),(0x15643270,0x57601243),(0x25643710,0x57601423),(0x35647210,0x57604123),
        (0x45673210,0x57640123),(0x50743216,0x65701234),(0x51743260,0x65701243),(0x52743610,0x65701423),
        (0x53746210,0x65704123),(0x54763210,0x65740123),(0x67043215,0x76501234),(0x67143250,0x76501243),
        (0x67243510,0x76501423),(0x67345210,0x76504123),(0x67453210,0x76540123)]⟩,
     ⟨⟨0x74365210,[80],[(24,0),(25,0),(26,0),(27,0),(28,0),(29,0),(30,0),(31,0)],[],[]⟩,
       [(0x01543267,0x65701234),(0x02543617,0x65701324),(0x03546217,0x65703124),(0x04563217,0x65730124),
        (0x06143257,0x57601243),(0x06243517,0x57601423),(0x06345217,0x57604123),(0x06453217,0x57640123),
        (0x10543276,0x65701243),(0x12543670,0x65701342),(0x13546270,0x65703142),(0x14563270,0x65730142),
        (0x16043275,0x57601234),(0x16243570,0x57601432),(0x16345270,0x57604132),(0x16453270,0x57640132),
        (0x20543716,0x65701423),(0x21543760,0x65701432),(0x23546710,0x65703412),(0x24563710,0x65730412),
        (0x26043715,0x57601324),(0x26143750,0x57601342),(0x26345710,0x57604312),(0x26453710,0x57640312),
        (0x30547216,0x65704123),(0x31547260,0x65704132),(0x32547610,0x65704312),(0x34567210,0x65734012),
        (0x36047215,0x57603124),(0x36147250,0x57603142),(0x36247510,0x57603412),(0x36457210,0x57643012),
        (0x40573216,0x65740123),(0x41573260,0x65740132),(0x42573610,0x65740312),(0x43576210,0x65743012),
        (0x46073215,0x57630124),(0x46173250,0x57630142),(0x46273510,0x57630412),(0x46375210,0x57634012),
        (0x70143256,0x76501234),(0x70243516,0x76501324),(0x70345216,0x76503124),(0x70453216,0x76530124),
        (0x71043265,0x76501243),(0x71243560,0x76501342),(0x71345260,0x76503142),(0x71453260,0x76530142),
        (0x72043615,0x76501423),(0x72143650,0x76501432),(0x72345610,0x76503412),(0x72453610,0x76530412),
        (0x73046215,0x76504123),(0x73146250,0x76504132),(0x73246510,0x76504312),(0x73456210,0x76534012),
        (0x74063215,0x76540123),(0x74163250,0x76540132),(0x74263510,0x76540312),(0x74365210,0x76543012)]⟩,
     ⟨⟨0x43276510,[144],[(28,0),(29,0),(30,0),(31,0)],[],[]⟩,
       [(0x01243567,0x76501234),(0x01345267,0x76502134),(0x01453267,0x76520134),(0x02143657,0x76501324),
        (0x02345617,0x76502314),(0x02453617,0x76520314),(0x03146257,0x76503124),(0x03246517,0x76503214),
        (0x03456217,0x76523014),(0x04163257,0x76530124),(0x04263517,0x76530214),(0x04365217,0x76532014),
        (0x10243576,0x57601324),(0x10345276,0x57603124),(0x10453276,0x57630124),(0x12043675,0x65701234),
        (0x12345670,0x76502341),(0x12453670,0x76520341),(0x13046275,0x65702134),(0x13246570,0x76503241),
        (0x13456270,0x76523041),(0x14063275,0x65720134),(0x14263570,0x76530241),(0x14365270,0x76532041),
        (0x20143756,0x57601234),(0x20345716,0x57603214),(0x20453716,0x57630214),(0x21043765,0x65701324),
        (0x21345760,0x57603241),(0x21453760,0x57630241),(0x23046715,0x65702314),(0x23146750,0x65702341),
        (0x23456710,0x76523401),(0x24063715,0x65720314),(0x24163750,0x65720341),(0x24365710,0x76532401),
        (0x30147256,0x57602134),(0x30247516,0x57602314),(0x30457216,0x57632014),(0x31047265,0x65703124),
        (0x31247560,0x57602341),(0x31457260,0x57632041),(0x32047615,0x65703214),(0x32147650,0x65703241),
        (0x32457610,0x57632401),(0x34067215,0x65723014),(0x34167250,0x65723041),(0x34267510,0x65723401),
        (0x40173256,0x57620134),(0x40273516,0x57620314),(0x40375216,0x57623014),(0x41073265,0x65730124),
        (0x41273560,0x57620341),(0x41375260,0x57623041),(0x42073615,0x65730214),(0x42173650,0x65730241),
        (0x42375610,0x57623401),(0x43076215,0x65732014),(0x43176250,0x65732041),(0x43276510,0x65732401)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_3 : Shape 8 0x67453210 :=
  classified (r:=0) (cs:=
    [⟨⟨0x75634210,[0, 96],[],[],[]⟩,
       [(0x04563217,0x45760123),(0x05643217,0x45670123),(0x14563270,0x45760132),(0x15643270,0x45670132),
        (0x24563710,0x45760312),(0x25643710,0x45670312),(0x34567210,0x45763012),(0x35647210,0x45673012),
        (0x40573216,0x54760123),(0x41573260,0x54760132),(0x42573610,0x54760312),(0x43576210,0x54763012),
        (0x46073215,0x67450123),(0x46173250,0x67450132),(0x46273510,0x67450312),(0x46375210,0x67453012),
        (0x50743216,0x54670123),(0x51743260,0x54670132),(0x52743610,0x54670312),(0x53746210,0x54673012),
        (0x56703214,0x67540123),(0x56713240,0x67540132),(0x56723410,0x67540312),(0x56734210,0x67543012),
        (0x74063215,0x76450123),(0x74163250,0x76450132),(0x74263510,0x76450312),(0x74365210,0x76453012),
        (0x75603214,0x76540123),(0x75613240,0x76540132),(0x75623410,0x76540312),(0x75634210,0x76543012)]⟩,
     ⟨⟨0x76325410,[60],[(48,0),(49,0),(50,0),(51,0),(12,0),(13,0),(14,0),(15,0),(240,0),(241,0),(242,0),(243,0),(204,0),(205,0),(206,0),(207,0)],[],[]⟩,
       [(0x01543267,0x54670123),(0x02543617,0x54670213),(0x03546217,0x54672013),(0x10543276,0x45670123),
        (0x12543670,0x54670231),(0x13546270,0x54672031),(0x20543716,0x45670213),(0x21543760,0x45670231),
        (0x23546710,0x54672301),(0x30547216,0x45672013),(0x31547260,0x45672031),(0x32547610,0x45672301),
        (0x76013245,0x67540123),(0x76023415,0x67540213),(0x76034215,0x67542013),(0x76103254,0x67450123),
        (0x76123450,0x67540231),(0x76134250,0x67542031),(0x76203514,0x67450213),(0x76213540,0x67450231),
        (0x76234510,0x67542301),(0x76305214,0x67452013),(0x76315240,0x67452031),(0x76325410,0x67452301)]⟩,
     ⟨⟨0x73526410,[0],[(12,0),(13,0),(14,0),(15,0),(56,0),(57,0),(58,0),(59,0),(196,0),(197,0),(198,0),(199,0),(240,0),(241,0),(242,0),(243,0)],[],[]⟩,
       [(0x06143257,0x67450123),(0x06243517,0x67450213),(0x06345217,0x67452013),(0x06513247,0x67540123),
        (0x06523417,0x67540213),(0x06534217,0x67542013),(0x16043275,0x45670123),(0x16243570,0x67450231),
        (0x16345270,0x67452031),(0x16503274,0x45760123),(0x16523470,0x67540231),(0x16534270,0x67542031),
        (0x26043715,0x45670213),(0x26143750,0x45670231),(0x26345710,0x67452301),(0x26503714,0x45760213),
        (0x26513740,0x45760231),(0x26534710,0x67542301),(0x36047215,0x45672013),(0x36147250,0x45672031),
        (0x36247510,0x45672301),(0x36507214,0x45762013),(0x36517240,0x45762031),(0x36527410,0x45762301),
        (0x70143256,0x76450123),(0x70243516,0x76450213),(0x70345216,0x76452013),(0x70513246,0x76540123),
        (0x70523416,0x76540213),(0x70534216,0x76542013),(0x71043265,0x54670123),(0x71243560,0x76450231),
        (0x71345260,0x76452031),(0x71503264,0x54760123),(0x71523460,0x76540231),(0x71534260,0x76542031),
        (0x72043615,0x54670213),(0x72143650,0x54670231),(0x72345610,0x76452301),(0x72503614,0x54760213),
        (0x72513640,0x54760231),(0x72534610,0x76542301),(0x73046215,0x54672013),(0x73146250,0x54672031),
        (0x73246510,0x54672301),(0x73506214,0x54762013),(0x73516240,0x54762031),(0x73526410,0x54762301)]⟩,
     ⟨⟨0x53726410,[0, 160],[],[],[]⟩,
       [(0x04163257,0x67450123),(0x04263517,0x67450213),(0x04365217,0x67452013),(0x05613247,0x67540123),
        (0x05623417,0x67540213),(0x05634217,0x67542013),(0x14063275,0x45670123),(0x14263570,0x67450231),
        (0x14365270,0x67452031),(0x15603274,0x45760123),(0x15623470,0x67540231),(0x15634270,0x67542031),
        (0x24063715,0x45670213),(0x24163750,0x45670231),(0x24365710,0x67452301),(0x25603714,0x45760213),
        (0x25613740,0x45760231),(0x25634710,0x67542301),(0x34067215,0x45672013),(0x34167250,0x45672031),
        (0x34267510,0x45672301),(0x35607214,0x45762013),(0x35617240,0x45762031),(0x35627410,0x45762301),
        (0x40173256,0x76450123),(0x40273516,0x76450213),(0x40375216,0x76452013),(0x41073265,0x54670123),
        (0x41273560,0x76450231),(0x41375260,0x76452031),(0x42073615,0x54670213),(0x42173650,0x54670231),
        (0x42375610,0x76452301),(0x43076215,0x54672013),(0x43176250,0x54672031),(0x43276510,0x54672301),
        (0x50713246,0x76540123),(0x50723416,0x76540213),(0x50734216,0x76542013),(0x51703264,0x54760123),
        (0x51723460,0x76540231),(0x51734260,0x76542031),(0x52703614,0x54760213),(0x52713640,0x54760231),
        (0x52734610,0x76542301),(0x53706214,0x54762013),(0x53716240,0x54762031),(0x53726410,0x54762301)]⟩,
     ⟨⟨0x73216540,[54],[(56,0),(57,0),(14,0),(15,0),(240,0),(241,0),(198,0),(199,0)],[],[]⟩,
       [(0x01243567,0x54670312),(0x01345267,0x54673012),(0x01523467,0x54760312),(0x01534267,0x54763012),
        (0x02143657,0x54670132),(0x02345617,0x54673102),(0x02513647,0x54760132),(0x02534617,0x54763102),
        (0x03146257,0x54671032),(0x03246517,0x54671302),(0x03516247,0x54761032),(0x03526417,0x54761302),
        (0x06123457,0x67540123),(0x06134257,0x67541023),(0x06213547,0x67450123),(0x06234517,0x67541203),
        (0x06315247,0x67451023),(0x06325417,0x67451203),(0x10243576,0x45670312),(0x10345276,0x45673012),
        (0x10523476,0x45760312),(0x10534276,0x45763012),(0x12043675,0x54670123),(0x12345670,0x54673120),
        (0x12503674,0x54760123),(0x12534670,0x54763120),(0x13046275,0x54671023),(0x13246570,0x54671320),
        (0x13506274,0x54761023),(0x13526470,0x54761320),(0x16023475,0x67540132),(0x16034275,0x67541032),
        (0x16203574,0x67450132),(0x16234570,0x67541230),(0x16305274,0x67451032),(0x16325470,0x67451230),
        (0x20143756,0x45670132),(0x20345716,0x45673102),(0x20513746,0x45760132),(0x20534716,0x45763102),
        (0x21043765,0x45670123),(0x21345760,0x45673120),(0x21503764,0x45760123),(0x21534760,0x45763120),
        (0x23046715,0x54671203),(0x23146750,0x54671230),(0x23506714,0x54761203),(0x23516740,0x54761230),
        (0x26013745,0x67540312),(0x26034715,0x67541302),(0x26103754,0x67450312),(0x26134750,0x67541320),
        (0x26305714,0x67451302),(0x26315740,0x67451320),(0x30147256,0x45671032),(0x30247516,0x45671302),
        (0x30517246,0x45761032),(0x30527416,0x45761302),(0x31047265,0x45671023),(0x31247560,0x45671320),
        (0x31507264,0x45761023),(0x31527460,0x45761320),(0x32047615,0x45671203),(0x32147650,0x45671230),
        (0x32507614,0x45761203),(0x32517640,0x45761230),(0x36017245,0x67543012),(0x36027415,0x67543102),
        (0x36107254,0x67453012),(0x36127450,0x67543120),(0x36207514,0x67453102),(0x36217540,0x67453120),
        (0x70123456,0x76540123),(0x70134256,0x76541023),(0x70213546,0x76450123),(0x70234516,0x76541203),
        (0x70315246,0x76451023),(0x70325416,0x76451203),(0x71023465,0x76540132),(0x71034265,0x76541032),
        (0x71203564,0x76450132),(0x71234560,0x76541230),(0x71305264,0x76451032),(0x71325460,0x76451230),
        (0x72013645,0x76540312),(0x72034615,0x76541302),(0x72103654,0x76450312),(0x72134650,0x76541320),
        (0x72305614,0x76451302),(0x72315640,0x76451320),(0x73016245,0x76543012),(0x73026415,0x76543102),
        (0x73106254,0x76453012),(0x73126450,0x76543120),(0x73206514,0x76453102),(0x73216540,0x76453120)]⟩,
     ⟨⟨0x32107654,[255],[(240,0),(195,0),(60,0),(15,0)],[],[]⟩,
       [(0x01234567,0x76540123),(0x01325467,0x76450123),(0x02134657,0x76540213),(0x02315647,0x76450213),
        (0x03126457,0x76542013),(0x03216547,0x76452013),(0x10234576,0x67540123),(0x10325476,0x67450123),
        (0x12034675,0x54762013),(0x12305674,0x54672013),(0x13026475,0x54760213),(0x13206574,0x54670213),
        (0x20134756,0x67540213),(0x20315746,0x67450213),(0x21034765,0x45762013),(0x21305764,0x45672013),
        (0x23016745,0x54760123),(0x23106754,0x54670123),(0x30127456,0x67542013),(0x30217546,0x67452013),
        (0x31027465,0x45760213),(0x31207564,0x45670213),(0x32017645,0x45760123),(0x32107654,0x45670123)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_4 : Shape 8 0x47653210 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[240],[(160,240),(161,240),(162,240),(163,240),(164,240),(165,240),(166,240),(167,240),(168,240),(169,240),(170,240),(171,240),(172,240),(173,240),(174,240),(175,240),(80,240),(81,240),(82,240),(83,240),(84,240),(85,240),(86,240),(87,240),(88,240),(89,240),(90,240),(91,240),(92,240),(93,240),(94,240),(95,240)],[],[]⟩,
       [(0x45673210,0x65470123),(0x67453210,0x54760123)]⟩,
     ⟨⟨0x67534210,[216],[(136,192),(137,192),(138,192),(139,192),(140,192),(141,192),(142,192),(143,192)],[],[]⟩,
       [(0x05643217,0x47650123),(0x15643270,0x47650132),(0x25643710,0x47650312),(0x35647210,0x47653012),
        (0x46073215,0x65470123),(0x46173250,0x65470132),(0x46273510,0x65470312),(0x46375210,0x65473012),
        (0x67503214,0x76540123),(0x67513240,0x76540132),(0x67523410,0x76540312),(0x67534210,0x76543012),
        (0x70453216,0x54760123),(0x71453260,0x54760132),(0x72453610,0x54760312),(0x73456210,0x54763012)]⟩,
     ⟨⟨0x75634210,[120],[(72,96),(73,96),(74,96),(75,96),(76,96),(77,96),(78,96),(79,96)],[],[]⟩,
       [(0x06453217,0x47650123),(0x16453270,0x47650132),(0x26453710,0x47650312),(0x36457210,0x47653012),
        (0x40573216,0x54760123),(0x41573260,0x54760132),(0x42573610,0x54760312),(0x43576210,0x54763012),
        (0x67043215,0x65470123),(0x67143250,0x65470132),(0x67243510,0x65470312),(0x67345210,0x65473012),
        (0x75603214,0x76540123),(0x75613240,0x76540132),(0x75623410,0x76540312),(0x75634210,0x76543012)]⟩,
     ⟨⟨0x56734210,[0, 160],[],[],[]⟩,
       [(0x04563217,0x47650123),(0x14563270,0x47650132),(0x24563710,0x47650312),(0x34567210,0x47653012),
        (0x50743216,0x54760123),(0x51743260,0x54760132),(0x52743610,0x54760312),(0x53746210,0x54763012),
        (0x56703214,0x76540123),(0x56713240,0x76540132),(0x56723410,0x76540312),(0x56734210,0x76543012),
        (0x74063215,0x65470123),(0x74163250,0x65470132),(0x74263510,0x65470312),(0x74365210,0x65473012)]⟩,
     ⟨⟨0x67325410,[232],[(140,192),(141,192),(142,192),(143,192)],[],[]⟩,
       [(0x01453267,0x54760123),(0x02453617,0x54760213),(0x03456217,0x54762013),(0x05613247,0x47650132),
        (0x05623417,0x47650312),(0x05634217,0x47653012),(0x10453276,0x54760132),(0x12453670,0x54760231),
        (0x13456270,0x54762031),(0x15603274,0x47650123),(0x15623470,0x47650321),(0x15634270,0x47653021),
        (0x20453716,0x54760312),(0x21453760,0x54760321),(0x23456710,0x54762301),(0x25603714,0x47650213),
        (0x25613740,0x47650231),(0x25634710,0x47653201),(0x30457216,0x54763012),(0x31457260,0x54763021),
        (0x32457610,0x54763201),(0x35607214,0x47652013),(0x35617240,0x47652031),(0x35627410,0x47652301),
        (0x40173256,0x65470123),(0x40273516,0x65470213),(0x40375216,0x65472013),(0x41073265,0x65470132),
        (0x41273560,0x65470231),(0x41375260,0x65472031),(0x42073615,0x65470312),(0x42173650,0x65470321),
        (0x42375610,0x65472301),(0x43076215,0x65473012),(0x43176250,0x65473021),(0x43276510,0x65473201),
        (0x67013245,0x76540123),(0x67023415,0x76540213),(0x67034215,0x76542013),(0x67103254,0x76540132),
        (0x67123450,0x76540231),(0x67134250,0x76542031),(0x67203514,0x76540312),(0x67213540,0x76540321),
        (0x67234510,0x76542301),(0x67305214,0x76543012),(0x67315240,0x76543021),(0x67325410,0x76543201)]⟩,
     ⟨⟨0x53726410,[0, 160],[],[],[]⟩,
       [(0x04163257,0x65470123),(0x04263517,0x65470213),(0x04365217,0x65472013),(0x14063275,0x47650123),
        (0x14263570,0x65470231),(0x14365270,0x65472031),(0x24063715,0x47650213),(0x24163750,0x47650231),
        (0x24365710,0x65472301),(0x34067215,0x47652013),(0x34167250,0x47652031),(0x34267510,0x47652301),
        (0x50713246,0x76540123),(0x50723416,0x76540213),(0x50734216,0x76542013),(0x51703264,0x54760123),
        (0x51723460,0x76540231),(0x51734260,0x76542031),(0x52703614,0x54760213),(0x52713640,0x54760231),
        (0x52734610,0x76542301),(0x53706214,0x54762013),(0x53716240,0x54762031),(0x53726410,0x54762301)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_5 : Shape 8 0x57634210 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[192, 240],[],[],[]⟩,
       [(0x35647210,0x57634012),(0x45673210,0x57643012),(0x53746210,0x65734012),(0x54763210,0x65743012),
        (0x67345210,0x76534012),(0x67453210,0x76543012)]⟩,
     ⟨⟨0x67542310,[192],[(132,192),(133,192),(134,192),(135,192),(152,192),(153,192),(154,192),(155,192),(100,192),(101,192),(102,192),(103,192),(120,192),(121,192),(122,192),(123,192)],[],[]⟩,
       [(0x56703214,0x65734012),(0x56713240,0x65734021),(0x56723410,0x65734201),(0x56740213,0x65743012),
        (0x56741230,0x65743021),(0x56742310,0x65743201),(0x67503214,0x76534012),(0x67513240,0x76534021),
        (0x67523410,0x76534201),(0x67540213,0x76543012),(0x67541230,0x76543021),(0x67542310,0x76543201),
        (0x75603214,0x57634012),(0x75613240,0x57634021),(0x75623410,0x57634201),(0x75640213,0x57643012),
        (0x75641230,0x57643021),(0x75642310,0x57643201)]⟩,
     ⟨⟨0x67452310,[192, 240],[],[],[]⟩,
       [(0x35607214,0x57634012),(0x35617240,0x57634021),(0x35627410,0x57634201),(0x45670213,0x57643012),
        (0x45671230,0x57643021),(0x45672310,0x57643201),(0x53706214,0x65734012),(0x53716240,0x65734021),
        (0x53726410,0x65734201),(0x54760213,0x65743012),(0x54761230,0x65743021),(0x54762310,0x65743201),
        (0x67305214,0x76534012),(0x67315240,0x76534021),(0x67325410,0x76534201),(0x67450213,0x76543012),
        (0x67451230,0x76543021),(0x67452310,0x76543201)]⟩,
     ⟨⟨0x67243510,[192],[(132,192),(133,192),(134,192),(135,192),(156,192),(157,192),(158,192),(159,192),(96,192),(97,192),(98,192),(99,192),(120,192),(121,192),(122,192),(123,192)],[],[]⟩,
       [(0x05643217,0x57634012),(0x15643270,0x57634021),(0x25643710,0x57634201),(0x50743216,0x65734012),
        (0x51743260,0x65734021),(0x52743610,0x65734201),(0x67043215,0x76534012),(0x67143250,0x76534021),
        (0x67243510,0x76534201)]⟩,
     ⟨⟨0x67521430,[222],[(152,192),(153,192),(134,192),(135,192),(120,192),(121,192),(102,192),(103,192)],[],[]⟩,
       [(0x56701234,0x65743012),(0x56702314,0x65743102),(0x56710243,0x65734012),(0x56712340,0x65743120),
        (0x56720413,0x65734102),(0x56721430,0x65734120),(0x67501234,0x76543012),(0x67502314,0x76543102),
        (0x67510243,0x76534012),(0x67512340,0x76543120),(0x67520413,0x76534102),(0x67521430,0x76534120),
        (0x75601234,0x57643012),(0x75602314,0x57643102),(0x75610243,0x57634012),(0x75612340,0x57643120),
        (0x75620413,0x57634102),(0x75621430,0x57634120)]⟩,
     ⟨⟨0x67241530,[192],[(134,192),(135,192),(156,192),(157,192),(98,192),(99,192),(120,192),(121,192)],[],[]⟩,
       [(0x05613247,0x57634012),(0x05623417,0x57634102),(0x05641237,0x57643012),(0x05642317,0x57643102),
        (0x15603274,0x57634021),(0x15623470,0x57634120),(0x15640273,0x57643021),(0x15642370,0x57643120),
        (0x25603714,0x57634201),(0x25613740,0x57634210),(0x25640713,0x57643201),(0x25641730,0x57643210),
        (0x50713246,0x65734012),(0x50723416,0x65734102),(0x50741236,0x65743012),(0x50742316,0x65743102),
        (0x51703264,0x65734021),(0x51723460,0x65734120),(0x51740263,0x65743021),(0x51742360,0x65743120),
        (0x52703614,0x65734201),(0x52713640,0x65734210),(0x52740613,0x65743201),(0x52741630,0x65743210),
        (0x67013245,0x76534012),(0x67023415,0x76534102),(0x67041235,0x76543012),(0x67042315,0x76543102),
        (0x67103254,0x76534021),(0x67123450,0x76534120),(0x67140253,0x76543021),(0x67142350,0x76543120),
        (0x67203514,0x76534201),(0x67213540,0x76534210),(0x67240513,0x76543201),(0x67241530,0x76543210)]⟩,
     ⟨⟨0x72143650,[68],[(6,0),(7,0),(30,0),(31,0)],[],[]⟩,
       [(0x01543267,0x65734012),(0x02543617,0x65734102),(0x06143257,0x57634021),(0x06243517,0x57634201),
        (0x10543276,0x65734021),(0x12543670,0x65734120),(0x16043275,0x57634012),(0x16243570,0x57634210),
        (0x20543716,0x65734201),(0x21543760,0x65734210),(0x26043715,0x57634102),(0x26143750,0x57634120),
        (0x70143256,0x76534012),(0x70243516,0x76534102),(0x71043265,0x76534021),(0x71243560,0x76534120),
        (0x72043615,0x76534201),(0x72143650,0x76534210)]⟩,
     ⟨⟨0x67210543,[219],[(156,192),(135,192),(120,192),(99,192)],[],[]⟩,
       [(0x05612347,0x57643012),(0x05621437,0x57634012),(0x15602374,0x57643021),(0x15620473,0x57634021),
        (0x25601734,0x57643201),(0x25610743,0x57634201),(0x50712346,0x65743012),(0x50721436,0x65734012),
        (0x51702364,0x65743021),(0x51720463,0x65734021),(0x52701634,0x65743201),(0x52710643,0x65734201),
        (0x67012345,0x76543012),(0x67021435,0x76534012),(0x67102354,0x76543021),(0x67120453,0x76534021),
        (0x67201534,0x76543201),(0x67210543,0x76534201)]⟩,
     ⟨⟨0x72140653,[68],[(7,0),(30,0)],[],[]⟩,
       [(0x01523467,0x65734012),(0x01542367,0x65743012),(0x02513647,0x65734102),(0x02541637,0x65743102),
        (0x06123457,0x57634021),(0x06142357,0x57643021),(0x06213547,0x57634201),(0x06241537,0x57643201),
        (0x10523476,0x65734021),(0x10542376,0x65743021),(0x12503674,0x65734120),(0x12540673,0x65743120),
        (0x16023475,0x57634012),(0x16042375,0x57643012),(0x16203574,0x57634210),(0x16240573,0x57643210),
        (0x20513746,0x65734201),(0x20541736,0x65743201),(0x21503764,0x65734210),(0x21540763,0x65743210),
        (0x26013745,0x57634102),(0x26041735,0x57643102),(0x26103754,0x57634120),(0x26140753,0x57643120),
        (0x70123456,0x76534012),(0x70142356,0x76543012),(0x70213546,0x76534102),(0x70241536,0x76543102),
        (0x71023465,0x76534021),(0x71042365,0x76543021),(0x71203564,0x76534120),(0x71240563,0x76543120),
        (0x72013645,0x76534201),(0x72041635,0x76543201),(0x72103654,0x76534210),(0x72140653,0x76543210)]⟩,
     ⟨⟨0x21043765,[132],[(7,0),(31,0)],[],[]⟩,
       [(0x01243567,0x76534012),(0x02143657,0x76534102),(0x10243576,0x57634102),(0x12043675,0x65734012),
        (0x20143756,0x57634012),(0x21043765,0x65734102)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_6 : Shape 8 0x37654210 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[192],[(160,240),(161,240),(162,240),(163,240),(164,240),(165,240),(166,240),(167,240)],[],[]⟩,
       [(0x35647210,0x65437012),(0x36457210,0x43765012),(0x67453210,0x76543012),(0x67534210,0x54376012),
        (0x75634210,0x37654012)]⟩,
     ⟨⟨0x45673210,[96, 240],[],[],[]⟩,
       [(0x34567210,0x54376012),(0x45673210,0x76543012),(0x56734210,0x43765012),(0x67345210,0x65437012),
        (0x73456210,0x37654012)]⟩,
     ⟨⟨0x67452310,[252],[(164,240),(165,240),(166,240),(167,240)],[],[]⟩,
       [(0x05634217,0x37654012),(0x15634270,0x37654021),(0x25634710,0x37654201),(0x30457216,0x43765012),
        (0x31457260,0x43765021),(0x32457610,0x43765201),(0x35607214,0x65437012),(0x35617240,0x65437021),
        (0x35627410,0x65437201),(0x67034215,0x54376012),(0x67134250,0x54376021),(0x67234510,0x54376201),
        (0x67450213,0x76543012),(0x67451230,0x76543021),(0x67452310,0x76543201)]⟩,
     ⟨⟨0x45672310,[96, 240],[],[],[]⟩,
       [(0x03456217,0x37654012),(0x13456270,0x37654021),(0x23456710,0x37654201),(0x34067215,0x54376012),
        (0x34167250,0x54376021),(0x34267510,0x54376201),(0x45670213,0x76543012),(0x45671230,0x76543021),
        (0x45672310,0x76543201),(0x50734216,0x43765012),(0x51734260,0x43765021),(0x52734610,0x43765201),
        (0x67305214,0x65437012),(0x67315240,0x65437021),(0x67325410,0x65437201)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_7 : Shape 8 0x67452310 :=
  classified (r:=0) (cs:=
    [⟨⟨0x75634210,[0, 96],[],[],[]⟩,
       [(0x24563710,0x54237601),(0x25643710,0x54327601),(0x26345710,0x67324501),(0x26534710,0x67234501),
        (0x34567210,0x54236701),(0x35647210,0x54326701),(0x36247510,0x32674501),(0x36527410,0x32764501),
        (0x42573610,0x45237601),(0x43576210,0x45236701),(0x46273510,0x32547601),(0x46375210,0x32546701),
        (0x52743610,0x45327601),(0x53746210,0x45326701),(0x56723410,0x32457601),(0x56734210,0x32456701),
        (0x72345610,0x76324501),(0x72534610,0x76234501),(0x73246510,0x23674501),(0x73526410,0x23764501),
        (0x74263510,0x23547601),(0x74365210,0x23546701),(0x75623410,0x23457601),(0x75634210,0x23456701)]⟩,
     ⟨⟨0x53726410,[0, 160],[],[],[]⟩,
       [(0x24365710,0x54326701),(0x25634710,0x54236701),(0x34267510,0x32546701),(0x35627410,0x32456701),
        (0x42375610,0x45326701),(0x43276510,0x23546701),(0x52734610,0x45236701),(0x53726410,0x23456701)]⟩,
     ⟨⟨0x75643120,[0, 96],[],[],[]⟩,
       [(0x06243517,0x23547601),(0x06345217,0x23546701),(0x06523417,0x23457601),(0x06534217,0x23456701),
        (0x16243570,0x23547610),(0x16345270,0x23546710),(0x16523470,0x23457610),(0x16534270,0x23456710),
        (0x26043715,0x54237601),(0x26143750,0x54237610),(0x26503714,0x54327601),(0x26513740,0x54327610),
        (0x36047215,0x54236701),(0x36147250,0x54236710),(0x36507214,0x54326701),(0x36517240,0x54326710),
        (0x46570213,0x54762301),(0x46571230,0x54762310),(0x46573012,0x54763201),(0x46573120,0x54763210),
        (0x56740213,0x54672301),(0x56741230,0x54672310),(0x56743012,0x54673201),(0x56743120,0x54673210),
        (0x70243516,0x32547601),(0x70345216,0x32546701),(0x70523416,0x32457601),(0x70534216,0x32456701),
        (0x71243560,0x32547610),(0x71345260,0x32546710),(0x71523460,0x32457610),(0x71534260,0x32456710),
        (0x72043615,0x45237601),(0x72143650,0x45237610),(0x72503614,0x45327601),(0x72513640,0x45327610),
        (0x73046215,0x45236701),(0x73146250,0x45236710),(0x73506214,0x45326701),(0x73516240,0x45326710),
        (0x74560213,0x45762301),(0x74561230,0x45762310),(0x74563012,0x45763201),(0x74563120,0x45763210),
        (0x75640213,0x45672301),(0x75641230,0x45672310),(0x75643012,0x45673201),(0x75643120,0x45673210)]⟩,
     ⟨⟨0x76534120,[0, 24],[],[],[]⟩,
       [(0x02543617,0x23675401),(0x03546217,0x23674501),(0x04563217,0x23546701),(0x05643217,0x23456701),
        (0x12543670,0x23675410),(0x13546270,0x23674510),(0x14563270,0x23546710),(0x15643270,0x23456710),
        (0x20543716,0x32675401),(0x21543760,0x32675410),(0x26540713,0x45672301),(0x26541730,0x45672310),
        (0x30547216,0x32674501),(0x31547260,0x32674510),(0x36547012,0x45673201),(0x36547120,0x45673210),
        (0x40573216,0x32546701),(0x41573260,0x32546710),(0x46073215,0x45236701),(0x46173250,0x45236710),
        (0x50743216,0x32456701),(0x51743260,0x32456710),(0x56703214,0x45326701),(0x56713240,0x45326710),
        (0x72540613,0x54672301),(0x72541630,0x54672310),(0x73546012,0x54673201),(0x73546120,0x54673210),
        (0x74063215,0x54236701),(0x74163250,0x54236710),(0x75603214,0x54326701),(0x75613240,0x54326710),
        (0x76023415,0x67235401),(0x76034215,0x67234501),(0x76123450,0x67235410),(0x76134250,0x67234510),
        (0x76203514,0x67325401),(0x76213540,0x67325410),(0x76240513,0x67452301),(0x76241530,0x67452310),
        (0x76305214,0x67324501),(0x76315240,0x67324510),(0x76345012,0x67453201),(0x76345120,0x67453210),
        (0x76520413,0x67542301),(0x76521430,0x67542310),(0x76534012,0x67543201),(0x76534120,0x67543210)]⟩,
     ⟨⟨0x75634120,[0, 96],[],[],[]⟩,
       [(0x02345617,0x23675401),(0x02534617,0x23765401),(0x03246517,0x23674501),(0x03526417,0x23764501),
        (0x04263517,0x23547601),(0x04365217,0x23546701),(0x05623417,0x23457601),(0x05634217,0x23456701),
        (0x12345670,0x23675410),(0x12534670,0x23765410),(0x13246570,0x23674510),(0x13526470,0x23764510),
        (0x14263570,0x23547610),(0x14365270,0x23546710),(0x15623470,0x23457610),(0x15634270,0x23456710),
        (0x20345716,0x32675401),(0x20534716,0x32765401),(0x21345760,0x32675410),(0x21534760,0x32765410),
        (0x24063715,0x54237601),(0x24163750,0x54237610),(0x24560713,0x45762301),(0x24561730,0x45762310),
        (0x25603714,0x54327601),(0x25613740,0x54327610),(0x25640713,0x45672301),(0x25641730,0x45672310),
        (0x26034715,0x67234501),(0x26134750,0x67234510),(0x26305714,0x67324501),(0x26315740,0x67324510),
        (0x30247516,0x32674501),(0x30527416,0x32764501),(0x31247560,0x32674510),(0x31527460,0x32764510),
        (0x34067215,0x54236701),(0x34167250,0x54236710),(0x34567012,0x45763201),(0x34567120,0x45763210),
        (0x35607214,0x54326701),(0x35617240,0x54326710),(0x35647012,0x45673201),(0x35647120,0x45673210),
        (0x36027415,0x67235401),(0x36127450,0x67235410),(0x36207514,0x67325401),(0x36217540,0x67325410),
        (0x40273516,0x32547601),(0x40375216,0x32546701),(0x41273560,0x32547610),(0x41375260,0x32546710),
        (0x42073615,0x45237601),(0x42173650,0x45237610),(0x42570613,0x54762301),(0x42571630,0x54762310),
        (0x43076215,0x45236701),(0x43176250,0x45236710),(0x43576012,0x54763201),(0x43576120,0x54763210),
        (0x46270513,0x67452301),(0x46271530,0x67452310),(0x46375012,0x67453201),(0x46375120,0x67453210),
        (0x50723416,0x32457601),(0x50734216,0x32456701),(0x51723460,0x32457610),(0x51734260,0x32456710),
        (0x52703614,0x45327601),(0x52713640,0x45327610),(0x52740613,0x54672301),(0x52741630,0x54672310),
        (0x53706214,0x45326701),(0x53716240,0x45326710),(0x53746012,0x54673201),(0x53746120,0x54673210),
        (0x56720413,0x67542301),(0x56721430,0x67542310),(0x56734012,0x67543201),(0x56734120,0x67543210),
        (0x72034615,0x76234501),(0x72134650,0x76234510),(0x72305614,0x76324501),(0x72315640,0x76324510),
        (0x73026415,0x76235401),(0x73126450,0x76235410),(0x73206514,0x76325401),(0x73216540,0x76325410),
        (0x74260513,0x76452301),(0x74261530,0x76452310),(0x74365012,0x76453201),(0x74365120,0x76453210),
        (0x75620413,0x76542301),(0x75621430,0x76542310),(0x75634012,0x76543201),(0x75634120,0x76543210)]⟩,
     ⟨⟨0x76541032,[15],[(12,0),(3,0),(60,0),(51,0),(204,0),(195,0),(252,0),(243,0)],[],[]⟩,
       [(0x01543267,0x32456701),(0x10543276,0x23456701),(0x76013245,0x45326701),(0x76103254,0x45236701),
        (0x76540123,0x45673201),(0x76541032,0x45672301)]⟩,
     ⟨⟨0x75641032,[15, 111],[],[],[]⟩,
       [(0x01243567,0x32547601),(0x01345267,0x32546701),(0x01523467,0x32457601),(0x01534267,0x32456701),
        (0x10243576,0x23547601),(0x10345276,0x23546701),(0x10523476,0x23457601),(0x10534276,0x23456701),
        (0x26013745,0x54327601),(0x26103754,0x54237601),(0x36017245,0x54326701),(0x36107254,0x54236701),
        (0x46570123,0x54763201),(0x46571032,0x54762301),(0x56740123,0x54673201),(0x56741032,0x54672301),
        (0x72013645,0x45327601),(0x72103654,0x45237601),(0x73016245,0x45326701),(0x73106254,0x45236701),
        (0x74560123,0x45763201),(0x74561032,0x45762301),(0x75640123,0x45673201),(0x75641032,0x45672301)]⟩,
     ⟨⟨0x76513042,[0],[(3,0),(14,0),(49,0),(60,0),(195,0),(206,0),(241,0),(252,0)],[],[]⟩,
       [(0x06143257,0x45236701),(0x06513247,0x45326701),(0x06541237,0x45672301),(0x06543127,0x45673201),
        (0x16043275,0x23456701),(0x16503274,0x23546701),(0x16540273,0x23674501),(0x16543072,0x23675401),
        (0x70143256,0x54236701),(0x70513246,0x54326701),(0x70541236,0x54672301),(0x70543126,0x54673201),
        (0x71043265,0x32456701),(0x71503264,0x32546701),(0x71540263,0x32674501),(0x71543062,0x32675401),
        (0x76041235,0x67452301),(0x76043125,0x67453201),(0x76140253,0x67234501),(0x76143052,0x67235401),
        (0x76501234,0x67542301),(0x76503124,0x67543201),(0x76510243,0x67324501),(0x76513042,0x67325401)]⟩,
     ⟨⟨0x75613042,[0, 96],[],[],[]⟩,
       [(0x02143657,0x45237601),(0x02513647,0x45327601),(0x03146257,0x45236701),(0x03516247,0x45326701),
        (0x04561237,0x45762301),(0x04563127,0x45763201),(0x05641237,0x45672301),(0x05643127,0x45673201),
        (0x06123457,0x23457610),(0x06134257,0x23456710),(0x06213547,0x23547610),(0x06241537,0x23674510),
        (0x06315247,0x23546710),(0x06345127,0x23675410),(0x06521437,0x23764510),(0x06534127,0x23765410),
        (0x12043675,0x45237610),(0x12503674,0x45327610),(0x13046275,0x45236710),(0x13506274,0x45326710),
        (0x14560273,0x45762310),(0x14563072,0x45763210),(0x15640273,0x45672310),(0x15643072,0x45673210),
        (0x16023475,0x23457601),(0x16034275,0x23456701),(0x16203574,0x23547601),(0x16240573,0x23674501),
        (0x16305274,0x23546701),(0x16345072,0x23675401),(0x16520473,0x23764501),(0x16534072,0x23765401),
        (0x20143756,0x54237601),(0x20513746,0x54327601),(0x21043765,0x54237610),(0x21503764,0x54327610),
        (0x26041735,0x67234510),(0x26140753,0x67234501),(0x26501734,0x67324510),(0x26510743,0x67324501),
        (0x30147256,0x54236701),(0x30517246,0x54326701),(0x31047265,0x54236710),(0x31507264,0x54326710),
        (0x36047125,0x67235410),(0x36147052,0x67235401),(0x36507124,0x67325410),(0x36517042,0x67325401),
        (0x40571236,0x54762301),(0x40573126,0x54763201),(0x41570263,0x54762310),(0x41573062,0x54763210),
        (0x46071235,0x67452301),(0x46073125,0x67453201),(0x46170253,0x67452310),(0x46173052,0x67453210),
        (0x50741236,0x54672301),(0x50743126,0x54673201),(0x51740263,0x54672310),(0x51743062,0x54673210),
        (0x56701234,0x67542301),(0x56703124,0x67543201),(0x56710243,0x67542310),(0x56713042,0x67543210),
        (0x70123456,0x32457610),(0x70134256,0x32456710),(0x70213546,0x32547610),(0x70241536,0x32674510),
        (0x70315246,0x32546710),(0x70345126,0x32675410),(0x70521436,0x32764510),(0x70534126,0x32765410),
        (0x71023465,0x32457601),(0x71034265,0x32456701),(0x71203564,0x32547601),(0x71240563,0x32674501),
        (0x71305264,0x32546701),(0x71345062,0x32675401),(0x71520463,0x32764501),(0x71534062,0x32765401),
        (0x72041635,0x76234510),(0x72140653,0x76234501),(0x72501634,0x76324510),(0x72510643,0x76324501),
        (0x73046125,0x76235410),(0x73146052,0x76235401),(0x73506124,0x76325410),(0x73516042,0x76325401),
        (0x74061235,0x76452301),(0x74063125,0x76453201),(0x74160253,0x76452310),(0x74163052,0x76453210),
        (0x75601234,0x76542301),(0x75603124,0x76543201),(0x75610243,0x76542310),(0x75613042,0x76543210)]⟩,
     ⟨⟨0x76315042,[0, 40],[],[],[]⟩,
       [(0x02541637,0x45672301),(0x03546127,0x45673201),(0x04163257,0x45236701),(0x05613247,0x45326701),
        (0x12540673,0x23674501),(0x13546072,0x23675401),(0x14063275,0x23456701),(0x15603274,0x23546701),
        (0x20541736,0x54672301),(0x21540763,0x32674501),(0x30547126,0x54673201),(0x31547062,0x32675401),
        (0x40173256,0x54236701),(0x41073265,0x32456701),(0x50713246,0x54326701),(0x51703264,0x32546701),
        (0x76021435,0x67452301),(0x76034125,0x67453201),(0x76120453,0x67234501),(0x76134052,0x67235401),
        (0x76201534,0x67542301),(0x76210543,0x67324501),(0x76305124,0x67543201),(0x76315042,0x67325401)]⟩,
     ⟨⟨0x53716042,[0, 160],[],[],[]⟩,
       [(0x02134657,0x45236701),(0x02315647,0x45326701),(0x03126457,0x45237601),(0x03216547,0x45327601),
        (0x04261537,0x45672301),(0x04365127,0x45673201),(0x05621437,0x45762301),(0x05634127,0x45763201),
        (0x12034675,0x23457601),(0x12305674,0x23547601),(0x13026475,0x23456701),(0x13206574,0x23546701),
        (0x14260573,0x23764501),(0x14365072,0x23765401),(0x15620473,0x23674501),(0x15634072,0x23675401),
        (0x20134756,0x54236701),(0x20315746,0x54326701),(0x21034765,0x32457601),(0x21305764,0x32547601),
        (0x24061735,0x67452301),(0x24160753,0x76234501),(0x25601734,0x67542301),(0x25610743,0x76324501),
        (0x30127456,0x54237601),(0x30217546,0x54327601),(0x31027465,0x32456701),(0x31207564,0x32546701),
        (0x34067125,0x67453201),(0x34167052,0x76235401),(0x35607124,0x67543201),(0x35617042,0x76325401),
        (0x40271536,0x54672301),(0x40375126,0x54673201),(0x41270563,0x32764501),(0x41375062,0x32765401),
        (0x42071635,0x76452301),(0x42170653,0x67234501),(0x43076125,0x76453201),(0x43176052,0x67235401),
        (0x50721436,0x54762301),(0x50734126,0x54763201),(0x51720463,0x32674501),(0x51734062,0x32675401),
        (0x52701634,0x76542301),(0x52710643,0x67324501),(0x53706124,0x76543201),(0x53716042,0x67325401)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_8 : Shape 8 0x47652310 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[240],[(160,240),(161,240),(162,240),(163,240),(172,240),(173,240),(174,240),(175,240),(80,240),(81,240),(82,240),(83,240),(92,240),(93,240),(94,240),(95,240)],[],[]⟩,
       [(0x45673210,0x65472301),(0x67453210,0x54762301)]⟩,
     ⟨⟨0x56734210,[184, 160],[],[],[]⟩,
       [(0x24563710,0x47652301),(0x34567210,0x47653201),(0x52743610,0x54762301),(0x53746210,0x54763201),
        (0x56723410,0x76542301),(0x56734210,0x76543201),(0x74263510,0x65472301),(0x74365210,0x65473201)]⟩,
     ⟨⟨0x53726410,[232, 160],[],[],[]⟩,
       [(0x24365710,0x65472301),(0x34267510,0x47652301),(0x52734610,0x76542301),(0x53726410,0x54762301)]⟩,
     ⟨⟨0x67543120,[0],[(130,192),(131,192),(140,192),(141,192)],[],[]⟩,
       [(0x46570213,0x65472301),(0x46571230,0x65472310),(0x46573012,0x65473201),(0x46573120,0x65473210),
        (0x67540213,0x76542301),(0x67541230,0x76542310),(0x67543012,0x76543201),(0x67543120,0x76543210),
        (0x75640213,0x47652301),(0x75641230,0x47652310),(0x75643012,0x47653201),(0x75643120,0x47653210),
        (0x76450213,0x54762301),(0x76451230,0x54762310),(0x76453012,0x54763201),(0x76453120,0x54763210)]⟩,
     ⟨⟨0x56743120,[0, 160],[],[],[]⟩,
       [(0x56740213,0x54762301),(0x56741230,0x54762310),(0x56743012,0x54763201),(0x56743120,0x54763210),
        (0x74560213,0x65472301),(0x74561230,0x65472310),(0x74563012,0x65473201),(0x74563120,0x65473210)]⟩,
     ⟨⟨0x67453120,[240],[(162,240),(163,240),(172,240),(173,240),(82,240),(83,240),(92,240),(93,240)],[],[]⟩,
       [(0x45670213,0x65472301),(0x45671230,0x65472310),(0x45673012,0x65473201),(0x45673120,0x65473210),
        (0x67450213,0x54762301),(0x67451230,0x54762310),(0x67453012,0x54763201),(0x67453120,0x54763210)]⟩,
     ⟨⟨0x56734120,[184, 160],[],[],[]⟩,
       [(0x24560713,0x47652301),(0x24561730,0x47652310),(0x34567012,0x47653201),(0x34567120,0x47653210),
        (0x52740613,0x54762301),(0x52741630,0x54762310),(0x53746012,0x54763201),(0x53746120,0x54763210),
        (0x56720413,0x76542301),(0x56721430,0x76542310),(0x56734012,0x76543201),(0x56734120,0x76543210),
        (0x74260513,0x65472301),(0x74261530,0x65472310),(0x74365012,0x65473201),(0x74365120,0x65473210)]⟩,
     ⟨⟨0x67513240,[210],[(130,192),(131,192),(142,192),(143,192)],[],[]⟩,
       [(0x05643217,0x47652301),(0x15643270,0x47652310),(0x46073215,0x65472301),(0x46173250,0x65472310),
        (0x67503214,0x76542301),(0x67513240,0x76542310),(0x70453216,0x54762301),(0x71453260,0x54762310)]⟩,
     ⟨⟨0x75613240,[114],[(66,96),(67,96),(78,96),(79,96)],[],[]⟩,
       [(0x06453217,0x47652301),(0x16453270,0x47652310),(0x40573216,0x54762301),(0x41573260,0x54762310),
        (0x67043215,0x65472301),(0x67143250,0x65472310),(0x75603214,0x76542301),(0x75613240,0x76542310)]⟩,
     ⟨⟨0x56713240,[0, 160],[],[],[]⟩,
       [(0x04563217,0x47652301),(0x14563270,0x47652310),(0x50743216,0x54762301),(0x51743260,0x54762310),
        (0x56703214,0x76542301),(0x56713240,0x76542310),(0x74063215,0x65472301),(0x74163250,0x65472310)]⟩,
     ⟨⟨0x53716240,[232, 160],[],[],[]⟩,
       [(0x04263517,0x47652301),(0x04365217,0x47653201),(0x14263570,0x47652310),(0x14365270,0x47653210),
        (0x24063715,0x65472301),(0x24163750,0x65472310),(0x34067215,0x65473201),(0x34167250,0x65473210),
        (0x50723416,0x54762301),(0x50734216,0x54763201),(0x51723460,0x54762310),(0x51734260,0x54763210),
        (0x52703614,0x76542301),(0x52713640,0x76542310),(0x53706214,0x76543201),(0x53716240,0x76543210)]⟩,
     ⟨⟨0x36217540,[0],[(14,0),(15,0),(240,0),(241,0)],[],[]⟩,
       [(0x02534617,0x47652301),(0x03526417,0x47653201),(0x12534670,0x47652310),(0x13526470,0x47653210),
        (0x20345716,0x54763201),(0x21345760,0x54763210),(0x26305714,0x76542301),(0x26315740,0x76542310),
        (0x30247516,0x54762301),(0x31247560,0x54762310),(0x36207514,0x76543201),(0x36217540,0x76543210),
        (0x72034615,0x65473201),(0x72134650,0x65473210),(0x73026415,0x65472301),(0x73126450,0x65472310)]⟩,
     ⟨⟨0x76541032,[15],[(12,0),(3,0),(252,0),(243,0)],[],[]⟩,
       [(0x76540123,0x65473201),(0x76541032,0x65472301)]⟩,
     ⟨⟨0x67541032,[15],[(140,192),(131,192)],[],[]⟩,
       [(0x46570123,0x65473201),(0x46571032,0x65472301),(0x67540123,0x76543201),(0x67541032,0x76542301),
        (0x75640123,0x47653201),(0x75641032,0x47652301),(0x76450123,0x54763201),(0x76451032,0x54762301)]⟩,
     ⟨⟨0x56741032,[15, 175],[],[],[]⟩,
       [(0x56740123,0x54763201),(0x56741032,0x54762301),(0x74560123,0x65473201),(0x74561032,0x65472301)]⟩,
     ⟨⟨0x67451032,[255],[(172,240),(163,240),(92,240),(83,240)],[],[]⟩,
       [(0x45670123,0x65473201),(0x45671032,0x65472301),(0x67450123,0x54763201),(0x67451032,0x54762301)]⟩,
     ⟨⟨0x67513042,[210],[(131,192),(142,192)],[],[]⟩,
       [(0x05641237,0x47652301),(0x05643127,0x47653201),(0x15640273,0x47652310),(0x15643072,0x47653210),
        (0x46071235,0x65472301),(0x46073125,0x65473201),(0x46170253,0x65472310),(0x46173052,0x65473210),
        (0x67501234,0x76542301),(0x67503124,0x76543201),(0x67510243,0x76542310),(0x67513042,0x76543210),
        (0x70451236,0x54762301),(0x70453126,0x54763201),(0x71450263,0x54762310),(0x71453062,0x54763210)]⟩,
     ⟨⟨0x75613042,[114],[(67,96),(78,96)],[],[]⟩,
       [(0x06451237,0x47652301),(0x06453127,0x47653201),(0x16450273,0x47652310),(0x16453072,0x47653210),
        (0x40571236,0x54762301),(0x40573126,0x54763201),(0x41570263,0x54762310),(0x41573062,0x54763210),
        (0x67041235,0x65472301),(0x67043125,0x65473201),(0x67140253,0x65472310),(0x67143052,0x65473210),
        (0x75601234,0x76542301),(0x75603124,0x76543201),(0x75610243,0x76542310),(0x75613042,0x76543210)]⟩,
     ⟨⟨0x56713042,[0, 160],[],[],[]⟩,
       [(0x04561237,0x47652301),(0x04563127,0x47653201),(0x14560273,0x47652310),(0x14563072,0x47653210),
        (0x50741236,0x54762301),(0x50743126,0x54763201),(0x51740263,0x54762310),(0x51743062,0x54763210),
        (0x56701234,0x76542301),(0x56703124,0x76543201),(0x56710243,0x76542310),(0x56713042,0x76543210),
        (0x74061235,0x65472301),(0x74063125,0x65473201),(0x74160253,0x65472310),(0x74163052,0x65473210)]⟩,
     ⟨⟨0x53716042,[232, 160],[],[],[]⟩,
       [(0x04261537,0x47652301),(0x04365127,0x47653201),(0x14260573,0x47652310),(0x14365072,0x47653210),
        (0x24061735,0x65472301),(0x24160753,0x65472310),(0x34067125,0x65473201),(0x34167052,0x65473210),
        (0x50721436,0x54762301),(0x50734126,0x54763201),(0x51720463,0x54762310),(0x51734062,0x54763210),
        (0x52701634,0x76542301),(0x52710643,0x76542310),(0x53706124,0x76543201),(0x53716042,0x76543210)]⟩,
     ⟨⟨0x67103254,[226],[(131,192),(143,192)],[],[]⟩,
       [(0x01453267,0x54762301),(0x05613247,0x47652310),(0x10453276,0x54762310),(0x15603274,0x47652301),
        (0x40173256,0x65472301),(0x41073265,0x65472310),(0x67013245,0x76542301),(0x67103254,0x76542310)]⟩,
     ⟨⟨0x51703264,[0, 160],[],[],[]⟩,
       [(0x04163257,0x65472301),(0x14063275,0x47652301),(0x50713246,0x76542301),(0x51703264,0x54762301)]⟩,
     ⟨⟨0x31207564,[255],[(240,0),(15,0)],[],[]⟩,
       [(0x02134657,0x65473201),(0x03126457,0x65472301),(0x12034675,0x47652301),(0x13026475,0x47653201),
        (0x20315746,0x76542301),(0x21305764,0x54763201),(0x30217546,0x76543201),(0x31207564,0x54762301)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_9 : Shape 8 0x57624310 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67534210,[216],[(144,216),(145,216),(146,216),(147,216),(140,216),(141,216),(142,216),(143,216),(112,216),(113,216),(114,216),(115,216),(108,216),(109,216),(110,216),(111,216)],[],[]⟩,
       [(0x56723410,0x32465701),(0x56734210,0x32476501),(0x56742310,0x32457601),(0x67523410,0x43265701),
        (0x67534210,0x43276501),(0x67542310,0x43257601),(0x75623410,0x24365701),(0x75634210,0x24376501),
        (0x75642310,0x24357601)]⟩,
     ⟨⟨0x67452310,[204, 252],[],[],[]⟩,
       [(0x25634710,0x43276501),(0x35627410,0x43265701),(0x45672310,0x43257601),(0x52734610,0x24376501),
        (0x53726410,0x24365701),(0x54762310,0x24357601),(0x67234510,0x32476501),(0x67325410,0x32465701),
        (0x67452310,0x32457601)]⟩,
     ⟨⟨0x34267510,[216, 252],[],[],[]⟩,
       [(0x23456710,0x32465701),(0x34267510,0x24365701),(0x42375610,0x43265701)]⟩,
     ⟨⟨0x67534120,[216],[(146,216),(147,216),(140,216),(141,216),(114,216),(115,216),(108,216),(109,216)],[],[]⟩,
       [(0x05623417,0x24365701),(0x05634217,0x24376501),(0x05642317,0x24357601),(0x15623470,0x24365710),
        (0x15634270,0x24376510),(0x15642370,0x24357610),(0x50723416,0x32465701),(0x50734216,0x32476501),
        (0x50742316,0x32457601),(0x51723460,0x32465710),(0x51734260,0x32476510),(0x51742360,0x32457610),
        (0x56702314,0x65724301),(0x56712340,0x65724310),(0x56720413,0x65732401),(0x56721430,0x65732410),
        (0x56734012,0x65743201),(0x56734120,0x65743210),(0x67023415,0x43265701),(0x67034215,0x43276501),
        (0x67042315,0x43257601),(0x67123450,0x43265710),(0x67134250,0x43276510),(0x67142350,0x43257610),
        (0x67502314,0x76524301),(0x67512340,0x76524310),(0x67520413,0x76532401),(0x67521430,0x76532410),
        (0x67534012,0x76543201),(0x67534120,0x76543210),(0x75602314,0x57624301),(0x75612340,0x57624310),
        (0x75620413,0x57632401),(0x75621430,0x57632410),(0x75634012,0x57643201),(0x75634120,0x57643210)]⟩,
     ⟨⟨0x67541032,[202],[(131,192),(99,192)],[],[]⟩,
       [(0x01523467,0x32465701),(0x01534267,0x32476501),(0x01542367,0x32457601),(0x06123457,0x24365710),
        (0x06134257,0x24376510),(0x06142357,0x24357610),(0x10523476,0x32465710),(0x10534276,0x32476510),
        (0x10542376,0x32457610),(0x16023475,0x24365701),(0x16034275,0x24376501),(0x16042375,0x24357601),
        (0x56701234,0x65732401),(0x56703124,0x65724310),(0x56710243,0x65732410),(0x56713042,0x65724301),
        (0x56740123,0x65743201),(0x56741032,0x65743210),(0x67501234,0x76532401),(0x67503124,0x76524310),
        (0x67510243,0x76532410),(0x67513042,0x76524301),(0x67540123,0x76543201),(0x67541032,0x76543210),
        (0x70123456,0x43265701),(0x70134256,0x43276501),(0x70142356,0x43257601),(0x71023465,0x43265710),
        (0x71034265,0x43276510),(0x71042365,0x43257610),(0x75601234,0x57632401),(0x75603124,0x57624310),
        (0x75610243,0x57632410),(0x75613042,0x57624301),(0x75640123,0x57643201),(0x75641032,0x57643210)]⟩,
     ⟨⟨0x67134052,[216],[(147,216),(142,216),(113,216),(108,216)],[],[]⟩,
       [(0x05612347,0x57624301),(0x05621437,0x57632401),(0x05634127,0x57643201),(0x15602374,0x24357601),
        (0x15620473,0x24365701),(0x15634072,0x24376501),(0x50712346,0x65724301),(0x50721436,0x65732401),
        (0x50734126,0x65743201),(0x51702364,0x32457601),(0x51720463,0x32465701),(0x51734062,0x32476501),
        (0x67012345,0x76524301),(0x67021435,0x76532401),(0x67034125,0x76543201),(0x67102354,0x43257601),
        (0x67120453,0x43265701),(0x67134052,0x43276501)]⟩,
     ⟨⟨0x34167052,[216],[(108,216),(147,216)],[],[]⟩,
       [(0x02315647,0x57624301),(0x03456127,0x57643201),(0x04261537,0x57632401),(0x12305674,0x24357601),
        (0x13456072,0x24376501),(0x14260573,0x24365701),(0x20451736,0x65732401),(0x21450763,0x32465701),
        (0x23016745,0x76524301),(0x23106754,0x43257601),(0x30217546,0x65724301),(0x31207564,0x32457601),
        (0x34067125,0x76543201),(0x34167052,0x43276501),(0x40375126,0x65743201),(0x41375062,0x32476501),
        (0x42071635,0x76532401),(0x42170653,0x43265701)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_10 : Shape 8 0x27654310 :=
  classified (r:=0) (cs:=
    [⟨⟨0x34567210,[80, 216],[],[],[]⟩,
       [(0x34567210,0x43276501),(0x56723410,0x65432701),(0x72345610,0x54327601)]⟩,
     ⟨⟨0x67452310,[240],[(168,252),(169,252),(170,252),(171,252)],[],[]⟩,
       [(0x25634710,0x65432701),(0x67452310,0x54327601)]⟩,
     ⟨⟨0x45672310,[108, 252],[],[],[]⟩,
       [(0x23456710,0x54327601),(0x45672310,0x43276501),(0x67234510,0x65432701)]⟩,
     ⟨⟨0x53726410,[252, 180],[],[],[]⟩,
       [(0x34267510,0x54327601),(0x42375610,0x65432701),(0x53726410,0x43276501)]⟩,
     ⟨⟨0x34567120,[80, 216],[],[],[]⟩,
       [(0x02345617,0x27654301),(0x12345670,0x27654310),(0x34067215,0x43276501),(0x34167250,0x43276510),
        (0x34567012,0x76543201),(0x34567120,0x76543210),(0x50723416,0x32765401),(0x51723460,0x32765410),
        (0x56720413,0x65432701),(0x56721430,0x65432710),(0x72305614,0x54327601),(0x72315640,0x54327610)]⟩,
     ⟨⟨0x53716042,[160],[(195,160),(60,160)],[],[]⟩,
       [(0x03126457,0x43276501),(0x04261537,0x27654310),(0x13026475,0x43276510),(0x14260573,0x27654301),
        (0x30217546,0x54327601),(0x31207564,0x54327610),(0x40375126,0x32765410),(0x41375062,0x32765401),
        (0x42071635,0x65432701),(0x42170653,0x65432710),(0x53706124,0x76543201),(0x53716042,0x76543210)]⟩,
     ⟨⟨0x34167052,[80, 216],[],[],[]⟩,
       [(0x02315647,0x54327601),(0x12305674,0x27654301),(0x34067125,0x76543201),(0x34167052,0x43276501),
        (0x50721436,0x65432701),(0x51720463,0x32765401)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_11 : Shape 8 0x57634120 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[192, 240],[],[],[]⟩,
       [(0x15643270,0x57612340),(0x25643710,0x57612430),(0x35647210,0x57634120),(0x45673210,0x57643120),
        (0x51743260,0x65712340),(0x52743610,0x65712430),(0x53746210,0x65734120),(0x54763210,0x65743120),
        (0x67143250,0x76512340),(0x67243510,0x76512430),(0x67345210,0x76534120),(0x67453210,0x76543120)]⟩,
     ⟨⟨0x67542310,[192, 204],[],[],[]⟩,
       [(0x56713240,0x65721430),(0x56723410,0x65721340),(0x56741230,0x65712430),(0x56742310,0x65712340),
        (0x67513240,0x76521430),(0x67523410,0x76521340),(0x67541230,0x76512430),(0x67542310,0x76512340),
        (0x75613240,0x57621430),(0x75623410,0x57621340),(0x75641230,0x57612430),(0x75642310,0x57612340)]⟩,
     ⟨⟨0x67452310,[192, 240],[],[],[]⟩,
       [(0x15623470,0x57621340),(0x15642370,0x57612340),(0x25613740,0x57621430),(0x25641730,0x57612430),
        (0x35617240,0x57634120),(0x35627410,0x57634210),(0x45671230,0x57643120),(0x45672310,0x57643210),
        (0x51723460,0x65721340),(0x51742360,0x65712340),(0x52713640,0x65721430),(0x52741630,0x65712430),
        (0x53716240,0x65734120),(0x53726410,0x65734210),(0x54761230,0x65743120),(0x54762310,0x65743210),
        (0x67123450,0x76521340),(0x67142350,0x76512340),(0x67213540,0x76521430),(0x67241530,0x76512430),
        (0x67315240,0x76534120),(0x67325410,0x76534210),(0x67451230,0x76543120),(0x67452310,0x76543210)]⟩,
     ⟨⟨0x67543201,[192],[(129,192),(134,192),(153,192),(158,192),(97,192),(102,192),(121,192),(126,192)],[],[]⟩,
       [(0x56703214,0x65712340),(0x56740213,0x65721340),(0x56743012,0x65734120),(0x56743201,0x65734210),
        (0x67503214,0x76512340),(0x67540213,0x76521340),(0x67543012,0x76534120),(0x67543201,0x76534210),
        (0x75603214,0x57612340),(0x75640213,0x57621340),(0x75643012,0x57634120),(0x75643201,0x57634210)]⟩,
     ⟨⟨0x67453201,[192, 240],[],[],[]⟩,
       [(0x15603274,0x57612340),(0x15640273,0x57621340),(0x25603714,0x57612430),(0x25640713,0x57621430),
        (0x35647012,0x57634120),(0x35647201,0x57634210),(0x45673012,0x57643120),(0x45673201,0x57643210),
        (0x51703264,0x65712340),(0x51740263,0x65721340),(0x52703614,0x65712430),(0x52740613,0x65721430),
        (0x53746012,0x65734120),(0x53746201,0x65734210),(0x54763012,0x65743120),(0x54763201,0x65743210),
        (0x67103254,0x76512340),(0x67140253,0x76521340),(0x67203514,0x76512430),(0x67240513,0x76521430),
        (0x67345012,0x76534120),(0x67345201,0x76534210),(0x67453012,0x76543120),(0x67453201,0x76543210)]⟩,
     ⟨⟨0x67542301,[192, 204],[],[],[]⟩,
       [(0x56701234,0x65712430),(0x56702314,0x65712340),(0x56710243,0x65721430),(0x56713042,0x65734120),
        (0x56720413,0x65721340),(0x56723401,0x65734210),(0x56741032,0x65743120),(0x56742301,0x65743210),
        (0x67501234,0x76512430),(0x67502314,0x76512340),(0x67510243,0x76521430),(0x67513042,0x76534120),
        (0x67520413,0x76521340),(0x67523401,0x76534210),(0x67541032,0x76543120),(0x67542301,0x76543210),
        (0x75601234,0x57612430),(0x75602314,0x57612340),(0x75610243,0x57621430),(0x75613042,0x57634120),
        (0x75620413,0x57621340),(0x75623401,0x57634210),(0x75641032,0x57643120),(0x75642301,0x57643210)]⟩,
     ⟨⟨0x67452301,[192, 240],[],[],[]⟩,
       [(0x15602374,0x57612340),(0x15620473,0x57621340),(0x25601734,0x57612430),(0x25610743,0x57621430),
        (0x35617042,0x57634120),(0x35627401,0x57634210),(0x45671032,0x57643120),(0x45672301,0x57643210),
        (0x51702364,0x65712340),(0x51720463,0x65721340),(0x52701634,0x65712430),(0x52710643,0x65721430),
        (0x53716042,0x65734120),(0x53726401,0x65734210),(0x54761032,0x65743120),(0x54762301,0x65743210),
        (0x67102354,0x76512340),(0x67120453,0x76521340),(0x67201534,0x76512430),(0x67210543,0x76521430),
        (0x67315042,0x76534120),(0x67325401,0x76534210),(0x67451032,0x76543120),(0x67452301,0x76543210)]⟩,
     ⟨⟨0x67243501,[192, 228],[],[],[]⟩,
       [(0x15643072,0x57634120),(0x25643701,0x57634210),(0x35607214,0x57612340),(0x45670213,0x57621340),
        (0x51743062,0x65734120),(0x52743601,0x65734210),(0x53706214,0x65712340),(0x54760213,0x65721340),
        (0x67143052,0x76534120),(0x67243501,0x76534210),(0x67305214,0x76512340),(0x67450213,0x76521340)]⟩,
     ⟨⟨0x67043215,[192],[(129,192),(135,192),(153,192),(159,192),(96,192),(102,192),(120,192),(126,192)],[],[]⟩,
       [(0x05643217,0x57612340),(0x50743216,0x65712340),(0x67043215,0x76512340)]⟩,
     ⟨⟨0x67042315,[192, 204],[],[],[]⟩,
       [(0x05613247,0x57621430),(0x05623417,0x57621340),(0x05641237,0x57612430),(0x05642317,0x57612340),
        (0x50713246,0x65721430),(0x50723416,0x65721340),(0x50741236,0x65712430),(0x50742316,0x65712340),
        (0x67013245,0x76521430),(0x67023415,0x76521340),(0x67041235,0x76512430),(0x67042315,0x76512340)]⟩,
     ⟨⟨0x42071635,[33, 43],[],[],[]⟩,
       [(0x01325467,0x57612340),(0x01452367,0x57621340),(0x02315647,0x57612430),(0x02451637,0x57621430),
        (0x03126457,0x57634120),(0x03216547,0x57634210),(0x04162357,0x57643120),(0x04261537,0x57643210),
        (0x10325476,0x65734120),(0x10452376,0x65743120),(0x13026475,0x76512340),(0x14062375,0x76521340),
        (0x20315746,0x65734210),(0x20451736,0x65743210),(0x23016745,0x76512430),(0x24061735,0x76521430),
        (0x30127456,0x65712340),(0x30217546,0x65712430),(0x31027465,0x76534120),(0x32017645,0x76534210),
        (0x40172356,0x65721340),(0x40271536,0x65721430),(0x41072365,0x76543120),(0x42071635,0x76543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_12 : Shape 8 0x37654120 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[192],[(160,240),(161,240),(166,240),(167,240)],[],[]⟩,
       [(0x35647210,0x65437120),(0x36457210,0x43765120),(0x67453210,0x76543120),(0x67534210,0x54376120),
        (0x75634210,0x37654120)]⟩,
     ⟨⟨0x45673210,[96, 240],[],[],[]⟩,
       [(0x34567210,0x54376120),(0x45673210,0x76543120),(0x56734210,0x43765120),(0x67345210,0x65437120),
        (0x73456210,0x37654120)]⟩,
     ⟨⟨0x45672310,[252, 240],[],[],[]⟩,
       [(0x13456270,0x37654120),(0x23456710,0x37654210),(0x34167250,0x54376120),(0x34267510,0x54376210),
        (0x45671230,0x76543120),(0x45672310,0x76543210),(0x51734260,0x43765120),(0x52734610,0x43765210),
        (0x67315240,0x65437120),(0x67325410,0x65437210)]⟩,
     ⟨⟨0x67241530,[192],[(134,192),(135,192),(120,192),(121,192)],[],[]⟩,
       [(0x15623470,0x37654210),(0x16234570,0x54376120),(0x25613740,0x37654120),(0x26134750,0x54376210),
        (0x31527460,0x65437120),(0x32517640,0x65437210),(0x67142350,0x76543120),(0x67241530,0x76543210),
        (0x71452360,0x43765210),(0x72451630,0x43765120)]⟩,
     ⟨⟨0x67453201,[192],[(161,240),(166,240)],[],[]⟩,
       [(0x35647012,0x65437120),(0x35647201,0x65437210),(0x36457012,0x43765120),(0x36457201,0x43765210),
        (0x67453012,0x76543120),(0x67453201,0x76543210),(0x67534012,0x54376120),(0x67534201,0x54376210),
        (0x75634012,0x37654120),(0x75634201,0x37654210)]⟩,
     ⟨⟨0x45673201,[96, 240],[],[],[]⟩,
       [(0x34567012,0x54376120),(0x34567201,0x54376210),(0x45673012,0x76543120),(0x45673201,0x76543210),
        (0x56734012,0x43765120),(0x56734201,0x43765210),(0x67345012,0x65437120),(0x67345201,0x65437210),
        (0x73456012,0x37654120),(0x73456201,0x37654210)]⟩,
     ⟨⟨0x45672301,[252, 240],[],[],[]⟩,
       [(0x13456072,0x37654120),(0x23456701,0x37654210),(0x34167052,0x54376120),(0x34267501,0x54376210),
        (0x45671032,0x76543120),(0x45672301,0x76543210),(0x51734062,0x43765120),(0x52734601,0x43765210),
        (0x67315042,0x65437120),(0x67325401,0x65437210)]⟩,
     ⟨⟨0x67450213,[249],[(161,240),(167,240)],[],[]⟩,
       [(0x05634217,0x37654120),(0x30457216,0x43765120),(0x35607214,0x65437120),(0x67034215,0x54376120),
        (0x67450213,0x76543120)]⟩,
     ⟨⟨0x45670213,[96, 240],[],[],[]⟩,
       [(0x03456217,0x37654120),(0x34067215,0x54376120),(0x45670213,0x76543120),(0x50734216,0x43765120),
        (0x67305214,0x65437120)]⟩,
     ⟨⟨0x25610743,[96],[(71,96),(184,96)],[],[]⟩,
       [(0x01452367,0x37654120),(0x02451637,0x37654210),(0x10234576,0x43765210),(0x15620473,0x76543120),
        (0x20134756,0x43765120),(0x25610743,0x76543210),(0x31027465,0x54376210),(0x32017645,0x54376120),
        (0x67102354,0x65437210),(0x67201534,0x65437120)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_13 : Shape 8 0x47651320 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67542310,[12],[(136,204),(137,204),(134,204),(135,204)],[],[]⟩,
       [(0x46571230,0x65472130),(0x46572310,0x65473210),(0x46573120,0x65471320),(0x67541230,0x76542130),
        (0x67542310,0x76543210),(0x67543120,0x76541320),(0x75641230,0x47652130),(0x75642310,0x47653210),
        (0x75643120,0x47651320),(0x76451230,0x54762130),(0x76452310,0x54763210),(0x76453120,0x54761320)]⟩,
     ⟨⟨0x56742310,[12, 172],[],[],[]⟩,
       [(0x56741230,0x54762130),(0x56742310,0x54763210),(0x56743120,0x54761320),(0x74561230,0x65472130),
        (0x74562310,0x65473210),(0x74563120,0x65471320)]⟩,
     ⟨⟨0x67452310,[252],[(168,252),(169,252),(166,252),(167,252),(88,252),(89,252),(86,252),(87,252)],[],[]⟩,
       [(0x45671230,0x65472130),(0x45672310,0x65473210),(0x45673120,0x65471320),(0x67451230,0x54762130),
        (0x67452310,0x54763210),(0x67453120,0x54761320)]⟩,
     ⟨⟨0x56734120,[190, 166],[],[],[]⟩,
       [(0x14562370,0x47652130),(0x24561730,0x47651320),(0x34567120,0x47653210),(0x51742360,0x54762130),
        (0x52741630,0x54761320),(0x53746120,0x54763210),(0x56712340,0x76542130),(0x56721430,0x76541320),
        (0x56734120,0x76543210),(0x74162350,0x65472130),(0x74261530,0x65471320),(0x74365120,0x65473210)]⟩,
     ⟨⟨0x76542301,[12],[(9,12),(6,12),(249,12),(246,12)],[],[]⟩,
       [(0x76540123,0x65471320),(0x76541032,0x65472130),(0x76542301,0x65473210)]⟩,
     ⟨⟨0x67542301,[12],[(137,204),(134,204)],[],[]⟩,
       [(0x46570123,0x65471320),(0x46571032,0x65472130),(0x46572301,0x65473210),(0x67540123,0x76541320),
        (0x67541032,0x76542130),(0x67542301,0x76543210),(0x75640123,0x47651320),(0x75641032,0x47652130),
        (0x75642301,0x47653210),(0x76450123,0x54761320),(0x76451032,0x54762130),(0x76452301,0x54763210)]⟩,
     ⟨⟨0x56742301,[12, 172],[],[],[]⟩,
       [(0x56740123,0x54761320),(0x56741032,0x54762130),(0x56742301,0x54763210),(0x74560123,0x65471320),
        (0x74561032,0x65472130),(0x74562301,0x65473210)]⟩,
     ⟨⟨0x67452301,[252],[(169,252),(166,252),(89,252),(86,252)],[],[]⟩,
       [(0x45670123,0x65471320),(0x45671032,0x65472130),(0x45672301,0x65473210),(0x67450123,0x54761320),
        (0x67451032,0x54762130),(0x67452301,0x54763210)]⟩,
     ⟨⟨0x73526401,[3],[(102,92),(241,0)],[],[]⟩,
       [(0x16240573,0x47651320),(0x16345072,0x65472130),(0x26140753,0x65471320),(0x26345701,0x47653210),
        (0x36147052,0x47652130),(0x36247501,0x65473210),(0x71520463,0x54761320),(0x71534062,0x76542130),
        (0x72510643,0x76541320),(0x72534601,0x54763210),(0x73516042,0x54762130),(0x73526401,0x76543210)]⟩,
     ⟨⟨0x53726401,[3, 163],[],[],[]⟩,
       [(0x14260573,0x47651320),(0x14365072,0x65472130),(0x24160753,0x65471320),(0x24365701,0x47653210),
        (0x34167052,0x47652130),(0x34267501,0x65473210),(0x51720463,0x54761320),(0x51734062,0x76542130),
        (0x52710643,0x76541320),(0x52734601,0x54763210),(0x53716042,0x54762130),(0x53726401,0x76543210)]⟩,
     ⟨⟨0x35627401,[252],[(89,252),(166,252)],[],[]⟩,
       [(0x12450673,0x47651320),(0x15634072,0x76542130),(0x23456701,0x47653210),(0x25610743,0x76541320),
        (0x31457062,0x47652130),(0x35627401,0x76543210),(0x41270563,0x54761320),(0x42375601,0x54763210),
        (0x43176052,0x54762130),(0x67120453,0x65471320),(0x67234501,0x65473210),(0x67315042,0x65472130)]⟩,
     ⟨⟨0x67502314,[221],[(137,204),(135,204)],[],[]⟩,
       [(0x05641237,0x47652130),(0x05642317,0x47653210),(0x05643127,0x47651320),(0x46071235,0x65472130),
        (0x46072315,0x65473210),(0x46073125,0x65471320),(0x67501234,0x76542130),(0x67502314,0x76543210),
        (0x67503124,0x76541320),(0x70451236,0x54762130),(0x70452316,0x54763210),(0x70453126,0x54761320)]⟩,
     ⟨⟨0x75602314,[125],[(73,108),(71,108)],[],[]⟩,
       [(0x06451237,0x47652130),(0x06452317,0x47653210),(0x06453127,0x47651320),(0x40571236,0x54762130),
        (0x40572316,0x54763210),(0x40573126,0x54761320),(0x67041235,0x65472130),(0x67042315,0x65473210),
        (0x67043125,0x65471320),(0x75601234,0x76542130),(0x75602314,0x76543210),(0x75603124,0x76541320)]⟩,
     ⟨⟨0x56702314,[12, 172],[],[],[]⟩,
       [(0x04561237,0x47652130),(0x04562317,0x47653210),(0x04563127,0x47651320),(0x50741236,0x54762130),
        (0x50742316,0x54763210),(0x50743126,0x54761320),(0x56701234,0x76542130),(0x56702314,0x76543210),
        (0x56703124,0x76541320),(0x74061235,0x65472130),(0x74062315,0x65473210),(0x74063125,0x65471320)]⟩,
     ⟨⟨0x53706124,[238, 166],[],[],[]⟩,
       [(0x04162357,0x47652130),(0x04261537,0x47651320),(0x04365127,0x47653210),(0x14062375,0x65472130),
        (0x24061735,0x65471320),(0x34067125,0x65473210),(0x50712346,0x54762130),(0x50721436,0x54761320),
        (0x50734126,0x54763210),(0x51702364,0x76542130),(0x52701634,0x76541320),(0x53706124,0x76543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_14 : Shape 8 0x17654320 :=
  classified (r:=0) (cs:=
    [⟨⟨0x23456710,[120, 252],[],[],[]⟩,
       [(0x12345670,0x43217650),(0x23456710,0x76543210),(0x34567120,0x32176540),(0x45671230,0x65432170),
        (0x56712340,0x21765430),(0x67123450,0x54321760),(0x71234560,0x17654320)]⟩,
     ⟨⟨0x35627401,[116],[(89,116),(166,116)],[],[]⟩,
       [(0x02451637,0x17654320),(0x14260573,0x54321760),(0x20134756,0x21765430),(0x35627401,0x76543210),
        (0x41072365,0x32176540),(0x53706124,0x43217650),(0x67315042,0x65432170)]⟩,
     ⟨⟨0x52734601,[184],[(209,184),(46,184)],[],[]⟩,
       [(0x04162357,0x17654320),(0x13026475,0x32176540),(0x25610743,0x54321760),(0x31457062,0x65432170),
        (0x40375126,0x21765430),(0x52734601,0x76543210),(0x67201534,0x43217650)]⟩,
     ⟨⟨0x23456701,[120, 252],[],[],[]⟩,
       [(0x01234567,0x17654320),(0x12305674,0x43217650),(0x23456701,0x76543210),(0x34067125,0x32176540),
        (0x45671032,0x65432170),(0x50712346,0x21765430),(0x67120453,0x54321760)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_15 : Shape 8 0x67452301 :=
  classified (r:=0) (cs:=
    [⟨⟨0x75634210,[0, 96],[],[],[]⟩,
       [(0x02543617,0x54012376),(0x03546217,0x54013276),(0x04563217,0x54230176),(0x05643217,0x54320176),
        (0x06143257,0x67320145),(0x06513247,0x67230145),(0x06541237,0x67013245),(0x06543127,0x67012345),
        (0x12543670,0x54012367),(0x13546270,0x54013267),(0x14563270,0x54230167),(0x15643270,0x54320167),
        (0x16043275,0x32670145),(0x16503274,0x32760145),(0x16540273,0x32016745),(0x16543072,0x32017645),
        (0x20543716,0x45012376),(0x21543760,0x45012367),(0x24563710,0x54237601),(0x25643710,0x54327601),
        (0x26345710,0x67324501),(0x26534710,0x67234501),(0x26540713,0x32015476),(0x26541730,0x32015467),
        (0x30547216,0x45013276),(0x31547260,0x45013267),(0x34567210,0x54236701),(0x35647210,0x54326701),
        (0x36247510,0x32674501),(0x36527410,0x32764501),(0x36547012,0x32014576),(0x36547120,0x32014567),
        (0x40573216,0x45230176),(0x41573260,0x45230167),(0x42573610,0x45237601),(0x43576210,0x45236701),
        (0x46073215,0x32540176),(0x46173250,0x32540167),(0x46273510,0x32547601),(0x46375210,0x32546701),
        (0x50743216,0x45320176),(0x51743260,0x45320167),(0x52743610,0x45327601),(0x53746210,0x45326701),
        (0x56703214,0x32450176),(0x56713240,0x32450167),(0x56723410,0x32457601),(0x56734210,0x32456701),
        (0x70143256,0x76320145),(0x70513246,0x76230145),(0x70541236,0x76013245),(0x70543126,0x76012345),
        (0x71043265,0x23670145),(0x71503264,0x23760145),(0x71540263,0x23016745),(0x71543062,0x23017645),
        (0x72345610,0x76324501),(0x72534610,0x76234501),(0x72540613,0x23015476),(0x72541630,0x23015467),
        (0x73246510,0x23674501),(0x73526410,0x23764501),(0x73546012,0x23014576),(0x73546120,0x23014567),
        (0x74063215,0x23540176),(0x74163250,0x23540167),(0x74263510,0x23547601),(0x74365210,0x23546701),
        (0x75603214,0x23450176),(0x75613240,0x23450167),(0x75623410,0x23457601),(0x75634210,0x23456701),
        (0x76023415,0x01542376),(0x76034215,0x01543276),(0x76041235,0x01673245),(0x76043125,0x01672345),
        (0x76123450,0x01542367),(0x76134250,0x01543267),(0x76140253,0x01326745),(0x76143052,0x01327645),
        (0x76203514,0x01452376),(0x76213540,0x01452367),(0x76240513,0x01325476),(0x76241530,0x01325467),
        (0x76305214,0x01453276),(0x76315240,0x01453267),(0x76345012,0x01324576),(0x76345120,0x01324567),
        (0x76501234,0x01763245),(0x76503124,0x01762345),(0x76510243,0x01236745),(0x76513042,0x01237645),
        (0x76520413,0x01235476),(0x76521430,0x01235467),(0x76534012,0x01234576),(0x76534120,0x01234567)]⟩,
     ⟨⟨0x53726410,[0, 160],[],[],[]⟩,
       [(0x02541637,0x54013267),(0x03546127,0x54012367),(0x04163257,0x54320167),(0x05613247,0x54230167),
        (0x12540673,0x32015467),(0x13546072,0x32014567),(0x14063275,0x32540167),(0x15603274,0x32450167),
        (0x20541736,0x45013267),(0x21540763,0x23015467),(0x24365710,0x54326701),(0x25634710,0x54236701),
        (0x30547126,0x45012367),(0x31547062,0x23014567),(0x34267510,0x32546701),(0x35627410,0x32456701),
        (0x40173256,0x45320167),(0x41073265,0x23540167),(0x42375610,0x45326701),(0x43276510,0x23546701),
        (0x50713246,0x45230167),(0x51703264,0x23450167),(0x52734610,0x45236701),(0x53726410,0x23456701),
        (0x76021435,0x01543267),(0x76034125,0x01542367),(0x76120453,0x01325467),(0x76134052,0x01324567),
        (0x76201534,0x01453267),(0x76210543,0x01235467),(0x76305124,0x01452367),(0x76315042,0x01234567)]⟩,
     ⟨⟨0x75643120,[102, 96],[],[],[]⟩,
       [(0x06243517,0x54103276),(0x06345217,0x54102376),(0x06523417,0x54013276),(0x06534217,0x54012376),
        (0x16243570,0x54103267),(0x16345270,0x54102367),(0x16523470,0x54013267),(0x16534270,0x54012367),
        (0x26043715,0x10543276),(0x26143750,0x10543267),(0x26503714,0x10453276),(0x26513740,0x10453267),
        (0x36047215,0x10542376),(0x36147250,0x10542367),(0x36507214,0x10452376),(0x36517240,0x10452367),
        (0x46570213,0x10325476),(0x46571230,0x10325467),(0x46573012,0x10324576),(0x46573120,0x10324567),
        (0x56740213,0x10235476),(0x56741230,0x10235467),(0x56743012,0x10234576),(0x56743120,0x10234567),
        (0x70243516,0x45103276),(0x70345216,0x45102376),(0x70523416,0x45013276),(0x70534216,0x45012376),
        (0x71243560,0x45103267),(0x71345260,0x45102367),(0x71523460,0x45013267),(0x71534260,0x45012367),
        (0x72043615,0x01543276),(0x72143650,0x01543267),(0x72503614,0x01453276),(0x72513640,0x01453267),
        (0x73046215,0x01542376),(0x73146250,0x01542367),(0x73506214,0x01452376),(0x73516240,0x01452367),
        (0x74560213,0x01325476),(0x74561230,0x01325467),(0x74563012,0x01324576),(0x74563120,0x01324567),
        (0x75640213,0x01235476),(0x75641230,0x01235467),(0x75643012,0x01234576),(0x75643120,0x01234567)]⟩,
     ⟨⟨0x75634120,[102, 96],[],[],[]⟩,
       [(0x02143657,0x32670154),(0x02345617,0x54102376),(0x02513647,0x32760154),(0x02534617,0x54012376),
        (0x03146257,0x32671054),(0x03246517,0x54103276),(0x03516247,0x32761054),(0x03526417,0x54013276),
        (0x04263517,0x54230176),(0x04365217,0x54231076),(0x04561237,0x32016754),(0x04563127,0x32017654),
        (0x05623417,0x54320176),(0x05634217,0x54321076),(0x05641237,0x32106754),(0x05643127,0x32107654),
        (0x06123457,0x67320145),(0x06134257,0x67321045),(0x06213547,0x67230145),(0x06241537,0x67103245),
        (0x06315247,0x67231045),(0x06345127,0x67102345),(0x06521437,0x67013245),(0x06534127,0x67012345),
        (0x12043675,0x32670145),(0x12345670,0x54102367),(0x12503674,0x32760145),(0x12534670,0x54012367),
        (0x13046275,0x32671045),(0x13246570,0x54103267),(0x13506274,0x32761045),(0x13526470,0x54013267),
        (0x14263570,0x54230167),(0x14365270,0x54231067),(0x14560273,0x32016745),(0x14563072,0x32017645),
        (0x15623470,0x54320167),(0x15634270,0x54321067),(0x15640273,0x32106745),(0x15643072,0x32107645),
        (0x16023475,0x67320154),(0x16034275,0x67321054),(0x16203574,0x67230154),(0x16240573,0x67103254),
        (0x16305274,0x67231054),(0x16345072,0x67102354),(0x16520473,0x67013254),(0x16534072,0x67012354),
        (0x20143756,0x23670154),(0x20345716,0x45102376),(0x20513746,0x23760154),(0x20534716,0x45012376),
        (0x21043765,0x23670145),(0x21345760,0x45102367),(0x21503764,0x23760145),(0x21534760,0x45012367),
        (0x24063715,0x23540176),(0x24163750,0x23540167),(0x24560713,0x32015476),(0x24561730,0x32015467),
        (0x25603714,0x23450176),(0x25613740,0x23450167),(0x25640713,0x32105476),(0x25641730,0x32105467),
        (0x26034715,0x10543276),(0x26041735,0x10673245),(0x26134750,0x10543267),(0x26140753,0x10673254),
        (0x26305714,0x10453276),(0x26315740,0x10453267),(0x26501734,0x10763245),(0x26510743,0x10763254),
        (0x30147256,0x23671054),(0x30247516,0x45103276),(0x30517246,0x23761054),(0x30527416,0x45013276),
        (0x31047265,0x23671045),(0x31247560,0x45103267),(0x31507264,0x23761045),(0x31527460,0x45013267),
        (0x34067215,0x23541076),(0x34167250,0x23541067),(0x34567012,0x32014576),(0x34567120,0x32014567),
        (0x35607214,0x23451076),(0x35617240,0x23451067),(0x35647012,0x32104576),(0x35647120,0x32104567),
        (0x36027415,0x10542376),(0x36047125,0x10672345),(0x36127450,0x10542367),(0x36147052,0x10672354),
        (0x36207514,0x10452376),(0x36217540,0x10452367),(0x36507124,0x10762345),(0x36517042,0x10762354),
        (0x40273516,0x45230176),(0x40375216,0x45231076),(0x40571236,0x23016754),(0x40573126,0x23017654),
        (0x41273560,0x45230167),(0x41375260,0x45231067),(0x41570263,0x23016745),(0x41573062,0x23017645),
        (0x42073615,0x32540176),(0x42173650,0x32540167),(0x42570613,0x23015476),(0x42571630,0x23015467),
        (0x43076215,0x32541076),(0x43176250,0x32541067),(0x43576012,0x23014576),(0x43576120,0x23014567),
        (0x46071235,0x10326754),(0x46073125,0x10327654),(0x46170253,0x10326745),(0x46173052,0x10327645),
        (0x46270513,0x10325476),(0x46271530,0x10325467),(0x46375012,0x10324576),(0x46375120,0x10324567),
        (0x50723416,0x45320176),(0x50734216,0x45321076),(0x50741236,0x23106754),(0x50743126,0x23107654),
        (0x51723460,0x45320167),(0x51734260,0x45321067),(0x51740263,0x23106745),(0x51743062,0x23107645),
        (0x52703614,0x32450176),(0x52713640,0x32450167),(0x52740613,0x23105476),(0x52741630,0x23105467),
        (0x53706214,0x32451076),(0x53716240,0x32451067),(0x53746012,0x23104576),(0x53746120,0x23104567),
        (0x56701234,0x10236754),(0x56703124,0x10237654),(0x56710243,0x10236745),(0x56713042,0x10237645),
        (0x56720413,0x10235476),(0x56721430,0x10235467),(0x56734012,0x10234576),(0x56734120,0x10234567),
        (0x70123456,0x76320145),(0x70134256,0x76321045),(0x70213546,0x76230145),(0x70241536,0x76103245),
        (0x70315246,0x76231045),(0x70345126,0x76102345),(0x70521436,0x76013245),(0x70534126,0x76012345),
        (0x71023465,0x76320154),(0x71034265,0x76321054),(0x71203564,0x76230154),(0x71240563,0x76103254),
        (0x71305264,0x76231054),(0x71345062,0x76102354),(0x71520463,0x76013254),(0x71534062,0x76012354),
        (0x72034615,0x01543276),(0x72041635,0x01673245),(0x72134650,0x01543267),(0x72140653,0x01673254),
        (0x72305614,0x01453276),(0x72315640,0x01453267),(0x72501634,0x01763245),(0x72510643,0x01763254),
        (0x73026415,0x01542376),(0x73046125,0x01672345),(0x73126450,0x01542367),(0x73146052,0x01672354),
        (0x73206514,0x01452376),(0x73216540,0x01452367),(0x73506124,0x01762345),(0x73516042,0x01762354),
        (0x74061235,0x01326754),(0x74063125,0x01327654),(0x74160253,0x01326745),(0x74163052,0x01327645),
        (0x74260513,0x01325476),(0x74261530,0x01325467),(0x74365012,0x01324576),(0x74365120,0x01324567),
        (0x75601234,0x01236754),(0x75603124,0x01237654),(0x75610243,0x01236745),(0x75613042,0x01237645),
        (0x75620413,0x01235476),(0x75621430,0x01235467),(0x75634012,0x01234576),(0x75634120,0x01234567)]⟩,
     ⟨⟨0x53716042,[255, 160],[],[],[]⟩,
       [(0x02134657,0x54320167),(0x02315647,0x54230167),(0x03126457,0x54321067),(0x03216547,0x54231067),
        (0x04261537,0x54013267),(0x04365127,0x54012367),(0x05621437,0x54103267),(0x05634127,0x54102367),
        (0x12034675,0x32541067),(0x12305674,0x32451067),(0x13026475,0x32540167),(0x13206574,0x32450167),
        (0x14260573,0x32105467),(0x14365072,0x32104567),(0x15620473,0x32015467),(0x15634072,0x32014567),
        (0x20134756,0x45320167),(0x20315746,0x45230167),(0x21034765,0x23541067),(0x21305764,0x23451067),
        (0x24061735,0x01543267),(0x24160753,0x10325467),(0x25601734,0x01453267),(0x25610743,0x10235467),
        (0x30127456,0x45321067),(0x30217546,0x45231067),(0x31027465,0x23540167),(0x31207564,0x23450167),
        (0x34067125,0x01542367),(0x34167052,0x10324567),(0x35607124,0x01452367),(0x35617042,0x10234567),
        (0x40271536,0x45013267),(0x40375126,0x45012367),(0x41270563,0x23105467),(0x41375062,0x23104567),
        (0x42071635,0x10543267),(0x42170653,0x01325467),(0x43076125,0x10542367),(0x43176052,0x01324567),
        (0x50721436,0x45103267),(0x50734126,0x45102367),(0x51720463,0x23015467),(0x51734062,0x23014567),
        (0x52701634,0x10453267),(0x52710643,0x01235467),(0x53706124,0x10452367),(0x53716042,0x01234567)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_16 : Shape 8 0x47652301 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[240],[(160,240),(163,240),(172,240),(175,240),(80,240),(83,240),(92,240),(95,240)],[],[]⟩,
       [(0x45673210,0x65470123),(0x67453210,0x54760123)]⟩,
     ⟨⟨0x56734210,[184, 160],[],[],[]⟩,
       [(0x04563217,0x47650123),(0x14563270,0x47650132),(0x24563710,0x47652301),(0x34567210,0x47653201),
        (0x50743216,0x54760123),(0x51743260,0x54760132),(0x52743610,0x54762301),(0x53746210,0x54763201),
        (0x56703214,0x76540123),(0x56713240,0x76540132),(0x56723410,0x76542301),(0x56734210,0x76543201),
        (0x74063215,0x65470123),(0x74163250,0x65470132),(0x74263510,0x65472301),(0x74365210,0x65473201)]⟩,
     ⟨⟨0x53726410,[232, 160],[],[],[]⟩,
       [(0x04163257,0x65470123),(0x14063275,0x47650123),(0x24365710,0x65472301),(0x34267510,0x47652301),
        (0x50713246,0x76540123),(0x51703264,0x54760123),(0x52734610,0x76542301),(0x53726410,0x54762301)]⟩,
     ⟨⟨0x67543120,[0, 6],[],[],[]⟩,
       [(0x46570213,0x65471032),(0x46571230,0x65471023),(0x46573012,0x65470132),(0x46573120,0x65470123),
        (0x67540213,0x76541032),(0x67541230,0x76541023),(0x67543012,0x76540132),(0x67543120,0x76540123),
        (0x75640213,0x47651032),(0x75641230,0x47651023),(0x75643012,0x47650132),(0x75643120,0x47650123),
        (0x76450213,0x54761032),(0x76451230,0x54761023),(0x76453012,0x54760132),(0x76453120,0x54760123)]⟩,
     ⟨⟨0x56743120,[166, 160],[],[],[]⟩,
       [(0x56740213,0x54761032),(0x56741230,0x54761023),(0x56743012,0x54760132),(0x56743120,0x54760123),
        (0x74560213,0x65471032),(0x74561230,0x65471023),(0x74563012,0x65470132),(0x74563120,0x65470123)]⟩,
     ⟨⟨0x67453120,[240, 246],[],[],[]⟩,
       [(0x45670213,0x65471032),(0x45671230,0x65471023),(0x45673012,0x65470132),(0x45673120,0x65470123),
        (0x67450213,0x54761032),(0x67451230,0x54761023),(0x67453012,0x54760132),(0x67453120,0x54760123)]⟩,
     ⟨⟨0x56734120,[184, 160],[],[],[]⟩,
       [(0x04561237,0x47651023),(0x04563127,0x47650123),(0x14560273,0x47651032),(0x14563072,0x47650132),
        (0x24560713,0x47652301),(0x24561730,0x47652310),(0x34567012,0x47653201),(0x34567120,0x47653210),
        (0x50741236,0x54761023),(0x50743126,0x54760123),(0x51740263,0x54761032),(0x51743062,0x54760132),
        (0x52740613,0x54762301),(0x52741630,0x54762310),(0x53746012,0x54763201),(0x53746120,0x54763210),
        (0x56701234,0x76541023),(0x56703124,0x76540123),(0x56710243,0x76541032),(0x56713042,0x76540132),
        (0x56720413,0x76542301),(0x56721430,0x76542310),(0x56734012,0x76543201),(0x56734120,0x76543210),
        (0x74061235,0x65471023),(0x74063125,0x65470123),(0x74160253,0x65471032),(0x74163052,0x65470132),
        (0x74260513,0x65472301),(0x74261530,0x65472310),(0x74365012,0x65473201),(0x74365120,0x65473210)]⟩,
     ⟨⟨0x53716240,[232, 250],[],[],[]⟩,
       [(0x04263517,0x65470123),(0x04365217,0x65471023),(0x14263570,0x65470132),(0x14365270,0x65471032),
        (0x24063715,0x47650123),(0x24163750,0x47650132),(0x34067215,0x47651023),(0x34167250,0x47651032),
        (0x50723416,0x76540123),(0x50734216,0x76541023),(0x51723460,0x76540132),(0x51734260,0x76541032),
        (0x52703614,0x54760123),(0x52713640,0x54760132),(0x53706214,0x54761023),(0x53716240,0x54761032)]⟩,
     ⟨⟨0x67315042,[0, 5],[],[],[]⟩,
       [(0x02451637,0x54760123),(0x03456127,0x54761023),(0x05621437,0x47652301),(0x05634127,0x47653201),
        (0x12450673,0x54760132),(0x13456072,0x54761032),(0x15620473,0x47652310),(0x15634072,0x47653210),
        (0x20451736,0x54762301),(0x21450763,0x54762310),(0x25601734,0x47650123),(0x25610743,0x47650132),
        (0x30457126,0x54763201),(0x31457062,0x54763210),(0x35607124,0x47651023),(0x35617042,0x47651032),
        (0x40271536,0x65470123),(0x40375126,0x65471023),(0x41270563,0x65470132),(0x41375062,0x65471032),
        (0x42071635,0x65472301),(0x42170653,0x65472310),(0x43076125,0x65473201),(0x43176052,0x65473210),
        (0x67021435,0x76540123),(0x67034125,0x76541023),(0x67120453,0x76540132),(0x67134052,0x76541032),
        (0x67201534,0x76542301),(0x67210543,0x76542310),(0x67305124,0x76543201),(0x67315042,0x76543210)]⟩,
     ⟨⟨0x73516042,[0, 95],[],[],[]⟩,
       [(0x06241537,0x65470123),(0x06345127,0x65471023),(0x16240573,0x65470132),(0x16345072,0x65471032),
        (0x26041735,0x47650123),(0x26140753,0x47650132),(0x36047125,0x47651023),(0x36147052,0x47651032),
        (0x70521436,0x76540123),(0x70534126,0x76541023),(0x71520463,0x76540132),(0x71534062,0x76541032),
        (0x72501634,0x54760123),(0x72510643,0x54760132),(0x73506124,0x54761023),(0x73516042,0x54761032)]⟩,
     ⟨⟨0x53716042,[232, 250],[],[],[]⟩,
       [(0x04261537,0x65470123),(0x04365127,0x65471023),(0x14260573,0x65470132),(0x14365072,0x65471032),
        (0x24061735,0x47650123),(0x24160753,0x47650132),(0x34067125,0x47651023),(0x34167052,0x47651032),
        (0x50721436,0x76540123),(0x50734126,0x76541023),(0x51720463,0x76540132),(0x51734062,0x76541032),
        (0x52701634,0x54760123),(0x52710643,0x54760132),(0x53706124,0x54761023),(0x53716042,0x54761032)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_17 : Shape 8 0x57624301 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67534210,[216],[(144,216),(147,216),(140,216),(143,216),(112,216),(115,216),(108,216),(111,216)],[],[]⟩,
       [(0x56723410,0x32465701),(0x56734210,0x32476501),(0x56742310,0x32457601),(0x67523410,0x43265701),
        (0x67534210,0x43276501),(0x67542310,0x43257601),(0x75623410,0x24365701),(0x75634210,0x24376501),
        (0x75642310,0x24357601)]⟩,
     ⟨⟨0x67452310,[204, 252],[],[],[]⟩,
       [(0x25634710,0x43276501),(0x35627410,0x43265701),(0x45672310,0x43257601),(0x52734610,0x24376501),
        (0x53726410,0x24365701),(0x54762310,0x24357601),(0x67234510,0x32476501),(0x67325410,0x32465701),
        (0x67452310,0x32457601)]⟩,
     ⟨⟨0x34267510,[216, 252],[],[],[]⟩,
       [(0x23456710,0x32465701),(0x34267510,0x24365701),(0x42375610,0x43265701)]⟩,
     ⟨⟨0x67534120,[216, 222],[],[],[]⟩,
       [(0x05623417,0x24365701),(0x05634217,0x24376501),(0x05642317,0x24357601),(0x15623470,0x24365710),
        (0x15634270,0x24376510),(0x15642370,0x24357610),(0x50723416,0x32465701),(0x50734216,0x32476501),
        (0x50742316,0x32457601),(0x51723460,0x32465710),(0x51734260,0x32476510),(0x51742360,0x32457610),
        (0x56702314,0x65724301),(0x56712340,0x65724310),(0x56720413,0x65732401),(0x56721430,0x65732410),
        (0x56734012,0x65743201),(0x56734120,0x65743210),(0x67023415,0x43265701),(0x67034215,0x43276501),
        (0x67042315,0x43257601),(0x67123450,0x43265710),(0x67134250,0x43276510),(0x67142350,0x43257610),
        (0x67502314,0x76524301),(0x67512340,0x76524310),(0x67520413,0x76532401),(0x67521430,0x76532410),
        (0x67534012,0x76543201),(0x67534120,0x76543210),(0x75602314,0x57624301),(0x75612340,0x57624310),
        (0x75620413,0x57632401),(0x75621430,0x57632410),(0x75634012,0x57643201),(0x75634120,0x57643210)]⟩,
     ⟨⟨0x67134052,[216, 250],[],[],[]⟩,
       [(0x05612347,0x57624301),(0x05621437,0x57632401),(0x05634127,0x57643201),(0x15602374,0x24357601),
        (0x15620473,0x24365701),(0x15634072,0x24376501),(0x50712346,0x65724301),(0x50721436,0x65732401),
        (0x50734126,0x65743201),(0x51702364,0x32457601),(0x51720463,0x32465701),(0x51734062,0x32476501),
        (0x67012345,0x76524301),(0x67021435,0x76532401),(0x67034125,0x76543201),(0x67102354,0x43257601),
        (0x67120453,0x43265701),(0x67134052,0x43276501)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_18 : Shape 8 0x27654301 :=
  classified (r:=0) (cs:=
    [⟨⟨0x34567210,[80, 216],[],[],[]⟩,
       [(0x34567210,0x43276501),(0x56723410,0x65432701),(0x72345610,0x54327601)]⟩,
     ⟨⟨0x67452310,[240],[(168,252),(171,252)],[],[]⟩,
       [(0x25634710,0x65432701),(0x67452310,0x54327601)]⟩,
     ⟨⟨0x45672310,[108, 252],[],[],[]⟩,
       [(0x23456710,0x54327601),(0x45672310,0x43276501),(0x67234510,0x65432701)]⟩,
     ⟨⟨0x53726410,[252, 180],[],[],[]⟩,
       [(0x34267510,0x54327601),(0x42375610,0x65432701),(0x53726410,0x43276501)]⟩,
     ⟨⟨0x34567120,[222, 216],[],[],[]⟩,
       [(0x02345617,0x27654301),(0x12345670,0x27654310),(0x34067215,0x43276501),(0x34167250,0x43276510),
        (0x34567012,0x76543201),(0x34567120,0x76543210),(0x50723416,0x32765401),(0x51723460,0x32765410),
        (0x56720413,0x65432701),(0x56721430,0x65432710),(0x72305614,0x54327601),(0x72315640,0x54327610)]⟩,
     ⟨⟨0x74163052,[114, 80],[],[],[]⟩,
       [(0x02513647,0x54327601),(0x06315247,0x27654310),(0x12503674,0x54327610),(0x16305274,0x27654301),
        (0x36047125,0x43276510),(0x36147052,0x43276501),(0x50741236,0x65432701),(0x51740263,0x65432710),
        (0x70521436,0x32765410),(0x71520463,0x32765401),(0x74063125,0x76543201),(0x74163052,0x76543210)]⟩,
     ⟨⟨0x67134052,[216],[(147,216),(108,216)],[],[]⟩,
       [(0x05612347,0x54327601),(0x15602374,0x27654301),(0x20451736,0x65432701),(0x21450763,0x32765401),
        (0x67034125,0x76543201),(0x67134052,0x43276501)]⟩,
     ⟨⟨0x34167052,[216, 250],[],[],[]⟩,
       [(0x02315647,0x54327601),(0x12305674,0x27654301),(0x34067125,0x76543201),(0x34167052,0x43276501),
        (0x50721436,0x65432701),(0x51720463,0x32765401)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_19 : Shape 8 0x37654021 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453120,[198],[(164,246),(163,246)],[],[]⟩,
       [(0x35647012,0x65437102),(0x35647120,0x65437210),(0x35647201,0x65437021),(0x36457012,0x43765102),
        (0x36457120,0x43765210),(0x36457201,0x43765021),(0x67453012,0x76543102),(0x67453120,0x76543210),
        (0x67453201,0x76543021),(0x67534012,0x54376102),(0x67534120,0x54376210),(0x67534201,0x54376021),
        (0x75634012,0x37654102),(0x75634120,0x37654210),(0x75634201,0x37654021)]⟩,
     ⟨⟨0x45673120,[102, 246],[],[],[]⟩,
       [(0x34567012,0x54376102),(0x34567120,0x54376210),(0x34567201,0x54376021),(0x45673012,0x76543102),
        (0x45673120,0x76543210),(0x45673201,0x76543021),(0x56734012,0x43765102),(0x56734120,0x43765210),
        (0x56734201,0x43765021),(0x67345012,0x65437102),(0x67345120,0x65437210),(0x67345201,0x65437021),
        (0x73456012,0x37654102),(0x73456120,0x37654210),(0x73456201,0x37654021)]⟩,
     ⟨⟨0x45672301,[255, 243],[],[],[]⟩,
       [(0x03456127,0x37654102),(0x13456072,0x37654021),(0x23456701,0x37654210),(0x34067125,0x54376102),
        (0x34167052,0x54376021),(0x34267501,0x54376210),(0x45670123,0x76543102),(0x45671032,0x76543021),
        (0x45672301,0x76543210),(0x50734126,0x43765102),(0x51734062,0x43765021),(0x52734601,0x43765210),
        (0x67305124,0x65437102),(0x67315042,0x65437021),(0x67325401,0x65437210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_20 : Shape 8 0x47650321 :=
  classified (r:=0) (cs:=
    [⟨⟨0x67453210,[240],[(160,240),(175,240),(80,240),(95,240)],[],[]⟩,
       [(0x45673210,0x65472103),(0x67453210,0x54762103),(0x76540123,0x21036547),(0x76542301,0x21035476)]⟩,
     ⟨⟨0x67542310,[0],[(136,204)],[],[]⟩,
       [(0x46570213,0x21036547),(0x46572310,0x21037654),(0x46573120,0x21034765),(0x46573201,0x21035476),
        (0x67540213,0x32106547),(0x67542310,0x32107654),(0x67543120,0x32104765),(0x67543201,0x32105476),
        (0x75640213,0x03216547),(0x75642310,0x03217654),(0x75643120,0x03214765),(0x75643201,0x03215476),
        (0x76450213,0x10326547),(0x76452310,0x10327654),(0x76453120,0x10324765),(0x76453201,0x10325476)]⟩,
     ⟨⟨0x56742310,[0, 160],[],[],[]⟩,
       [(0x46571230,0x21035476),(0x46573012,0x21036547),(0x56740213,0x54762103),(0x56742310,0x54763210),
        (0x56743120,0x54760321),(0x56743201,0x54761032),(0x67541230,0x32105476),(0x67543012,0x32106547),
        (0x74560213,0x65472103),(0x74562310,0x65473210),(0x74563120,0x65470321),(0x74563201,0x65471032),
        (0x75641230,0x03215476),(0x75643012,0x03216547),(0x76451230,0x10325476),(0x76453012,0x10326547)]⟩,
     ⟨⟨0x67452310,[240],[(168,252),(88,252)],[],[]⟩,
       [(0x45670213,0x65472103),(0x45672310,0x65473210),(0x45673120,0x65470321),(0x45673201,0x65471032),
        (0x46570123,0x21036547),(0x46572301,0x21035476),(0x67450213,0x54762103),(0x67452310,0x54763210),
        (0x67453120,0x54760321),(0x67453201,0x54761032),(0x67540123,0x32106547),(0x67542301,0x32105476),
        (0x75640123,0x03216547),(0x75642301,0x03215476),(0x76450123,0x10326547),(0x76452301,0x10325476)]⟩,
     ⟨⟨0x36527410,[0],[(24,156),(15,0),(240,0)],[],[]⟩,
       [(0x01543267,0x32106547),(0x06534217,0x21037654),(0x12543670,0x32105476),(0x16503274,0x21036547),
        (0x23546710,0x32104765),(0x26513740,0x21035476),(0x30547216,0x32107654),(0x36527410,0x21034765),
        (0x70143256,0x03216547),(0x71243560,0x03215476),(0x72345610,0x03214765),(0x73046215,0x03217654),
        (0x76013245,0x10326547),(0x76123450,0x10325476),(0x76234510,0x10324765),(0x76305214,0x10327654)]⟩,
     ⟨⟨0x35627410,[0],[(88,252),(79,96)],[],[]⟩,
       [(0x01453267,0x47651032),(0x01542367,0x32106547),(0x05634217,0x76542103),(0x06534127,0x21037654),
        (0x12453670,0x47650321),(0x12540673,0x32105476),(0x15603274,0x76541032),(0x16502374,0x21036547),
        (0x23456710,0x47653210),(0x23546701,0x32104765),(0x25613740,0x76540321),(0x26510743,0x21035476),
        (0x30457216,0x47652103),(0x30547126,0x32107654),(0x35627410,0x76543210),(0x36527401,0x21034765),
        (0x40173256,0x54761032),(0x41273560,0x54760321),(0x42375610,0x54763210),(0x43076215,0x54762103),
        (0x67013245,0x65471032),(0x67123450,0x65470321),(0x67234510,0x65473210),(0x67305214,0x65472103),
        (0x70142356,0x03216547),(0x71240563,0x03215476),(0x72345601,0x03214765),(0x73046125,0x03217654),
        (0x76012345,0x10326547),(0x76120453,0x10325476),(0x76234501,0x10324765),(0x76305124,0x10327654)]⟩,
     ⟨⟨0x56741230,[170, 160],[],[],[]⟩,
       [(0x56741230,0x10325476),(0x56743012,0x10326547),(0x74561230,0x21035476),(0x74563012,0x21036547)]⟩,
     ⟨⟨0x67451230,[240, 250],[],[],[]⟩,
       [(0x45671230,0x65471032),(0x45673012,0x65472103),(0x56740123,0x10326547),(0x56742301,0x10325476),
        (0x67451230,0x54761032),(0x67453012,0x54762103),(0x74560123,0x21036547),(0x74562301,0x21035476)]⟩,
     ⟨⟨0x56721430,[170, 190],[],[],[]⟩,
       [(0x04561237,0x21037654),(0x14563072,0x21036547),(0x24561730,0x21035476),(0x34567012,0x21034765),
        (0x50741236,0x32107654),(0x51743062,0x32106547),(0x52741630,0x32105476),(0x53746012,0x32104765),
        (0x56701234,0x10327654),(0x56713042,0x10326547),(0x56721430,0x10325476),(0x56734012,0x10324765),
        (0x74061235,0x03217654),(0x74163052,0x03216547),(0x74261530,0x03215476),(0x74365012,0x03214765)]⟩,
     ⟨⟨0x67315240,[0],[(143,192),(92,250)],[],[]⟩,
       [(0x02453617,0x54762103),(0x05623417,0x47650321),(0x06142357,0x10327654),(0x06345127,0x32104765),
        (0x13456270,0x54761032),(0x15634270,0x47653210),(0x16042375,0x32107654),(0x16240573,0x10326547),
        (0x20453716,0x54760321),(0x25603714,0x47652103),(0x26140753,0x32106547),(0x26345701,0x10325476),
        (0x31457260,0x54763210),(0x35617240,0x47651032),(0x36047125,0x10324765),(0x36247501,0x32105476),
        (0x40273516,0x65472103),(0x41375260,0x65471032),(0x42073615,0x65470321),(0x43176250,0x65473210),
        (0x67023415,0x76542103),(0x67134250,0x76541032),(0x67203514,0x76540321),(0x67315240,0x76543210),
        (0x70512346,0x21037654),(0x70534126,0x03214765),(0x71502364,0x03217654),(0x71520463,0x21036547),
        (0x72510643,0x03216547),(0x72534601,0x21035476),(0x73506124,0x21034765),(0x73526401,0x03215476)]⟩,
     ⟨⟨0x73516240,[90],[(15,0),(99,90),(156,90),(240,0)],[],[0x20541736,0x24163750,0x31547062,0x34067215,0x50734216,0x51723460,0x76021435,0x76134052]⟩,
       [(0x06243517,0x32105476),(0x16345270,0x10326547),(0x26043715,0x10325476),(0x36147250,0x32106547),
        (0x70523416,0x03215476),(0x71534260,0x21036547),(0x72503614,0x21035476),(0x73516240,0x03216547)]⟩,
     ⟨⟨0x53716240,[90, 160],[],[],[]⟩,
       [(0x04263517,0x65472103),(0x06241537,0x32105476),(0x14365270,0x65471032),(0x16345072,0x10326547),
        (0x24063715,0x47652103),(0x26041735,0x10325476),(0x34167250,0x47651032),(0x36147052,0x32106547),
        (0x50723416,0x76542103),(0x51734260,0x76541032),(0x52703614,0x54762103),(0x53716240,0x54761032),
        (0x70521436,0x03215476),(0x71534062,0x21036547),(0x72501634,0x21035476),(0x73516042,0x03216547)]⟩,
     ⟨⟨0x23516740,[90, 222],[],[],[]⟩,
       [(0x01243567,0x32105476),(0x01534267,0x21036547),(0x06234517,0x10327654),(0x12345670,0x32104765),
        (0x12503674,0x21035476),(0x16305274,0x10326547),(0x23046715,0x32107654),(0x23516740,0x21034765),
        (0x26013745,0x10325476),(0x30147256,0x32106547),(0x30527416,0x21037654),(0x36127450,0x10324765),
        (0x70123456,0x03215476),(0x71234560,0x03214765),(0x72305614,0x03217654),(0x73016245,0x03216547)]⟩,
     ⟨⟨0x67452301,[255],[(170,255),(165,255),(90,255),(85,255)],[],[]⟩,
       [(0x45670123,0x21036547),(0x45672301,0x21035476),(0x67450123,0x10326547),(0x67452301,0x10325476)]⟩,
     ⟨⟨0x53726401,[0, 160],[],[],[]⟩,
       [(0x02451637,0x32105476),(0x04162357,0x47651032),(0x04365127,0x65472103),(0x05621437,0x21037654),
        (0x13456072,0x32104765),(0x14062375,0x65471032),(0x14260573,0x47650321),(0x15634072,0x21036547),
        (0x20451736,0x32107654),(0x24160753,0x65470321),(0x24365701,0x47653210),(0x25601734,0x21035476),
        (0x31457062,0x32106547),(0x34067125,0x47652103),(0x34267501,0x65473210),(0x35617042,0x21034765),
        (0x40271536,0x03215476),(0x41375062,0x03214765),(0x42071635,0x03217654),(0x43176052,0x03216547),
        (0x50712346,0x54761032),(0x50734126,0x76542103),(0x51702364,0x76541032),(0x51720463,0x54760321),
        (0x52710643,0x76540321),(0x52734601,0x54763210),(0x53706124,0x54762103),(0x53726401,0x76543210),
        (0x67021435,0x10325476),(0x67134052,0x10324765),(0x67201534,0x10327654),(0x67315042,0x10326547)]⟩,
     ⟨⟨0x35627401,[255],[(90,255),(165,255)],[],[]⟩,
       [(0x01452367,0x32106547),(0x05634127,0x21037654),(0x12450673,0x32105476),(0x15602374,0x21036547),
        (0x23456701,0x32104765),(0x25610743,0x21035476),(0x30457126,0x32107654),(0x35627401,0x21034765),
        (0x40172356,0x03216547),(0x41270563,0x03215476),(0x42375601,0x03214765),(0x43076125,0x03217654),
        (0x67012345,0x10326547),(0x67120453,0x10325476),(0x67234501,0x10324765),(0x67305124,0x10327654)]⟩,
     ⟨⟨0x53716042,[255, 237],[],[],[]⟩,
       [(0x04261537,0x32105476),(0x14365072,0x10326547),(0x24061735,0x10325476),(0x34167052,0x32106547),
        (0x50721436,0x03215476),(0x51734062,0x21036547),(0x52701634,0x21035476),(0x53716042,0x03216547)]⟩,
     ⟨⟨0x12305674,[255, 238],[],[],[]⟩,
       [(0x01234567,0x10326547),(0x12305674,0x03216547),(0x23016745,0x32106547),(0x30127456,0x21036547)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph8_21 : Shape 8 0x07654321 :=
  classified (r:=0) (cs:=
    [⟨⟨0x52741630,[238, 170],[],[],[]⟩,
       [(0x16305274,0x54321076),(0x30527416,0x65432107),(0x52741630,0x32107654),(0x74163052,0x43210765)]⟩,
     ⟨⟨0x36147250,[136],[(15,136),(60,34),(195,34),(240,136)],[],[0x10243576,0x16520473,0x40375216,0x46571032,0x51743062,0x54760213,0x71325460,0x74261530]⟩,
       [(0x36147250,0x54321076),(0x72503614,0x65432107)]⟩,
     ⟨⟨0x34167250,[136, 216],[],[],[]⟩,
       [(0x12503674,0x43210765),(0x30147256,0x54321076),(0x34167250,0x76543210),(0x36127450,0x10765432),
        (0x36147052,0x32107654),(0x52703614,0x65432107),(0x72305614,0x07654321),(0x72501634,0x21076543)]⟩,
     ⟨⟨0x12345670,[238, 108],[],[],[]⟩,
       [(0x12345670,0x32107654),(0x34567012,0x65432107),(0x56701234,0x54321076),(0x70123456,0x43210765)]⟩,
     ⟨⟨0x35627401,[119],[(90,119),(165,119)],[],[]⟩,
       [(0x02451637,0x07654321),(0x04162357,0x54321076),(0x15602374,0x21076543),(0x30457126,0x32107654),
        (0x35627401,0x76543210),(0x52734601,0x43210765),(0x67134052,0x10765432),(0x67305124,0x65432107)]⟩,
     ⟨⟨0x23456701,[123, 255],[],[],[]⟩,
       [(0x01234567,0x43210765),(0x23456701,0x32107654),(0x45670123,0x65432107),(0x67012345,0x54321076)]⟩,
     ⟨⟨0x34167052,[221, 255],[],[],[]⟩,
       [(0x12305674,0x43210765),(0x30127456,0x54321076),(0x34167052,0x32107654),(0x52701634,0x65432107)]⟩]) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 90000000 in
theorem sized8 : Solved 8 :=
  solve_size (names:=[0x76543210,0x67543210,0x57643210,0x67453210,0x47653210,0x57634210,0x37654210,0x67452310,0x47652310,0x57624310,0x27654310,0x57634120,0x37654120,0x47651320,0x17654320,0x67452301,0x47652301,0x57624301,0x27654301,0x37654021,0x47650321,0x07654321]) (rows:=
    [(0xff, [(0x76543210,0x76543210),(0x67543210,0x54321076),(0x67543210,0x54321760),(0x57643210,0x43210765),
        (0x67543210,0x54327610),(0x67453210,0x32107654),(0x57643210,0x43217650),(0x47653210,0x32107654),
        (0x67543210,0x54376210),(0x67453210,0x32176054),(0x67453210,0x32176540),(0x57634210,0x21043765),
        (0x57643210,0x43276510),(0x57634210,0x21076543),(0x47653210,0x32176540),(0x37654210,0x21076543),
        (0x67543210,0x54763210),(0x67453210,0x32761054),(0x67453210,0x32761540),(0x57634210,0x21430765),
        (0x67453210,0x32765410),(0x67452310,0x10765432),(0x57634210,0x21437650),(0x47652310,0x10327654),
        (0x57643210,0x43765210),(0x57634210,0x21765043),(0x57634210,0x21765430),(0x57624310,0x10765432),
        (0x47653210,0x32765410),(0x47652310,0x10765432),(0x37654210,0x21765430),(0x27654310,0x10765432),
        (0x67543210,0x57643210),(0x67453210,0x37621054),(0x67453210,0x37621540),(0x57634210,0x24310765),
        (0x67453210,0x37625410),(0x67452310,0x17605432),(0x57634210,0x24317650),(0x47652310,0x13207654),
        (0x67453210,0x37654210),(0x67452310,0x17654032),(0x67452310,0x17654320),(0x57634120,0x04321765),
        (0x57634210,0x24376510),(0x57634120,0x04376521),(0x47652310,0x13276540),(0x37654120,0x02176543),
        (0x57643210,0x47653210),(0x57634210,0x27651043),(0x57634210,0x27651430),(0x57624310,0x17650432),
        (0x57634210,0x27654310),(0x57634120,0x07654321),(0x57624310,0x17654320),(0x47651320,0x03217654),
        (0x47653210,0x37654210),(0x47652310,0x17654032),(0x47652310,0x17654320),(0x47651320,0x07654321),
        (0x37654210,0x27654310),(0x37654120,0x07654321),(0x27654310,0x17654320),(0x17654320,0x07654321),
        (0x67543210,0x76543210),(0x67453210,0x76321054),(0x67453210,0x76321540),(0x57634210,0x43210765),
        (0x67453210,0x76325410),(0x67452310,0x76105432),(0x57634210,0x43217650),(0x47652310,0x32107654),
        (0x67453210,0x76354210),(0x67452310,0x76154032),(0x67452310,0x76154320),(0x57634120,0x43021765),
        (0x57634210,0x43276510),(0x57634120,0x43076521),(0x47652310,0x32176540),(0x37654120,0x21076543),
        (0x67453210,0x76543210),(0x67452310,0x76541032),(0x67452310,0x76541320),(0x57634120,0x43210765),
        (0x67452310,0x76543210),(0x67452301,0x76543210),(0x57634120,0x43217650),(0x47652301,0x32107654),
        (0x57634210,0x43765210),(0x57634120,0x43765021),(0x57634120,0x43765210),(0x57624301,0x10765432),
        (0x47652310,0x32765410),(0x47652301,0x32765410),(0x37654120,0x21765430),(0x27654301,0x10765432),
        (0x57643210,0x76543210),(0x57634210,0x76521043),(0x57634210,0x76521430),(0x57624310,0x76510432),
        (0x57634210,0x76524310),(0x57634120,0x76504321),(0x57624310,0x76514320),(0x47651320,0x32107654),
        (0x57634210,0x76543210),(0x57634120,0x76543021),(0x57634120,0x76543210),(0x57624301,0x76510432),
        (0x57624310,0x76543210),(0x57624301,0x76543210),(0x47651320,0x32176540),(0x37654021,0x21076543),
        (0x47653210,0x76543210),(0x47652310,0x76541032),(0x47652310,0x76541320),(0x47651320,0x76540321),
        (0x47652310,0x76543210),(0x47652301,0x76543210),(0x47651320,0x76543210),(0x47650321,0x76543210),
        (0x37654210,0x76543210),(0x37654120,0x76543021),(0x37654120,0x76543210),(0x37654021,0x76543210),
        (0x27654310,0x76543210),(0x27654301,0x76543210),(0x17654320,0x76543210),(0x07654321,0x76543210)])])
    (add_name graph8_0 (
      add_name graph8_1 (
      add_name graph8_2 (
      add_name graph8_3 (
      add_name graph8_4 (
      add_name graph8_5 (
      add_name graph8_6 (
      add_name graph8_7 (
      add_name graph8_8 (
      add_name graph8_9 (
      add_name graph8_10 (
      add_name graph8_11 (
      add_name graph8_12 (
      add_name graph8_13 (
      add_name graph8_14 (
      add_name graph8_15 (
      add_name graph8_16 (
      add_name graph8_17 (
      add_name graph8_18 (
      add_name graph8_19 (
      add_name graph8_20 (
      add_name graph8_21 (no_names))))))))))))))))))))))) (by decide +kernel)

/-! ### 9 ports -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_0 : Shape 9 0x687543210 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_1 : Shape 9 0x587643210 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_2 : Shape 9 0x687453210 :=
  classified (r:=1) (cs:=
    [⟨⟨0x867534210,[0],[(136,192),(137,192),(138,192),(139,192),(140,192),(141,192),(142,192),(143,192),(176,192),(177,192),(178,192),(179,192),(180,192),(181,192),(182,192),(183,192)],[],[]⟩,
       [(0x867043215,0x876450123),(0x867143250,0x876450132),(0x867243510,0x876450312),(0x867345210,0x876453012),
        (0x867503214,0x876540123),(0x867513240,0x876540132),(0x867523410,0x876540312),(0x867534210,0x876543012)]⟩,
     ⟨⟨0x876325410,[60],[(48,0),(49,0),(50,0),(51,0),(12,0),(13,0),(14,0),(15,0),(496,0),(497,0),(498,0),(499,0),(460,0),(461,0),(462,0),(463,0)],[],[]⟩,
       [(0x876013245,0x876540123),(0x876023415,0x876540213),(0x876034215,0x876542013),(0x876103254,0x876450123),
        (0x876123450,0x876540231),(0x876134250,0x876542031),(0x876203514,0x876450213),(0x876213540,0x876450231),
        (0x876234510,0x876542301),(0x876305214,0x876452013),(0x876315240,0x876452031),(0x876325410,0x876452301)]⟩,
     ⟨⟨0x867325410,[60],[(176,192),(177,192),(178,192),(179,192),(140,192),(141,192),(142,192),(143,192)],[],[]⟩,
       [(0x867013245,0x876540123),(0x867023415,0x876540213),(0x867034215,0x876542013),(0x867103254,0x876450123),
        (0x867123450,0x876540231),(0x867134250,0x876542031),(0x867203514,0x876450213),(0x867213540,0x876450231),
        (0x867234510,0x876542301),(0x867305214,0x876452013),(0x867315240,0x876452031),(0x867325410,0x876452301)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_3 : Shape 9 0x487653210 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_4 : Shape 9 0x587634210 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_5 : Shape 9 0x687354210 :=
  classified (r:=1) (cs:=
    [⟨⟨0x867453210,[48],[(160,240),(161,240),(162,240),(163,240),(164,240),(165,240),(166,240),(167,240),(152,240),(153,240),(154,240),(155,240),(156,240),(157,240),(158,240),(159,240)],[],[]⟩,
       [(0x867345210,0x876435012),(0x867453210,0x876543012),(0x867534210,0x876354012)]⟩,
     ⟨⟨0x876452310,[48],[(36,48),(37,48),(38,48),(39,48),(24,48),(25,48),(26,48),(27,48),(484,48),(485,48),(486,48),(487,48),(472,48),(473,48),(474,48),(475,48)],[],[]⟩,
       [(0x876034215,0x876354012),(0x876134250,0x876354021),(0x876234510,0x876354201),(0x876305214,0x876435012),
        (0x876315240,0x876435021),(0x876325410,0x876435201),(0x876450213,0x876543012),(0x876451230,0x876543021),
        (0x876452310,0x876543201)]⟩,
     ⟨⟨0x867452310,[48],[(164,240),(165,240),(166,240),(167,240),(152,240),(153,240),(154,240),(155,240)],[],[]⟩,
       [(0x867034215,0x876354012),(0x867134250,0x876354021),(0x867234510,0x876354201),(0x867305214,0x876435012),
        (0x867315240,0x876435021),(0x867325410,0x876435201),(0x867450213,0x876543012),(0x867451230,0x876543021),
        (0x867452310,0x876543201)]⟩,
     ⟨⟨0x876521430,[20],[(6,0),(7,0),(454,0),(455,0)],[],[]⟩,
       [(0x876013245,0x876435012),(0x876023415,0x876435102),(0x876041235,0x876354021),(0x876042315,0x876354201),
        (0x876103254,0x876435021),(0x876123450,0x876435120),(0x876140253,0x876354012),(0x876142350,0x876354210),
        (0x876203514,0x876435201),(0x876213540,0x876435210),(0x876240513,0x876354102),(0x876241530,0x876354120),
        (0x876501234,0x876543012),(0x876502314,0x876543102),(0x876510243,0x876543021),(0x876512340,0x876543120),
        (0x876520413,0x876543201),(0x876521430,0x876543210)]⟩,
     ⟨⟨0x867521430,[20],[(134,192),(135,192)],[],[]⟩,
       [(0x867013245,0x876435012),(0x867023415,0x876435102),(0x867041235,0x876354021),(0x867042315,0x876354201),
        (0x867103254,0x876435021),(0x867123450,0x876435120),(0x867140253,0x876354012),(0x867142350,0x876354210),
        (0x867203514,0x876435201),(0x867213540,0x876435210),(0x867240513,0x876354102),(0x867241530,0x876354120),
        (0x867501234,0x876543012),(0x867502314,0x876543102),(0x867510243,0x876543021),(0x867512340,0x876543120),
        (0x867520413,0x876543201),(0x867521430,0x876543210)]⟩,
     ⟨⟨0x876210543,[36],[(7,0),(455,0)],[],[]⟩,
       [(0x876012345,0x876543012),(0x876021435,0x876543102),(0x876102354,0x876354102),(0x876120453,0x876435012),
        (0x876201534,0x876354012),(0x876210543,0x876435102)]⟩,
     ⟨⟨0x867210543,[36],[(135,192)],[],[]⟩,
       [(0x867012345,0x876543012),(0x867021435,0x876543102),(0x867102354,0x876354102),(0x867120453,0x876435012),
        (0x867201534,0x876354012),(0x867210543,0x876435102)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_6 : Shape 9 0x387654210 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_7 : Shape 9 0x687452310 :=
  classified (r:=1) (cs:=
    [⟨⟨0x867534210,[0, 24],[],[],[]⟩,
       [(0x867243510,0x876325401),(0x867345210,0x876324501),(0x867523410,0x876235401),(0x867534210,0x876234501)]⟩,
     ⟨⟨0x867543120,[0],[(130,192),(131,192),(140,192),(141,192),(178,192),(179,192),(188,192),(189,192)],[],[]⟩,
       [(0x867043215,0x876234501),(0x867143250,0x876234510),(0x867503214,0x876324501),(0x867513240,0x876324510),
        (0x867540213,0x876452301),(0x867541230,0x876452310),(0x867543012,0x876453201),(0x867543120,0x876453210)]⟩,
     ⟨⟨0x876534120,[0, 24],[],[],[]⟩,
       [(0x876023415,0x876235401),(0x876034215,0x876234501),(0x876123450,0x876235410),(0x876134250,0x876234510),
        (0x876203514,0x876325401),(0x876213540,0x876325410),(0x876240513,0x876452301),(0x876241530,0x876452310),
        (0x876305214,0x876324501),(0x876315240,0x876324510),(0x876345012,0x876453201),(0x876345120,0x876453210),
        (0x876520413,0x876542301),(0x876521430,0x876542310),(0x876534012,0x876543201),(0x876534120,0x876543210)]⟩,
     ⟨⟨0x867534120,[0, 24],[],[],[]⟩,
       [(0x867023415,0x876235401),(0x867034215,0x876234501),(0x867123450,0x876235410),(0x867134250,0x876234510),
        (0x867203514,0x876325401),(0x867213540,0x876325410),(0x867240513,0x876452301),(0x867241530,0x876452310),
        (0x867305214,0x876324501),(0x867315240,0x876324510),(0x867345012,0x876453201),(0x867345120,0x876453210),
        (0x867520413,0x876542301),(0x867521430,0x876542310),(0x867534012,0x876543201),(0x867534120,0x876543210)]⟩,
     ⟨⟨0x876541032,[15],[(12,0),(3,0),(60,0),(51,0),(460,0),(451,0),(508,0),(499,0)],[],[]⟩,
       [(0x876013245,0x876324501),(0x876103254,0x876234501),(0x876540123,0x876453201),(0x876541032,0x876452301)]⟩,
     ⟨⟨0x867541032,[15],[(140,192),(131,192),(188,192),(179,192)],[],[]⟩,
       [(0x867013245,0x876324501),(0x867103254,0x876234501),(0x867540123,0x876453201),(0x867541032,0x876452301)]⟩,
     ⟨⟨0x876513042,[0],[(3,0),(14,0),(49,0),(60,0),(451,0),(462,0),(497,0),(508,0)],[],[]⟩,
       [(0x876041235,0x876452301),(0x876043125,0x876453201),(0x876140253,0x876234501),(0x876143052,0x876235401),
        (0x876501234,0x876542301),(0x876503124,0x876543201),(0x876510243,0x876324501),(0x876513042,0x876325401)]⟩,
     ⟨⟨0x867513042,[0],[(131,192),(142,192),(177,192),(188,192)],[],[]⟩,
       [(0x867041235,0x876452301),(0x867043125,0x876453201),(0x867140253,0x876234501),(0x867143052,0x876235401),
        (0x867501234,0x876542301),(0x867503124,0x876543201),(0x867510243,0x876324501),(0x867513042,0x876325401)]⟩,
     ⟨⟨0x876315042,[0, 40],[],[],[]⟩,
       [(0x876021435,0x876452301),(0x876034125,0x876453201),(0x876120453,0x876234501),(0x876134052,0x876235401),
        (0x876201534,0x876542301),(0x876210543,0x876324501),(0x876305124,0x876543201),(0x876315042,0x876325401)]⟩,
     ⟨⟨0x867315042,[0, 40],[],[],[]⟩,
       [(0x867021435,0x876452301),(0x867034125,0x876453201),(0x867120453,0x876234501),(0x867134052,0x876235401),
        (0x867201534,0x876542301),(0x867210543,0x876324501),(0x867305124,0x876543201),(0x867315042,0x876325401)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_8 : Shape 9 0x487652310 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_9 : Shape 9 0x587624310 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_10 : Shape 9 0x247658310 :=
  classified (r:=1) (cs:=
    [⟨⟨0x867453210,[240],[(160,240),(161,240),(162,240),(163,240),(80,240),(81,240),(82,240),(83,240),(428,240),(429,240),(430,240),(431,240),(348,240),(349,240),(350,240),(351,240)],[],[]⟩,
       [(0x845673210,0x865473201),(0x867453210,0x854763201)]⟩,
     ⟨⟨0x867542310,[0],[(136,204),(137,204),(138,204),(139,204)],[],[]⟩,
       [(0x846572310,0x865473201),(0x867542310,0x876543201),(0x875642310,0x847653201),(0x876452310,0x854763201)]⟩,
     ⟨⟨0x856742310,[0, 160],[],[],[]⟩,
       [(0x856742310,0x854763201),(0x874562310,0x865473201)]⟩,
     ⟨⟨0x867452310,[240],[(168,252),(169,252),(170,252),(171,252),(88,252),(89,252),(90,252),(91,252)],[],[]⟩,
       [(0x845672310,0x865473201),(0x867452310,0x854763201)]⟩,
     ⟨⟨0x836527410,[0],[(24,156),(25,156),(26,156),(27,156),(240,0),(241,0),(242,0),(243,0),(268,0),(269,0),(270,0),(271,0)],[],[]⟩,
       [(0x823546710,0x847653201),(0x836527410,0x876543201),(0x872345610,0x854763201),(0x876234510,0x865473201)]⟩,
     ⟨⟨0x835627410,[0],[(88,252),(89,252),(90,252),(91,252),(332,96),(333,96),(334,96),(335,96)],[],[]⟩,
       [(0x823456710,0x847653201),(0x835627410,0x876543201),(0x842375610,0x854763201),(0x867234510,0x865473201)]⟩,
     ⟨⟨0x867513240,[210],[(130,192),(131,192),(398,192),(399,192)],[],[]⟩,
       [(0x805643217,0x847653201),(0x815643270,0x847653210),(0x846073215,0x865473201),(0x846173250,0x865473210),
        (0x867503214,0x876543201),(0x867513240,0x876543210),(0x870453216,0x854763201),(0x871453260,0x854763210)]⟩,
     ⟨⟨0x875613240,[114],[(66,96),(67,96),(334,96),(335,96)],[],[]⟩,
       [(0x806453217,0x847653201),(0x816453270,0x847653210),(0x840573216,0x854763201),(0x841573260,0x854763210),
        (0x867043215,0x865473201),(0x867143250,0x865473210),(0x875603214,0x876543201),(0x875613240,0x876543210)]⟩,
     ⟨⟨0x856713240,[0, 160],[],[],[]⟩,
       [(0x804563217,0x847653201),(0x814563270,0x847653210),(0x850743216,0x854763201),(0x851743260,0x854763210),
        (0x856703214,0x876543201),(0x856713240,0x876543210),(0x874063215,0x865473201),(0x874163250,0x865473210)]⟩,
     ⟨⟨0x867512340,[210],[(138,204),(139,204)],[],[]⟩,
       [(0x805642317,0x847653201),(0x815642370,0x847653210),(0x846072315,0x865473201),(0x846172350,0x865473210),
        (0x867502314,0x876543201),(0x867512340,0x876543210),(0x870452316,0x854763201),(0x871452360,0x854763210)]⟩,
     ⟨⟨0x875612340,[114],[(74,108),(75,108)],[],[]⟩,
       [(0x806452317,0x847653201),(0x816452370,0x847653210),(0x840572316,0x854763201),(0x841572360,0x854763210),
        (0x867042315,0x865473201),(0x867142350,0x865473210),(0x875602314,0x876543201),(0x875612340,0x876543210)]⟩,
     ⟨⟨0x856712340,[0, 160],[],[],[]⟩,
       [(0x804562317,0x847653201),(0x814562370,0x847653210),(0x850742316,0x854763201),(0x851742360,0x854763210),
        (0x856702314,0x876543201),(0x856712340,0x876543210),(0x874062315,0x865473201),(0x874162350,0x865473210)]⟩,
     ⟨⟨0x836217540,[0],[(240,0),(241,0),(270,0),(271,0)],[],[]⟩,
       [(0x803526417,0x847653201),(0x813526470,0x847653210),(0x820345716,0x854763201),(0x821345760,0x854763210),
        (0x836207514,0x876543201),(0x836217540,0x876543210),(0x872034615,0x865473201),(0x872134650,0x865473210)]⟩,
     ⟨⟨0x867103254,[226],[(131,192),(399,192)],[],[]⟩,
       [(0x801453267,0x854763201),(0x805613247,0x847653210),(0x810453276,0x854763210),(0x815603274,0x847653201),
        (0x840173256,0x865473201),(0x841073265,0x865473210),(0x867013245,0x876543201),(0x867103254,0x876543210)]⟩,
     ⟨⟨0x867102354,[226],[(139,204)],[],[]⟩,
       [(0x801452367,0x854763201),(0x805612347,0x847653210),(0x810452376,0x854763210),(0x815602374,0x847653201),
        (0x840172356,0x865473201),(0x841072365,0x865473210),(0x867012345,0x876543201),(0x867102354,0x876543210)]⟩,
     ⟨⟨0x851703264,[0, 160],[],[],[]⟩,
       [(0x804163257,0x865473201),(0x814063275,0x847653201),(0x850713246,0x876543201),(0x851703264,0x854763201)]⟩,
     ⟨⟨0x851702364,[0, 160],[],[],[]⟩,
       [(0x804162357,0x865473201),(0x814062375,0x847653201),(0x850712346,0x876543201),(0x851702364,0x854763201)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_11 : Shape 9 0x287654310 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_12 : Shape 9 0x587634120 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_13 : Shape 9 0x687354120 :=
  classified (r:=1) (cs:=
    [⟨⟨0x867453210,[48],[(160,240),(161,240),(166,240),(167,240),(152,240),(153,240),(158,240),(159,240)],[],[]⟩,
       [(0x867345210,0x876435120),(0x867453210,0x876543120),(0x867534210,0x876354120)]⟩,
     ⟨⟨0x876452310,[48, 60],[],[],[]⟩,
       [(0x876134250,0x876354120),(0x876234510,0x876354210),(0x876315240,0x876435120),(0x876325410,0x876435210),
        (0x876451230,0x876543120),(0x876452310,0x876543210)]⟩,
     ⟨⟨0x867452310,[48, 60],[],[],[]⟩,
       [(0x867134250,0x876354120),(0x867234510,0x876354210),(0x867315240,0x876435120),(0x867325410,0x876435210),
        (0x867451230,0x876543120),(0x867452310,0x876543210)]⟩,
     ⟨⟨0x876453201,[48],[(33,48),(38,48),(25,48),(30,48),(481,48),(486,48),(473,48),(478,48)],[],[]⟩,
       [(0x876345012,0x876435120),(0x876345201,0x876435210),(0x876453012,0x876543120),(0x876453201,0x876543210),
        (0x876534012,0x876354120),(0x876534201,0x876354210)]⟩,
     ⟨⟨0x867453201,[48],[(161,240),(166,240),(153,240),(158,240)],[],[]⟩,
       [(0x867345012,0x876435120),(0x867345201,0x876435210),(0x867453012,0x876543120),(0x867453201,0x876543210),
        (0x867534012,0x876354120),(0x867534201,0x876354210)]⟩,
     ⟨⟨0x876452301,[48, 60],[],[],[]⟩,
       [(0x876134052,0x876354120),(0x876234501,0x876354210),(0x876315042,0x876435120),(0x876325401,0x876435210),
        (0x876451032,0x876543120),(0x876452301,0x876543210)]⟩,
     ⟨⟨0x867452301,[48, 60],[],[],[]⟩,
       [(0x867134052,0x876354120),(0x867234501,0x876354210),(0x867315042,0x876435120),(0x867325401,0x876435210),
        (0x867451032,0x876543120),(0x867452301,0x876543210)]⟩,
     ⟨⟨0x876450213,[48],[(33,48),(39,48),(24,48),(30,48),(481,48),(487,48),(472,48),(478,48)],[],[]⟩,
       [(0x876034215,0x876354120),(0x876305214,0x876435120),(0x876450213,0x876543120)]⟩,
     ⟨⟨0x867450213,[48],[(161,240),(167,240),(152,240),(158,240)],[],[]⟩,
       [(0x867034215,0x876354120),(0x867305214,0x876435120),(0x867450213,0x876543120)]⟩,
     ⟨⟨0x852710643,[9],[(156,246)],[],[]⟩,
       [(0x831207564,0x876435120),(0x832107654,0x876435210),(0x841072365,0x876354120),(0x842071635,0x876354210),
        (0x851720463,0x876543120),(0x852710643,0x876543210)]⟩,
     ⟨⟨0x824160753,[9],[(154,246)],[],[]⟩,
       [(0x813026475,0x876354120),(0x814260573,0x876543120),(0x815602374,0x876435120),(0x823016745,0x876354210),
        (0x824160753,0x876543210),(0x825601734,0x876435210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_14 : Shape 9 0x387654120 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_15 : Shape 9 0x487651320 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_16 : Shape 9 0x137654820 :=
  classified (r:=1) (cs:=
    [⟨⟨0x867453210,[192],[(160,240),(161,240),(422,240),(423,240)],[],[]⟩,
       [(0x835647210,0x865437210),(0x836457210,0x843765210),(0x867453210,0x876543210),(0x867534210,0x854376210),
        (0x875634210,0x837654210)]⟩,
     ⟨⟨0x845673210,[96, 240],[],[],[]⟩,
       [(0x834567210,0x854376210),(0x845673210,0x876543210),(0x856734210,0x843765210),(0x867345210,0x865437210),
        (0x873456210,0x837654210)]⟩,
     ⟨⟨0x867453120,[192],[(164,246),(165,246)],[],[]⟩,
       [(0x835647120,0x865437210),(0x836457120,0x843765210),(0x867453120,0x876543210),(0x867534120,0x854376210),
        (0x875634120,0x837654210)]⟩,
     ⟨⟨0x845673120,[96, 240],[],[],[]⟩,
       [(0x834567120,0x854376210),(0x845673120,0x876543210),(0x856734120,0x843765210),(0x867345120,0x865437210),
        (0x873456120,0x837654210)]⟩,
     ⟨⟨0x867241530,[192],[(120,192),(121,192),(390,192),(391,192)],[],[]⟩,
       [(0x815623470,0x837654210),(0x826134750,0x854376210),(0x832517640,0x865437210),(0x867241530,0x876543210),
        (0x871452360,0x843765210)]⟩,
     ⟨⟨0x867450213,[249],[(161,240),(423,240)],[],[]⟩,
       [(0x805634217,0x837654210),(0x830457216,0x843765210),(0x835607214,0x865437210),(0x867034215,0x854376210),
        (0x867450213,0x876543210)]⟩,
     ⟨⟨0x845670213,[96, 240],[],[],[]⟩,
       [(0x803456217,0x837654210),(0x834067215,0x854376210),(0x845670213,0x876543210),(0x850734216,0x843765210),
        (0x867305214,0x865437210)]⟩,
     ⟨⟨0x867450123,[249],[(165,246)],[],[]⟩,
       [(0x805634127,0x837654210),(0x830457126,0x843765210),(0x835607124,0x865437210),(0x867034125,0x854376210),
        (0x867450123,0x876543210)]⟩,
     ⟨⟨0x845670123,[96, 240],[],[],[]⟩,
       [(0x803456127,0x837654210),(0x834067125,0x854376210),(0x845670123,0x876543210),(0x850734126,0x843765210),
        (0x867305124,0x865437210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_17 : Shape 9 0x587614320 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_18 : Shape 9 0x187654320 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_19 : Shape 9 0x687452301 :=
  classified (r:=1) (cs:=
    [⟨⟨0x867534210,[0, 24],[],[],[]⟩,
       [(0x867043215,0x876320154),(0x867143250,0x876320145),(0x867243510,0x876325401),(0x867345210,0x876324501),
        (0x867503214,0x876230154),(0x867513240,0x876230145),(0x867523410,0x876235401),(0x867534210,0x876234501),
        (0x867540213,0x876013254),(0x867541230,0x876013245),(0x867543012,0x876012354),(0x867543120,0x876012345)]⟩,
     ⟨⟨0x876534120,[0, 24],[],[],[]⟩,
       [(0x876023415,0x876320154),(0x876034215,0x876321054),(0x876041235,0x876451023),(0x876043125,0x876450123),
        (0x876123450,0x876320145),(0x876134250,0x876321045),(0x876140253,0x876104523),(0x876143052,0x876105423),
        (0x876203514,0x876230154),(0x876213540,0x876230145),(0x876240513,0x876103254),(0x876241530,0x876103245),
        (0x876305214,0x876231054),(0x876315240,0x876231045),(0x876345012,0x876102354),(0x876345120,0x876102345),
        (0x876501234,0x876541023),(0x876503124,0x876540123),(0x876510243,0x876014523),(0x876513042,0x876015423),
        (0x876520413,0x876013254),(0x876521430,0x876013245),(0x876534012,0x876012354),(0x876534120,0x876012345)]⟩,
     ⟨⟨0x867534120,[0, 24],[],[],[]⟩,
       [(0x867023415,0x876320154),(0x867034215,0x876321054),(0x867041235,0x876451023),(0x867043125,0x876450123),
        (0x867123450,0x876320145),(0x867134250,0x876321045),(0x867140253,0x876104523),(0x867143052,0x876105423),
        (0x867203514,0x876230154),(0x867213540,0x876230145),(0x867240513,0x876103254),(0x867241530,0x876103245),
        (0x867305214,0x876231054),(0x867315240,0x876231045),(0x867345012,0x876102354),(0x867345120,0x876102345),
        (0x867501234,0x876541023),(0x867503124,0x876540123),(0x867510243,0x876014523),(0x867513042,0x876015423),
        (0x867520413,0x876013254),(0x867521430,0x876013245),(0x867534012,0x876012354),(0x867534120,0x876012345)]⟩,
     ⟨⟨0x876315042,[0, 40],[],[],[]⟩,
       [(0x876021435,0x876321045),(0x876034125,0x876320145),(0x876120453,0x876103245),(0x876134052,0x876102345),
        (0x876201534,0x876231045),(0x876210543,0x876013245),(0x876305124,0x876230145),(0x876315042,0x876012345)]⟩,
     ⟨⟨0x867315042,[0, 40],[],[],[]⟩,
       [(0x867021435,0x876321045),(0x867034125,0x876320145),(0x867120453,0x876103245),(0x867134052,0x876102345),
        (0x867201534,0x876231045),(0x867210543,0x876013245),(0x867305124,0x876230145),(0x867315042,0x876012345)]⟩,
     ⟨⟨0x853716042,[0, 18],[],[],[]⟩,
       [(0x802134657,0x876102345),(0x802315647,0x876012345),(0x803126457,0x876103245),(0x803216547,0x876013245),
        (0x804261537,0x876231045),(0x804365127,0x876230145),(0x805621437,0x876321045),(0x805634127,0x876320145),
        (0x812034675,0x876102354),(0x812305674,0x876012354),(0x813026475,0x876103254),(0x813206574,0x876013254),
        (0x814260573,0x876231054),(0x814365072,0x876230154),(0x815620473,0x876321054),(0x815634072,0x876320154),
        (0x820134756,0x876014523),(0x820315746,0x876104523),(0x821034765,0x876014532),(0x821305764,0x876104532),
        (0x824061735,0x876234510),(0x824160753,0x876234501),(0x825601734,0x876324510),(0x825610743,0x876324501),
        (0x830127456,0x876015423),(0x830217546,0x876105423),(0x831027465,0x876015432),(0x831207564,0x876105432),
        (0x834067125,0x876235410),(0x834167052,0x876235401),(0x835607124,0x876325410),(0x835617042,0x876325401),
        (0x840271536,0x876450123),(0x840375126,0x876451023),(0x841270563,0x876450132),(0x841375062,0x876451032),
        (0x842071635,0x876452301),(0x842170653,0x876452310),(0x843076125,0x876453201),(0x843176052,0x876453210),
        (0x850721436,0x876540123),(0x850734126,0x876541023),(0x851720463,0x876540132),(0x851734062,0x876541032),
        (0x852701634,0x876542301),(0x852710643,0x876542310),(0x853706124,0x876543201),(0x853716042,0x876543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_20 : Shape 9 0x487652301 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_21 : Shape 9 0x587624301 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_22 : Shape 9 0x247658301 :=
  classified (r:=1) (cs:=
    [⟨⟨0x867453210,[240],[(160,240),(163,240),(80,240),(83,240),(428,240),(431,240),(348,240),(351,240)],[],[]⟩,
       [(0x845673210,0x865473201),(0x867453210,0x854763201)]⟩,
     ⟨⟨0x867542310,[0],[(136,204),(139,204)],[],[]⟩,
       [(0x846572310,0x865473201),(0x867542310,0x876543201),(0x875642310,0x847653201),(0x876452310,0x854763201)]⟩,
     ⟨⟨0x856742310,[0, 160],[],[],[]⟩,
       [(0x856742310,0x854763201),(0x874562310,0x865473201)]⟩,
     ⟨⟨0x867452310,[240],[(168,252),(171,252),(88,252),(91,252)],[],[]⟩,
       [(0x845672310,0x865473201),(0x867452310,0x854763201)]⟩,
     ⟨⟨0x836527410,[0],[(24,156),(27,156),(240,0),(243,0),(268,0),(271,0)],[],[]⟩,
       [(0x823546710,0x847653201),(0x836527410,0x876543201),(0x872345610,0x854763201),(0x876234510,0x865473201)]⟩,
     ⟨⟨0x835627410,[0],[(88,252),(91,252),(332,96),(335,96)],[],[]⟩,
       [(0x823456710,0x847653201),(0x835627410,0x876543201),(0x842375610,0x854763201),(0x867234510,0x865473201)]⟩,
     ⟨⟨0x856713240,[178, 160],[],[],[]⟩,
       [(0x804563217,0x847653201),(0x814563270,0x847653210),(0x850743216,0x854763201),(0x851743260,0x854763210),
        (0x856703214,0x876543201),(0x856713240,0x876543210),(0x874063215,0x865473201),(0x874163250,0x865473210)]⟩,
     ⟨⟨0x856712340,[178, 160],[],[],[]⟩,
       [(0x804562317,0x847653201),(0x814562370,0x847653210),(0x850742316,0x854763201),(0x851742360,0x854763210),
        (0x856702314,0x876543201),(0x856712340,0x876543210),(0x874062315,0x865473201),(0x874162350,0x865473210)]⟩,
     ⟨⟨0x867315042,[0],[(89,255)],[],[]⟩,
       [(0x805634127,0x847653201),(0x815634072,0x847653210),(0x830457126,0x854763201),(0x831457062,0x854763210),
        (0x843076125,0x865473201),(0x843176052,0x865473210),(0x867305124,0x876543201),(0x867315042,0x876543210)]⟩,
     ⟨⟨0x873516042,[0],[(153,95)],[],[]⟩,
       [(0x806345127,0x847653201),(0x816345072,0x847653210),(0x836047125,0x865473201),(0x836147052,0x865473210),
        (0x870534126,0x854763201),(0x871534062,0x854763210),(0x873506124,0x876543201),(0x873516042,0x876543210)]⟩,
     ⟨⟨0x853716042,[178, 160],[],[],[]⟩,
       [(0x804365127,0x847653201),(0x814365072,0x847653210),(0x834067125,0x865473201),(0x834167052,0x865473210),
        (0x850734126,0x854763201),(0x851734062,0x854763210),(0x853706124,0x876543201),(0x853716042,0x876543210)]⟩,
     ⟨⟨0x872510643,[0],[(106,95)],[],[]⟩,
       [(0x806241537,0x847653201),(0x816240573,0x847653210),(0x826041735,0x865473201),(0x826140753,0x865473210),
        (0x870521436,0x854763201),(0x871520463,0x854763210),(0x872501634,0x876543201),(0x872510643,0x876543210)]⟩,
     ⟨⟨0x852710643,[178, 160],[],[],[]⟩,
       [(0x804261537,0x847653201),(0x814260573,0x847653210),(0x824061735,0x865473201),(0x824160753,0x865473210),
        (0x850721436,0x854763201),(0x851720463,0x854763210),(0x852701634,0x876543201),(0x852710643,0x876543210)]⟩,
     ⟨⟨0x825610743,[0],[(170,255)],[],[]⟩,
       [(0x802451637,0x847653201),(0x812450673,0x847653210),(0x825601734,0x876543201),(0x825610743,0x876543210),
        (0x840271536,0x854763201),(0x841270563,0x854763210),(0x867021435,0x865473201),(0x867120453,0x865473210)]⟩,
     ⟨⟨0x851703264,[226, 160],[],[],[]⟩,
       [(0x804163257,0x865473201),(0x814063275,0x847653201),(0x850713246,0x876543201),(0x851703264,0x854763201)]⟩,
     ⟨⟨0x851702364,[226, 160],[],[],[]⟩,
       [(0x804162357,0x865473201),(0x814062375,0x847653201),(0x850712346,0x876543201),(0x851702364,0x854763201)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_23 : Shape 9 0x287654301 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_24 : Shape 9 0x687354021 :=
  classified (r:=1) (cs:=
    [⟨⟨0x876453120,[54],[(36,54),(35,54),(28,54),(27,54),(484,54),(483,54),(476,54),(475,54)],[],[]⟩,
       [(0x876345012,0x876102435),(0x876345120,0x876102543),(0x876345201,0x876102354),(0x876453012,0x876210435),
        (0x876453120,0x876210543),(0x876453201,0x876210354),(0x876534012,0x876021435),(0x876534120,0x876021543),
        (0x876534201,0x876021354)]⟩,
     ⟨⟨0x867453120,[54],[(164,246),(163,246),(156,246),(155,246)],[],[]⟩,
       [(0x867345012,0x876102435),(0x867345120,0x876102543),(0x867345201,0x876102354),(0x867453012,0x876210435),
        (0x867453120,0x876210543),(0x867453201,0x876210354),(0x867534012,0x876021435),(0x867534120,0x876021543),
        (0x867534201,0x876021354)]⟩,
     ⟨⟨0x876452301,[51, 63],[],[],[]⟩,
       [(0x876034125,0x876210543),(0x876134052,0x876210435),(0x876234501,0x876210354),(0x876305124,0x876021543),
        (0x876315042,0x876021435),(0x876325401,0x876021354),(0x876450123,0x876102543),(0x876451032,0x876102435),
        (0x876452301,0x876102354)]⟩,
     ⟨⟨0x867452301,[51, 63],[],[],[]⟩,
       [(0x867034125,0x876210543),(0x867134052,0x876210435),(0x867234501,0x876210354),(0x867305124,0x876021543),
        (0x867315042,0x876021435),(0x867325401,0x876021354),(0x867450123,0x876102543),(0x867451032,0x876102435),
        (0x867452301,0x876102354)]⟩,
     ⟨⟨0x876120453,[54, 63],[],[],[]⟩,
       [(0x876012345,0x876102435),(0x876120453,0x876021435),(0x876201534,0x876210435)]⟩,
     ⟨⟨0x867120453,[54, 63],[],[],[]⟩,
       [(0x867012345,0x876102435),(0x867120453,0x876021435),(0x867201534,0x876210435)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_25 : Shape 9 0x387654021 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_26 : Shape 9 0x027654381 :=
  classified (r:=1) (cs:=
    [⟨⟨0x834567210,[80, 216],[],[],[]⟩,
       [(0x834567210,0x843276510),(0x856723410,0x865432710),(0x872345610,0x854327610)]⟩,
     ⟨⟨0x867452310,[240],[(168,252),(427,252)],[],[]⟩,
       [(0x825634710,0x865432710),(0x867452310,0x854327610)]⟩,
     ⟨⟨0x845672310,[108, 252],[],[],[]⟩,
       [(0x823456710,0x854327610),(0x845672310,0x843276510),(0x867234510,0x865432710)]⟩,
     ⟨⟨0x853726410,[252, 180],[],[],[]⟩,
       [(0x834267510,0x854327610),(0x842375610,0x865432710),(0x853726410,0x843276510)]⟩,
     ⟨⟨0x834567201,[80, 216],[],[],[]⟩,
       [(0x834567201,0x843276510),(0x856723401,0x865432710),(0x872345601,0x854327610)]⟩,
     ⟨⟨0x867452301,[240],[(170,255)],[],[]⟩,
       [(0x825634701,0x865432710),(0x867452301,0x854327610)]⟩,
     ⟨⟨0x845672301,[108, 252],[],[],[]⟩,
       [(0x823456701,0x854327610),(0x845672301,0x843276510),(0x867234501,0x865432710)]⟩,
     ⟨⟨0x853726401,[252, 180],[],[],[]⟩,
       [(0x834267501,0x854327610),(0x842375601,0x865432710),(0x853726401,0x843276510)]⟩,
     ⟨⟨0x834167052,[80, 216],[],[],[]⟩,
       [(0x802315647,0x827654310),(0x812305674,0x854327610),(0x834067125,0x843276510),(0x834167052,0x876543210),
        (0x850721436,0x832765410),(0x851720463,0x865432710)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_27 : Shape 9 0x487650321 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_28 : Shape 9 0x037654821 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph9_29 : Shape 9 0x087654321 :=
  classified (r:=1) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 90000000 in
theorem sized9 : Solved 9 :=
  solve_size (names:=[0x687543210,0x587643210,0x687453210,0x487653210,0x587634210,0x687354210,0x387654210,0x687452310,0x487652310,0x587624310,0x247658310,0x287654310,0x587634120,0x687354120,0x387654120,0x487651320,0x137654820,0x587614320,0x187654320,0x687452301,0x487652301,0x587624301,0x247658301,0x287654301,0x687354021,0x387654021,0x027654381,0x487650321,0x037654821,0x087654321]) (rows:=
    [(0xff, [(0x687543210,0x876543210),(0x687453210,0x876321054),(0x687453210,0x876321540),(0x687354210,0x876210543),
        (0x687453210,0x876325410),(0x687452310,0x876105432),(0x687354210,0x876215430),(0x247658310,0x832107654),
        (0x687453210,0x876354210),(0x687452310,0x876154032),(0x687452310,0x876154320),(0x687354120,0x876021543),
        (0x687354210,0x876254310),(0x687354120,0x876054321),(0x247658310,0x832176540),(0x137654820,0x821076543),
        (0x687453210,0x876543210),(0x687452310,0x876541032),(0x687452310,0x876541320),(0x687354120,0x876210543),
        (0x687452310,0x876543210),(0x687452301,0x876543210),(0x687354120,0x876215430),(0x247658301,0x832107654),
        (0x687354210,0x876543210),(0x687354120,0x876543021),(0x687354120,0x876543210),(0x687354021,0x876543210),
        (0x247658310,0x832765410),(0x247658301,0x832765410),(0x137654820,0x821765430),(0x027654381,0x810765432),
        (0x587643210,0x876543210),(0x587634210,0x876521043),(0x587634210,0x876521430),(0x587624310,0x876510432),
        (0x587634210,0x876524310),(0x587634120,0x876504321),(0x587624310,0x876514320),(0x587614320,0x876504321),
        (0x587634210,0x876543210),(0x587634120,0x876543021),(0x587634120,0x876543210),(0x587624301,0x876510432),
        (0x587624310,0x876543210),(0x587624301,0x876543210),(0x587614320,0x876543210),(0x037654821,0x821076543),
        (0x487653210,0x876543210),(0x487652310,0x876541032),(0x487652310,0x876541320),(0x487651320,0x876540321),
        (0x487652310,0x876543210),(0x487652301,0x876543210),(0x487651320,0x876543210),(0x487650321,0x876543210),
        (0x387654210,0x876543210),(0x387654120,0x876543021),(0x387654120,0x876543210),(0x387654021,0x876543210),
        (0x287654310,0x876543210),(0x287654301,0x876543210),(0x187654320,0x876543210),(0x087654321,0x876543210)]),
     (0x17f, [(0x687543210,0x587643210),(0x687453210,0x387621054),(0x687453210,0x387621540),(0x687354210,0x287610543),
        (0x687453210,0x387625410),(0x687452310,0x187605432),(0x687354210,0x287615430),(0x247658310,0x183207654),
        (0x687453210,0x387654210),(0x687452310,0x187654032),(0x687452310,0x187654320),(0x687354120,0x087621543),
        (0x687354210,0x287654310),(0x687354120,0x087654321),(0x247658310,0x183276540),(0x137654820,0x082176543),
        (0x587643210,0x487653210),(0x587634210,0x287651043),(0x587634210,0x287651430),(0x587624310,0x187650432),
        (0x587634210,0x287654310),(0x587634120,0x087654321),(0x587624310,0x187654320),(0x587614320,0x087654321),
        (0x487653210,0x387654210),(0x487652310,0x187654032),(0x487652310,0x187654320),(0x487651320,0x087654321),
        (0x387654210,0x287654310),(0x387654120,0x087654321),(0x287654310,0x187654320),(0x187654320,0x087654321),
        (0x687543210,0x687543210),(0x687453210,0x687321054),(0x687453210,0x687321540),(0x687354210,0x687210543),
        (0x687453210,0x687325410),(0x687452310,0x687105432),(0x687354210,0x687215430),(0x247658310,0x283107654),
        (0x687453210,0x687354210),(0x687452310,0x687154032),(0x687452310,0x687154320),(0x687354120,0x687021543),
        (0x687354210,0x687254310),(0x687354120,0x687054321),(0x247658310,0x283176540),(0x137654820,0x182076543),
        (0x687453210,0x687543210),(0x687452310,0x687541032),(0x687452310,0x687541320),(0x687354120,0x687210543),
        (0x687452310,0x687543210),(0x687452301,0x687543210),(0x687354120,0x687215430),(0x247658301,0x283107654),
        (0x687354210,0x687543210),(0x687354120,0x687543021),(0x687354120,0x687543210),(0x687354021,0x687543210),
        (0x247658310,0x283765410),(0x247658301,0x283765410),(0x137654820,0x182765430),(0x027654381,0x081765432),
        (0x587643210,0x587643210),(0x587634210,0x587621043),(0x587634210,0x587621430),(0x587624310,0x587610432),
        (0x587634210,0x587624310),(0x587634120,0x587604321),(0x587624310,0x587614320),(0x587614320,0x587604321),
        (0x587634210,0x587643210),(0x587634120,0x587643021),(0x587634120,0x587643210),(0x587624301,0x587610432),
        (0x587624310,0x587643210),(0x587624301,0x587643210),(0x587614320,0x587643210),(0x037654821,0x082176543),
        (0x487653210,0x487653210),(0x487652310,0x487651032),(0x487652310,0x487651320),(0x487651320,0x487650321),
        (0x487652310,0x487653210),(0x487652301,0x487653210),(0x487651320,0x487653210),(0x487650321,0x487653210),
        (0x387654210,0x387654210),(0x387654120,0x387654021),(0x387654120,0x387654210),(0x387654021,0x387654210),
        (0x287654310,0x287654310),(0x287654301,0x287654310),(0x187654320,0x187654320),(0x087654321,0x087654321)]),
     (0x1bf, [(0x687543210,0x548763210),(0x687453210,0x328761054),(0x687453210,0x328761540),(0x687354210,0x218760543),
        (0x687453210,0x328765410),(0x687452310,0x108765432),(0x687354210,0x218765430),(0x247658310,0x108327654),
        (0x587643210,0x438765210),(0x587634210,0x218765043),(0x587634210,0x218765430),(0x587624310,0x108765432),
        (0x487653210,0x328765410),(0x487652310,0x108765432),(0x387654210,0x218765430),(0x287654310,0x108765432),
        (0x687543210,0x568743210),(0x687453210,0x368721054),(0x687453210,0x368721540),(0x687354210,0x268710543),
        (0x687453210,0x368725410),(0x687452310,0x168705432),(0x687354210,0x268715430),(0x247658310,0x128307654),
        (0x687453210,0x368754210),(0x687452310,0x168754032),(0x687452310,0x168754320),(0x687354120,0x068721543),
        (0x687354210,0x268754310),(0x687354120,0x068754321),(0x247658310,0x128376540),(0x137654820,0x018276543),
        (0x587643210,0x458763210),(0x587634210,0x258761043),(0x587634210,0x258761430),(0x587624310,0x158760432),
        (0x587634210,0x258764310),(0x587634120,0x058764321),(0x587624310,0x158764320),(0x587614320,0x058764321),
        (0x487653210,0x348765210),(0x487652310,0x148765032),(0x487652310,0x148765320),(0x487651320,0x048765321),
        (0x387654210,0x238765410),(0x387654120,0x038765421),(0x287654310,0x128765430),(0x187654320,0x018765432),
        (0x687453210,0x548763210),(0x687452310,0x548761032),(0x687452310,0x548761320),(0x687354120,0x218760543),
        (0x687452310,0x548763210),(0x687452301,0x548763210),(0x687354120,0x218765430),(0x247658301,0x108327654),
        (0x587634210,0x438765210),(0x587634120,0x438765021),(0x587634120,0x438765210),(0x587624301,0x108765432),
        (0x487652310,0x328765410),(0x487652301,0x328765410),(0x387654120,0x218765430),(0x287654301,0x108765432),
        (0x687543210,0x768543210),(0x687453210,0x768321054),(0x687453210,0x768321540),(0x687354210,0x768210543),
        (0x687453210,0x768325410),(0x687452310,0x768105432),(0x687354210,0x768215430),(0x247658310,0x328107654),
        (0x687453210,0x768354210),(0x687452310,0x768154032),(0x687452310,0x768154320),(0x687354120,0x768021543),
        (0x687354210,0x768254310),(0x687354120,0x768054321),(0x247658310,0x328176540),(0x137654820,0x218076543),
        (0x687453210,0x768543210),(0x687452310,0x768541032),(0x687452310,0x768541320),(0x687354120,0x768210543),
        (0x687452310,0x768543210),(0x687452301,0x768543210),(0x687354120,0x768215430),(0x247658301,0x328107654),
        (0x687354210,0x768543210),(0x687354120,0x768543021),(0x687354120,0x768543210),(0x687354021,0x768543210),
        (0x247658310,0x328765410),(0x247658301,0x328765410),(0x137654820,0x218765430),(0x027654381,0x108765432),
        (0x587643210,0x658743210),(0x587634210,0x658721043),(0x587634210,0x658721430),(0x587624310,0x658710432),
        (0x587634210,0x658724310),(0x587634120,0x658704321),(0x587624310,0x658714320),(0x587614320,0x658704321),
        (0x587634210,0x658743210),(0x587634120,0x658743021),(0x587634120,0x658743210),(0x587624301,0x658710432),
        (0x587624310,0x658743210),(0x587624301,0x658743210),(0x587614320,0x658743210),(0x037654821,0x108276543),
        (0x487653210,0x548763210),(0x487652310,0x548761032),(0x487652310,0x548761320),(0x487651320,0x548760321),
        (0x487652310,0x548763210),(0x487652301,0x548763210),(0x487651320,0x548763210),(0x487650321,0x548763210),
        (0x387654210,0x438765210),(0x387654120,0x438765021),(0x387654120,0x438765210),(0x387654021,0x438765210),
        (0x287654310,0x328765410),(0x287654301,0x328765410),(0x187654320,0x218765430),(0x087654321,0x108765432)]),
     (0x1df, [(0x687543210,0x543876210),(0x687453210,0x321876054),(0x687453210,0x321876540),(0x687354210,0x210876543),
        (0x587643210,0x432876510),(0x587634210,0x210876543),(0x487653210,0x321876540),(0x387654210,0x210876543),
        (0x687543210,0x546873210),(0x687453210,0x326871054),(0x687453210,0x326871540),(0x687354210,0x216870543),
        (0x687453210,0x326875410),(0x687452310,0x106875432),(0x687354210,0x216875430),(0x247658310,0x102837654),
        (0x587643210,0x435876210),(0x587634210,0x215876043),(0x587634210,0x215876430),(0x587624310,0x105876432),
        (0x487653210,0x324876510),(0x487652310,0x104876532),(0x387654210,0x213876540),(0x287654310,0x102876543),
        (0x687453210,0x354876210),(0x687452310,0x154876032),(0x687452310,0x154876320),(0x687354120,0x021876543),
        (0x587634210,0x243876510),(0x587634120,0x043876521),(0x487652310,0x132876540),(0x387654120,0x021876543),
        (0x687543210,0x576843210),(0x687453210,0x376821054),(0x687453210,0x376821540),(0x687354210,0x276810543),
        (0x687453210,0x376825410),(0x687452310,0x176805432),(0x687354210,0x276815430),(0x247658310,0x132807654),
        (0x687453210,0x376854210),(0x687452310,0x176854032),(0x687452310,0x176854320),(0x687354120,0x076821543),
        (0x687354210,0x276854310),(0x687354120,0x076854321),(0x247658310,0x132876540),(0x137654820,0x021876543),
        (0x587643210,0x465873210),(0x587634210,0x265871043),(0x587634210,0x265871430),(0x587624310,0x165870432),
        (0x587634210,0x265874310),(0x587634120,0x065874321),(0x587624310,0x165874320),(0x587614320,0x065874321),
        (0x487653210,0x354876210),(0x487652310,0x154876032),(0x487652310,0x154876320),(0x487651320,0x054876321),
        (0x387654210,0x243876510),(0x387654120,0x043876521),(0x287654310,0x132876540),(0x187654320,0x021876543),
        (0x687453210,0x543876210),(0x687452310,0x541876032),(0x687452310,0x541876320),(0x687354120,0x210876543),
        (0x587634210,0x432876510),(0x587634120,0x430876521),(0x487652310,0x321876540),(0x387654120,0x210876543),
        (0x687453210,0x546873210),(0x687452310,0x546871032),(0x687452310,0x546871320),(0x687354120,0x216870543),
        (0x687452310,0x546873210),(0x687452301,0x546873210),(0x687354120,0x216875430),(0x247658301,0x102837654),
        (0x587634210,0x435876210),(0x587634120,0x435876021),(0x587634120,0x435876210),(0x587624301,0x105876432),
        (0x487652310,0x324876510),(0x487652301,0x324876510),(0x387654120,0x213876540),(0x287654301,0x102876543),
        (0x687354210,0x543876210),(0x687354120,0x543876021),(0x687354120,0x543876210),(0x687354021,0x543876210),
        (0x587624310,0x432876510),(0x587624301,0x432876510),(0x487651320,0x321876540),(0x387654021,0x210876543),
        (0x587643210,0x765843210),(0x587634210,0x765821043),(0x587634210,0x765821430),(0x587624310,0x765810432),
        (0x587634210,0x765824310),(0x587634120,0x765804321),(0x587624310,0x765814320),(0x587614320,0x765804321),
        (0x587634210,0x765843210),(0x587634120,0x765843021),(0x587634120,0x765843210),(0x587624301,0x765810432),
        (0x587624310,0x765843210),(0x587624301,0x765843210),(0x587614320,0x765843210),(0x037654821,0x210876543),
        (0x487653210,0x654873210),(0x487652310,0x654871032),(0x487652310,0x654871320),(0x487651320,0x654870321),
        (0x487652310,0x654873210),(0x487652301,0x654873210),(0x487651320,0x654873210),(0x487650321,0x654873210),
        (0x387654210,0x543876210),(0x387654120,0x543876021),(0x387654120,0x543876210),(0x387654021,0x543876210),
        (0x287654310,0x432876510),(0x287654301,0x432876510),(0x187654320,0x321876540),(0x087654321,0x210876543)]),
     (0x1ef, [(0x687543210,0x543287610),(0x687453210,0x321087654),(0x587643210,0x432187650),(0x487653210,0x321087654),
        (0x687543210,0x543687210),(0x687453210,0x321687054),(0x687453210,0x321687540),(0x687354210,0x210687543),
        (0x587643210,0x432587610),(0x587634210,0x210587643),(0x487653210,0x321487650),(0x387654210,0x210387654),
        (0x687453210,0x325487610),(0x687452310,0x105487632),(0x587634210,0x214387650),(0x487652310,0x103287654),
        (0x687543210,0x547683210),(0x687453210,0x327681054),(0x687453210,0x327681540),(0x687354210,0x217680543),
        (0x687453210,0x327685410),(0x687452310,0x107685432),(0x687354210,0x217685430),(0x247658310,0x103287654),
        (0x587643210,0x436587210),(0x587634210,0x216587043),(0x587634210,0x216587430),(0x587624310,0x106587432),
        (0x487653210,0x325487610),(0x487652310,0x105487632),(0x387654210,0x214387650),(0x287654310,0x103287654),
        (0x687453210,0x354287610),(0x687452310,0x154087632),(0x587634210,0x243187650),(0x487652310,0x132087654),
        (0x687453210,0x354687210),(0x687452310,0x154687032),(0x687452310,0x154687320),(0x687354120,0x021687543),
        (0x587634210,0x243587610),(0x587634120,0x043587621),(0x487652310,0x132487650),(0x387654120,0x021387654),
        (0x687354210,0x254387610),(0x687354120,0x054387621),(0x587624310,0x143287650),(0x487651320,0x032187654),
        (0x587643210,0x476583210),(0x587634210,0x276581043),(0x587634210,0x276581430),(0x587624310,0x176580432),
        (0x587634210,0x276584310),(0x587634120,0x076584321),(0x587624310,0x176584320),(0x587614320,0x076584321),
        (0x487653210,0x365487210),(0x487652310,0x165487032),(0x487652310,0x165487320),(0x487651320,0x065487321),
        (0x387654210,0x254387610),(0x387654120,0x054387621),(0x287654310,0x143287650),(0x187654320,0x032187654),
        (0x687453210,0x543287610),(0x687452310,0x541087632),(0x587634210,0x432187650),(0x487652310,0x321087654),
        (0x687453210,0x543687210),(0x687452310,0x541687032),(0x687452310,0x541687320),(0x687354120,0x210687543),
        (0x587634210,0x432587610),(0x587634120,0x430587621),(0x487652310,0x321487650),(0x387654120,0x210387654),
        (0x687452310,0x543287610),(0x687452301,0x543287610),(0x587634120,0x432187650),(0x487652301,0x321087654),
        (0x687453210,0x547683210),(0x687452310,0x547681032),(0x687452310,0x547681320),(0x687354120,0x217680543),
        (0x687452310,0x547683210),(0x687452301,0x547683210),(0x687354120,0x217685430),(0x247658301,0x103287654),
        (0x587634210,0x436587210),(0x587634120,0x436587021),(0x587634120,0x436587210),(0x587624301,0x106587432),
        (0x487652310,0x325487610),(0x487652301,0x325487610),(0x387654120,0x214387650),(0x287654301,0x103287654),
        (0x687354210,0x543287610),(0x687354120,0x543087621),(0x587624310,0x432187650),(0x487651320,0x321087654),
        (0x687354210,0x543687210),(0x687354120,0x543687021),(0x687354120,0x543687210),(0x687354021,0x543687210),
        (0x587624310,0x432587610),(0x587624301,0x432587610),(0x487651320,0x321487650),(0x387654021,0x210387654),
        (0x247658310,0x765483210),(0x247658301,0x765483210),(0x587614320,0x432187650),(0x487650321,0x321087654),
        (0x487653210,0x765483210),(0x487652310,0x765481032),(0x487652310,0x765481320),(0x487651320,0x765480321),
        (0x487652310,0x765483210),(0x487652301,0x765483210),(0x487651320,0x765483210),(0x487650321,0x765483210),
        (0x387654210,0x654387210),(0x387654120,0x654387021),(0x387654120,0x654387210),(0x387654021,0x654387210),
        (0x287654310,0x543287610),(0x287654301,0x543287610),(0x187654320,0x432187650),(0x087654321,0x321087654)]),
     (0x1f7, [(0x687543210,0x543218760),(0x587643210,0x432108765),(0x687543210,0x543268710),(0x687453210,0x321068754),
        (0x587643210,0x432158760),(0x487653210,0x321048765),(0x687453210,0x321548760),(0x587634210,0x210438765),
        (0x687543210,0x543768210),(0x687453210,0x321768054),(0x687453210,0x321768540),(0x687354210,0x210768543),
        (0x587643210,0x432658710),(0x587634210,0x210658743),(0x487653210,0x321548760),(0x387654210,0x210438765),
        (0x687453210,0x325418760),(0x587634210,0x214308765),(0x687453210,0x325468710),(0x687452310,0x105468732),
        (0x587634210,0x214358760),(0x487652310,0x103248765),(0x687354210,0x215438760),(0x587624310,0x104328765),
        (0x587643210,0x437658210),(0x587634210,0x217658043),(0x587634210,0x217658430),(0x587624310,0x107658432),
        (0x487653210,0x326548710),(0x487652310,0x106548732),(0x387654210,0x215438760),(0x287654310,0x104328765),
        (0x687453210,0x354218760),(0x587634210,0x243108765),(0x687453210,0x354268710),(0x687452310,0x154068732),
        (0x587634210,0x243158760),(0x487652310,0x132048765),(0x687452310,0x154328760),(0x587634120,0x043218765),
        (0x687453210,0x354768210),(0x687452310,0x154768032),(0x687452310,0x154768320),(0x687354120,0x021768543),
        (0x587634210,0x243658710),(0x587634120,0x043658721),(0x487652310,0x132548760),(0x387654120,0x021438765),
        (0x687354210,0x254318760),(0x587624310,0x143208765),(0x687354210,0x254368710),(0x687354120,0x054368721),
        (0x587624310,0x143258760),(0x487651320,0x032148765),(0x247658310,0x176548320),(0x587614320,0x043218765),
        (0x487653210,0x376548210),(0x487652310,0x176548032),(0x487652310,0x176548320),(0x487651320,0x076548321),
        (0x387654210,0x265438710),(0x387654120,0x065438721),(0x287654310,0x154328760),(0x187654320,0x043218765),
        (0x687453210,0x543218760),(0x587634210,0x432108765),(0x687453210,0x543268710),(0x687452310,0x541068732),
        (0x587634210,0x432158760),(0x487652310,0x321048765),(0x687452310,0x541328760),(0x587634120,0x430218765),
        (0x687453210,0x543768210),(0x687452310,0x541768032),(0x687452310,0x541768320),(0x687354120,0x210768543),
        (0x587634210,0x432658710),(0x587634120,0x430658721),(0x487652310,0x321548760),(0x387654120,0x210438765),
        (0x687452310,0x543218760),(0x587634120,0x432108765),(0x687452310,0x543268710),(0x687452301,0x543268710),
        (0x587634120,0x432158760),(0x487652301,0x321048765),(0x687354120,0x215438760),(0x587624301,0x104328765),
        (0x587634210,0x437658210),(0x587634120,0x437658021),(0x587634120,0x437658210),(0x587624301,0x107658432),
        (0x487652310,0x326548710),(0x487652301,0x326548710),(0x387654120,0x215438760),(0x287654301,0x104328765),
        (0x687354210,0x543218760),(0x587624310,0x432108765),(0x687354210,0x543268710),(0x687354120,0x543068721),
        (0x587624310,0x432158760),(0x487651320,0x321048765),(0x687354120,0x543218760),(0x587624301,0x432108765),
        (0x687354210,0x543768210),(0x687354120,0x543768021),(0x687354120,0x543768210),(0x687354021,0x543768210),
        (0x587624310,0x432658710),(0x587624301,0x432658710),(0x487651320,0x321548760),(0x387654021,0x210438765),
        (0x247658310,0x765418320),(0x587614320,0x432108765),(0x247658310,0x765428310),(0x247658301,0x765428310),
        (0x587614320,0x432158760),(0x487650321,0x321048765),(0x137654820,0x765438210),(0x037654821,0x765438210),
        (0x387654210,0x765438210),(0x387654120,0x765438021),(0x387654120,0x765438210),(0x387654021,0x765438210),
        (0x287654310,0x654328710),(0x287654301,0x654328710),(0x187654320,0x543218760),(0x087654321,0x432108765)]),
     (0x1fb, [(0x687543210,0x543210876),(0x687543210,0x543216870),(0x587643210,0x432105876),(0x687453210,0x321054876),
        (0x687543210,0x543276810),(0x687453210,0x321076854),(0x587643210,0x432165870),(0x487653210,0x321054876),
        (0x687453210,0x321540876),(0x687453210,0x321546870),(0x587634210,0x210435876),(0x687354210,0x210543876),
        (0x587643210,0x432765810),(0x587634210,0x210765843),(0x487653210,0x321654870),(0x387654210,0x210543876),
        (0x687453210,0x325410876),(0x687453210,0x325416870),(0x587634210,0x214305876),(0x687452310,0x105432876),
        (0x687453210,0x325476810),(0x687452310,0x105476832),(0x587634210,0x214365870),(0x487652310,0x103254876),
        (0x687354210,0x215430876),(0x687354210,0x215436870),(0x587624310,0x104325876),(0x247658310,0x107654832),
        (0x487653210,0x327654810),(0x487652310,0x107654832),(0x387654210,0x216543870),(0x287654310,0x105432876),
        (0x687453210,0x354210876),(0x687453210,0x354216870),(0x587634210,0x243105876),(0x687452310,0x154032876),
        (0x687453210,0x354276810),(0x687452310,0x154076832),(0x587634210,0x243165870),(0x487652310,0x132054876),
        (0x687452310,0x154320876),(0x687452310,0x154326870),(0x587634120,0x043215876),(0x687354120,0x021543876),
        (0x587634210,0x243765810),(0x587634120,0x043765821),(0x487652310,0x132654870),(0x387654120,0x021543876),
        (0x687354210,0x254310876),(0x687354210,0x254316870),(0x587624310,0x143205876),(0x687354120,0x054321876),
        (0x687354210,0x254376810),(0x687354120,0x054376821),(0x587624310,0x143265870),(0x487651320,0x032154876),
        (0x247658310,0x176540832),(0x247658310,0x176542830),(0x587614320,0x043215876),(0x137654820,0x076543821),
        (0x387654210,0x276543810),(0x387654120,0x076543821),(0x287654310,0x165432870),(0x187654320,0x054321876),
        (0x687453210,0x543210876),(0x687453210,0x543216870),(0x587634210,0x432105876),(0x687452310,0x541032876),
        (0x687453210,0x543276810),(0x687452310,0x541076832),(0x587634210,0x432165870),(0x487652310,0x321054876),
        (0x687452310,0x541320876),(0x687452310,0x541326870),(0x587634120,0x430215876),(0x687354120,0x210543876),
        (0x587634210,0x432765810),(0x587634120,0x430765821),(0x487652310,0x321654870),(0x387654120,0x210543876),
        (0x687452310,0x543210876),(0x687452310,0x543216870),(0x587634120,0x432105876),(0x687452301,0x543210876),
        (0x687452310,0x543276810),(0x687452301,0x543276810),(0x587634120,0x432165870),(0x487652301,0x321054876),
        (0x687354120,0x215430876),(0x687354120,0x215436870),(0x587624301,0x104325876),(0x247658301,0x107654832),
        (0x487652310,0x327654810),(0x487652301,0x327654810),(0x387654120,0x216543870),(0x287654301,0x105432876),
        (0x687354210,0x543210876),(0x687354210,0x543216870),(0x587624310,0x432105876),(0x687354120,0x543021876),
        (0x687354210,0x543276810),(0x687354120,0x543076821),(0x587624310,0x432165870),(0x487651320,0x321054876),
        (0x687354120,0x543210876),(0x687354120,0x543216870),(0x587624301,0x432105876),(0x687354021,0x543210876),
        (0x587624310,0x432765810),(0x587624301,0x432765810),(0x487651320,0x321654870),(0x387654021,0x210543876),
        (0x247658310,0x765410832),(0x247658310,0x765412830),(0x587614320,0x432105876),(0x247658301,0x765410832),
        (0x247658310,0x765432810),(0x247658301,0x765432810),(0x587614320,0x432165870),(0x487650321,0x321054876),
        (0x137654820,0x765430821),(0x137654820,0x765431820),(0x037654821,0x765430821),(0x027654381,0x765432810),
        (0x287654310,0x765432810),(0x287654301,0x765432810),(0x187654320,0x654321870),(0x087654321,0x543210876)]),
     (0x1fd, [(0x687543210,0x543210687),(0x687543210,0x543217680),(0x587643210,0x432106587),(0x687453210,0x321054687),
        (0x587643210,0x432176580),(0x487653210,0x321065487),(0x687453210,0x321540687),(0x687453210,0x321547680),
        (0x587634210,0x210436587),(0x687354210,0x210543687),(0x487653210,0x321765480),(0x387654210,0x210654387),
        (0x687453210,0x325410687),(0x687453210,0x325417680),(0x587634210,0x214306587),(0x687452310,0x105432687),
        (0x587634210,0x214376580),(0x487652310,0x103265487),(0x687354210,0x215430687),(0x687354210,0x215437680),
        (0x587624310,0x104326587),(0x247658310,0x107654283),(0x387654210,0x217654380),(0x287654310,0x106543287),
        (0x687453210,0x354210687),(0x687453210,0x354217680),(0x587634210,0x243106587),(0x687452310,0x154032687),
        (0x587634210,0x243176580),(0x487652310,0x132065487),(0x687452310,0x154320687),(0x687452310,0x154327680),
        (0x587634120,0x043216587),(0x687354120,0x021543687),(0x487652310,0x132765480),(0x387654120,0x021654387),
        (0x687354210,0x254310687),(0x687354210,0x254317680),(0x587624310,0x143206587),(0x687354120,0x054321687),
        (0x587624310,0x143276580),(0x487651320,0x032165487),(0x247658310,0x176540283),(0x247658310,0x176543280),
        (0x587614320,0x043216587),(0x137654820,0x076543182),(0x287654310,0x176543280),(0x187654320,0x065432187),
        (0x687453210,0x543210687),(0x687453210,0x543217680),(0x587634210,0x432106587),(0x687452310,0x541032687),
        (0x587634210,0x432176580),(0x487652310,0x321065487),(0x687452310,0x541320687),(0x687452310,0x541327680),
        (0x587634120,0x430216587),(0x687354120,0x210543687),(0x487652310,0x321765480),(0x387654120,0x210654387),
        (0x687452310,0x543210687),(0x687452310,0x543217680),(0x587634120,0x432106587),(0x687452301,0x543210687),
        (0x587634120,0x432176580),(0x487652301,0x321065487),(0x687354120,0x215430687),(0x687354120,0x215437680),
        (0x587624301,0x104326587),(0x247658301,0x107654283),(0x387654120,0x217654380),(0x287654301,0x106543287),
        (0x687354210,0x543210687),(0x687354210,0x543217680),(0x587624310,0x432106587),(0x687354120,0x543021687),
        (0x587624310,0x432176580),(0x487651320,0x321065487),(0x687354120,0x543210687),(0x687354120,0x543217680),
        (0x587624301,0x432106587),(0x687354021,0x543210687),(0x487651320,0x321765480),(0x387654021,0x210654387),
        (0x247658310,0x765410283),(0x247658310,0x765413280),(0x587614320,0x432106587),(0x247658301,0x765410283),
        (0x587614320,0x432176580),(0x487650321,0x321065487),(0x137654820,0x765430182),(0x137654820,0x765432180),
        (0x037654821,0x765431082),(0x027654381,0x765432081),(0x187654320,0x765432180),(0x087654321,0x654321087)]),
     (0x1fe, [(0x687543210,0x543210768),(0x587643210,0x432107658),(0x687453210,0x321054768),(0x487653210,0x321076548),
        (0x687453210,0x321540768),(0x587634210,0x210437658),(0x687354210,0x210543768),(0x387654210,0x210765438),
        (0x687453210,0x325410768),(0x587634210,0x214307658),(0x687452310,0x105432768),(0x487652310,0x103276548),
        (0x687354210,0x215430768),(0x587624310,0x104327658),(0x247658310,0x107654328),(0x287654310,0x107654328),
        (0x687453210,0x354210768),(0x587634210,0x243107658),(0x687452310,0x154032768),(0x487652310,0x132076548),
        (0x687452310,0x154320768),(0x587634120,0x043217658),(0x687354120,0x021543768),(0x387654120,0x021765438),
        (0x687354210,0x254310768),(0x587624310,0x143207658),(0x687354120,0x054321768),(0x487651320,0x032176548),
        (0x247658310,0x176540328),(0x587614320,0x043217658),(0x137654820,0x076543218),(0x187654320,0x076543218),
        (0x687453210,0x543210768),(0x587634210,0x432107658),(0x687452310,0x541032768),(0x487652310,0x321076548),
        (0x687452310,0x541320768),(0x587634120,0x430217658),(0x687354120,0x210543768),(0x387654120,0x210765438),
        (0x687452310,0x543210768),(0x587634120,0x432107658),(0x687452301,0x543210768),(0x487652301,0x321076548),
        (0x687354120,0x215430768),(0x587624301,0x104327658),(0x247658301,0x107654328),(0x287654301,0x107654328),
        (0x687354210,0x543210768),(0x587624310,0x432107658),(0x687354120,0x543021768),(0x487651320,0x321076548),
        (0x687354120,0x543210768),(0x587624301,0x432107658),(0x687354021,0x543210768),(0x387654021,0x210765438),
        (0x247658310,0x765410328),(0x587614320,0x432107658),(0x247658301,0x765410328),(0x487650321,0x321076548),
        (0x137654820,0x765430218),(0x037654821,0x765432108),(0x027654381,0x765432108),(0x087654321,0x765432108)])])
    (add_name graph9_0 (
      add_name graph9_1 (
      add_name graph9_2 (
      add_name graph9_3 (
      add_name graph9_4 (
      add_name graph9_5 (
      add_name graph9_6 (
      add_name graph9_7 (
      add_name graph9_8 (
      add_name graph9_9 (
      add_name graph9_10 (
      add_name graph9_11 (
      add_name graph9_12 (
      add_name graph9_13 (
      add_name graph9_14 (
      add_name graph9_15 (
      add_name graph9_16 (
      add_name graph9_17 (
      add_name graph9_18 (
      add_name graph9_19 (
      add_name graph9_20 (
      add_name graph9_21 (
      add_name graph9_22 (
      add_name graph9_23 (
      add_name graph9_24 (
      add_name graph9_25 (
      add_name graph9_26 (
      add_name graph9_27 (
      add_name graph9_28 (
      add_name graph9_29 (no_names))))))))))))))))))))))))))))))) (by decide +kernel)

/-! ### 10 ports -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_0 : Shape 10 0x6497853210 :=
  classified (r:=2) (cs:=
    [⟨⟨0x9867453210,[0],[(160,240),(161,240),(162,240),(163,240),(164,240),(165,240),(166,240),(167,240),(168,240),(169,240),(170,240),(171,240),(172,240),(173,240),(174,240),(175,240)],[],[]⟩,
       [(0x9867453210,0x8954760123)]⟩,
     ⟨⟨0x9845673210,[0],[(160,240),(161,240),(162,240),(163,240),(164,240),(165,240),(166,240),(167,240),(168,240),(169,240),(170,240),(171,240),(172,240),(173,240),(174,240),(175,240),(304,0),(305,0),(306,0),(307,0),(308,0),(309,0),(310,0),(311,0),(312,0),(313,0),(314,0),(315,0),(316,0),(317,0),(318,0),(319,0),(704,0),(705,0),(706,0),(707,0),(708,0),(709,0),(710,0),(711,0),(712,0),(713,0),(714,0),(715,0),(716,0),(717,0),(718,0),(719,0)],[],[]⟩,
       [(0x9845673210,0x8954760123)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_1 : Shape 10 0x4697853210 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_2 : Shape 10 0x5397684210 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_3 : Shape 10 0x3697854210 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_4 : Shape 10 0x6497852310 :=
  classified (r:=2) (cs:=
    [⟨⟨0x9867453210,[0],[(160,240),(161,240),(162,240),(163,240),(172,240),(173,240),(174,240),(175,240)],[],[]⟩,
       [(0x9867453210,0x8954762301)]⟩,
     ⟨⟨0x9845673210,[0],[(160,240),(161,240),(162,240),(163,240),(172,240),(173,240),(174,240),(175,240),(304,0),(305,0),(306,0),(307,0),(316,0),(317,0),(318,0),(319,0),(704,0),(705,0),(706,0),(707,0),(716,0),(717,0),(718,0),(719,0)],[],[]⟩,
       [(0x9845673210,0x8954762301)]⟩,
     ⟨⟨0x8936527410,[0],[(536,924),(537,924),(538,924),(539,924)],[],[]⟩,
       [(0x8926534710,0x9876542301),(0x8936527410,0x9876543201),(0x8972345610,0x8954763201),(0x8973246510,0x8954762301)]⟩,
     ⟨⟨0x9867543120,[0],[(130,192),(131,192),(140,192),(141,192),(434,192),(435,192),(444,192),(445,192)],[],[]⟩,
       [(0x9867540213,0x9876542301),(0x9867541230,0x9876542310),(0x9867543012,0x9876543201),(0x9867543120,0x9876543210),
        (0x9876450213,0x8954762301),(0x9876451230,0x8954762310),(0x9876453012,0x8954763201),(0x9876453120,0x8954763210)]⟩,
     ⟨⟨0x9867453120,[0],[(162,240),(163,240),(172,240),(173,240)],[],[]⟩,
       [(0x9867450213,0x8954762301),(0x9867451230,0x8954762310),(0x9867453012,0x8954763201),(0x9867453120,0x8954763210)]⟩,
     ⟨⟨0x9845673120,[0],[(162,240),(163,240),(172,240),(173,240),(306,0),(307,0),(316,0),(317,0),(706,0),(707,0),(716,0),(717,0)],[],[]⟩,
       [(0x9845670213,0x8954762301),(0x9845671230,0x8954762310),(0x9845673012,0x8954763201),(0x9845673120,0x8954763210)]⟩,
     ⟨⟨0x9876541032,[15],[(12,0),(3,0),(316,0),(307,0),(716,0),(707,0),(1020,0),(1011,0)],[],[]⟩,
       [(0x9876540123,0x8954763201),(0x9876541032,0x8954762301)]⟩,
     ⟨⟨0x9867541032,[15],[(140,192),(131,192),(444,192),(435,192)],[],[]⟩,
       [(0x9867540123,0x9876543201),(0x9867541032,0x9876542301),(0x9876450123,0x8954763201),(0x9876451032,0x8954762301)]⟩,
     ⟨⟨0x9867451032,[15],[(172,240),(163,240)],[],[]⟩,
       [(0x9867450123,0x8954763201),(0x9867451032,0x8954762301)]⟩,
     ⟨⟨0x9845671032,[15],[(172,240),(163,240),(316,0),(307,0),(716,0),(707,0)],[],[]⟩,
       [(0x9845670123,0x8954763201),(0x9845671032,0x8954762301)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_5 : Shape 10 0x4697852310 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_6 : Shape 10 0x4297658310 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_7 : Shape 10 0x5297684310 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_8 : Shape 10 0x2597684310 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_9 : Shape 10 0x2697854310 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_10 : Shape 10 0x5397684120 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_11 : Shape 10 0x3697854120 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_12 : Shape 10 0x6497851320 :=
  classified (r:=2) (cs:=
    [⟨⟨0x9867542310,[12],[(136,204),(137,204),(134,204),(135,204),(440,204),(441,204),(438,204),(439,204)],[],[]⟩,
       [(0x9867541230,0x9876542130),(0x9867542310,0x9876543210),(0x9867543120,0x9876541320),(0x9876451230,0x8954762130),
        (0x9876452310,0x8954763210),(0x9876453120,0x8954761320)]⟩,
     ⟨⟨0x9867452310,[12],[(168,252),(169,252),(166,252),(167,252)],[],[]⟩,
       [(0x9867451230,0x8954762130),(0x9867452310,0x8954763210),(0x9867453120,0x8954761320)]⟩,
     ⟨⟨0x9845672310,[12],[(168,252),(169,252),(166,252),(167,252),(312,12),(313,12),(310,12),(311,12),(712,12),(713,12),(710,12),(711,12)],[],[]⟩,
       [(0x9845671230,0x8954762130),(0x9845672310,0x8954763210),(0x9845673120,0x8954761320)]⟩,
     ⟨⟨0x9876542301,[12],[(9,12),(6,12),(313,12),(310,12),(713,12),(710,12),(1017,12),(1014,12)],[],[]⟩,
       [(0x9876540123,0x8954761320),(0x9876541032,0x8954762130),(0x9876542301,0x8954763210)]⟩,
     ⟨⟨0x9867542301,[12],[(137,204),(134,204),(441,204),(438,204)],[],[]⟩,
       [(0x9867540123,0x9876541320),(0x9867541032,0x9876542130),(0x9867542301,0x9876543210),(0x9876450123,0x8954761320),
        (0x9876451032,0x8954762130),(0x9876452301,0x8954763210)]⟩,
     ⟨⟨0x9867452301,[12],[(169,252),(166,252)],[],[]⟩,
       [(0x9867450123,0x8954761320),(0x9867451032,0x8954762130),(0x9867452301,0x8954763210)]⟩,
     ⟨⟨0x9845672301,[12],[(169,252),(166,252),(313,12),(310,12),(713,12),(710,12)],[],[]⟩,
       [(0x9845670123,0x8954761320),(0x9845671032,0x8954762130),(0x9845672301,0x8954763210)]⟩,
     ⟨⟨0x9835627401,[3],[(166,252)],[],[]⟩,
       [(0x9815634072,0x9876542130),(0x9825610743,0x9876541320),(0x9835627401,0x9876543210),(0x9841270563,0x8954761320),
        (0x9842375601,0x8954763210),(0x9843176052,0x8954762130)]⟩,
     ⟨⟨0x8935627401,[3],[],[],[]⟩,
       [(0x8915634072,0x9876542130),(0x8925610743,0x9876541320),(0x8935627401,0x9876543210),(0x8941270563,0x8954761320),
        (0x8942375601,0x8954763210),(0x8943176052,0x8954762130)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_13 : Shape 10 0x4697851320 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_14 : Shape 10 0x3197654820 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8941072365,[177],[],[],[]⟩,
       [(0x8941072365,0x9876543210)]⟩,
     ⟨⟨0x8913026475,[105],[],[],[]⟩,
       [(0x8913026475,0x9876543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_15 : Shape 10 0x4197658320 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_16 : Shape 10 0x1597684320 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_17 : Shape 10 0x1697854320 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8924163750,[],[],[(1,1),(7,4),(15,4),(29,1),(49,2),(57,2),(89,1),(141,1),(193,1),(269,1),(289,2),(321,1),(515,2),(537,1),(641,1),(891,2),(943,4),(981,1)],[]⟩,
       [(0x8924163750,0x9876543210)]⟩,
     ⟨⟨0x8924160753,[221],[],[],[]⟩,
       [(0x8924160753,0x9876543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_18 : Shape 10 0x6497852301 :=
  classified (r:=2) (cs:=
    [⟨⟨0x9867453210,[0],[(160,240),(163,240),(172,240),(175,240)],[],[]⟩,
       [(0x9867453210,0x8954760123)]⟩,
     ⟨⟨0x9845673210,[0],[(160,240),(163,240),(172,240),(175,240),(304,0),(307,0),(316,0),(319,0),(704,0),(707,0),(716,0),(719,0)],[],[]⟩,
       [(0x9845673210,0x8954760123)]⟩,
     ⟨⟨0x8936527410,[0],[(536,924),(539,924)],[],[]⟩,
       [(0x8906513247,0x9876540123),(0x8916503274,0x9876540132),(0x8926534710,0x9876542301),(0x8936527410,0x9876543201),
        (0x8970143256,0x8954760132),(0x8971043265,0x8954760123),(0x8972345610,0x8954763201),(0x8973246510,0x8954762301)]⟩,
     ⟨⟨0x9867543120,[0, 6],[],[],[]⟩,
       [(0x9867540213,0x9876541032),(0x9867541230,0x9876541023),(0x9867543012,0x9876540132),(0x9867543120,0x9876540123),
        (0x9876450213,0x8954761032),(0x9876451230,0x8954761023),(0x9876453012,0x8954760132),(0x9876453120,0x8954760123)]⟩,
     ⟨⟨0x9867453120,[0, 6],[],[],[]⟩,
       [(0x9867450213,0x8954761032),(0x9867451230,0x8954761023),(0x9867453012,0x8954760132),(0x9867453120,0x8954760123)]⟩,
     ⟨⟨0x9845673120,[0, 6],[],[],[]⟩,
       [(0x9845670213,0x8954761032),(0x9845671230,0x8954761023),(0x9845673012,0x8954760132),(0x9845673120,0x8954760123)]⟩,
     ⟨⟨0x9835617042,[0, 5],[],[],[]⟩,
       [(0x9805621437,0x9876540123),(0x9805634127,0x9876541023),(0x9815620473,0x9876540132),(0x9815634072,0x9876541032),
        (0x9825601734,0x9876542301),(0x9825610743,0x9876542310),(0x9835607124,0x9876543201),(0x9835617042,0x9876543210),
        (0x9840271536,0x8954762301),(0x9840375126,0x8954763201),(0x9841270563,0x8954762310),(0x9841375062,0x8954763210),
        (0x9842071635,0x8954760123),(0x9842170653,0x8954760132),(0x9843076125,0x8954761023),(0x9843176052,0x8954761032)]⟩,
     ⟨⟨0x9813206574,[0],[(169,255),(15,0),(1008,0)],[],[0x1824563790,0x9274163850]⟩,
       [(0x9802315647,0x8954761032),(0x9803216547,0x8954760132),(0x9812305674,0x8954761023),(0x9813206574,0x8954760123),
        (0x9820134756,0x9876540123),(0x9821034765,0x9876540132),(0x9830127456,0x9876541023),(0x9831027465,0x9876541032)]⟩,
     ⟨⟨0x8913206574,[0, 1023],[],[],[]⟩,
       [(0x8902315647,0x8954761032),(0x8903216547,0x8954760132),(0x8912305674,0x8954761023),(0x8913206574,0x8954760123),
        (0x8920134756,0x9876540123),(0x8921034765,0x9876540132),(0x8930127456,0x9876541023),(0x8931027465,0x9876541032)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_19 : Shape 10 0x4697852301 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8913206574,[255, 768],[],[],[]⟩,
       [(0x8902315647,0x8954761032),(0x8903216547,0x8954760132),(0x8912305674,0x8954761023),(0x8913206574,0x8954760123),
        (0x8920134756,0x9876540123),(0x8921034765,0x9876540132),(0x8930127456,0x9876541023),(0x8931027465,0x9876541032)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_20 : Shape 10 0x4297658301 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8914365072,[80, 943],[],[],[]⟩,
       [(0x8904365127,0x9876543201),(0x8914365072,0x9876543210)]⟩,
     ⟨⟨0x8952710643,[160, 863],[],[],[]⟩,
       [(0x8952701634,0x9876543201),(0x8952710643,0x9876543210)]⟩,
     ⟨⟨0x8912305674,[147, 876],[],[],[]⟩,
       [(0x8902315647,0x9876543201),(0x8912305674,0x9876543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_21 : Shape 10 0x5297684301 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_22 : Shape 10 0x2597684301 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_23 : Shape 10 0x2697854301 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8934167052,[216, 807],[],[],[]⟩,
       [(0x8934067125,0x9876543201),(0x8934167052,0x9876543210)]⟩,
     ⟨⟨0x8914365072,[215, 808],[],[],[]⟩,
       [(0x8904365127,0x9876543201),(0x8914365072,0x9876543210)]⟩,
     ⟨⟨0x8931027465,[235, 788],[],[],[]⟩,
       [(0x8930127456,0x9876543201),(0x8931027465,0x9876543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_24 : Shape 10 0x5397684021 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_25 : Shape 10 0x3697854021 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_26 : Shape 10 0x2047659381 :=
  classified (r:=2) (cs:=
    [⟨⟨0x9867453210,[240],[(160,240),(80,240),(419,240),(339,240),(684,240),(604,240),(943,240),(863,240)],[],[]⟩,
       [(0x9845673210,0x8965471032),(0x9867453210,0x8954761032)]⟩,
     ⟨⟨0x9867542310,[0],[(136,204),(395,204)],[],[]⟩,
       [(0x9846572310,0x9865473210),(0x9846573201,0x8965471032),(0x9867542310,0x9876543210),(0x9867543201,0x8976541032),
        (0x9875642310,0x9847653210),(0x9875643201,0x8947651032),(0x9876452310,0x9854763210),(0x9876453201,0x8954761032)]⟩,
     ⟨⟨0x9856742310,[0, 160],[],[],[]⟩,
       [(0x9856742310,0x9854763210),(0x9856743201,0x8954761032),(0x9874562310,0x9865473210),(0x9874563201,0x8965471032)]⟩,
     ⟨⟨0x9867452310,[240],[(168,252),(88,252),(427,252),(347,252)],[],[]⟩,
       [(0x9845672310,0x9865473210),(0x9845673201,0x8965471032),(0x9867452310,0x9854763210),(0x9867453201,0x8954761032)]⟩,
     ⟨⟨0x9836527410,[0],[(24,156),(240,0),(283,156),(499,0),(524,0),(783,0)],[],[]⟩,
       [(0x9801543267,0x8947651032),(0x9816503274,0x8976541032),(0x9823546710,0x9847653210),(0x9836527410,0x9876543210),
        (0x9870143256,0x8954761032),(0x9872345610,0x9854763210),(0x9876013245,0x8965471032),(0x9876234510,0x9865473210)]⟩,
     ⟨⟨0x9835627410,[0],[(88,252),(347,252),(588,96),(847,96)],[],[]⟩,
       [(0x9801453267,0x8947651032),(0x9815603274,0x8976541032),(0x9823456710,0x9847653210),(0x9835627410,0x9876543210),
        (0x9840173256,0x8954761032),(0x9842375610,0x9854763210),(0x9867013245,0x8965471032),(0x9867234510,0x9865473210)]⟩,
     ⟨⟨0x8926513740,[0],[(276,918)],[],[]⟩,
       [(0x8906534217,0x8976541032),(0x8912543670,0x9847653210),(0x8926513740,0x9876543210),(0x8930547216,0x8947651032),
        (0x8971243560,0x9854763210),(0x8973046215,0x8954761032),(0x8976123450,0x9865473210),(0x8976305214,0x8965471032)]⟩,
     ⟨⟨0x8925613740,[0],[(340,1014)],[],[]⟩,
       [(0x8905634217,0x8976541032),(0x8912453670,0x9847653210),(0x8925613740,0x9876543210),(0x8930457216,0x8947651032),
        (0x8941273560,0x9854763210),(0x8943076215,0x8954761032),(0x8967123450,0x9865473210),(0x8967305214,0x8965471032)]⟩,
     ⟨⟨0x8923516740,[0],[(395,204)],[],[]⟩,
       [(0x8901534267,0x8976541032),(0x8912345670,0x9847653210),(0x8916305274,0x8965471032),(0x8923516740,0x9876543210),
        (0x8930147256,0x8947651032),(0x8936127450,0x9865473210),(0x8971234560,0x9854763210),(0x8973016245,0x8954761032)]⟩,
     ⟨⟨0x9876542301,[0],[(10,15),(250,15)],[],[]⟩,
       [(0x9876542301,0x8965471032)]⟩,
     ⟨⟨0x9867542301,[0],[(138,207)],[],[]⟩,
       [(0x9846572301,0x8965471032),(0x9867542301,0x8976541032),(0x9875642301,0x8947651032),(0x9876452301,0x8954761032)]⟩,
     ⟨⟨0x9856742301,[0, 160],[],[],[]⟩,
       [(0x9856742301,0x8954761032),(0x9874562301,0x8965471032)]⟩,
     ⟨⟨0x9867452301,[240],[(170,255),(90,255)],[],[]⟩,
       [(0x9845672301,0x8965471032),(0x9867452301,0x8954761032)]⟩,
     ⟨⟨0x9836527401,[0],[(26,159),(242,3),(526,3)],[],[]⟩,
       [(0x9801542367,0x8947651032),(0x9816502374,0x8976541032),(0x9823546701,0x9847653210),(0x9836527401,0x9876543210),
        (0x9870142356,0x8954761032),(0x9872345601,0x9854763210),(0x9876012345,0x8965471032),(0x9876234501,0x9865473210)]⟩,
     ⟨⟨0x9835627401,[0],[(90,255),(590,99)],[],[]⟩,
       [(0x9801452367,0x8947651032),(0x9815602374,0x8976541032),(0x9823456701,0x9847653210),(0x9835627401,0x9876543210),
        (0x9840172356,0x8954761032),(0x9842375601,0x9854763210),(0x9867012345,0x8965471032),(0x9867234501,0x9865473210)]⟩,
     ⟨⟨0x9876540123,[0],[(10,15),(250,15),(259,0),(499,0),(524,0),(764,0)],[],[]⟩,
       [(0x9876540123,0x8965471032)]⟩,
     ⟨⟨0x9867540123,[0],[(138,207),(387,192),(652,192)],[],[]⟩,
       [(0x9846570123,0x8965471032),(0x9867540123,0x8976541032),(0x9875640123,0x8947651032),(0x9876450123,0x8954761032)]⟩,
     ⟨⟨0x9856740123,[0, 160],[],[],[]⟩,
       [(0x9856740123,0x8954761032),(0x9874560123,0x8965471032)]⟩,
     ⟨⟨0x9867450123,[240],[(170,255),(90,255),(419,240),(339,240),(684,240),(604,240)],[],[]⟩,
       [(0x9845670123,0x8965471032),(0x9867450123,0x8954761032)]⟩,
     ⟨⟨0x9872510643,[0],[(106,95)],[],[]⟩,
       [(0x9806345127,0x8965471032),(0x9816240573,0x9847653210),(0x9826140753,0x9865473210),(0x9836047125,0x8947651032),
        (0x9870534126,0x8976541032),(0x9871520463,0x9854763210),(0x9872510643,0x9876543210),(0x9873506124,0x8954761032)]⟩,
     ⟨⟨0x9852710643,[0, 160],[],[],[]⟩,
       [(0x9804365127,0x8965471032),(0x9814260573,0x9847653210),(0x9824160753,0x9865473210),(0x9834067125,0x8947651032),
        (0x9850734126,0x8976541032),(0x9851720463,0x9854763210),(0x9852710643,0x9876543210),(0x9853706124,0x8954761032)]⟩,
     ⟨⟨0x9825610743,[0],[(170,255)],[],[]⟩,
       [(0x9805634127,0x8976541032),(0x9812450673,0x9847653210),(0x9825610743,0x9876543210),(0x9830457126,0x8947651032),
        (0x9841270563,0x9854763210),(0x9843076125,0x8954761032),(0x9867120453,0x9865473210),(0x9867305124,0x8965471032)]⟩,
     ⟨⟨0x8925610743,[0],[],[],[]⟩,
       [(0x8905634127,0x8976541032),(0x8912450673,0x9847653210),(0x8925610743,0x9876543210),(0x8930457126,0x8947651032),
        (0x8941270563,0x9854763210),(0x8943076125,0x8954761032),(0x8967120453,0x9865473210),(0x8967305124,0x8965471032)]⟩,
     ⟨⟨0x8972305614,[0],[(331,108)],[],[]⟩,
       [(0x8901243567,0x8965471032),(0x8906234517,0x9847653210),(0x8912503674,0x8954761032),(0x8923046715,0x9865473210),
        (0x8926013745,0x8947651032),(0x8930527416,0x9854763210),(0x8970123456,0x8976541032),(0x8972305614,0x9876543210)]⟩,
     ⟨⟨0x9812305674,[0],[(240,0),(90,255),(331,108),(542,147),(783,0)],[],[]⟩,
       [(0x9801234567,0x8965471032),(0x9812305674,0x8954761032),(0x9823016745,0x8947651032),(0x9830127456,0x8976541032)]⟩,
     ⟨⟨0x8912305674,[0, 1023],[],[],[]⟩,
       [(0x8901234567,0x8965471032),(0x8912305674,0x8954761032),(0x8923016745,0x8947651032),(0x8930127456,0x8976541032)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_27 : Shape 10 0x2097654381 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8952741630,[68],[(451,160)],[],[]⟩,
       [(0x8952741630,0x9876543210)]⟩,
     ⟨⟨0x8952701634,[68, 955],[],[],[]⟩,
       [(0x8952701634,0x9876543210)]⟩,
     ⟨⟨0x8930527416,[136],[(283,20)],[],[]⟩,
       [(0x8930527416,0x9876543210)]⟩,
     ⟨⟨0x8930457126,[136],[],[],[]⟩,
       [(0x8930457126,0x9876543210)]⟩,
     ⟨⟨0x8950721436,[180, 843],[],[],[]⟩,
       [(0x8950721436,0x9876543210)]⟩,
     ⟨⟨0x8930127456,[136, 887],[],[],[]⟩,
       [(0x8930127456,0x9876543210)]⟩,
     ⟨⟨0x8902451637,[68],[],[],[]⟩,
       [(0x8902451637,0x9876543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_28 : Shape 10 0x4697850321 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8912305674,[255, 768],[],[],[]⟩,
       [(0x8901234567,0x8954762103),(0x8912305674,0x8954761032),(0x8923016745,0x9876542103),(0x8930127456,0x9876541032)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_29 : Shape 10 0x3097654821 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_30 : Shape 10 0x4097658321 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8914365072,[85, 938],[],[],[]⟩,
       [(0x8914365072,0x8932107654)]⟩,
     ⟨⟨0x8950721436,[170, 853],[],[],[]⟩,
       [(0x8950721436,0x8932107654)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_31 : Shape 10 0x0497658321 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8914365072,[170, 853],[],[],[]⟩,
       [(0x8914365072,0x8932107654)]⟩,
     ⟨⟨0x8950721436,[85, 938],[],[],[]⟩,
       [(0x8950721436,0x8932107654)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_32 : Shape 10 0x0597684321 :=
  classified (r:=2) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph10_33 : Shape 10 0x0697854321 :=
  classified (r:=2) (cs:=
    [⟨⟨0x8934167052,[221, 802],[],[],[]⟩,
       [(0x8934167052,0x9876543210)]⟩,
     ⟨⟨0x8914365072,[210, 813],[],[],[]⟩,
       [(0x8914365072,0x9876543210)]⟩,
     ⟨⟨0x8912305674,[238, 785],[],[],[]⟩,
       [(0x8912305674,0x9876543210)]⟩,
     ⟨⟨0x8914062375,[210],[],[],[]⟩,
       [(0x8914062375,0x9876543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 90000000 in
theorem sized10 : Solved 10 :=
  solve_size (names:=[0x6497853210,0x4697853210,0x5397684210,0x3697854210,0x6497852310,0x4697852310,0x4297658310,0x5297684310,0x2597684310,0x2697854310,0x5397684120,0x3697854120,0x6497851320,0x4697851320,0x3197654820,0x4197658320,0x1597684320,0x1697854320,0x6497852301,0x4697852301,0x4297658301,0x5297684301,0x2597684301,0x2697854301,0x5397684021,0x3697854021,0x2047659381,0x2097654381,0x4697850321,0x3097654821,0x4097658321,0x0497658321,0x0597684321,0x0697854321]) (rows:=
    [(0xff, []),
     (0x17f, []),
     (0x27f, []),
     (0x1bf, [(0x6497853210,0x9768543210),(0x6497852310,0x9768541032),(0x6497852310,0x9768541320),(0x6497851320,0x9768540321),
        (0x6497852310,0x9768543210),(0x6497852301,0x9768543210),(0x6497851320,0x9768543210),(0x2047659381,0x9328107654),
        (0x5397684210,0x8439765210),(0x5397684120,0x8439765021),(0x5397684120,0x8439765210),(0x5397684021,0x8439765210),
        (0x4297658310,0x8329765410),(0x4297658301,0x8329765410),(0x3197654820,0x8219765430),(0x2097654381,0x8109765432),
        (0x4697853210,0x9768543210),(0x4697852310,0x9768541032),(0x4697852310,0x9768541320),(0x4697851320,0x9768540321),
        (0x4697852310,0x9768543210),(0x4697852301,0x9768543210),(0x4697851320,0x9768543210),(0x4697850321,0x9768543210),
        (0x3697854210,0x9768543210),(0x3697854120,0x9768543021),(0x3697854120,0x9768543210),(0x3697854021,0x9768543210),
        (0x2697854310,0x9768543210),(0x2697854301,0x9768543210),(0x1697854320,0x9768543210),(0x0697854321,0x9768543210)]),
     (0x2bf, [(0x6497853210,0x6978543210),(0x6497852310,0x6978541032),(0x6497852310,0x6978541320),(0x6497851320,0x6978540321),
        (0x6497852310,0x6978543210),(0x6497852301,0x6978543210),(0x6497851320,0x6978543210),(0x2047659381,0x2938107654),
        (0x5397684210,0x3849765210),(0x5397684120,0x3849765021),(0x5397684120,0x3849765210),(0x5397684021,0x3849765210),
        (0x4297658310,0x2839765410),(0x4297658301,0x2839765410),(0x3197654820,0x1829765430),(0x2097654381,0x0819765432)]),
     (0x33f, [(0x6497853210,0x7698543210),(0x6497852310,0x7698541032),(0x6497852310,0x7698541320),(0x6497851320,0x7698540321),
        (0x6497852310,0x7698543210),(0x6497852301,0x7698543210),(0x6497851320,0x7698543210),(0x2047659381,0x3298107654),
        (0x5397684210,0x4389765210),(0x5397684120,0x4389765021),(0x5397684120,0x4389765210),(0x5397684021,0x4389765210),
        (0x4297658310,0x3289765410),(0x4297658301,0x3289765410),(0x3197654820,0x2189765430),(0x2097654381,0x1089765432)]),
     (0x1df, [(0x6497853210,0x9763854210),(0x6497852310,0x9761854032),(0x6497852310,0x9761854320),(0x6497851320,0x9760854321),
        (0x5397684210,0x8432976510),(0x5397684120,0x8430976521),(0x4297658310,0x8321976540),(0x3197654820,0x8210976543),
        (0x6497853210,0x9764853210),(0x6497852310,0x9764851032),(0x6497852310,0x9764851320),(0x6497851320,0x9764850321),
        (0x6497852310,0x9764853210),(0x6497852301,0x9764853210),(0x6497851320,0x9764853210),(0x2047659381,0x9320817654),
        (0x5397684210,0x8435976210),(0x5397684120,0x8435976021),(0x5397684120,0x8435976210),(0x5397684021,0x8435976210),
        (0x4297658310,0x8324976510),(0x4297658301,0x8324976510),(0x3197654820,0x8213976540),(0x2097654381,0x8102976543),
        (0x5397684210,0x9765843210),(0x5397684120,0x9765843021),(0x5397684120,0x9765843210),(0x5397684021,0x9765843210),
        (0x5297684310,0x9765843210),(0x5297684301,0x9765843210),(0x4197658320,0x8321976540),(0x3097654821,0x8210976543),
        (0x3697854210,0x8543976210),(0x3697854120,0x8543976021),(0x3697854120,0x8543976210),(0x3697854021,0x8543976210),
        (0x2597684310,0x9765843210),(0x2597684301,0x9765843210),(0x1597684320,0x9765843210),(0x0597684321,0x9765843210)]),
     (0x2df, [(0x6497853210,0x3976854210),(0x6497852310,0x1976854032),(0x6497852310,0x1976854320),(0x6497851320,0x0976854321),
        (0x5397684210,0x2843976510),(0x5397684120,0x0843976521),(0x4297658310,0x1832976540),(0x3197654820,0x0821976543),
        (0x4697853210,0x3976854210),(0x4697852310,0x1976854032),(0x4697852310,0x1976854320),(0x4697851320,0x0976854321),
        (0x3697854210,0x2976854310),(0x3697854120,0x0976854321),(0x2697854310,0x1976854320),(0x1697854320,0x0976854321),
        (0x6497853210,0x6973854210),(0x6497852310,0x6971854032),(0x6497852310,0x6971854320),(0x6497851320,0x6970854321),
        (0x5397684210,0x3842976510),(0x5397684120,0x3840976521),(0x4297658310,0x2831976540),(0x3197654820,0x1820976543),
        (0x6497853210,0x6974853210),(0x6497852310,0x6974851032),(0x6497852310,0x6974851320),(0x6497851320,0x6974850321),
        (0x6497852310,0x6974853210),(0x6497852301,0x6974853210),(0x6497851320,0x6974853210),(0x2047659381,0x2930817654),
        (0x5397684210,0x3845976210),(0x5397684120,0x3845976021),(0x5397684120,0x3845976210),(0x5397684021,0x3845976210),
        (0x4297658310,0x2834976510),(0x4297658301,0x2834976510),(0x3197654820,0x1823976540),(0x2097654381,0x0812976543),
        (0x5397684210,0x5976843210),(0x5397684120,0x5976843021),(0x5397684120,0x5976843210),(0x5397684021,0x5976843210),
        (0x5297684310,0x5976843210),(0x5297684301,0x5976843210),(0x4197658320,0x1832976540),(0x3097654821,0x0821976543),
        (0x4697853210,0x6854973210),(0x4697852310,0x6854971032),(0x4697852310,0x6854971320),(0x4697851320,0x6854970321),
        (0x4697852310,0x6854973210),(0x4697852301,0x6854973210),(0x4697851320,0x6854973210),(0x4697850321,0x6854973210),
        (0x3697854210,0x3976854210),(0x3697854120,0x3976854021),(0x3697854120,0x3976854210),(0x3697854021,0x3976854210),
        (0x2697854310,0x2976854310),(0x2697854301,0x2976854310),(0x1697854320,0x1976854320),(0x0697854321,0x0976854321)]),
     (0x35f, [(0x6497853210,0x3697854210),(0x6497852310,0x1697854032),(0x6497852310,0x1697854320),(0x6497851320,0x0697854321),
        (0x5397684210,0x2384976510),(0x5397684120,0x0384976521),(0x4297658310,0x1283976540),(0x3197654820,0x0182976543),
        (0x6497853210,0x7693854210),(0x6497852310,0x7691854032),(0x6497852310,0x7691854320),(0x6497851320,0x7690854321),
        (0x5397684210,0x4382976510),(0x5397684120,0x4380976521),(0x4297658310,0x3281976540),(0x3197654820,0x2180976543),
        (0x6497853210,0x7694853210),(0x6497852310,0x7694851032),(0x6497852310,0x7694851320),(0x6497851320,0x7694850321),
        (0x6497852310,0x7694853210),(0x6497852301,0x7694853210),(0x6497851320,0x7694853210),(0x2047659381,0x3290817654),
        (0x5397684210,0x4385976210),(0x5397684120,0x4385976021),(0x5397684120,0x4385976210),(0x5397684021,0x4385976210),
        (0x4297658310,0x3284976510),(0x4297658301,0x3284976510),(0x3197654820,0x2183976540),(0x2097654381,0x1082976543),
        (0x5397684210,0x6597843210),(0x5397684120,0x6597843021),(0x5397684120,0x6597843210),(0x5397684021,0x6597843210),
        (0x5297684310,0x6597843210),(0x5297684301,0x6597843210),(0x4197658320,0x2183976540),(0x3097654821,0x1082976543)]),
     (0x39f, [(0x6497853210,0x3769854210),(0x6497852310,0x1769854032),(0x6497852310,0x1769854320),(0x6497851320,0x0769854321),
        (0x5397684210,0x2438976510),(0x5397684120,0x0438976521),(0x4297658310,0x1328976540),(0x3197654820,0x0218976543),
        (0x5397684210,0x7659843210),(0x5397684120,0x7659843021),(0x5397684120,0x7659843210),(0x5397684021,0x7659843210),
        (0x5297684310,0x7659843210),(0x5297684301,0x7659843210),(0x4197658320,0x3218976540),(0x3097654821,0x2108976543)]),
     (0x1ef, [(0x6497853210,0x9763285410),(0x6497852310,0x9761085432),(0x5397684210,0x8432197650),(0x4297658310,0x8321097654),
        (0x6497853210,0x9763485210),(0x6497852310,0x9761485032),(0x6497852310,0x9761485320),(0x6497851320,0x9760485321),
        (0x5397684210,0x8432597610),(0x5397684120,0x8430597621),(0x4297658310,0x8321497650),(0x3197654820,0x8210397654),
        (0x6497852310,0x9763285410),(0x6497852301,0x9763285410),(0x5397684120,0x8432197650),(0x4297658301,0x8321097654),
        (0x6497853210,0x9765483210),(0x6497852310,0x9765481032),(0x6497852310,0x9765481320),(0x6497851320,0x9765480321),
        (0x6497852310,0x9765483210),(0x6497852301,0x9765483210),(0x6497851320,0x9765483210),(0x2047659381,0x9321087654),
        (0x5397684210,0x8436597210),(0x5397684120,0x8436597021),(0x5397684120,0x8436597210),(0x5397684021,0x8436597210),
        (0x4297658310,0x8325497610),(0x4297658301,0x8325497610),(0x3197654820,0x8214397650),(0x2097654381,0x8103297654),
        (0x5397684210,0x9765284310),(0x5397684120,0x9765084321),(0x5297684310,0x9765184320),(0x4197658320,0x8321097654),
        (0x5397684210,0x9765384210),(0x5397684120,0x9765384021),(0x5397684120,0x9765384210),(0x5397684021,0x9765384210),
        (0x5297684310,0x9765284310),(0x5297684301,0x9765284310),(0x4197658320,0x8321497650),(0x3097654821,0x8210397654),
        (0x4297658310,0x9765483210),(0x4297658301,0x9765483210),(0x4197658320,0x9765483210),(0x4097658321,0x9765483210),
        (0x2697854310,0x8543297610),(0x2697854301,0x8543297610),(0x1597684320,0x8432197650),(0x0497658321,0x9765483210)]),
     (0x2ef, [(0x6497853210,0x3976285410),(0x6497852310,0x1976085432),(0x5397684210,0x2843197650),(0x4297658310,0x1832097654),
        (0x6497853210,0x3976485210),(0x6497852310,0x1976485032),(0x6497852310,0x1976485320),(0x6497851320,0x0976485321),
        (0x5397684210,0x2843597610),(0x5397684120,0x0843597621),(0x4297658310,0x1832497650),(0x3197654820,0x0821397654),
        (0x5397684210,0x2976584310),(0x5397684120,0x0976584321),(0x5297684310,0x1976584320),(0x4197658320,0x0832197654),
        (0x3697854210,0x2854397610),(0x3697854120,0x0854397621),(0x2597684310,0x1976584320),(0x1597684320,0x0976584321),
        (0x6497853210,0x6973285410),(0x6497852310,0x6971085432),(0x5397684210,0x3842197650),(0x4297658310,0x2831097654),
        (0x6497853210,0x6973485210),(0x6497852310,0x6971485032),(0x6497852310,0x6971485320),(0x6497851320,0x6970485321),
        (0x5397684210,0x3842597610),(0x5397684120,0x3840597621),(0x4297658310,0x2831497650),(0x3197654820,0x1820397654),
        (0x6497852310,0x6973285410),(0x6497852301,0x6973285410),(0x5397684120,0x3842197650),(0x4297658301,0x2831097654),
        (0x6497853210,0x6975483210),(0x6497852310,0x6975481032),(0x6497852310,0x6975481320),(0x6497851320,0x6975480321),
        (0x6497852310,0x6975483210),(0x6497852301,0x6975483210),(0x6497851320,0x6975483210),(0x2047659381,0x2931087654),
        (0x5397684210,0x3846597210),(0x5397684120,0x3846597021),(0x5397684120,0x3846597210),(0x5397684021,0x3846597210),
        (0x4297658310,0x2835497610),(0x4297658301,0x2835497610),(0x3197654820,0x1824397650),(0x2097654381,0x0813297654),
        (0x5397684210,0x5976284310),(0x5397684120,0x5976084321),(0x5297684310,0x5976184320),(0x4197658320,0x1832097654),
        (0x5397684210,0x5976384210),(0x5397684120,0x5976384021),(0x5397684120,0x5976384210),(0x5397684021,0x5976384210),
        (0x5297684310,0x5976284310),(0x5297684301,0x5976284310),(0x4197658320,0x1832497650),(0x3097654821,0x0821397654),
        (0x4297658310,0x4976583210),(0x4297658301,0x4976583210),(0x4197658320,0x4976583210),(0x4097658321,0x4976583210),
        (0x3697854210,0x6854397210),(0x3697854120,0x6854397021),(0x3697854120,0x6854397210),(0x3697854021,0x6854397210),
        (0x2597684310,0x5843297610),(0x2597684301,0x5843297610),(0x1597684320,0x1976584320),(0x0597684321,0x0976584321)]),
     (0x36f, [(0x6497853210,0x3297685410),(0x6497852310,0x1097685432),(0x5397684210,0x2184397650),(0x4297658310,0x1083297654),
        (0x4697853210,0x3297685410),(0x4697852310,0x1097685432),(0x3697854210,0x2197685430),(0x2697854310,0x1097685432),
        (0x6497853210,0x3697285410),(0x6497852310,0x1697085432),(0x5397684210,0x2384197650),(0x4297658310,0x1283097654),
        (0x6497853210,0x3697485210),(0x6497852310,0x1697485032),(0x6497852310,0x1697485320),(0x6497851320,0x0697485321),
        (0x5397684210,0x2384597610),(0x5397684120,0x0384597621),(0x4297658310,0x1283497650),(0x3197654820,0x0182397654),
        (0x5397684210,0x2597684310),(0x5397684120,0x0597684321),(0x5297684310,0x1597684320),(0x4197658320,0x0183297654),
        (0x4697853210,0x3685497210),(0x4697852310,0x1685497032),(0x4697852310,0x1685497320),(0x4697851320,0x0685497321),
        (0x3697854210,0x2397685410),(0x3697854120,0x0397685421),(0x2697854310,0x1297685430),(0x1697854320,0x0197685432),
        (0x6497852310,0x3297685410),(0x6497852301,0x3297685410),(0x5397684120,0x2184397650),(0x4297658301,0x1083297654),
        (0x4697852310,0x3297685410),(0x4697852301,0x3297685410),(0x3697854120,0x2197685430),(0x2697854301,0x1097685432),
        (0x6497853210,0x7693285410),(0x6497852310,0x7691085432),(0x5397684210,0x4382197650),(0x4297658310,0x3281097654),
        (0x6497853210,0x7693485210),(0x6497852310,0x7691485032),(0x6497852310,0x7691485320),(0x6497851320,0x7690485321),
        (0x5397684210,0x4382597610),(0x5397684120,0x4380597621),(0x4297658310,0x3281497650),(0x3197654820,0x2180397654),
        (0x6497852310,0x7693285410),(0x6497852301,0x7693285410),(0x5397684120,0x4382197650),(0x4297658301,0x3281097654),
        (0x6497853210,0x7695483210),(0x6497852310,0x7695481032),(0x6497852310,0x7695481320),(0x6497851320,0x7695480321),
        (0x6497852310,0x7695483210),(0x6497852301,0x7695483210),(0x6497851320,0x7695483210),(0x2047659381,0x3291087654),
        (0x5397684210,0x4386597210),(0x5397684120,0x4386597021),(0x5397684120,0x4386597210),(0x5397684021,0x4386597210),
        (0x4297658310,0x3285497610),(0x4297658301,0x3285497610),(0x3197654820,0x2184397650),(0x2097654381,0x1083297654),
        (0x5397684210,0x6597284310),(0x5397684120,0x6597084321),(0x5297684310,0x6597184320),(0x4197658320,0x2183097654),
        (0x5397684210,0x6597384210),(0x5397684120,0x6597384021),(0x5397684120,0x6597384210),(0x5397684021,0x6597384210),
        (0x5297684310,0x6597284310),(0x5297684301,0x6597284310),(0x4197658320,0x2183497650),(0x3097654821,0x1082397654),
        (0x4297658310,0x5497683210),(0x4297658301,0x5497683210),(0x4197658320,0x5497683210),(0x4097658321,0x5497683210),
        (0x4697853210,0x7685493210),(0x4697852310,0x7685491032),(0x4697852310,0x7685491320),(0x4697851320,0x7685490321),
        (0x4697852310,0x7685493210),(0x4697852301,0x7685493210),(0x4697851320,0x7685493210),(0x4697850321,0x7685493210),
        (0x3697854210,0x4397685210),(0x3697854120,0x4397685021),(0x3697854120,0x4397685210),(0x3697854021,0x4397685210),
        (0x2697854310,0x3297685410),(0x2697854301,0x3297685410),(0x1697854320,0x2197685430),(0x0697854321,0x1097685432)]),
     (0x3af, [(0x6497853210,0x3269785410),(0x6497852310,0x1069785432),(0x5397684210,0x2138497650),(0x4297658310,0x1028397654),
        (0x6497853210,0x3769285410),(0x6497852310,0x1769085432),(0x5397684210,0x2438197650),(0x4297658310,0x1328097654),
        (0x6497853210,0x3769485210),(0x6497852310,0x1769485032),(0x6497852310,0x1769485320),(0x6497851320,0x0769485321),
        (0x5397684210,0x2438597610),(0x5397684120,0x0438597621),(0x4297658310,0x1328497650),(0x3197654820,0x0218397654),
        (0x5397684210,0x2659784310),(0x5397684120,0x0659784321),(0x5297684310,0x1659784320),(0x4197658320,0x0218397654),
        (0x6497852310,0x3269785410),(0x6497852301,0x3269785410),(0x5397684120,0x2138497650),(0x4297658301,0x1028397654),
        (0x5397684210,0x7659284310),(0x5397684120,0x7659084321),(0x5297684310,0x7659184320),(0x4197658320,0x3218097654),
        (0x5397684210,0x7659384210),(0x5397684120,0x7659384021),(0x5397684120,0x7659384210),(0x5397684021,0x7659384210),
        (0x5297684310,0x7659284310),(0x5297684301,0x7659284310),(0x4197658320,0x3218497650),(0x3097654821,0x2108397654),
        (0x4297658310,0x6549783210),(0x4297658301,0x6549783210),(0x4197658320,0x6549783210),(0x4097658321,0x6549783210)]),
     (0x3cf, [(0x6497853210,0x3276985410),(0x6497852310,0x1076985432),(0x5397684210,0x2143897650),(0x4297658310,0x1032897654),
        (0x5397684210,0x2765984310),(0x5397684120,0x0765984321),(0x5297684310,0x1765984320),(0x4197658320,0x0321897654),
        (0x6497852310,0x3276985410),(0x6497852301,0x3276985410),(0x5397684120,0x2143897650),(0x4297658301,0x1032897654),
        (0x4297658310,0x7654983210),(0x4297658301,0x7654983210),(0x4197658320,0x7654983210),(0x4097658321,0x7654983210)]),
     (0x1f7, [(0x6497853210,0x9763218540),(0x5397684210,0x8432109765),(0x6497853210,0x9763248510),(0x6497852310,0x9761048532),
        (0x5397684210,0x8432159760),(0x4297658310,0x8321049765),(0x6497852310,0x9761328540),(0x5397684120,0x8430219765),
        (0x6497853210,0x9763548210),(0x6497852310,0x9761548032),(0x6497852310,0x9761548320),(0x6497851320,0x9760548321),
        (0x5397684210,0x8432659710),(0x5397684120,0x8430659721),(0x4297658310,0x8321549760),(0x3197654820,0x8210439765),
        (0x6497852310,0x9763218540),(0x5397684120,0x8432109765),(0x6497852310,0x9763248510),(0x6497852301,0x9763248510),
        (0x5397684120,0x8432159760),(0x4297658301,0x8321049765),(0x6497851320,0x9763218540),(0x5397684021,0x8432109765),
        (0x5397684210,0x8437659210),(0x5397684120,0x8437659021),(0x5397684120,0x8437659210),(0x5397684021,0x8437659210),
        (0x4297658310,0x8326549710),(0x4297658301,0x8326549710),(0x3197654820,0x8215439760),(0x2097654381,0x8104329765),
        (0x5397684210,0x9765218430),(0x5297684310,0x9765108432),(0x5397684210,0x9765238410),(0x5397684120,0x9765038421),
        (0x5297684310,0x9765128430),(0x4197658320,0x8321049765),(0x5397684120,0x9765218430),(0x5297684301,0x9765108432),
        (0x5397684210,0x9765438210),(0x5397684120,0x9765438021),(0x5397684120,0x9765438210),(0x5397684021,0x9765438210),
        (0x5297684310,0x9765328410),(0x5297684301,0x9765328410),(0x4197658320,0x8321549760),(0x3097654821,0x8210439765),
        (0x4297658310,0x9765418320),(0x4197658320,0x9765408321),(0x4297658310,0x9765428310),(0x4297658301,0x9765428310),
        (0x4197658320,0x9765418320),(0x4097658321,0x9765408321),(0x3197654820,0x9765438210),(0x3097654821,0x9765438210),
        (0x1697854320,0x8543219760),(0x0597684321,0x8432109765)]),
     (0x2f7, [(0x6497853210,0x3976218540),(0x5397684210,0x2843109765),(0x6497853210,0x3976248510),(0x6497852310,0x1976048532),
        (0x5397684210,0x2843159760),(0x4297658310,0x1832049765),(0x6497852310,0x1976328540),(0x5397684120,0x0843219765),
        (0x6497853210,0x3976548210),(0x6497852310,0x1976548032),(0x6497852310,0x1976548320),(0x6497851320,0x0976548321),
        (0x5397684210,0x2843659710),(0x5397684120,0x0843659721),(0x4297658310,0x1832549760),(0x3197654820,0x0821439765),
        (0x5397684210,0x2976518430),(0x5297684310,0x1976508432),(0x5397684210,0x2976538410),(0x5397684120,0x0976538421),
        (0x5297684310,0x1976528430),(0x4197658320,0x0832149765),(0x4297658310,0x1976548320),(0x4197658320,0x0976548321),
        (0x2697854310,0x1854329760),(0x1597684320,0x0843219765),(0x6497853210,0x6973218540),(0x5397684210,0x3842109765),
        (0x6497853210,0x6973248510),(0x6497852310,0x6971048532),(0x5397684210,0x3842159760),(0x4297658310,0x2831049765),
        (0x6497852310,0x6971328540),(0x5397684120,0x3840219765),(0x6497853210,0x6973548210),(0x6497852310,0x6971548032),
        (0x6497852310,0x6971548320),(0x6497851320,0x6970548321),(0x5397684210,0x3842659710),(0x5397684120,0x3840659721),
        (0x4297658310,0x2831549760),(0x3197654820,0x1820439765),(0x6497852310,0x6973218540),(0x5397684120,0x3842109765),
        (0x6497852310,0x6973248510),(0x6497852301,0x6973248510),(0x5397684120,0x3842159760),(0x4297658301,0x2831049765),
        (0x6497851320,0x6973218540),(0x5397684021,0x3842109765),(0x5397684210,0x3847659210),(0x5397684120,0x3847659021),
        (0x5397684120,0x3847659210),(0x5397684021,0x3847659210),(0x4297658310,0x2836549710),(0x4297658301,0x2836549710),
        (0x3197654820,0x1825439760),(0x2097654381,0x0814329765),(0x5397684210,0x5976218430),(0x5297684310,0x5976108432),
        (0x5397684210,0x5976238410),(0x5397684120,0x5976038421),(0x5297684310,0x5976128430),(0x4197658320,0x1832049765),
        (0x5397684120,0x5976218430),(0x5297684301,0x5976108432),(0x5397684210,0x5976438210),(0x5397684120,0x5976438021),
        (0x5397684120,0x5976438210),(0x5397684021,0x5976438210),(0x5297684310,0x5976328410),(0x5297684301,0x5976328410),
        (0x4197658320,0x1832549760),(0x3097654821,0x0821439765),(0x4297658310,0x4976518320),(0x4197658320,0x4976508321),
        (0x4297658310,0x4976528310),(0x4297658301,0x4976528310),(0x4197658320,0x4976518320),(0x4097658321,0x4976508321),
        (0x3197654820,0x3976548210),(0x3097654821,0x3976548210),(0x2697854310,0x6854329710),(0x2697854301,0x6854329710),
        (0x1597684320,0x5843219760),(0x0497658321,0x4832109765)]),
     (0x377, [(0x6497853210,0x3297618540),(0x5397684210,0x2184309765),(0x6497853210,0x3297648510),(0x6497852310,0x1097648532),
        (0x5397684210,0x2184359760),(0x4297658310,0x1083249765),(0x5397684210,0x2197658430),(0x5297684310,0x1097658432),
        (0x3697854210,0x2185439760),(0x2597684310,0x1097658432),(0x6497853210,0x3697218540),(0x5397684210,0x2384109765),
        (0x6497853210,0x3697248510),(0x6497852310,0x1697048532),(0x5397684210,0x2384159760),(0x4297658310,0x1283049765),
        (0x6497852310,0x1697328540),(0x5397684120,0x0384219765),(0x6497853210,0x3697548210),(0x6497852310,0x1697548032),
        (0x6497852310,0x1697548320),(0x6497851320,0x0697548321),(0x5397684210,0x2384659710),(0x5397684120,0x0384659721),
        (0x4297658310,0x1283549760),(0x3197654820,0x0182439765),(0x5397684210,0x2597618430),(0x5297684310,0x1597608432),
        (0x5397684210,0x2597638410),(0x5397684120,0x0597638421),(0x5297684310,0x1597628430),(0x4197658320,0x0183249765),
        (0x4297658310,0x1497658320),(0x4197658320,0x0497658321),(0x3697854210,0x2685439710),(0x3697854120,0x0685439721),
        (0x2597684310,0x1584329760),(0x1597684320,0x0197658432),(0x6497852310,0x3297618540),(0x5397684120,0x2184309765),
        (0x6497852310,0x3297648510),(0x6497852301,0x3297648510),(0x5397684120,0x2184359760),(0x4297658301,0x1083249765),
        (0x5397684120,0x2197658430),(0x5297684301,0x1097658432),(0x3697854120,0x2185439760),(0x2597684301,0x1097658432),
        (0x6497853210,0x7693218540),(0x5397684210,0x4382109765),(0x6497853210,0x7693248510),(0x6497852310,0x7691048532),
        (0x5397684210,0x4382159760),(0x4297658310,0x3281049765),(0x6497852310,0x7691328540),(0x5397684120,0x4380219765),
        (0x6497853210,0x7693548210),(0x6497852310,0x7691548032),(0x6497852310,0x7691548320),(0x6497851320,0x7690548321),
        (0x5397684210,0x4382659710),(0x5397684120,0x4380659721),(0x4297658310,0x3281549760),(0x3197654820,0x2180439765),
        (0x6497852310,0x7693218540),(0x5397684120,0x4382109765),(0x6497852310,0x7693248510),(0x6497852301,0x7693248510),
        (0x5397684120,0x4382159760),(0x4297658301,0x3281049765),(0x6497851320,0x7693218540),(0x5397684021,0x4382109765),
        (0x5397684210,0x4387659210),(0x5397684120,0x4387659021),(0x5397684120,0x4387659210),(0x5397684021,0x4387659210),
        (0x4297658310,0x3286549710),(0x4297658301,0x3286549710),(0x3197654820,0x2185439760),(0x2097654381,0x1084329765),
        (0x5397684210,0x6597218430),(0x5297684310,0x6597108432),(0x5397684210,0x6597238410),(0x5397684120,0x6597038421),
        (0x5297684310,0x6597128430),(0x4197658320,0x2183049765),(0x5397684120,0x6597218430),(0x5297684301,0x6597108432),
        (0x5397684210,0x6597438210),(0x5397684120,0x6597438021),(0x5397684120,0x6597438210),(0x5397684021,0x6597438210),
        (0x5297684310,0x6597328410),(0x5297684301,0x6597328410),(0x4197658320,0x2183549760),(0x3097654821,0x1082439765),
        (0x4297658310,0x5497618320),(0x4197658320,0x5497608321),(0x4297658310,0x5497628310),(0x4297658301,0x5497628310),
        (0x4197658320,0x5497618320),(0x4097658321,0x5497608321),(0x3197654820,0x4397658210),(0x3097654821,0x4397658210),
        (0x3697854210,0x7685439210),(0x3697854120,0x7685439021),(0x3697854120,0x7685439210),(0x3697854021,0x7685439210),
        (0x2597684310,0x6584329710),(0x2597684301,0x6584329710),(0x1597684320,0x2197658430),(0x0597684321,0x1097658432)]),
     (0x3b7, [(0x6497853210,0x3219768540),(0x5397684210,0x2108439765),(0x4697853210,0x3219768540),(0x3697854210,0x2109768543),
        (0x6497853210,0x3269718540),(0x5397684210,0x2138409765),(0x6497853210,0x3269748510),(0x6497852310,0x1069748532),
        (0x5397684210,0x2138459760),(0x4297658310,0x1028349765),(0x5397684210,0x2159768430),(0x5297684310,0x1059768432),
        (0x4697853210,0x3268549710),(0x4697852310,0x1068549732),(0x3697854210,0x2139768540),(0x2697854310,0x1029768543),
        (0x6497852310,0x1329768540),(0x5397684120,0x0218439765),(0x4697852310,0x1329768540),(0x3697854120,0x0219768543),
        (0x6497853210,0x3769218540),(0x5397684210,0x2438109765),(0x6497853210,0x3769248510),(0x6497852310,0x1769048532),
        (0x5397684210,0x2438159760),(0x4297658310,0x1328049765),(0x6497852310,0x1769328540),(0x5397684120,0x0438219765),
        (0x6497853210,0x3769548210),(0x6497852310,0x1769548032),(0x6497852310,0x1769548320),(0x6497851320,0x0769548321),
        (0x5397684210,0x2438659710),(0x5397684120,0x0438659721),(0x4297658310,0x1328549760),(0x3197654820,0x0218439765),
        (0x5397684210,0x2659718430),(0x5297684310,0x1659708432),(0x5397684210,0x2659738410),(0x5397684120,0x0659738421),
        (0x5297684310,0x1659728430),(0x4197658320,0x0218349765),(0x4297658310,0x1549768320),(0x4197658320,0x0549768321),
        (0x4697853210,0x3768549210),(0x4697852310,0x1768549032),(0x4697852310,0x1768549320),(0x4697851320,0x0768549321),
        (0x3697854210,0x2439768510),(0x3697854120,0x0439768521),(0x2697854310,0x1329768540),(0x1697854320,0x0219768543),
        (0x6497852310,0x3219768540),(0x5397684120,0x2108439765),(0x4697852310,0x3219768540),(0x3697854120,0x2109768543),
        (0x6497852310,0x3269718540),(0x5397684120,0x2138409765),(0x6497852310,0x3269748510),(0x6497852301,0x3269748510),
        (0x5397684120,0x2138459760),(0x4297658301,0x1028349765),(0x5397684120,0x2159768430),(0x5297684301,0x1059768432),
        (0x4697852310,0x3268549710),(0x4697852301,0x3268549710),(0x3697854120,0x2139768540),(0x2697854301,0x1029768543),
        (0x6497851320,0x3219768540),(0x5397684021,0x2108439765),(0x4697851320,0x3219768540),(0x3697854021,0x2109768543),
        (0x5397684210,0x7659218430),(0x5297684310,0x7659108432),(0x5397684210,0x7659238410),(0x5397684120,0x7659038421),
        (0x5297684310,0x7659128430),(0x4197658320,0x3218049765),(0x5397684120,0x7659218430),(0x5297684301,0x7659108432),
        (0x5397684210,0x7659438210),(0x5397684120,0x7659438021),(0x5397684120,0x7659438210),(0x5397684021,0x7659438210),
        (0x5297684310,0x7659328410),(0x5297684301,0x7659328410),(0x4197658320,0x3218549760),(0x3097654821,0x2108439765),
        (0x4297658310,0x6549718320),(0x4197658320,0x6549708321),(0x4297658310,0x6549728310),(0x4297658301,0x6549728310),
        (0x4197658320,0x6549718320),(0x4097658321,0x6549708321),(0x3197654820,0x5439768210),(0x3097654821,0x5439768210),
        (0x3697854210,0x5439768210),(0x3697854120,0x5439768021),(0x3697854120,0x5439768210),(0x3697854021,0x5439768210),
        (0x2697854310,0x4329768510),(0x2697854301,0x4329768510),(0x1697854320,0x3219768540),(0x0697854321,0x2109768543)]),
     (0x3d7, [(0x6497853210,0x3216978540),(0x5397684210,0x2103849765),(0x6497853210,0x3276918540),(0x5397684210,0x2143809765),
        (0x6497853210,0x3276948510),(0x6497852310,0x1076948532),(0x5397684210,0x2143859760),(0x4297658310,0x1032849765),
        (0x5397684210,0x2165978430),(0x5297684310,0x1065978432),(0x6497852310,0x1326978540),(0x5397684120,0x0213849765),
        (0x5397684210,0x2765918430),(0x5297684310,0x1765908432),(0x5397684210,0x2765938410),(0x5397684120,0x0765938421),
        (0x5297684310,0x1765928430),(0x4197658320,0x0321849765),(0x4297658310,0x1654978320),(0x4197658320,0x0654978321),
        (0x6497852310,0x3216978540),(0x5397684120,0x2103849765),(0x6497852310,0x3276918540),(0x5397684120,0x2143809765),
        (0x6497852310,0x3276948510),(0x6497852301,0x3276948510),(0x5397684120,0x2143859760),(0x4297658301,0x1032849765),
        (0x5397684120,0x2165978430),(0x5297684301,0x1065978432),(0x6497851320,0x3216978540),(0x5397684021,0x2103849765),
        (0x4297658310,0x7654918320),(0x4197658320,0x7654908321),(0x4297658310,0x7654928310),(0x4297658301,0x7654928310),
        (0x4197658320,0x7654918320),(0x4097658321,0x7654908321),(0x3197654820,0x6543978210),(0x3097654821,0x6543978210)]),
     (0x3e7, [(0x6497853210,0x3217698540),(0x5397684210,0x2104389765),(0x5397684210,0x2176598430),(0x5297684310,0x1076598432),
        (0x6497852310,0x1327698540),(0x5397684120,0x0214389765),(0x4297658310,0x1765498320),(0x4197658320,0x0765498321),
        (0x6497852310,0x3217698540),(0x5397684120,0x2104389765),(0x5397684120,0x2176598430),(0x5297684301,0x1076598432),
        (0x6497851320,0x3217698540),(0x5397684021,0x2104389765),(0x3197654820,0x7654398210),(0x3097654821,0x7654398210)]),
     (0x1fb, [(0x6497853210,0x9763210854),(0x6497853210,0x9763214850),(0x5397684210,0x8432105976),(0x6497852310,0x9761032854),
        (0x6497853210,0x9763254810),(0x6497852310,0x9761054832),(0x5397684210,0x8432165970),(0x4297658310,0x8321054976),
        (0x6497852310,0x9761320854),(0x6497852310,0x9761324850),(0x5397684120,0x8430215976),(0x6497851320,0x9760321854),
        (0x5397684210,0x8432765910),(0x5397684120,0x8430765921),(0x4297658310,0x8321654970),(0x3197654820,0x8210543976),
        (0x6497852310,0x9763210854),(0x6497852310,0x9763214850),(0x5397684120,0x8432105976),(0x6497852301,0x9763210854),
        (0x6497852310,0x9763254810),(0x6497852301,0x9763254810),(0x5397684120,0x8432165970),(0x4297658301,0x8321054976),
        (0x6497851320,0x9763210854),(0x6497851320,0x9763214850),(0x5397684021,0x8432105976),(0x2047659381,0x9327654810),
        (0x4297658310,0x8327654910),(0x4297658301,0x8327654910),(0x3197654820,0x8216543970),(0x2097654381,0x8105432976),
        (0x5397684210,0x9765210843),(0x5397684210,0x9765213840),(0x5297684310,0x9765102843),(0x5397684120,0x9765021843),
        (0x5397684210,0x9765243810),(0x5397684120,0x9765043821),(0x5297684310,0x9765132840),(0x4197658320,0x8321054976),
        (0x5397684120,0x9765210843),(0x5397684120,0x9765213840),(0x5297684301,0x9765102843),(0x5397684021,0x9765210843),
        (0x5297684310,0x9765432810),(0x5297684301,0x9765432810),(0x4197658320,0x8321654970),(0x3097654821,0x8210543976),
        (0x4297658310,0x9765410832),(0x4297658310,0x9765412830),(0x4197658320,0x9765401832),(0x4297658301,0x9765410832),
        (0x4297658310,0x9765432810),(0x4297658301,0x9765432810),(0x4197658320,0x9765421830),(0x4097658321,0x9765410832),
        (0x3197654820,0x9765430821),(0x3197654820,0x9765431820),(0x3097654821,0x9765430821),(0x2097654381,0x9765432810),
        (0x0697854321,0x8543210976)]),
     (0x2fb, [(0x6497853210,0x3976210854),(0x6497853210,0x3976214850),(0x5397684210,0x2843105976),(0x6497852310,0x1976032854),
        (0x6497853210,0x3976254810),(0x6497852310,0x1976054832),(0x5397684210,0x2843165970),(0x4297658310,0x1832054976),
        (0x6497852310,0x1976320854),(0x6497852310,0x1976324850),(0x5397684120,0x0843215976),(0x6497851320,0x0976321854),
        (0x5397684210,0x2843765910),(0x5397684120,0x0843765921),(0x4297658310,0x1832654970),(0x3197654820,0x0821543976),
        (0x5397684210,0x2976510843),(0x5397684210,0x2976513840),(0x5297684310,0x1976502843),(0x5397684120,0x0976521843),
        (0x5397684210,0x2976543810),(0x5397684120,0x0976543821),(0x5297684310,0x1976532840),(0x4197658320,0x0832154976),
        (0x4297658310,0x1976540832),(0x4297658310,0x1976542830),(0x4197658320,0x0976541832),(0x3197654820,0x0976543821),
        (0x1697854320,0x0854321976),(0x6497853210,0x6973210854),(0x6497853210,0x6973214850),(0x5397684210,0x3842105976),
        (0x6497852310,0x6971032854),(0x6497853210,0x6973254810),(0x6497852310,0x6971054832),(0x5397684210,0x3842165970),
        (0x4297658310,0x2831054976),(0x6497852310,0x6971320854),(0x6497852310,0x6971324850),(0x5397684120,0x3840215976),
        (0x6497851320,0x6970321854),(0x5397684210,0x3842765910),(0x5397684120,0x3840765921),(0x4297658310,0x2831654970),
        (0x3197654820,0x1820543976),(0x6497852310,0x6973210854),(0x6497852310,0x6973214850),(0x5397684120,0x3842105976),
        (0x6497852301,0x6973210854),(0x6497852310,0x6973254810),(0x6497852301,0x6973254810),(0x5397684120,0x3842165970),
        (0x4297658301,0x2831054976),(0x6497851320,0x6973210854),(0x6497851320,0x6973214850),(0x5397684021,0x3842105976),
        (0x2047659381,0x2937654810),(0x4297658310,0x2837654910),(0x4297658301,0x2837654910),(0x3197654820,0x1826543970),
        (0x2097654381,0x0815432976),(0x5397684210,0x5976210843),(0x5397684210,0x5976213840),(0x5297684310,0x5976102843),
        (0x5397684120,0x5976021843),(0x5397684210,0x5976243810),(0x5397684120,0x5976043821),(0x5297684310,0x5976132840),
        (0x4197658320,0x1832054976),(0x5397684120,0x5976210843),(0x5397684120,0x5976213840),(0x5297684301,0x5976102843),
        (0x5397684021,0x5976210843),(0x5297684310,0x5976432810),(0x5297684301,0x5976432810),(0x4197658320,0x1832654970),
        (0x3097654821,0x0821543976),(0x4297658310,0x4976510832),(0x4297658310,0x4976512830),(0x4197658320,0x4976501832),
        (0x4297658301,0x4976510832),(0x4297658310,0x4976532810),(0x4297658301,0x4976532810),(0x4197658320,0x4976521830),
        (0x4097658321,0x4976510832),(0x3197654820,0x3976540821),(0x3197654820,0x3976541820),(0x3097654821,0x3976540821),
        (0x2097654381,0x2976543810),(0x1697854320,0x6854321970),(0x0597684321,0x5843210976)]),
     (0x37b, [(0x6497853210,0x3297610854),(0x6497853210,0x3297614850),(0x5397684210,0x2184305976),(0x6497852310,0x1097632854),
        (0x6497853210,0x3297654810),(0x6497852310,0x1097654832),(0x5397684210,0x2184365970),(0x4297658310,0x1083254976),
        (0x5397684210,0x2197650843),(0x5397684210,0x2197653840),(0x5297684310,0x1097652843),(0x4297658310,0x1097654832),
        (0x2697854310,0x1085432976),(0x6497853210,0x3697210854),(0x6497853210,0x3697214850),(0x5397684210,0x2384105976),
        (0x6497852310,0x1697032854),(0x6497853210,0x3697254810),(0x6497852310,0x1697054832),(0x5397684210,0x2384165970),
        (0x4297658310,0x1283054976),(0x6497852310,0x1697320854),(0x6497852310,0x1697324850),(0x5397684120,0x0384215976),
        (0x6497851320,0x0697321854),(0x5397684210,0x2384765910),(0x5397684120,0x0384765921),(0x4297658310,0x1283654970),
        (0x3197654820,0x0182543976),(0x5397684210,0x2597610843),(0x5397684210,0x2597613840),(0x5297684310,0x1597602843),
        (0x5397684120,0x0597621843),(0x5397684210,0x2597643810),(0x5397684120,0x0597643821),(0x5297684310,0x1597632840),
        (0x4197658320,0x0183254976),(0x4297658310,0x1497650832),(0x4297658310,0x1497652830),(0x4197658320,0x0497651832),
        (0x3197654820,0x0397654821),(0x2697854310,0x1685432970),(0x1597684320,0x0584321976),(0x6497852310,0x3297610854),
        (0x6497852310,0x3297614850),(0x5397684120,0x2184305976),(0x6497852301,0x3297610854),(0x6497852310,0x3297654810),
        (0x6497852301,0x3297654810),(0x5397684120,0x2184365970),(0x4297658301,0x1083254976),(0x5397684120,0x2197650843),
        (0x5397684120,0x2197653840),(0x5297684301,0x1097652843),(0x4297658301,0x1097654832),(0x2697854301,0x1085432976),
        (0x6497853210,0x7693210854),(0x6497853210,0x7693214850),(0x5397684210,0x4382105976),(0x6497852310,0x7691032854),
        (0x6497853210,0x7693254810),(0x6497852310,0x7691054832),(0x5397684210,0x4382165970),(0x4297658310,0x3281054976),
        (0x6497852310,0x7691320854),(0x6497852310,0x7691324850),(0x5397684120,0x4380215976),(0x6497851320,0x7690321854),
        (0x5397684210,0x4382765910),(0x5397684120,0x4380765921),(0x4297658310,0x3281654970),(0x3197654820,0x2180543976),
        (0x6497852310,0x7693210854),(0x6497852310,0x7693214850),(0x5397684120,0x4382105976),(0x6497852301,0x7693210854),
        (0x6497852310,0x7693254810),(0x6497852301,0x7693254810),(0x5397684120,0x4382165970),(0x4297658301,0x3281054976),
        (0x6497851320,0x7693210854),(0x6497851320,0x7693214850),(0x5397684021,0x4382105976),(0x2047659381,0x3297654810),
        (0x4297658310,0x3287654910),(0x4297658301,0x3287654910),(0x3197654820,0x2186543970),(0x2097654381,0x1085432976),
        (0x5397684210,0x6597210843),(0x5397684210,0x6597213840),(0x5297684310,0x6597102843),(0x5397684120,0x6597021843),
        (0x5397684210,0x6597243810),(0x5397684120,0x6597043821),(0x5297684310,0x6597132840),(0x4197658320,0x2183054976),
        (0x5397684120,0x6597210843),(0x5397684120,0x6597213840),(0x5297684301,0x6597102843),(0x5397684021,0x6597210843),
        (0x5297684310,0x6597432810),(0x5297684301,0x6597432810),(0x4197658320,0x2183654970),(0x3097654821,0x1082543976),
        (0x4297658310,0x5497610832),(0x4297658310,0x5497612830),(0x4197658320,0x5497601832),(0x4297658301,0x5497610832),
        (0x4297658310,0x5497632810),(0x4297658301,0x5497632810),(0x4197658320,0x5497621830),(0x4097658321,0x5497610832),
        (0x3197654820,0x4397650821),(0x3197654820,0x4397651820),(0x3097654821,0x4397650821),(0x2097654381,0x3297654810),
        (0x2697854310,0x7685432910),(0x2697854301,0x7685432910),(0x1597684320,0x6584321970),(0x0497658321,0x5483210976)]),
     (0x3bb, [(0x6497853210,0x3219760854),(0x6497853210,0x3219764850),(0x5397684210,0x2108435976),(0x5397684210,0x2109765843),
        (0x3697854210,0x2108543976),(0x6497853210,0x3269710854),(0x6497853210,0x3269714850),(0x5397684210,0x2138405976),
        (0x6497852310,0x1069732854),(0x6497853210,0x3269754810),(0x6497852310,0x1069754832),(0x5397684210,0x2138465970),
        (0x4297658310,0x1028354976),(0x5397684210,0x2159760843),(0x5397684210,0x2159763840),(0x5297684310,0x1059762843),
        (0x4297658310,0x1049765832),(0x3697854210,0x2168543970),(0x2597684310,0x1058432976),(0x6497852310,0x1329760854),
        (0x6497852310,0x1329764850),(0x5397684120,0x0218435976),(0x5397684120,0x0219765843),(0x3697854120,0x0218543976),
        (0x6497853210,0x3769210854),(0x6497853210,0x3769214850),(0x5397684210,0x2438105976),(0x6497852310,0x1769032854),
        (0x6497853210,0x3769254810),(0x6497852310,0x1769054832),(0x5397684210,0x2438165970),(0x4297658310,0x1328054976),
        (0x6497852310,0x1769320854),(0x6497852310,0x1769324850),(0x5397684120,0x0438215976),(0x6497851320,0x0769321854),
        (0x5397684210,0x2438765910),(0x5397684120,0x0438765921),(0x4297658310,0x1328654970),(0x3197654820,0x0218543976),
        (0x5397684210,0x2659710843),(0x5397684210,0x2659713840),(0x5297684310,0x1659702843),(0x5397684120,0x0659721843),
        (0x5397684210,0x2659743810),(0x5397684120,0x0659743821),(0x5297684310,0x1659732840),(0x4197658320,0x0218354976),
        (0x4297658310,0x1549760832),(0x4297658310,0x1549762830),(0x4197658320,0x0549761832),(0x3197654820,0x0439765821),
        (0x3697854210,0x2768543910),(0x3697854120,0x0768543921),(0x2597684310,0x1658432970),(0x1597684320,0x0219765843),
        (0x6497852310,0x3219760854),(0x6497852310,0x3219764850),(0x5397684120,0x2108435976),(0x5397684120,0x2109765843),
        (0x3697854120,0x2108543976),(0x6497852310,0x3269710854),(0x6497852310,0x3269714850),(0x5397684120,0x2138405976),
        (0x6497852301,0x3269710854),(0x6497852310,0x3269754810),(0x6497852301,0x3269754810),(0x5397684120,0x2138465970),
        (0x4297658301,0x1028354976),(0x5397684120,0x2159760843),(0x5397684120,0x2159763840),(0x5297684301,0x1059762843),
        (0x4297658301,0x1049765832),(0x3697854120,0x2168543970),(0x2597684301,0x1058432976),(0x6497851320,0x3219760854),
        (0x6497851320,0x3219764850),(0x5397684021,0x2108435976),(0x5397684021,0x2109765843),(0x3697854021,0x2108543976),
        (0x5397684210,0x7659210843),(0x5397684210,0x7659213840),(0x5297684310,0x7659102843),(0x5397684120,0x7659021843),
        (0x5397684210,0x7659243810),(0x5397684120,0x7659043821),(0x5297684310,0x7659132840),(0x4197658320,0x3218054976),
        (0x5397684120,0x7659210843),(0x5397684120,0x7659213840),(0x5297684301,0x7659102843),(0x5397684021,0x7659210843),
        (0x5297684310,0x7659432810),(0x5297684301,0x7659432810),(0x4197658320,0x3218654970),(0x3097654821,0x2108543976),
        (0x4297658310,0x6549710832),(0x4297658310,0x6549712830),(0x4197658320,0x6549701832),(0x4297658301,0x6549710832),
        (0x4297658310,0x6549732810),(0x4297658301,0x6549732810),(0x4197658320,0x6549721830),(0x4097658321,0x6549710832),
        (0x3197654820,0x5439760821),(0x3197654820,0x5439761820),(0x3097654821,0x5439760821),(0x2097654381,0x4329765810),
        (0x2597684310,0x7658432910),(0x2597684301,0x7658432910),(0x1597684320,0x3219765840),(0x0597684321,0x2109765843)]),
     (0x3db, [(0x6497853210,0x3210976854),(0x4697853210,0x3210976854),(0x6497853210,0x3216970854),(0x6497853210,0x3216974850),
        (0x5397684210,0x2103845976),(0x5397684210,0x2105976843),(0x4697853210,0x3216854970),(0x3697854210,0x2103976854),
        (0x6497852310,0x1032976854),(0x4697852310,0x1032976854),(0x6497853210,0x3276910854),(0x6497853210,0x3276914850),
        (0x5397684210,0x2143805976),(0x6497852310,0x1076932854),(0x6497853210,0x3276954810),(0x6497852310,0x1076954832),
        (0x5397684210,0x2143865970),(0x4297658310,0x1032854976),(0x5397684210,0x2165970843),(0x5397684210,0x2165973840),
        (0x5297684310,0x1065972843),(0x4297658310,0x1054976832),(0x4697853210,0x3276854910),(0x4697852310,0x1076854932),
        (0x3697854210,0x2143976850),(0x2697854310,0x1032976854),(0x6497852310,0x1320976854),(0x4697852310,0x1320976854),
        (0x6497852310,0x1326970854),(0x6497852310,0x1326974850),(0x5397684120,0x0213845976),(0x5397684120,0x0215976843),
        (0x4697852310,0x1326854970),(0x3697854120,0x0213976854),(0x6497851320,0x0321976854),(0x4697851320,0x0321976854),
        (0x5397684210,0x2765910843),(0x5397684210,0x2765913840),(0x5297684310,0x1765902843),(0x5397684120,0x0765921843),
        (0x5397684210,0x2765943810),(0x5397684120,0x0765943821),(0x5297684310,0x1765932840),(0x4197658320,0x0321854976),
        (0x4297658310,0x1654970832),(0x4297658310,0x1654972830),(0x4197658320,0x0654971832),(0x3197654820,0x0543976821),
        (0x3697854210,0x2543976810),(0x3697854120,0x0543976821),(0x2697854310,0x1432976850),(0x1697854320,0x0321976854),
        (0x6497852310,0x3210976854),(0x4697852310,0x3210976854),(0x6497852310,0x3216970854),(0x6497852310,0x3216974850),
        (0x5397684120,0x2103845976),(0x5397684120,0x2105976843),(0x4697852310,0x3216854970),(0x3697854120,0x2103976854),
        (0x6497852301,0x3210976854),(0x4697852301,0x3210976854),(0x6497852310,0x3276910854),(0x6497852310,0x3276914850),
        (0x5397684120,0x2143805976),(0x6497852301,0x3276910854),(0x6497852310,0x3276954810),(0x6497852301,0x3276954810),
        (0x5397684120,0x2143865970),(0x4297658301,0x1032854976),(0x5397684120,0x2165970843),(0x5397684120,0x2165973840),
        (0x5297684301,0x1065972843),(0x4297658301,0x1054976832),(0x4697852310,0x3276854910),(0x4697852301,0x3276854910),
        (0x3697854120,0x2143976850),(0x2697854301,0x1032976854),(0x6497851320,0x3210976854),(0x4697851320,0x3210976854),
        (0x6497851320,0x3216970854),(0x6497851320,0x3216974850),(0x5397684021,0x2103845976),(0x5397684021,0x2105976843),
        (0x4697851320,0x3216854970),(0x3697854021,0x2103976854),(0x2047659381,0x7654932810),(0x4697850321,0x3210976854),
        (0x4297658310,0x7654910832),(0x4297658310,0x7654912830),(0x4197658320,0x7654901832),(0x4297658301,0x7654910832),
        (0x4297658310,0x7654932810),(0x4297658301,0x7654932810),(0x4197658320,0x7654921830),(0x4097658321,0x7654910832),
        (0x3197654820,0x6543970821),(0x3197654820,0x6543971820),(0x3097654821,0x6543970821),(0x2097654381,0x5432976810),
        (0x2697854310,0x5432976810),(0x2697854301,0x5432976810),(0x1697854320,0x4321976850),(0x0697854321,0x3210976854)]),
     (0x3eb, [(0x6497853210,0x3210697854),(0x6497853210,0x3217690854),(0x6497853210,0x3217694850),(0x5397684210,0x2104385976),
        (0x5397684210,0x2106597843),(0x6497852310,0x1032697854),(0x5397684210,0x2176590843),(0x5397684210,0x2176593840),
        (0x5297684310,0x1076592843),(0x4297658310,0x1065497832),(0x6497852310,0x1320697854),(0x6497852310,0x1327690854),
        (0x6497852310,0x1327694850),(0x5397684120,0x0214385976),(0x5397684120,0x0216597843),(0x6497851320,0x0321697854),
        (0x4297658310,0x1765490832),(0x4297658310,0x1765492830),(0x4197658320,0x0765491832),(0x3197654820,0x0654397821),
        (0x6497852310,0x3210697854),(0x6497852310,0x3217690854),(0x6497852310,0x3217694850),(0x5397684120,0x2104385976),
        (0x5397684120,0x2106597843),(0x6497852301,0x3210697854),(0x5397684120,0x2176590843),(0x5397684120,0x2176593840),
        (0x5297684301,0x1076592843),(0x4297658301,0x1065497832),(0x6497851320,0x3210697854),(0x6497851320,0x3217690854),
        (0x6497851320,0x3217694850),(0x5397684021,0x2104385976),(0x5397684021,0x2106597843),(0x2047659381,0x7654293810),
        (0x3197654820,0x7654390821),(0x3197654820,0x7654391820),(0x3097654821,0x7654390821),(0x2097654381,0x6543297810)]),
     (0x3f3, [(0x6497853210,0x3210769854),(0x5397684210,0x2107659843),(0x6497852310,0x1032769854),(0x4297658310,0x1076549832),
        (0x6497852310,0x1320769854),(0x5397684120,0x0217659843),(0x6497851320,0x0321769854),(0x3197654820,0x0765439821),
        (0x6497852310,0x3210769854),(0x5397684120,0x2107659843),(0x6497852301,0x3210769854),(0x4297658301,0x1076549832),
        (0x6497851320,0x3210769854),(0x5397684021,0x2107659843),(0x2047659381,0x7654329810),(0x2097654381,0x7654329810)]),
     (0x1fd, [(0x6497853210,0x9763210485),(0x6497853210,0x9763215480),(0x5397684210,0x8432106597),(0x6497852310,0x9761032485),
        (0x5397684210,0x8432176590),(0x4297658310,0x8321065497),(0x6497852310,0x9761320485),(0x6497852310,0x9761325480),
        (0x5397684120,0x8430216597),(0x6497851320,0x9760321485),(0x4297658310,0x8321765490),(0x3197654820,0x8210654397),
        (0x6497852310,0x9763210485),(0x6497852310,0x9763215480),(0x5397684120,0x8432106597),(0x6497852301,0x9763210485),
        (0x5397684120,0x8432176590),(0x4297658301,0x8321065497),(0x6497851320,0x9763210485),(0x6497851320,0x9763215480),
        (0x5397684021,0x8432106597),(0x2047659381,0x9327654081),(0x3197654820,0x8217654390),(0x2097654381,0x8106543297),
        (0x5397684210,0x9765210384),(0x5397684210,0x9765214380),(0x5297684310,0x9765103284),(0x5397684120,0x9765021384),
        (0x5297684310,0x9765143280),(0x4197658320,0x8321065497),(0x5397684120,0x9765210384),(0x5397684120,0x9765214380),
        (0x5297684301,0x9765103284),(0x5397684021,0x9765210384),(0x4197658320,0x8321765490),(0x3097654821,0x8210654397),
        (0x4297658310,0x9765410283),(0x4297658310,0x9765413280),(0x4197658320,0x9765402183),(0x4297658301,0x9765410283),
        (0x4197658320,0x9765432180),(0x4097658321,0x9765421083),(0x3197654820,0x9765430182),(0x3197654820,0x9765432180),
        (0x3097654821,0x9765431082),(0x2097654381,0x9765432081)]),
     (0x2fd, [(0x6497853210,0x3976210485),(0x6497853210,0x3976215480),(0x5397684210,0x2843106597),(0x6497852310,0x1976032485),
        (0x5397684210,0x2843176590),(0x4297658310,0x1832065497),(0x6497852310,0x1976320485),(0x6497852310,0x1976325480),
        (0x5397684120,0x0843216597),(0x6497851320,0x0976321485),(0x4297658310,0x1832765490),(0x3197654820,0x0821654397),
        (0x5397684210,0x2976510384),(0x5397684210,0x2976514380),(0x5297684310,0x1976503284),(0x5397684120,0x0976521384),
        (0x5297684310,0x1976543280),(0x4197658320,0x0832165497),(0x4297658310,0x1976540283),(0x4297658310,0x1976543280),
        (0x4197658320,0x0976542183),(0x3197654820,0x0976543182),(0x6497853210,0x6973210485),(0x6497853210,0x6973215480),
        (0x5397684210,0x3842106597),(0x6497852310,0x6971032485),(0x5397684210,0x3842176590),(0x4297658310,0x2831065497),
        (0x6497852310,0x6971320485),(0x6497852310,0x6971325480),(0x5397684120,0x3840216597),(0x6497851320,0x6970321485),
        (0x4297658310,0x2831765490),(0x3197654820,0x1820654397),(0x6497852310,0x6973210485),(0x6497852310,0x6973215480),
        (0x5397684120,0x3842106597),(0x6497852301,0x6973210485),(0x5397684120,0x3842176590),(0x4297658301,0x2831065497),
        (0x6497851320,0x6973210485),(0x6497851320,0x6973215480),(0x5397684021,0x3842106597),(0x2047659381,0x2937654081),
        (0x3197654820,0x1827654390),(0x2097654381,0x0816543297),(0x5397684210,0x5976210384),(0x5397684210,0x5976214380),
        (0x5297684310,0x5976103284),(0x5397684120,0x5976021384),(0x5297684310,0x5976143280),(0x4197658320,0x1832065497),
        (0x5397684120,0x5976210384),(0x5397684120,0x5976214380),(0x5297684301,0x5976103284),(0x5397684021,0x5976210384),
        (0x4197658320,0x1832765490),(0x3097654821,0x0821654397),(0x4297658310,0x4976510283),(0x4297658310,0x4976513280),
        (0x4197658320,0x4976502183),(0x4297658301,0x4976510283),(0x4197658320,0x4976532180),(0x4097658321,0x4976521083),
        (0x3197654820,0x3976540182),(0x3197654820,0x3976542180),(0x3097654821,0x3976541082),(0x2097654381,0x2976543081),
        (0x0697854321,0x6854321097)]),
     (0x37d, [(0x6497853210,0x3297610485),(0x6497853210,0x3297615480),(0x5397684210,0x2184306597),(0x6497852310,0x1097632485),
        (0x5397684210,0x2184376590),(0x4297658310,0x1083265497),(0x5397684210,0x2197650384),(0x5397684210,0x2197654380),
        (0x5297684310,0x1097653284),(0x4297658310,0x1097654283),(0x6497853210,0x3697210485),(0x6497853210,0x3697215480),
        (0x5397684210,0x2384106597),(0x6497852310,0x1697032485),(0x5397684210,0x2384176590),(0x4297658310,0x1283065497),
        (0x6497852310,0x1697320485),(0x6497852310,0x1697325480),(0x5397684120,0x0384216597),(0x6497851320,0x0697321485),
        (0x4297658310,0x1283765490),(0x3197654820,0x0182654397),(0x5397684210,0x2597610384),(0x5397684210,0x2597614380),
        (0x5297684310,0x1597603284),(0x5397684120,0x0597621384),(0x5297684310,0x1597643280),(0x4197658320,0x0183265497),
        (0x4297658310,0x1497650283),(0x4297658310,0x1497653280),(0x4197658320,0x0497652183),(0x3197654820,0x0397654182),
        (0x1697854320,0x0685432197),(0x6497852310,0x3297610485),(0x6497852310,0x3297615480),(0x5397684120,0x2184306597),
        (0x6497852301,0x3297610485),(0x5397684120,0x2184376590),(0x4297658301,0x1083265497),(0x5397684120,0x2197650384),
        (0x5397684120,0x2197654380),(0x5297684301,0x1097653284),(0x4297658301,0x1097654283),(0x6497853210,0x7693210485),
        (0x6497853210,0x7693215480),(0x5397684210,0x4382106597),(0x6497852310,0x7691032485),(0x5397684210,0x4382176590),
        (0x4297658310,0x3281065497),(0x6497852310,0x7691320485),(0x6497852310,0x7691325480),(0x5397684120,0x4380216597),
        (0x6497851320,0x7690321485),(0x4297658310,0x3281765490),(0x3197654820,0x2180654397),(0x6497852310,0x7693210485),
        (0x6497852310,0x7693215480),(0x5397684120,0x4382106597),(0x6497852301,0x7693210485),(0x5397684120,0x4382176590),
        (0x4297658301,0x3281065497),(0x6497851320,0x7693210485),(0x6497851320,0x7693215480),(0x5397684021,0x4382106597),
        (0x2047659381,0x3297654081),(0x3197654820,0x2187654390),(0x2097654381,0x1086543297),(0x5397684210,0x6597210384),
        (0x5397684210,0x6597214380),(0x5297684310,0x6597103284),(0x5397684120,0x6597021384),(0x5297684310,0x6597143280),
        (0x4197658320,0x2183065497),(0x5397684120,0x6597210384),(0x5397684120,0x6597214380),(0x5297684301,0x6597103284),
        (0x5397684021,0x6597210384),(0x4197658320,0x2183765490),(0x3097654821,0x1082654397),(0x4297658310,0x5497610283),
        (0x4297658310,0x5497613280),(0x4197658320,0x5497602183),(0x4297658301,0x5497610283),(0x4197658320,0x5497632180),
        (0x4097658321,0x5497621083),(0x3197654820,0x4397650182),(0x3197654820,0x4397652180),(0x3097654821,0x4397651082),
        (0x2097654381,0x3297654081),(0x1697854320,0x7685432190),(0x0597684321,0x6584321097)]),
     (0x3bd, [(0x6497853210,0x3219760485),(0x6497853210,0x3219765480),(0x5397684210,0x2108436597),(0x5397684210,0x2109765384),
        (0x6497853210,0x3269710485),(0x6497853210,0x3269715480),(0x5397684210,0x2138406597),(0x6497852310,0x1069732485),
        (0x5397684210,0x2138476590),(0x4297658310,0x1028365497),(0x5397684210,0x2159760384),(0x5397684210,0x2159764380),
        (0x5297684310,0x1059763284),(0x4297658310,0x1049765283),(0x2697854310,0x1068543297),(0x6497852310,0x1329760485),
        (0x6497852310,0x1329765480),(0x5397684120,0x0218436597),(0x5397684120,0x0219765384),(0x6497853210,0x3769210485),
        (0x6497853210,0x3769215480),(0x5397684210,0x2438106597),(0x6497852310,0x1769032485),(0x5397684210,0x2438176590),
        (0x4297658310,0x1328065497),(0x6497852310,0x1769320485),(0x6497852310,0x1769325480),(0x5397684120,0x0438216597),
        (0x6497851320,0x0769321485),(0x4297658310,0x1328765490),(0x3197654820,0x0218654397),(0x5397684210,0x2659710384),
        (0x5397684210,0x2659714380),(0x5297684310,0x1659703284),(0x5397684120,0x0659721384),(0x5297684310,0x1659743280),
        (0x4197658320,0x0218365497),(0x4297658310,0x1549760283),(0x4297658310,0x1549763280),(0x4197658320,0x0549762183),
        (0x3197654820,0x0439765182),(0x2697854310,0x1768543290),(0x1597684320,0x0658432197),(0x6497852310,0x3219760485),
        (0x6497852310,0x3219765480),(0x5397684120,0x2108436597),(0x5397684120,0x2109765384),(0x6497852310,0x3269710485),
        (0x6497852310,0x3269715480),(0x5397684120,0x2138406597),(0x6497852301,0x3269710485),(0x5397684120,0x2138476590),
        (0x4297658301,0x1028365497),(0x5397684120,0x2159760384),(0x5397684120,0x2159764380),(0x5297684301,0x1059763284),
        (0x4297658301,0x1049765283),(0x2697854301,0x1068543297),(0x6497851320,0x3219760485),(0x6497851320,0x3219765480),
        (0x5397684021,0x2108436597),(0x5397684021,0x2109765384),(0x5397684210,0x7659210384),(0x5397684210,0x7659214380),
        (0x5297684310,0x7659103284),(0x5397684120,0x7659021384),(0x5297684310,0x7659143280),(0x4197658320,0x3218065497),
        (0x5397684120,0x7659210384),(0x5397684120,0x7659214380),(0x5297684301,0x7659103284),(0x5397684021,0x7659210384),
        (0x4197658320,0x3218765490),(0x3097654821,0x2108654397),(0x4297658310,0x6549710283),(0x4297658310,0x6549713280),
        (0x4197658320,0x6549702183),(0x4297658301,0x6549710283),(0x4197658320,0x6549732180),(0x4097658321,0x6549721083),
        (0x3197654820,0x5439760182),(0x3197654820,0x5439762180),(0x3097654821,0x5439761082),(0x2097654381,0x4329765081),
        (0x1597684320,0x7658432190),(0x0497658321,0x6548321097)]),
     (0x3dd, [(0x6497853210,0x3210976485),(0x6497853210,0x3216970485),(0x6497853210,0x3216975480),(0x5397684210,0x2103846597),
        (0x5397684210,0x2105976384),(0x3697854210,0x2106854397),(0x6497852310,0x1032976485),(0x6497853210,0x3276910485),
        (0x6497853210,0x3276915480),(0x5397684210,0x2143806597),(0x6497852310,0x1076932485),(0x5397684210,0x2143876590),
        (0x4297658310,0x1032865497),(0x5397684210,0x2165970384),(0x5397684210,0x2165974380),(0x5297684310,0x1065973284),
        (0x4297658310,0x1054976283),(0x3697854210,0x2176854390),(0x2597684310,0x1065843297),(0x6497852310,0x1320976485),
        (0x6497852310,0x1326970485),(0x6497852310,0x1326975480),(0x5397684120,0x0213846597),(0x5397684120,0x0215976384),
        (0x3697854120,0x0216854397),(0x6497851320,0x0321976485),(0x5397684210,0x2765910384),(0x5397684210,0x2765914380),
        (0x5297684310,0x1765903284),(0x5397684120,0x0765921384),(0x5297684310,0x1765943280),(0x4197658320,0x0321865497),
        (0x4297658310,0x1654970283),(0x4297658310,0x1654973280),(0x4197658320,0x0654972183),(0x3197654820,0x0543976182),
        (0x2597684310,0x1765843290),(0x1597684320,0x0321976584),(0x6497852310,0x3210976485),(0x6497852310,0x3216970485),
        (0x6497852310,0x3216975480),(0x5397684120,0x2103846597),(0x5397684120,0x2105976384),(0x3697854120,0x2106854397),
        (0x6497852301,0x3210976485),(0x6497852310,0x3276910485),(0x6497852310,0x3276915480),(0x5397684120,0x2143806597),
        (0x6497852301,0x3276910485),(0x5397684120,0x2143876590),(0x4297658301,0x1032865497),(0x5397684120,0x2165970384),
        (0x5397684120,0x2165974380),(0x5297684301,0x1065973284),(0x4297658301,0x1054976283),(0x3697854120,0x2176854390),
        (0x2597684301,0x1065843297),(0x6497851320,0x3210976485),(0x6497851320,0x3216970485),(0x6497851320,0x3216975480),
        (0x5397684021,0x2103846597),(0x5397684021,0x2105976384),(0x3697854021,0x2106854397),(0x2047659381,0x7654932081),
        (0x4297658310,0x7654910283),(0x4297658310,0x7654913280),(0x4197658320,0x7654902183),(0x4297658301,0x7654910283),
        (0x4197658320,0x7654932180),(0x4097658321,0x7654921083),(0x3197654820,0x6543970182),(0x3197654820,0x6543972180),
        (0x3097654821,0x6543971082),(0x2097654381,0x5432976081),(0x1597684320,0x4321976580),(0x0597684321,0x3210976584)]),
     (0x3ed, [(0x6497853210,0x3210697485),(0x4697853210,0x3210685497),(0x6497853210,0x3217690485),(0x6497853210,0x3217695480),
        (0x5397684210,0x2104386597),(0x5397684210,0x2106597384),(0x4697853210,0x3217685490),(0x3697854210,0x2104397685),
        (0x6497852310,0x1032697485),(0x4697852310,0x1032685497),(0x5397684210,0x2176590384),(0x5397684210,0x2176594380),
        (0x5297684310,0x1076593284),(0x4297658310,0x1065497283),(0x3697854210,0x2154397680),(0x2697854310,0x1043297685),
        (0x6497852310,0x1320697485),(0x4697852310,0x1320685497),(0x6497852310,0x1327690485),(0x6497852310,0x1327695480),
        (0x5397684120,0x0214386597),(0x5397684120,0x0216597384),(0x4697852310,0x1327685490),(0x3697854120,0x0214397685),
        (0x6497851320,0x0321697485),(0x4697851320,0x0321685497),(0x4297658310,0x1765490283),(0x4297658310,0x1765493280),
        (0x4197658320,0x0765492183),(0x3197654820,0x0654397182),(0x2697854310,0x1543297680),(0x1697854320,0x0432197685),
        (0x6497852310,0x3210697485),(0x4697852310,0x3210685497),(0x6497852310,0x3217690485),(0x6497852310,0x3217695480),
        (0x5397684120,0x2104386597),(0x5397684120,0x2106597384),(0x4697852310,0x3217685490),(0x3697854120,0x2104397685),
        (0x6497852301,0x3210697485),(0x4697852301,0x3210685497),(0x5397684120,0x2176590384),(0x5397684120,0x2176594380),
        (0x5297684301,0x1076593284),(0x4297658301,0x1065497283),(0x3697854120,0x2154397680),(0x2697854301,0x1043297685),
        (0x6497851320,0x3210697485),(0x4697851320,0x3210685497),(0x6497851320,0x3217690485),(0x6497851320,0x3217695480),
        (0x5397684021,0x2104386597),(0x5397684021,0x2106597384),(0x4697851320,0x3217685490),(0x3697854021,0x2104397685),
        (0x2047659381,0x7654293081),(0x4697850321,0x3210685497),(0x3197654820,0x7654390182),(0x3197654820,0x7654392180),
        (0x3097654821,0x7654391082),(0x2097654381,0x6543297081),(0x1697854320,0x5432197680),(0x0697854321,0x4321097685)]),
     (0x3f5, [(0x6497853210,0x3210769485),(0x5397684210,0x2107659384),(0x6497852310,0x1032769485),(0x4297658310,0x1076549283),
        (0x6497852310,0x1320769485),(0x5397684120,0x0217659384),(0x6497851320,0x0321769485),(0x3197654820,0x0765439182),
        (0x6497852310,0x3210769485),(0x5397684120,0x2107659384),(0x6497852301,0x3210769485),(0x4297658301,0x1076549283),
        (0x6497851320,0x3210769485),(0x5397684021,0x2107659384),(0x2047659381,0x7654329081),(0x2097654381,0x7654329081)]),
     (0x3f9, []),
     (0x1fe, [(0x6497853210,0x9763210548),(0x5397684210,0x8432107659),(0x6497852310,0x9761032548),(0x4297658310,0x8321076549),
        (0x6497852310,0x9761320548),(0x5397684120,0x8430217659),(0x6497851320,0x9760321548),(0x3197654820,0x8210765439),
        (0x6497852310,0x9763210548),(0x5397684120,0x8432107659),(0x6497852301,0x9763210548),(0x4297658301,0x8321076549),
        (0x6497851320,0x9763210548),(0x5397684021,0x8432107659),(0x2047659381,0x9327654108),(0x2097654381,0x8107654329),
        (0x5397684210,0x9765210438),(0x5297684310,0x9765104328),(0x5397684120,0x9765021438),(0x4197658320,0x8321076549),
        (0x5397684120,0x9765210438),(0x5297684301,0x9765104328),(0x5397684021,0x9765210438),(0x3097654821,0x8210765439),
        (0x4297658310,0x9765410328),(0x4197658320,0x9765403218),(0x4297658301,0x9765410328),(0x4097658321,0x9765432108),
        (0x3197654820,0x9765430218),(0x3097654821,0x9765432108),(0x2097654381,0x9765432108)]),
     (0x2fe, [(0x6497853210,0x3976210548),(0x5397684210,0x2843107659),(0x6497852310,0x1976032548),(0x4297658310,0x1832076549),
        (0x6497852310,0x1976320548),(0x5397684120,0x0843217659),(0x6497851320,0x0976321548),(0x3197654820,0x0821765439),
        (0x5397684210,0x2976510438),(0x5297684310,0x1976504328),(0x5397684120,0x0976521438),(0x4197658320,0x0832176549),
        (0x4297658310,0x1976540328),(0x4197658320,0x0976543218),(0x3197654820,0x0976543218),(0x6497853210,0x6973210548),
        (0x5397684210,0x3842107659),(0x6497852310,0x6971032548),(0x4297658310,0x2831076549),(0x6497852310,0x6971320548),
        (0x5397684120,0x3840217659),(0x6497851320,0x6970321548),(0x3197654820,0x1820765439),(0x6497852310,0x6973210548),
        (0x5397684120,0x3842107659),(0x6497852301,0x6973210548),(0x4297658301,0x2831076549),(0x6497851320,0x6973210548),
        (0x5397684021,0x3842107659),(0x2047659381,0x2937654108),(0x2097654381,0x0817654329),(0x5397684210,0x5976210438),
        (0x5297684310,0x5976104328),(0x5397684120,0x5976021438),(0x4197658320,0x1832076549),(0x5397684120,0x5976210438),
        (0x5297684301,0x5976104328),(0x5397684021,0x5976210438),(0x3097654821,0x0821765439),(0x4297658310,0x4976510328),
        (0x4197658320,0x4976503218),(0x4297658301,0x4976510328),(0x4097658321,0x4976532108),(0x3197654820,0x3976540218),
        (0x3097654821,0x3976542108),(0x2097654381,0x2976543108)]),
     (0x37e, [(0x6497853210,0x3297610548),(0x5397684210,0x2184307659),(0x6497852310,0x1097632548),(0x4297658310,0x1083276549),
        (0x5397684210,0x2197650438),(0x5297684310,0x1097654328),(0x4297658310,0x1097654328),(0x6497853210,0x3697210548),
        (0x5397684210,0x2384107659),(0x6497852310,0x1697032548),(0x4297658310,0x1283076549),(0x6497852310,0x1697320548),
        (0x5397684120,0x0384217659),(0x6497851320,0x0697321548),(0x3197654820,0x0182765439),(0x5397684210,0x2597610438),
        (0x5297684310,0x1597604328),(0x5397684120,0x0597621438),(0x4197658320,0x0183276549),(0x4297658310,0x1497650328),
        (0x4197658320,0x0497653218),(0x3197654820,0x0397654218),(0x6497852310,0x3297610548),(0x5397684120,0x2184307659),
        (0x6497852301,0x3297610548),(0x4297658301,0x1083276549),(0x5397684120,0x2197650438),(0x5297684301,0x1097654328),
        (0x4297658301,0x1097654328),(0x6497853210,0x7693210548),(0x5397684210,0x4382107659),(0x6497852310,0x7691032548),
        (0x4297658310,0x3281076549),(0x6497852310,0x7691320548),(0x5397684120,0x4380217659),(0x6497851320,0x7690321548),
        (0x3197654820,0x2180765439),(0x6497852310,0x7693210548),(0x5397684120,0x4382107659),(0x6497852301,0x7693210548),
        (0x4297658301,0x3281076549),(0x6497851320,0x7693210548),(0x5397684021,0x4382107659),(0x2047659381,0x3297654108),
        (0x2097654381,0x1087654329),(0x5397684210,0x6597210438),(0x5297684310,0x6597104328),(0x5397684120,0x6597021438),
        (0x4197658320,0x2183076549),(0x5397684120,0x6597210438),(0x5297684301,0x6597104328),(0x5397684021,0x6597210438),
        (0x3097654821,0x1082765439),(0x4297658310,0x5497610328),(0x4197658320,0x5497603218),(0x4297658301,0x5497610328),
        (0x4097658321,0x5497632108),(0x3197654820,0x4397650218),(0x3097654821,0x4397652108),(0x2097654381,0x3297654108),
        (0x0697854321,0x7685432109)]),
     (0x3be, [(0x6497853210,0x3219760548),(0x5397684210,0x2108437659),(0x5397684210,0x2109765438),(0x6497853210,0x3269710548),
        (0x5397684210,0x2138407659),(0x6497852310,0x1069732548),(0x4297658310,0x1028376549),(0x5397684210,0x2159760438),
        (0x5297684310,0x1059764328),(0x4297658310,0x1049765328),(0x6497852310,0x1329760548),(0x5397684120,0x0218437659),
        (0x5397684120,0x0219765438),(0x6497853210,0x3769210548),(0x5397684210,0x2438107659),(0x6497852310,0x1769032548),
        (0x4297658310,0x1328076549),(0x6497852310,0x1769320548),(0x5397684120,0x0438217659),(0x6497851320,0x0769321548),
        (0x3197654820,0x0218765439),(0x5397684210,0x2659710438),(0x5297684310,0x1659704328),(0x5397684120,0x0659721438),
        (0x4197658320,0x0218376549),(0x4297658310,0x1549760328),(0x4197658320,0x0549763218),(0x3197654820,0x0439765218),
        (0x1697854320,0x0768543219),(0x6497852310,0x3219760548),(0x5397684120,0x2108437659),(0x5397684120,0x2109765438),
        (0x6497852310,0x3269710548),(0x5397684120,0x2138407659),(0x6497852301,0x3269710548),(0x4297658301,0x1028376549),
        (0x5397684120,0x2159760438),(0x5297684301,0x1059764328),(0x4297658301,0x1049765328),(0x6497851320,0x3219760548),
        (0x5397684021,0x2108437659),(0x5397684021,0x2109765438),(0x5397684210,0x7659210438),(0x5297684310,0x7659104328),
        (0x5397684120,0x7659021438),(0x4197658320,0x3218076549),(0x5397684120,0x7659210438),(0x5297684301,0x7659104328),
        (0x5397684021,0x7659210438),(0x3097654821,0x2108765439),(0x4297658310,0x6549710328),(0x4197658320,0x6549703218),
        (0x4297658301,0x6549710328),(0x4097658321,0x6549732108),(0x3197654820,0x5439760218),(0x3097654821,0x5439762108),
        (0x2097654381,0x4329765108),(0x0597684321,0x7658432109)]),
     (0x3de, [(0x6497853210,0x3210976548),(0x6497853210,0x3216970548),(0x5397684210,0x2103847659),(0x5397684210,0x2105976438),
        (0x6497852310,0x1032976548),(0x6497853210,0x3276910548),(0x5397684210,0x2143807659),(0x6497852310,0x1076932548),
        (0x4297658310,0x1032876549),(0x5397684210,0x2165970438),(0x5297684310,0x1065974328),(0x4297658310,0x1054976328),
        (0x2697854310,0x1076854329),(0x6497852310,0x1320976548),(0x6497852310,0x1326970548),(0x5397684120,0x0213847659),
        (0x5397684120,0x0215976438),(0x6497851320,0x0321976548),(0x5397684210,0x2765910438),(0x5297684310,0x1765904328),
        (0x5397684120,0x0765921438),(0x4197658320,0x0321876549),(0x4297658310,0x1654970328),(0x4197658320,0x0654973218),
        (0x3197654820,0x0543976218),(0x1597684320,0x0765843219),(0x6497852310,0x3210976548),(0x6497852310,0x3216970548),
        (0x5397684120,0x2103847659),(0x5397684120,0x2105976438),(0x6497852301,0x3210976548),(0x6497852310,0x3276910548),
        (0x5397684120,0x2143807659),(0x6497852301,0x3276910548),(0x4297658301,0x1032876549),(0x5397684120,0x2165970438),
        (0x5297684301,0x1065974328),(0x4297658301,0x1054976328),(0x2697854301,0x1076854329),(0x6497851320,0x3210976548),
        (0x6497851320,0x3216970548),(0x5397684021,0x2103847659),(0x5397684021,0x2105976438),(0x2047659381,0x7654932108),
        (0x4297658310,0x7654910328),(0x4197658320,0x7654903218),(0x4297658301,0x7654910328),(0x4097658321,0x7654932108),
        (0x3197654820,0x6543970218),(0x3097654821,0x6543972108),(0x2097654381,0x5432976108),(0x0497658321,0x7654832109)]),
     (0x3ee, [(0x6497853210,0x3210697548),(0x6497853210,0x3217690548),(0x5397684210,0x2104387659),(0x5397684210,0x2106597438),
        (0x3697854210,0x2107685439),(0x6497852310,0x1032697548),(0x5397684210,0x2176590438),(0x5297684310,0x1076594328),
        (0x4297658310,0x1065497328),(0x2597684310,0x1076584329),(0x6497852310,0x1320697548),(0x6497852310,0x1327690548),
        (0x5397684120,0x0214387659),(0x5397684120,0x0216597438),(0x3697854120,0x0217685439),(0x6497851320,0x0321697548),
        (0x4297658310,0x1765490328),(0x4197658320,0x0765493218),(0x3197654820,0x0654397218),(0x1597684320,0x0432197658),
        (0x6497852310,0x3210697548),(0x6497852310,0x3217690548),(0x5397684120,0x2104387659),(0x5397684120,0x2106597438),
        (0x3697854120,0x2107685439),(0x6497852301,0x3210697548),(0x5397684120,0x2176590438),(0x5297684301,0x1076594328),
        (0x4297658301,0x1065497328),(0x2597684301,0x1076584329),(0x6497851320,0x3210697548),(0x6497851320,0x3217690548),
        (0x5397684021,0x2104387659),(0x5397684021,0x2106597438),(0x3697854021,0x2107685439),(0x2047659381,0x7654293108),
        (0x3197654820,0x7654390218),(0x3097654821,0x7654392108),(0x2097654381,0x6543297108),(0x0597684321,0x4321097658)]),
     (0x3f6, [(0x6497853210,0x3210769548),(0x4697853210,0x3210768549),(0x5397684210,0x2107659438),(0x3697854210,0x2105439768),
        (0x6497852310,0x1032769548),(0x4697852310,0x1032768549),(0x4297658310,0x1076549328),(0x2697854310,0x1054329768),
        (0x6497852310,0x1320769548),(0x4697852310,0x1320768549),(0x5397684120,0x0217659438),(0x3697854120,0x0215439768),
        (0x6497851320,0x0321769548),(0x4697851320,0x0321768549),(0x3197654820,0x0765439218),(0x1697854320,0x0543219768),
        (0x6497852310,0x3210769548),(0x4697852310,0x3210768549),(0x5397684120,0x2107659438),(0x3697854120,0x2105439768),
        (0x6497852301,0x3210769548),(0x4697852301,0x3210768549),(0x4297658301,0x1076549328),(0x2697854301,0x1054329768),
        (0x6497851320,0x3210769548),(0x4697851320,0x3210768549),(0x5397684021,0x2107659438),(0x3697854021,0x2105439768),
        (0x2047659381,0x7654329108),(0x4697850321,0x3210768549),(0x2097654381,0x7654329108),(0x0697854321,0x5432109768)]),
     (0x3fa, []),
     (0x3fc, [])])
    (add_name graph10_0 (
      add_name graph10_1 (
      add_name graph10_2 (
      add_name graph10_3 (
      add_name graph10_4 (
      add_name graph10_5 (
      add_name graph10_6 (
      add_name graph10_7 (
      add_name graph10_8 (
      add_name graph10_9 (
      add_name graph10_10 (
      add_name graph10_11 (
      add_name graph10_12 (
      add_name graph10_13 (
      add_name graph10_14 (
      add_name graph10_15 (
      add_name graph10_16 (
      add_name graph10_17 (
      add_name graph10_18 (
      add_name graph10_19 (
      add_name graph10_20 (
      add_name graph10_21 (
      add_name graph10_22 (
      add_name graph10_23 (
      add_name graph10_24 (
      add_name graph10_25 (
      add_name graph10_26 (
      add_name graph10_27 (
      add_name graph10_28 (
      add_name graph10_29 (
      add_name graph10_30 (
      add_name graph10_31 (
      add_name graph10_32 (
      add_name graph10_33 (no_names))))))))))))))))))))))))))))))))))) (by decide +kernel)

/-! ### 11 ports -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_0 : Shape 11 0x642a7958310 :=
  classified (r:=3) (cs:=
    [⟨⟨0xa9867453210,[0],[(160,240),(161,240),(162,240),(163,240),(428,240),(429,240),(430,240),(431,240)],[],[]⟩,
       [(0xa9867453210,0x9a854763201),(0xa9867542310,0x98a54327601),(0xa9876452310,0x89a32547601)]⟩,
     ⟨⟨0xa9845673210,[0],[(160,240),(161,240),(162,240),(163,240),(428,240),(429,240),(430,240),(431,240),(560,0),(561,0),(562,0),(563,0),(828,0),(829,0),(830,0),(831,0),(1216,0),(1217,0),(1218,0),(1219,0),(1484,0),(1485,0),(1486,0),(1487,0)],[],[]⟩,
       [(0xa9823546710,0x98a54327601),(0xa9845673210,0x9a854763201),(0xa9876234510,0x89a32547601)]⟩,
     ⟨⟨0x89a74365210,[0],[(352,1400),(353,1400),(354,1400),(355,1400)],[],[]⟩,
       [(0x89a56723410,0x89a32547601),(0x89a74365210,0xa9876543201),(0x9a836527410,0x8a932765401),(0x9a872345610,0xa8976325401),
        (0xa8934567210,0x9a854763201),(0xa8952743610,0x98a54327601)]⟩,
     ⟨⟨0xa9867452310,[0],[(168,252),(169,252),(170,252),(171,252)],[],[]⟩,
       [(0xa9867452310,0x89a32547601)]⟩,
     ⟨⟨0xa9845672310,[0],[(168,252),(169,252),(170,252),(171,252),(568,12),(569,12),(570,12),(571,12),(1224,12),(1225,12),(1226,12),(1227,12)],[],[]⟩,
       [(0xa9823456710,0x98a54327601),(0xa9845672310,0x9a854763201),(0xa9867234510,0x89a32547601)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_1 : Shape 11 0x462a7958310 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_2 : Shape 11 0x264a7958310 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_3 : Shape 11 0x531a7694820 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_4 : Shape 11 0x361a7954820 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_5 : Shape 11 0x461a7958320 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_6 : Shape 11 0x164a7958320 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_7 : Shape 11 0x642a7958301 :=
  classified (r:=3) (cs:=
    [⟨⟨0xa9867453210,[0],[(160,240),(163,240),(428,240),(431,240)],[],[]⟩,
       [(0xa9867453210,0x9a854763201),(0xa9867542310,0x98a54327601),(0xa9876452310,0x89a32547601)]⟩,
     ⟨⟨0xa9845673210,[0],[(160,240),(163,240),(428,240),(431,240),(560,0),(563,0),(828,0),(831,0),(1216,0),(1219,0),(1484,0),(1487,0)],[],[]⟩,
       [(0xa9823546710,0x98a54327601),(0xa9845673210,0x9a854763201),(0xa9876234510,0x89a32547601)]⟩,
     ⟨⟨0x89a74365210,[0],[(352,1400),(355,1400)],[],[]⟩,
       [(0x89a56723410,0x89a32547601),(0x89a74365210,0xa9876543201),(0x9a836527410,0x8a932765401),(0x9a872345610,0xa8976325401),
        (0xa8934567210,0x9a854763201),(0xa8952743610,0x98a54327601)]⟩,
     ⟨⟨0xa9867452310,[0],[(168,252),(171,252)],[],[]⟩,
       [(0xa9867452310,0x89a32547601)]⟩,
     ⟨⟨0xa9845672310,[0],[(168,252),(171,252),(568,12),(571,12),(1224,12),(1227,12)],[],[]⟩,
       [(0xa9823456710,0x98a54327601),(0xa9845672310,0x9a854763201),(0xa9867234510,0x89a32547601)]⟩,
     ⟨⟨0xa8976143052,[0],[(518,807),(1734,807)],[],[]⟩,
       [(0x89a06543127,0x9a854763201),(0x89a16543072,0x9a854763210),(0x89a70541236,0x8a932765410),(0x89a71540263,0x8a932765401),
        (0x9a806513247,0x98a54327601),(0x9a816503274,0x98a54327610),(0x9a870143256,0x89a32547610),(0x9a871043265,0x89a32547601),
        (0xa8976043125,0xa9876543201),(0xa8976143052,0xa9876543210),(0xa8976501234,0xa8976325410),(0xa8976510243,0xa8976325401)]⟩,
     ⟨⟨0xa8967143052,[0],[(646,999)],[],[]⟩,
       [(0x89a06453127,0x9a854763201),(0x89a16453072,0x9a854763210),(0x89a70451236,0x8a932765410),(0x89a71450263,0x8a932765401),
        (0x9a806512347,0x98a54327601),(0x9a816502374,0x98a54327610),(0x9a870142356,0x89a32547610),(0x9a871042365,0x89a32547601),
        (0xa8967043125,0xa9876543201),(0xa8967143052,0xa9876543210),(0xa8967501234,0xa8976325410),(0xa8967510243,0xa8976325401)]⟩,
     ⟨⟨0xa9843176052,[0],[(169,255),(828,0),(1219,0)],[],[0x489213a5760,0x498215a3760,0xa1875623490,0xa9678521430]⟩,
       [(0xa9803216547,0x98a54327601),(0xa9805634127,0x9a854763201),(0xa9813206574,0x98a54327610),(0xa9815634072,0x9a854763210),
        (0xa9820134756,0x89a32547610),(0xa9821034765,0x89a32547601),(0xa9825601734,0xa8976325410),(0xa9825610743,0xa8976325401),
        (0xa9840271536,0x8a932765410),(0xa9841270563,0x8a932765401),(0xa9843076125,0xa9876543201),(0xa9843176052,0xa9876543210)]⟩,
     ⟨⟨0xa8943176052,[0],[(1734,807)],[],[]⟩,
       [(0x89a05634127,0x9a854763201),(0x89a15634072,0x9a854763210),(0x89a40271536,0x8a932765410),(0x89a41270563,0x8a932765401),
        (0x9a803216547,0x98a54327601),(0x9a813206574,0x98a54327610),(0x9a820134756,0x89a32547610),(0x9a821034765,0x89a32547601),
        (0xa8925601734,0xa8976325410),(0xa8925610743,0xa8976325401),(0xa8943076125,0xa9876543201),(0xa8943176052,0xa9876543210)]⟩,
     ⟨⟨0xa8934167052,[0],[(403,984),(1734,807)],[],[]⟩,
       [(0x89a04365127,0x9a854763201),(0x89a14365072,0x9a854763210),(0x89a50721436,0x8a932765410),(0x89a51720463,0x8a932765401),
        (0x9a802315647,0x98a54327601),(0x9a812305674,0x98a54327610),(0x9a830127456,0x89a32547610),(0x9a831027465,0x89a32547601),
        (0xa8934067125,0xa9876543201),(0xa8934167052,0xa9876543210),(0xa8952701634,0xa8976325410),(0xa8952710643,0xa8976325401)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_8 : Shape 11 0x462a7958301 :=
  classified (r:=3) (cs:=
    [⟨⟨0x9a812305674,[1536],[(1310,147),(587,108)],[],[]⟩,
       [(0x9a802315647,0xa9876543201),(0x9a812305674,0xa9876543210),(0x9a830127456,0x9a854763210),(0x9a831027465,0x9a854763201)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_9 : Shape 11 0x264a7958301 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_10 : Shape 11 0x420a7659381 :=
  classified (r:=3) (cs:=
    [⟨⟨0x9a852710643,[160],[(1415,1604)],[],[]⟩,
       [(0x89a50734126,0xa8976541032),(0x9a852710643,0xa9876543210)]⟩,
     ⟨⟨0x89a24160753,[80],[(828,1314)],[],[]⟩,
       [(0x89a24160753,0xa9876543210),(0x9a804365127,0xa8976541032)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_11 : Shape 11 0x520a7694381 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_12 : Shape 11 0x250a7694381 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_13 : Shape 11 0x260a7954381 :=
  classified (r:=3) (cs:=
    [⟨⟨0x9a834067125,[216],[(1475,1536)],[],[]⟩,
       [(0x9a834067125,0xa9876543210)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_14 : Shape 11 0x360a7954821 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_15 : Shape 11 0x460a7958321 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_16 : Shape 11 0x063a7954821 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph11_17 : Shape 11 0x064a7958321 :=
  classified (r:=3) (cs:=
    []) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 90000000 in
theorem sized11 : Solved 11 :=
  solve_size (names:=[0x642a7958310,0x462a7958310,0x264a7958310,0x531a7694820,0x361a7954820,0x461a7958320,0x164a7958320,0x642a7958301,0x462a7958301,0x264a7958301,0x420a7659381,0x520a7694381,0x250a7694381,0x260a7954381,0x360a7954821,0x460a7958321,0x063a7954821,0x064a7958321]) (rows:=
    [(0xff, []),
     (0x17f, []),
     (0x27f, []),
     (0x47f, []),
     (0x1bf, []),
     (0x2bf, []),
     (0x4bf, []),
     (0x33f, []),
     (0x53f, []),
     (0x63f, []),
     (0x1df, []),
     (0x2df, []),
     (0x4df, []),
     (0x35f, []),
     (0x55f, []),
     (0x65f, []),
     (0x39f, []),
     (0x59f, []),
     (0x69f, []),
     (0x71f, []),
     (0x1ef, []),
     (0x2ef, []),
     (0x4ef, []),
     (0x36f, [(0x642a7958310,0xa7695483210),(0x642a7958301,0xa7695483210),(0x531a7694820,0x943821a7650),(0x420a7659381,0x932810a7654),
        (0x462a7958310,0x832a7695410),(0x462a7958301,0x832a7695410),(0x361a7954820,0x821a7695430),(0x260a7954381,0x810a7695432),
        (0x462a7958310,0xa7695483210),(0x462a7958301,0xa7695483210),(0x461a7958320,0xa7695483210),(0x460a7958321,0xa7695483210),
        (0x264a7958310,0xa7695483210),(0x264a7958301,0xa7695483210),(0x164a7958320,0xa7695483210),(0x064a7958321,0xa7695483210)]),
     (0x56f, [(0x642a7958310,0x6a795483210),(0x642a7958301,0x6a795483210),(0x531a7694820,0x394821a7650),(0x420a7659381,0x293810a7654),
        (0x462a7958310,0x283a7695410),(0x462a7958301,0x283a7695410),(0x361a7954820,0x182a7695430),(0x260a7954381,0x081a7695432)]),
     (0x66f, [(0x642a7958310,0x76a95483210),(0x642a7958301,0x76a95483210),(0x531a7694820,0x439821a7650),(0x420a7659381,0x329810a7654),
        (0x462a7958310,0x328a7695410),(0x462a7958301,0x328a7695410),(0x361a7954820,0x218a7695430),(0x260a7954381,0x108a7695432)]),
     (0x3af, [(0x642a7958310,0xa7649583210),(0x642a7958301,0xa7649583210),(0x531a7694820,0x943182a7650),(0x420a7659381,0x932081a7654)]),
     (0x5af, [(0x642a7958310,0x6a749583210),(0x642a7958301,0x6a749583210),(0x531a7694820,0x394182a7650),(0x420a7659381,0x293081a7654),
        (0x462a7958310,0x6954a783210),(0x462a7958301,0x6954a783210),(0x461a7958320,0x6954a783210),(0x460a7958321,0x6954a783210)]),
     (0x6af, [(0x642a7958310,0x76a49583210),(0x642a7958301,0x76a49583210),(0x531a7694820,0x439182a7650),(0x420a7659381,0x329081a7654)]),
     (0x72f, []),
     (0x3cf, [(0x642a7958310,0xa7654983210),(0x642a7958301,0xa7654983210),(0x531a7694820,0x943218a7650),(0x420a7659381,0x932108a7654)]),
     (0x5cf, [(0x642a7958310,0x6a754983210),(0x642a7958301,0x6a754983210),(0x531a7694820,0x394218a7650),(0x420a7659381,0x293108a7654)]),
     (0x6cf, [(0x642a7958310,0x76a54983210),(0x642a7958301,0x76a54983210),(0x531a7694820,0x439218a7650),(0x420a7659381,0x329108a7654),
        (0x462a7958310,0x76954a83210),(0x462a7958301,0x76954a83210),(0x461a7958320,0x76954a83210),(0x460a7958321,0x76954a83210)]),
     (0x74f, []),
     (0x78f, []),
     (0x1f7, []),
     (0x2f7, []),
     (0x4f7, []),
     (0x377, [(0x642a7958310,0xa7695418320),(0x531a7694820,0x9438210a765),(0x642a7958310,0xa7695428310),(0x642a7958301,0xa7695428310),
        (0x531a7694820,0x9438215a760),(0x420a7659381,0x9328104a765),(0x531a7694820,0x943a7658210),(0x520a7694381,0x810a7659432),
        (0x361a7954820,0x8219543a760),(0x250a7694381,0x810a7659432),(0x462a7958310,0xa7695418320),(0x461a7958320,0xa7695408321),
        (0x462a7958310,0xa7695428310),(0x462a7958301,0xa7695428310),(0x461a7958320,0xa7695418320),(0x460a7958321,0xa7695408321),
        (0x361a7954820,0xa7695438210),(0x360a7954821,0xa7695438210),(0x164a7958320,0x9548321a760),(0x063a7954821,0xa7695438210)]),
     (0x577, [(0x642a7958310,0x6a795418320),(0x531a7694820,0x3948210a765),(0x642a7958310,0x6a795428310),(0x642a7958301,0x6a795428310),
        (0x531a7694820,0x3948215a760),(0x420a7659381,0x2938104a765),(0x531a7694820,0x394a7658210),(0x520a7694381,0x081a7659432),
        (0x361a7954820,0x1829543a760),(0x250a7694381,0x081a7659432)]),
     (0x677, [(0x642a7958310,0x76a95418320),(0x531a7694820,0x4398210a765),(0x642a7958310,0x76a95428310),(0x642a7958301,0x76a95428310),
        (0x531a7694820,0x4398215a760),(0x420a7659381,0x3298104a765),(0x531a7694820,0x439a7658210),(0x520a7694381,0x108a7659432),
        (0x361a7954820,0x2189543a760),(0x250a7694381,0x108a7659432)]),
     (0x3b7, [(0x642a7958310,0xa7619548320),(0x531a7694820,0x9430821a765),(0x462a7958310,0x8321a769540),(0x361a7954820,0x8210a769543),
        (0x642a7958310,0xa7649518320),(0x531a7694820,0x9431820a765),(0x642a7958310,0xa7649528310),(0x642a7958301,0xa7649528310),
        (0x531a7694820,0x9431825a760),(0x420a7659381,0x9320814a765),(0x531a7694820,0x9435a768210),(0x520a7694381,0x8105a769432),
        (0x462a7958310,0x8326954a710),(0x462a7958301,0x8326954a710),(0x361a7954820,0x8213a769540),(0x260a7954381,0x8102a769543),
        (0x531a7694820,0xa7659438210),(0x520a7694381,0xa7658109432),(0x461a7958320,0x8321a769540),(0x360a7954821,0x8210a769543),
        (0x361a7954820,0x9543a768210),(0x360a7954821,0x9543a768210),(0x164a7958320,0x8321a769540),(0x063a7954821,0x8210a769543)]),
     (0x5b7, [(0x642a7958310,0x1a769548320),(0x531a7694820,0x0943821a765),(0x462a7958310,0x1832a769540),(0x361a7954820,0x0821a769543),
        (0x462a7958310,0x1a769548320),(0x461a7958320,0x0a769548321),(0x264a7958310,0x1a769548320),(0x164a7958320,0x0a769548321),
        (0x642a7958310,0x6a719548320),(0x531a7694820,0x3940821a765),(0x462a7958310,0x2831a769540),(0x361a7954820,0x1820a769543),
        (0x642a7958310,0x6a749518320),(0x531a7694820,0x3941820a765),(0x642a7958310,0x6a749528310),(0x642a7958301,0x6a749528310),
        (0x531a7694820,0x3941825a760),(0x420a7659381,0x2930814a765),(0x531a7694820,0x3945a768210),(0x520a7694381,0x0815a769432),
        (0x462a7958310,0x2836954a710),(0x462a7958301,0x2836954a710),(0x361a7954820,0x1823a769540),(0x260a7954381,0x0812a769543),
        (0x531a7694820,0x5a769438210),(0x520a7694381,0x5a768109432),(0x461a7958320,0x1832a769540),(0x360a7954821,0x0821a769543),
        (0x462a7958310,0x6954a718320),(0x461a7958320,0x6954a708321),(0x462a7958310,0x6954a728310),(0x462a7958301,0x6954a728310),
        (0x461a7958320,0x6954a718320),(0x460a7958321,0x6954a708321),(0x361a7954820,0x3a769548210),(0x360a7954821,0x3a769548210),
        (0x264a7958310,0x6954832a710),(0x264a7958301,0x6954832a710),(0x164a7958320,0x1a769548320),(0x064a7958321,0x0a769548321)]),
     (0x6b7, [(0x642a7958310,0x16a79548320),(0x531a7694820,0x0394821a765),(0x462a7958310,0x1283a769540),(0x361a7954820,0x0182a769543),
        (0x642a7958310,0x76a19548320),(0x531a7694820,0x4390821a765),(0x462a7958310,0x3281a769540),(0x361a7954820,0x2180a769543),
        (0x642a7958310,0x76a49518320),(0x531a7694820,0x4391820a765),(0x642a7958310,0x76a49528310),(0x642a7958301,0x76a49528310),
        (0x531a7694820,0x4391825a760),(0x420a7659381,0x3290814a765),(0x531a7694820,0x4395a768210),(0x520a7694381,0x1085a769432),
        (0x462a7958310,0x3286954a710),(0x462a7958301,0x3286954a710),(0x361a7954820,0x2183a769540),(0x260a7954381,0x1082a769543),
        (0x531a7694820,0x65a79438210),(0x520a7694381,0x65a78109432),(0x461a7958320,0x2183a769540),(0x360a7954821,0x1082a769543)]),
     (0x737, [(0x642a7958310,0x176a9548320),(0x531a7694820,0x0439821a765),(0x462a7958310,0x1328a769540),(0x361a7954820,0x0218a769543),
        (0x531a7694820,0x765a9438210),(0x520a7694381,0x765a8109432),(0x461a7958320,0x3218a769540),(0x360a7954821,0x2108a769543)]),
     (0x3d7, [(0x642a7958310,0xa7614958320),(0x531a7694820,0x9430182a765),(0x642a7958310,0xa7654918320),(0x531a7694820,0x9432180a765),
        (0x642a7958310,0xa7654928310),(0x642a7958301,0xa7654928310),(0x531a7694820,0x9432185a760),(0x420a7659381,0x9321084a765),
        (0x531a7694820,0x94365a78210),(0x520a7694381,0x81065a79432),(0x531a7694820,0xa7653948210),(0x520a7694381,0xa7650819432)]),
     (0x5d7, [(0x642a7958310,0x1a764958320),(0x531a7694820,0x0943182a765),(0x642a7958310,0x6a714958320),(0x531a7694820,0x3940182a765),
        (0x642a7958310,0x6a754918320),(0x531a7694820,0x3942180a765),(0x642a7958310,0x6a754928310),(0x642a7958301,0x6a754928310),
        (0x531a7694820,0x3942185a760),(0x420a7659381,0x2931084a765),(0x531a7694820,0x39465a78210),(0x520a7694381,0x08165a79432),
        (0x531a7694820,0x5a763948210),(0x520a7694381,0x5a760819432),(0x361a7954820,0x69543a78210),(0x360a7954821,0x69543a78210)]),
     (0x6d7, [(0x642a7958310,0x16a74958320),(0x531a7694820,0x0394182a765),(0x462a7958310,0x16954a78320),(0x461a7958320,0x06954a78321),
        (0x642a7958310,0x76a14958320),(0x531a7694820,0x4390182a765),(0x642a7958310,0x76a54918320),(0x531a7694820,0x4392180a765),
        (0x642a7958310,0x76a54928310),(0x642a7958301,0x76a54928310),(0x531a7694820,0x4392185a760),(0x420a7659381,0x3291084a765),
        (0x531a7694820,0x43965a78210),(0x520a7694381,0x10865a79432),(0x531a7694820,0x65a73948210),(0x520a7694381,0x65a70819432),
        (0x462a7958310,0x76954a18320),(0x461a7958320,0x76954a08321),(0x462a7958310,0x76954a28310),(0x462a7958301,0x76954a28310),
        (0x461a7958320,0x76954a18320),(0x460a7958321,0x76954a08321),(0x361a7954820,0x43a76958210),(0x360a7954821,0x43a76958210)]),
     (0x757, [(0x642a7958310,0x176a4958320),(0x531a7694820,0x0439182a765),(0x531a7694820,0x765a3948210),(0x520a7694381,0x765a0819432)]),
     (0x797, []),
     (0x3e7, [(0x642a7958310,0xa7615498320),(0x531a7694820,0x9430218a765),(0x531a7694820,0x943765a8210),(0x520a7694381,0x810765a9432),
        (0x531a7694820,0xa7654398210),(0x520a7694381,0xa7651089432)]),
     (0x5e7, [(0x642a7958310,0x1a765498320),(0x531a7694820,0x0943218a765),(0x642a7958310,0x6a715498320),(0x531a7694820,0x3940218a765),
        (0x531a7694820,0x394765a8210),(0x520a7694381,0x081765a9432),(0x531a7694820,0x5a764398210),(0x520a7694381,0x5a761089432)]),
     (0x6e7, [(0x642a7958310,0x16a75498320),(0x531a7694820,0x0394218a765),(0x642a7958310,0x76a15498320),(0x531a7694820,0x4390218a765),
        (0x531a7694820,0x439765a8210),(0x520a7694381,0x108765a9432),(0x531a7694820,0x65a74398210),(0x520a7694381,0x65a71089432),
        (0x361a7954820,0x769543a8210),(0x360a7954821,0x769543a8210)]),
     (0x767, [(0x642a7958310,0x176a5498320),(0x531a7694820,0x0439218a765),(0x462a7958310,0x176954a8320),(0x461a7958320,0x076954a8321),
        (0x531a7694820,0x765a4398210),(0x520a7694381,0x765a1089432),(0x361a7954820,0x543a7698210),(0x360a7954821,0x543a7698210)]),
     (0x7a7, []),
     (0x7c7, []),
     (0x1fb, []),
     (0x2fb, []),
     (0x4fb, []),
     (0x37b, [(0x642a7958310,0xa7695410832),(0x642a7958310,0xa7695412830),(0x531a7694820,0x94382105a76),(0x642a7958301,0xa7695410832),
        (0x642a7958310,0xa7695432810),(0x642a7958301,0xa7695432810),(0x531a7694820,0x94382165a70),(0x420a7659381,0x93281054a76),
        (0x531a7694820,0x943a7650821),(0x531a7694820,0x943a7651820),(0x520a7694381,0x810a7652943),(0x420a7659381,0x932a7654810),
        (0x260a7954381,0x81095432a76),(0x462a7958310,0xa7695410832),(0x462a7958310,0xa7695412830),(0x461a7958320,0xa7695401832),
        (0x462a7958301,0xa7695410832),(0x462a7958310,0xa7695432810),(0x462a7958301,0xa7695432810),(0x461a7958320,0xa7695421830),
        (0x460a7958321,0xa7695410832),(0x361a7954820,0xa7695430821),(0x361a7954820,0xa7695431820),(0x360a7954821,0xa7695430821),
        (0x260a7954381,0xa7695432810),(0x064a7958321,0x95483210a76)]),
     (0x57b, [(0x642a7958310,0x6a795410832),(0x642a7958310,0x6a795412830),(0x531a7694820,0x39482105a76),(0x642a7958301,0x6a795410832),
        (0x642a7958310,0x6a795432810),(0x642a7958301,0x6a795432810),(0x531a7694820,0x39482165a70),(0x420a7659381,0x29381054a76),
        (0x531a7694820,0x394a7650821),(0x531a7694820,0x394a7651820),(0x520a7694381,0x081a7652943),(0x420a7659381,0x293a7654810),
        (0x260a7954381,0x08195432a76)]),
     (0x67b, [(0x642a7958310,0x76a95410832),(0x642a7958310,0x76a95412830),(0x531a7694820,0x43982105a76),(0x642a7958301,0x76a95410832),
        (0x642a7958310,0x76a95432810),(0x642a7958301,0x76a95432810),(0x531a7694820,0x43982165a70),(0x420a7659381,0x32981054a76),
        (0x531a7694820,0x439a7650821),(0x531a7694820,0x439a7651820),(0x520a7694381,0x108a7652943),(0x420a7659381,0x329a7654810),
        (0x260a7954381,0x10895432a76)]),
     (0x3bb, [(0x642a7958310,0xa7619540832),(0x642a7958310,0xa7619542830),(0x531a7694820,0x94308215a76),(0x531a7694820,0x9430a765821),
        (0x361a7954820,0x82109543a76),(0x642a7958310,0xa7649510832),(0x642a7958310,0xa7649512830),(0x531a7694820,0x94318205a76),
        (0x642a7958301,0xa7649510832),(0x642a7958310,0xa7649532810),(0x642a7958301,0xa7649532810),(0x531a7694820,0x94318265a70),
        (0x420a7659381,0x93208154a76),(0x531a7694820,0x9435a760821),(0x531a7694820,0x9435a761820),(0x520a7694381,0x8105a762943),
        (0x420a7659381,0x9324a765810),(0x361a7954820,0x82169543a70),(0x250a7694381,0x81059432a76),(0x531a7694820,0xa7659430821),
        (0x531a7694820,0xa7659431820),(0x520a7694381,0xa7658102943),(0x520a7694381,0xa7659432810),(0x360a7954821,0x82109543a76),
        (0x361a7954820,0x9543a760821),(0x361a7954820,0x9543a761820),(0x360a7954821,0x9543a760821),(0x250a7694381,0xa7659432810),
        (0x063a7954821,0x95438210a76)]),
     (0x5bb, [(0x642a7958310,0x1a769540832),(0x642a7958310,0x1a769542830),(0x531a7694820,0x09438215a76),(0x531a7694820,0x0943a765821),
        (0x361a7954820,0x08219543a76),(0x462a7958310,0x1a769540832),(0x462a7958310,0x1a769542830),(0x461a7958320,0x0a769541832),
        (0x361a7954820,0x0a769543821),(0x164a7958320,0x09548321a76),(0x642a7958310,0x6a719540832),(0x642a7958310,0x6a719542830),
        (0x531a7694820,0x39408215a76),(0x531a7694820,0x3940a765821),(0x361a7954820,0x18209543a76),(0x642a7958310,0x6a749510832),
        (0x642a7958310,0x6a749512830),(0x531a7694820,0x39418205a76),(0x642a7958301,0x6a749510832),(0x642a7958310,0x6a749532810),
        (0x642a7958301,0x6a749532810),(0x531a7694820,0x39418265a70),(0x420a7659381,0x29308154a76),(0x531a7694820,0x3945a760821),
        (0x531a7694820,0x3945a761820),(0x520a7694381,0x0815a762943),(0x420a7659381,0x2934a765810),(0x361a7954820,0x18269543a70),
        (0x250a7694381,0x08159432a76),(0x531a7694820,0x5a769430821),(0x531a7694820,0x5a769431820),(0x520a7694381,0x5a768102943),
        (0x520a7694381,0x5a769432810),(0x360a7954821,0x08219543a76),(0x462a7958310,0x6954a710832),(0x462a7958310,0x6954a712830),
        (0x461a7958320,0x6954a701832),(0x462a7958301,0x6954a710832),(0x462a7958310,0x6954a732810),(0x462a7958301,0x6954a732810),
        (0x461a7958320,0x6954a721830),(0x460a7958321,0x6954a710832),(0x361a7954820,0x3a769540821),(0x361a7954820,0x3a769541820),
        (0x360a7954821,0x3a769540821),(0x260a7954381,0x2a769543810),(0x164a7958320,0x69548321a70),(0x063a7954821,0x0a769543821)]),
     (0x6bb, [(0x642a7958310,0x16a79540832),(0x642a7958310,0x16a79542830),(0x531a7694820,0x03948215a76),(0x531a7694820,0x0394a765821),
        (0x361a7954820,0x01829543a76),(0x642a7958310,0x76a19540832),(0x642a7958310,0x76a19542830),(0x531a7694820,0x43908215a76),
        (0x531a7694820,0x4390a765821),(0x361a7954820,0x21809543a76),(0x642a7958310,0x76a49510832),(0x642a7958310,0x76a49512830),
        (0x531a7694820,0x43918205a76),(0x642a7958301,0x76a49510832),(0x642a7958310,0x76a49532810),(0x642a7958301,0x76a49532810),
        (0x531a7694820,0x43918265a70),(0x420a7659381,0x32908154a76),(0x531a7694820,0x4395a760821),(0x531a7694820,0x4395a761820),
        (0x520a7694381,0x1085a762943),(0x420a7659381,0x3294a765810),(0x361a7954820,0x21869543a70),(0x250a7694381,0x10859432a76),
        (0x531a7694820,0x65a79430821),(0x531a7694820,0x65a79431820),(0x520a7694381,0x65a78102943),(0x520a7694381,0x65a79432810),
        (0x360a7954821,0x10829543a76)]),
     (0x73b, [(0x642a7958310,0x176a9540832),(0x642a7958310,0x176a9542830),(0x531a7694820,0x04398215a76),(0x531a7694820,0x0439a765821),
        (0x361a7954820,0x02189543a76),(0x531a7694820,0x765a9430821),(0x531a7694820,0x765a9431820),(0x520a7694381,0x765a8102943),
        (0x520a7694381,0x765a9432810),(0x360a7954821,0x21089543a76)]),
     (0x3db, [(0x642a7958310,0xa7610954832),(0x462a7958310,0x83210a76954),(0x642a7958310,0xa7614950832),(0x642a7958310,0xa7614952830),
        (0x531a7694820,0x94301825a76),(0x531a7694820,0x94305a76821),(0x462a7958310,0x83216954a70),(0x361a7954820,0x82103a76954),
        (0x642a7958301,0xa7610954832),(0x462a7958301,0x83210a76954),(0x642a7958310,0xa7654910832),(0x642a7958310,0xa7654912830),
        (0x531a7694820,0x94321805a76),(0x642a7958301,0xa7654910832),(0x642a7958310,0xa7654932810),(0x642a7958301,0xa7654932810),
        (0x531a7694820,0x94321865a70),(0x420a7659381,0x93210854a76),(0x531a7694820,0x94365a70821),(0x531a7694820,0x94365a71820),
        (0x520a7694381,0x81065a72943),(0x420a7659381,0x93254a76810),(0x462a7958310,0x83276954a10),(0x462a7958301,0x83276954a10),
        (0x361a7954820,0x82143a76950),(0x260a7954381,0x81032a76954),(0x531a7694820,0xa7650943821),(0x461a7958320,0x83210a76954),
        (0x531a7694820,0xa7653940821),(0x531a7694820,0xa7653941820),(0x520a7694381,0xa7650812943),(0x520a7694381,0xa7652943810),
        (0x461a7958320,0x83216954a70),(0x360a7954821,0x82103a76954),(0x420a7659381,0xa7654932810),(0x460a7958321,0x83210a76954),
        (0x260a7954381,0x95432a76810),(0x064a7958321,0x83210a76954)]),
     (0x5db, [(0x642a7958310,0x1a760954832),(0x462a7958310,0x18320a76954),(0x642a7958310,0x1a764950832),(0x642a7958310,0x1a764952830),
        (0x531a7694820,0x09431825a76),(0x531a7694820,0x09435a76821),(0x462a7958310,0x18326954a70),(0x361a7954820,0x08213a76954),
        (0x531a7694820,0x0a765943821),(0x461a7958320,0x08321a76954),(0x361a7954820,0x09543a76821),(0x164a7958320,0x08321a76954),
        (0x642a7958310,0x6a710954832),(0x462a7958310,0x28310a76954),(0x642a7958310,0x6a714950832),(0x642a7958310,0x6a714952830),
        (0x531a7694820,0x39401825a76),(0x531a7694820,0x39405a76821),(0x462a7958310,0x28316954a70),(0x361a7954820,0x18203a76954),
        (0x642a7958301,0x6a710954832),(0x462a7958301,0x28310a76954),(0x642a7958310,0x6a754910832),(0x642a7958310,0x6a754912830),
        (0x531a7694820,0x39421805a76),(0x642a7958301,0x6a754910832),(0x642a7958310,0x6a754932810),(0x642a7958301,0x6a754932810),
        (0x531a7694820,0x39421865a70),(0x420a7659381,0x29310854a76),(0x531a7694820,0x39465a70821),(0x531a7694820,0x39465a71820),
        (0x520a7694381,0x08165a72943),(0x420a7659381,0x29354a76810),(0x462a7958310,0x28376954a10),(0x462a7958301,0x28376954a10),
        (0x361a7954820,0x18243a76950),(0x260a7954381,0x08132a76954),(0x531a7694820,0x5a760943821),(0x461a7958320,0x18320a76954),
        (0x531a7694820,0x5a763940821),(0x531a7694820,0x5a763941820),(0x520a7694381,0x5a760812943),(0x520a7694381,0x5a762943810),
        (0x461a7958320,0x18326954a70),(0x360a7954821,0x08213a76954),(0x420a7659381,0x4a765932810),(0x460a7958321,0x08321a76954),
        (0x361a7954820,0x69543a70821),(0x361a7954820,0x69543a71820),(0x360a7954821,0x69543a70821),(0x250a7694381,0x59432a76810),
        (0x164a7958320,0x48321a76950),(0x063a7954821,0x38210a76954)]),
     (0x6db, [(0x642a7958310,0x10a76954832),(0x462a7958310,0x10832a76954),(0x462a7958310,0x10a76954832),(0x264a7958310,0x10a76954832),
        (0x642a7958310,0x16a70954832),(0x462a7958310,0x12830a76954),(0x642a7958310,0x16a74950832),(0x642a7958310,0x16a74952830),
        (0x531a7694820,0x03941825a76),(0x531a7694820,0x03945a76821),(0x462a7958310,0x12836954a70),(0x361a7954820,0x01823a76954),
        (0x531a7694820,0x05a76943821),(0x461a7958320,0x01832a76954),(0x462a7958310,0x16954a70832),(0x462a7958310,0x16954a72830),
        (0x461a7958320,0x06954a71832),(0x361a7954820,0x03a76954821),(0x264a7958310,0x16954832a70),(0x164a7958320,0x01a76954832),
        (0x642a7958301,0x10a76954832),(0x462a7958301,0x10832a76954),(0x462a7958301,0x10a76954832),(0x264a7958301,0x10a76954832),
        (0x642a7958310,0x76a10954832),(0x462a7958310,0x32810a76954),(0x642a7958310,0x76a14950832),(0x642a7958310,0x76a14952830),
        (0x531a7694820,0x43901825a76),(0x531a7694820,0x43905a76821),(0x462a7958310,0x32816954a70),(0x361a7954820,0x21803a76954),
        (0x642a7958301,0x76a10954832),(0x462a7958301,0x32810a76954),(0x642a7958310,0x76a54910832),(0x642a7958310,0x76a54912830),
        (0x531a7694820,0x43921805a76),(0x642a7958301,0x76a54910832),(0x642a7958310,0x76a54932810),(0x642a7958301,0x76a54932810),
        (0x531a7694820,0x43921865a70),(0x420a7659381,0x32910854a76),(0x531a7694820,0x43965a70821),(0x531a7694820,0x43965a71820),
        (0x520a7694381,0x10865a72943),(0x420a7659381,0x32954a76810),(0x462a7958310,0x32876954a10),(0x462a7958301,0x32876954a10),
        (0x361a7954820,0x21843a76950),(0x260a7954381,0x10832a76954),(0x531a7694820,0x65a70943821),(0x461a7958320,0x21830a76954),
        (0x531a7694820,0x65a73940821),(0x531a7694820,0x65a73941820),(0x520a7694381,0x65a70812943),(0x520a7694381,0x65a72943810),
        (0x461a7958320,0x21836954a70),(0x360a7954821,0x10823a76954),(0x420a7659381,0x54a76932810),(0x460a7958321,0x10832a76954),
        (0x462a7958310,0x76954a10832),(0x462a7958310,0x76954a12830),(0x461a7958320,0x76954a01832),(0x462a7958301,0x76954a10832),
        (0x462a7958310,0x76954a32810),(0x462a7958301,0x76954a32810),(0x461a7958320,0x76954a21830),(0x460a7958321,0x76954a10832),
        (0x361a7954820,0x43a76950821),(0x361a7954820,0x43a76951820),(0x360a7954821,0x43a76950821),(0x260a7954381,0x32a76954810),
        (0x264a7958310,0x76954832a10),(0x264a7958301,0x76954832a10),(0x164a7958320,0x21a76954830),(0x064a7958321,0x10a76954832)]),
     (0x75b, [(0x642a7958310,0x106a7954832),(0x462a7958310,0x10283a76954),(0x642a7958310,0x176a0954832),(0x462a7958310,0x13280a76954),
        (0x642a7958310,0x176a4950832),(0x642a7958310,0x176a4952830),(0x531a7694820,0x04391825a76),(0x531a7694820,0x04395a76821),
        (0x462a7958310,0x13286954a70),(0x361a7954820,0x02183a76954),(0x531a7694820,0x065a7943821),(0x461a7958320,0x02183a76954),
        (0x642a7958301,0x106a7954832),(0x462a7958301,0x10283a76954),(0x531a7694820,0x765a0943821),(0x461a7958320,0x32180a76954),
        (0x531a7694820,0x765a3940821),(0x531a7694820,0x765a3941820),(0x520a7694381,0x765a0812943),(0x520a7694381,0x765a2943810),
        (0x461a7958320,0x32186954a70),(0x360a7954821,0x21083a76954),(0x420a7659381,0x654a7932810),(0x460a7958321,0x21083a76954)]),
     (0x79b, [(0x642a7958310,0x1076a954832),(0x462a7958310,0x10328a76954),(0x531a7694820,0x0765a943821),(0x461a7958320,0x03218a76954),
        (0x642a7958301,0x1076a954832),(0x462a7958301,0x10328a76954),(0x420a7659381,0x7654a932810),(0x460a7958321,0x32108a76954)]),
     (0x3eb, [(0x642a7958310,0xa7610495832),(0x642a7958310,0xa7615490832),(0x642a7958310,0xa7615492830),(0x531a7694820,0x94302185a76),
        (0x531a7694820,0x943065a7821),(0x642a7958301,0xa7610495832),(0x531a7694820,0x943765a0821),(0x531a7694820,0x943765a1820),
        (0x520a7694381,0x810765a2943),(0x420a7659381,0x932654a7810),(0x531a7694820,0xa7650394821),(0x531a7694820,0xa7654390821),
        (0x531a7694820,0xa7654391820),(0x520a7694381,0xa7651082943),(0x520a7694381,0xa7653294810),(0x420a7659381,0xa7654293810)]),
     (0x5eb, [(0x642a7958310,0x1a760495832),(0x642a7958310,0x1a765490832),(0x642a7958310,0x1a765492830),(0x531a7694820,0x09432185a76),
        (0x531a7694820,0x094365a7821),(0x531a7694820,0x0a765394821),(0x642a7958310,0x6a710495832),(0x642a7958310,0x6a715490832),
        (0x642a7958310,0x6a715492830),(0x531a7694820,0x39402185a76),(0x531a7694820,0x394065a7821),(0x642a7958301,0x6a710495832),
        (0x531a7694820,0x394765a0821),(0x531a7694820,0x394765a1820),(0x520a7694381,0x081765a2943),(0x420a7659381,0x293654a7810),
        (0x531a7694820,0x5a760394821),(0x531a7694820,0x5a764390821),(0x531a7694820,0x5a764391820),(0x520a7694381,0x5a761082943),
        (0x520a7694381,0x5a763294810),(0x420a7659381,0x4a765293810),(0x260a7954381,0x695432a7810)]),
     (0x6eb, [(0x642a7958310,0x10a76495832),(0x642a7958310,0x16a70495832),(0x642a7958310,0x16a75490832),(0x642a7958310,0x16a75492830),
        (0x531a7694820,0x03942185a76),(0x531a7694820,0x039465a7821),(0x531a7694820,0x05a76394821),(0x361a7954820,0x069543a7821),
        (0x642a7958301,0x10a76495832),(0x642a7958310,0x76a10495832),(0x642a7958310,0x76a15490832),(0x642a7958310,0x76a15492830),
        (0x531a7694820,0x43902185a76),(0x531a7694820,0x439065a7821),(0x642a7958301,0x76a10495832),(0x531a7694820,0x439765a0821),
        (0x531a7694820,0x439765a1820),(0x520a7694381,0x108765a2943),(0x420a7659381,0x329654a7810),(0x531a7694820,0x65a70394821),
        (0x531a7694820,0x65a74390821),(0x531a7694820,0x65a74391820),(0x520a7694381,0x65a71082943),(0x520a7694381,0x65a73294810),
        (0x420a7659381,0x54a76293810),(0x361a7954820,0x769543a0821),(0x361a7954820,0x769543a1820),(0x360a7954821,0x769543a0821),
        (0x250a7694381,0x659432a7810)]),
     (0x76b, [(0x642a7958310,0x106a7495832),(0x462a7958310,0x106954a7832),(0x642a7958310,0x176a0495832),(0x642a7958310,0x176a5490832),
        (0x642a7958310,0x176a5492830),(0x531a7694820,0x04392185a76),(0x531a7694820,0x043965a7821),(0x531a7694820,0x065a7394821),
        (0x462a7958310,0x176954a0832),(0x462a7958310,0x176954a2830),(0x461a7958320,0x076954a1832),(0x361a7954820,0x043a7695821),
        (0x642a7958301,0x106a7495832),(0x462a7958301,0x106954a7832),(0x531a7694820,0x765a0394821),(0x531a7694820,0x765a4390821),
        (0x531a7694820,0x765a4391820),(0x520a7694381,0x765a1082943),(0x520a7694381,0x765a3294810),(0x420a7659381,0x654a7293810),
        (0x361a7954820,0x543a7690821),(0x361a7954820,0x543a7691820),(0x360a7954821,0x543a7690821),(0x260a7954381,0x432a7695810)]),
     (0x7ab, [(0x642a7958310,0x1076a495832),(0x531a7694820,0x0765a394821),(0x642a7958301,0x1076a495832),(0x420a7659381,0x7654a293810)]),
     (0x7cb, []),
     (0x3f3, [(0x642a7958310,0xa7610549832),(0x531a7694820,0x9430765a821),(0x642a7958301,0xa7610549832),(0x420a7659381,0x9327654a810),
        (0x531a7694820,0xa7650439821),(0x520a7694381,0xa7654329810),(0x420a7659381,0xa7654329810)]),
     (0x5f3, [(0x642a7958310,0x1a760549832),(0x531a7694820,0x0943765a821),(0x531a7694820,0x0a765439821),(0x642a7958310,0x6a710549832),
        (0x531a7694820,0x3940765a821),(0x642a7958301,0x6a710549832),(0x420a7659381,0x2937654a810),(0x531a7694820,0x5a760439821),
        (0x520a7694381,0x5a764329810),(0x420a7659381,0x4a765329810)]),
     (0x6f3, [(0x642a7958310,0x10a76549832),(0x642a7958310,0x16a70549832),(0x531a7694820,0x0394765a821),(0x531a7694820,0x05a76439821),
        (0x642a7958301,0x10a76549832),(0x642a7958310,0x76a10549832),(0x531a7694820,0x4390765a821),(0x642a7958301,0x76a10549832),
        (0x420a7659381,0x3297654a810),(0x531a7694820,0x65a70439821),(0x520a7694381,0x65a74329810),(0x420a7659381,0x54a76329810),
        (0x260a7954381,0x7695432a810)]),
     (0x773, [(0x642a7958310,0x106a7549832),(0x642a7958310,0x176a0549832),(0x531a7694820,0x0439765a821),(0x531a7694820,0x065a7439821),
        (0x361a7954820,0x0769543a821),(0x642a7958301,0x106a7549832),(0x531a7694820,0x765a0439821),(0x520a7694381,0x765a4329810),
        (0x420a7659381,0x654a7329810),(0x250a7694381,0x7659432a810)]),
     (0x7b3, [(0x642a7958310,0x1076a549832),(0x462a7958310,0x1076954a832),(0x531a7694820,0x0765a439821),(0x361a7954820,0x0543a769821),
        (0x642a7958301,0x1076a549832),(0x462a7958301,0x1076954a832),(0x420a7659381,0x7654a329810),(0x260a7954381,0x5432a769810)]),
     (0x7d3, []),
     (0x7e3, []),
     (0x1fd, []),
     (0x2fd, []),
     (0x4fd, []),
     (0x37d, [(0x642a7958310,0xa7695410283),(0x642a7958310,0xa7695413280),(0x531a7694820,0x943821065a7),(0x642a7958301,0xa7695410283),
        (0x531a7694820,0x943821765a0),(0x420a7659381,0x932810654a7),(0x531a7694820,0x943a7650182),(0x531a7694820,0x943a7652180),
        (0x520a7694381,0x810a7653294),(0x420a7659381,0x932a7654081),(0x462a7958310,0xa7695410283),(0x462a7958310,0xa7695413280),
        (0x461a7958320,0xa7695402183),(0x462a7958301,0xa7695410283),(0x461a7958320,0xa7695432180),(0x460a7958321,0xa7695421083),
        (0x361a7954820,0xa7695430182),(0x361a7954820,0xa7695432180),(0x360a7954821,0xa7695431082),(0x260a7954381,0xa7695432081)]),
     (0x57d, [(0x642a7958310,0x6a795410283),(0x642a7958310,0x6a795413280),(0x531a7694820,0x394821065a7),(0x642a7958301,0x6a795410283),
        (0x531a7694820,0x394821765a0),(0x420a7659381,0x293810654a7),(0x531a7694820,0x394a7650182),(0x531a7694820,0x394a7652180),
        (0x520a7694381,0x081a7653294),(0x420a7659381,0x293a7654081)]),
     (0x67d, [(0x642a7958310,0x76a95410283),(0x642a7958310,0x76a95413280),(0x531a7694820,0x439821065a7),(0x642a7958301,0x76a95410283),
        (0x531a7694820,0x439821765a0),(0x420a7659381,0x329810654a7),(0x531a7694820,0x439a7650182),(0x531a7694820,0x439a7652180),
        (0x520a7694381,0x108a7653294),(0x420a7659381,0x329a7654081)]),
     (0x3bd, [(0x642a7958310,0xa7619540283),(0x642a7958310,0xa7619543280),(0x531a7694820,0x943082165a7),(0x531a7694820,0x9430a765182),
        (0x642a7958310,0xa7649510283),(0x642a7958310,0xa7649513280),(0x531a7694820,0x943182065a7),(0x642a7958301,0xa7649510283),
        (0x531a7694820,0x943182765a0),(0x420a7659381,0x932081654a7),(0x531a7694820,0x9435a760182),(0x531a7694820,0x9435a762180),
        (0x520a7694381,0x8105a763294),(0x420a7659381,0x9324a765081),(0x260a7954381,0x810695432a7),(0x531a7694820,0xa7659430182),
        (0x531a7694820,0xa7659432180),(0x520a7694381,0xa7658103294),(0x520a7694381,0xa7659432081),(0x361a7954820,0x9543a760182),
        (0x361a7954820,0x9543a762180),(0x360a7954821,0x9543a761082),(0x250a7694381,0xa7659432081)]),
     (0x5bd, [(0x642a7958310,0x1a769540283),(0x642a7958310,0x1a769543280),(0x531a7694820,0x094382165a7),(0x531a7694820,0x0943a765182),
        (0x462a7958310,0x1a769540283),(0x462a7958310,0x1a769543280),(0x461a7958320,0x0a769542183),(0x361a7954820,0x0a769543182),
        (0x642a7958310,0x6a719540283),(0x642a7958310,0x6a719543280),(0x531a7694820,0x394082165a7),(0x531a7694820,0x3940a765182),
        (0x642a7958310,0x6a749510283),(0x642a7958310,0x6a749513280),(0x531a7694820,0x394182065a7),(0x642a7958301,0x6a749510283),
        (0x531a7694820,0x394182765a0),(0x420a7659381,0x293081654a7),(0x531a7694820,0x3945a760182),(0x531a7694820,0x3945a762180),
        (0x520a7694381,0x0815a763294),(0x420a7659381,0x2934a765081),(0x260a7954381,0x081695432a7),(0x531a7694820,0x5a769430182),
        (0x531a7694820,0x5a769432180),(0x520a7694381,0x5a768103294),(0x520a7694381,0x5a769432081),(0x462a7958310,0x6954a710283),
        (0x462a7958310,0x6954a713280),(0x461a7958320,0x6954a702183),(0x462a7958301,0x6954a710283),(0x461a7958320,0x6954a732180),
        (0x460a7958321,0x6954a721083),(0x361a7954820,0x3a769540182),(0x361a7954820,0x3a769542180),(0x360a7954821,0x3a769541082),
        (0x260a7954381,0x2a769543081),(0x064a7958321,0x695483210a7)]),
     (0x6bd, [(0x642a7958310,0x16a79540283),(0x642a7958310,0x16a79543280),(0x531a7694820,0x039482165a7),(0x531a7694820,0x0394a765182),
        (0x642a7958310,0x76a19540283),(0x642a7958310,0x76a19543280),(0x531a7694820,0x439082165a7),(0x531a7694820,0x4390a765182),
        (0x642a7958310,0x76a49510283),(0x642a7958310,0x76a49513280),(0x531a7694820,0x439182065a7),(0x642a7958301,0x76a49510283),
        (0x531a7694820,0x439182765a0),(0x420a7659381,0x329081654a7),(0x531a7694820,0x4395a760182),(0x531a7694820,0x4395a762180),
        (0x520a7694381,0x1085a763294),(0x420a7659381,0x3294a765081),(0x260a7954381,0x108695432a7),(0x531a7694820,0x65a79430182),
        (0x531a7694820,0x65a79432180),(0x520a7694381,0x65a78103294),(0x520a7694381,0x65a79432081)]),
     (0x73d, [(0x642a7958310,0x176a9540283),(0x642a7958310,0x176a9543280),(0x531a7694820,0x043982165a7),(0x531a7694820,0x0439a765182),
        (0x531a7694820,0x765a9430182),(0x531a7694820,0x765a9432180),(0x520a7694381,0x765a8103294),(0x520a7694381,0x765a9432081)]),
     (0x3dd, [(0x642a7958310,0xa7610954283),(0x642a7958310,0xa7614950283),(0x642a7958310,0xa7614953280),(0x531a7694820,0x943018265a7),
        (0x531a7694820,0x94305a76182),(0x361a7954820,0x821069543a7),(0x642a7958301,0xa7610954283),(0x642a7958310,0xa7654910283),
        (0x642a7958310,0xa7654913280),(0x531a7694820,0x943218065a7),(0x642a7958301,0xa7654910283),(0x531a7694820,0x943218765a0),
        (0x420a7659381,0x932108654a7),(0x531a7694820,0x94365a70182),(0x531a7694820,0x94365a72180),(0x520a7694381,0x81065a73294),
        (0x420a7659381,0x93254a76081),(0x361a7954820,0x821769543a0),(0x250a7694381,0x810659432a7),(0x531a7694820,0xa7650943182),
        (0x531a7694820,0xa7653940182),(0x531a7694820,0xa7653942180),(0x520a7694381,0xa7650813294),(0x520a7694381,0xa7652943081),
        (0x360a7954821,0x821069543a7),(0x420a7659381,0xa7654932081),(0x260a7954381,0x95432a76081)]),
     (0x5dd, [(0x642a7958310,0x1a760954283),(0x642a7958310,0x1a764950283),(0x642a7958310,0x1a764953280),(0x531a7694820,0x094318265a7),
        (0x531a7694820,0x09435a76182),(0x361a7954820,0x082169543a7),(0x531a7694820,0x0a765943182),(0x361a7954820,0x09543a76182),
        (0x642a7958310,0x6a710954283),(0x642a7958310,0x6a714950283),(0x642a7958310,0x6a714953280),(0x531a7694820,0x394018265a7),
        (0x531a7694820,0x39405a76182),(0x361a7954820,0x182069543a7),(0x642a7958301,0x6a710954283),(0x642a7958310,0x6a754910283),
        (0x642a7958310,0x6a754913280),(0x531a7694820,0x394218065a7),(0x642a7958301,0x6a754910283),(0x531a7694820,0x394218765a0),
        (0x420a7659381,0x293108654a7),(0x531a7694820,0x39465a70182),(0x531a7694820,0x39465a72180),(0x520a7694381,0x08165a73294),
        (0x420a7659381,0x29354a76081),(0x361a7954820,0x182769543a0),(0x250a7694381,0x081659432a7),(0x531a7694820,0x5a760943182),
        (0x531a7694820,0x5a763940182),(0x531a7694820,0x5a763942180),(0x520a7694381,0x5a760813294),(0x520a7694381,0x5a762943081),
        (0x360a7954821,0x082169543a7),(0x420a7659381,0x4a765932081),(0x361a7954820,0x69543a70182),(0x361a7954820,0x69543a72180),
        (0x360a7954821,0x69543a71082),(0x250a7694381,0x59432a76081),(0x063a7954821,0x695438210a7)]),
     (0x6dd, [(0x642a7958310,0x10a76954283),(0x462a7958310,0x10a76954283),(0x642a7958310,0x16a70954283),(0x642a7958310,0x16a74950283),
        (0x642a7958310,0x16a74953280),(0x531a7694820,0x039418265a7),(0x531a7694820,0x03945a76182),(0x361a7954820,0x018269543a7),
        (0x531a7694820,0x05a76943182),(0x462a7958310,0x16954a70283),(0x462a7958310,0x16954a73280),(0x461a7958320,0x06954a72183),
        (0x361a7954820,0x03a76954182),(0x164a7958320,0x069548321a7),(0x642a7958301,0x10a76954283),(0x462a7958301,0x10a76954283),
        (0x642a7958310,0x76a10954283),(0x642a7958310,0x76a14950283),(0x642a7958310,0x76a14953280),(0x531a7694820,0x439018265a7),
        (0x531a7694820,0x43905a76182),(0x361a7954820,0x218069543a7),(0x642a7958301,0x76a10954283),(0x642a7958310,0x76a54910283),
        (0x642a7958310,0x76a54913280),(0x531a7694820,0x439218065a7),(0x642a7958301,0x76a54910283),(0x531a7694820,0x439218765a0),
        (0x420a7659381,0x329108654a7),(0x531a7694820,0x43965a70182),(0x531a7694820,0x43965a72180),(0x520a7694381,0x10865a73294),
        (0x420a7659381,0x32954a76081),(0x361a7954820,0x218769543a0),(0x250a7694381,0x108659432a7),(0x531a7694820,0x65a70943182),
        (0x531a7694820,0x65a73940182),(0x531a7694820,0x65a73942180),(0x520a7694381,0x65a70813294),(0x520a7694381,0x65a72943081),
        (0x360a7954821,0x108269543a7),(0x420a7659381,0x54a76932081),(0x462a7958310,0x76954a10283),(0x462a7958310,0x76954a13280),
        (0x461a7958320,0x76954a02183),(0x462a7958301,0x76954a10283),(0x461a7958320,0x76954a32180),(0x460a7958321,0x76954a21083),
        (0x361a7954820,0x43a76950182),(0x361a7954820,0x43a76952180),(0x360a7954821,0x43a76951082),(0x260a7954381,0x32a76954081),
        (0x164a7958320,0x769548321a0),(0x063a7954821,0x10a76954382)]),
     (0x75d, [(0x642a7958310,0x106a7954283),(0x642a7958310,0x176a0954283),(0x642a7958310,0x176a4950283),(0x642a7958310,0x176a4953280),
        (0x531a7694820,0x043918265a7),(0x531a7694820,0x04395a76182),(0x361a7954820,0x021869543a7),(0x531a7694820,0x065a7943182),
        (0x642a7958301,0x106a7954283),(0x531a7694820,0x765a0943182),(0x531a7694820,0x765a3940182),(0x531a7694820,0x765a3942180),
        (0x520a7694381,0x765a0813294),(0x520a7694381,0x765a2943081),(0x360a7954821,0x210869543a7),(0x420a7659381,0x654a7932081)]),
     (0x79d, [(0x642a7958310,0x1076a954283),(0x531a7694820,0x0765a943182),(0x642a7958301,0x1076a954283),(0x420a7659381,0x7654a932081)]),
     (0x3ed, [(0x642a7958310,0xa7610495283),(0x462a7958310,0x832106954a7),(0x642a7958310,0xa7615490283),(0x642a7958310,0xa7615493280),
        (0x531a7694820,0x943021865a7),(0x531a7694820,0x943065a7182),(0x462a7958310,0x832176954a0),(0x361a7954820,0x821043a7695),
        (0x642a7958301,0xa7610495283),(0x462a7958301,0x832106954a7),(0x531a7694820,0x943765a0182),(0x531a7694820,0x943765a2180),
        (0x520a7694381,0x810765a3294),(0x420a7659381,0x932654a7081),(0x361a7954820,0x821543a7690),(0x260a7954381,0x810432a7695),
        (0x531a7694820,0xa7650394182),(0x461a7958320,0x832106954a7),(0x531a7694820,0xa7654390182),(0x531a7694820,0xa7654392180),
        (0x520a7694381,0xa7651083294),(0x520a7694381,0xa7653294081),(0x461a7958320,0x832176954a0),(0x360a7954821,0x821043a7695),
        (0x420a7659381,0xa7654293081),(0x460a7958321,0x832106954a7)]),
     (0x5ed, [(0x642a7958310,0x1a760495283),(0x462a7958310,0x183206954a7),(0x642a7958310,0x1a765490283),(0x642a7958310,0x1a765493280),
        (0x531a7694820,0x094321865a7),(0x531a7694820,0x094365a7182),(0x462a7958310,0x183276954a0),(0x361a7954820,0x082143a7695),
        (0x531a7694820,0x0a765394182),(0x461a7958320,0x083216954a7),(0x642a7958310,0x6a710495283),(0x462a7958310,0x283106954a7),
        (0x642a7958310,0x6a715490283),(0x642a7958310,0x6a715493280),(0x531a7694820,0x394021865a7),(0x531a7694820,0x394065a7182),
        (0x462a7958310,0x283176954a0),(0x361a7954820,0x182043a7695),(0x642a7958301,0x6a710495283),(0x462a7958301,0x283106954a7),
        (0x531a7694820,0x394765a0182),(0x531a7694820,0x394765a2180),(0x520a7694381,0x081765a3294),(0x420a7659381,0x293654a7081),
        (0x361a7954820,0x182543a7690),(0x260a7954381,0x081432a7695),(0x531a7694820,0x5a760394182),(0x461a7958320,0x183206954a7),
        (0x531a7694820,0x5a764390182),(0x531a7694820,0x5a764392180),(0x520a7694381,0x5a761083294),(0x520a7694381,0x5a763294081),
        (0x461a7958320,0x183276954a0),(0x360a7954821,0x082143a7695),(0x420a7659381,0x4a765293081),(0x460a7958321,0x083216954a7),
        (0x260a7954381,0x695432a7081),(0x064a7958321,0x483210a7695)]),
     (0x6ed, [(0x642a7958310,0x10a76495283),(0x462a7958310,0x108326954a7),(0x642a7958310,0x16a70495283),(0x462a7958310,0x128306954a7),
        (0x642a7958310,0x16a75490283),(0x642a7958310,0x16a75493280),(0x531a7694820,0x039421865a7),(0x531a7694820,0x039465a7182),
        (0x462a7958310,0x128376954a0),(0x361a7954820,0x018243a7695),(0x531a7694820,0x05a76394182),(0x461a7958320,0x018326954a7),
        (0x361a7954820,0x069543a7182),(0x164a7958320,0x048321a7695),(0x642a7958301,0x10a76495283),(0x462a7958301,0x108326954a7),
        (0x642a7958310,0x76a10495283),(0x462a7958310,0x328106954a7),(0x642a7958310,0x76a15490283),(0x642a7958310,0x76a15493280),
        (0x531a7694820,0x439021865a7),(0x531a7694820,0x439065a7182),(0x462a7958310,0x328176954a0),(0x361a7954820,0x218043a7695),
        (0x642a7958301,0x76a10495283),(0x462a7958301,0x328106954a7),(0x531a7694820,0x439765a0182),(0x531a7694820,0x439765a2180),
        (0x520a7694381,0x108765a3294),(0x420a7659381,0x329654a7081),(0x361a7954820,0x218543a7690),(0x260a7954381,0x108432a7695),
        (0x531a7694820,0x65a70394182),(0x461a7958320,0x218306954a7),(0x531a7694820,0x65a74390182),(0x531a7694820,0x65a74392180),
        (0x520a7694381,0x65a71083294),(0x520a7694381,0x65a73294081),(0x461a7958320,0x218376954a0),(0x360a7954821,0x108243a7695),
        (0x420a7659381,0x54a76293081),(0x460a7958321,0x108326954a7),(0x361a7954820,0x769543a0182),(0x361a7954820,0x769543a2180),
        (0x360a7954821,0x769543a1082),(0x250a7694381,0x659432a7081),(0x164a7958320,0x548321a7690),(0x063a7954821,0x438210a7695)]),
     (0x76d, [(0x642a7958310,0x106a7495283),(0x462a7958310,0x102836954a7),(0x462a7958310,0x106954a7283),(0x264a7958310,0x106954832a7),
        (0x642a7958310,0x176a0495283),(0x462a7958310,0x132806954a7),(0x642a7958310,0x176a5490283),(0x642a7958310,0x176a5493280),
        (0x531a7694820,0x043921865a7),(0x531a7694820,0x043965a7182),(0x462a7958310,0x132876954a0),(0x361a7954820,0x021843a7695),
        (0x531a7694820,0x065a7394182),(0x461a7958320,0x021836954a7),(0x462a7958310,0x176954a0283),(0x462a7958310,0x176954a3280),
        (0x461a7958320,0x076954a2183),(0x361a7954820,0x043a7695182),(0x264a7958310,0x176954832a0),(0x164a7958320,0x021a7695483),
        (0x642a7958301,0x106a7495283),(0x462a7958301,0x102836954a7),(0x462a7958301,0x106954a7283),(0x264a7958301,0x106954832a7),
        (0x531a7694820,0x765a0394182),(0x461a7958320,0x321806954a7),(0x531a7694820,0x765a4390182),(0x531a7694820,0x765a4392180),
        (0x520a7694381,0x765a1083294),(0x520a7694381,0x765a3294081),(0x461a7958320,0x321876954a0),(0x360a7954821,0x210843a7695),
        (0x420a7659381,0x654a7293081),(0x460a7958321,0x210836954a7),(0x361a7954820,0x543a7690182),(0x361a7954820,0x543a7692180),
        (0x360a7954821,0x543a7691082),(0x260a7954381,0x432a7695081),(0x164a7958320,0x321a7695480),(0x064a7958321,0x210a7695483)]),
     (0x7ad, [(0x642a7958310,0x1076a495283),(0x462a7958310,0x103286954a7),(0x531a7694820,0x0765a394182),(0x461a7958320,0x032186954a7),
        (0x642a7958301,0x1076a495283),(0x462a7958301,0x103286954a7),(0x420a7659381,0x7654a293081),(0x460a7958321,0x321086954a7)]),
     (0x7cd, []),
     (0x3f5, [(0x642a7958310,0xa7610549283),(0x531a7694820,0x9430765a182),(0x642a7958301,0xa7610549283),(0x420a7659381,0x9327654a081),
        (0x531a7694820,0xa7650439182),(0x520a7694381,0xa7654329081),(0x420a7659381,0xa7654329081)]),
     (0x5f5, [(0x642a7958310,0x1a760549283),(0x531a7694820,0x0943765a182),(0x531a7694820,0x0a765439182),(0x642a7958310,0x6a710549283),
        (0x531a7694820,0x3940765a182),(0x642a7958301,0x6a710549283),(0x420a7659381,0x2937654a081),(0x531a7694820,0x5a760439182),
        (0x520a7694381,0x5a764329081),(0x420a7659381,0x4a765329081)]),
     (0x6f5, [(0x642a7958310,0x10a76549283),(0x642a7958310,0x16a70549283),(0x531a7694820,0x0394765a182),(0x531a7694820,0x05a76439182),
        (0x642a7958301,0x10a76549283),(0x642a7958310,0x76a10549283),(0x531a7694820,0x4390765a182),(0x642a7958301,0x76a10549283),
        (0x420a7659381,0x3297654a081),(0x531a7694820,0x65a70439182),(0x520a7694381,0x65a74329081),(0x420a7659381,0x54a76329081),
        (0x260a7954381,0x7695432a081)]),
     (0x775, [(0x642a7958310,0x106a7549283),(0x642a7958310,0x176a0549283),(0x531a7694820,0x0439765a182),(0x531a7694820,0x065a7439182),
        (0x361a7954820,0x0769543a182),(0x642a7958301,0x106a7549283),(0x531a7694820,0x765a0439182),(0x520a7694381,0x765a4329081),
        (0x420a7659381,0x654a7329081),(0x250a7694381,0x7659432a081)]),
     (0x7b5, [(0x642a7958310,0x1076a549283),(0x462a7958310,0x1076954a283),(0x531a7694820,0x0765a439182),(0x361a7954820,0x0543a769182),
        (0x642a7958301,0x1076a549283),(0x462a7958301,0x1076954a283),(0x420a7659381,0x7654a329081),(0x260a7954381,0x5432a769081)]),
     (0x7d5, []),
     (0x7e5, []),
     (0x3f9, []),
     (0x5f9, []),
     (0x6f9, []),
     (0x779, []),
     (0x7b9, []),
     (0x7d9, []),
     (0x7e9, []),
     (0x7f1, []),
     (0x1fe, []),
     (0x2fe, []),
     (0x4fe, []),
     (0x37e, [(0x642a7958310,0xa7695410328),(0x531a7694820,0x9438210765a),(0x642a7958301,0xa7695410328),(0x420a7659381,0x9328107654a),
        (0x531a7694820,0x943a7650218),(0x520a7694381,0x810a7654329),(0x420a7659381,0x932a7654108),(0x462a7958310,0xa7695410328),
        (0x461a7958320,0xa7695403218),(0x462a7958301,0xa7695410328),(0x460a7958321,0xa7695432108),(0x361a7954820,0xa7695430218),
        (0x360a7954821,0xa7695432108),(0x260a7954381,0xa7695432108)]),
     (0x57e, [(0x642a7958310,0x6a795410328),(0x531a7694820,0x3948210765a),(0x642a7958301,0x6a795410328),(0x420a7659381,0x2938107654a),
        (0x531a7694820,0x394a7650218),(0x520a7694381,0x081a7654329),(0x420a7659381,0x293a7654108)]),
     (0x67e, [(0x642a7958310,0x76a95410328),(0x531a7694820,0x4398210765a),(0x642a7958301,0x76a95410328),(0x420a7659381,0x3298107654a),
        (0x531a7694820,0x439a7650218),(0x520a7694381,0x108a7654329),(0x420a7659381,0x329a7654108)]),
     (0x3be, [(0x642a7958310,0xa7619540328),(0x531a7694820,0x9430821765a),(0x531a7694820,0x9430a765218),(0x642a7958310,0xa7649510328),
        (0x531a7694820,0x9431820765a),(0x642a7958301,0xa7649510328),(0x420a7659381,0x9320817654a),(0x531a7694820,0x9435a760218),
        (0x520a7694381,0x8105a764329),(0x420a7659381,0x9324a765108),(0x531a7694820,0xa7659430218),(0x520a7694381,0xa7658104329),
        (0x520a7694381,0xa7659432108),(0x361a7954820,0x9543a760218),(0x360a7954821,0x9543a762108),(0x250a7694381,0xa7659432108)]),
     (0x5be, [(0x642a7958310,0x1a769540328),(0x531a7694820,0x0943821765a),(0x531a7694820,0x0943a765218),(0x462a7958310,0x1a769540328),
        (0x461a7958320,0x0a769543218),(0x361a7954820,0x0a769543218),(0x642a7958310,0x6a719540328),(0x531a7694820,0x3940821765a),
        (0x531a7694820,0x3940a765218),(0x642a7958310,0x6a749510328),(0x531a7694820,0x3941820765a),(0x642a7958301,0x6a749510328),
        (0x420a7659381,0x2930817654a),(0x531a7694820,0x3945a760218),(0x520a7694381,0x0815a764329),(0x420a7659381,0x2934a765108),
        (0x531a7694820,0x5a769430218),(0x520a7694381,0x5a768104329),(0x520a7694381,0x5a769432108),(0x462a7958310,0x6954a710328),
        (0x461a7958320,0x6954a703218),(0x462a7958301,0x6954a710328),(0x460a7958321,0x6954a732108),(0x361a7954820,0x3a769540218),
        (0x360a7954821,0x3a769542108),(0x260a7954381,0x2a769543108)]),
     (0x6be, [(0x642a7958310,0x16a79540328),(0x531a7694820,0x0394821765a),(0x531a7694820,0x0394a765218),(0x642a7958310,0x76a19540328),
        (0x531a7694820,0x4390821765a),(0x531a7694820,0x4390a765218),(0x642a7958310,0x76a49510328),(0x531a7694820,0x4391820765a),
        (0x642a7958301,0x76a49510328),(0x420a7659381,0x3290817654a),(0x531a7694820,0x4395a760218),(0x520a7694381,0x1085a764329),
        (0x420a7659381,0x3294a765108),(0x531a7694820,0x65a79430218),(0x520a7694381,0x65a78104329),(0x520a7694381,0x65a79432108)]),
     (0x73e, [(0x642a7958310,0x176a9540328),(0x531a7694820,0x0439821765a),(0x531a7694820,0x0439a765218),(0x531a7694820,0x765a9430218),
        (0x520a7694381,0x765a8104329),(0x520a7694381,0x765a9432108)]),
     (0x3de, [(0x642a7958310,0xa7610954328),(0x642a7958310,0xa7614950328),(0x531a7694820,0x9430182765a),(0x531a7694820,0x94305a76218),
        (0x642a7958301,0xa7610954328),(0x642a7958310,0xa7654910328),(0x531a7694820,0x9432180765a),(0x642a7958301,0xa7654910328),
        (0x420a7659381,0x9321087654a),(0x531a7694820,0x94365a70218),(0x520a7694381,0x81065a74329),(0x420a7659381,0x93254a76108),
        (0x260a7954381,0x8107695432a),(0x531a7694820,0xa7650943218),(0x531a7694820,0xa7653940218),(0x520a7694381,0xa7650814329),
        (0x520a7694381,0xa7652943108),(0x420a7659381,0xa7654932108),(0x260a7954381,0x95432a76108)]),
     (0x5de, [(0x642a7958310,0x1a760954328),(0x642a7958310,0x1a764950328),(0x531a7694820,0x0943182765a),(0x531a7694820,0x09435a76218),
        (0x531a7694820,0x0a765943218),(0x361a7954820,0x09543a76218),(0x642a7958310,0x6a710954328),(0x642a7958310,0x6a714950328),
        (0x531a7694820,0x3940182765a),(0x531a7694820,0x39405a76218),(0x642a7958301,0x6a710954328),(0x642a7958310,0x6a754910328),
        (0x531a7694820,0x3942180765a),(0x642a7958301,0x6a754910328),(0x420a7659381,0x2931087654a),(0x531a7694820,0x39465a70218),
        (0x520a7694381,0x08165a74329),(0x420a7659381,0x29354a76108),(0x260a7954381,0x0817695432a),(0x531a7694820,0x5a760943218),
        (0x531a7694820,0x5a763940218),(0x520a7694381,0x5a760814329),(0x520a7694381,0x5a762943108),(0x420a7659381,0x4a765932108),
        (0x361a7954820,0x69543a70218),(0x360a7954821,0x69543a72108),(0x250a7694381,0x59432a76108)]),
     (0x6de, [(0x642a7958310,0x10a76954328),(0x462a7958310,0x10a76954328),(0x642a7958310,0x16a70954328),(0x642a7958310,0x16a74950328),
        (0x531a7694820,0x0394182765a),(0x531a7694820,0x03945a76218),(0x531a7694820,0x05a76943218),(0x462a7958310,0x16954a70328),
        (0x461a7958320,0x06954a73218),(0x361a7954820,0x03a76954218),(0x642a7958301,0x10a76954328),(0x462a7958301,0x10a76954328),
        (0x642a7958310,0x76a10954328),(0x642a7958310,0x76a14950328),(0x531a7694820,0x4390182765a),(0x531a7694820,0x43905a76218),
        (0x642a7958301,0x76a10954328),(0x642a7958310,0x76a54910328),(0x531a7694820,0x4392180765a),(0x642a7958301,0x76a54910328),
        (0x420a7659381,0x3291087654a),(0x531a7694820,0x43965a70218),(0x520a7694381,0x10865a74329),(0x420a7659381,0x32954a76108),
        (0x260a7954381,0x1087695432a),(0x531a7694820,0x65a70943218),(0x531a7694820,0x65a73940218),(0x520a7694381,0x65a70814329),
        (0x520a7694381,0x65a72943108),(0x420a7659381,0x54a76932108),(0x462a7958310,0x76954a10328),(0x461a7958320,0x76954a03218),
        (0x462a7958301,0x76954a10328),(0x460a7958321,0x76954a32108),(0x361a7954820,0x43a76950218),(0x360a7954821,0x43a76952108),
        (0x260a7954381,0x32a76954108),(0x064a7958321,0x7695483210a)]),
     (0x75e, [(0x642a7958310,0x106a7954328),(0x642a7958310,0x176a0954328),(0x642a7958310,0x176a4950328),(0x531a7694820,0x0439182765a),
        (0x531a7694820,0x04395a76218),(0x531a7694820,0x065a7943218),(0x642a7958301,0x106a7954328),(0x531a7694820,0x765a0943218),
        (0x531a7694820,0x765a3940218),(0x520a7694381,0x765a0814329),(0x520a7694381,0x765a2943108),(0x420a7659381,0x654a7932108)]),
     (0x79e, [(0x642a7958310,0x1076a954328),(0x531a7694820,0x0765a943218),(0x642a7958301,0x1076a954328),(0x420a7659381,0x7654a932108)]),
     (0x3ee, [(0x642a7958310,0xa7610495328),(0x642a7958310,0xa7615490328),(0x531a7694820,0x9430218765a),(0x531a7694820,0x943065a7218),
        (0x361a7954820,0x8210769543a),(0x642a7958301,0xa7610495328),(0x531a7694820,0x943765a0218),(0x520a7694381,0x810765a4329),
        (0x420a7659381,0x932654a7108),(0x250a7694381,0x8107659432a),(0x531a7694820,0xa7650394218),(0x531a7694820,0xa7654390218),
        (0x520a7694381,0xa7651084329),(0x520a7694381,0xa7653294108),(0x360a7954821,0x8210769543a),(0x420a7659381,0xa7654293108)]),
     (0x5ee, [(0x642a7958310,0x1a760495328),(0x642a7958310,0x1a765490328),(0x531a7694820,0x0943218765a),(0x531a7694820,0x094365a7218),
        (0x361a7954820,0x0821769543a),(0x531a7694820,0x0a765394218),(0x642a7958310,0x6a710495328),(0x642a7958310,0x6a715490328),
        (0x531a7694820,0x3940218765a),(0x531a7694820,0x394065a7218),(0x361a7954820,0x1820769543a),(0x642a7958301,0x6a710495328),
        (0x531a7694820,0x394765a0218),(0x520a7694381,0x081765a4329),(0x420a7659381,0x293654a7108),(0x250a7694381,0x0817659432a),
        (0x531a7694820,0x5a760394218),(0x531a7694820,0x5a764390218),(0x520a7694381,0x5a761084329),(0x520a7694381,0x5a763294108),
        (0x360a7954821,0x0821769543a),(0x420a7659381,0x4a765293108),(0x260a7954381,0x695432a7108)]),
     (0x6ee, [(0x642a7958310,0x10a76495328),(0x642a7958310,0x16a70495328),(0x642a7958310,0x16a75490328),(0x531a7694820,0x0394218765a),
        (0x531a7694820,0x039465a7218),(0x361a7954820,0x0182769543a),(0x531a7694820,0x05a76394218),(0x361a7954820,0x069543a7218),
        (0x642a7958301,0x10a76495328),(0x642a7958310,0x76a10495328),(0x642a7958310,0x76a15490328),(0x531a7694820,0x4390218765a),
        (0x531a7694820,0x439065a7218),(0x361a7954820,0x2180769543a),(0x642a7958301,0x76a10495328),(0x531a7694820,0x439765a0218),
        (0x520a7694381,0x108765a4329),(0x420a7659381,0x329654a7108),(0x250a7694381,0x1087659432a),(0x531a7694820,0x65a70394218),
        (0x531a7694820,0x65a74390218),(0x520a7694381,0x65a71084329),(0x520a7694381,0x65a73294108),(0x360a7954821,0x1082769543a),
        (0x420a7659381,0x54a76293108),(0x361a7954820,0x769543a0218),(0x360a7954821,0x769543a2108),(0x250a7694381,0x659432a7108),
        (0x063a7954821,0x7695438210a)]),
     (0x76e, [(0x642a7958310,0x106a7495328),(0x462a7958310,0x106954a7328),(0x642a7958310,0x176a0495328),(0x642a7958310,0x176a5490328),
        (0x531a7694820,0x0439218765a),(0x531a7694820,0x043965a7218),(0x361a7954820,0x0218769543a),(0x531a7694820,0x065a7394218),
        (0x462a7958310,0x176954a0328),(0x461a7958320,0x076954a3218),(0x361a7954820,0x043a7695218),(0x164a7958320,0x0769548321a),
        (0x642a7958301,0x106a7495328),(0x462a7958301,0x106954a7328),(0x531a7694820,0x765a0394218),(0x531a7694820,0x765a4390218),
        (0x520a7694381,0x765a1084329),(0x520a7694381,0x765a3294108),(0x360a7954821,0x2108769543a),(0x420a7659381,0x654a7293108),
        (0x361a7954820,0x543a7690218),(0x360a7954821,0x543a7692108),(0x260a7954381,0x432a7695108),(0x063a7954821,0x210a7695438)]),
     (0x7ae, [(0x642a7958310,0x1076a495328),(0x531a7694820,0x0765a394218),(0x642a7958301,0x1076a495328),(0x420a7659381,0x7654a293108)]),
     (0x7ce, []),
     (0x3f6, [(0x642a7958310,0xa7610549328),(0x462a7958310,0x8321076954a),(0x531a7694820,0x9430765a218),(0x361a7954820,0x8210543a769),
        (0x642a7958301,0xa7610549328),(0x462a7958301,0x8321076954a),(0x420a7659381,0x9327654a108),(0x260a7954381,0x8105432a769),
        (0x531a7694820,0xa7650439218),(0x461a7958320,0x8321076954a),(0x520a7694381,0xa7654329108),(0x360a7954821,0x8210543a769),
        (0x420a7659381,0xa7654329108),(0x460a7958321,0x8321076954a)]),
     (0x5f6, [(0x642a7958310,0x1a760549328),(0x462a7958310,0x1832076954a),(0x531a7694820,0x0943765a218),(0x361a7954820,0x0821543a769),
        (0x531a7694820,0x0a765439218),(0x461a7958320,0x0832176954a),(0x642a7958310,0x6a710549328),(0x462a7958310,0x2831076954a),
        (0x531a7694820,0x3940765a218),(0x361a7954820,0x1820543a769),(0x642a7958301,0x6a710549328),(0x462a7958301,0x2831076954a),
        (0x420a7659381,0x2937654a108),(0x260a7954381,0x0815432a769),(0x531a7694820,0x5a760439218),(0x461a7958320,0x1832076954a),
        (0x520a7694381,0x5a764329108),(0x360a7954821,0x0821543a769),(0x420a7659381,0x4a765329108),(0x460a7958321,0x0832176954a)]),
     (0x6f6, [(0x642a7958310,0x10a76549328),(0x462a7958310,0x1083276954a),(0x642a7958310,0x16a70549328),(0x462a7958310,0x1283076954a),
        (0x531a7694820,0x0394765a218),(0x361a7954820,0x0182543a769),(0x531a7694820,0x05a76439218),(0x461a7958320,0x0183276954a),
        (0x642a7958301,0x10a76549328),(0x462a7958301,0x1083276954a),(0x642a7958310,0x76a10549328),(0x462a7958310,0x3281076954a),
        (0x531a7694820,0x4390765a218),(0x361a7954820,0x2180543a769),(0x642a7958301,0x76a10549328),(0x462a7958301,0x3281076954a),
        (0x420a7659381,0x3297654a108),(0x260a7954381,0x1085432a769),(0x531a7694820,0x65a70439218),(0x461a7958320,0x2183076954a),
        (0x520a7694381,0x65a74329108),(0x360a7954821,0x1082543a769),(0x420a7659381,0x54a76329108),(0x460a7958321,0x1083276954a),
        (0x260a7954381,0x7695432a108),(0x064a7958321,0x5483210a769)]),
     (0x776, [(0x642a7958310,0x106a7549328),(0x462a7958310,0x1028376954a),(0x642a7958310,0x176a0549328),(0x462a7958310,0x1328076954a),
        (0x531a7694820,0x0439765a218),(0x361a7954820,0x0218543a769),(0x531a7694820,0x065a7439218),(0x461a7958320,0x0218376954a),
        (0x361a7954820,0x0769543a218),(0x164a7958320,0x0548321a769),(0x642a7958301,0x106a7549328),(0x462a7958301,0x1028376954a),
        (0x531a7694820,0x765a0439218),(0x461a7958320,0x3218076954a),(0x520a7694381,0x765a4329108),(0x360a7954821,0x2108543a769),
        (0x420a7659381,0x654a7329108),(0x460a7958321,0x2108376954a),(0x250a7694381,0x7659432a108),(0x063a7954821,0x5438210a769)]),
     (0x7b6, [(0x642a7958310,0x1076a549328),(0x462a7958310,0x1032876954a),(0x462a7958310,0x1076954a328),(0x264a7958310,0x1076954832a),
        (0x531a7694820,0x0765a439218),(0x461a7958320,0x0321876954a),(0x361a7954820,0x0543a769218),(0x164a7958320,0x0321a769548),
        (0x642a7958301,0x1076a549328),(0x462a7958301,0x1032876954a),(0x462a7958301,0x1076954a328),(0x264a7958301,0x1076954832a),
        (0x420a7659381,0x7654a329108),(0x460a7958321,0x3210876954a),(0x260a7954381,0x5432a769108),(0x064a7958321,0x3210a769548)]),
     (0x7d6, []),
     (0x7e6, []),
     (0x3fa, []),
     (0x5fa, []),
     (0x6fa, []),
     (0x77a, []),
     (0x7ba, []),
     (0x7da, []),
     (0x7ea, []),
     (0x7f2, []),
     (0x3fc, []),
     (0x5fc, []),
     (0x6fc, []),
     (0x77c, []),
     (0x7bc, []),
     (0x7dc, []),
     (0x7ec, []),
     (0x7f4, []),
     (0x7f8, [])])
    (add_name graph11_0 (
      add_name graph11_1 (
      add_name graph11_2 (
      add_name graph11_3 (
      add_name graph11_4 (
      add_name graph11_5 (
      add_name graph11_6 (
      add_name graph11_7 (
      add_name graph11_8 (
      add_name graph11_9 (
      add_name graph11_10 (
      add_name graph11_11 (
      add_name graph11_12 (
      add_name graph11_13 (
      add_name graph11_14 (
      add_name graph11_15 (
      add_name graph11_16 (
      add_name graph11_17 (no_names))))))))))))))))))) (by decide +kernel)

/-! ### 12 ports -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph12_0 : Shape 12 0x6420b7a59381 :=
  classified (r:=4) (cs:=
    [⟨⟨0xba9867453210,[0],[(160,240),(419,240),(684,240),(943,240)],[],[]⟩,
       [(0xba9867453210,0xab8954761032),(0xba9867542310,0xa8b954107632),(0xba9867543201,0xa89b54103276),(0xba9876452310,0x8ab910547632),
        (0xba9876453201,0x8a9b10543276),(0xba9876542301,0x89ab10325476)]⟩,
     ⟨⟨0xba9845673210,[0],[(160,240),(419,240),(684,240),(943,240),(1072,0),(1331,0),(1596,0),(1855,0),(2240,0),(2499,0),(2764,0),(3023,0)],[],[]⟩,
       [(0xba9801543267,0xa89b54103276),(0xba9823546710,0xa8b954107632),(0xba9845673210,0xab8954761032),(0xba9876013245,0x8a9b10543276),
        (0xba9876234510,0x8ab910547632),(0xba9876540123,0x89ab10325476)]⟩,
     ⟨⟨0x9ab874365210,[0],[(608,2680),(867,2680)],[],[]⟩,
       [(0x8a9b36547012,0x98ab32105476),(0x8a9b56703214,0x9a8b32541076),(0x8a9b72541630,0xb8a976105432),(0x8a9b74163250,0xba8976541032),
        (0x9ab816543072,0x98ba32107654),(0x9ab856723410,0x9ab832547610),(0x9ab870541236,0xb89a76103254),(0x9ab874365210,0xba9876543210),
        (0xab9816503274,0x9b8a32761054),(0xab9836527410,0x9ba832765410),(0xab9870143256,0xb98a76321054),(0xab9872345610,0xb9a876325410),
        (0xb89a14563270,0xab8954761032),(0xb89a50743216,0xa98b54321076),(0xb89a76345012,0x89ab10325476),(0xb89a76521430,0x8ba910765432),
        (0xb9a834567210,0xab9854763210),(0xb9a852743610,0xa9b854327610),(0xb9a876143052,0x89ba10327654),(0xb9a876501234,0x8b9a10763254),
        (0xba8912543670,0xa8b954107632),(0xba8930547216,0xa89b54103276),(0xba8976123450,0x8ab910547632),(0xba8976305214,0x8a9b10543276)]⟩,
     ⟨⟨0xba9867452310,[0],[(168,252),(427,252)],[],[]⟩,
       [(0xba9867452310,0x9ab832547610),(0xba9867453201,0x9a8b32541076),(0xba9867542301,0x98ab32105476),(0xba9876452301,0x89ab10325476)]⟩,
     ⟨⟨0xba9845672310,[0],[(168,252),(427,252),(1080,12),(1339,12),(2248,12),(2507,12)],[],[]⟩,
       [(0xba9801453267,0xa98b54321076),(0xba9801542367,0xa89b54103276),(0xba9823456710,0xa9b854327610),(0xba9823546701,0xa8b954107632),
        (0xba9845672310,0xab9854763210),(0xba9845673201,0xab8954761032),(0xba9867013245,0x9a8b32541076),(0xba9867234510,0x9ab832547610),
        (0xba9867540123,0x98ab32105476),(0xba9876012345,0x8a9b10543276),(0xba9876234501,0x8ab910547632),(0xba9876450123,0x89ab10325476)]⟩,
     ⟨⟨0xb89a67521430,[0],[(408,1502)],[],[]⟩,
       [(0x8a9b36457012,0x8b9a10763254),(0x8a9b56702314,0x89ba10327654),(0x8a9b72451630,0xab9854763210),(0x8a9b74162350,0xa9b854327610),
        (0x9ab816453072,0x8ba910765432),(0x9ab856723401,0x89ab10325476),(0x9ab870451236,0xab8954761032),(0x9ab874365201,0xa98b54321076),
        (0xab9816502374,0x8ab910547632),(0xab9836527401,0x8a9b10543276),(0xab9870142356,0xa8b954107632),(0xab9872345601,0xa89b54103276),
        (0xb89a14562370,0x9ab832547610),(0xb89a50742316,0x98ba32107654),(0xb89a67345012,0xb89a76103254),(0xb89a67521430,0xba9876543210),
        (0xb9a834567201,0x9a8b32541076),(0xb9a852743601,0x98ab32105476),(0xb9a867143052,0xb8a976105432),(0xb9a867501234,0xba8976541032),
        (0xba8912453670,0x9ba832765410),(0xba8930457216,0x9b8a32761054),(0xba8967123450,0xb9a876325410),(0xba8967305214,0xb98a76321054)]⟩,
     ⟨⟨0x98ba56721430,[0],[(2343,2740),(2520,1310)],[],[]⟩,
       [(0x89ab34167250,0x9a8b32541076),(0x89ab36147052,0x8b9a10763254),(0x89ab52741630,0x98ab32105476),(0x89ab56701234,0x89ba10327654),
        (0x98ba14365270,0xa98b54321076),(0x98ba16345072,0xb89a76103254),(0x98ba50741236,0x98ba32107654),(0x98ba56721430,0x89ab10325476),
        (0xab8912345670,0xa89b54103276),(0xab8916305274,0xb98a76321054),(0xab8930147256,0x9b8a32761054),(0xab8936127450,0x8a9b10543276)]⟩,
     ⟨⟨0xba9867452301,[0],[(170,255)],[],[]⟩,
       [(0xba9867452301,0x89ab10325476)]⟩,
     ⟨⟨0xba9845672301,[0],[(170,255),(1082,15),(2250,15)],[],[]⟩,
       [(0xba9801452367,0xa89b54103276),(0xba9823456701,0xa8b954107632),(0xba9845672301,0xab8954761032),(0xba9867012345,0x8a9b10543276),
        (0xba9867234501,0x8ab910547632),(0xba9867450123,0x89ab10325476)]⟩,
     ⟨⟨0x98ba74365012,[0],[(3273,1325),(867,2680)],[],[]⟩,
       [(0x89ab34567012,0x98ab32105476),(0x89ab52703614,0x9a8b32541076),(0x89ab72501634,0x8b9a10763254),(0x89ab74163052,0x89ba10327654),
        (0x98ba14563072,0x98ba32107654),(0x98ba50723416,0xa98b54321076),(0x98ba70521436,0xb89a76103254),(0x98ba74365012,0x89ab10325476),
        (0xab8912503674,0x9b8a32761054),(0xab8930527416,0xa89b54103276),(0xab8970123456,0xb98a76321054),(0xab8972305614,0x8a9b10543276)]⟩,
     ⟨⟨0xb9a834167052,[0],[(915,1752),(3270,1575)],[],[]⟩,
       [(0x8a9b34167052,0x98ba32107654),(0x8a9b52701634,0x9b8a32761054),(0x9ab814365072,0x98ab32105476),(0x9ab850721436,0xa89b54103276),
        (0xab9812305674,0x9a8b32541076),(0xab9830127456,0xa98b54321076),(0xb89a14365072,0x89ba10327654),(0xb89a50721436,0xb98a76321054),
        (0xb9a834167052,0x89ab10325476),(0xb9a852701634,0x8a9b10543276),(0xba8912305674,0x8b9a10763254),(0xba8930127456,0xb89a76103254)]⟩,
     ⟨⟨0x89ab34167052,[4095],[(3270,1575),(3129,2445),(876,2418),(915,1752)],[],[]⟩,
       [(0x89ab34167052,0x89ab10325476),(0x89ab52701634,0x8a9b10543276),(0x98ba14365072,0x98ab32105476),(0x98ba50721436,0xa89b54103276),
        (0xab8912305674,0x9a8b32541076),(0xab8930127456,0xa98b54321076)]⟩,
     ⟨⟨0xba9845670123,[0],[(170,255),(419,240),(684,240),(1082,15),(1331,0),(1596,0),(2250,15),(2499,0),(2764,0)],[],[]⟩,
       [(0xba9801234567,0xa89b54103276),(0xba9823016745,0x8a9b10543276),(0xba9845670123,0x89ab10325476)]⟩,
     ⟨⟨0xba9825610743,[0],[(170,255),(1596,0),(2499,0)],[],[0x29a840375b16,0x2a9840573b16,0x869b1a023475,0x8a0b13526479,0xb6987a023415,0xb9a470385126,0xba0873526419,0xba9470583126]⟩,
       [(0xba9803216547,0xa98b54321076),(0xba9805634127,0xa89b54103276),(0xba9821034765,0x9a8b32541076),(0xba9825610743,0x89ab10325476),
        (0xba9841270563,0x98ab32105476),(0xba9843076125,0x8a9b10543276)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph12_1 : Shape 12 0x4620b7a59381 :=
  classified (r:=4) (cs:=
    [⟨⟨0x89ab34167250,[80],[(963,1672),(828,2338)],[],[]⟩,
       [(0x89ab34167250,0xab8954761032),(0x98ba14365270,0xba8976541032)]⟩,
     ⟨⟨0x89ab34167052,[4015],[(3177,2525),(3222,1655),(963,1672),(828,2338)],[],[]⟩,
       [(0x89ab34167052,0xab8954761032),(0x98ba14365072,0xba8976541032)]⟩,
     ⟨⟨0x98ba52703614,[160],[(2439,2628),(1581,1297)],[],[]⟩,
       [(0x89ab50723416,0xba8976541032),(0x98ba52703614,0xab8954761032)]⟩,
     ⟨⟨0x98ba52701634,[3935],[(2439,2628),(2424,1518),(1746,2747),(1581,1297)],[],[]⟩,
       [(0x89ab50721436,0xba8976541032),(0x98ba52701634,0xab8954761032)]⟩,
     ⟨⟨0xab9812305674,[3072],[(2590,147),(1355,108)],[],[]⟩,
       [(0xab9812305674,0xab8954761032),(0xab9830127456,0xba8976541032)]⟩,
     ⟨⟨0xab8912305674,[3072],[(2785,3897),(2590,147),(1460,4038),(1355,108)],[],[]⟩,
       [(0xab8912305674,0xab8954761032),(0xab8930127456,0xba8976541032)]⟩,
     ⟨⟨0x98ba12305674,[2668],[(3237,3925),(3162,255),(1008,4010),(783,0)],[],[]⟩,
       [(0x89ab30127456,0xba8976541032),(0x98ba12305674,0xab8954761032)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph12_2 : Shape 12 0x2640b7a59381 :=
  classified (r:=4) (cs:=
    [⟨⟨0xab8934167052,[3879],[(2499,3072),(2364,938),(1641,853),(1686,3327)],[],[]⟩,
       [(0x89ab50721436,0x9ba832765410),(0x98ba12305674,0xa9b854327610),(0xab8934167052,0xba9876543210)]⟩,
     ⟨⟨0xab8914365072,[3112],[(2761,3845),(2614,175),(1379,80),(1436,4090)],[],[]⟩,
       [(0x89ab30127456,0x9ba832765410),(0x98ba52701634,0xa9b854327610),(0xab8914365072,0xba9876543210)]⟩,
     ⟨⟨0x98ba14365072,[2640],[(3174,215),(3225,3965),(972,3970),(819,40)],[],[]⟩,
       [(0x89ab52701634,0xa9b854327610),(0x98ba14365072,0xba9876543210),(0xab8930127456,0x9ba832765410)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph12_3 : Shape 12 0x4602b7a59381 :=
  classified (r:=4) (cs:=
    [⟨⟨0x89ab34167052,[4010],[(3180,2520),(3219,1650),(966,1677),(825,2343)],[],[]⟩,
       [(0x89ab34167052,0x89ab10325476),(0x98ba14365072,0x98ab32105476)]⟩,
     ⟨⟨0x89ab52701634,[3925],[(1490,2481),(1325,1563),(2695,2382),(2680,1764)],[],[]⟩,
       [(0x89ab52701634,0x89ab10325476),(0x98ba50721436,0x98ab32105476)]⟩,
     ⟨⟨0xab8912305674,[3840],[(2785,3129),(2590,915),(1460,3270),(1355,876)],[],[]⟩,
       [(0xab8912305674,0x89ab10325476),(0xab8930127456,0x98ab32105476)]⟩]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem graph12_4 : Shape 12 0x0642b7a59381 :=
  classified (r:=4) (cs:=
    [⟨⟨0xab8934167052,[3874],[(2502,3077),(2361,943),(1644,848),(1683,3322)],[],[]⟩,
       [(0x89ab30127456,0xa98b54321076),(0xab8934167052,0x98ba32107654)]⟩,
     ⟨⟨0xab8914365072,[3117],[(2764,3840),(2611,170),(1382,85),(1433,4095)],[],[]⟩,
       [(0x89ab50721436,0xa98b54321076),(0xab8914365072,0x98ba32107654)]⟩,
     ⟨⟨0x98ba14365072,[2645],[(3171,210),(3228,3960),(969,3975),(822,45)],[],[]⟩,
       [(0x98ba14365072,0x98ba32107654),(0x98ba50721436,0xa98b54321076)]⟩,
     ⟨⟨0x89ab52701634,[3908],[(1475,2464),(1340,1546),(2710,2399),(2665,1781)],[],[]⟩,
       [(0x89ab52701634,0x98ba32107654),(0xab8912305674,0xa98b54321076)]⟩]) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 90000000 in
theorem sized12 : Solved 12 :=
  solve_size (names:=[0x6420b7a59381,0x4620b7a59381,0x2640b7a59381,0x4602b7a59381,0x0642b7a59381]) (rows:=
    [(0xff, []),
     (0x17f, []),
     (0x27f, []),
     (0x47f, []),
     (0x87f, []),
     (0x1bf, []),
     (0x2bf, []),
     (0x4bf, []),
     (0x8bf, []),
     (0x33f, []),
     (0x53f, []),
     (0x93f, []),
     (0x63f, []),
     (0xa3f, []),
     (0xc3f, []),
     (0x1df, []),
     (0x2df, []),
     (0x4df, []),
     (0x8df, []),
     (0x35f, []),
     (0x55f, []),
     (0x95f, []),
     (0x65f, []),
     (0xa5f, []),
     (0xc5f, []),
     (0x39f, []),
     (0x59f, []),
     (0x99f, []),
     (0x69f, []),
     (0xa9f, []),
     (0xc9f, []),
     (0x71f, []),
     (0xb1f, []),
     (0xd1f, []),
     (0xe1f, []),
     (0x1ef, []),
     (0x2ef, []),
     (0x4ef, []),
     (0x8ef, []),
     (0x36f, []),
     (0x56f, []),
     (0x96f, []),
     (0x66f, []),
     (0xa6f, []),
     (0xc6f, []),
     (0x3af, []),
     (0x5af, []),
     (0x9af, []),
     (0x6af, []),
     (0xaaf, []),
     (0xcaf, []),
     (0x72f, []),
     (0xb2f, []),
     (0xd2f, []),
     (0xe2f, []),
     (0x3cf, []),
     (0x5cf, []),
     (0x9cf, []),
     (0x6cf, []),
     (0xacf, []),
     (0xccf, []),
     (0x74f, []),
     (0xb4f, []),
     (0xd4f, []),
     (0xe4f, []),
     (0x78f, []),
     (0xb8f, []),
     (0xd8f, []),
     (0xe8f, []),
     (0xf0f, []),
     (0x1f7, []),
     (0x2f7, []),
     (0x4f7, []),
     (0x8f7, []),
     (0x377, []),
     (0x577, []),
     (0x977, []),
     (0x677, []),
     (0xa77, []),
     (0xc77, []),
     (0x3b7, []),
     (0x5b7, []),
     (0x9b7, []),
     (0x6b7, []),
     (0xab7, []),
     (0xcb7, []),
     (0x737, []),
     (0xb37, []),
     (0xd37, []),
     (0xe37, []),
     (0x3d7, []),
     (0x5d7, []),
     (0x9d7, []),
     (0x6d7, []),
     (0xad7, []),
     (0xcd7, []),
     (0x757, []),
     (0xb57, []),
     (0xd57, []),
     (0xe57, []),
     (0x797, []),
     (0xb97, []),
     (0xd97, []),
     (0xe97, []),
     (0xf17, []),
     (0x3e7, []),
     (0x5e7, []),
     (0x9e7, []),
     (0x6e7, []),
     (0xae7, []),
     (0xce7, []),
     (0x767, []),
     (0xb67, []),
     (0xd67, []),
     (0xe67, []),
     (0x7a7, []),
     (0xba7, []),
     (0xda7, []),
     (0xea7, []),
     (0xf27, []),
     (0x7c7, []),
     (0xbc7, []),
     (0xdc7, []),
     (0xec7, []),
     (0xf47, []),
     (0xf87, []),
     (0x1fb, []),
     (0x2fb, []),
     (0x4fb, []),
     (0x8fb, []),
     (0x37b, []),
     (0x57b, []),
     (0x97b, []),
     (0x67b, []),
     (0xa7b, []),
     (0xc7b, []),
     (0x3bb, []),
     (0x5bb, []),
     (0x9bb, []),
     (0x6bb, []),
     (0xabb, []),
     (0xcbb, []),
     (0x73b, []),
     (0xb3b, []),
     (0xd3b, []),
     (0xe3b, []),
     (0x3db, []),
     (0x5db, []),
     (0x9db, []),
     (0x6db, [(0x6420b7a59381,0xb76a54932810),(0x4620b7a59381,0x932810b76a54),(0x4620b7a59381,0x932b76a54810),(0x2640b7a59381,0x810b76a54932),
        (0x4620b7a59381,0xb76a54932810),(0x4602b7a59381,0xb76a54932810),(0x2640b7a59381,0xb76a54932810),(0x0642b7a59381,0xb76a54932810)]),
     (0xadb, [(0x6420b7a59381,0x6b7a54932810),(0x4620b7a59381,0x293810b76a54),(0x4620b7a59381,0x293b76a54810),(0x2640b7a59381,0x081b76a54932)]),
     (0xcdb, [(0x6420b7a59381,0x76ba54932810),(0x4620b7a59381,0x329810b76a54),(0x4620b7a59381,0x329b76a54810),(0x2640b7a59381,0x108b76a54932)]),
     (0x75b, [(0x6420b7a59381,0xb764a5932810),(0x4620b7a59381,0x932081b76a54)]),
     (0xb5b, [(0x6420b7a59381,0x6b74a5932810),(0x4620b7a59381,0x293081b76a54),(0x4620b7a59381,0x6a54b7932810),(0x4602b7a59381,0x6a54b7932810)]),
     (0xd5b, [(0x6420b7a59381,0x76b4a5932810),(0x4620b7a59381,0x329081b76a54)]),
     (0xe5b, []),
     (0x79b, [(0x6420b7a59381,0xb7654a932810),(0x4620b7a59381,0x932108b76a54)]),
     (0xb9b, [(0x6420b7a59381,0x6b754a932810),(0x4620b7a59381,0x293108b76a54)]),
     (0xd9b, [(0x6420b7a59381,0x76b54a932810),(0x4620b7a59381,0x329108b76a54),(0x4620b7a59381,0x76a54b932810),(0x4602b7a59381,0x76a54b932810)]),
     (0xe9b, []),
     (0xf1b, []),
     (0x3eb, []),
     (0x5eb, []),
     (0x9eb, []),
     (0x6eb, [(0x6420b7a59381,0xb76a54293810),(0x4620b7a59381,0xb76a54293810)]),
     (0xaeb, [(0x6420b7a59381,0x6b7a54293810)]),
     (0xceb, [(0x6420b7a59381,0x76ba54293810)]),
     (0x76b, [(0x6420b7a59381,0xb764a5293810),(0x4620b7a59381,0x9326a54b7810)]),
     (0xb6b, [(0x6420b7a59381,0x6b74a5293810),(0x4620b7a59381,0x2936a54b7810),(0x4620b7a59381,0x6a54b7293810),(0x2640b7a59381,0x6a54932b7810)]),
     (0xd6b, [(0x6420b7a59381,0x76b4a5293810),(0x4620b7a59381,0x3296a54b7810)]),
     (0xe6b, []),
     (0x7ab, [(0x6420b7a59381,0xb7654a293810)]),
     (0xbab, [(0x6420b7a59381,0x6b754a293810)]),
     (0xdab, [(0x6420b7a59381,0x76b54a293810),(0x4620b7a59381,0x76a54b293810)]),
     (0xeab, []),
     (0xf2b, []),
     (0x7cb, []),
     (0xbcb, []),
     (0xdcb, []),
     (0xecb, []),
     (0xf4b, []),
     (0xf8b, []),
     (0x3f3, []),
     (0x5f3, []),
     (0x9f3, []),
     (0x6f3, [(0x6420b7a59381,0xb76a54329810),(0x4620b7a59381,0xb76a54329810)]),
     (0xaf3, [(0x6420b7a59381,0x6b7a54329810)]),
     (0xcf3, [(0x6420b7a59381,0x76ba54329810)]),
     (0x773, [(0x6420b7a59381,0xb764a5329810)]),
     (0xb73, [(0x6420b7a59381,0x6b74a5329810),(0x4620b7a59381,0x6a54b7329810)]),
     (0xd73, [(0x6420b7a59381,0x76b4a5329810)]),
     (0xe73, []),
     (0x7b3, [(0x6420b7a59381,0xb7654a329810),(0x4620b7a59381,0x93276a54b810)]),
     (0xbb3, [(0x6420b7a59381,0x6b754a329810),(0x4620b7a59381,0x29376a54b810)]),
     (0xdb3, [(0x6420b7a59381,0x76b54a329810),(0x4620b7a59381,0x32976a54b810),(0x4620b7a59381,0x76a54b329810),(0x2640b7a59381,0x76a54932b810)]),
     (0xeb3, []),
     (0xf33, []),
     (0x7d3, []),
     (0xbd3, []),
     (0xdd3, []),
     (0xed3, []),
     (0xf53, []),
     (0xf93, []),
     (0x7e3, []),
     (0xbe3, []),
     (0xde3, []),
     (0xee3, []),
     (0xf63, []),
     (0xfa3, []),
     (0xfc3, []),
     (0x1fd, []),
     (0x2fd, []),
     (0x4fd, []),
     (0x8fd, []),
     (0x37d, []),
     (0x57d, []),
     (0x97d, []),
     (0x67d, []),
     (0xa7d, []),
     (0xc7d, []),
     (0x3bd, []),
     (0x5bd, []),
     (0x9bd, []),
     (0x6bd, []),
     (0xabd, []),
     (0xcbd, []),
     (0x73d, []),
     (0xb3d, []),
     (0xd3d, []),
     (0xe3d, []),
     (0x3dd, []),
     (0x5dd, []),
     (0x9dd, []),
     (0x6dd, [(0x6420b7a59381,0xb76a54932081),(0x4620b7a59381,0x932b76a54081),(0x4620b7a59381,0xb76a54932081),(0x2640b7a59381,0xb76a54932081)]),
     (0xadd, [(0x6420b7a59381,0x6b7a54932081),(0x4620b7a59381,0x293b76a54081)]),
     (0xcdd, [(0x6420b7a59381,0x76ba54932081),(0x4620b7a59381,0x329b76a54081)]),
     (0x75d, [(0x6420b7a59381,0xb764a5932081)]),
     (0xb5d, [(0x6420b7a59381,0x6b74a5932081),(0x4620b7a59381,0x6a54b7932081)]),
     (0xd5d, [(0x6420b7a59381,0x76b4a5932081)]),
     (0xe5d, []),
     (0x79d, [(0x6420b7a59381,0xb7654a932081)]),
     (0xb9d, [(0x6420b7a59381,0x6b754a932081)]),
     (0xd9d, [(0x6420b7a59381,0x76b54a932081),(0x4620b7a59381,0x76a54b932081)]),
     (0xe9d, []),
     (0xf1d, []),
     (0x3ed, []),
     (0x5ed, []),
     (0x9ed, []),
     (0x6ed, [(0x6420b7a59381,0xb76a54293081),(0x4620b7a59381,0x9328106a54b7),(0x4620b7a59381,0xb76a54293081),(0x4602b7a59381,0xb76a54281093)]),
     (0xaed, [(0x6420b7a59381,0x6b7a54293081),(0x4620b7a59381,0x2938106a54b7)]),
     (0xced, [(0x6420b7a59381,0x76ba54293081),(0x4620b7a59381,0x3298106a54b7)]),
     (0x76d, [(0x6420b7a59381,0xb764a5293081),(0x4620b7a59381,0x9320816a54b7),(0x4620b7a59381,0x9326a54b7081),(0x2640b7a59381,0x8106a54932b7)]),
     (0xb6d, [(0x6420b7a59381,0x6b74a5293081),(0x4620b7a59381,0x2930816a54b7),(0x4620b7a59381,0x2936a54b7081),(0x2640b7a59381,0x0816a54932b7),
        (0x4620b7a59381,0x6a54b7293081),(0x4602b7a59381,0x6a54b7281093),(0x2640b7a59381,0x6a54932b7081),(0x0642b7a59381,0x6a54932810b7)]),
     (0xd6d, [(0x6420b7a59381,0x76b4a5293081),(0x4620b7a59381,0x3290816a54b7),(0x4620b7a59381,0x3296a54b7081),(0x2640b7a59381,0x1086a54932b7)]),
     (0xe6d, []),
     (0x7ad, [(0x6420b7a59381,0xb7654a293081),(0x4620b7a59381,0x9321086a54b7)]),
     (0xbad, [(0x6420b7a59381,0x6b754a293081),(0x4620b7a59381,0x2931086a54b7)]),
     (0xdad, [(0x6420b7a59381,0x76b54a293081),(0x4620b7a59381,0x3291086a54b7),(0x4620b7a59381,0x76a54b293081),(0x4602b7a59381,0x76a54b281093)]),
     (0xead, []),
     (0xf2d, []),
     (0x7cd, []),
     (0xbcd, []),
     (0xdcd, []),
     (0xecd, []),
     (0xf4d, []),
     (0xf8d, []),
     (0x3f5, []),
     (0x5f5, []),
     (0x9f5, []),
     (0x6f5, [(0x6420b7a59381,0xb76a54329081),(0x4620b7a59381,0xb76a54329081)]),
     (0xaf5, [(0x6420b7a59381,0x6b7a54329081)]),
     (0xcf5, [(0x6420b7a59381,0x76ba54329081)]),
     (0x775, [(0x6420b7a59381,0xb764a5329081)]),
     (0xb75, [(0x6420b7a59381,0x6b74a5329081),(0x4620b7a59381,0x6a54b7329081)]),
     (0xd75, [(0x6420b7a59381,0x76b4a5329081)]),
     (0xe75, []),
     (0x7b5, [(0x6420b7a59381,0xb7654a329081),(0x4620b7a59381,0x93276a54b081)]),
     (0xbb5, [(0x6420b7a59381,0x6b754a329081),(0x4620b7a59381,0x29376a54b081)]),
     (0xdb5, [(0x6420b7a59381,0x76b54a329081),(0x4620b7a59381,0x32976a54b081),(0x4620b7a59381,0x76a54b329081),(0x2640b7a59381,0x76a54932b081)]),
     (0xeb5, []),
     (0xf35, []),
     (0x7d5, []),
     (0xbd5, []),
     (0xdd5, []),
     (0xed5, []),
     (0xf55, []),
     (0xf95, []),
     (0x7e5, []),
     (0xbe5, []),
     (0xde5, []),
     (0xee5, []),
     (0xf65, []),
     (0xfa5, []),
     (0xfc5, []),
     (0x3f9, []),
     (0x5f9, []),
     (0x9f9, []),
     (0x6f9, []),
     (0xaf9, []),
     (0xcf9, []),
     (0x779, []),
     (0xb79, []),
     (0xd79, []),
     (0xe79, []),
     (0x7b9, []),
     (0xbb9, []),
     (0xdb9, []),
     (0xeb9, []),
     (0xf39, []),
     (0x7d9, []),
     (0xbd9, []),
     (0xdd9, []),
     (0xed9, []),
     (0xf59, []),
     (0xf99, []),
     (0x7e9, []),
     (0xbe9, []),
     (0xde9, []),
     (0xee9, []),
     (0xf69, []),
     (0xfa9, []),
     (0xfc9, []),
     (0x7f1, []),
     (0xbf1, []),
     (0xdf1, []),
     (0xef1, []),
     (0xf71, []),
     (0xfb1, []),
     (0xfd1, []),
     (0xfe1, []),
     (0x1fe, []),
     (0x2fe, []),
     (0x4fe, []),
     (0x8fe, []),
     (0x37e, []),
     (0x57e, []),
     (0x97e, []),
     (0x67e, []),
     (0xa7e, []),
     (0xc7e, []),
     (0x3be, []),
     (0x5be, []),
     (0x9be, []),
     (0x6be, []),
     (0xabe, []),
     (0xcbe, []),
     (0x73e, []),
     (0xb3e, []),
     (0xd3e, []),
     (0xe3e, []),
     (0x3de, []),
     (0x5de, []),
     (0x9de, []),
     (0x6de, [(0x6420b7a59381,0xb76a54932108),(0x4620b7a59381,0x932b76a54108),(0x4620b7a59381,0xb76a54932108),(0x2640b7a59381,0xb76a54932108)]),
     (0xade, [(0x6420b7a59381,0x6b7a54932108),(0x4620b7a59381,0x293b76a54108)]),
     (0xcde, [(0x6420b7a59381,0x76ba54932108),(0x4620b7a59381,0x329b76a54108)]),
     (0x75e, [(0x6420b7a59381,0xb764a5932108)]),
     (0xb5e, [(0x6420b7a59381,0x6b74a5932108),(0x4620b7a59381,0x6a54b7932108)]),
     (0xd5e, [(0x6420b7a59381,0x76b4a5932108)]),
     (0xe5e, []),
     (0x79e, [(0x6420b7a59381,0xb7654a932108)]),
     (0xb9e, [(0x6420b7a59381,0x6b754a932108)]),
     (0xd9e, [(0x6420b7a59381,0x76b54a932108),(0x4620b7a59381,0x76a54b932108)]),
     (0xe9e, []),
     (0xf1e, []),
     (0x3ee, []),
     (0x5ee, []),
     (0x9ee, []),
     (0x6ee, [(0x6420b7a59381,0xb76a54293108),(0x4620b7a59381,0xb76a54293108)]),
     (0xaee, [(0x6420b7a59381,0x6b7a54293108)]),
     (0xcee, [(0x6420b7a59381,0x76ba54293108)]),
     (0x76e, [(0x6420b7a59381,0xb764a5293108),(0x4620b7a59381,0x9326a54b7108)]),
     (0xb6e, [(0x6420b7a59381,0x6b74a5293108),(0x4620b7a59381,0x2936a54b7108),(0x4620b7a59381,0x6a54b7293108),(0x2640b7a59381,0x6a54932b7108)]),
     (0xd6e, [(0x6420b7a59381,0x76b4a5293108),(0x4620b7a59381,0x3296a54b7108)]),
     (0xe6e, []),
     (0x7ae, [(0x6420b7a59381,0xb7654a293108)]),
     (0xbae, [(0x6420b7a59381,0x6b754a293108)]),
     (0xdae, [(0x6420b7a59381,0x76b54a293108),(0x4620b7a59381,0x76a54b293108)]),
     (0xeae, []),
     (0xf2e, []),
     (0x7ce, []),
     (0xbce, []),
     (0xdce, []),
     (0xece, []),
     (0xf4e, []),
     (0xf8e, []),
     (0x3f6, []),
     (0x5f6, []),
     (0x9f6, []),
     (0x6f6, [(0x6420b7a59381,0xb76a54329108),(0x4620b7a59381,0x93281076a54b),(0x4620b7a59381,0xb76a54329108),(0x4602b7a59381,0xb76a54328109)]),
     (0xaf6, [(0x6420b7a59381,0x6b7a54329108),(0x4620b7a59381,0x29381076a54b)]),
     (0xcf6, [(0x6420b7a59381,0x76ba54329108),(0x4620b7a59381,0x32981076a54b)]),
     (0x776, [(0x6420b7a59381,0xb764a5329108),(0x4620b7a59381,0x93208176a54b)]),
     (0xb76, [(0x6420b7a59381,0x6b74a5329108),(0x4620b7a59381,0x29308176a54b),(0x4620b7a59381,0x6a54b7329108),(0x4602b7a59381,0x6a54b7328109)]),
     (0xd76, [(0x6420b7a59381,0x76b4a5329108),(0x4620b7a59381,0x32908176a54b)]),
     (0xe76, []),
     (0x7b6, [(0x6420b7a59381,0xb7654a329108),(0x4620b7a59381,0x93210876a54b),(0x4620b7a59381,0x93276a54b108),(0x2640b7a59381,0x81076a54932b)]),
     (0xbb6, [(0x6420b7a59381,0x6b754a329108),(0x4620b7a59381,0x29310876a54b),(0x4620b7a59381,0x29376a54b108),(0x2640b7a59381,0x08176a54932b)]),
     (0xdb6, [(0x6420b7a59381,0x76b54a329108),(0x4620b7a59381,0x32910876a54b),(0x4620b7a59381,0x32976a54b108),(0x2640b7a59381,0x10876a54932b),
        (0x4620b7a59381,0x76a54b329108),(0x4602b7a59381,0x76a54b328109),(0x2640b7a59381,0x76a54932b108),(0x0642b7a59381,0x76a54932810b)]),
     (0xeb6, []),
     (0xf36, []),
     (0x7d6, []),
     (0xbd6, []),
     (0xdd6, []),
     (0xed6, []),
     (0xf56, []),
     (0xf96, []),
     (0x7e6, []),
     (0xbe6, []),
     (0xde6, []),
     (0xee6, []),
     (0xf66, []),
     (0xfa6, []),
     (0xfc6, []),
     (0x3fa, []),
     (0x5fa, []),
     (0x9fa, []),
     (0x6fa, []),
     (0xafa, []),
     (0xcfa, []),
     (0x77a, []),
     (0xb7a, []),
     (0xd7a, []),
     (0xe7a, []),
     (0x7ba, []),
     (0xbba, []),
     (0xdba, []),
     (0xeba, []),
     (0xf3a, []),
     (0x7da, []),
     (0xbda, []),
     (0xdda, []),
     (0xeda, []),
     (0xf5a, []),
     (0xf9a, []),
     (0x7ea, []),
     (0xbea, []),
     (0xdea, []),
     (0xeea, []),
     (0xf6a, []),
     (0xfaa, []),
     (0xfca, []),
     (0x7f2, []),
     (0xbf2, []),
     (0xdf2, []),
     (0xef2, []),
     (0xf72, []),
     (0xfb2, []),
     (0xfd2, []),
     (0xfe2, []),
     (0x3fc, []),
     (0x5fc, []),
     (0x9fc, []),
     (0x6fc, []),
     (0xafc, []),
     (0xcfc, []),
     (0x77c, []),
     (0xb7c, []),
     (0xd7c, []),
     (0xe7c, []),
     (0x7bc, []),
     (0xbbc, []),
     (0xdbc, []),
     (0xebc, []),
     (0xf3c, []),
     (0x7dc, []),
     (0xbdc, []),
     (0xddc, []),
     (0xedc, []),
     (0xf5c, []),
     (0xf9c, []),
     (0x7ec, []),
     (0xbec, []),
     (0xdec, []),
     (0xeec, []),
     (0xf6c, []),
     (0xfac, []),
     (0xfcc, []),
     (0x7f4, []),
     (0xbf4, []),
     (0xdf4, []),
     (0xef4, []),
     (0xf74, []),
     (0xfb4, []),
     (0xfd4, []),
     (0xfe4, []),
     (0x7f8, []),
     (0xbf8, []),
     (0xdf8, []),
     (0xef8, []),
     (0xf78, []),
     (0xfb8, []),
     (0xfd8, []),
     (0xfe8, []),
     (0xff0, [])])
    (add_name graph12_0 (
      add_name graph12_1 (
      add_name graph12_2 (
      add_name graph12_3 (
      add_name graph12_4 (no_names)))))) (by decide +kernel)

end Tables

end BinaryAtlas

open BinaryAtlas.Tables

theorem OMA.solution : OMA.R_mse_100293_c2_R2.H1 :=
  finite_classification sized8 sized9 sized10 sized11 sized12
