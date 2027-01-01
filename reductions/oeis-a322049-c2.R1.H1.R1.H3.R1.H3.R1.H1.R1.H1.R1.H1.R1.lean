import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Reduction oeis-a322049-c2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1 of step oeis-a322049-c2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
## From a pair of histories to one snapshot on the smaller board

Work at (x,y)=(2q-i,q+2i+s), 5 ≤ s ≤ 15. The available comparison on
the moving cone stops when 2t+2 passes y. One old-board observation
at t=i+23 suffices to rule out a discrepancy at *any* later time.
Indeed, at that time the whole knight neighborhood is still in the
cone, allowing each marked neighbor to stop future births in both
boards. The only special site is the near-diagonal point of the
16-cell component in the q = 2 mod 3 phase.

The moving-cone input H1 is designed for the lane_sync, hole_off
and cluster_off arguments of our #422069 (based on #414198). H2 asks
only about the first 16 layers. H3 is a single-board isolation test:
no comparison with the translated board and no time quantifier.
H4 is a finite check of the two small boards. The five deleted
points and the original bands are due to @PythonProgrammer77 (#422123).
-/
open OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner
open OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1 (avoids_marks included)

def H1 : Prop :=
  ∀ k t : ℕ, let q := (2:ℕ)^k
    256 ≤ q → 16 ≤ t → ∀ x y : ℤ, y ≤ x → x-y ≤ (q:ℤ)+1 →
    5*(q:ℤ) ≤ 2*x+y →
    (2*(t:ℤ)+2 ≤ y ∨ (3*x=5*(q:ℤ)+8 ∧ x=y+1)) →
    let a := (x+3*(q:ℤ),y+3*(q:ℤ))
    (a ∈ gen (3*q+t) \ gen (3*q+t-1) ↔ (x,y) ∈ gen (q+t) \ gen (q+t-1)) ∧
    (2*(t:ℤ)+2 ≤ y → ((x,y) ∈ gen (q+t) ∨
      ∃ p ∈ nbrs (x,y), p ∈ gen (q+t-1)) →
      ∀ v : ℕ, t+1 < v → a ∉ gen (3*q+v) \ gen (3*q+v-1))

def H2 : Prop :=
  ∀ k t : ℕ, let q := (2:ℕ)^k
    256 ≤ q → t < 16 → ∀ x y : ℤ, y ≤ x →
    5*(q:ℤ)+4 < 2*x+y → 2*x+y ≤ 5*(q:ℤ)+15 → 2*x-y < 3*(q:ℤ) →
    (x-2*(q:ℤ),y-(q:ℤ)) ∉ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ)) →
    ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (3*q+t) \ gen (3*q+t-1) ↔
     (x,y) ∈ gen (q+t) \ gen (q+t-1))

def H3 : Prop :=
  ∀ k : ℕ, let q := (2:ℕ)^k
    256 ≤ q → ∀ x y : ℤ, y ≤ x →
    5*(q:ℤ)+4 < 2*x+y → 2*x+y ≤ 5*(q:ℤ)+15 → 2*x-y < 3*(q:ℤ) →
    (x-2*(q:ℤ),y-(q:ℤ)) ∉ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ)) →
    ¬ (3*x=5*(q:ℤ)+8 ∧ x=y+1) →
    let T := q + (2*(q:ℤ)-x+23).toNat
    let marked := fun p => p ∈ gen T ∨ ∃ z ∈ nbrs p, z ∈ gen (T-1)
    marked (x,y) ∨ ∀ p ∈ nbrs (x,y), marked p

def H4 : Prop :=
  ∀ q : ℕ, q=64 ∨ q=128 → ∀ t : ℕ, t < q → ∀ x y : ℤ, y ≤ x →
    5*(q:ℤ)+4 < 2*x+y → 2*x+y ≤ 5*(q:ℤ)+15 → 2*x-y < 3*(q:ℤ) →
    (x-2*(q:ℤ),y-(q:ℤ)) ∉ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ)) →
    ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (3*q+t) \ gen (3*q+t-1) ↔
     (x,y) ∈ gen (q+t) \ gen (q+t-1))

lemma lifted (cone : H1) {k q u v : ℕ} (hq : q = 2^k) (big : 256 ≤ q)
    (hu : 16 ≤ u) (hv : u+1 < v)
    (x y : ℤ) (dx : x-y ≤ (q:ℤ)+1) (dy : y-x ≤ (q:ℤ)+1)
    (ax : 2*(u:ℤ)+2 ≤ x) (ay : 2*(u:ℤ)+2 ≤ y) (hs : 5*(q:ℤ) ≤ 2*x+y)
    (mark : (x,y) ∈ gen (q+u) ∨ ∃ p ∈ nbrs (x,y), p ∈ gen (q+u-1)) :
    (x+3*(q:ℤ),y+3*(q:ℤ)) ∉ gen (3*q+v) \ gen (3*q+v-1) := by
  subst q
  by_cases h : y ≤ x
  · exact (cone k u big hu x y h dx hs (Or.inl ay)).2 ay mark v hv
  have rev : (y,x) ∈ gen (2^k+u) ∨ ∃ p ∈ nbrs (y,x), p ∈ gen (2^k+u-1) := by
    rcases mark with on | ⟨⟨a,b⟩,adj,on⟩
    · exact Or.inl ((gen_sw _ x y).mpr on)
    right
    refine ⟨(b,a),?_,(gen_sw _ a b).mpr on⟩
    rw [mem_nbrs'] at adj ⊢
    dsimp only at adj ⊢
    rcases adj with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] <;> decide
  have ban := (cone k u big hu y x (by omega) dy (by omega) (Or.inl ax)).2 ax rev v hv
  intro birth
  obtain ⟨on,off⟩ := Finset.mem_sdiff.mp birth
  exact ban (Finset.mem_sdiff.mpr ⟨(gen_sw _ _ _).mpr on,fun e => off ((gen_sw _ _ _).mp e)⟩)

lemma knight_bounds {X Y x y : ℤ} (adj : (X,Y) ∈ nbrs (x,y)) :
    x-2 ≤ X ∧ y-2 ≤ Y ∧ X-Y ≤ x-y+3 ∧ Y-X ≤ y-x+3 ∧ 2*x+y-5 ≤ 2*X+Y := by
  rw [mem_nbrs'] at adj
  dsimp only at adj
  omega

lemma first {t : ℕ} {p : ℤ × ℤ} (on : p ∈ gen t) (nz : p ∉ gen 0) :
    ∃ j ≤ t, p ∈ gen j \ gen (j-1) := by
  induction t with
  | zero => exact (nz on).elim
  | succ n ih =>
    by_cases e : p ∈ gen n
    · obtain ⟨j,hj,f⟩ := ih e
      exact ⟨j,by omega,f⟩
    exact ⟨n+1,le_rfl,Finset.mem_sdiff.mpr ⟨on,by simpa⟩⟩

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro cone first16 stop small k t q hq ht x y xy low high edge good
  have sep : x-y ≤ (q:ℤ)-2 := by omega
  have far : 3*(q:ℤ) < x+y := by omega
  have large : q=64 ∨ q=128 ∨ 256 ≤ q := by
    by_cases h : 8 ≤ k
    · exact Or.inr (Or.inr (Nat.pow_le_pow_right (by decide : 0 < 2) h))
    have ge : 6 ≤ k := by
      by_contra! bad
      have sm : (2:ℕ)^k < 2^6 := Nat.pow_lt_pow_right (by decide) bad
      unfold q at hq
      omega
    have vals : k=6 ∨ k=7 := by omega
    unfold q
    rcases vals with h6 | h7
    · rw [h6];decide
    · rw [h7];decide
  have transfer : ∀ j : ℕ, j < q →
      ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (3*q+j) \ gen (3*q+j-1) ↔
       (x,y) ∈ gen (q+j) \ gen (q+j-1)) := by
    intro j hj
    by_cases big : 256 ≤ q
    · by_cases early : j < 16
      · exact first16 k j big early x y xy low high edge good
      by_cases inside : 2*(j:ℤ)+2 ≤ y ∨ (3*x=5*(q:ℤ)+8 ∧ x=y+1)
      · exact (cone k j big (by omega) x y xy (by omega) (by omega) inside).1
      let u := (2*(q:ℤ)-x+23).toNat
      have hu : 16 ≤ u := by unfold u;omega
      have late : u+2 < j := by unfold u;omega
      have pad : 2*(u:ℤ)+4 ≤ y := by unfold u;omega
      have marks := stop k big x y xy low high edge good (by omega)
      have left : (x+3*(q:ℤ),y+3*(q:ℤ)) ∉ gen (3*q+j) \ gen (3*q+j-1) := by
        rcases marks with a | b
        · exact lifted cone (k:=k) (q:=q) rfl big hu (by omega) x y (by omega)
            (by omega) (by omega) (by omega) (by omega) a
        intro f
        obtain ⟨n,en⟩ : ∃ n, 3*q+j=n+2 := ⟨3*q+j-2,by omega⟩
        rw [en] at f
        obtain ⟨on,off⟩ := Finset.mem_sdiff.mp f
        obtain ⟨⟨⟨a,c⟩,mem,near⟩,_⟩ := ((mem_gen_succ _ _).mp on).resolve_left off
        have pr := parent_new f mem near
        let X := a-3*(q:ℤ)
        let Y := c-3*(q:ℤ)
        have adj : (X,Y) ∈ nbrs (x,y) := by
          have near' := reverse_step near
          rw [mem_nbrs] at near' ⊢
          rw [show (X,Y)-(x,y) = (a,c)-(x+3*(q:ℤ),y+3*(q:ℤ)) by
            apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, X,Y] <;> omega]
          exact near'
        have mk := b (X,Y) adj
        have kin := knight_bounds adj
        clear adj
        have no := lifted cone (k:=k) (q:=q) (v:=j-1) rfl big hu (by omega)
          X Y (by omega) (by omega) (by omega) (by omega) (by omega) mk
        rw [show X+3*q=a by unfold X;omega,show Y+3*q=c by unfold Y;omega,
            show 3*q+(j-1)=n+1 by omega] at no
        exact no pr
      have right : (x,y) ∉ gen (q+j) \ gen (q+j-1) := by
        intro f
        rcases marks with a | b
        · exact avoids_marks (t:=q+u) (by omega) (by omega) f a
        obtain ⟨n,en⟩ : ∃ n, q+j=n+2 := ⟨q+j-2,by omega⟩
        rw [en] at f
        obtain ⟨on,off⟩ := Finset.mem_sdiff.mp f
        obtain ⟨⟨a,mem,near⟩,_⟩ := ((mem_gen_succ _ _).mp on).resolve_left off
        exact avoids_marks (t:=q+u) (n:=n+1) (by omega) (by omega)
          (parent_new f mem near) (b a (reverse_step near))
      exact iff_of_false left right
    exact small q (by omega) j hj x y xy low high edge good
  constructor
  · intro on
    obtain ⟨i,hi,f⟩ := first on (by
      intro h
      have a := sum_bound h
      dsimp only at a
      omega)
    have a := sum_bound (Finset.mem_sdiff.mp f).1
    dsimp only at a
    obtain ⟨j,rfl⟩ : ∃ j, i=3*q+j := ⟨i-3*q,by omega⟩
    exact included (by omega : q+j ≤ t) (Finset.mem_sdiff.mp ((transfer j (by omega)).mp f)).1
  · intro on
    obtain ⟨i,hi,f⟩ := first on (by
      intro h
      have a := sum_bound h
      dsimp only at a
      omega)
    have a := sum_bound (Finset.mem_sdiff.mp f).1
    dsimp only at a
    obtain ⟨j,rfl⟩ : ∃ j, i=q+j := ⟨i-q,by omega⟩
    exact included (by omega : 3*q+j ≤ 2*q+t) (Finset.mem_sdiff.mp ((transfer j (by omega)).mpr f)).1


end OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
