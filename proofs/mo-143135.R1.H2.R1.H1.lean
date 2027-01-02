import OMAReductions.R_mo_143135_R1_H2_R1
import Mathlib

/-!
# Star-shaped Følner sequences in wreath products of finite groups by the integers

Let G be an amenable group with a finite generating set S. MathOverflow question 143135 asks whether G has a sequence of
finite sets F_n such that the part of F_n on its boundary tends to zero and every point of F_n is joined to a centre of F_n
by a shortest path of the Cayley graph that stays in F_n. For groups in which the balls grow slowly enough the balls have
this property. This file proves it for the restricted wreath products of a finite group A by the integers (lamplighter
groups), with any finite generating set. The group A need not be commutative. The general question is not treated.

An element of G is given by a cursor (an integer) and a configuration (a function from the integers to A with finite
support).

Outline
1. Setup, Supply. For each finite generating set the generators move the cursor and change the configuration only by bounded
   distances, and every bounded change is made by words of bounded length.
2. Clip, Glue, Visit, Pass. Suppose the configuration of a point carries a prescribed pattern on a long enough interval of
   positive integers, and that the cursor of the point is not strictly inside the interval. Then a shortest path from the identity to this point does not go strictly
   beyond the far end of the interval, then strictly below its near end, and then strictly beyond the far end again.
3. Rare. Among the configurations on a long interval, only a small part carries no such pattern in a given region. This is a
   count in a finite set.
4. Escape, Box. Take the box of all points whose cursor and configuration live on [-n, n]. Its boundary points have their
   cursor within a fixed distance of -n or n. For all points of the box with such a cursor, except for a small part of
   them, a shortest path from the identity has at most a fixed number of vertices outside the box.
5. Star. Adding to the box a shortest path from the identity to each of these points gives a finite set that is star-shaped
   about the identity. For large n its boundary is a small part of it.

CREDIT
Proof and Lean text of the parts by GPT-6.3 Astra; assembly by Claude Opus 5.6.
-/

section
/- Interfaces for finite lamps. All vertex types and lamp types live in Type 0.
The two orientations share the graph. Lengths and counts are natural numbers. -/

namespace Dst
open OMA.S_mo_143135
noncomputable section

def Lamps (G : Type) [Group G] : Prop :=
  (∃ (A : Subgroup G) (z : G →* Multiplicative ℤ) (f : G → ℤ → A),
      Finite A ∧
      (∀ x y i, f (x * y) i = f x i * f y (i - (z x).toAdd)) ∧
      (∀ x, {i | f x i ≠ 1}.Finite) ∧
      (∀ (k : ℤ) (u : ℤ → A), {i | u i ≠ 1}.Finite →
        ∃! x, (z x).toAdd = k ∧ f x = u))

structure Chart (G A : Type) where
  h : G → ℤ
  f : G → ℤ → A
  put : ℤ → (ℤ → A) → G

variable {G A : Type} [Group G] [Group A]

def Chart.flip (C : Chart G A) : Chart G A where
  h x := -C.h x
  f x i := C.f x (-i)
  put k u := C.put (-k) (fun i => u (-i))

abbrev len (S : Finset G) : G → G → ℕ := (cayley S).dist

def Conf (u : ℤ → A) : Prop := {i | u i ≠ 1}.Finite

structure Frame (S : Finset G) (C : Chart G A) (d r : ℕ) : Prop where
  conn : (cayley S).Connected
  pos : 0 < d
  le : d ≤ r
  base : C.h 1 = 0
  off : ∀ i, C.f 1 i = 1
  fin : ∀ x, Conf (C.f x)
  read : ∀ k u, Conf u → C.h (C.put k u) = k ∧ C.f (C.put k u) = u
  inj : ∀ x y, C.h x = C.h y → C.f x = C.f y → x = y
  step : ∀ x y, (cayley S).Adj x y →
    C.h x - d ≤ C.h y ∧ C.h y ≤ C.h x + d ∧
    ∀ i, i < C.h x - r ∨ C.h x + r < i → C.f x i = C.f y i
  fast : ∀ x, ∃ y, (cayley S).Adj x y ∧ C.h y = C.h x + d
  same : ∀ x y u v, C.h y - C.h x = C.h v - C.h u →
    (∀ i, (C.f x (C.h x + i))⁻¹ * C.f y (C.h x + i) =
          (C.f u (C.h u + i))⁻¹ * C.f v (C.h u + i)) →
    len S x y = len S u v

def SetupLaw : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
    Lamps G → ∃ (A : Subgroup G), Finite A ∧ ∃ (C : Chart G A) (d r : ℕ),
      Frame S C d r ∧ Frame S C.flip d r

def Span (S : Finset G) (C : Chart G A) (B : ℕ) : Prop :=
  ∀ (a b : ℤ) (x y : G), a ≤ C.h x → C.h x ≤ b → a ≤ C.h y → C.h y ≤ b →
    (∀ i, i < a ∨ b < i → C.f x i = C.f y i) →
    len S x y ≤ B * ((b - a).toNat + 1)

def Link (S : Finset G) (C : Chart G A) (c e : ℤ) (w : G) (M : ℕ) : Prop :=
  C.h w = e ∧ (∀ i, i < c ∨ e < i → C.f w i = 1) ∧ len S (C.put c 1) w ≤ M

def SupplyLaw : Prop :=
  ∀ {G A : Type} [Group G] [Group A] [Finite A] {S : Finset G} {C : Chart G A} {d r : ℕ},
    Frame S C d r → ∃ B J : ℕ, Span S C B ∧
      ∀ (a : ℤ) (m : ℕ), ∃ w, Link S C (a - r) (a + ↑(m*d) + r) w (m + J)

/-- Only indices through m matter. No stationary steps before m. -/
def Geo (S : Finset G) (p : ℕ → G) (m : ℕ) : Prop :=
  (∀ i, i < m → (cayley S).Adj (p i) (p (i+1))) ∧
  ∀ u v, u ≤ v → v ≤ m → len S (p u) (p v) = v - u

def ticks (u v : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact ((Finset.Ico u v).filter P).card

def hits (C : Chart G A) (p : ℕ → G) (u v : ℕ) (a b : ℤ) : ℕ :=
  ticks u v fun i => a ≤ C.h (p i) ∧ C.h (p i) ≤ b

def lo (C : Chart G A) (c : ℤ) (x : G) : G :=
  C.put (min (C.h x) c) (fun i => if i < c then C.f x i else 1)

def hi (C : Chart G A) (e : ℤ) (x : G) : G :=
  C.put (max (C.h x) e) (fun i => if e < i then C.f x i else 1)

/-- Sum of projected distances, with a break at z in both projections. -/
def bill (S : Finset G) (C : Chart G A) (c e : ℤ) (x z y : G) : ℕ :=
  len S (lo C c x) (lo C c z) + len S (lo C c z) (lo C c y) +
  len S (hi C e x) (hi C e z) + len S (hi C e z) (hi C e y)

def Clipped (S : Finset G) (C : Chart G A) (r K : ℕ) : Prop :=
  ∀ (p : ℕ → G) (m : ℕ), Geo S p m → ∀ u t v, u ≤ t → t ≤ v → v ≤ m →
  ∀ a b : ℤ, a ≤ b →
    hits C p u v a b + bill S C (a - r) (b + r) (p u) (p t) (p v) ≤
    v - u + K * (hits C p u v (a - 2 * r) (b + 2 * r) - hits C p u v a b)

def ClipLaw : Prop :=
  ∀ {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A} {d r B : ℕ},
    Frame S C d r → Span S C B → ∃ K, Clipped S C r K

def ShortJoin (S : Finset G) (C : Chart G A) (L : ℕ) : Prop :=
  ∀ (c e : ℤ) (x y : G), c ≤ C.h x → C.h x ≤ e → c ≤ C.h y → C.h y ≤ e →
    len S x y ≤ bill S C c e x x y + L * ((e-c).toNat + 1)

def FastJoin (S : Finset G) (C : Chart G A) : Prop :=
  ∀ (c e : ℤ) (w : G) (M : ℕ), Link S C c e w M →
  ∀ z y : G, 0 ≤ c → c ≤ C.h z → C.h z ≤ e →
    ((e ≤ C.h y ∧ ∀ i, c ≤ i → i ≤ e → C.f y i = C.f w i) ∨
     (C.h y ≤ c ∧ ∀ i, c ≤ i → i ≤ e → C.f y i = 1)) →
    len S 1 y ≤ bill S C c e 1 z y + 2*M

def GlueLaw : Prop :=
  ∀ {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A} {d r B : ℕ},
    Frame S C d r → Span S C B → (∃ L, ShortJoin S C L) ∧ FastJoin S C

def Clean (S : Finset G) (C : Chart G A) (r K : ℕ) : Prop :=
  ∀ (p : ℕ → G) (m : ℕ), Geo S p m → ∀ t, t ≤ m → ∀ a b : ℤ, a ≤ b →
    hits C p 0 m a b + bill S C (a - r) (b + r) (p 0) (p t) (p m) ≤ m + K

def Visits (S : Finset G) (C : Chart G A) (V : ℕ) : Prop :=
  ∀ (p : ℕ → G) (m : ℕ), Geo S p m → ∀ a b : ℤ, a ≤ b →
    hits C p 0 m a b ≤ V * ((b-a).toNat + 1)

def VisitLaw : Prop :=
  ∀ {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A} {d r K L : ℕ},
    Frame S C d r → Clipped S C r K → ShortJoin S C L →
    ∃ V H, Visits S C V ∧ Clean S C r H

def MatchAt (C : Chart G A) (w : ℕ) (P : ℤ → ℤ → ℤ → A) (x : G) (c : ℤ) : Prop :=
  ∀ i, c ≤ i → i ≤ c + w → C.f x i = P (C.h x) c i

def Barrier (S : Finset G) (C : Chart G A) (w : ℕ) (P : ℤ → ℤ → ℤ → A) : Prop :=
  ∀ (p : ℕ → G) (m : ℕ), Geo S p m → p 0 = 1 →
  ∀ c : ℤ, 0 < c → (C.h (p m) ≤ c ∨ c + w ≤ C.h (p m)) →
    MatchAt C w P (p m) c →
    ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ m →
      c + w < C.h (p i) → c + w < C.h (p k) → c ≤ C.h (p j)

def PassLaw : Prop :=
  ∀ {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A} {d r H J : ℕ},
    Frame S C d r → Clean S C r H → FastJoin S C →
    (∀ (a : ℤ) (m : ℕ), ∃ w, Link S C (a - r) (a + ↑(m*d) + r) w (m + J)) →
    ∃ w P, Barrier S C w P

def LampsIn (C : Chart G A) (n : ℕ) (x : G) : Prop :=
  ∀ i, i < -(n : ℤ) ∨ (n : ℤ) < i → C.f x i = 1

def Slice (C : Chart G A) (n : ℕ) (k : ℤ) (U : Finset G) : Prop :=
  ∀ x, x ∈ U ↔ C.h x = k ∧ LampsIn C n x

def EndAt (r n : ℕ) (k : ℤ) : Prop :=
  -(n : ℤ) ≤ k ∧ k ≤ n ∧ (k < -(n : ℤ) + r ∨ (n : ℤ) - r < k)

def Often (C : Chart G A) (r w : ℕ) (P : ℤ → ℤ → ℤ → A) : Prop :=
  ∀ T : ℕ, ∃ W : ℕ, ∀ n : ℕ, W < n → ∀ (k : ℤ) (U : Finset G), Slice C n k U →
    ∃ D : Finset G, D ⊆ U ∧ T * D.card ≤ U.card ∧
      ∀ x ∈ U, x ∉ D → ∃ c : ℤ, (n : ℤ) - W ≤ c ∧ c + w ≤ (n : ℤ) - r ∧ MatchAt C w P x c

def RareLaw : Prop :=
  ∀ {G A : Type} [Group G] [Group A] [Finite A] {S : Finset G} {C : Chart G A} {d r : ℕ},
    Frame S C d r → ∀ w P, Often C r w P

def outsideBox (C : Chart G A) (n : ℕ) (x : G) : Prop :=
  (n : ℤ) < C.h x ∨ ∃ i, (n : ℤ) < i ∧ C.f x i ≠ 1

def Few (S : Finset G) (C : Chart G A) (r : ℕ) : Prop :=
  ∀ T : ℕ, ∃ N Q : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ, EndAt r n k →
    ∀ U : Finset G, Slice C n k U →
    ∃ D : Finset G, D ⊆ U ∧ T * D.card ≤ U.card ∧
      ∀ (p : ℕ → G) (m : ℕ), Geo S p m → p 0 = 1 → p m ∈ U → p m ∉ D →
        ticks 0 m (fun i => outsideBox C n (p i)) ≤ Q

def EscapeLaw : Prop :=
  ∀ {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A} {d r V H w : ℕ}
    {P : ℤ → ℤ → ℤ → A}, Frame S C d r → Visits S C V → Clean S C r H →
    Barrier S C w P → Often C r w P → Few S C r

structure Cover (S U E D : Finset G) (Q R : ℕ) : Prop where
  root : 1 ∈ U
  ends : E ⊆ U
  rim : boundary S U ⊆ (E : Set G)
  long : ∀ x ∈ E, len S 1 x ≤ R
  short : ∀ (p : ℕ → G) (m : ℕ), Geo S p m → p 0 = 1 → p m ∈ E → p m ∉ D →
    ticks 0 m (fun i => p i ∉ U) ≤ Q

def BoxLaw : Prop :=
  ∀ {G A : Type} [Group G] [Group A] [Finite A] {S : Finset G} {C : Chart G A} {d r B : ℕ},
    Frame S C d r → Span S C B → Few S C r → Few S C.flip r →
    ∀ T : ℕ, ∃ N Q : ℕ, ∀ n : ℕ, N ≤ n → ∃ (U E D : Finset G) (L : ℕ),
      Cover S U E D Q (B * (2*n+1)) ∧ U.card = (2*n+1) * L ∧
      E.card ≤ 2*r*L ∧ T * D.card ≤ 4*r*L

def StarLaw : Prop :=
  ∀ {G : Type} [Group G] {S U E D : Finset G} {Q R : ℕ},
    (cayley S).Connected → Cover S U E D Q R →
    ∃ F : Finset G, IsStarCenter S F 1 ∧ U.card ≤ F.card ∧
      (boundary S F).ncard ≤ (Q+1)*E.card + R*D.card

/- Shared coordinate and counting lemmas. -/

theorem conf_one : Conf (1 : ℤ → A) := by
  simp [Conf]

theorem Conf.pick {f g : ℤ → A} (hf : Conf f) (hg : Conf g)
    (P : ℤ → Prop) [DecidablePred P] : Conf (fun i => if P i then f i else g i) := by
  apply (Set.Finite.union hf hg).subset
  intro i
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  split <;> tauto

variable {S : Finset G} {C : Chart G A} {d r : ℕ}

theorem Frame.low (h : Frame S C d r) (c : ℤ) (x : G) :
    C.h (lo C c x) = min (C.h x) c ∧
    C.f (lo C c x) = fun i => if i < c then C.f x i else 1 :=
  h.read _ _ ((h.fin x).pick conf_one (fun i => i < c))

theorem Frame.high (h : Frame S C d r) (e : ℤ) (x : G) :
    C.h (hi C e x) = max (C.h x) e ∧
    C.f (hi C e x) = fun i => if e < i then C.f x i else 1 :=
  h.read _ _ ((h.fin x).pick conf_one (fun i => e < i))

theorem Frame.cost (h : Frame S C d r) {x y u v : G} (hx : C.h x = C.h u)
    (hy : C.h y = C.h v)
    (hf : ∀ i, (C.f x i)⁻¹ * C.f y i = (C.f u i)⁻¹ * C.f v i) :
    len S x y = len S u v := by
  apply h.same x y u v (by rw [hx, hy])
  intro i
  rw [hx]
  exact hf _

theorem ticks_mono {u v s t : ℕ} {P Q : ℕ → Prop}
    (hu : s ≤ u) (hv : v ≤ t) (h : ∀ i, u ≤ i → i < v → P i → Q i) :
    ticks u v P ≤ ticks s t Q := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu.trans hl, hr.trans_le hv⟩, h i hl hr hp⟩

theorem ticks_union {u v : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ i, u ≤ i → i < v → P i → Q i ∨ R i) :
    ticks u v P ≤ ticks u v Q + ticks u v R := by
  classical
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
  exact Finset.mem_union.mpr ((h i hl hr hp).imp
    (fun q => Finset.mem_filter.mpr ⟨hi, q⟩) (fun q => Finset.mem_filter.mpr ⟨hi, q⟩))

theorem ticks_add {u t v : ℕ} (P : ℕ → Prop) (hu : u ≤ t) (hv : t ≤ v) :
    ticks u v P = ticks u t P + ticks t v P := by
  classical
  unfold ticks
  rw [← Finset.Ico_union_Ico_eq_Ico hu hv, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun i hi hj => by
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi hj
    omega

theorem ticks_succ {u v : ℕ} (P : ℕ → Prop) [DecidablePred P] (h : u ≤ v) :
    ticks u (v+1) P = ticks u v P + if P v then 1 else 0 := by
  rw [ticks_add P h (Nat.le_succ _)]
  by_cases hp : P v <;> simp [ticks, Nat.Ico_succ_singleton, Finset.filter_singleton, hp]

end
end Dst
end

section
namespace Dst.Setup

open OMA.S_mo_143135 SimpleGraph

variable {G A : Type} [Group G] [Group A] {S : Finset G}

section Letters

variable [DecidableEq G]

private def letters (S : Finset G) : Finset G := S ∪ S.image (fun s => s⁻¹)

private theorem mem_letters {s : G} : s ∈ letters S ↔ s ∈ S ∨ s⁻¹ ∈ S := by
  simp [letters, inv_eq_iff_eq_inv]

private theorem inv_letter {s : G} (hs : s ∈ letters S) : s⁻¹ ∈ letters S := by
  simpa only [mem_letters, inv_inv, or_comm] using hs

private theorem adj_iff {x y : G} :
    (cayley S).Adj x y ↔ x ≠ y ∧ ∃ s ∈ letters S, y = x * s := by
  rw [cayley, fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, mem_letters.mpr (.inl hs), rfl⟩
    · exact ⟨s⁻¹, inv_letter (mem_letters.mpr (.inl hs)), by simp⟩
  · rintro ⟨s, hs, rfl⟩
    rcases mem_letters.mp hs with h | h
    · exact .inl ⟨s, h, rfl⟩
    · exact .inr ⟨s⁻¹, h, by simp⟩

private theorem connected (gen : Subgroup.closure (S : Set G) = ⊤) :
    (cayley S).Connected := by
  have step (x s : G) (hs : s ∈ letters S) : (cayley S).Reachable x (x * s) := by
    by_cases he : x = x * s
    · rw [← he]
    · exact (adj_iff.mpr ⟨he, s, hs, rfl⟩).reachable
  refine (connected_iff_exists_forall_reachable _).mpr ⟨1, fun x => ?_⟩
  refine Subgroup.closure_induction_right (s := (S : Set G))
    (p := fun y _ => (cayley S).Reachable 1 y) ?_ ?_ ?_ (x := x) (by rw [gen]; trivial)
  · exact Reachable.rfl
  · exact fun y _ s hs hy => hy.trans (step y s (mem_letters.mpr (.inl hs)))
  · exact fun y _ s hs hy => hy.trans (step y s⁻¹ (inv_letter (mem_letters.mpr (.inl hs))))

-- Maximizing signed height suffices since the letters are closed under inversion.
private theorem jump (gen : Subgroup.closure (S : Set G) = ⊤)
    (z : G →* Multiplicative ℤ) (x : G) (hx : (z x).toAdd = 1) :
    ∃ t ∈ letters S, 0 < (z t).toAdd ∧ ∀ s ∈ letters S, (z s).toAdd ≤ (z t).toAdd := by
  have hn : ∃ s ∈ S, (z s).toAdd ≠ 0 := by
    by_contra! hz
    have hk : Subgroup.closure (S : Set G) ≤ z.ker :=
      (Subgroup.closure_le _).mpr fun s hs => MonoidHom.mem_ker.mpr (toAdd_eq_zero.mp (hz s hs))
    have hxk : x ∈ z.ker := hk (by rw [gen]; trivial)
    have he : (z x).toAdd = 0 := toAdd_eq_zero.mpr (MonoidHom.mem_ker.mp hxk)
    omega
  obtain ⟨s, hs, hne⟩ := hn
  have hs' : s ∈ letters S := mem_letters.mpr (.inl hs)
  obtain ⟨t, ht, hmax⟩ := (letters S).exists_max_image (fun a => (z a).toAdd) ⟨s, hs'⟩
  refine ⟨t, ht, ?_, hmax⟩
  have hp := hmax s hs'
  have hm := hmax s⁻¹ (inv_letter hs')
  rw [map_inv, toAdd_inv] at hm
  omega

end Letters

private theorem left_le (hc : (cayley S).Connected) (g x y : G) :
    len S (g * x) (g * y) ≤ len S x y := by
  classical
  let L : SimpleGraph.Hom (cayley S) (cayley S) :=
    { toFun := fun a => g * a
      map_rel' := by
        intro a b hab
        obtain ⟨hne, s, hs, rfl⟩ := adj_iff.mp hab
        exact adj_iff.mpr ⟨fun he => hne (mul_left_cancel he), s, hs, (mul_assoc _ _ _).symm⟩ }
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  exact (dist_le (p.map L)).trans_eq ((Walk.length_map L p).trans hp)

private theorem from_one (hc : (cayley S).Connected) (x y : G) :
    len S x y = len S 1 (x⁻¹ * y) := by
  apply le_antisymm
  · simpa using left_le hc x 1 (x⁻¹ * y)
  · simpa using left_le hc x⁻¹ x y

-- Read the relative row by multiplying x back on the left.
private theorem same_length (hc : (cayley S).Connected) (h : G → ℤ) (f : G → ℤ → A)
    (hm : ∀ x y, h (x * y) = h x + h y)
    (fm : ∀ x y i, f (x * y) i = f x i * f y (i - h x))
    (inj : ∀ x y, h x = h y → f x = f y → x = y)
    (x y u v : G) (hh : h y - h x = h v - h u)
    (hf : ∀ i, (f x (h x + i))⁻¹ * f y (h x + i) = (f u (h u + i))⁻¹ * f v (h u + i)) :
    len S x y = len S u v := by
  have height (a b : G) : h (a⁻¹ * b) = h b - h a := by
    have he := hm a (a⁻¹ * b)
    rw [mul_inv_cancel_left] at he
    omega
  have row (a b : G) (i : ℤ) :
      f (a⁻¹ * b) i = (f a (h a + i))⁻¹ * f b (h a + i) := by
    apply eq_inv_mul_iff_mul_eq.mpr
    simpa using (fm a (a⁻¹ * b) (h a + i)).symm
  have he : x⁻¹ * y = u⁻¹ * v := by
    apply inj
    · rw [height, height, hh]
    · funext i
      rw [row, row, hf]
  rw [from_one hc x y, from_one hc u v, he]

omit [Group G] in
private theorem radius (T : Finset G) (f : G → ℤ → A) (fin : ∀ x, Conf (f x)) (d : ℕ) :
    ∃ r : ℕ, d ≤ r ∧ ∀ s ∈ T, ∀ i : ℤ, i < -(r : ℤ) ∨ (r : ℤ) < i → f s i = 1 := by
  let U := ⋃ s ∈ (T : Set G), {i | f s i ≠ 1}
  have hu : U.Finite := T.finite_toSet.biUnion fun s _ => fin s
  obtain ⟨b, hb⟩ := (hu.image Int.natAbs).bddAbove
  refine ⟨max d b, le_max_left _ _, ?_⟩
  intro s hs i hi
  by_contra hne
  have hiU : i ∈ U := Set.mem_iUnion₂.mpr ⟨s, hs, hne⟩
  have hle : i.natAbs ≤ b := hb (Set.mem_image_of_mem _ hiU)
  rcases Int.natAbs_eq i with he | he <;> omega

private theorem conf_flip {u : ℤ → A} (hu : Conf u) : Conf (fun i => u (-i)) :=
  Set.Finite.preimage (f := fun i : ℤ => -i) (fun _ _ _ _ he => neg_injective he) hu

private theorem reflect {C : Chart G A} {d r : ℕ} (H : Frame S C d r)
    (back : ∀ x, ∃ y, (cayley S).Adj x y ∧ C.h y = C.h x - d) : Frame S C.flip d r := by
  refine ⟨H.conn, H.pos, H.le, ?_, fun i => H.off (-i), fun x => conf_flip (H.fin x),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [Chart.flip, H.base]
  · intro k u hu
    obtain ⟨hk, hf⟩ := H.read (-k) _ (conf_flip hu)
    simp [Chart.flip, hk, hf]
  · intro x y he hf
    apply H.inj
    · exact neg_injective he
    · funext i
      simpa [Chart.flip] using congrFun hf (-i)
  · intro x y hxy
    obtain ⟨hl, hr, hf⟩ := H.step x y hxy
    simp only [Chart.flip]
    refine ⟨by omega, by omega, fun i hi => hf (-i) (by omega)⟩
  · intro x
    obtain ⟨y, hy, he⟩ := back x
    refine ⟨y, hy, ?_⟩
    simp only [Chart.flip]
    omega
  · intro x y u v he hf
    simp only [Chart.flip] at he hf
    apply H.same x y u v (by omega)
    intro i
    have shift (a : ℤ) : -(-a + -i) = a + i := by omega
    simpa only [shift] using hf (-i)

theorem setup : Dst.SetupLaw := by
  classical
  intro G _ S gen lamps
  obtain ⟨A, z, f, hA, fm, fin, real⟩ := lamps
  let h (x : G) := (z x).toAdd
  let put (k : ℤ) (u : ℤ → A) :=
    if hu : Conf u then (real k u hu).exists.choose else 1
  have read (k : ℤ) (u : ℤ → A) (hu : Conf u) :
      h (put k u) = k ∧ f (put k u) = u := by
    unfold put
    rw [dif_pos hu]
    exact (real k u hu).exists.choose_spec
  have inj (x y : G) (he : h x = h y) (hf : f x = f y) : x = y :=
    (real (h y) (f y) (fin y)).unique ⟨he, hf⟩ ⟨rfl, rfl⟩
  have base : h 1 = 0 := by simp [h]
  have hm (x y : G) : h (x * y) = h x + h y := by simp [h]
  have hi (x : G) : h x⁻¹ = -h x := by simp [h]
  have off (i : ℤ) : f 1 i = 1 := by
    have he : f 1 i = f 1 i * f 1 i := by simpa using fm 1 1 i
    exact mul_left_cancel (show f 1 i * f 1 i = f 1 i * 1 by rw [← he, mul_one])
  obtain ⟨t, ht, hpos, hmax⟩ := jump gen z _ (read 1 1 conf_one).1
  let d := (h t).toNat
  have hd : 0 < d := by
    change 0 < (z t).toAdd.toNat
    omega
  have htval : h t = (d : ℤ) := (Int.toNat_of_nonneg hpos.le).symm
  obtain ⟨r, hdr, hr⟩ := radius (letters S) f fin d
  have hc := connected gen
  have move (s : G) (hs : s ∈ letters S) (hne : h s ≠ 0) (x : G) :
      (cayley S).Adj x (x * s) := by
    refine adj_iff.mpr ⟨?_, s, hs, rfl⟩
    intro he
    have hh := hm x s
    rw [← he] at hh
    omega
  have H : Frame S ⟨h, f, put⟩ d r := by
    refine ⟨hc, hd, hdr, base, off, fin, read, inj, ?_, ?_, same_length hc h f hm fm inj⟩
    · intro x y hxy
      obtain ⟨_, s, hs, rfl⟩ := adj_iff.mp hxy
      have hp : h s ≤ h t := hmax s hs
      have hn : h s⁻¹ ≤ h t := hmax s⁻¹ (inv_letter hs)
      rw [hi] at hn
      change h x - d ≤ h (x * s) ∧ h (x * s) ≤ h x + d ∧
        ∀ i, i < h x - r ∨ h x + r < i → f x i = f (x * s) i
      rw [hm]
      refine ⟨by omega, by omega, ?_⟩
      intro i hi'
      have he := hr s hs (i - h x) (by omega)
      rw [fm, show (z x).toAdd = h x from rfl, he, mul_one]
    · intro x
      exact ⟨x * t, move t ht hpos.ne' x, (hm x t).trans (by rw [htval])⟩
  refine ⟨A, hA, ⟨h, f, put⟩, d, r, H, reflect H ?_⟩
  intro x
  have he : h t⁻¹ = -(d : ℤ) := by rw [hi, htval]
  refine ⟨x * t⁻¹, move _ (inv_letter ht) (by omega) x, ?_⟩
  change h (x * t⁻¹) = h x - d
  rw [hm, he, sub_eq_add_neg]

end Dst.Setup
end

section
namespace Dst.Supply

variable {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A} {d r D : ℕ}

private theorem join (F : Frame S C d r) {x y z : G} {p q : ℕ}
    (h : len S x y ≤ p) (k : len S y z ≤ q) : len S x z ≤ p + q :=
  F.conn.dist_triangle.trans (Nat.add_le_add h k)

private theorem restore (F : Frame S C d r) (x : G) : C.put (C.h x) (C.f x) = x :=
  F.inj _ _ (F.read _ _ (F.fin x)).1 (F.read _ _ (F.fin x)).2

-- Bound the edit and the following unit move together, allowing a trivial edit.
private theorem unitCost [Finite A] (F : Frame S C d r) :
    ∃ D : ℕ, ∀ (j : ℤ) (u v : ℤ → A), Conf u → Conf v → (∀ i, i ≠ j → u i = v i) →
      len S (C.put j u) (C.put (j+1) v) ≤ D := by
  let _ := Fintype.ofFinite A
  let pulse (t : A) (i : ℤ) := if i = 0 then t else 1
  have finite (t : A) : Conf (pulse t) := by
    apply (Set.finite_singleton (0 : ℤ)).subset
    intro i hi
    by_contra h
    exact hi (if_neg (show i ≠ 0 from h))
  let cost (t : A) := len S 1 (C.put 1 (pulse t))
  refine ⟨Finset.univ.sup cost, ?_⟩
  intro j u v hu hv huv
  let t := (u j)⁻¹ * v j
  obtain ⟨hj, fu⟩ := F.read j u hu
  obtain ⟨hk, fv⟩ := F.read (j+1) v hv
  obtain ⟨he, fe⟩ := F.read 1 _ (finite t)
  calc
    _ = cost t := by
      apply F.same
      · rw [hj, hk, F.base, he]
        omega
      intro i
      rw [hj, fu, fv, F.off, F.base, fe, zero_add, inv_one, one_mul]
      by_cases hi : i = 0
      · subst i
        simp [pulse, t]
      · rw [huv _ (by omega)]
        simp [pulse, hi]
    _ ≤ _ := Finset.le_sup (f := cost) (Finset.mem_univ t)

private def Sweep (S : Finset G) (C : Chart G A) (D : ℕ) : Prop :=
  ∀ (a b : ℤ) (u v : ℤ → A), a ≤ b → Conf u → Conf v →
    (∀ i, i < a ∨ b ≤ i → u i = v i) →
    len S (C.put a u) (C.put b v) ≤ D * (b-a).toNat

private theorem sweep [Finite A] (F : Frame S C d r) : ∃ D, Sweep S C D := by
  obtain ⟨D, step⟩ := unitCost F
  refine ⟨D, ?_⟩
  intro a b u v hab hu hv huv
  -- At cursor j the sites strictly below j have their final values.
  let g (j i : ℤ) := if i < j then v i else u i
  have hg (j : ℤ) : Conf (g j) := hv.pick hu (fun i => i < j)
  have walk (n : ℕ) :
      len S (C.put a (g a)) (C.put (a+n) (g (a+n))) ≤ D * n := by
    induction n with
    | zero => simp [len]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, Nat.mul_succ]
      refine join F ih (step _ _ _ (hg _) (hg _) ?_)
      intro i hi
      unfold g
      split <;> split <;> first | rfl | omega
  have ga : g a = u := by
    funext i
    exact ite_eq_right_iff.mpr fun h => (huv i (.inl h)).symm
  have gb : g b = v := by
    funext i
    exact ite_eq_left_iff.mpr fun h => huv i (.inr (le_of_not_gt h))
  have h := walk (b-a).toNat
  rw [show a + ((b-a).toNat : ℤ) = b by omega, ga, gb] at h
  exact h

private theorem shift (H : Sweep S C D) {u : ℤ → A} (hu : Conf u)
    {a b : ℤ} {n : ℕ} (ha : a ≤ b) (hb : b ≤ a + n) :
    len S (C.put a u) (C.put b u) ≤ D * n :=
  (H a b u u ha hu hu (fun _ _ => rfl)).trans (Nat.mul_le_mul_left D (by omega))

private theorem span (F : Frame S C d r) (H : Sweep S C D) : Span S C (3*D) := by
  intro a b x y hax hxb hay hyb hxy
  let n := (b-a).toNat + 1
  have left : len S x (C.put a (C.f x)) ≤ D * n := by
    have h := shift H (F.fin x) (n := n) hax (by unfold n; omega)
    rw [restore F x] at h
    exact SimpleGraph.dist_comm.trans_le h
  have right : len S (C.put (b+1) (C.f y)) y ≤ D * n := by
    have h := shift H (F.fin y) (a := C.h y) (b := b+1) (n := n) (by omega)
      (by unfold n; omega)
    rw [restore F y] at h
    exact SimpleGraph.dist_comm.trans_le h
  have mid := H a (b+1) _ _ (by omega) (F.fin x) (F.fin y) (fun i hi => hxy i (by omega))
  rw [show (b+1-a).toNat = n by unfold n; omega] at mid
  exact (join F left (join F mid right)).trans (by unfold n; rw [Nat.mul_assoc]; omega)

private theorem run (F : Frame S C d r) (a : ℤ) (m : ℕ) :
    ∃ v, C.h v = a + ↑(m*d) ∧
      (∀ i, i < a - r ∨ a + ↑(m*d) + r < i → C.f v i = 1) ∧
      len S (C.put a 1) v ≤ m := by
  induction m with
  | zero =>
    obtain ⟨ha, hf⟩ := F.read a _ conf_one
    exact ⟨C.put a 1, by simpa using ha, fun i _ => by rw [hf]; rfl, by simp [len]⟩
  | succ m ih =>
    obtain ⟨x, hx, blank, dist⟩ := ih
    obtain ⟨y, edge, hy⟩ := F.fast x
    rw [Nat.succ_mul, Nat.cast_add]
    refine ⟨y, by omega, ?_, join F dist (SimpleGraph.dist_eq_one_iff_adj.mpr edge).le⟩
    intro i hi
    rw [← (F.step x y edge).2.2 i (by omega)]
    exact blank i (by omega)

theorem supply : SupplyLaw := by
  intro G A _ _ _ S C d r F
  obtain ⟨D, H⟩ := sweep F
  refine ⟨3*D, 2*(D*r), span F H, ?_⟩
  intro a m
  obtain ⟨v, hv, blank, cost⟩ := run F a m
  let e := a + ↑(m*d) + r
  obtain ⟨he, hf⟩ := F.read e _ (F.fin v)
  refine ⟨C.put e (C.f v), he, ?_, ?_⟩
  · rw [hf]
    exact blank
  have pre := shift H conf_one (a := a-r) (b := a) (n := r) (by omega) (by omega)
  have post := shift H (F.fin v) (a := C.h v) (b := e) (n := r)
    (by unfold e; omega) (by unfold e; omega)
  rw [restore F v] at post
  exact (join F pre (join F cost post)).trans (by omega)

end Dst.Supply
end

section
namespace Dst.Clip

open OMA.S_mo_143135 SimpleGraph

variable {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A}
  {d r B : ℕ} {x y : G} {c e : ℤ}

private theorem low_zero (F : Frame S C d r) (hxy : (cayley S).Adj x y)
    (hc : c ≤ C.h x - r) : len S (lo C c x) (lo C c y) = 0 := by
  obtain ⟨hl, _, hs⟩ := F.step x y hxy
  have hd := F.le
  apply F.conn.dist_eq_zero_iff.mpr
  apply F.inj
  · rw [(F.low c x).1, (F.low c y).1]
    omega
  rw [(F.low c x).2, (F.low c y).2]
  funext i
  split
  · exact hs i (Or.inl (by omega))
  · rfl

private theorem high_zero (F : Frame S C d r) (hxy : (cayley S).Adj x y)
    (he : C.h x + r ≤ e) : len S (hi C e x) (hi C e y) = 0 := by
  obtain ⟨_, hu, hs⟩ := F.step x y hxy
  have hd := F.le
  apply F.conn.dist_eq_zero_iff.mpr
  apply F.inj
  · rw [(F.high e x).1, (F.high e y).1]
    omega
  rw [(F.high e x).2, (F.high e y).2]
  funext i
  split
  · exact hs i (Or.inr (by omega))
  · rfl

-- Beyond the collar the discarded lamps agree, so their right differences are trivial.
private theorem low_one (F : Frame S C d r) (hxy : (cayley S).Adj x y)
    (hc : C.h x + r < c) : len S (lo C c x) (lo C c y) = 1 := by
  obtain ⟨_, hu, hs⟩ := F.step x y hxy
  have hd := F.le
  refine Eq.trans ?_ (dist_eq_one_iff_adj.mpr hxy)
  apply F.cost
  · rw [(F.low c x).1, min_eq_left (by omega)]
  · rw [(F.low c y).1, min_eq_left (by omega)]
  intro i
  simp only [(F.low c x).2, (F.low c y).2]
  split
  · rfl
  · simp [hs i (Or.inr (by omega))]

private theorem high_one (F : Frame S C d r) (hxy : (cayley S).Adj x y)
    (he : e < C.h x - r) : len S (hi C e x) (hi C e y) = 1 := by
  obtain ⟨hl, _, hs⟩ := F.step x y hxy
  have hd := F.le
  refine Eq.trans ?_ (dist_eq_one_iff_adj.mpr hxy)
  apply F.cost
  · rw [(F.high e x).1, max_eq_left (by omega)]
  · rw [(F.high e y).1, max_eq_left (by omega)]
  intro i
  simp only [(F.high e x).2, (F.high e y).2]
  split
  · rfl
  · simp [hs i (Or.inl (by omega))]

private def charge (B r : ℕ) := 2 * (B * (2 * r + 1))

-- Each moving projection fits inside the original step's radius-r interval.
private theorem uniform (F : Frame S C d r) (H : Span S C B)
    (hxy : (cayley S).Adj x y) (c e : ℤ) :
    len S (lo C c x) (lo C c y) + len S (hi C e x) (hi C e y) ≤ charge B r := by
  obtain ⟨hl, hu, hs⟩ := F.step x y hxy
  have hd := F.le
  have width : (C.h x + r - (C.h x - r)).toNat = 2 * r := by omega
  rw [charge, two_mul, ← width]
  apply Nat.add_le_add
  · by_cases hc : c ≤ C.h x - r
    · rw [low_zero F hxy hc]
      exact Nat.zero_le _
    obtain ⟨hx, fx⟩ := F.low c x
    obtain ⟨hy, fy⟩ := F.low c y
    refine H (C.h x - r) (C.h x + r) _ _ (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    simp only [fx, fy, hs i hi]
  · by_cases he : C.h x + r ≤ e
    · rw [high_zero F hxy he]
      exact Nat.zero_le _
    obtain ⟨hx, fx⟩ := F.high e x
    obtain ⟨hy, fy⟩ := F.high e y
    refine H (C.h x - r) (C.h x + r) _ _ (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    simp only [fx, fy, hs i hi]

private theorem edge (F : Frame S C d r) (H : Span S C B)
    (hxy : (cayley S).Adj x y) {a b : ℤ} (hab : a ≤ b) :
    (if a ≤ C.h x ∧ C.h x ≤ b then 1 else 0) +
      len S (lo C (a-r) x) (lo C (a-r) y) + len S (hi C (b+r) x) (hi C (b+r) y) +
      charge B r * (if a ≤ C.h x ∧ C.h x ≤ b then 1 else 0) ≤
    1 + charge B r * (if a - 2*r ≤ C.h x ∧ C.h x ≤ b + 2*r then 1 else 0) := by
  by_cases h : a ≤ C.h x ∧ C.h x ≤ b
  · have hw : a - 2*r ≤ C.h x ∧ C.h x ≤ b + 2*r := by omega
    rw [if_pos h, if_pos hw,
      low_zero F hxy (c := a-r) (by omega), high_zero F hxy (e := b+r) (by omega)]
  rw [if_neg h, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  split
  · rw [Nat.mul_one]
    exact (uniform F H hxy _ _).trans (Nat.le_add_left _ _)
  · rw [Nat.mul_zero, Nat.add_zero]
    by_cases hl : C.h x < a - 2*r
    · rw [low_one F hxy (c := a-r) (by omega), high_zero F hxy (e := b+r) (by omega)]
    · rw [low_zero F hxy (c := a-r) (by omega), high_one F hxy (e := b+r) (by omega)]

private theorem segment (F : Frame S C d r) (H : Span S C B)
    {p : ℕ → G} {m : ℕ} (hp : Geo S p m) {a b : ℤ} (hab : a ≤ b)
    {u v : ℕ} (huv : u ≤ v) (hvm : v ≤ m) :
    hits C p u v a b +
      len S (lo C (a-r) (p u)) (lo C (a-r) (p v)) +
      len S (hi C (b+r) (p u)) (hi C (b+r) (p v)) +
      charge B r * hits C p u v a b ≤
    v - u + charge B r * hits C p u v (a - 2*r) (b + 2*r) := by
  unfold hits
  induction v, huv using Nat.le_induction with
  | base => simp [ticks, len]
  | succ v huv ih =>
    have prev := ih (by omega)
    have last := edge F H (hp.1 v hvm) hab
    have tri (q : G → G) : len S (q (p u)) (q (p (v+1))) ≤
        len S (q (p u)) (q (p v)) + len S (q (p v)) (q (p (v+1))) :=
      F.conn.dist_triangle
    have tl := tri (lo C (a-r))
    have th := tri (hi C (b+r))
    rw [ticks_succ _ huv, ticks_succ _ huv, Nat.mul_add, Nat.mul_add]
    omega

theorem clip : Dst.ClipLaw := by
  intro G A _ _ S C d r B F H
  refine ⟨charge B r, ?_⟩
  intro p m hp u t v hut htv hvm a b hab
  have left := segment F H hp hab hut (htv.trans hvm)
  have right := segment F H hp hab htv hvm
  have mono : hits C p u v a b ≤ hits C p u v (a - 2*r) (b + 2*r) :=
    ticks_mono le_rfl le_rfl (by intro i _ _ h; omega)
  have hmul := Nat.mul_le_mul_left (charge B r) mono
  unfold hits at left right hmul ⊢
  unfold bill
  rw [Nat.mul_sub]
  rw [ticks_add _ hut htv, ticks_add _ hut htv, Nat.mul_add, Nat.mul_add] at hmul ⊢
  omega

end Dst.Clip
end

section
namespace Dst.Glue

variable {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A}
  {d r B M : ℕ} {c e : ℤ} {w : G}

-- Both cut sites belong to the middle row.
private def mix (C : Chart G A) (c e k : ℤ) (l m t : G) : G :=
  C.put k (fun i => if i < c then C.f l i else if e < i then C.f t i else C.f m i)

private theorem readMix (H : Frame S C d r) (c e k : ℤ) (l m t : G) :
    C.h (mix C c e k l m t) = k ∧
    C.f (mix C c e k l m t) =
      fun i => if i < c then C.f l i else if e < i then C.f t i else C.f m i :=
  H.read _ _ ((H.fin l).pick ((H.fin t).pick (H.fin m) (fun i => e < i)) (fun i => i < c))

private theorem matched (H : Frame S C d r) (y m : G)
    (hm : ∀ i, c ≤ i → i ≤ e → C.f y i = C.f m i) :
    mix C c e (C.h y) y m y = y := by
  apply H.inj _ _ (readMix H _ _ _ _ _ _).1
  rw [(readMix H c e (C.h y) y m y).2]
  funext i
  split
  · rfl
  split
  · rfl
  · exact (hm i (by omega) (by omega)).symm

-- Each change has the same right differences as its reference pair.
private theorem leftCost (H : Frame S C d r) (c e : ℤ) (x y m t : G) :
    len S (mix C c e (min (C.h x) c) x m t) (mix C c e (min (C.h y) c) y m t) =
      len S (lo C c x) (lo C c y) := by
  apply H.cost ((readMix H _ _ _ _ _ _).1.trans (H.low c x).1.symm)
    ((readMix H _ _ _ _ _ _).1.trans (H.low c y).1.symm)
  intro i
  rw [(readMix H c e _ x m t).2, (readMix H c e _ y m t).2, (H.low c x).2, (H.low c y).2]
  by_cases hi : i < c
  · simp [hi]
  · simp only [if_neg hi, inv_mul_cancel]

private theorem rightCost (H : Frame S C d r) (hce : c ≤ e) (x y l m : G) :
    len S (mix C c e (max (C.h x) e) l m x) (mix C c e (max (C.h y) e) l m y) =
      len S (hi C e x) (hi C e y) := by
  apply H.cost ((readMix H _ _ _ _ _ _).1.trans (H.high e x).1.symm)
    ((readMix H _ _ _ _ _ _).1.trans (H.high e y).1.symm)
  intro i
  rw [(readMix H c e _ l m x).2, (readMix H c e _ l m y).2, (H.high e x).2, (H.high e y).2]
  by_cases hi : e < i
  · simp [hi, not_lt.mpr (hce.trans hi.le)]
  · simp only [if_neg hi, inv_mul_cancel]

private theorem bridge (H : Frame S C d r) (hw : Link S C c e w M) (l t : G) :
    len S (mix C c e c l 1 t) (mix C c e e l w t) ≤ M := by
  refine le_trans (le_of_eq ?_) hw.2.2
  have blank := H.read c _ conf_one
  apply H.cost ((readMix H _ _ _ _ _ _).1.trans blank.1.symm)
    ((readMix H _ _ _ _ _ _).1.trans hw.1.symm)
  intro i
  rw [(readMix H c e c l 1 t).2, (readMix H c e e l w t).2, blank.2]
  by_cases hl : i < c
  · simp [hl, hw.2.1 i (.inl hl)]
  by_cases hr : e < i
  · simp [hl, hr, hw.2.1 i (.inr hr)]
  · simp [hl, hr, H.off]

private theorem inside (H : Frame S C d r) (hs : Span S C B) (l x y t : G)
    {a b : ℤ} (ha : c ≤ a) (ha' : a ≤ e) (hb : c ≤ b) (hb' : b ≤ e) :
    len S (mix C c e a l x t) (mix C c e b l y t) ≤ B * ((e-c).toNat + 1) := by
  have h₁ := readMix H c e a l x t
  have h₂ := readMix H c e b l y t
  apply hs c e _ _ (by rw [h₁.1]; exact ha) (by rw [h₁.1]; exact ha')
    (by rw [h₂.1]; exact hb) (by rw [h₂.1]; exact hb')
  intro i hi
  rw [h₁.2, h₂.2]
  rcases hi with hi | hi <;> simp [hi]

private theorem tri (H : Frame S C d r) (x y z : G) :
    len S x z ≤ len S x y + len S y z :=
  H.conn.dist_triangle

private theorem five (H : Frame S C d r) (x a b u v y : G) :
    len S x y ≤ len S x a + len S a b + len S b u + len S u v + len S v y := by
  have := tri H x a b
  have := tri H x b u
  have := tri H x u v
  have := tri H x v y
  omega

private theorem shortJoin (H : Frame S C d r) (hs : Span S C B) : ShortJoin S C (3*B) := by
  intro c e x y hcx hxe hcy hye
  have hce := hcx.trans hxe
  have start := inside H hs x x x x hcx hxe (le_refl c) hce
  have left := leftCost H c e x y x x
  have mid := inside H hs y x y x (le_refl c) hce hce (le_refl e)
  have right := rightCost H hce x y y y
  have finish := inside H hs y y y y hce (le_refl e) hcy hye
  rw [matched H x x (fun _ _ _ => rfl)] at start
  rw [matched H y y (fun _ _ _ => rfl)] at finish
  rw [min_eq_right hcx, min_eq_right hcy] at left
  rw [max_eq_right hxe, max_eq_right hye] at right
  have route := five H x (mix C c e c x x x) (mix C c e c y x x)
    (mix C c e e y y x) (mix C c e e y y y) y
  unfold bill
  rw [Nat.mul_assoc 3]
  omega

private theorem fastJoin (H : Frame S C d r) : FastJoin S C := by
  intro c e w M hw z y hc hcz hze hy
  have hce := hcz.trans hze
  have h₀ : C.h 1 ≤ c := H.base.trans_le hc
  have first (x : G) (hx : c ≤ C.h x) :
      len S 1 (mix C c e c x 1 1) = len S (lo C c 1) (lo C c x) := by
    have h := leftCost H c e 1 x 1 1
    rw [min_eq_left h₀, min_eq_right hx, matched H 1 1 (fun _ _ _ => rfl)] at h
    exact h
  have high := tri H (hi C e 1) (hi C e z) (hi C e y)
  unfold bill
  rcases hy with ⟨hey, hm⟩ | ⟨hyc, hm⟩
  · -- Cross once, leaving the prescribed middle in place.
    have left := first y (hce.trans hey)
    have low := tri H (lo C c 1) (lo C c z) (lo C c y)
    have mid := bridge H hw y 1
    have right := rightCost H hce 1 y y w
    rw [max_eq_right (h₀.trans hce), max_eq_left hey, matched H y w hm] at right
    have := tri H 1 (mix C c e c y 1 1) y
    have := tri H (mix C c e c y 1 1) (mix C c e e y w 1) y
    omega
  · -- Return over the same bridge after changing the right row.
    have left := first z hcz
    have out := bridge H hw z 1
    have right := rightCost H hce 1 y z w
    rw [max_eq_right (h₀.trans hce), max_eq_right (hyc.trans hce)] at right
    have back : len S (mix C c e e z w y) (mix C c e c z 1 y) ≤ M := by
      rw [len, SimpleGraph.dist_comm]
      exact bridge H hw z y
    have finish := leftCost H c e z y 1 y
    have hy : mix C c e (C.h y) y 1 y = y :=
      matched H y 1 (fun i hl hr => (hm i hl hr).trans (H.off i).symm)
    rw [min_eq_right hcz, min_eq_left hyc, hy] at finish
    have route := five H 1 (mix C c e c z 1 1) (mix C c e e z w 1)
      (mix C c e e z w y) (mix C c e c z 1 y) y
    omega

theorem glue : Dst.GlueLaw := by
  intro G A _ _ S C d r B H hs
  exact ⟨⟨3*B, shortJoin H hs⟩, fastJoin H⟩

end Dst.Glue
end

section
namespace Dst.Visit

variable {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A}
  {d r K L V : ℕ} {p : ℕ → G} {m : ℕ}

-- Keep exactly the starts from the first hit through the last hit.
private theorem window {P : ℕ → Prop} (h : ticks 0 m P ≠ 0) :
    ∃ u j, u ≤ j ∧ j < m ∧ P u ∧ P j ∧ ticks 0 m P = ticks u (j+1) P := by
  classical
  let T := (Finset.Ico 0 m).filter P
  have ht : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  let u := T.min' ht
  let j := T.max' ht
  have hu : u ∈ T := T.min'_mem ht
  have hj : j ∈ T := T.max'_mem ht
  have hjm := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
  refine ⟨u, j, T.min'_le _ hj, hjm, (Finset.mem_filter.mp hu).2,
    (Finset.mem_filter.mp hj).2, ?_⟩
  change T.card = ((Finset.Ico u (j+1)).filter P).card
  apply congrArg Finset.card
  ext i
  constructor
  · intro hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨T.min'_le _ hi, Nat.lt_succ_of_le (T.le_max' _ hi)⟩, (Finset.mem_filter.mp hi).2⟩
  · intro hi
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.zero_le _, lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hjm⟩, hp⟩

private theorem recurrence (F : Frame S C d r) (clip : Clipped S C r K)
    (join : ShortJoin S C L) (geo : Geo S p m) (a b : ℤ) (hab : a ≤ b) :
    hits C p 0 m a b ≤ L * ((b-a).toNat + 1 + 2*r) +
      K * (hits C p 0 m (a - 2*r) (b + 2*r) - hits C p 0 m a b) := by
  by_cases hn : hits C p 0 m a b = 0
  · exact hn.le.trans (Nat.zero_le _)
  obtain ⟨u, j, huj, hjm, ⟨hua, hub⟩, ⟨hja, hjb⟩, heq⟩ := window hn
  change hits C p 0 m a b = hits C p u (j+1) a b at heq
  have huv := Nat.le_succ_of_le huj
  have hvm : j+1 ≤ m := hjm
  obtain ⟨hl, hr, _⟩ := F.step _ _ (geo.1 j hjm)
  have hdr := F.le
  have hj := join (a-r) (b+r) (p u) (p (j+1))
    (by omega) (by omega) (by omega) (by omega)
  have hsize : (b + r - (a - r)).toNat + 1 = (b-a).toNat + 1 + 2*r := by omega
  rw [geo.2 u (j+1) huv hvm, hsize] at hj
  have hc := clip p m geo u u (j+1) le_rfl huv hvm a b hab
  rw [← heq] at hc
  have hle : hits C p u (j+1) (a - 2*r) (b + 2*r) ≤
      hits C p 0 m (a - 2*r) (b + 2*r) :=
    ticks_mono (Nat.zero_le u) hvm (fun _ _ _ h => h)
  have hk := Nat.mul_le_mul_left K (Nat.sub_le_sub_right hle (hits C p 0 m a b))
  omega

-- A violation persists under expansion and strictly increases the count.
private theorem visits_bound (F : Frame S C d r) (clip : Clipped S C r K)
    (join : ShortJoin S C L) : ∃ V, Visits S C V := by
  let P := L + 1
  let D := L * (2*r) + K * (P * (4*r))
  refine ⟨P+D, ?_⟩
  intro p m geo a b hab
  suffices h : hits C p 0 m a b ≤ P * ((b-a).toNat + 1) + D by
    rw [Nat.add_mul]
    exact h.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right D (Nat.succ_pos _)) _)
  let N := hits C p 0 m
  apply le_of_not_gt
  intro bad
  have grow (j : ℕ) : ∃ x y : ℤ, x ≤ y ∧ j ≤ N x y ∧
      P * ((y-x).toNat + 1) + D < N x y := by
    induction j with
    | zero => exact ⟨a, b, hab, Nat.zero_le _, bad⟩
    | succ j ih =>
      obtain ⟨x, y, hxy, hj, hbad⟩ := ih
      have hrec := recurrence F clip join geo x y hxy
      rw [Nat.mul_add L _ (2*r)] at hrec
      have more : P * (4*r) < N (x - 2*r) (y + 2*r) - N x y := by
        apply lt_of_not_ge
        intro hle
        have hk := Nat.mul_le_mul_left K hle
        have hp := Nat.mul_le_mul_right ((y-x).toNat + 1) (show L ≤ P from Nat.le_succ _)
        unfold D at hbad
        unfold N at hbad hk
        omega
      have size : (y + 2*r - (x - 2*r)).toNat + 1 = (y-x).toNat + 1 + 4*r := by omega
      refine ⟨x - 2*r, y + 2*r, by omega, by omega, ?_⟩
      rw [size, Nat.mul_add P _ (4*r)]
      omega
  obtain ⟨x, y, _, hj, _⟩ := grow (m+1)
  have bound (Q : ℕ → Prop) : ticks 0 m Q ≤ m := by
    classical
    exact (Finset.card_filter_le (Finset.Ico 0 m) Q).trans (by simp)
  exact Nat.not_succ_le_self m (hj.trans (bound (fun i => x ≤ C.h (p i) ∧ C.h (p i) ≤ y)))

omit [Group G] [Group A] in
private theorem split_hits (C : Chart G A) (p : ℕ → G) (m : ℕ) (a b c : ℤ) :
    hits C p 0 m a c ≤ hits C p 0 m a b + hits C p 0 m (b+1) c := by
  unfold hits
  apply ticks_union
  intro i _ _ hi
  omega

private theorem clean_bound (hr : 0 < r) (clip : Clipped S C r K) (vis : Visits S C V) :
    Clean S C r (K * (2 * (V * (2*r)))) := by
  intro p m geo t ht a b hab
  have left := vis p m geo (a - 2*r) (a-1) (by omega)
  have right := vis p m geo (b+1) (b + 2*r) (by omega)
  rw [show (a-1 - (a - 2*r)).toNat + 1 = 2*r by omega] at left
  rw [show (b + 2*r - (b+1)).toNat + 1 = 2*r by omega] at right
  have h₁ := split_hits C p m (a - 2*r) (a-1) b
  rw [sub_add_cancel] at h₁
  have h₂ := split_hits C p m (a - 2*r) b (b + 2*r)
  have extra : hits C p 0 m (a - 2*r) (b + 2*r) - hits C p 0 m a b ≤
      2 * (V * (2*r)) := by omega
  have hc := clip p m geo 0 t m (Nat.zero_le _) ht le_rfl a b hab
  rw [Nat.sub_zero] at hc
  exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K extra) _)

theorem visit : Dst.VisitLaw := by
  intro G A _ _ S C d r K L F clip join
  obtain ⟨V, vis⟩ := visits_bound F clip join
  exact ⟨V, _, vis, clean_bound (F.pos.trans_le F.le) clip vis⟩

end Dst.Visit
end

section
namespace Dst.Pass

-- Leave a jump at each end so that starts outside [a,b] contribute nothing.
private def capped (a b : ℤ) (d : ℕ) (x : ℤ) : ℤ :=
  min (b - d) (max (a + d) x)

private theorem capped_step (a b x y : ℤ) (d : ℕ) (hl : x - d ≤ y) (hr : y ≤ x + d) :
    let cost := (if a ≤ x ∧ x ≤ b then 1 else 0 : ℕ) * d
    capped a b d y - capped a b d x ≤ (cost : ℤ) ∧
    capped a b d x - capped a b d y ≤ (cost : ℤ) := by
  by_cases h : a ≤ x ∧ x ≤ b <;> simp [h, capped] <;> omega

variable {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A}
  {d r m : ℕ} {p : ℕ → G}

private theorem capped_path (fr : Frame S C d r) (geo : Geo S p m)
    (a b : ℤ) {u v : ℕ} (huv : u ≤ v) (hvm : v ≤ m) :
    let F := fun i => capped a b d (C.h (p i))
    F v - F u ≤ (↑(hits C p u v a b * d) : ℤ) ∧
    F u - F v ≤ (↑(hits C p u v a b * d) : ℤ) := by
  dsimp only [hits]
  induction v, huv using Nat.le_induction with
  | base => simp [ticks]
  | succ v huv ih =>
    have prev := ih (Nat.le_of_succ_le hvm)
    obtain ⟨hl, hr, _⟩ := fr.step _ _ (geo.1 v hvm)
    have step := capped_step a b _ _ d hl hr
    rw [ticks_succ _ huv, Nat.add_mul]
    omega

private theorem crossing (fr : Frame S C d r) (geo : Geo S p m)
    {M : ℕ} (hM : 2 ≤ M) {a b : ℤ} (hb : b = a + ↑(M*d))
    {u v : ℕ} (huv : u ≤ v) (hvm : v ≤ m)
    (ends : (C.h (p u) ≤ a ∧ b ≤ C.h (p v)) ∨ (C.h (p v) ≤ a ∧ b ≤ C.h (p u))) :
    M ≤ hits C p u v a b + 2 := by
  have width := Nat.mul_le_mul_right d hM
  have bound := capped_path fr geo a b huv hvm
  dsimp only [capped] at bound
  apply Nat.le_of_mul_le_mul_right _ fr.pos
  rw [Nat.add_mul]
  omega

private theorem three_crossings (fr : Frame S C d r) (geo : Geo S p m)
    {M : ℕ} (hM : 2 ≤ M) {a b : ℤ} (hb : b = a + ↑(M*d))
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkm : k ≤ m)
    (h₀ : C.h (p 0) ≤ a) (hi : b ≤ C.h (p i))
    (hj : C.h (p j) ≤ a) (hk : b ≤ C.h (p k)) :
    3*M ≤ hits C p 0 m a b + 6 := by
  have h₁ := crossing fr geo hM hb (Nat.zero_le i) (hij.trans (hjk.trans hkm)) (.inl ⟨h₀, hi⟩)
  have h₂ := crossing fr geo hM hb hij (hjk.trans hkm) (.inr ⟨hj, hi⟩)
  have h₃ := crossing fr geo hM hb hjk hkm (.inl ⟨hj, hk⟩)
  unfold hits at h₁ h₂ h₃ ⊢
  rw [ticks_add _ (Nat.zero_le k) hkm, ticks_add _ (Nat.zero_le j) hjk,
    ticks_add _ (Nat.zero_le i) hij]
  omega

private theorem enter (fr : Frame S C d r) (geo : Geo S p m)
    {c e : ℤ} (h₀ : C.h (p 0) < c) (wide : c + d ≤ e)
    {i : ℕ} (him : i ≤ m) (hi : c ≤ C.h (p i)) :
    ∃ t ≤ i, c ≤ C.h (p t) ∧ C.h (p t) ≤ e := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : c ≤ C.h (p i)
    · obtain ⟨t, ht, inside⟩ := ih (Nat.le_of_succ_le him) h
      exact ⟨t, Nat.le_succ_of_le ht, inside⟩
    · have step := (fr.step _ _ (geo.1 i him)).2.1
      exact ⟨i+1, le_rfl, hi, by omega⟩

theorem passage : Dst.PassLaw := by
  intro G A _ _ S C d r H J fr clean fast supply
  let M := H + 2*J + 7
  let w := M*d + 2*r
  have hM : 2 ≤ M := by unfold M; omega
  have links (c : ℤ) : ∃ z, Link S C c (c + w) z (M + J) := by
    have h := supply (c + r) M
    rw [add_sub_cancel_right, show c + ↑r + ↑(M*d) + ↑r = c + ↑w by unfold w; omega] at h
    exact h
  choose Z hZ using links
  refine ⟨w, fun k c i => if k ≤ c then 1 else C.f (Z c) i, ?_⟩
  intro p m geo start c hc side hm i j k hij hjk hkm hi hk
  by_contra hj
  let a := c + ↑r
  let b := a + ↑(M*d)
  have h₀ : C.h (p 0) < c := by rw [start, fr.base]; exact hc
  have left : a - ↑r = c := add_sub_cancel_right _ _
  have right : b + ↑r = c + ↑w := by unfold b a w; omega
  have ab : a ≤ b := by unfold b; omega
  have lower := three_crossings fr geo hM (a := a) (b := b) rfl hij hjk hkm
    (by omega) (by omega) (by omega) (by omega)
  -- Break both bills at the same visit to the cut interval.
  have wide : c + ↑d ≤ c + ↑w := by have := fr.le; unfold w; omega
  obtain ⟨t, ht, tl, tr⟩ := enter fr geo h₀ wide (hij.trans (hjk.trans hkm)) (by omega)
  have upper := clean p m geo t (ht.trans (hij.trans (hjk.trans hkm))) a b ab
  rw [left, right, start] at upper
  have join := fast c (c + w) (Z c) (M + J) (hZ c) (p t) (p m) hc.le tl tr
  have dist := geo.2 0 m (Nat.zero_le _) le_rfl
  rw [start, Nat.sub_zero] at dist
  rw [dist] at join
  have cost : m ≤ bill S C c (c + w) 1 (p t) (p m) + 2*(M + J) := by
    apply join
    by_cases h : C.h (p m) ≤ c
    · right
      exact ⟨h, fun l hl hr => by simpa [h] using hm l hl hr⟩
    · left
      exact ⟨side.resolve_left h, fun l hl hr => by simpa [h] using hm l hl hr⟩
  unfold M at lower cost
  omega

end Dst.Pass
end

section
namespace Dst.Rare

private theorem slots (r w l n : ℕ) (hn : r + l * (w+1) < n) :
    ∃ c : Fin l → ℤ,
      (∀ j, (n : ℤ) - ↑(r + l * (w+1)) ≤ c j ∧ 0 ≤ c j ∧ c j + w ≤ (n : ℤ) - r) ∧
      ∀ j j', j < j' → c j + w < c j' := by
  let a : ℤ := (n : ℤ) - ↑(r + l * (w+1))
  have gap (i j : ℕ) (h : i < j) : a + ↑(i * (w+1)) + w < a + ↑(j * (w+1)) := by
    have hm := Nat.mul_le_mul_right (w+1) (show i+1 ≤ j from h)
    rw [Nat.succ_mul] at hm
    omega
  refine ⟨fun j => a + ↑(j.val * (w+1)), ?_, fun j j' h => gap j.val j'.val h⟩
  intro j
  have ha : 0 ≤ a := sub_nonneg.mpr (Int.ofNat_le.mpr hn.le)
  have hj : a ≤ a + ↑(j.val * (w+1)) := le_add_of_nonneg_right (Int.natCast_nonneg _)
  refine ⟨hj, ha.trans hj, (gap j.val l j.isLt).le.trans ?_⟩
  unfold a
  rw [Nat.cast_add, ← sub_sub, sub_add_cancel]

variable {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A}
    {d r n w l : ℕ} {k : ℤ} {U D : Finset G}

private theorem overwrite (h : Frame S C d r) (hu : Slice C n k U)
    {x : G} (hx : x ∈ U) {c : ℤ} (hc : 0 ≤ c) (he : c + w ≤ (n : ℤ) - r)
    (q : ℤ → A) :
    ∃ y : ↥U, C.f y = fun i => if c ≤ i ∧ i ≤ c + w then q i else C.f x i := by
  let f := fun i => if c ≤ i ∧ i ≤ c + w then q i else C.f x i
  have off (i : ℤ) (hi : i < -(n : ℤ) ∨ (n : ℤ) < i) : f i = 1 := by
    exact (if_neg (by omega : ¬ (c ≤ i ∧ i ≤ c + w))).trans (((hu x).mp hx).2 i hi)
  have hf : Conf f := by
    apply (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset
    intro i hi
    change f i ≠ 1 at hi
    exact Set.mem_Icc.mpr (by by_contra hin; exact hi (off i (by omega)))
  obtain ⟨hk, hr⟩ := h.read k f hf
  have hy : C.put k f ∈ U := (hu _).mpr ⟨hk, by rw [LampsIn, hr]; exact off⟩
  exact ⟨⟨_, hy⟩, hr⟩

private theorem count [Fintype A] (h : Frame S C d r) (hu : Slice C n k U)
    (P : ℤ → ℤ → ℤ → A) (c : Fin l → ℤ)
    (bounds : ∀ j, 0 ≤ c j ∧ c j + w ≤ (n : ℤ) - r)
    (gap : ∀ j j', j < j' → c j + w < c j')
    (sub : D ⊆ U) (miss : ∀ x ∈ D, ∀ j, ¬ MatchAt C w P x (c j)) :
    l * D.card ≤ U.card * Fintype.card (Fin (w+1) → A) := by
  choose y hy using fun (j : Fin l) (x : ↥D) =>
    overwrite h hu (sub x.property) (bounds j).1 (bounds j).2 (P k (c j))
  let save (j : Fin l) (x : ↥D) (t : Fin (w+1)) := C.f x (c j + t.val)
  let encode : Fin l × ↥D → ↥U × (Fin (w+1) → A) :=
    fun p => (y p.1 p.2, save p.1 p.2)
  have inj : Function.Injective encode := by
    rintro ⟨j, x⟩ ⟨j', x'⟩ heq
    change (y j x, save j x) = (y j' x', save j' x') at heq
    obtain ⟨ey, es⟩ := Prod.mk.inj heq
    have ef := congrArg (fun z : ↥U => C.f z) ey
    change C.f (y j x) = C.f (y j' x') at ef
    rw [hy, hy] at ef
    have height (z : ↥D) : C.h z = k := ((hu _).mp (sub z.property)).1
    -- A different slot would leave the new match intact in the other input.
    have ej : j = j' := by
      by_contra hj
      apply miss x' x'.property j
      intro i hi hi'
      have out : ¬ (c j' ≤ i ∧ i ≤ c j' + w) := by
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := gap j j' hlt
          omega
        · have := gap j' j hgt
          omega
      rw [height x']
      simpa only [if_pos (And.intro hi hi'), if_neg out] using (congrFun ef i).symm
    subst j'
    refine Prod.ext rfl (Subtype.ext (h.inj _ _ ((height x).trans (height x').symm) ?_))
    funext i
    by_cases hi : c j ≤ i ∧ i ≤ c j + w
    · -- Recover the overwritten lamp from the saved block.
      let t : Fin (w+1) := ⟨(i - c j).toNat, by omega⟩
      have ht : c j + t.val = i := by dsimp [t]; omega
      have eq : C.f x (c j + t.val) = C.f x' (c j + t.val) := congrFun es t
      rwa [ht] at eq
    · simpa only [if_neg hi] using congrFun ef i
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective encode inj

theorem rare : RareLaw := by
  classical
  intro G A _ _ _ S C d r h w P T
  let _ := Fintype.ofFinite A
  let b := Fintype.card (Fin (w+1) → A)
  let l := T * b
  refine ⟨r + l * (w+1), ?_⟩
  intro n hn k U hu
  obtain ⟨c, bounds, gap⟩ := slots r w l n hn
  let D := U.filter fun x => ∀ j, ¬ MatchAt C w P x (c j)
  have sub : D ⊆ U := Finset.filter_subset _ _
  refine ⟨D, sub, ?_, ?_⟩
  · have hc : l * D.card ≤ U.card * b :=
      count h hu P c (fun j => (bounds j).2) gap sub (fun _ hx => (Finset.mem_filter.mp hx).2)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b from Fintype.card_pos)
    rw [Nat.mul_right_comm]
    exact hc
  · intro x hx hbad
    by_contra hnone
    apply hbad
    refine Finset.mem_filter.mpr ⟨hx, fun j hm => ?_⟩
    exact hnone ⟨c j, (bounds j).1, (bounds j).2.2, hm⟩

end Dst.Rare
end

section
namespace Dst.Escape

variable {G A : Type} [Group G] [Group A] {S : Finset G} {C : Chart G A}
  {d r H w n m : ℕ} {P : ℤ → ℤ → ℤ → A} {p : ℕ → G}

private theorem changed {α : Type} (f : ℕ → α) {s t : ℕ} (hst : s ≤ t)
    (hne : f s ≠ f t) : ∃ u, s ≤ u ∧ u < t ∧ f u ≠ f (u+1) := by
  induction t, hst using Nat.le_induction with
  | base => exact (hne rfl).elim
  | succ t hst ih =>
    by_cases h : f t = f (t+1)
    · obtain ⟨u, hs, hu, hf⟩ := ih (fun e => hne (e.trans h))
      exact ⟨u, hs, Nat.lt_succ_of_lt hu, hf⟩
    · exact ⟨t, hst, Nat.lt_succ_self t, h⟩

private theorem over_height (F : Frame S C d r) (bar : Barrier S C w P)
    (geo : Geo S p m) (root : p 0 = 1) (lamps : LampsIn C n (p m))
    {c : ℤ} (hc : 0 < c) (hw : c + w ≤ (n : ℤ) - r)
    (side : C.h (p m) ≤ c ∨ c + w ≤ C.h (p m)) (matchAt : MatchAt C w P (p m) c)
    {j : ℕ} (hj : j < m) (ho : outsideBox C n (p j)) : c ≤ C.h (p j) := by
  rcases ho with h | ⟨i, hi, hne⟩
  · omega
  -- Changes to the exterior lamp bracket j. The second can start at j.
  have first : C.f (p 0) i = 1 := by rw [root, F.off]
  have last := lamps i (.inr hi)
  obtain ⟨u, _, hu, hfu⟩ := changed (fun t => C.f (p t) i) (Nat.zero_le j)
    (fun e => hne (e.symm.trans first))
  obtain ⟨v, hv, hvm, hfv⟩ := changed (fun t => C.f (p t) i) hj.le
    (fun e => hne (e.trans last))
  have high (t : ℕ) (ht : t < m) (hf : C.f (p t) i ≠ C.f (p (t+1)) i) :
      c + w < C.h (p t) := by
    by_contra h
    exact hf ((F.step _ _ (geo.1 t ht)).2.2 i (.inr (by omega)))
  exact bar p m geo root c hc side matchAt u j v hu.le hv hvm.le
    (high u (hu.trans hj) hfu) (high v hvm hfv)

private theorem low_eq (F : Frame S C d r) {x : G} (hx : C.h x ≤ n)
    (lamps : LampsIn C n x) : lo C ((n : ℤ) + 1) x = x := by
  obtain ⟨hh, hf⟩ := F.low ((n : ℤ) + 1) x
  apply F.inj
  · exact hh.trans (min_eq_left (by omega))
  · rw [hf]
    funext i
    split
    · rfl
    · exact (lamps i (.inr (by omega))).symm

-- Cutting at n+1 preserves both endpoints, so the low distance alone costs m.
private theorem far_hits (F : Frame S C d r) (clean : Clean S C r H)
    (geo : Geo S p m) (root : p 0 = 1) (hend : C.h (p m) ≤ n)
    (lamps : LampsIn C n (p m)) {b : ℤ} (hb : (n : ℤ) + r + 1 ≤ b) :
    hits C p 0 m ((n : ℤ) + r + 1) b ≤ H := by
  have h0 : C.h (p 0) ≤ (n : ℤ) := by rw [root, F.base]; omega
  have l0 : LampsIn C n (p 0) := by rw [root]; exact fun i _ => F.off i
  have h := clean p m geo 0 (Nat.zero_le m) _ b hb
  unfold bill at h
  rw [show (n : ℤ) + r + 1 - r = n + 1 by omega, low_eq F h0 l0,
    low_eq F hend lamps, geo.2 0 m (Nat.zero_le m) le_rfl] at h
  omega

theorem escape : Dst.EscapeLaw := by
  intro G A _ _ S C d r V H w P F visits clean bar often T
  obtain ⟨W, hW⟩ := often T
  refine ⟨W + r + 1, V * (W + r + 1) + H, ?_⟩
  intro n hn k hk U slice
  obtain ⟨D, sub, small, good⟩ := hW n (by omega) k U slice
  refine ⟨D, sub, small, ?_⟩
  intro p m geo root hm hd
  obtain ⟨c, hc, hw, hmatch⟩ := good (p m) hm hd
  obtain ⟨hk', lamps⟩ := (slice (p m)).mp hm
  obtain ⟨_, hkmax, hside⟩ := hk
  have side : C.h (p m) ≤ c ∨ c + w ≤ C.h (p m) := by omega
  obtain ⟨t, _, hmax⟩ := Finset.exists_max_image (Finset.range (m+1))
    (fun i => C.h (p i)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let b := max ((n : ℤ) + r + 1) (C.h (p t))
  calc
    ticks 0 m (fun i => outsideBox C n (p i)) ≤
        hits C p 0 m ((n : ℤ) - W) (n + r) + hits C p 0 m ((n : ℤ) + r + 1) b := by
      apply ticks_union
      intro j _ hj ho
      have h := over_height F bar geo root lamps (by omega) hw side hmatch hj ho
      rcases le_or_gt (C.h (p j)) ((n : ℤ) + r) with hj' | hj'
      · exact Or.inl ⟨hc.trans h, hj'⟩
      · exact Or.inr ⟨by omega, le_max_of_le_right
          (hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)))⟩
    _ ≤ V * (W + r + 1) + H := by
      apply Nat.add_le_add
      · have h := visits p m geo ((n : ℤ) - W) (n + r) (by omega)
        rwa [show ((n : ℤ) + r - (n - W)).toNat = W + r by omega] at h
      · exact far_hits F clean geo root (by omega) lamps (le_max_left _ _)

end Dst.Escape
end

section
namespace Dst.Box

open OMA.S_mo_143135

variable {G A : Type} [Group A] {S : Finset G} {C : Chart G A} {d r n : ℕ}

-- Restriction to the interval determines a row, independently of the cursor.
private theorem finite_rows [Finite A] (n : ℕ) :
    {u : ℤ → A | ∀ i, i < -(n : ℤ) ∨ (n : ℤ) < i → u i = 1}.Finite := by
  let res (u : ℤ → A) (i : Set.Icc (-(n : ℤ)) (n : ℤ)) := u i
  refine Set.Finite.of_injOn (f := res) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro u hu v hv huv
  funext i
  by_cases hi : -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ)
  · exact congrFun huv ⟨i, hi⟩
  · exact (hu i (by omega)).trans (hv i (by omega)).symm

private theorem slices [Group G] [Finite A] (h : Frame S C d r) (n : ℕ) :
    ∃ (V : ℤ → Finset G) (L : ℕ), (∀ k, Slice C n k (V k)) ∧ ∀ k, (V k).card = L := by
  classical
  obtain ⟨R, hR⟩ := (finite_rows (A := A) n).exists_finset
  have read (k : ℤ) (u : ℤ → A) (hu : u ∈ R) :
      C.h (C.put k u) = k ∧ C.f (C.put k u) = u := by
    apply h.read
    apply (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset
    intro i hi
    by_contra hout
    rw [Set.mem_Icc] at hout
    exact hi ((hR u).mp hu i (by omega))
  refine ⟨fun k => R.image (C.put k), R.card, ?_, ?_⟩
  · intro k x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨(read k u hu).1, ?_⟩
      unfold LampsIn
      rw [(read k u hu).2]
      exact (hR u).mp hu
    · rintro ⟨hx, hf⟩
      have hu : C.f x ∈ R := (hR _).mpr hf
      obtain ⟨hk, he⟩ := read k _ hu
      exact Finset.mem_image.mpr ⟨_, hu, h.inj _ _ (hk.trans hx.symm) he⟩
  · intro k
    apply Finset.card_image_of_injOn
    intro u hu v hv he
    exact (read k u hu).2.symm.trans ((congrArg C.f he).trans (read k v hv).2)

private theorem mem_slices [DecidableEq G] {V : ℤ → Finset G}
    (hv : ∀ k, Slice C n k (V k)) (I : Finset ℤ) (x : G) :
    x ∈ I.biUnion V ↔ C.h x ∈ I ∧ LampsIn C n x := by
  simp only [Finset.mem_biUnion, fun k => hv k x]
  constructor
  · rintro ⟨k, hk, he, hf⟩
    exact ⟨he.symm ▸ hk, hf⟩
  · rintro ⟨hk, hf⟩
    exact ⟨_, hk, rfl, hf⟩

private theorem volume [DecidableEq G] {V : ℤ → Finset G} {L : ℕ}
    (hv : ∀ k, Slice C n k (V k)) (hc : ∀ k, (V k).card = L) (I : Finset ℤ) :
    (I.biUnion V).card = I.card * L := by
  have hd : (I : Set ℤ).PairwiseDisjoint V := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact hij (((hv i x).mp hi).1.symm.trans ((hv j x).mp hj).1)
  rw [Finset.card_biUnion hd]
  simp [hc]

private theorem ends_bound (J : Finset ℤ) (hj : ∀ k ∈ J, EndAt r n k) :
    J.card ≤ 2*r := by
  have hsub : J ⊆ Finset.Ico (-(n : ℤ)) (-(n : ℤ) + r) ∪
      Finset.Ioc ((n : ℤ) - r) (n : ℤ) := by
    intro k hk
    obtain ⟨hl, hr, he⟩ := hj k hk
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Int.card_Ico, Int.card_Ioc]
  omega

private theorem reflect_slice {k : ℤ} {V : Finset G} (hv : Slice C n k V) :
    Slice C.flip n (-k) V := by
  intro x
  rw [hv x]
  change C.h x = k ∧ LampsIn C n x ↔ -C.h x = -k ∧ LampsIn C.flip n x
  constructor
  · rintro ⟨he, hf⟩
    exact ⟨congrArg Neg.neg he, fun i hi => hf (-i) (by omega)⟩
  · rintro ⟨he, hf⟩
    refine ⟨neg_injective he, fun i hi => ?_⟩
    simpa only [Chart.flip, neg_neg] using hf (-i) (by omega)

private theorem outside {U : Finset G}
    (hu : ∀ x, x ∈ U ↔ C.h x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) ∧ LampsIn C n x)
    (x : G) (hx : x ∉ U) : outsideBox C n x ∨ outsideBox C.flip n x := by
  by_contra h
  apply hx
  apply (hu x).mpr
  constructor
  · have hr : ¬ (n : ℤ) < C.h x := fun he => h (.inl (.inl he))
    have hl : ¬ (n : ℤ) < -C.h x := fun he => h (.inr (.inl he))
    exact Finset.mem_Icc.mpr (by omega)
  · intro i hi
    by_contra hf
    apply h
    rcases hi with hi | hi
    · right
      refine .inr ⟨-i, by omega, ?_⟩
      simpa only [Chart.flip, neg_neg] using hf
    · exact .inl (.inr ⟨i, hi, hf⟩)

-- Both orientations control the same path once its endpoint avoids both exceptions.
private theorem two_sides [Group G] (hr : Few S C r) (hl : Few S C.flip r) (T : ℕ) :
    ∃ N Q : ℕ, ∀ n : ℕ, N ≤ n → ∀ U : Finset G,
      (∀ x, x ∈ U ↔ C.h x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) ∧ LampsIn C n x) →
      ∀ k : ℤ, EndAt r n k → ∀ V : Finset G, Slice C n k V →
      ∃ D : Finset G, T * D.card ≤ 2 * V.card ∧
        ∀ (p : ℕ → G) (m : ℕ), Geo S p m → p 0 = 1 → p m ∈ V → p m ∉ D →
          ticks 0 m (fun i => p i ∉ U) ≤ Q := by
  classical
  obtain ⟨Nr, Qr, fr⟩ := hr T
  obtain ⟨Nl, Ql, fl⟩ := hl T
  refine ⟨max Nr Nl, Qr + Ql, ?_⟩
  intro n hn U hu k hk V hv
  have hk' : EndAt r n (-k) := by unfold EndAt at hk ⊢; omega
  obtain ⟨R, _, cr, sr⟩ := fr n (by omega) k hk V hv
  obtain ⟨L, _, cl, sl⟩ := fl n (by omega) (-k) hk' V (reflect_slice hv)
  refine ⟨R ∪ L, ?_, ?_⟩
  · refine (Nat.mul_le_mul_left T (Finset.card_union_le R L)).trans ?_
    rw [Nat.mul_add, two_mul]
    exact Nat.add_le_add cr cl
  · intro p m hg h0 hp hd
    have ar := sr p m hg h0 hp (fun hx => hd (Finset.mem_union.mpr (.inl hx)))
    have al := sl p m hg h0 hp (fun hx => hd (Finset.mem_union.mpr (.inr hx)))
    exact (ticks_union (fun i _ _ => outside hu (p i))).trans (Nat.add_le_add ar al)

private theorem exception_bound [DecidableEq G] {T L : ℕ} {J : Finset ℤ}
    {D : ℤ → Finset G} (hj : J.card ≤ 2*r) (hd : ∀ k ∈ J, T * (D k).card ≤ 2*L) :
    T * (J.biUnion D).card ≤ 4*r*L := by
  calc
    _ ≤ T * ∑ k ∈ J, (D k).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ k ∈ J, T * (D k).card := Finset.mul_sum ..
    _ ≤ ∑ _k ∈ J, 2*L := Finset.sum_le_sum hd
    _ = J.card * (2*L) := by simp
    _ ≤ 2*r * (2*L) := Nat.mul_le_mul_right _ hj
    _ = _ := by ring

-- An interior step keeps the cursor and every changed lamp inside the interval.
private theorem rim [Group G] (h : Frame S C d r) {U E : Finset G}
    (hu : ∀ x, x ∈ U ↔ C.h x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) ∧ LampsIn C n x)
    (he : ∀ x, x ∈ E ↔ EndAt r n (C.h x) ∧ LampsIn C n x) :
    boundary S U ⊆ (E : Set G) := by
  rintro x ⟨hx, y, ha, hy⟩
  obtain ⟨hk, hf⟩ := (hu x).mp hx
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hk
  refine (he x).mpr ⟨⟨hl, hr, ?_⟩, hf⟩
  by_contra hinterior
  obtain ⟨hy₁, hy₂, fixed⟩ := h.step x y ha
  have := h.le
  apply hy
  refine (hu y).mpr ⟨Finset.mem_Icc.mpr (by omega), ?_⟩
  intro i hi
  exact (fixed i (by omega)).symm.trans (hf i hi)

theorem box : BoxLaw := by
  classical
  intro G A _ _ _ S C d r B h span hr hl T
  obtain ⟨N, Q, both⟩ := two_sides hr hl T
  refine ⟨max N r, Q, ?_⟩
  intro n hn
  obtain ⟨V, L, hv, hc⟩ := slices h n
  let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let J := I.filter (EndAt r n)
  have hj (k : ℤ) : k ∈ J ↔ EndAt r n k := by
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun hk => Finset.mem_Icc.mpr ⟨hk.1, hk.2.1⟩
  have bound := ends_bound J (fun k hk => (hj k).mp hk)
  have hu := mem_slices hv I
  have he (x : G) : x ∈ J.biUnion V ↔ EndAt r n (C.h x) ∧ LampsIn C n x := by
    rw [mem_slices hv, hj]
  choose! D hd using fun k (hk : k ∈ J) =>
    both n (by omega) _ hu k ((hj k).mp hk) _ (hv k)
  refine ⟨I.biUnion V, J.biUnion V, J.biUnion D, L, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rim h hu he, ?_, ?_⟩
    · exact (hu 1).mpr ⟨Finset.mem_Icc.mpr (by rw [h.base]; omega), fun i _ => h.off i⟩
    · intro x hx
      obtain ⟨hk, hf⟩ := (he x).mp hx
      exact (hu x).mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, hk.2.1⟩, hf⟩
    · intro x hx
      obtain ⟨⟨hl, hr, _⟩, hf⟩ := (he x).mp hx
      have hw : ((n : ℤ) - -(n : ℤ)).toNat = 2*n := by omega
      rw [← hw]
      exact span _ _ 1 x (by rw [h.base]; omega) (by rw [h.base]; omega) hl hr
        (fun i hi => (h.off i).trans (hf i hi).symm)
    · intro p m hg h0 hp hd'
      obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hp
      exact (hd k hk).2 p m hg h0 hx (fun hy => hd' (Finset.mem_biUnion.mpr ⟨k, hk, hy⟩))
  · have hi : I.card = 2*n+1 := by rw [Int.card_Icc]; omega
    rw [volume hv hc, hi]
  · rw [volume hv hc]
    exact Nat.mul_le_mul_right _ bound
  · apply exception_bound bound
    intro k hk
    rw [← hc k]
    exact (hd k hk).1

end Dst.Box
end

section
namespace Dst.Star
open OMA.S_mo_143135 SimpleGraph

variable {G : Type} [Group G] {S : Finset G}

private theorem route (hc : (cayley S).Connected) (x : G) :
    ∃ p : ℕ → G, p 0 = 1 ∧ p (len S 1 x) = x ∧ Geo S p (len S 1 x) := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist 1 x
  change w.length = len S 1 x at hw
  rw [← hw]
  refine ⟨w.getVert, w.getVert_zero, w.getVert_length, fun _ hi => w.adj_getVert_succ hi, ?_⟩
  intro u v huv hv
  -- A shortcut on the middle segment would shorten the whole walk.
  have h₁ := SimpleGraph.dist_le (w.take u)
  have h₂ := SimpleGraph.dist_le ((w.take v).drop u)
  have h₃ := SimpleGraph.dist_le (w.drop v)
  rw [Walk.take_length, inf_eq_left.mpr (huv.trans hv)] at h₁
  rw [Walk.drop_length, Walk.take_length, inf_eq_left.mpr hv, Walk.take_getVert,
    inf_eq_right.mpr huv] at h₂
  rw [Walk.drop_length] at h₃
  have t₁ := hc.dist_triangle (u := 1) (v := w.getVert u) (w := x)
  have t₂ := hc.dist_triangle (u := w.getVert u) (v := w.getVert v) (w := x)
  unfold len at hw ⊢
  omega

private theorem earlier {p : ℕ → G} {m i : ℕ} (hg : Geo S p m) (h₀ : p 0 = 1)
    (hi : i ≤ m) (hne : p i ≠ 1) :
    ∃ j < i, (cayley S).Adj (p i) (p j) ∧ len S 1 (p j) + 1 = len S 1 (p i) := by
  have radius (k : ℕ) (hk : k ≤ m) : len S 1 (p k) = k := by
    simpa only [h₀, Nat.sub_zero] using hg.2 0 k (Nat.zero_le _) hk
  cases i with
  | zero => exact (hne h₀).elim
  | succ i =>
    refine ⟨i, Nat.lt_succ_self _, (hg.1 i hi).symm, ?_⟩
    rw [radius i (Nat.le_of_succ_le hi), radius _ hi]

private theorem of_descent (hc : (cayley S).Connected) {F : Finset G} (h₁ : 1 ∈ F)
    (step : ∀ y ∈ F, y ≠ 1 →
      ∃ z ∈ F, (cayley S).Adj y z ∧ len S 1 z + 1 = len S 1 y) :
    IsStarCenter S F 1 := by
  refine ⟨h₁, ?_⟩
  intro y hy
  rw [SimpleGraph.dist_comm]
  induction hd : (cayley S).dist 1 y generalizing y with
  | zero =>
    have heq := hc.dist_eq_zero_iff.mp hd
    subst y
    exact ⟨Walk.nil, rfl, by simpa using h₁⟩
  | succ n ih =>
    have hne : y ≠ 1 := by
      intro he
      have hz := hc.dist_eq_zero_iff.mpr he.symm
      omega
    obtain ⟨z, hz, ha, hl⟩ := step y hy hne
    obtain ⟨w, hw, hs⟩ := ih z hz (Nat.succ.inj (hl.trans hd))
    refine ⟨Walk.cons ha w, by rw [Walk.length_cons, hw], ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hy
    · exact hs v hv

omit [Group G] in
private theorem added_bound [DecidableEq G] {E D : Finset G} {Q R : ℕ} (A : G → Finset G)
    (short : ∀ x ∈ E, x ∉ D → (A x).card ≤ Q) (long : ∀ x ∈ E, (A x).card ≤ R) :
    (E.biUnion A).card ≤ Q * E.card + R * D.card := by
  have hq := Finset.card_biUnion_le_card_mul (E \ D) A Q fun x hx =>
    short x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  have hr := Finset.card_biUnion_le_card_mul (E ∩ D) A R fun x hx =>
    long x (Finset.mem_inter.mp hx).1
  conv_lhs => rw [← Finset.sdiff_union_inter E D, Finset.union_biUnion]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [Nat.mul_comm]
    exact hq.trans (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset))
  · rw [Nat.mul_comm]
    exact hr.trans (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right))

private theorem ticks_card (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ticks 0 m P = ((Finset.Ico 0 m).filter P).card := by
  unfold ticks
  exact congrArg Finset.card (Finset.filter_congr_decidable _ P _)

theorem star : StarLaw := by
  classical
  intro G _ S U E D Q R hc h
  choose p start finish geo using route hc
  -- Only outside vertices strictly before the endpoint need to be added.
  let A (x : G) := ((Finset.Ico 0 (len S 1 x)).filter fun i => p x i ∉ U).image (p x)
  let F := U ∪ E.biUnion A
  have sub : U ⊆ F := Finset.subset_union_left
  have inside (x : G) (hx : x ∈ E) (i : ℕ) (hi : i < len S 1 x) : p x i ∈ F := by
    by_cases hu : p x i ∈ U
    · exact sub hu
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi⟩, hu⟩, rfl⟩⟩)
  refine ⟨F, of_descent hc (sub h.root) ?_, Finset.card_le_card sub, ?_⟩
  · intro y hy hne
    rcases Finset.mem_union.mp hy with hu | ha
    · obtain ⟨i, hi, hadj, hd⟩ := earlier (geo y) (start y) le_rfl
        (by rw [finish]; exact hne)
      rw [finish] at hadj hd
      refine ⟨p y i, ?_, hadj, hd⟩
      by_cases hz : p y i ∈ U
      · exact sub hz
      -- Leaving U certifies that y itself is an end.
      exact inside y (h.rim ⟨hu, p y i, hadj, hz⟩) i hi
    · obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
      obtain ⟨j, hj, hadj, hd⟩ := earlier (geo x) (start x) hlt.le hne
      exact ⟨p x j, inside x hx j (hj.trans hlt), hadj, hd⟩
  · have rim : boundary S F ⊆ (↑(E ∪ E.biUnion A) : Set G) := by
      rintro y ⟨hy, z, hadj, hz⟩
      apply Finset.mem_union.mpr
      exact (Finset.mem_union.mp hy).imp_left fun hu =>
        h.rim ⟨hu, z, hadj, fun hzu => hz (sub hzu)⟩
    have bound : (E.biUnion A).card ≤ Q * E.card + R * D.card := by
      apply added_bound
      · intro x hx hxD
        have cost := h.short _ _ (geo x) (start x) (by rw [finish]; exact hx)
          (by rw [finish]; exact hxD)
        rw [ticks_card _ (fun i => p x i ∉ U)] at cost
        exact Finset.card_image_le.trans cost
      · intro x hx
        unfold A
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        simpa only [Nat.card_Ico, Nat.sub_zero] using h.long x hx
    apply (Set.ncard_le_ncard rim).trans
    rw [Set.ncard_coe_finset, Nat.add_mul, one_mul]
    have := Finset.card_union_le E (E.biUnion A)
    omega

end Dst.Star
end

section
/- Conditional assembly. None of the ten laws is asserted here. -/
namespace Dst
open OMA.S_mo_143135 Filter Topology

private theorem oneSide (supply : SupplyLaw) (clip : ClipLaw) (glue : GlueLaw)
    (visit : VisitLaw) (passage : PassLaw) (rare : RareLaw) (escape : EscapeLaw)
    {G A : Type} [Group G] [Group A] [Finite A] {S : Finset G}
    {C : Chart G A} {d r : ℕ} (h : Frame S C d r) :
    (∃ B, Span S C B) ∧ Few S C r := by
  obtain ⟨B, J, span, fast⟩ := supply h
  obtain ⟨K, cut⟩ := clip h span
  obtain ⟨⟨L, join⟩, rush⟩ := glue h span
  obtain ⟨V, H, count, clean⟩ := visit h cut join
  obtain ⟨w, P, block⟩ := passage h clean rush fast
  exact ⟨⟨B, span⟩, escape h count clean block (rare h w P)⟩

private theorem budget {k B r Q n L E D : ℕ}
    (hn : k*(Q+1)*(2*r) ≤ n) (he : E ≤ 2*r*L)
    (hd : ((4*r+1)*(2*k*B))*D ≤ 4*r*L) :
    k * ((Q+1)*E + B*(2*n+1)*D) ≤ (2*n+1)*L := by
  have small : 2*k*B*D ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (4*r))
    rw [← Nat.mul_assoc]
    exact hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have a : 2 * (k * ((Q+1)*E)) ≤ (2*n+1)*L := by
    calc
      _ ≤ 2 * (k * ((Q+1)*(2*r*L))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
      _ = (2 * (k*(Q+1)*(2*r))) * L := by ring
      _ ≤ (2*n+1)*L := Nat.mul_le_mul_right _ (by omega)
  have b : 2 * (k * (B*(2*n+1)*D)) ≤ (2*n+1)*L := by
    calc
      _ = (2*n+1)*(2*k*B*D) := by ring
      _ ≤ (2*n+1)*L := Nat.mul_le_mul_left _ small
  rw [Nat.mul_add]
  omega

private theorem sequenceOfSets {G : Type} [Group G] {S : Finset G}
    (h : ∀ k : ℕ, ∃ F : Finset G, IsStarCenter S F 1 ∧ k * (boundary S F).ncard ≤ F.card) :
    ∃ F : ℕ → Finset G, IsFolnerSeq S F ∧ ∀ n, IsStarCenter S (F n) 1 := by
  choose U hu hv using h
  refine ⟨fun j => U (j+1), ⟨fun j => ⟨1, (hu (j+1)).1⟩, ?_⟩, fun j => hu (j+1)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by positivity) ?_
  intro j
  have hc : 0 < (U (j+1)).card := Finset.card_pos.mpr ⟨1, (hu (j+1)).1⟩
  have hp : (0 : ℝ) < (U (j+1)).card := by exact_mod_cast hc
  apply (div_le_div_iff₀ hp (by positivity)).2
  rw [one_mul, mul_comm]
  exact_mod_cast hv (j+1)

/-- No input Følner sequence or growth condition is needed in the finite-lamp case. -/
theorem finiteLamps (setup : SetupLaw) (supply : SupplyLaw) (clip : ClipLaw)
    (glue : GlueLaw) (visit : VisitLaw) (passage : PassLaw) (rare : RareLaw)
    (escape : EscapeLaw) (box : BoxLaw) (star : StarLaw)
    (G : Type) [Group G] (S : Finset G)
    (gen : Subgroup.closure (S : Set G) = ⊤) (hc : Lamps G) :
    ∃ F : ℕ → Finset G, IsFolnerSeq S F ∧ ∀ n, IsStarCenter S (F n) 1 := by
  obtain ⟨A, hA, C, d, r, h, h'⟩ := setup G S gen hc
  let _ : Finite A := hA
  obtain ⟨⟨B, span⟩, right⟩ := oneSide supply clip glue visit passage rare escape h
  have left := (oneSide supply clip glue visit passage rare escape h').2
  apply sequenceOfSets
  intro k
  obtain ⟨N, Q, boxes⟩ := box h span right left ((4*r+1)*(2*k*B))
  let n := max N (k*(Q+1)*(2*r))
  obtain ⟨U, E, D, L, cov, vol, he, hd⟩ := boxes n (le_max_left _ _)
  obtain ⟨F, hf, large, bd⟩ := star h.conn cov
  refine ⟨F, hf, (Nat.mul_le_mul_left k bd).trans ?_⟩
  rw [vol] at large
  exact (budget (n := n) (le_max_right _ _) he hd).trans large

/-- Exact first branch of the proposed split. -/
theorem target : SetupLaw → SupplyLaw → ClipLaw → GlueLaw → VisitLaw → PassLaw →
    RareLaw → EscapeLaw → BoxLaw → StarLaw → OMA.R_mo_143135_R1_H2_R1.H1 := by
  intro a b c d e f g h i j G _ S gen _ _ hc
  obtain ⟨F, seq, centers⟩ := finiteLamps a b c d e f g h i j G S gen hc
  exact ⟨F, seq, fun n => ⟨1, centers n⟩⟩

end Dst
end

/-- Restricted wreath products of finite groups by the integers have star-shaped Følner sequences for every finite
generating set. -/
theorem OMA.solution : OMA.R_mo_143135_R1_H2_R1.H1 :=
  Dst.target Dst.Setup.setup Dst.Supply.supply Dst.Clip.clip Dst.Glue.glue Dst.Visit.visit Dst.Pass.passage
    Dst.Rare.rare Dst.Escape.escape Dst.Box.box Dst.Star.star
