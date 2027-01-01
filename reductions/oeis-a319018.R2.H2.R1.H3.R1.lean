import OMAReductions.R_oeis_a319018_R2_H2_R1
import Mathlib

/-!
# The last four-step wave along the axis in A319018

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A319018

The dyadic conjecture is due to Bradley Klee on Rémy Sigrist's sequence.
The reduction uses the sector of #287958 by @ksepehr and the finer
region of #422545 by @planet-poler-egion, building on observations of
@mfa272. Compare @Cameron-Lyons #2921225 and #2921709 for the earlier
isolated channel and @vavo #3202584 for a prediction of initial sites.
New argument and Lean implementation by OpenAI Codex for @Cameron-Lyons.

Time zero denotes the origin. At time 6L take the full mirrored region
between columns 8L-8 and 10L on the lower side of the sloping cut,
including the eight rows nearest each side of the axis. Assume four
facts at this one time. H1 excludes births in the interior above those
rows. H2 specifies births within the rows. H3 gives selected old
neighbor bits. H4 checks only edges leaving the region.

Theorem cleared proves silence throughout this region at every time
from 7L onwards. At 6L+2+4k the pattern in the upper half is a pair
of sites at height 2, or a single site in the last block. The origin
of the block is 8L+4+8k. The table in wave proves how each four-tick
block advances the origin by eight columns. Only three guaranteed and
fifteen possible extra contacts at the front need to be carried from
the preceding block. All eight knight moves are counted separately,
including when they cross the axis. A separate two-tick calculation
covers L=4. The four initial facts are open steps.
-/


namespace OMA.R_oeis_a319018_R2_H2_R1_H3_R1
open OMA.S_oeis_a319018


lemma mirror_on (m : ℕ) (p : Cell) (h : p ∈ onCells m) :
    (p.1,-p.2) ∈ onCells m := by
  induction m using Nat.twoStepInduction generalizing p with
  | zero => simp [onCells] at h
  | one => simp [onCells] at h; rw [h]; simp [onCells]
  | more m _ ih =>
    change p ∈ onCells (m+1) ∨ (∃! q, q ∈ onCells (m+1) ∧ knightNeighbors p q) at h
    rcases h with h | ⟨q,⟨hq,ha⟩,hu⟩
    · exact Or.inl (ih p h)
    · refine Or.inr ⟨(q.1,-q.2),⟨ih q hq,?_⟩,?_⟩
      · simp only [knightNeighbors] at ha ⊢; omega
      · rintro r ⟨hr,hr'⟩
        have h := hu (r.1,-r.2) ⟨ih r hr,by simp only [knightNeighbors] at hr' ⊢; omega⟩
        obtain rfl := h.symm
        simp

lemma axis (n : ℕ) (hn : 0 < n) {p : Cell} (hy : p.2 = 0)
    (hp : p ∈ onCells (n+1) ∧ p ∉ onCells n) : False := by
  obtain _ | n := n
  · omega
  obtain ⟨q,⟨hq,ha⟩,hu⟩ := Or.resolve_left hp.1 hp.2
  have eq := hu (q.1,-q.2) ⟨mirror_on _ q hq, by simp only [knightNeighbors] at ha ⊢; omega⟩
  have := congrArg Prod.snd eq
  simp only [knightNeighbors] at ha
  dsimp only at this
  omega

/-! The time coordinate of the initial singleton is zero. At time t a
    blocker of p is an on-neighbor from strictly before t. -/

lemma persists (n : ℕ) {p : Cell} (h : p ∈ onCells n) : p ∈ onCells (n+1) := by
  cases n with
  | zero => simp [onCells] at h
  | succ n => exact Or.inl h

lemma later {n m : ℕ} (le : n ≤ m) {p : Cell} (h : p ∈ onCells n) :
    p ∈ onCells m := by
  induction le with
  | refl => exact h
  | step _ ih => exact persists _ ih

lemma neighbor_earlier (n : ℕ) {p : Cell} (hp : p ≠ (0,0))
    (h : p ∈ onCells (n+1)) : ∃ q, q ∈ onCells n ∧ knightNeighbors p q := by
  induction n with
  | zero => simp [onCells,hp] at h
  | succ n ih =>
    change p ∈ onCells (n+1) ∨ (∃! q, q ∈ onCells (n+1) ∧ knightNeighbors p q) at h
    rcases h with u | u
    · obtain ⟨q,hq,ha⟩ := ih u
      exact ⟨q,persists _ hq,ha⟩
    · exact u.exists

lemma birth_step {n : ℕ} (hn : 0 < n) {p : Cell} (hp : p ≠ (0,0)) :
    (p ∈ onCells (n+2) ∧ p ∉ onCells (n+1)) ↔
    (¬ ∃ q, q ∈ onCells n ∧ knightNeighbors p q) ∧
    ∃! q, (q ∈ onCells (n+1) ∧ q ∉ onCells n) ∧ knightNeighbors p q := by
  change ((p ∈ onCells (n+1) ∨ (∃! q, q ∈ onCells (n+1) ∧ knightNeighbors p q)) ∧
    p ∉ onCells (n+1)) ↔ _
  constructor
  · rintro ⟨hu,hnp⟩
    obtain ⟨q,⟨hq,hq'⟩,uniq⟩ := hu.resolve_left hnp
    have clear : ¬ ∃ r, r ∈ onCells n ∧ knightNeighbors p r := by
      rintro ⟨r,hr,hr'⟩
      apply hnp
      have : ∃! s, s ∈ onCells n ∧ knightNeighbors p s :=
        ⟨r,⟨hr,hr'⟩,fun s hs =>
          (uniq s ⟨persists _ hs.1,hs.2⟩).trans (uniq r ⟨persists _ hr,hr'⟩).symm⟩
      obtain _|n := n
      · omega
      · exact Or.inr this
    exact ⟨clear,q,⟨⟨hq,fun h => clear ⟨q,h,hq'⟩⟩,hq'⟩,
      fun r hr => uniq r ⟨hr.1.1,hr.2⟩⟩
  · rintro ⟨no,q,⟨⟨hq,_⟩,hq'⟩,uniq⟩
    exact ⟨Or.inr ⟨q,⟨hq,hq'⟩,fun r hr =>
      uniq r ⟨⟨hr.1,fun h => no ⟨r,h,hr.2⟩⟩,hr.2⟩⟩,fun h => no (neighbor_earlier n hp h)⟩


lemma close_board (D : Cell → Prop) (m : ℕ) (hm : 0 < m)
    (away : ∀ p, D p → p ≠ (0,0))
    (wall : ∀ p, D p → ∀ q, knightNeighbors p q → q.2 ≠ 0 → ¬ D q →
      (∃ r, r ∈ onCells m ∧ knightNeighbors p r) ∨
      ((∃ r, r ∈ onCells m ∧ knightNeighbors q r) ∧
        ¬(q ∈ onCells (m+1) ∧ q ∉ onCells m))) :
    let B := fun (n : ℕ) (p : Cell) =>
      D p ∧ p ∈ onCells (m+n+1) ∧ p ∉ onCells (m+n)
    let H := fun (n : ℕ) (p : Cell) => ∃ q, q ∈ onCells (m+n) ∧ knightNeighbors p q
    (∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q) ∧
    (∀ n p, D p → (H (n+1) p ↔ H n p ∨ ∃ q, B n q ∧ knightNeighbors p q)) := by
  intro B H
  have closed (n : ℕ) (p : Cell) (hp : D p) (hn : ¬ H n p) (q : Cell)
      (hq : q ∈ onCells (m+n+1) ∧ q ∉ onCells (m+n)) (ha : knightNeighbors p q) :
      D q := by
    by_contra h
    have hy : q.2 ≠ 0 := fun h0 => axis (m+n) (by omega) h0 hq
    rcases wall p hp q ha hy h with ⟨r,hr,hr'⟩ | ⟨⟨r,hr,hr'⟩,h0⟩
    · exact hn ⟨r,later (Nat.le_add_right m n) hr,hr'⟩
    cases n with
    | zero => exact h0 hq
    | succ n =>
      have hne : q ≠ (0,0) := by
        rintro rfl
        exact hq.2 (later (show 1 ≤ m+n.succ by omega) (by simp [onCells]))
      exact (birth_step (n:=m+n) (by omega) hne |>.mp hq).1
        ⟨r,later (Nat.le_add_right m n) hr,hr'⟩
  constructor
  · intro n p
    change (D p ∧ p ∈ onCells (m+n+2) ∧ p ∉ onCells (m+n+1)) ↔ _
    by_cases hp : D p
    · rw [birth_step (n:=m+n) (by omega) (away _ hp)]
      refine and_congr_right fun _ => and_congr_right fun hn => ?_
      apply existsUnique_congr
      intro q
      exact ⟨fun h => ⟨⟨closed n p hp hn q h.1 h.2,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    · simp [hp]
  · intro n p hp
    constructor
    · rintro ⟨q,hq,ha⟩
      by_cases hn : H n p
      · exact Or.inl hn
      have h : q ∈ onCells (m+n+1) ∧ q ∉ onCells (m+n) :=
        ⟨hq,fun h => hn ⟨q,h,ha⟩⟩
      exact Or.inr ⟨q,⟨closed n p hp hn q h ha,h⟩,ha⟩
    · rintro (⟨q,hq,ha⟩|⟨q,hq,ha⟩)
      · exact ⟨q,persists _ hq,ha⟩
      · exact ⟨q,hq.2.1,ha⟩


lemma single_mem {l : List Cell} (nd : l.Nodup) : (∃! q, q ∈ l) ↔ l.length = 1 := by
  rw [List.length_eq_one_iff]
  constructor
  · rintro ⟨q,hq,hu⟩
    refine ⟨q,?_⟩
    rcases l with _|⟨a,l⟩
    · simp at hq
    have he : a = q := hu a (by simp)
    subst a
    have hno := (List.nodup_cons.mp nd).1
    cases l with
    | nil => rfl
    | cons b l =>
      have eb : b = q := hu b (by simp)
      exact (hno (by simp [eb])).elim
  · rintro ⟨q,rfl⟩
    exact ⟨q,by simp,by simp⟩

/-- Count all eight displacements separately. The mirror on the vertical
    coordinate is used only to index the stored pattern. -/
lemma orbit_rules (D : Cell → Prop) (B H : ℕ → Cell → Prop)
    (emit : ∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q)
    (mark : ∀ n p, D p → (H (n+1) p ↔ H n p ∨ ∃ q, B n q ∧ knightNeighbors p q)) :
    let offsets : List Cell := [(1,2),(1,-2),(-1,2),(-1,-2),(2,1),(2,-1),(-2,1),(-2,-1)]
    let votes := fun (A : List Cell) (x y : ℤ) =>
      (offsets.filter fun d => decide ((x+d.1,|y+d.2|) ∈ A)).length
    (∀ n X A, (∀ q, B n q ↔ (q.1-X,|q.2|) ∈ A) → ∀ p, D p →
      (B (n+1) p ↔ ¬H n p ∧ votes A (p.1-X) |p.2| = 1) ∧
      (H (n+1) p ↔ H n p ∨ 0 < votes A (p.1-X) |p.2|)) ∧
    (∀ A x y, 0 < votes A x y →
      ∃ a ∈ A, a.1-2 ≤ x ∧ x ≤ a.1+2 ∧ y ≤ a.2+2) := by
  intro offsets votes
  have hd (d : Cell) : d ∈ offsets ↔
      (d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1) := by
    rcases d with ⟨x,y⟩
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  constructor
  · intro n X A h p hp
    let loc (d : Cell) : Cell := (p.1+d.1,if 0 ≤ p.2 then p.2+d.2 else p.2-d.2)
    have bij : Function.Bijective loc := by
      constructor
      · rintro ⟨a,b⟩ ⟨c,d⟩ he
        simp only [loc,Prod.mk.injEq] at he ⊢
        split at he <;> omega
      · rintro ⟨a,b⟩
        refine ⟨(a-p.1,if 0 ≤ p.2 then b-p.2 else p.2-b),?_⟩
        simp only [loc,Prod.mk.injEq]
        split <;> omega
    let L := offsets.filter fun d => decide ((p.1-X+d.1,|(|p.2|+d.2)|) ∈ A)
    have eq (d : Cell) : d ∈ L ↔ B n (loc d) ∧ knightNeighbors p (loc d) := by
      have ef : ((loc d).1-X,|(loc d).2|) = (p.1-X+d.1,|(|p.2|+d.2)|) := by
        simp only [loc,Prod.mk.injEq,abs_eq_max_neg]
        split <;> omega
      rw [h,ef]
      simp only [L,List.mem_filter,decide_eq_true_eq,hd,and_comm (b := _ ∈ A)]
      apply and_congr Iff.rfl
      simp only [loc,knightNeighbors]
      split <;> omega
    have one : (∃! q, B n q ∧ knightNeighbors p q) ↔ L.length = 1 := by
      rw [← single_mem (List.Nodup.filter _ (show offsets.Nodup by decide))]
      constructor
      · rintro ⟨q,hq,hu⟩
        obtain ⟨d,rfl⟩ := bij.surjective q
        exact ⟨d,(eq _).mpr hq,fun e he => bij.injective (hu _ ((eq e).mp he))⟩
      · rintro ⟨d,hd',hu⟩
        refine ⟨loc d,(eq _).mp hd',?_⟩
        intro q hq
        obtain ⟨e,rfl⟩ := bij.surjective q
        rw [hu e ((eq _).mpr hq)]
    have any : (∃ q, B n q ∧ knightNeighbors p q) ↔ 0 < L.length := by
      rw [List.length_pos_iff_exists_mem]
      constructor
      · rintro ⟨q,hq⟩
        obtain ⟨d,rfl⟩ := bij.surjective q
        exact ⟨d,(eq _).mpr hq⟩
      · rintro ⟨d,hd'⟩
        exact ⟨loc d,(eq _).mp hd'⟩
    rw [emit,mark n p hp,one,any,and_iff_right hp]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro A x y h
    obtain ⟨d,hd'⟩ := List.length_pos_iff_exists_mem.mp h
    simp only [List.mem_filter,decide_eq_true_eq,hd] at hd'
    refine ⟨_,hd'.2,?_⟩
    dsimp only
    have := le_abs_self (y+d.2)
    omega


/-! A finite sequence of frames. The contact value at an intermediate time
    is the initial value OR a positive vote in any preceding frame. -/

section
variable {D : Cell → Prop} {B H : ℕ → Cell → Prop}
  {votes : List Cell → ℤ → ℤ → ℕ}

lemma packet (rules : ∀ n X A, (∀ q, B n q ↔ (q.1-X,|q.2|) ∈ A) → ∀ p, D p →
      (B (n+1) p ↔ ¬H n p ∧ votes A (p.1-X) |p.2| = 1) ∧
      (H (n+1) p ↔ H n p ∨ 0 < votes A (p.1-X) |p.2|))
    (inside : ∀ n p, B (n+1) p → D p)
    (X : ℤ) (n r : ℕ) (P : ℕ → List Cell)
    (plus minus : ℤ → ℤ → Bool)
    (input : ∀ p, B n p ↔ (p.1-X,|p.2|) ∈ P 0)
    (known : ∀ p, D p →
      (plus (p.1-X) |p.2| = true → H n p) ∧
      (minus (p.1-X) |p.2| = true → ¬H n p))
    (stay : ∀ i, i ≤ r → ∀ p : Cell, (p.1-X,|p.2|) ∈ P i → D p)
    (step : ∀ p, D p → ∀ i < r,
      let x := p.1-X
      let y := |p.2|
      let earlier := (List.range i).any fun k => decide (0 < votes (P k) x y)
      ((x,y) ∈ P (i+1) → votes (P i) x y = 1 ∧ earlier = false ∧ minus x y = true) ∧
      ((x,y) ∉ P (i+1) → votes (P i) x y = 1 → earlier = false → plus x y = true)) :
    (∀ p, B (n+r) p ↔ (p.1-X,|p.2|) ∈ P r) ∧
    (∀ p, D p → (H (n+r) p ↔ H n p ∨
      ((List.range r).any fun k => decide (0 < votes (P k) (p.1-X) |p.2|)) = true)) := by
  induction r with
  | zero => exact ⟨input,fun p _ => by simp⟩
  | succ i ih =>
    obtain ⟨hB,hH⟩ := ih (fun j hj => stay j (by omega))
      (fun p hp j hj => step p hp j (by omega))
    constructor
    · intro p
      by_cases hp : D p
      · rw [Nat.add_succ,(rules _ X _ hB p hp).1,hH p hp]
        obtain ⟨on,off⟩ := step p hp i (by omega)
        constructor
        · rintro ⟨no,hv⟩
          by_contra hn
          exact no (.inl ((known p hp).1 (off hn hv (Bool.eq_false_iff.mpr
            (fun h => no (.inr h))))))
        · intro h
          obtain ⟨hv,he,hm⟩ := on h
          exact ⟨fun h' => h'.elim ((known p hp).2 hm) (by simp [he]),hv⟩
      · exact iff_of_false (fun h => hp (inside _ p h)) (fun h => hp (stay _ le_rfl p h))
    · intro p hp
      rw [Nat.add_succ,(rules _ X _ hB p hp).2,hH p hp,List.range_succ,List.any_append]
      simp [or_assoc]

end


/-- A finite certificate is enough. A live cell can only be within
    two columns and two rows of an entry in the preceding list. -/
lemma restrict_chart {D : Cell → Prop} (votes : List Cell → ℤ → ℤ → ℕ)
    (bound : ∀ A x y, 0 < votes A x y →
      ∃ a ∈ A, a.1-2 ≤ x ∧ x ≤ a.1+2 ∧ y ≤ a.2+2)
    (P : ℕ → List Cell) (plus minus : ℤ → ℤ → Bool) (r : ℕ)
    (X lo hi s : ℤ) (more : Bool)
    (small large : List Cell)
    (positive : ∀ p, D p → 0 < |p.2|)
    (localize : ∀ p, D p → ∀ i < r, ∀ a ∈ P i,
      (a.1-2 ≤ p.1-X → p.1-X ≤ a.1+2 → |p.2| ≤ a.2+2 →
        lo ≤ p.1-X ∧ p.1-X ≤ hi ∧ |p.2| ≤ 10))
    (target : ∀ i, i ≤ r → ∀ a ∈ P i, lo ≤ a.1 ∧ a.1 ≤ hi ∧ 0 < a.2 ∧ a.2 ≤ 8)
    (foot : more = true → ∀ a ∈ small, lo ≤ a.1+s ∧ a.1+s ≤ hi ∧ a.2 ≤ 10)
    (check : ((List.range (hi-lo+1).toNat).all fun i =>
      (List.range 10).all fun j =>
      let x := lo+i
      let y : ℤ := j+1
      let v := fun k => votes (P k) x y
      let past := fun l => (List.range l).any fun k => decide (0 < v k)
      ((List.range r).all fun k =>
        if (x,y) ∈ P (k+1) then decide (v k = 1) && !past k && minus x y
        else !(decide (v k = 1)) || past k || plus x y) &&
      (!more || ((!(decide ((x-s,y) ∈ small)) || past r) &&
        (!past r || decide (x-s < -2 ∨ (x-s,y) ∈ large))))) = true) :
    (∀ p, D p → ∀ i < r,
      let x := p.1-X
      let y := |p.2|
      let earlier := (List.range i).any fun k => decide (0 < votes (P k) x y)
      ((x,y) ∈ P (i+1) → votes (P i) x y = 1 ∧ earlier = false ∧ minus x y = true) ∧
      ((x,y) ∉ P (i+1) → votes (P i) x y = 1 → earlier = false → plus x y = true)) ∧
    (more = true → ∀ p, D p →
      let x := p.1-X
      let y := |p.2|
      let past := (List.range r).any fun k => decide (0 < votes (P k) x y)
      ((x-s,y) ∈ small → past = true) ∧ (past = true → x-s < -2 ∨ (x-s,y) ∈ large)) := by
  have lookup (x y : ℤ) (hx : lo ≤ x ∧ x ≤ hi) (hy : 0 < y ∧ y ≤ 10) :=
    List.all_eq_true.mp
      (List.all_eq_true.mp check (x-lo).toNat (List.mem_range.mpr (by omega)))
      (y-1).toNat (List.mem_range.mpr (by omega))
  have near (p : Cell) (hp : D p) (k : ℕ) (hk : k < r)
      (hv : 0 < votes (P k) (p.1-X) |p.2|) :
      lo ≤ p.1-X ∧ p.1-X ≤ hi ∧ |p.2| ≤ 10 := by
    obtain ⟨a,ha,hu,hv,hy⟩ := bound _ _ _ hv
    exact localize p hp k hk a ha hu hv hy
  constructor
  · intro p hp k hk x y past
    have get (hb : lo ≤ x ∧ x ≤ hi ∧ y ≤ 10) := by
      have g := lookup x y ⟨hb.1,hb.2.1⟩ ⟨positive p hp,hb.2.2⟩
      dsimp only at g
      rw [show lo+↑(x-lo).toNat=x by omega, show (↑(y-1).toNat:ℤ)+1=y by
        have ty : 0 < y := positive p hp
        omega] at g
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp g).1 k (List.mem_range.mpr hk)
    constructor
    · intro h
      obtain ⟨hlo,hhi,_,ht⟩ := target _ hk (x,y) h
      have g := get ⟨hlo,hhi,le_trans ht (by decide)⟩
      rw [if_pos h] at g
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at g
      exact ⟨g.1.1,g.1.2,g.2⟩
    · intro h hv he
      have g := get (near p hp k hk (show 0 < votes (P k) x y by omega))
      rw [if_neg h,decide_eq_true hv] at g
      change (!true || past || plus x y) = true at g
      simpa [he] using g
  · intro yes p hp x y past
    have get (hb : lo ≤ x ∧ x ≤ hi ∧ y ≤ 10) := by
      have g := lookup x y ⟨hb.1,hb.2.1⟩ ⟨positive p hp,hb.2.2⟩
      dsimp only at g
      rw [show lo+↑(x-lo).toNat=x by omega, show (↑(y-1).toNat:ℤ)+1=y by
        have ty : 0 < y := positive p hp
        omega] at g
      have u := (Bool.and_eq_true_iff.mp g).2
      change (!more || ((!(decide ((x-s,y) ∈ small)) || past) &&
        (!past || decide (x-s < -2 ∨ (x-s,y) ∈ large)))) = true at u
      rw [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true] at u
      exact u
    constructor
    · intro h
      have ht := foot yes (x-s,y) h
      dsimp only at ht
      have g := (get (by omega)).1
      simpa [h] using g
    · intro h
      obtain ⟨k,hk,hv⟩ := List.any_eq_true.mp h
      have g := (get (near p hp k (List.mem_range.mp hk) (of_decide_eq_true hv))).2
      simpa [h] using g


section
variable {D : Cell → Prop} {B H : ℕ → Cell → Prop}

/-- One block, including the possible extra contacts carried forward
    at the leading edge. Bit 10*(x+8)+y-1 refers to offset (x,±y).
    Bits omitted from both masks are unconstrained. -/
lemma block
    (emit : ∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q)
    (mark : ∀ n p, D p → (H (n+1) p ↔ H n p ∨ ∃ q, B n q ∧ knightNeighbors p q))
    (n r : ℕ) (X lo hi s : ℤ) (pre more left right : Bool)
    (P : ℕ → List Cell) (masks : ℕ × ℕ)
    (input : ∀ p, B n p ↔ (p.1-X,|p.2|) ∈ P 0)
    (front : ∀ p, D p →
      (H 0 p → H n p) ∧
      (pre = true → (p.1-X,|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H n p) ∧
      (H n p → H 0 p ∨ (pre = true ∧ (p.1-X < -2 ∨
        (p.1-X,|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell)))))
    (data : ∀ p : Cell, -8 ≤ p.1-X → 0 < |p.2| → |p.2| ≤ 10 →
      let i := 10*(p.1-X+8).toNat+(|p.2|-1).toNat
      (masks.1.testBit i = true → H 0 p) ∧ (masks.2.testBit i = true → ¬H 0 p))
    (outer : ∀ p, D p → 0 < |p.2| ∧ (left = true → lo ≤ p.1-X) ∧
      (right = true → p.1-X ≤ hi))
    (inner : ∀ p : Cell, lo ≤ p.1-X → p.1-X ≤ hi → 0 < |p.2| → |p.2| ≤ 8 → D p)
    (edge : more = true → pre = true → 5 ≤ s)
    (size : ((List.range (r+1)).all fun k => (P k).all fun a =>
      decide (lo ≤ a.1 ∧ a.1 ≤ hi ∧ 0 < a.2 ∧ a.2 ≤ 8 ∧
        (k < r → (left = false → lo+2 ≤ a.1) ∧ (right = false → a.1+2 ≤ hi)))) = true)
    (foot : (!more || ([(-1,4),(0,1),(-2,6)] : List Cell).all fun a =>
      decide (lo ≤ a.1+s ∧ a.1+s ≤ hi ∧ a.2 ≤ 10)) = true)
    (check :
    let offsets : List Cell := [(1,2),(1,-2),(-1,2),(-1,-2),(2,1),(2,-1),(-2,1),(-2,-1)]
    let votes := fun (A : List Cell) (x y : ℤ) =>
      (offsets.filter fun d => decide ((x+d.1,|y+d.2|) ∈ A)).length
    let small : List Cell := [(-1,4),(0,1),(-2,6)]
    let large : List Cell := [(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)]
    let yes := fun (x y : ℤ) =>
      masks.1.testBit (10*(x+8).toNat+(y-1).toNat)
    let no := fun (x y : ℤ) =>
      masks.2.testBit (10*(x+8).toNat+(y-1).toNat)
    let plus := fun (x y : ℤ) =>
      (pre && decide ((x,y) ∈ small)) || (decide (-8 ≤ x ∧ y ≤ 10) && yes x y)
    let minus := fun (x y : ℤ) =>
      (!pre || decide (-2 ≤ x ∧ (x,y) ∉ large)) && (decide (-8 ≤ x ∧ y ≤ 10) && no x y)
    ((List.range (hi-lo+1).toNat).all fun i =>
      (List.range 10).all fun j =>
      let x := lo+i
      let y : ℤ := j+1
      let v := fun k => votes (P k) x y
      let past := fun l => (List.range l).any fun k => decide (0 < v k)
      ((List.range r).all fun k =>
        if (x,y) ∈ P (k+1) then decide (v k = 1) && !past k && minus x y
        else !(decide (v k = 1)) || past k || plus x y) &&
      (!more || ((!(decide ((x-s,y) ∈ small)) || past r) &&
        (!past r || decide (x-s < -2 ∨ (x-s,y) ∈ large))))) = true) :
    (∀ p, B (n+r) p ↔ (p.1-X,|p.2|) ∈ P r) ∧
    (more = true → ∀ p, D p →
      (H 0 p → H (n+r) p) ∧
      ((p.1-(X+s),|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H (n+r) p) ∧
      (H (n+r) p → H 0 p ∨ p.1-(X+s) < -2 ∨
        (p.1-(X+s),|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell))) := by
    let offsets : List Cell := [(1,2),(1,-2),(-1,2),(-1,-2),(2,1),(2,-1),(-2,1),(-2,-1)]
    let votes := fun (A : List Cell) (x y : ℤ) =>
      (offsets.filter fun d => decide ((x+d.1,|y+d.2|) ∈ A)).length
    let small : List Cell := [(-1,4),(0,1),(-2,6)]
    let large : List Cell := [(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)]
    let yes := fun (x y : ℤ) =>
      masks.1.testBit (10*(x+8).toNat+(y-1).toNat)
    let no := fun (x y : ℤ) =>
      masks.2.testBit (10*(x+8).toNat+(y-1).toNat)
    let plus := fun (x y : ℤ) =>
      (pre && decide ((x,y) ∈ small)) || (decide (-8 ≤ x ∧ y ≤ 10) && yes x y)
    let minus := fun (x y : ℤ) =>
      (!pre || decide (-2 ≤ x ∧ (x,y) ∉ large)) && (decide (-8 ≤ x ∧ y ≤ 10) && no x y)
    have hsz (k : ℕ) (hk : k ≤ r) (a : Cell) (ha : a ∈ P k) :=
      of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp size k (List.mem_range.mpr (by omega))) a ha)
    have htarget (k : ℕ) (hk : k ≤ r) (a : Cell) (ha : a ∈ P k) :
        lo ≤ a.1 ∧ a.1 ≤ hi ∧ 0 < a.2 ∧ a.2 ≤ 8 := by
      obtain ⟨a,b,c,d,_⟩ := hsz k hk a ha
      exact ⟨a,b,c,d⟩
    have hor := orbit_rules D B H emit mark
    obtain ⟨next,carry⟩ := restrict_chart (D:=D) votes hor.2 P plus minus r X lo hi s more
      small large (fun p hp => (outer p hp).1) (by
        intro p hp i hi a ha h₁ h₂ h₃
        obtain ⟨_,_,_,a₁,a₂⟩ := hsz i (by omega) a ha
        obtain ⟨l,u⟩ := a₂ hi
        obtain ⟨_,l',u'⟩ := outer p hp
        cases left <;> cases right <;> simp only [forall_const] at l u l' u' <;> omega)
      htarget (by
        intro h a ha
        rw [h,Bool.not_true,Bool.false_or] at foot
        exact of_decide_eq_true (List.all_eq_true.mp foot a ha)) check
    have known (p : Cell) (hp : D p) :
        (plus (p.1-X) |p.2| = true → H n p) ∧
        (minus (p.1-X) |p.2| = true → ¬H n p) := by
      obtain ⟨old,keep,lim⟩ := front p hp
      have py := (outer p hp).1
      constructor
      · intro hp'
        simp only [plus,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hp'
        rcases hp' with ⟨a,b⟩ | ⟨⟨a,b⟩,c⟩
        · exact keep a b
        · exact old ((data p a py b).1 c)
      · intro hp' hn
        simp only [minus,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
          Bool.not_eq_true'] at hp'
        obtain ⟨e,⟨a,b⟩,c⟩ := hp'
        obtain h | ⟨h,g⟩ := lim hn
        · exact (data p a py b).2 c h
        · rcases e with h'|⟨hx,hbad⟩
          · simp [h] at h'
          · exact hbad (g.resolve_left (not_lt.mpr hx))
    obtain ⟨hb,hh⟩ := packet (votes:=votes) (H:=H) hor.1 (fun k p h => ((emit _ _).mp h).1) X n r P plus minus
      input known (by
        intro i hi p hp
        obtain ⟨a,b,c,d⟩ := htarget i hi _ hp
        exact inner p a b c d) next
    refine ⟨hb,?_⟩
    intro hm p hp
    obtain ⟨old,_,lim⟩ := front p hp
    obtain ⟨low,high⟩ := carry hm p hp
    rw [show p.1-(X+s) = p.1-X-s by omega,hh p hp]
    refine ⟨fun h => Or.inl (old h),fun h => Or.inr (low h),?_⟩
    rintro (hn|h)
    · rcases lim hn with h|⟨he,h⟩
      · exact .inl h
      · have ge := edge hm he
        have le : p.1-X ≤ 2 := by
          rcases h with h|h
          · omega
          · have g : ∀ a ∈ large, a.1 ≤ 2 := by
              have z : large.all (fun a => decide (a.1 ≤ 2)) = true := by decide
              intro a ha
              exact of_decide_eq_true (List.all_eq_true.mp z a ha)
            exact g _ h
        exact .inr (.inl (by omega))
    · exact .inr (high h)

end


section
variable {D : Cell → Prop} {B H : ℕ → Cell → Prop}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma tiny
    (emit : ∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q)
    (mark : ∀ n p, D p → (H (n+1) p ↔ H n p ∨ ∃ q, B n q ∧ knightNeighbors p q))
    (X : ℤ)
    (outer : ∀ p, D p → 0 < |p.2| ∧ -8 ≤ p.1-X)
    (inner : ∀ p : Cell, -8 ≤ p.1-X → p.1-X ≤ 6 → 0 < |p.2| → |p.2| ≤ 8 → D p)
    (input : ∀ p, B 0 p ↔ (p.1-X,|p.2|) ∈ ([(-6,2),(-2,4),(2,2),(2,6)] : List Cell))
    (data :
      let masks : ℕ × ℕ := (0xA21563415480442E044000140901600807000,0x41200002000108800088010000000005)
      ∀ p : Cell, -8 ≤ p.1-X → 0 < |p.2| → |p.2| ≤ 10 →
        let i := 10*(p.1-X+8).toNat+(|p.2|-1).toNat
        (masks.1.testBit i = true → H 0 p) ∧ (masks.2.testBit i = true → ¬H 0 p)) :
    ∀ p, ¬B 2 p := by
    have t := block emit mark 0 2 X (-8) 6 4 false false true false
      (fun k => ([[(-6,2),(-2,4),(2,2),(2,6)],[(-8,1),(-8,3),(-4,1),(-3,2),(-3,6),(-1,2),(-1,6),(0,1),(1,8),(3,8),(4,1),(4,7)],[]] : List (List Cell))[k]?.getD [])
      (0xA21563415480442E044000140901600807000,0x41200002000108800088010000000005) input (by intro p hp; exact ⟨id,by simp,Or.inl⟩) data (fun p hp => ⟨(outer p hp).1,fun _ => (outer p hp).2,by simp⟩) inner
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro p hp
    exact List.not_mem_nil ((t.1 p).mp hp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma tail
    (emit : ∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q)
    (mark : ∀ n p, D p → (H (n+1) p ↔ H n p ∨ ∃ q, B n q ∧ knightNeighbors p q))
    (n : ℕ) (X : ℤ)
    (outer : ∀ p, D p → 0 < |p.2| ∧ p.1-X ≤ 4)
    (inner : ∀ p : Cell, -4 ≤ p.1-X → p.1-X ≤ 4 → 0 < |p.2| → |p.2| ≤ 8 → D p)
    (input : ∀ p, B n p ↔ (p.1-X,|p.2|) ∈ ([(0,2)] : List Cell))
    (front : ∀ p, D p →
      (H 0 p → H n p) ∧
      ((p.1-X,|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H n p) ∧
      (H n p → H 0 p ∨ p.1-X < -2 ∨
        (p.1-X,|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell)))
    (data :
      let masks : ℕ × ℕ := (0x8000220502000000050080000000000,0x50200000005000000000000000)
      ∀ p : Cell, -8 ≤ p.1-X → 0 < |p.2| → |p.2| ≤ 10 →
        let i := 10*(p.1-X+8).toNat+(|p.2|-1).toNat
        (masks.1.testBit i = true → H 0 p) ∧ (masks.2.testBit i = true → ¬H 0 p)) :
    ∀ p, ¬B (n+2) p := by
    have t := block emit mark n 2 X (-4) 4 8 true false false true
      (fun k => ([[(0,2)],[(-2,1),(-2,3),(1,4),(2,1),(2,3)],[]] : List (List Cell))[k]?.getD [])
      (0x8000220502000000050080000000000,0x50200000005000000000000000) input (by simpa only [true_and,forall_const] using front) data (fun p hp => ⟨(outer p hp).1,by simp,fun _ => (outer p hp).2⟩) inner
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro p hp
    exact List.not_mem_nil ((t.1 p).mp hp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma rise
    (emit : ∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q)
    (mark : ∀ n p, D p → (H (n+1) p ↔ H n p ∨ ∃ q, B n q ∧ knightNeighbors p q))
    (X : ℤ) (even : Bool)
    (outer : ∀ p, D p → 0 < |p.2| ∧ -8 ≤ p.1-X)
    (inner : ∀ p : Cell, -8 ≤ p.1-X → p.1-X ≤ 6 → 0 < |p.2| → |p.2| ≤ 8 → D p)
    (input : ∀ p, B 0 p ↔ (p.1-X,|p.2|) ∈ (if even then [(-6,2),(-2,4),(2,2)] else [(-6,2),(-2,2),(2,2)] : List Cell))
    (data :
      let masks : ℕ × ℕ := if even then
        (0x442404400100B210000140901600807000,0x200003020000200108800088010000000005)
      else
        (0x4424044000000005022070000200807000,0x200003020000200002000000000000000005)
      ∀ p : Cell, -8 ≤ p.1-X → 0 < |p.2| → |p.2| ≤ 10 →
        let i := 10*(p.1-X+8).toNat+(|p.2|-1).toNat
        (masks.1.testBit i = true → H 0 p) ∧ (masks.2.testBit i = true → ¬H 0 p)) :
    (∀ p, B 2 p ↔ (p.1-(X+4),|p.2|) ∈ ([(0,2),(2,2)] : List Cell)) ∧
    (∀ p, D p →
      (H 0 p → H 2 p) ∧
      ((p.1-(X+4),|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H 2 p) ∧
      (H 2 p → H 0 p ∨ p.1-(X+4) < -2 ∨
        (p.1-(X+4),|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell))) := by
    suffices h :
        (∀ p, B 2 p ↔ (p.1-X,|p.2|) ∈ ([(4,2),(6,2)] : List Cell)) ∧
        (∀ p, D p →
          (H 0 p → H 2 p) ∧
          ((p.1-(X+4),|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H 2 p) ∧
          (H 2 p → H 0 p ∨ p.1-(X+4) < -2 ∨
            (p.1-(X+4),|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell))) by
      refine ⟨fun p => ?_,h.2⟩
      rw [h.1]
      simp [List.mem_cons,Prod.mk.injEq,show p.1-X=4 ↔ p.1-(X+4)=0 by omega,show p.1-X=6 ↔ p.1-(X+4)=2 by omega]
    cases even
    · have t := block emit mark 0 2 X (-8) 6 4 false true true false
        (fun k => ([[(-6,2),(-2,2),(2,2)],[(-8,1),(-8,3),(-1,4),(1,4),(3,4),(4,1)],[(4,2),(6,2)]] : List (List Cell))[k]?.getD [])
        (0x4424044000000005022070000200807000,0x200003020000200002000000000000000005) input (by intro p hp; exact ⟨id,by simp,Or.inl⟩) data (fun p hp => ⟨(outer p hp).1,fun _ => (outer p hp).2,by simp⟩) inner
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact ⟨t.1,t.2 rfl⟩
    · have t := block emit mark 0 2 X (-8) 6 4 false true true false
        (fun k => ([[(-6,2),(-2,4),(2,2)],[(-8,1),(-8,3),(-4,1),(-3,2),(-3,6),(-1,2),(-1,6),(0,1),(1,4),(3,4),(4,1)],[(4,2),(6,2)]] : List (List Cell))[k]?.getD [])
        (0x442404400100B210000140901600807000,0x200003020000200108800088010000000005) input (by intro p hp; exact ⟨id,by simp,Or.inl⟩) data (fun p hp => ⟨(outer p hp).1,fun _ => (outer p hp).2,by simp⟩) inner
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact ⟨t.1,t.2 rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma wave
    (emit : ∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q)
    (mark : ∀ n p, D p → (H (n+1) p ↔ H n p ∨ ∃ q, B n q ∧ knightNeighbors p q))
    (n : ℕ) (X : ℤ) (elev drop : Bool)
    (outer : ∀ p, D p → 0 < |p.2|)
    (inner : ∀ p : Cell, -4 ≤ p.1-X → p.1-X ≤ 10 → 0 < |p.2| → |p.2| ≤ 8 → D p)
    (input : ∀ p, B n p ↔ (p.1-X,|p.2|) ∈ ([(0,2),(2,2)] : List Cell))
    (front : ∀ p, D p →
      (H 0 p → H n p) ∧
      ((p.1-X,|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H n p) ∧
      (H n p → H 0 p ∨ p.1-X < -2 ∨
        (p.1-X,|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell)))
    (data :
      let masks : ℕ × ℕ := if elev then
        if drop then (0x204424044801463C140001023415080050080000000000,0x30200202041220252004000005000000000000000) else (0x4424044801463C140001023415080050080000000000,0x2000030200202041220252004000005000000000000000)
      else
        if drop then (0x204424044000442C040200000405000050080000000000,0x30200202001020050000000005000000000000000) else (0x4424044000442C040200000405000050080000000000,0x2000030200202001020050000000005000000000000000)
      ∀ p : Cell, -8 ≤ p.1-X → 0 < |p.2| → |p.2| ≤ 10 →
        let i := 10*(p.1-X+8).toNat+(|p.2|-1).toNat
        (masks.1.testBit i = true → H 0 p) ∧ (masks.2.testBit i = true → ¬H 0 p)) :
    (∀ p, B (n+4) p ↔ (p.1-(X+8),|p.2|) ∈ (if drop then [(0,2)] else [(0,2),(2,2)] : List Cell)) ∧
    (∀ p, D p →
      (H 0 p → H (n+4) p) ∧
      ((p.1-(X+8),|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H (n+4) p) ∧
      (H (n+4) p → H 0 p ∨ p.1-(X+8) < -2 ∨
        (p.1-(X+8),|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell))) := by
    suffices h :
        (∀ p, B (n+4) p ↔ (p.1-X,|p.2|) ∈ (if drop then [(8,2)] else [(8,2),(10,2)] : List Cell)) ∧
        (∀ p, D p →
          (H 0 p → H (n+4) p) ∧
          ((p.1-(X+8),|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H (n+4) p) ∧
          (H (n+4) p → H 0 p ∨ p.1-(X+8) < -2 ∨
            (p.1-(X+8),|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell))) by
      refine ⟨fun p => ?_,h.2⟩
      rw [h.1]
      cases drop <;>
        simp [List.mem_cons,Prod.mk.injEq,show p.1-X=8 ↔ p.1-(X+8)=0 by omega,show p.1-X=10 ↔ p.1-(X+8)=2 by omega]
    cases elev <;> cases drop
    · have t := block emit mark n 4 X (-4) 10 8 true true false false
        (fun k => ([[(0,2),(2,2)],[(-2,1),(-2,3),(2,1),(2,3),(3,4),(4,1)],[(6,2)],[(5,4),(7,4),(8,1)],[(8,2),(10,2)]] : List (List Cell))[k]?.getD [])
        (0x4424044000442C040200000405000050080000000000,0x2000030200202001020050000000005000000000000000) input (by simpa only [true_and,forall_const] using front) data (fun p hp => ⟨outer p hp,by simp⟩) inner
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact ⟨t.1,t.2 rfl⟩
    · have t := block emit mark n 4 X (-4) 10 8 true true false false
        (fun k => ([[(0,2),(2,2)],[(-2,1),(-2,3),(2,1),(2,3),(3,4),(4,1)],[(6,2)],[(5,4),(7,4),(8,1)],[(8,2)]] : List (List Cell))[k]?.getD [])
        (0x204424044000442C040200000405000050080000000000,0x30200202001020050000000005000000000000000) input (by simpa only [true_and,forall_const] using front) data (fun p hp => ⟨outer p hp,by simp⟩) inner
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact ⟨t.1,t.2 rfl⟩
    · have t := block emit mark n 4 X (-4) 10 8 true true false false
        (fun k => ([[(0,2),(2,2)],[(-2,1),(-2,3),(2,1),(2,3),(3,4),(4,1)],[(2,6),(6,2)],[(0,7),(1,8),(3,8),(4,7),(5,4),(7,4),(8,1)],[(8,2),(10,2)]] : List (List Cell))[k]?.getD [])
        (0x4424044801463C140001023415080050080000000000,0x2000030200202041220252004000005000000000000000) input (by simpa only [true_and,forall_const] using front) data (fun p hp => ⟨outer p hp,by simp⟩) inner
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact ⟨t.1,t.2 rfl⟩
    · have t := block emit mark n 4 X (-4) 10 8 true true false false
        (fun k => ([[(0,2),(2,2)],[(-2,1),(-2,3),(2,1),(2,3),(3,4),(4,1)],[(2,6),(6,2)],[(0,7),(1,8),(3,8),(4,7),(5,4),(7,4),(8,1)],[(8,2)]] : List (List Cell))[k]?.getD [])
        (0x204424044801463C140001023415080050080000000000,0x30200202041220252004000005000000000000000) input (by simpa only [true_and,forall_const] using front) data (fun p hp => ⟨outer p hp,by simp⟩) inner
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact ⟨t.1,t.2 rfl⟩

end

section
variable {D : Cell → Prop} {B H : ℕ → Cell → Prop}

/-- Translate the two-column birth pair until a one-column last round.
    The choice of the extra upper births may vary from block to block. -/
lemma sweep
    (emit : ∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q)
    (mark : ∀ n p, D p → (H (n+1) p ↔ H n p ∨ ∃ q, B n q ∧ knightNeighbors p q))
    (m : ℕ) (hm : 2 ≤ m) (b : ℤ) (even : Bool) (elev : ℕ → Bool)
    (outer : ∀ p, D p → 0 < |p.2| ∧ b-8 ≤ p.1 ∧ p.1 ≤ b+8*(m:ℤ))
    (inner : ∀ p : Cell, b-8 ≤ p.1 → p.1 ≤ b+8*(m:ℤ) → 0 < |p.2| → |p.2| ≤ 8 → D p)
    (input : ∀ p, B 0 p ↔ (p.1-b,|p.2|) ∈ (if even then [(-6,2),(-2,4),(2,2)] else [(-6,2),(-2,2),(2,2)] : List Cell))
    (data :
      let test := fun (X : ℤ) (masks : ℕ × ℕ) =>
      ∀ p : Cell, -8 ≤ p.1-X → 0 < |p.2| → |p.2| ≤ 10 →
        let i := 10*(p.1-X+8).toNat+(|p.2|-1).toNat
        (masks.1.testBit i = true → H 0 p) ∧ (masks.2.testBit i = true → ¬H 0 p)
      test b (if even then
        (0x442404400100B210000140901600807000,0x200003020000200108800088010000000005)
      else
        (0x4424044000000005022070000200807000,0x200003020000200002000000000000000005)) ∧
      ∀ k : ℕ, k < m →
        let drop := decide (k+2=m)
        let elev := elev k
        test (b+4+8*(k:ℤ)) (if k+1=m then (0x8000220502000000050080000000000,0x50200000005000000000000000)
          else if elev then
        if drop then (0x204424044801463C140001023415080050080000000000,0x30200202041220252004000005000000000000000) else (0x4424044801463C140001023415080050080000000000,0x2000030200202041220252004000005000000000000000)
      else
        if drop then (0x204424044000442C040200000405000050080000000000,0x30200202001020050000000005000000000000000) else (0x4424044000442C040200000405000050080000000000,0x2000030200202001020050000000005000000000000000))) :
    ∀ p, ¬ B (4*m) p := by
  have progress (k : ℕ) (hk : k < m) :
      (∀ p, B (2+4*k) p ↔
        (p.1-(b+4+8*(k:ℤ)),|p.2|) ∈ (if decide (k+1=m) then [(0,2)] else [(0,2),(2,2)] : List Cell)) ∧
      (∀ p, D p →
        (H 0 p → H (2+4*k) p) ∧
        ((p.1-(b+4+8*(k:ℤ)),|p.2|) ∈ ([(-1,4),(0,1),(-2,6)] : List Cell) → H (2+4*k) p) ∧
        (H (2+4*k) p → H 0 p ∨ p.1-(b+4+8*(k:ℤ)) < -2 ∨
          (p.1-(b+4+8*(k:ℤ)),|p.2|) ∈ ([(-2,2),(-2,6),(-2,8),(-1,1),(-1,3),(-1,4),(-1,5),(0,1),(0,2),(0,3),(0,6),(1,1),(1,3),(1,5),(2,2)] : List Cell))) := by
    induction k with
    | zero =>
      have h := rise emit mark b even
        (fun p hp => ⟨(outer p hp).1,by have := (outer p hp).2; omega⟩)
        (fun p l u => inner p (by omega) (by omega)) input data.1
      simpa only [Nat.cast_zero,mul_zero,add_zero,decide_eq_true_eq,
        if_neg (show 0+1≠m by omega)] using h
    | succ k ih =>
      obtain ⟨birth,front⟩ := ih (by omega)
      have hne : k+1 ≠ m := by omega
      simp only [decide_eq_true_eq,if_neg hne] at birth
      have next := data.2 k (by omega)
      dsimp only at next
      rw [if_neg hne] at next
      have h := wave emit mark (2+4*k) (b+4+8*(k:ℤ)) (elev k) (decide (k+2=m))
        (fun p hp => (outer p hp).1)
        (fun p l u => inner p (by omega) (by omega)) birth front next
      have hx : b+4+8*(↑k.succ:ℤ) = b+4+8*(k:ℤ)+8 := by omega
      rw [show 2+4*k.succ = 2+4*k+4 by omega,hx]
      exact h
  let k := m-1
  have hk : k+1=m := by unfold k; omega
  obtain ⟨birth,front⟩ := progress k (by omega)
  simp only [decide_eq_true_eq,if_pos hk] at birth
  have last := data.2 k (by omega)
  dsimp only at last
  rw [if_pos hk] at last
  rw [show 4*m = 2+4*k+2 by omega]
  exact tail emit mark (2+4*k) (b+4+8*(k:ℤ))
    (fun p hp => ⟨(outer _ hp).1,by have := (outer _ hp).2; omega⟩)
    (fun p l u => inner p (by omega) (by omega)) birth front last

lemma quiet_after
    (emit : ∀ n p, B (n+1) p ↔ D p ∧ ¬H n p ∧ ∃! q, B n q ∧ knightNeighbors p q)
    {n : ℕ} (quiet : ∀ p, ¬ B n p) {r : ℕ} (hr : n ≤ r) : ∀ p, ¬ B r p := by
  induction hr with
  | refl => exact quiet
  | step _ ih =>
    intro p hp
    obtain ⟨q,hq,_⟩ := ((emit _ p).mp hp).2.2
    exact ih q hq.1

end


/-- Only the deeper interior, at the earlier time 6L. -/
def H1 : Prop :=
  ∀ j : ℕ,
    let L : ℕ := 2^j
    2 ≤ j →
    (∀ i : ℕ, i ≤ j+2 → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^i+1) ∧ (a,b) ∉ onCells (2^i)) →
      a = 2*↑(2^i:ℕ) ∧ b = ↑(2^i:ℕ)) →
    ∀ p : Cell, 8*(L:ℤ)-8 ≤ p.1 → p.1 ≤ 10*(L:ℤ) →
      8 < |p.2| → p.1+2*|p.2| < 16*(L:ℤ) → 2*p.1+|p.2| < 20*(L:ℤ) →
      ¬(p ∈ onCells (6*L+1) ∧ p ∉ onCells (6*L))

/-- The birth set in the eight rows nearest the axis at time 6L. -/
def H2 : Prop :=
  ∀ j : ℕ,
    let L : ℕ := 2^j
    2 ≤ j →
    (∀ i : ℕ, i ≤ j+2 → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^i+1) ∧ (a,b) ∉ onCells (2^i)) →
      a = 2*↑(2^i:ℕ) ∧ b = ↑(2^i:ℕ)) →
    let seed : List Cell := if j=2 then [(-6,2),(-2,4),(2,2),(2,6)]
      else if j%2=0 then [(-6,2),(-2,4),(2,2)] else [(-6,2),(-2,2),(2,2)]
    ∀ p : Cell, 8*(L:ℤ)-8 ≤ p.1 → p.1 ≤ 10*(L:ℤ) → 0 < |p.2| → |p.2| ≤ 8 →
      ((p ∈ onCells (6*L+1) ∧ p ∉ onCells (6*L)) ↔
        (p.1-8*(L:ℤ),|p.2|) ∈ seed)

/-- Sparse tests of old neighbors in ten rows at time 6L. For x relative
    to a block origin, y the absolute ordinate, bit 10*(x+8)+y-1 in
    the first mask requires a hit, in the second it forbids one. -/
def H3 : Prop :=
  ∀ j : ℕ,
    let L : ℕ := 2^j
    2 ≤ j →
    (∀ i : ℕ, i ≤ j+2 → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^i+1) ∧ (a,b) ∉ onCells (2^i)) →
      a = 2*↑(2^i:ℕ) ∧ b = ↑(2^i:ℕ)) →
    let b := 8*(L:ℤ)
    let m := L/4
    let hit := fun (p : Cell) => ∃ q, q ∈ onCells (6*L) ∧ knightNeighbors p q
    let test := fun (X : ℤ) (masks : ℕ × ℕ) =>
      ∀ p : Cell, -8 ≤ p.1-X → 0 < |p.2| → |p.2| ≤ 10 →
        let i := 10*(p.1-X+8).toNat+(|p.2|-1).toNat
        (masks.1.testBit i = true → hit p) ∧ (masks.2.testBit i = true → ¬hit p)
    if j=2 then test b (0xA21563415480442E044000140901600807000,0x41200002000108800088010000000005)
    else test b (if j%2=0 then
        (0x442404400100B210000140901600807000,0x200003020000200108800088010000000005)
      else
        (0x4424044000000005022070000200807000,0x200003020000200002000000000000000005)) ∧
      ∀ k : ℕ, k < m →
        test (b+4+8*(k:ℤ)) (if k+1=m then (0x8000220502000000050080000000000,0x50200000005000000000000000)
          else if L ≤ 8*k then
        if k+2=m then (0x204424044801463C140001023415080050080000000000,0x30200202041220252004000005000000000000000) else (0x4424044801463C140001023415080050080000000000,0x2000030200202041220252004000005000000000000000)
      else
        if k+2=m then (0x204424044000442C040200000405000050080000000000,0x30200202001020050000000005000000000000000) else (0x4424044000442C040200000405000050080000000000,0x2000030200202001020050000000005000000000000000))

/-- A cut in the contact set at 6L. This is required only for edges
    leaving the zone. Reflection handles neighbors on the axis. -/
def H4 : Prop :=
  ∀ j : ℕ,
    let L : ℕ := 2^j
    2 ≤ j →
    (∀ i : ℕ, i ≤ j+2 → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^i+1) ∧ (a,b) ∉ onCells (2^i)) →
      a = 2*↑(2^i:ℕ) ∧ b = ↑(2^i:ℕ)) →
    let D := fun p : Cell =>
      8*(L:ℤ)-8 ≤ p.1 ∧ p.1 ≤ 10*(L:ℤ) ∧
      0 < |p.2| ∧ p.1+2*|p.2| < 16*(L:ℤ) ∧ (2*p.1+|p.2| < 20*(L:ℤ) ∨ |p.2| ≤ 8)
    let hit := fun p : Cell => ∃ r, r ∈ onCells (6*L) ∧ knightNeighbors p r
    ∀ p, D p → ∀ q, knightNeighbors p q → q.2 ≠ 0 → ¬ D q →
      hit p ∨ (hit q ∧ ¬(q ∈ onCells (6*L+1) ∧ q ∉ onCells (6*L)))


/-- In fact the whole zone stays quiet for all times at least 7L. -/
theorem cleared (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
  ∀ j : ℕ,
    let L : ℕ := 2^j
    2 ≤ j →
    (∀ i : ℕ, i ≤ j+2 → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^i+1) ∧ (a,b) ∉ onCells (2^i)) →
      a = 2*↑(2^i:ℕ) ∧ b = ↑(2^i:ℕ)) →
    let D := fun p : Cell =>
      8*(L:ℤ)-8 ≤ p.1 ∧ p.1 ≤ 10*(L:ℤ) ∧
      0 < |p.2| ∧ p.1+2*|p.2| < 16*(L:ℤ) ∧ (2*p.1+|p.2| < 20*(L:ℤ) ∨ |p.2| ≤ 8)
    ∀ t, 7*L ≤ t → ∀ p, D p →
      ¬(p ∈ onCells (t+1) ∧ p ∉ onCells t) := by
  intro j L hj hr D
  let b := 8*(L:ℤ)
  let m := L/4
  let B := fun (n : ℕ) (p : Cell) =>
    D p ∧ p ∈ onCells (6*L+n+1) ∧ p ∉ onCells (6*L+n)
  let H := fun (n : ℕ) (p : Cell) => ∃ q, q ∈ onCells (6*L+n) ∧ knightNeighbors p q
  let seed : List Cell := if j=2 then [(-6,2),(-2,4),(2,2),(2,6)]
      else if j%2=0 then [(-6,2),(-2,4),(2,2)] else [(-6,2),(-2,2),(2,2)]
  have hL : 4 ≤ L := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have he : 4*m = L := by
    have hdiv : 4 ∣ L := pow_dvd_pow (2:ℕ) hj
    exact Nat.mul_div_cancel' hdiv
  have outer (p : Cell) (hp : D p) :
      0 < |p.2| ∧ b-8 ≤ p.1 ∧ p.1 ≤ b+8*(m:ℤ) := by
    unfold D at hp
    unfold b
    omega
  have inner (p : Cell) (lo : b-8 ≤ p.1) (hi : p.1 ≤ b+8*(m:ℤ))
      (py : 0 < |p.2|) (py' : |p.2| ≤ 8) : D p := by
    unfold b at lo hi
    unfold D
    omega
  have start (p : Cell) : B 0 p ↔ (p.1-b,|p.2|) ∈ seed := by
    constructor
    · rintro ⟨hp,hp'⟩
      obtain ⟨l,u,y,z,v⟩ := hp
      by_cases h : |p.2| ≤ 8
      · exact (h2 j hj hr p l u y h).mp hp'
      exact (h1 j hj hr p l u (lt_of_not_ge h) z (v.resolve_right h) hp').elim
    · intro h
      have loc : ∀ q ∈ seed, -8 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 < q.2 ∧ q.2 ≤ 8 := by
        have hs : (seed.all fun q => decide (-8 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 < q.2 ∧ q.2 ≤ 8)) = true := by
          unfold seed
          split_ifs <;> decide
        intro q hq
        exact of_decide_eq_true (List.all_eq_true.mp hs q hq)
      obtain ⟨l,u,y,z⟩ := loc _ h
      dsimp only at l u y z
      have hp := inner p (by omega) (by omega) y z
      exact ⟨hp,(h2 j hj hr p hp.1 hp.2.1 y z).mpr h⟩
  have away (p : Cell) (hp : D p) : p ≠ (0,0) := by
    have e := (outer p hp).1
    rintro rfl
    simp at e
  obtain ⟨emit,mark⟩ := close_board D (6*L) (by omega) away (h4 j hj hr)
  have tests := h3 j hj hr
  dsimp only at tests
  have stop : ∀ p, ¬B L p := by
    by_cases s : j=2
    · rw [if_pos s] at tests
      simp only [seed,if_pos s] at start
      have q := tiny (H:=H) (B:=B) emit mark b
        (fun p hp => ⟨(outer _ hp).1,by have := (outer _ hp).2; omega⟩)
        (fun p l u => inner p (by omega) (by omega)) start tests
      exact quiet_after emit q (by omega)
    · rw [if_neg s] at tests
      have hm : 2 ≤ m := by
        have h : 8 ≤ L :=
          Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ j by omega)
        omega
      have q := sweep (H:=H) (B:=B) emit mark m hm b (decide (j%2=0))
        (fun k => decide (L ≤ 8*k)) outer inner
        (by simpa only [seed,if_neg s,decide_eq_true_eq] using start)
        (by simpa only [b, m, H, L, Nat.add_zero, decide_eq_true_eq] using tests)
      rw [he] at q
      exact q
  intro t ht p hp hb
  have ha : ¬B (t-6*L) p := quiet_after emit stop (by omega) p
  apply ha
  unfold B
  rw [show 6*L+(t-6*L)=t by omega]
  exact ⟨hp,hb⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a319018_R2_H2_R1.H3 := by
  intro h1 h2 h3 h4 j L hj hr x y hx _ hu hy _ hs hd
  apply cleared h1 h2 h3 h4 j hj hr (8*L) (by omega) (x,y)
  dsimp only
  rw [abs_of_pos hy]
  exact ⟨hx,hu,hy,hs,hd⟩

end OMA.R_oeis_a319018_R2_H2_R1_H3_R1

