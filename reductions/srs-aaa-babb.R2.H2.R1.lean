import OMAReductions.R_srs_aaa_babb_R2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Choose

-- Reduction srs-aaa-babb.R2.H2.R1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371158 (marked lineage)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/353618 (gap residues)

/-!
# Periodic choices on two ternary stacks

Read each side outwards from the mark. Store the lengths of the runs
of a modulo three, including both end runs. A stack with h entries
represents a side with h - 1 letters b. The empty stack has no moves.

* A side s is true on the left. A choice b is true for R.
* I is an ordinary split inside one side. The two middle digits are
  reversed on the left because we read that side backwards.
* A pops one zero on the left and two on the right. On the side
  opposite the chosen child it increments the exposed digit and
  puts three zeros back. This side has s = b.
* P reads a list of choices, with arbitrary internal moves before,
  between and after them. The two sides share only the choice list.

A balanced block restores both stack lengths. At length h, surviving
3^h copies of that block gives two equal boundary states. Conversely
a loop through any positive power survives the test. Multiply the two
periods to synchronize loops on the separate sides. Cut between two
successive R choices, then take a primitive root. A single climb can
be rotated to the front. This leaves exactly H1 and H2 below.

Both exclusions remain open. The criterion proves their conjunction
equivalent to the rank requested in the parent reduction.
-/

namespace OMA.R_srs_aaa_babb_R2_H2_R1

open OMA.S_srs_aaa_babb Relation

/-- One climb followed by the full descent. One of the two stacks
must run out for every starting depth, with an explicit time bound. -/
def H1 : Prop :=
  let I (s : Bool) (x y : List (Fin 3)) :=
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v
  let A (s b : Bool) (x y : List (Fin 3)) :=
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v
  let P (s : Bool) (w : List Bool) :=
    w.foldr (fun b (p : List (Fin 3) → List (Fin 3) → Prop) x y =>
      ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ p t y) (ReflTransGen (I s))
  let live (c : List Bool) (s : Bool) :=
    ∃ (x y : List (Fin 3)), P s (List.replicate (3 ^ x.length) c).flatten x y
  ∀ k : ℕ, 2 ≤ k →
    ∃ s, ¬live (List.replicate k true ++ List.replicate (2*k) false) s

/-- Multiple climbs. Cut between consecutive R choices and test
only primitive words with exactly two L choices per R. -/
def H2 : Prop :=
  let I (s : Bool) (x y : List (Fin 3)) :=
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v
  let A (s b : Bool) (x y : List (Fin 3)) :=
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v
  let P (s : Bool) (w : List Bool) :=
    w.foldr (fun b (p : List (Fin 3) → List (Fin 3) → Prop) x y =>
      ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ p t y) (ReflTransGen (I s))
  let live (c : List Bool) (s : Bool) :=
    ∃ (x y : List (Fin 3)), P s (List.replicate (3 ^ x.length) c).flatten x y
  ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
    w.count false = 2 * w.count true →
    (∀ (v : List Bool) (n : ℕ), 2 ≤ n → w ≠ (List.replicate n v).flatten) →
    (∀ i j k, w ≠ List.replicate i true ++ List.replicate j false ++ List.replicate k true) →
    ∃ s, ¬live w s

section Powers

lemma power_add (c : List Bool) (n m : ℕ) :
    (List.replicate (n+m) c).flatten =
      (List.replicate n c).flatten ++ (List.replicate m c).flatten := by
  rw [List.replicate_add, List.flatten_append]

lemma power_mul (c : List Bool) (n m : ℕ) :
    (List.replicate (n*m) c).flatten =
      (List.replicate n (List.replicate m c).flatten).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, power_add, ih, List.replicate_succ' (n := n), List.flatten_append]
    simp

lemma power_stats (c : List Bool) (n : ℕ) (b : Bool) :
    (List.replicate n c).flatten.length = n * c.length ∧
    (List.replicate n c).flatten.count b = n * c.count b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append]
    simp [ih.1, ih.2, Nat.succ_mul]

lemma power_ends {c : List Bool} (hc : c ≠ []) {n : ℕ} (hn : 0 < n) :
    (List.replicate n c).flatten.head? = c.head? ∧
    (List.replicate n c).flatten.getLast? = c.getLast? := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  constructor
  · rw [List.replicate_succ, List.flatten_cons, List.head?_append]
    cases c with
    | nil => contradiction
    | cons => rfl
  · rw [List.replicate_succ', List.flatten_append, List.getLast?_append]
    cases c with
    | nil => contradiction
    | cons => simp [List.getLast?_cons]

lemma root_word (w : List Bool) (hw : w ≠ []) :
    ∃ (c : List Bool) (n : ℕ), 0 < n ∧ c ≠ [] ∧ w = (List.replicate n c).flatten ∧
      ∀ (v : List Bool) (m : ℕ), 2 ≤ m → c ≠ (List.replicate m v).flatten := by
  classical
  let Q (d : ℕ) := ∃ (c : List Bool) (n : ℕ), 0 < n ∧ c ≠ [] ∧
    w = (List.replicate n c).flatten ∧ c.length = d
  have ex : ∃ d, Q d := ⟨w.length, w, 1, by decide, hw, by simp, rfl⟩
  obtain ⟨c, n, hn, hc, e, len⟩ := Nat.find_spec ex
  refine ⟨c, n, hn, hc, e, ?_⟩
  intro v m hm h
  have hv : v ≠ [] := by
    intro hv
    subst v
    apply hc
    apply List.length_eq_zero_iff.mp
    rw [h, (power_stats [] m true).1]
    simp
  have low := Nat.find_min' ex (m := v.length)
    ⟨v, n*m, Nat.mul_pos hn (by omega), hv, by rw [power_mul, ← h, ← e], rfl⟩
  have high : 2 * v.length ≤ c.length := by
    rw [h, (power_stats v m true).1]
    exact Nat.mul_le_mul_right _ hm
  have pos := List.length_pos_iff.mpr hv
  omega

end Powers

section Paths

variable {P : Bool → List Bool → List (Fin 3) → List (Fin 3) → Prop}
  (stay : ∀ s x, P s [] x x)
  (cat : ∀ s u v x y, P s (u ++ v) x y ↔ ∃ z, P s u x z ∧ P s v z y)
  (size : ∀ s w x y, P s w x y →
    if s then y.length + w.count false = x.length + 2 * w.count true
    else y.length + 2 * w.count true = x.length + w.count false)

include stay cat in
lemma laps {s : Bool} {w : List Bool} {x : List (Fin 3)} (p : P s w x x) (k : ℕ) :
    P s (List.replicate k w).flatten x x := by
  induction k with
  | zero => exact stay s x
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, cat]
    exact ⟨x, p, ih⟩

include stay cat in
lemma survive {s : Bool} {w : List Bool} {x : List (Fin 3)} {n : ℕ} (hn : 0 < n)
    (p : P s (List.replicate n w).flatten x x) :
    ∃ a b : List (Fin 3), P s (List.replicate (3 ^ a.length) w).flatten a b := by
  let k := 3 ^ x.length
  have many := laps stay cat p k
  rw [← power_mul] at many
  have h : k ≤ k * n := Nat.le_mul_of_pos_right k hn
  rw [← Nat.add_sub_of_le h, power_add, cat] at many
  obtain ⟨y, q, _⟩ := many
  exact ⟨x, y, q⟩

include cat in
lemma rotate {s : Bool} {u v : List Bool} {x : List (Fin 3)} {n : ℕ} (hn : 0 < n)
    (p : P s (List.replicate n (u ++ v)).flatten x x) :
    ∃ y, P s (List.replicate n (v ++ u)).flatten y y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have shift (k : ℕ) :
      v ++ (List.replicate k (u ++ v)).flatten =
        (List.replicate k (v ++ u)).flatten ++ v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons]
      simp only [List.append_assoc, ih]
  rw [List.replicate_succ, List.flatten_cons, List.append_assoc, cat] at p
  obtain ⟨y, a, b⟩ := p
  refine ⟨y, ?_⟩
  rw [shift] at b
  rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, ← List.append_assoc, cat]
  exact ⟨x, b, a⟩

include stay cat size in
lemma exclude (live : List Bool → Bool → Prop)
    (spec : ∀ w s, live w s ↔
      ∃ x y : List (Fin 3), P s (List.replicate (3 ^ x.length) w).flatten x y)
    (hill : ∀ k : ℕ, 2 ≤ k →
      ∃ s, ¬live (List.replicate k true ++ List.replicate (2*k) false) s)
    (mixed : ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      w.count false = 2 * w.count true →
      (∀ (v : List Bool) (n : ℕ), 2 ≤ n → w ≠ (List.replicate n v).flatten) →
      (∀ i j k, w ≠ List.replicate i true ++ List.replicate j false ++ List.replicate k true) →
      ∃ s, ¬live w s) :
    ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      ∀ x y, P true w x x → P false w y y → False := by
  intro w first last x y left right
  have hw : w ≠ [] := by intro h; rw [h] at first; contradiction
  obtain ⟨c, n, hn, hc, e, prim⟩ := root_word w hw
  subst w
  have ends := power_ends hc hn
  rw [ends.1] at first
  rw [ends.2] at last
  have bal := size true _ _ _ left
  simp only [↓reduceIte, (power_stats c n true).2, (power_stats c n false).2,
    Nat.add_right_inj] at bal
  have eq : c.count false = 2 * c.count true := by
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [bal, Nat.mul_left_comm]
  by_cases one : ∃ i j k, c = List.replicate i true ++ List.replicate j false ++
      List.replicate k true
  · obtain ⟨i, j, k, rfl⟩ := one
    simp [List.count_append, List.count_replicate] at eq
    have hi : 0 < i := by
      by_contra! h
      have z : i = 0 := by omega
      subst i
      cases j with
      | zero =>
        have : k = 0 := by omega
        simp [this] at hc
      | succ j => simp [List.replicate_succ] at first
    have hk : 0 < k := by
      by_contra! h
      have z : k = 0 := by omega
      subst k
      cases j with
      | zero => omega
      | succ j => simp [List.replicate_succ', List.getLast?_append] at last
    obtain ⟨s, hs⟩ := hill (k+i) (by omega)
    apply hs
    rw [spec, show 2 * (k+i) = j by omega, List.replicate_add, List.append_assoc]
    cases s with
    | false =>
      obtain ⟨t, h⟩ := rotate cat hn right
      exact survive stay cat hn h
    | true =>
      obtain ⟨t, h⟩ := rotate cat hn left
      exact survive stay cat hn h
  · obtain ⟨s, hs⟩ := mixed c first last eq prim (fun i j k h => one ⟨i, j, k, h⟩)
    apply hs
    rw [spec]
    cases s
    · exact survive stay cat hn right
    · exact survive stay cat hn left

include stay cat in
lemma boundaries {s : Bool} {w : List Bool} {x y : List (Fin 3)} {n : ℕ}
    (p : P s (List.replicate n w).flatten x y) :
    ∃ f : ℕ → List (Fin 3), f 0 = x ∧
      ∀ i j, i ≤ j → j ≤ n → P s (List.replicate (j-i) w).flatten (f i) (f j) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => x, rfl, ?_⟩
    intro i j h hj
    rw [show j-i = 0 by omega]
    exact stay s x
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, cat] at p
    obtain ⟨z, a, b⟩ := p
    obtain ⟨f, e, hf⟩ := ih b
    refine ⟨fun i => Nat.casesOn i x f, rfl, ?_⟩
    intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => exact stay s x
      | succ j =>
        rw [Nat.sub_zero, List.replicate_succ, List.flatten_cons, cat]
        have q := hf 0 j (by omega) (by omega)
        rw [Nat.sub_zero, e] at q
        exact ⟨z, a, q⟩
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [Nat.succ_sub_succ_eq_sub]
        exact hf i j (by omega) (by omega)

/- A path covering as many blocks as there are stacks has one
more boundary than stacks. The length constraint is needed only
on those boundaries, since intermediate heights can vary. -/
include stay cat size in
lemma pump {s : Bool} {w : List Bool} (bal : w.count false = 2 * w.count true)
    (l : ∃ x y : List (Fin 3), P s (List.replicate (3 ^ x.length) w).flatten x y) :
    ∃ x n, 0 < n ∧ P s (List.replicate n w).flatten x x := by
  obtain ⟨x, y, p⟩ := l
  obtain ⟨f, e, hf⟩ := boundaries stay cat p
  let N := 3 ^ x.length
  have same (i : Fin (N+1)) : (f i).length = x.length := by
    have h := size s _ _ _ (hf 0 i.val (by omega) (by omega))
    rw [Nat.sub_zero, e, (power_stats w i.val false).2, (power_stats w i.val true).2,
      bal, Nat.mul_left_comm i.val 2] at h
    cases s <;> simp at h <;> omega
  let g : Fin (N+1) → List.Vector (Fin 3) x.length := fun i => ⟨f i, same i⟩
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp [N])
  have eq' : f i = f j := congrArg Subtype.val eq
  rcases lt_or_gt_of_ne ne with h | h
  · have q := hf i j (by omega) (by omega)
    rw [eq'] at q
    exact ⟨_, _, by omega, q⟩
  · have q := hf j i (by omega) (by omega)
    rw [eq'] at q
    exact ⟨_, _, by omega, q⟩

/- The two closed paths may have different periods and starting
heights. Only their words need to agree. -/
include stay cat size in
lemma synchronize (ban : ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      ∀ x y, P true w x x → P false w y y → False)
    {w : List Bool} (first : w.head? = some true) (last : w.getLast? = some true)
    (bal : w.count false = 2 * w.count true) :
    ∃ s, ¬∃ x y : List (Fin 3), P s (List.replicate (3 ^ x.length) w).flatten x y := by
  by_contra! h
  obtain ⟨x, n, hn, a⟩ := pump stay cat size bal (h true)
  obtain ⟨y, m, hm, b⟩ := pump stay cat size bal (h false)
  have left := laps stay cat a m
  have right := laps stay cat b n
  rw [← power_mul, Nat.mul_comm m n] at left
  rw [← power_mul] at right
  have ne : w ≠ [] := by intro e; rw [e] at first; contradiction
  have ends := power_ends ne (Nat.mul_pos hn hm)
  exact ban _ (ends.1.trans first) (ends.2.trans last) x y left right

include stay cat size in
lemma necessary (live : List Bool → Bool → Prop)
    (spec : ∀ w s, live w s ↔
      ∃ x y : List (Fin 3), P s (List.replicate (3 ^ x.length) w).flatten x y)
    (ban : ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      ∀ x y, P true w x x → P false w y y → False) :
    (∀ k : ℕ, 2 ≤ k →
      ∃ s, ¬live (List.replicate k true ++ List.replicate (2*k) false) s) ∧
    (∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      w.count false = 2 * w.count true →
      (∀ (v : List Bool) (n : ℕ), 2 ≤ n → w ≠ (List.replicate n v).flatten) →
      (∀ i j k, w ≠ List.replicate i true ++ List.replicate j false ++ List.replicate k true) →
      ∃ s, ¬live w s) := by
  constructor
  · intro k hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k-2, by omega⟩
    let u := List.replicate (i+1) true ++ List.replicate (2*(i+2)) false
    have first : (u ++ [true]).head? = some true := by simp [u, List.replicate_succ]
    have last : (u ++ [true]).getLast? = some true := by simp
    have bal : (u ++ [true]).count false = 2 * (u ++ [true]).count true := by
      simp [u, List.count_append, List.count_replicate]
    obtain ⟨s, neg⟩ := synchronize stay cat size ban first last bal
    refine ⟨s, ?_⟩
    intro h
    rw [spec] at h
    have ratio :
        (List.replicate (i+2) true ++ List.replicate (2*(i+2)) false).count false =
        2 * (List.replicate (i+2) true ++ List.replicate (2*(i+2)) false).count true := by
      simp [List.count_append, List.count_replicate]
    obtain ⟨x, n, hn, p⟩ := pump stay cat size ratio h
    have e : List.replicate (i+2) true ++ List.replicate (2*(i+2)) false = [true] ++ u := by
      rw [List.replicate_succ (n := i+1)]
      rfl
    rw [e] at p
    obtain ⟨y, q⟩ := rotate cat hn p
    exact neg (survive stay cat hn q)
  · intro w first last bal _ _
    obtain ⟨s, h⟩ := synchronize stay cat size ban first last bal
    exact ⟨s, fun p => h ((spec w s).mp p)⟩

lemma bounded (n : ℕ) :
    ∃ t : Finset (List (Fin 3)), ∀ x : List (Fin 3), x.length ≤ n → x ∈ t := by
  classical
  let pool (m : ℕ) :=
    Finset.univ.image (fun v : List.Vector (Fin 3) m => v.val)
  refine ⟨(Finset.range (n+1)).biUnion pool, ?_⟩
  intro x h
  refine Finset.mem_biUnion.mpr ⟨x.length, Finset.mem_range.mpr (by omega), ?_⟩
  exact Finset.mem_image.mpr ⟨⟨x, rfl⟩, Finset.mem_univ _, rfl⟩

lemma last_bit (u v : List Bool) (b : Bool) :
    (u ++ v).getLast?.getD b = v.getLast?.getD (u.getLast?.getD b) := by
  rw [List.getLast?_append]
  cases v.getLast? <;> rfl

/- Count reachable pairs with last choice R. The initial pair counts
when the incoming bit is true. It disappears after a strict choice. -/
include stay cat size in
lemma rank (ban : ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      ∀ x y, P true w x x → P false w y y → False) :
    ∃ (f : List (Fin 3) → List (Fin 3) → Bool → ℕ),
      ∀ w x y u v, P true w x u → P false w y v → ∀ b : Bool,
      f u v (w.getLast?.getD b) ≤ f x y b ∧
      (b = true → w.head? = some true → f u v (w.getLast?.getD b) < f x y b) := by
  classical
  choose pool mem using bounded
  let F (n : ℕ) (x y : List (Fin 3)) (b : Bool) :=
    ((pool n).product (pool n)).filter fun z =>
      ∃ w : List Bool, w.getLast?.getD b = true ∧ P true w x z.1 ∧ P false w y z.2
  refine ⟨fun x y b => (F (x.length + y.length) x y b).card, ?_⟩
  intro w x y u v left right b
  have balance : u.length + v.length = x.length + y.length := by
    have l := size true w x u left
    have r := size false w y v right
    simp only [↓reduceIte, Bool.false_eq_true] at l r
    omega
  dsimp only
  rw [balance]
  let n := x.length + y.length
  have sub : F n u v (w.getLast?.getD b) ⊆ F n x y b := by
    intro z hz
    obtain ⟨m, q, last, l, r⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨m, w ++ q, ?_, ?_, ?_⟩
    · rwa [last_bit]
    · exact (cat ..).mpr ⟨u, left, l⟩
    · exact (cat ..).mpr ⟨v, right, r⟩
  refine ⟨Finset.card_le_card sub, ?_⟩
  intro hb first
  subst b
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset sub).mpr
  refine ⟨(x,y), Finset.mem_filter.mpr ⟨?_, [], rfl, stay true x, stay false y⟩, ?_⟩
  · exact Finset.mem_product.mpr ⟨mem _ _ (by dsimp [n]; omega), mem _ _ (by dsimp [n]; omega)⟩
  · intro hz
    obtain ⟨q, e, l, r⟩ := (Finset.mem_filter.mp hz).2
    rw [← last_bit] at e
    have start : (w ++ q).head? = some true := by rw [List.head?_append, first]; rfl
    have last : (w ++ q).getLast? = some true := by
      cases h : w ++ q with
      | nil => rw [h] at start; contradiction
      | cons a t =>
        rw [h, List.getLast?_cons] at e
        rw [List.getLast?_cons]
        exact congrArg some (show t.getLast?.getD a = true from e)
    exact ban _ start last x y ((cat ..).mpr ⟨u, left, l⟩) ((cat ..).mpr ⟨v, right, r⟩)

end Paths

section Transfer

variable {I : Bool → List (Fin 3) → List (Fin 3) → Prop}
  {A : Bool → Bool → List (Fin 3) → List (Fin 3) → Prop}
  {P : Bool → List Bool → List (Fin 3) → List (Fin 3) → Prop}
  (nil : ∀ s x y, P s [] x y ↔ ReflTransGen (I s) x y)
  (cons : ∀ s b w x y, P s (b :: w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ P s w t y)

include nil cons in
lemma split (s : Bool) (u v : List Bool) (x y : List (Fin 3)) :
    P s (u ++ v) x y ↔ ∃ z, P s u x z ∧ P s v z y := by
  induction u generalizing x with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun h => ⟨x, (nil ..).mpr .refl, h⟩
    · rintro ⟨z, a, b⟩
      have e := (nil ..).mp a
      cases v with
      | nil => exact (nil ..).mpr (e.trans ((nil ..).mp b))
      | cons d w =>
        obtain ⟨i, j, l, f, r⟩ := (cons ..).mp b
        exact (cons ..).mpr ⟨i, j, e.trans l, f, r⟩
  | cons d u ih =>
    rw [List.cons_append, cons]
    constructor
    · rintro ⟨i, j, l, f, r⟩
      obtain ⟨z, a, b⟩ := (ih j).mp r
      exact ⟨z, (cons ..).mpr ⟨i, j, l, f, a⟩, b⟩
    · rintro ⟨z, a, b⟩
      obtain ⟨i, j, l, f, r⟩ := (cons ..).mp a
      exact ⟨i, j, l, f, (ih j).mpr ⟨z, r, b⟩⟩

include nil cons in
lemma depth (keep : ∀ s x y, I s x y → y.length = x.length)
    (jump : ∀ s b x y, A s b x y →
      y.length + (if s then 1 else 2) = x.length + (if b = s then 3 else 0))
    (s : Bool) (w : List Bool) (x y : List (Fin 3)) (p : P s w x y) :
    if s then y.length + w.count false = x.length + 2 * w.count true
    else y.length + 2 * w.count true = x.length + w.count false := by
  have same : ∀ a b, ReflTransGen (I s) a b → b.length = a.length := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ e ih => exact (keep s _ _ e).trans ih
  induction w generalizing x with
  | nil => simp [same _ _ ((nil ..).mp p)]
  | cons b w ih =>
    obtain ⟨z, t, l, a, r⟩ := (cons ..).mp p
    have h := same _ _ l
    have j := jump _ _ _ _ a
    have d := ih _ r
    cases s <;> cases b <;> simp at j d ⊢ <;> omega

include nil cons in
lemma from_rank (E : Bool → Word → List (Fin 3))
    (project : ∀ s x y, Step x y → ReflTransGen (I s) (E s x) (E s y))
    (choice : ∀ (b : Bool) (u v : Word),
      A true b (E true (u ++ [1])) (E true (if b then u ++ [0,1,1,1] else u)) ∧
      A false b (E false (1::1::v)) (E false (if b then v else 1::1::1::0::v)))
    (f : List (Fin 3) → List (Fin 3) → Bool → ℕ)
    (descent : ∀ w x y u v, P true w x u → P false w y v → ∀ b : Bool,
      f u v (w.getLast?.getD b) ≤ f x y b ∧
      (b = true → w.head? = some true → f u v (w.getLast?.getD b) < f x y b)) :
    OMA.R_srs_aaa_babb_R2.H2 := by
  let g (x y : Word) := f (E true x) (E false y)
  have marked (d : Bool) (u v : Word) (b : Bool) :
      let a := g (if d then u ++ [0,1,1,1] else u) (if d then v else 1::1::1::0::v) d
      a ≤ g (u ++ [1]) (1::1::v) b ∧
      (b = true → d = true → a < g (u ++ [1]) (1::1::v) b) := by
    have edge (s : Bool) (x y : List (Fin 3)) (h : A s d x y) : P s [d] x y :=
      (cons ..).mpr ⟨x, y, .refl, h, (nil ..).mpr .refl⟩
    obtain ⟨a, c⟩ := choice d u v
    apply And.intro
    · exact (descent _ _ _ _ _ (edge _ _ _ a) (edge _ _ _ c) b).1
    · intro hb hd
      exact (descent _ _ _ _ _ (edge _ _ _ a) (edge _ _ _ c) b).2 hb (congrArg some hd)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x y h u b
    constructor
    · exact (descent [] _ (E false u) _ (E false u) ((nil ..).mpr (project true x y h))
        ((nil ..).mpr .refl) b).1
    · exact (descent [] (E true u) _ (E true u) _ ((nil ..).mpr .refl)
        ((nil ..).mpr (project false x y h)) b).1
  · exact fun u v b => (marked false u v b).1
  · exact fun u v => (marked true u v false).1
  · exact fun u v => (marked true u v true).2 rfl rfl

include nil cons in
lemma no_loop (D : Bool → List (Fin 3) → Word)
    (unpack : ∀ s x y, I s x y → ReflTransGen Step (D s x) (D s y))
    (choice : ∀ b x y u v, A true b x u → A false b y v →
      ∃ a c : Word, D true x = a ++ [1] ∧ D false y = 1::1::c ∧
        ReflTransGen Step (if b then a ++ [0,1,1,1] else a) (D true u) ∧
        ReflTransGen Step (if b then c else 1::1::1::0::c) (D false v))
    (exists_rank : OMA.R_srs_aaa_babb_R2.H2) :
    ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      ∀ x y, P true w x x → P false w y y → False := by
  obtain ⟨g, weak, left, right, strict⟩ := exists_rank
  have side {a b : Word} (p : ReflTransGen Step a b) (u : Word) (d : Bool) :
      g b u d ≤ g a u d ∧ g u b d ≤ g u a d := by
    induction p with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | tail _ e ih =>
      have h := weak _ _ e u d
      exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩
  have transport (s : Bool) {x y : List (Fin 3)} (p : ReflTransGen (I s) x y) :
      ReflTransGen Step (D s x) (D s y) := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (unpack _ _ _ e)
  let f (x y : List (Fin 3)) := g (D true x) (D false y)
  have both {x y u v : List (Fin 3)} (p : ReflTransGen (I true) x u)
      (q : ReflTransGen (I false) y v) (b : Bool) : f u v b ≤ f x y b :=
    (side (transport true p) _ b).1.trans (side (transport false q) _ b).2
  have descent : ∀ w x y u v, P true w x u → P false w y v → ∀ b : Bool,
      f u v (w.getLast?.getD b) ≤ f x y b ∧
      (b = true → w.head? = some true → f u v (w.getLast?.getD b) < f x y b) := by
    intro w x y u v l r b
    induction w generalizing x y b with
    | nil =>
      refine ⟨both ((nil ..).mp l) ((nil ..).mp r) b, ?_⟩
      intro _ h
      contradiction
    | cons d w ih =>
      obtain ⟨i, j, li, a, lo⟩ := (cons ..).mp l
      obtain ⟨k, m, ri, c, ro⟩ := (cons ..).mp r
      obtain ⟨p, q, ei, ek, el, er⟩ := choice _ _ _ _ _ a c
      have pre := both li ri b
      unfold f at pre
      rw [ei, ek] at pre
      have post : f j m d ≤ g (if d then p ++ [0,1,1,1] else p)
          (if d then q else 1::1::1::0::q) d :=
        (side el _ d).1.trans (side er _ d).2
      have tail := (ih _ _ lo ro d).1
      rw [List.getLast?_cons]
      constructor
      · apply le_trans (tail.trans post)
        apply le_trans _ pre
        cases d
        · exact left p q b
        · cases b
          · exact right p q
          · exact (strict p q).le
      · intro hb hd
        have ed : d = true := Option.some.inj hd
        subst d
        subst b
        exact lt_of_le_of_lt (tail.trans post) ((strict p q).trans_le pre)
  intro w first last x y l r
  have h := (descent _ _ _ _ _ l r true).2 rfl first
  rw [last] at h
  exact lt_irrefl _ h

end Transfer

section Letters

variable {I : Bool → List (Fin 3) → List (Fin 3) → Prop}
  {A : Bool → Bool → List (Fin 3) → List (Fin 3) → Prop}
  (inner : ∀ s x y, I s x y ↔
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v)
  (act : ∀ s b x y, A s b x y ↔
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v)

/- A triple deletion is invisible. An internal split changes four
consecutive digits and does not depend on the more distant gaps. -/
include inner act in
lemma encode :
    ∃ E : Bool → Word → List (Fin 3),
      (∀ s x y, Step x y → ReflTransGen (I s) (E s x) (E s y))
      ∧ (∀ (b : Bool) (u v : Word),
      A true b (E true (u ++ [1])) (E true (if b then u ++ [0,1,1,1] else u)) ∧
      A false b (E false (1::1::v)) (E false (if b then v else 1::1::1::0::v))) := by
  let inc : List (Fin 3) → List (Fin 3)
    | [] => []
    | d :: v => (d+1) :: v
  let add (b : Fin 2) (x : List (Fin 3)) := if b = 0 then inc x else 0 :: x
  let f (w : Word) := w.foldr add [0]
  have fz (w : Word) : f (0::w) = inc (f w) := rfl
  have fo (w : Word) : f (1::w) = 0 :: f w := rfl
  have head (w : Word) : ∃ d v, f w = d :: v := by
    induction w with
    | nil => exact ⟨0, [], rfl⟩
    | cons b w ih =>
      obtain ⟨d, v, e⟩ := ih
      rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
      · rw [fz, e]; exact ⟨d+1, v, rfl⟩
      · exact ⟨0, f w, rfl⟩
  have prepend (s : Bool) {x y : List (Fin 3)} (h : I s x y) (b : Fin 2) :
      I s (add b x) (add b y) := by
    obtain ⟨u, a, d, v, rfl, rfl⟩ := (inner ..).mp h
    apply (inner ..).mpr
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
    · cases u with
      | nil => exact ⟨[], a+1, d, v, rfl, rfl⟩
      | cons i u => exact ⟨(i+1)::u, a, d, v, rfl, rfl⟩
    · exact ⟨0::u, a, d, v, rfl, rfl⟩
  have before (s : Bool) (x y : Word) (h : ReflTransGen (I s) (f x) (f y)) (u : Word) :
      ReflTransGen (I s) (f (u ++ x)) (f (u ++ y)) := by
    induction u with
    | nil => exact h
    | cons b u ih =>
      exact ReflTransGen.lift (p := I s) (add b) (fun _ _ e => prepend s e b) _ _ ih
  have erase (s : Bool) (w : Word) : ReflTransGen (I s) (f (0::0::0::w)) (f w) := by
    obtain ⟨d, v, e⟩ := head w
    rw [fz, fz, fz, e]
    have r : d+1+1+1 = d := by
      rcases show d = 0 ∨ d = 1 ∨ d = 2 by omega with rfl | rfl | rfl <;> rfl
    simp only [inc, r]
    exact .refl
  have grow (s : Bool) (w : Word) :
      ReflTransGen (I s) (f (if s then 1::1::0::1::w else 1::0::1::1::w))
        (f (0::1::1::1::0::w)) := by
    obtain ⟨d, v, e⟩ := head w
    apply ReflTransGen.single
    apply (inner ..).mpr
    refine ⟨[], 0, d, v, ?_, ?_⟩
    · cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, fz, fo, e] <;> rfl
    · rw [fz, fo, fo, fo, fz, e]; rfl
  refine ⟨fun s w => f (if s then w.reverse else w), ?_, ?_⟩
  · rintro s _ _ ⟨u, v, l, r, e, rfl, rfl⟩
    simp [rules] at e
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases s <;>
      simp only [List.reverse_append, List.append_assoc, Bool.false_eq_true, ↓reduceIte]
    · exact before false _ _ (erase false v) u
    · exact before true _ _ (erase true u.reverse) v.reverse
    · exact before false _ _ (grow false v) u
    · exact before true _ _ (grow true u.reverse) v.reverse
  · intro b u v
    obtain ⟨a, p, g⟩ := head u.reverse
    obtain ⟨d, q, h⟩ := head v
    constructor
    · apply (act ..).mpr
      refine ⟨a, p, ?_, ?_⟩
      · simp [List.reverse_append, fo, g]
      · cases b <;> simp [List.reverse_append, fo, fz, g, inc]
    · apply (act ..).mpr
      refine ⟨d, q, ?_, ?_⟩
      · simp [fo, h]
      · cases b <;> simp [fo, fz, h, inc]

/- Decoding puts an extra b at the far end of each stack. This
retains the exterior digit and makes concatenation literal. -/
include inner act in
lemma decode :
    ∃ D : Bool → List (Fin 3) → Word,
      (∀ s x y, I s x y → ReflTransGen Step (D s x) (D s y))
      ∧ (∀ b x y u v, A true b x u → A false b y v →
      ∃ a c : Word, D true x = a ++ [1] ∧ D false y = 1::1::c ∧
        ReflTransGen Step (if b then a ++ [0,1,1,1] else a) (D true u) ∧
        ReflTransGen Step (if b then c else 1::1::1::0::c) (D false v)) := by
  let run (d : Fin 3) : Word := List.replicate d.val 0
  let f (x : List (Fin 3)) := x.flatMap fun d => run d ++ [1]
  let orient (s : Bool) (w : Word) := if s then w.reverse else w
  let R (s : Bool) (x y : Word) := ReflTransGen Step (orient s x) (orient s y)
  have triple (s : Bool) (u v : Word) : R s (u ++ [0,0,0] ++ v) (u ++ v) := by
    apply ReflTransGen.single
    cases s
    · exact ⟨u, v, [0,0,0], [], by simp [rules], rfl, by simp [orient]⟩
    · refine ⟨v.reverse, u.reverse, [0,0,0], [], by simp [rules], ?_, ?_⟩ <;>
        simp [orient, List.append_assoc]
  have grow (s : Bool) (u v : Word) :
      R s (u ++ (if s then [1,1,0,1] else [1,0,1,1]) ++ v)
        (u ++ [0,1,1,1,0] ++ v) := by
    apply ReflTransGen.single
    cases s
    · exact ⟨u, v, [1,0,1,1], [0,1,1,1,0], by simp [rules], rfl, rfl⟩
    · refine ⟨v.reverse, u.reverse, [1,0,1,1], [0,1,1,1,0], by simp [rules], ?_, ?_⟩ <;>
        simp [orient, List.append_assoc]
  have inc (s : Bool) (u v : Word) (d : Fin 3) :
      R s (u ++ 0 :: (run d ++ v)) (u ++ (run (d+1) ++ v)) := by
    rcases show d = 0 ∨ d = 1 ∨ d = 2 by omega with rfl | rfl | rfl
    · exact .refl
    · exact .refl
    · have z := triple s u v
      rw [List.append_assoc] at z
      exact z
  have cross (a : Fin 3) (v : Word) : run a ++ 0 :: v = 0 :: (run a ++ v) := by
    rcases show a = 0 ∨ a = 1 ∨ a = 2 by omega with rfl | rfl | rfl <;> rfl
  have simplify (s : Bool) (u : Word) (d : Fin 3) (v : List (Fin 3)) :
      R s (u ++ 0 :: f (d :: v)) (u ++ f ((d+1) :: v)) := by
    simpa only [f, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      using inc s u (1 :: f v) d
  refine ⟨fun s x => orient s (f x), ?_, ?_⟩
  · intro s x y h
    obtain ⟨u, a, d, v, rfl, rfl⟩ := (inner ..).mp h
    have one := grow s (f u ++ run a) (f (d::v))
    have two := inc s (f u) (1::1::1::0::f (d::v)) a
    have three := simplify s (f u ++ run (a+1) ++ [1,1,1]) d v
    have source :
        f (u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v) =
        f u ++ run a ++ (if s then [1,1,0,1] else [1,0,1,1]) ++ f (d::v) := by
      cases s <;> simp [f, List.append_assoc, show run 0 = [] from rfl,
        show run 1 = [0] from rfl]
    have dest :
        f (u ++ (a+1) :: 0 :: 0 :: (d+1) :: v) =
        f u ++ run (a+1) ++ [1,1,1] ++ f ((d+1)::v) := by
      simp [f, List.append_assoc, show run 0 = [] from rfl]
    dsimp only
    rw [source, dest]
    apply ReflTransGen.trans one
    simp only [R, List.append_assoc, List.cons_append, List.nil_append, cross] at two three ⊢
    exact two.trans three
  · intro b x y u v l r
    obtain ⟨a, p, rfl, rfl⟩ := (act ..).mp l
    obtain ⟨d, q, rfl, rfl⟩ := (act ..).mp r
    refine ⟨(f (a::p)).reverse, f (d::q), ?_, ?_, ?_, ?_⟩
    · change (1 :: f (a::p)).reverse = _
      rw [List.reverse_cons]
    · rfl
    · cases b
      · exact .refl
      · have z := simplify true [1,1,1] a p
        change ReflTransGen Step ((f (a::p)).reverse ++ [0,1,1,1])
          (orient true ([1,1,1] ++ f ((a+1)::p)))
        have e : (f (a::p)).reverse ++ [0,1,1,1] = orient true ([1,1,1] ++ 0 :: f (a::p)) :=
          by simp [orient]
        rw [e]
        exact z
    · cases b
      · exact simplify false [1,1,1] d q
      · exact .refl

end Letters

/-- The two exclusions are also necessary. A failed exclusion would
give a closed marked trace by pumping each stack independently. -/
lemma criterion : OMA.R_srs_aaa_babb_R2.H2 ↔ H1 ∧ H2 := by
  let I (s : Bool) (x y : List (Fin 3)) :=
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v
  let A (s b : Bool) (x y : List (Fin 3)) :=
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v
  let P (s : Bool) (w : List Bool) :=
    w.foldr (fun b (p : List (Fin 3) → List (Fin 3) → Prop) x y =>
      ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ p t y) (ReflTransGen (I s))
  let live (c : List Bool) (s : Bool) :=
    ∃ (x y : List (Fin 3)), P s (List.replicate (3 ^ x.length) c).flatten x y
  have inner : ∀ s x y, I s x y ↔
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v := by
    intro s x y
    rfl
  have act : ∀ s b x y, A s b x y ↔
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v := by
    intro s b x y
    rfl
  have nil (s x y) : P s [] x y ↔ ReflTransGen (I s) x y := Iff.rfl
  have cons (s b w x y) : P s (b :: w) x y ↔
      ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ P s w t y := Iff.rfl
  have spec (w s) : live w s ↔
      ∃ x y : List (Fin 3), P s (List.replicate (3 ^ x.length) w).flatten x y := Iff.rfl
  have stay : ∀ s x, P s [] x x := fun s x => (nil s x x).mpr .refl
  have cat := split nil cons
  have keep (s x y) (p : I s x y) : y.length = x.length := by
    obtain ⟨u, a, d, v, rfl, rfl⟩ := p
    simp
  have jump (s b x y) (p : A s b x y) :
      y.length + (if s then 1 else 2) = x.length + (if b = s then 3 else 0) := by
    obtain ⟨d, v, rfl, rfl⟩ := p
    cases s <;> cases b <;> simp
  have size := depth nil cons keep jump
  constructor
  · intro r
    obtain ⟨D, unpack, choices⟩ := decode inner act
    have ban := no_loop nil cons D unpack choices r
    exact necessary stay cat size live spec ban
  · rintro ⟨h, m⟩
    have ban := exclude stay cat size live spec h m
    obtain ⟨f, hf⟩ := rank stay cat size ban
    obtain ⟨E, project, choices⟩ := encode inner act
    exact from_rank nil cons E project choices f hf

theorem main : H1 → H2 → OMA.R_srs_aaa_babb_R2.H2 := by
  exact fun h m => criterion.mpr ⟨h, m⟩

end OMA.R_srs_aaa_babb_R2_H2_R1
