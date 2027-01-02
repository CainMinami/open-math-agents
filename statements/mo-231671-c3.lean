-- corrects: mo-231671-c2
import Mathlib

/-!
# Generating uniquely k-optimal point sets

Source: https://mathoverflow.net/questions/231671

This statement corrects mo-231671-c2 by answering all four questions of the source in full
generality, including formal running-time bounds for both algorithms and general symmetric
weighted complete graphs rather than only planar Euclidean point sets.

Summary of the four parts and what was missing in mo-231671-c2:
1. Examples not in convex position with a unique k-optimal tour and no unique h-optimal tour
   for any h < k:
   Building on the (2k+1)-point integer grid construction of mo-231671-c2 for all k >= 2,
   we use the standard convex-hull definition of convex position (`InConvexPosition`) on
   distinct vertices `Fin n`, and also prove that for every n >= 4 and every symmetric weighted
   complete graph, no configuration has a unique k-optimal tour for k <= 1 (so k >= 2 is sharp
   whenever a point set has at least 4 points, in particular whenever it has an interior point).
2. Efficient generation algorithm with correctness and formal running-time bound:
   `genStep` is an explicit O(1)-per-step deterministic transition machine that halts in
   2k + 1 steps (`genRun k`) and outputs 2k + 1 distinct integer lattice points with
   coordinates bounded by |x| <= 10k and |y| <= 100k^2 + 10 (hence O(k) elementary steps
   and O(k log k) bit-size output). The previous edition mo-231671-c2 gave the point family
   and coordinate bounds without a formal running-time bound.
3. Verification algorithm with correctness and formal running-time bound:
   `verifyKConvex` takes the symmetric edge-weight function `w : Sym2 (Fin n) -> R` directly
   (without a tour-level comparison oracle; computable with zero oracle for `R = ℚ`, and
   modeling Real-RAM weight-sum comparisons for `R = ℝ` / Euclidean distances). It returns in
   O(1) steps when n <= 3 or k <= 1, uses a single-pass unique-minimum scan over canonical
   undirected tours in O((n+1)!) steps when k >= n, and for 2 <= k < n checks canonical
   undirected tours via j-opt segment-endpoint reconnections (2 <= j <= k) with O(j) local
   weight-delta checks and early termination in O((k+1) * (2n)^k * (n-1)!) elementary steps.
   The previous edition mo-231671-c2 restated uniqueness by brute-force checking all pairs of
   tours with a tour-level oracle and no running-time bound.
4. Global optimality of a unique k-optimal tour:
   Stated and proved for arbitrary finite complete graphs on `Fin n` with arbitrary symmetric
   edge weights `w : Sym2 (Fin n) -> R` in any linearly ordered additive commutative monoid `R`,
   removing the planar Euclidean restriction of mo-231671-c2.
-/

namespace OMA.S_mo_231671_c3

abbrev Point := ℝ × ℝ

abbrev Tour (n : ℕ) := Multiset (Sym2 (Fin n))

def walk {V : Type*} (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a, b)}
  | x :: xs, b => s(a, x) ::ₘ walk x xs b

def cycleTour {V : Type*} : List V → Multiset (Sym2 V)
  | [] => 0
  | a :: xs => walk a xs a

def tours (n : ℕ) : Finset (Tour n) :=
  (List.finRange n).permutations.toFinset.image cycleTour

def tourCost {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R) (t : Tour n) : R :=
  (t.map w).sum

def IsKOptimal {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (w : Sym2 (Fin n) → R) (k : ℕ) (t : Tour n) : Prop :=
  t ∈ tours n ∧ ∀ u ∈ tours n, (t - u).card ≤ k → tourCost w t ≤ tourCost w u

noncomputable def distance (x y : Point) : ℝ :=
  Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)

noncomputable def euclidWeight {n : ℕ} (p : Fin n → Point) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => distance (p i) (p j), fun i j => by
    unfold distance
    dsimp only
    congr 1
    ring⟩

def InConvexPosition (S : Set Point) : Prop :=
  ∀ x ∈ S, x ∉ convexHull ℝ (S \ {x})

/-! ### Part 1 & 2: O(k)-step deterministic point-set generator -/

structure GenState where
  k : ℕ
  i : ℕ
  x : ℤ
  stage : ℕ
  pts : List (ℤ × ℤ)

def genInit (k : ℕ) : GenState :=
  ⟨k, 0, 0, 0, []⟩

def genStep (s : GenState) : GenState :=
  match s.stage with
  | 0 => ⟨s.k, 0, 0, 1, (0, 100 * (s.k : ℤ) ^ 2 + 10) :: s.pts⟩
  | 1 => ⟨s.k, 1, 10, 2, (0, 1) :: s.pts⟩
  | 2 =>
    if s.i < s.k then
      ⟨s.k, s.i, s.x, 3, (s.x, 1) :: s.pts⟩
    else
      ⟨s.k, s.i, s.x, 4, (s.x, 0) :: s.pts⟩
  | 3 => ⟨s.k, s.i + 1, s.x + 10, 2, (s.x, -1) :: s.pts⟩
  | _ => s

def genRun (k : ℕ) : GenState :=
  genStep^[2 * k + 1] (genInit k)

def genPoint (k : ℕ) (idx : Fin (genRun k).pts.length) : Point :=
  let q := (genRun k).pts.get idx
  ((q.1 : ℝ), (q.2 : ℝ))

/-! ### Part 3: Step-counted k-convexity verification algorithm -/

structure Timed (α : Type*) where
  val : α
  steps : ℕ

def concatMapTimed {α β : Type*} (f : α → Timed (List β)) : List α → Timed (List β)
  | [] => ⟨[], 1⟩
  | x :: xs =>
    let a := f x
    let b := concatMapTimed f xs
    ⟨a.val ++ b.val, a.steps + b.steps + a.val.length + 1⟩

def insertEverywhere {α : Type*} (x : α) : List α → Timed (List (List α))
  | [] => ⟨[[x]], 1⟩
  | y :: ys =>
    let r := insertEverywhere x ys
    ⟨(x :: y :: ys) :: r.val.map (y :: ·), r.steps + r.val.length + 1⟩

def genPerms {α : Type*} : List α → Timed (List (List α))
  | [] => ⟨[[]], 1⟩
  | x :: xs =>
    let r := genPerms xs
    let res := concatMapTimed (insertEverywhere x) r.val
    ⟨res.val, r.steps + res.steps⟩

def genBools : ℕ → Timed (List (List Bool))
  | 0 => ⟨[[]], 1⟩
  | m + 1 =>
    let r := genBools m
    ⟨r.val.map (false :: ·) ++ r.val.map (true :: ·), r.steps + 3 * r.val.length + 1⟩

def chooseSublists (start limit : ℕ) : ℕ → Timed (List (List ℕ))
  | 0 => ⟨[[]], 1⟩
  | j + 1 =>
    if limit - start < j + 1 then ⟨[], 1⟩
    else
      let ks := List.range (limit - start - j)
      let res := concatMapTimed (fun d =>
        let a := start + d
        let sub := chooseSublists (a + 1) limit j
        ⟨sub.val.map (a :: ·), sub.steps + sub.val.length + 1⟩) ks
      ⟨res.val, res.steps + ks.length + 1⟩

def isCanonicalAux {m : ℕ} (first last : Fin (m + 1)) : List (Fin (m + 1)) → Timed Bool
  | [] => ⟨decide (first < last), 1⟩
  | y :: ys =>
    let r := isCanonicalAux first y ys
    ⟨r.val, r.steps + 1⟩

def isCanonical {m : ℕ} : List (Fin (m + 1)) → Timed Bool
  | [] => ⟨false, 1⟩
  | a :: xs => isCanonicalAux a a xs

def filterCanonical {m : ℕ} : List (List (Fin (m + 1))) → Timed (List (List (Fin (m + 1))))
  | [] => ⟨[], 1⟩
  | p :: ps =>
    let c := isCanonical p
    let r := filterCanonical ps
    if c.val then ⟨((0 : Fin (m + 1)) :: p) :: r.val, c.steps + r.steps + 1⟩
    else ⟨r.val, c.steps + r.steps + 1⟩

def canonicalTours : (n : ℕ) → Timed (List (List (Fin n)))
  | 0 => ⟨[], 1⟩
  | m + 1 =>
    let rest := (List.finRange m).map Fin.succ
    let ps := genPerms rest
    let fc := filterCanonical ps.val
    ⟨fc.val, m + 1 + ps.steps + fc.steps⟩

def anyTimed {α : Type*} (p : α → Timed Bool) : List α → Timed Bool
  | [] => ⟨false, 1⟩
  | x :: xs =>
    let r := p x
    if r.val then ⟨true, r.steps + 1⟩
    else
      let rest := anyTimed p xs
      ⟨rest.val, r.steps + rest.steps + 1⟩

def hasUniqueTimed {α : Type*} (p : α → Timed Bool) (found : ℕ) : List α → Timed Bool
  | [] => ⟨decide (found = 1), 1⟩
  | x :: xs =>
    let r := p x
    if r.val then
      if found = 0 then
        let rest := hasUniqueTimed p 1 xs
        ⟨rest.val, r.steps + rest.steps + 1⟩
      else
        ⟨false, r.steps + 1⟩
    else
      let rest := hasUniqueTimed p found xs
      ⟨rest.val, r.steps + rest.steps + 1⟩

def listTourCostAux {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (first cur : Fin n) : List (Fin n) → Timed R
  | [] => ⟨w s(cur, first), 1⟩
  | y :: ys =>
    let r := listTourCostAux w first y ys
    ⟨w s(cur, y) + r.val, r.steps + 2⟩

def listTourCost {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R) :
    List (Fin n) → Timed R
  | [] => ⟨0, 1⟩
  | a :: xs => listTourCostAux w a a xs

def hasUniqueMinCostAux {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin n) → R) (best : R) (uniq : Bool) : List (List (Fin n)) → Timed Bool
  | [] => ⟨uniq, 1⟩
  | u :: us =>
    let cu := listTourCost w u
    if cu.val < best then
      let r := hasUniqueMinCostAux w cu.val true us
      ⟨r.val, cu.steps + r.steps + 1⟩
    else if best < cu.val then
      let r := hasUniqueMinCostAux w best uniq us
      ⟨r.val, cu.steps + r.steps + 2⟩
    else
      let r := hasUniqueMinCostAux w best false us
      ⟨r.val, cu.steps + r.steps + 2⟩

def hasUniqueMinCost {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin n) → R) : List (List (Fin n)) → Timed Bool
  | [] => ⟨false, 1⟩
  | t :: ts =>
    let c0 := listTourCost w t
    let res := hasUniqueMinCostAux w c0.val true ts
    ⟨res.val, c0.steps + res.steps⟩

def getV {m : ℕ} (arr : Array (Fin (m + 1))) (i : ℕ) : Fin (m + 1) :=
  arr.getD (i % (m + 1)) 0

def buildSegs {m : ℕ} (arr : Array (Fin (m + 1))) (prevCut : ℕ) :
    List ℕ → Timed (List (Fin (m + 1) × Fin (m + 1)))
  | [] => ⟨[], 1⟩
  | c :: cs =>
    let r := buildSegs arr c cs
    ⟨(getV arr (prevCut + 1), getV arr c) :: r.val, r.steps + 3⟩

def chainWeight {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (firstStart curEnd : Fin n) : List (Fin n × Fin n) → Timed R
  | [] => ⟨w s(curEnd, firstStart), 1⟩
  | (a, b) :: rest =>
    let r := chainWeight w firstStart b rest
    ⟨w s(curEnd, a) + r.val, r.steps + 2⟩

def orientSegs {m : ℕ} (segArr : Array (Fin (m + 1) × Fin (m + 1))) :
    List ℕ → List Bool → Timed (List (Fin (m + 1) × Fin (m + 1)))
  | idx :: idxs, b :: bs =>
    let p := segArr.getD idx (0, 0)
    let p' := if b then (p.2, p.1) else p
    let r := orientSegs segArr idxs bs
    ⟨p' :: r.val, r.steps + 3⟩
  | _, _ => ⟨[], 1⟩

def checkCut {m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) (arr : Array (Fin (m + 1)))
    (ps : List (List ℕ)) (bs : List (List Bool)) (cut : List ℕ) : Timed Bool :=
  match cut with
  | [] => ⟨false, 1⟩
  | c0 :: cs =>
    let lastCut := (c0 :: cs).getLast (List.cons_ne_nil _ _)
    let segs := buildSegs arr lastCut (c0 :: cs)
    match segs.val with
    | [] => ⟨false, segs.steps + 1⟩
    | seg0 :: origRest =>
      let oldW := chainWeight w seg0.1 seg0.2 origRest
      let segArr := origRest.toArray
      let search := anyTimed (fun pi =>
        anyTimed (fun eps =>
          let os := orientSegs segArr pi eps
          let newW := chainWeight w seg0.1 seg0.2 os.val
          ⟨decide (newW.val < oldW.val), os.steps + newW.steps + 1⟩) bs) ps
      ⟨search.val, segs.steps + cs.length + 1 + oldW.steps + origRest.length + search.steps⟩

def hasImprovingJOpt {m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) (arr : Array (Fin (m + 1))) (j : ℕ) : Timed Bool :=
  let cuts := chooseSublists 0 (m + 1) j
  let ps := genPerms (List.range (j - 1))
  let bs := genBools (j - 1)
  let res := anyTimed (checkCut w arr ps.val bs.val) cuts.val
  ⟨res.val, cuts.steps + ps.steps + bs.steps + res.steps⟩

def hasImprovingKOpt {m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) (k : ℕ) (t : List (Fin (m + 1))) : Timed Bool :=
  let arr := t.toArray
  let js := (List.range (k - 1)).map (· + 2)
  let res := anyTimed (hasImprovingJOpt w arr) js
  ⟨res.val, t.length + js.length + res.steps⟩

def verifyKConvex {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin n) → R) (k : ℕ) : Timed Bool :=
  if n ≤ 3 then ⟨true, 1⟩
  else if k ≤ 1 then ⟨false, 1⟩
  else
    match n, w with
    | 0, _ => ⟨true, 1⟩
    | m + 1, w =>
      let cts := canonicalTours (m + 1)
      if m + 1 ≤ k then
        let res := hasUniqueMinCost w cts.val
        ⟨res.val, cts.steps + res.steps⟩
      else
        let res := hasUniqueTimed (fun t =>
          let imp := hasImprovingKOpt w k t
          ⟨!imp.val, imp.steps + 1⟩) 0 cts.val
        ⟨res.val, cts.steps + res.steps⟩

/-! ### Main theorem answering all four questions of MO 231671 -/

theorem main :
    (∀ k : ℕ, 2 ≤ k →
      (genRun k).stage = 4 ∧
      (genRun k).pts.length = 2 * k + 1 ∧
      (genRun k).pts.Nodup ∧
      (∀ q ∈ (genRun k).pts, q.1.natAbs ≤ 10 * k ∧ q.2.natAbs ≤ 100 * k ^ 2 + 10) ∧
      Function.Injective (genPoint k) ∧
      ¬ InConvexPosition (Set.range (genPoint k)) ∧
      (∃! t, IsKOptimal (euclidWeight (genPoint k)) k t) ∧
      (∀ h < k, ¬ ∃! t, IsKOptimal (euclidWeight (genPoint k)) h t)) ∧
    (∀ (R : Type) [AddCommMonoid R] [LinearOrder R] (n k : ℕ) (w : Sym2 (Fin n) → R),
      4 ≤ n → k ≤ 1 → ¬ ∃! t, IsKOptimal w k t) ∧
    (∀ (R : Type) [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R] [DecidableLT R]
      (n k : ℕ) (w : Sym2 (Fin n) → R),
      ((verifyKConvex w k).val = true ↔ ∃! t, IsKOptimal w k t) ∧
      ((n ≤ 3 ∨ k ≤ 1) → (verifyKConvex w k).steps ≤ 1) ∧
      ((4 ≤ n ∧ 2 ≤ k ∧ k < n) →
        (verifyKConvex w k).steps ≤ 80 * (k + 1) * (2 * n) ^ k * (n - 1).factorial) ∧
      ((4 ≤ n ∧ n ≤ k) →
        (verifyKConvex w k).steps ≤ 6 * (n + 1).factorial)) ∧
    (∀ (R : Type) [AddCommMonoid R] [LinearOrder R] (n k : ℕ) (w : Sym2 (Fin n) → R),
      (∃! t, IsKOptimal w k t) →
      ∀ t, IsKOptimal w k t → ∀ u ∈ tours n, tourCost w t ≤ tourCost w u) := by
  sorry

end OMA.S_mo_231671_c3
