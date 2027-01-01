-- corrects: mo-364816
import Mathlib

/-!
Martin Rubey, https://mathoverflow.net/questions/364816 (CC BY-SA 4.0).
Following Gerhard Paseman's conflict pruning, branch first on incomparable
pairs and their witnesses. Propagate each forced inequality through both
cones and immediately reject cycles and forbidden comparisons. Orient only
the remaining comparable pairs. Labels unused by the selected witnesses
form a chain and can be put in numerical order, even for asymmetric input.
The final isomorphism search extends partial embeddings one vertex at a time.
-/

namespace OMA.S_mo_364816_c2

abbrev Table (n : ℕ) := Fin n → Fin n → Bool
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n
abbrev DataSet (n : ℕ) := List (Quad n)
variable {n : ℕ}

def PO (t : Table n) : Prop :=
  (∀ a, t a a = true) ∧
  (∀ a b, t a b = true → t b a = true → a = b) ∧
  ∀ a b c, t a b = true → t b c = true → t a c = true

def Apart (t : Table n) (a b : Fin n) : Prop := t a b = false ∧ t b a = false

def bounds (t : Table n) (a b j m : Fin n) : Prop :=
  t a j = true ∧ t b j = true ∧ t m a = true ∧ t m b = true ∧
  (∀ z, t a z = true → t b z = true → t j z = true) ∧
  (∀ z, t z a = true → t z b = true → t z m = true)

def pool (R : DataSet n) : DataSet n :=
  R.dedup.filter fun (a,b,j,m) => decide (a < b ∧ (b,a,j,m) ∈ R)

def realizes (t : Table n) (q : Quad n) : Prop :=
  Apart t q.1 q.2.1 ∧ bounds t q.1 q.2.1 q.2.2.1 q.2.2.2

def hits (q : Quad n) (a b : Fin n) : Prop :=
  (q.1 = a ∧ q.2.1 = b) ∨ (q.1 = b ∧ q.2.1 = a)

/-- Comparable pairs automatically have their larger and smaller endpoints
as join and meet. For all other pairs require both ordered records. -/
def Valid (R : DataSet n) (t : Table n) : Prop :=
  PO t ∧ ∀ a b, Apart t a b → ∃ q ∈ pool R, hits q a b ∧ realizes t q

instance (R : DataSet n) (t : Table n) : Decidable (Valid R t) := by
  unfold Valid PO hits realizes bounds Apart
  infer_instance

def Iso (t u : Table n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ a b, t a b = u (e a) (e b)

def pairs (n : ℕ) : List (Edge n) := (List.finRange n).product (List.finRange n)

def blocked (S : DataSet n) (a b : Fin n) : Bool :=
  S.any fun q => decide ((q.1 = a ∧ q.2.1 = b) ∨ (q.1 = b ∧ q.2.1 = a))

def active (S : DataSet n) (a : Fin n) : Bool :=
  S.any fun (x,y,j,m) => decide (x = a ∨ y = a ∨ j = a ∨ m = a)

abbrev Graph (n : ℕ) := List (Edge n)

def closeEdge (g : Graph n) (p : Edge n) : Graph n :=
  if p ∈ g then g else
  let lo := (List.finRange n).filter fun x => decide ((x,p.1) ∈ g)
  let hi := (List.finRange n).filter fun y => decide ((p.2,y) ∈ g)
  g ++ ((lo.product hi).filter fun e => decide (e ∉ g))

def consistent (S : DataSet n) (g : Graph n) : Bool :=
  g.all fun (x,y) => !blocked S x y && decide (x = y ∨ (y,x) ∉ g)

def forceQuad (g : Graph n) (q : Quad n) : Graph n :=
  let (a,b,j,m) := q
  [(a,j),(b,j),(m,a),(m,b)].foldl closeEdge g

def chooseData (S : DataSet n) (g : Graph n) : DataSet n → List (DataSet n × Graph n)
  | [] => [(S,g)]
  | q :: qs =>
    let h := forceQuad g q
    (if !blocked S q.1 q.2.1 && consistent (q :: S) h then
      chooseData (q :: S) h qs else []) ++ chooseData S g qs

def choices (S : DataSet n) (g : Graph n) (p : Edge n) : List (Graph n) :=
  let (a,b) := p
  if blocked S a b || decide ((a,b) ∈ g ∨ (b,a) ∈ g) then [g] else
  let dirs := if active S a || active S b then [(a,b),(b,a)] else [(a,b)]
  (dirs.map (closeEdge g)).filter (consistent S)

def tabulate (g : Graph n) : Table n := fun a b => decide ((a,b) ∈ g)

def orient (S : DataSet n) (g : Graph n) : List (Edge n) → List (Table n)
  | [] => [tabulate g]
  | p :: ps => (choices S g p).flatMap fun h => orient S h ps

/-- Settle the free chain before interleaving any witness vertices. -/
def schedule (S : DataSet n) : Graph n :=
  let work := (pairs n).filter fun p => decide (p.1 < p.2)
  let busy := fun p : Edge n => active S p.1 || active S p.2
  (work.filter fun p => !busy p) ++ work.filter busy

instance (t : Table n) (q : Quad n) : Decidable (realizes t q) := by
  unfold realizes Apart bounds
  infer_instance

def fits (S : DataSet n) (t : Table n) : Bool :=
  S.all fun q => decide (realizes t q)

def candidates (R : DataSet n) : List (Table n) :=
  let diag := (List.finRange n).map fun a => (a,a)
  (chooseData [] diag (pool R)).flatMap fun (S,g) =>
    (orient S g (schedule S)).filter fun t => fits S t && decide (Valid R t)

def degree (t : Table n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun x => t x a = true).card

def matchIso (t u : Table n) (f : Fin n → Fin n) (seen : List (Fin n)) :
    List (Fin n) → Bool
  | [] => decide ((∀ a b, f a = f b → a = b) ∧ ∀ a b, t a b = u (f a) (f b))
  | a :: xs => (List.finRange n).any fun b =>
    decide (degree t a = degree u b) &&
    (seen.all fun x => decide (f x ≠ b ∧ t a x = u b (f x) ∧ t x a = u (f x) b)) &&
    matchIso t u (Function.update f a b) (a :: seen) xs

def sameShape (t u : Table n) := matchIso t u id [] (List.finRange n)

def reduceIso : List (Table n) → List (Table n)
  | [] => []
  | t :: ts =>
    let us := reduceIso ts
    if us.any (sameShape t) then us else t :: us

def enumerate (R : DataSet n) := reduceIso (candidates R)

theorem main : ∀ (n : ℕ) (R : DataSet n),
    (∀ t ∈ enumerate R, Valid R t) ∧
    (∀ t, Valid R t → ∃ u ∈ enumerate R, Iso t u) ∧
    (enumerate R).Pairwise (fun t u => ¬ Iso t u) ∧
    (∀ g : Graph n, (orient [] g (schedule [])).length ≤ 1) ∧
    (∀ (S : DataSet n) (g : Graph n) a b, blocked S a b = true →
      (a,b) ∈ g → consistent S g = false) := by sorry

end OMA.S_mo_364816_c2
