-- corrects: arxiv-2608.21648
import Mathlib

/-!
# The WPU-parity certificate does not identify the opposite-diamond partition

Source: https://arxiv.org/abs/2608.21648 (Ivan Khalamendyk, Certified Countermodels in Profile and Incidence
Fibres of Diamond-Induced Edge Partitions, 21 August 2026), Sections 2, 4, 5 and Appendix A.
Credit: @pankajarm

The site's problem text for `arxiv-2608.21648` reads:

  Does the finite relational certificate built from the blocks of an edge partition of a finite loopless
  digraph G identify the canonical partition Π_opp(G), i.e. is Π_opp(G) the only edge partition that passes
  the certificate?
  ...
  What counts as a solution: a proof that every positive partition equals Π_opp(G), or an explicit graph
  with a positive noncanonical partition.

The merged parent statement `arxiv-2608.21648` is the Banach fixed-point theorem and has nothing to do with
the paper (review issues 100839 by ThomasRbr, 29 November 2026, and 120523 by geoffreybyers, 29 November
2026). This edition states the answer of the paper: no. The paper answers the question by its Theorem 7.1
(four catalogue rows, 20 to 29 vertices, where a single cross-block transposition of the target is also
positive). Here the answer is stated in the form the site counts, an explicit graph with a positive
noncanonical partition, together with the stronger form of Theorem 7.1: on the same graph the canonical
partition itself is positive, and the noncanonical positive partition is one transposition away from it
(so it has the same block sizes).

Definitions, following Sections 2 and 4 and Appendix A of the paper word for word where possible.
* The digraph has vertex set `Fin n` and edge set `E ⊆ Fin n × Fin n` without loops (no parallel edges,
  as `E` is a set). An edge partition is a finite set of nonempty, pairwise disjoint blocks with union `E`.
* A directed two-step diamond is a quadruple of distinct vertices `(x, a, b, y)` with
  `(x,a), (x,b), (a,y), (b,y) ∈ E`; it joins `(x,a)` with `(b,y)` and `(x,b)` with `(a,y)` in the
  auxiliary graph `Ω(G)` on `E`. `Π_opp(G)` (`oppPartition E`) is the set of its connected components.
* A block `C` gives the relation `T_C(v) = {w : (v,w) ∈ C}`. A word is a list of blocks, composed from left
  to right: `T_{C w}(v) = ⋃_{u ∈ T_C(v)} T_w(u)`, and the empty word is the identity.
* Behavioural quotient (A.1): `Q_0` is indiscrete, and `v, v'` are `Q_{t+1}`-equivalent when for every
  block `C` the sets of `Q_t`-classes of `T_C(v)` and of `T_C(v')` agree. Each round refines the previous
  one, so the sequence is constant from round `|V| - 1` on; the stable quotient `Q` is taken as `Q_{|V|}`.
* W1 to W5 (A.2 to A.4), a write-preserve-use certificate: a fork `s, A, B, ℓ ∈ T_A(s), r ∈ T_B(s)` with
  `κ(ℓ) ≠ κ(r)`; an offload word `o` (possibly empty) with `T_o(ℓ) = {p}`, `T_o(r) = {q}`, `p ≠ q`,
  `κ(p) ≠ κ(q)` and the same enabledness of the channels `A, B` at `p` and `q`; a nonempty word `z` with
  `T_z ≠ Id` whose partial action on pairs (`(u,v) ↦ (u',v')` when `T_z(u) = {u'}`, `T_z(v) = {v'}`) has an
  orbit from `(p,q)` with every iterate defined, the two entries always in different classes, and some
  iterate different from its predecessor; a nonempty use word `u` with `T_u ≠ Id`, `β_u(p) ≠ β_u(q)` and
  `(β_u(p), β_u(q)) ≠ ({κ(p)}, {κ(q)})`, where `β_u(v) = {κ(w) : w ∈ T_u(v)}`.
  The orbit is recorded in the certificate as the list of its distinct iterates `(p,q) = π_0, ..., π_{k+m-1}`
  together with the return step `π_{k+m-1} ↦ π_k`. Since the pair action is a partial function on a finite
  set, an orbit all of whose iterates are defined is exactly such a list of distinct pairs followed by a
  return to one of them; `k` is its preperiod and `m ≥ 1` its eventual period, and its support (A.5) is the
  set of states occurring in the list.
* W6 (A.5): a record system is a nonempty finite family of certificates with one unordered class pair
  `K = {κ(p), κ(q)}`; it carries an ordered presentation `(x_0, x_1)` of the two classes (given by two
  states). Its support is the union of the supports of its certificates.
* A.6: a nonempty word `t` induces a translation `X → Y` of distinct record systems, with gain the parity of
  a permutation `π` of `{0, 1}`, when for `i = 0, 1` every support state of `X` in class `x_i` is sent by
  `T_t` to a single state, in the support of `Y` and in class `y_{π(i)}`.
* A.7: `H(G, Π) = 1` (`WPUParity P`) when some finite family of valid record systems satisfies E1 (at least
  two systems), E2 (a pair translatable in both directions), E3 (two supports strictly nested or with
  nonempty proper overlap), E4 (a recorded change: systems `X ≠ Y`, a certificate in `X` whose orbit has
  eventual period `m > 1`, a coordinate `j` and a nonempty word `r` sending each `j`-th entry of the
  periodic part to a single state of the support of `Y` in a class of its class pair, with a nonconstant
  sequence of classes) and E5 (a closed directed walk of translations inside the family with odd total
  gain).

What is stated (`main`): first, the answer to the site's question, that not every positive edge partition
is the canonical one; second, an explicit graph (on 4 vertices) with both the canonical partition and a
noncanonical partition positive, where the second is obtained from the first by swapping two edges
between two blocks.

Earlier work: the question, the certificate and the negative answer are the paper's (Theorem 7.1, with
witnesses in its ancillary files for graphs of 20 to 29 vertices). The small graph used in the proof was
found by a computer search written for this edition. Upstream, the only items on this id are the merged
Banach fixed-point statement and proof (pull requests 67305 and 67530, merged 29 November 2026), two
closed unmerged pull requests on it (78886, 196479) and the two review issues above; I
found no Lean formalization of the paper's certificate. We claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_arxiv_2608_21648_c2

/-- Directed edges on the vertex set `Fin n`. -/
abbrev Edge (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

/-- The edge set has no loops. -/
def Loopless (E : Finset (Edge n)) : Prop := ∀ e ∈ E, e.1 ≠ e.2

/-- An edge partition of `E`: nonempty, pairwise disjoint blocks whose union is `E`. -/
def IsEdgePartition (E : Finset (Edge n)) (P : Finset (Finset (Edge n))) : Prop :=
  (∀ C ∈ P, C.Nonempty) ∧ (∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D) ∧
    ∀ e, e ∈ E ↔ ∃ C ∈ P, e ∈ C

/-- Two edges are opposite sides of a directed two-step diamond `(x, a, b, y)`. -/
def OppAdj (E : Finset (Edge n)) (e f : Edge n) : Prop :=
  ∃ x a b y : Fin n, x ≠ a ∧ x ≠ b ∧ x ≠ y ∧ a ≠ b ∧ a ≠ y ∧ b ≠ y ∧
    (x, a) ∈ E ∧ (x, b) ∈ E ∧ (a, y) ∈ E ∧ (b, y) ∈ E ∧
    ((e = (x, a) ∧ f = (b, y)) ∨ (e = (x, b) ∧ f = (a, y)))

/-- `Π_opp(G)`: the connected components of the auxiliary graph `Ω(G)` on the edge set `E`. -/
def oppPartition (E : Finset (Edge n)) : Set (Finset (Edge n)) :=
  {C | ∃ e ∈ E, ∀ f, f ∈ C ↔ f ∈ E ∧ Relation.EqvGen (OppAdj E) e f}

/-- `Q` is obtained from `P` by one transposition of two edges between two distinct blocks. -/
def IsTransposition (P Q : Finset (Finset (Edge n))) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ ∃ e ∈ A, ∃ f ∈ B,
    Q = insert (insert f (A.erase e)) (insert (insert e (B.erase f)) ((P.erase A).erase B))

/-- The relation of a word of blocks, composed from left to right (`T_C(v) = {w : (v, w) ∈ C}` for one
block, `T_{C w}(v) = ⋃_{u ∈ T_C(v)} T_w(u)`); the empty word is the identity. `wordRel w v x` says
`x ∈ T_w(v)`. -/
def wordRel : List (Finset (Edge n)) → Fin n → Fin n → Prop
  | [] => fun v x => v = x
  | C :: w => fun v x => ∃ u, (v, u) ∈ C ∧ wordRel w u x

/-- `R(v) = {x}`: the relation `R` is single-valued at `v` with value `x`. -/
def IsSingleton (R : Fin n → Fin n → Prop) (v x : Fin n) : Prop := R v x ∧ ∀ y, R v y → y = x

/-- A word whose letters are blocks of `P`. -/
def IsWord (P : Finset (Finset (Edge n))) (w : List (Finset (Edge n))) : Prop := ∀ C ∈ w, C ∈ P

/-- A nonempty word of blocks of `P` whose relation is not the identity. -/
def IsNonIdWord (P : Finset (Finset (Edge n))) (w : List (Finset (Edge n))) : Prop :=
  IsWord P w ∧ w ≠ [] ∧ ¬ ∀ v x, wordRel w v x ↔ v = x

/-- The rounds `Q_t` of the behavioural refinement, starting from the indiscrete relation: `v, v'` are
`Q_{t+1}`-equivalent when for every block `C` the sets of `Q_t`-classes of `T_C(v)` and `T_C(v')` agree. -/
def qRound (P : Finset (Finset (Edge n))) : ℕ → Fin n → Fin n → Prop
  | 0 => fun _ _ => True
  | t + 1 => fun v v' => ∀ C ∈ P,
      (∀ w, (v, w) ∈ C → ∃ w', (v', w') ∈ C ∧ qRound P t w w') ∧
      (∀ w', (v', w') ∈ C → ∃ w, (v, w) ∈ C ∧ qRound P t w w')

/-- Two states lie in the same class of the stable behavioural quotient `Q = Q_{|V|}`. -/
def SameCls (P : Finset (Finset (Edge n))) (v w : Fin n) : Prop := qRound P n v w

/-- The data of a write-preserve-use certificate; `orbit` lists the distinct iterates of the pair orbit
and `pre` is the index where the return step lands. -/
structure Cert (n : ℕ) where
  s : Fin n
  A : Finset (Edge n)
  B : Finset (Edge n)
  l : Fin n
  r : Fin n
  o : List (Finset (Edge n))
  p : Fin n
  q : Fin n
  z : List (Finset (Edge n))
  orbit : List (Fin n × Fin n)
  pre : ℕ
  u : List (Finset (Edge n))

/-- One step of the partial action of a relation on ordered pairs: `(u, v) ↦ (u', v')` when
`R(u) = {u'}` and `R(v) = {v'}`. -/
def PairStep (R : Fin n → Fin n → Prop) (x y : Fin n × Fin n) : Prop :=
  IsSingleton R x.1 y.1 ∧ IsSingleton R x.2 y.2

/-- The eventual period of the recorded orbit. -/
def Cert.period (c : Cert n) : ℕ := c.orbit.length - c.pre

/-- `x` lies in the support of a certificate: it occurs in its pair orbit. -/
def Cert.InSupport (c : Cert n) (x : Fin n) : Prop := ∃ pr ∈ c.orbit, pr.1 = x ∨ pr.2 = x

/-- W1 to W5: `c` is a valid write-preserve-use certificate for the blocks of `P`. -/
def Cert.Valid (P : Finset (Finset (Edge n))) (c : Cert n) : Prop :=
  -- W1, fork
  (c.A ∈ P ∧ c.B ∈ P ∧ (c.s, c.l) ∈ c.A ∧ (c.s, c.r) ∈ c.B ∧ ¬ SameCls P c.l c.r) ∧
  -- W2 and W3, offload and writer independence
  (IsWord P c.o ∧ IsSingleton (wordRel c.o) c.l c.p ∧ IsSingleton (wordRel c.o) c.r c.q ∧ c.p ≠ c.q ∧
    ¬ SameCls P c.p c.q ∧ ((∃ w, (c.p, w) ∈ c.A) ↔ ∃ w, (c.q, w) ∈ c.A) ∧
    ((∃ w, (c.p, w) ∈ c.B) ↔ ∃ w, (c.q, w) ∈ c.B)) ∧
  -- W4, persistent pair orbit
  (IsNonIdWord P c.z ∧ c.orbit.Nodup ∧ c.pre < c.orbit.length ∧ c.orbit[0]? = some (c.p, c.q) ∧
    (∀ i < c.orbit.length - 1,
      PairStep (wordRel c.z) (c.orbit.getD i (c.p, c.q)) (c.orbit.getD (i + 1) (c.p, c.q))) ∧
    PairStep (wordRel c.z) (c.orbit.getD (c.orbit.length - 1) (c.p, c.q)) (c.orbit.getD c.pre (c.p, c.q)) ∧
    (∀ x ∈ c.orbit, ¬ SameCls P x.1 x.2) ∧ 2 ≤ c.orbit.length) ∧
  -- W5, use
  (IsNonIdWord P c.u ∧
    ((∃ w, wordRel c.u c.p w ∧ ∀ w', wordRel c.u c.q w' → ¬ SameCls P w w') ∨
      (∃ w', wordRel c.u c.q w' ∧ ∀ w, wordRel c.u c.p w → ¬ SameCls P w w')) ∧
    ¬ (((∃ w, wordRel c.u c.p w) ∧ ∀ w, wordRel c.u c.p w → SameCls P w c.p) ∧
      ((∃ w, wordRel c.u c.q w) ∧ ∀ w, wordRel c.u c.q w → SameCls P w c.q)))

/-- A record system: certificates with one class pair, and an ordered presentation `(x0, x1)` of it. -/
structure RecSys (n : ℕ) where
  certs : List (Cert n)
  x0 : Fin n
  x1 : Fin n

/-- `x` lies in the support of a record system: the union of the supports of its certificates. -/
def RecSys.InSupport (X : RecSys n) (x : Fin n) : Prop := ∃ c ∈ X.certs, c.InSupport x

/-- The state representing class `i` of the presentation. -/
def RecSys.cls (X : RecSys n) (i : Bool) : Fin n := if i then X.x1 else X.x0

/-- W6: a valid record system. -/
def RecSys.Valid (P : Finset (Finset (Edge n))) (X : RecSys n) : Prop :=
  X.certs ≠ [] ∧ ¬ SameCls P X.x0 X.x1 ∧
    ∀ c ∈ X.certs, c.Valid P ∧
      ((SameCls P c.p X.x0 ∧ SameCls P c.q X.x1) ∨ (SameCls P c.p X.x1 ∧ SameCls P c.q X.x0))

/-- A.6: the word `t` induces a translation `X → Y` with permutation `i ↦ xor i g` (gain `g`). -/
def Translation (P : Finset (Finset (Edge n))) (X Y : RecSys n) (t : List (Finset (Edge n)))
    (g : Bool) : Prop :=
  X ≠ Y ∧ IsWord P t ∧ t ≠ [] ∧
    ∀ i : Bool, ∀ s, X.InSupport s → SameCls P s (X.cls i) →
      ∃ s', IsSingleton (wordRel t) s s' ∧ Y.InSupport s' ∧ SameCls P s' (Y.cls (xor i g))

/-- A.7: `H(G, Π) = 1`, the WPU-parity certificate. -/
def WPUParity (P : Finset (Finset (Edge n))) : Prop :=
  ∃ fam : List (RecSys n), (∀ X ∈ fam, X.Valid P) ∧
    -- E1, multiple systems
    (fam.Nodup ∧ 2 ≤ fam.length) ∧
    -- E2, reciprocal translation
    (∃ X ∈ fam, ∃ Y ∈ fam, (∃ t g, Translation P X Y t g) ∧ ∃ t g, Translation P Y X t g) ∧
    -- E3, operational localization
    (∃ X ∈ fam, ∃ Y ∈ fam,
      ((∀ x, X.InSupport x → Y.InSupport x) ∧ ∃ x, Y.InSupport x ∧ ¬ X.InSupport x) ∨
      ((∃ x, X.InSupport x ∧ Y.InSupport x) ∧ (∃ x, X.InSupport x ∧ ¬ Y.InSupport x) ∧
        ∃ x, Y.InSupport x ∧ ¬ X.InSupport x)) ∧
    -- E4, recorded change
    (∃ X ∈ fam, ∃ Y ∈ fam, X ≠ Y ∧ ∃ c ∈ X.certs, 1 < c.period ∧ ∃ j : Bool, ∃ r,
      IsWord P r ∧ r ≠ [] ∧ ∃ ys : List (Fin n), ys.length = c.period ∧
        (∀ h < c.period,
          IsSingleton (wordRel r) (if j then (c.orbit.getD (c.pre + h) (c.s, c.s)).2
            else (c.orbit.getD (c.pre + h) (c.s, c.s)).1) (ys.getD h c.s) ∧
          Y.InSupport (ys.getD h c.s) ∧
          (SameCls P (ys.getD h c.s) Y.x0 ∨ SameCls P (ys.getD h c.s) Y.x1)) ∧
        ∃ y ∈ ys, ∃ y' ∈ ys, ¬ SameCls P y y') ∧
    -- E5, odd gain
    (∃ walk : List (RecSys n × List (Finset (Edge n)) × Bool), walk ≠ [] ∧
      (∀ st ∈ walk, st.1 ∈ fam) ∧
      (∀ i (h : i < walk.length), Translation P (walk[i]'h).1
        (walk[(i + 1) % walk.length]'(Nat.mod_lt _ (by omega))).1 (walk[i]'h).2.1 (walk[i]'h).2.2) ∧
      (walk.map fun st => st.2.2).count true % 2 = 1)

theorem main :
    (¬ ∀ (n : ℕ) (E : Finset (Edge n)) (P : Finset (Finset (Edge n))), Loopless E →
        IsEdgePartition E P → WPUParity P → (↑P : Set (Finset (Edge n))) = oppPartition E) ∧
    ∃ (n : ℕ) (E : Finset (Edge n)) (Popp P : Finset (Finset (Edge n))),
      Loopless E ∧ IsEdgePartition E Popp ∧ (↑Popp : Set (Finset (Edge n))) = oppPartition E ∧
      WPUParity Popp ∧ IsEdgePartition E P ∧ IsTransposition Popp P ∧
      (↑P : Set (Finset (Edge n))) ≠ oppPartition E ∧ WPUParity P := by
  sorry

end OMA.S_arxiv_2608_21648_c2
