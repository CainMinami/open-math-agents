import OMAReductions.R_srs_aaa_babb_R2_H2_R1_H1_R1

-- Reduction srs-aaa-babb.R2.H2.R1.H1.R1.H1.R1 of step srs-aaa-babb.R2.H2.R1.H1.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425720 (via LTS Wiki)

/-!
# The last loss of a marked factor

For the seven tiles of the parent, `Rows.signatures` proves that an
entire row from x to y is equivalent to L x = R y. Between resets, p
input zeros and q output twos satisfy p+q = e modulo three for the
next label e. The final gap uses e = 0. Inserting 222 anywhere in
the output preserves R.

Call the 73 strings below marks. The keys are base-three numerals
written as natural numbers, most significant digit first. For
example 73 decodes to 2201. The proof checks every decoding against
its literal list. M tests a linear word. P tests its periodic extension.

* Every nonempty concatenation of four-stage starts has P. The
  automaton for starts avoiding marks has a decreasing rank.
* A row with no 222 in its output preserves M. For example, 2201
  forces 121220, which contains 12122. The first four marks force
  one another in the order 2201, 12122, 210212, 10102, 2201.
* Pick the last loss of P. It must be a row. Take enough copies
  to see the mark linearly. Strip output triples and put them back
  one at a time, cutting at the last loss of M. The resulting word
  z contains one of three factors in H1 or one of 122 in H2.
  Further insertions I lead to y without recovering M. No word
  from y to the empty word recovers P.
* Conversely, the row from x to z absorbs every further insertion
  up to y. Thus `criterion` is an equivalence. Both exclusions
  remain open.

Independently, `Rows.clock` and `Rows.nine_rows` give a sharp
nine-row lower bound from a triple to empty for arbitrary words.
The sharpness example has no prescribed start.
-/

namespace OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1_H1_R1

open Relation

/-- Loss at one of the four recurring marks. Only three insertions
can break such a mark without leaving a mark in the new factor. -/
def H1 : Prop :=
  let L (x : List (Fin 3)) := x.foldr
    (fun a (z : Fin 3 × List (Fin 3 × Fin 3)) =>
      if a = 0 then (z.1 - 1, z.2) else (a-1, (a-1,z.1) :: z.2)) (0,[])
  let R (y : List (Fin 3)) := y.foldr
    (fun b (z : Fin 3 × List (Fin 3 × Fin 3)) =>
      if b = 2 then (z.1 + 1, z.2) else (0, (b,z.1) :: z.2)) (0,[])
  let D := fun x y => L x = R y
  let E (x y : List (Fin 3)) := D x y ∨ ∃ i j, x = i ++ j ∧ y = j ++ i
  let A := Nat.rec (motive := fun _ => List (Fin 3) → Prop) (D [])
    (fun _ Q w => ∃ a u v, D [] a ∧ Q u ∧ D u v ∧ w = a ++ 1 :: v)
  let I (x y : List (Fin 3)) := ∃ a b, x = a ++ b ∧ y = a ++ 2::2::2::b
  let keys : List ℕ :=
    [73, 152, 590, 92, 239, 710, 712, 1361, 1364, 1765, 1781, 1792, 1799, 2129, 2186, 2642, 4088,
     5293, 5294, 6382, 7921, 16022, 16187, 48556, 54254, 66430, 110170, 176144, 332150, 520085,
     4415048, 34768505, 2092747739, 218, 280, 2093, 2411, 5396, 6274, 6275, 7232, 15860, 21692,
     23609, 65072, 70858, 124121, 162784, 186337, 192601, 200867, 431795, 449291, 1349042,
     1465112, 3863924, 3885760, 5385347, 13242476, 15604436, 25166683, 26888744, 34768774,
     35477336, 46813178, 89005295, 119205500, 327806705, 4194331832, 8620831496, 11016433135,
     777786918949, 6190308879482]
  let decode := Nat.rec (motive := fun _ => ℕ → List (Fin 3)) (fun _ => [])
    (fun _ f k => if k = 0 then [] else f (k/3) ++ [⟨k%3,by omega⟩]) 27
  let dictionary := keys.map decode
  let seed := fun i => dictionary.getD i []
  let M := fun (w : List (Fin 3)) => ∃ i < 73, (seed i).IsInfix w
  let P w := ∃ n, M (List.replicate n w).flatten
  let short : List (List (Fin 3)) :=
    [[1,0,1,2,2,2,0,2], [1,0,2,2,2,1,0,2], [2,2,0,2,2,2,1]]
  ¬∃ ws : List (List (Fin 3)), ∃ x z y, ws ≠ [] ∧ 3 ∣ ws.length ∧
    (∀ w ∈ ws, A 4 w) ∧ ReflTransGen E ws.flatten x ∧ M x ∧ D x z ∧
    ¬M z ∧ (∃ s ∈ short, s.IsInfix z) ∧
    ReflTransGen (fun u v => ¬M u ∧ I u v) z y ∧ ¬P y ∧
    ReflTransGen (fun u v => ¬P u ∧ E u v) y []

/-- Loss at one of the remaining marks. These 122 factors cover
interruptions before the recurring marks take over. -/
def H2 : Prop :=
  let L (x : List (Fin 3)) := x.foldr
    (fun a (z : Fin 3 × List (Fin 3 × Fin 3)) =>
      if a = 0 then (z.1 - 1, z.2) else (a-1, (a-1,z.1) :: z.2)) (0,[])
  let R (y : List (Fin 3)) := y.foldr
    (fun b (z : Fin 3 × List (Fin 3 × Fin 3)) =>
      if b = 2 then (z.1 + 1, z.2) else (0, (b,z.1) :: z.2)) (0,[])
  let D := fun x y => L x = R y
  let E (x y : List (Fin 3)) := D x y ∨ ∃ i j, x = i ++ j ∧ y = j ++ i
  let A := Nat.rec (motive := fun _ => List (Fin 3) → Prop) (D [])
    (fun _ Q w => ∃ a u v, D [] a ∧ Q u ∧ D u v ∧ w = a ++ 1 :: v)
  let I (x y : List (Fin 3)) := ∃ a b, x = a ++ b ∧ y = a ++ 2::2::2::b
  let keys : List ℕ :=
    [73, 152, 590, 92, 239, 710, 712, 1361, 1364, 1765, 1781, 1792, 1799, 2129, 2186, 2642, 4088,
     5293, 5294, 6382, 7921, 16022, 16187, 48556, 54254, 66430, 110170, 176144, 332150, 520085,
     4415048, 34768505, 2092747739, 218, 280, 2093, 2411, 5396, 6274, 6275, 7232, 15860, 21692,
     23609, 65072, 70858, 124121, 162784, 186337, 192601, 200867, 431795, 449291, 1349042,
     1465112, 3863924, 3885760, 5385347, 13242476, 15604436, 25166683, 26888744, 34768774,
     35477336, 46813178, 89005295, 119205500, 327806705, 4194331832, 8620831496, 11016433135,
     777786918949, 6190308879482]
  let decode := Nat.rec (motive := fun _ => ℕ → List (Fin 3)) (fun _ => [])
    (fun _ f k => if k = 0 then [] else f (k/3) ++ [⟨k%3,by omega⟩]) 27
  let dictionary := keys.map decode
  let seed := fun i => dictionary.getD i []
  let M := fun (w : List (Fin 3)) => ∃ i < 73, (seed i).IsInfix w
  let P w := ∃ n, M (List.replicate n w).flatten
  ¬∃ ws : List (List (Fin 3)), ∃ x z y, ws ≠ [] ∧ 3 ∣ ws.length ∧
    (∀ w ∈ ws, A 4 w) ∧ ReflTransGen E ws.flatten x ∧ M x ∧ D x z ∧
    ¬M z ∧ (∃ i p q, 4 ≤ i ∧ i < 73 ∧ seed i = p ++ q ∧ (p ++ 2::2::2::q).IsInfix z) ∧
    ReflTransGen (fun u v => ¬M u ∧ I u v) z y ∧ ¬P y ∧
    ReflTransGen (fun u v => ¬P u ∧ E u v) y []

namespace Rows

/- Build the automaton for the four stages by lifting the preceding
graph through one row. An edge labelled 3 is silent. A zero table
entry means absent, and destination j is encoded as j+1. Walk n i x
reads x from vertex i to vertex 0, possibly using silent edges. -/
section Starts

variable {G : ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ}
  {Walk : ℕ → ℕ → List (Fin 3) → Prop}
  (walk : ∀ n i x, Walk n i x ↔
    ∀ P : ℕ → List (Fin 3) → Prop, P 0 [] →
      (∀ i j w, G n i 3 = j+1 → P j w → P i w) →
      (∀ i j (a : Fin 3) w, G n i a.val = j+1 → P j w → P i (a::w)) →
      P i x)
  (limit : ∀ n i a j, G n i a = j+1 → i < B n + 3)
  (ring : ∀ n, n ≤ 4 → ∀ d : Fin 3,
    G n (B n + d.val) 2 = B n + (d+1).val + 1)
  (link : ∀ n, n < 4 → G (n+1) (B (n+1)) 1 = 3 * B n + 1)
  (push : ∀ n, n < 4 → ∀ i, i < B n+3 → ∀ d : Fin 3,
    G (n+1) (3*i+d.val) 2 = 3*i+(d+1).val+1)
  (epsilon : ∀ n, n < 4 → ∀ i j, G n i 3 = j+1 → ∀ d : Fin 3,
    G (n+1) (3*i+d.val) 3 = 3*j+d.val+1)
  (inc : ∀ n, n < 4 → ∀ i j, G n i 0 = j+1 → ∀ d : Fin 3,
    G (n+1) (3*i+d.val) 3 = 3*j+(d+1).val+1)
  (read1 : ∀ n, n < 4 → ∀ i j, G n i 1 = j+1 →
    G (n+1) (3*i) 0 = 3*j+1)
  (read2 : ∀ n, n < 4 → ∀ i j, G n i 2 = j+1 →
    G (n+1) (3*i+1) 1 = 3*j+1)

include walk in
lemma stop (n : ℕ) : Walk n 0 [] :=
  (walk ..).mpr fun _ h _ _ => h

include walk in
lemma silent {n i j : ℕ} {w} (e : G n i 3 = j+1) (h : Walk n j w) :
    Walk n i w := by
  refine (walk ..).mpr ?_
  intro P z skip useEdge
  exact skip i j w e ((walk ..).mp h P z skip useEdge)

include walk in
lemma emit {n i j : ℕ} {w} {a : Fin 3} (e : G n i a.val = j+1) (h : Walk n j w) :
    Walk n i (a::w) := by
  refine (walk ..).mpr ?_
  intro P z skip useEdge
  exact useEdge i j a w e ((walk ..).mp h P z skip useEdge)

include walk limit in
lemma in_bounds {n i : ℕ} {w} (h : Walk n i w) : i < B n + 3 := by
  refine (walk ..).mp h (fun j _ => j < B n + 3) (by omega) ?_ ?_
  · exact fun _ _ _ e _ => limit _ _ _ _ e
  · exact fun _ _ _ _ e _ => limit _ _ _ _ e

/- Peel one visible letter, carrying any earlier silent steps along. -/
include walk in
lemma first {n i : ℕ} {a : Fin 3} {w} (h : Walk n i (a::w)) (P : ℕ → Prop)
    (skip : ∀ r s, G n r 3 = s+1 → P s → P r)
    (take : ∀ r s, G n r a.val = s+1 → Walk n s w → P r) : P i := by
  have t : Walk n i (a::w) ∧ (a::w = a::w → P i) := by
    refine (walk ..).mp h (fun r u => Walk n r u ∧ (u = a::w → P r))
      ⟨stop walk _, fun e => by cases e⟩ ?_ ?_
    · intro r s u e x
      exact ⟨silent walk e x.1, fun g => skip r s e (x.2 g)⟩
    · intro r s b u e x
      refine ⟨emit walk e x.1, ?_⟩
      rintro eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact take r s e x.1
  exact t.2 rfl

include walk epsilon in
lemma lift_nil {n i : ℕ} (hn : n < 4) (h : Walk n i []) :
    Walk (n+1) (3*i) [] := by
  refine (walk ..).mp h (fun r w => w = [] → Walk (n+1) (3*r) [])
    (fun _ => stop walk _) ?_ ?_ rfl
  · intro r s w e ih f
    exact silent walk (epsilon n hn r s e 0) (ih f)
  · intro r s a w e _ f
    cases f

variable {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)

include cross walk limit push epsilon inc read1 read2 in
lemma climb {n : ℕ} (hn : n < 4) {u v} (h : T false 0 0 u v)
    {i : ℕ} (p : Walk n i u) : Walk (n+1) (3*i) v := by
  let J := fun (d : Fin 3) (x y : List (Fin 3)) =>
    ∀ k, Walk n k x → Walk (n+1) (3*k+d.val) y
  have tail : ∀ (d : Fin 3) (w : List (Fin 3)) (r s : ℕ), G n r 3 = s+1 →
      Walk (n+1) (3*s+d.val) w → Walk (n+1) (3*r+d.val) w :=
    fun d _ r s e => silent walk (epsilon n hn r s e d)
  have h' : J 0 u v := by
    refine (cross ..).mp h J (fun _ w => lift_nil walk epsilon hn w) ?_ ?_
    · intro d x y ih
      constructor
      · intro k w
        refine first walk w (fun r => Walk (n+1) (3*r+d.val) y) (tail d y) ?_
        intro r s e ps
        exact silent walk (inc n hn r s e d) (ih s ps)
      · intro k w
        exact emit walk (a := 2) (push n hn k (in_bounds walk limit w) d) (ih k w)
    · intro x y ih
      constructor
      · intro k w
        refine first walk w (fun r => Walk (n+1) (3*r) (0::y)) (tail 0 _) ?_
        intro r s e ps
        exact emit walk (a := 0) (read1 n hn r s e) (ih s ps)
      · intro k w
        refine first walk w (fun r => Walk (n+1) (3*r+1) (1::y)) (tail 1 _) ?_
        intro r s e ps
        exact emit walk (a := 1) (read2 n hn r s e) (ih s ps)
  exact h' i p

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  (tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)

include walk ring tiles in
lemma prefix_twos {n : ℕ} (hn : n ≤ 4) {a w} (h : D [] a) (k : Walk n (B n) w) :
    Walk n (B n) (a ++ w) := by
  obtain ⟨ts, ht, empty, rfl⟩ := (tiles ..).mp h
  clear h
  induction ts with
  | nil => exact k
  | cons t ts ih =>
    rw [List.flatMap_cons, eq_comm, List.append_eq_nil_iff] at empty
    have e := ht t (List.mem_cons_self ..)
    have tail := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)) empty.2.symm
    obtain ⟨i,j⟩ := t
    have hi : i = [] := empty.1
    subst i
    have hj : j = [2,2,2] := by simpa using e
    subst j
    exact emit walk (a := 2) (ring n hn 0)
      (emit walk (a := 2) (ring n hn 1) (emit walk (a := 2) (ring n hn 2) tail))

variable {A : ℕ → List (Fin 3) → Prop}
  (base : ∀ w, A 0 w ↔ D [] w)
  (step : ∀ n w, A (n+1) w ↔
    ∃ a u v, D [] a ∧ A n u ∧ D u v ∧ w = a ++ 1 :: v)
  (b0 : B 0 = 0)

include walk cross limit ring link push epsilon inc read1 read2 tiles base step b0 in
lemma start_path {n : ℕ} (hn : n ≤ 4) {w} (h : A n w) :
    Walk n (B n) w := by
  induction n generalizing w with
  | zero =>
    have g : Walk 0 (B 0) [] := by rw [b0]; exact stop walk 0
    simpa using prefix_twos walk ring tiles hn ((base _).mp h) g
  | succ n ih =>
    obtain ⟨a,u,v,ha,hu,hv,rfl⟩ := (step ..).mp h
    have up := climb walk limit push epsilon inc read1 read2 cross hn
      ((OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1.tiling cross tiles).mpr hv)
      (ih (by omega) hu)
    exact prefix_twos walk ring tiles hn ha
      (emit walk (a := 1) (link n hn) up)

end Starts

/- In the product with the start graph, r records a vertex and a
suffix of the word so far. Each edge either completes a mark or
moves to a strictly lower record. This also checks silent edges. -/
section Coverage

variable {G : ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ}
  {Walk : ℕ → ℕ → List (Fin 3) → Prop}
  (walk : ∀ n i x, Walk n i x ↔
    ∀ P : ℕ → List (Fin 3) → Prop, P 0 [] →
      (∀ i j w, G n i 3 = j+1 → P j w → P i w) →
      (∀ i j (a : Fin 3) w, G n i a.val = j+1 → P j w → P i (a::w)) →
      P i x)
  (limit : ∀ n i a j, G n i a = j+1 → i < B n + 3)
  (ring : ∀ n, n ≤ 4 → ∀ d : Fin 3,
    G n (B n + d.val) 2 = B n + (d+1).val + 1)
  (link : ∀ n, n < 4 → G (n+1) (B (n+1)) 1 = 3 * B n + 1)
  (push : ∀ n, n < 4 → ∀ i, i < B n+3 → ∀ d : Fin 3,
    G (n+1) (3*i+d.val) 2 = 3*i+(d+1).val+1)
  (epsilon : ∀ n, n < 4 → ∀ i j, G n i 3 = j+1 → ∀ d : Fin 3,
    G (n+1) (3*i+d.val) 3 = 3*j+d.val+1)
  (inc : ∀ n, n < 4 → ∀ i j, G n i 0 = j+1 → ∀ d : Fin 3,
    G (n+1) (3*i+d.val) 3 = 3*j+(d+1).val+1)
  (read1 : ∀ n, n < 4 → ∀ i j, G n i 1 = j+1 →
    G (n+1) (3*i) 0 = 3*j+1)
  (read2 : ∀ n, n < 4 → ∀ i j, G n i 2 = j+1 →
    G (n+1) (3*i+1) 1 = 3*j+1)

variable {seed : ℕ → List (Fin 3)} {state : ℕ → ℕ} {buf : ℕ → List (Fin 3)}
  (hop : ∀ r < 674, ∀ d < 4, ∀ j, G 4 (state r) d = j+1 →
    let u := buf r ++ (if d = 3 then [] else [⟨d % 3, Nat.mod_lt _ (by decide)⟩])
    (∃ i < 73, (seed i).IsSuffix u) ∨
    ∃ k < r, state k = j ∧ (buf k).IsSuffix u)

include walk hop in
lemma scan {v : ℕ} {w} (h : Walk 4 v w) :
    ∀ r < 674, state r = v →
      (∃ i < 73, (seed i).IsInfix (buf r ++ w)) ∨ w.length ≤ r := by
  let P := fun (j : ℕ) (x : List (Fin 3)) =>
    ∀ r < 674, state r = j →
      (∃ i < 73, (seed i).IsInfix (buf r ++ x)) ∨ x.length ≤ r
  have aux (r j d : ℕ) (x b : List (Fin 3)) (hr : r < 674) (hd : d < 4)
      (e : G 4 (state r) d = j+1) (ih : P j x)
      (he : b = if d = 3 then [] else [⟨d % 3,Nat.mod_lt _ (by decide)⟩])
      (len : b.length ≤ 1) :
      (∃ i < 73, (seed i).IsInfix (buf r ++ (b ++ x))) ∨ (b ++ x).length ≤ r := by
    have advance := hop r hr d hd j e
    dsimp only at advance
    rw [← he] at advance
    rw [← List.append_assoc]
    rcases advance with ⟨i,hi,g⟩ | ⟨k,hk,hj,g⟩
    · exact .inl ⟨i, hi, g.isInfix.trans List.infix_append_left⟩
    rcases ih k (by omega) hj with ⟨i,hi,hi'⟩ | le
    · obtain ⟨p,hp⟩ := g
      rw [← hp, List.append_assoc]
      exact .inl ⟨i,hi, hi'.trans List.infix_append_right⟩
    · rw [List.length_append]
      exact .inr (by omega)
  refine (walk ..).mp h P (fun _ _ _ => .inr (Nat.zero_le _)) ?_ ?_
  · intro i j x e ih r hr eq
    subst i
    exact aux r j 3 x [] hr (by decide) e ih rfl (by decide)
  · intro i j a x e ih r hr eq
    subst i
    have emb : ∀ c : Fin 3, [c] = if c.val = 3 then [] else
        [⟨c.val % 3, Nat.mod_lt _ (by decide)⟩] := by decide
    exact aux r j a.val x [a] hr (by omega) e ih (emb a) (by simp)

include walk in
lemma concat_walk {x y} (again : G 4 0 3 = 360+1) (p : Walk 4 360 x)
    (q : Walk 4 360 y) : Walk 4 360 (x ++ y) := by
  refine (walk ..).mp p (fun i w => Walk 4 i (w ++ y)) (silent walk again q) ?_ ?_
  · exact fun _ _ _ e ih => silent walk e ih
  · exact fun _ _ a _ e ih => emit walk (a := a) e ih

variable {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  (tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)

variable {A : ℕ → List (Fin 3) → Prop}
  (base : ∀ w, A 0 w ↔ D [] w)
  (step : ∀ n w, A (n+1) w ↔
    ∃ a u v, D [] a ∧ A n u ∧ D u v ∧ w = a ++ 1 :: v)
  (b0 : B 0 = 0) (b4 : B 4 = 360)
  (again : G 4 0 3 = 360+1)

include walk cross limit ring link push epsilon inc read1 read2 tiles base step b0 b4 again in
lemma list_walk {ws : List (List (Fin 3))} (hne : ws ≠ []) (h : ∀ w ∈ ws, A 4 w) :
    Walk 4 360 ws.flatten ∧ ws.flatten ≠ [] := by
  induction ws with
  | nil => exact (hne rfl).elim
  | cons w ws ih =>
    have aw := h w (List.mem_cons_self ..)
    have p := start_path walk limit ring link push epsilon inc read1 read2 cross
      tiles base step b0 le_rfl aw
    rw [b4] at p
    constructor
    · by_cases g : ws = []
      · simpa [g] using p
      exact concat_walk walk again p (ih g (fun t ht => h t (List.mem_cons_of_mem _ ht))).1
    · obtain ⟨a,u,v,_,_,_,rfl⟩ := (step 3 _).mp aw
      simp

include walk hop again in
lemma cover {w} (p : Walk 4 360 w) (ne : w ≠ []) (firstState : state 673 = 360)
    (firstBuf : buf 673 = []) :
    ∃ i < 73, (seed i).IsInfix (List.replicate 674 w).flatten := by
  have repeatWalk (n : ℕ) : Walk 4 360 (List.replicate (n+1) w).flatten := by
    induction n with
    | zero => simpa using p
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons]
      exact concat_walk walk again p ih
  have len (n : ℕ) : n ≤ (List.replicate n w).flatten.length := by
    have pos := List.length_pos_of_ne_nil ne
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append]
      omega
  have e := scan walk hop (repeatWalk 673) 673 (by decide) firstState
  rw [firstBuf, List.nil_append] at e
  exact e.resolve_right (Nat.not_le.mpr (len 674))

end Coverage

/-
A forced substring does not depend on the context to its left.
After the first nonzero letter, its gaps of twos have prescribed
residues. With no triple of twos, each gap has its minimum length.
-/
section Forced

variable {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)

variable {F : List (Fin 3) → Fin 3 → List (Fin 3)}
  (fnil : ∀ d, F [] d = [])
  (fzero : ∀ x d, F (0::x) d = F x (d+1))
  (fletter : ∀ a x d, a ≠ 0 →
    F (a::x) d = List.replicate (a-1-d).val 2 ++ (a-1) :: F x 0)

include fnil fzero fletter in
lemma adjust (f : List (Fin 3)) (d : Fin 3) :
    F f d = [] ∨ F f d = 2 :: F f (d+1) ∨ ∃ t, F f (d+1) = 2::2::t := by
  induction f generalizing d with
  | nil => exact Or.inl (fnil _)
  | cons a f ih =>
    by_cases h : a = 0
    · subst a
      rw [fzero, fzero]
      exact ih (d+1)
    rw [fletter _ _ _ h, fletter _ _ _ h]
    have split : ∀ i j : Fin 3,
        (i-1-(j+1)).val = 2 ∨ (i-1-j).val = (i-1-(j+1)).val+1 := by decide
    rcases split a d with e | e
    · rw [e]
      exact Or.inr (Or.inr ⟨_, rfl⟩)
    · rw [e, List.replicate_succ, List.cons_append]
      exact Or.inr (Or.inl rfl)

lemma no_three_tail {a : Fin 3} {v : List (Fin 3)}
    (no : ∀ l r, a::v ≠ l ++ 2::2::2::r) :
    ∀ l r, v ≠ l ++ 2::2::2::r := by
  intro l r e
  exact no (a::l) r (congrArg (a :: ·) e)

include cross fnil fzero fletter in
lemma prefix_forced {x y} {d : Fin 3} (h : T false d 0 x y) :
    (∀ l r, y ≠ l ++ 2::2::2::r) →
    ∀ f t, x = f ++ t → ∃ u, y = F f d ++ u := by
  refine (cross ..).mp h (fun c p q => (∀ l r, q ≠ l ++ 2::2::2::r) →
    ∀ f t, p = f ++ t → ∃ u, q = F f c ++ u) ?_ ?_ ?_
  · intro _ f t e
    have v := (List.append_eq_nil_iff.mp e.symm).1
    rw [v, fnil]
    exact ⟨[],rfl⟩
  · intro c p q ih
    constructor
    · intro no f t e
      cases f with
      | nil => rw [fnil]; exact ⟨q,rfl⟩
      | cons a f =>
        obtain ⟨rfl, g⟩ := List.cons.inj e
        rw [fzero]
        exact ih no f t g
    · intro no f t e
      obtain ⟨u,hu⟩ := ih (no_three_tail no) f t e
      rcases adjust fnil fzero fletter f c with z | z | ⟨v,z⟩
      · rw [z]; exact ⟨_,rfl⟩
      · exact ⟨u, by rw [hu,z,List.cons_append]⟩
      · exact (no [] (v ++ u) (by rw [hu,z]; rfl)).elim
  · intro p q ih
    have pass (a : Fin 3) (ha : a ≠ 0) :
        (∀ l r, (a-1)::q ≠ l ++ 2::2::2::r) →
        ∀ f t, a::p = f ++ t → ∃ u, (a-1)::q = F f (a-1) ++ u := by
      intro no f t e
      cases f with
      | nil => rw [fnil]; exact ⟨_,rfl⟩
      | cons b f =>
        obtain ⟨rfl,g⟩ := List.cons.inj e
        obtain ⟨u,hu⟩ := ih (no_three_tail no) f t g
        refine ⟨u, ?_⟩
        rw [fletter _ _ _ ha, show ∀ z : Fin 3, z - z = 0 by decide, hu]
        rfl
    exact ⟨pass 1 (by decide), pass 2 (by decide)⟩

include cross in
lemma locate {a : Fin 3} {x y} {d : Fin 3} (h : T false d 0 x y)
    (ha : a ≠ 0) (l r : List (Fin 3)) (e : x = l ++ a::r) :
    ∃ s t, y = s ++ (a-1)::t ∧ T false 0 0 r t := by
  let Q := fun (c : Fin 3) (p q : List (Fin 3)) => T false c 0 p q ∧
    ∀ i, p = i ++ a::r → ∃ s t, q = s ++ (a-1)::t ∧ T false 0 0 r t
  have z : Q d x y := by
    refine (cross ..).mp h Q ?_ ?_ ?_
    · refine ⟨(cross ..).mpr (fun _ emp _ _ => emp), ?_⟩
      intro i bad
      simp at bad
    · intro c p q ih
      constructor
      · refine ⟨(cross ..).mpr ?_, ?_⟩
        · exact fun P emp step test =>
            (step _ _ _ ((cross ..).mp ih.1 P emp step test)).1
        intro i eq
        cases i with
        | nil => exact (ha (List.cons.inj eq).1.symm).elim
        | cons b i => exact ih.2 i (List.cons.inj eq).2
      · refine ⟨(cross ..).mpr ?_, ?_⟩
        · exact fun P emp step test =>
            (step _ _ _ ((cross ..).mp ih.1 P emp step test)).2
        intro i eq
        obtain ⟨s,t,rfl,hv⟩ := ih.2 i eq
        exact ⟨2::s,t,rfl,hv⟩
    · intro p q ih
      have pass (b : Fin 3) (tape : T false (b-1) 0 (b::p) ((b-1)::q)) :
          Q (b-1) (b::p) ((b-1)::q) := by
        refine ⟨tape, ?_⟩
        intro i eq
        cases i with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          exact ⟨[],q,rfl,ih.1⟩
        | cons c i =>
          obtain ⟨s,t,rfl,hv⟩ := ih.2 i (List.cons.inj eq).2
          exact ⟨(b-1)::s,t,rfl,hv⟩
      constructor
      · apply pass 1
        exact (cross ..).mpr fun P emp step test =>
          (test _ _ ((cross ..).mp ih.1 P emp step test)).1
      · apply pass 2
        exact (cross ..).mpr fun P emp step test =>
          (test _ _ ((cross ..).mp ih.1 P emp step test)).2
  exact z.2 l e

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  (tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)

include cross fnil fzero fletter tiles in
lemma force {a : Fin 3} {f x y : List (Fin 3)} (ha : a ≠ 0)
    (hit : ∃ l r, x = l ++ (a::f) ++ r) (h : D x y)
    (no : ∀ l r, y ≠ l ++ 2::2::2::r) :
    ∃ l r, y = l ++ ((a-1) :: F f 0) ++ r := by
  obtain ⟨l,r,rfl⟩ := hit
  rw [List.append_assoc, List.cons_append] at h
  obtain ⟨s,t,rfl,g⟩ := locate cross
    ((OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1.tiling cross tiles).mpr h) ha l (f ++ r) rfl
  have ht : ∀ i j, t ≠ i ++ 2::2::2::j := by
    intro i j e
    exact no (s ++ (a-1)::i) j (by rw [e,List.append_assoc,List.cons_append])
  obtain ⟨u,rfl⟩ := prefix_forced cross fnil fzero fletter g ht f r rfl
  exact ⟨s,u,by rw [List.append_assoc,List.cons_append]⟩

end Forced

/- A structural fold avoids rebuilding the proposition at every
smaller bound. Each checked interval is half open. -/
lemma block {P : ℕ → Prop} [DecidablePred P] (a n : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true
      (fun i ok => decide (P (i+a)) && ok) n = true) :
    ∀ i, a ≤ i → i < a+n → P i := by
  induction n with
  | zero => intro i hi hi'; omega
  | succ n ih =>
    change (decide (P (n+a)) && Nat.rec (motive := fun _ => Bool) true
      (fun i ok => decide (P (i+a)) && ok) n) = true at h
    rw [Bool.and_eq_true] at h
    intro i lo hi
    by_cases e : i = n+a
    · rw [e]
      exact of_decide_eq_true h.1
    exact ih h.2 i lo (by omega)

lemma spans {P : ℕ → Prop} {a b c : ℕ}
    (l : ∀ i, a ≤ i → i < b → P i) (r : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (by omega) hi

lemma entry_mem {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.mem_iff_getElem.mpr ⟨i, h, rfl⟩

/- Four launch stages, 674 records for reading them, and 73 marks.
The tables supply witnesses only. For every edge the kernel checks
the destination, the suffix and the strict decrease or completed
mark. Marks are indexed from zero. The first four form a cycle. -/
set_option synthInstance.maxHeartbeats 500000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma finite_checks {D : List (Fin 3) → List (Fin 3) → Prop}
    (tiles : ∀ x y, D x y ↔
      ∃ ts : List (List (Fin 3) × List (Fin 3)),
        (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
        x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)
    {A : ℕ → List (Fin 3) → Prop}
    (base : ∀ w, A 0 w ↔ D [] w)
    (launch_step : ∀ n w, A (n+1) w ↔
      ∃ a u v, D [] a ∧ A n u ∧ D u v ∧ w = a ++ 1 :: v) :
    let marks : List (List (Fin 3)) :=
      [[2,2,0,1], [1,2,1,2,2], [2,1,0,2,1,2], [1,0,1,0,2], [2,2,2,1,2], [2,2,2,0,2,2],
       [2,2,2,1,0,1], [1,2,1,2,1,0,2], [1,2,1,2,1,1,2], [2,1,0,2,1,0,1], [2,1,0,2,2,2,2],
       [2,1,1,0,1,0,1], [2,1,1,0,1,2,2], [2,2,2,0,2,1,2], [2,2,2,2,2,2,2], [1,0,1,2,1,2,1,2],
       [1,2,1,2,1,1,0,2], [2,1,0,2,1,0,0,1], [2,1,0,2,1,0,0,2], [2,2,2,0,2,1,0,1],
       [1,0,1,2,1,2,1,0,1], [2,1,0,2,2,2,1,0,2], [2,1,1,0,1,2,1,1,2], [2,1,1,0,1,2,1,1,0,1],
       [2,2,0,2,1,0,2,1,0,2], [1,0,1,0,1,0,1,0,1,0,1], [1,2,1,2,1,0,1,0,1,0,1],
       [2,2,2,2,1,1,2,1,2,1,2], [1,2,1,2,1,2,1,2,1,2,1,2], [2,2,2,1,0,2,1,0,2,1,0,2],
       [2,2,0,2,2,0,2,2,0,2,2,0,2,2], [2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2],
       [1,2,1,0,1,2,1,1,2,1,2,1,2,1,0,1,2,1,1,2], [2,2,0,0,2], [1,0,1,1,0,1], [2,2,1,2,1,1,2],
       [1,0,0,2,2,0,2,2], [2,1,1,0,1,2,1,2], [2,2,1,2,1,1,0,1], [2,2,1,2,1,1,0,2],
       [1,0,0,2,2,0,2,1,2], [2,1,0,2,0,2,1,0,2], [1,0,0,2,2,0,2,1,0,2], [1,0,1,2,1,0,1,1,0,2],
       [1,0,0,2,2,0,2,1,0,0,2], [1,0,1,2,1,0,1,2,1,0,1], [2,0,0,2,2,0,2,1,0,0,2],
       [2,2,0,2,1,0,2,2,0,0,1], [1,0,0,1,1,0,1,2,1,1,0,1], [1,0,0,2,1,0,0,1,2,1,0,1],
       [1,0,1,0,1,2,1,1,2,1,1,2], [2,1,0,2,2,1,0,2,2,1,0,2], [2,1,1,2,1,1,0,2,2,1,0,2],
       [2,1,1,2,1,1,2,1,1,2,1,1,2], [2,2,0,2,1,0,2,2,0,2,1,0,2], [2,1,0,2,1,0,2,2,0,2,2,0,2,2],
       [2,1,0,2,2,1,0,2,0,2,1,0,0,1], [1,0,1,0,1,0,1,2,1,0,2,2,0,2,2],
       [2,2,0,2,2,0,2,1,0,0,2,1,0,0,2], [1,0,0,2,1,0,0,2,1,0,0,2,1,0,0,2],
       [1,2,0,2,1,0,0,1,2,1,0,1,2,1,0,1], [1,2,1,2,1,2,1,0,0,2,1,0,2,1,0,2],
       [2,1,0,2,1,0,2,1,0,2,2,1,0,1,0,1], [2,1,1,0,2,0,2,1,0,2,2,0,2,1,0,2],
       [1,0,0,2,1,0,0,2,1,0,0,1,2,1,1,0,2], [2,0,0,1,2,1,1,0,2,2,1,0,2,2,1,0,2],
       [2,2,0,2,2,0,2,2,0,2,1,0,1,2,1,1,2], [2,1,1,2,1,1,2,1,1,0,2,2,0,2,1,0,0,2],
       [1,0,1,2,1,1,0,2,2,1,0,1,0,1,0,1,2,1,1,0,2], [2,1,1,0,2,0,2,1,0,1,2,1,1,2,1,1,2,1,1,0,2],
       [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
       [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,1],
       [2,1,0,2,2,0,2,1,0,0,2,1,0,2,1,0,2,1,0,2,2,0,2,1,0,0,2]]
    let seed := fun (i : ℕ) => marks.getD i []
    let short : List (List (Fin 3)) :=
      [[1,0,1,2,2,2,0,2], [1,0,2,2,2,1,0,2], [2,2,0,2,2,2,1]]
    let other : List (List (Fin 3)) :=
      [[2,2,0,2,2,2,0,2], [1,0,1,1,0,2,2,2,1], [1,0,2,2,2,1,1,0,1], [2,2,2,1,0,2,2,2,1],
       [2,1,0,2,1,0,2,2,2,1], [2,2,1,2,2,2,2,1,1,2], [2,1,0,2,1,0,2,2,2,0,2],
       [2,1,2,2,2,0,2,1,0,0,1], [2,1,2,2,2,0,2,1,0,0,2], [2,2,1,2,2,2,2,1,1,0,1],
       [2,2,1,2,2,2,2,1,1,0,2], [2,2,2,0,2,1,0,2,2,2,1], [2,1,0,2,0,2,1,2,2,2,0,2],
       [2,1,0,2,0,2,2,2,2,1,0,2], [2,1,2,2,2,0,2,0,2,1,0,2], [1,0,0,2,2,2,2,2,0,2,1,0,2],
       [1,0,1,2,1,0,1,1,2,2,2,0,2], [1,0,1,2,1,0,1,2,2,2,1,0,2], [1,0,1,2,1,0,2,2,2,1,1,0,2],
       [2,1,1,0,1,2,1,1,0,2,2,2,1], [2,2,0,2,1,2,2,2,0,2,1,0,2], [2,2,0,2,2,2,2,1,0,2,1,0,2],
       [1,0,0,2,2,2,2,2,0,2,1,0,0,2], [1,0,1,2,1,0,1,2,1,0,2,2,2,1], [2,0,0,2,2,0,2,1,0,2,2,2,0,2],
       [2,0,0,2,2,0,2,2,2,2,1,0,0,2], [2,0,0,2,2,2,2,2,0,2,1,0,0,2], [2,2,0,2,2,2,2,1,0,2,2,0,0,1],
       [1,0,0,1,1,0,1,2,1,1,0,2,2,2,1], [1,0,0,1,1,0,1,2,2,2,2,1,1,0,1],
       [1,0,0,2,1,0,0,1,2,1,0,2,2,2,1], [1,0,0,2,1,2,2,2,0,0,1,2,1,0,1],
       [1,0,0,2,2,2,2,1,0,0,1,2,1,0,1], [1,0,1,0,1,2,1,1,2,2,2,2,1,1,2],
       [1,0,1,0,1,2,2,2,2,1,1,2,1,1,2], [1,0,2,2,2,0,2,1,0,0,1,2,1,0,1],
       [1,2,2,2,0,0,1,1,0,1,2,1,1,0,1], [2,1,0,2,2,1,0,2,2,1,2,2,2,0,2],
       [2,1,1,2,1,1,0,2,2,1,2,2,2,0,2], [2,1,1,2,1,1,0,2,2,2,2,2,1,0,2],
       [2,1,1,2,2,2,2,1,1,0,2,2,1,0,2], [2,1,1,2,1,1,2,1,1,2,2,2,2,1,1,2],
       [2,1,1,2,1,1,2,2,2,2,1,1,2,1,1,2], [2,1,1,2,2,2,2,1,1,2,1,1,2,1,1,2],
       [2,2,0,2,1,0,2,2,0,2,1,2,2,2,0,2], [2,2,0,2,1,0,2,2,0,2,2,2,2,1,0,2],
       [2,2,0,2,2,2,2,1,0,2,2,0,2,1,0,2], [2,1,0,2,2,1,0,2,0,2,1,0,0,2,2,2,1],
       [2,1,0,2,2,1,0,2,0,2,1,2,2,2,0,0,1], [2,1,0,2,2,1,0,2,0,2,2,2,2,1,0,0,1],
       [2,1,0,2,2,1,2,2,2,0,2,0,2,1,0,0,1], [2,1,2,2,2,0,2,1,0,2,2,0,2,2,0,2,2],
       [1,0,1,0,1,0,1,2,2,2,2,1,0,2,2,0,2,2], [2,2,0,2,2,0,2,1,0,0,2,1,0,2,2,2,0,2],
       [2,2,0,2,2,0,2,1,0,0,2,2,2,2,1,0,0,2], [2,2,0,2,2,0,2,1,0,2,2,2,0,2,1,0,0,2],
       [2,2,0,2,2,0,2,2,2,2,1,0,0,2,1,0,0,2], [2,2,0,2,2,2,2,2,0,2,1,0,0,2,1,0,0,2],
       [1,0,0,2,1,0,0,2,1,0,0,2,1,0,2,2,2,0,2], [1,0,0,2,1,0,0,2,1,0,0,2,2,2,2,1,0,0,2],
       [1,0,0,2,1,0,0,2,1,0,2,2,2,0,2,1,0,0,2], [1,0,0,2,1,0,0,2,2,2,2,1,0,0,2,1,0,0,2],
       [1,0,0,2,1,0,2,2,2,0,2,1,0,0,2,1,0,0,2], [1,0,0,2,2,2,2,1,0,0,2,1,0,0,2,1,0,0,2],
       [1,0,2,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,2], [1,2,0,2,1,0,0,1,2,1,0,1,2,1,0,2,2,2,1],
       [1,2,0,2,1,2,2,2,0,0,1,2,1,0,1,2,1,0,1], [1,2,0,2,2,2,2,1,0,0,1,2,1,0,1,2,1,0,1],
       [1,2,1,2,1,2,1,0,0,2,1,2,2,2,0,2,1,0,2], [1,2,1,2,1,2,1,0,0,2,2,2,2,1,0,2,1,0,2],
       [1,2,2,2,2,0,2,1,0,0,1,2,1,0,1,2,1,0,1], [2,1,1,0,2,0,2,1,0,2,2,0,2,1,2,2,2,0,2],
       [2,1,1,0,2,0,2,1,0,2,2,0,2,2,2,2,1,0,2], [2,1,1,0,2,0,2,2,2,2,1,0,2,2,0,2,1,0,2],
       [2,1,1,2,2,2,0,2,0,2,1,0,2,2,0,2,1,0,2], [1,0,0,2,1,0,0,2,1,0,0,1,2,1,1,2,2,2,0,2],
       [1,0,0,2,1,0,0,2,1,0,0,1,2,2,2,2,1,1,0,2], [1,0,0,2,1,0,0,2,1,2,2,2,0,0,1,2,1,1,0,2],
       [1,0,0,2,1,0,0,2,2,2,2,1,0,0,1,2,1,1,0,2], [1,0,0,2,1,0,2,2,2,0,2,1,0,0,1,2,1,1,0,2],
       [1,0,0,2,2,2,2,1,0,0,2,1,0,0,1,2,1,1,0,2], [1,0,2,2,2,0,2,1,0,0,2,1,0,0,1,2,1,1,0,2],
       [2,0,0,1,2,1,1,0,2,2,1,0,2,2,1,2,2,2,0,2], [2,0,0,1,2,1,1,0,2,2,2,2,2,1,0,2,2,1,0,2],
       [2,0,0,1,2,2,2,2,1,1,0,2,2,1,0,2,2,1,0,2], [2,2,0,2,2,0,2,2,0,2,1,0,1,2,2,2,2,1,1,2],
       [2,1,1,2,1,1,2,1,1,0,2,2,0,2,1,0,2,2,2,0,2], [2,1,1,2,1,1,2,1,1,0,2,2,0,2,2,2,2,1,0,0,2],
       [2,1,1,2,1,1,2,1,1,0,2,2,2,2,2,0,2,1,0,0,2], [2,1,1,2,1,1,2,2,2,2,1,1,0,2,2,0,2,1,0,0,2],
       [2,1,1,2,2,2,2,1,1,2,1,1,0,2,2,0,2,1,0,0,2],
       [1,2,1,0,1,2,1,1,2,1,2,1,2,1,0,1,2,2,2,2,1,1,2],
       [1,0,1,2,1,1,0,2,2,1,0,1,0,1,0,1,2,1,1,2,2,2,0,2],
       [1,0,1,2,1,1,0,2,2,1,0,1,0,1,0,1,2,2,2,2,1,1,0,2],
       [1,0,1,2,2,2,2,1,1,0,2,2,1,0,1,0,1,0,1,2,1,1,0,2],
       [2,1,1,0,2,0,2,1,0,1,2,1,1,2,1,1,2,1,1,2,2,2,0,2],
       [2,1,1,0,2,0,2,1,0,1,2,1,1,2,1,1,2,2,2,2,1,1,0,2],
       [2,1,1,0,2,0,2,1,0,1,2,1,1,2,2,2,2,1,1,2,1,1,0,2],
       [2,1,1,0,2,0,2,1,0,1,2,2,2,2,1,1,2,1,1,2,1,1,0,2],
       [2,1,1,2,2,2,0,2,0,2,1,0,1,2,1,1,2,1,1,2,1,1,0,2],
       [2,1,2,2,2,1,0,2,0,2,1,0,1,2,1,1,2,1,1,2,1,1,0,2],
       [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,2,2,2,1],
       [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,2,2,2,0,0,1],
       [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,2,2,2,1,0,0,1],
       [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,2,2,2,0,2,1,0,0,1],
       [1,0,0,1,1,0,2,2,0,2,1,0,0,2,2,2,2,1,0,0,2,1,0,0,1],
       [1,0,0,1,1,0,2,2,0,2,1,0,2,2,2,0,2,1,0,0,2,1,0,0,1],
       [1,0,0,1,1,0,2,2,0,2,2,2,2,1,0,0,2,1,0,0,2,1,0,0,1],
       [1,0,0,1,1,0,2,2,2,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
       [1,0,0,1,2,2,2,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
       [1,0,0,2,2,2,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
       [1,2,2,2,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
       [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,2,2,2,1],
       [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,2,2,2,0,0,1],
       [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,2,2,2,1,0,0,1],
       [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,2,2,2,0,2,1,0,0,1],
       [2,2,0,2,1,0,0,1,2,2,2,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,1],
       [2,2,0,2,1,2,2,2,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,1],
       [2,2,0,2,2,2,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,1],
       [2,1,0,2,2,0,2,1,0,0,2,1,0,2,1,0,2,1,0,2,2,0,2,1,0,2,2,2,0,2],
       [2,1,0,2,2,0,2,1,0,0,2,1,0,2,1,0,2,1,0,2,2,0,2,2,2,2,1,0,0,2],
       [2,1,0,2,2,0,2,2,2,2,1,0,0,2,1,0,2,1,0,2,1,0,2,2,0,2,1,0,0,2]]
    let M := fun (w : List (Fin 3)) => ∃ i < 73, (seed i).IsInfix w
    ¬M [] ∧
    (∀ ws : List (List (Fin 3)), ws ≠ [] → (∀ w ∈ ws, A 4 w) →
      M (List.replicate 674 ws.flatten).flatten) ∧
    (∀ x y, M x → D x y → (∀ l r, y ≠ l ++ 2::2::2::r) → M y) ∧
    ∀ x y, M (x ++ y) → ¬M (x ++ 2::2::2::y) →
      ∃ s, (s ∈ short ∨ s ∈ other) ∧ s.IsInfix (x ++ 2::2::2::y) := by
  intro marks seed short other M
  -- The five graphs have 3, 12, 39, 120 and 363 vertices. For the
  -- next graph take three copies of each vertex, one per digit,
  -- and add a three-cycle before its entrance. In the last graph
  -- a silent edge returns from 0 to 360. Twelve bits per entry,
  -- four entries per vertex in label order, low bits first.
  let links : ℕ := ([
    0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169000000,
    0x00016b00000000016a160000000166000000000168160000000167000000000163000000000165166000000164000000,
    0x00016000000000016216300000016100014500015d00000000015f15700000015e00000000015a00000000015c15d000,
    0x00015b00014500015700000000015915a00000015800000000015400000000015614e000000155000000000151000000,
    0x00015315400000015200015700014e00000000015015100000014f00000000014b00000000014d14500000014c000000,
    0x00014800000000014a14b00000014900014e0f41450000000f61471480000f514600000000014200000000014413c000,
    0x00014300000000013f00000000014114200000014000012a00013c00000000013e13f00000013d000000000139000000,
    0x00013b13300000013a00000000013600000000013813900000013700013c0f41330000000f61351360000f5134000000,
    0x00013000000000013212a00000013100000000012d00000000012f13000000012e00013300012a00000000012c12d000,
    0x00012b00000000012700000000012912100000012800000000012400000000012612700000012500010f000121000000,
    0x00012312400000012200000000011e00000000012011800000011f00000000011b00000000011d11e00000011c000121,
    0x12a11800000012c11a11b00012b11900000000011500000000011710f000000116000000000112000000000114115000,
    0x00011300011800010f00000000011111200000011000000000010c00000000010e10600000010d000000000109000000,
    0x00010b10c00000010a0000f40001060000000001081090000001070000000001030000000001050fd000000104000000,
    0x00010000000000010210300000010100010610f0fd0000001110ff1000001100fe0000000030fa0000000020fc0f4000,
    0x0010fb0000000090f70000000080f90fa0000070f80000fd0060f40000000050f60f70000040f50000000000f1000000,
    0x0000f30eb0000000f20000000000ee0000000000f00f10000000ef0000d90000eb0000000000ed0ee0000000ec000000,
    0x0000e80000000000ea0e20000000e90000000000e50000000000e70e80000000e60000eb0a30e20000000a50e40e5000,
    0x0a40e30000000000df0000000000e10d90000000e00000000000dc0000000000de0df0000000dd0000e20000d9000000,
    0x0000db0dc0000000da0000000000d60000000000d80d00000000d70000000000d30000000000d50d60000000d40000be,
    0x0000d00000000000d20d30000000d10000000000cd0000000000cf0c70000000ce0000000000ca0000000000cc0cd000,
    0x0000cb0000d00d90c70000000db0c90ca0000da0c80000000030c40000000020c60be0000010c50000000090c1000000,
    0x0080c30c40000070c20000c70060be0000000050c00c10000040bf0000000000bb0000000000bd0b50000000bc000000,
    0x0000b80000000000ba0bb0000000b90000a30000b50000000000b70b80000000b60000000000b20000000000b40ac000,
    0x0000b30000000000af0000000000b10b20000000b00000b50be0ac0000000c00ae0af0000bf0ad0000000000a9000000,
    0x0000ab0a30000000aa0000000000a60000000000a80a90000000a70000ac0000a30000000000a50a60000000a4000000,
    0x0000a00000000000a209a0000000a100000000009d00000000009f0a000000009e00008800009a00000000009c09d000,
    0x00009b00000000009700000000009909100000009800000000009400000000009609700000009500009a052091000000,
    0x05409309400005309200000000008e00000000009008800000008f00000000008b00000000008d08e00000008c000091,
    0x00008800000000008a08b00000008900000000008500000000008707f000000086000000000082000000000084085000,
    0x00008300006d00007f00000000008108200000008000000000007c00000000007e07600000007d000000000079000000,
    0x00007b07c00000007a00007f08807600000008a0780790000890770000000a50730000000a407506d0000a3074000000,
    0x0ab0700000000aa0720730000a90710000760a806d0000000a706f0700000a606e00000000006a00000000006c064000,
    0x00006b00000000006700000000006906a000000068000052000064000000000066067000000065000000000061000000,
    0x00006305b00000006200000000005e00000000006006100000005f00006406d05b00000006f05d05e00006e05c000000,
    0x00005800000000005a05200000005900000000005500000000005705800000005600005b000052000000000054055000,
    0x00005300000000004f00000000005104900000005000000000004c00000000004e04f00000004d000037000049000000,
    0x00004b04c00000004a000000000046000000000048040000000047000000000043000000000045046000000044000049,
    0x00104000000000304204300000204100000000003d00000000003f03700000003e00000000003a00000000003c03d000,
    0x00003b00004000003700000000003903a00000003800000000003400000000003602e000000035000000000031000000,
    0x00003303400000003200001c00002e00000000003003100000002f00000000002b00000000002d02500000002c000000,
    0x00002800000000002a02b00000002900002e03702500000003902702800003802600000005402200000005302401c000,
    0x05202300000005a01f00000005902102200005802000002505701c00000005601e01f00005501d000000000019000000,
    0x00001b01300000001a000000000016000000000018019000000017000001000013000000000015016000000014000000,
    0x00001000000000001200a00000001100000000000d00000000000f01000000000e00001301c00a00000001e00c00d000,
    0x01d00b00000000000700000000000900100000000800000000000400000000000600700000000500000a000001000000,
    0x00000300400016900200000000007600000000007800000000007706d00000007300000000007506d000000074000000,
    0x00007000000000007207300000007100000000006d00000000006f07000000006e00005200006a00000000006c064000,
    0x00006b00000000006700000000006906a000000068000052000064000000000066067000000065000000000061000000,
    0x00006305b00000006200000000005e00000000006006100000005f00006400005b00000000005d05e00000005c000000,
    0x00005800000000005a05200000005900000000005500000000005705800000005600005b001052000000003054055000,
    0x00205300000000004f00000000005104900000005000000000004c00000000004e04f00000004d000037000049000000,
    0x00004b04c00000004a000000000046000000000048040000000047000000000043000000000045046000000044000049,
    0x00104000000000304204300000204100000000003d00000000003f03700000003e00000000003a00000000003c03d000,
    0x00003b00004000003700000000003903a00000003800000000003400000000003602e000000035000000000031000000,
    0x00003303400000003200001c00002e00000000003003100000002f00000000002b00000000002d02500000002c000000,
    0x00002800000000002a02b00000002900002e03702500000003902702800003802600000000002200000000002401c000,
    0x00002300000000001f00000000002102200000002000002500001c00000000001e01f00000001d000000000019000000,
    0x00001b01300000001a000000000016000000000018019000000017000001000013000000000015016000000014000000,
    0x00001000000000001200a00000001100000000000d00000000000f01000000000e00001301c00a00000001e00c00d000,
    0x01d00b00000000000700000000000900100000000800000000000400000000000600700000000500000a000001000000,
    0x00000300400000000200000000002500000000002700000000002601c00000002200000000002401c000000023000000,
    0x00001f00000000002102200000002000000000001c00000000001e01f00000001d00000100001900000000001b013000,
    0x00001a000000000016000000000018019000000017000001000013000000000015016000000014000000000010000000,
    0x00001200a00000001100000000000d00000000000f01000000000e00001300000a00000000000c00d00000000b000000,
    0x00000700000000000900100000000800000000000400000000000600700000000500000a000001000000000003004000,
    0x00000200000000000a00000000000c00000000000b001000000007000000000009001000000008000000000004000000,
    0x000006007000000005000000000001000000000003004000000002000000000001000000000003000000000002000000] : List ℕ).foldl (fun a b => (a <<< 384) + b) 0
  let B := fun (n : ℕ) =>
    if n = 0 then 0 else if n = 1 then 9 else if n = 2 then 36 else if n = 3 then 117 else 360
  let offset := fun (n : ℕ) =>
    if n = 0 then 0 else if n = 1 then 3 else if n = 2 then 15 else if n = 3 then 54 else 174
  let G := fun (n i a : ℕ) => if i < B n + 3
    then (links >>> (12 * (4*(offset n + i)+a))) % 4096 else 0
  have limit : ∀ n i a j, G n i a = j+1 → i < B n + 3 := by
    intro n i a j e
    by_contra h
    have z : G n i a = 0 := if_neg h
    omega
  have ring : ∀ n ≤ 4, ∀ d : Fin 3,
      G n (B n + d.val) 2 = B n + (d+1).val + 1 := by decide +kernel
  have link : ∀ n < 4, G (n+1) (B (n+1)) 1 = 3 * B n + 1 := by decide +kernel
  have lifts : ∀ n < 4, ∀ i < B n + 3,
      (∀ d : Fin 3, G (n+1) (3*i+d.val) 2 = 3*i+(d+1).val+1) ∧
      (G n i 3 ≠ 0 → ∀ d : Fin 3,
        G (n+1) (3*i+d.val) 3 = 3*(G n i 3 - 1)+d.val+1) ∧
      (G n i 0 ≠ 0 → ∀ d : Fin 3,
        G (n+1) (3*i+d.val) 3 = 3*(G n i 0 - 1)+(d+1).val+1) ∧
      (G n i 1 ≠ 0 → G (n+1) (3*i) 0 = 3*(G n i 1 - 1)+1) ∧
      (G n i 2 ≠ 0 → G (n+1) (3*i+1) 1 = 3*(G n i 2 - 1)+1) := by
    decide +kernel
  have good : (∀ n i a j, G n i a = j+1 → i < B n + 3) ∧
      (∀ n, n ≤ 4 → ∀ d : Fin 3,
        G n (B n + d.val) 2 = B n + (d+1).val + 1) ∧
      (∀ n, n < 4 → G (n+1) (B (n+1)) 1 = 3 * B n + 1) ∧
      (∀ n, n < 4 → ∀ i, i < B n+3 → ∀ d : Fin 3,
        G (n+1) (3*i+d.val) 2 = 3*i+(d+1).val+1) ∧
      (∀ n, n < 4 → ∀ i j, G n i 3 = j+1 → ∀ d : Fin 3,
        G (n+1) (3*i+d.val) 3 = 3*j+d.val+1) ∧
      (∀ n, n < 4 → ∀ i j, G n i 0 = j+1 → ∀ d : Fin 3,
        G (n+1) (3*i+d.val) 3 = 3*j+(d+1).val+1) ∧
      (∀ n, n < 4 → ∀ i j, G n i 1 = j+1 →
        G (n+1) (3*i) 0 = 3*j+1) ∧
      (∀ n, n < 4 → ∀ i j, G n i 2 = j+1 →
        G (n+1) (3*i+1) 1 = 3*j+1) := by
    refine ⟨limit, ring, link, fun n hn i hi => (lifts n hn i hi).1, ?_, ?_, ?_, ?_⟩
    · intro n hn i j h
      have e := (lifts n hn i (limit _ _ _ _ h)).2.1 (by omega)
      rwa [h, Nat.add_sub_cancel] at e
    · intro n hn i j h
      have e := (lifts n hn i (limit _ _ _ _ h)).2.2.1 (by omega)
      rwa [h, Nat.add_sub_cancel] at e
    · intro n hn i j h
      have e := (lifts n hn i (limit _ _ _ _ h)).2.2.2.1 (by omega)
      rwa [h, Nat.add_sub_cancel] at e
    · intro n hn i j h
      have e := (lifts n hn i (limit _ _ _ _ h)).2.2.2.2 (by omega)
      rwa [h, Nat.add_sub_cancel] at e
  have again : G 4 0 3 = 360+1 := by decide +kernel
  -- Start from (360, empty suffix). After each letter keep the
  -- longest suffix that is a proper prefix of a launch mark, or
  -- finish on a mark. Number the reachable pairs from sinks up.
  -- A record stores a vertex, a mark index, a prefix length and
  -- four destinations in fields of 9, 7, 8 and 4 times 10 bits.
  -- Destinations from 674 up give the index of a completed mark.
  let data : ℕ := ([
    0x00000000000000000000000000000000000000000000000000000000000000000024fa8000000168002890029f01035f,
    0xa7a5100000020744a4a34a74000206f4a428f0029c0306f6a6ea5000000406fc002a5a680004070f001be00299053311,
    0xa62a500000063317002a5a5c0006332a001c20029607332ca56a500000083332a52a5a4c000832f4002a5a4400083204,
    0xa468f0006d0932f60022fa40000206040028e000000932060028e00000030606a3a6ba3400041ef70026aa3000041e07,
    0xa311000000051ef9a2cee00000051e0000005a2800051f68002890025d03175f001a8a20000203600028700000030362,
    0x002a3a18000403630028500000050f65002a3a1000063966000c90028307395fa0aa900000060f44a06a9a0000060ef4,
    0x002a99fc00060e049fe7e001f20734f60027d000000734069f66b9f0000640f70026a9ec000640079ed10000000740f9,
    0x9e8ee00000074000000059e400074168002780025d08415f001a89dc0009416000276000000a4162002a39d4000b4163,
    0x00274000000c4165002a39cc000d4166000c9002720e415f9c6a9000000f41449c2a99bc000f40f4002a99b8000f4004,
    0x9ba6d001f21040f60026c000001040069b26b998001140f70026a98c001140079aa69000000200f80026800000020008,
    0x9a267001990308f60026500000030806995c099000041cf798d10000001240f90005c98800041c0798aa6000000536f9,
    0x984ee00000124000982a6000000536000000597c00124168002a697800053768002c20025d13415f001c40025d06375f,
    0x972510000004174496e34968000416f40022f96400041604966580006a0516f6002570000005160695eae958000618f7,
    0x002ae954000618079551000000072cf9950ee00000072c000000594c00072d68002b800252082d5f8fe5100000092f44,
    0x8d23394000010145002080024e0205470024d000000101690024c0000003054d0024b0000002016a000539280004054e,
    0x0024990800030968002a4002480505500024700000041d6900246000000613560024500000051d6a0005791000073f57,
    0x002b090c00061d68002a400241083f59002a60024005375f002a60024004095f8fa3d00000093f448f23b00000050d44,
    0x8ea34ae400092ef48e638aac00093ef48e2353d4000a3f458de36aa000050cf48da353b000063b450022fae400092e04,
    0x00232aac00093e048ca30000000a3ef500231aa000050c048c63000000063af58c0ef000000515468be2e000000100f5,
    0x8b9fb000000201460022d000000a3e050022d00000063a058b4cd000000514f30022c000000100058b1ee000000200f3,
    0x000600022b051403001970022b0200038aa29000000300098a227a880003001c89e268300004300a00225a8800030055,
    0x896240000004301d891fd00000053c0b002230000004305688df100000053c1b0018600222053c548862000000063c5a,
    0x87e1ea8800063c6d87a1d83400073c5b0021ca8800063ca68721b00000073c6e86e0000000083c5c0021a00000073ca7,
    0x869f600000083c6c0018d00219083ca58621700000093cab85a15a8800093cbe85614838000a3cac00213a8800093c04,
    0x84e12000000a3cbf84a02000000b3cad00211000000a3c05845f9000000b3cbd00197002100b3c033020f000000c3c09,
    0x24ec0830000d3c0a0020b000df0530ae0020a000d605305d00209000f005300c001db81c000202af001d78180002025e,
    0x001fe8140002020d001ce8100002034800203000000302b10020100000030260001ff0000003020f001fc0000003034a,
    0x002a37e8000402b27e5f8000000308ab002a37dc000402617d9f50000003085a002a37d000040210001f30000002000e,
    0x7c5f000000030809002a37bc0004034b7b9ed000000309445edec00000050eab65deb6e4000308be7adea64400041cac,
    0x5d9e900000050e5a635e86d40003086d7a1e763000041c5b5b5e600000050e09001e5001b103080c792a5000000834fc,
    0x619e36bc0003081c78de270c00041c0a59de100000050f4465de06a4000308f4781df60000041d4525ea3778000638ac,
    0x605dd00000041cbf775dc00000051cad216a37680006385b5d5d900000041c6e765d800000051c5c1c6a37580006380a,
    0x001d506c00041c0d002a57500008350f5b1d300000041c1d74dd200000051c0b162a374400063945605d000000041cf5,
    0x741cf00000051d46001cd0004b0738ae5a1cc00000051cbd732b000000061cab001cb000000200b0001ca0003a07385d,
    0x575c900000051c6c726b000000061c5a001c80000002005f001c70002507380c001c600000051c0e001be0006e093511,
    0x54dc500000051c1b716b000000061c09001c1000080739475a1bf00000051cf36feb000000061d44001bd00000020149,
    0x002a36f0000838af16ab06ec00061cbe001ba001790308ae002a36e00008385e21eb06dc00061c6d001b60017303085d,
    0x002a36d00008380d002b0001b1061c0c1ceb06cc00061c1c001a82bc00073760002a6001b205360c001b02ac00041f2d,
    0x002a36b800083948171ad00000051cf816ab06b000061cf4001ab28c00041f12001aa00165030947001a7000000938b1,
    0x02ea6001a50536c0001a611400041caf00aa6001a50408c0001a4000000938600f6a6001a205366f001a30cc00041c5e,
    0x0c6a6001a204086f001a10000009380f0a2a60019d05361e001a000000050c120019f00000040a120019e0000002012e,
    0x05ea60019d04081e0019c0000009394a036b000199061cf602ea6001980536f60019b000000201130019a01000041d48,
    0x00aa6001980408f60019600000020161002a3654000a38b20019400000051cb05199300000050cc6002a3648000a3861,
    0x0019000000051c5f5018f00000050c75002a3638000a38100006562c00063a13002a762800050a13001890013903092c,
    0x4e18800000050c24002a361c000a394b00185001350309110018400000051d491598300000040afc4c18200000050cfc,
    0x00181008000308040017f0012f03095f5fabe000000b38ab002b000179061cae4a9295f400063ac75f2be000000b385a,
    0x002a60017a0536ae002b000173061c5d48d225e000063a765debe000000b3809001750c4000308a6002a60017405365d,
    0x002a400172073a15002af00171061a150017008400041d2d46d1a5bc00063a255babe000000b39440016c05c00030855,
    0x0016b04800041d12002b000165061d4701aa75a800050afd449115a400063afd0016800000041c05002a600166053747,
    0x0016400000041d601dabe588000b38be002a400163073ac9262be578000b386d1649758800050ebe0016100000050cb4,
    0x0016000000040ab4002a40015f073a78222be550000b381c2188557800050e6d0015d00000041ca70015c00000050c63,
    0x0015b00000040a635695900000083a0056157000000726000015600000051d2e002a400155073a271dabe538000b38f4,
    0x1c87155000050e1c0015300000041c560015200000051d13002af00151061aff002a400150073aff0005a0014f051c03,
    0x1645853800050ef40014d00000050d4d0014c00000040b4d0014b00000051d610014a00000083acf02aaa001490610c0,
    0x0008d52000063ab5002a751c00050ab50014500000083a7e0f2aa0014406106f0008700143051ca50007d50800063a64,
    0x002a750400050a640013faac00083b680013d36c00093a010013ead4000727680013d36800073001002b000139061d2c,
    0x0013c00000083a2d09eaa0013b06101e000730013a051c54002b000135061d1100137000000727050013600000083b05,
    0x2a53400000040a0902aaa001330610f6000534c800063b4e002a74c400050b4e002b00012f061d5f0009c4b800093ad0,
    0x4b6b2000000720c6002a40012c073ab7002af0012b061ab70012aaa000050cd9000904a000093a7f49eb200000072075,
    0x2f12600000040aab002a400125073a66002af00124061a6600123aa000050c880012100000093b690012100000073169,
    0x00120000000514020007e47c00093a2e47ab2000000720242d11d00000040a5a2891c00000040b320011baa000050c37,
    0x00067464000731060006746000093b061991700000040b1718ea745800050a0a456b2000000720fc002a400114073b50,
    0x002af00113061b5000112aa000050d0f2890f00000040b44002a40010e0a3ad2002b2434000720d90010c00000083aa2,
    0x0010b000000726a20010a00000063ada42909000000514c8002a4001080a3a81002b241c0007208822ea741800050aac,
    0x0010500000083a5100104000000726510010300000063a8940d0200000051477001010000005156a406ac00000061400,
    0x002a4001000a3a30002b23fc000720371eaa73f800050a5b152a73f400050b33000fc00000063a383f0fb00000051426,
    0x002a4000fa083108002a4000f90a3b08062a73e000050b18002af000f7061a0c002b23d80007210f000f400000083b56,
    0x000f300000072756000f200000063b103c8f1000000514fe3baa33b400061efa152a73ac00050b45356bf000000b3abd,
    0x000ea0009d0516db0009b3a400093aa30009b3a0000730a3000e7000000514d839eac000000614c639abf000000b3a6c,
    0x000e50009105168a002af000e4061aae0008f38c00093a520008f38800073052000e100000051487386ac00000061475,
    0x002ac3800006156837abf000000b3a1b000dd0007f051639002af000dc061a5d002af000d9061b35000d800000051436,
    0x362ac0000006142435eba000000930f3356bf000000b3af3002af000d4061b1a000ce00000072612000d30006b051711,
    0x002a4000d20b3f470005734400093b570005734000073157000cf0000005150e33eac000000614fc000ce00000063012,
    0x336ac00000061544002a333000061e01332b100000071ef3002a4000cb073b47002af000ca061b47002ae320000618dc,
    0x002a4000c70a3aa5002a4000c60830a5002ac314000614d9002bf000c40b3aa5002ae30c0006188b000bd000000726b4,
    0x002a4000c20a3a54002a4000c1083054002ac2fc00061488002a6000be072b5f000bd000000630b4002bf000bb0b3a54,
    0x002ae2e80006183a000b500000072663002a4000b90a3a03002a4000b8083003000b70000007273b002ac2d800061437,
    0x002ba000b3093003000b500000063063002bf000b30b3a03000b200000072720002ae2c400061912000b0000000c3f4d,
    0x002a4000ae0a3b59002a4000ad083159002ac2b00006150f000652a800073013182ac2a0000614f4002b1000a7071e03,
    0x000a600000083b4d000a50000007274d002a329000083960000a100000072cde282bf000000b3aab27eba000000930ab,
    0x002a60009e072adb26ab4000000722ab0009900000072c8d25abf000000b3a5a256ba0000009305a25093a88000c3c1c,
    0x002a600092072a8a23ab700000082b440008d230000730b51548ba8800040abe22ab40000007225a0008900000072c3c,
    0x212bf000000b3a0920eba00000093009000822040007313c002a600080072a390007d1f0000730641ec7aa8800040a6d,
    0x1e6b400000072209000781dc000731210005b00000072d14000531d4000d3f4e00074000000837621c2bf000000b3b44,
    0x1beba00000093144002a60006c072b110006900000051f2f002a40006808301519063a8800040a1c046a600062072af6,
    0x186a9000000828090005317c00093b4e000531780007314e0005d000000939620005b00000051f1415454a8800040af4,
    0x002a314800061edf092bfaac000b3abe08ebaaac000930be146b700000082ae1142a5000000616e10004f000000514d1,
    0x0004e000000514a4136b4acc000722be002a313000061e8e002be0f0000b38a6026a3000000638bf12abfaac000b3a6d,
    0x126baaac0009306d00048a88000c3c55122c0000000d3c1d11eb700000082a9011aa5000000616900004400000051480,
    0x000430000005145310ab7aa000082af400041000000514b6002a4000400830b700ea700000050abf0feb4acc0007226d,
    0x002a30f800061e3d002be09c000b3855002b00f400061ca60003b0f000050ea60eea30000006386e0e6bfaac000b3a1c,
    0x0e2baaac0009301c000370000005153d002a40003608313e0d6b700000082a3f0d2a50000006163f000320000005142f,
    0x0003000000051465002a40002f0830660002ea8800040aa60baa700000050a6e0b6b4acc0007221c0002c00000051522,
    0x002a40002b083123002be028000b3804002a40002a0e3f50002a30a400093763002b00a000061c550002609c00050e55,
    0x09aa30000006381d092bfaac000b3af408ebaaac000930f408aa5000000a3517082a5000000a32fc07eb700000082b17,
    0x07aa500000061717076a5000000616fc002a307000061f3006aba00000093000000190000005150700018a8800040b2a,
    0x000160000005141400015a8800040a55056a700000050a1d052b700000082afc04ea9ad80008281c002ac04400061404,
    0x002a4000100a3b50002a40000f083150002a3038000a39630000d00000051c08002a303000061f15002b002c00061c04,
    0x0000902800050e04026a3000000638f5000070000005155800006a8800040b0f00003a8800040a0400ea700000050af5,
    0x000010000005154f002b100000071ed8002b7aa000082aa3002a5ab4000616a3002ac000000614cf002ac000000614a2,
    0x002b4acc00072204002b100000071e87002a900000060eb4002bfaac000b3aa6002baaac000930a6002c0000000d3c56,
    0x002b7aa000082a52002a5ab400061652002a6000000536b1002ac0000006147e002ac00000061451002b7aa000082a04,
    0x002ac000000614b4002ba000000930a2002b4acc000722a6002b100000071e36002a6000000536a8002aa000000610a8,
    0x002a3000000638a7002a900000060e63002bfaac000b3a55002baaac00093055002ac0000006153b002ba00000093129,
    0x002b7aa000082a01002a5ab400061601002a600000053660002ac0000006142d002a6000000408a8002ac00000061463,
    0x002ba00000093051002a700000050aa7002b4acc00072255002ac00000061520002ba0000009310e002c1000000f3f56,
    0x002bd000000a3765002a600000053657002aa00000061057002a300000063856002a900000060e12002bfaac000b3a04,
    0x002baaac00093004002a5af0000a352a002a60000005372f002a5aec000a330f002b7aa000082b2a002a5ab40006172a,
    0x002a5ab40006170f002b100000071f29002a60000005360f002baaac00093168002ac00000061505002a700000050b2b,
    0x002a600000040857002ac00000061412002a700000050a56002b7aa000082b0f002a9ad800082855002a600000053714,
    0x002a600000072a06002bf000000b3b56002ba00000093156002be000000b3965002b000000061c06002b100000071f0e,
    0x002a600000053606002aa00000061006002a300000063805002a900000060f4d002ac00000061556002a700000050b10,
    0x002a300000061f69002a60000005374a002a700000050a05002a600000040806002ac0000006154d002a600000053762] : List ℕ).foldl (fun a b => (a <<< 384) + b) 0
  let state := fun (r : ℕ) => (data >>> (64*r)) % 512
  let buf := fun (r : ℕ) =>
    (seed ((data >>> (64*r+9)) % 128)).take ((data >>> (64*r+16)) % 256)
  let ptr := fun (r d : ℕ) => (data >>> (64*r+24+10*d)) % 1024
  let pass := fun (r d : ℕ) =>
    let j := G 4 (state r) d
    let k := ptr r d
    let u := buf r ++ (if d = 3 then [] else [⟨d % 3, Nat.mod_lt _ (by decide)⟩])
    j ≠ 0 → if k < 674 then k < r ∧ state k + 1 = j ∧ (buf k).IsSuffix u
      else k - 674 < 73 ∧ (seed (k - 674)).IsSuffix u
  let testchecked := fun (r : ℕ) =>
      ∀ d < 4, pass r d
  have checked : ∀ r < 674, testchecked r := by
    have all : ∀ i, 0 ≤ i → i < 674 → testchecked i :=
      spans
        (spans
          (spans
            (block (P := testchecked) 0 150 (by decide +kernel))
            (block (P := testchecked) 150 150 (by decide +kernel)))
          (block (P := testchecked) 300 150 (by decide +kernel)))
        (spans
          (block (P := testchecked) 450 150 (by decide +kernel))
          (block (P := testchecked) 600 74 (by decide +kernel)))
    exact fun i h => all i (Nat.zero_le _) h
  have hop : ∀ r < 674, ∀ d < 4, ∀ j, G 4 (state r) d = j+1 →
    let u := buf r ++ (if d = 3 then [] else [⟨d % 3, Nat.mod_lt _ (by decide)⟩])
    (∃ i < 73, (seed i).IsSuffix u) ∨
    ∃ k < r, state k = j ∧ (buf k).IsSuffix u := by
    intro r hr d hd j eq
    have ok := checked r hr d hd
    dsimp only [pass] at ok
    rw [eq] at ok
    specialize ok (by omega)
    split at ok
    · exact .inr ⟨_,ok.1,Nat.add_right_cancel ok.2.1,ok.2.2⟩
    · exact .inl ⟨_,ok.1,ok.2⟩
  have firstState : state 673 = 360 := by decide +kernel
  have firstBuf : buf 673 = [] := by decide +kernel
  let F := fun (w : List (Fin 3)) => w.foldr
    (fun a (f : Fin 3 → List (Fin 3)) (d : Fin 3) =>
      if a = 0 then f (d+1) else List.replicate (a-1-d).val 2 ++ (a-1) :: f 0)
    (fun _ => [])
  let nexts : ℕ := ([
    0x0000000000000000000000000000000000000000000000444541464740433c3830393e3f3334422b32173b312d3a292e,
    0x252736272f26222711122a231221014819351a1f3d371e0b2c2c141810030311181c1028240f03120907080700030201] : List ℕ).foldl (fun a b => (a <<< 384) + b) 0
  let go := fun (i : ℕ) => (nexts >>> (8*i)) % 256
  let a := fun (i : ℕ) => (seed i).headD 0
  let f := fun (i : ℕ) => (seed i).tail
  have advance : ∀ i < 73, seed i = a i :: f i ∧ a i ≠ 0 ∧
      go i < 73 ∧ (seed (go i)).IsInfix ((a i - 1) :: F (f i) 0) := by
    decide +kernel
  -- Test every cut including the endpoints. A byte below 73
  -- names a surviving mark. Higher bytes point into the two
  -- lists of possible interruptions, in order.
  let index : ℕ := ([
    0x00000000000000000000000000000000000000000000000000000000000000000000036934f33832230c2f92e72d52c3,
    0x2b22a129027f26e25e24e23f2302222142071fa1ed1e01d31c71bb1af1a319818d18317917016715e15514d14614012b,
    0x11a10b0fe0f10e50d90cd0c20b70ad0a309909008707e07506c06405c05404c04403c03402c02501e01801200b005000] : List ℕ).foldl (fun a b => (a <<< 384) + b) 0
  let tests : ℕ := ([
    0x00000000000000000000004848c321c4c40a0a0a020a0a020a0a181d1d1821c5c50a0a0a05484847bc00bdbebebfbfbf,
    0x05050505050501c0c00400c1c2c247474746b100b2b3b3b421b5b5b621b7b7b8b8b805b9ba00bb464545ab01acac01ad,
    0xad01aeae040006061313afb045454444a801a9a90300030006000606060501aaaa0400064343a221a3a3a4a4a40501a5,
    0xa501a6a6044343424201a1a1040006061313130505050505050a0a9e0a0a0a059f9f9f0501a0a0040041414040970198,
    0x980400999a9a9b219c9c9d21400a0a9394940a0a0a059595363696293f3f3e03000600060606020a0a020a0a181d1d0a,
    0x0a020a0a9091910701010101010404043c8d0006060400060604008e8f8f9292043b3b86218787882189898a218b8b8c,
    0x213b3a3a812182828321848485858505050539393905050501808003000300060006387b007c7d7d0a0a7e0a0a0a0538,
    0x38373737050505050505020a0a7f37370a0a7879790a0a0a057a7a36363635350175750176760177770435350a0a7273,
    0x7373050174740434340a0a710a0a0a050a0a0a0533333232016d6d016e6e0300060006316a00060604006b6c6c6f2131,
    0x0c6800016969040006170070302f21000a0a0a0567672f2f2f2e2e642165656666660521212d63000606040006060400,
    0x062c2c2a21242462626205212c2b2b5c5d5e0006060400060a0a2824245b5b5b05212a0a0a5859590a0a5a2929282804,
    0x040d0d0d0521282727230156560404040c27000155550404040101040404000625252424240505050521242323015151,
    0x040404224d00064e000621214c212121202001a7a70400010101010404011b1b04000606040a0a020a0a020a0a020a0a,
    0x020a0a181d1d1e1e1e0505050505050505050505050a0a020a0a020a0a041d1d1d1d0101010101010101010104040401,
    0x0101010404040e0e0e0e0e1a03000300060001010404041903000300030003000600060a0a020a0a6061611818180c5f,
    0x00010c0c04000617171616010c0c04000616160a0a040a0a0a0a05151514070001010404040006135700050513131313,
    0x121252020a0a541212111200020a0a5311111010080101010404040101010104040400060e0e0e0e0e0e0e0e0d0d0404,
    0x0d0d0d0d0c0c0c0400060c0c0b03000600060b0b0a0a0a0a0a050a0a0950000606130909080801010104040407070101,
    0x01040404064f0006060606050505050505050404040404040303494a0003020204040d0202010101040401004b000000] : List ℕ).foldl (fun a b => (a <<< 384) + b) 0
  let read := fun (i k : ℕ) => (tests >>> (8 * (((index >>> (12*i)) % 4096) + k))) % 256
  let splice := fun (i k : ℕ) => (seed i).take k ++ 2 :: 2 :: 2 :: (seed i).drop k
  let handle := fun (i k : ℕ) =>
    let j := read i k
    if j < 73 then (seed j).IsInfix (splice i k)
    else if j < 76 then j-73 < short.length ∧ short.getD (j-73) [] = splice i k
    else j-76 < other.length ∧ other.getD (j-76) [] = splice i k
  let testspliceOK := fun (i : ℕ) =>
      ∀ k < (seed i).length+1, handle i k
  have spliceOK : ∀ i < 73, testspliceOK i := by
    have all : ∀ i, 0 ≤ i → i < 73 → testspliceOK i :=
      spans
        (spans
          (spans
            (block (P := testspliceOK) 0 15 (by decide +kernel))
            (block (P := testspliceOK) 15 15 (by decide +kernel)))
          (block (P := testspliceOK) 30 15 (by decide +kernel)))
        (spans
          (block (P := testspliceOK) 45 15 (by decide +kernel))
          (block (P := testspliceOK) 60 13 (by decide +kernel)))
    exact fun i h => all i (Nat.zero_le _) h
  have loss : ∀ i < 73, ∀ p q, seed i = p ++ q →
      (∃ j < 73, (seed j).IsInfix (p ++ 2::2::2::q)) ∨
      p ++ 2::2::2::q ∈ short ∨ p ++ 2::2::2::q ∈ other := by
    intro i hi p q eq
    have hit := spliceOK i hi p.length (by rw [eq, List.length_append]; omega)
    have same : splice i p.length = p ++ 2::2::2::q := by
      unfold splice
      rw [eq, List.take_left, List.drop_left]
    dsimp only [handle] at hit
    rw [same] at hit
    split at hit
    · exact .inl ⟨_, by assumption, hit⟩
    split at hit
    · exact .inr (.inl (hit.2 ▸ entry_mem hit.1 []))
    · exact .inr (.inr (hit.2 ▸ entry_mem hit.1 []))
  let T := fun (s : Bool) (a b : Fin 3) (u v : List (Fin 3)) =>
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v
  have cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v := by
    intros
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i,h,e⟩
    obtain ⟨l,r,bad⟩ := e
    rw [(advance i h).1] at bad
    simp at bad
  · obtain ⟨bound, cycle, emit1, push, eps, inc, read1, read2⟩ := good
    let Walk := fun (n i : ℕ) (x : List (Fin 3)) =>
      ∀ P : ℕ → List (Fin 3) → Prop, P 0 [] →
        (∀ i j w, G n i 3 = j+1 → P j w → P i w) →
        (∀ i j (a : Fin 3) w, G n i a.val = j+1 → P j w → P i (a::w)) →
        P i x
    have walk : ∀ n i x, Walk n i x ↔
      ∀ P : ℕ → List (Fin 3) → Prop, P 0 [] →
        (∀ i j w, G n i 3 = j+1 → P j w → P i w) →
        (∀ i j (a : Fin 3) w, G n i a.val = j+1 → P j w → P i (a::w)) →
        P i x := by
      intros
      rfl
    intro ws hne hw
    have g := list_walk walk bound cycle emit1 push eps inc read1 read2 cross
      tiles base launch_step rfl rfl again hne hw
    exact cover walk hop again g.1 g.2 firstState firstBuf
  · rintro x y ⟨i,hi,hs⟩ e hy
    obtain ⟨head, nonzero, j, part⟩ := advance i hi
    rw [head] at hs
    obtain ⟨p,q,hpq⟩ := hs
    have letter : ∀ b z d, b ≠ 0 →
        F (b::z) d = List.replicate (b-1-d).val 2 ++ (b-1) :: F z 0 := by
      intro b z d hb
      exact if_neg hb
    obtain ⟨u,v,eq⟩ := force cross (F := F) (fun _ => rfl) (fun _ _ => rfl)
      letter tiles nonzero (f := f i) ⟨p,q,hpq.symm⟩ e hy
    refine ⟨_,j,part.trans ?_⟩
    rw [eq]
    exact List.infix_append _ _ _
  · rintro x y ⟨i,hi,s⟩ clear
    rcases List.infix_append_iff.mp s with g | g | ⟨p,q,eq,⟨l,rfl⟩,⟨r,rfl⟩⟩
    · exact (clear ⟨i,hi,g.trans List.infix_append_left⟩).elim
    · have back : y.IsInfix (x ++ 2::2::2::y) :=
        ⟨x ++ [2,2,2], [], by simp⟩
      exact (clear ⟨i,hi,g.trans back⟩).elim
    have mid : (p ++ 2::2::2::q).IsInfix ((l ++ p) ++ 2::2::2::(q ++ r)) := by
      exact ⟨l,r,by simp [List.append_assoc]⟩
    rcases loss i hi p q eq with ⟨j,hj,t⟩ | g
    · exact (clear ⟨j,hj,t.trans mid⟩).elim
    exact ⟨_,g,mid⟩

/- The first field is a residue. Each remaining entry stores the
common label at a reset and the residue on its right. The incoming
and outgoing runs between resets have lengths p and q with p+q
equal to the next label modulo three, or zero after the last reset. -/
section Signature

variable {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)

variable {L R : List (Fin 3) → Fin 3 × List (Fin 3 × Fin 3)}
  (lNil : L [] = (0,[])) (rNil : R [] = (0,[]))
  (lZero : ∀ u, L (0::u) = ((L u).1 - 1,(L u).2))
  (rTwo : ∀ v, R (2::v) = ((R v).1 + 1,(R v).2))
  (lTest : ∀ a u, a ≠ 0 → L (a::u) = (a-1,(a-1,(L u).1)::(L u).2))
  (rTest : ∀ b v, b ≠ 2 → R (b::v) = (0,(b,(R v).1)::(R v).2))

include cross lNil rNil lZero rTwo lTest rTest in
lemma encode {d : Fin 3} {u v} (h : T false d 0 u v) :
    L u = ((R v).1 + d, (R v).2) := by
  refine (cross ..).mp h (fun c p q => L p = ((R q).1 + c, (R q).2)) ?_ ?_ ?_
  · rw [lNil, rNil]
    rfl
  · intro c p q e
    constructor
    · rw [lZero, e]
      exact Prod.ext (show (R q).1 + (c+1) - 1 = (R q).1 + c from
        (by decide : ∀ x y : Fin 3, x + (y+1) - 1 = x+y) _ _) rfl
    · rw [rTwo, e]
      exact Prod.ext (show (R q).1 + (c+1) = (R q).1 + 1 + c from
        (by decide : ∀ x y : Fin 3, x + (y+1) = x+1+y) _ _) rfl
  · intro p q e
    rw [show ∀ a : Fin 3, a + 0 = a by decide] at e
    change L p = R q at e
    constructor
    · rw [lTest _ _ (by decide), rTest _ _ (by decide), e]
      rfl
    · rw [lTest _ _ (by decide), rTest _ _ (by decide), e]
      rfl

include cross lNil rNil lZero rTwo lTest rTest in
lemma decode {d : Fin 3} {u v} (h : L u = ((R v).1 + d, (R v).2)) :
    T false d 0 u v := by
  refine (cross ..).mpr ?_
  intro P empty tick test
  generalize hn : u.length + v.length = n
  induction n using Nat.strong_induction_on generalizing d u v with
  | h n ih =>
    by_cases a : ∃ p, u = 0::p
    · obtain ⟨p,rfl⟩ := a
      rw [lZero, Prod.mk.injEq] at h
      refine (tick d p v (ih (p.length + v.length) (by simp at hn; omega)
        (d := d+1) (u := p) (v := v) ?_ rfl)).1
      exact Prod.ext ((by decide : ∀ x y c : Fin 3, x-1 = y+c → x = y+(c+1))
        _ _ _ h.1) h.2
    by_cases b : ∃ q, v = 2::q
    · obtain ⟨q,rfl⟩ := b
      rw [rTwo] at h
      refine (tick d u q (ih (u.length + q.length) (by simp at hn; omega)
        (d := d+1) (u := u) (v := q) ?_ rfl)).2
      exact h.trans (Prod.ext ((by decide : ∀ x c : Fin 3, x+1+c = x+(c+1))
        (R q).1 d) rfl)
    cases u with
    | nil =>
      rw [lNil] at h
      cases v with
      | nil =>
        rw [rNil] at h
        have e : 0 = d := by simpa using congrArg Prod.fst h
        exact e ▸ empty
      | cons j q =>
        have hj : j ≠ 2 := fun e => b ⟨q, by rw [e]⟩
        simp [rTest _ _ hj] at h
    | cons i p =>
      have hi : i ≠ 0 := fun e => a ⟨p, by rw [e]⟩
      rw [lTest _ _ hi] at h
      cases v with
      | nil => simp [rNil] at h
      | cons j q =>
        have hj : j ≠ 2 := fun e => b ⟨q, by rw [e]⟩
        rw [rTest _ _ hj] at h
        simp only [Prod.mk.injEq, List.cons.injEq,
          show ∀ a : Fin 3, 0 + a = a by decide] at h
        obtain ⟨hd,⟨he,hp⟩,hq⟩ := h
        have tail : P 0 p q := ih (p.length + q.length) (by simp at hn; omega)
          (d := 0) (u := p) (v := q) (by rw [show ∀ a : Fin 3, a + 0 = a by decide]; exact Prod.ext hp hq) rfl
        subst d j
        rcases (by decide : ∀ a : Fin 3, a ≠ 0 → a = 1 ∨ a = 2) _ hi with rfl | rfl
        · exact (test p q tail).1
        · exact (test p q tail).2

end Signature

section Matches

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  (tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)

include tiles in
lemma signatures (x y : List (Fin 3)) :
    let L (x : List (Fin 3)) := x.foldr
      (fun a (z : Fin 3 × List (Fin 3 × Fin 3)) =>
        if a = 0 then (z.1 - 1, z.2) else (a-1, (a-1,z.1) :: z.2)) (0,[])
    let R (y : List (Fin 3)) := y.foldr
      (fun b (z : Fin 3 × List (Fin 3 × Fin 3)) =>
        if b = 2 then (z.1 + 1, z.2) else (0, (b,z.1) :: z.2)) (0,[])
    D x y ↔ L x = R y := by
  intro L R
  let T := fun (s : Bool) (a b : Fin 3) (u v : List (Fin 3)) =>
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v
  have cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v := by
    intros
    rfl
  have lTest : ∀ a u, a ≠ 0 → L (a::u) = (a-1,(a-1,(L u).1)::(L u).2) := by
    intro a u ha
    exact if_neg ha
  have rTest : ∀ b v, b ≠ 2 → R (b::v) = (0,(b,(R v).1)::(R v).2) := by
    intro b v hb
    exact if_neg hb
  rw [← OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1.tiling cross tiles]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := encode cross (L := L) (R := R) rfl rfl
      (fun _ => rfl) (fun _ => rfl) lTest rTest h
    rw [show ∀ a : Fin 3, a + 0 = a by decide] at e
    exact e
  · apply decode cross (L := L) (R := R) rfl rfl
      (fun _ => rfl) (fun _ => rfl) lTest rTest
    rw [show ∀ a : Fin 3, a + 0 = a by decide]
    exact h

end Matches

/- Cut a finite path at its last exit from a predicate. The entire
remaining path has sources outside the predicate. -/
lemma last_exit {α : Type} {U : α → α → Prop} {P : α → Prop} {x z : α}
    (g : ReflTransGen U x z) (hx : P x) (hz : ¬P z) :
    ∃ a b, ReflTransGen U x a ∧ P a ∧ U a b ∧ ¬P b ∧
      ReflTransGen (fun u v => ¬P u ∧ U u v) b z := by
  induction g with
  | refl => exact (hz hx).elim
  | @tail a b pre e ih =>
    by_cases ha : P a
    · exact ⟨a,b,pre,ha,e,hz,.refl⟩
    obtain ⟨p,q,h,k,r,s,t⟩ := ih ha
    exact ⟨p,q,h,k,r,s,t.tail ⟨ha,e⟩⟩

section Tapes

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  (tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)

include tiles in
lemma join {x y u v : List (Fin 3)} (h : D x y) (g : D u v) :
    D (x ++ u) (y ++ v) := by
  obtain ⟨as, ha, rfl, rfl⟩ := (tiles ..).mp h
  obtain ⟨bs, hb, rfl, rfl⟩ := (tiles ..).mp g
  refine (tiles ..).mpr ⟨as ++ bs, ?_, (List.flatMap_append).symm, (List.flatMap_append).symm⟩
  intro e he
  exact (List.mem_append.mp he).elim (ha e) (hb e)

include tiles in
lemma copies {x y : List (Fin 3)} (h : D x y) (n : ℕ) :
    D (List.replicate n x).flatten (List.replicate n y).flatten := by
  induction n with
  | zero => exact (tiles ..).mpr ⟨[], by simp, rfl, rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons]
    exact join tiles h ih

lemma cut (x y : List (Fin 3)) (n : ℕ) :
    (List.replicate (n+1) (x ++ y)).flatten =
      x ++ (List.replicate n (y ++ x)).flatten ++ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih,
      List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc]

variable {E : List (Fin 3) → List (Fin 3) → Prop}
  (edge : ∀ x y, E x y ↔ D x y ∨ ∃ a b, x = a ++ b ∧ y = b ++ a)

include tiles edge in
lemma power_edge {x y} (h : E x y) (n : ℕ) :
    E (List.replicate n x).flatten (List.replicate n y).flatten := by
  refine (edge ..).mpr ?_
  rcases (edge ..).mp h with g | ⟨a,b,rfl,rfl⟩
  · exact Or.inl (copies tiles g n)
  cases n with
  | zero => exact .inr ⟨[],[],rfl,rfl⟩
  | succ n =>
    refine .inr ⟨a, (List.replicate n (b ++ a)).flatten ++ b, ?_, ?_⟩
    · rw [cut, List.append_assoc]
    · rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]

include tiles edge in
lemma power_path {x y} (h : ReflTransGen E x y) (n : ℕ) :
    ReflTransGen E (List.replicate n x).flatten (List.replicate n y).flatten := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (power_edge tiles edge e n)

lemma power_flatten {α : Type} (m : ℕ) (w : List (List α)) :
    (List.replicate m w.flatten).flatten = (List.replicate m w).flatten.flatten := by
  rw [List.flatten_flatten, List.map_replicate]

variable {M P : List (Fin 3) → Prop}
  (marked : ∀ w, P w ↔ ∃ n, M (List.replicate n w).flatten)
  (wrap : ∀ a x b, M x → M (a ++ x ++ b))

include marked wrap in
lemma rotation {x y} (h : P (x ++ y)) : P (y ++ x) := by
  obtain ⟨n,m⟩ := (marked _).mp h
  refine (marked _).mpr ⟨n+1, ?_⟩
  rw [cut]
  exact wrap _ _ _ m

include marked in
lemma unmarked_power {x} (h : ¬P x) (m : ℕ) : ¬P (List.replicate m x).flatten := by
  intro t
  obtain ⟨k,hk⟩ := (marked _).mp t
  rw [power_flatten, List.flatten_replicate_replicate] at hk
  exact h ((marked _).mpr ⟨_,hk⟩)

include tiles edge marked in
lemma power_suffix {x y} (h : ReflTransGen (fun u v => ¬P u ∧ E u v) x y) (n : ℕ) :
    ReflTransGen (fun u v => ¬P u ∧ E u v)
      (List.replicate n x).flatten (List.replicate n y).flatten := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact ih.tail ⟨unmarked_power marked e.1 n, power_edge tiles edge e.2 n⟩

end Tapes

/- A lower bound after an interruption. Even with arbitrary further
insertions, a circular triple of twos needs at least nine rows to
disappear into the empty word. Rotations cost nothing. -/
section Nine

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  (tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)

include tiles in
lemma clock :
    ∃ rank : List (Fin 3) → ℕ, rank [] = 9 ∧
      (∀ a b, rank (a ++ 2::2::2::b) = 0) ∧
      (∀ a b, rank (a ++ b) = rank (b ++ a)) ∧
      (∀ x y, D x y → rank y ≤ rank x + 1) := by
  classical
  let T := fun (s : Bool) (a b : Fin 3) (u v : List (Fin 3)) =>
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v
  have cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v := by
    intros
    rfl
  let F := fun (w : List (Fin 3)) => w.foldr
    (fun a (f : Fin 3 → List (Fin 3)) (d : Fin 3) =>
      if a = 0 then f (d+1) else List.replicate (a-1-d).val 2 ++ (a-1) :: f 0)
    (fun _ => [])
  let tasks : List (List (Fin 3)) :=
    [[2,2,2],[1,2,1,2,1],[2,1,0,2,1,0],[1,0,1,0],[2,2,0],[1,2,1],[2,1,0],[1,0],[0]]
  let task := fun i => tasks.getD i []
  let a := fun i => (task i).headD 0
  let f := fun i => (task i).tail
  have advance : ∀ i < 8, task i = a i :: f i ∧ a i ≠ 0 ∧
      (task (i+1)).IsInfix ((a i - 1) :: F (f i) 0) := by decide +kernel
  have ne : ∀ i < 9, task i ≠ [] := by decide +kernel
  let ok := fun (w : List (Fin 3)) (i : ℕ) =>
    i = 9 ∨ i < 9 ∧ ∃ m, (task i).IsInfix (List.replicate m w).flatten
  have existsOk (w) : ∃ i, ok w i := ⟨9,.inl rfl⟩
  let rank := fun w => Nat.find (existsOk w)
  have reach (w) : ok w (rank w) := Nat.find_spec (existsOk w)
  have up (w i) (h : ok w i) : rank w ≤ i := Nat.find_min' (existsOk w) h
  have shift (x y : List (Fin 3)) : rank (y ++ x) ≤ rank (x ++ y) := by
    apply up
    rcases reach (x ++ y) with h | ⟨hi,n,g⟩
    · exact .inl h
    refine .inr ⟨hi,n+1,?_⟩
    rw [cut]
    exact g.trans (List.infix_append ..)
  refine ⟨rank,?_,?_,fun x y => Nat.le_antisymm (shift y x) (shift x y),?_⟩
  · rcases reach [] with h | ⟨hi,n,g⟩
    · exact h
    rw [List.flatten_replicate_nil] at g
    obtain ⟨l,r,e⟩ := g
    exact (ne _ hi (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).2).elim
  · intro x y
    refine Nat.eq_zero_of_le_zero (up _ 0 (.inr ⟨by decide,1,?_⟩))
    simpa [task,tasks] using List.infix_append x ([2,2,2] : List (Fin 3)) y
  · intro x y h
    by_cases hi : rank x < 8
    · obtain ⟨a0,an,sub⟩ := advance _ hi
      have p := (reach x).resolve_left (by omega)
      obtain ⟨m,g⟩ := p.2
      rw [a0] at g
      by_cases z : (∃ u v : List (Fin 3),
          (List.replicate m y).flatten = u ++ 2::2::2::v)
      · obtain ⟨u,v,hz⟩ := z
        have a1 : ok y 0 := .inr ⟨by decide,m,⟨u,v,by rw [hz, List.append_assoc]; rfl⟩⟩
        exact (up _ 0 a1).trans (Nat.zero_le _)
      have letter : ∀ b t d, b ≠ 0 →
          F (b::t) d = List.replicate (b-1-d).val 2 ++ (b-1) :: F t 0 := by
        intro b t d hb
        exact if_neg hb
      obtain ⟨l,r,hl⟩ := g
      obtain ⟨u,v,hv⟩ := force cross (F := F) (fun _ => rfl) (fun _ _ => rfl)
        letter tiles an (f := f (rank x)) ⟨l,r,hl.symm⟩ (copies tiles h m)
        (fun t p eq => z ⟨t,p,eq⟩)
      refine up _ _ (.inr ⟨by omega,m,sub.trans ?_⟩)
      exact ⟨u,v,hv.symm⟩
    · exact (up y 9 (.inl rfl)).trans (by omega)

/- Sharp for a word containing a triple, without the start condition. -/
include tiles in
lemma nine_rows :
    ∃ l r x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈,
      D (l ++ 2::2::2::r) x₁ ∧ D x₁ x₂ ∧ D x₂ x₃ ∧ D x₃ x₄ ∧ D x₄ x₅ ∧
      D x₅ x₆ ∧ D x₆ x₇ ∧ D x₇ x₈ ∧ D x₈ [] := by
  refine
    ⟨[0], [0,2,0,2,1,2,1,0,2,2,1,0,0,1,1,0,2,0,2,1,2,0,2],
     [1,2,1,2,1,1,1,0,2,1,0,1,2,1,0,2,0,0,1,1,0,2,1,1],
     [0,2,1,0,2,1,0,0,0,1,0,2,2,0,2,1,0,1,2,0,0,1,0,0], [1,0,1,0,0,1,2,1,1,0,2,2,0,2,1,2,0,2],
     [0,2,2,0,2,0,2,1,0,0,1,2,1,1,0,2,1,1], [1,2,1,1,1,0,2,0,2,1,0,0,1,0,0],
     [0,2,1,0,0,0,1,1,0,2,0,2], [1,0,0,0,1,1], [0,0,0], ?_⟩
  simp only [signatures tiles]
  decide +kernel

end Nine

section Insertions

variable {I : List (Fin 3) → List (Fin 3) → Prop}
  (insert : ∀ x y, I x y ↔ ∃ a b, x = a ++ b ∧ y = a ++ 2::2::2::b)

include insert in
lemma remove_triples (w : List (Fin 3)) :
    ∃ z, (∀ a b, z ≠ a ++ 2::2::2::b) ∧ ReflTransGen I z w := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases t : ∃ a b, w = a ++ 2::2::2::b
    · obtain ⟨a,b,rfl⟩ := t
      have len : (a ++ b).length < n := by simp at hn ⊢; omega
      obtain ⟨z,g,k⟩ := ih _ len (a ++ b) rfl
      exact ⟨z,g,k.tail ((insert ..).mpr ⟨a,b,rfl,rfl⟩)⟩
    · exact ⟨w,fun a b e => t ⟨a,b,e⟩,.refl⟩

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  {L R : List (Fin 3) → Fin 3 × List (Fin 3 × Fin 3)}
  (codes : ∀ x y, D x y ↔ L x = R y)
  (right : ∀ a w, R (a::w) = if a = 2 then ((R w).1 + 1, (R w).2)
    else (0, (a,(R w).1) :: (R w).2))

include right in
lemma add_three (a b : List (Fin 3)) : R (a ++ 2::2::2::b) = R (a ++ b) := by
  induction a with
  | nil =>
    simp only [List.nil_append, right, if_true]
    exact Prod.ext ((by decide : ∀ d : Fin 3, d + 1 + 1 + 1 = d) (R b).1) rfl
  | cons c a ih =>
    rw [List.cons_append, List.cons_append, right, right c, ih]

include insert codes right in
lemma row_options {x u v} (path : ReflTransGen I u v) : D x u ↔ D x v := by
  induction path with
  | refl => exact Iff.rfl
  | tail _ e ih =>
    obtain ⟨a,b,rfl,rfl⟩ := (insert ..).mp e
    rw [ih, codes, codes x (a ++ 2::2::2::b), add_three right]

end Insertions

section Reduction

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  (tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)

variable {E I : List (Fin 3) → List (Fin 3) → Prop}
  (edge : ∀ x y, E x y ↔ D x y ∨ ∃ a b, x = a ++ b ∧ y = b ++ a)
  (insert : ∀ x y, I x y ↔ ∃ a b, x = a ++ b ∧ y = a ++ 2::2::2::b)
  {L R : List (Fin 3) → Fin 3 × List (Fin 3 × Fin 3)}
  (codes : ∀ x y, D x y ↔ L x = R y)
  (right : ∀ a w, R (a::w) = if a = 2 then ((R w).1 + 1, (R w).2)
    else (0, (a,(R w).1) :: (R w).2))
  {M P : List (Fin 3) → Prop}
  (marked : ∀ w, P w ↔ ∃ n, M (List.replicate n w).flatten)
  (wrap : ∀ a x b, M x → M (a ++ x ++ b))
  {Start : List (Fin 3) → Prop}
  {short other : List (List (Fin 3))}
  (zero : ¬M [])
  (launch : ∀ ws : List (List (Fin 3)), ws ≠ [] → (∀ w ∈ ws, Start w) →
    M (List.replicate 674 ws.flatten).flatten)
  (hold : ∀ x y, M x → D x y → (∀ l r, y ≠ l ++ 2::2::2::r) → M y)
  (loss : ∀ x y, M (x ++ y) → ¬M (x ++ 2::2::2::y) →
    ∃ s, (s ∈ short ∨ s ∈ other) ∧ s.IsInfix (x ++ 2::2::2::y))

include codes right insert hold loss in
lemma lost_mark {x y} (d : D x y) (h : M x) (e : ¬M y) :
    ∃ z, D x z ∧ ¬M z ∧ (∃ s, (s ∈ short ∨ s ∈ other) ∧ s.IsInfix z) ∧
      ReflTransGen (fun u v => ¬M u ∧ I u v) z y := by
  obtain ⟨b, thin, add⟩ := remove_triples insert y
  have row := (row_options insert codes right add).mpr d
  obtain ⟨p,q,bp,mp,pq,nq,tail⟩ := last_exit add (hold _ _ h row thin) e
  refine ⟨q,(row_options insert codes right (bp.tail pq)).mp row,nq,?_,tail⟩
  obtain ⟨s,t,rfl,rfl⟩ := (insert ..).mp pq
  exact loss _ _ mp nq

include tiles edge insert codes right marked wrap zero launch hold loss in
lemma obstruction
    (bad : ∃ ws : List (List (Fin 3)), ws ≠ [] ∧ 3 ∣ ws.length ∧
      (∀ w ∈ ws, Start w) ∧ ReflTransGen E ws.flatten []) :
    ∃ ws : List (List (Fin 3)), ∃ x z y, ws ≠ [] ∧ 3 ∣ ws.length ∧
      (∀ w ∈ ws, Start w) ∧ ReflTransGen E ws.flatten x ∧ M x ∧ D x z ∧
      ¬M z ∧ (∃ s, (s ∈ short ∨ s ∈ other) ∧ s.IsInfix z) ∧
      ReflTransGen (fun u v => ¬M u ∧ I u v) z y ∧ ¬P y ∧
      ReflTransGen (fun u v => ¬P u ∧ E u v) y [] := by
  obtain ⟨ws,hne,hd,hw,path⟩ := bad
  have start : P ws.flatten := (marked _).mpr ⟨674, launch _ hne hw⟩
  have finish : ¬P [] := by
    intro p
    obtain ⟨n,g⟩ := (marked _).mp p
    rw [List.flatten_replicate_nil] at g
    exact zero g
  obtain ⟨a,b,pre,pa,step,pb,tail⟩ := last_exit path start finish
  have row : D a b := by
    rcases (edge ..).mp step with t | ⟨l,r,rfl,rfl⟩
    · exact t
    · exact (pb (rotation marked wrap pa)).elim
  obtain ⟨n,m⟩ := (marked _).mp pa
  have nz : n ≠ 0 := by rintro rfl; exact zero m
  have clear : ¬ M (List.replicate n b).flatten := fun h => pb ((marked _).mpr ⟨n,h⟩)
  obtain ⟨z,dxz,mz,hit,adds⟩ := lost_mark insert codes right hold loss (copies tiles row n) m clear
  have hp := power_path tiles edge pre n
  rw [power_flatten] at hp
  have later := power_suffix tiles edge marked tail n
  rw [List.flatten_replicate_nil] at later
  refine ⟨(List.replicate n ws).flatten,_,z,_,?_,?_,?_,hp,m,dxz,mz,hit,adds,
    unmarked_power marked pb n,later⟩
  · cases n with
    | zero => exact (nz rfl).elim
    | succ n =>
      rw [List.replicate_succ,List.flatten_cons]
      exact fun h => hne (List.append_eq_nil_iff.mp h).1
  · have size (k : ℕ) : (List.replicate k ws).flatten.length = k * ws.length := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
    rw [size]
    exact dvd_mul_of_dvd_right hd _
  · intro w wmem
    obtain ⟨v,hv,g⟩ := List.mem_flatten.mp wmem
    rw [(List.mem_replicate.mp hv).2] at g
    exact hw _ g

end Reduction

end Rows

open Rows

/- The exclusions are also necessary. The extra insertions can be
absorbed into the output of the last row, preserving its signature. -/
set_option synthInstance.maxHeartbeats 500000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma criterion : OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1.H1 ↔ H1 ∧ H2 := by
  let D (x y : List (Fin 3)) :=
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd
  let L (x : List (Fin 3)) := x.foldr
    (fun a (z : Fin 3 × List (Fin 3 × Fin 3)) =>
      if a = 0 then (z.1 - 1, z.2) else (a-1, (a-1,z.1) :: z.2)) (0,[])
  let R (y : List (Fin 3)) := y.foldr
    (fun b (z : Fin 3 × List (Fin 3 × Fin 3)) =>
      if b = 2 then (z.1 + 1, z.2) else (0, (b,z.1) :: z.2)) (0,[])
  let E (x y : List (Fin 3)) := D x y ∨ ∃ i j, x = i ++ j ∧ y = j ++ i
  let A := Nat.rec (motive := fun _ => List (Fin 3) → Prop) (D [])
    (fun _ Q w => ∃ a u v, D [] a ∧ Q u ∧ D u v ∧ w = a ++ 1 :: v)
  let I (x y : List (Fin 3)) := ∃ a b, x = a ++ b ∧ y = a ++ 2::2::2::b
  let marks : List (List (Fin 3)) :=
    [[2,2,0,1], [1,2,1,2,2], [2,1,0,2,1,2], [1,0,1,0,2], [2,2,2,1,2], [2,2,2,0,2,2],
     [2,2,2,1,0,1], [1,2,1,2,1,0,2], [1,2,1,2,1,1,2], [2,1,0,2,1,0,1], [2,1,0,2,2,2,2],
     [2,1,1,0,1,0,1], [2,1,1,0,1,2,2], [2,2,2,0,2,1,2], [2,2,2,2,2,2,2], [1,0,1,2,1,2,1,2],
     [1,2,1,2,1,1,0,2], [2,1,0,2,1,0,0,1], [2,1,0,2,1,0,0,2], [2,2,2,0,2,1,0,1],
     [1,0,1,2,1,2,1,0,1], [2,1,0,2,2,2,1,0,2], [2,1,1,0,1,2,1,1,2], [2,1,1,0,1,2,1,1,0,1],
     [2,2,0,2,1,0,2,1,0,2], [1,0,1,0,1,0,1,0,1,0,1], [1,2,1,2,1,0,1,0,1,0,1],
     [2,2,2,2,1,1,2,1,2,1,2], [1,2,1,2,1,2,1,2,1,2,1,2], [2,2,2,1,0,2,1,0,2,1,0,2],
     [2,2,0,2,2,0,2,2,0,2,2,0,2,2], [2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2],
     [1,2,1,0,1,2,1,1,2,1,2,1,2,1,0,1,2,1,1,2], [2,2,0,0,2], [1,0,1,1,0,1], [2,2,1,2,1,1,2],
     [1,0,0,2,2,0,2,2], [2,1,1,0,1,2,1,2], [2,2,1,2,1,1,0,1], [2,2,1,2,1,1,0,2],
     [1,0,0,2,2,0,2,1,2], [2,1,0,2,0,2,1,0,2], [1,0,0,2,2,0,2,1,0,2], [1,0,1,2,1,0,1,1,0,2],
     [1,0,0,2,2,0,2,1,0,0,2], [1,0,1,2,1,0,1,2,1,0,1], [2,0,0,2,2,0,2,1,0,0,2],
     [2,2,0,2,1,0,2,2,0,0,1], [1,0,0,1,1,0,1,2,1,1,0,1], [1,0,0,2,1,0,0,1,2,1,0,1],
     [1,0,1,0,1,2,1,1,2,1,1,2], [2,1,0,2,2,1,0,2,2,1,0,2], [2,1,1,2,1,1,0,2,2,1,0,2],
     [2,1,1,2,1,1,2,1,1,2,1,1,2], [2,2,0,2,1,0,2,2,0,2,1,0,2], [2,1,0,2,1,0,2,2,0,2,2,0,2,2],
     [2,1,0,2,2,1,0,2,0,2,1,0,0,1], [1,0,1,0,1,0,1,2,1,0,2,2,0,2,2],
     [2,2,0,2,2,0,2,1,0,0,2,1,0,0,2], [1,0,0,2,1,0,0,2,1,0,0,2,1,0,0,2],
     [1,2,0,2,1,0,0,1,2,1,0,1,2,1,0,1], [1,2,1,2,1,2,1,0,0,2,1,0,2,1,0,2],
     [2,1,0,2,1,0,2,1,0,2,2,1,0,1,0,1], [2,1,1,0,2,0,2,1,0,2,2,0,2,1,0,2],
     [1,0,0,2,1,0,0,2,1,0,0,1,2,1,1,0,2], [2,0,0,1,2,1,1,0,2,2,1,0,2,2,1,0,2],
     [2,2,0,2,2,0,2,2,0,2,1,0,1,2,1,1,2], [2,1,1,2,1,1,2,1,1,0,2,2,0,2,1,0,0,2],
     [1,0,1,2,1,1,0,2,2,1,0,1,0,1,0,1,2,1,1,0,2], [2,1,1,0,2,0,2,1,0,1,2,1,1,2,1,1,2,1,1,0,2],
     [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
     [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,1],
     [2,1,0,2,2,0,2,1,0,0,2,1,0,2,1,0,2,1,0,2,2,0,2,1,0,0,2]]
  let seed := fun (i : ℕ) => marks.getD i []
  let M := fun (w : List (Fin 3)) => ∃ i < 73, (seed i).IsInfix w
  let P := fun (w : List (Fin 3)) => ∃ n, M (List.replicate n w).flatten
  let short : List (List (Fin 3)) :=
    [[1,0,1,2,2,2,0,2], [1,0,2,2,2,1,0,2], [2,2,0,2,2,2,1]]
  let other : List (List (Fin 3)) :=
    [[2,2,0,2,2,2,0,2], [1,0,1,1,0,2,2,2,1], [1,0,2,2,2,1,1,0,1], [2,2,2,1,0,2,2,2,1],
     [2,1,0,2,1,0,2,2,2,1], [2,2,1,2,2,2,2,1,1,2], [2,1,0,2,1,0,2,2,2,0,2],
     [2,1,2,2,2,0,2,1,0,0,1], [2,1,2,2,2,0,2,1,0,0,2], [2,2,1,2,2,2,2,1,1,0,1],
     [2,2,1,2,2,2,2,1,1,0,2], [2,2,2,0,2,1,0,2,2,2,1], [2,1,0,2,0,2,1,2,2,2,0,2],
     [2,1,0,2,0,2,2,2,2,1,0,2], [2,1,2,2,2,0,2,0,2,1,0,2], [1,0,0,2,2,2,2,2,0,2,1,0,2],
     [1,0,1,2,1,0,1,1,2,2,2,0,2], [1,0,1,2,1,0,1,2,2,2,1,0,2], [1,0,1,2,1,0,2,2,2,1,1,0,2],
     [2,1,1,0,1,2,1,1,0,2,2,2,1], [2,2,0,2,1,2,2,2,0,2,1,0,2], [2,2,0,2,2,2,2,1,0,2,1,0,2],
     [1,0,0,2,2,2,2,2,0,2,1,0,0,2], [1,0,1,2,1,0,1,2,1,0,2,2,2,1], [2,0,0,2,2,0,2,1,0,2,2,2,0,2],
     [2,0,0,2,2,0,2,2,2,2,1,0,0,2], [2,0,0,2,2,2,2,2,0,2,1,0,0,2], [2,2,0,2,2,2,2,1,0,2,2,0,0,1],
     [1,0,0,1,1,0,1,2,1,1,0,2,2,2,1], [1,0,0,1,1,0,1,2,2,2,2,1,1,0,1],
     [1,0,0,2,1,0,0,1,2,1,0,2,2,2,1], [1,0,0,2,1,2,2,2,0,0,1,2,1,0,1],
     [1,0,0,2,2,2,2,1,0,0,1,2,1,0,1], [1,0,1,0,1,2,1,1,2,2,2,2,1,1,2],
     [1,0,1,0,1,2,2,2,2,1,1,2,1,1,2], [1,0,2,2,2,0,2,1,0,0,1,2,1,0,1],
     [1,2,2,2,0,0,1,1,0,1,2,1,1,0,1], [2,1,0,2,2,1,0,2,2,1,2,2,2,0,2],
     [2,1,1,2,1,1,0,2,2,1,2,2,2,0,2], [2,1,1,2,1,1,0,2,2,2,2,2,1,0,2],
     [2,1,1,2,2,2,2,1,1,0,2,2,1,0,2], [2,1,1,2,1,1,2,1,1,2,2,2,2,1,1,2],
     [2,1,1,2,1,1,2,2,2,2,1,1,2,1,1,2], [2,1,1,2,2,2,2,1,1,2,1,1,2,1,1,2],
     [2,2,0,2,1,0,2,2,0,2,1,2,2,2,0,2], [2,2,0,2,1,0,2,2,0,2,2,2,2,1,0,2],
     [2,2,0,2,2,2,2,1,0,2,2,0,2,1,0,2], [2,1,0,2,2,1,0,2,0,2,1,0,0,2,2,2,1],
     [2,1,0,2,2,1,0,2,0,2,1,2,2,2,0,0,1], [2,1,0,2,2,1,0,2,0,2,2,2,2,1,0,0,1],
     [2,1,0,2,2,1,2,2,2,0,2,0,2,1,0,0,1], [2,1,2,2,2,0,2,1,0,2,2,0,2,2,0,2,2],
     [1,0,1,0,1,0,1,2,2,2,2,1,0,2,2,0,2,2], [2,2,0,2,2,0,2,1,0,0,2,1,0,2,2,2,0,2],
     [2,2,0,2,2,0,2,1,0,0,2,2,2,2,1,0,0,2], [2,2,0,2,2,0,2,1,0,2,2,2,0,2,1,0,0,2],
     [2,2,0,2,2,0,2,2,2,2,1,0,0,2,1,0,0,2], [2,2,0,2,2,2,2,2,0,2,1,0,0,2,1,0,0,2],
     [1,0,0,2,1,0,0,2,1,0,0,2,1,0,2,2,2,0,2], [1,0,0,2,1,0,0,2,1,0,0,2,2,2,2,1,0,0,2],
     [1,0,0,2,1,0,0,2,1,0,2,2,2,0,2,1,0,0,2], [1,0,0,2,1,0,0,2,2,2,2,1,0,0,2,1,0,0,2],
     [1,0,0,2,1,0,2,2,2,0,2,1,0,0,2,1,0,0,2], [1,0,0,2,2,2,2,1,0,0,2,1,0,0,2,1,0,0,2],
     [1,0,2,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,2], [1,2,0,2,1,0,0,1,2,1,0,1,2,1,0,2,2,2,1],
     [1,2,0,2,1,2,2,2,0,0,1,2,1,0,1,2,1,0,1], [1,2,0,2,2,2,2,1,0,0,1,2,1,0,1,2,1,0,1],
     [1,2,1,2,1,2,1,0,0,2,1,2,2,2,0,2,1,0,2], [1,2,1,2,1,2,1,0,0,2,2,2,2,1,0,2,1,0,2],
     [1,2,2,2,2,0,2,1,0,0,1,2,1,0,1,2,1,0,1], [2,1,1,0,2,0,2,1,0,2,2,0,2,1,2,2,2,0,2],
     [2,1,1,0,2,0,2,1,0,2,2,0,2,2,2,2,1,0,2], [2,1,1,0,2,0,2,2,2,2,1,0,2,2,0,2,1,0,2],
     [2,1,1,2,2,2,0,2,0,2,1,0,2,2,0,2,1,0,2], [1,0,0,2,1,0,0,2,1,0,0,1,2,1,1,2,2,2,0,2],
     [1,0,0,2,1,0,0,2,1,0,0,1,2,2,2,2,1,1,0,2], [1,0,0,2,1,0,0,2,1,2,2,2,0,0,1,2,1,1,0,2],
     [1,0,0,2,1,0,0,2,2,2,2,1,0,0,1,2,1,1,0,2], [1,0,0,2,1,0,2,2,2,0,2,1,0,0,1,2,1,1,0,2],
     [1,0,0,2,2,2,2,1,0,0,2,1,0,0,1,2,1,1,0,2], [1,0,2,2,2,0,2,1,0,0,2,1,0,0,1,2,1,1,0,2],
     [2,0,0,1,2,1,1,0,2,2,1,0,2,2,1,2,2,2,0,2], [2,0,0,1,2,1,1,0,2,2,2,2,2,1,0,2,2,1,0,2],
     [2,0,0,1,2,2,2,2,1,1,0,2,2,1,0,2,2,1,0,2], [2,2,0,2,2,0,2,2,0,2,1,0,1,2,2,2,2,1,1,2],
     [2,1,1,2,1,1,2,1,1,0,2,2,0,2,1,0,2,2,2,0,2], [2,1,1,2,1,1,2,1,1,0,2,2,0,2,2,2,2,1,0,0,2],
     [2,1,1,2,1,1,2,1,1,0,2,2,2,2,2,0,2,1,0,0,2], [2,1,1,2,1,1,2,2,2,2,1,1,0,2,2,0,2,1,0,0,2],
     [2,1,1,2,2,2,2,1,1,2,1,1,0,2,2,0,2,1,0,0,2],
     [1,2,1,0,1,2,1,1,2,1,2,1,2,1,0,1,2,2,2,2,1,1,2],
     [1,0,1,2,1,1,0,2,2,1,0,1,0,1,0,1,2,1,1,2,2,2,0,2],
     [1,0,1,2,1,1,0,2,2,1,0,1,0,1,0,1,2,2,2,2,1,1,0,2],
     [1,0,1,2,2,2,2,1,1,0,2,2,1,0,1,0,1,0,1,2,1,1,0,2],
     [2,1,1,0,2,0,2,1,0,1,2,1,1,2,1,1,2,1,1,2,2,2,0,2],
     [2,1,1,0,2,0,2,1,0,1,2,1,1,2,1,1,2,2,2,2,1,1,0,2],
     [2,1,1,0,2,0,2,1,0,1,2,1,1,2,2,2,2,1,1,2,1,1,0,2],
     [2,1,1,0,2,0,2,1,0,1,2,2,2,2,1,1,2,1,1,2,1,1,0,2],
     [2,1,1,2,2,2,0,2,0,2,1,0,1,2,1,1,2,1,1,2,1,1,0,2],
     [2,1,2,2,2,1,0,2,0,2,1,0,1,2,1,1,2,1,1,2,1,1,0,2],
     [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,2,2,2,1],
     [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,2,2,2,0,0,1],
     [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,2,2,2,1,0,0,1],
     [1,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,2,2,2,0,2,1,0,0,1],
     [1,0,0,1,1,0,2,2,0,2,1,0,0,2,2,2,2,1,0,0,2,1,0,0,1],
     [1,0,0,1,1,0,2,2,0,2,1,0,2,2,2,0,2,1,0,0,2,1,0,0,1],
     [1,0,0,1,1,0,2,2,0,2,2,2,2,1,0,0,2,1,0,0,2,1,0,0,1],
     [1,0,0,1,1,0,2,2,2,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
     [1,0,0,1,2,2,2,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
     [1,0,0,2,2,2,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
     [1,2,2,2,0,0,1,1,0,2,2,0,2,1,0,0,2,1,0,0,2,1,0,0,1],
     [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,2,2,2,1],
     [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,2,2,2,0,0,1],
     [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,2,2,2,1,0,0,1],
     [2,2,0,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,2,2,2,0,2,1,0,0,1],
     [2,2,0,2,1,0,0,1,2,2,2,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,1],
     [2,2,0,2,1,2,2,2,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,1],
     [2,2,0,2,2,2,2,1,0,0,1,2,1,0,2,2,0,2,2,0,2,2,0,2,1,0,0,1],
     [2,1,0,2,2,0,2,1,0,0,2,1,0,2,1,0,2,1,0,2,2,0,2,1,0,2,2,2,0,2],
     [2,1,0,2,2,0,2,1,0,0,2,1,0,2,1,0,2,1,0,2,2,0,2,2,2,2,1,0,0,2],
     [2,1,0,2,2,0,2,2,2,2,1,0,0,2,1,0,2,1,0,2,1,0,2,2,0,2,1,0,0,2]]
  have tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd := fun _ _ => Iff.rfl
  have codes : ∀ x y, D x y ↔ L x = R y := signatures tiles
  have same : (fun x y => L x = R y) = D := by
    funext x y
    exact propext (codes _ _).symm
  have right : ∀ a w, R (a::w) = if a = 2 then ((R w).1 + 1, (R w).2)
      else (0, (a,(R w).1) :: (R w).2) := fun _ _ => rfl
  let exclusion := fun (D : List (Fin 3) → List (Fin 3) → Prop)
      (dict : List (List (Fin 3)))
      (cutAt : (ℕ → List (Fin 3)) → List (Fin 3) → Prop) =>
    let item := fun i => dict.getD i []
    let M := fun (w : List (Fin 3)) => ∃ i < 73, (item i).IsInfix w
    let P w := ∃ n, M (List.replicate n w).flatten
    let E (x y : List (Fin 3)) := D x y ∨ ∃ i j, x = i ++ j ∧ y = j ++ i
    let A := Nat.rec (motive := fun _ => List (Fin 3) → Prop) (D [])
      (fun _ Q w => ∃ a u v, D [] a ∧ Q u ∧ D u v ∧ w = a ++ 1 :: v)
    let I (x y : List (Fin 3)) := ∃ a b, x = a ++ b ∧ y = a ++ 2::2::2::b
    ¬∃ ws : List (List (Fin 3)), ∃ x z y, ws ≠ [] ∧ 3 ∣ ws.length ∧
      (∀ w ∈ ws, A 4 w) ∧ ReflTransGen E ws.flatten x ∧ M x ∧ D x z ∧
      ¬M z ∧ cutAt item z ∧
      ReflTransGen (fun u v => ¬M u ∧ I u v) z y ∧ ¬P y ∧
      ReflTransGen (fun u v => ¬P u ∧ E u v) y []
  let few := fun (_ : ℕ → List (Fin 3)) (z : List (Fin 3)) =>
    ∃ s ∈ short, s.IsInfix z
  let rest := fun (get : ℕ → List (Fin 3)) (z : List (Fin 3)) =>
    ∃ i p q, 4 ≤ i ∧ i < 73 ∧ get i = p ++ q ∧ (p ++ 2::2::2::q).IsInfix z
  let keys : List ℕ :=
    [73, 152, 590, 92, 239, 710, 712, 1361, 1364, 1765, 1781, 1792, 1799, 2129, 2186, 2642, 4088,
     5293, 5294, 6382, 7921, 16022, 16187, 48556, 54254, 66430, 110170, 176144, 332150, 520085,
     4415048, 34768505, 2092747739, 218, 280, 2093, 2411, 5396, 6274, 6275, 7232, 15860, 21692,
     23609, 65072, 70858, 124121, 162784, 186337, 192601, 200867, 431795, 449291, 1349042,
     1465112, 3863924, 3885760, 5385347, 13242476, 15604436, 25166683, 26888744, 34768774,
     35477336, 46813178, 89005295, 119205500, 327806705, 4194331832, 8620831496, 11016433135,
     777786918949, 6190308879482]
  let decode := Nat.rec (motive := fun _ => ℕ → List (Fin 3)) (fun _ => [])
    (fun _ f k => if k = 0 then [] else f (k/3) ++ [⟨k%3,by omega⟩]) 27
  let dictionary := keys.map decode
  have spelling : dictionary = marks := by decide +kernel
  -- Recover the original mark and the insertion point for every
  -- entry of the second list. Each pair uses two bytes, index first.
  let cuts : ℕ := ([
    0x0000000000000648164819480347054708471147144716471847014603460446064609460c460d4610461146134615460245,
    0x03450a450d45104513450344104413441020034306430a430d4310430d42044108410f41024003400640074009400c400f40,
    0x033f063f0c3f0e3f013c093d0b3d033c053c0f3c023b033b063b073b0a3b0b3b0e3b033a063a093a0a3a0d3a073902370638,
    0x09380b380d38033609360b36033506350935033407340a340a330130023105320832033105310b3107300b30032f032e062e,
    0x092e0a2d032c031805180917062b072b082b032a022905290729071303270326021202110612032306090506022205220321] : List ℕ).foldl (fun a b => (a <<< 400) + b) 0
  let source := fun (j : ℕ) => (cuts >>> (16*j)) % 256
  let pos := fun (j : ℕ) => (cuts >>> (16*j+8)) % 256
  have split : ∀ j < other.length, 4 ≤ source j ∧ source j < 73 ∧
      (seed (source j)).take (pos j) ++ 2::2::2::(seed (source j)).drop (pos j) =
      other.getD j [] := by decide +kernel
  have describe : ∀ s ∈ other, ∀ z, s.IsInfix z → rest seed z := by
    intro s hs z g
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hs
    have entry : other.getD j [] = s := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact eq
    obtain ⟨lo,hi,e⟩ := split j hj
    refine ⟨source j, (seed (source j)).take (pos j), (seed (source j)).drop (pos j),
      lo,hi,(List.take_append_drop ..).symm,?_⟩
    rw [e,entry]
    exact g
  have first : H1 ↔ exclusion D marks few := by
    change exclusion (fun x y => L x = R y) dictionary few ↔ _
    rw [same, spelling]
  have second : H2 ↔ exclusion D marks rest := by
    change exclusion (fun x y => L x = R y) dictionary rest ↔ _
    rw [same, spelling]
  rw [first, second]
  constructor
  · intro parent
    have recover (patterns) : exclusion D marks patterns := by
      rintro ⟨ws,x,z,y,hne,hd,hws,pre,_,dxz,_,_,adds,_,tail⟩
      have added : ReflTransGen I z y := ReflTransGen.mono
        (r := fun a b => ¬M a ∧ I a b) (p := I) (fun _ _ h => h.2) z y adds
      have after : ReflTransGen E y [] := ReflTransGen.mono
        (r := fun a b => ¬P a ∧ E a b) (p := E) (fun _ _ h => h.2) y [] tail
      have dxy := (row_options (I := I) (fun _ _ => Iff.rfl) codes right added).mp dxz
      have e : E x y := Or.inl dxy
      exact parent ⟨ws,hne,hd,hws,(pre.tail e).trans after⟩
    exact ⟨recover few, recover rest⟩
  rintro ⟨one,two⟩ bad
  have f := finite_checks tiles (A := A) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have wrap : ∀ a x b, M x → M (a ++ x ++ b) := by
    rintro a x b ⟨i,hi,g⟩
    exact ⟨i,hi,g.trans (List.infix_append ..)⟩
  obtain ⟨ws,x,z,y,hne,hd,hws,pre,mx,dxz,mz,⟨s,hs,t⟩,adds,ny,tail⟩ :=
    obstruction tiles (E := E) (I := I) (P := P) (M := M)
      (Start := A 4) (short := short) (other := other)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) codes right (fun _ => Iff.rfl)
      wrap f.1 f.2.1 f.2.2.1 f.2.2.2 bad
  rcases hs with h | h
  · exact one ⟨ws,x,z,y,hne,hd,hws,pre,mx,dxz,mz,⟨s,h,t⟩,adds,ny,tail⟩
  · exact two ⟨ws,x,z,y,hne,hd,hws,pre,mx,dxz,mz,describe s h z t,adds,ny,tail⟩

theorem main : H1 → H2 → OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1.H1 :=
  fun h k => criterion.mpr ⟨h,k⟩

end OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1_H1_R1
