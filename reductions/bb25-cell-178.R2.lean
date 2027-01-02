import OMAStatements.S_bb25_cell_178
import Mathlib

-- Reduction bb25-cell-178.R2 of BB(2,5): does the machine 1RB3RA3RB4LA1LA_1LB2LA1LA---1RB ever halt?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_bb25_cell_178_R2

-- Thanks to @Loungeless for the stack and right-edge observations.
-- Here we record whole words of crossings between cells.
open OMA.S_bb25_cell_178
open State Symbol

set_option maxHeartbeats 2400000 in
lemma crossing_suffices :
  let send := fun (z : Symbol × List State) (q : State) =>
    match z.1, q with
    | s1, A => (s4, z.2 ++ [A])
    | s2, A => (s4, z.2 ++ [B])
    | s4, A => (s1, z.2)
    | s1, B => (s2, z.2)
    | s2, B => (s1, z.2)
    | _, _ => (s4, z.2 ++ [B, A])
  let emit := fun (d : Symbol) (w : List State) => (w.foldl send (d, [])).2
  let pair := fun w => emit s1 (emit s2 w)
  let block : List State := [B,A,B,A,B]
  let inputs := fun k => (List.replicate k block).flatten
  let next := fun w => (pair w).tail
  (∀ (k j : ℕ) (v : List State), pair (next^[j] (inputs k)) ≠ B :: v) →
    ∀ n : ℕ, run n ≠ none := by
  intro send emit pair block inputs next
  -- The two stacks list their nearest symbol first. An incoming request
  -- enters the right stack. Its reply is an A crossing back to the left.
  let away := fun (q : State) (l r : List Symbol) =>
    (⟨q, l, r.headD s0, r.tail⟩ : Cfg)
  let back := fun (l r : List Symbol) =>
    (⟨A, l.tail, l.headD s0, r⟩ : Cfg)
  let jump := fun (i : ℕ) (c d : Cfg) =>
    ∀ n, i ≤ n → run n = some c → ∃ m, n < m ∧ run m = some d
  have tick {i c d} (e : step c = some d) : jump i c d := by
    intro n _ hn
    exact ⟨n+1, Nat.lt_succ_self n, by rw [run, hn]; exact e⟩
  have chain {i c d e} (p : jump i c d) (q : jump i d e) : jump i c e := by
    intro n hi hn
    obtain ⟨m, h, hm⟩ := p n hi hn
    obtain ⟨k, g, hk⟩ := q m (by omega) hm
    exact ⟨k, by omega, hk⟩
  let reply := fun i q r t => ∀ l, jump i (away q l r) (back l t)
  -- jobs i w r means that the right stack r can answer all the requests
  -- in w, uniformly in the stack to its left, from time i onwards.
  let jobs := fun (i : ℕ) (w : List State) =>
    w.foldr (fun q P r => ∃ t, reply i q r t ∧ P t) (fun _ => True)
  have cons {i q w r} :
      jobs i (q :: w) r ↔ ∃ t, reply i q r t ∧ jobs i w t := Iff.rfl
  -- Verify a single cell. On input B a four sends B and then A.
  have move {i d q w r}
      (hd : d = s1 ∨ d = s2 ∨ d = s4)
      (h : jobs i ((send (d, []) q).2 ++ w) r) :
      ∃ t, reply i q (d :: r) ((send (d, []) q).1 :: t) ∧ jobs i w t := by
    rcases hd with rfl | rfl | rfl <;> cases q
    · obtain ⟨t, e, ht⟩ := cons.mp (show jobs i (A :: w) r from h)
      refine ⟨t, fun l => ?_, ht⟩
      exact chain (tick (d := away A (s3 :: l) r) rfl)
        (chain (e (s3 :: l)) (tick rfl))
    · exact ⟨r, fun _ => tick rfl, h⟩
    · obtain ⟨t, e, ht⟩ := cons.mp (show jobs i (B :: w) r from h)
      refine ⟨t, fun l => ?_, ht⟩
      exact chain (tick (d := away B (s3 :: l) r) rfl)
        (chain (e (s3 :: l)) (tick rfl))
    · exact ⟨r, fun _ => tick rfl, h⟩
    · exact ⟨r, fun _ => tick rfl, h⟩
    · obtain ⟨s, e, hs⟩ := cons.mp (show jobs i (B :: A :: w) r from h)
      obtain ⟨t, f, ht⟩ := cons.mp hs
      refine ⟨t, fun l => ?_, ht⟩
      exact chain (tick (d := away B (s1 :: l) r) rfl)
        (chain (e (s1 :: l)) (chain (tick (d := away A (s3 :: l) s) rfl)
          (chain (f (s3 :: l)) (tick rfl))))
  have accum (w : List State) (d : Symbol) (u : List State) :
      (w.foldl send (d, u)).2 = u ++ emit d w := by
    induction w generalizing d u with
    | nil => simp [emit]
    | cons q w ih =>
      change (w.foldl send (send (d,u) q)).2 = u ++ (w.foldl send (send (d,[]) q)).2
      cases d <;> cases q <;> simp only [send, ih, List.nil_append, List.append_assoc]
  -- A cell can answer a whole word if its neighbor can answer its output.
  have liftCell {i d r} (hd : d = s1 ∨ d = s2 ∨ d = s4) (w : List State)
      (h : jobs i (emit d w) r) : jobs i w (d :: r) := by
    induction w generalizing d r with
    | nil => exact True.intro
    | cons q w ih =>
      let z := send (d, []) q
      change jobs i (w.foldl send (z.1, z.2)).2 r at h
      rw [accum] at h
      obtain ⟨t,e,ht⟩ := move hd h
      have hz : z.1 = s1 ∨ z.1 = s2 ∨ z.1 = s4 := by
        cases d <;> cases q <;> simp [z, send]
      exact cons.mpr ⟨_, e, ih hz ht⟩
  have pairJobs {i r} (w : List State)
      (h : jobs i (pair w) r) : jobs i w (s2 :: s1 :: r) :=
    liftCell (.inr (.inl rfl)) w (liftCell (.inl rfl) (emit s2 w) h)
  have cut {i r} (x y : List State) (h : jobs i (x ++ y) r) : jobs i x r := by
    induction x generalizing r with
    | nil => exact True.intro
    | cons q x ih =>
      obtain ⟨s,e,hs⟩ := cons.mp (show jobs i (q :: (x ++ y)) r from h)
      exact cons.mpr ⟨s,e,ih hs⟩
  have grow (k : ℕ) : inputs (k+1) = block ++ inputs k := by
    simp [inputs, List.replicate_succ]
  -- A new left blank sends BA and finishes as a four. The source
  -- BABAB repeated k+1 times has room for BA and the output of that four.
  have feeds (k : ℕ) : inputs (k+1) = B :: A :: (emit s4 (inputs k) ++ [B,A,B]) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [grow (k+1)]
      have eq : emit s4 (inputs (k+1)) = [B,A,B,B,A] ++ emit s4 (inputs k) := by
        rw [grow k]
        exact accum (inputs k) s4 [B,A,B,B,A]
      rw [eq, ih]
      simp [block]
  have launch {i} (l : List Symbol) (r s t : List Symbol)
      (e : reply i B r s) (f : reply i A s t) :
      jump i ⟨A, l, s0, r⟩ (back l (s4 :: t)) :=
    chain (tick (d := away B (s1 :: l) r) rfl)
      (chain (e (s1 :: l)) (chain (tick (d := away A (s3 :: l) s) rfl)
        (chain (f (s3 :: l)) (tick rfl))))
  have reach (k n : ℕ) (r : List Symbol)
      (hr : run n = some (back [] r)) (h : jobs 0 (inputs k) r) :
      ∃ m t, n + k ≤ m ∧ run m = some (back [] t) := by
    induction k generalizing n r with
    | zero => exact ⟨n,r,le_rfl,hr⟩
    | succ k ih =>
      rw [feeds k] at h
      obtain ⟨s,e,hs⟩ := cons.mp h
      obtain ⟨t,f,ht⟩ := cons.mp hs
      obtain ⟨m,lt,hm⟩ := launch [] r s t e f n (Nat.zero_le _) hr
      have ht' := liftCell (.inr (.inr rfl)) (inputs k) (cut _ _ ht)
      obtain ⟨u,v,hu,hv⟩ := ih m _ hm ht'
      exact ⟨u,v,by omega,hv⟩
  -- A right blank visited in A takes three steps to create a fresh 21.
  have extend (i : ℕ) : reply i A [] [s2,s1] := by
    intro l
    exact chain (tick (d := ⟨B, s1 :: l, s0, []⟩) rfl)
      (chain (tick (d := ⟨B, l, s1, [s1]⟩) rfl) (tick rfl))
  have stop {n m : ℕ} (h : run n = none) (hm : n ≤ m) : run m = none := by
    induction hm with
    | refl => exact h
    | step h ih => rw [run, ih]; rfl
  have finish (h : ∀ k, jobs 0 (inputs k) [s2,s1]) : ∀ n : ℕ, run n ≠ none := by
    intro n hn
    obtain ⟨m,r,hm,hr⟩ := reach n 3 [s2,s1] rfl (h n)
    rw [stop hn (by omega)] at hr
    contradiction
  -- A successful pair consumes at least one B. The only stored credit
  -- in a cell is a single B when its current symbol is two.
  let wt := fun (w : List State) => w.countP (fun q => match q with | A => false | B => true)
  let bonus := fun d : Symbol => match d with | s2 => 1 | _ => 0
  have emitCons (d q w) : emit d (q :: w) =
      (send (d,[]) q).2 ++ emit (send (d,[]) q).1 w :=
    accum w _ _
  have bound (w : List State) (d : Symbol) (hd : d = s1 ∨ d = s2 ∨ d = s4) :
      wt (emit d w) ≤ wt w + bonus d := by
    induction w generalizing d with
    | nil => simp [emit, wt]
    | cons q w ih =>
      have e1 := ih s1 (.inl rfl)
      have e2 := ih s2 (.inr (.inl rfl))
      have e4 := ih s4 (.inr (.inr rfl))
      rw [emitCons]
      rcases hd with rfl | rfl | rfl <;> cases q <;>
        simp [send, wt, bonus] at e1 e2 e4 ⊢ <;> omega
  have loss (w v : List State) (eq : pair w = A :: v) : wt v < wt w := by
    change emit s1 (emit s2 w) = A :: v at eq
    cases w with
    | nil => contradiction
    | cons q w =>
      rw [emitCons] at eq
      cases q with
      | B =>
        change emit s1 (emit s1 w) = A :: v at eq
        have e := bound (emit s1 w) s1 (.inl rfl)
        have f := bound w s1 (.inl rfl)
        rw [eq] at e
        simp [wt, bonus] at e f ⊢
        omega
      | A =>
        change emit s1 (B :: emit s4 w) = A :: v at eq
        rw [emitCons] at eq
        change emit s2 (emit s4 w) = A :: v at eq
        have e := bound w s4 (.inr (.inr rfl))
        cases hx : emit s4 w with
        | nil => rw [hx] at eq; contradiction
        | cons p u =>
          rw [hx, emitCons] at eq
          rw [hx] at e
          cases p with
          | A =>
            change B :: emit s4 u = A :: v at eq
            cases eq
          | B =>
            change emit s1 u = A :: v at eq
            have f := bound u s1 (.inl rfl)
            rw [eq] at f
            simp [wt, bonus] at e f ⊢
            omega
  intro h
  apply finish
  intro k
  have all (b : ℕ) (j : ℕ) (w : List State)
      (hw : next^[j] (inputs k) = w) (hb : wt w ≤ b) :
      jobs 0 w [s2,s1] := by
    induction b using Nat.strong_induction_on generalizing j w with
    | h b ih =>
      apply pairJobs
      cases eq : pair w with
      | nil => exact True.intro
      | cons q v =>
        cases q with
        | B => exact (h k j v (by rw [hw, eq])).elim
        | A =>
          have e : next^[j+1] (inputs k) = v := by
            rw [Function.iterate_succ_apply', hw]
            exact congrArg List.tail eq
          exact cons.mpr ⟨_, extend 0, ih (wt v) (lt_of_lt_of_le (loss w v eq) hb) (j+1) v e le_rfl⟩
  exact all (wt (inputs k)) 0 (inputs k) rfl le_rfl

set_option maxHeartbeats 1800000 in
lemma unary_suffices :
  let send := fun (z : Symbol × List State) (q : State) =>
    match z.1, q with
    | s1, A => (s4, z.2 ++ [A])
    | s2, A => (s4, z.2 ++ [B])
    | s4, A => (s1, z.2)
    | s1, B => (s2, z.2)
    | s2, B => (s1, z.2)
    | _, _ => (s4, z.2 ++ [B, A])
  let emit := fun (d : Symbol) (w : List State) => (w.foldl send (d, [])).2
  let t := emit s4
  let project := fun w => emit s2 (t w)
  let skip := fun (w : List State) =>
    (w.dropWhile (fun q => match q with | A => false | B => true)).tail
  let advance := fun w => skip (project w)
  (∀ (k j : ℕ) (v : List State),
    emit s1 (project (advance^[j] (List.replicate k B))) ≠ B :: v) →
    ∀ n : ℕ, run n ≠ none := by
  intro send emit t project skip advance h
  let pair := fun w => emit s1 (emit s2 w)
  let block : List State := [B,A,B,A,B]
  let inputs := fun k => (List.replicate k block).flatten
  let next := fun w => (pair w).tail
  have accum (w : List State) (d : Symbol) (u : List State) :
      (w.foldl send (d, u)).2 = u ++ emit d w := by
    induction w generalizing d u with
    | nil => simp [emit]
    | cons q w ih =>
      change (w.foldl send (send (d,u) q)).2 = u ++ (w.foldl send (send (d,[]) q)).2
      cases d <;> cases q <;> simp only [send, ih, List.nil_append, List.append_assoc]
  have emitCons (d q w) : emit d (q :: w) =
      (send (d,[]) q).2 ++ emit (send (d,[]) q).1 w :=
    accum w _ _
  have trim (w : List State) :
      (emit s1 w).tail = t (skip w) ∧ (emit s2 w).tail = t (skip w) := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons q w ih =>
      rw [emitCons, emitCons s2]
      cases q with
      | A => exact ⟨rfl,rfl⟩
      | B => exact ⟨ih.2,ih.1⟩
  let streams := fun k => (List.replicate k [A,B,A]).flatten
  have e0 (k : ℕ) : emit s2 (inputs k) = streams k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : inputs (k+1) = block ++ inputs k := by simp [inputs, List.replicate_succ]
      have h2 : streams (k+1) = [A,B,A] ++ streams k := by simp [streams,List.replicate_succ]
      rw [h1, h2, ← ih]
      exact accum (inputs k) s2 [A,B,A]
  have e1 (k : ℕ) : emit s1 (streams k) = streams k ∧ t (streams k) = List.replicate k B := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      have h1 : streams (k+1) = [A,B,A] ++ streams k := by simp [streams, List.replicate_succ]
      rw [h1, List.replicate_succ]
      constructor
      · exact (accum (streams k) s1 [A,B,A]).trans (congrArg ([A,B,A] ++ ·) ih.1)
      · exact (accum (streams k) s4 [B]).trans (congrArg (B :: ·) ih.2)
  have enter (k : ℕ) : pair (inputs (k+1)) = A :: B :: A :: streams k := by
    change emit s1 (emit s2 (inputs (k+1))) = _
    rw [e0, (e1 _).1]
    simp [streams, List.replicate_succ]
  have seed (k : ℕ) : pair (next (inputs (k+1))) = A :: t (List.replicate k B) := by
    have h0 : next (inputs (k+1)) = B :: A :: streams k := congrArg List.tail (enter k)
    rw [h0]
    have h1 : emit s2 (B :: A :: streams k) = A :: List.replicate k B :=
      (accum (streams k) s4 [A]).trans (congrArg (A :: ·) (e1 k).2)
    change emit s1 (emit s2 (B :: A :: streams k)) = _
    rw [h1]
    exact accum _ s4 [A]
  -- After two layers the entire initial word has become a unary seed.
  have orbit (k j : ℕ) :
      next^[j+2] (inputs (k+1)) = t (advance^[j] (List.replicate k B)) := by
    induction j with
    | zero => exact congrArg List.tail (seed k)
    | succ j ih =>
      rw [Nat.succ_add, Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact (trim _).1
  apply crossing_suffices
  intro k j v
  change pair (next^[j] (inputs k)) ≠ B :: v
  cases k with
  | zero =>
    have nilIter : next^[j] (inputs 0) = [] := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [nilIter]
    change ([] : List State) ≠ B :: v
    simp
  | succ k =>
    match j with
    | 0 =>
      change pair (inputs (k+1)) ≠ B :: v
      rw [enter]
      simp
    | 1 =>
      change pair (next (inputs (k+1))) ≠ B :: v
      rw [seed]
      simp
    | j + 2 =>
      rw [orbit]
      exact h k j v

-- Read a crossing word from the left. emit d processes one cell with
-- initial symbol d. The map t starts at four. It reads the following
-- disjoint tokens, ignoring an unfinished last token.
--   B            goes to BA
--   A B^(2m) A   goes to A
--   A B^(2m+1) A goes to B
-- Start with a unary word of Bs. One round takes t, processes the result
-- from symbol two, and deletes through the first A, or deletes everything
-- if there is no A. At depth j only the seed of length 27 * 18^j is needed.
-- H1 and H2 concern the beginning of the word obtained by applying t at
-- that depth. After an even run of Bs and one A, count the consecutive
-- odd-gap tokens. H1 rules out an even count ending at an even-gap token.
-- H2 rules out an odd count ending at a bare B. Testing internal factors
-- would be too strong. Future checks can stop as soon as a prefix settles
-- the test, since every word operation here preserves prefixes.

def H1 : Prop :=
  let send := fun (z : Symbol × List State) (q : State) =>
    match z.1, q with
    | s1, A => (s4, z.2 ++ [A])
    | s2, A => (s4, z.2 ++ [B])
    | s4, A => (s1, z.2)
    | s1, B => (s2, z.2)
    | s2, B => (s1, z.2)
    | _, _ => (s4, z.2 ++ [B, A])
  let emit := fun (d : Symbol) (w : List State) => (w.foldl send (d, [])).2
  let t := emit s4
  let project := fun w => emit s2 (t w)
  let skip := fun (w : List State) =>
    (w.dropWhile (fun q => match q with | A => false | B => true)).tail
  let advance := fun w => skip (project w)
  let tiles := fun (ns : List ℕ) =>
    ns.flatMap (fun n => A :: (List.replicate (2*n+1) B ++ [A]))
  ∀ (j r : ℕ) (ns : List ℕ) (m : ℕ) (v : List State), ns.length % 2 = 0 →
    t (advance^[j] (List.replicate (27 * 18^j) B)) ≠
      List.replicate (2*r) B ++ A :: (tiles ns ++ A :: (List.replicate (2*m) B ++ A :: v))

def H2 : Prop :=
  let send := fun (z : Symbol × List State) (q : State) =>
    match z.1, q with
    | s1, A => (s4, z.2 ++ [A])
    | s2, A => (s4, z.2 ++ [B])
    | s4, A => (s1, z.2)
    | s1, B => (s2, z.2)
    | s2, B => (s1, z.2)
    | _, _ => (s4, z.2 ++ [B, A])
  let emit := fun (d : Symbol) (w : List State) => (w.foldl send (d, [])).2
  let t := emit s4
  let project := fun w => emit s2 (t w)
  let skip := fun (w : List State) =>
    (w.dropWhile (fun q => match q with | A => false | B => true)).tail
  let advance := fun w => skip (project w)
  let tiles := fun (ns : List ℕ) =>
    ns.flatMap (fun n => A :: (List.replicate (2*n+1) B ++ [A]))
  ∀ (j r : ℕ) (ns : List ℕ) (v : List State), ns.length % 2 = 1 →
    t (advance^[j] (List.replicate (27 * 18^j) B)) ≠
      List.replicate (2*r) B ++ A :: (tiles ns ++ B :: v)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb25_cell_178.main := by
  intro h1 h2
  let send := fun (z : Symbol × List State) (q : State) =>
    match z.1, q with
    | s1, A => (s4, z.2 ++ [A])
    | s2, A => (s4, z.2 ++ [B])
    | s4, A => (s1, z.2)
    | s1, B => (s2, z.2)
    | s2, B => (s1, z.2)
    | _, _ => (s4, z.2 ++ [B, A])
  let emit := fun (d : Symbol) (w : List State) => (w.foldl send (d, [])).2
  let t := emit s4
  let project := fun w => emit s2 (t w)
  let skip := fun (w : List State) =>
    (w.dropWhile (fun q => match q with | A => false | B => true)).tail
  let advance := fun w => skip (project w)
  let tiles := fun (ns : List ℕ) =>
    ns.flatMap (fun n => A :: (List.replicate (2*n+1) B ++ [A]))
  have accum (w : List State) (d : Symbol) (u : List State) :
      (w.foldl send (d, u)).2 = u ++ emit d w := by
    induction w generalizing d u with
    | nil => simp [emit]
    | cons q w ih =>
      change (w.foldl send (send (d,u) q)).2 = u ++ (w.foldl send (send (d,[]) q)).2
      cases d <;> cases q <;> simp only [send, ih, List.nil_append, List.append_assoc]
  have gap (w : List State) : ∃ n : ℕ,
      w = List.replicate n B ∨ ∃ v, w = List.replicate n B ++ A :: v := by
    induction w with
    | nil => exact ⟨0, .inl rfl⟩
    | cons q w ih =>
      cases q with
      | A => exact ⟨0,.inr ⟨w,rfl⟩⟩
      | B =>
        obtain ⟨n, he | ⟨v,he⟩⟩ := ih
        · exact ⟨n+1, .inl (by rw [he, List.replicate_succ])⟩
        · exact ⟨n+1, .inr ⟨v,by rw [he, List.replicate_succ]; rfl⟩⟩
  have evenRun (n : ℕ) (v : List State) :
      emit s1 (List.replicate (2*n) B ++ v) = emit s1 v ∧
      emit s2 (List.replicate (2*n) B ++ v) = emit s2 v := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ]
      exact ih
  have emptyRun (n : ℕ) :
      emit s1 (List.replicate n B) = [] ∧ emit s2 (List.replicate n B) = [] := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [List.replicate_succ]
      exact ⟨ih.2,ih.1⟩
  have out1 (v : List State) : emit s1 (A :: v) = A :: t v := accum v s4 [A]
  have out2 (v : List State) : emit s2 (A :: v) = B :: t v := accum v s4 [B]
  have raw (v : List State) : t (B :: v) = B :: A :: t v := accum v s4 [B,A]
  have token (n : ℕ) (v : List State) :
      t (A :: (List.replicate (2*n) B ++ A :: v)) = A :: t v ∧
      t (A :: (List.replicate (2*n+1) B ++ A :: v)) = B :: t v := by
    rw [List.replicate_succ]
    exact ⟨(evenRun n (A :: v)).1.trans (out1 v), (evenRun n (A :: v)).2.trans (out2 v)⟩
  let bad := fun (p : ℕ) (w : List State) =>
    (∃ (ns : List ℕ) (m : ℕ) (v : List State), ns.length % 2 = p ∧
      w = tiles ns ++ A :: (List.replicate (2*m) B ++ A :: v)) ∨
    (∃ (ns : List ℕ) (v : List State), ns.length % 2 ≠ p ∧ w = tiles ns ++ B :: v)
  have prepend (p n : ℕ) (w : List State) (hp : p ≤ 1) (h : bad (1-p) w) :
      bad p (A :: (List.replicate (2*n+1) B ++ A :: w)) := by
    rcases h with ⟨ns,m,v,hn,rfl⟩ | ⟨ns,v,hn,rfl⟩
    · exact .inl ⟨n :: ns,m,v, by rw [List.length_cons]; omega,
        by simp [tiles, List.append_assoc]⟩
    · exact .inr ⟨n :: ns,v, by rw [List.length_cons]; omega,
        by simp [tiles, List.append_assoc]⟩
  -- Each complete odd gap produces a B and switches the parity test.
  -- The first even gap sends A. A bare B sends BA and ends the test.
  have decode (n : ℕ) (w : List State) (hw : w.length ≤ n) :
      (∀ v, emit s2 (t w) = B :: v → bad 0 w) ∧
      (∀ v, emit s1 (t w) = B :: v → bad 1 w) := by
    induction n generalizing w with
    | zero =>
      have hw' : w = [] := by simpa using hw
      subst w
      constructor <;> intro v e <;> contradiction
    | succ n ih =>
      cases w with
      | nil => constructor <;> intro v e <;> contradiction
      | cons q w =>
        cases q with
        | B =>
          constructor
          · intro v e
            rw [raw] at e
            change emit s1 (A :: t w) = B :: v at e
            rw [out1] at e
            cases e
          · exact fun _ _ => .inr ⟨[],w,by decide,rfl⟩
        | A =>
          obtain ⟨m, rfl | ⟨u, rfl⟩⟩ := gap w
          · have em : t (A :: List.replicate m B) = [] := (emptyRun m).1
            rw [em]
            constructor <;> intro v e <;> contradiction
          · have hlen : u.length ≤ n := by simp at hw; omega
            rcases (show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega) with he | ho
            · rw [he]
              constructor
              · exact fun _ _ => .inl ⟨[],m/2,u,rfl,rfl⟩
              · intro v e
                rw [(token _ _).1, out1] at e
                cases e
            · rw [ho]
              have tail := ih u hlen
              constructor
              · intro v e
                rw [(token _ _).2] at e
                exact prepend 0 _ u (by decide) (tail.2 v e)
              · intro v e
                rw [(token _ _).2] at e
                exact prepend 1 _ u (by decide) (tail.1 v e)
  -- For every consumed prefix one of m functions computes all remaining
  -- output from the remaining input. The numbers multiply under composition.
  let size := fun (f : List State → List State) (m : ℕ) =>
    ∃ a : Fin m → List State → List State,
      ∀ u, ∃ i, ∀ v, f (u ++ v) = f u ++ a i v
  have compose {f g m n} (hf : size f m) (hg : size g n) :
      size (fun w => f (g w)) (m*n) := by
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨fun i w => a (finProdFinEquiv.symm i).1 (b (finProdFinEquiv.symm i).2 w), ?_⟩
    intro u
    obtain ⟨i,hi⟩ := ha (g u)
    obtain ⟨j,hj⟩ := hb u
    refine ⟨finProdFinEquiv (i,j), ?_⟩
    intro v
    simp only [hj,hi,Equiv.symm_apply_apply]
  have single (d : Symbol) (hd : d = s1 ∨ d = s2 ∨ d = s4) : size (emit d) 3 := by
    refine ⟨fun i => if i = 0 then emit s1 else if i = 1 then emit s2 else emit s4, ?_⟩
    intro u
    have possible (v : List State) (e : Symbol) (t0 : List State)
        (he : e = s1 ∨ e = s2 ∨ e = s4) :
        (v.foldl send (e,t0)).1 = s1 ∨ (v.foldl send (e,t0)).1 = s2 ∨
          (v.foldl send (e,t0)).1 = s4 := by
      induction v generalizing e t0 with
      | nil => exact he
      | cons q v ih =>
        apply ih (send (e,t0) q).1 (send (e,t0) q).2
        cases e <;> cases q <;> simp [send]
    let s := (u.foldl send (d,[])).1
    have r (v : List State) : emit d (u ++ v) = emit d u ++ emit s v := by
      unfold emit
      rw [List.foldl_append]
      exact accum v s (emit d u)
    rcases (show s = s1 ∨ s = s2 ∨ s = s4 from possible u d [] hd) with hs|hs|hs
    · exact ⟨0, fun v => by rw [r,hs]; rfl⟩
    · exact ⟨1, fun v => by rw [r,hs]; rfl⟩
    · exact ⟨2, fun v => by rw [r,hs]; rfl⟩
  have sk : size skip 2 := by
    refine ⟨fun i => if i = 0 then skip else id, ?_⟩
    intro u
    induction u with
    | nil => exact ⟨0,fun _ => rfl⟩
    | cons q u ih =>
      cases q with
      | A => exact ⟨1, fun _ => rfl⟩
      | B => exact ih
  have one := single s1 (.inl rfl)
  have two := single s2 (.inr (.inl rfl))
  have four := single s4 (.inr (.inr rfl))
  have nine : size project (3*3) := compose two four
  have phase : size advance (2*(3*3)) := compose sk nine
  have orbitSize (j : ℕ) : size (advance^[j]) (18^j) := by
    induction j with
    | zero => exact ⟨fun _ => id, fun _ => ⟨0,fun _ => rfl⟩⟩
    | succ j ih =>
      rw [pow_succ,Function.iterate_succ]
      exact compose (f := advance^[j]) (g := advance) (m := 18^j) (n := 18) ih phase
  -- A shortest unary input producing an initial B cannot have two equal
  -- residual functions before it produces output. Delete the intervening
  -- block to see this. All longer inputs retain that first letter.
  have detect {f N} (hf : size f N) (k : ℕ) (v : List State)
      (hit : f (List.replicate k B) = B :: v) :
      ∃ u, f (List.replicate N B) = B :: u := by
    classical
    obtain ⟨a,ha⟩ := hf
    let p := fun m => ∃ u, f (List.replicate m B) = B :: u
    have ex : ∃ m, p m := ⟨k,v,hit⟩
    let m := Nat.find ex
    obtain ⟨w,hw⟩ := (show p m from Nat.find_spec ex)
    have silent (i : ℕ) (hi : i < m) : f (List.replicate i B) = [] := by
      obtain ⟨s,hs⟩ := ha (List.replicate i B)
      have e := hw
      conv_lhs at e => rw [← Nat.add_sub_of_le hi.le, List.replicate_add, hs]
      cases he : f (List.replicate i B) with
      | nil => rfl
      | cons q t0 =>
        rw [he, List.cons_append] at e
        have eq := (List.cons.inj e).1
        exact (Nat.find_min ex hi ⟨t0, by rw [he,eq]⟩).elim
    choose idx hidx using fun (i : Fin m) => ha (List.replicate i.val B)
    have diff (i j : Fin m) (lt : i.val < j.val) (eij : idx i = idx j) : False := by
      have e := hw
      conv_lhs at e => rw [← Nat.add_sub_of_le j.isLt.le, List.replicate_add, hidx j,
        silent j.val j.isLt, List.nil_append]
      apply Nat.find_min ex (show i.val + (m-j.val) < m by omega)
      exact ⟨w,by rw [List.replicate_add,hidx i,silent i.val i.isLt,List.nil_append,eij,e]⟩
    have inj : Function.Injective idx := by
      intro i j heq
      rcases lt_trichotomy i.val j.val with lt|eq|gt
      · exact (diff i j lt heq).elim
      · exact Fin.ext eq
      · exact (diff j i gt heq.symm).elim
    have le : m ≤ N := by simpa using Fintype.card_le_of_injective idx inj
    obtain ⟨r,hr⟩ := ha (List.replicate m B)
    refine ⟨w ++ a r (List.replicate (N-m) B), ?_⟩
    conv_lhs => rw [← Nat.add_sub_of_le le, List.replicate_add, hr, hw, List.cons_append]
  apply unary_suffices
  intro k j v orig
  let F := fun w => emit s1 (project (advance^[j] w))
  have output : size (fun w => emit s1 (project w)) (3 * (3*3)) := compose one nine
  have full : size F (27 * 18^j) :=
    compose (f := fun w => emit s1 (project w)) (g := advance^[j]) (m := 27) (n := 18^j)
      output (orbitSize j)
  obtain ⟨u,e⟩ := detect (f := F) (N := 27 * 18^j) full k v orig
  let z := t (advance^[j] (List.replicate (27 * 18^j) B))
  change emit s1 (emit s2 z) = B :: u at e
  obtain ⟨m,h0 | ⟨w,h0⟩⟩ := gap z
  · rw [h0, (emptyRun m).2] at e
    contradiction
  · rw [h0] at e
    rcases (show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega) with he | ho
    · rw [he, (evenRun _ _).2, out2] at e
      have hb := (decode w.length w le_rfl).1 u e
      rw [he] at h0
      rcases hb with ⟨ns,r,u,hn,rfl⟩ | ⟨ns,u,hn,rfl⟩
      · exact h1 j (m/2) ns r u hn h0
      · exact h2 j (m/2) ns u (by omega) h0
    · rw [ho, List.replicate_succ] at e
      change emit s1 (emit s1 (List.replicate (2*(m/2)) B ++ A :: w)) = B :: u at e
      rw [(evenRun _ _).1, out1, out1] at e
      cases e

end OMA.R_bb25_cell_178_R2
