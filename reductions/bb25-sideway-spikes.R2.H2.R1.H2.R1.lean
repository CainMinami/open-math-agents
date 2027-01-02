import OMAReductions.R_bb25_sideway_spikes_R2_H2_R1

/-!
# Sideway Spikes — shifting at a second zero

-- Credit: @djinyus
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420989
-- Credit: @mikkolaaks0 (go, drain and the one-block sweep)
-- Credit: @PythonProgrammer77, @csjune, @kkvirani (frames and milestones)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431907
-- Credit: @djinyus (two-block sweep, reproduced for the sibling step)

Encode 2 by false and 3 by true. For 440 followed by j fours, j ≥ 4,
the two-block sweep preserves the beginning 23,22 of the second block.
A second zero shifts the pairs by one place. A short calculation gives
two blocks again, enabling an arbitrary run of fours up to the first 2.
Small j need separate treatment. The case j = 2 followed after the
second zero by at least one four cannot be treated by this rule.
-/

namespace OMA.R_bb25_sideway_spikes_R2_H2_R1_H2_R1
open OMA.S_bb25_sideway_spikes State Symbol

-- Append a fixed number of transitions using only the table.
private theorem go (t : ℕ) {c : Cfg} (e : run t = some c) (d : ℕ) :
    run (t+d) = (fun o : Option Cfg => o.bind step)^[d] (some c) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    rw [Nat.add_succ,run,ih,Function.iterate_succ_apply']

-- Turn a clean B pass on any remaining frames into the required fresh word.
private theorem drain (ys : List Symbol)
    (hy : ∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4)
    (w : List Bool) (t : ℕ)
    (e : run t = some ⟨B,((ys.flatMap (fun x => [s0,x])) ++ [s0,s1]).tail,s0,
      w.map (fun d => if d then s3 else s2)⟩) :
    ∃ t' > t, ∃ v : List Bool,
      run t' = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩ := by
  induction ys generalizing t w with
  | nil => exact ⟨t+2,by omega,false::w,go t e 2⟩
  | cons x ys ih =>
    have tail (y) (h : y ∈ ys) := hy y (List.mem_cons_of_mem _ h)
    let L := (ys.flatMap (fun x => [s0,x])) ++ [s0,s1]
    have eq : L = s0::L.tail := by cases ys <;> rfl
    change run t = some ⟨B,x::L,s0,_⟩ at e
    rw [eq] at e
    rcases hy x (by simp) with rfl | rfl | rfl
    · obtain ⟨s,h,v,hv⟩ := ih tail (false::false::w) (t+2) (go t e 2)
      exact ⟨s,by omega,v,hv⟩
    · obtain ⟨s,h,v,hv⟩ := ih tail (true::false::w) (t+2) (go t e 2)
      exact ⟨s,by omega,v,hv⟩
    · obtain ⟨s,h,v,hv⟩ := ih tail (false::true::w) (t+4) (go t e 4)
      exact ⟨s,by omega,v,hv⟩

-- Pairs 22 and 23 carry any valid sweep through unchanged.
private theorem carry (ps R S : List Bool)
    (base : ∀ (x : Symbol) (xs : List Symbol) (t : ℕ),
      run t = some ⟨A,x::xs,
        ((R).map (fun d => if d then s3 else s2)).headD s0,
        ((R).map (fun d => if d then s3 else s2)).tail⟩ →
      ∃ s > t, run s = some ⟨B,xs,x,
        (S).map (fun d => if d then s3 else s2)⟩) :
    ∀ (x : Symbol) (xs : List Symbol) (t : ℕ),
      run t = some ⟨A,x::xs,
        (((ps).flatMap (fun d => [false,d]) ++ R).map (fun d => if d then s3 else s2)).headD s0,
        (((ps).flatMap (fun d => [false,d]) ++ R).map (fun d => if d then s3 else s2)).tail⟩ →
      ∃ s > t, run s = some ⟨B,xs,x,
        ((ps).flatMap (fun d => [false,d]) ++ S).map (fun d => if d then s3 else s2)⟩ := by
  induction ps with
  | nil => exact base
  | cons a ps ih =>
    intro x xs t e
    cases a
    · obtain ⟨s,hs,h⟩ := ih s0 (s0::x::xs) (t+4) (go t e 4)
      exact ⟨s+2,by omega,go s h 2⟩
    · obtain ⟨s,hs,h⟩ := ih s0 (s4::x::xs) (t+2) (go t e 2)
      exact ⟨s+4,by omega,go s h 4⟩

private theorem singlePass (ps : List Bool) (b : Bool) :
    ∃ (qs : List Bool) (d : Bool),
    ∀ (x : Symbol) (xs : List Symbol) (t : ℕ),
      run t = some ⟨A,x::xs,
        (((ps).flatMap (fun d => [false,d]) ++ [true,b]).map (fun d => if d then s3 else s2)).headD s0,
        (((ps).flatMap (fun d => [false,d]) ++ [true,b]).map (fun d => if d then s3 else s2)).tail⟩ →
      ∃ s > t, run s = some ⟨B,xs,x,
        ((qs).flatMap (fun d => [false,d]) ++ [true,d]).map (fun d => if d then s3 else s2)⟩ := by
  cases b
  · refine ⟨ps,true,carry ps _ _ ?_⟩
    intro x xs t e
    exact ⟨t+3,by omega,go t e 3⟩
  · refine ⟨ps ++ [true,false],false,?_⟩
    simp only [List.flatMap_append,List.append_assoc]
    apply carry
    intro x xs t e
    exact ⟨t+29,by omega,go t e 29⟩

private theorem doublePass (ps : List Bool) (b : Bool) (qs : List Bool) (d : Bool) :
    ∃ (c : Bool) (us : List Bool) (f : Bool),
    ∀ (x : Symbol) (xs : List Symbol) (t : ℕ),
      run t = some ⟨A,x::xs,
        (((ps).flatMap (fun d => [false,d]) ++ true::b::((qs).flatMap (fun d => [false,d]) ++ [true,d])).map (fun d => if d then s3 else s2)).headD s0,
        (((ps).flatMap (fun d => [false,d]) ++ true::b::((qs).flatMap (fun d => [false,d]) ++ [true,d])).map (fun d => if d then s3 else s2)).tail⟩ →
      ∃ s > t, run s = some ⟨B,xs,x,
        ((ps).flatMap (fun d => [false,d]) ++ true::c::((us).flatMap (fun d => [false,d]) ++ [true,f])).map (fun d => if d then s3 else s2)⟩ := by
  cases b
  · refine ⟨true,qs,d,carry ps _ _ ?_⟩
    intro x xs t e
    exact ⟨t+3,by omega,go t e 3⟩
  · obtain ⟨us,f,sw⟩ := singlePass qs d
    refine ⟨false,us,f,carry ps _ _ ?_⟩
    intro x xs t e
    obtain ⟨s,hs,h⟩ := sw s0 (s2::x::xs) (t+2) (go t e 2)
    exact ⟨s+2,by omega,go s h 2⟩

-- With two blocks we can cross arbitrarily many remaining 4s and exit at 2.
private theorem afterZero (j : ℕ) (ps : List Bool) (b : Bool) (qs : List Bool) (d : Bool)
    (l : List Symbol) (t : ℕ)
    (e : run t = some ⟨A,
      ((List.replicate j [s4,s0]).flatten ++ s2::s0::l).tail,
      ((List.replicate j [s4,s0]).flatten ++ s2::s0::l).headD s0,
      s3 :: ((ps).flatMap (fun d => [false,d]) ++ true::b::((qs).flatMap (fun d => [false,d]) ++ [true,d])).map (fun d => if d then s3 else s2)⟩) :
    ∃ t' > t, ∃ v : List Bool,
      run t' = some ⟨B,l,s0,v.map (fun d => if d then s3 else s2)⟩ := by
  induction j generalizing ps b qs d t with
  | zero =>
    obtain ⟨c,us,f,sw⟩ := doublePass ps b qs d
    obtain ⟨s,hs,h⟩ := sw s0 (s4::s0::l) (t+2) (go t e 2)
    exact ⟨s+4,by omega,false::true::((ps).flatMap (fun d => [false,d]) ++ true::c::((us).flatMap (fun d => [false,d]) ++ [true,f])),go s h 4⟩
  | succ j ih =>
    let T := (List.replicate j [s4,s0]).flatten ++ s2::s0::l
    obtain ⟨c,us,f,sw⟩ := doublePass ps b qs d
    obtain ⟨s,hs,h⟩ := sw s0 (s0::s1::T) (t+4) (go t e 4)
    obtain ⟨u,hu,v,hv⟩ := ih (false::ps) c us f (s+3) (go s h 3)
    exact ⟨u,by omega,v,hv⟩

private theorem newSweep (n : ℕ) (c : Bool) (R : List Bool) :
    ∀ (x : Symbol) (xs : List Symbol) (t : ℕ),
      run t = some ⟨A,x::xs,
        ((false :: ((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::true::c::false::true::false::false::R)).map (fun d => if d then s3 else s2)).headD s0,
        ((false :: ((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::true::c::false::true::false::false::R)).map (fun d => if d then s3 else s2)).tail⟩ →
      ∃ s > t, run s = some ⟨B,xs,x,
        ((List.replicate (n+1) false).flatMap (fun d => [false,d]) ++ true::false::c::c::true::(!c)::false::R).map (fun d => if d then s3 else s2)⟩ := by
  induction n with
  | zero =>
    intro x xs t e
    cases c
    · exact ⟨t+19,by omega,go t e 19⟩
    · exact ⟨t+13,by omega,go t e 13⟩
  | succ n ih =>
    intro x xs t e
    obtain ⟨s,hs,h⟩ := ih s0 (s0::x::xs) (t+4) (go t e 4)
    exact ⟨s+2,by omega,go s h 2⟩

private theorem newAlignment (n : ℕ) (c : Bool) (R : List Bool) :
    false :: ((List.replicate n false).flatMap (fun d => [false,d]) ++ true::false::c::c::true::(!c)::false::R) =
      (List.replicate n false ++ (if c then [true,true] else [true,false,true])).flatMap (fun d => [false,d]) ++ true::c::(((if c then [false] else [])).flatMap (fun d => [false,d]) ++ R) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,List.flatMap_cons,List.nil_append]
    exact congrArg (fun w => false::false::w) ih

private theorem marked (n : ℕ) (b : Bool) (qs : List Bool) (d : Bool) :
    ∃ (c : Bool) (us : List Bool) (f : Bool),
    ∀ (x : Symbol) (xs : List Symbol) (t : ℕ),
      run t = some ⟨A,x::xs,
        (((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::true::b::false::true::false::false::((qs).flatMap (fun d => [false,d]) ++ [true,d])).map (fun d => if d then s3 else s2)).headD s0,
        (((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::true::b::false::true::false::false::((qs).flatMap (fun d => [false,d]) ++ [true,d])).map (fun d => if d then s3 else s2)).tail⟩ →
      ∃ s > t, run s = some ⟨B,xs,x,
        ((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::true::c::false::true::false::false::((us).flatMap (fun d => [false,d]) ++ [true,f])).map (fun d => if d then s3 else s2)⟩ := by
  cases b
  · refine ⟨true,qs,d,carry (List.replicate n false) _ _ ?_⟩
    intro x xs t e
    exact ⟨t+9,by omega,go t e 9⟩
  · obtain ⟨us,f,sw⟩ := singlePass qs d
    refine ⟨false,us,f,carry (List.replicate n false) _ _ ?_⟩
    intro x xs t e
    obtain ⟨s,hs,h⟩ := carry [true,false] _ _ sw s0 (s2::s0::s4::x::xs) (t+4) (go t e 4)
    exact ⟨s+6,by omega,go s h 6⟩

private theorem secondZero (k j n : ℕ) (b : Bool) (qs : List Bool) (d : Bool)
    (l : List Symbol) (t : ℕ)
    (e : run t = some ⟨A,
      ((List.replicate k [s4,s0]).flatten ++ s0::s0::
        ((List.replicate j [s4,s0]).flatten ++ s2::s0::l)).tail,
      ((List.replicate k [s4,s0]).flatten ++ s0::s0::
        ((List.replicate j [s4,s0]).flatten ++ s2::s0::l)).headD s0,
      s3 :: ((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::true::b::false::true::false::false::((qs).flatMap (fun d => [false,d]) ++ [true,d])).map (fun d => if d then s3 else s2)⟩) :
    ∃ t' > t, ∃ v : List Bool,
      run t' = some ⟨B,l,s0,v.map (fun d => if d then s3 else s2)⟩ := by
  induction k generalizing n b qs d t with
  | zero =>
    let U := (List.replicate j [s4,s0]).flatten ++ s2::s0::l
    obtain ⟨c,us,f,pre⟩ := marked n b qs d
    let R := (us).flatMap (fun d => [false,d]) ++ [true,f]
    obtain ⟨s,hs,h⟩ := pre s0 (s1::s0::U) (t+2) (go t e 2)
    obtain ⟨v,hv,h'⟩ := newSweep n c R s0 (s1::U) (s+4) (go s h 4)
    have next : run (v+2) = some ⟨A,U.tail,U.headD s0,
        s3 :: (false :: ((List.replicate (n+1) false).flatMap (fun d => [false,d]) ++ true::false::c::c::true::(!c)::false::R)).map (fun d => if d then s3 else s2)⟩ :=
      go v h' 2
    rw [newAlignment] at next
    cases c
    · obtain ⟨u,hu,w,hw⟩ := afterZero j (List.replicate (n+1) false ++ [true,false,true])
        false us f l (v+2) next
      exact ⟨u,by omega,w,hw⟩
    · obtain ⟨u,hu,w,hw⟩ := afterZero j (List.replicate (n+1) false ++ [true,true])
        true (false::us) f l (v+2) next
      exact ⟨u,by omega,w,hw⟩
  | succ k ih =>
    let T := (List.replicate k [s4,s0]).flatten ++ s0::s0::
      ((List.replicate j [s4,s0]).flatten ++ s2::s0::l)
    obtain ⟨c,us,f,pre⟩ := marked n b qs d
    obtain ⟨s,hs,h⟩ := pre s0 (s0::s1::T) (t+4) (go t e 4)
    obtain ⟨u,hu,w,hw⟩ := ih (n+1) c us f (s+3) (go s h 3)
    exact ⟨u,by omega,w,hw⟩

private theorem singleExit (j : ℕ) (ps : List Bool) (b : Bool)
    (l : List Symbol) (t : ℕ)
    (e : run t = some ⟨A,
      ((List.replicate j [s4,s0]).flatten ++ s2::s0::l).tail,
      ((List.replicate j [s4,s0]).flatten ++ s2::s0::l).headD s0,
      s3 :: ((ps).flatMap (fun d => [false,d]) ++ [true,b]).map (fun d => if d then s3 else s2)⟩) :
    ∃ t' > t, ∃ v : List Bool,
      run t' = some ⟨B,l,s0,v.map (fun d => if d then s3 else s2)⟩ := by
  induction j generalizing ps b t with
  | zero =>
    obtain ⟨us,f,sw⟩ := singlePass ps b
    obtain ⟨s,hs,h⟩ := sw s0 (s4::s0::l) (t+2) (go t e 2)
    exact ⟨s+4,by omega,false::true::((us).flatMap (fun d => [false,d]) ++ [true,f]),go s h 4⟩
  | succ j ih =>
    let T := (List.replicate j [s4,s0]).flatten ++ s2::s0::l
    obtain ⟨us,f,sw⟩ := singlePass ps b
    obtain ⟨s,hs,h⟩ := sw s0 (s0::s1::T) (t+4) (go t e 4)
    obtain ⟨u,hu,v,hv⟩ := ih (false::us) f (s+3) (go s h 3)
    exact ⟨u,by omega,v,hv⟩

private theorem stack (n : ℕ) (x : Symbol) (xs : List Symbol) :
    ((List.replicate n s4 ++ x::xs).flatMap (fun a => [s0,a])) ++ [s0,s1] =
      s0::((List.replicate n [s4,s0]).flatten ++
        x::((xs.flatMap (fun a => [s0,a])) ++ [s0,s1])) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,List.flatMap_cons,
      List.flatten_cons,List.nil_append,ih]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem oneZero (j : ℕ) (ys : List Symbol)
    (hy : ∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) (t : ℕ)
    (e : run t = some ⟨A,
      ((s4::s4::s0::s4::(List.replicate j s4 ++ s2::ys)).flatMap
        (fun a => [s0,a])) ++ [s0,s1],s0,[]⟩) :
    ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
      run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩ := by
  let L := (ys.flatMap (fun a => [s0,a])) ++ [s0,s1]
  have z : (ys.flatMap (fun a => [s0,a])) ++ [s0,s1] = s0::L.tail := by cases ys <;> rfl
  simp only [List.flatMap_cons,List.cons_append,List.nil_append] at e
  rw [stack,z] at e
  obtain ⟨s,hs,v,hv⟩ := afterZero (j+1) (List.replicate 4 false ++ [true]) false [] false
    L.tail (t+132) (go t e 132)
  obtain ⟨u,hu,w,hw⟩ := drain ys hy v s hv
  refine ⟨u-t,by omega,w,?_⟩
  rw [show t+(u-t) = u by omega]
  exact hw

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem twoZeros (k j : ℕ) (safe : k = 1 → j = 0) (ys : List Symbol)
    (hy : ∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) (t : ℕ)
    (e : run t = some ⟨A,
      ((s4::s4::s0::s4::(List.replicate k s4 ++ s0::(List.replicate j s4 ++ s2::ys))).flatMap
        (fun a => [s0,a])) ++ [s0,s1],s0,[]⟩) :
    ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
      run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩ := by
  let L := (ys.flatMap (fun a => [s0,a])) ++ [s0,s1]
  have z : (ys.flatMap (fun a => [s0,a])) ++ [s0,s1] = s0::L.tail := by cases ys <;> rfl
  simp only [List.flatMap_cons,List.cons_append,List.nil_append] at e
  rw [stack,stack,z] at e
  have move : ∃ s > t, ∃ v : List Bool,
      run s = some ⟨B,L.tail,s0,v.map (fun d => if d then s3 else s2)⟩ := by
    rcases k with _|_|_|k
    · rcases j with _|_|_|j
      · exact ⟨t+335,by omega,[false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true],go t e 335⟩
      · exact ⟨t+399,by omega,[false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true],go t e 399⟩
      · exact ⟨t+519,by omega,[false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,true,true],go t e 519⟩
      · obtain ⟨s,h,v,hv⟩ := singleExit j (List.replicate 9 false ++ [true,false,true,false,false])
          true L.tail (t+520) (go t e 520)
        exact ⟨s,by omega,v,hv⟩
    · have h := safe rfl
      subst j
      exact ⟨t+399,by omega,[false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true],go t e 399⟩
    · obtain ⟨s,h,v,hv⟩ := afterZero j (List.replicate 8 false ++ [true,false,true])
        false [] false L.tail (t+424) (go t e 424)
      exact ⟨s,by omega,v,hv⟩
    · obtain ⟨s,h,v,hv⟩ := secondZero k j 8 false [] false L.tail (t+362) (go t e 362)
      exact ⟨s,by omega,v,hv⟩
  obtain ⟨s,hs,v,hv⟩ := move
  obtain ⟨u,hu,w,hw⟩ := drain ys hy v s hv
  refine ⟨u-t,by omega,w,?_⟩
  rw [show t+(u-t) = u by omega]
  exact hw

/-- An edge with no 2 after 4404 must be excluded by reachability. -/
def H1 : Prop :=
  ∀ ys : List Symbol, (∀ a ∈ ys, a = s0 ∨ a = s4) →
    let l := ((s4::s4::s0::s4::ys).flatMap fun x => [s0,x]) ++ [s0,s1]
    ∀ t, run t ≠ some ⟨A,l,s0,[]⟩

/-- Exceptional spacing of the zeros. In isolation even 44044042
halts, so this question retains the blank-tape reachability premise. -/
def H2 : Prop :=
  ∀ (j : ℕ) (ys : List Symbol), (∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) →
    let xs := s4::s4::s0::s4::s4::s0::s4::(List.replicate j s4 ++ s2::ys)
    let l := (xs.flatMap fun x => [s0,x]) ++ [s0,s1]
    ∀ t, run t = some ⟨A,l,s0,[]⟩ →
      ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
        run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩

/-- Three or more zeros before the first 2. -/
def H3 : Prop :=
  ∀ (k j : ℕ) (ys : List Symbol), s2 ∈ ys →
    (∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) →
    let xs := s4::s4::s0::s4::(List.replicate k s4 ++
      s0::(List.replicate j s4 ++ s0::ys))
    let l := (xs.flatMap fun x => [s0,x]) ++ [s0,s1]
    ∀ t, run t = some ⟨A,l,s0,[]⟩ →
      ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
        run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩

theorem firstBreak (ys : List Symbol) (hit : s2 ∈ ys)
    (ok : ∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) :
    ∃ j zs, ys = List.replicate j s4 ++ s2::zs ∨
      (ys = List.replicate j s4 ++ s0::zs ∧ s2 ∈ zs) := by
  induction ys with
  | nil => simp at hit
  | cons x ys ih =>
    rcases ok x (by simp) with rfl|rfl|rfl
    · exact ⟨0,ys,.inr ⟨rfl,by simpa using hit⟩⟩
    · exact ⟨0,ys,.inl rfl⟩
    obtain ⟨j,z,h⟩ := ih (by simpa using hit) (fun a ha => ok a (by simp [ha]))
    rcases h with rfl|⟨rfl,hz⟩
    · exact ⟨j+1,z,.inl rfl⟩
    · exact ⟨j+1,z,.inr ⟨rfl,hz⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_bb25_sideway_spikes_R2_H2_R1.H2 := by
  intro avoid exception more ys hy _ l t h
  by_cases hit : s2 ∈ ys
  · obtain ⟨k,z,hz⟩ := firstBreak ys hit hy
    rcases hz with rfl | ⟨rfl,mem⟩
    · exact oneZero k z (fun a ha => hy a (by simp [ha])) t h
    · have good : ∀ a ∈ z, a = s0 ∨ a = s2 ∨ a = s4 :=
        fun a ha => hy a (by simp [ha])
      obtain ⟨j,u,hu⟩ := firstBreak z mem good
      rcases hu with rfl | ⟨rfl,mem'⟩
      · have tail : ∀ a ∈ u, a = s0 ∨ a = s2 ∨ a = s4 :=
          fun a ha => good a (by simp [ha])
        by_cases safe : k = 1 → j = 0
        · exact twoZeros k j safe u tail t h
        · obtain ⟨rfl,hj⟩ := Classical.not_imp.mp safe
          obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
          exact exception i u tail t h
      · exact more k j u mem' (fun a ha => good a (by simp [ha])) t h
  · have pure (a) (ha : a ∈ ys) : a = s0 ∨ a = s4 := by
      rcases hy a ha with rfl|rfl|rfl
      · exact .inl rfl
      · exact (hit ha).elim
      · exact .inr rfl
    exact (avoid ys pure t h).elim

end OMA.R_bb25_sideway_spikes_R2_H2_R1_H2_R1
