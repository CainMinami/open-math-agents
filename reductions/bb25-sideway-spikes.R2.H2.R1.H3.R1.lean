import OMAReductions.R_bb25_sideway_spikes_R2_H2_R1

/-!
# Sideway Spikes — crossing one zero between runs of fours

-- Credit: @djinyus
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420989
-- Credit: @mikkolaaks0 (go, drain and the one-block sweep)
-- Credit: @PythonProgrammer77, @csjune, @kkvirani (frames and milestones)

A right word is encoded with false = 2 and true = 3. A block consists
of pairs 22 or 23 and a last pair 32 or 33. Ordinary sweeps preserve
a block. After three fours the first 23 is followed by 22. This lets
us shift alignment at the first zero and obtain TWO blocks. A 32
stops a sweep immediately, whereas a 33 starts a sweep on the second
block. This proves the return for every prefix 4^k 0 4^j 2 with k ≥ 3,
independently of reachability restrictions on the rest of the stack.

Only the no-2 obstruction and multiple zeros before a 2 remain here.
-/

namespace OMA.R_bb25_sideway_spikes_R2_H2_R1_H3_R1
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

private theorem shiftPass (n : ℕ) (R : List Bool) :
    ∀ (x : Symbol) (xs : List Symbol) (t : ℕ),
      run t = some ⟨A,x::xs,
        ((false :: ((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::false::false::R)).map (fun d => if d then s3 else s2)).headD s0,
        ((false :: ((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::false::false::R)).map (fun d => if d then s3 else s2)).tail⟩ →
      ∃ s > t, run s = some ⟨B,xs,x,
        ((List.replicate (n+1) false).flatMap (fun d => [false,d]) ++ true::true::false::R).map (fun d => if d then s3 else s2)⟩ := by
  induction n with
  | zero =>
    intro x xs t e
    exact ⟨t+9,by omega,go t e 9⟩
  | succ n ih =>
    intro x xs t e
    obtain ⟨s,hs,h⟩ := ih s0 (s0::x::xs) (t+4) (go t e 4)
    exact ⟨s+2,by omega,go s h 2⟩

private theorem realign (n : ℕ) (R : List Bool) :
    false :: ((List.replicate n false).flatMap (fun d => [false,d]) ++ true::true::false::R) =
      (List.replicate n false ++ [true]).flatMap (fun d => [false,d]) ++ true::false::R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,List.flatMap_cons,List.nil_append]
    exact congrArg (fun w => false::false::w) ih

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

-- Preserve the first 23,22 in the initial block until the zero.
private theorem beforeZero (k j n : ℕ) (qs : List Bool) (d : Bool)
    (l : List Symbol) (t : ℕ)
    (e : run t = some ⟨A,
      ((List.replicate k [s4,s0]).flatten ++ s0::s0::
        ((List.replicate j [s4,s0]).flatten ++ s2::s0::l)).tail,
      ((List.replicate k [s4,s0]).flatten ++ s0::s0::
        ((List.replicate j [s4,s0]).flatten ++ s2::s0::l)).headD s0,
      s3 :: ((List.replicate n false).flatMap (fun d => [false,d]) ++ false::true::false::false::((qs).flatMap (fun d => [false,d]) ++ [true,d])).map (fun d => if d then s3 else s2)⟩) :
    ∃ t' > t, ∃ v : List Bool,
      run t' = some ⟨B,l,s0,v.map (fun d => if d then s3 else s2)⟩ := by
  induction k generalizing n qs d t with
  | zero =>
    let U := (List.replicate j [s4,s0]).flatten ++ s2::s0::l
    obtain ⟨us,f,sw⟩ := singlePass qs d
    let R := (us).flatMap (fun d => [false,d]) ++ [true,f]
    have pre := carry (List.replicate n false) _ _ (carry [true,false] _ _ sw)
    obtain ⟨s,hs,h⟩ := pre s0 (s1::s0::U) (t+2) (go t e 2)
    obtain ⟨v,hv,h'⟩ := shiftPass n R s0 (s1::U) (s+4) (go s h 4)
    have next : run (v+2) = some ⟨A,U.tail,U.headD s0,
        s3 :: (false :: ((List.replicate (n+1) false).flatMap (fun d => [false,d]) ++ true::true::false::R)).map (fun d => if d then s3 else s2)⟩ :=
      go v h' 2
    rw [realign] at next
    obtain ⟨u,hu,w,hw⟩ := afterZero j (List.replicate (n+1) false ++ [true])
      false us f l (v+2) next
    exact ⟨u,by omega,w,hw⟩
  | succ k ih =>
    let T := (List.replicate k [s4,s0]).flatten ++ s0::s0::
      ((List.replicate j [s4,s0]).flatten ++ s2::s0::l)
    obtain ⟨us,f,sw⟩ := singlePass qs d
    have pre := carry (List.replicate n false) _ _ (carry [true,false] _ _ sw)
    obtain ⟨s,hs,h⟩ := pre s0 (s0::s1::T) (t+4) (go t e 4)
    obtain ⟨u,hu,w,hw⟩ := ih (n+1) us f (s+3) (go s h 3)
    exact ⟨u,by omega,w,hw⟩

private theorem stack (n : ℕ) (x : Symbol) (xs : List Symbol) :
    ((List.replicate n s4 ++ x::xs).flatMap (fun a => [s0,a])) ++ [s0,s1] =
      s0::((List.replicate n [s4,s0]).flatten ++
        x::((xs.flatMap (fun a => [s0,a])) ++ [s0,s1])) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,List.flatMap_cons,
      List.flatten_cons,List.nil_append,ih]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem oneZero (k j : ℕ) (ys : List Symbol)
    (hy : ∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) (t : ℕ)
    (e : run t = some ⟨A,
      ((List.replicate (k+3) s4 ++ s0::(List.replicate j s4 ++ s2::ys)).flatMap
        (fun a => [s0,a])) ++ [s0,s1],s0,[]⟩) :
    ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
      run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩ := by
  let L := (ys.flatMap (fun a => [s0,a])) ++ [s0,s1]
  have z : (ys.flatMap (fun a => [s0,a])) ++ [s0,s1] = s0::L.tail := by cases ys <;> rfl
  rw [stack,stack,z] at e
  obtain ⟨s,hs,v,hv⟩ := beforeZero k j 4 [] false L.tail (t+104) (go t e 104)
  obtain ⟨u,hu,w,hw⟩ := drain ys hy v s hv
  refine ⟨u-t,by omega,w,?_⟩
  rw [show t+(u-t) = u by omega]
  exact hw

/-- No reachable edge of this shape consists entirely of 0 and 4 frames. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ys : List Symbol, (∀ a ∈ ys, a = s0 ∨ a = s4) →
    let xs := List.replicate k s4 ++ s0::ys
    let l := (xs.flatMap fun x => [s0,x]) ++ [s0,s1]
    ∀ t, run t ≠ some ⟨A,l,s0,[]⟩

/-- At least two zeros precede the first 2, which exists. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ (j : ℕ) (ys : List Symbol), s2 ∈ ys →
    (∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) →
    let xs := List.replicate k s4 ++ s0::(List.replicate j s4 ++ s0::ys)
    s2 ∉ xs.take 6 →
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

theorem main : H1 → H2 → OMA.R_bb25_sideway_spikes_R2_H2_R1.H3 := by
  intro avoid more k hk ys hy xs no l t h
  by_cases hit : s2 ∈ ys
  · obtain ⟨j,z,hz⟩ := firstBreak ys hit hy
    rcases hz with rfl | ⟨rfl,mem⟩
    · obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
      exact oneZero m j z (fun a ha => hy a (by simp [ha])) t h
    · exact more k hk j z mem (fun a ha => hy a (by simp [ha])) no t h
  · have pure (a) (ha : a ∈ ys) : a = s0 ∨ a = s4 := by
      rcases hy a ha with rfl|rfl|rfl
      · exact .inl rfl
      · exact (hit ha).elim
      · exact .inr rfl
    exact (avoid k hk ys pure t h).elim

end OMA.R_bb25_sideway_spikes_R2_H2_R1_H3_R1
