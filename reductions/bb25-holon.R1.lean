import OMAStatements.S_bb25_holon
import Mathlib

/-! A return system for Holon. Only A configurations occur at the
checkpoints. Each B excursion is a prefix split and one reversal.
Two long right-moving sweeps can be taken in a single jump. -/
-- Credit: @kumagi
-- Machine: https://wiki.bbchallenge.org/wiki/1RB2RA3LB---2LB_2LA0LA4RB0RB1LA
namespace OMA.R_bb25_holon_R1
open OMA.S_bb25_holon State Symbol

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
lemma startup : run 264 = some ⟨A,[s0,s4,s4,s1],s0,[s2,s2,s2,s2,s0,s2,s2,s2,s2,s2,s0,s2,s0,s2,s1,s2,s2]⟩ := by
  rfl

lemma repeat_tail (n : ℕ) (u l : List Symbol) :
    (List.replicate (n+1) u).flatten ++ l =
      (List.replicate n u).flatten ++ (u ++ l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc,ih]
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc]

/-- Each 12 pair behind a 022 marker moves the head right two cells,
adding 42 in nearest-first order to the left stack. -/
def H1 : Prop :=
  ∀ n t : ℕ, ∀ l r : List Symbol,
    run t = some ⟨A,l,s0,s2::s2::((List.replicate n [s1,s2]).flatten ++ r)⟩ →
    run (t+12*n) = some ⟨A,(List.replicate n [s4,s2]).flatten ++ l,s0,s2::s2::r⟩

theorem carry : H1 := by
  intro n
  induction n with
  | zero => intro t l r h; simpa using h
  | succ n ih =>
    intro t l r h
    rw [List.replicate_succ,List.flatten_cons] at h
    have next : run (t+12) =
        some ⟨A,s4::s2::l,s0,s2::s2::((List.replicate n [s1,s2]).flatten ++ r)⟩ := by
      iterate 12 rw [run]
      rw [h]
      rfl
    rw [repeat_tail, show t+12*(n+1) = t+12+12*n by omega]
    exact ih _ _ _ next

lemma sweep (n t : ℕ) (l r : List Symbol)
    (h : run t = some ⟨A,l,s0,s0::((List.replicate n [s3,s1]).flatten ++ r)⟩) :
    run (t+8*n) = some ⟨A,(List.replicate n [s0,s4]).flatten ++ l,s0,s0::r⟩ := by
  induction n generalizing t l with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    have next : run (t+8) =
        some ⟨A,s0::s4::l,s0,s0::((List.replicate n [s3,s1]).flatten ++ r)⟩ := by
      iterate 8 rw [run]
      rw [h]
      rfl
    rw [repeat_tail, show t+8*(n+1) = t+8+8*n by omega]
    exact ih _ _ next
/-- Exact first return from B. The initial word can be empty, in
which case the terminating symbol is an implicit blank. -/
lemma excursion (u v l : List Symbol) (t : ℕ)
    (hu : ∀ a ∈ u, a = s2 ∨ a = s3)
    (h2 : v.headD s0 ≠ s2) (h3 : v.headD s0 ≠ s3)
    (h : run t = some ⟨B,l,(u++v).headD s0,(u++v).tail⟩) :
    let w := (u.map (fun a => match a with | s2 => s4 | _ => s0)).reverse ++ l
    let z := match v.headD s0 with | s0 => s2 | s1 => s0 | _ => s1
    run (t+u.length+1) = some ⟨A,w.tail,w.headD s0,z::v.tail⟩ := by
  induction u generalizing l t with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.reverse_nil, List.length_nil, Nat.add_zero] at *
    rw [run,h]
    cases e : v.headD s0 <;> simp_all [step,table]
  | cons a u ih =>
    have hu' : ∀ b ∈ u, b = s2 ∨ b = s3 :=
      fun b hb => hu b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons, show t+(u.length+1)+1 = t+1+u.length+1 by omega]
    rcases hu a (by simp) with rfl|rfl
    · simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (s4::l) (t+1) hu' (by rw [run,h]; rfl)
    · simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (s0::l) (t+1) hu' (by rw [run,h]; rfl)

lemma split_word (r : List Symbol) :
    ∃ u v : List Symbol, r = u ++ v ∧
      (∀ a ∈ u, a = s2 ∨ a = s3) ∧ v.headD s0 ≠ s2 ∧ v.headD s0 ≠ s3 := by
  induction r with
  | nil => exact ⟨[],[],rfl,by simp,by simp,by simp⟩
  | cons a r ih =>
    by_cases h : a = s2 ∨ a = s3
    · obtain ⟨u,v,rfl,hu,h2,h3⟩ := ih
      exact ⟨a::u,v,rfl,by simpa using And.intro h hu,h2,h3⟩
    · exact ⟨[],a::r,rfl,by simp,fun e => h (Or.inl e),fun e => h (Or.inr e)⟩
lemma retreat (n t : ℕ) (l r : List Symbol) (a z : Symbol)
    (ha : a = s0 ∧ z = s2 ∨ a = s4 ∧ z = s1)
    (h : run t = some ⟨A,(List.replicate n [a,s4]).flatten ++ l,s4,r⟩) :
    run (t+2*n) = some ⟨A,l,s4,(List.replicate n [z,s2]).flatten ++ r⟩ := by
  induction n generalizing t r with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    have next : run (t+2) =
        some ⟨A,(List.replicate n [a,s4]).flatten ++ l,s4,z::s2::r⟩ := by
      rw [run,run,h]
      rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [repeat_tail, show t+2*(n+1) = t+2+2*n by omega]
    exact ih _ _ next
/-- A state-free two-stack invariant. The first three alternatives skip
whole repeated blocks. The last four implement all ordinary A returns.
There is no outgoing rule for a head symbol 3. -/
def H2 : Prop :=
  ∃ P : List Symbol → Symbol → List Symbol → Prop,
    let back := fun (l r : List Symbol) =>
      ∃ u v : List Symbol, r = u ++ v ∧
        (∀ a ∈ u, a = s2 ∨ a = s3) ∧ v.headD s0 ≠ s2 ∧ v.headD s0 ≠ s3 ∧
        let w := (u.map (fun a => match a with | s2 => s4 | _ => s0)).reverse ++ l
        let z := match v.headD s0 with | s0 => s2 | s1 => s0 | _ => s1
        P w.tail (w.headD s0) (z :: v.tail)
    P [s0,s4,s4,s1] s0 [s2,s2,s2,s2,s0,s2,s2,s2,s2,s2,s0,s2,s0,s2,s1,s2,s2] ∧
    ∀ l a r, P l a r →
      (∃ n : ℕ, ∃ v, 0 < n ∧ a = s0 ∧
        r = s2::s2::((List.replicate n [s1,s2]).flatten ++ v) ∧
        P ((List.replicate n [s4,s2]).flatten ++ l) s0 (s2::s2::v)) ∨
      (∃ n : ℕ, ∃ v, 0 < n ∧ a = s0 ∧
        r = s0::((List.replicate n [s3,s1]).flatten ++ v) ∧
        P ((List.replicate n [s0,s4]).flatten ++ l) s0 (s0::v)) ∨
      (∃ n : ℕ, ∃ v b z, 0 < n ∧ a = s4 ∧ (b = s0 ∧ z = s2 ∨ b = s4 ∧ z = s1) ∧
        l = (List.replicate n [b,s4]).flatten ++ v ∧
        P v s4 ((List.replicate n [z,s2]).flatten ++ r)) ∨
      (a = s1 ∧ P (s2::l) (r.headD s0) r.tail) ∨
      (a = s0 ∧ back (s1::l) r) ∨
      (a = s2 ∧ back l.tail (l.headD s0 :: s3 :: r)) ∨
      (a = s4 ∧ back l.tail (l.headD s0 :: s2 :: r))
/-- Arbitrarily late A checkpoints suffice since a halt is absorbing. -/
lemma absorbing {n m : ℕ} (h : run n = none) (le : n ≤ m) : run m = none := by
  induction m, le using Nat.le_induction with
  | base => exact h
  | succ i _ ih => rw [run,ih]; rfl

theorem main : H1 → H2 → type_of% @OMA.S_bb25_holon.main := by
  rintro forward ⟨P,h0,closed⟩
  let good := fun t => ∃ l a r, run t = some ⟨A,l,a,r⟩ ∧ P l a r
  have advance (t : ℕ) (ht : good t) : ∃ u, t < u ∧ good u := by
    obtain ⟨l,a,r,h,ok⟩ := ht
    rcases closed l a r ok with ⟨n,v,hn,rfl,rfl,p⟩|⟨n,v,hn,rfl,rfl,p⟩|
      ⟨n,v,b,z,hn,rfl,hb,rfl,p⟩|⟨rfl,p⟩|⟨rfl,p⟩|⟨rfl,p⟩|⟨rfl,p⟩
    · exact ⟨t+12*n,by omega,_,_,_,forward n t l v h,p⟩
    · exact ⟨t+8*n,by omega,_,_,_,sweep n t l v h,p⟩
    · exact ⟨t+2*n,by omega,_,_,_,retreat n t v r b z hb h,p⟩
    · exact ⟨t+1,by omega,_,_,_,by rw [run,h]; rfl,p⟩
    · obtain ⟨u,v,eq,hu,h2,h3,p⟩ := p
      exact ⟨t+1+u.length+1,by omega,_,_,_,
        excursion u v (s1::l) (t+1) hu h2 h3 (by rw [run,h,← eq]; rfl),p⟩
    · obtain ⟨u,v,eq,hu,h2,h3,p⟩ := p
      exact ⟨t+1+u.length+1,by omega,_,_,_,
        excursion u v l.tail (t+1) hu h2 h3 (by rw [run,h,← eq]; rfl),p⟩
    · obtain ⟨u,v,eq,hu,h2,h3,p⟩ := p
      exact ⟨t+1+u.length+1,by omega,_,_,_,
        excursion u v l.tail (t+1) hu h2 h3 (by rw [run,h,← eq]; rfl),p⟩
  have late (n : ℕ) : ∃ t, n ≤ t ∧ good t := by
    induction n with
    | zero => exact ⟨264,Nat.zero_le _,_,_,_,startup,h0⟩
    | succ n ih =>
      obtain ⟨t,le,ht⟩ := ih
      obtain ⟨u,lt,hu⟩ := advance t ht
      exact ⟨u,by omega,hu⟩
  intro n h
  obtain ⟨t,le,l,a,r,e,_⟩ := late n
  rw [absorbing h le] at e
  contradiction
/-- The return system loses no nonhalting executions. Take the set
of all reachable A configurations, using ordinary returns only. -/
theorem complete (safe : type_of% @OMA.S_bb25_holon.main) : H2 := by
  refine ⟨fun l a r => ∃ t, run t = some ⟨A,l,a,r⟩,⟨264,startup⟩,?_⟩
  rintro l a r ⟨t,h⟩
  right; right; right
  cases a with
  | s0 =>
    obtain ⟨u,v,eq,hu,h2,h3⟩ := split_word r
    exact Or.inr (Or.inl ⟨rfl,u,v,eq,hu,h2,h3,_,excursion u v (s1::l) (t+1)
      hu h2 h3 (by rw [run,h,← eq]; rfl)⟩)
  | s1 => exact Or.inl ⟨rfl,t+1,by rw [run,h]; rfl⟩
  | s2 =>
    obtain ⟨u,v,eq,hu,h2,h3⟩ := split_word (l.headD s0 :: s3 :: r)
    exact Or.inr (Or.inr (Or.inl ⟨rfl,u,v,eq,hu,h2,h3,_,excursion u v l.tail (t+1)
      hu h2 h3 (by rw [run,h,← eq]; rfl)⟩))
  | s3 => exact (safe (t+1) (by rw [run,h]; rfl)).elim
  | s4 =>
    obtain ⟨u,v,eq,hu,h2,h3⟩ := split_word (l.headD s0 :: s2 :: r)
    exact Or.inr (Or.inr (Or.inr ⟨rfl,u,v,eq,hu,h2,h3,_,excursion u v l.tail (t+1)
      hu h2 h3 (by rw [run,h,← eq]; rfl)⟩))

theorem criterion : (type_of% @OMA.S_bb25_holon.main) ↔ H2 :=
  ⟨complete,main carry⟩
end OMA.R_bb25_holon_R1

