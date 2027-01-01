import OMAReductions.R_bb25_holon_R1

-- Step bb25-holon.R1.H1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/428831

/-!
# Mixed rightward sweeps for Holon

Use a two-cell marker A02. The left stack is nearest-first. A program consists of
21 carries and excursions u30, where u is a concatenation of 2 and 3 followed
by arbitrarily many ones. The rules hold for any trajectory satisfying the
transition equation. In particular there is no blank-tape reachability premise.
-/
namespace HolonSweep
open OMA.S_bb25_holon State Symbol

variable {f : ℕ → Option Cfg} (hf : ∀ i, f (i+1) = (f i).bind step)

include hf in
lemma ones (n t : ℕ) (l r : List Symbol)
    (h : f t = some ⟨B, s0::l, (List.replicate n s1 ++ r).headD s0,
      (List.replicate n s1 ++ r).tail⟩) :
    f (t+7*n) = some ⟨B, s0::(List.replicate n s4 ++ l), r.headD s0, r.tail⟩ := by
  induction n generalizing l t with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ] at h
    have hnext : f (t+7) = some ⟨B,s0::s4::l, (List.replicate n s1 ++ r).headD s0,
        (List.replicate n s1 ++ r).tail⟩ := by
      iterate 7 rw [hf]
      rw [h]
      rfl
    rw [show t+7*(n+1) = t+7+7*n by omega, List.replicate_succ', List.append_assoc]
    exact ih _ _ hnext

/-- Code 0 reads 2, code n+1 reads a 3 and n ones. -/
def readToken : ℕ → List Symbol
  | 0 => [s2]
  | n+1 => s3 :: List.replicate n s1

def writeToken : ℕ → List Symbol
  | 0 => [s4]
  | n+1 => s0 :: List.replicate n s4

def ticks : ℕ → ℕ
  | 0 => 1
  | n+1 => 1+7*n

include hf in
lemma transduce (u : List ℕ) (t : ℕ) (l r : List Symbol)
    (h : f t = some ⟨B,l,(u.flatMap readToken ++ r).headD s0,
      (u.flatMap readToken ++ r).tail⟩) :
    f (t+(u.map ticks).sum) =
      some ⟨B,u.reverse.flatMap writeToken ++ l,r.headD s0,r.tail⟩ := by
  induction u generalizing t l with
  | nil => simpa using h
  | cons a u ih =>
    have hnext : f (t+ticks a) =
        some ⟨B,writeToken a ++ l,(u.flatMap readToken ++ r).headD s0,
          (u.flatMap readToken ++ r).tail⟩ := by
      cases a with
      | zero => rw [ticks,hf,h]; rfl
      | succ n =>
        rw [ticks, ← Nat.add_assoc, writeToken]
        simp only [List.flatMap_cons,readToken,List.cons_append,List.append_assoc] at h
        rw [List.cons_append]
        apply ones hf
        rw [hf,h]
        rfl
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc, List.reverse_cons, List.flatMap_append,
      List.append_assoc, List.flatMap_singleton]
    exact ih _ _ hnext

/-- A carry is coded by none. An excursion ends in 30, which restores A02. -/
def input : Option (List ℕ) → List Symbol
  | none => [s2,s1]
  | some u => u.flatMap readToken ++ [s3,s0]

def output : Option (List ℕ) → List Symbol
  | none => [s4,s2]
  | some u => u.reverse.flatMap writeToken ++ [s4,s1]

def cost : Option (List ℕ) → ℕ
  | none => 12
  | some u => 4 + (u.map ticks).sum

include hf in
lemma block (b : Option (List ℕ)) (t : ℕ) (l r : List Symbol)
    (h : f t = some ⟨A,l,s0,s2::(input b ++ r)⟩) :
    f (t+cost b) = some ⟨A,output b ++ l,s0,s2::r⟩ := by
  cases b with
  | none =>
    rw [cost]
    iterate 12 rw [hf]
    rw [h]
    rfl
  | some u =>
    rw [input,List.append_assoc] at h
    have hstart : f (t+2) = some ⟨B,s4::s1::l,
        (u.flatMap readToken ++ (s3::s0::r)).headD s0,
        (u.flatMap readToken ++ (s3::s0::r)).tail⟩ := by
      rw [hf,hf,h]
      rfl
    have hr := transduce hf u (t+2) (s4::s1::l) (s3::s0::r) hstart
    rw [cost,output,List.append_assoc,
      show t+(4+(u.map ticks).sum) = t+2+(u.map ticks).sum+2 by omega]
    rw [hf,hf,hr]
    rfl

include hf in
/-- Runs the full program. The reversed order on output is essential. -/
theorem mixed (p : List (Option (List ℕ))) (t : ℕ) (l r : List Symbol)
    (h : f t = some ⟨A,l,s0,s2::(p.flatMap input ++ r)⟩) :
    f (t+(p.map cost).sum) = some ⟨A,p.reverse.flatMap output ++ l,s0,s2::r⟩ := by
  induction p generalizing t l with
  | nil => simpa using h
  | cons b p ih =>
    rw [List.flatMap_cons,List.append_assoc] at h
    have hn := block hf b t l (p.flatMap input ++ r) h
    rw [List.map_cons,List.sum_cons,← Nat.add_assoc,List.reverse_cons,List.flatMap_append,
      List.append_assoc,List.flatMap_singleton]
    exact ih _ _ hn

lemma rotate (n : ℕ) (r : List Symbol) :
    (List.replicate n [s2,s1]).flatten ++ (s2::r) =
      s2::((List.replicate n [s1,s2]).flatten ++ r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.cons_append,
      List.nil_append,ih]

lemma repeated (n : ℕ) :
    (List.replicate n (none : Option (List ℕ))).flatMap input =
      (List.replicate n [s2,s1]).flatten ∧
    (List.replicate n (none : Option (List ℕ))).flatMap output =
      (List.replicate n [s4,s2]).flatten ∧
    ((List.replicate n (none : Option (List ℕ))).map cost).sum = 12*n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ,List.flatMap_cons,List.flatten_cons,List.map_cons,
      List.sum_cons,ih.1,ih.2.1,ih.2.2,input,output,cost]
    exact ⟨trivial,trivial,by omega⟩
end HolonSweep

open OMA.S_bb25_holon Symbol HolonSweep

theorem OMA.solution : OMA.R_bb25_holon_R1.H1 := by
  intro n t l r h
  obtain ⟨hi,ho,hc⟩ := repeated n
  have hm := mixed (f := run) (fun i => by rw [run]) (List.replicate n none) t l (s2::r)
  rw [hi, rotate, List.reverse_replicate, ho, hc] at hm
  exact hm h

