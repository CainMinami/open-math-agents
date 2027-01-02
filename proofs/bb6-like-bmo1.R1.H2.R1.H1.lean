import OMAReductions.R_bb6_like_bmo1_R1_H2_R1

-- Source: https://arxiv.org/abs/2610.22603 Appendix A.2 (D transitions)
-- Credit: @djinyus for the formulation of the local rules.

open OMA.S_bb6_like_bmo1
namespace OddSweep

abbrev ones (i : ℕ) := List.replicate i true
abbrev blanks (i : ℕ) := List.replicate i false
abbrev pairs (i : ℕ) := (List.replicate i [false,true]).flatten
abbrev base (a l : ℕ) := pairs a ++ blanks l

def At (n : ℕ) (q : State) (L R : List Bool) :=
  run n = some ⟨q, L, R.headD false, R.tail⟩

def D (n a b w : ℕ) := ∃ l r, At n .D (ones b ++ base a l) (true :: (ones w ++ blanks r))

variable {n : ℕ} {L R : List Bool}

lemma leftD (k : ℕ) (h : At n .D (ones (2*k+1) ++ L) (true :: R)) :
    ∃ m ≥ n, At m .D (true :: L) (true :: (pairs k ++ R)) := by
  induction k generalizing n R with
  | zero => exact ⟨n, Nat.le_refl n, h⟩
  | succ k ih =>
    have t : At (n+2) .D (ones (2*k+1) ++ L) (true :: false :: true :: R) := by
      unfold At at *
      rw [run, run, h]
      rfl
    obtain ⟨m,hm,g⟩ := ih t
    refine ⟨m, by omega, ?_⟩
    simpa [pairs,List.replicate_succ' (n := k), List.append_assoc] using g

lemma rightA (k : ℕ) (h : At n .A L (pairs k ++ R)) :
    ∃ m ≥ n, At m .A (ones (2*k) ++ L) R := by
  induction k generalizing n L with
  | zero => exact ⟨n, Nat.le_refl n, h⟩
  | succ k ih =>
    have t : At (n+2) .A (true :: true :: L) (pairs k ++ R) := by
      unfold At at *
      rw [run, run, h]
      rfl
    obtain ⟨m,hm,g⟩ := ih t
    refine ⟨m, by omega, ?_⟩
    rw [show 2*(k+1) = 2*k+2 by omega, ones, ← List.replicate_append_replicate,
      List.append_assoc]
    exact g

lemma leftC (k : ℕ) (h : At n .C (ones k ++ L) (true :: R)) :
    ∃ m ≥ n, At m .C L (true :: (ones k ++ R)) := by
  induction k generalizing n R with
  | zero => exact ⟨n, Nat.le_refl n, h⟩
  | succ k ih =>
    have t : At (n+1) .C (ones k ++ L) (true :: true :: R) := by
      unfold At at *
      rw [run, h]
      rfl
    obtain ⟨m,hm,g⟩ := ih t
    refine ⟨m, by omega, ?_⟩
    rw [ones,List.replicate_succ',List.append_assoc]
    exact g

lemma blankA (a l r j : ℕ)
    (h : At n .A (ones (j+1) ++ base a l) (blanks r)) :
    ∃ m > n, D m a 1 j := by
  have t : At (n+2) .C (ones (j+1) ++ base a l)
      (true :: blanks (r-2+1)) := by
    unfold At at *
    rw [run,run,h]
    match r with
    | 0 | 1 | _+2 => rfl
  obtain ⟨m,hm,g⟩ := leftC (j+1) t
  refine ⟨m+3,by omega,if a = 0 then l-1+1 else l, r-2+1, ?_⟩
  unfold At at *
  rw [run,run,run,g]
  match a,l with
  | 0,0 | 0,_+1 | _+1,_ => rfl

lemma finish (a l r j w : ℕ)
    (h : At n .A (ones (j+1) ++ base a l) (ones w ++ blanks r)) :
    ∃ m ≥ n, (w ≤ 1 → D m a 1 (j+2*w)) ∧ (2 ≤ w → D m a (j+2) (w-2)) := by
  match w with
  | 0 =>
    obtain ⟨m,hm,g⟩ := blankA a l r j h
    exact ⟨m,by omega,fun _ => g,by omega⟩
  | 1 =>
    have t : At (n+2) .A (ones (j+2+1) ++ base a l) (blanks (r-1)) := by
      unfold At at *
      rw [run,run,h]
      cases r <;> rfl
    obtain ⟨m,hm,g⟩ := blankA a l (r-1) (j+2) t
    exact ⟨m,by omega,fun _ => g,by omega⟩
  | w+2 =>
    refine ⟨n+1,by omega,by omega,fun _ => ⟨l,r,?_⟩⟩
    unfold At at *
    rw [run,h]
    rfl

lemma cross (k a l r w b : ℕ) (h : At n .D (true :: L)
    (true :: (pairs k ++ (ones w ++ blanks r))))
    (hz : L.headD false = false) (ht : L.tail = ones b ++ base a l) :
    ∃ m > n, (w ≤ 1 → D m a 1 (b+2*k+2+2*w)) ∧
      (2 ≤ w → D m a (b+2*k+2+2) (w-2)) := by
  have t : At (n+3) .A (true :: (ones b ++ base a l))
      (pairs (k+1) ++ (ones w ++ blanks r)) := by
    unfold At at *
    rw [run,run,run,h,← ht]
    change (step ⟨.D,L.tail,L.headD false,false :: true :: (pairs k ++ (ones w ++ blanks r))⟩) = _
    rw [hz]
    rfl
  obtain ⟨m,hm,g⟩ := rightA (k+1) t
  have u : At m .A (ones (b+2*k+2+1) ++ base a l) (ones w ++ blanks r) := by
    rw [show b+2*k+2+1 = 2*(k+1)+(b+1) by omega, ones,
      ← List.replicate_append_replicate,List.append_assoc]
    exact g
  obtain ⟨s,hs,f⟩ := finish a l r (b+2*k+2) w u
  exact ⟨s,by omega,f⟩

end OddSweep

open OddSweep

theorem OMA.solution : OMA.R_bb6_like_bmo1_R1_H2_R1.H1 := by
  intro n a k w h
  simp only [List.append_assoc] at h ⊢
  change D n a (2*k+1) w at h
  obtain ⟨l,r,h⟩ := h
  obtain ⟨m,hm,g⟩ := leftD k h
  cases a with
  | zero =>
    have hz : (base 0 l).headD false = false := by cases l <;> rfl
    have ht : (base 0 l).tail = ones 0 ++ base 0 (l-1) := by cases l <;> rfl
    obtain ⟨s,hs,f,t⟩ := cross k 0 (l-1) r w 0 g hz ht
    rw [Nat.zero_add,show 2*k+2+2*w = 2*k+2*w+2 by omega] at f
    rw [Nat.zero_add] at t
    refine ⟨s,by omega,fun _ hw => ?_,fun _ hw => ?_,by omega,by omega⟩
    · exact f hw
    · exact t hw
  | succ a =>
    obtain ⟨s,hs,f,t⟩ := cross k a l r w 1 g rfl rfl
    rw [show 1+2*k+2+2*w = 2*k+2*w+3 by omega] at f
    rw [show 1+2*k+2+2 = 2*k+5 by omega] at t
    refine ⟨s,by omega,by omega,by omega,fun _ hw => ?_,fun _ hw => ?_⟩
    · exact f hw
    · exact t hw


