import OMAReductions.R_bb6_like_bmo1_R1_H2_R1

-- Source: https://arxiv.org/abs/2610.22603 Appendix A.2 (D transitions)
-- Credit: @djinyus for the formulation of the local rules.

open OMA.S_bb6_like_bmo1
namespace EvenSweep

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

lemma rightE (k : ℕ)
    (h : At n .E L (false :: true :: (pairs k ++ R))) :
    ∃ m ≥ n, At m .E (pairs k ++ L) (false :: true :: R) := by
  induction k generalizing n L with
  | zero => exact ⟨n,Nat.le_refl n,h⟩
  | succ k ih =>
    have t : At (n+2) .E (false :: true :: L) (false :: true :: (pairs k ++ R)) := by
      unfold At at *
      rw [run,run,h]
      rfl
    obtain ⟨m,hm,g⟩ := ih t
    refine ⟨m,by omega,?_⟩
    simpa [pairs,List.replicate_succ' (n := k),List.append_assoc] using g

lemma margin (k l : ℕ) (h : At n .D (ones (2*k+2) ++ blanks l) (true :: R)) :
    ∃ m > n, At m .E (base (k+1) (l-1)) (false :: true :: R) := by
  have h' : At n .D (ones (2*k+1) ++ (true :: blanks l)) (true :: R) := by
    rw [ones,List.replicate_succ',List.append_assoc] at h
    exact h
  obtain ⟨m,hm,g⟩ := leftD k h'
  have t : At (m+3) .E (blanks (l-1)) (false :: true :: (pairs (k+1) ++ R)) := by
    unfold At at *
    rw [run,run,run,g]
    cases l <;> rfl
  obtain ⟨s,hs,f⟩ := rightE (k+1) t
  exact ⟨s,by omega,f⟩

end EvenSweep

open EvenSweep

theorem OMA.solution : OMA.R_bb6_like_bmo1_R1_H2_R1.H2 := by
  intro n k w hw h
  simp only [List.append_assoc] at h ⊢
  cases w with
  | zero => omega
  | succ w =>
    change D n 0 (2*k+2) (w+1) at h
    obtain ⟨l,r,h⟩ := h
    obtain ⟨m,hm,g⟩ := margin k l h
    have t : At (m+4) .A (ones 2 ++ base (k+1) (l-1))
        (false :: (ones w ++ blanks r)) := by
      unfold At at *
      rw [run,run,run,run,g]
      rfl
    cases w with
    | zero =>
      obtain ⟨s,hs,f⟩ := blankA (k+1) (l-1) (r+1) 1 t
      exact ⟨s,by omega,fun _ => f,by omega⟩
    | succ w =>
      have u : At (m+6) .A (ones 4 ++ base (k+1) (l-1)) (ones w ++ blanks r) := by
        unfold At at *
        rw [run,run,t]
        rfl
      obtain ⟨s,hs,f,v⟩ := finish (k+1) (l-1) r 3 w u
      rw [show 3+2*w = 2*(w+1+1)-1 by omega] at f
      rw [show w-2 = w+1+1-4 by omega] at v
      exact ⟨s,by omega,fun hw' => f (by omega),fun hw' => v (by omega)⟩


