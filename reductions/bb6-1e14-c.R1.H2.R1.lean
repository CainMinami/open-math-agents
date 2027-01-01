import OMAReductions.R_bb6_1e14_c_R1

-- Credit: @djinyus
-- Source: https://lefttosolve.com/p/bb6-1e14-c.R1.H2 (predecessor analysis by @damred, note 3385734)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/bb6-1e14-c.R1.lean
-- Parent reduction by @Pampasgras, with backward analysis by @perturbedmuffin.

/-
Both residual tests are at B reading ZERO. Words are nearest first.
A return through F comes either from B1 passing through D1, or from
C0 passing through D1 and a possibly long F sweep. In the first case
the preceding B1 itself has to come from B0 via C1. The proof uses
actual lists, including the default zero beyond their ends.
-/

namespace OMA.R_bb6_1e14_c_R1_H2_R1
open OMA.S_bb6_1e14_c State Symbol

def H1 : Prop :=
  ∀ (n : ℕ) (l r : List Symbol),
    run n = some ⟨B, s1 :: s1 :: s1 :: l, s0, r⟩ →
    ((∃ k v, l = s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v)) ∨
      ∃ v, l = s0 :: s0 :: s1 :: v) →
    ∃ j t, r = List.replicate (2*j) s1 ++ t ∧ t.headD s0 = s0

def H2 : Prop :=
  ∀ (n k : ℕ) (l r : List Symbol),
    run n = some ⟨B, s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: l), s0, r⟩ →
    ((∃ m v, l = s0 :: s1 :: (List.replicate m s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v)) ∨
      (k = 0 ∧ ∃ v, l = s0 :: s0 :: s1 :: v)) →
    k = 0 ∧ ∃ j t, r = List.replicate (2*j+1) s1 ++ t ∧ t.headD s0 = s0

lemma previous {n : ℕ} {c : Cfg} (h : run n = some c) (h0 : c ≠ ⟨A,[],s0,[]⟩) :
    ∃ m d, run m = some d ∧ step d = some c := by
  cases n with
  | zero => exact (h0 (Option.some.inj h.symm)).elim
  | succ n =>
    rw [run] at h
    cases he : run n with
    | none => simp [he] at h
    | some d => exact ⟨n,d,he,by simpa [he] using h⟩

lemma fromC {n : ℕ} {a : Symbol} {l r : List Symbol}
    (h : run n = some ⟨C,l,a,r⟩) (hl : l ≠ []) :
    ∃ m t, run m = some ⟨B,a::l,s0,t⟩ ∧ r = s1 :: t := by
  obtain ⟨m,⟨q,x,b,y⟩,hm,e⟩ := previous h (by simp)
  cases q <;> cases b <;> simp [step,table] at e
  cases x with
  | nil => simp_all
  | cons u v => simp at e; obtain ⟨rfl,rfl,rfl⟩ := e; exact ⟨m,y,hm,rfl⟩

lemma noA {n : ℕ} {l r : List Symbol}
    (h : run n = some ⟨A,s0::l,s0,r⟩) : False := by
  obtain ⟨m,⟨q,x,b,y⟩,hm,e⟩ := previous h (by simp)
  cases q <;> cases b <;> simp [step,table] at e
  obtain ⟨_,hy,_⟩ := e
  obtain ⟨m',⟨q',x',b',y'⟩,_,e'⟩ := previous hm (by simp)
  cases q' <;> cases b' <;> simp [step,table] at e'
  obtain ⟨_,_,rfl⟩ := e'
  contradiction

lemma beforeF {n : ℕ} {l r : List Symbol} {a : Symbol}
    (h : run n = some ⟨F,l,a,r⟩) (hl : l ≠ []) :
    ∃ k t m, r = List.replicate k s1 ++ s0 :: t ∧
      run m = some ⟨D,List.replicate k s1 ++ a :: l,s1,t⟩ := by
  induction n generalizing l r a with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h
    cases he : run n with
    | none => simp [he] at h
    | some d =>
      rw [he,Option.bind_some] at h
      obtain ⟨q,x,b,y⟩ := d
      cases q <;> cases b <;> simp [step,table] at h
      · cases x with
        | nil => simp_all
        | cons u v =>
          simp at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          exact ⟨0,y,n,rfl,he⟩
      · cases x with
        | nil => simp_all
        | cons u v =>
          simp at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          obtain ⟨k,t,m,hk,hm⟩ := ih he (by simp)
          exact ⟨k+1,t,m,by simp [List.replicate_succ,hk],by simpa [List.replicate_succ'] using hm⟩

lemma fromB {n : ℕ} {l t : List Symbol}
    (h : run n = some ⟨B,s1::s0::l,s1,s1::t⟩) :
    ∃ m u, t = s1 :: u ∧ run m = some ⟨B,s1::s1::s1::s0::l,s0,u⟩ := by
  obtain ⟨m,⟨q,x,b,y⟩,hm,e⟩ := previous h (by simp)
  cases q <;> cases b <;> simp [step,table] at e
  · obtain ⟨rfl,_⟩ := e
    exact (noA hm).elim
  · cases x with
    | nil => simp at e
    | cons u v =>
      simp at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      obtain ⟨j,w,hj,hw⟩ := fromC hm (by simp)
      exact ⟨j,w,hw,hj⟩

lemma beforeTurn {n : ℕ} {l r : List Symbol}
    (h : run n = some ⟨B,s0::l,s1,r⟩) (hr : r.headD s0 = s0) :
    (∃ m u, run m = some ⟨B,s1::s1::s1::s0::l,s0,u⟩ ∧ r = s0::s0::s1::u) ∨
    (∃ m k u, run m = some ⟨B,s0::s1::(List.replicate k s1 ++ s0::s1::s0::l),s0,u⟩ ∧
      r = s0 :: (List.replicate k s1 ++ s0::s1::s1::u)) := by
  obtain ⟨m,⟨q,x,b,y⟩,hm,e⟩ := previous h (by simp)
  cases q <;> cases b <;> simp [step,table] at e
  · obtain ⟨_,_,rfl⟩ := e
    contradiction
  cases x with
  | nil => simp at e
  | cons u v =>
    simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨k,t,j,hy,hj⟩ := beforeF hm (by simp)
    obtain ⟨a,⟨q,w,b,z⟩,ha,hz⟩ := previous hj (by simp)
    cases q <;> cases b <;> simp [step,table] at hz
    · cases k with
      | succ k => simp [List.replicate_succ] at hz
      | zero =>
        cases z with
        | nil => simp at hz
        | cons d e =>
          simp at hz
          obtain ⟨rfl,rfl,rfl⟩ := hz
          obtain ⟨i,u,he,hi⟩ := fromB ha
          exact Or.inl ⟨i,u,hi,by simp [hy,he]⟩
    · cases w with
      | nil => simp at hz
      | cons d e =>
        simp at hz
        obtain ⟨rfl,rfl,rfl⟩ := hz
        obtain ⟨i,u,hi,hu⟩ := fromC ha (by simp)
        exact Or.inr ⟨i,k,u,hi,by simp [hy,hu]⟩

lemma crossF {n : ℕ} (k : ℕ) {l r : List Symbol}
    (h : run n = some ⟨F,(List.replicate k s1 ++ s0::s1::l).tail,
        (List.replicate k s1 ++ s0::s1::l).headD s0,r⟩) :
    run (n+k+1) = some ⟨B,l,s1,s0 :: (List.replicate k s1 ++ r)⟩ := by
  induction k generalizing n r with
  | zero => rw [Nat.add_zero,run,h]; rfl
  | succ k ih =>
    have he : run (n+1) = some ⟨F,(List.replicate k s1 ++ s0::s1::l).tail,
        (List.replicate k s1 ++ s0::s1::l).headD s0,s1::r⟩ := by
      rw [run,h]
      rfl
    rw [show n+(k+1)+1 = n+1+k+1 by omega, ih he, List.replicate_succ',List.append_assoc]
    rfl

lemma firstPath {n : ℕ} {l r : List Symbol}
    (h : run n = some ⟨B,s1::s1::s1::l,s0,r⟩) :
    run (n+5) = some ⟨B,l,s1,s0::s0::s1::r⟩ := by
  rw [run,run,run,run,run,h]
  rfl

lemma secondPath {n k : ℕ} {l r : List Symbol}
    (h : run n = some ⟨B,s0::s1::(List.replicate k s1 ++ s0::s1::l),s0,r⟩) :
    run (n+3+k+1) = some ⟨B,l,s1,s0 :: (List.replicate k s1 ++ s0::s1::s1::r)⟩ := by
  apply crossF
  rw [run,run,run,h]
  rfl

/-- Neither test strengthens the original assertion. -/
theorem necessary (h : OMA.R_bb6_1e14_c_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n l r hr hl
    obtain ⟨j,t,he,ht⟩ := h _ _ _ (firstPath hr) rfl (hl.imp_right fun h' => ⟨rfl,h'⟩)
    simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at he
    exact ⟨j,t,he.2.2.2,ht⟩
  · intro n k l r hr hl
    have hh := h _ _ _ (secondPath hr) rfl (hl.imp_right (by
      rintro ⟨rfl,h'⟩
      exact ⟨rfl,h'⟩))
    obtain ⟨j,t,he,ht⟩ := hh
    cases k with
    | succ k => simp [List.replicate_succ] at he
    | zero =>
      refine ⟨rfl, ?_⟩
      cases j with
      | zero =>
        simp at he
        subst t
        contradiction
      | succ j =>
        rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega, List.replicate_succ,
          List.replicate_succ (n := 2*j+1)] at he
        simp only [List.replicate_zero, List.nil_append, List.cons_append, List.cons.injEq] at he
        exact ⟨j,t,he.2.2.2.2,ht⟩

theorem main : H1 → H2 → OMA.R_bb6_1e14_c_R1.H2 := by
  intro h₁ h₂ n l r hn hr hl
  have hstart : ∃ w, l = s0 :: w := by
    rcases hl with ⟨k,v,rfl⟩ | ⟨_,v,rfl⟩ <;> exact ⟨_,rfl⟩
  obtain ⟨w,rfl⟩ := hstart
  rcases beforeTurn hn hr with ⟨m,u,hm,rfl⟩ | ⟨m,k,u,hm,rfl⟩
  · obtain ⟨j,t,hjt,ht⟩ := h₁ m _ _ hm (hl.imp_right And.right)
    exact ⟨j,t,by rw [hjt]; rfl,ht⟩
  · obtain ⟨rfl,j,t,hjt,ht⟩ := h₂ m k _ _ hm (hl.imp_right (by
      rintro ⟨he,hv⟩
      refine ⟨?_,hv⟩
      cases k with
      | zero => rfl
      | succ k => simp [List.replicate_succ] at he))
    refine ⟨j+1,t,?_,ht⟩
    rw [hjt, show 2*(j+1)+1 = 2*j+1+1+1 by omega]
    rfl

end OMA.R_bb6_1e14_c_R1_H2_R1
