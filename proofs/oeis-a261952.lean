import OMAStatements.S_oeis_a261952
import Mathlib

open OMA.S_oeis_a261952 Finset PowerSeries

def Q (n:ℤ) (t:Tri) := 2∣t.x∧2∣t.y∧if t.up then -n≤t.x∧-n≤t.y∧t.x+t.y≤n else 1-n≤t.x∧1-n≤t.y∧t.x+t.y≤n+3∧(n<3→t.x≠2∧t.y≠2)

theorem v {s t : Tri} (a : 2∣s.x) (b : 2∣s.y) (c : 2∣t.x) (d : 2∣t.y) : overlaps s t ↔ s=t := by
  constructor
  · rintro ⟨u,v,h,g⟩
    have gap {i j : ℤ} (hi : 2 ∣ i) (hj : 2 ∣ j) :
        i = j ∨ (i : ℝ) + 2 ≤ j ∨ (j : ℝ) + 2 ≤ i := by
      norm_cast
      omega
    have := gap a c
    have := gap b d
    obtain ⟨_|_,x,y⟩ := s <;> obtain ⟨_|_,z,w⟩ := t <;> simp [inOpen] at h g <;> grind
  · rintro rfl
    use if s.up then s.x+1/2 else s.x-1/2, if s.up then s.y+1/2 else s.y-1/2
    grind [inOpen]

theorem c (n:ℕ) s t : let e := if n%2=0 then expandVV else expandSS; (t∈e s ↔ s∈e t) ∧ (t∈e s → (2∣s.x↔2∣t.x)∧(2∣s.y↔2∣t.y)) := by
  obtain ⟨_|_,x,y⟩ := s <;> obtain ⟨_|_,z,w⟩ := t <;> by_cases h : n%2=0 <;> simp [h, expandVV, expandSS] <;> grind

theorem s (n:ℕ) : ∀ t, (t∈(state n).1 ↔ Q n t∧¬Q (n-1) t) ∧ (t∈(state n).2 ↔ Q n t) := by
  induction n with
  | zero =>
    rintro ⟨_|_,x,y⟩ <;> simp [state, Q] <;> grind
  | succ n i =>
    intro t
    have e : t∈(state (n+1)).1 ↔ (∃ s∈(if n%2=0 then expandVV else expandSS) t, Q n s∧¬Q (n-1) s) ∧ 2∣t.x∧2∣t.y ∧ ¬Q n t := by
      have := c n
      have q a (h : Q n a) b c := v (s:=t) b c h.1 h.2.1
      simp only [state, mem_filter, mem_biUnion, i]
      grind [Q]
    rw [(by simp [state, i] : t∈(state (n+1)).2 ↔ Q n t∨t∈(state (n+1)).1), e]
    obtain ⟨_|_,x,y⟩ := t <;> by_cases h : n%2=0 <;> simp [h, expandVV, expandSS, Q] <;> grind (splits := 25)

theorem k (n:ℕ) : a (n+2) = 9*(n/2)+9+6*(n%2)+if n=1 then 3 else 0 := by
  let c : ℤ := if n%2=0 then n+2 else n+1
  let l : ℤ := (3*n+7)/2
  trans #(Ico (0:ℤ) (3*l+if n=1 then 3 else 0))
  · refine card_nbij' (fun ⟨_,x,y⟩ => if n=1∧0≤x∧0≤y∧x+y<5 then 3*l-1+(x+2*y)/2 else if x= -c then (y+c)/2 else if x+y=2*l-2*c then l+(x+c)/2 else 3*l-(x+c)/2) (fun m => if m<l then ⟨n%2=0, -c, 2*m-c⟩ else if m<2*l then ⟨n%2=0, 2*(m-l)-c, 4*l-c-2*m⟩ else if m<3*l then ⟨n%2=0, 6*l-c-2*m, -c⟩ else ⟨false, if m=3*l+1 then 0 else 2, if m=3*l then 0 else 2⟩) (fun ⟨p,x,y⟩ => ?_) (fun m => ?_) (fun ⟨p,x,y⟩ => ?_) fun m => ?_
    all_goals simp [s, Q]; grind (splits := 25)
  · simp; grind

theorem t (n:ℕ) : (a (n+2):ℚ) = 3*(13+6*n-(-1)^n)/4+if n=1 then 3 else 0 := by
  rw [k]
  obtain ⟨j,rfl|rfl⟩ := n.even_or_odd' <;> simp [pow_succ, Nat.mul_add_div] <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a261952.main := by
  have c : a 1 = 3 := by
    classical
    simp [a,state,expandVV]
    erw [filter_eq_self.2]
    · rfl
    norm_num [v]
  and_intros
  on_goal 3 => ext n; revert n
  all_goals rintro (_|_|_|_|_|_|_|n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C] <;> (try qify) <;> simp [show a 0 = 1 from rfl, c, t] <;> grind
