import OMAReductions.R_bb6_sheep_map_R1_H2_R1

/-!
# Primitive starts for the stopping bound in the Sheep map

Credit: @ckpxgfnksd-max
Source: https://lefttosolve.com/cs/p/bb6-sheep-map
After Daniel Yuan's analysis and the inverse words of @MattGaiser.
The stopping bound is from @PythonProgrammer77, PR #403427.

A first counterexample x ≥ 57 has neither an odd nor a 2 mod 4
predecessor, removing two residue classes modulo 3 and 5 respectively.
Peel off its first step. For the remaining word, the triple (A,B,D)
encodes the affine map z ↦ (Az+B)/D on shifted values z = x−1.
The two open tests involve only integer arithmetic on words.
-/

namespace OMA.R_bb6_sheep_map_R1_H2_R1_H2_R1

-- The two letters are the odd branch (false) and the 2 mod 4 branch (true).
private lemma encode :
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  let f := fun (c : Bool) (v : ℕ × ℕ × ℕ) =>
    if c then (5*v.1,3*v.1+4*v.2.1,4*v.2.2) else (3*v.1,2*v.2.1,2*v.2.2)
  ∀ n x : ℕ, 5 ≤ x → T^[n] x % 4 ≠ 0 →
    ∃ (w : List Bool) (y : ℕ), w.length = n ∧ (y+1)%4 ≠ 0 ∧
      let v := w.foldr f (1,0,1)
      v.1*(x-1)+v.2.1 = v.2.2*y := by
  intro T f n
  induction n with
  | zero =>
    intro x hx bad
    change x%4 ≠ 0 at bad
    exact ⟨[], x-1, rfl, by omega, by simp⟩
  | succ n ih =>
    intro x hx bad
    have moving : x%4 ≠ 0 := by
      intro h
      have fix : T x = x := by dsimp [T]; split_ifs <;> omega
      exact bad ((congrArg (fun z => z%4) (Function.iterate_fixed fix (n+1))).trans h)
    rw [Function.iterate_succ_apply] at bad
    have lb : 5 ≤ T x := by dsimp [T]; split_ifs <;> omega
    obtain ⟨w,y,len,miss,eq⟩ := ih (T x) lb bad
    let v := w.foldr f (1,0,1)
    change v.1*(T x-1)+v.2.1 = v.2.2*y at eq
    by_cases h : x%2 = 1
    · have step : 3*(x-1) = 2*(T x-1) := by dsimp [T]; rw [if_pos h]; omega
      refine ⟨false::w,y,by simp [len],miss,?_⟩
      change 3*v.1*(x-1)+2*v.2.1 = 2*v.2.2*y
      calc
        _ = v.1*(3*(x-1))+2*v.2.1 := by ring
        _ = 2*(v.1*(T x-1)+v.2.1) := by rw [step]; ring
        _ = _ := by rw [eq]; ring
    · have step : 5*(x-1)+3 = 4*(T x-1) := by dsimp [T]; split_ifs <;> omega
      refine ⟨true::w,y,by simp [len],miss,?_⟩
      change 5*v.1*(x-1)+(3*v.1+4*v.2.1) = 4*v.2.2*y
      calc
        _ = v.1*(5*(x-1)+3)+4*v.2.1 := by ring
        _ = 4*(v.1*(T x-1)+v.2.1) := by rw [step]; ring
        _ = _ := by rw [eq]; ring

private lemma initial :
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  ∀ x : ℕ, 38 ≤ x → x < 57 → T^[(x-3)/4] x % 4 = 0 := by
  intro T x lo hi
  dsimp only [T]
  interval_cases x <;> decide

/-- Starting at 2m+1, the first shifted output is 3m. -/
def H1 : Prop :=
  let f := fun (c : Bool) (v : ℕ × ℕ × ℕ) =>
    if c then (5*v.1,3*v.1+4*v.2.1,4*v.2.2) else (3*v.1,2*v.2.1,2*v.2.2)
  ∀ (m y : ℕ) (w : List Bool), 28 ≤ m → m%3 ≠ 0 → m%5 ≠ 1 →
    w.length + 1 = (m-1)/2 →
    let v := w.foldr f (1,0,1)
    v.1*(3*m)+v.2.1 = v.2.2*y → (y+1)%4 = 0

/-- Starting at 4m+2, the first shifted output is 5m+2. -/
def H2 : Prop :=
  let f := fun (c : Bool) (v : ℕ × ℕ × ℕ) =>
    if c then (5*v.1,3*v.1+4*v.2.1,4*v.2.2) else (3*v.1,2*v.2.1,2*v.2.2)
  ∀ (m y : ℕ) (w : List Bool), 14 ≤ m → m%3 ≠ 2 → m%5 ≠ 4 →
    w.length + 2 = m →
    let v := w.foldr f (1,0,1)
    v.1*(5*m+2)+v.2.1 = v.2.2*y → (y+1)%4 = 0

theorem main : H1 → H2 → OMA.R_bb6_sheep_map_R1_H2_R1.H2 := by
  intro odd even a ha
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  change T^[a/4] (a+3) % 4 = 0
  have fix (x : ℕ) (h : x%4=0) : T x = x := by dsimp [T]; split_ifs <;> omega
  suffices all : ∀ x : ℕ, 38 ≤ x → T^[(x-3)/4] x % 4 = 0 by
    simpa only [Nat.add_sub_cancel] using all (a+3) (by omega)
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro lo
    by_cases sm : x < 57
    · exact initial x lo sm
    have inheritStep (u : ℕ) (hu : 38 ≤ u) (lt : u < x) (pre : T u = x) :
        T^[(x-3)/4] x % 4 = 0 := by
      have hit := ih u lt hu
      let d := (x-3)/4+1-(u-3)/4
      have add : (x-3)/4+1 = d+(u-3)/4 := by unfold d; omega
      have e : T^[(x-3)/4] x = T^[(x-3)/4+1] u := by
        rw [Function.iterate_succ_apply, pre]
      rw [e, add, Function.iterate_add_apply, Function.iterate_fixed (fix _ hit) d]
      exact hit
    by_cases three : x%3=1
    · exact inheritStep ((2*x+1)/3) (by omega) (by omega) (by dsimp [T]; split_ifs <;> omega)
    by_cases five : x%5=3
    · exact inheritStep ((4*x-2)/5) (by omega) (by omega) (by dsimp [T]; split_ifs <;> omega)
    by_cases stay : x%4=0
    · rw [Function.iterate_fixed (fix x stay)]
      exact stay
    by_contra miss
    let n := (x-3)/4-1
    have steps : (x-3)/4 = n+1 := by unfold n; omega
    rw [steps, Function.iterate_succ_apply] at miss
    obtain ⟨w,y,len,bad,eq⟩ := encode n (T x) (by dsimp [T]; split_ifs <;> omega) miss
    apply bad
    by_cases h : x%2 = 1
    · have step : T x - 1 = 3*(x/2) := by dsimp [T]; rw [if_pos h]; omega
      rw [step] at eq
      exact odd (x/2) y w (by omega) (by omega) (by omega) (by omega) eq
    · have step : T x - 1 = 5*(x/4)+2 := by dsimp [T]; split_ifs <;> omega
      rw [step] at eq
      exact even (x/4) y w (by omega) (by omega) (by omega) (by omega) eq

end OMA.R_bb6_sheep_map_R1_H2_R1_H2_R1