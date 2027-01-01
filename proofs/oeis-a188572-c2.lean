import OMAStatements.S_oeis_a188572_c2

open OMA.S_oeis_a188572_c2

private abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

private def step {p : ℕ} (v : V p) : V p :=
  let (x,y,z,w) := v
  (x+2*y+3*z, x+y+3*w, x+z+2*w, y+z+w)

private def state (p n : ℕ) : V p :=
  let (x,y,z,w) := quadPow n
  (x,y,z,w)

private theorem advance (p n : ℕ) : state p (n+1) = step (state p n) := by
  simp [state, quadPow, quadStep, step]

private theorem shift {p i j : ℕ} (h : state p i = state p j) (d : ℕ) :
    state p (i+d) = state p (j+d) := by
  induction d with
  | zero => exact h
  | succ d ih => rw [← Nat.add_assoc, ← Nat.add_assoc, advance, advance, ih]

private theorem injStep {p : ℕ} [Fact p.Prime] (h : (2 : ZMod p) ≠ 0) :
    Function.Injective (@step p) := by
  rintro ⟨x,y,z,w⟩ ⟨X,Y,Z,W⟩ e
  simp only [step, Prod.mk.injEq] at e ⊢
  obtain ⟨A,B,C,D⟩ := e
  have hw : w = W := by
    apply mul_left_cancel₀ (mul_ne_zero h h)
    linear_combination C + 2 * D - A
  have hz : z = Z := by
    apply mul_left_cancel₀ h
    linear_combination D - B + C
  exact ⟨by linear_combination C - hz - 2 * hw,
    by linear_combination D - hz - hw, hz, hw⟩

private theorem repeatState {α : Type} [Finite α] (f : ℕ → α) :
    ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne h with l | l
  · exact ⟨i,j,l,e⟩
  · exact ⟨j,i,l,e.symm⟩

private theorem hit (p n : ℕ) : (p : ℤ) ∣ a n ↔ (state p n).2.2.1 = 0 := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a n) p).symm

private theorem unbounded (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ (p : ℤ) ∣ a n := by
  by_cases h : p = 2
  · subst p
    have hz : state 2 (2+N) = (0,0,0,0) := by
      induction N with
      | zero => decide
      | succ n ih =>
        rw [← Nat.add_assoc, advance, ih]
        decide
    exact ⟨2+N, by omega, (hit _ _).mpr (by rw [hz])⟩
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hl := hp.two_le
    have hn : ¬ p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide) d; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  obtain ⟨i,j,l,e⟩ := repeatState (state p)
  let t := j-i
  have ht : 0 < t := by omega
  have cancel (m : ℕ) (eq : state p m = state p (t+m)) :
      state p 0 = state p t := by
    induction m with
    | zero => exact eq
    | succ m ih =>
      rw [← Nat.add_assoc, advance, advance] at eq
      exact ih (injStep h2 eq)
  have ret := cancel i (by rwa [show t+i = j by omega])
  suffices ∃ n, N ≤ n ∧ state p n = state p 0 by
    obtain ⟨n,hn,en⟩ := this
    exact ⟨n,hn,(hit _ _).mpr (by rw [en]; simp [state, quadPow])⟩
  induction N with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨m,hm,em⟩ := ih
    exact ⟨t+m,by omega,(shift ret m).symm.trans (by simpa using em)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a188572_c2.main := by
  intro p hp
  refine ⟨unbounded p hp, ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  let P := fun n : ℕ => (p : ℤ) ∣ a n
  have hi : (Set.ofPred P).Infinite := by
    intro hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    obtain ⟨n,hn,d⟩ := unbounded p hp (b+1)
    exact (Nat.not_succ_le_self b) (hn.trans (hb (show n ∈ Set.ofPred P from d)))
  let k := Nat.nth P
  have mono : StrictMono k := Nat.nth_strictMono hi
  have ran : Set.range k = Set.ofPred P := Nat.range_nth_of_infinite hi
  refine ⟨k,mono,ran,?_⟩
  have mem (i : ℕ) : (state p (k i)).2.2.1 = 0 :=
    (hit _ _).mp (show k i ∈ Set.ofPred P from ran ▸ Set.mem_range_self i)
  let gap := fun i => k (i+1) - k i
  have pos (i : ℕ) : k i < k (i+1) := mono (Nat.lt_succ_self i)
  have add (i : ℕ) : k i + gap i = k (i+1) := Nat.add_sub_of_le (pos i).le
  have bound (i j : ℕ) (e : state p (k i) = state p (k j)) : gap i ≤ gap j := by
    have h : k i + gap j ∈ Set.ofPred P := by
      apply (hit _ _).mpr
      rw [shift e, add]
      exact mem _
    rw [← ran] at h
    obtain ⟨m,hm⟩ := h
    have lt : i < m := mono.lt_iff_lt.mp (by rw [hm]; have := add j; have := pos j; omega)
    have := mono.monotone (show i+1 ≤ m from lt)
    have := add i
    omega
  obtain ⟨r,s,l,e⟩ := repeatState (fun i => state p (k i))
  refine ⟨r,s-r,by omega,?_⟩
  intro i hi'
  have eq : state p (k i) = state p (k (i+(s-r))) := by
    induction i,hi' using Nat.le_induction with
    | base => rwa [Nat.add_sub_of_le l.le]
    | succ i _ ih =>
      have g := le_antisymm (bound _ _ ih) (bound _ _ ih.symm)
      have f := shift ih (gap i)
      rw [add, g, add] at f
      rw [show i+1+(s-r) = i+(s-r)+1 by omega]
      exact f
  exact le_antisymm (bound _ _ eq.symm) (bound _ _ eq)
