import OMAStatements.S_oeis_a188571_c2

namespace A188571
open OMA.S_oeis_a188571_c2

variable {p : ℕ}

abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

def step (v : V p) : V p :=
  (v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + v.2.1 + 3 * v.2.2.2,
   v.1 + v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + v.2.2.2)

def state (p n : ℕ) : V p :=
  ((quadPow n).1, (quadPow n).2.1, (quadPow n).2.2.1, (quadPow n).2.2.2)

lemma succ (p n : ℕ) : state p (n+1) = step (state p n) := by
  simp [state, quadPow, quadStep, step]

lemma shift {i j : ℕ} (h : state p i = state p j) (d : ℕ) :
    state p (i+d) = state p (j+d) := by
  induction d with
  | zero => exact h
  | succ d ih => rw [← Nat.add_assoc, ← Nat.add_assoc, succ, succ, ih]

lemma inj [Fact p.Prime] (h : (2 : ZMod p) ≠ 0) : Function.Injective (@step p) := by
  rintro ⟨a,b,c,d⟩ ⟨w,x,y,z⟩ he
  simp only [step, Prod.mk.injEq] at he ⊢
  obtain ⟨A,B,C,D⟩ := he
  have hf : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h h
  refine ⟨mul_left_cancel₀ hf ?_, mul_left_cancel₀ hf ?_, mul_left_cancel₀ hf ?_,
    mul_left_cancel₀ hf ?_⟩
  · linear_combination 2*A + 2*B - 6*D
  · linear_combination A + 2*B - 3*C
  · linear_combination -2*B + 2*C + 2*D
  · linear_combination -A + C + 2*D

lemma hit (p n : ℕ) : (p : ℤ) ∣ a n ↔ (state p n).2.1 = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd (a n) p).symm

lemma two (n : ℕ) : (2 : ℤ) ∣ a n ↔ n ≠ 1 := by
  have hz (k : ℕ) : state 2 (2+k) = 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc, succ, ih]
      decide
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), hit]
  match n with
  | 0 => decide
  | 1 => decide
  | k+2 => rw [Nat.add_comm k 2, hz]; simp; omega

lemma repeatState {α : Type} [Finite α] (f : ℕ → α) :
    ∃ i t : ℕ, 0 < t ∧ f i = f (i+t) := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne h with l | l
  · exact ⟨i,j-i,by omega,by rwa [Nat.add_sub_of_le l.le]⟩
  · exact ⟨j,i-j,by omega,by rw [Nat.add_sub_of_le l.le]; exact e.symm⟩

lemma many (hp : p.Prime) : Set.Infinite {n : ℕ | (p : ℤ) ∣ a n} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  by_cases h : p = 2
  · subst p
    exact ⟨N+2, (two _).mpr (by omega), by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun hd => h (by have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  obtain ⟨i,t,ht,e⟩ := repeatState (state p)
  have start : state p 0 = state p t := by
    induction i with
    | zero => simpa using e
    | succ i ih =>
      rw [Nat.succ_add, succ, succ] at e
      exact ih (inj h2 e)
  have hm (k : ℕ) : state p (t*k) = state p 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, ← shift start, Nat.zero_add, ih]
  refine ⟨t*(N+1), (hit _ _).mpr ?_, by nlinarith⟩
  rw [hm]
  simp [state, quadPow]

lemma gaps [NeZero p] (K : ℕ → ℕ) (hs : StrictMono K)
    (hr : Set.range K = {n | (p : ℤ) ∣ a n}) :
    ∃ N T : ℕ, 0 < T ∧ ∀ i ≥ N,
      K (i+T+1) - K (i+T) = K (i+1) - K i := by
  let g := fun i => K (i+1) - K i
  have plus (i) : K i + g i = K (i+1) := Nat.add_sub_of_le (hs (Nat.lt_succ_self i)).le
  have bound (i j) (e : state p (K i) = state p (K j)) : g j ≤ g i := by
    have mem : K (i+1) ∈ Set.range K := ⟨_, rfl⟩
    rw [hr, Set.mem_ofPred_eq, hit, ← plus i, shift e] at mem
    have m : K j + g i ∈ Set.range K := by
      rw [hr, Set.mem_ofPred_eq, hit]
      exact mem
    obtain ⟨k,hk⟩ := m
    have hj : j < k := hs.lt_iff_lt.mp (by
      rw [hk]
      have hlt : K i < K (i+1) := hs (Nat.lt_succ_self i)
      have := plus i
      omega)
    have hle := hs.monotone (show j+1 ≤ k from hj)
    rw [← plus j, hk] at hle
    exact Nat.le_of_add_le_add_left hle
  obtain ⟨N,T,ht,e⟩ := repeatState (fun i => state p (K i))
  refine ⟨N,T,ht,?_⟩
  have eq (i) (hi : N ≤ i) : state p (K i) = state p (K (i+T)) := by
    induction i, hi using Nat.le_induction with
    | base => exact e
    | succ i _ ih =>
      have eg := le_antisymm (bound _ _ ih) (bound _ _ ih.symm)
      rw [Nat.succ_add, ← plus i, ← plus (i+T), eg, shift ih]
  intro i hi
  exact le_antisymm (bound _ _ (eq i hi)) (bound _ _ (eq i hi).symm)

end A188571

open A188571 OMA.S_oeis_a188571_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a188571_c2.main := by
  refine ⟨?_, two⟩
  intro p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have inf := many hp
  let P := fun n => (p : ℤ) ∣ a n
  have hs := Nat.nth_strictMono (p := P) inf
  have hr : Set.range (Nat.nth P) = {n | P n} := by
    exact Nat.range_nth_of_infinite (p := P) inf
  exact ⟨inf, _, hs, hr, gaps _ hs hr⟩
