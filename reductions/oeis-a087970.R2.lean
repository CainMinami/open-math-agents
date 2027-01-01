import OMAStatements.S_oeis_a087970

-- Reduction oeis-a087970.R2
-- Credit: @kumagi
-- Source: https://oeis.org/A087970
-- uses note #2185825

/-!
Parity counts control the height of a simple Collatz prefix. The sixth power
of the cumulative correction from the additive ones is at most o+1 for o
distinct odd inputs above one. Thus a first escape needs excess parity drift.
The two hypotheses test short and long prefixes, both with finite horizons.
-/
namespace OMA.R_oeis_a087970_R2

open Finset OMA.S_oeis_a087970

/-- Only integer parity counts are used up to the quadratic cutoff. -/
def H1 : Prop :=
  ∀ k c : ℕ, 7 ≤ k → 1 ≤ c → c ≤ 2 → ∀ j : ℕ, j ≤ k^2 →
    let u := c * 3^k + 1
    let B := 3*c*4^k + 4
    let o := ((range j).filter fun i => (collatzStep^[i] u)%2 = 1).card
    (o+1)*(u*3^o)^6 ≤ (B*2^(j-o))^6

/-- Beyond the quadratic cutoff the odd density should be at most 5/13.
Only a finite number of prefixes per exponent need testing. -/
def H2 : Prop :=
  ∀ k c : ℕ, 7 ≤ k → 1 ≤ c → c ≤ 2 → ∀ j : ℕ, k^2 < j → j ≤ 3*c*4^k + 4 →
    let u := c * 3^k + 1
    let o := ((range j).filter fun i => (collatzStep^[i] u)%2 = 1).card
    13*o ≤ 5*j

lemma local_factor {m x : ℕ} (h : 2*m+1 ≤ x) :
    m*(3*x+1)^6 ≤ (m+1)*(3*x)^6 := by
  have aux : (x-1)*(3*x+1)^6 ≤ (x+1)*(3*x)^6 := by
    obtain ⟨y,rfl⟩ : ∃ y, x = y+1 := ⟨x-1, by omega⟩
    rw [Nat.add_sub_cancel]
    zify
    apply sub_nonneg.mp
    ring_nf
    positivity
  have h3 := Nat.mul_le_mul_left (x-1-2*m) (show (3*x)^6 ≤ (3*x+1)^6 by gcongr; omega)
  have he : x-1-2*m + 2*m + 1 = x := by omega
  generalize x-1-2*m = r at he h3
  have hx : x-1 = r+2*m := by omega
  rw [hx] at aux
  have hx' : x+1 = r+2*m+2 := by omega
  rw [hx'] at aux
  linarith only [aux,h3]

lemma correction {I : Finset ℕ} {x : ℕ → ℕ}
    (hi : Set.InjOn x I) (ho : ∀ i ∈ I, x i % 2 = 1 ∧ 1 < x i) :
    (∏ i ∈ I, (3*x i+1)^6) ≤ (I.card+1)*(∏ i ∈ I, (3*x i)^6) := by
  induction I using Finset.induction_on_max_value x with
  | empty => simp
  | insert a I ha hmax ih =>
    have sub : (I : Set ℕ) ⊆ ↑(insert a I) := fun _ h => mem_insert_of_mem h
    have ha' := ho a (mem_insert_self ..)
    have hlt (i : ℕ) (h : i ∈ I) : x i < x a := by
      apply lt_of_le_of_ne (hmax i h)
      exact fun he => ha ((hi (mem_insert_self ..) (sub h) he.symm) ▸ h)
    have cnt : I.card ≤ (Ico 1 (x a / 2)).card := by
      apply card_le_card_of_injOn (fun i => x i/2)
      · intro i h
        have := hlt i h
        have := ho i (sub h)
        exact mem_Ico.mpr (show 1 ≤ x i/2 ∧ x i/2 < x a/2 by omega)
      · intro i h j g he
        have := ho i (sub h)
        have := ho j (sub g)
        change x i/2 = x j/2 at he
        exact hi (sub h) (sub g) (by omega)
    rw [Nat.card_Ico] at cnt
    have local' := local_factor (m := I.card+1) (x := x a) (by omega)
    have prev := ih (hi.mono sub) fun i h => ho i (sub h)
    rw [prod_insert ha, card_insert_of_notMem ha, prod_insert ha]
    calc
      _ ≤ (3*x a+1)^6*((I.card+1)*(∏ i ∈ I, (3*x i)^6)) := Nat.mul_le_mul_left _ prev
      _ = (I.card+1)*(3*x a+1)^6*(∏ i ∈ I, (3*x i)^6) := by ring
      _ ≤ _ := by rw [← Nat.mul_assoc (I.card+1+1)]; exact Nat.mul_le_mul_right _ local'

lemma count_identity (x : ℕ → ℕ) (hx : ∀ i, x (i+1) = collatzStep (x i)) (j : ℕ) :
    let I := (range j).filter fun i => x i % 2 = 1
    x j * 2^(j-I.card) * (∏ i ∈ I, 3*x i) =
      x 0 * 3^I.card * (∏ i ∈ I, (3*x i+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let I := (range j).filter fun i => x i % 2 = 1
    have hn : j ∉ I := by simp [I]
    have hc : I.card ≤ j := (card_filter_le ..).trans (card_range _).le
    change x j * 2^(j-I.card) * (∏ i ∈ I, 3*x i) =
      x 0 * 3^I.card * (∏ i ∈ I, (3*x i+1)) at ih
    dsimp only
    rw [range_add_one, filter_insert]
    by_cases h : x j % 2 = 1
    · rw [if_pos h]
      have hs : x (j+1) = 3*x j+1 := by rw [hx, collatzStep, if_neg (by omega)]
      rw [card_insert_of_notMem hn, prod_insert hn, prod_insert hn,
        Nat.add_sub_add_right, pow_succ, hs]
      change (3*x j+1)*2^(j-I.card)*(3*x j*∏ i ∈ I, 3*x i) =
        x 0 * (3^I.card*3)*((3*x j+1)*∏ i ∈ I, (3*x i+1))
      exact (by simpa only [mul_comm, mul_assoc, mul_left_comm] using congrArg (fun z => 3*(3*x j+1)*z) ih)
    · rw [if_neg h]
      have hs : 2*x (j+1) = x j := by rw [hx, collatzStep, if_pos (by omega)]; omega
      change x (j+1) * 2^(j+1-I.card) * (∏ i ∈ I, 3*x i) =
        x 0 * 3^I.card * (∏ i ∈ I, (3*x i+1))
      rw [show j+1-I.card = j-I.card+1 by omega, pow_succ, ← ih]
      rw [show x (j+1)*(2^(j-I.card)*2) = 2*x (j+1)*2^(j-I.card) by ring, hs]

lemma parity_bound (x : ℕ → ℕ) (hx : ∀ i, x (i+1) = collatzStep (x i)) (j B : ℕ)
    (hi : Set.InjOn x (range j)) (hp : ∀ i < j, 1 < x i)
    (hc : let o := ((range j).filter fun i => x i % 2 = 1).card
          (o+1)*(x 0*3^o)^6 ≤ (B*2^(j-o))^6) :
    x j ≤ B := by
  let I := (range j).filter fun i => x i % 2 = 1
  have hh := correction (I := I) (hi.mono (filter_subset ..)) fun i h =>
    ⟨(mem_filter.mp h).2, hp i (mem_range.mp (mem_filter.mp h).1)⟩
  have eq := congrArg (fun z : ℕ => z^6) (count_identity x hx j)
  change (x j * 2^(j-I.card) * (∏ i ∈ I, 3*x i))^6 =
      (x 0 * 3^I.card * (∏ i ∈ I, (3*x i+1)))^6 at eq
  rw [mul_pow, mul_pow (x 0 * _), ← prod_pow, ← prod_pow] at eq
  have hpos : 0 < ∏ i ∈ I, (3*x i)^6 := by
    apply prod_pos
    intro i he
    have := hp i (mem_range.mp (mem_filter.mp he).1)
    positivity
  have le : (x j * 2^(j-I.card))^6 ≤ (B*2^(j-I.card))^6 := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [eq]
    refine le_trans (Nat.mul_le_mul_left _ hh) ?_
    rw [← Nat.mul_assoc, Nat.mul_comm _ (I.card+1)]
    exact Nat.mul_le_mul_right _ hc
  by_contra! hbad
  exact (not_lt.mpr le) (Nat.pow_lt_pow_left
    (Nat.mul_lt_mul_of_pos_right hbad (by positivity)) (by decide))

/-- The first violation is preceded by distinct inputs in [2,B]. -/
lemma first_escape (u B : ℕ) (hB : 4 ≤ B)
    (hc : ∀ j : ℕ, j ≤ B →
      let o := ((range j).filter fun i => (collatzStep^[i] u)%2 = 1).card
      (o+1)*(u*3^o)^6 ≤ (B*2^(j-o))^6) :
    ∀ j : ℕ, collatzStep^[j] u ≤ B := by
  by_contra! h
  let j := Nat.find h
  let x := fun i => collatzStep^[i] u
  have hs (i : ℕ) : x (i+1) = collatzStep (x i) := Function.iterate_succ_apply' ..
  have seen : B < x j := Nat.find_spec h
  have low (i : ℕ) (hi : i < j) : x i ≤ B := le_of_not_gt (Nat.find_min h hi)
  have hp (i : ℕ) (hi : i < j) : 1 < x i := by
    have aux (n : ℕ) : x n ∈ ({0,1,2,4} : Finset ℕ) →
        x (n+1) ∈ ({0,1,2,4} : Finset ℕ) := by
      rw [hs]
      simp only [mem_insert, mem_singleton]
      rintro (e|e|e|e) <;> rw [e] <;> decide
    by_contra! bad
    have hi' : x i ∈ ({0,1,2,4} : Finset ℕ) := by simp; omega
    have hu : x j ∈ ({0,1,2,4} : Finset ℕ) := Nat.le_induction hi' (fun n _ => aux n) j hi.le
    simp at hu
    omega
  have hinj : Set.InjOn x (range j) := by
    have key (a b : ℕ) (ha : a < b) (hb : b < j) (e : x a = x b) : False := by
      have he : x (j-b+a) = x j := by
        change collatzStep^[j-b+a] u = _
        rw [Function.iterate_add_apply]
        change collatzStep^[j-b] (x a) = _
        rw [e]
        change collatzStep^[j-b] (collatzStep^[b] u) = _
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hb.le]
      exact (not_lt.mpr (low _ (by omega : j-b+a < j))) (he.symm ▸ seen)
    intro a ha b hb e
    rcases lt_trichotomy a b with hlt|he|hgt
    · exact (key a b hlt (mem_range.mp hb) e).elim
    · exact he
    · exact (key b a hgt (mem_range.mp ha) e.symm).elim
  have len : j ≤ B := by
    have he : (range j).card ≤ (Icc 1 B).card :=
      card_le_card_of_injOn x (fun i h => mem_Icc.mpr
        ⟨(hp i (mem_range.mp h)).le, low i (mem_range.mp h)⟩) hinj
    simpa using he
  exact (not_lt.mpr (parity_bound x hs j B hinj hp (hc j len))) seen

lemma late {k c j o : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 2)
    (hl : j ≤ 3*c*4^k+4) (hd : 13*o ≤ 5*j) :
    (o+1)*((c*3^k+1)*3^o)^6 ≤ ((3*c*4^k+4)*2^(j-o))^6 := by
  have drift : 3^o ≤ 2^(j-o) := by
    by_contra! bad
    have h := Nat.pow_lt_pow_left bad (by decide : 8 ≠ 0)
    apply not_le_of_gt h
    rw [← pow_mul, Nat.mul_comm o 8]
    calc
      _ ≤ (3:ℕ)^(5*(j-o)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (3^5)^(j-o) := pow_mul ..
      _ ≤ (2^8)^(j-o) := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h1 : c*3^k+1 ≤ (c+1)*3^k := by
    rw [add_mul, one_mul]
    have : 0 < 3^k := by positivity
    omega
  have h2 : (c*3^k+1)^6 ≤ (3*c*4^k+4)^5 := by
    calc
      _ ≤ ((c+1)*3^k)^6 := Nat.pow_le_pow_left h1 _
      _ = (c+1)^6*(3^6)^k := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k]
      _ ≤ (3*c)^5*(4^5)^k := Nat.mul_le_mul (by interval_cases c <;> decide)
        (Nat.pow_le_pow_left (by decide) _)
      _ = (3*c*4^k)^5 := by rw [mul_pow (3*c), ← pow_mul, ← pow_mul, Nat.mul_comm k]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow (c*3^k+1), mul_pow (3*c*4^k+4), ← Nat.mul_assoc]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left drift _)
  rw [show (3*c*4^k+4)^6 = (3*c*4^k+4)*(3*c*4^k+4)^5 by rw [pow_succ']]
  exact Nat.mul_le_mul (by omega) h2

/-! Phase, cycle, and recurrence lemmas adapted from the merged R1. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/416087e80392d8a6c5838e285b29745c43fc02f5/reductions/oeis-a087970.R1.lean
/-! ### Three explicit steps -/

theorem step_a (x : ℕ) : collatzStep (4 * x + 1) = 12 * x + 4 := by
  unfold collatzStep
  split_ifs with h <;> omega

theorem step_b (x : ℕ) : collatzStep (12 * x + 4) = 6 * x + 2 := by
  unfold collatzStep
  split_ifs with h <;> omega

theorem step_c (x : ℕ) : collatzStep (6 * x + 2) = 3 * x + 1 := by
  unfold collatzStep
  split_ifs with h <;> omega

theorem iter1 (x : ℕ) : collatzStep^[1] (4 * x + 1) = 12 * x + 4 :=
  step_a x

theorem iter2 (x : ℕ) : collatzStep^[2] (4 * x + 1) = 6 * x + 2 := by
  show collatzStep (collatzStep (4 * x + 1)) = 6 * x + 2
  rw [step_a, step_b]

theorem iter3 (x : ℕ) : collatzStep^[3] (4 * x + 1) = 3 * x + 1 := by
  show collatzStep (collatzStep
    (collatzStep (4 * x + 1))) = 3 * x + 1
  rw [step_a, step_b, step_c]

theorem iter_le (x r : ℕ) (hr : r ≤ 3) :
    collatzStep^[r] (4 * x + 1) ≤ 12 * x + 4 := by
  interval_cases r
  · show 4 * x + 1 ≤ 12 * x + 4
    omega
  · exact (iter1 x).le
  · exact (iter2 x).le.trans (by omega)
  · exact (iter3 x).le.trans (by omega)

/-! ### The first phase of the trajectory of `2^N + 1` -/

theorem phase (i n : ℕ) :
    collatzStep^[3 * i] (2 ^ (n + 2 * i) + 1) = 3 ^ i * 2 ^ n + 1 := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have e1 : 3 * (i + 1) = 3 + 3 * i := by ring
    have e2 : n + 2 * (i + 1) = (n + 2) + 2 * i := by ring
    rw [e1, e2, Function.iterate_add_apply, ih (n + 2)]
    have e3 : 3 ^ i * 2 ^ (n + 2) + 1 = 4 * (3 ^ i * 2 ^ n) + 1 := by ring
    rw [e3, iter3]
    ring

theorem phase_le (i n j : ℕ) (hj : j ≤ 3 * i) :
    collatzStep^[j] (2 ^ (n + 2 * i) + 1) ≤ 3 * 2 ^ (n + 2 * i) + 4 := by
  induction i generalizing n j with
  | zero =>
    obtain rfl : j = 0 := by omega
    show 2 ^ (n + 2 * 0) + 1 ≤ 3 * 2 ^ (n + 2 * 0) + 4
    omega
  | succ i ih =>
    have e2 : n + 2 * (i + 1) = (n + 2) + 2 * i := by ring
    rw [e2]
    by_cases h : j ≤ 3 * i
    · exact ih (n + 2) j h
    · obtain ⟨r, rfl⟩ : ∃ r, j = r + 3 * i := ⟨j - 3 * i, by omega⟩
      rw [Function.iterate_add_apply, phase i (n + 2)]
      have e3 : 3 ^ i * 2 ^ (n + 2) + 1 = 4 * (3 ^ i * 2 ^ n) + 1 := by ring
      rw [e3]
      refine (iter_le _ r (by omega)).trans ?_
      have h34 : 3 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by norm_num) i
      have e5 : (4 : ℕ) ^ i = 2 ^ (2 * i) := by
        rw [pow_mul]
        norm_num
      have e4 : 2 ^ (n + 2 + 2 * i) = 4 * (4 ^ i * 2 ^ n) := by
        rw [e5]
        ring
      rw [e4]
      have h6 := Nat.mul_le_mul_right (2 ^ n) h34
      omega

/-- Transfer: a bound on the tail gives the maximum of the whole trajectory. -/
theorem greatest (n i : ℕ) (hi : 1 ≤ i)
    (hB : ∀ j : ℕ, collatzStep^[j] (3 ^ i * 2 ^ n + 1) ≤
      3 * 2 ^ (n + 2 * i) + 4) :
    IsGreatest (collatzOrbit (2 ^ (n + 2 * i) + 1))
      (3 * 2 ^ (n + 2 * i) + 4) := by
  constructor
  · refine Set.mem_range.2 ⟨1, ?_⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have e : 2 ^ (n + 2 * (i' + 1)) = 4 * 2 ^ (n + 2 * i') := by ring
    show collatzStep^[1] (2 ^ (n + 2 * (i' + 1)) + 1) =
      3 * 2 ^ (n + 2 * (i' + 1)) + 4
    rw [e, iter1]
    ring
  · rintro _ ⟨j, rfl⟩
    show collatzStep^[j] (2 ^ (n + 2 * i) + 1) ≤ 3 * 2 ^ (n + 2 * i) + 4
    by_cases h : j ≤ 3 * i
    · exact phase_le i n j h
    · obtain ⟨r, rfl⟩ : ∃ r, j = r + 3 * i := ⟨j - 3 * i, by omega⟩
      rw [Function.iterate_add_apply, phase i n]
      exact hB r

/-! ### Trajectories that reach `1` -/

theorem cycle_one : collatzStep^[3] 1 = 1 := by decide

theorem per (m J : ℕ) (h : collatzStep^[J] m = 1) (i : ℕ) :
    ∃ i', i' < J + 3 ∧
      collatzStep^[i] m = collatzStep^[i'] m := by
  induction i with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ i ih =>
    obtain ⟨i', hi', e⟩ := ih
    by_cases h' : i' + 1 < J + 3
    · refine ⟨i' + 1, h', ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
    · obtain rfl : i' = J + 2 := by omega
      refine ⟨J, by omega, ?_⟩
      have e3 : collatzStep^[3 + J] m = 1 := by
        rw [Function.iterate_add_apply, h]
        exact cycle_one
      have e4 : (3 : ℕ) + J = J + 2 + 1 := by ring
      calc collatzStep^[i + 1] m
          = collatzStep (collatzStep^[i] m) :=
            Function.iterate_succ_apply' _ _ _
        _ = collatzStep (collatzStep^[J + 2] m) := by
            rw [e]
        _ = collatzStep^[J + 2 + 1] m :=
            (Function.iterate_succ_apply' _ _ _).symm
        _ = collatzStep^[3 + J] m := by rw [e4]
        _ = 1 := e3
        _ = collatzStep^[J] m := h.symm

theorem bounded (m J B : ℕ) (h : collatzStep^[J] m = 1)
    (hb : ∀ i, i < J + 3 → collatzStep^[i] m ≤ B) (i : ℕ) :
    collatzStep^[i] m ≤ B := by
  obtain ⟨i', hi', e⟩ := per m J h i
  rw [e]
  exact hb i' hi'

theorem reach_add (m a b c : ℕ) (h1 : collatzStep^[a] m = c)
    (h2 : collatzStep^[b] c = 1) : collatzStep^[b + a] m = 1 := by
  rw [Function.iterate_add_apply, h1, h2]

theorem exists_greatest (m J : ℕ) (h : collatzStep^[J] m = 1) :
    ∃ x, IsGreatest (collatzOrbit m) x := by
  have hb : BddAbove (collatzOrbit m) := by
    refine ⟨(Finset.range (J + 3)).sup (fun i => collatzStep^[i] m), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact bounded m J _ h
      (fun i' hi' => Finset.le_sup (f := fun i => collatzStep^[i] m)
        (Finset.mem_range.2 hi')) i
  have hne : (collatzOrbit m).Nonempty :=
    ⟨m, Set.mem_range.2 ⟨0, rfl⟩⟩
  exact ⟨sSup (collatzOrbit m), Nat.sSup_mem hne hb,
    fun y hy => le_csSup hb hy⟩

set_option maxRecDepth 8000 in
/-- The trajectories of `2^n + 1` for `n < 12` reach `1`. -/
theorem small (n : ℕ) (hn : n < 12) :
    ∃ x, IsGreatest (collatzOrbit (2 ^ n + 1)) x := by
  interval_cases n
  · exact exists_greatest _ 1 (by decide)
  · exact exists_greatest _ 7 (by decide)
  · exact exists_greatest _ 5 (by decide)
  · exact exists_greatest _ 19 (by decide)
  · exact exists_greatest _ 12 (by decide)
  · exact exists_greatest _ 26 (by decide)
  · exact exists_greatest _ 27 (by decide)
  · exact exists_greatest (2 ^ 7 + 1) _ (reach_add (2 ^ 7 + 1) 40 _ 350 (by decide)
      (reach_add 350 40 41 911 (by decide) (by decide)))
  · exact exists_greatest (2 ^ 8 + 1) _ (reach_add (2 ^ 8 + 1) 40 _ 700 (by decide)
      (reach_add 700 40 42 1822 (by decide) (by decide)))
  · exact exists_greatest _ 35 (by decide)
  · exact exists_greatest _ 36 (by decide)
  · exact exists_greatest (2 ^ 11 + 1) _ (reach_add (2 ^ 11 + 1) 40 _ 881 (by decide)
      (reach_add 881 40 _ 395 (by decide) (reach_add 395 40 36 6154 (by decide) (by decide))))

/-! ### The closed form for `n ≥ 12` under the hypotheses -/

theorem value (h1 : ∀ k : ℕ, 6 ≤ k → ∀ j : ℕ, collatzStep^[j] (3^k+1) ≤ 3*4^k+4) (h2 : ∀ k : ℕ, 6 ≤ k → ∀ j : ℕ, collatzStep^[j] (2*3^k+1) ≤ 6*4^k+4) (n : ℕ) (hn : 12 ≤ n) :
    IsGreatest (collatzOrbit (2 ^ n + 1)) (3 * 2 ^ n + 4) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e : (2 : ℕ) ^ (0 + 2 * k) = 4 ^ k := by
      rw [zero_add, pow_mul]
      norm_num
    have g := greatest 0 k (by omega) (fun j => by
      rw [e, pow_zero, mul_one]
      exact h1 k (by omega) j)
    rw [zero_add] at g
    exact g
  · have e : (2 : ℕ) ^ (1 + 2 * k) = 2 * 4 ^ k := by
      rw [pow_add, pow_mul]
      norm_num
    have g := greatest 1 k (by omega) (fun j => by
      rw [e, pow_one, mul_comm (3 ^ k) 2]
      have h := h2 k (by omega) j
      omega)
    rw [add_comm 1 (2 * k)] at g
    exact g

theorem transfer (h1 : ∀ k : ℕ, 6 ≤ k → ∀ j : ℕ, collatzStep^[j] (3^k+1) ≤ 3*4^k+4)
    (h2 : ∀ k : ℕ, 6 ≤ k → ∀ j : ℕ, collatzStep^[j] (2*3^k+1) ≤ 6*4^k+4) :
    type_of% @OMA.S_oeis_a087970.main := by
  have ex : ∀ n : ℕ, ∃ x, IsGreatest (collatzOrbit (2 ^ n + 1)) x := by
    intro n
    by_cases hn : n < 12
    · exact small n hn
    · exact ⟨_, value h1 h2 n (by omega)⟩
  choose a ha using ex
  refine ⟨a, ha, ?_⟩
  intro n hn
  have e : ∀ m, 12 ≤ m → a m = 3 * 2 ^ m + 4 :=
    fun m hm => (ha m).unique (value h1 h2 m hm)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 2 = m := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  rw [e1, e2, e (m + 2) (by omega), e m (by omega), e (m + 1) (by omega)]
  ring

/-- At offset zero the full orbit continues past 1, unlike the stopped
table. This entry is absent from every recurrence equation. -/
lemma full_zero : IsGreatest (collatzOrbit (2^0+1)) 4 := by
  refine ⟨⟨2, by decide⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  apply bounded _ 1 _ (by decide)
  intro j hj
  interval_cases j <;> decide

/-- At every positive index the first step dominates the entire 1,4,2 cycle. -/
lemma cycle_le_first (n : ℕ) (hn : 1 ≤ n) :
    4 ≤ collatzStep (2^n+1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
  rw [collatzStep, pow_succ, if_neg (by omega)]
  omega

/- The exceptional k=6 case is checked up to the first visit to the cycle. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
lemma six (c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 2) :
    ∀ j : ℕ, collatzStep^[j] (c*3^6+1) ≤ 3*c*4^6+4 := by
  interval_cases c
  · apply bounded _ 95 _ (by decide +kernel)
    have h : ∀ i : Fin 98, collatzStep^[i.val] (1*3^6+1) ≤ 3*1*4^6+4 := by decide +kernel
    exact fun i hi => h ⟨i,hi⟩
  · apply bounded _ 34 _ (by decide +kernel)
    have h : ∀ i : Fin 37, collatzStep^[i.val] (2*3^6+1) ≤ 3*2*4^6+4 := by decide +kernel
    exact fun i hi => h ⟨i,hi⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087970.main := by
  intro short long
  have tails (k c : ℕ) (hk : 6 ≤ k) (hc : 1 ≤ c) (hc' : c ≤ 2) :
      ∀ j : ℕ, collatzStep^[j] (c*3^k+1) ≤ 3*c*4^k+4 := by
    rcases hk.eq_or_lt with e|hl
    · rw [← e]
      exact six c hc hc'
    apply first_escape _ _ (by omega)
    intro j hj
    by_cases h : j ≤ k^2
    · exact short k c hl hc hc' j h
    · exact late hc hc' hj (long k c hl hc hc' j (by omega) hj)
  apply transfer
  · intro k hk
    simpa using tails k 1 hk (by decide) (by decide)
  · intro k hk
    exact tails k 2 hk (by decide) (by decide)
end OMA.R_oeis_a087970_R2

