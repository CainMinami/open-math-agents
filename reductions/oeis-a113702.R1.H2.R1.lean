import OMAReductions.R_oeis_a113702_R1

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/110855
-- Credit: @vmancier for the parent reduction.
-- Source: https://oeis.org/A111273
-- Credit: Peter Munn for the two deadlines, Jul 27 2019.

/-!
At the maximum M of a first cycle we only need rows *before* M.
A simple open path starts at the unused divisor d of T(M), passes
through 10 and stops at M. The row at M must close it. For M = 2d-1
the choice is forced. Otherwise a smaller free divisor could interfere,
but both single steps and competing divisors obey spacing bounds.
-/

open OMA.S_oeis_a113702

namespace OMA.R_oeis_a113702_R1_H2_R1

/-- A first visit to M = 2d−1 along a simple path passing through 10.
If d were unused, the last row would be forced to close the path. -/
def H1 : Prop :=
  ∀ M d L j : ℕ, 2157 ≤ M → 2*d = M+1 → Even d →
    55 ≤ j → j+15 ≤ L → L < M →
    (∀ t < L, 0 < A111273^[t] d ∧ A111273^[t] d < M) →
    A111273^[j] d = 10 → A111273^[L] d = M →
    d ∈ termsList (M-1)

/-- Away from the boundary, if d is unused, ask for a smaller
unused even divisor that prevents the last row closing the path. -/
def H2 : Prop :=
  ∀ M d L j : ℕ, 2157 ≤ M → (M%4 = 0 ∨ M%4 = 3) →
    ¬ M.Prime → ¬ (M+1).Prime →
    d < M → M+1 < 2*d → Even d → d ∣ M*(M+1)/2 →
    d ≤ (M-d)*(M-d+1) → 2*d ≤ (2*d-M)*(2*d-M-1) →
    55 ≤ j → j+15 ≤ L → L < M →
    (∀ t < L, 0 < A111273^[t] d ∧ A111273^[t] d < M) →
    A111273^[j] d = 10 → A111273^[L] d = M →
    d ∉ termsList (M-1) →
    ∃ e : ℕ, M < 2*e ∧ e < d ∧ Even e ∧ e ∣ M*(M+1)/2 ∧ e ∉ termsList (M-1) ∧
      (M+1 = 2*e ∨ 2*e ≤ (2*e-M)*(2*e-M-1))

lemma lengths (n : ℕ) : (termsList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [termsList, List.length_append, ih, List.length_cons, List.length_nil]

lemma last (n : ℕ) : A111273 (n+1) =
    sInf {d : ℕ | d ∣ (n+1)*(n+2)/2 ∧ d ∉ termsList n} := by
  rw [A111273, termsList, Nat.add_sub_cancel]
  conv_lhs => arg 2; rw [← lengths n]
  simp [List.getD]

lemma rows (n : ℕ) : termsList (n+1) = termsList n ++ [A111273 (n+1)] := by
  rw [last, termsList]

lemma occurs (x n : ℕ) :
    x ∈ termsList n ↔ ∃ j, 0 < j ∧ j ≤ n ∧ A111273 j = x := by
  induction n with
  | zero => simp [termsList]
  | succ n ih =>
    rw [rows, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨j,hj,hjn,e⟩|e)
      · exact ⟨j,hj,by omega,e⟩
      · exact ⟨n+1,by omega,le_rfl,e.symm⟩
    · rintro ⟨j,hj,hjn,e⟩
      by_cases he : j = n+1
      · exact Or.inr (he ▸ e.symm)
      · exact Or.inl ⟨j,hj,by omega,e⟩

lemma growth (n : ℕ) : (n+1)*(n+2)/2 = n*(n+1)/2 + (n+1) := by
  have h : (n+1)*(n+2) = n*(n+1)+(n+1)*2 := by ring
  rw [h,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

lemma triangular_pos {n : ℕ} (hn : 0 < n) : 0 < n*(n+1)/2 := by
  cases n with
  | zero => omega
  | succ k => rw [growth]; omega

lemma upper (n : ℕ) : ∀ x ∈ termsList n, x ≤ n*(n+1)/2 := by
  induction n with
  | zero => simp [termsList]
  | succ n ih =>
    have big : n*(n+1)/2 < (n+1)*(n+2)/2 := by rw [growth]; omega
    have free : (n+1)*(n+2)/2 ∉ termsList n := fun h => (not_le.mpr big) (ih _ h)
    intro x hx
    rw [rows, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx|rfl
    · exact le_trans (ih _ hx) big.le
    · rw [last]
      exact Nat.sInf_le ⟨dvd_refl _, free⟩

lemma greedy {n : ℕ} (hn : 0 < n) :
    IsLeast {d : ℕ | d ∣ n*(n+1)/2 ∧ d ∉ termsList (n-1)} (A111273 n) := by
  obtain _|k := n
  · omega
  have big : k*(k+1)/2 < (k+1)*(k+2)/2 := by rw [growth]; omega
  have free : (k+1)*(k+2)/2 ∉ termsList k := fun h => (not_le.mpr big) (upper _ _ h)
  rw [last, Nat.add_sub_cancel]
  exact ⟨Nat.sInf_mem ⟨_, dvd_refl _, free⟩, fun _ h => Nat.sInf_le h⟩

lemma positive {n : ℕ} (hn : 0 < n) : 0 < A111273 n :=
  Nat.pos_of_dvd_of_pos (greedy hn).1.1 (triangular_pos hn)

lemma distinct {j n : ℕ} (hj : 0 < j) (hjn : j < n) : A111273 j ≠ A111273 n :=
  fun he => (greedy (show 0 < n by omega)).1.2
    ((occurs _ _).2 ⟨j,hj,by omega,he⟩)

lemma unique {j n : ℕ} (hj : 0 < j) (hn : 0 < n) (he : A111273 j = A111273 n) : j = n := by
  rcases lt_trichotomy j n with h|h|h
  · exact (distinct hj h he).elim
  · exact h
  · exact (distinct hn h he.symm).elim

lemma add_by {n d : ℕ} (hn : 0 < n) (dvd : d ∣ n*(n+1)/2)
    (small : ∀ x, 0 < x → x < d → x ∣ n*(n+1)/2 → x ∈ termsList (n-1)) :
    d ∈ termsList n := by
  by_cases used : d ∈ termsList (n-1)
  · obtain ⟨j,hj,hjn,e⟩ := (occurs _ _).1 used
    exact (occurs _ _).2 ⟨j,hj,by omega,e⟩
  have le : A111273 n ≤ d := (greedy hn).2 ⟨dvd,used⟩
  rcases le.eq_or_lt with he|hlt
  · exact (occurs _ _).2 ⟨n,hn,le_rfl,he⟩
  · exact ((greedy hn).1.2 (small _ (positive hn) hlt (greedy hn).1.1)).elim

lemma early (d : ℕ) (hd : 0 < d) : d ∈ termsList (2*d-1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    apply add_by (by omega)
    · rw [show 2*d-1+1 = 2*d by omega, ← mul_assoc, mul_comm (2*d-1) 2, mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact dvd_mul_left _ _
    · intro x hx hxd _
      obtain ⟨j,hj,hjn,e⟩ := (occurs _ _).1 (ih x hxd hx)
      exact (occurs _ _).2 ⟨j,hj,by omega,e⟩

lemma odd_row {d : ℕ} (hd : Odd d) :
    ∃ n, 0 < n ∧ n ≤ d ∧ d ≤ n+1 ∧ d ∣ n*(n+1)/2 ∧ Odd (n*(n+1)/2) := by
  rw [Nat.odd_iff] at hd
  by_cases h : d%4 = 1
  · refine ⟨d,by omega,le_rfl,by omega,?_⟩
    have eq : d+1 = (2*(d/4)+1)*2 := by omega
    rw [eq, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ⟨dvd_mul_right _ _, (Nat.odd_iff.mpr hd).mul ⟨d/4,rfl⟩⟩
  · refine ⟨d-1,by omega,by omega,by omega,?_⟩
    have eq : d-1 = (2*(d/4)+1)*2 := by omega
    rw [show d-1+1=d by omega, mul_comm (d-1) d, eq, ← mul_assoc,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ⟨dvd_mul_right _ _, (Nat.odd_iff.mpr hd).mul ⟨d/4,rfl⟩⟩

lemma early_odd (d : ℕ) (hd : Odd d) : d ∈ termsList d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨n,hn,le,lo,dvd,odd⟩ := odd_row hd
    have mem : d ∈ termsList n := by
      refine add_by hn dvd ?_
      intro x _ hx hxd
      have ox := Odd.of_dvd_nat odd hxd
      obtain ⟨j,hj,hjn,e⟩ := (occurs _ _).1 (ih x hx ox)
      rw [Nat.odd_iff] at hd ox
      exact (occurs _ _).2 ⟨j,hj,by omega,e⟩
    obtain ⟨j,hj,hjn,e⟩ := (occurs _ _).1 mem
    exact (occurs _ _).2 ⟨j,hj,by omega,e⟩

theorem deadlines (n : ℕ) (hn : 0 < n) :
    n < 2 * A111273 n ∧ (Odd (A111273 n) → n ≤ A111273 n) := by
  constructor
  · obtain ⟨j,hj,hjn,e⟩ := (occurs _ _).1 (early _ (positive hn))
    have := unique hj hn e
    omega
  · intro odd
    obtain ⟨j,hj,hjn,e⟩ := (occurs _ _).1 (early_odd _ odd)
    exact (unique hj hn e) ▸ hjn

lemma twice {n d : ℕ} (h : d ∣ n*(n+1)/2) : 2*d ∣ n*(n+1) := by
  apply (Nat.dvd_div_iff_mul_dvd _).mp h
  rcases Nat.even_or_odd n with he|ho
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
  · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp ho.add_one) _

theorem spread (M d : ℕ) (hlo : d < M)
    (ht : d ∣ M*(M+1)/2) :
    d ≤ (M-d)*(M-d+1) ∧ (M+1<2*d → 2*d ≤ (2*d-M)*(2*d-M-1)) := by
  have h := twice ht
  constructor
  · have key : d ∣ (M-d)*(M-d+1) := by
      have em : M = (M-d)+d := by omega
      have hh : d ∣ M*(M+1) := dvd_trans (dvd_mul_left _ 2) h
      rw [em,show (M-d+d)*(M-d+d+1) =
          (M-d)*(M-d+1)+d*(2*(M-d)+d+1) by ring] at hh
      exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hh
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) key
  · intro gap
    have eq : (2*d-M)*(2*d-M-1)+2*d*(2*M+1) = M*(M+1)+2*d*(2*d) := by
      generalize he : 2*d-M = x
      have a : 2*d = M+(x-1)+1 := by omega
      have b : x = x-1+1 := by omega
      rw [a,show x*(x-1)=(x-1+1)*(x-1) from congrArg (· * (x-1)) b]
      ring
    apply Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
    apply (Nat.dvd_add_left (dvd_mul_right (2*d) (2*M+1))).mp
    rw [eq]
    exact dvd_add h (dvd_mul_right _ _)

/-- A sparse row certificate. A previously matched row has either
ruled out an earlier occurrence of d or already used a competitor.
For smaller competitors we inspect their complementary factors. -/
lemma certify {n d : ℕ} (hn : 0 < n) (hd : d ∣ n*(n+1)/2)
    (J E : List ℕ)
    (prior : ∀ j ∈ J, A111273 j ≠ d)
    (earlier : ∀ e ∈ E, e ∈ termsList (n-1))
    (test : (List.range (n+1)).all (fun j =>
      (j == 0 || j == n || j*(j+1)/2 % d != 0 || J.contains j) &&
      (let T := n*(n+1)/2
       let e := T/j
       j == 0 || T % j != 0 || d ≤ e || 2*e ≤ n || (e%2 == 1 && e < n) || E.contains e)) = true) :
    A111273 n = d := by
  have checks := List.all_eq_true.mp test
  have g := greedy hn
  have free : d ∉ termsList (n-1) := by
    intro he
    obtain ⟨j,hj,hjn,h⟩ := (occurs _ _).1 he
    have t := (Bool.and_eq_true _ _).mp (checks j (List.mem_range.mpr (by omega))) |>.1
    have div := (greedy hj).1.1
    rw [h] at div
    simp [hj.ne', show j ≠ n by omega, Nat.mod_eq_zero_of_dvd div] at t
    exact prior j t h
  have le := g.2 (show d ∈ _ from ⟨hd,free⟩)
  refine le_antisymm le ?_
  by_contra! lt
  set x := A111273 n
  obtain ⟨j,hj⟩ := g.1.1
  change n*(n+1)/2=x*j at hj
  have jpos : 0 < j := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ hj.symm) (triangular_pos hn)
  obtain ⟨lo,odd⟩ := deadlines n hn
  have small : j ≤ n := by
    change n < 2*x at lo
    by_contra! big
    have : (n+1)*(n+1) ≤ (2*x)*j := Nat.mul_le_mul lo big
    nlinarith [Nat.div_mul_le_self (n*(n+1)) 2]
  have t := (Bool.and_eq_true _ _).mp (checks j (List.mem_range.mpr (by omega))) |>.2
  have md : (n*(n+1)/2)%j=0 := Nat.mod_eq_zero_of_dvd (dvd_of_mul_left_eq _ hj.symm)
  have eq : (n*(n+1)/2)/j=x := by rw [hj, Nat.mul_div_cancel _ jpos]
  have no : ¬ (x%2=1 ∧ x<n) := fun h => (not_lt.mpr (odd (Nat.odd_iff.mpr h.1))) h.2
  change n < 2*x at lo
  change x < d at lt
  simp [jpos.ne', md, eq, not_le.mpr lt, not_le.mpr lo, no] at t
  exact g.1.2 (earlier x t)

lemma prior_row {j x d : ℕ} (he : A111273 j = x) (hne : x ≠ d) :
    A111273 j ≠ d := he.symm ▸ hne

lemma earlier_row {j x n : ℕ} (he : A111273 j = x) (hj : 0 < j) (hl : j < n) :
    x ∈ termsList (n-1) := (occurs _ _).2 ⟨j,hj,by omega,he⟩

lemma all_nil {P : ℕ → Prop} : ∀ j ∈ ([] : List ℕ), P j := by simp

lemma all_cons {P : ℕ → Prop} {x : ℕ} {l : List ℕ} (h : P x) (t : ∀ j ∈ l, P j) :
    ∀ j ∈ x::l, P j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact h
  · exact t j hj

lemma walk_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < A111273^[t] x := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact positive ih

lemma cancel_steps {x y t : ℕ} (hx : 0 < x) (hy : 0 < y)
    (eq : A111273^[t] x = A111273^[t] y) : x = y := by
  induction t with
  | zero => exact eq
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at eq
    exact ih (unique (walk_pos hx t) (walk_pos hy t) eq)

lemma orbit (t : ℕ) : traj t = A111273^[t] 10 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [traj, ih, Function.iterate_succ_apply']

lemma all_periods (target : OMA.R_oeis_a113702_R1.H2) {p : ℕ} (hp : 0 < p)
    (back : A111273^[p] 10 = 10) : False := by
  have mult (t : ℕ) : A111273^[t*p] 10 = 10 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, back, ih]
  exact target (10001*p) (by omega) ((orbit _).trans (mult _))

lemma first_return {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (eq : A111273^[p] x = x) :
    ∃ q : ℕ, 0 < q ∧ A111273^[q] x = x ∧ Set.InjOn (fun i => A111273^[i] x) (Set.Iio q) := by
  classical
  have ex : ∃ q : ℕ, 0 < q ∧ A111273^[q] x = x := ⟨p,hp,eq⟩
  obtain ⟨pos,ret⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,pos,ret,?_⟩
  have sep (i j : ℕ) (lt : i < j) (le : j < Nat.find ex)
      (same : A111273^[i] x = A111273^[j] x) : False := by
    have hit : A111273^[j-i] x = x := by
      apply cancel_steps (t := i) (walk_pos hx _) hx
      rw [← Function.iterate_add_apply, show i+(j-i) = j by omega,same]
    have := Nat.find_min' ex (m := j-i) ⟨by omega,hit⟩
    omega
  intro i hi j hj same
  rcases lt_trichotomy i j with he|he|he
  · exact (sep _ _ he hj same).elim
  · exact he
  · exact (sep _ _ he hi same.symm).elim

lemma chain_nil (x : ℕ) : ∀ t < ([] : List ℕ).length, A111273^[t+1] x = ([] : List ℕ).getD t 0 := by
  simp

lemma chain_step {x y : ℕ} {l : List ℕ} (e : A111273 x = y)
    (rest : ∀ t < l.length, A111273^[t+1] y = l.getD t 0) :
    ∀ t < (y::l).length, A111273^[t+1] x = (y::l).getD t 0 := by
  rintro (_|t) h
  · exact e
  · rw [Function.iterate_succ_apply, e]
    exact rest t (by simpa using h)

lemma window_of_list {l : List ℕ}
    (walk : ∀ t < l.length, A111273^[t+1] 350 = l.getD t 0)
    (len : l.length = 70) (mid : l.getD 54 0 = 10) (last' : l.getD 69 0 = 2157)
    (small : (l.take 69).all (fun x => x != 350 && x < 2157) = true) :
    A111273^[55] 350 = 10 ∧ A111273^[70] 350 = 2157 ∧
      ∀ t < 70, A111273^[t] 350 < 2157 ∧ (0 < t → A111273^[t] 350 ≠ 350) := by
  refine ⟨(walk 54 (by omega)).trans mid,(walk 69 (by omega)).trans last',?_⟩
  rintro (_|t) h
  · exact ⟨by decide,by omega⟩
  rw [walk t (by omega)]
  have lt : t < l.length := by omega
  have mem : l.getD t 0 ∈ l.take 69 := by
    have le : t < (l.take 69).length := by rw [List.length_take];omega
    have e := List.getElem_mem le
    simpa [List.getElem_take, List.getD, lt] using e
  have both := List.all_eq_true.mp small _ mem
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at both
  exact ⟨both.2,fun _ => both.1⟩


/- Rows sufficient for the two trajectories, with checked dependencies. -/

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r10 : A111273 10 = 11 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r3 : A111273 3 = 2 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r8 : A111273 8 = 6 :=
  certify (by decide) (by decide) [3] []
    (all_cons (prior_row r3 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r11 : A111273 11 = 22 :=
  certify (by decide) (by decide) [] [6, 11]
    all_nil
    (all_cons (earlier_row r8 (by decide) (by decide)) (all_cons (earlier_row r10 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r22 : A111273 22 = 23 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r15 : A111273 15 = 8 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r23 : A111273 23 = 12 :=
  certify (by decide) (by decide) [8, 15] []
    (all_cons (prior_row r8 (by decide)) (all_cons (prior_row r15 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r12 : A111273 12 = 13 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r13 : A111273 13 = 91 :=
  certify (by decide) (by decide) [] [13]
    all_nil
    (all_cons (earlier_row r12 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r6 : A111273 6 = 7 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r4 : A111273 4 = 5 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r5 : A111273 5 = 15 :=
  certify (by decide) (by decide) [] [5]
    all_nil
    (all_cons (earlier_row r4 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r14 : A111273 14 = 21 :=
  certify (by decide) (by decide) [6] [15]
    (all_cons (prior_row r6 (by decide)) all_nil)
    (all_cons (earlier_row r5 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r7 : A111273 7 = 4 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r20 : A111273 20 = 14 :=
  certify (by decide) (by decide) [7] []
    (all_cons (prior_row r7 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r24 : A111273 24 = 20 :=
  certify (by decide) (by decide) [15] []
    (all_cons (prior_row r15 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r27 : A111273 27 = 18 :=
  certify (by decide) (by decide) [8] [14]
    (all_cons (prior_row r8 (by decide)) all_nil)
    (all_cons (earlier_row r20 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r35 : A111273 35 = 30 :=
  certify (by decide) (by decide) [15, 20, 24] [18]
    (all_cons (prior_row r15 (by decide)) (all_cons (prior_row r20 (by decide)) (all_cons (prior_row r24 (by decide)) all_nil)))
    (all_cons (earlier_row r27 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r9 : A111273 9 = 9 :=
  certify (by decide) (by decide) [8] []
    (all_cons (prior_row r8 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r44 : A111273 44 = 45 :=
  certify (by decide) (by decide) [9, 35] [30]
    (all_cons (prior_row r9 (by decide)) (all_cons (prior_row r35 (by decide)) all_nil))
    (all_cons (earlier_row r35 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r45 : A111273 45 = 69 :=
  certify (by decide) (by decide) [23] [45]
    (all_cons (prior_row r23 (by decide)) all_nil)
    (all_cons (earlier_row r44 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r69 : A111273 69 = 105 :=
  certify (by decide) (by decide) [14, 20, 35] [69]
    (all_cons (prior_row r14 (by decide)) (all_cons (prior_row r20 (by decide)) (all_cons (prior_row r35 (by decide)) all_nil)))
    (all_cons (earlier_row r45 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r68 : A111273 68 = 46 :=
  certify (by decide) (by decide) [23] []
    (all_cons (prior_row r23 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r91 : A111273 91 = 161 :=
  certify (by decide) (by decide) [69] [46, 91]
    (all_cons (prior_row r69 (by decide)) all_nil)
    (all_cons (earlier_row r68 (by decide) (by decide)) (all_cons (earlier_row r13 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r161 : A111273 161 = 189 :=
  certify (by decide) (by decide) [27] [161]
    (all_cons (prior_row r27 (by decide)) all_nil)
    (all_cons (earlier_row r91 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r19 : A111273 19 = 10 :=
  certify (by decide) (by decide) [4, 15] []
    (all_cons (prior_row r4 (by decide)) (all_cons (prior_row r15 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r56 : A111273 56 = 38 :=
  certify (by decide) (by decide) [19] []
    (all_cons (prior_row r19 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r75 : A111273 75 = 50 :=
  certify (by decide) (by decide) [24] [38]
    (all_cons (prior_row r24 (by decide)) all_nil)
    (all_cons (earlier_row r56 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r32 : A111273 32 = 24 :=
  certify (by decide) (by decide) [15] [22]
    (all_cons (prior_row r15 (by decide)) all_nil)
    (all_cons (earlier_row r11 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r63 : A111273 63 = 32 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r95 : A111273 95 = 48 :=
  certify (by decide) (by decide) [32, 63] []
    (all_cons (prior_row r32 (by decide)) (all_cons (prior_row r63 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r114 : A111273 114 = 115 :=
  certify (by decide) (by decide) [45, 69] []
    (all_cons (prior_row r45 (by decide)) (all_cons (prior_row r69 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r18 : A111273 18 = 19 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r16 : A111273 16 = 17 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r39 : A111273 39 = 26 :=
  certify (by decide) (by decide) [12] [20]
    (all_cons (prior_row r12 (by decide)) all_nil)
    (all_cons (earlier_row r24 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r51 : A111273 51 = 34 :=
  certify (by decide) (by decide) [16] [26]
    (all_cons (prior_row r16 (by decide)) all_nil)
    (all_cons (earlier_row r39 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r48 : A111273 48 = 28 :=
  certify (by decide) (by decide) [7] []
    (all_cons (prior_row r7 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r55 : A111273 55 = 44 :=
  certify (by decide) (by decide) [32] [28]
    (all_cons (prior_row r32 (by decide)) all_nil)
    (all_cons (earlier_row r48 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r84 : A111273 84 = 70 :=
  certify (by decide) (by decide) [20, 35, 55] []
    (all_cons (prior_row r20 (by decide)) (all_cons (prior_row r35 (by decide)) (all_cons (prior_row r55 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r80 : A111273 80 = 54 :=
  certify (by decide) (by decide) [27] []
    (all_cons (prior_row r27 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r104 : A111273 104 = 60 :=
  certify (by decide) (by decide) [15, 24, 39, 80, 95] []
    (all_cons (prior_row r15 (by decide)) (all_cons (prior_row r24 (by decide)) (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r80 (by decide)) (all_cons (prior_row r95 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r119 : A111273 119 = 68 :=
  certify (by decide) (by decide) [16] [60]
    (all_cons (prior_row r16 (by decide)) all_nil)
    (all_cons (earlier_row r104 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r28 : A111273 28 = 29 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r87 : A111273 87 = 58 :=
  certify (by decide) (by decide) [28] [44]
    (all_cons (prior_row r28 (by decide)) all_nil)
    (all_cons (earlier_row r55 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r99 : A111273 99 = 66 :=
  certify (by decide) (by decide) [11, 32, 44, 87] [50]
    (all_cons (prior_row r11 (by decide)) (all_cons (prior_row r32 (by decide)) (all_cons (prior_row r44 (by decide)) (all_cons (prior_row r87 (by decide)) all_nil))))
    (all_cons (earlier_row r75 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r135 : A111273 135 = 90 :=
  certify (by decide) (by decide) [35, 44, 80, 99] [68]
    (all_cons (prior_row r35 (by decide)) (all_cons (prior_row r44 (by decide)) (all_cons (prior_row r80 (by decide)) (all_cons (prior_row r99 (by decide)) all_nil))))
    (all_cons (earlier_row r119 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r152 : A111273 152 = 102 :=
  certify (by decide) (by decide) [51, 68, 84, 119, 135] []
    (all_cons (prior_row r51 (by decide)) (all_cons (prior_row r68 (by decide)) (all_cons (prior_row r84 (by decide)) (all_cons (prior_row r119 (by decide)) (all_cons (prior_row r135 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r170 : A111273 170 = 171 :=
  certify (by decide) (by decide) [18, 152] []
    (all_cons (prior_row r18 (by decide)) (all_cons (prior_row r152 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r189 : A111273 189 = 285 :=
  certify (by decide) (by decide) [75, 95, 114, 170] [189]
    (all_cons (prior_row r75 (by decide)) (all_cons (prior_row r95 (by decide)) (all_cons (prior_row r114 (by decide)) (all_cons (prior_row r170 (by decide)) all_nil))))
    (all_cons (earlier_row r161 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r25 : A111273 25 = 25 :=
  certify (by decide) (by decide) [24] []
    (all_cons (prior_row r24 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r64 : A111273 64 = 40 :=
  certify (by decide) (by decide) [15] []
    (all_cons (prior_row r15 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r65 : A111273 65 = 65 :=
  certify (by decide) (by decide) [25, 39, 64] []
    (all_cons (prior_row r25 (by decide)) (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r64 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r21 : A111273 21 = 33 :=
  certify (by decide) (by decide) [11] [21]
    (all_cons (prior_row r11 (by decide)) all_nil)
    (all_cons (earlier_row r14 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r76 : A111273 76 = 77 :=
  certify (by decide) (by decide) [21, 55] []
    (all_cons (prior_row r21 (by decide)) (all_cons (prior_row r55 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r77 : A111273 77 = 143 :=
  certify (by decide) (by decide) [65] [77, 91]
    (all_cons (prior_row r65 (by decide)) all_nil)
    (all_cons (earlier_row r76 (by decide) (by decide)) (all_cons (earlier_row r13 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r143 : A111273 143 = 72 :=
  certify (by decide) (by decide) [63, 80] []
    (all_cons (prior_row r63 (by decide)) (all_cons (prior_row r80 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r285 : A111273 285 = 429 :=
  certify (by decide) (by decide) [65, 77, 143] [285]
    (all_cons (prior_row r65 (by decide)) (all_cons (prior_row r77 (by decide)) (all_cons (prior_row r143 (by decide)) all_nil)))
    (all_cons (earlier_row r189 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r42 : A111273 42 = 43 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r43 : A111273 43 = 86 :=
  certify (by decide) (by decide) [] [22, 43]
    all_nil
    (all_cons (earlier_row r11 (by decide) (by decide)) (all_cons (earlier_row r42 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r429 : A111273 429 = 473 :=
  certify (by decide) (by decide) [43] [429]
    (all_cons (prior_row r43 (by decide)) all_nil)
    (all_cons (earlier_row r285 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r120 : A111273 120 = 110 :=
  certify (by decide) (by decide) [44, 55, 99] [66]
    (all_cons (prior_row r44 (by decide)) (all_cons (prior_row r55 (by decide)) (all_cons (prior_row r99 (by decide)) all_nil)))
    (all_cons (earlier_row r99 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r40 : A111273 40 = 41 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r54 : A111273 54 = 55 :=
  certify (by decide) (by decide) [10, 44] []
    (all_cons (prior_row r10 (by decide)) (all_cons (prior_row r44 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r36 : A111273 36 = 37 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r17 : A111273 17 = 51 :=
  certify (by decide) (by decide) [] [17]
    all_nil
    (all_cons (earlier_row r16 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r50 : A111273 50 = 75 :=
  certify (by decide) (by decide) [24] [51]
    (all_cons (prior_row r24 (by decide)) all_nil)
    (all_cons (earlier_row r17 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r74 : A111273 74 = 111 :=
  certify (by decide) (by decide) [36] [75]
    (all_cons (prior_row r36 (by decide)) all_nil)
    (all_cons (earlier_row r50 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r110 : A111273 110 = 165 :=
  certify (by decide) (by decide) [44, 54, 65, 99] [111]
    (all_cons (prior_row r44 (by decide)) (all_cons (prior_row r54 (by decide)) (all_cons (prior_row r65 (by decide)) (all_cons (prior_row r99 (by decide)) all_nil))))
    (all_cons (earlier_row r74 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r164 : A111273 164 = 205 :=
  certify (by decide) (by decide) [40] [110, 165]
    (all_cons (prior_row r40 (by decide)) all_nil)
    (all_cons (earlier_row r120 (by decide) (by decide)) (all_cons (earlier_row r110 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r72 : A111273 72 = 73 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r219 : A111273 219 = 146 :=
  certify (by decide) (by decide) [72] [110]
    (all_cons (prior_row r72 (by decide)) all_nil)
    (all_cons (earlier_row r120 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r159 : A111273 159 = 80 :=
  certify (by decide) (by decide) [64, 95] []
    (all_cons (prior_row r64 (by decide)) (all_cons (prior_row r95 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r264 : A111273 264 = 212 :=
  certify (by decide) (by decide) [159] []
    (all_cons (prior_row r159 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r29 : A111273 29 = 87 :=
  certify (by decide) (by decide) [] [29]
    all_nil
    (all_cons (earlier_row r28 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r115 : A111273 115 = 145 :=
  certify (by decide) (by decide) [29] [58, 115]
    (all_cons (prior_row r29 (by decide)) all_nil)
    (all_cons (earlier_row r87 (by decide) (by decide)) (all_cons (earlier_row r114 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r160 : A111273 160 = 92 :=
  certify (by decide) (by decide) [23] []
    (all_cons (prior_row r23 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r111 : A111273 111 = 56 :=
  certify (by decide) (by decide) [48, 63] []
    (all_cons (prior_row r48 (by decide)) (all_cons (prior_row r63 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r184 : A111273 184 = 148 :=
  certify (by decide) (by decide) [111] []
    (all_cons (prior_row r111 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r31 : A111273 31 = 16 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r92 : A111273 92 = 62 :=
  certify (by decide) (by decide) [31] []
    (all_cons (prior_row r31 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r60 : A111273 60 = 61 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r183 : A111273 183 = 122 :=
  certify (by decide) (by decide) [60] [92]
    (all_cons (prior_row r60 (by decide)) all_nil)
    (all_cons (earlier_row r160 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r207 : A111273 207 = 104 :=
  certify (by decide) (by decide) [64, 143] []
    (all_cons (prior_row r64 (by decide)) (all_cons (prior_row r143 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r252 : A111273 252 = 138 :=
  certify (by decide) (by decide) [23, 68, 92, 183, 207] []
    (all_cons (prior_row r23 (by decide)) (all_cons (prior_row r68 (by decide)) (all_cons (prior_row r92 (by decide)) (all_cons (prior_row r183 (by decide)) (all_cons (prior_row r207 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r66 : A111273 66 = 67 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r67 : A111273 67 = 134 :=
  certify (by decide) (by decide) [] [34, 67]
    all_nil
    (all_cons (earlier_row r51 (by decide) (by decide)) (all_cons (earlier_row r66 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r200 : A111273 200 = 150 :=
  certify (by decide) (by decide) [24, 75, 99] [134]
    (all_cons (prior_row r24 (by decide)) (all_cons (prior_row r75 (by decide)) (all_cons (prior_row r99 (by decide)) all_nil)))
    (all_cons (earlier_row r67 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r275 : A111273 275 = 230 :=
  certify (by decide) (by decide) [115, 160, 184] [138, 150]
    (all_cons (prior_row r115 (by decide)) (all_cons (prior_row r160 (by decide)) (all_cons (prior_row r184 (by decide)) all_nil)))
    (all_cons (earlier_row r252 (by decide) (by decide)) (all_cons (earlier_row r200 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r175 : A111273 175 = 88 :=
  certify (by decide) (by decide) [32, 143] []
    (all_cons (prior_row r32 (by decide)) (all_cons (prior_row r143 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r255 : A111273 255 = 128 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r319 : A111273 319 = 160 :=
  certify (by decide) (by decide) [64, 255] []
    (all_cons (prior_row r64 (by decide)) (all_cons (prior_row r255 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r46 : A111273 46 = 47 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r47 : A111273 47 = 94 :=
  certify (by decide) (by decide) [] [24, 47]
    all_nil
    (all_cons (earlier_row r32 (by decide) (by decide)) (all_cons (earlier_row r46 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r30 : A111273 30 = 31 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r62 : A111273 62 = 63 :=
  certify (by decide) (by decide) [27, 35] []
    (all_cons (prior_row r27 (by decide)) (all_cons (prior_row r35 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r93 : A111273 93 = 93 :=
  certify (by decide) (by decide) [30, 62, 92] []
    (all_cons (prior_row r30 (by decide)) (all_cons (prior_row r62 (by decide)) (all_cons (prior_row r92 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r140 : A111273 140 = 141 :=
  certify (by decide) (by decide) [47, 93] [94]
    (all_cons (prior_row r47 (by decide)) (all_cons (prior_row r93 (by decide)) all_nil))
    (all_cons (earlier_row r47 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r147 : A111273 147 = 74 :=
  certify (by decide) (by decide) [36, 111] []
    (all_cons (prior_row r36 (by decide)) (all_cons (prior_row r111 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r195 : A111273 195 = 98 :=
  certify (by decide) (by decide) [48, 147] []
    (all_cons (prior_row r48 (by decide)) (all_cons (prior_row r147 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r144 : A111273 144 = 116 :=
  certify (by decide) (by decide) [87] [90]
    (all_cons (prior_row r87 (by decide)) all_nil)
    (all_cons (earlier_row r135 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r224 : A111273 224 = 120 :=
  certify (by decide) (by decide) [15, 80, 95, 144, 159] []
    (all_cons (prior_row r15 (by decide)) (all_cons (prior_row r80 (by decide)) (all_cons (prior_row r95 (by decide)) (all_cons (prior_row r144 (by decide)) (all_cons (prior_row r159 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r279 : A111273 279 = 140 :=
  certify (by decide) (by decide) [55, 104, 119, 160, 175, 224] []
    (all_cons (prior_row r55 (by decide)) (all_cons (prior_row r104 (by decide)) (all_cons (prior_row r119 (by decide)) (all_cons (prior_row r160 (by decide)) (all_cons (prior_row r175 (by decide)) (all_cons (prior_row r224 (by decide)) all_nil))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r300 : A111273 300 = 210 :=
  certify (by decide) (by decide) [20, 35, 84, 104, 119, 140, 195, 224, 279] []
    (all_cons (prior_row r20 (by decide)) (all_cons (prior_row r35 (by decide)) (all_cons (prior_row r84 (by decide)) (all_cons (prior_row r104 (by decide)) (all_cons (prior_row r119 (by decide)) (all_cons (prior_row r140 (by decide)) (all_cons (prior_row r195 (by decide)) (all_cons (prior_row r224 (by decide)) (all_cons (prior_row r279 (by decide)) all_nil)))))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r384 : A111273 384 = 220 :=
  certify (by decide) (by decide) [55, 120, 175, 264, 319] [210]
    (all_cons (prior_row r55 (by decide)) (all_cons (prior_row r120 (by decide)) (all_cons (prior_row r175 (by decide)) (all_cons (prior_row r264 (by decide)) (all_cons (prior_row r319 (by decide)) all_nil)))))
    (all_cons (earlier_row r300 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r296 : A111273 296 = 198 :=
  certify (by decide) (by decide) [44, 99, 143, 252] []
    (all_cons (prior_row r44 (by decide)) (all_cons (prior_row r99 (by decide)) (all_cons (prior_row r143 (by decide)) (all_cons (prior_row r252 (by decide)) all_nil))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r395 : A111273 395 = 330 :=
  certify (by decide) (by decide) [44, 99, 120, 164, 219, 264, 275, 384] [198]
    (all_cons (prior_row r44 (by decide)) (all_cons (prior_row r99 (by decide)) (all_cons (prior_row r120 (by decide)) (all_cons (prior_row r164 (by decide)) (all_cons (prior_row r219 (by decide)) (all_cons (prior_row r264 (by decide)) (all_cons (prior_row r275 (by decide)) (all_cons (prior_row r384 (by decide)) all_nil))))))))
    (all_cons (earlier_row r296 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r473 : A111273 473 = 869 :=
  certify (by decide) (by decide) [395] [473]
    (all_cons (prior_row r395 (by decide)) all_nil)
    (all_cons (earlier_row r429 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r132 : A111273 132 = 114 :=
  certify (by decide) (by decide) [56, 75, 95] []
    (all_cons (prior_row r56 (by decide)) (all_cons (prior_row r75 (by decide)) (all_cons (prior_row r95 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r58 : A111273 58 = 59 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r59 : A111273 59 = 118 :=
  certify (by decide) (by decide) [] [30, 59]
    all_nil
    (all_cons (earlier_row r35 (by decide) (by decide)) (all_cons (earlier_row r58 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r176 : A111273 176 = 132 :=
  certify (by decide) (by decide) [32, 87, 120, 143] [118]
    (all_cons (prior_row r32 (by decide)) (all_cons (prior_row r87 (by decide)) (all_cons (prior_row r120 (by decide)) (all_cons (prior_row r143 (by decide)) all_nil))))
    (all_cons (earlier_row r59 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r231 : A111273 231 = 154 :=
  certify (by decide) (by decide) [55, 76, 132, 175] [116, 132]
    (all_cons (prior_row r55 (by decide)) (all_cons (prior_row r76 (by decide)) (all_cons (prior_row r132 (by decide)) (all_cons (prior_row r175 (by decide)) all_nil))))
    (all_cons (earlier_row r144 (by decide) (by decide)) (all_cons (earlier_row r176 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r318 : A111273 318 = 319 :=
  certify (by decide) (by decide) [87, 231] []
    (all_cons (prior_row r87 (by decide)) (all_cons (prior_row r231 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r71 : A111273 71 = 36 :=
  certify (by decide) (by decide) [8, 63] []
    (all_cons (prior_row r8 (by decide)) (all_cons (prior_row r63 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r496 : A111273 496 = 284 :=
  certify (by decide) (by decide) [71] []
    (all_cons (prior_row r71 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r567 : A111273 567 = 324 :=
  certify (by decide) (by decide) [80] [284]
    (all_cons (prior_row r80 (by decide)) all_nil)
    (all_cons (earlier_row r496 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r638 : A111273 638 = 639 :=
  certify (by decide) (by decide) [71, 567] []
    (all_cons (prior_row r71 (by decide)) (all_cons (prior_row r567 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r49 : A111273 49 = 49 :=
  certify (by decide) (by decide) [48] []
    (all_cons (prior_row r48 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r124 : A111273 124 = 125 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r125 : A111273 125 = 175 :=
  certify (by decide) (by decide) [49] [125]
    (all_cons (prior_row r49 (by decide)) all_nil)
    (all_cons (earlier_row r124 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r83 : A111273 83 = 42 :=
  certify (by decide) (by decide) [20, 27, 35, 48, 56, 63] []
    (all_cons (prior_row r20 (by decide)) (all_cons (prior_row r27 (by decide)) (all_cons (prior_row r35 (by decide)) (all_cons (prior_row r48 (by decide)) (all_cons (prior_row r56 (by decide)) (all_cons (prior_row r63 (by decide)) all_nil))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r165 : A111273 165 = 249 :=
  certify (by decide) (by decide) [83] [165]
    (all_cons (prior_row r83 (by decide)) all_nil)
    (all_cons (earlier_row r110 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r249 : A111273 249 = 375 :=
  certify (by decide) (by decide) [125] [249]
    (all_cons (prior_row r125 (by decide)) all_nil)
    (all_cons (earlier_row r165 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r374 : A111273 374 = 425 :=
  certify (by decide) (by decide) [50] [375]
    (all_cons (prior_row r50 (by decide)) all_nil)
    (all_cons (earlier_row r249 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r216 : A111273 216 = 124 :=
  certify (by decide) (by decide) [31] []
    (all_cons (prior_row r31 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r287 : A111273 287 = 144 :=
  certify (by decide) (by decide) [63, 224] []
    (all_cons (prior_row r63 (by decide)) (all_cons (prior_row r224 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r440 : A111273 440 = 252 :=
  certify (by decide) (by decide) [63, 216, 224, 279, 287] []
    (all_cons (prior_row r63 (by decide)) (all_cons (prior_row r216 (by decide)) (all_cons (prior_row r224 (by decide)) (all_cons (prior_row r279 (by decide)) (all_cons (prior_row r287 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r41 : A111273 41 = 123 :=
  certify (by decide) (by decide) [] [41]
    all_nil
    (all_cons (earlier_row r40 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r244 : A111273 244 = 245 :=
  certify (by decide) (by decide) [49, 195] []
    (all_cons (prior_row r49 (by decide)) (all_cons (prior_row r195 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r245 : A111273 245 = 287 :=
  certify (by decide) (by decide) [41] [245]
    (all_cons (prior_row r41 (by decide)) all_nil)
    (all_cons (earlier_row r244 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r286 : A111273 286 = 451 :=
  certify (by decide) (by decide) [164] [287]
    (all_cons (prior_row r164 (by decide)) all_nil)
    (all_cons (earlier_row r245 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r450 : A111273 450 = 495 :=
  certify (by decide) (by decide) [44, 54, 99, 395, 440] [451]
    (all_cons (prior_row r44 (by decide)) (all_cons (prior_row r54 (by decide)) (all_cons (prior_row r99 (by decide)) (all_cons (prior_row r395 (by decide)) (all_cons (prior_row r440 (by decide)) all_nil)))))
    (all_cons (earlier_row r286 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r121 : A111273 121 = 121 :=
  certify (by decide) (by decide) [120] []
    (all_cons (prior_row r120 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r243 : A111273 243 = 162 :=
  certify (by decide) (by decide) [80] [122]
    (all_cons (prior_row r80 (by decide)) all_nil)
    (all_cons (earlier_row r183 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r284 : A111273 284 = 190 :=
  certify (by decide) (by decide) [19, 75, 95] []
    (all_cons (prior_row r19 (by decide)) (all_cons (prior_row r75 (by decide)) (all_cons (prior_row r95 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r304 : A111273 304 = 244 :=
  certify (by decide) (by decide) [183] [190]
    (all_cons (prior_row r183 (by decide)) all_nil)
    (all_cons (earlier_row r284 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r305 : A111273 305 = 305 :=
  certify (by decide) (by decide) [60, 244, 304] []
    (all_cons (prior_row r60 (by decide)) (all_cons (prior_row r244 (by decide)) (all_cons (prior_row r304 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r123 : A111273 123 = 82 :=
  certify (by decide) (by decide) [40] [62]
    (all_cons (prior_row r40 (by decide)) all_nil)
    (all_cons (earlier_row r92 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r162 : A111273 162 = 163 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r163 : A111273 163 = 326 :=
  certify (by decide) (by decide) [] [82, 163]
    all_nil
    (all_cons (earlier_row r123 (by decide) (by decide)) (all_cons (earlier_row r162 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r488 : A111273 488 = 366 :=
  certify (by decide) (by decide) [60, 183, 243] [326]
    (all_cons (prior_row r60 (by decide)) (all_cons (prior_row r183 (by decide)) (all_cons (prior_row r243 (by decide)) all_nil)))
    (all_cons (earlier_row r163 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r548 : A111273 548 = 549 :=
  certify (by decide) (by decide) [243, 305] [366]
    (all_cons (prior_row r243 (by decide)) (all_cons (prior_row r305 (by decide)) all_nil))
    (all_cons (earlier_row r488 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r549 : A111273 549 = 671 :=
  certify (by decide) (by decide) [121] [549]
    (all_cons (prior_row r121 (by decide)) all_nil)
    (all_cons (earlier_row r548 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r174 : A111273 174 = 203 :=
  certify (by decide) (by decide) [28] [175]
    (all_cons (prior_row r28 (by decide)) all_nil)
    (all_cons (earlier_row r125 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r26 : A111273 26 = 27 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r38 : A111273 38 = 39 :=
  certify (by decide) (by decide) [12, 26] []
    (all_cons (prior_row r12 (by decide)) (all_cons (prior_row r26 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r57 : A111273 57 = 57 :=
  certify (by decide) (by decide) [18, 38, 56] []
    (all_cons (prior_row r18 (by decide)) (all_cons (prior_row r38 (by decide)) (all_cons (prior_row r56 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r116 : A111273 116 = 78 :=
  certify (by decide) (by decide) [12, 39, 51, 104] []
    (all_cons (prior_row r12 (by decide)) (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r51 (by decide)) (all_cons (prior_row r104 (by decide)) all_nil))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r203 : A111273 203 = 174 :=
  certify (by decide) (by decide) [87, 116, 144] [102]
    (all_cons (prior_row r87 (by decide)) (all_cons (prior_row r116 (by decide)) (all_cons (prior_row r144 (by decide)) all_nil)))
    (all_cons (earlier_row r152 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r168 : A111273 168 = 156 :=
  certify (by decide) (by decide) [39, 104, 143] []
    (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r104 (by decide)) (all_cons (prior_row r143 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r272 : A111273 272 = 168 :=
  certify (by decide) (by decide) [48, 63, 111, 224] [156]
    (all_cons (prior_row r48 (by decide)) (all_cons (prior_row r63 (by decide)) (all_cons (prior_row r111 (by decide)) (all_cons (prior_row r224 (by decide)) all_nil))))
    (all_cons (earlier_row r168 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r288 : A111273 288 = 204 :=
  certify (by decide) (by decide) [119, 135, 152, 255, 272] []
    (all_cons (prior_row r119 (by decide)) (all_cons (prior_row r135 (by decide)) (all_cons (prior_row r152 (by decide)) (all_cons (prior_row r255 (by decide)) (all_cons (prior_row r272 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r289 : A111273 289 = 289 :=
  certify (by decide) (by decide) [288] []
    (all_cons (prior_row r288 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r492 : A111273 492 = 493 :=
  certify (by decide) (by decide) [203, 289] []
    (all_cons (prior_row r203 (by decide)) (all_cons (prior_row r289 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r493 : A111273 493 = 551 :=
  certify (by decide) (by decide) [57] [493]
    (all_cons (prior_row r57 (by decide)) all_nil)
    (all_cons (earlier_row r492 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r550 : A111273 550 = 725 :=
  certify (by decide) (by decide) [174] [551]
    (all_cons (prior_row r174 (by decide)) all_nil)
    (all_cons (earlier_row r493 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r725 : A111273 725 = 825 :=
  certify (by decide) (by decide) [99, 275, 374, 450, 549] [725]
    (all_cons (prior_row r99 (by decide)) (all_cons (prior_row r275 (by decide)) (all_cons (prior_row r374 (by decide)) (all_cons (prior_row r450 (by decide)) (all_cons (prior_row r549 (by decide)) all_nil)))))
    (all_cons (earlier_row r550 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r869 : A111273 869 = 957 :=
  certify (by decide) (by decide) [87, 231, 318, 638, 725] [869]
    (all_cons (prior_row r87 (by decide)) (all_cons (prior_row r231 (by decide)) (all_cons (prior_row r318 (by decide)) (all_cons (prior_row r638 (by decide)) (all_cons (prior_row r725 (by decide)) all_nil)))))
    (all_cons (earlier_row r473 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r106 : A111273 106 = 107 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r107 : A111273 107 = 214 :=
  certify (by decide) (by decide) [] [54, 107]
    all_nil
    (all_cons (earlier_row r80 (by decide) (by decide)) (all_cons (earlier_row r106 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r320 : A111273 320 = 240 :=
  certify (by decide) (by decide) [95, 159, 224, 255] [214]
    (all_cons (prior_row r95 (by decide)) (all_cons (prior_row r159 (by decide)) (all_cons (prior_row r224 (by decide)) (all_cons (prior_row r255 (by decide)) all_nil))))
    (all_cons (earlier_row r107 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r478 : A111273 478 = 479 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r479 : A111273 479 = 958 :=
  certify (by decide) (by decide) [] [240, 479]
    all_nil
    (all_cons (earlier_row r320 (by decide) (by decide)) (all_cons (earlier_row r478 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r957 : A111273 957 = 1437 :=
  certify (by decide) (by decide) [479] [957]
    (all_cons (prior_row r479 (by decide)) all_nil)
    (all_cons (earlier_row r869 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r351 : A111273 351 = 176 :=
  certify (by decide) (by decide) [32, 319] []
    (all_cons (prior_row r32 (by decide)) (all_cons (prior_row r319 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r464 : A111273 464 = 248 :=
  certify (by decide) (by decide) [31] []
    (all_cons (prior_row r31 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r495 : A111273 495 = 264 :=
  certify (by decide) (by decide) [32, 143, 176, 351, 384] [248]
    (all_cons (prior_row r32 (by decide)) (all_cons (prior_row r143 (by decide)) (all_cons (prior_row r176 (by decide)) (all_cons (prior_row r351 (by decide)) (all_cons (prior_row r384 (by decide)) all_nil)))))
    (all_cons (earlier_row r464 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r328 : A111273 328 = 188 :=
  certify (by decide) (by decide) [47] []
    (all_cons (prior_row r47 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r375 : A111273 375 = 250 :=
  certify (by decide) (by decide) [124] [188]
    (all_cons (prior_row r124 (by decide)) all_nil)
    (all_cons (earlier_row r328 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r399 : A111273 399 = 200 :=
  certify (by decide) (by decide) [175, 224] []
    (all_cons (prior_row r175 (by decide)) (all_cons (prior_row r224 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r512 : A111273 512 = 288 :=
  certify (by decide) (by decide) [63] []
    (all_cons (prior_row r63 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r575 : A111273 575 = 300 :=
  certify (by decide) (by decide) [24, 200, 224, 375, 399] [288]
    (all_cons (prior_row r24 (by decide)) (all_cons (prior_row r200 (by decide)) (all_cons (prior_row r224 (by decide)) (all_cons (prior_row r375 (by decide)) (all_cons (prior_row r399 (by decide)) all_nil)))))
    (all_cons (earlier_row r512 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r639 : A111273 639 = 320 :=
  certify (by decide) (by decide) [255, 384] []
    (all_cons (prior_row r255 (by decide)) (all_cons (prior_row r384 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r719 : A111273 719 = 360 :=
  certify (by decide) (by decide) [80, 144, 224, 495, 575, 639] []
    (all_cons (prior_row r80 (by decide)) (all_cons (prior_row r144 (by decide)) (all_cons (prior_row r224 (by decide)) (all_cons (prior_row r495 (by decide)) (all_cons (prior_row r575 (by decide)) (all_cons (prior_row r639 (by decide)) all_nil))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r1437 : A111273 1437 = 2157 :=
  certify (by decide) (by decide) [719] [1437]
    (all_cons (prior_row r719 (by decide)) all_nil)
    (all_cons (earlier_row r957 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r98 : A111273 98 = 99 :=
  certify (by decide) (by decide) [44, 54] []
    (all_cons (prior_row r44 (by decide)) (all_cons (prior_row r54 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r146 : A111273 146 = 147 :=
  certify (by decide) (by decide) [48, 98] []
    (all_cons (prior_row r48 (by decide)) (all_cons (prior_row r98 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r218 : A111273 218 = 219 :=
  certify (by decide) (by decide) [72, 146] []
    (all_cons (prior_row r72 (by decide)) (all_cons (prior_row r146 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r108 : A111273 108 = 109 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r327 : A111273 327 = 164 :=
  certify (by decide) (by decide) [40, 287] []
    (all_cons (prior_row r40 (by decide)) (all_cons (prior_row r287 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r435 : A111273 435 = 218 :=
  certify (by decide) (by decide) [108, 327] []
    (all_cons (prior_row r108 (by decide)) (all_cons (prior_row r327 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r260 : A111273 260 = 234 :=
  certify (by decide) (by decide) [116, 143, 207] [174]
    (all_cons (prior_row r116 (by decide)) (all_cons (prior_row r143 (by decide)) (all_cons (prior_row r207 (by decide)) all_nil)))
    (all_cons (earlier_row r203 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r96 : A111273 96 = 97 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r90 : A111273 90 = 117 :=
  certify (by decide) (by decide) [26] [91, 105]
    (all_cons (prior_row r26 (by decide)) all_nil)
    (all_cons (earlier_row r13 (by decide) (by decide)) (all_cons (earlier_row r69 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r86 : A111273 86 = 129 :=
  certify (by decide) (by decide) [42] [87]
    (all_cons (prior_row r42 (by decide)) all_nil)
    (all_cons (earlier_row r29 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r129 : A111273 129 = 195 :=
  certify (by decide) (by decide) [39, 65, 90, 104] [129]
    (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r65 (by decide)) (all_cons (prior_row r90 (by decide)) (all_cons (prior_row r104 (by decide)) all_nil))))
    (all_cons (earlier_row r86 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r194 : A111273 194 = 291 :=
  certify (by decide) (by decide) [96] [195]
    (all_cons (prior_row r96 (by decide)) all_nil)
    (all_cons (earlier_row r129 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r290 : A111273 290 = 435 :=
  certify (by decide) (by decide) [29, 144, 174, 260] [291]
    (all_cons (prior_row r29 (by decide)) (all_cons (prior_row r144 (by decide)) (all_cons (prior_row r174 (by decide)) (all_cons (prior_row r260 (by decide)) all_nil))))
    (all_cons (earlier_row r194 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r579 : A111273 579 = 290 :=
  certify (by decide) (by decide) [115, 144, 260, 319, 435, 464] []
    (all_cons (prior_row r115 (by decide)) (all_cons (prior_row r144 (by decide)) (all_cons (prior_row r260 (by decide)) (all_cons (prior_row r319 (by decide)) (all_cons (prior_row r435 (by decide)) (all_cons (prior_row r464 (by decide)) all_nil))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r192 : A111273 192 = 193 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r128 : A111273 128 = 96 :=
  certify (by decide) (by decide) [63] [86]
    (all_cons (prior_row r63 (by decide)) all_nil)
    (all_cons (earlier_row r43 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r171 : A111273 171 = 258 :=
  certify (by decide) (by decide) [128] [86, 114, 171]
    (all_cons (prior_row r128 (by decide)) all_nil)
    (all_cons (earlier_row r43 (by decide) (by decide)) (all_cons (earlier_row r132 (by decide) (by decide)) (all_cons (earlier_row r170 (by decide) (by decide)) all_nil)))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r215 : A111273 215 = 108 :=
  certify (by decide) (by decide) [80, 135] []
    (all_cons (prior_row r80 (by decide)) (all_cons (prior_row r135 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r386 : A111273 386 = 387 :=
  certify (by decide) (by decide) [171, 215] []
    (all_cons (prior_row r171 (by decide)) (all_cons (prior_row r215 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r578 : A111273 578 = 579 :=
  certify (by decide) (by decide) [192, 386] []
    (all_cons (prior_row r192 (by decide)) (all_cons (prior_row r386 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r155 : A111273 155 = 130 :=
  certify (by decide) (by decide) [39, 64, 104] [78]
    (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r64 (by decide)) (all_cons (prior_row r104 (by decide)) all_nil)))
    (all_cons (earlier_row r116 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r248 : A111273 248 = 166 :=
  certify (by decide) (by decide) [83] []
    (all_cons (prior_row r83 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r371 : A111273 371 = 186 :=
  certify (by decide) (by decide) [92, 123, 155, 216, 248, 279] []
    (all_cons (prior_row r92 (by decide)) (all_cons (prior_row r123 (by decide)) (all_cons (prior_row r155 (by decide)) (all_cons (prior_row r216 (by decide)) (all_cons (prior_row r248 (by decide)) (all_cons (prior_row r279 (by decide)) all_nil))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r588 : A111273 588 = 434 :=
  certify (by decide) (by decide) [216, 279, 371, 496] []
    (all_cons (prior_row r216 (by decide)) (all_cons (prior_row r279 (by decide)) (all_cons (prior_row r371 (by decide)) (all_cons (prior_row r496 (by decide)) all_nil))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r867 : A111273 867 = 578 :=
  certify (by decide) (by decide) [288] [434]
    (all_cons (prior_row r288 (by decide)) all_nil)
    (all_cons (earlier_row r588 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r866 : A111273 866 = 867 :=
  certify (by decide) (by decide) [288, 578] []
    (all_cons (prior_row r288 (by decide)) (all_cons (prior_row r578 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r432 : A111273 432 = 433 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r298 : A111273 298 = 299 :=
  certify (by decide) (by decide) [91, 207] []
    (all_cons (prior_row r91 (by decide)) (all_cons (prior_row r207 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r299 : A111273 299 = 325 :=
  certify (by decide) (by decide) [25] [150, 230, 299]
    (all_cons (prior_row r25 (by decide)) all_nil)
    (all_cons (earlier_row r200 (by decide) (by decide)) (all_cons (earlier_row r275 (by decide) (by decide)) (all_cons (earlier_row r298 (by decide) (by decide)) all_nil)))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r324 : A111273 324 = 270 :=
  certify (by decide) (by decide) [80, 135, 215] [234]
    (all_cons (prior_row r80 (by decide)) (all_cons (prior_row r135 (by decide)) (all_cons (prior_row r215 (by decide)) all_nil)))
    (all_cons (earlier_row r260 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r415 : A111273 415 = 208 :=
  certify (by decide) (by decide) [64, 351] []
    (all_cons (prior_row r64 (by decide)) (all_cons (prior_row r351 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r100 : A111273 100 = 101 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r208 : A111273 208 = 152 :=
  certify (by decide) (by decide) [95] []
    (all_cons (prior_row r95 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r303 : A111273 303 = 202 :=
  certify (by decide) (by decide) [100] [152]
    (all_cons (prior_row r100 (by decide)) all_nil)
    (all_cons (earlier_row r208 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r360 : A111273 360 = 228 :=
  certify (by decide) (by decide) [56, 95, 152, 303] [190]
    (all_cons (prior_row r56 (by decide)) (all_cons (prior_row r95 (by decide)) (all_cons (prior_row r152 (by decide)) (all_cons (prior_row r303 (by decide)) all_nil))))
    (all_cons (earlier_row r284 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r455 : A111273 455 = 260 :=
  certify (by decide) (by decide) [39, 64, 104, 415] [228]
    (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r64 (by decide)) (all_cons (prior_row r104 (by decide)) (all_cons (prior_row r415 (by decide)) all_nil))))
    (all_cons (earlier_row r360 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r480 : A111273 480 = 296 :=
  certify (by decide) (by decide) [111] [260]
    (all_cons (prior_row r111 (by decide)) all_nil)
    (all_cons (earlier_row r455 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r172 : A111273 172 = 173 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r519 : A111273 519 = 346 :=
  certify (by decide) (by decide) [172] [260]
    (all_cons (prior_row r172 (by decide)) all_nil)
    (all_cons (earlier_row r455 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r584 : A111273 584 = 390 :=
  certify (by decide) (by decide) [39, 104, 155, 195, 260, 299, 324, 455, 480, 519] []
    (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r104 (by decide)) (all_cons (prior_row r155 (by decide)) (all_cons (prior_row r195 (by decide)) (all_cons (prior_row r260 (by decide)) (all_cons (prior_row r299 (by decide)) (all_cons (prior_row r324 (by decide)) (all_cons (prior_row r455 (by decide)) (all_cons (prior_row r480 (by decide)) (all_cons (prior_row r519 (by decide)) all_nil))))))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r624 : A111273 624 = 500 :=
  certify (by decide) (by decide) [375] [390]
    (all_cons (prior_row r375 (by decide)) all_nil)
    (all_cons (earlier_row r584 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r127 : A111273 127 = 64 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r380 : A111273 380 = 254 :=
  certify (by decide) (by decide) [127] []
    (all_cons (prior_row r127 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r507 : A111273 507 = 338 :=
  certify (by decide) (by decide) [168] [254]
    (all_cons (prior_row r168 (by decide)) all_nil)
    (all_cons (earlier_row r380 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r675 : A111273 675 = 450 :=
  certify (by decide) (by decide) [99, 224, 324, 575] [338, 390]
    (all_cons (prior_row r99 (by decide)) (all_cons (prior_row r224 (by decide)) (all_cons (prior_row r324 (by decide)) (all_cons (prior_row r575 (by decide)) all_nil))))
    (all_cons (earlier_row r507 (by decide) (by decide)) (all_cons (earlier_row r584 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r103 : A111273 103 = 52 :=
  certify (by decide) (by decide) [39, 64] []
    (all_cons (prior_row r39 (by decide)) (all_cons (prior_row r64 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r308 : A111273 308 = 206 :=
  certify (by decide) (by decide) [103] []
    (all_cons (prior_row r103 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r259 : A111273 259 = 182 :=
  certify (by decide) (by decide) [91, 104, 168, 195] [130]
    (all_cons (prior_row r91 (by decide)) (all_cons (prior_row r104 (by decide)) (all_cons (prior_row r168 (by decide)) (all_cons (prior_row r195 (by decide)) all_nil))))
    (all_cons (earlier_row r155 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r363 : A111273 363 = 242 :=
  certify (by decide) (by decide) [120] [182]
    (all_cons (prior_row r120 (by decide)) all_nil)
    (all_cons (earlier_row r259 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r343 : A111273 343 = 172 :=
  certify (by decide) (by decide) [128, 215] []
    (all_cons (prior_row r128 (by decide)) (all_cons (prior_row r215 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r391 : A111273 391 = 196 :=
  certify (by decide) (by decide) [48, 343] []
    (all_cons (prior_row r48 (by decide)) (all_cons (prior_row r343 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r483 : A111273 483 = 322 :=
  certify (by decide) (by decide) [91, 160, 252, 391] [242]
    (all_cons (prior_row r91 (by decide)) (all_cons (prior_row r160 (by decide)) (all_cons (prior_row r252 (by decide)) (all_cons (prior_row r391 (by decide)) all_nil))))
    (all_cons (earlier_row r363 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r188 : A111273 188 = 126 :=
  certify (by decide) (by decide) [27, 35, 63] []
    (all_cons (prior_row r27 (by decide)) (all_cons (prior_row r35 (by decide)) (all_cons (prior_row r63 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r130 : A111273 130 = 131 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r131 : A111273 131 = 262 :=
  certify (by decide) (by decide) [] [66, 131]
    all_nil
    (all_cons (earlier_row r99 (by decide) (by decide)) (all_cons (earlier_row r130 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r392 : A111273 392 = 294 :=
  certify (by decide) (by decide) [48, 147, 195] [262]
    (all_cons (prior_row r48 (by decide)) (all_cons (prior_row r147 (by decide)) (all_cons (prior_row r195 (by decide)) all_nil)))
    (all_cons (earlier_row r131 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r539 : A111273 539 = 378 :=
  certify (by decide) (by decide) [27, 188, 216] [270, 294, 330]
    (all_cons (prior_row r27 (by decide)) (all_cons (prior_row r188 (by decide)) (all_cons (prior_row r216 (by decide)) all_nil)))
    (all_cons (earlier_row r324 (by decide) (by decide)) (all_cons (earlier_row r392 (by decide) (by decide)) (all_cons (earlier_row r395 (by decide) (by decide)) all_nil)))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r560 : A111273 560 = 308 :=
  certify (by decide) (by decide) [55, 175, 231, 384, 440] []
    (all_cons (prior_row r55 (by decide)) (all_cons (prior_row r175 (by decide)) (all_cons (prior_row r231 (by decide)) (all_cons (prior_row r384 (by decide)) (all_cons (prior_row r440 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r204 : A111273 204 = 170 :=
  certify (by decide) (by decide) [84, 119, 135] []
    (all_cons (prior_row r84 (by decide)) (all_cons (prior_row r119 (by decide)) (all_cons (prior_row r135 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r615 : A111273 615 = 410 :=
  certify (by decide) (by decide) [40, 164, 204] [308, 330]
    (all_cons (prior_row r40 (by decide)) (all_cons (prior_row r164 (by decide)) (all_cons (prior_row r204 (by decide)) all_nil)))
    (all_cons (earlier_row r560 (by decide) (by decide)) (all_cons (earlier_row r395 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r447 : A111273 447 = 224 :=
  certify (by decide) (by decide) [63, 384] []
    (all_cons (prior_row r63 (by decide)) (all_cons (prior_row r384 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r608 : A111273 608 = 336 :=
  certify (by decide) (by decide) [63, 224, 287, 384, 447] []
    (all_cons (prior_row r63 (by decide)) (all_cons (prior_row r224 (by decide)) (all_cons (prior_row r287 (by decide)) (all_cons (prior_row r384 (by decide)) (all_cons (prior_row r447 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r671 : A111273 671 = 462 :=
  certify (by decide) (by decide) [132, 231, 252, 308, 363, 384, 440, 483, 539, 560, 615] [336, 366]
    (all_cons (prior_row r132 (by decide)) (all_cons (prior_row r231 (by decide)) (all_cons (prior_row r252 (by decide)) (all_cons (prior_row r308 (by decide)) (all_cons (prior_row r363 (by decide)) (all_cons (prior_row r384 (by decide)) (all_cons (prior_row r440 (by decide)) (all_cons (prior_row r483 (by decide)) (all_cons (prior_row r539 (by decide)) (all_cons (prior_row r560 (by decide)) (all_cons (prior_row r615 (by decide)) all_nil)))))))))))
    (all_cons (earlier_row r608 (by decide) (by decide)) (all_cons (earlier_row r488 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r975 : A111273 975 = 488 :=
  certify (by decide) (by decide) [304, 671] []
    (all_cons (prior_row r304 (by decide)) (all_cons (prior_row r671 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r824 : A111273 824 = 550 :=
  certify (by decide) (by decide) [99, 175, 275] []
    (all_cons (prior_row r99 (by decide)) (all_cons (prior_row r175 (by decide)) (all_cons (prior_row r275 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r728 : A111273 728 = 468 :=
  certify (by decide) (by decide) [143, 207, 351, 584] [378]
    (all_cons (prior_row r143 (by decide)) (all_cons (prior_row r207 (by decide)) (all_cons (prior_row r351 (by decide)) (all_cons (prior_row r584 (by decide)) all_nil))))
    (all_cons (earlier_row r539 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r792 : A111273 792 = 572 :=
  certify (by decide) (by decide) [143, 208, 351] [468]
    (all_cons (prior_row r143 (by decide)) (all_cons (prior_row r208 (by decide)) (all_cons (prior_row r351 (by decide)) all_nil)))
    (all_cons (earlier_row r728 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r1000 : A111273 1000 = 650 :=
  certify (by decide) (by decide) [299, 324, 624, 675, 975] [550, 572]
    (all_cons (prior_row r299 (by decide)) (all_cons (prior_row r324 (by decide)) (all_cons (prior_row r624 (by decide)) (all_cons (prior_row r675 (by decide)) (all_cons (prior_row r975 (by decide)) all_nil)))))
    (all_cons (earlier_row r824 (by decide) (by decide)) (all_cons (earlier_row r792 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r1299 : A111273 1299 = 866 :=
  certify (by decide) (by decide) [432] [650]
    (all_cons (prior_row r432 (by decide)) all_nil)
    (all_cons (earlier_row r1000 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r1298 : A111273 1298 = 1299 :=
  certify (by decide) (by decide) [432, 866] []
    (all_cons (prior_row r432 (by decide)) (all_cons (prior_row r866 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r472 : A111273 472 = 649 :=
  certify (by decide) (by decide) [176] [473]
    (all_cons (prior_row r176 (by decide)) all_nil)
    (all_cons (earlier_row r429 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r78 : A111273 78 = 79 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r79 : A111273 79 = 158 :=
  certify (by decide) (by decide) [] [40, 79]
    all_nil
    (all_cons (earlier_row r64 (by decide) (by decide)) (all_cons (earlier_row r78 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r52 : A111273 52 = 53 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r53 : A111273 53 = 159 :=
  certify (by decide) (by decide) [] [53]
    all_nil
    (all_cons (earlier_row r52 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r158 : A111273 158 = 237 :=
  certify (by decide) (by decide) [78] [159]
    (all_cons (prior_row r78 (by decide)) all_nil)
    (all_cons (earlier_row r53 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r236 : A111273 236 = 354 :=
  certify (by decide) (by decide) [59, 176] [158, 237]
    (all_cons (prior_row r59 (by decide)) (all_cons (prior_row r176 (by decide)) all_nil))
    (all_cons (earlier_row r79 (by decide) (by decide)) (all_cons (earlier_row r158 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r648 : A111273 648 = 396 :=
  certify (by decide) (by decide) [143, 296, 351, 440, 495] [354]
    (all_cons (prior_row r143 (by decide)) (all_cons (prior_row r296 (by decide)) (all_cons (prior_row r351 (by decide)) (all_cons (prior_row r440 (by decide)) (all_cons (prior_row r495 (by decide)) all_nil)))))
    (all_cons (earlier_row r236 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r486 : A111273 486 = 487 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r487 : A111273 487 = 974 :=
  certify (by decide) (by decide) [] [244, 487]
    all_nil
    (all_cons (earlier_row r304 (by decide) (by decide)) (all_cons (earlier_row r486 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r1947 : A111273 1947 = 1298 :=
  certify (by decide) (by decide) [176, 472, 648] [974]
    (all_cons (prior_row r176 (by decide)) (all_cons (prior_row r472 (by decide)) (all_cons (prior_row r648 (by decide)) all_nil)))
    (all_cons (earlier_row r487 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r34 : A111273 34 = 35 :=
  certify (by decide) (by decide) [14, 20] []
    (all_cons (prior_row r14 (by decide)) (all_cons (prior_row r20 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r118 : A111273 118 = 119 :=
  certify (by decide) (by decide) [34, 84] []
    (all_cons (prior_row r34 (by decide)) (all_cons (prior_row r84 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r94 : A111273 94 = 95 :=
  certify (by decide) (by decide) [19, 75] []
    (all_cons (prior_row r19 (by decide)) (all_cons (prior_row r75 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r234 : A111273 234 = 235 :=
  certify (by decide) (by decide) [94, 140] []
    (all_cons (prior_row r94 (by decide)) (all_cons (prior_row r140 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r235 : A111273 235 = 295 :=
  certify (by decide) (by decide) [59] [118, 235]
    (all_cons (prior_row r59 (by decide)) all_nil)
    (all_cons (earlier_row r59 (by decide) (by decide)) (all_cons (earlier_row r234 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r294 : A111273 294 = 413 :=
  certify (by decide) (by decide) [118] [295]
    (all_cons (prior_row r118 (by decide)) all_nil)
    (all_cons (earlier_row r235 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r117 : A111273 117 = 177 :=
  certify (by decide) (by decide) [59] [117]
    (all_cons (prior_row r59 (by decide)) all_nil)
    (all_cons (earlier_row r90 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r153 : A111273 153 = 153 :=
  certify (by decide) (by decide) [17, 135, 152] []
    (all_cons (prior_row r17 (by decide)) (all_cons (prior_row r135 (by decide)) (all_cons (prior_row r152 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r209 : A111273 209 = 209 :=
  certify (by decide) (by decide) [76, 132, 208] []
    (all_cons (prior_row r76 (by decide)) (all_cons (prior_row r132 (by decide)) (all_cons (prior_row r208 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r230 : A111273 230 = 231 :=
  certify (by decide) (by decide) [21, 77, 98, 132, 153, 209] []
    (all_cons (prior_row r21 (by decide)) (all_cons (prior_row r77 (by decide)) (all_cons (prior_row r98 (by decide)) (all_cons (prior_row r132 (by decide)) (all_cons (prior_row r153 (by decide)) (all_cons (prior_row r209 (by decide)) all_nil))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r141 : A111273 141 = 213 :=
  certify (by decide) (by decide) [71] [141]
    (all_cons (prior_row r71 (by decide)) all_nil)
    (all_cons (earlier_row r140 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r213 : A111273 213 = 321 :=
  certify (by decide) (by decide) [107] [213]
    (all_cons (prior_row r107 (by decide)) all_nil)
    (all_cons (earlier_row r141 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r321 : A111273 321 = 483 :=
  certify (by decide) (by decide) [69, 161, 230, 252] [321]
    (all_cons (prior_row r69 (by decide)) (all_cons (prior_row r161 (by decide)) (all_cons (prior_row r230 (by decide)) (all_cons (prior_row r252 (by decide)) all_nil))))
    (all_cons (earlier_row r213 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r413 : A111273 413 = 531 :=
  certify (by decide) (by decide) [117] [413, 483]
    (all_cons (prior_row r117 (by decide)) all_nil)
    (all_cons (earlier_row r294 (by decide) (by decide)) (all_cons (earlier_row r321 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r323 : A111273 323 = 306 :=
  certify (by decide) (by decide) [135, 152, 288] [162]
    (all_cons (prior_row r135 (by decide)) (all_cons (prior_row r152 (by decide)) (all_cons (prior_row r288 (by decide)) all_nil)))
    (all_cons (earlier_row r243 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r356 : A111273 356 = 238 :=
  certify (by decide) (by decide) [84, 119, 203, 272] []
    (all_cons (prior_row r84 (by decide)) (all_cons (prior_row r119 (by decide)) (all_cons (prior_row r203 (by decide)) (all_cons (prior_row r272 (by decide)) all_nil))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r475 : A111273 475 = 266 :=
  certify (by decide) (by decide) [56, 76, 132, 399, 455] [238]
    (all_cons (prior_row r56 (by decide)) (all_cons (prior_row r76 (by decide)) (all_cons (prior_row r132 (by decide)) (all_cons (prior_row r399 (by decide)) (all_cons (prior_row r455 (by decide)) all_nil)))))
    (all_cons (earlier_row r356 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r531 : A111273 531 = 342 :=
  certify (by decide) (by decide) [152, 171, 323, 360, 512] [266]
    (all_cons (prior_row r152 (by decide)) (all_cons (prior_row r171 (by decide)) (all_cons (prior_row r323 (by decide)) (all_cons (prior_row r360 (by decide)) (all_cons (prior_row r512 (by decide)) all_nil)))))
    (all_cons (earlier_row r475 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r404 : A111273 404 = 405 :=
  certify (by decide) (by decide) [80, 324] [270]
    (all_cons (prior_row r80 (by decide)) (all_cons (prior_row r324 (by decide)) all_nil))
    (all_cons (earlier_row r324 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r504 : A111273 504 = 404 :=
  certify (by decide) (by decide) [303] []
    (all_cons (prior_row r303 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r707 : A111273 707 = 606 :=
  certify (by decide) (by decide) [303, 404, 504] [354]
    (all_cons (prior_row r303 (by decide)) (all_cons (prior_row r404 (by decide)) (all_cons (prior_row r504 (by decide)) all_nil)))
    (all_cons (earlier_row r236 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r70 : A111273 70 = 71 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r354 : A111273 354 = 355 :=
  certify (by decide) (by decide) [70, 284] []
    (all_cons (prior_row r70 (by decide)) (all_cons (prior_row r284 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r105 : A111273 105 = 265 :=
  certify (by decide) (by decide) [] [105, 159]
    all_nil
    (all_cons (earlier_row r69 (by decide) (by decide)) (all_cons (earlier_row r53 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r530 : A111273 530 = 795 :=
  certify (by decide) (by decide) [105, 159, 264] [531]
    (all_cons (prior_row r105 (by decide)) (all_cons (prior_row r159 (by decide)) (all_cons (prior_row r264 (by decide)) all_nil)))
    (all_cons (earlier_row r413 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r196 : A111273 196 = 197 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r197 : A111273 197 = 591 :=
  certify (by decide) (by decide) [] [197]
    all_nil
    (all_cons (earlier_row r196 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r590 : A111273 590 = 885 :=
  certify (by decide) (by decide) [59, 294, 354, 530] [591]
    (all_cons (prior_row r59 (by decide)) (all_cons (prior_row r294 (by decide)) (all_cons (prior_row r354 (by decide)) (all_cons (prior_row r530 (by decide)) all_nil))))
    (all_cons (earlier_row r197 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r329 : A111273 329 = 329 :=
  certify (by decide) (by decide) [140, 188, 328] []
    (all_cons (prior_row r140 (by decide)) (all_cons (prior_row r188 (by decide)) (all_cons (prior_row r328 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r350 : A111273 350 = 351 :=
  certify (by decide) (by decide) [26, 324] []
    (all_cons (prior_row r26 (by decide)) (all_cons (prior_row r324 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r145 : A111273 145 = 365 :=
  certify (by decide) (by decide) [] [145]
    all_nil
    (all_cons (earlier_row r115 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r364 : A111273 364 = 455 :=
  certify (by decide) (by decide) [90, 104, 195, 259, 350] [365]
    (all_cons (prior_row r90 (by decide)) (all_cons (prior_row r104 (by decide)) (all_cons (prior_row r195 (by decide)) (all_cons (prior_row r259 (by decide)) (all_cons (prior_row r350 (by decide)) all_nil)))))
    (all_cons (earlier_row r145 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r510 : A111273 510 = 511 :=
  certify (by decide) (by decide) [146, 364] []
    (all_cons (prior_row r146 (by decide)) (all_cons (prior_row r364 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r594 : A111273 594 = 595 :=
  certify (by decide) (by decide) [34, 84, 119, 475, 510, 560] []
    (all_cons (prior_row r34 (by decide)) (all_cons (prior_row r84 (by decide)) (all_cons (prior_row r119 (by decide)) (all_cons (prior_row r475 (by decide)) (all_cons (prior_row r510 (by decide)) (all_cons (prior_row r560 (by decide)) all_nil))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r169 : A111273 169 = 169 :=
  certify (by decide) (by decide) [168] []
    (all_cons (prior_row r168 (by decide)) all_nil)
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r220 : A111273 220 = 221 :=
  certify (by decide) (by decide) [51, 169] [130, 170]
    (all_cons (prior_row r51 (by decide)) (all_cons (prior_row r169 (by decide)) all_nil))
    (all_cons (earlier_row r155 (by decide) (by decide)) (all_cons (earlier_row r204 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r340 : A111273 340 = 310 :=
  certify (by decide) (by decide) [124, 155, 279] []
    (all_cons (prior_row r124 (by decide)) (all_cons (prior_row r155 (by decide)) (all_cons (prior_row r279 (by decide)) all_nil)))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r494 : A111273 494 = 585 :=
  certify (by decide) (by decide) [90, 234, 260, 324, 350] [495]
    (all_cons (prior_row r90 (by decide)) (all_cons (prior_row r234 (by decide)) (all_cons (prior_row r260 (by decide)) (all_cons (prior_row r324 (by decide)) (all_cons (prior_row r350 (by decide)) all_nil)))))
    (all_cons (earlier_row r450 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r649 : A111273 649 = 715 :=
  certify (by decide) (by decide) [65, 220, 285, 429, 494] [649]
    (all_cons (prior_row r65 (by decide)) (all_cons (prior_row r220 (by decide)) (all_cons (prior_row r285 (by decide)) (all_cons (prior_row r429 (by decide)) (all_cons (prior_row r494 (by decide)) all_nil)))))
    (all_cons (earlier_row r472 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r714 : A111273 714 = 935 :=
  certify (by decide) (by decide) [220, 340, 374, 560, 594] [715]
    (all_cons (prior_row r220 (by decide)) (all_cons (prior_row r340 (by decide)) (all_cons (prior_row r374 (by decide)) (all_cons (prior_row r560 (by decide)) (all_cons (prior_row r594 (by decide)) all_nil)))))
    (all_cons (earlier_row r649 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r256 : A111273 256 = 257 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r257 : A111273 257 = 771 :=
  certify (by decide) (by decide) [] [257]
    all_nil
    (all_cons (earlier_row r256 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r770 : A111273 770 = 1155 :=
  certify (by decide) (by decide) [209, 230, 329, 384, 440, 539, 560, 594, 615, 714] [771]
    (all_cons (prior_row r209 (by decide)) (all_cons (prior_row r230 (by decide)) (all_cons (prior_row r329 (by decide)) (all_cons (prior_row r384 (by decide)) (all_cons (prior_row r440 (by decide)) (all_cons (prior_row r539 (by decide)) (all_cons (prior_row r560 (by decide)) (all_cons (prior_row r594 (by decide)) (all_cons (prior_row r615 (by decide)) (all_cons (prior_row r714 (by decide)) all_nil))))))))))
    (all_cons (earlier_row r257 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r825 : A111273 825 = 1239 :=
  certify (by decide) (by decide) [294, 413, 531, 707] [825, 885, 1155]
    (all_cons (prior_row r294 (by decide)) (all_cons (prior_row r413 (by decide)) (all_cons (prior_row r531 (by decide)) (all_cons (prior_row r707 (by decide)) all_nil))))
    (all_cons (earlier_row r725 (by decide) (by decide)) (all_cons (earlier_row r590 (by decide) (by decide)) (all_cons (earlier_row r770 (by decide) (by decide)) all_nil)))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r246 : A111273 246 = 247 :=
  certify (by decide) (by decide) [38, 208] []
    (all_cons (prior_row r38 (by decide)) (all_cons (prior_row r208 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r247 : A111273 247 = 403 :=
  certify (by decide) (by decide) [155] [124, 247]
    (all_cons (prior_row r155 (by decide)) all_nil)
    (all_cons (earlier_row r216 (by decide) (by decide)) (all_cons (earlier_row r246 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r154 : A111273 154 = 155 :=
  certify (by decide) (by decide) [30, 124] []
    (all_cons (prior_row r30 (by decide)) (all_cons (prior_row r124 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r33 : A111273 33 = 187 :=
  certify (by decide) (by decide) [] [33, 51]
    all_nil
    (all_cons (earlier_row r21 (by decide) (by decide)) (all_cons (earlier_row r17 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r186 : A111273 186 = 341 :=
  certify (by decide) (by decide) [154] [187]
    (all_cons (prior_row r154 (by decide)) all_nil)
    (all_cons (earlier_row r33 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r341 : A111273 341 = 589 :=
  certify (by decide) (by decide) [247] [341]
    (all_cons (prior_row r247 (by decide)) all_nil)
    (all_cons (earlier_row r186 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r589 : A111273 589 = 1121 :=
  certify (by decide) (by decide) [531] [589]
    (all_cons (prior_row r531 (by decide)) all_nil)
    (all_cons (earlier_row r341 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r1121 : A111273 1121 = 1947 :=
  certify (by decide) (by decide) [176, 648, 825] [1121]
    (all_cons (prior_row r176 (by decide)) (all_cons (prior_row r648 (by decide)) (all_cons (prior_row r825 (by decide)) all_nil)))
    (all_cons (earlier_row r589 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r265 : A111273 265 = 371 :=
  certify (by decide) (by decide) [105] [265]
    (all_cons (prior_row r105 (by decide)) all_nil)
    (all_cons (earlier_row r105 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r102 : A111273 102 = 103 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r414 : A111273 414 = 415 :=
  certify (by decide) (by decide) [165, 249] []
    (all_cons (prior_row r165 (by decide)) (all_cons (prior_row r249 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r368 : A111273 368 = 246 :=
  certify (by decide) (by decide) [123, 164, 204, 287, 327] []
    (all_cons (prior_row r123 (by decide)) (all_cons (prior_row r164 (by decide)) (all_cons (prior_row r204 (by decide)) (all_cons (prior_row r287 (by decide)) (all_cons (prior_row r327 (by decide)) all_nil)))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r459 : A111273 459 = 414 :=
  certify (by decide) (by decide) [207, 252, 368] [230, 270, 306]
    (all_cons (prior_row r207 (by decide)) (all_cons (prior_row r252 (by decide)) (all_cons (prior_row r368 (by decide)) all_nil)))
    (all_cons (earlier_row r275 (by decide) (by decide)) (all_cons (earlier_row r324 (by decide) (by decide)) (all_cons (earlier_row r323 (by decide) (by decide)) all_nil)))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r458 : A111273 458 = 459 :=
  certify (by decide) (by decide) [135, 323] []
    (all_cons (prior_row r135 (by decide)) (all_cons (prior_row r323 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r228 : A111273 228 = 229 :=
  certify (by decide) (by decide) [] []
    all_nil
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r335 : A111273 335 = 268 :=
  certify (by decide) (by decide) [200] [168, 210]
    (all_cons (prior_row r200 (by decide)) all_nil)
    (all_cons (earlier_row r272 (by decide) (by decide)) (all_cons (earlier_row r300 (by decide) (by decide)) all_nil))
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r559 : A111273 559 = 280 :=
  certify (by decide) (by decide) [160, 175, 224, 335, 384, 399] []
    (all_cons (prior_row r160 (by decide)) (all_cons (prior_row r175 (by decide)) (all_cons (prior_row r224 (by decide)) (all_cons (prior_row r335 (by decide)) (all_cons (prior_row r384 (by decide)) (all_cons (prior_row r399 (by decide)) all_nil))))))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r687 : A111273 687 = 344 :=
  certify (by decide) (by decide) [128, 559] []
    (all_cons (prior_row r128 (by decide)) (all_cons (prior_row r559 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r915 : A111273 915 = 458 :=
  certify (by decide) (by decide) [228, 687] []
    (all_cons (prior_row r228 (by decide)) (all_cons (prior_row r687 (by decide)) all_nil))
    all_nil
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private lemma r365 : A111273 365 = 915 :=
  certify (by decide) (by decide) [60, 305] [365]
    (all_cons (prior_row r60 (by decide)) (all_cons (prior_row r305 (by decide)) all_nil))
    (all_cons (earlier_row r145 (by decide) (by decide)) all_nil)
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window :
    A111273^[55] 350 = 10 ∧ A111273^[70] 350 = 2157 ∧
      ∀ t < 70, A111273^[t] 350 < 2157 ∧ (0 < t → A111273^[t] 350 ≠ 350) := by
  let l : List ℕ := [351,176,132,114,115,145,365,915,458,459,414,415,208,152,102,103,52,53,159,80,54,55,44,45,69,105,265,371,186,341,589,1121,1947,1298,1299,866,867,578,579,290,435,218,219,146,147,74,111,56,38,39,26,27,18,19,10,11,22,23,12,13,91,161,189,285,429,473,869,957,1437,2157]
  refine window_of_list (l := l) ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact chain_step r350 (chain_step r351 (chain_step r176 (chain_step r132 (chain_step r114 (chain_step r115 (chain_step r145 (chain_step r365 (chain_step r915 (chain_step r458 (chain_step r459 (chain_step r414 (chain_step r415 (chain_step r208 (chain_step r152 (chain_step r102 (chain_step r103 (chain_step r52 (chain_step r53 (chain_step r159 (chain_step r80 (chain_step r54 (chain_step r55 (chain_step r44 (chain_step r45 (chain_step r69 (chain_step r105 (chain_step r265 (chain_step r371 (chain_step r186 (chain_step r341 (chain_step r589 (chain_step r1121 (chain_step r1947 (chain_step r1298 (chain_step r1299 (chain_step r866 (chain_step r867 (chain_step r578 (chain_step r579 (chain_step r290 (chain_step r435 (chain_step r218 (chain_step r219 (chain_step r146 (chain_step r147 (chain_step r74 (chain_step r111 (chain_step r56 (chain_step r38 (chain_step r39 (chain_step r26 (chain_step r27 (chain_step r18 (chain_step r19 (chain_step r10 (chain_step r11 (chain_step r22 (chain_step r23 (chain_step r12 (chain_step r13 (chain_step r91 (chain_step r161 (chain_step r189 (chain_step r285 (chain_step r429 (chain_step r473 (chain_step r869 (chain_step r957 (chain_step r1437 (chain_nil 2157))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem checked_prefix :
    traj 15 = 2157 ∧ ∀ p : ℕ, 0 < p → p ≤ 70 → traj p ≠ 10 := by
  obtain ⟨mid,finish,small⟩ := window
  constructor
  · rw [orbit, ← mid, ← Function.iterate_add_apply]
    exact finish
  intro p pos le ret
  have st : 0 < 350 := by decide
  have loop : A111273^[p] 350 = 350 := by
    apply cancel_steps (t := 55) (walk_pos st _) st
    rw [← Function.iterate_add_apply, add_comm 55 p, Function.iterate_add_apply,mid,
      ← orbit,ret]
  rcases le.eq_or_lt with he|lt
  · rw [he,finish] at loop
    exact (by decide : (2157 : ℕ) ≠ 350) loop
  · exact (small p lt).2 pos loop


lemma drop {M : ℕ} (pos : 0 < M) (lt : A111273 M < M) :
    Even (A111273 M) ∧ (M%4 = 0 ∨ M%4 = 3) := by
  have even : Even (A111273 M) := by
    rcases Nat.even_or_odd (A111273 M) with h|h
    · exact h
    · exact (not_le.mpr lt ((deadlines M pos).2 h)).elim
  have four : 4 ∣ M*(M+1) := by
    apply dvd_trans _ (twice (greedy pos).1.1)
    exact Nat.mul_dvd_mul_left 2 (even_iff_two_dvd.mp even)
  have md := Nat.mod_eq_zero_of_dvd four
  rw [Nat.mul_mod, Nat.add_mod M 1 4] at md
  have h : M%4 = 0 ∨ M%4 = 1 ∨ M%4 = 2 ∨ M%4 = 3 := by omega
  rcases h with e|e|e|e
  · exact ⟨even,Or.inl e⟩
  · rw [e] at md;contradiction
  · rw [e] at md;contradiction
  · exact ⟨even,Or.inr e⟩

lemma interior {M d : ℕ} (big : 2 < M) (lt : d < M) (gap : M+1 < 2*d)
    (div : d ∣ M*(M+1)/2) : ¬ M.Prime ∧ ¬ (M+1).Prime := by
  have ban (p q : ℕ) (hp : M ≤ p) (hq : q ≤ M+1) (pos : 0 < q)
      (prod : 2*d ∣ p*q) (pr : p.Prime) : False := by
    have co : Nat.Coprime p (2*d) := pr.coprime_iff_not_dvd.mpr (by
      intro h
      rcases pr.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
      · have := Nat.le_of_dvd (by omega : 0 < d) h;omega)
    have small := Nat.le_of_dvd pos (co.symm.dvd_of_dvd_mul_left prod)
    omega
  exact ⟨ban M (M+1) le_rfl le_rfl (by omega) (twice div),
    ban (M+1) M (by omega) (by omega) (by omega) (by rw [mul_comm (M+1) M];exact twice div)⟩

lemma band {M d : ℕ} (large : 0 < M) (div : d ∣ M*(M+1)/2)
    (fresh : d ∉ termsList (M-1)) (le : 2*d ≤ M+1) : A111273 M = d := by
  have h : A111273 M ≤ d := (greedy large).2 ⟨div,fresh⟩
  have := (deadlines M large).1
  omega

lemma cycle_window
    (pre : A111273^[55] 350 = 10 ∧ A111273^[70] 350 = 2157 ∧
      ∀ t < 70, A111273^[t] 350 < 2157 ∧ (0 < t → A111273^[t] 350 ≠ 350))
    {p : ℕ} (hp : 0 < p) (back : traj p = 10) :
    ∃ M d L j : ℕ, 2157 ≤ M ∧ d < M ∧ A111273 M = d ∧
      55 ≤ j ∧ j+15 ≤ L ∧ L < M ∧
      (∀ t < L, 0 < A111273^[t] d ∧ A111273^[t] d < M) ∧
      A111273^[j] d = 10 ∧ A111273^[L] d = M := by
  have st : 0 < 350 := by decide
  have loop : A111273^[p] 350 = 350 := by
    apply cancel_steps (t := 55) (walk_pos st _) st
    rw [← Function.iterate_add_apply, add_comm 55 p, Function.iterate_add_apply,pre.1,
      ← orbit,back]
  obtain ⟨q,hq,ret,inj⟩ := first_return st hp loop
  have long : 70 < q := by
    rcases lt_trichotomy q 70 with h|h|h
    · exact ((pre.2.2 q h).2 hq ret).elim
    · rw [h, pre.2.1] at ret; exact ((by decide : (2157 : ℕ) ≠ 350) ret).elim
    · exact h
  let f := fun i : ℕ => A111273^[i] 350
  have nonempty : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr hq⟩
  obtain ⟨k,hk,top⟩ := Finset.exists_max_image (Finset.range q) f nonempty
  have hi : k < q := Finset.mem_range.mp hk
  let M := f k
  have big : 2157 ≤ M := by
    rw [← pre.2.1]
    exact top 70 (Finset.mem_range.mpr long)
  have late : 70 ≤ k := by
    by_contra! h
    exact (not_lt.mpr big) (pre.2.2 k h).1
  have small (t : ℕ) (ht : t < q) (ne : t ≠ k) : f t < M := by
    refine lt_of_le_of_ne (top _ (Finset.mem_range.mpr ht)) ?_
    exact fun eq => ne (inj ht hi eq)
  have count : q ≤ M := by
    have card := Finset.card_le_card_of_injOn (s := Finset.range q)
      (t := Finset.Icc 1 M) f (fun t ht => Finset.mem_Icc.mpr
        ⟨walk_pos st t, top t ht⟩)
      (fun i hi' j hj' e => inj (Finset.mem_range.mp hi') (Finset.mem_range.mp hj') e)
    simpa [Nat.card_Icc] using card
  let d := A111273 M
  have shift (t : ℕ) : A111273^[t] d = f (t+(k+1)) := by
    unfold f
    rw [Function.iterate_add_apply,Function.iterate_succ_apply' A111273 k]
  have wrap (t : ℕ) (ht : q ≤ t) : f t = f (t-q) := by
    have e : (t-q)+q=t := by omega
    unfold f
    exact (congrArg (fun i => A111273^[i] 350) e.symm).trans (by
      rw [Function.iterate_add_apply,ret])
  have stay (t : ℕ) (ht : t < q-1) : 0 < A111273^[t] d ∧ A111273^[t] d < M := by
    rw [shift]
    refine ⟨walk_pos st _,?_⟩
    by_cases h : t+(k+1)<q
    · exact small _ h (by omega)
    · rw [wrap _ (by omega)]
      exact small _ (by omega) (by omega)
  refine ⟨M,d,q-1,q-(k+1)+55,big,(stay 0 (by omega)).2,rfl,
    by omega,by omega,by omega,stay,?_,?_⟩
  · rw [shift,wrap _ (by omega),show q-(k+1)+55+(k+1)-q = 55 by omega]
    exact pre.1
  · rw [shift,wrap _ (by omega),show q-1+(k+1)-q = k by omega]

lemma closes (target : OMA.R_oeis_a113702_R1.H2) {d j L M : ℕ}
    (through : A111273^[j] d = 10) (last' : A111273^[L] d = M)
    (eq : A111273 M = d) : False := by
  have cycle : A111273^[L+1] d = d := by
    rw [Function.iterate_succ_apply',last',eq]
  apply all_periods target (show 0 < L+1 by omega)
  rw [← through, ← Function.iterate_add_apply, add_comm (L+1) j, Function.iterate_add_apply,cycle]

theorem necessary (target : OMA.R_oeis_a113702_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro M d L j big edge _ _ _ _ _ through last'
    by_contra missing
    have div : d ∣ M*(M+1)/2 := by
      rw [← edge, ← mul_assoc, mul_comm M 2, mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact dvd_mul_left _ _
    exact closes target through last' (band (by omega) div missing edge.le)
  · intro M d L j big _ _ _ lt _ _ div _ _ _ _ _ _ through last' missing
    have pos : 0 < M := by omega
    have g := greedy pos
    have ne := fun eq => closes target through last' eq
    have less : A111273 M < d := lt_of_le_of_ne (g.2 ⟨div,missing⟩) ne
    have hi := (deadlines _ pos).1
    refine ⟨A111273 M,hi,less,(drop pos (less.trans lt)).1,g.1.1,g.1.2,?_⟩
    rcases (show M+1 ≤ 2*A111273 M by omega).eq_or_lt with he|gap
    · exact Or.inl he
    · exact Or.inr ((spread _ _ (less.trans lt) g.1.1).2 gap)

theorem main : H1 → H2 → OMA.R_oeis_a113702_R1.H2 := by
  intro boundary inside p hp ret
  obtain ⟨M,d,L,j,big,lt,eq,lo,hi,len,path,through,last'⟩ :=
    cycle_window window (by omega : 0 < p) ret
  have pos : 0 < M := by omega
  have gm := greedy pos
  have edge := (deadlines _ pos).1
  obtain ⟨even,res⟩ := drop pos (by rw [eq];exact lt)
  rw [eq] at edge even
  have div := gm.1.1
  have missing := gm.1.2
  rw [eq] at div missing
  rcases (show M+1 ≤ 2*d by omega).eq_or_lt with e|gap
  · exact missing (boundary M d L j big e.symm even lo hi len path through last')
  · obtain ⟨c,c'⟩ := interior (by omega) lt gap div
    obtain ⟨a,b⟩ := spread M d lt div
    obtain ⟨e,_,le,_,he,free,_⟩ :=
      inside M d L j big res c c' lt gap even div a (b gap) lo hi len path through last' missing
    have h : A111273 M ≤ e := gm.2 ⟨he,free⟩
    omega

end OMA.R_oeis_a113702_R1_H2_R1

