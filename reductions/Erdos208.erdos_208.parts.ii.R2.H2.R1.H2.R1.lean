import OMAReductions.R_Erdos208_erdos_208_parts_ii_R2_H2_R1

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/208
/-
In (x,x+h], remove hits with p ≤ h and then those with cofactor
m ≤ π(h) in x+a = p²m. Each removal costs at most π(h) offsets.
The remaining points form a strictly decreasing graph over the primes.
Here π(h) denotes the prime counting function.
-/

namespace OMA.R_Erdos208_erdos_208_parts_ii_R2_H2_R1_H2_R1
open Finset
open scoped Classical

theorem separate {x h p q m n : ℕ} (hp : h < p) (hm : 0 < m)
    (lo : x < p*p*m) (hi : q*q*n ≤ x+h) (lt : p < q) : n < m := by
  by_contra! hmn
  have sq : p*p+p ≤ q*q := by nlinarith
  have guard : (p*p+p)*m ≤ q*q*n := Nat.mul_le_mul sq hmn
  rw [Nat.add_mul] at guard
  have : p ≤ p*m := Nat.le_mul_of_pos_right p hm
  omega

theorem equal_offset {x h p a b m n : ℕ} (hp : h < p*p)
    (ha : a ∈ Icc 1 h) (hb : b ∈ Icc 1 h)
    (ea : x+a = p*p*m) (eb : x+b = p*p*n) : a = b := by
  obtain ⟨_,ua⟩ := mem_Icc.mp ha
  obtain ⟨_,ub⟩ := mem_Icc.mp hb
  rcases lt_trichotomy m n with l|l|l
  · have step := Nat.mul_le_mul_left (p*p) (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at step
    omega
  · rw [l] at ea
    omega
  · have step := Nat.mul_le_mul_left (p*p) (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at step
    omega

-- The cost of the two discarded ranges, independent of divisibility.
def H1 : Prop :=
  ∀ j : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    let h := ⌊(1 + 1 / ((j : ℝ) + 1)) * (Real.pi ^ 2 / 6) *
      Real.log x / Real.log (Real.log x)⌋₊
    2 * (Nat.primeCounting h : ℝ) ≤
      (1 / (4 * ((j : ℝ) + 1))) * Real.log x / Real.log (Real.log x)

-- Only strictly decreasing families away from the two axes remain.
def H2 : Prop :=
  ∀ j : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    let h := ⌊(1 + 1 / ((j : ℝ) + 1)) * (Real.pi ^ 2 / 6) *
      Real.log x / Real.log (Real.log x)⌋₊
    ∀ (P : Finset ℕ) (m : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ h < p ∧ Nat.primeCounting h < m p ∧
        x < p*p*m p ∧ p*p*m p ≤ x+h) →
      (∀ p ∈ P, ∀ q ∈ P, p < q → m q < m p) →
      (P.card : ℝ) ≤ (1 + 1 / (4 * ((j : ℝ) + 1))) * Real.log x / Real.log (Real.log x)

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_ii_R2_H2_R1.H2 := by
  intro small pack j
  obtain ⟨X,hX⟩ := small j
  obtain ⟨Y,hY⟩ := pack j
  refine ⟨max X Y, ?_⟩
  intro x hx h Ssize
  let S := (Icc 1 h).filter fun a => ∃ p : ℕ, p.Prime ∧ h < p*p ∧ p*p ∣ x+a
  have data : ∀ a ∈ S, ∃ p m : ℕ, p.Prime ∧ h < p*p ∧
      x+a = p*p*m ∧ 0 < m ∧ x < p*p*m ∧ p*p*m ≤ x+h := by
    intro a ha
    obtain ⟨ia,p,hp,hs,m,em⟩ := mem_filter.mp ha
    obtain ⟨l,u⟩ := mem_Icc.mp ia
    refine ⟨p,m,hp,hs,em,?_,by omega,by omega⟩
    by_contra! z
    have : m = 0 := by omega
    rw [this, Nat.mul_zero] at em
    omega
  choose! p m prop using data
  have inj : Set.InjOn p (↑S : Set ℕ) := by
    intro a ha b hb hab
    apply equal_offset (n := m b) (prop a ha).2.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
      (prop a ha).2.2.1
    rw [hab]
    exact (prop b hb).2.2.1
  have reverse (a) (ha : a ∈ S) (b) (hb : b ∈ S)
      (pa : h < p a) (lt : p a < p b) : m b < m a :=
    separate pa (prop a ha).2.2.2.1 (prop a ha).2.2.2.2.1 (prop b hb).2.2.2.2.2 lt
  let A := S.filter fun a => p a ≤ h
  let T := S.filter fun a => ¬ p a ≤ h
  let B := T.filter fun a => m a ≤ Nat.primeCounting h
  let R := T.filter fun a => ¬ m a ≤ Nat.primeCounting h
  have ca : A.card ≤ Nat.primeCounting h := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn p
    · intro a ha
      obtain ⟨hs,hp⟩ := mem_filter.mp ha
      exact Nat.mem_primesLE.mpr ⟨hp,(prop a hs).1⟩
    · exact inj.mono (filter_subset _ _)
  have cb : B.card ≤ Nat.primeCounting h := by
    suffices B.card ≤ (Icc 1 (Nat.primeCounting h)).card by simpa using this
    apply card_le_card_of_injOn m
    · intro a ha
      obtain ⟨ht,hm⟩ := mem_filter.mp ha
      exact mem_Icc.mpr ⟨(prop a (mem_filter.mp ht).1).2.2.2.1, hm⟩
    · intro a ha b hb eq
      obtain ⟨sa,pa⟩ := mem_filter.mp (mem_filter.mp ha).1
      obtain ⟨sb,pb⟩ := mem_filter.mp (mem_filter.mp hb).1
      rcases lt_trichotomy (p a) (p b) with l|l|l
      · exact False.elim ((reverse a sa b sb (by omega) l).ne eq.symm)
      · exact inj sa sb l
      · exact False.elim ((reverse b sb a sa (by omega) l).ne eq)
  let P := R.image p
  have spec : ∀ q ∈ P, ∃ n : ℕ, q.Prime ∧ h < q ∧ Nat.primeCounting h < n ∧
      x < q*q*n ∧ q*q*n ≤ x+h := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    obtain ⟨ht,hm⟩ := mem_filter.mp ha
    obtain ⟨hs,hp⟩ := mem_filter.mp ht
    exact ⟨m a, (prop a hs).1, by omega, by omega, (prop a hs).2.2.2.2⟩
  choose! f hf using spec
  have decr : ∀ r ∈ P, ∀ s ∈ P, r < s → f s < f r := by
    intro r hr s hs l
    obtain ⟨_,pr,mr,lo,_⟩ := hf r hr
    exact separate pr (by omega) lo (hf s hs).2.2.2.2 l
  have big := hY x (le_of_max_le_right hx) P f hf decr
  have low := hX x (le_of_max_le_left hx)
  have total : S.card ≤ 2 * Nat.primeCounting h + P.card := by
    have c1 : A.card + T.card = S.card := card_filter_add_card_filter_not ..
    have c2 : B.card + R.card = T.card := card_filter_add_card_filter_not ..
    have sub : R ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
    have c3 : P.card = R.card := card_image_of_injOn (inj.mono sub)
    omega
  have cast : (Ssize : ℝ) ≤ 2 * (Nat.primeCounting h : ℝ) + (P.card : ℝ) := by
    change (S.card : ℝ) ≤ _
    exact_mod_cast total
  refine cast.trans ((add_le_add low big).trans ?_)
  have mid : 1 / (4 * ((j : ℝ) + 1)) + (1 + 1 / (4 * ((j : ℝ) + 1))) =
      1 + 1 / (2 * ((j : ℝ) + 1)) := by
    field_simp
    ring
  rw [← add_div, ← add_mul, mid]

end OMA.R_Erdos208_erdos_208_parts_ii_R2_H2_R1_H2_R1
