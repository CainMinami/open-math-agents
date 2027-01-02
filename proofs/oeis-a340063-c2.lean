import OMAStatements.S_oeis_a340063_c2

namespace A340063Proof
open OMA.S_oeis_a340063_c2
noncomputable section

lemma ds_pos {x : ℕ} (hx : 0 < x) : 0 < digitSum x := by
  have aux : ∀ l : List ℕ, l.sum = 0 → Nat.ofDigits 10 l = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, Nat.add_eq_zero_iff]
      intro h
      simp [Nat.ofDigits, h.1, ih h.2]
  by_contra! h
  have e := aux (Nat.digits 10 x) (Nat.eq_zero_of_le_zero h)
  rw [Nat.ofDigits_digits] at e
  omega

lemma ds_pow (n : ℕ) : digitSum (10^n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold digitSum at *
    rw [pow_succ', Nat.digits_of_two_le_of_pos (by decide) (by positivity)]
    simpa using ih

lemma available (s : State) : ∃ x, Allowed s x := by
  by_cases h : s.r = 0
  · exact ⟨s.q, by simp [Allowed, h]⟩
  let n := s.used.sup id + 11
  have hn : 10 < n := by unfold n; omega
  have ht : n < 10^n := Nat.lt_pow_self (by decide)
  refine ⟨10^n, ?_⟩
  rw [Allowed, if_neg h]
  refine ⟨by omega, ?_, ?_, by rw [ds_pow]; omega⟩
  · intro hp
    have := hp.eq_one_or_self_of_dvd 10 (dvd_pow_self 10 (by omega : n ≠ 0))
    omega
  · intro hm
    have hl : 10^n ≤ s.used.sup id := Finset.le_sup (f := id) hm
    unfold n at *
    omega

open Classical in
def pick (s : State) := Nat.find (available s)

lemma legal (s : State) : Allowed s (pick s) := by
  classical
  exact Nat.find_spec (available s)

lemma least (s : State) {x} (h : Allowed s x) : pick s ≤ x := by
  classical
  exact Nat.find_min' (available s) h

def st : ℕ → State
  | 0 => start
  | i+1 => step (st i) (pick (st i))

def a (i : ℕ) := pick (st i)

lemma rec_st (i : ℕ) : st (i+1) = step (st i) (a i) := rfl

lemma nxt (p : ℕ) : p < nextP p ∧ Nat.Prime (nextP p) :=
  Nat.find_spec (Nat.exists_infinite_primes (p+1))

lemma inv (i : ℕ) : (st i).q.Prime ∧ (st i).r ≤ (st i).q := by
  induction i with
  | zero => exact ⟨Nat.prime_two, le_rfl.trans (Nat.zero_le 2)⟩
  | succ i ih =>
    rw [rec_st, step]
    split
    · exact ⟨(nxt _).2, Nat.sub_le _ _⟩
    · exact ⟨ih.1, (Nat.sub_le _ _).trans ih.2⟩

lemma fill {i : ℕ} (h : (st i).r ≠ 0) :
    0 < a i ∧ ¬ Nat.Prime (a i) ∧ a i ∉ (st i).used ∧ digitSum (a i) ≤ (st i).r := by
  simpa only [Allowed, if_neg h, a] using legal (st i)

lemma emit {i : ℕ} (h : (st i).r = 0) : a i = (st i).q := by
  simpa only [Allowed, if_pos h, a] using legal (st i)

lemma monoQ : Monotone (fun i => (st i).q) := by
  apply monotone_nat_of_le_succ
  intro i
  change (st i).q ≤ (st (i+1)).q
  rw [rec_st, step]
  split
  · exact (nxt _).1.le
  · exact le_rfl

lemma growth (i : ℕ) : i + (st i).r ≤ 2 * (st i).q := by
  induction i with
  | zero => change 0 + 0 ≤ 2 * 2; decide
  | succ i ih =>
    rw [rec_st, step]
    split <;> dsimp
    · have := (nxt (st i).q).1
      omega
    · rename_i h
      have := ds_pos (fill h).1
      have := (inv i).2
      omega

lemma crossing (m : ℕ) (hm : 2 ≤ m) :
    ∃ i, (st i).q ≤ m ∧ m < nextP (st i).q ∧ (st i).r = 0 ∧
      (st (i+1)).r = nextP (st i).q - (st i).q := by
  classical
  have ex : ∃ j, m < (st j).q := by
    refine ⟨2*m+1, ?_⟩
    have := growth (2*m+1)
    omega
  have h := Nat.find_spec ex
  have low : ∀ k < Nat.find ex, ¬ m < (st k).q := fun _ hk => Nat.find_min ex hk
  generalize Nat.find ex = j at h low
  cases j with
  | zero => exact False.elim (hm.not_gt h)
  | succ i =>
    have hi : (st i).q ≤ m := le_of_not_gt (low i (Nat.lt_succ_self i))
    rw [rec_st, step] at h
    split at h
    · rename_i e
      exact ⟨i, hi, h, e, by rw [rec_st, step, if_pos e]⟩
    · exact False.elim (hi.not_gt h)

lemma primes (p : ℕ) (hp : p.Prime) : ∃ i, a i = p := by
  obtain ⟨i, hl, hu, he, _⟩ := crossing p hp.two_le
  refine ⟨i, (emit he).trans (le_antisymm hl ?_)⟩
  by_contra! h
  exact hu.not_ge (Nat.find_min' (Nat.exists_infinite_primes ((st i).q+1))
    (m := p) ⟨h, hp⟩)

lemma used (i x : ℕ) : x ∈ (st i).used ↔ ∃ j < i, a j = x := by
  induction i with
  | zero => simp [st, start]
  | succ i ih =>
    have eq : (st (i+1)).used = insert (a i) (st i).used := by
      rw [rec_st, step]; split <;> rfl
    rw [eq, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨j,hj,rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
      · exact Or.inl rfl
      · exact Or.inr ⟨j,lt,rfl⟩

lemma inj : Function.Injective a := by
  suffices ne : ∀ i j, i < j → a i ≠ a j by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => ne j i h e.symm)
      (le_of_not_gt fun h => ne i j h e)
  intro i j lt e
  by_cases hj : (st j).r = 0
  · rw [emit hj] at e
    by_cases hi : (st i).r = 0
    · have h : (st (i+1)).q ≤ (st j).q := monoQ lt
      rw [rec_st, step, if_pos hi] at h
      rw [emit hi] at e
      exact (nxt (st i).q).1.not_ge (h.trans e.ge)
    · exact (fill hi).2.1 (e.symm ▸ (inv j).1)
  · exact (fill hj).2.2.1 ((used j _).mpr ⟨i,lt,e⟩)

lemma large (N d : ℕ) : ∃ j, N ≤ j ∧ d < (st j).r := by
  let k := (st N).q + d + 3
  let f := k.factorial
  have hf : k ≤ f := Nat.self_le_factorial _
  have hk : (st N).q + d + 3 = k := rfl
  obtain ⟨i, hl, hu, he, hr⟩ := crossing (f+1) (by omega)
  let p := nextP (st i).q
  change f+1 < p at hu
  have far : k < p - f := by
    by_contra! h
    have hd : p-f ∣ f := Nat.dvd_factorial (by omega) h
    have hd' : p-f ∣ p := by
      simpa only [Nat.sub_add_cancel (show f ≤ p by omega)] using
        dvd_add (dvd_refl (p-f)) hd
    have := (nxt (st i).q).2.eq_one_or_self_of_dvd (p-f) hd'
    change p-f = 1 ∨ p-f = p at this
    omega
  refine ⟨i+1, ?_, ?_⟩
  · by_contra! h
    have hq : (st (i+1)).q ≤ (st N).q := monoQ h.le
    rw [rec_st, step, if_pos he] at hq
    change p ≤ (st N).q at hq
    omega
  · rw [hr]
    change d < p - (st i).q
    omega

lemma cover (m : ℕ) : ∃ N, ∀ x, 0 < x → x ≤ m → ∃ i < N, a i = x := by
  induction m with
  | zero => exact ⟨0, by intros; omega⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    have hit : ∃ i, a i = m+1 := by
      by_cases hp : Nat.Prime (m+1)
      · exact primes _ hp
      obtain ⟨j,hj,hr⟩ := large N (digitSum (m+1))
      by_cases hm : m+1 ∈ (st j).used
      · obtain ⟨i,_,hi⟩ := (used j _).mp hm
        exact ⟨i,hi⟩
      have hz : (st j).r ≠ 0 := by omega
      have hi : a j ≤ m+1 := by
        apply least
        rw [Allowed, if_neg hz]
        exact ⟨by omega, hp, hm, hr.le⟩
      refine ⟨j, hi.antisymm (le_of_not_gt fun h => ?_)⟩
      obtain ⟨i,lt,e⟩ := hN _ (fill hz).1 (by omega : a j ≤ m)
      exact (Nat.ne_of_lt (lt.trans_le hj)) (inj e)
    obtain ⟨j,hj⟩ := hit
    refine ⟨N+j+1, ?_⟩
    intro x hx h
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact ⟨j, by omega, hj⟩
    · obtain ⟨i,hi,e⟩ := hN x hx (by omega)
      exact ⟨i,by omega,e⟩

lemma same (b : ℕ → ℕ) (i : ℕ) (h : ∀ j < i, a j = b j) :
    before b i = st i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [before, rec_st, ih (fun j hj => h j (by omega)), h i (by omega)]

end
end A340063Proof

open A340063Proof OMA.S_oeis_a340063_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a340063_c2.main := by
  refine ⟨a, ⟨⟨inj, primes, ?_⟩, ?_⟩, ?_⟩
  · intro i
    rw [same a i (by intros; rfl)]
    exact legal _
  · intro b hb i h
    have ha := hb.2.2 i
    rw [same b i h] at ha
    exact least _ ha
  · ext x
    change (∃ i, a i = x) ↔ 0 < x
    constructor
    · rintro ⟨i,rfl⟩
      by_cases h : (st i).r = 0
      · rw [emit h]
        exact (inv i).1.pos
      · exact (fill h).1
    · intro hx
      obtain ⟨N,h⟩ := cover x
      obtain ⟨i,_,e⟩ := h x hx le_rfl
      exact ⟨i,e⟩
