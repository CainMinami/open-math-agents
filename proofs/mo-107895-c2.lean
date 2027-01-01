import OMAStatements.S_mo_107895_c2

namespace OMA.S_mo_107895_c2

private def M (xs : List ℕ) (j k : ℕ) :=
  (xs.map fun x => x.descFactorial j * x ^ k).sum

-- 用 x (x)ⱼ = (x)ⱼ₊₁ + j (x)ⱼ 在两个基底之间转换。
private lemma step (xs : List ℕ) (j k : ℕ) :
    M xs j (k + 1) = M xs (j + 1) k + j * M xs j k := by
  induction xs with
  | nil => simp [M]
  | cons x xs ih =>
    have e : x.descFactorial j * x ^ (k + 1) =
        x.descFactorial (j + 1) * x ^ k + j * (x.descFactorial j * x ^ k) := by
      rw [Nat.descFactorial_succ]
      by_cases h : x < j
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      · rw [pow_succ]
        calc
          _ = (x - j + j) * (x.descFactorial j * x ^ k) := by
            rw [Nat.sub_add_cancel (by omega : j ≤ x)]
            ring
          _ = _ := by ring
    simp only [M, List.map_cons, List.sum_cons] at ih ⊢
    rw [e, ih]
    ring

private lemma basis (xs : List ℕ) (n : ℕ) :
    (∀ k : ℕ, 0 < k → n ∣ (xs.map fun x => x ^ k).sum) ↔
    ∀ j : ℕ, 0 < j → n ∣ M xs j 0 := by
  have one (k : ℕ) : M xs 1 k = (xs.map fun x => x ^ (k + 1)).sum := by
    simp [M, pow_succ', Nat.descFactorial_succ]
  constructor
  · intro h j hj
    suffices ∀ k, n ∣ M xs j k from this 0
    induction j, hj using Nat.le_induction with
    | base => intro k; rw [one]; exact h _ (by omega)
    | succ j _ ih =>
      intro k
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (ih k) j)).mpr
      rw [← step]
      exact ih _
  · intro h
    have allM (k j : ℕ) (hj : 0 < j) : n ∣ M xs j k := by
      induction k generalizing j with
      | zero => exact h _ hj
      | succ k ih =>
        rw [step]
        exact dvd_add (ih _ (by omega)) (dvd_mul_of_dvd_right (ih _ hj) j)
    rintro (_ | k) hk
    · omega
    rw [← one]
    exact allM k 1 (by decide)

private lemma cancelFactor (n a b : ℕ) (hn : 0 < n) :
    n ∣ a * b ↔ n / n.gcd a ∣ b := by
  have hg := Nat.gcd_pos_of_pos_left a hn
  have h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)
  have h₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n a)
  have e : n ∣ a * b ↔ n / n.gcd a ∣ (a / n.gcd a) * b := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, h₁, h₂]
  rw [e]
  exact ⟨(Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left,
    fun h => dvd_mul_of_dvd_right h _⟩

private lemma vanish (l : List ℕ) (j : ℕ) (h : ∀ x ∈ l, x < j) :
    M l j 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    change x.descFactorial j * x ^ 0 + M l j 0 = 0
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h.1, ih h.2, zero_mul, add_zero]

private lemma digit {xs l p : List ℕ} {n j c : ℕ} (hn : 0 < n)
    (hp : xs.Perm (l ++ (List.replicate c j ++ p))) (hl : ∀ x ∈ l, x < j) :
    n ∣ M xs j 0 ↔ n / n.gcd j.factorial ∣ c + (p.map fun x => x.choose j).sum := by
  have e (q : List ℕ) : M q j 0 = j.factorial * (q.map fun x => x.choose j).sum := by
    induction q with
    | nil => simp [M]
    | cons x q ih =>
      simp only [M, List.map_cons, List.sum_cons, pow_zero, mul_one] at ih ⊢
      rw [ih, Nat.descFactorial_eq_factorial_mul_choose, mul_add]
  have eq : M xs j 0 = M l j 0 + M (List.replicate c j ++ p) j 0 := by
    unfold M
    rw [(hp.map _).sum_eq, List.map_append, List.sum_append]
  rw [eq, vanish l j hl, zero_add, e, cancelFactor _ _ _ hn]
  simp [List.sum_replicate]

private lemma splitParts (q : List ℕ) (j : ℕ)
    (hq : ∀ x ∈ q, 0 < x ∧ x ≤ j + 1) :
    ∃ (l : List ℕ) (c : ℕ), q.Perm (l ++ List.replicate c (j + 1)) ∧
      ∀ x ∈ l, 0 < x ∧ x ≤ j := by
  induction q with
  | nil => exact ⟨[], 0, .nil, by simp⟩
  | cons x q ih =>
    simp only [List.forall_mem_cons] at hq
    obtain ⟨l, c, hp, hl⟩ := ih hq.2
    by_cases hx : x = j + 1
    · subst x
      refine ⟨l, c + 1, ?_, hl⟩
      rw [List.replicate_succ]
      exact (hp.cons _).trans List.perm_middle.symm
    · exact ⟨x :: l, c, hp.cons x, List.forall_mem_cons.mpr ⟨by omega, hl⟩⟩


-- p 是已经固定的部分，余下的部件属于 [1,j]。
private lemma spec (n : ℕ) (hn : 0 < n) (xs : List ℕ) (j : ℕ) (p : List ℕ) :
    (∃ ys ∈ generate n j p, xs.Perm ys) ↔
    xs.sum = n ∧ (∀ i, 0 < i → i ≤ j → n ∣ M xs i 0) ∧
    ∃ q : List ℕ, xs.Perm (q ++ p) ∧ ∀ x ∈ q, 0 < x ∧ x ≤ j := by
  induction j generalizing p with
  | zero =>
    rw [generate]
    constructor
    · rintro ⟨ys, hy, hp⟩
      split at hy
      · rename_i hs
        obtain rfl := List.mem_singleton.mp hy
        exact ⟨hp.sum_eq.trans hs, by intros; omega, [], hp, by simp⟩
      · simp at hy
    · rintro ⟨hs, _, q, hp, hq⟩
      cases q with
      | nil =>
        change xs.Perm p at hp
        rw [if_pos (hp.sum_eq.symm.trans hs)]
        exact ⟨p, by simp, hp⟩
      | cons x q =>
        have := hq x (by simp)
        omega
  | succ j ih =>
    rw [generate]
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨ys, ⟨c, ⟨_, hc⟩, hy⟩, hperm⟩
      obtain ⟨hs, hm, l, hp, hl⟩ := (ih _).mp ⟨ys, hy, hperm⟩
      refine ⟨hs, ?_, l ++ List.replicate c (j + 1), by simpa [List.append_assoc] using hp, ?_⟩
      · intro i hi hij
        by_cases h : i = j + 1
        · subst i
          exact (digit hn hp (fun x hx => Nat.lt_succ_of_le (hl x hx).2)).mpr hc
        · exact hm i hi (by omega)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have := hl x hx
          omega
        · have := (List.mem_replicate.mp hx).2
          omega
    · rintro ⟨hs, hm, q, hq, hbound⟩
      obtain ⟨l, c, hsplit, hl⟩ := splitParts q j hbound
      have hp := hq.trans (hsplit.append_right p)
      rw [List.append_assoc] at hp
      have hc : c < n / (j + 1) + 1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le (by omega : 0 < j + 1)).mpr
        have he := hp.sum_eq
        simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at he
        omega
      have hd := (digit hn hp (fun x hx => Nat.lt_succ_of_le (hl x hx).2)).mp
        (hm _ (by omega) le_rfl)
      obtain ⟨ys, hy, hperm⟩ := (ih _).mpr
        ⟨hs, fun i hi hij => hm i hi (by omega), l, hp, hl⟩
      exact ⟨ys, ⟨c, ⟨hc, hd⟩, hy⟩, hperm⟩

end OMA.S_mo_107895_c2

open OMA.S_mo_107895_c2

theorem OMA.solution : type_of% @OMA.S_mo_107895_c2.main := by
  intro n hn xs
  rw [spec n hn, basis]
  constructor
  · rintro ⟨hpos, hs, hm⟩
    refine ⟨hs, fun i hi _ => hm i hi, xs, by simp, fun x hx => ⟨hpos x hx, ?_⟩⟩
    exact hs ▸ List.le_sum_of_mem hx
  · rintro ⟨hs, hm, q, hp, hq⟩
    rw [List.append_nil] at hp
    refine ⟨fun x hx => (hq x (hp.mem_iff.mp hx)).1, hs, ?_⟩
    intro i hi
    by_cases h : i ≤ n
    · exact hm i hi h
    · rw [vanish xs i (fun x hx => by
        have := List.le_sum_of_mem hx
        omega)]
      exact dvd_zero _
