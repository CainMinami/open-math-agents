import OMAStatements.S_oeis_a262945
open OMA.S_oeis_a262945
/-- Triangular numbers k(k+1)/2. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Pentagonal numbers k(3k-1)/2 (truncated subtraction, as in the statement). -/
def Z1 (k : ℕ) : ℕ := k * (3 * k - 1) / 2

lemma Z2 : Monotone tri := by
  intro a b h
  unfold tri
  gcongr

lemma Z3 : Monotone Z1 := by
  intro a b h
  unfold Z1
  gcongr

/-- Fuel-bounded bisection: a guess for the largest m with f m ≤ r. Its output is checked
afterwards, so nothing about its correctness is needed. -/
def bs (f : ℕ → ℕ) (r lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if f ((lo + hi) / 2) ≤ r then bs f r ((lo + hi) / 2) hi fuel
    else bs f r lo ((lo + hi) / 2) fuel

/-- r lies strictly between two consecutive values of f, at the guessed position. -/
def gap (f : ℕ → ℕ) (r : ℕ) : Bool :=
  let m := bs f r 0 1024 12
  decide (f m < r) && decide (r < f (m + 1))

lemma Z4 (f : ℕ → ℕ) (hf : Monotone f) (r : ℕ) (h : gap f r = true) (k : ℕ) :
    f k ≠ r := by
  simp [gap] at h
  rcases Nat.lt_or_ge (bs f r 0 1024 12) k with ht | ht
  · exact (h.2.trans_le (hf (Nat.succ_le_of_lt ht))).ne'
  · exact (lt_of_le_of_lt (hf ht) h.1).ne

def N : ℕ := 254702

/-- Every pair other than (21, 28) leaves a remainder that is neither triangular nor pentagonal. -/
def Z5 : Bool :=
  (List.range 23).all fun x => (List.range 357).all fun y =>
    !(decide (x ^ 4 + 2 * y ^ 2 ≤ N)) || (x == 21 && y == 28) ||
      (gap tri (N - x ^ 4 - 2 * y ^ 2) && gap Z1 (N - x ^ 4 - 2 * y ^ 2))

lemma Z6 : Z5 = true := by decide +kernel

lemma Z8 : {t : ℕ × ℕ | P N t.1 t.2} = {(21, 28)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk⟩
    have hle : x ^ 4 + 2 * y ^ 2 ≤ N := by
      rcases hk with hk | hk <;> omega
    have hx : x < 23 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 4
      unfold N at hle
      omega
    have hy : y < 357 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      unfold N at hle
      omega
    have hc := List.all_eq_true.mp (List.all_eq_true.mp Z6 x (List.mem_range.mpr hx)) y
      (List.mem_range.mpr hy)
    by_contra hne
    simp [hle, hne] at hc
    obtain ⟨ht,hp⟩ := hc
    rcases hk with hk | hk
    · exact Z4 tri Z2 _ ht k (by unfold tri; omega)
    · exact Z4 Z1 Z3 _ hp k (by unfold Z1; omega)
  · rintro ⟨rfl, rfl⟩
    exact ⟨342, Or.inl (by unfold N; norm_num)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262945.main) := λ h ↦
  absurd ((h N).2 (by rw [a, Z8, Set.ncard_singleton])) (by decide +kernel)
