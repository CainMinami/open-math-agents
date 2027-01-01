import OMAStatements.S_oeis_a400974_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a400974_c2

lemma width_eq (n k : ℕ) (hn : 1 ≤ n) : width n k = legWidth n k := by
  unfold width
  split_ifs with h
  · rfl
  · have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h'
      · simp at h
      · exact h'
    unfold legWidth
    have key : ∀ d e : ℕ, d * e = n →
        ((d ≤ (2 * n - 1) / k ∧ (2 * n - 1) / k < 2 * d) ↔ (e ≤ k ∧ k < 2 * e)) := by
      intro d e hde
      have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h'
        · simp at hde; omega
        · exact h'
      rw [Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk]
      have e1 : (e ≤ k) ↔ d * e ≤ d * k := (Nat.mul_le_mul_left_iff hd).symm
      have e2 : (k < 2 * e) ↔ d * k < d * (2 * e) := (Nat.mul_lt_mul_left hd).symm
      have e3 : d * (2 * e) = 2 * n := by rw [← hde]; ring
      have e4 : 2 * d * k = 2 * (d * k) := by ring
      rw [e1, e2, e3, e4, hde]
      omega
    have hdiv : ∀ d ∈ n.divisors, d * (n / d) = n := fun d hd =>
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    apply Finset.card_nbij' (fun d => n / d) (fun d => n / d)
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hd ⊢
      exact ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1), by omega⟩,
        (key d _ (hdiv d hd.1)).1 hd.2⟩
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hd ⊢
      exact ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1), by omega⟩,
        (key _ d (by rw [mul_comm]; exact hdiv d hd.1)).2 hd.2⟩
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) (by omega)
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) (by omega)

lemma leg_pos (n k : ℕ) : 0 < legWidth n k ↔ ∃ d ∈ n.divisors, d ≤ k ∧ k < 2 * d := by
  unfold legWidth
  rw [Finset.card_pos]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2⟩
  · rintro ⟨d, h1, h2⟩
    exact ⟨d, Finset.mem_filter.2 ⟨h1, h2⟩⟩

lemma incr (n k : ℕ) (hn : 1 ≤ n) :
    legWidth n k - legWidth n (k - 1) = if k ∈ n.divisors ∧ Odd k then 1 else 0 := by
  unfold legWidth
  split_ifs with h
  · obtain ⟨h1, j, rfl⟩ := h
    have : (n.divisors.filter fun d => d ≤ 2 * j + 1 ∧ 2 * j + 1 < 2 * d) =
        insert (2 * j + 1) (n.divisors.filter fun d => d ≤ 2 * j + 1 - 1 ∧ 2 * j + 1 - 1 < 2 * d) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨a, b, c⟩
        by_cases hd : d = 2 * j + 1
        · exact Or.inl hd
        · exact Or.inr ⟨a, by omega, by omega⟩
      · rintro (rfl | ⟨a, b, c⟩)
        · exact ⟨h1, by omega, by omega⟩
        · exact ⟨a, by omega, by omega⟩
    rw [this, Finset.card_insert_of_notMem]
    · omega
    · simp only [Finset.mem_filter]
      omega
  · apply Nat.sub_eq_zero_of_le
    by_cases hk : k ∈ n.divisors
    · have hodd : ¬ Odd k := fun h' => h ⟨hk, h'⟩
      rw [Nat.not_odd_iff_even] at hodd
      obtain ⟨j, hj⟩ := hodd
      have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
      have hjn : j ∈ n.divisors := Nat.mem_divisors.2
        ⟨(Dvd.intro_left 2 (by omega)).trans (Nat.dvd_of_mem_divisors hk), by omega⟩
      apply Finset.card_le_card_of_injOn (fun d => if d = k then j else d)
      · intro d hd
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hd ⊢
        split_ifs with hdk
        · exact ⟨hjn, by omega, by omega⟩
        · exact ⟨hd.1, by omega, by omega⟩
      · intro d hd e he hde
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hd he
        dsimp only at hde
        split_ifs at hde <;> omega
    · apply Finset.card_le_card
      intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      have : d ≠ k := fun h' => hk (h' ▸ hd.1)
      exact ⟨hd.1, by omega, by omega⟩

lemma mem_ends (n x : ℕ) : x ∈ blockEnds n.divisors 2 ↔
    x ∈ n.divisors ∧ ∀ y ∈ n.divisors, x < y → 2 * x < y := by
  unfold blockEnds
  exact Finset.mem_filter

lemma dbl_inj : Function.Injective (fun x : ℕ => 2 * x) := by
  intro a b h
  have h' : 2 * a = 2 * b := h
  omega

lemma exits_eq (n : ℕ) (hn : 1 ≤ n) :
    exits n = (blockEnds n.divisors 2).image (fun x => 2 * x) := by
  ext k
  unfold exits
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, width_eq n _ hn, mem_ends]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨d, hd, h4, h5⟩ := (leg_pos n _).1 h2
    have h6 : ∀ y ∈ n.divisors, ¬ (y ≤ k ∧ k < 2 * y) := by
      intro y hy h
      have := (leg_pos n k).2 ⟨y, hy, h⟩
      omega
    have h7 := h6 d hd
    have h8 := Nat.pos_of_mem_divisors hd
    refine ⟨d, ⟨hd, ?_⟩, by omega⟩
    intro y hy hdy
    have := h6 y hy
    omega
  · rintro ⟨x, ⟨hx, h1⟩, rfl⟩
    have hx0 := Nat.pos_of_mem_divisors hx
    have hxn := Nat.divisor_le hx
    refine ⟨by omega, (leg_pos n _).2 ⟨x, hx, by omega, by omega⟩, ?_⟩
    by_contra h
    obtain ⟨d, hd, h2, h3⟩ := (leg_pos n _).1 (Nat.pos_of_ne_zero h)
    have := h1 d hd (by omega)
    omega

lemma exits_card (n : ℕ) (hn : 1 ≤ n) : (exits n).card = (blockEnds n.divisors 2).card := by
  rw [exits_eq n hn]
  exact Finset.card_image_of_injective _ dbl_inj

lemma exits_idx (n k : ℕ) (hn : 1 ≤ n) (hk : k ∈ n.divisors) :
    ((exits n).filter fun i => i ≤ k).card = blockIndex n.divisors 2 k := by
  unfold blockIndex
  rw [exits_eq n hn, Finset.filter_image, Finset.card_image_of_injective _ dbl_inj]
  congr 1
  apply Finset.filter_congr
  intro x hx
  obtain ⟨h1, h2⟩ := (mem_ends n x).1 hx
  have := Nat.pos_of_mem_divisors h1
  constructor
  · intro h; omega
  · intro h; exact (h2 k hk h).le

lemma idx_double (n x : ℕ) (hx : 2 * x ∈ n.divisors) :
    blockIndex n.divisors 2 (2 * x) = blockIndex n.divisors 2 x := by
  unfold blockIndex
  congr 1
  apply Finset.filter_congr
  intro y hy
  obtain ⟨h1, h2⟩ := (mem_ends n y).1 hy
  constructor
  · intro h; have := h2 _ hx h; omega
  · intro h; omega

lemma idx_pow (n x i : ℕ) (hx : 2 ^ i * x ∈ n.divisors) :
    blockIndex n.divisors 2 (2 ^ i * x) = blockIndex n.divisors 2 x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : 2 ^ (i + 1) * x = 2 * (2 ^ i * x) := by ring
    rw [e] at hx ⊢
    rw [idx_double n _ hx]
    apply ih
    rw [Nat.mem_divisors] at hx ⊢
    exact ⟨(Dvd.intro_left 2 rfl).trans hx.1, hx.2⟩

lemma count (n c : ℕ) (hn : 1 ≤ n) :
    (n.divisors.filter fun x => blockIndex n.divisors 2 x = c).card =
    A001511 n * (n.divisors.filter fun x => Odd x ∧ blockIndex n.divisors 2 x = c).card := by
  unfold A001511
  rw [← Finset.card_range (n.factorization 2 + 1), ← Finset.card_product]
  symm
  have hn0 : n ≠ 0 := by omega
  have hmem : ∀ i d : ℕ, i < n.factorization 2 + 1 → d ∈ n.divisors → Odd d →
      2 ^ i * d ∈ n.divisors := by
    intro i d hi hd ho
    refine Nat.mem_divisors.2 ⟨?_, hn0⟩
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ho)
    · exact (pow_dvd_pow 2 (by omega)).trans (Nat.ordProj_dvd n 2)
    · exact Nat.dvd_of_mem_divisors hd
  apply Finset.card_bij (fun p _ => 2 ^ p.1 * p.2)
  · rintro ⟨i, d⟩ h
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h ⊢
    have := hmem i d h.1 h.2.1 h.2.2.1
    exact ⟨this, by rw [idx_pow n d i this]; exact h.2.2.2⟩
  · rintro ⟨i, d⟩ h ⟨j, e⟩ h' heq
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h h' heq
    have hf : ∀ i d : ℕ, Odd d → (2 ^ i * d).factorization 2 = i := by
      intro i d ho
      have hd0 : d ≠ 0 := by rintro rfl; simp at ho
      rw [Nat.factorization_mul (by positivity) hd0]
      simp [Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat]
    have hij : i = j := by
      rw [← hf i d h.2.2.1, heq, hf j e h'.2.2.1]
    subst hij
    have : d = e := Nat.eq_of_mul_eq_mul_left (by positivity) heq
    rw [this]
  · intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx0 : x ≠ 0 := (Nat.pos_of_mem_divisors hx1).ne'
    obtain ⟨i, d, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx0
    have hdvd := Nat.dvd_of_mem_divisors hx1
    refine ⟨(i, d), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    refine ⟨?_, Nat.mem_divisors.2 ⟨(Dvd.intro_left _ rfl).trans hdvd, hn0⟩, ho, ?_⟩
    · have := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).1 ((Dvd.intro _ rfl).trans hdvd)
      omega
    · rw [← idx_pow n d i hx1]; exact hx2

end OMA_Helpers

open OMA.S_oeis_a400974_c2 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a400974_c2.main := by
  intro n hn
  unfold a middleBlock A384230 centralPart
  rw [exits_card n hn]
  split_ifs with h
  · rw [count n _ hn]
    congr 1
    simp only [width_eq n _ hn, incr n _ hn]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := Nat.pos_of_mem_divisors h1
      have h5 := Nat.divisor_le h1
      exact ⟨⟨by omega, (leg_pos n k).2 ⟨k, h1, le_refl _, by omega⟩,
        by rw [exits_idx n k hn h1]; exact h3⟩, h1, h2⟩
    · rintro ⟨⟨_, _, h3⟩, h1, h2⟩
      exact ⟨h1, h2, by rw [← exits_idx n k hn h1]; exact h3⟩
  · simp
