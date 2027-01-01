import OMAStatements.S_mo_286821_c2
open Finset Filter OMA.S_mo_286821_c2

private def half (m x : ℕ) : Bool := decide (x ≤ m / 2)

private lemma restrictSum (f : ℕ → ℕ) {a b u v : ℕ} (ha : a ≤ u) (hb : v ≤ b) :
    ∑ x ∈ Ico u v, f x ≤ ∑ x ∈ Ico a b, f x := by
  apply sum_le_sum_of_subset
  intro x hx
  simp only [mem_Ico] at *
  omega

private lemma upper (m : ℕ) (c : ℕ → Bool) (b : Bool) :
    triples (· + ·) m c b ≤ m^2 ∧
    triples (· * ·) m c b ≤ m * (Nat.log 2 m + 1) := by
  constructor
  · calc
      _ ≤ ∑ _x ∈ Ico 1 (m+1), m := by
        apply sum_le_sum
        intro x _
        unfold row
        exact (card_filter_le _ _).trans (by simp)
      _ = _ := by simp [sq]
  let f := row (· * ·) m c b
  have aux (k : ℕ) : ∑ x ∈ Ico 1 (2^k), f x ≤ m*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      let d := 2^k
      have hd : 0 < d := by unfold d; positivity
      rw [pow_succ, ← sum_Ico_consecutive f (show 1 ≤ 2^k from hd)
        (show 2^k ≤ 2^k * 2 by omega), Nat.mul_succ]
      refine Nat.add_le_add ih ?_
      calc
        _ ≤ ∑ _x ∈ Ico d (d*2), m/d := by
          apply sum_le_sum
          intro x hx
          have h := (mem_Ico.mp hx).1
          apply le_trans _ (show (Icc 1 (m/d)).card ≤ m/d by simp)
          apply card_le_card
          intro y hy
          obtain ⟨hy, _, _, hp, _⟩ := mem_filter.mp hy
          exact mem_Icc.mpr ⟨(mem_Icc.mp hy).1, (Nat.le_div_iff_mul_le hd).mpr
            (by rw [mul_comm]; exact (Nat.mul_le_mul_right y h).trans hp)⟩
        _ ≤ m := by
          simpa [Nat.card_Ico, show d*2-d = d by omega] using Nat.mul_div_le m d
  exact (restrictSum f le_rfl (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)).trans
    (aux _)

private lemma lowerAdd (m : ℕ) (hm : 32 ≤ m) :
    m^2 ≤ 64 * triples (· + ·) m (half m) true := by
  let d := m/6
  let f := row (· + ·) m (half m) true
  have h : d*d ≤ ∑ x ∈ Ico 1 (d+1), f x := by
    calc
      _ = ∑ _x ∈ Ico 1 (d+1), d := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        rw [mem_Ico] at hx
        apply le_trans (show d ≤ (Icc (x+1) (x+d)).card by rw [Nat.card_Icc]; omega)
        apply card_le_card
        intro y hy
        rw [mem_Icc] at hy
        simp only [mem_filter, mem_Icc, half, decide_eq_true_eq]
        omega
  have h' := h.trans (restrictSum f le_rfl (show d+1 ≤ m+1 by omega))
  calc
    _ ≤ (8*d)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 64*(d*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h'

private lemma block (m d : ℕ) (hd : 2 ≤ d) (hm : 16*d*d ≤ m) :
    m ≤ 8 * ∑ x ∈ Ico d (d*2), row (· * ·) m (half m) true x := by
  let q := m/(4*d)
  have hq : 4*d*q ≤ m := Nat.mul_div_le _ _
  have hq' : m < 4*d*(q+1) := Nat.lt_mul_div_succ m (by omega)
  have h : 2*d ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*d)).mpr
    nlinarith
  calc
    m ≤ 8*(d*(q+1-2*d)) := by
      rw [Nat.mul_sub, Nat.mul_add, mul_one]
      have hh : d*(2*d) ≤ d*(q+1) := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_add, mul_one] at hh
      nlinarith [Nat.sub_add_cancel hh]
    _ = 8 * ∑ _x ∈ Ico d (d*2), (q+1-2*d) := by
      simp [Nat.card_Ico, show d*2-d = d by omega]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro x hx
      rw [mem_Ico] at hx
      apply le_trans (show q+1-2*d ≤ (Icc (2*d) q).card by simp [Nat.card_Icc])
      apply card_le_card
      intro y hy
      rw [mem_Icc] at hy
      have hp : y < x*y := by nlinarith
      have ht : 2*(x*y) ≤ m := by
        nlinarith [Nat.mul_le_mul (show x ≤ 2*d by omega) hy.2]
      simp only [mem_filter, mem_Icc, half, decide_eq_true_eq]
      omega

private lemma lowerMul (m : ℕ) (hm : 2^12 ≤ m) :
    m * Nat.log 2 m ≤ 64 * triples (· * ·) m (half m) true := by
  let L := Nat.log 2 m
  have hl : 12 ≤ L := Nat.le_log_of_pow_le (by decide) hm
  have hp : 2^L ≤ m := Nat.pow_log_le_self 2 (by omega)
  let f := row (· * ·) m (half m) true
  have aux (k : ℕ) (hk : 2*k+4 ≤ L) :
      m*k ≤ 8 * ∑ x ∈ Ico 2 (2^(k+1)), f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : 2 ≤ 2^(k+1) := by
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
      have ht : 16*2^(k+1)*2^(k+1) ≤ m := by
        rw [show 16 = 2^4 by decide, ← pow_add, ← pow_add]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4+(k+1)+(k+1) ≤ L)).trans hp
      rw [pow_succ 2 (k+1), ← sum_Ico_consecutive f hd (by omega), mul_add 8, Nat.mul_succ m k]
      exact Nat.add_le_add (ih (by omega)) (block m _ hd ht)
  let k := L/4
  have h := aux k (by omega)
  have ht : 2^(k+1) ≤ m :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ L)).trans hp
  have h' : m*k ≤ 8 * triples (· * ·) m (half m) true :=
    h.trans (Nat.mul_le_mul_left 8 (restrictSum f (by decide) (by omega)))
  change m*L ≤ _
  nlinarith [Nat.mul_le_mul_left m (show L ≤ 8*k by omega)]

private lemma gap (k : ℕ) (hk : 12 ≤ k) : 64*(k+1) < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem OMA.solution : type_of% @OMA.S_mo_286821_c2.main := by
  intro ε _ he
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (1-2*ε))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2^12 : ℕ)] with m hn hm
  refine ⟨upper m, ⟨half m, ?_, lowerAdd m (by omega), lowerMul m hm⟩, ?_⟩
  · have ht : (1:ℝ) < m*(1-2*ε) :=
      (div_lt_iff₀ (by linarith : 0 < 1-2*ε)).mp
        (hN.trans_le (by exact_mod_cast hn))
    have hc : (m:ℝ) ≤ 2*((m/2 : ℕ):ℝ)+1 := by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
    intro b
    have hb : m/2 ≤ ((Icc 1 m).filter (fun x => half m x = b)).card := by
      cases b
      · apply le_trans (show m/2 ≤ (Icc (m/2+1) m).card by rw [Nat.card_Icc]; omega)
        apply card_le_card
        intro x hx
        rw [mem_Icc] at hx
        simp [half]
        omega
      · apply le_trans (show m/2 ≤ (Icc 1 (m/2)).card by simp)
        apply card_le_card
        intro x hx
        rw [mem_Icc] at hx
        simp [half]
        omega
    exact lt_of_lt_of_le (show ε * m < ((m/2 : ℕ):ℝ) by linarith) (by exact_mod_cast hb)
  · have h := (gap _ (Nat.le_log_of_pow_le (by decide : 1 < 2) hm)).trans_le
      (Nat.pow_log_le_self 2 (by omega : m ≠ 0))
    nlinarith [Nat.mul_lt_mul_of_pos_left h (by omega : 0 < m)]
