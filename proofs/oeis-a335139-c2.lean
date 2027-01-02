import OMAStatements.S_oeis_a335139_c2
import Mathlib

namespace KB335139
open OMA.S_oeis_a335139_c2

/-! ### the definition picks a nearest prime -/

def J (p : ℕ) : Set ℕ := {j | Odd j ∧ (((p + j) / 2).Prime ∨ ((p - j) / 2).Prime)}

lemma q_prime (n : ℕ) : (q n).Prime := Nat.prime_nth_prime n

lemma q_mono {m n : ℕ} (h : m < n) : q m < q n := Nat.nth_strictMono Nat.infinite_setOfPred_prime h

lemma q_odd {n : ℕ} (hn : 1 ≤ n) : Odd (q n) ∧ 3 ≤ q n := by
  have h1 := (q_prime 0).two_le
  have h2 := q_mono (show 0 < n by omega)
  have h3 := (q_prime n).eq_two_or_odd'
  refine ⟨h3.resolve_left (by omega), by omega⟩

lemma J_ne {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) : (J p).Nonempty := by
  obtain ⟨t, rfl⟩ := hp
  rcases Nat.lt_or_ge t 2 with h | h
  · exact ⟨1, odd_one, Or.inl (by rw [show (2 * t + 1 + 1) / 2 = 2 by omega]; exact Nat.prime_two)⟩
  · exact ⟨2 * t + 1 - 4, ⟨t - 2, by omega⟩, Or.inr (by
      rw [show (2 * t + 1 - (2 * t + 1 - 4)) / 2 = 2 by omega]; exact Nat.prime_two)⟩

lemma absK_mem {n : ℕ} (hn : 1 ≤ n) : absK n ∈ J (q n) :=
  Nat.sInf_mem (J_ne (q_odd hn).1 (q_odd hn).2)

lemma absK_le {n j : ℕ} (h : j ∈ J (q n)) : absK n ≤ j := Nat.sInf_le h

lemma a_spec {n : ℕ} (hn : 1 ≤ n) : ∃ r : ℕ, r.Prime ∧ a n = r ∧ 2 * (r : ℤ) = q n + k n ∧
    ((q n : ℤ) ≤ 2 * r → k n = absK n) ∧ (2 * (r : ℤ) < q n → k n = - absK n ∧
      ¬ ((q n + absK n) / 2).Prime) := by
  obtain ⟨⟨d, hd⟩, h2⟩ := absK_mem hn
  obtain ⟨⟨t, ht⟩, h3⟩ := q_odd hn
  by_cases h : ((q n + absK n) / 2).Prime
  · have hk : k n = absK n := by simp only [k, if_pos h]
    refine ⟨_, h, ?_, ?_, fun _ => hk, fun h4 => ?_⟩
    · rw [a, hk]; push_cast; rfl
    · rw [hk]; omega
    · omega
  · have hk : k n = -absK n := by simp only [k, if_neg h]
    have h5 := h2.resolve_left h
    have h6 := h5.two_le
    refine ⟨_, h5, ?_, ?_, fun h4 => ?_, fun _ => ⟨hk, h⟩⟩
    · rw [a, hk]; omega
    · rw [hk]; omega
    · omega

/-- the chosen prime is a nearest one -/
lemma near {n r : ℕ} (hn : 1 ≤ n) (hr : r.Prime) : (absK n : ℤ) ≤ |2 * (r : ℤ) - q n| := by
  obtain ⟨⟨t, ht⟩, h3⟩ := q_odd hn
  rcases le_total (2 * (r : ℤ)) (q n) with h | h
  · rw [abs_of_nonpos (by omega)]
    have := absK_le (n := n) (j := q n - 2 * r) ⟨⟨t - r, by omega⟩, Or.inr (by
      rw [show (q n - (q n - 2 * r)) / 2 = r by omega]; exact hr)⟩
    omega
  · rw [abs_of_nonneg (by omega)]
    have := absK_le (n := n) (j := 2 * r - q n) ⟨⟨r - t - 1, by omega⟩, Or.inl (by
      rw [show (q n + (2 * r - q n)) / 2 = r by omega]; exact hr)⟩
    omega

lemma tie {n r : ℕ} (hr : r.Prime) (h : (q n : ℤ) + absK n = 2 * r) :
    ((q n + absK n) / 2).Prime := by
  rw [show (q n + absK n) / 2 = r by omega]; exact hr

lemma mono {n : ℕ} (hn : 1 ≤ n) : a n ≤ a (n + 1) := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := a_spec hn
  obtain ⟨r', hr', h1', h2', h3', h4'⟩ := a_spec (show 1 ≤ n + 1 by omega)
  have hq := q_mono (show n < n + 1 by omega)
  rw [h1, h1']
  by_contra hc
  have n1 := near hn hr'
  have n2 := near (show 1 ≤ n + 1 by omega) hr


  have key1 : (r : ℤ) + r' ≤ q n := by
    rcases le_or_gt (q n : ℤ) (2 * r) with h | h
    · have := h3 h
      rcases abs_cases (2 * (r' : ℤ) - q n) with h5 | h5 <;> omega
    · omega
  have key2 : (q (n + 1) : ℤ) ≤ r + r' := by
    rcases le_or_gt (q (n + 1) : ℤ) (2 * r') with h | h
    · omega
    · have := h4' h
      rcases abs_cases (2 * (r : ℤ) - q (n + 1)) with h5 | h5 <;> omega
  omega

/-! ### the reduction -/

lemma S_succ (n : ℕ) : S (n + 1) = S n + k (n + 1) := by
  rw [S, S, Finset.sum_Icc_succ_top (by omega)]

lemma red (N : ℕ) (h : ∀ n ≥ N, |(S n : ℝ)| < Real.sqrt n) (n : ℕ) (hn : n > N) :
    ∃ r : ℕ, r.Prime ∧ |2 * (r : ℝ) - q n| < 2 * Real.sqrt n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, hr, _, h2, _, _⟩ := a_spec (show 1 ≤ m + 1 by omega)
  refine ⟨r, hr, ?_⟩
  have h3 := h (m + 1) (by omega)
  have h4 := h m (by omega)
  have h5 : Real.sqrt m ≤ Real.sqrt (m + 1 : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have h6 : 2 * (r : ℝ) - q (m + 1) = S (m + 1) - S m := by
    have : 2 * (r : ℤ) - q (m + 1) = S (m + 1) - S m := by rw [S_succ]; omega
    exact_mod_cast this
  rw [h6, abs_lt]
  rw [abs_lt] at h3 h4
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-! ### the computation of S 389 -/

def isP (m : ℕ) : Bool := Nat.ble 2 m && (List.range 58).all
  (fun d => Nat.ble m (d + 2) || !(Nat.beq (m % (d + 2)) 0))

lemma isP_iff {m : ℕ} (hm : m < 3600) : isP m = true ↔ m.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have h3 := Nat.minFac_sq_le_self (by omega) hp
    have h4 := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
    have h5 : m.minFac < 60 := by nlinarith
    have h6 := h (m.minFac - 2) (by omega)
    rw [show m.minFac - 2 + 2 = m.minFac by omega] at h6
    rcases h6 with h6 | h6
    · rw [pow_two] at h3
      have h7 := Nat.mul_le_mul_right m.minFac h4
      omega
    · exact h6 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_contra hc
    push Not at hc
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hc.2) with h | h <;> omega

def test (p j : ℕ) : Bool := Nat.beq (j % 2) 1 && (isP ((p + j) / 2) || isP ((p - j) / 2))

def fd (p : ℕ) : Option ℕ := (List.range 100).find? (test p)

def kk (p : ℕ) : ℤ := match fd p with
  | none => 0
  | some j => if isP ((p + j) / 2) then (j : ℤ) else -(j : ℤ)

lemma test_iff {p j : ℕ} (hp : p < 3000) (hj : j < 100) : test p j = true ↔ j ∈ J p := by
  simp only [test, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, J, Set.mem_ofPred_eq, Nat.odd_iff]
  rw [isP_iff (by omega), isP_iff (by omega)]

lemma kk_eq {n : ℕ} (hp : q n < 3000) (h : (fd (q n)).isSome = true) : k n = kk (q n) := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h
  have hj' := hj
  rw [fd, List.find?_range_eq_some] at hj'
  obtain ⟨h1, h2, h3⟩ := hj'
  rw [List.mem_range] at h2
  have hd : absK n = j := by
    refine le_antisymm (absK_le ((test_iff hp h2).1 h1)) (le_csInf ⟨j, (test_iff hp h2).1 h1⟩ ?_)
    intro i hi
    by_contra hc
    have h4 := h3 i (by omega)
    rw [(test_iff hp (by omega)).2 hi] at h4
    simp at h4
  simp only [k, kk, hj, hd, ← isP_iff (show (q n + j) / 2 < 3600 by omega)]

def stepF (s : ℕ × ℤ) (m : ℕ) : ℕ × ℤ :=
  if isP m then (s.1 + 1, s.2 + kk m) else s

def okF (m : ℕ) : Bool := !isP m || (fd m).isSome

lemma loop (M : ℕ) (hM : M + 3 ≤ 3000) (hok : ∀ i < M, okF (i + 3) = true) :
    ((List.range M).foldl (fun s i => stepF s (i + 3)) (1, 0)).1 = Nat.count Nat.Prime (M + 3) ∧
    ((List.range M).foldl (fun s i => stepF s (i + 3)) (1, 0)).2
      = S (Nat.count Nat.Prime (M + 3) - 1) ∧ 1 ≤ Nat.count Nat.Prime (M + 3) := by
  induction M with
  | zero =>
    have : Nat.count Nat.Prime (0 + 3) = 1 := by decide
    rw [this]; simp [S]
  | succ M ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega) (fun i hi => hok i (by omega))
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize (List.range M).foldl (fun s i => stepF s (i + 3)) (1, 0) = s at *
    rw [show M + 1 + 3 = M + 3 + 1 by ring, Nat.count_succ]
    by_cases hp : (M + 3).Prime
    · have hP := (isP_iff (show M + 3 < 3600 by omega)).2 hp
      have hq : q (Nat.count Nat.Prime (M + 3)) = M + 3 := Nat.nth_count hp
      have hk := kk_eq (n := Nat.count Nat.Prime (M + 3)) (by omega) (by
        have := hok M (by omega)
        rw [okF, hP] at this
        rw [hq]; simpa using this)
      rw [hq] at hk
      simp only [stepF, hP, if_true, if_pos hp]
      refine ⟨by omega, ?_, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, Nat.count Nat.Prime (M + 3) = c + 1 := ⟨_, (Nat.sub_add_cancel h3).symm⟩
      rw [hc] at h2 hk ⊢
      simp only [Nat.add_sub_cancel] at h2 ⊢
      rw [h2, S_succ, hk]
    · have hP : isP (M + 3) = false := by
        rw [← Bool.not_eq_true, isP_iff (show M + 3 < 3600 by omega)]; exact hp
      simp only [stepF, hP, if_neg hp]
      exact ⟨h1, h2, h3⟩

lemma S389 : S 389 = -167 := by
  have hok : ∀ i < 2685, okF (i + 3) = true := by
    have : (List.range 2685).all (fun i => okF (i + 3)) = true := by decide +kernel
    intro i hi
    exact (List.all_eq_true.1 this) i (List.mem_range.2 hi)
  have hv : (List.range 2685).foldl (fun s i => stepF s (i + 3)) (1, 0) = (390, -167) := by
    decide +kernel
  obtain ⟨h1, h2, _⟩ := loop 2685 (by norm_num) hok
  rw [hv] at h1 h2
  rw [← h1] at h2
  exact h2.symm

end KB335139

open KB335139 OMA.S_oeis_a335139_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335139_c2.main := by
  refine ⟨fun n hn => ?_, ⟨S389, ?_⟩, red⟩
  · obtain ⟨r, hr, h1, h2, _⟩ := a_spec hn
    exact ⟨⟨r, hr, h1⟩, by rw [h1]; exact h2, mono hn⟩
  · rw [S389]
    have h : Real.sqrt 389 < 167 / 8 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    norm_num
    linarith
