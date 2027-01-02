import OMAReductions.R_oeis_a187808_R2_H2_R2_H1_R1
import Mathlib

/-!
Finite range `500 < n ≤ 1000`. Here `37 ≤ z` forces `n ≥ 683`, `y = 31`, `log₂ y = 4` and
`log₂ z = 5`. Membership in `R t` is a trial division of the natural number `V n k` by the
primes `≤ t`; the two counts are then computed in the kernel.
-/

namespace A187808S

/-- Odd trial division from `d`, with fuel. -/
def tdiv (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => m
  | f + 1, d => if m < d * d then m else if m % d = 0 then d else tdiv m f (d + 2)

/-- Least factor, computed by trial division. -/
def mf (m : ℕ) : ℕ := if m % 2 = 0 then 2 else tdiv m m 3

theorem minFac_eq_self_of {m d : ℕ} (h : ∀ e, 1 < e → e < d → ¬ e ∣ m) (hm : m < d * d)
    (h0 : m ≠ 0) : Nat.minFac m = m := by
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · have : m = 1 := by omega
    subst this; exact Nat.minFac_one
  · by_cases hp : m.Prime
    · exact hp.minFac_eq
    · exfalso
      have hsq := Nat.minFac_sq_le_self (by omega) hp
      have hmp := Nat.minFac_prime (show m ≠ 1 by omega)
      have hlt : Nat.minFac m < d := by
        by_contra hc
        have hc : d ≤ Nat.minFac m := by omega
        have : d * d ≤ Nat.minFac m ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
        omega
      exact h _ hmp.one_lt hlt (Nat.minFac_dvd m)

theorem minFac_eq_of_dvd {m d : ℕ} (h : ∀ e, 1 < e → e < d → ¬ e ∣ m) (hd : d ∣ m)
    (h2 : 2 ≤ d) : Nat.minFac m = d := by
  have hle := Nat.minFac_le_of_dvd h2 hd
  rcases Nat.lt_or_ge (Nat.minFac m) d with hlt | hge
  · exfalso
    have hm1 : m ≠ 1 := by
      rintro rfl
      have := Nat.le_of_dvd one_pos hd
      omega
    exact h _ (Nat.minFac_prime hm1).one_lt hlt (Nat.minFac_dvd m)
  · omega

theorem tdiv_eq (m : ℕ) (hodd : m % 2 = 1) : ∀ f d, d % 2 = 1 → 1 < d →
    (∀ e, 1 < e → e < d → ¬ e ∣ m) → m < (d + 2 * f) * (d + 2 * f) →
    tdiv m f d = Nat.minFac m := by
  intro f
  induction f with
  | zero =>
    intro d _ _ h hm
    simp only [tdiv]
    exact (minFac_eq_self_of h (by simpa using hm) (by omega)).symm
  | succ f ih =>
    intro d hd hd1 h hm
    simp only [tdiv]
    split_ifs with h1 h2
    · exact (minFac_eq_self_of h h1 (by omega)).symm
    · exact (minFac_eq_of_dvd h (Nat.dvd_of_mod_eq_zero h2) (by omega)).symm
    · apply ih (d + 2) (by omega) (by omega)
      · intro e he1 he2 hdiv
        rcases Nat.lt_or_ge e d with hlt | hge
        · exact h e he1 hlt hdiv
        · rcases (show e = d ∨ e = d + 1 by omega) with he | he
          · subst he
            exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
          · have h2d : 2 ∣ e := by omega
            have : 2 ∣ m := Nat.dvd_trans h2d hdiv
            omega
      · have : d + 2 + 2 * f = d + 2 * (f + 1) := by ring
        rw [this]; exact hm

theorem mf_eq (m : ℕ) : mf m = Nat.minFac m := by
  unfold mf
  split_ifs with h
  · rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    · exact ((Nat.minFac_eq_two_iff m).mpr (Nat.dvd_of_mod_eq_zero h)).symm
  · apply tdiv_eq m (by omega) m 3 (by norm_num) (by norm_num)
    · intro e he1 he2 hdiv
      have : e = 2 := by omega
      subst this; omega
    · nlinarith

/-- Boolean primality test (used only to certify the table `P`). -/
def pb (m : ℕ) : Bool := decide (2 ≤ m) && (mf m == m)

theorem pb_iff (m : ℕ) : pb m = true ↔ m.Prime := by
  rw [Nat.prime_def_minFac, pb, mf_eq]; simp

theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

/-- All primes below 64. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

theorem P_pairwise : P.Pairwise (· < ·) := by decide +kernel

theorem P_check : ∀ q < 64, pb q = true → q ∈ P := by decide +kernel

theorem P_prime : ∀ p ∈ P, pb p = true := by decide +kernel

theorem P_complete {q : ℕ} (hq : q < 64) (hp : q.Prime) : q ∈ P :=
  P_check q hq ((pb_iff q).mpr hp)

theorem prime_of_mem_P {p : ℕ} (hp : p ∈ P) : p.Prime := (pb_iff p).mp (P_prime p hp)

/-- No `p ≤ T` in the list divides `A`. -/
def chkT (A T : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => cond (Nat.blt T p) true (cond (Nat.beq (A % p) 0) false (chkT A T ps))

theorem chkT_iff (A T : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) →
    (chkT A T L = true ↔ ∀ p ∈ L, p ≤ T → ¬ p ∣ A) := by
  intro L
  induction L with
  | nil => simp [chkT]
  | cons p ps ih =>
    intro hs
    rw [List.pairwise_cons] at hs
    obtain ⟨hlt, hs⟩ := hs
    simp only [chkT, blt_dec, beq_dec]
    by_cases h : T < p
    · simp only [h, decide_true, cond_true, true_iff]
      intro q hq hqT
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; omega
      · have h1 := hlt q hq
        omega
    · simp only [h, decide_false, cond_false, List.forall_mem_cons]
      by_cases hm : A % p = 0
      · simp only [hm, decide_true, cond_true, Bool.false_eq_true, false_iff, not_and]
        intro h1
        exact absurd (Nat.dvd_of_mod_eq_zero hm) (h1 (by omega))
      · simp only [hm, decide_false, cond_false, ih hs]
        constructor
        · intro h2
          exact ⟨fun _ hd => hm (Nat.mod_eq_zero_of_dvd hd), h2⟩
        · intro h2; exact h2.2

/-- The product of the four forms, as a natural number. -/
def V (n k : ℕ) : ℕ := (2*k-3) * ((2*k+3) * ((n*(n-k)-1) * (n*(n+k)-1)))

theorem cast_V (n k p : ℕ) (hk4 : 4 ≤ k) (hk : k < n - 1) :
    ((V n k : ℕ) : ZMod p) = (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
      (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) := by
  have e1 : 3 ≤ 2 * k := by omega
  have e2 : k ≤ n := by omega
  have e3 : 1 ≤ n * (n - k) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have e4 : 1 ≤ n * (n + k) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  unfold V
  push_cast [Nat.cast_sub e1, Nat.cast_sub e2, Nat.cast_sub e3, Nat.cast_sub e4]
  ring

theorem memR_iff (n t k : ℕ) (hk4 : 4 ≤ k) (hk : k < n - 1) (ht : t < 64) :
    (∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
      (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0) ↔
    chkT (V n k) t P = true := by
  rw [chkT_iff _ _ P P_pairwise]
  constructor
  · intro h p hp hpt hdvd
    have hpp := prime_of_mem_P hp
    have h' := h p (Nat.mem_primesLE.mpr ⟨hpt, hpp⟩)
    rw [← cast_V n k p hk4 hk, ne_eq, CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact h' hdvd
  · intro h p hp
    obtain ⟨hpt, hpp⟩ := Nat.mem_primesLE.mp hp
    rw [← cast_V n k p hk4 hk, ne_eq, CharP.cast_eq_zero_iff (ZMod p) p]
    exact h p (P_complete (by omega) hpp) hpt

/-- Number of `k ∈ [a, a + m)` with `f k`. -/
def cntI (f : ℕ → Bool) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cond (f (a + m)) (cntI f a m + 1) (cntI f a m)

theorem card_filter_Ico (f : ℕ → Bool) (a m : ℕ) :
    ((Finset.Ico a (a + m)).filter (fun k => f k = true)).card = cntI f a m := by
  rw [Finset.card_filter]
  induction m with
  | zero => simp [cntI]
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m), ih]
    cases hf : f (a + m)
    · simp [hf, cntI]
    · simp [hf, cntI]

theorem cardR (n t : ℕ) (h1 : 500 < n) (ht : t < 64) :
    ((Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0).card =
      cntI (fun k => chkT (V n k) t P) 4 (n - 5) := by
  have e : n - 1 = 4 + (n - 5) := by omega
  rw [← card_filter_Ico, ← e]
  congr 1
  exact Finset.filter_congr
    (fun k hk => memR_iff n t k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 ht)

/-- Largest `z ≤ j` with `z * z ≤ m` (or `0`). -/
def zs (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cond (Nat.ble ((j + 1) * (j + 1)) m) (j + 1) (zs m j)

def zf (n : ℕ) : ℕ := zs (2 * n + 3) 50

def okAt (n : ℕ) : Bool :=
  Nat.ble (zf n * zf n) (2 * n + 3) && Nat.blt (2 * n + 3) ((zf n + 1) * (zf n + 1)) &&
    (Nat.blt (zf n) 37 || Nat.ble (256 * cntI (fun k => chkT (V n k) 31 P) 4 (n - 5))
      (1296 * cntI (fun k => chkT (V n k) (zf n) P) 4 (n - 5)))

def allOk (lo : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (Nat.beq (lo + j) 641 || Nat.beq (lo + j) 711 || Nat.beq (lo + j) 979 ||
      okAt (lo + j)) && allOk lo j

theorem allOk_spec (lo : ℕ) : ∀ J, allOk lo J = true → ∀ j < J,
    lo + j ≠ 641 → lo + j ≠ 711 → lo + j ≠ 979 → okAt (lo + j) = true := by
  intro J
  induction J with
  | zero => intro _ j hj; omega
  | succ J ih =>
    intro h j hj a b c
    simp only [allOk, beq_dec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hcur, hrest⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact ih hrest j hj a b c
    · subst hj
      rcases hcur with ((h | h) | h) | h
      · exact absurd h a
      · exact absurd h b
      · exact absurd h c
      · exact h

private def c0 : PLift (allOk 501 20 = true) := ⟨by decide +kernel⟩
private def c1 : PLift (allOk 521 20 = true) := ⟨by decide +kernel⟩
private def c2 : PLift (allOk 541 20 = true) := ⟨by decide +kernel⟩
private def c3 : PLift (allOk 561 20 = true) := ⟨by decide +kernel⟩
private def c4 : PLift (allOk 581 20 = true) := ⟨by decide +kernel⟩
private def c5 : PLift (allOk 601 20 = true) := ⟨by decide +kernel⟩
private def c6 : PLift (allOk 621 20 = true) := ⟨by decide +kernel⟩
private def c7 : PLift (allOk 641 20 = true) := ⟨by decide +kernel⟩
private def c8 : PLift (allOk 661 20 = true) := ⟨by decide +kernel⟩
private def c9 : PLift (allOk 681 20 = true) := ⟨by decide +kernel⟩
private def c10 : PLift (allOk 701 20 = true) := ⟨by decide +kernel⟩
private def c11 : PLift (allOk 721 20 = true) := ⟨by decide +kernel⟩
private def c12 : PLift (allOk 741 20 = true) := ⟨by decide +kernel⟩
private def c13 : PLift (allOk 761 20 = true) := ⟨by decide +kernel⟩
private def c14 : PLift (allOk 781 20 = true) := ⟨by decide +kernel⟩
private def c15 : PLift (allOk 801 20 = true) := ⟨by decide +kernel⟩
private def c16 : PLift (allOk 821 20 = true) := ⟨by decide +kernel⟩
private def c17 : PLift (allOk 841 20 = true) := ⟨by decide +kernel⟩
private def c18 : PLift (allOk 861 20 = true) := ⟨by decide +kernel⟩
private def c19 : PLift (allOk 881 20 = true) := ⟨by decide +kernel⟩
private def c20 : PLift (allOk 901 20 = true) := ⟨by decide +kernel⟩
private def c21 : PLift (allOk 921 20 = true) := ⟨by decide +kernel⟩
private def c22 : PLift (allOk 941 20 = true) := ⟨by decide +kernel⟩
private def c23 : PLift (allOk 961 20 = true) := ⟨by decide +kernel⟩
private def c24 : PLift (allOk 981 20 = true) := ⟨by decide +kernel⟩

theorem okAll (n : ℕ) (h1 : 500 < n) (h2 : n ≤ 1000) (a : n ≠ 641) (b : n ≠ 711)
    (c : n ≠ 979) : okAt n = true := by
  have key : ∀ i < 25, allOk (501 + 20 * i) 20 = true := by
    intro i hi
    interval_cases i
    · exact c0.down
    · exact c1.down
    · exact c2.down
    · exact c3.down
    · exact c4.down
    · exact c5.down
    · exact c6.down
    · exact c7.down
    · exact c8.down
    · exact c9.down
    · exact c10.down
    · exact c11.down
    · exact c12.down
    · exact c13.down
    · exact c14.down
    · exact c15.down
    · exact c16.down
    · exact c17.down
    · exact c18.down
    · exact c19.down
    · exact c20.down
    · exact c21.down
    · exact c22.down
    · exact c23.down
    · exact c24.down
  have h := allOk_spec (501 + 20 * ((n - 501) / 20)) 20 (key _ (by omega)) ((n - 501) % 20)
    (Nat.mod_lt _ (by norm_num))
  have e : 501 + 20 * ((n - 501) / 20) + (n - 501) % 20 = n := by omega
  rw [e] at h
  exact h a b c

end A187808S

open A187808S in
theorem OMA.solution : OMA.R_oeis_a187808_R2_H2_R2_H1_R1.H1 := by
  intro n h1 h2 h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
  obtain ⟨a, b, c⟩ := h3
  have hok := okAll n h1 h2 a b c
  simp only [okAt, Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec,
    decide_eq_true_eq] at hok
  obtain ⟨⟨hsq1, hsq2⟩, hcmp⟩ := hok
  have hzv : Nat.sqrt (2*n+3) = zf n :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hsq2)) (Nat.le_sqrt.mpr hsq1)
  dsimp only
  rw [hzv]
  intro hz
  have hz44 : zf n ≤ 44 := by nlinarith
  have hn : 683 ≤ n := by nlinarith
  have hlog4 : Nat.log 4 (n-5) = 4 :=
    Nat.log_eq_of_pow_le_of_lt_pow (le_trans (by norm_num) (show 256 ≤ n - 5 by omega))
      (lt_of_lt_of_le (show n - 5 < 1024 by omega) (by norm_num))
  have hy : max 31 (Nat.log 4 (n-5)) = 31 := max_eq_left (by omega)
  have hlog31 : Nat.log 2 31 = 4 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hlogz : Nat.log 2 (zf n) = 5 :=
    Nat.log_eq_of_pow_le_of_lt_pow (le_trans (by norm_num) hz) (lt_of_le_of_lt hz44 (by norm_num))
  rw [hy, cardR n 31 h1 (by norm_num), cardR n (zf n) h1 (by omega), hlog31, hlogz]
  have e1 : (4:ℕ) ^ 4 = 256 := by norm_num
  have e2 : ((5:ℕ) + 1) ^ 4 = 1296 := by norm_num
  rw [e1, e2]
  rcases hcmp with h | h
  · omega
  · exact h
