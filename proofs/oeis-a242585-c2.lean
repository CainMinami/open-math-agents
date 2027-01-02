import OMAStatements.S_oeis_a242585_c2
import Mathlib

namespace K3

open OMA.S_oeis_a242585_c2

def PH : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => ((PH n).1 + (PH n).2, 2 * (PH n).1 + (PH n).2)

theorem h3 : 1 < 3 := by norm_num

theorem xy_PH (n : ℕ) : Pell.yn h3 n = (PH n).1 * (PH n).2 ∧
    Pell.xn h3 n = (PH n).2 ^ 2 + 2 * (PH n).1 ^ 2 := by
  induction n with
  | zero => simp [PH]
  | succ n ih =>
    have hx : Pell.xn h3 (n + 1) = Pell.xn h3 n * 3 + 8 * Pell.yn h3 n := Pell.xn_succ h3 n
    rw [Pell.yn_succ, hx, ih.1, ih.2]
    simp only [PH]
    constructor <;> ring

theorem PH_coprime (n : ℕ) : Nat.Coprime (PH n).1 (PH n).2 := by
  induction n with
  | zero => simp [PH]
  | succ n ih =>
    simp only [PH]
    set p := (PH n).1
    set h := (PH n).2
    rw [show 2 * p + h = p + (p + h) by ring, Nat.coprime_add_self_right]
    rw [Nat.coprime_comm, show p + h = h + p by ring, Nat.coprime_add_self_right]
    exact ih

theorem PH_ge (n : ℕ) : 2 ≤ n → 2 ≤ (PH n).1 ∧ 2 ≤ (PH n).2 := by
  intro hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · omega
      · simp [PH]
    · have := ih h
      simp only [PH]
      omega

theorem isST_iff (k : ℕ) : isSquareTriangular k ↔ ∃ n, 1 ≤ n ∧ k = Pell.yn h3 n ^ 2 := by
  constructor
  · rintro ⟨hk, j, m, rfl, hm⟩
    have hp : (2 * m + 1) * (2 * m + 1) - 8 * j * j = 1 := by
      have : (2 * m + 1) * (2 * m + 1) = 8 * (j * j) + 1 := by nlinarith
      rw [this, mul_assoc]; omega
    obtain ⟨n, -, hy⟩ := Pell.eq_pell h3 hp
    refine ⟨n, ?_, by rw [hy]; ring⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hy; subst hy; simp at hk
    · exact hn
  · rintro ⟨n, hn, rfl⟩
    have hpe : Pell.xn h3 n * Pell.xn h3 n - 8 * Pell.yn h3 n * Pell.yn h3 n = 1 := Pell.pell_eq h3 n
    set x := Pell.xn h3 n
    set y := Pell.yn h3 n
    have hy1 : 1 ≤ y := by
      have := Pell.strictMono_y h3 (show 0 < n by omega)
      have h0 : 0 < y := by simpa [y, Pell.yn_zero] using this
      omega
    have hx : x * x = 8 * y * y + 1 := by
      have : 8 * y * y ≤ x * x := by
        by_contra hc; push Not at hc; omega
      omega
    clear_value x y
    obtain ⟨m, hm⟩ : ∃ m, x = 2 * m + 1 := by
      rcases Nat.even_or_odd x with ⟨r, hr⟩ | ⟨r, hr⟩
      · exfalso; subst hr
        have : (r + r) * (r + r) = 2 * (2 * r * r) := by ring
        have h8 : 8 * y * y = 2 * (4 * y * y) := by ring
        rw [this, h8] at hx; omega
      · exact ⟨r, hr⟩
    refine ⟨by nlinarith, y, m, by ring, ?_⟩
    subst hm
    nlinarith

theorem infinite_ST : (Set.ofPred isSquareTriangular).Infinite := by
  have hinj : Function.Injective (fun i : ℕ => Pell.yn h3 (i + 1) ^ 2) := by
    intro i j hij
    have := (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) hij
    have := (Pell.strictMono_y h3).injective this
    omega
  apply Set.infinite_of_injective_forall_mem hinj
  intro i
  exact (isST_iff _).mpr ⟨i + 1, by omega, rfl⟩

theorem ST_eq (n : ℕ) (hn : 1 ≤ n) : squareTriangular n = Pell.yn h3 n ^ 2 := by
  unfold squareTriangular
  have hmono : StrictMono (fun i : ℕ => Pell.yn h3 (i + 1) ^ 2) := by
    intro i j hij
    have := Pell.strictMono_y h3 (show i + 1 < j + 1 by omega)
    exact Nat.pow_lt_pow_left this (by norm_num)
  have hall : ∀ i, i ∈ {n : ℕ | ∀ hf : Set.Finite (Set.ofPred isSquareTriangular),
      n < hf.toFinset.card} := fun i hf => absurd hf infinite_ST
  have := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := isSquareTriangular)
    (fun i : ℕ => Pell.yn h3 (i + 1) ^ 2)
    (by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := (isST_iff k).mp hk
      exact ⟨m - 1, hall _, by simp only; rw [show m - 1 + 1 = m by omega]⟩)
    (fun i _ => (isST_iff _).mpr ⟨i + 1, by omega, rfl⟩)
    (hmono.strictMonoOn _) (hall (n - 1))
  rw [← this]
  simp only
  rw [show n - 1 + 1 = n by omega]

theorem tau_eq (k : ℕ) : tauFun k = k.divisors.card := by
  unfold tauFun
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), Nat.le_of_dvd (by omega) h1⟩, Nat.mod_eq_zero_of_dvd h1⟩

theorem three_le_card_sq (p : ℕ) (hp : 2 ≤ p) : 3 ≤ (p ^ 2).divisors.card := by
  have hsub : ({1, p, p ^ 2} : Finset ℕ) ⊆ (p ^ 2).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by positivity⟩
    rcases hd with rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro_left _ (by ring)
    · exact dvd_rfl
  have hc : ({1, p, p ^ 2} : Finset ℕ).card = 3 := by
    have h1 : p ≠ 1 := by omega
    have h2 : p ^ 2 ≠ 1 := by nlinarith
    have h3 : p ≠ p ^ 2 := by nlinarith
    rw [Finset.card_insert_of_notMem, Finset.card_pair h3]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← hc]
  exact Finset.card_le_card hsub

end K3

open OMA.S_oeis_a242585_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a242585_c2.main := by
  intro n hn
  unfold a242585
  rw [K3.ST_eq n (by omega), K3.tau_eq, (K3.xy_PH n).1, mul_pow,
    Nat.Coprime.card_divisors_mul ((K3.PH_coprime n).pow 2 2)]
  have h1 := K3.three_le_card_sq _ (K3.PH_ge n hn).1
  have h2 := K3.three_le_card_sq _ (K3.PH_ge n hn).2
  nlinarith

