import OMAStatements.S_oeis_a045650_c2

-- Upstream: lefttosolve statements/oeis-a045650-c2.lean (declaration OMA.S_oeis_a045650_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof. With c j = ⌈e^j⌉, for k ≥ 1 one has ⌊log k⌋ = j iff c j ≤ k < c (j+1), and c is strictly
-- increasing (e^(j+1) - e^j > 1). On the block c j ≤ k < c (j+1) the map k ↦ k + ⌊log k⌋ covers
-- c j + j, ..., c (j+1) + j - 1, so the positive non-values are exactly c (j+1) + j, j ≥ 0
-- (the entry's formula floor(e^n) + n, as e^n is never an integer). Hence
-- a n = c n + n - 1 for n ≥ 1, |a n - e^n| ≤ n, and n = o(e^n).

namespace OMA.S_oeis_a045650_c2.Pf

open Filter Asymptotics Real

/-- `c j = ⌈e^j⌉`. -/
noncomputable def c (j : ℕ) : ℕ := ⌈exp (j : ℝ)⌉₊

lemma floor_log_iff (k j : ℕ) (hk : 1 ≤ k) :
    ⌊log (k : ℝ)⌋ = (j : ℤ) ↔ c j ≤ k ∧ k < c (j + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Int.floor_eq_iff]
  unfold c
  rw [Nat.ceil_le, Nat.lt_ceil]
  push_cast
  rw [Real.le_log_iff_exp_le hk0, Real.log_lt_iff_lt_exp hk0]

lemma c_lt_succ (j : ℕ) : c j < c (j + 1) := by
  have he : (2 : ℝ) < exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  have h1 : (1 : ℝ) ≤ exp (j : ℝ) := Real.one_le_exp (Nat.cast_nonneg j)
  have h2 : exp (j : ℝ) + 1 ≤ exp ((j + 1 : ℕ) : ℝ) := by
    push_cast
    rw [Real.exp_add]
    nlinarith
  have h3 : (c j : ℝ) < exp (j : ℝ) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h4 : exp ((j + 1 : ℕ) : ℝ) ≤ (c (j + 1) : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (c j : ℝ) < c (j + 1) by linarith)

lemma c_mono : StrictMono c := strictMono_nat_of_lt_succ c_lt_succ

lemma c_zero : c 0 = 1 := by simp [c]

lemma one_le_c (j : ℕ) : 1 ≤ c j := c_zero ▸ c_mono.monotone (Nat.zero_le j)

lemma P_iff (m : ℕ) : P m ↔ ∃ j, m = c (j + 1) + j := by
  constructor
  · rintro ⟨hm1, hnot⟩
    have hex : ∃ j, m < c (j + 1) + (j + 1) := ⟨m, by have := one_le_c (m + 1); omega⟩
    classical
    set j := Nat.find hex with hjdef
    have hj : m < c (j + 1) + (j + 1) := Nat.find_spec hex
    have hlow : c j + j ≤ m := by
      rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hs
      · rw [h0, c_zero]; omega
      · have := Nat.find_min hex (show j - 1 < j by omega)
        rw [show j - 1 + 1 = j by omega] at this
        omega
    by_contra hne
    have hlt : m < c (j + 1) + j := by
      have : m ≠ c (j + 1) + j := fun h => hne ⟨j, h⟩
      omega
    apply hnot
    have hk1 : 1 ≤ m - j := by have := one_le_c j; omega
    refine ⟨m - j, hk1, ?_⟩
    rw [(floor_log_iff (m - j) j hk1).2 ⟨by omega, by omega⟩]
    push_cast [show j ≤ m by omega]
    ring
  · rintro ⟨j, rfl⟩
    refine ⟨by have := one_le_c (j + 1); omega, ?_⟩
    rintro ⟨k, hk1, hk⟩
    have hnn : 0 ≤ ⌊log (k : ℝ)⌋ :=
      Int.floor_nonneg.2 (Real.log_nonneg (by exact_mod_cast hk1))
    set i := ⌊log (k : ℝ)⌋.toNat with hi
    have hfi : ⌊log (k : ℝ)⌋ = (i : ℤ) := (Int.toNat_of_nonneg hnn).symm
    obtain ⟨hci, hci'⟩ := (floor_log_iff k i hk1).1 hfi
    rw [hfi] at hk
    have hk' : c (j + 1) + j = k + i := by exact_mod_cast hk
    rcases le_or_gt i j with hij | hij
    · have := c_mono.monotone (show i + 1 ≤ j + 1 by omega)
      omega
    · have := c_mono.monotone (show j + 1 ≤ i by omega)
      omega

lemma nth_P (n : ℕ) : Nat.nth P n = c (n + 1) + n := by
  set f : ℕ → ℕ := fun j => c (j + 1) + j with hf
  have hfm : StrictMono f := by
    intro x y hxy
    have := c_mono (show x + 1 < y + 1 by omega)
    simp only [hf]; omega
  have hPf : ∀ j, P (f j) := fun j => (P_iff _).2 ⟨j, rfl⟩
  have hinf : (Set.ofPred P).Infinite :=
    Set.infinite_of_injective_forall_mem hfm.injective hPf
  have h0 : ∀ k, P k → k ∈ Set.range f := by
    intro k hk
    obtain ⟨j, rfl⟩ := (P_iff k).1 hk
    exact ⟨j, rfl⟩
  have := Nat.nth_comp_of_strictMono hfm h0 (n := n) (fun hfi => absurd hfi hinf)
  rw [← this, Nat.nth_of_forall (fun n' _ => hPf n')]

end OMA.S_oeis_a045650_c2.Pf

open OMA.S_oeis_a045650_c2 OMA.S_oeis_a045650_c2.Pf Filter Asymptotics Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a045650_c2.main := by
  have hb : (fun n : ℕ => (a n : ℝ) - exp n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 1) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have han : a n = c n + (n - 1) := by
      unfold a
      rw [nth_P, show n - 1 + 1 = n by omega]
    have h3 : (c n : ℝ) < exp (n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h4 : exp (n : ℝ) ≤ (c n : ℝ) := Nat.le_ceil _
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [han, Real.norm_eq_abs, Real.norm_eq_abs, pow_one, one_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    push_cast [show 1 ≤ n from hn]
    rw [abs_le]
    constructor <;> linarith
  have ho : (fun n : ℕ => (n : ℝ) ^ 1) =o[atTop] (fun n : ℕ => exp (n : ℝ)) :=
    (Real.isLittleO_pow_exp_atTop).comp_tendsto tendsto_natCast_atTop_atTop
  exact hb.trans_isLittleO ho
