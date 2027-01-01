import OMAReductions.R_OeisA249609_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA249609.conjecture.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA249609.conjecture.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ e : ℕ, 610 < e → e ≤ 1220 → OeisA249609.isEvil ((2 ^ e).choose 2) = false →     (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e).choose k) = false) →     ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e - 1) ∧       OeisA249609.isEvil ((2 ^ e).choose k) = true

-- Source: https://oeis.org/A249609
-- Source: https://lefttosolve.com/r/159568
-- Source: https://lefttosolve.com/r/176753 (PascalParity by thatoneguy006)
-- 先行区間の補題を利用し、e = 611から各列番号と9の差を4ビットずつ格納する。
-- 列番号の範囲と二項係数の2進表記に含まれる1の個数の偶奇はLeanで検証する。
namespace PascalParity

private def weight (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private theorem weight_zero : weight 0 = 0 := by
  simp [weight]

private theorem weight_step (n : ℕ) : weight n = weight (n / 2) + n % 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  unfold weight
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn, List.count_cons]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem weight_split (k n : ℕ) :
    weight n = weight (n % 2^k) + weight (n / 2^k) := by
  induction k generalizing n with
  | zero => simp only [pow_zero, Nat.mod_one, weight_zero, Nat.div_one, zero_add]
  | succ k ih =>
    rw [pow_succ', weight_step n, weight_step (n % (2 * 2^k)),
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      ← Nat.div_div_eq_div_mul n 2 (2^k), ih (n / 2)]
    omega

-- XORは各桁の和の偶奇を保つ。入力の和の上界について帰納法を使う。
private theorem weight_xor (x y : ℕ) :
    weight (x ^^^ y) % 2 = (weight x + weight y) % 2 := by
  suffices h : ∀ m a b : ℕ, a + b < m →
      weight (a ^^^ b) % 2 = (weight a + weight b) % 2 from
    h (x+y+1) x y (by omega)
  intro m
  induction m with
  | zero => intro a b hab; omega
  | succ m ih =>
    intro a b hab
    by_cases h : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha, hb, weight_zero]
    have recEq := ih (a / 2) (b / 2) (by omega)
    rw [weight_step (a ^^^ b), Nat.xor_div_two, Nat.xor_mod_two_eq,
      weight_step a, weight_step b]
    omega

private def foldBits (ws : List ℕ) (n : ℕ) : ℕ :=
  ws.foldl (fun x k => (x % 2^k) ^^^ (x / 2^k)) n

private theorem fold_weight (ws : List ℕ) (n : ℕ) :
    weight (foldBits ws n) % 2 = weight n % 2 := by
  induction ws generalizing n with
  | nil => rfl
  | cons k ws ih =>
    change weight (foldBits ws ((n % 2^k) ^^^ (n / 2^k))) % 2 = _
    rw [ih, weight_xor, ← weight_split k n]

-- 折り畳んだ後の上位ビットも含めて0と判定するので、桁数の上限は仮定しない。
private def widths : List ℕ :=
  [16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1]

private theorem evil_of_zero {n : ℕ} (h : foldBits widths n = 0) :
    OeisA249609.isEvil n = true := by
  have hp := fold_weight widths n
  rw [h, weight_zero] at hp
  unfold OeisA249609.isEvil
  rw [beq_iff_eq]
  exact hp.symm

private def column (e : ℕ) : ℕ :=
  9 + ((0x201504412513001002200311002012000027200000101100002101002012001022010102010100311122107360100000100000001012300012500000000113222000000301053200201210110023000021010200000102001030021040200000300000122211101140040100102201111121001001300113001012000011100000101100001205001013002011010102010400111222202120300000200000001041200021100000000113111000000202012100101230210042000012010200000103002010011010100000400000221151102330020100301303111b11001001100221004021000012400000505200002101006024001041010401060100123212102230300000200000002012200011300000000211321000000101012100403220160012000023030100000201001 >>> (4 * (e - 611))) % 16)

private def passes (e : ℕ) : Bool :=
  let k := column e
  decide (9 ≤ k ∧ k ≤ 2 ^ (e-1) ∧
    foldBits widths ((2 ^ e : ℕ).descFactorial k / k.factorial) = 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem certificate :
    (List.range 610).all (fun i => passes (611+i)) = true := by
  decide +kernel

private theorem found (e : ℕ) (lo : 610 < e) (hi : e ≤ 1220) :
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e-1) ∧ OeisA249609.isEvil ((2 ^ e).choose k) = true := by
  have ok := List.all_eq_true.mp certificate (e-611) (List.mem_range.mpr (by omega))
  change passes (611 + (e-611)) = true at ok
  rw [Nat.add_sub_of_le (by omega : 611 ≤ e)] at ok
  unfold passes at ok
  simp only [decide_eq_true_eq] at ok
  obtain ⟨hk, hk', hz⟩ := ok
  refine ⟨column e, hk, hk', ?_⟩
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact evil_of_zero hz

end PascalParity

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro e lo hi _ _
  exact PascalParity.found e lo hi
