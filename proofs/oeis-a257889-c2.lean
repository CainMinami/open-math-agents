import OMAStatements.S_oeis_a257889_c2

open OMA.S_oeis_a257889_c2

namespace Check257889

noncomputable def dot (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + f j * f (k - j))

lemma dot_succ (f : ℕ → ℕ) (k m : ℕ) :
    dot f k (m+1) = dot f k m + f m * f (k-m) := rfl

lemma stable (d e i : ℕ) (h : d ≤ e) (hi : i ≤ 2 ^ d) :
    stage e i = stage d i := by
  induction d generalizing e i with
  | zero =>
    simp only [pow_zero] at hi
    cases e <;> simp [stage, hi]
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      rw [pow_succ] at hi
      rw [stage, stage]
      split
      · rfl
      · rw [ih e (i / 2) (by omega) (by omega)]
        congr 1
        unfold b
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [ih e j (by omega) (by omega), ih e ((i+1)/2-j) (by omega) (by omega)]

lemma depth_bound (i : ℕ) : i < 2 ^ i := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ]; omega

lemma agrees (d i : ℕ) (hi : i ≤ 2 ^ d) : stage d i = a i := by
  unfold a
  rcases le_total d i with h | h
  · exact (stable d i i h hi).symm
  · exact stable i d i h ((depth_bound i).le)

lemma recurrence (i : ℕ) (hi : 2 ≤ i) :
    a i = a (i/2) * b a ((i+1)/2) := by
  have h : i < 2 ^ i := depth_bound i
  rw [← agrees (i+1) i (by rw [pow_succ]; omega), stage, if_neg (by omega),
    agrees i (i/2) (by omega)]
  congr 1
  unfold b
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [agrees i j (by omega), agrees i ((i+1)/2-j) (by omega)]

theorem first (n : ℕ) : 5 ∣ a (3 * 2 ^ n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    have h : 0 < 2 ^ n := by positivity
    rw [recurrence _ (by omega), Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact dvd_mul_of_dvd_left ih _

/-- 候选余数表，每个下标占三位。所有条目均由下方的递推检验验证。 -/
def packed : ℕ := 0x8e38032048d38c00120000000000008024dc6017194c808805c80001808968000000000a80265264000000a84000900000009948945a3000148494030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e324c40100000049285951c2d804b8000032634000c810000c71c4036c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c970001b2ca6c96028642880a38d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006581198e330b65b0000000000000000000000000000000000000000000000000000000008a34537000000000000000000000000000006636000000000000008480000006c0018089

def digit (i : ℕ) := (packed >>> (3*i)) % 8

noncomputable def step (i : ℕ) :=
  let x := digit (i/2)
  let k := (i+1)/2
  if x = 0 then 0 else x * dot digit k (k+1) % 5

noncomputable def test : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n acc => (step (n+2) == digit (n+2)) && acc)

lemma test_succ (n : ℕ) : test (n+1) = ((step (n+2) == digit (n+2)) && test n) := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma checked : test 1535 = true := by decide +kernel

lemma readTest (n i : ℕ) (h : test n = true) (lo : 2 ≤ i) (hi : i ≤ n+1) :
    step i = digit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [test_succ, Bool.and_eq_true, beq_iff_eq] at h
    by_cases e : i = n+2
    · subst i; exact h.1
    · exact ih h.2 (by omega)

lemma step_eq (i : ℕ) (hi : 2 ≤ i)
    (h : ∀ j ≤ (i+1)/2, a j % 5 = digit j) :
    a i % 5 = step i := by
  have hb (m : ℕ) (hm : m ≤ (i+1)/2+1) :
      (∑ j ∈ Finset.range m, a j * a ((i+1)/2-j)) % 5 =
      dot digit ((i+1)/2) m % 5 := by
    induction m with
    | zero => simp [dot]
    | succ m ih =>
      have hmprod : (a m * a ((i+1)/2-m)) % 5 =
          (digit m * digit ((i+1)/2-m)) % 5 := by
        rw [Nat.mul_mod, h m (by omega), h _ (by omega)]
      rw [Finset.sum_range_succ, dot_succ, Nat.add_mod, ih (by omega), hmprod,
        ← Nat.add_mod]
  rw [recurrence i hi, Nat.mul_mod, h _ (by omega)]
  unfold b
  rw [hb _ le_rfl]
  dsimp only [step]
  split
  next hx => simp [hx]
  next => rw [Nat.mul_mod_mod]

lemma digits (i : ℕ) (hi : i ≤ 1536) : a i % 5 = digit i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : 2 ≤ i
    · rw [step_eq i e (fun j hj => ih j (by omega) (by omega))]
      exact readTest 1535 i checked e hi
    · have : i ≤ 1 := by omega
      interval_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
theorem counter : 5 ∣ a (3 * 2 ^ 10 - 1) := by
  change 5 ∣ a 3071
  rw [Nat.dvd_iff_mod_eq_zero, step_eq 3071 (by decide) digits]
  decide +kernel

end Check257889

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257889_c2.main) :=
  fun h => h.2 10 Check257889.counter
