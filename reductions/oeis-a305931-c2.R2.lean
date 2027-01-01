import OMAStatements.S_oeis_a305931_c2

/-!
# A305931 via a moment bound on the exponents left by a decimal sieve

On [A,2A), use m = floor(log₁₀ A) + 3. If the powers have distinct
suffixes of width m, at most 9^m exponents survive the zero test on
those suffixes. In particular this gives a sublinear bound even
without the last hypothesis.

H4 asks for a negative exponential moment of the number of zeros
strictly above the tested positions. This is the outstanding estimate.
The initial range matches the finite check in A175403.R1.H2.R1.H1.

The idea of a growing decimal sieve is adapted from @kumagi in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a328375.R2.lean.
-/
-- Credit: @thatoneguy006
namespace OMA.R_oeis_a305931_c2_R2
open Finset

/-- The finite range starts immediately after the last conjectured miss. -/
def H1 : Prop := ∀ k : ℕ, 69 ≤ k → k < 131072 → 0 ∈ Nat.digits 10 (3^k)

/-- The powers are long enough and the low blocks distinguish their exponents. -/
def H2 : Prop := ∀ A : ℕ, 131072 ≤ A →
  let m := Nat.log 10 A + 3
  (∀ n ∈ Ico A (2*A), 10^m ≤ 3^n) ∧
    Set.InjOn (fun n : ℕ => 3^n % 10^m) ↑(Ico A (2*A))

/-- Count zero-free strings of a fixed width, treating padding zeros as digits. -/
def H3 : Prop := ∀ m : ℕ,
  ((range (10^m)).filter fun v => ∀ i : Fin m, v / 10^i.val % 10 ≠ 0).card ≤ 9^m

/-- Open estimate for the high part of the surviving powers. -/
def H4 : Prop := ∀ A : ℕ, 131072 ≤ A →
  let m := Nat.log 10 A + 3
  let S := (Ico A (2*A)).filter fun n => ∀ i : Fin m, 3^n / 10^i.val % 10 ≠ 0
  (10 : ℝ)^m * (∑ n ∈ S, (1/2 : ℝ)^((Nat.digits 10 (3^n / 10^m)).count 0)) ≤ S.card

-- Credit: @retiredrats for transfer, noPadding and block.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/83d04d4ba8d1e9669a26d9ef8c879257036c4f9a/reductions/oeis-a305931-c2.R1.lean#L65-L95 (via LTS Wiki)
lemma transfer (x i : ℕ) (hz : 0 ∈ Nat.digits 10 (x / 10^i)) : 0 ∈ Nat.digits 10 x := by
  induction i generalizing x with
  | zero => simpa using hz
  | succ i ih =>
    by_cases hx : x = 0
    · simp [hx] at hz
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx]
    apply List.mem_cons.mpr
    right
    apply ih
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

lemma noPadding (x d : ℕ) (h : 10^d ≤ x) (hz : 0 ∉ Nat.digits 10 x) :
    ∀ i < d, x / 10^i % 10 ≠ 0 := by
  intro i hi he
  have hp : 0 < x / 10^i := Nat.div_pos ((Nat.pow_le_pow_right (by decide) hi.le).trans h) (by positivity)
  apply hz
  apply transfer x i
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hp.ne']
  exact List.mem_cons.mpr (Or.inl he.symm)

lemma block (x d : ℕ) (h : ∀ i < d, x / 10^i % 10 ≠ 0) :
    ∀ i < d, x % 10^d / 10^i % 10 ≠ 0 := by
  intro i hi
  have hv : 10^i * 10 ∣ (10:ℕ)^d := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 hi
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hv,
    Nat.mod_mul_right_div_self]
  exact h i hi

lemma survivor_bound (h2 : H2) (h3 : H3) (A : ℕ) (hA : 131072 ≤ A) :
    let m := Nat.log 10 A + 3
    let S := (Ico A (2*A)).filter fun n => ∀ i : Fin m, 3^n / 10^i.val % 10 ≠ 0
    S.card ≤ 9^m := by
  intro m S
  let low := fun n : ℕ => 3^n % 10^m
  have hi : Set.InjOn low ↑S := by
    intro n hn k hk eq
    exact (h2 A hA).2 (mem_filter.mp hn).1 (mem_filter.mp hk).1 eq
  have hs : S.image low ⊆
      (range (10^m)).filter fun v => ∀ i : Fin m, v / 10^i.val % 10 ≠ 0 := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    intro i
    exact block (3^n) m (fun j hj => (mem_filter.mp hn).2 ⟨j,hj⟩) i.val i.isLt
  rw [← card_image_of_injOn hi]
  exact le_trans (card_le_card hs) (h3 m)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a305931_c2.main := by
  intro h1 h2 h3 h4 A hA
  by_cases h : A < 131072
  · exact h1 A (by omega) h
  have ha : 131072 ≤ A := by omega
  by_contra hz
  let m := Nat.log 10 A + 3
  let S := (Ico A (2*A)).filter fun n => ∀ i : Fin m, 3^n / 10^i.val % 10 ≠ 0
  let w := fun n : ℕ => (1/2 : ℝ)^((Nat.digits 10 (3^n / 10^m)).count 0)
  have hm : A ∈ Ico A (2*A) := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hs : A ∈ S := mem_filter.mpr ⟨hm,
    fun i => noPadding (3^A) m ((h2 A ha).1 A hm) hz i.val i.isLt⟩
  have high : 0 ∉ Nat.digits 10 (3^A / 10^m) :=
    fun hzero => hz (transfer (3^A) m hzero)
  have hw : w A = 1 := by simp [w, List.count_eq_zero_of_not_mem high]
  have big : (1 : ℝ) ≤ ∑ n ∈ S, w n := by
    rw [← hw]
    exact single_le_sum (f := w) (fun _ _ => by unfold w; positivity) hs
  have contra : (10 : ℝ)^m ≤ (9 : ℝ)^m := by
    calc
      _ = (10 : ℝ)^m * 1 := (mul_one _).symm
      _ ≤ (10 : ℝ)^m * ∑ n ∈ S, w n := mul_le_mul_of_nonneg_left big (by positivity)
      _ ≤ (S.card : ℝ) := h4 A ha
      _ ≤ (9 : ℝ)^m := by exact_mod_cast (show S.card ≤ 9^m from survivor_bound h2 h3 A ha)
  exact (pow_lt_pow_left₀ (by norm_num : (9:ℝ) < 10) (by norm_num)
    (show m ≠ 0 by unfold m; omega)).not_ge contra

end OMA.R_oeis_a305931_c2_R2
