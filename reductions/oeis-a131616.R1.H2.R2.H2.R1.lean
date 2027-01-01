import OMAReductions.R_oeis_a131616_R1_H2_R2

/-!
# A logarithmic window inside the middle block of 3^k

-- Credit: @djinyus
-- Source: https://oeis.org/A131616 (Shyam Sunder Gupta)
-- Source: https://oeis.org/A131618
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431101
-- Credit: @djinyus for the paired digit estimates and position lemma

The two conjectural bounds use only 3^k modulo 10^(257w), with
w = max 112 (floor(log₁₀ k) + 1). The 256w positions following the
low w digits are counted with their full width, including any leading
zeros. We prove that they lie strictly below the high block and that
the estimates force every digit to occur there. No condition on the
two end blocks is needed for the implication.
-/

namespace OMA.R_oeis_a131616_R1_H2_R2_H2_R1
open Finset

private theorem scale (d : ℕ) (hd : 9 ≤ d) : 1032 * (d+1) ≤ 10^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    omega

theorem window_fits (k : ℕ) (hk : 10^9 < k) :
    258 * max 112 (Nat.log 10 k + 1) ≤ Nat.log 10 (3^k) := by
  let w := max 112 (Nat.log 10 k + 1)
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 10) hk.le
  have b := (scale _ hl).trans (Nat.pow_log_le_self _ (by omega : k ≠ 0))
  have small : 4*(258*w) ≤ k := by unfold w; omega
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ ≤ (3^4)^(258*w) := Nat.pow_le_pow_left (by decide : 10 ≤ 3^4) _
    _ = 3^(4*(258*w)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) small

private theorem position (n p j : ℕ) (h : j < p) :
    n % 10^p / 10^j % 10 = n / 10^j % 10 := by
  have e : p = j+((p-j-1)+1) := by omega
  rw [e,pow_add,Nat.mod_mul_right_div_self,pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 _)]

private theorem at_place {x j : ℕ} (h : x / 10^j % 10 = 6) :
    6 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    simp only [pow_zero,Nat.div_one] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [pow_succ',← Nat.div_div_eq_div_mul] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    exact List.mem_cons_of_mem _ (ih h)

private theorem paired (c : ℕ → ℕ) :
    (∑ i ∈ range 5, (c i + c (5+i))^2) +
      (∑ i ∈ range 5, (Nat.dist (c i) (c (5+i)))^2) =
      2 * ∑ i ∈ range 10, (c i)^2 := by
  rw [show 10 = 5+5 by rfl, sum_range_add, mul_add, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold Nat.dist
  rcases le_total (c i) (c (5+i)) with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    generalize c i = a, c (5+i) = b at *
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    generalize c i = a, c (5+i) = b at *
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring

/-- Both estimates together bound the frequency of every individual digit. -/
theorem frequency (c : ℕ → ℕ) (L : ℕ) (total : ∑ i ∈ range 10, c i = L)
    (hA : 200 * (∑ i ∈ range 5, (c i+c (5+i))^2) ≤ 41 * L^2)
    (hB : 200 * (∑ i ∈ range 5, (Nat.dist (c i) (c (5+i)))^2) ≤ L^2)
    (d : ℕ) (hd : d < 10) : L ≤ 40 * c d := by
  have cap : 200 * (∑ i ∈ range 10, (c i)^2) ≤ 21 * L^2 := by
    have := paired c
    omega
  let T := (range 10).erase d
  have mem := mem_range.mpr hd
  have card : T.card = 9 := by unfold T; rw [card_erase_of_mem mem,card_range]
  have sum : (∑ i ∈ T, c i) + c d = L := (sum_erase_add _ c mem).trans total
  have cauchy : (∑ i ∈ T, c i)^2 ≤ 9 * ∑ i ∈ T, (c i)^2 := by
    simpa only [card,Nat.cast_id] using (sq_sum_le_card_mul_sum_sq (s := T) (f := c))
  have sub : (∑ i ∈ T, (c i)^2) ≤ ∑ i ∈ range 10, (c i)^2 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; omega)
  have tail : 200 * (∑ i ∈ T, c i)^2 ≤ 189 * L^2 := by omega
  by_contra! h
  have large : 39*L < 40 * ∑ i ∈ T, c i := by omega
  have strict := Nat.pow_lt_pow_left large (by decide : (2:ℕ) ≠ 0)
  nlinarith only [strict,tail,Nat.zero_le (L^2)]

/-- The probability of a collision modulo five is at most 0.205. -/
def H1 : Prop :=
  ∀ k : ℕ, 10^9 + 2^15 < k →
    let w := max 112 (Nat.log 10 k + 1)
    let D := List.ofFn fun i : Fin (256*w) => 3^k % 10^(257*w) / 10^(w+i.val) % 10
    200 * (∑ i ∈ range 5, (D.count i + D.count (5+i))^2) ≤ 41 * (256*w)^2

/-- Squared differences of paired proportions sum to at most 0.005. -/
def H2 : Prop :=
  ∀ k : ℕ, 10^9 + 2^15 < k →
    let w := max 112 (Nat.log 10 k + 1)
    let D := List.ofFn fun i : Fin (256*w) => 3^k % 10^(257*w) / 10^(w+i.val) % 10
    200 * (∑ i ∈ range 5, (Nat.dist (D.count i) (D.count (5+i)))^2) ≤ (256*w)^2

theorem window_frequency (hA : H1) (hB : H2) (k : ℕ) (hk : 10^9 + 2^15 < k)
    (d : ℕ) (hd : d < 10) :
    let w := max 112 (Nat.log 10 k + 1)
    let D := List.ofFn fun i : Fin (256*w) => 3^k % 10^(257*w) / 10^(w+i.val) % 10
    256*w ≤ 40 * D.count d := by
  intro w D
  have total : ∑ i ∈ range 10, D.count i = 256*w := by
    have inRange : ∀ x ∈ (D : Multiset ℕ), x ∈ range 10 := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
    have len : D.length = 256*w := List.length_ofFn
    rw [← len]
    simpa using Multiset.sum_count_eq_card inRange
  exact frequency (fun i => D.count i) (256*w) total (hA k hk) (hB k hk) d hd

theorem middle (hA : H1) (hB : H2) (k : ℕ) (hk : 10^9 + 2^15 < k) :
    let n := 3^k
    let w := max 112 (Nat.log 10 k + 1)
    let p := Nat.log 10 n + 1 - w
    6 ∈ Nat.digits 10 ((n % 10^p) / 10^w) := by
  intro n w p
  let D := List.ofFn fun i : Fin (256*w) => n % 10^(257*w) / 10^(w+i.val) % 10
  have hf : 256*w ≤ 40 * D.count 6 := window_frequency hA hB k hk 6 (by decide)
  have hw : 112 ≤ w := le_max_left _ _
  have mem : 6 ∈ D := by
    by_contra h
    have := List.count_eq_zero_of_not_mem h
    omega
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp mem
  have lim : 258*w ≤ Nat.log 10 n := window_fits k (by omega)
  have lo : w+i.val < 257*w := by omega
  have high : w+i.val < p := by unfold p; omega
  change n % 10^(257*w) / 10^(w+i.val) % 10 = 6 at hi
  rw [position _ _ _ lo] at hi
  apply at_place (j := i.val)
  rw [Nat.div_div_eq_div_mul,← pow_add,position _ _ _ high]
  exact hi

theorem main : H1 → H2 → OMA.R_oeis_a131616_R1_H2_R2.H2 := by
  intro hA hB k hk
  exact fun _ _ => middle hA hB k hk

end OMA.R_oeis_a131616_R1_H2_R2_H2_R1
