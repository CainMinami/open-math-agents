import OMAReductions.R_oeis_a175403_R2
import Mathlib

/-!
# Base-specific forced zeros in both consecutive digit products

Source: https://oeis.org/A175403
Credit: @retiredrats
The digit-power map and the initial fold reduction are due to
@max-otc and @perturbedmuffin. This step refines R2.H3.

Two new features are important here. First, even for odd exponents,
2^e and 8^e have a forced decimal zero when 5^16 divides e. The
17-place windows are obtained by 16 modular fifth powers, not by
expanding the full integer. Second, the next base is the leading
digit (or a base representing the same power). When the first
product survives, we test it against the second base's own modulus.

The surviving powers are split by the tail of the first decimal
expansion. In H1 this tail has at most one even digit, and no digit
divisible by four. In H2 it has at most three fives (indeed at most
three multiples of five), and the next base cannot be 5 or 7.
Each class may use its own eventual bound. Both remain open.
-/

namespace OMA.R_oeis_a175403_R2_H3_R1
open OMA.S_oeis_a175403

def H1 : Prop :=
  ∃ B : ℕ, ∀ b i j k l : ℕ, (b=2 ∨ b=3 ∨ b=5 ∨ b=6 ∨ b=7) →
    let e := 2^i*3^j*5^k*7^l
    let digits := (Nat.digits 10 (b^e)).reverse.tail
    let u := digits.prod
    B < e → B < u → ¬ 2500 ∣ u →
    ¬ 4 ∣ u →
    (digits.filter (fun a => decide (2 ∣ a))).length ≤ 1 →
    (∀ a ∈ digits, ¬ 4 ∣ a) →
    ¬ (((b = 2 ∨ b = 8) ∧ (1250 ∣ e ∨ 5^16 ∣ e)) ∨
    (b = 3 ∧ 20 ∣ e) ∨ ((b = 4 ∨ b = 6) ∧ 625 ∣ e) ∨
    ((b = 5 ∨ b = 7) ∧ 4 ∣ e) ∨ (b = 9 ∧ 10 ∣ e)) →
    ∀ d : ℕ, 2 ≤ d → d ≤ 9 → step (b^e) = d^u →
    ¬ (((d = 2 ∨ d = 8) ∧ (1250 ∣ u ∨ 5^16 ∣ u)) ∨
    (d = 3 ∧ 20 ∣ u) ∨ ((d = 4 ∨ d = 6) ∧ 625 ∣ u) ∨
    ((d = 5 ∨ d = 7) ∧ 4 ∣ u) ∨ (d = 9 ∧ 10 ∣ u)) →
    let v := (Nat.digits 10 (d^u)).reverse.tail.prod
    v ≤ B ∨ 2500 ∣ v

def H2 : Prop :=
  ∃ B : ℕ, ∀ b i j k l : ℕ, (b=2 ∨ b=3 ∨ b=5 ∨ b=6 ∨ b=7) →
    let e := 2^i*3^j*5^k*7^l
    let digits := (Nat.digits 10 (b^e)).reverse.tail
    let u := digits.prod
    B < e → B < u → ¬ 2500 ∣ u →
    4 ∣ u →
    (digits.filter (fun a => decide (5 ∣ a))).length ≤ 3 →
    ¬ (((b = 2 ∨ b = 8) ∧ (1250 ∣ e ∨ 5^16 ∣ e)) ∨
    (b = 3 ∧ 20 ∣ e) ∨ ((b = 4 ∨ b = 6) ∧ 625 ∣ e) ∨
    ((b = 5 ∨ b = 7) ∧ 4 ∣ e) ∨ (b = 9 ∧ 10 ∣ e)) →
    ∀ d : ℕ, 2 ≤ d → d ≤ 9 → d ≠ 5 → d ≠ 7 → step (b^e) = d^u →
    ¬ (((d = 2 ∨ d = 8) ∧ (1250 ∣ u ∨ 5^16 ∣ u)) ∨
    (d = 3 ∧ 20 ∣ u) ∨ ((d = 4 ∨ d = 6) ∧ 625 ∣ u) ∨
    ((d = 5 ∨ d = 7) ∧ 4 ∣ u) ∨ (d = 9 ∧ 10 ∣ u)) →
    let v := (Nat.digits 10 (d^u)).reverse.tail.prod
    v ≤ B ∨ 2500 ∣ v

theorem zero_digit (n j : ℕ) (large : 10^(j+1) ≤ n)
    (zero : (n / 10^j) % 10 = 0) :
    (Nat.digits 10 n).reverse.tail.prod = 0 := by
  induction j generalizing n with
  | zero =>
    change 10 ≤ n at large
    rw [Nat.pow_zero,Nat.div_one] at zero
    have hn : (Nat.digits 10 (n/10)).reverse ≠ [] := by
      simp only [ne_eq,List.reverse_eq_nil_iff,Nat.digits_eq_nil_iff_eq_zero]
      omega
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : n ≠ 0),
      List.reverse_cons,List.tail_append_of_ne_nil hn,List.prod_append,List.prod_singleton,zero,mul_zero]
  | succ j ih =>
    have h : 10^(j+1) ≤ n/10 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)]
      rwa [Nat.pow_succ _ (j+1)] at large
    have hn : (Nat.digits 10 (n/10)).reverse ≠ [] := by
      simp only [ne_eq,List.reverse_eq_nil_iff,Nat.digits_eq_nil_iff_eq_zero]
      have : 0 < (10:ℕ)^(j+1) := by positivity
      omega
    have np : 0 < (10:ℕ)^(j+1+1) := by positivity
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : n ≠ 0),
      List.reverse_cons,List.tail_append_of_ne_nil hn,List.prod_append,ih _ h,zero_mul]
    rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem iter5_ok (b m k : ℕ) : b^(5^k) % m = (Nat.rec (motive := fun _ => ℕ) (b%m) (fun _ v => v^5 % m) k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change _ = ((Nat.rec (motive := fun _ => ℕ) (b%m) (fun _ v => v^5 % m) k))^5 % m
    rw [Nat.pow_succ (5:ℕ),pow_mul,Nat.pow_mod (b^(5^k)),ih]

theorem hit {b d e w z : ℕ} {rs : List ℕ}
    (base : b^d % 10^w = z) (tab : z ∈ rs ∧ ∀ a ∈ rs, a*z % 10^w ∈ rs ∧ ∃ j : Fin w, (a/10^j.val)%10 = 0) (size : w ≤ 17)
    (pos : 0 < e) (mul : d ∣ e) : ∃ j : ℕ, j < 17 ∧ (b^e / 10^j)%10 = 0 := by
  have mem : b^e % 10^w ∈ rs := by
    obtain ⟨t,rfl⟩ := mul
    cases t with
    | zero => simp at pos
    | succ t =>
      clear pos
      induction t with
      | zero => rw [show d * (0+1) = d by omega,base]; exact tab.1
      | succ t ih =>
        rw [Nat.mul_succ _ (t+1),pow_add,Nat.mul_mod,base]
        exact (tab.2 _ ih).1
  obtain ⟨j,h⟩ := (tab.2 _ mem).2
  refine ⟨j.val,lt_of_lt_of_le j.isLt size,?_⟩
  have hd : 10^j.val * 10 ∣ (10:ℕ)^w := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 j.isLt
  rwa [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self] at h

theorem test2_5 (e : ℕ) (hp : 0 < e) (hd : 1250 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (2^e / 10^j)%10 = 0 := by
  apply hit (w := 5) (z := 90624) (rs := [90624, 9376]) _ _ (by decide) hp hd
  · decide +kernel
  · decide +kernel

theorem test8_5 (e : ℕ) (hp : 0 < e) (hd : 1250 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (8^e / 10^j)%10 = 0 := by
  apply hit (w := 5) (z := 90624) (rs := [90624, 9376]) _ _ (by decide) hp hd
  · decide +kernel
  · decide +kernel

theorem test2_17 (e : ℕ) (hp : 0 < e) (hd : 5^16 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (2^e / 10^j)%10 = 0 := by
  apply hit (w := 17) (z := 3263499879186432) (rs := [3263499879186432, 56259918212890624, 96736500120813568, 43740081787109376]) _ _ (by decide) hp hd
  · rw [iter5_ok]; decide +kernel
  · decide +kernel

theorem test8_17 (e : ℕ) (hp : 0 < e) (hd : 5^16 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (8^e / 10^j)%10 = 0 := by
  apply hit (w := 17) (z := 96736500120813568) (rs := [96736500120813568, 56259918212890624, 3263499879186432, 43740081787109376]) _ _ (by decide) hp hd
  · rw [iter5_ok]; decide +kernel
  · decide +kernel

theorem test3_2 (e : ℕ) (hp : 0 < e) (hd : 20 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (3^e / 10^j)%10 = 0 := by
  apply hit (w := 2) (z := 1) (rs := [1]) _ _ (by decide) hp hd
  · decide +kernel
  · decide +kernel

theorem test4_5 (e : ℕ) (hp : 0 < e) (hd : 625 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (4^e / 10^j)%10 = 0 := by
  apply hit (w := 5) (z := 90624) (rs := [90624, 9376]) _ _ (by decide) hp hd
  · decide +kernel
  · decide +kernel

theorem test6_5 (e : ℕ) (hp : 0 < e) (hd : 625 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (6^e / 10^j)%10 = 0 := by
  apply hit (w := 5) (z := 9376) (rs := [9376]) _ _ (by decide) hp hd
  · decide +kernel
  · decide +kernel

theorem test5_4 (e : ℕ) (hp : 0 < e) (hd : 4 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (5^e / 10^j)%10 = 0 := by
  apply hit (w := 4) (z := 625) (rs := [625]) _ _ (by decide) hp hd
  · decide +kernel
  · decide +kernel

theorem test7_2 (e : ℕ) (hp : 0 < e) (hd : 4 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (7^e / 10^j)%10 = 0 := by
  apply hit (w := 2) (z := 1) (rs := [1]) _ _ (by decide) hp hd
  · decide +kernel
  · decide +kernel

theorem test9_2 (e : ℕ) (hp : 0 < e) (hd : 10 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (9^e / 10^j)%10 = 0 := by
  apply hit (w := 2) (z := 1) (rs := [1]) _ _ (by decide) hp hd
  · decide +kernel
  · decide +kernel

theorem classified (b e : ℕ) (hp : 0 < e)
    (h : ((b = 2 ∨ b = 8) ∧ (1250 ∣ e ∨ 5^16 ∣ e)) ∨
    (b = 3 ∧ 20 ∣ e) ∨ ((b = 4 ∨ b = 6) ∧ 625 ∣ e) ∨
    ((b = 5 ∨ b = 7) ∧ 4 ∣ e) ∨ (b = 9 ∧ 10 ∣ e)) : ∃ j : ℕ, j < 17 ∧ (b^e / 10^j)%10 = 0 := by
  rcases h with ⟨hb,h⟩|⟨rfl,h⟩|⟨hb,h⟩|⟨hb,h⟩|⟨rfl,h⟩
  · rcases hb with rfl|rfl <;> rcases h with hd|hd
    · exact test2_5 e hp hd
    · exact test2_17 e hp hd
    · exact test8_5 e hp hd
    · exact test8_17 e hp hd
  · exact test3_2 e hp h
  · rcases hb with rfl|rfl
    · exact test4_5 e hp h
    · exact test6_5 e hp h
  · rcases hb with rfl|rfl
    · exact test5_4 e hp h
    · exact test7_2 e hp h
  · exact test9_2 e hp h

theorem stop (b e : ℕ) (hb : 2 ≤ b) (he : 64 ≤ e)
    (h : ((b = 2 ∨ b = 8) ∧ (1250 ∣ e ∨ 5^16 ∣ e)) ∨
    (b = 3 ∧ 20 ∣ e) ∨ ((b = 4 ∨ b = 6) ∧ 625 ∣ e) ∨
    ((b = 5 ∨ b = 7) ∧ 4 ∣ e) ∨ (b = 9 ∧ 10 ∣ e)) : (Nat.digits 10 (b^e)).reverse.tail.prod = 0 := by
  obtain ⟨j,hj,hd⟩ := classified b e (by omega) h
  apply zero_digit _ _ _ hd
  calc
    10^(j+1) ≤ (10:ℕ)^17 := Nat.pow_le_pow_right (by decide) hj
    _ ≤ 2^64 := by decide +kernel
    _ ≤ 2^e := Nat.pow_le_pow_right (by decide) he
    _ ≤ b^e := Nat.pow_le_pow_left hb e

theorem canonical (b i j k l : ℕ) (hb : 2 ≤ b) (hb' : b ≤ 9) :
    ∃ c i' j' : ℕ, (c=2 ∨ c=3 ∨ c=5 ∨ c=6 ∨ c=7) ∧
      2^i*3^j*5^k*7^l ≤ 2^i'*3^j'*5^k*7^l ∧
      b^(2^i*3^j*5^k*7^l) = c^(2^i'*3^j'*5^k*7^l) := by
  by_cases h : b = 4
  · subst b
    refine ⟨2,i+1,j,by omega,?_⟩
    rw [show 2^(i+1)*3^j*5^k*7^l = 2*(2^i*3^j*5^k*7^l) by rw [pow_succ]; ring]
    exact ⟨by omega, by rw [pow_mul (2:ℕ) 2] <;> rfl⟩
  by_cases g : b = 8
  · subst b
    refine ⟨2,i,j+1,by omega,?_⟩
    rw [show 2^i*3^(j+1)*5^k*7^l = 3*(2^i*3^j*5^k*7^l) by rw [pow_succ]; ring]
    exact ⟨by omega, by rw [pow_mul (2:ℕ) 3] <;> rfl⟩
  by_cases f : b = 9
  · subst b
    refine ⟨3,i+1,j,by omega,?_⟩
    rw [show 2^(i+1)*3^j*5^k*7^l = 2*(2^i*3^j*5^k*7^l) by rw [pow_succ]; ring]
    exact ⟨by omega, by rw [pow_mul (3:ℕ) 2] <;> rfl⟩
  exact ⟨b,i,j,by omega,le_rfl,rfl⟩


theorem factor_count (p : ℕ) (L : List ℕ) :
    p ^ (L.filter (fun a => decide (p ∣ a))).length ∣ L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases hp : p ∣ a
    · simpa [List.filter_cons, hp, pow_succ'] using Nat.mul_dvd_mul hp ih
    · simpa [List.filter_cons, hp] using dvd_mul_of_dvd_right ih a

theorem sparse_even (L : List ℕ) (h : ¬ 4 ∣ L.prod) :
    (L.filter (fun a => decide (2 ∣ a))).length ≤ 1 ∧
    (∀ a ∈ L, ¬ 4 ∣ a) := by
  constructor
  · by_contra! hk
    apply h
    exact dvd_trans (pow_dvd_pow 2 hk) (factor_count 2 L)
  · intro a ha hd
    exact h (dvd_trans hd (List.dvd_prod ha))

theorem sparse_five (L : List ℕ) (h : 4 ∣ L.prod) (hn : ¬ 2500 ∣ L.prod) :
    (L.filter (fun a => decide (5 ∣ a))).length ≤ 3 := by
  by_contra! hk
  have hd : 625 ∣ L.prod := dvd_trans (pow_dvd_pow 5 hk) (factor_count 5 L)
  exact hn ((show Nat.Coprime 4 625 by decide).mul_dvd_of_dvd_of_dvd h hd)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a175403_R2.H3 := by
  rintro ⟨E,evenTail⟩ ⟨F,fiveTail⟩
  let B := max E F
  refine ⟨max B 64,?_⟩
  intro b i j k l hb hb' _ e u v high
  obtain ⟨c,I,J,base,le,eq⟩ := canonical b i j k l hb hb'
  let f := 2^I*3^J*5^k*7^l
  have hc : 2 ≤ c := by omega
  change e ≤ f at le
  change b^e = c^f at eq
  have highf : max B 64 < f := lt_of_lt_of_le high le
  let t := (Nat.digits 10 (c^f)).reverse.tail.prod
  dsimp only [v,u]
  rw [eq]
  by_cases first : (((c = 2 ∨ c = 8) ∧ (1250 ∣ f ∨ 5^16 ∣ f)) ∨
    (c = 3 ∧ 20 ∣ f) ∨ ((c = 4 ∨ c = 6) ∧ 625 ∣ f) ∨
    ((c = 5 ∨ c = 7) ∧ 4 ∣ f) ∨ (c = 9 ∧ 10 ∣ f))
  · left
    left
    rw [stop c f hc (le_trans (le_max_right _ _) highf.le) first]
    exact Nat.zero_le _
  by_cases small : t ≤ max B 64
  · exact Or.inl (Or.inl small)
  by_cases div : 2500 ∣ t
  · exact Or.inl (Or.inr div)
  obtain ⟨d,hd,stepEq⟩ := OMA.R_oeis_a175403_R2.power (c^f)
  change step (c^f) = d^t at stepEq
  right
  rw [stepEq]
  have ts : max B 64 < t := Nat.lt_of_not_le small
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) ts
  by_cases low : d < 2
  · have tiny : d^t = 0 ∨ d^t = 1 := by
      rcases (show d = 0 ∨ d = 1 by omega) with h|h
      · left; rw [h,zero_pow ht.ne']
      · right; rw [h,one_pow]
    have r : (Nat.digits 10 (d^t)).reverse.tail.prod = 1 := by
      rcases tiny with h|h <;> rw [h] <;> decide +kernel
    exact Or.inl (by rw [r]; exact le_trans (by decide : 1 ≤ 64) (le_max_right _ _))
  by_cases second : (((d = 2 ∨ d = 8) ∧ (1250 ∣ t ∨ 5^16 ∣ t)) ∨
    (d = 3 ∧ 20 ∣ t) ∨ ((d = 4 ∨ d = 6) ∧ 625 ∣ t) ∨
    ((d = 5 ∨ d = 7) ∧ 4 ∣ t) ∨ (d = 9 ∧ 10 ∣ t))
  · left
    rw [stop d t (Nat.le_of_not_lt low) (le_trans (le_max_right _ _) ts.le) second]
    exact Nat.zero_le _
  have ef : B < f := lt_of_le_of_lt (le_max_left _ _) highf
  have et : B < t := lt_of_le_of_lt (le_max_left _ _) ts
  by_cases four : 4 ∣ t
  · have ne5 : d ≠ 5 := fun h => second (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl h, four⟩))))
    have ne7 : d ≠ 7 := fun h => second (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr h, four⟩))))
    have cnt := sparse_five (Nat.digits 10 (c^f)).reverse.tail four div
    rcases fiveTail c I J k l base (by change F < f; unfold B at ef; omega)
      (by change F < t; unfold B at et; omega) div four cnt first d (by omega) hd ne5 ne7 stepEq second with x|x
    · exact Or.inl (le_trans x (le_trans (le_max_right E F) (le_max_left B 64)))
    · exact Or.inr x
  · obtain ⟨cnt,none⟩ := sparse_even (Nat.digits 10 (c^f)).reverse.tail four
    rcases evenTail c I J k l base (by change E < f; unfold B at ef; omega)
      (by change E < t; unfold B at et; omega) div four cnt none first d (by omega) hd stepEq second with x|x
    · exact Or.inl (le_trans x (le_trans (le_max_left E F) (le_max_left B 64)))
    · exact Or.inr x

end OMA.R_oeis_a175403_R2_H3_R1
