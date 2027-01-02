import OMAStatements.S_oeis_a088126

-- Credit: @djinyus
-- Source: https://oeis.org/A088126 (Amarnath Murthy, David Wasserman)
-- Credit: @Loungeless for the generating function approach in note #3219984
-- Source: https://lefttosolve.com/p/oeis-a088126

/-!
Put t = x - 1. Multiplying the square test by t^4 gives a generalized
Pell equation Y^2 = A Z^2 + B with the same B = t(t^3 - 8(t+1))
in all degrees. For x ≥ 5 the remainder B is positive and less than
t^4, while A Z^2 ≥ t^8. Thus a square A cannot work. We also impose
a local obstruction independent of the large powers, from x ≡ 1 mod t.
For example at n = 4 it excludes every x ≡ 1 mod 3, since 161 ≡ 2.
The small inputs x = 1, 2, 3, 4 are checked separately in the kernel.
-/

namespace OMA.R_oeis_a088126_R2
open OMA.S_oeis_a088126

/-- Even degrees, for which the coefficient contains an extra factor t+1. -/
def H1 : Prop :=
  ∀ n t : ℕ, 4 ≤ n → n ≤ 104 → n ∉ ({8, 20, 34} : Finset ℕ) →
    n % 2 = 0 → 4 ≤ t →
    let A := t * (t+1) * (n^2*t^2 + n*t*(t-2) + 2)
    let Z := 2 * (t+1)^((n+1)/2)
    (∃ r < t, r^2 ≡ 8 * f n 1 + 1 [MOD t]) →
    (∀ a : ℕ, a^2 ≠ A) →
    ∀ Y : ℕ, t^2 ∣ Y → Y^2 ≠ A*Z^2 + t*(t^3-8*(t+1))

/-- Odd degrees, for which the power n+1 is already even. -/
def H2 : Prop :=
  ∀ n t : ℕ, 4 ≤ n → n ≤ 104 → n % 2 = 1 → 4 ≤ t →
    let A := t * (n^2*t^2 + n*t*(t-2) + 2)
    let Z := 2 * (t+1)^((n+1)/2)
    (∃ r < t, r^2 ≡ 8 * f n 1 + 1 [MOD t]) →
    (∀ a : ℕ, a^2 ≠ A) →
    ∀ Y : ℕ, t^2 ∣ Y → Y^2 ≠ A*Z^2 + t*(t^3-8*(t+1))

lemma step (n x : ℕ) : f (n+1) x = f n x + (n+1)*(n+2)/2*x^(n+1) := by
  unfold f
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]

lemma formula (n t : ℕ) (ht : 4 ≤ t) :
    t^3 * (8*f n (t+1)+1) + 8*(t+1) =
    t^3 + 4*(t+1)^(n+1)*(n^2*t^2 + n*t*(t-2) + 2) := by
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = u + 2 := ⟨t-2, by omega⟩
  rw [Nat.add_sub_cancel]
  induction n with
  | zero =>
    rw [show f 0 (u+2+1) = 0 by simp [f]]
    ring
  | succ n ih =>
    rw [step, pow_succ (u+2+1) (n+1)]
    have he := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (n+1))
    change 2 * ((n+1)*(n+2)/2) = (n+1)*(n+2) at he
    linear_combination ih + 4*(u+2)^3*(u+2+1)^(n+1)*he

lemma local_test (n t y : ℕ) (ht : 4 ≤ t) (hy : y^2 = 8*f n (t+1)+1) :
    ∃ r < t, r^2 ≡ 8*f n 1 + 1 [MOD t] := by
  have hc : t+1 ≡ 1 [MOD t] := by simp [Nat.ModEq]
  have h : f n (t+1) ≡ f n 1 [MOD t] := by
    clear hy
    induction n with
    | zero => simp [f, Nat.ModEq]
    | succ n ih =>
      rw [step, step]
      exact ih.add ((hc.pow _).mul_left _)
  refine ⟨y % t, Nat.mod_lt _ (by omega), ((Nat.mod_modEq y t).pow 2).trans ?_⟩
  rw [hy]
  exact (h.mul_left 8).add_right 1

lemma gap (A Z Y B t : ℕ) (h : Y^2 = A*Z^2+B) (hp : 0 < B)
    (hs : B < t^4) (hl : t^8 ≤ A*Z^2) : ∀ a : ℕ, a^2 ≠ A := by
  rintro a rfl
  rw [← mul_pow] at h hl
  have lt : a*Z < Y := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have b : t^4 ≤ a*Z := by
    by_contra! hb
    have g := Nat.pow_le_pow_left (show a*Z+1 ≤ t^4 by omega) 2
    rw [← pow_mul] at g
    change (a*Z+1)^2 ≤ t^8 at g
    have strict : (a*Z)^2 < (a*Z+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    exact (Nat.not_lt_of_le (g.trans hl)) strict
  have := Nat.pow_le_pow_left (show a*Z+1 ≤ Y by omega) 2
  nlinarith

set_option maxHeartbeats 3000000 in
lemma small_check : (List.range 105).all (fun n =>
    decide (n ∈ [0,1,2,3,8,20,34]) || (List.range 4).all fun j =>
      let v := 8 * f n (j+1) + 1
      Nat.sqrt v ^ 2 != v) = true := by decide +kernel

lemma small (n t y : ℕ) (hn : n ≤ 104) (lo : 4 ≤ n)
    (ex : n ∉ ({8,20,34} : Finset ℕ)) (ht : t < 4) (hy : y^2 = 8*f n (t+1)+1) : False := by
  have h := List.all_eq_true.mp small_check n (List.mem_range.mpr (by omega))
  have no : n ∉ [0,1,2,3,8,20,34] := by
    simp at ex ⊢
    omega
  simp only [no, decide_false, Bool.false_or] at h
  have bad := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp [← hy, Nat.sqrt_eq'] at bad

lemma pell (n t y A : ℕ) (hn : 4 ≤ n) (ht : 4 ≤ t)
    (hy : y^2 = 8*f n (t+1)+1)
    (hA : A * (2*(t+1)^((n+1)/2))^2 =
      4*t*(t+1)^(n+1)*(n^2*t^2 + n*t*(t-2) + 2)) :
    (∀ a : ℕ, a^2 ≠ A) ∧
    (t^2*y)^2 = A*(2*(t+1)^((n+1)/2))^2 + t*(t^3-8*(t+1)) := by
  have pos : 8*(t+1) < t^3 := by
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = u + 4 := ⟨t-4, by omega⟩
    nlinarith [Nat.zero_le (u^3)]
  have eq : (t^2*y)^2 = A*(2*(t+1)^((n+1)/2))^2 + t*(t^3-8*(t+1)) := by
    apply Nat.add_right_cancel (m := t*(8*(t+1)))
    rw [add_assoc, ← Nat.mul_add, Nat.sub_add_cancel pos.le, hA, mul_pow, hy]
    linear_combination t * formula n t ht
  refine ⟨gap _ _ _ _ t eq (Nat.mul_pos (by omega) (by omega)) ?_ ?_, eq⟩
  · calc
      _ < t*t^3 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = t^4 := by ring
  · rw [hA]
    have b : t^5 ≤ (t+1)^(n+1) :=
      (Nat.pow_le_pow_left (by omega : t ≤ t+1) 5).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have c : t^2 ≤ n^2*t^2 + n*t*(t-2) + 2 := by
      have g : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
      have z := Nat.mul_le_mul_right (t^2) g
      rw [one_mul] at z
      omega
    calc
      t^8 = t*t^5*t^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) b) c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088126.main := by
  intro he ho n hn hex x hx h
  obtain ⟨m, hm⟩ := h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  rw [Finset.mem_Icc] at hn
  simp at hex
  have lo : 4 ≤ n := by omega
  have ex : n ∉ ({8,20,34} : Finset ℕ) := by simp; omega
  have hy : (2*m+1)^2 = 8*f n (t+1)+1 := by
    linear_combination 4 * hm.symm
  by_cases ht : t < 4
  · exact small n t _ hn.2 lo ex ht hy
  have ht' : 4 ≤ t := by omega
  have loc := local_test n t _ ht' hy
  rcases Nat.mod_two_eq_zero_or_one n with ev | od
  · have hA : (t*(t+1)*(n^2*t^2+n*t*(t-2)+2)) * (2*(t+1)^((n+1)/2))^2 =
        4*t*(t+1)^(n+1)*(n^2*t^2+n*t*(t-2)+2) := by
      rw [mul_pow, ← pow_mul, show (n+1)/2*2 = n by omega, pow_succ (t+1) n]
      ring
    obtain ⟨ns, eq⟩ := pell n t _ _ lo ht' hy hA
    exact he n t lo hn.2 ex ev ht' loc ns _ (dvd_mul_right _ _) eq
  · have hA : (t*(n^2*t^2+n*t*(t-2)+2)) * (2*(t+1)^((n+1)/2))^2 =
        4*t*(t+1)^(n+1)*(n^2*t^2+n*t*(t-2)+2) := by
      rw [mul_pow, ← pow_mul, show (n+1)/2*2 = n+1 by omega]
      ring
    obtain ⟨ns, eq⟩ := pell n t _ _ lo ht' hy hA
    exact ho n t lo hn.2 od ht' loc ns _ (dvd_mul_right _ _) eq

end OMA.R_oeis_a088126_R2
