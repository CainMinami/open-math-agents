import OMAReductions.R_oeis_a000720_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a000720.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a000720.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ x y : ℕ, 375 < x → x ≤ 450 → 424 ≤ x → x + 1 < y → y ≤ x ^ 2 → 180000 < x + y →     x % 2 = 0 → y % 2 = 1 → Nat.Prime (x + 1) → Nat.Prime (x + y) →     Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

namespace A000720Window

-- 最初の値から連続するwidth個のうち、k以下のどの素数でも割れない数を数える。
private def sift (first k width : ℕ) : ℕ :=
  Nat.count (fun i => Nat.gcd (first + i) k.factorial = 1) width

-- 21から424までは、20以下の素因数がなければ素数である。
private lemma base : 82 ≤ Nat.primeCounting 424 := by
  have small : Nat.count Nat.Prime 21 = 8 := by decide +kernel
  have rest : sift 21 20 404 = 74 := by decide +kernel
  have h : sift 21 20 404 ≤ Nat.count (fun i => (21 + i).Prime) 404 := by
    apply Nat.count_mono_left
    intro i hi hg
    have hf : 20 < (21 + i).minFac :=
      (Nat.coprime_factorial_iff (m := 21 + i) (by omega)).mp hg
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (show 0 < 21 + i by omega) hn
    have hlow := Nat.pow_le_pow_left (show 21 ≤ (21 + i).minFac from hf) 2
    omega
  change 82 ≤ Nat.count Nat.Prime (21 + 404)
  rw [Nat.count_add, small]
  omega

-- 160刻みの始点から609個を見ると、許される各区間がどれかに収まる。
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma windows (j : ℕ) (hj : j < 12) :
    ∀ i : Fin 12, sift (160 * (1122 + 12*j + i.val) + 1) 97 609 ≤ 82 := by
  interval_cases j <;> decide +kernel

private lemma bound (b : ℕ) (lo : 1122 ≤ b) (hi : b ≤ 1265) :
    Nat.primeCounting (160*b + 609) ≤ Nat.primeCounting (160*b) + 82 := by
  have hw := windows ((b - 1122) / 12) (by omega)
    ⟨(b - 1122) % 12, by omega⟩
  change sift (160 * (1122 + 12 * ((b - 1122) / 12) + (b - 1122) % 12) + 1) 97 609 ≤ 82 at hw
  rw [show 1122 + 12 * ((b - 1122) / 12) + (b - 1122) % 12 = b by omega] at hw
  have h : Nat.count (fun i => (160*b + 1 + i).Prime) 609 ≤ sift (160*b + 1) 97 609 := by
    apply Nat.count_mono_left
    intro i _ hp
    exact hp.coprime_factorial_of_lt (by omega)
  change Nat.count Nat.Prime (160*b + 609 + 1) ≤ Nat.count Nat.Prime (160*b + 1) + 82
  rw [show 160*b + 609 + 1 = 160*b + 1 + 609 by omega, Nat.count_add]
  exact Nat.add_le_add_left (h.trans hw) _

private theorem estimate (x y : ℕ) (hx : 424 ≤ x) (hu : x ≤ 450)
    (hy : y ≤ x ^ 2) (hxy : 180000 < x + y) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy' := hy.trans (Nat.pow_le_pow_left hu 2)
  have h := bound (y / 160) (by omega) (by omega)
  have ht := Nat.monotone_primeCounting (show x + y ≤ 160 * (y / 160) + 609 by omega)
  have hb := Nat.monotone_primeCounting (show 160 * (y / 160) ≤ y by omega)
  have hx' := base.trans (Nat.monotone_primeCounting hx)
  omega

end A000720Window

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x y _ hu hx _ hy hxy _ _ _ _
  exact A000720Window.estimate x y hx hu hy hxy
