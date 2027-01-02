import OMAStatements.S_oeis_a203518_c2
open OMA.S_oeis_a203518_c2

/- 每行只保留模 11^800 的余数。分块乘积非零保证各行余数非零，
   因而每行真实乘积与其余数的 11 进赋值相同。 -/
def fp : ℕ → ℕ × ℕ := Nat.rec (1,2) (fun _ p => (p.2, p.1 + p.2))
def m : ℕ := 11^800
def row (x : ℕ) : ℕ → ℕ :=
  Nat.rec 1 (fun i r => Nat.mod (Nat.mul r (Nat.add (fp i).1 x)) m)
def ar (j : ℕ) := ∏ i ∈ Finset.range j, (Nat.fib (i+2) + Nat.fib (j+2))
def ra (j : ℕ) := row (fp j).1 j
def fac : ℕ → ℕ := Nat.rec 1 (fun i r => Nat.mul (Nat.succ i) r)
def rs (j : ℕ) := Nat.mod (fac j) m
def block (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  Nat.rec 1 (fun i r => Nat.mul r (f (Nat.add s i)))

lemma fp_ok (i : ℕ) : fp i = (Nat.fib (i+2), Nat.fib (i+3)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change ((fp i).2, (fp i).1 + (fp i).2) = _
    rw [ih, Nat.fib_add_two (n := i+2)]

set_option maxRecDepth 20000 in
lemma ra_ok (j : ℕ) : ra j = ar j % m := by
  unfold ra ar
  rw [fp_ok]
  generalize Nat.fib (j+2) = x
  change row x j = _
  induction j with
  | zero => simp [row]; rfl
  | succ i ih =>
    change (row x i * ((fp i).1 + x)) % m = _
    rw [ih, fp_ok, Finset.prod_range_succ, Nat.mod_mul_mod]

lemma rs_ok (j : ℕ) : rs j = j.factorial % m := by
  suffices fac j = j.factorial by rw [rs, this]; rfl
  induction j with
  | zero => rfl
  | succ i ih =>
    change (i+1) * fac i = _
    rw [ih, Nat.factorial_succ]

def val (x : ℕ) := x.factorization 11
lemma prime11 : Nat.Prime 11 := by decide

lemma vmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    val (x*y) = val x + val y := by
  simp [val, Nat.factorization_mul hx hy]

lemma reduce_val (x : ℕ) (h : x % m ≠ 0) : x ≠ 0 ∧ val x = val (x % m) := by
  have hx : x ≠ 0 := by intro e; simp [e] at h
  have lt : val x < 800 := by
    exact lt_of_not_ge fun l => h (Nat.dvd_iff_mod_eq_zero.mp
      ((prime11.pow_dvd_iff_le_factorization hx).mpr l))
  have eq (k : ℕ) (hk : k ≤ 800) : k ≤ val (x % m) ↔ k ≤ val x := by
    exact (prime11.pow_dvd_iff_le_factorization h).symm.trans
      (((Nat.mod_modEq x m).dvd_iff (Nat.pow_dvd_pow 11 hk)).trans
        (prime11.pow_dvd_iff_le_factorization hx))
  exact ⟨hx, le_antisymm ((eq _ lt.le).mpr le_rfl)
    (Nat.le_of_not_gt fun h' => Nat.not_succ_le_self _ ((eq _ lt).mp h'))⟩

def preProd (g : ℕ → ℕ) (n : ℕ) := ∏ i ∈ Finset.range n, g i
lemma advance {f g : ℕ → ℕ} (hf : ∀ i, f i = g i % m) {s n : ℕ}
    (hs : preProd g s ≠ 0) (hn : block f s n ≠ 0) :
    preProd g (s+n) ≠ 0 ∧ val (preProd g (s+n)) = val (preProd g s) + val (block f s n) := by
  induction n with
  | zero => simp [block, hs, val]
  | succ n ih =>
    change block f s n * f (s+n) ≠ 0 at hn
    obtain ⟨hb, ht⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨hp, he⟩ := ih hb
    have hv := reduce_val (g (s+n)) (by rw [← hf]; exact ht)
    have e : preProd g (s+n.succ) = preProd g (s+n) * g (s+n) :=
      Finset.prod_range_succ _ _
    rw [e]
    refine ⟨mul_ne_zero hp hv.1, ?_⟩
    change _ = _ + val (block f s n * f (s+n))
    rw [vmul hp hv.1, he, vmul hb ht, hv.2, ← hf, add_assoc]

def bounds (s u l : ℕ) := preProd ar s ≠ 0 ∧ preProd Nat.factorial s ≠ 0 ∧
  val (preProd ar s) ≤ u ∧ l ≤ val (preProd Nat.factorial s)

lemma step {s u l : ℕ} (n x y : ℕ) (h : bounds s u l)
    (ha : block ra s n % 11^(x+1) ≠ 0)
    (hs : block rs s n ≠ 0 ∧ block rs s n % 11^y = 0) :
    bounds (s+n) (u+x) (l+y) := by
  have hz : block ra s n ≠ 0 := by intro e; simp [e] at ha
  obtain ⟨pa, ea⟩ := advance ra_ok h.1 hz
  obtain ⟨ps, es⟩ := advance rs_ok h.2.1 hs.1
  refine ⟨pa, ps, ?_, ?_⟩
  · rw [ea]
    exact Nat.add_le_add h.2.2.1 (Nat.le_of_not_gt fun e =>
      ha (Nat.dvd_iff_mod_eq_zero.mp ((prime11.pow_dvd_iff_le_factorization hz).mpr e)))
  · rw [es]
    exact Nat.add_le_add h.2.2.2 ((prime11.pow_dvd_iff_le_factorization hs.1).mp
      (Nat.dvd_iff_mod_eq_zero.mpr hs.2))

lemma start : bounds 0 0 0 := by simp [bounds, preProd, val]

/- 每块分别验证 Fibonacci 和式乘积的赋值上界与阶乘乘积的赋值下界。 -/
lemma b48 : bounds 48 106 82 :=
  step 48 106 82 start (by decide +kernel) (by decide +kernel)

lemma b96 : bounds 96 426 372 :=
  step 48 320 290 b48 (by decide +kernel) (by decide +kernel)

lemma b144 : bounds 144 989 894 :=
  step 48 563 522 b96 (by decide +kernel) (by decide +kernel)

lemma b192 : bounds 192 1792 1652 :=
  step 48 803 758 b144 (by decide +kernel) (by decide +kernel)

lemma b240 : bounds 240 2827 2618 :=
  step 48 1035 966 b192 (by decide +kernel) (by decide +kernel)

lemma b288 : bounds 288 4066 3840 :=
  step 48 1239 1222 b240 (by decide +kernel) (by decide +kernel)

lemma b336 : bounds 336 5461 5274 :=
  step 48 1395 1434 b288 (by decide +kernel) (by decide +kernel)

lemma b384 : bounds 384 7173 6937 :=
  step 48 1712 1663 b336 (by decide +kernel) (by decide +kernel)

lemma b432 : bounds 432 9139 8838 :=
  step 48 1966 1901 b384 (by decide +kernel) (by decide +kernel)

lemma b480 : bounds 480 11329 10948 :=
  step 48 2190 2110 b432 (by decide +kernel) (by decide +kernel)

lemma b528 : bounds 528 13704 13310 :=
  step 48 2375 2362 b480 (by decide +kernel) (by decide +kernel)

lemma b576 : bounds 576 16169 15888 :=
  step 48 2465 2578 b528 (by decide +kernel) (by decide +kernel)

lemma b624 : bounds 624 19055 18693 :=
  step 48 2886 2805 b576 (by decide +kernel) (by decide +kernel)

lemma b672 : bounds 672 22192 21736 :=
  step 48 3137 3043 b624 (by decide +kernel) (by decide +kernel)

lemma b720 : bounds 720 25561 24990 :=
  step 48 3369 3254 b672 (by decide +kernel) (by decide +kernel)

lemma b768 : bounds 768 29094 28494 :=
  step 48 3533 3504 b720 (by decide +kernel) (by decide +kernel)

lemma b816 : bounds 816 32658 32214 :=
  step 48 3564 3720 b768 (by decide +kernel) (by decide +kernel)

lemma b864 : bounds 864 36718 36161 :=
  step 48 4060 3947 b816 (by decide +kernel) (by decide +kernel)

lemma b912 : bounds 912 41007 40347 :=
  step 48 4289 4186 b864 (by decide +kernel) (by decide +kernel)

lemma b960 : bounds 960 45535 44744 :=
  step 48 4528 4397 b912 (by decide +kernel) (by decide +kernel)

lemma b1008 : bounds 1008 50192 49390 :=
  step 48 4657 4646 b960 (by decide +kernel) (by decide +kernel)

lemma b1056 : bounds 1056 54839 54252 :=
  step 48 4647 4862 b1008 (by decide +kernel) (by decide +kernel)

lemma b1104 : bounds 1104 60056 59341 :=
  step 48 5217 5089 b1056 (by decide +kernel) (by decide +kernel)

lemma b1152 : bounds 1152 65500 64671 :=
  step 48 5444 5330 b1104 (by decide +kernel) (by decide +kernel)

lemma b1200 : bounds 1200 71195 70210 :=
  step 48 5695 5539 b1152 (by decide +kernel) (by decide +kernel)

lemma b1248 : bounds 1248 76970 75998 :=
  step 48 5775 5788 b1200 (by decide +kernel) (by decide +kernel)

lemma b1296 : bounds 1296 82696 82004 :=
  step 48 5726 6006 b1248 (by decide +kernel) (by decide +kernel)

lemma b1344 : bounds 1344 89064 88246 :=
  step 48 6368 6242 b1296 (by decide +kernel) (by decide +kernel)

lemma b1392 : bounds 1392 95671 94768 :=
  step 48 6607 6522 b1344 (by decide +kernel) (by decide +kernel)

lemma b1440 : bounds 1440 102517 101498 :=
  step 48 6846 6730 b1392 (by decide +kernel) (by decide +kernel)

lemma b1488 : bounds 1488 109429 108475 :=
  step 48 6912 6977 b1440 (by decide +kernel) (by decide +kernel)

lemma b1536 : bounds 1536 116235 115673 :=
  step 48 6806 7198 b1488 (by decide +kernel) (by decide +kernel)

lemma b1584 : bounds 1584 123751 123090 :=
  step 48 7516 7417 b1536 (by decide +kernel) (by decide +kernel)

lemma b1632 : bounds 1632 131519 130756 :=
  step 48 7768 7666 b1584 (by decide +kernel) (by decide +kernel)

lemma b1680 : bounds 1680 139516 138630 :=
  step 48 7997 7874 b1632 (by decide +kernel) (by decide +kernel)

lemma b1728 : bounds 1728 147560 146747 :=
  step 48 8044 8117 b1680 (by decide +kernel) (by decide +kernel)

lemma b1776 : bounds 1776 155435 155089 :=
  step 48 7875 8342 b1728 (by decide +kernel) (by decide +kernel)

lemma b1824 : bounds 1824 164120 163648 :=
  step 48 8685 8559 b1776 (by decide +kernel) (by decide +kernel)

lemma b1872 : bounds 1872 173063 172456 :=
  step 48 8943 8808 b1824 (by decide +kernel) (by decide +kernel)

lemma b1920 : bounds 1920 182236 181474 :=
  step 48 9173 9018 b1872 (by decide +kernel) (by decide +kernel)

lemma b1968 : bounds 1968 191448 190732 :=
  step 48 9212 9258 b1920 (by decide +kernel) (by decide +kernel)

lemma b2016 : bounds 2016 200424 200217 :=
  step 48 8976 9485 b1968 (by decide +kernel) (by decide +kernel)

lemma b2064 : bounds 2064 210283 209918 :=
  step 48 9859 9701 b2016 (by decide +kernel) (by decide +kernel)

lemma b2112 : bounds 2112 220381 219868 :=
  step 48 10098 9950 b2064 (by decide +kernel) (by decide +kernel)

lemma b2160 : bounds 2160 230712 230030 :=
  step 48 10331 10162 b2112 (by decide +kernel) (by decide +kernel)

lemma b2208 : bounds 2208 241043 240430 :=
  step 48 10331 10400 b2160 (by decide +kernel) (by decide +kernel)

lemma b2256 : bounds 2256 251095 251057 :=
  step 48 10052 10627 b2208 (by decide +kernel) (by decide +kernel)

lemma b2304 : bounds 2304 262124 261900 :=
  step 48 11029 10843 b2256 (by decide +kernel) (by decide +kernel)

lemma b2326 : bounds 2326 266954 266959 :=
  step 22 4830 5059 b2304 (by decide +kernel) (by decide +kernel)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203518_c2.main) := by
  intro h
  obtain ⟨ha, hs, hu, hl⟩ := b2326
  have le : val (preProd Nat.factorial 2326) ≤ val (preProd ar 2326) :=
    ((Nat.factorization_le_iff_dvd hs ha).mpr (h 2326 (by decide))) 11
  exact (by decide : ¬ (266959 ≤ (266954 : ℕ))) (hl.trans (le.trans hu))
