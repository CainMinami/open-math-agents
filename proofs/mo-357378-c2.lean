import OMAStatements.S_mo_357378_c2

/-!
令 (2 + √3)ⁿ = X n + Y n · √3。核心是证明 Y n 为平方时 n 只能为 0、1、2。

* 对奇数 a、b，二次互反律与 Pell 加法公式给出 (Y a | Y b) = (a | b)。
  取模奇素数 p 的二次非剩余为分子，便排除了 Y p 为平方的可能。
* 取 n 的最大素因子 p。若 p > 3，Y p 的一切素因子都大于 p，
  故与 n / p 互素。利用 Pell 项的同余式，Y n 为平方会迫使 Y p 也为平方。
  若 p = 3 或 2，则分别考察 Y 3 的因子 5 或 Y 4 的因子 7。
* 原方程中若 3 ∣ a，写 a = 3b，可得 b 和 3b² + 1 都是平方。
  于是 b 是上述 Pell 序列中的平方项。其余情形用相邻平方的间距解决。
-/

namespace Cohn
open Pell
open scoped NumberTheorySymbols

private theorem two : 1 < (2 : ℕ) := by decide
private abbrev X := xn two
private abbrev Y := yn two

private lemma yodd {n : ℕ} (h : Odd n) : Odd (Y n) :=
  Nat.odd_iff.mpr (Eq.trans (yn_modEq_two two n) (Nat.odd_iff.mp h))

private lemma yfour {n : ℕ} (h : Odd n) : Y n % 4 = n % 4 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega]
    have e : Y (2*k+1+2) + Y (2*k+1) = 4 * Y (2*k+1+1) :=
      yn_succ_succ two _
    omega

private lemma ysum (m j : ℕ) (h : j ≤ m) :
    (Y (m+j) : ℤ) + Y (m-j) = 2 * Y m * X j := by
  have a : Y (m+j) = X m * Y j + Y m * X j := yn_add two m j
  have b : (Y (m-j) : ℤ) = X j * (Y m : ℤ) - X m * (Y j : ℤ) := yz_sub two h
  rw [a,b]
  push_cast
  ring

private lemma yshift (m j : ℕ) :
    (Y (2*m+j) : ℤ) ≡ Y j [ZMOD (Y m : ℤ)] := by
  have a : Y (m+j+m) = X (m+j) * Y m + Y (m+j) * X m := yn_add two _ _
  have b := ysum (m+j) m (by omega)
  rw [show m+j-m = j by omega, a] at b
  rw [show 2*m+j = m+j+m by omega, a, Int.modEq_iff_dvd]
  push_cast at *
  exact ⟨-2 * (X (m+j) : ℤ), by linarith⟩

private lemma yreflect {m j : ℕ} (h : j ≤ m) :
    (Y (m+j) : ℤ) ≡ -(Y (m-j) : ℤ) [ZMOD (Y m : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-2 * (X j : ℤ), by linarith [ysum m j h]⟩

/- 奇下标的 Jacobi 符号可沿同一个带符号的辗转相除过程计算。 -/
private lemma jac (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    J(Y a | Y b) = J(a | b) := by
  have h₁ := Nat.odd_iff.mp ha
  have h₂ := Nat.odd_iff.mp hb
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp (yodd ha))
          (Nat.odd_iff.mp (yodd hb)),
        ← jacobiSym.quadratic_reciprocity_if h₁ h₂, yfour ha, yfour hb,
        jac b a hb ha]
  · by_cases h : a = 1
    · subst a
      rfl
    have hy : 1 < Y a := lt_of_lt_of_le (by omega) (yn_ge_n two a)
    have diag (n : ℕ) (hn : 1 < n) : J(n | n) = 0 := by
      rw [jacobiSym.mod_left, Int.emod_self, jacobiSym.zero_left hn]
    rw [diag _ hy, diag _ (by omega)]
  · by_cases h : 2*b ≤ a
    · let j := a - 2*b
      have e : a = 2*b+j := by dsimp [j]; omega
      have hj : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
      have modj : (a : ℤ) ≡ j [ZMOD (b : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-2, by omega⟩
      have modY : (Y a : ℤ) ≡ Y j [ZMOD (Y b : ℤ)] := e.symm ▸ yshift b j
      rw [jacobiSym.mod_left' modY, jacobiSym.mod_left' modj, jac j b hj hb]
    · let j := a - b
      have e : a = b+j := by dsimp [j]; omega
      have hj : j ≤ b := by dsimp [j]; omega
      have hr : Odd (b-j) := Nat.odd_iff.mpr (by omega)
      have modj : (a : ℤ) ≡ -(↑(b-j) : ℤ) [ZMOD (b : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-2, by omega⟩
      have modY : (Y a : ℤ) ≡ -(↑(Y (b-j)) : ℤ) [ZMOD (Y b : ℤ)] :=
        e.symm ▸ yreflect hj
      rw [jacobiSym.mod_left' modY, jacobiSym.mod_left' modj,
        jacobiSym.neg _ (yodd hb), jacobiSym.neg _ hb, jac (b-j) b hr hb,
        ZMod.χ₄_nat_mod_four (Y b), yfour hb, ← ZMod.χ₄_nat_mod_four]
termination_by (a+b, b)
decreasing_by all_goals omega

private lemma prime_nonsq {p : ℕ} (hp : p.Prime) (ho : Odd p) (s : ℕ)
    (hs : Y p = s ^ 2) : False := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact ho.ne_two_of_dvd_nat (dvd_refl _))
  let a := if u.val % 2 = 1 then u.val else u.val + p
  have ha : Odd a := by
    rw [Nat.odd_iff]
    have := Nat.odd_iff.mp ho
    dsimp [a]; split <;> omega
  have he : (a : ZMod p) = u := by
    dsimp [a]; split <;> simp
  have hn : J(a | p) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff', he]
    exact hu
  rw [← jac a p ha ho, hs, jacobiSym.pow_right] at hn
  nlinarith [sq_nonneg (J(Y a | s))]

private lemma ythree (n : ℕ) (h : 3 ∣ Y n) : 3 ∣ n := by
  by_cases hn : n < 6
  · interval_cases n <;> first | decide | exact absurd h (by decide)
  have e := Int.natCast_modEq_iff.mp (yshift 3 (n-6))
  rw [show 2*3+(n-6) = n by omega] at e
  have hm := e.of_dvd (show 3 ∣ Y 3 by decide)
  have hd := ythree (n-6) (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans h.modEq_zero_nat))
  omega
termination_by n

private lemma pellPower {K : Type} [Field K] {t : K} (ht : t ^ 2 = 3) (n : ℕ) :
    (2 + t) ^ n = (X n : K) + Y n * t := by
  induction n with
  | zero => simp [X, Y]
  | succ n ih =>
    have ex : X (n+1) = X n * 2 + 3 * Y n := xn_succ two n
    have ey : Y (n+1) = X n + Y n * 2 := yn_succ two n
    rw [pow_succ, ih, ex, ey]
    push_cast
    linear_combination (Y n : K) * ht

/- 若 q 整除 Y p，则在特征 q 中 (2 + √3)² 的阶为 p。
   Frobenius 将 2 + √3 映到它本身或它的逆。 -/
private lemma rank_bound {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hq : q.Prime) (hd : q ∣ Y p) : p < q := by
  have ho := hp.odd_of_ne_two (by omega)
  have h2 : q ≠ 2 := (yodd ho).ne_two_of_dvd_nat hd
  have h3 : q ≠ 3 := by
    rintro rfl
    have := (Nat.dvd_prime hp).mp (ythree p hd)
    omega
  let : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (3 : K) (show 0 < 2 by decide)
  have two_ne : (2 : K) ≠ 0 := by
    have h : ¬ q ∣ 2 := by
      have := hq.two_le
      exact fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    simpa using (mt (CharP.cast_eq_zero_iff K q 2).mp h)
  have three_ne : (3 : K) ≠ 0 := by
    have h : ¬ q ∣ 3 := by
      have := hq.two_le
      exact fun d => by have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
    simpa using (mt (CharP.cast_eq_zero_iff K q 3).mp h)
  have tn : t ≠ 0 := by rintro rfl; simp at ht; exact three_ne ht.symm
  let u := 2 + t
  have inv : u * (2-t) = 1 := by dsimp [u]; linear_combination -ht
  have up : (u ^ 2) ^ p = 1 := by
    have e : u ^ p = (2-t) ^ p := by
      have hn : (-t) ^ 2 = 3 := by simpa using ht
      have hy : (Y p : K) = 0 := (CharP.cast_eq_zero_iff K q _).mpr hd
      dsimp [u]
      rw [sub_eq_add_neg, pellPower ht, pellPower hn, hy]
      simp
    rw [sq, mul_pow]
    exact (congrArg (u ^ p * ·) e).trans (by rw [← mul_pow, inv, one_pow])
  have ord : orderOf (u^2) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one up) with he | he
    · have e := orderOf_eq_one_iff.mp he
      have eq : u = 2-t := by
        calc
          u = u * (u * (2-t)) := by rw [inv, mul_one]
          _ = 2-t := by rw [← mul_assoc, ← sq, e, one_mul]
      exact False.elim ((mul_ne_zero two_ne tn) (by dsimp [u] at eq; linear_combination eq))
    · exact he
  have pq : (2 : K)^q = 2 := by
    simpa [one_add_one_eq_two] using add_pow_char (1:K) 1 q
  have cq : (3 : K)^q = 3 := by
    have e := add_pow_char (2:K) 1 q
    rw [pq, one_pow] at e
    norm_num at e
    exact e
  have ts : (t^q)^2 = t^2 := by rw [← pow_mul, mul_comm, pow_mul, ht, cq]
  have hq2 := hq.two_le
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ts with et | et
  · have e : u ^ q = u := by dsimp [u]; rw [add_pow_char, pq, et]
    have e1 : u ^ (q-1) = 1 := by
      calc
        _ = u ^ (q-1) * (u * (2-t)) := by rw [inv, mul_one]
        _ = 1 := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), e, inv]
    have h : (u^2)^(q-1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, e1, one_pow]
    have d := orderOf_dvd_of_pow_eq_one h
    rw [ord] at d
    have := Nat.le_of_dvd (by omega : 0 < q-1) d
    omega
  · have h : (u^2)^(q+1) = 1 := by
      have e : u^(q+1) = 1 := by
        rw [pow_succ, mul_comm]
        dsimp [u]
        rw [add_pow_char, pq, et, ← sub_eq_add_neg]
        exact inv
      rw [← pow_mul, mul_comm, pow_mul, e, one_pow]
    have d := orderOf_dvd_of_pow_eq_one h
    rw [ord] at d
    have hle := Nat.le_of_dvd (by omega : 0 < q+1) d
    have hop := Nat.odd_iff.mp ho
    have hoq := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
    have hne : p ≠ q := by
      intro he
      rw [← he] at d
      have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_iff_right (dvd_refl p)).mpr d)
      omega
    omega

private lemma sq_factor {a b c : ℕ} (h : a.Coprime b) (e : a*b = c^2) :
    ∃ d : ℕ, a = d^2 := by
  apply exists_eq_pow_of_mul_eq_pow _ e
  change IsUnit (Nat.gcd a b)
  rw [h.gcd_eq_one]
  exact isUnit_one

/- Y (m*k) / Y m 与 k * X m ^ (k-1) 模 Y m 同余。 -/
private lemma descend {m k a b c : ℕ} (hm : 0 < m)
    (h : Y (m*k) = c^2) (decomp : Y m = a*b) (hab : a.Coprime b)
    (hak : a.Coprime k) : ∃ d : ℕ, a = d^2 := by
  obtain ⟨r, hr⟩ := y_mul_dvd two m k
  have pos : Y m ≠ 0 := ne_of_gt (lt_of_lt_of_le hm (yn_ge_n two m))
  have e : r ≡ k * X m ^ (k-1) [MOD Y m] := by
    apply Nat.ModEq.mul_right_cancel' pos
    have hh := (xy_modEq_yn two m k).2
    rw [hr, mul_comm (yn two m) r] at hh
    exact hh.of_dvd (by rw [← sq, pow_succ _ 2]; exact dvd_mul_right _ _)
  have da : a ∣ Y m := ⟨b, decomp⟩
  have co : a.Coprime (X m) :=
    Nat.Coprime.of_dvd_left da (xy_coprime two m).symm
  have har : a.Coprime r := by
    apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one, (e.of_dvd da).gcd_eq]
    exact (hak.mul_right (co.pow_right _)).symm.gcd_eq_one
  apply sq_factor (hab.mul_right har) (c := c)
  rw [← mul_assoc, ← decomp, ← hr]
  exact h

private lemma pell_squares {n s : ℕ} (h : Y n = s^2) :
    n = 0 ∨ n = 1 ∨ n = 2 := by
  by_cases hn : n = 0
  · exact Or.inl hn
  by_cases hn1 : n = 1
  · exact Or.inr (Or.inl hn1)
  obtain ⟨l, hl, dl⟩ := Nat.exists_prime_and_dvd hn1
  have nonempty : n.primeFactors.Nonempty := ⟨l, Nat.mem_primeFactors.mpr ⟨hl, dl, hn⟩⟩
  let p := n.primeFactors.max' nonempty
  obtain ⟨hp, dp, _⟩ := Nat.mem_primeFactors.mp
    (show p ∈ n.primeFactors from Finset.max'_mem _ nonempty)
  have maxp (q : ℕ) (hq : q.Prime) (d : q ∣ n) : q ≤ p :=
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq, d, hn⟩)
  obtain ⟨k, hk⟩ := dp
  have hk' : Y (p*k) = s^2 := hk ▸ h
  have dk : k ∣ n := ⟨p, hk.trans (mul_comm _ _)⟩
  have hmin := hp.two_le
  rcases lt_trichotomy p 3 with h2 | h3 | hgt
  · have ep : p = 2 := by omega
    by_cases h1 : k = 1
    · right; right; rw [hk, ep, h1, mul_one]
    obtain ⟨q, hq, dq⟩ := Nat.exists_prime_and_dvd h1
    have eq : q = 2 := le_antisymm ((maxp q hq (dq.trans dk)).trans ep.le) hq.two_le
    obtain ⟨r, hr⟩ := dq
    have en : n = 4*r := by rw [hk, ep, hr, eq]; ring
    have co : Nat.Coprime 7 r := by
      apply (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
      intro d
      have := maxp 7 (by decide) (d.trans ⟨4, en.trans (mul_comm _ _)⟩)
      omega
    rw [en] at h
    obtain ⟨v, hv⟩ := descend (by decide : 0 < 4) h
      (by decide : Y 4 = 7*8) (by decide) co
    have : v ≤ 2 ∨ 3 ≤ v := by omega
    rcases this with hle | hge <;> nlinarith
  · have co : Nat.Coprime 5 k := by
      apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
      intro d
      have := maxp 5 (by decide) (d.trans dk)
      omega
    rw [h3] at hk'
    obtain ⟨v, hv⟩ := descend (by decide : 0 < 3) hk'
      (by decide : Y 3 = 5*3) (by decide) co
    have : v ≤ 2 ∨ 3 ≤ v := by omega
    rcases this with hle | hge <;> nlinarith
  · have co : (Y p).Coprime k := by
      apply Nat.coprime_of_dvd'
      intro q hq dy d
      exact False.elim ((not_lt.mpr (maxp q hq (d.trans dk))) (rank_bound hp hgt hq dy))
    obtain ⟨v, hv⟩ := descend hp.pos hk' (mul_one (Y p)).symm (by simp) co
    exact (prime_nonsq hp (hp.odd_of_ne_two (by omega)) v hv).elim

private lemma quartic {b t : ℕ} (eq : b * (3*b^2 + 1) = t^2) :
    b = 0 ∨ b = 1 ∨ b = 4 := by
  have co : b.Coprime (3*b^2+1) := by
    apply Nat.coprime_of_dvd'
    intro q _ dq d
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      (dvd_pow dq (by decide : 2 ≠ 0)) 3)).mpr d
  obtain ⟨s, hs⟩ := sq_factor co eq
  obtain ⟨v, hv⟩ := sq_factor co.symm ((mul_comm _ _).trans eq)
  have he : v * v - 3 * b * b = 1 := by
    rw [← sq, ← hv, mul_assoc, ← sq, Nat.add_sub_cancel_left]
  obtain ⟨n, _, hn⟩ := eq_pell two (x := v) (y := b) he
  have hy : Y n = s^2 := hn.symm.trans hs
  rw [hn]
  rcases pell_squares hy with rfl | rfl | rfl <;> decide

private lemma natural_points {a y : ℕ} (h : y^2 = a^3 + 3*a) :
    a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 12 := by
  have prime : Nat.Prime 3 := by decide
  by_cases ha : 3 ∣ a
  · obtain ⟨b, rfl⟩ := ha
    have hy : 3 ∣ y := by
      apply prime.dvd_of_dvd_pow (m := y) (n := 2)
      rw [h]
      exact dvd_add (dvd_pow (dvd_mul_right _ _) (by decide : 3 ≠ 0)) (dvd_mul_right _ _)
    obtain ⟨t, rfl⟩ := hy
    have e : b * (3*b^2 + 1) = t^2 := by nlinarith
    rcases quartic e with rfl | rfl | rfl <;> decide
  · have co : (a^2+3).Coprime a := by
      apply Nat.Coprime.symm
      apply Nat.coprime_of_dvd'
      intro q _ dq d
      have d3 := (Nat.dvd_add_iff_right (dvd_pow dq (by decide : 2 ≠ 0))).mpr d
      exact Nat.dvd_gcd dq d3 |>.trans ((prime.coprime_iff_not_dvd.mpr ha).symm.gcd_eq_one.dvd)
    have e : (a^2+3)*a = y^2 := by rw [h]; ring
    obtain ⟨v, hv⟩ := sq_factor co e
    have hav : a < v := by nlinarith
    have hal : a ≤ 1 := by nlinarith
    omega

private lemma points (a y : ℤ) (h : y ^ 2 = a ^ 3 + 3 * a) :
    a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 12 := by
  have ha : 0 ≤ a := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn (show 0 < a^2+3 by positivity)
    nlinarith [sq_nonneg y]
  have hn : y.natAbs ^ 2 = a.toNat ^ 3 + 3 * a.toNat := by
    zify
    rw [Int.toNat_of_nonneg ha, sq_abs, h]
  have := natural_points hn
  omega

end Cohn

theorem OMA.solution : type_of% @OMA.S_mo_357378_c2.main := by
  constructor
  · intro a y
    constructor
    · intro h
      rcases Cohn.points a y h with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by nlinarith⟩
      · exact Or.inr (Or.inl ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩))
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩) <;> norm_num
  · intro x z
    constructor
    · intro h
      have e : (2*z)^2 = (2*x+1)^3 + 3*(2*x+1) := by linear_combination -4*h
      have := Cohn.points _ _ e
      have hx : x = 0 ∨ x = 1 := by omega
      rcases hx with rfl | rfl
      · exact Or.inl ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩
      · exact Or.inr ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩
    · rintro (⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩) <;> norm_num
