import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R3
import Mathlib

/-
Proof of `FeitThompsonPrimeConjecture.feit_thompson_primes.R3.H2` (Self-Contained Euler-Gauss
Cubic Reciprocity for `3`, eliminating `p = 3`, `q ≡ 23` or `47 (mod 72)`):
- Constructs the Eisenstein ring `EisInt` (`ℤ[ω]`, `ω^2 + ω + 1 = 0`) and a cubic character
  `χ : ZMod A → EisInt` for `A = q ^ 2 + q + 1` prime (`A ≡ 1 mod 3`).
- Proves for the cubic Jacobi sum `J = ∑ x, χ x * χ (1 - x)`:
  1. `J * eConj J = A` (via algebraic bijection `(x, y) ↦ (x / y, (1 - x) / (1 - y))`).
  2. `3 ∣ (J + 1).re` and `3 ∣ (J + 1).im` (via the order-3 Möbius map `T x = (1 - x)⁻¹`
     with fixed points `-q` and `q + 1`).
  3. `2 * J.re - J.im = q - 1` (via elementary Brahmagupta-Fibonacci uniqueness of
     `4 * A = L^2 + 27 * M^2` with `L ≡ 1 (mod 3)`).
- Counts `M3 = #{ (x, y) ∈ (ZMod A)^2 : x, y, 1 - x - y ∈ C_0 }` (solutions to `x + y + z = 1`
  in nonzero cubes) two ways:
  1. By character expansion: `27 * M3 = A^2 + 3 * A + 15 - 4 * (q - 1) =
     27 * (3 * t^4 - 2 * t^3 + 2 * t^2 - t + 1)` where `q = 3 * t - 1`, giving `M3 % 3 = 0`
     when `t % 3 ≠ 0` (`q % 72 = 23 ∨ q % 72 = 47`).
  2. By cyclic shift `(x, y) ↦ (y, 1 - x - y)`: `3 ^ q = 1` forces `3 ∈ C_0`, giving the
     unique fixed point `(3⁻¹, 3⁻¹)` and all other orbits of size `3`, so `M3 % 3 = 1`.
  Contradiction!
-/

open OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R3

/- ### 1. Eisenstein Integers `EisInt = ℤ[ω]` -/

private structure EisInt where
  re : ℤ
  im : ℤ

private lemma eint_ext {x y : EisInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : DecidableEq EisInt := fun a b =>
  if h : a.re = b.re ∧ a.im = b.im then isTrue (eint_ext h.1 h.2)
  else isFalse (fun heq => h ⟨congrArg EisInt.re heq, congrArg EisInt.im heq⟩)

private instance : Zero EisInt := ⟨⟨0, 0⟩⟩
private instance : One EisInt := ⟨⟨1, 0⟩⟩
private instance : Add EisInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg EisInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub EisInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul EisInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
private instance : NatCast EisInt := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast EisInt := ⟨fun n => ⟨n, 0⟩⟩

private lemma eint_re_zero : (0 : EisInt).re = 0 := rfl
private lemma eint_im_zero : (0 : EisInt).im = 0 := rfl
private lemma eint_re_one : (1 : EisInt).re = 1 := rfl
private lemma eint_im_one : (1 : EisInt).im = 0 := rfl
private lemma eint_re_add (x y : EisInt) : (x + y).re = x.re + y.re := rfl
private lemma eint_im_add (x y : EisInt) : (x + y).im = x.im + y.im := rfl
private lemma eint_re_neg (x : EisInt) : (-x).re = -x.re := rfl
private lemma eint_im_neg (x : EisInt) : (-x).im = -x.im := rfl
private lemma eint_re_sub (x y : EisInt) : (x - y).re = x.re - y.re := rfl
private lemma eint_im_sub (x y : EisInt) : (x - y).im = x.im - y.im := rfl
private lemma eint_re_mul (x y : EisInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma eint_im_mul (x y : EisInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
private lemma eint_re_natCast (n : ℕ) : (n : EisInt).re = n := rfl
private lemma eint_im_natCast (n : ℕ) : (n : EisInt).im = 0 := rfl
private lemma eint_re_intCast (n : ℤ) : (n : EisInt).re = n := rfl
private lemma eint_im_intCast (n : ℤ) : (n : EisInt).im = 0 := rfl

private instance : CommRing EisInt where
  add_assoc a b c := by apply eint_ext <;> simp only [eint_re_add, eint_im_add] <;> ring
  zero_add a := by apply eint_ext <;> simp only [eint_re_add, eint_im_add, eint_re_zero, eint_im_zero] <;> ring
  add_zero a := by apply eint_ext <;> simp only [eint_re_add, eint_im_add, eint_re_zero, eint_im_zero] <;> ring
  add_comm a b := by apply eint_ext <;> simp only [eint_re_add, eint_im_add] <;> ring
  neg_add_cancel a := by apply eint_ext <;> simp only [eint_re_add, eint_im_add, eint_re_neg, eint_im_neg, eint_re_zero, eint_im_zero] <;> ring
  sub_eq_add_neg a b := by apply eint_ext <;> simp only [eint_re_sub, eint_im_sub, eint_re_add, eint_im_add, eint_re_neg, eint_im_neg] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply eint_ext <;> simp only [eint_re_mul, eint_im_mul] <;> ring
  one_mul a := by apply eint_ext <;> simp only [eint_re_mul, eint_im_mul, eint_re_one, eint_im_one] <;> ring
  mul_one a := by apply eint_ext <;> simp only [eint_re_mul, eint_im_mul, eint_re_one, eint_im_one] <;> ring
  left_distrib a b c := by apply eint_ext <;> simp only [eint_re_mul, eint_im_mul, eint_re_add, eint_im_add] <;> ring
  right_distrib a b c := by apply eint_ext <;> simp only [eint_re_mul, eint_im_mul, eint_re_add, eint_im_add] <;> ring
  zero_mul a := by apply eint_ext <;> simp only [eint_re_mul, eint_im_mul, eint_re_zero, eint_im_zero] <;> ring
  mul_zero a := by apply eint_ext <;> simp only [eint_re_mul, eint_im_mul, eint_re_zero, eint_im_zero] <;> ring
  mul_comm a b := by apply eint_ext <;> simp only [eint_re_mul, eint_im_mul] <;> ring
  natCast_zero := by apply eint_ext <;> rfl
  natCast_succ n := by apply eint_ext <;> simp only [eint_re_natCast, eint_im_natCast, eint_re_add, eint_im_add, eint_re_one, eint_im_one] <;> push_cast <;> ring
  intCast_ofNat n := by apply eint_ext <;> rfl
  intCast_negSucc n := by
    apply eint_ext
    · simp only [eint_re_intCast, eint_re_neg, eint_re_natCast]; omega
    · simp only [eint_im_intCast, eint_im_neg, eint_im_natCast, neg_zero]

private def eOmega : EisInt := ⟨0, 1⟩
private def eConj (z : EisInt) : EisInt := ⟨z.re - z.im, -z.im⟩

private lemma eConj_zero : eConj 0 = 0 := by apply eint_ext <;> simp [eConj, eint_re_zero, eint_im_zero]
private lemma eConj_one : eConj 1 = 1 := by apply eint_ext <;> simp [eConj, eint_re_one, eint_im_one]
private lemma eConj_add (x y : EisInt) : eConj (x + y) = eConj x + eConj y := by
  apply eint_ext <;> dsimp [eConj, eint_re_add, eint_im_add] <;> ring
private lemma eConj_neg (x : EisInt) : eConj (-x) = -eConj x := by
  apply eint_ext <;> dsimp [eConj, eint_re_neg, eint_im_neg] <;> ring
private lemma eConj_mul (x y : EisInt) : eConj (x * y) = eConj x * eConj y := by
  apply eint_ext <;> dsimp [eConj, eint_re_mul, eint_im_mul] <;> ring
private lemma eConj_conj (x : EisInt) : eConj (eConj x) = x := by
  apply eint_ext <;> dsimp [eConj] <;> ring
private lemma eConj_sum {ι : Type*} (s : Finset ι) (f : ι → EisInt) :
    eConj (∑ i ∈ s, f i) = ∑ i ∈ s, eConj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eConj_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eConj_add, ih]
private lemma eConj_pow (x : EisInt) (k : ℕ) : eConj (x ^ k) = (eConj x) ^ k := by
  induction k with
  | zero => simp [eConj_one]
  | succ k ih => rw [pow_succ, pow_succ, eConj_mul, ih]

private lemma eOmega_sq : eOmega ^ 2 = ⟨-1, -1⟩ := by
  rw [sq]; apply eint_ext <;> decide
private lemma eOmega_cube : eOmega ^ 3 = 1 := by
  rw [pow_succ, eOmega_sq]; apply eint_ext <;> decide
private lemma eConj_eOmega : eConj eOmega = eOmega ^ 2 := by
  rw [eOmega_sq]; apply eint_ext <;> decide
private lemma one_add_eOmega_add_sq : (1 : EisInt) + eOmega + eOmega ^ 2 = 0 := by
  rw [eOmega_sq]; apply eint_ext <;> decide
private lemma eOmega_pow_mod_three (k : ℕ) : eOmega ^ k = eOmega ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3]
  rw [pow_add, pow_mul, eOmega_cube, one_pow, one_mul]
private lemma mul_eConj_eq (z : EisInt) :
    z * eConj z = ((z.re ^ 2 - z.re * z.im + z.im ^ 2 : ℤ) : EisInt) := by
  apply eint_ext <;> dsimp [eConj, eint_re_mul, eint_im_mul, eint_re_intCast, eint_im_intCast] <;> ring
private lemma add_eConj_eq (z : EisInt) : z + eConj z = ((2 * z.re - z.im : ℤ) : EisInt) := by
  apply eint_ext <;> dsimp [eConj, eint_re_add, eint_im_add, eint_re_intCast, eint_im_intCast] <;> ring
private lemma eq_zero_of_eOmega_mul_eq {z : EisInt} (h : eOmega * z = z) : z = 0 := by
  have hre := congrArg EisInt.re h
  have him := congrArg EisInt.im h
  simp only [eOmega, eint_re_mul, eint_im_mul] at hre him
  apply eint_ext
  · rw [eint_re_zero]; omega
  · rw [eint_im_zero]; omega

/- ### 2. Uniqueness of `4 * A = L^2 + 27 * M^2` with `L ≡ 1 (mod 3)` -/

private lemma unique_four_prime_27 {A : ℕ} (hA : A.Prime) {L1 M1 L2 M2 : ℤ}
    (h1 : 4 * (A : ℤ) = L1 ^ 2 + 27 * M1 ^ 2)
    (h2 : 4 * (A : ℤ) = L2 ^ 2 + 27 * M2 ^ 2)
    (hm1 : L1 % 3 = 1) (hm2 : L2 % 3 = 1) : L1 = L2 := by
  have hA_prime : Prime (A : ℤ) := Int.prime_iff_natAbs_prime.mpr hA
  have hprod : (L1 * M2 - L2 * M1) * (L1 * M2 + L2 * M1) = 4 * (A : ℤ) * (M2 ^ 2 - M1 ^ 2) := by
    nlinarith
  have hdvd_prod : (A : ℤ) ∣ (L1 * M2 - L2 * M1) * (L1 * M2 + L2 * M1) :=
    ⟨4 * (M2 ^ 2 - M1 ^ 2), by linarith⟩
  have hzero : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ L1 * M2 = s * (L2 * M1) := by
    rcases hA_prime.dvd_or_dvd hdvd_prod with hminus | hplus
    · obtain ⟨v, hv⟩ := hminus
      have hbf : (L1 * L2 + 27 * M1 * M2) ^ 2 + 27 * (L1 * M2 - L2 * M1) ^ 2 =
          16 * (A : ℤ) ^ 2 := by
        have hid : (L1 * L2 + 27 * M1 * M2) ^ 2 + 27 * (L1 * M2 - L2 * M1) ^ 2 =
            (L1 ^ 2 + 27 * M1 ^ 2) * (L2 ^ 2 + 27 * M2 ^ 2) := by ring
        rw [hid, ← h1, ← h2]
        ring
      rw [hv] at hbf
      have hv0 : v = 0 := by
        by_contra hne
        have hv2 : 1 ≤ v ^ 2 := by
          have : v ≤ -1 ∨ 1 ≤ v := by omega
          rcases this with h | h <;> nlinarith
        have hA2 : 1 ≤ (A : ℤ) ^ 2 := by have := hA.two_le; nlinarith
        nlinarith
      rw [hv0, mul_zero] at hv
      exact ⟨1, Or.inl rfl, by linarith⟩
    · obtain ⟨v, hv⟩ := hplus
      have hbf : (L1 * L2 - 27 * M1 * M2) ^ 2 + 27 * (L1 * M2 + L2 * M1) ^ 2 =
          16 * (A : ℤ) ^ 2 := by
        have hid : (L1 * L2 - 27 * M1 * M2) ^ 2 + 27 * (L1 * M2 + L2 * M1) ^ 2 =
            (L1 ^ 2 + 27 * M1 ^ 2) * (L2 ^ 2 + 27 * M2 ^ 2) := by ring
        rw [hid, ← h1, ← h2]
        ring
      rw [hv] at hbf
      have hv0 : v = 0 := by
        by_contra hne
        have hv2 : 1 ≤ v ^ 2 := by
          have : v ≤ -1 ∨ 1 ≤ v := by omega
          rcases this with h | h <;> nlinarith
        have hA2 : 1 ≤ (A : ℤ) ^ 2 := by have := hA.two_le; nlinarith
        nlinarith
      rw [hv0, mul_zero] at hv
      exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨s, hs, hrel⟩ := hzero
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq_eq : L1 ^ 2 * M2 ^ 2 = L2 ^ 2 * M1 ^ 2 := by
    calc L1 ^ 2 * M2 ^ 2 = (L1 * M2) ^ 2 := by ring
      _ = (s * (L2 * M1)) ^ 2 := by rw [hrel]
      _ = s ^ 2 * (L2 ^ 2 * M1 ^ 2) := by ring
      _ = L2 ^ 2 * M1 ^ 2 := by rw [hs2, one_mul]
  have hM_sq : M1 ^ 2 = M2 ^ 2 := by
    have h4A : 4 * (A : ℤ) * (M2 ^ 2 - M1 ^ 2) = 0 := by nlinarith
    have hpos : (0 : ℤ) < 4 * (A : ℤ) := by have := hA.pos; positivity
    nlinarith
  have hL_sq : L1 ^ 2 = L2 ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hL_sq with heq | hneg
  · exact heq
  · omega

/- ### 3. Cubic Character Structure and Existence -/

private structure CubicChar (A : ℕ) [Fact A.Prime] where
  f : ZMod A → EisInt
  zero : f 0 = 0
  one : f 1 = 1
  mul : ∀ x y, f (x * y) = f x * f y
  cube : ∀ x, x ≠ 0 → f x ^ 3 = 1
  neg_one : f (-1) = 1
  neg : ∀ x, f (-x) = f x
  conj : ∀ x, eConj (f x) = f x ^ 2
  mul_conj : ∀ x, x ≠ 0 → f x * eConj (f x) = 1
  inv : ∀ x, f x⁻¹ = eConj (f x)
  eq_one_iff : ∀ x, x ≠ 0 → (f x = 1 ↔ x ^ ((A - 1) / 3) = 1)
  ind_val : ∀ x, x ≠ 0 → (1 : EisInt) + f x + eConj (f x) = if f x = 1 then 3 else 0
  sum : ∑ x : ZMod A, f x = 0
  sum_conj : ∑ x : ZMod A, eConj (f x) = 0

private lemma exists_cubic_char (A : ℕ) [hAf : Fact A.Prime] (hA3 : A % 3 = 1) :
    Nonempty (CubicChar A) := by
  have hA : A.Prime := hAf.out
  have h3_dvd : 3 ∣ A - 1 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod A)ˣ)
  have hcard_units : Fintype.card (ZMod A)ˣ = A - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hA]
  have hord_g : orderOf g = A - 1 := by
    rw [← hcard_units, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hex_pow : ∀ u : (ZMod A)ˣ, ∃ k : ℕ, g ^ k = u := by
    intro u
    obtain ⟨m, hm⟩ := hg u
    have hord_pos : 0 < orderOf g := by rw [hord_g]; have := hA.two_le; omega
    refine ⟨(m % (orderOf g : ℤ)).toNat, ?_⟩
    have hnn : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]
    exact hm
  let ind : (ZMod A)ˣ → ℕ := fun u => Classical.choose (hex_pow u)
  have hind_spec : ∀ u : (ZMod A)ˣ, g ^ ind u = u := fun u => Classical.choose_spec (hex_pow u)
  have homega_congr : ∀ a b : ℕ, g ^ a = g ^ b → eOmega ^ a = eOmega ^ b := by
    intro a b hab
    have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    have hmod3 : a ≡ b [MOD 3] := hmod.of_dvd (hord_g ▸ h3_dvd)
    rw [eOmega_pow_mod_three a, eOmega_pow_mod_three b, hmod3]
  let χ : ZMod A → EisInt := fun x => if hx : x = 0 then 0 else eOmega ^ ind (Units.mk0 x hx)
  have hχ_zero : χ 0 = 0 := by simp [χ]
  have hχ_val : ∀ (x : ZMod A) (hx : x ≠ 0), χ x = eOmega ^ ind (Units.mk0 x hx) := by
    intro x hx; simp [χ, hx]
  have hχ_g_pow : ∀ k : ℕ, χ ((g ^ k : (ZMod A)ˣ) : ZMod A) = eOmega ^ k := by
    intro k
    have hne : ((g ^ k : (ZMod A)ˣ) : ZMod A) ≠ 0 := Units.ne_zero _
    rw [hχ_val _ hne]
    apply homega_congr
    rw [hind_spec]
    ext
    simp
  have hχ_one : χ 1 = 1 := by simpa using hχ_g_pow 0
  have hχ_mul : ∀ x y : ZMod A, χ (x * y) = χ x * χ y := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [hχ_zero]
    · by_cases hy : y = 0
      · subst hy; simp [hχ_zero]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        rw [hχ_val x hx, hχ_val y hy, hχ_val (x * y) hxy, ← pow_add]
        apply homega_congr
        rw [hind_spec, pow_add, hind_spec, hind_spec]
        ext
        simp
  have hχ_cube : ∀ x : ZMod A, x ≠ 0 → χ x ^ 3 = 1 := by
    intro x hx
    rw [hχ_val x hx, ← pow_mul, mul_comm, pow_mul, eOmega_cube, one_pow]
  have hχ_neg_one : χ (-1) = 1 := by
    have hsq : χ (-1) ^ 2 = 1 := by
      rw [sq, ← hχ_mul, neg_one_mul, neg_neg, hχ_one]
    have hcu : χ (-1) ^ 3 = 1 := hχ_cube (-1) (neg_ne_zero.mpr one_ne_zero)
    calc χ (-1) = χ (-1) * 1 := (mul_one _).symm
      _ = χ (-1) * χ (-1) ^ 2 := by rw [hsq]
      _ = χ (-1) ^ 3 := by ring
      _ = 1 := hcu
  have hχ_neg : ∀ x : ZMod A, χ (-x) = χ x := by
    intro x
    rw [show -x = (-1) * x by ring, hχ_mul, hχ_neg_one, one_mul]
  have hχ_conj : ∀ x : ZMod A, eConj (χ x) = χ x ^ 2 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hχ_zero, eConj_zero]
    · rw [hχ_val x hx, eConj_pow, eConj_eOmega, ← pow_mul, mul_comm, pow_mul]
  have hχ_mul_conj : ∀ x : ZMod A, x ≠ 0 → χ x * eConj (χ x) = 1 := by
    intro x hx
    rw [hχ_conj, ← pow_succ', hχ_cube x hx]
  have hχ_inv : ∀ x : ZMod A, χ x⁻¹ = eConj (χ x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hχ_zero, eConj_zero]
    · have h1 : χ x * χ x⁻¹ = 1 := by rw [← hχ_mul, mul_inv_cancel₀ hx, hχ_one]
      calc χ x⁻¹ = 1 * χ x⁻¹ := (one_mul _).symm
        _ = (eConj (χ x) * χ x) * χ x⁻¹ := by rw [mul_comm (eConj _), hχ_mul_conj x hx]
        _ = eConj (χ x) * (χ x * χ x⁻¹) := by ring
        _ = eConj (χ x) := by rw [h1, mul_one]
  have hχ_eq_one_iff : ∀ x : ZMod A, x ≠ 0 → (χ x = 1 ↔ x ^ ((A - 1) / 3) = 1) := by
    intro x hx
    set u := Units.mk0 x hx
    have hxu : (u : ZMod A) = x := rfl
    have hgk : g ^ ind u = u := hind_spec u
    have hχx : χ x = eOmega ^ ind u := hχ_val x hx
    have h1 : χ x = 1 ↔ 3 ∣ ind u := by
      rw [hχx, eOmega_pow_mod_three]
      have hlt : ind u % 3 < 3 := Nat.mod_lt _ (by norm_num)
      constructor
      · intro heq
        have hmod0 : ind u % 3 = 0 := by
          interval_cases hm : ind u % 3
          · rfl
          · exfalso; rw [pow_one] at heq; exact absurd (congrArg EisInt.im heq) (by decide)
          · exfalso; rw [eOmega_sq] at heq; exact absurd (congrArg EisInt.im heq) (by decide)
        exact Nat.dvd_of_mod_eq_zero hmod0
      · intro hd
        rw [Nat.mod_eq_zero_of_dvd hd, pow_zero]
    have h2 : x ^ ((A - 1) / 3) = 1 ↔ 3 ∣ ind u := by
      have hupow : u ^ ((A - 1) / 3) = 1 ↔ x ^ ((A - 1) / 3) = 1 := by
        constructor
        · intro h; simpa [hxu] using congrArg Units.val h
        · intro h; ext; simpa [hxu] using h
      have hupow2 : u ^ ((A - 1) / 3) = g ^ (ind u * ((A - 1) / 3)) := by
        rw [pow_mul, hgk]
      rw [← hupow, hupow2, orderOf_dvd_iff_pow_eq_one.symm, hord_g]
      have hA_ge4 : 4 ≤ A := by have := hA.two_le; omega
      constructor
      · intro hd
        obtain ⟨c, hc⟩ := hd
        have hdiv3 : A - 1 = 3 * ((A - 1) / 3) := by omega
        have h3 : (3 * c) * ((A - 1) / 3) = ind u * ((A - 1) / 3) := by
          calc (3 * c) * ((A - 1) / 3) = 3 * ((A - 1) / 3) * c := by ring
            _ = (A - 1) * c := by rw [← hdiv3]
            _ = ind u * ((A - 1) / 3) := hc.symm
        have hpos : 0 < (A - 1) / 3 := by omega
        exact ⟨c, (Nat.eq_of_mul_eq_mul_right hpos h3).symm⟩
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hc]
        have hdiv3 : 3 * ((A - 1) / 3) = A - 1 := by omega
        calc 3 * c * ((A - 1) / 3) = 3 * ((A - 1) / 3) * c := by ring
          _ = (A - 1) * c := by rw [hdiv3]
    exact h1.trans h2.symm
  have hind_val : ∀ x : ZMod A, x ≠ 0 →
      (1 : EisInt) + χ x + eConj (χ x) = if χ x = 1 then 3 else 0 := by
    intro x hx
    rw [hχ_val x hx, eConj_pow, eConj_eOmega, ← pow_mul, mul_comm, pow_mul,
      eOmega_pow_mod_three, eOmega_pow_mod_three]
    have hlt : ind (Units.mk0 x hx) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : ind (Units.mk0 x hx) % 3
    · simp; ring
    · have hne : eOmega ^ 1 ≠ 1 := by
        intro h; exact absurd (congrArg EisInt.im h) (by decide)
      rw [if_neg hne, pow_one, one_add_eOmega_add_sq]
    · have hne : eOmega ^ 2 ≠ 1 := by
        intro h; rw [eOmega_sq] at h; exact absurd (congrArg EisInt.im h) (by decide)
      rw [if_neg hne]
      apply eint_ext <;> decide
  have hsum_χ : ∑ x : ZMod A, χ x = 0 := by
    have hmul : eOmega * ∑ x : ZMod A, χ x = ∑ x : ZMod A, χ x := by
      rw [Finset.mul_sum]
      have hg1 : χ (g : ZMod A) = eOmega := by simpa using hχ_g_pow 1
      rw [← hg1]
      have hrewrite : ∀ x : ZMod A, χ (g : ZMod A) * χ x = χ ((g : ZMod A) * x) :=
        fun x => (hχ_mul _ _).symm
      simp_rw [hrewrite]
      exact Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod A) (Units.ne_zero g)) χ
    exact eq_zero_of_eOmega_mul_eq hmul
  have hsum_χ_conj : ∑ x : ZMod A, eConj (χ x) = 0 := by
    rw [← eConj_sum, hsum_χ, eConj_zero]
  exact ⟨⟨χ, hχ_zero, hχ_one, hχ_mul, hχ_cube, hχ_neg_one, hχ_neg, hχ_conj,
    hχ_mul_conj, hχ_inv, hχ_eq_one_iff, hind_val, hsum_χ, hsum_χ_conj⟩⟩

/- ### 4. Jacobi Sum Identities: Conjugate Sum, Norm, and Congruence Mod 3 -/

private lemma jacobi_conj_sum {A : ℕ} [Fact A.Prime] (χ : CubicChar A) :
    ∑ x : ZMod A, χ.f x * eConj (χ.f (1 - x)) = -1 := by
  let S1 : Finset (ZMod A) := Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ 1)
  let S2 : Finset (ZMod A) := Finset.univ.filter (fun u => u ≠ 0 ∧ u ≠ -1)
  have hsum1 : ∑ x : ZMod A, χ.f x * eConj (χ.f (1 - x)) =
      ∑ x ∈ S1, χ.f x * eConj (χ.f (1 - x)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases h0 : x = 0
    · subst h0; simp [χ.zero]
    · have h1 : x = 1 := by by_contra hne; exact hx ⟨h0, hne⟩
      subst h1; simp [χ.zero, eConj_zero]
  rw [hsum1]
  have hbij : ∑ x ∈ S1, χ.f x * eConj (χ.f (1 - x)) = ∑ u ∈ S2, eConj (χ.f u) := by
    refine Finset.sum_bij (fun x _ => (1 - x) * x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mul_ne_zero (sub_ne_zero.mpr hx.2.symm) (inv_ne_zero hx.1), ?_⟩
      intro heq
      have := congrArg (· * x) heq
      rw [mul_assoc, inv_mul_cancel₀ hx.1, mul_one] at this
      have : (1 : ZMod A) = 0 := by linear_combination this
      exact one_ne_zero this
    · intro x1 hx1 x2 hx2 heq
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      have h1 : (1 - x1) * x1⁻¹ = x1⁻¹ - 1 := by rw [sub_mul, one_mul, mul_inv_cancel₀ hx1.1]
      have h2 : (1 - x2) * x2⁻¹ = x2⁻¹ - 1 := by rw [sub_mul, one_mul, mul_inv_cancel₀ hx2.1]
      rw [h1, h2] at heq
      exact inv_injective (sub_left_inj.mp heq)
    · intro u hu
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu1 : 1 + u ≠ 0 := fun h0 => hu.2 (eq_neg_of_add_eq_zero_right h0)
      refine ⟨(1 + u)⁻¹, ?_, ?_⟩
      · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨inv_ne_zero hu1, ?_⟩
        intro heq
        have : 1 + u = 1 := by simpa using congrArg Inv.inv heq
        exact hu.1 (by linear_combination this)
      · field_simp [hu1]; ring
    · intro x _
      rw [χ.mul, eConj_mul, χ.inv, eConj_conj, mul_comm]
  rw [hbij]
  have hcomp : (∑ u ∈ S2, eConj (χ.f u)) + eConj (χ.f 0) + eConj (χ.f (-1)) =
      ∑ u : ZMod A, eConj (χ.f u) := by
    have h0 : (0 : ZMod A) ∉ S2 := by simp [S2]
    have hm1 : (-1 : ZMod A) ∉ S2 := by simp [S2]
    have hne01 : (-1 : ZMod A) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hcov : insert (-1 : ZMod A) (insert 0 S2) = Finset.univ := by
      ext u; simp only [S2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
    rw [← hcov, Finset.sum_insert (by simp [hm1, hne01]), Finset.sum_insert h0]
    ring
  rw [χ.sum_conj, χ.zero, eConj_zero, χ.neg_one, eConj_one] at hcomp
  linear_combination hcomp

private lemma jacobi_norm {A : ℕ} [hAf : Fact A.Prime] (χ : CubicChar A) :
    (∑ x : ZMod A, χ.f x * χ.f (1 - x)) * eConj (∑ x : ZMod A, χ.f x * χ.f (1 - x)) =
    (A : EisInt) := by
  have hA : A.Prime := hAf.out
  have hA2 : 2 ≤ A := hA.two_le
  let S1 : Finset (ZMod A) := Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ 1)
  have hJ_S1 : ∑ x : ZMod A, χ.f x * χ.f (1 - x) = ∑ x ∈ S1, χ.f x * χ.f (1 - x) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases h0 : x = 0
    · subst h0; simp [χ.zero]
    · have h1 : x = 1 := by by_contra hne; exact hx ⟨h0, hne⟩
      subst h1; simp [χ.zero]
  have hJc_S1 : eConj (∑ x : ZMod A, χ.f x * χ.f (1 - x)) =
      ∑ y ∈ S1, eConj (χ.f y) * eConj (χ.f (1 - y)) := by
    rw [hJ_S1, eConj_sum]
    refine Finset.sum_congr rfl (fun y _ => eConj_mul _ _)
  rw [hJc_S1, hJ_S1, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let P := S1 ×ˢ S1
  let Pdiag := P.filter (fun p => p.1 = p.2)
  let Poff := P.filter (fun p => p.1 ≠ p.2)
  have hsplit : ∑ p ∈ P, (χ.f p.1 * χ.f (1 - p.1)) * (eConj (χ.f p.2) * eConj (χ.f (1 - p.2))) =
      (∑ p ∈ Pdiag, (χ.f p.1 * χ.f (1 - p.1)) * (eConj (χ.f p.2) * eConj (χ.f (1 - p.2)))) +
      (∑ p ∈ Poff, (χ.f p.1 * χ.f (1 - p.1)) * (eConj (χ.f p.2) * eConj (χ.f (1 - p.2)))) := by
    symm; exact Finset.sum_filter_add_sum_filter_not P (fun p => p.1 = p.2) _
  rw [hsplit]
  have hdiag : ∑ p ∈ Pdiag, (χ.f p.1 * χ.f (1 - p.1)) * (eConj (χ.f p.2) * eConj (χ.f (1 - p.2))) =
      ((A - 2 : ℕ) : EisInt) := by
    have hterm : ∀ p ∈ Pdiag,
        (χ.f p.1 * χ.f (1 - p.1)) * (eConj (χ.f p.2) * eConj (χ.f (1 - p.2))) = 1 := by
      intro p hp
      simp only [Pdiag, P, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨⟨hx0, hx1⟩, _⟩, heq⟩
      rw [← heq]
      calc (χ.f p.1 * χ.f (1 - p.1)) * (eConj (χ.f p.1) * eConj (χ.f (1 - p.1)))
          = (χ.f p.1 * eConj (χ.f p.1)) * (χ.f (1 - p.1) * eConj (χ.f (1 - p.1))) := by ring
        _ = 1 * 1 := by rw [χ.mul_conj p.1 hx0, χ.mul_conj (1 - p.1) (sub_ne_zero.mpr hx1.symm)]
        _ = 1 := one_mul 1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_diag : Pdiag.card = S1.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [Pdiag, P, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · intro p1 hp1 p2 hp2 h12
        simp only [Pdiag, P, Finset.mem_filter, Finset.mem_product] at hp1 hp2
        exact Prod.ext h12 (by rw [← hp1.2, ← hp2.2, h12])
      · intro x hx; exact ⟨(x, x), by simp [Pdiag, P, hx], rfl⟩
    have hcard_S1 : S1.card = A - 2 := by
      have hcov : insert (1 : ZMod A) (insert 0 S1) = Finset.univ := by ext x; simp [S1]; tauto
      have h10 : (1 : ZMod A) ≠ 0 := one_ne_zero
      have h0 : (0 : ZMod A) ∉ S1 := by simp [S1]
      have h1 : (1 : ZMod A) ∉ insert (0 : ZMod A) S1 := by simp [S1, h10]
      have htot : (Finset.univ : Finset (ZMod A)).card = A := ZMod.card A
      rw [← hcov, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h0] at htot
      omega
    rw [hcard_diag, hcard_S1]
  have hoff : ∑ p ∈ Poff, (χ.f p.1 * χ.f (1 - p.1)) * (eConj (χ.f p.2) * eConj (χ.f (1 - p.2))) = 2 := by
    have hbij : ∑ p ∈ Poff, (χ.f p.1 * χ.f (1 - p.1)) * (eConj (χ.f p.2) * eConj (χ.f (1 - p.2))) =
        ∑ q ∈ Poff, χ.f q.1 * χ.f q.2 := by
      refine Finset.sum_bij (fun p _ => (p.1 * p.2⁻¹, (1 - p.1) * (1 - p.2)⁻¹)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Poff, P, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
        have h1x : 1 - p.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
        have h1y : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hy1.symm
        refine ⟨⟨⟨mul_ne_zero hx0 (inv_ne_zero hy0), ?_⟩,
          ⟨mul_ne_zero h1x (inv_ne_zero h1y), ?_⟩⟩, ?_⟩
        · intro h; exact hxy (by field_simp [hy0] at h; exact h)
        · intro h; exact hxy (by field_simp [h1y] at h; linear_combination -h)
        · intro h
          have h' : p.1 * (1 - p.2) = (1 - p.1) * p.2 := by
            field_simp [hy0, h1y] at h; linear_combination h
          exact hxy (by linear_combination h')
      · intro p1 hp1 p2 hp2 heq
        simp only [Poff, P, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp1 hp2
        rcases hp1 with ⟨⟨⟨_, _⟩, ⟨hy1, h1y1⟩⟩, hxy1⟩
        rcases hp2 with ⟨⟨⟨_, _⟩, ⟨hy2, h1y2⟩⟩, _⟩
        have h1y1' : 1 - p1.2 ≠ 0 := sub_ne_zero.mpr h1y1.symm
        have h1y2' : 1 - p2.2 ≠ 0 := sub_ne_zero.mpr h1y2.symm
        have hu := congrArg Prod.fst heq
        have hv := congrArg Prod.snd heq
        dsimp only at hu hv
        have hu1 : p1.1 * p2.2 = p2.1 * p1.2 := by field_simp [hy1, hy2] at hu; linear_combination hu
        have hv1 : (1 - p1.1) * (1 - p2.2) = (1 - p2.1) * (1 - p1.2) := by
          field_simp [h1y1', h1y2'] at hv; linear_combination hv
        have hdiff : (p1.2 - p2.2) * (p1.1 - p1.2) = 0 := by
          have hsub1 : p1.1 - p2.1 = p1.2 - p2.2 := by linear_combination -hv1 + hu1
          linear_combination p1.2 * hsub1 - hu1
        have hy_eq : p1.2 = p2.2 := by
          rcases mul_eq_zero.mp hdiff with h1 | h2
          · exact sub_eq_zero.mp h1
          · exact absurd (sub_eq_zero.mp h2) hxy1
        have hx_eq : p1.1 = p2.1 := by rw [hy_eq] at hu1; exact mul_right_cancel₀ hy2 hu1
        exact Prod.ext hx_eq hy_eq
      · intro uv huv
        simp only [Poff, P, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at huv
        rcases huv with ⟨⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, huv_ne⟩
        have huv0 : uv.1 - uv.2 ≠ 0 := sub_ne_zero.mpr huv_ne
        let y := (1 - uv.2) * (uv.1 - uv.2)⁻¹
        let x := uv.1 * y
        have hy0 : y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hv1.symm) (inv_ne_zero huv0)
        have h1y : 1 - y = (uv.1 - 1) * (uv.1 - uv.2)⁻¹ := by
          dsimp only [y]; field_simp [huv0]; ring
        have hy1 : y ≠ 1 := by
          intro h; have h0 : 1 - y = 0 := by rw [h, sub_self]
          rw [h1y] at h0
          exact (mul_ne_zero (sub_ne_zero.mpr hu1) (inv_ne_zero huv0)) h0
        have hx0 : x ≠ 0 := mul_ne_zero hu0 hy0
        have h1x : 1 - x = uv.2 * (1 - y) := by dsimp only [x, y]; field_simp [huv0]; ring
        have hx1 : x ≠ 1 := by
          intro h; have h0 : 1 - x = 0 := by rw [h, sub_self]
          rw [h1x] at h0
          exact (mul_ne_zero hv0 (sub_ne_zero.mpr hy1.symm)) h0
        have hxy : x ≠ y := by
          intro h
          have : uv.1 * y = 1 * y := by simpa [x] using h
          exact hu1 (mul_right_cancel₀ hy0 this)
        refine ⟨(x, y), ?_, ?_⟩
        · simp only [Poff, P, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
        · ext
          · dsimp only [x]; field_simp [hy0]
          · rw [h1x]; field_simp [sub_ne_zero.mpr hy1.symm]
      · intro p _
        rw [χ.mul, χ.mul, χ.inv, χ.inv]; ring
    rw [hbij]
    have hS1_sum : ∑ u ∈ S1, χ.f u = -1 := by
      have hcov : insert (1 : ZMod A) (insert 0 S1) = Finset.univ := by ext x; simp [S1]; tauto
      have h10 : (1 : ZMod A) ≠ 0 := one_ne_zero
      have h0 : (0 : ZMod A) ∉ S1 := by simp [S1]
      have h1 : (1 : ZMod A) ∉ insert (0 : ZMod A) S1 := by simp [S1, h10]
      have htot := χ.sum
      rw [← hcov, Finset.sum_insert h1, Finset.sum_insert h0, χ.one, χ.zero] at htot
      linear_combination htot
    have hS1_sq : ∑ u ∈ S1, χ.f u * χ.f u = -1 := by
      have hrew : ∀ u ∈ S1, χ.f u * χ.f u = eConj (χ.f u) := fun u _ => by rw [χ.conj, sq]
      rw [Finset.sum_congr rfl hrew, ← eConj_sum, hS1_sum, eConj_neg, eConj_one]
    have hsplit2 : (∑ q ∈ Pdiag, χ.f q.1 * χ.f q.2) + (∑ q ∈ Poff, χ.f q.1 * χ.f q.2) =
        ∑ q ∈ P, χ.f q.1 * χ.f q.2 := Finset.sum_filter_add_sum_filter_not P (fun q => q.1 = q.2) _
    have hP_sum : ∑ q ∈ P, χ.f q.1 * χ.f q.2 = 1 := by
      rw [show P = S1 ×ˢ S1 from rfl, Finset.sum_product, ← Finset.sum_mul_sum, hS1_sum]; ring
    have hPdiag_sum : ∑ q ∈ Pdiag, χ.f q.1 * χ.f q.2 = -1 := by
      rw [← hS1_sq]
      refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Pdiag, P, Finset.mem_filter, Finset.mem_product] at hq; exact hq.1.1
      · intro q1 hq1 q2 hq2 h12
        simp only [Pdiag, P, Finset.mem_filter, Finset.mem_product] at hq1 hq2
        exact Prod.ext h12 (by rw [← hq1.2, ← hq2.2, h12])
      · intro u hu; exact ⟨(u, u), by simp [Pdiag, P, hu], rfl⟩
      · intro q hq; simp only [Pdiag, Finset.mem_filter] at hq; rw [hq.2]
    rw [hPdiag_sum, hP_sum] at hsplit2
    linear_combination hsplit2
  rw [hdiag, hoff]
  have hA2' : A - 2 + 2 = A := by omega
  calc ((A - 2 : ℕ) : EisInt) + 2 = ((A - 2 + 2 : ℕ) : EisInt) := by push_cast; ring
    _ = (A : EisInt) := by rw [hA2']

private lemma jacobi_mod3 {A : ℕ} [Fact A.Prime] (q : ℕ) (hA_def : A = q ^ 2 + q + 1)
    (hA3 : 3 < A) (χ : CubicChar A) :
    let J := ∑ x : ZMod A, χ.f x * χ.f (1 - x)
    3 ∣ (J + 1).re ∧ 3 ∣ (J + 1).im := by
  intro J
  let S1 : Finset (ZMod A) := Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ 1)
  have hq_quad : (q : ZMod A) ^ 2 + (q : ZMod A) + 1 = 0 := by
    have hcast : ((q ^ 2 + q + 1 : ℕ) : ZMod A) = 0 := by
      rw [← hA_def, ZMod.natCast_self]
    simpa using hcast
  let r1 : ZMod A := -(q : ZMod A)
  let r2 : ZMod A := (q : ZMod A) + 1
  have hr1_eq : r1 * (1 - r1) = 1 := by dsimp only [r1]; linear_combination -hq_quad
  have hr2_eq : r2 * (1 - r2) = 1 := by dsimp only [r2]; linear_combination -hq_quad
  have hr1_ne0 : r1 ≠ 0 := by intro h; rw [h, zero_mul] at hr1_eq; exact zero_ne_one hr1_eq
  have hr1_ne1 : r1 ≠ 1 := by intro h; rw [h, sub_self, mul_zero] at hr1_eq; exact zero_ne_one hr1_eq
  have hr2_ne0 : r2 ≠ 0 := by intro h; rw [h, zero_mul] at hr2_eq; exact zero_ne_one hr2_eq
  have hr2_ne1 : r2 ≠ 1 := by intro h; rw [h, sub_self, mul_zero] at hr2_eq; exact zero_ne_one hr2_eq
  have hr1_ne_r2 : r1 ≠ r2 := by
    intro h
    have h2q1 : (2 * (q : ZMod A) + 1) = 0 := by dsimp only [r1, r2] at h; linear_combination -h
    have h30 : (3 : ZMod A) = 0 := by linear_combination 4 * hq_quad - (2 * (q : ZMod A) + 1) * h2q1
    have hA3_dvd : A ∣ 3 := (ZMod.natCast_eq_zero_iff 3 A).mp h30
    have := Nat.le_of_dvd (by norm_num) hA3_dvd
    omega
  let Sfree : Finset (ZMod A) := S1.filter (fun x => x ≠ r1 ∧ x ≠ r2)
  have hJ_split : J = (∑ x ∈ Sfree, χ.f x * χ.f (1 - x)) + 2 := by
    have hJ_S1 : J = ∑ x ∈ S1, χ.f x * χ.f (1 - x) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases h0 : x = 0
      · subst h0; simp [χ.zero]
      · have h1 : x = 1 := by by_contra hne; exact hx ⟨h0, hne⟩
        subst h1; simp [χ.zero]
    have hcov : insert r1 (insert r2 Sfree) = S1 := by
      ext x
      simp only [Sfree, S1, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | ⟨hx, _⟩)
        · exact ⟨hr1_ne0, hr1_ne1⟩
        · exact ⟨hr2_ne0, hr2_ne1⟩
        · exact hx
      · intro hx
        by_cases h1 : x = r1
        · exact Or.inl h1
        · by_cases h2 : x = r2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
    have hr2_not : r2 ∉ Sfree := by simp [Sfree]
    have hr1_not : r1 ∉ insert r2 Sfree := by simp [Sfree, hr1_ne_r2]
    rw [hJ_S1, ← hcov, Finset.sum_insert hr1_not, Finset.sum_insert hr2_not,
      ← χ.mul, hr1_eq, ← χ.mul, hr2_eq, χ.one]
    ring
  let T : ZMod A → ZMod A := fun x => (1 - x)⁻¹
  have hT_mem : ∀ x ∈ Sfree, T x ∈ Sfree := by
    intro x hx
    simp only [Sfree, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨⟨hx0, hx1⟩, hxr1, hxr2⟩
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    refine ⟨⟨inv_ne_zero h1x, ?_⟩, ?_, ?_⟩
    · intro h
      have h1 : (1 - x)⁻¹ = 1 := h
      have h2 : 1 - x = 1 := by simpa using congrArg Inv.inv h1
      exact hx0 (by linear_combination -h2)
    · intro h
      have h1 : (1 - x) * r1 = 1 := by
        have := congrArg (fun z => (1 - x) * z) h
        dsimp only [T] at this; rw [mul_inv_cancel₀ h1x] at this; exact this.symm
      have h2 : (1 - x) * r1 = (1 - r1) * r1 := by rw [h1, mul_comm, hr1_eq]
      exact hxr1 (by linear_combination -(mul_right_cancel₀ hr1_ne0 h2))
    · intro h
      have h1 : (1 - x) * r2 = 1 := by
        have := congrArg (fun z => (1 - x) * z) h
        dsimp only [T] at this; rw [mul_inv_cancel₀ h1x] at this; exact this.symm
      have h2 : (1 - x) * r2 = (1 - r2) * r2 := by rw [h1, mul_comm, hr2_eq]
      exact hxr2 (by linear_combination -(mul_right_cancel₀ hr2_ne0 h2))
  have hT_ne : ∀ x ∈ Sfree, T x ≠ x := by
    intro x hx hfix
    simp only [Sfree, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨⟨_, hx1⟩, hxr1, hxr2⟩
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hquad : x * (1 - x) = 1 := by
      have := congrArg (fun z => z * (1 - x)) hfix
      dsimp only [T] at this; rw [inv_mul_cancel₀ h1x] at this; exact this.symm
    have hfac : (x - r1) * (x - r2) = 0 := by dsimp only [r1, r2]; linear_combination -hquad - hq_quad
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hxr1 (sub_eq_zero.mp h1)
    · exact hxr2 (sub_eq_zero.mp h2)
  have hT3 : ∀ x ∈ Sfree, T (T (T x)) = x := by
    intro x hx
    simp only [Sfree, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.1.2.symm
    have hx0 : x ≠ 0 := hx.1.1
    have h1Tx : 1 - T x = -x * (1 - x)⁻¹ := by change 1 - (1 - x)⁻¹ = _; field_simp [h1x]; ring
    have hT2x : T (T x) = -(1 - x) * x⁻¹ := by
      change (1 - T x)⁻¹ = _; rw [h1Tx]; field_simp [h1x, hx0]
    have h1T2x : 1 - T (T x) = x⁻¹ := by rw [hT2x]; field_simp [hx0]; ring
    change (1 - T (T x))⁻¹ = x; rw [h1T2x, inv_inv]
  have hT_inv : ∀ x ∈ Sfree, χ.f (T x) * χ.f (1 - T x) = χ.f x * χ.f (1 - x) := by
    intro x hx
    simp only [Sfree, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.1.2.symm
    have h1Tx : 1 - T x = -x * (1 - x)⁻¹ := by change 1 - (1 - x)⁻¹ = _; field_simp [h1x]; ring
    change χ.f (1 - x)⁻¹ * χ.f (1 - T x) = χ.f x * χ.f (1 - x)
    rw [h1Tx, χ.mul, χ.neg, χ.inv]
    have hinv2 : eConj (χ.f (1 - x)) * eConj (χ.f (1 - x)) = χ.f (1 - x) := by
      rw [χ.conj, show χ.f (1 - x) ^ 2 * χ.f (1 - x) ^ 2 = χ.f (1 - x) ^ 3 * χ.f (1 - x) by ring,
        χ.cube (1 - x) h1x, one_mul]
    calc eConj (χ.f (1 - x)) * (χ.f x * eConj (χ.f (1 - x)))
        = χ.f x * (eConj (χ.f (1 - x)) * eConj (χ.f (1 - x))) := by ring
      _ = χ.f x * χ.f (1 - x) := by rw [hinv2]
  let rep : ZMod A → ℕ := fun x => min x.val (min (T x).val (T (T x)).val)
  have hrep_T : ∀ x ∈ Sfree, rep (T x) = rep x := by
    intro x hx; dsimp only [rep]; rw [hT3 x hx]; omega
  have hfiber : ∀ m ∈ Sfree.image rep,
      ∃ x ∈ Sfree, Sfree.filter (fun y => rep y = m) = {x, T x, T (T x)} ∧
        x ≠ T x ∧ x ≠ T (T x) ∧ T x ≠ T (T x) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    have hx1 : T x ∈ Sfree := hT_mem x hx
    have hx2 : T (T x) ∈ Sfree := hT_mem (T x) hx1
    have hne01 : x ≠ T x := (hT_ne x hx).symm
    have hne12 : T x ≠ T (T x) := (hT_ne (T x) hx1).symm
    have hne02 : x ≠ T (T x) := fun h => hne01.symm (by
      have := congrArg T h; rwa [hT3 x hx] at this)
    refine ⟨x, hx, ?_, hne01, hne02, hne12⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hrepy⟩
      have hmin_cases : rep x = x.val ∨ rep x = (T x).val ∨ rep x = (T (T x)).val := by
        dsimp only [rep]; omega
      have hmin_y : rep y = y.val ∨ rep y = (T y).val ∨ rep y = (T (T y)).val := by
        dsimp only [rep]; omega
      have hval_inj : ∀ a b : ZMod A, a.val = b.val → a = b := fun a b h => ZMod.val_injective A h
      have hT_inj : ∀ a b, a ∈ Sfree → b ∈ Sfree → T a = T b → a = b := by
        intro a b ha hb h; have := congrArg (fun z => T (T z)) h; rwa [hT3 a ha, hT3 b hb] at this
      have hy1 : T y ∈ Sfree := hT_mem y hy
      rw [hrepy] at hmin_y
      rcases hmin_cases with h1 | h1 | h1 <;> rcases hmin_y with h2 | h2 | h2
      · exact Or.inl (hval_inj y x (h2.symm.trans h1))
      · have heq := hval_inj (T y) x (h2.symm.trans h1)
        exact Or.inr (Or.inr (by rw [← heq, hT3 y hy]))
      · have heq := hval_inj (T (T y)) x (h2.symm.trans h1)
        exact Or.inr (Or.inl (by rw [← heq, hT3 y hy]))
      · exact Or.inr (Or.inl (hval_inj y (T x) (h2.symm.trans h1)))
      · exact Or.inl (hT_inj y x hy hx (hval_inj (T y) (T x) (h2.symm.trans h1)))
      · have heq := hT_inj (T y) x hy1 hx (hval_inj (T (T y)) (T x) (h2.symm.trans h1))
        exact Or.inr (Or.inr (by rw [← heq, hT3 y hy]))
      · exact Or.inr (Or.inr (hval_inj y (T (T x)) (h2.symm.trans h1)))
      · exact Or.inr (Or.inl (hT_inj y (T x) hy hx1 (hval_inj (T y) (T (T x)) (h2.symm.trans h1))))
      · exact Or.inl (hT_inj y x hy hx (hT_inj (T y) (T x) hy1 hx1
          (hval_inj (T (T y)) (T (T x)) (h2.symm.trans h1))))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hx, rfl⟩
      · exact ⟨hx1, hrep_T x hx⟩
      · exact ⟨hx2, (hrep_T (T x) hx1).trans (hrep_T x hx)⟩
  have hsum_free_3 : ∃ Z : EisInt, ∑ x ∈ Sfree, χ.f x * χ.f (1 - x) = 3 * Z := by
    have hfw := (Finset.sum_fiberwise_of_maps_to (s := Sfree) (t := Sfree.image rep)
      (g := rep) (fun x hx => Finset.mem_image_of_mem rep hx) (fun x => χ.f x * χ.f (1 - x))).symm
    rw [hfw]
    have hterm3 : ∀ m ∈ Sfree.image rep,
        ∃ z : EisInt, (∑ y ∈ Sfree.filter (fun y => rep y = m), χ.f y * χ.f (1 - y)) = 3 * z := by
      intro m hm
      obtain ⟨x, hx, hfilt, h01, h02, h12⟩ := hfiber m hm
      rw [hfilt, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton, hT_inv (T x) (hT_mem x hx), hT_inv x hx]
      exact ⟨χ.f x * χ.f (1 - x), by ring⟩
    choose F hF using hterm3
    refine ⟨∑ m ∈ (Sfree.image rep).attach, F m.1 m.2, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach (s := Sfree.image rep)]
    exact Finset.sum_congr rfl (fun m _ => hF m.1 m.2)
  obtain ⟨Z, hZ⟩ := hsum_free_3
  have hJ1 : J + 1 = 3 * (Z + 1) := by rw [hJ_split, hZ]; ring
  rw [hJ1]
  constructor
  · refine ⟨(Z + 1).re, ?_⟩
    rw [show (3 : EisInt) = ((3 : ℤ) : EisInt) by rfl, eint_re_mul, eint_re_intCast, eint_im_intCast]
    ring
  · refine ⟨(Z + 1).im, ?_⟩
    rw [show (3 : EisInt) = ((3 : ℤ) : EisInt) by rfl, eint_im_mul, eint_re_intCast, eint_im_intCast]
    ring

/- ### 5. Cube-Triple Count Mod 3 via Cyclic Shift -/

private lemma cube_triples_mod3 {A : ℕ} [hAf : Fact A.Prime] (hA3 : 3 < A) (χ : CubicChar A)
    (hχ3 : χ.f 3 = 1) :
    ((Finset.univ.filter (fun p : ZMod A × ZMod A =>
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 1 - p.1 - p.2 ≠ 0)).filter
      (fun p => χ.f p.1 = 1 ∧ χ.f p.2 = 1 ∧ χ.f (1 - p.1 - p.2) = 1)).card % 3 = 1 := by
  have hA : A.Prime := hAf.out
  let Sval : Finset (ZMod A × ZMod A) :=
    Finset.univ.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 1 - p.1 - p.2 ≠ 0)
  let Scub : Finset (ZMod A × ZMod A) :=
    Sval.filter (fun p => χ.f p.1 = 1 ∧ χ.f p.2 = 1 ∧ χ.f (1 - p.1 - p.2) = 1)
  have h3ne : (3 : ZMod A) ≠ 0 := by
    intro h0
    have hA3_dvd : A ∣ 3 := (ZMod.natCast_eq_zero_iff 3 A).mp h0
    have := Nat.le_of_dvd (by norm_num) hA3_dvd
    omega
  let inv3 : ZMod A := (3 : ZMod A)⁻¹
  have hinv3_ne0 : inv3 ≠ 0 := inv_ne_zero h3ne
  have h1_sub_inv3 : 1 - inv3 - inv3 = inv3 := by dsimp only [inv3]; field_simp [h3ne]; ring
  have hχ_inv3 : χ.f inv3 = 1 := by dsimp only [inv3]; rw [χ.inv, hχ3, eConj_one]
  let p0 : ZMod A × ZMod A := (inv3, inv3)
  have hp0_mem : p0 ∈ Scub := by
    simp only [Scub, Sval, p0, Finset.mem_filter, Finset.mem_univ, true_and, h1_sub_inv3]
    exact ⟨⟨hinv3_ne0, hinv3_ne0, hinv3_ne0⟩, hχ_inv3, hχ_inv3, hχ_inv3⟩
  let Srest : Finset (ZMod A × ZMod A) := Scub.erase p0
  have hcard_eq : Scub.card = Srest.card + 1 := (Finset.card_erase_add_one hp0_mem).symm
  let C : ZMod A × ZMod A → ZMod A × ZMod A := fun p => (p.2, 1 - p.1 - p.2)
  have hC3 : ∀ p : ZMod A × ZMod A, C (C (C p)) = p := by
    intro p; ext <;> dsimp only [C] <;> ring
  have hC_mem : ∀ p ∈ Srest, C p ∈ Srest := by
    intro p hp
    simp only [Srest, Scub, Sval, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    rcases hp with ⟨hp0, ⟨⟨hx, hy, hz⟩, hcx, hcy, hcz⟩⟩
    have h1 : 1 - p.2 - (1 - p.1 - p.2) = p.1 := by ring
    refine ⟨?_, ⟨hy, hz, by rw [h1]; exact hx⟩, hcy, hcz, by rw [h1]; exact hcx⟩
    intro hCp0
    have hy_eq : p.2 = inv3 := congrArg Prod.fst hCp0
    have hz_eq : 1 - p.1 - p.2 = inv3 := congrArg Prod.snd hCp0
    have hx_eq : p.1 = inv3 := by rw [hy_eq] at hz_eq; linear_combination -hz_eq + h1_sub_inv3
    exact hp0 (Prod.ext hx_eq hy_eq)
  have hC_ne : ∀ p ∈ Srest, C p ≠ p := by
    intro p hp hfix
    simp only [Srest, Finset.mem_erase] at hp
    have h1 : p.2 = p.1 := congrArg Prod.fst hfix
    have h2 : 1 - p.1 - p.2 = p.2 := congrArg Prod.snd hfix
    have h3x : 3 * p.1 = 1 := by linear_combination -h2 - 2 * h1
    have hx : p.1 = inv3 := by dsimp only [inv3]; field_simp [h3ne]; linear_combination h3x
    exact hp.1 (Prod.ext hx (h1.trans hx))
  let code : ZMod A × ZMod A → ℕ := fun p => p.1.val * A + p.2.val
  have hcode_inj : Function.Injective code := by
    intro p1 p2 h
    dsimp only [code] at h
    have h2_lt1 : p1.2.val < A := ZMod.val_lt p1.2
    have h2_lt2 : p2.2.val < A := ZMod.val_lt p2.2
    have hv1 : p1.1.val = p2.1.val := by
      have hq1 : (p1.1.val * A + p1.2.val) / A = p1.1.val := by
        rw [mul_comm, Nat.mul_add_div hA.pos, Nat.div_eq_of_lt h2_lt1, add_zero]
      have hq2 : (p2.1.val * A + p2.2.val) / A = p2.1.val := by
        rw [mul_comm, Nat.mul_add_div hA.pos, Nat.div_eq_of_lt h2_lt2, add_zero]
      rw [← hq1, h, hq2]
    have hv2 : p1.2.val = p2.2.val := by nlinarith
    exact Prod.ext (ZMod.val_injective A hv1) (ZMod.val_injective A hv2)
  let rep : ZMod A × ZMod A → ℕ := fun p => min (code p) (min (code (C p)) (code (C (C p))))
  have hrep_C : ∀ p, rep (C p) = rep p := by intro p; dsimp only [rep]; rw [hC3 p]; omega
  have hC_inj : Function.Injective C := fun a b h => by
    have := congrArg (fun z => C (C z)) h; rwa [hC3 a, hC3 b] at this
  have h3_dvd_rest : 3 ∣ Srest.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rep) (t := Srest.image rep)
      (fun p hp => Finset.mem_image_of_mem rep hp)]
    refine Finset.dvd_sum (fun m hm => ?_)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    have hp1 : C p ∈ Srest := hC_mem p hp
    have hp2 : C (C p) ∈ Srest := hC_mem (C p) hp1
    have h01 : p ≠ C p := (hC_ne p hp).symm
    have h12 : C p ≠ C (C p) := (hC_ne (C p) hp1).symm
    have h02 : p ≠ C (C p) := fun h => h01.symm (by
      have := congrArg C h; rwa [hC3 p] at this)
    have hfilt : Srest.filter (fun y => rep y = rep p) = {p, C p, C (C p)} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hrepy⟩
        have hm1 : rep p = code p ∨ rep p = code (C p) ∨ rep p = code (C (C p)) := by
          dsimp only [rep]; omega
        have hm2 : rep y = code y ∨ rep y = code (C y) ∨ rep y = code (C (C y)) := by
          dsimp only [rep]; omega
        rw [hrepy] at hm2
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
        · exact Or.inl (hcode_inj (h2.symm.trans h1))
        · have heq := hcode_inj (h2.symm.trans h1)
          exact Or.inr (Or.inr (by rw [← heq, hC3 y]))
        · have heq := hcode_inj (h2.symm.trans h1)
          exact Or.inr (Or.inl (by rw [← heq, hC3 y]))
        · exact Or.inr (Or.inl (hcode_inj (h2.symm.trans h1)))
        · exact Or.inl (hC_inj (hcode_inj (h2.symm.trans h1)))
        · have heq := hC_inj (hcode_inj (h2.symm.trans h1))
          exact Or.inr (Or.inr (by rw [← heq, hC3 y]))
        · exact Or.inr (Or.inr (hcode_inj (h2.symm.trans h1)))
        · exact Or.inr (Or.inl (hC_inj (hcode_inj (h2.symm.trans h1))))
        · exact Or.inl (hC_inj (hC_inj (hcode_inj (h2.symm.trans h1))))
      · rintro (rfl | rfl | rfl)
        · exact ⟨hp, rfl⟩
        · exact ⟨hp1, hrep_C p⟩
        · exact ⟨hp2, (hrep_C (C p)).trans (hrep_C p)⟩
    rw [hfilt, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  obtain ⟨m, hm⟩ := h3_dvd_rest
  show Scub.card % 3 = 1
  omega

/- ### 6. Character Expansion of `27 * M3` -/

private lemma cube_triples_eval {A : ℕ} [Fact A.Prime] (hA3 : 3 < A) (χ : CubicChar A) :
    let J := ∑ x : ZMod A, χ.f x * χ.f (1 - x)
    let Scub := (Finset.univ.filter (fun p : ZMod A × ZMod A =>
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 1 - p.1 - p.2 ≠ 0)).filter
      (fun p => χ.f p.1 = 1 ∧ χ.f p.2 = 1 ∧ χ.f (1 - p.1 - p.2) = 1)
    (27 : EisInt) * (Scub.card : EisInt) =
      ((A : EisInt) ^ 2 + 3 * (A : EisInt) + 15) - 4 * (J + eConj J) := by
  intro J Scub
  let Sval : Finset (ZMod A × ZMod A) :=
    Finset.univ.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 1 - p.1 - p.2 ≠ 0)
  have hJ_conj_sum : ∑ x : ZMod A, χ.f x * eConj (χ.f (1 - x)) = -1 := jacobi_conj_sum χ
  have hJ_conj_sum' : ∑ x : ZMod A, eConj (χ.f x) * χ.f (1 - x) = -1 := by
    have := congrArg eConj hJ_conj_sum
    rw [eConj_sum] at this
    simp_rw [eConj_mul, eConj_conj] at this
    rw [eConj_neg, eConj_one] at this
    exact this
  have hJ_norm : J * eConj J = (A : EisInt) := jacobi_norm χ
  have h27_sum : (27 : EisInt) * (Scub.card : EisInt) =
      ∑ p ∈ Sval, (1 + χ.f p.1 + eConj (χ.f p.1)) * (1 + χ.f p.2 + eConj (χ.f p.2)) *
        (1 + χ.f (1 - p.1 - p.2) + eConj (χ.f (1 - p.1 - p.2))) := by
    have hterm : ∀ p ∈ Sval,
        (1 + χ.f p.1 + eConj (χ.f p.1)) * (1 + χ.f p.2 + eConj (χ.f p.2)) *
          (1 + χ.f (1 - p.1 - p.2) + eConj (χ.f (1 - p.1 - p.2))) =
        if χ.f p.1 = 1 ∧ χ.f p.2 = 1 ∧ χ.f (1 - p.1 - p.2) = 1 then (27 : EisInt) else 0 := by
      intro p hp
      simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [χ.ind_val p.1 hp.1, χ.ind_val p.2 hp.2.1, χ.ind_val (1 - p.1 - p.2) hp.2.2]
      by_cases h1 : χ.f p.1 = 1 <;> by_cases h2 : χ.f p.2 = 1 <;> by_cases h3 : χ.f (1 - p.1 - p.2) = 1 <;>
        simp [h1, h2, h3]
      norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h27_sum]
  have hsum_all : ∀ (ψ1 ψ2 ψ3 : ZMod A → EisInt), ψ1 0 = 0 → ψ2 0 = 0 → ψ3 0 = 0 →
      ∑ p ∈ Sval, ψ1 p.1 * ψ2 p.2 * ψ3 (1 - p.1 - p.2) =
      ∑ x : ZMod A, ∑ y : ZMod A, ψ1 x * ψ2 y * ψ3 (1 - x - y) := by
    intro ψ1 ψ2 ψ3 h1 h2 h3
    rw [← Finset.sum_product']
    have hsub : ∑ p ∈ Sval, ψ1 p.1 * ψ2 p.2 * ψ3 (1 - p.1 - p.2) =
        ∑ p : ZMod A × ZMod A, ψ1 p.1 * ψ2 p.2 * ψ3 (1 - p.1 - p.2) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => ?_)
      simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases hx : p.1 = 0
      · rw [hx, h1, zero_mul, zero_mul]
      · by_cases hy : p.2 = 0
        · rw [hy, h2, mul_zero, zero_mul]
        · have hz : 1 - p.1 - p.2 = 0 := by by_contra hne; exact hp ⟨hx, hy, hne⟩
          rw [hz, h3, mul_zero]
    rw [hsub]; rfl
  have hfx_card : ∀ x : ZMod A, (Sval.filter (fun p => p.1 = x)).card =
      if x = 0 then 0 else if x = 1 then A - 1 else A - 2 := by
    intro x
    split_ifs with hx0 hx1
    · subst hx0
      have hemp : Sval.filter (fun p => p.1 = 0) = ∅ := by
        ext p; simp [Sval]; intro h1 _ _ h2; exact h1 h2
      rw [hemp, Finset.card_empty]
    · subst hx1
      have hbij : (Sval.filter (fun p => p.1 = 1)).card = (Finset.univ.erase (0 : ZMod A)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Sval, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at hp ⊢
          exact hp.1.2.1
        · intro p1 hp1 p2 hp2 h; simp only [Finset.mem_filter] at hp1 hp2; exact Prod.ext (hp1.2.trans hp2.2.symm) h
        · intro y hy; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
          refine ⟨(1, y), ?_, rfl⟩
          simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact ⟨one_ne_zero, hy, by simpa using neg_ne_zero.mpr hy⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card A]
    · have hbij : (Sval.filter (fun p => p.1 = x)).card =
          ((Finset.univ.erase (0 : ZMod A)).erase (1 - x)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Sval, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at hp ⊢
          exact ⟨fun h => hp.1.2.2 (by rw [hp.2, h]; ring), hp.1.2.1⟩
        · intro p1 hp1 p2 hp2 h; simp only [Finset.mem_filter] at hp1 hp2; exact Prod.ext (hp1.2.trans hp2.2.symm) h
        · intro y hy
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
          refine ⟨(x, y), ?_, rfl⟩
          simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact ⟨hx0, hy.2, fun h => hy.1 (by linear_combination -h)⟩
      rw [hbij, Finset.card_erase_of_mem (by simp [sub_ne_zero.mpr (Ne.symm hx1)]),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card A]
      omega
  have hS_111 : (∑ _p ∈ Sval, (1 : EisInt)) = (A : EisInt) ^ 2 - 3 * (A : EisInt) + 3 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : Sval.card = A ^ 2 - 3 * A + 3 := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := Sval) (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      simp_rw [hfx_card]
      have h10 : (1 : ZMod A) ≠ 0 := one_ne_zero
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hne0 : Finset.univ.filter (fun x : ZMod A => ¬ x = 0) = Finset.univ.erase 0 := by
        ext x; simp
      rw [hne0, Finset.sum_ite]
      have hfilt1 : (Finset.univ.erase (0 : ZMod A)).filter (fun x => x = 1) = {1} := by
        ext x; simp; intro h; subst h; exact h10
      have hfilt2 : (Finset.univ.erase (0 : ZMod A)).filter (fun x => ¬ x = 1) =
          (Finset.univ.erase (0 : ZMod A)).erase 1 := by
        ext x; simp [and_comm]
      rw [hfilt1, hfilt2, Finset.sum_singleton, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (by simp [h10]), Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card A, show A - 1 - 1 = A - 2 by omega]
      zify [show 1 ≤ A by omega, show 2 ≤ A by omega, show 3 * A ≤ A ^ 2 by nlinarith]
      ring
    rw [hcard]
    have h3A : 3 * A ≤ A ^ 2 := by nlinarith
    have h1 : ((A ^ 2 - 3 * A + 3 : ℕ) : EisInt) = ((A ^ 2 - 3 * A : ℕ) : EisInt) + 3 := by push_cast; ring
    rw [h1]
    have h2 : ((A ^ 2 - 3 * A : ℕ) : EisInt) + (3 * (A : EisInt)) = (A : EisInt) ^ 2 := by
      have : A ^ 2 - 3 * A + 3 * A = A ^ 2 := Nat.sub_add_cancel h3A
      calc ((A ^ 2 - 3 * A : ℕ) : EisInt) + 3 * (A : EisInt)
          = (((A ^ 2 - 3 * A + 3 * A : ℕ) : EisInt)) := by push_cast; ring
        _ = ((A ^ 2 : ℕ) : EisInt) := by rw [this]
        _ = (A : EisInt) ^ 2 := by push_cast; ring
    linear_combination h2
  have hS_χ11 : ∑ p ∈ Sval, χ.f p.1 = 1 := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := Sval) (t := Finset.univ)
      (g := Prod.fst) (fun _ _ => Finset.mem_univ _) (fun p => χ.f p.1)).symm
    rw [hfib]
    have hterm : ∀ x : ZMod A,
        (∑ p ∈ Sval.filter (fun p => p.1 = x), χ.f p.1) =
        ((A - 2 : ℕ) : EisInt) * χ.f x + if x = 1 then 1 else 0 := by
      intro x
      rw [Finset.sum_congr rfl (fun p hp => by simp only [Finset.mem_filter] at hp; rw [hp.2]),
        Finset.sum_const, nsmul_eq_mul, hfx_card x]
      by_cases hx0 : x = 0
      · subst hx0; simp [χ.zero]
      · by_cases hx1 : x = 1
        · subst hx1; simp only [hx0, ↓reduceIte, χ.one, mul_one]
          have : A - 2 + 1 = A - 1 := by omega
          calc ((A - 1 : ℕ) : EisInt) = ((A - 2 + 1 : ℕ) : EisInt) := by rw [this]
            _ = ((A - 2 : ℕ) : EisInt) + 1 := by push_cast; ring
        · simp [hx0, hx1]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, χ.sum, mul_zero, zero_add]
    simp
  have hSval_swap : ∀ (f : ZMod A × ZMod A → EisInt),
      ∑ p ∈ Sval, f (p.2, p.1) = ∑ p ∈ Sval, f p := by
    intro f
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.1, by rw [show 1 - p.2 - p.1 = 1 - p.1 - p.2 by ring]; exact hp.2.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by
        simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.2.1, hp.1, by rw [show 1 - p.2 - p.1 = 1 - p.1 - p.2 by ring]; exact hp.2.2⟩, rfl⟩
    · intro _ _; rfl
  have hSval_cyc : ∀ (f : ZMod A × ZMod A → EisInt),
      ∑ p ∈ Sval, f (p.2, 1 - p.1 - p.2) = ∑ p ∈ Sval, f p := by
    intro f
    refine Finset.sum_bij (fun p _ => (p.2, 1 - p.1 - p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.2.2, by rw [show 1 - p.2 - (1 - p.1 - p.2) = p.1 by ring]; exact hp.1⟩
    · intro p1 _ p2 _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2
      exact Prod.ext (by linear_combination -h2 - h1) h1
    · intro p hp
      simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(1 - p.1 - p.2, p.1), ?_, ?_⟩
      · simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.2.2, hp.1, by rw [show 1 - (1 - p.1 - p.2) - p.1 = p.2 by ring]; exact hp.2.1⟩
      · exact Prod.ext rfl (by ring)
    · intro _ _; rfl
  have hS_χχ1 : ∑ p ∈ Sval, χ.f p.1 * χ.f p.2 = -J := by
    have htot : ∑ x : ZMod A, ∑ y : ZMod A, χ.f x * χ.f y = 0 := by
      rw [← Finset.sum_mul_sum, χ.sum, zero_mul]
    have hbad : ∑ p ∈ (Finset.univ : Finset (ZMod A × ZMod A)).filter (fun p => p.1 + p.2 = 1),
        χ.f p.1 * χ.f p.2 = J := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 h12
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext h12 (by linear_combination hp1 - hp2 - h12)
      · intro x _; exact ⟨(x, 1 - x), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [show p.2 = 1 - p.1 by linear_combination hp]
    have hcomp : (∑ p ∈ Sval, χ.f p.1 * χ.f p.2) +
        (∑ p ∈ (Finset.univ : Finset (ZMod A × ZMod A)).filter (fun p => p.1 + p.2 = 1),
          χ.f p.1 * χ.f p.2) = ∑ p : ZMod A × ZMod A, χ.f p.1 * χ.f p.2 := by
      have hdisj : Disjoint Sval
          ((Finset.univ : Finset (ZMod A × ZMod A)).filter (fun p => p.1 + p.2 = 1)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hp1.2.2 (by linear_combination -hp2)
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => ?_)
      simp only [Sval, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases hx : p.1 = 0
      · rw [hx, χ.zero, zero_mul]
      · by_cases hy : p.2 = 0
        · rw [hy, χ.zero, mul_zero]
        · exfalso
          by_cases hz : 1 - p.1 - p.2 = 0
          · exact hp (Or.inr (by linear_combination -hz))
          · exact hp (Or.inl ⟨hx, hy, hz⟩)
    rw [hbad] at hcomp
    have htot' : ∑ p : ZMod A × ZMod A, χ.f p.1 * χ.f p.2 = 0 := by
      rw [show (Finset.univ : Finset (ZMod A × ZMod A)) = Finset.univ ×ˢ Finset.univ from rfl,
        Finset.sum_product, htot]
    rw [htot'] at hcomp
    linear_combination hcomp
  have hS_χc1 : ∑ p ∈ Sval, χ.f p.1 * eConj (χ.f p.2) = 1 := by
    have htot : ∑ x : ZMod A, ∑ y : ZMod A, χ.f x * eConj (χ.f y) = 0 := by
      rw [← Finset.sum_mul_sum, χ.sum, zero_mul]
    have hbad : ∑ p ∈ (Finset.univ : Finset (ZMod A × ZMod A)).filter (fun p => p.1 + p.2 = 1),
        χ.f p.1 * eConj (χ.f p.2) = -1 := by
      rw [← hJ_conj_sum]
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 h12
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext h12 (by linear_combination hp1 - hp2 - h12)
      · intro x _; exact ⟨(x, 1 - x), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [show p.2 = 1 - p.1 by linear_combination hp]
    have hcomp : (∑ p ∈ Sval, χ.f p.1 * eConj (χ.f p.2)) +
        (∑ p ∈ (Finset.univ : Finset (ZMod A × ZMod A)).filter (fun p => p.1 + p.2 = 1),
          χ.f p.1 * eConj (χ.f p.2)) = ∑ p : ZMod A × ZMod A, χ.f p.1 * eConj (χ.f p.2) := by
      have hdisj : Disjoint Sval
          ((Finset.univ : Finset (ZMod A × ZMod A)).filter (fun p => p.1 + p.2 = 1)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Sval, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hp1.2.2 (by linear_combination -hp2)
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => ?_)
      simp only [Sval, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases hx : p.1 = 0
      · rw [hx, χ.zero, zero_mul]
      · by_cases hy : p.2 = 0
        · rw [hy, χ.zero, eConj_zero, mul_zero]
        · exfalso
          by_cases hz : 1 - p.1 - p.2 = 0
          · exact hp (Or.inr (by linear_combination -hz))
          · exact hp (Or.inl ⟨hx, hy, hz⟩)
    rw [hbad] at hcomp
    have htot' : ∑ p : ZMod A × ZMod A, χ.f p.1 * eConj (χ.f p.2) = 0 := by
      rw [show (Finset.univ : Finset (ZMod A × ZMod A)) = Finset.univ ×ˢ Finset.univ from rfl,
        Finset.sum_product, htot]
    rw [htot'] at hcomp
    linear_combination hcomp
  have hS_3gen : ∀ (ψ : ZMod A → EisInt), ψ 0 = 0 →
      ∑ p ∈ Sval, χ.f p.1 * χ.f p.2 * ψ (1 - p.1 - p.2) =
      J * (∑ s : ZMod A, eConj (χ.f s) * ψ (1 - s)) := by
    intro ψ hψ0
    rw [hsum_all χ.f χ.f ψ χ.zero χ.zero hψ0]
    have hreidx : ∑ x : ZMod A, ∑ y : ZMod A, χ.f x * χ.f y * ψ (1 - x - y) =
        ∑ s : ZMod A, (∑ x : ZMod A, χ.f x * χ.f (s - x)) * ψ (1 - s) := by
      calc ∑ x : ZMod A, ∑ y : ZMod A, χ.f x * χ.f y * ψ (1 - x - y)
          = ∑ x : ZMod A, ∑ s : ZMod A, χ.f x * χ.f (s - x) * ψ (1 - s) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              refine (Finset.sum_congr rfl (fun y _ => ?_)).trans
                (Equiv.sum_comp (Equiv.addLeft x) (fun s => χ.f x * χ.f (s - x) * ψ (1 - s)))
              change χ.f x * χ.f y * ψ (1 - x - y) = χ.f x * χ.f (x + y - x) * ψ (1 - (x + y))
              congr 2 <;> ring
        _ = ∑ s : ZMod A, ∑ x : ZMod A, χ.f x * χ.f (s - x) * ψ (1 - s) := Finset.sum_comm
        _ = ∑ s : ZMod A, (∑ x : ZMod A, χ.f x * χ.f (s - x)) * ψ (1 - s) := by
              refine Finset.sum_congr rfl (fun s _ => (Finset.sum_mul _ _ _).symm)
    rw [hreidx]
    have hinner : ∀ s : ZMod A, ∑ x : ZMod A, χ.f x * χ.f (s - x) = eConj (χ.f s) * J := by
      intro s
      by_cases hs : s = 0
      · subst hs
        rw [χ.zero, eConj_zero, zero_mul]
        have h1 : ∀ x : ZMod A, χ.f x * χ.f (0 - x) = eConj (χ.f x) := by
          intro x; rw [zero_sub, χ.neg, ← sq, χ.conj]
        simp_rw [h1, χ.sum_conj]
      · have hscale : ∑ x : ZMod A, χ.f x * χ.f (s - x) = ∑ u : ZMod A, χ.f (s * u) * χ.f (s - s * u) :=
          (Equiv.sum_comp (Equiv.mulLeft₀ s hs) (fun x => χ.f x * χ.f (s - x))).symm
        rw [hscale]
        have hrew : ∀ u : ZMod A, χ.f (s * u) * χ.f (s - s * u) = eConj (χ.f s) * (χ.f u * χ.f (1 - u)) := by
          intro u
          rw [show s - s * u = s * (1 - u) by ring, χ.mul, χ.mul]
          have : χ.f s * χ.f s = eConj (χ.f s) := by rw [χ.conj, sq]
          calc χ.f s * χ.f u * (χ.f s * χ.f (1 - u)) = (χ.f s * χ.f s) * (χ.f u * χ.f (1 - u)) := by ring
            _ = eConj (χ.f s) * (χ.f u * χ.f (1 - u)) := by rw [this]
        simp_rw [hrew, ← Finset.mul_sum]
        rfl
    simp_rw [hinner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => by ring)
  have hS_χχχ : ∑ p ∈ Sval, χ.f p.1 * χ.f p.2 * χ.f (1 - p.1 - p.2) = -J := by
    rw [hS_3gen χ.f χ.zero, hJ_conj_sum']; ring
  have hS_χχc : ∑ p ∈ Sval, χ.f p.1 * χ.f p.2 * eConj (χ.f (1 - p.1 - p.2)) = (A : EisInt) := by
    rw [hS_3gen (fun z => eConj (χ.f z)) (by simp [χ.zero, eConj_zero])]
    have hJc : ∑ s : ZMod A, eConj (χ.f s) * eConj (χ.f (1 - s)) = eConj J := by
      rw [eConj_sum]; refine Finset.sum_congr rfl (fun s _ => (eConj_mul _ _).symm)
    rw [hJc, hJ_norm]
  have hAc : eConj (A : EisInt) = (A : EisInt) := by
    apply eint_ext <;> simp [eConj, eint_re_natCast, eint_im_natCast]
  have hS_c11 : ∑ p ∈ Sval, eConj (χ.f p.1) = 1 := by rw [← eConj_sum, hS_χ11, eConj_one]
  have hS_1χ1 : ∑ p ∈ Sval, χ.f p.2 = 1 := by rw [← hS_χ11]; exact hSval_swap (fun p => χ.f p.1)
  have hS_1c1 : ∑ p ∈ Sval, eConj (χ.f p.2) = 1 := by rw [← eConj_sum, hS_1χ1, eConj_one]
  have hS_11χ : ∑ p ∈ Sval, χ.f (1 - p.1 - p.2) = 1 := by rw [← hS_1χ1]; exact hSval_cyc (fun p => χ.f p.2)
  have hS_11c : ∑ p ∈ Sval, eConj (χ.f (1 - p.1 - p.2)) = 1 := by rw [← eConj_sum, hS_11χ, eConj_one]
  have hS_cc1 : ∑ p ∈ Sval, eConj (χ.f p.1) * eConj (χ.f p.2) = -eConj J := by
    have := congrArg eConj hS_χχ1; rw [eConj_sum, eConj_neg] at this; simpa [eConj_mul] using this
  have hS_cχ1 : ∑ p ∈ Sval, eConj (χ.f p.1) * χ.f p.2 = 1 := by
    have := congrArg eConj hS_χc1; rw [eConj_sum, eConj_one] at this; simpa [eConj_mul, eConj_conj] using this
  have hS_1χχ : ∑ p ∈ Sval, χ.f p.2 * χ.f (1 - p.1 - p.2) = -J := by
    rw [← hS_χχ1]; exact hSval_cyc (fun p => χ.f p.1 * χ.f p.2)
  have hS_1cc : ∑ p ∈ Sval, eConj (χ.f p.2) * eConj (χ.f (1 - p.1 - p.2)) = -eConj J := by
    have := congrArg eConj hS_1χχ; rw [eConj_sum, eConj_neg] at this; simpa [eConj_mul] using this
  have hS_1χc : ∑ p ∈ Sval, χ.f p.2 * eConj (χ.f (1 - p.1 - p.2)) = 1 := by
    rw [← hS_χc1]; exact hSval_cyc (fun p => χ.f p.1 * eConj (χ.f p.2))
  have hS_1cχ : ∑ p ∈ Sval, eConj (χ.f p.2) * χ.f (1 - p.1 - p.2) = 1 := by
    have := congrArg eConj hS_1χc; rw [eConj_sum, eConj_one] at this; simpa [eConj_mul, eConj_conj] using this
  have hS_χ1χ : ∑ p ∈ Sval, χ.f p.1 * χ.f (1 - p.1 - p.2) = -J := by
    rw [← hS_1χχ]
    have h := hSval_swap (fun p => χ.f p.2 * χ.f (1 - p.1 - p.2))
    simpa [show ∀ p : ZMod A × ZMod A, 1 - p.2 - p.1 = 1 - p.1 - p.2 by intro p; ring] using h
  have hS_c1c : ∑ p ∈ Sval, eConj (χ.f p.1) * eConj (χ.f (1 - p.1 - p.2)) = -eConj J := by
    have := congrArg eConj hS_χ1χ; rw [eConj_sum, eConj_neg] at this; simpa [eConj_mul] using this
  have hS_χ1c : ∑ p ∈ Sval, χ.f p.1 * eConj (χ.f (1 - p.1 - p.2)) = 1 := by
    rw [← hS_1χc]
    have h := hSval_swap (fun p => χ.f p.2 * eConj (χ.f (1 - p.1 - p.2)))
    simpa [show ∀ p : ZMod A × ZMod A, 1 - p.2 - p.1 = 1 - p.1 - p.2 by intro p; ring] using h
  have hS_c1χ : ∑ p ∈ Sval, eConj (χ.f p.1) * χ.f (1 - p.1 - p.2) = 1 := by
    have := congrArg eConj hS_χ1c; rw [eConj_sum, eConj_one] at this; simpa [eConj_mul, eConj_conj] using this
  have hS_ccc : ∑ p ∈ Sval, eConj (χ.f p.1) * eConj (χ.f p.2) * eConj (χ.f (1 - p.1 - p.2)) = -eConj J := by
    have := congrArg eConj hS_χχχ; rw [eConj_sum, eConj_neg] at this; simpa [eConj_mul] using this
  have hS_ccχ : ∑ p ∈ Sval, eConj (χ.f p.1) * eConj (χ.f p.2) * χ.f (1 - p.1 - p.2) = (A : EisInt) := by
    have := congrArg eConj hS_χχc; rw [eConj_sum, hAc] at this; simpa [eConj_mul, eConj_conj] using this
  have hS_cχχ : ∑ p ∈ Sval, eConj (χ.f p.1) * χ.f p.2 * χ.f (1 - p.1 - p.2) = (A : EisInt) := by
    have h := hSval_cyc (fun p => χ.f p.1 * χ.f p.2 * eConj (χ.f (1 - p.1 - p.2)))
    rw [hS_χχc] at h; rw [← h]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    dsimp only
    rw [show 1 - p.2 - (1 - p.1 - p.2) = p.1 by ring]; ring
  have hS_χcc : ∑ p ∈ Sval, χ.f p.1 * eConj (χ.f p.2) * eConj (χ.f (1 - p.1 - p.2)) = (A : EisInt) := by
    have := congrArg eConj hS_cχχ; rw [eConj_sum, hAc] at this; simpa [eConj_mul, eConj_conj] using this
  have hS_χcχ : ∑ p ∈ Sval, χ.f p.1 * eConj (χ.f p.2) * χ.f (1 - p.1 - p.2) = (A : EisInt) := by
    have h := hSval_swap (fun p => eConj (χ.f p.1) * χ.f p.2 * χ.f (1 - p.1 - p.2))
    rw [hS_cχχ] at h; rw [← h]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    dsimp only
    rw [show 1 - p.2 - p.1 = 1 - p.1 - p.2 by ring]; ring
  have hS_cχc : ∑ p ∈ Sval, eConj (χ.f p.1) * χ.f p.2 * eConj (χ.f (1 - p.1 - p.2)) = (A : EisInt) := by
    have := congrArg eConj hS_χcχ; rw [eConj_sum, hAc] at this; simpa [eConj_mul, eConj_conj] using this
  have hexpand : ∀ p : ZMod A × ZMod A,
      (1 + χ.f p.1 + eConj (χ.f p.1)) * (1 + χ.f p.2 + eConj (χ.f p.2)) *
        (1 + χ.f (1 - p.1 - p.2) + eConj (χ.f (1 - p.1 - p.2))) =
      1 + χ.f p.1 + eConj (χ.f p.1) + χ.f p.2 + eConj (χ.f p.2) +
        χ.f (1 - p.1 - p.2) + eConj (χ.f (1 - p.1 - p.2)) +
        χ.f p.1 * χ.f p.2 + eConj (χ.f p.1) * eConj (χ.f p.2) +
        χ.f p.1 * eConj (χ.f p.2) + eConj (χ.f p.1) * χ.f p.2 +
        χ.f p.2 * χ.f (1 - p.1 - p.2) + eConj (χ.f p.2) * eConj (χ.f (1 - p.1 - p.2)) +
        χ.f p.2 * eConj (χ.f (1 - p.1 - p.2)) + eConj (χ.f p.2) * χ.f (1 - p.1 - p.2) +
        χ.f p.1 * χ.f (1 - p.1 - p.2) + eConj (χ.f p.1) * eConj (χ.f (1 - p.1 - p.2)) +
        χ.f p.1 * eConj (χ.f (1 - p.1 - p.2)) + eConj (χ.f p.1) * χ.f (1 - p.1 - p.2) +
        χ.f p.1 * χ.f p.2 * χ.f (1 - p.1 - p.2) +
        eConj (χ.f p.1) * eConj (χ.f p.2) * eConj (χ.f (1 - p.1 - p.2)) +
        χ.f p.1 * χ.f p.2 * eConj (χ.f (1 - p.1 - p.2)) +
        eConj (χ.f p.1) * eConj (χ.f p.2) * χ.f (1 - p.1 - p.2) +
        χ.f p.1 * eConj (χ.f p.2) * χ.f (1 - p.1 - p.2) +
        eConj (χ.f p.1) * χ.f p.2 * eConj (χ.f (1 - p.1 - p.2)) +
        eConj (χ.f p.1) * χ.f p.2 * χ.f (1 - p.1 - p.2) +
        χ.f p.1 * eConj (χ.f p.2) * eConj (χ.f (1 - p.1 - p.2)) := by
    intro p; ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  rw [hS_111, hS_χ11, hS_c11, hS_1χ1, hS_1c1, hS_11χ, hS_11c,
    hS_χχ1, hS_cc1, hS_χc1, hS_cχ1,
    hS_1χχ, hS_1cc, hS_1χc, hS_1cχ,
    hS_χ1χ, hS_c1c, hS_χ1c, hS_c1χ,
    hS_χχχ, hS_ccc, hS_χχc, hS_ccχ, hS_χcχ, hS_cχc, hS_cχχ, hS_χcc]
  ring

/- ### 7. Main Theorem (`R3.H2`) -/

theorem OMA.solution : OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R3.H2 := by
  intro q _ hq72 hA hdvd
  set A : ℕ := q ^ 2 + q + 1
  have hA_def : A = q ^ 2 + q + 1 := rfl
  have : Fact A.Prime := ⟨hA⟩
  have hq_ge23 : 23 ≤ q := by omega
  have hA_gt3 : 3 < A := by nlinarith
  set t : ℕ := (q + 1) / 3
  have hq_eq_t : q + 1 = 3 * t := by omega
  have ht_mod3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
  have hA_sub : A - 1 = 3 * (q * t) := by
    have : A - 1 = q * (q + 1) := by rw [hA_def]; ring_nf; omega
    rw [this, hq_eq_t]; ring
  have hA_mod3 : A % 3 = 1 := by omega
  have h3q_one : (3 : ZMod A) ^ q = 1 := by
    have hA_dvd : A ∣ 3 ^ q - 1 := by
      have h2 : 2 ∣ 3 ^ q - 1 := by
        have h3odd : (3 ^ q) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
        omega
      have hmul : 2 * ((3 ^ q - 1) / 2) = 3 ^ q - 1 := Nat.mul_div_cancel' h2
      rw [← hmul]
      exact dvd_mul_of_dvd_right hdvd 2
    have h1 : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by norm_num)
    have hcast : ((3 ^ q - 1 : ℕ) : ZMod A) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hA_dvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have h3_cube_res : (3 : ZMod A) ^ ((A - 1) / 3) = 1 := by
    have hdiv : (A - 1) / 3 = q * t := by omega
    rw [hdiv, pow_mul, h3q_one, one_pow]
  obtain ⟨χ⟩ := exists_cubic_char A hA_mod3
  have hχ_three : χ.f 3 = 1 := by
    have h3ne : (3 : ZMod A) ≠ 0 := by
      intro h0
      have hA3_dvd : A ∣ 3 := (ZMod.natCast_eq_zero_iff 3 A).mp h0
      have := Nat.le_of_dvd (by norm_num) hA3_dvd
      omega
    exact (χ.eq_one_iff 3 h3ne).mpr h3_cube_res
  let J : EisInt := ∑ x : ZMod A, χ.f x * χ.f (1 - x)
  have hJ_norm : J * eConj J = (A : EisInt) := jacobi_norm χ
  have hJ_mod3 : 3 ∣ (J + 1).re ∧ 3 ∣ (J + 1).im := jacobi_mod3 q hA_def hA_gt3 χ
  have htr_J : 2 * J.re - J.im = (q : ℤ) - 1 := by
    have h3_re : 3 ∣ J.re + 1 := by simpa [eint_re_add, eint_re_one] using hJ_mod3.1
    have h3_im : 3 ∣ J.im := by simpa [eint_im_add, eint_im_one] using hJ_mod3.2
    obtain ⟨mJ, hmJ⟩ := h3_im
    have hnorm_re : J.re ^ 2 - J.re * J.im + J.im ^ 2 = (A : ℤ) := by
      have h := congrArg EisInt.re hJ_norm
      rw [mul_eConj_eq, eint_re_intCast, eint_re_natCast] at h
      exact h
    have h4A_J : 4 * (A : ℤ) = (2 * J.re - J.im) ^ 2 + 27 * mJ ^ 2 := by
      rw [← hnorm_re, hmJ]; ring
    have h4A_q : 4 * (A : ℤ) = ((q : ℤ) - 1) ^ 2 + 27 * (t : ℤ) ^ 2 := by
      have hA_cast : (A : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by
        rw [hA_def]; push_cast; ring
      have hqt : (q : ℤ) + 1 = 3 * (t : ℤ) := by exact_mod_cast hq_eq_t
      rw [hA_cast]
      nlinarith
    have hmod_J : (2 * J.re - J.im) % 3 = 1 := by obtain ⟨rJ, hrJ⟩ := h3_re; omega
    have hmod_q : ((q : ℤ) - 1) % 3 = 1 := by omega
    exact unique_four_prime_27 hA h4A_J h4A_q hmod_J hmod_q
  let Scub := (Finset.univ.filter (fun p : ZMod A × ZMod A =>
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 1 - p.1 - p.2 ≠ 0)).filter
    (fun p => χ.f p.1 = 1 ∧ χ.f p.2 = 1 ∧ χ.f (1 - p.1 - p.2) = 1)
  have hScub_mod3 : Scub.card % 3 = 1 := cube_triples_mod3 hA_gt3 χ hχ_three
  have h27_eq : (27 : EisInt) * (Scub.card : EisInt) =
      ((A : EisInt) ^ 2 + 3 * (A : EisInt) + 15) - 4 * (J + eConj J) :=
    cube_triples_eval hA_gt3 χ
  have h27_int : 27 * (Scub.card : ℤ) =
      (A : ℤ) ^ 2 + 3 * (A : ℤ) + 15 - 4 * ((q : ℤ) - 1) := by
    have h := congrArg EisInt.re h27_eq
    rw [add_eConj_eq, htr_J] at h
    have hlhs_eq : (27 : EisInt) * (Scub.card : EisInt) = ((27 * (Scub.card : ℤ) : ℤ) : EisInt) := by
      push_cast; ring
    have hrhs_eq : ((A : EisInt) ^ 2 + 3 * (A : EisInt) + 15) - 4 * (((q : ℤ) - 1 : ℤ) : EisInt) =
        (((A : ℤ) ^ 2 + 3 * (A : ℤ) + 15 - 4 * ((q : ℤ) - 1) : ℤ) : EisInt) := by
      push_cast; ring
    rw [hlhs_eq, hrhs_eq, eint_re_intCast, eint_re_intCast] at h
    exact h
  have hScub_poly : (Scub.card : ℤ) =
      3 * (t : ℤ) ^ 4 - 2 * (t : ℤ) ^ 3 + 2 * (t : ℤ) ^ 2 - (t : ℤ) + 1 := by
    have hA_cast : (A : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by rw [hA_def]; push_cast; ring
    have hqt : (q : ℤ) = 3 * (t : ℤ) - 1 := by
      have : (q : ℤ) + 1 = 3 * (t : ℤ) := by exact_mod_cast hq_eq_t
      linarith
    have h27_poly : 27 * (Scub.card : ℤ) =
        27 * (3 * (t : ℤ) ^ 4 - 2 * (t : ℤ) ^ 3 + 2 * (t : ℤ) ^ 2 - (t : ℤ) + 1) := by
      rw [h27_int, hA_cast, hqt]
      ring
    linarith
  have hmod_poly : (Scub.card : ℤ) % 3 = 0 := by
    rw [hScub_poly]
    have ht_z : (t : ℤ) % 3 = 1 ∨ (t : ℤ) % 3 = 2 := by omega
    rcases ht_z with ht1 | ht2
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, (t : ℤ) = 3 * k + 1 := ⟨(t : ℤ) / 3, by omega⟩
      rw [hk]
      have : 3 * (3 * k + 1) ^ 4 - 2 * (3 * k + 1) ^ 3 + 2 * (3 * k + 1) ^ 2 - (3 * k + 1) + 1 =
          3 * (81 * k ^ 4 + 90 * k ^ 3 + 42 * k ^ 2 + 9 * k + 1) := by ring
      rw [this]; omega
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, (t : ℤ) = 3 * k + 2 := ⟨(t : ℤ) / 3, by omega⟩
      rw [hk]
      have : 3 * (3 * k + 2) ^ 4 - 2 * (3 * k + 2) ^ 3 + 2 * (3 * k + 2) ^ 2 - (3 * k + 2) + 1 =
          3 * (81 * k ^ 4 + 198 * k ^ 3 + 186 * k ^ 2 + 79 * k + 13) := by ring
      rw [this]; omega
  omega
