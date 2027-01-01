import OMAReductions.R_MagicSquares_exists_semi_magic_square_cubes_R1
import Mathlib

/-!
Proof that positive cubes contain no nonconstant three-term arithmetic progression,
via Euler's infinite descent for `a ^ 3 + c ^ 3 = 2 * b ^ 3` using the Eisenstein integers.
-/

namespace MagicSquaresH2

/-- The ring of Eisenstein integers `a + b * ω` where `ω ^ 2 + ω + 1 = 0`. -/
private structure EInt where
  re : ℤ
  im : ℤ

namespace EInt

private lemma ext {x y : EInt} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance instDecidableEq : DecidableEq EInt := fun a b =>
  if h1 : a.re = b.re then
    if h2 : a.im = b.im then isTrue (ext h1 h2)
    else isFalse (fun h => h2 (congrArg EInt.im h))
  else isFalse (fun h => h1 (congrArg EInt.re h))

private def conj (x : EInt) : EInt := ⟨x.re - x.im, -x.im⟩

private def norm (x : EInt) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2

private instance : Zero EInt := ⟨⟨0, 0⟩⟩
private instance : One EInt := ⟨⟨1, 0⟩⟩
private instance : Add EInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg EInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub EInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul EInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
private instance : NatCast EInt := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast EInt := ⟨fun n => ⟨n, 0⟩⟩

@[simp] private lemma zero_re : (0 : EInt).re = 0 := rfl
@[simp] private lemma zero_im : (0 : EInt).im = 0 := rfl
@[simp] private lemma one_re : (1 : EInt).re = 1 := rfl
@[simp] private lemma one_im : (1 : EInt).im = 0 := rfl
@[simp] private lemma add_re (x y : EInt) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : EInt) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : EInt) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : EInt) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : EInt) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : EInt) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : EInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma mul_im (x y : EInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] private lemma natCast_re (n : ℕ) : (n : EInt).re = n := rfl
@[simp] private lemma natCast_im (n : ℕ) : (n : EInt).im = 0 := rfl
@[simp] private lemma intCast_re (n : ℤ) : (n : EInt).re = n := rfl
@[simp] private lemma intCast_im (n : ℤ) : (n : EInt).im = 0 := rfl

private instance instCommRing : CommRing EInt where
  add_assoc a b c := by apply ext <;> simp <;> ring
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply ext <;> simp <;> ring
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  npow := npowRec
  natCast_zero := by apply ext <;> simp
  natCast_succ n := by apply ext <;> simp
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext <;> simp
  sub_eq_add_neg a b := by apply ext <;> simp <;> ring
  intCast_ofNat n := by apply ext <;> simp
  intCast_negSucc n := by
    apply ext
    · simp; omega
    · simp
  mul_comm a b := by apply ext <;> simp <;> ring

private instance instNontrivial : Nontrivial EInt :=
  ⟨⟨0, 1, fun h => by have := congrArg EInt.re h; simp at this⟩⟩

private lemma norm_mul (x y : EInt) : (x * y).norm = x.norm * y.norm := by
  simp [norm]; ring

private lemma norm_conj (x : EInt) : x.conj.norm = x.norm := by
  simp [norm, conj]; ring

private lemma mul_conj (x : EInt) : x * x.conj = ⟨x.norm, 0⟩ := by
  apply ext <;> simp [conj, norm] <;> ring

private lemma norm_nonneg (x : EInt) : 0 ≤ x.norm := by
  dsimp [norm]
  nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

private lemma norm_eq_zero {x : EInt} : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by dsimp [norm] at h; linarith
    have him : x.im = 0 := by nlinarith
    have hre : x.re = 0 := by nlinarith
    exact ext hre him
  · rintro rfl
    simp [norm]

private lemma norm_pos {x : EInt} (hx : x ≠ 0) : 0 < x.norm :=
  lt_of_le_of_ne (norm_nonneg x) (Ne.symm (mt norm_eq_zero.mp hx))

private def ediv (x y : EInt) : EInt :=
  let z := x * y.conj
  let n := y.norm
  ⟨(2 * z.re + n) / (2 * n), (2 * z.im + n) / (2 * n)⟩

private def emod (x y : EInt) : EInt :=
  x - y * ediv x y

private lemma round_bound (a n : ℤ) (hn : 0 < n) :
    -n ≤ 2 * (a - n * ((2 * a + n) / (2 * n))) ∧
    2 * (a - n * ((2 * a + n) / (2 * n))) ≤ n := by
  have hdiv := Int.mul_ediv_add_emod (2 * a + n) (2 * n)
  have hlo : 0 ≤ (2 * a + n) % (2 * n) := Int.emod_nonneg _ (by omega)
  have hhi : (2 * a + n) % (2 * n) < 2 * n := Int.emod_lt_of_pos _ (by omega)
  have hmul : 2 * n * ((2 * a + n) / (2 * n)) = 2 * (n * ((2 * a + n) / (2 * n))) := by ring
  omega

private lemma norm_emod_lt (x : EInt) {y : EInt} (hy : y ≠ 0) : (emod x y).norm < y.norm := by
  set n := y.norm
  have hn : 0 < n := norm_pos hy
  set z := x * y.conj
  set q := ediv x y
  set r := emod x y
  have hry : r * y.conj = ⟨z.re - n * q.re, z.im - n * q.im⟩ := by
    apply ext <;> simp [r, emod, z, n, conj, norm] <;> ring
  have hr1 : -n ≤ 2 * (z.re - n * q.re) ∧ 2 * (z.re - n * q.re) ≤ n :=
    round_bound z.re n hn
  have hr2 : -n ≤ 2 * (z.im - n * q.im) ∧ 2 * (z.im - n * q.im) ≤ n :=
    round_bound z.im n hn
  have hlt : (r * y.conj).norm < n * n := by
    rw [hry]
    dsimp [norm]
    set r1 := z.re - n * q.re
    set r2 := z.im - n * q.im
    have h1 : (2 * r1) ^ 2 ≤ n ^ 2 := by nlinarith
    have h2 : (2 * r2) ^ 2 ≤ n ^ 2 := by nlinarith
    have h3 : -(2 * r1) * (2 * r2) ≤ n ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ n + 2 * r1 by linarith) (show 0 ≤ n + 2 * r2 by linarith),
                 mul_nonneg (show 0 ≤ n - 2 * r1 by linarith) (show 0 ≤ n - 2 * r2 by linarith)]
    nlinarith
  rw [norm_mul, norm_conj] at hlt
  nlinarith

private noncomputable instance instEuclideanDomain : EuclideanDomain EInt :=
  { instCommRing, instNontrivial with
    quotient := ediv
    remainder := emod
    quotient_zero := fun x => by apply ext <;> simp [ediv, conj, norm]
    quotient_mul_add_remainder_eq := fun x y => by simp [emod]
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (fun x : EInt => x.norm.natAbs)).wf
    remainder_lt := fun x y hy => by
      have hlt := norm_emod_lt x hy
      have h1 := norm_nonneg (emod x y)
      have h2 := norm_nonneg y
      omega
    mul_left_not_lt := fun x y hy => by
      intro h
      have h1 := norm_nonneg x
      have h2 := norm_pos hy
      have hm := norm_mul x y
      have h3 := norm_nonneg (x * y)
      have : (x * y).norm < x.norm := by omega
      nlinarith }

private lemma norm_dvd_of_dvd {x y : EInt} (h : x ∣ y) : x.norm ∣ y.norm := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k.norm, norm_mul x k⟩

private lemma isUnit_of_norm_eq_one {u : EInt} (h : u.norm = 1) : IsUnit u :=
  isUnit_iff_exists_inv.mpr ⟨u.conj, by rw [mul_conj, h]; rfl⟩

private lemma norm_eq_one_of_isUnit {u : EInt} (hu : IsUnit u) : u.norm = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hmul : u.norm * v.norm = 1 := by
    rw [← norm_mul, hv]; simp [norm]
  have h1 := norm_nonneg u
  have h2 := norm_nonneg v
  have hv1 : 1 ≤ v.norm := by
    by_contra hv0
    have : v.norm = 0 := by omega
    rw [this, mul_zero] at hmul
    omega
  nlinarith

private lemma units_cases {u : EInt} (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  have h : u.re ^ 2 - u.re * u.im + u.im ^ 2 = 1 := norm_eq_one_of_isUnit hu
  have hsq : (2 * u.re - u.im) ^ 2 + 3 * u.im ^ 2 = 4 := by linarith
  have him_bnd : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
  rcases him with h2 | h2 | h2
  · have hre_bnd : -1 ≤ u.re ∧ u.re ≤ 0 := by constructor <;> nlinarith
    have hre : u.re = -1 ∨ u.re = 0 := by omega
    rcases hre with h1 | h1
    · right; right; right; right; right; exact ext h1 h2
    · right; right; right; left; exact ext h1 h2
  · have hre_bnd : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith
    have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
    rcases hre with h1 | h1 | h1
    · right; left; exact ext h1 h2
    · exfalso; nlinarith
    · left; exact ext h1 h2
  · have hre_bnd : 0 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith
    have hre : u.re = 0 ∨ u.re = 1 := by omega
    rcases hre with h1 | h1
    · right; right; left; exact ext h1 h2
    · right; right; right; right; left; exact ext h1 h2

private lemma cube_eq (w : EInt) :
    w ^ 3 = ⟨w.re ^ 3 - 3 * w.re * w.im ^ 2 + w.im ^ 3, 3 * w.re * w.im * (w.re - w.im)⟩ := by
  have h3 : w ^ 3 = w * (w * w) := by ring
  rw [h3]
  apply ext <;> simp <;> ring

private lemma two_dvd_cube_im (w : EInt) : (2 : ℤ) ∣ (w ^ 3).im := by
  rw [cube_eq]
  dsimp only
  rcases Int.even_or_odd w.re with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨3 * a * w.im * (w.re - w.im), by rw [ha]; ring⟩
  · rcases Int.even_or_odd w.im with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨3 * w.re * b * (w.re - w.im), by rw [hb]; ring⟩
    · exact ⟨3 * w.re * w.im * (a - b), by rw [ha, hb]; ring⟩

end EInt

/-- Euler's Lemma: if `x` and `y` are coprime integers of opposite parity with `3 ∤ x` and
`x ^ 2 + 3 * y ^ 2 = z ^ 3`, then `x = m * (m ^ 2 - 9 * n ^ 2)` and `y = 3 * n * (m ^ 2 - n ^ 2)`. -/
private lemma euler_lemma {x y z : ℤ}
    (hcop : IsCoprime x y) (hodd : ¬ (2 : ℤ) ∣ x + y) (h3 : ¬ (3 : ℤ) ∣ x)
    (heq : x ^ 2 + 3 * y ^ 2 = z ^ 3) :
    ∃ m n : ℤ, x = m * (m ^ 2 - 9 * n ^ 2) ∧ y = 3 * n * (m ^ 2 - n ^ 2) := by
  let α : EInt := ⟨x + y, 2 * y⟩
  let β : EInt := ⟨x - y, -2 * y⟩
  have hmul : α * β = (z : EInt) ^ 3 := by
    rw [← Int.cast_pow]
    apply EInt.ext
    · simp only [EInt.mul_re, EInt.intCast_re, α, β]
      linarith
    · simp only [EInt.mul_im, EInt.intCast_im, α, β]
      ring
  have hcop_ab : IsCoprime α β := by
    let g := EuclideanDomain.gcd α β
    have hgα : g ∣ α := EuclideanDomain.gcd_dvd_left α β
    have hgβ : g ∣ β := EuclideanDomain.gcd_dvd_right α β
    have hgn1 : g.norm ∣ x ^ 2 + 3 * y ^ 2 := by
      have := EInt.norm_dvd_of_dvd hgα
      have hα : α.norm = x ^ 2 + 3 * y ^ 2 := by simp [EInt.norm, α]; ring
      rwa [hα] at this
    have hgn2 : g.norm ∣ 4 * x ^ 2 := by
      have := EInt.norm_dvd_of_dvd (dvd_add hgα hgβ)
      have hsum : (α + β).norm = 4 * x ^ 2 := by simp [EInt.norm, α, β]; ring
      rwa [hsum] at this
    have hgn3 : g.norm ∣ 12 * y ^ 2 := by
      have := EInt.norm_dvd_of_dvd (dvd_sub hgα hgβ)
      have hdiff : (α - β).norm = 12 * y ^ 2 := by simp [EInt.norm, α, β]; ring
      rwa [hdiff] at this
    have h2 : ¬ (2 : ℤ) ∣ g.norm := by
      intro hd
      have h2sum : (2 : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := dvd_trans hd hgn1
      have h2sq : (2 : ℤ) ∣ (x + y) ^ 2 := by
        rcases h2sum with ⟨k, hk⟩
        exact ⟨k + x * y - y ^ 2, by linarith⟩
      exact hodd (Int.prime_two.dvd_of_dvd_pow h2sq)
    have h3g : ¬ (3 : ℤ) ∣ g.norm := by
      intro hd
      have h3sum : (3 : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := dvd_trans hd hgn1
      have h3sq : (3 : ℤ) ∣ x ^ 2 := by
        rcases h3sum with ⟨k, hk⟩
        exact ⟨k - y ^ 2, by linarith⟩
      exact h3 (Int.prime_three.dvd_of_dvd_pow h3sq)
    have hc2 : IsCoprime g.norm 2 := (Int.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have hc3 : IsCoprime g.norm 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3g).symm
    have hc4 : IsCoprime g.norm 4 := by
      simpa [show (4 : ℤ) = 2 * 2 by norm_num] using hc2.mul_right hc2
    have hc12 : IsCoprime g.norm 12 := by
      simpa [show (12 : ℤ) = 4 * 3 by norm_num] using hc4.mul_right hc3
    have hgx : g.norm ∣ x ^ 2 := hc4.dvd_of_dvd_mul_left hgn2
    have hgy : g.norm ∣ y ^ 2 := hc12.dvd_of_dvd_mul_left hgn3
    have hg1 : g.norm ∣ 1 := by
      have hcop2 : IsCoprime (x ^ 2) (y ^ 2) := (hcop.pow_left (m := 2)).pow_right (n := 2)
      obtain ⟨s, t, hst⟩ := hcop2
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hgx s) (dvd_mul_of_dvd_right hgy t)
    have hgn_one : g.norm = 1 := by
      have hnn := EInt.norm_nonneg g
      rcases hg1 with ⟨k, hk⟩
      have hpos : 0 < g.norm := by
        by_contra h0
        have : g.norm = 0 := by omega
        rw [this, zero_mul] at hk
        omega
      have hkpos : 1 ≤ k := by
        by_contra hk0
        have : g.norm * k ≤ 0 := by nlinarith
        omega
      nlinarith
    obtain ⟨gi, hgi⟩ := (EInt.isUnit_of_norm_eq_one hgn_one).exists_right_inv
    refine ⟨EuclideanDomain.gcdA α β * gi, EuclideanDomain.gcdB α β * gi, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab α β
    calc
      EuclideanDomain.gcdA α β * gi * α + EuclideanDomain.gcdB α β * gi * β
          = (α * EuclideanDomain.gcdA α β + β * EuclideanDomain.gcdB α β) * gi := by ring
      _ = g * gi := by rw [← hbez]
      _ = 1 := hgi
  obtain ⟨w, u, hwu⟩ := exists_associated_pow_of_mul_eq_pow' hcop_ab hmul
  have hex_cube : ∃ w0 : EInt, w0 ^ 3 = α := by
    have h2b : (2 : ℤ) ∣ (w ^ 3).im := EInt.two_dvd_cube_im w
    rcases EInt.units_cases u.isUnit with hu | hu | hu | hu | hu | hu
    · refine ⟨w, ?_⟩
      have : (u : EInt) = 1 := hu
      simpa [this] using hwu
    · refine ⟨-w, ?_⟩
      have : (u : EInt) = -1 := hu
      calc (-w) ^ 3 = w ^ 3 * (-1) := by ring
        _ = α := by simpa [this] using hwu
    · exfalso
      have hre := congrArg EInt.re hwu
      simp only [EInt.mul_re, hu, α] at hre
      rcases h2b with ⟨k, hk⟩
      exact hodd ⟨-k, by linarith⟩
    · exfalso
      have hre := congrArg EInt.re hwu
      simp only [EInt.mul_re, hu, α] at hre
      rcases h2b with ⟨k, hk⟩
      exact hodd ⟨k, by linarith⟩
    · exfalso
      have hre := congrArg EInt.re hwu
      have him := congrArg EInt.im hwu
      simp only [EInt.mul_re, EInt.mul_im, hu, α] at hre him
      rcases h2b with ⟨k, hk⟩
      exact hodd ⟨y - k, by linarith⟩
    · exfalso
      have hre := congrArg EInt.re hwu
      have him := congrArg EInt.im hwu
      simp only [EInt.mul_re, EInt.mul_im, hu, α] at hre him
      rcases h2b with ⟨k, hk⟩
      exact hodd ⟨y + k, by linarith⟩
  obtain ⟨w0, hw0⟩ := hex_cube
  have hex_even : ∃ w1 : EInt, w1 ^ 3 = α ∧ (2 : ℤ) ∣ w1.im := by
    let ω : EInt := ⟨0, 1⟩
    have hω3 : ω ^ 3 = 1 := by
      have : ω ^ 3 = ω * (ω * ω) := by ring
      rw [this]; apply EInt.ext <;> simp [ω]
    by_cases h1 : (2 : ℤ) ∣ w0.im
    · exact ⟨w0, hw0, h1⟩
    · by_cases h2 : (2 : ℤ) ∣ w0.re
      · refine ⟨ω ^ 2 * w0, ?_, ?_⟩
        · calc (ω ^ 2 * w0) ^ 3 = (ω ^ 3) ^ 2 * w0 ^ 3 := by ring
            _ = α := by rw [hω3, hw0]; ring
        · have hω2 : ω ^ 2 = ⟨-1, -1⟩ := by
            rw [sq]; apply EInt.ext <;> simp [ω]
          rw [hω2]
          simp only [EInt.mul_im]
          rcases h2 with ⟨k, hk⟩
          exact ⟨-k, by linarith⟩
      · refine ⟨ω * w0, ?_, ?_⟩
        · calc (ω * w0) ^ 3 = ω ^ 3 * w0 ^ 3 := by ring
            _ = α := by rw [hω3, hw0]; ring
        · simp only [EInt.mul_im, ω]
          omega
  obtain ⟨w1, hw1, n, hn⟩ := hex_even
  let m : ℤ := w1.re - n
  have hw1_eq : w1 = ⟨m + n, 2 * n⟩ := EInt.ext (by dsimp [m]; omega) hn
  rw [hw1_eq, EInt.cube_eq] at hw1
  have hre := congrArg EInt.re hw1
  have him := congrArg EInt.im hw1
  dsimp only [α] at hre him
  refine ⟨m, n, ?_, ?_⟩
  · linarith
  · linarith

private lemma int_cube_of_associated_cube {d a : ℤ} (h : Associated (d ^ 3) a) :
    ∃ x : ℤ, a = x ^ 3 := by
  obtain ⟨u, hu⟩ := h
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨d, by simpa using hu.symm⟩
  · exact ⟨-d, by
      have : d ^ 3 * (-1 : ℤ) = a := by simpa using hu
      linarith⟩

private lemma int_exists_cube_of_mul_eq_cube {a b c : ℤ} (hab : IsCoprime a b)
    (h : a * b = c ^ 3) : (∃ x : ℤ, a = x ^ 3) ∧ (∃ y : ℤ, b = y ^ 3) := by
  constructor
  · obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hab h
    exact int_cube_of_associated_cube hd
  · obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hab.symm (mul_comm a b ▸ h)
    exact int_cube_of_associated_cube hd

private lemma int_exists_cube_of_mul3_eq_cube {a b c d : ℤ}
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h : a * b * c = d ^ 3) :
    (∃ x : ℤ, a = x ^ 3) ∧ (∃ y : ℤ, b = y ^ 3) ∧ (∃ z : ℤ, c = z ^ 3) := by
  obtain ⟨⟨t, ht⟩, hz⟩ := int_exists_cube_of_mul_eq_cube (hac.mul_left hbc) h
  obtain ⟨hx, hy⟩ := int_exists_cube_of_mul_eq_cube hab ht
  exact ⟨hx, hy, hz⟩

private lemma int_cube_inj {x y : ℤ} (h : x ^ 3 = y ^ 3) : x = y := by
  have h1 : (x - y) * ((2 * x + y) ^ 2 + 3 * y ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · have hy : y = 0 := by nlinarith
    have hx : x = 0 := by nlinarith
    omega

private lemma isCoprime_of_no_prime_dvd {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ b) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hg
  have hg_pos : 0 < Int.gcd a b := by
    rcases hne with ha | hb
    · exact Nat.pos_of_ne_zero (fun h0 => ha (Int.gcd_eq_zero_iff.mp h0).1)
    · exact Nat.pos_of_ne_zero (fun h0 => hb (Int.gcd_eq_zero_iff.mp h0).2)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  have hpa : (p : ℤ) ∣ a := dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_left a b)
  have hpb : (p : ℤ) ∣ b := dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_right a b)
  exact h p hp hpa hpb

/-- Descent step when `3 ∣ p`. -/
private lemma descent_dvd_three {p q b : ℤ} (hp_ne : p ≠ 0) (hb : b ≠ 0)
    (hodd_pq : ¬ (2 : ℤ) ∣ p + q) (hcop_pq : IsCoprime p q)
    (hpeq : p * (p ^ 2 + 3 * q ^ 2) = b ^ 3) (h3p : (3 : ℤ) ∣ p) :
    ∃ A B C : ℤ, B.natAbs < b.natAbs ∧ B ≠ 0 ∧ A ≠ C ∧ A ^ 3 + C ^ 3 = 2 * B ^ 3 := by
  rcases h3p with ⟨p1, hp1⟩
  have hp1_ne : p1 ≠ 0 := fun h0 => hp_ne (by rw [hp1, h0, mul_zero])
  have h3q : ¬ (3 : ℤ) ∣ q := by
    intro h3q'
    obtain ⟨s, t, hst⟩ := hcop_pq
    have : (3 : ℤ) ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right ⟨p1, hp1⟩ s) (dvd_mul_of_dvd_right h3q' t)
    omega
  have hcop_qp1 : IsCoprime q p1 := by
    obtain ⟨s, t, hst⟩ := hcop_pq
    rw [hp1] at hst
    exact ⟨t, 3 * s, by linarith⟩
  have hodd_qp1 : ¬ (2 : ℤ) ∣ q + p1 := by omega
  have h9 : 9 * p1 * (q ^ 2 + 3 * p1 ^ 2) = b ^ 3 := by
    rw [← hpeq, hp1]; ring
  have h3b : (3 : ℤ) ∣ b :=
    Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨3 * p1 * (q ^ 2 + 3 * p1 ^ 2), by linarith⟩
  rcases h3b with ⟨b1, hb1⟩
  have hb1_ne : b1 ≠ 0 := fun h0 => hb (by rw [hb1, h0, mul_zero])
  have h3p1_eq : p1 * (q ^ 2 + 3 * p1 ^ 2) = 3 * b1 ^ 3 := by
    have : 9 * (p1 * (q ^ 2 + 3 * p1 ^ 2)) = 9 * (3 * b1 ^ 3) := by
      calc 9 * (p1 * (q ^ 2 + 3 * p1 ^ 2)) = b ^ 3 := by linarith
        _ = 9 * (3 * b1 ^ 3) := by rw [hb1]; ring
    linarith
  have h3_ndvd_quad : ¬ (3 : ℤ) ∣ q ^ 2 + 3 * p1 ^ 2 := by
    intro hd
    rcases hd with ⟨k, hk⟩
    exact h3q (Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨k - p1 ^ 2, by linarith⟩)
  have h3p1 : (3 : ℤ) ∣ p1 := by
    have h3mul : (3 : ℤ) ∣ p1 * (q ^ 2 + 3 * p1 ^ 2) := ⟨b1 ^ 3, h3p1_eq⟩
    rcases Int.prime_three.dvd_or_dvd h3mul with h | h
    · exact h
    · exact absurd h h3_ndvd_quad
  rcases h3p1 with ⟨p2, hp2⟩
  have hp2_ne : p2 ≠ 0 := fun h0 => hp1_ne (by rw [hp2, h0, mul_zero])
  have hp2_eq : p2 * (q ^ 2 + 3 * p1 ^ 2) = b1 ^ 3 := by
    have : 3 * (p2 * (q ^ 2 + 3 * p1 ^ 2)) = 3 * b1 ^ 3 := by rw [← h3p1_eq, hp2]; ring
    linarith
  have hcop_p2_quad : IsCoprime p2 (q ^ 2 + 3 * p1 ^ 2) := by
    have hcop_p2_q : IsCoprime p2 q := by
      obtain ⟨s, t, hst⟩ := hcop_qp1
      rw [hp2] at hst
      exact ⟨3 * t, s, by linarith⟩
    have hcop_p2_q2 : IsCoprime p2 (q ^ 2) := hcop_p2_q.pow_right (n := 2)
    obtain ⟨s, t, hst⟩ := hcop_p2_q2
    refine ⟨s - 27 * p2 * t, t, ?_⟩
    rw [hp2]
    nlinarith
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := int_exists_cube_of_mul_eq_cube hcop_p2_quad hp2_eq
  have huv : u * v = b1 := int_cube_inj (by rw [mul_pow, ← hu, ← hv, hp2_eq])
  have hu_ne : u ≠ 0 := fun h0 => hp2_ne (by rw [hu, h0]; norm_num)
  have hv_ne : v ≠ 0 := fun h0 => hb1_ne (by rw [← huv, h0, mul_zero])
  obtain ⟨m, r, hm_eq, hr_eq⟩ := euler_lemma hcop_qp1 hodd_qp1 h3q hv
  have hm_ne : m ≠ 0 := fun h0 => h3q (by rw [hm_eq, h0]; simp)
  have hr_ne : r ≠ 0 := fun h0 => hp1_ne (by rw [hr_eq, h0]; simp)
  have hcop_mr : IsCoprime m r := by
    refine isCoprime_of_no_prime_dvd (Or.inl hm_ne) ?_
    intro d hd hdm hdr
    have hdq : (d : ℤ) ∣ q := hm_eq ▸ dvd_mul_of_dvd_left hdm _
    have hdp1 : (d : ℤ) ∣ p1 := hr_eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdr 3) _
    obtain ⟨s, t, hst⟩ := hcop_qp1
    have hd1 : (d : ℤ) ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hdq s) (dvd_mul_of_dvd_right hdp1 t)
    exact hd.not_dvd_one (Int.ofNat_dvd.mp hd1)
  have hodd_mr : ¬ (2 : ℤ) ∣ m + r := by
    intro h2mr
    have h2p1 : (2 : ℤ) ∣ p1 := by
      rw [hr_eq]
      have : m ^ 2 - r ^ 2 = (m + r) * (m - r) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2mr _) _
    have h2q : (2 : ℤ) ∣ q := by
      rw [hm_eq]
      have : m ^ 2 - 9 * r ^ 2 = (m + r) * (m - r) - 8 * r ^ 2 := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left h2mr _) ⟨4 * r ^ 2, by ring⟩) m
    exact hodd_qp1 (dvd_add h2q h2p1)
  have hfac : r * (m - r) * (m + r) = u ^ 3 := by
    have : 3 * (r * (m - r) * (m + r)) = 3 * u ^ 3 := by
      calc 3 * (r * (m - r) * (m + r)) = 3 * r * (m ^ 2 - r ^ 2) := by ring
        _ = p1 := hr_eq.symm
        _ = 3 * u ^ 3 := by rw [hp2, hu]
    linarith
  have hcop1 : IsCoprime r (m - r) := by
    obtain ⟨s, t, hst⟩ := hcop_mr
    exact ⟨t + s, s, by linarith⟩
  have hcop2 : IsCoprime r (m + r) := by
    obtain ⟨s, t, hst⟩ := hcop_mr
    exact ⟨t - s, s, by linarith⟩
  have hcop3 : IsCoprime (m - r) (m + r) := by
    refine isCoprime_of_no_prime_dvd (Or.inr (fun h0 => hodd_mr (by rw [h0]; simp))) ?_
    intro d hd hd1 hd2
    have hd2m : (d : ℤ) ∣ 2 * m := by
      have : 2 * m = (m - r) + (m + r) := by ring
      rw [this]; exact dvd_add hd1 hd2
    have hd2r : (d : ℤ) ∣ 2 * r := by
      have : 2 * r = (m + r) - (m - r) := by ring
      rw [this]; exact dvd_sub hd2 hd1
    have hd_ne2 : d ≠ 2 := fun h0 => by subst h0; exact hodd_mr hd2
    have hd_prime : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
    have hd_ndvd2 : ¬ (d : ℤ) ∣ 2 := fun h0 => by
      have hdiv : d ∣ 2 := Int.ofNat_dvd.mp h0
      have hle := Nat.le_of_dvd (by decide) hdiv
      have h2 := hd.two_le
      omega
    have hdm : (d : ℤ) ∣ m := (hd_prime.dvd_or_dvd hd2m).resolve_left hd_ndvd2
    have hdr : (d : ℤ) ∣ r := (hd_prime.dvd_or_dvd hd2r).resolve_left hd_ndvd2
    obtain ⟨s, t, hst⟩ := hcop_mr
    have hd1' : (d : ℤ) ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hdm s) (dvd_mul_of_dvd_right hdr t)
    exact hd.not_dvd_one (Int.ofNat_dvd.mp hd1')
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩⟩ :=
    int_exists_cube_of_mul3_eq_cube hcop1 hcop2 hcop3 hfac
  have hA_ne : A ≠ 0 := fun h0 => hr_ne (by rw [hA, h0]; norm_num)
  have hB_ne : B ≠ 0 := fun h0 => hu_ne (eq_zero_of_pow_eq_zero (by rw [← hfac, hB, h0]; norm_num))
  have hC_ne : C ≠ 0 := fun h0 => hu_ne (eq_zero_of_pow_eq_zero (by rw [← hfac, hC, h0]; norm_num))
  have hABC : A * B * C = u := int_cube_inj (by
    calc (A * B * C) ^ 3 = A ^ 3 * B ^ 3 * C ^ 3 := by ring
      _ = r * (m - r) * (m + r) := by rw [← hA, ← hB, ← hC]
      _ = u ^ 3 := hfac)
  have hnew_eq : C ^ 3 + (-B) ^ 3 = 2 * A ^ 3 := by
    have h1 : (-B) ^ 3 = -B ^ 3 := by ring
    rw [h1, ← hC, ← hB, ← hA]
    ring
  have hnew_ne : C ≠ -B := fun h0 => hm_ne (by
    have h1 : C ^ 3 - (-B) ^ 3 = 0 := by rw [h0]; ring
    have h2 : (-B) ^ 3 = -B ^ 3 := by ring
    rw [h2, ← hC, ← hB] at h1
    linarith)
  have hlt : A.natAbs < b.natAbs := by
    have hbeq : b = 3 * A * B * C * v := by
      calc b = 3 * b1 := hb1
        _ = 3 * (u * v) := by rw [huv]
        _ = 3 * (A * B * C * v) := by rw [hABC]
        _ = 3 * A * B * C * v := by ring
    rw [hbeq]
    simp only [Int.natAbs_mul]
    have hA_pos : 0 < A.natAbs := Int.natAbs_pos.mpr hA_ne
    have hB_pos : 0 < B.natAbs := Int.natAbs_pos.mpr hB_ne
    have hC_pos : 0 < C.natAbs := Int.natAbs_pos.mpr hC_ne
    have hv_pos : 0 < v.natAbs := Int.natAbs_pos.mpr hv_ne
    have h1 : 1 ≤ B.natAbs * C.natAbs * v.natAbs :=
      Nat.mul_pos (Nat.mul_pos hB_pos hC_pos) hv_pos
    have h3eq : (3 : ℤ).natAbs = 3 := rfl
    rw [h3eq]
    calc A.natAbs = A.natAbs * 1 := (mul_one _).symm
      _ < A.natAbs * (3 * (B.natAbs * C.natAbs * v.natAbs)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hA_pos
      _ = 3 * A.natAbs * B.natAbs * C.natAbs * v.natAbs := by ring
  exact ⟨C, A, -B, hlt, hA_ne, hnew_ne, hnew_eq⟩

/-- Descent step when `3 ∤ p`. -/
private lemma descent_not_dvd_three {p q b : ℤ} (hp_ne : p ≠ 0) (hq_ne : q ≠ 0)
    (hodd_pq : ¬ (2 : ℤ) ∣ p + q) (hcop_pq : IsCoprime p q)
    (hpeq : p * (p ^ 2 + 3 * q ^ 2) = b ^ 3) (h3p : ¬ (3 : ℤ) ∣ p) :
    ∃ A B C : ℤ, B.natAbs < b.natAbs ∧ B ≠ 0 ∧ A ≠ C ∧ A ^ 3 + C ^ 3 = 2 * B ^ 3 := by
  have hcop_p_quad : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
    have hc3 : IsCoprime p 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3p).symm
    have hc3q2 : IsCoprime p (3 * q ^ 2) := hc3.mul_right (hcop_pq.pow_right (n := 2))
    obtain ⟨s, t, hst⟩ := hc3q2
    refine ⟨s - p * t, t, ?_⟩
    nlinarith
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := int_exists_cube_of_mul_eq_cube hcop_p_quad hpeq
  have huv : u * v = b := int_cube_inj (by rw [mul_pow, ← hu, ← hv, hpeq])
  have hu_ne : u ≠ 0 := fun h0 => hp_ne (by rw [hu, h0]; norm_num)
  have hv_ge2 : 2 ≤ v.natAbs := by
    have hv3 : 4 ≤ v ^ 3 := by
      rw [← hv]
      have hp2 : 1 ≤ p ^ 2 := by
        have : p ≤ -1 ∨ 1 ≤ p := by omega
        rcases this with h | h <;> nlinarith
      have hq2 : 1 ≤ q ^ 2 := by
        have : q ≤ -1 ∨ 1 ≤ q := by omega
        rcases this with h | h <;> nlinarith
      nlinarith
    have hv_pos : 0 < v := by
      by_contra hv0
      have : v ^ 3 ≤ 0 := by nlinarith [sq_nonneg v]
      linarith
    have hv_ge : 2 ≤ v := by
      by_contra hv1
      have : v = 1 := by omega
      rw [this] at hv3
      norm_num at hv3
    omega
  obtain ⟨m, r, hm_eq, hr_eq⟩ := euler_lemma hcop_pq hodd_pq h3p hv
  have hm_ne : m ≠ 0 := fun h0 => hp_ne (by rw [hm_eq, h0]; simp)
  have hr_ne : r ≠ 0 := fun h0 => hq_ne (by rw [hr_eq, h0]; simp)
  have h3m : ¬ (3 : ℤ) ∣ m := fun h0 => h3p (hm_eq ▸ dvd_mul_of_dvd_left h0 _)
  have hcop_mr : IsCoprime m r := by
    refine isCoprime_of_no_prime_dvd (Or.inl hm_ne) ?_
    intro d hd hdm hdr
    have hdp : (d : ℤ) ∣ p := hm_eq ▸ dvd_mul_of_dvd_left hdm _
    have hdq : (d : ℤ) ∣ q := hr_eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdr 3) _
    obtain ⟨s, t, hst⟩ := hcop_pq
    have hd1 : (d : ℤ) ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hdp s) (dvd_mul_of_dvd_right hdq t)
    exact hd.not_dvd_one (Int.ofNat_dvd.mp hd1)
  have hodd_mr : ¬ (2 : ℤ) ∣ m + r := by
    intro h2mr
    have h2p : (2 : ℤ) ∣ p := by
      rw [hm_eq]
      have : m ^ 2 - 9 * r ^ 2 = (m + r) * (m - r) - 8 * r ^ 2 := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left h2mr _) ⟨4 * r ^ 2, by ring⟩) m
    have h2q : (2 : ℤ) ∣ q := by
      rw [hr_eq]
      have : m ^ 2 - r ^ 2 = (m + r) * (m - r) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2mr _) _
    exact hodd_pq (dvd_add h2p h2q)
  have hfac : m * (m - 3 * r) * (m + 3 * r) = u ^ 3 := by
    calc m * (m - 3 * r) * (m + 3 * r) = m * (m ^ 2 - 9 * r ^ 2) := by ring
      _ = p := hm_eq.symm
      _ = u ^ 3 := hu
  have hc3m : IsCoprime m 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3m).symm
  have hc_m_3r : IsCoprime m (3 * r) := hc3m.mul_right hcop_mr
  have hcop1 : IsCoprime m (m - 3 * r) := by
    obtain ⟨s, t, hst⟩ := hc_m_3r
    exact ⟨s + t, -t, by linarith⟩
  have hcop2 : IsCoprime m (m + 3 * r) := by
    obtain ⟨s, t, hst⟩ := hc_m_3r
    exact ⟨s - t, t, by linarith⟩
  have hcop3 : IsCoprime (m - 3 * r) (m + 3 * r) := by
    refine isCoprime_of_no_prime_dvd (Or.inr (fun h0 => hodd_mr (by omega))) ?_
    intro d hd hd1 hd2
    have hd2m : (d : ℤ) ∣ 2 * m := by
      have : 2 * m = (m - 3 * r) + (m + 3 * r) := by ring
      rw [this]; exact dvd_add hd1 hd2
    have hd6r : (d : ℤ) ∣ 6 * r := by
      have : 6 * r = (m + 3 * r) - (m - 3 * r) := by ring
      rw [this]; exact dvd_sub hd2 hd1
    have hd_ne2 : d ≠ 2 := fun h0 => by
      subst h0
      rcases hd2 with ⟨k, hk⟩
      push_cast at hk
      exact hodd_mr ⟨k - r, by linarith⟩
    have hd_prime : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
    have hd_ndvd2 : ¬ (d : ℤ) ∣ 2 := fun h0 => by
      have hdiv : d ∣ 2 := Int.ofNat_dvd.mp h0
      have hle := Nat.le_of_dvd (by decide) hdiv
      have h2 := hd.two_le
      omega
    have hdm : (d : ℤ) ∣ m := (hd_prime.dvd_or_dvd hd2m).resolve_left hd_ndvd2
    have hd_ne3 : d ≠ 3 := fun h0 => by subst h0; exact h3m hdm
    have hd_ndvd3 : ¬ (d : ℤ) ∣ 3 := fun h0 => by
      have hdiv : d ∣ 3 := Int.ofNat_dvd.mp h0
      have hle := Nat.le_of_dvd (by decide) hdiv
      have h2 := hd.two_le
      omega
    have hd3r : (d : ℤ) ∣ 3 * r := by
      have : 6 * r = 2 * (3 * r) := by ring
      rw [this] at hd6r
      exact (hd_prime.dvd_or_dvd hd6r).resolve_left hd_ndvd2
    have hdr : (d : ℤ) ∣ r := (hd_prime.dvd_or_dvd hd3r).resolve_left hd_ndvd3
    obtain ⟨s, t, hst⟩ := hcop_mr
    have hd1' : (d : ℤ) ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hdm s) (dvd_mul_of_dvd_right hdr t)
    exact hd.not_dvd_one (Int.ofNat_dvd.mp hd1')
  obtain ⟨⟨B, hB⟩, ⟨A, hA⟩, ⟨C, hC⟩⟩ :=
    int_exists_cube_of_mul3_eq_cube hcop1 hcop2 hcop3 hfac
  have hB_ne : B ≠ 0 := fun h0 => hm_ne (by rw [hB, h0]; norm_num)
  have hA_ne : A ≠ 0 := fun h0 => hu_ne (eq_zero_of_pow_eq_zero (by rw [← hfac, hA, h0]; norm_num))
  have hC_ne : C ≠ 0 := fun h0 => hu_ne (eq_zero_of_pow_eq_zero (by rw [← hfac, hC, h0]; norm_num))
  have hBAC : B * A * C = u := int_cube_inj (by
    calc (B * A * C) ^ 3 = B ^ 3 * A ^ 3 * C ^ 3 := by ring
      _ = m * (m - 3 * r) * (m + 3 * r) := by rw [← hB, ← hA, ← hC]
      _ = u ^ 3 := hfac)
  have hnew_eq : A ^ 3 + C ^ 3 = 2 * B ^ 3 := by
    rw [← hA, ← hC, ← hB]; ring
  have hnew_ne : A ≠ C := fun h0 => hr_ne (by
    have h1 : C ^ 3 - A ^ 3 = 0 := by rw [h0]; ring
    rw [← hC, ← hA] at h1
    linarith)
  have hlt : B.natAbs < b.natAbs := by
    have hbeq : b = B * A * C * v := by rw [← huv, hBAC]
    rw [hbeq]
    simp only [Int.natAbs_mul]
    have hB_pos : 0 < B.natAbs := Int.natAbs_pos.mpr hB_ne
    have hA_pos : 0 < A.natAbs := Int.natAbs_pos.mpr hA_ne
    have hC_pos : 0 < C.natAbs := Int.natAbs_pos.mpr hC_ne
    have h1 : 1 ≤ A.natAbs * C.natAbs := Nat.mul_pos hA_pos hC_pos
    have h2 : 2 ≤ A.natAbs * C.natAbs * v.natAbs :=
      calc 2 = 1 * 2 := (one_mul 2).symm
        _ ≤ (A.natAbs * C.natAbs) * v.natAbs := Nat.mul_le_mul h1 hv_ge2
    calc B.natAbs = B.natAbs * 1 := (mul_one _).symm
      _ < B.natAbs * (A.natAbs * C.natAbs * v.natAbs) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hB_pos
      _ = B.natAbs * A.natAbs * C.natAbs * v.natAbs := by ring
  exact ⟨A, B, C, hlt, hB_ne, hnew_ne, hnew_eq⟩

/-- Infinite descent for `a ^ 3 + c ^ 3 = 2 * b ^ 3` over `ℤ`. -/
private lemma no_nontrivial_sol :
    ∀ n : ℕ, ∀ a b c : ℤ, b.natAbs = n → b ≠ 0 → a ≠ c → a ^ 3 + c ^ 3 = 2 * b ^ 3 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hbn hb hac heq
    have hcop_ac : IsCoprime a c := by
      refine isCoprime_of_no_prime_dvd ?_ ?_
      · by_contra hzero
        push Not at hzero
        have : 2 * b ^ 3 = 0 := by rw [← heq, hzero.1, hzero.2]; norm_num
        have : b ^ 3 = 0 := by linarith
        exact hb (eq_zero_of_pow_eq_zero this)
      · intro r hr hra hrc
        have hr_prime : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
        rcases hra with ⟨a', ha'⟩
        rcases hrc with ⟨c', hc'⟩
        have hrb3 : (r : ℤ) ^ 3 ∣ 2 * b ^ 3 := by
          refine ⟨a' ^ 3 + c' ^ 3, ?_⟩
          rw [← heq, ha', hc']
          ring
        have hrb : (r : ℤ) ∣ b := by
          by_cases hr2 : r = 2
          · subst hr2
            rcases hrb3 with ⟨k, hk⟩
            norm_num at hk
            have h2b3 : (2 : ℤ) ∣ b ^ 3 := ⟨2 * k, by linarith⟩
            exact Int.prime_two.dvd_of_dvd_pow h2b3
          · have hr_dvd_2b3 : (r : ℤ) ∣ 2 * b ^ 3 := dvd_trans (dvd_pow_self _ (by decide)) hrb3
            rcases hr_prime.dvd_or_dvd hr_dvd_2b3 with hr2' | hrb3'
            · exfalso
              have hdiv : r ∣ 2 := Int.ofNat_dvd.mp hr2'
              have hle := Nat.le_of_dvd (by decide) hdiv
              have h2 := hr.two_le
              omega
            · exact hr_prime.dvd_of_dvd_pow hrb3'
        rcases hrb with ⟨b', hb'⟩
        have hr_ne : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
        have heq' : a' ^ 3 + c' ^ 3 = 2 * b' ^ 3 := by
          have hmul : (r : ℤ) ^ 3 * (a' ^ 3 + c' ^ 3) = (r : ℤ) ^ 3 * (2 * b' ^ 3) := by
            calc (r : ℤ) ^ 3 * (a' ^ 3 + c' ^ 3) = a ^ 3 + c ^ 3 := by rw [ha', hc']; ring
              _ = 2 * b ^ 3 := heq
              _ = (r : ℤ) ^ 3 * (2 * b' ^ 3) := by rw [hb']; ring
          exact mul_left_cancel₀ (pow_ne_zero 3 hr_ne) hmul
        have hb'_ne : b' ≠ 0 := fun h0 => hb (by rw [hb', h0, mul_zero])
        have hac' : a' ≠ c' := fun h0 => hac (by rw [ha', hc', h0])
        have hlt : b'.natAbs < n := by
          rw [← hbn, hb', Int.natAbs_mul, Int.natAbs_natCast]
          have hpos : 0 < b'.natAbs := Int.natAbs_pos.mpr hb'_ne
          have hr2 : 2 ≤ r := hr.two_le
          calc b'.natAbs = 1 * b'.natAbs := (one_mul _).symm
            _ < r * b'.natAbs := Nat.mul_lt_mul_of_pos_right (by omega) hpos
        exact ih b'.natAbs hlt a' b' c' rfl hb'_ne hac' heq'
    have ha_odd : ¬ (2 : ℤ) ∣ a := by
      intro h2a
      have h2c3 : (2 : ℤ) ∣ c ^ 3 := by
        rcases h2a with ⟨k, hk⟩
        exact ⟨b ^ 3 - 4 * k ^ 3, by linarith [show a ^ 3 = 8 * k ^ 3 by rw [hk]; ring]⟩
      have h2c : (2 : ℤ) ∣ c := Int.prime_two.dvd_of_dvd_pow h2c3
      obtain ⟨s, t, hst⟩ := hcop_ac
      have : (2 : ℤ) ∣ 1 := by
        rw [← hst]
        exact dvd_add (dvd_mul_of_dvd_right h2a s) (dvd_mul_of_dvd_right h2c t)
      omega
    have hc_odd : ¬ (2 : ℤ) ∣ c := by
      intro h2c
      have h2a3 : (2 : ℤ) ∣ a ^ 3 := by
        rcases h2c with ⟨k, hk⟩
        exact ⟨b ^ 3 - 4 * k ^ 3, by linarith [show c ^ 3 = 8 * k ^ 3 by rw [hk]; ring]⟩
      exact ha_odd (Int.prime_two.dvd_of_dvd_pow h2a3)
    have h2ac : (2 : ℤ) ∣ a + c := by omega
    have h2ac' : (2 : ℤ) ∣ a - c := by omega
    obtain ⟨p, hp⟩ := h2ac
    obtain ⟨q, hq⟩ := h2ac'
    have ha_pq : a = p + q := by omega
    have hc_pq : c = p - q := by omega
    have hpeq : p * (p ^ 2 + 3 * q ^ 2) = b ^ 3 := by
      have : 2 * (p * (p ^ 2 + 3 * q ^ 2)) = 2 * b ^ 3 := by
        calc 2 * (p * (p ^ 2 + 3 * q ^ 2)) = (p + q) ^ 3 + (p - q) ^ 3 := by ring
          _ = a ^ 3 + c ^ 3 := by rw [← ha_pq, ← hc_pq]
          _ = 2 * b ^ 3 := heq
      linarith
    have hp_ne : p ≠ 0 := fun h0 => hb (eq_zero_of_pow_eq_zero (by rw [← hpeq, h0, zero_mul]))
    have hq_ne : q ≠ 0 := fun h0 => hac (by omega)
    have hodd_pq : ¬ (2 : ℤ) ∣ p + q := by rwa [← ha_pq]
    have hcop_pq : IsCoprime p q := by
      obtain ⟨s, t, hst⟩ := hcop_ac
      rw [ha_pq, hc_pq] at hst
      refine ⟨s + t, s - t, ?_⟩
      linarith
    by_cases h3p : (3 : ℤ) ∣ p
    · obtain ⟨A, B, C, hlt, hB, hAC, hEq⟩ :=
        descent_dvd_three hp_ne hb hodd_pq hcop_pq hpeq h3p
      exact ih B.natAbs (hbn ▸ hlt) A B C rfl hB hAC hEq
    · obtain ⟨A, B, C, hlt, hB, hAC, hEq⟩ :=
        descent_not_dvd_three hp_ne hq_ne hodd_pq hcop_pq hpeq h3p
      exact ih B.natAbs (hbn ▸ hlt) A B C rfl hB hAC hEq

end MagicSquaresH2

theorem OMA.solution : OMA.R_MagicSquares_exists_semi_magic_square_cubes_R1.H2 := by
  intro a b c ha hb hc heq
  have hba : (a : ℤ) = (c : ℤ) := by
    by_contra hne
    refine MagicSquaresH2.no_nontrivial_sol (b : ℤ).natAbs a b c rfl ?_ hne ?_
    · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)
    · exact_mod_cast heq
  have hac : a = c := Int.ofNat.inj hba
  subst hac
  have hcube : (a : ℤ) ^ 3 = (b : ℤ) ^ 3 := by
    have : (a : ℤ) ^ 3 + (a : ℤ) ^ 3 = 2 * (b : ℤ) ^ 3 := by exact_mod_cast heq
    linarith
  exact Int.ofNat.inj (MagicSquaresH2.int_cube_inj hcube)
