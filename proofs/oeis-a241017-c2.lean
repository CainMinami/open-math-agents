import OMAStatements.S_oeis_a241017_c2
import Mathlib

/-!
Proof of oeis-a241017-c2. The result is Sierpiński's (1908); see S. R. Finch, Mathematical Constants, Section 2.10,
and https://oeis.org/A241017. The argument here:
1. Jacobi's two-square theorem r(n) = 4 * (sum of chi(d) over d dividing n), by the recursion
   a(pn) = (1 + chi(p)) a(n) - chi(p) a(n/p) for the number a(n) of Gaussian integers of norm n;
2. Dirichlet's hyperbola method with explicit errors for the sum of r(k)/k;
3. beta(1) and beta'(1) from the functional equation of the Hurwitz zeta function at 1/4 and Euler's limit formula
   for the Gamma function; the series of beta is continued to Re s > -1/2 by taking second differences.
-/

namespace A241017

open OMA.S_oeis_a241017_c2

section jac
open GaussianInt

def fx (n : ℕ) : ℤ := ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4)
def fx' (n p : ℕ) : ℤ := if p ∣ n then fx (n / p) else 0

lemma fx_rec (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    fx (p * m) = (1 + ZMod.χ₄ (p : ZMod 4)) * fx m - ZMod.χ₄ (p : ZMod 4) * fx' m p := by
  classical
  have hp0 := hp.pos
  have hinj : Function.Injective (fun e : ℕ => p * e) := fun a b h => Nat.eq_of_mul_eq_mul_left hp0 h
  have h1 : (p * m).divisors = m.divisors ∪ m.divisors.image (fun e => p * e) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd, _⟩
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        exact Or.inr ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left hp0 hd, hm⟩, rfl⟩
      · left
        exact ⟨((Nat.Prime.coprime_iff_not_dvd hp).2 hpd).symm.dvd_of_dvd_mul_left hd, hm⟩
    · rintro (⟨hd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
      · exact ⟨hd.mul_left p, by positivity⟩
      · exact ⟨Nat.mul_dvd_mul_left p he, by positivity⟩
  have himg : ∀ s : Finset ℕ, ∑ d ∈ s.image (fun e => p * e), ZMod.χ₄ (d : ZMod 4)
      = ZMod.χ₄ (p : ZMod 4) * ∑ d ∈ s, ZMod.χ₄ (d : ZMod 4) := by
    intro s
    rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    rw [map_mul]
  have h2 : ∑ d ∈ m.divisors ∩ m.divisors.image (fun e => p * e), ZMod.χ₄ (d : ZMod 4)
      = ZMod.χ₄ (p : ZMod 4) * fx' m p := by
    unfold fx'
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      have hk : k ≠ 0 := by rintro rfl; simp at hm
      rw [Nat.mul_div_cancel_left _ hp0, fx, ← himg]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Nat.mem_divisors, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨hd, _⟩, e, ⟨he, _⟩, rfl⟩
        exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left hp0 hd, hk⟩, rfl⟩
      · rintro ⟨e, ⟨he, _⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left p he, hm⟩, e, ⟨he.mul_left p, hm⟩, rfl⟩
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun d hd => ?_
      exfalso
      simp only [Nat.mem_divisors, Finset.mem_inter, Finset.mem_image] at hd
      obtain ⟨⟨hd, _⟩, e, ⟨he, _⟩, rfl⟩ := hd
      exact h ((dvd_mul_right p e).trans hd)
  have h3 := Finset.sum_union_inter (s₁ := m.divisors) (s₂ := m.divisors.image (fun e => p * e))
    (f := fun d => ZMod.χ₄ (d : ZMod 4))
  rw [h2, himg, ← h1] at h3
  unfold fx at *
  linarith

/-- Gaussian integers of norm `n`. -/
def gA (n : ℕ) : Set GaussianInt := {z | z.norm = (n : ℤ)}

lemma gnorm (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma gA_finite (n : ℕ) : (gA n).Finite := by
  have : gA n ⊆ (fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : GaussianInt)) '' (Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n) := by
    intro z hz
    have hz' : z.re ^ 2 + z.im ^ 2 = n := by rw [← gnorm]; exact hz
    refine ⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> simp only <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (z.re - 1), sq_nonneg (z.re+1), sq_nonneg (z.im - 1), sq_nonneg (z.im+1)]
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _ |>.subset this

lemma ncard_mul (w : GaussianInt) (hw : w ≠ 0) (s : Set GaussianInt) :
    ((fun z => w * z) '' s).ncard = s.ncard :=
  Set.ncard_image_of_injective _ (mul_right_injective₀ hw)

/-- If `w` has norm `c > 0`, then the multiples of `w` in `gA (c*n)` are the image of `gA n`. -/
lemma gA_mul (w : GaussianInt) (c n : ℕ) (hc : c ≠ 0) (hw : w.norm = (c : ℤ)) :
    (fun z => w * z) '' gA n = {z ∈ gA (c * n) | w ∣ z} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, dvd_mul_right _ _⟩
    change (w * y).norm = _
    rw [Zsqrtd.norm_mul, hw, show y.norm = (n : ℤ) from hy]; push_cast; rfl
  · rintro ⟨hz, y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    have h : (w * y).norm = ((c * n : ℕ) : ℤ) := hz
    rw [Zsqrtd.norm_mul, hw] at h
    push_cast at h
    exact mul_left_cancel₀ (by exact_mod_cast hc) h

noncomputable def gA' (n p : ℕ) : ℤ := if p ∣ n then ((gA (n / p)).ncard : ℤ) else 0

/-- multiples of the rational prime `p` in `gA (p*m)` -/
lemma gA_p (p m : ℕ) (hp : p.Prime) :
    (({z ∈ gA (p * m) | (p : GaussianInt) ∣ z}).ncard : ℤ) = gA' m p := by
  have hp0 := hp.pos
  have hn : (p : GaussianInt).norm = ((p * p : ℕ) : ℤ) := by
    rw [gnorm]; simp; ring
  have hpne : (p : GaussianInt) ≠ 0 := by
    intro h
    rw [h] at hn
    simp at hn
    omega
  unfold gA'
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hp0, ← mul_assoc, ← gA_mul _ (p * p) k (by positivity) hn, ncard_mul _ hpne]
  · have : {z ∈ gA (p * m) | (p : GaussianInt) ∣ z} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hz ⟨y, rfl⟩
      have h1 : ((p : GaussianInt) * y).norm = ((p * m : ℕ) : ℤ) := hz
      rw [Zsqrtd.norm_mul, hn] at h1
      push_cast at h1
      have h2 : (m : ℤ) = p * y.norm :=
        mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) (by linarith)
      exact h (Int.natCast_dvd_natCast.1 ⟨y.norm, h2⟩)
    rw [this]; simp

lemma gA_two (m : ℕ) : (gA (2 * m)).ncard = (gA m).ncard := by
  have hw : (⟨1, 1⟩ : GaussianInt).norm = ((2 : ℕ) : ℤ) := by rw [gnorm]; norm_num
  have hne : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  rw [← ncard_mul _ hne (gA m), gA_mul _ 2 m (by norm_num) hw]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hz => ⟨hz, ?_⟩, fun hz => hz.1⟩
  have hz' : z.re ^ 2 + z.im ^ 2 = ((2 * m : ℕ) : ℤ) := by rw [← gnorm]; exact hz
  have h1 : Even (z.re + z.im) := by
    have : Even (z.re ^ 2 + z.im ^ 2) := by rw [hz']; push_cast; exact even_two_mul _
    simpa [Int.even_add, Int.even_pow] using this
  obtain ⟨a, ha⟩ := h1
  refine ⟨⟨a, a - z.re⟩, ?_⟩
  rw [Zsqrtd.ext_iff]
  simp
  linarith

lemma gA_three (p m : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) :
    ((gA (p * m)).ncard : ℤ) = gA' m p := by
  have := Fact.mk hp
  have hpr := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  rw [← gA_p p m hp]
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hz => ⟨hz, ?_⟩, fun hz => hz.1⟩
  have h1 : (p : GaussianInt) ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, show z.norm = ((p * m : ℕ) : ℤ) from hz]
    exact ⟨(m : GaussianInt), by push_cast; rfl⟩
  rcases hpr.dvd_or_dvd h1 with h | h
  · exact h
  · obtain ⟨y, hy⟩ := h
    refine ⟨star y, ?_⟩
    have := congrArg star hy
    rw [star_star, star_mul] at this
    rw [this, mul_comm]
    simp

lemma prime_of_norm (w : GaussianInt) (p : ℕ) (hp : p.Prime) (hw : w.norm = (p : ℤ)) : Prime w := by
  apply Irreducible.prime
  refine ⟨?_, ?_⟩
  · intro hu
    have := Zsqrtd.norm_eq_one_iff.2 hu
    rw [hw] at this
    simp at this
    exact hp.one_lt.ne' this
  · intro a b hab
    have h1 : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hw]; simp
    rcases (Nat.dvd_prime hp).1 (Dvd.intro _ h1) with h | h
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.1 h)
    · right
      apply Zsqrtd.norm_eq_one_iff.1
      rw [h] at h1
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h1, mul_one])

lemma gA_one_mod (p m : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) :
    ((gA (p * m)).ncard : ℤ) = 2 * (gA m).ncard - gA' m p := by
  have := Fact.mk hp
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  set w : GaussianInt := ⟨u, v⟩ with hwdef
  have hw : w.norm = (p : ℤ) := by rw [gnorm, ← huv]; simp [hwdef]
  have hw' : (star w).norm = (p : ℤ) := by rw [Zsqrtd.norm_conj, hw]
  have hpw := prime_of_norm w p hp hw
  have hpw' := prime_of_norm _ p hp hw'
  have hmul : (p : GaussianInt) = w * star w := by
    rw [← Zsqrtd.norm_eq_mul_conj, hw]; simp
  have hnd : ¬ star w ∣ w := by
    intro h
    have h2 : star w ∣ ((2 * u : ℕ) : GaussianInt) := by
      have : ((2 * u : ℕ) : GaussianInt) = w + star w := by
        rw [Zsqrtd.ext_iff]; simp [hwdef]; ring
      rw [this]; exact dvd_add h dvd_rfl
    obtain ⟨y, hy⟩ := h2
    have h3 := congrArg Zsqrtd.norm hy
    rw [Zsqrtd.norm_mul, hw', gnorm] at h3
    simp at h3
    have h4 : (p : ℤ) ∣ (2 * u) ^ 2 := ⟨_, h3⟩
    have h5 : p ∣ 2 * u := hp.dvd_of_dvd_pow (by exact_mod_cast h4)
    have h6 : p ∣ u := by
      rcases (Nat.Prime.dvd_mul hp).1 h5 with h | h
      · have := Nat.le_of_dvd (by norm_num) h
        have := hp.two_le
        omega
      · exact h
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0
      have : p = v ^ 2 := by omega
      exact (Nat.Prime.prime hp).not_isSquare ⟨v, by rw [this]; ring⟩
    · have h7 := Nat.le_of_dvd h0 h6
      have := hp.two_le
      nlinarith
  have hU : gA (p * m) = {z ∈ gA (p * m) | w ∣ z} ∪ {z ∈ gA (p * m) | star w ∣ z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun hz => ?_, fun hz => hz.elim (·.1) (·.1)⟩
    have h1 : w ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, show z.norm = ((p * m : ℕ) : ℤ) from hz]
      push_cast
      rw [hmul, mul_assoc]
      exact dvd_mul_right _ _
    rcases hpw.dvd_or_dvd h1 with h | h
    · exact Or.inl ⟨hz, h⟩
    · right
      refine ⟨hz, ?_⟩
      obtain ⟨y, hy⟩ := h
      refine ⟨star y, ?_⟩
      have := congrArg star hy
      rw [star_star, star_mul] at this
      rw [this, mul_comm]
  have hI : {z ∈ gA (p * m) | w ∣ z} ∩ {z ∈ gA (p * m) | star w ∣ z} = {z ∈ gA (p * m) | (p : GaussianInt) ∣ z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨hz, y, rfl⟩, _, h⟩
      refine ⟨hz, ?_⟩
      rcases hpw'.dvd_or_dvd h with h | h
      · exact absurd h hnd
      · rw [hmul]; exact mul_dvd_mul_left _ h
    · rintro ⟨hz, h⟩
      rw [hmul] at h
      exact ⟨⟨hz, (dvd_mul_right _ _).trans h⟩, hz, (dvd_mul_left _ _).trans h⟩
  have hf := gA_finite (p * m)
  have key := Set.ncard_union_add_ncard_inter {z ∈ gA (p * m) | w ∣ z} {z ∈ gA (p * m) | star w ∣ z}
    (hf.subset (fun z hz => hz.1)) (hf.subset (fun z hz => hz.1))
  rw [← hU, hI, ← gA_mul w p m hp.ne_zero hw, ← gA_mul (star w) p m hp.ne_zero hw',
    ncard_mul _ hpw.ne_zero, ncard_mul _ hpw'.ne_zero] at key
  have h2 := gA_p p m hp
  rw [← h2]
  have : (((gA (p * m)).ncard + ({z ∈ gA (p * m) | (p : GaussianInt) ∣ z}).ncard : ℕ) : ℤ) = ((gA m).ncard + (gA m).ncard : ℕ) := by
    rw [key]
  push_cast at this
  linarith

lemma gA_rec (p m : ℕ) (hp : p.Prime) :
    ((gA (p * m)).ncard : ℤ) = (1 + ZMod.χ₄ (p : ZMod 4)) * (gA m).ncard - ZMod.χ₄ (p : ZMod 4) * gA' m p := by
  rcases hp.eq_two_or_odd with h | h
  · subst h
    rw [gA_two]
    have : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [this]; ring
  · have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h
    · rw [gA_one_mod p m hp h, ZMod.χ₄_nat_one_mod_four h]; ring
    · rw [gA_three p m hp h, ZMod.χ₄_nat_three_mod_four h]; ring

lemma gA_one : (gA 1).ncard = 4 := by
  have : gA 1 = {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← gnorm]; exact_mod_cast hz
      have h1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
      have h2 : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
      have h3 : z.im ≤ 1 := by nlinarith [sq_nonneg z.re]
      have h4 : -1 ≤ z.im := by nlinarith [sq_nonneg z.re]
      obtain ⟨a, b⟩ := z
      simp only at *
      interval_cases a <;> interval_cases b <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> simp [gA, Zsqrtd.norm_def]
  rw [this]
  rw [Set.ncard_eq_toFinset_card']
  simp [Zsqrtd.ext_iff]

theorem jacobi (n : ℕ) (hn : n ≠ 0) : ((gA n).ncard : ℤ) = 4 * fx n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [gA_one]; simp [fx]
    · have hp := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      set p := n.minFac
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn hm
      have hlt : m < n := by
        rw [hm]; have := hp.two_le; nlinarith [Nat.pos_of_ne_zero hm0]
      rw [hm, gA_rec p m hp, fx_rec p m hp hm0, ih m hlt hm0]
      have : gA' m p = 4 * fx' m p := by
        unfold gA' fx'
        split_ifs with h
        · have h0 : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h) hp.pos
          exact ih (m / p) ((Nat.div_le_self _ _).trans_lt hlt) h0.ne'
        · simp
      rw [this]; ring


theorem r_eq (n : ℕ) (hn : n ≠ 0) : (r n : ℤ) = 4 * fx n := by
  rw [← jacobi n hn]
  congr 1
  rw [r, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun q => ⟨⟨q.1.1, q.1.2⟩, ?_⟩, fun z => ⟨(z.1.re, z.1.im), ?_⟩, fun q => rfl, fun z => rfl⟩
  · change Zsqrtd.norm _ = _
    rw [gnorm]; exact q.2
  · have := z.2
    change Zsqrtd.norm _ = _ at this
    rw [gnorm] at this; exact this
end jac

section hyp
open Filter Asymptotics Topology

noncomputable def chi (d : ℕ) : ℝ := ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)


noncomputable def XX (N : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 N, chi d / d
noncomputable def YY (N : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 N, chi d * Real.log d / d
noncomputable def HH (N : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 N, 1 / (d : ℝ)

/-- rearrangement of the divisor sum -/
lemma div_sum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (fx k : ℝ) / k
    = ∑ x ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun x => x.1 * x.2 ≤ n), chi x.1 / x.1 * (1 / (x.2 : ℝ)) := by
  have h1 : ∀ k ∈ Finset.Icc 1 n, (fx k : ℝ) / k =
      ∑ x ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun x => x.1 * x.2 ≤ n)).filter (fun x => x.1 * x.2 = k),
        chi x.1 / x.1 * (1 / (x.2 : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    unfold fx
    push_cast
    change (∑ d ∈ k.divisors, chi d) / (k : ℝ) = _
    rw [← Nat.sum_divisorsAntidiagonal (fun d _ => chi d) (n := k), Finset.sum_div]
    refine Finset.sum_congr ?_ ?_
    · ext ⟨a, b⟩
      simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨h, h0⟩
        have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
        have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
        have : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
        have : b ≤ a * b := Nat.le_mul_of_pos_left _ ha
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, h⟩ <;> omega
      · rintro ⟨_, h⟩
        exact ⟨h, by omega⟩
    · rintro ⟨a, b⟩ h
      have h' : a * b = k := (Finset.mem_filter.1 h).2
      simp only
      rw [← h']; push_cast
      rw [div_mul_div_comm, mul_one]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_fiberwise_of_maps_to (fun x hx => ?_) _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
  exact ⟨Nat.mul_pos hx.1.1.1 hx.1.2.1, hx.2⟩

/-- hyperbola method -/
lemma hyper (n q : ℕ) (h1 : q * q ≤ n) (h2 : n < (q + 1) * (q + 1)) :
    ∑ k ∈ Finset.Icc 1 n, (fx k : ℝ) / k = ∑ d ∈ Finset.Icc 1 q, chi d / d * HH (n / d)
      + ∑ m ∈ Finset.Icc 1 q, 1 / (m : ℝ) * (XX (n / m) - XX q) := by
  have hqn : q ≤ n := (Nat.le_mul_self q).trans h1
  rw [div_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun x => x.1 ≤ q)]
  congr 1
  · rw [Finset.filter_filter]
    simp_rw [HH, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨x.1, x.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at h ⊢
      refine ⟨⟨h.1.1.1, h.2.2⟩, h.1.2.1, ?_⟩
      rw [Nat.le_div_iff_mul_le h.1.1.1, mul_comm]; exact h.2.1
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at h ⊢
      obtain ⟨⟨ha, haq⟩, hb, hbn⟩ := h
      have h3 : b * a ≤ n := (Nat.le_div_iff_mul_le ha).1 hbn
      have : b ≤ b * a := Nat.le_mul_of_pos_right _ ha
      exact ⟨⟨⟨ha, by omega⟩, hb, by omega⟩, by rw [mul_comm]; exact h3, haq⟩
  · have h3 : ∀ m ∈ Finset.Icc 1 q, 1 / (m : ℝ) * (XX (n / m) - XX q) =
        ∑ d ∈ Finset.Ioc q (n / m), chi d / d * (1 / (m : ℝ)) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hq : q ≤ n / m := by
        rw [Nat.le_div_iff_mul_le hm.1]
        exact (Nat.mul_le_mul_left q hm.2).trans h1
      have : XX (n / m) = XX q + ∑ d ∈ Finset.Ioc q (n / m), chi d / d := by
        unfold XX
        rw [← Finset.sum_union]
        · congr 1
          ext d
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          omega
        · rw [Finset.disjoint_left]
          intro d
          simp only [Finset.mem_Icc, Finset.mem_Ioc]
          omega
      rw [this, add_sub_cancel_left, mul_comm, Finset.sum_mul]
    rw [Finset.sum_congr rfl h3, Finset.filter_filter, Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => (x.2, x.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Ioc] at h ⊢
      obtain ⟨⟨⟨ha, _⟩, hb, _⟩, hab, haq⟩ := h
      refine ⟨⟨hb, ?_⟩, by omega, ?_⟩
      · by_contra hbq
        have := Nat.mul_le_mul (show q + 1 ≤ a by omega) (show q + 1 ≤ b by omega)
        omega
      · rw [Nat.le_div_iff_mul_le hb]; exact hab
    · rintro ⟨b, a⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Ioc] at h ⊢
      obtain ⟨⟨hb, hbq⟩, ha, han⟩ := h
      have h3 : a * b ≤ n := (Nat.le_div_iff_mul_le hb).1 han
      have : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
      exact ⟨⟨⟨by omega, by omega⟩, hb, by omega⟩, h3, by omega⟩

/-- partial sums of chi are 0 or 1 -/
lemma chi_sum (N : ℕ) : ∑ d ∈ Finset.range N, chi d = 0 ∧ N % 4 ≤ 1 ∨ ∑ d ∈ Finset.range N, chi d = 1 ∧ 2 ≤ N % 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hv : chi N = if N % 2 = 0 then 0 else if N % 4 = 1 then 1 else -1 := by
      simp only [chi]
      simp only [ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> simp
    have h4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rw [hv]
    rcases h4 with h | h | h | h
    · rw [if_pos (by omega)]
      rcases ih with h' | h'
      · left; exact ⟨by rw [h'.1]; ring, by omega⟩
      · omega
    · rw [if_neg (by omega), if_pos h]
      rcases ih with h' | h'
      · right; exact ⟨by rw [h'.1]; ring, by omega⟩
      · omega
    · rw [if_pos (by omega)]
      rcases ih with h' | h'
      · omega
      · right; exact ⟨by rw [h'.1]; ring, by omega⟩
    · rw [if_neg (by omega), if_neg (by omega)]
      rcases ih with h' | h'
      · omega
      · left; exact ⟨by rw [h'.1]; ring, by omega⟩

lemma chi_sum_abs (a b : ℕ) : |∑ d ∈ Finset.range a, chi d - ∑ d ∈ Finset.range b, chi d| ≤ 1 := by
  rcases chi_sum a with h | h <;> rcases chi_sum b with h' | h' <;> rw [h.1, h'.1] <;> norm_num

/-- Dirichlet test for chi, with an explicit bound -/
lemma dirichlet_tail (φ : ℕ → ℝ) (q : ℕ) (hφ : ∀ d, q < d → φ (d + 1) ≤ φ d) (hφ0 : ∀ d, q < d → 0 ≤ φ d) (M : ℕ) (hM : q ≤ M) :
    |∑ d ∈ Finset.Ioc q M, chi d * φ d| ≤ φ (q + 1) := by
  have key : |∑ d ∈ Finset.Ioc q M, chi d * φ d
      - (∑ d ∈ Finset.range (M + 1), chi d - ∑ d ∈ Finset.range (q + 1), chi d) * φ (M + 1)| ≤ φ (q + 1) - φ (M + 1) := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have h1 := chi_sum_abs (M + 1 + 1) (q + 1)
      set A := ∑ d ∈ Finset.range (M + 1 + 1), chi d - ∑ d ∈ Finset.range (q + 1), chi d with hA
      have h2 : ∑ d ∈ Finset.range (M + 1), chi d - ∑ d ∈ Finset.range (q + 1), chi d = A - chi (M + 1) := by
        rw [hA, Finset.sum_range_succ _ (M + 1)]; ring
      rw [h2] at ih
      have h3 := hφ (M + 1) (by omega)
      have e : ∑ d ∈ Finset.Ioc q M, chi d * φ d + chi (M + 1) * φ (M + 1) - A * φ (M + 1 + 1)
        = (∑ d ∈ Finset.Ioc q M, chi d * φ d - (A - chi (M + 1)) * φ (M + 1)) + A * (φ (M + 1) - φ (M + 1 + 1)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul A, abs_of_nonneg (sub_nonneg.2 h3)]
      nlinarith
  have h1 := chi_sum_abs (M + 1) (q + 1)
  have h2 := hφ0 (M + 1) (by omega)
  set A := ∑ d ∈ Finset.range (M + 1), chi d - ∑ d ∈ Finset.range (q + 1), chi d
  have h3 : |A * φ (M + 1)| ≤ φ (M + 1) := by
    rw [abs_mul, abs_of_nonneg h2]; nlinarith
  calc _ = |(∑ d ∈ Finset.Ioc q M, chi d * φ d - A * φ (M + 1)) + A * φ (M + 1)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

lemma Icc_split (g : ℕ → ℝ) (q M : ℕ) (h : q ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, g d = ∑ d ∈ Finset.Icc 1 q, g d + ∑ d ∈ Finset.Ioc q M, g d := by
  rw [← Finset.sum_union]
  · congr 1
    ext d
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  · rw [Finset.disjoint_left]
    intro d
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega

section asym
variable (Xi Yi : ℝ) (hX : Tendsto (fun K => XX (4 * K)) atTop (𝓝 Xi)) (hY : Tendsto (fun K => YY (4 * K)) atTop (𝓝 Yi))
include hX

lemma X_tail (q : ℕ) : |Xi - XX q| ≤ 1 / (q + 1) := by
  have h1 : Tendsto (fun K => |XX (4 * K) - XX q|) atTop (𝓝 |Xi - XX q|) := (hX.sub_const _).abs
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop q] with K hK
  have hq : q ≤ 4 * K := by omega
  have := dirichlet_tail (fun d => 1 / (d : ℝ)) q (fun d hd => by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    push_cast
    gcongr
    linarith) (fun d _ => by positivity) (4 * K) hq
  rw [XX, Icc_split _ q _ hq, ← XX, add_sub_cancel_left]
  convert! this using 3
  · rw [mul_one_div]
  · push_cast; rfl

include hY
lemma Y_tail (q : ℕ) (hq0 : 1 ≤ q) : |(Yi - YY q) - Real.log q * (Xi - XX q)| ≤ 2 / q := by
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have h1 : Tendsto (fun K => |(YY (4 * K) - YY q) - Real.log q * (XX (4 * K) - XX q)|) atTop
    (𝓝 |(Yi - YY q) - Real.log q * (Xi - XX q)|) := ((hY.sub_const _).sub ((hX.sub_const _).const_mul _)).abs
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop q] with K hK
  have hq : q ≤ 4 * K := by omega
  have t1 := dirichlet_tail (fun d => 1 / (d : ℝ)) q (fun d hd => by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    push_cast
    gcongr
    linarith) (fun d _ => by positivity) (4 * K) hq
  have t2 := dirichlet_tail (fun d => (1 + Real.log (d / q)) / (d : ℝ)) q (fun d hd => by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hdq : (1 : ℝ) ≤ d / q := by rw [one_le_div hq0']; exact_mod_cast hd.le
    have hl : 0 ≤ Real.log (d / q) := Real.log_nonneg hdq
    have hl2 : Real.log (((d + 1 : ℕ) : ℝ) / q) ≤ Real.log (d / q) + 1 / d := by
      have e : ((d + 1 : ℕ) : ℝ) / q = (d / q) * (1 + 1 / d) := by push_cast; field_simp
      rw [e, Real.log_mul (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / d by positivity)
      linarith
    rw [div_le_div_iff₀ (by positivity) hd0]
    have h3 : (1 + Real.log (((d + 1 : ℕ) : ℝ) / q)) * d ≤ (1 + (Real.log (d / q) + 1 / d)) * d := by gcongr
    have h4 : (1 + (Real.log (d / q) + 1 / d)) * (d : ℝ) = (1 + Real.log (d / q)) * d + 1 := by field_simp; ring
    push_cast at h3 ⊢
    nlinarith) (fun d hd => by
      have hdq : (1 : ℝ) ≤ d / q := by rw [one_le_div hq0']; exact_mod_cast hd.le
      have hl : 0 ≤ Real.log (d / q) := Real.log_nonneg hdq
      positivity) (4 * K) hq
  have e : (YY (4 * K) - YY q) - Real.log q * (XX (4 * K) - XX q) =
      ∑ d ∈ Finset.Ioc q (4 * K), chi d * ((1 + Real.log (d / q)) / (d : ℝ)) - ∑ d ∈ Finset.Ioc q (4 * K), chi d * (1 / (d : ℝ)) := by
    rw [XX, Icc_split _ q _ hq, ← XX, add_sub_cancel_left, YY, Icc_split _ q _ hq, ← YY, add_sub_cancel_left,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Ioc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [Real.log_div hd0.ne' hq0'.ne']
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have b1 : (1 : ℝ) / ((q + 1 : ℕ) : ℝ) ≤ 1 / q := by push_cast; gcongr; linarith
  have b2 : (1 + Real.log (((q + 1 : ℕ) : ℝ) / q)) / ((q + 1 : ℕ) : ℝ) ≤ 1 / q := by
    rw [div_le_div_iff₀ (by positivity) hq0']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((q + 1 : ℕ) : ℝ) / q by positivity)
    have h5 : (1 + (((q + 1 : ℕ) : ℝ) / q - 1)) * q = (q + 1 : ℕ) := by push_cast; field_simp; ring
    nlinarith
  have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
  linarith
end asym

lemma HH_eq (N : ℕ) : HH N = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, HH]; push_cast; simp

lemma HH_floor (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    |HH (n / d) - Real.log (n / d) - Real.eulerMascheroniConstant| ≤ 2 * d / n := by
  have hN : 1 ≤ n / d := (Nat.one_le_div_iff hd).2 hdn
  set N := n / d with hNdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle : (N : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have hlt : (n : ℝ) < (N + 1) * d := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ n hd : n < (N + 1) * d)
  have a1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  have a2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  unfold Real.eulerMascheroniSeq at a1
  unfold Real.eulerMascheroniSeq' at a2
  rw [if_neg (by omega)] at a2
  rw [← HH_eq] at a1 a2
  have b1 : Real.log N ≤ Real.log (n / d) := Real.log_le_log hN0 (by rw [le_div_iff₀ hd0]; exact hle)
  have b2 : Real.log (n / d) ≤ Real.log (N + 1) := Real.log_le_log (by positivity) (by rw [div_le_iff₀ hd0]; exact hlt.le)
  have b3 : Real.log (N + 1) ≤ Real.log N + 1 / N := by
    have e : (N + 1 : ℝ) = N * (1 + 1 / N) := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / N by positivity)
    linarith
  have b4 : (1 : ℝ) / N ≤ 2 * d / n := by
    rw [div_le_div_iff₀ hN0 hn0]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  rw [abs_le]
  constructor <;> linarith

lemma asym (Xi Yi : ℝ) (hX : Tendsto (fun K => XX (4 * K)) atTop (𝓝 Xi)) (hY : Tendsto (fun K => YY (4 * K)) atTop (𝓝 Yi))
    (n : ℕ) (hn : 1 ≤ n) :
    |∑ k ∈ Finset.Icc 1 n, (fx k : ℝ) / k - ((Real.log n + Real.eulerMascheroniConstant) * Xi - Yi)| ≤ 11 * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  set γ := Real.eulerMascheroniConstant with hγ
  set q := Nat.sqrt n with hq
  have h1 : q * q ≤ n := Nat.sqrt_le n
  have h2 : n < (q + 1) * (q + 1) := Nat.lt_succ_sqrt n
  have hq1 : 1 ≤ q := Nat.sqrt_pos.2 hn
  have hqn : q ≤ n := (Nat.le_mul_self q).trans h1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1' : (q : ℝ) * q ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) < (q + 1) * (q + 1) := by exact_mod_cast h2
  rw [hyper n q h1 h2]
  set E1 := ∑ d ∈ Finset.Icc 1 q, chi d / d * (HH (n / d) - Real.log (n / d) - γ) with hE1
  set E2 := ∑ m ∈ Finset.Icc 1 q, 1 / (m : ℝ) * (XX (n / m) - Xi) with hE2
  have hchi : ∀ d, |chi d| ≤ 1 := by
    intro d
    have := chi_sum_abs (d + 1) d
    rwa [Finset.sum_range_succ, add_sub_cancel_left] at this
  have b1 : |E1| ≤ 2 * (q / n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d ∈ Finset.Icc 1 q, |chi d / d * (HH (n / d) - Real.log (n / d) - γ)| ≤ 2 / n := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
      have h3 := HH_floor n d hd.1 (hd.2.trans hqn)
      rw [abs_mul, abs_div, abs_of_pos hd0]
      calc _ ≤ 1 / (d : ℝ) * (2 * d / n) := by
            have := hchi d
            gcongr
        _ = 2 / n := by field_simp
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp; ring
  have b2 : |E2| ≤ q / n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ m ∈ Finset.Icc 1 q, |1 / (m : ℝ) * (XX (n / m) - Xi)| ≤ 1 / n := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
      have h3 := X_tail Xi hX (n / m)
      have hlt : (n : ℝ) < ((n / m : ℕ) + 1) * m := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ n hm.1 : n < (n / m + 1) * m)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (m : ℝ)), abs_sub_comm]
      calc _ ≤ 1 / (m : ℝ) * (1 / ((n / m : ℕ) + 1)) := by gcongr
        _ = 1 / (((n / m : ℕ) + 1) * m) := by rw [div_mul_div_comm, mul_one, mul_comm]
        _ ≤ 1 / n := by gcongr
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp; ring
  have e1 : ∑ d ∈ Finset.Icc 1 q, chi d / d * HH (n / d) = E1 + ((Real.log n + γ) * XX q - YY q) := by
    rw [hE1, XX, YY, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    rw [Real.log_div hn0.ne' hd0.ne']
    ring
  have e2 : ∑ m ∈ Finset.Icc 1 q, 1 / (m : ℝ) * (XX (n / m) - XX q) = E2 + HH q * (Xi - XX q) := by
    rw [hE2, HH, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    ring
  have b3 := Y_tail Xi Yi hX hY q hq1
  have b4 := X_tail Xi hX q
  have b5 : |HH q - γ - Real.log n + Real.log q| ≤ 4 := by
    have h3 := HH_floor q 1 le_rfl hq1
    rw [Nat.div_one, Nat.cast_one, div_one] at h3
    have h4 : 2 * (1 : ℝ) / q ≤ 2 := by rw [div_le_iff₀ hq0]; linarith
    have h5 : 2 * Real.log q ≤ Real.log n := by
      have := Real.log_le_log (by positivity) h1'
      rw [Real.log_mul hq0.ne' hq0.ne'] at this; linarith
    have h6 : Real.log n ≤ 2 * Real.log q + 2 := by
      have := Real.log_le_log hn0 h2'.le
      rw [Real.log_mul (by positivity) (by positivity)] at this
      have h7 : Real.log (q + 1) ≤ Real.log q + 1 := by
        have e : (q + 1 : ℝ) = q * (1 + 1 / q) := by field_simp
        rw [e, Real.log_mul (by positivity) (by positivity)]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / q by positivity)
        have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_iff₀ hq0]; linarith
        linarith
      linarith
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  have e3 : ∑ d ∈ Finset.Icc 1 q, chi d / d * HH (n / d) + ∑ m ∈ Finset.Icc 1 q, 1 / (m : ℝ) * (XX (n / m) - XX q)
      - ((Real.log n + γ) * Xi - Yi) = E1 + E2 + ((Yi - YY q) - Real.log q * (Xi - XX q))
        + (HH q - γ - Real.log n + Real.log q) * (Xi - XX q) := by
    rw [e1, e2]; ring
  rw [e3]
  have b6 : |(HH q - γ - Real.log n + Real.log q) * (Xi - XX q)| ≤ 4 * (1 / (q + 1)) := by
    rw [abs_mul]; gcongr
  have hs : (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow, ← one_div]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have s1 : (q : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by nlinarith)
  have s2 : Real.sqrt n ≤ q + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have c1 : (q : ℝ) / n ≤ 1 / Real.sqrt n := by
    rw [div_le_div_iff₀ hn0 hsn]; nlinarith
  have c2 : 1 / (q + 1 : ℝ) ≤ 1 / Real.sqrt n := by gcongr
  have c3 : 2 / (q : ℝ) ≤ 4 * (1 / Real.sqrt n) := by
    rw [mul_one_div, div_le_div_iff₀ hq0 hsn]; nlinarith
  rw [hs]
  calc _ ≤ |E1| + |E2| + |(Yi - YY q) - Real.log q * (Xi - XX q)| + |(HH q - γ - Real.log n + Real.log q) * (Xi - XX q)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith
end hyp

section ana
open Filter Topology Complex

/-- Mean value estimate for `t ↦ t ^ (-s)`. -/
lemma cpow_diff (s : ℂ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s.re + 1) :
    ‖(y : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) * (y - x) := by
  have hd : ∀ t ∈ Set.Icc x y, HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) (Set.Icc x y) t := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      have := (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) (Or.inl (by simpa using ht0))
      simpa using this
    exact (h1.comp_ofReal).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc x y, ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht.1
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht0]
    gcongr
    simp only [sub_re, neg_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)
  have := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 hxy) (Set.right_mem_Icc.2 hxy)
  rwa [Real.norm_of_nonneg (by linarith : 0 ≤ y - x)] at this

/-- Second difference estimate. -/
lemma cpow_diff2 (s : ℂ) (x : ℝ) (hx : 0 < x) (hs : 0 ≤ s.re + 1) :
    ‖(x : ℂ) ^ (-s) - 2 * ((x + 2 : ℝ) : ℂ) ^ (-s) + ((x + 4 : ℝ) : ℂ) ^ (-s)‖
      ≤ 4 * ‖s‖ * ‖s + 1‖ * x ^ (-s.re - 2) := by
  have hd : ∀ t ∈ Set.Icc x (x + 2), HasDerivWithinAt
      (fun t : ℝ => ((t + 2 : ℝ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s))
      (-s * (((t + 2 : ℝ) : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-(s + 1)))) (Set.Icc x (x + 2)) t := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht.1
    have key : ∀ u : ℝ, 0 < u → HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-(s + 1))) u := by
      intro u hu
      have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) (-s * (u : ℂ) ^ (-(s + 1))) (u : ℂ) := by
        have := (hasDerivAt_id (u : ℂ)).cpow_const (c := -s) (Or.inl (by simpa using hu))
        simpa [neg_add, sub_eq_add_neg, add_comm] using this
      exact h1.comp_ofReal
    have h2 := (key (t + 2) (by linarith)).comp_add_const t 2
    have h3 := (h2.sub (key t ht0)).hasDerivWithinAt (s := Set.Icc x (x + 2))
    rw [mul_sub]
    exact h3
  have hb : ∀ t ∈ Set.Icc x (x + 2),
      ‖-s * (((t + 2 : ℝ) : ℂ) ^ (-(s + 1)) - (t : ℂ) ^ (-(s + 1)))‖ ≤ 2 * ‖s‖ * ‖s + 1‖ * x ^ (-s.re - 2) := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht.1
    rw [norm_mul, norm_neg]
    have h1 := cpow_diff (s + 1) t (t + 2) ht0 (by linarith) (by simp; linarith)
    have h2 : t ^ (-(s + 1).re - 1) ≤ x ^ (-s.re - 2) := by
      have : -(s + 1).re - 1 = -s.re - 2 := by simp; ring
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)
    calc ‖s‖ * _ ≤ ‖s‖ * (‖s + 1‖ * t ^ (-(s + 1).re - 1) * (t + 2 - t)) := by gcongr
      _ ≤ ‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2) * (t + 2 - t)) := by
          have : 0 ≤ t + 2 - t := by linarith
          gcongr
      _ = _ := by ring
  have := (convex_Icc x (x + 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ x + 2 - x)] at this
  have e : (x : ℂ) ^ (-s) - 2 * ((x + 2 : ℝ) : ℂ) ^ (-s) + ((x + 4 : ℝ) : ℂ) ^ (-s)
     = ((x + 2 + 2 : ℝ) : ℂ) ^ (-s) - ((x + 2 : ℝ) : ℂ) ^ (-s) - (((x + 2 : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)) := by
    rw [show x + 2 + 2 = x + 4 by ring]; ring
  rw [e]
  refine this.trans (le_of_eq (by ring))

/-- the terms of the accelerated series -/
noncomputable def bt (k : ℕ) (s : ℂ) : ℂ :=
  (4 * k + 1 : ℂ) ^ (-s) - 2 * (4 * k + 3 : ℂ) ^ (-s) + (4 * (k + 1 : ℕ) + 1 : ℂ) ^ (-s)

/-- the plain paired partial sums -/
noncomputable def ps (K : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, ((4 * k + 1 : ℂ) ^ (-s) - (4 * k + 3 : ℂ) ^ (-s))

def U0 : Set ℂ := {s : ℂ | -(1 / 2) < s.re} ∩ Metric.ball 0 3

lemma U0_open : IsOpen U0 :=
  (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball

lemma U0_conv : Convex ℝ U0 :=
  (convex_halfSpace_re_gt _).inter (convex_ball _ _)

lemma bt_bound (k : ℕ) (s : ℂ) (hs : s ∈ U0) : ‖bt k s‖ ≤ 48 * (1 / (k + 1 : ℝ) ^ (3 / 2 : ℝ)) * 8 := by
  have hre : -(1 / 2) < s.re := hs.1
  have hn : ‖s‖ < 3 := by simpa using hs.2
  have hn1 : ‖s + 1‖ ≤ 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hx : (0 : ℝ) < 4 * k + 1 := by positivity
  have h := cpow_diff2 s (4 * k + 1) hx (by linarith)
  have e : bt k s = ((4 * k + 1 : ℝ) : ℂ) ^ (-s) - 2 * ((4 * k + 1 + 2 : ℝ) : ℂ) ^ (-s) + ((4 * k + 1 + 4 : ℝ) : ℂ) ^ (-s) := by
    unfold bt
    push_cast
    rw [show (4 * k + 1 + 2 : ℂ) = 4 * k + 3 by ring, show (4 * k + 1 + 4 : ℂ) = 4 * (k + 1) + 1 by ring]
  rw [e]
  have h1 : (4 * k + 1 : ℝ) ^ (-s.re - 2) ≤ 1 / (k + 1 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [one_div, ← Real.rpow_neg (by positivity)]
    calc (4 * k + 1 : ℝ) ^ (-s.re - 2) ≤ (4 * k + 1 : ℝ) ^ (-(3 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by norm_num)
  have h0 : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  calc _ ≤ _ := h
    _ ≤ 4 * 3 * 4 * (1 / (k + 1 : ℝ) ^ (3 / 2 : ℝ)) := by gcongr
    _ ≤ _ := by nlinarith

lemma bt_diff (k : ℕ) : Differentiable ℂ (bt k) := by
  intro s
  unfold bt
  have h1 : (4 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * k + 1 : ℕ) ≠ 0)
  have h2 : (4 * k + 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * k + 3 : ℕ) ≠ 0)
  have h3 : (4 * (k + 1 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * (k + 1) + 1 : ℕ) ≠ 0)
  have key : ∀ c : ℂ, c ≠ 0 → DifferentiableAt ℂ (fun s : ℂ => c ^ (-s)) s := fun c hc =>
    (differentiableAt_id.neg).const_cpow (Or.inl hc)
  exact ((key _ h1).sub ((key _ h2).const_mul 2)).add (key _ h3)

lemma bt_deriv (k : ℕ) (s : ℂ) : deriv (bt k) s =
    -(Complex.log (4 * k + 1) * (4 * k + 1 : ℂ) ^ (-s)) + 2 * (Complex.log (4 * k + 3) * (4 * k + 3 : ℂ) ^ (-s))
      - Complex.log (4 * (k + 1 : ℕ) + 1) * (4 * (k + 1 : ℕ) + 1 : ℂ) ^ (-s) := by
  have h1 : (4 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * k + 1 : ℕ) ≠ 0)
  have h2 : (4 * k + 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * k + 3 : ℕ) ≠ 0)
  have h3 : (4 * (k + 1 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4 * (k + 1) + 1 : ℕ) ≠ 0)
  have key : ∀ c : ℂ, c ≠ 0 → HasDerivAt (fun s : ℂ => c ^ (-s)) (-(Complex.log c * c ^ (-s))) s := fun c hc => by
    have := ((hasDerivAt_id s).neg).const_cpow (c := c) (Or.inl hc)
    convert! this using 1
    simp; ring
  have := ((key _ h1).sub ((key _ h2).const_mul 2)).add (key _ h3)
  have h := HasDerivAt.deriv this
  change deriv (fun s => _) s = _
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · ring

lemma bt_partial (K : ℕ) (s : ℂ) : ∑ k ∈ Finset.range K, bt k s = 2 * ps K s - 1 + (4 * K + 1 : ℂ) ^ (-s) := by
  induction K with
  | zero => simp [ps]
  | succ K ih =>
    have : ps (K + 1) s = ps K s + ((4 * K + 1 : ℂ) ^ (-s) - (4 * K + 3 : ℂ) ^ (-s)) := by
      unfold ps; rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ, ih, this, bt]; ring

theorem accel (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hs : ∀ s : ℂ, 1 < s.re → Tendsto (fun K => ps K s) atTop (𝓝 (F s))) (s : ℂ) (hsU : s ∈ U0) :
    HasSum (fun k => bt k s) (2 * F s - 1) ∧ HasSum (fun k => deriv (bt k) s) (2 * deriv F s) := by
  have hu : Summable (fun k : ℕ => 48 * (1 / (k + 1 : ℝ) ^ (3 / 2 : ℝ)) * 8) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
    simpa using (this.mul_left 48).mul_right 8
  have hsum : ∀ w ∈ U0, Summable (fun k => bt k w) := fun w hw =>
    Summable.of_norm_bounded hu (fun k => bt_bound k w hw)
  have hdiff := differentiableOn_tsum_of_summable_norm hu (fun k => (bt_diff k).differentiableOn) U0_open
    (fun k w hw => bt_bound k w hw)
  have hG : Differentiable ℂ (fun w => 2 * F w - 1) := (hF.const_mul 2).sub_const 1
  have h2U : (2 : ℂ) ∈ U0 := by
    constructor <;> simp <;> norm_num
  have heq : Set.EqOn (fun w => ∑' k, bt k w) (fun w => 2 * F w - 1) U0 := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (hdiff.analyticOnNhd U0_open)
      (hG.differentiableOn.analyticOnNhd U0_open) U0_conv.isPreconnected h2U ?_
    have hopen : {w : ℂ | 1 < w.re} ∩ U0 ∈ 𝓝 (2 : ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter U0_open).mem_nhds ⟨by simp, h2U⟩
    filter_upwards [hopen] with w hw
    have h1 := (hsum w hw.2).hasSum.tendsto_sum_nat
    refine tendsto_nhds_unique h1 ?_
    simp_rw [bt_partial]
    have h3 : Tendsto (fun K : ℕ => (4 * K + 1 : ℂ) ^ (-w)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hw1 : 1 < w.re := hw.1
      have h4 : ∀ K : ℕ, ‖(4 * K + 1 : ℂ) ^ (-w)‖ = (4 * K + 1 : ℝ) ^ (-w.re) := by
        intro K
        rw [show (4 * K + 1 : ℂ) = ((4 * K + 1 : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
      simp_rw [h4]
      refine (tendsto_rpow_neg_atTop (by linarith : 0 < w.re)).comp ?_
      exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa using (((hs w hw.1).const_mul 2).sub_const 1).add h3
  constructor
  · have := (hsum s hsU).hasSum
    rwa [show ∑' k, bt k s = 2 * F s - 1 from heq hsU] at this
  · have h1 := hasSum_deriv_of_summable_norm hu (fun k => (bt_diff k).differentiableOn) U0_open
      (fun k w hw => bt_bound k w hw) hsU
    have h2 : deriv (fun w => ∑' k, bt k w) s = deriv (fun w => 2 * F w - 1) s :=
      (heq.eventuallyEq_of_mem (U0_open.mem_nhds hsU)).deriv_eq
    rw [h2] at h1
    have h3 : deriv (fun w => 2 * F w - 1) s = 2 * deriv F s := by
      rw [deriv_sub_const, deriv_const_mul _ (hF s)]
    rwa [h3] at h1

lemma one_mem_U0 : (1 : ℂ) ∈ U0 := by constructor <;> simp <;> norm_num
lemma zero_mem_U0 : (0 : ℂ) ∈ U0 := by constructor <;> simp 

lemma ps_of_coeff (c : ℕ → ℂ) (h0 : ∀ k, c (4 * k) = 0) (h1 : ∀ k, c (4 * k + 1) = 1) (h2 : ∀ k, c (4 * k + 2) = 0)
    (h3 : ∀ k, c (4 * k + 3) = -1) (s : ℂ) (K : ℕ) :
    ∑ n ∈ Finset.range (4 * K), c n / (n : ℂ) ^ s = ps K s := by
  induction K with
  | zero => simp [ps]
  | succ K ih =>
    have : ps (K + 1) s = ps K s + ((4 * K + 1 : ℂ) ^ (-s) - (4 * K + 3 : ℂ) ^ (-s)) := by
      unfold ps; rw [Finset.sum_range_succ]
    rw [show 4 * (K + 1) = 4 * K + 3 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, this, h0, h1, h2, h3, cpow_neg, cpow_neg]
    push_cast
    ring

lemma tendsto_four : Tendsto (fun K : ℕ => 4 * K) atTop atTop :=
  tendsto_id.const_mul_atTop' (by norm_num)

lemma sinZeta_ps (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun K => ps K s) atTop (𝓝 (HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s)) := by
  have h := (HurwitzZeta.hasSum_nat_sinZeta (1 / 4) hs).tendsto_sum_nat.comp tendsto_four
  refine h.congr fun K => ?_
  refine ps_of_coeff (fun n => ((Real.sin (2 * Real.pi * (1 / 4) * n) : ℝ) : ℂ)) ?_ ?_ ?_ ?_ s K <;> intro k
  · have : Real.sin (2 * Real.pi * (1 / 4) * ((4 * k : ℕ) : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (1 / 4) * ((4 * k : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    rw [this]; simp
  · have : Real.sin (2 * Real.pi * (1 / 4) * ((4 * k + 1 : ℕ) : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4) * ((4 * k + 1 : ℕ) : ℝ) = Real.pi / 2 + k * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [this]; simp
  · have : Real.sin (2 * Real.pi * (1 / 4) * ((4 * k + 2 : ℕ) : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (1 / 4) * ((4 * k + 2 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    rw [this]; simp
  · have : Real.sin (2 * Real.pi * (1 / 4) * ((4 * k + 3 : ℕ) : ℝ)) = -1 := by
      rw [show 2 * Real.pi * (1 / 4) * ((4 * k + 3 : ℕ) : ℝ) = (Real.pi / 2 + Real.pi) + k * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [this]; simp


lemma chi4_vals (k : ℕ) : ZMod.χ₄ ((4 * k : ℕ) : ZMod 4) = 0 ∧ ZMod.χ₄ ((4 * k + 1 : ℕ) : ZMod 4) = 1 ∧
    ZMod.χ₄ ((4 * k + 2 : ℕ) : ZMod 4) = 0 ∧ ZMod.χ₄ ((4 * k + 3 : ℕ) : ZMod 4) = -1 := by
  have h : ((4 : ℕ) : ZMod 4) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> rw [show (4 : ZMod 4) = 0 from h, zero_mul] <;> decide

lemma beta_diff : Differentiable ℂ dirichletBeta := by
  apply DirichletCharacter.differentiable_LFunction
  intro h
  have := DFunLike.congr_fun h (3 : ZMod 4)
  rw [MulChar.ringHomComp_apply, MulChar.one_apply (by decide), show ZMod.χ₄ (3 : ZMod 4) = -1 by decide] at this
  norm_num at this

lemma beta_ps (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun K => ps K s) atTop (𝓝 (dirichletBeta s)) := by
  have h0 : LSeriesSummable (fun n : ℕ => (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (n : ZMod 4)) s :=
    ZMod.LSeriesSummable_of_one_lt_re _ hs
  have h := (h0.LSeriesHasSum : HasSum _ _).tendsto_sum_nat.comp tendsto_four
  unfold dirichletBeta
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
  refine h.congr fun K => ?_
  rw [← ps_of_coeff (fun n : ℕ => (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (n : ZMod 4)) ?_ ?_ ?_ ?_ s K]
  · refine Finset.sum_congr rfl fun n _ => ?_
    exact LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs) _ _
  all_goals
    intro k
    obtain ⟨a, b, c, d⟩ := chi4_vals k
    simp only [MulChar.ringHomComp_apply]
  · rw [a]; simp
  · rw [b]; simp
  · rw [c]; simp
  · rw [d]; simp

noncomputable def G1 (s : ℂ) : ℂ := 2 * (4 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) s

lemma G1_diff : Differentiable ℂ G1 := by
  intro s
  unfold G1
  exact (((differentiableAt_id.neg).const_cpow (Or.inl (by norm_num))).const_mul 2).mul
    (HurwitzZeta.differentiable_hurwitzZetaOdd _ s)

lemma G1_ps (s : ℂ) (hs : 1 < s.re) : Tendsto (fun K => ps K s) atTop (𝓝 (G1 s)) := by
  have h := ((HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc (a := 1 / 4) (by constructor <;> norm_num) hs).mul_left
    (2 * (4 : ℂ) ^ (-s))).tendsto_sum_nat
  refine h.congr fun K => ?_
  unfold ps
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : ∀ x : ℝ, 0 < x → ((4 * x : ℝ) : ℂ) ^ (-s) = (4 : ℂ) ^ (-s) * (1 / (x : ℂ) ^ s) := by
    intro x hx
    rw [ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num) hx.le, cpow_neg (x : ℂ), one_div]
    simp
  have h1 := key (k + 1 / 4) (by positivity)
  have h2 := key (k + 1 - 1 / 4) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [show (4 * k + 1 : ℂ) = ((4 * (k + 1 / 4) : ℝ) : ℂ) by push_cast; ring,
    show (4 * k + 3 : ℂ) = ((4 * (k + 1 - 1 / 4) : ℝ) : ℂ) by push_cast; ring, h1, h2]
  push_cast
  ring

noncomputable def gq : ℝ := Real.log (Real.Gamma (1 / 4)) - Real.log (Real.Gamma (3 / 4))

lemma G1_zero : G1 0 = 1 / 2 := by
  have h := (accel G1 G1_diff G1_ps 0 zero_mem_U0).1
  have h1 : ∀ k, bt k 0 = 0 := by intro k; unfold bt; simp; norm_num
  simp_rw [h1] at h
  have := h.unique hasSum_zero
  linear_combination this / 2

lemma gamma_lim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (Real.log (4 * j + 3) - Real.log (4 * j + 1))
    - 1 / 2 * Real.log n) atTop (𝓝 gq) := by
  have l1 := (Real.GammaSeq_tendsto_Gamma (1 / 4)).log (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have l2 := (Real.GammaSeq_tendsto_Gamma (3 / 4)).log (Real.Gamma_pos_of_pos (by norm_num)).ne'
  refine (l1.sub l2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ a : ℝ, 0 < a → Real.log (Real.GammaSeq a n) = a * Real.log n + Real.log (n.factorial)
      - ∑ j ∈ Finset.range (n + 1), Real.log (a + j) := by
    intro a ha
    have hp : ∀ j ∈ Finset.range (n + 1), (a + j : ℝ) ≠ 0 := fun j _ => by positivity
    have hp' : ∏ j ∈ Finset.range (n + 1), (a + j : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 hp
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    unfold Real.GammaSeq
    rw [Real.log_div (by positivity) hp', Real.log_mul (by positivity) hf, Real.log_rpow hn', Real.log_prod hp]
  rw [key _ (by norm_num), key _ (by norm_num), Finset.sum_sub_distrib]
  have h4 : ∀ a b : ℝ, 0 < a → b = 4 * a → ∑ j ∈ Finset.range (n + 1), Real.log (4 * j + b)
      = ∑ j ∈ Finset.range (n + 1), Real.log (a + j) + (n + 1) * Real.log 4 := by
    intro a b ha hb
    rw [show ((n : ℝ) + 1) * Real.log 4 = ∑ j ∈ Finset.range (n + 1), Real.log 4 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.log_mul (by positivity) (by norm_num), hb]
    congr 1; ring
  rw [h4 (3 / 4) 3 (by norm_num) (by norm_num), h4 (1 / 4) 1 (by norm_num) (by norm_num)]
  ring

lemma clog_nat (m : ℕ) : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (by positivity)]; simp

lemma G1_deriv_zero : deriv G1 0 = ((gq - Real.log 2 : ℝ) : ℂ) := by
  have h := (accel G1 G1_diff G1_ps 0 zero_mem_U0).2.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have e : ∀ K : ℕ, ∑ k ∈ Finset.range K, deriv (bt k) 0 =
      ((2 * ∑ j ∈ Finset.range K, (Real.log (4 * j + 3) - Real.log (4 * j + 1)) - Real.log (4 * K + 1) : ℝ) : ℂ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, bt_deriv, Finset.sum_range_succ]
      have a1 := clog_nat (4 * K + 1)
      have a2 := clog_nat (4 * K + 3)
      have a3 := clog_nat (4 * (K + 1) + 1)
      push_cast at a1 a2 a3 ⊢
      rw [a1, a2, a3]
      simp
      ring
  have l : Tendsto (fun n : ℕ => 2 * (∑ j ∈ Finset.range (n + 1), (Real.log (4 * j + 3) - Real.log (4 * j + 1))
    - 1 / 2 * Real.log n) - Real.log ((4 * (n + 1 : ℕ) + 1) / n)) atTop (𝓝 (2 * gq - Real.log 4)) := by
    refine (gamma_lim.const_mul 2).sub (Tendsto.log ?_ (by norm_num))
    have : Tendsto (fun n : ℕ => (4 : ℝ) + 5 * (1 / (n : ℝ))) atTop (𝓝 (4 + 5 * 0)) :=
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul 5).const_add 4
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have l' := (Complex.continuous_ofReal.tendsto _).comp l
  have := tendsto_nhds_unique (h.congr' ?_) l'
  · have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4] at this
    push_cast at this ⊢
    linear_combination this / 2
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    rw [e, Real.log_div (by positivity) hn']
    congr 1
    ring

/-- functional equation: value and derivative at 1 -/
lemma F1_vals : HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) 1 = ((Real.pi / 4 : ℝ) : ℂ) ∧
    deriv (HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle)) 1 =
      ((Real.pi / 4 * (Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) - Real.pi / 2 * gq : ℝ) : ℂ) := by
  set F := HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) with hF
  set Z := HurwitzZeta.hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) with hZ
  have hFd : Differentiable ℂ F := HurwitzZeta.differentiableAt_sinZeta _
  have hZd : Differentiable ℂ Z := HurwitzZeta.differentiable_hurwitzZetaOdd _
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hZ0 : Z 0 = 1 / 4 := by
    have := G1_zero
    unfold G1 at this
    rw [← hZ] at this
    simp at this
    linear_combination this / 2
  have hl4 : Complex.log 4 = ((2 * Real.log 2 : ℝ) : ℂ) := by
    have := clog_nat 4
    push_cast at this
    rw [this, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hZ1 : deriv Z 0 = ((gq / 2 : ℝ) : ℂ) := by
    have h1 : HasDerivAt (fun s : ℂ => (4 : ℂ) ^ (-s)) (-(Complex.log 4)) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).neg).const_cpow (c := 4) (Or.inl (by norm_num))
      convert! this using 1
      simp
    have h2 := ((h1.const_mul 2).mul (hZd 0).hasDerivAt).deriv
    have h3 : deriv G1 0 = _ := h2
    rw [G1_deriv_zero, hZ0, hl4] at h3
    simp at h3
    push_cast
    linear_combination -h3 / 2
  have hfe : (fun s : ℂ => Z (1 - s)) =ᶠ[𝓝 1]
      (fun s => 2 * (2 * Real.pi) ^ (-s) * Gamma s * Complex.sin (Real.pi * s / 2) * F s) := by
    have : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with s hs
    refine HurwitzZeta.hurwitzZetaOdd_one_sub _ fun n hn => ?_
    rw [hn] at hs
    simp at hs
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hv := hfe.eq_of_nhds
  simp only [sub_self, hZ0, mul_one, Complex.sin_pi_div_two, Complex.Gamma_one, cpow_neg_one] at hv
  have hF1 : F 1 = Real.pi / 4 := by
    field_simp at hv
    linear_combination -hv / 4
  refine ⟨by rw [hF1]; push_cast; rfl, ?_⟩
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by simpa using hpi
  have hl : Complex.log (2 * Real.pi) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  have d1 : HasDerivAt (fun s : ℂ => (2 * Real.pi : ℂ) ^ (-s)) (-(Complex.log (2 * Real.pi) * (2 * Real.pi)⁻¹)) 1 := by
    have := ((hasDerivAt_id (1 : ℂ)).neg).const_cpow (c := 2 * Real.pi) (Or.inl h2pi)
    convert! this using 1
    simp [cpow_neg_one]; ring
  have d2 : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 := by
    have := Complex.hasDerivAt_Gamma_one
    exact this
  have d3 : HasDerivAt (fun s : ℂ => Complex.sin (Real.pi * s / 2)) 0 1 := by
    have h := (((hasDerivAt_id (1 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2).csin
    convert! h using 1
    simp
  have d4 := (((d1.const_mul 2).fun_mul d2).fun_mul d3).fun_mul (hFd 1).hasDerivAt
  have d5 : HasDerivAt (fun s : ℂ => Z (1 - s)) (-deriv Z 0) 1 := by
    have h1 : HasDerivAt Z (deriv Z 0) (1 - 1) := by rw [sub_self]; exact (hZd 0).hasDerivAt
    exact h1.comp_const_sub 1 1
  have d6 := d5.unique (d4.congr_of_eventuallyEq hfe)
  simp only [Complex.Gamma_one, mul_one, Complex.sin_pi_div_two, hF1, hZ1, hl, cpow_neg_one, mul_zero, add_zero] at d6
  field_simp at d6
  have hi : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hpi
  push_cast at d6 ⊢
  linear_combination -d6 / 4 + Real.pi * ((Real.log (2 * Real.pi) : ℝ) : ℂ) / 4 * hi

lemma beta_eq : dirichletBeta 1 = HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) 1 ∧
    deriv dirichletBeta 1 = deriv (HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle)) 1 := by
  have h1 := accel _ beta_diff beta_ps 1 one_mem_U0
  have h2 := accel _ (HurwitzZeta.differentiableAt_sinZeta _) sinZeta_ps 1 one_mem_U0
  constructor
  · linear_combination (h1.1.unique h2.1) / 2
  · linear_combination (h1.2.unique h2.2) / 2

noncomputable def L1 : ℝ := Real.pi / 4 * (Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) - Real.pi / 2 * gq

lemma X_lim : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, ((1 : ℝ) / (4 * k + 1) - 1 / (4 * k + 3))) atTop (𝓝 (Real.pi / 4)) := by
  have h := (accel _ (HurwitzZeta.differentiableAt_sinZeta _) sinZeta_ps 1 one_mem_U0).1.tendsto_sum_nat
  rw [F1_vals.1] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  have h0 : Tendsto (fun K : ℕ => (1 : ℝ) / (4 * K + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h3 := ((h2.sub h0).add_const 1).div_const 2
  have e2 : ((2 * ((Real.pi / 4 : ℝ) : ℂ) - 1).re - 0 + 1) / 2 = Real.pi / 4 := by
    rw [show (2 * ((Real.pi / 4 : ℝ) : ℂ) - 1) = ((2 * (Real.pi / 4) - 1 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; ring
  rw [e2] at h3
  refine h3.congr fun K => ?_
  simp only [Function.comp]
  rw [bt_partial]
  have : 2 * ps K 1 - 1 + (4 * K + 1 : ℂ) ^ (-1 : ℂ) =
      ((2 * (∑ k ∈ Finset.range K, ((1 : ℝ) / (4 * k + 1) - 1 / (4 * k + 3))) - 1 + 1 / (4 * K + 1) : ℝ) : ℂ) := by
    unfold ps
    push_cast
    simp_rw [cpow_neg_one, one_div]
  rw [this, ofReal_re]; ring

lemma Y_lim : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (Real.log (4 * k + 1) / (4 * k + 1) - Real.log (4 * k + 3) / (4 * k + 3)))
    atTop (𝓝 (-L1)) := by
  have h := (accel _ (HurwitzZeta.differentiableAt_sinZeta _) sinZeta_ps 1 one_mem_U0).2.tendsto_sum_nat
  rw [F1_vals.2] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  have h0 : Tendsto (fun K : ℕ => Real.log (4 * K + 1) / (4 * K + 1)) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    refine this.comp ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h3 := (h2.add h0).div_const (-2)
  have e2 : ((2 * ((L1 : ℝ) : ℂ)).re + 0) / (-2) = -L1 := by
    rw [show (2 * ((L1 : ℝ) : ℂ)) = ((2 * L1 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; ring
  change Tendsto _ _ (𝓝 (((2 * ((L1 : ℝ) : ℂ)).re + 0) / (-2))) at h3
  rw [e2] at h3
  refine h3.congr fun K => ?_
  simp only [Function.comp]
  have e : ∀ K : ℕ, ∑ k ∈ Finset.range K, deriv (bt k) 1 =
      ((-2 * ∑ k ∈ Finset.range K, (Real.log (4 * k + 1) / (4 * k + 1) - Real.log (4 * k + 3) / (4 * k + 3))
        - Real.log (4 * K + 1) / (4 * K + 1) : ℝ) : ℂ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, bt_deriv, Finset.sum_range_succ]
      have a1 := clog_nat (4 * K + 1)
      have a2 := clog_nat (4 * K + 3)
      have a3 := clog_nat (4 * (K + 1) + 1)
      simp only [cpow_neg_one]
      push_cast at a1 a2 a3 ⊢
      rw [a1, a2, a3]
      ring
  rw [e, ofReal_re]; ring
end ana

section final
open Filter Asymptotics Topology

lemma chi_vals (k : ℕ) : chi (4 * k) = 0 ∧ chi (4 * k + 1) = 1 ∧ chi (4 * k + 2) = 0 ∧ chi (4 * k + 3) = -1 := by
  obtain ⟨a, b, c, d⟩ := chi4_vals k
  unfold chi
  rw [a, b, c, d]
  norm_num

lemma XX_four (K : ℕ) : XX (4 * K) = ∑ k ∈ Finset.range K, ((1 : ℝ) / (4 * k + 1) - 1 / (4 * k + 3)) := by
  induction K with
  | zero => simp [XX]
  | succ K ih =>
    obtain ⟨a, b, c, d⟩ := chi_vals K
    have a' : chi (4 * K + 4) = 0 := (chi_vals (K + 1)).1
    have : XX (4 * (K + 1)) = XX (4 * K) + chi (4 * K + 1) / (4 * K + 1 : ℕ) + chi (4 * K + 2) / (4 * K + 2 : ℕ)
        + chi (4 * K + 3) / (4 * K + 3 : ℕ) + chi (4 * K + 4) / (4 * K + 4 : ℕ) := by
      unfold XX
      rw [show 4 * (K + 1) = 4 * K + 1 + 1 + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    rw [this, ih, Finset.sum_range_succ, b, c, d, a']
    push_cast
    ring

lemma YY_four (K : ℕ) : YY (4 * K) =
    ∑ k ∈ Finset.range K, (Real.log (4 * k + 1) / (4 * k + 1) - Real.log (4 * k + 3) / (4 * k + 3)) := by
  induction K with
  | zero => simp [YY]
  | succ K ih =>
    obtain ⟨a, b, c, d⟩ := chi_vals K
    have a' : chi (4 * K + 4) = 0 := (chi_vals (K + 1)).1
    have : YY (4 * (K + 1)) = YY (4 * K) + chi (4 * K + 1) * Real.log (4 * K + 1 : ℕ) / (4 * K + 1 : ℕ)
        + chi (4 * K + 2) * Real.log (4 * K + 2 : ℕ) / (4 * K + 2 : ℕ)
        + chi (4 * K + 3) * Real.log (4 * K + 3 : ℕ) / (4 * K + 3 : ℕ)
        + chi (4 * K + 4) * Real.log (4 * K + 4 : ℕ) / (4 * K + 4 : ℕ) := by
      unfold YY
      rw [show 4 * (K + 1) = 4 * K + 1 + 1 + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    rw [this, ih, Finset.sum_range_succ, b, c, d, a']
    push_cast
    ring

noncomputable def S0 : ℝ := Real.eulerMascheroniConstant + 4 / Real.pi * L1

lemma sumR_bound (n : ℕ) (hn : 1 ≤ n) :
    |sumR n - Real.pi * (Real.log n + S0)| ≤ 44 * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  have h := asym (Real.pi / 4) (-L1) (by simp_rw [XX_four]; exact X_lim) (by simp_rw [YY_four]; exact Y_lim) n hn
  have e1 : sumR n = 4 * ∑ k ∈ Finset.Icc 1 n, (fx k : ℝ) / k := by
    unfold sumR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have := r_eq k (by omega)
    have h2 : (r k : ℝ) = 4 * (fx k : ℝ) := by exact_mod_cast this
    rw [h2]; ring
  have hpi := Real.pi_ne_zero
  have e2 : sumR n - Real.pi * (Real.log n + S0) = 4 * (∑ k ∈ Finset.Icc 1 n, (fx k : ℝ) / k
      - ((Real.log n + Real.eulerMascheroniConstant) * (Real.pi / 4) - -L1)) := by
    rw [e1, S0]; field_simp; ring
  rw [e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

lemma S_eq : sierpinskiS = S0 := by
  refine Tendsto.limUnder_eq ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => 44 / Real.pi * (n : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul (44 / Real.pi)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := sumR_bound n hn
  have hpi := Real.pi_pos
  have e : sumR n / Real.pi - Real.log n - S0 = (sumR n - Real.pi * (Real.log n + S0)) / Real.pi := by
    field_simp; ring
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
  refine h.trans (le_of_eq ?_)
  field_simp

lemma S0_closed : S0 = Real.log (4 * Real.pi ^ 3 * Real.exp (2 * Real.eulerMascheroniConstant) / Real.Gamma (1 / 4) ^ 4) := by
  have hpi := Real.pi_pos
  have g1 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have g3 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hr := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hr
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hl := congrArg Real.log hr
  rw [Real.log_mul g1.ne' g3.ne', Real.log_div hpi.ne' (by positivity), Real.log_div hs2.ne' (by norm_num),
    Real.log_sqrt (by norm_num)] at hl
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have e : S0 = 2 * Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 2 * gq := by
    unfold S0 L1; field_simp; ring
  rw [e, gq, Real.log_mul (by norm_num) hpi.ne']
  have g3' : Real.log (Real.Gamma (3 / 4)) = Real.log Real.pi + Real.log 2 / 2 - Real.log (Real.Gamma (1 / 4)) := by linarith
  rw [g3']
  norm_num
  ring

end final

end A241017

open A241017 in
theorem OMA.solution : type_of% @OMA.S_oeis_a241017_c2.main := by
  rw [S_eq]
  refine ⟨?_, S0_closed, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 44 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h := sumR_bound n hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact h
  · rw [beta_eq.1, beta_eq.2, F1_vals.1, F1_vals.2]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold S0 L1
    push_cast
    field_simp
