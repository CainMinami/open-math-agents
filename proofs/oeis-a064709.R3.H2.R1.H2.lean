import OMAReductions.R_oeis_a064709_R3_H2_R1

-- Step oeis-a064709.R3.H2.R1.H2: hypothesis H2 of reduction oeis-a064709.R3.H2.R1
-- Credit: @bentrd
-- Source: https://oeis.org/A064709
-- Reduction by @PythonProgrammer77, PR #405725.

/-!
Write b = 2k + 1 and use the ring with basis 1, ω where ω² = ω − 1.
The element z with trace 1 and ω-coordinate 3^k has norm (1 + 3^b)/4.
We exclude norm q^j for q an odd prime and j ≥ 5 coprime to six.

A short vector parallel to z modulo q has norm q and divides z.
Coprimality with the conjugate then recovers an exact j-th root w,
including the unit. Reduction modulo three shows the factor relating
the ω-coordinates of w and w^j is prime to three. So 3^k divides the
nonzero ω-coordinate of w, contradicting the size of its norm.
-/

namespace TernaryWindow

abbrev E := QuadraticAlgebra ℤ (-1) 1
open QuadraticAlgebra

lemma size (z : E) :
    4 * norm z = (2 * z.re + z.im)^2 + 3 * z.im^2 := by
  rw [norm_def]
  ring

lemma scalar_norm (z : E) : (↑(norm z) : E) = z * star z := by
  simpa using algebraMap_norm_eq_mul_star z

lemma small_norm {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (d : E) (hd : d.re ≠ 0 ∨ d.im ≠ 0)
    (hx : |d.re| ≤ (q.sqrt : ℤ)) (hy : |d.im| ≤ (q.sqrt : ℤ))
    (hdiv : (q : ℤ) ∣ norm d) : norm d = (q : ℤ) := by
  have pos : 0 < norm d := by
    rcases hd with h|h
    · have h' := sq_pos_of_ne_zero h
      rw [norm_def]
      nlinarith [sq_nonneg (d.re + d.im), sq_nonneg d.im]
    · nlinarith [size d, sq_pos_of_ne_zero h, sq_nonneg (2*d.re+d.im)]
  have hs : (q.sqrt : ℤ)^2 ≤ (q : ℤ) := by exact_mod_cast Nat.sqrt_le' q
  have hs' : (q.sqrt : ℤ)^2 < (q : ℤ) := by
    refine lt_of_le_of_ne hs ?_
    intro h
    have e : q.sqrt * q.sqrt = q := by rw [sq] at h; exact_mod_cast h
    have h1 := (Nat.dvd_prime hq).mp (show q.sqrt ∣ q from ⟨_, e.symm⟩)
    rcases h1 with h1|h1 <;> rw [h1] at e <;> nlinarith
  have lt : norm d < 3*(q : ℤ) := by
    rw [norm_def]
    nlinarith [sq_nonneg (d.re-d.im), sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2,
      sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2]
  obtain ⟨r, hr⟩ := hdiv
  have qr : 0 < (q : ℤ) := by omega
  have r1 : 0 < r := by nlinarith
  have r2 : r < 3 := by nlinarith
  have o : Odd (q : ℤ) := by exact_mod_cast hq.odd_of_ne_two (by omega)
  rcases o with ⟨k,hk⟩
  rcases show r = 1 ∨ r = 2 by omega with h|h
  · rw [hr,h,mul_one]
  rw [norm_def,h] at hr
  have t : ∀ a : ℤ, ∃ b, a = 2*b ∨ a = 2*b+1 :=
    fun a => ⟨a/2, by omega⟩
  rcases t d.re with ⟨u,hu|hu⟩ <;> rcases t d.im with ⟨v,hv|hv⟩ <;>
    rw [hu,hv,hk] at hr <;> ring_nf at hr <;> omega

lemma short_vector {q : ℕ} (hq : q.Prime) (z : E) :
    ∃ d : E, (d.re ≠ 0 ∨ d.im ≠ 0) ∧ |d.re| ≤ (q.sqrt : ℤ) ∧
      |d.im| ≤ (q.sqrt : ℤ) ∧ (q : ℤ) ∣ (z * star d).im := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let f (u : Fin (q.sqrt + 1) × Fin (q.sqrt + 1)) : ℤ :=
    z.im * u.1.val - z.re * u.2.val
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u => (f u : ZMod q)) (by
      simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using Nat.lt_succ_sqrt q)
  refine ⟨⟨(y.1.val : ℤ) - x.1.val, (y.2.val : ℤ) - x.2.val⟩, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact hne (Prod.ext (Fin.ext (by dsimp at h; omega)) (Fin.ext (by dsimp at h; omega)))
  · rw [abs_le]; dsimp; omega
  · rw [abs_le]; dsimp; omega
  · have t := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    convert t using 1
    simp only [im_mul, re_star, im_star, f]
    ring

lemma split_scalar {q : ℕ} (hq : q.Prime) (x : E)
    (hi : (q : ℤ) ∣ x.im) (hn : (q : ℤ) ∣ norm x) : (q : E) ∣ x := by
  have pq : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  have hr : (q : ℤ) ∣ x.re := by
    refine pq.dvd_of_dvd_pow (n := 2) ?_
    have h := dvd_sub (dvd_sub hn (dvd_mul_of_dvd_right hi ((1:ℤ)*x.re)))
      (dvd_mul_of_dvd_right hi x.im)
    rw [norm_def] at h
    convert h using 1
    ring
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hi
  refine ⟨⟨a,b⟩, ?_⟩
  ext <;> simp [ha,hb]

lemma cancel_scalar {q : ℕ} (hq : q.Prime) {x y : E} (h : (q : E)*x = q*y) : x = y := by
  have a := congrArg QuadraticAlgebra.re h
  have b := congrArg QuadraticAlgebra.im h
  simp [hq.ne_zero] at a b
  exact QuadraticAlgebra.ext a b

lemma norm_factor {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (z : E)
    (ht : z + star z = 1) (hn : (q : ℤ) ∣ norm z) :
    ∃ d : E, norm d = (q : ℤ) ∧ d ∣ z := by
  obtain ⟨d,hd,hx,hy,hi⟩ := short_vector hq z
  obtain ⟨t,he⟩ := split_scalar hq (z * star d) hi (by
    rw [map_mul]
    exact dvd_mul_of_dvd_left hn _)
  have hdvd : (q : E) ∣ (↑(norm d) : E) := by
    refine ⟨t*d + star (t*d), ?_⟩
    have e : z * (↑(norm d) : E) = q * (t*d) := by
      rw [scalar_norm]
      linear_combination (norm := ring) d * he
    have f := congrArg star e
    simp only [star_mul, star_intCast, star_natCast] at f
    calc
      _ = (z + star z) * (↑(norm d) : E) := by rw [ht,one_mul]
      _ = _ := by rw [add_mul,e,mul_comm (star z),f,star_mul t d]; ring
  have dn : norm d = (q : ℤ) := by
    apply small_norm hq hq2 d hd hx hy
    obtain ⟨a, ha⟩ := hdvd
    refine ⟨a.re, ?_⟩
    simpa using congrArg QuadraticAlgebra.re ha
  refine ⟨d,dn,t,cancel_scalar hq ?_⟩
  have e : (q : E) = d * star d := by simpa [dn] using scalar_norm d
  calc
    _ = d * (z * star d) := by rw [e]; ring
    _ = _ := by rw [he]; ring

lemma unit_period (u : E) (hu : norm u = 1) : u ^ 6 = 1 := by
  have h := size u
  rw [hu] at h
  have hy : -1 ≤ u.im ∧ u.im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2*u.re+u.im)]
  have hx : -1 ≤ u.re ∧ u.re ≤ 1 := by
    rw [norm_def] at hu
    constructor <;> nlinarith [sq_nonneg (2*u.im+u.re)]
  rcases u with ⟨x,y⟩
  rw [norm_def] at hu
  dsimp at hx hy hu
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at hu
  all_goals decide +kernel

lemma take_root {q j : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hj : 5 ≤ j) (ho : Odd j) (h3 : ¬3 ∣ j) (z : E)
    (ht : z + star z = 1) (hn : norm z = (q : ℤ)^j) :
    ∃ w : E, norm w = (q : ℤ) ∧ w^j = z := by
  obtain ⟨d,hd,hdz⟩ := norm_factor hq hq2 z ht
    (hn.symm ▸ dvd_pow_self _ (by omega : j ≠ 0))
  have cp : IsCoprime z (star z) := ⟨1,1,by simpa using ht⟩
  have hdq : d ∣ (q : E) := ⟨star d, by simpa [hd] using scalar_norm d⟩
  have hdj : d^j ∣ z * star z := by
    rw [← scalar_norm,hn]
    push_cast
    exact pow_dvd_pow_of_dvd hdq _
  obtain ⟨u,hu⟩ := (cp.of_isCoprime_of_dvd_left hdz).pow_left.dvd_of_dvd_mul_right hdj
  have un : norm u = 1 := by
    have e := hn.symm.trans (congrArg QuadraticAlgebra.norm hu)
    rw [map_mul,map_pow,hd] at e
    have hqpos := hq.pos
    exact mul_left_cancel₀ (by positivity : (q : ℤ)^j ≠ 0) (by rwa [mul_one,eq_comm])
  have u6 := unit_period u un
  obtain ⟨m,hm⟩ := ho
  have hj6 : j = 6*(j/6)+1 ∨ j = 6*(j/6)+5 := by omega
  rcases hj6 with hj6|hj6
  · exact ⟨d*u, by rw [map_mul,un,mul_one,hd], by
      rw [hu,mul_pow]
      congr 1
      conv_lhs => rw [hj6,pow_add,pow_mul,u6,one_pow,one_mul,pow_one]⟩
  · exact ⟨d*u^5, by rw [map_mul,map_pow,un,one_pow,mul_one,hd], by
      rw [hu,mul_pow,← pow_mul,show 5*j = 6*(5*(j/6)+4)+1 by omega,
        pow_add,pow_mul,u6,one_pow,one_mul,pow_one]⟩

/-- Recording both coordinates modulo three after dividing the imaginary
coordinate by the original one. No division in the coefficient ring is needed. -/
lemma coeff (z : E) (n : ℕ) :
    let a := z.re - z.im
    (z^n).re - (z^n).im ≡ a^n [ZMOD 3] ∧
    ∃ c : ℤ, (z^n).im = z.im*c ∧ a*c ≡ (n : ℤ)*a^n [ZMOD 3] := by
  let a := z.re - z.im
  let s (m : ℕ) := (z^m).re - (z^m).im
  change s n ≡ a^n [ZMOD 3] ∧ ∃ c : ℤ, (z^n).im = z.im*c ∧ a*c ≡ (n : ℤ)*a^n [ZMOD 3]
  induction n with
  | zero => exact ⟨by simp [s],0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨hs,c,hi,hc⟩ := ih
    constructor
    · rw [pow_succ a]
      refine Int.ModEq.trans ?_ (hs.mul_right a)
      refine Int.modEq_iff_dvd.mpr ⟨z.im * (z^n).im, ?_⟩
      simp only [s, a, pow_succ, re_mul, im_mul]
      ring
    · refine ⟨s n + (a + 3*z.im)*c, ?_, ?_⟩
      · simp only [s,a,pow_succ,im_mul]
        rw [hi]
        ring
      · refine Int.ModEq.trans ?_ (Int.ModEq.trans ((hs.add hc).mul_right a) ?_)
        · exact Int.modEq_iff_dvd.mpr ⟨-(z.im*c*a),by ring⟩
        · rw [pow_succ, Nat.cast_succ]
          ring_nf
          exact Int.ModEq.refl _

lemma im_dvd (w : E) (j k : ℕ) (h3 : ¬3 ∣ j)
    (ht : 2*(w^j).re + (w^j).im = 1) (hi : (w^j).im = (3 : ℤ)^k) :
    (3 : ℤ)^k ∣ w.im := by
  obtain ⟨hs,c,he,hc⟩ := coeff w j
  have ha : ¬ (3 : ℤ) ∣ (w.re - w.im)^j := by
    intro h
    have := hs.dvd_iff.mpr h
    omega
  have hnc : ¬ (3 : ℤ) ∣ c := by
    intro h
    have e := hc.dvd_iff.mp (dvd_mul_of_dvd_right h (w.re-w.im))
    have hj : (3 : ℤ) ∣ (j : ℤ) := (Int.prime_three.dvd_or_dvd e).resolve_right ha
    exact h3 (by exact_mod_cast hj)
  exact Int.prime_three.pow_dvd_of_dvd_mul_right k hnc
    (show (3:ℤ)^k ∣ w.im*c by rw [← he, hi])

/-- A proper power with exponent coprime to six cannot occur.
Writing the input as a norm gives a j-th root w. Its imaginary
coordinate would already have to be as large as that of w^j. -/
theorem exclude {q j k : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hj : 5 ≤ j) (ho : Odd j) (h3 : ¬3 ∣ j)
    (he : 3^(2*k+1) + 1 = 4*q^j) : False := by
  let y : ℤ := 3^k
  let z : E := ⟨(1-y)/2,y⟩
  have ty : 2*z.re + z.im = 1 := by
    have e : Odd y := Odd.pow (by decide : Odd (3:ℤ))
    rcases e with ⟨a,ha⟩
    change 2*((1-y)/2) + y = 1
    omega
  have ht : z + star z = 1 := by
    ext <;> simp only [re_add, re_one, im_add, im_one, re_star, im_star, one_mul] <;> omega
  have hn : norm z = (q : ℤ)^j := by
    have h : (3:ℤ)^(2*k+1) + 1 = 4*(q:ℤ)^j := by exact_mod_cast he
    rw [pow_succ, Nat.mul_comm 2 k, pow_mul] at h
    have e := size z
    rw [ty, show z.im = (3:ℤ)^k from rfl] at e
    linarith
  obtain ⟨w, hw, hpow⟩ := take_root hq hq2 hj ho h3 z ht hn
  have hwdiv : (3 : ℤ)^k ∣ w.im := im_dvd w j k h3 (by rwa [hpow]) (by rw [hpow])
  have hw0 : w.im ≠ 0 := by
    obtain ⟨_, c, hc, _⟩ := coeff w j
    rw [hpow] at hc
    intro e
    rw [e,zero_mul] at hc
    exact (by positivity : (3 : ℤ)^k ≠ 0) hc
  have hle : (3 : ℤ)^k ≤ |w.im| := Int.le_of_dvd (abs_pos.mpr hw0) ((dvd_abs _ _).mpr hwdiv)
  have hsmall : (q : ℤ)^j ≤ (q : ℤ) := by
    have hz := size z
    rw [ty, hn, show z.im = (3:ℤ)^k from rfl] at hz
    have hh := size w
    rw [hw] at hh
    have sg : (0 : ℤ) ≤ 3^k := by positivity
    have sqle := pow_le_pow_left₀ sg hle 2
    rw [sq_abs] at sqle
    by_contra! h
    have h' : (q:ℤ)+1 ≤ (q:ℤ)^j := by omega
    nlinarith [sq_nonneg (2*w.re+w.im)]
  have lt : (q:ℤ)^1 < (q:ℤ)^j := pow_lt_pow_right₀ (by omega) (by omega)
  rw [pow_one] at lt
  exact hsmall.not_gt lt

end TernaryWindow

theorem OMA.solution : OMA.R_oeis_a064709_R3_H2_R1.H2 := by
  intro b q j hb _ hr _ _ _ _ hq hj ho h3 he hdiv _
  have hq1 := hq.one_lt
  have bq := Nat.le_of_dvd (show 0 < q-1 by omega) hdiv
  have hb' : b = 2*(b/2)+1 := by omega
  rw [hb'] at he
  exact (TernaryWindow.exclude hq (by omega) hj ho h3 he).elim
