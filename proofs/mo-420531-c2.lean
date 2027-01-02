import OMAStatements.S_mo_420531_c2
open Polynomial

namespace QuotientCriterion
variable {K : Type} [Field K] [DecidableEq K]

private theorem basisChange {T : Type} [CommRing T] [IsDomain T] [NormalizedGCDMonoid T]
    (x y A B a b u v : T)
    (e : A = b*x-a*y) (f : B = u*x+v*y)
    (ex : x = v*A+a*B) (ey : y = b*B-u*A) : gcd A B = gcd x y := by
  apply dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
  · have i := gcd_dvd_left A B
    have j := gcd_dvd_right A B
    apply dvd_gcd
    · rw [ex]
      exact dvd_add (dvd_mul_of_dvd_right i v) (dvd_mul_of_dvd_right j a)
    · rw [ey]
      exact dvd_sub (dvd_mul_of_dvd_right j b) (dvd_mul_of_dvd_right i u)
  · have i := gcd_dvd_left x y
    have j := gcd_dvd_right x y
    rw [e, f]
    exact dvd_gcd (dvd_sub (dvd_mul_of_dvd_right i b) (dvd_mul_of_dvd_right j a))
      (dvd_add (dvd_mul_of_dvd_right i u) (dvd_mul_of_dvd_right j v))

private theorem transform (P Q R s a b u v : K[X])
    (ha : P / R = s * a) (hb : Q / R = s * b) (h : u*a + v*b = 1) :
    gcd (b*P-a*Q) (u*P+v*Q-s*R) = gcd (P%R) (Q%R) := by
  have hp : P = P%R + R*(s*a) := by rw [← ha, EuclideanDomain.mod_add_div]
  have hq : Q = Q%R + R*(s*b) := by rw [← hb, EuclideanDomain.mod_add_div]
  have e : b*P-a*Q = b*(P%R)-a*(Q%R) := by
    linear_combination b * hp - a * hq
  have f : u*P+v*Q-s*R = u*(P%R)+v*(Q%R) := by
    linear_combination u * hp + v * hq + s*R * h
  rw [e, f]
  generalize P%R = x, Q%R = y
  let A := b*x-a*y
  let B := u*x+v*y
  have ex : x = v*A+a*B := by
    unfold A B
    linear_combination -x * h
  have ey : y = b*B-u*A := by
    unfold A B
    linear_combination -y * h
  exact basisChange x y A B a b u v rfl rfl ex ey

private theorem primitivePair (x y : K[X]) :
    ∃ s a b u v : K[X], x = s*a ∧ y = s*b ∧ u*a+v*b = 1 := by
  by_cases hy : y = 0
  · exact ⟨x, 1, 0, 1, 0, by simp, by simp [hy], by simp⟩
  obtain ⟨u,v,h⟩ := isCoprime_div_gcd_div_gcd (p := x) hy
  have cancel (m n : K[X]) (h : n ∣ m) : m = n * (m/n) := by
    simpa [EuclideanDomain.mod_eq_zero.mpr h] using (EuclideanDomain.mod_add_div m n).symm
  exact ⟨gcd x y, x / gcd x y, y / gcd x y, u, v,
    cancel _ _ (gcd_dvd_left x y),
    cancel _ _ (gcd_dvd_right x y), h⟩

private theorem criterion (P Q R G : K[X]) :
    G % R = gcd (P%R) (Q%R) ↔ R ∣ G - gcd (P%R) (Q%R) := by
  have hd : R ∣ G - G%R := by
    use G/R
    exact sub_eq_iff_eq_add'.mpr (EuclideanDomain.mod_add_div G R).symm
  constructor
  · intro h
    rwa [← h]
  intro h
  by_cases hr : R = 0
  · subst R
    simpa [sub_eq_zero] using h
  have small : (gcd (P%R) (Q%R)).degree < R.degree := by
    by_cases hp : P%R = 0
    · by_cases hq : Q%R = 0
      · rw [hp, hq, gcd_zero_left, normalize_zero, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hr)
      exact lt_of_le_of_lt (degree_le_of_dvd (gcd_dvd_right _ _) hq) (degree_mod_lt Q hr)
    exact lt_of_le_of_lt (degree_le_of_dvd (gcd_dvd_left _ _) hp) (degree_mod_lt P hr)
  have hdif := dvd_sub h hd
  rw [sub_sub_sub_cancel_left] at hdif
  by_contra hn
  exact (not_lt_of_ge (degree_le_of_dvd hdif (sub_ne_zero.mpr hn)))
    (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_mod_lt G hr) small))

end QuotientCriterion

open QuotientCriterion in
theorem OMA.solution : type_of% @OMA.S_mo_420531_c2.main := by
  intro K _ _ _ P Q R
  rw [criterion]
  constructor
  · intro h
    obtain ⟨s,a,b,u,v,ha,hb,he⟩ := primitivePair (P/R) (Q/R)
    refine ⟨s,a,b,u,v,ha,hb,he,?_⟩
    dsimp only
    rwa [transform P Q R s a b u v ha hb he]
  · rintro ⟨s,a,b,u,v,ha,hb,he,h⟩
    dsimp only at h
    rwa [transform P Q R s a b u v ha hb he] at h
