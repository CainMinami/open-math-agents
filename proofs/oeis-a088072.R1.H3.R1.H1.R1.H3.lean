import OMAReductions.R_oeis_a088072_R1_H3_R1_H1_R1
import Mathlib

/-! Separate the conjugate factors and peel off the full exponent of a generator. -/

namespace UpperSquare

theorem peel (a b e : ℕ) (ha : 1 < a) (he : 3 ≤ e) (hb : Odd b)
    (h : a^e+2=b^2) (z : Zsqrtd 2) (hn : z.norm.natAbs = a)
    (hg : (a:ℤ) ∣ z.re - b*z.im) :
    ∃ u : Zsqrtd 2, u.norm.natAbs = 1 ∧ (u*z^e).im = 1 := by
  let t : Zsqrtd 2 := ⟨b,1⟩
  have hh : (a:ℤ)^e + 2 = (b:ℤ)^2 := by exact_mod_cast h
  have ht : t.norm = (a:ℤ)^e := by
    change (b:ℤ)*b - 2*1*1 = _
    nlinarith
  have hab : (a:ℤ) ∣ (b:ℤ)^2-2 := by
    rw [← hh, add_sub_cancel_right]
    exact dvd_pow_self _ (by omega)
  have hs : z.norm = (a:ℤ) ∨ z.norm = -(a:ℤ) := by omega
  have hdiv : z ∣ t := by
    have hX : (a:ℤ) ∣ (b:ℤ)*z.re-2*z.im := by
      rw [show (b:ℤ)*z.re-2*z.im = b*(z.re-b*z.im)+((b:ℤ)^2-2)*z.im by ring]
      exact dvd_add (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_left hab _)
    have hx : z.norm ∣ (b:ℤ)*z.re-2*z.im := by rcases hs with hs|hs <;> simpa [hs] using hX
    have hy : z.norm ∣ z.re-b*z.im := by rcases hs with hs|hs <;> simpa [hs] using hg
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    have hne : z.norm ≠ 0 := by omega
    refine ⟨⟨x,y⟩, ?_⟩
    ext
    · change (b:ℤ) = z.re*x + 2*z.im*y
      apply mul_left_cancel₀ hne
      rw [mul_add, mul_left_comm _ z.re, mul_left_comm z.norm (2*z.im), ← hx, ← hy,
        Zsqrtd.norm_def]
      ring
    · change (1:ℤ) = z.re*y + z.im*x
      apply mul_left_cancel₀ hne
      rw [mul_add, mul_left_comm _ z.re, mul_left_comm z.norm z.im, ← hy, ← hx,
        Zsqrtd.norm_def]
      ring
  have hT : t * star t = (a:Zsqrtd 2)^e := by
    rw [← Zsqrtd.norm_eq_mul_conj, ht]
    simp
  have hcop : IsCoprime t (star t) := by
    obtain ⟨c,hc⟩ := hb
    have heq : (b:ℤ) = 2*c+1 := by exact_mod_cast hc
    let v : ℤ := (b^2-1 : ℤ)/8
    have hv : 8*v = (b:ℤ)^2-1 := by
      unfold v
      have h8 : (b:ℤ)^2 % 8 = 1 := by
        rw [sq, Int.mul_emod]
        have hm : (b:ℤ)%8 = 1 ∨ (b:ℤ)%8 = 3 ∨ (b:ℤ)%8 = 5 ∨ (b:ℤ)%8 = 7 := by omega
        rcases hm with h1|h1|h1|h1 <;> rw [h1] <;> decide
      omega
    have hs8 : (t - star t)^2 = 8 := by
      rw [sq]
      ext <;> simp [t]
    refine ⟨v*(t-star t) - star t, -(v*(t-star t)), ?_⟩
    calc
      _ = (v:Zsqrtd 2)*(t-star t)^2 - t*star t := by ring
      _ = 1 := by
        rw [hs8, hT]
        have hx : v*8-(a:ℤ)^e = 1 := by linarith
        exact_mod_cast hx
  have hdivp : z^e ∣ t := by
    have hza : z ∣ (a:Zsqrtd 2) := by
      have h0 : z ∣ (z.norm : Zsqrtd 2) := by rw [Zsqrtd.norm_eq_mul_conj]; exact dvd_mul_right _ _
      rcases hs with h1|h1 <;> simpa [h1] using h0
    obtain ⟨q,hq⟩ := hdiv
    have hz : IsCoprime z (star t) := by
      have h' : IsCoprime (z*q) (star t) := by rw [← hq]; exact hcop
      exact h'.of_mul_left_left
    apply hz.pow_left.dvd_of_dvd_mul_right
    rw [hT]
    exact pow_dvd_pow_of_dvd hza e
  obtain ⟨u,hu⟩ := hdivp
  refine ⟨u, ?_, by rw [mul_comm, ← hu]⟩
  have hpow : (z^e).norm = z.norm^e := map_pow Zsqrtd.normMonoidHom z e
  rw [hu, Zsqrtd.norm_mul, hpow] at ht
  have hh' := congrArg Int.natAbs ht
  rw [Int.natAbs_mul, Int.natAbs_pow, hn, Int.natAbs_pow, Int.natAbs_natCast] at hh'
  exact Nat.mul_left_cancel (show 0 < a^e by positivity) (by simpa using hh')

end UpperSquare

theorem OMA.solution : OMA.R_oeis_a088072_R1_H3_R1_H1_R1.H3 := UpperSquare.peel
