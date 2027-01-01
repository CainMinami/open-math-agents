import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1
import Mathlib
-- Credit: @Qwert-ly

/-!
# Local kissing bound for truncated-octahedron contact clusters

Assuming a hypothetical 13-point shell around one centre, normalize the
translated unit-shell vectors and combine a rational degree-9 Legendre
score with a weighted projection estimate. The finite integer interval
certificate bounds each row score below 13, contradicting the positive
Legendre lower bound and proving the local contact bound `H1`.
-/

open Finset OMA.S_truncated_octahedron_clusters_most_contacts
open scoped ComplexConjugate

namespace ShellBound
noncomputable section

private abbrev Vec := Fin 3 → ℝ

private def dot (u v : Vec) : ℝ := u 0*v 0 + u 1*v 1 + u 2*v 2

private lemma dotComm (u v : Vec) : dot u v = dot v u := by
  unfold dot
  ring

private lemma dotNonneg (u : Vec) : 0 ≤ dot u u := by
  unfold dot
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private lemma plus (u v w : Vec) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply]
  ring

private lemma times (a : ℝ) (u v : Vec) : dot (a • u) v = a * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

private lemma plusR (u v w : Vec) : dot u (v + w) = dot u v + dot u w := by
  rw [dotComm, plus, dotComm v u, dotComm w u]

private lemma timesR (a : ℝ) (u v : Vec) : dot u (a • v) = a * dot u v := by
  rw [dotComm, times, dotComm v u]

private lemma disk (u v : Vec) (hu : dot u u = 1) :
    dot u v * dot u v ≤ dot v v := by
  have h := dotNonneg (v + (-dot u v) • u)
  simp only [plus, times, plusR, timesR, hu] at h
  rw [dotComm v u] at h
  linarith only [h]

-- Scores are in units of 1 / (256 * 9! * 10^6).
private def score (t : ℝ) : ℝ :=
  256 * (-497372400 + 41861899170*t - 800955721440*t^2 - 3393007266600*t^3 + 3151813064400*t^4 + 18757665063900*t^5 - 26040379365000*t^7 + 12296845811250*t^9)

private lemma diagonal : score 1 = 11059706 * 92897280 := by norm_num [score]

-- Real parts of horizontal complex powers.
private def wave (w : ℂ) (i : ℕ) : ℝ := (w^i).re

private lemma waveStep (w : ℂ) (i : ℕ) :
    2*w.re*wave w (i+1) = wave w (i+2) + Complex.normSq w * wave w i := by
  unfold wave
  rw [pow_succ w (i+1), pow_succ w i]
  simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma baseWave (w : ℂ) : wave w 0 = 1 := by simp [wave]

private lemma expand0 (w : ℂ) (H : ℝ) (_e : Complex.normSq w = H) :
    256*w.re^0 = 256*wave w 0 := by
  simp [wave]

private lemma expand1 (w : ℂ) (H : ℝ) (_e : Complex.normSq w = H) :
    256*w.re^1 = 256*wave w 1 := by
  simp [wave]

private lemma expand2 (w : ℂ) (H : ℝ) (e : Complex.normSq w = H) :
    256*w.re^2 = 128*H*wave w 0 + 128*wave w 2 := by
  have h1 := waveStep w 0
  simp only [e, Nat.reduceAdd] at h1
  linear_combination w.re * expand1 w H e +
    128 * h1

private lemma expand3 (w : ℂ) (H : ℝ) (e : Complex.normSq w = H) :
    256*w.re^3 = 192*H*wave w 1 + 64*wave w 3 := by
  have h0 : w.re * wave w 0 = wave w 1 := by simp [wave]
  have h2 := waveStep w 1
  simp only [e, Nat.reduceAdd] at h2
  linear_combination w.re * expand2 w H e +
    128*H * h0 +
    64 * h2

private lemma expand4 (w : ℂ) (H : ℝ) (e : Complex.normSq w = H) :
    256*w.re^4 = 96*H^2*wave w 0 + 128*H*wave w 2 + 32*wave w 4 := by
  have h1 := waveStep w 0
  simp only [e, Nat.reduceAdd] at h1
  have h3 := waveStep w 2
  simp only [e, Nat.reduceAdd] at h3
  linear_combination w.re * expand3 w H e +
    96*H * h1 +
    32 * h3

private lemma expand5 (w : ℂ) (H : ℝ) (e : Complex.normSq w = H) :
    256*w.re^5 = 160*H^2*wave w 1 + 80*H*wave w 3 + 16*wave w 5 := by
  have h0 : w.re * wave w 0 = wave w 1 := by simp [wave]
  have h2 := waveStep w 1
  simp only [e, Nat.reduceAdd] at h2
  have h4 := waveStep w 3
  simp only [e, Nat.reduceAdd] at h4
  linear_combination w.re * expand4 w H e +
    96*H^2 * h0 +
    64*H * h2 +
    16 * h4

private lemma expand6 (w : ℂ) (H : ℝ) (e : Complex.normSq w = H) :
    256*w.re^6 = 80*H^3*wave w 0 + 120*H^2*wave w 2 + 48*H*wave w 4 + 8*wave w 6 := by
  have h1 := waveStep w 0
  simp only [e, Nat.reduceAdd] at h1
  have h3 := waveStep w 2
  simp only [e, Nat.reduceAdd] at h3
  have h5 := waveStep w 4
  simp only [e, Nat.reduceAdd] at h5
  linear_combination w.re * expand5 w H e +
    80*H^2 * h1 +
    40*H * h3 +
    8 * h5

private lemma expand7 (w : ℂ) (H : ℝ) (e : Complex.normSq w = H) :
    256*w.re^7 = 140*H^3*wave w 1 + 84*H^2*wave w 3 + 28*H*wave w 5 + 4*wave w 7 := by
  have h0 : w.re * wave w 0 = wave w 1 := by simp [wave]
  have h2 := waveStep w 1
  simp only [e, Nat.reduceAdd] at h2
  have h4 := waveStep w 3
  simp only [e, Nat.reduceAdd] at h4
  have h6 := waveStep w 5
  simp only [e, Nat.reduceAdd] at h6
  linear_combination w.re * expand6 w H e +
    80*H^3 * h0 +
    60*H^2 * h2 +
    24*H * h4 +
    4 * h6

private lemma expand8 (w : ℂ) (H : ℝ) (e : Complex.normSq w = H) :
    256*w.re^8 = 70*H^4*wave w 0 + 112*H^3*wave w 2 + 56*H^2*wave w 4 + 16*H*wave w 6 + 2*wave w 8 := by
  have h1 := waveStep w 0
  simp only [e, Nat.reduceAdd] at h1
  have h3 := waveStep w 2
  simp only [e, Nat.reduceAdd] at h3
  have h5 := waveStep w 4
  simp only [e, Nat.reduceAdd] at h5
  have h7 := waveStep w 6
  simp only [e, Nat.reduceAdd] at h7
  linear_combination w.re * expand7 w H e +
    70*H^3 * h1 +
    42*H^2 * h3 +
    14*H * h5 +
    2 * h7

private lemma expand9 (w : ℂ) (H : ℝ) (e : Complex.normSq w = H) :
    256*w.re^9 = 126*H^4*wave w 1 + 84*H^3*wave w 3 + 36*H^2*wave w 5 + 9*H*wave w 7 + 1*wave w 9 := by
  have h0 : w.re * wave w 0 = wave w 1 := by simp [wave]
  have h2 := waveStep w 1
  simp only [e, Nat.reduceAdd] at h2
  have h4 := waveStep w 3
  simp only [e, Nat.reduceAdd] at h4
  have h6 := waveStep w 5
  simp only [e, Nat.reduceAdd] at h6
  have h8 := waveStep w 7
  simp only [e, Nat.reduceAdd] at h8
  linear_combination w.re * expand8 w H e +
    70*H^4 * h0 +
    56*H^3 * h2 +
    28*H^2 * h4 +
    8*H * h6 +
    1 * h8

private def b0 (t : ℝ) : ℝ := -497372400 + 41861899170*t - 800955721440*t^2 - 3393007266600*t^3 + 3151813064400*t^4 + 18757665063900*t^5 - 26040379365000*t^7 + 12296845811250*t^9
private def b1 (t : ℝ) : ℝ := 41861899170 - 1601911442880*t - 10179021799800*t^2 + 12607252257600*t^3 + 93788325319500*t^4 - 182282655555000*t^6 + 110671612301250*t^8
private def b2 (t : ℝ) : ℝ := -800955721440 - 10179021799800*t + 18910878386400*t^2 + 187576650639000*t^3 - 546847966665000*t^5 + 442686449205000*t^7
private def b3 (t : ℝ) : ℝ := -3393007266600 + 12607252257600*t + 187576650639000*t^2 - 911413277775000*t^4 + 1032935048145000*t^6
private def b4 (t : ℝ) : ℝ := 3151813064400 + 93788325319500*t - 911413277775000*t^3 + 1549402572217500*t^5
private def b5 (t : ℝ) : ℝ := 18757665063900 - 546847966665000*t^2 + 1549402572217500*t^4
private def b6 (t : ℝ) : ℝ := -182282655555000*t + 1032935048145000*t^3
private def b7 (t : ℝ) : ℝ := -26040379365000 + 442686449205000*t^2
private def b8 (t : ℝ) : ℝ := 110671612301250*t
private def b9 (_t : ℝ) : ℝ := 12296845811250

private lemma taylor (t z : ℝ) :
    score (t+z) =
    b0 t * (256*z^0) +
    b1 t * (256*z^1) +
    b2 t * (256*z^2) +
    b3 t * (256*z^3) +
    b4 t * (256*z^4) +
    b5 t * (256*z^5) +
    b6 t * (256*z^6) +
    b7 t * (256*z^7) +
    b8 t * (256*z^8) +
    b9 t * (256*z^9) := by
  unfold score b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  ring

private def mode0 (t H : ℝ) : ℝ :=
    256*b0 t +
    128*H*b2 t +
    96*H^2*b4 t +
    80*H^3*b6 t +
    70*H^4*b8 t

private def mode1 (t H : ℝ) : ℝ :=
    256*b1 t +
    192*H*b3 t +
    160*H^2*b5 t +
    140*H^3*b7 t +
    126*H^4*b9 t

private def mode2 (t H : ℝ) : ℝ :=
    128*b2 t +
    128*H*b4 t +
    120*H^2*b6 t +
    112*H^3*b8 t

private def mode3 (t H : ℝ) : ℝ :=
    64*b3 t +
    80*H*b5 t +
    84*H^2*b7 t +
    84*H^3*b9 t

private def mode4 (t H : ℝ) : ℝ :=
    32*b4 t +
    48*H*b6 t +
    56*H^2*b8 t

private def mode5 (t H : ℝ) : ℝ :=
    16*b5 t +
    28*H*b7 t +
    36*H^2*b9 t

private def mode6 (t H : ℝ) : ℝ :=
    8*b6 t +
    16*H*b8 t

private def mode7 (t H : ℝ) : ℝ :=
    4*b7 t +
    9*H*b9 t

private def mode8 (t _H : ℝ) : ℝ :=
    2*b8 t

private def mode9 (t _H : ℝ) : ℝ :=
    1*b9 t

private lemma decompose (w : ℂ) (t H : ℝ) (e : Complex.normSq w = H) :
    score (t+w.re) =
    mode0 t H * wave w 0 +
    mode1 t H * wave w 1 +
    mode2 t H * wave w 2 +
    mode3 t H * wave w 3 +
    mode4 t H * wave w 4 +
    mode5 t H * wave w 5 +
    mode6 t H * wave w 6 +
    mode7 t H * wave w 7 +
    mode8 t H * wave w 8 +
    mode9 t H * wave w 9 := by
  rw [taylor,
    expand0 w H e,
    expand1 w H e,
    expand2 w H e,
    expand3 w H e,
    expand4 w H e,
    expand5 w H e,
    expand6 w H e,
    expand7 w H e,
    expand8 w H e,
    expand9 w H e]
  unfold mode0 mode1 mode2 mode3 mode4 mode5 mode6 mode7 mode8 mode9
  ring

-- The Legendre addition formula, collected by horizontal frequency.
-- Each column is a positive multiple of an outer product.

private def a10 (t : ℝ) : ℝ := t
private def a20 (t : ℝ) : ℝ := 3*t^2 - 1
private def a30 (t : ℝ) : ℝ := 5*t^3 - 3*t
private def a40 (t : ℝ) : ℝ := 35*t^4 - 30*t^2 + 3
private def a50 (t : ℝ) : ℝ := 63*t^5 - 70*t^3 + 15*t
private def a90 (t : ℝ) : ℝ := 12155*t^9 - 25740*t^7 + 18018*t^5 - 4620*t^3 + 315*t

private def gram0 (x y : ℝ) : ℝ :=
    183965598351360 * (a10 x * a10 y) +
    81092195573760 * (a20 x * a20 y) +
    47849693552640 * (a30 x * a30 y) +
    2881657658880 * (a40 x * a40 y) +
    268901337600 * (a50 x * a50 y) +
    2023339500 * (a90 x * a90 y)

private lemma factor0 (x y : ℝ) :
    mode0 (x*y) ((1-x^2)*(1-y^2)) = 1000000 * 92897280 + gram0 x y := by
  unfold mode0 gram0 a10 a20 a30 a40 a50 a90 b0 b2 b4 b6 b8
  ring

private def a11 (_t : ℝ) : ℝ := 1
private def a21 (t : ℝ) : ℝ := t
private def a31 (t : ℝ) : ℝ := 5*t^2 - 1
private def a41 (t : ℝ) : ℝ := 7*t^3 - 3*t
private def a51 (t : ℝ) : ℝ := 21*t^4 - 14*t^2 + 1
private def a91 (t : ℝ) : ℝ := 2431*t^8 - 4004*t^6 + 2002*t^4 - 308*t^2 + 7

private def gram1 (x y : ℝ) : ℝ :=
    183965598351360 * (a11 x * a11 y) +
    973106346885120 * (a21 x * a21 y) +
    71774540328960 * (a31 x * a31 y) +
    115266306355200 * (a41 x * a41 y) +
    4033520064000 * (a51 x * a51 y) +
    91050277500 * (a91 x * a91 y)

private lemma factor1 (x y : ℝ) :
    mode1 (x*y) ((1-x^2)*(1-y^2)) = gram1 x y := by
  unfold mode1 gram1 a11 a21 a31 a41 a51 a91 b1 b3 b5 b7 b9
  ring

private def a22 (_t : ℝ) : ℝ := 1
private def a32 (t : ℝ) : ℝ := t
private def a42 (t : ℝ) : ℝ := 7*t^2 - 1
private def a52 (t : ℝ) : ℝ := 3*t^3 - t
private def a92 (t : ℝ) : ℝ := 221*t^7 - 273*t^5 + 91*t^3 - 7*t

private def gram2 (x y : ℝ) : ℝ :=
    243276586721280 * (a22 x * a22 y) +
    717745403289600 * (a32 x * a32 y) +
    57633153177600 * (a42 x * a42 y) +
    112938561792000 * (a52 x * a52 y) +
    8012424420000 * (a92 x * a92 y)

private lemma factor2 (x y : ℝ) :
    mode2 (x*y) ((1-x^2)*(1-y^2)) = gram2 x y := by
  unfold mode2 gram2 a22 a32 a42 a52 a92 b2 b4 b6 b8
  ring

private def a33 (_t : ℝ) : ℝ := 1
private def a43 (t : ℝ) : ℝ := t
private def a53 (t : ℝ) : ℝ := 9*t^2 - 1
private def a93 (t : ℝ) : ℝ := 221*t^6 - 195*t^4 + 39*t^2 - 1

private def gram3 (x y : ℝ) : ℝ :=
    119624233881600 * (a33 x * a33 y) +
    806864144486400 * (a43 x * a43 y) +
    4705773408000 * (a53 x * a53 y) +
    4673914245000 * (a93 x * a93 y)

private lemma factor3 (x y : ℝ) :
    mode3 (x*y) ((1-x^2)*(1-y^2)) = gram3 x y := by
  unfold mode3 gram3 a33 a43 a53 a93 b3 b5 b7 b9
  ring

private def a44 (_t : ℝ) : ℝ := 1
private def a54 (t : ℝ) : ℝ := t
private def a94 (t : ℝ) : ℝ := 17*t^5 - 10*t^3 + t

private def gram4 (x y : ℝ) : ℝ :=
    100858018060800 * (a44 x * a44 y) +
    84703921344000 * (a54 x * a54 y) +
    364565311110000 * (a94 x * a94 y)

private lemma factor4 (x y : ℝ) :
    mode4 (x*y) ((1-x^2)*(1-y^2)) = gram4 x y := by
  unfold mode4 gram4 a44 a54 a94 b4 b6 b8
  ring

private def a55 (_t : ℝ) : ℝ := 1
private def a95 (t : ℝ) : ℝ := 85*t^4 - 30*t^2 + 1

private def gram5 (x y : ℝ) : ℝ :=
    8470392134400 * (a55 x * a55 y) +
    5208075873000 * (a95 x * a95 y)

private lemma factor5 (x y : ℝ) :
    mode5 (x*y) ((1-x^2)*(1-y^2)) = gram5 x y := by
  unfold mode5 gram5 a55 a95 b5 b7 b9
  ring

private def a96 (t : ℝ) : ℝ := 17*t^3 - 3*t

private def gram6 (x y : ℝ) : ℝ :=
    34720505820000 * (a96 x * a96 y)

private lemma factor6 (x y : ℝ) :
    mode6 (x*y) ((1-x^2)*(1-y^2)) = gram6 x y := by
  unfold mode6 gram6 a96 b6 b8
  ring

private def a97 (t : ℝ) : ℝ := 17*t^2 - 1

private def gram7 (x y : ℝ) : ℝ :=
    6510094841250 * (a97 x * a97 y)

private lemma factor7 (x y : ℝ) :
    mode7 (x*y) ((1-x^2)*(1-y^2)) = gram7 x y := by
  unfold mode7 gram7 a97 b7 b9
  ring

private def a98 (t : ℝ) : ℝ := t

private def gram8 (x y : ℝ) : ℝ :=
    221343224602500 * (a98 x * a98 y)

private lemma factor8 (x y : ℝ) :
    mode8 (x*y) ((1-x^2)*(1-y^2)) = gram8 x y := by
  unfold mode8 gram8 a98 b8
  ring

private def a99 (_t : ℝ) : ℝ := 1

private def gram9 (x y : ℝ) : ℝ :=
    12296845811250 * (a99 x * a99 y)

private lemma factor9 (x y : ℝ) :
    mode9 (x*y) ((1-x^2)*(1-y^2)) = gram9 x y := by
  unfold mode9 gram9 a99 b9
  ring

private def hor (u : Vec) : ℂ := ⟨u 0, u 1⟩

private lemma horizontal (u : Vec) (hu : dot u u = 1) :
    Complex.normSq (hor u) = 1 - u 2 ^ 2 := by
  rw [Complex.normSq_apply]
  change u 0*u 0 + u 1*u 1 = _
  unfold dot at hu
  linarith only [hu]

private def modeTerm (h : ℕ) (G : ℝ → ℝ → ℝ) (u v : Vec) : ℝ :=
  G (u 2) (v 2) * wave (hor u * conj (hor v)) h

private lemma addition (u v : Vec) (hu : dot u u = 1) (hv : dot v v = 1) :
    score (dot u v) = 1000000 * 92897280 +
    modeTerm 0 gram0 u v +
    modeTerm 1 gram1 u v +
    modeTerm 2 gram2 u v +
    modeTerm 3 gram3 u v +
    modeTerm 4 gram4 u v +
    modeTerm 5 gram5 u v +
    modeTerm 6 gram6 u v +
    modeTerm 7 gram7 u v +
    modeTerm 8 gram8 u v +
    modeTerm 9 gram9 u v := by
  have d : dot u v = u 2*v 2 + (hor u * conj (hor v)).re := by
    simp only [dot, Complex.mul_re, Complex.conj_re, Complex.conj_im, hor]
    ring
  have e : Complex.normSq (hor u * conj (hor v)) = (1-u 2^2)*(1-v 2^2) := by
    rw [Complex.normSq_mul, Complex.normSq_conj, horizontal u hu, horizontal v hv]
  rw [d, decompose _ _ _ e, factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
  unfold modeTerm
  simp only [baseWave, mul_one, add_assoc]

variable {α : Type} (I : Finset α) (u : α → Vec)

private lemma squares (a : α → ℝ) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, a i * a j := by
  simp only [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

private lemma rankOne (h : ℕ) (a : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, c * (a (u i 2) * a (u j 2)) *
      wave (hor (u i) * conj (hor (u j))) h := by
  let f (i : α) := a (u i 2) * (hor (u i) ^ h).re
  let g (i : α) := a (u i 2) * (hor (u i) ^ h).im
  have e (i j : α) : c * (a (u i 2) * a (u j 2)) *
      wave (hor (u i) * conj (hor (u j))) h = c * (f i * f j + g i * g j) := by
    simp only [wave, f, g, mul_pow, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [e, ← mul_sum]
  simp only [sum_add_distrib]
  exact mul_nonneg hc (add_nonneg (squares I f) (squares I g))

private lemma psd0 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 0 gram0 (u i) (u j) := by
  simp only [modeTerm, gram0, add_mul, sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (rankOne I u 0 a10 183965598351360 (by norm_num))
    (rankOne I u 0 a20 81092195573760 (by norm_num)))
    (rankOne I u 0 a30 47849693552640 (by norm_num)))
    (rankOne I u 0 a40 2881657658880 (by norm_num)))
    (rankOne I u 0 a50 268901337600 (by norm_num)))
    (rankOne I u 0 a90 2023339500 (by norm_num)))

private lemma psd1 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 1 gram1 (u i) (u j) := by
  simp only [modeTerm, gram1, add_mul, sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (rankOne I u 1 a11 183965598351360 (by norm_num))
    (rankOne I u 1 a21 973106346885120 (by norm_num)))
    (rankOne I u 1 a31 71774540328960 (by norm_num)))
    (rankOne I u 1 a41 115266306355200 (by norm_num)))
    (rankOne I u 1 a51 4033520064000 (by norm_num)))
    (rankOne I u 1 a91 91050277500 (by norm_num)))

private lemma psd2 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 2 gram2 (u i) (u j) := by
  simp only [modeTerm, gram2, add_mul, sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (rankOne I u 2 a22 243276586721280 (by norm_num))
    (rankOne I u 2 a32 717745403289600 (by norm_num)))
    (rankOne I u 2 a42 57633153177600 (by norm_num)))
    (rankOne I u 2 a52 112938561792000 (by norm_num)))
    (rankOne I u 2 a92 8012424420000 (by norm_num)))

private lemma psd3 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 3 gram3 (u i) (u j) := by
  simp only [modeTerm, gram3, add_mul, sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (rankOne I u 3 a33 119624233881600 (by norm_num))
    (rankOne I u 3 a43 806864144486400 (by norm_num)))
    (rankOne I u 3 a53 4705773408000 (by norm_num)))
    (rankOne I u 3 a93 4673914245000 (by norm_num)))

private lemma psd4 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 4 gram4 (u i) (u j) := by
  simp only [modeTerm, gram4, add_mul, sum_add_distrib]
  exact (add_nonneg (add_nonneg (rankOne I u 4 a44 100858018060800 (by norm_num))
    (rankOne I u 4 a54 84703921344000 (by norm_num)))
    (rankOne I u 4 a94 364565311110000 (by norm_num)))

private lemma psd5 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 5 gram5 (u i) (u j) := by
  simp only [modeTerm, gram5, add_mul, sum_add_distrib]
  exact (add_nonneg (rankOne I u 5 a55 8470392134400 (by norm_num))
    (rankOne I u 5 a95 5208075873000 (by norm_num)))

private lemma psd6 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 6 gram6 (u i) (u j) := by
  simp only [modeTerm, gram6]
  exact (rankOne I u 6 a96 34720505820000 (by norm_num))

private lemma psd7 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 7 gram7 (u i) (u j) := by
  simp only [modeTerm, gram7]
  exact (rankOne I u 7 a97 6510094841250 (by norm_num))

private lemma psd8 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 8 gram8 (u i) (u j) := by
  simp only [modeTerm, gram8]
  exact (rankOne I u 8 a98 221343224602500 (by norm_num))

private lemma psd9 :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, modeTerm 9 gram9 (u i) (u j) := by
  simp only [modeTerm, gram9]
  exact (rankOne I u 9 a99 12296845811250 (by norm_num))

private lemma lower (hu : ∀ i ∈ I, dot (u i) (u i) = 1) (hc : I.card = 13) :
    169 * (1000000 * 92897280 : ℝ) ≤ ∑ i ∈ I, ∑ j ∈ I, score (dot (u i) (u j)) := by
  have eq : (∑ i ∈ I, ∑ j ∈ I, score (dot (u i) (u j))) =
      ∑ i ∈ I, ∑ j ∈ I, (1000000 * 92897280 +
        modeTerm 0 gram0 (u i) (u j) +
        modeTerm 1 gram1 (u i) (u j) +
        modeTerm 2 gram2 (u i) (u j) +
        modeTerm 3 gram3 (u i) (u j) +
        modeTerm 4 gram4 (u i) (u j) +
        modeTerm 5 gram5 (u i) (u j) +
        modeTerm 6 gram6 (u i) (u j) +
        modeTerm 7 gram7 (u i) (u j) +
        modeTerm 8 gram8 (u i) (u j) +
        modeTerm 9 gram9 (u i) (u j)) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => addition _ _ (hu i hi) (hu j hj)
  rw [eq]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hc]
  push_cast
  linarith only [psd0 I u, psd1 I u, psd2 I u, psd3 I u, psd4 I u, psd5 I u, psd6 I u, psd7 I u, psd8 I u, psd9 I u]

-- A closed interval certificate. The horizontal variable here is
-- x = -100000 times the original inner product.
private def value (x : ℝ) : ℝ := score (-x/100000)

private def inside (l r : ℤ) (x : ℝ) : Prop := (l : ℝ) ≤ x ∧ x ≤ (r : ℝ)

private lemma halves {l r : ℤ} {x : ℝ} (m : ℤ) (h : inside l r x) :
    inside l m x ∨ inside m r x := by
  rcases le_total x (m : ℝ) with e | e
  · exact Or.inl ⟨h.1,e⟩
  · exact Or.inr ⟨e,h.2⟩

-- Taylor coefficients at the right endpoint, in powers of r - x,
-- after clearing the common denominator 100000^9.

private def q0 (r : ℤ) : ℤ :=
  -127327334400000000000000000000000000000000000000000000000 - 107166461875200000000000000000000000000000000000000000*r - 20504466468864000000000000000000000000000000000000*r^2 + 868609860249600000000000000000000000000000000*r^3 + 8068641444864000000000000000000000000000*r^4 - 480196225635840000000000000000000000*r^5 + 66663371174400000000000000*r^7 - 3147992527680000*r^9

private def q1 (r : ℤ) : ℤ :=
  107166461875200000000000000000000000000000000000000000 + 41008932937728000000000000000000000000000000000000*r - 2605829580748800000000000000000000000000000000*r^2 - 32274565779456000000000000000000000000000*r^3 + 2400981128179200000000000000000000000*r^4 - 466643598220800000000000000*r^6 + 28331932749120000*r^8

private def q2 (r : ℤ) : ℤ :=
  -20504466468864000000000000000000000000000000000000 + 2605829580748800000000000000000000000000000000*r + 48411848669184000000000000000000000000000*r^2 - 4801962256358400000000000000000000000*r^3 + 1399930794662400000000000000*r^5 - 113327730996480000*r^7

private def q3 (r : ℤ) : ℤ :=
  -868609860249600000000000000000000000000000000 - 32274565779456000000000000000000000000000*r + 4801962256358400000000000000000000000*r^2 - 2333217991104000000000000000*r^4 + 264431372325120000*r^6

private def q4 (r : ℤ) : ℤ :=
  8068641444864000000000000000000000000000 - 2400981128179200000000000000000000000*r + 2333217991104000000000000000*r^3 - 396647058487680000*r^5

private def q5 (r : ℤ) : ℤ :=
  480196225635840000000000000000000000 - 1399930794662400000000000000*r^2 + 396647058487680000*r^4

private def q6 (r : ℤ) : ℤ :=
  466643598220800000000000000*r - 264431372325120000*r^3

private def q7 (r : ℤ) : ℤ :=
  -66663371174400000000000000 + 113327730996480000*r^2

private def q8 (r : ℤ) : ℤ :=
  -28331932749120000*r

private def q9 (_r : ℤ) : ℤ :=
  3147992527680000

private def upper (l r : ℤ) : ℤ :=
    q0 r + (r-l)*max 0 (
    q1 r + (r-l)*max 0 (
    q2 r + (r-l)*max 0 (
    q3 r + (r-l)*max 0 (
    q4 r + (r-l)*max 0 (
    q5 r + (r-l)*max 0 (
    q6 r + (r-l)*max 0 (
    q7 r + (r-l)*max 0 (
    q8 r + (r-l)*max 0 (
    q9 r)))))))))

private lemma shifted (d : ℝ) (r : ℤ) :
    value ((r:ℝ)-d) * 100000^9 =
    (q0 r : ℝ) + d* (
    (q1 r : ℝ) + d* (
    (q2 r : ℝ) + d* (
    (q3 r : ℝ) + d* (
    (q4 r : ℝ) + d* (
    (q5 r : ℝ) + d* (
    (q6 r : ℝ) + d* (
    (q7 r : ℝ) + d* (
    (q8 r : ℝ) + d* (
    (q9 r : ℝ)))))))))) := by
  unfold value score q0 q1 q2 q3 q4 q5 q6 q7 q8 q9
  push_cast
  ring

private lemma horner {x : ℝ} {l r : ℤ} (hx : inside l r x)
    (a : ℤ) {y : ℝ} {b : ℤ} (h : y ≤ (b : ℝ)) :
    (a : ℝ) + ((r : ℝ) - x)*y ≤ ((a + (r-l)*max 0 b : ℤ) : ℝ) := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_sub]
  have hb : (b : ℝ) ≤ ((max 0 b : ℤ) : ℝ) := Int.cast_le.mpr (le_max_right _ _)
  have hz : (0 : ℝ) ≤ ((max 0 b : ℤ) : ℝ) := by
    rw [← Int.cast_zero (R := ℝ)]
    exact Int.cast_le.mpr (le_max_left _ _)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (h.trans hb) (sub_nonneg.mpr hx.2)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hx.1 _) hz))

private lemma intervalBound {x : ℝ} {l r : ℤ} (hx : inside l r x) :
    value x * 100000^9 ≤ (upper l r : ℝ) := by
  have h := shifted ((r:ℝ)-x) r
  rw [sub_sub_cancel] at h
  rw [h]
  unfold upper
  refine horner hx (q0 r) ?_
  refine horner hx (q1 r) ?_
  refine horner hx (q2 r) ?_
  refine horner hx (q3 r) ?_
  refine horner hx (q4 r) ?_
  refine horner hx (q5 r) ?_
  refine horner hx (q6 r) ?_
  refine horner hx (q7 r) ?_
  refine horner hx (q8 r) ?_
  exact le_rfl

private def box1 (k : ℤ) (a p : ℤ) : Prop :=
  ∀ (x : ℝ), inside a p x →
    value x ≤ (k : ℝ) * 92897280

private lemma pay1 (k : ℤ) (a p : ℤ)
    (h : upper a p ≤ k * 92897280 * 100000^9) :
    box1 k a p := by
  intro x hx
  have ht : (upper a p : ℝ) ≤
      (k : ℝ) * 92897280 * 100000^9 := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 100000^9 by norm_num)
  linarith only [ht, intervalBound hx]

private lemma cut1_0 (k : ℤ) (a p t : ℤ)
    (left : box1 k a t) (right : box1 k t p) :
    box1 k a p := by
  intro x hx
  rcases halves t hx with e | e
  · exact left x e
  · exact right x e

private def feasible2 (x y : ℝ) : Prop :=
  ∀ (a b : ℝ), 70800 ≤ a → a ≤ x → 70800 ≤ b → b ≤ y →
    20000*(3*(a^2+b^2)-(a+b)^2) ≤ 10005*3*100000^2

private def box2 (a p b q : ℤ) : Prop :=
  ∀ (x y : ℝ), inside a p x → inside b q y → y ≤ x → feasible2 x y →
    value x + value y ≤ 1938000 * 92897280

private lemma pay2 (a p b q : ℤ)
    (h : upper a p + upper b q ≤ 1938000 * 92897280 * 100000^9) :
    box2 a p b q := by
  intro x y hx hy _ _
  have ht : (upper a p : ℝ) + (upper b q : ℝ) ≤
      1938000 * 92897280 * 100000^9 := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 100000^9 by norm_num)
  linarith only [ht, intervalBound hx, intervalBound hy]

private lemma discard2 (a p b q : ℤ)
    (h : 70800 ≤ a ∧ 70800 ≤ b ∧
      ¬ (20000*(3*(a^2+b^2)-(a+b)^2) ≤ 10005*3*100000^2)) : box2 a p b q := by
  intro x y hx hy _ hf
  obtain ⟨la,lb, hn⟩ := h
  apply False.elim
  apply hn
  have e := hf (a : ℝ) (b : ℝ) (by exact_mod_cast la) hx.1 (by exact_mod_cast lb) hy.1
  exact_mod_cast e

private lemma order2_1 (a p b q : ℤ) (h : p < b) :
    box2 a p b q := by
  intro x y hx hy o1 _
  have he : (p : ℝ) < (b : ℝ) := by exact_mod_cast h
  exact (he.not_ge (hy.1.trans (o1.trans hx.2))).elim

private lemma cut2_0 (a p b q t : ℤ)
    (left : box2 a t b q) (right : box2 t p b q) :
    box2 a p b q := by
  intro x y hx hy
  rcases halves t hx with e | e
  · exact left x y e hy
  · exact right x y e hy

private lemma cut2_1 (a p b q t : ℤ)
    (left : box2 a p b t) (right : box2 a p t q) :
    box2 a p b q := by
  intro x y hx hy
  rcases halves t hy with e | e
  · exact left x y hx e
  · exact right x y hx e

private def feasible3 (x y z : ℝ) : Prop :=
  ∀ (a b c : ℝ), 70800 ≤ a → a ≤ x → 70800 ≤ b → b ≤ y → 70800 ≤ c → c ≤ z →
    20000*(4*(a^2+b^2+c^2)-(a+b+c)^2) ≤ 10005*4*100000^2

private def box3 (a p b q c r : ℤ) : Prop :=
  ∀ (x y z : ℝ), inside a p x → inside b q y → inside c r z → y ≤ x → z ≤ y → feasible3 x y z →
    value x + value y + value z ≤ 1938000 * 92897280

private lemma pay3 (a p b q c r : ℤ)
    (h : upper a p + upper b q + upper c r ≤ 1938000 * 92897280 * 100000^9) :
    box3 a p b q c r := by
  intro x y z hx hy hz _ _ _
  have ht : (upper a p : ℝ) + (upper b q : ℝ) + (upper c r : ℝ) ≤
      1938000 * 92897280 * 100000^9 := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 100000^9 by norm_num)
  linarith only [ht, intervalBound hx, intervalBound hy, intervalBound hz]

private lemma discard3 (a p b q c r : ℤ)
    (h : 70800 ≤ a ∧ 70800 ≤ b ∧ 70800 ≤ c ∧
      ¬ (20000*(4*(a^2+b^2+c^2)-(a+b+c)^2) ≤ 10005*4*100000^2)) : box3 a p b q c r := by
  intro x y z hx hy hz _ _ hf
  obtain ⟨la,lb,lc, hn⟩ := h
  apply False.elim
  apply hn
  have e := hf (a : ℝ) (b : ℝ) (c : ℝ) (by exact_mod_cast la) hx.1 (by exact_mod_cast lb) hy.1 (by exact_mod_cast lc) hz.1
  exact_mod_cast e

private lemma order3_1 (a p b q c r : ℤ) (h : p < b) :
    box3 a p b q c r := by
  intro x y z hx hy hz o1 o2 _
  have he : (p : ℝ) < (b : ℝ) := by exact_mod_cast h
  exact (he.not_ge (hy.1.trans (o1.trans hx.2))).elim

private lemma order3_2 (a p b q c r : ℤ) (h : q < c) :
    box3 a p b q c r := by
  intro x y z hx hy hz o1 o2 _
  have he : (q : ℝ) < (c : ℝ) := by exact_mod_cast h
  exact (he.not_ge (hz.1.trans (o2.trans hy.2))).elim

private lemma cut3_0 (a p b q c r t : ℤ)
    (left : box3 a t b q c r) (right : box3 t p b q c r) :
    box3 a p b q c r := by
  intro x y z hx hy hz
  rcases halves t hx with e | e
  · exact left x y z e hy hz
  · exact right x y z e hy hz

private lemma cut3_1 (a p b q c r t : ℤ)
    (left : box3 a p b t c r) (right : box3 a p t q c r) :
    box3 a p b q c r := by
  intro x y z hx hy hz
  rcases halves t hy with e | e
  · exact left x y z hx e hz
  · exact right x y z hx e hz

private lemma cut3_2 (a p b q c r t : ℤ)
    (left : box3 a p b q c t) (right : box3 a p b q t r) :
    box3 a p b q c r := by
  intro x y z hx hy hz
  rcases halves t hz with e | e
  · exact left x y z hx hy e
  · exact right x y z hx hy e

private lemma ordinary0 : box1 100 (-4708) 2843 :=
  cut1_0 100 (-4708) 2843 (-933)
    (cut1_0 100 (-4708) (-933) (-2821)
    (pay1 100 (-4708) (-2821) (by decide +kernel))
    (cut1_0 100 (-2821) (-933) (-1877)
    (cut1_0 100 (-2821) (-1877) (-2349)
    (pay1 100 (-2821) (-2349) (by decide +kernel))
    (pay1 100 (-2349) (-1877) (by decide +kernel)))
    (cut1_0 100 (-1877) (-933) (-1405)
    (pay1 100 (-1877) (-1405) (by decide +kernel))
    (pay1 100 (-1405) (-933) (by decide +kernel)))))
    (cut1_0 100 (-933) 2843 955
    (cut1_0 100 (-933) 955 11
    (pay1 100 (-933) 11 (by decide +kernel))
    (pay1 100 11 955 (by decide +kernel)))
    (pay1 100 955 2843 (by decide +kernel)))

private lemma ordinary1 : box1 100 (-50011) 10394 :=
  cut1_0 100 (-50011) 10394 (-19809)
    (cut1_0 100 (-50011) (-19809) (-34910)
    (cut1_0 100 (-50011) (-34910) (-42461)
    (cut1_0 100 (-50011) (-42461) (-46236)
    (pay1 100 (-50011) (-46236) (by decide +kernel))
    (pay1 100 (-46236) (-42461) (by decide +kernel)))
    (pay1 100 (-42461) (-34910) (by decide +kernel)))
    (pay1 100 (-34910) (-19809) (by decide +kernel)))
    (cut1_0 100 (-19809) 10394 (-4708)
    (pay1 100 (-19809) (-4708) (by decide +kernel))
    (cut1_0 100 (-4708) 10394 2843
    (ordinary0)
    (pay1 100 2843 10394 (by decide +kernel))))

private lemma ordinary2 : box1 100 40597 48147 :=
  cut1_0 100 40597 48147 44372
    (cut1_0 100 40597 44372 42484
    (cut1_0 100 40597 42484 41540
    (pay1 100 40597 41540 (by decide +kernel))
    (cut1_0 100 41540 42484 42012
    (pay1 100 41540 42012 (by decide +kernel))
    (pay1 100 42012 42484 (by decide +kernel))))
    (cut1_0 100 42484 44372 43428
    (pay1 100 42484 43428 (by decide +kernel))
    (pay1 100 43428 44372 (by decide +kernel))))
    (cut1_0 100 44372 48147 46259
    (pay1 100 44372 46259 (by decide +kernel))
    (pay1 100 46259 48147 (by decide +kernel)))

private lemma ordinary : box1 100 (-50011) 70800 :=
  cut1_0 100 (-50011) 70800 10394
    (ordinary1)
    (cut1_0 100 10394 70800 40597
    (cut1_0 100 10394 40597 25495
    (pay1 100 10394 25495 (by decide +kernel))
    (pay1 100 25495 40597 (by decide +kernel)))
    (cut1_0 100 40597 70800 55698
    (cut1_0 100 40597 55698 48147
    (ordinary2)
    (pay1 100 48147 55698 (by decide +kernel)))
    (cut1_0 100 55698 70800 63249
    (pay1 100 55698 63249 (by decide +kernel))
    (pay1 100 63249 70800 (by decide +kernel)))))

private lemma singleCap : box1 1938000 70800 100000 :=
  cut1_0 1938000 70800 100000 85400
    (pay1 1938000 70800 85400 (by decide +kernel))
    (cut1_0 1938000 85400 100000 92700
    (pay1 1938000 85400 92700 (by decide +kernel))
    (cut1_0 1938000 92700 100000 96350
    (pay1 1938000 92700 96350 (by decide +kernel))
    (cut1_0 1938000 96350 100000 98175
    (pay1 1938000 96350 98175 (by decide +kernel))
    (cut1_0 1938000 98175 100000 99087
    (pay1 1938000 98175 99087 (by decide +kernel))
    (pay1 1938000 99087 100000 (by decide +kernel))))))

private lemma doubleCap0 : box2 70800 85400 85400 100000 :=
  cut2_0 70800 85400 85400 100000 78100
    (order2_1 70800 78100 85400 100000 (by decide +kernel))
    (cut2_1 78100 85400 85400 100000 92700
    (cut2_0 78100 85400 85400 92700 81750
    (order2_1 78100 81750 85400 92700 (by decide +kernel))
    (cut2_1 81750 85400 85400 92700 89050
    (cut2_0 81750 85400 85400 89050 83575
    (order2_1 81750 83575 85400 89050 (by decide +kernel))
    (cut2_1 83575 85400 85400 89050 87225
    (pay2 83575 85400 85400 87225 (by decide +kernel))
    (order2_1 83575 85400 87225 89050 (by decide +kernel))))
    (order2_1 81750 85400 89050 92700 (by decide +kernel))))
    (order2_1 78100 85400 92700 100000 (by decide +kernel)))

private lemma doubleCap1 : box2 87225 88137 83575 85400 :=
  cut2_1 87225 88137 83575 85400 84487
    (pay2 87225 88137 83575 84487 (by decide +kernel))
    (cut2_0 87225 88137 84487 85400 87681
    (pay2 87225 87681 84487 85400 (by decide +kernel))
    (cut2_1 87681 88137 84487 85400 84943
    (pay2 87681 88137 84487 84943 (by decide +kernel))
    (cut2_0 87681 88137 84943 85400 87909
    (pay2 87681 87909 84943 85400 (by decide +kernel))
    (cut2_1 87909 88137 84943 85400 85171
    (pay2 87909 88137 84943 85171 (by decide +kernel))
    (cut2_0 87909 88137 85171 85400 88023
    (pay2 87909 88023 85171 85400 (by decide +kernel))
    (discard2 88023 88137 85171 85400 (by decide +kernel)))))))

private lemma doubleCap2 : box2 88137 88593 84487 85400 :=
  cut2_1 88137 88593 84487 85400 84943
    (cut2_0 88137 88593 84487 84943 88365
    (pay2 88137 88365 84487 84943 (by decide +kernel))
    (cut2_1 88365 88593 84487 84943 84715
    (pay2 88365 88593 84487 84715 (by decide +kernel))
    (cut2_0 88365 88593 84715 84943 88479
    (pay2 88365 88479 84715 84943 (by decide +kernel))
    (discard2 88479 88593 84715 84943 (by decide +kernel)))))
    (cut2_0 88137 88593 84943 85400 88365
    (cut2_1 88137 88365 84943 85400 85171
    (cut2_0 88137 88365 84943 85171 88251
    (pay2 88137 88251 84943 85171 (by decide +kernel))
    (discard2 88251 88365 84943 85171 (by decide +kernel)))
    (discard2 88137 88365 85171 85400 (by decide +kernel)))
    (discard2 88365 88593 84943 85400 (by decide +kernel)))

private lemma doubleCap3 : box2 88137 89050 84487 85400 :=
  cut2_0 88137 89050 84487 85400 88593
    (doubleCap2)
    (cut2_1 88593 89050 84487 85400 84943
    (cut2_0 88593 89050 84487 84943 88821
    (cut2_1 88593 88821 84487 84943 84715
    (cut2_0 88593 88821 84487 84715 88707
    (cut2_1 88593 88707 84487 84715 84601
    (pay2 88593 88707 84487 84601 (by decide +kernel))
    (discard2 88593 88707 84601 84715 (by decide +kernel)))
    (discard2 88707 88821 84487 84715 (by decide +kernel)))
    (discard2 88593 88821 84715 84943 (by decide +kernel)))
    (discard2 88821 89050 84487 84943 (by decide +kernel)))
    (discard2 88593 89050 84943 85400 (by decide +kernel)))

private lemma doubleCap4 : box2 87225 89050 81750 85400 :=
  cut2_1 87225 89050 81750 85400 83575
    (pay2 87225 89050 81750 83575 (by decide +kernel))
    (cut2_0 87225 89050 83575 85400 88137
    (doubleCap1)
    (cut2_1 88137 89050 83575 85400 84487
    (cut2_0 88137 89050 83575 84487 88593
    (pay2 88137 88593 83575 84487 (by decide +kernel))
    (cut2_1 88593 89050 83575 84487 84031
    (pay2 88593 89050 83575 84031 (by decide +kernel))
    (cut2_0 88593 89050 84031 84487 88821
    (pay2 88593 88821 84031 84487 (by decide +kernel))
    (cut2_1 88821 89050 84031 84487 84259
    (pay2 88821 89050 84031 84259 (by decide +kernel))
    (discard2 88821 89050 84259 84487 (by decide +kernel))))))
    (doubleCap3)))

private lemma doubleCap5 : box2 90875 91787 80837 81750 :=
  cut2_0 90875 91787 80837 81750 91331
    (cut2_1 90875 91331 80837 81750 81293
    (pay2 90875 91331 80837 81293 (by decide +kernel))
    (cut2_0 90875 91331 81293 81750 91103
    (pay2 90875 91103 81293 81750 (by decide +kernel))
    (cut2_1 91103 91331 81293 81750 81521
    (pay2 91103 91331 81293 81521 (by decide +kernel))
    (discard2 91103 91331 81521 81750 (by decide +kernel)))))
    (cut2_1 91331 91787 80837 81750 81293
    (cut2_0 91331 91787 80837 81293 91559
    (cut2_1 91331 91559 80837 81293 81065
    (pay2 91331 91559 80837 81065 (by decide +kernel))
    (discard2 91331 91559 81065 81293 (by decide +kernel)))
    (discard2 91559 91787 80837 81293 (by decide +kernel)))
    (discard2 91331 91787 81293 81750 (by decide +kernel)))

private lemma doubleCap6 : box2 90875 92700 79925 81750 :=
  cut2_0 90875 92700 79925 81750 91787
    (cut2_1 90875 91787 79925 81750 80837
    (pay2 90875 91787 79925 80837 (by decide +kernel))
    (doubleCap5))
    (cut2_1 91787 92700 79925 81750 80837
    (cut2_0 91787 92700 79925 80837 92243
    (cut2_1 91787 92243 79925 80837 80381
    (cut2_0 91787 92243 79925 80381 92015
    (pay2 91787 92015 79925 80381 (by decide +kernel))
    (cut2_1 92015 92243 79925 80381 80153
    (pay2 92015 92243 79925 80153 (by decide +kernel))
    (discard2 92015 92243 80153 80381 (by decide +kernel))))
    (discard2 91787 92243 80381 80837 (by decide +kernel)))
    (discard2 92243 92700 79925 80837 (by decide +kernel)))
    (discard2 91787 92700 80837 81750 (by decide +kernel)))

private lemma doubleCap7 : box2 90875 92700 78100 81750 :=
  cut2_1 90875 92700 78100 81750 79925
    (cut2_0 90875 92700 78100 79925 91787
    (pay2 90875 91787 78100 79925 (by decide +kernel))
    (cut2_1 91787 92700 78100 79925 79012
    (pay2 91787 92700 78100 79012 (by decide +kernel))
    (cut2_0 91787 92700 79012 79925 92243
    (pay2 91787 92243 79012 79925 (by decide +kernel))
    (cut2_1 92243 92700 79012 79925 79468
    (pay2 92243 92700 79012 79468 (by decide +kernel))
    (cut2_0 92243 92700 79468 79925 92471
    (pay2 92243 92471 79468 79925 (by decide +kernel))
    (discard2 92471 92700 79468 79925 (by decide +kernel)))))))
    (doubleCap6)

private lemma doubleCap8 : box2 89506 89962 82662 83575 :=
  cut2_1 89506 89962 82662 83575 83118
    (pay2 89506 89962 82662 83118 (by decide +kernel))
    (cut2_0 89506 89962 83118 83575 89734
    (cut2_1 89506 89734 83118 83575 83346
    (pay2 89506 89734 83118 83346 (by decide +kernel))
    (cut2_0 89506 89734 83346 83575 89620
    (pay2 89506 89620 83346 83575 (by decide +kernel))
    (discard2 89620 89734 83346 83575 (by decide +kernel))))
    (cut2_1 89734 89962 83118 83575 83346
    (cut2_0 89734 89962 83118 83346 89848
    (pay2 89734 89848 83118 83346 (by decide +kernel))
    (discard2 89848 89962 83118 83346 (by decide +kernel)))
    (discard2 89734 89962 83346 83575 (by decide +kernel))))

private lemma doubleCap9 : box2 90418 90875 81750 82662 :=
  cut2_1 90418 90875 81750 82662 82206
    (cut2_0 90418 90875 81750 82206 90646
    (pay2 90418 90646 81750 82206 (by decide +kernel))
    (cut2_1 90646 90875 81750 82206 81978
    (pay2 90646 90875 81750 81978 (by decide +kernel))
    (discard2 90646 90875 81978 82206 (by decide +kernel))))
    (cut2_0 90418 90875 82206 82662 90646
    (cut2_1 90418 90646 82206 82662 82434
    (cut2_0 90418 90646 82206 82434 90532
    (pay2 90418 90532 82206 82434 (by decide +kernel))
    (discard2 90532 90646 82206 82434 (by decide +kernel)))
    (discard2 90418 90646 82434 82662 (by decide +kernel)))
    (discard2 90646 90875 82206 82662 (by decide +kernel)))

private lemma doubleCap10 : box2 89962 90875 81750 83575 :=
  cut2_1 89962 90875 81750 83575 82662
    (cut2_0 89962 90875 81750 82662 90418
    (pay2 89962 90418 81750 82662 (by decide +kernel))
    (doubleCap9))
    (cut2_0 89962 90875 82662 83575 90418
    (cut2_1 89962 90418 82662 83575 83118
    (cut2_0 89962 90418 82662 83118 90190
    (cut2_1 89962 90190 82662 83118 82890
    (pay2 89962 90190 82662 82890 (by decide +kernel))
    (discard2 89962 90190 82890 83118 (by decide +kernel)))
    (discard2 90190 90418 82662 83118 (by decide +kernel)))
    (discard2 89962 90418 83118 83575 (by decide +kernel)))
    (discard2 90418 90875 82662 83575 (by decide +kernel)))

private lemma doubleCap11 : box2 89050 89962 83575 85400 :=
  cut2_1 89050 89962 83575 85400 84487
    (cut2_0 89050 89962 83575 84487 89506
    (cut2_1 89050 89506 83575 84487 84031
    (cut2_0 89050 89506 83575 84031 89278
    (pay2 89050 89278 83575 84031 (by decide +kernel))
    (cut2_1 89278 89506 83575 84031 83803
    (cut2_0 89278 89506 83575 83803 89392
    (pay2 89278 89392 83575 83803 (by decide +kernel))
    (discard2 89392 89506 83575 83803 (by decide +kernel)))
    (discard2 89278 89506 83803 84031 (by decide +kernel))))
    (discard2 89050 89506 84031 84487 (by decide +kernel)))
    (discard2 89506 89962 83575 84487 (by decide +kernel)))
    (discard2 89050 89962 84487 85400 (by decide +kernel))

private lemma doubleCap12 : box2 89050 92700 78100 85400 :=
  cut2_1 89050 92700 78100 85400 81750
    (cut2_0 89050 92700 78100 81750 90875
    (pay2 89050 90875 78100 81750 (by decide +kernel))
    (doubleCap7))
    (cut2_0 89050 92700 81750 85400 90875
    (cut2_1 89050 90875 81750 85400 83575
    (cut2_0 89050 90875 81750 83575 89962
    (cut2_1 89050 89962 81750 83575 82662
    (pay2 89050 89962 81750 82662 (by decide +kernel))
    (cut2_0 89050 89962 82662 83575 89506
    (pay2 89050 89506 82662 83575 (by decide +kernel))
    (doubleCap8)))
    (doubleCap10))
    (cut2_0 89050 90875 83575 85400 89962
    (doubleCap11)
    (discard2 89962 90875 83575 85400 (by decide +kernel))))
    (discard2 90875 92700 81750 85400 (by decide +kernel)))

private lemma doubleCap13 : box2 92700 94525 76275 78100 :=
  cut2_0 92700 94525 76275 78100 93612
    (pay2 92700 93612 76275 78100 (by decide +kernel))
    (cut2_1 93612 94525 76275 78100 77187
    (cut2_0 93612 94525 76275 77187 94068
    (pay2 93612 94068 76275 77187 (by decide +kernel))
    (cut2_1 94068 94525 76275 77187 76731
    (pay2 94068 94525 76275 76731 (by decide +kernel))
    (discard2 94068 94525 76731 77187 (by decide +kernel))))
    (cut2_0 93612 94525 77187 78100 94068
    (cut2_1 93612 94068 77187 78100 77643
    (pay2 93612 94068 77187 77643 (by decide +kernel))
    (discard2 93612 94068 77643 78100 (by decide +kernel)))
    (discard2 94068 94525 77187 78100 (by decide +kernel))))

private lemma doubleCap14 : box2 92700 96350 74450 78100 :=
  cut2_0 92700 96350 74450 78100 94525
    (cut2_1 92700 94525 74450 78100 76275
    (pay2 92700 94525 74450 76275 (by decide +kernel))
    (doubleCap13))
    (cut2_1 94525 96350 74450 78100 76275
    (cut2_0 94525 96350 74450 76275 95437
    (cut2_1 94525 95437 74450 76275 75362
    (pay2 94525 95437 74450 75362 (by decide +kernel))
    (cut2_0 94525 95437 75362 76275 94981
    (pay2 94525 94981 75362 76275 (by decide +kernel))
    (discard2 94981 95437 75362 76275 (by decide +kernel))))
    (discard2 95437 96350 74450 76275 (by decide +kernel)))
    (discard2 94525 96350 76275 78100 (by decide +kernel)))

private lemma doubleCap15 : box2 92700 96350 70800 78100 :=
  cut2_1 92700 96350 70800 78100 74450
    (cut2_0 92700 96350 70800 74450 94525
    (pay2 92700 94525 70800 74450 (by decide +kernel))
    (cut2_1 94525 96350 70800 74450 72625
    (pay2 94525 96350 70800 72625 (by decide +kernel))
    (cut2_0 94525 96350 72625 74450 95437
    (pay2 94525 95437 72625 74450 (by decide +kernel))
    (cut2_1 95437 96350 72625 74450 73537
    (pay2 95437 96350 72625 73537 (by decide +kernel))
    (cut2_0 95437 96350 73537 74450 95893
    (pay2 95437 95893 73537 74450 (by decide +kernel))
    (discard2 95893 96350 73537 74450 (by decide +kernel)))))))
    (doubleCap14)

private lemma doubleCap16 : box2 92700 94525 78100 81750 :=
  cut2_1 92700 94525 78100 81750 79925
    (cut2_0 92700 94525 78100 79925 93612
    (cut2_1 92700 93612 78100 79925 79012
    (cut2_0 92700 93612 78100 79012 93156
    (pay2 92700 93156 78100 79012 (by decide +kernel))
    (cut2_1 93156 93612 78100 79012 78556
    (cut2_0 93156 93612 78100 78556 93384
    (pay2 93156 93384 78100 78556 (by decide +kernel))
    (discard2 93384 93612 78100 78556 (by decide +kernel)))
    (discard2 93156 93612 78556 79012 (by decide +kernel))))
    (discard2 92700 93612 79012 79925 (by decide +kernel)))
    (discard2 93612 94525 78100 79925 (by decide +kernel)))
    (discard2 92700 94525 79925 81750 (by decide +kernel))

private lemma doubleCap17 : box2 92700 100000 70800 85400 :=
  cut2_1 92700 100000 70800 85400 78100
    (cut2_0 92700 100000 70800 78100 96350
    (doubleCap15)
    (cut2_1 96350 100000 70800 78100 74450
    (cut2_0 96350 100000 70800 74450 98175
    (cut2_1 96350 98175 70800 74450 72625
    (cut2_0 96350 98175 70800 72625 97262
    (pay2 96350 97262 70800 72625 (by decide +kernel))
    (discard2 97262 98175 70800 72625 (by decide +kernel)))
    (discard2 96350 98175 72625 74450 (by decide +kernel)))
    (discard2 98175 100000 70800 74450 (by decide +kernel)))
    (discard2 96350 100000 74450 78100 (by decide +kernel))))
    (cut2_0 92700 100000 78100 85400 96350
    (cut2_1 92700 96350 78100 85400 81750
    (cut2_0 92700 96350 78100 81750 94525
    (doubleCap16)
    (discard2 94525 96350 78100 81750 (by decide +kernel)))
    (discard2 92700 96350 81750 85400 (by decide +kernel)))
    (discard2 96350 100000 78100 85400 (by decide +kernel)))

private lemma doubleCap18 : box2 86312 87225 85400 86312 :=
  cut2_0 86312 87225 85400 86312 86768
    (pay2 86312 86768 85400 86312 (by decide +kernel))
    (cut2_1 86768 87225 85400 86312 85856
    (pay2 86768 87225 85400 85856 (by decide +kernel))
    (cut2_0 86768 87225 85856 86312 86996
    (pay2 86768 86996 85856 86312 (by decide +kernel))
    (cut2_1 86996 87225 85856 86312 86084
    (pay2 86996 87225 85856 86084 (by decide +kernel))
    (cut2_0 86996 87225 86084 86312 87110
    (pay2 86996 87110 86084 86312 (by decide +kernel))
    (cut2_1 87110 87225 86084 86312 86198
    (pay2 87110 87225 86084 86198 (by decide +kernel))
    (discard2 87110 87225 86198 86312 (by decide +kernel)))))))

private lemma doubleCap19 : box2 86312 86768 86312 87225 :=
  cut2_1 86312 86768 86312 87225 86768
    (cut2_0 86312 86768 86312 86768 86540
    (pay2 86312 86540 86312 86768 (by decide +kernel))
    (cut2_1 86540 86768 86312 86768 86540
    (pay2 86540 86768 86312 86540 (by decide +kernel))
    (cut2_0 86540 86768 86540 86768 86654
    (pay2 86540 86654 86540 86768 (by decide +kernel))
    (cut2_1 86654 86768 86540 86768 86654
    (pay2 86654 86768 86540 86654 (by decide +kernel))
    (discard2 86654 86768 86654 86768 (by decide +kernel))))))
    (cut2_0 86312 86768 86768 87225 86540
    (order2_1 86312 86540 86768 87225 (by decide +kernel))
    (discard2 86540 86768 86768 87225 (by decide +kernel)))

private lemma doubleCap20 : box2 86312 87225 86312 87225 :=
  cut2_0 86312 87225 86312 87225 86768
    (doubleCap19)
    (cut2_1 86768 87225 86312 87225 86768
    (cut2_0 86768 87225 86312 86768 86996
    (cut2_1 86768 86996 86312 86768 86540
    (cut2_0 86768 86996 86312 86540 86882
    (pay2 86768 86882 86312 86540 (by decide +kernel))
    (cut2_1 86882 86996 86312 86540 86426
    (pay2 86882 86996 86312 86426 (by decide +kernel))
    (discard2 86882 86996 86426 86540 (by decide +kernel))))
    (discard2 86768 86996 86540 86768 (by decide +kernel)))
    (discard2 86996 87225 86312 86768 (by decide +kernel)))
    (discard2 86768 87225 86768 87225 (by decide +kernel)))

private lemma doubleCap21 : box2 85400 87225 85400 89050 :=
  cut2_1 85400 87225 85400 89050 87225
    (cut2_0 85400 87225 85400 87225 86312
    (cut2_1 85400 86312 85400 87225 86312
    (pay2 85400 86312 85400 86312 (by decide +kernel))
    (cut2_0 85400 86312 86312 87225 85856
    (order2_1 85400 85856 86312 87225 (by decide +kernel))
    (cut2_1 85856 86312 86312 87225 86768
    (pay2 85856 86312 86312 86768 (by decide +kernel))
    (order2_1 85856 86312 86768 87225 (by decide +kernel)))))
    (cut2_1 86312 87225 85400 87225 86312
    (doubleCap18)
    (doubleCap20)))
    (cut2_0 85400 87225 87225 89050 86312
    (order2_1 85400 86312 87225 89050 (by decide +kernel))
    (discard2 86312 87225 87225 89050 (by decide +kernel)))

private lemma doubleCap22 : box2 87225 87681 85400 86312 :=
  cut2_1 87225 87681 85400 86312 85856
    (cut2_0 87225 87681 85400 85856 87453
    (pay2 87225 87453 85400 85856 (by decide +kernel))
    (cut2_1 87453 87681 85400 85856 85628
    (pay2 87453 87681 85400 85628 (by decide +kernel))
    (cut2_0 87453 87681 85628 85856 87567
    (pay2 87453 87567 85628 85856 (by decide +kernel))
    (cut2_1 87567 87681 85628 85856 85742
    (pay2 87567 87681 85628 85742 (by decide +kernel))
    (discard2 87567 87681 85742 85856 (by decide +kernel))))))
    (cut2_0 87225 87681 85856 86312 87453
    (cut2_1 87225 87453 85856 86312 86084
    (cut2_0 87225 87453 85856 86084 87339
    (pay2 87225 87339 85856 86084 (by decide +kernel))
    (cut2_1 87339 87453 85856 86084 85970
    (pay2 87339 87453 85856 85970 (by decide +kernel))
    (discard2 87339 87453 85970 86084 (by decide +kernel))))
    (discard2 87225 87453 86084 86312 (by decide +kernel)))
    (discard2 87453 87681 85856 86312 (by decide +kernel)))

private lemma doubleCap23 : box2 87225 88137 85400 86312 :=
  cut2_0 87225 88137 85400 86312 87681
    (doubleCap22)
    (cut2_1 87681 88137 85400 86312 85856
    (cut2_0 87681 88137 85400 85856 87909
    (cut2_1 87681 87909 85400 85856 85628
    (cut2_0 87681 87909 85400 85628 87795
    (pay2 87681 87795 85400 85628 (by decide +kernel))
    (cut2_1 87795 87909 85400 85628 85514
    (pay2 87795 87909 85400 85514 (by decide +kernel))
    (discard2 87795 87909 85514 85628 (by decide +kernel))))
    (discard2 87681 87909 85628 85856 (by decide +kernel)))
    (discard2 87909 88137 85400 85856 (by decide +kernel)))
    (discard2 87681 88137 85856 86312 (by decide +kernel)))

private lemma doubleCap24 : box2 85400 92700 85400 100000 :=
  cut2_1 85400 92700 85400 100000 92700
    (cut2_0 85400 92700 85400 92700 89050
    (cut2_1 85400 89050 85400 92700 89050
    (cut2_0 85400 89050 85400 89050 87225
    (doubleCap21)
    (cut2_1 87225 89050 85400 89050 87225
    (cut2_0 87225 89050 85400 87225 88137
    (cut2_1 87225 88137 85400 87225 86312
    (doubleCap23)
    (discard2 87225 88137 86312 87225 (by decide +kernel)))
    (discard2 88137 89050 85400 87225 (by decide +kernel)))
    (discard2 87225 89050 87225 89050 (by decide +kernel))))
    (discard2 85400 89050 89050 92700 (by decide +kernel)))
    (discard2 89050 92700 85400 92700 (by decide +kernel)))
    (discard2 85400 92700 92700 100000 (by decide +kernel))

private lemma doubleCap : box2 70800 100000 70800 100000 :=
  cut2_0 70800 100000 70800 100000 85400
    (cut2_1 70800 85400 70800 100000 85400
    (pay2 70800 85400 70800 85400 (by decide +kernel))
    (doubleCap0))
    (cut2_1 85400 100000 70800 100000 85400
    (cut2_0 85400 100000 70800 85400 92700
    (cut2_1 85400 92700 70800 85400 78100
    (pay2 85400 92700 70800 78100 (by decide +kernel))
    (cut2_0 85400 92700 78100 85400 89050
    (cut2_1 85400 89050 78100 85400 81750
    (pay2 85400 89050 78100 81750 (by decide +kernel))
    (cut2_0 85400 89050 81750 85400 87225
    (pay2 85400 87225 81750 85400 (by decide +kernel))
    (doubleCap4)))
    (doubleCap12)))
    (doubleCap17))
    (cut2_0 85400 100000 85400 100000 92700
    (doubleCap24)
    (discard2 92700 100000 85400 100000 (by decide +kernel))))

private lemma tripleCap0 : box3 81750 85400 78100 85400 70800 78100 :=
  cut3_1 81750 85400 78100 85400 70800 78100 81750
    (pay3 81750 85400 78100 81750 70800 78100 (by decide +kernel))
    (cut3_2 81750 85400 81750 85400 70800 78100 74450
    (pay3 81750 85400 81750 85400 70800 74450 (by decide +kernel))
    (cut3_0 81750 85400 81750 85400 74450 78100 83575
    (pay3 81750 83575 81750 85400 74450 78100 (by decide +kernel))
    (cut3_1 83575 85400 81750 85400 74450 78100 83575
    (pay3 83575 85400 81750 83575 74450 78100 (by decide +kernel))
    (cut3_2 83575 85400 83575 85400 74450 78100 76275
    (pay3 83575 85400 83575 85400 74450 76275 (by decide +kernel))
    (cut3_0 83575 85400 83575 85400 76275 78100 84487
    (pay3 83575 84487 83575 85400 76275 78100 (by decide +kernel))
    (discard3 84487 85400 83575 85400 76275 78100 (by decide +kernel)))))))

private lemma tripleCap1 : box3 81750 85400 81750 85400 78100 85400 :=
  cut3_2 81750 85400 81750 85400 78100 85400 81750
    (cut3_0 81750 85400 81750 85400 78100 81750 83575
    (cut3_1 81750 83575 81750 85400 78100 81750 83575
    (pay3 81750 83575 81750 83575 78100 81750 (by decide +kernel))
    (cut3_2 81750 83575 83575 85400 78100 81750 79925
    (pay3 81750 83575 83575 85400 78100 79925 (by decide +kernel))
    (discard3 81750 83575 83575 85400 79925 81750 (by decide +kernel))))
    (cut3_1 83575 85400 81750 85400 78100 81750 83575
    (cut3_2 83575 85400 81750 83575 78100 81750 79925
    (pay3 83575 85400 81750 83575 78100 79925 (by decide +kernel))
    (discard3 83575 85400 81750 83575 79925 81750 (by decide +kernel)))
    (discard3 83575 85400 83575 85400 78100 81750 (by decide +kernel))))
    (discard3 81750 85400 81750 85400 81750 85400 (by decide +kernel))

private lemma tripleCap2 : box3 81750 85400 78100 85400 78100 85400 :=
  cut3_1 81750 85400 78100 85400 78100 85400 81750
    (cut3_2 81750 85400 78100 81750 78100 85400 81750
    (pay3 81750 85400 78100 81750 78100 81750 (by decide +kernel))
    (cut3_0 81750 85400 78100 81750 81750 85400 83575
    (cut3_1 81750 83575 78100 81750 81750 85400 79925
    (order3_2 81750 83575 78100 79925 81750 85400 (by decide +kernel))
    (cut3_2 81750 83575 79925 81750 81750 85400 83575
    (pay3 81750 83575 79925 81750 81750 83575 (by decide +kernel))
    (order3_2 81750 83575 79925 81750 83575 85400 (by decide +kernel))))
    (cut3_1 83575 85400 78100 81750 81750 85400 79925
    (order3_2 83575 85400 78100 79925 81750 85400 (by decide +kernel))
    (discard3 83575 85400 79925 81750 81750 85400 (by decide +kernel)))))
    (tripleCap1)

private lemma tripleCap3 : box3 78100 85400 78100 85400 78100 85400 :=
  cut3_0 78100 85400 78100 85400 78100 85400 81750
    (cut3_1 78100 81750 78100 85400 78100 85400 81750
    (pay3 78100 81750 78100 81750 78100 85400 (by decide +kernel))
    (cut3_2 78100 81750 81750 85400 78100 85400 81750
    (pay3 78100 81750 81750 85400 78100 81750 (by decide +kernel))
    (cut3_0 78100 81750 81750 85400 81750 85400 79925
    (order3_1 78100 79925 81750 85400 81750 85400 (by decide +kernel))
    (cut3_1 79925 81750 81750 85400 81750 85400 83575
    (cut3_2 79925 81750 81750 83575 81750 85400 83575
    (pay3 79925 81750 81750 83575 81750 83575 (by decide +kernel))
    (discard3 79925 81750 81750 83575 83575 85400 (by decide +kernel)))
    (order3_1 79925 81750 83575 85400 81750 85400 (by decide +kernel))))))
    (tripleCap2)

private lemma tripleCap4 : box3 78100 85400 70800 85400 70800 85400 :=
  cut3_1 78100 85400 70800 85400 70800 85400 78100
    (cut3_2 78100 85400 70800 78100 70800 85400 78100
    (pay3 78100 85400 70800 78100 70800 78100 (by decide +kernel))
    (cut3_0 78100 85400 70800 78100 78100 85400 81750
    (pay3 78100 81750 70800 78100 78100 85400 (by decide +kernel))
    (cut3_1 81750 85400 70800 78100 78100 85400 74450
    (order3_2 81750 85400 70800 74450 78100 85400 (by decide +kernel))
    (cut3_2 81750 85400 74450 78100 78100 85400 81750
    (pay3 81750 85400 74450 78100 78100 81750 (by decide +kernel))
    (order3_2 81750 85400 74450 78100 81750 85400 (by decide +kernel))))))
    (cut3_2 78100 85400 78100 85400 70800 85400 78100
    (cut3_0 78100 85400 78100 85400 70800 78100 81750
    (pay3 78100 81750 78100 85400 70800 78100 (by decide +kernel))
    (tripleCap0))
    (tripleCap3))

private lemma tripleCap5 : box3 70800 85400 70800 85400 85400 100000 :=
  cut3_0 70800 85400 70800 85400 85400 100000 78100
    (cut3_1 70800 78100 70800 85400 85400 100000 78100
    (order3_2 70800 78100 70800 78100 85400 100000 (by decide +kernel))
    (cut3_2 70800 78100 78100 85400 85400 100000 92700
    (cut3_0 70800 78100 78100 85400 85400 92700 74450
    (order3_1 70800 74450 78100 85400 85400 92700 (by decide +kernel))
    (cut3_1 74450 78100 78100 85400 85400 92700 81750
    (order3_2 74450 78100 78100 81750 85400 92700 (by decide +kernel))
    (order3_1 74450 78100 81750 85400 85400 92700 (by decide +kernel))))
    (order3_2 70800 78100 78100 85400 92700 100000 (by decide +kernel))))
    (cut3_1 78100 85400 70800 85400 85400 100000 78100
    (order3_2 78100 85400 70800 78100 85400 100000 (by decide +kernel))
    (cut3_2 78100 85400 78100 85400 85400 100000 92700
    (cut3_0 78100 85400 78100 85400 85400 92700 81750
    (cut3_1 78100 81750 78100 85400 85400 92700 81750
    (order3_2 78100 81750 78100 81750 85400 92700 (by decide +kernel))
    (discard3 78100 81750 81750 85400 85400 92700 (by decide +kernel)))
    (discard3 81750 85400 78100 85400 85400 92700 (by decide +kernel)))
    (order3_2 78100 85400 78100 85400 92700 100000 (by decide +kernel))))

private lemma tripleCap6 : box3 81750 85400 85400 89050 70800 78100 :=
  cut3_2 81750 85400 85400 89050 70800 78100 74450
    (cut3_0 81750 85400 85400 89050 70800 74450 83575
    (order3_1 81750 83575 85400 89050 70800 74450 (by decide +kernel))
    (cut3_1 83575 85400 85400 89050 70800 74450 87225
    (cut3_2 83575 85400 85400 87225 70800 74450 72625
    (pay3 83575 85400 85400 87225 70800 72625 (by decide +kernel))
    (cut3_0 83575 85400 85400 87225 72625 74450 84487
    (order3_1 83575 84487 85400 87225 72625 74450 (by decide +kernel))
    (discard3 84487 85400 85400 87225 72625 74450 (by decide +kernel))))
    (order3_1 83575 85400 87225 89050 70800 74450 (by decide +kernel))))
    (cut3_0 81750 85400 85400 89050 74450 78100 83575
    (order3_1 81750 83575 85400 89050 74450 78100 (by decide +kernel))
    (discard3 83575 85400 85400 89050 74450 78100 (by decide +kernel)))

private lemma tripleCap7 : box3 70800 85400 85400 100000 70800 85400 :=
  cut3_0 70800 85400 85400 100000 70800 85400 78100
    (order3_1 70800 78100 85400 100000 70800 85400 (by decide +kernel))
    (cut3_1 78100 85400 85400 100000 70800 85400 92700
    (cut3_2 78100 85400 85400 92700 70800 85400 78100
    (cut3_0 78100 85400 85400 92700 70800 78100 81750
    (order3_1 78100 81750 85400 92700 70800 78100 (by decide +kernel))
    (cut3_1 81750 85400 85400 92700 70800 78100 89050
    (tripleCap6)
    (order3_1 81750 85400 89050 92700 70800 78100 (by decide +kernel))))
    (cut3_0 78100 85400 85400 92700 78100 85400 81750
    (order3_1 78100 81750 85400 92700 78100 85400 (by decide +kernel))
    (discard3 81750 85400 85400 92700 78100 85400 (by decide +kernel))))
    (order3_1 78100 85400 92700 100000 70800 85400 (by decide +kernel)))

private lemma tripleCap8 : box3 70800 85400 70800 100000 70800 100000 :=
  cut3_1 70800 85400 70800 100000 70800 100000 85400
    (cut3_2 70800 85400 70800 85400 70800 100000 85400
    (cut3_0 70800 85400 70800 85400 70800 85400 78100
    (cut3_1 70800 78100 70800 85400 70800 85400 78100
    (pay3 70800 78100 70800 78100 70800 85400 (by decide +kernel))
    (cut3_2 70800 78100 78100 85400 70800 85400 78100
    (pay3 70800 78100 78100 85400 70800 78100 (by decide +kernel))
    (cut3_0 70800 78100 78100 85400 78100 85400 74450
    (order3_1 70800 74450 78100 85400 78100 85400 (by decide +kernel))
    (cut3_1 74450 78100 78100 85400 78100 85400 81750
    (pay3 74450 78100 78100 81750 78100 85400 (by decide +kernel))
    (order3_1 74450 78100 81750 85400 78100 85400 (by decide +kernel))))))
    (tripleCap4))
    (tripleCap5))
    (cut3_2 70800 85400 85400 100000 70800 100000 85400
    (tripleCap7)
    (discard3 70800 85400 85400 100000 85400 100000 (by decide +kernel)))

private lemma tripleCap9 : box3 89050 92700 74450 78100 74450 78100 :=
  cut3_0 89050 92700 74450 78100 74450 78100 90875
    (cut3_1 89050 90875 74450 78100 74450 78100 76275
    (pay3 89050 90875 74450 76275 74450 78100 (by decide +kernel))
    (cut3_2 89050 90875 76275 78100 74450 78100 76275
    (pay3 89050 90875 76275 78100 74450 76275 (by decide +kernel))
    (cut3_0 89050 90875 76275 78100 76275 78100 89962
    (pay3 89050 89962 76275 78100 76275 78100 (by decide +kernel))
    (discard3 89962 90875 76275 78100 76275 78100 (by decide +kernel)))))
    (cut3_1 90875 92700 74450 78100 74450 78100 76275
    (cut3_2 90875 92700 74450 76275 74450 78100 76275
    (pay3 90875 92700 74450 76275 74450 76275 (by decide +kernel))
    (discard3 90875 92700 74450 76275 76275 78100 (by decide +kernel)))
    (discard3 90875 92700 76275 78100 74450 78100 (by decide +kernel)))

private lemma tripleCap10 : box3 89050 92700 70800 78100 70800 78100 :=
  cut3_1 89050 92700 70800 78100 70800 78100 74450
    (cut3_2 89050 92700 70800 74450 70800 78100 74450
    (pay3 89050 92700 70800 74450 70800 74450 (by decide +kernel))
    (cut3_0 89050 92700 70800 74450 74450 78100 90875
    (pay3 89050 90875 70800 74450 74450 78100 (by decide +kernel))
    (cut3_1 90875 92700 70800 74450 74450 78100 72625
    (order3_2 90875 92700 70800 72625 74450 78100 (by decide +kernel))
    (cut3_2 90875 92700 72625 74450 74450 78100 76275
    (pay3 90875 92700 72625 74450 74450 76275 (by decide +kernel))
    (order3_2 90875 92700 72625 74450 76275 78100 (by decide +kernel))))))
    (cut3_2 89050 92700 74450 78100 70800 78100 74450
    (cut3_0 89050 92700 74450 78100 70800 74450 90875
    (pay3 89050 90875 74450 78100 70800 74450 (by decide +kernel))
    (cut3_1 90875 92700 74450 78100 70800 74450 76275
    (pay3 90875 92700 74450 76275 70800 74450 (by decide +kernel))
    (cut3_2 90875 92700 76275 78100 70800 74450 72625
    (pay3 90875 92700 76275 78100 70800 72625 (by decide +kernel))
    (cut3_0 90875 92700 76275 78100 72625 74450 91787
    (pay3 90875 91787 76275 78100 72625 74450 (by decide +kernel))
    (discard3 91787 92700 76275 78100 72625 74450 (by decide +kernel))))))
    (tripleCap9))

private lemma tripleCap11 : box3 85400 92700 70800 78100 78100 85400 :=
  cut3_0 85400 92700 70800 78100 78100 85400 89050
    (cut3_1 85400 89050 70800 78100 78100 85400 74450
    (order3_2 85400 89050 70800 74450 78100 85400 (by decide +kernel))
    (cut3_2 85400 89050 74450 78100 78100 85400 81750
    (cut3_0 85400 89050 74450 78100 78100 81750 87225
    (pay3 85400 87225 74450 78100 78100 81750 (by decide +kernel))
    (cut3_1 87225 89050 74450 78100 78100 81750 76275
    (order3_2 87225 89050 74450 76275 78100 81750 (by decide +kernel))
    (cut3_2 87225 89050 76275 78100 78100 81750 79925
    (pay3 87225 89050 76275 78100 78100 79925 (by decide +kernel))
    (order3_2 87225 89050 76275 78100 79925 81750 (by decide +kernel)))))
    (order3_2 85400 89050 74450 78100 81750 85400 (by decide +kernel))))
    (cut3_1 89050 92700 70800 78100 78100 85400 74450
    (order3_2 89050 92700 70800 74450 78100 85400 (by decide +kernel))
    (cut3_2 89050 92700 74450 78100 78100 85400 81750
    (cut3_0 89050 92700 74450 78100 78100 81750 90875
    (cut3_1 89050 90875 74450 78100 78100 81750 76275
    (order3_2 89050 90875 74450 76275 78100 81750 (by decide +kernel))
    (discard3 89050 90875 76275 78100 78100 81750 (by decide +kernel)))
    (discard3 90875 92700 74450 78100 78100 81750 (by decide +kernel)))
    (order3_2 89050 92700 74450 78100 81750 85400 (by decide +kernel))))

private lemma tripleCap12 : box3 85400 89050 81750 85400 70800 74450 :=
  cut3_0 85400 89050 81750 85400 70800 74450 87225
    (cut3_1 85400 87225 81750 85400 70800 74450 83575
    (pay3 85400 87225 81750 83575 70800 74450 (by decide +kernel))
    (cut3_2 85400 87225 83575 85400 70800 74450 72625
    (pay3 85400 87225 83575 85400 70800 72625 (by decide +kernel))
    (cut3_0 85400 87225 83575 85400 72625 74450 86312
    (pay3 85400 86312 83575 85400 72625 74450 (by decide +kernel))
    (discard3 86312 87225 83575 85400 72625 74450 (by decide +kernel)))))
    (cut3_1 87225 89050 81750 85400 70800 74450 83575
    (cut3_2 87225 89050 81750 83575 70800 74450 72625
    (pay3 87225 89050 81750 83575 70800 72625 (by decide +kernel))
    (cut3_0 87225 89050 81750 83575 72625 74450 88137
    (pay3 87225 88137 81750 83575 72625 74450 (by decide +kernel))
    (discard3 88137 89050 81750 83575 72625 74450 (by decide +kernel))))
    (discard3 87225 89050 83575 85400 70800 74450 (by decide +kernel)))

private lemma tripleCap13 : box3 85400 89050 78100 85400 70800 78100 :=
  cut3_1 85400 89050 78100 85400 70800 78100 81750
    (cut3_2 85400 89050 78100 81750 70800 78100 74450
    (pay3 85400 89050 78100 81750 70800 74450 (by decide +kernel))
    (cut3_0 85400 89050 78100 81750 74450 78100 87225
    (pay3 85400 87225 78100 81750 74450 78100 (by decide +kernel))
    (cut3_1 87225 89050 78100 81750 74450 78100 79925
    (pay3 87225 89050 78100 79925 74450 78100 (by decide +kernel))
    (cut3_2 87225 89050 79925 81750 74450 78100 76275
    (pay3 87225 89050 79925 81750 74450 76275 (by decide +kernel))
    (cut3_0 87225 89050 79925 81750 76275 78100 88137
    (pay3 87225 88137 79925 81750 76275 78100 (by decide +kernel))
    (discard3 88137 89050 79925 81750 76275 78100 (by decide +kernel)))))))
    (cut3_2 85400 89050 81750 85400 70800 78100 74450
    (tripleCap12)
    (cut3_0 85400 89050 81750 85400 74450 78100 87225
    (cut3_1 85400 87225 81750 85400 74450 78100 83575
    (cut3_2 85400 87225 81750 83575 74450 78100 76275
    (pay3 85400 87225 81750 83575 74450 76275 (by decide +kernel))
    (cut3_0 85400 87225 81750 83575 76275 78100 86312
    (pay3 85400 86312 81750 83575 76275 78100 (by decide +kernel))
    (discard3 86312 87225 81750 83575 76275 78100 (by decide +kernel))))
    (discard3 85400 87225 83575 85400 74450 78100 (by decide +kernel)))
    (discard3 87225 89050 81750 85400 74450 78100 (by decide +kernel))))

private lemma tripleCap14 : box3 89050 92700 78100 81750 70800 74450 :=
  cut3_0 89050 92700 78100 81750 70800 74450 90875
    (cut3_1 89050 90875 78100 81750 70800 74450 79925
    (pay3 89050 90875 78100 79925 70800 74450 (by decide +kernel))
    (cut3_2 89050 90875 79925 81750 70800 74450 72625
    (cut3_0 89050 90875 79925 81750 70800 72625 89962
    (pay3 89050 89962 79925 81750 70800 72625 (by decide +kernel))
    (discard3 89962 90875 79925 81750 70800 72625 (by decide +kernel)))
    (cut3_0 89050 90875 79925 81750 72625 74450 89962
    (pay3 89050 89962 79925 81750 72625 74450 (by decide +kernel))
    (discard3 89962 90875 79925 81750 72625 74450 (by decide +kernel)))))
    (cut3_1 90875 92700 78100 81750 70800 74450 79925
    (cut3_2 90875 92700 78100 79925 70800 74450 72625
    (cut3_0 90875 92700 78100 79925 70800 72625 91787
    (pay3 90875 91787 78100 79925 70800 72625 (by decide +kernel))
    (discard3 91787 92700 78100 79925 70800 72625 (by decide +kernel)))
    (discard3 90875 92700 78100 79925 72625 74450 (by decide +kernel)))
    (discard3 90875 92700 79925 81750 70800 74450 (by decide +kernel)))

private lemma tripleCap15 : box3 89050 92700 78100 85400 70800 78100 :=
  cut3_1 89050 92700 78100 85400 70800 78100 81750
    (cut3_2 89050 92700 78100 81750 70800 78100 74450
    (tripleCap14)
    (cut3_0 89050 92700 78100 81750 74450 78100 90875
    (cut3_1 89050 90875 78100 81750 74450 78100 79925
    (cut3_2 89050 90875 78100 79925 74450 78100 76275
    (cut3_0 89050 90875 78100 79925 74450 76275 89962
    (pay3 89050 89962 78100 79925 74450 76275 (by decide +kernel))
    (discard3 89962 90875 78100 79925 74450 76275 (by decide +kernel)))
    (discard3 89050 90875 78100 79925 76275 78100 (by decide +kernel)))
    (discard3 89050 90875 79925 81750 74450 78100 (by decide +kernel)))
    (discard3 90875 92700 78100 81750 74450 78100 (by decide +kernel))))
    (discard3 89050 92700 81750 85400 70800 78100 (by decide +kernel))

private lemma tripleCap16 : box3 85400 89050 78100 81750 78100 81750 :=
  cut3_0 85400 89050 78100 81750 78100 81750 87225
    (cut3_1 85400 87225 78100 81750 78100 81750 79925
    (cut3_2 85400 87225 78100 79925 78100 81750 79925
    (pay3 85400 87225 78100 79925 78100 79925 (by decide +kernel))
    (cut3_0 85400 87225 78100 79925 79925 81750 86312
    (pay3 85400 86312 78100 79925 79925 81750 (by decide +kernel))
    (discard3 86312 87225 78100 79925 79925 81750 (by decide +kernel))))
    (cut3_2 85400 87225 79925 81750 78100 81750 79925
    (cut3_0 85400 87225 79925 81750 78100 79925 86312
    (pay3 85400 86312 79925 81750 78100 79925 (by decide +kernel))
    (discard3 86312 87225 79925 81750 78100 79925 (by decide +kernel)))
    (discard3 85400 87225 79925 81750 79925 81750 (by decide +kernel))))
    (cut3_1 87225 89050 78100 81750 78100 81750 79925
    (cut3_2 87225 89050 78100 79925 78100 81750 79925
    (cut3_0 87225 89050 78100 79925 78100 79925 88137
    (pay3 87225 88137 78100 79925 78100 79925 (by decide +kernel))
    (discard3 88137 89050 78100 79925 78100 79925 (by decide +kernel)))
    (discard3 87225 89050 78100 79925 79925 81750 (by decide +kernel)))
    (discard3 87225 89050 79925 81750 78100 81750 (by decide +kernel)))

private lemma tripleCap17 : box3 85400 92700 70800 85400 70800 85400 :=
  cut3_1 85400 92700 70800 85400 70800 85400 78100
    (cut3_2 85400 92700 70800 78100 70800 85400 78100
    (cut3_0 85400 92700 70800 78100 70800 78100 89050
    (pay3 85400 89050 70800 78100 70800 78100 (by decide +kernel))
    (tripleCap10))
    (tripleCap11))
    (cut3_2 85400 92700 78100 85400 70800 85400 78100
    (cut3_0 85400 92700 78100 85400 70800 78100 89050
    (tripleCap13)
    (tripleCap15))
    (cut3_0 85400 92700 78100 85400 78100 85400 89050
    (cut3_1 85400 89050 78100 85400 78100 85400 81750
    (cut3_2 85400 89050 78100 81750 78100 85400 81750
    (tripleCap16)
    (discard3 85400 89050 78100 81750 81750 85400 (by decide +kernel)))
    (discard3 85400 89050 81750 85400 78100 85400 (by decide +kernel)))
    (discard3 89050 92700 78100 85400 78100 85400 (by decide +kernel))))

private lemma tripleCap18 : box3 92700 96350 70800 78100 70800 78100 :=
  cut3_1 92700 96350 70800 78100 70800 78100 74450
    (cut3_2 92700 96350 70800 74450 70800 78100 74450
    (cut3_0 92700 96350 70800 74450 70800 74450 94525
    (pay3 92700 94525 70800 74450 70800 74450 (by decide +kernel))
    (discard3 94525 96350 70800 74450 70800 74450 (by decide +kernel)))
    (cut3_0 92700 96350 70800 74450 74450 78100 94525
    (cut3_1 92700 94525 70800 74450 74450 78100 72625
    (order3_2 92700 94525 70800 72625 74450 78100 (by decide +kernel))
    (discard3 92700 94525 72625 74450 74450 78100 (by decide +kernel)))
    (discard3 94525 96350 70800 74450 74450 78100 (by decide +kernel))))
    (cut3_2 92700 96350 74450 78100 70800 78100 74450
    (cut3_0 92700 96350 74450 78100 70800 74450 94525
    (cut3_1 92700 94525 74450 78100 70800 74450 76275
    (cut3_2 92700 94525 74450 76275 70800 74450 72625
    (cut3_0 92700 94525 74450 76275 70800 72625 93612
    (pay3 92700 93612 74450 76275 70800 72625 (by decide +kernel))
    (discard3 93612 94525 74450 76275 70800 72625 (by decide +kernel)))
    (discard3 92700 94525 74450 76275 72625 74450 (by decide +kernel)))
    (discard3 92700 94525 76275 78100 70800 74450 (by decide +kernel)))
    (discard3 94525 96350 74450 78100 70800 74450 (by decide +kernel)))
    (discard3 92700 96350 74450 78100 74450 78100 (by decide +kernel)))

private lemma tripleCap : box3 70800 100000 70800 100000 70800 100000 :=
  cut3_0 70800 100000 70800 100000 70800 100000 85400
    (tripleCap8)
    (cut3_1 85400 100000 70800 100000 70800 100000 85400
    (cut3_2 85400 100000 70800 85400 70800 100000 85400
    (cut3_0 85400 100000 70800 85400 70800 85400 92700
    (tripleCap17)
    (cut3_1 92700 100000 70800 85400 70800 85400 78100
    (cut3_2 92700 100000 70800 78100 70800 85400 78100
    (cut3_0 92700 100000 70800 78100 70800 78100 96350
    (tripleCap18)
    (discard3 96350 100000 70800 78100 70800 78100 (by decide +kernel)))
    (discard3 92700 100000 70800 78100 78100 85400 (by decide +kernel)))
    (discard3 92700 100000 78100 85400 70800 85400 (by decide +kernel))))
    (discard3 85400 100000 70800 85400 85400 100000 (by decide +kernel)))
    (discard3 85400 100000 85400 100000 70800 100000 (by decide +kernel)))

-- An obtuse family in the tangent plane. Splitting a dependence
-- into its two signs would give the same vector twice, with an
-- inner product too small for its projection on v.
private def proj (v w : Vec) := -100000 * dot v w

private lemma proj_bound {v w : Vec} (hv : dot v v = 1) (hw : dot w w = 1) :
    proj v w ≤ 100000 := by
  have e := disk v w hv
  rw [hw] at e
  unfold proj
  nlinarith only [e, sq_nonneg (dot v w + 1)]

private lemma dot_sum {β : Type} [Fintype β] (f : β → Vec) (v : Vec) :
    dot (∑ i, f i) v = ∑ i, dot (f i) v := by
  simp only [dot, Finset.sum_apply, sum_mul, sum_add_distrib]

private lemma dot_sumR {β : Type} [Fintype β] (f : β → Vec) (v : Vec) :
    dot v (∑ i, f i) = ∑ i, dot v (f i) := by
  rw [dotComm, dot_sum]
  exact sum_congr rfl fun _ _ => dotComm _ _

private lemma zero_weights {β : Type} [Fintype β] (v : Vec) (w : β → Vec)
    (hv : dot v v = 1) (ha : ∀ i, 70800 ≤ proj v (w i))
    (hd : ∀ i j, i ≠ j → dot (w i) (w j) ≤ 50011/100000)
    (p q : β → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ht : ∀ i, p i * q i = 0)
    (he : ∑ i, p i • w i = ∑ i, q i • w i) :
    ∀ i, p i = 0 ∧ q i = 0 := by
  let A := ∑ i, p i • w i
  let P := ∑ i, p i
  let Q := ∑ i, q i
  have hP : 0 ≤ P := sum_nonneg fun i _ => hp i
  have hQ : 0 ≤ Q := sum_nonneg fun i _ => hq i
  have line (f : β → ℝ) (hf : ∀ i, 0 ≤ f i) (e : A = ∑ i, f i • w i) :
      70800 * (∑ i, f i) ≤ proj v A := by
    unfold proj
    rw [e, dot_sumR, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [timesR]
    have h := mul_le_mul_of_nonneg_left (ha i) (hf i)
    unfold proj at h
    linarith only [h]
  have a : 70800 * P ≤ proj v A := line p hp rfl
  have b : 70800 * Q ≤ proj v A := line q hq he
  have c : dot A A ≤ (50011/100000)*P*Q := by
    have d : dot A A = dot (∑ i, p i • w i) (∑ i, q i • w i) :=
      congrArg (dot A) he
    rw [d, dot_sum]
    unfold P Q
    rw [mul_sum univ p, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [dot_sumR, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [times, timesR]
    by_cases hij : i = j
    · subst j
      rw [← mul_assoc, ht, zero_mul, mul_assoc (50011/100000 : ℝ), ht, mul_zero]
    · linarith only [mul_le_mul_of_nonneg_left (hd i j hij) (mul_nonneg (hp i) (hq j))]
  have h := mul_le_mul a b (mul_nonneg (by norm_num) hQ) ((mul_nonneg (by norm_num) hP).trans a)
  unfold proj at h a b
  have z : dot v A = 0 := by
    have zz : dot v A * dot v A ≤ 0 := by
      linarith only [h, c, disk v A hv]
    nlinarith only [zz]
  have ep : P = 0 := by linarith only [a,z,hP]
  have eq : Q = 0 := by linarith only [b,z,hQ]
  intro i
  exact ⟨(sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp ep i (mem_univ _),
    (sum_eq_zero_iff_of_nonneg (fun j _ => hq j)).mp eq i (mem_univ _)⟩

private lemma cap_card (v : Vec) (hv : dot v v = 1)
    (ha : ∀ i ∈ I, 70800 ≤ proj v (u i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dot (u i) (u j) ≤ 50011/100000) :
    I.card ≤ 3 := by
  classical
  let w : ↥I → Vec := fun i => u i.val
  have hi : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf
    let p := fun i => max (f i) 0
    let q := fun i => max (-f i) 0
    have splitF (i) : p i - q i = f i := by
      unfold p q
      rcases le_total (f i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    have dis (i) : p i * q i = 0 := by
      unfold p q
      rcases le_total (f i) 0 with h | h
      · rw [max_eq_right h, zero_mul]
      · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
    have he : ∑ i, p i • w i = ∑ i, q i • w i := by
      apply sub_eq_zero.mp
      rw [← sum_sub_distrib]
      simp only [← sub_smul, splitF, hf]
    have hh := zero_weights v w hv (fun i => ha _ i.property)
      (fun i j h => hd _ i.property _ j.property (fun e => h (Subtype.ext e))) p q
      (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) dis he
    intro i
    rw [← splitF i, (hh i).1, (hh i).2, sub_zero]
  simpa only [Vec, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] using
    hi.fintype_card_le_finrank

-- Use the off-diagonal bound also on half the diagonal.
-- Testing against a weighted sum gives the ellipsoid constraint
-- directly by completing a square.
private lemma weightBound (v W : Vec) (A m : ℝ)
    (hv : dot v v = 1) (hh : A ≤ proj v W)
    (hw : dot W W ≤ 50011/100000*m*A)
    (hm : 0 < m) :
    20000*A ≤ 10005*m*100000^2 := by
  have H := dotNonneg (W + (50011*m) • v)
  simp only [plus, times, plusR, timesR, hv] at H
  rw [dotComm W v] at H
  unfold proj at hh
  apply le_of_mul_le_mul_right _ hm
  linarith only [H, hw, mul_le_mul_of_nonneg_left hh hm.le, sq_nonneg m]

private lemma crossWeight {x y : Vec} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : dot x y ≤ 50011/100000) :
    a*b*dot x y ≤ a*b*(50011/100000) :=
  mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)

private lemma twoWeights (v x y : Vec) (hv : dot v v = 1)
    (hx : dot x x = 1) (hy : dot y y = 1)
    (hxy : dot x y ≤ 50011/100000)
    (bx : proj v x ≤ 100000) (by' : proj v y ≤ 100000) :
    feasible2 (proj v x) (proj v y) := by
  intro a b la ua lb ub
  let p := 2*a-b
  let q := 2*b-a
  have hp : 0 ≤ p := by unfold p; linarith only [la, ub, by']
  have hq : 0 ≤ q := by unfold q; linarith only [lb, ua, bx]
  refine weightBound v (p • x + q • y) _ 3 hv ?_ ?_ (by norm_num)
  · have h := mul_le_mul_of_nonneg_left ua hp
    have k := mul_le_mul_of_nonneg_left ub hq
    unfold proj at h k ⊢
    rw [plusR, timesR, timesR]
    dsimp only [p, q] at h k ⊢
    linarith only [h,k]
  · have h := crossWeight hp hq hxy
    simp only [plus, times, plusR, timesR, hx, hy]
    rw [dotComm y x]
    have u1 := sq_nonneg p
    have u2 := sq_nonneg q
    dsimp only [p, q] at h u1 u2 ⊢
    linarith only [h,u1,u2]

private lemma threeWeights (v x y z : Vec) (hv : dot v v = 1)
    (hx : dot x x = 1) (hy : dot y y = 1) (hz : dot z z = 1)
    (hxy : dot x y ≤ 50011/100000) (hxz : dot x z ≤ 50011/100000)
    (hyz : dot y z ≤ 50011/100000)
    (bx : proj v x ≤ 100000) (by' : proj v y ≤ 100000) (bz : proj v z ≤ 100000) :
    feasible3 (proj v x) (proj v y) (proj v z) := by
  intro a b c la ua lb ub lc uc
  let p := 3*a-b-c
  let q := 3*b-a-c
  let r := 3*c-a-b
  have hp : 0 ≤ p := by unfold p; linarith only [la, ub, by', uc, bz]
  have hq : 0 ≤ q := by unfold q; linarith only [lb, ua, bx, uc, bz]
  have hr : 0 ≤ r := by unfold r; linarith only [lc, ua, bx, ub, by']
  refine weightBound v (p • x + q • y + r • z) _ 4 hv ?_ ?_ (by norm_num)
  · have h := mul_le_mul_of_nonneg_left ua hp
    have k := mul_le_mul_of_nonneg_left ub hq
    have l := mul_le_mul_of_nonneg_left uc hr
    unfold proj at h k l ⊢
    simp only [plusR, timesR]
    dsimp only [p, q, r] at h k l ⊢
    linarith only [h,k,l]
  · have h := crossWeight hp hq hxy
    have k := crossWeight hp hr hxz
    have l := crossWeight hq hr hyz
    simp only [plus, times, plusR, timesR, hx, hy, hz]
    rw [dotComm y x, dotComm z x, dotComm z y]
    have u1 := sq_nonneg p
    have u2 := sq_nonneg q
    have u3 := sq_nonneg r
    dsimp only [p, q, r] at h k l u1 u2 u3 ⊢
    linarith only [h,k,l,u1,u2,u3]

private lemma cap_score (v : Vec) (hv : dot v v = 1)
    (hu : ∀ i ∈ I, dot (u i) (u i) = 1)
    (ha : ∀ i ∈ I, 70800 ≤ proj v (u i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dot (u i) (u j) ≤ 50011/100000) :
    ∑ i ∈ I, value (proj v (u i)) ≤ 1938000 * 92897280 := by
  classical
  have hc := cap_card I u v hv ha hd
  let f (i : α) := proj v (u i)
  have high (i) (hi : i ∈ I) : proj v (u i) ≤ 100000 := proj_bound hv (hu i hi)
  have ok (i) (hi : i ∈ I) : inside 70800 100000 (proj v (u i)) := by
    unfold inside
    push_cast
    exact ⟨ha i hi, high i hi⟩
  by_cases h : I.Nonempty
  · obtain ⟨i,hi,mi⟩ := I.exists_max_image f h
    rw [← add_sum_erase _ _ hi]
    by_cases k : (I.erase i).Nonempty
    · obtain ⟨j,hj,mj⟩ := (I.erase i).exists_max_image f k
      obtain ⟨hji,hj'⟩ := mem_erase.mp hj
      rw [← add_sum_erase _ _ hj]
      have e : ((I.erase i).erase j).card ≤ 1 := by
        rw [card_erase_of_mem hj, card_erase_of_mem hi]
        omega
      by_cases hz : ((I.erase i).erase j).Nonempty
      · have h1 := le_antisymm e (card_pos.mpr hz)
        obtain ⟨l,hl⟩ := card_eq_one.mp h1
        have hh : l ∈ (I.erase i).erase j := by rw [hl]; exact mem_singleton_self _
        obtain ⟨hlj,hl'⟩ := mem_erase.mp hh
        obtain ⟨hli,hl''⟩ := mem_erase.mp hl'
        rw [hl, sum_singleton, ← add_assoc]
        exact tripleCap _ _ _ (ok i hi) (ok j hj') (ok l hl'') (mi _ hj') (mj _ hl')
          (threeWeights v _ _ _ hv (hu i hi) (hu j hj') (hu l hl'')
            (hd i hi j hj' hji.symm) (hd i hi l hl'' hli.symm) (hd j hj' l hl'' hlj.symm)
            (high i hi) (high j hj') (high l hl''))
      · rw [not_nonempty_iff_eq_empty.mp hz, sum_empty, add_zero]
        exact doubleCap _ _ (ok i hi) (ok j hj') (mi _ hj')
          (twoWeights v _ _ hv (hu i hi) (hu j hj') (hd i hi j hj' hji.symm)
            (high i hi) (high j hj'))
    · rw [not_nonempty_iff_eq_empty.mp k, sum_empty, add_zero]
      simpa only [Int.cast_ofNat] using singleCap _ (ok i hi)
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    norm_num

private lemma readValue (v w : Vec) : value (proj v w) = score (dot v w) := by
  unfold value proj
  congr 1
  ring

private lemma row (hu : ∀ i ∈ I, dot (u i) (u i) = 1)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dot (u i) (u j) ≤ 50011/100000)
    (hc : I.card = 13) (i : α) (hi : i ∈ I) :
    ∑ j ∈ I, score (dot (u i) (u j)) ≤ 12998906 * 92897280 := by
  classical
  let p (j : α) := 70800 ≤ proj (u i) (u j)
  let E := (I.erase i).filter p
  let R := (I.erase i).filter fun j => ¬ p j
  have sub : E ⊆ I := (filter_subset _ _).trans (erase_subset _ _)
  have he := cap_score E u (u i) (hu i hi) (fun j hj => hu j (sub hj))
    (fun j hj => (mem_filter.mp hj).2)
    (fun j hj k hk => hd j (sub hj) k (sub hk))
  simp only [readValue] at he
  have hr : ∑ j ∈ R, score (dot (u i) (u j)) ≤ 12 * (100 * 92897280) := by
    have hcard : R.card ≤ 12 := by
      apply (card_le_card (filter_subset _ (I.erase i))).trans
      rw [card_erase_of_mem hi, hc]
    calc
      _ ≤ ∑ _j ∈ R, (100 * 92897280 : ℝ) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hj', hlow⟩ := mem_filter.mp hj
        obtain ⟨hne,hj''⟩ := mem_erase.mp hj'
        have d := hd i hi j hj'' hne.symm
        have b : inside (-50011) 70800 (proj (u i) (u j)) := by
          unfold inside
          push_cast
          refine ⟨?_, (lt_of_not_ge hlow).le⟩
          unfold proj
          linarith only [d]
        rw [← readValue]
        simpa only [Int.cast_ofNat] using ordinary _ b
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
  rw [← add_sum_erase _ _ hi, hu i hi, diagonal,
    ← sum_filter_add_sum_filter_not (I.erase i) p]
  unfold E at he
  unfold R at hr
  linarith only [he, hr]

private lemma impossible (hu : ∀ i ∈ I, dot (u i) (u i) = 1)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dot (u i) (u j) ≤ 50011/100000)
    (hc : I.card = 13) : False := by
  have h : (∑ i ∈ I, ∑ j ∈ I, score (dot (u i) (u j))) ≤
      ∑ _i ∈ I, (12998906 * 92897280 : ℝ) :=
    sum_le_sum fun i hi => row I u hu hd hc i hi
  rw [sum_const, nsmul_eq_mul, hc] at h
  push_cast at h
  linarith only [h, lower I u hu hc]

-- Transfer the Euclidean shell to the unit sphere.
private lemma separation (r t z : ℝ) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hR : r ≤ 10001/10000) (hT : t ≤ 10001/10000)
    (h : 1 ≤ r^2 + t^2 - 2*r*t*z) : z ≤ 50011/100000 := by
  have h1 : 1 ≤ r*t := by
    simpa using mul_le_mul hr ht (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ r)
  have h2 := mul_le_mul hR hT (by linarith : 0 ≤ t) (by norm_num : (0:ℝ) ≤ 10001/10000)
  have h3 := mul_nonneg (show 0 ≤ 1/10000 + (r-t) by linarith only [hr,hT])
    (show 0 ≤ 1/10000 - (r-t) by linarith only [ht,hR])
  apply le_of_mul_le_mul_left _ (show 0 < r*t by linarith only [h1])
  linarith only [h,h1,h2,h3]

private lemma radius (o y : Vec) (h : 1 ≤ sqDist o y ∧ sqDist o y ≤ 5001/5000) :
    let r := Real.sqrt (sqDist o y)
    1 ≤ r ∧ r ≤ 10001/10000 ∧
      dot (r⁻¹ • (y-o)) (r⁻¹ • (y-o)) = 1 ∧ r • (r⁻¹ • (y-o)) = y-o := by
  intro r
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = sqDist o y := Real.sq_sqrt (by linarith only [h.1])
  have hl : 1 ≤ r := by nlinarith only [hr,hs,h.1]
  have hh : r ≤ 10001/10000 := by nlinarith only [hr,hs,h.2]
  have hn : r ≠ 0 := by linarith only [hl]
  have e : r • (r⁻¹ • (y-o)) = y-o := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  refine ⟨hl, hh, ?_, e⟩
  have d : dot (y-o) (y-o) = r^2 := by
    rw [hs, sqDist, Fin.sum_univ_three]
    simp only [dot, Pi.sub_apply]
    ring
  rw [← e, times, timesR] at d
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linarith only [d]

private lemma distance (o y z a b : Vec) (r t : ℝ)
    (ea : r • a = y-o) (eb : t • b = z-o)
    (ha : dot a a = 1) (hb : dot b b = 1) :
    sqDist y z = r^2 + t^2 - 2*r*t*dot a b := by
  have e : sqDist y z = dot (y-o) (y-o) + dot (z-o) (z-o) - 2*dot (y-o) (z-o) := by
    rw [sqDist, Fin.sum_univ_three]
    simp only [dot, Pi.sub_apply]
    ring
  rw [e, ← ea, ← eb]
  simp only [times, timesR, ha, hb]
  ring

private lemma shell (n : ℕ) (x : Fin n → Vec) (hp : Packing x) (i : Fin n) :
    (univ.filter fun j => 1 ≤ sqDist (x i) (x j) ∧ sqDist (x i) (x j) ≤ 5001/5000).card ≤ 12 := by
  by_contra! h
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (n := 13) h
  let r (j : Fin n) := Real.sqrt (sqDist (x i) (x j))
  let w (j : Fin n) := (r j)⁻¹ • (x j - x i)
  have H (j) (hj : j ∈ S) :
      1 ≤ r j ∧ r j ≤ 10001/10000 ∧ dot (w j) (w j) = 1 ∧ r j • w j = x j - x i :=
    radius _ _ (mem_filter.mp (hS hj)).2
  refine impossible S w (fun j hj => (H j hj).2.2.1) ?_ hc
  intro j hj k hk hjk
  obtain ⟨a,b,c,d⟩ := H j hj
  obtain ⟨e,f,g,l⟩ := H k hk
  refine separation (r j) (r k) _ a e b f ?_
  rw [← distance (x i) (x j) (x k) (w j) (w k) (r j) (r k) d l c g]
  exact hp j k hjk

end
end ShellBound

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.H1 :=
  ShellBound.shell
