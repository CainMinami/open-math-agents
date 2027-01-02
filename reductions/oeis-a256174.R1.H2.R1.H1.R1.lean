import OMAReductions.R_oeis_a256174_R1_H2_R1

-- Reduction oeis-a256174.R1.H2.R1.H1.R1 of step oeis-a256174.R1.H2.R1.H1
-- Credit: @para1lel
-- Source: Chai Wah Wu's conjecture on OEIS A256174 (2015).
-- Positive-run coordinates and prime-power tests from the parent by @minimumnz.
-- Acknowledgments: @pankajarm's PARTIAL note #2539956 also derives the quartic,
-- 11ru < n and the square-divisor condition. See also @Cameron-Lyons's #2935292
-- for related endpoint and large-prime ideas. All Lean arguments below are independent.

namespace OMA.R_oeis_a256174_R1_H2_R1_H1_R1

/- There are no returns with fewer than four positive runs. For four runs
   r,s,t,u, let L = r+t = s+u, n = b(b+1), P = st and ru/n = Q/M in lowest terms.
   A return forces M² ∣ P and 11Q < M. Write P = M²C. Once b,M,C are given,
   the nearest integer to sqrt(2P) recovers L, and one quotient with remainder
   recovers both Q and d = |s-t|. The final square test expresses
   (L²+P-ru)² = L²(s+t)². Thus each b leaves a finite divisor search
   with no recurrence, lists, rational operations or run-length parameters. -/

/-- Remaining case s > t, with positive signed middle-product imbalance. -/
def H1 : Prop :=
  ∀ b : ℕ, 129 ≤ b →
  (∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b) →
  (∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b + 1 = 3 * p ^ e → p ∣ 1059118675701801114400) →
  ∀ M C : ℕ, 12 ≤ M → M < b → M ∣ b*(b+1) → 0 < C → 2*M^2*C < b*(b+1) →
    let g := b*(b+1)/M
    let P := M^2*C
    let L := ((8*P).sqrt+1)/2
    let D := 2*P-L^2
    let A := g*D/C
    let Q := A%M
    let d := A/M
    let S := (L^2+P-g*Q)/L
    L < b → 0 < D → C ∣ g*D → 0 < Q → 11*Q < M → M.Coprime Q →
    2*D ≤ d →
    3 ≤ Nat.gcd g (L - (S+d)/2) → 3 ≤ Nat.gcd g (L - (S-d)/2) →
    (L^2+P-g*Q)^2 ≠ L^2*(4*P+d^2)

/-- Remaining case s < t, with negative signed middle-product imbalance. -/
def H2 : Prop :=
  ∀ b : ℕ, 129 ≤ b →
  (∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b) →
  (∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b + 1 = 3 * p ^ e → p ∣ 1059118675701801114400) →
  ∀ M C : ℕ, 12 ≤ M → M < b → M ∣ b*(b+1) → 0 < C → 2*M^2*C < b*(b+1) →
    let g := b*(b+1)/M
    let P := M^2*C
    let L := ((8*P).sqrt+1)/2
    let D := L^2-2*P
    let A := g*D/C
    let Q := M-A%M
    let d := A/M+1
    let S := (L^2+P-g*Q)/L
    L < b → 0 < D → C ∣ g*D → 0 < Q → 11*Q < M → M.Coprime Q →
    2*D < d →
    3 ≤ Nat.gcd g (L - (S+d)/2) → 3 ≤ Nat.gcd g (L - (S-d)/2) →
    (L^2+P-g*Q)^2 ≠ L^2*(4*P+d^2)

section
variable {b n r s t u L : ℕ}

private lemma no_two (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (e : r = s) :
    ((1 : ℚ) + (s : ℚ)/n)⁻¹ + (r : ℚ)/n ≠ 1 := by
  subst s
  intro h
  field_simp at h
  nlinarith [show 0 < (r : ℚ)^2 by positivity]

private lemma no_three (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (e : r+t = s) (hlt : s^2 < n) :
    (((1 : ℚ) + (t : ℚ)/n)⁻¹ + (s : ℚ)/n)⁻¹ + (r : ℚ)/n ≠ 1 := by
  intro h
  field_simp at h
  have he : (r : ℚ) + t = s := by exact_mod_cast e
  have hz : (s : ℚ) ≠ 0 := by positivity
  have g : (r : ℚ)*n + r*t = t*n := by
    apply mul_left_cancel₀ hz
    linear_combination h - (n : ℚ)^2 * he
  have eq : r*n + r*t = t*n := by exact_mod_cast g
  have hd : n ∣ r*t := (Nat.dvd_add_right (dvd_mul_left n r)).mp (eq ▸ dvd_mul_left n t)
  have lo := Nat.le_of_dvd (Nat.mul_pos hr ht) hd
  nlinarith [Nat.mul_le_mul (show r ≤ s by omega) (show t ≤ s by omega)]

private lemma four_equation (hn : 0 < n) (hs : 0 < s)
    (ht : 0 < t) (hu : 0 < u) (er : r+t = L) (es : s+u = L)
    (h : ((((1 : ℚ) + (u : ℚ)/n)⁻¹ + (t : ℚ)/n)⁻¹ + (s : ℚ)/n)⁻¹ + (r : ℚ)/n = 1) :
    n^2 * L^2 + s*t*(s*n+r*u) = n^2*(2*(s*t)) + s*t*(t*n) := by
  field_simp at h
  have er' : (r : ℚ)+t = L := by exact_mod_cast er
  have es' : (s : ℚ)+u = L := by exact_mod_cast es
  have g : (n : ℚ)^2 * L^2 + s*t*(s*n+(r : ℚ)*u) =
      (n : ℚ)^2*(2*((s : ℚ)*t)) + s*t*(t*n) := by
    linear_combination h - ((n : ℚ)^3 + (n : ℚ)^2*(s+u) + n*s*t) * er'
      + ((n : ℚ)^3 - (n : ℚ)^2*L + n*s*t) * es'
  exact_mod_cast g

/-- Both inhomogeneous terms are small compared with n². Consequently the
middle product lies within L/2 of L²/2, and the outer product is very small. -/
private lemma product_bounds
    (hn : (L+1)^2 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (hu : 0 < u) (er : r+t = L) (es : s+u = L)
    (h : n^2 * L^2 + s*t*(s*n+r*u) = n^2*(2*(s*t)) + s*t*(t*n)) :
    2*(s*t) < n ∧ 11*(r*u) < n ∧ L^2 < 2*(s*t)+L ∧ 2*(s*t) < L^2+L := by
  have hn0 : 0 < n := by omega
  have hp : s*t < n :=
    (Nat.mul_le_mul (show s ≤ L+1 by omega) (show t ≤ L+1 by omega)).trans_lt
      (by simpa only [pow_two] using hn)
  have hq : r*u < n :=
    (Nat.mul_le_mul (show r ≤ L+1 by omega) (show u ≤ L+1 by omega)).trans_lt
      (by simpa only [pow_two] using hn)
  have hA : s*n+r*u < L*n := by
    have d := Nat.mul_le_mul_right n (show s+1 ≤ L by omega)
    rw [add_mul, one_mul] at d
    omega
  have hB : t*n < L*n := Nat.mul_lt_mul_of_pos_right (by omega) hn0
  have bound (x : ℕ) (hx : x < L*n) : s*t*x < n^2*L := by
    calc
      _ ≤ n*x := Nat.mul_le_mul_right _ hp.le
      _ < n*(L*n) := Nat.mul_lt_mul_of_pos_left hx hn0
      _ = _ := by ring
  have ga := bound _ hA
  have gb := bound _ hB
  have near : L^2 < 2*(s*t)+L := by
    apply Nat.lt_of_mul_lt_mul_left (a := n^2)
    rw [mul_add]
    omega
  have up : 2*(s*t) < L^2+L := by
    apply Nat.lt_of_mul_lt_mul_left (a := n^2)
    rw [mul_add]
    omega
  refine ⟨up.trans (by linarith only [hn, Nat.zero_le L]), ?_, near, up⟩
  by_contra! outer
  have low : 3*(L+1) < 5*(r+u) := by
    by_contra! e
    linarith only [hn, outer, Nat.pow_le_pow_left e 2, four_mul_le_sq_add r u, Nat.zero_le L, Nat.zero_le (L^2)]
  have st' : 5*(s+t)+4 ≤ 7*L := by omega
  have st2 : (5*((s : ℤ)+t))^2 ≤ (7*(L : ℤ)-4)^2 := by
    have h0 : 5*((s : ℤ)+t) ≤ 7*(L : ℤ)-4 := by omega
    gcongr
  linarith only [near, st2, four_mul_le_sq_add s t, show 2 ≤ L by omega, Nat.zero_le (L^2)]

/-- Reduce the outer product over n to Q/M. Two successive cancellations,
first modulo M and then modulo M², force M² to divide the middle product. -/
private lemma square_dvd {M Q g P : ℕ}
    (hc : M.Coprime Q)
    (h : g*M^2*L^2 + P*s*M + P*Q = g*M^2*(2*P) + P*t*M) : M^2 ∣ P := by
  have d : M ∣ g*M^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have d1 : M ∣ P := by
    apply hc.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_left d (L^2))
      (dvd_mul_left M (P*s)))).mp
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_left d _) (dvd_mul_left _ _)
  have d2 := dvd_mul_left (M^2) g
  have de (x : ℕ) : M^2 ∣ P*x*M := by
    rw [pow_two]
    exact mul_dvd_mul (dvd_mul_of_dvd_left d1 x) (dvd_refl M)
  apply (hc.pow_left 2).dvd_of_dvd_mul_right
  apply (Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_left d2 (L^2)) (de s))).mp
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left d2 _) (de t)

private lemma normalized {M Q g : ℕ} (hg : 0 < g) (hm : 0 < M)
    (hc : M.Coprime Q) (hen : n = g*M) (heq : r*u = g*Q)
    (h : n^2 * L^2 + s*t*(s*n+r*u) = n^2*(2*(s*t)) + s*t*(t*n)) :
    ∃ C : ℕ, s*t = M^2*C ∧
      g*L^2 + C*(s*M+Q) = g*(2*(s*t)) + C*(t*M) := by
  rw [hen, heq] at h
  have ge : g*M^2*L^2 + s*t*s*M + s*t*Q = g*M^2*(2*(s*t)) + s*t*t*M := by
    apply Nat.mul_left_cancel hg
    linear_combination h
  obtain ⟨C, hC⟩ := square_dvd hc ge
  refine ⟨C, hC, ?_⟩
  apply Nat.mul_left_cancel (Nat.pow_pos hm (n := 2))
  linear_combination ge - (s*M+Q)*hC + (t*M)*hC

/-- The sign of the small imbalance is forced by the order of the middle runs. -/
private lemma orientations {M Q g C P : ℕ}
    (hQ : 0 < Q) (hC : 0 < C)
    (hQ' : Q < M) (hg : 2*M*C < g)
    (h : g*L^2 + C*(s*M+Q) = g*(2*P) + C*(t*M)) :
    (∃ D : ℕ, 0 < D ∧ L^2+D = 2*P ∧ t+2*D ≤ s ∧ g*D = C*((s-t)*M+Q)) ∨
    (∃ D : ℕ, 0 < D ∧ 2*P+D = L^2 ∧ s+2*D < t ∧ g*D+C*Q = C*((t-s)*M)) := by
  rcases le_or_gt t s with hts | hts
  · left
    let d := s-t
    have e : s = t+d := by omega
    have h0 : g*L^2 + C*(d*M+Q) = g*(2*P) := by
      rw [e] at h
      linarith only [h]
    have hp := Nat.mul_pos hC (show 0 < d*M+Q by omega)
    have lt : L^2 < 2*P := Nat.lt_of_mul_lt_mul_left (a := g) (by omega)
    let D := 2*P-L^2
    have hd : 0 < D := by omega
    have hr : g*D = C*(d*M+Q) := by
      rw [show 2*P = L^2+D by omega, mul_add g] at h0
      omega
    have a := Nat.mul_lt_mul_of_pos_right hg hd
    have b : 2*D*M < d*M+Q := by
      apply Nat.lt_of_mul_lt_mul_left (a := C)
      linarith only [a, hr]
    have b' : 2*D < d+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := M)
      rw [add_mul, one_mul]
      omega
    exact ⟨D, hd, by omega, by omega, hr⟩
  · right
    let d := t-s
    have e : t = s+d := by omega
    have h0 : g*L^2 + C*Q = g*(2*P) + C*(d*M) := by
      rw [e] at h
      linarith only [h]
    have h1 := Nat.mul_le_mul_right M (show 1 ≤ d by omega)
    rw [one_mul] at h1
    have hp := Nat.mul_lt_mul_of_pos_left (hQ'.trans_le h1) hC
    have lt : 2*P < L^2 := Nat.lt_of_mul_lt_mul_left (a := g) (by omega)
    let D := L^2-2*P
    have hd : 0 < D := by omega
    have hr : g*D+C*Q = C*(d*M) := by
      rw [show L^2 = 2*P+D by omega, mul_add g] at h0
      omega
    have a := Nat.mul_lt_mul_of_pos_right hg hd
    have b : 2*D*M < d*M := by
      apply Nat.lt_of_mul_lt_mul_left (a := C)
      linarith only [a, hr, Nat.zero_le (C*Q)]
    have b' := Nat.lt_of_mul_lt_mul_right b
    exact ⟨D, hd, by omega, by omega, hr⟩

/-- Each outer run must have a common divisor greater than two with g.
If that divisor is small, the other outer run has to absorb almost all of g. -/
private lemma endpoint_gcd {x y g M : ℕ}
    (hx : 0 < x) (hy : 0 < y)
    (h : g ∣ x*y) (he : y+s = L) (ht : t ≤ L) (hm : M^2 ≤ s*t)
    (hn : L^2 < g*M) : 3 ≤ Nat.gcd g x := by
  by_contra! e
  have d := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  have hgy := (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hx) hy) d).trans
    (Nat.mul_le_mul_right y (by omega : Nat.gcd g x ≤ 2))
  have hyt : y*t ≤ L^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) ht
  have hys : 4*y*s ≤ L^2 := by
    rw [← he]
    exact four_mul_le_sq_add y s
  have hbound : (g*M)^2 ≤ (L^2)^2 := by
    calc
      _ ≤ (2*y*M)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hgy) 2
      _ = (2*y)^2 * M^2 := mul_pow _ _ _
      _ ≤ (2*y)^2 * (s*t) := Nat.mul_le_mul_left _ hm
      _ = (4*y*s)*(y*t) := by ring
      _ ≤ _ := by rw [pow_two (L^2)]; exact Nat.mul_le_mul hys hyt
  exact (Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)).not_ge hbound

/-- The middle product determines L by nearest-integer rounding. -/
private lemma recover_length {P : ℕ} (hL : 0 < L) (h1 : L^2 < 2*P+L)
    (h2 : 2*P < L^2+L) : ((8*P).sqrt+1)/2 = L := by
  obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  subst L
  have h1' : (k+1)^2+1 ≤ 2*P+(k+1) := h1
  have h2' : 2*P+1 ≤ (k+1)^2+(k+1) := h2
  have lo : 2*k+1 ≤ (8*P).sqrt := Nat.le_sqrt.mpr (by linarith only [h1'])
  have hi : (8*P).sqrt < 2*k+3 := Nat.sqrt_lt.mpr (by linarith only [h2'])
  omega

private lemma run_identity {P d : ℕ}
    (er : r+t = L) (es : s+u = L) (ep : s*t = P)
    (ed : s = t+d ∨ t = s+d) :
    L^2+P-r*u = L*(s+t) ∧ (s+t)^2 = 4*P+d^2 := by
  subst P
  have e : L^2+s*t = L*(s+t)+r*u := by
    linear_combination s*er - L*er - r*es
  constructor
  · rw [e, Nat.add_sub_cancel]
  · rcases ed with ed | ed <;> rw [ed] <;> ring

private lemma neg_quotient {M Q A d : ℕ} (hq : 0 < Q) (hm : Q < M)
    (hd : 0 < d) (h : A+Q = d*M) :
    A/M+1 = d ∧ M-A%M = Q := by
  have e : A = (d-1)*M + (M-Q) := by
    have lo := Nat.mul_le_mul_right M (show 1 ≤ d by omega)
    rw [one_mul] at lo
    rw [Nat.sub_mul, one_mul]
    omega
  have hq' : M-Q < M := by omega
  rw [e, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq',
    add_comm ((d-1)*M), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq']
  omega

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 1500 in
private lemma small_table :
    ∀ b : Fin 129, ∀ M : Fin b.val, 12 ≤ M.val →
    let n := b.val * (b.val+1)
    M.val ∣ n →
    ∀ C : Fin (n / (2*M.val^2)+1), 0 < C.val →
    let g := n/M.val
    let P := M.val^2*C.val
    let L := ((8*P).sqrt+1)/2
    let D := if L^2 < 2*P then 2*P-L^2 else L^2-2*P
    let A := g*D/C.val
    let Q := if L^2 < 2*P then A%M.val else M.val-A%M.val
    let d := if L^2 < 2*P then A/M.val else A/M.val+1
    C.val ∣ g*D → 0 < Q → 11*Q < M.val →
    (L^2 + P - g*Q)^2 ≠ L^2 * (4*P+d^2) := by
  decide +kernel

set_option maxHeartbeats 700000 in
private lemma tests (h1 : H1) (h2 : H2) (b : ℕ)
    (pf : ∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b)
    (pt : ∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b + 1 = 3 * p ^ e → p ∣ 1059118675701801114400)
    (M C : ℕ) (hm : 12 ≤ M) (hmb : M < b) (hdiv : M ∣ b*(b+1))
    (hc : 0 < C) (hcb : 2*M^2*C < b*(b+1)) :
    let g := b*(b+1)/M
    let P := M^2*C
    let L := ((8*P).sqrt+1)/2
    let D := if L^2 < 2*P then 2*P-L^2 else L^2-2*P
    let A := g*D/C
    let Q := if L^2 < 2*P then A%M else M-A%M
    let d := if L^2 < 2*P then A/M else A/M+1
    let S := (L^2+P-g*Q)/L
    L < b → 0 < D → C ∣ g*D → 0 < Q → 11*Q < M → M.Coprime Q →
    (if L^2 < 2*P then 2*D ≤ d else 2*D < d) →
    3 ≤ Nat.gcd g (L - (S+d)/2) → 3 ≤ Nat.gcd g (L - (S-d)/2) →
    (L^2+P-g*Q)^2 ≠ L^2*(4*P+d^2) := by
  by_cases h : b < 129
  · have hk : C < b*(b+1)/(2*M^2)+1 := by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm]
      exact hcb.le
    have ht := small_table ⟨b, h⟩ ⟨M, hmb⟩ hm hdiv ⟨C, hk⟩ hc
    dsimp only at ht ⊢
    exact fun _ _ hd hq hq' _ _ _ _ => ht hd hq hq'
  dsimp only
  by_cases pos : (((8*(M^2*C)).sqrt+1)/2)^2 < 2*(M^2*C)
  · simp only [if_pos pos]
    exact h1 b (by omega) pf pt M C hm hmb hdiv hc hcb
  · simp only [if_neg pos]
    exact h2 b (by omega) pf pt M C hm hmb hdiv hc hcb

set_option maxHeartbeats 1500000 in
private lemma exclude_four (h1 : H1) (h2 : H2)
    (pf : ∀ p e : ℕ, p.Prime → p ^ e ∣ b * (b + 1) → p ^ e < b)
    (pt : ∀ p e : ℕ, p.Prime → 0 < e → b = 3 * p ^ e ∨ b + 1 = 3 * p ^ e → p ∣ 1059118675701801114400)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (er : r+t = L) (es : s+u = L) (hlb : L < b)
    (eq : let n := b*(b+1)
          n^2 * L^2 + s*t*(s*n+r*u) = n^2*(2*(s*t)) + s*t*(t*n)) : False := by
  let n := b*(b+1)
  let g := n.gcd (r*u)
  let M := n/g
  let Q := r*u/g
  have hn : (L+1)^2 < n := by
    dsimp only [n]
    calc
      _ ≤ b^2 := Nat.pow_le_pow_left (by omega) _
      _ < _ := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hn0 : 0 < n := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn0
  have en : n = g*M := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n (r*u))).symm
  have eq' : r*u = g*Q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n (r*u))).symm
  have cop : M.Coprime Q := Nat.coprime_div_gcd_div_gcd hg
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hn0 (Nat.gcd_dvd_left n (r*u))) hg
  have hQ : 0 < Q :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hr hu) (Nat.gcd_dvd_right n (r*u))) hg
  obtain ⟨hp, hq, lo, up⟩ := product_bounds hn hr hs ht hu er es eq
  obtain ⟨C, ep, normal⟩ := normalized hg hM cop en eq' eq
  have hC : 0 < C := by
    by_contra! h
    have e : C = 0 := by omega
    rw [e, mul_zero] at ep
    exact (Nat.mul_pos hs ht).ne' ep
  have hbig : 11*Q < M := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [en, eq'] at hq
    linarith only [hq]
  have hmg : 2*M*C < g := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    rw [ep, en] at hp
    linarith only [hp]
  have hcb : 2*M^2*C < b*(b+1) := by
    rw [mul_assoc, ← ep]
    exact hp
  have hm2 : M^2 ≤ s*t := by
    rw [ep]
    exact Nat.le_mul_of_pos_right _ hC
  have hmb : M < b := by
    by_contra! e
    have a := Nat.pow_le_pow_left e 2
    have z := Nat.mul_lt_mul_of_pos_left (show t < b by omega) hs
    have w := Nat.mul_le_mul_right b (show s ≤ b by omega)
    rw [pow_two b] at a
    omega
  have hg1 : 3 ≤ g.gcd r := endpoint_gcd hr hu (by rw [eq']; exact dvd_mul_right _ _)
    (by rw [add_comm]; exact es) (by omega : t ≤ L) hm2
    (by rw [← en]; exact (Nat.pow_le_pow_left (Nat.le_succ L) 2).trans_lt hn)
  have hg2 : 3 ≤ g.gcd u := endpoint_gcd hu hr (by rw [mul_comm, eq']; exact dvd_mul_right _ _)
    er (by omega : s ≤ L) (by rw [mul_comm t]; exact hm2)
    (by rw [← en]; exact (Nat.pow_le_pow_left (Nat.le_succ L) 2).trans_lt hn)
  have hL : 0 < L := by omega
  have hv := tests h1 h2 b pf pt M C (by omega) hmb
    (show M ∣ n by rw [en]; exact dvd_mul_left _ _) hC hcb
  dsimp only at hv
  rw [Nat.div_eq_of_eq_mul_left hM (show b*(b+1) = g*M from en), ← ep,
    recover_length hL lo up] at hv
  rcases orientations hQ hC (by omega) hmg normal with
    ⟨D, hd, hD, hdiff, gh⟩ | ⟨D, hd, hD, hdiff, gh⟩
  · have gt : L^2 < 2*(s*t) := by omega
    have div : C ∣ g*D := ⟨_, gh⟩
    have quot := Nat.div_eq_of_eq_mul_right hC gh
    have a1 : ((s-t)*M+Q)/M = s-t := by
      rw [add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (by omega), zero_add]
    have a2 : ((s-t)*M+Q)%M = Q := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨e, sq⟩ := run_identity (d := s-t) er es rfl (Or.inl (by omega))
    rw [eq'] at e
    simp only [if_pos gt, show 2*(s*t)-L^2 = D by omega, quot, a1, a2, e,
      Nat.mul_div_cancel_left _ hL] at hv
    apply hv hlb hd div hQ hbig cop (by omega)
    · rw [show L-(s+t+(s-t))/2 = u by omega]
      exact hg2
    · rw [show L-(s+t-(s-t))/2 = r by omega]
      exact hg1
    · rw [mul_pow, sq]
  · have gt : ¬ L^2 < 2*(s*t) := by omega
    have a : g*D = C*((t-s)*M-Q) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have div : C ∣ g*D := ⟨_, a⟩
    have qa : g*D/C + Q = (t-s)*M := by
      apply Nat.mul_left_cancel hC
      rw [mul_add, Nat.mul_div_cancel' div]
      exact gh
    obtain ⟨a1, a2⟩ := neg_quotient hQ (by omega) (show 0 < t-s by omega) qa
    obtain ⟨e, sq⟩ := run_identity (d := t-s) er es rfl (Or.inr (by omega))
    rw [eq'] at e
    simp only [if_neg gt, show L^2-2*(s*t) = D by omega, a1, a2, e,
      Nat.mul_div_cancel_left _ hL] at hv
    apply hv hlb hd div hQ hbig cop (by omega)
    · rw [show L-(s+t+(t-s))/2 = r by omega]
      exact hg1
    · rw [show L-(s+t-(t-s))/2 = u by omega]
      exact hg2
    · rw [mul_pow, sq]

end

theorem main : H1 → H2 → OMA.R_oeis_a256174_R1_H2_R1.H1 := by
  intro h1 h2 b hb pf pt rs hne hlen pos
  have hn := Nat.mul_pos hb (show 0 < b+1 by omega)
  match rs with
  | [] => exact False.elim (hne rfl)
  | [r] =>
    simp at pos
    simp only [List.foldr_cons, List.foldr_nil, zero_add]
    intro h
    omega
  | [r,s] =>
    simp at pos
    simp only [List.foldr_cons, List.foldr_nil, zero_add, inv_one]
    intro bal _
    exact no_two hn pos.1 pos.2 bal
  | [r,s,t] =>
    simp at pos
    simp only [List.foldr_cons, List.foldr_nil, zero_add, inv_one]
    intro bal hsmall
    have lt : s^2 < b*(b+1) := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    exact no_three hn pos.1 pos.2.1 pos.2.2 (by omega) lt
  | [r,s,t,u] =>
    simp at pos
    simp only [List.foldr_cons, List.foldr_nil, zero_add, inv_one]
    intro bal hsmall he
    obtain ⟨hr, hs, ht, hu⟩ := pos
    have er : r+t = t+r := Nat.add_comm _ _
    have es : s+u = t+r := by omega
    exact exclude_four h1 h2 pf pt hr hs ht hu er es hsmall (four_equation hn hs ht hu er es he)
  | _::_::_::_::_::_ => simp at hlen; omega

end OMA.R_oeis_a256174_R1_H2_R1_H1_R1
