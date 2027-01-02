import OMAReductions.R_oeis_a262922_R2_H2_R2_H2_R2

-- Step oeis-a262922.R2.H2.R2.H2.R2.H1
-- Credit: @gaogentleman-beep
-- Uses: #2981801, #2989174 from @0thomas.
-- The lane, shadow and recurrence lemmas are adapted from @0thomas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

/-!
# Two reset residues are impossible

One of the two gaps contains half a period without any further reset in
its interior. After a short initial segment the slopes are positive.
To use the finite states from the one-class argument we need T ∣ 15*s
over a long interval. The original proof of this divisibility required
nine tenths of a period. Here 49 percent suffices to obtain T ∣ 30*s.

First the prime-power estimates give T ∣ cycleMod*s with only a tenth
of a period left. For the four exceptional powers 7, 9, 11 and 27, a
unit centre for R ≥ 8 has a unique seed at fixed depth. Two such centres
then synchronize. For R from 4 to 7 we check all four seeds against the
common scale, using kernel-verified traces of length 250. This leaves
only a possible factor of 2 in the denominator beyond the desired 15.
Consecutive odd gcds force the slopes down, bounding the gcds by 90.
At a nearby multiple of cycleMod their parity then gives a contradiction.

This proves the two-class step only. The general case of three or more
reset classes is outside this argument.
-/

/- Original overview from the single-class proof by @0thomas
# The single reset class is impossible

Write m for the modulus, x for the value and s for its increment per
period T. The argument works without the extra restrictions on T.

* At a multiple of T the signed projection has very few possible seeds.
  An interval computation and a determinant test give T ≥ 2^180.
* Write T = U P for a prime power P. When the divisors avoid the prime,
  the shadows P x - u s near m = U u evolve by the same recurrence.
  There are only four possible shadows just after a unit center. Equal
  ones force equal increments by contraction of the next gcd word.
  A counting argument shows that T divides 15 s whenever at least
  nine tenths of a period of positive increments follows.
* Thus a long initial interval after the reset has a finite state with
  fewer than 2^150 possibilities. Agreement of two states persists.
  The gcd on each resulting line divides a small nonzero determinant,
  so the observed repetitions imply continued growth forever. This
  contradicts the constant values on the original flat lane.

Background via LTS Wiki and the merged reductions of this problem.
The origin projections and terminal divisions are related to the work
in research/a262922-terminal-divisions. All finite tests are checked
by the Lean kernel.
-/

open A262922
namespace A262922.Lower
open OMA.S_oeis_a262922

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.lean (via LTS Wiki)
theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega
end A262922.Lower

namespace A262922.Lower
open OMA.S_oeis_a262922

def Move (T R m x s y t : ℕ) : Prop :=
  (y = x+m+R ∧ t=s+T) ∨
  (∃ g : ℕ, 2 ≤ g ∧ g ∣ m ∧ g ∣ T ∧ y*g=x ∧ t*g=s ∧
    ∀ k : ℕ, (x+k*s).gcd (m+k*T) = g) ∨
  (0 < s ∧ t=0 ∧ T*x=s*m)

theorem move_of_lane {x y m s t T R : ℕ} (hm : 0 < m) (hy : 0 < y)
    (h : ∀ k : ℕ, y+k*t = if (x+k*s).gcd (m+k*T) = 1 then
      x+k*s+(m+k*T)+R else (x+k*s) / (x+k*s).gcd (m+k*T)) :
    Move T R m x s y t := by
  obtain ⟨g,hg⟩ | he := affine_lane_gcd_or_reset hy hm h
  · have h0 := h 0
    have h1 := h 1
    simp only [hg] at h0 h1
    by_cases hgo : g = 1
    · simp [hgo] at h0 h1
      exact Or.inl ⟨h0, by omega⟩
    have hgm : g ∣ m := by simpa using
      (show g ∣ m+0*T from (hg 0 ▸ Nat.gcd_dvd_right _ _))
    have hgT : g ∣ T := by
      have hh : g ∣ m + T := by simpa using
        (show g ∣ m+1*T from (hg 1 ▸ Nat.gcd_dvd_right _ _))
      exact (Nat.dvd_add_iff_right hgm).mpr hh
    have mul (k : ℕ) : (y+k*t)*g=x+k*s := by
      rw [h k, if_neg (fun e => hgo ((hg k).symm.trans e)), ← hg k, Nat.div_mul_cancel]
      exact Nat.gcd_dvd_left _ _
    have a := mul 0
    have b := mul 1
    simp only [zero_mul, add_zero, one_mul, add_mul] at a b
    have hpos := Nat.pos_of_dvd_of_pos hgm hm
    exact Or.inr (Or.inl ⟨g,by omega,hgm,hgT,a,by omega,hg⟩)
  · exact Or.inr (Or.inr he)

def Bound (T R m x s : ℕ) : Prop := (m+R)*s < T*x + 6*s + 6*T

theorem Bound.step {T R m x s y t : ℕ} (_hT : 0 < T)
    (hb : Bound T R m x s) (hs : s ≤ 6*T) (ht : t ≤ 6*T)
    (hm : Move T R m x s y t) : Bound T R (m+1) y t := by
  unfold Bound at *
  rcases hm with ⟨rfl,rfl⟩ | ⟨g,hg,_,_,rfl,rfl,_⟩ | ⟨_,rfl,_⟩
  · nlinarith only [hb,ht]
  · have he := Nat.mul_le_mul_right (6*T) hg
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le g)
    nlinarith only [hb,hs,he]
  · simp only [mul_zero]
    omega

theorem rewind {T R m x s y t J : ℕ} (_hT : 0 < T)
    (hb : Bound T R m x s) (hm : Move T R m x s y t)
    (ht : 0 < t) (ha : T*y=t*J) (hd : J+6 ≤ m+R) :
    0 < s ∧ T*x = s*J ∧ ∃ g : ℕ, 2 ≤ g ∧ g ∣ m ∧ g ∣ T ∧ t*g = s ∧ y*g=x ∧
      ∀ k : ℕ, (x+k*s).gcd (m+k*T) = g := by
  unfold Bound at hb
  rcases hm with ⟨rfl,rfl⟩ | ⟨g,hg,hgm,hgT,rfl,rfl,hlaw⟩ | ⟨_,rfl,_⟩
  · have hmul := Nat.mul_le_mul_right (s+T) hd
    exfalso
    nlinarith only [ha,hb,hmul]
  · refine ⟨Nat.mul_pos ht (by omega), ?_, g,hg,hgm,hgT,rfl,rfl,hlaw⟩
    rw [← mul_assoc, ha]
    ring
  · omega

structure Block (L T : ℕ) where
  start : ℕ
  factors : ℕ → ℕ
  nontrivial : ∀ i < L, 2 ≤ factors i
  idx : ∀ i < L, factors i ∣ start+i
  per : ∀ i < L, factors i ∣ T
  x : ℕ → ℕ
  s : ℕ → ℕ
  next_x : ∀ i < L, x (i+1)*factors i = x i
  next_s : ∀ i < L, s (i+1)*factors i = s i
  law : ∀ i < L, ∀ k : ℕ, (x i+k*s i).gcd (start+i+k*T) = factors i
  aligned : ∀ i ≤ L, T*x i = s i*(start+L)
  last_pos : 0 < s L
  scaled : s L*(∏ i ∈ Finset.range L, factors i) ≤ 6*T
  cost : (∏ i ∈ Finset.range L, factors i) ≤ 6*T

theorem block_of_reset {T R M L : ℕ} {x s : ℕ → ℕ} (hT : 0 < T)
    (hs : ∀ i, s i ≤ 6*T)
    (hb : ∀ i, Bound T R (M+i) (x i) (s i))
    (hm : ∀ i, Move T R (M+i) (x i) (s i) (x (i+1)) (s (i+1)))
    (ht : 0 < s L) (ha : T*x L = s L*(M+L)) (hd : L+6 ≤ R) :
    Nonempty (Block L T) := by
  have hh (i : ℕ) (hi : i ≤ L) : 0 < s i ∧ T*x i = s i*(M+L) := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨ht,ha⟩
    | of_succ i hi ih =>
      have h := rewind hT (hb i) (hm i) ih.1 ih.2 (by omega)
      exact ⟨h.1,h.2.1⟩
  have hdv (i : ℕ) : ∃ g : ℕ, i < L → 2 ≤ g ∧ g ∣ M+i ∧ g ∣ T ∧ s (i+1)*g=s i ∧
      x (i+1)*g=x i ∧ ∀ k : ℕ, (x i+k*s i).gcd (M+i+k*T) = g := by
    by_cases h : i < L
    · have h' := hh (i+1) h
      obtain ⟨g,hg⟩ := (rewind hT (hb i) (hm i) h'.1 h'.2 (by omega)).2.2
      exact ⟨g,fun _ => hg⟩
    · exact ⟨1,fun hi => (h hi).elim⟩
  choose g hg using hdv
  have prod (i : ℕ) (hi : i ≤ L) : s i*(∏ k ∈ Finset.range i, g k) = s 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.prod_range_succ, Nat.mul_comm _ (g i), ← mul_assoc, (hg i hi).2.2.2.1]
      exact ih (by omega)
  refine ⟨⟨M,g,fun i hi => (hg i hi).1,fun i hi => (hg i hi).2.1,
    fun i hi => (hg i hi).2.2.1, x, s,
    fun i hi => (hg i hi).2.2.2.2.1, fun i hi => (hg i hi).2.2.2.1,
    fun i hi => (hg i hi).2.2.2.2.2, fun i hi => (hh i hi).2, ht,
    (prod L le_rfl).le.trans (hs 0), ?_⟩⟩
  exact (Nat.le_mul_of_pos_left _ ht).trans ((prod L le_rfl).le.trans (hs 0))

end A262922.Lower

namespace A262922.Lower
open OMA.S_oeis_a262922

def Law (T R m x s y t : ℕ) : Prop :=
  ∀ k : ℕ, y+k*t = if (x+k*s).gcd (m+k*T) = 1 then
    x+k*s+(m+k*T)+R else (x+k*s) / (x+k*s).gcd (m+k*T)

theorem Law.move {T R m x s y t : ℕ} (h : Law T R m x s y t)
    (hm : 0 < m) (hy : 0 < y) : Move T R m x s y t := move_of_lane hm hy h

/-- A reset at distance d before a period multiple returns at most 6d. -/
theorem reset_return {T R m d x s y : ℕ} (hT : 0 < T) (hm : 0 < m) (hd : 0 < d)
    (hb : T ∣ m+d) (hs : 0 < s) (h6 : s ≤ 6*T) (he : T*x=s*m)
    (law : Law T R m x s y 0) : y ≤ 6*d := by
  have hdiv : T ∣ s*d := by
    have h := dvd_mul_of_dvd_right hb s
    rw [Nat.mul_add,← he] at h
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr h
  obtain ⟨v,hv⟩ := hdiv
  have hvp : 0 < v := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at hv
    exact (Nat.mul_pos hs hd).ne' hv)
  have hv6 : v ≤ 6*d := by
    apply Nat.le_of_mul_le_mul_left _ hT
    rw [← hv]
    exact (Nat.mul_le_mul_right d h6).trans (le_of_eq (by ring))
  let k := y+1
  let a := x+k*s
  let b := m+k*T
  have hb' : 0 < b := by unfold b; omega
  have ha : y < a := by
    have := Nat.le_mul_of_pos_right k hs
    dsimp [a,k] at *
    omega
  have hl := law k
  rw [mul_zero,add_zero] at hl
  change y = if a.gcd b = 1 then a+b+R else a / a.gcd b at hl
  have hy : y=a/a.gcd b := by split at hl <;> omega
  have hrel : d*a=v*b := by
    apply Nat.eq_of_mul_eq_mul_left hT
    unfold a b
    calc
      _ = d*(T*x) + k*T*(s*d) := by ring
      _ = _ := by rw [he, ← Nat.mul_assoc T v, ← hv]; ring
  have hga := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hgb := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hgp := Nat.gcd_pos_of_pos_right a hb'
  have hc := Nat.coprime_div_gcd_div_gcd hgp
  have hz : a/a.gcd b ∣ v * (b/a.gcd b) := by
    have hh : d*(a/a.gcd b) = v*(b/a.gcd b) := by
      apply Nat.eq_of_mul_eq_mul_right hgp
      rw [Nat.mul_assoc,hga,Nat.mul_assoc,hgb,hrel]
    rw [← hh]
    exact dvd_mul_left _ _
  rw [hy]
  exact (Nat.le_of_dvd hvp (hc.dvd_of_dvd_mul_right hz)).trans hv6

def Upper (T R B m x s : ℕ) : Prop :=
  T*x ≤ (B+R+6)*s + 6*T*(B-m+1)

theorem Upper.step {T R B m x s y t : ℕ} (h : Upper T R B m x s) (hT : 0 < T)
    (hm : 0 < m) (hle : m < B) (hB : T ∣ B) (h6 : s ≤ 6*T)
    (hy : 0 < y) (law : Law T R m x s y t) : Upper T R B (m+1) y t := by
  unfold Upper at *
  let d := B-(m+1)
  have hd : B-m=d+1 := by dsimp [d]; omega
  change T*y ≤ (B+R+6)*t + 6*T*(d+1)
  rw [hd] at h
  rcases law.move hm hy with ⟨rfl,rfl⟩ | ⟨g,hg,_,_,rfl,rfl,_⟩ | ⟨hs,rfl,he⟩
  · have := Nat.mul_le_mul_left T hle.le
    nlinarith only [this,h]
  · have hh : 6*T*(d+1+1) ≤ 6*T*(d+1)*g := by
      rw [Nat.mul_assoc (6*T) (d+1) g]
      apply Nat.mul_le_mul_left
      nlinarith
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < g)
    nlinarith only [h,hh]
  · have hb : T ∣ m+(d+1) := by rwa [show m+(d+1)=B by omega]
    have hc := reset_return hT hm (by omega) hb hs h6 he law
    simpa only [mul_zero,zero_add, show 6*T*(d+1)=T*(6*(d+1)) by ring] using
      (Nat.mul_le_mul_left T hc)

end A262922.Lower

namespace A262922.Lower
open OMA.S_oeis_a262922

structure Lanes (R T : ℕ) where
  M : ℕ
  x : ℕ → ℕ
  s : ℕ → ℕ
  mpos : 0 < M
  xpos : ∀ i, 0 < x i
  cap : ∀ i, s i ≤ 6*T
  first : s 0 = 0
  law : ∀ i, Law T R (M+i) (x i) (s i) (x (i+1)) (s (i+1))

namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

theorem step (i : ℕ) : Move T R (b.M+i) (b.x i) (b.s i) (b.x (i+1)) (b.s (i+1)) :=
  (b.law i).move (by have := b.mpos; omega) (b.xpos _)

theorem lower (hT : 0 < T) (i : ℕ) : Bound T R (b.M+i) (b.x i) (b.s i) := by
  induction i with
  | zero => unfold Bound; rw [b.first,mul_zero]; omega
  | succ i ih =>
    rw [← Nat.add_assoc]
    exact ih.step hT (b.cap i) (b.cap _) (b.step i)

theorem upper {c : ℕ} (hT : 0 < T) (hc : b.x 0 ≤ c) (hb : T ∣ b.M+c)
    (i : ℕ) (hi : i ≤ c) : Upper T R (b.M+c) (b.M+i) (b.x i) (b.s i) := by
  induction i with
  | zero =>
    unfold Upper
    rw [b.first,mul_zero,zero_add,add_zero,Nat.add_sub_cancel_left]
    have := Nat.mul_le_mul_left T hc
    nlinarith
  | succ i ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega)).step hT (by have := b.mpos; omega) (by omega) hb (b.cap _)
      (b.xpos _) (b.law i)

theorem aligned_cost {j L : ℕ} (hT : 0 < T) (hj : L ≤ j) (hL : L+6 ≤ R)
    (hs : 0 < b.s j) (ha : T*b.x j = b.s j*(b.M+j)) :
    b.s j*2^L ≤ 6*T := by
  have hc : b.s j*2^L ≤ b.s (j-L) := by
    have hb (d : ℕ) (hd : d ≤ L) :
        0 < b.s (j-d) ∧ T*b.x (j-d) = b.s (j-d)*(b.M+j) ∧
        b.s j*2^d ≤ b.s (j-d) := by
      induction d with
      | zero => simp [hs,ha]
      | succ d ih =>
        let i := j-(d+1)
        have hi : j-d=i+1 := by dsimp [i]; omega
        obtain ⟨hp,he,hc⟩ := ih (by omega)
        rw [hi] at hp he hc
        obtain ⟨hp',he',g,hg,_,_,hm,_⟩ :=
          rewind hT (b.lower hT i) (b.step i) hp he (by dsimp [i]; omega)
        refine ⟨hp',he',?_⟩
        rw [pow_succ,← Nat.mul_assoc]
        exact (Nat.mul_le_mul hc hg).trans hm.le
    exact (hb L le_rfl).2.2
  exact hc.trans (b.cap _)

def radius (R : ℕ) := 6*R+42

theorem exp_radius {r : ℕ} (hr : 16 ≤ r) : 6*radius r < 2^(r-6) := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [show r+1-6=r-6+1 by omega,pow_succ]
    unfold radius at *
    omega

/-- An isolated nonzero distance to a period multiple rules out a reset. -/
theorem off_center {j d : ℕ} (hT : 0 < T) (hR : 16 ≤ R) (hj : R-6 ≤ j)
    (hd : 0 < d) (hsmall : d ≤ radius R)
    (hdiv : T ∣ b.M+j+d ∨ T ∣ b.M+j-d ∧ d ≤ b.M+j)
    (hs : 0 < b.s j) : 0 < b.s (j+1) := by
  by_contra! h
  have he : T*b.x j = b.s j*(b.M+j) := by
    rcases b.step j with ⟨_,h'⟩ | ⟨g,_,_,_,_,h',_⟩ | ⟨_,_,h'⟩
    · omega
    · rw [show b.s (j+1)=0 by omega,zero_mul] at h'
      omega
    · exact h'
  have hv : T ∣ b.s j*(b.M+j) := he ▸ dvd_mul_right _ _
  have hx : T ∣ b.s j*d := by
    rcases hdiv with hb | ⟨hb,hle⟩
    · have h' := dvd_mul_of_dvd_right hb (b.s j)
      rw [Nat.mul_add] at h'
      exact (Nat.dvd_add_iff_right hv).mpr h'
    · have h' := dvd_mul_of_dvd_right hb (b.s j)
      apply (Nat.dvd_add_iff_right h').mpr
      rw [← Nat.mul_add,Nat.sub_add_cancel hle]
      exact hv
  have h1 := Nat.le_of_dvd (Nat.mul_pos hs hd) hx
  have h2 := b.aligned_cost hT hj (by omega) hs he
  have h3 := Nat.mul_lt_mul_of_pos_left (exp_radius hR) hs
  have h4 := Nat.mul_le_mul_left (b.s j) hsmall
  nlinarith only [h1,h2,h3,h4]

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

/-- The last update before a period multiple adds. -/
theorem before {j : ℕ} (hT : 0 < T) (hR : 16 ≤ R) (hj : R-6 ≤ j)
    (hb : T ∣ b.M+j+1) :
    b.x (j+1) = b.x j + (b.M+j) + R ∧ b.s (j+1) = b.s j + T := by
  rcases b.step j with hh | ⟨g,hg,hm,ht,_⟩ | ⟨hs,hz,_⟩
  · exact hh
  · have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hm).mpr (ht.trans hb))
    omega
  · have hp := b.off_center hT hR hj (d:=1) (by decide) (by unfold radius; omega) (Or.inl hb) hs
    omega

/-- At the center the exact gcd is the signed intercept. -/
theorem center {c : ℕ} (hT : 0 < T) (hR : 16 ≤ R) (hc : R+b.x 0 ≤ c)
    (hb : T ∣ b.M+c) :
    ∃ g, 2 ≤ g ∧ g ≤ radius R ∧ b.s (c+1)*g=b.s c ∧
      0 < b.s (c+1) ∧ (R-7)*b.s (c+1)<T ∧ T ≤ (R+12)*b.s (c+1) ∧
      ∃ w, b.M+c=T*w ∧ b.x (c+1)=w*b.s (c+1)+1 := by
  obtain ⟨j,hj⟩ : ∃ j, c=j+1 := ⟨c-1, by omega⟩
  have hh : T ∣ b.M+j+1 := by rwa [show b.M+j+1=b.M+c by omega]
  have hbef := b.before hT hR (by omega) hh
  have he : T ≤ b.s c := by rw [hj,hbef.2]; omega
  have hl : (b.M+c+(R-7))*b.s c < T*b.x c := by
    have hu := b.lower hT j
    unfold Bound at hu
    rw [hj, hbef.1, hbef.2]
    have heq : R-7+7=R := by omega
    have := congrArg (fun r => r*(b.s j+T)) heq
    nlinarith only [this,hu]
  have hup := b.upper hT (by omega : b.x 0 ≤ c) hb c le_rfl
  unfold Upper at hup
  rw [Nat.sub_self] at hup
  obtain ⟨w,hw⟩ := hb
  have hx : w*b.s c < b.x c := by
    rw [hw] at hl
    apply Nat.lt_of_mul_lt_mul_left (a:=T)
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ (R-7))).trans_lt hl
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hx.le
  have hzlo : (R-7)*b.s c < T*z := by
    rw [hw,hz] at hl
    nlinarith only [hl]
  have hzhi : T*z ≤ (R+12)*b.s c := by
    rw [hw,hz] at hup
    nlinarith only [hup,he]
  have h2 : 2 ≤ z := by
    have h := Nat.mul_le_mul (by omega : 2 ≤ R-7) he
    by_contra! h'
    have h'' := Nat.mul_le_mul_left T (by omega : z ≤ 1)
    omega
  have hrad : z ≤ radius R := by
    have h := b.cap c
    apply Nat.le_of_mul_le_mul_left _ hT
    unfold radius
    rw [hw,hz] at hup
    have h' := Nat.mul_le_mul_left (R+6) h
    nlinarith only [hup,h']
  have hk : ∃ k, z ∣ (w+k) := by
    refine ⟨(w+1)*z-w,?_⟩
    rw [Nat.add_sub_of_le (by have := Nat.le_mul_of_pos_right (w+1) (by omega : 0 < z); omega)]
    exact dvd_mul_left _ _
  obtain ⟨k,hk⟩ := hk
  let m := b.M+c
  have hd : z ∣ (b.x c+k*b.s c).gcd (m+k*T) := by
    apply Nat.dvd_gcd
    · rw [hz,show w*b.s c+z+k*b.s c=(w+k)*b.s c+z by ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_left hk _) (dvd_refl _)
    · unfold m
      rw [hw, show T*w+k*T=T*(w+k) by ring]
      exact dvd_mul_of_dvd_right hk _
  rcases b.step c with ⟨hv,hs⟩ | ⟨g,_,_,_,hx',hs,law⟩ | ⟨_,_,ha⟩
  · have hh' := (b.law c) k
    change b.x (c+1)+k*b.s (c+1) =
      if (b.x c+k*b.s c).gcd (m+k*T) = 1 then _ else _ at hh'
    have hg : (b.x c+k*b.s c).gcd (m+k*T) ≠ 1 :=
      fun eg => (by have := Nat.eq_one_of_dvd_one (eg ▸ hd); omega)
    rw [if_neg hg] at hh'
    have hval := Nat.div_le_self (b.x c+k*b.s c) ((b.x c+k*b.s c).gcd (m+k*T))
    rw [hs,hv] at hh'
    have := b.mpos
    nlinarith
  · unfold m at hd
    rw [law k] at hd
    have hz' : g ∣ z := by
      have hgd : g ∣ b.x c := ⟨b.x (c+1),by rw [Nat.mul_comm]; exact hx'.symm⟩
      have hgs : g ∣ b.s c := ⟨b.s (c+1),by rw [Nat.mul_comm]; exact hs.symm⟩
      rw [hz] at hgd
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hgs w)).mpr hgd
    have hgz := Nat.dvd_antisymm hz' hd
    subst g
    refine ⟨z,h2,hrad,hs,?_,?_,?_,?_⟩
    · by_contra! h
      rw [show b.s (c+1)=0 by omega,zero_mul] at hs
      omega
    · rw [← hs,← Nat.mul_assoc] at hzlo
      exact Nat.lt_of_mul_lt_mul_right hzlo
    · rw [← hs,← Nat.mul_assoc] at hzhi
      exact Nat.le_of_mul_le_mul_right hzhi (by omega)
    · refine ⟨w,hw,?_⟩
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < z)
      rw [hx',hz,← hs]
      ring
  · rw [hw,hz] at ha
    nlinarith only [ha,Nat.mul_pos hT (by omega : 0 < z)]

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

def price (m : ℕ) := if 2 ∣ m then 2 else if 3 ∣ m then 3 else 5

theorem price_le {m g : ℕ} (hg : 2 ≤ g) (hd : g ∣ m) : price m ≤ g := by
  unfold price
  split
  · exact hg
  · rename_i hn
    have hu : ¬2 ∣ g := fun h => hn (h.trans hd)
    split
    · omega
    · rename_i hk
      have hv : ¬3 ∣ g := fun h => hk (h.trans hd)
      omega

theorem price_six (m : ℕ) : price m * price (m+1) * price (m+2) *
    price (m+3) * price (m+4) * price (m+5) = 600 := by
  have hh (j : ℕ) : price (m+j) = price (m%6+j) := by
    unfold price
    simp only [show (2 ∣ m+j) = (2 ∣ m%6+j) by apply propext;omega,
      show (3 ∣ m+j) = (3 ∣ m%6+j) by apply propext;omega]
  have h0 := hh 0
  simp only [add_zero] at h0
  rw [h0,hh 1,hh 2,hh 3,hh 4,hh 5]
  have hx : ∀ a : Fin 6, price a.val * price (a.val+1) * price (a.val+2) *
      price (a.val+3) * price (a.val+4) * price (a.val+5) = 600 := by decide
  exact hx ⟨m%6,Nat.mod_lt _ (by decide)⟩

theorem price_many {m l : ℕ} (f : ℕ → ℕ) (g : ℕ → ℕ)
    (h : ∀ i, i < l*6 → f (i+1)*g i=f i ∧ price (m+i) ≤ g i) :
    f (l*6)*600^l ≤ f 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    let a := l*6
    have hp (i : ℕ) (hi : i < a+6) : f (i+1)*price (m+i) ≤ f i := by
      obtain ⟨he,hg⟩ := h i (by unfold a at hi;omega)
      exact (Nat.mul_le_mul_left _ hg).trans he.le
    have hc : f (a+6) * 600 ≤ f a := by
      rw [← price_six (m+a),Nat.mul_comm]
      rw [Nat.mul_assoc,Nat.mul_comm (price _ ) (f _)]
      have upd (r : ℕ) (hr : r < 6) : f (a+r+1)*price (m+a+r) ≤ f (a+r) := by
        rw [Nat.add_assoc m]
        exact hp _ (by omega)
      apply le_trans (Nat.mul_le_mul_left _ (upd 5 (by decide)))
      iterate 4
        rw [Nat.mul_assoc,Nat.mul_comm (price _) (f _)]
        apply le_trans (Nat.mul_le_mul_left _ (upd _ (by decide)))
      rw [Nat.mul_comm]
      exact hp a (by omega)
    rw [Nat.succ_mul, pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hc).trans (ih (fun i hi => h i (by omega)))

theorem price_terminal {j : ℕ} (ht : 0 < T) (hr : 126 ≤ R) (hj : R ≤ j)
    (hp : 0 < b.s j) (ha : T*b.x j=b.s j*(b.M+j)) : 2^180 ≤ T := by
  let a := j-120
  let f (n : ℕ) := b.x (a+n)
  let u (n : ℕ) := b.s (a+n)
  have he : a+120=j := by unfold a;omega
  obtain ⟨blk⟩ := block_of_reset (M:=b.M+a) (L:=120) (x:=f) (s:=u) (R:=R) ht
    (fun _ => b.cap _) (fun i => by rw [Nat.add_assoc];exact b.lower ht _)
    (fun i => by
      unfold f u
      rw [Nat.add_assoc b.M,← Nat.add_assoc a]
      exact b.step _) (by unfold u;rwa [he])
    (by unfold f u;rw [Nat.add_assoc,he];exact ha) (by omega)
  have hh := price_many (l:=20) (m:=blk.start) blk.s blk.factors (by
    intro i hi
    exact ⟨blk.next_s i hi,price_le (blk.nontrivial i hi) (blk.idx i hi)⟩)
  have hb : blk.s 0 ≤ 6*T := by
    have hh (i : ℕ) (hi : i ≤ 120) :
        blk.s i*(∏ k ∈ Finset.range i, blk.factors k)=blk.s 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Finset.prod_range_succ,Nat.mul_comm _ (blk.factors i),← Nat.mul_assoc,blk.next_s i hi]
        exact ih (by omega)
    rw [← hh 120 le_rfl]
    exact blk.scaled
  have hc : 600^20 ≤ 6*T :=
    (Nat.le_mul_of_pos_left _ blk.last_pos).trans (hh.trans hb)
  omega

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Origin

/-- On an ordinary lane, evaluate the constant gcd at a suitable lift to
recover the full gcd of the integer projected value and the offset. -/
theorem project_gcd {T w i v s d : ℕ} (hpos : 0 < v.gcd i)
    (h : ∀ k : ℕ, (w*s+v+k*s).gcd (T*w+i+k*T) = d) : d = v.gcd i := by
  have h0 := h 0
  have h1 := h 1
  simp only [zero_mul,add_zero,one_mul] at h0 h1
  have hd0 : d ∣ w*s+v := h0 ▸ Nat.gcd_dvd_left _ _
  have hd1 : d ∣ w*s+v+s := h1 ▸ Nat.gcd_dvd_left _ _
  have ht0 : d ∣ T*w+i := h0 ▸ Nat.gcd_dvd_right _ _
  have ht1 : d ∣ T*w+i+T := h1 ▸ Nat.gcd_dvd_right _ _
  have hds := (Nat.dvd_add_iff_right hd0).mpr hd1
  have hdt := (Nat.dvd_add_iff_right ht0).mpr ht1
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hds _)).mpr hd0)
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdt _)).mpr ht0)
  · let k := w*(v.gcd i)-w
    have hc : v.gcd i ∣ w+k := by
      unfold k
      rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right w hpos)]
      exact dvd_mul_left _ _
    rw [← h k]
    apply Nat.dvd_gcd
    · rw [show w*s+v+k*s=(w+k)*s+v by ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_left hc _) (Nat.gcd_dvd_left _ _)
    · rw [show T*w+i+k*T=T*(w+k)+i by ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_right hc _) (Nat.gcd_dvd_right _ _)

theorem fixed_step {T R w i v s x t : ℕ} (hpos : 0 < v.gcd i)
    (fixed : ∃ d, ∀ k : ℕ, (w*s+v+k*s).gcd (T*w+i+k*T) = d)
    (law : Law T R (T*w+i) (w*s+v) s x t) :
    (v.gcd i=1 ∧ x=w*t+(v+i+R) ∧ t=s+T) ∨
    (1 < v.gcd i ∧ x=w*t+(v/(v.gcd i)) ∧ t*v.gcd i=s) := by
  obtain ⟨d,h⟩ := fixed
  have hd := project_gcd hpos h
  subst d
  have h0 := law 0
  have h1 := law 1
  simp only [h] at h0 h1
  simp only [zero_mul,add_zero,one_mul] at h0 h1
  by_cases hg : v.gcd i=1
  · rw [if_pos hg] at h0 h1
    have hs : t=s+T := by omega
    exact Or.inl ⟨hg,by rw [h0,hs]; ring,hs⟩
  have mul (k : ℕ) : (x+k*t)*v.gcd i=w*s+v+k*s := by
    rw [law k]
    simp only [h, if_neg hg]
    apply Nat.div_mul_cancel
    rw [← h k]
    exact Nat.gcd_dvd_left _ _
  have he := mul 0
  have he' := mul 1
  simp only [zero_mul,add_zero,one_mul,add_mul] at he he'
  have hv := hpos
  have hs : t*v.gcd i=s := by omega
  refine Or.inr ⟨by omega,?_,hs⟩
  apply Nat.eq_of_mul_eq_mul_right hv
  rw [he,Nat.add_mul,Nat.mul_assoc,hs,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

end Origin
end A262922.Lower

namespace A262922.Lower.Finite

/-- Bounded existential search, including both endpoints. -/
def anyTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) || anyTo f n

theorem anyTo_of {f : ℕ → Bool} {i n : ℕ} (hi : i ≤ n) (h : f i=true) : anyTo f n=true := by
  induction n with
  | zero => rw [show i=0 by omega] at h; exact h
  | succ n ih =>
    rw [anyTo,Bool.or_eq_true]
    by_cases h' : i=n+1
    · exact Or.inl (h' ▸ h)
    · exact Or.inr (ih (by omega))

def limit (R d : ℕ) := 6*(d+6-R)+6

/-- Fuel-limited backward search from projected input -z at distance d. -/
def back (R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, d, z =>
    let j := d+1
    let ok := fun u g => decide (u < limit R j) && (Nat.gcd u j == g) && back R f j u
    (decide (z+R < j) && (Nat.gcd (z+R) j == 1)) || ok (z+R-j) 1 ||
      anyTo (fun g => decide (2 ≤ g) && ok (z*g) g) j

def backwardTest (R : ℕ) :=
  anyTo (fun z => decide (z < limit R 0) && back R 24 0 z) (limit R 0)

end A262922.Lower.Finite

namespace A262922.Lower.Finite
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem no_back : anyTo (fun r => backwardTest (r+4)) 11 = false := by decide +kernel
end A262922.Lower.Finite

namespace A262922.Lower.Finite

/-- At offset -d, the gcd at a suitable lift contains gcd(z,d). -/
theorem minus {T w m d x s z a : ℕ} (hd : 0 < d)
    (hm : m+d=T*w) (hz : x+z=w*s)
    (hg : ∀ k : ℕ, (x+k*s).gcd (m+k*T) = a) : z.gcd d ∣ a := by
  let k := w*(z.gcd d)-w
  have hc : z.gcd d ∣ w+k := by
    unfold k
    rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right w (Nat.gcd_pos_of_pos_right z hd))]
    exact dvd_mul_left _ _
  rw [← hg k]
  apply Nat.dvd_gcd
  · apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_left z d)).mpr
    rw [show x+k*s+z=(w+k)*s by rw [Nat.add_mul,← hz]; ring]
    exact dvd_mul_of_dvd_left hc _
  · apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_right z d)).mpr
    rw [show m+k*T+d=T*(w+k) by rw [Nat.mul_add,← hm]; ring]
    exact dvd_mul_of_dvd_right hc _

theorem bounded {T R w m d x s z : ℕ} (_hT : 0 < T) (hs : s ≤ 6*T)
    (h : Bound T R m x s) (hm : m+d=T*w) (hz : x+z=w*s) :
    z < limit R d := by
  have he : T*z+R*s < (d+6)*s+6*T := by
    unfold Bound at h
    have hh := congrArg (· * s) hm
    have hv := congrArg (T * ·) hz
    nlinarith only [hh,hv,h]
  unfold limit
  apply Nat.lt_of_mul_lt_mul_left (a:=T)
  have hl := Nat.mul_le_mul_right s (show d+6 ≤ (d+6-R)+R by omega)
  have hu := Nat.mul_le_mul_left (d+6-R) hs
  nlinarith only [hl,hu,he]

theorem backward {T R w : ℕ} (b : Lanes R T) (hT : 0 < T)
    {f i d z : ℕ} (hf : f ≤ i) (hm : b.M+i+d=T*w) (hz : b.x i+z=w*b.s i) :
    back R f d z = true := by
  induction f generalizing i d z with
  | zero => rfl
  | succ f ih =>
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have hd : b.M+j+(d+1)=T*w := by omega
    rw [back]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases b.step j with ⟨hx,hs⟩|⟨g,hg,hmg,hgt,hx,hs,law⟩|⟨_,hs,_⟩
    · left
      have law (k : ℕ) : (b.x j+k*b.s j).gcd (b.M+j+k*T) = 1 := by
        have hl := b.law j k
        by_contra hn
        rw [if_neg hn, hx,hs,Nat.mul_add k] at hl
        have hu := Nat.div_le_self (b.x j+k*b.s j) ((b.x j+k*b.s j).gcd (b.M+j+k*T))
        have := b.mpos
        omega
      by_cases h : z+R < d+1
      · refine Or.inl ⟨h,?_⟩
        have hsum : b.x j+(b.M+j)+(z+R)=w*(b.s j+T) := by
          rw [hx,hs] at hz
          omega
        apply Nat.eq_one_of_dvd_one
        apply minus (by omega) hd hsum
        intro k
        rw [show b.x j+(b.M+j)+k*(b.s j+T)=b.x j+k*b.s j+(b.M+j+k*T) by ring,
          Nat.gcd_add_self_left]
        exact law k
      right
      have he : b.x j+(z+R-(d+1))=w*b.s j := by
        rw [hx,hs,Nat.mul_add,Nat.mul_comm w T,← hd] at hz
        omega
      exact ⟨⟨bounded hT (b.cap j) (b.lower hT j) hd he,
        Nat.eq_one_of_dvd_one (minus (by omega) hd he law)⟩,ih (by omega) hd he⟩
    · right
      have hgd : g ∣ d+1 := (Nat.dvd_add_iff_right hmg).mpr
        (hd ▸ (show g ∣ T*w from dvd_mul_of_dvd_left hgt _))
      have he : b.x j+z*g=w*b.s j := by
        rw [← hx,← hs,← Nat.add_mul,hz,Nat.mul_assoc]
      have hge : (z*g).gcd (d+1)=g := Nat.dvd_antisymm (minus (by omega) hd he law)
        (Nat.dvd_gcd (dvd_mul_left _ _) hgd)
      apply anyTo_of (Nat.le_of_dvd (by omega) hgd)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hg,⟨bounded hT (b.cap j) (b.lower hT j) hd he,hge⟩,ih (by omega) hd he⟩
    · rw [hs,mul_zero] at hz
      have := b.xpos (j+1)
      omega

end A262922.Lower.Finite

namespace A262922.Lower.Finite

theorem aligned_quot {i v x m : ℕ} (hi : 0 < i) (hv : 0 < v) (hm : i < m)
    (he : i*x=m*v) : x.gcd m ≠ 1 ∧ x / (x.gcd m)=v / (v.gcd i) := by
  have hh : i*(x.gcd m)=m*(v.gcd i) := by
    rw [← Nat.gcd_mul_left, he, Nat.mul_comm i m,Nat.gcd_mul_left]
  have hg := Nat.gcd_pos_of_pos_left i hv
  constructor
  · intro hn
    rw [hn,mul_one] at hh
    have := Nat.le_mul_of_pos_right m hg
    omega
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hi.trans hm) hg)
    calc
      _ = i*x := by rw [← hh,Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      _ = _ := by rw [he,Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem aligned_step {T R w i v s x t : ℕ} (hT : 0 < T) (hv : 0 < v)
    (he : T*v=s*i) (law : Law T R (T*w+i) (w*s+v) s x t) :
    x=v/(v.gcd i) ∧ t=0 := by
  have hi : 0 < i := Nat.pos_of_ne_zero (by
    intro hz; rw [hz,mul_zero] at he; exact (Nat.mul_pos hT hv).ne' he)
  have hh (k : ℕ) (hk : 0 < k) : x+k*t=v/(v.gcd i) := by
    have hm : i < T*w+i+k*T := by have := Nat.mul_pos hk hT;omega
    have heq : i*(w*s+v+k*s)=(T*w+i+k*T)*v := by
      calc
        _ = (w+k)*(s*i)+i*v := by ring
        _ = _ := by rw [← he]; ring
    obtain ⟨hg,hq⟩ := aligned_quot hi hv hm heq
    rw [law k,if_neg hg,hq]
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  constructor <;> omega

theorem nonaligned {T R w i v s x t : ℕ} (hm : 0 < T*w+i)
    (hx : 0 < x) (hn : T*v ≠ s*i)
    (law : Law T R (T*w+i) (w*s+v) s x t) :
    ∃ d, ∀ k : ℕ, (w*s+v+k*s).gcd (T*w+i+k*T) = d := by
  rcases affine_lane_gcd_or_reset hx hm law with h|⟨_,_,he⟩
  · exact h
  · exact (hn (by nlinarith only [he])).elim

end A262922.Lower.Finite

namespace A262922.Lower.Finite
theorem center_positive {R T c w : ℕ} (b : Lanes R T) (hT : 0 < T)
    (hR : 4 ≤ R) (hR' : R ≤ 15) (hc : 24 ≤ c) (hb : b.M+c=T*w) :
    w*b.s c < b.x c := by
  by_contra! h
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
  have hh : b.M+c+0=T*w := by omega
  have hlim := bounded hT (b.cap c) (b.lower hT c) hh hz.symm
  have hback : backwardTest R = true := by
    apply anyTo_of hlim.le
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hlim,backward b hT hc hh hz.symm⟩
  have h' : anyTo (fun r => backwardTest (r+4)) 11=true := by
    apply anyTo_of (by omega : R-4 ≤ 11)
    rwa [Nat.sub_add_cancel hR]
  rw [no_back] at h'
  contradiction

end A262922.Lower.Finite

namespace A262922.Lower
namespace Blocks

def num (T s : ℕ) := s/(T.gcd s)
def den (T s : ℕ) := T/(T.gcd s)

theorem den_pos {T : ℕ} (ht : 0 < T) (s : ℕ) : 0 < den T s :=
  Nat.div_pos (Nat.gcd_le_left s ht) (Nat.gcd_pos_of_pos_left s ht)

theorem den_dvd {T s : ℕ} : den T s ∣ T :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem eqn (T s : ℕ) : den T s * s = num T s * T := by
  by_cases h : T=0
  · subst T; simp [den]
  have hg := Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero h)
  apply Nat.eq_of_mul_eq_mul_left hg
  unfold den num
  rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    ← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),Nat.mul_comm T s]

/-- Error measured relative to a line through the point with abscissa
1-R and ordinate 1. This normalization keeps all state coordinates natural. -/
def Good (K T R m x s : ℕ) :=
  0 < s ∧ K ≤ den T s ∧ T*x ≤ (m+R-1)*s+T

end Blocks
end A262922.Lower

namespace A262922.Lower
namespace Lanes
open Blocks
variable {R T : ℕ} (b : Lanes R T)

theorem signed_first {c w : ℕ} (hT : 0 < T) (hR : 4 ≤ R)
    (hc : 24+R+b.x 0 ≤ c) (hb : b.M+c=T*w) :
    ∃ v, (v=1 ∨ (R ≤ 15 ∧ v=R+1)) ∧ b.x (c+1)=w*b.s (c+1)+v := by
  by_cases h : 16 ≤ R
  · obtain ⟨_,_,_,_,_,_,_,w',hw,hx⟩ := b.center hT h (by omega : R+b.x 0 ≤ c) ⟨w,hb⟩
    rw [hb] at hw
    rw [← Nat.eq_of_mul_eq_mul_left hT hw] at hx
    exact ⟨1,Or.inl rfl,hx⟩
  have hp := Finite.center_positive b hT hR (by omega) (by omega : 24 ≤ c) hb
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hp.le
  have hpos : 0 < z := by omega
  have hl : Law T R (T*w+0) (w*b.s c+z) (b.s c) (b.x (c+1)) (b.s (c+1)) := by
    simpa only [add_zero,hb,hz] using b.law c
  have hna : T*z ≠ b.s c*0 := by rw [mul_zero]; exact (Nat.mul_pos hT hpos).ne'
  have he := Origin.fixed_step (Nat.gcd_pos_of_pos_left 0 hpos)
      (Finite.nonaligned (by omega) (b.xpos _) hna hl) hl
  simp only [Nat.gcd_zero_right,add_zero] at he
  rcases he with ⟨hg,hx,_⟩|⟨_,hx,_⟩
  · rw [hg,Nat.add_comm 1] at hx
    exact ⟨_,Or.inr ⟨by omega,rfl⟩,hx⟩
  · rw [Nat.div_self hpos] at hx
    exact ⟨_,Or.inl rfl,hx⟩

end Lanes
end A262922.Lower

namespace A262922.Lower.Large
open Blocks A262922.Lower.Finite

/-- Accelerated Stern-Brocot search. The checker below verifies its output
by determinants, independently of how the candidates were found. -/
def seek (K l h Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1,a,b,c,d =>
    if K ≤ b+d then decide (a*Q < l*b ∧ h*d < Q*c ∧ c*b=a*d+1)
    else if h*(b+d) < Q*(a+c) then
      let k := (Q*c-h*d-1)/(h*b-Q*a)
      seek K l h Q f a b (c+k*a) (d+k*b)
    else
      let k := (l*b-Q*a-1)/(Q*c-l*d)
      seek K l h Q f (a+k*c) (b+k*d) c d

theorem seek_sound {K l h Q x y a b c d f : ℕ}
    (_hQ : 0 < Q) (hy : 0 < y)
    (hl : l*y ≤ Q*x) (hh : Q*x ≤ h*y)
    (ht : seek K l h Q f a b c d = true) : K ≤ y := by
  induction f generalizing a b c d with
  | zero => contradiction
  | succ f ih =>
    rw [seek] at ht
    split at ht
    · obtain ⟨hl',hu',hdet⟩ := of_decide_eq_true ht
      have hlo : a*y < x*b := by
        apply Nat.lt_of_mul_lt_mul_left (a:=Q)
        nlinarith only [Nat.mul_lt_mul_of_pos_right hl' hy,Nat.mul_le_mul_right b hl]
      have hhi : x*d < c*y := by
        apply Nat.lt_of_mul_lt_mul_left (a:=Q)
        nlinarith only [Nat.mul_lt_mul_of_pos_right hu' hy,Nat.mul_le_mul_right d hh]
      have h1 := Nat.mul_le_mul_right d (show a*y+1 ≤ x*b from hlo)
      have h2 := Nat.mul_le_mul_right b (show x*d+1 ≤ c*y from hhi)
      have h3 := congrArg (· * y) hdet
      nlinarith only [h1,h2,h3,‹K ≤ b+d›]
    split at ht <;> exact ih ht

/-- Follow *all* signed paths compatible with an interval of slopes.
A possible reset splits the interval. Its output is known exactly. -/
def travel (K R : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,y,l,h,Q => decide (0 < l ∧ Q*y ≤ (i+R-1)*l+Q) &&
                    seek K l h Q 400 0 1 1 0
  | f+1,i,y,l,h,Q =>
    if 6*Q < l then true else
    let g := Nat.gcd y i
    let reset := l*i ≤ Q*y ∧ Q*y ≤ h*i
    (if reset then travel K R f (i+1) (y/g) 0 0 1 else true) &&
    (if reset ∧ l=h then true else
     if g=1 then travel K R f (i+1) (y+i+R) (l+Q) (h+Q) Q
     else travel K R f (i+1) (y/g) l h (Q*g))

def check (R : ℕ) := travel (2^180) R 503 1 1 0 6 1 &&
  if R ≤ 15 then travel (2^180) R 503 1 (R+1) 0 6 1 else true

def batch (k : ℕ) : ℕ → Bool
  | 0 => check k
  | n+1 => check (k+(n+1)) && batch k n

theorem batch_each {k n : ℕ} (ht : batch k n = true) (R : ℕ) (hl : k ≤ R) (hu : R ≤ k+n) :
    check R = true := by
  induction n with
  | zero => rwa [show R=k by omega]
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at ht
    by_cases h : R=k+(n+1)
    · rw [h];exact ht.1
    exact ih ht.2 (by omega)

theorem travel_correct {R T c w K : ℕ} (b : Lanes R T) (ht : 0 < T) (hc : b.M+c=T*w)
    {i y l h Q f : ℕ} (hi : 0 < i) (hq : 0 < Q) (hy : 0 < y)
    (hx : b.x (c+i)=w*b.s (c+i)+y)
    (hl : l*T ≤ Q*b.s (c+i)) (hh : Q*b.s (c+i) ≤ h*T)
    (hv : travel K R f i y l h Q = true) :
    Good K T R (b.M+(c+(i+f))) (b.x (c+(i+f))) (b.s (c+(i+f))) := by
  induction f generalizing i y l h Q with
  | zero =>
    simp only [travel,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hs : 0 < b.s (c+i) := Nat.pos_of_ne_zero (by
      intro he;rw [he,mul_zero] at hl;have := Nat.mul_pos hv.1.1 ht;omega)
    refine ⟨hs,?_,?_⟩
    · rw [Nat.add_zero i]
      apply seek_sound (x:=num T (b.s (c+i))) hq (den_pos ht _) _ _ hv.2
      · apply Nat.le_of_mul_le_mul_right _ ht
        rw [Nat.mul_assoc Q,← eqn]
        nlinarith only [Nat.mul_le_mul_right (den T (b.s (c+i))) hl]
      · apply Nat.le_of_mul_le_mul_right _ ht
        rw [Nat.mul_assoc Q,← eqn]
        nlinarith only [Nat.mul_le_mul_right (den T (b.s (c+i))) hh]
    · have h1 := Nat.mul_le_mul_right T hv.1.2
      have h2 := Nat.mul_le_mul_left (i+R-1) hl
      have he : b.M+(c+(i+0))+R-1=T*w+(i+R-1) := by omega
      rw [he,add_zero,hx]
      apply Nat.le_of_mul_le_mul_left _ hq
      nlinarith only [h1,h2]
  | succ f ih =>
    rw [travel] at hv
    have hn : ¬ 6*Q < l := by
      intro he
      have he' := Nat.mul_lt_mul_of_pos_right he ht
      have hu := hl.trans (Nat.mul_le_mul_left Q (b.cap _))
      nlinarith only [he',hu]
    rw [if_neg hn] at hv
    simp only [Bool.and_eq_true] at hv
    have law := b.law (c+i)
    rw [← Nat.add_assoc b.M, hc, hx, Nat.add_assoc c i] at law
    rw [show i+(f+1)=i+1+f by omega]
    by_cases ha : T*y=b.s (c+i)*i
    · have hr : l*i ≤ Q*y ∧ Q*y ≤ h*i := by
        constructor
        · apply Nat.le_of_mul_le_mul_right _ ht
          nlinarith only [Nat.mul_le_mul_right i hl,congrArg (Q * ·) ha]
        · apply Nat.le_of_mul_le_mul_right _ ht
          nlinarith only [Nat.mul_le_mul_right i hh,congrArg (Q * ·) ha]
      have hv' := hv.1
      rw [if_pos hr] at hv'
      obtain ⟨he,hz⟩ := aligned_step ht hy ha law
      have hp := b.xpos (c+(i+1))
      rw [he] at hp
      apply ih (by omega) one_pos hp _ _ _ hv'
      · rw [hz,mul_zero,zero_add,he]
      · simp
      · simp [hz]
    · have hr : ¬ ((l*i ≤ Q*y ∧ Q*y ≤ h*i) ∧ l=h) := by
        rintro ⟨⟨h1,h2⟩,rfl⟩
        apply ha
        apply Nat.eq_of_mul_eq_mul_left hq
        have h3 := Nat.le_antisymm h1 h2
        have h4 := Nat.le_antisymm hl hh
        nlinarith only [congrArg (T * ·) h3,congrArg (· * i) h4]
      have hv' := hv.2
      rw [if_neg hr] at hv'
      rcases Origin.fixed_step (Nat.gcd_pos_of_pos_left i hy)
        (nonaligned (by omega) (b.xpos _) ha law) law with ⟨hg,he,hs⟩|⟨hg,he,hs⟩
      · rw [if_pos hg] at hv'
        apply ih (by omega) hq (by omega) he _ _ hv'
        · rw [hs,Nat.add_mul,Nat.mul_add];omega
        · rw [hs,Nat.add_mul,Nat.mul_add];omega
      · rw [if_neg (by omega : y.gcd i ≠ 1)] at hv'
        have hgp := Nat.gcd_pos_of_pos_left i hy
        apply ih (by omega) (Nat.mul_pos hq hgp)
          (Nat.div_pos (Nat.gcd_le_left i hy) hgp) he _ _ hv'
        · rw [Nat.mul_assoc,Nat.mul_comm (y.gcd i),hs];exact hl
        · rw [Nat.mul_assoc,Nat.mul_comm (y.gcd i),hs];exact hh

theorem huge_of_check {R T : ℕ} (b : Lanes R T) (ht : 0 < T) (hr : 4 ≤ R)
    (hc : check R=true) : 2^180 ≤ T := by
  let w := b.M+24+R+b.x 0
  let c := T*w-b.M
  have hw : w ≤ T*w := Nat.le_mul_of_pos_left _ ht
  have hbig : 24+R+b.x 0 ≤ c := by unfold c; unfold w at *;omega
  have hb : b.M+c=T*w := by unfold c;unfold w at *;omega
  obtain ⟨v,hv,hx⟩ := b.signed_first ht hr hbig hb
  rw [check,Bool.and_eq_true] at hc
  have hh : travel (2^180) R 503 1 v 0 6 1=true := by
    rcases hv with rfl|⟨hs,rfl⟩
    · exact hc.1
    · simpa only [if_pos hs] using hc.2
  have hp : 0 < v := by rcases hv with h|⟨_,h⟩ <;> omega
  have hg := travel_correct b ht hb one_pos one_pos hp hx (by simp) (by simpa using b.cap (c+1)) hh
  exact hg.2.1.trans (Nat.le_of_dvd ht den_dvd)

end A262922.Lower.Large

namespace A262922.Lower
namespace Lanes
open Blocks
variable {R T : ℕ} (b : Lanes R T)

def g (j : ℕ) := (b.x j).gcd (b.M+j)
theorem gpos (j : ℕ) : 0 < b.g j :=
  Nat.gcd_pos_of_pos_left _ (b.xpos j)

theorem gfix (j : ℕ) (hj : 0 < b.s (j+1)) (k : ℕ) :
    (b.x j+k*b.s j).gcd (b.M+j+k*T) = b.g j := by
  obtain ⟨d,h⟩|⟨_,h,_⟩ := affine_lane_gcd_or_reset (b.xpos (j+1))
    (show 0 < b.M+j by have := b.mpos;omega) (b.law j)
  · have hh := h 0
    simp only [zero_mul,add_zero] at hh
    exact (h k).trans hh.symm
  · omega

theorem gper (j : ℕ) (hj : 0 < b.s (j+1)) : b.g j ∣ T := by
  have h : b.g j ∣ b.M+j+1*T := by rw [← b.gfix j hj 1]; exact Nat.gcd_dvd_right _ _
  rw [one_mul] at h
  exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right (b.x j) (b.M+j))).mpr h

theorem gupdate (j : ℕ) (hj : 0 < b.s (j+1)) :
    (b.g j = 1 ∧ b.x (j+1) = b.x j+(b.M+j)+R ∧ b.s (j+1) = b.s j + T) ∨
    (2 ≤ b.g j ∧ b.x (j+1)*b.g j = b.x j ∧ b.s (j+1)*b.g j = b.s j) := by
  rcases b.step j with ⟨hx,hs⟩ | ⟨d,hd,_,_,hx,hs,hh⟩ | ⟨_,h,_⟩
  · refine Or.inl ⟨?_,hx,hs⟩
    have hu := b.law j 0
    simp only [zero_mul,add_zero] at hu
    by_contra hn
    unfold g at hn
    rw [if_neg hn] at hu
    have := b.mpos
    have := Nat.div_le_self (b.x j) ((b.x j).gcd (b.M+j))
    omega
  · have he := hh 0
    simp only [zero_mul,add_zero] at he
    unfold g
    rw [he]
    exact Or.inr ⟨hd,hx,hs⟩
  · omega

theorem gdvd (j : ℕ) (hj : 0 < b.s (j+1)) : b.g j ∣ b.s j := by
  rcases b.gupdate j hj with ⟨h,_⟩|⟨_,_,h⟩
  · rw [h];exact one_dvd _
  · rw [← h];exact dvd_mul_left _ _

/-- Two consecutive additions at an even modulus force an even gcd two steps later. -/
theorem gpair (j : ℕ) (hj : 0 < b.s (j+1)) (hk : 0 < b.s (j+1+1))
    (he : 2 ∣ b.M+j) (h1 : b.g j = 1) (h2 : b.g (j+1) = 1) :
    2 ∣ b.g (j+2) := by
  have ho : ¬2 ∣ b.x j := by
    intro ht
    have hd : 2 ∣ b.g j := Nat.dvd_gcd ht he
    omega
  have hu := (b.gupdate j hj).resolve_right (by rintro ⟨h,_⟩;omega)
  have hv := (b.gupdate (j+1) hk).resolve_right (by rintro ⟨h,_⟩;omega)
  have hh : b.x (j+2)=b.x j+(b.M+j)+R+(b.M+(j+1))+R := by rw [hv.2.1,hu.2.1]
  exact Nat.dvd_gcd (by rw [hh];omega) (by omega)

/-- A positive interval with unchanged gcd word fixes the initial
increment if it is sufficiently long. -/
theorem same_slope (i j k : ℕ)
    (hi : ∀ a, a ≤ 4*k → 0 < b.s (i+a))
    (hj : ∀ a, a ≤ 4*k → 0 < b.s (j+a))
    (he : ∀ a, a < 4*k → b.g (i+a)=b.g (j+a))
    (hsmall : 6*T < 2^k) : b.s i = b.s j := by
  have scale (a : ℕ) (ha : a < 4*k) :
      (b.s (i+a) : ℤ)-b.s (j+a) =
        b.g (i+a)*((b.s (i+(a+1)):ℤ)-b.s (j+(a+1))) := by
    have u := b.gupdate (i+a) (by rw [Nat.add_assoc];exact hi _ ha)
    have v := b.gupdate (j+a) (by rw [Nat.add_assoc];exact hj _ ha)
    rw [← he a ha] at v
    rw [← Nat.add_assoc,← Nat.add_assoc]
    rcases u with ⟨h,_,hu⟩|⟨h,_,hu⟩ <;> rcases v with ⟨h',_,hv⟩|⟨h',_,hv⟩
    · rw [h,hu,hv];push_cast;ring
    · omega
    · omega
    · rw [← hu,← hv];push_cast;ring
  have div4 (a : ℕ) (ha : a+4 ≤ 4*k) :
      2 ≤ b.g (i+a)*b.g (i+(a+1))*b.g (i+(a+2))*b.g (i+(a+3)) := by
    have ha0 := b.gpos (i+a)
    have ha1 := b.gpos (i+(a+1))
    have ha2 := b.gpos (i+(a+2))
    have ha3 := b.gpos (i+(a+3))
    by_contra! h
    have h01 := Nat.le_of_mul_le_mul_right (by
        exact (show b.g (i+a)*b.g (i+(a+1))*b.g (i+(a+2))*b.g (i+(a+3)) ≤ 1*b.g (i+(a+3)) by omega)) ha3
    have h02 := Nat.le_of_mul_le_mul_right (show b.g (i+a)*b.g (i+(a+1))*b.g (i+(a+2)) ≤ 1*b.g (i+(a+2)) by omega) ha2
    have h03 := Nat.le_of_mul_le_mul_right (show b.g (i+a)*b.g (i+(a+1)) ≤ 1*b.g (i+(a+1)) by omega) ha1
    have g0 : b.g (i+a)=1 := by omega
    rw [g0,one_mul] at h02 h01 h
    have g1 : b.g (i+(a+1))=1 := by omega
    rw [g1,one_mul] at h01 h
    have g2 : b.g (i+(a+2))=1 := by omega
    rw [g2,one_mul] at h
    have g3 : b.g (i+(a+3))=1 := by omega
    by_cases hz : 2 ∣ b.M+(i+a)
    · have hq := b.gpair (i+a) (by rw [Nat.add_assoc];exact hi _ (by omega))
        (by rw [Nat.add_assoc, Nat.add_assoc i];exact hi _ (by omega)) hz
        (by omega) (by rw [Nat.add_assoc];omega)
      rw [Nat.add_assoc] at hq
      omega
    · have hq := b.gpair (i+(a+1)) (by rw [Nat.add_assoc];exact hi _ (by omega))
        (by rw [Nat.add_assoc, Nat.add_assoc i];exact hi _ (by omega)) (by omega)
        g1 (by rw [Nat.add_assoc];exact g2)
      rw [Nat.add_assoc,show a+1+2=a+3 by omega,g3] at hq
      omega
  have est (l : ℕ) (hl : l ≤ k) :
      2^l * ((b.s (i+4*l):ℤ)-b.s (j+4*l)).natAbs ≤ ((b.s i:ℤ)-b.s j).natAbs := by
    induction l with
    | zero => simp
    | succ l ih =>
      let a := 4*l
      have ha : a+4 ≤ 4*k := by unfold a;omega
      have hu := scale a (by omega)
      rw [scale (a+1) (by omega),scale (a+2) (by omega),scale (a+3) (by omega)] at hu
      simp only [← mul_assoc] at hu
      have hv := congrArg Int.natAbs hu
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at hv
      apply le_trans _ (ih (by omega))
      rw [show 4*(l+1)=a+4 by unfold a;omega,pow_succ,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [show 4*l=a from rfl,hv]
      exact Nat.mul_le_mul_right _ (div4 a ha)
  have hbound := est k le_rfl
  have hlast : b.s (i+4*k)=b.s (j+4*k) := by
    by_contra hn
    have hd : 0 < ((b.s (i+4*k):ℤ)-b.s (j+4*k)).natAbs := by omega
    have := Nat.le_mul_of_pos_right (2^k) hd
    have := b.cap i
    have := b.cap j
    omega
  by_contra hn
  have neq (a : ℕ) (ha : a ≤ 4*k) : b.s (i+a) ≠ b.s (j+a) := by
    induction a with
    | zero => exact hn
    | succ a ih =>
      intro hx
      have hh := scale a ha
      rw [hx,sub_self,mul_zero] at hh
      exact ih (by omega) (by omega)
  exact neq _ le_rfl hlast
end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

theorem shift_multiple {P d : ℕ} (hc : Nat.Coprime P d) (hdp : 0 < d) (u : ℕ) :
    ∃ k, d ∣ u+k*P := by
  by_cases hd : d=1
  · exact ⟨0,hd ▸ one_dvd _⟩
  obtain ⟨n,_,hn⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have he : P*n ≡ 1 [MOD d] := by
    unfold Nat.ModEq
    rwa [Nat.mod_eq_of_lt (by omega : 1 < d)]
  refine ⟨(d-1)*u*n,?_⟩
  have hh : u+(d-1)*u*n*P ≡ u+(d-1)*u*1 [MOD d] := by
    rw [show (d-1)*u*n*P=(d-1)*u*(P*n) by ring]
    exact (he.mul_left _).add_left _
  apply (hh.dvd_iff (dvd_refl _)).mpr
  rw [mul_one,show u+(d-1)*u=d*u by rw [Nat.sub_mul,one_mul];have := Nat.le_mul_of_pos_left u (by omega : 0 < d);omega]
  exact dvd_mul_right _ _

def shadow (P u i : ℕ) : ℤ := (P:ℤ)*b.x i-(u:ℤ)*b.s i

theorem divides_shadow {P U u i j : ℕ} (hT : T=U*P)
    (hi : b.M+i=U*u+j) (hs : 0 < b.s (i+1)) (hcop : Nat.Coprime P (b.g i)) :
    b.g i ∣ (b.shadow P u i).natAbs ∧ b.g i ∣ j := by
  have hgu := hcop.symm.dvd_of_dvd_mul_right (show b.g i ∣ U*P by rw [← hT];exact b.gper i hs)
  have hg : b.g i ∣ U*u+j := by rw [← hi];exact Nat.gcd_dvd_right _ _
  have hx : b.g i ∣ b.x i := Nat.gcd_dvd_left _ _
  refine ⟨?_,(Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hgu u)).mpr hg⟩
  have hv : (b.g i : ℤ) ∣ b.shadow P u i :=
    Dvd.dvd.sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (b.gdvd i hs)) _)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hv

theorem shadow_divides {P U u i j d : ℕ} (hT : T=U*P)
    (hi : b.M+i=U*u+j) (hs : 0 < b.s (i+1)) (hcop : Nat.Coprime P d)
    (hd : 0 < d) (hx : d ∣ (b.shadow P u i).natAbs) (hj : d ∣ j) :
    d ∣ b.g i := by
  obtain ⟨k,hk⟩ := shift_multiple hcop hd u
  rw [← b.gfix i hs k]
  apply Nat.dvd_gcd
  · apply hcop.symm.dvd_of_dvd_mul_left
    apply Int.natCast_dvd_natCast.mp
    have hh : (d : ℤ) ∣ b.shadow P u i := Int.natAbs_dvd_natAbs.mp (by simpa using hx)
    have hu : (d:ℤ) ∣ (u:ℤ)+k*P := by exact_mod_cast hk
    push_cast
    rw [show (P:ℤ)*(b.x i+k*b.s i)=b.shadow P u i + (u+k*(P:ℤ))*b.s i by unfold shadow;ring]
    exact Dvd.dvd.add hh (dvd_mul_of_dvd_left hu _)
  · rw [hi,hT,show U*u+j+k*(U*P)=U*(u+k*P)+j by ring]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hk _) hj

theorem shadow_step {P U u i j : ℕ} (hT : T=U*P) (hi : b.M+i=U*u+j)
    (hs : 0 < b.s (i+1)) :
    b.shadow P u (i+1)*b.g i = b.shadow P u i +
      if b.g i=1 then ((P*(j+R) : ℕ):ℤ) else 0 := by
  unfold shadow
  rcases b.gupdate i hs with ⟨hg,hx,he⟩ | ⟨hg,hx,he⟩
  · rw [if_pos hg,hg,hx,he,hi,show b.s i+T=b.s i+U*P from congrArg (b.s i+·) hT]
    push_cast;ring
  · rw [if_neg (by omega),← hx,← he]
    push_cast;ring

theorem shadow_sync {P U u v i j k : ℕ} (hT : T=U*P)
    (hi : b.M+i=U*u) (hj : b.M+j=U*v)
    (hs : ∀ a, a ≤ 4*k+1 → 0 < b.s (i+a+1) ∧ Nat.Coprime P (b.g (i+a)))
    (ht : ∀ a, a ≤ 4*k+1 → 0 < b.s (j+a+1) ∧ Nat.Coprime P (b.g (j+a)))
    (he : b.shadow P u (i+1) = b.shadow P v (j+1))
    (hbig : 6*T < 2^k) : b.s (i+1)=b.s (j+1) := by
  have agree (a : ℕ) (ha : a ≤ 4*k) (hh : b.shadow P u (i+1+a)=b.shadow P v (j+1+a)) :
      b.g (i+1+a)=b.g (j+1+a) := by
    have si := hs (1+a) (by omega)
    have sj := ht (1+a) (by omega)
    rw [← Nat.add_assoc] at si sj
    have hm : b.M+(i+1+a)=U*u+(1+a) := by omega
    have hn : b.M+(j+1+a)=U*v+(1+a) := by omega
    obtain ⟨h1,h2⟩ := b.divides_shadow hT hm si.1 si.2
    obtain ⟨h3,h4⟩ := b.divides_shadow hT hn sj.1 sj.2
    rw [hh] at h1
    exact Nat.dvd_antisymm (b.shadow_divides hT hn sj.1 si.2 (b.gpos _) h1 h2)
      (b.shadow_divides hT hm si.1 sj.2 (b.gpos _) (by rwa [hh]) h4)
  have word (a : ℕ) (ha : a ≤ 4*k) :
      b.shadow P u (i+1+a)=b.shadow P v (j+1+a) ∧ b.g (i+1+a)=b.g (j+1+a) := by
    induction a with
    | zero => exact ⟨he,agree 0 ha he⟩
    | succ a ih =>
      have hh : b.shadow P u (i+1+(a+1))=b.shadow P v (j+1+(a+1)) := by
        obtain ⟨hz,hg⟩ := ih (by omega)
        have si := (hs (1+a) (by omega)).1
        have sj := (ht (1+a) (by omega)).1
        rw [← Nat.add_assoc] at si sj
        have hm : b.M+(i+1+a)=U*u+(1+a) := by omega
        have hn : b.M+(j+1+a)=U*v+(1+a) := by omega
        have h1 := b.shadow_step hT hm si
        have h2 := b.shadow_step hT hn sj
        rw [hz,hg,← h2] at h1
        exact mul_right_cancel₀ (by exact_mod_cast (b.gpos _).ne' : (b.g (j+1+a):ℤ) ≠ 0) h1
      exact ⟨hh,agree (a+1) ha hh⟩
  exact b.same_slope _ _ k (fun a ha => by rw [Nat.add_right_comm];exact (hs a (by omega)).1)
    (fun a ha => by rw [Nat.add_right_comm];exact (ht a (by omega)).1)
    (fun a ha => (word a ha.le).2) hbig
end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
open Finset
variable {R T : ℕ} (b : Lanes R T)

theorem one_depth {P i : ℕ} (ht : P ∣ T) (hi : 0 < b.s (i+1))
    (hcop : Nat.Coprime P (b.g i)) :
    P.gcd (b.s (i+1))=P.gcd (b.s i) := by
  rcases b.gupdate i hi with ⟨_,_,he⟩|⟨_,_,he⟩
  · rw [he]
    obtain ⟨v,hv⟩ := ht
    rw [show b.s i+T=b.s i+v*P by rw [Nat.mul_comm v];exact congrArg (b.s i+·) hv,
        Nat.gcd_add_mul_right_right]
  · rw [← he,Nat.gcd_comm P (b.s (i+1)*b.g i),hcop.symm.gcd_mul_right_cancel,Nat.gcd_comm]

theorem shadow_depth {P u i : ℕ} (hu : Nat.Coprime P u) :
    P.gcd (b.shadow P u i).natAbs = P.gcd (b.s i) := by
  have hh (d : ℕ) (hd : d ∣ P) :
      d ∣ (b.shadow P u i).natAbs ↔ d ∣ b.s i := by
    have hc := (hu.of_dvd_left hd).dvd_mul_left (n:=b.s i)
    rw [← hc]
    have h1 : (d:ℤ) ∣ (P:ℤ)*b.x i := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
    have h2 : (d : ℤ) ∣ b.shadow P u i ↔ (d:ℤ) ∣ (u:ℤ)*b.s i := by
      unfold shadow
      constructor
      · intro h
        simpa using Dvd.dvd.sub h1 h
      · intro h
        exact Dvd.dvd.sub h1 h
    rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,h2]
    exact Int.natCast_dvd_natCast
      (m:=d) (n:=u*b.s i) |>.trans Iff.rfl
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hh _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hh _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)))

def four (P R w : ℕ) : Finset ℤ :=
   {(w:ℤ), -(w:ℤ), (w:ℤ)+P*R, -(w:ℤ)+P*R}

theorem four_card (P R w : ℕ) : (four P R w).card ≤ 4 := by
  unfold four
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

/-- At a center whose prime coordinate is a unit the scaled signed value
after the step has only four possibilities. -/
theorem four_seeds {p a P U i u : ℕ} (hp : Nat.Prime p) (hP : P=p^a)
    (ht : T=U*P) (hi : b.M+i=U*u) (hu : ¬p ∣ u)
    (hs : 0 < b.s (i+1)) (hcop : Nat.Coprime P (b.g i)) (hn : ¬P ∣ b.s i) :
    b.shadow P u (i+1) ∈ four P R (P.gcd (b.s i)) := by
  have hv : Nat.Coprime P u := hP.symm ▸ (hp.coprime_iff_not_dvd.mpr hu).pow_left a
  let z := b.shadow P u i
  let w := P.gcd z.natAbs
  have hw : w=P.gcd (b.s i) := b.shadow_depth hv
  have hpos : 0 < P := by rw [hP];exact pow_pos hp.pos _
  have hwp : 0 < w := Nat.gcd_pos_of_pos_left _ hpos
  have hwP : w ∣ P := Nat.gcd_dvd_left _ _
  have hwz : w ∣ z.natAbs := Nat.gcd_dvd_right _ _
  have hneq : w ≠ P := fun h =>
    hn (by rw [← h,hw];exact Nat.gcd_dvd_right _ _)
  have hz : 0 < z.natAbs := Nat.pos_of_ne_zero (fun e =>
    hneq (by unfold w;rw [e,Nat.gcd_zero_right]))
  have hpf : p ∣ P/w := by
    have hd : P/w ∣ p^a := hP ▸ Nat.div_dvd_of_dvd hwP
    obtain ⟨n,_,he⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hc := Nat.mul_div_cancel' hwP
    rw [he] at hc ⊢
    exact dvd_pow_self p (fun e => hneq (by rw [e,pow_zero,mul_one] at hc;exact hc))
  let d := z.natAbs/w
  have hdc : Nat.Coprime P d := by
    have hcl : Nat.Coprime (P/w) d :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left z.natAbs hpos)
    rw [hP]
    exact (hcl.of_dvd_left hpf).pow_left a
  have hdp : 0 < d := Nat.div_pos (Nat.le_of_dvd hz hwz) hwp
  have hi0 : b.M+i=U*u+0 := by omega
  have hdg : d ∣ b.g i := b.shadow_divides ht hi0 hs hdc hdp
    (Nat.div_dvd_of_dvd hwz) (dvd_zero _)
  have hgd : b.g i ∣ d := by
    have hh := (b.divides_shadow ht hi0 hs hcop).1
    rw [show d=z.natAbs/w from rfl, Nat.dvd_div_iff_mul_dvd hwz]
    exact (hcop.of_dvd_left hwP).mul_dvd_of_dvd_of_dvd hwz hh
  have hz' : z.natAbs=w*b.g i := by
    rw [← Nat.dvd_antisymm hdg hgd]
    exact (Nat.mul_div_cancel' hwz).symm
  have he := b.shadow_step ht hi0 hs
  rw [← hw]
  change b.shadow P u (i+1)*b.g i=z+_ at he
  have hg : (b.g i:ℤ) ≠ 0 := by exact_mod_cast (b.gpos i).ne'
  unfold four
  simp only [mem_insert,mem_singleton]
  split at he
  · rename_i h
    rw [h] at hz' he
    simp only [mul_one,Nat.cast_one,zero_add,Nat.cast_mul] at hz' he
    rw [he]
    rcases Int.natAbs_eq_iff.mp hz' with hv|hv
    · exact Or.inr (Or.inr (Or.inl (by rw [hv])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hv])))
  · rw [add_zero] at he
    rcases Int.natAbs_eq_iff.mp hz' with hv|hv
    · exact Or.inl (mul_right_cancel₀ hg (by rw [he,hv,Nat.cast_mul]))
    · exact Or.inr (Or.inl (mul_right_cancel₀ hg (by rw [he,hv,Nat.cast_mul,neg_mul])))

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
open Finset
variable {R T : ℕ} (b : Lanes R T)

theorem multiple_after {U : ℕ} (hU : 0 < U) (t : ℕ) :
    ∃ j u, j < U ∧ t+j=U*u := by
  let j := (U-t%U)%U
  have he : U ∣ t+j := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    show (t+(U-t%U)%U)%U=0
    rw [Nat.add_mod_mod,Nat.add_mod]
    have h := Nat.mod_lt t hU
    by_cases hz : t%U=0
    · simp [hz]
    rw [Nat.mod_eq_of_lt (by omega : U-t%U < U),Nat.add_sub_of_le h.le,Nat.mod_self]
  obtain ⟨u,hu⟩ := he
  exact ⟨j,u,Nat.mod_lt _ hU,hu⟩

theorem many_units {p c : ℕ} (hp : 0 < p) (hc : 5 ≤ c) (h : c ≤ (c-5)*p) (u : ℕ) :
    5 ≤ ((range c).filter fun a => ¬p ∣ u+a).card := by
  let f := (range c).filter fun a => p ∣ u+a
  have hh : f.card ≤ (range (c-5)).card := by
    apply Finset.card_le_card_of_injOn (fun a => a/p)
    · intro a ha
      apply mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul hp).mpr ((mem_range.mp (mem_filter.mp ha).1).trans_le h)
    · intro a ha d hd he
      have h1 := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ha).2
      have h2 := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hd).2
      have hm : a%p=d%p := Nat.ModEq.add_left_cancel' u (h1.trans h2.symm)
      change a/p=d/p at he
      have hu := Nat.div_add_mod a p
      rw [hm,he,Nat.div_add_mod] at hu
      exact hu.symm
  rw [card_range] at hh
  have ht := card_filter_add_card_filter_not (s:=range c) (fun a => p ∣ u+a)
  rw [card_range] at ht
  change ((range c).filter fun a => p ∣ u+a).card ≤ c-5 at hh
  omega

/-- Two centers with equal seeds agree in their unit parameter modulo
the full missing part of the denominator. -/
theorem center_match {P U u v i j k : ℕ} (hT : T=U*P) (hp : 0 < P)
    (hi : b.M+i=U*u) (hj : b.M+j=U*v)
    (hs : ∀ a, a ≤ 4*k+1 → 0 < b.s (i+a+1) ∧ Nat.Coprime P (b.g (i+a)))
    (ht : ∀ a, a ≤ 4*k+1 → 0 < b.s (j+a+1) ∧ Nat.Coprime P (b.g (j+a)))
    (he : b.shadow P u (i+1) = b.shadow P v (j+1))
    (hbig : 6*T < 2^k) : u ≡ v [MOD P/P.gcd (b.s (i+1))] := by
  have h := b.shadow_sync hT hi hj hs ht he hbig
  apply Nat.ModEq.cancel_left_div_gcd hp
  rw [Nat.modEq_iff_dvd]
  unfold shadow at he
  rw [← h] at he
  push_cast
  refine ⟨(b.x (j+1):ℤ)-b.x (i+1),?_⟩
  nlinarith only [he]

/-- At fixed positive depth a block avoiding p cannot contain
five suitably spaced centers and their following words. -/
theorem odd_clean {p a P U i k c L : ℕ} (hp : Nat.Prime p) (hP : P=p^a)
    (ht : T=U*P) (hu : 0 < U) (hbig : 6*T < 2^k)
    (hc : 5 ≤ c) (hcount : c ≤ (c-5)*p)
    (hd : c ≤ P/P.gcd (b.s i))
    (hs : ∀ l, l < L → 0 < b.s (i+l+1) ∧ Nat.Coprime P (b.g (i+l))) :
    L < c*U+4*k+2 := by
  by_contra! hL
  have hpos : 0 < P := by rw [hP];exact pow_pos hp.pos _
  have hw : P ∣ T := ⟨U,ht.trans (Nat.mul_comm _ _)⟩
  let w := P.gcd (b.s i)
  have he (l : ℕ) (hl : l ≤ L) : P.gcd (b.s (i+l))=w := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have hh := hs l hl
      rw [← Nat.add_assoc,b.one_depth hw hh.1 hh.2]
      exact ih (by omega)
  obtain ⟨d,u,hdU,hm⟩ := multiple_after hu (b.M+i)
  let t (j : ℕ) := i+(d+U*j)
  have tm (j : ℕ) : b.M+t j=U*(u+j) := by
    unfold t
    rw [Nat.mul_add,← hm]
    omega
  have width (j : ℕ) (hj : j<c) : d+U*j<c*U := by
    have hu := Nat.mul_le_mul_right U (show j+1 ≤ c from hj)
    rw [Nat.add_mul,one_mul,Nat.mul_comm j] at hu
    omega
  have clean (j : ℕ) (hj : j<c) (l : ℕ) (hl : l ≤ 4*k+1) :
      0 < b.s (t j+l+1) ∧ Nat.Coprime P (b.g (t j+l)) := by
    have hh := width j hj
    rw [show t j+l=i+(d+U*j+l) by unfold t;omega]
    exact hs _ (by omega)
  let S := (range c).filter fun j => ¬p ∣ u+j
  let f (j : ℕ) := b.shadow P (u+j) (t j+1)
  have hf : Set.MapsTo f ↑S ↑(four P R w) := by
    intro j hj
    obtain ⟨hr,hn⟩ := mem_filter.mp (show j ∈ S from hj)
    have hsmall := mem_range.mp hr
    have h := clean j hsmall 0 (by omega)
    have heq : P.gcd (b.s (t j))=w := he _ (by have := width j hsmall;omega)
    have hx : ¬P ∣ b.s (t j) := by
      intro hx
      rw [Nat.gcd_eq_left hx] at heq
      change c ≤ P/w at hd
      rw [← heq,Nat.div_self hpos] at hd
      omega
    change f j ∈ four P R w
    rw [← heq]
    exact b.four_seeds hp hP ht (tm j) hn h.1 h.2 hx
  have hc' : (four P R w).card < S.card :=
    lt_of_lt_of_le ((four_card _ _ _).trans_lt (by decide : 4 < 5)) (many_units hp.pos hc hcount u)
  obtain ⟨r,hr,s,hs',hne,hf'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc' hf
  have hcr := mem_range.mp (mem_filter.mp hr).1
  have hcs := mem_range.mp (mem_filter.mp hs').1
  have hmod := b.center_match ht hpos (tm r) (tm s) (clean r hcr) (clean s hcs) hf' hbig
  have hwas : P.gcd (b.s (t r+1))=w := by
    rw [show t r+1=i+(d+U*r+1) by unfold t;omega]
    exact he _ (by have := width r hcr;omega)
  rw [hwas] at hmod
  exact hne ((hmod.add_left_cancel' u).eq_of_lt_of_lt (hcr.trans_le hd) (hcs.trans_le hd))

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

/-- A run of odd gcds cannot pass the two neighbors on both sides
of a multiple of the complementary factor. -/
theorem binary_clean {P U i L : ℕ} (ht : T=U*P) (hu : 0 < U)
    (hs : ∀ l, l < L → 0 < b.s (i+l+1) ∧ Nat.Coprime P (b.g (i+l)))
    (ho : ∀ l, l < L → ¬ 2 ∣ b.g (i+l)) :
    L < U+6 := by
  by_contra! hL
  obtain ⟨d,u,hd,hm⟩ := multiple_after hu (b.M+i+2)
  have one (l : ℕ) (hl : l < L) (hh : l=d ∨ l=d+1 ∨ l=d+3 ∨ l=d+4) :
      b.g (i+l)=1 := by
    obtain ⟨hpos,hcop⟩ := hs l hl
    have hg := b.gper (i+l) hpos
    have hg : b.g (i+l) ∣ U*P := hg.trans (dvd_of_eq ht)
    have hc : b.g (i+l) ∣ b.M+i+2+d := by
      rw [hm]
      exact dvd_mul_of_dvd_left (hcop.symm.dvd_of_dvd_mul_right hg) _
    have hb : b.g (i+l) ∣ b.M+(i+l) := Nat.gcd_dvd_right _ _
    have h2 : b.g (i+l) ∣ 2 := by
      rcases hh with h|h|h|h
      · simpa only [show b.M+i+2+d-(b.M+(i+l))=2 by omega] using Nat.dvd_sub hc hb
      · exact (show b.g (i+l) ∣ 1 by
          simpa only [show b.M+i+2+d-(b.M+(i+l))=1 by omega] using Nat.dvd_sub hc hb).trans (one_dvd _)
      · exact (show b.g (i+l) ∣ 1 by
          simpa only [show b.M+(i+l)-(b.M+i+2+d)=1 by omega] using Nat.dvd_sub hb hc).trans (one_dvd _)
      · simpa only [show b.M+(i+l)-(b.M+i+2+d)=2 by omega] using Nat.dvd_sub hb hc
    exact ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_right (fun he => ho l hl (by rw [he]))
  obtain ⟨r,hr,he⟩ : ∃ r, (r=d ∨ r=d+3) ∧ 2 ∣ b.M+(i+r) := by
    by_cases h : 2 ∣ b.M+(i+d)
    · exact ⟨d,Or.inl rfl,h⟩
    · exact ⟨d+3,Or.inr rfl,by omega⟩
  apply ho (r+2) (by omega)
  rw [← Nat.add_assoc]
  apply b.gpair (i+r) (hs r (by omega)).1 _ he (one r (by omega) (by omega))
  · rw [Nat.add_assoc]
    exact one (r+1) (by omega) (by omega)
  · rw [Nat.add_assoc i]
    exact (hs (r+1) (by omega)).1

theorem depth_short {p P a i r d : ℕ} (hp : Nat.Prime p) (hP : P=p^a)
    (ha : r+d ≤ a) (hn : ¬ p^(r+1) ∣ b.s i) :
    p^d ≤ P / P.gcd (b.s i) := by
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow hp).mp
    (show P.gcd (b.s i) ∣ p^a by rw [← hP];exact Nat.gcd_dvd_left _ _)
  have hr : j ≤ r := by
    by_contra! hv
    exact hn ((pow_dvd_pow p hv).trans (hj' ▸ Nat.gcd_dvd_right P (b.s i)))
  rw [hj',Nat.le_div_iff_mul_le (pow_pos hp.pos _),← pow_add,hP]
  exact Nat.pow_le_pow_right hp.pos (by omega)

theorem propagate_miss {D i l : ℕ} (hd : D ∣ T) (hn : ¬ D ∣ b.s i)
    (hs : ∀ j, j < l → 0 < b.s (i+j+1)) :
    ¬ D ∣ b.s (i+l) := by
  induction l with
  | zero => exact hn
  | succ l ih =>
    intro h
    apply ih (fun j hj => hs j (by omega))
    rw [← Nat.add_assoc] at h
    rcases b.gupdate (i+l) (hs l (by omega)) with ⟨_,_,he⟩|⟨_,_,he⟩
    · rw [he] at h
      exact (Nat.dvd_add_iff_left hd).mpr h
    · rw [← he]
      exact dvd_mul_of_dvd_left h _

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

/-- A positive interval cannot permanently avoid a prime whose contribution
to the reduced denominator is large enough. -/
theorem hit_prime {p P a U k i r d c : ℕ} (hp : Nat.Prime p) (hP : P=p^a)
    (ht : T=U*P) (hu : 0 < U) (hbig : 6*T < 2^k)
    (hc : p=2 ∧ c=1 ∨ 5 ≤ c ∧ c ≤ (c-5)*p ∧ c ≤ p^d)
    (ha : r+d ≤ a) (hn : ¬ p^(r+1) ∣ b.s i)
    (hs : ∀ l, l < c*U+4*k+6 → 0 < b.s (i+l+1)) :
    ∃ j, j < c*U+4*k+6 ∧ p ∣ b.g (i+j) := by
  by_contra! h
  have hh (l : ℕ) (hl : l < c*U+4*k+6) :
      0 < b.s (i+l+1) ∧ Nat.Coprime P (b.g (i+l)) :=
    ⟨hs l hl,hP.symm ▸ (hp.coprime_iff_not_dvd.mpr (h l hl)).pow_left a⟩
  rcases hc with ⟨rfl,rfl⟩|⟨hc,he,hc'⟩
  · have := b.binary_clean ht hu hh h
    omega
  · have := b.odd_clean hp hP ht hu hbig hc he (hc'.trans (b.depth_short hp hP ha hn)) hh
    omega

/-- Each hit removes at least one of the powers of p remaining in
the integer increment. -/
theorem limited_slope {p P a U k i r d c L : ℕ} (hp : Nat.Prime p) (hP : P=p^a)
    (ht : T=U*P) (hu : 0 < U) (hbig : 6*T < 2^k)
    (hc : p=2 ∧ c=1 ∨ 5 ≤ c ∧ c ≤ (c-5)*p ∧ c ≤ p^d)
    (hd : 1 ≤ d) (ha : r+d ≤ a) (hn : ¬ p^(r+1) ∣ b.s i)
    (hs : ∀ l, l < L → 0 < b.s (i+l+1)) :
    L < (r+1)*(c*U+4*k+6) := by
  let C := c*U+4*k+6
  have hPt : P ∣ T := ⟨U,ht.trans (Nat.mul_comm _ _)⟩
  induction r generalizing i L with
  | zero =>
    by_contra! hL
    rw [zero_add,one_mul] at hL
    obtain ⟨j,hj,hg⟩ := b.hit_prime hp hP ht hu hbig hc ha hn
      (fun l hl => hs l (hl.trans_le hL))
    have ht' : p^(0+1) ∣ T := (pow_dvd_pow p (by omega : 0+1 ≤ a)).trans
      ((dvd_of_eq hP.symm).trans hPt)
    apply b.propagate_miss (l:=j) ht' hn (fun l hl => hs l (by omega))
    rw [pow_one]
    exact hg.trans (b.gdvd _ (hs j (by omega)))
  | succ r ih =>
    change L < (r+1+1)*C
    rw [Nat.add_mul,one_mul]
    by_cases hL : L < C
    · omega
    obtain ⟨j,hj,hg⟩ := b.hit_prime hp hP ht hu hbig hc ha hn
      (fun l hl => hs l (by change l < C at hl;omega))
    change j < C at hj
    have ht' : p^(r+1+1) ∣ T := (pow_dvd_pow p (by omega : r+1+1 ≤ a)).trans
      ((dvd_of_eq hP.symm).trans hPt)
    have hnext : ¬ p^(r+1) ∣ b.s (i+j+1) := by
      intro hx
      apply b.propagate_miss (l:=j) ht' hn (fun l hl => hs l (by omega))
      rcases b.gupdate (i+j) (hs j (by omega)) with ⟨h1,_⟩|⟨_,_,he⟩
      · have := Nat.le_of_dvd (b.gpos _) hg
        have := hp.two_le
        omega
      · rw [← he,pow_succ]
        exact Nat.mul_dvd_mul hx hg
    have hr := ih (L:=L-(j+1)) (by omega) hnext (by
      intro l hl
      rw [show i+j+1+l=i+(j+1+l) by omega]
      exact hs _ (by omega))
    change L-(j+1) < (r+1)*C at hr
    omega

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

theorem error_small (n : ℕ) (hn : 180 ≤ n) :
    100*(n+4)*(4*(n+4)+6) ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ]
    nlinarith

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

def excess (i : ℕ) := T*b.x i - (b.M+i+R)*b.s i

def noReset (i : ℕ) := ¬ (0 < b.s i ∧ b.s (i+1)=0 ∧ T*b.x i=b.s i*(b.M+i))

theorem ordinary (i : ℕ) :
    b.x (i+1) = if b.g i=1 then b.x i+(b.M+i)+R else b.x i/b.g i := by
  have h := b.law i 0
  simp only [zero_mul,add_zero] at h
  exact h

theorem no_four_units (i : ℕ) :
    ¬ (b.g i=1 ∧ b.g (i+1)=1 ∧ b.g (i+2)=1 ∧ b.g (i+3)=1) := by
  have pair (j : ℕ) (he : 2 ∣ b.M+j) (h1 : b.g j=1) (h2 : b.g (j+1)=1)
      (h3 : b.g (j+2)=1) : False := by
    have hu := odd_before h1 he
    have hv := odd_before (a:=b.x (j+2)) (m:=b.M+(j+2)) h3 (by omega)
    have h := b.ordinary j
    have hh := b.ordinary (j+1)
    rw [if_pos h1] at h
    rw [if_pos h2] at hh
    change b.x (j+2)=b.x (j+1)+(b.M+(j+1))+R at hh
    omega
  rintro ⟨h1,h2,h3,h4⟩
  by_cases he : 2 ∣ b.M+i
  · exact pair i he h1 h2 h3
  · exact pair (i+1) (by omega) h2 h3 h4

theorem excess_step {i : ℕ} (ho : b.noReset i) :
    b.excess (i+1) ≤ b.excess i ∧ (2*b.excess (i+1) ≤ b.excess i ∨ b.g i=1) := by
  unfold excess
  rcases b.step i with ⟨hx,hs⟩|⟨g,hg,_,_,hx,hs,_⟩|h
  · have hh : T*b.x (i+1) + (b.M+i+R)*b.s i ≤
        T*b.x i+(b.M+(i+1)+R)*b.s (i+1) := by
      rw [hx,hs]
      nlinarith
    refine ⟨by omega,Or.inr ?_⟩
    by_contra hn
    have h := b.ordinary i
    rw [if_neg hn] at h
    have := b.mpos
    have := Nat.div_le_self (b.x i) (b.g i)
    omega
  · have h : 2 * (T*b.x (i+1) - (b.M+(i+1)+R)*b.s (i+1)) ≤
        T*b.x i - (b.M+i+R)*b.s i := by
      apply le_trans (Nat.mul_le_mul_right _ hg)
      rw [Nat.mul_sub,← hx,← hs,show g*(T*b.x (i+1))=T*(b.x (i+1)*g) by ring]
      apply Nat.sub_le_sub_left
      nlinarith
    exact ⟨by omega,Or.inl h⟩
  · exact (ho h).elim

theorem excess_four {i : ℕ} (ho : ∀ j, j < 4 → b.noReset (i+j)) :
    2*b.excess (i+4) ≤ b.excess i := by
  have h0 := b.excess_step (ho 0 (by decide))
  have h1 := b.excess_step (ho 1 (by decide))
  have h2 := b.excess_step (ho 2 (by decide))
  have h3 := b.excess_step (ho 3 (by decide))
  have := b.no_four_units i
  simp only [Nat.add_zero] at h0
  change b.excess (i+2) ≤ b.excess (i+1) ∧ (2*b.excess (i+2) ≤ b.excess (i+1) ∨ b.g (i+1)=1) at h1
  change b.excess (i+3) ≤ b.excess (i+2) ∧ (2*b.excess (i+3) ≤ b.excess (i+2) ∨ b.g (i+2)=1) at h2
  change b.excess (i+4) ≤ b.excess (i+3) ∧ (2*b.excess (i+4) ≤ b.excess (i+3) ∨ b.g (i+3)=1) at h3
  omega

theorem excess_gone {k i : ℕ} (ht : 6*T < 2^k) (hx : b.x 0 ≤ 6*T) (hi : 8*k ≤ i)
    (ho : ∀ j, j < i → b.noReset j) :
    T*b.x i ≤ (b.M+i+R)*b.s i := by
  have h (r : ℕ) (hr : 4*r ≤ i) : 2^r*b.excess (4*r) ≤ b.excess 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (b.excess_four (fun j hj => ho _ (by omega)))).trans
        (ih (by omega))
  have h0 : b.excess (8*k)=0 := by
    have he := h (k+ k) (by omega)
    rw [pow_add,show 4*(k+k)=8*k by omega] at he
    have hl : b.excess 0 < 2^k*2^k :=
      (Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_lt_of_lt (by omega : T < 2^k)
        (lt_of_le_of_lt hx ht))
    by_contra! hne
    exact (Nat.not_le_of_lt hl) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)).trans he)
  have he (j : ℕ) (hj : 8*k ≤ j) (hj' : j ≤ i) : b.excess j=0 := by
    induction j,hj using Nat.le_induction with
    | base => exact h0
    | succ j hj ih =>
      have := (b.excess_step (ho j hj')).1
      have := ih (by omega)
      omega
  exact Nat.sub_eq_zero_iff_le.mp (he i hi le_rfl)

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

def rise (i : ℕ) := 15*b.s i/T
def lag (i : ℕ) := (b.M+i+R)*b.rise i - 15*b.x i
structure Small (i : ℕ) : Prop where
  pos : 0 < b.s i
  eq : T*b.rise i=15*b.s i
  rp : 0 < b.rise i
  rb : b.rise i ≤ 90
  balance : (b.M+i+R)*b.rise i = 15*b.x i + b.lag i
  zb : b.lag i < 630

theorem small_update {i : ℕ} (ht : 0 < T) (h : b.Small i) (h' : b.Small (i+1)) :
    b.g i ≤ 90 ∧
      (b.g i = 1 ∧ b.rise (i+1) = b.rise i + 15 ∧ b.lag (i+1) = b.lag i + b.rise (i+1) ∨
       2 ≤ b.g i ∧ b.rise (i+1)*b.g i=b.rise i ∧ b.lag (i+1)*b.g i=b.lag i + b.rise i) := by
  rcases b.gupdate i h'.pos with ⟨hg,hx,hs⟩|⟨hg,hx,hs⟩
  · have he : b.rise (i+1)=b.rise i+15 := by
      apply Nat.eq_of_mul_eq_mul_left ht
      rw [h'.eq,Nat.mul_add,h.eq,hs]
      ring
    refine ⟨by omega,Or.inl ⟨hg,he,?_⟩⟩
    have hh := h'.balance
    rw [hx,he] at hh
    rw [he]
    nlinarith only [h.balance,hh]
  · have he : b.rise (i+1)*b.g i=b.rise i := by
      apply Nat.eq_of_mul_eq_mul_left ht
      rw [← Nat.mul_assoc,h'.eq,h.eq,Nat.mul_assoc,hs]
    have hb := (Nat.le_mul_of_pos_left (b.g i) h'.rp).trans (he.le.trans h.rb)
    refine ⟨hb,Or.inr ⟨hg,he,?_⟩⟩
    have hh := congrArg (· * b.g i) h'.balance
    simp only [Nat.add_mul,Nat.mul_assoc,he,hx] at hh
    nlinarith only [h.balance,hh]

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

def cycleMod := 15 * 718766754945489455304472257065075294400

theorem cycleMod_pos : 0 < cycleMod := by decide

set_option maxHeartbeats 0 in
theorem divides_cycle {d : ℕ} (hd : 0 < d) (hd' : d ≤ 90) : 15*d ∣ cycleMod := by
  have hh : ∀ i : Fin 91, 0 < i.val → 15*i.val ∣ cycleMod := by decide +kernel
  exact hh ⟨d,Nat.lt_succ_of_le hd'⟩ hd

/-- Transport the test for an arbitrary common divisor between two inputs. -/
theorem move_divisor {r z x y m n d : ℕ} (hx : (m+R)*r=15*x+z)
    (hy : (n+R)*r=15*y+z) (hm : m ≡ n [MOD 15*d]) (hd : d ∣ x.gcd m) :
    d ∣ y.gcd n := by
  have hx' := hd.trans (Nat.gcd_dvd_left x m)
  have hm' := hd.trans (Nat.gcd_dvd_right x m)
  apply Nat.dvd_gcd _ ((hm.dvd_iff (dvd_mul_left _ _)).mp hm')
  have h := (hm.add_right R).mul_right r
  rw [hx,hy] at h
  have hh : 15*x ≡ 15*y [MOD 15*d] := h.add_right_cancel' z
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 15)
    ((hh.dvd_iff dvd_rfl).mp (Nat.mul_dvd_mul_left _ hx'))

def Twin (i j : ℕ) := i ≡ j [MOD cycleMod] ∧ b.rise i=b.rise j ∧ b.lag i=b.lag j

theorem twin_step {i j : ℕ} (ht : 0 < T)
    (hi : b.Small i) (hj : b.Small j) (hi' : b.Small (i+1)) (hj' : b.Small (j+1))
    (h : b.Twin i j) : b.Twin (i+1) (j+1) := by
  obtain ⟨hm,hr,hz⟩ := h
  have hiu := b.small_update ht hi hi'
  have hju := b.small_update ht hj hj'
  have he := hi.balance
  rw [hr,hz] at he
  have hg : b.g i=b.g j := Nat.dvd_antisymm
    (move_divisor he hj.balance ((hm.add_left b.M).of_dvd (divides_cycle (b.gpos i) hiu.1)) dvd_rfl)
    (move_divisor hj.balance he ((hm.symm.add_left b.M).of_dvd (divides_cycle (b.gpos j) hju.1)) dvd_rfl)
  rw [hr,hz,hg] at hiu
  refine ⟨hm.add_right 1,?_⟩
  rcases hiu.2 with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;>
    rcases hju.2 with ⟨h4,h5,h6⟩|⟨h4,h5,h6⟩
  · exact ⟨h2.trans h5.symm,by omega⟩
  · omega
  · omega
  · exact ⟨Nat.eq_of_mul_eq_mul_right (b.gpos _) (h2.trans h5.symm),
      Nat.eq_of_mul_eq_mul_right (b.gpos _) (h3.trans h6.symm)⟩

/-- Finite state space while all reduced denominators divide 15. -/
theorem some_twin {a : ℕ} (hs : ∀ i, a ≤ i → i ≤ a+2^150 → b.Small i) :
    ∃ i D, a ≤ i ∧ 0 < D ∧ i+D ≤ a+2^150 ∧ b.Twin i (i+D) := by
  have hf (x : Fin (2^150)) := hs (a+x.val) (by omega) (by omega)
  let f (x : Fin (2^150)) : Fin cycleMod × Fin 91 × Fin 630 :=
    (⟨(a+x.val)%cycleMod, Nat.mod_lt _ cycleMod_pos⟩,⟨b.rise (a+x.val),Nat.lt_succ_of_le (hf x).rb⟩,
      ⟨b.lag (a+x.val),(hf x).zb⟩)
  have hc : Fintype.card (Fin cycleMod × Fin 91 × Fin 630) < Fintype.card (Fin (2^150)) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    decide
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  suffices hh : ∀ v w : Fin (2^150), v.val < w.val → f v=f w →
      ∃ i D, a ≤ i ∧ 0 < D ∧ i+D ≤ a+2^150 ∧ b.Twin i (i+D) by
    rcases lt_or_gt_of_ne hne with h|h
    · exact hh x y h he
    · exact hh y x h he.symm
  intro v w hlt heq
  refine ⟨a+v.val,w.val-v.val,by omega,by omega,by omega,?_⟩
  rw [show a+v.val+(w.val-v.val)=a+w.val by omega]
  exact ⟨congrArg (fun p : Fin cycleMod × Fin 91 × Fin 630 => p.1.val) heq,congrArg (fun p : Fin cycleMod × Fin 91 × Fin 630 => p.2.1.val) heq,
    congrArg (fun p : Fin cycleMod × Fin 91 × Fin 630 => p.2.2.val) heq⟩

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

theorem Twin.trans {b : Lanes R T} {i j k : ℕ} (h : b.Twin i j) (h' : b.Twin j k) :
    b.Twin i k := ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩

theorem twin_span {i j D K t : ℕ} (ht : 0 < T)
    (hs : ∀ l, i ≤ l → l ≤ K → b.Small l)
    (h : b.Twin i (i+D)) (hj : i ≤ j) (hl : j+t*D ≤ K) :
    b.Twin j (j+t*D) := by
  have adj (a : ℕ) (ha : i ≤ a) (ha' : a+D ≤ K) : b.Twin a (a+D) := by
    induction a,ha using Nat.le_induction with
    | base => exact h
    | succ a ha ih =>
      rw [show a+1+D=a+D+1 by omega]
      exact b.twin_step ht (hs a ha (by omega)) (hs (a+D) (by omega) (by omega))
        (hs _ (by omega) (by omega)) (hs _ (by omega) (by omega)) (ih (by omega))
  induction t with
  | zero =>
    rw [zero_mul,add_zero]
    exact ⟨Nat.ModEq.rfl,rfl,rfl⟩
  | succ t ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hl ⊢
    exact (ih (by omega)).trans (adj _ (by omega) hl)

def lifts (R : ℕ) := 2000*(R+10)

structure Repeat (i D : ℕ) : Prop where
  start : 1350 < i
  step : 0 < D
  good : ∀ j, i ≤ j → j ≤ i+lifts R*D → b.Small j
  twin : b.Twin i (i+D)

theorem Repeat.base {b : Lanes R T} {i j D : ℕ} (p : b.Repeat i D)
    (hj : i ≤ j) (hj' : j ≤ i+D) : b.Small j := by
  have : D ≤ lifts R*D := Nat.le_mul_of_pos_left _ (by unfold lifts;omega)
  exact p.good j hj (by omega)

/-- On every continuation of the line determined by one of the repeated
states, the gcd divides a fixed nonzero determinant. -/
theorem later_bound {i j D n : ℕ} (ht : 0 < T) (p : b.Repeat i D)
    (hj : i ≤ j) (hj' : j < i+D)
    (hx : (b.M+n+R)*b.rise j = 15*b.x n+b.lag j) :
    15*b.g n < lifts R := by
  have h := p.base hj hj'.le
  have hg := (b.small_update ht h (p.base (by omega) hj')).1
  have he : R*b.rise j ≠ b.lag j := by
    intro he
    have hh := h.balance
    rw [Nat.add_mul,he] at hh
    have hd : b.M+j ∣ 15*b.x j := by
      rw [show 15*b.x j=(b.M+j)*b.rise j by omega]
      exact dvd_mul_right _ _
    have hd' : b.M+j ∣ 15*b.g j := by
      unfold g
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd hd (dvd_mul_left _ _)
    have hv := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 15) (b.gpos j)) hd'
    have := p.start
    omega
  have hb : R*b.rise j ≤ R*90 := Nat.mul_le_mul_left R h.rb
  have hz := h.zb
  have h1 : b.g n ∣ (b.M+n)*b.rise j := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have h2 : b.g n ∣ 15*b.x n := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  rw [Nat.add_mul] at hx
  unfold lifts
  rcases lt_or_gt_of_ne he with hh|hh
  · have hh' : 15*b.x n < (b.M+n)*b.rise j := by omega
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh') (Nat.dvd_sub h1 h2)
    omega
  · have hh' : (b.M+n)*b.rise j < 15*b.x n := by omega
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh') (Nat.dvd_sub h2 h1)
    omega

theorem later_gcd {i j D t : ℕ} (ht : 0 < T) (p : b.Repeat i D)
    (hj : i ≤ j) (hj' : j < i+D)
    (hx : (b.M+(j+t*D)+R)*b.rise j = 15*b.x (j+t*D)+b.lag j) :
    b.g (j+t*D)=b.g j := by
  let d := b.g (j+t*D)
  let v := t%(15*d)
  have hv : v < 15*d := Nat.mod_lt _ (Nat.mul_pos (by decide) (b.gpos _))
  have hl : v+1 ≤ lifts R := hv.trans (b.later_bound ht p hj hj' hx)
  have hk : j+v*D+1 ≤ i+lifts R*D := by
    have hh := Nat.mul_le_mul_right D hl
    rw [Nat.succ_mul] at hh
    omega
  have h := p.base hj hj'.le
  have he := b.twin_span ht p.good p.twin hj (show j+v*D ≤ i+lifts R*D by omega)
  have h' := p.good (j+v*D) (by omega) (by omega)
  have he' := h'.balance
  rw [← he.2.1,← he.2.2] at he'
  have hg := (b.small_update ht h (p.base (by omega) hj')).1
  have hg' := (b.small_update ht h' (p.good _ (by omega) hk)).1
  apply Nat.dvd_antisymm
  · have hmod := (((Nat.mod_modEq t (15*d)).mul_right D).add_left j).add_left b.M
    exact (show d ∣ b.g (j+v*D) from move_divisor hx he' hmod.symm dvd_rfl).trans
      (move_divisor he' h.balance ((he.1.symm.add_left b.M).of_dvd
        (divides_cycle (b.gpos _) hg')) dvd_rfl)
  · have hd : cycleMod ∣ D := by
      have hh := (Nat.modEq_iff_dvd' (Nat.le_add_right i D)).mp p.twin.1
      rwa [Nat.add_sub_cancel_left] at hh
    have hh := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd t)
    have hm : j ≡ j+t*D [MOD cycleMod] := by simpa using (hh.add_left j).symm
    exact move_divisor h.balance hx ((hm.add_left b.M).of_dvd
      (divides_cycle (b.gpos _) hg)) dvd_rfl

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

theorem later_balance {i j D n : ℕ} (ht : 0 < T) (p : b.Repeat i D)
    (hj : i ≤ j) (hj' : j < i+D)
    (hx : (b.M+n+R)*b.rise j = 15*b.x n+b.lag j)
    (hg : b.g n=b.g j) :
    (b.M+(n+1)+R)*b.rise (j+1) = 15*b.x (n+1)+b.lag (j+1) := by
  have hh := b.ordinary n
  rcases (b.small_update ht (p.base hj hj'.le) (p.base (by omega) hj')).2 with
    ⟨hg',hr,hz⟩|⟨hg',hr,hz⟩
  · rw [if_pos (hg.trans hg')] at hh
    rw [hh,hz,hr]
    nlinarith only [hx]
  · rw [if_neg (by omega)] at hh
    have hu : b.x (n+1)*b.g j=b.x n := by
      rw [hh,← hg,Nat.div_mul_cancel]
      exact Nat.gcd_dvd_left _ _
    apply Nat.eq_of_mul_eq_mul_right (b.gpos j)
    rw [Nat.add_mul (15*b.x (n+1)),Nat.mul_assoc,Nat.mul_assoc,hr,hu,hz]
    nlinarith only [hx]

/-- Once a full set of lifts has been observed, the balance identity
continues indefinitely, even outside the interval under study. -/
theorem later_all {i D : ℕ} (ht : 0 < T) (p : b.Repeat i D) (n : ℕ) (hn : i ≤ n) :
    ∃ j t, i ≤ j ∧ j < i+D ∧ n=j+t*D ∧
      (b.M+n+R)*b.rise j = 15*b.x n + b.lag j := by
  induction n,hn using Nat.le_induction with
  | base =>
    exact ⟨i,0,le_rfl,by have := p.step;omega,by simp,(p.base le_rfl (by omega)).balance⟩
  | succ n hn ih =>
    obtain ⟨j,t,hj,hj',rfl,hx⟩ := ih
    have hh := b.later_balance ht p hj hj' hx (b.later_gcd ht p hj hj' hx)
    by_cases h : j+1 < i+D
    · exact ⟨j+1,t,by omega,h,by omega,hh⟩
    · rw [show j+1=i+D by omega,← p.twin.2.1,← p.twin.2.2] at hh
      exact ⟨i,t+1,le_rfl,by have := p.step;omega,by rw [Nat.succ_mul];omega,hh⟩

theorem no_repeat {i D : ℕ} (ht : 0 < T) (p : b.Repeat i D)
    (hflat : ∀ t, b.x (t*T)=b.x 0) : False := by
  let t := i+15*b.x 0+630
  have hn : i+15*b.x 0+630 ≤ t*T := Nat.le_mul_of_pos_right _ ht
  obtain ⟨j,_,hj,hj',_,hx⟩ := b.later_all ht p (t*T) (by omega)
  rw [hflat] at hx
  have hh := p.base hj hj'.le
  have := Nat.le_mul_of_pos_right (b.M+t*T+R) hh.rp
  have := hh.zb
  omega

theorem force_repeat {a : ℕ} (ht : 0 < T) (ha : 1350 < a)
    (hs : ∀ l, a ≤ l → l ≤ a+(lifts R+1)*2^150 → b.Small l)
    (hflat : ∀ t, b.x (t*T)=b.x 0) : False := by
  have hr : 2^150 ≤ (lifts R+1)*2^150 := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨i,D,hi,hd,hi',he⟩ := b.some_twin (a:=a) (fun l hl hl' => hs l hl (by omega))
  apply b.no_repeat ht (i:=i) (D:=D) _ hflat
  refine ⟨by omega,hd,?_,he⟩
  intro l hl hl'
  apply hs _ (by omega)
  rw [Nat.succ_mul]
  have := Nat.mul_le_mul_left (lifts R) (show D ≤ 2^150 by omega)
  omega

end Lanes
end A262922.Lower

namespace A262922.Lower.Large

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert4_5 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 5) : check R = true := by
  exact batch_each (by decide +kernel : batch 4 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert6_7 (R : ℕ) (hl : 6 ≤ R) (hu : R ≤ 7) : check R = true := by
  exact batch_each (by decide +kernel : batch 6 1 = true) R hl hu

theorem cert4_7 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 7) : check R = true := by
  by_cases hx : R ≤ 5
  · exact cert4_5 R hl hx
  · exact cert6_7 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert8_9 (R : ℕ) (hl : 8 ≤ R) (hu : R ≤ 9) : check R = true := by
  exact batch_each (by decide +kernel : batch 8 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert10_11 (R : ℕ) (hl : 10 ≤ R) (hu : R ≤ 11) : check R = true := by
  exact batch_each (by decide +kernel : batch 10 1 = true) R hl hu

theorem cert8_11 (R : ℕ) (hl : 8 ≤ R) (hu : R ≤ 11) : check R = true := by
  by_cases hx : R ≤ 9
  · exact cert8_9 R hl hx
  · exact cert10_11 R (by omega) hu

theorem cert4_11 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 11) : check R = true := by
  by_cases hx : R ≤ 7
  · exact cert4_7 R hl hx
  · exact cert8_11 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert12_13 (R : ℕ) (hl : 12 ≤ R) (hu : R ≤ 13) : check R = true := by
  exact batch_each (by decide +kernel : batch 12 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert14_15 (R : ℕ) (hl : 14 ≤ R) (hu : R ≤ 15) : check R = true := by
  exact batch_each (by decide +kernel : batch 14 1 = true) R hl hu

theorem cert12_15 (R : ℕ) (hl : 12 ≤ R) (hu : R ≤ 15) : check R = true := by
  by_cases hx : R ≤ 13
  · exact cert12_13 R hl hx
  · exact cert14_15 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert16_17 (R : ℕ) (hl : 16 ≤ R) (hu : R ≤ 17) : check R = true := by
  exact batch_each (by decide +kernel : batch 16 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert18_19 (R : ℕ) (hl : 18 ≤ R) (hu : R ≤ 19) : check R = true := by
  exact batch_each (by decide +kernel : batch 18 1 = true) R hl hu

theorem cert16_19 (R : ℕ) (hl : 16 ≤ R) (hu : R ≤ 19) : check R = true := by
  by_cases hx : R ≤ 17
  · exact cert16_17 R hl hx
  · exact cert18_19 R (by omega) hu

theorem cert12_19 (R : ℕ) (hl : 12 ≤ R) (hu : R ≤ 19) : check R = true := by
  by_cases hx : R ≤ 15
  · exact cert12_15 R hl hx
  · exact cert16_19 R (by omega) hu

theorem cert4_19 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 19) : check R = true := by
  by_cases hx : R ≤ 11
  · exact cert4_11 R hl hx
  · exact cert12_19 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert20_21 (R : ℕ) (hl : 20 ≤ R) (hu : R ≤ 21) : check R = true := by
  exact batch_each (by decide +kernel : batch 20 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert22_23 (R : ℕ) (hl : 22 ≤ R) (hu : R ≤ 23) : check R = true := by
  exact batch_each (by decide +kernel : batch 22 1 = true) R hl hu

theorem cert20_23 (R : ℕ) (hl : 20 ≤ R) (hu : R ≤ 23) : check R = true := by
  by_cases hx : R ≤ 21
  · exact cert20_21 R hl hx
  · exact cert22_23 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert24_25 (R : ℕ) (hl : 24 ≤ R) (hu : R ≤ 25) : check R = true := by
  exact batch_each (by decide +kernel : batch 24 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert26_27 (R : ℕ) (hl : 26 ≤ R) (hu : R ≤ 27) : check R = true := by
  exact batch_each (by decide +kernel : batch 26 1 = true) R hl hu

theorem cert24_27 (R : ℕ) (hl : 24 ≤ R) (hu : R ≤ 27) : check R = true := by
  by_cases hx : R ≤ 25
  · exact cert24_25 R hl hx
  · exact cert26_27 R (by omega) hu

theorem cert20_27 (R : ℕ) (hl : 20 ≤ R) (hu : R ≤ 27) : check R = true := by
  by_cases hx : R ≤ 23
  · exact cert20_23 R hl hx
  · exact cert24_27 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert28_29 (R : ℕ) (hl : 28 ≤ R) (hu : R ≤ 29) : check R = true := by
  exact batch_each (by decide +kernel : batch 28 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert30_31 (R : ℕ) (hl : 30 ≤ R) (hu : R ≤ 31) : check R = true := by
  exact batch_each (by decide +kernel : batch 30 1 = true) R hl hu

theorem cert28_31 (R : ℕ) (hl : 28 ≤ R) (hu : R ≤ 31) : check R = true := by
  by_cases hx : R ≤ 29
  · exact cert28_29 R hl hx
  · exact cert30_31 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert32_34 (R : ℕ) (hl : 32 ≤ R) (hu : R ≤ 34) : check R = true := by
  exact batch_each (by decide +kernel : batch 32 2 = true) R hl hu

theorem cert28_34 (R : ℕ) (hl : 28 ≤ R) (hu : R ≤ 34) : check R = true := by
  by_cases hx : R ≤ 31
  · exact cert28_31 R hl hx
  · exact cert32_34 R (by omega) hu

theorem cert20_34 (R : ℕ) (hl : 20 ≤ R) (hu : R ≤ 34) : check R = true := by
  by_cases hx : R ≤ 27
  · exact cert20_27 R hl hx
  · exact cert28_34 R (by omega) hu

theorem cert4_34 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 34) : check R = true := by
  by_cases hx : R ≤ 19
  · exact cert4_19 R hl hx
  · exact cert20_34 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert35_36 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 36) : check R = true := by
  exact batch_each (by decide +kernel : batch 35 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert37_38 (R : ℕ) (hl : 37 ≤ R) (hu : R ≤ 38) : check R = true := by
  exact batch_each (by decide +kernel : batch 37 1 = true) R hl hu

theorem cert35_38 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 38) : check R = true := by
  by_cases hx : R ≤ 36
  · exact cert35_36 R hl hx
  · exact cert37_38 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert39_40 (R : ℕ) (hl : 39 ≤ R) (hu : R ≤ 40) : check R = true := by
  exact batch_each (by decide +kernel : batch 39 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert41_42 (R : ℕ) (hl : 41 ≤ R) (hu : R ≤ 42) : check R = true := by
  exact batch_each (by decide +kernel : batch 41 1 = true) R hl hu

theorem cert39_42 (R : ℕ) (hl : 39 ≤ R) (hu : R ≤ 42) : check R = true := by
  by_cases hx : R ≤ 40
  · exact cert39_40 R hl hx
  · exact cert41_42 R (by omega) hu

theorem cert35_42 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 42) : check R = true := by
  by_cases hx : R ≤ 38
  · exact cert35_38 R hl hx
  · exact cert39_42 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert43_44 (R : ℕ) (hl : 43 ≤ R) (hu : R ≤ 44) : check R = true := by
  exact batch_each (by decide +kernel : batch 43 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert45_46 (R : ℕ) (hl : 45 ≤ R) (hu : R ≤ 46) : check R = true := by
  exact batch_each (by decide +kernel : batch 45 1 = true) R hl hu

theorem cert43_46 (R : ℕ) (hl : 43 ≤ R) (hu : R ≤ 46) : check R = true := by
  by_cases hx : R ≤ 44
  · exact cert43_44 R hl hx
  · exact cert45_46 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert47_49 (R : ℕ) (hl : 47 ≤ R) (hu : R ≤ 49) : check R = true := by
  exact batch_each (by decide +kernel : batch 47 2 = true) R hl hu

theorem cert43_49 (R : ℕ) (hl : 43 ≤ R) (hu : R ≤ 49) : check R = true := by
  by_cases hx : R ≤ 46
  · exact cert43_46 R hl hx
  · exact cert47_49 R (by omega) hu

theorem cert35_49 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 49) : check R = true := by
  by_cases hx : R ≤ 42
  · exact cert35_42 R hl hx
  · exact cert43_49 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert50_51 (R : ℕ) (hl : 50 ≤ R) (hu : R ≤ 51) : check R = true := by
  exact batch_each (by decide +kernel : batch 50 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert52_53 (R : ℕ) (hl : 52 ≤ R) (hu : R ≤ 53) : check R = true := by
  exact batch_each (by decide +kernel : batch 52 1 = true) R hl hu

theorem cert50_53 (R : ℕ) (hl : 50 ≤ R) (hu : R ≤ 53) : check R = true := by
  by_cases hx : R ≤ 51
  · exact cert50_51 R hl hx
  · exact cert52_53 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert54_55 (R : ℕ) (hl : 54 ≤ R) (hu : R ≤ 55) : check R = true := by
  exact batch_each (by decide +kernel : batch 54 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert56_57 (R : ℕ) (hl : 56 ≤ R) (hu : R ≤ 57) : check R = true := by
  exact batch_each (by decide +kernel : batch 56 1 = true) R hl hu

theorem cert54_57 (R : ℕ) (hl : 54 ≤ R) (hu : R ≤ 57) : check R = true := by
  by_cases hx : R ≤ 55
  · exact cert54_55 R hl hx
  · exact cert56_57 R (by omega) hu

theorem cert50_57 (R : ℕ) (hl : 50 ≤ R) (hu : R ≤ 57) : check R = true := by
  by_cases hx : R ≤ 53
  · exact cert50_53 R hl hx
  · exact cert54_57 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert58_59 (R : ℕ) (hl : 58 ≤ R) (hu : R ≤ 59) : check R = true := by
  exact batch_each (by decide +kernel : batch 58 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert60_61 (R : ℕ) (hl : 60 ≤ R) (hu : R ≤ 61) : check R = true := by
  exact batch_each (by decide +kernel : batch 60 1 = true) R hl hu

theorem cert58_61 (R : ℕ) (hl : 58 ≤ R) (hu : R ≤ 61) : check R = true := by
  by_cases hx : R ≤ 59
  · exact cert58_59 R hl hx
  · exact cert60_61 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert62_64 (R : ℕ) (hl : 62 ≤ R) (hu : R ≤ 64) : check R = true := by
  exact batch_each (by decide +kernel : batch 62 2 = true) R hl hu

theorem cert58_64 (R : ℕ) (hl : 58 ≤ R) (hu : R ≤ 64) : check R = true := by
  by_cases hx : R ≤ 61
  · exact cert58_61 R hl hx
  · exact cert62_64 R (by omega) hu

theorem cert50_64 (R : ℕ) (hl : 50 ≤ R) (hu : R ≤ 64) : check R = true := by
  by_cases hx : R ≤ 57
  · exact cert50_57 R hl hx
  · exact cert58_64 R (by omega) hu

theorem cert35_64 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 64) : check R = true := by
  by_cases hx : R ≤ 49
  · exact cert35_49 R hl hx
  · exact cert50_64 R (by omega) hu

theorem cert4_64 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 64) : check R = true := by
  by_cases hx : R ≤ 34
  · exact cert4_34 R hl hx
  · exact cert35_64 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert65_66 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 66) : check R = true := by
  exact batch_each (by decide +kernel : batch 65 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert67_68 (R : ℕ) (hl : 67 ≤ R) (hu : R ≤ 68) : check R = true := by
  exact batch_each (by decide +kernel : batch 67 1 = true) R hl hu

theorem cert65_68 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 68) : check R = true := by
  by_cases hx : R ≤ 66
  · exact cert65_66 R hl hx
  · exact cert67_68 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert69_70 (R : ℕ) (hl : 69 ≤ R) (hu : R ≤ 70) : check R = true := by
  exact batch_each (by decide +kernel : batch 69 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert71_72 (R : ℕ) (hl : 71 ≤ R) (hu : R ≤ 72) : check R = true := by
  exact batch_each (by decide +kernel : batch 71 1 = true) R hl hu

theorem cert69_72 (R : ℕ) (hl : 69 ≤ R) (hu : R ≤ 72) : check R = true := by
  by_cases hx : R ≤ 70
  · exact cert69_70 R hl hx
  · exact cert71_72 R (by omega) hu

theorem cert65_72 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 72) : check R = true := by
  by_cases hx : R ≤ 68
  · exact cert65_68 R hl hx
  · exact cert69_72 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert73_74 (R : ℕ) (hl : 73 ≤ R) (hu : R ≤ 74) : check R = true := by
  exact batch_each (by decide +kernel : batch 73 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert75_76 (R : ℕ) (hl : 75 ≤ R) (hu : R ≤ 76) : check R = true := by
  exact batch_each (by decide +kernel : batch 75 1 = true) R hl hu

theorem cert73_76 (R : ℕ) (hl : 73 ≤ R) (hu : R ≤ 76) : check R = true := by
  by_cases hx : R ≤ 74
  · exact cert73_74 R hl hx
  · exact cert75_76 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert77_78 (R : ℕ) (hl : 77 ≤ R) (hu : R ≤ 78) : check R = true := by
  exact batch_each (by decide +kernel : batch 77 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert79_80 (R : ℕ) (hl : 79 ≤ R) (hu : R ≤ 80) : check R = true := by
  exact batch_each (by decide +kernel : batch 79 1 = true) R hl hu

theorem cert77_80 (R : ℕ) (hl : 77 ≤ R) (hu : R ≤ 80) : check R = true := by
  by_cases hx : R ≤ 78
  · exact cert77_78 R hl hx
  · exact cert79_80 R (by omega) hu

theorem cert73_80 (R : ℕ) (hl : 73 ≤ R) (hu : R ≤ 80) : check R = true := by
  by_cases hx : R ≤ 76
  · exact cert73_76 R hl hx
  · exact cert77_80 R (by omega) hu

theorem cert65_80 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 80) : check R = true := by
  by_cases hx : R ≤ 72
  · exact cert65_72 R hl hx
  · exact cert73_80 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert81_82 (R : ℕ) (hl : 81 ≤ R) (hu : R ≤ 82) : check R = true := by
  exact batch_each (by decide +kernel : batch 81 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert83_84 (R : ℕ) (hl : 83 ≤ R) (hu : R ≤ 84) : check R = true := by
  exact batch_each (by decide +kernel : batch 83 1 = true) R hl hu

theorem cert81_84 (R : ℕ) (hl : 81 ≤ R) (hu : R ≤ 84) : check R = true := by
  by_cases hx : R ≤ 82
  · exact cert81_82 R hl hx
  · exact cert83_84 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert85_86 (R : ℕ) (hl : 85 ≤ R) (hu : R ≤ 86) : check R = true := by
  exact batch_each (by decide +kernel : batch 85 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert87_88 (R : ℕ) (hl : 87 ≤ R) (hu : R ≤ 88) : check R = true := by
  exact batch_each (by decide +kernel : batch 87 1 = true) R hl hu

theorem cert85_88 (R : ℕ) (hl : 85 ≤ R) (hu : R ≤ 88) : check R = true := by
  by_cases hx : R ≤ 86
  · exact cert85_86 R hl hx
  · exact cert87_88 R (by omega) hu

theorem cert81_88 (R : ℕ) (hl : 81 ≤ R) (hu : R ≤ 88) : check R = true := by
  by_cases hx : R ≤ 84
  · exact cert81_84 R hl hx
  · exact cert85_88 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert89_90 (R : ℕ) (hl : 89 ≤ R) (hu : R ≤ 90) : check R = true := by
  exact batch_each (by decide +kernel : batch 89 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert91_92 (R : ℕ) (hl : 91 ≤ R) (hu : R ≤ 92) : check R = true := by
  exact batch_each (by decide +kernel : batch 91 1 = true) R hl hu

theorem cert89_92 (R : ℕ) (hl : 89 ≤ R) (hu : R ≤ 92) : check R = true := by
  by_cases hx : R ≤ 90
  · exact cert89_90 R hl hx
  · exact cert91_92 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert93_95 (R : ℕ) (hl : 93 ≤ R) (hu : R ≤ 95) : check R = true := by
  exact batch_each (by decide +kernel : batch 93 2 = true) R hl hu

theorem cert89_95 (R : ℕ) (hl : 89 ≤ R) (hu : R ≤ 95) : check R = true := by
  by_cases hx : R ≤ 92
  · exact cert89_92 R hl hx
  · exact cert93_95 R (by omega) hu

theorem cert81_95 (R : ℕ) (hl : 81 ≤ R) (hu : R ≤ 95) : check R = true := by
  by_cases hx : R ≤ 88
  · exact cert81_88 R hl hx
  · exact cert89_95 R (by omega) hu

theorem cert65_95 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 95) : check R = true := by
  by_cases hx : R ≤ 80
  · exact cert65_80 R hl hx
  · exact cert81_95 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert96_97 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 97) : check R = true := by
  exact batch_each (by decide +kernel : batch 96 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert98_99 (R : ℕ) (hl : 98 ≤ R) (hu : R ≤ 99) : check R = true := by
  exact batch_each (by decide +kernel : batch 98 1 = true) R hl hu

theorem cert96_99 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 99) : check R = true := by
  by_cases hx : R ≤ 97
  · exact cert96_97 R hl hx
  · exact cert98_99 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert100_101 (R : ℕ) (hl : 100 ≤ R) (hu : R ≤ 101) : check R = true := by
  exact batch_each (by decide +kernel : batch 100 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert102_103 (R : ℕ) (hl : 102 ≤ R) (hu : R ≤ 103) : check R = true := by
  exact batch_each (by decide +kernel : batch 102 1 = true) R hl hu

theorem cert100_103 (R : ℕ) (hl : 100 ≤ R) (hu : R ≤ 103) : check R = true := by
  by_cases hx : R ≤ 101
  · exact cert100_101 R hl hx
  · exact cert102_103 R (by omega) hu

theorem cert96_103 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 103) : check R = true := by
  by_cases hx : R ≤ 99
  · exact cert96_99 R hl hx
  · exact cert100_103 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert104_105 (R : ℕ) (hl : 104 ≤ R) (hu : R ≤ 105) : check R = true := by
  exact batch_each (by decide +kernel : batch 104 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert106_107 (R : ℕ) (hl : 106 ≤ R) (hu : R ≤ 107) : check R = true := by
  exact batch_each (by decide +kernel : batch 106 1 = true) R hl hu

theorem cert104_107 (R : ℕ) (hl : 104 ≤ R) (hu : R ≤ 107) : check R = true := by
  by_cases hx : R ≤ 105
  · exact cert104_105 R hl hx
  · exact cert106_107 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert108_110 (R : ℕ) (hl : 108 ≤ R) (hu : R ≤ 110) : check R = true := by
  exact batch_each (by decide +kernel : batch 108 2 = true) R hl hu

theorem cert104_110 (R : ℕ) (hl : 104 ≤ R) (hu : R ≤ 110) : check R = true := by
  by_cases hx : R ≤ 107
  · exact cert104_107 R hl hx
  · exact cert108_110 R (by omega) hu

theorem cert96_110 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 110) : check R = true := by
  by_cases hx : R ≤ 103
  · exact cert96_103 R hl hx
  · exact cert104_110 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert111_112 (R : ℕ) (hl : 111 ≤ R) (hu : R ≤ 112) : check R = true := by
  exact batch_each (by decide +kernel : batch 111 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert113_114 (R : ℕ) (hl : 113 ≤ R) (hu : R ≤ 114) : check R = true := by
  exact batch_each (by decide +kernel : batch 113 1 = true) R hl hu

theorem cert111_114 (R : ℕ) (hl : 111 ≤ R) (hu : R ≤ 114) : check R = true := by
  by_cases hx : R ≤ 112
  · exact cert111_112 R hl hx
  · exact cert113_114 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert115_116 (R : ℕ) (hl : 115 ≤ R) (hu : R ≤ 116) : check R = true := by
  exact batch_each (by decide +kernel : batch 115 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert117_118 (R : ℕ) (hl : 117 ≤ R) (hu : R ≤ 118) : check R = true := by
  exact batch_each (by decide +kernel : batch 117 1 = true) R hl hu

theorem cert115_118 (R : ℕ) (hl : 115 ≤ R) (hu : R ≤ 118) : check R = true := by
  by_cases hx : R ≤ 116
  · exact cert115_116 R hl hx
  · exact cert117_118 R (by omega) hu

theorem cert111_118 (R : ℕ) (hl : 111 ≤ R) (hu : R ≤ 118) : check R = true := by
  by_cases hx : R ≤ 114
  · exact cert111_114 R hl hx
  · exact cert115_118 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert119_120 (R : ℕ) (hl : 119 ≤ R) (hu : R ≤ 120) : check R = true := by
  exact batch_each (by decide +kernel : batch 119 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert121_122 (R : ℕ) (hl : 121 ≤ R) (hu : R ≤ 122) : check R = true := by
  exact batch_each (by decide +kernel : batch 121 1 = true) R hl hu

theorem cert119_122 (R : ℕ) (hl : 119 ≤ R) (hu : R ≤ 122) : check R = true := by
  by_cases hx : R ≤ 120
  · exact cert119_120 R hl hx
  · exact cert121_122 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert123_125 (R : ℕ) (hl : 123 ≤ R) (hu : R ≤ 125) : check R = true := by
  exact batch_each (by decide +kernel : batch 123 2 = true) R hl hu

theorem cert119_125 (R : ℕ) (hl : 119 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 122
  · exact cert119_122 R hl hx
  · exact cert123_125 R (by omega) hu

theorem cert111_125 (R : ℕ) (hl : 111 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 118
  · exact cert111_118 R hl hx
  · exact cert119_125 R (by omega) hu

theorem cert96_125 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 110
  · exact cert96_110 R hl hx
  · exact cert111_125 R (by omega) hu

theorem cert65_125 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 95
  · exact cert65_95 R hl hx
  · exact cert96_125 R (by omega) hu

theorem cert4_125 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 64
  · exact cert4_64 R hl hx
  · exact cert65_125 R (by omega) hu

end A262922.Lower.Large

namespace A262922.Lower.Lanes
open Finset
variable {R T : ℕ} (b : Lanes R T)

/-- Cost of omitting a given prime power. -/
theorem width_cut {p a i r d c L : ℕ} (hp : Nat.Prime p) (hpa : p^a ∣ T)
    (hT : 2^180 ≤ T)
    (hc : p=2 ∧ c=1 ∨ 5 ≤ c ∧ c ≤ (c-5)*p ∧ c ≤ p^d)
    (hd : 1 ≤ d) (ha : r+d = a) (hn : ¬ p^(r+1) ∣ b.s i)
    (hs : ∀ l, l < L → 0 < b.s (i+l+1))
    {C : ℕ} (hwidth : 100*((r+1)*c) ≤ C*p^a) :
    100*L < (C+1)*T := by
  let n := Nat.log 2 T
  let k := n+4
  have ht : 0 < T := by omega
  have hlog : 180 ≤ n := Nat.le_log_of_pow_le (by decide) hT
  have hbig : 6*T < 2^k := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
    change T < 2^(n+1) at this
    rw [show k=n+1+3 from rfl,pow_add]
    omega
  obtain ⟨U,hU⟩ := hpa
  have hu : 0 < U := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hU;omega)
  have hlen := b.limited_slope hp rfl (hU.trans (Nat.mul_comm _ _)) hu hbig hc hd ha.le hn hs
  have he : r+1 ≤ k := by
    have hpT : p^a ≤ T := (Nat.le_mul_of_pos_right (p^a) hu).trans hU.ge
    have hh : a ≤ n := Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le a).trans hpT)
    unfold k
    omega
  have hsmall : 100*((r+1)*(4*k+6)) ≤ T := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 he)).trans
      ((error_small n hlog).trans (Nat.pow_log_le_self _ ht.ne'))
  have hh : 100*((r+1)*(c*U)) ≤ C*T := by
    rw [← Nat.mul_assoc (r+1),← Nat.mul_assoc 100, hU,← Nat.mul_assoc C]
    exact Nat.mul_le_mul_right _ hwidth
  rw [Nat.add_assoc (c*U),Nat.mul_add] at hlen
  rw [add_mul,one_mul]
  omega

/-- The fixed common denominator used in the short centre certificate. -/
theorem common_scale {i L : ℕ} (hT : 2^180 ≤ T) (hL : 10*L ≥ T)
    (hs : ∀ l, l < L → 0 < b.s (i+l+1)) : T ∣ cycleMod*b.s i := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp hpa
  by_contra hn
  have cover {v : ℕ} (hv : p^v ≤ 90) : p^v ∣ cycleMod :=
    (dvd_mul_left _ 15).trans (divides_cycle (pow_pos hp.pos _) hv)
  have ha : 90 < p^a := lt_of_not_ge (fun h => hn (dvd_mul_of_dvd_left (cover h) _))
  have hex : ∃ v : ℕ, 90 < p^v := ⟨a, ha⟩
  let d := Nat.find hex
  have hd : 90 < p^d := Nat.find_spec hex
  have hda : d ≤ a := Nat.find_min' hex ha
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun e => by rw [e,pow_zero] at hd;omega
  let r := a-d
  have he : r+d=a := by unfold r;omega
  have hm : ¬ p^(r+1) ∣ b.s i := by
    intro h
    have hc : p^(d-1) ∣ cycleMod := cover (le_of_not_gt (Nat.find_min hex (by change d-1<d;omega)))
    apply hn
    rw [show a=d-1+(r+1) by omega,pow_add]
    exact Nat.mul_dvd_mul hc h
  have hq : r+1 ≤ p^r := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le r)
  have hw (c : ℕ) (hc : c ≤ 8) : 100*((r+1)*c) ≤ 9*p^a := by
    calc
      _ = (r+1)*(100*c) := by ring
      _ ≤ p^r*(9*p^d) := Nat.mul_le_mul hq (by omega)
      _ = _ := by rw [← he,pow_add];ring
  by_cases h2 : p=2
  · have := b.width_cut hp hpa hT (Or.inl ⟨h2,rfl⟩) hd1 he hm hs (hw 1 (by decide))
    omega
  · have := hp.two_le
    have hh := b.width_cut hp hpa hT (Or.inr ⟨by decide,by omega,by omega⟩)
      hd1 he hm hs (hw 8 le_rfl)
    omega

theorem twice_pow {p r : ℕ} (hp : 3 ≤ p) (hr : (4 ≤ p ∧ 1 ≤ r) ∨ 2 ≤ r) :
    2*(r+1) ≤ p^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r=0
    · subst r;rw [pow_one];omega
    by_cases h' : r=1
    · subst r
      exact (by decide : 2*(1+1+1) ≤ 3^(1+1)).trans (Nat.pow_le_pow_left hp _)
    rw [pow_succ]
    have := Nat.mul_le_mul (ih (by omega)) hp
    omega

end A262922.Lower.Lanes

namespace A262922.Lower.Lanes
open Finset
variable {R T : ℕ} (b : Lanes R T)

/-- Trace a centre shadow, simultaneously accumulating a divisibility
condition on the starting numerator at the common scale. -/
def follow (R P w : ℕ) : ℕ → ℕ → ℤ → ℕ → ℕ → Bool
  | 0, _, _, a, d => decide (a % d + 6 * cycleMod < d)
  | f+1, j, z, a, d =>
    let g := Nat.gcd (z.natAbs / w) j
    (decide (w ∣ z.natAbs) && (g.gcd P == 1)) &&
      if g == 1 then follow R P w f (j+1) (z + ((P*(j+R) : ℕ) : ℤ)) (a+d*cycleMod) d
      else follow R P w f (j+1) (z/g) a (d*g)

set_option maxHeartbeats 1000000 in
theorem follow_false {P U w u v j i a d f : ℕ} (ht : T=U*P) (htp : 0<T)
    (hw : w ∣ P) (hv : 0<v) (hv' : v ≤ 6*cycleMod) (hj : 0<j)
    (hm : b.M+i=U*u+j)
    (hbal : (v+a)*T=d*(cycleMod*b.s i))
    (hs : ∀ l, l < f → 0 < b.s (i+l+1) ∧ Nat.Coprime P (b.g (i+l)))
    (hd : T ∣ cycleMod*b.s (i+f))
    (hc : follow R P w f j (b.shadow P u i) a d = true) : False := by
  induction f generalizing i j a d with
  | zero =>
    obtain ⟨c,hc'⟩ := hd
    simp only [Nat.add_zero] at hc'
    have hdvd : d ∣ v+a := by
      refine ⟨c, Nat.eq_of_mul_eq_mul_right htp ?_⟩
      rw [hbal,hc']; ring
    have hdvd' : d ∣ v+a%d := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod_mod]
      exact Nat.dvd_iff_mod_eq_zero.mp hdvd
    have := Nat.le_of_dvd (by omega : 0 < v+a%d) hdvd'
    rw [follow] at hc
    have := of_decide_eq_true hc
    omega
  | succ f ih =>
    have hi := hs 0 (by omega)
    simp only [Nat.add_zero] at hi
    let t := (b.shadow P u i).natAbs / w
    let g := Nat.gcd t j
    rw [follow,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    have hg : Nat.Coprime P g := Nat.Coprime.symm hc.1.2
    obtain ⟨h1,h2⟩ := b.divides_shadow ht hm hi.1 hi.2
    have hg' : g = b.g i := by
      refine Nat.dvd_antisymm (b.shadow_divides ht hm hi.1 hg
        (Nat.gcd_pos_of_pos_right _ hj) ?_ (Nat.gcd_dvd_right _ _)) ?_
      · exact (Nat.gcd_dvd_left t j).trans (Nat.div_dvd_of_dvd hc.1.1)
      · refine Nat.dvd_gcd ?_ h2
        apply (Nat.dvd_div_iff_mul_dvd hc.1.1).mpr
        exact (hi.2.of_dvd_left hw).mul_dvd_of_dvd_of_dvd hc.1.1 h1
    have hc' := hc.2
    dsimp [g,t] at hg'
    simp only [hg',beq_iff_eq] at hc'
    have hstep := b.shadow_step ht hm hi.1
    have hnext (l : ℕ) (hl : l < f) :
        0 < b.s (i+1+l+1) ∧ Nat.Coprime P (b.g (i+1+l)) := by
      rw [Nat.add_assoc i 1 l]
      exact hs _ (by omega)
    rw [show i+(f+1)=i+1+f by omega] at hd
    rcases b.gupdate i hi.1 with ⟨hgi,_,he⟩|⟨hgi,_,he⟩
    · rw [if_pos hgi] at hc' hstep
      rw [hgi,Nat.cast_one,mul_one] at hstep
      rw [← hstep] at hc'
      apply ih (j:=j+1) (a:=a+d*cycleMod) (d:=d) (i:=i+1) (by omega) (by omega) _ hnext hd hc'
      rw [he, ← add_assoc,add_mul,hbal]; ring
    · rw [if_neg (by omega : b.g i ≠ 1)] at hc' hstep
      rw [add_zero] at hstep
      have heq : b.shadow P u i / (b.g i:ℤ) = b.shadow P u (i+1) := by
        rw [← hstep]
        exact Int.mul_ediv_cancel _ (by exact_mod_cast (b.gpos i).ne')
      rw [heq] at hc'
      apply ih (j:=j+1) (a:=a) (d:=d*b.g i) (i:=i+1) (by omega) (by omega) _ hnext hd hc'
      rw [hbal,← he]; ring

end A262922.Lower.Lanes

namespace A262922.Lower.Lanes
open Finset

def GoodCentre (R P w : ℕ) : Prop :=
  ∀ z ∈ four P R w, follow R P w 250 1 z 0 1 = true

def CentreCase (P w : ℕ) : Prop :=
  (P = 7 ∨ P = 9 ∨ P = 11 ∨ P = 27) ∧ (w = 1 ∨ P = 27 ∧ w = 3)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_4_7_1 : GoodCentre 4 7 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_4_9_1 : GoodCentre 4 9 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_4_11_1 : GoodCentre 4 11 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_4_27_1 : GoodCentre 4 27 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_4_27_3 : GoodCentre 4 27 3 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_5_7_1 : GoodCentre 5 7 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_5_9_1 : GoodCentre 5 9 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_5_11_1 : GoodCentre 5 11 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_5_27_1 : GoodCentre 5 27 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_5_27_3 : GoodCentre 5 27 3 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_6_7_1 : GoodCentre 6 7 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_6_9_1 : GoodCentre 6 9 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_6_11_1 : GoodCentre 6 11 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_6_27_1 : GoodCentre 6 27 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_6_27_3 : GoodCentre 6 27 3 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_7_7_1 : GoodCentre 7 7 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_7_9_1 : GoodCentre 7 9 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_7_11_1 : GoodCentre 7 11 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_7_27_1 : GoodCentre 7 27 1 := by
  unfold GoodCentre
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem good_7_27_3 : GoodCentre 7 27 3 := by
  unfold GoodCentre
  decide +kernel

theorem every_case {R P w : ℕ} (hR : 4 ≤ R) (hR' : R ≤ 7) (hc : CentreCase P w) :
    GoodCentre R P w := by
  obtain ⟨hp, hw⟩ := hc
  rcases hw with rfl | ⟨rfl,rfl⟩
  · rcases hp with rfl|rfl|rfl|rfl <;> interval_cases R

    · exact good_4_7_1
    · exact good_5_7_1
    · exact good_6_7_1
    · exact good_7_7_1
    · exact good_4_9_1
    · exact good_5_9_1
    · exact good_6_9_1
    · exact good_7_9_1
    · exact good_4_11_1
    · exact good_5_11_1
    · exact good_6_11_1
    · exact good_7_11_1
    · exact good_4_27_1
    · exact good_5_27_1
    · exact good_6_27_1
    · exact good_7_27_1
  · interval_cases R
    · exact good_4_27_3
    · exact good_5_27_3
    · exact good_6_27_3
    · exact good_7_27_3
end A262922.Lower.Lanes

namespace A262922.Lower.Lanes
open Finset
variable {R T : ℕ} (b : Lanes R T)
-- Adaptations of four_seeds and many_units from @0thomas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
theorem abs_at_centre {p a P U i u : ℕ} (hp : Nat.Prime p) (hP : P=p^a)
    (ht : T=U*P) (hi : b.M+i=U*u) (hu : ¬p ∣ u)
    (hs : 0 < b.s (i+1)) (hcop : Nat.Coprime P (b.g i)) (hn : ¬P ∣ b.s i) :
    (b.shadow P u i).natAbs = P.gcd (b.s i) * b.g i := by
  have hv : Nat.Coprime P u := hP.symm ▸ (hp.coprime_iff_not_dvd.mpr hu).pow_left a
  let z := b.shadow P u i
  let w := P.gcd z.natAbs
  have hw : w=P.gcd (b.s i) := b.shadow_depth hv
  have hpos : 0 < P := by rw [hP];exact pow_pos hp.pos _
  have hwp : 0 < w := Nat.gcd_pos_of_pos_left _ hpos
  have hwP : w ∣ P := Nat.gcd_dvd_left _ _
  have hwz : w ∣ z.natAbs := Nat.gcd_dvd_right _ _
  have hneq : w ≠ P := fun h =>
    hn (by rw [← h,hw];exact Nat.gcd_dvd_right _ _)
  have hz : 0 < z.natAbs := Nat.pos_of_ne_zero (fun e =>
    hneq (by unfold w;rw [e,Nat.gcd_zero_right]))
  have hpf : p ∣ P/w := by
    have hd : P/w ∣ p^a := hP ▸ Nat.div_dvd_of_dvd hwP
    obtain ⟨n,_,he⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hc := Nat.mul_div_cancel' hwP
    rw [he] at hc ⊢
    exact dvd_pow_self p (fun e => hneq (by rw [e,pow_zero,mul_one] at hc;exact hc))
  let d := z.natAbs/w
  have hdc : Nat.Coprime P d := by
    have hcl : Nat.Coprime (P/w) d :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left z.natAbs hpos)
    rw [hP]
    exact (hcl.of_dvd_left hpf).pow_left a
  have hdp : 0 < d := Nat.div_pos (Nat.le_of_dvd hz hwz) hwp
  have hi0 : b.M+i=U*u+0 := by omega
  have hdg : d ∣ b.g i := b.shadow_divides ht hi0 hs hdc hdp
    (Nat.div_dvd_of_dvd hwz) (dvd_zero _)
  have hgd : b.g i ∣ d := by
    have hh := (b.divides_shadow ht hi0 hs hcop).1
    rw [show d=z.natAbs/w from rfl, Nat.dvd_div_iff_mul_dvd hwz]
    exact (hcop.of_dvd_left hwP).mul_dvd_of_dvd_of_dvd hwz hh
  have hz' : z.natAbs=w*b.g i := by
    rw [← Nat.dvd_antisymm hdg hgd]
    exact (Nat.mul_div_cancel' hwz).symm
  rw [← hw]
  exact hz'

theorem two_units {p c : ℕ} (hp : 0 < p) (hc : 2 ≤ c) (h : c ≤ (c-2)*p) (u : ℕ) :
    2 ≤ ((range c).filter fun a => ¬p ∣ u+a).card := by
  let f := (range c).filter fun a => p ∣ u+a
  have hh : f.card ≤ (range (c-2)).card := by
    apply Finset.card_le_card_of_injOn (fun a => a/p)
    · intro a ha
      apply mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul hp).mpr ((mem_range.mp (mem_filter.mp ha).1).trans_le h)
    · intro a ha d hd he
      have h1 := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ha).2
      have h2 := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hd).2
      have hm : a%p=d%p := Nat.ModEq.add_left_cancel' u (h1.trans h2.symm)
      change a/p=d/p at he
      have hu := Nat.div_add_mod a p
      rw [hm,he,Nat.div_add_mod] at hu
      exact hu.symm
  rw [card_range] at hh
  have ht := card_filter_add_card_filter_not (s:=range c) (fun a => p ∣ u+a)
  rw [card_range] at ht
  change ((range c).filter fun a => p ∣ u+a).card ≤ c-2 at hh
  omega

/- In a clean interval the input immediately preceding a centre must add.
For R ≥ 8 the signed shadow is then greater than P at the centre. -/
set_option maxHeartbeats 600000 in
theorem single_seed {p a P U v u : ℕ} (hp : Nat.Prime p) (hP : P=p^a)
    (ht : T=U*P) (hT : 0 < T) (hR : 8 ≤ R) (hi : b.M+(v+1)=U*u) (hu : ¬p ∣ u)
    (hs0 : 0 < b.s (v+1)) (hcop0 : Nat.Coprime P (b.g v))
    (hs : 0 < b.s (v+1+1)) (hcop : Nat.Coprime P (b.g (v+1))) (hn : ¬P ∣ b.s (v+1)) :
    b.shadow P u (v+1+1) = (P.gcd (b.s (v+1)) : ℤ) := by
  have hg0 : b.g v=1 := by
    have hu' : b.g v ∣ U := hcop0.symm.dvd_of_dvd_mul_right (ht ▸ b.gper v hs0)
    have h : b.g v ∣ b.M+v+1 := by rw [add_assoc,hi];exact dvd_mul_of_dvd_left hu' _
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.gcd_dvd_right _ _)).mpr h)
  obtain ⟨_,hx,hs'⟩ := (b.gupdate v hs0).resolve_right (by rintro ⟨h,_⟩; omega)
  have hlow : (b.M+(v+1)+1)*b.s (v+1) < T*b.x (v+1) := by
    have hb := b.lower hT v
    unfold Bound at hb
    rw [hx,hs']
    nlinarith only [hb,Nat.mul_le_mul_right (b.s v) hR,Nat.mul_le_mul_right T hR]
  have hl : u*b.s (v+1)+P < P*b.x (v+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=U)
    have hslo : T ≤ b.s (v+1) := by omega
    rw [Nat.add_mul] at hlow
    rw [Nat.mul_add,← Nat.mul_assoc,← hi,← ht,← Nat.mul_assoc,← ht]
    omega
  have hspos : (P : ℤ) < b.shadow P u (v+1) := by
    unfold shadow
    have he : (u:ℤ)*b.s (v+1)+P < (P:ℤ)*b.x (v+1) := by exact_mod_cast hl
    omega
  have ha := b.abs_at_centre hp hP ht hi hu hs hcop hn
  have hpos : 0 < P := by rw [hP];exact pow_pos hp.pos _
  have hle := Nat.gcd_le_left (b.s (v+1)) hpos
  have hgne : b.g (v+1) ≠ 1 := by intro e;rw [e,mul_one] at ha;omega
  have hstep := b.shadow_step (u:=u) (j:=0) ht (by simpa using hi) hs
  rw [if_neg hgne,add_zero] at hstep
  have hval : b.shadow P u (v+1) = ((P.gcd (b.s (v+1)) : ℤ) * b.g (v+1)) := by
    rw [← Nat.cast_mul,← ha,Int.natCast_natAbs,abs_of_pos (by omega)]
  exact mul_right_cancel₀ (by exact_mod_cast (b.gpos (v+1)).ne' : (b.g (v+1):ℤ) ≠ 0)
    (hstep.trans hval)

end A262922.Lower.Lanes


namespace A262922.Lower.Lanes
open Finset
variable {R T : ℕ} (b : Lanes R T)

set_option maxHeartbeats 1300000 in
theorem special_clean {p a P U i k : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) (hP : P=p^a)
    (ht : T=U*P) (hu : 0<U) (hbig : 6*T < 2^k) (hk : 180 ≤ k)
    (hR : 4 ≤ R) (hc : CentreCase P (P.gcd (b.s i)))
    (hs : ∀ l, l < 3*U+4*k+6 → 0 < b.s (i+l+1) ∧ Nat.Coprime P (b.g (i+l)))
    (hd : ∀ l, l ≤ 2*U+252 → T ∣ cycleMod*b.s (i+l)) : False := by
  let w := P.gcd (b.s i)
  have hpos : 0 < P := by rw [hP];exact pow_pos hp.pos _
  have hT : 0 < T := ht.symm ▸ Nat.mul_pos hu hpos
  have hwidth : 7 ≤ P/w := by
    change CentreCase P w at hc
    unfold CentreCase at hc
    rcases hc.2 with h|⟨h,h'⟩
    · rw [h,Nat.div_one];omega
    · rw [h,h']; decide
  have hw : P ∣ T := ⟨U,ht.trans (Nat.mul_comm _ _)⟩
  have he (l : ℕ) (hl : l ≤ 3*U+4*k+6) : P.gcd (b.s (i+l))=w := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have hh := hs l hl
      rw [← Nat.add_assoc,b.one_depth hw hh.1 hh.2]
      exact ih (by omega)
  obtain ⟨d,u,hdU,hm⟩ := multiple_after hu (b.M+i+1)
  let v (j : ℕ) := i+(d+U*j)
  let t (j : ℕ) := v j+1
  have tm (j : ℕ) : b.M+t j=U*(u+j) := by
    unfold t v
    rw [Nat.mul_add,← hm]
    omega
  have width (j : ℕ) (hj : j<3) : d+U*j<3*U := by
    have h := Nat.mul_le_mul_left U (show j ≤ 2 by omega)
    omega
  have clean (j : ℕ) (hj : j<3) (l : ℕ) (hl : l ≤ 4*k+1) :
      0 < b.s (t j+l+1) ∧ Nat.Coprime P (b.g (t j+l)) := by
    have hh := width j hj
    rw [show t j+l=i+(d+U*j+1+l) by unfold t v;omega]
    exact hs _ (by omega)
  have hwj (j : ℕ) (hj : j<3) : P.gcd (b.s (t j))=w := by
    change P.gcd (b.s (i+(d+U*j)+1))=w
    rw [Nat.add_assoc i]; exact he _ (by have := width j hj;omega)
  have hmiss (j : ℕ) (hj : j<3) : ¬ P ∣ b.s (t j) := by
    intro h
    have h' := hwj j hj
    rw [Nat.gcd_eq_left h] at h'
    rw [← h', Nat.div_self hpos] at hwidth
    omega
  by_cases hR' : R ≤ 7
  · obtain ⟨j,hj,hn⟩ : ∃ j : ℕ, j < 2 ∧ ¬ p ∣ u+j := by
      by_cases h : p ∣ u
      · refine ⟨1,by decide,fun h' => ?_⟩
        have := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_iff_right h).mpr h')
        omega
      · exact ⟨0,by decide,h⟩
    have hj' : j<3 := by omega
    have h := clean j hj' 0 (by omega)
    have hseed := b.four_seeds hp hP ht (tm j) hn h.1 h.2 (hmiss j hj')
    rw [hwj j hj'] at hseed
    have hf := every_case hR hR' hc _ hseed
    have hwj' : d+U*j<2*U := by
      have := Nat.mul_le_mul_left U (show j ≤ 1 by omega)
      omega
    have scaled (l : ℕ) (hl : l ≤ 250) : T ∣ cycleMod*b.s (t j+1+l) := by
      rw [show t j+1+l=i+(d+U*j+2+l) by unfold t v;omega]
      exact hd _ (by omega)
    obtain ⟨x,hx⟩ := scaled 0 (by omega)
    simp only [Nat.add_zero] at hx
    have hx0 : 0 < x := by
      have := Nat.mul_pos cycleMod_pos h.1
      simp only [add_zero] at this
      rw [hx] at this
      by_contra! nh; rw [show x=0 by omega,mul_zero] at this;omega
    have hxb : x ≤ 6*cycleMod := by
      apply Nat.le_of_mul_le_mul_left _ hT
      rw [← hx]
      exact (Nat.mul_le_mul_left _ (b.cap _)).trans (le_of_eq (by ring))
    refine b.follow_false (i:=t j+1) (u:=u+j) (d:=1) (a:=0) (f:=250) (j:=1)
      ht hT (Nat.gcd_dvd_left _ _) hx0 hxb (by decide) (by have := tm j;omega)
      (by rw [add_zero,one_mul,hx,mul_comm]) ?_ (scaled 250 le_rfl) hf
    intro l hl
    rw [Nat.add_assoc (t j) 1 l]
    exact clean j hj' _ (by omega)
  have different (j : ℕ) (hj : j<3) (hn : ¬ p ∣ u+j) :
      b.shadow P (u+j) (t j+1) = (w:ℤ) := by
    have h := clean j hj 0 (by omega)
    have hp' : 0 < b.s (v j+1) ∧ Nat.Coprime P (b.g (v j)) :=
      hs _ (by have := width j hj;omega)
    rw [← hwj j hj]
    exact b.single_seed hp hP ht hT (by omega) (tm j) hn hp'.1 hp'.2 h.1 h.2 (hmiss j hj)
  have hcard := two_units hp.pos (by decide : 2 ≤ 3)
    (by rw [show 3-2=1 by decide,one_mul];omega) u
  obtain ⟨r,hr,s,hs',hne⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  obtain ⟨hs',hs''⟩ := mem_filter.mp hs'
  have hr3 := mem_range.mp hr
  have hs3 := mem_range.mp hs'
  have hmod := b.center_match ht hpos (tm r) (tm s) (clean r hr3) (clean s hs3)
    ((different r hr3 hr').trans (different s hs3 hs'').symm) hbig
  have heq := clean r hr3 0 (by omega)
  rw [b.one_depth hw heq.1 heq.2,hwj r hr3] at hmod
  exact hne ((hmod.add_left_cancel' u).eq_of_lt_of_lt (by omega) (by omega))

end A262922.Lower.Lanes

namespace A262922.Lower.Lanes
open Finset
variable {R T : ℕ} (b : Lanes R T)

set_option maxHeartbeats 1300000 in
theorem special_exclude {p a P i L : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p)
    (he : P = p^a) (hpt : P ∣ T)
    (hT : 2^180 ≤ T) (hR : 4 ≤ R) (hL : 49*T ≤ 100*L)
    (hs : ∀ l, l < L → 0 < b.s (i+l+1))
    (hx : ((P=7 ∨ P=9 ∨ P=11) ∧ ¬ p ∣ b.s i) ∨
      (P=27 ∧ p=3 ∧ ¬ 9 ∣ b.s i)) : False := by
  let n := Nat.log 2 T
  let k := n+4
  have ht : 0<T := by omega
  have hlog : 180 ≤ n := Nat.le_log_of_pow_le (by decide) hT
  have hbig : 6*T < 2^k := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
    change T < 2^(n+1) at this
    rw [show k=n+1+3 from rfl,pow_add]
    omega
  have heps : 100*(4*k+6) ≤ T := by
    have h := (error_small n hlog).trans (Nat.pow_log_le_self _ ht.ne')
    unfold k
    exact (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100*(n+4))).trans h
  have hp7 : 7 ≤ P := by omega
  have hap : 1 ≤ a := Nat.pos_of_ne_zero fun h => by rw [h,pow_zero] at he;omega
  have hpT : p ∣ T := by rw [he] at hpt;exact (dvd_pow_self p (by omega : a ≠ 0)).trans hpt
  obtain ⟨U,hU⟩ := hpt
  have hu : 0<U := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hU;omega
  have h7 := Nat.mul_le_mul_right U hp7
  rw [← hU] at h7
  let W := 3*U+4*k+6
  have range_ok (j : ℕ) (hj : j ≤ W) (hj' : j=0 ∨ P=27) :
      j+W ≤ L ∧ 10*(j+2*U+252)+T ≤ 10*L := by
    unfold W at *
    rcases hj' with h|h
    · omega
    · rw [h] at hU
      omega
  have hit (j : ℕ) (hj : j ≤ W) (hj' : j=0 ∨ P=27)
      (hc : CentreCase P (P.gcd (b.s (i+j)))) :
      ∃ l, l < W ∧ p ∣ b.g (i+j+l) := by
    obtain ⟨h₁,h₂⟩ := range_ok j hj hj'
    by_contra! h
    refine b.special_clean hp h3 he (hU.trans (Nat.mul_comm _ _)) hu hbig
      (by unfold k;omega) hR hc ?_ ?_
    · intro l hl
      change l < W at hl
      refine ⟨?_,he.symm ▸ (hp.coprime_iff_not_dvd.mpr (h l hl)).pow_left a⟩
      rw [Nat.add_assoc i]
      exact hs _ (by omega)
    · intro l hl
      apply b.common_scale (L:=L-(j+l)) hT (by omega)
      intro r hr
      rw [Nat.add_assoc i j l, Nat.add_assoc i (j+l) r]
      exact hs _ (by omega)
  have one (j : ℕ) (hj : j ≤ W) (hj' : j=0 ∨ P=27) (hn : ¬ p ∣ b.s (i+j)) : False := by
    have hq : P.gcd (b.s (i+j))=1 := by
      rw [he]
      exact (hp.coprime_iff_not_dvd.mpr hn).pow_left a
    obtain ⟨l,hl,hd⟩ := hit j hj hj' ⟨by omega,Or.inl hq⟩
    have h₁ := (range_ok j hj hj').1
    have hh (v : ℕ) (hv : v<W) : 0 < b.s (i+j+v+1) := by
      rw [Nat.add_assoc i]
      exact hs _ (by omega)
    exact b.propagate_miss (l:=l) hpT hn (fun v hv => hh v (hv.trans hl))
      (hd.trans (b.gdvd _ (hh l hl)))
  rcases hx with ⟨_,hn⟩|⟨h27,hp3,h9⟩
  · exact one 0 (by omega) (Or.inl rfl) hn
  have hc : CentreCase P (P.gcd (b.s (i+0))) := by
    refine ⟨by omega,?_⟩
    have h₁ := Nat.gcd_dvd_left P (b.s i)
    have h₂ := Nat.gcd_dvd_right P (b.s i)
    have h₃ : P.gcd (b.s i) ∣ 27 := h₁.trans (dvd_of_eq h27)
    have hd : P.gcd (b.s i)=1 ∨ P.gcd (b.s i)=3 ∨ 9 ∣ P.gcd (b.s i) := by
      have aux : ∀ d : ℕ, d ∣ 27 → d=1 ∨ d=3 ∨ 9 ∣ d := by
        intro d hv
        have := Nat.le_of_dvd (by decide : 0<27) hv
        interval_cases d <;> first | decide | contradiction
      exact aux _ h₃
    rcases hd with hd|hd|hd
    · exact Or.inl hd
    · exact Or.inr ⟨h27,hd⟩
    · exact (h9 (hd.trans h₂)).elim
  obtain ⟨l,hl,hd⟩ := hit 0 (by omega) (Or.inl rfl) hc
  have h₁ := (range_ok 0 (by omega) (Or.inl rfl)).1
  have h9T : 9 ∣ T := (show 9 ∣ P by rw [h27];decide).trans ⟨U,hU⟩
  apply one (l+1) (by omega) (Or.inr h27)
  intro hn
  apply b.propagate_miss (l:=l) h9T h9 (fun r hr => hs r (by omega))
  rw [← Nat.add_assoc] at hn
  rcases b.gupdate (i+l) (hs l (by omega)) with ⟨h1,_⟩|⟨_,_,he'⟩
  · have := Nat.le_of_dvd (b.gpos _) hd
    simp only [Nat.add_zero] at this;omega
  · rw [← he']
    rw [hp3] at hn hd
    exact Nat.mul_dvd_mul hn hd

end A262922.Lower.Lanes

namespace A262922.Lower.Lanes
variable {R T : ℕ} (b : Lanes R T)

set_option maxHeartbeats 1200000 in
theorem divide_thirty {i L : ℕ} (hT : 2^180 ≤ T) (hR : 4 ≤ R) (hL : 49*T ≤ 100*L)
    (hs : ∀ l, l < L → 0 < b.s (i+l+1)) : T ∣ 30*b.s i := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp hpa
  by_contra hn
  have ha : 1 ≤ a := Nat.pos_of_ne_zero fun h => by
    rw [h,pow_zero] at hn; exact hn (one_dvd _)
  have hm : ¬ p^(a-1+1) ∣ b.s i := by
    rw [Nat.sub_add_cancel ha];exact fun h => hn (dvd_mul_of_dvd_right h _)
  have cost (c d r : ℕ) (hc : p=2 ∧ c=1 ∨ 5 ≤ c ∧ c ≤ (c-5)*p ∧ c ≤ p^d)
      (hd : 1 ≤ d) (he : r+d = a) (h : ¬ p^(r+1) ∣ b.s i)
      (hw : 100*((r+1)*c) ≤ 47*p^a) : False := by
    have := b.width_cut hp hpa hT hc hd he h hs hw
    omega
  have easy (c d r : ℕ) (he : r+d=a) (hw : 100*c ≤ 47*p^d) :
      100*((r+1)*c) ≤ 47*p^a := by
    have hq : r+1 ≤ p^r := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le r)
    calc
      _ = (r+1)*(100*c) := by ring
      _ ≤ p^r*(47*p^d) := Nat.mul_le_mul hq hw
      _ = _ := by rw [← he,pow_add];ring
  by_cases h13 : 13 ≤ p
  · apply cost 6 1 (a-1) (Or.inr ⟨by decide,by omega,by rw [pow_one];omega⟩)
      le_rfl (by omega) hm
    exact easy 6 1 _ (by omega) (by rw [pow_one];omega)
  have hp' : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 := by
    have := hp.two_le
    interval_cases p <;> first | omega | norm_num at hp
  by_cases h7 : 7 ≤ p
  · by_cases h1 : a=1
    · subst a
      rw [pow_one] at hpa
      exact b.special_exclude hp (by omega) (show p=p^1 by rw [pow_one]) hpa hT hR hL hs
        (Or.inl ⟨by omega,by simpa using hm⟩)
    apply cost 6 1 (a-1) (Or.inr ⟨by decide,by omega,by rw [pow_one];omega⟩)
      le_rfl (by omega) hm
    have h := twice_pow (p:=p) (r:=a-1) (by omega) (by omega)
    have h' := Nat.mul_le_mul_left (p^(a-1)) h7
    rw [← pow_succ, Nat.sub_add_cancel ha] at h'
    omega
  have hdvd : p ∣ 30 := by
    have : p=2 ∨ p=3 ∨ p=5 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  have ha2 : 2 ≤ a := by
    by_contra! hl
    exact hn (by rw [show a=1 by omega,pow_one];exact dvd_mul_of_dvd_left hdvd _)
  have hm2 : ¬ p^(a-2+1) ∣ b.s i := by
    intro h;apply hn
    have := Nat.mul_dvd_mul hdvd h
    rwa [← pow_succ',show a-2+1+1=a by omega] at this
  by_cases h2 : p=2
  · exact cost 1 2 (a-2) (Or.inl ⟨h2,rfl⟩) (by decide) (by omega) hm2
      (easy 1 2 _ (by omega) (by rw [h2];decide))
  by_cases h5 : p=5
  · exact cost 8 2 (a-2) (Or.inr ⟨by decide,by omega,by rw [h5];decide⟩)
      (by decide) (by omega) hm2 (easy 8 2 _ (by omega) (by rw [h5];decide))
  have hp3 : p=3 := by omega
  subst p
  by_cases h4 : 4 ≤ a
  · apply cost 8 2 (a-2) (Or.inr ⟨by decide,by decide,by decide⟩)
      (by decide) (by omega) hm2
    have := twice_pow (p:=3) (r:=a-2) (by decide) (by omega)
    have e : 3^a = 3^(a-2)*9 := by
      conv_lhs => rw [show a=a-2+2 by omega,pow_add]
      rfl
    omega
  have : a=2 ∨ a=3 := by omega
  rcases this with rfl|rfl
  · exact b.special_exclude hp le_rfl (show 9=3^2 by decide) hpa hT hR hL hs
      (Or.inl ⟨by omega,hm2⟩)
  · exact b.special_exclude hp le_rfl (show 27=3^3 by decide) hpa hT hR hL hs
      (Or.inr ⟨rfl,rfl,hm2⟩)

end A262922.Lower.Lanes
namespace A262922.Lower.Lanes
variable {R T : ℕ} (b : Lanes R T)

-- Adapted from binary_clean by @0thomas to a common multiple of the gcds.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
theorem odd_short {U i L : ℕ} (hu : 0 < U)
    (hs : ∀ l, l < L → 0 < b.s (i+l+1))
    (hg : ∀ l, l < L → b.g (i+l) ∣ U)
    (ho : ∀ l, l < L → ¬ 2 ∣ b.g (i+l)) :
    L < U+6 := by
  by_contra! hL
  obtain ⟨d,u,hd,hm⟩ := multiple_after hu (b.M+i+2)
  have one (l : ℕ) (hl : l < L) (hh : l=d ∨ l=d+1 ∨ l=d+3 ∨ l=d+4) :
      b.g (i+l)=1 := by
    have hg := hg l hl
    have hc : b.g (i+l) ∣ b.M+i+2+d := by
      rw [hm]
      exact dvd_mul_of_dvd_left hg _
    have hb : b.g (i+l) ∣ b.M+(i+l) := Nat.gcd_dvd_right _ _
    have h2 : b.g (i+l) ∣ 2 := by
      rcases hh with h|h|h|h
      · simpa only [show b.M+i+2+d-(b.M+(i+l))=2 by omega] using Nat.dvd_sub hc hb
      · exact (show b.g (i+l) ∣ 1 by
          simpa only [show b.M+i+2+d-(b.M+(i+l))=1 by omega] using Nat.dvd_sub hc hb).trans (one_dvd _)
      · exact (show b.g (i+l) ∣ 1 by
          simpa only [show b.M+(i+l)-(b.M+i+2+d)=1 by omega] using Nat.dvd_sub hb hc).trans (one_dvd _)
      · simpa only [show b.M+(i+l)-(b.M+i+2+d)=2 by omega] using Nat.dvd_sub hb hc
    exact ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_right (fun he => ho l hl (by rw [he]))
  obtain ⟨r,hr,he⟩ : ∃ r, (r=d ∨ r=d+3) ∧ 2 ∣ b.M+(i+r) := by
    by_cases h : 2 ∣ b.M+(i+d)
    · exact ⟨d,Or.inl rfl,h⟩
    · exact ⟨d+3,Or.inr rfl,by omega⟩
  apply ho (r+2) (by omega)
  rw [← Nat.add_assoc]
  apply b.gpair (i+r) (hs r (by omega)) _ he (one r (by omega) (by omega))
  · rw [Nat.add_assoc]
    exact one (r+1) (by omega) (by omega)
  · rw [Nat.add_assoc i]
    exact hs (r+1) (by omega)

set_option maxHeartbeats 1000000 in
theorem odd_drop {j : ℕ} (he : 2 ∣ b.M+j)
    (hs : ∀ l, l≤2 → 0 < b.s (j+l+1))
    (ho : ∀ l, l≤2 → ¬ 2 ∣ b.g (j+l)) :
    3*b.s (j+2) ≤ b.s j + 3*T := by
  have upd (l : ℕ) (hl : l≤2) :
      (b.g (j+l)=1 ∧ b.s (j+l+1)=b.s (j+l)+T) ∨ 3*b.s (j+l+1) ≤ b.s (j+l) := by
    rcases b.gupdate (j+l) (hs l hl) with ⟨h,_,e⟩|⟨h,_,e⟩
    · exact Or.inl ⟨h,e⟩
    · have hx := ho l hl
      have hh := Nat.mul_le_mul_left (b.s (j+l+1)) (show 3≤b.g (j+l) by omega)
      rw [e] at hh
      omega
  have h0 := upd 0 (by omega)
  have h1 := upd 1 (by omega)
  rw [show j+1+1=j+2 by omega] at h1
  simp only [add_zero] at h0
  rcases h0 with ⟨g0,h0⟩|h0 <;> rcases h1 with ⟨g1,h1⟩|h1
  · exact (ho 2 le_rfl (b.gpair j (hs 0 (by omega)) (hs 1 (by omega)) he g0 g1)).elim
  all_goals omega

set_option maxHeartbeats 1800000 in
theorem short_odd_gcd {i L : ℕ} (ht : 0<T) (hL : cycleMod+11 ≤ L)
    (hs : ∀ l, l<L → 0 < b.s (i+l+1))
    (hd : ∀ l, l≤L → T ∣ 30*b.s (i+l)) : T ∣ 15*b.s i := by
  by_contra hn
  have hn' (l : ℕ) (hl : l≤L) : ¬T ∣ 15*b.s (i+l) := by
    induction l with
    | zero => exact hn
    | succ l ih =>
      intro hv
      apply ih (by omega)
      rw [← Nat.add_assoc i] at hv
      rcases b.gupdate (i+l) (hs l hl) with ⟨_,_,he⟩|⟨_,_,he⟩
      · rw [he,Nat.mul_add] at hv
        exact (Nat.dvd_add_iff_left (dvd_mul_left T 15)).mpr hv
      · rw [← he,← mul_assoc]
        exact dvd_mul_of_dvd_left hv _
  have ho (l : ℕ) (hl : l<L) : ¬ 2 ∣ b.g (i+l) := by
    intro he
    apply hn' l hl.le
    rcases b.gupdate (i+l) (hs l hl) with ⟨h,_,_⟩|⟨_,_,h⟩
    · omega
    obtain ⟨z,hz⟩ := he
    rw [← h,hz,show 15*(b.s (i+l+1)*(2*z))=30*b.s (i+(l+1))*z by rw [← add_assoc i];ring]
    exact dvd_mul_of_dvd_left (hd _ hl) _
  have pair (l : ℕ) (hl : l+2<L) (he : 2 ∣ b.M+(i+l)) :
      3*b.s (i+l+2) ≤ b.s (i+l)+3*T := by
    apply b.odd_drop he
    · intro r hr;rw [Nat.add_assoc i];exact hs _ (by omega)
    · intro r hr;rw [Nat.add_assoc i];exact ho _ (by omega)
  have low (l : ℕ) (hl : l+4<L) (he : 2 ∣ b.M+(i+l)) : b.s (i+l+4) ≤ 2*T := by
    have h1 := pair l (by omega) he
    have h2 := pair (l+2) (by omega) (by omega)
    rw [← Nat.add_assoc i] at h2
    rw [show i+l+2+2=i+l+4 by omega] at h2
    have := b.cap (i+l)
    omega
  have bound (l : ℕ) (ha : 5≤l) (hl : l<L) : b.s (i+l) ≤ 3*T := by
    by_cases h : 2 ∣ b.M+(i+l)
    · have hh := low (l-4) (by omega) (by omega)
      rw [show i+(l-4)+4=i+l by omega] at hh
      omega
    · have hh := low (l-5) (by omega) (by omega)
      rw [show i+(l-5)+4=i+(l-1) by omega] at hh
      have ht' := hs (l-1) (by omega)
      rcases b.gupdate _ ht' with ⟨_,_,e⟩|⟨_,_,e⟩
      · rw [show i+(l-1)+1=i+l by omega] at e;omega
      · have := Nat.le_mul_of_pos_right (b.s (i+(l-1)+1)) (b.gpos (i+(l-1)))
        rw [e,show i+(l-1)+1=i+l by omega] at this
        omega
  have hg (l : ℕ) (ha : 5≤l) (hl : l<L) : b.g (i+l) ≤ 90 := by
    have h1 := hd (l+1) hl
    rw [← Nat.add_assoc i] at h1
    have h2 := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<30) (hs l hl)) h1
    rcases b.gupdate (i+l) (hs l hl) with ⟨he,_,_⟩|⟨_,_,he⟩
    · omega
    apply Nat.le_of_mul_le_mul_left _ ht
    have h3 := Nat.mul_le_mul_right (b.g (i+l)) h2
    rw [Nat.mul_assoc,he] at h3
    have := bound l ha hl
    omega
  apply (not_lt_of_ge (show cycleMod+6 ≤ L-5 by omega))
  apply b.odd_short (i:=i+5) cycleMod_pos
  · intro l hl;rw [Nat.add_assoc i];exact hs _ (by omega)
  · intro l hl;rw [Nat.add_assoc i]
    exact (dvd_mul_left _ 15).trans (divides_cycle (b.gpos _) (hg _ (by omega) (by omega)))
  · intro l hl;rw [Nat.add_assoc i];exact ho _ (by omega)

end A262922.Lower.Lanes
namespace A262922.Lower.Lanes
variable {R T : ℕ} (b : Lanes R T)

-- Adapted from small_at and no_excursion by @0thomas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
set_option maxHeartbeats 1200000 in
theorem small_half {i k : ℕ} (hT : 2^180 ≤ T) (hR : 4 ≤ R) (hk : 6*T < 2^k)
    (hx : b.x 0 ≤ 6*T) (ho : ∀ j, 2*(j+1) < T → b.noReset j)
    (hi : 8*k ≤ i) (hi' : 100*(i+cycleMod+15) ≤ T) : b.Small i := by
  have ht : 0 < T := by omega
  have he (j : ℕ) (hj : 8*k ≤ j) (hj' : 2*j < T) :
      T*b.x j ≤ (b.M+j+R)*b.s j :=
    b.excess_gone hk hx hj (fun l hl => ho l (by omega))
  have hs (j : ℕ) (hj : 8*k ≤ j) (hj' : 2*j < T) : 0 < b.s j := by
    have hh := he j hj hj'
    have hp := Nat.mul_pos ht (b.xpos j)
    by_contra! h
    rw [show b.s j=0 by omega,mul_zero] at hh
    omega
  have hp := hs i hi (by omega)
  have heq : T*b.rise i=15*b.s i := by
    apply Nat.mul_div_cancel'
    apply b.short_odd_gcd (L:=cycleMod+11) ht le_rfl
    · intro l hl; exact hs _ (by omega) (by omega)
    · intro l hl
      apply b.divide_thirty (L:=T/2-(i+l+1)) hT hR (by omega)
      intro j hj; exact hs _ (by omega) (by omega)
  have hr : 0 < b.rise i := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at heq;omega)
  have hb : b.rise i ≤ 90 := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [heq]
    have := b.cap i
    omega
  have hscale : T*((b.M+i+R)*b.rise i) = 15*((b.M+i+R)*b.s i) := by
    rw [Nat.mul_left_comm,heq,Nat.mul_left_comm]
  have hlow : 15*b.x i ≤ (b.M+i+R)*b.rise i := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [hscale,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (he i hi (by omega))
  have hhigh : (b.M+i+R)*b.rise i < 15*b.x i+630 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=T)
    rw [hscale,Nat.mul_add,Nat.mul_left_comm T 15]
    have hv := b.lower ht i
    unfold Bound at hv
    have := b.cap i
    omega
  exact ⟨hp,heq,hr,hb,by unfold lag;omega,by unfold lag;omega⟩

set_option maxRecDepth 4000 in
theorem double_room (n : ℕ) (hn : 180 ≤ n) :
    100*(8*(n+4)+(lifts (n+10)+1)*2^150+cycleMod+15) ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 n]
    unfold lifts cycleMod at *
    nlinarith only [ih,h]

theorem no_half (cert : ∀ r, 4 ≤ r → r ≤ 125 → Large.check r = true) (ht : 0 < T) (hr : 4 ≤ R)
    (hx : b.x 0 ≤ 6*T) (hf : ∀ t, b.x (t*T)=b.x 0)
    (ho : ∀ j, 2*(j+1) < T → b.noReset j)
    (hex : ∃ j, R ≤ j ∧ 0 < b.s j ∧ T*b.x j=b.s j*(b.M+j)) :
    False := by
  obtain ⟨j,hj,hp,ha⟩ := hex
  let n := Nat.log 2 T
  let k := n+4
  have hk : 6*T < 2^k := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
    change T < 2^(n+1) at this
    rw [show k=n+1+3 from rfl,pow_add]
    omega
  have hc : 2^(R-6) ≤ 6*T := by
    by_cases h : 6 ≤ R
    · exact (Nat.le_mul_of_pos_left _ hp).trans (b.aligned_cost ht (by omega) (by omega) hp ha)
    · rw [show R-6=0 by omega,pow_zero]
      omega
  have hR : R ≤ n+10 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ R-6 by unfold k;omega)
    omega
  have hT : 2^180 ≤ T := by
    by_cases h : R ≤ 125
    · exact Large.huge_of_check b ht hr (cert R hr h)
    · exact b.price_terminal ht (by omega) hj hp ha
  have hn : 180 ≤ n := Nat.le_log_of_pow_le (by decide) hT
  apply b.force_repeat (a:=8*k) ht (by unfold k;omega) _ hf
  intro l hl hl'
  apply b.small_half hT hr hk hx ho hl
  have hv := (double_room n hn).trans (Nat.pow_log_le_self _ ht.ne')
  unfold k lifts at *
  omega

end A262922.Lower.Lanes

open A262922 OMA.S_oeis_a262922
namespace A262922.Double

-- Growth and slope bounds from @Takagi-Masao, following the R1 four-step argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R2.lean (via LTS Wiki)
-- The four-step bound and growth proof are from the published R1 reduction.
private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

private theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn' with rfl | rfl | rfl | rfl <;> omega


private theorem progression_slope_bound {R u T N z : ℕ} (hz : N ≤ z)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    sequence R u (z + T) - sequence R u z ≤ 6 * T := by
  let s := sequence R u (z + T) - sequence R u z
  change s ≤ 6 * T
  by_contra! hx
  let k := u + 6 * (z + R + 6) + 1
  have hlo := Nat.mul_le_mul_left k (show 6 * T + 1 ≤ s by omega)
  have hup := growth R u (z + k * T)
  rw [affine_of_second_differences hqp hz k] at hup
  change sequence R u z + k * s ≤ _ at hup
  dsimp [k] at hlo hup
  nlinarith only [hlo, hup, Nat.zero_le (sequence R u z)]

-- Positivity from @bdharris26.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R2.H2.R2.H2.R2.lean (via LTS Wiki)
private theorem pos {R u : ℕ} (hu : 0 < u) (i : ℕ) : 0 < sequence R u i := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

end A262922.Double

open A262922.Double A262922.Lower OMA.R_oeis_a262922_R2_H2_R2_H2_R2

-- Among two reset residues there is a gap of at least half the period.
-- Work from the flat lane immediately following the reset at its left end.
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a262922_R2_H2_R2_H2_R2.H1 := by
  intro R u T N hR hu ht _ _ _
  dsimp only
  intro h _ _ x y px py _ classes
  let a := sequence R u
  let s (i : ℕ) := a (i+T) - a i
  let reset (i : ℕ) := N ≤ i ∧ a i < a (i+T) ∧ T*a i=s i*(i+2)
  obtain ⟨z,hz,clean⟩ : ∃ z, reset z ∧ ∀ j, 2*(j+1)<T → ¬ reset (z+1+j) := by
    by_contra! hbad
    obtain ⟨j,hj,rj⟩ := hbad x px
    obtain ⟨k,hk,rk⟩ := hbad y py
    have gap (v d : ℕ) (hd : 2*(d+1)<T) : (v+1+d)%T≠v%T := by
      intro eq
      have hv := (Nat.modEq_iff_dvd' (by omega : v ≤ v+1+d)).mp
        (show v ≡ v+1+d [MOD T] from eq.symm)
      have := Nat.le_of_dvd (by omega : 0<v+1+d-v) hv
      omega
    have ej : x+1+j ≡ y [MOD T] := (classes _ rj).resolve_left (gap x j hj)
    have ek : y+1+k ≡ x [MOD T] := (classes _ rk).resolve_right (gap y k hk)
    have ez : x+(j+k+2) ≡ x [MOD T] := by
      rw [show x+(j+k+2)=x+1+j+(1+k) by omega]
      exact (ej.add_right (1+k)).trans (by rw [← Nat.add_assoc];exact ek)
    have hd := (Nat.modEq_iff_dvd' (show x ≤ x+(j+k+2) by omega)).mp ez.symm
    have := Nat.le_of_dvd (by omega : 0<x+(j+k+2)-x) hd
    omega
  have hn : N ≤ z := hz.1
  have lane (i k : ℕ) (hi : N ≤ i) : a (i+k*T)=a i+k*s i :=
    A262922.affine_of_second_differences h hi k
  have law (i : ℕ) (hi : N ≤ i) : Law T R (i+2) (a i) (s i) (a (i+1)) (s (i+1)) := by
    intro k
    rw [← lane (i+1) k (by omega), show i+1+k*T=i+k*T+1 by omega,
      show i+2+k*T=i+k*T+2 by omega, ← lane i k hi]
    unfold a
    rw [OMA.S_oeis_a262922.sequence]
  obtain ⟨hp,hzero⟩ := proportional_reset hu ht h hn hz.2
  change 0 < s z at hp
  change s (z+1) = 0 at hzero
  have hprop : T*a z=s z*(z+2) := hz.2.2
  let b : Lanes R T := ⟨z+1+2, fun j => a (z+1+j), fun j => s (z+1+j), by omega,
    fun j => A262922.Double.pos (R:=R) hu (z+1+j), fun j => progression_slope_bound (z:=z+1+j) (by omega) h, hzero, by
      intro j
      rw [show z+1+2+j=z+1+j+2 by omega]
      simpa only [← Nat.add_assoc] using law (z+1+j) (by omega)⟩
  apply b.no_half Large.cert4_125 ht hR
  · have hh := law z hn
    rw [hzero] at hh
    let m := z+2
    have hm := Nat.mod_lt m ht
    have hm' : T ∣ m+(T-m%T) := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [← Nat.mod_add_mod m T, Nat.add_sub_of_le hm.le,Nat.mod_self]
    have hb := reset_return ht (by omega : 0 < m) (by omega : 0 < T-m%T)
      hm' hp (progression_slope_bound hn h) hprop hh
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · intro t
    change a (z+1+t*T)=a (z+1)
    rw [lane _ _ (by omega),hzero,mul_zero,add_zero]
  · intro j hj
    rintro ⟨hp',_,he'⟩
    apply clean j hj
    change 0<s (z+1+j) at hp'
    change T*a (z+1+j)=s (z+1+j)*(z+1+2+j) at he'
    rw [show z+1+2+j=z+1+j+2 by omega] at he'
    exact ⟨by omega,by unfold s at hp';omega,he'⟩
  · let k := R+1
    let j := k*T-1
    have hk : R+1 ≤ k*T := Nat.le_mul_of_pos_right _ ht
    have hj : z+1+j=z+k*T := by unfold j;omega
    have hs : s (z+k*T)=s z := by
      change a (z+k*T+T)-a (z+k*T)=s z
      rw [show z+k*T+T=z+(k+1)*T by ring,lane z (k+1) hn,lane z k hn,Nat.succ_mul]
      omega
    refine ⟨j,by unfold j;omega,?_,?_⟩
    · change 0<s (z+1+j)
      rw [hj,hs];exact hp
    · change T*a (z+1+j)=s (z+1+j)*(z+1+2+j)
      rw [hj,hs,lane z k hn,show z+1+2+j=z+2+k*T by omega]
      nlinarith only [hprop]
