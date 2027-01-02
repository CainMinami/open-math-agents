import OMAReductions.R_mo_249345_c2_R1_H3_R1

-- Step mo-249345-c2.R1.H3.R1.H4: hypothesis H4 of reduction mo-249345-c2.R1.H3.R1
-- Credit: @Cameron-Lyons
-- Builds on @nikcron's three-packet reduction, including its gap,
-- restoration, and upper_exclusion lemmas.
-- https://github.com/lefttosolve2/open-math-agents/pull/424469
-- Related observation on light rows by @PythonProgrammer77
-- https://github.com/lefttosolve2/open-math-agents/pull/424469#issuecomment-8269896737

open Finset
namespace TightLoad


/- Four explicit packings of the eight blocks. -/
set_option maxHeartbeats 3000000 in
lemma pack_four {k a b c x u v t w : ℕ}
    (ab : a ≤ b) (top : 8*k ≤ 3*c) (mass : a+b+c = 7*k)
    (sm : x+k < a) (xu : x ≤ u) (va : v+a < 7*k)
    (uc : u < c) (lower : 4*k+x ≤ u+v)
    (ct : c ≤ t) (tw : t ≤ w) (low : t+w < 6*k)
    (near : 9*k ≤ t+w+x+a)
    (gb : b ≤ u ∨ 7*k ≤ b+x+v) (gc : 7*k ≤ c+x+v)
    (ea : 3*(u+v) < 17*k ∨ 3*a+u+4*v < 24*k ∨ 4*u+v < 3*k+3*a)
    (ec : 3*(u+v) < 17*k ∨ 3*c+u+4*v < 24*k ∨ 4*u+v < 3*k+3*c) :
    (6*k ≤ v+w ∧ v+w ≤ 7*k ∧ 6*k ≤ a+b+u ∧ a+b+u ≤ 7*k ∧
      6*k ≤ c+x+t ∧ c+x+t ≤ 7*k) ∨
    (6*k ≤ a+v ∧ a+v ≤ 7*k ∧ 6*k ≤ b+u+w ∧ b+u+w ≤ 7*k ∧
      6*k ≤ c+x+t ∧ c+x+t ≤ 7*k) ∨
    (6*k ≤ b+v ∧ b+v ≤ 7*k ∧ 6*k ≤ a+u+w ∧ a+u+w ≤ 7*k ∧
      6*k ≤ c+x+t ∧ c+x+t ≤ 7*k) ∨
    (6*k ≤ c+v ∧ c+v ≤ 7*k ∧ 6*k ≤ a+u+t ∧ a+u+t ≤ 7*k ∧
      6*k ≤ b+x+w ∧ b+x+w ≤ 7*k) := by
  omega


/-- Dealing with the two permitted cutoffs at once. -/
lemma energy_zero {k x r s g e l T V : ℤ}
    (hk : 0 < k) (hx : k < x) (he : 2*(x-k) ≤ e) (small : 2*e < x)
    (lo : e < l) (hi : 2*l ≤ 2*k-e)
    (sg : g ≤ s) (rg : g ≤ r) (total : r+s=x+g)
    (sq : V ≤ T^2)
    (tight : e ≤ T → V ≤ e^2+(T-e)^2)
    (flat : V ≤ e*T) :
    2*l*T + V - T^2 < 2*(x*((7*k-g-x)-(6*k-l))+r*s) := by
  have ep : 0 < e := by omega
  have lp : 0 < l := by omega
  have st : x*g ≤ r*s := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr sg) (sub_nonneg.mpr rg),
      congrArg (fun y => y*g) total]
  suffices 2*l*T+V-T^2 < x*(2*l-e) by
    nlinarith only [this,st,mul_nonneg (show 0 ≤ x by omega) (sub_nonneg.mpr he)]
  have strict : 2*e*(2*l-e) < x*(2*l-e) :=
    mul_lt_mul_of_pos_right small (by omega)
  rcases le_or_gt T e with h|h
  · nlinarith only [strict,sq,mul_nonneg lp.le (sub_nonneg.mpr h),
      mul_nonneg ep.le (sub_nonneg.mpr lo.le)]
  rcases le_or_gt T (2*e) with u|u
  · nlinarith only [strict,tight h.le,mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr u)]
  rcases le_or_gt (2*l) (3*e) with m|m
  · nlinarith only [strict,flat,mul_nonneg (sub_nonneg.mpr u.le)
      (show 0 ≤ T+e-2*l by omega)]
  have bound : (2*l+e)^2 < 4*x*(2*l-e) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr m.le) (show 0 ≤ 4*x-2*l-5*e by omega),
      mul_pos (sub_pos.mpr small) ep]
  nlinarith only [flat,bound,sq_nonneg (2*T-(2*l+e))]


def gain (x D W r s q : ℤ) := (x-q)*(D+q-W)+(r-q)*s

lemma gain_id {k x D r s : ℤ} (total : r+s = 7*k-D) (W q : ℤ) :
    gain x D W r s q =
      (x-q)*(7*k-W-(x-q))+(x-r)*(x-s-q) := by
  unfold gain
  nlinarith only [congrArg (fun y => (x-q)*y) total]

lemma gain_bound {k x D r s : ℤ} (total : r+s = 7*k-D) (ord : s ≤ r) (cap : r ≤ x)
    (W q : ℤ) : 4*(x-q)*(7*k-W-(x-q)) - q^2 ≤ 4*gain x D W r s q := by
  rw [gain_id total]
  nlinarith only [sq_nonneg (2*(x-r)-q),
    mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr ord)]

lemma energy_med {k x D W r s e q : ℤ}
    (hx : k < x) (he : 2*(x-k) ≤ e)
    (med : e < q) (capq : q ≤ k) (lt : W < 6*k)
    (enough : 6*k+e ≤ D+x) (stop : D+q ≤ W)
    (ord : s ≤ r) (cap : r ≤ x) (total : r+s = 7*k-D) :
    e*(6*k-W) < gain x D W r s q := by
  have save : e*(6*k-W) < (x-q)*(6*k-W) :=
    mul_lt_mul_of_pos_right (by omega) (by omega)
  rcases le_or_gt (2*(x-q)) k with h|h
  · unfold gain
    have p := mul_nonneg (show 0 ≤ r-q by omega) (show 0 ≤ s-(x-q) by omega)
    have L := mul_nonneg (show 0 ≤ r-(6*k-D) by omega) (show 0 ≤ x-q by omega)
    nlinarith only [p,L,save]
  · have b := gain_bound total ord cap W q
    have p := mul_nonneg (show 0 ≤ 2*(x-q)-q by omega) (show 0 ≤ q by omega)
    have L := mul_nonneg (show 0 ≤ 2*(k-(x-q))-q by omega) (show 0 ≤ x-q by omega)
    nlinarith only [b,save,p,L]


/-- Combining the transfer tests for the final pricing. -/
lemma boost_seventh {k x D W r s e q : ℤ}
    (hk : 0 < k) (hx : k < x) (sm : 6*x ≤ 7*k) (he : 2*(x-k) ≤ e)
    (med : e < q) (capq : 9*q ≤ 7*k)
    (ord : s ≤ r) (cap : r ≤ x) (total : r+s = 7*k-D)
    (tight : r*s < x*(6*k-D)) (stop : gain x D W r s q ≤ 0) :
    42*k+q ≤ 7*W := by
  by_contra! bad
  have p := mul_pos (show 0 < x-q by omega) (sub_pos.mpr bad)
  have b := gain_bound total ord cap W q
  have q0 : 0 < q := by omega
  have fail : 4*(x-q)*(6*q-7*(x-k)) < 7*q^2 := by
    nlinarith only [p,stop,b]
  rcases le_or_gt k (2*(x-q)) with h|h
  · have c := mul_nonneg (show 0 ≤ 2*(x-q)-k by omega) q0.le
    have d := mul_nonneg (show 0 ≤ 2*(6*q-7*(x-k))-5*q by omega) (show 0 ≤ x-q by omega)
    have f := mul_nonneg (show 0 ≤ 5*k-7*q by omega) q0.le
    nlinarith only [c,d,f,fail]
  rcases le_or_gt (3*q) (2*k) with l|l
  · have c := mul_nonneg (show 0 ≤ 2*(x-q)-q by omega) q0.le
    have d := mul_nonneg (show 0 ≤ 2*(6*q-7*(x-k))-7*q by omega) (show 0 ≤ x-q by omega)
    nlinarith only [c,d,fail]
  rcases le_or_gt k (42*(x-k)) with z|z
  · have c := mul_nonneg (show 0 ≤ 42*x-43*k by omega)
        (show 0 ≤ 36*q-42*(x-q)-k by omega)
    have d := mul_nonneg (show 0 ≤ 7*(43*k-42*q)-93*q by omega) (show 0 ≤ 36*q-k by omega)
    have f := mul_nonneg (show 0 ≤ 36*q-k-34*q by omega) q0.le
    nlinarith only [c,d,f,fail,sq_nonneg q]
  have nr : 6*(x-r) < k := by
    have bound : (x-r)^2 < x*(x-k) := by
      nlinarith only [tight,mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr ord),
        congrArg (fun y => x*y) total]
    by_contra! n
    have c := mul_nonneg (show 0 ≤ 6*(x-r)-k by omega) (show 0 ≤ 6*(x-r)+k by omega)
    have d := mul_nonneg (show 0 ≤ 7*k-6*x by omega) (show 0 ≤ x-k by omega)
    have f := mul_nonneg (show 0 ≤ k-42*(x-k) by omega) hk.le
    nlinarith only [c,d,f,bound]
  rw [gain_id total] at stop
  have c := mul_nonneg (show 0 ≤ 9*(x-q)-2*k by omega) q0.le
  have d := mul_nonneg (show 0 ≤ 2*(6*q-7*(x-k))-11*q by omega) (show 0 ≤ x-q by omega)
  have f := mul_nonneg (show 0 ≤ k-6*(x-r) by omega) q0.le
  have i := mul_nonneg (sub_nonneg.mpr cap) (show 0 ≤ x-s by omega)
  nlinarith only [stop,p,c,d,f,i,mul_pos hk q0]


lemma boost_giant {k a c x u v D W r s q e : ℤ}
    (hx : k < x) (sm : x+k < a) (ha : 6*a ≤ 13*k)
    (hc : 8*k ≤ 3*c) (top : 2*a+c ≤ 7*k) (xu' : x ≤ u) (eq : e = a+x-3*k) (Duv : u+v=D)
    (gap : 7*k ≤ c+x+v)
    (au : u < a → 7*k ≤ a+x+v)
    (ac : x+u < c → 7*k ≤ c+v)
    (ord : s ≤ r) (cap : r ≤ x) (total : r+s = 7*k-D)
    (large : D+x < 6*k+q) (thin : 2*q ≤ a-k)
    (stop : gain x D W r s q ≤ 0) (cross : gain x D W (c-u) (7*k-c-v) q ≤ 0) :
    4*k+a ≤ W := by
  by_contra! bad
  have qq : e < q := by
    by_cases l : u < a
    · have := au l
      by_cases s' : x+u < c
      · have := ac s'
        omega
      · omega
    · omega
  have p := mul_pos (show 0 < x-q by omega) (sub_pos.mpr bad)
  have b := gain_bound total ord cap W q
  have q0 : 0 < q := by omega
  have fail : 4*(x-q)*(q-e) < q^2 := by
    nlinarith only [p,stop,b,congrArg (fun y => (x-q)*y) eq]
  rcases le_or_gt (3*e) (2*q) with h|h
  · rcases le_or_gt (7*q) (4*x) with j|j
    · have c1 := mul_nonneg (show 0 ≤ 4*(x-q)-3*q by omega) q0.le
      have c2 := mul_nonneg (show 0 ≤ 3*(q-e)-q by omega) (show 0 ≤ x-q by omega)
      nlinarith only [c1,c2,fail]
    · have c1 := mul_nonneg (show 0 ≤ 2*(x-q)-q by omega) q0.le
      have c2 := mul_nonneg (show 0 ≤ 2*(q-e)-q by omega) (show 0 ≤ x-q by omega)
      nlinarith only [c1,c2,fail]
  have ua : u < a := by omega
  have xu : c ≤ x+u := by
    by_contra! lt
    have := ac lt
    omega
  have h' := au ua
  have both : c-u+(7*k-c-v) = 7*k-D := by omega
  rw [gain_id both] at cross
  have c1 := mul_nonneg (show 0 ≤ x-(c-u) by omega) (show 0 ≤ x-(7*k-c-v) by omega)
  have c2 := mul_nonneg (show 0 ≤ q-e-(x-(c-u)) by omega) q0.le
  have c3 := mul_nonneg (show 0 ≤ x-q-q by omega) (show 0 ≤ q-e by omega)
  nlinarith only [c1,c2,c3,p,cross,congrArg (fun y => (x-q)*y) eq]


lemma small_side {k x u v p : ℕ} (sm : 6*x ≤ 7*k) (d : u+v < 6*k)
    (test : ((p:ℤ)-u)*(7*k-p-v) < x*(6*(k:ℤ)-u-v)) :
    3*(u+v) < 17*k ∨ 3*p+u+4*v < 24*k ∨ 4*u+v < 3*k+3*p := by
  by_contra! bad
  zify at sm d bad
  let y := 6*(k:ℤ)-u-v
  have lo : 0 < y := by unfold y; omega
  have a : 0 ≤ 3*((p:ℤ)-u)-4*y := by unfold y; omega
  have b : 0 ≤ 3*(7*(k:ℤ)-p-v)-4*y := by unfold y; omega
  have more : 9*(x:ℤ) < 12*(k:ℤ)-4*y := by unfold y; omega
  have prod := mul_nonneg a b
  have le := mul_pos (sub_pos.mpr more) lo
  unfold y at prod le
  nlinarith only [test,prod,le]

lemma pack_cost {k R W h i j e : ℕ} (low : W < 6*k)
    (high : 6*k + e ≤ R)
    (tot : h+i+j = 7*k+R+W)
    (lim : 6*k ≤ h ∧ h ≤ 7*k ∧ 6*k ≤ i ∧ i ≤ 7*k ∧ 6*k ≤ j ∧ j ≤ 7*k) :
    h^2+i^2+j^2+2*e*(6*k-W) ≤ (7*k)^2+R^2+W^2 := by
  zify [low.le] at low high tot lim ⊢
  have z := PeakRows.major_three h i j (7*k) (R-(6*(k:ℤ)-W)) (6*k)
    (by omega) (by omega) (by omega)
  nlinarith only [z, mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr low.le)]


variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- All assumptions used about the putative minimizer. -/
structure Layout (ι : Type) [Fintype ι] [DecidableEq ι] where
  k : ℕ
  A : ι → ι → ℕ
  peak : ι
  f : Fin 3 ↪ ι
  pos : 0 < k
  col : ∀ j, (∑ i, A i j) < 6*k
  rows : ∀ i, (∑ j, A i j) ≤ 7*k
  full : (∑ j, A peak j) = 7*k
  mark : univ.map f = univ.filter (fun j => 0 < A peak j)
  order : Monotone (fun i => A peak (f i))
  mass : (∑ i, A peak (f i)) = 7*k
  large : 2*k < A peak (f 0)
  top : 8*k ≤ 3*A peak (f 2)
  pair : ∀ i, peak ≠ i → ∀ j l, j ≠ l → A i j + A i l < 6*k
  move : ∀ i u j, 0 < A i j → (∑ t, A i t) ≤ (∑ t, A u t) + A i j
  opt : ∀ g : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
    ∑ y, (∑ i, ∑ j, if g i j = y then A i j else 0)^2

namespace Layout

variable (L : Layout ι)

abbrev p (i : Fin 3) := L.A L.peak (L.f i)
abbrev a := L.p 0
abbrev b := L.p 1
abbrev c := L.p 2
abbrev load (i) := ∑ j, L.A i j
abbrev keep (i) (e : ℕ) := univ.filter fun j => e < L.A i j
abbrev core (i) := L.keep i L.k
abbrev wt (i) (S : Finset ι) := ∑ j ∈ S, L.A i j

lemma ab : L.a ≤ L.b := L.order (show (0:Fin 3) ≤ 1 by decide)
lemma bc : L.b ≤ L.c := L.order (show (1:Fin 3) ≤ 2 by decide)
lemma abc : L.a + L.b + L.c = 7*L.k := by
  have h := L.mass
  rw [Fin.sum_univ_three] at h
  exact h
lemma ub : 6*L.a ≤ 13*L.k := by
  have m := L.abc
  have h := L.ab
  have t : 8*L.k ≤ 3*L.c := L.top
  omega
lemma high : 2*L.k < L.a := L.large
lemma base : 8*L.k ≤ 3*L.c := L.top

include L in
lemma third (i j : ι) : ∃ t, i ≠ t ∧ j ≠ t :=
  PeakRows.third_index (P:=univ.map L.f) (by simp) i j

lemma light : ∃ u, L.load u < 6*L.k := by
  by_contra! h
  have low := sum_le_sum (s:=univ) (fun i _ => h i)
  have high := sum_lt_sum (s:=univ) (fun j _ => (L.col j).le) ⟨L.peak,mem_univ _,L.col L.peak⟩
  rw [sum_comm] at high
  exact (not_lt.mpr low) high

lemma remainder (i j) (hj : 0 < L.A i j) : L.load i < 6*L.k + L.A i j := by
  obtain ⟨w,hw⟩ := L.light
  exact lt_of_le_of_lt (L.move i w j hj) (Nat.add_lt_add_right hw _)

lemma exact_core {i} (h : 6*L.k ≤ L.wt i (L.core i)) :
    ∀ j ∉ L.core i, L.A i j = 0 := by
  intro j out
  by_contra! hj
  have mv := L.remainder i j (Nat.pos_of_ne_zero hj)
  have v : (∑ t ∈ insert j (L.core i), L.A i t) ≤ L.load i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [sum_insert out] at v
  unfold wt at h
  omega

lemma core_eq {i} (h : 6*L.k ≤ L.wt i (L.core i)) : L.wt i (L.core i) = L.load i :=
  sum_subset (subset_univ _) fun j _ out => L.exact_core h j out

lemma law {i} (hi : L.peak ≠ i) (T) (sub : T ⊆ L.core i) (U : Finset (Fin 3))
    (lt : L.wt i T < ∑ j ∈ U, L.p j) :
    7*L.k + L.wt i T ≤ L.wt i (L.core i) + ∑ j ∈ U, L.p j := by
  obtain ⟨w,hw⟩ := L.light
  obtain ⟨v,bv,iv⟩ := L.third L.peak i
  have cut : L.wt L.peak (U.map L.f) = ∑ j ∈ U, L.p j := sum_map _ _ _
  rw [← cut] at lt ⊢
  rw [← L.full]
  exact PeakRows.core_gap L.A L.opt hi bv iv L.full hw _ T sub lt

lemma law_mark {i} (hi : L.peak ≠ i) (T) (sub : T ⊆ L.core i)
    (j : Fin 3) (lt : L.wt i T < L.p j) :
    7*L.k + L.wt i T ≤ L.wt i (L.core i) + L.p j := by
  simpa using L.law hi T sub {j} (by simpa using lt)

lemma bound {i} (hi : L.peak ≠ i) : 7*L.k ≤ L.wt i (L.core i) + L.a := by
  have h := L.law_mark hi ∅ (empty_subset _) 0 (by
    have h : 0 < L.p 0 := lt_of_le_of_lt (Nat.zero_le _) L.high
    simpa [wt] using h)
  simpa [wt] using h

end Layout


/-- An assignment of selected packets to three labelled bins. -/
def Ships (z : ι → ℕ) (S : Finset ι) (a b c : ℕ) : Prop :=
  ∃ f : ι → Fin 3,
    (∑ j ∈ S, if f j = 0 then z j else 0) = a ∧
    (∑ j ∈ S, if f j = 1 then z j else 0) = b ∧
    (∑ j ∈ S, if f j = 2 then z j else 0) = c

namespace Ships
variable {z : ι → ℕ} {S : Finset ι} {a b c : ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma swap (h : Ships z S a b c) : Ships z S b a c := by
  obtain ⟨f,h₀,h₁,h₂⟩ := h
  let g (j) := Equiv.swap (0 : Fin 3) 1 (f j)
  have e (j l) : g j = l ↔ f j = Equiv.swap (0 : Fin 3) 1 l :=
    (Equiv.swap (0 : Fin 3) 1).eq_symm_apply.symm
  refine ⟨g,?_,?_,?_⟩ <;> simp_rw [e]
  · exact h₁
  · exact h₀
  · exact h₂

omit [Fintype ι] [DecidableEq ι] in
lemma flip (h : Ships z S a b c) : Ships z S a c b := by
  obtain ⟨f,h₀,h₁,h₂⟩ := h
  let g (j) := Equiv.swap (1 : Fin 3) 2 (f j)
  have e (j l) : g j = l ↔ f j = Equiv.swap (1 : Fin 3) 2 l :=
    (Equiv.swap (1 : Fin 3) 2).eq_symm_apply.symm
  refine ⟨g,?_,?_,?_⟩ <;> simp_rw [e]
  · exact h₀
  · exact h₂
  · exact h₁

omit [Fintype ι] in
lemma cut (T) (sub : T ⊆ S)
    (left : ∑ j ∈ T, z j = a) (sum : (∑ j ∈ S, z j) = a+b) :
    Ships z S a b 0 := by
  let f (j : ι) := if j ∈ T then (0 : Fin 3) else 1
  refine ⟨f,?_,?_,?_⟩
  · simp [f,inter_eq_right.mpr sub,left]
  · have right := sum_sdiff (f:=z) sub
    rw [left,sum] at right
    have diff : S.filter (fun j => j ∉ T) = S \ T := by ext; simp
    have e (j) : f j = 1 ↔ j ∉ T := by simp [f]
    simp_rw [e]
    rw [← sum_filter,diff]
    omega
  · exact sum_eq_zero fun j _ => if_neg (by unfold f; split <;> decide)

omit [DecidableEq ι] in
lemma extend (h : Ships z S a b c) (out : ∀ j ∉ S, z j = 0) :
    Ships z univ a b c := by
  obtain ⟨f,h₀,h₁,h₂⟩ := h
  have ext (k : Fin 3) :
      (∑ j, if f j = k then z j else 0) = ∑ j ∈ S, if f j = k then z j else 0 :=
    (sum_subset (subset_univ _) fun j _ hj => by simp [out j hj]).symm
  exact ⟨f,(ext _).trans h₀,(ext _).trans h₁,(ext _).trans h₂⟩

omit [Fintype ι] in
lemma isolate (i : ι) (hi : i ∈ S) (T : Finset ι) (sub : T ⊆ S.erase i)
    (left : (∑ j ∈ T, z j) = a) (sum : (∑ j ∈ S, z j) = z i + a + b) :
    Ships z S a b (z i) := by
  obtain ⟨f,fa,fb,_⟩ := cut (z:=z) (b:=b) T sub left
    (by have := add_sum_erase S z hi; omega)
  let g (j : ι) := if j = i then (2 : Fin 3) else f j
  have e (k : Fin 3) (hk : 2 ≠ k) :
      (∑ j ∈ S, if g j = k then z j else 0) =
        ∑ j ∈ S.erase i, if f j = k then z j else 0 := by
    rw [← add_sum_erase S _ hi]
    simp only [g,if_pos rfl,if_neg hk,zero_add]
    exact sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  refine ⟨g,(e _ (by decide)).trans fa,(e _ (by decide)).trans fb,?_⟩
  have cover (j : ι) : (if g j = 0 then z j else 0) +
      (if g j = 1 then z j else 0) + (if g j = 2 then z j else 0) = z j := by
    generalize g j = y
    fin_cases y <;> simp
  have H := sum_congr (s₁:=S) rfl fun j _ => cover j
  rw [sum_add_distrib,sum_add_distrib,e _ (by decide),e _ (by decide),fa,fb,sum] at H
  omega
end Ships


namespace Layout
variable (L : Layout ι)

lemma marks : Ships (L.A L.peak) univ L.a L.b L.c := by
  let P := univ.filter fun j => 0 < L.A L.peak j
  have mem (i) : L.f i ∈ P := by unfold P; rw [← L.mark]; exact mem_map_of_mem L.f (mem_univ i)
  have sum : (∑ j ∈ P, L.A L.peak j) = L.c + L.a + L.b := by
    have h : (∑ j ∈ P, L.A L.peak j) = ∑ i, L.p i := by
      unfold P
      rw [← L.mark,sum_map]
    rw [h,Fin.sum_univ_three]
    change L.a + L.b + L.c = _
    omega
  apply Ships.extend (S:=P) _ (fun j out =>
    Nat.eq_zero_of_not_pos fun hj => out (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact Ships.isolate (L.f 2) (mem 2) {L.f 0}
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨L.f.injective.ne (by decide),mem 0⟩))
    (by rw [sum_singleton]) sum

lemma mark_split (j : Fin 3) :
    Ships (L.A L.peak) univ (7*L.k-L.p j) (L.p j) 0 := by
  apply Ships.swap
  apply Ships.cut {L.f j} (subset_univ _)
  · rw [sum_singleton]
  · have h : L.p j ≤ L.load L.peak :=
      single_le_sum (f:=L.A L.peak) (fun _ _ => Nat.zero_le _) (mem_univ _)
    unfold load at h
    rw [L.full] at h ⊢
    omega

lemma cost {i j} (bi : L.peak ≠ i) (bj : L.peak ≠ j) (ij : i ≠ j)
    {S : Finset ι} {a b c x y z t u v C : ℕ}
    (hc : ∀ m, (∑ l, L.A l m) ≤ C)
    (hp : Ships (L.A L.peak) univ a b c)
    (hi : Ships (L.A i) univ x y z)
    (hj : Ships (L.A j) S t u v) :
    (7*L.k)^2+(L.load i)^2+(L.load j)^2 ≤ (a+x+t)^2+(b+y+u)^2+(c+z+v)^2+
      ∑ l ∈ univ \ S, (2*C*L.A j l+(L.A j l)^2) := by
  obtain ⟨p,pa,pb,pc⟩ := hp
  obtain ⟨q,qx,qy,qz⟩ := hi
  obtain ⟨r,rt,ru,rv⟩ := hj
  have h := PeakRows.three_rows L.A bi bj ij hc L.opt S p q r
  dsimp only at h
  rw [L.full,Fin.sum_univ_three,pa,pb,pc,qx,qy,qz,rt,ru,rv] at h
  exact h

end Layout

/-- The row with a distinguished packet and two groups. -/
structure Split (L : Layout ι) where
  i : ι
  j : ι
  ne : L.peak ≠ i
  x : ℕ
  u : ℕ
  v : ℕ
  main : L.A i j = x
  retained : 6*L.k ≤ L.wt i (L.core i)
  mass : L.load i = x+u+v
  blocks : Ships (L.A i) univ u v x
  pos : L.k < x
  min : x ≤ u
  uc : u < L.c
  va : v+L.a < 7*L.k
  lower : 4*L.k+x ≤ u+v
  cap : u+v < 6*L.k
  small : 3*x+L.a < 6*L.k
  gap : ∀ l, u < L.p l → 7*L.k ≤ L.p l+x+v
  rev : ∀ l, v+L.p l < 7*L.k → L.p l ≤ x+u
  pair : x+u < L.c → 7*L.k ≤ L.c+v

namespace Split
variable {L : Layout ι} (B : Split L)
abbrev D := B.u+B.v
abbrev R := B.x+B.u+B.v

lemma whole : L.load B.i = B.D+B.x := by
  rw [B.mass]
  unfold D
  omega

lemma upper : B.D+B.x ≤ 7*L.k := B.whole ▸ L.rows B.i

lemma away {i : ι} {e : ℕ} (small : e ≤ L.k)
    (lt : L.wt i (L.keep i e) < 6*L.k) : L.peak ≠ i ∧ B.i ≠ i := by
  have hk := L.pos
  have sub : L.core i ⊆ L.keep i e := fun j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt small (mem_filter.mp hj).2⟩
  have low : L.wt i (L.core i) < 6*L.k :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _) lt
  constructor
  · rintro rfl
    have marks : univ.map L.f ⊆ L.core L.peak := by
      intro j h
      obtain ⟨r,_,rfl⟩ := mem_map.mp h
      have ge : L.a ≤ L.p r := L.order (Fin.zero_le _)
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (show L.k < L.a by have := L.high; omega) ge⟩
    have le := sum_le_sum_of_subset_of_nonneg (f:=L.A L.peak) marks (fun _ _ _ => Nat.zero_le _)
    rw [sum_map,L.mass] at le
    unfold Layout.wt at low
    omega
  · intro eq
    rw [← eq] at low
    exact (not_le.mpr low) B.retained
end Split


lemma transfer_cost {k D x W q y z N V : ℕ} {r s : ℤ}
    (hs : y+z=7*k+D) (hr : 7*(k:ℤ)-y=r) (hz : 7*(k:ℤ)-z=s)
    (sub : q ≤ W)
    (cost : (7*k)^2+(D+x)^2+N^2 ≤ (y+q)^2+z^2+(x+(W-q))^2+V) :
    2*gain x D W r s q ≤ (V:ℤ)+W^2-N^2 := by
  zify [sub] at cost hs
  rw [← hr,← hz,show (D:ℤ)=(y:ℤ)+z-7*k by omega]
  rw [show (D:ℤ)=(y:ℤ)+z-7*k by omega] at cost
  unfold gain
  nlinarith only [cost]

namespace Layout
variable (L : Layout ι)
def err (j : ι) (S : Finset ι) : ℤ :=
    (↑(∑ l ∈ univ \ S, (2*(6*L.k)*L.A j l+(L.A j l)^2) : ℕ) : ℤ) +
    (L.wt j S)^2-(L.load j)^2

lemma err_full (j) : L.err j univ = 0 := by simp [err,wt,load]

lemma err_formula (j S) :
    L.err j S = 2*(6*(L.k:ℤ)-L.wt j S)*(L.wt j (univ \ S)) +
      (↑(∑ l ∈ univ \ S,(L.A j l)^2 : ℕ) : ℤ) - (L.wt j (univ \ S))^2 := by
  have h : L.load j = L.wt j (univ \ S) + L.wt j S := (sum_sdiff (subset_univ _)).symm
  unfold err
  rw [sum_add_distrib,← mul_sum,h]
  unfold wt
  push_cast
  ring

lemma err_nonpos {j S} (high : 6*L.k ≤ L.wt j S) : L.err j S ≤ 0 := by
  rw [L.err_formula j S]
  have h : (∑ l ∈ univ \ S,(L.A j l)^2) ≤ (L.wt j (univ \ S))^2 :=
    (PeakRows.tail_squares (univ \ S) (L.A j)
      (e:=L.load j) (fun l _ => single_le_sum (f:=L.A j) (fun _ _ => Nat.zero_le _) (mem_univ _))).1
  have hz : (↑(∑ l ∈ univ \ S, (L.A j l)^2 : ℕ) : ℤ) ≤ (L.wt j (univ \ S):ℤ)^2 := by exact_mod_cast h
  have p := mul_nonpos_of_nonpos_of_nonneg (show 2*(6*(L.k:ℤ)-L.wt j S) ≤ 0 by omega)
    (Int.natCast_nonneg (L.wt j (univ \ S)))
  omega

end Layout

namespace Split
variable {L : Layout ι} (B : Split L)

lemma cross {j : ι} (bj : L.peak ≠ j) (ij : B.i ≠ j)
    (p : Fin 3) (S T : Finset ι) (sub : T ⊆ S) :
    let r := (L.p p : ℤ)-B.u
    let s := 7*(L.k:ℤ)-L.p p-B.v
    2*gain B.x B.D (L.wt j S) r s (L.wt j T) ≤ L.err j S ∧
    2*gain B.x B.D (L.wt j S) s r (L.wt j T) ≤ L.err j S := by
  intro r s
  have hc (m) := (L.col m).le
  have inc : L.wt j T ≤ L.wt j S :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  have third : Ships (L.A j) S (L.wt j T) 0 (L.wt j S-L.wt j T) :=
    (Ships.cut T sub rfl (Nat.add_sub_of_le inc).symm).flip
  have cap : L.p p ≤ 7*L.k :=
    le_trans (single_le_sum (f:=L.p) (fun _ _ => Nat.zero_le _) (mem_univ p)) L.mass.le
  have eq : 7*L.k-L.p p+B.u+(L.p p+B.v) = 7*L.k+B.D := by unfold D; omega
  constructor
  · have h := L.cost B.ne bj ij hc (L.mark_split p) B.blocks third
    rw [B.whole,add_zero,zero_add] at h
    exact transfer_cost (r:=r) (s:=s) eq (by unfold r; omega) (by unfold s; omega) inc h
  · have h := L.cost B.ne bj ij hc (L.mark_split p).swap B.blocks.swap third
    rw [B.whole,add_zero,zero_add] at h
    rw [add_comm (7*L.k-L.p p+B.u)] at eq
    exact transfer_cost (r:=s) (s:=r) eq (by unfold s; omega) (by unfold r; omega) inc h

lemma exposure (p : Fin 3) :
    ((L.p p:ℤ)-B.u)*(7*L.k-L.p p-B.v) < B.x*(6*(L.k:ℤ)-B.D) := by
  obtain ⟨j,hj⟩ := L.light
  obtain ⟨bj,ij⟩ := B.away (i:=j) (e:=0) (Nat.zero_le _)
    (lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) hj)
  have h := (B.cross bj ij p univ ∅ (empty_subset _)).1
  rw [L.err_full] at h
  have zero : L.wt j ∅ = 0 := by simp [Layout.wt]
  rw [zero,Nat.cast_zero] at h
  change 2*gain B.x B.D (L.load j) _ _ 0 ≤ 0 at h
  have pos : 0 < B.x := lt_trans L.pos B.pos
  have hj' : (L.load j:ℤ) < 6*L.k := by omega
  have pos' : (0:ℤ) < B.x := by omega
  unfold gain at h
  nlinarith only [h,mul_pos pos' (sub_pos.mpr hj')]
end Split


/-- Orientation with the larger of the two differences first. -/
structure Cut {L : Layout ι} (B : Split L) where
  e : ℕ
  lower : 2*B.x ≤ 2*L.k+e
  small : 2*e < B.x
  upper : 3*e ≤ 2*L.k
  room : 6*L.k+e ≤ B.D+B.x
  r : ℤ
  s : ℤ
  order : s ≤ r
  cap : r ≤ B.x
  sum : r+s = 7*L.k-B.D
  tight : r*s < B.x*(6*(L.k:ℤ)-B.D)
  test : ∀ {j : ι}, L.peak ≠ j → B.i ≠ j → ∀ {S T}, T ⊆ S →
    2*gain B.x B.D (L.wt j S) r s (L.wt j T) ≤ L.err j S

namespace Split
variable {L : Layout ι} (B : Split L)

lemma orient (e : ℕ) (lower : 2*B.x ≤ 2*L.k+e)
    (sm : 2*e < B.x) (up : 3*e ≤ 2*L.k) (room : 6*L.k+e ≤ B.D+B.x) :
    ∃ T : Cut B, T.e = e := by
  have h : ∃ l, B.u < L.p l ∧ B.v + L.p l < 7*L.k := by
    by_cases lt : B.u < L.a
    · exact ⟨0,lt,B.va⟩
    · refine ⟨2,B.uc,?_⟩
      change B.v + L.c < 7*L.k
      have := B.cap
      have := L.high
      have := L.abc
      have := L.ab
      omega
  obtain ⟨l,ul,vl⟩ := h
  let r := (L.p l:ℤ)-B.u
  let s := 7*(L.k:ℤ)-L.p l-B.v
  have l1 := B.gap l ul
  have l2 := B.rev l vl
  have sum : r+s = 7*(L.k:ℤ)-B.D := by unfold r s D; omega
  have tight : r*s < B.x*(6*(L.k:ℤ)-B.D) := B.exposure l
  rcases le_total s r with h|h
  · refine ⟨⟨e,lower,sm,up,room,r,s,h,by unfold r; omega,sum,tight,?_⟩,rfl⟩
    exact fun bj ij _ _ sub => (B.cross bj ij l _ _ sub).1
  · rw [add_comm] at sum
    rw [mul_comm r s] at tight
    refine ⟨⟨e,lower,sm,up,room,s,r,h,by unfold s; omega,sum,tight,?_⟩,rfl⟩
    exact fun bj ij _ _ sub => (B.cross bj ij l _ _ sub).2

lemma first : ∃ T : Cut B, T.e = 2*(B.x-L.k) := by
  have := B.lower
  have := B.pos
  have := B.small
  have := L.high
  exact B.orient _ (by omega) (by omega) (by omega) (by unfold D; omega)

lemma eta (h : B.x+L.k < L.a) : L.a+3*L.k ≤ B.D := by
  have gc : 7*L.k ≤ L.c+B.x+B.v := B.gap 2 B.uc
  have ac := B.pair
  have := L.abc
  have := L.ab
  have := L.base
  have := L.high
  have := B.min
  have := B.pos
  unfold D
  by_cases u : B.u < L.a
  · have a : 7*L.k ≤ L.a+B.x+B.v := B.gap 0 u
    by_cases x : B.x+B.u < L.c
    · have := ac x; omega
    · omega
  · omega

lemma second (h : B.x+L.k < L.a) :
    ∃ T : Cut B, T.e+3*L.k = L.a+B.x := by
  have := B.eta h
  have := B.pos
  have := L.ub
  have := L.high
  obtain ⟨T,eq⟩ := B.orient (L.a+B.x-3*L.k) (by omega) (by omega)
    (by omega) (by omega)
  exact ⟨T,by omega⟩
end Split



namespace Layout
variable (L : Layout ι)

lemma cap_out (i e j) (out : j ∉ L.keep i e) : L.A i j ≤ e :=
  le_of_not_gt fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma err_upto {i e} (low : L.wt i (L.keep i e) < 6*L.k)
    (room : 6*L.k ≤ L.wt i (L.keep i e)+e) :
    L.err i (L.keep i e) ≤ 2*e*(6*(L.k:ℤ)-L.wt i (L.keep i e)) := by
  let S := L.keep i e
  let Q := univ \ S
  obtain ⟨sq,tight⟩ := PeakRows.tail_squares Q (L.A i) (e:=e)
    fun j hj => L.cap_out i e j (mem_sdiff.mp hj).2
  rw [err_formula]
  let T := L.wt i Q
  let V := ∑ j ∈ Q, (L.A i j)^2
  let l := 6*(L.k:ℤ)-L.wt i S
  change 2*l*T+V-(T:ℤ)^2 ≤ 2*e*l
  have p : 0 < l := by unfold l S; omega
  have z : l ≤ e := by unfold l S; omega
  rcases le_total T e with h|h
  · have s : (V:ℤ) ≤ (T:ℤ)^2 := by exact_mod_cast sq
    nlinarith only [s,mul_nonneg p.le (show 0 ≤ (e:ℤ)-T by omega)]
  · have s : (V:ℤ) ≤ (e:ℤ)^2+((T:ℤ)-e)^2 := by
      have le : V ≤ e^2+(T-e)^2 := tight h
      rw [← Nat.cast_sub h]
      exact_mod_cast le
    nlinarith only [s,mul_nonneg (sub_nonneg.mpr z) (show 0 ≤ (T:ℤ)-e by omega)]

end Layout

namespace Split
variable {L : Layout ι} (B : Split L)

lemma honor {j} (ij : B.i ≠ j) {e : ℕ} (high : 6*L.k+e ≤ B.D+B.x)
    (Q) (sub : Q ⊆ L.keep j e) (h : L.wt j Q < B.x) :
    B.D + L.wt j Q ≤ L.wt j (L.keep j e) := by
  obtain ⟨w,hw⟩ := L.light
  obtain ⟨v,iv,jv⟩ := L.third B.i j
  have above : L.load w + e < L.load B.i := by rw [B.whole]; omega
  have x : L.wt B.i {B.j} = B.x := by rw [Layout.wt,sum_singleton,B.main]
  rw [← x] at h
  have g := PeakRows.core_gap_above L.A L.opt ij iv jv above {B.j} Q sub h
  change L.load B.i + L.wt j Q ≤ L.wt j (L.keep j e) + L.wt B.i {B.j} at g
  rw [x,B.whole] at g
  omega

end Split
namespace Cut
variable {L : Layout ι} {B : Split L} (C : Cut B)

lemma positive : 0 < C.e := by have := C.lower; have := B.pos; omega
lemma capE : C.e ≤ L.k := by have := C.upper; omega

lemma retain {j} (low : L.wt j (L.keep j C.e) < 6*L.k) :
    6*L.k ≤ L.wt j (L.keep j C.e)+C.e := by
  obtain ⟨bj,ij⟩ := B.away C.capE low
  let S := L.keep j C.e
  let Q := univ \ S
  let T := L.wt j Q
  let V := ∑ l ∈ Q, (L.A j l)^2
  let l := 6*(L.k:ℤ)-L.wt j S
  have h := C.test bj ij (empty_subset S)
  have nil : L.wt j ∅ = 0 := by simp [Layout.wt]
  rw [nil,Nat.cast_zero,L.err_formula] at h
  change 2*gain B.x B.D (L.wt j S) C.r C.s 0 ≤ 2*l*T+V-(T:ℤ)^2 at h
  have lower := B.honor ij C.room ∅ (empty_subset S) (by rw [nil]; have := B.pos; omega)
  rw [nil,add_zero] at lower
  have out (i) (hi : i ∈ Q) : L.A j i ≤ C.e := L.cap_out j _ i (mem_sdiff.mp hi).2
  obtain ⟨sq,tight⟩ := PeakRows.tail_squares Q (L.A j) out
  have a : (V:ℤ) ≤ (T:ℤ)^2 := by exact_mod_cast sq
  have b (he : (C.e:ℤ) ≤ T) : (V:ℤ) ≤ (C.e:ℤ)^2+((T:ℤ)-C.e)^2 := by
    have q : C.e ≤ T := by omega
    have le : V ≤ C.e^2+(T-C.e)^2 := tight q
    rw [← Nat.cast_sub q]
    exact_mod_cast le
  have f : (V:ℤ) ≤ (C.e:ℤ)*T := by
    have le : V ≤ C.e*T := by
      unfold T Layout.wt
      rw [mul_sum]
      exact sum_le_sum fun i hi => by rw [pow_two]; exact Nat.mul_le_mul_right _ (out i hi)
    exact_mod_cast le
  by_contra! bad
  have le := C.lower
  have sm := C.small
  have rm := C.room
  have pk := L.pos
  have px := B.pos
  let g := 7*(L.k:ℤ)-B.D-B.x
  have ts := C.sum
  have lc := C.cap
  have order := C.order
  have z := energy_zero (k:=L.k) (x:=B.x) (r:=C.r) (s:=C.s) (g:=g) (e:=C.e) (l:=l)
    (by omega) (by omega) (by omega) (by omega)
    (by unfold l S; omega) (by unfold l S; omega)
    (by unfold g; omega) (by unfold g; omega) (by unfold g; omega) a b f
  rw [show 7*(L.k:ℤ)-g-B.x = B.D by unfold g; omega,
      show 6*(L.k:ℤ)-l = L.wt j S by unfold l; omega] at z
  unfold gain at h
  simp only [sub_zero,add_zero] at h
  exact (not_lt.mpr h) z

end Cut


namespace Cut
variable {L : Layout ι} {B : Split L} (C : Cut B)

lemma clean {j} (low : L.wt j (L.keep j C.e) < 6*L.k) :
    L.keep j C.e = L.core j := by
  apply Subset.antisymm
  · intro i hi
    obtain ⟨bj,ij⟩ := B.away C.capE low
    have med : C.e < L.A j i := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! le
    have sub := singleton_subset_iff.mpr hi
    have one : L.wt j {i} = L.A j i := sum_singleton _ _
    have h := C.test bj ij sub
    rw [one] at h
    have price := L.err_upto low (C.retain low)
    have stop := B.honor ij C.room {i} sub (by rw [one]; have := B.pos; omega)
    rw [one] at stop
    have hx := B.pos
    have he := C.lower
    have rm := C.room
    have gain := energy_med (k:=L.k) (x:=B.x) (e:=C.e) (q:=L.A j i)
      (D:=B.D) (W:=L.wt j (L.keep j C.e)) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) C.order C.cap C.sum
    nlinarith only [h,price,gain]
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_lt C.capE (mem_filter.mp hi).2⟩

lemma charged {j} {Q} (sub : Q ⊆ L.keep j C.e) (pos : 0 < L.wt j Q)
    (small : ∀ i ∈ Q, L.A j i ≤ L.k) :
    6*L.k ≤ L.wt j (L.keep j C.e) := by
  by_contra! h
  rw [C.clean h] at sub
  have nil : L.wt j Q = 0 := sum_eq_zero fun i hi => False.elim
    ((not_lt.mpr (small i hi)) (mem_filter.mp (sub hi)).2)
  omega

lemma medium {j} (bj : L.peak ≠ j) (ij : B.i ≠ j)
    (narrow : B.x+L.k < L.a) {Q} (sub : Q ⊆ L.keep j C.e)
    (small : ∀ i ∈ Q, L.A j i ≤ L.k)
    (lo : C.e < L.wt j Q) (hi : 9*L.wt j Q ≤ 7*L.k) :
    42*L.k + L.wt j Q ≤ 7*L.wt j (L.keep j C.e) := by
  have high := C.charged sub (by omega) small
  have h := C.test bj ij sub
  have err := L.err_nonpos high
  have hx := B.pos
  have he := C.lower
  have ha := L.ub
  have hk := L.pos
  have z := boost_seventh (k:=L.k) (x:=B.x) (D:=B.D) (W:=L.wt j (L.keep j C.e))
    (e:=C.e) (q:=L.wt j Q) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) C.order C.cap C.sum C.tight (by omega)
  omega

lemma giant {j} (bj : L.peak ≠ j) (ij : B.i ≠ j)
    (narrow : B.x+L.k < L.a) (rate : C.e+3*L.k=L.a+B.x)
    {i} (mi : i ∈ L.keep j C.e) (sm : L.A j i ≤ L.k)
    (med : B.D+B.x < 6*L.k+L.A j i) (thin : 2*L.A j i + L.k ≤ L.a) :
    4*L.k+L.a ≤ L.wt j (L.keep j C.e) := by
  have sub := singleton_subset_iff.mpr mi
  have eq : L.wt j {i} = L.A j i := sum_singleton _ _
  have he : C.e < L.A j i := (mem_filter.mp mi).2
  have high := C.charged sub (by rw [eq]; omega)
    (fun l hl => by rw [mem_singleton.mp hl]; exact sm)
  have err := L.err_nonpos high
  have stop := C.test bj ij sub
  have cross := (B.cross bj ij 2 _ _ sub).1
  rw [eq] at stop cross
  have hx := B.pos
  have hu := B.min
  have hab := L.ab
  have ha := L.ub
  have hc := L.base
  have hm := L.abc
  have gc : 7*L.k ≤ L.c+B.x+B.v := B.gap 2 B.uc
  have ga : B.u < L.a → 7*L.k ≤ L.a+B.x+B.v := B.gap 0
  have gp := B.pair
  have main : B.u+B.v=B.D := rfl
  have cut : gain B.x B.D (L.wt j (L.keep j C.e)) ((L.c:ℤ)-B.u)
      (7*L.k-L.c-B.v) (L.A j i) ≤ 0 := by
    change 2*gain B.x B.D _ ((L.c:ℤ)-B.u) (7*L.k-L.c-B.v) _ ≤ _ at cross
    omega
  have h := boost_giant (k:=L.k) (a:=L.a) (c:=L.c) (x:=B.x) (u:=B.u) (v:=B.v)
    (D:=B.D) (W:=L.wt j (L.keep j C.e)) (q:=L.A j i) (e:=C.e)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by intro; have := ga (by omega); omega)
    (by intro; have := gp (by omega); omega) C.order C.cap C.sum (by omega) (by omega) (by omega) cut
  omega
end Cut


namespace Cut
variable {L : Layout ι} {B : Split L} (C : Cut B)

lemma no_pack {j} (low : L.wt j (L.keep j C.e) < 6*L.k)
    {p₀ p₁ p₂ y₀ y₁ y₂ : ℕ}
    (hp : Ships (L.A L.peak) univ p₀ p₁ p₂)
    (hy : Ships (L.A j) (L.keep j C.e) y₀ y₁ y₂)
    (ht : p₀+p₁+p₂ = 7*L.k) (hu : y₀+y₁+y₂ = L.wt j (L.keep j C.e))
    (lim : 6*L.k ≤ p₀+B.v+y₀ ∧ p₀+B.v+y₀ ≤ 7*L.k ∧
           6*L.k ≤ p₁+B.u+y₁ ∧ p₁+B.u+y₁ ≤ 7*L.k ∧
           6*L.k ≤ p₂+B.x+y₂ ∧ p₂+B.x+y₂ ≤ 7*L.k) : False := by
  obtain ⟨bj,ij⟩ := B.away C.capE low
  have hk := L.pos
  have hc (m) : (∑ t, L.A t m) ≤ 6*L.k-1 := by have := L.col m; omega
  have h := L.cost B.ne bj ij hc hp B.blocks.swap hy
  have tail := PeakRows.tail_price (univ \ L.keep j C.e) (L.A j) (e:=C.e)
    (fun i hi => L.cap_out j _ i (mem_sdiff.mp hi).2) low (C.retain low)
    (C:=6*L.k-1) (by omega)
  have eq : L.wt j (L.keep j C.e) + (∑ l ∈ univ \ L.keep j C.e, L.A j l) = L.load j := by
    rw [add_comm]; exact sum_sdiff (subset_univ _)
  rw [eq] at tail
  have big := C.room
  rw [← B.whole] at big
  have total := B.mass
  have z := pack_cost low big (by omega) lim
  omega

lemma exclude {j} (low : L.wt j (L.keep j C.e) < 6*L.k)
    (narrow : B.x+L.k < L.a) (rate : C.e+3*L.k=L.a+B.x)
    {t w : ℕ} (ct : L.c ≤ t) (tw : t ≤ w)
    (split : t+w = L.wt j (L.keep j C.e))
    (ship : Ships (L.A j) (L.keep j C.e) t w 0) : False := by
  have sm : 6*B.x ≤ 7*L.k := by have := L.ub; omega
  have ca := small_side sm B.cap (p:=L.a) (by
    have g := B.exposure 0
    unfold Split.D at g
    rw [Nat.cast_add,sub_add_eq_sub_sub] at g
    exact g)
  have cc := small_side sm B.cap (p:=L.c) (by
    have g := B.exposure 2
    unfold Split.D at g
    rw [Nat.cast_add,sub_add_eq_sub_sub] at g
    exact g)
  have bg : L.b ≤ B.u ∨ 7*L.k ≤ L.b+B.x+B.v :=
    or_iff_not_imp_left.mpr fun h => B.gap 1 (lt_of_not_ge h)
  have cg : 7*L.k ≤ L.c+B.x+B.v := B.gap 2 B.uc
  have room := C.retain low
  have z := pack_four L.ab L.base L.abc narrow B.min B.va B.uc B.lower ct tw
    (by omega) (by omega) bg cg ca cc
  have mass := L.abc
  rcases z with h|h|h|h
  · have hp : Ships (L.A L.peak) univ 0 (L.a+L.b) L.c := by
      have r : 7*L.k-L.p 2 = L.a+L.b := by change 7*L.k-L.c = _; omega
      have y := (L.mark_split 2).flip.swap
      rw [r] at y
      exact y
    exact C.no_pack low hp ship.swap.flip (by omega) (by omega) (by simpa using h)
  · exact C.no_pack low L.marks ship.swap.flip.swap (by omega) (by omega) (by simpa using h)
  · exact C.no_pack low L.marks.swap ship.swap.flip.swap (by omega) (by omega) (by simpa using h)
  · exact C.no_pack low L.marks.flip.swap ship.flip.swap (by omega) (by omega) (by simpa using h)
end Cut


namespace Layout
variable (L : Layout ι)

def modest (i : ι) : Prop := ∀ j ∈ L.core i, L.A i j+L.a < 7*L.k
def twins (i : ι) : Prop :=
  ∃ j ∈ L.core i, ∃ l ∈ L.core i, j ≠ l ∧ L.c ≤ L.A i j ∧ L.c ≤ L.A i l

lemma min_core {i j} (hj : j ∈ L.core i) : L.k < L.A i j := (mem_filter.mp hj).2

lemma law_one {i} (hi : L.peak ≠ i) {j} (hj : j ∈ L.core i)
    (p : Fin 3) (lt : L.A i j < L.p p) :
    7*L.k+L.A i j ≤ L.wt i (L.core i)+L.p p := by
  simpa [wt] using L.law_mark hi {j} (singleton_subset_iff.mpr hj) p
    (by simpa [wt] using lt)

lemma law_two {i} (hi : L.peak ≠ i) {j l} (hj : j ∈ L.core i)
    (hl : l ∈ L.core i) (ne : j ≠ l)
    (lt : L.A i j+L.A i l < L.c) :
    7*L.k + (L.A i j+L.A i l) ≤ L.wt i (L.core i) + L.c := by
  have sub := insert_subset hj (singleton_subset_iff.mpr hl)
  have eq : L.wt i {j,l} = L.A i j+L.A i l := Finset.sum_pair ne
  rw [← eq] at lt ⊢
  exact L.law_mark hi _ sub 2 lt

lemma at_least_two {i} (i0 : L.peak ≠ i) (no : L.modest i) :
    2 ≤ (L.core i).card := by
  have h := L.bound i0
  have p := L.pos
  have a := L.ub
  by_contra! e
  interval_cases s : (L.core i).card
  · rw [card_eq_zero.mp s] at h
    simp [wt] at h
    omega
  · obtain ⟨j,hj⟩ := card_eq_one.mp s
    have n := no j (by simp [hj])
    rw [hj,wt,sum_singleton] at h
    omega

lemma actual_pair {i} (i0 : L.peak ≠ i) (no : L.modest i)
    (low : L.wt i (L.core i) < 6*L.k) :
    ∃ j l, j ≠ l ∧ L.core i = {j,l} ∧ L.c ≤ L.A i j ∧ L.A i j ≤ L.A i l := by
  have m := L.abc
  have a := L.high
  have b := L.ab
  have c := L.base
  have le := L.ub
  have sm {j} (hj : j ∈ L.core i) (l : L.A i j < L.c) : L.A i j+L.k < L.a := by
    have v : 7*L.k+L.A i j ≤ L.wt i (L.core i)+L.c := L.law_one i0 hj 2 l
    have v' : 7*L.k+L.A i j ≤ L.wt i (L.core i)+L.a := L.law_one i0 hj 0 (by
      change L.A i j < L.a
      omega)
    omega
  have all (j) (hj : j ∈ L.core i) : L.c ≤ L.A i j := by
    by_contra! h
    have s := sm hj h
    have z := L.min_core hj
    have t : 7*L.k+L.A i j ≤ L.wt i (L.core i)+L.a := L.law_one i0 hj 0 (by
      change L.A i j < L.a
      omega)
    let T := (L.core i).erase j
    have n : L.wt i T + L.A i j = L.wt i (L.core i) := sum_erase_add _ _ hj
    have one (l) (hl : l ∈ T) : L.c ≤ L.A i l := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hl
      by_contra! u
      have := sm mem u
      have := L.min_core mem
      have := L.law_two i0 mem hj ne (by omega)
      omega
    have card : 1 < T.card := by
      by_contra! e
      interval_cases g : T.card
      · rw [card_eq_zero.mp g] at n
        rw [wt,sum_empty] at n
        omega
      · obtain ⟨j',hj'⟩ := card_eq_one.mp g
        have t' := no j' (mem_erase.mp (show j' ∈ T by simp [hj'])).2
        rw [hj',wt,sum_singleton] at n
        omega
    obtain ⟨j',hj',l,hl,ne⟩ := one_lt_card.mp card
    have sub := insert_subset hj' (singleton_subset_iff.mpr hl)
    have ge : L.A i j' + L.A i l ≤ L.wt i T := by
      rw [← Finset.sum_pair (f:=L.A i) ne]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    have := one _ hj'
    have := one _ hl
    omega
  have count := L.at_least_two i0 no
  have card : (L.core i).card = 2 := by
    have le' := sum_le_sum (s:=L.core i) (fun j hj => all j hj)
    rw [sum_const,smul_eq_mul] at le'
    by_contra! h
    have t := Nat.mul_le_mul_right L.c (show 3 ≤ (L.core i).card by omega)
    unfold wt at low
    omega
  obtain ⟨j,l,ne,eq⟩ := card_eq_two.mp card
  rcases le_total (L.A i j) (L.A i l) with h|h
  · exact ⟨j,l,ne,eq,all _ (by simp [eq]),h⟩
  · exact ⟨l,j,ne.symm,eq.trans (Finset.pair_comm _ _),all _ (by simp [eq]),h⟩

lemma hi_or_twins {i} (i0 : L.peak ≠ i) (no : L.modest i) (few : ¬L.twins i) :
    6*L.k ≤ L.wt i (L.core i) := by
  by_contra! h
  obtain ⟨j,l,ne,eq,cj,jl⟩ := L.actual_pair i0 no h
  exact few ⟨j,by simp [eq],l,by simp [eq],ne,cj,cj.trans jl⟩

end Layout


/-- The first price used to find a split. The size z in the paper
is implemented by testing 3*t+a against 6*k. -/
def rank (a k t : ℕ) :=
  if 7*k ≤ t+a then 8 else if 4*k ≤ t then 6 else if 7*k ≤ 2*t then 5
  else if 8*k ≤ 3*t then 4 else if a ≤ t then 3 else if 6*k ≤ 3*t+a then 2
  else if a ≤ t+k then 1 else 0

lemma rank_lb (a k t : ℕ) :
    (a ≤ t+k → 1 ≤ rank a k t) ∧ (6*k ≤ 3*t+a → 2 ≤ rank a k t) ∧
    (a ≤ t → 3 ≤ rank a k t) ∧ (8*k ≤ 3*t → 4 ≤ rank a k t) ∧
    (7*k ≤ 2*t → 5 ≤ rank a k t) ∧ (4*k ≤ t → 6 ≤ rank a k t) ∧
    (7*k ≤ t+a → 8 ≤ rank a k t) := by
  unfold rank
  split_ifs <;> omega

/-- Lower envelope for the aggregate size at every score, away from giants. -/
def need (a k s m : ℕ) : Prop :=
  (1 ≤ m → a ≤ s+k) ∧
  (2 ≤ m → 6*k ≤ 3*s+a) ∧
  (3 ≤ m → a ≤ s) ∧
  (4 ≤ m → 12*k ≤ 3*s+2*a) ∧
  (5 ≤ m → 2*a+6*k ≤ 3*s) ∧
  (6 ≤ m → 6*k ≤ s+a) ∧
  (7 ≤ m → a+12*k ≤ 3*s) ∧
  (8 ≤ m → 24*k ≤ 3*s+4*a) ∧
  (9 ≤ m → 6*k ≤ s)

set_option maxHeartbeats 2400000 in
lemma envelope {a k s m t : ℕ} (hi : 2*k < a) (lo : 6*a ≤ 13*k)
    (short : t+a < 7*k) (prior : need a k s m) : need a k (s+t) (m+rank a k t) := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := prior
  unfold rank need
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro h <;>
    split_ifs at h <;> omega


omit [Fintype ι] in
lemma two_sum {z : ι → ℕ} {j l : ι} {S : Finset ι} (ne : j ≠ l)
    (hj : j ∈ S) (hl : l ∈ S) : z j + z l ≤ ∑ i ∈ S, z i := by
  rw [← Finset.sum_pair (f:=z) ne]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset hj (singleton_subset_iff.mpr hl))
    (fun _ _ _ => Nat.zero_le _)

lemma rank_column {a k : ℕ} (hi : 2*k < a) (lo : 6*a ≤ 13*k)
    (z : ι → ℕ) (h : (∑ j, z j) < 6*k) : (∑ j, rank a k (z j)) ≤ 8 := by
  by_cases big : ∃ j, 7*k ≤ z j+a
  · obtain ⟨j,hj⟩ := big
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [rank,if_pos hj]
    · intro l _ ne
      have := two_sum (z:=z) ne (mem_univ _) (mem_univ _)
      unfold rank
      split_ifs <;> omega
  push Not at big
  have est (S : Finset ι) : need a k (∑ i ∈ S, z i) (∑ i ∈ S, rank a k (z i)) := by
    induction S using Finset.induction_on with
    | empty => simp [need]
    | @insert j S out prior =>
      rw [sum_insert out,sum_insert out,add_comm (z j),add_comm (rank a k (z j))]
      exact envelope hi lo (big j) prior
  have h9 := (est univ).2.2.2.2.2.2.2.2
  omega

namespace Layout
variable (L : Layout ι)

lemma poor (v : ℕ → ℕ) (m)
    (col : ∀ z : ι → ℕ, (∑ i, z i) < 6*L.k → (∑ i, v (z i)) ≤ m)
    (pay : m < v L.a + v L.b + v L.c) :
    ∃ i, L.peak ≠ i ∧ (∑ j, v (L.A i j)) < m := by
  have peak : m < ∑ j, v (L.A L.peak j) := by
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun j => v (L.A L.peak j))
      (subset_univ (univ.map L.f)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_map,Fin.sum_univ_three] at le
    exact lt_of_lt_of_le pay le
  by_contra! no
  apply PeakRows.price_contradiction L.A v m L.peak
    (fun j => col _ (L.col j)) _ peak
  intro i
  rcases eq_or_ne L.peak i with h|h
  · rw [← h]; exact peak.le
  · exact no i h

lemma rank_poor :
    ∃ i, L.peak ≠ i ∧ (∑ j ∈ L.core i, rank L.a L.k (L.A i j)) < 8 := by
  have pa := (rank_lb L.a L.k L.a).2.2.1 le_rfl
  have pb := (rank_lb L.a L.k L.b).2.2.1 L.ab
  have pc := (rank_lb L.a L.k L.c).2.2.2.1 L.base
  obtain ⟨i,hi,cost⟩ := L.poor (rank L.a L.k) 8 (rank_column L.high L.ub) (by omega)
  exact ⟨i,hi,lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => Nat.zero_le _)) cost⟩
end Layout


lemma rank_three {a c k x u v : ℕ}
    (ha : 2*k < a) (hc : 8*k ≤ 3*c) (ub : 6*a ≤ 13*k)
    (lc : c < 3*k) (xu : x ≤ u) (uv : u ≤ v)
    (xa : a ≤ x+k)
    (um : u < a → 7*k ≤ x+v+a)
    (cc : x+u < c → 7*k ≤ v+c)
    (vc : v < c → 7*k ≤ x+u+c) :
    8 ≤ rank a k x + rank a k u + rank a k v := by
  have X := rank_lb a k x
  have U := rank_lb a k u
  have V := rank_lb a k v
  rcases lt_or_ge u a with l|l
  · have gap := um l
    rcases le_or_gt (6*k) (3*x+a) with h|h
    · have := X.2.1 h
      have := U.2.1 (by omega)
      have := V.2.2.2.1 (by omega)
      omega
    rcases le_or_gt (6*k) (3*u+a) with j|j
    · have := X.1 xa
      have := U.2.1 j
      have := V.2.2.2.2.1 (by omega)
      omega
    · have := cc (by omega)
      have := X.1 xa
      have := U.1 (by omega)
      have := V.2.2.2.2.2.1 (by omega)
      omega
  · have := U.2.2.1 l
    rcases le_or_gt (6*k) (3*x+a) with h|h
    · have := X.2.1 h
      have := V.2.2.1 (by omega)
      omega
    · have lim : 8*k ≤ 3*v := by
        by_contra! bad
        have := vc (by omega)
        omega
      have := X.1 xa
      have := V.2.2.2.1 lim
      omega

namespace Layout
variable (L : Layout ι)

abbrev cost₁ (i : ι) := ∑ j ∈ L.core i, rank L.a L.k (L.A i j)

lemma first_facts {i} (poor : L.cost₁ i < 8) : L.modest i ∧ ¬L.twins i := by
  constructor
  · intro j hj
    by_contra! h
    have hi := (rank_lb L.a L.k (L.A i j)).2.2.2.2.2.2 h
    exact (not_le.mpr poor) (hi.trans (single_le_sum
      (f:=fun t => rank L.a L.k (L.A i t)) (fun _ _ => Nat.zero_le _) hj))
  · rintro ⟨j,hj,l,hl,ne,cj,cl⟩
    have c := L.base
    have := (rank_lb L.a L.k (L.A i j)).2.2.2.1 (by omega)
    have := (rank_lb L.a L.k (L.A i l)).2.2.2.1 (by omega)
    have := two_sum (z:=fun t => rank L.a L.k (L.A i t)) ne hj hl
    unfold cost₁ at poor
    omega

lemma triple {i j l m} (oi : L.peak ≠ i)
    (hj : j ∈ L.core i) (eq : (L.core i).erase j = {l,m}) (ne : l ≠ m)
    (min : ∀ t ∈ L.core i, L.A i j ≤ L.A i t) (ord : L.A i l ≤ L.A i m)
    (xa : L.a ≤ L.A i j+L.k) : 8 ≤ L.cost₁ i := by
  have hl : l ∈ (L.core i).erase j := by simp [eq]
  have hm : m ∈ (L.core i).erase j := by simp [eq]
  obtain ⟨lj,lm⟩ := mem_erase.mp hl
  obtain ⟨_,mm⟩ := mem_erase.mp hm
  unfold cost₁
  rw [← add_sum_erase _ _ hj,eq,sum_pair ne,← add_assoc]
  have w : L.wt i (L.core i) = L.A i j + (L.A i l+L.A i m) := by
    rw [wt,← add_sum_erase _ _ hj,eq,sum_pair ne]
  have a := L.high
  have b := L.ab
  have c := L.abc
  apply rank_three a L.base L.ub (by omega) (min l lm) ord xa
  · intro h
    have s : 7*L.k+L.A i l ≤ L.wt i (L.core i)+L.a := L.law_one oi lm 0 h
    omega
  · intro h
    have s := L.law_two oi hj lm lj.symm h
    omega
  · intro h
    have s : 7*L.k+L.A i m ≤ L.wt i (L.core i)+L.c := L.law_one oi mm 2 h
    omega

lemma first_least {i j} (oi : L.peak ≠ i) (poor : L.cost₁ i < 8)
    (hj : j ∈ L.core i) (min : ∀ t ∈ L.core i, L.A i j ≤ L.A i t) :
    3*L.A i j+L.a < 6*L.k ∧ (L.A i j+L.k < L.a ∨ 4 ≤ (L.core i).card) := by
  have ha := L.ub
  by_cases sm : L.A i j+L.k < L.a
  · exact ⟨by omega,Or.inl sm⟩
  obtain ⟨modest,no⟩ := L.first_facts poor
  have big := L.hi_or_twins oi modest no
  have n : 4 ≤ (L.core i).card := by
    by_contra! h
    have cards := L.at_least_two oi modest
    have eq := card_erase_of_mem hj
    have cut : L.wt i (L.core i) = L.A i j + L.wt i ((L.core i).erase j) :=
      (add_sum_erase _ _ hj).symm
    have ge : 1 ≤ ((L.core i).erase j).card := by omega
    have le : ((L.core i).erase j).card ≤ 2 := by omega
    interval_cases q : ((L.core i).erase j).card
    · obtain ⟨l,hl⟩ := card_eq_one.mp q
      have jl := (mem_erase.mp (show l ∈ (L.core i).erase j by simp [hl])).1
      have v := L.pair i oi j l jl.symm
      have e : L.wt i ((L.core i).erase j) = L.A i l := by rw [hl,wt,sum_singleton]
      omega
    · obtain ⟨l,m,ne,hlm⟩ := card_eq_two.mp q
      rcases le_total (L.A i l) (L.A i m) with le|le
      · exact (not_le.mpr poor) (L.triple oi hj hlm ne min le (by omega))
      · exact (not_le.mpr poor) (L.triple oi hj (hlm.trans (Finset.pair_comm _ _))
          ne.symm min le (by omega))
  refine ⟨?_,Or.inr n⟩
  by_contra! h
  have low (t) (ht : t ∈ L.core i) : 2 ≤ rank L.a L.k (L.A i t) :=
    (rank_lb _ _ _).2.1 (by have := min _ ht; omega)
  have z := sum_le_sum (s:=L.core i) low
  rw [sum_const,smul_eq_mul] at z
  unfold cost₁ at poor
  omega

end Layout


/-- Two routes to the row with a distinguished least packet. -/
structure Start (L : Layout ι) (i j : ι) : Prop where
  off : L.peak ≠ i
  shy : L.modest i
  few : ¬L.twins i
  mem : j ∈ L.core i
  least : ∀ l ∈ L.core i, L.A i j ≤ L.A i l
  small : 3*L.A i j+L.a < 6*L.k
  how : L.A i j+L.k < L.a ∨ 4 ≤ (L.core i).card ∧ L.cost₁ i < 8

namespace Start
variable {L : Layout ι} {i j : ι} (P : Start L i j)
include P

lemma high : 6*L.k ≤ L.wt i (L.core i) := L.hi_or_twins P.off P.shy P.few

lemma count : 2 ≤ ((L.core i).erase j).card := by
  have n := L.at_least_two P.off P.shy
  have s := card_erase_of_mem P.mem
  by_contra! h
  obtain ⟨l,hl⟩ := card_eq_one.mp (show ((L.core i).erase j).card = 1 by omega)
  have lj := (mem_erase.mp (show l ∈ (L.core i).erase j by simp [hl])).1
  have e := add_sum_erase _ (L.A i) P.mem
  rw [hl,sum_singleton] at e
  have low := L.pair i P.off j l lj.symm
  have high := P.high
  unfold Layout.wt at high
  omega

lemma total : L.A i j + L.wt i ((L.core i).erase j) = L.wt i (L.core i) :=
  add_sum_erase _ _ P.mem

lemma limits : L.wt i ((L.core i).erase j) < 6*L.k := by
  have rem := L.remainder i j (lt_trans L.pos (L.min_core P.mem))
  rw [← L.core_eq P.high,← P.total] at rem
  omega

lemma lower : 4*L.k + L.A i j ≤ L.wt i ((L.core i).erase j) := by
  let S := (L.core i).erase j
  let x := L.A i j
  have eq : x + L.wt i S = L.wt i (L.core i) := P.total
  have lo : L.k < x := L.min_core P.mem
  have hi : 3*x+L.a < 6*L.k := P.small
  have a := L.high
  have ub := L.ub
  have c := L.base
  have tot := L.abc
  have ab := L.ab
  have cnt : 2 ≤ S.card := P.count
  change 4*L.k + x ≤ L.wt i S
  by_contra! bad
  have mem {t} (ht : t ∈ S) : t ∈ L.core i := (mem_erase.mp ht).2
  have bound (t) (ht : t ∈ S) : L.c-x ≤ L.A i t := by
    have l : x ≤ L.A i t := P.least _ (mem ht)
    by_contra! h
    have s := L.law_two P.off (mem ht) P.mem (mem_erase.mp ht).1
      (by change L.A i t + x < _; omega)
    change 7*L.k+(L.A i t+x) ≤ _ at s
    omega
  have mass : S.card*(L.c-x) ≤ L.wt i S := by
    have h := sum_le_sum (s:=S) bound
    rw [sum_const,smul_eq_mul] at h
    exact h
  have max : S.card ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_right (L.c-x) (show 4 ≤ S.card by omega)
    omega
  have how : x+L.k < L.a ∨ 4 ≤ (L.core i).card ∧ L.cost₁ i < 8 := P.how
  have size : S.card = (L.core i).card - 1 := card_erase_of_mem P.mem
  interval_cases n : S.card
  · have sm : x+L.k < L.a := by omega
    obtain ⟨u,v,ne,q⟩ := card_eq_two.mp n
    have hu : u ∈ S := by simp [q]
    have hv : v ∈ S := by simp [q]
    have pick : ∃ t ∈ S, L.A i t < L.c := by
      by_contra! h
      exact P.few ⟨u,mem hu,v,mem hv,ne,h _ hu,h _ hv⟩
    obtain ⟨t,ht,tc⟩ := pick
    have b := bound _ ht
    by_cases ta : L.A i t < L.a
    · have z : 7*L.k+L.A i t ≤ L.wt i (L.core i)+L.a := L.law_one P.off (mem ht) 0 ta
      omega
    · have z : 7*L.k+L.A i t ≤ L.wt i (L.core i)+L.c := L.law_one P.off (mem ht) 2 tc
      omega
  · by_cases all : ∀ t ∈ S, L.A i t < L.a
    · have v (t) (ht : t ∈ S) : 7*L.k+L.A i t ≤ L.wt i (L.core i)+L.a :=
        L.law_one P.off (mem ht) 0 (all t ht)
      have w := sum_le_sum (s:=S) v
      rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,n] at w
      change 3*(7*L.k)+L.wt i S ≤ _ at w
      omega
    push Not at all
    obtain ⟨t,ht,ta⟩ := all
    have num : (S.erase t).card = 2 := by rw [card_erase_of_mem ht,n]
    rcases how with sm|⟨_,price⟩
    · have v := sum_le_sum (s:=S.erase t) fun l hl => bound _ (mem_erase.mp hl).2
      rw [sum_const,smul_eq_mul,num] at v
      have cut : L.A i t + (∑ l ∈ S.erase t, L.A i l) = L.wt i S := add_sum_erase _ _ ht
      omega
    · let r (v : ι) := rank L.a L.k (L.A i v)
      have cheap (l) (hl : l ∈ S.erase t) : 2 ≤ r l :=
        (rank_lb _ _ _).2.1 (by have := bound l (mem_erase.mp hl).2; omega)
      have v := sum_le_sum (s:=S.erase t) cheap
      rw [sum_const,smul_eq_mul,num] at v
      have z : 3 ≤ r t := (rank_lb _ _ _).2.2.1 ta
      by_cases sm : x+L.k < L.a
      · have vv := sum_le_sum (s:=S.erase t) fun l hl => bound _ (mem_erase.mp hl).2
        rw [sum_const,smul_eq_mul,num] at vv
        have cut : L.A i t + (∑ l ∈ S.erase t, L.A i l) = L.wt i S := add_sum_erase _ _ ht
        omega
      have y : 1 ≤ r j := (rank_lb _ _ _).1 (by change L.a ≤ x+L.k; omega)
      have val : r j + (r t + ∑ l ∈ S.erase t, r l) = L.cost₁ i := by
        rw [add_sum_erase _ _ ht]
        exact add_sum_erase _ _ P.mem
      omega
end Start


namespace Start
variable {L : Layout ι} {i j : ι} (P : Start L i j)
include P

lemma find_small (T : Finset ι) (sub : T ⊆ L.core i)
    (hi : 7*L.k ≤ L.wt i T+L.a) : ∃ t ∈ T, L.A i t < L.c := by
  by_contra! bad
  have max : T.card ≤ 1 := by
    by_contra! h
    obtain ⟨l,hl,r,hr,ne⟩ := one_lt_card.mp h
    exact P.few ⟨l,sub hl,r,sub hr,ne,bad _ hl,bad _ hr⟩
  interval_cases n : T.card
  · rw [card_eq_zero.mp n,Layout.wt,sum_empty] at hi
    have := L.ub
    have := L.pos
    omega
  · obtain ⟨t,e⟩ := card_eq_one.mp n
    have := P.shy t (sub (by simp [e]))
    rw [e,Layout.wt,sum_singleton] at hi
    omega

lemma group :
    let S := (L.core i).erase j
    ∃ U ⊆ S, L.A i j ≤ L.wt i U ∧ L.wt i U < L.c ∧
      L.wt i (S \ U)+L.a < 7*L.k := by
  intro S
  have sub : S ⊆ L.core i := erase_subset _ _
  have low : L.wt i S < 6*L.k := P.limits
  have lb : 4*L.k+L.A i j ≤ L.wt i S := P.lower
  have x := L.min_core P.mem
  have a := L.high
  have h := L.ub
  have c := L.base
  obtain ⟨t,ht,sm⟩ := P.find_small S sub (by omega)
  have tmin := P.least t (sub ht)
  have st : {t} ⊆ S := singleton_subset_iff.mpr ht
  have e : L.wt i {t} = L.A i t := sum_singleton _ _
  by_cases good : L.wt i (S \ {t})+L.a < 7*L.k
  · exact ⟨{t},st,by rw [e]; exact tmin,by rw [e]; exact sm,good⟩
  have eq : L.wt i (S \ {t})+L.wt i {t} = L.wt i S := sum_sdiff st
  obtain ⟨r,hr,rc⟩ := P.find_small (S \ {t}) ((sdiff_subset).trans sub) (by omega)
  obtain ⟨rs,ne⟩ := mem_sdiff.mp hr
  have rm := P.least r (sub rs)
  by_cases big : L.a ≤ L.A i r+L.k
  · have sr := singleton_subset_iff.mpr rs
    have e' : L.wt i {r} = L.A i r := sum_singleton _ _
    have v : L.wt i (S \ {r})+L.wt i {r} = L.wt i S := sum_sdiff sr
    exact ⟨{r},sr,by omega,by omega,by omega⟩
  · have sr := insert_subset rs st
    have e' : L.wt i {r,t} = L.A i r+L.A i t :=
      Finset.sum_pair (show r ≠ t by simpa using ne)
    have v : L.wt i (S \ {r,t})+L.wt i {r,t} = L.wt i S := sum_sdiff sr
    exact ⟨{r,t},sr,by omega,by omega,by omega⟩

lemma produce : ∃ B : Split L, B.x = L.A i j := by
  let S := (L.core i).erase j
  obtain ⟨U,sub,lo,uc,va⟩ := P.group
  let V := S \ U
  let u := L.wt i U
  let v := L.wt i V
  have eq : v+u = L.wt i S := sum_sdiff sub
  have eq' : L.A i j + L.wt i S = L.wt i (L.core i) := P.total
  have uns : U ⊆ L.core i := sub.trans (erase_subset _ _)
  have vns : V ⊆ L.core i := sdiff_subset.trans (erase_subset _ _)
  have h : L.load i = L.A i j + u + v := by rw [← L.core_eq P.high]; omega
  have block : Ships (L.A i) univ u v (L.A i j) := by
    apply Ships.extend _ (L.exact_core P.high)
    apply Ships.isolate j P.mem U sub rfl
    exact (L.core_eq P.high).trans h
  have lb : 4*L.k + L.A i j ≤ L.wt i S := P.lower
  have cap : L.wt i S < 6*L.k := P.limits
  refine ⟨⟨i,j,P.off,_,u,v,rfl,P.high,h,block,L.min_core P.mem,lo,uc,va,
    by omega,by omega,P.small,?_,?_,?_⟩,rfl⟩
  · intro l hl
    have w := L.law_mark P.off U uns l hl
    change 7*L.k+u ≤ _ at w
    omega
  · intro l hl
    have q : L.p l + (∑ m ∈ univ.erase l,L.p m) = 7*L.k :=
      (add_sum_erase _ _ (mem_univ _)).trans L.mass
    have w := L.law P.off V vns (univ.erase l) (by change v < _; omega)
    change 7*L.k+v ≤ _ at w
    omega
  · intro hl
    have out : j ∉ U := fun h => (mem_erase.mp (sub h)).1 rfl
    have hq : L.wt i (insert j U) = L.A i j+u := sum_insert out
    have w : 7*L.k+L.wt i (insert j U) ≤ L.wt i (L.core i)+L.c :=
      L.law_mark P.off _ (insert_subset P.mem uns) 2 (hq ▸ hl)
    omega

end Start

namespace Layout
variable (L : Layout ι)
lemma some_split : Nonempty (Split L) := by
  obtain ⟨i,oi,bad⟩ := L.rank_poor
  obtain ⟨no,few⟩ := L.first_facts bad
  have n := L.at_least_two oi no
  obtain ⟨j,hj,least⟩ := exists_min_image (L.core i) (L.A i) (card_pos.mp (by omega))
  obtain ⟨small,how⟩ := L.first_least oi bad hj least
  have P : Start L i j := ⟨oi,no,few,hj,least,small,how.imp_right (fun x => ⟨x,bad⟩)⟩
  obtain ⟨B,_⟩ := P.produce
  exact ⟨B⟩
end Layout


/- Linear price, with a free interval at zero and a premium for a full bin. -/
def clip (k e t : ℕ) := if t ≤ e then 0 else if 6*k ≤ t+e then 6*k else t

lemma clip_column {k e : ℕ} (z : ι → ℕ) (h : (∑ i, z i) < 6*k) :
    (∑ i, clip k e (z i)) ≤ 6*k := by
  by_cases large : ∃ i, 6*k ≤ z i+e
  · obtain ⟨j,hj⟩ := large
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · unfold clip
      split_ifs <;> omega
    · intro i _ ne
      have := two_sum (z:=z) ne (mem_univ _) (mem_univ _)
      rw [clip,if_pos (by omega)]
  · push Not at large
    refine le_trans (sum_le_sum (s:=univ) (fun i _ => ?_)) h.le
    unfold clip
    have := large i
    split_ifs <;> omega

namespace Layout
variable (L : Layout ι)

lemma reference :
    ∃ j, L.peak ≠ j ∧ 2 ≤ (L.core j).card ∧ L.wt j (L.core j) < 6*L.k := by
  obtain ⟨B⟩ := L.some_split
  obtain ⟨C,_⟩ := B.first
  have cap := C.capE
  have h := L.high
  have m := L.abc
  have b := L.ab
  have c := L.bc
  have pk := L.pos
  have peaks (x) (l : L.a ≤ x) (r : x ≤ L.c) : clip L.k C.e x = x := by
    unfold clip
    rw [if_neg (by omega),if_neg (by omega)]
  obtain ⟨j,bj,hj⟩ := L.poor (clip L.k C.e) (6*L.k) clip_column (by
    rw [peaks _ le_rfl (b.trans c),peaks _ b c,peaks _ (b.trans c) le_rfl]
    omega)
  let S := L.keep j C.e
  have all (l) (hl : l ∈ S) : clip L.k C.e (L.A j l) = L.A j l ∧ L.A j l+C.e < 6*L.k := by
    have le := single_le_sum (f:=fun i => clip L.k C.e (L.A j i))
      (fun _ _ => Nat.zero_le _) (mem_univ l)
    have he : C.e < L.A j l := (mem_filter.mp hl).2
    unfold clip at le ⊢
    rw [if_neg (not_le.mpr he)] at le ⊢
    by_cases x : 6*L.k ≤ L.A j l+C.e
    · rw [if_pos x] at le
      exact (not_le.mpr hj le).elim
    · rw [if_neg x]; exact ⟨rfl,by omega⟩
  have low : L.wt j S < 6*L.k := by
    refine lt_of_le_of_lt ?_ hj
    calc
      _ = ∑ i ∈ S, clip L.k C.e (L.A j i) := sum_congr rfl (fun i hi => (all i hi).1.symm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have room := C.retain low
  change 6*L.k ≤ L.wt j S+C.e at room
  refine ⟨j,bj,?_⟩
  rw [← C.clean low]
  refine ⟨?_,low⟩
  change 2 ≤ S.card
  by_contra! e
  interval_cases q : S.card
  · rw [card_eq_zero.mp q,wt,sum_empty] at room
    omega
  · obtain ⟨i,eq⟩ := card_eq_one.mp q
    have := (all i (by simp [eq])).2
    rw [eq,wt,sum_singleton] at room
    omega
end Layout


/-- Zero out low packets, and reserve the entire budget for a large packet. -/
def wall (a k m : ℕ) (v : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x+k < a then 0 else if 7*k ≤ x+a then m else v x

lemma wall_column {a k m : ℕ} (v : ℕ → ℕ)
    (bin : ∀ z : ι → ℕ, (∑ j, z j) < 6*k → (∑ j, v (z j)) ≤ m)
    (z : ι → ℕ) (hz : (∑ j, z j) < 6*k) : (∑ j, wall a k m v (z j)) ≤ m := by
  by_cases h : ∃ j, 7*k ≤ z j+a
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [wall,if_pos hj]
      split <;> omega
    · intro l _ ne
      have := two_sum (z:=z) ne (mem_univ _) (mem_univ _)
      rw [wall,if_pos (by omega)]
  push Not at h
  refine le_trans (sum_le_sum (s:=univ) fun j _ => ?_) (bin z hz)
  rw [wall,if_neg (not_le.mpr (h j))]
  split <;> omega

namespace Layout
variable (L : Layout ι)

lemma wall_poor (v : ℕ → ℕ) (m : ℕ)
    (bin : ∀ z : ι → ℕ, (∑ j, z j) < 6*L.k → (∑ j, v (z j)) ≤ m)
    (pay : m < ∑ i, v (L.p i)) :
    ∃ i, L.peak ≠ i ∧ L.modest i ∧
      (∑ j, wall L.a L.k m v (L.A i j)) < m := by
  have peak := L.abc
  have a := L.high
  have b := L.ab
  have c := L.bc
  have kp := L.pos
  have same (x) (u : L.a ≤ x) (v' : x ≤ L.c) : wall L.a L.k m v x = v x := by
    rw [wall,if_neg (by omega),if_neg (by omega)]
  rw [Fin.sum_univ_three] at pay
  obtain ⟨i,hi,low⟩ := L.poor (wall L.a L.k m v) m (wall_column v bin) (by
    rw [same _ le_rfl (b.trans c),same _ b c,same _ (b.trans c) le_rfl]
    exact pay)
  refine ⟨i,hi,?_,low⟩
  intro j _
  by_contra! h
  have t := single_le_sum (f:=fun l => wall L.a L.k m v (L.A i l))
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  have eq : wall L.a L.k m v (L.A i j) = m := by rw [wall,if_neg (by omega),if_pos h]
  rw [eq] at t
  exact (not_le.mpr low) t

lemma wall_back {i : ι} {m : ℕ} {v : ℕ → ℕ} (no : L.modest i)
    (poor : (∑ j, wall L.a L.k m v (L.A i j)) < m)
    {S : Finset ι} (sub : S ⊆ L.core i)
    (floor : ∀ j ∈ S, L.a ≤ L.A i j+L.k) :
    (∑ j ∈ S, v (L.A i j)) < m := by
  have eq : (∑ j ∈ S, v (L.A i j)) = ∑ j ∈ S, wall L.a L.k m v (L.A i j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [wall,if_neg (not_lt.mpr (floor j hj)),if_neg (not_le.mpr (no j (sub hj)))]
  rw [eq]
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => Nat.zero_le _)) poor

lemma mark_ranges (U : Finset (Fin 3)) :
    let h := ∑ i ∈ U, L.p i
    h = 0 ∨ (L.a ≤ h ∧ h ≤ L.c) ∨
      (7*L.k ≤ h+L.c ∧ h+L.a ≤ 7*L.k) ∨ h = 7*L.k := by
  intro h
  have eq : h = (if (0 : Fin 3) ∈ U then L.a else 0) +
      (if (1 : Fin 3) ∈ U then L.b else 0) + (if (2 : Fin 3) ∈ U then L.c else 0) := by
    have hf : univ.filter (fun i => i ∈ U) = U := by ext; simp
    change (∑ i ∈ U, L.p i) = _
    conv_lhs => rw [← hf,sum_filter,Fin.sum_univ_three]
  have := L.abc
  have := L.ab
  have := L.bc
  split_ifs at eq <;> omega

lemma twin_gap {i j l} (ne : j ≠ l) (cj : L.c ≤ L.A i j) (cl : L.c ≤ L.A i l)
    {T : Finset ι} (sub : T ⊆ {j,l}) (U : Finset (Fin 3))
    (lt : L.wt i T < ∑ m ∈ U, L.p m) :
    7*L.k + L.wt i T ≤ L.wt i {j,l} + ∑ m ∈ U, L.p m := by
  have h : L.wt i T = (if j ∈ T then L.A i j else 0) +
      (if l ∈ T then L.A i l else 0) := by
    have hf : ({j,l} : Finset ι).filter (fun m => m ∈ T) = T :=
      by ext m; rw [mem_filter]; exact and_iff_right_of_imp (fun h => sub h)
    unfold wt
    conv_lhs => rw [← hf,sum_filter,sum_pair ne]
  have both : L.wt i {j,l} = L.A i j+L.A i l := Finset.sum_pair ne
  have := L.base
  have := L.high
  have := L.mark_ranges U
  dsimp only at this
  split_ifs at h <;> omega
end Layout


namespace Layout
variable (L : Layout ι)

/- Use the price-demand interface of @nikcron's upper_exclusion.
A light pair inside a larger row already provides a low profile.
A heavy profile has to be taken from a whole, unchanged row. -/
set_option maxHeartbeats 1600000 in
lemma narrow : ∃ B : Split L, B.x+L.k < L.a := by
  obtain ⟨j,bj,num,low⟩ := L.reference
  by_contra! notFound
  have pk := L.pos
  have a := L.high
  have b := L.ab
  have c := L.base
  have ub := L.ub
  have abc := L.abc
  have priceY : 5*L.k ≤ L.wt j (L.core j) := by
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (L.core j).card from num)
    have x := L.min_core hu
    by_cases huge : L.c ≤ L.A j u
    · by_cases l : L.c ≤ L.A j v
      · have y : L.A j u + L.A j v ≤ L.wt j (L.core j) := two_sum ne hu hv
        omega
      have h : 7*L.k+L.A j v ≤ L.wt j (L.core j)+L.c :=
        L.law_one bj hv 2 (lt_of_not_ge l)
      have := L.min_core hv
      omega
    · have h : 7*L.k+L.A j u ≤ L.wt j (L.core j)+L.c :=
        L.law_one bj hu 2 (lt_of_not_ge huge)
      omega
  refine PeakRows.upper_exclusion L.pos L.p (L.core j) (L.A j)
    L.order (by change L.k < L.a; omega) L.high L.mass
    (fun _ h => L.min_core h) num low (fun _ st u h => L.law bj _ st u h) ?_ L.base
  intro v m bin pay
  obtain ⟨i,bi,no,bad⟩ := L.wall_poor v m bin pay
  by_cases yes : L.twins i
  · obtain ⟨r,hr,s,hs,ne,cr,cs⟩ := yes
    let S : Finset ι := {r,s}
    have sub : S ⊆ L.core i := insert_subset hr (singleton_subset_iff.mpr hs)
    have cost := L.wall_back no bad sub (by
      intro t ht
      rcases mem_insert.mp ht with h|h
      · subst t; omega
      · have := mem_singleton.mp h; subst t; omega)
    have eq : L.wt i S = L.A i r + L.A i s := Finset.sum_pair ne
    have light := L.pair i bi _ _ ne
    let g := 7*L.k-L.wt i S
    refine ⟨S,L.A i,g,fun t ht => L.min_core (sub ht),?_,?_,
      fun t _ w _ d => L.pair i bi t w d,?_,?_,?_,cost⟩
    · change L.wt i S + g = _
      unfold g; omega
    · unfold g; omega
    · intro T st U lt
      have h : 7*L.k + L.wt i T ≤ L.wt i S + ∑ z ∈ U, L.p z :=
        L.twin_gap ne cr cs st U lt
      change L.wt i T + g ≤ _
      unfold g; omega
    · intro h; unfold g at h; omega
    · intro h; change 6*L.k ≤ L.wt i S at h; omega
  have high := L.hi_or_twins bi no yes
  have card := L.at_least_two bi no
  obtain ⟨r,hr,least⟩ := exists_min_image (L.core i) (L.A i) (card_pos.mp (by omega))
  have floor : L.a ≤ L.A i r + L.k := by
    by_contra! sm
    have init : Start L i r := ⟨bi,no,yes,hr,least,by omega,Or.inl sm⟩
    obtain ⟨B,hB⟩ := init.produce
    have := notFound B
    omega
  have cost := L.wall_back no bad (Subset.refl (L.core i))
    (fun l hl => by have := least l hl; omega)
  let g := 7*L.k-L.wt i (L.core i)
  have total := L.core_eq high
  have upper : L.load i ≤ 7*L.k := L.rows i
  have ij : i ≠ j := by intro e; subst j; omega
  refine ⟨L.core i,L.A i,g,fun _ h => L.min_core h,?_,?_,
    fun t _ w _ d => L.pair i bi t w d,?_,?_,?_,cost⟩
  · change L.wt i (L.core i) + g = _
    unfold g; omega
  · unfold g; omega
  · intro T st U lt
    have h := L.law bi _ st U lt
    change L.wt i T + g ≤ _
    unfold g; omega
  · intro h T st U su lt
    obtain ⟨w,hw⟩ := L.light
    obtain ⟨l,il,jl⟩ := L.third i j
    have above : L.load w + L.k < L.load i := by unfold g at h; omega
    have z := PeakRows.core_gap_above L.A L.opt ij il jl above T U su lt
    change L.load i + L.wt j U ≤ L.wt j (L.core j) + L.wt i T at z
    change L.wt i (L.core i) + L.wt j U ≤ L.wt j (L.core j) + L.wt i T
    rw [total]
    exact z
  · intro _ p f y
    have bp (t) (out : t ∉ univ.map L.f) : L.A L.peak t = 0 := by
      rw [L.mark] at out
      exact Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
    have room : 6*L.k ≤ L.wt j (L.core j) + L.k := by omega
    have z := PeakRows.no_repack_triple L.A bi bj ij L.pos L.col L.opt L.full _
      (L.core i) (L.core j) L.f rfl bp (L.exact_core high)
      (fun t ht => L.cap_out j L.k t ht) low room p f y
    have w : (∑ t ∈ L.core i, L.A i t) = ∑ t, L.A i t := total
    rw [← w] at z
    rw [show 2*L.k-L.k = L.k by omega]
    exact z
end Layout


namespace Layout

variable (L : Layout ι)

abbrev d := L.a-L.k
abbrev budget := 6*L.k*L.d

lemma dk : L.k < L.d := by have := L.high; unfold d; omega
lemma du : 6*L.d ≤ 7*L.k := by have := L.ub; unfold d; omega
lemma da : L.d + L.k = L.a := by have := L.high; unfold d; omega

/-- The final column price, scaled by d for integer arithmetic. -/
def bill (e t : ℕ) :=
  if t ≤ e then 0 else if t ≤ L.k then t*L.k else if t < L.d then L.k*L.d
  else if t+L.a < 7*L.k then t*L.d else if t < 5*L.k then 5*L.k*L.d
  else if t+e < 6*L.k then L.budget-(6*L.k-t)*L.k else L.budget

lemma bill_base {e t} (ek : e ≤ L.k) (tk : L.k < t) (small : t+L.a < 7*L.k) :
    L.bill e t = (if t < L.d then L.k else t)*L.d := by
  unfold bill
  rw [if_neg (by omega),if_neg (by omega),if_pos small]
  split <;> rfl

lemma bill_giant {e t} (ek : e ≤ L.k) (large : 7*L.k ≤ t+L.a) :
    L.bill e t = if t < 5*L.k then 5*L.k*L.d else
      if t+e < 6*L.k then L.budget-(6*L.k-t)*L.k else L.budget := by
  have := L.high
  have := L.ub
  have := L.du
  unfold bill
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

lemma at_least_five {e t} (ek : e ≤ L.k) (large : 7*L.k ≤ t+L.a) :
    5*L.k*L.d ≤ L.bill e t := by
  rw [L.bill_giant ek large]
  have h := L.dk
  unfold budget
  split_ifs
  · exact le_rfl
  · have u := Nat.mul_le_mul (show 6*L.k-t ≤ L.k by omega) h.le
    have q : 5*L.k*L.d + (6*L.k-t)*L.k ≤ 6*L.k*L.d := by nlinarith only [u]
    omega
  · exact Nat.mul_le_mul_right _ (by omega)

lemma bill_core {e t} (ek : e ≤ L.k) (tk : L.k < t) : L.k*L.d ≤ L.bill e t := by
  rcases lt_or_ge (t+L.a) (7*L.k) with sm|bg
  · rw [L.bill_base ek tk sm]
    exact Nat.mul_le_mul_right _ (by split <;> omega)
  · exact le_trans (Nat.mul_le_mul_right _ (show L.k ≤ 5*L.k by omega))
      (L.at_least_five ek bg)

lemma bill_medium {e t} (h : t ≤ L.k) : L.bill e t ≤ t*L.k := by
  rw [bill,if_pos h]
  split <;> omega

lemma bill_small {e t} (ek : e ≤ L.k) (h : t+L.a < 7*L.k) :
    L.bill e t ≤ t*L.d := by
  rcases le_or_gt t L.k with sm|lg
  · exact le_trans (L.bill_medium sm) (Nat.mul_le_mul_left _ L.dk.le)
  rw [L.bill_base ek lg h]
  exact Nat.mul_le_mul_right _ (by split <;> omega)

lemma bill_column {e : ℕ} (ek : e ≤ L.k) (de : L.d ≤ L.k+e)
    (z : ι → ℕ) (hz : (∑ i, z i) < 6*L.k) :
    (∑ i, L.bill e (z i)) ≤ L.budget := by
  by_cases big : ∃ j, 7*L.k ≤ z j+L.a
  · obtain ⟨j,hj⟩ := big
    let S := univ.erase j
    have h : z j + (∑ i ∈ S, z i) < 6*L.k := (add_sum_erase _ _ (mem_univ _)).trans_lt hz
    have ha := L.da
    have d := L.du
    have sm (i) (hi : i ∈ S) : z i ≤ ∑ l ∈ S, z l :=
      single_le_sum (f:=z) (fun _ _ => Nat.zero_le _) hi
    rw [← add_sum_erase _ _ (mem_univ j),L.bill_giant ek hj]
    have cover (all : ∀ l ∈ S, z l ≤ L.k) :
        (∑ l ∈ S, L.bill e (z l)) ≤ (∑ l ∈ S, z l)*L.k := by
      rw [sum_mul]
      exact sum_le_sum (s:=S) (fun l hl => L.bill_medium (all l hl))
    rcases lt_or_ge (z j) (5*L.k) with lo|ge
    · rw [if_pos lo]
      suffices (∑ l ∈ S, L.bill e (z l)) ≤ L.k*L.d by
        unfold budget
        change 5*L.k*L.d+(∑ l ∈ S,L.bill e (z l)) ≤ _
        nlinarith only [this]
      by_cases all : ∀ l ∈ S, z l ≤ L.k
      · rw [mul_comm]
        exact le_trans (cover all) (Nat.mul_le_mul_right _ (by omega))
      push Not at all
      obtain ⟨r,hr,kr⟩ := all
      rw [sum_eq_single_of_mem r hr]
      · have := sm r hr
        rw [bill,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      · intro l hl ne
        have := two_sum (z:=z) ne hl hr
        rw [bill,if_pos (by omega)]
    · rw [if_neg (not_lt.mpr ge)]
      split
      · have cost := cover (fun l hl => by have := sm _ hl; omega)
        have scale := L.dk
        have m := Nat.mul_le_mul_right L.k (show (∑ i ∈ S,z i) ≤ 6*L.k-z j by omega)
        have ge' : (6*L.k-z j)*L.k ≤ L.budget :=
          Nat.mul_le_mul (by omega) scale.le
        change _ + (∑ l ∈ S, L.bill e (z l)) ≤ _
        omega
      · have nil : (∑ l ∈ S,L.bill e (z l)) = 0 := by
          apply sum_eq_zero
          intro l hl
          have := sm _ hl
          rw [bill,if_pos (by omega)]
        exact (congrArg (L.budget + ·) nil).trans_le (le_of_eq (add_zero _))
  push Not at big
  refine le_trans (sum_le_sum (s:=univ) fun i _ => L.bill_small ek (big i)) ?_
  rw [← sum_mul]
  exact Nat.mul_le_mul_right L.d hz.le

end Layout


namespace Layout
variable (L : Layout ι)

lemma cheap_final {e : ℕ} (ek : e ≤ L.k) (de : L.d ≤ L.k+e) :
    ∃ i, L.peak ≠ i ∧ (∑ j, L.bill e (L.A i j)) < L.budget := by
  have high := L.high
  have le := L.du
  have m := L.abc
  have b := L.ab
  have c := L.bc
  have kp := L.pos
  have peaks (t) (l : L.a ≤ t) (r : t ≤ L.c) : L.bill e t = t*L.d := by
    rw [L.bill_base ek (by omega) (by omega),if_neg (by omega)]
  apply L.poor _ _ (L.bill_column ek de)
  rw [peaks _ le_rfl (b.trans c),peaks _ b c,peaks _ (b.trans c) le_rfl,
    ← add_mul,← add_mul,m]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (lt_trans L.pos L.dk)

def unitCost (t : ℕ) := if t < L.d then L.k else t

lemma four_units {i} (T : Finset ι) (sub : T ⊆ L.core i)
    (mass : L.a+L.b ≤ L.wt i T) :
    4*L.k ≤ ∑ j ∈ T, L.unitCost (L.A i j) := by
  have dk := L.dk
  have da := L.da
  have du := L.du
  have ab := L.ab
  rcases le_or_gt 4 T.card with large|small
  · have le (j) (hj : j ∈ T) : L.k ≤ L.unitCost (L.A i j) := by
      have := L.min_core (sub hj)
      unfold unitCost; split <;> omega
    have z := sum_le_sum le
    rw [sum_const,smul_eq_mul] at z
    exact le_trans (Nat.mul_le_mul_right _ large) z
  obtain ⟨j,hj,full⟩ : ∃ j ∈ T, L.d ≤ L.A i j := by
    by_contra! h
    have hi := sum_le_sum (s:=T) fun j hj => (h j hj).le
    rw [sum_const,smul_eq_mul] at hi
    have := Nat.mul_le_mul_right L.d (show T.card ≤ 3 by omega)
    unfold wt at mass
    omega
  let S := T.erase j
  have n : S.card ≤ 2 := by unfold S; rw [card_erase_of_mem hj]; omega
  have lim (l) (_ : l ∈ S) :
      L.A i l ≤ L.unitCost (L.A i l)+(L.d-L.k) := by unfold unitCost; split <;> omega
  have v := sum_le_sum (s:=S) lim
  rw [sum_add_distrib,sum_const,smul_eq_mul] at v
  have h := Nat.mul_le_mul_right (L.d-L.k) n
  have eq : L.A i j+(∑ l ∈ S,L.A i l) = L.wt i T := add_sum_erase _ _ hj
  rw [← add_sum_erase _ _ hj,show L.unitCost (L.A i j) = L.A i j from if_neg (not_lt.mpr full)]
  change 4*L.k ≤ L.A i j+(∑ l ∈ S,L.unitCost (L.A i l))
  omega

lemma one_discount {i j} (off : L.peak ≠ i) (no : L.modest i)
    (hj : j ∈ L.core i) (cheap : L.A i j < L.d)
    (many : ∀ l ∈ (L.core i).erase j, L.d ≤ L.A i l) :
    5*L.k ≤ L.wt i ((L.core i).erase j) := by
  have ha := L.ub
  have hc := L.base
  have hd := L.da
  have dk := L.dk
  by_cases h : L.twins i
  · obtain ⟨t,ht,r,hr,ne,ct,cr⟩ := h
    have tj : t ≠ j := by intro e; subst t; omega
    have rj : r ≠ j := by intro e; subst r; omega
    have z : L.A i t+L.A i r ≤ L.wt i ((L.core i).erase j) :=
      two_sum ne (mem_erase.mpr ⟨tj,ht⟩) (mem_erase.mpr ⟨rj,hr⟩)
    omega
  have least (t) (ht : t ∈ L.core i) : L.A i j ≤ L.A i t := by
    rcases eq_or_ne t j with rfl|ne
    · exact le_rfl
    exact le_trans cheap.le (many t (mem_erase.mpr ⟨ne,ht⟩))
  have P : Start L i j := ⟨off,no,h,hj,least,by omega,Or.inl (by omega)⟩
  have := P.lower
  have := L.min_core hj
  omega

lemma no_cut_loss {i} (off : L.peak ≠ i) (no : L.modest i)
    (high : 6*L.k ≤ L.wt i (L.core i)) :
    6*L.k ≤ ∑ j ∈ L.core i, L.unitCost (L.A i j) := by
  have d := L.du
  have a := L.da
  have c := L.base
  have m := L.abc
  by_cases h : ∃ j ∈ L.core i, L.A i j < L.d
  · obtain ⟨j,hj,cheap⟩ := h
    rw [← add_sum_erase _ _ hj,show L.unitCost (L.A i j) = L.k from if_pos cheap]
    let S := (L.core i).erase j
    by_cases g : ∀ l ∈ S, L.d ≤ L.A i l
    · have n := L.one_discount off no hj cheap g
      have eq : (∑ l ∈ S, L.unitCost (L.A i l)) = L.wt i S :=
        sum_congr rfl (fun l hl => if_neg (not_lt.mpr (g l hl)))
      change 5*L.k ≤ L.wt i S at n
      change 6*L.k ≤ L.k+∑ l ∈ S,L.unitCost (L.A i l)
      omega
    push Not at g
    obtain ⟨l,hl,lc⟩ := g
    have lj := (mem_erase.mp hl).1
    have gap := L.law_two off (mem_erase.mp hl).2 hj lj (by omega)
    have h0 : L.A i j + (L.A i l + L.wt i (S.erase l)) = L.wt i (L.core i) := by
      unfold wt
      rw [add_sum_erase _ _ hl]
      exact add_sum_erase _ _ hj
    have z := L.four_units (S.erase l) ((erase_subset _ _).trans (erase_subset _ _)) (by omega)
    rw [← add_sum_erase _ _ hl,show L.unitCost (L.A i l) = L.k from if_pos lc]
    omega
  push Not at h
  have eq : (∑ j ∈ L.core i,L.unitCost (L.A i j)) = L.wt i (L.core i) :=
    sum_congr rfl (fun j hj => if_neg (not_lt.mpr (h j hj)))
  omega

lemma fully_paid {e i} (ek : e ≤ L.k) (off : L.peak ≠ i) (no : L.modest i)
    (high : 6*L.k ≤ L.wt i (L.core i)) :
    L.budget ≤ ∑ j, L.bill e (L.A i j) := by
  have m := Nat.mul_le_mul_right L.d (L.no_cut_loss off no high)
  rw [sum_mul] at m
  refine le_trans m (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (L.core i))
    (fun _ _ _ => Nat.zero_le _)))
  exact sum_le_sum fun j hj => le_of_eq (L.bill_base ek (L.min_core hj) (no j hj)).symm
end Layout


namespace Layout
variable (L : Layout ι)
abbrev tails (i) (e : ℕ) := L.keep i e \ L.core i

lemma core_sub {e} (ek : e ≤ L.k) (i) : L.core i ⊆ L.keep i e :=
  fun _ hj => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ek (L.min_core hj)⟩

lemma tail_small {i j e} (hj : j ∈ L.tails i e) : L.A i j ≤ L.k :=
  L.cap_out i L.k j (mem_sdiff.mp hj).2
lemma tail_big {i j e} (hj : j ∈ L.tails i e) : e < L.A i j :=
  (mem_filter.mp (mem_sdiff.mp hj).1).2

lemma tail_add {e} (ek : e ≤ L.k) (i) :
    L.wt i (L.tails i e)+L.wt i (L.core i) = L.wt i (L.keep i e) :=
  sum_sdiff (L.core_sub ek i)

lemma tail_sub {e f} (le : e ≤ f) (i) : L.tails i f ⊆ L.tails i e := by
  intro j hj
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt le (L.tail_big hj)⟩,
    (mem_sdiff.mp hj).2⟩

lemma deficit {e i} (ek : e ≤ L.k) (h : (∑ j, L.bill e (L.A i j)) < L.budget) :
    L.wt i (L.tails i e)*L.k + (∑ j ∈ L.core i, L.bill e (L.A i j)) < L.budget := by
  let f (j) := L.bill e (L.A i j)
  have low : (∑ j ∈ L.keep i e, f j) < L.budget :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) h
  have eq : L.wt i (L.tails i e)*L.k = ∑ j ∈ L.tails i e, f j := by
    rw [wt,sum_mul]
    apply sum_congr rfl
    intro j hj
    unfold f
    rw [bill,if_neg (not_le.mpr (L.tail_big hj)),if_pos (L.tail_small hj)]
  rw [eq]
  exact lt_of_eq_of_lt (sum_sdiff (f:=f) (L.core_sub ek i)) low

lemma only {e i} (ek : e ≤ L.k) (h : (∑ j, L.bill e (L.A i j)) < L.budget)
    (no : ¬L.modest i) : ∃ j, L.core i = {j} ∧ 7*L.k ≤ L.A i j+L.a := by
  unfold modest at no
  push Not at no
  obtain ⟨j,hj,large⟩ := no
  refine ⟨j,?_,large⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr hj)
  intro l hl
  by_contra! out
  have ne : l ≠ j := fun eq => out (mem_singleton.mpr eq)
  have le := two_sum (z:=fun t => L.bill e (L.A i t)) ne (mem_univ _) (mem_univ _)
  have one := L.bill_core ek (L.min_core hl)
  have two := L.at_least_five ek large
  unfold budget at h
  nlinarith only [h,le,one,two]
end Layout

namespace Cut
variable {L : Layout ι} {B : Split L} (C : Cut B)

lemma enough_tails {i j} (off : L.peak ≠ i) (ij : B.i ≠ i)
    (narrow : B.x+L.k < L.a) (rate : C.e+3*L.k = L.a+B.x)
    (one : L.core i = {j}) (small : L.A i j < 5*L.k) :
    L.d ≤ L.wt i (L.tails i C.e) := by
  let f := B.D+B.x-6*L.k
  have room := C.room
  have up := B.upper
  have ek := C.capE
  have ff : 6*L.k+f = B.D+B.x := by unfold f; omega
  have fk : f ≤ L.k := by omega
  have lb : C.e ≤ f := by omega
  have total : L.wt i (L.core i) = L.A i j := by rw [one,Layout.wt,sum_singleton]
  have cut := L.tail_add fk i
  have count : 1 < (L.tails i f).card := by
    by_contra! n
    have h : L.wt i (L.tails i f) < B.x := by
      have z := sum_le_sum (s:=L.tails i f) fun _ hj => L.tail_small hj
      rw [sum_const,smul_eq_mul] at z
      have m := Nat.mul_le_mul_right L.k (show (L.tails i f).card ≤ 1 by omega)
      have := B.pos
      unfold Layout.wt; omega
    have b := B.honor ij ff.le _ (sdiff_subset (s:=L.keep i f)) h
    change B.D + L.wt i (L.tails i f) ≤ L.wt i (L.keep i f) at b
    have heavy : 4*L.k+B.x ≤ B.D := B.lower
    have := B.pos
    omega
  by_contra! bad
  have target : ∃ t ∈ L.tails i f, 2*L.A i t+L.k ≤ L.a := by
    obtain ⟨l,hl,t,ht,ne⟩ := one_lt_card.mp count
    have le : L.A i l + L.A i t ≤ L.wt i (L.tails i C.e) :=
      two_sum ne (L.tail_sub lb i hl) (L.tail_sub lb i ht)
    have := L.da
    rcases le_total (L.A i t) (L.A i l) with z|z
    · exact ⟨t,ht,by omega⟩
    · exact ⟨l,hl,by omega⟩
  obtain ⟨t,ht,hi⟩ := target
  have mt := L.tail_big ht
  have sub := L.tail_sub lb i ht
  have gain := C.giant off ij narrow rate (mem_sdiff.mp sub).1 (L.tail_small ht) (by omega) hi
  have := L.tail_add ek i
  have := L.da
  omega
end Cut


namespace Cut
variable {L : Layout ι} {B : Split L} (C : Cut B)

lemma no_giant {i} (off : L.peak ≠ i)
    (narrow : B.x+L.k < L.a) (rate : C.e+3*L.k=L.a+B.x)
    (bad : (∑ j, L.bill C.e (L.A i j)) < L.budget) :
    L.modest i := by
  by_contra no
  obtain ⟨j,one,large⟩ := L.only C.capE bad no
  have price := L.deficit C.capE bad
  rw [one,sum_singleton,L.bill_giant C.capE large] at price
  have eq : L.wt i (L.core i) = L.A i j := by rw [one,Layout.wt,sum_singleton]
  have add := L.tail_add C.capE i
  rcases lt_or_ge (L.A i j) (5*L.k) with low|high
  · rw [if_pos low] at price
    have ij : B.i ≠ i := by
      intro e
      have z := B.retained
      rw [e,eq] at z
      omega
    have h := C.enough_tails off ij narrow rate one low
    unfold Layout.budget at price
    have u := Nat.mul_le_mul_right L.k h
    nlinarith only [u,price]
  rw [if_neg (not_lt.mpr high)] at price
  split at price
  · rename_i e
    have bound : 6*L.k ≤ L.wt i (L.keep i C.e) := by
      by_contra! low
      have := C.retain low
      rw [C.clean low,eq] at this
      omega
    have h := Nat.mul_le_mul_right L.k
      (show 6*L.k-L.A i j ≤ L.wt i (L.tails i C.e) by omega)
    omega
  · omega

lemma priced_medium {i} (off : L.peak ≠ i) (ij : B.i ≠ i)
    (narrow : B.x+L.k < L.a)
    (core : 16*L.k ≤ 3*L.wt i (L.core i))
    (low : L.wt i (L.core i) < 6*L.k)
    (has : (L.tails i C.e).Nonempty) :
    L.budget ≤ L.wt i (L.tails i C.e)*L.k + L.wt i (L.core i)*L.d := by
  let G := 6*L.k-L.wt i (L.core i)
  let T := L.wt i (L.tails i C.e)
  have gap : 6*L.k = G+L.wt i (L.core i) := by unfold G; omega
  have bal : 7*G ≤ 6*T := by
    rcases le_or_gt (9*T) (7*L.k) with h|h
    · obtain ⟨l,hl⟩ := has
      have big : C.e < T := lt_of_lt_of_le (L.tail_big hl)
        (single_le_sum (f:=L.A i) (fun _ _ => Nat.zero_le _) hl)
      have w := C.medium off ij narrow sdiff_subset (fun _ m => L.tail_small m) big h
      have add := L.tail_add C.capE i
      change 42*L.k+T ≤ _ at w
      change T+_ = _ at add
      omega
    · omega
  have d := L.du
  have charge : G*L.d ≤ T*L.k := by
    nlinarith only [Nat.mul_le_mul_left G d,Nat.mul_le_mul_right L.k bal]
  unfold Layout.budget
  rw [gap,add_mul]
  exact Nat.add_le_add_right charge _

lemma finishes (narrow : B.x+L.k < L.a)
    (rate : C.e+3*L.k = L.a+B.x) : False := by
  have d := L.da
  have hd := L.du
  have c := L.base
  have hx := B.pos
  obtain ⟨i,off,bad⟩ := L.cheap_final C.capE (by omega)
  have no := C.no_giant off narrow rate bad
  have low : L.wt i (L.core i) < 6*L.k :=
    lt_of_not_ge fun h => (not_le.mpr bad) (L.fully_paid C.capE off no h)
  have ij : B.i ≠ i := by
    intro eq
    have high := B.retained
    rw [eq] at high
    omega
  obtain ⟨j,l,ne,pair,ct,tw⟩ := L.actual_pair off no low
  have cj : j ∈ L.core i := by simp [pair]
  have cl : l ∈ L.core i := by simp [pair]
  have wt : L.wt i (L.core i) = L.A i j+L.A i l := by rw [Layout.wt,pair,sum_pair ne]
  have emp : L.tails i C.e = ∅ := by
    by_contra! h
    have pay := C.priced_medium off ij narrow (by omega) low h
    have price := L.deficit C.capE bad
    rw [pair,sum_pair ne,L.bill_base C.capE (L.min_core cj) (no j cj),
      L.bill_base C.capE (L.min_core cl) (no l cl),
      if_neg (show ¬L.A i j < L.d by omega),if_neg (show ¬L.A i l < L.d by omega),
      ← add_mul,← wt] at price
    exact (not_le.mpr price) pay
  have clean : L.keep i C.e = L.core i :=
    Subset.antisymm (sdiff_eq_empty_iff_subset.mp emp) (L.core_sub C.capE i)
  rw [← clean] at low wt cj
  have ship : Ships (L.A i) (L.keep i C.e) (L.A i j) (L.A i l) 0 :=
    Ships.cut {j} (singleton_subset_iff.mpr cj) (sum_singleton _ _) wt
  exact C.exclude low narrow rate ct tw wt.symm ship
end Cut

lemma Layout.absurd (L : Layout ι) : False := by
  obtain ⟨B,h⟩ := L.narrow
  obtain ⟨C,rate⟩ := B.second h
  exact C.finishes h rate

end TightLoad


theorem OMA.solution : OMA.R_mo_249345_c2_R1_H3_R1.H4 := by
  intro m k b A R C _S hk hc hm hb _merge _del pr move _swap _hp _multi _num
    f p ma order _least total large base _singleton
  by_contra! ho
  have pair (i : Fin (m+1)) (bi : b ≠ i) (j l) (ne : j ≠ l) :
      A i j + A i l < 6*k := by
    have := pr i bi j l ne
    have := hc j
    have := hc l
    omega
  let L : TightLoad.Layout (Fin (m+1)) :=
    ⟨k,A,b,f,hk,hc,hm,hb,ma,order,total,large,base,pair,move,ho⟩
  exact L.absurd
