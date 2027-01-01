import OMAStatements.S_oeis_a400984_c2

-- Reduction oeis-a400984-c2.R2
-- Credit: @ilpoli

/-!
# An inverse tree count for near returns

A single new state at a prescribed time propagates to all fixed-depth
preimages. Two nonmultiples of three at depth four suffice at each fork.
This converts H2 into a bound for individual orbits, allowing cycles.
Apply the bound twice, first from a small input on the path to control
the endpoint, then from the original start to control the time. The
ordinary affine estimate and H1 now force a still smaller input.

Related work: Rozier and Terracol, arXiv:2502.00948, Section 6 and
Appendix B. Compare @MonMothma1ABY in PR 421860 for a different
three-step criterion, and @kumagi in Erdos1135.erdos_1135.R3.H1.R3
for inverse shell counts. The tree here has prescribed depth and
applies also to even roots coprime to three. For H1 see the smooth-number estimate by @fstyou in
proofs/oeis-a117339.R3.H2.R1.H1.lean, based on the RiemannMasullo
port of Baker. The two maps are related
by simulation only. No restriction to eight return lengths is needed.
-/

namespace OMA.R_oeis_a400984_c2_R2
open OMA.S_oeis_a400984_c2

private lemma twice (x : ℕ) : T (2*x) = x := by simp [T]

private lemma branch {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ y : ℕ, y % 3 ≠ 0 ∧ y < 16*x ∧ T^[4] y = x := by
  have inv (n : ℕ) (h : n % 3 = 2) (u : n % 9 ≠ 5) :
      ∃ z, z % 3 ≠ 0 ∧ z < 2*n ∧ T z = n := by
    refine ⟨(2*n-1)/3, by omega, by omega, ?_⟩
    unfold T
    split <;> omega
  by_cases a : x%3 = 2
  · by_cases b : x%9 = 5
    · obtain ⟨z,hz,lt,e⟩ := inv (2*(2*x)) (by omega) (by omega)
      exact ⟨2*z, by omega, by omega, by
        simp only [Function.iterate_succ_apply, twice, e, Function.iterate_zero_apply]⟩
    · obtain ⟨z,hz,lt,e⟩ := inv x a b
      exact ⟨2*(2*(2*z)), by omega, by omega, by
        simp only [Function.iterate_succ_apply, twice, e, Function.iterate_zero_apply]⟩
  · by_cases b : (2*x)%9 = 5
    · obtain ⟨z,hz,lt,e⟩ := inv (2*(2*(2*x))) (by omega) (by omega)
      exact ⟨z, hz, by omega, by
        simp only [Function.iterate_succ_apply, twice, e, Function.iterate_zero_apply]⟩
    · obtain ⟨z,hz,lt,e⟩ := inv (2*x) (by omega) b
      exact ⟨2*(2*z), by omega, by omega, by
        simp only [Function.iterate_succ_apply, twice, e, Function.iterate_zero_apply]⟩

/-- Power separation on every polynomial range. A polynomial relative lower bound
for the gap between powers of 2 and 3 would suffice. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ B : ℕ, ∀ b ≥ B, ∀ a e : ℕ, 0 < a+e → a+e ≤ b^d →
    ((a:ℤ)+1)*2^e < (2:ℤ)^b * |2^e-3^a|

/-- Count starting points coprime to 3 where the state at time b^d is new.
No condition on the value of a repeated state or on the eventual cycle. -/
def H2 : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ B : ℕ, ∀ b ≥ B,
    ((Finset.Icc 1 (2^(5*b+1))).filter fun y : ℕ ↦
      y%3 ≠ 0 ∧ ∀ i ∈ Finset.range (b^d), T^[i] y ≠ T^[b^d] y).card < 2^b

theorem ancestors (b x : ℕ) (hx : x % 3 ≠ 0) :
    ∃ S : Finset ℕ, S.card = 2^b ∧
      ∀ y ∈ S, y % 3 ≠ 0 ∧ y ≤ 2^(4*b)*x ∧ T^[4*b] y = x := by
  induction b generalizing x with
  | zero => exact ⟨{x}, by simp, by simpa using hx⟩
  | succ b ih =>
    obtain ⟨y,hy,lt,ey⟩ := branch hx
    have hu : (16*x)%3 ≠ 0 := by omega
    have eu : T^[4] (16*x) = x := by
      rw [show 16*x = 2*(2*(2*(2*x))) by omega]
      simp only [Function.iterate_succ_apply, twice, Function.iterate_zero_apply]
    obtain ⟨A,hA,pA⟩ := ih y hy
    obtain ⟨B,hB,pB⟩ := ih (16*x) hu
    have dis : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun z za zb ↦ lt.ne ?_
      exact (pA z za).2.2.symm.trans (pB z zb).2.2
    refine ⟨A ∪ B, by rw [Finset.card_union_of_disjoint dis, hA, hB, pow_succ]; omega, ?_⟩
    intro z hz
    have step {w : ℕ} (hw : w ≤ 16*x) (ew : T^[4] w = x)
        (p : z%3 ≠ 0 ∧ z ≤ 2^(4*b)*w ∧ T^[4*b] z = w) :
        z%3 ≠ 0 ∧ z ≤ 2^(4*(b+1))*x ∧ T^[4*(b+1)] z = x := by
      refine ⟨p.1, p.2.1.trans ?_, ?_⟩
      · rw [Nat.mul_succ, pow_add, mul_assoc]
        exact Nat.mul_le_mul_left _ hw
      · rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, p.2.2, ew]
    rcases Finset.mem_union.mp hz with za|zb
    · exact step lt.le ey (pA z za)
    · exact step le_rfl eu (pB z zb)

private lemma nonmultiple {b n : ℕ}
    (few : ((Finset.Icc 1 (2^(5*b+1))).filter fun y : ℕ ↦
      y%3 ≠ 0 ∧ ∀ i ∈ Finset.range n, T^[i] y ≠ T^[n] y).card < 2^b)
    {x : ℕ} (hx : x%3 ≠ 0) (size : x ≤ 2^(b+1)) :
    ∃ i < n, T^[i] x = T^[n] x := by
  obtain ⟨S,card,tree⟩ := ancestors b x hx
  by_contra! h
  apply (not_lt_of_ge ((show 2^b ≤ S.card by omega).trans (Finset.card_le_card ?_))) few
  intro y hy
  obtain ⟨unit,le,eq⟩ := tree y hy
  have bound : y ≤ 2^(5*b+1) := by
    refine le.trans ((Nat.mul_le_mul_left _ size).trans ?_)
    rw [← pow_add, show 4*b+(b+1) = 5*b+1 by omega]
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,bound⟩,unit,?_⟩
  intro i hi he
  apply h i (Finset.mem_range.mp hi)
  rw [← eq, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    add_comm i, add_comm n, Function.iterate_add_apply, Function.iterate_add_apply, he]

theorem uniform_repeat {b n : ℕ}
    (few : ((Finset.Icc 1 (2^(5*b+1))).filter fun y : ℕ ↦
      y%3 ≠ 0 ∧ ∀ i ∈ Finset.range n, T^[i] y ≠ T^[n] y).card < 2^b)
    {u x : ℕ} (hu : u ≤ b) (size : x ≤ 2^u) :
    ∃ i j : ℕ, i < j ∧ j ≤ n+u+1 ∧ T^[i] x = T^[j] x := by
  induction u generalizing x
  all_goals
    by_cases zero : x = 0
    · subst x
      exact ⟨0,1,by omega,by omega,rfl⟩
    by_cases odd : x%2 = 1
    · have hT : 2*T x = 3*x+1 := by unfold T; split <;> omega
      have unit : T x % 3 ≠ 0 := by omega
      have hx := size.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
      obtain ⟨i,hi,eq⟩ := nonmultiple few unit (by rw [pow_succ]; omega)
      exact ⟨i+1,n+1,by omega,by omega,by simpa only [Function.iterate_succ_apply] using eq⟩
    first
    | simp only [pow_zero] at size; omega
    | rename_i u ih
      have hT : 2*T x = x := by unfold T; split <;> omega
      rw [pow_succ] at size
      obtain ⟨i,j,hi,hj,eq⟩ := ih (x := T x) (by omega) (by omega)
      exact ⟨i+1,j+1,by omega,by omega,by simpa only [Function.iterate_succ_apply] using eq⟩

section Ordinary

variable (f : ℕ → ℕ) (hf : ∀ x, f x = if x%2 = 1 then 3*x+1 else x/2)
include hf

private lemma simulate (x j : ℕ) :
    ∃ t, j ≤ t ∧ t ≤ 2*j ∧ f^[t] x = T^[j] x := by
  induction j with
  | zero => exact ⟨0,le_rfl,le_rfl,rfl⟩
  | succ j ih =>
    obtain ⟨t,lo,hi,e⟩ := ih
    rw [Function.iterate_succ_apply']
    let z := T^[j] x
    by_cases h : z%2 = 1
    · refine ⟨t+2,by omega,by omega,?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      change f (f z) = T z
      simp [hf,T,h,show (3*z+1)%2 ≠ 1 by omega]
    · refine ⟨t+1,by omega,by omega,?_⟩
      rw [Function.iterate_succ_apply', e]
      change f z = T z
      simp [hf,T,show z%2 = 0 by omega]

private lemma first_bound {x z t i j : ℕ} (hit : f^[t] x = z)
    (firstHit : ∀ s < t, f^[s] x ≠ z) (lt : i < j) (eq : T^[i] x = T^[j] x) :
    t < 2*j := by
  obtain ⟨a,_,ha,ea⟩ := simulate f hf x i
  obtain ⟨c,lc,hc,ec⟩ := simulate f hf (T^[i] x) (j-i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le, ← eq, ← ea] at ec
  by_contra! h
  have ht : t = t-(c+a)+(c+a) := by omega
  apply firstHit (t-(c+a)+a) (by omega)
  calc
    _ = f^[t-(c+a)] (f^[a] x) := Function.iterate_add_apply _ _ _ _
    _ = f^[t-(c+a)] (f^[c] (f^[a] x)) := congrArg _ ec.symm
    _ = z := by rw [← Function.iterate_add_apply f c a, ← Function.iterate_add_apply, ← ht, hit]

private lemma height (x t : ℕ) : f^[t] x ≤ 2^(2*t)*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', hf, Nat.mul_succ, pow_add]
    have eq : 2^(2*t)*2^2*x = 4*(2^(2*t)*x) := by ring
    rw [eq]
    split <;> omega

private lemma small_input {b d x z t : ℕ} (hb : 8 ≤ b) (hd : 1 ≤ d)
    (few : ((Finset.Icc 1 (2^(5*b+1))).filter fun y : ℕ ↦
      y%3 ≠ 0 ∧ ∀ i ∈ Finset.range (b^d), T^[i] y ≠ T^[b^d] y).card < 2^b)
    (size : x ≤ 2^b) (hit : f^[t] x = z) (firstHit : ∀ s < t, f^[s] x ≠ z) :
    t ≤ b^(d+2) ∧ z+1 ≤ 2^(b^(d+2)) := by
  obtain ⟨i,j,lt,le,eq⟩ := uniform_repeat few le_rfl size
  have ht := first_bound f hf hit firstHit lt eq
  have lb : b ≤ b^d := by simpa using Nat.pow_le_pow_right (by omega : 0 < b) hd
  have big : 64*b^d ≤ b^(d+2) := by
    rw [pow_add, mul_comm 64]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have hz : z ≤ 2^(2*t+b) := by
    rw [← hit, pow_add]
    exact (height f hf x t).trans (Nat.mul_le_mul_left _ size)
  have more := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*t+b+1 ≤ b^(d+2) by omega)
  rw [pow_succ] at more
  have : 0 < 2^(2*t+b) := by positivity
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230532 (@ilpoli,
-- adapting PR 230482). Parameterized by the ordinary map here.
/-- Two affine bounds for a segment that stays at or above M.
The correction in the upper bound accumulates only at odd inputs. -/
theorem segment (s M L : ℕ) (hmin : ∀ i < L, M ≤ f^[i] s) :
    ∃ a e : ℕ, a + e = L ∧
      (3:ℤ)^a * s ≤ 2^e * (f^[L] s : ℤ) ∧
      2^e * (f^[L] s : ℤ) * (3*(M:ℤ)-a) ≤ 3*M * 3^a * (s:ℤ) := by
  induction L with
  | zero => exact ⟨0, 0, rfl, by simp, by simp; ring_nf; rfl⟩
  | succ L ih =>
    obtain ⟨a,e,hlen,lo,hi⟩ := ih (fun i h => hmin i (by omega))
    let z := f^[L] s
    change (3:ℤ)^a*s ≤ 2^e*(z:ℤ) at lo
    change (2:ℤ)^e*z*(3*M-a) ≤ 3*M*3^a*(s:ℤ) at hi
    have hz : (M:ℤ) ≤ z := by exact_mod_cast hmin L (by omega)
    rw [Function.iterate_succ_apply']
    change ∃ a e : ℕ, a+e=L+1 ∧ _ ≤ _ * (f z : ℤ) ∧ _ * (f z : ℤ) * _ ≤ _
    by_cases parity : z%2 = 0
    · have hstep : (2:ℤ) * (f z : ℤ) = z := by
        exact_mod_cast (show 2*f z = z by simp [hf,show z%2 ≠ 1 by omega]; omega)
      refine ⟨a,e+1,by omega,?_,?_⟩
      · rwa [pow_succ, mul_assoc, hstep]
      · rwa [pow_succ, mul_assoc ((2:ℤ)^e) 2, hstep]
    · have hstep : (f z : ℤ) = 3*z+1 := by simp [hf,show z%2 = 1 by omega]
      refine ⟨a+1,e,by omega,?_,?_⟩
      · rw [hstep, pow_succ]
        nlinarith [show 0 ≤ (2:ℤ)^e by positivity]
      · rw [hstep,pow_succ, Nat.cast_add, Nat.cast_one]
        have hr : (3*(z:ℤ)+1)*(3*M-(a+1)) ≤ 3*(z:ℤ)*(3*M-a) := by
          nlinarith [show (0:ℤ) ≤ a by positivity]
        have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℤ)^e by positivity)
        linarith only [show (2:ℤ)^e*(3*z+1)*(3*M-(a+1)) ≤
            3*((2:ℤ)^e*z*(3*M-a)) by linear_combination hh, hi]

/-- At a near-return the two powers must lie within an explicit interval. -/
theorem powers {s M L : ℕ} (hL : 0 < L)
    (hmin : ∀ i < L, M ≤ f^[i] s)
    (near : (f^[L] s : ℤ) = s-1 ∨ (f^[L] s : ℤ) = s+1)
    (hs : 0 < s) :
    ∃ a e : ℕ, a+e=L ∧
      (M:ℤ)*3^a ≤ (M+1)*(2:ℤ)^e ∧
      (2:ℤ)^e*(3*M-a-3) ≤ 3*M*(3:ℤ)^a := by
  obtain ⟨a,e,hlen,lo,hi⟩ := segment f hf s M L hmin
  have hM : (M:ℤ) ≤ s := by exact_mod_cast hmin 0 hL
  let p : ℤ := 3^a
  let q : ℤ := 2^e
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  change p * s ≤ q * _ at lo
  change q * _ * _ ≤ 3*M*p*(s:ℤ) at hi
  refine ⟨a,e,hlen,?_,?_⟩
  · change (M:ℤ)*p ≤ (M+1)*q
    by_cases h : p ≤ q
    · nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ M by positivity)]
    · have H := mul_le_mul_of_nonneg_right hM (show 0 ≤ p-q by omega)
      rcases near with he|he <;> rw [he] at lo <;> nlinarith
  · change q*(3*M-a-3) ≤ 3*M*p
    by_contra! h
    have hpos : (0:ℤ) < s := by exact_mod_cast hs
    have H := mul_lt_mul_of_pos_right h hpos
    have hz : 0 ≤ (3*(M:ℤ)-a) := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hq (show 3*(M:ℤ)-a-3 ≤ 0 by omega),
        mul_nonneg (show 0 ≤ 3*(M:ℤ) by positivity) hp]
    have haux := mul_le_mul_of_nonneg_left (show 3*(M:ℤ)-a ≤ 3*s by omega) hq
    rcases near with he|he <;> rw [he] at hi
    · nlinarith only [H,hi,haux]
    · nlinarith only [H,hi,haux,mul_nonneg hq hz]


private lemma gap {x t b : ℕ} (ht : 0 < t) (hx : 0 < x)
    (near : f^[t] x = x-1 ∨ f^[t] x = x+1)
    (high : ∀ i < t, 2^b ≤ f^[i] x) :
    ∃ a e : ℕ, a+e = t ∧ (2:ℤ)^b * |2^e-3^a| ≤ ((a:ℤ)+1)*2^e := by
  obtain ⟨a,e,len,lo,hi⟩ := powers f hf ht high (by omega) hx
  push_cast at lo hi
  refine ⟨a,e,len,?_⟩
  have pos : 0 ≤ (2:ℤ)^e := by positivity
  have nonneg : 0 ≤ (a:ℤ)*2^e := by positivity
  rcases le_total ((3:ℤ)^a) (2^e) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hi,pos,nonneg]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [lo,nonneg]

/-- Every positive ordinary start reaching either neighbour is covered.
The first ordinary hit may be to either side, regardless of the shortcut hit. -/
theorem ordinary_finite (sep : H1) (count : H2) :
    {k : ℕ | 0 < k ∧ ∃ t, f^[t] k = k-1 ∨ f^[t] k = k+1}.Finite := by
  classical
  obtain ⟨d,hd,C,few⟩ := count
  let D := 2*(d+2)
  obtain ⟨A,hgap⟩ := sep (D*(d+2))
  let B := max 8 (max C A)
  apply (Set.finite_Iic (2^(B^D) : ℕ)).subset
  rintro k ⟨hk,hex⟩
  let t := Nat.find hex
  have hit : f^[t] k = k-1 ∨ f^[t] k = k+1 := Nat.find_spec hex
  have firstHit (s : ℕ) (hs : s < t) : f^[s] k ≠ f^[t] k := by
    intro eq
    exact Nat.find_min hex hs (by rw [eq]; exact hit)
  have ht : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, Function.iterate_zero_apply] at hit
    omega
  have scales : ∃ b : ℕ, B ≤ b ∧ ∃ i < t, f^[i] k ≤ 2^(b+1) := by
    refine ⟨B+k,by omega,0,ht,?_⟩
    rw [Function.iterate_zero_apply]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let b := Nat.find scales
  obtain ⟨low,i,hi,size⟩ := Nat.find_spec scales
  change B ≤ b at low
  change f^[i] k ≤ 2^(b+1) at size
  have base : 8 ≤ b ∧ C ≤ b ∧ A ≤ b := by dsimp [B] at low; omega
  have sq : b+1 ≤ b^2 := by nlinarith [base.1]
  have subhit : f^[t-i] (f^[i] k) = f^[t] k := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]
  have subfirst : ∀ r < t-i, f^[r] (f^[i] k) ≠ f^[t] k := by
    intro r hr
    rw [← Function.iterate_add_apply]
    exact firstHit _ (by omega)
  have endpoint := (small_input f hf (b := b^2) (by omega) hd (few _ (by omega))
    (size.trans (Nat.pow_le_pow_right (by decide) sq)) subhit subfirst).2
  rw [← pow_mul] at endpoint
  have start : k ≤ 2^(b^D) := (show k ≤ f^[t] k + 1 by omega).trans endpoint
  suffices b = B by simpa only [this, Set.mem_Iic] using start
  by_contra ne
  have bd : b ≤ b^D := by
    have dpos : 1 ≤ D := by dsimp [D]; omega
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) dpos
  have time := (small_input f hf (b := b^D) (by omega) hd (few _ (by omega))
    start rfl firstHit).1
  rw [← pow_mul] at time
  have high (r : ℕ) (hr : r < t) : 2^b ≤ f^[r] k := by
    by_contra! h
    exact Nat.find_min scales (show b-1 < b by omega)
      ⟨by omega,r,hr,by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]; exact h.le⟩
  obtain ⟨a,e,len,upper⟩ := gap f hf ht hk hit high
  exact (not_lt_of_ge upper) (hgap b base.2.2 a e (by omega) (by omega))

end Ordinary

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400984_c2.main := by
  intro sep count
  let f (x : ℕ) := if x%2 = 1 then 3*x+1 else x/2
  apply (ordinary_finite f (fun _ ↦ rfl) sep count).subset
  rintro k ⟨hk,j,hit⟩
  obtain ⟨t,_,_,eq⟩ := simulate f (fun _ ↦ rfl) k j
  exact ⟨by omega,t,Or.inr (eq.trans hit)⟩

end OMA.R_oeis_a400984_c2_R2
