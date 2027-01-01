import OMAStatements.S_oeis_a364663_c2

-- Reduction of oeis-a364663-c2. Credit: @knewberg
-- Source: https://oeis.org/A364663
-- Table and short_drop arguments adapted from the prior R2 by @neurofoo,
-- building on @vavo and @sunidhiashtekar.
-- https://github.com/lefttosolve2/open-math-agents/pull/405763

/-!
The first condition only asks for a quadratic lower bound on first
occurrences. The second concerns the weighted fraction of short record
spacings. For any fixed d>0, weight a step from k to k+1 by the increase
in the cube. Count the weight if three times the spacing is less than
1-d times that increase. We can tolerate an asymptotic fraction one
half as d tends to zero. The condition allows all records to miss a
fixed absolute error bound.
-/

namespace OMA.R_oeis_a364663_c2_R3
open OMA.S_oeis_a364663_c2 Filter Topology

def H1 : Prop := ∀ i : ℕ, 16 ≤ a i → a i * a i ≤ i

def H2 : Prop := ∀ r : ℕ → ℕ, (∀ h : ℕ, a (r h)=h ∧ ∀ i < r h, a i < h) →
  ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ,
  2 * (∑ k ∈ Finset.range h,
    if 3*((r (k+1):ℝ)-r k) < (1-d)*((3*k^2+3*k+1:ℕ):ℝ)
    then ((3*k^2+3*k+1:ℕ):ℝ) else 0) ≤ (1+d)*(h:ℝ)^3 + C

lemma table_length (n : ℕ) : (table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, extend, ih]

lemma read_table (i n : ℕ) (h : i ≤ n) : (table n).getD i 0 = a i := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ n ih =>
    rcases h.eq_or_lt with rfl | hlt
    · rfl
    · rw [table, extend, List.getD_append _ _ _ _ (by simp [table_length]; omega)]
      exact ih (by omega)

lemma read_last (n : ℕ) : a (n+1) = (table n).getD (Nat.dist n (a n * a (n-1))) 0 + 1 := by
  change (extend (table n)).getD (n+1) 0 = _
  unfold extend
  rw [List.getD_append_right _ _ _ _ (by simp [table_length])]
  simp only [table_length, Nat.add_sub_cancel, Nat.sub_self, read_table n n le_rfl,
    read_table (n-1) n (Nat.sub_le n 1)]
  rfl

lemma step (n : ℕ) (h : Nat.dist n (a n * a (n-1)) ≤ n) : a (n+1) = a (Nat.dist n (a n * a (n-1))) + 1 := by
  rw [read_last, read_table _ _ h]

lemma range_iff (n : ℕ) : Nat.dist n (a n * a (n-1)) ≤ n ↔ a n * a (n-1) ≤ 2*n := by
  unfold Nat.dist
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma start_range : ∀ i ∈ List.range 257,
    Nat.dist i (a i * a (i-1)) ≤ i ∧ (a i - 7)^3 ≤ 3*i ∧ 3*i ≤ (a i + 8)^3 := by
  decide +kernel

lemma short_drop (u v δ : ℝ) (hv : 0 ≤ v) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hbig : 100/δ ≤ u) (h : u^3 ≤ v^3 + 3*((u+7)^2+1)) :
    u ≤ v + (1+δ) := by
  have hdu : 100 ≤ u*δ := (div_le_iff₀ hd).mp hbig
  have hu : 0 ≤ u := (by positivity : (0:ℝ) ≤ 100/δ).trans hbig
  have hu' : 100 ≤ u := hdu.trans (by simpa using mul_le_mul_of_nonneg_left hd' hu)
  by_contra! bad
  have hv' : v^3 < (u-(1+δ))^3 := by
    exact pow_lt_pow_left₀ (by linarith) hv (by decide)
  have hq : 3*u^2-6*u ≤ u^2+u*(u-(1+δ))+(u-(1+δ))^2 := by
    nlinarith only [sq_nonneg (1+δ), mul_le_mul_of_nonneg_left hd' hu]
  have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1+δ)
  have hp : 3*((u+7)^2+1) ≤ (1+δ)*(3*u^2-6*u) := by
    nlinarith only [hu', mul_le_mul_of_nonneg_right hdu hu, mul_le_mul_of_nonneg_left hd' hu]
  have diff : (1+δ)*(u^2+u*(u-(1+δ))+(u-(1+δ))^2) =
      u^3 - (u-(1+δ))^3 := by ring
  linarith only [h,hv',hp,hm,diff]

theorem positive (i : ℕ) (hi : 1 ≤ i) : 1 ≤ a i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [read_last]
  omega
/-- If all the labels so far are bounded, there is a corresponding lower
bound on the current label. This also covers a default read at an index
outside the list, with no assumption of validity or of H1. -/
lemma bounded_depth (i m : ℕ) (small : ∀ k < i, a k ≤ m) :
    i ≤ a i * (m*m+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ n =>
      by_cases lt : n < m*m
      · have h := Nat.mul_le_mul_right (m*m+1) (positive (n+1) (by omega))
        omega
      have lo := Nat.mul_le_mul (small n (by omega)) (small (n-1) (by omega))
      let p := Nat.dist n (a n*a (n-1))
      have eq : p + a n*a (n-1) = n := by
        unfold p
        rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.sub_add_cancel (by omega)]
      have prev := ih p (by omega) (fun k h => small k (by omega))
      rw [step n (show p ≤ n by omega)]
      change n+1 ≤ (a p+1)*(m*m+1)
      rw [Nat.add_mul,one_mul]
      omega

theorem all_hits (m : ℕ) : ∃ q ≤ m*(m*m+1)+1, a q=m+1 ∧ ∀ i < q, a i < m+1 := by
  classical
  let n := m*(m*m+1)+1
  have some : ∃ i, i ≤ n ∧ m < a i := by
    by_contra! h
    have := bounded_depth n m (fun k hk => h k hk.le)
    have := Nat.mul_le_mul_right (m*m+1) (h n le_rfl)
    unfold n at *
    omega
  let q := Nat.find some
  obtain ⟨qn,mq⟩ := (show q ≤ n ∧ m < a q from Nat.find_spec some)
  have prev : ∀ i < q, a i < m+1 := by
    intro i hi
    by_contra! ge
    exact Nat.find_min some hi ⟨by omega,ge⟩
  refine ⟨q,qn,?_,prev⟩
  have pos : q ≠ 0 := by
    intro h
    rw [h] at mq
    change m < 0 at mq
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
  let p := Nat.dist j (a j * a (j-1))
  by_cases h : p ≤ j
  · have hq : a q = a p + 1 := by rw [hj]; exact step j h
    have := prev p (by omega)
    omega
  · have hq : a q = 1 := by
      rw [hj, read_last]
      have hp : (table j).length ≤ p := by rw [table_length];omega
      change (table j).getD p 0 + 1 = 1
      simp [List.getD, List.getElem?_eq_none hp]
    omega


theorem records : ∃ f : ℕ → ℕ, ∀ k, a (f k)=k ∧ ∀ i < f k, a i < k := by
  have one (k : ℕ) : ∃ j, a j=k ∧ ∀ i < j, a i < k := by
    cases k with
    | zero => exact ⟨0,rfl,by simp⟩
    | succ k =>
      obtain ⟨q,_,h⟩ := all_hits k
      exact ⟨q,h⟩
  exact Classical.axiomOfChoice one

lemma sound (s : H1) (n : ℕ) : Nat.dist n (a n*a (n-1)) ≤ n := by
  by_cases low : n<257
  · exact (start_range n (List.mem_range.mpr low)).1
  have area (i : ℕ) (r : i ≤ n) : a i * a i ≤ n := by
    by_cases b : 16 ≤ a i
    · exact (s _ b).trans r
    exact (Nat.mul_le_mul (by omega : a i ≤ 16) (by omega : a i ≤ 16)).trans (by omega)
  rw [range_iff]
  rcases le_total (a n) (a (n-1)) with p|p
  · exact (Nat.mul_le_mul_right _ p).trans ((area (n-1) (by omega)).trans (by omega))
  exact (Nat.mul_le_mul_left _ p).trans ((area n le_rfl).trans (by omega))

lemma absorb {δ : ℝ} (hd : 0 < δ) {x T : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ T) :
    T*x^2 ≤ δ*x^3 + T*(T/δ)^2 := by
  by_cases r : x ≤ T/δ
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx r 2) ht).trans
      (le_add_of_nonneg_left (by positivity))
  have f := (div_lt_iff₀ hd).mp (lt_of_not_ge r)
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right f.le (sq_nonneg x)] :
    T*x^2 ≤ δ*x^3) (le_add_of_nonneg_right (by positivity))

lemma ratio {x t δ ε : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hd : 0 < δ)
    (ld : δ ≤ 1/4) (ed : 8*δ ≤ ε)
    (low : (1-δ)*t < (1+δ)*x+δ*t)
    (high : (1-δ)*x < t+δ*t) : dist (x/t) 1 < ε := by
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, lt_div_iff₀ ht,
    sub_lt_iff_lt_add, div_lt_iff₀ ht]
  have e := mul_le_mul_of_nonneg_right ed ht.le
  have gt := mul_pos hd ht
  rcases le_total x t with s|s
  · constructor <;> nlinarith only [s,e,gt,mul_le_mul_of_nonneg_left s hd.le,low]
  have twice : x ≤ 2*t := by
    nlinarith only [high,ht,mul_le_mul_of_nonneg_right ld hx,
      mul_le_mul_of_nonneg_right ld ht.le]
  constructor <;> nlinarith only [s,e,gt,mul_le_mul_of_nonneg_left twice hd.le,high]


set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364663_c2.main := by
  intro part count
  classical
  obtain ⟨first,first_hit⟩ := records
  let Lag (i : ℕ) := a (i-1)*a (i-2)
  let cost (k : ℕ) := 3*k^2 + 3*k + 1
  let Heavy (d : ℝ) (k : ℕ) := 3*((first (k+1):ℝ)-first k) < (1-d)*(cost k:ℝ)
  let mass (d : ℝ) (h : ℕ) : ℝ :=
    ∑ k ∈ Finset.range h, if Heavy d k then (cost k:ℝ) else 0
  have ms (d : ℝ) (k : ℕ) : mass d (k+1) = mass d k + if Heavy d k then (cost k:ℝ) else 0 := by
    unfold mass
    rw [Finset.sum_range_succ]
  let Thin : Prop := ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∃ C : ℝ, 0≤C ∧ ∀ h : ℕ, 2*mass d h ≤ (1+d)*(h:ℝ)^3+C
  have thin : Thin := count first first_hit
  let Upper (q : ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, q * (a i : ℝ)^3 ≤ 3*i+C
  let radius (q C : ℝ) (i : ℕ) := (q^2*(3*i+C))^((1:ℝ)/3)
  let toll (B K : ℝ) := 42+6*B*K+3*K^2
  have first_zero : first 0=0 := by
    by_contra! h
    have := (first_hit 0).2 0 (by omega)
    omega
  have before {h i : ℕ} (high : h ≤ a i) : first h ≤ i := by
    by_contra! lt
    exact (first_hit h).2 i lt |>.not_ge high
  have first_mono : StrictMono first := by
    intro x y xy
    have hx := first_hit x
    have hy := first_hit y
    rcases lt_trichotomy (first x) (first y) with lt|eq|gt
    · exact lt
    · have h := hx.1
      rw [eq,hy.1] at h
      omega
    · have := hx.2 _ gt
      have := hy.1
      omega

  have regular {k : ℕ} (_size : 100 ≤ k) (big : k*k ≤ first k) :
      first k + Lag (first (k+1)) + 1 ≤ first (k+1) := by
    have lt : first k < first (k+1) := first_mono (Nat.lt_succ_self k)
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (show first (k+1) ≠ 0 by omega)
    have ht := first_hit (k+1)
    rw [e] at ht lt ⊢
    have x := ht.2 n (by omega)
    have y := ht.2 (n-1) (by omega)
    have prod : a n * a (n-1) ≤ n :=
      (Nat.mul_le_mul (by omega : a n ≤ k) (by omega : a (n-1) ≤ k)).trans (by omega)
    have par := step n ((range_iff n).2 (by omega))
    rw [Nat.dist_eq_sub_of_le_right prod,ht.1] at par
    have b := before (show k ≤ a (n - a n * a (n-1)) by omega)
    change first k + a n * a (n-1) + 1 ≤ n+1
    omega

  have coarse (d : ℝ) (_hd : d≤1) (h : ℕ) :
      (1-d)*((h:ℝ)^3 - mass d h) ≤ 3*(first h:ℝ) := by
    induction h with
    | zero => simp [mass,first_zero]
    | succ k ih =>
      have mono : (first k:ℝ) ≤ first (k+1) := by
        exact_mod_cast first_mono.monotone (Nat.le_succ k)
      rw [ms,Nat.cast_add,Nat.cast_one]
      split
      · unfold cost
        push_cast
        nlinarith only [mono,ih]
      · rename_i l
        unfold Heavy cost at l
        push_cast at l
        nlinarith only [ih,le_of_not_gt l]

  have initial (p : Thin) : Upper (1/4) := by
    obtain ⟨C,c,u⟩ := p (1/4) (by norm_num) (by norm_num)
    refine ⟨C,c,fun i => ?_⟩
    have r : (first (a i):ℝ) ≤ i := by exact_mod_cast before (le_refl (a i))
    have x := coarse (1/4) (by norm_num) (a i)
    linarith only [r,x,u (a i),c,show 0 ≤ (a i:ℝ)^3 by positivity]
  have nonneg {q C : ℝ} (hc : 0 ≤ C) (i : ℕ) : 0 ≤ radius q C i := by
    unfold radius
    positivity

  have cubed {q C : ℝ} (hc : 0 ≤ C) (i : ℕ) : radius q C i ^ 3 = q^2*(3*i+C) := by
    unfold radius
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num

  have small {x y : ℝ} (hx : 0 ≤ x) (le : x^3 ≤ y^3) : x ≤ y := by
    by_contra! ne
    by_cases b : 0 ≤ y
    · exact (pow_lt_pow_left₀ ne b (by decide : 3 ≠ 0)).not_ge le
    have neg : y^3 < 0 := by nlinarith only [show 0 < (-y)^3 from pow_pos (by linarith) _]
    exact (not_lt_of_ge ((by positivity : 0 ≤ x^3).trans le)) neg

  have dominates {q C : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ C)
      (u : ∀ i : ℕ, q * (a i : ℝ)^3 ≤ 3*i+C) {j i : ℕ} (r : j ≤ i) :
      q*(a j:ℝ) ≤ radius q C i := by
    apply small (by positivity)
    rw [cubed hc]
    have g : q * (a j : ℝ)^3 ≤ 3*i+C := (u j).trans (by gcongr)
    nlinarith only [mul_le_mul_of_nonneg_left g (sq_nonneg q)]

  have step_radius {q C : ℝ} (part : H1) (hq : 0 ≤ q) (lq : q ≤ 1) (hc : 0 ≤ C)
      (u : ∀ i : ℕ, q * (a i : ℝ)^3 ≤ 3*i+C) (n : ℕ) :
      ∃ j ≤ n, a (n+1) = a j+1 ∧ radius q C (n+1)^3 ≤
        radius q C j ^ 3 + 3 * ((radius q C (n+1) + 7)^2 + 1) := by
    let j := Nat.dist n (a n * a (n-1))
    have hj : j ≤ n := sound part n
    refine ⟨j,hj,step n hj,?_⟩
    have v := dominates hq hc u (show n ≤ n+1 by omega)
    have w := dominates hq hc u (show n-1 ≤ n+1 by omega)
    have hp := mul_le_mul v w (by positivity) (nonneg hc _)
    have h : (n:ℝ) ≤ (j:ℝ)+(a n:ℝ)*a (n-1) := by
      exact_mod_cast (show n ≤ j + a n * a (n-1) by unfold j Nat.dist;omega)
    rw [cubed hc,cubed hc,Nat.cast_add,Nat.cast_one]
    nlinarith only [hp,mul_le_mul_of_nonneg_left h (sq_nonneg q),
      mul_self_le_mul_self hq lq,nonneg (q:=q) hc (n+1)]

  have walk {q C δ : ℝ} (part : H1) (hq : 0 ≤ q) (lq : q ≤ 1) (hc : 0 ≤ C)
      (u : ∀ i : ℕ, q * (a i : ℝ)^3 ≤ 3*i+C) (hd : 0 < δ) (ld : δ ≤ 1)
      (n : ℕ) : radius q C n ≤ (1+δ)*(a n : ℝ)+100/δ+radius q C 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact le_add_of_nonneg_left (by positivity)
      | succ n =>
        by_cases b : radius q C (n+1) ≤ 100/δ
        · exact b.trans ((le_add_of_nonneg_left (by positivity)).trans
            (le_add_of_nonneg_right (nonneg hc _)))
        obtain ⟨j,r,e,z⟩ := step_radius part hq lq hc u n
        have y := short_drop _ _ _ (nonneg hc j) hd ld (by linarith) z
        rw [e,Nat.cast_add,Nat.cast_one]
        linarith only [ih j (by omega),y]

  have close {q C : ℝ} (hq : 0 ≤ q) (lq : q ≤ 1) (hc : 0 ≤ C)
      {n i : ℕ} (near : n ≤ i+2) : radius q C n ≤ radius q C i + 2 := by
    apply small (nonneg hc n)
    have p : (n:ℝ) ≤ (i:ℝ)+2 := by exact_mod_cast near
    have z := mul_le_mul_of_nonneg_left p (sq_nonneg q)
    nlinarith only [z, cubed (q:=q) hc n, cubed (q:=q) hc i, nonneg (q:=q) hc i,
      sq_nonneg (radius q C i),mul_self_le_mul_self hq lq]

  have neighbours {q δ : ℝ} (part : H1) (hq : 0 ≤ q) (lq : q ≤ 1) (up : Upper q)
      (hd : 0 < δ) (ld : δ ≤ 1) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n i : ℕ, n ≤ i+2 → q*(a n:ℝ) ≤ (1+δ)*(a i:ℝ)+K := by
    obtain ⟨C,hc,u⟩ := up
    refine ⟨100/δ+radius q C 0+2,by have := nonneg (q:=q) hc 0;positivity,?_⟩
    intro n i r
    linarith only [dominates hq hc u (le_refl n), close hq lq hc r, walk part hq lq hc u hd ld i]

  have prices {q B K : ℝ} {x y k v : ℝ} (hq : 0 ≤ q) (_lq : q ≤ 1) (hb : 1 ≤ B)
      (hk : 0 ≤ K) (sz : 0 ≤ k) (hx : 0 ≤ x) (_hy : 0 ≤ y)
      (xr : x ≤ k) (yr : y ≤ k) (xi : q*(k+1) ≤ B*x+K)
      (yi : q*(k+1) ≤ B*y+K) (advance : x*y+1 ≤ v) :
      q^2*(3*k^2+3*k+1) ≤ 3*B^2*v + toll B K * (k+1) := by
    have b : 0 ≤ B := by linarith
    have d : (q*(k+1))*(q*(k+1)) ≤ (B*x+K)*(B*y+K) :=
      mul_le_mul xi yi (by positivity) (by positivity)
    have a := mul_le_mul_of_nonneg_left advance (sq_nonneg B)
    have e := mul_le_mul_of_nonneg_left (add_le_add xr yr) (by positivity : 0 ≤ B*K)
    unfold toll
    nlinarith only [d,a,e,sz, sq_nonneg B, mul_self_le_mul_self hq _lq,
      show 0 ≤ q^2*k by positivity,show 0 ≤ B*K by positivity,
      show 0 ≤ K^2*k by positivity]

  have common {q δ B K : ℝ} (part : H1) (hd : 0 < δ) (hq : 0 ≤ q) (lq : q ≤ 1)
      (hb : 1 ≤ B) (hk : 0 ≤ K)
      (near : ∀ n i : ℕ, n ≤ i+2 → q*(a n:ℝ) ≤ B*(a i:ℝ)+K)
      (k : ℕ) (size : 100 ≤ k) :
      (1-δ)*(cost k : ℝ) ≤ 3*B^2*((first (k+1):ℝ) - first k) + toll B K * ((k:ℝ)+1)
        + (1-q^2)*(mass δ (k+1)-mass δ k) := by
    have upper := part (first k) (by rw [(first_hit _).1]; omega)
    rw [(first_hit _).1] at upper
    have adv := regular size upper
    have realAdv : (Lag (first (k+1)) : ℝ)+1 ≤ (first (k+1):ℝ) - first k := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show Lag (first (k+1))+1+first k ≤ first (k+1) by omega)
    have b : 0 ≤ B := by linarith
    rw [ms]
    by_cases no : ¬ Heavy δ k
    · rw [if_neg no,add_zero,sub_self,mul_zero,add_zero]
      have b2 : 1 ≤ B^2 := by nlinarith
      have z := le_mul_of_one_le_left ((by positivity : 0 ≤ (Lag (first (k+1)):ℝ)+1).trans realAdv) b2
      have g : 0 ≤ toll B K * ((k:ℝ)+1) := by unfold toll;positivity
      unfold Heavy at no
      nlinarith only [z,le_of_not_gt no,g]
    rw [if_pos (not_not.mp no),add_sub_cancel_left]
    have high := first_hit (k+1)
    have pos := first_mono (Nat.lt_succ_self k)
    have j : 0 < first (k+1) := lt_of_le_of_lt (Nat.zero_le _) pos
    have smaller (i : ℕ) (ii : i < first (k+1)) : (a i:ℝ) ≤ k := by
      exact_mod_cast Nat.le_of_lt_succ (high.2 i ii)
    have x := near (first (k+1)) (first (k+1)-1) (by omega)
    have y := near (first (k+1)) (first (k+1)-2) (by omega)
    rw [high.1,Nat.cast_add,Nat.cast_one] at x y
    unfold Lag at realAdv
    rw [Nat.cast_mul] at realAdv
    have r := prices hq lq hb hk (Nat.cast_nonneg k) (by positivity) (by positivity)
      (smaller (first (k+1)-1) (by omega)) (smaller (first (k+1)-2) (by omega)) x y realAdv
    have ok : 0 ≤ δ*(cost k:ℝ) := by positivity
    unfold cost at ok ⊢
    push_cast at ok ⊢
    linarith only [r,ok]

  have mass_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ mass δ k := by
    induction k with
    | zero => simp [mass]
    | succ k ih => rw [ms];split <;> positivity

  have total {q δ B K : ℝ} (part : H1) (hd : 0 < δ) (_ld : δ ≤ 1) (hq : 0 ≤ q) (lq : q ≤ 1)
      (hb : 1 ≤ B) (hk : 0 ≤ K)
      (near : ∀ n i : ℕ, n ≤ i+2 → q*(a n:ℝ) ≤ B*(a i:ℝ)+K) (k : ℕ) :
      (1-δ)*(k:ℝ)^3 ≤ 3*B^2*first k + toll B K * (k:ℝ)^2 + 100^3 + (1-q^2)*mass δ k := by
    have b : 0 ≤ B := by linarith
    have t : 0 ≤ toll B K := by unfold toll;positivity
    have e : 0 ≤ 1-q^2 := by nlinarith
    induction k with
    | zero => simp [mass,first_zero]
    | succ k ih =>
      by_cases low : k < 100
      · have r : ((k+1:ℕ):ℝ)^3 ≤ 100^3 := by exact_mod_cast Nat.pow_le_pow_left low 3
        have w := mass_nonneg δ (k+1)
        linarith only [r,show 0 ≤ 3*B^2*(first (k+1):ℝ) by positivity,
          show 0 ≤ toll B K * ((k+1:ℕ):ℝ)^2 by positivity,
          show 0 ≤ (1-q^2)*mass δ (k+1) by positivity,show 0 ≤ δ*((k+1:ℕ):ℝ)^3 by positivity]
      have z := common part hd hq lq hb hk near k (by omega)
      have bill : (cost k:ℝ) = 3*(k:ℝ)^2 + 3*k + 1 := by unfold cost;push_cast;rfl
      rw [bill] at z
      rw [Nat.cast_add,Nat.cast_one]
      nlinarith only [z,ih, show 0 ≤ toll B K * k by positivity]

  have iterate {q δ : ℝ} (part : H1) (p : Thin) (hq : 0 ≤ q) (lq : q ≤ 1) (up : Upper q)
      (hd : 0 < δ) (ld : δ ≤ 1) :
      ∃ T C : ℝ, 0 ≤ T ∧ 0 ≤ C ∧ ∀ i : ℕ,
        ((1+q^2)/2 - 2*δ) * (a i:ℝ)^3 ≤ 3*(1+δ)^2*i + T*(a i:ℝ)^2 + C := by
    obtain ⟨K,hk,near⟩ := neighbours part hq lq up hd ld
    obtain ⟨L,hl,b⟩ := p δ hd ld
    refine ⟨toll (1+δ) K,L+100^3,by unfold toll;positivity,by positivity,fun i => ?_⟩
    have z := total part hd ld hq lq (show 1 ≤ 1+δ by linarith) hk near (a i)
    have r : (first (a i):ℝ) ≤ i := by exact_mod_cast before (le_refl (a i))
    nlinarith only [z,hl,mul_le_mul_of_nonneg_left (b (a i)) (by nlinarith : 0 ≤ 1-q^2),
      mul_le_mul_of_nonneg_left r (sq_nonneg (1+δ)),show 0 ≤ δ*(a i:ℝ)^3 by positivity,
      show 0 ≤ q^2*δ*(a i:ℝ)^3 by positivity,show 0 ≤ q^2*L by positivity]
  have improve {q : ℝ} (part : H1) (thin : Thin) (hq : 0 ≤ q) (lq : q < 1) (up : Upper q) :
      Upper (q+(1-q)^2/4) := by
    let δ := (1-q)^2/24
    let p := q+(1-q)^2/4
    have hd : 0 < δ := by
      unfold δ
      have : 0 < 1-q := by linarith
      positivity
    have ld : δ ≤ 1 := by unfold δ;nlinarith
    have hp : 0 ≤ p := by unfold p;positivity
    have lp : p ≤ 1 := by unfold p;nlinarith
    have room : p*(1+δ)^2 + δ ≤ (1+q^2)/2 - 2*δ := by
      have b : (1+δ)^2 ≤ 1+3*δ := by nlinarith
      have z : p+6*δ = (1+q^2)/2 := by unfold p δ;ring
      nlinarith only [z,mul_le_mul_of_nonneg_left b hp,mul_le_mul_of_nonneg_right lp hd.le]
    obtain ⟨T,R,ht,hr,b⟩ := iterate part thin hq lq.le up hd ld
    refine ⟨T*(T/δ)^2+R,by positivity,fun i => ?_⟩
    have h := mul_le_mul_of_nonneg_right room (by positivity : (0:ℝ) ≤ (a i:ℝ)^3)
    have d := absorb hd (Nat.cast_nonneg (α:=ℝ) (a i)) ht
    have y : 1 ≤ (1+δ)^2 := by nlinarith
    have e := le_mul_of_one_le_left (by positivity : 0 ≤ T*(T/δ)^2+R) y
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+δ)^2)
    change (1+δ)^2*(p*(a i:ℝ)^3) ≤ _
    nlinarith only [h,d,e,b i]

  have approach (part : H1) (thin : Thin) {r : ℝ} (hr : r < 1) :
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ Upper q ∧ r < q := by
    by_contra! no
    have next (q : ℝ) (hq : 0 ≤ q) (lq : q < 1) (u : Upper q) :
        q ≤ r := no q hq lq u
    have many (n : ℕ) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ Upper q ∧ (n:ℝ)*((1-r)^2/4) ≤ q := by
      induction n with
      | zero => exact ⟨1/4,by norm_num,by norm_num,initial thin,by norm_num⟩
      | succ n ih =>
        obtain ⟨q,b,c,d,f⟩ := ih
        have e := next q b c d
        have w := pow_le_pow_left₀ (by linarith : 0 ≤ 1-r) (by linarith : 1-r ≤ 1-q) 2
        refine ⟨q+(1-q)^2/4,by positivity,by nlinarith,improve part thin b c d,?_⟩
        rw [Nat.cast_add,Nat.cast_one]
        nlinarith only [f,w]
    have z : 0 < 1-r := by linarith
    obtain ⟨n,g⟩ := exists_nat_gt (1 / ((1-r)^2/4))
    obtain ⟨q,_,l,_,r₀⟩ := many n
    exact ((div_lt_iff₀ (by positivity : 0 < (1-r)^2/4)).mp g).not_ge (r₀.trans l.le)

  have between {q C t : ℝ} (hq : 0 ≤ q) (lq : q ≤ 1) (hc : 0 ≤ C)
      (i : ℕ) (ht : 0 ≤ t) (cube : t^3 = 3*i) :
      q*t ≤ radius q C i ∧ radius q C i ≤ t + C+1 := by
    have p := mul_le_mul_of_nonneg_right lq (by positivity : 0 ≤ q^2*t^3)
    have g := cubed (q:=q) hc i
    rw [← cube] at g
    constructor
    · apply small (by positivity)
      nlinarith only [p,g,show 0 ≤ q^2*C by positivity]
    apply small (nonneg hc _)
    have f : q^2 ≤ 1 := by nlinarith
    have x := mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ t^3+C)
    nlinarith only [x,g,hc,ht,sq_nonneg C,sq_nonneg t,show 0 ≤ C^3 by positivity,
      show 0 ≤ t*C by positivity,show 0 ≤ t*C^2 by positivity,show 0 ≤ C*t^2 by positivity]

  refine ⟨sound part,?_⟩
  let t (n : ℕ) := (3 * (n : ℝ)) ^ ((1 : ℝ)/3)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have cube (i : ℕ) : (t i)^3 = 3*(i:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (ε/8) (1/4)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have ld : δ ≤ 1/4 := min_le_right _ _
  have ed : 8*δ ≤ ε := by linarith [show δ ≤ ε/8 from min_le_left _ _]
  obtain ⟨q,hq,lq,⟨C,hc,u⟩,g⟩ := approach part thin (show 1-δ < 1 by linarith)
  have rn := nonneg (q:=q) hc 0
  filter_upwards [ht.eventually (eventually_gt_atTop ((100/δ+radius q C 0+C+1)/δ))] with i hi
  have hp : 0 < t i := lt_trans (by positivity) hi
  have hbig := (div_lt_iff₀ hd).mp hi
  have w := walk part hq lq.le hc u hd (by linarith) i
  have a0 := dominates hq hc u (le_refl i)
  have b := between hq lq.le hc i hp.le (cube i)
  apply ratio hp (Nat.cast_nonneg (a i)) hd ld ed
  · nlinarith only [w,b.1,hbig,hc,mul_lt_mul_of_pos_right g hp]
  nlinarith only [a0,b.2,hbig,rn,show 0 ≤ 100/δ by positivity,
    mul_le_mul_of_nonneg_right g.le (Nat.cast_nonneg (α:=ℝ) (a i))]

end OMA.R_oeis_a364663_c2_R3
