import OMAStatements.S_oeis_a298472

-- Reduction oeis-a298472.R3 of A298472: Numbers n such that n and n-1 are both nontrivial binomial coefficients.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a298472_R3

/-- Integral points on the two cubic curves for column three against triangular numbers.
Here x is one less than the row in column three. -/
def H1 : Prop := ∀ x z : ℕ, 139 ≤ x →
    (4*x^3 = 4*x + 3*z^2 + 21 ∨ 4*x^3 + 27 = 4*x + 3*z^2) →
    x = 259 ∨ x = 664 ∨ x = 19629 ∨ x = 425778

/-- Two square tests for the remaining triangular comparisons. -/
def H2 : Prop := ∀ n k : ℕ, 140 ≤ n → 4 ≤ k → 2*k ≤ n →
    (Nat.sqrt (8*n.choose k-7))^2 ≠ 8*n.choose k-7 ∧
    (Nat.sqrt (8*n.choose k+9))^2 ≠ 8*n.choose k+9

/-- Shifted cubes for column three against higher columns. -/
def H3 : Prop := ∀ n k z : ℕ, 22 ≤ n → 4 ≤ k → 2*k ≤ n → n ≤ z →
    z^3 + 6 ≠ 6*n.choose k + z ∧ z^3 ≠ 6*n.choose k + z + 6

/-- For two columns at least four, find a failed divisibility test involving at
most four factors in the indicated interval for the larger row. -/
def H4 : Prop := ∀ n k m l y : ℕ, 22 ≤ n → 4 ≤ l → l < k → 2*k ≤ n → n < m →
    (n.choose k = y + 1 ∨ y = n.choose k + 1) →
    l < 5*(m-n) → m < 10*(m-n)^2 + 21*(m-n) →
    (m-n ≤ l → n.choose (l-(m-n)) ∣ k.choose (l-(m-n)) * l.choose (m-n)) →
    (∀ t : ℕ, 1 ≤ t → n < (2^t+2)*(l+1) ∨ n*t < 2*l*(m-n+t)) →
    (m*(m-l+1))^l ≤ (l.factorial*y)^2 →
    4^l * (l.factorial*y)^2 ≤ ((2*m-l+1)^2)^l →
    ∃ i j : ℕ, i+j ≤ 4 ∧ ¬ m.descFactorial i * (m-l+j).descFactorial j ∣ l.descFactorial (i+j)*y

/-- Removing h=m−n terms from the longer row leaves a common factor. Multiply both
choose identities by the other column multiplier and use the unit difference. -/
lemma overlap {n k m l : ℕ} (hlk : l ≤ k) (hnm : n ≤ m)
    (hd : m - n ≤ l)
    (he : n.choose k = m.choose l + 1 ∨ m.choose l = n.choose k + 1) :
    n.choose (l - (m - n)) ∣ k.choose (l - (m - n)) * l.choose (m - n) := by
  let t := l - (m - n)
  have ht : t ≤ k := by omega
  have ha : n.choose t ∣ n.choose k * k.choose t := by
    rw [Nat.choose_mul ht]
    exact dvd_mul_right _ _
  have hb : n.choose t ∣ m.choose l * l.choose (m - n) := by
    rw [Nat.choose_mul hd, show m - (m - n) = n by omega]
    exact dvd_mul_left _ _
  have ha' := dvd_mul_of_dvd_left ha (l.choose (m - n))
  have hb' := dvd_mul_of_dvd_left hb (k.choose t)
  rw [mul_right_comm] at hb'
  rcases he with e | e
  · rw [e, add_mul, one_mul, add_mul] at ha'
    exact (Nat.dvd_add_right hb').mp ha'
  · rw [e, add_mul, one_mul, add_mul] at hb'
    exact (Nat.dvd_add_right ha').mp hb'

lemma double_choose {n k t : ℕ} (hn : 2*k ≤ n) (ht : t ≤ k) :
    2^t * k.choose t ≤ n.choose t := by
  have key : 2^t * k.descFactorial t ≤ n.descFactorial t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      calc
        _ = (2*(k-t)) * (2^t * k.descFactorial t) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) (ih (by omega))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      mul_left_comm] at key
  exact (Nat.mul_le_mul_left_iff (Nat.factorial_pos t)).mp key

/-- One term of the expansion of (1+4)^l suffices when h ≤ l/5. -/
lemma thin {l h : ℕ} (hl : 0 < l) (hlt : 5*h ≤ l) : l.choose h < 2^(l-h) := by
  have hi : 4^(l-h) * l.choose h ≤ 5^l := by
    have ha := Finset.single_le_sum (f := fun i : ℕ => 1^i * 4^(l-i) * l.choose i)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show h < l+1 by omega))
    have eq := add_pow (1:ℕ) 4 l
    simp only [Nat.cast_id, one_pow, one_mul] at ha eq
    exact ha.trans_eq eq.symm
  have hg : 5^l < (8:ℕ)^(l-h) := by
    apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
    rw [← pow_mul, mul_comm l, pow_mul, ← pow_mul 8, mul_comm (l-h)]
    exact lt_of_lt_of_le (pow_lt_pow_left₀ (show (5:ℕ)^5 < 8^4 by decide) (by decide) hl.ne')
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have := hi.trans_lt hg
  rw [show 8 = 4 * 2 by decide, mul_pow] at this
  exact (Nat.mul_lt_mul_left (by positivity)).mp this

lemma width {n k m l : ℕ} (hn : 2*k ≤ n) (hl : 2 ≤ l) (hlk : l ≤ k) (hnm : n ≤ m)
    (he : n.choose k = m.choose l + 1 ∨ m.choose l = n.choose k + 1) :
    l < 5*(m-n) := by
  by_contra! hc
  have hd := overlap hlk hnm (by omega) he
  have hk := Nat.choose_pos (show l-(m-n) ≤ k by omega)
  have hu := Nat.le_of_dvd (Nat.mul_pos hk (Nat.choose_pos (by omega))) hd
  have hb := (double_choose hn (show l-(m-n) ≤ k by omega)).trans hu
  rw [mul_comm _ (k.choose _)] at hb
  exact (not_lt_of_ge ((Nat.mul_le_mul_left_iff hk).mp hb)) (thin (by omega) hc)

lemma col_mono {n a b : ℕ} (hab : a ≤ b) (hb : 2*b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih =>
    apply (ih (by omega)).trans
    apply (Nat.mul_le_mul_right_iff (show 0 < b+1 by omega)).mp
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)

lemma erase {n m l : ℕ} (hn : n ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) :
    m*m.choose l ≤ m*n.choose l + (m-n)*l*m.choose l := by
  have hu : ∀ x, n ≤ x → x ≤ m → x.choose l ≤ n.choose l + (x-n)*(m-1).choose (l-1) := by
    intro x h
    induction x, h using Nat.le_induction with
    | base => simp
    | succ x h ih =>
      intro hx
      rw [Nat.choose_succ_left _ _ (by omega), Nat.succ_sub h, Nat.succ_mul]
      have := Nat.choose_le_choose (l-1) (show x ≤ m-1 by omega)
      have := ih (by omega)
      omega
  have hid : m * (m-1).choose (l-1) = l * m.choose l := by
    have h1 := Nat.choose_mul_succ_eq (m-1) l
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at h1
    have h2 := Nat.choose_succ_left (m-1) l (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at h2
    have h3 := Nat.sub_add_cancel hlm
    nlinarith [congrArg (· * m.choose l) h3, congrArg (· * m) h2]
  have := Nat.mul_le_mul_left m (hu m hn le_rfl)
  rwa [mul_add, mul_left_comm m (m-n), hid, ← mul_assoc (m-n)] at this

lemma row_bound {n k m l : ℕ} (hn : 2*k ≤ n) (hl : 2 ≤ l) (hlk : l < k) (hnm : n ≤ m)
    (he : n.choose k = m.choose l + 1 ∨ m.choose l = n.choose k + 1) :
    m < 10*(m-n)^2 + 21*(m-n) := by
  have hw := width hn hl hlk.le hnm he
  by_contra! ha
  have hb : 2*(m-n)*l ≤ m := by nlinarith [Nat.mul_le_mul_left (m-n) hw.le]
  have hc : 4*l + 3 ≤ n := by omega
  have hd := erase hnm (show 1 ≤ l by omega) (by omega)
  have hx : m.choose l ≤ 2*n.choose l := by
    apply (Nat.mul_le_mul_left_iff (show 0 < m by omega)).mp
    nlinarith [Nat.mul_le_mul_right (m.choose l) hb]
  have hz : 3*n.choose l ≤ n.choose k := by
    apply le_trans _ (col_mono (show l+1 ≤ k by omega) hn)
    apply (Nat.mul_le_mul_right_iff (show 0 < l+1 by omega)).mp
    rw [Nat.choose_succ_right_eq]
    nlinarith [Nat.mul_le_mul_left (n.choose l) (show 3*(l+1) ≤ n-l by omega)]
  have hp := col_mono (show 1 ≤ l by omega) (show 2*l ≤ n by omega)
  rw [Nat.choose_one_right] at hp
  omega

lemma strict_order {n k m l : ℕ} (hn : 2*k ≤ n) (hl : 2 ≤ l) (hlk : l ≤ k)
    (he : n.choose k = m.choose l + 1 ∨ m.choose l = n.choose k + 1) :
    n < m ∧ l < k := by
  have hnm : n ≤ m := by
    by_contra! hc
    have h0 := Nat.choose_le_choose l (show m ≤ n-1 by omega)
    have h1 := col_mono hlk hn
    have h2 := Nat.choose_succ_left (n-1) l (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h2
    have h3 := col_mono (show 1 ≤ l-1 by omega) (show 2*(l-1) ≤ n-1 by omega)
    rw [Nat.choose_one_right] at h3
    omega
  have h := width hn hl hlk hnm he
  refine ⟨by omega, ?_⟩
  by_contra! hkk
  obtain rfl : l = k := by omega
  have h0 := Nat.choose_le_choose l (show n+1 ≤ m by omega)
  have h2 := Nat.choose_succ_left n l (by omega)
  have h3 := col_mono (show 1 ≤ l-1 by omega) (show 2*(l-1) ≤ n by omega)
  rw [Nat.choose_one_right] at h3
  omega

lemma disc {m : ℕ} (hm : 1 ≤ m) : (2*m-1)^2 = 8*m.choose 2 + 1 := by
  have hc := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right] at hc
  have h1 : 2*m - 1 + 1 = 2*m := by omega
  have h2 : m - 1 + 1 = m := by omega
  nlinarith [congrArg (fun t : ℕ => t^2) h1, congrArg (· * m) h2]

/-- Pair the first and last factors, then move inwards. Their product increases
and their sum stays constant. Here a = m−l. -/
lemma centered (l : ℕ) : ∀ a : ℕ,
    ((a+l)*(a+1))^l ≤ ((a+l).descFactorial l)^2 ∧
    4^l * ((a+l).descFactorial l)^2 ≤ ((2*a+l+1)^2)^l := by
  induction l using Nat.twoStepInduction with
  | zero => intro a; simp
  | one =>
    intro a
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, tsub_zero, mul_one, pow_one]
    constructor <;> apply le_of_eq <;> ring
  | more l ih _ =>
    intro a
    let p := (a+(l+2))*(a+1)
    let z := (a+1+l).descFactorial l
    have id : (a+(l+2)).descFactorial (l+2) = p*z := by
      unfold p z
      rw [show a+(l+2) = (a+1+l)+1 by omega, Nat.succ_descFactorial_succ,
        Nat.descFactorial_succ, show a+1+l-l = a+1 by omega, mul_assoc]
    have hp : p ≤ (a+1+l)*(a+1+1) := by unfold p; nlinarith
    have hq : 4*p ≤ (2*a+(l+2)+1)^2 := by unfold p; nlinarith
    obtain ⟨hl,hu⟩ := ih (a+1)
    rw [show 2*(a+1)+l+1 = 2*a+(l+2)+1 by omega] at hu
    rw [id]
    constructor
    · change p^(l+2) ≤ (p*z)^2
      rw [pow_add, mul_pow p z, mul_comm (p^2)]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hp l).trans hl)
    · rw [pow_add, pow_add _ l, mul_pow, mul_comm (p^2), mul_mul_mul_comm, ← mul_pow]
      exact Nat.mul_le_mul hu (Nat.pow_le_pow_left hq 2)

/-- Remove i factors from the top and j from the bottom. The quotient
is the binomial coefficient formed from the remaining consecutive block. -/
lemma edges {m l i j : ℕ} (h : i+j ≤ l) (hl : l ≤ m) :
    m.descFactorial i * (m-l+j).descFactorial j ∣ l.descFactorial (i+j)*m.choose l := by
  let t := l-(i+j)
  let a := m-l+j
  refine ⟨(m-i).choose t, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos (m-l)))
  calc
    _ = m.choose l * (t.factorial * l.descFactorial (i+j)) * (m-l).factorial := by ac_rfl
    _ = m.factorial := by
      change m.choose l * ((l-(i+j)).factorial * _) * _ = _
      rw [Nat.factorial_mul_descFactorial h, Nat.choose_mul_factorial_mul_factorial hl]
    _ = ((m-i).choose t * t.factorial * a.factorial) * m.descFactorial i := by
      rw [show a = m-i-t by omega, Nat.choose_mul_factorial_mul_factorial (show t ≤ m-i by omega),
        Nat.factorial_mul_descFactorial (show i ≤ m by omega)]
    _ = _ := by
      have ha : (m-l).factorial * a.descFactorial j = a.factorial := by
        have := Nat.factorial_mul_descFactorial (show j ≤ a by omega)
        rwa [show a-j = m-l by omega] at this
      rw [← ha]
      unfold a
      ac_rfl

/-- A block of b added rows increases column l by at most a factor of two
provided the initial row is at least 2*b*l. -/
lemma blocks {n l b : ℕ} (hl : 2 ≤ l) (hn : l ≤ n) (hb : 2*b*l ≤ n)
    (t : ℕ) : (n+t*b).choose l ≤ 2^t * n.choose l := by
  induction t with
  | zero => simp
  | succ t ih =>
    let r := n+t*b
    have hr : n ≤ r := Nat.le_add_right _ _
    have hx : r+b-r = b := by omega
    have h := erase (show r ≤ r+b by omega) (show 1 ≤ l by omega) (by omega)
    rw [hx] at h
    have step : (r+b).choose l ≤ 2*r.choose l := by
      apply (Nat.mul_le_mul_left_iff (show 0 < r+b by omega)).mp
      nlinarith [Nat.mul_le_mul_right ((r+b).choose l) (show 2*b*l ≤ r+b by omega)]
    rw [Nat.succ_mul, ← add_assoc, pow_succ', mul_assoc]
    exact step.trans (Nat.mul_le_mul_left 2 ih)

/-- A family of row bounds. One can take t growing with the row separation h
to improve the quadratic estimate to order h^2 / log h. -/
lemma many_blocks {n k m l : ℕ} (hn : 2*k ≤ n) (hl : 2 ≤ l) (hlk : l < k) (hnm : n < m)
    (he : n.choose k = m.choose l + 1 ∨ m.choose l = n.choose k + 1)
    (t : ℕ) (ht : 1 ≤ t) : n < (2^t+2)*(l+1) ∨ n*t < 2*l*(m-n+t) := by
  by_contra! h
  obtain ⟨hc,hd⟩ := h
  let b := (m-n+t)/t
  have hb : b*t ≤ m-n+t := Nat.div_mul_le_self _ _
  have ha : m-n ≤ b*t := by
    have hp := Nat.mod_lt (m-n+t) ht
    have heq : (m-n+t)%t + b*t = m-n+t := by
      rw [mul_comm b t]
      exact Nat.mod_add_div _ _
    omega
  have hb' : 2*b*l ≤ n := by
    apply (Nat.mul_le_mul_right_iff ht).mp
    nlinarith [Nat.mul_le_mul_left (2*l) hb]
  rw [mul_comm b t] at ha
  have hu := (Nat.choose_le_choose l (show m ≤ n+t*b by omega)).trans (blocks hl (by omega) hb' t)
  have hz : (2^t+1)*n.choose l ≤ n.choose k := by
    apply le_trans _ (col_mono (show l+1 ≤ k by omega) hn)
    apply (Nat.mul_le_mul_right_iff (show 0 < l+1 by omega)).mp
    rw [Nat.choose_succ_right_eq]
    have hs : (2^t+1)*(l+1) ≤ n-l := by
      nlinarith [Nat.sub_add_cancel (show l ≤ n by omega)]
    nlinarith [Nat.mul_le_mul_left (n.choose l) hs]
  have hp := col_mono (show 1 ≤ l by omega) (show 2*l ≤ n by omega)
  rw [Nat.choose_one_right] at hp
  rw [add_mul,one_mul] at hz
  omega

lemma cube_identity {m : ℕ} (hm : 3 ≤ m) :
    (m-1)^3 = 6*m.choose 3 + (m-1) := by
  have hc := Nat.descFactorial_eq_factorial_mul_choose m 3
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  norm_num [Nat.descFactorial, Nat.factorial, show 3+t-1 = t+2 by omega,
    show 3+t-2 = t+1 by omega] at hc ⊢
  nlinarith

lemma ordered_band {n k m l : ℕ} (hn : 2*k ≤ n) (hl : 2 ≤ l) (hlk : l ≤ k)
    (he : n.choose k = m.choose l + 1 ∨ m.choose l = n.choose k + 1) :
    n < m ∧ l < k ∧ l < 5*(m-n) ∧ m < 10*(m-n)^2 + 21*(m-n) ∧
    (m*(m-l+1))^l ≤ (l.factorial * m.choose l)^2 ∧
    4^l * (l.factorial * m.choose l)^2 ≤ ((2*m-l+1)^2)^l := by
  obtain ⟨hnm,hlt⟩ := strict_order hn hl hlk he
  refine ⟨hnm,hlt,width hn hl hlk hnm.le he, row_bound hn hl hlt hnm.le he, ?_⟩
  have h := centered l (m-l)
  rwa [show m-l+l = m by omega, show 2*(m-l)+l+1 = 2*m-l+1 by omega,
    Nat.descFactorial_eq_factorial_mul_choose] at h

lemma cubicrows (hp : H1) {n z : ℕ} (hn : 140 ≤ n)
    (hz : z^2 + 7 = 8*n.choose 3 ∨ z^2 = 8*n.choose 3 + 9) :
    n = 260 ∨ n = 665 ∨ n = 19630 ∨ n = 425779 := by
  have h := cube_identity (show 3 ≤ n by omega)
  have hi := hp (n-1) z (by omega) (by omega)
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
lemma tri_scan : (List.range 140 ++ [260,665,19630,425779]).all (fun n =>
    (List.range (if n < 140 then n/2+1 else 4)).all (fun k =>
    let x := Nat.fast_choose n k
    decide (k < 3 ∨ ((Nat.sqrt (8*x-7))^2 ≠ 8*x-7 ∨ x ∈ ([21,36,56,253,496,561,1771,2926,3655,5985,26335,2895621,2919736,
      6471003,21474181,48792381,346700278,402073903,1260501229261,12864662659597529] : List ℕ)) ∧
      ((Nat.sqrt (8*x+9))^2 ≠ 8*x+9 ∨ x+1 ∈ ([21,36,56,253,496,561,1771,2926,3655,5985,26335,2895621,2919736,
      6471003,21474181,48792381,346700278,402073903,1260501229261,12864662659597529] : List ℕ))))) = true := by
  decide +kernel
/- For each smaller row and pair of columns find b bracketing both possible
neighbors. Keeping the predecessor permits ties between two coefficients. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
lemma small_interior {n k m l : ℕ} (hn : 2*k ≤ n) (hl : 3 ≤ l) (hlk : l < k)
    (hs : n < 22) (he : n.choose k = m.choose l + 1 ∨ m.choose l = n.choose k + 1) :
    n.choose k = 5985 ∧ n.choose k = m.choose l + 1 := by
  have ht : (List.range 22).all (fun n => (List.range (n/2+1)).all (fun k =>
      (List.range k).all (fun l => decide (l < 3) || (List.range 131).any (fun b =>
        let x := Nat.fast_choose n k
        let y := Nat.fast_choose b l
        decide (Nat.fast_choose (b-1) l + 1 < x ∧ y ≤ x ∧ (y+1 ≠ x ∨ x = 5985) ∧
          x+1 < Nat.fast_choose (b+1) l))))) = true := by
    decide +kernel
  have ha := List.all_eq_true.mp ht n (List.mem_range.mpr hs)
  have hb := List.all_eq_true.mp ha k (List.mem_range.mpr (by omega))
  have hc := List.all_eq_true.mp hb l (List.mem_range.mpr hlk)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    ← Nat.choose_eq_fast_choose] at hc
  rcases hc with hh | ⟨b,_,h0,h1,h2,h3⟩
  · omega
  · rcases lt_trichotomy m b with h | h | h
    · have := Nat.choose_le_choose l (show m ≤ b-1 by omega)
      omega
    · subst m
      omega
    · have := Nat.choose_le_choose l (show b+1 ≤ m by omega)
      omega

lemma tri_case (h1 : H1) (h2 : H2) {n k m : ℕ} (hn : 2*k ≤ n) (hk : 3 ≤ k) (hm : n < m)
    (he : n.choose k = m.choose 2 + 1 ∨ m.choose 2 = n.choose k + 1) :
    max (n.choose k) (m.choose 2) ∈ ([21,36,56,253,496,561,1771,2926,3655,5985,26335,2895621,2919736,
      6471003,21474181,48792381,346700278,402073903,1260501229261,12864662659597529] : List ℕ) := by
  have hd := disc (show 1 ≤ m by omega)
  have hs : n < 140 ∨ (k = 3 ∧ (n = 260 ∨ n = 665 ∨ n = 19630 ∨ n = 425779)) := by
    by_cases h : n < 140
    · exact Or.inl h
    by_cases e : k = 3
    · subst k
      exact Or.inr ⟨rfl, cubicrows h1 (z := 2*m-1) (by omega) (by omega)⟩
    obtain ⟨ha,hb⟩ := h2 n k (by omega) (by omega) hn
    exfalso
    rcases he with e1 | e1
    · apply ha
      rw [show 8*n.choose k-7 = (2*m-1)^2 by omega, Nat.sqrt_eq']
    · apply hb
      rw [show 8*n.choose k+9 = (2*m-1)^2 by omega, Nat.sqrt_eq']
  have hm1 : n ∈ List.range 140 ++ [260,665,19630,425779] := by
    simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have ht := List.all_eq_true.mp tri_scan n hm1
  have hv := List.all_eq_true.mp ht k (List.mem_range.mpr (by split <;> omega))
  simp only [decide_eq_true_eq, ← Nat.choose_eq_fast_choose] at hv
  obtain ⟨ha,hb⟩ := hv.resolve_left (by omega)
  rcases he with e | e
  · rw [max_eq_left (by omega : m.choose 2 ≤ n.choose k)]
    apply ha.resolve_left
    intro h
    apply h
    rw [show 8*n.choose k-7 = (2*m-1)^2 by omega, Nat.sqrt_eq']
  · rw [max_eq_right (by omega : n.choose k ≤ m.choose 2), e]
    apply hb.resolve_left
    intro h
    apply h
    rw [show 8*n.choose k+9 = (2*m-1)^2 by omega, Nat.sqrt_eq']

lemma classify (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n k m l : ℕ} (hn : 2*k ≤ n) (hl : 2 ≤ l) (hlk : l ≤ k)
    (he : n.choose k = m.choose l + 1 ∨ m.choose l = n.choose k + 1) :
    max (n.choose k) (m.choose l) ∈ ([21,36,56,253,496,561,1771,2926,3655,5985,26335,2895621,2919736,
      6471003,21474181,48792381,346700278,402073903,1260501229261,12864662659597529] : List ℕ) := by
  obtain ⟨hm,hk,hw,hr,ha,hb⟩ := ordered_band hn hl hlk he
  by_cases ht : l = 2
  · subst l
    exact tri_case h1 h2 hn (by omega) hm he
  by_cases hs : n < 22
  · obtain ⟨hx,hy⟩ := small_interior hn (by omega) hk hs he
    rw [max_eq_left (show m.choose l ≤ n.choose k by omega), hx]
    decide
  by_cases hc : l = 3
  · subst l
    have h := cube_identity (show 3 ≤ m by omega)
    obtain ⟨hlo,hhi⟩ := h3 n k (m-1) (by omega) (by omega) hn (by omega)
    omega
  obtain ⟨i,j,hij,hno⟩ := h4 n k m l (m.choose l) (by omega) (by omega) hk hn hm he hw hr
    (fun hd => overlap hk.le hm.le hd he) (many_blocks hn hl hk hm he) ha hb
  exact (hno (edges (by omega) (by omega))).elim

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a298472.main := by
  intro h1 h2 h3 h4
  -- Normalization and the witness certificate adapted from @para1lel, A298472.R2.
  have norm {x : ℕ} (hx : OMA.S_oeis_a298472.IsNontrivialBinomial x) :
      ∃ n k : ℕ, 2 ≤ k ∧ 2*k ≤ n ∧ x = n.choose k := by
    obtain ⟨n,k,hk,hkn,rfl⟩ := hx
    by_cases h : 2*k ≤ n
    · exact ⟨n,k,hk,h,rfl⟩
    · exact ⟨n,n-k,by omega,by omega,(Nat.choose_symm (by omega)).symm⟩
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨n,k,hk,hn,e⟩ := norm hx.1
    obtain ⟨m,l,hl,hm,f⟩ := norm hx.2
    have hp := Nat.choose_pos (show k ≤ n by omega)
    have he : n.choose k = m.choose l + 1 := by omega
    have hx' : x ∈ ([21,36,56,253,496,561,1771,2926,3655,5985,26335,2895621,2919736,
      6471003,21474181,48792381,346700278,402073903,1260501229261,12864662659597529] : List ℕ) := by
      rcases le_total l k with h | h
      · rw [show x = max (n.choose k) (m.choose l) by omega]
        exact classify h1 h2 h3 h4 hn hl h (Or.inl he)
      · rw [show x = max (m.choose l) (n.choose k) by omega]
        exact classify h1 h2 h3 h4 hm hk h (Or.inr he)
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hx'
  · intro x hx
    let W : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(21,7,2,6,3),(36,9,2,7,3),(56,8,3,11,2),
      (253,23,2,10,5),(496,32,2,12,4),(561,34,2,16,3),(1771,23,3,60,2),(2926,77,2,27,3),
      (3655,86,2,29,3),(5985,21,4,34,3),(26335,230,2,22,5),(2895621,2407,2,260,3),
      (2919736,2417,2,93,4),(6471003,3598,2,62,5),(21474181,6554,2,28,11),
      (48792381,9879,2,665,3),(346700278,26333,2,135,5),(402073903,28358,2,139,5),
      (1260501229261,1587767,2,19630,3),(12864662659597529,425779,3,160403633,2)]
    have hc : W.all (fun (v,n,k,m,l) => decide (2 ≤ k ∧ k+2 ≤ n ∧ v = Nat.fast_choose n k ∧
        2 ≤ l ∧ l+2 ≤ m ∧ v-1 = Nat.fast_choose m l)) = true := by decide +kernel
    have hx' : x ∈ W.map Prod.fst := by
      simpa only [W,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
        Set.mem_insert_iff,Set.mem_singleton_iff] using hx
    obtain ⟨⟨v,n,k,m,l⟩,hw,rfl⟩ := List.mem_map.mp hx'
    have ht := List.all_eq_true.mp hc _ hw
    simp only [decide_eq_true_eq,← Nat.choose_eq_fast_choose] at ht
    exact ⟨⟨n,k,ht.1,ht.2.1,ht.2.2.1⟩,⟨m,l,ht.2.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2⟩⟩

end OMA.R_oeis_a298472_R3
