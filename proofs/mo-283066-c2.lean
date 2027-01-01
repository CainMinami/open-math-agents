import OMAStatements.S_mo_283066_c2
open OMA.S_mo_283066_c2

namespace ProductSearch

lemma realize {p q N : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p*q ≤ N) :
    HasTwoFactorPairs N (score p q) := by
  have h₁ : (p-1)*q < p*q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h₂ : p*(q-1) < p*q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h₃ := Nat.mul_le_mul_right (q-1) (Nat.sub_le p 1)
  have a : 0 < p-1 := by omega
  have b : 0 < q-1 := by omega
  refine ⟨p*q, (p-1)*(q-1), (p-1)*q, p*(q-1), by positivity, by positivity,
    by positivity, by positivity, h, by omega, by omega, by omega, rfl, ?_, ?_, ?_⟩
  · unfold score
    ring
  · exact fun e => h₁.ne (congrArg Prod.fst e).symm
  · exact fun e => h₂.ne (congrArg Prod.fst e).symm

lemma envelope {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    2 ≤ max a b ∧ a*b ≤ max a b * (max a b - 1) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right h.le, Nat.mul_comm a b]
    exact ⟨by omega, Nat.mul_le_mul_left _ (by omega)⟩
  · rw [max_eq_left h.le]
    exact ⟨by omega, Nat.mul_le_mul_left _ (by omega)⟩

lemma reducePair {N u : ℕ} (hu : HasTwoFactorPairs N u) :
    ∃ p q, 2 ≤ p ∧ p ≤ q ∧ p*q ≤ N ∧ u ≤ score p q := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,A,B,C,D,e,f,ne,rev⟩ := hu
  obtain ⟨g,x,y,hg,hxy,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left c ha)
  have hx : 0 < x := Nat.pos_of_mul_pos_right ha
  have hy : 0 < y := Nat.pos_of_mul_pos_right hc
  have eq : x*b = y*d := Nat.mul_left_cancel hg (by
    rw [mul_left_comm g x, mul_left_comm g y, ← mul_assoc, ← mul_assoc, e, f])
  obtain ⟨z,rfl⟩ := hxy.symm.dvd_of_dvd_mul_left (show y ∣ x*b from ⟨d,eq⟩)
  have ed : d = x*z := Nat.mul_left_cancel hy (by rw [← eq, mul_left_comm])
  subst d
  have hz : 0 < z := Nat.pos_of_mul_pos_left hb
  have h₁ := envelope hx hy (by rintro rfl; exact ne rfl)
  have h₂ := envelope hg hz (by rintro rfl; exact rev rfl)
  have cap : max x y * max g z ≤ N := by
    rcases le_total x y with h|h <;> rcases le_total g z with k|k <;>
      simp [h, k] <;> assumption
  have bound : u ≤ score (max x y) (max g z) := by
    rw [← e]
    unfold score
    convert Nat.mul_le_mul h₁.2 h₂.2 using 1 <;> ring
  rcases le_total (max x y) (max g z) with h|h
  · exact ⟨_,_,h₁.1,h,cap,bound⟩
  · exact ⟨_,_,h₂.1,h,by rwa [mul_comm],by
      rw [show score (max g z) (max x y) = score (max x y) (max g z) by unfold score; ring]
      exact bound⟩

lemma fixedSum {N s x : ℕ} (hx : 2*x ≤ s) :
    x*(s-x) ≤ N ↔ x ≤ small N s := by
  unfold small
  have eq : 4*(x*(s-x)) + (s-2*x)*(s-2*x) = s*s := by
    have h₁ : s-x+x = s := by omega
    have h₂ : s-2*x+2*x = s := by omega
    nlinarith [congrArg (fun v : ℕ => v*v) h₂, congrArg (fun v : ℕ => x*v) h₁]
  split
  · omega
  · let d := s*s - 4*N - 1
    have lo : d.sqrt * d.sqrt ≤ d := Nat.sqrt_le d
    have hi : d < (d.sqrt+1)*(d.sqrt+1) := Nat.lt_succ_sqrt d
    have hd : d + 1 + 4*N = s*s := by unfold d; omega
    constructor
    · intro h
      have : d.sqrt < s-2*x := by
        by_contra! hn
        have := Nat.mul_self_le_mul_self hn
        omega
      change x ≤ (s - (d.sqrt+1))/2
      omega
    · change x ≤ (s - (d.sqrt+1))/2 → _
      intro h
      by_cases h0 : x = 0
      · simp [h0]
      have := Nat.mul_self_le_mul_self (show d.sqrt+1 ≤ s-2*x by omega)
      omega

lemma shifted {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (p-1)*(q-1) + (p+q) = p*q + 1 := by
  cases p <;> cases q <;> simp_all
  ring

lemma small_le (N s : ℕ) : 2 * small N s ≤ s := by
  unfold small
  split <;> omega

lemma improve {p q N : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hc : p*q ≤ N)
    (hne : p ≠ small N (p+q)) :
    score p q < score (small N (p+q)) (p+q-small N (p+q)) := by
  let x := small N (p+q)
  let y := p+q-x
  have hx : 2*x ≤ p+q := small_le _ _
  have h : p < x := lt_of_le_of_ne ((fixedSum (N := N) (s := p+q)
    (x := p) (by omega)).mp (by simpa using hc)) hne
  have he : x+y = p+q := by unfold y; omega
  have hmul : p*q < x*y := by
    nlinarith [Nat.mul_lt_mul_of_pos_right h (show 0 < y-p by omega),
      Nat.sub_add_cancel (show p ≤ y by omega),
      congrArg (fun v : ℕ => p*v) he,
      Nat.mul_sub x y p, Nat.mul_sub p y p]
  have hsub : (p-1)*(q-1) < (x-1)*(y-1) := by
    have := shifted (p := p) (q := q) (by omega) (by omega)
    have := shifted (p := x) (q := y) (by omega) (by omega)
    omega
  exact Nat.mul_lt_mul_of_lt_of_lt hmul hsub

lemma inRange {n N p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hc : p*q ≤ N)
    (hs : p+q ∈ sums n N) :
    score p q ≤ largest n N ∧ (score p q = largest n N → p = small N (p+q)) := by
  have h : score (small N (p+q)) (p+q-small N (p+q)) ≤ largest n N :=
    Finset.le_sup (f := fun s => score (small N s) (s-small N s)) hs
  by_cases he : p = small N (p+q)
  · rw [← he, Nat.add_sub_cancel_left] at h
    exact ⟨h,fun _ => he⟩
  · have hlt := (improve hp hpq hc he).trans_le h
    exact ⟨hlt.le,fun e => (hlt.ne e).elim⟩

lemma doubleProduct (p q : ℕ) : 2*p*q ≤ p*p+q*q := by
  exact_mod_cast (show 2*(p : ℤ)*q ≤ p*p+q*q by nlinarith [sq_nonneg ((p : ℤ)-q)])

lemma balancedBound {p q n : ℕ} (h : p+q ≤ 2*n) : p*q ≤ n*n := by
  nlinarith [Nat.mul_self_le_mul_self h, doubleProduct p q]

lemma below {n N p q : ℕ} (hn : 2 ≤ n) (hN : n*n ≤ N)
    (hp : 2 ≤ p) (hpq : p ≤ q)
    (hs : p+q < if N < n*(n+1) then 2*n else 2*n+1) :
    score p q < largest n N := by
  have hsum : p+q ≤ 2*n := by split at hs <;> omega
  have hmul := balancedBound hsum
  have hsub := balancedBound (show p-1+(q-1) ≤ 2*(n-1) by omega)
  split at hs
  · rename_i H
    have hlt : p*q < n*n := by
      nlinarith [Nat.mul_self_lt_mul_self hs, doubleProduct p q]
    have hm : n+n ∈ sums n N := by simp only [sums, Finset.mem_Icc, if_pos H]; omega
    apply lt_of_lt_of_le _ (inRange hn le_rfl hN hm).1
    unfold score
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub)
      (Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos (by omega) (by omega)))
  · rename_i H
    have hm : n+(n+1) ∈ sums n N := by simp only [sums, Finset.mem_Icc, if_neg H]; omega
    apply lt_of_lt_of_le _ (inRange hn (Nat.le_succ n) (le_of_not_gt H) hm).1
    unfold score
    have hlt : p*q < n*(n+1) := by nlinarith
    have hlt' : (p-1)*(q-1) < (n-1)*(n+1-1) :=
      lt_of_le_of_lt hsub (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    exact Nat.mul_lt_mul_of_lt_of_lt hlt hlt'

/- 若因子和的增量超过乘积增量的两倍，则得分严格下降。 -/
lemma trade {p q a b : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b < p+q) (h : 2*(p*q)+(a+b) < 2*(a*b)+(p+q)) :
    score p q < score a b := by
  have e := shifted (p := p) (q := q) (by omega) (by omega)
  have f := shifted ha hb
  unfold score
  rcases le_total (p*q) (a*b) with hle | hle
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (show (p-1)*(q-1) < (a-1)*(b-1) by omega) (by positivity))
      (Nat.mul_le_mul_right _ hle)
  · have g := Nat.mul_lt_mul_of_pos_left h (show 0 < p*q by positivity)
    have k := Nat.mul_le_mul_right (a+b-1) hle
    have k' : a*b*(a+b) + p*q ≤ p*q*(a+b) + a*b := by
      nlinarith only [k, congrArg (fun v : ℕ => a*b*v)
        (show a+b-1+1 = a+b by omega), congrArg (fun v : ℕ => p*q*v)
        (show a+b-1+1 = a+b by omega)]
    have sq : 2*(p*q)*(a*b) ≤ (p*q)^2 + (a*b)^2 := by
      exact_mod_cast (show 2*((p*q : ℕ) : ℤ)*(a*b : ℕ) ≤
        ((p*q : ℕ) : ℤ)^2 + ((a*b : ℕ) : ℤ)^2 by
          nlinarith [sq_nonneg (((p*q : ℕ) : ℤ)-(a*b : ℕ))])
    nlinarith only [g, k', sq, congrArg (fun v : ℕ => p*q*v) e,
      congrArg (fun v : ℕ => a*b*v) f]

/- 取和为 2n+2 的候选 (n-j, n+2+j)。它的乘积距 N 至多 2j，
且 j ≤ ⌊√(2n)⌋，故由 trade 可排除搜索上界以外的所有和。 -/
lemma above {n N p q : ℕ} (hn : 2 ≤ n) (hN : n*n ≤ N) (hU : N ≤ n*(n+2))
    (hp : 2 ≤ p) (hpq : p ≤ q) (hc : p*q ≤ N)
    (hs : 2*n+2+4*Nat.sqrt (2*n) < p+q) :
    score p q < largest n N := by
  have hn4 : 4 ≤ n := by
    by_contra! h
    have hsum : p+q ≤ p*q := by nlinarith
    have hroot : 2 ≤ Nat.sqrt (2*n) := by
      by_contra! hh
      nlinarith [Nat.lt_succ_sqrt (2*n)]
    nlinarith
  let d := n*(n+2)-N
  let j := Nat.sqrt d
  have hd : d + N = n*(n+2) := Nat.sub_add_cancel hU
  have hd' : d ≤ 2*n := by nlinarith
  have hj : j*j ≤ d := Nat.sqrt_le d
  have hj' : d < (j+1)*(j+1) := Nat.lt_succ_sqrt d
  have hjn : j+2 ≤ n := by
    by_contra! h
    nlinarith
  have hjt : j ≤ Nat.sqrt (2*n) := Nat.sqrt_le_sqrt hd'
  let a := n-j
  let b := n+2+j
  have ea : a+j = n := Nat.sub_add_cancel (by omega)
  have eb : b = n+2+j := rfl
  have es : a+b = 2*n+2 := by omega
  have prod : a*b + j*j + 2*j = n*(n+2) := by
    rw [eb, ← ea]
    ring
  have cap : a*b ≤ N := by nlinarith
  have loss : N ≤ a*b + 2*j := by omega
  have hm : a+b ∈ sums n N := by
    simp only [sums, Finset.mem_Icc]
    split <;> omega
  exact lt_of_lt_of_le (trade hp (by omega) (by omega) (by omega) (by omega) (by omega))
    (inRange (by omega) (by omega) cap hm).1

lemma bound {n N p q : ℕ} (hn : 2 ≤ n) (hN : n*n ≤ N) (hU : N ≤ n*(n+2))
    (hp : 2 ≤ p) (hpq : p ≤ q) (hc : p*q ≤ N) :
    score p q ≤ largest n N ∧
    (score p q = largest n N → p+q ∈ sums n N ∧ p = small N (p+q)) := by
  by_cases hm : p+q ∈ sums n N
  · have h := inRange hp hpq hc hm
    exact ⟨h.1,fun e => ⟨hm,h.2 e⟩⟩
  have hlt : score p q < largest n N := by
    simp only [sums, Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with h|h
    · exact below hn hN hp hpq h
    · exact above hn hN hU hp hpq hc h
  exact ⟨hlt.le,fun e => (hlt.ne e).elim⟩

lemma attained {n N : ℕ} (hn : 2 ≤ n) (hN : n*n ≤ N) (hU : N ≤ n*(n+2)) :
    HasTwoFactorPairs N (largest n N) := by
  have hpos : 0 < largest n N := by
    apply lt_of_lt_of_le _ (bound hn hN hU hn le_rfl hN).1
    unfold score
    have : 0 < n-1 := by omega
    positivity
  have hne : (sums n N).Nonempty := by
    refine ⟨2*n+2, ?_⟩
    simp only [sums, Finset.mem_Icc]
    split <;> omega
  obtain ⟨s,_,e⟩ := Finset.exists_mem_eq_sup (sums n N) hne
    (fun s => score (small N s) (s-small N s))
  change largest n N = score (small N s) (s-small N s) at e
  rw [e] at hpos ⊢
  have hx := small_le N s
  have hp : 2 ≤ small N s := by
    by_contra! h
    simp [score, show small N s - 1 = 0 by omega] at hpos
  exact realize hp (by omega) ((fixedSum hx).mpr le_rfl)

end ProductSearch

open ProductSearch in
theorem OMA.solution : type_of% @OMA.S_mo_283066_c2.main := by
  constructor
  · intro N hN u hu
    obtain ⟨p,q,hp,hpq,hc,_⟩ := reducePair hu
    have : 2*2 ≤ p*q := Nat.mul_le_mul hp (hp.trans hpq)
    omega
  intro n N hn hN hU
  have best : IsGreatest {u | HasTwoFactorPairs N u} (largest n N) := by
    refine ⟨attained hn hN hU, ?_⟩
    intro u hu
    obtain ⟨p,q,hp,hpq,hc,he⟩ := reducePair hu
    exact he.trans (bound hn hN hU hp hpq hc).1
  refine ⟨best, ?_⟩
  intro p q hp hpq hc
  constructor
  · intro h
    have e := h.unique best
    obtain ⟨hs, hx⟩ := (bound hn hN hU hp hpq hc).2 e
    exact ⟨hs, hx, e⟩
  · rintro ⟨_,_,e⟩
    rw [e]
    exact best
