import FormalConjectures.Wikipedia.AmicableNumbers

/-! Removing a single copy of each least prime, without assuming either
prime disappears. The fresh-prime case of the determinant appears in
@MonMothma1ABY's desk note of 2026-12-31. Here we retain both correction
terms, recover the original pair in both directions and control ambiguity. -/

namespace OMA.R_AmicableNumbers_relatively_prime_amicable_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma correction (m p : ℕ) (hm : 0 < m) (hp : p.Prime) :
    σ 1 (p*m) = p * σ 1 m + ∑ d ∈ m.divisors with ¬p ∣ d, d := by
  have h0 := Nat.mul_pos hp.pos hm
  have large : (p*m).divisors.filter (fun d => p ∣ d) = m.divisors.image (p * ·) := by
    ext d
    rw [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd,_⟩, b, rfl⟩
      exact ⟨b,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd,hm.ne'⟩,rfl⟩
    rintro ⟨b,hb,rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hb).1,h0.ne'⟩,dvd_mul_right _ _⟩
  have small : (p*m).divisors.filter (fun d => ¬p ∣ d) =
      m.divisors.filter (fun d => ¬p ∣ d) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hn⟩
      exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hd,hm.ne'⟩,hn⟩
    rintro ⟨⟨hd,_⟩,hn⟩
    exact ⟨⟨hd.trans (dvd_mul_left _ _),h0.ne'⟩,hn⟩
  rw [sigma_one_apply, sigma_one_apply,
    ← sum_filter_add_sum_filter_not _ (fun d => p ∣ d),large,small,
    sum_image, mul_sum]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h

lemma sigma_ge (m : ℕ) (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl m,hm.ne'⟩)

lemma two_cases (m p : ℕ) (hp : p.Prime) (hle : p ≤ m.minFac) :
    (∑ d ∈ m.divisors with ¬p ∣ d, d) =
      if p = m.minFac then ∑ d ∈ m.divisors with ¬m.minFac ∣ d, d else σ 1 m := by
  split
  · next h => rw [h]
  · next h =>
      rw [sigma_one_apply]
      apply sum_filter_of_ne
      intro d hd _ hdv
      exact h (le_antisymm hle (Nat.minFac_le_of_dvd hp.two_le
        (hdv.trans (Nat.mem_divisors.mp hd).1)))

lemma corr_pos {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    0 < ∑ d ∈ m.divisors with ¬p ∣ d, d :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, mem_filter.mpr
    ⟨Nat.one_mem_divisors.mpr hm.ne', hp.not_dvd_one⟩, one_pos⟩

lemma forward_system {m n x y c d p q : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (_hc : 0 < c) (hd : 0 < d) (hl : n*q = x*p+c) (hr : m*p = y*q+d) :
    0 < m*n-x*y ∧ (m*n-x*y)*p = y*c+n*d ∧ (m*n-x*y)*q = x*d+m*c := by
  have e : m*n*p = x*y*p + (y*c+n*d) := by
    calc
      _ = n*(m*p) := by ring
      _ = y*(n*q)+n*d := by rw [hr]; ring
      _ = _ := by rw [hl]; ring
  have e' : m*n*q = x*y*q + (x*d+m*c) := by
    calc
      _ = m*(n*q) := by ring
      _ = x*(m*p)+m*c := by rw [hl]; ring
      _ = _ := by rw [hr]; ring
  have b : x*y < m*n := Nat.lt_of_mul_lt_mul_right (a := p) (by
    rw [e]; exact Nat.lt_add_of_pos_right (by positivity))
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.sub_mul,e,Nat.add_sub_cancel_left]
  · rw [Nat.sub_mul,e',Nat.add_sub_cancel_left]

lemma backward_system {m n x y c d p q : ℕ} (h : 0 < m*n-x*y)
    (hp : (m*n-x*y)*p = y*c+n*d) (hq : (m*n-x*y)*q = x*d+m*c) :
    n*q = x*p+c ∧ m*p = y*q+d := by
  have w : m*n-x*y+x*y = m*n := Nat.sub_add_cancel (by omega)
  constructor
  · apply Nat.eq_of_mul_eq_mul_left h
    linear_combination (norm := ring) n * hq - x * hp - c * w
  · apply Nat.eq_of_mul_eq_mul_left h
    linear_combination (norm := ring) m * hp - y * hq - d * w

/-- A single bit records whether the removed prime is still present.
The proper divisor sum of the extension is affine in the prime. -/
def H1 : Prop :=
  ∀ m p : ℕ, 1 < m → p.Prime → p ≤ m.minFac →
    σ 1 (p*m) = p*m + ((σ 1 m-m)*p +
      (if p = m.minFac then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m))

theorem affine : H1 := by
  intro m p hm hp hl
  rw [correction m p (by omega) hp,two_cases m p hp hl]
  have e := sigma_ge m (by omega)
  rw [← add_assoc, mul_comm p m, mul_comm p (σ 1 m), ← add_mul, Nat.add_sub_of_le e]

/-- For any smaller cofactors m,n there are only two tests, indexed by i.
The second prime is obtained by truncating the fresh-prime prediction. -/
def H2 : Prop :=
  ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ ∃ i : Bool,
    let x := σ 1 m - m
    let y := σ 1 n - n
    let D := m*n - x*y
    let c := if i then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
    let q := min ((x * σ 1 n + m*c) / D) n.minFac
    let d := if q = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
    let p := (y*c+n*d)/D
    0 < D ∧ D*p = y*c+n*d ∧ D*q = x*d+m*c ∧
      p.Prime ∧ q.Prime ∧ (if i then p = m.minFac else p < m.minFac) ∧
      (p*m).Coprime (q*n)

lemma clamp {m n x y c q : ℕ} (hp : 0 < m*n-x*y)
    (hq : (m*n-x*y)*q = x*(if q = n.minFac then
      ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n) + m*c)
    (hle : q ≤ n.minFac) :
    min ((x*σ 1 n + m*c)/(m*n-x*y)) n.minFac = q := by
  by_cases e : q = n.minFac
  · rw [if_pos e] at hq
    have ht : (∑ t ∈ n.divisors with ¬n.minFac ∣ t, t) ≤ σ 1 n := by
      rw [sigma_one_apply]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    apply le_antisymm ((min_le_right _ _).trans e.ge)
    refine le_min ((Nat.le_div_iff_mul_le hp).mpr ?_) hle
    rw [mul_comm, hq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left x ht) _
  · rw [if_neg e] at hq
    rw [← hq, Nat.mul_div_cancel_left _ hp, min_eq_left hle]

lemma peel {a b : ℕ} (h : IsAmicable a b) :
    ∃ m p : ℕ, 1 < m ∧ p.Prime ∧ p ≤ m.minFac ∧ p*m = a := by
  have ha : 0 < a := by
    by_contra! e
    have t := h.left
    rw [show a = 0 by omega] at t
    simp at t
    exact h.ne (by omega)
  have hb : 0 < b := by
    by_contra! e
    have t := h.right
    rw [show b = 0 by omega] at t
    simp at t
    omega
  have bn : b ≠ 1 := by
    intro e
    have t := h.right
    rw [e] at t
    simp at t
    omega
  have an : a ≠ 1 := by
    intro e
    have t := h.left
    rw [e] at t
    simp at t
    omega
  have np : ¬ a.Prime := by
    intro pr
    have t := h.left
    rw [sigma_one_apply, pr.divisors, sum_pair pr.ne_one.symm] at t
    omega
  let p := a.minFac
  let m := a / p
  have prime : p.Prime := Nat.minFac_prime an
  have e : p*m = a := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hm : 1 < m := prime.one_lt.trans_le (Nat.minFac_le_div ha np)
  have hd : m ∣ a := ⟨p, by rw [mul_comm]; exact e.symm⟩
  exact ⟨m,p,hm,prime,Nat.minFac_le_of_dvd
    (Nat.minFac_prime hm.ne').two_le ((Nat.minFac_dvd m).trans hd),e⟩

/-- Recovery is exact for every amicable pair, even if both primes
still divide the smaller cofactors. No coprimality is needed here. -/
theorem recover {m n u v : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hu : u.Prime) (hv : v.Prime) (lu : u ≤ m.minFac) (lv : v ≤ n.minFac)
    (h : IsAmicable (u*m) (v*n)) :
    let i := decide (u = m.minFac)
    let x := σ 1 m - m
    let y := σ 1 n - n
    let D := m*n - x*y
    let c := if i then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
    let q := min ((x * σ 1 n + m*c) / D) n.minFac
    let d := if q = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
    let p := (y*c+n*d)/D
    0 < D ∧ D*u = y*c+n*d ∧ D*v = x*d+m*c ∧ p = u ∧ q = v := by
  intro i x y D c q d p
  let e := if v = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
  have ce : c = (∑ t ∈ m.divisors with ¬u ∣ t, t) := by
    rw [two_cases m u hu lu]
    simp [c,i]
  have de : e = (∑ t ∈ n.divisors with ¬v ∣ t, t) := (two_cases n v hv lv).symm
  have hl : n*v = x*u+c := by
    have l := h.left
    rw [affine m u hm hu lu] at l
    have t := (Nat.add_left_cancel l).symm
    rw [mul_comm n v]
    simpa [c,i,x] using t
  have hr : m*u = y*v+e := by
    have r := h.right
    rw [affine n v hn hv lv, add_comm (u*m)] at r
    rw [mul_comm m u]
    exact (Nat.add_left_cancel r).symm
  have cp : 0 < c := ce.symm ▸ corr_pos (by omega : 0 < m) hu
  have ep : 0 < e := de.symm ▸ corr_pos (by omega : 0 < n) hv
  obtain ⟨pos,eu,ev⟩ := forward_system (by omega : 0 < m) (by omega : 0 < n) cp ep hl hr
  have eq : q = v := clamp pos ev lv
  have ed : d = e := by unfold d e; rw [eq]
  have ep' : p = u := by
    unfold p
    rw [ed, ← eu, Nat.mul_div_cancel_left _ pos]
  rw [ed]
  exact ⟨pos,eu,ev,ep',eq⟩

theorem necessary : (type_of% @AmicableNumbers.relatively_prime_amicable) → H2 := by
  rintro ⟨a,b,h,_,hc⟩
  obtain ⟨m,u,hm,hu,lu,ea⟩ := peel h
  obtain ⟨n,v,hn,hv,lv,eb⟩ := peel (AmicableNumbers.IsAmicable.symm h)
  subst a
  subst b
  refine ⟨m,n,hm,hn,decide (u = m.minFac),?_⟩
  intro x y D c q d p
  have recov := recover hm hn hu hv lu lv h
  obtain ⟨pos,eu,ev,ep,eq⟩ := recov
  change p = u at ep
  change q = v at eq
  rw [ep,eq]
  refine ⟨pos,eu,ev,hu,hv,?_,hc⟩
  split <;> simp_all only [decide_eq_true_eq]
  omega

/-- For each fixed ordered pair of smaller cofactors there are at most
two possible lifts, even when coprimality is not imposed. -/
theorem at_most_two (m n : ℕ) (hm : 1 < m) (hn : 1 < n) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ 2 ∧ ∀ u v : ℕ,
      u.Prime → v.Prime → u ≤ m.minFac → v ≤ n.minFac →
      IsAmicable (u*m) (v*n) → (u*m,v*n) ∈ S := by
  let liftPair : Bool → ℕ × ℕ := fun i =>
    let x := σ 1 m - m
    let y := σ 1 n - n
    let D := m*n - x*y
    let c := if i then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
    let q := min ((x * σ 1 n + m*c) / D) n.minFac
    let d := if q = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
    let p := (y*c+n*d)/D
    (p*m, q*n)
  refine ⟨Finset.univ.image liftPair, card_image_le.trans (by simp), ?_⟩
  intro u v hu hv lu lv h
  obtain ⟨_,_,_,ep,eq⟩ := recover hm hn hu hv lu lv h
  refine mem_image.mpr ⟨decide (u = m.minFac),mem_univ _,?_⟩
  exact Prod.ext (congrArg (· * m) ep) (congrArg (· * n) eq)

/-- The classical pair has both removed factors repeated. The fresh
prediction for the second factor is 3 and must be truncated to 2. -/
lemma repeated_example :
    let m : ℕ := 110
    let n : ℕ := 142
    let i := true
    let x := σ 1 m - m
    let y := σ 1 n - n
    let D := m*n - x*y
    let c := if i then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
    let q := min ((x * σ 1 n + m*c) / D) n.minFac
    let d := if q = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
    let p := (y*c+n*d)/D
    D = 7776 ∧ (x * σ 1 n + m*c) / D = 3 ∧ p*m = 220 ∧ q*n = 284 := by
  simp only [sigma_one_apply]
  decide

theorem main : H1 → H2 → type_of% @AmicableNumbers.relatively_prime_amicable := by
  intro h1 h2
  obtain ⟨m,n,hm,hn,i,h⟩ := h2
  let x := σ 1 m - m
  let y := σ 1 n - n
  let D := m*n - x*y
  let c := if i then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
  let q := min ((x * σ 1 n + m*c) / D) n.minFac
  let d := if q = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
  let p := (y*c+n*d)/D
  obtain ⟨hD,eu,ev,hp,hq,hi,hc⟩ := h
  change 0 < D at hD
  change D*p = y*c+n*d at eu
  change D*q = x*d+m*c at ev
  change p.Prime at hp
  change q.Prime at hq
  change (if i then p = m.minFac else p < m.minFac) at hi
  change (p*m).Coprime (q*n) at hc
  have lp : p ≤ m.minFac := by split at hi <;> omega
  have lq : q ≤ n.minFac := min_le_right _ _
  have ce : (if p = m.minFac then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m) = c := by
    unfold c
    split at hi
    · next he => rw [if_pos hi, if_pos he]
    · next he => rw [if_neg hi.ne, if_neg he]
  have ne : p*m ≠ q*n := by
    intro he
    rw [← he, Nat.coprime_self] at hc
    have := Nat.mul_le_mul_left p (show 1 ≤ m by omega)
    have := hp.two_le
    omega
  obtain ⟨l,r⟩ := backward_system hD eu ev
  refine ⟨p*m,q*n,⟨?_,?_,ne⟩,ne,hc⟩
  · rw [h1 m p hm hp lp, ce, ← l, mul_comm n q]
  · rw [h1 n q hn hq lq, ← r, mul_comm m p, add_comm]

end OMA.R_AmicableNumbers_relatively_prime_amicable_R1

