import OMAReductions.R_oeis_a064097_R1
import Mathlib

-- Reduction oeis-a064097.R1.H2.R2 of step oeis-a064097.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_oeis_a064097_R1_H2_R2

open Real

-- Source: https://oeis.org/A064097 (Cloitre and Wilson).
-- If a first failure exists, five consecutive prime steps cost < 5 * 0.268.
-- The first input below those steps has fewer than four nontrivial factors.

/-- A chain of six primes, including its base. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 0 → (∀ p : ℕ, p.Prime → a p = 1 + a (p-1)) →
    (∀ n m : ℕ, 1 < n → 1 < m → a (n*m) = a n + a m) →
    ∀ k : ℕ, k.Prime → (2*k+1).Prime → (4*k+3).Prime → (8*k+7).Prime →
      (16*k+15).Prime → (32*k+31).Prime → 1.95 ≤ 5/2 * log k - (a k : ℝ)

/-- A composite base with five prime successors. Only products of two
or three primes can be relevant here, with multiplicity. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 0 → (∀ p : ℕ, p.Prime → a p = 1 + a (p-1)) →
    (∀ n m : ℕ, 1 < n → 1 < m → a (n*m) = a n + a m) →
    ∀ k : ℕ, 1 < k → ¬ k.Prime →
      (¬ ∃ w x y z : ℕ, 1 < w ∧ 1 < x ∧ 1 < y ∧ 1 < z ∧ k = w*x*y*z) →
      (2*k+1).Prime → (4*k+3).Prime → (8*k+7).Prime → (16*k+15).Prime →
      (32*k+31).Prime → 1.95 ≤ 5/2 * log k - (a k : ℝ)

lemma decompose {x : ℕ} (hx : 1 < x) (hp : ¬ x.Prime) :
    ∃ u v, 1 < u ∧ 1 < v ∧ u < x ∧ v < x ∧ x = u*v := by
  obtain ⟨d, ⟨m, rfl⟩, hd, hdlt⟩ := Nat.exists_dvd_of_not_prime2 hx hp
  have hm : 1 < m := by nlinarith
  exact ⟨d, m, hd, hm, hdlt, by nlinarith, rfl⟩

lemma one_mod_three_factor {x : ℕ} (hx : 1 < x) (hp : ¬ x.Prime) (hm : x%3 = 2) :
    ∃ u v, 1 < u ∧ 1 < v ∧ u < x ∧ v < x ∧ x = u*v ∧ u%3 = 1 := by
  obtain ⟨u,v,hu,hv,hux,hvx,rfl⟩ := decompose hx hp
  have hor : u%3 = 1 ∨ v%3 = 1 := by
    rw [Nat.mul_mod] at hm
    have : u%3 < 3 := Nat.mod_lt _ (by decide)
    have : v%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases u%3 <;> interval_cases v%3 <;> norm_num at *
  rcases hor with h | h
  · exact ⟨u,v,hu,hv,hux,hvx,rfl,h⟩
  · exact ⟨v,u,hv,hu,hvx,hux,Nat.mul_comm _ _,h⟩

lemma down {x : ℕ} (hp : x.Prime) (hx : 3 < x) :
    ∃ y : ℕ, 1 < y ∧ x = 2*y+1 := by
  have h := hp.eq_two_or_odd.resolve_left (by omega)
  exact ⟨x/2, by omega, by omega⟩

lemma residue {x : ℕ} (hx : 1 < x) (hp : (2*x+1).Prime) (hq : (4*x+3).Prime) :
    x%3 = 2 := by
  have h : ¬ 3 ∣ 2*x+1 := fun hd => by
    rcases hp.eq_one_or_self_of_dvd _ hd with h|h <;> omega
  have g : ¬ 3 ∣ 4*x+3 := fun hd => by
    rcases hq.eq_one_or_self_of_dvd _ hd with h|h <;> omega
  by_cases hu : x%3 = 0
  · exact (g ⟨4*(x/3)+1, by omega⟩).elim
  by_cases hv : x%3 = 1
  · exact (h ⟨2*(x/3)+1, by omega⟩).elim
  omega

/-- Cost at a prime successor and surplus at primes equal to 1 mod 3. -/
lemma step_deficit {a : ℕ → ℕ} {D : ℕ → ℝ}
    (defD : ∀ x : ℕ, D x = 5/2 * log x - (a x : ℝ))
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p-1))
    (x : ℕ) (hx : 0 < x) (h : (x+1).Prime) :
    D x < D (x+1) + 1 := by
  have hs : log x < log ((x+1 : ℕ) : ℝ) :=
    log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self x)
  rw [defD, defD, hp _ h, Nat.add_sub_cancel]
  push_cast at *
  linarith

set_option maxHeartbeats 1500000 in
lemma small_cases {a : ℕ → ℕ} {D : ℕ → ℝ}
    (defD : ∀ x : ℕ, D x = 5/2 * log x - (a x : ℝ))
    (h1 : a 1 = 0) (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p-1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n*m) = a n + a m) :
    0.732 ≤ D 2 ∧ 0.746 ≤ D 3 ∧ 0.61 ≤ D 5 ∧ 0.83 ≤ D 7 ∧
      0.61 ≤ D 11 ∧ 0.61 ≤ D 23 ∧ 0.61 ≤ D 47 := by
  have a2 : a 2 = 1 := by simpa [h1] using hp 2 (by decide)
  have a3 : a 3 = 2 := by simpa [a2] using hp 3 (by decide)
  have asucc (k : ℕ) (hk : 1 < k) (h : (2*k+1).Prime) :
      a (2*k+1) = 2 + a k := by
    rw [hp _ h, Nat.add_sub_cancel, hm _ _ (by decide) hk, a2]; omega
  have a5 : a 5 = 3 := by simpa [a2] using asucc 2 (by decide) (by decide)
  have a7 : a 7 = 4 := by simpa [a3] using asucc 3 (by decide) (by decide)
  have a11 : a 11 = 5 := by simpa [a5] using asucc 5 (by decide) (by decide)
  have a23 : a 23 = 7 := by simpa [a11] using asucc 11 (by decide) (by decide)
  have a47 : a 47 = 9 := by simpa [a23] using asucc 23 (by decide) (by decide)
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      log x - log y ≤ x / y - 1 := by
    rw [← log_div hx.ne' hy.ne']
    exact log_le_sub_one_of_pos (by positivity)
  have h7 := aux 8 7 (by norm_num) (by norm_num)
  rw [show (8:ℝ) = 2^3 by norm_num, log_pow] at h7
  have L (j : ℕ) (x : ℝ) (hx : 0 < x) :
      log 3 + (j : ℝ)*log 2 - log x ≤ 3*2^j / x - 1 := by
    rw [← log_pow, ← log_mul (by norm_num) (by positivity)]
    exact aux _ x (by positivity) hx
  norm_num [defD,a2,a3,a5,a7,a11,a23,a47]
  norm_num at h7
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linarith [log_two_gt_d9]
  · linarith [log_three_gt_d9]
  · have h := L 1 5 (by norm_num); norm_num at h; linarith [log_two_gt_d9,log_three_gt_d9]
  · linarith [log_two_gt_d9]
  · have h := L 2 11 (by norm_num); norm_num at h; linarith [log_two_gt_d9,log_three_gt_d9]
  · have h := L 3 23 (by norm_num); norm_num at h; linarith [log_two_gt_d9,log_three_gt_d9]
  · have h := L 4 47 (by norm_num); norm_num at h; linarith [log_two_gt_d9,log_three_gt_d9]

set_option maxHeartbeats 2000000 in
/-- The stronger invariant generates a chain of five primes. The fourth
halving uses a congruence argument, since the trivial budget for two
nontrivial factors no longer suffices. -/
theorem main : H1 → H2 → OMA.R_oeis_a064097_R1.H2 := by
  intro hprimebase hcompbase a h1 hp hm
  let D (x : ℕ) : ℝ := 5/2 * log x - (a x : ℝ)
  have defD : ∀ x : ℕ, D x = 5/2 * log x - (a x : ℝ) := fun _ => rfl
  obtain ⟨b2,b3,b5,b7,b11,b23,b47⟩ := small_cases defD h1 hp hm
  have mulD (u v : ℕ) (hu : 1 < u) (hv : 1 < v) : D (u*v) = D u + D v := by
    simp only [defD, hm u v hu hv, Nat.cast_add, Nat.cast_mul,
      log_mul (by positivity : (u : ℝ) ≠ 0) (by positivity : (v : ℝ) ≠ 0)]
    ring
  have lower (n : ℕ) (hn : 1 < n) : 0.61 ≤ D n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra! bad
      have big : 3 < n := by
        by_contra! h
        rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> linarith
      have comp (x : ℕ) (hx : 1 < x) (hxn : x ≤ n) (hc : ¬ x.Prime) :
          1.22 ≤ D x := by
        obtain ⟨u,v,hu,hv,hux,hvx,e⟩ := decompose hx hc
        rw [e, mulD _ _ hu hv]
        linarith only [ih u (by omega) hu, ih v (by omega) hv]
      have loss (x y : ℕ) (hy : 1 < y) (he : x = 2*y+1) (hx : x.Prime) :
          D y < D x + 0.268 := by
        subst x
        have h := step_deficit defD hp (2*y) (by omega) hx
        rw [mulD _ _ (by decide) hy] at h
        linarith only [h,b2]
      have high (u : ℕ) (hu : 1 < u) (hun : u < n) (hu3 : u%3 = 1) :
          u = 7 ∨ 1.08 ≤ D u := by
        by_cases hu7 : u = 7
        · exact Or.inl hu7
        right
        by_cases huP : u.Prime
        · have ho := huP.eq_two_or_odd.resolve_left (by omega)
          have he : u = 6*(u/6)+1 := by omega
          have hu6 : 1 < u/6 := by omega
          have ha := step_deficit defD hp (6*(u/6)) (by omega) (he ▸ huP : (6*(u/6)+1).Prime)
          rw [mulD _ _ (by decide) hu6, ← he] at ha
          have h6 : D 6 = D 2 + D 3 := mulD 2 3 (by decide) (by decide)
          linarith only [h6,ha,ih (u/6) (by omega) hu6,b2,b3]
        · linarith only [comp u hu hun.le huP]
      have pn : n.Prime := by
        by_contra h
        linarith only [comp n hn le_rfl h,bad]
      obtain ⟨s,hs,es⟩ := down pn big
      have ds : D s < 0.878 := by linarith only [loss n s hs es pn,bad]
      have ps : s.Prime := by
        by_contra h
        linarith only [comp s hs (by omega) h,ds]
      have gs : 3 < s := by
        by_contra! h
        rcases (show n = 5 ∨ n = 7 by omega) with rfl | rfl <;> linarith
      obtain ⟨q,hq,eq⟩ := down ps gs
      have dq : D q < 1.146 := by linarith only [loss s q hq eq ps,ds]
      have pq : q.Prime := by
        by_contra h
        linarith only [comp q hq (by omega) h,dq]
      have q3 := residue hq (eq ▸ ps) (by rwa [← show n = 4*q+3 by omega])
      have gq : 3 < q := by
        by_contra! h
        have e : n = 11 := by omega
        rw [e] at bad
        linarith only [bad,b11]
      obtain ⟨r,hr,er⟩ := down pq gq
      have dr : D r < 1.414 := by linarith only [loss q r hr er pq,dq]
      have r3 := residue hr (er ▸ pq) (by rwa [← show s = 4*r+3 by omega])
      have pr : r.Prime := by
        by_contra h
        obtain ⟨u,v,hu,hv,hux,hvx,e,hu3⟩ := one_mod_three_factor hr h r3
        rw [e,mulD _ _ hu hv] at dr
        have hdv := ih v (by omega) hv
        rcases high u hu (by omega) hu3 with rfl | hh
        · linarith only [dr,hdv,b7]
        · linarith only [dr,hdv,hh]
      have gr : 3 < r := by
        by_contra! h
        have e : n = 23 := by omega
        rw [e] at bad
        linarith only [bad,b23]
      obtain ⟨t,ht,et⟩ := down pr gr
      have dt : D t < 1.682 := by linarith only [loss r t ht et pr,dr]
      have t3 := residue ht (et ▸ pr) (by rwa [← show q = 4*t+3 by omega])
      have pt : t.Prime := by
        by_contra h
        obtain ⟨u,v,hu,hv,hux,hvx,e,hu3⟩ := one_mod_three_factor ht h t3
        rcases high u hu (by omega) hu3 with rfl | hh
        · -- The exceptional factor 7 would force 7 to divide 8*t+7.
          have hd : 7 ∣ s := ⟨8*v+1, by omega⟩
          rcases ps.eq_one_or_self_of_dvd 7 hd with h|h <;> omega
        · rw [e,mulD _ _ hu hv] at dt
          linarith only [dt,ih v (by omega) hv,hh]
      have gt : 3 < t := by
        by_contra! h
        have e : n = 47 := by omega
        rw [e] at bad
        linarith only [bad,b47]
      obtain ⟨k,hk,ek⟩ := down pt gt
      have dk : D k < 1.95 := by linarith only [loss t k hk ek pt,dt]
      have c1 : (2*k+1).Prime := ek ▸ pt
      have c2 : (4*k+3).Prime := by rwa [← show r = 4*k+3 by omega]
      have c3 : (8*k+7).Prime := by rwa [← show q = 8*k+7 by omega]
      have c4 : (16*k+15).Prime := by rwa [← show s = 16*k+15 by omega]
      have c5 : (32*k+31).Prime := by rwa [← show n = 32*k+31 by omega]
      by_cases pk : k.Prime
      · exact dk.not_ge (hprimebase a h1 hp hm k pk c1 c2 c3 c4 c5)
      apply dk.not_ge
      refine hcompbase a h1 hp hm k hk pk ?_ c1 c2 c3 c4 c5
      rintro ⟨w,x,y,z,hw,hx,hy,hz,e⟩
      have hwx : 1 < w*x := by nlinarith
      have hwxy : 1 < w*x*y := by nlinarith
      have hA : w*x*y < n := lt_trans (by nlinarith : w*x*y < k) (by omega)
      have hB : w*x < n := lt_trans (by nlinarith : w*x < w*x*y) hA
      have hC : z < k := by nlinarith
      rw [e, mulD _ _ hwxy hz, mulD _ _ hwx hy, mulD _ _ hw hx] at dk
      linarith only [dk,ih w (lt_trans (by nlinarith : w < w*x) hB) hw,
        ih x (lt_trans (by nlinarith : x < w*x) hB) hx,
        ih y (lt_trans (by nlinarith : y < w*x*y) hA) hy,ih z (by omega) hz]
  intro n hn
  have bound := lower n hn
  rw [defD] at bound
  linarith

end OMA.R_oeis_a064097_R1_H2_R2
