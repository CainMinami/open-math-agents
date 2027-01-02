import OMAReductions.R_oeis_a232353_R1
import Mathlib

/-!
# A232353: uniform rank bounds and an inverse totient cover

The finite band asks for a uniform rank cap. No fixed cap can work on
an infinite tail. We give progressions of arbitrarily long blocks
that defeat any such cap and express the remaining cover through
the prime supports of m.

The finite bounds are suggested by the OEIS table and an independent
search. H1 remains a separate finite certification task.
-/

-- Credit: @kumagi
-- Source: https://oeis.org/A232353
namespace OMA.R_oeis_a232353_R1_H2_R1
open Finset

def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 5000 →
    ∃ k m p : ℕ, 0 < k ∧ k ≤ 160 ∧ 0 < m ∧ k + m = n ∧
      p = Nat.nth Nat.Prime (k - 1) + Nat.totient m ∧ p ≤ 4357 ∧ p.Prime ∧
      (p * (p + 1) - Nat.nth Nat.Prime (p - 1)).Prime

def H2 : Prop := ∀ n : ℕ, 5000 < n →
    ∃ (q p u : ℕ) (T : Finset ℕ), q.Prime ∧ p.Prime ∧
      (p * (p+1) - Nat.nth Nat.Prime (p-1)).Prime ∧
      0 < u ∧ (∀ r ∈ T, Nat.Prime r) ∧ u.primeFactors ⊆ T ∧
      n = Nat.primeCounting q + u * ∏ r ∈ T, r ∧
      p = q + u * ∏ r ∈ T, (r-1)


/-- In any prescribed progression, one can impose a common divisor on
an entire block of consecutive totients, on a subprogression. -/
theorem totientBlock (M d a L : ℕ) (hM : 0 < M) (hd : 0 < d) :
    ∃ D b : ℕ, 0 < D ∧ ∀ x : ℕ, x ≡ b [MOD D] →
      x ≡ a [MOD d] ∧ ∀ i < L, M ∣ Nat.totient (x+i) := by
  induction L with
  | zero => exact ⟨d,a,hd,fun _ e => ⟨e,by simp⟩⟩
  | succ L ih =>
    obtain ⟨D,b,hD,old⟩ := ih
    obtain ⟨r,pr,gt,one⟩ := Nat.exists_prime_gt_modEq_one (D+L) hM.ne'
    have cop : r.Coprime D :=
      pr.coprime_iff_not_dvd.mpr (fun e => (by have := Nat.le_of_dvd hD e; omega))
    obtain ⟨u,hu,hb⟩ := Nat.chineseRemainder cop (r-L) b
    refine ⟨r*D,u,Nat.mul_pos pr.pos hD,?_⟩
    intro x hx
    obtain ⟨ha,prev⟩ := old x ((hx.of_dvd (dvd_mul_left D r)).trans hb)
    refine ⟨ha,?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · have eq := ((hx.of_dvd (dvd_mul_right r D)).trans hu).add_right i
      rw [Nat.sub_add_cancel (show i ≤ r by omega)] at eq
      have div := (eq.dvd_iff (dvd_refl r)).mpr (dvd_refl r)
      apply dvd_trans _ (Nat.totient_dvd_of_dvd div)
      rw [Nat.totient_prime pr]
      exact (Nat.modEq_iff_dvd' pr.one_lt.le).mp one.symm
    · exact prev _ lt

/-- All ranks up to K fail simultaneously, on arbitrarily long
blocks. Even the first primality requirement is impossible there.
The starts form a progression in any requested residue class. -/
theorem obstruction (K L d a B : ℕ) (hd : 0 < d) :
    ∃ A D : ℕ, B < A ∧ 0 < D ∧ ∀ t : ℕ,
      A + t*D ≡ a [MOD d] ∧ ∀ i < L, ∀ k : ℕ, 0 < k → k ≤ K →
      ¬ (Nat.nth Nat.Prime (k-1) + Nat.totient (A+t*D+i-k)).Prime := by
  let M := ∏ j ∈ Icc 1 K, Nat.nth Nat.Prime (j-1)
  have pos : 0 < M := prod_pos fun _ _ => (Nat.prime_nth_prime _).pos
  obtain ⟨D,b,hD,blocks⟩ := totientBlock M d (a+(d-1)*K) (K+L) pos hd
  let y := b+(B+1)*D
  have big : B < y := by
    have : B+1 ≤ (B+1)*D := Nat.le_mul_of_pos_right _ hD
    unfold y
    omega
  refine ⟨y+K,D,by omega,hD,?_⟩
  intro t
  have modD : y+t*D ≡ b [MOD D] := by
    unfold y Nat.ModEq
    simp [Nat.add_mod]
  obtain ⟨res,hw⟩ := blocks _ modD
  constructor
  · rw [add_right_comm]
    have e := res.add_right K
    rw [add_assoc a, ← Nat.succ_mul, show (d-1).succ = d by omega] at e
    exact e.trans (by simp [Nat.ModEq, Nat.add_mod])
  intro i hi k hk le
  let q := Nat.nth Nat.Prime (k-1)
  have pq : q.Prime := Nat.prime_nth_prime _
  have dv : q ∣ M := dvd_prod_of_mem _ (mem_Icc.mpr ⟨hk,le⟩)
  have e : y+K+t*D+i-k = y+t*D+(K+i-k) := by omega
  rw [e]
  have dvd := dv.trans (hw (K+i-k) (by omega))
  have hp := Nat.totient_pos.mpr (show 0 < y+t*D+(K+i-k) by omega)
  intro bad
  have eq := bad.eq_one_or_self_of_dvd q (dvd_add (dvd_refl _) dvd)
  have := pq.one_lt
  change q = 1 ∨ q = q + _ at eq
  omega


lemma rank {q : ℕ} (h : q.Prime) :
    Nat.primeCounting q = Nat.count Nat.Prime q + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos h]

lemma inverse {k : ℕ} (h : 0 < k) :
    Nat.primeCounting (Nat.nth Nat.Prime (k-1)) = k := by
  rw [rank (Nat.prime_nth_prime _), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

/-- For fixed output p the entire set of represented integers is a
union of translates of inverse totient fibers. -/
theorem translate (p n : ℕ) :
    (∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      p = Nat.nth Nat.Prime (k-1) + m.totient) ↔
    ∃ m : ℕ, 0 < m ∧ m.totient < p ∧ (p-m.totient).Prime ∧
      m + Nat.primeCounting (p-m.totient) = n := by
  constructor
  · rintro ⟨k,m,hk,hm,rfl,rfl⟩
    have h := Nat.prime_nth_prime (k-1)
    refine ⟨m,hm,by have := h.pos; omega,?_⟩
    rw [Nat.add_sub_cancel,inverse hk]
    exact ⟨h,add_comm _ _⟩
  rintro ⟨m,hm,lt,hq,e⟩
  refine ⟨Nat.primeCounting (p-m.totient),m,by rw [rank hq]; omega,hm,
    (add_comm _ _).trans e,?_⟩
  rw [rank hq,Nat.add_sub_cancel,Nat.nth_count hq,Nat.sub_add_cancel lt.le]



/-- For a fixed support T the two increments are linear in u. -/
lemma fromSupport {T : Finset ℕ} {u : ℕ} (hu : 0 < u) (pr : ∀ r ∈ T, Nat.Prime r)
    (sub : u.primeFactors ⊆ T) :
    let m := u * ∏ r ∈ T, r
    0 < m ∧ m.primeFactors = T ∧ m.totient = u * ∏ r ∈ T, (r-1) := by
  let R := ∏ r ∈ T, r
  have pos : 0 < R := prod_pos fun r hr => (pr r hr).pos
  have eq : (u*R).primeFactors = T := by
    rw [Nat.primeFactors_mul hu.ne' pos.ne',show R.primeFactors = T from
      Nat.primeFactors_prod pr,Finset.union_eq_right.mpr sub]
  refine ⟨Nat.mul_pos hu pos,eq,?_⟩
  apply Nat.eq_of_mul_eq_mul_right pos
  have h := Nat.totient_mul_prod_primeFactors (u*R)
  rw [eq] at h
  change (u*R).totient * (∏ r ∈ T, r) = (u * ∏ r ∈ T, (r-1))*R
  rw [h]
  ring

lemma toSupport {m : ℕ} (hm : 0 < m) :
    ∃ u : ℕ, 0 < u ∧ u.primeFactors ⊆ m.primeFactors ∧
      m = u * ∏ r ∈ m.primeFactors, r ∧ m.totient = u * ∏ r ∈ m.primeFactors, (r-1) := by
  let R := ∏ r ∈ m.primeFactors, r
  let u := m / R
  have e : u*R = m := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  have pu : 0 < u := Nat.pos_of_mul_pos_right (e.symm ▸ hm : 0 < u*R)
  have sub : u.primeFactors ⊆ m.primeFactors := by
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans ⟨R,e.symm⟩,hm.ne'⟩
  have pr : ∀ r ∈ m.primeFactors, Nat.Prime r := fun _ hr => Nat.prime_of_mem_primeFactors hr
  refine ⟨u,pu,sub,e.symm,?_⟩
  exact (congrArg Nat.totient e.symm).trans (fromSupport pu pr sub).2.2

lemma unpack (h : H2) (n : ℕ) (hn : 5000 < n) :
    ∃ k m p : ℕ, 0 < k ∧ 0 < m ∧ k+m=n ∧
      p = Nat.nth Nat.Prime (k-1) + m.totient ∧ p.Prime ∧
      (p*(p+1) - Nat.nth Nat.Prime (p-1)).Prime := by
  obtain ⟨q,p,u,T,hq,hp,hs,hu,pr,sub,e,r⟩ := h n hn
  obtain ⟨hm,_,val⟩ := fromSupport hu pr sub
  refine ⟨Nat.primeCounting q,_,p,by rw [rank hq]; omega,hm,e.symm,?_,hp,hs⟩
  rw [rank hq,Nat.add_sub_cancel,Nat.nth_count hq,val,r]

theorem main : H1 → H2 → OMA.R_oeis_a232353_R1.H2 := by
  intro small cover n lo
  by_cases hn : n ≤ 5000
  · obtain ⟨k,m,p,hk,_,hm,e,r,_,hp,hs⟩ := small n lo hn
    exact ⟨k,m,p,hk,hm,e,r,hp,hs⟩
  exact unpack cover n (by omega)

theorem necessary (tail : OMA.R_oeis_a232353_R1.H2) : H2 := by
  intro n h
  obtain ⟨k,m,p,hk,hm,e,r,hp,hs⟩ := tail n (by omega)
  obtain ⟨u,hu,sub,val,ph⟩ := toSupport hm
  refine ⟨Nat.nth Nat.Prime (k-1),p,u,m.primeFactors,Nat.prime_nth_prime _,hp,hs,
    hu,fun _ hr => Nat.prime_of_mem_primeFactors hr,sub,?_,?_⟩
  · rw [inverse hk,← val,e]
  · rw [← ph,r]


/-- If the tail cover holds, then for every rank budget and block
length, all solutions in infinitely many such blocks must use higher
ranks. Thus the phenomenon concerns existence and all witnesses. -/
theorem forced (h : H2) (K L d a B : ℕ) (hd : 0 < d) :
    ∃ A D : ℕ, B < A ∧ 0 < D ∧ ∀ t : ℕ,
      A+t*D ≡ a [MOD d] ∧ ∀ i < L,
      (∃ k m p : ℕ, K < k ∧ 0 < m ∧ k + m = A+t*D+i ∧
        p = Nat.nth Nat.Prime (k-1) + m.totient ∧ p.Prime ∧
        (p*(p+1) - Nat.nth Nat.Prime (p-1)).Prime) ∧
      ∀ k m : ℕ, 0 < k → k+m = A+t*D+i →
        (Nat.nth Nat.Prime (k-1) + m.totient).Prime → K < k := by
  obtain ⟨A,D,lo,pos,block⟩ := obstruction K L d a (max 5000 B) hd
  refine ⟨A,D,by omega,pos,?_⟩
  intro t
  obtain ⟨res,bad⟩ := block t
  refine ⟨res,?_⟩
  intro i hi
  have high : ∀ k m : ℕ, 0 < k → k+m = A+t*D+i →
      (Nat.nth Nat.Prime (k-1) + m.totient).Prime → K < k := by
    intro k m hk he prime
    by_contra! le
    have no := bad i hi k hk le
    rw [show A+t*D+i-k = m by omega] at no
    exact no prime
  obtain ⟨k,m,p,hk,hm,e,r,hp,hs⟩ := unpack h (A+t*D+i) (by omega)
  exact ⟨⟨k,m,p,high k m hk e (r ▸ hp),hm,e,r,hp,hs⟩,high⟩


/-- For a single bad input we can bound the waiting time by the
square of the product of the first K primes, with no auxiliary primes. -/
theorem shortWait (B K : ℕ) (hB : K ≤ B) :
    ∃ n : ℕ, B < n ∧ n ≤ B + (∏ i ∈ range K, Nat.nth Nat.Prime i)^2 ∧
      ∀ k : ℕ, 0 < k → k ≤ K →
        ¬ (Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)).Prime := by
  let s := fun i => (Nat.nth Nat.Prime i)^2
  let a := fun i => i+1+(s i - (B+1) % s i)
  have pos : ∀ i, 0 < s i := fun i => pow_pos (Nat.prime_nth_prime i).pos _
  have nz : ∀ i ∈ range K, s i ≠ 0 := fun i _ => (pos i).ne'
  have cp : Set.Pairwise (↑(range K) : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro i _ j _ ne
    exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes
      (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).mpr
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne ne))
  let r := Nat.chineseRemainderOfFinset a s (range K) nz cp
  have bound : r.val < (∏ i ∈ range K, Nat.nth Nat.Prime i)^2 := by
    rw [← prod_pow]
    exact Nat.chineseRemainderOfFinset_lt_prod a s nz cp
  refine ⟨B+1+r.val,by omega,by omega,?_⟩
  rintro (_|i) hk hi
  · omega
  let q := Nat.nth Nat.Prime i
  have pr : q.Prime := Nat.prime_nth_prime i
  have eq : B+1+r.val ≡ i+1 [MOD s i] := by
    have h : B+1 ≡ (B+1)%s i [MOD s i] := by simp [Nat.ModEq]
    apply (h.add (r.property i (mem_range.mpr hi))).trans
    have step : (B+1)%s i + a i = i+1+s i := by
      have := Nat.mod_lt (B+1) (pos i)
      unfold a
      omega
    rw [step]
    simp [Nat.ModEq]
  have dv : q^2 ∣ B+1+r.val-(i+1) :=
    (Nat.modEq_iff_dvd' (by omega : i+1 ≤ B+1+r.val)).mp eq.symm
  have phi := Nat.totient_dvd_of_dvd dv
  rw [Nat.totient_prime_pow_succ pr 1,pow_one] at phi
  have qd := (dvd_mul_right q (q-1)).trans phi
  have hp := Nat.totient_pos.mpr (show 0 < B+1+r.val-(i+1) by omega)
  change ¬ (q + Nat.totient (B+1+r.val-(i+1))).Prime
  intro bad
  have := pr.one_lt
  rcases bad.eq_one_or_self_of_dvd q (dvd_add (dvd_refl _) qd) with e|e <;> omega

end OMA.R_oeis_a232353_R1_H2_R1

