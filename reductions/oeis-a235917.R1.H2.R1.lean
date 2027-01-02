import OMAReductions.R_oeis_a235917_R1
import Mathlib

/-!
# Rank obstructions for A235917

For each fixed K, the inputs admitting even the first primality
test at a rank k ≤ K have upper Banach density zero. We use the
pole estimate for the von Mangoldt series in arithmetic progressions
to construct periodic bounds that are uniform in the interval start.
-/

-- Credit: @kumagi
-- Source: https://oeis.org/A235917
namespace OMA.R_oeis_a235917_R1_H2_R1
open Finset Filter Topology
open ArithmeticFunction vonMangoldt
open scoped Classical

/-- Sparse inputs: rank one passes the first test. -/
def H1 : Prop := ∀ n : ℕ, 500 < n →
    let a := 2 + Nat.totient (n-1)/2
    a.Prime →
    (∃ s : ℕ, a^2 = 2*(Nat.nth Nat.Prime (a-1) + s) + 1 ∧ s.Prime ∧
      (Nat.nth Nat.Prime (a-1) + 2*s).Prime) ∨
    ∃ q m d p s : ℕ, 2 < q ∧ q.Prime ∧ 2 < m ∧
      m.totient = 4*d ∧ Nat.primeCounting q + m = n ∧ p = q+2*d ∧ p.Prime ∧
      p^2 = 2*(Nat.nth Nat.Prime (p-1) + s) + 1 ∧ s.Prime ∧
      (Nat.nth Nat.Prime (p-1) + 2*s).Prime

/-- Remaining inputs: a higher rank must work. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → ¬ (2+Nat.totient (n-1)/2).Prime →
    ∃ q m d p s : ℕ, 2 < q ∧ q.Prime ∧ 2 < m ∧
      m.totient = 4*d ∧ Nat.primeCounting q + m = n ∧ p = q+2*d ∧ p.Prime ∧
      p^2 = 2*(Nat.nth Nat.Prime (p-1) + s) + 1 ∧ s.Prime ∧
      (Nat.nth Nat.Prime (p-1) + 2*s).Prime


lemma major {q : ℕ} (a : ZMod q) {x : ℝ} (hx : x ∈ Set.Ioc 1 2) (n : ℕ) :
    ‖(x-1) * (residueClass a n / (n : ℝ)^x)‖ ≤
    ((if n.Prime then 0 else residueClass a n) / n +
      if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) := by
  have ep := sub_pos.mpr hx.1
  have nn := residueClass_nonneg a n
  rw [Real.norm_of_nonneg (by positivity)]
  rcases n.eq_zero_or_pos with rfl|pos
  · simp
  have np : 0 < (n : ℝ) := by exact_mod_cast pos
  by_cases pr : n.Prime
  · by_cases ha : (n : ZMod q) = a
    · simp only [pr,ha,and_self,if_true,zero_div,zero_add]
      have le := residueClass_le a n
      rw [vonMangoldt_apply_prime pr] at le
      have u := (le.trans (Real.log_le_rpow_div np.le ep))
      rw [le_div_iff₀' ep] at u
      rw [← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ (by positivity) np, one_mul]
      apply (mul_le_mul_of_nonneg_right u np.le).trans
      have e := Real.rpow_add np (x-1) 1
      rw [sub_add_cancel,Real.rpow_one] at e
      exact e.ge
    · have eq : residueClass a n = 0 := by simp [residueClass,Set.indicator,ha]
      rw [eq]
      simp [pr,ha]
  · simp only [pr, false_and, if_false, add_zero]
    apply le_trans (mul_le_of_le_one_left (by positivity) (show x-1 ≤ 1 by linarith [hx.2]))
    apply div_le_div_of_nonneg_left nn np
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast pos) hx.1.le

/-- The prime reciprocals in any invertible residue class diverge.
Multiplying by x-1 removes the pole, but would give limit zero
by dominated convergence under the opposite assumption. -/
theorem divergent {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ =>
      if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) := by
  intro h
  let f := fun x : ℝ => fun n : ℕ => (x-1) * (residueClass a n / (n : ℝ)^x)
  have lim (n : ℕ) : Tendsto (fun x => f x n) (𝓝[>] 1) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl|pos
    · simp [f]
    have u : ContinuousAt (fun x => f x n) 1 := by
      unfold f
      have nz : (n : ℝ) ≠ 0 := by positivity
      exact (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (Real.continuousAt_const_rpow nz) (by positivity))
    simpa [f] using (u.continuousWithinAt (s := Set.Ioi 1)).tendsto
  have sumlim : Tendsto (fun x => ∑' n, f x n) (𝓝[>] 1) (𝓝 0) := by
    have S := (summable_residueClass_non_primes_div a).add h
    have w := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : ℝ))
      S lim (by filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
                exact major a hx)
    simpa using w
  obtain ⟨C,H⟩ := LSeries_residueClass_lower_bound ha
  have left : Tendsto (fun x : ℝ => (q.totient : ℝ)⁻¹ - C*(x-1)) (𝓝[>] 1)
      (𝓝 (q.totient : ℝ)⁻¹) := by
    have t : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (q.totient : ℝ)⁻¹)).sub
      ((tendsto_const_nhds (x := C)).mul (t.sub (tendsto_const_nhds (x := (1 : ℝ)))))
  have bad := le_of_tendsto_of_tendsto left sumlim (by
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    dsimp only [f]
    rw [tsum_mul_left,mul_comm (x-1)]
    exact (div_le_iff₀ (sub_pos.mpr hx.1)).mp (by
      rw [sub_div,mul_div_cancel_right₀ C (sub_pos.mpr hx.1).ne']
      exact H hx))
  have : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  exact (show 0 < (q.totient : ℝ)⁻¹ by positivity).not_ge bad


lemma finiteMass {q : ℕ} [NeZero q] (A : ℕ) :
    ∃ T : Finset ℕ, (∀ r ∈ T, Nat.Prime r ∧ q ∣ r-1) ∧
      (A : ℝ) < ∑ r ∈ T, (r : ℝ)⁻¹ := by
  by_contra! h
  apply divergent (isUnit_one (M := ZMod q))
  refine summable_of_sum_le (c := (A : ℝ)) ?_ ?_
  · intro i
    dsimp
    split <;> positivity
  intro s
  rw [← sum_filter]
  apply h
  intro r hr
  obtain ⟨_,pr,e⟩ := mem_filter.mp hr
  have eq : (r : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa
  exact ⟨pr, (Nat.modEq_iff_dvd' pr.one_lt.le).mp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).symm⟩

lemma massBound (T : Finset ℕ) (pr : ∀ r ∈ T, Nat.Prime r) :
    ((∏ r ∈ T, (r-1 : ℕ) : ℕ) : ℝ) * (1 + ∑ r ∈ T, (r : ℝ)⁻¹) ≤
      ((∏ r ∈ T, r : ℕ) : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    have rp := pr r (mem_insert_self _ _)
    have le : 1 ≤ r := rp.one_lt.le
    have pos : 0 < (r : ℝ) := by exact_mod_cast rp.pos
    have u := ih (fun p h => pr _ (mem_insert_of_mem h))
    rw [prod_insert hr,prod_insert hr,sum_insert hr,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub le,Nat.cast_one]
    apply le_trans _ (mul_le_mul_of_nonneg_left u pos.le)
    have small : (r : ℝ) * (r : ℝ)⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
    have s : 0 ≤ ∑ j ∈ S, (j : ℝ)⁻¹ := by positivity
    have v : ((r : ℝ)-1) * (1 + ((r : ℝ)⁻¹ + ∑ j ∈ S, (j : ℝ)⁻¹)) ≤
        (r : ℝ) * (1 + ∑ j ∈ S, (j : ℝ)⁻¹) := by
      linarith [inv_pos.mpr pos]
    rw [mul_comm ((r : ℝ)-1),mul_assoc,mul_left_comm (r : ℝ)]
    exact mul_le_mul_of_nonneg_left v (by positivity)

/-- Simultaneously force the totient ratio down and every prime
factor into the class 1 modulo q. -/
theorem thinModulus (q A : ℕ) (h : 0 < q) :
    ∃ D : ℕ, 0 < D ∧ A * D.totient ≤ D ∧
      ∀ m : ℕ, ¬ D.Coprime m → q ∣ m.totient := by
  have : NeZero q := ⟨h.ne'⟩
  obtain ⟨T,good,mass⟩ := finiteMass (q := q) A
  have pr : ∀ r ∈ T, Nat.Prime r := fun _ h => (good _ h).1
  let D := ∏ r ∈ T, r
  have pos : 0 < D := prod_pos fun _ h => (pr _ h).pos
  have eq : D.totient = ∏ r ∈ T, (r-1) := by
    apply Nat.eq_of_mul_eq_mul_right pos
    have u := Nat.totient_mul_prod_primeFactors D
    rw [show D.primeFactors = T from Nat.primeFactors_prod pr] at u
    exact u.trans (mul_comm _ _)
  refine ⟨D,pos,?_,?_⟩
  · rw [eq,mul_comm]
    have u := (mul_le_mul_of_nonneg_left
      (show (A : ℝ) ≤ 1 + ∑ r ∈ T, (r : ℝ)⁻¹ by linarith)
      (show (0 : ℝ) ≤ (↑(∏ r ∈ T, (r-1 : ℕ)) : ℝ) by positivity)).trans (massBound T pr)
    exact_mod_cast u
  intro m bad
  unfold D at bad
  rw [Nat.coprime_prod_left_iff] at bad
  push Not at bad
  obtain ⟨r,hr,fail⟩ := bad
  have dv := not_not.mp (mt ((pr r hr).coprime_iff_not_dvd.mpr) fail)
  have fac := Nat.totient_dvd_of_dvd dv
  rw [Nat.totient_prime (pr r hr)] at fac
  exact (good r hr).2.trans fac


/-- Count a translate of the reduced residues, uniformly in its start.
The quotient has at most two extra choices at the endpoints. -/
lemma periodic {D : ℕ} (pos : 0 < D) (x L k : ℕ) (A : Finset ℕ)
    (good : ∀ n ∈ A, x ≤ n ∧ n < x+L ∧ k ≤ n ∧ D.Coprime (n-k)) :
    A.card ≤ D.totient * (L/D+2) := by
  let a := (x-k)/D
  let f := fun n : ℕ => ((n-k)%D,(n-k)/D-a)
  let R := (range D).filter (fun t => D.Coprime t)
  have eq : D.totient = R.card := Nat.totient_eq_card_coprime _
  rw [eq, ← card_range (L/D+2), ← card_product]
  apply card_le_card_of_injOn f
  · intro n hn
    obtain ⟨lo,hi,kn,cp⟩ := good n hn
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),?_⟩,?_⟩
    · change D.Coprime ((n-k)%D)
      unfold Nat.Coprime at *
      rwa [Nat.gcd_rec D (n-k), Nat.gcd_comm] at cp
    · change (n-k)/D-a ∈ range (L/D+2)
      rw [mem_range]
      have u := Nat.lt_div_mul_add (a := x-k) pos
      have v := Nat.lt_div_mul_add (a := L) pos
      have h : (n-k)/D < a + L/D + 2 := by
        rw [Nat.div_lt_iff_lt_mul pos,add_mul,add_mul]
        unfold a
        omega
      have nn : 0 ≤ L/D := Nat.zero_le _
      omega
  · intro n hn m hm same
    obtain ⟨ln,_,kn,_⟩ := good n hn
    obtain ⟨lm,_,km,_⟩ := good m hm
    obtain ⟨r,q⟩ := Prod.mk.inj same
    have an : a ≤ (n-k)/D := Nat.div_le_div_right (by omega)
    have am : a ≤ (m-k)/D := Nat.div_le_div_right (by omega)
    have d : (n-k)/D = (m-k)/D := by omega
    have e := Nat.mod_add_div (n-k) D
    rw [r,d,Nat.mod_add_div] at e
    omega

lemma necessary {D K k n : ℕ}
    (force : ∀ m : ℕ, ¬ D.Coprime m → (2 * ∏ i ∈ Icc 1 K, Nat.nth Nat.Prime (i-1)) ∣ m.totient)
    (hk : k ∈ Icc 1 K) (hn : k < n-2)
    (prime : (Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)/2).Prime) :
    D.Coprime (n-k) := by
  by_contra bad
  let q := Nat.nth Nat.Prime (k-1)
  have pq : q.Prime := Nat.prime_nth_prime _
  have d : q ∣ ∏ i ∈ Icc 1 K, Nat.nth Nat.Prime (i-1) := dvd_prod_of_mem _ hk
  obtain ⟨r,e⟩ := (Nat.mul_dvd_mul_left 2 d).trans (force (n-k) bad)
  have div : q ∣ Nat.totient (n-k)/2 := by
    rw [e,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have pp := Nat.totient_pos.mpr (show 0 < n-k by omega)
  obtain ⟨t,ht⟩ := Nat.totient_even (show 2 < n-k by omega)
  have := pq.one_lt
  change (q + Nat.totient (n-k)/2).Prime at prime
  rcases prime.eq_one_or_self_of_dvd q (dvd_add (dvd_refl _) div) with z|z <;> omega


/-- Uniform zero density: even counting the first prime condition alone,
any bounded family of ranks serves at most 1/C of every sufficiently
long interval, with a threshold independent of its location. -/
theorem density (K C : ℕ) : ∃ D : ℕ, 0 < D ∧ ∀ x L : ℕ, D ≤ L →
    C * ((Ico x (x+L)).filter (fun n => ∃ k ∈ Icc 1 K, k < n-2 ∧
      (Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)/2).Prime)).card ≤ L := by
  have pos : 0 < 2 * ∏ i ∈ Icc 1 K, Nat.nth Nat.Prime (i-1) :=
    Nat.mul_pos (by decide) (prod_pos fun i _ => (Nat.prime_nth_prime _).pos)
  obtain ⟨D,hD,thin,force⟩ := thinModulus _ (3*C*K) pos
  refine ⟨D,hD,?_⟩
  intro x L long
  let W := fun k => (Ico x (x+L)).filter (fun n => k < n-2 ∧
    (Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)/2).Prime)
  let B := Icc 1 K
  apply le_trans (Nat.mul_le_mul_left C (card_le_card
    (t := B.biUnion W) ?_))
  · apply le_trans (Nat.mul_le_mul_left C (card_biUnion_le))
    have est : ∀ k ∈ B, (W k).card ≤ D.totient * (L/D+2) := by
      intro k hk
      apply periodic hD x L k
      intro n hn
      obtain ⟨win,lo,pr⟩ := mem_filter.mp hn
      obtain ⟨l,u⟩ := mem_Ico.mp win
      exact ⟨l,u,by omega,necessary force hk lo pr⟩
    apply le_trans (Nat.mul_le_mul_left C (sum_le_sum est))
    rw [sum_const, smul_eq_mul, show B.card = K by simp [B,Nat.card_Icc]]
    have one : 1 ≤ L/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa)
    calc
      _ ≤ C * (K * (D.totient * (3*(L/D)))) := by gcongr; omega
      _ = (3*C*K*D.totient) * (L/D) := by ring
      _ ≤ D * (L/D) := Nat.mul_le_mul_right _ thin
      _ ≤ L := Nat.mul_div_le _ _
  · intro n hn
    obtain ⟨win,k,hk,lo,pr⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨win,lo,pr⟩⟩


lemma center {p : ℕ} (hp : p.Prime) (gt : 2 < p) (P : ℕ) :
    (p^2 - 1 - P).Prime ∧ ((p^2-1)/2 - P).Prime ↔
    ∃ s : ℕ, p^2 = 2*(P+s)+1 ∧ s.Prime ∧ (P+2*s).Prime := by
  obtain ⟨r,e⟩ := hp.odd_of_ne_two gt.ne'
  have odd : p^2 = 2*(2*r^2+2*r)+1 := by rw [e]; ring
  constructor
  · rintro ⟨h₁,h₂⟩
    have := h₂.pos
    exact ⟨_,by omega,h₂,by rwa [show P+2*((p^2-1)/2-P) = p^2-1-P by omega]⟩
  rintro ⟨s,e,hs,ht⟩
  rw [show p^2-1-P = P+2*s by omega,show (p^2-1)/2-P = s by omega]
  exact ⟨ht,hs⟩

lemma first {n k p : ℕ} (lo : 0 < k) (hi : k < n-2)
    (e : p = Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)/2) :
    2 < p ∧ (1 < k → k < p) := by
  have r := Nat.add_two_le_nth_prime (k-1)
  have u := Nat.totient_pos.mpr (show 0 < n-k by omega)
  obtain ⟨j,hj⟩ := Nat.totient_even (show 2 < n-k by omega)
  omega

/-- Away from rank one, the exact 4-divisibility condition on
the totient can be imposed before the two further prime tests. -/
theorem higher (n : ℕ) :
    (∃ k p : ℕ, 1 < k ∧ k < n-2 ∧
      p = Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)/2 ∧ p.Prime ∧
      (p^2-1-Nat.nth Nat.Prime (p-1)).Prime ∧
      ((p^2-1)/2-Nat.nth Nat.Prime (p-1)).Prime) ↔
    ∃ q m d p s : ℕ, 2 < q ∧ q.Prime ∧ 2 < m ∧
      m.totient = 4*d ∧ Nat.primeCounting q + m = n ∧ p = q+2*d ∧ p.Prime ∧
      p^2 = 2*(Nat.nth Nat.Prime (p-1) + s) + 1 ∧ s.Prime ∧
      (Nat.nth Nat.Prime (p-1) + 2*s).Prime := by
  constructor
  · rintro ⟨k,p,hk,hi,e,hp,tail⟩
    have gt := (first (by omega) hi e).1
    have hq := Nat.prime_nth_prime (k-1)
    have qlo : 2 < Nat.nth Nat.Prime (k-1) := by
      have := Nat.add_two_le_nth_prime (k-1)
      omega
    obtain ⟨s,cs⟩ := (center hp gt _).mp tail
    have rank : Nat.primeCounting (Nat.nth Nat.Prime (k-1)) = k := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ,if_pos hq,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
      omega
    have qodd := Nat.odd_iff.mp (hq.odd_of_ne_two qlo.ne')
    have podd := Nat.odd_iff.mp (hp.odd_of_ne_two gt.ne')
    obtain ⟨t,ht⟩ := Nat.totient_even (show 2 < n-k by omega)
    exact ⟨_,n-k,t/2,p,s,qlo,hq,by omega,by omega,by omega,by omega,hp,cs⟩
  rintro ⟨q,m,d,p,s,qlo,hq,hm,tot,eq,r,hp,cs⟩
  have rank : Nat.primeCounting q = Nat.count Nat.Prime q + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ,if_pos hq]
  have inv : Nat.nth Nat.Prime (Nat.primeCounting q - 1) = q := by
    rw [rank,Nat.add_sub_cancel,Nat.nth_count hq]
  have hk : 1 < Nat.primeCounting q := by
    by_contra! h
    rw [show Nat.primeCounting q - 1 = 0 by omega,Nat.nth_prime_zero_eq_two] at inv
    omega
  refine ⟨Nat.primeCounting q,p,hk,by omega,?_,hp,
    (center hp (by omega) _).mpr ⟨s,cs⟩⟩
  rw [inv,show n-Nat.primeCounting q = m by omega,tot]
  omega


theorem main : H1 → H2 → OMA.R_oeis_a235917_R1.H2 := by
  intro sparse dense n hn
  have lift : (∃ q m d p s : ℕ, 2 < q ∧ q.Prime ∧ 2 < m ∧
      m.totient = 4*d ∧ Nat.primeCounting q + m = n ∧ p = q+2*d ∧ p.Prime ∧
      p^2 = 2*(Nat.nth Nat.Prime (p-1) + s) + 1 ∧ s.Prime ∧
      (Nat.nth Nat.Prime (p-1) + 2*s).Prime) →
      ∃ k p : ℕ, 0 < k ∧ k < n-2 ∧
        p = Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)/2 ∧ p.Prime ∧
        (p^2-1-Nat.nth Nat.Prime (p-1)).Prime ∧
        ((p^2-1)/2-Nat.nth Nat.Prime (p-1)).Prime := by
    intro u
    obtain ⟨k,p,hk,rest⟩ := (higher n).mpr u
    exact ⟨k,p,by omega,rest⟩
  by_cases h : (2 + Nat.totient (n-1)/2).Prime
  · rcases sparse n hn h with u|u
    · have eq : 2 + Nat.totient (n-1)/2 =
          Nat.nth Nat.Prime (1-1) + Nat.totient (n-1)/2 := by simp
      have gt := (first (by decide) (by omega : 1 < n-2) eq).1
      exact ⟨1,_,by decide,by omega,eq,h,(center h gt _).mpr u⟩
    exact lift u
  exact lift (dense n hn h)

theorem equivalence : OMA.R_oeis_a235917_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨?_,fun h => main h.1 h.2⟩
  intro all
  constructor
  · intro n hn a ha
    obtain ⟨k,p,hk,hi,e,pr,tail⟩ := all n hn
    rcases (show 1 ≤ k from hk).eq_or_lt with eq|lt
    · subst k
      have ep : p = a := by simpa [a] using e
      have gt := (first hk hi e).1
      left
      rw [← ep]
      exact (center pr gt _).mp tail
    exact Or.inr ((higher n).mp ⟨k,p,lt,hi,e,pr,tail⟩)
  intro n hn no
  obtain ⟨k,p,hk,hi,e,pr,tail⟩ := all n hn
  have lt : 1 < k := by
    by_contra! le
    rw [show k-1 = 0 by omega, Nat.nth_prime_zero_eq_two,show k = 1 by omega] at e
    exact no (e ▸ pr)
  exact (higher n).mp ⟨k,p,lt,hi,e,pr,tail⟩

/-- Every sufficiently long interval has an input escaping all ranks
up to K. No hypothesis on the conjecture is used. -/
theorem escape (K : ℕ) : ∃ D : ℕ, 0 < D ∧ ∀ x : ℕ,
    ∃ n ∈ Ico x (x+D), ∀ k ∈ Icc 1 K, k < n-2 →
      ¬ (Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)/2).Prime := by
  obtain ⟨D,pos,bound⟩ := density K 2
  refine ⟨D,pos,?_⟩
  intro x
  by_contra! bad
  have u := bound x D le_rfl
  rw [filter_true_of_mem (fun n hn => by
    obtain ⟨k,hk,hi,pr⟩ := bad n hn
    exact ⟨k,hk,hi,pr⟩), Nat.card_Ico] at u
  omega

/-- Even just the large part of the split implies the infinitude
consequence mentioned in the OEIS entry. -/
theorem infinitelyMany (h : H2) :
    Set.Infinite {p : ℕ | p.Prime ∧ (p^2-1-Nat.nth Nat.Prime (p-1)).Prime ∧
      ((p^2-1)/2-Nat.nth Nat.Prime (p-1)).Prime} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨D,_,skip⟩ := escape (B+1)
  obtain ⟨n,win,avoid⟩ := skip 501
  have hn : 500 < n := (mem_Ico.mp win).1
  have no : ¬ (2 + Nat.totient (n-1)/2).Prime := by
    simpa using avoid 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩) (by omega)
  obtain ⟨k,p,hk,hi,e,pr,tail⟩ := (higher n).mpr (h n hn no)
  have high : B+1 < k := by
    by_contra! le
    exact avoid k (mem_Icc.mpr ⟨by omega,le⟩) hi (e ▸ pr)
  have := (first (by omega) hi e).2 hk
  exact ⟨p,⟨pr,tail⟩,by omega⟩


/-- A uniform divisibility theorem independent of A235917. For any
positive q, the exceptional inputs with q not dividing φ have upper
Banach density zero. -/
theorem totientDensity {q : ℕ} (hq : 0 < q) (C : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ x L : ℕ, D ≤ L →
      C * ((Ico x (x+L)).filter (fun n => ¬ q ∣ n.totient)).card ≤ L := by
  obtain ⟨D,hD,thin,force⟩ := thinModulus _ (3*C) hq
  refine ⟨D,hD,?_⟩
  intro x L long
  apply le_trans (Nat.mul_le_mul_left C (periodic hD x L 0 _ ?_))
  · have one : 1 ≤ L/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa)
    calc
      _ ≤ C * (D.totient * (3*(L/D))) := by gcongr; omega
      _ = (3*C*D.totient) * (L/D) := by ring
      _ ≤ D * (L/D) := Nat.mul_le_mul_right _ thin
      _ ≤ L := Nat.mul_div_le _ _
  intro n hn
  obtain ⟨win,fail⟩ := mem_filter.mp hn
  obtain ⟨l,u⟩ := mem_Ico.mp win
  exact ⟨l,u,Nat.zero_le _,not_not.mp (mt (force n) fail)⟩

/-- The second hypothesis alone gives full solutions beyond any
prescribed rank on a set of uniform density one. -/
theorem almostAll (h : H2) (K C : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ x L : ℕ, 500 < x → D ≤ L →
      C * ((Ico x (x+L)).filter (fun n => ¬ ∃ k p : ℕ, K < k ∧ k < n-2 ∧
        p = Nat.nth Nat.Prime (k-1) + Nat.totient (n-k)/2 ∧ p.Prime ∧
        (p^2-1-Nat.nth Nat.Prime (p-1)).Prime ∧
        ((p^2-1)/2-Nat.nth Nat.Prime (p-1)).Prime)).card ≤ L := by
  obtain ⟨D,pos,bound⟩ := density (K+1) C
  refine ⟨D,pos,?_⟩
  intro x L hx long
  apply le_trans _ (bound x L long)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨win,fail⟩ := mem_filter.mp hn
  have lo := hx.trans_le (mem_Ico.mp win).1
  refine mem_filter.mpr ⟨win,?_⟩
  by_cases firstHit : (2+Nat.totient (n-1)/2).Prime
  · exact ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by omega,by simpa⟩
  obtain ⟨k,p,hk,hi,e,pr,tail⟩ := (higher n).mpr (h n lo firstHit)
  have le : k ≤ K := le_of_not_gt (fun gt => fail ⟨k,p,gt,hi,e,pr,tail⟩)
  exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,hi,e ▸ pr⟩

end OMA.R_oeis_a235917_R1_H2_R1

