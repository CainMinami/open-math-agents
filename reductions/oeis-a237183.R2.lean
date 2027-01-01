import OMAStatements.S_oeis_a237183

/-!
# From bounded gaps in a Goldbach-type problem to A237183

-- Credit: @djinyus
-- Source: https://oeis.org/A237183
-- Source: https://oeis.org/A237168
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/432458
-- Credit: @djinyus (least-factor method)

A term p of A237183 is used in the representation 2m+1 = 2p+q
with q prime. We need only bounded gaps in the representable m.
For any cutoff B the factorial construction gives an arithmetic
progression of entire blocks on which no p ≤ B can work.

For each m sift both neighbors of the totient up to their cube
roots. Their Liouville signs now distinguish primes from products
of two primes. We ask for a strict negative bias for the lower
neighbor and a weak negative bias for the upper neighbor. The
block lengths can differ. The two biases remain conjectural.
-/

namespace OMA.R_oeis_a237183_R2
open Finset ArithmeticFunction OMA.S_oeis_a237183

theorem excluded {B L t i p : ℕ} (ht : 0 < t) (hi : i < L) (hp : p ≤ B) :
    ¬ Nat.Prime (2*((2*(B+L)+1).factorial*t+B+1+i)+1-2*p) := by
  let d := 2*(B+1+i-p)+1
  let F := (2*(B+L)+1).factorial
  have large : 3 ≤ d := by dsimp [d]; omega
  have small : d ≤ 2*(B+L)+1 := by dsimp [d]; omega
  have dv : d ∣ F := Nat.dvd_factorial (by omega) small
  have e : 2*(F*t+B+1+i)+1-2*p = 2*(F*t)+d := by dsimp [d]; omega
  change ¬ Nat.Prime (2*(F*t+B+1+i)+1-2*p)
  rw [e]
  intro pr
  have pd : d ∣ 2*(F*t)+d :=
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dv _) _) (dvd_refl _)
  have pos := Nat.mul_pos (show 0 < F from Nat.factorial_pos _) ht
  rcases pr.eq_one_or_self_of_dvd _ pd with h|h <;> omega

/-- This transfer works for any prescribed set of admissible p. -/
theorem bounded_gaps {T : Set ℕ} {N L : ℕ}
    (h : ∀ b : ℕ, N ≤ b → ∃ i < L, ∃ p ∈ T, (2*(b+i)+1-2*p).Prime) :
    T.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let t := N+1
  let F := (2*(B+L)+1).factorial
  have big : t ≤ F*t := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  obtain ⟨i,hi,p,hp,pr⟩ := h (F*t+B+1) (by dsimp [t] at *; omega)
  exact ⟨p,hp,lt_of_not_ge (fun e => excluded (t := t) (by dsimp [t]; omega) hi e pr)⟩

/-- Averaging over a rectangle of translates works even if the two
sign estimates have unrelated lengths. -/
lemma overlap {a b : ℕ → ℤ} {s K L : ℕ} (pos : 0 < L)
    (left : ∀ t ≥ s, (∑ i ∈ range K, a (t+i)) < 0)
    (right : ∀ t ≥ s, (∑ j ∈ range L, b (t+j)) ≤ 0) :
    ∃ r < K+L, a (s+r)+b (s+r) < 0 := by
  by_contra! h
  have cmp : (∑ j ∈ range L, ∑ i ∈ range K, a (s+j+i)) <
      ∑ j ∈ range L, (0 : ℤ) :=
    sum_lt_sum_of_nonempty ⟨0,mem_range.mpr pos⟩ fun j _ => left _ (by omega)
  have weak : (∑ i ∈ range K, ∑ j ∈ range L, b (s+i+j)) ≤
      ∑ i ∈ range K, (0 : ℤ) := sum_le_sum fun i _ => right _ (by omega)
  rw [sum_comm] at weak
  have joint : 0 ≤ ∑ j ∈ range L, ∑ i ∈ range K, (a (s+j+i) + b (s+i+j)) := by
    refine sum_nonneg fun j hj => sum_nonneg fun i hi => ?_
    have z := h (i+j) (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj))
    rw [show s+j+i = s+(i+j) by omega,add_assoc]
    exact z
  simp_rw [sum_add_distrib] at joint
  simp only [sum_const_zero] at cmp weak
  omega

theorem semiprime {r : ℕ} (hr : 1 < r) (hs : r < r.minFac^3)
    (hn : ¬r.Prime) : ∃ p t : ℕ, p.Prime ∧ t.Prime ∧ r = p*t := by
  have hp := Nat.minFac_prime hr.ne'
  obtain ⟨t,ht⟩ := Nat.minFac_dvd r
  have ht0 : t ≠ 0 := by
    intro he
    rw [he,mul_zero] at ht
    omega
  have ht1 : t ≠ 1 := by
    intro he
    rw [he,mul_one] at ht
    exact hn (Nat.prime_def_minFac.mpr ⟨hr,ht.symm⟩)
  refine ⟨_,t,hp,?_,ht⟩
  by_contra hc
  have hdiv : t.minFac ∣ r := (Nat.minFac_dvd t).trans
    (show t ∣ r by rw [ht]; exact dvd_mul_left _ _)
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime ht1).two_le hdiv
  have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self
    (Nat.pos_of_ne_zero ht0) hc)
  exact hs.not_ge (calc
    r.minFac^3 = r.minFac * r.minFac^2 := by ring
    _ ≤ r.minFac*t := Nat.mul_le_mul_left _ hsq
    _ = r := ht.symm)

lemma sign {r : ℕ} (hr : 1 < r) (hs : r < r.minFac^3) :
    liouville r = if r.Prime then -1 else 1 := by
  have neg (p : ℕ) (hp : p.Prime) : liouville p = -1 := by
    rw [liouville_apply hp.ne_zero,cardFactors_apply_prime hp,pow_one]
  split
  · exact neg _ (by assumption)
  · obtain ⟨p,q,hp,hq,e⟩ := semiprime hr hs (by assumption)
    rw [e,liouville_apply_mul,neg _ hp,neg _ hq]
    norm_num

def H1 : Prop :=
  ∃ K N : ℕ, 0 < K ∧ ∀ s ≥ N,
    let a := fun p : ℕ => Nat.totient (p+1)-1
    let b := fun p : ℕ => Nat.totient (p+1)+1
    let C := fun m : ℕ => (Icc 2 m).filter fun p =>
      p.Prime ∧ (2*m+1-2*p).Prime ∧
      1 < a p ∧ a p < (a p).minFac^3 ∧ 1 < b p ∧ b p < (b p).minFac^3
    (∑ i ∈ range K, ∑ p ∈ C (s+i), liouville (a p)) < 0

def H2 : Prop :=
  ∃ K N : ℕ, 0 < K ∧ ∀ s ≥ N,
    let a := fun p : ℕ => Nat.totient (p+1)-1
    let b := fun p : ℕ => Nat.totient (p+1)+1
    let C := fun m : ℕ => (Icc 2 m).filter fun p =>
      p.Prime ∧ (2*m+1-2*p).Prime ∧
      1 < a p ∧ a p < (a p).minFac^3 ∧ 1 < b p ∧ b p < (b p).minFac^3
    (∑ i ∈ range K, ∑ p ∈ C (s+i), liouville (b p)) ≤ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237183.main := by
  rintro ⟨K,N,_,left⟩ ⟨L,M,hl,right⟩
  let a := fun p : ℕ => Nat.totient (p+1)-1
  let b := fun p : ℕ => Nat.totient (p+1)+1
  let C := fun m : ℕ => (Icc 2 m).filter fun p =>
    p.Prime ∧ (2*m+1-2*p).Prime ∧
    1 < a p ∧ a p < (a p).minFac^3 ∧ 1 < b p ∧ b p < (b p).minFac^3
  let A := fun m : ℕ => ∑ p ∈ C m, liouville (a p)
  let B := fun m : ℕ => ∑ p ∈ C m, liouville (b p)
  change S.Infinite
  apply bounded_gaps (N := max N M) (L := K+L)
  intro s hs
  obtain ⟨i,hi,neg⟩ := overlap (a := A) (b := B) (s := s) (K := K) hl
    (fun t ht => left t (by omega)) (fun t ht => right t (by omega))
  refine ⟨i,hi,?_⟩
  by_contra! h
  refine (not_lt_of_ge ?_) neg
  dsimp only [A,B]
  rw [← sum_add_distrib]
  refine sum_nonneg fun p hp => ?_
  obtain ⟨_,prime,q,al,ah,bl,bh⟩ := mem_filter.mp hp
  have bad : ¬((a p).Prime ∧ (b p).Prime) :=
    fun both => h p (show p ∈ S from ⟨prime,both⟩) q
  rw [sign al ah,sign bl bh]
  split_ifs <;> first | omega | tauto

end OMA.R_oeis_a237183_R2
