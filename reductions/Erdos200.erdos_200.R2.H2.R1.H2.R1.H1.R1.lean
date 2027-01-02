import OMAReductions.R_Erdos200_erdos_200_R2_H2_R1_H2_R1

-- Reduction Erdos200.erdos_200.R2.H2.R1.H2.R1.H1.R1 of step Erdos200.erdos_200.R2.H2.R1.H2.R1.H1
-- Credit: @kumagi

/-!
# Amplifying one rough progression by prime dilations

Count distinct starting values, allowing the step to depend on the start.
A single exception persists at every shorter length and gives a whole
family of starts after multiplication by primes above the new sieve limit.
This turns a uniform exclusion into a counting criterion at just one
length in each dyadic interval. The loss in the box exponent can be
arbitrarily large, but the box itself can depend on the desired loss.
-/

namespace OMA.R_Erdos200_erdos_200_R2_H2_R1_H2_R1_H1_R1

/-- The supply of multipliers, proved below from Chebyshev estimates. -/
def H1 : Prop :=
  ∀ D : ℕ, 0 < D → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    2 ^ (D*j) < (Nat.primesLE (2 ^ ((D+2)*j)) \ Nat.primesLE (2^j)).card

/-- For any prescribed saving of L bits per term one can choose the box
exponent D+L. A different step is allowed for every exceptional start. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L → ∃ D : ℕ, 0 < D ∧ ∃ J : ℕ, ∀ n : ℕ, J ≤ n →
    ∃ j : ℕ, n ≤ j ∧ j ≤ 2*n ∧ ∀ S : Finset ℕ,
      (∀ a ∈ S, 2^j < a ∧ a ≤ 2^((D+L)*j) ∧
        ∃ d : ℕ, 0 < d ∧ d ≤ 2^((D+L)*j) ∧
          ∀ i : ℕ, i < j → ∀ p : ℕ, p.Prime → p ≤ 2^j → ¬ p ∣ a + i*d) →
      S.card ≤ 2^(D*j)

/-- A weak but explicit lower bound for the number of primes. -/
lemma dyadic_count (m : ℕ) (hm : 0 < m) :
    2^m ≤ m * (Nat.primeCounting (2^m) + 2) := by
  have h := (Chebyshev.psi_ge (2^m)).trans
    (Chebyshev.psi_le_primeCounting_mul_log (2^m))
  push_cast at h
  rw [Real.log_pow] at h
  have hlog : Real.log ((2 : ℝ)^m + 1) ≤ (2*m : ℝ) * Real.log 2 := by
    have hle : (2 : ℝ) ≤ 2^m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < 2^m + 1)
      (show (2 : ℝ)^m + 1 ≤ (2^m)^2 by nlinarith)
    rw [Real.log_pow, Real.log_pow] at hh
    push_cast at hh
    rwa [mul_assoc]
  have hreal : (2 : ℝ)^m ≤ (m : ℝ) * ((Nat.primeCounting (2^m) : ℝ) + 2) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    linarith
  exact_mod_cast hreal

lemma small_count (n : ℕ) : (Nat.primesLE n).card ≤ n + 1 := by
  have h : Nat.primesLE n ⊆ Finset.range (n+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
  simpa using Finset.card_le_card h

theorem supply : H1 := by
  intro D hD
  refine ⟨5 * (D+2), fun j hj => ?_⟩
  let m := (D+2)*j
  let X := 2^(D*j)
  have hx : 0 < X := by unfold X; positivity
  have hsmall : 2^j ≤ X := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hm : j ≤ m := by unfold m; nlinarith
  have hgap : 5*m < 2^(2*j) := by
    rw [two_mul j, pow_add]
    have hlt : j < 2^j := Nat.lt_two_pow_self
    calc
      5*m = (5*(D+2))*j := by unfold m; ring
      _ ≤ j*j := Nat.mul_le_mul_right j hj
      _ < _ := Nat.mul_self_lt_mul_self hlt
  have heq : 2^m = X * 2^(2*j) := by unfold m X; rw [add_mul, pow_add]
  have hcard := Finset.card_sdiff_add_card_eq_card
    (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide : 0 < 2) hm))
  rw [Nat.primesLE_card_eq_primeCounting (2^m)] at hcard
  by_contra! hlow
  have hpi : Nat.primeCounting (2^m) + 2 ≤ 5 * X := by
    have := small_count (2^j)
    change (Nat.primesLE (2^m) \ Nat.primesLE (2^j)).card ≤ X at hlow
    omega
  have hbound := (dyadic_count m (by omega)).trans (Nat.mul_le_mul_left m hpi)
  rw [heq] at hbound
  exact (not_lt_of_ge hbound) (by
    calc
      m * (5 * X) = X * (5 * m) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hgap hx)

/-- Below the initial sieve boundary, divisibility of the step rules
out a divisor of any term. -/
lemma rough_of_miss {k a d : ℕ}
    (small : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ d ∧ ¬ p ∣ a)
    (miss : ¬ ∃ i p : ℕ, i < k ∧ p.Prime ∧ k < p ∧ p ≤ 2^k ∧ p ∣ a + i*d)
    (i : ℕ) (hi : i < k) (p : ℕ) (hp : p.Prime) (hle : p ≤ 2^k) :
    ¬ p ∣ a + i*d := by
  intro h
  rcases le_or_gt p k with hpk | hpk
  · obtain ⟨hd, ha⟩ := small p hp hpk
    exact ha ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd i)).mpr h)
  · exact miss ⟨i, p, hi, hp, hpk, hle, h⟩

/-- The same bad progression produces many starts at *every* length j
between one third of its length and its full length. -/
theorem amplify {C D k a d j : ℕ}
    (hj : j ≤ k) (hk : k ≤ 3*j)
    (ha : 2^k < a) (ha' : a ≤ 2^(C*k)) (hd : 0 < d) (hd' : d ≤ 2^(C*k))
    (rough : ∀ i : ℕ, i < k → ∀ p : ℕ, p.Prime → p ≤ 2^k → ¬ p ∣ a + i*d)
    (many : 2^(D*j) < (Nat.primesLE (2^((D+2)*j)) \ Nat.primesLE (2^j)).card) :
    ∃ S : Finset ℕ, 2^(D*j) < S.card ∧
      ∀ b ∈ S, 2^j < b ∧ b ≤ 2^((D+(3*C+2))*j) ∧
        ∃ e : ℕ, 0 < e ∧ e ≤ 2^((D+(3*C+2))*j) ∧
          ∀ i : ℕ, i < j → ∀ p : ℕ, p.Prime → p ≤ 2^j → ¬ p ∣ b + i*e := by
  let Q := Nat.primesLE (2^((D+2)*j)) \ Nat.primesLE (2^j)
  have hpow : 2^j ≤ 2^k := Nat.pow_le_pow_right (by decide) hj
  have apos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha
  refine ⟨Q.image (fun q => q*a), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel apos h)]
    exact many
  intro b hb
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hmax, prime⟩ := Nat.mem_primesLE.mp hu
  have hmin : 2^j < q := lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h, prime⟩)
  have bound (x : ℕ) (hx : x ≤ 2^(C*k)) : q*x ≤ 2^((D+(3*C+2))*j) := by
    refine (Nat.mul_le_mul hmax hx).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_left C hk]
  refine ⟨(hpow.trans_lt ha).trans_le (Nat.le_mul_of_pos_left _ prime.pos),
    bound _ ha', q*d, Nat.mul_pos prime.pos hd, bound _ hd', ?_⟩
  intro i hi p hp hle hdiv
  rw [show q*a + i*(q*d) = q*(a + i*d) by ring] at hdiv
  rcases hp.dvd_mul.mp hdiv with h | h
  · rcases (Nat.dvd_prime prime).mp h with h1 | rfl
    · exact hp.ne_one h1
    · exact hmin.not_ge hle
  · exact rough i (hi.trans_le hj) p hp (hle.trans hpow) h

theorem main : H1 → H2 → OMA.R_Erdos200_erdos_200_R2_H2_R1_H2_R1.H1 := by
  intro primes count C _ _
  obtain ⟨D, hD, J, hJ⟩ := count (3*C+2) (by omega)
  obtain ⟨B, hB⟩ := primes D hD
  refine ⟨2*(J+B+2), ?_⟩
  intro k a d hk ha ha' hd hd' small
  by_contra miss
  obtain ⟨j, hlo, hhi, few⟩ := hJ (k/2) (by omega)
  obtain ⟨S, hmany, good⟩ := amplify (by omega : j ≤ k) (by omega : k ≤ 3*j)
    ha ha' hd hd' (rough_of_miss small miss) (hB j (by omega))
  exact hmany.not_ge (few S good)

/-- Every progression surviving the full sieve has the necessary
small-prime divisibility. This also handles steps sharing factors with a. -/
lemma forced {j a d : ℕ}
    (rough : ∀ i : ℕ, i < j → ∀ p : ℕ, p.Prime → p ≤ 2^j → ¬ p ∣ a + i*d)
    (p : ℕ) (hp : p.Prime) (hle : p ≤ j) : p ∣ d ∧ ¬ p ∣ a := by
  have hsmall : p ≤ 2^j := hle.trans Nat.lt_two_pow_self.le
  refine ⟨?_, by simpa using rough 0 (hp.pos.trans_le hle) p hp hsmall⟩
  by_contra h
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  let y : ZMod p := -(a : ZMod p) / d
  apply rough y.val (y.val_lt.trans_le hle) p hp hsmall
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  unfold y
  rw [div_mul_cancel₀ _ hd, add_neg_cancel]

/-- Conversely, the original even-exponent sieve implies the counting
criterion, in fact with no exceptional starts at the chosen lengths. -/
theorem converse (cover : OMA.R_Erdos200_erdos_200_R2_H2_R1_H2_R1.H1) : H2 := by
  intro L _
  obtain ⟨J, hJ⟩ := cover (2*(1+L)) (by omega) (by omega)
  refine ⟨1, one_pos, J, fun n hn => ⟨n, le_rfl, by omega, ?_⟩⟩
  intro S hS
  have hempty : S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hlo, hhi, d, hd, hd', rough⟩ := hS a ha
    have hpow : 2^((1+L)*n) ≤ (2 : ℕ)^(2*(1+L)*n) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n (by omega))
    obtain ⟨i,p,hi,hp,_,hle,hdiv⟩ :=
      hJ n a d hn hlo (hhi.trans hpow) hd (hd'.trans hpow) (forced rough)
    exact rough i hi p hp hle hdiv
  simp [hempty]

end OMA.R_Erdos200_erdos_200_R2_H2_R1_H2_R1_H1_R1
