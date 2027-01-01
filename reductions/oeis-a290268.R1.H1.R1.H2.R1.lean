import OMAReductions.R_oeis_a290268_R1_H1_R1

-- Reduction oeis-a290268.R1.H1.R1.H2.R1 of step oeis-a290268.R1.H1.R1.H2
-- Credit: @Cameron-Lyons

/-
Arithmetic obstructions for the support of the derivatives of x^(x²).

Source: https://oeis.org/A290268
Prior work: https://github.com/VladimirReshetnikov/ProveIt/tree/main/Oeis/A290268
See also the sibling reduction oeis-a290268.R2 for the first two deficits.
Here the one-deficit calculation follows directly from a recurrence.
The coefficient c and the triangle lemma come from the imported statement and R1.

Write u=d+k, i=2u-n. The rational series L=(1+X)^2 log(1+X)
and E=(1+X)^2-1 give n! [X^n] L^d E^k = d! k! c(n,i,k).
Two tests rule out cancellation at unbounded d.

* Remove the term X^p/p of log for a prime p with p-1 ≤ n-u < 2(p-1).
  The residue uses a coefficient at offset n-u+1-p, often very small.
* At powers p^j retain the two terms of least weight for weight
  index + (p-1)p^j v_p. The resulting test is just integer divisibility.

There is also a uniform bound on the number of possible failures. In a row u
the large-prime residue is a polynomial of degree t=n-u+2-p in the deficit d.
Use weight index + (p-2)v_p on the difference of L and E/2 to identify its
leading term. Each residue has at most floor(u/p)+1 representatives.
The finite lower bound on a(n) uses the preceding prime at n-u+1.
All these estimates are independent of the two remaining hypotheses.
-/

namespace OMA.R_oeis_a290268_R1_H1_R1_H2_R1
open OMA.S_oeis_a290268 PowerSeries Finset

/-- Logarithmic degree zero. The first test uses one coefficient of one lower power
of L. The second uses only divisibility of integers. -/
def H1 : Prop :=
  let L : ℚ⟦X⟧ := (1+X)^2 * log ℚ
  ∀ n d : ℕ, 300 < n → 2 ≤ d → 2*d+2 ≤ n → (n = 4*d+1 → d%2=1) →
    (∀ p : ℕ, p.Prime → 2 < p → p+d ≤ n+1 → n+2 < d+2*p →
      let b := (d:ℚ) * coeff (n-p) ((1+X)^2 * L^(d-1))
      b = 0 ∨ 0 < padicValRat p b) →
    (∀ p j l r : ℕ, p.Prime → l ≤ d → r < p^j → (p=2 → 2*(r+1) ≤ p^j) →
      n = p^j*d + ((p-1)*p^j)*l + r →
      p ∣ d.choose l * coeff r ((1+X)^(2*d) : ℕ⟦X⟧)) →
    coeff n (L^d) ≠ 0

/-- Positive logarithmic degrees, on the positions missed by both prime tests. -/
def H2 : Prop :=
  let L : ℚ⟦X⟧ := (1+X)^2 * log ℚ
  let E : ℚ⟦X⟧ := (1+X)^2 - 1
  ∀ n d k : ℕ, 300 < n → 2 ≤ d → 0 < k → 2*(d+k)+2 ≤ n →
    (n = 4*d+2*k+1 → (d+k)%2=1) →
    (∀ p : ℕ, p.Prime → 2 < p → p+d+k ≤ n+1 → n+2 < d+k+2*p →
      let b := (d:ℚ) * coeff (n-p) ((1+X)^2 * (L^(d-1)*E^k))
      b = 0 ∨ 0 < padicValRat p b) →
    (∀ p j l r : ℕ, p.Prime → l ≤ d → r < p^j → (p=2 → 2*(r+1) ≤ p^j) →
      n = p^j*d + ((p-1)*p^j)*l + (if p=2 then 2 else 1)*k + r →
      p ∣ d.choose l * coeff r ((1+X)^(2*d) * (if p=2 then 1 else 2+X)^k : ℕ⟦X⟧)) →
    coeff n (L^d * E^k) ≠ 0


/- Derive the coefficient recurrence from the two differential identities. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma coefficient_recursion :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let V : ℚ⟦X⟧ := (1 + X)^2 - 1
    let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k
    ∀ (d k n : ℕ),
        (n+1 : ℚ) * coeff (n+1) (A d k) =
          (2 * ((d:ℚ)+k) - n) * coeff n (A d k) +
          d * (coeff n (A (d-1) k) + coeff n (A (d-1) (k+1))) +
          2 * (k * coeff n (A d (k-1))) := by
  intro U V A
  have log_shift : (1 + X) * derivative ℚ (log ℚ) = 1 := by
    rw [deriv_log, add_mul, one_mul]
    ext n
    cases n with
    | zero => simp only [map_add, coeff_zero_X_mul, coeff_mk, coeff_one]; norm_num
    | succ n =>
      rw [map_add, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul _ 1 n, coeff_mk, coeff_mk, coeff_one]
      simp [pow_succ]

  have shift_pow (f s : ℚ⟦X⟧) (t : ℕ)
      (h : (1 + X) * derivative ℚ f = 2*f + s) :
      (1 + X) * derivative ℚ (f ^ t) =
        2 * (t:ℚ⟦X⟧) * f ^ t + (t:ℚ⟦X⟧) * (f ^ (t-1) * s) := by
    rw [derivative_pow, mul_left_comm (1+X), h]
    cases t with
    | zero => simp
    | succ t => simp only [Nat.succ_sub_one, pow_succ]; ring

  have shift_U : (1 + X) * derivative ℚ U = 2*U + (1+V) := by
    unfold U V
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow,
      map_add, derivative_one, derivative_X, mul_add, mul_left_comm (1+X) _ (derivative ℚ (log ℚ)),
      log_shift]
    norm_num
    ring

  have shift_V : (1 + X) * derivative ℚ V = 2*V + 2 := by
    unfold V
    rw [map_sub, derivative_one, derivative_pow, map_add, derivative_one, derivative_X]
    norm_num
    ring

  have diff_A (d k : ℕ) :
      (1 + X) * derivative ℚ (A d k) =
        (2 * ((d:ℚ⟦X⟧) + (k:ℚ⟦X⟧))) * A d k +
        (d:ℚ⟦X⟧) * (A (d-1) k + A (d-1) (k+1)) + 2 * ((k:ℚ⟦X⟧) * A d (k-1)) := by
    unfold A
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (1+X),
      shift_pow V _ _ shift_V, mul_left_comm (1+X), shift_pow U _ _ shift_U, pow_succ]
    ring

  have diff_coeff (f : ℚ⟦X⟧) (n : ℕ) :
      coeff n ((1+X) * derivative ℚ f) =
        coeff (n+1) f * (n+1) + coeff n f * n := by
    rw [add_mul, one_mul, map_add, coeff_derivative]
    cases n with
    | zero => simp [coeff_zero_X_mul]
    | succ n =>
      rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul _ 1 n, coeff_derivative, Nat.cast_succ]

  have rec_A (d k n : ℕ) :
      (n+1 : ℚ) * coeff (n+1) (A d k) =
        (2 * ((d:ℚ)+k) - n) * coeff n (A d k) +
        d * (coeff n (A (d-1) k) + coeff n (A (d-1) (k+1))) +
        2 * (k * coeff n (A d (k-1))) := by
    have h := congrArg (coeff (R:=ℚ) n) (diff_A d k)
    have two : C (2:ℚ) = (2:ℚ⟦X⟧) := by rw [show (2:ℚ) = 1+1 by norm_num, map_add, map_one, one_add_one_eq_two]
    rw [diff_coeff, map_add, map_add,
      show 2 * ((d:ℚ⟦X⟧) + (k:ℚ⟦X⟧)) = C (2 * ((d:ℚ) + k)) by simp [two],
      coeff_C_mul, show (d:ℚ⟦X⟧) = C (d:ℚ) by simp, coeff_C_mul, map_add,
      ← two, coeff_C_mul,
      show (k:ℚ⟦X⟧) = C (k:ℚ) by simp, coeff_C_mul] at h
    linear_combination h
  exact @rec_A

/- The formal differential identity and its normalization, including both axes. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma derivative_series :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let V : ℚ⟦X⟧ := (1 + X)^2 - 1
    let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k
    ∀ (n d k : ℕ),
        (n.factorial : ℚ) * coeff n (A d k) =
        (d.factorial : ℚ) * k.factorial * (c n (2*((k:ℤ)+d)-n) k : ℚ) := by
  intro U V A
  have rec_A : ∀ (d k n : ℕ),
      (n+1 : ℚ) * coeff (n+1) (A d k) =
        (2 * ((d:ℚ)+k) - n) * coeff n (A d k) +
        d * (coeff n (A (d-1) k) + coeff n (A (d-1) (k+1))) +
        2 * (k * coeff n (A d (k-1))) := @coefficient_recursion

  have normal (n d k : ℕ) :
      (n.factorial : ℚ) * coeff n (A d k) =
      (d.factorial : ℚ) * k.factorial * (c n (2*((k:ℤ)+d)-n) k : ℚ) := by
    induction n generalizing d k with
    | zero =>
      rw [c, coeff_zero_eq_constantCoeff_apply]
      have hu : constantCoeff U = 0 := by
        unfold U; rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (log ℚ), coeff_log]; simp
      have hv : constantCoeff V = 0 := by simp [V]
      unfold A
      rw [map_mul, map_pow, hu, map_pow, hv]
      cases d <;> cases k <;> simp
      all_goals omega
    | succ n ih =>
      let i : ℤ := 2*((k:ℤ)+d) - n
      have hd : (n.factorial : ℚ) *
          (d * (coeff n (A (d-1) k) + coeff n (A (d-1) (k+1)))) =
          (d.factorial : ℚ) * k.factorial *
          ((c n (i-2) k : ℚ) + (k+1 : ℚ) * (c n i (k+1) : ℚ)) := by
        dsimp [i]
        cases d with
        | zero =>
          rw [A290268Kernel.original_triangle_zero n _ k (by omega),
            A290268Kernel.original_triangle_zero n _ (k+1) (by omega)]
          simp
        | succ d =>
          rw [Nat.succ_sub_one, mul_left_comm, mul_add (n.factorial : ℚ), ih, ih,
            Nat.factorial_succ d, Nat.factorial_succ k,
            show (2 * ((k:ℤ)+d)-n) = 2 * ((k:ℤ)+↑(d+1))-n-2 by omega,
            show (2 * ((↑(k+1):ℤ)+d)-n) = 2 * ((k:ℤ)+↑(d+1))-n by omega]
          push_cast
          ring
      have hk : (n.factorial : ℚ) * (2 * (k * coeff n (A d (k-1)))) =
          (d.factorial : ℚ) * k.factorial *
          ((if k=0 then 0 else 2 * c n (i-2) (k-1) : ℤ) : ℚ) := by
        dsimp [i]
        cases k with
        | zero => simp
        | succ k =>
          rw [Nat.succ_sub_one, mul_left_comm, mul_left_comm (n.factorial : ℚ), ih,
            Nat.factorial_succ k, if_neg (Nat.succ_ne_zero _),
            show (2 * ((k:ℤ)+d)-n) = 2 * ((↑(k+1):ℤ)+d)-n-2 by omega]
          push_cast
          ring
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm ((n:ℚ)+1),
        mul_assoc, rec_A, mul_add (n.factorial : ℚ), mul_add (n.factorial : ℚ), hd, hk,
        mul_left_comm (n.factorial : ℚ), ih, c,
        show (2 * ((k:ℤ)+d)-↑(n+1)-1) = i-2 by dsimp [i]; omega,
        show (2 * ((k:ℤ)+d)-↑(n+1)+1) = i by dsimp [i]; omega]
      dsimp [i]
      push_cast
      ring
  exact @normal

/- The weight of a monomial is its index plus the weighted valuation of its scalar. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma weight_monomial :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    ∀ (p w n : ℕ) (x : ℚ),
        wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := by
  intro wgood
  have wterm (p w n : ℕ) (x : ℚ) :
      wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := by
    intro r hr
    rw [coeff_C_mul, coeff_X_pow] at hr ⊢
    split_ifs with hh
    · subst r; simp
    · simp [hh] at hr
  exact @wterm

lemma wsum {p : ℕ} [Fact p.Prime] {w : ℕ} {a : ℤ} {x y : ℚ}
    (hx : x ≠ 0 → a ≤ (w:ℤ)*padicValRat p x)
    (hy : y ≠ 0 → a ≤ (w:ℤ)*padicValRat p y)
    (hne : x+y ≠ 0) : a ≤ (w:ℤ)*padicValRat p (x+y) := by
  by_cases h : x = 0
  · rw [h, zero_add] at hne ⊢
    exact hy hne
  by_cases hh : y = 0
  · rw [hh, add_zero] at hne ⊢
    exact hx hne
  have t := mul_le_mul_of_nonneg_left (padicValRat.min_le_padicValRat_add (p:=p) hne)
    (Int.natCast_nonneg w)
  apply le_trans _ t
  rcases le_total (padicValRat p x) (padicValRat p y) with hxy | hyx
  · rw [min_eq_left hxy]; exact hx h
  · rw [min_eq_right hyx]; exact hy hh

/- The weight lower bound is stable under products. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma weight_product :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
        (_hf : wgood p w a f) (_hg : wgood p w b g),
        wgood p w (a+b) (f*g) := by
  intro wgood
  have wmul {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
      (hf : wgood p w a f) (hg : wgood p w b g) : wgood p w (a+b) (f*g) := by
    intro n h
    rw [coeff_mul] at h ⊢
    rw [add_comm (n:ℤ), ← sub_le_iff_le_add]
    generalize hs : HasAntidiagonal.antidiagonal n = s at h ⊢
    have hm : ∀ t ∈ s, t.1+t.2=n := by
      rw [← hs]
      exact fun t ht => mem_antidiagonal.mp ht
    clear hs
    induction s using Finset.induction_on with
    | empty => simp at h
    | @insert t s ht ih =>
      rw [sum_insert ht] at h ⊢
      apply wsum _ _ h
      · intro h'
        obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp h'
        rw [padicValRat.mul hx hy, mul_add]
        have hs' : (t.1:ℤ) + t.2 = n := by exact_mod_cast hm t (mem_insert_self _ _)
        have := hf _ hx
        have := hg _ hy
        omega
      · exact fun hn => ih hn (fun u hu => hm _ (mem_insert_of_mem hu))
  exact @wmul

lemma wadd :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a : ℤ} {f g : ℚ⟦X⟧}
        (_hf : wgood p w a f) (_hg : wgood p w a g),
        wgood p w a (f+g) := by
  intro wgood
  have _proof {p : ℕ} [Fact p.Prime] {w : ℕ} {a : ℤ} {f g : ℚ⟦X⟧}
      (hf : wgood p w a f) (hg : wgood p w a g) : wgood p w a (f+g) := by
    intro n h
    rw [map_add] at h ⊢
    rw [add_comm (n:ℤ), ← sub_le_iff_le_add]
    apply wsum _ _ h
    · intro h'; have := hf n h'; omega
    · intro h'; have := hg n h'; omega
  exact @_proof

lemma wmono :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    ∀ {p w : ℕ} {a b : ℤ} {f : ℚ⟦X⟧}
        (_hf : wgood p w b f) (_h : a ≤ b),
        wgood p w a f := by
  intro wgood
  have _proof {p w : ℕ} {a b : ℤ} {f : ℚ⟦X⟧}
      (hf : wgood p w b f) (h : a ≤ b) : wgood p w a f :=
    fun n hn => h.trans (hf n hn)
  exact @_proof

lemma near_good :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
      wgood p w a F ∧ wgood p w (a+g) (f-F)
    ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
        (_hf : nearW p w g a f F),
        wgood p w a f := by
  intro wgood nearW
  have _proof {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (hf : nearW p w g a f F) : wgood p w a f := by
    have h := wadd (wmono hf.2 (show a ≤ a+g by omega)) hf.1
    rwa [sub_add_cancel] at h
  exact @_proof

/- Multiplying approximations preserves a common absolute margin above the minimum weight. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma approx_product :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
      wgood p w a F ∧ wgood p w (a+g) (f-F)
    ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a b : ℤ} {f F t T : ℚ⟦X⟧}
        (_hf : nearW p w g a f F) (_ht : nearW p w g b t T),
        nearW p w g (a+b) (f*t) (F*T) := by
  intro wgood nearW
  have wmul : ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
      (_hf : wgood p w a f) (_hg : wgood p w b g),
      wgood p w (a+b) (f*g) := @weight_product

  have near_mul {p : ℕ} [Fact p.Prime] {w g : ℕ} {a b : ℤ} {f F t T : ℚ⟦X⟧}
      (hf : nearW p w g a f F) (ht : nearW p w g b t T) :
      nearW p w g (a+b) (f*t) (F*T) := by
    refine ⟨wmul hf.1 ht.1, ?_⟩
    rw [show f*t-F*T = (f-F)*t+F*(t-T) by ring]
    apply wadd
    · rw [show a+b+g = a+g+b by ring]
      exact wmul hf.2 (near_good ht)
    · rw [add_assoc]
      exact wmul hf.1 ht.2
  exact @near_mul

lemma near_same :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
      wgood p w a F ∧ wgood p w (a+g) (f-F)
    ∀ {p w g : ℕ} {a : ℤ} {f : ℚ⟦X⟧}
        (_hf : wgood p w a f),
        nearW p w g a f f := by
  intro wgood nearW
  have _proof {p w g : ℕ} {a : ℤ} {f : ℚ⟦X⟧}
      (hf : wgood p w a f) : nearW p w g a f f := by
    refine ⟨hf, ?_⟩
    intro n h
    simp at h
  exact @_proof

/- The same absolute margin survives raising to any natural power. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma approx_power :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
      wgood p w a F ∧ wgood p w (a+g) (f-F)
    ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
        (_hf : nearW p w g a f F) (t : ℕ),
        nearW p w g (t*a) (f^t) (F^t) := by
  intro wgood nearW
  have wterm : ∀ (p w n : ℕ) (x : ℚ),
      wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := @weight_monomial

  have near_mul : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a b : ℤ} {f F t T : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (_ht : nearW p w g b t T),
      nearW p w g (a+b) (f*t) (F*T) := @approx_product

  have wone (p w : ℕ) : wgood p w 0 1 := by
    simpa using wterm p w 0 1

  have near_pow {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (hf : nearW p w g a f F) (t : ℕ) : nearW p w g (t*a) (f^t) (F^t) := by
    induction t with
    | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact near_same (wone _ _)
    | succ t ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact near_mul ih hf
  exact @near_pow

/- Below the error threshold, a nonzero model coefficient gives the exact valuation. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma valuation_of_approximation :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
      wgood p w a F ∧ wgood p w (a+g) (f-F)
    ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
        (_hf : nearW p w g a f F) (n : ℕ) (_hn : coeff n F ≠ 0)
        (_hw : (n:ℤ)+(w:ℤ)*padicValRat p (coeff n F) < a+g),
        coeff n f ≠ 0 ∧ padicValRat p (coeff n f) = padicValRat p (coeff n F) := by
  intro wgood nearW
  have near_nonzero {p w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (hf : nearW p w g a f F) (n : ℕ) (hn : coeff n F ≠ 0)
      (hw : (n:ℤ) + (w:ℤ)*padicValRat p (coeff n F) < a+g) : coeff n f ≠ 0 := by
    intro h
    have he : coeff n (f-F) = -(coeff n F) := by rw [map_sub, h, zero_sub]
    have h' := hf.2 n (by rw [he]; exact neg_ne_zero.mpr hn)
    rw [he, padicValRat.neg] at h'
    exact hw.not_ge h'

  have near_value {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (hf : nearW p w g a f F) (n : ℕ) (hn : coeff n F ≠ 0)
      (hw : (n:ℤ)+(w:ℤ)*padicValRat p (coeff n F) < a+g) :
      coeff n f ≠ 0 ∧ padicValRat p (coeff n f) = padicValRat p (coeff n F) := by
    have hnz := near_nonzero hf n hn hw
    refine ⟨hnz, ?_⟩
    have ha : coeff n f = coeff n F + coeff n (f-F) := by rw [map_sub]; ring
    rw [ha] at hnz ⊢
    by_cases hb : coeff n (f-F) = 0
    · rw [hb, add_zero]
    have ht := lt_of_lt_of_le hw (hf.2 n hb)
    have hlt : padicValRat p (coeff n F) < padicValRat p (coeff n (f-F)) :=
      lt_of_mul_lt_mul_left (lt_of_add_lt_add_left ht) (Int.natCast_nonneg w)
    exact padicValRat.add_eq_of_lt hnz hn hb hlt
  exact @near_value

lemma tangent (p j v : ℕ) (hp : 1 < p) :
    p^j + ((p-1)*p^j)*v ≤ p^v + ((p-1)*p^j)*j := by
  rcases le_total v j with hv | hv
  · induction hv using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ v hv ih =>
      have hb := Nat.mul_le_mul_left (p-1) (Nat.pow_le_pow_right (by omega : 0<p)
        (show v ≤ j by omega))
      have hq : p^(v+1) = p^v + (p-1)*p^v := by
        rw [pow_succ, ← one_add_mul, Nat.add_sub_of_le (show 1 ≤ p by omega), mul_comm]
      rw [Nat.mul_succ, hq] at ih
      omega
  · induction v, hv using Nat.le_induction with
    | base => exact le_rfl
    | succ v hv ih =>
      have hb := Nat.mul_le_mul_left (p-1) (Nat.pow_le_pow_right (by omega : 0<p) hv)
      have hq : p^(v+1) = p^v + (p-1)*p^v := by
        rw [pow_succ, ← one_add_mul, Nat.add_sub_of_le (show 1 ≤ p by omega), mul_comm]
      rw [Nat.mul_succ, hq]
      omega

lemma gap_line (p j v n g : ℕ) (hp : 1 < p)
    (hg : g ≤ p^j) (h2 : p=2 → 2*g ≤ p^j)
    (hn : n ≠ 0) (hv : p^v ∣ n) (h0 : n ≠ p^j) (h1 : n ≠ p^(j+1)) :
    p^j + ((p-1)*p^j)*v + g ≤ n + ((p-1)*p^j)*j := by
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hv
  by_cases hj : v < j
  · have h := tangent p j (v+1) hp
    have hv' := Nat.pow_le_pow_right (by omega : 0 < p) hj
    change p^(v+1) ≤ p^j at hv'
    rw [Nat.mul_succ] at h
    rcases eq_or_lt_of_le (show 2 ≤ p by omega) with he|ht
    · subst p
      specialize h2 rfl
      rw [pow_succ] at h hv'
      omega
    · have ht' : 2 * p^j ≤ (p-1)*p^j := Nat.mul_le_mul_right _ (by omega)
      omega
  by_cases hi : j+1 < v
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    have h := tangent p j s hp
    have hv' := Nat.pow_le_pow_right (by omega : 0<p) (show j+1 ≤ s by omega)
    have hsq : p^j + (p-1)*p^j = p^(j+1) := by
      rw [pow_succ, ← one_add_mul, Nat.add_sub_of_le (show 1 ≤ p by omega), mul_comm]
    rw [Nat.mul_succ]
    change p^(s+1) ≤ n at hle
    have hx : 2 * p^s ≤ p^(s+1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hp
    omega
  have he : p^v ≠ n := by
    rcases (by omega : v=j ∨ v=j+1) with rfl | rfl <;> omega
  have ht : 2 * p^v ≤ n := by
    obtain ⟨t, ht⟩ := hv
    have ht2 : 2 ≤ t := by
      by_contra! h
      rcases (by omega : t=0 ∨ t=1) with rfl|rfl <;> simp_all only [mul_zero, mul_one, ne_eq, not_true_eq_false]
    rw [ht, mul_comm]
    exact Nat.mul_le_mul_left _ ht2
  have hm := Nat.pow_le_pow_right (by omega : 0<p) (by omega : j ≤ v)
  have := tangent p j v hp
  omega

lemma wlog (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    coeff n (log ℚ) ≠ 0 ∧ padicValRat p (coeff n (log ℚ)) = -(padicValNat p n:ℤ) := by
  rw [coeff_log, if_neg hn, show (algebraMap ℚ ℚ) = RingHom.id ℚ from rfl, RingHom.id_apply]
  have hu : ((-1:ℚ)^(n+1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hv : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨div_ne_zero hu hv, ?_⟩
  rw [padicValRat.div hu hv, padicValRat.pow, padicValRat.neg, padicValRat.of_nat]
  simp

lemma vl :
    let L (p j : ℕ) : ℚ := coeff (p^j) (log ℚ)
    ∀ (p j : ℕ) [_hp : Fact p.Prime],
        L p j ≠ 0 ∧ padicValRat p (L p j) = -(j:ℤ) := by
  intro L
  have _proof (p j : ℕ) [hp : Fact p.Prime] :
      L p j ≠ 0 ∧ padicValRat p (L p j) = -(j:ℤ) := by
    simpa only [L, padicValNat.prime_pow] using wlog p (p^j) (pow_ne_zero _ hp.out.ne_zero)
  exact @_proof

/- The two minimum-weight indices of the logarithm are consecutive powers of p. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma log_vertices :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
      wgood p w a F ∧ wgood p w (a+g) (f-F)
    let L (p j : ℕ) : ℚ := coeff (p^j) (log ℚ)
    let headL (p j : ℕ) : ℚ⟦X⟧ :=
      C (L p (j+1)) * X^(p^(j+1)) + C (L p j) * X^(p^j)
    ∀ (p j g : ℕ) [_hp : Fact p.Prime]
        (_hg : g ≤ p^j) (_h2 : p=2 → 2*g ≤ p^j),
        nearW p ((p-1)*p^j) g ((p:ℤ)^j - (((p:ℤ)-1)*p^j)*(j:ℤ)) (log ℚ) (headL p j) := by
  intro wgood nearW L headL
  have wterm : ∀ (p w n : ℕ) (x : ℚ),
      wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := @weight_monomial

  have near_log (p j g : ℕ) [hp : Fact p.Prime]
      (hg : g ≤ p^j) (h2 : p=2 → 2*g ≤ p^j) :
      nearW p ((p-1)*p^j) g ((p:ℤ)^j - (((p:ℤ)-1)*p^j)*(j:ℤ)) (log ℚ) (headL p j) := by
    have ht := hp.out.one_lt
    have hstep : (p:ℤ)^(j+1) = p^j + ((p:ℤ)-1)*p^j := by rw [pow_succ]; ring
    constructor
    · unfold headL
      apply wadd
      · apply wmono (wterm _ _ _ _)
        rw [(vl p (j+1)).2]
        push_cast [show 1 ≤ p by omega]
        rw [hstep]
        exact le_of_eq (by ring)
      · apply wmono (wterm _ _ _ _)
        rw [(vl p j).2]
        push_cast [show 1 ≤ p by omega]
        exact le_of_eq (by ring)
    intro n hn
    unfold headL at hn ⊢
    rw [map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow] at hn ⊢
    have he : p^j ≠ p^(j+1) := (Nat.pow_lt_pow_right ht (show j < j+1 by omega)).ne
    by_cases h : n = p^j
    · subst n; simp [he, L] at hn
    by_cases h' : n = p^(j+1)
    · subst n; simp [he.symm, L] at hn
    simp only [if_neg h, if_neg h', mul_zero, add_zero, sub_zero] at hn ⊢
    have hn0 : n ≠ 0 := by rintro rfl; simp [coeff_log] at hn
    rw [(wlog p n hn0).2]
    have hh := gap_line p j (padicValNat p n) n g ht hg h2 hn0 pow_padicValNat_dvd h h'
    zify at hh
    push_cast [show 1 ≤ p by omega] at hh ⊢
    linarith only [hh]
  exact @near_log

/- A divisibility test allowing a nonzero offset above each vertex sum. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma prime_power_grid :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let V : ℚ⟦X⟧ := (1 + X)^2 - 1
    let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k
    let shiftE (p : ℕ) : ℕ := if p=2 then 2 else 1
    let tailN (p d k r : ℕ) : ℕ :=
      coeff r (((1+X)^(2*d) * ((if p=2 then 1 else 2+X)^k)) : ℕ⟦X⟧)
    let loc (p j d k t : ℕ) :=
      p^j * d + ((p-1)*p^j)*t + shiftE p*k
    ∀ (p j d k n l r : ℕ) [_hp : Fact p.Prime]
        (_hl : l ≤ d) (_he : n = loc p j d k l + r)
        (_hr : r < p^j) (_ht : p=2 → 2*(r+1) ≤ p^j)
        (_hx : ¬p ∣ d.choose l * tailN p d k r),
        coeff n (A d k) ≠ 0 ∧ padicValRat p (coeff n (A d k)) = -((j:ℤ)*d+l) := by
  intro U V A shiftE tailN loc
  let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
    ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)

  have wterm : ∀ (p w n : ℕ) (x : ℚ),
      wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := @weight_monomial

  let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
    wgood p w a F ∧ wgood p w (a+g) (f-F)

  have near_mul : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a b : ℤ} {f F t T : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (_ht : nearW p w g b t T),
      nearW p w g (a+b) (f*t) (F*T) := @approx_product

  have wone (p w : ℕ) : wgood p w 0 1 := by
    simpa using wterm p w 0 1

  have near_pow : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (t : ℕ),
      nearW p w g (t*a) (f^t) (F^t) := @approx_power

  let L (p j : ℕ) : ℚ := coeff (p^j) (log ℚ)

  let headL (p j : ℕ) : ℚ⟦X⟧ :=
    C (L p (j+1)) * X^(p^(j+1)) + C (L p j) * X^(p^j)

  have near_log : ∀ (p j g : ℕ) [_hp : Fact p.Prime]
      (_hg : g ≤ p^j) (_h2 : p=2 → 2*g ≤ p^j),
      nearW p ((p-1)*p^j) g ((p:ℤ)^j - (((p:ℤ)-1)*p^j)*(j:ℤ)) (log ℚ) (headL p j) := @log_vertices

  let vpoly (p : ℕ) : ℚ⟦X⟧ := if p=2 then 1 else 2+X

  let tailA (p d k : ℕ) : ℚ⟦X⟧ := (1+X)^(2*d) * (vpoly p)^k

  have tail_eval (p d k r : ℕ) :
      coeff r (tailA p d k) = (tailN p d k r : ℚ) := by
    unfold tailA vpoly tailN
    have castq : ∀ x : ℕ, (x:ℚ) = Nat.castRingHom ℚ x := fun _ => rfl
    rw [castq, ← coeff_map]
    split_ifs <;> simp only [map_mul, map_pow, map_add, map_one, map_ofNat, PowerSeries.map_X]

  have near_V (p j g : ℕ) [hp : Fact p.Prime] (h2 : p=2 → 2*g ≤ p^j) (hg : 0 < g) :
      nearW p ((p-1)*p^j) g (shiftE p) V (X^(shiftE p)*vpoly p) := by
    let w := (p-1)*p^j
    have hx2 : wgood p w 2 (X^2) := by simpa using wterm p w 2 1
    have ht : wgood p w (1+(w:ℤ)*padicValRat p 2) (2*X) := by
      simpa only [Nat.cast_one, pow_one, map_ofNat] using wterm p w 1 2
    by_cases h : p=2
    · have he : padicValRat p 2 = 1 := by subst p; simpa using padicValRat.self (by decide : 1 < 2)
      rw [he] at ht
      simp only [shiftE, vpoly, if_pos h, mul_one, Nat.cast_ofNat]
      refine ⟨hx2, ?_⟩
      rw [show V-X^2 = 2*X by unfold V; ring]
      apply wmono ht
      specialize h2 h
      simp only [w, h, Nat.reduceSub, one_mul, mul_one] at h2 ⊢
      omega
    · simp only [shiftE, vpoly, if_neg h, pow_one, Nat.cast_one]
      rw [show X*(2+X) = V by unfold V; ring]
      apply near_same
      rw [show V = 2*X+X^2 by unfold V; ring]
      apply wadd
      · apply wmono ht
        have hq : 0 ≤ padicValRat p 2 := by
          have hqq := padicValRat.of_nat (n:=2) (p:=p)
          norm_num at hqq
          rw [hqq]; exact Int.natCast_nonneg _
        exact le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg w) hq)
      · exact wmono hx2 (by norm_num)

  let headA (p j d k : ℕ) : ℚ⟦X⟧ :=
    (headL p j)^d * (X^(shiftE p*k)) * tailA p d k

  have near_A (p j d k g : ℕ) [hp : Fact p.Prime]
      (hg : g ≤ p^j) (h2 : p=2 → 2*g ≤ p^j) (hpos : 0 < g) :
      nearW p ((p-1)*p^j) g
        (d * ((p:ℤ)^j - (((p:ℤ)-1)*p^j)*(j:ℤ)) + k * (shiftE p:ℤ))
        (A d k) (headA p j d k) := by
    let w := (p-1)*p^j
    have hx : wgood p w 1 X := by simpa using wterm p w 1 1
    have he : wgood p w 0 (1+X) := wadd (wone _ _) (wmono hx (by decide))
    have hf := near_pow (near_mul (near_pow (near_same he) 2) (near_log p j g hg h2)) d
    have hv := near_pow (near_V p j g h2 hpos) k
    have h := near_mul hf hv
    simp only [mul_zero, zero_add] at h
    unfold headA tailA A U
    convert h using 1
    rw [mul_pow, mul_pow, pow_mul, pow_mul]
    ring

  let layer (p j d k n t : ℕ) : ℚ :=
    if loc p j d k t ≤ n then
      (L p (j+1))^t * (L p j)^(d-t) * ((d.choose t) * (tailN p d k (n-loc p j d k t)) : ℕ)
    else 0

  have head_sum (p j d k n : ℕ) [hp : Fact p.Prime] :
      coeff n (headA p j d k) = ∑ t ∈ range (d+1), layer p j d k n t := by
    unfold headA headL
    rw [add_pow, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine sum_congr rfl fun t ht => ?_
    have htd : t ≤ d := Nat.le_of_lt_succ (mem_range.mp ht)
    have hpow : p^(j+1)*t + p^j*(d-t) + shiftE p*k = loc p j d k t := by
      unfold loc
      have hd : d = d-t+t := (Nat.sub_add_cancel htd).symm
      have he : p^(j+1) = p^j + (p-1)*p^j := by
        rw [pow_succ, ← one_add_mul, Nat.add_sub_of_le (show 1 ≤ p from hp.out.pos), mul_comm]
      rw [he, add_mul, show p^j*d = p^j*(d-t) + p^j*t by rw [← mul_add, ← hd]]
      omega
    have hm : (C (L p (j+1)) * X^(p^(j+1)))^t *
        (C (L p j) * X^(p^j))^(d-t) * (↑(d.choose t) : ℚ⟦X⟧) *
        X^(shiftE p*k) * tailA p d k =
        X^(loc p j d k t) *
        (C ((L p (j+1))^t * (L p j)^(d-t) * (d.choose t:ℚ)) * tailA p d k) := by
      rw [← hpow, pow_add, pow_add, pow_mul, pow_mul, mul_pow, mul_pow, map_mul, map_mul,
        map_pow, map_pow, map_natCast]
      ring
    rw [hm, coeff_X_pow_mul', coeff_C_mul, tail_eval]
    unfold layer
    push_cast
    rw [mul_assoc]

  have layer_val (p j d k n t : ℕ) [hp : Fact p.Prime] (ht : t ≤ d)
      (hs : loc p j d k t ≤ n)
      (hz : d.choose t * tailN p d k (n-loc p j d k t) ≠ 0) :
      layer p j d k n t ≠ 0 ∧ padicValRat p (layer p j d k n t) =
        -((j:ℤ)*d + t) + padicValNat p (d.choose t * tailN p d k (n-loc p j d k t)) := by
    have h1 := pow_ne_zero t (vl p (j+1)).1
    have h2 := pow_ne_zero (d-t) (vl p j).1
    have h3 := Nat.cast_ne_zero (R:=ℚ) |>.mpr hz
    unfold layer
    rw [if_pos hs]
    refine ⟨mul_ne_zero (mul_ne_zero h1 h2) h3, ?_⟩
    rw [padicValRat.mul (mul_ne_zero h1 h2) h3, padicValRat.mul h1 h2, padicValRat.of_nat,
      padicValRat.pow, padicValRat.pow, (vl p (j+1)).2, (vl p j).2, Nat.cast_sub ht, Nat.cast_succ]
    ring

  have dominant_sum (p : ℕ) [Fact p.Prime] (f : ℕ → ℚ) (s : Finset ℕ)
      (m : ℕ) (hm : m ∈ s) (hn : f m ≠ 0)
      (ht : ∀ t ∈ s, t ≠ m → f t ≠ 0 → padicValRat p (f m) < padicValRat p (f t)) :
      (∑ t ∈ s, f t) ≠ 0 ∧ padicValRat p (∑ t ∈ s, f t) = padicValRat p (f m) := by
    have ho : ∀ S : Finset ℕ, S ⊆ s.erase m → (∑ x ∈ S, f x) ≠ 0 →
        padicValRat p (f m) < padicValRat p (∑ x ∈ S, f x) := by
      intro S hS hne
      induction S using Finset.induction_on with
      | empty => simp at hne
      | @insert t T hi ih =>
        rw [sum_insert hi] at hne ⊢
        have hsub := mem_erase.mp (hS (mem_insert_self t T))
        have ha := ht t hsub.2 hsub.1
        have hb := ih (fun x hx => hS (mem_insert_of_mem hx))
        by_cases hx : f t = 0
        · rw [hx, zero_add] at hne ⊢
          exact hb hne
        by_cases hy : (∑ x ∈ T, f x) = 0
        · rw [hy, add_zero]
          exact ha hx
        exact padicValRat.lt_add_of_lt hne (ha hx) (hb hy)
    rw [← sum_erase_add _ _ hm, add_comm]
    by_cases h : (∑ x ∈ s.erase m, f x) = 0
    · rw [h, add_zero]; exact ⟨hn,rfl⟩
    have hlt := ho _ (by exact Subset.rfl) h
    have hz : f m + ∑ x ∈ s.erase m, f x ≠ 0 := by
      intro hh
      have he := eq_neg_of_add_eq_zero_left hh
      rw [he, padicValRat.neg] at hlt
      exact lt_irrefl _ hlt
    exact ⟨hz, padicValRat.add_eq_of_lt hz hn h hlt⟩

  have head_val (p j d k n l r : ℕ) [hp : Fact p.Prime]
      (hl : l ≤ d) (he : n = loc p j d k l + r) (hr : r < (p-1)*p^j)
      (hx : ¬p ∣ d.choose l * tailN p d k r) :
      coeff n (headA p j d k) ≠ 0 ∧
        padicValRat p (coeff n (headA p j d k)) = -((j:ℤ)*d+l) := by
    rw [head_sum]
    have hn : n-loc p j d k l = r := by omega
    have hz : d.choose l * tailN p d k (n-loc p j d k l) ≠ 0 := by
      rw [hn]
      exact fun h => hx (h.symm ▸ dvd_zero p)
    obtain ⟨hu, hv⟩ := layer_val p j d k n l hl (by omega) hz
    rw [hn, padicValNat.eq_zero_of_not_dvd hx, Nat.cast_zero, add_zero] at hv
    rw [← hv]
    refine dominant_sum p _ _ l (mem_range.mpr (by omega)) hu ?_
    intro t ht hne hnt
    have htd : t ≤ d := Nat.le_of_lt_succ (mem_range.mp ht)
    have hloc : loc p j d k t ≤ n := by
      by_contra h
      simp [layer, h] at hnt
    have hsmall : t < l := by
      by_contra! h
      have hbig := Nat.mul_le_mul_left ((p-1)*p^j) (by omega : l+1 ≤ t)
      rw [Nat.mul_succ] at hbig
      unfold loc at he hloc
      omega
    have hwt : d.choose t * tailN p d k (n-loc p j d k t) ≠ 0 := by
      intro hz'
      simp only [layer, if_pos hloc, hz', Nat.cast_zero, mul_zero, ne_eq, not_true_eq_false] at hnt
    rw [hv, (layer_val p j d k n t htd hloc hwt).2]
    omega

  have near_value : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (n : ℕ) (_hn : coeff n F ≠ 0)
      (_hw : (n:ℤ)+(w:ℤ)*padicValRat p (coeff n F) < a+g),
      coeff n f ≠ 0 ∧ padicValRat p (coeff n f) = padicValRat p (coeff n F) := @valuation_of_approximation

  have grid (p j d k n l r : ℕ) [hp : Fact p.Prime]
      (hl : l ≤ d) (he : n = loc p j d k l + r)
      (hr : r < p^j) (ht : p=2 → 2*(r+1) ≤ p^j)
      (hx : ¬p ∣ d.choose l * tailN p d k r) :
      coeff n (A d k) ≠ 0 ∧ padicValRat p (coeff n (A d k)) = -((j:ℤ)*d+l) := by
    have hpn := hp.out.one_lt
    let w := (p-1)*p^j
    have hw : r < w := by
      have hh := Nat.mul_le_mul_right (p^j) (show 1 ≤ p-1 by omega)
      rw [one_mul] at hh
      exact lt_of_lt_of_le hr hh
    have hf := near_A p j d k (r+1) hr ht (Nat.succ_pos r)
    obtain ⟨hn, hv⟩ := head_val p j d k n l r hl he hw hx
    have hval : (n:ℤ) + (w:ℤ)*padicValRat p (coeff n (headA p j d k)) <
        d * ((p:ℤ)^j - (((p:ℤ)-1)*p^j)*(j:ℤ)) + k * (shiftE p:ℤ) + ↑(r+1) := by
      rw [hv, he]
      unfold loc w
      push_cast [show 1 ≤ p by omega]
      linarith only
    have h := near_value hf n hn hval
    exact ⟨h.1, h.2.trans hv⟩
  exact @grid

/- At deficit one the coefficients have a closed form at offsets one and two, then alternating strict signs. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma first_deficit :
    ∀ (n k : ℕ) (_hn : 2*k+4 ≤ n)
        (_hh : ¬(n=2*k+5 ∧ k%2=1)),
        c n (2*((k:ℤ)+1)-n) k ≠ 0 := by
  let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ

  let V : ℚ⟦X⟧ := (1 + X)^2 - 1

  let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k

  have rec_A : ∀ (d k n : ℕ),
      (n+1 : ℚ) * coeff (n+1) (A d k) =
        (2 * ((d:ℚ)+k) - n) * coeff n (A d k) +
        d * (coeff n (A (d-1) k) + coeff n (A (d-1) (k+1))) +
        2 * (k * coeff n (A d (k-1))) := @coefficient_recursion

  have normal : ∀ (n d k : ℕ),
      (n.factorial : ℚ) * coeff n (A d k) =
      (d.factorial : ℚ) * k.factorial * (c n (2*((k:ℤ)+d)-n) k : ℚ) := @derivative_series

  have A_step (d k n : ℕ) :
      coeff (n+2) (A d (k+1)) = 2*coeff (n+1) (A d k) + coeff n (A d k) := by
    rw [show A d (k+1) = C (2:ℚ) * (A d k * X) + A d k * X^2 by
      unfold A V
      rw [pow_succ, map_ofNat]
      ring, map_add, coeff_C_mul, coeff_mul_X_pow _ 2 n]
    rw [show A d k * X = A d k * X^1 by simp, coeff_mul_X_pow _ 1 (n+1)]

  have A_zero (k n : ℕ) (hn : 2*k ≤ n) :
      coeff n (A 0 k) = if n=2*k then 1 else 0 := by
    induction k generalizing n with
    | zero =>
      simp [A, coeff_one]
    | succ k ih =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
      rw [A_step, ih (m+1) (by omega), ih m (by omega)]
      split_ifs <;> first | omega | norm_num

  let Q (k a : ℕ) := coeff (2*k+3+a) (A 1 k)

  have Qstep (k a : ℕ) : 2*Q k (a+1) = Q (k+1) a - Q k a := by
    unfold Q
    rw [show 2*(k+1)+3+a = 2*k+3+a+2 by omega, A_step, Nat.add_assoc (2*k+3) a 1]
    ring

  have Qstart (k : ℕ) : ((k:ℚ)+4)*Q (k+1) 0 = 1 - (k+1:ℚ)*Q k 0 := by
    have hh := rec_A 1 (k+1) (2*k+4)
    rw [Nat.sub_self, Nat.succ_sub_one, A_zero (k+1) _ (by omega),
      A_zero (k+1+1) _ (by omega), if_neg (by omega), if_pos (by omega)] at hh
    have hs := Qstep k 0
    unfold Q at hs ⊢
    rw [show 2*(k+1)+3+0 = 2*k+4+1 by omega] at hs ⊢
    push_cast at hh
    linear_combination hh + ((k:ℚ)+1) * hs

  have Q0 (k : ℕ) : Q k 0 =
      if k%2=0 then ((k:ℚ)+2) / (2*(k+1)*(k+3)) else 1 / (2*((k:ℚ)+2)) := by
    induction k with
    | zero =>
      have h := normal 3 1 0
      norm_num [Nat.factorial, c] at h
      norm_num [Q]
      linarith
    | succ k ih =>
      have hh := Qstart k
      rw [ih] at hh
      push_cast
      by_cases hk : k%2=0
      · rw [if_pos hk] at hh
        rw [if_neg (by omega)]
        apply mul_left_cancel₀ (show (k:ℚ)+4 ≠ 0 by positivity)
        rw [hh]
        field_simp
        ring
      · rw [if_neg hk] at hh
        rw [if_pos (by omega)]
        apply mul_left_cancel₀ (show (k:ℚ)+4 ≠ 0 by positivity)
        rw [hh]
        field_simp
        ring

  have Q1 (k : ℕ) : Q k 1 =
      if k%2=0 then -1 / (4*((k:ℚ)+1)*(k+3)) else -1 / (4*((k:ℚ)+2)*(k+4)) := by
    have hh := Qstep k 0
    rw [Q0, Q0] at hh
    push_cast at hh
    rw [show 1 = 0+1 from rfl, ← mul_right_inj' (show (2:ℚ) ≠ 0 by norm_num), hh]
    by_cases hk : k%2=0
    · rw [if_neg (by omega), if_pos hk, if_pos hk]; field_simp; ring
    · rw [if_pos (by omega), if_neg hk, if_neg hk]; field_simp; ring

  have Q2 (k : ℕ) : Q k 2 =
      if k%2=0 then 1 / (2*((k:ℚ)+1)*(k+3)*(k+5)) else 0 := by
    have hh := Qstep k 1
    rw [Q1, Q1] at hh
    push_cast at hh
    rw [← mul_right_inj' (show (2:ℚ) ≠ 0 by norm_num), hh]
    by_cases hk : k%2=0
    · rw [if_neg (by omega), if_pos hk, if_pos hk]; field_simp; ring
    · rw [if_pos (by omega), if_neg hk, if_neg hk]; ring

  have Qlater (k b : ℕ) : 0 < (-1:ℚ)^(k+b+1) * Q k (b+3) := by
    induction b generalizing k with
    | zero =>
      have hh := Qstep k 2
      rw [Q2, Q2] at hh
      by_cases hk : k%2=0
      · rw [if_neg (by omega), if_pos hk] at hh
        rw [Odd.neg_one_pow (by rw [Nat.odd_iff]; omega : Odd (k+0+1))]
        have : 0 < 1 / (2*((k:ℚ)+1)*(k+3)*(k+5)) := by positivity
        norm_num at hh this ⊢
        linarith
      · rw [if_pos (by omega), if_neg hk] at hh
        rw [Even.neg_one_pow (by rw [Nat.even_iff]; omega : Even (k+0+1))]
        have : 0 < 1 / (2*((↑(k+1):ℚ)+1)*(↑(k+1)+3)*(↑(k+1)+5)) := by positivity
        norm_num at hh this ⊢
        linarith
    | succ b ih =>
      have hs := Qstep k (b+3)
      have hn := add_pos (ih (k+1)) (ih k)
      rw [show k+1+b+1=k+b+1+1 by omega, pow_succ _ (k+b+1)] at hn
      rw [show k+b.succ+1=k+b+1+1 by omega, pow_succ _ (k+b+1),
        show b.succ+3 = b+3+1 by omega]
      linarith only [hn, congrArg (fun x : ℚ => (-1:ℚ)^(k+b+1) * x) hs]

  have first_stratum (n k : ℕ) (hn : 2*k+4 ≤ n)
      (hh : ¬(n=2*k+5 ∧ k%2=1)) :
      c n (2*((k:ℤ)+1)-n) k ≠ 0 := by
    have hz : coeff n (A 1 k) ≠ 0 := by
      rcases lt_trichotomy n (2*k+5) with h|h|h
      · have he : n=2*k+3+1 := by omega
        rw [he]
        change Q k 1 ≠ 0
        rw [Q1]
        split <;> exact div_ne_zero (by norm_num) (by positivity)
      · have he : n=2*k+3+2 := by omega
        rw [he]
        change Q k 2 ≠ 0
        rw [Q2, if_pos (by omega)]
        positivity
      · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (by omega : 2*k+6 ≤ n)
        rw [show n=2*k+3+(b+3) by omega]
        change Q k (b+3) ≠ 0
        intro hz
        have hv := Qlater k b
        rw [hz, mul_zero] at hv
        exact lt_irrefl _ hv
    intro hc
    have hx := normal n 1 k
    rw [Nat.cast_one, hc, Int.cast_zero, mul_zero] at hx
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hz hx
  exact @first_stratum

/- At every nonnegative slope the polynomial factors have integral coefficients. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma elementary_weights :
    let V : ℚ⟦X⟧ := (1 + X)^2 - 1
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    ∀ (p w : ℕ) [Fact p.Prime],
        wgood p w 0 ((1+X)^2) ∧ wgood p w 1 V := by
  intro V wgood
  have wmul : ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
      (_hf : wgood p w a f) (_hg : wgood p w b g),
      wgood p w (a+b) (f*g) := @weight_product

  have wterm : ∀ (p w n : ℕ) (x : ℚ),
      wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := @weight_monomial

  have wone (p w : ℕ) : wgood p w 0 1 := by
    simpa using wterm p w 0 1

  have wbase (p w : ℕ) [Fact p.Prime] :
      wgood p w 0 ((1+X)^2) ∧ wgood p w 1 V := by
    have hx : wgood p w 1 X := by simpa using wterm p w 1 1
    have hx2 : wgood p w 2 (X^2) := by simpa using wterm p w 2 1
    have hh := wadd (wone p w) (wmono hx (by decide))
    constructor
    · rw [sq]
      exact wmul (a:=0) (b:=0) hh hh
    · rw [show V=X+X+X^2 by unfold V; ring]
      exact wadd (wadd hx hx) (wmono hx2 (by decide))
  exact @wbase

/- At the steeper slope there is only one logarithm term below weight one. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma log_after_deletion :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let mid (p : ℕ) : ℚ⟦X⟧ := C (1/(p:ℚ)) * X^p
    ∀ (p : ℕ) [_hpr : Fact p.Prime] (_hp : 2 < p),
        wgood p (2*p-2) 1 (log ℚ - mid p) := by
  intro wgood mid
  have skip_p (p v n : ℕ) (hp : 2 < p) (hn : n ≠ 0) (hne : n ≠ p)
      (hd : p^v ∣ n) : 1 + (2*p-2)*v ≤ n := by
    cases v with
    | zero => simp; omega
    | succ v =>
      cases v with
      | zero =>
        rw [pow_one] at hd
        obtain ⟨a, ha⟩ := hd
        have h2 : 2 ≤ a := by
          by_contra! h
          rcases (show a=0 ∨ a=1 by omega) with h'|h'
          · rw [h', mul_zero] at ha; exact hn ha
          · rw [h', mul_one] at ha; exact hne ha
        have := Nat.mul_le_mul_left p h2
        simp
        omega
      | succ v =>
        refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
        change 1+(2*p-2)*(v+2) ≤ p^(v+2)
        clear hd
        induction v with
        | zero =>
          norm_num [sq]
          by_cases he : p=3
          · subst p; decide
          have := Nat.mul_le_mul_right p (by omega : 4 ≤ p)
          omega
        | succ v ih =>
          have hx := Nat.pow_le_pow_right (by omega : 0<p) (by omega : 1 ≤ v+2)
          rw [pow_one] at hx
          have hm : 3*p^(v+2) ≤ p^(v+2+1) := by
            rw [pow_succ, mul_comm]
            exact Nat.mul_le_mul_left _ hp
          change 1+(2*p-2)*(v+2+1) ≤ p^(v+2+1)
          rw [Nat.mul_succ]
          omega

  have skip_log (p : ℕ) [hpr : Fact p.Prime] (hp : 2 < p) :
      wgood p (2*p-2) 1 (log ℚ - mid p) := by
    intro n hn
    unfold mid at hn ⊢
    rw [map_sub, coeff_C_mul, coeff_X_pow] at hn ⊢
    by_cases he : n=p
    · subst n
      have ho : Even (p+1) := (hpr.out.odd_of_ne_two (by omega)).add_one
      simp [coeff_log, hpr.out.ne_zero, ho.neg_one_pow] at hn
    rw [if_neg he, mul_zero, sub_zero] at hn ⊢
    have h0 : n ≠ 0 := by rintro rfl; simp [coeff_log] at hn
    rw [(wlog p n h0).2, mul_neg]
    have hz : (1:ℤ)+ (↑(2*p-2):ℤ) * (padicValNat p n:ℤ) ≤ n := by
      exact_mod_cast skip_p p (padicValNat p n) n hp h0 he pow_padicValNat_dvd
    omega
  exact @skip_log

lemma wneg :
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    ∀ {p w : ℕ} {a : ℤ} {f : ℚ⟦X⟧} (_h : wgood p w a f),
        wgood p w a (-f) := by
  intro wgood
  have _proof {p w : ℕ} {a : ℤ} {f : ℚ⟦X⟧} (h : wgood p w a f) :
      wgood p w a (-f) := by
    intro n hn
    rw [map_neg, padicValRat.neg]
    exact h n (by simpa using hn)
  exact @_proof

/- To this order there can be at most one factor of X^p/p. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma delete_one_term :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let V : ℚ⟦X⟧ := (1 + X)^2 - 1
    let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k
    let mid (p : ℕ) : ℚ⟦X⟧ := C (1/(p:ℚ)) * X^p
    let Y (p : ℕ) : ℚ⟦X⟧ := (1+X)^2 * mid p
    let testQ (p d k n : ℕ) : ℚ :=
      d * coeff (n-p) ((1+X)^2 * A (d-1) k)
    ∀ (p d k n : ℕ) [Fact p.Prime] (_hp : 2 < p)
        (_hd : 0 < d) (_hn : n < d+k+2*p-2) (_hp' : p ≤ n),
        coeff n ((U-Y p)^d * V^k) =
        coeff n (A d k) - testQ p d k n / p := by
  intro U V A mid Y testQ
  let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
    ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)

  have wmul : ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
      (_hf : wgood p w a f) (_hg : wgood p w b g),
      wgood p w (a+b) (f*g) := @weight_product

  have wterm : ∀ (p w n : ℕ) (x : ℚ),
      wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := @weight_monomial

  let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
    wgood p w a F ∧ wgood p w (a+g) (f-F)

  have near_pow : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (t : ℕ),
      nearW p w g (t*a) (f^t) (F^t) := @approx_power

  have wbase : ∀ (p w : ℕ) [Fact p.Prime],
      wgood p w 0 ((1+X)^2) ∧ wgood p w 1 V := @elementary_weights

  have wpower {p w : ℕ} [Fact p.Prime] {f : ℚ⟦X⟧} {a : ℤ}
      (h : wgood p w a f) (k : ℕ) : wgood p w (k*a) (f^k) :=
    near_good (near_pow (near_same (g:=1) h) k)

  have drop_high (p d k n i : ℕ) [Fact p.Prime] (hp : 2 < p)
      (hi : 2 ≤ i) (hd : i ≤ d) (hn : n < d+k+2*p-2) :
      coeff n ((-Y p)^i * U^(d-i) * V^k) = 0 := by
    obtain ⟨h1,h2⟩ := wbase p 0
    have hy : wgood p 0 (p:ℤ) (mid p) := by simpa [mid] using wterm p 0 p (1/(p:ℚ))
    have hh : wgood p 0 1 (log ℚ) := by
      intro s hs
      have : s ≠ 0 := by rintro rfl; simp [coeff_log] at hs
      omega
    have h := wmul (wmul (wpower (wneg (wmul h1 hy)) i) (wpower (wmul h1 hh) (d-i))) (wpower h2 k)
    by_contra hne
    specialize h n hne
    simp only [zero_add, mul_one, Nat.cast_zero, zero_mul, add_zero] at h
    have hb := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ i by omega)
      (show (0:ℤ) ≤ (p:ℤ)-1 by omega)
    rw [mul_sub, mul_one] at hb
    linarith [show (↑(d-i):ℤ)=d-(i:ℤ) by omega, show (n:ℤ) < d+(k:ℤ)+2*p-2 by omega]

  have strip (p d k n : ℕ) [Fact p.Prime] (hp : 2 < p)
      (hd : 0 < d) (hn : n < d+k+2*p-2) (hp' : p ≤ n) :
      coeff n ((U-Y p)^d * V^k) =
      coeff n (A d k) - testQ p d k n / p := by
    let f (i : ℕ) := (-Y p)^i * U^(d-i) * V^k
    have hterm : coeff n ((U-Y p)^d * V^k) =
        ∑ i ∈ range (d+1), coeff n (f i) * d.choose i := by
      rw [sub_eq_neg_add, add_pow, Finset.sum_mul, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show (-Y p)^i * U^(d-i) * (↑(d.choose i):ℚ⟦X⟧) * V^k =
          f i * C (d.choose i : ℚ) by unfold f; rw [map_natCast]; ring, coeff_mul_C]
    have he : coeff n (f 1) = -(coeff (n-p) ((1+X)^2 * A (d-1) k) / p) := by
      have h1 : f 1 = -(C (1/(p:ℚ)) * (((1+X)^2 * A (d-1) k) * X^p)) := by
        unfold f Y mid A
        ring
      rw [h1, map_neg, coeff_C_mul, coeff_mul_X_pow', if_pos hp']
      ring
    have ht : range 2 ⊆ range (d+1) := range_mono (by omega)
    rw [hterm, ← sum_subset ht]
    · rw [sum_range_succ, sum_range_one, he, Nat.choose_one_right, Nat.choose_zero_right,
        Nat.cast_one, mul_one, show f 0 = A d k by simp [f,A]]
      unfold testQ
      ring
    intro i hi h2
    rw [mem_range] at hi h2
    rw [show coeff n (f i) = 0 from drop_high p d k n i hp (by omega) (by omega) hn, zero_mul]
  exact @strip

/- If the target vanishes, the shorter coefficient is zero or divisible by p. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma prime_test :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let V : ℚ⟦X⟧ := (1 + X)^2 - 1
    let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k
    let testQ (p d k n : ℕ) : ℚ :=
      d * coeff (n-p) ((1+X)^2 * A (d-1) k)
    ∀ (p d k n : ℕ) [_hpr : Fact p.Prime] (_hp : 2 < p)
        (_hd : 0 < d) (_hn : n < d+k+2*p-2) (_hp' : p ≤ n)
        (_hz : coeff n (A d k) = 0),
        testQ p d k n = 0 ∨ 0 < padicValRat p (testQ p d k n) := by
  intro U V A testQ
  let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
    ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)

  have wmul : ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
      (_hf : wgood p w a f) (_hg : wgood p w b g),
      wgood p w (a+b) (f*g) := @weight_product

  let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
    wgood p w a F ∧ wgood p w (a+g) (f-F)

  have near_pow : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (t : ℕ),
      nearW p w g (t*a) (f^t) (F^t) := @approx_power

  have wbase : ∀ (p w : ℕ) [Fact p.Prime],
      wgood p w 0 ((1+X)^2) ∧ wgood p w 1 V := @elementary_weights

  let mid (p : ℕ) : ℚ⟦X⟧ := C (1/(p:ℚ)) * X^p

  have skip_log : ∀ (p : ℕ) [_hpr : Fact p.Prime] (_hp : 2 < p),
      wgood p (2*p-2) 1 (log ℚ - mid p) := @log_after_deletion

  let Y (p : ℕ) : ℚ⟦X⟧ := (1+X)^2 * mid p

  have wpower {p w : ℕ} [Fact p.Prime] {f : ℚ⟦X⟧} {a : ℤ}
      (h : wgood p w a f) (k : ℕ) : wgood p w (k*a) (f^k) :=
    near_good (near_pow (near_same (g:=1) h) k)

  have strip : ∀ (p d k n : ℕ) [Fact p.Prime] (_hp : 2 < p)
      (_hd : 0 < d) (_hn : n < d+k+2*p-2) (_hp' : p ≤ n),
      coeff n ((U-Y p)^d * V^k) =
      coeff n (A d k) - testQ p d k n / p := @delete_one_term

  have sieve_obstruction (p d k n : ℕ) [hpr : Fact p.Prime] (hp : 2 < p)
      (hd : 0 < d) (hn : n < d+k+2*p-2) (hp' : p ≤ n)
      (hz : coeff n (A d k) = 0) :
      testQ p d k n = 0 ∨ 0 < padicValRat p (testQ p d k n) := by
    by_cases h0 : testQ p d k n = 0
    · exact Or.inl h0
    right
    have hu : wgood p (2*p-2) 1 (U-Y p) := by
      unfold U Y
      rw [← mul_sub]
      exact wmul (a:=0) (b:=1) (wbase p _).1 (skip_log p hp)
    have hw := wmul (wpower hu d) (wpower (wbase p (2*p-2)).2 k)
    have hs := strip p d k n hp hd hn hp'
    rw [hz, zero_sub] at hs
    have hpn := (Nat.cast_ne_zero (R:=ℚ)).mpr hpr.out.ne_zero
    specialize hw n (by rw [hs]; exact neg_ne_zero.mpr (div_ne_zero h0 hpn))
    rw [hs, padicValRat.neg, padicValRat.div h0 hpn, padicValRat.self hpr.out.one_lt] at hw
    by_contra! hbad
    have hh := mul_le_mul_of_nonneg_left (show padicValRat p (testQ p d k n)-1 ≤ -1 by omega)
      (Int.natCast_nonneg (2*p-2))
    omega
  exact @sieve_obstruction

/- For the difference L-E/2 the two leading terms are X² and X^p/p. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma difference_vertices :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
      wgood p w a F ∧ wgood p w (a+g) (f-F)
    let B : ℚ⟦X⟧ := X + C (1/2 : ℚ) * X^2
    let D : ℚ⟦X⟧ := U - B
    let mid (p : ℕ) : ℚ⟦X⟧ := C (1/(p:ℚ)) * X^p
    ∀ (p : ℕ) [_hp : Fact p.Prime] (_hp3 : 2 < p),
        nearW p (p-2) 1 2 D (mid p + X^2) := by
  intro U wgood nearW B D mid
  have wmul : ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
      (_hf : wgood p w a f) (_hg : wgood p w b g),
      wgood p w (a+b) (f*g) := @weight_product

  have wterm : ∀ (p w n : ℕ) (x : ℚ),
      wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := @weight_monomial

  have wone (p w : ℕ) : wgood p w 0 1 := by
    simpa using wterm p w 0 1

  have wB (p w : ℕ) [hp : Fact p.Prime] (hp3 : 2 < p) :
      nearW p w 1 1 B X := by
    refine ⟨by simpa using wterm p w 1 1, ?_⟩
    unfold B
    rw [add_sub_cancel_left]
    apply wmono (wterm _ _ _ _)
    have he : padicValRat p 2 = 0 := by
      have h := padicValRat.of_nat (p:=p) (n:=2)
      rw [padicValNat.eq_zero_of_not_dvd (by exact fun h => hp3.not_ge (Nat.le_of_dvd (by decide) h))] at h
      simpa using h
    rw [padicValRat.div one_ne_zero (by norm_num), padicValRat.one, he]
    simp

  have gap_narrow (p v n : ℕ) (hp : 2 < p) (h : 2 < n) (hn : n ≠ p)
      (hd : p^v ∣ n) : 3 + (p-2)*v ≤ n := by
    have hh := Nat.le_of_dvd (show 0 < n by omega) hd
    cases v with
    | zero => simp; omega
    | succ v =>
      cases v with
      | zero => rw [pow_one] at hh; simp; omega
      | succ v =>
        have hbase : 3 + (p-2)*(v+2) ≤ p^(v+2) := by
          clear hd hh
          induction v with
          | zero =>
            norm_num [sq]
            have := Nat.mul_le_mul_right p (show 3 ≤ p by omega)
            omega
          | succ v ih =>
            have hbig := Nat.pow_le_pow_right (by omega : 0<p) (by omega : 1 ≤ v+2)
            rw [pow_one] at hbig
            have hq : 2*p^(v+2) ≤ p^(v+2+1) := by
              rw [pow_succ, mul_comm]
              exact Nat.mul_le_mul_left _ (by omega)
            change 3 + (p-2)*(v+2+1) ≤ p^(v+2+1)
            rw [Nat.mul_succ]
            omega
        exact le_trans hbase hh

  have wlog_cut (p : ℕ) [hp : Fact p.Prime] (hp3 : 2 < p) :
      wgood p (p-2) 3 (log ℚ - (X - C (1/2 : ℚ) * X^2 + mid p)) := by
    intro n hn
    unfold mid at hn ⊢
    rw [map_sub, map_add, map_sub, coeff_X, coeff_C_mul, coeff_C_mul,
      coeff_X_pow, coeff_X_pow] at hn ⊢
    by_cases h : n=0
    · subst n; simp [coeff_log, hp.out.ne_zero.symm] at hn
    by_cases h1 : n=1
    · subst n; norm_num [coeff_log, show 1 ≠ p by omega] at hn
    by_cases h2 : n=2
    · subst n; norm_num [coeff_log, show 2 ≠ p by omega] at hn
    by_cases he : n=p
    · subst n
      have ho : Even (p+1) := (hp.out.odd_of_ne_two h2).add_one
      simp only [coeff_log, if_neg h, if_neg h1, if_neg h2, if_true,
        ho.neg_one_pow, map_div₀, map_one, map_natCast, mul_zero, mul_one,
        zero_add, sub_self, ne_eq, not_true_eq_false] at hn
    simp only [if_neg h1, if_neg h2, if_neg he, mul_zero, sub_zero, add_zero] at hn ⊢
    rw [(wlog p n h).2]
    have hq := gap_narrow p (padicValNat p n) n hp3 (by omega) he pow_padicValNat_dvd
    have hqz : (3:ℤ) + ((p-2:ℕ):ℤ) * (padicValNat p n:ℤ) ≤ n := by exact_mod_cast hq
    rw [mul_neg]
    omega

  have wmid (p : ℕ) [hp : Fact p.Prime] (hp3 : 2 < p) :
      wgood p (p-2) 2 (mid p) := by
    apply wmono (wterm _ _ _ _)
    rw [padicValRat.div one_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero),
      padicValRat.one, padicValRat.self hp.out.one_lt]
    simp only [zero_sub, mul_neg, mul_one]
    omega

  have near_D (p : ℕ) [hp : Fact p.Prime] (hp3 : 2 < p) :
      nearW p (p-2) 1 2 D (mid p + X^2) := by
    let w := p-2
    have hx : wgood p w 1 X := by simpa using wterm p w 1 1
    have hx2 : wgood p w 2 (X^2) := by simpa using wterm p w 2 1
    have he : wgood p w 0 (1+X) := wadd (wone _ _) (wmono hx (by decide))
    have hh := (wB p w hp3).2
    unfold B at hh
    rw [add_sub_cancel_left] at hh
    have ht : wgood p w 1 (2*X+X^2) := by
      rw [two_mul]
      exact wadd (wadd hx hx) (wmono hx2 (by decide))
    refine ⟨wadd (wmid p hp3) hx2, ?_⟩
    rw [show D-(mid p + X^2) =
        ((1+X)*(1+X))*(log ℚ-(X-C (1/2:ℚ)*X^2+mid p)) +
        (2*X+X^2)*mid p + -(C (1/2:ℚ)*X^2 * X^2) by
          unfold D U B
          have hq : (C (1/2:ℚ) : ℚ⟦X⟧) * 2 = 1 := by
            rw [← map_ofNat (C (R:=ℚ)) 2, ← map_mul]
            norm_num
          linear_combination (-(X^2+X^3)) * hq]
    refine wadd (wadd ?_ ?_) ?_
    · exact wmul (a:=0+0) (b:=3) (wmul he he) (wlog_cut p hp3)
    · exact wmul (a:=1) (b:=2) ht (wmid p hp3)
    · exact wmono (wneg (wmul hh hx2)) (by decide)
  exact @near_D

/- Use the two adjacent slopes to control the value of each forward difference. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma two_difference_estimates :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
      ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)
    let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
      wgood p w a F ∧ wgood p w (a+g) (f-F)
    let B : ℚ⟦X⟧ := X + C (1/2 : ℚ) * X^2
    let D : ℚ⟦X⟧ := U - B
    let mid (p : ℕ) : ℚ⟦X⟧ := C (1/(p:ℚ)) * X^p
    ∀ (p u h : ℕ) [Fact p.Prime] (_hp : 2 < p) (_hu : h ≤ u),
        wgood p (p-1) (u:ℤ) (D^h * B^(u-h)) ∧
        nearW p (p-2) 1 ((u:ℤ)+h) (D^h * B^(u-h)) ((mid p + X^2)^h * X^(u-h)) := by
  intro U wgood nearW B D mid
  let V : ℚ⟦X⟧ := (1 + X)^2 - 1

  have wmul : ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
      (_hf : wgood p w a f) (_hg : wgood p w b g),
      wgood p w (a+b) (f*g) := @weight_product

  have wterm : ∀ (p w n : ℕ) (x : ℚ),
      wgood p w ((n:ℤ)+(w:ℤ)*padicValRat p x) (C x * X^n) := @weight_monomial

  have near_mul : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a b : ℤ} {f F t T : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (_ht : nearW p w g b t T),
      nearW p w g (a+b) (f*t) (F*T) := @approx_product

  have near_pow : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (t : ℕ),
      nearW p w g (t*a) (f^t) (F^t) := @approx_power

  let L (p j : ℕ) : ℚ := coeff (p^j) (log ℚ)

  let headL (p j : ℕ) : ℚ⟦X⟧ :=
    C (L p (j+1)) * X^(p^(j+1)) + C (L p j) * X^(p^j)

  have near_log : ∀ (p j g : ℕ) [_hp : Fact p.Prime]
      (_hg : g ≤ p^j) (_h2 : p=2 → 2*g ≤ p^j),
      nearW p ((p-1)*p^j) g ((p:ℤ)^j - (((p:ℤ)-1)*p^j)*(j:ℤ)) (log ℚ) (headL p j) := @log_vertices

  have wB (p w : ℕ) [hp : Fact p.Prime] (hp3 : 2 < p) :
      nearW p w 1 1 B X := by
    refine ⟨by simpa using wterm p w 1 1, ?_⟩
    unfold B
    rw [add_sub_cancel_left]
    apply wmono (wterm _ _ _ _)
    have he : padicValRat p 2 = 0 := by
      have h := padicValRat.of_nat (p:=p) (n:=2)
      rw [padicValNat.eq_zero_of_not_dvd (by exact fun h => hp3.not_ge (Nat.le_of_dvd (by decide) h))] at h
      simpa using h
    rw [padicValRat.div one_ne_zero (by norm_num), padicValRat.one, he]
    simp

  have wbase : ∀ (p w : ℕ) [Fact p.Prime],
      wgood p w 0 ((1+X)^2) ∧ wgood p w 1 V := @elementary_weights

  have wDwide (p : ℕ) [hp : Fact p.Prime] (hp3 : 2 < p) :
      wgood p (p-1) 1 D := by
    have hl := near_good (near_log p 0 1 (by simp) (by omega))
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, sub_zero] at hl
    have hu : wgood p (p-1) 1 U := wmul (a:=0) (b:=1) (wbase p (p-1)).1 hl
    unfold D
    rw [sub_eq_add_neg]
    exact wadd hu (wneg (near_good (wB p (p-1) hp3)))

  have near_D : ∀ (p : ℕ) [_hp : Fact p.Prime] (_hp3 : 2 < p),
      nearW p (p-2) 1 2 D (mid p + X^2) := @difference_vertices

  have wdelta (p u h : ℕ) [Fact p.Prime] (hp : 2 < p) (hu : h ≤ u) :
      wgood p (p-1) (u:ℤ) (D^h * B^(u-h)) ∧
      nearW p (p-2) 1 ((u:ℤ)+h) (D^h * B^(u-h)) ((mid p + X^2)^h * X^(u-h)) := by
    have h1 := near_good (near_mul (near_pow (near_same (g:=1) (wDwide p hp)) h)
      (near_pow (wB p (p-1) hp) (u-h)))
    have h2 := near_mul (near_pow (near_D p hp) h) (near_pow (wB p (p-2) hp) (u-h))
    rw [show (h:ℤ)*1 + ↑(u-h)*1 = u by omega] at h1
    rw [show (h:ℤ)*2 + ↑(u-h)*1 = (u:ℤ)+h by omega] at h2
    exact ⟨h1, h2⟩
  exact @wdelta

/- The p-scaled differences are integral and those above t vanish modulo p. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma difference_bounds :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let B : ℚ⟦X⟧ := X + C (1/2 : ℚ) * X^2
    let D : ℚ⟦X⟧ := U - B
    let deltaC (n u h : ℕ) : ℚ := coeff n (D^h * B^(u-h))
    ∀ (p u t n h : ℕ) [Fact p.Prime] (_hp : 2 < p)
        (_htp : t < p) (_he : n = u+t+(p-2)) (_hu : h ≤ u),
        0 ≤ padicValRat p (p * deltaC n u h) ∧
          (t < h → deltaC n u h ≠ 0 → 0 < padicValRat p (p * deltaC n u h)) := by
  intro U B D deltaC
  let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
    ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)

  let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
    wgood p w a F ∧ wgood p w (a+g) (f-F)

  let mid (p : ℕ) : ℚ⟦X⟧ := C (1/(p:ℚ)) * X^p

  have wdelta : ∀ (p u h : ℕ) [Fact p.Prime] (_hp : 2 < p) (_hu : h ≤ u),
      wgood p (p-1) (u:ℤ) (D^h * B^(u-h)) ∧
      nearW p (p-2) 1 ((u:ℤ)+h) (D^h * B^(u-h)) ((mid p + X^2)^h * X^(u-h)) := @two_difference_estimates

  have val_delta (p u t n h : ℕ) [Fact p.Prime] (hp : 2 < p)
      (htp : t < p) (he : n = u+t+(p-2)) (hu : h ≤ u) :
      0 ≤ padicValRat p (p * deltaC n u h) ∧
        (t < h → deltaC n u h ≠ 0 → 0 < padicValRat p (p * deltaC n u h)) := by
    by_cases hz : deltaC n u h = 0
    · simp [hz]
    rw [padicValRat.mul (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) hz,
      padicValRat.self (by omega)]
    obtain ⟨ha, hb⟩ := wdelta p u h hp hu
    specialize ha n hz
    change (u:ℤ) ≤ (n:ℤ) + (↑(p-1):ℤ) * padicValRat p (deltaC n u h) at ha
    constructor
    · by_contra! hbad
      have hle := mul_le_mul_of_nonneg_left (show padicValRat p (deltaC n u h) ≤ -2 by omega)
        (Int.natCast_nonneg (p-1))
      omega
    · intro hh _
      have hx := near_good hb n hz
      change (u:ℤ)+h ≤ (n:ℤ)+(↑(p-2):ℤ)*padicValRat p (deltaC n u h) at hx
      by_contra! hbad
      have hle := mul_le_mul_of_nonneg_left (show padicValRat p (deltaC n u h) ≤ -1 by omega)
        (Int.natCast_nonneg (p-2))
      omega
  exact @val_delta

lemma den_unit {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : 0 ≤ padicValRat p x) :
    (x.den:ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have hn : ¬p ∣ x.num.natAbs := by
    intro hn
    have h := Nat.dvd_gcd hn hd
    rw [x.reduced.gcd_eq_one] at h
    exact hp.out.not_dvd_one h
  have hv : padicValNat p x.den ≠ 0 := by
    rw [Ne, padicValNat.eq_zero_iff]
    exact fun h => h.elim hp.out.ne_one (fun h => h.elim x.den_ne_zero (fun h => h hd))
  unfold padicValRat padicValInt at hx
  rw [padicValNat.eq_zero_of_not_dvd hn] at hx
  omega

/- The t-th binomial coefficient in the interpolation is a unit modulo p. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma row_polynomial_degree :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let B : ℚ⟦X⟧ := X + C (1/2 : ℚ) * X^2
    let D : ℚ⟦X⟧ := U - B
    let deltaC (n u h : ℕ) : ℚ := coeff n (D^h * B^(u-h))
    let resist (p n u h : ℕ) [Fact p.Prime] : ZMod p :=
      ((p * deltaC n u h : ℚ) : ZMod p)
    let witness (p n u t : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
      ∑ h ∈ range (t+1), Polynomial.C (resist p n u h / h.factorial) * descPochhammer (ZMod p) h
    ∀ (p u t n : ℕ) [Fact p.Prime] (_hp : 2 < p)
        (_ht : 0 < t) (_htp : t < p) (_hu : t ≤ u) (_he : n = u+t+(p-2)),
        (witness p n u t).natDegree = t := by
  intro U B D deltaC resist witness
  let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
    ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)

  let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
    wgood p w a F ∧ wgood p w (a+g) (f-F)

  have near_value : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (n : ℕ) (_hn : coeff n F ≠ 0)
      (_hw : (n:ℤ)+(w:ℤ)*padicValRat p (coeff n F) < a+g),
      coeff n f ≠ 0 ∧ padicValRat p (coeff n f) = padicValRat p (coeff n F) := @valuation_of_approximation

  let mid (p : ℕ) : ℚ⟦X⟧ := C (1/(p:ℚ)) * X^p

  have main_coeff (p u t n : ℕ) (hp : 2 < p) (ht : 0 < t) (hu : t ≤ u)
      (he : n = u+t+(p-2)) :
      coeff n ((mid p + X^2)^t * X^(u-t)) = (t:ℚ) / p := by
    rw [add_pow, Finset.sum_mul, map_sum]
    have hc (i : ℕ) (hi : i ≤ t) :
        coeff n ((mid p)^i * (X^2)^(t-i) * (↑(t.choose i):ℚ⟦X⟧) * X^(u-t)) =
        (1/(p:ℚ))^i * t.choose i * (if n=u+t+(p-2)*i then 1 else 0) := by
      have hm : p*i + 2*(t-i) + (u-t) = u+t+(p-2)*i := by
        have hw : p*i = (p-2)*i + 2*i := by rw [← add_mul, Nat.sub_add_cancel hp.le]
        omega
      have h1 : (mid p)^i * (X^2)^(t-i) * (↑(t.choose i):ℚ⟦X⟧) * X^(u-t) =
          C ((1/(p:ℚ))^i * t.choose i) * X^(u+t+(p-2)*i) := by
        unfold mid
        rw [← hm, map_mul, map_pow, map_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_pow]
        ring
      rw [h1, coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · rw [hc _ ht, if_pos (by omega), pow_one, Nat.choose_one_right]
      ring
    · intro i hi h
      rw [hc i (Nat.le_of_lt_succ (mem_range.mp hi)), if_neg, mul_zero]
      intro he'
      have hq : (p-2)*i = (p-2)*1 := by omega
      exact h (Nat.eq_of_mul_eq_mul_left (by omega) hq)

  have wdelta : ∀ (p u h : ℕ) [Fact p.Prime] (_hp : 2 < p) (_hu : h ≤ u),
      wgood p (p-1) (u:ℤ) (D^h * B^(u-h)) ∧
      nearW p (p-2) 1 ((u:ℤ)+h) (D^h * B^(u-h)) ((mid p + X^2)^h * X^(u-h)) := @two_difference_estimates

  have val_delta_top (p u t n : ℕ) [hpr : Fact p.Prime] (hp : 2 < p)
      (ht : 0 < t) (htp : t < p) (hu : t ≤ u) (he : n = u+t+(p-2)) :
      deltaC n u t ≠ 0 ∧ padicValRat p (deltaC n u t) = -1 := by
    have hx := main_coeff p u t n hp ht hu he
    have htn := (Nat.cast_ne_zero (R:=ℚ)).mpr ht.ne'
    have hpn := (Nat.cast_ne_zero (R:=ℚ)).mpr hpr.out.ne_zero
    have hq := div_ne_zero htn hpn
    have hv : padicValRat p ((t:ℚ)/p) = -1 := by
      rw [padicValRat.div htn hpn, padicValRat.self hpr.out.one_lt, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (fun h => htp.not_ge (Nat.le_of_dvd ht h))]
      norm_num
    rw [← hx] at hv hq
    have hz := near_value (wdelta p u t hp hu).2 n hq (by
      rw [hv, mul_neg, mul_one]
      omega)
    exact ⟨hz.1, hz.2.trans hv⟩

  have res_ne {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hn : x ≠ 0)
      (hx : padicValRat p x = 0) : (x:ZMod p) ≠ 0 := by
    have hd := den_unit hx.ge
    rw [Rat.cast_def]
    refine div_ne_zero ?_ hd
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left]
    rw [Ne, ZMod.natCast_eq_zero_iff] at hd
    unfold padicValRat padicValInt at hx
    rw [padicValNat.eq_zero_of_not_dvd hd] at hx
    have hv : padicValNat p x.num.natAbs = 0 := by omega
    rcases padicValNat.eq_zero_iff.mp hv with h|h|h
    · exact False.elim (hp.out.ne_one h)
    · exact False.elim ((Rat.num_ne_zero.mpr hn) (Int.natAbs_eq_zero.mp h))
    · exact h

  have res_top (p u t n : ℕ) [hpr : Fact p.Prime] (hp : 2 < p)
      (ht : 0 < t) (htp : t < p) (hu : t ≤ u) (he : n = u+t+(p-2)) :
      resist p n u t ≠ 0 := by
    obtain ⟨hn,hv⟩ := val_delta_top p u t n hp ht htp hu he
    have hpn := (Nat.cast_ne_zero (R:=ℚ)).mpr hpr.out.ne_zero
    apply res_ne (mul_ne_zero hpn hn)
    rw [padicValRat.mul hpn hn, padicValRat.self hpr.out.one_lt, hv]
    norm_num

  have fact_unit (p t : ℕ) [hpr : Fact p.Prime] (htp : t < p) :
      (t.factorial:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => htp.not_ge ((Nat.Prime.dvd_factorial hpr.out).mp h)

  have witness_degree (p u t n : ℕ) [Fact p.Prime] (hp : 2 < p)
      (ht : 0 < t) (htp : t < p) (hu : t ≤ u) (he : n = u+t+(p-2)) :
      (witness p n u t).natDegree = t := by
    let f := fun h : ℕ => Polynomial.C (resist p n u h / h.factorial) * descPochhammer (ZMod p) h
    have htop : (f t).natDegree = t := by
      unfold f
      rw [Polynomial.natDegree_C_mul
        (div_ne_zero (res_top p u t n hp ht htp hu he) (fact_unit p t htp)), descPochhammer_natDegree]
    have hlo : (∑ h ∈ range t, f h).natDegree ≤ t-1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      apply le_trans Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C, descPochhammer_natDegree]
      rw [mem_range] at hi
      omega
    change (∑ h ∈ range (t+1), f h).natDegree = t
    rw [sum_range_succ, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), htop]
  exact @witness_degree

lemma res_zero {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : 0 < padicValRat p x) :
    (x:ZMod p) = 0 := by
  have hn : p ∣ x.num.natAbs := by
    by_contra h
    unfold padicValRat padicValInt at hx
    rw [padicValNat.eq_zero_of_not_dvd h] at hx
    omega
  rw [Rat.cast_def, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.ofNat_dvd_left.mpr hn), zero_div]

/- The residue polynomial is evaluated at the arithmetic deficit. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma row_polynomial_value :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let B : ℚ⟦X⟧ := X + C (1/2 : ℚ) * X^2
    let D : ℚ⟦X⟧ := U - B
    let deltaC (n u h : ℕ) : ℚ := coeff n (D^h * B^(u-h))
    let resist (p n u h : ℕ) [Fact p.Prime] : ZMod p :=
      ((p * deltaC n u h : ℚ) : ZMod p)
    let witness (p n u t : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
      ∑ h ∈ range (t+1), Polynomial.C (resist p n u h / h.factorial) * descPochhammer (ZMod p) h
    ∀ (p n u t d : ℕ) [Fact p.Prime] (_hp : 2 < p) (_htp : t < p)
        (_hu : t ≤ u) (_he : n = u+t+(p-2)) (_hd : d ≤ u),
        (witness p n u t).eval (d:ZMod p) =
        ((p * coeff n (U^d * B^(u-d)) : ℚ) : ZMod p) := by
  intro U B D deltaC resist witness
  have val_delta : ∀ (p u t n h : ℕ) [Fact p.Prime] (_hp : 2 < p)
      (_htp : t < p) (_he : n = u+t+(p-2)) (_hu : h ≤ u),
      0 ≤ padicValRat p (p * deltaC n u h) ∧
        (t < h → deltaC n u h ≠ 0 → 0 < padicValRat p (p * deltaC n u h)) := @difference_bounds

  have res_sum (p : ℕ) [Fact p.Prime] (f : ℕ → ℚ) (s : Finset ℕ)
      (hf : ∀ i ∈ s, 0 ≤ padicValRat p (f i)) :
      0 ≤ padicValRat p (∑ i ∈ s, f i) ∧
      ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, (f i : ZMod p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨ha, hb⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
      have h := hf i (mem_insert_self _ _)
      rw [sum_insert hi, sum_insert hi, Rat.cast_add_of_ne_zero (den_unit h) (den_unit ha), hb]
      refine ⟨?_, rfl⟩
      by_cases hh : f i + ∑ j ∈ s, f j = 0
      · simp [hh]
      exact le_trans (le_min h ha) (padicValRat.min_le_padicValRat_add hh)

  have row_formula (n u d : ℕ) (hd : d ≤ u) :
      coeff n (U^d * B^(u-d)) =
      ∑ h ∈ range (u+1), deltaC n u h * d.choose h := by
    rw [show U = D+B by unfold D; ring, add_pow, Finset.sum_mul, map_sum]
    refine Eq.trans ?_ (sum_subset (range_mono (Nat.add_le_add_right hd 1)) ?_)
    · refine sum_congr rfl fun h hh => ?_
      have hh' := mem_range.mp hh
      unfold deltaC
      rw [show u-h = (d-h)+(u-d) by omega, pow_add,
        show D^h * B^(d-h) * (↑(d.choose h):ℚ⟦X⟧) * B^(u-d) =
          D^h * (B^(d-h)*B^(u-d)) * C (d.choose h:ℚ) by rw [map_natCast]; ring, coeff_mul_C]
    · intro h _ hh
      rw [mem_range] at hh
      rw [Nat.choose_eq_zero_of_lt (by omega : d < h), Nat.cast_zero, mul_zero]

  have fact_unit (p t : ℕ) [hpr : Fact p.Prime] (htp : t < p) :
      (t.factorial:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => htp.not_ge ((Nat.Prime.dvd_factorial hpr.out).mp h)

  have witness_eval (p n u t d : ℕ) [Fact p.Prime] (hp : 2 < p) (htp : t < p)
      (hu : t ≤ u) (he : n = u+t+(p-2)) (hd : d ≤ u) :
      (witness p n u t).eval (d:ZMod p) =
      ((p * coeff n (U^d * B^(u-d)) : ℚ) : ZMod p) := by
    let f := fun h : ℕ => (p * deltaC n u h : ℚ) * d.choose h
    have hint (h : ℕ) (hh : h ∈ range (u+1)) : 0 ≤ padicValRat p (f h) := by
      have hle := Nat.le_of_lt_succ (mem_range.mp hh)
      dsimp [f]
      by_cases ha : (p * deltaC n u h : ℚ) = 0
      · simp [ha]
      by_cases hb : (d.choose h:ℚ) = 0
      · simp [hb]
      rw [padicValRat.mul ha hb, padicValRat.of_nat]
      exact add_nonneg (val_delta p u t n h hp htp he hle).1 (Int.natCast_nonneg _)
    have hv : (p:ℚ) * coeff n (U^d * B^(u-d)) = ∑ h ∈ range (u+1), f h := by
      rw [row_formula n u d hd, Finset.mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    have hc (h : ℕ) (hh : h ≤ u) : (f h:ZMod p) = resist p n u h * (d.choose h:ZMod p) := by
      have hden := den_unit (val_delta p u t n h hp htp he hh).1
      dsimp [f, resist]
      rw [Rat.cast_mul_of_ne_zero hden (by simp), Rat.cast_natCast]
    unfold witness
    rw [hv, (res_sum p f _ hint).2, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ (sum_subset (range_mono (Nat.add_le_add_right hu 1)) ?_)
    · refine sum_congr rfl fun h hh => ?_
      have ht := Nat.le_of_lt_succ (mem_range.mp hh)
      rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, hc h (ht.trans hu),
        ← mul_assoc, div_mul_cancel₀ _ (fact_unit p h (ht.trans_lt htp))]
    · intro h hh hh'
      have hle := Nat.le_of_lt_succ (mem_range.mp hh)
      have hgt : t < h := by rw [mem_range] at hh'; omega
      rw [hc h hle]
      unfold resist
      by_cases hz : deltaC n u h = 0
      · simp [hz]
      rw [res_zero ((val_delta p u t n h hp htp he hle).2 hgt hz), zero_mul]
  exact @witness_eval

/- Count roots in the prime field, then count their lifts in the row. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma root_count :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let B : ℚ⟦X⟧ := X + C (1/2 : ℚ) * X^2
    let missed (p n u : ℕ) [Fact p.Prime] :=
      (range (u+1)).filter (fun d => ((p * coeff n (U^d*B^(u-d)) : ℚ) : ZMod p) = 0)
    ∀ (p n u t : ℕ) [Fact p.Prime] (_hp : 2 < p)
        (_ht : 0 < t) (_htp : t < p) (_he : n = u+t+(p-2)),
        (missed p n u).card ≤ t * (u/p+1) := by
  intro U B missed
  let D : ℚ⟦X⟧ := U - B

  let deltaC (n u h : ℕ) : ℚ := coeff n (D^h * B^(u-h))

  let resist (p n u h : ℕ) [Fact p.Prime] : ZMod p :=
    ((p * deltaC n u h : ℚ) : ZMod p)

  let witness (p n u t : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
    ∑ h ∈ range (t+1), Polynomial.C (resist p n u h / h.factorial) * descPochhammer (ZMod p) h

  have witness_degree : ∀ (p u t n : ℕ) [Fact p.Prime] (_hp : 2 < p)
      (_ht : 0 < t) (_htp : t < p) (_hu : t ≤ u) (_he : n = u+t+(p-2)),
      (witness p n u t).natDegree = t := @row_polynomial_degree

  have witness_eval : ∀ (p n u t d : ℕ) [Fact p.Prime] (_hp : 2 < p) (_htp : t < p)
      (_hu : t ≤ u) (_he : n = u+t+(p-2)) (_hd : d ≤ u),
      (witness p n u t).eval (d:ZMod p) =
      ((p * coeff n (U^d * B^(u-d)) : ℚ) : ZMod p) := @row_polynomial_value

  have image_bound (p n u t : ℕ) [hp' : Fact p.Prime] (hp : 2 < p)
      (ht : 0 < t) (htp : t < p) (he : n = u+t+(p-2)) :
      ((missed p n u).image (fun d : ℕ => (d:ZMod p))).card ≤ t := by
    by_cases hu : t ≤ u
    · have hd := witness_degree p u t n hp ht htp hu he
      have hn : witness p n u t ≠ 0 := by
        intro h
        rw [h, Polynomial.natDegree_zero] at hd
        omega
      apply le_trans (Polynomial.card_le_degree_of_subset_roots (p:=witness p n u t) _) hd.le
      intro a ha
      obtain ⟨d, hdz, rfl⟩ := mem_image.mp (show a ∈ (missed p n u).image (fun x : ℕ => (x:ZMod p)) from ha)
      obtain ⟨hdu, hdc⟩ := mem_filter.mp hdz
      have hle := Nat.le_of_lt_succ (mem_range.mp hdu)
      apply (Polynomial.mem_roots hn).2
      rw [Polynomial.IsRoot, witness_eval p n u t d hp htp hu he hle]
      exact hdc
    · exact le_trans card_image_le (le_trans (card_filter_le _ _) (by rw [card_range]; omega))

  have row_bound (p n u t : ℕ) [Fact p.Prime] (hp : 2 < p)
      (ht : 0 < t) (htp : t < p) (he : n = u+t+(p-2)) :
      (missed p n u).card ≤ t * (u/p+1) := by
    let z := missed p n u
    let f := fun d : ℕ => (d:ZMod p)
    have hb := image_bound p n u t hp ht htp he
    have hinj : z.card ≤ ((z.image f) ×ˢ range (u/p+1)).card := by
      refine card_le_card_of_injOn (fun d => (f d,d/p)) ?_ ?_
      · intro d hd
        have hdu := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)
        exact mem_product.mpr ⟨mem_image_of_mem f hd, mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right hdu))⟩
      · intro a _ b _ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        have hmod : a%p=b%p := (ZMod.natCast_eq_natCast_iff a b p).mp h1
        calc
          a = a%p + p*(a/p) := (Nat.mod_add_div a p).symm
          _ = b := by rw [hmod, h2, Nat.mod_add_div]
    rw [card_product, card_range] at hinj
    exact hinj.trans (Nat.mul_le_mul_right _ hb)
  exact @row_bound

/- A uniform upper bound on positions missed by the first test alone. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma prime_test_failures :
    let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ
    let V : ℚ⟦X⟧ := (1 + X)^2 - 1
    let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k
    let testQ (p d k n : ℕ) : ℚ :=
      d * coeff (n-p) ((1+X)^2 * A (d-1) k)
    ∀ (p n u t : ℕ) [Fact p.Prime] (_hp : 2 < p)
        (_ht : 0 < t) (_htp : t < p) (_he : n = u+t+(p-2)),
        ((Icc 1 u).filter (fun d => testQ p d (u-d) n = 0 ∨
          0 < padicValRat p (testQ p d (u-d) n))).card ≤ t * (u/p+1) := by
  intro U V A testQ
  let wgood (p w : ℕ) (b : ℤ) (f : ℚ⟦X⟧) : Prop :=
    ∀ n : ℕ, coeff n f ≠ 0 → b ≤ (n:ℤ) + (w:ℤ) * padicValRat p (coeff n f)

  have wmul : ∀ {p : ℕ} [Fact p.Prime] {w : ℕ} {a b : ℤ} {f g : ℚ⟦X⟧}
      (_hf : wgood p w a f) (_hg : wgood p w b g),
      wgood p w (a+b) (f*g) := @weight_product

  let nearW (p w g : ℕ) (a : ℤ) (f F : ℚ⟦X⟧) : Prop :=
    wgood p w a F ∧ wgood p w (a+g) (f-F)

  have near_pow : ∀ {p : ℕ} [Fact p.Prime] {w g : ℕ} {a : ℤ} {f F : ℚ⟦X⟧}
      (_hf : nearW p w g a f F) (t : ℕ),
      nearW p w g (t*a) (f^t) (F^t) := @approx_power

  let B : ℚ⟦X⟧ := X + C (1/2 : ℚ) * X^2

  have wbase : ∀ (p w : ℕ) [Fact p.Prime],
      wgood p w 0 ((1+X)^2) ∧ wgood p w 1 V := @elementary_weights

  let mid (p : ℕ) : ℚ⟦X⟧ := C (1/(p:ℚ)) * X^p

  let missed (p n u : ℕ) [Fact p.Prime] :=
    (range (u+1)).filter (fun d => ((p * coeff n (U^d*B^(u-d)) : ℚ) : ZMod p) = 0)

  have row_bound : ∀ (p n u t : ℕ) [Fact p.Prime] (_hp : 2 < p)
      (_ht : 0 < t) (_htp : t < p) (_he : n = u+t+(p-2)),
      (missed p n u).card ≤ t * (u/p+1) := @root_count

  have skip_log : ∀ (p : ℕ) [_hpr : Fact p.Prime] (_hp : 2 < p),
      wgood p (2*p-2) 1 (log ℚ - mid p) := @log_after_deletion

  let Y (p : ℕ) : ℚ⟦X⟧ := (1+X)^2 * mid p

  have wpower {p w : ℕ} [Fact p.Prime] {f : ℚ⟦X⟧} {a : ℤ}
      (h : wgood p w a f) (k : ℕ) : wgood p w (k*a) (f^k) :=
    near_good (near_pow (near_same (g:=1) h) k)

  have strip : ∀ (p d k n : ℕ) [Fact p.Prime] (_hp : 2 < p)
      (_hd : 0 < d) (_hn : n < d+k+2*p-2) (_hp' : p ≤ n),
      coeff n ((U-Y p)^d * V^k) =
      coeff n (A d k) - testQ p d k n / p := @delete_one_term

  have res_fail (p d k n : ℕ) [hpr : Fact p.Prime] (hp : 2 < p)
      (hd : 0 < d) (hn : n < d+k+2*p-2) (hp' : p ≤ n)
      (hfail : testQ p d k n = 0 ∨ 0 < padicValRat p (testQ p d k n)) :
      ((p * coeff n (U^d * B^k) : ℚ) : ZMod p) = 0 := by
    have hu : wgood p (2*p-2) 1 (U-Y p) := by
      unfold U Y
      rw [← mul_sub]
      exact wmul (a:=0) (b:=1) (wbase p _).1 (skip_log p hp)
    have hw := wmul (wpower hu d) (wpower (wbase p (2*p-2)).2 k)
    let b := coeff n ((U-Y p)^d * V^k)
    have hpn := (Nat.cast_ne_zero (R:=ℚ)).mpr hpr.out.ne_zero
    have hb : ((p*b:ℚ):ZMod p)=0 ∧ 0 ≤ padicValRat p (p*b) := by
      by_cases hz : b = 0
      · simp [hz]
      have hv : 0 < padicValRat p (p*b) := by
        rw [padicValRat.mul hpn hz, padicValRat.self hpr.out.one_lt]
        by_contra! hbad
        have hh := mul_le_mul_of_nonneg_left (show padicValRat p b ≤ -1 by omega)
          (Int.natCast_nonneg (2*p-2))
        have hl : (d:ℤ)*1 + k*1 ≤ (n:ℤ) + (↑(2*p-2):ℤ)*padicValRat p b := hw n hz
        omega
      exact ⟨res_zero hv, hv.le⟩
    have hq : (testQ p d k n:ZMod p)=0 ∧ 0 ≤ padicValRat p (testQ p d k n) := by
      rcases hfail with h|h
      · simp [h]
      · exact ⟨res_zero h,h.le⟩
    have he : (p:ℚ) * coeff n (A d k) = p*b + testQ p d k n := by
      unfold b; rw [strip p d k n hp hd hn hp']
      field_simp
      ring
    have hu' : ((p * coeff n (A d k) : ℚ) : ZMod p) = 0 := by
      rw [he, Rat.cast_add_of_ne_zero (den_unit hb.2) (den_unit hq.2), hb.1, hq.1, add_zero]
    have hz : 0 ≤ padicValRat p (p * coeff n (A d k)) := by
      rw [he]
      by_cases hz : p*b + testQ p d k n = 0
      · simp [hz]
      exact le_trans (le_min hb.2 hq.2) (padicValRat.min_le_padicValRat_add hz)
    have h2 : padicValRat p (2:ℚ) = 0 := by
      have h := padicValRat.of_nat (p:=p) (n:=2)
      rw [padicValNat.eq_zero_of_not_dvd (fun h => hp.not_ge (Nat.le_of_dvd (by decide) h))] at h
      simpa using h
    have hpow : 0 ≤ padicValRat p ((1/2:ℚ)^k) := by
      rw [padicValRat.pow, padicValRat.div one_ne_zero (by norm_num), padicValRat.one, h2]
      simp
    have he' : B = V * C (1/2:ℚ) := by
      unfold B V
      have hm : (C (1/2:ℚ) : ℚ⟦X⟧) * 2 = 1 := by
        rw [← map_ofNat (C (R:=ℚ)) 2, ← map_mul]
        norm_num
      linear_combination -X * hm
    unfold A at hz hu'
    rw [he', mul_pow V (C (1/2:ℚ)), ← mul_assoc, ← map_pow, coeff_mul_C, ← mul_assoc,
      Rat.cast_mul_of_ne_zero (den_unit hz) (den_unit hpow)]
    exact mul_eq_zero_of_left hu' _

  have residual_bound (p n u t : ℕ) [Fact p.Prime] (hp : 2 < p)
      (ht : 0 < t) (htp : t < p) (he : n = u+t+(p-2)) :
      ((Icc 1 u).filter (fun d => testQ p d (u-d) n = 0 ∨
        0 < padicValRat p (testQ p d (u-d) n))).card ≤ t * (u/p+1) := by
    refine le_trans (card_le_card ?_) (row_bound p n u t hp ht htp he)
    intro d hd
    obtain ⟨hr,h⟩ := mem_filter.mp hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      res_fail p d (u-d) n hp hd1 (by omega) (by omega) h⟩
  exact @residual_bound

/- An unconditional lower bound on the sequence, expressed in terms of preceding primes. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma finite_lower_bound :
    let loss (n u : ℕ) : ℕ :=
      let x := n-u+1
      let p := Nat.findGreatest Nat.Prime x
      if x<3 then u+1 else (x+1-p)*(u/p+1)
    ∀ (n : ℕ),
        (n+1)*(n+2)/2 ≤ a n + ∑ u ∈ range (n+1), loss n u := by
  intro loss
  let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ

  let V : ℚ⟦X⟧ := (1 + X)^2 - 1

  let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k

  have normal : ∀ (n d k : ℕ),
      (n.factorial : ℚ) * coeff n (A d k) =
      (d.factorial : ℚ) * k.factorial * (c n (2*((k:ℤ)+d)-n) k : ℚ) := @derivative_series

  let B : ℚ⟦X⟧ := X + C (1/2 : ℚ) * X^2

  have row_vanish (n u d : ℕ) (hd : d ≤ u)
      (hc : c n (2*(u:ℤ)-n) (u-d) = 0) : coeff n (U^d * B^(u-d)) = 0 := by
    have hx := normal n d (u-d)
    rw [show (↑(u-d):ℤ)+d = u by omega, hc, Int.cast_zero, mul_zero] at hx
    have hz := (mul_eq_zero.mp hx).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hb : B = V * C (1/2:ℚ) := by
      unfold B V
      have hq : (C (1/2:ℚ) : ℚ⟦X⟧) * 2 = 1 := by
        rw [← map_ofNat (C (R:=ℚ)) 2, ← map_mul]
        norm_num
      linear_combination -X * hq
    rw [hb, mul_pow V (C (1/2:ℚ)), ← mul_assoc, ← map_pow, coeff_mul_C]
    unfold A at hz
    rw [hz, zero_mul]

  let zeros (n u : ℕ) :=
    (Finset.range (u+1)).filter (fun d => c n (2*(u:ℤ)-n) (u-d) = 0)

  let missed (p n u : ℕ) [Fact p.Prime] :=
    (range (u+1)).filter (fun d => ((p * coeff n (U^d*B^(u-d)) : ℚ) : ZMod p) = 0)

  have row_bound : ∀ (p n u t : ℕ) [Fact p.Prime] (_hp : 2 < p)
      (_ht : 0 < t) (_htp : t < p) (_he : n = u+t+(p-2)),
      (missed p n u).card ≤ t * (u/p+1) := @root_count

  have closest (x : ℕ) (hx : 3 ≤ x) :
      let p := Nat.findGreatest Nat.Prime x
      p.Prime ∧ 2 < p ∧ p ≤ x ∧ x+1 < 2*p := by
    let p := Nat.findGreatest Nat.Prime x
    have hp : p.Prime := Nat.findGreatest_spec hx Nat.prime_three
    have h3 : 3 ≤ p := Nat.le_findGreatest hx Nat.prime_three
    refine ⟨hp, h3, Nat.findGreatest_le _, ?_⟩
    obtain ⟨q, hq, hqp, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
    have hqx : x < q := by
      by_contra! hh
      exact hqp.not_ge (Nat.le_findGreatest hh hq)
    have hqodd := hq.eq_two_or_odd
    change x+1 < 2*p
    omega

  have zero_bound (n u : ℕ) (hu : u ≤ n) : (zeros n u).card ≤ loss n u := by
    let x := n-u+1
    let p := Nat.findGreatest Nat.Prime x
    change (zeros n u).card ≤ if x<3 then u+1 else (x+1-p)*(u/p+1)
    by_cases hx : x<3
    · rw [if_pos hx]
      exact le_trans (card_filter_le _ _) (by rw [card_range])
    obtain ⟨hpp, hp3, hpx, hxx⟩ := closest x (by omega)
    have : Fact p.Prime := ⟨hpp⟩
    rw [if_neg hx]
    change (zeros n u).card ≤ (x+1-p)*(u/p+1)
    have hsub : zeros n u ⊆ missed p n u := by
      intro d h
      obtain ⟨hd,hc⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨hd, ?_⟩
      rw [row_vanish n u d (Nat.le_of_lt_succ (mem_range.mp hd)) hc, mul_zero, Rat.cast_zero]
    refine le_trans (card_le_card hsub) (row_bound p n u (x+1-p) hp3 ?_ ?_ ?_)
    · omega
    · omega
    · have hxv : x = n-u+1 := rfl
      omega

  have count_lower (n : ℕ) :
      (n+1)*(n+2)/2 ≤ a n + ∑ u ∈ range (n+1), loss n u := by
    let live (u : ℕ) := (range (u+1)).filter (fun d => c n (2*(u:ℤ)-n) (u-d) ≠ 0)
    let f := fun t : Σ _ : ℕ, ℕ => (2*(t.1:ℤ)-n, t.1-t.2)
    have hcard : (∑ u ∈ range (n+1), (live u).card) ≤ a n := by
      rw [← card_sigma]
      unfold a
      refine card_le_card_of_injOn f ?_ ?_
      · intro t ht
        obtain ⟨hu, hd⟩ := mem_sigma.mp ht
        obtain ⟨hr, hn⟩ := mem_filter.mp hd
        rw [mem_range] at hu hr
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
          (by dsimp [f]; constructor <;> omega), mem_range.mpr (by dsimp [f]; omega)⟩, hn⟩
      · rintro ⟨u,d⟩ hut ⟨v,e⟩ hvt he
        have hdu := mem_range.mp (mem_filter.mp (mem_sigma.mp hut).2).1
        have hev := mem_range.mp (mem_filter.mp (mem_sigma.mp hvt).2).1
        dsimp [f] at he hdu hev
        obtain ⟨h1, h2⟩ := Prod.mk.inj he
        have huv : u=v := by omega
        have hde : d=e := by omega
        rw [huv,hde]
    have hsz : (∑ u ∈ range (n+1), (u+1)) = (n+1)*(n+2)/2 := by
      rw [sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, mul_one,
        Nat.add_sub_cancel]
      rw [show (n+1)*(n+2) = (n+1)*n + 2*(n+1) by ring]
      omega
    rw [← hsz]
    refine le_trans ?_ (Nat.add_le_add_right hcard _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    have hx : (zeros n u).card + (live u).card = u+1 := by
      rw [← card_range (u+1)]
      exact card_filter_add_card_filter_not (s:=range (u+1))
        (fun d => c n (2*(u:ℤ)-n) (u-d) = 0)
    have hb := zero_bound n u (Nat.le_of_lt_succ (mem_range.mp hu))
    omega
  exact @count_lower

/- Only the two stated sets of residual indices are used. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_oeis_a290268_R1_H1_R1.H2 := by
  let U : ℚ⟦X⟧ := (1 + X)^2 * log ℚ

  let V : ℚ⟦X⟧ := (1 + X)^2 - 1

  let A (d k : ℕ) : ℚ⟦X⟧ := U^d * V^k

  have normal : ∀ (n d k : ℕ),
      (n.factorial : ℚ) * coeff n (A d k) =
      (d.factorial : ℚ) * k.factorial * (c n (2*((k:ℤ)+d)-n) k : ℚ) := @derivative_series

  let shiftE (p : ℕ) : ℕ := if p=2 then 2 else 1

  let tailN (p d k r : ℕ) : ℕ :=
    coeff r (((1+X)^(2*d) * ((if p=2 then 1 else 2+X)^k)) : ℕ⟦X⟧)

  let loc (p j d k t : ℕ) :=
    p^j * d + ((p-1)*p^j)*t + shiftE p*k

  have grid : ∀ (p j d k n l r : ℕ) [_hp : Fact p.Prime]
      (_hl : l ≤ d) (_he : n = loc p j d k l + r)
      (_hr : r < p^j) (_ht : p=2 → 2*(r+1) ≤ p^j)
      (_hx : ¬p ∣ d.choose l * tailN p d k r),
      coeff n (A d k) ≠ 0 ∧ padicValRat p (coeff n (A d k)) = -((j:ℤ)*d+l) := @prime_power_grid

  have grid_c (p j d k n l r : ℕ) [hp : Fact p.Prime]
      (hl : l ≤ d) (he : n = loc p j d k l + r)
      (hr : r < p^j) (ht : p=2 → 2*(r+1) ≤ p^j)
      (hx : ¬p ∣ d.choose l * tailN p d k r) :
      c n (2*((k:ℤ)+d)-n) k ≠ 0 := by
    intro h0
    have hh := normal n d k
    rw [h0, Int.cast_zero, mul_zero] at hh
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (grid p j d k n l r hl he hr ht hx).1 hh

  have first_stratum : ∀ (n k : ℕ) (_hn : 2*k+4 ≤ n)
      (_hh : ¬(n=2*k+5 ∧ k%2=1)),
      c n (2*((k:ℤ)+1)-n) k ≠ 0 := @first_deficit

  let testQ (p d k n : ℕ) : ℚ :=
    d * coeff (n-p) ((1+X)^2 * A (d-1) k)

  have sieve_obstruction : ∀ (p d k n : ℕ) [_hpr : Fact p.Prime] (_hp : 2 < p)
      (_hd : 0 < d) (_hn : n < d+k+2*p-2) (_hp' : p ≤ n)
      (_hz : coeff n (A d k) = 0),
      testQ p d k n = 0 ∨ 0 < padicValRat p (testQ p d k n) := @prime_test
  intro hz hp n hn i k hi he hk hhole hc
  let d := ((n:ℤ)+i-2*(k:ℤ)).toNat / 2
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hi' : 2*((k:ℤ)+d)-n = i := by dsimp [d]; omega
  have hc' : c n (2*((k:ℤ)+d)-n) k = 0 := by rw [hi', hc]
  by_cases h1 : d=1
  · rw [h1, Nat.cast_one] at hc'
    exact first_stratum n k (by omega) (by omega) hc'
  have hh : n=4*d+2*k+1 → (d+k)%2=1 := by omega
  have hh' := normal n d k
  rw [hc', Int.cast_zero, mul_zero] at hh'
  have hw : coeff n (A d k) = 0 :=
    (mul_eq_zero.mp hh').resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have htest (p : ℕ) (hpr : p.Prime) (hp3 : 2 < p)
      (hlo : p+d+k ≤ n+1) (hhi : n+2 < d+k+2*p) :
      testQ p d k n = 0 ∨ 0 < padicValRat p (testQ p d k n) := by
    have : Fact p.Prime := ⟨hpr⟩
    exact sieve_obstruction p d k n hp3 hd (by omega) (by omega) hw
  have hgrid (p j l r : ℕ) (hpr : p.Prime) (hl : l ≤ d) (hr : r < p^j)
      (ht : p=2 → 2*(r+1) ≤ p^j) (hx : n = loc p j d k l + r) :
      p ∣ d.choose l * tailN p d k r := by
    have : Fact p.Prime := ⟨hpr⟩
    by_contra h
    exact grid_c p j d k n l r hl hx hr ht h hc'
  by_cases h0 : k=0
  · subst k
    apply hz n d hn (by omega) (by omega) (by omega)
    · intro p hpr hp3 hlo hhi
      simpa only [testQ, A, U, pow_zero, mul_one] using htest p hpr hp3 (by omega) (by omega)
    · intro p j l r hpr hl hr ht hx
      simpa only [tailN, pow_zero, mul_one] using
        hgrid p j l r hpr hl hr ht (by simpa [loc] using hx)
    · simpa only [A, U, pow_zero, mul_one] using hw
  exact hp n d k hn (by omega) (by omega) (by omega) hh htest hgrid hw

end OMA.R_oeis_a290268_R1_H1_R1_H2_R1
