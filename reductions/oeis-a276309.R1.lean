import OMAStatements.S_oeis_a276309

/-!
# Ranking prime gap ratios from local weights and a uniform bound

Source: https://oeis.org/A276309
Credit: @winsid96
The model weights follow the desk notes of @perturbedmuffin (#3103116).
The comparison of partial sums is related to a lemma of @dogaozden.

Write a/b in lowest terms and s = a+b. For consecutive gaps, normalize
by the count at 2. The predicted weight is (3/2)/s times a product over
odd primes dividing ab(a+b), with factor (p-1)/(p-2). For alternate
gaps, normalize by the count at 1. Use 2/s and primes dividing ab,
with factor (p-1)^2/(p^2-3p+3). These are model inputs only.

The fifth power of any local factor for p ≥ 5 is at most p. Keeping
the factor at 3 separately bounds both products, since 4ab ≤ s^2.
At heights at least 8 this gives weights at most 4/5 and 8/15,
respectively. Direct evaluation handles all smaller heights, including
the tie at 2/3 for the four alternate runners-up.

H1 only needs a fixed absolute tolerance for each fixed ratio. A
moving competitor could still escape that comparison. H2 instead
bounds each individual gap pair (tb,ta) at high s using a decreasing
sequence u(ts) and an arithmetic factor v(t-1) of bounded prefix mean.
Summing by parts and grouping intervals of length s cancels the
factor s in H2. This bounds any such ratio by half the reference count.
Only finitely many fixed thresholds from H1 remain to be synchronized.
Both statistical inputs remain open.
-/

namespace OMA.R_oeis_a276309_R1

section

/-- Fifth powers of all local factors at primes at least five are
bounded by the prime. We retain the exceptional factor at three. -/
lemma localBound (f : ℕ → ℕ → ℚ) (hf : f = (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3)))
    (d p : ℕ) (prime : p.Prime) :
    0 ≤ f d p ∧ f d p ^ 5 ≤ (p : ℚ) * (if p = 3 then (if d = 1 then 32/3 else 1024/729) else 1) := by
  subst f
  by_cases hp : p < 5
  · have lo := prime.two_le
    have mid : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) prime
    rcases (show p = 2 ∨ p = 3 by omega) with rfl|rfl <;> by_cases hd : d = 1 <;> norm_num [hd]
  have lo : (5 : ℚ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
  have ne : p ≠ 3 := by omega
  have gt : ¬p ≤ 2 := by omega
  have den : 0 < (p : ℚ)^2 - 3*p + 3 := by nlinarith
  have est : (0:ℚ) ≤ (if d = 1 then ((p:ℚ)-1)/(p-2) else
      ((p:ℚ)-1)^2/(p^2-3*p+3)) ∧
      (if d = 1 then ((p:ℚ)-1)/(p-2) else ((p:ℚ)-1)^2/(p^2-3*p+3)) ≤ 4/3 := by
    split
    · exact ⟨div_nonneg (by linarith) (by linarith),
        (div_le_iff₀ (by linarith : (0:ℚ) < p-2)).mpr (by linarith)⟩
    · exact ⟨div_nonneg (sq_nonneg _) den.le, (div_le_iff₀ den).mpr
        (by nlinarith [sq_nonneg ((p:ℚ)-5)])⟩
  simp only [if_neg gt, if_neg ne, mul_one]
  exact ⟨est.1, (pow_le_pow_left₀ est.1 est.2 5).trans (le_trans (by norm_num) lo)⟩

end

section

lemma productBound (f : ℕ → ℕ → ℚ) (hf : f = (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3)))
    (d x : ℕ) (hx : x ≠ 0) :
    (∏ p ∈ x.primeFactors, f d p)^5 ≤ (x:ℚ) * (if d = 1 then 32/3 else 1024/729) := by
  let C : ℚ := if d = 1 then 32/3 else 1024/729
  have hC : 1 ≤ C := by unfold C; split <;> norm_num
  have bound : ∀ p ∈ x.primeFactors, 0 ≤ f d p ∧
      f d p ^ 5 ≤ (p:ℚ) * (if p = 3 then C else 1) :=
    fun p hp => localBound f hf d p (Nat.prime_of_mem_primeFactors hp)
  rw [← Finset.prod_pow]
  apply le_trans (Finset.prod_le_prod
    (fun p hp => pow_nonneg (bound p hp).1 5) (fun p hp => (bound p hp).2))
  rw [Finset.prod_mul_distrib, ← Nat.cast_prod, Finset.prod_ite_eq' _ 3 (fun _ => C)]
  refine mul_le_mul ?_ ?_ ?_ (Nat.cast_nonneg _)
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hx) x.prod_primeFactors_dvd
  · split <;> first | exact hC | exact le_rfl
  · split <;> linarith

/-- Uniform upper bound outside the first seven heights, for both lags. -/
lemma high (f : ℕ → ℕ → ℚ) (hf : f = (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3)))
    (w : ℕ → ℕ → ℕ → ℚ) (hw : w = (fun (d a b : ℕ) =>
    (if d = 1 then (3/2 : ℚ) else 2) *
      (∏ p ∈ (a*b*(if d = 1 then a+b else 1)).primeFactors, f d p) / (a+b : ℚ)))
    (d a b : ℕ) (ha : 0 < a) (hb : 0 < b) (height : 8 ≤ a+b) : w d a b ≤ (if d = 1 then 4/5 else 8/15) := by
  let s : ℚ := a+b
  have hs : 8 ≤ s := by unfold s; exact_mod_cast height
  have pos : 0 < s := by linarith
  have quad : 4*(a:ℚ)*b ≤ s^2 := by
    unfold s
    nlinarith [sq_nonneg ((a:ℚ)-b)]
  let x := a*b*(if d = 1 then a+b else 1)
  have hx : x ≠ 0 := by unfold x; split <;> positivity
  have h := productBound f hf d x hx
  subst w
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by split <;> norm_num)
  dsimp only
  rw [div_pow, div_le_iff₀ (show 0 < s^5 by positivity), mul_pow]
  calc
    _ ≤ (if d = 1 then (3/2:ℚ) else 2)^5 * (x * (if d = 1 then 32/3 else 1024/729)) :=
      mul_le_mul_of_nonneg_left h (by split <;> norm_num)
    _ ≤ (if d = 1 then (4/5:ℚ) else 8/15)^5 * s^5 := by
      unfold x
      push_cast
      have square : 64 ≤ s^2 := by nlinarith
      have cube : 512 ≤ s^3 := by
        linarith only [mul_le_mul_of_nonneg_right square pos.le, hs]
      by_cases hd : d = 1
      · simp only [hd, ↓reduceIte]
        have ls := mul_le_mul_of_nonneg_right quad pos.le
        change 4*(a:ℚ)*b*s ≤ s^2*s at ls
        change _ * ((a:ℚ)*b*s*_) ≤ _
        linarith only [ls, mul_le_mul_of_nonneg_right square (show 0 ≤ s^3 by positivity),
          show 0 ≤ s^3 by positivity]
      · simp only [if_neg hd, mul_one]
        linarith only [quad, mul_le_mul_of_nonneg_right cube (sq_nonneg s), sq_nonneg s]

end

section

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma low (f : ℕ → ℕ → ℚ) (hf : f = (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3)))
    (w : ℕ → ℕ → ℕ → ℚ) (hw : w = (fun (d a b : ℕ) =>
    (if d = 1 then (3/2 : ℚ) else 2) *
      (∏ p ∈ (a*b*(if d = 1 then a+b else 1)).primeFactors, f d p) / (a+b : ℚ))) :
    ∀ i j : Fin 8, 0 < i.val → 0 < j.val → i.val+j.val < 8 → i.val.Coprime j.val →
      let r := (i.val:ℚ)/j.val
      (if r ∈ ({1 / 2, 2} : Finset ℚ) then w 1 i.val j.val = 1
        else w 1 i.val j.val ≤ 4/5) ∧
      (if r = 1 then w 2 i.val j.val = 1
       else if r ∈ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ) then w 2 i.val j.val = 2/3
       else w 2 i.val j.val ≤ 8/15) := by
  subst w
  subst f
  decide +kernel

end

section

open Finset

-- Related comparison by @dogaozden. Here we prove the one-sided
-- specialization directly by tracking the unused initial mass.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fd092385f258c170728a75a11093ac544cec3000/proofs/erdos-558.R3.H3.lean#L104-L116 (via LTS Wiki)
lemma prefixMean (u v : ℕ → ℚ) (mono : Antitone u) (pos : ∀ i, 0 ≤ u i)
    (cap : ∀ n : ℕ, ∑ i ∈ range n, v i ≤ (n:ℚ)) (n : ℕ) :
    ∑ i ∈ range n, v i * u i ≤ ∑ i ∈ range n, u i := by
  have aux : ∀ k : ℕ, (∑ i ∈ range k, v i * u i) +
      (k - ∑ i ∈ range k, v i) * u k ≤ ∑ i ∈ range k, u i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have rem := mul_le_mul_of_nonneg_left (mono (Nat.le_succ k))
        (sub_nonneg.mpr (cap (k+1)))
      simp only [sum_range_succ, Nat.cast_succ] at rem ⊢
      linarith
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (cap n)) (pos n))).trans (aux n)

lemma thinSequence (u : ℕ → ℚ) (mono : Antitone u) (s n : ℕ) :
    (s:ℚ) * ∑ i ∈ range n, u ((i+1)*s) ≤ ∑ i ∈ range (n*s), u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, Nat.succ_mul, sum_range_add]
    apply add_le_add ih
    have aux : ∑ _i ∈ range s, u (n*s+s) ≤ ∑ i ∈ range s, u (n*s+i) := by
      exact sum_le_sum fun i hi => mono (Nat.add_le_add_left (mem_range.mp hi).le _)
    simpa using aux

lemma envelope (u v : ℕ → ℚ) (mono : Antitone u) (pos : ∀ i, 0 ≤ u i)
    (cap : ∀ n : ℕ, ∑ i ∈ range n, v i ≤ (n:ℚ)) (s n : ℕ) :
    (s:ℚ) * ∑ i ∈ range n, v i * u ((i+1)*s) ≤ ∑ i ∈ range (n*s), u i := by
  have h : Antitone (fun i : ℕ => u ((i+1)*s)) :=
    fun _ _ h => mono (Nat.mul_le_mul_right s (Nat.succ_le_succ h))
  exact (mul_le_mul_of_nonneg_left (prefixMean _ v h (fun _ => pos _) cap n)
    (Nat.cast_nonneg _)).trans (thinSequence u mono s n)

end

section

lemma reduced (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ (y:ℚ)/x = (a:ℚ)/b := by
  let g := Nat.gcd y x
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hy
  let a := y / g
  let b := x / g
  have ea : a*g = y := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have eb : b*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 from Nat.eq_zero_of_le_zero h, zero_mul] at ea
    omega
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 from Nat.eq_zero_of_le_zero h, zero_mul] at eb
    omega
  refine ⟨a, b, ha, hb, Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast (show y*b = a*x by rw [← ea, ← eb]; ac_rfl)

lemma proportional {a b x y : ℕ} (hx : 0 < x) (hb : 0 < b) (cop : a.Coprime b)
    (eq : (y:ℚ)/x = (a:ℚ)/b) :
    ∃ m : ℕ, x = (m+1)*b ∧ y = (m+1)*a := by
  have cross : y*b = a*x := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp eq
  have dv : b ∣ x := cop.symm.dvd_of_dvd_mul_left (by rw [← cross]; exact dvd_mul_left _ _)
  obtain ⟨t, ht⟩ := dv
  have pos : t ≠ 0 := by
    intro h
    rw [ht, h, mul_zero] at hx
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨m, ht.trans (Nat.mul_comm _ _), Nat.eq_of_mul_eq_mul_right hb ?_⟩
  rw [cross, ht]
  ac_rfl

end

section

open Finset

lemma totalMass (x y : ℕ → ℕ) (hx : ∀ i, 0 < x i) (N a b : ℕ)
    (hb : 0 < b) (cop : a.Coprime b) (u v : ℕ → ℚ) (C B : ℚ) (hc : 0 ≤ C)
    (mono : Antitone u) (pos : ∀ i, 0 ≤ u i)
    (cap : ∀ n : ℕ, ∑ i ∈ range n, v i ≤ (n:ℚ))
    (mass : ∀ n : ℕ, ∑ i ∈ range n, u i ≤ B)
    (cell : ∀ m : ℕ, (((range N).filter (fun i =>
        x i = (m+1)*b ∧ y i = (m+1)*a)).card:ℚ) ≤
          C * (v m * u ((m+1)*(a+b)))) :
    (((range N).filter (fun i => (y i:ℚ)/x i = (a:ℚ)/b)).card:ℚ) ≤ C / (a+b:ℚ) * B := by
  let T := ∑ i ∈ range N, x i
  let A := fun m : ℕ => (range N).filter (fun i => x i = (m+1)*b ∧ y i = (m+1)*a)
  let X := (range N).filter (fun i => (y i:ℚ)/x i = (a:ℚ)/b)
  have cover : X ⊆ (range T).biUnion A := by
    intro i hi
    obtain ⟨mem, eq⟩ := mem_filter.mp hi
    obtain ⟨m, ex, ey⟩ := proportional (hx i) hb cop eq
    have le : x i ≤ T := single_le_sum (f := x) (fun _ _ => Nat.zero_le _) mem
    have small : m+1 ≤ x i := ex.symm ▸ Nat.le_mul_of_pos_right _ hb
    exact mem_biUnion.mpr ⟨m, mem_range.mpr (by omega), mem_filter.mpr ⟨mem, ex, ey⟩⟩
  let W := ∑ i ∈ range T, v i * u ((i+1)*(a+b))
  have bound : (a+b:ℚ) * W ≤ B := by
    simpa only [Nat.cast_add] using (envelope u v mono pos cap (a+b) T).trans (mass _)
  calc
    (X.card:ℚ) ≤ ((∑ m ∈ range T, (A m).card:ℕ):ℚ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ C * W := by
      rw [Nat.cast_sum]
      unfold W
      rw [mul_sum]
      exact sum_le_sum fun m _ => cell m
    _ ≤ C / (a+b:ℚ) * B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (a+b:ℚ))]
      linarith only [mul_le_mul_of_nonneg_left bound hc]

end

section

open Filter

/-- Turn eventual estimates for each fixed reduced fraction into one
simultaneous bound. Only the small heights use the fitted weights. -/
lemma uniformFit (R : ℕ → ℚ → ℕ → ℚ) (B : ℕ → ℕ → ℚ)
    (w : ℕ → ℕ → ℕ → ℚ)
    (fit : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ∀ᶠ N in atTop, ∀ d ∈ ({1, 2} : Finset ℕ),
        (w d a b - 1/20) * B d N ≤ R d ((a:ℚ)/b) N ∧
        R d ((a:ℚ)/b) N ≤ (w d a b + 1/20) * B d N)
    (tail : ∃ K : ℕ, ∀ᶠ N in atTop, ∀ d ∈ ({1, 2} : Finset ℕ),
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → K ≤ a+b →
        R d ((a:ℚ)/b) N ≤ 1/2 * B d N) :
    ∀ᶠ N in atTop, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ∀ d ∈ ({1, 2} : Finset ℕ),
        ((w d a b - 1/20) * B d N ≤ R d ((a:ℚ)/b) N ∧
          R d ((a:ℚ)/b) N ≤ (w d a b + 1/20) * B d N) ∨
        (8 ≤ a+b ∧ R d ((a:ℚ)/b) N ≤ 1/2 * B d N) := by
  obtain ⟨K, tail⟩ := tail
  have small : ∀ᶠ N in atTop, ∀ i j : Fin (K+8),
      0 < i.val → 0 < j.val → i.val.Coprime j.val →
      ∀ d ∈ ({1, 2} : Finset ℕ),
        (w d i.val j.val - 1/20) * B d N ≤ R d ((i.val:ℚ)/j.val) N ∧
        R d ((i.val:ℚ)/j.val) N ≤ (w d i.val j.val + 1/20) * B d N := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases ok : 0 < i.val ∧ 0 < j.val ∧ i.val.Coprime j.val
    · exact (fit i j ok.1 ok.2.1 ok.2.2).mono fun _ h _ _ _ => h
    · exact Eventually.of_forall fun _ a b c => False.elim (ok ⟨a,b,c⟩)
  filter_upwards [small, tail] with N h t
  intro a b ha hb cp d hd
  by_cases big : K+8 ≤ a+b
  · exact Or.inr ⟨by omega, t d hd a b ha hb cp (by omega)⟩
  exact Or.inl (h ⟨a, by omega⟩ ⟨b, by omega⟩ ha hb cp d hd)

end

section

lemma named (f : ℕ → ℕ → ℚ) (hf : f = (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3)))
    (w : ℕ → ℕ → ℕ → ℚ) (hw : w = (fun (d a b : ℕ) =>
    (if d = 1 then (3/2 : ℚ) else 2) *
      (∏ p ∈ (a*b*(if d = 1 then a+b else 1)).primeFactors, f d p) / (a+b : ℚ)))
    (R : ℕ → ℚ → ℕ → ℚ) (B : ℕ → ℕ → ℚ) (N : ℕ)
    (pos : ∀ d, 0 ≤ B d N)
    (fit : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ∀ d ∈ ({1, 2} : Finset ℕ),
        ((w d a b - 1/20) * B d N ≤ R d ((a:ℚ)/b) N ∧
          R d ((a:ℚ)/b) N ≤ (w d a b + 1/20) * B d N) ∨
        (8 ≤ a+b ∧ R d ((a:ℚ)/b) N ≤ 1/2 * B d N)) :
    (∀ r : ℚ, r ∈ ({1 / 2, 2} : Finset ℚ) → 9/10 * B 1 N ≤ R 1 r N) ∧
    (∀ r : ℚ, r ∈ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ) → 3/5 * B 2 N ≤ R 2 r N ∧ R 2 r N ≤ 3/4 * B 2 N) := by
  have known : ∀ r ∈ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ),
      ∃ i j : Fin 8, 0 < i.val ∧ 0 < j.val ∧ i.val+j.val < 8 ∧
        i.val.Coprime j.val ∧ (i.val:ℚ)/j.val = r := by
    decide +kernel
  constructor
  · intro r hr
    have mem : r ∈ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ) := by
      exact (show ({1 / 2, 2} : Finset ℚ) ⊆ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ) by decide +kernel) hr
    obtain ⟨i,j,hi,hj,sum,cp,rfl⟩ := known r mem
    have model := (low f hf w hw i j hi hj sum cp).1
    rw [if_pos hr] at model
    rcases fit i j hi hj cp 1 (by decide) with ⟨lb, _⟩ | ⟨bad, _⟩
    · rw [model] at lb
      linarith only [lb, pos 1]
    · omega
  intro r hr
  have ne : r ≠ 1 := by
    intro e
    subst r
    exact (by decide +kernel : (1:ℚ) ∉ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ)) hr
  obtain ⟨i,j,hi,hj,sum,cp,rfl⟩ := known r hr
  have model := (low f hf w hw i j hi hj sum cp).2
  rw [if_neg ne, if_pos hr] at model
  rcases fit i j hi hj cp 2 (by decide) with ⟨lb, ub⟩ | ⟨bad, _⟩
  · rw [model] at lb ub
    constructor <;> linarith only [lb, ub, pos 2]
  · omega

end

section

lemma challengers (f : ℕ → ℕ → ℚ) (hf : f = (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3)))
    (w : ℕ → ℕ → ℕ → ℚ) (hw : w = (fun (d a b : ℕ) =>
    (if d = 1 then (3/2 : ℚ) else 2) *
      (∏ p ∈ (a*b*(if d = 1 then a+b else 1)).primeFactors, f d p) / (a+b : ℚ)))
    (R : ℕ → ℚ → ℕ → ℚ) (B : ℕ → ℕ → ℚ) (N : ℕ)
    (pos : ∀ d, 0 ≤ B d N)
    (support : ∀ d r, R d r N ≠ 0 →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ r = (a:ℚ)/b)
    (fit : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ∀ d ∈ ({1, 2} : Finset ℕ),
        ((w d a b - 1/20) * B d N ≤ R d ((a:ℚ)/b) N ∧
          R d ((a:ℚ)/b) N ≤ (w d a b + 1/20) * B d N) ∨
        (8 ≤ a+b ∧ R d ((a:ℚ)/b) N ≤ 1/2 * B d N)) :
    (∀ r : ℚ, r ∉ ({1 / 2, 2} : Finset ℚ) → R 1 r N ≤ 9/10 * B 1 N) ∧
    (∀ r : ℚ, r ≠ 1 → r ∉ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ) → R 2 r N ≤ 3/5 * B 2 N) := by
  constructor
  · intro r other
    by_cases zero : R 1 r N = 0
    · linarith only [zero, pos 1]
    obtain ⟨a,b,ha,hb,cp,rfl⟩ := support 1 r zero
    rcases fit a b ha hb cp 1 (by decide) with ⟨_, up⟩ | ⟨_, up⟩
    · have score : w 1 a b ≤ 4/5 := by
        by_cases h : 8 ≤ a+b
        · exact high f hf w hw 1 a b ha hb h
        have small := (low f hf w hw ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb (by dsimp; omega) cp).1
        rw [if_neg other] at small
        exact small
      linarith only [up, mul_le_mul_of_nonneg_right score (pos 1), pos 1]
    · linarith only [up, pos 1]
  intro r ne other
  by_cases zero : R 2 r N = 0
  · linarith only [zero, pos 2]
  obtain ⟨a,b,ha,hb,cp,rfl⟩ := support 2 r zero
  rcases fit a b ha hb cp 2 (by decide) with ⟨_, up⟩ | ⟨_, up⟩
  · have score : w 2 a b ≤ 8/15 := by
      by_cases h : 8 ≤ a+b
      · exact high f hf w hw 2 a b ha hb h
      have small := (low f hf w hw ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb (by dsimp; omega) cp).2
      rw [if_neg ne, if_neg other] at small
      exact small
    linarith only [up, mul_le_mul_of_nonneg_right score (pos 2), pos 2]
  · linarith only [up, pos 2]

end

section

open Filter

lemma ranking (f : ℕ → ℕ → ℚ) (hf : f = (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3)))
    (w : ℕ → ℕ → ℕ → ℚ) (hw : w = (fun (d a b : ℕ) =>
    (if d = 1 then (3/2 : ℚ) else 2) *
      (∏ p ∈ (a*b*(if d = 1 then a+b else 1)).primeFactors, f d p) / (a+b : ℚ)))
    (R : ℕ → ℚ → ℕ → ℚ) (B : ℕ → ℕ → ℚ)
    (pos : ∀ d N, 0 ≤ B d N)
    (ref : ∀ N, B 2 N = R 2 1 N)
    (support : ∀ N, ∀ d r, R d r N ≠ 0 →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ r = (a:ℚ)/b)
    (fit : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ∀ᶠ N in atTop, ∀ d ∈ ({1, 2} : Finset ℕ),
        (w d a b - 1/20) * B d N ≤ R d ((a:ℚ)/b) N ∧
        R d ((a:ℚ)/b) N ≤ (w d a b + 1/20) * B d N)
    (tail : ∃ K : ℕ, ∀ᶠ N in atTop, ∀ d ∈ ({1, 2} : Finset ℕ),
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → K ≤ a+b →
        R d ((a:ℚ)/b) N ≤ 1/2 * B d N) :
    ∀ᶠ N in atTop,
      (∀ r : ℚ, R 2 r N ≤ R 2 1 N) ∧
      (∀ r : ℚ, r ≠ 1 → r ∉ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ) →
        ∀ s ∈ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ), R 2 r N ≤ R 2 s N) ∧
      (∀ r : ℚ, r ∉ ({1 / 2, 2} : Finset ℚ) →
        ∀ s ∈ ({1 / 2, 2} : Finset ℚ), R 1 r N ≤ R 1 s N) := by
  filter_upwards [uniformFit R B w fit tail] with N h
  obtain ⟨ct, al⟩ := named f hf w hw R B N (fun d => pos d N) h
  obtain ⟨oc, oa⟩ := challengers f hf w hw R B N (fun d => pos d N) (support N) h
  refine ⟨?_, fun r ne out s hs => (oa r ne out).trans (al s hs).1,
    fun r out s hs => (oc r out).trans (ct s hs)⟩
  intro r
  by_cases hit : r = 1
  · rw [hit]
  rw [← ref]
  by_cases inside : r ∈ ({1 / 2, 2, 1 / 3, 3} : Finset ℚ)
  · exact (al r inside).2.trans (by linarith only [pos 2 N])
  exact (oa r hit inside).trans (by linarith only [pos 2 N])

end

open Filter Finset OMA.S_oeis_a276309

/-- A fixed-ratio approximation with absolute tolerance 1/20 in
units of the reference count. The threshold may depend on a and b. -/
def H1 : Prop :=
  let R := fun (d : ℕ) (r : ℚ) (N : ℕ) => (ratioCount d r N : ℚ)
  let B := fun (d N : ℕ) => R d (if d = 1 then 2 else 1) N
  let f := (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3))
  let w := (fun (d a b : ℕ) =>
    (if d = 1 then (3/2 : ℚ) else 2) *
      (∏ p ∈ (a*b*(if d = 1 then a+b else 1)).primeFactors, f d p) / (a+b : ℚ))
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ∀ᶠ N in atTop, ∀ d ∈ ({1, 2} : Finset ℕ),
        (w d a b - 1/20) * B d N ≤ R d ((a:ℚ)/b) N ∧
        R d ((a:ℚ)/b) N ≤ (w d a b + 1/20) * B d N

/-- A uniform upper bound on individual gap pairs at large reduced
height. The two sequences may depend on the sample size and lag,
but are shared by all these pairs. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ᶠ N in atTop, ∀ d ∈ ({1, 2} : Finset ℕ),
    ∃ u v : ℕ → ℚ, Antitone u ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      (∀ n, ∑ i ∈ range n, v i ≤ (n:ℚ)) ∧
      (∀ n, ∑ i ∈ range n, u i ≤ (ratioCount d (if d = 1 then 2 else 1) N:ℚ)) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → K ≤ a+b → ∀ m : ℕ,
        (((range N).filter (fun i =>
          primeGap i = (m+1)*b ∧ primeGap (i+d) = (m+1)*a)).card:ℚ) ≤
          (a+b:ℚ)/2 * (v m * u ((m+1)*(a+b)))

lemma gapPos (i : ℕ) : 0 < primeGap i :=
  Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276309.main := by
  intro fit envelopeHyp
  let R := fun (d : ℕ) (r : ℚ) (N : ℕ) => (ratioCount d r N : ℚ)
  let B := fun (d N : ℕ) => R d (if d = 1 then 2 else 1) N
  let f := (fun (d p : ℕ) => if p ≤ 2 then (1 : ℚ) else if d = 1 then
      ((p : ℚ)-1)/(p-2) else ((p : ℚ)-1)^2/(p^2-3*p+3))
  let w := (fun (d a b : ℕ) =>
    (if d = 1 then (3/2 : ℚ) else 2) *
      (∏ p ∈ (a*b*(if d = 1 then a+b else 1)).primeFactors, f d p) / (a+b : ℚ))
  have pos : ∀ d N, 0 ≤ B d N := fun d N => Nat.cast_nonneg _
  have support : ∀ N, ∀ d r, R d r N ≠ 0 →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ r = (a:ℚ)/b := by
    intro N d r hr
    have nz : ratioCount d r N ≠ 0 := by
      intro h
      exact hr (by unfold R; rw [h, Nat.cast_zero])
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero nz)
    obtain ⟨a,b,ha,hb,cp,e⟩ := reduced _ _ (gapPos i) (gapPos (i+d))
    exact ⟨a,b,ha,hb,cp,(mem_filter.mp hi).2.symm.trans e⟩
  have tail : ∃ K : ℕ, ∀ᶠ N in atTop, ∀ d ∈ ({1, 2} : Finset ℕ),
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → K ≤ a+b →
        R d ((a:ℚ)/b) N ≤ 1/2 * B d N := by
    obtain ⟨K, almost⟩ := envelopeHyp
    refine ⟨K, ?_⟩
    filter_upwards [almost] with N h
    intro d hd a b ha hb cp large
    obtain ⟨u,v,mono,nonneg,_,cap,mass,cell⟩ := h d hd
    have bound := totalMass primeGap (fun i => primeGap (i+d)) gapPos N a b hb cp
      u v ((a+b:ℚ)/2) (B d N) (by positivity) mono nonneg cap mass (cell a b ha hb cp large)
    have cancel : (a+b:ℚ)/2 / (a+b:ℚ) = 1/2 := by
      have hn : (a+b:ℚ) ≠ 0 := by positivity
      field_simp
    rw [cancel] at bound
    exact bound
  filter_upwards [ranking f rfl w rfl R B pos (fun _ => rfl) support fit tail] with N h
  refine ⟨fun r => ?_, fun r ne out s hs => ?_, fun r out s hs => ?_⟩
  · exact_mod_cast (show (ratioCount 2 r N:ℚ) ≤ ratioCount 2 1 N from h.1 r)
  · exact_mod_cast (show (ratioCount 2 r N:ℚ) ≤ ratioCount 2 s N from h.2.1 r ne out s hs)
  · exact_mod_cast (show (ratioCount 1 r N:ℚ) ≤ ratioCount 1 s N from h.2.2 r out s hs)

end OMA.R_oeis_a276309_R1
