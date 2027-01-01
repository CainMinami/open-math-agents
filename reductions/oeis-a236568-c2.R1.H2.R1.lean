import OMAReductions.R_oeis_a236568_c2_R1

-- Reduction oeis-a236568-c2.R1.H2.R1 of step oeis-a236568-c2.R1.H2
-- Credit: @kumagi

/-!
OEIS A236568, corrected statement. The index is one-based.
We bypass the even sibling of this step. Its only possible input
is 2, which gives 9. The odd step alone is equivalent to the root.

The remaining lower bound H2 is quantitative and stronger than
infinitude. H1, including the removal of both proper prime power
contributions, is proved below.
-/

namespace OMA.R_oeis_a236568_c2_R1_H2_R1

open Finset OMA.S_oeis_a236568_c2 ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- A signed divisor correlation and the number of genuine pairs
control one another up to a square-root error, uniformly in X. -/
def H1 : Prop :=
  let f (n : ℕ) := prime (n+2) + 2
  let D (n : ℕ) := ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d
  let S (X : ℕ) := (Ioc 0 X).filter fun n => f n ≤ X
  let A (X : ℕ) := ∑ n ∈ S X, D n * D (f n)
  let T (X : ℕ) := ((S X).filter fun n => n.Prime ∧ (f n).Prime).card
  ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
    A X ≤ (T X : ℝ) * (Real.log X)^2 + C * Real.sqrt X * Real.log X ∧
    (T X : ℝ) * (Real.log X)^2 ≤ 16 * A X + 4 * Real.sqrt X * Real.log X

/-- Open quantitative input, a lower bound along a subsequence.
The divisibility sums involve no primality tests on n or f n. -/
def H2 : Prop :=
  let f (n : ℕ) := prime (n+2) + 2
  let D (n : ℕ) := ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d
  let S (X : ℕ) := (Ioc 0 X).filter fun n => f n ≤ X
  let A (X : ℕ) := ∑ n ∈ S X, D n * D (f n)
  ∀ B : ℝ, ∃ X : ℕ, 2 ≤ X ∧ B * Real.sqrt X * Real.log X < A X

lemma strict : StrictMono (fun n : ℕ => prime (n+2) + 2) := by
  intro x y h
  simp only [prime]
  exact Nat.add_lt_add_right (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)) 2

lemma offset : prime (2+2) + 2 = 9 ∧ prime (3+2) + 2 = 13 := by
  have c7 : Nat.count Nat.Prime 7 = 3 := by rw [Nat.count_eq_card_filter_range]; decide
  have c11 : Nat.count Nat.Prime 11 = 4 := by rw [Nat.count_eq_card_filter_range]; decide
  have s := Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)
  have t := Nat.nth_count (p := Nat.Prime) (n := 11) (by decide)
  rw [c7] at s
  rw [c11] at t
  change Nat.nth Nat.Prime 3 + 2 = 9 ∧ Nat.nth Nat.Prime 4 + 2 = 13
  rw [s,t]
  decide

/-- The two minus signs in the divisor expansion cancel. -/
lemma signed_pair (n m : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d) *
    (∑ d ∈ m.divisors, (μ d : ℝ) * Real.log d) =
    vonMangoldt n * vonMangoldt m := by
  have a := sum_moebius_mul_log_eq (n := n)
  have b := sum_moebius_mul_log_eq (n := m)
  simp only [log_apply] at a b
  rw [a,b,neg_mul_neg]

/-- Pull back the proper prime powers through any injection. -/
lemma pullback (s : Finset ℕ) (g : ℕ → ℕ) (inj : Function.Injective g) (X : ℕ)
    (bound : ∀ n ∈ s, g n ∈ Ioc 0 X) :
    (∑ n ∈ s with ¬ (g n).Prime, vonMangoldt (g n)) ≤
      Chebyshev.psi X - Chebyshev.theta X := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  let V := s.filter fun n => ¬ (g n).Prime
  have sub : V.image g ⊆ (Ioc 0 X).filter fun n => ¬ n.Prime := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨js,c⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨bound _ js,c⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun n => vonMangoldt n)
    sub (fun _ _ _ => vonMangoldt_nonneg)
  rw [sum_image inj.injOn] at h
  exact h

lemma cap {m X : ℕ} (lo : 0 < m) (hi : m ≤ X) : vonMangoldt m ≤ Real.log X :=
  vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast lo) (by exact_mod_cast hi))

/-- The only losses in passing to genuine prime pairs come from
the two coordinates separately. No estimate on the nth prime is needed. -/
lemma upper (s : Finset ℕ) (g : ℕ → ℕ) (inj : Function.Injective g) (X : ℕ)
    (hx : 2 ≤ X) (hs : ∀ n ∈ s, n ∈ Ioc 0 X) (hg : ∀ n ∈ s, g n ∈ Ioc 0 X) :
    (∑ n ∈ s, vonMangoldt n * vonMangoldt (g n)) ≤
    (((s.filter fun n => n.Prime ∧ (g n).Prime).card : ℝ) * (Real.log X)^2 +
      2 * (Chebyshev.psi X - Chebyshev.theta X) * Real.log X) := by
  let L := Real.log X
  have lp : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have a : (∑ n ∈ s, if ¬ n.Prime then vonMangoldt n else 0) ≤
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [← sum_filter]
    exact pullback s id Function.injective_id X hs
  have b : (∑ n ∈ s, if ¬ (g n).Prime then vonMangoldt (g n) else 0) ≤
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [← sum_filter]
    exact pullback s g inj X hg
  calc
    _ ≤ ∑ n ∈ s, ((if n.Prime ∧ (g n).Prime then L^2 else 0) +
          (if ¬ n.Prime then vonMangoldt n else 0) * L +
          (if ¬ (g n).Prime then vonMangoldt (g n) else 0) * L) := by
      refine sum_le_sum ?_
      intro n hn
      obtain ⟨p,q⟩ := mem_Ioc.mp (hs n hn)
      obtain ⟨r,t⟩ := mem_Ioc.mp (hg n hn)
      have h1 : vonMangoldt n ≤ L := cap p q
      have h2 : vonMangoldt (g n) ≤ L := cap r t
      have nn : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      have mm : 0 ≤ vonMangoldt (g n) := vonMangoldt_nonneg
      by_cases j : n.Prime
      · by_cases k : (g n).Prime
        · simpa [j,k,sq] using (mul_le_mul h1 h2 mm lp)
        · simpa [j,k,mul_comm] using mul_le_mul_of_nonneg_right h1 mm
      · have extra : 0 ≤ (if ¬ (g n).Prime then vonMangoldt (g n) else 0) * L :=
          mul_nonneg (by split <;> first | assumption | positivity) lp
        simpa only [j,false_and,if_false,not_false_eq_true,if_true,zero_add] using
          (mul_le_mul_of_nonneg_left h2 nn).trans (le_add_of_nonneg_right extra)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,sum_const,nsmul_eq_mul]
      unfold L at *
      linarith [mul_le_mul_of_nonneg_right a lp,mul_le_mul_of_nonneg_right b lp]

lemma fourth (X : ℕ) (hx : 2 ≤ X) :
    Real.log X ≤ 4 * Real.sqrt (Real.sqrt X) := by
  have pos : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have l := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr pos))
  rw [Real.log_sqrt (by positivity),Real.log_sqrt pos.le] at l
  linarith

/-- Conversely, every genuine pair beyond the fourth root contributes
at least one sixteenth of the maximum logarithmic weight. -/
lemma lower (s : Finset ℕ) (g : ℕ → ℕ) (grow : ∀ n, n ≤ g n) (X : ℕ)
    (hx : 2 ≤ X) :
    ((s.filter fun n => n.Prime ∧ (g n).Prime).card : ℝ) * (Real.log X)^2 ≤
    16 * (∑ n ∈ s, vonMangoldt n * vonMangoldt (g n)) +
      4 * Real.sqrt X * Real.log X := by
  let L := Real.log X
  let R := Real.sqrt (Real.sqrt X)
  let t := s.filter fun n => n.Prime ∧ (g n).Prime
  let a := t.filter fun n : ℕ => (n:ℝ) ≤ R
  let b := t.filter fun n : ℕ => ¬ (n:ℝ) ≤ R
  have pos : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have lp : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have rp : 0 ≤ R := by unfold R; positivity
  have card : a.card + b.card = t.card := card_filter_add_card_filter_not (fun n : ℕ => (n:ℝ) ≤ R)
  have small : (a.card:ℝ) * L^2 ≤ 4 * Real.sqrt X * L := by
    have sub : a ⊆ Ioc 0 ⌊R⌋₊ := by
      intro n hn
      obtain ⟨nt,lo⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨(mem_filter.mp nt).2.1.pos,Nat.le_floor lo⟩
    have le := card_le_card sub
    rw [Nat.card_Ioc,Nat.sub_zero] at le
    have ca := (show (a.card:ℝ) ≤ ⌊R⌋₊ by exact_mod_cast le).trans (Nat.floor_le rp)
    have hl : L ≤ 4 * R := fourth X hx
    have r2 : R^2 = Real.sqrt X := Real.sq_sqrt (by positivity)
    calc
      _ = (a.card:ℝ) * L * L := by ring
      _ ≤ R * (4 * R) * L := mul_le_mul_of_nonneg_right (mul_le_mul ca hl lp rp) lp
      _ = _ := by rw [← r2]; ring
  have large : (b.card:ℝ) * L^2 ≤ 16 * ∑ n ∈ s, vonMangoldt n * vonMangoldt (g n) := by
    have bs : b ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
    calc
      _ = ∑ _i ∈ b, L^2 := by simp
      _ ≤ ∑ i ∈ b, 16 * (vonMangoldt i * vonMangoldt (g i)) := by
        refine sum_le_sum ?_
        intro i hi
        obtain ⟨it,gt⟩ := mem_filter.mp hi
        obtain ⟨p,q⟩ := (mem_filter.mp it).2
        rw [vonMangoldt_apply_prime p,vonMangoldt_apply_prime q]
        have l := Real.log_le_log (show 0 < R by unfold R; positivity)
          (le_of_not_ge gt)
        unfold R at l
        rw [Real.log_sqrt (by positivity),Real.log_sqrt pos.le] at l
        have l1 : L ≤ 4 * Real.log i := by unfold L; linarith
        have l2 := l1.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast p.pos) (Nat.cast_le.mpr (grow i) : (i:ℝ) ≤ (g i:ℝ))) (by norm_num))
        nlinarith only [mul_le_mul l1 l2 lp (lp.trans l1)]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg bs
          (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)) (by norm_num)
  change (t.card:ℝ)*L^2 ≤ _
  rw [← card,Nat.cast_add,add_mul]
  exact (add_le_add small large).trans_eq (add_comm _ _)

theorem comparison : H1 := by
  unfold H1
  intro f D S A T
  obtain ⟨K,err⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨2*K,?_⟩
  intro X hx
  have eq : A X = ∑ n ∈ S X, vonMangoldt n * vonMangoldt (f n) :=
    sum_congr rfl (fun n _ => signed_pair _ _)
  rw [eq]
  constructor
  · have hs : ∀ n ∈ S X, n ∈ Ioc 0 X := fun _ h => (mem_filter.mp h).1
    have hg : ∀ n ∈ S X, f n ∈ Ioc 0 X := fun _ h =>
      mem_Ioc.mpr ⟨by unfold f; omega,(mem_filter.mp h).2⟩
    refine (upper (S X) f strict.injective X hx hs hg).trans (add_le_add_right ?_ _)
    have lp := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast (by omega : 1 ≤ X))
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (err X) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (mul_assoc _ _ _).symm) lp
  · exact lower (S X) f strict.id_le X hx

/-- The open input is exactly unboundedness of the count divided
by sqrt(X)/log X. This identifies the extra strength being asked for. -/
theorem quantitative (h : H1) : H2 ↔
    ∀ B : ℝ, ∃ X : ℕ, 2 ≤ X ∧ B * Real.sqrt X <
      (((((Ioc 0 X).filter fun n => prime (n+2) + 2 ≤ X).filter fun n =>
        n.Prime ∧ (prime (n+2) + 2).Prime).card : ℝ)) * Real.log X := by
  let f (n : ℕ) := prime (n+2) + 2
  let D (n : ℕ) := ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d
  let S (X : ℕ) := (Ioc 0 X).filter fun n => f n ≤ X
  let A (X : ℕ) := ∑ n ∈ S X, D n * D (f n)
  let T (X : ℕ) := ((S X).filter fun n => n.Prime ∧ (f n).Prime).card
  obtain ⟨C,cmp⟩ := h
  change (∀ B : ℝ, ∃ X : ℕ, 2 ≤ X ∧ B * Real.sqrt X * Real.log X < A X) ↔
    ∀ B : ℝ, ∃ X : ℕ, 2 ≤ X ∧ B * Real.sqrt X < (T X:ℝ) * Real.log X
  constructor
  · intro gt B
    obtain ⟨X,hx,a⟩ := gt (B+C)
    have b : A X ≤ (T X:ℝ) * (Real.log X)^2 + C * Real.sqrt X * Real.log X := (cmp X hx).1
    refine ⟨X,hx,?_⟩
    have lp := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast (by omega : 1 < X))
    apply lt_of_mul_lt_mul_right _ lp.le
    linarith only [a,b]
  · intro gt B
    obtain ⟨X,hx,a⟩ := gt (16*B+4)
    have b : (T X:ℝ) * (Real.log X)^2 ≤ 16 * A X + 4 * Real.sqrt X * Real.log X := (cmp X hx).2
    refine ⟨X,hx,?_⟩
    have lp := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast (by omega : 1 < X))
    linarith only [mul_lt_mul_of_pos_right a lp,b]

/-- The corrected root and the odd branch agree even as sets of
witnesses. In particular no appeal to the even branch is needed. -/
theorem odd_iff : OMA.R_oeis_a236568_c2_R1.H2 ↔
    (type_of% @OMA.S_oeis_a236568_c2.main) := by
  constructor
  · exact fun h => Set.Infinite.mono (fun _ hx => hx.1) h
  · intro h
    apply Set.Infinite.mono _ h
    intro p hp
    refine ⟨hp,?_⟩
    rcases hp.1.eq_two_or_odd with rfl|r
    · have t : (prime (2+2) + 2).Prime := hp.2
      rw [offset.1] at t
      exact absurd t (by decide)
    · omega

theorem main : H1 → H2 → OMA.R_oeis_a236568_c2_R1.H2 := by
  intro cmp input
  apply odd_iff.mpr
  change Set.Infinite {n : ℕ | n.Prime ∧ (prime (n+2) + 2).Prime}
  intro fin
  obtain ⟨X,hx,large⟩ := (quantitative cmp).mp input (2 * fin.toFinset.card)
  let s := ((Ioc 0 X).filter fun n => prime (n+2) + 2 ≤ X).filter fun n =>
    n.Prime ∧ (prime (n+2) + 2).Prime
  have sub : s ⊆ fin.toFinset := fun n hn => fin.mem_toFinset.mpr (mem_filter.mp hn).2
  have lp := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast (by omega : 1 ≤ X))
  have l : Real.log X ≤ 2 * Real.sqrt X := by
    have pos : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pos)
    rw [Real.log_sqrt pos.le] at e
    linarith
  have c : (s.card:ℝ) ≤ (fin.toFinset.card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
  exact large.not_ge ((mul_le_mul c l lp (by positivity)).trans_eq (by ring))

theorem to_twins (h : OMA.R_oeis_a236568_c2_R1.H2) :
    Set.Infinite {q : ℕ | q.Prime ∧ (q+2).Prime} := by
  have st : StrictMono (fun n : ℕ => prime (n+2)) := by
    intro a b e
    exact Nat.lt_of_add_lt_add_right (strict e)
  have im := Set.Infinite.image st.injective.injOn h
  apply im.mono
  rintro q ⟨n,hn,rfl⟩
  exact ⟨Nat.prime_nth_prime _,hn.1.2⟩

end OMA.R_oeis_a236568_c2_R1_H2_R1

