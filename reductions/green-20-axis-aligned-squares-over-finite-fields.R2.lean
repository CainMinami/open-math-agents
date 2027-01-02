import OMAStatements.S_green_20_axis_aligned_squares_over_finite_fields

-- Reduction green-20-axis-aligned-squares-over-finite-fields.R2 of Iterated-logarithm density bounds for axis-aligned squares over finite fields
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_green_20_axis_aligned_squares_over_finite_fields_R2

open Finset Filter
open scoped BigOperators

/- The letters are the four vertices of a square. A substitution fixes a coordinate
or copies an input coordinate. Every input must be used, so a variable position
survives both substitutions. The mass omits words with no variable positions.

The uniform translation and the use of pair labels on partial words are inspired
by Anonymous, Density Hales–Jewett and quantitative inverse theorems, Hexagon
2612.04526v1, p. 2 and sections 6–7, https://hexagonmath.org/2612.04526v1
(CC BY 4.0). The two estimates below are proposed hypotheses. The proof uses
no result from the preprint. The payoff V allows the cost of a restriction to
be charged at the same rate in both estimates. -/

/-- Approximate one endpoint against products of tests on the other three.
Each bit ignores the distinction between the endpoint letter and one other
letter. The miss bound controls the loss from thresholding the scores. -/
def H1 : Prop :=
  let L := Bool × Bool
  let W := fun n : ℕ => Fin n → L
  let put := fun {n d : ℕ} (R : Fin n → L ⊕ Fin d) (w : W d) (j : Fin n) => (R j).elim id w
  let mass := fun {e : ℕ} (u : Fin e → Option L) =>
    let p := (e : ℝ) ^ (-(3:ℝ)/5)
    if ∃ j, u j = none then ∏ j, (if u j = none then p else (1-p)/4) else 0
  ∀ m : ℕ, ∃ h : ℕ, ∀ k r : ℝ, 10 ≤ k → k ≤ r → ∀ n : ℕ, Real.exp^[h] r ≤ n →
    ∀ B : Finset (W n), 8 / k * (4 : ℝ)^n < B.card →
    ∃ (d : ℕ) (T : Fin n → L ⊕ Fin d) (F : L → W d → ℝ) (V : W d → ℝ),
    Real.log n ≤ d ∧ (∀ j, ∃ l, T l = Sum.inr j) ∧
    (∀ i, ∀ w, F i w ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ i, ∃ b : Fin ⌈r^40⌉₊ → W d → Bool,
      (∀ j, ∃ a : L, a ≠ i ∧ ∀ x y : W d,
        (∀ l, x l = y l ∨ (x l ∈ ({i,a} : Set L) ∧ y l ∈ ({i,a} : Set L))) →
        b j x = b j y) ∧
      ∀ x y, (∀ j, b j x = b j y) → F i x = F i y) ∧
    6/k ≤ (𝔼 w, if put T w ∈ B then (1:ℝ) else 0) ∧
    (∀ i, (𝔼 w, if put T w ∈ B ∧ F i w < 1/k then (1:ℝ) else 0) ≤ 1/k) ∧
    (∀ w, V w ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ (e : ℕ), Real.log d ≤ e →
    Real.log (Real.log d) ≤ Real.log (Real.log e) + Real.exp^[m] r →
    ∀ R : Fin d → L ⊕ Fin e,
    (∀ j, ∃ l, R l = Sum.inr j) →
    ∀ (i : L) (G : L → W e → ℝ), (∀ a w, G a w ∈ Set.Icc (0:ℝ) 1) →
      (∑ u : Fin e → Option L,
        let x := fun (a : L) (j : Fin e) => (u j).getD a
        let w := put R (x i)
        mass u * ((F i w - if put T w ∈ B then 1 else 0) *
          ∏ a ∈ univ.erase i, G a (x a))) ≤
        (1/k)^4 * (1/r + r^20 * ((𝔼 w, V w) - (𝔼 w, V (put R w))))

/-- Transfer simultaneous Boolean acceptance on full words to a weighted
count on partial words, allowing repeated coordinates and a change in V. -/
def H2 : Prop :=
  let L := Bool × Bool
  let W := fun n : ℕ => Fin n → L
  let put := fun {n d : ℕ} (R : Fin n → L ⊕ Fin d) (w : W d) (j : Fin n) => (R j).elim id w
  let mass := fun {e : ℕ} (u : Fin e → Option L) =>
    let p := (e : ℝ) ^ (-(3:ℝ)/5)
    if ∃ j, u j = none then ∏ j, (if u j = none then p else (1-p)/4) else 0
  ∃ h : ℕ, ∀ᶠ k : ℝ in atTop, ∀ r : ℝ, Real.exp^[h] k ≤ r →
    ∀ d : ℕ, Real.exp^[h] r ≤ d → ∀ (F : L → W d → Bool) (V : W d → ℝ),
    (∀ i, ∃ b : Fin ⌈r^40⌉₊ → W d → Bool,
      (∀ j, ∃ a : L, a ≠ i ∧ ∀ x y : W d,
        (∀ l, x l = y l ∨ (x l ∈ ({i,a} : Set L) ∧ y l ∈ ({i,a} : Set L))) →
        b j x = b j y) ∧
      ∀ x y, (∀ j, b j x = b j y) → F i x = F i y) →
    1/k ≤ (𝔼 w, if ∀ i, F i w = true then (1:ℝ) else 0) →
    (∀ w, V w ∈ Set.Icc (0:ℝ) 1) →
    ∃ (e : ℕ) (R : Fin d → L ⊕ Fin e), Real.log d ≤ e ∧
    Real.log (Real.log d) ≤ Real.log (Real.log e) + Real.exp^[h] r ∧
    (∀ j, ∃ l, R l = Sum.inr j) ∧
    4 * (1/r + r^20 * ((𝔼 w, V w) - (𝔼 w, V (put R w)))) <
      ∑ u : Fin e → Option L, mass u *
        (if ∀ a, F a (put R (fun j => (u j).getD a)) = true then (1:ℝ) else 0)

/-- Average the density on translates without assuming the word map is injective. -/
lemma green_translate {G W : Type} [AddCommGroup G] [Fintype G] [Fintype W]
    (A : Finset G) (f : W → G) [DecidableEq G] :
    ∃ b : G, (A.card : ℝ) * (Fintype.card W : ℝ) ≤
      (Fintype.card G : ℝ) * ((univ.filter fun w => b + f w ∈ A).card : ℝ) := by
  classical
  have total : (∑ b : G, ((univ.filter fun w => b + f w ∈ A).card : ℝ)) =
      (A.card : ℝ) * (Fintype.card W : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    have ht (w : W) : (∑ b : G, if b + f w ∈ A then (1 : ℝ) else 0) = A.card := by
      calc
        _ = ∑ c : G, if c ∈ A then (1 : ℝ) else 0 := by
          exact Fintype.sum_equiv (Equiv.addRight (f w)) _ _ (fun b => rfl)
        _ = A.card := by rw [← sum_filter]; simp
    simp [ht, mul_comm]
  obtain ⟨b, _, hb⟩ := exists_max_image univ
    (fun b : G => ((univ.filter fun w => b + f w ∈ A).card : ℝ)) univ_nonempty
  refine ⟨b, ?_⟩
  rw [← total]
  simpa using (sum_le_card_nsmul _ _ _ hb)

lemma green_line {p n : ℕ} [Fact p.Prime] (A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (b : (Fin n → ZMod p) × (Fin n → ZMod p))
    (u : Fin n → Option (Bool × Bool)) (hu : ∃ i, u i = none)
    (ha : ∀ a c : Bool, b + ((fun i => if ((u i).getD (a,c)).1 then 1 else 0),
      (fun i => if ((u i).getD (a,c)).2 then 1 else 0)) ∈ A) :
    ∃ x y h : Fin n → ZMod p, h ≠ 0 ∧
      (x,y) ∈ A ∧ (x+h,y) ∈ A ∧ (x,y+h) ∈ A ∧ (x+h,y+h) ∈ A := by
  obtain ⟨b₁,b₂⟩ := b
  let x : Fin n → ZMod p := fun i => if ((u i).getD (false,false)).1 then 1 else 0
  let y : Fin n → ZMod p := fun i => if ((u i).getD (false,false)).2 then 1 else 0
  let h : Fin n → ZMod p := fun i => if u i = none then 1 else 0
  have hx (a c : Bool) :
      (fun i => if ((u i).getD (a,c)).1 then 1 else 0) =
      (if a then x+h else x) := by
    funext i
    cases a <;> cases hv : u i <;> simp [x, h, hv]
  have hy (a c : Bool) :
      (fun i => if ((u i).getD (a,c)).2 then 1 else 0) =
      (if c then y+h else y) := by
    funext i
    cases c <;> cases hv : u i <;> simp [y, h, hv]
  have hn : h ≠ 0 := by
    obtain ⟨i, hi⟩ := hu
    intro e
    have he := congrFun e i
    simp [h, hi] at he
  refine ⟨b₁ + x, b₂ + y, h, hn, ?_, ?_, ?_, ?_⟩
  · simpa [hx, hy] using ha false false
  · simpa [hx, hy, add_assoc] using ha true false
  · simpa [hx, hy, add_assoc] using ha false true
  · simpa [hx, hy, add_assoc] using ha true true

lemma green_cube {p n : ℕ} [Fact p.Prime] (A : Finset ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (δ : ℝ) (hd : δ * (p : ℝ) ^ (2*n) < A.card)
    (hl : ∀ B : Finset (Fin n → Bool × Bool), δ * (4 : ℝ)^n < B.card →
       ∃ u : Fin n → Option (Bool × Bool), (∃ i, u i = none) ∧
         ∀ a c : Bool, (fun i => (u i).getD (a,c)) ∈ B) :
    ∃ x y h : Fin n → ZMod p, h ≠ 0 ∧
      (x,y) ∈ A ∧ (x+h,y) ∈ A ∧ (x,y+h) ∈ A ∧ (x+h,y+h) ∈ A := by
  classical
  let f : (Fin n → Bool × Bool) → (Fin n → ZMod p) × (Fin n → ZMod p) :=
    fun w => (fun i => if (w i).1 then 1 else 0, fun i => if (w i).2 then 1 else 0)
  obtain ⟨b, hb⟩ := green_translate A f
  let B := univ.filter fun w => b + f w ∈ A
  have hs : (A.card : ℝ) * 4 ^ n ≤ (p : ℝ) ^ (2*n) * B.card := by
    simpa [Fintype.card_fun, ZMod.card, B, two_mul, pow_add, show (2:ℝ) * 2 = 4 by norm_num] using hb
  have ht : δ * (4 : ℝ)^n < B.card := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ (p : ℝ) ^ (2*n))
    rw [← mul_assoc, mul_comm _ δ]
    exact (mul_lt_mul_of_pos_right hd (by positivity : (0:ℝ) < 4 ^ n)).trans_le hs
  obtain ⟨u, hu, hall⟩ := hl B ht
  exact green_line A b u hu fun a c => (mem_filter.mp (hall a c)).2
/-- Replace the factors one at a time, paying a one-sided error each time. -/
lemma green_replace {L X U : Type} [Fintype L] [DecidableEq L] [Fintype U]
    (μ : U → ℝ) (x : U → L → X) (f g : L → X → ℝ) (ε : ℝ)
    (hf : ∀ a w, f a w ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ a w, g a w ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ i (G : L → X → ℝ), (∀ a w, G a w ∈ Set.Icc (0:ℝ) 1) →
      (∑ u, μ u * ((f i (x u i) - g i (x u i)) *
          ∏ a ∈ univ.erase i, G a (x u a))) ≤ ε) :
    (∑ u, μ u * ∏ a, f a (x u a)) ≤
      (∑ u, μ u * ∏ a, g a (x u a)) + Fintype.card L * ε := by
  let G (s : Finset L) (i : L) := if i ∈ s then f i else g i
  let P (s : Finset L) := ∑ u, μ u * ∏ a, G s a (x u a)
  have bound (s : Finset L) : P s ≤ P ∅ + (s.card : ℝ) * ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hs : ∀ a w, G s a w ∈ Set.Icc (0:ℝ) 1 := by
        intro a w
        by_cases h : a ∈ s
        · simpa [G, h] using hf a w
        · simpa [G, h] using hg a w
      have inc : P (insert i s) - P s ≤ ε := by
        refine le_trans (le_of_eq ?_) (ht i (G s) hs)
        unfold P
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← mul_sub, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun a => G s a (x u a)) (mem_univ i)]
        have hrest : (∏ a ∈ univ.erase i, G (insert i s) a (x u a)) =
            ∏ a ∈ univ.erase i, G s a (x u a) := by
          refine prod_congr rfl fun a ha => ?_
          simp [G, (mem_erase.mp ha).1]
        rw [hrest, sub_mul]
        simp [G, hi]
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith
  simpa [P, G] using bound univ

lemma green_tower_ge (a : ℕ) (x : ℝ) : x ≤ Real.exp^[a] x := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by linarith [Real.add_one_le_exp (Real.exp^[a] x)])

lemma green_tower_cancel (a : ℕ) :
    ∀ᶠ x : ℝ in atTop, Real.exp^[a] (Real.log^[a] x) = x := by
  induction a with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ a ih =>
    filter_upwards [ih, (Real.tendsto_log_atTop.iterate a).eventually (eventually_gt_atTop 0)]
      with x hx hpos
    rw [Function.iterate_succ_apply' Real.log, Function.iterate_succ_apply Real.exp,
      Real.exp_log hpos, hx]

/-- Two further logarithms suffice to pass from the ambient size to dimension. -/
lemma green_scale {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (Tendsto (fun n : ℕ => Real.log^[a+2] ((p:ℝ)^(2*n))) atTop atTop) ∧
    ∀ᶠ n : ℕ in atTop, Real.exp^[a] (Real.log^[a+2] ((p:ℝ)^(2*n))) ≤ (n : ℝ) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 := Real.log_pos hp1
  have ht : Tendsto (fun n : ℕ => (p:ℝ)^(2*n)) atTop atTop := by
    simp_rw [pow_mul]
    exact tendsto_pow_atTop_atTop_of_one_lt (by nlinarith)
  refine ⟨(Real.tendsto_log_atTop.iterate (a+2)).comp ht, ?_⟩
  have ht' : Tendsto (fun n : ℕ => Real.log^[2] ((p:ℝ)^(2*n))) atTop atTop :=
    (Real.tendsto_log_atTop.iterate 2).comp ht
  filter_upwards [ht'.eventually (green_tower_cancel a),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2 * Real.log (4 * Real.log p))), eventually_gt_atTop 0] with n hn hb hn0
  rw [Function.iterate_add_apply, hn]
  change Real.log (Real.log ((p:ℝ)^(2*n))) ≤ (n : ℝ)
  rw [Real.log_pow, show ((2*n:ℕ):ℝ) * Real.log p = 4 * Real.log p * ((n:ℝ) / 2) by
        push_cast; ring, Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_self (by positivity : (0:ℝ) ≤ (n:ℝ)/2)]

lemma green_lift {n d : ℕ} (T : Fin n → (Bool × Bool) ⊕ Fin d)
    (ht : ∀ j, ∃ l, T l = Sum.inr j)
    (B : (Fin n → Bool × Bool) → Prop)
    (u : Fin d → Option (Bool × Bool)) (hu : ∃ j, u j = none)
    (h : ∀ a : Bool × Bool, B (fun l => (T l).elim id (fun j => (u j).getD a))) :
    ∃ v : Fin n → Option (Bool × Bool), (∃ j, v j = none) ∧
      ∀ a : Bool × Bool, B (fun j => (v j).getD a) := by
  let v : Fin n → Option (Bool × Bool) := fun l => (T l).elim some u
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hu
    obtain ⟨l, hl⟩ := ht j
    exact ⟨l, by simp [v,hl,hj]⟩
  · intro a
    have he : (fun j => (v j).getD a) = (fun l => (T l).elim id (fun j => (u j).getD a)) := by
      funext l
      cases ht' : T l <;> simp [v,ht']
    rw [he]
    exact h a

lemma green_extract {e : ℕ}
    (P : (Fin e → Bool × Bool) → Prop) [DecidablePred P]
    (μ : (Fin e → Option (Bool × Bool)) → ℝ)
    (hz : ∀ u, (¬ ∃ j, u j = none) → μ u = 0)
    (h : 0 < ∑ u, μ u * ∏ a : Bool × Bool, if P (fun j => (u j).getD a) then (1:ℝ) else 0) :
    ∃ u : Fin e → Option (Bool × Bool), (∃ j, u j = none) ∧
      ∀ a : Bool × Bool, P (fun j => (u j).getD a) := by
  by_contra! hn
  apply h.not_ge
  refine sum_nonpos fun u _ => ?_
  by_cases h0 : ∃ j, u j = none
  · obtain ⟨a, ha⟩ := hn u h0
    have he : (∏ i : Bool × Bool, if P (fun j => (u j).getD i) then (1:ℝ) else 0) = 0 :=
      prod_eq_zero (mem_univ a) (if_neg ha)
    rw [he, mul_zero]
  · rw [hz u h0, zero_mul]

/-- At most four miss sets have to be discarded from the dense pullback. -/
lemma green_threshold {W : Type} [Fintype W] (k : ℝ) (hk : 0 < k)
    (P : W → Prop) [DecidablePred P] (F : (Bool × Bool) → W → ℝ)
    (hd : 6/k ≤ (𝔼 w, if P w then (1:ℝ) else 0))
    (hm : ∀ i, (𝔼 w, if P w ∧ F i w < 1/k then (1:ℝ) else 0) ≤ 1/k) :
    1/k ≤ (𝔼 w, if ∀ i, decide (1/k ≤ F i w) = true then (1:ℝ) else 0) := by
  let f := fun w i => if P w ∧ F i w < 1/k then (1:ℝ) else 0
  let g := fun w => if ∀ i, decide (1/k ≤ F i w) = true then (1:ℝ) else 0
  have aux : (𝔼 w, if P w then (1:ℝ) else 0) ≤ 𝔼 w, (g w + ∑ i, f w i) := by
    apply expect_le_expect
    intro w _
    have hn i (_ : i ∈ univ) : 0 ≤ f w i := by unfold f; split <;> norm_num
    have hg : 0 ≤ g w := by unfold g; split <;> norm_num
    by_cases hp : P w
    · rw [if_pos hp]
      by_cases h : ∀ i, 1/k ≤ F i w
      · have hg' : g w = 1 := if_pos (fun i => decide_eq_true (h i))
        exact le_add_of_le_of_nonneg (le_of_eq hg'.symm) (sum_nonneg hn)
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have hle := single_le_sum hn (mem_univ i)
        have hs : f w i = 1 := if_pos ⟨hp,hi⟩
        linarith
    · rw [if_neg hp]
      exact add_nonneg hg (sum_nonneg hn)
  rw [expect_add_distrib, expect_sum_comm] at aux
  have ub : (∑ i, 𝔼 w, f w i) ≤ 4 * (1/k) := by
    simpa [show (2:ℝ)*2 = 4 by norm_num] using
      sum_le_card_nsmul univ (fun i => 𝔼 w, f w i) (1/k) (fun i _ => hm i)
  change 1/k ≤ 𝔼 w, g w
  rw [show (6:ℝ)/k = 6*(1/k) by ring] at hd
  linarith only [hd.trans aux, ub, show (0:ℝ) < 1/k by positivity]

lemma green_weight {e : ℕ} (u : Fin e → Option (Bool × Bool)) :
    let p := (e : ℝ) ^ (-(3:ℝ)/5)
    0 ≤ if ∃ j, u j = none then ∏ j, (if u j = none then p else (1-p)/4) else 0 := by
  dsimp only
  split
  · rename_i h
    obtain ⟨j,_⟩ := h
    have he : (1:ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e from Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt))
    have hp := Real.rpow_le_one_of_one_le_of_nonpos he (by norm_num : -(3:ℝ)/5 ≤ 0)
    refine prod_nonneg fun i _ => ?_
    split
    · positivity
    · linarith
  · exact le_rfl

lemma green_lower {U X : Type} [Fintype U] (k : ℝ) (hk : 0 < k)
    (μ : U → ℝ) (hμ : ∀ u, 0 ≤ μ u)
    (x : U → (Bool × Bool) → X) (f : (Bool × Bool) → X → ℝ)
    (hf : ∀ a w, f a w ∈ Set.Icc (0:ℝ) 1) :
    (1/k)^4 * (∑ u, μ u *
      (if ∀ a, decide (1/k ≤ f a (x u a)) = true then (1:ℝ) else 0)) ≤
      ∑ u, μ u * ∏ a, f a (x u a) := by
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hμ u)
  split
  · rename_i h
    rw [mul_one]
    have hle := prod_le_prod (s := (univ : Finset (Bool × Bool))) (f := fun _ => 1/k)
      (g := fun a => f a (x u a)) (fun _ _ => by positivity) (fun a _ => of_decide_eq_true (h a))
    simpa using hle
  · rw [mul_zero]
    exact prod_nonneg fun i _ => (hf i _).1

set_option maxHeartbeats 1200000 in
lemma green_words (h₁ : H1) (h₂ : H2) :
    ∃ a : ℕ, ∀ᶠ k : ℝ in atTop, ∀ n : ℕ, Real.exp^[a] k ≤ n →
    ∀ B : Finset (Fin n → Bool × Bool), 8 / k * (4 : ℝ)^n < B.card →
       ∃ u : Fin n → Option (Bool × Bool), (∃ i, u i = none) ∧
         ∀ a c : Bool, (fun i => (u i).getD (a,c)) ∈ B := by
  obtain ⟨c, hc⟩ := h₂
  obtain ⟨b, hr⟩ := h₁ c
  refine ⟨(b+(1+c))+c, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 10] with k hk hk₂
  intro n hn B hB
  let r := Real.exp^[c] k
  have hkr : k ≤ r := green_tower_ge c k
  have he : Real.exp^[b] (Real.exp (Real.exp^[c] r)) ≤ n := by
    rwa [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply] at hn
  have hnr : Real.exp^[b] r ≤ n :=
    (Real.exp_monotone.iterate b ((green_tower_ge c r).trans (green_tower_ge 1 _))).trans he
  have hn' : Real.exp (Real.exp^[c] r) ≤ n := (green_tower_ge b _).trans he
  obtain ⟨d, T, F, V, hd, ht, hf, hb, hden, hmiss, hv, herr⟩ := hr k r hk₂ hkr n hnr B hB
  have hd' : Real.exp^[c] r ≤ d := by
    refine le_trans ?_ hd
    simpa using Real.log_le_log (Real.exp_pos _) hn'
  let put := fun {m j : ℕ} (I : Fin m → (Bool × Bool) ⊕ Fin j)
    (w : Fin j → Bool × Bool) (l : Fin m) => (I l).elim id w
  have hk0 : 0 < k := by linarith
  let D := fun a w => decide (1 / k ≤ F a w)
  have hgood := green_threshold k hk0 (fun w => put T w ∈ B) F hden hmiss
  have hbits : ∀ i, ∃ b : Fin ⌈r^40⌉₊ → (Fin d → Bool × Bool) → Bool,
      (∀ j, ∃ a : Bool × Bool, a ≠ i ∧ ∀ x y : Fin d → Bool × Bool,
        (∀ l, x l = y l ∨ (x l ∈ ({i,a} : Set (Bool × Bool)) ∧ y l ∈ ({i,a} : Set (Bool × Bool)))) →
        b j x = b j y) ∧
      ∀ x y, (∀ j, b j x = b j y) → D i x = D i y := by
    intro i
    obtain ⟨b',hb',hF⟩ := hb i
    refine ⟨b',hb',fun x y heq => ?_⟩
    simp only [D, hF x y heq]
  obtain ⟨e, R, hde, hcost, hR, hm⟩ := hk r le_rfl d hd' D V hbits hgood hv
  let μ := fun (u : Fin e → Option (Bool × Bool)) =>
    let p := (e : ℝ) ^ (-(3:ℝ)/5)
    if ∃ j, u j = none then ∏ j, (if u j = none then p else (1-p)/4) else 0
  let X := fun (u : Fin e → Option (Bool × Bool)) (a : Bool × Bool) (j : Fin e) => (u j).getD a
  let f := fun a w => F a (put R w)
  let g := fun (_ : Bool × Bool) (w : Fin e → Bool × Bool) =>
    if put T (put R w) ∈ B then (1 : ℝ) else 0
  have hg : ∀ a w, g a w ∈ Set.Icc (0:ℝ) 1 := by
    intro a w
    unfold g
    split <;> simp
  -- The Boolean count pays for all four errors after multiplying by the
  -- fourth power of the threshold. Both estimates use the same restriction.
  let err := 1/r + r^20 * ((𝔼 w, V w) - (𝔼 w, V (put R w)))
  have hf' : ∀ a w, f a w ∈ Set.Icc (0:ℝ) 1 := fun a w => hf a (put R w)
  have htel := green_replace μ X f g ((1/k)^4 * err) hf' hg (herr e hde hcost R hR)
  have hcard : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
  rw [hcard] at htel
  have pos : 0 < ∑ u, μ u * ∏ a, g a (X u a) := by
    have hlt : (1/k)^4 * (4 * err) < ∑ u, μ u * ∏ a, f a (X u a) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hm (by positivity : (0:ℝ) < (1/k)^4))
        (green_lower k hk0 μ green_weight X f hf')
    linarith only [htel,hlt]
  obtain ⟨u, hu, hu'⟩ := green_extract (fun w => put T (put R w) ∈ B) μ
    (fun u h => by simp [μ,h]) pos
  obtain ⟨v, hv₀, hv'⟩ := green_lift R hR (fun w => put T w ∈ B) u hu hu'
  obtain ⟨z, hz, hz'⟩ := green_lift T ht (fun w => w ∈ B) v hv₀ hv'
  exact ⟨z, hz, fun a a' => hz' (a,a')⟩

theorem main : H1 → H2 → type_of% @OMA.S_green_20_axis_aligned_squares_over_finite_fields.main := by
  intro h₁ h₂ p hp _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := green_words h₁ h₂
  obtain ⟨ht, hs⟩ := green_scale hp a
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 ((ht.eventually ha).and hs)
  refine ⟨a+2, by omega, 8, by norm_num, n₀, ?_⟩
  intro n h A hA
  obtain ⟨hw, hsize⟩ := hn n h
  refine green_cube A _ ?_ (hw n hsize)
  rw [div_mul_eq_mul_div]
  exact hA

end OMA.R_green_20_axis_aligned_squares_over_finite_fields_R2
