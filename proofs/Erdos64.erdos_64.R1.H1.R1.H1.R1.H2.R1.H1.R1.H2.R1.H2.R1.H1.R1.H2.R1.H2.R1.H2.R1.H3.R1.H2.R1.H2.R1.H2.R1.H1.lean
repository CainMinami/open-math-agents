import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Proof of the infinite Frobenius/metabelian family H3.R1.H2.R1.H2.R1.H2.R1.H1: whenever one generator has order at least 19 in Q ⧸ commutator Q and the other lies in commutator Q, the prism Cayley graph on Bool × Q contains an explicit universal 47-vertex Dumbbell(16). -/

-- PROVENANCE by Marcellus
-- Proof of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- Infinite structural family: (19 ≤ orderOf ā ∧ b̄ = 1) ∨ (19 ≤ orderOf b̄ ∧ ā = 1) in Q ⧸ commutator Q.
-- Uses the identity quotient f = id on Q and embeds a 47-vertex Dumbbell(16) (l = 4, θ = false)
-- whose two 16-cycles live in the cosets y ∈ {0, 1} and y ∈ {-16, -17} of commutator Q,
-- joined by the length-16 bridge (false, a^{-k}) for k = 0..16.

open scoped Classical commutatorElement

namespace Erdos64PrismFrob19

private abbrev MD16 := Bool × Fin 19 × Fin 6

private def uD16 : Bool → MD16
  | false => (false, ⟨17, by decide⟩, ⟨0, by decide⟩)
  | true  => (false, ⟨1, by decide⟩, ⟨0, by decide⟩)
private def wD16 : Fin 3 → ℕ → MD16
  | 0, 0 => (false, ⟨17, by decide⟩, ⟨0, by decide⟩)
  | 0, 1 => (false, ⟨16, by decide⟩, ⟨0, by decide⟩)
  | 0, 2 => (false, ⟨15, by decide⟩, ⟨0, by decide⟩)
  | 0, 3 => (false, ⟨14, by decide⟩, ⟨0, by decide⟩)
  | 0, 4 => (false, ⟨13, by decide⟩, ⟨0, by decide⟩)
  | 0, 5 => (false, ⟨12, by decide⟩, ⟨0, by decide⟩)
  | 0, 6 => (false, ⟨11, by decide⟩, ⟨0, by decide⟩)
  | 0, 7 => (false, ⟨10, by decide⟩, ⟨0, by decide⟩)
  | 0, 8 => (false, ⟨9, by decide⟩, ⟨0, by decide⟩)
  | 0, 9 => (false, ⟨8, by decide⟩, ⟨0, by decide⟩)
  | 0, 10 => (false, ⟨7, by decide⟩, ⟨0, by decide⟩)
  | 0, 11 => (false, ⟨6, by decide⟩, ⟨0, by decide⟩)
  | 0, 12 => (false, ⟨5, by decide⟩, ⟨0, by decide⟩)
  | 0, 13 => (false, ⟨4, by decide⟩, ⟨0, by decide⟩)
  | 0, 14 => (false, ⟨3, by decide⟩, ⟨0, by decide⟩)
  | 0, 15 => (false, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 0, 16 => (false, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 1, 0 => (false, ⟨17, by decide⟩, ⟨0, by decide⟩)
  | 1, 1 => (true, ⟨17, by decide⟩, ⟨0, by decide⟩)
  | 1, 2 => (true, ⟨17, by decide⟩, ⟨1, by decide⟩)
  | 1, 3 => (false, ⟨17, by decide⟩, ⟨1, by decide⟩)
  | 1, 4 => (false, ⟨18, by decide⟩, ⟨4, by decide⟩)
  | 1, 5 => (true, ⟨18, by decide⟩, ⟨4, by decide⟩)
  | 1, 6 => (true, ⟨18, by decide⟩, ⟨5, by decide⟩)
  | 1, 7 => (false, ⟨18, by decide⟩, ⟨5, by decide⟩)
  | 1, 8 => (false, ⟨17, by decide⟩, ⟨3, by decide⟩)
  | 1, 9 => (true, ⟨17, by decide⟩, ⟨3, by decide⟩)
  | 1, 10 => (true, ⟨17, by decide⟩, ⟨2, by decide⟩)
  | 1, 11 => (false, ⟨17, by decide⟩, ⟨2, by decide⟩)
  | 1, 12 => (false, ⟨18, by decide⟩, ⟨1, by decide⟩)
  | 1, 13 => (true, ⟨18, by decide⟩, ⟨1, by decide⟩)
  | 1, 14 => (true, ⟨18, by decide⟩, ⟨0, by decide⟩)
  | 1, 15 => (false, ⟨18, by decide⟩, ⟨0, by decide⟩)
  | 1, 16 => (false, ⟨17, by decide⟩, ⟨0, by decide⟩)
  | 2, 0 => (false, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 1 => (true, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 2 => (true, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 2, 3 => (false, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 2, 4 => (false, ⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2, 5 => (true, ⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2, 6 => (true, ⟨0, by decide⟩, ⟨3, by decide⟩)
  | 2, 7 => (false, ⟨0, by decide⟩, ⟨3, by decide⟩)
  | 2, 8 => (false, ⟨1, by decide⟩, ⟨5, by decide⟩)
  | 2, 9 => (true, ⟨1, by decide⟩, ⟨5, by decide⟩)
  | 2, 10 => (true, ⟨1, by decide⟩, ⟨4, by decide⟩)
  | 2, 11 => (false, ⟨1, by decide⟩, ⟨4, by decide⟩)
  | 2, 12 => (false, ⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2, 13 => (true, ⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2, 14 => (true, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 15 => (false, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 16 => (false, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | _, _ => (false, ⟨0, by decide⟩, ⟨0, by decide⟩)

private def validD16 (p : MD16) : Bool :=
  if p.2.1.val == 0 || p.2.1.val == 17 then p.2.2.val < 4
  else if p.2.1.val == 1 || p.2.1.val == 18 then
    p.2.2.val == 0 || p.2.2.val == 1 || p.2.2.val == 4 || p.2.2.val == 5
  else p.2.2.val == 0

private def stepA (k1 k2 : Fin 6) : Bool :=
  (k1.val == 0 && k2.val == 0) ||
  (k1.val == 1 && k2.val == 4) ||
  (k1.val == 2 && k2.val == 1) ||
  (k1.val == 3 && k2.val == 5)

private def stepB (k1 k2 : Fin 6) : Bool :=
  (k1.val == 0 && k2.val == 1) ||
  (k1.val == 2 && k2.val == 3) ||
  (k1.val == 4 && k2.val == 5)

private def adjD16 (u v : MD16) : Bool :=
  (u.1 != v.1 && u.2 == v.2) ||
  (u.1 == false && v.1 == false &&
    ((v.2.1.val == u.2.1.val + 1 && stepA u.2.2 v.2.2) ||
     (u.2.1.val == v.2.1.val + 1 && stepA v.2.2 u.2.2))) ||
  (u.1 == true && v.1 == true && u.2.1 == v.2.1 &&
    (stepB u.2.2 v.2.2 || stepB v.2.2 u.2.2))

private lemma uD16_inj : Function.Injective uD16 := by
  intro a b h; cases a <;> cases b <;> simp [uD16] at h ⊢
private lemma uD16_valid : ∀ c : Bool, validD16 (uD16 c) = true := by decide
private lemma wD16_valid : ∀ (e : Fin 3) (i : Fin 17), validD16 (wD16 e i.val) = true := by decide
private lemma wD16_start : ∀ e : Fin 3, wD16 e 0 = uD16 (![false, false, true] e) := by decide
private lemma wD16_end : ∀ e : Fin 3, wD16 e 16 = uD16 (![true, false, true] e) := by decide
private lemma wD16_adj : ∀ (e : Fin 3) (i : Fin 16), adjD16 (wD16 e i.val) (wD16 e (i.val + 1)) = true := by decide
private lemma wD16_ne_u : ∀ (e : Fin 3) (i : Fin 16), 0 < i.val → ∀ c : Bool, wD16 e i.val ≠ uD16 c := by decide
private lemma wD16_inj : ∀ (e : Fin 3) (i : Fin 16), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 16), 0 < j.val → wD16 e i.val = wD16 d j.val → e = d ∧ i = j := by decide

private abbrev Goal (Q : Type) [Group Q] (a b : Q) : Prop :=
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
          (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

private theorem swap_rails (Q : Type) [Group Q] (a b : Q)
    (h : Goal Q b a) : Goal Q a b := by
  obtain ⟨A, instG, instF, f, l, θ, U, W, hsurj, hl2, hl5, hcard,
    hU, hstart, hend, hadj, hWU, hWW⟩ := h
  let swap : Bool × A → Bool × A := fun p => (!p.1, p.2)
  have hinv : Function.LeftInverse swap swap := by rintro ⟨s, g⟩; cases s <;> rfl
  have hswap : Function.Injective swap := hinv.injective
  have hrel : ∀ u v : Bool × A,
      ((u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f a else f b) * u.2)) →
      (((swap u).1 = false ∧ (swap v).1 = true ∧ (swap v).2 = (swap u).2) ∨
        ((swap u).1 = (swap v).1 ∧
          (swap v).2 = (if (swap u).1 then f b else f a) * (swap u).2)) ∨
      (((swap v).1 = false ∧ (swap u).1 = true ∧ (swap u).2 = (swap v).2) ∨
        ((swap v).1 = (swap u).1 ∧
          (swap u).2 = (if (swap v).1 then f b else f a) * (swap v).2)) := by
    rintro ⟨su, gu⟩ ⟨sv, gv⟩ hr
    rcases hr with ⟨hsu, hsv, hg⟩ | ⟨hs, hg⟩
    · dsimp only at hsu hsv hg; subst hsu; subst hsv; right; left; exact ⟨rfl, rfl, hg.symm⟩
    · dsimp only at hs hg; subst sv; left; right; cases su <;> exact ⟨rfl, hg⟩
  refine ⟨A, instG, instF, f, l, θ, fun c => swap (U c), fun e i => swap (W e i),
    hsurj, hl2, hl5, hcard, hswap.comp hU, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; exact congrArg swap (hstart e)
  · intro e; exact congrArg swap (hend e)
  · intro e i hi
    rcases hadj e i hi with ⟨hne, hr | hr⟩
    · exact ⟨fun hh => hne (hswap hh), hrel _ _ hr⟩
    · exact ⟨fun hh => hne (hswap hh), (hrel _ _ hr).symm⟩
  · intro e i hi1 hi2 c hh; exact hWU e i hi1 hi2 c (hswap hh)
  · intro e i hi1 hi2 d j hj1 hj2 hh; exact hWW e i hi1 hi2 d j hj1 hj2 (hswap hh)

private lemma commutator_commute {Q : Type} [Group Q]
    (hmet : ∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹))
    {x y : Q} (hx : x ∈ commutator Q) (hy : y ∈ commutator Q) : Commute x y := by
  have hgen : ∀ g ∈ ({g : Q | ∃ g₁ ∈ (⊤ : Subgroup Q), ∃ g₂ ∈ (⊤ : Subgroup Q), ⁅g₁, g₂⁆ = g} : Set Q),
      ∀ h ∈ ({g : Q | ∃ g₁ ∈ (⊤ : Subgroup Q), ∃ g₂ ∈ (⊤ : Subgroup Q), ⁅g₁, g₂⁆ = g} : Set Q), Commute g h := by
    rintro g ⟨u, _, v, _, rfl⟩ h ⟨w, _, z, _, rfl⟩
    exact hmet u v w z
  have hcomm_left : ∀ g ∈ ({g : Q | ∃ g₁ ∈ (⊤ : Subgroup Q), ∃ g₂ ∈ (⊤ : Subgroup Q), ⁅g₁, g₂⁆ = g} : Set Q),
      ∀ y ∈ commutator Q, Commute g y := by
    intro g hg y hy
    change y ∈ Subgroup.closure _ at hy
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
    · intro h hh; exact hgen g hg h hh
    · exact Commute.one_right g
    · intro y1 y2 _ _ ih1 ih2; exact Commute.mul_right ih1 ih2
    · intro y1 _ ih1; exact Commute.inv_right ih1
  change x ∈ Subgroup.closure _ at hx
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro g hg; exact hcomm_left g hg y hy
  · exact Commute.one_left y
  · intro x1 x2 _ _ ih1 ih2; exact Commute.mul_left ih1 ih2
  · intro x1 _ ih1; exact Commute.inv_left ih1

private lemma conj_ne_inv_of_odd {Q : Type} [Group Q] [Fintype Q]
    (hodd : Odd (Nat.card Q)) (a b : Q) (hb : b ≠ 1) : a * b * a⁻¹ ≠ b⁻¹ := by
  intro h
  have hpow : ∀ n : ℕ, a ^ n * b * (a ^ n)⁻¹ = if Even n then b else b⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : a ^ (n + 1) * b * (a ^ (n + 1))⁻¹ = a * (a ^ n * b * (a ^ n)⁻¹) * a⁻¹ := by
        rw [pow_succ', mul_inv_rev]; group
      rw [hstep, ih]
      split_ifs with h1 h2
      · exfalso; exact (Nat.not_even_iff_odd.mpr (Even.add_one h1)) h2
      · exact h
      · have hinv : a * b⁻¹ * a⁻¹ = b := by
          have := congrArg Inv.inv h
          simp only [mul_inv_rev, inv_inv, mul_assoc] at this
          simpa [mul_assoc] using this
        exact hinv
      · exfalso; exact ‹¬ Even (n + 1)› (Odd.add_one (Nat.not_even_iff_odd.mp h1))
  have hodd_a : Odd (orderOf a) := Odd.of_dvd_nat hodd (orderOf_dvd_natCard a)
  have h1 := hpow (orderOf a)
  rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one,
    if_neg (Nat.not_even_iff_odd.mpr hodd_a)] at h1
  have hsq : b ^ 2 = 1 := by calc b ^ 2 = b * b := sq b
    _ = b⁻¹ * b := by rw [← h1]
    _ = 1 := inv_mul_cancel b
  have hodd_b : Odd (orderOf b) := Odd.of_dvd_nat hodd (orderOf_dvd_natCard b)
  have hdvd : orderOf b ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hle : orderOf b ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < orderOf b := orderOf_pos b
  obtain ⟨m, hm⟩ := hodd_b
  have hord1 : orderOf b = 1 := by omega
  exact hb (orderOf_eq_one_iff.mp hord1)

private def valK {Q : Type} [Group Q] (a b : Q) : Fin 6 → Q
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => a⁻¹ * b * a
  | ⟨3, _⟩ => b * (a⁻¹ * b * a)
  | ⟨4, _⟩ => a * b * a⁻¹
  | ⟨5, _⟩ => b * (a * b * a⁻¹)

private theorem solve_frob19 (Q : Type) [Group Q] [Fintype Q] (a b : Q)
    (hodd : Odd (Nat.card Q)) (hnc : ¬ Commute a b)
    (hmet : ∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹))
    (ha19 : 19 ≤ orderOf (QuotientGroup.mk' (commutator Q) a))
    (hb1 : QuotientGroup.mk' (commutator Q) b = 1) :
    Goal Q a b := by
  let q : Q →* Q ⧸ commutator Q := QuotientGroup.mk' (commutator Q)
  have hb_mem : b ∈ commutator Q := (QuotientGroup.eq_one_iff b).mp hb1
  have hb_ne1 : b ≠ 1 := by
    intro h; subst h; exact hnc (Commute.one_right a)
  have hconj_pos : a * b * a⁻¹ ∈ commutator Q :=
    (commutator Q).normal_of_characteristic.conj_mem b hb_mem a
  have hconj_neg : a⁻¹ * b * a ∈ commutator Q := by
    have h := (commutator Q).normal_of_characteristic.conj_mem b hb_mem a⁻¹
    simpa [inv_inv] using h
  have hval_mem : ∀ k : Fin 6, valK a b k ∈ commutator Q := by
    intro k; fin_cases k
    · exact (commutator Q).one_mem
    · exact hb_mem
    · exact hconj_neg
    · exact (commutator Q).mul_mem hb_mem hconj_neg
    · exact hconj_pos
    · exact (commutator Q).mul_mem hb_mem hconj_pos
  have hcomm_pos : Commute b (a * b * a⁻¹) := commutator_commute hmet hb_mem hconj_pos
  have hconj_ne_b : a * b * a⁻¹ ≠ b := by
    intro h; apply hnc
    change a * b = b * a
    calc a * b = (a * b * a⁻¹) * a := by simp [mul_assoc]
      _ = b * a := by rw [h]
  have hconj_neg_ne_b : a⁻¹ * b * a ≠ b := by
    intro h; apply hconj_ne_b
    calc a * b * a⁻¹ = a * (a⁻¹ * b * a) * a⁻¹ := by rw [h]
      _ = b := by simp [mul_assoc]
  have hconj_ne_inv : a * b * a⁻¹ ≠ b⁻¹ := conj_ne_inv_of_odd hodd a b hb_ne1
  have hconj_neg_ne_inv : a⁻¹ * b * a ≠ b⁻¹ := by
    have := conj_ne_inv_of_odd hodd a⁻¹ b hb_ne1
    simpa [inv_inv] using this
  have hconj_ne1 : a * b * a⁻¹ ≠ 1 := by
    intro h; apply hb_ne1
    calc b = a⁻¹ * (a * b * a⁻¹) * a := by simp [mul_assoc]
      _ = 1 := by rw [h]; simp
  have hconj_neg_ne1 : a⁻¹ * b * a ≠ 1 := by
    intro h; apply hb_ne1
    calc b = a * (a⁻¹ * b * a) * a⁻¹ := by simp [mul_assoc]
      _ = 1 := by rw [h]; simp
  have hval_inj_0123 : ∀ k1 k2 : Fin 6, k1.val < 4 → k2.val < 4 →
      valK a b k1 = valK a b k2 → k1 = k2 := by
    intro k1 k2 h1 h2 heq
    fin_cases k1 <;> fin_cases k2 <;> dsimp only [valK] at h1 h2 heq <;> try rfl
    all_goals try omega
    · exact absurd heq.symm hb_ne1
    · exact absurd heq.symm hconj_neg_ne1
    · exact absurd (eq_inv_of_mul_eq_one_right heq.symm) hconj_neg_ne_inv
    · exact absurd heq hb_ne1
    · exact absurd heq.symm hconj_neg_ne_b
    · exact absurd (mul_left_cancel (a := b) (by simpa using heq.symm)) hconj_neg_ne1
    · exact absurd heq hconj_neg_ne1
    · exact absurd heq hconj_neg_ne_b
    · exact absurd (mul_right_cancel (b := a⁻¹ * b * a) (by simpa using heq.symm)) hb_ne1
    · exact absurd (eq_inv_of_mul_eq_one_right heq) hconj_neg_ne_inv
    · exact absurd (mul_left_cancel (a := b) (by simpa using heq)) hconj_neg_ne1
    · exact absurd (mul_right_cancel (b := a⁻¹ * b * a) (by simpa using heq)) hb_ne1
  have hval_inj_0145 : ∀ k1 k2 : Fin 6,
      (k1.val = 0 ∨ k1.val = 1 ∨ k1.val = 4 ∨ k1.val = 5) →
      (k2.val = 0 ∨ k2.val = 1 ∨ k2.val = 4 ∨ k2.val = 5) →
      valK a b k1 = valK a b k2 → k1 = k2 := by
    intro k1 k2 h1 h2 heq
    fin_cases k1 <;> fin_cases k2 <;> dsimp only [valK] at h1 h2 heq <;> try rfl
    all_goals try (rcases h1 with h | h | h | h <;> omega)
    · exact absurd heq.symm hb_ne1
    · exact absurd heq.symm hconj_ne1
    · exact absurd (eq_inv_of_mul_eq_one_right heq.symm) hconj_ne_inv
    · exact absurd heq hb_ne1
    · exact absurd heq.symm hconj_ne_b
    · exact absurd (mul_left_cancel (a := b) (by simpa using heq.symm)) hconj_ne1
    · exact absurd heq hconj_ne1
    · exact absurd heq hconj_ne_b
    · exact absurd (mul_right_cancel (b := a * b * a⁻¹) (by simpa using heq.symm)) hb_ne1
    · exact absurd (eq_inv_of_mul_eq_one_right heq) hconj_ne_inv
    · exact absurd (mul_left_cancel (a := b) (by simpa using heq)) hconj_ne1
    · exact absurd (mul_right_cancel (b := a * b * a⁻¹) (by simpa using heq)) hb_ne1
  let φ : MD16 → Bool × Q := fun p => (p.1, valK a b p.2.2 * a ^ p.2.1.val)
  have hφ_valid : ∀ p1 p2 : MD16, validD16 p1 = true → validD16 p2 = true →
      φ p1 = φ p2 → p1 = p2 := by
    rintro ⟨s1, y1, k1⟩ ⟨s2, y2, k2⟩ hv1 hv2 heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨hs, hg⟩
    have hq : (q a) ^ y1.val = (q a) ^ y2.val := by
      have h1 := congrArg q hg
      have hq1 : q (valK a b k1) = 1 := (QuotientGroup.eq_one_iff _).mpr (hval_mem k1)
      have hq2 : q (valK a b k2) = 1 := (QuotientGroup.eq_one_iff _).mpr (hval_mem k2)
      rw [map_mul, map_mul, map_pow, map_pow, hq1, hq2, one_mul, one_mul] at h1
      exact h1
    have hy : y1 = y2 := Fin.ext
      (pow_injOn_Iio_orderOf (lt_of_lt_of_le y1.isLt ha19) (lt_of_lt_of_le y2.isLt ha19) hq)
    subst hs; subst hy
    have hk_eq : valK a b k1 = valK a b k2 := mul_right_cancel hg
    have hk : k1 = k2 := by
      simp only [validD16] at hv1 hv2
      split_ifs at hv1 hv2 with h0 h1
      · exact hval_inj_0123 k1 k2 (of_decide_eq_true hv1) (of_decide_eq_true hv2) hk_eq
      · simp only [Bool.or_eq_true, beq_iff_eq] at hv1 hv2
        exact hval_inj_0145 k1 k2 (by tauto) (by tauto) hk_eq
      · simp only [beq_iff_eq] at hv1 hv2
        exact Fin.ext (hv1.trans hv2.symm)
    subst hk; rfl
  have hstepA : ∀ (y1 y2 : Fin 19) (k1 k2 : Fin 6),
      y2.val = y1.val + 1 → stepA k1 k2 = true →
      valK a b k2 * a ^ y2.val = a * (valK a b k1 * a ^ y1.val) := by
    intro y1 y2 k1 k2 hy hst
    rw [hy, pow_succ']
    fin_cases k1 <;> fin_cases k2 <;> simp [stepA] at hst <;> simp only [valK]
    · simp
    · simp [mul_assoc]
    · simp [mul_assoc]
    · calc b * (a * b * a⁻¹) * (a * a ^ y1.val)
          = (a * b * a⁻¹) * b * (a * a ^ y1.val) := by rw [hcomm_pos.eq]
        _ = a * (b * (a⁻¹ * b * a) * a ^ y1.val) := by simp [mul_assoc]
  have hstepB : ∀ (y : Fin 19) (k1 k2 : Fin 6),
      stepB k1 k2 = true →
      valK a b k2 * a ^ y.val = b * (valK a b k1 * a ^ y.val) := by
    intro y k1 k2 hst
    fin_cases k1 <;> fin_cases k2 <;> simp [stepB] at hst <;> simp only [valK, one_mul, mul_assoc]
  have hadj_φ : ∀ p1 p2 : MD16, validD16 p1 = true → validD16 p2 = true →
      adjD16 p1 p2 = true →
      (SimpleGraph.fromRel (fun u v : Bool × Q =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (φ p1) (φ p2) := by
    rintro ⟨s1, y1, k1⟩ ⟨s2, y2, k2⟩ hv1 hv2 h
    have hne : (s1, y1, k1) ≠ (s2, y2, k2) := by
      intro heq; cases heq
      simp only [adjD16, bne_self_eq_false, Bool.false_and, Bool.false_or,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨_, ⟨hy, _⟩ | ⟨hy, _⟩⟩ | ⟨_, hst | hst⟩
      · omega
      · omega
      · fin_cases k1 <;> simp [stepB] at hst
      · fin_cases k1 <;> simp [stepB] at hst
    refine ⟨fun heq => hne (hφ_valid _ _ hv1 hv2 heq), ?_⟩
    simp only [adjD16, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with (⟨hs, hg⟩ | ⟨⟨hs1, hs2⟩, ⟨hy, hst⟩ | ⟨hy, hst⟩⟩) | ⟨⟨⟨hs1, hs2⟩, hy⟩, hst | hst⟩
    · cases hg
      cases s1 <;> cases s2
      · exact absurd rfl hs
      · left; left; exact ⟨rfl, rfl, rfl⟩
      · right; left; exact ⟨rfl, rfl, rfl⟩
      · exact absurd rfl hs
    · subst hs1; subst hs2
      left; right; exact ⟨rfl, hstepA y1 y2 k1 k2 hy hst⟩
    · subst hs1; subst hs2
      right; right; exact ⟨rfl, hstepA y2 y1 k2 k1 hy hst⟩
    · subst hs1; subst hs2; subst hy
      left; right; exact ⟨rfl, hstepB y1 k1 k2 hst⟩
    · subst hs1; subst hs2; subst hy
      right; right; exact ⟨rfl, hstepB y1 k2 k1 hst⟩
  refine ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, 4, false,
    fun c => φ (uD16 c), fun e i => φ (wD16 e i),
    Function.surjective_id, by decide, by decide, (by intro h; cases h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 heq; exact uD16_inj (hφ_valid _ _ (uD16_valid c1) (uD16_valid c2) heq)
  · intro e; exact congrArg φ (wD16_start e)
  · intro e; exact congrArg φ (wD16_end e)
  · intro e i hi
    exact hadj_φ _ _ (wD16_valid e ⟨i, by omega⟩) (wD16_valid e ⟨i + 1, by omega⟩)
      (wD16_adj e ⟨i, hi⟩)
  · intro e i hi1 hi2 c heq
    exact wD16_ne_u e ⟨i, hi2⟩ hi1 c
      (hφ_valid _ _ (wD16_valid e ⟨i, by omega⟩) (uD16_valid c) heq)
  · intro e i hi1 hi2 d j hj1 hj2 heq
    have h := wD16_inj e ⟨i, hi2⟩ hi1 d ⟨j, hj2⟩ hj1
      (hφ_valid _ _ (wD16_valid e ⟨i, by omega⟩) (wD16_valid d ⟨j, by omega⟩) heq)
    exact ⟨h.1, congrArg Fin.val h.2⟩

end Erdos64PrismFrob19

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro Q _ _ a b _q _hgen hodd hnc hmet _hmon _hnot1 _hnot2 _hnot3 _hne21 _hnot15 hcase
  rcases hcase with ⟨ha19, hb1⟩ | ⟨hb19, ha1⟩
  · exact Erdos64PrismFrob19.solve_frob19 Q a b hodd hnc hmet ha19 hb1
  · exact Erdos64PrismFrob19.swap_rails Q a b
      (Erdos64PrismFrob19.solve_frob19 Q b a hodd (fun h => hnc h.symm) hmet hb19 ha1)
