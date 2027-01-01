import OMAStatements.S_oeis_a240583_c2

-- Reduction oeis-a240583-c2.R1 of A240583: Odd primes satisfying a specific condition (see comments).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a240583_c2_R1

-- The factors run over primes between the sixth and cube roots of E.
def H1 : Prop :=
  ∀ E : ℕ, 1488694 < E →
    let U := (Finset.range (E.sqrt + 1)).filter
      (fun a => a.Prime ∧ E < a ^ 6 ∧ a ^ 3 ≤ E)
    (12 : ℚ) / 25 ≤ ∏ a ∈ U, (1 - 1 / ((a : ℚ) - 1))

-- For each prime a in the band, compare first removals to the population
-- still present just before a. Only excess removals count against the budget.
def H2 : Prop :=
  ∀ E : ℕ, 1488694 < E → Even E →
    let w := E.log2 ^ 3 / 12 + 1
    let d := fun q : ℕ => Nat.dist E (2 * q + 1)
    let P := (Finset.range E).filter (fun q => q % 4 = 3 ∧ (2 * q + 1).Prime ∧
      ∀ r ∈ Finset.range (2 * w + 1), r.Prime → ¬ r * r ∣ q)
    let T := P.filter (fun q => E < (d q).minFac ^ 6)
    let U := (Finset.range (E.sqrt + 1)).filter
      (fun a => a.Prime ∧ E < a ^ 6 ∧ a ^ 3 ≤ E)
    (∑ a ∈ U, max 0 (((T.filter (fun q => (d q).minFac = a)).card : ℚ) -
      ((T.filter (fun q => a ≤ (d q).minFac)).card : ℚ) / ((a : ℚ) - 1))) ≤ (T.card : ℚ) / 20

-- Count products ab by their smaller prime a. The two additional terms pay
-- for the quadratic exceptions and the unscreened prime squares respectively.
def H3 : Prop :=
  ∀ E : ℕ, 1488694 < E → Even E →
    let w := E.log2 ^ 3 / 12 + 1
    let d := fun q : ℕ => Nat.dist E (2 * q + 1)
    let P := (Finset.range E).filter (fun q => q % 4 = 3 ∧ (2 * q + 1).Prime ∧
      ∀ r ∈ Finset.range (2 * w + 1), r.Prime → ¬ r * r ∣ q)
    let T := P.filter (fun q => E < (d q).minFac ^ 6)
    let V := (Finset.range (E.sqrt + 1)).filter (fun a => a.Prime ∧ E < a ^ 3)
    let A := fun a : ℕ => P.filter (fun q => a ∣ d q ∧ a ≤ d q / a ∧ (d q / a).Prime)
    70 * (∑ a ∈ V, (A a).card) + 63 * E.sqrt + 70 * (E / (12 * w)) ≤ 30 * T.card

open Finset OMA.S_oeis_a240583_c2

lemma coverage_at (E p : ℕ) (hle : p ≤ 2 * E) (hp : p.Prime)
    (hr : p % 8 = 7) (hs : Squarefree (p / 2))
    (h₁ : ¬ IsSquare (7 * (p / 2) + 4)) (h₂ : ¬ IsSquare (p / 2 + 1))
    (hd : Nat.dist E p = 1 ∨ (Nat.dist E p).Prime) : Covered E := by
  refine ⟨p, mem_range.mpr (by omega), ?_, ?_, hd⟩
  · refine ⟨hp, by omega, by omega, hs, ?_, h₂⟩
    rwa [show 4 * p - p / 2 = 7 * (p / 2) + 4 by omega]
  · unfold Nat.dist
    omega

lemma root_even {q x : ℕ} (hq : q % 4 = 3) (h : q + 1 = x * x) : x % 2 = 0 := by
  have h2 : x * x % 2 = 0 := by omega
  rw [Nat.mul_mod] at h2
  have hx : x % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases x % 2 <;> norm_num at *

lemma root_seven {q x : ℕ} (hq : q % 4 = 3) (h : 7 * q + 4 = x * x) :
    x % 14 = 5 ∨ x % 14 = 9 := by
  have h14 : x * x % 14 = 11 := by omega
  rw [Nat.mul_mod] at h14
  have hx : x % 14 < 14 := Nat.mod_lt _ (by decide)
  interval_cases x % 14 <;> norm_num at *

-- The possible roots have the forms 2i, 14i+5 and 14i+9.
lemma cover_roots (E : ℕ) (hE : 1488694 < E) :
    ∃ B : Finset ℕ, 10 * B.card ≤ 9 * E.sqrt ∧
      ∀ q < E, q % 4 = 3 → (IsSquare (7 * q + 4) ∨ IsSquare (q + 1)) → q ∈ B := by
  let A := (range (E.sqrt / 2 + 1)).image (fun i => (2 * i) * (2 * i) - 1)
  let N := 8 * (E.sqrt + 1) / 42 + 1
  let C := fun (a : ℕ) => (range N).image (fun i => ((14 * i + a) * (14 * i + a) - 4) / 7)
  have ha : A.card ≤ E.sqrt / 2 + 1 := card_image_le.trans (by rw [card_range])
  have hc (a : ℕ) : (C a).card ≤ N := card_image_le.trans (by rw [card_range])
  refine ⟨A ∪ (C 5 ∪ C 9), ?_, ?_⟩
  · have hbound := (card_union_le A (C 5 ∪ C 9)).trans
      (Nat.add_le_add ha ((card_union_le _ _).trans (Nat.add_le_add (hc 5) (hc 9))))
    have hs : 200 ≤ E.sqrt := Nat.le_sqrt.mpr (by omega)
    unfold N at hbound
    omega
  · intro q hq hr hbad
    rcases hbad with ⟨x, hx⟩ | ⟨x, hx⟩
    · have hlt : 3 * x < 8 * (E.sqrt + 1) := by
        have he := Nat.lt_succ_sqrt E
        simp only [Nat.succ_eq_add_one] at he
        by_contra! h
        nlinarith [Nat.mul_self_le_mul_self h]
      have hm (a : ℕ) (h : x % 14 = a) : q ∈ C a := by
        refine mem_image.mpr ⟨x / 14, mem_range.mpr (by unfold N; omega), ?_⟩
        rw [show 14 * (x / 14) + a = x by omega]
        omega
      apply mem_union.mpr
      right
      exact mem_union.mpr ((root_seven hr hx).imp (hm 5) (hm 9))
    · have hle : x ≤ E.sqrt := Nat.le_sqrt.mpr (by omega)
      have he := root_even hr hx
      apply mem_union.mpr
      left
      refine mem_image.mpr ⟨x / 2, mem_range.mpr (by omega), ?_⟩
      rw [show 2 * (x / 2) = x by omega]
      omega

lemma floor_step (E r : ℕ) (hr : 0 < r) :
    E / (r * (r + 1)) + E / (r + 1) ≤ E / r := by
  apply (Nat.le_div_iff_mul_le hr).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r + 1 by omega)
  have h := Nat.div_mul_le_self E (r * (r + 1))
  have h' := Nat.mul_le_mul_right r (Nat.div_mul_le_self E (r + 1))
  nlinarith

lemma floor_sum (E y : ℕ) (hy : 0 < y) (n : ℕ) :
    (∑ i ∈ range n, E / ((y + i) * (y + i + 1))) + E / (y + n) ≤ E / y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_succ, add_assoc]
    exact le_trans (Nat.add_le_add_left (floor_step E (y + n) (by omega)) _) ih

-- If (2u+1)^2 divides q, its cofactor is 4j+3. Thus
-- 12u(u+1)(j+1) ≤ q. The resulting upper bounds telescope from u = w.
lemma cover_tail (E w : ℕ) (hw : 0 < w) :
    ∃ B : Finset ℕ, B.card ≤ E / (12 * w) ∧
      ∀ q < E, q % 4 = 3 → (∀ r : ℕ, r.Prime → r ≤ 2 * w → ¬ r * r ∣ q) →
        ¬ Squarefree q → q ∈ B := by
  let A := fun i => (range (E / 12 / ((w + i) * (w + i + 1)))).image
    (fun j => (2 * (w + i) + 1) * (2 * (w + i) + 1) * (4 * j + 3))
  refine ⟨(range E).biUnion A, ?_, ?_⟩
  · apply card_biUnion_le.trans
    refine le_trans (b := ∑ i ∈ range E, E / 12 / ((w + i) * (w + i + 1))) ?_ ?_
    · exact sum_le_sum (fun i _ => card_image_le.trans (by rw [card_range]))
    · rw [← Nat.div_div_eq_div_mul]
      exact (Nat.le_add_right _ _).trans (floor_sum (E / 12) w hw E)
  · intro q hq hmod hsmall hns
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨r, hr, hd⟩ := hns
    have hw' : 2 * w < r := lt_of_not_ge (fun h => hsmall r hr h hd)
    have hrq : r ≤ q := Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_right r r) hd)
    obtain ⟨j, hj⟩ := hd
    have hr2 : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
    have hr4 : (r * r) % 4 = 1 := by
      rw [Nat.mul_mod]
      rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with h|h <;> rw [h]
    have hj4 : j % 4 = 3 := by
      rw [hj, Nat.mul_mod, hr4, one_mul, Nat.mod_mod] at hmod
      exact hmod
    let u := r / 2
    have hu : 0 < u := by unfold u; omega
    have hru : r = 2 * u + 1 := by unfold u; omega
    have hjle : j / 4 + 1 ≤ E / 12 / (u * (u + 1)) := by
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < u * (u + 1)),
          Nat.le_div_iff_mul_le (by decide : 0 < 12)]
      calc
        _ = (4 * (u * (u + 1))) * (3 * (j / 4 + 1)) := by ring
        _ ≤ (r * r) * j := Nat.mul_le_mul (by rw [hru]; nlinarith) (by omega)
        _ ≤ E := by omega
    refine mem_biUnion.mpr ⟨u - w, mem_range.mpr (by omega), ?_⟩
    unfold A
    rw [show w + (u - w) = u by omega, ← hru]
    refine mem_image.mpr ⟨j / 4, mem_range.mpr hjle, ?_⟩
    rw [show 4 * (j / 4) + 3 = j by omega, ← hj]

-- Three prime factors, counted with multiplicity, would give d > E.
lemma rough_composite (E d : ℕ) (hd : 1 < d) (he : d ≤ E)
    (hr : E < d.minFac ^ 3) (hc : ¬ d.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ E < a ^ 3 ∧ a ≤ b ∧ d = a * b := by
  let a := d.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b, hb⟩ : a ∣ d := Nat.minFac_dvd d
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
  have hb1 : b ≠ 1 := by
    intro h
    have heq : d = a := by simpa [h] using hb
    exact hc (heq.symm ▸ ha)
  have hab : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hb1).two_le
      ((Nat.minFac_dvd b).trans (by rw [hb]; exact dvd_mul_left _ _))
  refine ⟨a, b, ha, ?_, hr, hab.trans (Nat.minFac_le hb0), hb⟩
  by_contra hbp
  have hsq : a ^ 2 ≤ b :=
    (Nat.pow_le_pow_left hab 2).trans (Nat.minFac_sq_le_self hb0 hbp)
  have hle : a ^ 3 ≤ d := by
    calc
      a ^ 3 = a * a ^ 2 := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ hsq
      _ = d := hb.symm
  exact (not_lt_of_ge (hle.trans he)) hr

-- Insert the largest sieving prime last. Earlier errors can only shrink
-- when multiplied by its survival factor.
lemma sieve_prod (T U : Finset ℕ) (f : ℕ → ℕ)
    (hu : ∀ a ∈ U, 2 ≤ a) :
    (T.card : ℚ) * (∏ a ∈ U, (1 - 1 / ((a : ℚ) - 1))) ≤
      ((T.filter (fun q => f q ∉ U)).card : ℚ) +
      ∑ a ∈ U, max 0 (((T.filter (fun q => f q = a)).card : ℚ) -
        ((T.filter (fun q => a ≤ f q)).card : ℚ) / ((a : ℚ) - 1)) := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | @insert a U hmax ih =>
    have ha : 2 ≤ a := hu a (mem_insert_self _ _)
    have hau : a ∉ U := fun h => lt_irrefl _ (hmax a h)
    have ih' := ih (fun i hi => hu i (mem_insert_of_mem hi))
    let R := T.filter (fun q => f q ∉ U)
    let W := T.filter (fun q => a ≤ f q)
    let D := T.filter (fun q => f q = a)
    let J := T.filter (fun q => f q ∉ insert a U)
    have hw : W ⊆ R := by
      intro q hq
      obtain ⟨ht, hf⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨ht, fun h => (not_lt_of_ge hf) (hmax _ h)⟩
    have hr : R ⊆ J ∪ D := by
      intro q hq
      obtain ⟨ht, hf⟩ := mem_filter.mp hq
      by_cases he : f q = a
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ht, he⟩))
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ht, by simp [he, hf]⟩))
    have hrc : (R.card : ℚ) ≤ J.card + (D.card : ℚ) := by
      exact_mod_cast (card_le_card hr).trans (card_union_le J D)
    have hx : 1 ≤ (a : ℚ) - 1 := by
      have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
      linarith
    have hx0 : 0 < (a : ℚ) - 1 := by linarith
    have hi : 0 ≤ 1 - 1 / ((a : ℚ) - 1) := sub_nonneg.mpr ((div_le_self (by norm_num) hx))
    have hstep : (R.card : ℚ) * (1 - 1 / ((a : ℚ) - 1)) ≤
        J.card + max 0 ((D.card : ℚ) - (W.card : ℚ) / ((a : ℚ) - 1)) := by
      have hdiv := div_le_div_of_nonneg_right
        (show (W.card : ℚ) ≤ R.card by exact_mod_cast card_le_card hw) hx0.le
      rw [mul_sub, mul_one, mul_one_div]
      linarith [le_max_right (0 : ℚ) ((D.card : ℚ) - (W.card : ℚ) / ((a : ℚ) - 1))]
    rw [prod_insert hau, sum_insert hau, mul_comm (1 - _), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ih' hi).trans ?_
    rw [add_mul]
    refine (add_le_add hstep (mul_le_of_le_one_right ?_ (sub_le_self _ (by positivity)))).trans ?_
    · exact sum_nonneg (fun i _ => le_max_left _ _)
    · unfold J D W
      linarith

lemma sifted_cover (E : ℕ) (hE : 1488694 < E) (hev : Even E)
    (h₁ : H1) (h₂ : H2) (hS : H3) : Covered E := by
  let w := E.log2 ^ 3 / 12 + 1
  let d := fun q : ℕ => Nat.dist E (2 * q + 1)
  let P := (Finset.range E).filter (fun q => q % 4 = 3 ∧ (2 * q + 1).Prime ∧
    ∀ r ∈ Finset.range (2 * w + 1), r.Prime → ¬ r * r ∣ q)
  let T := P.filter (fun q => E < (d q).minFac ^ 6)
  let U := (Finset.range (E.sqrt + 1)).filter
    (fun a => a.Prime ∧ E < a ^ 6 ∧ a ^ 3 ≤ E)
  let R := T.filter (fun q => (d q).minFac ∉ U)
  let V := (Finset.range (E.sqrt + 1)).filter (fun a => a.Prime ∧ E < a ^ 3)
  let A := fun a : ℕ => P.filter (fun q => a ∣ d q ∧ a ≤ d q / a ∧ (d q / a).Prime)
  let S := V.biUnion A
  have hu : ∀ a ∈ U, 2 ≤ a := fun a ha => (mem_filter.mp ha).2.1.two_le
  have hstep := sieve_prod T U (fun q => (d q).minFac) hu
  have hbase : (12 : ℚ) / 25 ≤ ∏ a ∈ U, (1 - 1 / ((a : ℚ) - 1)) := h₁ E hE
  have herr : (∑ a ∈ U, max 0 (((T.filter (fun q => (d q).minFac = a)).card : ℚ) -
      ((T.filter (fun q => a ≤ (d q).minFac)).card : ℚ) / ((a : ℚ) - 1))) ≤ (T.card : ℚ) / 20 :=
    h₂ E hE hev
  -- The predicted 48 percent less at most 5 percent leaves 43 percent.
  have hR : 43 * T.card ≤ 100 * R.card := by
    have hm := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (T.card : ℚ) by positivity)
    have hh : (43 : ℚ) * T.card ≤ 100 * (R.card : ℚ) := by
      unfold R
      linarith only [hstep, hm, herr]
    exact_mod_cast hh
  have hpos : 0 < E.sqrt := Nat.le_sqrt.mpr (by omega)
  have hS' : 70 * (∑ a ∈ V, (A a).card) + 63 * E.sqrt + 70 * (E / (12 * w)) ≤
      30 * T.card := hS E hE hev
  have hsum : S.card ≤ ∑ a ∈ V, (A a).card := card_biUnion_le
  obtain ⟨B, hB, roots⟩ := cover_roots E hE
  obtain ⟨C, hC, tail⟩ := cover_tail E w (by unfold w; omega)
  by_contra h
  have hs : R ⊆ S ∪ (B ∪ C) := by
    intro q hq
    obtain ⟨ht, hout⟩ := mem_filter.mp hq
    obtain ⟨hP, hsix⟩ := mem_filter.mp ht
    obtain ⟨hqE, hmod, hp, hsieve⟩ := mem_filter.mp hP
    have hlt := mem_range.mp hqE
    have hsmall (r : ℕ) (hr : r.Prime) (hle : r ≤ 2 * w) : ¬ r * r ∣ q :=
      hsieve r (mem_range.mpr (by omega)) hr
    rw [mem_union, mem_union]
    by_cases hb : IsSquare (7 * q + 4) ∨ IsSquare (q + 1)
    · exact Or.inr (Or.inl (roots q hlt hmod hb))
    by_cases hc : Squarefree q
    swap
    · exact Or.inr (Or.inr (tail q hlt hmod hsmall hc))
    left
    have hnot : ¬ (d q = 1 ∨ (d q).Prime) := by
      intro hd
      apply h
      apply coverage_at E (2 * q + 1) (by omega) hp (by omega) _ _ _ hd
      · rwa [show (2 * q + 1) / 2 = q by omega]
      · rw [show (2 * q + 1) / 2 = q by omega]
        exact fun hsq => hb (Or.inl hsq)
      · rw [show (2 * q + 1) / 2 = q by omega]
        exact fun hsq => hb (Or.inr hsq)
    have he : d q ≤ E := by unfold d Nat.dist; omega
    have hd : 1 < d q := by
      have ne : d q ≠ 1 := fun heq => hnot (Or.inl heq)
      obtain ⟨m, hm'⟩ := hev
      unfold d Nat.dist at ne ⊢
      omega
    have hm : E < (d q).minFac ^ 3 := by
      by_contra! hle
      have hp' := Nat.minFac_prime (show d q ≠ 1 by omega)
      have hsqrt : (d q).minFac ≤ E.sqrt := Nat.le_sqrt.mpr (by
        have hpow := Nat.pow_le_pow_right hp'.pos (by decide : 2 ≤ 3)
        rw [pow_two] at hpow
        exact hpow.trans hle)
      exact hout (mem_filter.mpr ⟨mem_range.mpr (by omega), hp', hsix, hle⟩)
    obtain ⟨a, b, ha, hb', ha3, hab, heq⟩ :=
      rough_composite E (d q) hd he hm (fun hp' => hnot (Or.inr hp'))
    have hsq : a ≤ E.sqrt := Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_left a hab).trans (heq.symm.le.trans he))
    refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), ha, ha3⟩,
      mem_filter.mpr ⟨hP, ?_⟩⟩
    rw [heq, Nat.mul_div_cancel_left b ha.pos]
    exact ⟨dvd_mul_right _ _, hab, hb'⟩
  -- The three exceptional sets together cost at most 3/7 of T.
  have hcount := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add hsum (card_union_le _ _)))
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a240583_c2.main := by
  intro h₁ h₂ hS
  apply Set.eq_empty_of_forall_notMem
  rintro E ⟨hE, _, hev, hn⟩
  exact hn (sifted_cover E hE hev h₁ h₂ hS)

end OMA.R_oeis_a240583_c2_R1
