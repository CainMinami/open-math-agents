import OMAReductions.R_oeis_a360931_c2_R2

-- Credit: @al5ar8
-- Source: https://oeis.org/A360931
-- The conversion from reversed lists to the recurrence below credits
-- @PythonProgrammer77 and @samyycX.

/-!
A prime-successor test for the last parity step of A360931.

Write x,y,z for three successive values and T = 2n for a prefix length.
A value z above T needs an exhausted residue class through T for every
prime divisor of x. The first test charges composite sources of such
values against an order-independent defect C in the set of labels.
The second test looks only at prime sources and the prefix ending at y.
It certifies high even outputs and bounds the possible high odd outputs
without using z in either test. The theorem prefix_bound combines these
facts for every prefix and every orbit obeying the stated greedy rule.
-/

namespace OMA.R_oeis_a360931_c2_R2_H2_R1
open OMA.S_oeis_a360931_c2 Finset

/-- An eventual bound on the low labels, allowing an extra charge for
each composite label whose least prime factor has a complete residue
class through T. This test depends only on the unordered prefix set. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ n ≥ b,
    let f := fun i => a (i+1)
    let T := 2*n
    let S := (range T).image f
    let L := S.filter fun x => x ≤ T
    let C := S.filter fun x => ¬ x.Prime ∧
      ∃ r < x.minFac, ∀ m ∈ Icc 2 T, m % x.minFac = r → m ∈ S
    L.card + C.card ≤ 2 * (L.filter Even).card + n / (128 * (Nat.log 2 n + 1))

/-- At arbitrarily late cutoffs the number of prime sources passing
the sufficient test G dominates the number passing the necessary test Q.
Both tests use only the two inputs and the labels already seen. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ n ≥ b,
    let f := fun i => a (i+1)
    let T := 2*n
    let A := (range (T-2)).filter fun i => (f i).Prime
    let seen := fun i => (range (i+2)).image f
    let Q := A.filter fun i => f i + f (i+1) ∈ seen i ∨
      (T < f i + f (i+1) ∧ Odd (f i + f (i+1))) ∨ T + f i < f (i+1)
    let G := A.filter fun i => T < f i + f (i+1) ∧ Even (f i + f (i+1)) ∧
      f i + f (i+1) ∉ seen i ∧ f (i+1) < 2*f i+2 ∧
        (f (i+1) - f i ≤ 1 ∨ f (i+1) - f i ∈ seen i)
    Q.card ≤ G.card

/-- The residue class under consideration has a candidate above y at y+p.
If that candidate is fresh and all smaller possibilities have already
appeared, the greedy rule has no choice. -/
theorem force_sum {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    (valid : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    (i : ℕ) (hp : (f i).Prime)
    (new : f i + f (i+1) ∉ (range (i+2)).image f)
    (small : f (i+1) < 2 * f i + 2)
    (old : f (i+1) - f i ≤ 1 ∨ f (i+1) - f i ∈ (range (i+2)).image f) :
    f (i+2) = f i + f (i+1) := by
  have hle : f (i+2) ≤ f i + f (i+1) := by
    apply choose i _ ((pos i).trans (Nat.le_add_right _ _))
    · intro j hj he
      exact new (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩)
    · refine ⟨f i,hp,dvd_rfl,?_⟩
      exact Nat.modEq_iff_dvd.mpr (by push_cast; rw [add_sub_cancel_right])
  obtain ⟨q,hq,hdiv,hcong⟩ := valid i
  obtain rfl := ((Nat.dvd_prime hp).mp hdiv).resolve_left hq.ne_one
  have ne : f (i+1) ≠ f (i+2) := fun h => (by have := inj h; omega)
  rcases lt_or_gt_of_ne ne with up|down
  · have hd : f i ∣ f (i+2) - f (i+1) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub up.le]
      exact Nat.modEq_iff_dvd.mp hcong
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : f i ∣ f (i+1) - f (i+2) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub down.le]
      exact Nat.modEq_iff_dvd.mp hcong.symm
    have h₀ := pos (i+2)
    have heq : f (i+1) - f i = f (i+2) := by
      obtain ⟨k,hk⟩ := hd
      by_cases hk' : k < 2
      · interval_cases k <;> simp only [Nat.mul_zero,Nat.mul_one] at hk <;> omega
      · have := Nat.mul_le_mul_left (f i) (by omega : 2 ≤ k)
        omega
    rcases old with h|h
    · omega
    · obtain ⟨j,hj,h⟩ := mem_image.mp h
      have := inj (h.trans heq)
      have := mem_range.mp hj
      omega

/-- Any high odd output at a prime source is detected by a local test.
The last disjunct covers a downward step whose endpoint is still high. -/
theorem detect {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    (valid : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    {T i : ℕ} (hp : (f i).Prime) (hi : T < f (i+2)) (ho : Odd (f (i+2))) :
    f i + f (i+1) ∈ (range (i+2)).image f ∨
      (T < f i + f (i+1) ∧ Odd (f i + f (i+1))) ∨ T + f i < f (i+1) := by
  by_cases hb : f i + f (i+1) ∈ (range (i+2)).image f
  · exact Or.inl hb
  refine Or.inr ?_
  obtain ⟨q,hq,hd,h⟩ := valid i
  obtain rfl := ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
  have ne : f (i+1) ≠ f (i+2) := fun he => (by have := inj he; omega)
  rcases lt_or_gt_of_ne ne with up|down
  · have hle : f (i+2) ≤ f i + f (i+1) := by
      apply choose i _ ((pos i).trans (Nat.le_add_right _ _))
      · intro j hj he
        exact hb (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩)
      · refine ⟨f i,hp,dvd_rfl,?_⟩
        exact Nat.modEq_iff_dvd.mpr (by push_cast; rw [add_sub_cancel_right])
    have hd : f i ∣ f (i+2) - f (i+1) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub up.le]
      exact Nat.modEq_iff_dvd.mp h
    have := Nat.le_of_dvd (by omega) hd
    rw [show f i + f (i+1) = f (i+2) by omega]
    exact Or.inl ⟨hi,ho⟩
  · have hd : f i ∣ f (i+1) - f (i+2) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub down.le]
      exact Nat.modEq_iff_dvd.mp h.symm
    have := Nat.le_of_dvd (by omega) hd
    exact Or.inr (by omega)

/- The high odd outputs are charged either to C or to Q.
All outputs guaranteed by G are distinct high evens. -/

set_option maxHeartbeats 1800000 in
theorem prefix_bound {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    (valid : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    (h0 : f 0 = 2) (h1 : f 1 = 3)
    (n : ℕ) (hn : 2 ≤ n) :
  let T := 2*n
  let S := (range T).image f
  let L := S.filter fun x => x ≤ T
  let C := S.filter fun x => ¬ x.Prime ∧
    ∃ r < x.minFac, ∀ m ∈ Icc 2 T, m % x.minFac = r → m ∈ S
  let A := (range (T-2)).filter fun i => (f i).Prime
  let seen := fun i => (range (i+2)).image f
  let Q := A.filter fun i => f i + f (i+1) ∈ seen i ∨
    (T < f i + f (i+1) ∧ Odd (f i + f (i+1))) ∨ T + f i < f (i+1)
  let G := A.filter fun i => T < f i + f (i+1) ∧ Even (f i + f (i+1)) ∧
    f i + f (i+1) ∉ seen i ∧ f (i+1) < 2*f i+2 ∧
      (f (i+1) - f i ≤ 1 ∨ f (i+1) - f i ∈ seen i)
  T + G.card + 2 * (L.filter Even).card ≤ 2 * ((range T).filter fun i => Even (f i)).card +
    L.card + C.card + Q.card := by
  classical
  intro T S L C A seen Q G
  let E := S.filter Even
  let O := S.filter Odd
  let P := L.filter Odd
  let Y := (range (T-2)).filter fun i => ¬(f i).Prime ∧ T < f (i+2)
  let shift := fun i => f (i+2)
  have hs : Function.Injective shift := by
    intro i j h
    have := inj h
    omega
  have hY : Y.card ≤ C.card := by
    apply card_le_card_of_injOn f _ inj.injOn
    intro i hi
    obtain ⟨hi,np,hh⟩ := mem_filter.mp hi
    have hii := mem_range.mp hi
    have hp := Nat.minFac_prime (by have := pos i; omega : f i ≠ 1)
    refine mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,np,
      f (i+1) % (f i).minFac,Nat.mod_lt _ hp.pos,?_⟩
    intro m hm hr
    obtain ⟨h2,hu⟩ := mem_Icc.mp hm
    by_contra bad
    have hl := choose i m h2 (fun j hj he =>
      bad (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩))
      ⟨(f i).minFac,hp,Nat.minFac_dvd _,hr.symm⟩
    omega
  have hO : O ⊆ (P ∪ Y.image shift) ∪ Q.image shift := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_filter.mp hx
    simp only [mem_union]
    by_cases low : x ≤ T
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,low⟩,ho⟩))
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have hl := mem_range.mp hk
    have hkk : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp only [h0,h1] at low <;> dsimp only [T] at low <;> omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkk
    rw [Nat.add_comm 2 i] at hl low ho ⊢
    by_cases hp : (f i).Prime
    · exact Or.inr (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,detect inj pos choose valid hp (by omega) ho⟩,rfl⟩)
    · exact Or.inl (Or.inr (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_range.mpr (by omega),hp,by omega⟩,rfl⟩))
  have hG (i : ℕ) (hi : i ∈ G) : shift i ∈ E ∧ T < shift i := by
    obtain ⟨ha,ht,he,hnew,hsz,hlo⟩ := mem_filter.mp hi
    obtain ⟨hil,hp⟩ := mem_filter.mp ha
    have hi' := mem_range.mp hil
    have heq : shift i = f i + f (i+1) := force_sum inj pos choose valid i hp hnew hsz hlo
    exact ⟨mem_filter.mpr ⟨mem_image.mpr ⟨i+2,mem_range.mpr (by omega),rfl⟩,heq.symm ▸ he⟩,
      ht.trans_eq heq.symm⟩
  let W := L.filter Even
  have hW (x : ℕ) (hx : x ∈ W) : x ∈ E ∧ x ≤ T := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact ⟨mem_filter.mpr ⟨hx,he⟩,hl⟩
  have hdis : Disjoint W (G.image shift) := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact (not_le.mpr (hG i hi).2) (hW _ hx).2
  have sub : W ∪ G.image shift ⊆ E := by
    apply union_subset (fun x hx => (hW x hx).1)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (hG i hi).1
  have hPG := card_le_card sub
  rw [card_union_of_disjoint hdis,card_image_of_injective _ hs] at hPG
  have cw : W.card + P.card ≤ L.card := by
    have hd : Disjoint W P := by
      apply disjoint_left.mpr
      intro x hx hp
      exact Nat.not_even_iff_odd.mpr (mem_filter.mp hp).2 (mem_filter.mp hx).2
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have he : E.card = ((range T).filter fun i => Even (f i)).card := by
    have heq : E = ((range T).filter fun i => Even (f i)).image f := by
      ext x
      simp only [E,S,mem_image,mem_filter]
      constructor
      · rintro ⟨⟨i,hi,rfl⟩,he⟩
        exact ⟨i,⟨hi,he⟩,rfl⟩
      · rintro ⟨i,⟨hi,he⟩,rfl⟩
        exact ⟨⟨i,hi,rfl⟩,he⟩
    rw [heq,card_image_of_injective _ inj]
  have ht : T ≤ E.card + O.card := by
    have hsub : S ⊆ E ∪ O := by
      intro x hx
      rcases x.even_or_odd with he|ho
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,ho⟩)
    have cs : S.card = T := by unfold S; rw [card_image_of_injective _ inj,card_range]
    exact cs.symm.le.trans ((card_le_card hsub).trans (card_union_le _ _))
  have m := card_le_card hO
  have v := card_union_le P (Y.image shift)
  have w := card_union_le (P ∪ Y.image shift) (Q.image shift)
  have i : (Y.image shift).card ≤ Y.card := card_image_le
  have j : (Q.image shift).card ≤ Q.card := card_image_le
  change T + G.card + 2 * W.card ≤ _
  omega

-- Credit: @PythonProgrammer77 and @samyycX, orbit and conversion to the recurrence.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0cf1d8705f5e6ca9f4590a2c8bbdb9365cd6cc78/reductions/oeis-a360931-c2.R1.lean
set_option maxHeartbeats 1000000 in
theorem orbit_facts :
    let f := fun i => a (i+1)
    Function.Injective f ∧ (∀ i, 2 ≤ f i) ∧
    (∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z) ∧
    (∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p]) ∧
    f 0 = 2 ∧ f 1 = 3 := by
  intro f
  let eligible (f : ℕ → ℕ) (n m : ℕ) : Prop :=
    ∃ p : ℕ, p.Prime ∧ p ∣ f n ∧ f (n + 1) ≡ m [MOD p]

  let Greedy (f : ℕ → ℕ) : Prop :=
    ∀ n m, 2 ≤ m → (∀ i ≤ n + 1, f i ≠ m) → eligible f n m → f (n + 2) ≤ m

  have gcd_iff (u v m : ℕ) (hu : 0 < u) :
      1 < Nat.gcd (Int.natAbs ((m : ℤ) - v)) u ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ v ≡ m [MOD p] := by
    constructor
    · intro h
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
      refine ⟨p, hp, dvd_trans hpd (Nat.gcd_dvd_right _ _), Nat.modEq_iff_dvd.mpr ?_⟩
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_left _ _)))
    · rintro ⟨p, hp, hpu, hv⟩
      have hpd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp hv))
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu) (Nat.dvd_gcd hpd hpu))

  let Candidates (l : List ℕ) : Set ℕ :=
    {m | 1 < m ∧ m ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)}

  have candidates_nonempty {l : List ℕ} (hl : 1 < l.getD 1 0) :
      (Candidates l).Nonempty := by
    let m := l.getD 0 0 + (l.sum + 2) * l.getD 1 0
    have hmul : l.sum + 2 ≤ (l.sum + 2) * l.getD 1 0 := by
      simpa only [mul_one] using Nat.mul_le_mul_left (l.sum + 2) (by omega : 1 ≤ l.getD 1 0)
    have hm : l.sum + 2 ≤ m := by unfold m; omega
    have hI : (l.getD 1 0 : ℤ) ∣ (m : ℤ) - (l.getD 0 0 : ℤ) := by
      refine ⟨(l.sum : ℤ) + 2, ?_⟩
      unfold m
      push_cast
      ring
    have hd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hI)
    exact ⟨m, by omega, fun h => by have := List.le_sum_of_mem h; omega,
      hl.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd hd dvd_rfl))⟩

  have next_mem {l : List ℕ} (hl : 1 < l.getD 1 0) : next l ∈ Candidates l :=
    Nat.sInf_mem (candidates_nonempty hl)

  let orbit (n : ℕ) : ℕ := (terms n).getD 1 0

  have orbit_next (n : ℕ) : orbit (n + 2) = next (terms n) := rfl

  have orbit_last (n : ℕ) : orbit (n + 1) = (terms n).getD 0 0 := rfl

  have orbit_gt_pair (n : ℕ) : 1 < orbit n ∧ 1 < orbit (n + 1) := by
    induction n with
    | zero => exact (by decide : 1 < 2 ∧ 1 < 3)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [orbit_next n]
      exact (next_mem ih.1).1

  have mem_terms (m n : ℕ) : m ∈ terms n ↔ ∃ i ≤ n + 1, orbit i = m := by
    induction n with
    | zero =>
      constructor
      · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨0, by decide, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    | succ n ih =>
      rw [terms, List.mem_cons, ← orbit_next, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n + 2, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases he : i = n + 2
        · exact Or.inl (by rw [he])
        · exact Or.inr ⟨i, by omega, rfl⟩

  have orbit_inj : Function.Injective orbit := by
    have hneq {i j : ℕ} (hij : i < j) : orbit i ≠ orbit j := by
      intro heq
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have hi : i = 0 := by omega
          subst i
          cases (show (2 : ℕ) = 3 from heq)
        | succ j =>
          have hn := (next_mem (orbit_gt_pair j).1).2.1
          exact hn ((mem_terms _ _).mpr ⟨i, by omega, heq.trans (orbit_next j)⟩)
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (hneq h heq).elim
    · exact h
    · exact (hneq h heq.symm).elim

  have orbit_greedy : Greedy orbit := by
    intro n m hm hu he
    rw [orbit_next]
    change sInf (Candidates (terms n)) ≤ m
    apply Nat.sInf_le
    change 1 < m ∧ m ∉ terms n ∧ _
    refine ⟨by omega, fun hm => ?_, ?_⟩
    · obtain ⟨i, hi, h⟩ := (mem_terms m n).mp hm
      exact hu i hi h
    · rw [← orbit_last]
      exact (gcd_iff _ _ _ ((orbit_gt_pair n).1.trans' Nat.zero_lt_one)).mpr he

  have orbit_valid (n : ℕ) : eligible orbit n (orbit (n + 2)) := by
    rw [orbit_next]
    exact (gcd_iff _ _ _ ((orbit_gt_pair n).1.trans' Nat.zero_lt_one)).mp
      (next_mem (orbit_gt_pair n).1).2.2

  have a_succ (n : ℕ) : a (n + 1) = orbit n := by
    have hlen (i : ℕ) : (terms i).length = i + 2 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [terms, List.length_cons, ih]
    unfold a
    rw [Nat.add_sub_cancel, List.getD_reverse n (by rw [hlen]; omega), hlen]
    rw [show n + 1 + 2 - 1 - n = 2 by omega]
    rfl

  have h : f = orbit := funext a_succ
  rw [h]
  exact ⟨orbit_inj, fun i => (orbit_gt_pair i).1, orbit_greedy, orbit_valid, rfl, rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a360931_c2_R2.H2 := by
  rintro ⟨b₀,hlo⟩ hprime b
  obtain ⟨n,hn,hg⟩ := hprime (max b (max b₀ 2))
  refine ⟨n,by omega,?_⟩
  obtain ⟨inj,pos,choose,valid,h0,h1⟩ := orbit_facts
  have hw := prefix_bound inj pos choose valid h0 h1 n (by omega)
  have hl := hlo n (by omega)
  dsimp only at hw hl hg
  omega

end OMA.R_oeis_a360931_c2_R2_H2_R1
