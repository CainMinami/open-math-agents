import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2_H2_R1

/-!
Source: https://arxiv.org/abs/2506.00360, Conjecture 4.1.
Credit: @djinyus. Uses @dynamicwebpaige's counts and @kumagi's sign lemmas from the
ancestors of PR #434421. The marginal argument follows desk note #3457834.

Index a cylinder by its prescribed output set I. Its input for output
i is b i. A swap acting on these outputs can miss I, cross it, or lie
inside it. Summing all crossing swaps at one output releases exactly
that constraint and subtracts the original cylinder. At the first
nonvanishing order k the resulting diagonal coefficient is
choose(n-k,2) - k. It dominates the internal swaps and the single
translated cylinder on the other side of the equation.
-/

namespace SignedSlices
open OMA.S_arxiv_2506_00360
open OMA.R_arxiv_2506_00360_R1_H1_R1 (card_transpositions_fixing)
open OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2 (swapSign swapInv)
open Equiv Perm Finset
open scoped Classical
variable {n : ℕ}

private noncomputable def mass (f : SymmetricGroup n → ℤ) (I : Finset (Fin n))
    (b t : SymmetricGroup n) : ℤ :=
  ∑ x, if ∀ i ∈ I, x (b i) = t i then f x else 0

private noncomputable def swaps (n : ℕ) :=
  (univ : Finset (SymmetricGroup n)).filter fun t => t ∈ transpositions n

private noncomputable def fixed (I : Finset (Fin n)) :=
  (swaps n).filter fun t => ∀ i ∈ I, t i = i

private theorem project (f : SymmetricGroup n → ℤ) {p : SymmetricGroup n}
    (hp : p ∈ transpositions n) (odd : ∀ x, sign x ≠ 1 → f x = 0)
    (eig : ∀ g, sign g = 1 →
      (∑ x : SymmetricGroup n, if g*p*x⁻¹ ∈ transpositions n then f x else 0) = f g)
    (I : Finset (Fin n)) (b : SymmetricGroup n) :
    mass f I (p*b) 1 = ∑ t ∈ swaps n, mass f I b t := by
  have allg (g : SymmetricGroup n) :
      f g = ∑ x : SymmetricGroup n, if g*p*x⁻¹ ∈ transpositions n then f x else 0 := by
    by_cases h : sign g = 1
    · exact (eig g h).symm
    rw [odd g h]
    symm
    apply sum_eq_zero
    intro x _
    split_ifs with hx
    · apply odd
      intro he
      have hh := swapSign hx
      rw [map_mul, map_mul, swapSign hp, map_inv, he] at hh
      exact h (by simpa using hh)
    · rfl
  unfold mass
  conv_lhs =>
    enter [2, g]
    rw [allg g, ite_sum_zero]
  rw [swaps, sum_filter]
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let e : SymmetricGroup n ≃ SymmetricGroup n := Equiv.mulRight (p*x⁻¹)
  apply Fintype.sum_equiv e
  intro g
  let t := g*p*x⁻¹
  have he : e g = t := (mul_assoc g p x⁻¹).symm
  rw [he]
  by_cases ht : t ∈ transpositions n
  · have eq (i : Fin n) : g ((p*b) i) = (1 : SymmetricGroup n) i ↔ x (b i) = t i := by
      have e1 : t * x = g*p := by unfold t; group
      change (g*p) (b i) = i ↔ _
      rw [← e1, Perm.mul_apply, eq_comm, ← Equiv.Perm.inv_eq_iff_eq, swapInv ht, eq_comm]
    simp only [show g*p*x⁻¹ ∈ transpositions n from ht, ht, if_true, eq]
  · simp [ht, show g*p*x⁻¹ ∉ transpositions n from ht]

private theorem parts (I : Finset (Fin n)) (F : SymmetricGroup n → ℤ) :
    ∑ t ∈ swaps n, F t =
      (∑ i ∈ I, ∑ j ∈ Iᶜ, F (swap i j)) +
      ((∑ t ∈ fixed I, F t) + ∑ t ∈ fixed Iᶜ, F t) := by
  classical
  have fix {t : SymmetricGroup n} {J : Finset (Fin n)} (h : t ∈ fixed J) :
      ∀ i ∈ J, t i = i := (mem_filter.mp h).2
  have sub (J : Finset (Fin n)) : fixed J ⊆ swaps n := filter_subset _ _
  have mem {i j : Fin n} {J : Finset (Fin n)} (ne : i ≠ j) (hi : i ∉ J) (hj : j ∉ J) :
      swap i j ∈ fixed J := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,j,ne,rfl⟩,?_⟩
    exact fun k hk => swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)
  have both : Disjoint (fixed I) (fixed Iᶜ) := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨i,j,ne,rfl⟩ := (mem_filter.mp (sub I ht)).2
    have hh : swap i j i = i := by
      by_cases hi : i ∈ I
      · exact fix ht i hi
      · exact fix hu i (mem_compl.mpr hi)
    exact ne (by simpa using hh.symm)
  let C := swaps n \ (fixed I ∪ fixed Iᶜ)
  have cross : (∑ i ∈ I, ∑ j ∈ Iᶜ, F (swap i j)) = ∑ t ∈ C, F t := by
    rw [← sum_product I Iᶜ (fun z => F (swap z.1 z.2))]
    refine sum_bij (fun z _ => swap z.1 z.2) ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨i,j⟩ hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      change i ∈ I at hi
      change j ∈ Iᶜ at hj
      have ne : i ≠ j := by rintro rfl; exact mem_compl.mp hj hi
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,j,ne,rfl⟩,?_⟩
      intro h
      rcases mem_union.mp h with h | h
      · exact ne (by simpa using (fix h i hi).symm)
      · exact ne (by simpa using fix h j hj)
    · rintro ⟨i,j⟩ hx ⟨k,l⟩ hy e
      simp only [mem_product, mem_compl] at hx hy
      change swap i j = swap k l at e
      have val : swap k l i = j := by rw [← e, swap_apply_left]
      have ik : i = k := by
        by_contra h
        rw [swap_apply_of_ne_of_ne h (by rintro rfl; exact hy.2 hx.1)] at val
        exact hx.2 (val ▸ hx.1)
      subst k
      rw [swap_apply_left] at val
      exact Prod.ext rfl val.symm
    · intro t ht
      obtain ⟨hs,hno⟩ := mem_sdiff.mp ht
      obtain ⟨i,j,ne,rfl⟩ := (mem_filter.mp hs).2
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
      · exact (hno (mem_union_right _ (mem ne (by simpa using hi) (by simpa using hj)))).elim
      · exact ⟨(i,j),mem_product.mpr ⟨hi,mem_compl.mpr hj⟩,rfl⟩
      · exact ⟨(j,i),mem_product.mpr ⟨hj,mem_compl.mpr hi⟩,swap_comm _ _⟩
      · exact (hno (mem_union_left _ (mem ne hi hj))).elim
  rw [cross, ← sum_union both]
  exact (sum_sdiff (union_subset (sub I) (sub Iᶜ))).symm

private theorem release (f : SymmetricGroup n → ℤ) (I : Finset (Fin n))
    (b : SymmetricGroup n) (i : Fin n) (hi : i ∈ I) :
    ∑ j ∈ Iᶜ, mass f I b (swap i j) = mass f (I.erase i) b 1 - mass f I b 1 := by
  unfold mass
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  let y := x (b i)
  have cond (j : Fin n) (hj : j ∈ Iᶜ) :
      (∀ a ∈ I, x (b a) = swap i j a) ↔
      (∀ a ∈ I.erase i, x (b a) = a) ∧ y = j := by
    constructor
    · intro h
      refine ⟨?_, (h i hi).trans (swap_apply_left i j)⟩
      intro a ha
      obtain ⟨ne,ha⟩ := mem_erase.mp ha
      exact (h a ha).trans (swap_apply_of_ne_of_ne ne (by rintro rfl; exact mem_compl.mp hj ha))
    · rintro ⟨h,e⟩ a ha
      by_cases ne : a = i
      · subst a
        exact e.trans (swap_apply_left i j).symm
      rw [swap_apply_of_ne_of_ne ne (by rintro rfl; exact mem_compl.mp hj ha)]
      exact h a (mem_erase.mpr ⟨ne,ha⟩)
  have whole : (∀ a ∈ I, x (b a) = a) ↔
      (∀ a ∈ I.erase i, x (b a) = a) ∧ y = i := by
    exact ⟨fun h => ⟨fun a ha => h a (mem_erase.mp ha).2, h i hi⟩,
      fun ⟨h,e⟩ a ha => by
        by_cases ne : a = i
        · subst a; exact e
        exact h a (mem_erase.mpr ⟨ne,ha⟩)⟩
  have move :
      (∑ j ∈ Iᶜ, if ∀ a ∈ I, x (b a) = swap i j a then f x else 0) =
      ∑ j ∈ Iᶜ, if (∀ a ∈ I.erase i, x (b a) = a) ∧ y = j then f x else 0 := by
    apply sum_congr rfl
    intro j hj
    simp only [cond j hj]
  rw [move]
  have normalize (A : Finset (Fin n)) :
      (if ∀ a ∈ A, x (b a) = (1 : SymmetricGroup n) a then f x else 0) =
      (if ∀ a ∈ A, x (b a) = a then f x else 0) := if_congr Iff.rfl rfl rfl
  rw [normalize, normalize]
  simp only [whole]
  by_cases h : ∀ a ∈ I.erase i, x (b a) = a
  · have key : y ∈ I ↔ y = i := by
      refine ⟨fun hy => ?_, fun e => e.symm ▸ hi⟩
      by_contra ne
      have e : x (b y) = x (b i) := h y (mem_erase.mpr ⟨ne,hy⟩)
      exact ne (b.injective (x.injective e))
    simp only [and_iff_right h, sum_ite_eq, mem_compl, key]
    rw [if_pos h]
    by_cases e : y = i <;> simp [e]
  · simp only [h, false_and, if_false, sum_const_zero, sub_zero]

private theorem adjust (f : SymmetricGroup n → ℤ) (I : Finset (Fin n))
    (b t : SymmetricGroup n) :
    mass f I b t = mass f (I.image t) (b*t⁻¹) 1 := by
  unfold mass
  refine sum_congr rfl fun x _ => ?_
  have cancel (i : Fin n) : t⁻¹ (t i) = i := t.symm_apply_apply i
  simp only [forall_mem_image, Perm.mul_apply, cancel, Perm.one_apply]

private theorem count (I : Finset (Fin n)) :
    (fixed I).card = (n-I.card)*(n-I.card-1)/2 := by
  rw [fixed, swaps, filter_filter]
  exact card_transpositions_fixing n I

private theorem gap (k : ℕ) (hn : 12 ≤ n) (hk : k < n/2) :
    1 + k + k*(k-1)/2 < (n-k)*(n-k-1)/2 := by
  have hh : k+2 ≤ n-k := by omega
  by_cases h : k = 0
  · subst k
    have := Nat.mul_le_mul hn (show 11 ≤ n-1 by omega)
    simp only [Nat.sub_zero]
    omega
  have := Nat.mul_le_mul hh (show k+1 ≤ n-k-1 by omega)
  have he : (k+2)*(k+1) = k*(k-1)+4*k+2 := by
    have h1 : k-1+1 = k := by omega
    nlinarith
  omega

private theorem balance (f : SymmetricGroup n → ℤ) {p : SymmetricGroup n}
    (I : Finset (Fin n)) (b : SymmetricGroup n)
    (proj : mass f I (p*b) 1 = ∑ t ∈ swaps n, mass f I b t)
    (low : ∀ i ∈ I, mass f (I.erase i) b 1 = 0) :
    ((fixed I).card : ℤ) * mass f I b 1 =
      mass f I (p*b) 1 + I.card * mass f I b 1 - ∑ t ∈ fixed Iᶜ, mass f I b t := by
  rw [parts I (mass f I b)] at proj
  have hc : (∑ i ∈ I, ∑ j ∈ Iᶜ, mass f I b (swap i j)) =
      (I.card : ℤ) * (-mass f I b 1) := by
    calc
      _ = ∑ _i ∈ I, -mass f I b 1 := by
        refine sum_congr rfl fun i hi => ?_
        rw [release f I b i hi, low i hi, zero_sub]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have he : (∑ t ∈ fixed I, mass f I b t) = ((fixed I).card : ℤ) * mass f I b 1 := by
    calc
      _ = ∑ _t ∈ fixed I, mass f I b 1 := by
        refine sum_congr rfl fun t ht => ?_
        have h := (mem_filter.mp ht).2
        unfold mass
        refine sum_congr rfl fun x _ => ?_
        have test : (∀ i ∈ I, x (b i) = t i) ↔ (∀ i ∈ I, x (b i) = i) := by
          exact ⟨fun e i hi => (e i hi).trans (h i hi),
            fun e i hi => (e i hi).trans (h i hi).symm⟩
        exact if_congr test rfl rfl
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hc,he] at proj
  linear_combination -proj

set_option maxHeartbeats 800000 in
private theorem vanish (hn : 12 ≤ n) (f : SymmetricGroup n → ℤ) {p : SymmetricGroup n}
    (proj : ∀ I b, mass f I (p*b) 1 = ∑ t ∈ swaps n, mass f I b t)
    (k : ℕ) (hk : k < n/2) (J : Finset (Fin n)) (hj : J.card = k)
    (c : SymmetricGroup n) : mass f J c 1 = 0 := by
  induction k using Nat.strong_induction_on generalizing J c with
  | h k ih =>
    let D := (univ : Finset (Finset (Fin n) × SymmetricGroup n)).filter fun z => z.1.card = k
    have mem (A : Finset (Fin n)) (a : SymmetricGroup n) (h : A.card = k) : (A,a) ∈ D :=
      mem_filter.mpr ⟨mem_univ _, h⟩
    obtain ⟨⟨I,b⟩, hI, hmax⟩ := D.exists_max_image (fun z => |mass f z.1 z.2 1|)
      ⟨(J,c),mem J c hj⟩
    have hi : I.card = k := (mem_filter.mp hI).2
    let z := mass f I b 1
    have small : |mass f J c 1| ≤ |z| := hmax (J,c) (mem J c hj)
    suffices z = 0 by simpa [this] using small
    by_contra nz
    have low (i : Fin n) (h : i ∈ I) : mass f (I.erase i) b 1 = 0 := by
      have l := card_erase_lt_of_mem h
      rw [hi] at l
      exact ih _ l (l.trans hk) _ rfl b
    have bound : |∑ t ∈ fixed Iᶜ, mass f I b t| ≤ ((fixed Iᶜ).card : ℤ)*|z| := by
      apply (abs_sum_le_sum_abs _ _).trans
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro t _
      rw [adjust f I b t]
      exact hmax (I.image t,b*t⁻¹) (mem _ _ (by rw [card_image_of_injective I t.injective, hi]))
    have dom : 1 + (I.card : ℤ) + (fixed Iᶜ).card < ((fixed I).card : ℤ) := by
      have sub : I.card ≤ n := by simpa using card_le_univ I
      rw [count, count, card_compl, Fintype.card_fin, Nat.sub_sub_self sub, hi]
      exact_mod_cast gap k hn hk
    have left := mul_lt_mul_of_pos_right dom (abs_pos.mpr nz)
    have mid : |mass f I (p*b) 1| ≤ |z| := hmax (I,p*b) (mem I (p*b) hi)
    have key : ((fixed I).card : ℤ) * |z| ≤
        |z| + (I.card : ℤ)*|z| + ((fixed Iᶜ).card : ℤ)*|z| := by
      calc
        _ = |((fixed I).card : ℤ)*mass f I b 1| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _) ]
        _ ≤ |mass f I (p*b) 1 + I.card * z| + |∑ t ∈ fixed Iᶜ, mass f I b t| := by
          rw [balance f I b (proj I b) low]
          exact abs_sub _ _
        _ ≤ _ := by
          apply add_le_add _ bound
          apply (abs_add_le _ _).trans
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          exact add_le_add mid le_rfl
    exact (not_le_of_gt left) (by linarith only [key])

end SignedSlices

open SignedSlices OMA.S_arxiv_2506_00360 Equiv Perm Finset
open scoped Classical

theorem OMA.solution : OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro n hn _ p hp f odd eig I b hk
  by_cases ex : ∃ w : SymmetricGroup n, ∀ i ∈ I, w i = b i
  · obtain ⟨w, hw⟩ := ex
    have zero := vanish hn f (project f hp odd eig) I.card hk (I.image w)
      (card_image_of_injective I w.injective) w⁻¹
    conv_rhs => rw [← zero]
    unfold mass
    refine sum_congr rfl fun x _ => ?_
    have cancel (i : Fin n) : w⁻¹ (w i) = i := w.symm_apply_apply i
    have same : (∀ i ∈ I, x i = b i) ↔ (∀ i ∈ I, x i = w i) :=
      ⟨fun h i hi => (h i hi).trans (hw i hi).symm,
       fun h i hi => (h i hi).trans (hw i hi)⟩
    apply if_congr _ rfl rfl
    simp only [same, forall_mem_image, Perm.one_apply, cancel]
  · exact sum_eq_zero fun x _ => if_neg (fun h => ex ⟨x,h⟩)
