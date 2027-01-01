import OMAStatements.S_oeis_a229244_c2
import Mathlib

/-!
Proof of the completing edition of oeis-a229244.

Conjunct 1 is the parent's theorem, proved here by the parent's proof upstream (credited in the
statement), copied unchanged apart from the names.

New part: for every r ≥ 2 the number `G r n` of permutations of `Fin n` with no r-cycle satisfies
`G r n / n! = t r (n / r)`, where `t r k = Sum_{i ≤ k} (-1)^i / (r^i i!)`. This is the argument of
our edition oeis-a029577-c2 (r = 10) with 10 replaced by r: Mathlib's
`Equiv.Perm.card_of_cycleType_mul_eq` counts the permutations with exactly j cycles of length r,
the sum over j gives an identity that `t` also satisfies, and strong induction finishes. For
n ≥ 3 the length m = (n+1)/2 is at least 2, so a cycle of length m is an m in the cycle type,
`A n = n! - G m n`, and n / m is 1 (n odd) or 2 (n even), which gives the closed forms. The cases
n ≤ 2 are checked by `decide`.
-/

namespace OMA.P_oeis_a229244_c2

open Finset Equiv OMA.S_oeis_a229244_c2

/-- The parent's theorem, by the parent's proof upstream. -/
theorem parentRec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 1) * a n + (-3 * (n : ℚ) + 1) * a (n - 1) -
      ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 2 * (n : ℚ) - 1) * a (n - 2) +
      ((n : ℚ) - 2) * ((n : ℚ) - 3) ^ 2 * a (n - 3) = 0 := by
  rintro (_ | _ | _ | _ | k) h <;> try omega
  obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;>
    simp (disch := omega) [a, add_assoc, Nat.mul_add_div,
      Nat.cast_choose ℚ, show ∀ m c, m ≤ c → 2*i+c-(i+m) = i+(c-m) by omega,
      Nat.factorial_succ] <;>
    field_simp <;> ring

variable {r : ℕ}

/-- The truncated sums t r k = Sum_{i=0..k} (-1)^i/(r^i i!). -/
def t (r k : ℕ) : ℚ := ∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ i / ((r : ℚ) ^ i * (i.factorial : ℚ))

-- New part.

/-- product identity -/
theorem typeData (μ : Multiset ℕ) (j : ℕ) (hr : r ∉ μ) :
    (μ + Multiset.replicate j r).sum = μ.sum + r * j ∧
    (μ + Multiset.replicate j r).prod = μ.prod * r ^ j ∧
    (∏ x ∈ (μ + Multiset.replicate j r).toFinset, ((μ + Multiset.replicate j r).count x).factorial)
      = (∏ x ∈ μ.toFinset, (μ.count x).factorial) * j.factorial := by
  refine ⟨by simp [Multiset.sum_replicate, mul_comm], by simp [Multiset.prod_replicate], ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hT : (μ + Multiset.replicate j r).toFinset = insert r μ.toFinset := by
    rw [Multiset.toFinset_add, Multiset.toFinset_replicate, if_neg hj.ne']
    ext x; simp
  rw [hT, Finset.prod_insert (by simpa using hr)]
  have hcr : (μ + Multiset.replicate j r).count r = j := by
    simp [Multiset.count_eq_zero.mpr hr]
  rw [hcr, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  have hxr : x ≠ r := by
    rintro rfl; exact hr (Multiset.mem_toFinset.mp hx)
  simp [Multiset.count_replicate, Ne.symm hxr]

theorem filter_rep (μ : Multiset ℕ) (j : ℕ) (hr : r ∉ μ) :
    (μ + Multiset.replicate j r).filter (· ≠ r) = μ := by
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr]
  · simp
  · intro a ha; simp [Multiset.eq_of_mem_replicate ha]
  · intro a ha h; exact hr (h ▸ ha)

theorem rep_filter (m : Multiset ℕ) :
    m.filter (· ≠ r) + Multiset.replicate (m.count r) r = m := by
  have := Multiset.filter_add_not (· ≠ r) m
  rw [← Multiset.filter_eq' m r]
  convert this using 2
  ext a; simp


theorem typeCount {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hr2 : 2 ≤ r) (μ : Multiset ℕ) (j : ℕ) (hr : r ∉ μ) (hβ : Fintype.card β = Fintype.card α - r * j)
    (hj : r * j ≤ Fintype.card α) (hs : μ.sum ≤ Fintype.card β) (h2 : ∀ a ∈ μ, 2 ≤ a) :
    ((#({g | g.cycleType = μ + Multiset.replicate j r} : Finset (Perm α)) : ℚ) *
        (((Fintype.card α - r * j).factorial : ℚ) * r ^ j * j.factorial)) =
      (Fintype.card α).factorial * #({g | g.cycleType = μ} : Finset (Perm β)) := by
  obtain ⟨hsum, hprod, hfac⟩ := typeData μ j hr
  have hjr : j * r = r * j := Nat.mul_comm j r
  have hX := Perm.card_of_cycleType_mul_eq (α := α) (μ + Multiset.replicate j r)
  have hY := Perm.card_of_cycleType_mul_eq (α := β) μ
  rw [if_pos ⟨by omega, fun a ha => by
        rcases Multiset.mem_add.mp ha with ha | ha
        · exact h2 a ha
        · rw [Multiset.eq_of_mem_replicate ha]; exact hr2⟩] at hX
  rw [if_pos ⟨hs, h2⟩] at hY
  rw [hsum, hprod, hfac] at hX
  have e : Fintype.card α - (μ.sum + r * j) = Fintype.card β - μ.sum := by omega
  rw [e] at hX
  set W := (Fintype.card β - μ.sum).factorial * μ.prod * ∏ x ∈ μ.toFinset, (μ.count x).factorial
    with hW
  have hWpos : 0 < W := by
    have : 0 < μ.prod := Multiset.prod_pos (fun a ha => by have := h2 a ha; omega)
    positivity
  have hX' : (#({g | g.cycleType = μ + Multiset.replicate j r} : Finset (Perm α)) : ℚ) *
      (W * r ^ j * j.factorial) = (Fintype.card α).factorial := by
    have hXn : #({g | g.cycleType = μ + Multiset.replicate j r} : Finset (Perm α)) *
        (W * r ^ j * j.factorial) = (Fintype.card α).factorial := by
      rw [← hX, hW]; ring
    exact_mod_cast hXn
  have hY' : (#({g | g.cycleType = μ} : Finset (Perm β)) : ℚ) * W
      = (Fintype.card β).factorial := by exact_mod_cast hY
  have hW0 : (W : ℚ) ≠ 0 := by exact_mod_cast hWpos.ne'
  rw [← hβ]
  apply mul_right_cancel₀ hW0
  linear_combination ((Fintype.card β).factorial : ℚ) * hX' - ((Fintype.card α).factorial : ℚ) * hY'

theorem memI {α : Type*} [Fintype α] [DecidableEq α] (P : Multiset ℕ → Prop) [DecidablePred P]
    (m : Multiset ℕ) :
    m ∈ ((univ : Finset (Perm α)).filter (fun g => P g.cycleType)).image Perm.cycleType ↔
      P m ∧ m.sum ≤ Fintype.card α ∧ ∀ a ∈ m, 2 ≤ a := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hP, rfl⟩
    refine ⟨hP, ?_, fun a ha => Perm.two_le_of_mem_cycleType ha⟩
    rw [Perm.sum_cycleType]; exact Finset.card_le_univ _
  · rintro ⟨hP, hm⟩
    obtain ⟨g, hg⟩ := (Perm.exists_with_cycleType_iff α).mpr hm
    exact ⟨g, hg ▸ hP, hg⟩

theorem fib {α : Type*} [Fintype α] [DecidableEq α] (P : Multiset ℕ → Prop) [DecidablePred P]
    (m : Multiset ℕ) (hm : P m) :
    #{a ∈ (univ : Finset (Perm α)).filter (fun g => P g.cycleType) | a.cycleType = m} =
      #({g | g.cycleType = m} : Finset (Perm α)) := by
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro g _
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ hm, h⟩

theorem countLemma {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hr2 : 2 ≤ r) (j : ℕ) (hβ : Fintype.card β = Fintype.card α - r * j) (hj : r * j ≤ Fintype.card α) :
    (#((univ : Finset (Perm α)).filter fun g => g.cycleType.count r = j) : ℚ) *
        (((Fintype.card α - r * j).factorial : ℚ) * r ^ j * j.factorial) =
      (Fintype.card α).factorial *
        #((univ : Finset (Perm β)).filter fun g => r ∉ g.cycleType) := by
  have hjr : j * r = r * j := Nat.mul_comm j r
  rw [Finset.card_eq_sum_card_image Perm.cycleType, Finset.card_eq_sum_card_image Perm.cycleType]
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  have PA : ∀ m, m ∈ ((univ : Finset (Perm α)).filter fun g => g.cycleType.count r = j).image
      Perm.cycleType ↔ m.count r = j ∧ m.sum ≤ Fintype.card α ∧ ∀ a ∈ m, 2 ≤ a :=
    fun m => memI (α := α) (fun m => m.count r = j) m
  have PB : ∀ m, m ∈ ((univ : Finset (Perm β)).filter fun g => r ∉ g.cycleType).image
      Perm.cycleType ↔ r ∉ m ∧ m.sum ≤ Fintype.card β ∧ ∀ a ∈ m, 2 ≤ a :=
    fun m => memI (α := β) (fun m => r ∉ m) m
  apply Finset.sum_nbij' (fun m => m.filter (· ≠ r)) (fun μ => μ + Multiset.replicate j r)
  · intro m hm
    obtain ⟨hc, hs, h2⟩ := (PA m).mp hm
    apply (PB _).mpr
    have e := rep_filter (r := r) m
    rw [hc] at e
    have hsum := congrArg Multiset.sum e
    rw [Multiset.sum_add, Multiset.sum_replicate] at hsum
    refine ⟨by simp, ?_, fun a ha => h2 a (Multiset.mem_of_mem_filter ha)⟩
    simp only [smul_eq_mul] at hsum; omega
  · intro μ hμ
    obtain ⟨hr, hs, h2⟩ := (PB μ).mp hμ
    apply (PA _).mpr
    refine ⟨by simp [Multiset.count_eq_zero.mpr hr], ?_, ?_⟩
    · simp [Multiset.sum_replicate]; omega
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact h2 a ha
      · rw [Multiset.eq_of_mem_replicate ha]; exact hr2
  · intro m hm
    have e := rep_filter (r := r) m
    rw [((PA m).mp hm).1] at e
    exact e
  · intro μ hμ
    exact filter_rep (r := r) μ j ((PB μ).mp hμ).1
  · intro m hm
    obtain ⟨hc, hs, h2⟩ := (PA m).mp hm
    have e := rep_filter (r := r) m
    rw [hc] at e
    have hr : r ∉ m.filter (· ≠ r) := by simp
    have hsum := congrArg Multiset.sum e
    rw [Multiset.sum_add, Multiset.sum_replicate] at hsum
    simp only [smul_eq_mul] at hsum
    rw [fib (α := α) (fun m => m.count r = j) m hc, fib (α := β) (fun m => r ∉ m) _ hr]
    conv_lhs => rw [← e]
    exact typeCount hr2 _ j hr hβ hj (by omega) (fun a ha => h2 a (Multiset.mem_of_mem_filter ha))
theorem alt (hr2 : 2 ≤ r) (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ range (N + 1), (-1 : ℚ) ^ (N - j) / (r ^ (N - j) * ((N - j).factorial : ℚ)) *
      (1 / (r ^ j * (j.factorial : ℚ))) = 0 := by
  have h0 : ((1 : ℚ) + (-1)) ^ N = 0 := by simp; omega
  rw [add_pow] at h0
  have hc : ∀ j ∈ range (N + 1), (-1 : ℚ) ^ (N - j) / (r ^ (N - j) * ((N - j).factorial : ℚ)) *
      (1 / (r ^ j * (j.factorial : ℚ))) =
      (1 / (r ^ N * (N.factorial : ℚ))) * ((1 : ℚ) ^ j * (-1) ^ (N - j) * (N.choose j : ℚ)) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.cast_choose ℚ hjN]
    have hp : (r : ℚ) ^ N = r ^ (N - j) * r ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjN]
    rw [hp]
    have h1 : ((N - j).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (j.factorial : ℚ) ≠ 0 := by positivity
    have h3 : (N.factorial : ℚ) ≠ 0 := by positivity
    have h4 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, h0, mul_zero]

theorem conv (hr2 : 2 ≤ r) (K : ℕ) :
    ∑ j ∈ range (K + 1), t r (K - j) * (1 / (r ^ j * (j.factorial : ℚ))) = 1 := by
  induction K with
  | zero => simp [t]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hs : ∀ j ∈ range (K + 1), t r (K + 1 - j) * (1 / (r ^ j * (j.factorial : ℚ))) =
        t r (K - j) * (1 / (r ^ j * (j.factorial : ℚ))) +
        (-1 : ℚ) ^ (K + 1 - j) / (r ^ (K + 1 - j) * ((K + 1 - j).factorial : ℚ)) *
          (1 / (r ^ j * (j.factorial : ℚ))) := by
      intro j hj
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e : K + 1 - j = (K - j) + 1 := by omega
      rw [e, t, Finset.sum_range_succ, ← t]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, ih]
    have ha := alt hr2 (K + 1) (by omega)
    rw [Finset.sum_range_succ] at ha
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      one_mul] at ha
    simp only [Nat.sub_self, t, zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, one_mul]
    linarith

theorem count_le (hr2 : 2 ≤ r) {n : ℕ} (g : Perm (Fin n)) : g.cycleType.count r ≤ n / r := by
  have h1 : Multiset.replicate (g.cycleType.count r) r ≤ g.cycleType :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp h1
  have h2 : g.cycleType.sum ≤ n := by
    rw [Perm.sum_cycleType]; simpa using Finset.card_le_univ g.support
  have h3 := congrArg Multiset.sum hu
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h3
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- permutations of `Fin m` with no r-cycle -/
def G (r m : ℕ) : ℕ := #((univ : Finset (Perm (Fin m))).filter fun g => r ∉ g.cycleType)

theorem ident (hr2 : 2 ≤ r) (n : ℕ) :
    ∑ j ∈ range (n / r + 1), (G r (n - r * j) : ℚ) / ((n - r * j).factorial : ℚ) *
      (1 / (r ^ j * (j.factorial : ℚ))) = 1 := by
  have hf := Finset.card_eq_sum_card_fiberwise (f := fun g : Perm (Fin n) => g.cycleType.count r)
    (s := univ) (t := range (n / r + 1)) (fun g _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (count_le hr2 g)))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hf
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have key : ∀ j ∈ range (n / r + 1),
      (#((univ : Finset (Perm (Fin n))).filter fun g => g.cycleType.count r = j) : ℚ) =
      n.factorial * ((G r (n - r * j) : ℚ) / ((n - r * j).factorial : ℚ) *
        (1 / (r ^ j * (j.factorial : ℚ)))) := by
    intro j hj
    have hjr : r * j ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hc := countLemma hr2 (α := Fin n) (β := Fin (n - r * j)) j (by simp) (by simpa using hjr)
    simp only [Fintype.card_fin] at hc
    have h1 : ((n - r * j).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (j.factorial : ℚ) ≠ 0 := by positivity
    have h4 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [G]
    field_simp
    linear_combination hc
  have hq : (n.factorial : ℚ) = ∑ j ∈ range (n / r + 1),
      (#((univ : Finset (Perm (Fin n))).filter fun g => g.cycleType.count r = j) : ℚ) := by
    exact_mod_cast hf
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at hq
  apply mul_left_cancel₀ hn
  linarith

theorem g_eq (hr2 : 2 ≤ r) (n : ℕ) : (G r n : ℚ) / (n.factorial : ℚ) = t r (n / r) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hI := ident hr2 n
    have hC := conv hr2 (n / r)
    rw [Finset.sum_range_succ'] at hI hC
    have hs : ∀ j ∈ range (n / r), (G r (n - r * (j + 1)) : ℚ) / ((n - r * (j + 1)).factorial : ℚ) *
        (1 / (r ^ (j + 1) * ((j + 1).factorial : ℚ))) =
        t r (n / r - (j + 1)) * (1 / (r ^ (j + 1) * ((j + 1).factorial : ℚ))) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h1 : r * (j + 1) ≤ n := by
        rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
      have h0 : 0 < r * (j + 1) := Nat.mul_pos (by omega) (by omega)
      have hlt : n - r * (j + 1) < n := by omega
      rw [ih _ hlt]
      congr 2
      exact Nat.sub_mul_div _ _ _
    rw [Finset.sum_congr rfl hs] at hI
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one] at hI hC
    linarith



theorem mem_parts {n m : ℕ} (σ : Perm (Fin n)) (hm : 2 ≤ m) :
    m ∈ σ.partition.parts ↔ m ∈ σ.cycleType := by
  rw [Perm.parts_partition, Multiset.mem_add]
  constructor
  · rintro (h | h)
    · exact h
    · rw [Multiset.eq_of_mem_replicate h] at hm; omega
  · exact Or.inl

theorem A_big (n : ℕ) (hn : 3 ≤ n) : (A n : ℚ) = n.factorial * (1 - t ((n + 1) / 2) (n / ((n + 1) / 2))) := by
  have hm : 2 ≤ (n + 1) / 2 := by omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Perm (Fin n)))) (fun σ => (n + 1) / 2 ∈ σ.cycleType)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsplit
  have hG := g_eq hm n
  have hn' : (n.factorial : ℚ) ≠ 0 := by positivity
  have hA : A n = #((univ : Finset (Perm (Fin n))).filter fun σ => (n + 1) / 2 ∈ σ.cycleType) := by
    unfold A
    congr 1
    apply Finset.filter_congr
    intro σ _
    exact mem_parts σ hm
  have hsq : (A n : ℚ) + G ((n + 1) / 2) n = n.factorial := by
    rw [hA]; unfold G; exact_mod_cast hsplit
  rw [div_eq_iff hn'] at hG
  linear_combination hsq - hG

theorem A_eq (n : ℕ) : (A n : ℚ) = a n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> simp [a] <;> decide
  rw [A_big n h]
  obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have e1 : (2 * (i + 2) + 1) / 2 = i + 2 := by omega
    have e2 : 2 * (i + 2) / (i + 2) = 2 := by
      rw [Nat.mul_div_cancel _ (by omega)]
    have e3 : 2 * (i + 2) % 2 = 0 := by omega
    have e4 : 2 * (i + 2) / 2 = i + 2 := by omega
    rw [e1, e2, a, if_neg (by omega), e4]
    simp only [t, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [Nat.cast_choose ℚ (by omega : i + 2 ≤ 2 * (i + 2))]
    have e5 : 2 * (i + 2) - (i + 2) = i + 2 := by omega
    have e6 : i + 2 - 1 = i + 1 := by omega
    rw [e5, e6]
    have f1 : ((i + 2).factorial : ℚ) = (i + 2) * (i + 1) * (i.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have f2 : ((i + 1).factorial : ℚ) = (i + 1) * (i.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hi : (i.factorial : ℚ) ≠ 0 := by positivity
    have hF : ((2 * (i + 2)).factorial : ℚ) ≠ 0 := by positivity
    rw [f1, f2]
    push_cast
    field_simp
    ring
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : (2 * (i + 1) + 1 + 1) / 2 = i + 2 := by omega
    have e2 : (2 * (i + 1) + 1) / (i + 2) = 1 := by
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have e4 : (2 * (i + 1) + 1) / 2 = i + 1 := by omega
    rw [e1, e2, a, if_pos (by omega), e4]
    simp only [t, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [Nat.cast_choose ℚ (by omega : i + 1 + 1 ≤ 2 * (i + 1) + 1)]
    have e5 : 2 * (i + 1) + 1 - (i + 1 + 1) = i + 1 := by omega
    rw [e5]
    have f1 : ((i + 1 + 1).factorial : ℚ) = (i + 2) * ((i + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ (i + 1)]; push_cast; ring
    have hi : ((i + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [f1]
    push_cast
    field_simp
    ring

theorem edition_thm :
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) + 1) * a n + (-3 * (n : ℚ) + 1) * a (n - 1) -
        ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 2 * (n : ℚ) - 1) * a (n - 2) +
        ((n : ℚ) - 2) * ((n : ℚ) - 3) ^ 2 * a (n - 3) = 0) ∧
    (∀ n : ℕ, (A n : ℚ) = a n) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) + 1) * A n + (-3 * (n : ℚ) + 1) * A (n - 1) -
        ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 2 * (n : ℚ) - 1) * A (n - 2) +
        ((n : ℚ) - 2) * ((n : ℚ) - 3) ^ 2 * A (n - 3) = 0) ∧
    ((3 + 1 : ℚ) * A 3 + (-3 * 3 + 1) * A 2 - (3 - 2) * (3 ^ 2 - 2 * 3 - 1) * A 1 +
        (3 - 2) * (3 - 3) ^ 2 * A 0 ≠ 0) := by
  refine ⟨parentRec, A_eq, fun n hn => ?_, ?_⟩
  · rw [A_eq, A_eq, A_eq, A_eq]; exact parentRec n hn
  · rw [A_eq, A_eq, A_eq, A_eq]
    norm_num [a, Nat.choose]

end OMA.P_oeis_a229244_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a229244_c2.main :=
  OMA.P_oeis_a229244_c2.edition_thm
