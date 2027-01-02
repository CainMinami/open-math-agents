import OMAStatements.S_arxiv_2103_06903_c2
import Mathlib

namespace PreCan

open Polynomial OMA.S_arxiv_2103_06903_c2

variable {n : ℕ}

abbrev W (n : ℕ) := Fin (n + 1) → ℤ

/-- a transposition of `λ + ρ` changes the sign -/
lemma H_swap (l l' : W n) (a b : Fin (n + 1)) (hab : a ≠ b)
    (h : ∀ i, (l' + rho n) i = (l + rho n) (Equiv.swap a b i)) : H l' = - H l := by
  unfold H
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b)) _ _ ?_
  intro s
  rw [← Finsupp.single_neg]
  congr 1
  · funext i
    rw [h]; rfl
  · simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]

lemma H_zero (l : W n) (a b : Fin (n + 1)) (hab : (b : ℕ) = a + 1) (h : l b = l a + 1) :
    H l = 0 := by
  have hne : a ≠ b := by intro e; rw [e] at hab; omega
  have h1 : H l = - H l := by
    refine H_swap l l a b hne fun i => ?_
    rcases eq_or_ne i a with rfl | hia
    · rw [Equiv.swap_apply_left]; simp only [Pi.add_apply, rho]; push_cast [hab]; omega
    rcases eq_or_ne i b with rfl | hib
    · rw [Equiv.swap_apply_right]; simp only [Pi.add_apply, rho]; push_cast [hab]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  ext m k
  have h2 := congrArg (fun f : Alg n => (f m).coeff k) h1
  simp only [Finsupp.coe_neg, Pi.neg_apply, coeff_neg] at h2
  simp only [Finsupp.coe_zero, Pi.zero_apply, coeff_zero]
  omega

lemma root_apply (a b i : Fin (n + 1)) :
    root (a, b) i = (if (i : ℕ) = a then 1 else 0) - (if (i : ℕ) = b then 1 else 0) := by
  simp only [root, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]

lemma H_refl (l l' : W n) (a b : Fin (n + 1)) (hab : (b : ℕ) = a + 1) (h : l b = l a + 2)
    (hl' : l' = l + root (a, b)) : H l = - H l' := by
  have hne : a ≠ b := by intro e; rw [e] at hab; omega
  refine H_swap l' l a b hne fun i => ?_
  subst hl'
  rcases eq_or_ne i a with rfl | hia
  · rw [Equiv.swap_apply_left]
    simp only [Pi.add_apply, rho, root_apply, hab]
    push_cast; simp; omega
  rcases eq_or_ne i b with rfl | hib
  · rw [Equiv.swap_apply_right]
    simp only [Pi.add_apply, rho, root_apply, hab]
    push_cast; simp; omega
  · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
    simp [Pi.add_apply, root_apply, Fin.val_ne_of_ne hia, Fin.val_ne_of_ne hib]

/-- the subset sum over a set of roots -/
noncomputable def MS (A : Finset (Fin (n + 1) × Fin (n + 1))) (l : W n) : Alg n :=
  ∑ I ∈ A.powerset, (-X : ℤ[X]) ^ I.card • H (l - ∑ r ∈ I, root r)

lemma MS_empty (l : W n) : MS ∅ l = H l := by simp [MS]

lemma MS_insert (A : Finset (Fin (n + 1) × Fin (n + 1))) (r) (hr : r ∉ A) (l : W n) :
    MS (insert r A) l = MS A l - (X : ℤ[X]) • MS A (l - root r) := by
  unfold MS
  rw [Finset.sum_powerset_insert hr, sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  have hrI : r ∉ I := fun h => hr (Finset.mem_powerset.1 hI h)
  rw [Finset.card_insert_of_notMem hrI, Finset.sum_insert hrI, smul_smul, ← neg_smul, pow_succ,
    sub_sub]
  congr 1
  ring

lemma N_eq (i : ℕ) (l : W n) : N i l = MS (rootsGE n i) l := rfl

lemma roots_top : rootsGE n (n + 1) = ∅ := by
  ext ⟨a, b⟩
  simp only [rootsGE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have := b.2; omega

variable (i0 i1 iy iz iw : Fin (n + 1))

lemma roots_n (hn : 1 ≤ n) (h0 : (i0 : ℕ) = 0) (hw : (iw : ℕ) = n) :
    rootsGE n n = insert (i0, iw) ∅ := by
  ext ⟨a, b⟩
  simp only [rootsGE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.notMem_empty, or_false, Prod.mk.injEq, Fin.ext_iff, Fin.lt_def]
  have := b.2; omega

lemma roots_n1 (hn : 2 ≤ n) (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1) (hz : (iz : ℕ) = n - 1)
    (hw : (iw : ℕ) = n) :
    rootsGE n (n - 1) = insert (i1, iw) (insert (i0, iz) (insert (i0, iw) ∅)) := by
  ext ⟨a, b⟩
  simp only [rootsGE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.notMem_empty, or_false, Prod.mk.injEq, Fin.ext_iff, Fin.lt_def]
  have := b.2; omega

lemma N_top (l : W n) : N (n + 1) l = H l := by rw [N_eq, roots_top, MS_empty]

lemma N_n (hn : 1 ≤ n) (h0 : (i0 : ℕ) = 0) (hw : (iw : ℕ) = n) (l : W n) :
    N n l = H l - (X : ℤ[X]) • H (l - root (i0, iw)) := by
  rw [N_eq, roots_n i0 iw hn h0 hw, MS_insert _ _ (by simp), MS_empty, MS_empty]

lemma N_n1 (hn : 2 ≤ n) (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1) (hz : (iz : ℕ) = n - 1)
    (hw : (iw : ℕ) = n) (l : W n) :
    N (n - 1) l = (N n l - (X : ℤ[X]) • N n (l - root (i0, iz))) -
      (X : ℤ[X]) • (N n (l - root (i1, iw)) - (X : ℤ[X]) • N n (l - root (i1, iw) - root (i0, iz))) := by
  have e1 : i0 ≠ i1 := by rw [Ne, Fin.ext_iff]; omega
  have e2 : iz ≠ iw := by rw [Ne, Fin.ext_iff]; omega
  rw [N_eq, roots_n1 i0 i1 iz iw hn h0 h1 hz hw, MS_insert _ _ (by simp [e1.symm]),
    MS_insert (insert (i0, iw) ∅) (i0, iz) (by simp [e2]) l,
    MS_insert (insert (i0, iw) ∅) (i0, iz) (by simp [e2]) (l - root (i1, iw))]
  simp only [N_eq, roots_n i0 iw (by omega) h0 hw]

lemma cone_smul {i : ℕ} {y : Alg n} (hy : y ∈ positiveCone n i) :
    (X : ℤ[X]) • y ∈ positiveCone n i := by
  induction hy using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨k, m, hm, rfl⟩ := hy
    exact AddSubmonoid.subset_closure ⟨k + 1, m, hm, by rw [smul_smul, pow_succ']⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy

lemma cone_self {i : ℕ} {l : W n} (hl : Antitone l) : N i l ∈ positiveCone n i :=
  AddSubmonoid.subset_closure ⟨0, l, hl, by simp⟩

lemma anti_iff (l : W n) :
    Antitone l ↔ ∀ a b : Fin (n + 1), (b : ℕ) = a + 1 → l b ≤ l a := by
  constructor
  · intro h a b hab; exact h (by rw [Fin.le_def]; omega)
  · intro h
    rw [Fin.antitone_iff_succ_le]
    intro i; exact h _ _ (by simp)

/-- first step: from the canonical basis to `N^n` -/
lemma step_top (hn : 2 ≤ n) (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1) (hz : (iz : ℕ) = n - 1)
    (hw : (iw : ℕ) = n) : ∀ (t : ℕ) (l : W n), Antitone l →
    l i0 - l i1 = t → N (n + 1) l ∈ positiveCone n n := by
  have hE := fun l => N_n i0 iw (by omega) h0 hw l
  intro t
  induction t with
  | zero =>
    intro l hl ht
    rw [N_top]
    have hz' : H (l - root (i0, iw)) = 0 := by
      refine H_zero _ i0 i1 (by omega) ?_
      simp only [Pi.sub_apply, root_apply]
      split_ifs <;> (push_cast at ht; omega)
    have := hE l
    rw [hz', smul_zero, sub_zero] at this
    rw [← this]; exact cone_self hl
  | succ t ih =>
    intro l hl ht
    rw [N_top]
    have e : H l = N n l + (X : ℤ[X]) • H (l - root (i0, iw)) := by
      rw [hE l]; abel
    rw [e]
    refine add_mem (cone_self hl) (cone_smul ?_)
    by_cases hlast : l iz = l iw
    · have hz' : H (l - root (i0, iw)) = 0 := by
        refine H_zero _ iz iw (by omega) ?_
        simp only [Pi.sub_apply, root_apply]
        split_ifs <;> omega
      rw [hz']; exact zero_mem _
    · rw [← N_top]
      refine ih _ ?_ ?_
      · rw [anti_iff]
        intro a b hab
        have q := (anti_iff l).1 hl a b hab
        have q0 : (a : ℕ) = 0 → l b < l a := by
          intro h
          have ha : a = i0 := Fin.ext (by omega)
          have hb : b = i1 := Fin.ext (by omega)
          subst ha; subst hb; push_cast at ht; omega
        have q1 : (b : ℕ) = n → l b < l a := by
          intro h
          have ha : a = iz := Fin.ext (by omega)
          have hb : b = iw := Fin.ext (by omega)
          subst ha; subst hb; omega
        simp only [Pi.sub_apply, root_apply]
        split_ifs <;> omega
      · simp only [Pi.sub_apply, root_apply]
        push_cast at ht
        split_ifs <;> omega

section second

variable (i2 : Fin (n + 1)) (h2 : (i2 : ℕ) = 2) (hn : 4 ≤ n) (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1) (hy : (iy : ℕ) = n - 2)
  (hz : (iz : ℕ) = n - 1) (hw : (iw : ℕ) = n)

include hn h0 hw in
/-- `N^n` vanishes on an inner wall -/
lemma F_zero (l : W n) (a b : Fin (n + 1)) (hab : (b : ℕ) = a + 1) (ha : 1 ≤ (a : ℕ))
    (hb : (b : ℕ) < n) (h : l b = l a + 1) : N n l = 0 := by
  rw [N_n i0 iw (by omega) h0 hw, H_zero l a b hab h, H_zero _ a b hab, smul_zero, sub_zero]
  simp only [Pi.sub_apply, root_apply]
  split_ifs <;> omega

include hn h0 hz hw in
/-- `N^n` on the last wall -/
lemma F_last (l : W n) (h : l iw = l iz + 1) :
    N n l = (X : ℤ[X]) • N n (l - root (i0, iz)) := by
  rw [N_n i0 iw (by omega) h0 hw, N_n i0 iw (by omega) h0 hw, H_zero l iz iw (by omega) h,
    H_zero (l - root (i0, iz) - root (i0, iw)) iz iw (by omega),
    H_refl (l - root (i0, iw)) (l - root (i0, iz)) iz iw (by omega)]
  · simp
  · simp only [Pi.sub_apply, root_apply]
    split_ifs <;> omega
  · funext j
    simp only [Pi.sub_apply, Pi.add_apply, root_apply]
    ring
  · simp only [Pi.sub_apply, root_apply]
    split_ifs <;> omega

include hn h0 h1 hw in
/-- `N^n` on the first wall -/
lemma F_first (l : W n) (h : l i1 = l i0 + 1) :
    N n l = (X : ℤ[X]) • N n (l - root (i1, iw)) := by
  rw [N_n i0 iw (by omega) h0 hw, N_n i0 iw (by omega) h0 hw, H_zero l i0 i1 (by omega) h,
    H_zero (l - root (i1, iw) - root (i0, iw)) i0 i1 (by omega),
    H_refl (l - root (i0, iw)) (l - root (i1, iw)) i0 i1 (by omega)]
  · simp
  · simp only [Pi.sub_apply, root_apply]
    split_ifs <;> omega
  · funext j
    simp only [Pi.sub_apply, Pi.add_apply, root_apply]
    ring
  · simp only [Pi.sub_apply, root_apply]
    split_ifs <;> omega

/-- the half-way element -/
noncomputable def G (l : W n) : Alg n := N n l - (X : ℤ[X]) • N n (l - root (i0, iz))

include h2 hn h0 h1 hz hw in
lemma G_mem : ∀ (t : ℕ) (l : W n), Antitone l → l i1 - l i2 = t →
    G i0 iz l ∈ positiveCone n (n - 1) := by
  have hrec : ∀ l, G i0 iz l = N (n - 1) l + (X : ℤ[X]) • G i0 iz (l - root (i1, iw)) := by
    intro l
    rw [N_n1 i0 i1 iz iw (by omega) h0 h1 hz hw, G, G]
    abel
  have hzero : ∀ l : W n, l i2 = l i1 + 1 → G i0 iz l = 0 := by
    intro l h
    rw [G, F_zero i0 iw hn h0 hw l i1 i2 (by omega) (by omega) (by omega) h,
      F_zero i0 iw hn h0 hw _ i1 i2 (by omega) (by omega) (by omega),
      smul_zero, sub_zero]
    simp only [Pi.sub_apply, root_apply]
    split_ifs <;> omega
  have hzero' : ∀ l : W n, l iw = l iz + 1 → G i0 iz l = 0 := by
    intro l h
    rw [G, F_last i0 iz iw hn h0 hz hw l h, sub_self]
  intro t
  induction t with
  | zero =>
    intro l hl ht
    rw [hrec l, hzero (l - root (i1, iw)), smul_zero, add_zero]
    · exact cone_self hl
    · simp only [Pi.sub_apply, root_apply]
      push_cast at ht
      split_ifs <;> omega
  | succ t ih =>
    intro l hl ht
    push_cast at ht
    rw [hrec l]
    refine add_mem (cone_self hl) (cone_smul ?_)
    by_cases hlast : l iz = l iw
    · rw [hzero' (l - root (i1, iw))]
      · exact zero_mem _
      · simp only [Pi.sub_apply, root_apply]
        split_ifs <;> omega
    · refine ih _ ?_ ?_
      · rw [anti_iff]
        intro a b hab
        have q := (anti_iff l).1 hl a b hab
        have q0 : (a : ℕ) = 1 → l b < l a := by
          intro h
          have ha : a = i1 := Fin.ext (by omega)
          have hb : b = i2 := Fin.ext (by omega)
          subst ha; subst hb; omega
        have q1 : (b : ℕ) = n → l b < l a := by
          intro h
          have ha : a = iz := Fin.ext (by omega)
          have hb : b = iw := Fin.ext (by omega)
          subst ha; subst hb; omega
        simp only [Pi.sub_apply, root_apply]
        split_ifs <;> omega
      · simp only [Pi.sub_apply, root_apply]
        split_ifs <;> omega

include h2 hn h0 h1 hy hz hw in
lemma F_mem : ∀ (t : ℕ) (l : W n), Antitone l → l iy - l iz = t →
    N n l ∈ positiveCone n (n - 1) := by
  have hrec : ∀ l, N n l = G i0 iz l + (X : ℤ[X]) • N n (l - root (i0, iz)) := by
    intro l; rw [G]; abel
  have hG : ∀ l : W n, Antitone l → G i0 iz l ∈ positiveCone n (n - 1) := by
    intro l hl
    have q := (anti_iff l).1 hl i1 i2 (by omega)
    exact G_mem i0 i1 iz iw i2 h2 hn h0 h1 hz hw (l i1 - l i2).toNat l hl (by omega)
  have hzero : ∀ l : W n, l iz = l iy + 1 → N n l = 0 := fun l h =>
    F_zero i0 iw hn h0 hw l iy iz (by omega) (by omega) (by omega) h
  intro t
  induction t with
  | zero =>
    intro l hl ht
    rw [hrec l, hzero (l - root (i0, iz)), smul_zero, add_zero]
    · exact hG l hl
    · simp only [Pi.sub_apply, root_apply]
      push_cast at ht
      split_ifs <;> omega
  | succ t ih =>
    intro l hl ht
    push_cast at ht
    rw [hrec l]
    refine add_mem (hG l hl) (cone_smul ?_)
    have qq : ∀ a b : Fin (n + 1), (b : ℕ) = a + 1 → (a : ℕ) = n - 2 → l b < l a := by
      intro a b hab h
      have ha : a = iy := Fin.ext (by omega)
      have hb : b = iz := Fin.ext (by omega)
      subst ha; subst hb; omega
    by_cases hfirst : l i0 = l i1
    · rw [F_first i0 i1 iw hn h0 h1 hw (l - root (i0, iz))]
      · refine cone_smul ?_
        by_cases h12 : l i1 = l i2
        · rw [F_zero i0 iw hn h0 hw _ i1 i2 (by omega) (by omega) (by omega)]
          · exact zero_mem _
          · simp only [Pi.sub_apply, root_apply]
            split_ifs <;> omega
        · refine ih _ ?_ ?_
          · rw [anti_iff]
            intro a b hab
            have q := (anti_iff l).1 hl a b hab
            have q0 := qq a b hab
            have q1 : (a : ℕ) = 1 → l b < l a := by
              intro h
              have ha : a = i1 := Fin.ext (by omega)
              have hb : b = i2 := Fin.ext (by omega)
              subst ha; subst hb; omega
            simp only [Pi.sub_apply, root_apply]
            split_ifs <;> omega
          · simp only [Pi.sub_apply, root_apply]
            split_ifs <;> omega
      · simp only [Pi.sub_apply, root_apply]
        split_ifs <;> omega
    · refine ih _ ?_ ?_
      · rw [anti_iff]
        intro a b hab
        have q := (anti_iff l).1 hl a b hab
        have q0 := qq a b hab
        have q1 : (a : ℕ) = 0 → l b < l a := by
          intro h
          have ha : a = i0 := Fin.ext (by omega)
          have hb : b = i1 := Fin.ext (by omega)
          subst ha; subst hb; omega
        simp only [Pi.sub_apply, root_apply]
        split_ifs <;> omega
      · simp only [Pi.sub_apply, root_apply]
        split_ifs <;> omega

end second

end PreCan

open PreCan OMA.S_arxiv_2103_06903_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06903_c2.main := by
  rintro n i (⟨hn, hi⟩ | ⟨hn, hi⟩) l hl
  · rw [hi]
    have q := (anti_iff l).1 hl ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    exact step_top ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, by omega⟩ hn rfl rfl rfl rfl
      (l ⟨0, by omega⟩ - l ⟨1, by omega⟩).toNat l hl (by omega)
  · rw [hi]
    have q := (anti_iff l).1 hl ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (by simp; omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact F_mem ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, by omega⟩
      ⟨2, by omega⟩ rfl hn rfl rfl rfl rfl rfl (l ⟨n - 2, by omega⟩ - l ⟨n - 1, by omega⟩).toNat l hl (by omega)
