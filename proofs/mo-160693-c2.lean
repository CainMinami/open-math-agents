import OMAStatements.S_mo_160693_c2

open Polynomial OMA.S_mo_160693_c2

namespace BinaryRoots

variable {d : ℕ}

private noncomputable def shift (hd : Odd d) (p : Sample d) : Sample d :=
  have lt : (1 : (ZMod 2)[X]).natDegree < p.val.natDegree := by
    rw [natDegree_one, p.property.2]
    exact hd.pos
  ⟨p.val + 1, p.property.1.add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans p.property.2⟩

private lemma deriv (hd : Odd d) (p : Sample d) : derivative p.val ≠ 0 := by
  intro h
  have hz := congrArg (fun f : (ZMod 2)[X] => f.coeff (d - 1)) h
  have hc : (d : ZMod 2) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff]
    have := Nat.odd_iff.mp hd
    omega
  have hlead : p.val.coeff d = 1 := by
    have hl : p.val.coeff p.val.natDegree = 1 := p.property.1
    simpa only [p.property.2] using hl
  change (derivative p.val).coeff (d - 1) = (0 : (ZMod 2)[X]).coeff (d - 1) at hz
  rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hd.pos,
    hlead, one_mul, coeff_zero] at hz
  exact hc hz

-- 每个根的多余重数由导数承担，两个多项式没有公共根。
private lemma paired {K : Type} [Field K] [DecidableEq K] (f g : K[X])
    (hg : g = f + 1) (hf : f.Splits) (hs : g.Splits)
    (hdf : f.derivative ≠ 0) (df : f.natDegree = d) (dg : g.natDegree = d)
    (hd : 0 < d) :
    d < f.roots.toFinset.card + g.roots.toFinset.card := by
  have eq : g.derivative = f.derivative := by rw [hg, derivative_add, derivative_one, add_zero]
  have sub : f.roots + g.roots ≤ f.roots.dedup + g.roots.dedup + f.derivative.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    simp only [Multiset.count_add, Multiset.count_dedup]
    by_cases ha : a ∈ f.roots
    · have hb : a ∉ g.roots := by
        intro hb
        have z := (mem_roots (show g ≠ 0 by intro e; simp [e] at dg; omega)).mp hb
        have y := (mem_roots (show f ≠ 0 by intro e; simp [e] at df; omega)).mp ha
        simp [IsRoot, hg, show f.eval a = 0 from y] at z
      rw [if_pos ha, if_neg hb, Multiset.count_eq_zero_of_notMem hb, count_roots, count_roots]
      have := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f a hdf
      omega
    · rw [if_neg ha, Multiset.count_eq_zero_of_notMem ha]
      by_cases hb : a ∈ g.roots
      · rw [if_pos hb, ← eq, count_roots, count_roots]
        have := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero g a
          (eq ▸ hdf)
        omega
      · simp [hb]
  have h := Multiset.card_le_card sub
  simp only [Multiset.card_add, ← hf.natDegree_eq_card_roots,
    ← hs.natDegree_eq_card_roots, df, dg] at h
  rw [Multiset.card_toFinset, Multiset.card_toFinset]
  have h' := (card_roots' f.derivative).trans (natDegree_derivative_le f)
  omega

private lemma count {A : Type} [Finite A] (T : A → A) (ht : Function.Injective T)
    (P : A → Prop) (h : ∀ a, ¬ P a → P (T a)) :
    Nat.card A ≤ 2 * Nat.card {a // P a} := by
  classical
  let F : A → Bool × {a // P a} := fun a =>
    if hp : P a then (true, ⟨a, hp⟩) else (false, ⟨T a, h a hp⟩)
  have inj : Function.Injective F := by
    intro a b e
    unfold F at e
    split_ifs at e <;> simp at e
    · exact e
    · exact ht e
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective F inj

end BinaryRoots

open BinaryRoots

theorem OMA.solution : type_of% @OMA.S_mo_160693_c2.main := by
  classical
  intro d hd B
  let e : Sample d ≃ (Fin d → ZMod 2) :=
    (monicEquivDegreeLT d).trans (degreeLTEquiv (ZMod 2) d).toEquiv
  let _ : Fintype (Sample d) := Fintype.ofEquiv _ e.symm
  have size : Nat.card (Sample d) = 2 ^ d := by
    rw [Nat.card_congr e, Nat.card_fun]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  -- 加入一个高次可分因子，保证域的大小超过所给下界。
  let n := 2 * (B * d) + 1
  let w (k : ℕ) : (ZMod 2)[X] := X ^ k - C 1
  have sep (k : ℕ) (hk : Odd k) : (w k).Separable := by
    apply separable_X_pow_sub_C' 2 k 1 _ one_ne_zero
    have := Nat.odd_iff.mp hk
    omega
  have hn : Odd n := ⟨_, rfl⟩
  let F := w n * ∏ p : Sample d, p.val
  have nz : F ≠ 0 := mul_ne_zero (monic_X_pow_sub_C 1 hn.pos.ne').ne_zero
    (Finset.prod_ne_zero_iff.mpr fun p _ => p.property.1.ne_zero)
  let K := F.SplittingField
  let i := algebraMap (ZMod 2) K
  have split (f : (ZMod 2)[X]) (hf : f ∣ F) : (f.map i).Splits :=
    (IsSplittingField.splits K F).of_dvd (map_ne_zero nz) (Polynomial.map_dvd i hf)
  have allSplit (p : Sample d) : (p.val.map i).Splits :=
    split _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
      (fun q : Sample d => q.val) (Finset.mem_univ p)) _)
  have full (k : ℕ) (hk : Odd k) (h : w k ∣ F) :
      ((w k).map i).roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (sep k hk).map),
      ← (split _ h).natDegree_eq_card_roots, natDegree_map]
    exact natDegree_X_pow_sub_C
  let _ : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  let m := Module.finrank (ZMod 2) K
  have card : Nat.card K = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
    simp [Nat.card_eq_fintype_card, ZMod.card, m]
  refine ⟨m, K, inferInstance, inferInstance, Module.finrank_pos, card, ?_, ?_, ?_⟩
  · rw [← card, Nat.card_eq_fintype_card]
    have big : B * d < n := by unfold n; omega
    exact big.trans_le ((full n hn (dvd_mul_right _ _)) ▸
      (Finset.card_le_univ ((w n).map i).roots.toFinset) : n ≤ Fintype.card K)
  · let p : Sample d := ⟨w d, monic_X_pow_sub_C 1 hd.pos.ne', natDegree_X_pow_sub_C⟩
    constructor
    · exact ⟨p, full d hd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
        (fun q : Sample d => q.val) (Finset.mem_univ p)) _)⟩
    · rintro _ ⟨q, rfl⟩
      unfold numRoots
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        (by rw [natDegree_map, q.property.2]))
  · have inj : Function.Injective (shift hd) := by
      intro a b h
      exact Subtype.ext (add_right_cancel (show a.val + 1 = b.val + 1 from
        congrArg Subtype.val h))
    refine size.symm.le.trans (BinaryRoots.count (shift hd) inj
      (fun p => d < 2 * numRoots K p) ?_)
    intro p hp
    have deg (q : Sample d) : (q.val.map i).natDegree = d :=
      (natDegree_map i).trans q.property.2
    have h := paired (p.val.map i) ((shift hd p).val.map i)
      (by simp [shift]) (allSplit p) (allSplit _) (by
        rw [derivative_map]
        exact map_ne_zero (deriv hd p)) (deg p) (deg _) hd.pos
    change d < numRoots K p + numRoots K (shift hd p) at h
    omega
