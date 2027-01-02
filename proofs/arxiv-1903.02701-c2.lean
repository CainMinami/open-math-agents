import OMAStatements.S_arxiv_1903_02701_c2
import Mathlib

open OMA.S_arxiv_1903_02701_c2

namespace OMA.P_arxiv_1903_02701_c2

private lemma card_div_lt (r m q : ℕ) (hm : 1 ≤ m) (hq : q ≤ r) :
    (Finset.univ.filter (fun a : Fin (r * m) => a.val / m < q)).card = q * m := by
  have hm0 : 0 < m := by omega
  have hsub : (Finset.univ.filter (fun a : Fin (r * m) => a.val / m < q)) =
      (Finset.univ.filter (fun a : Fin (r * m) => a.val < q * m)) := by
    ext a
    simp [Nat.div_lt_iff_lt_mul hm0]
  rw [hsub]
  have hqm : q * m ≤ r * m := Nat.mul_le_mul_right m hq
  let f : Fin (q * m) → Fin (r * m) := fun x => ⟨x.val, lt_of_lt_of_le x.isLt hqm⟩
  have hcard : (Finset.univ.filter (fun a : Fin (r * m) => a.val < q * m)) =
      Finset.univ.image f := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro ha
      exact ⟨⟨a.val, ha⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.isLt
  have hinj : Function.Injective f := fun x y h => Fin.ext (congrArg (fun z : Fin (r * m) => z.val) h)
  rw [hcard, Finset.card_image_of_injective Finset.univ hinj]
  simp

private lemma card_lt_div (r m p : ℕ) (hm : 1 ≤ m) (hp : p < r) :
    (Finset.univ.filter (fun b : Fin (r * m) => p < b.val / m)).card = r * m - (p + 1) * m := by
  have hpart : (Finset.univ.filter (fun b : Fin (r * m) => p < b.val / m)).card +
      (Finset.univ.filter (fun b : Fin (r * m) => b.val / m < p + 1)).card = r * m := by
    have hdisj : Disjoint (Finset.univ.filter (fun b : Fin (r * m) => p < b.val / m))
        (Finset.univ.filter (fun b : Fin (r * m) => b.val / m < p + 1)) := by
      rw [Finset.disjoint_filter]
      intro b _ h1 h2
      omega
    have hunion : (Finset.univ.filter (fun b : Fin (r * m) => p < b.val / m)) ∪
        (Finset.univ.filter (fun b : Fin (r * m) => b.val / m < p + 1)) = Finset.univ := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h2 := card_div_lt r m (p + 1) hm (by omega)
  omega

private lemma two_mul_sum_range_sub (r : ℕ) :
    2 * ∑ p ∈ Finset.range r, (r - 1 - p) = r * (r - 1) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hstep : ∑ k ∈ Finset.range n, (n - (k + 1)) = ∑ k ∈ Finset.range n, (n - 1 - k) := by
      apply Finset.sum_congr rfl
      intro k _
      omega
    rw [hstep, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_range_sub (r : ℕ) :
    ∑ p ∈ Finset.range r, (r - 1 - p) = r * (r - 1) / 2 := by
  have h := two_mul_sum_range_sub r
  omega

private lemma card_inPhi (r m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ : Finset (Fin (r * m) × Fin (r * m))).filter
      (fun p => inPhi r m p.1 p.2)).card = m ^ 2 * (r * (r - 1) / 2) := by
  have hm0 : 0 < m := by omega
  have h1 : ((Finset.univ : Finset (Fin (r * m) × Fin (r * m))).filter
      (fun p => inPhi r m p.1 p.2)).card =
      ∑ a : Fin (r * m), (Finset.univ.filter (fun b : Fin (r * m) => inPhi r m a b)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  rw [h1]
  have h2 : ∀ a : Fin (r * m),
      (Finset.univ.filter (fun b : Fin (r * m) => inPhi r m a b)).card =
        (r - 1 - a.val / m) * m := by
    intro a
    have ha : a.val / m < r := (Nat.div_lt_iff_lt_mul hm0).mpr a.isLt
    rw [show (Finset.univ.filter (fun b : Fin (r * m) => inPhi r m a b)) =
        (Finset.univ.filter (fun b : Fin (r * m) => a.val / m < b.val / m)) from rfl]
    rw [card_lt_div r m (a.val / m) hm ha]
    have : (r - 1 - a.val / m) * m + (a.val / m + 1) * m = r * m := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  simp_rw [h2]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  have h3 : ∀ p : Fin r, ∀ q : Fin m, (finProdFinEquiv (p, q)).val / m = p.val := by
    intro p q
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    rw [Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt q.isLt, zero_add]
  simp_rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun p => m * ((r - 1 - p) * m)) r]
  have h4 : ∑ p ∈ Finset.range r, m * ((r - 1 - p) * m) =
      m ^ 2 * ∑ p ∈ Finset.range r, (r - 1 - p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [h4, sum_range_sub]

private lemma einsteinSum_eq (r m : ℕ) (hm : 1 ≤ m) (k l : Fin (r * m))
    (hkl : inPhi r m k l) :
    einsteinSum r m k l = 2 * gTable r m k l := by
  have hm0 : 0 < m := by omega
  have hk : k.val / m < r := (Nat.div_lt_iff_lt_mul hm0).mpr k.isLt
  have hl : l.val / m < r := (Nat.div_lt_iff_lt_mul hm0).mpr l.isLt
  have hsplit : einsteinSum r m k l =
      (∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then (if k = a then (1 : ℤ) else 0) else 0) +
      (∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then (if l = b then (1 : ℤ) else 0) else 0) -
      (∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then (if k = b then (1 : ℤ) else 0) else 0) -
      (∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then (if l = a then (1 : ℤ) else 0) else 0) := by
    simp only [einsteinSum, killing, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have s1 : (∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then (if k = a then (1 : ℤ) else 0) else 0) =
      ((r * m - (k.val / m + 1) * m : ℕ) : ℤ) := by
    rw [Finset.sum_comm]
    have : ∀ b : Fin (r * m),
        (∑ a : Fin (r * m), if inPhi r m a b then (if k = a then (1 : ℤ) else 0) else 0) =
          if inPhi r m k b then 1 else 0 := by
      intro b
      rw [Finset.sum_eq_single k]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [this, Finset.sum_boole]
    exact congrArg Nat.cast (card_lt_div r m (k.val / m) hm hk)
  have s2 : (∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then (if l = b then (1 : ℤ) else 0) else 0) =
      ((l.val / m * m : ℕ) : ℤ) := by
    have : ∀ a : Fin (r * m),
        (∑ b : Fin (r * m), if inPhi r m a b then (if l = b then (1 : ℤ) else 0) else 0) =
          if inPhi r m a l then 1 else 0 := by
      intro a
      rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ l) h
    simp_rw [this, Finset.sum_boole]
    exact congrArg Nat.cast (card_div_lt r m (l.val / m) hm (by omega))
  have s3 : (∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then (if k = b then (1 : ℤ) else 0) else 0) =
      ((k.val / m * m : ℕ) : ℤ) := by
    have : ∀ a : Fin (r * m),
        (∑ b : Fin (r * m), if inPhi r m a b then (if k = b then (1 : ℤ) else 0) else 0) =
          if inPhi r m a k then 1 else 0 := by
      intro a
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [this, Finset.sum_boole]
    exact congrArg Nat.cast (card_div_lt r m (k.val / m) hm (by omega))
  have s4 : (∑ a : Fin (r * m), ∑ b : Fin (r * m), if inPhi r m a b then (if l = a then (1 : ℤ) else 0) else 0) =
      ((r * m - (l.val / m + 1) * m : ℕ) : ℤ) := by
    rw [Finset.sum_comm]
    have : ∀ b : Fin (r * m),
        (∑ a : Fin (r * m), if inPhi r m a b then (if l = a then (1 : ℤ) else 0) else 0) =
          if inPhi r m l b then 1 else 0 := by
      intro b
      rw [Finset.sum_eq_single l]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ l) h
    simp_rw [this, Finset.sum_boole]
    exact congrArg Nat.cast (card_lt_div r m (l.val / m) hm hl)
  rw [s1, s2, s3, s4]
  simp only [gTable]
  have h1 : (k.val / m + 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
  have h2 : (l.val / m + 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
  have h3 : k.val / m ≤ l.val / m := le_of_lt hkl
  zify [h1, h2, h3]
  ring

private lemma gTable_eq_sum (r m : ℕ) (hm : 1 ≤ m) (k l : Fin (r * m))
    (hkl : inPhi r m k l) :
    gTable r m k l = (m : ℤ) *
      ∑ j ∈ Finset.Ico 1 r, (if k.val < j * m ∧ j * m ≤ l.val then (1 : ℤ) else 0) := by
  have hm0 : 0 < m := by omega
  have hl : l.val / m < r := (Nat.div_lt_iff_lt_mul hm0).mpr l.isLt
  rw [Finset.sum_boole]
  have hfilt : (Finset.Ico 1 r).filter (fun j => k.val < j * m ∧ j * m ≤ l.val) =
      Finset.Icc (k.val / m + 1) (l.val / m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    rw [← Nat.div_lt_iff_lt_mul hm0, ← Nat.le_div_iff_mul_le hm0]
    have hk0 : 0 ≤ k.val / m := Nat.zero_le _
    omega
  rw [hfilt, Nat.card_Icc]
  have hsub : l.val / m + 1 - (k.val / m + 1) = l.val / m - k.val / m := by omega
  rw [hsub]
  simp only [gTable]
  push_cast
  ring

end OMA.P_arxiv_1903_02701_c2

open OMA.P_arxiv_1903_02701_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_02701_c2.main := by
  intro r m hm
  exact ⟨card_inPhi r m hm, einsteinSum_eq r m hm, gTable_eq_sum r m hm⟩
