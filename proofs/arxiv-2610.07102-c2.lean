import OMAStatements.S_arxiv_2610_07102_c2
import Mathlib

namespace Carousel07102

open OMA.S_arxiv_2610_07102_c2

/-- Translate of a permutation by `a`. -/
def Tr {n : ℕ} (a : ZMod n) (σ : Equiv.Perm (ZMod n)) : Equiv.Perm (ZMod n) :=
  Equiv.addRight a * σ * (Equiv.addRight a)⁻¹

theorem Tr_apply {n : ℕ} (a : ZMod n) (σ : Equiv.Perm (ZMod n)) (x : ZMod n) :
    Tr a σ x = σ (x - a) + a := by
  simp [Tr, Equiv.Perm.mul_apply, sub_eq_add_neg]

theorem Tr_mem {n : ℕ} (F : Set (Equiv.Perm (ZMod n)))
    (hF : ∀ σ ∈ F, Equiv.addRight (1 : ZMod n) * σ * (Equiv.addRight (1 : ZMod n))⁻¹ ∈ F)
    (σ : Equiv.Perm (ZMod n)) (hσ : σ ∈ F) : ∀ m : ℕ, Tr (m : ZMod n) σ ∈ F := by
  intro m
  induction m with
  | zero =>
    have : Tr ((0 : ℕ) : ZMod n) σ = σ := by
      ext x; simp [Tr_apply]
    rw [this]; exact hσ
  | succ m ih =>
    have h := hF _ ih
    have : Equiv.addRight (1 : ZMod n) * Tr (m : ZMod n) σ * (Equiv.addRight (1 : ZMod n))⁻¹
        = Tr ((m + 1 : ℕ) : ZMod n) σ := by
      ext x
      show Tr (1 : ZMod n) (Tr (m : ZMod n) σ) x = _
      rw [Tr_apply, Tr_apply, Tr_apply]
      rw [show x - 1 - (m : ZMod n) = x - ((m + 1 : ℕ) : ZMod n) by push_cast; ring]
      push_cast; ring
    rw [← this]; exact h

theorem key (n p k : ℕ) (hn : n = p ^ k) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ≤ k)
    (F : Set (Equiv.Perm (ZMod n))) (hD : IsCyclicHamDecomp n F) : False := by
  obtain ⟨hHam, hUniq, hTr⟩ := hD
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hnpos : 0 < n := by rw [hn]; exact pow_pos hp.pos k
  have : NeZero n := ⟨hnpos.ne'⟩
  have hpk1 : p ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hd_lt : 2 * p ^ (k - 1) + 1 ≤ n := by
    have h1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
    rw [hn, hpk1]; nlinarith
  set d : ZMod n := ((p ^ (k - 1) : ℕ) : ZMod n) with hd
  have hdval : d.val = p ^ (k - 1) := by
    rw [hd, ZMod.val_natCast]; apply Nat.mod_eq_of_lt; omega
  have harc : IsArc n 0 d := by
    unfold IsArc
    rw [sub_zero, hdval, Finset.mem_Icc]
    constructor
    · exact Nat.one_le_pow _ _ hp.pos
    · omega
  obtain ⟨σ, ⟨hσF, hσ0⟩, -⟩ := hUniq 0 d harc
  /- all translates lie in F -/
  have hTrF : ∀ a : ZMod n, Tr a σ ∈ F := by
    intro a
    have := Tr_mem F hTr σ hσF a.val
    rwa [ZMod.natCast_zmod_val] at this
  /- pigeonhole on the arc leaving 0 -/
  have hmaps : ∀ a ∈ (Finset.univ : Finset (ZMod n)),
      (Tr a σ 0).val ∈ Finset.Icc 1 ((n - 1) / 2) := by
    intro a _
    have := (hHam _ (hTrF a)).2.2 0
    unfold IsArc at this
    rwa [sub_zero] at this
  have hcard : (Finset.Icc 1 ((n - 1) / 2)).card < (Finset.univ : Finset (ZMod n)).card := by
    rw [Nat.card_Icc, Finset.card_univ, ZMod.card]; omega
  obtain ⟨a, -, b, -, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have heq' : Tr a σ 0 = Tr b σ 0 := ZMod.val_injective n heq
  have hTab : Tr a σ = Tr b σ := by
    have hA := (hHam _ (hTrF a)).2.2 0
    obtain ⟨τ, _, hτu⟩ := hUniq 0 (Tr a σ 0) hA
    have e1 := hτu (Tr a σ) ⟨hTrF a, rfl⟩
    have e2 := hτu (Tr b σ) ⟨hTrF b, heq'.symm⟩
    rw [e1, e2]
  set m : ZMod n := b - a with hm
  have hm0 : m ≠ 0 := by
    rw [hm]; intro h; exact hab (sub_eq_zero.mp h).symm
  have hcomm : ∀ y, σ (y + m) = σ y + m := by
    intro y
    have := congrArg (fun τ => τ (y + b)) hTab
    simp only [Tr_apply] at this
    have e1 : y + b - a = y + m := by rw [hm]; ring
    have e2 : y + b - b = y := by ring
    rw [e1, e2] at this
    rw [hm]; linear_combination this
  have hcommN : ∀ c : ℕ, ∀ y, σ (y + c * m) = σ y + c * m := by
    intro c
    induction c with
    | zero => intro y; simp
    | succ c ih =>
      intro y
      have : y + ((c + 1 : ℕ) : ZMod n) * m = (y + c * m) + m := by push_cast; ring
      rw [this, hcomm, ih]; push_cast; ring
  /- d is a multiple of m -/
  have hmval0 : m.val ≠ 0 := by
    intro h; exact hm0 ((ZMod.val_eq_zero m).mp h)
  obtain ⟨e, u, hpu, hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hmval0 p hp.ne_one
  have hek : e < k := by
    by_contra hcon
    push Not at hcon
    have hdvd : p ^ k ∣ m.val := by
      rw [hmu]; exact Dvd.dvd.mul_right (pow_dvd_pow p hcon) u
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hmval0) hdvd
    have := ZMod.val_lt m
    omega
  have hcop : Nat.Coprime u n := by
    rw [hn]; apply Nat.Coprime.pow_right
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpu))
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ZMod n) * m = d := by
    have hu : (u : ZMod n) * ((u : ZMod n)⁻¹) = 1 := ZMod.coe_mul_inv_eq_one u hcop
    refine ⟨(((u : ZMod n)⁻¹) * ((p ^ (k - 1 - e) : ℕ) : ZMod n)).val, ?_⟩
    rw [ZMod.natCast_zmod_val]
    have hm' : m = ((p ^ e : ℕ) : ZMod n) * (u : ZMod n) := by
      rw [← ZMod.natCast_zmod_val m, hmu]; push_cast; ring
    have hpow : ((p ^ (k - 1 - e) : ℕ) : ZMod n) * ((p ^ e : ℕ) : ZMod n) = d := by
      rw [hd, ← Nat.cast_mul, ← pow_add]; congr 2; omega
    rw [hm', ← hpow]
    linear_combination ((p ^ (k - 1 - e) : ℕ) : ZMod n) * ((p ^ e : ℕ) : ZMod n) * hu
  have hshift : ∀ y, σ (y + d) = σ y + d := by
    intro y; rw [← hc]; exact hcommN c y
  /- iterate σ from 0 -/
  have hiter : ∀ i : ℕ, (σ ^ i) 0 = (i : ZMod n) * d := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hgen : ∀ j : ℕ, σ ((j : ZMod n) * d) = ((j + 1 : ℕ) : ZMod n) * d := by
        intro j
        induction j with
        | zero => simp [hσ0]
        | succ j ihj =>
          have : ((j + 1 : ℕ) : ZMod n) * d = (j : ZMod n) * d + d := by push_cast; ring
          rw [this, hshift, ihj]; push_cast; ring
      exact hgen i
  have hσp : (σ ^ p) 0 = 0 := by
    rw [hiter p, hd, ← Nat.cast_mul, ← hpk1, ← hn]; exact ZMod.natCast_self n
  have hcyc : σ.IsCycle := (hHam σ hσF).1
  have hmove : ∀ x, σ x ≠ x := (hHam σ hσF).2.1
  have hpow1 : σ ^ p = 1 := hcyc.pow_eq_one_iff.mpr ⟨0, hmove 0, hσp⟩
  have hord : orderOf σ = n := by
    rw [hcyc.orderOf]
    have : σ.support = Finset.univ := by
      ext x; simp [Equiv.Perm.mem_support, hmove x]
    rw [this, Finset.card_univ, ZMod.card]
  have hdvd : n ∣ p := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow1
  have := Nat.le_of_dvd hp.pos hdvd
  have : p * p ≤ n := by
    rw [hn]
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  nlinarith

theorem main_proof : ∀ p k : ℕ, p.Prime → p ≠ 2 → 2 ≤ k →
      ¬ ∃ F : Set (Equiv.Perm (ZMod (p ^ k))), IsCyclicHamDecomp (p ^ k) F := by
  intro p k hp hp2 hk ⟨F, hD⟩
  exact key (p ^ k) p k rfl hp hp2 hk F hD

end Carousel07102

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_07102_c2.main := Carousel07102.main_proof
