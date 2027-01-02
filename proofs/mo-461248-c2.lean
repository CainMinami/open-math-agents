import OMAStatements.S_mo_461248_c2
import Mathlib

namespace Circ461248

open Matrix OMA.S_mo_461248_c2

lemma corr {n : ℕ} [NeZero n] (a : ZMod n → ℤ) (i j : ZMod n) :
    (circulant a * (circulant a)ᵀ) i j = ∑ k, a k * a (k + (j - i)) := by
  rw [mul_apply, ← Equiv.sum_comp (Equiv.subLeft i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [circulant_apply, transpose_apply, Equiv.subLeft_apply]
  congr 2 <;> ring

/-- It suffices to control the periodic autocorrelations. -/
lemma of_corr {n : ℕ} [NeZero n] (a b c : ZMod n → ℤ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1) (hc : ∀ i, c i = 1 ∨ c i = -1)
    (h : ∀ s : ZMod n, s ≠ 0 → 2 * (∑ k, a k * a (k + s)) + (∑ k, b k * b (k + s))
      + (∑ k, c k * c (k + s)) = -4) : IsSolution n a b c := by
  refine ⟨ha, hb, hc, ?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, corr, corr, corr, of_apply]
  simp only [smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have sq : ∀ d : ZMod n → ℤ, (∀ i, d i = 1 ∨ d i = -1) → ∑ k, d k * d (k + (i - i)) = n := by
      intro d hd
      have : ∀ k, d k * d (k + (i - i)) = 1 := by
        intro k
        rw [sub_self, add_zero]
        rcases hd k with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun k _ => this k]; simp
    rw [sq a ha, sq b hb, sq c hc, one_apply_eq]
    ring
  · rw [h (j - i) (sub_ne_zero.2 (Ne.symm hij)), one_apply_ne hij]
    ring

lemma quad_sum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (s : ZMod p) (hs : s ≠ 0) :
    ∑ k : ZMod p, quadraticChar (ZMod p) k * quadraticChar (ZMod p) (k + s) = -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hne : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one hch
  have hJ := jacobiSum_nontrivial_inv hne
  rw [(quadraticChar_isQuadratic (ZMod p)).inv, jacobiSum] at hJ
  rw [← Equiv.sum_comp ((Equiv.mulRight₀ (-s⁻¹) (neg_ne_zero.2 (inv_ne_zero hs))))] at hJ
  have h1 : quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (-1) = 1 := by
    rw [← map_mul]; simp
  have h2 : ∀ k : ZMod p, quadraticChar (ZMod p) (k * (-s⁻¹)) * quadraticChar (ZMod p) (1 - k * (-s⁻¹))
      = quadraticChar (ZMod p) (-1) * (quadraticChar (ZMod p) k * quadraticChar (ZMod p) (k + s)) := by
    intro k
    have h3 : quadraticChar (ZMod p) s * quadraticChar (ZMod p) s = 1 := by
      have := quadraticChar_sq_one hs
      rwa [sq] at this
    have e : (k * (-s⁻¹)) * (1 - k * (-s⁻¹)) * (s * s) = -1 * (k * (k + s)) := by
      field_simp
      ring
    have e' := congrArg (quadraticChar (ZMod p)) e
    simp only [map_mul] at e' ⊢
    rw [h3, mul_one] at e'
    exact e'
  simp only [Equiv.mulRight₀_apply, h2, ← Finset.mul_sum] at hJ
  have h4 : quadraticChar (ZMod p) (-1) * (∑ k : ZMod p, quadraticChar (ZMod p) k *
      quadraticChar (ZMod p) (k + s) + 1) = 0 := by rw [mul_add, hJ]; ring
  rcases mul_eq_zero.1 h4 with h | h
  · rw [h] at h1; simp at h1
  · linarith

lemma seq_corr (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (ε : ℤ) (hε : ε * ε = 1) (s : ZMod p)
    (hs : s ≠ 0) : ∑ k, legendreSeq p ε k * legendreSeq p ε (k + s) =
      ε * (quadraticChar (ZMod p) s + quadraticChar (ZMod p) (-s)) - 1 := by
  have h : ∀ k : ZMod p, legendreSeq p ε k * legendreSeq p ε (k + s) =
      (if k = 0 then ε * quadraticChar (ZMod p) s else 0) +
      (if k = -s then ε * quadraticChar (ZMod p) (-s) else 0) +
      quadraticChar (ZMod p) k * quadraticChar (ZMod p) (k + s) := by
    intro k
    unfold legendreSeq
    by_cases h1 : k = 0
    · subst h1
      have : (0 : ZMod p) ≠ -s := (neg_ne_zero.2 hs).symm
      simp [hs, this]
    · by_cases h2 : k = -s
      · subst h2
        simp [hs]
      · have h3 : k + s ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
        simp only [h1, h2, h3, if_false]
        linear_combination (quadraticChar (ZMod p) k * quadraticChar (ZMod p) (k + s)) * hε
  simp only [h, Finset.sum_add_distrib, quad_sum p hp s hs, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

lemma seq_pm (p : ℕ) [Fact p.Prime] (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (i : ZMod p) :
    legendreSeq p ε i = 1 ∨ legendreSeq p ε i = -1 := by
  unfold legendreSeq
  split_ifs with h
  · exact Or.inl rfl
  · rcases quadraticChar_dichotomy h with h | h <;> rcases hε with rfl | rfl <;> simp [h]

theorem primes (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsSolution p (legendreSeq p 1) (legendreSeq p (-1)) (legendreSeq p (-1)) := by
  apply of_corr _ _ _ (seq_pm p 1 (Or.inl rfl)) (seq_pm p (-1) (Or.inr rfl))
    (seq_pm p (-1) (Or.inr rfl))
  intro s hs
  rw [seq_corr p hp 1 (by norm_num) s hs, seq_corr p hp (-1) (by norm_num) s hs]
  ring

/-- The sign character of `ZMod 2`. -/
def sg (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

lemma sg_add : ∀ u v : ZMod 2, sg (u + v) = sg u * sg v := by decide

lemma sg_pm : ∀ u : ZMod 2, sg u = 1 ∨ sg u = -1 := by decide

theorem mseq (k n : ℕ) [NeZero n] (hn : n = 2 ^ k - 1) : ∃ a : ZMod n → ℤ, IsSolution n a a a := by
  classical
  have hk : k ≠ 0 := by rintro rfl; exact NeZero.ne n (by simpa using hn)
  let F := GaloisField 2 k
  have : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2 ^ k := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk
  have hU : Fintype.card Fˣ = n := by rw [Fintype.card_units, hF, hn]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hU]
  obtain ⟨l, y0, hl⟩ : ∃ (l : Module.Dual (ZMod 2) F) (y : F), l y = 1 := by
    by_contra hcon
    push Not at hcon
    have h01 : ∀ u : ZMod 2, u ≠ 1 → u = 0 := by decide
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : F)).1
      fun f => h01 _ (hcon f 1))
  have hsum : ∑ y : F, sg (l y) = 0 := by
    have h1 : ∑ y : F, sg (l (y + y0)) = ∑ y : F, sg (l y) :=
      Equiv.sum_comp (Equiv.addRight y0) fun y => sg (l y)
    have h2 : ∀ y : F, sg (l (y + y0)) = - sg (l y) := by
      intro y; rw [map_add, sg_add, hl]; simp [sg]
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith
  have hunits : ∑ u : Fˣ, sg (l (u : F)) = -1 := by
    have h1 := Fintype.sum_eq_add_sum_subtype_ne (fun y : F => sg (l y)) 0
    have h2 : ∑ u : Fˣ, sg (l (u : F)) = ∑ y : {y : F // y ≠ 0}, sg (l y) :=
      Equiv.sum_comp unitsEquivNeZero (fun y : {y : F // y ≠ 0} => sg (l y))
    have h3 : sg (l (0 : F)) = 1 := by rw [map_zero]; rfl
    rw [hsum, h3, ← h2] at h1
    linarith
  let e : ZMod n → Fˣ := fun x => g ^ x.val
  have he_add : ∀ x y, e (x + y) = e x * e y := by
    intro x y
    simp only [e]
    rw [← pow_add, ZMod.val_add]
    have := pow_mod_orderOf g (x.val + y.val)
    rwa [hord] at this
  have he_inj : Function.Injective e := by
    intro x y hxy
    apply ZMod.val_injective n
    exact pow_injOn_Iio_orderOf (by simpa [hord] using ZMod.val_lt x)
      (by simpa [hord] using ZMod.val_lt y) hxy
  have he_bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨he_inj, by rw [hU, ZMod.card]⟩
  have he0 : e 0 = 1 := by simp [e]
  have hcorr : ∀ s : ZMod n, s ≠ 0 →
      ∑ x, sg (l (e x : F)) * sg (l (e (x + s) : F)) = -1 := by
    intro s hs
    have hc : (1 + (e s : F)) ≠ 0 := by
      intro h
      apply hs
      apply he_inj
      rw [he0]
      ext
      rw [Units.val_one]
      have := CharTwo.add_eq_zero.1 h
      exact this.symm
    have h1 : ∀ x, sg (l (e x : F)) * sg (l (e (x + s) : F)) =
        sg (l ((e x * Units.mk0 _ hc : Fˣ) : F)) := by
      intro x
      rw [← sg_add, ← map_add, he_add, Units.val_mul, Units.val_mul, Units.val_mk0, mul_add, mul_one]
    simp only [h1]
    rw [he_bij.sum_comp (fun u : Fˣ => sg (l ((u * Units.mk0 _ hc : Fˣ) : F)))]
    exact (Equiv.sum_comp (Equiv.mulRight (Units.mk0 _ hc)) (fun u : Fˣ => sg (l (u : F)))).trans
      hunits
  refine ⟨fun x => sg (l (e x : F)), of_corr _ _ _ (fun _ => sg_pm _) (fun _ => sg_pm _)
    (fun _ => sg_pm _) fun s hs => ?_⟩
  rw [hcorr s hs]
  norm_num

end Circ461248

theorem OMA.solution : type_of% @OMA.S_mo_461248_c2.main := by
  refine ⟨?_, ?_⟩
  · intro p _ hp
    exact Circ461248.primes p hp
  · intro k n _ hn
    exact Circ461248.mseq k n hn
