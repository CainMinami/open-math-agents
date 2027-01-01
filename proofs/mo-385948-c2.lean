import OMAStatements.S_mo_385948_c2

open OMA.S_mo_385948_c2 Finset
open scoped Pointwise

namespace Pencil

variable {p n : ℕ} [Fact p.Prime]
variable (A B : Matrix (Fin n) (Fin n) (ZMod p))

private def alt : (Finset (Fin n) → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun w := ∑ S, (-1 : ZMod p) ^ S.card * w S
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma cancel_missing (f : Fin n → Fin n) :
    (∑ S : Finset (Fin n), (-1 : ZMod p) ^ S.card *
      ∏ i, (if f i ∈ S then 0 else A (f i) i)) =
    if Function.Surjective f then ∏ i, A (f i) i else 0 := by
  classical
  let D := univ.filter fun r => ¬ ∃ i, f i = r
  have hd : D = ∅ ↔ Function.Surjective f := by
    simp [D, Finset.filter_eq_empty_iff, Function.Surjective]
  have hs : (∑ S ∈ D.powerset, (-1 : ZMod p) ^ S.card) = if D = ∅ then 1 else 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p))
      (Finset.sum_powerset_neg_one_pow_card (x := D))
    simpa using h
  rw [← sum_subset (subset_univ D.powerset) (by
    intro S _ hn
    rw [mem_powerset, Finset.not_subset] at hn
    obtain ⟨r, hr, hr'⟩ := hn
    simp [D] at hr'
    obtain ⟨i, rfl⟩ := hr'
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (if_pos hr)))]
  calc
    _ = (∑ S ∈ D.powerset, (-1 : ZMod p) ^ S.card) * ∏ i, A (f i) i := by
      rw [sum_mul]
      refine sum_congr rfl fun S hS => congrArg (_ * ·) (prod_congr rfl fun i _ => if_neg ?_)
      intro hi
      exact (mem_filter.mp (mem_powerset.mp hS hi)).2 ⟨i, rfl⟩
    _ = _ := by simp [hs, hd, ite_mul]

private lemma ryser : alt (∏ j, word A j) = A.permanent := by
  classical
  change (∑ S : Finset (Fin n), (-1 : ZMod p) ^ S.card * (∏ j, word A j) S) = _
  simp only [Finset.prod_apply, word, Fintype.prod_sum, Finset.mul_sum]
  rw [sum_comm]
  simp_rw [cancel_missing, ← sum_filter]
  unfold Matrix.permanent
  refine sum_bij (fun f hf => Equiv.ofBijective f
    (Finite.surjective_iff_bijective.mp (mem_filter.mp hf).2)) (fun _ _ => mem_univ _)
    (fun f _ g _ h => funext fun i => DFunLike.congr_fun h i) ?_ (fun _ _ => rfl)
  intro σ _
  exact ⟨σ, mem_filter.mpr ⟨mem_univ _, σ.surjective⟩, Equiv.ext fun _ => rfl⟩

private lemma prod_words_mem (l m : Fin n → ZMod p) (J : Finset (Fin n)) :
    (∏ j ∈ J, word (A * Matrix.diagonal l + B * Matrix.diagonal m) j) ∈ code A B J := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [code, prod_empty, Submodule.one_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  | @insert j J hj ih =>
    unfold code at *
    rw [prod_insert hj, prod_insert hj]
    refine Submodule.mul_mem_mul ?_ ih
    have he : word (A * Matrix.diagonal l + B * Matrix.diagonal m) j =
        l j • word A j + m j • word B j := by
      ext S
      simp only [word, Matrix.add_apply, Matrix.mul_diagonal, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp [mul_comm]
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma test : pencilZero A B ↔ code A B univ ≤ LinearMap.ker alt := by
  classical
  constructor
  · intro h
    unfold code
    rw [Submodule.prod_span, Submodule.span_le]
    intro u hu
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).mp hu
    have hex : ∀ i, ∃ a b : ZMod p, ∀ S, g i S =
        ∑ t, if t ∈ S then 0 else A t i * a + B t i * b := by
      intro i
      rcases Set.mem_insert_iff.mp (hg (mem_univ i)) with hi | hi
      · exact ⟨1, 0, by simp [hi, word]⟩
      · rw [Set.mem_singleton_iff] at hi
        exact ⟨0, 1, by simp [hi, word]⟩
    choose l m hlm using hex
    have he : g = word (A * Matrix.diagonal l + B * Matrix.diagonal m) := by
      funext i S
      simpa only [word, Matrix.add_apply, Matrix.mul_diagonal] using hlm i S
    change alt (∏ i, g i) = 0
    rw [he, ryser]
    exact h l m
  · intro h l m
    rw [← ryser]
    exact h (prod_words_mem A B l m univ)

private lemma cut (J : Finset (Fin n)) : pencilZero A B ↔
    ∀ u ∈ code A B J, ∀ v ∈ code A B Jᶜ,
      (∑ S, (-1 : ZMod p) ^ S.card * (u S * v S)) = 0 := by
  have he : code A B univ = code A B J * code A B Jᶜ :=
    (prod_mul_prod_compl J _).symm
  rw [test, he, Submodule.mul_le]
  rfl

private lemma only_two (σ τ : Equiv.Perm (Fin n)) (j k : Fin n) (hjk : j ≠ k)
    (hout : ∀ i, i ≠ j → i ≠ k → τ i = σ i) :
    τ = σ ∨ τ = σ * Equiv.swap j k := by
  have htwo : ∀ i, i = j ∨ i = k → τ i = σ j ∨ τ i = σ k := by
    intro i hi
    obtain ⟨t, ht⟩ := σ.surjective (τ i)
    by_cases tj : t = j
    · exact Or.inl (tj ▸ ht.symm)
    by_cases tk : t = k
    · exact Or.inr (tk ▸ ht.symm)
    have eq := τ.injective ((hout t tj tk).trans ht)
    exact False.elim (hi.elim (fun h => tj (eq.trans h)) (fun h => tk (eq.trans h)))
  have hne := τ.injective.ne hjk
  rcases htwo j (.inl rfl) with hj | hj <;> rcases htwo k (.inr rfl) with hk | hk
  · exact False.elim (hne (hj.trans hk.symm))
  · left
    apply Equiv.ext
    intro i
    by_cases ij : i = j
    · exact ij.symm ▸ hj
    by_cases ik : i = k
    · exact ik.symm ▸ hk
    exact hout i ij ik
  · right
    apply Equiv.ext
    intro i
    by_cases ij : i = j
    · simp [ij, hj]
    by_cases ik : i = k
    · simp [ik, hk]
    simp [Equiv.swap_apply_of_ne_of_ne ij ik, hout i ij ik]
  · exact False.elim (hne (hj.trans hk.symm))

private lemma two_terms (C : Matrix (Fin n) (Fin n) (ZMod p))
    (σ : Equiv.Perm (Fin n)) (j k : Fin n) (hjk : j ≠ k)
    (hC : ∀ i, i ≠ j → i ≠ k → ∀ t, C t i = if t = σ i then 1 else 0) :
    C.permanent = C (σ j) j * C (σ k) k + C (σ k) j * C (σ j) k := by
  classical
  have hne : σ ≠ σ * Equiv.swap j k := by
    intro h
    have ht := DFunLike.congr_fun h j
    exact hjk (σ.injective (by simpa using ht))
  have val : ∀ τ : Equiv.Perm (Fin n), (∀ i, i ≠ j → i ≠ k → τ i = σ i) →
      (∏ i, C (τ i) i) = C (τ j) j * C (τ k) k := by
    intro τ ht
    rw [← mul_prod_erase _ _ (mem_univ j),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hjk.symm, mem_univ k⟩)]
    rw [prod_eq_one (by
      intro i hi
      obtain ⟨ik, hi⟩ := mem_erase.mp hi
      have ij := (mem_erase.mp hi).1
      rw [hC i ij ik, if_pos (ht i ij ik)]), mul_one]
  unfold Matrix.permanent
  rw [← sum_subset (subset_univ ({σ, σ * Equiv.swap j k} : Finset _)) (by
    intro τ _ hn
    by_contra h
    apply hn
    rw [mem_insert, mem_singleton]
    apply only_two σ τ j k hjk
    intro i ij ik
    have ht := prod_ne_zero_iff.mp h i (mem_univ _)
    by_contra hne'
    exact ht ((hC i ij ik _).trans (if_neg hne')))]
  rw [sum_pair hne, val σ (fun _ _ _ => rfl), val _ (by
    intro i ij ik
    simp [Equiv.swap_apply_of_ne_of_ne ij ik])]
  simp

private lemma edge (h : pencilZero A B) (j k : Fin n) (hjk : j ≠ k)
    (r s : Fin n) (hex : exposes A B j k r s)
    (X : Matrix (Fin n) (Fin n) (ZMod p)) (hX : X ∈ ({A,B} : Set _))
    (Y : Matrix (Fin n) (Fin n) (ZMod p)) (hY : Y ∈ ({A,B} : Set _)) :
    X r j * Y s k + X s j * Y r k = 0 := by
  classical
  obtain ⟨σ, rfl, rfl, hx⟩ := hex
  have hex' : ∀ i, ∃ a b : ZMod p, ∀ t, A t i * a + B t i * b =
      if i = j then X t j else if i = k then Y t k else if t = σ i then 1 else 0 := by
    intro i
    by_cases ij : i = j
    · rcases Set.mem_insert_iff.mp hX with hX | hX
      · exact ⟨1, 0, by simp [ij, hX]⟩
      · exact ⟨0, 1, by simp [ij, Set.mem_singleton_iff.mp hX]⟩
    by_cases ik : i = k
    · rcases Set.mem_insert_iff.mp hY with hY | hY
      · exact ⟨1, 0, by simp [ik, hjk.symm, hY]⟩
      · exact ⟨0, 1, by simp [ik, hjk.symm, Set.mem_singleton_iff.mp hY]⟩
    simpa [ij, ik] using hx i ij ik
  choose l m hlm using hex'
  let C := A * Matrix.diagonal l + B * Matrix.diagonal m
  have hc : ∀ t i, C t i =
      if i = j then X t j else if i = k then Y t k else if t = σ i then 1 else 0 := by
    intro t i
    simpa [C, Matrix.mul_diagonal] using hlm i t
  have hz : C.permanent = 0 := h l m
  rw [two_terms C σ j k hjk (fun i ij ik t => by simp [hc, ij, ik])] at hz
  simpa [hc, hjk.symm] using hz

private def cross (x y : Fin n → ZMod p) (r : Fin n) : Prop :=
  ∀ t, t ≠ r → x r * y t + x t * y r = 0

private lemma reverse_cross {x y : Fin n → ZMod p} {r : Fin n} (h : cross x y r) :
    cross y x r := by
  intro t ht
  rw [mul_comm (y r), mul_comm (y t), add_comm]
  exact h t ht

private lemma pivot_zero {x y : Fin n → ZMod p} {r : Fin n} (h : cross x y r)
    (hx : x ≠ 0) (hz : x r = 0) : y r = 0 := by
  by_contra hy
  apply hx
  funext t
  by_cases ht : t = r
  · simpa [ht] using hz
  have he := h t ht
  rw [hz, zero_mul, zero_add] at he
  exact (mul_eq_zero.mp he).resolve_right hy

private lemma proportional {x y z : Fin n → ZMod p} {r : Fin n}
    (h : cross x y r) (g : cross z y r) (hx : x r ≠ 0) (hy : y r ≠ 0) (t : Fin n) :
    z t = z r / x r * x t := by
  rw [div_mul_eq_mul_div, eq_div_iff hx]
  by_cases ht : t = r
  · rw [ht]
  apply mul_right_cancel₀ hy
  linear_combination x r * g t ht - z r * h t ht

private lemma star (ha : IsUnit A.det) (hb : IsUnit B.det) (j k r : Fin n)
    (haa : cross (A.col j) (A.col k) r)
    (hab : cross (A.col j) (B.col k) r)
    (hba : cross (B.col j) (A.col k) r) : reflectedPair A B j k r := by
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero ha.ne_zero
  by_cases hj : A.col j r = 0
  · have hk := pivot_zero haa (hi.ne_zero j) hj
    have hbj := pivot_zero (reverse_cross hba) (hi.ne_zero k) hk
    have hbk := pivot_zero hab (hi.ne_zero j) hj
    exact Or.inl ⟨hj, hk, hbj, hbk⟩
  have hk : A.col k r ≠ 0 := fun he => hj (pivot_zero (reverse_cross haa) (hi.ne_zero k) he)
  have hiB := Matrix.linearIndependent_cols_of_det_ne_zero hb.ne_zero
  have hbj : B.col j r ≠ 0 := fun he => hk (pivot_zero hba (hiB.ne_zero j) he)
  have hbk : B.col k r ≠ 0 := fun he => hj (pivot_zero (reverse_cross hab) (hiB.ne_zero k) he)
  refine Or.inr ⟨hj, hk, hbj, hbk, B r j / A r j, B r k / A r k, A r k / A r j, ?_⟩
  intro t
  refine ⟨proportional haa hba hj hk t,
    proportional (reverse_cross haa) (reverse_cross hab) hk hj t, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (show A r j ≠ 0 from hj)]
  split
  · subst t
    rfl
  · rename_i ht
    have he := haa t ht
    simp only [Matrix.col_apply] at he
    linear_combination he

end Pencil

theorem OMA.solution : type_of% @OMA.S_mo_385948_c2.main := by
  intro p n hp _ A B ha hb
  refine ⟨Pencil.cut A B, ?_⟩
  intro h j k hjk r
  refine ⟨fun s _ hs => Pencil.edge A B h j k hjk r s hs, ?_⟩
  intro hr
  apply Pencil.star A B ha hb j k r
  · exact fun s hs => Pencil.edge A B h j k hjk r s (hr s hs) A (by simp) A (by simp)
  · exact fun s hs => Pencil.edge A B h j k hjk r s (hr s hs) A (by simp) B (by simp)
  · exact fun s hs => Pencil.edge A B h j k hjk r s (hr s hs) B (by simp) A (by simp)
