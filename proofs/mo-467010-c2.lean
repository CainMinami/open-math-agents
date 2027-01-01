import OMAStatements.S_mo_467010_c2
import Mathlib

open scoped BigOperators
open OMA.S_mo_467010_c2

namespace OMA_Helpers

noncomputable def term {K : Type} [Field K] {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (σ : Equiv.Perm (Fin (2 * m))) : K :=
  ((Equiv.Perm.sign σ : ℤ) : K) *
    ∏ i : Fin m, A (σ (firstOfPair i)) (σ (secondOfPair i))

noncomputable def pfSum {K : Type} [Field K] (m : ℕ)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : K :=
  ∑ σ : Equiv.Perm (Fin (2 * m)), term A σ

lemma prod_split {M : Type} [CommMonoid M] (m : ℕ) (f : Fin (2 * (m + 1)) → M) :
    ∏ i, f i = (∏ i : Fin (2 * m), f (oldIndex i)) * f (extraLeft m) * f (extraRight m) := by
  have h1 := Fin.prod_univ_castSucc (n := 2 * m + 1) f
  have h2 := Fin.prod_univ_castSucc (n := 2 * m) (fun i => f (Fin.castSucc i))
  rw [h2] at h1
  exact h1

lemma sum_split {M : Type} [AddCommMonoid M] (m : ℕ) (f : Fin (2 * (m + 1)) → M) :
    ∑ i, f i = (∑ i : Fin (2 * m), f (oldIndex i)) + f (extraLeft m) + f (extraRight m) := by
  have h1 := Fin.sum_univ_castSucc (n := 2 * m + 1) f
  have h2 := Fin.sum_univ_castSucc (n := 2 * m) (fun i => f (Fin.castSucc i))
  rw [h2] at h1
  exact h1

lemma prod_pairs {M : Type} [CommMonoid M] (m : ℕ) (f : Fin (2 * m) → M) :
    ∏ i, f i = ∏ i : Fin m, (f (firstOfPair i) * f (secondOfPair i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prod_split, ih, Fin.prod_univ_castSucc, mul_assoc]
    rfl

def pairEquiv (m : ℕ) (N : Type) : (Fin (2 * m) → N) ≃ (Fin m → N × N) where
  toFun f i := (f (firstOfPair i), f (secondOfPair i))
  invFun h j := if j.val % 2 = 0 then (h ⟨j.val / 2, by have := j.isLt; omega⟩).1
    else (h ⟨j.val / 2, by have := j.isLt; omega⟩).2
  left_inv f := by
    funext j
    by_cases hj : j.val % 2 = 0
    · simp only [hj, if_true]
      congr 1
      apply Fin.ext
      simp only [firstOfPair]
      omega
    · simp only [hj, if_false]
      congr 1
      apply Fin.ext
      simp only [secondOfPair]
      omega
  right_inv h := by
    funext i
    have h1 : (2 * i.val) / 2 = i.val := by omega
    have h2 : (2 * i.val + 1) / 2 = i.val := by omega
    have h3 : (2 * i.val + 1) % 2 = 1 := by omega
    simp [firstOfPair, secondOfPair, h2, h3]

lemma pfSum_congr {K : Type} [Field K] (m : ℕ)
    (A P : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    pfSum m (P * A * P.transpose) = P.det * pfSum m A := by
  have e1 : ∀ σ : Equiv.Perm (Fin (2 * m)), term (P * A * P.transpose) σ =
      ∑ f : Fin (2 * m) → Fin (2 * m),
        (∏ i : Fin m, A (f (firstOfPair i)) (f (secondOfPair i))) *
          (((Equiv.Perm.sign σ : ℤ) : K) * ∏ j, P (σ j) (f j)) := by
    intro σ
    unfold term
    have e2 : ∀ i : Fin m, (P * A * P.transpose) (σ (firstOfPair i)) (σ (secondOfPair i)) =
        ∑ q : Fin (2 * m) × Fin (2 * m),
          P (σ (firstOfPair i)) q.1 * A q.1 q.2 * P (σ (secondOfPair i)) q.2 := by
      intro i
      rw [Fintype.sum_prod_type_right]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.prod_congr rfl (fun i _ => e2 i), Fintype.prod_sum,
      ← Equiv.sum_comp (pairEquiv m (Fin (2 * m))), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [prod_pairs m (fun j => P (σ j) (f j)), mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [pairEquiv, Equiv.coe_fn_mk]
    ring
  unfold pfSum
  rw [Finset.sum_congr rfl (fun σ _ => e1 σ), Finset.sum_comm]
  have e3 : ∀ f : Fin (2 * m) → Fin (2 * m),
      ∑ σ : Equiv.Perm (Fin (2 * m)),
        (∏ i : Fin m, A (f (firstOfPair i)) (f (secondOfPair i))) *
          (((Equiv.Perm.sign σ : ℤ) : K) * ∏ j, P (σ j) (f j)) =
      (∏ i : Fin m, A (f (firstOfPair i)) (f (secondOfPair i))) * (P.submatrix id f).det := by
    intro f
    rw [← Finset.mul_sum, Matrix.det_apply']
    rfl
  rw [Finset.sum_congr rfl (fun f _ => e3 f), Finset.mul_sum]
  symm
  refine Finset.sum_of_injOn (fun τ : Equiv.Perm (Fin (2 * m)) => (τ : Fin (2 * m) → Fin (2 * m)))
    ?_ ?_ ?_ ?_
  · intro a _ b _ h
    exact DFunLike.coe_injective h
  · intro a _
    simp
  · intro f _ hf
    have hni : ¬ Function.Injective f := by
      intro hi
      apply hf
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), by simp, rfl⟩
    rw [Function.Injective] at hni
    push_neg at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    rw [Matrix.det_zero_of_column_eq hne, mul_zero]
    intro k
    simp [hij]
  · intro τ _
    rw [Matrix.det_permute']
    unfold term
    ring

def Q {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (2 * (m + 1)))) : Prop :=
    (σ (firstOfPair i) = extraLeft m ∧ σ (secondOfPair i) = extraRight m) ∨
    (σ (firstOfPair i) = extraRight m ∧ σ (secondOfPair i) = extraLeft m)

lemma Q_unique {m : ℕ} {i j : Fin (m + 1)} {σ : Equiv.Perm (Fin (2 * (m + 1)))}
    (h1 : Q i σ) (h2 : Q j σ) : i = j := by
  have key : ∀ u v : Fin (2 * (m + 1)), ∀ w, σ u = w → σ v = w → u.val = v.val := by
    intro u v w hu hv
    rw [σ.injective (hu.trans hv.symm)]
  apply Fin.ext
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
  · have := key _ _ _ a c
    simp only [firstOfPair] at this; omega
  · have := key _ _ _ a d
    simp only [firstOfPair, secondOfPair] at this; omega
  · have := key _ _ _ a d
    simp only [firstOfPair, secondOfPair] at this; omega
  · have := key _ _ _ a c
    simp only [firstOfPair] at this; omega

open scoped Classical in
lemma ite_joined_sum {K : Type} [Field K] {m : ℕ} (σ : Equiv.Perm (Fin (2 * (m + 1)))) (c : K) :
    (if joined σ then c else 0) = ∑ i : Fin (m + 1), if Q i σ then c else 0 := by
  by_cases h : joined σ
  · obtain ⟨i, hi⟩ := h
    have hi' : Q i σ := hi
    rw [if_pos ⟨i, hi⟩, Finset.sum_eq_single i]
    · rw [if_pos hi']
    · intro j _ hj
      rw [if_neg (fun hq => hj (Q_unique hq hi'))]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hq' : ¬ Q i σ := fun hq => h ⟨i, hq⟩
    rw [if_neg hq']

open scoped Classical in
lemma prod_joined {K : Type} [Field K] {m : ℕ} (σ : Equiv.Perm (Fin (2 * (m + 1)))) (c : K) :
    (∏ i : Fin (m + 1), if Q i σ then c else 1) = if joined σ then c else 1 := by
  by_cases h : joined σ
  · obtain ⟨i, hi⟩ := h
    have hi' : Q i σ := hi
    rw [if_pos ⟨i, hi⟩, Finset.prod_eq_single i]
    · rw [if_pos hi']
    · intro j _ hj
      rw [if_neg (fun hq => hj (Q_unique hq hi'))]
    · simp
  · rw [if_neg h]
    apply Finset.prod_eq_one
    intro i _
    have hq' : ¬ Q i σ := fun hq => h ⟨i, hq⟩
    rw [if_neg hq']

def pairSwap {m : ℕ} (i j : Fin m) : Equiv.Perm (Fin (2 * m)) :=
  Equiv.swap (firstOfPair i) (firstOfPair j) * Equiv.swap (secondOfPair i) (secondOfPair j)

lemma first_inj {m : ℕ} {i j : Fin m} : firstOfPair i = firstOfPair j ↔ i = j := by
  simp only [firstOfPair, Fin.ext_iff]; omega

lemma second_inj {m : ℕ} {i j : Fin m} : secondOfPair i = secondOfPair j ↔ i = j := by
  simp only [secondOfPair, Fin.ext_iff]; omega

lemma first_ne_second {m : ℕ} (i j : Fin m) : firstOfPair i ≠ secondOfPair j := by
  simp only [firstOfPair, secondOfPair, ne_eq, Fin.ext_iff]; omega

lemma pairSwap_first {m : ℕ} (i j k : Fin m) :
    pairSwap i j (firstOfPair k) = firstOfPair (Equiv.swap i j k) := by
  unfold pairSwap
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (first_ne_second k i) (first_ne_second k j)]
  simp only [Equiv.swap_apply_def, first_inj]
  split_ifs <;> rfl

lemma pairSwap_second {m : ℕ} (i j k : Fin m) :
    pairSwap i j (secondOfPair k) = secondOfPair (Equiv.swap i j k) := by
  unfold pairSwap
  have : Equiv.swap (secondOfPair i) (secondOfPair j) (secondOfPair k) =
      secondOfPair (Equiv.swap i j k) := by
    simp only [Equiv.swap_apply_def, second_inj]
    split_ifs <;> rfl
  rw [Equiv.Perm.mul_apply, this,
    Equiv.swap_apply_of_ne_of_ne (first_ne_second i _).symm (first_ne_second j _).symm]

lemma pairSwap_sign {m : ℕ} (i j : Fin m) : Equiv.Perm.sign (pairSwap i j) = 1 := by
  unfold pairSwap
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap', Equiv.Perm.sign_swap']
  simp only [first_inj, second_inj]
  split_ifs <;> simp

lemma term_pairSwap {K : Type} [Field K] {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (σ : Equiv.Perm (Fin (2 * m))) (i j : Fin m) :
    term A (σ * pairSwap i j) = term A σ := by
  unfold term
  rw [Equiv.Perm.sign_mul, pairSwap_sign, mul_one]
  congr 1
  simp only [Equiv.Perm.mul_apply, pairSwap_first, pairSwap_second]
  exact Equiv.prod_comp (Equiv.swap i j) (fun k => A (σ (firstOfPair k)) (σ (secondOfPair k)))

open scoped Classical in
lemma sum_Q_last {K : Type} [Field K] {m : ℕ}
    (E : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) (i : Fin (m + 1)) :
    (∑ σ : Equiv.Perm (Fin (2 * (m + 1))), if Q i σ then term E σ else 0) =
    ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), if Q (Fin.last m) σ then term E σ else 0 := by
  rw [← Equiv.sum_comp (Equiv.mulRight (pairSwap i (Fin.last m)))]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Equiv.coe_mulRight, term_pairSwap]
  have : Q i (σ * pairSwap i (Fin.last m)) ↔ Q (Fin.last m) σ := by
    unfold Q
    simp only [Equiv.Perm.mul_apply, pairSwap_first, pairSwap_second, Equiv.swap_apply_left]
  simp only [this]

lemma term_split {K : Type} [Field K] {m : ℕ}
    (E : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    term E σ = ((Equiv.Perm.sign σ : ℤ) : K) *
      ((∏ i : Fin m, E (σ (oldIndex (firstOfPair i))) (σ (oldIndex (secondOfPair i)))) *
        E (σ (extraLeft m)) (σ (extraRight m))) := by
  unfold term
  rw [Fin.prod_univ_castSucc]
  rfl

def oldEmb (m : ℕ) : Fin (2 * m) ↪ Fin (2 * (m + 1)) :=
  ⟨oldIndex, fun i j h => by
    simp only [oldIndex, Fin.ext_iff] at h
    exact Fin.ext h⟩

lemma old_ne_left {m : ℕ} (i : Fin (2 * m)) : oldIndex i ≠ extraLeft m := by
  have := i.isLt
  simp only [oldIndex, extraLeft, ne_eq, Fin.ext_iff]; omega

lemma old_ne_right {m : ℕ} (i : Fin (2 * m)) : oldIndex i ≠ extraRight m := by
  have := i.isLt
  simp only [oldIndex, extraRight, ne_eq, Fin.ext_iff]; omega

lemma left_ne_right (m : ℕ) : extraLeft m ≠ extraRight m := by
  simp [extraRight, extraLeft, Fin.ext_iff]

lemma cases3 {m : ℕ} (j : Fin (2 * (m + 1))) :
    (∃ i, j = oldIndex i) ∨ j = extraLeft m ∨ j = extraRight m := by
  have := j.isLt
  by_cases h : j.val < 2 * m
  · exact Or.inl ⟨⟨j.val, h⟩, rfl⟩
  · by_cases h' : j.val = 2 * m
    · exact Or.inr (Or.inl (Fin.ext h'))
    · refine Or.inr (Or.inr (Fin.ext ?_))
      simp only [extraRight]; omega

lemma restrict_perm {m : ℕ} (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (hL : σ (extraLeft m) = extraLeft m) (hR : σ (extraRight m) = extraRight m) :
    ∃ τ : Equiv.Perm (Fin (2 * m)), τ.viaFintypeEmbedding (oldEmb m) = σ := by
  have h1 : ∀ i : Fin (2 * m), ∃ j : Fin (2 * m), σ (oldIndex i) = oldIndex j := by
    intro i
    rcases cases3 (σ (oldIndex i)) with h | h | h
    · exact h
    · exact absurd (σ.injective (h.trans hL.symm)) (old_ne_left i)
    · exact absurd (σ.injective (h.trans hR.symm)) (old_ne_right i)
  choose g hg using h1
  have hinj : Function.Injective g := by
    intro i j hij
    apply (oldEmb m).injective
    apply σ.injective
    show σ (oldIndex i) = σ (oldIndex j)
    rw [hg, hg, hij]
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), ?_⟩
  ext1 j
  rcases cases3 j with ⟨i, rfl⟩ | rfl | rfl
  · have := Equiv.Perm.viaFintypeEmbedding_apply_image
      (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)) (oldEmb m) i
    rw [hg]
    exact this
  · rw [hL]
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨i, hi⟩
    exact old_ne_left i hi
  · rw [hR]
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨i, hi⟩
    exact old_ne_right i hi

open scoped Classical in
lemma fixed_sum {K : Type} [Field K] {m : ℕ}
    (E : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (C : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hC : ∀ i j, E (oldIndex i) (oldIndex j) = C i j) :
    (∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
      if σ (extraLeft m) = extraLeft m ∧ σ (extraRight m) = extraRight m then term E σ else 0) =
    E (extraLeft m) (extraRight m) * pfSum m C := by
  unfold pfSum
  rw [Finset.mul_sum]
  symm
  have ho : ∀ (τ : Equiv.Perm (Fin (2 * m))) i,
      τ.viaFintypeEmbedding (oldEmb m) (oldIndex i) = oldIndex (τ i) := fun τ i =>
    Equiv.Perm.viaFintypeEmbedding_apply_image τ (oldEmb m) i
  have hL : ∀ (τ : Equiv.Perm (Fin (2 * m))),
      τ.viaFintypeEmbedding (oldEmb m) (extraLeft m) = extraLeft m := by
    intro τ
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨i, hi⟩
    exact old_ne_left i hi
  have hR : ∀ (τ : Equiv.Perm (Fin (2 * m))),
      τ.viaFintypeEmbedding (oldEmb m) (extraRight m) = extraRight m := by
    intro τ
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨i, hi⟩
    exact old_ne_right i hi
  refine Finset.sum_of_injOn (fun τ => τ.viaFintypeEmbedding (oldEmb m)) ?_ ?_ ?_ ?_
  · intro a _ b _ h
    ext1 i
    apply (oldEmb m).injective
    show oldIndex (a i) = oldIndex (b i)
    rw [← ho, ← ho]
    exact congrArg (fun s : Equiv.Perm (Fin (2 * (m + 1))) => s (oldIndex i)) h
  · intro a _
    simp
  · intro σ _ hσ
    rw [if_neg]
    rintro ⟨h1, h2⟩
    obtain ⟨τ, hτ⟩ := restrict_perm σ h1 h2
    exact hσ ⟨τ, by simp, hτ⟩
  · intro τ _
    rw [if_pos ⟨hL τ, hR τ⟩, term_split, hL, hR, Equiv.Perm.viaFintypeEmbedding_sign]
    simp only [ho, hC]
    unfold term
    ring

open scoped Classical in
lemma last_sum {K : Type} [Field K] {m : ℕ}
    (E : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (C : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hC : ∀ i j, E (oldIndex i) (oldIndex j) = C i j)
    (hs : E (extraRight m) (extraLeft m) = - E (extraLeft m) (extraRight m)) :
    (∑ σ : Equiv.Perm (Fin (2 * (m + 1))), if Q (Fin.last m) σ then term E σ else 0) =
    2 * (E (extraLeft m) (extraRight m) * pfSum m C) := by
  have h1 : ∀ σ : Equiv.Perm (Fin (2 * (m + 1))), (if Q (Fin.last m) σ then term E σ else 0) =
      (if σ (extraLeft m) = extraLeft m ∧ σ (extraRight m) = extraRight m then term E σ else 0) +
      (if σ (extraLeft m) = extraRight m ∧ σ (extraRight m) = extraLeft m then term E σ else 0) := by
    intro σ
    have hQ : Q (Fin.last m) σ ↔
      ((σ (extraLeft m) = extraLeft m ∧ σ (extraRight m) = extraRight m) ∨
       (σ (extraLeft m) = extraRight m ∧ σ (extraRight m) = extraLeft m)) := Iff.rfl
    rw [if_congr hQ rfl rfl]
    by_cases h : σ (extraLeft m) = extraLeft m ∧ σ (extraRight m) = extraRight m
    · have h' : ¬ (σ (extraLeft m) = extraRight m ∧ σ (extraRight m) = extraLeft m) := by
        rintro ⟨h2, _⟩
        exact left_ne_right m (h.1.symm.trans h2)
      rw [if_pos (Or.inl h), if_pos h, if_neg h', add_zero]
    · simp only [h, false_or, if_false, zero_add]
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_add_distrib,
    two_mul (E (extraLeft m) (extraRight m) * pfSum m C), ← fixed_sum E C hC]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (extraLeft m) (extraRight m)))]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  by_cases h : σ (extraLeft m) = extraLeft m ∧ σ (extraRight m) = extraRight m
  · rw [if_pos h, if_pos h.symm, term_split, term_split]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (old_ne_left _) (old_ne_right _), h.1, h.2, hs,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (left_ne_right m)]
    push_cast
    ring
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

open scoped Classical in
lemma joined_sum {K : Type} [Field K] {m : ℕ}
    (E : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (C : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hC : ∀ i j, E (oldIndex i) (oldIndex j) = C i j)
    (hs : E (extraRight m) (extraLeft m) = - E (extraLeft m) (extraRight m)) :
    (∑ σ : Equiv.Perm (Fin (2 * (m + 1))), if joined σ then term E σ else 0) =
    ((m : K) + 1) * (2 * (E (extraLeft m) (extraRight m) * pfSum m C)) := by
  rw [Finset.sum_congr rfl (fun σ _ => ite_joined_sum σ (term E σ)), Finset.sum_comm,
    Finset.sum_congr rfl (fun i _ => sum_Q_last E i)]
  rw [Finset.sum_const, last_sum E C hC hs]
  simp

lemma block_sum {K : Type} [Field K] {m : ℕ}
    (E : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (C : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hC : ∀ i j, E (oldIndex i) (oldIndex j) = C i j)
    (hs : E (extraRight m) (extraLeft m) = - E (extraLeft m) (extraRight m))
    (h1 : ∀ i, E (oldIndex i) (extraLeft m) = 0)
    (h3 : ∀ i, E (extraLeft m) (oldIndex i) = 0) :
    pfSum (m + 1) E =
    ((m : K) + 1) * (2 * (E (extraLeft m) (extraRight m) * pfSum m C)) := by
  classical
  rw [← joined_sum E C hC hs]
  unfold pfSum
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases h : joined σ
  · rw [if_pos h]
  · rw [if_neg h]
    unfold term
    obtain ⟨j, hj⟩ := σ.surjective (extraLeft m)
    have hjlt := j.isLt
    let i : Fin (m + 1) := ⟨j.val / 2, by omega⟩
    have hz : E (σ (firstOfPair i)) (σ (secondOfPair i)) = 0 := by
      by_cases hp : j.val % 2 = 0
      · have hji : firstOfPair i = j := by
          apply Fin.ext; simp only [firstOfPair, i]; omega
        have hj2 : σ (firstOfPair i) = extraLeft m := by rw [hji, hj]
        rcases cases3 (σ (secondOfPair i)) with ⟨k, hk⟩ | hk | hk
        · rw [hj2, hk, h3]
        · exact absurd (σ.injective (hj2.trans hk.symm)) (first_ne_second i i)
        · exact absurd ⟨i, Or.inl ⟨hj2, hk⟩⟩ h
      · have hji : secondOfPair i = j := by
          apply Fin.ext; simp only [secondOfPair, i]; omega
        have hj2 : σ (secondOfPair i) = extraLeft m := by rw [hji, hj]
        rcases cases3 (σ (firstOfPair i)) with ⟨k, hk⟩ | hk | hk
        · rw [hj2, hk, h1]
        · exact absurd (σ.injective (hk.trans hj2.symm)) (first_ne_second i i)
        · exact absurd ⟨i, Or.inr ⟨hk, hj2⟩⟩ h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

lemma vand_split {K : Type} [Field K] {m : ℕ} (z : Fin (2 * (m + 1)) → K) :
    vandermondeProduct z = vandermondeProduct (fun i => z (oldIndex i)) *
      (∏ i, (z (oldIndex i) - z (extraLeft m)) * (z (oldIndex i) - z (extraRight m))) *
      (z (extraLeft m) - z (extraRight m)) := by
  have e : ∀ {n : ℕ} (x : Fin n → K), vandermondeProduct x =
      ∏ i, ∏ j, if i < j then x i - x j else 1 := by
    intro n x
    unfold vandermondeProduct
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j; simp
  rw [e, e, prod_split]
  have oo : ∀ i j : Fin (2 * m), oldIndex i < oldIndex j ↔ i < j := fun i j => Iff.rfl
  have ol : ∀ i : Fin (2 * m), oldIndex i < extraLeft m := fun i => i.isLt
  have or' : ∀ i : Fin (2 * m), oldIndex i < extraRight m := fun i => Nat.lt_succ_of_lt i.isLt
  have lr : extraLeft m < extraRight m := Nat.lt_succ_self _
  simp only [prod_split, oo, ol, or', lr, if_true, lt_irrefl, if_false, (ol _).not_gt,
    (or' _).not_gt, lr.not_gt, Finset.prod_const_one, one_mul, mul_one, mul_assoc,
    Finset.prod_mul_distrib]

/-- bordered upper triangular matrix -/
def bord {K : Type} [Field K] {m : ℕ} (p c d : Fin (2 * m) → K) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := fun i j =>
  if hi : i.val < 2 * m then
    (if j.val = i.val then p ⟨i.val, hi⟩ else if j = extraLeft m then c ⟨i.val, hi⟩
      else if j = extraRight m then d ⟨i.val, hi⟩ else 0)
  else if i = j then 1 else 0

section
variable {K : Type} [Field K] {m : ℕ} (p c d : Fin (2 * m) → K)

lemma bord_oo (i j : Fin (2 * m)) :
    bord p c d (oldIndex i) (oldIndex j) = if i = j then p i else 0 := by
  have := i.isLt
  simp only [bord, old_ne_left, old_ne_right, if_false]
  simp [oldIndex, Fin.ext_iff, eq_comm]

lemma bord_ol (i : Fin (2 * m)) : bord p c d (oldIndex i) (extraLeft m) = c i := by
  have := i.isLt
  have h : 2 * m ≠ i.val := by omega
  simp [bord, oldIndex, extraLeft, h]

lemma bord_or (i : Fin (2 * m)) : bord p c d (oldIndex i) (extraRight m) = d i := by
  have := i.isLt
  have h : 2 * m + 1 ≠ i.val := by omega
  simp [bord, oldIndex, extraRight, extraLeft, h]

lemma bord_l (j) : bord p c d (extraLeft m) j = if extraLeft m = j then 1 else 0 := by
  simp [bord, extraLeft]

lemma bord_r (j) : bord p c d (extraRight m) j = if extraRight m = j then 1 else 0 := by
  simp [bord, extraRight]

lemma bord_det : (bord p c d).det = ∏ i, p i := by
  rw [Matrix.det_of_isUpperTriangular, prod_split]
  · simp [bord_oo, bord_l, bord_r]
  · intro i j hij
    have hij' : j < i := hij
    rcases cases3 i with ⟨i, rfl⟩ | rfl | rfl
    · rcases cases3 j with ⟨j, rfl⟩ | rfl | rfl
      · rw [bord_oo, if_neg]
        rintro rfl
        exact lt_irrefl _ hij'
      · exact absurd hij' (not_lt.mpr (le_of_lt (show oldIndex i < extraLeft m from i.isLt)))
      · exact absurd hij' (not_lt.mpr (le_of_lt
          (show oldIndex i < extraRight m from Nat.lt_succ_of_lt i.isLt)))
    · rw [bord_l, if_neg hij'.ne']
    · rw [bord_r, if_neg hij'.ne']

lemma congr_entry (E : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) (i j) :
    (bord p c d * E * (bord p c d).transpose) i j =
      ∑ l, bord p c d j l * (∑ k, bord p c d i k * E k l) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

lemma row_old (i : Fin (2 * m)) (f : Fin (2 * (m + 1)) → K) :
    ∑ k, bord p c d (oldIndex i) k * f k =
      p i * f (oldIndex i) + c i * f (extraLeft m) + d i * f (extraRight m) := by
  rw [sum_split]
  simp [bord_oo, bord_ol, bord_or]

lemma row_l (f : Fin (2 * (m + 1)) → K) :
    ∑ k, bord p c d (extraLeft m) k * f k = f (extraLeft m) := by
  simp [bord_l]

lemma row_r (f : Fin (2 * (m + 1)) → K) :
    ∑ k, bord p c d (extraRight m) k * f k = f (extraRight m) := by
  simp [bord_r]
end

open scoped Classical in
noncomputable def tweak {K : Type} [Field K] {m : ℕ} (z : Fin (2 * (m + 1)) → K) (s : K) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := fun i j =>
  (if (i = extraLeft m ∧ j = extraRight m) ∨ (i = extraRight m ∧ j = extraLeft m) then s else 1)
    * original z i j

open scoped Classical in
lemma term_tweak {K : Type} [Field K] {m : ℕ} (z : Fin (2 * (m + 1)) → K) (s : K)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    term (tweak z s) σ = (if joined σ then s else 1) * term (original z) σ := by
  have h : ∀ i : Fin (m + 1), tweak z s (σ (firstOfPair i)) (σ (secondOfPair i)) =
      (if Q i σ then s else 1) * original z (σ (firstOfPair i)) (σ (secondOfPair i)) := by
    intro i
    unfold tweak
    congr 1
    exact if_congr Iff.rfl rfl rfl
  rw [← prod_joined]
  unfold term
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_mul_distrib]
  ring

noncomputable def mix {K : Type} [Field K] {m : ℕ} (z : Fin (2 * (m + 1)) → K) (t : K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K := fun i j =>
  scaled (fun i => z (oldIndex i)) (z (extraLeft m)) (z (extraRight m)) i j
      + t * (OMA.S_mo_467010_c2.midpoint (fun i => z (oldIndex i)) (z (extraLeft m))
          (z (extraRight m)) i j
        - scaled (fun i => z (oldIndex i)) (z (extraLeft m)) (z (extraRight m)) i j)

lemma key {K : Type} [Field K] [CharZero K] (m : ℕ)
    (z : Fin (2 * (m + 1)) → K) (hz : Function.Injective z) (t : K) :
    pfaffian m (mix z t) *
      vandermondeProduct (fun i => z (oldIndex i)) = matchingSum z t := by
  classical
  have hab : z (extraLeft m) - z (extraRight m) ≠ 0 :=
    sub_ne_zero.mpr (fun h => left_ne_right m (hz h))
  have hxa : ∀ i, z (oldIndex i) - z (extraLeft m) ≠ 0 := fun i =>
    sub_ne_zero.mpr (fun h => old_ne_left i (hz h))
  have hxb : ∀ i, z (oldIndex i) - z (extraRight m) ≠ 0 := fun i =>
    sub_ne_zero.mpr (fun h => old_ne_right i (hz h))
  have hxx : ∀ i j : Fin (2 * m), i ≠ j → z (oldIndex i) - z (oldIndex j) ≠ 0 := fun i j hij =>
    sub_ne_zero.mpr (fun h => hij ((oldEmb m).injective (hz h)))
  have hm1 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hfac : (m.factorial : K) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hms : matchingSum z t =
      (∑ σ : Equiv.Perm (Fin (2 * (m + 1))), (if joined σ then 1 else t / 2) * term (original z) σ) /
        ((2 : K) ^ (m + 1) * ((m + 1).factorial : K)) * vandermondeProduct z := by
    rfl
  have hpf : ∀ C' : Matrix (Fin (2 * m)) (Fin (2 * m)) K,
      pfaffian m C' = pfSum m C' / ((2 : K) ^ m * (m.factorial : K)) := fun _ => rfl
  rw [hms, hpf, vand_split z, Nat.factorial_succ]
  set P0 : K := ∏ i, (z (oldIndex i) - z (extraLeft m)) * (z (oldIndex i) - z (extraRight m))
    with hP0
  set V : K := vandermondeProduct (fun i => z (oldIndex i)) with hV
  have hoo : ∀ i j : Fin (2 * m), oldIndex i = oldIndex j ↔ i = j := fun i j =>
    (oldEmb m).injective.eq_iff
  by_cases ht : t = 0
  · subst ht
    have hJ := joined_sum (original z) (original (fun i => z (oldIndex i)))
      (by intro i j; simp only [original, hoo])
      (by
        simp only [original, left_ne_right m, (left_ne_right m).symm, if_false]
        rw [← neg_sub, inv_neg])
    have hsum : (∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
        (if joined σ then 1 else (0 : K) / 2) * term (original z) σ) =
        ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), if joined σ then term (original z) σ else 0 := by
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      split_ifs <;> simp
    have hL : original z (extraLeft m) (extraRight m) =
        (z (extraLeft m) - z (extraRight m))⁻¹ := by
      simp only [original, left_ne_right m, if_false]
    have hC := pfSum_congr m (original (fun i => z (oldIndex i)))
      (Matrix.diagonal (fun i => (z (oldIndex i) - z (extraLeft m)) *
        (z (oldIndex i) - z (extraRight m))))
    have hM : (Matrix.diagonal (fun i => (z (oldIndex i) - z (extraLeft m)) *
        (z (oldIndex i) - z (extraRight m))) * original (fun i => z (oldIndex i)) *
        (Matrix.diagonal (fun i => (z (oldIndex i) - z (extraLeft m)) *
        (z (oldIndex i) - z (extraRight m)))).transpose) = mix z 0 := by
      ext i j
      rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [original, scaled, mix]
      split_ifs
      · simp
      · rw [div_eq_mul_inv]; ring
    rw [hM, Matrix.det_diagonal, ← hP0] at hC
    rw [hC, hsum, hJ, hL, pow_succ]
    push_cast
    field_simp
  · have hsum : (∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
        (if joined σ then 1 else t / 2) * term (original z) σ) =
        t / 2 * pfSum (m + 1) (tweak z (2 / t)) := by
      unfold pfSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [term_tweak]
      split_ifs
      · field_simp
      · ring
    have too : ∀ i j, tweak z (2 / t) (oldIndex i) (oldIndex j) =
        if i = j then 0 else (z (oldIndex i) - z (oldIndex j))⁻¹ := by
      intro i j
      simp [tweak, original, old_ne_left, old_ne_right, hoo]
    have tol : ∀ i, tweak z (2 / t) (oldIndex i) (extraLeft m) =
        (z (oldIndex i) - z (extraLeft m))⁻¹ := by
      intro i
      simp [tweak, original, old_ne_left, old_ne_right]
    have tor : ∀ i, tweak z (2 / t) (oldIndex i) (extraRight m) =
        (z (oldIndex i) - z (extraRight m))⁻¹ := by
      intro i
      simp [tweak, original, old_ne_left, old_ne_right]
    have tlo : ∀ i, tweak z (2 / t) (extraLeft m) (oldIndex i) =
        -(z (oldIndex i) - z (extraLeft m))⁻¹ := by
      intro i
      simp only [tweak, original, old_ne_left, old_ne_right, (old_ne_left i).symm, if_false,
        and_false, or_false, one_mul]
      rw [← neg_sub, inv_neg]
    have tro : ∀ i, tweak z (2 / t) (extraRight m) (oldIndex i) =
        -(z (oldIndex i) - z (extraRight m))⁻¹ := by
      intro i
      simp only [tweak, original, old_ne_left, old_ne_right, (old_ne_right i).symm, if_false,
        and_false, or_false, one_mul]
      rw [← neg_sub, inv_neg]
    have tll : tweak z (2 / t) (extraLeft m) (extraLeft m) = 0 := by
      simp [tweak, original]
    have trr : tweak z (2 / t) (extraRight m) (extraRight m) = 0 := by
      simp [tweak, original]
    have tlr : tweak z (2 / t) (extraLeft m) (extraRight m) =
        2 / t * (z (extraLeft m) - z (extraRight m))⁻¹ := by
      simp [tweak, original, left_ne_right m]
    have trl : tweak z (2 / t) (extraRight m) (extraLeft m) =
        -(2 / t * (z (extraLeft m) - z (extraRight m))⁻¹) := by
      simp only [tweak, original, (left_ne_right m).symm, if_false, and_self, or_true, if_true]
      rw [← neg_sub (z (extraLeft m)), inv_neg, mul_neg]
    let p : Fin (2 * m) → K := fun i =>
      (z (oldIndex i) - z (extraLeft m)) * (z (oldIndex i) - z (extraRight m))
    let c : Fin (2 * m) → K := fun i =>
      -(z (oldIndex i) - z (extraLeft m)) * (t / 2 * (z (extraLeft m) - z (extraRight m)))
    let d : Fin (2 * m) → K := fun i =>
      (z (oldIndex i) - z (extraRight m)) * (t / 2 * (z (extraLeft m) - z (extraRight m)))
    have hG := pfSum_congr (m + 1) (tweak z (2 / t)) (bord p c d)
    rw [bord_det] at hG
    have rL : ∀ i, p i * (z (oldIndex i) - z (extraLeft m))⁻¹ + c i * 0 +
        d i * -(2 / t * (z (extraLeft m) - z (extraRight m))⁻¹) = 0 := by
      intro i
      have := hxa i
      simp only [p, c, d]
      field_simp
      ring
    have rR : ∀ i, p i * (z (oldIndex i) - z (extraRight m))⁻¹ +
        c i * (2 / t * (z (extraLeft m) - z (extraRight m))⁻¹) + d i * 0 = 0 := by
      intro i
      have := hxb i
      simp only [p, c, d]
      field_simp
      ring
    have hB := block_sum (bord p c d * tweak z (2 / t) * (bord p c d).transpose) (mix z t)
      (by
        intro i j
        rw [congr_entry, row_old, row_old, row_old, row_old, too, tol, tor, tll, trr, tlr, trl,
          tlo, tro, rL, rR]
        have h1 := hxa i
        have h2 := hxb i
        have h3 := hxa j
        have h4 := hxb j
        simp only [mix, scaled, OMA.S_mo_467010_c2.midpoint, p, c, d]
        by_cases hij : i = j
        · subst hij
          simp only [if_true]
          field_simp
          ring
        · have h5 := hxx i j hij
          simp only [hij, if_false]
          field_simp
          ring)
      (by
        rw [congr_entry, congr_entry, row_l, row_r, row_r, row_l, tlr, trl])
      (by
        intro i
        rw [congr_entry, row_l, row_old, tol, tll, trl, rL])
      (by
        intro i
        rw [congr_entry, row_old, row_l, row_l, row_l, tlo, tll, tlr]
        have h1 := hxa i
        simp only [p, c, d]
        field_simp
        ring)
    rw [congr_entry, row_r, row_l, tlr, hG] at hB
    have hpP : ∏ i, p i = P0 := rfl
    rw [hpP] at hB
    rw [hsum]
    push_cast
    have e1 : ∀ N : K, t / 2 * pfSum (m + 1) (tweak z (2 / t)) / N *
        (V * P0 * (z (extraLeft m) - z (extraRight m))) =
        t / 2 * (P0 * pfSum (m + 1) (tweak z (2 / t))) / N *
        (V * (z (extraLeft m) - z (extraRight m))) := by
      intro N; ring
    rw [e1, hB, pow_succ]
    field_simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_467010_c2.main := by
  intro K _ _ m hm z hz x a b B C
  have hk := OMA_Helpers.key m z hz
  have h0 : pfaffian m C * vandermondeProduct x = matchingSum z 0 := by
    have e : OMA_Helpers.mix z 0 = C := by
      funext i j
      show C i j + 0 * (B i j - C i j) = C i j
      ring
    rw [← hk 0, e]
  have h1 : pfaffian m B * vandermondeProduct x = matchingSum z 1 := by
    have e : OMA_Helpers.mix z 1 = B := by
      funext i j
      show C i j + 1 * (B i j - C i j) = B i j
      ring
    rw [← hk 1, e]
  have h2 : pfaffian (m + 1) (original z) * vandermondeProduct z = matchingSum z 2 := by
    unfold matchingSum pfaffian
    have h22 : (2 : K) / 2 = 1 := div_self two_ne_zero
    simp only [h22, ite_self, one_mul]
  have h3 : matchingSum z 2 = 2 * matchingSum z 1 - matchingSum z 0 := by
    unfold matchingSum
    have : ∀ S0 S1 S2 N V : K, S2 = 2 * S1 - S0 →
        S2 / N * V = 2 * (S1 / N * V) - S0 / N * V := by
      intro S0 S1 S2 N V h
      rw [h]; ring
    apply this
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have h22 : (2 : K) / 2 = 1 := div_self two_ne_zero
    split_ifs
    · ring
    · rw [h22]
      have h23 : (2 : K) * (1 / 2) = 1 := by rw [mul_one_div, h22]
      rw [← mul_assoc, ← mul_assoc, h23]; ring
  refine ⟨hk, h0, h1, h2, ?_⟩
  rw [h2, h3, ← h1, ← h0]
  ring
