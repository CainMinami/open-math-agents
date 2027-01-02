-- Credit: @CainMinami
import OMAReductions.R_mo_385398_R1_H2_R1

open Finset

namespace OMA.Proof_mo_385398_R1_H2_R1_H1

private def rank (A : Finset ℕ) (a : ℕ) : ℕ :=
  (A.filter (· < a)).card

private def F : ℕ → Finset ℕ → Finset ℕ → ℤ :=
  Nat.rec (motive := fun _ => Finset ℕ → Finset ℕ → ℤ)
    (fun _ _ => 1)
    (fun _ f A B =>
      let u := ∑ a ∈ A, a
      let v := ∑ b ∈ B, b
      let h := u - v
      if u < v then 0 else
        ∑ a ∈ A, ∑ b ∈ B,
          if h ≤ a ∧ a ≤ b + h then
            (-1 : ℤ) ^ (h + rank A a + rank B b) * (a.choose h : ℤ) *
              f (A.erase a) (B.erase b)
          else 0)

private def liftSucc {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, p)

private theorem liftSucc_zero {n : ℕ} (p : Equiv.Perm (Fin n)) :
    liftSucc p 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero 0 p

private theorem liftSucc_succ {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    liftSucc p i.succ = (p i).succ := by
  simp [liftSucc, Equiv.Perm.decomposeFin_symm_apply_succ]

private theorem liftSucc_one {n : ℕ} :
    liftSucc (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [liftSucc_zero]
  · intro j; simp [liftSucc_succ]

private theorem liftSucc_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    liftSucc (p * q) = liftSucc p * liftSucc q := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [liftSucc_zero]
  · intro j; simp [liftSucc_succ]

private theorem liftSucc_swap {n : ℕ} (i j : Fin n) :
    liftSucc (Equiv.swap i j) = Equiv.swap i.succ j.succ := by
  ext x
  refine Fin.cases ?_ ?_ x
  · rw [liftSucc_zero,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
  · intro y
    rw [liftSucc_succ]
    by_cases h1 : y = i
    · subst h1; simp
    · by_cases h2 : y = j
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => h1 (Fin.succ_injective _ h))
            (fun h => h2 (Fin.succ_injective _ h))]

private theorem sign_liftSucc {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftSucc p) = Equiv.Perm.sign p := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => simp [liftSucc_one]
  | swap_mul f x y hxy ih =>
    rw [liftSucc_mul, liftSucc_swap, map_mul, map_mul, ih,
      Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap ((Fin.succ_injective _).ne hxy)]

private def consPerm {n : ℕ} (k : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  k.cycleRange⁻¹ * liftSucc p

private theorem consPerm_zero {n : ℕ} (k : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    consPerm k p 0 = k := by
  simp [consPerm, liftSucc_zero, Equiv.Perm.inv_def, Fin.cycleRange_symm_zero]

private theorem consPerm_succ {n : ℕ} (k : Fin (n + 1)) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    consPerm k p i.succ = k.succAbove (p i) := by
  simp [consPerm, liftSucc_succ, Equiv.Perm.inv_def, Fin.cycleRange_symm_succ]

private theorem sign_consPerm {n : ℕ} (k : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (consPerm k p) : ℤ) = (-1 : ℤ) ^ (k : ℕ) * (Equiv.Perm.sign p : ℤ) := by
  rw [consPerm, map_mul, Equiv.Perm.sign_inv, Fin.sign_cycleRange, sign_liftSucc]
  simp [Units.val_mul, Units.val_pow_eq_pow_val]

private def consPermEquiv {n : ℕ} :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun kp := consPerm kp.1 kp.2
  invFun p := (p 0, (Equiv.Perm.decomposeFin ((p 0).cycleRange * p)).2)
  left_inv := by
    rintro ⟨k, p⟩
    apply Prod.ext
    · exact consPerm_zero k p
    · dsimp only
      rw [consPerm_zero, consPerm, ← mul_assoc, mul_inv_cancel, one_mul, liftSucc,
        Equiv.apply_symm_apply]
  right_inv := by
    intro p
    dsimp only [consPerm, liftSucc]
    set q := (p 0).cycleRange * p
    have hq0 : q 0 = 0 := by
      change (p 0).cycleRange (p 0) = 0
      exact Fin.cycleRange_self (p 0)
    have hfst : (Equiv.Perm.decomposeFin q).1 = 0 := by
      have h := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin q).1 (Equiv.Perm.decomposeFin q).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
      exact h.symm.trans hq0
    have hdec : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin q).2) = q := by
      rw [← hfst, Prod.mk.eta, Equiv.symm_apply_apply]
    rw [hdec]
    simp [q, ← mul_assoc]

private theorem orderEmbOfFin_range (d : ℕ) (i : Fin d) :
    (Finset.range d).orderEmbOfFin (Finset.card_range d) i = (i : ℕ) := by
  have h : (fun j : Fin d => (j : ℕ)) = (Finset.range d).orderEmbOfFin (Finset.card_range d) :=
    Finset.orderEmbOfFin_unique (Finset.card_range d)
      (fun j => Finset.mem_range.mpr j.isLt)
      (fun _ _ hab => hab)
  exact (congrFun h i).symm

private theorem rank_orderEmbOfFin {n : ℕ} {A : Finset ℕ} (hA : A.card = n) (k : Fin n) :
    rank A (A.orderEmbOfFin hA k) = (k : ℕ) := by
  unfold rank
  have hfilt : A.filter (· < A.orderEmbOfFin hA k) =
      (Finset.Iio k).image (A.orderEmbOfFin hA) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      rw [← Finset.image_orderEmbOfFin_univ A hA] at hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact ⟨j, (A.orderEmbOfFin hA).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hlt, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem A hA j, (A.orderEmbOfFin hA).lt_iff_lt.mpr hlt⟩
  rw [hfilt, Finset.card_image_of_injective _ (A.orderEmbOfFin hA).injective, Fin.card_Iio]

private theorem orderEmbOfFin_erase {n : ℕ} {A : Finset ℕ} (hA : A.card = n + 1)
    (k : Fin (n + 1)) (hA' : (A.erase (A.orderEmbOfFin hA k)).card = n) (i : Fin n) :
    (A.erase (A.orderEmbOfFin hA k)).orderEmbOfFin hA' i = A.orderEmbOfFin hA (k.succAbove i) := by
  have h : (fun j : Fin n => A.orderEmbOfFin hA (k.succAbove j)) =
      (A.erase (A.orderEmbOfFin hA k)).orderEmbOfFin hA' :=
    Finset.orderEmbOfFin_unique hA'
      (fun j => Finset.mem_erase.mpr
        ⟨(A.orderEmbOfFin hA).injective.ne (Fin.succAbove_ne k j),
          Finset.orderEmbOfFin_mem A hA _⟩)
      ((A.orderEmbOfFin hA).strictMono.comp (Fin.succAboveOrderEmb k).strictMono)
  exact (congrFun h i).symm

private theorem sum_orderEmbOfFin {α : Type*} [AddCommMonoid α] {n : ℕ} {A : Finset ℕ}
    (hA : A.card = n) (f : ℕ → α) :
    (∑ k : Fin n, f (A.orderEmbOfFin hA k)) = ∑ a ∈ A, f a := by
  have hi := Finset.sum_image (f := f) (s := (Finset.univ : Finset (Fin n)))
    (g := (A.orderEmbOfFin hA : Fin n → ℕ)) (A.orderEmbOfFin hA).injective.injOn
  rw [Finset.image_orderEmbOfFin_univ] at hi
  exact hi.symm

private theorem sum_orderEmbOfFin_perm {n : ℕ} {A : Finset ℕ} (hA : A.card = n)
    (p : Equiv.Perm (Fin n)) :
    (∑ j : Fin n, A.orderEmbOfFin hA (p j)) = ∑ a ∈ A, a := by
  rw [Equiv.sum_comp p (fun j => A.orderEmbOfFin hA j)]
  exact sum_orderEmbOfFin hA id

private def carry {n : ℕ} (P Q : Fin n → ℕ) (i : Fin n) : ℕ :=
  (∑ j ∈ Finset.Ici i, P j) - ∑ j ∈ Finset.Ici i, Q j

private def nextH {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : ℕ :=
  if hi : (i : ℕ) + 1 < n then h ⟨(i : ℕ) + 1, hi⟩ else 0

private def Good {n : ℕ} (P Q : Fin n → ℕ) : Prop :=
  (∀ i, carry P Q i ≤ P i) ∧ (∀ i, P i - carry P Q i + nextH (carry P Q) i = Q i)

private instance {n : ℕ} (P Q : Fin n → ℕ) : Decidable (Good P Q) :=
  inferInstanceAs (Decidable ((∀ i, carry P Q i ≤ P i) ∧
    (∀ i, P i - carry P Q i + nextH (carry P Q) i = Q i)))

private theorem Ici_zero_eq_univ {n : ℕ} :
    Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by
  ext x
  simp

private theorem sum_Ici_succ {n : ℕ} (f : Fin (n + 1) → ℕ) (i : Fin n) :
    (∑ j ∈ Finset.Ici i.succ, f j) = ∑ j ∈ Finset.Ici i, f j.succ := by
  have hIci : Finset.Ici i.succ = (Finset.Ici i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp
    · intro y
      simp [Fin.succ_le_succ_iff]
  rw [hIci, Finset.sum_image (Fin.succ_injective _).injOn]

private theorem carry_succ {n : ℕ} (P Q : Fin (n + 1) → ℕ) (i : Fin n) :
    carry P Q i.succ = carry (P ∘ Fin.succ) (Q ∘ Fin.succ) i := by
  unfold carry
  rw [sum_Ici_succ, sum_Ici_succ]
  rfl

private theorem carry_comp_succ {n : ℕ} (P Q : Fin (n + 1) → ℕ) :
    carry P Q ∘ Fin.succ = carry (P ∘ Fin.succ) (Q ∘ Fin.succ) :=
  funext (carry_succ P Q)

private theorem nextH_succ {n : ℕ} (h : Fin (n + 1) → ℕ) (i : Fin n) :
    nextH h i.succ = nextH (h ∘ Fin.succ) i := by
  unfold nextH
  simp only [Fin.val_succ, add_lt_add_iff_right]
  split_ifs with hi
  · rfl
  · rfl

private theorem nextH_last {n : ℕ} (h : Fin (n + 1) → ℕ) :
    nextH h (Fin.last n) = 0 := by
  unfold nextH
  simp

private theorem nextH_castSucc {n : ℕ} (h : Fin (n + 1) → ℕ) (i : Fin n) :
    nextH h i.castSucc = h i.succ := by
  unfold nextH
  have hi : (i.castSucc : ℕ) + 1 < n + 1 := by
    simp only [Fin.val_castSucc]
    omega
  rw [dif_pos hi]
  rfl

private theorem nextH_eq_snoc {n : ℕ} (h : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    nextH h i = Fin.snoc (α := fun _ => ℕ) (fun j : Fin n => h j.succ) 0 i := by
  refine Fin.lastCases ?_ ?_ i
  · rw [nextH_last, Fin.snoc_last]
  · intro j
    rw [nextH_castSucc, Fin.snoc_castSucc]

private theorem balance {n : ℕ} (P Q : Fin n → ℕ) (hG : Good P Q) (i : Fin n) :
    carry P Q i + ∑ j ∈ Finset.Ici i, Q j = ∑ j ∈ Finset.Ici i, P j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.reverseInduction with
    | last =>
      have hl : Finset.Ici (Fin.last m) = {Fin.last m} := by
        ext j
        rw [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
        omega
      rw [hl, Finset.sum_singleton, Finset.sum_singleton]
      have h1 := hG.1 (Fin.last m)
      have h2 := hG.2 (Fin.last m)
      rw [nextH_last] at h2
      omega
    | cast j ih =>
      have hs : Finset.Ici j.castSucc = insert j.castSucc (Finset.Ici j.succ) := by
        ext x
        rw [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ici, Fin.le_def, Fin.ext_iff,
          Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega
      have hn : j.castSucc ∉ Finset.Ici j.succ := by
        rw [Finset.mem_Ici, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hs, Finset.sum_insert hn, Finset.sum_insert hn]
      have h1 := hG.1 j.castSucc
      have h2 := hG.2 j.castSucc
      rw [nextH_castSucc] at h2
      omega

private theorem Good_succ_iff {n : ℕ} (P Q : Fin (n + 1) → ℕ) :
    Good P Q ↔
      (∑ j, Q j ≤ ∑ j, P j) ∧ carry P Q 0 ≤ P 0 ∧ P 0 ≤ Q 0 + carry P Q 0 ∧
        Good (P ∘ Fin.succ) (Q ∘ Fin.succ) := by
  constructor
  · intro hG
    have hbal := balance P Q hG 0
    rw [Ici_zero_eq_univ] at hbal
    have h0 := hG.1 0
    have hq0 := hG.2 0
    refine ⟨by omega, h0, by omega, ?_, ?_⟩
    · intro i
      rw [← carry_succ]
      exact hG.1 i.succ
    · intro i
      rw [← carry_succ, ← carry_comp_succ, ← nextH_succ]
      exact hG.2 i.succ
  · rintro ⟨huv, h0, _, hG'⟩
    constructor
    · intro i
      refine Fin.cases h0 (fun j => ?_) i
      rw [carry_succ]
      exact hG'.1 j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hc0 : carry P Q 0 = (∑ j, P j) - ∑ j, Q j := by
          unfold carry
          rw [Ici_zero_eq_univ]
        cases n with
        | zero =>
          have hnext : nextH (carry P Q) 0 = 0 := nextH_last (carry P Q)
          rw [Fin.sum_univ_one, Fin.sum_univ_one] at hc0 huv
          rw [hnext]
          omega
        | succ m =>
          have hbal' := balance (P ∘ Fin.succ) (Q ∘ Fin.succ) hG' 0
          rw [Ici_zero_eq_univ] at hbal'
          have hnext : nextH (carry P Q) 0 = carry (P ∘ Fin.succ) (Q ∘ Fin.succ) 0 := by
            have h0c : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
            rw [h0c, nextH_castSucc, carry_succ]
          have hP_split : (∑ j : Fin (m + 2), P j) = P 0 + ∑ j : Fin (m + 1), P j.succ :=
            Fin.sum_univ_succ P
          have hQ_split : (∑ j : Fin (m + 2), Q j) = Q 0 + ∑ j : Fin (m + 1), Q j.succ :=
            Fin.sum_univ_succ Q
          rw [hP_split, hQ_split] at hc0 huv
          rw [hnext]
          change carry (P ∘ Fin.succ) (Q ∘ Fin.succ) 0 + ∑ j : Fin (m + 1), Q j.succ =
            ∑ j : Fin (m + 1), P j.succ at hbal'
          omega
      · rw [carry_succ, nextH_succ, carry_comp_succ]
        exact hG'.2 j

private def G (n : ℕ) (A B : Finset ℕ) (hA : A.card = n) (hB : B.card = n) : ℤ :=
  let eA := A.orderEmbOfFin hA
  let eB := B.orderEmbOfFin hB
  ∑ p : Equiv.Perm (Fin n), (p.sign : ℤ) * ∑ q : Equiv.Perm (Fin n),
    let P : Fin n → ℕ := fun i => eA (p i)
    let Q : Fin n → ℕ := fun i => eB (q i)
    if Good P Q then
      (∏ i, (-1 : ℤ) ^ carry P Q i * ((P i).choose (carry P Q i) : ℤ)) * (q.sign : ℤ)
    else 0

private theorem G_eq_F (n : ℕ) :
    ∀ (A B : Finset ℕ) (hA : A.card = n) (hB : B.card = n),
      G n A B hA hB = F n A B := by
  induction n with
  | zero =>
    intro A B hA hB
    simp [G, F, Good]
  | succ m ih =>
    intro A B hA hB
    let eA := A.orderEmbOfFin hA
    let eB := B.orderEmbOfFin hB
    let u := ∑ a ∈ A, a
    let v := ∑ b ∈ B, b
    let h₀ := u - v
    change G (m + 1) A B hA hB =
      if u < v then 0 else
        ∑ a ∈ A, ∑ b ∈ B,
          if h₀ ≤ a ∧ a ≤ b + h₀ then
            (-1 : ℤ) ^ (h₀ + rank A a + rank B b) * (a.choose h₀ : ℤ) *
              F m (A.erase a) (B.erase b)
          else 0
    have hP_sum (p : Equiv.Perm (Fin (m + 1))) :
        (∑ j : Fin (m + 1), eA (p j)) = u := sum_orderEmbOfFin_perm hA p
    have hQ_sum (q : Equiv.Perm (Fin (m + 1))) :
        (∑ j : Fin (m + 1), eB (q j)) = v := sum_orderEmbOfFin_perm hB q
    have hc0 (p q : Equiv.Perm (Fin (m + 1))) :
        carry (fun i => eA (p i)) (fun i => eB (q i)) 0 = h₀ := by
      unfold carry
      rw [Ici_zero_eq_univ, hP_sum, hQ_sum]
    by_cases huv : u < v
    · rw [if_pos huv]
      unfold G
      apply Finset.sum_eq_zero
      intro p _
      rw [Finset.sum_eq_zero]
      · simp
      · intro q _
        apply if_neg
        intro hG
        have hle := ((Good_succ_iff _ _).mp hG).1
        rw [hP_sum, hQ_sum] at hle
        omega
    · rw [if_neg huv]
      have hvu : v ≤ u := Nat.le_of_not_lt huv
      rw [G, ← Equiv.sum_comp consPermEquiv]
      simp_rw [← Equiv.sum_comp consPermEquiv]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [← sum_orderEmbOfFin hA]
      apply Finset.sum_congr rfl
      intro k _
      rw [← sum_orderEmbOfFin hB]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      let a := eA k
      let b := eB l
      have ha_mem : a ∈ A := Finset.orderEmbOfFin_mem A hA k
      have hb_mem : b ∈ B := Finset.orderEmbOfFin_mem B hB l
      have hA' : (A.erase a).card = m := by
        rw [Finset.card_erase_of_mem ha_mem, hA]; rfl
      have hB' : (B.erase b).card = m := by
        rw [Finset.card_erase_of_mem hb_mem, hB]; rfl
      have hfactor :
          (∑ p' : Equiv.Perm (Fin m), ∑ q' : Equiv.Perm (Fin m),
            ((consPermEquiv (k, p')).sign : ℤ) *
              if Good (fun i => eA (consPermEquiv (k, p') i))
                  (fun i => eB (consPermEquiv (l, q') i)) then
                (∏ i, (-1 : ℤ) ^ carry (fun j => eA (consPermEquiv (k, p') j))
                    (fun j => eB (consPermEquiv (l, q') j)) i *
                  ((eA (consPermEquiv (k, p') i)).choose
                    (carry (fun j => eA (consPermEquiv (k, p') j))
                      (fun j => eB (consPermEquiv (l, q') j)) i) : ℤ)) *
                  ((consPermEquiv (l, q')).sign : ℤ)
              else 0) =
          (if h₀ ≤ a ∧ a ≤ b + h₀ then
            (-1 : ℤ) ^ (h₀ + rank A a + rank B b) * (a.choose h₀ : ℤ) *
              G m (A.erase a) (B.erase b) hA' hB'
          else 0) := by
        by_cases hcond : h₀ ≤ a ∧ a ≤ b + h₀
        · rw [if_pos hcond, G, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p' _
          rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q' _
          let p := consPerm k p'
          let q := consPerm l q'
          let P : Fin (m + 1) → ℕ := fun i => eA (p i)
          let Q : Fin (m + 1) → ℕ := fun i => eB (q i)
          let P' : Fin m → ℕ := fun i => (A.erase a).orderEmbOfFin hA' (p' i)
          let Q' : Fin m → ℕ := fun i => (B.erase b).orderEmbOfFin hB' (q' i)
          have hP0 : P 0 = a := by simp [P, p, consPerm_zero, a]
          have hQ0 : Q 0 = b := by simp [Q, q, consPerm_zero, b]
          have hPs : P ∘ Fin.succ = P' := by
            funext i
            simp only [Function.comp_apply, P, P', p, consPerm_succ]
            exact (orderEmbOfFin_erase hA k hA' (p' i)).symm
          have hQs : Q ∘ Fin.succ = Q' := by
            funext i
            simp only [Function.comp_apply, Q, Q', q, consPerm_succ]
            exact (orderEmbOfFin_erase hB l hB' (q' i)).symm
          have hGood_iff : Good P Q ↔ Good P' Q' := by
            rw [Good_succ_iff, hP_sum, hQ_sum, hc0, hP0, hQ0, hPs, hQs]
            exact ⟨fun h => h.2.2.2, fun h => ⟨hvu, hcond.1, hcond.2, h⟩⟩
          change (p.sign : ℤ) * (if Good P Q then
              (∏ i, (-1 : ℤ) ^ carry P Q i * ((P i).choose (carry P Q i) : ℤ)) * (q.sign : ℤ)
            else 0) =
            (p'.sign : ℤ) * (((-1 : ℤ) ^ (h₀ + rank A a + rank B b) * (a.choose h₀ : ℤ)) *
              if Good P' Q' then
                (∏ i, (-1 : ℤ) ^ carry P' Q' i * ((P' i).choose (carry P' Q' i) : ℤ)) * (q'.sign : ℤ)
              else 0)
          by_cases hG' : Good P' Q'
          · rw [if_pos (hGood_iff.mpr hG'), if_pos hG']
            rw [Fin.prod_univ_succ]
            have hprod :
                (∏ i : Fin m, (-1 : ℤ) ^ carry P Q i.succ *
                  ((P i.succ).choose (carry P Q i.succ) : ℤ)) =
                (∏ i : Fin m, (-1 : ℤ) ^ carry P' Q' i *
                  ((P' i).choose (carry P' Q' i) : ℤ)) := by
              apply Finset.prod_congr rfl
              intro i _
              rw [carry_succ, hPs, hQs, ← congrFun hPs i]; rfl
            rw [hprod, hc0, hP0, sign_consPerm, sign_consPerm,
              rank_orderEmbOfFin hA k, rank_orderEmbOfFin hB l, pow_add, pow_add]
            ring
          · rw [if_neg (mt hGood_iff.mp hG'), if_neg hG']
            simp
        · rw [if_neg hcond]
          apply Finset.sum_eq_zero
          intro p' _
          apply Finset.sum_eq_zero
          intro q' _
          let p := consPerm k p'
          let q := consPerm l q'
          have hP0 : eA (p 0) = a := by simp [p, consPerm_zero, a]
          have hQ0 : eB (q 0) = b := by simp [q, consPerm_zero, b]
          have hnot : ¬ Good (fun i => eA (p i)) (fun i => eB (q i)) := by
            intro hG
            have h := (Good_succ_iff _ _).mp hG
            rw [hc0, hP0, hQ0] at h
            exact hcond ⟨h.2.1, h.2.2.1⟩
          change (p.sign : ℤ) * (if Good (fun i => eA (p i)) (fun i => eB (q i)) then _ else 0) = 0
          rw [if_neg hnot, mul_zero]
      rw [hfactor, ih (A.erase a) (B.erase b) hA' hB']

end OMA.Proof_mo_385398_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_385398_R1_H2_R1.H1 := by
  intro k _
  let d := 2 * k + 1
  change (∑ p : Equiv.Perm (Fin d), (p.sign : ℤ) * ∑ q : Equiv.Perm (Fin d),
    let h := fun i : Fin d => (∑ j ∈ Ici i, (p j : ℕ)) - ∑ j ∈ Ici i, (q j : ℕ)
    let t : Fin d → ℕ := Fin.snoc (α := fun _ => ℕ) (fun i : Fin (2 * k) => h i.succ) 0
    if h ∈ Fintype.piFinset (fun i => range ((p i : ℕ) + 1)) then
      ((0 : ℤ) ^ h 0 * ∏ i, (-1 : ℤ) ^ h i * ((p i : ℕ).choose (h i) : ℤ)) *
        (if ∀ i, (p i : ℕ) - h i + t i = (q i : ℕ) then (q.sign : ℤ) else 0)
    else 0) = OMA.Proof_mo_385398_R1_H2_R1_H1.F d (range d) (range d)
  rw [← OMA.Proof_mo_385398_R1_H2_R1_H1.G_eq_F d (range d) (range d)
    (Finset.card_range d) (Finset.card_range d)]
  unfold OMA.Proof_mo_385398_R1_H2_R1_H1.G
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  dsimp only
  simp_rw [OMA.Proof_mo_385398_R1_H2_R1_H1.orderEmbOfFin_range]
  let P : Fin d → ℕ := fun i => (p i : ℕ)
  let Q : Fin d → ℕ := fun i => (q i : ℕ)
  let h : Fin d → ℕ := OMA.Proof_mo_385398_R1_H2_R1_H1.carry P Q
  have hh0 : h 0 = 0 := by
    change (∑ j ∈ Ici (0 : Fin d), (p j : ℕ)) - ∑ j ∈ Ici (0 : Fin d), (q j : ℕ) = 0
    have hIci : Ici (0 : Fin d) = univ := by ext x; simp
    rw [hIci, Equiv.sum_comp p (fun j : Fin d => (j : ℕ)),
      Equiv.sum_comp q (fun j : Fin d => (j : ℕ)), Nat.sub_self]
  have hmem :
      (h ∈ Fintype.piFinset (fun i : Fin d => range ((p i : ℕ) + 1))) ↔
        (∀ i : Fin d, h i ≤ P i) := by
    simp only [Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff, P]
  have ht : ∀ i : Fin d,
      Fin.snoc (α := fun _ => ℕ) (fun j : Fin (2 * k) => h j.succ) 0 i =
        OMA.Proof_mo_385398_R1_H2_R1_H1.nextH h i :=
    fun i => (OMA.Proof_mo_385398_R1_H2_R1_H1.nextH_eq_snoc h i).symm
  change (if h ∈ Fintype.piFinset (fun i : Fin d => range ((p i : ℕ) + 1)) then
    ((0 : ℤ) ^ h 0 * ∏ i : Fin d, (-1 : ℤ) ^ h i * ((P i).choose (h i) : ℤ)) *
      (if ∀ i : Fin d, P i - h i +
          Fin.snoc (α := fun _ => ℕ) (fun j : Fin (2 * k) => h j.succ) 0 i = Q i
        then (q.sign : ℤ) else 0)
    else 0) =
    if OMA.Proof_mo_385398_R1_H2_R1_H1.Good P Q then
      (∏ i : Fin d, (-1 : ℤ) ^ h i * ((P i).choose (h i) : ℤ)) * (q.sign : ℤ)
    else 0
  simp_rw [ht]
  rw [hh0, pow_zero, one_mul]
  by_cases h1 : ∀ i : Fin d, h i ≤ P i
  · by_cases h2 : ∀ i : Fin d, P i - h i + OMA.Proof_mo_385398_R1_H2_R1_H1.nextH h i = Q i
    · rw [if_pos (hmem.mpr h1), if_pos h2,
        if_pos (show OMA.Proof_mo_385398_R1_H2_R1_H1.Good P Q from ⟨h1, h2⟩)]
    · rw [if_pos (hmem.mpr h1), if_neg h2, mul_zero,
        if_neg (fun hG : OMA.Proof_mo_385398_R1_H2_R1_H1.Good P Q => h2 hG.2)]
  · rw [if_neg (mt hmem.mp h1),
      if_neg (fun hG : OMA.Proof_mo_385398_R1_H2_R1_H1.Good P Q => h1 hG.1)]
