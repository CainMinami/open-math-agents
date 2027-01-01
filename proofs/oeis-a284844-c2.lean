import OMAStatements.S_oeis_a284844_c2

namespace CircularCount
open Equiv OMA.S_oeis_a284844_c2

abbrev Arr (m : ℕ) := Perm (Fin (m + 1))

def Good {m : ℕ} (k : ℕ) (p : Arr m) : Prop :=
  ∀ i j, i.val < k → j.val = i.val + 3 → p j ≠ p i + 1

abbrev FixedAt {m : ℕ} (a z : Fin (m + 1)) (k : ℕ) :=
  {p : Arr m // p a = z ∧ Good k p}

noncomputable def D (m k : ℕ) := Nat.card {p : Arr m // Good k p} / (m + 1)

variable {m k : ℕ}

def shift (p : Arr m) (t : Fin (m + 1)) := p.trans (Equiv.addRight t)

lemma good_shift {p : Arr m} (h : Good k p) (t : Fin (m + 1)) :
    Good k (shift p t) := by
  intro i j hi hj e
  change p j + t = p i + t + 1 at e
  rw [add_right_comm] at e
  exact h i j hi hj (add_right_cancel e)

/- 按标签 a 的位置分解，平移保持全部禁边。 -/
def normalize (a z : Fin (m + 1)) (k : ℕ) :
    {p : Arr m // Good k p} ≃ Fin (m + 1) × FixedAt a z k where
  toFun p := (p.val a, ⟨shift p.val (z - p.val a),
    by change p.val a + (z - p.val a) = z; abel, good_shift p.property _⟩)
  invFun x := ⟨shift x.2.val (x.1 - z), good_shift x.2.property.2 _⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext; intro i
    change p.val i + (z - p.val a) + (p.val a - z) = p.val i
    abel
  right_inv x := by
    apply Prod.ext
    · change x.2.val a + (x.1 - z) = x.1
      rw [x.2.property.1]
      abel
    · apply Subtype.ext
      apply Equiv.ext; intro i
      change x.2.val i + (x.1 - z) + (z - (x.2.val a + (x.1 - z))) = x.2.val i
      rw [x.2.property.1]
      abel

lemma fixed_card (a z : Fin (m + 1)) (k : ℕ) :
    D m k = Nat.card (FixedAt a z k) := by
  unfold D
  rw [Nat.card_congr (normalize a z k), Nat.card_prod, Nat.card_fin,
    Nat.mul_div_cancel_left _ (by omega : 0 < m + 1)]

lemma base (m : ℕ) : D m 0 = m.factorial := by
  have e : {p : Arr m // Good 0 p} ≃ Arr m :=
    Equiv.subtypeUnivEquiv (fun _ i _ h => False.elim (Nat.not_lt_zero i.val h))
  unfold D
  rw [Nat.card_congr e, Nat.card_perm, Nat.card_fin, Nat.factorial_succ,
    Nat.mul_div_cancel_left _ (by omega : 0 < m + 1)]

/- 把新标签 b 放在位置 0，原有位置整体后移一格。 -/
def insertAtZero (b : Fin (m + 2)) (p : Arr m) : Arr (m + 1) :=
  (finSuccEquiv' b).trans ((p.optionCongr).trans (finSuccEquiv' 0).symm)

lemma insert_b (b : Fin (m + 2)) (p : Arr m) : insertAtZero b p b = 0 := by
  simp [insertAtZero]

lemma insert_other (b : Fin (m + 2)) (p : Arr m) (i : Fin (m + 1)) :
    insertAtZero b p (b.succAbove i) = (p i).succ := by
  simp [insertAtZero]

noncomputable def insertEquiv (b : Fin (m + 2)) :
    Arr m ≃ FixedAt b 0 0 := by
  classical
  let f : Arr m → FixedAt b 0 0 := fun p =>
    ⟨insertAtZero b p, insert_b b p, fun i _ h => False.elim (Nat.not_lt_zero i.val h)⟩
  apply Equiv.ofBijective f
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p q h
    apply Equiv.ext; intro i
    have e : insertAtZero b p (b.succAbove i) = insertAtZero b q (b.succAbove i) :=
      congrArg (fun x : FixedAt b 0 0 => x.val (b.succAbove i)) h
    simpa only [insert_other, Fin.succ_inj] using e
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← fixed_card, base, Nat.card_perm, Nat.card_fin]

lemma insert_lt (b : Fin (m + 2)) (p : Arr m) (i : Fin (m + 1))
    (h : i.val < b.val) :
    insertAtZero b p i.castSucc = (p i).succ := by
  rw [← Fin.succAbove_of_castSucc_lt b i h, insert_other]

lemma next_succ {x : Fin (m + 1)} (h : x ≠ Fin.last m) :
    (x + 1).succ = x.succ + 1 := by
  apply Fin.ext
  have h' : x.succ ≠ Fin.last (m + 1) := by
    rw [← Fin.succ_last]
    exact fun e => h (Fin.succ_inj.mp e)
  simp only [Fin.val_succ, Fin.val_add_one, if_neg h, if_neg h']

lemma insert_good (a : Fin (m + 1)) (b : Fin (m + 2)) (hb : b.val = a.val + 3)
    (p : Arr m) (hp : p a = Fin.last m) :
    Good a.val p ↔ Good a.val (insertAtZero b p) := by
  have edge (i j : Fin (m + 1)) (hi : i.val < a.val) (hj : j.val = i.val + 3) :
      (insertAtZero b p j.castSucc ≠ insertAtZero b p i.castSucc + 1) ↔
      p j ≠ p i + 1 := by
    have hx : p i ≠ Fin.last m := by
      rw [← hp, Ne, p.injective.eq_iff]
      exact ne_of_lt hi
    rw [insert_lt b p j (by omega), insert_lt b p i (by omega), ← next_succ hx]
    simp
  constructor
  · intro h i j hi hj
    let u : Fin (m + 1) := ⟨i.val, by omega⟩
    let v : Fin (m + 1) := ⟨j.val, by omega⟩
    exact (edge u v hi hj).mpr (h u v hi hj)
  · intro h i j hi hj
    exact (edge i j hi hj).mp (h i.castSucc j.castSucc hi hj)

lemma deletion (a : Fin (m + 1)) (b : Fin (m + 2)) (hb : b.val = a.val + 3) :
    Nat.card {p : FixedAt a.castSucc (Fin.last (m + 1)) a.val // p.val b = 0} =
      D m a.val := by
  let P := fun p : Arr (m + 1) =>
    p a.castSucc = Fin.last (m + 1) ∧ Good a.val p
  let Q := fun p : Arr (m + 1) => p b = 0 ∧ Good 0 p
  have e : FixedAt a (Fin.last m) a.val ≃ {p : FixedAt b 0 0 // P p.val} := by
    apply Equiv.subtypeEquiv (insertEquiv b)
    intro p
    change (p a = Fin.last m ∧ Good a.val p) ↔
      (insertAtZero b p a.castSucc = Fin.last (m + 1) ∧ Good a.val (insertAtZero b p))
    rw [insert_lt b p a (by omega), ← Fin.succ_last, Fin.succ_inj]
    exact and_congr_right (insert_good a b hb p)
  rw [fixed_card a (Fin.last m), Nat.card_congr e]
  apply Nat.card_congr
  exact (Equiv.subtypeSubtypeEquivSubtypeInter P (fun p => p b = 0)).trans
    ((Equiv.subtypeEquivRight (p := fun p => P p ∧ p b = 0)
      (q := fun p => Q p ∧ P p) (fun p =>
      ⟨fun h => ⟨⟨h.2, fun i _ hi => False.elim (Nat.not_lt_zero i.val hi)⟩, h.1⟩,
        fun h => ⟨h.2, h.1.1⟩⟩)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter Q P).symm)

lemma exclude (a : Fin (m + 1)) (b : Fin (m + 2)) (hb : b.val = a.val + 3) :
    Nat.card {p : FixedAt a.castSucc (Fin.last (m + 1)) a.val // ¬ p.val b = 0} =
      D (m + 1) (a.val + 1) := by
  rw [fixed_card a.castSucc (Fin.last (m + 1))]
  apply Nat.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun p : Arr (m + 1) => ¬ p b = 0)).trans
    (Equiv.subtypeEquivRight ?_)
  intro p
  constructor
  · rintro ⟨⟨hp, hg⟩, hn⟩
    refine ⟨hp, ?_⟩
    intro i j hi hj
    by_cases h : i.val < a.val
    · exact hg i j h hj
    have ei : i = a.castSucc := Fin.ext (by simp; omega)
    have ej : j = b := Fin.ext (by omega)
    rw [ei, ej, hp, Fin.last_add_one]
    exact hn
  · rintro ⟨hp, hg⟩
    refine ⟨⟨hp, fun i j hi hj => hg i j (by omega) hj⟩, ?_⟩
    have hn := hg a.castSucc b (by simp) hb
    rwa [hp, Fin.last_add_one] at hn

lemma difference (m k : ℕ) (h : k + 2 ≤ m) :
    D (m + 1) (k + 1) + D m k = D (m + 1) k := by
  let a : Fin (m + 1) := ⟨k, by omega⟩
  let b : Fin (m + 2) := ⟨k + 3, by omega⟩
  have e := Nat.card_congr (Equiv.sumCompl
    (fun p : FixedAt a.castSucc (Fin.last (m + 1)) a.val => p.val b = 0))
  rw [Nat.card_sum, deletion a b rfl, exclude a b rfl, add_comm, ← fixed_card] at e
  exact e

/- 从阶乘列开始逐列取差。对列数归纳得到相邻两行间的关系。 -/
lemma rows (m k : ℕ) (h : k + 1 ≤ m) :
    D (m + 2) k = (m + 2) * D (m + 1) k + k * D m (k - 1) := by
  induction k generalizing m with
  | zero => simp only [base, zero_mul, add_zero, Nat.factorial_succ (m + 1)]
  | succ k ih =>
    obtain _ | m := m
    · omega
    have h₁ := ih (m + 1) (by omega)
    have h₂ := ih m (by omega)
    have h₃ := difference (m + 2) k (by omega)
    have h₄ := difference (m + 1) k (by omega)
    have h₅ : k * D (m + 1) (k - 1) =
        k * (D (m + 1) k + D m (k - 1)) := by
      cases k with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, difference m k (by omega)]
    rw [Nat.succ_sub_one]
    linear_combination (norm := ring) h₃ + h₁ - h₂ - (m + 3) * h₄ + h₅

lemma diagonal : ∀ n : ℕ, D (n + 2) n = A055790 (n + 1)
  | 0 => by rw [base]; rfl
  | 1 => by
    have h := difference 2 0 (by decide)
    rw [base, base] at h
    change D 3 1 + 2 = 6 at h
    change D 3 1 = 4
    omega
  | n + 2 => by
    have h := difference (n + 3) (n + 1) (by omega)
    have r := rows (n + 2) (n + 1) (by omega)
    rw [Nat.succ_sub_one] at r
    change D (n + 4) (n + 2) = A055790 ((n + 1) + 2)
    rw [A055790, ← diagonal (n + 1), ← diagonal n]
    linear_combination h + r

lemma total (n : ℕ) : Fintype.card (Allowed n) = (n + 3) * D (n + 2) n := by
  have e : Allowed n ≃ {p : Arr (n + 2) // Good n p} := by
    apply Equiv.subtypeEquivRight
    intro p
    simp only [avoids, decide_eq_true_eq]
    exact ⟨fun h i j _ hj => h i j hj, fun h i j hj => h i j (by omega) hj⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e,
    Nat.card_congr (normalize 0 0 n), Nat.card_prod, Nat.card_fin, ← fixed_card]

end CircularCount

theorem OMA.solution : type_of% @OMA.S_oeis_a284844_c2.main := by
  intro n _
  rw [CircularCount.total, CircularCount.diagonal]
