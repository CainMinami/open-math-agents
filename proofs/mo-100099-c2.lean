import OMAStatements.S_mo_100099_c2
open OMA.S_mo_100099_c2
namespace Growth
variable {h : Fin 14 → ℕ} {r : Index h} {m : Index h → Index h} {t : ℕ}

def level (v : Person h) := v.1 + v.2.1.val

lemma edge (H : Valid r m) {u v : Person h} (e : Published m t u v) :
    level u + 1 = level v ∨ level v + 1 = level u := by
  obtain ⟨y, _, i, rfl, rfl⟩ := e
  cases y with
  | zero =>
    simp only [level, partner, zero_add]
    by_cases a : i = r
    · subst i
      exact Or.inl (by rw [H.1, H.2.2.1])
    · exact Or.inr (H.2.2.2 i a)
  | succ y =>
    simp only [level, partner]
    omega

lemma lower (H : Valid r m) {v : Person h} {k} (p : Chain r m t v k) :
    level v ≤ k := by
  induction p with
  | root => simp [level, H.1]
  | step _ e ih =>
    rcases e with e | e <;> have a := edge H e <;> omega

lemma path (H : Valid r m) (y : ℕ) (hy : y ≤ t) (i : Index h) :
    Chain r m t (y,i) (y + i.1.val) := by
  induction y with
  | succ y ih =>
    rw [Nat.succ_add]
    exact .step (ih (by omega)) (.inr ⟨y+1,hy,i,rfl,rfl⟩)
  | zero =>
    rw [zero_add]
    suffices ∀ n, ∀ j : Index h, j.1.val = n → Chain r m t (0,j) n from
      this _ i rfl
    intro n
    induction n with
    | zero =>
      intro j hj
      rw [H.2.1 j hj]
      exact .root
    | succ n ih =>
      intro j hj
      have ne : j ≠ r := by intro eq; rw [eq,H.1] at hj; omega
      have a := H.2.2.2 j ne
      exact .step (ih (m j) (by omega)) (.inr ⟨0,hy,j,rfl,rfl⟩)

lemma dist_eq (H : Valid r m) (y : ℕ) (hy : y ≤ t) (i : Index h) :
    distance r m t (y,i) = y + i.1.val := by
  classical
  have p : ∃ k, Chain r m t (y,i) k := ⟨_, path H y hy i⟩
  unfold distance
  rw [dif_pos p]
  exact le_antisymm (Nat.find_min' p (path H y hy i)) (lower H (Nat.find_spec p))

lemma count (h : Fin 14 → ℕ) (y n : ℕ) :
    (∑ i : Index h, if y + i.1.val = n then 1 else 0) =
      if y ≤ n then bin h (n-y) else 0 := by
  rw [Fintype.sum_sigma]
  by_cases a : y ≤ n
  · rw [if_pos a]
    unfold bin
    split
    next b =>
      let j : Fin 14 := ⟨n-y,b⟩
      rw [Finset.sum_eq_single j]
      · have e : y + j.val = n := by dsimp [j]; omega
        simp [e,j]
      · intro k _ ne
        have e : y + k.val ≠ n := by
          intro eq
          apply ne
          apply Fin.ext
          dsimp [j]
          omega
        simp [e]
      · simp
    next b =>
      apply Finset.sum_eq_zero
      intro k _
      have e : y + k.val ≠ n := by omega
      simp [e]
  · rw [if_neg a]
    apply Finset.sum_eq_zero
    intro k _
    have e : y + k.val ≠ n := by omega
    simp [e]

lemma mass (H : Valid r m) (t : ℕ) :
    total r m t = (∑ y ∈ Finset.range (t+1), y) * Fintype.card (Index h) +
      (t+1) * ∑ i : Index h, i.1.val := by
  unfold total
  rw [Finset.sum_congr rfl
    (fun y hy => Finset.sum_congr rfl (fun i _ =>
      dist_eq H y (Nat.le_of_lt_succ (Finset.mem_range.mp hy)) i))]
  simp [Finset.sum_add_distrib, Finset.sum_mul, mul_comm]
  rw [← Finset.sum_mul, mul_comm, Finset.sum_mul (Finset.univ : Finset (Fin 14))]

lemma calibrated : ∃ r : Index observed, ∃ m, Valid r m := by
  have pos : ∀ j, 0 < observed j := by decide
  let first : Fin 14 → Index observed := fun j => ⟨j,⟨0,pos j⟩⟩
  have unique : ∀ i : Index observed, i.1.val = 0 → i = first 0 := by
    rintro ⟨j,k⟩ hj
    have eq : j = 0 := Fin.ext hj
    subst j
    have ek : k = (⟨0,pos 0⟩ : Fin (observed 0)) := by
      apply Fin.ext
      have a : k.val < 1 := k.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a)
    subst k
    rfl
  let m : Index observed → Index observed := fun i =>
    if i.1.val = 0 then first 1 else first ⟨i.1.val-1,by omega⟩
  refine ⟨first 0,m,rfl,unique,rfl,?_⟩
  intro i hi
  have a := mt (unique i) hi
  simp only [m, if_neg a, first]
  omega
end Growth

open Growth
theorem OMA.solution : type_of% @OMA.S_mo_100099_c2.main := by
  refine ⟨calibrated, ?_⟩
  intro h r m H
  constructor
  · intro y i
    have a := edge H (t := y) (u := (y,i)) (v := partner m y i) ⟨y,le_rfl,i,rfl,rfl⟩
    refine ⟨fun e => ?_, ?_⟩
    · rw [e] at a
      omega
    · cases y <;> simp [partner]
  intro t
  refine ⟨fun y hy i => ⟨_,path H y hy i⟩, ?_, ?_⟩
  · intro n
    unfold E
    apply Finset.sum_congr rfl
    intro y hy
    rw [← count h y n]
    apply Finset.sum_congr rfl
    intro i _
    rw [dist_eq H y (Nat.le_of_lt_succ (Finset.mem_range.mp hy)) i]
  · rw [mass H t, mass H 0]
    have a := Finset.sum_range_id_mul_two (t+1)
    rw [Nat.add_sub_cancel] at a
    simp only [Finset.sum_range_one, zero_mul, zero_add, one_mul]
    linear_combination Fintype.card (Index h) * a
