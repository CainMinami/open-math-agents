import OMAStatements.S_mo_309815_c2

namespace PartitionReduction

abbrev Parts (n : ℕ) := Σ s : Finset (Fin n), (↥s → ℕ)

variable {n : ℕ}

def expand (p : Parts n) (i : Fin n) : ℕ :=
  if h : i ∈ p.1 then p.2 ⟨i,h⟩ + 1 else 0

lemma zero (p : Parts n) (i : Fin n) : expand p i = 0 ↔ i ∉ p.1 := by
  unfold expand
  split <;> simp_all

lemma inj : Function.Injective (expand (n := n)) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ h
  have e : s = t := by
    ext i
    have k := congrFun h i
    have z := (zero ⟨s,u⟩ i).symm.trans ((congrArg (· = 0) k).to_iff.trans (zero ⟨t,v⟩ i))
    exact not_iff_not.mp z
  subst t
  have uv : u = v := by
    funext i
    simpa [expand, i.property] using congrFun h i.val
  rw [uv]

lemma onto : Function.Surjective (expand (n := n)) := by
  intro x
  let s := Finset.univ.filter fun i => x i ≠ 0
  refine ⟨⟨s, fun i => x i - 1⟩, ?_⟩
  funext i
  by_cases h : x i = 0
  · simp [expand, s, h]
  · simp [expand, s, h, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]

lemma weight (a : Fin n → ℤ) (p : Parts n) :
    (∑ i, a i * (expand p i : ℤ)) =
    (∑ i : ↥p.1, a i * (p.2 i : ℤ)) + ∑ i ∈ p.1, a i := by
  rw [← Finset.sum_subset (Finset.subset_univ p.1)
    (show ∀ i ∈ Finset.univ, i ∉ p.1 → a i * (expand p i : ℤ) = 0 from
      fun i _ hi => by simp [(zero p i).mpr hi])]
  rw [← Finset.sum_attach p.1 (fun i => a i * (expand p i : ℤ)),
      ← Finset.sum_attach p.1 a]
  simp only [Finset.attach_eq_univ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [expand, i.property, mul_add]

end PartitionReduction

open PartitionReduction

theorem OMA.solution : type_of% @OMA.S_mo_309815_c2.main := by
  intro n a b R
  let P := fun x : Fin n → ℕ => (∑ i, a i * (x i : ℤ)) = b ∧
    ∀ i j, R i j → x i = 0 → x j = 0
  apply Iff.trans (b := ∃! p : Parts n, P (expand p))
  · constructor
    · rintro ⟨x,hx,hu⟩
      obtain ⟨p,rfl⟩ := onto x
      exact ⟨p,hx,fun q hq => inj (hu _ hq)⟩
    · rintro ⟨p,hp,hu⟩
      refine ⟨expand p,hp,?_⟩
      intro x hx
      obtain ⟨q,rfl⟩ := onto x
      exact congrArg expand (hu q hx)
  · apply existsUnique_congr
    intro p
    simp only [P, weight, zero, eq_sub_iff_add_eq]
    rw [and_comm]
    apply and_congr_left
    intro _
    constructor
    · exact fun h i j r hj => Classical.byContradiction fun hi => h i j r hi hj
    · exact fun h i j r hi hj => hi (h i j r hj)
