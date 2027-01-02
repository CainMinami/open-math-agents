import OMAStatements.S_oeis_a326326_c2

open OMA.S_oeis_a326326_c2 Polynomial
namespace RecordCount
variable {n : ℕ}

/- Insert the shortest entry at position a, shifting positions at or beyond a. -/
private noncomputable def ins (a : Fin (n+1)) (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.cases a (fun i => a.succAbove (p i))) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [Fin.succAbove_ne, Ne.symm (Fin.succAbove_ne _ _),
          (Fin.strictMono_succAbove a).injective.eq_iff], rfl⟩

@[simp] private lemma iz (a : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    ins a p 0 = a := rfl

@[simp] private lemma isuc (a : Fin (n+1)) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    ins a p i.succ = a.succAbove (p i) := by simp [ins]

private noncomputable def split (n : ℕ) : Fin (n+1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun x => ins x.1 x.2) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨a,p⟩ ⟨b,q⟩ (h : ins a p = ins b q)
      have hab : a = b := by simpa using DFunLike.congr_fun h 0
      subst b
      congr 1
      apply Equiv.ext
      intro i
      simpa using DFunLike.congr_fun h i.succ,
      Fintype.card_congr Equiv.Perm.decomposeFin.symm⟩

private lemma vz (q : Equiv.Perm (Fin (n+1))) : visible q 0 ↔ q 0 = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨j,hj⟩ := q.surjective 0
    have hne : j ≠ 0 := by rintro rfl; contradiction
    exact (not_lt_of_ge (Fin.zero_le _)) (hj ▸ h j (Fin.pos_of_ne_zero hne) : q 0 < 0)
  · intro h j hj
    rw [h]
    exact Fin.pos_of_ne_zero (by rw [← h]; exact q.injective.ne hj.ne')

private lemma rec_ins (a : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    records (ins a p) = (if a = 0 then 1 else 0) + records p := by
  classical
  have hs (i : Fin n) : visible (ins a p) i.succ ↔ visible p i := by
    constructor
    · intro h j hj
      simpa [(Fin.strictMono_succAbove a).lt_iff_lt] using h j.succ (Fin.succ_lt_succ_iff.mpr hj)
    · intro h j
      cases j using Fin.cases
      · simp
      · simpa [(Fin.strictMono_succAbove a).lt_iff_lt] using h _
  unfold records
  have count {m : ℕ} (q : Equiv.Perm (Fin m)) :
      (Finset.univ.filter (visible q)).card = ∑ i, if visible q i then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [count, count]
  rw [Fin.sum_univ_succ]
  simp [vz, hs]

/- Only insertion at the front adds a record, giving the factor X + n. -/
private lemma gen (n : ℕ) :
    ascPochhammer ℕ n = ∑ p : Equiv.Perm (Fin n), (X : ℕ[X]) ^ records p := by
  induction n with
  | zero => simp [records]
  | succ n ih =>
    rw [ascPochhammer_succ_right, ih, ← Equiv.sum_comp (split n), Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    simp only [split, Equiv.ofBijective_apply, rec_ins, Fin.succ_ne_zero, ↓reduceIte,
      zero_add, pow_add, pow_one]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, nsmul_eq_mul]

end RecordCount

theorem OMA.solution : type_of% @OMA.S_oeis_a326326_c2.main := by
  classical
  intro n k _
  unfold T
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RecordCount.gen, finsetSum_coeff]
  simp [coeff_X_pow, A132393, Finset.sum_boole, eq_comm]
