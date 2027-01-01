import OMAStatements.S_mo_387067

/-!
Retains @romechenko’s grid counterexample from #16418.
The difference of the two coordinate equality matrices has rank between r
and 2r. The positive entries alone give a block of the blow-up differing
from the first equality matrix by an identity of order r².
-/

open Matrix OMA.S_mo_387067

namespace OMA.MO387067

lemma Q2 {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Q5 {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℝ) :
    (-A).rank = A.rank := by
  have h : (-A).mulVecLin = -A.mulVecLin := LinearMap.ext (fun v => neg_mulVec v A)
  unfold Matrix.rank
  rw [h, LinearMap.range_neg]

private abbrev Grid (r : ℕ) := Fin r × Fin r

private def first (r : ℕ) : Matrix (Grid r) (Grid r) ℝ :=
  of fun i j => if i.1 = j.1 then 1 else 0

private def second (r : ℕ) : Matrix (Grid r) (Grid r) ℝ :=
  of fun i j => if i.2 = j.2 then 1 else 0

def Q0 (r : ℕ) : Matrix (Grid r) (Grid r) ℝ :=
  first r - second r


lemma Q4 (r : ℕ) : (first r).rank ≤ r := by
  simpa [first, Matrix.submatrix, Matrix.one_apply] using
    rank_submatrix_le (1 : Matrix (Fin r) (Fin r) ℝ)
      (Prod.fst : Grid r → Fin r) (Prod.fst : Grid r → Fin r)

lemma Q3 (r : ℕ) : (second r).rank ≤ r := by
  simpa [second, Matrix.submatrix, Matrix.one_apply] using
    rank_submatrix_le (1 : Matrix (Fin r) (Fin r) ℝ)
      (Prod.snd : Grid r → Fin r) (Prod.snd : Grid r → Fin r)

lemma Q6 (r : ℕ) : (Q0 r).rank ≤ 2 * r := by
  have h := Q2 (first r) (-second r)
  rw [Q5, ← sub_eq_add_neg, ← Q0] at h
  exact h.trans ((Nat.add_le_add (Q4 r) (Q3 r)).trans_eq (by omega))

private lemma entries (r : ℕ) (i j : Grid r) :
    Q0 r i j = -1 ∨ Q0 r i j = 0 ∨ Q0 r i j = 1 := by
  by_cases h : i.1 = j.1 <;> by_cases h' : i.2 = j.2 <;>
    norm_num [Q0, first, second, h, h']

lemma disproof : ¬ (type_of% @OMA.S_mo_387067.main) := by
  intro h
  obtain ⟨C, r₀, hC⟩ := h 2
  let r := r₀ + 2*C + 2
  let e : Grid r ≃ Fin (r * r) := finProdFinEquiv
  let A := (Q0 r).reindex e e
  have hA : A.rank = (Q0 r).rank := rank_reindex _ _ _
  -- Fix distinct second coordinates, so the negative term vanishes.
  have lower : r ≤ A.rank := by
    let u (i : Fin r) : Grid r := (i,⟨0,by unfold r; omega⟩)
    let v (i : Fin r) : Grid r := (i,⟨1,by unfold r; omega⟩)
    have E : (Q0 r).submatrix u v = 1 := by
      ext i j
      simp [u,v,Q0,first,second,Matrix.one_apply,Fin.ext_iff]
      unfold r
      omega
    have L := rank_submatrix_le (Q0 r) u v
    rwa [E,rank_one,Fintype.card_fin,← hA] at L
  have upper := hC _ A (fun i j => entries r (e.symm i) (e.symm j))
    (le_trans (by unfold r; omega : r₀ ≤ r) lower)
  -- Sample entry (0,0) in each block to detect exactly +1.
  let f (i : Grid r) : Fin (r*r) × Fin 2 := (e i,0)
  let B := (blowUp 2 (r*r) A).submatrix f f
  have E : first r + -B = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i=k <;> by_cases g : j=l <;>
      norm_num [B,f,blowUp,A,Matrix.reindex_apply,Q0,first,second,Matrix.one_apply,h,g]
  have L := Q2 (first r) (-B)
  rw [E,rank_one,Fintype.card_prod,Fintype.card_fin,Q5] at L
  have u : B.rank ≤ C * (2*r) :=
    (rank_submatrix_le _ _ _).trans (upper.trans (Nat.mul_le_mul_left C (hA.le.trans (Q6 r))))
  have bound := L.trans (Nat.add_le_add (Q4 r) u)
  unfold r at bound
  nlinarith

end OMA.MO387067

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387067.main) := OMA.MO387067.disproof

