import OMAStatements.S_mo_402016_c2
import Mathlib

namespace OMA.S_mo_402016_c2
private theorem blockDot {n k} (a : Fin (n+1)) (v : Fin k → ℝ) (c : Col n k → ℝ) : dotProduct (block a v) c = ∑ j, c (a,j) * v j := by
  simp [dotProduct, Fintype.sum_prod_type, block, Finset.sum_ite_irrel, mul_comm]

private theorem jet {n k} (f : Fin (n+1) → Fin k → ℝ → ℝ) (c : Col n k → ℝ) (a : Fin (n+1)) (d : ℕ) (s : Set ℝ) (z : ℝ) (hz : z ∈ s) (hs : UniqueDiffOn ℝ s) (hf : ∀ j, ContDiffWithinAt ℝ d (f a j) s z) : iteratedDerivWithin d (piece f c a) s z = ∑ j, c (a,j) * iteratedDerivWithin d (f a j) s z := by
  unfold piece
  rw [iteratedDerivWithin_sum hz hs (fun j _ => contDiffWithinAt_const.mul (hf j))]
  exact Finset.sum_congr rfl (fun j _ => iteratedDerivWithin_const_mul hz hs _ (hf j))

private theorem jetSeg {n k} (f : Fin (n+1) → Fin k → ℝ → ℝ) (c : Col n k → ℝ)
    (a : Fin (n+1)) (d : ℕ) (x : Fin (n+2) → ℝ) (z : ℝ) (hz : z ∈ seg x a)
    (hf : ∀ j, ContDiffWithinAt ℝ d (f a j) (seg x a) z) :
    iteratedDerivWithin d (piece f c a) (seg x a) z =
      ∑ j, c (a,j) * iteratedDerivWithin d (f a j) (seg x a) z := by
  by_cases hs : UniqueDiffOn ℝ (seg x a)
  · exact jet f c a d _ z hz hs hf
  have hn : ¬ UniqueDiffWithinAt ℝ (seg x a) z := by
    intro h
    apply hs
    intro w hw
    have he := (hz.1.trans hz.2).eq_or_lt.resolve_right (fun hlt => hs (uniqueDiffOn_Icc hlt))
    have ew : w = z := le_antisymm (hw.2.trans (he.ge.trans hz.1)) (hz.2.trans (he.ge.trans hw.1))
    rwa [ew]
  cases d with
  | zero => simp [piece, Finset.sum_apply]
  | succ d => simp [iteratedDerivWithin_succ, derivWithin_zero_of_not_uniqueDiffWithinAt hn]

private theorem encode : ∀ {n k : ℕ} (_ : 0 < k) (x y : Fin (n+2) → ℝ) (_ : Monotone x)
    (f : Fin (n+1) → Fin k → ℝ → ℝ) (r : Fin n → ℕ)
    (_ : ∀ (i : Fin n) (d : Fin (r i+1)) (a : Fin (n+1)), a = i.castSucc ∨ a = i.succ → ∀ j, ContDiffWithinAt ℝ (d.val : ℕ) (f a j) (seg x a) (x i.succ.castSucc))
    (c : Col n k → ℝ), (matrix x f r).mulVec c = rhs y r ↔ Fits x y f r c := by
  intro n k hk x y hx f r hf c
  unfold Fits
  have hval (i : Fin (n+1)) (b : Bool) : (matrix x f r).mulVec c (.inl (i,b)) = piece f c i (x (endpoint i b)) := by
    simp [Matrix.mulVec, matrix, blockDot, piece, Finset.sum_apply]
  have hder (i : Fin n) (d : Fin (r i+1)) : (matrix x f r).mulVec c (.inr ⟨i,d⟩) = iteratedDerivWithin d.val (piece f c i.castSucc) (seg x i.castSucc) (x i.succ.castSucc) - iteratedDerivWithin d.val (piece f c i.succ) (seg x i.succ) (x i.succ.castSucc) := by
    have hl (a : Fin (n+1)) : x a.castSucc ≤ x a.succ := hx Fin.castSucc_lt_succ.le
    have hL : x i.succ.castSucc ∈ seg x i.castSucc := ⟨hl i.castSucc, le_rfl⟩
    have hR : x i.succ.castSucc ∈ seg x i.succ := ⟨le_rfl, hl i.succ⟩
    let v (a : Fin (n+1)) (j : Fin k) := iteratedDerivWithin d.val (f a j) (seg x a) (x i.succ.castSucc)
    change dotProduct (block i.castSucc (v i.castSucc) - block i.succ (v i.succ)) c = _
    rw [sub_dotProduct, blockDot, blockDot, jetSeg f c _ _ x _ hL (hf i d _ (Or.inl rfl)), jetSeg f c _ _ x _ hR (hf i d _ (Or.inr rfl))]
  constructor
  · intro h
    constructor
    · intro i b
      exact (hval i b).symm.trans (congrFun h (.inl (i,b)))
    · intro i d
      apply sub_eq_zero.mp
      exact (hder i d).symm.trans (congrFun h (.inr ⟨i,d⟩))
  · rintro ⟨hv,hd⟩
    funext q
    rcases q with ⟨i,b⟩ | ⟨i,d⟩
    · exact (hval i b).trans (hv i b)
    · rw [hder, hd, sub_self]
      rfl

private theorem complete {I J : Type} [Fintype J] (rows : List I)
    (A : I → J → ℝ) (b : I → ℝ) (v : J → ℝ)
    (hv : ∀ q ∈ rows, dotProduct (A q) v = b q) :
    ∀ q ∈ rows, dotProduct (A q) (eliminate rows A b) = b q := by
  induction rows generalizing A b with
  | nil => simp
  | cons i rows ih =>
    have hi := hv i (by simp)
    have ht (q) (hq : q ∈ rows) := hv q (List.mem_cons_of_mem _ hq)
    rw [eliminate]
    dsimp only
    split
    · next h =>
        have hz := dotProduct_self_eq_zero.mp h
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [← hi, hz, zero_dotProduct, zero_dotProduct]
        · exact ih A b ht q hq
    · next h =>
        let D := dotProduct (A i) (A i)
        let m := fun q => dotProduct (A q) (A i) / D
        let B := fun q => A q - m q • A i
        let g := fun q => b q - m q * b i
        let u := eliminate rows B g
        have hu : ∀ q ∈ rows, dotProduct (B q) u = g q := by
          apply ih B g
          intro q hq
          unfold B g
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ht q hq, hi]
        intro q hq
        change dotProduct (A q) (u + ((b i - dotProduct (A i) u) / D) • A i) = b q
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hD : D ≠ 0 := h
        rcases List.mem_cons.mp hq with e | hq
        · subst q
          rw [div_mul_cancel₀ _ hD]
          ring
        · have he := hu q hq
          unfold B g m at he
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at he
          rw [show dotProduct (A q) u = _ from (sub_eq_iff_eq_add.mp he)]
          ring

end OMA.S_mo_402016_c2

open OMA.S_mo_402016_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_402016_c2.main := by
  intro n k hk x y hx f r hf
  let A := matrix x f r
  let b := rhs y r
  let c := eliminate Finset.univ.toList A b
  have enc := encode hk x y hx f r hf
  unfold solve
  dsimp only
  split_ifs with h
  · exact (enc c).mp h
  ·  
      rintro ⟨v, hv⟩
      have he : A.mulVec v = b := (enc v).mpr hv
      apply h
      funext q
      exact complete Finset.univ.toList A b v (fun j _ => congrFun he j) q (by simp)
