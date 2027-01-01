import OMAStatements.S_mo_279072_c2

/-!
在特征 2 下，平方为零的元素构成理想 I，乘法给出 I 上的交替形式。
连续三次取 DualNumber 得到 x、y、z ∈ I 且 xyz ≠ 0。
取 G = R²，用乘法和面积形式检测 (xy ∧ z) ⊗ (e₁ ∧ e₂) 非零。
另一方面，在行列式的两项之间反复转移标量即可证明两项相等，
所以该张量在取滤过商之前就已映到零。
-/

open OMA.S_mo_279072_c2
open scoped TensorProduct
noncomputable section
namespace CauchyExample

def sh : Nat.Partition 2 := ⟨{1,1}, by simp, by simp⟩

variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]

lemma rel_zero : relations R sh E = ⊥ := by
  rw [relations, Submodule.span_eq_bot]
  rintro x ⟨t,i,j,h,J,rfl⟩
  fin_cases i <;> fin_cases j <;> try contradiction
  have hj : J = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a
    exact Fin.elim0 a
  rw [hj, Finset.card_empty, Finset.powersetCard_zero, Finset.sum_singleton]
  have ht : exchange t 0 1 ∅ ∅ = t := by
    funext a
    simp [exchange]
  change columnTensor R t - columnTensor R (exchange t 0 1 ∅ ∅) = 0
  rw [ht, sub_self]

def tab (a b : E) : Tableau sh E := fun p => if p.2.val = 0 then a else b

def forms (A : E [⋀^Fin 2]→ₗ[R] R) :
    (j : Fin 2) → E [⋀^Fin (height sh j)]→ₗ[R] R := by
  exact Fin.cases A (Fin.cases (AlternatingMap.constOfIsEmpty R E (Fin 0) (1 : R)) (fun i => Fin.elim0 i))

local instance (R : Type) [CommRing R] (E : Type) [AddCommGroup E] [Module R E] :
    AddCommGroup (ColumnTensor R sh E) := columnGroup R sh E

set_option maxHeartbeats 800000 in

def evalSchur (A : E [⋀^Fin 2]→ₗ[R] R) : Schur R sh E →ₗ[R] R :=
  (relations R sh E).liftQ (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap
      (fun j => exteriorPower.alternatingMapLinearEquiv (forms A j))))
    (by rw [rel_zero]; exact bot_le)

set_option maxHeartbeats 800000 in
lemma eval_tab (A : E [⋀^Fin 2]→ₗ[R] R) (a b : E) :
    evalSchur A ((relations R sh E).mkQ (columnTensor R (tab a b))) = A ![a,b] := by
  rw [evalSchur, Submodule.mkQ_apply, Submodule.liftQ_apply, columnTensor,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]
  simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change A (fun i : Fin 2 => if i.val = 0 then a else b) * 1 = _
  rw [mul_one]
  congr 1
  funext i
  fin_cases i <;> rfl

def sqIdeal (h : (1 : R) + 1 = 0) : Ideal R where
  carrier := {x | x * x = 0}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    change x * x = 0 at hx
    change y * y = 0 at hy
    change (x+y)*(x+y) = 0
    calc
      _ = x*x + y*y + (1+1)*(x*y) := by ring
      _ = 0 := by rw [hx, hy, h, zero_mul, add_zero, add_zero]
  smul_mem' := by
    intro c x hx
    change x * x = 0 at hx
    change (c*x)*(c*x) = 0
    rw [mul_mul_mul_comm, hx, mul_zero]

def productForm (h : (1 : R) + 1 = 0) : (sqIdeal h) [⋀^Fin 2]→ₗ[R] R where
  toFun v := (v 0).val * (v 1).val
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp [add_mul, mul_add]
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp [mul_assoc, mul_left_comm]
  map_eq_zero_of_eq' := by
    intro v i j he hn
    fin_cases i <;> fin_cases j <;> try contradiction
    · change v 0 = v 1 at he
      rw [he]
      exact (v 1).property
    · change v 1 = v 0 at he
      rw [he]
      exact (v 0).property

def area (R : Type) [CommRing R] : (R × R) [⋀^Fin 2]→ₗ[R] R where
  toFun v := (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp <;> ring
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' := by
    intro v i j he hn
    fin_cases i <;> fin_cases j <;> try contradiction
    · change v 0 = v 1 at he
      rw [he, mul_comm, sub_self]
    · change v 1 = v 0 at he
      rw [he, mul_comm, sub_self]

variable {G : Type} [AddCommGroup G] [Module R G]

def entry (R : Type) [CommRing R] {F G : Type} [AddCommGroup F] [AddCommGroup G]
    [Module R F] [Module R G] (a : F) (u : G) :=
  SymmetricAlgebra.ι R (F ⊗[R] G) (a ⊗ₜ[R] u)

lemma move (c : R) (a b : E) (u v : G) :
    entry R (c • a) u * entry R b v = entry R a u * entry R (c • b) v := by
  simp only [entry, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, smul_mul_assoc, mul_smul_comm]

lemma swap (I : Ideal R) (a b : I) : a.val • b = b.val • a :=
  Subtype.ext (mul_comm _ _)

lemma vanishes (I : Ideal R) (x y z : I) (u v : G) :
    bidet R (tab (x.val • y) z) (tab u v) = 0 := by
  unfold bidet
  rw [Fin.prod_univ_two]
  have : IsEmpty (Fin (height sh 1)) := inferInstanceAs (IsEmpty (Fin 0))
  simp only [Matrix.det_isEmpty, mul_one]
  change Matrix.det (Matrix.of fun a b : Fin 2 =>
    entry R (if a.val = 0 then x.val • y else z) (if b.val = 0 then u else v)) = 0
  rw [Matrix.det_fin_two]
  change entry R (x.val • y) u * entry R z v - entry R (x.val • y) v * entry R z u = 0
  apply sub_eq_zero.mpr
  rw [move, swap I x z, ← move, swap I z y, move, swap I y x, mul_comm]

open TrivSqZeroExt

lemma extend (a : R) (ha : a ≠ 0) :
    (inlHom R R a : DualNumber R) * inr (1 : R) ≠ 0 := by
  change (inl a : TrivSqZeroExt R R) * inr (1 : R) ≠ 0
  rw [inl_mul_inr, smul_eq_mul, mul_one, ← inr_zero R]
  exact fun h => ha (inr_injective h)

lemma two (h : (1 : R) + 1 = 0) : (1 : DualNumber R) + 1 = 0 := by
  simpa using congrArg (inlHom R R) h

lemma liftSq (a : R) (ha : a * a = 0) :
    inlHom R R a * inlHom R R a = 0 := by rw [← map_mul, ha, map_zero]

def HasTriple : Prop :=
  ∃ (S : Type) (_ : CommRing S), (1 : S) + 1 = 0 ∧
    ∃ x y z : S, x*x = 0 ∧ y*y = 0 ∧ z*z = 0 ∧ x*y*z ≠ 0

lemma third (h : (1 : R) + 1 = 0) (a b : R) (ha : a*a = 0) (hb : b*b = 0)
    (hn : a*b ≠ 0) : HasTriple := by
  refine ⟨DualNumber R, inferInstance, two h, inlHom R R a, inlHom R R b, inr (1 : R),
    liftSq _ ha, liftSq _ hb, inr_mul_inr R _ _, ?_⟩
  rw [← map_mul]
  exact extend _ hn

lemma second (h : (1 : R) + 1 = 0) (a : R) (ha : a*a = 0) (hn : a ≠ 0) : HasTriple :=
  third (R := DualNumber R) (two h) (inlHom R R a) (inr (1 : R))
    (liftSq _ ha) (inr_mul_inr R _ _) (extend _ hn)

lemma firstStep [Nontrivial R] (h : (1 : R) + 1 = 0) : HasTriple := by
  refine second (R := DualNumber R) (two h) (inr (1 : R)) (inr_mul_inr R _ _) ?_
  rw [← inr_zero R]
  exact fun he => one_ne_zero (inr_injective he)

lemma witness : HasTriple := firstStep (R := ZMod 2) (by decide)

end CauchyExample

open CauchyExample

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279072_c2.main) := by
  intro H
  obtain ⟨R, inst, h, a, b, c, ha, hb, hc, hn⟩ := witness
  let I := sqIdeal h
  let x : I := ⟨a, ha⟩
  let y : I := ⟨b, hb⟩
  let z : I := ⟨c, hc⟩
  let u : R × R := (1,0)
  let v : R × R := (0,1)
  obtain ⟨e, he⟩ := H R I (R × R) 2 sh
  obtain ⟨hm, eq⟩ := he (tab (x.val • y) z) (tab u v)
  have hz : (⟨_, hm⟩ : filtration R (fun s => sh = s ∨ before sh s) I (R × R)) = 0 :=
    Subtype.ext (vanishes I x y z u v)
  rw [hz, map_zero, map_eq_zero_iff _ e.injective] at eq
  have test := congrArg (TensorProduct.map (evalSchur (productForm h))
    (evalSchur (area R))) eq
  rw [TensorProduct.map_tmul, eval_tab, eval_tab, map_zero] at test
  have result := congrArg (TensorProduct.lid R R) test
  rw [TensorProduct.lid_tmul, map_zero, smul_eq_mul] at result
  change a*b*c * (1*1 - 0*0) = 0 at result
  exact hn (by simpa using result)
