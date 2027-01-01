-- corrects: mo-279072
import Mathlib

/-!
# 任意模上的典范 Cauchy 滤过

原题 https://mathoverflow.net/questions/279072 的 Question 1 精确版。
沿用 @romechenko 的列交换关系和双行列式定义。分拆按行长记录，
但滤过按列高序列的字典序从大到小加入各形状。因此在二次情形，
先加入形状 (1,1) 的行列式，再加入形状 (2) 的一次元乘积。

所有生成元在对称代数中均为 n 次齐次元。所求同构须在纯表上
与双行列式映射一致。
-/

open scoped TensorProduct

namespace OMA.S_mo_279072_c2

def height {n : ℕ} (shape : Nat.Partition n) (j : Fin n) : ℕ :=
  (shape.parts.filter fun r => j.val < r).card

abbrev Tableau {n : ℕ} (shape : Nat.Partition n) (E : Type*) :=
  (Σ j : Fin n, Fin (height shape j)) → E

abbrev ColumnTensor (R : Type*) [CommRing R] {n : ℕ} (shape : Nat.Partition n)
    (E : Type*) [AddCommGroup E] [Module R E] :=
  ⨂[R] j : Fin n, ⋀[R]^(height shape j) E

noncomputable local instance columnGroup (R : Type*) [CommRing R] {n : ℕ}
    (shape : Nat.Partition n) (E : Type*) [AddCommGroup E] [Module R E] :
    AddCommGroup (ColumnTensor R shape E) :=
  Module.addCommMonoidToAddCommGroup R

noncomputable def columnTensor (R : Type*) [CommRing R] {n : ℕ}
    {shape : Nat.Partition n} {E : Type*} [AddCommGroup E] [Module R E]
    (t : Tableau shape E) : ColumnTensor R shape E :=
  PiTensorProduct.tprod R fun j => exteriorPower.ιMulti R (height shape j) (fun i => t ⟨j, i⟩)

def position {m : ℕ} (I : Finset (Fin m)) (i : Fin m) : ℕ :=
  (I.filter fun k => k < i).card

def exchange {n : ℕ} {shape : Nat.Partition n} {E : Type*} [AddCommGroup E]
    (t : Tableau shape E) (i j : Fin n)
    (I : Finset (Fin (height shape i))) (J : Finset (Fin (height shape j))) :
    Tableau shape E :=
  fun a =>
    if h : a.1 = i then
      let u := Fin.cast (congrArg (height shape) h) a.2
      if u ∈ I then ∑ v ∈ J.filter (fun v => position J v = position I u), t ⟨j, v⟩
      else t a
    else if h : a.1 = j then
      let v := Fin.cast (congrArg (height shape) h) a.2
      if v ∈ J then ∑ u ∈ I.filter (fun u => position I u = position J v), t ⟨i, u⟩
      else t a
    else t a

noncomputable def relations (R : Type*) [CommRing R] {n : ℕ}
    (shape : Nat.Partition n) (E : Type*) [AddCommGroup E] [Module R E] :
    Submodule R (ColumnTensor R shape E) :=
  Submodule.span R {x | ∃ (t : Tableau shape E) (i j : Fin n), i < j ∧
    ∃ J : Finset (Fin (height shape j)),
      x = columnTensor R t -
        (∑ I ∈ (Finset.univ : Finset (Fin (height shape i))).powersetCard J.card,
          columnTensor R (exchange t i j I J))}

abbrev Schur (R : Type*) [CommRing R] {n : ℕ} (shape : Nat.Partition n)
    (E : Type*) [AddCommGroup E] [Module R E] :=
  ColumnTensor R shape E ⧸ relations R shape E

noncomputable def bidet (R : Type*) [CommRing R] {n : ℕ} {shape : Nat.Partition n}
    {F G : Type*} [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G]
    (f : Tableau shape F) (g : Tableau shape G) : SymmetricAlgebra R (F ⊗[R] G) :=
  ∏ j : Fin n, Matrix.det (Matrix.of fun a b : Fin (height shape j) =>
    SymmetricAlgebra.ι R (F ⊗[R] G) (TensorProduct.tmul R (f ⟨j, a⟩) (g ⟨j, b⟩)))

def before {n : ℕ} (a b : Nat.Partition n) : Prop :=
  List.Lex (· < ·) (List.ofFn (height a)) (List.ofFn (height b))

noncomputable def filtration (R : Type*) [CommRing R] {n : ℕ}
    (s : Nat.Partition n → Prop) (F G : Type*)
    [AddCommGroup F] [AddCommGroup G] [Module R F] [Module R G] :
    Submodule R (SymmetricAlgebra R (F ⊗[R] G)) :=
  Submodule.span R {x | ∃ (shape : Nat.Partition n), s shape ∧
    ∃ (f : Tableau shape F) (g : Tableau shape G), x = bidet R f g}

theorem main :
    ∀ (R : Type) [CommRing R] (F G : Type) [AddCommGroup F] [AddCommGroup G]
      [Module R F] [Module R G] (n : ℕ) (shape : Nat.Partition n),
      let M := filtration R (fun s => shape = s ∨ before shape s) F G
      let N := (filtration R (before shape) F G).comap M.subtype
      ∃ e : (Schur R shape F ⊗[R] Schur R shape G) ≃ₗ[R] (M ⧸ N),
        ∀ (f : Tableau shape F) (g : Tableau shape G), ∃ hx : bidet R f g ∈ M,
          e (TensorProduct.tmul R ((relations R shape F).mkQ (columnTensor R f))
            ((relations R shape G).mkQ (columnTensor R g))) = N.mkQ ⟨bidet R f g, hx⟩ := by
  sorry

end OMA.S_mo_279072_c2
