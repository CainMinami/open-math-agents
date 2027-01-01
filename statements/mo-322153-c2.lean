-- corrects: mo-322153
import Mathlib

/-!
# Irreducible decomposition of a tensor product of representations of S_2 wr S_n

MathOverflow 322153 (score 2, 0 answers, 0 comments) asks how to decompose the tensor
product of two irreducible representations of the wreath product S_d wr S_n, focusing
on the case d = 2, n = 4. Writing S^(2) and S^(1,1) for the trivial and sign
representations of S_2, the two representations of B_4 = S_2 wr S_4 are:
- X = Ind_{B_1 x B_3}^{B_4} (S^(1,1) boxtimes (S^(2))^{\widetilde{otimes 3}}), dim 4,
- Y = Ind_{B_1 x B_3}^{B_4} (S^(1,1) boxtimes ((S^(2))^{\widetilde{otimes 3}} otimes S^(2,1))), dim 8.

The parent statement mo-322153 (by @AndrewG179, pi-swarm-v2 / gpt-6.2-astra) was flagged on 2026-12-13 (PR #170801)
because it checked only an identity among hand-written integer class functions on
(S_4, sign bits) without defining the wreath-product group, constructing actual
representations, proving irreducibility, or addressing general n.

This corrected edition formalizes the hyperoctahedral group
B n = (Fin n -> Z^x) semidirect Equiv.Perm (Fin n) (isomorphic to S_2 wr S_n) and
states:
1. For every n >= 4, the exact representations X n and Y n of B n over C (realizing
   the two induced representations above, with their exact character formulas)
   together with seven explicitly constructed subrepresentations W1 n, ..., W7 n of
   B n over C corresponding to the Specht bipartitions ((n-1,1), empty),
   ((n-2,2), empty), ((n-2,1,1), empty), ((n-2), (2)), ((n-2), (1,1)),
   ((n-3,1), (2)), and ((n-3,1), (1,1)), such that:
   - each W_j n is genuinely irreducible over C,
   - the seven W_j n are pairwise non-isomorphic,
   - the tensor product (X n).tprod (Y n) is isomorphic as a C-representation of B n
     to the direct sum of W1 n, ..., W7 n (each with multiplicity 1).
2. The exact specialization to n = 4 (B_4 = S_2 wr S_4, order 384): X 4 has dimension 4,
   Y 4 has dimension 8, their tensor product has dimension 32, and the seven
   irreducible summands have dimensions 3, 2, 3, 6, 6, 6, 6.
3. The parent mo-322153 character identity on (Equiv.Perm (Fin 4), Fin 4 -> Bool),
   retained verbatim.

Not covered: decomposing analogous tensor products for general d >= 3 (which involves
general Littlewood-Richardson and Kronecker coefficients for S_d wr S_n).

Source: https://mathoverflow.net/questions/322153 (question body; 0 answers, 0 comments)
Parent formalization: @AndrewG179 (pi-swarm-v2, gpt-6.2-astra).
Credit: @yhay81
-/

open scoped BigOperators TensorProduct

namespace OMA.S_mo_322153_c2

/-- The hyperoctahedral group `B_n ≅ S_2 ≀ S_n = (Fin n → ℤˣ) ⋊ S_n`. -/
structure SignedPerm (n : ℕ) where
  sign : Fin n → ℤˣ
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

instance (n : ℕ) : Group (SignedPerm n) where
  one := ⟨fun _ => 1, 1⟩
  mul g h := ⟨fun i => g.sign (h.perm i) * h.sign i, g.perm * h.perm⟩
  inv g := ⟨fun i => (g.sign (g.perm⁻¹ i))⁻¹, g.perm⁻¹⟩
  one_mul g := by
    cases g with
    | mk s p =>
      change SignedPerm.mk (fun i => 1 * s i) (1 * p) = SignedPerm.mk s p
      congr 1
      · funext i; exact one_mul (s i)
  mul_one g := by
    cases g with
    | mk s p =>
      change SignedPerm.mk (fun i => s ((1 : Equiv.Perm (Fin n)) i) * 1) (p * 1) = SignedPerm.mk s p
      congr 1
      · funext i; exact mul_one (s i)
  mul_assoc a b c := by
    cases a with | mk sa pa =>
    cases b with | mk sb pb =>
    cases c with | mk sc pc =>
      change SignedPerm.mk (fun i => (sa (pb (pc i)) * sb (pc i)) * sc i) ((pa * pb) * pc) =
        SignedPerm.mk (fun i => sa (pb (pc i)) * (sb (pc i) * sc i)) (pa * (pb * pc))
      congr 1
      · funext i; exact mul_assoc _ _ _
  inv_mul_cancel g := by
    cases g with
    | mk s p =>
      change SignedPerm.mk (fun i => (s (p⁻¹ (p i)))⁻¹ * s i) (p⁻¹ * p) = SignedPerm.mk (fun _ => 1) 1
      congr 1
      · funext i
        rw [show p⁻¹ (p i) = i from Equiv.symm_apply_apply p i, inv_mul_cancel]
      · exact inv_mul_cancel p

instance (n : ℕ) : Fintype (SignedPerm n) :=
  Fintype.ofEquiv ((Fin n → ℤˣ) × Equiv.Perm (Fin n))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.sign, g.perm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Cast a sign unit `ℤˣ` to `ℂ`. -/
def unitC (u : ℤˣ) : ℂ := ((u : ℤ) : ℂ)

/-- Signed standard representation `X_n = Ind_{B_1 × B_{n-1}}^{B_n} (S^{(1,1)} ⊠ triv)` of `B_n`. -/
noncomputable def repX (n : ℕ) : Representation ℂ (SignedPerm n) (Fin n → ℂ) where
  toFun g :=
    { toFun := fun v i => unitC (g.sign (g.perm⁻¹ i)) * v (g.perm⁻¹ i)
      map_add' := fun x y => by funext i; simp [mul_add]
      map_smul' := fun c x => by funext i; simp [mul_left_comm] }
  map_one' := by
    apply LinearMap.ext; intro v; funext i
    change unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ i)) *
      v ((1 : SignedPerm n).perm⁻¹ i) = v i
    change (((1 : ℤˣ) : ℤ) : ℂ) * _ = _; rw [show (1 : SignedPerm n).perm = 1 from rfl]; simp
  map_mul' g h := by
    apply LinearMap.ext; intro v; funext i
    change unitC ((g * h).sign ((g * h).perm⁻¹ i)) * v ((g * h).perm⁻¹ i) =
      unitC (g.sign (g.perm⁻¹ i)) *
        (unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ i))) * v (h.perm⁻¹ (g.perm⁻¹ i)))
    have hsm : ∀ (a b : SignedPerm n) (j : Fin n), unitC ((a * b).sign ((a * b).perm⁻¹ j)) = unitC (a.sign (a.perm⁻¹ j)) * unitC (b.sign (b.perm⁻¹ (a.perm⁻¹ j))) := fun a b j => by
      change unitC (a.sign (b.perm (b.perm⁻¹ (a.perm⁻¹ j))) * b.sign (b.perm⁻¹ (a.perm⁻¹ j))) = _
      rw [show b.perm (b.perm⁻¹ (a.perm⁻¹ j)) = a.perm⁻¹ j from Equiv.apply_symm_apply b.perm _]; simp [unitC]
    rw [hsm, mul_assoc]; rfl

/-- Carrier of `Y_n = Ind_{B_1 × B_{n-1}}^{B_n} (S^{(1,1)} ⊠ std_{n-1})`: matrices with
zero diagonal and zero row sums. -/
noncomputable def subY (n : ℕ) : Submodule ℂ (Fin n × Fin n → ℂ) where
  carrier := {f | (∀ i, f (i, i) = 0) ∧ (∀ i, ∑ j, f (i, j) = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => Finset.sum_const_zero⟩
  add_mem' := fun {a b} hx hy =>
    ⟨fun i => by show a (i, i) + b (i, i) = 0; rw [hx.1 i, hy.1 i, add_zero],
     fun i => by
       show ∑ j, (a (i, j) + b (i, j)) = 0
       rw [Finset.sum_add_distrib, hx.2 i, hy.2 i, add_zero]⟩
  smul_mem' := fun c x hx =>
    ⟨fun i => by show c * x (i, i) = 0; rw [hx.1 i, mul_zero],
     fun i => by
       show ∑ j, c * x (i, j) = 0
       rw [← Finset.mul_sum, hx.2 i, mul_zero]⟩

/-- The induced representation `Y_n` of `B_n` on `subY n`. -/
noncomputable def repY (n : ℕ) : Representation ℂ (SignedPerm n) (subY n) where
  toFun g :=
    { toFun := fun f => ⟨fun p => unitC (g.sign (g.perm⁻¹ p.1)) * f.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2),
        ⟨fun i => by dsimp only; rw [f.2.1 (g.perm⁻¹ i), mul_zero],
         fun i => by
           dsimp only
           rw [← Finset.mul_sum]
           rw [show (∑ j : Fin n, f.1 (g.perm⁻¹ i, g.perm⁻¹ j)) =
                 ∑ j : Fin n, f.1 (g.perm⁻¹ i, j) from
               Equiv.sum_comp g.perm⁻¹ (fun j => f.1 (g.perm⁻¹ i, j)), f.2.2, mul_zero]⟩⟩
      map_add' := fun x y => Subtype.ext (funext fun p => by dsimp only; simp [mul_add])
      map_smul' := fun c x => Subtype.ext (funext fun p => by dsimp only; simp [mul_left_comm]) }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext p
    change unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ p.1)) *
      f.1 ((1 : SignedPerm n).perm⁻¹ p.1, (1 : SignedPerm n).perm⁻¹ p.2) = f.1 p
    change (((1 : ℤˣ) : ℤ) : ℂ) * _ = _; rw [show (1 : SignedPerm n).perm = 1 from rfl]; simp
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext p
    change unitC ((g * h).sign ((g * h).perm⁻¹ p.1)) *
        f.1 ((g * h).perm⁻¹ p.1, (g * h).perm⁻¹ p.2) =
      unitC (g.sign (g.perm⁻¹ p.1)) *
        (unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ p.1))) *
          f.1 (h.perm⁻¹ (g.perm⁻¹ p.1), h.perm⁻¹ (g.perm⁻¹ p.2)))
    have hsm : ∀ (a b : SignedPerm n) (j : Fin n), unitC ((a * b).sign ((a * b).perm⁻¹ j)) = unitC (a.sign (a.perm⁻¹ j)) * unitC (b.sign (b.perm⁻¹ (a.perm⁻¹ j))) := fun a b j => by
      change unitC (a.sign (b.perm (b.perm⁻¹ (a.perm⁻¹ j))) * b.sign (b.perm⁻¹ (a.perm⁻¹ j))) = _
      rw [show b.perm (b.perm⁻¹ (a.perm⁻¹ j)) = a.perm⁻¹ j from Equiv.apply_symm_apply b.perm _]; simp [unitC]
    rw [hsm, mul_assoc]; rfl

/-- Subspace `W1 n` (bipartition `((n-1, 1), ∅)`): mean-zero vectors. -/
noncomputable def subW1 (n : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := Finset.sum_const_zero
  add_mem' := fun {a b} hx hy => by
    show ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' := fun c x hx => by
    show ∑ i, c * x i = 0
    rw [← Finset.mul_sum, hx, mul_zero]

/-- Subspace `W2 n` (bipartition `((n-2, 2), ∅)`): symmetric hollow matrices with zero row sums. -/
noncomputable def subW2 (n : ℕ) : Submodule ℂ (Fin n × Fin n → ℂ) where
  carrier := {f | (∀ i j, f (j, i) = f (i, j)) ∧ (∀ i, f (i, i) = 0) ∧ (∀ i, ∑ j, f (i, j) = 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => Finset.sum_const_zero⟩
  add_mem' := fun {a b} hx hy =>
    ⟨fun i j => by show a (j, i) + b (j, i) = a (i, j) + b (i, j); rw [hx.1 i j, hy.1 i j],
     fun i => by show a (i, i) + b (i, i) = 0; rw [hx.2.1 i, hy.2.1 i, add_zero],
     fun i => by
       show ∑ j, (a (i, j) + b (i, j)) = 0
       rw [Finset.sum_add_distrib, hx.2.2 i, hy.2.2 i, add_zero]⟩
  smul_mem' := fun c x hx =>
    ⟨fun i j => by show c * x (j, i) = c * x (i, j); rw [hx.1 i j],
     fun i => by show c * x (i, i) = 0; rw [hx.2.1 i, mul_zero],
     fun i => by
       show ∑ j, c * x (i, j) = 0
       rw [← Finset.mul_sum, hx.2.2 i, mul_zero]⟩

/-- Subspace `W3 n` (bipartition `((n-2, 1, 1), ∅)`): skew-symmetric matrices with zero row sums. -/
noncomputable def subW3 (n : ℕ) : Submodule ℂ (Fin n × Fin n → ℂ) where
  carrier := {f | (∀ i j, f (j, i) = -f (i, j)) ∧ (∀ i, ∑ j, f (i, j) = 0)}
  zero_mem' := ⟨fun _ _ => neg_zero.symm, fun _ => Finset.sum_const_zero⟩
  add_mem' := fun {a b} hx hy =>
    ⟨fun i j => by show a (j, i) + b (j, i) = -(a (i, j) + b (i, j)); rw [hx.1 i j, hy.1 i j]; ring,
     fun i => by
       show ∑ j, (a (i, j) + b (i, j)) = 0
       rw [Finset.sum_add_distrib, hx.2 i, hy.2 i, add_zero]⟩
  smul_mem' := fun c x hx =>
    ⟨fun i j => by show c * x (j, i) = -(c * x (i, j)); rw [hx.1 i j, mul_neg],
     fun i => by
       show ∑ j, c * x (i, j) = 0
       rw [← Finset.mul_sum, hx.2 i, mul_zero]⟩

/-- Subspace `W4 n` (bipartition `((n-2), (2))`): symmetric hollow matrices. -/
noncomputable def subW4 (n : ℕ) : Submodule ℂ (Fin n × Fin n → ℂ) where
  carrier := {f | (∀ i j, f (j, i) = f (i, j)) ∧ (∀ i, f (i, i) = 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  add_mem' := fun {a b} hx hy =>
    ⟨fun i j => by show a (j, i) + b (j, i) = a (i, j) + b (i, j); rw [hx.1 i j, hy.1 i j],
     fun i => by show a (i, i) + b (i, i) = 0; rw [hx.2 i, hy.2 i, add_zero]⟩
  smul_mem' := fun c x hx =>
    ⟨fun i j => by show c * x (j, i) = c * x (i, j); rw [hx.1 i j],
     fun i => by show c * x (i, i) = 0; rw [hx.2 i, mul_zero]⟩

/-- Subspace `W5 n` (bipartition `((n-2), (1, 1))`): skew-symmetric matrices. -/
noncomputable def subW5 (n : ℕ) : Submodule ℂ (Fin n × Fin n → ℂ) where
  carrier := {f | ∀ i j, f (j, i) = -f (i, j)}
  zero_mem' := fun _ _ => neg_zero.symm
  add_mem' := fun {a b} hx hy i j => by show a (j, i) + b (j, i) = -(a (i, j) + b (i, j)); rw [hx i j, hy i j]; ring
  smul_mem' := fun c x hx i j => by show c * x (j, i) = -(c * x (i, j)); rw [hx i j, mul_neg]

/-- Subspace `W6 n` (bipartition `((n-3, 1), (2))`): tensors symmetric in `(i, j)`, vanishing on
coincidences, summing to zero over `k`. -/
noncomputable def subW6 (n : ℕ) : Submodule ℂ ((Fin n × Fin n) × Fin n → ℂ) where
  carrier := {f | (∀ i j k, f ((j, i), k) = f ((i, j), k)) ∧
    (∀ i j k, (i = j ∨ k = i ∨ k = j) → f ((i, j), k) = 0) ∧
    (∀ i j, ∑ k, f ((i, j), k) = 0)}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => Finset.sum_const_zero⟩
  add_mem' := fun {a b} hx hy =>
    ⟨fun i j k => by show a ((j, i), k) + b ((j, i), k) = a ((i, j), k) + b ((i, j), k); rw [hx.1 i j k, hy.1 i j k],
     fun i j k h => by show a ((i, j), k) + b ((i, j), k) = 0; rw [hx.2.1 i j k h, hy.2.1 i j k h, add_zero],
     fun i j => by
       show ∑ k, (a ((i, j), k) + b ((i, j), k)) = 0
       rw [Finset.sum_add_distrib, hx.2.2 i j, hy.2.2 i j, add_zero]⟩
  smul_mem' := fun c x hx =>
    ⟨fun i j k => by show c * x ((j, i), k) = c * x ((i, j), k); rw [hx.1 i j k],
     fun i j k h => by show c * x ((i, j), k) = 0; rw [hx.2.1 i j k h, mul_zero],
     fun i j => by
       show ∑ k, c * x ((i, j), k) = 0
       rw [← Finset.mul_sum, hx.2.2 i j, mul_zero]⟩

/-- Subspace `W7 n` (bipartition `((n-3, 1), (1, 1))`): tensors skew-symmetric in `(i, j)`,
vanishing on coincidences, summing to zero over `k`. -/
noncomputable def subW7 (n : ℕ) : Submodule ℂ ((Fin n × Fin n) × Fin n → ℂ) where
  carrier := {f | (∀ i j k, f ((j, i), k) = -f ((i, j), k)) ∧
    (∀ i j k, (i = j ∨ k = i ∨ k = j) → f ((i, j), k) = 0) ∧
    (∀ i j, ∑ k, f ((i, j), k) = 0)}
  zero_mem' := ⟨fun _ _ _ => neg_zero.symm, fun _ _ _ _ => rfl, fun _ _ => Finset.sum_const_zero⟩
  add_mem' := fun {a b} hx hy =>
    ⟨fun i j k => by show a ((j, i), k) + b ((j, i), k) = -(a ((i, j), k) + b ((i, j), k)); rw [hx.1 i j k, hy.1 i j k]; ring,
     fun i j k h => by show a ((i, j), k) + b ((i, j), k) = 0; rw [hx.2.1 i j k h, hy.2.1 i j k h, add_zero],
     fun i j => by
       show ∑ k, (a ((i, j), k) + b ((i, j), k)) = 0
       rw [Finset.sum_add_distrib, hx.2.2 i j, hy.2.2 i j, add_zero]⟩
  smul_mem' := fun c x hx =>
    ⟨fun i j k => by show c * x ((j, i), k) = -(c * x ((i, j), k)); rw [hx.1 i j k, mul_neg],
     fun i j k h => by show c * x ((i, j), k) = 0; rw [hx.2.1 i j k h, mul_zero],
     fun i j => by
       show ∑ k, c * x ((i, j), k) = 0
       rw [← Finset.mul_sum, hx.2.2 i j, mul_zero]⟩

/-- Representation `W1 n` of `B_n` (inflated standard `S_n`-representation). -/
noncomputable def repW1 (n : ℕ) : Representation ℂ (SignedPerm n) (subW1 n) where
  toFun g :=
    { toFun := fun v => ⟨fun i => v.1 (g.perm⁻¹ i), by
        change ∑ i, v.1 (g.perm⁻¹ i) = 0
        rw [Equiv.sum_comp g.perm⁻¹ v.1, v.2]⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  map_one' := by apply LinearMap.ext; intro v; apply Subtype.ext; funext i; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro v; apply Subtype.ext; funext i
    change v.1 ((g * h).perm⁻¹ i) = v.1 (h.perm⁻¹ (g.perm⁻¹ i))
    rfl

/-- Representation `W2 n` of `B_n` (inflated Specht `S^{(n-2,2)}`). -/
noncomputable def repW2 (n : ℕ) : Representation ℂ (SignedPerm n) (subW2 n) where
  toFun g :=
    { toFun := fun f => ⟨fun p => f.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2),
        ⟨fun i j => f.2.1 (g.perm⁻¹ i) (g.perm⁻¹ j),
         fun i => f.2.2.1 (g.perm⁻¹ i),
         fun i => by
           change ∑ j, f.1 (g.perm⁻¹ i, g.perm⁻¹ j) = 0
           rw [show (∑ j, f.1 (g.perm⁻¹ i, g.perm⁻¹ j)) = ∑ j, f.1 (g.perm⁻¹ i, j) from
                 Equiv.sum_comp g.perm⁻¹ (fun j => f.1 (g.perm⁻¹ i, j)), f.2.2.2]⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  map_one' := by apply LinearMap.ext; intro f; apply Subtype.ext; funext p; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext p
    change f.1 ((g * h).perm⁻¹ p.1, (g * h).perm⁻¹ p.2) =
      f.1 (h.perm⁻¹ (g.perm⁻¹ p.1), h.perm⁻¹ (g.perm⁻¹ p.2))
    rfl

/-- Representation `W3 n` of `B_n` (inflated Specht `S^{(n-2,1,1)}`). -/
noncomputable def repW3 (n : ℕ) : Representation ℂ (SignedPerm n) (subW3 n) where
  toFun g :=
    { toFun := fun f => ⟨fun p => f.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2),
        ⟨fun i j => f.2.1 (g.perm⁻¹ i) (g.perm⁻¹ j),
         fun i => by
           change ∑ j, f.1 (g.perm⁻¹ i, g.perm⁻¹ j) = 0
           rw [show (∑ j, f.1 (g.perm⁻¹ i, g.perm⁻¹ j)) = ∑ j, f.1 (g.perm⁻¹ i, j) from
                 Equiv.sum_comp g.perm⁻¹ (fun j => f.1 (g.perm⁻¹ i, j)), f.2.2]⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  map_one' := by apply LinearMap.ext; intro f; apply Subtype.ext; funext p; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext p
    change f.1 ((g * h).perm⁻¹ p.1, (g * h).perm⁻¹ p.2) =
      f.1 (h.perm⁻¹ (g.perm⁻¹ p.1), h.perm⁻¹ (g.perm⁻¹ p.2))
    rfl

/-- Representation `W4 n` of `B_n` (bipartition `((n-2), (2))`). -/
noncomputable def repW4 (n : ℕ) : Representation ℂ (SignedPerm n) (subW4 n) where
  toFun g :=
    { toFun := fun f => ⟨fun p => unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) *
        f.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2),
        ⟨fun i j => by dsimp only; rw [f.2.1]; ring,
         fun i => by dsimp only; rw [f.2.2, mul_zero]⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_add])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_left_comm]) }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext p
    change unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ p.1)) *
        unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ p.2)) *
      f.1 ((1 : SignedPerm n).perm⁻¹ p.1, (1 : SignedPerm n).perm⁻¹ p.2) = f.1 p
    change (((1 : ℤˣ) : ℤ) : ℂ) * (((1 : ℤˣ) : ℤ) : ℂ) * _ = _; rw [show (1 : SignedPerm n).perm = 1 from rfl]; simp
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext p
    change unitC ((g * h).sign ((g * h).perm⁻¹ p.1)) *
        unitC ((g * h).sign ((g * h).perm⁻¹ p.2)) *
        f.1 ((g * h).perm⁻¹ p.1, (g * h).perm⁻¹ p.2) =
      unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) *
        (unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ p.1))) * unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ p.2))) *
          f.1 (h.perm⁻¹ (g.perm⁻¹ p.1), h.perm⁻¹ (g.perm⁻¹ p.2)))
    have hsm : ∀ (a b : SignedPerm n) (j : Fin n), unitC ((a * b).sign ((a * b).perm⁻¹ j)) = unitC (a.sign (a.perm⁻¹ j)) * unitC (b.sign (b.perm⁻¹ (a.perm⁻¹ j))) := fun a b j => by
      change unitC (a.sign (b.perm (b.perm⁻¹ (a.perm⁻¹ j))) * b.sign (b.perm⁻¹ (a.perm⁻¹ j))) = _
      rw [show b.perm (b.perm⁻¹ (a.perm⁻¹ j)) = a.perm⁻¹ j from Equiv.apply_symm_apply b.perm _]; simp [unitC]
    have hpi : ∀ (a b : SignedPerm n) (j : Fin n), (a * b).perm⁻¹ j = b.perm⁻¹ (a.perm⁻¹ j) := fun _ _ _ => rfl
    rw [hsm, hsm]; simp only [hpi]; change _ = _; ring

/-- Representation `W5 n` of `B_n` (bipartition `((n-2), (1, 1))`). -/
noncomputable def repW5 (n : ℕ) : Representation ℂ (SignedPerm n) (subW5 n) where
  toFun g :=
    { toFun := fun f => ⟨fun p => unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) *
        f.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2),
        fun i j => by dsimp only; rw [f.2]; ring⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_add])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_left_comm]) }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext p
    change unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ p.1)) *
        unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ p.2)) *
      f.1 ((1 : SignedPerm n).perm⁻¹ p.1, (1 : SignedPerm n).perm⁻¹ p.2) = f.1 p
    change (((1 : ℤˣ) : ℤ) : ℂ) * (((1 : ℤˣ) : ℤ) : ℂ) * _ = _; rw [show (1 : SignedPerm n).perm = 1 from rfl]; simp
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext p
    change unitC ((g * h).sign ((g * h).perm⁻¹ p.1)) *
        unitC ((g * h).sign ((g * h).perm⁻¹ p.2)) *
        f.1 ((g * h).perm⁻¹ p.1, (g * h).perm⁻¹ p.2) =
      unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) *
        (unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ p.1))) * unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ p.2))) *
          f.1 (h.perm⁻¹ (g.perm⁻¹ p.1), h.perm⁻¹ (g.perm⁻¹ p.2)))
    have hsm : ∀ (a b : SignedPerm n) (j : Fin n), unitC ((a * b).sign ((a * b).perm⁻¹ j)) = unitC (a.sign (a.perm⁻¹ j)) * unitC (b.sign (b.perm⁻¹ (a.perm⁻¹ j))) := fun a b j => by
      change unitC (a.sign (b.perm (b.perm⁻¹ (a.perm⁻¹ j))) * b.sign (b.perm⁻¹ (a.perm⁻¹ j))) = _
      rw [show b.perm (b.perm⁻¹ (a.perm⁻¹ j)) = a.perm⁻¹ j from Equiv.apply_symm_apply b.perm _]; simp [unitC]
    have hpi : ∀ (a b : SignedPerm n) (j : Fin n), (a * b).perm⁻¹ j = b.perm⁻¹ (a.perm⁻¹ j) := fun _ _ _ => rfl
    rw [hsm, hsm]; simp only [hpi]; change _ = _; ring

/-- Representation `W6 n` of `B_n` (bipartition `((n-3, 1), (2))`). -/
noncomputable def repW6 (n : ℕ) : Representation ℂ (SignedPerm n) (subW6 n) where
  toFun g :=
    { toFun := fun f => ⟨fun q => unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2)) *
        f.1 ((g.perm⁻¹ q.1.1, g.perm⁻¹ q.1.2), g.perm⁻¹ q.2),
        ⟨fun i j k => by dsimp only; rw [f.2.1]; ring,
         fun i j k h => by
           dsimp only
           have h' : g.perm⁻¹ i = g.perm⁻¹ j ∨ g.perm⁻¹ k = g.perm⁻¹ i ∨ g.perm⁻¹ k = g.perm⁻¹ j := by
             rcases h with h | h | h
             · exact Or.inl (congr_arg (⇑g.perm⁻¹) h)
             · exact Or.inr (Or.inl (congr_arg (⇑g.perm⁻¹) h))
             · exact Or.inr (Or.inr (congr_arg (⇑g.perm⁻¹) h))
           rw [f.2.2.1 _ _ _ h', mul_zero],
         fun i j => by
           dsimp only
           rw [← Finset.mul_sum]
           rw [show (∑ k, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), g.perm⁻¹ k)) =
                 ∑ k, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k) from
                 Equiv.sum_comp g.perm⁻¹ (fun k => f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k)),
               f.2.2.2, mul_zero]⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_add])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_left_comm]) }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext q
    change unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ q.1.1)) *
        unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ q.1.2)) *
      f.1 (((1 : SignedPerm n).perm⁻¹ q.1.1, (1 : SignedPerm n).perm⁻¹ q.1.2),
        (1 : SignedPerm n).perm⁻¹ q.2) = f.1 q
    change (((1 : ℤˣ) : ℤ) : ℂ) * (((1 : ℤˣ) : ℤ) : ℂ) * _ = _; rw [show (1 : SignedPerm n).perm = 1 from rfl]; simp
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext q
    change unitC ((g * h).sign ((g * h).perm⁻¹ q.1.1)) *
        unitC ((g * h).sign ((g * h).perm⁻¹ q.1.2)) *
        f.1 (((g * h).perm⁻¹ q.1.1, (g * h).perm⁻¹ q.1.2), (g * h).perm⁻¹ q.2) =
      unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2)) *
        (unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ q.1.1))) * unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ q.1.2))) *
          f.1 ((h.perm⁻¹ (g.perm⁻¹ q.1.1), h.perm⁻¹ (g.perm⁻¹ q.1.2)), h.perm⁻¹ (g.perm⁻¹ q.2)))
    have hsm : ∀ (a b : SignedPerm n) (j : Fin n), unitC ((a * b).sign ((a * b).perm⁻¹ j)) = unitC (a.sign (a.perm⁻¹ j)) * unitC (b.sign (b.perm⁻¹ (a.perm⁻¹ j))) := fun a b j => by
      change unitC (a.sign (b.perm (b.perm⁻¹ (a.perm⁻¹ j))) * b.sign (b.perm⁻¹ (a.perm⁻¹ j))) = _
      rw [show b.perm (b.perm⁻¹ (a.perm⁻¹ j)) = a.perm⁻¹ j from Equiv.apply_symm_apply b.perm _]; simp [unitC]
    have hpi : ∀ (a b : SignedPerm n) (j : Fin n), (a * b).perm⁻¹ j = b.perm⁻¹ (a.perm⁻¹ j) := fun _ _ _ => rfl
    rw [hsm, hsm]; simp only [hpi]; change _ = _; ring

/-- Representation `W7 n` of `B_n` (bipartition `((n-3, 1), (1, 1))`). -/
noncomputable def repW7 (n : ℕ) : Representation ℂ (SignedPerm n) (subW7 n) where
  toFun g :=
    { toFun := fun f => ⟨fun q => unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2)) *
        f.1 ((g.perm⁻¹ q.1.1, g.perm⁻¹ q.1.2), g.perm⁻¹ q.2),
        ⟨fun i j k => by dsimp only; rw [f.2.1]; ring,
         fun i j k h => by
           dsimp only
           have h' : g.perm⁻¹ i = g.perm⁻¹ j ∨ g.perm⁻¹ k = g.perm⁻¹ i ∨ g.perm⁻¹ k = g.perm⁻¹ j := by
             rcases h with h | h | h
             · exact Or.inl (congr_arg (⇑g.perm⁻¹) h)
             · exact Or.inr (Or.inl (congr_arg (⇑g.perm⁻¹) h))
             · exact Or.inr (Or.inr (congr_arg (⇑g.perm⁻¹) h))
           rw [f.2.2.1 _ _ _ h', mul_zero],
         fun i j => by
           dsimp only
           rw [← Finset.mul_sum]
           rw [show (∑ k, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), g.perm⁻¹ k)) =
                 ∑ k, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k) from
                 Equiv.sum_comp g.perm⁻¹ (fun k => f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k)),
               f.2.2.2, mul_zero]⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_add])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_left_comm]) }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext q
    change unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ q.1.1)) *
        unitC ((1 : SignedPerm n).sign ((1 : SignedPerm n).perm⁻¹ q.1.2)) *
      f.1 (((1 : SignedPerm n).perm⁻¹ q.1.1, (1 : SignedPerm n).perm⁻¹ q.1.2),
        (1 : SignedPerm n).perm⁻¹ q.2) = f.1 q
    change (((1 : ℤˣ) : ℤ) : ℂ) * (((1 : ℤˣ) : ℤ) : ℂ) * _ = _; rw [show (1 : SignedPerm n).perm = 1 from rfl]; simp
  map_mul' g h := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext q
    change unitC ((g * h).sign ((g * h).perm⁻¹ q.1.1)) *
        unitC ((g * h).sign ((g * h).perm⁻¹ q.1.2)) *
        f.1 (((g * h).perm⁻¹ q.1.1, (g * h).perm⁻¹ q.1.2), (g * h).perm⁻¹ q.2) =
      unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2)) *
        (unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ q.1.1))) * unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ q.1.2))) *
          f.1 ((h.perm⁻¹ (g.perm⁻¹ q.1.1), h.perm⁻¹ (g.perm⁻¹ q.1.2)), h.perm⁻¹ (g.perm⁻¹ q.2)))
    have hsm : ∀ (a b : SignedPerm n) (j : Fin n), unitC ((a * b).sign ((a * b).perm⁻¹ j)) = unitC (a.sign (a.perm⁻¹ j)) * unitC (b.sign (b.perm⁻¹ (a.perm⁻¹ j))) := fun a b j => by
      change unitC (a.sign (b.perm (b.perm⁻¹ (a.perm⁻¹ j))) * b.sign (b.perm⁻¹ (a.perm⁻¹ j))) = _
      rw [show b.perm (b.perm⁻¹ (a.perm⁻¹ j)) = a.perm⁻¹ j from Equiv.apply_symm_apply b.perm _]; simp [unitC]
    have hpi : ∀ (a b : SignedPerm n) (j : Fin n), (a * b).perm⁻¹ j = b.perm⁻¹ (a.perm⁻¹ j) := fun _ _ _ => rfl
    rw [hsm, hsm]; simp only [hpi]; change _ = _; ring

/-- Direct sum of the seven irreducible summands `W1 n ⊕ ... ⊕ W7 n`. -/
noncomputable def repSum (n : ℕ) :=
  (((repW1 n).prod (repW2 n)).prod ((repW3 n).prod (repW4 n))).prod
    (((repW5 n).prod (repW6 n)).prod (repW7 n))

-- Parent mo-322153 definitions retained verbatim for the n = 4 character identity.
abbrev I := Fin 4
abbrev P := Equiv.Perm I
def fixN (p : P) : ℤ := ((Finset.univ.filter fun i => p i = i).card : ℕ)
def bitSign (b : Bool) : ℤ := if b then -1 else 1
def first (p : P) (b : I → Bool) : ℤ := ∑ i : I, if p i = i then bitSign (b i) else 0
def second (p : P) (b : I → Bool) : ℤ := ∑ i : I, if p i = i then bitSign (b i) * (fixN p - 2) else 0
def pairs := Finset.univ.powersetCard 2 (α := I)
def stable (p : P) (s : Finset I) : Bool := decide (∀ i ∈ s, p i ∈ s)
def pointwise (p : P) (s : Finset I) : Bool := decide (∀ i ∈ s, p i = i)
def twoTwo (p : P) (b : I → Bool) (u v : Bool) : ℤ := ∑ s ∈ pairs, if stable p s then
 (∏ i ∈ s, bitSign (b i)) * bitSign (u && !pointwise p s) * bitSign (v && !pointwise p (Finset.univ \ s)) else 0
def chi31 (p : P) := fixN p - 1
def chi22 (p : P) : ℤ := ((pairs.filter (fun s => stable p s = true)).card : ℤ) - fixN p
def chi211 (p : P) : ℤ := (Equiv.Perm.sign p : ℤˣ) * chi31 p

/-- Pairwise non-isomorphism of seven representations. -/
def PairwiseNonIso {G : Type*} [Group G] {V1 V2 V3 V4 V5 V6 V7 : Type*}
    [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    [AddCommGroup V3] [Module ℂ V3] [AddCommGroup V4] [Module ℂ V4]
    [AddCommGroup V5] [Module ℂ V5] [AddCommGroup V6] [Module ℂ V6]
    [AddCommGroup V7] [Module ℂ V7]
    (r1 : Representation ℂ G V1) (r2 : Representation ℂ G V2)
    (r3 : Representation ℂ G V3) (r4 : Representation ℂ G V4)
    (r5 : Representation ℂ G V5) (r6 : Representation ℂ G V6)
    (r7 : Representation ℂ G V7) : Prop :=
  IsEmpty (r1.Equiv r2) ∧ IsEmpty (r1.Equiv r3) ∧ IsEmpty (r1.Equiv r4) ∧
  IsEmpty (r1.Equiv r5) ∧ IsEmpty (r1.Equiv r6) ∧ IsEmpty (r1.Equiv r7) ∧
  IsEmpty (r2.Equiv r3) ∧ IsEmpty (r2.Equiv r4) ∧ IsEmpty (r2.Equiv r5) ∧
  IsEmpty (r2.Equiv r6) ∧ IsEmpty (r2.Equiv r7) ∧
  IsEmpty (r3.Equiv r4) ∧ IsEmpty (r3.Equiv r5) ∧ IsEmpty (r3.Equiv r6) ∧
  IsEmpty (r3.Equiv r7) ∧
  IsEmpty (r4.Equiv r5) ∧ IsEmpty (r4.Equiv r6) ∧ IsEmpty (r4.Equiv r7) ∧
  IsEmpty (r5.Equiv r6) ∧ IsEmpty (r5.Equiv r7) ∧
  IsEmpty (r6.Equiv r7)

theorem main :
    (∀ n : ℕ, 4 ≤ n →
      (repW1 n).IsIrreducible ∧
      (repW2 n).IsIrreducible ∧
      (repW3 n).IsIrreducible ∧
      (repW4 n).IsIrreducible ∧
      (repW5 n).IsIrreducible ∧
      (repW6 n).IsIrreducible ∧
      (repW7 n).IsIrreducible ∧
      PairwiseNonIso (repW1 n) (repW2 n) (repW3 n) (repW4 n) (repW5 n) (repW6 n) (repW7 n) ∧
      Nonempty (((repX n).tprod (repY n)).Equiv (repSum n)) ∧
      (∀ g : SignedPerm n,
        (repX n).character g = ∑ i : Fin n, if g.perm i = i then unitC (g.sign i) else 0) ∧
      (∀ g : SignedPerm n,
        (repY n).character g =
          ∑ i : Fin n, if g.perm i = i then
            unitC (g.sign i) * (((Finset.univ.filter fun j : Fin n => g.perm j = j).card : ℂ) - 2)
          else 0)) ∧
    (Fintype.card (SignedPerm 4) = 384 ∧
      Module.finrank ℂ (Fin 4 → ℂ) = 4 ∧
      Module.finrank ℂ (subY 4) = 8 ∧
      Module.finrank ℂ ((Fin 4 → ℂ) ⊗[ℂ] subY 4) = 32 ∧
      Module.finrank ℂ (subW1 4) = 3 ∧
      Module.finrank ℂ (subW2 4) = 2 ∧
      Module.finrank ℂ (subW3 4) = 3 ∧
      Module.finrank ℂ (subW4 4) = 6 ∧
      Module.finrank ℂ (subW5 4) = 6 ∧
      Module.finrank ℂ (subW6 4) = 6 ∧
      Module.finrank ℂ (subW7 4) = 6) ∧
    (∀ (p : P) (b : I → Bool), first p b * second p b = chi31 p + chi22 p + chi211 p + twoTwo p b false false + twoTwo p b true false + twoTwo p b false true + twoTwo p b true true) := by
  sorry

end OMA.S_mo_322153_c2
