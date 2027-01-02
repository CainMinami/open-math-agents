-- corrects: mo-404347
import Mathlib

/-!
MathOverflow 404347 (https://mathoverflow.net/questions/404347).

采用 Lubin–Tate 分点塔的逐层 Eisenstein 表示。R n 是 K_n 的整数环，
K_n 取其分式域。π n 是同一基域素元在各层的像。选取相容的本原分点 t n，
第一层添加 f(X)/X 的根，以后添加 f(X) - t n 的根，其中 f(X) = X^q + πX。
本原分点生成该层全部分点，且作为素元生成整数环。参见 Kedlaya,
Class field theory, Lemma 4.6.12 和 Corollary 4.6.13。
IsAdjoinRootMonic 表示上述多项式给出的商环，不对迹像作任何假设。

原题只要求各项属于域。另单独给出逐项整时的判据和乘以 π 的幂后的判据。
-/

namespace OMA.S_mo_404347_c2

open Polynomial IsLocalRing

noncomputable def stepPoly {A : Type} [CommRing A] (q n : ℕ) (p t : A) : A[X] :=
  if n = 0 then X ^ (q - 1) + C p else X ^ q + (C p * X - C t)

noncomputable def fieldTrace (A B : Type) [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [FaithfulSMul A B] : FractionRing B → FractionRing A :=
  letI : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra _ _
  Algebra.trace (FractionRing A) (FractionRing B)

def Compatible (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, IsDomain (R n)]
    [∀ n, Algebra (R n) (R (n+1))] [∀ n, FaithfulSMul (R n) (R (n+1))]
    (a : ∀ n, FractionRing (R n)) : Prop :=
  ∀ n, fieldTrace (R n) (R (n+1)) (a (n+1)) = a n

def IntegralEntry (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, IsDomain (R n)]
    [∀ n, Algebra (R n) (R (n+1))] [∀ n, FaithfulSMul (R n) (R (n+1))]
    (n : ℕ) (α : FractionRing (R n)) : Prop :=
  ∃ a, Compatible R a ∧ a n = α ∧
    ∀ i, ∃ x : R i, algebraMap (R i) (FractionRing (R i)) x = a i

theorem main :
    ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, IsDomain (R n)]
      [∀ n, IsDiscreteValuationRing (R n)]
      [IsAdicComplete (maximalIdeal (R 0)) (R 0)] [Fintype (ResidueField (R 0))]
      [∀ n, Algebra (R n) (R (n+1))] [∀ n, FaithfulSMul (R n) (R (n+1))]
      (q : ℕ) (π t : ∀ n, R n),
      q = Fintype.card (ResidueField (R 0)) →
      Irreducible (π 0) → (∀ n, algebraMap (R n) (R (n+1)) (π n) = π (n+1)) →
      t 0 = 0 →
      (∀ n, ∃ h : IsAdjoinRootMonic (R (n+1)) (stepPoly q n (π n) (t n)),
        h.root = t (n+1)) →
      (∀ n, 0 < n → ∀ y : R n,
        (∃ x : R (n+1), Algebra.trace (R n) (R (n+1)) x = y) ↔ π n ∣ y) ∧
      ∀ (n : ℕ) (α : FractionRing (R n)),
        (∃ a, Compatible R a ∧ a n = α) ∧
        (IntegralEntry R n α ↔ α = 0) ∧
        ((∃ k : ℕ, IntegralEntry R n
          (algebraMap (R n) (FractionRing (R n)) (π n) ^ k * α)) ↔ α = 0) := by sorry

end OMA.S_mo_404347_c2
