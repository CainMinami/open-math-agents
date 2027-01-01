-- corrects: mo-358036
import Mathlib

/-!
For https://mathoverflow.net/questions/358036 we give a universal characterization
of the argument of evaluation. In the length completion of the tensor coalgebra
on the desuspension, cutting at every position determines a group-like series
uniquely from its cogenerator. Its bar boundary vanishes precisely for MC inputs.
Thus the operation is restriction along the coalgebra point from the ground ring.
Only finite cochains are paired, so no topology on the coefficients is needed.
-/
namespace OMA.S_mo_358036_c2
open scoped TensorProduct
open PiTensorProduct
noncomputable section

variable {k A M : Type} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

def sign (k : Type) [CommRing k] (i : ℤ) : k := if Even i then 1 else -1

structure Data (k A M : Type) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] where
  GA : ℤ → Submodule k A
  GM : ℤ → Submodule k M
  dA : A →ₗ[k] A
  dM : M →ₗ[k] M
  l : A →ₗ[k] M →ₗ[k] M
  r : M →ₗ[k] A →ₗ[k] M
  gradedA : DirectSum.IsInternal GA
  gradedM : DirectSum.IsInternal GM
  unit : (1 : A) ∈ GA 0
  prod : ∀ i j x y, x ∈ GA i → y ∈ GA j → x*y ∈ GA (i+j)
  left : ∀ i j x m, x ∈ GA i → m ∈ GM j → l x m ∈ GM (i+j)
  right : ∀ i j m x, m ∈ GM i → x ∈ GA j → r m x ∈ GM (i+j)
  lu : ∀ m, l 1 m = m
  ru : ∀ m, r m 1 = m
  ll : ∀ x y m, l (x*y) m = l x (l y m)
  rr : ∀ x y m, r m (x*y) = r (r m x) y
  lr : ∀ x y m, l x (r m y) = r (l x m) y
  da : ∀ i x, x ∈ GA i → dA x ∈ GA (i+1)
  dm : ∀ i m, m ∈ GM i → dM m ∈ GM (i+1)
  sqA : ∀ x, dA (dA x) = 0
  sqM : ∀ m, dM (dM m) = 0
  deriv : ∀ i x y, x ∈ GA i → dA (x*y) = dA x*y + sign k i • (x*dA y)
  dl : ∀ i x m, x ∈ GA i → dM (l x m) = l (dA x) m + sign k i • l x (dM m)
  dr : ∀ i m x, m ∈ GM i → dM (r m x) = r (dM m) x + sign k i • r m (dA x)

abbrev Series (k A : Type) [CommRing k] [Ring A] [Algebra k A] := ∀ n : ℕ, TensorPower k n A
abbrev Cochains (k A M : Type) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] :=
  ∀ n : ℕ, MultilinearMap k (fun _ : Fin n => A) M

def powers (k : Type) [CommRing k] [Algebra k A] (a : A) : Series k A :=
  fun n => tprod k (fun _ : Fin n => a)

/-- Counit, projection to cogenerators, and deconcatenation in each bidegree. -/
def Point (a : A) (G : Series k A) : Prop :=
  G 0 = tprod k (@Fin.elim0 A) ∧ G 1 = tprod k (fun _ : Fin 1 => a) ∧
  ∀ p q : ℕ, (TensorPower.mulEquiv (R := k) (M := A) (n := p) (m := q)).symm
    (G (p+q)) = G p ⊗ₜ[k] G q

def pairing (G : Series k A) (f : Cochains k A M) (N : ℕ) : M :=
  ∑ n ∈ Finset.range N, lift (f n) (G n)

def before {n : ℕ} (g : Fin n → ℤ) (j : Fin n) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => i < j), (g i - 1)

def DegreeZero (D : Data k A M) (f : Cochains k A M) : Prop :=
  ∀ n (g : Fin n → ℤ) (x : Fin n → A), (∀ i, x i ∈ D.GA (g i)) →
    f n x ∈ D.GM (∑ i, (g i - 1))

variable {V : Type} [AddCommMonoid V] [Module k V]

def unary (D : Data k A M) {n : ℕ} (F : MultilinearMap k (fun _ : Fin n => A) V)
    (g : Fin n → ℤ) (x : Fin n → A) : V :=
  ∑ j : Fin n, sign k (before g j) • F (Function.update x j (-D.dA (x j)))

def binary {n : ℕ} (F : MultilinearMap k (fun _ : Fin n => A) V)
    (g : Fin (n+1) → ℤ) (x : Fin (n+1) → A) : V :=
  ∑ j : Fin n, sign k (before g j.castSucc + g j.castSucc) •
    F (Function.update (fun i => if i < j then x i.castSucc else x i.succ)
      j (x j.castSucc * x j.succ))

/-- Length n component of the bar differential on the series of pure words. -/
def boundary (D : Data k A M) (a : A) (n : ℕ) : TensorPower k n A :=
  unary D (tprod k) (fun _ : Fin n => 1) (fun _ => a) +
  binary (tprod k) (fun _ : Fin (n+1) => 1) (fun _ => a)

def coboundary (D : Data k A M) (f : Cochains k A M) :
    (n : ℕ) → (Fin n → ℤ) → (Fin n → A) → M
  | 0, g, x => D.dM (f 0 x) - unary D (f 0) g x
  | n+1, g, x => D.dM (f (n+1) x) - unary D (f (n+1)) g x
      - binary (f n) g x + D.l (x 0) (f n (fun i => x i.succ))
      - sign k (∑ i : Fin n, (g i.castSucc - 1)) •
          D.r (f n (fun i => x i.castSucc)) (x (Fin.last n))

def twisted (D : Data k A M) (a : A) (m : M) : M :=
  D.dM m + D.l a m - D.r m a

theorem main : ∀ (D : Data k A M) (a : A), a ∈ D.GA 1 →
    (∀ G : Series k A, Point a G ↔ G = powers k a) ∧
    ((∀ n, boundary D a n = 0) ↔ D.dA a + a*a = 0) ∧
    (D.dA a + a*a = 0 → ∀ G : Series k A, Point a G →
      ∀ f : Cochains k A M, DegreeZero D f → ∀ N : ℕ, (∀ n, N ≤ n → f n = 0) →
      (∀ n (g : Fin n → ℤ) (x : Fin n → A), (∀ i, x i ∈ D.GA (g i)) →
        coboundary D f n g x = 0) →
      pairing G f N = (∑ n ∈ Finset.range N, f n (fun _ => a)) ∧
      pairing G f N ∈ D.GM 0 ∧ twisted D a (pairing G f N) = 0) := by sorry

end
end OMA.S_mo_358036_c2
