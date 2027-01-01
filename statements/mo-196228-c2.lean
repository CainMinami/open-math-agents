-- corrects: mo-196228
import Mathlib

/-!
https://mathoverflow.net/questions/196228

For a homologically graded dg Lie algebra, the adjoint map descends to
H(L) → H(Der L). Evaluation in the other direction gives graded derivations
of H(L), and evaluation of an adjoint class recovers the homology bracket.
We use degreewise quotients of cycles by differences that are boundaries.
-/
namespace OMA.S_mo_196228_c2

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def sign (n : ℤ) : ℚ := if n % 2 = 0 then 1 else -1

structure DGLA (V : Type) [AddCommGroup V] [Module ℚ V] where
  g : ℤ → Submodule ℚ V
  grading : DirectSum.IsInternal g
  br : V →ₗ[ℚ] V →ₗ[ℚ] V
  graded : ∀ i j x y, x ∈ g i → y ∈ g j → br x y ∈ g (i+j)
  skew : ∀ i j x y, x ∈ g i → y ∈ g j → br x y = -(sign (i*j)) • br y x
  jacobi : ∀ i j x y z, x ∈ g i → y ∈ g j → br x (br y z) = br (br x y) z + sign (i*j) • br y (br x z)
  d : V →ₗ[ℚ] V
  lower : ∀ i x, x ∈ g i → d x ∈ g (i-1)
  sq : ∀ x, d (d x) = 0
  leib : ∀ i x y, x ∈ g i → d (br x y) = br (d x) y + sign i • br x (d y)

structure Der (L : DGLA V) (n : ℤ) where
  op : V →ₗ[ℚ] V
  graded : ∀ i x, x ∈ L.g i → op x ∈ L.g (i+n)
  rule : ∀ i x y, x ∈ L.g i → op (L.br x y) = L.br (op x) y + sign (n*i) • L.br x (op y)

def comm (L : DGLA V) {n : ℤ} (f : Der L n) (x : V) : V := L.d (f.op x) - sign n • f.op (L.d x)

def Cycle (L : DGLA V) (i : ℤ) (x : V) := x ∈ L.g i ∧ L.d x = 0

def Homologous (L : DGLA V) (i : ℤ) (x y : V) := ∃ z ∈ L.g (i+1), x-y = L.d z

abbrev Z (L : DGLA V) (i : ℤ) := {x : V // Cycle L i x}

abbrev DZ (L : DGLA V) (n : ℤ) := {f : Der L n // ∀ a, comm L f a = 0}

def H (L : DGLA V) (i : ℤ) :=
  Quot (fun x y : Z L i => Homologous L i x.val y.val)

def HDer (L : DGLA V) (n : ℤ) :=
  Quot (fun f g : DZ L n => ∃ t : Der L (n+1),
    ∀ a, f.val.op a - g.val.op a = comm L t a)

def cls (L : DGLA V) {i : ℤ} (x : Z L i) : H L i := Quot.mk _ x

def dcls (L : DGLA V) {n : ℤ} (f : DZ L n) : HDer L n := Quot.mk _ f

/-- The linear combination on homology is specified on all representatives.
The casts in the Leibniz identity only reassociate or commute degrees. -/
theorem main : ∀ (L : DGLA V),
    ∃ (lin : ∀ i, H L i → ℚ → H L i → H L i)
      (br : ∀ i j, H L i → H L j → H L (i+j))
      (ad : ∀ i, H L i → HDer L i)
      (act : ∀ n i, HDer L n → H L i → H L (i+n)),
    (∀ i (x y : Z L i) (r : ℚ), ∃ z : Z L i,
      z.val = x.val + r • y.val ∧ lin i (cls L x) r (cls L y) = cls L z) ∧
    (∀ i j (x : Z L i) (y : Z L j), ∃ z : Z L (i+j),
      z.val = L.br x.val y.val ∧ br i j (cls L x) (cls L y) = cls L z) ∧
    (∀ i (x : Z L i), ∃ f : DZ L i,
      f.val.op = L.br x.val ∧ ad i (cls L x) = dcls L f) ∧
    (∀ n i (f : DZ L n) (x : Z L i), ∃ z : Z L (i+n),
      z.val = f.val.op x.val ∧ act n i (dcls L f) (cls L x) = cls L z) ∧
    (∀ i j (x : H L i) (y : H L j),
      act i j (ad i x) y = (show i+j = j+i by omega) ▸ br i j x y) ∧
    (∀ n i (f : HDer L n) (x y : H L i) (r : ℚ),
      act n i f (lin i x r y) = lin (i+n) (act n i f x) r (act n i f y)) ∧
    (∀ n i j (f : HDer L n) (x : H L i) (y : H L j),
      act n (i+j) f (br i j x y) =
        lin (i+j+n) ((show i+n+j = i+j+n by omega) ▸ br (i+n) j (act n i f x) y)
          (sign (n*i)) ((show i+(j+n) = i+j+n by omega) ▸ br i (j+n) x (act n j f y))) := by sorry

end OMA.S_mo_196228_c2
