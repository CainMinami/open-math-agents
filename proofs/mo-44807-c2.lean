import OMAStatements.S_mo_44807_c2

open OMA.S_mo_44807_c2 MvPolynomial Complex
noncomputable section
namespace FourLines

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Param := (Fin 2 × Fin 2) ⊕ Fin 4
abbrev Poly := MvPolynomial Coord ℂ

def base (z : ℂ) : Rep := !![1,0,1,1; 0,1,1,z]

def act (A : Mat) (s : Fin 4 → ℂ) (R : Rep) : Rep :=
  Matrix.of fun i j => (A * R) i j * s j

lemma compose (A B : Mat) (s t : Fin 4 → ℂ) (R : Rep) :
    act A s (act B t R) = act (A * B) (t * s) R := by
  ext i j
  simp only [act, Matrix.of_apply, Matrix.mul_assoc, Pi.mul_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  ring

lemma identity (R : Rep) : act 1 1 R = R := by
  ext i j
  simp [act]

def vanishes (p : Poly) : Prop :=
  ∀ A s, value p (act A s (base I)) = 0

def S : Set Rep := {R | ∀ p, vanishes p → value p R = 0}

lemma member (A s) : act A s (base I) ∈ S := fun _ h => h A s

lemma start : base I ∈ S := identity (base I) ▸ member 1 1

lemma subst_eval {σ : Type} (f : Coord → MvPolynomial σ ℂ)
    (x : σ → ℂ) (p : Poly) :
    eval x (bind₁ f p) = eval (fun a => eval x (f a)) p := by
  have h : (eval x).comp (bind₁ f).toRingHom = eval (fun a => eval x (f a)) := by
    ext <;> simp
  exact DFunLike.congr_fun h p

def parametrization (a : Coord) : MvPolynomial Param ℂ :=
  (X (.inl (a.1,0)) * C (base I 0 a.2) +
   X (.inl (a.1,1)) * C (base I 1 a.2)) * X (.inr a.2)

lemma kernel (p : Poly) : vanishes p ↔ bind₁ parametrization p = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [subst_eval, map_zero]
    simpa [value, parametrization, act, Matrix.mul_apply, Fin.sum_univ_two] using
      h (Matrix.of fun i j => x (.inl (i,j))) (fun j => x (.inr j))
  · intro h A s
    let x : Param → ℂ := Sum.elim (fun a => A a.1 a.2) s
    have e := congrArg (eval x) h
    rw [subst_eval, map_zero] at e
    simpa [value, parametrization, act, Matrix.mul_apply, Fin.sum_univ_two, x] using e

lemma irred : irreducibleSet S := by
  refine ⟨⟨_, start⟩, fun p q h => ?_⟩
  have e : vanishes (p * q) := fun A s => h _ (member A s)
  rw [kernel, map_mul, mul_eq_zero, ← kernel, ← kernel] at e
  exact e.imp (fun hp _ hR => hR p hp) (fun hq _ hR => hR q hq)

def pull (A : Mat) (s : Fin 4 → ℂ) (a : Coord) : Poly :=
  (C (A a.1 0) * X (0,a.2) + C (A a.1 1) * X (1,a.2)) * C (s a.2)

lemma pull_eval (A s R p) :
    value (bind₁ (pull A s) p) R = value p (act A s R) := by
  unfold value
  rw [subst_eval]
  simp [pull, act, Matrix.mul_apply, Fin.sum_univ_two]

lemma stable (A s R) (h : R ∈ S) : act A s R ∈ S := by
  intro p hp
  rw [← pull_eval]
  apply h
  intro B t
  rw [pull_eval, compose]
  apply hp

lemma invariant (g : Matˣ) (u : Fin 4 → ℂˣ) (R : Rep) :
    R ∈ S ↔ changeBasis g u R ∈ S := by
  change R ∈ S ↔ act g.val (fun j => ((u j)⁻¹).val) R ∈ S
  refine ⟨stable _ _ _, fun h => ?_⟩
  have e := stable (g⁻¹).val (fun j => (u j).val) _ h
  rw [compose, Units.inv_mul] at e
  have t : (fun j => ((u j)⁻¹).val) * (fun j => (u j).val) = (1 : Fin 4 → ℂ) := by
    funext j
    exact Units.inv_mul (u j)
  rwa [t, identity] at e

def bracket (j k : Fin 4) : Poly := X (0,j) * X (1,k) - X (1,j) * X (0,k)

/-- A fixed cross ratio, with denominators cleared. -/
def equation : Poly :=
  bracket 0 3 * bracket 1 2 - C I * bracket 0 2 * bracket 1 3

lemma relation : vanishes equation := by
  intro A s
  simp [value, equation, bracket, act, Matrix.mul_apply, Fin.sum_univ_two, base]
  ring

lemma outside : base (-I) ∉ S := by
  intro h
  have e := h equation relation
  simp [value, equation, bracket, base] at e

lemma entries (i j : Axis) :
    starRingEnd ℂ (pathEntry (base I) i j) = pathEntry (base (-I)) i j := by
  cases i <;> cases j <;> simp [pathEntry, apply_ite]
  case inr.inl i j =>
    fin_cases i <;> fin_cases j <;> simp [base]

lemma tests (X Y : Set Vertex) (k : ℕ) :
    base I ∈ rankLocus X Y k ↔ base (-I) ∈ rankLocus X Y k := by
  let f := starRingEnd ℂ
  unfold rankLocus
  simp only [Set.mem_ofPred_eq]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro c
  have e : f.mapMatrix ((T X Y (base I)).submatrix r c) =
      (T X Y (base (-I))).submatrix r c := by
    ext i j
    exact entries (r i).val (c j).val
  rw [← e, ← RingHom.map_det]
  exact ⟨fun h => by rw [h, map_zero], fun h => f.injective (h.trans (map_zero f).symm)⟩

end FourLines

open FourLines in
theorem OMA.solution : type_of% @OMA.S_mo_44807_c2.main := by
  exact ⟨S, ⟨{p | vanishes p}, fun _ => Iff.rfl⟩, irred, invariant,
    base I, start, base (-I), outside, fun X Y k _ => tests X Y k⟩
