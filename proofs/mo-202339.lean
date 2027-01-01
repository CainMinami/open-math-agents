import OMAStatements.S_mo_202339
import Mathlib

-- Credit: @skimmilk (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/202339
-- Credit: @jwr404 for the statement
-- Credit: @skimmilk for the earlier 512-dimensional proposal in PR #296188
-- A separate 64-dimensional disproof by @Cameron-Lyons.

/-!
# A 64-dimensional counterexample to symmetry of local Hopf algebras
For MathOverflow 202339. The different earlier proposal by @skimmilk in
https://github.com/lefttosolve2/open-math-agents/pull/296188 uses dimension 512.
-/

noncomputable section
namespace Hopf64
open TensorProduct
open scoped TensorProduct
abbrev F := ZMod 2

/-- Write z = x + y and q = 1 + g. These coordinates make the
nilpotent structure visible. Products are in the order q, x, z, t. -/
structure Rules {R : Type} [Ring R] (q x z t : R) : Prop where
  qq :  q * q = 0
  xq :  x * q = q * x
  zq :  z * q = q * z
  tq :  t * q = q * t
  xxxx :  x * (x * (x * x)) = 0
  zz :  z * z = q
  zx :  z * x = x * z + q
  tx :  t * x = x * t + z + q * x
  tz :  t * z = z * t + q * x
  tttt :  t * (t * (t * t)) = q + q * (x * x) + q * (x * z)

inductive Letter | q | x | z | t
abbrev P := FreeAlgebra F Letter
def pq : P := FreeAlgebra.ι F Letter.q
def px : P := FreeAlgebra.ι F Letter.x
def pz : P := FreeAlgebra.ι F Letter.z
def pt : P := FreeAlgebra.ι F Letter.t

inductive Rel : P → P → Prop
  | qq : Rel (pq * pq) (0)
  | xq : Rel (px * pq) (pq * px)
  | zq : Rel (pz * pq) (pq * pz)
  | tq : Rel (pt * pq) (pq * pt)
  | xxxx : Rel (px * (px * (px * px))) (0)
  | zz : Rel (pz * pz) (pq)
  | zx : Rel (pz * px) (px * pz + pq)
  | tx : Rel (pt * px) (px * pt + pz + pq * px)
  | tz : Rel (pt * pz) (pz * pt + pq * px)
  | tttt : Rel (pt * (pt * (pt * pt))) (pq + pq * (px * px) + pq * (px * pz))

abbrev A := RingQuot Rel
def π : P →ₐ[F] A := RingQuot.mkAlgHom F Rel
def q : A := π pq
def x : A := π px
def z : A := π pz
def t : A := π pt

theorem rules : Rules q x z t := by
  constructor
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.qq
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.xq
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.zq
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.tq
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.xxxx
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.zz
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.zx
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.tx
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.tz
  · simpa only [q, x, z, t, π, map_zero, map_add, map_mul] using RingQuot.mkAlgHom_rel F Rel.tttt

section Maps
variable {R : Type} [Ring R] [Algebra F R]

def inst (a b c d : R) : Letter → R
  | .q => a
  | .x => b
  | .z => c
  | .t => d

def evaluate {a b c d : R} (h : Rules a b c d) : A →ₐ[F] R :=
  RingQuot.liftAlgHom F ⟨FreeAlgebra.lift F (inst a b c d), by
    intro l r e
    cases e <;> simp only [pq, px, pz, pt, map_zero, map_mul, map_add,
      FreeAlgebra.lift_ι_apply, inst]
    all_goals first | exact h.qq | exact h.xq | exact h.zq | exact h.tq
                    | exact h.xxxx | exact h.zz | exact h.zx | exact h.tx
                    | exact h.tz | exact h.tttt⟩

variable {a b c d : R} (h : Rules a b c d)
@[simp] theorem eval_q : evaluate h q = a := by
  simp [q, π, pq, evaluate, inst]
@[simp] theorem eval_x : evaluate h x = b := by
  simp [x, π, px, evaluate, inst]
@[simp] theorem eval_z : evaluate h z = c := by
  simp [z, π, pz, evaluate, inst]
@[simp] theorem eval_t : evaluate h t = d := by
  simp [t, π, pt, evaluate, inst]

theorem ext_hom {f g : A →ₐ[F] R}
    (hq : f q = g q) (hx : f x = g x) (hz : f z = g z) (ht : f t = g t) : f = g := by
  have e : f.comp π = g.comp π := by
    apply FreeAlgebra.hom_ext
    funext a
    cases a
    · exact hq
    · exact hx
    · exact hz
    · exact ht
  apply AlgHom.ext
  intro y
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective F Rel y
  exact DFunLike.congr_fun e u
end Maps

theorem split2 (r : F) : r = 0 ∨ r = 1 := by
  revert r
  decide

theorem twice {R : Type} [AddCommMonoid R] [Module F R] (u : R) : u + u = 0 := by
  have e : (1:F) + 1 = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using congrArg (· • u) e

theorem twiceL {R : Type} [AddCommMonoid R] [Module F R] (u v : R) : u + (u + v) = v := by
  rw [← add_assoc, twice, zero_add]

theorem word_ind {C : A → Prop} (h0 : C 0) (h1 : C 1)
    (hadd : ∀ a b, C a → C b → C (a + b))
    (hq : ∀ a, C a → C (q * a)) (hx : ∀ a, C a → C (x * a))
    (hz : ∀ a, C a → C (z * a)) (ht : ∀ a, C a → C (t * a))
    (u : A) : C u := by
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective F Rel u
  suffices ∀ a, C a → C (π p * a) by simpa only [π, mul_one] using this 1 h1
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    intro a ha
    rcases split2 r with rfl | rfl
    · simpa only [map_zero, zero_mul] using h0
    · simpa only [map_one, one_mul] using ha
  | grade1 s =>
    intro a ha
    cases s
    · exact hq a ha
    · exact hx a ha
    · exact hz a ha
    · exact ht a ha
  | mul a b ia ib =>
    intro v hv
    rw [map_mul, mul_assoc]
    exact ia _ (ib _ hv)
  | add a b ia ib =>
    intro v hv
    rw [map_add, add_mul]
    exact hadd _ _ (ia v hv) (ib v hv)

theorem qqA (r : A) : q * (q * r) = 0 := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.qq
theorem xqA (r : A) : x * (q * r) = q * (x * r) := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.xq
theorem zqA (r : A) : z * (q * r) = q * (z * r) := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.zq
theorem tqA (r : A) : t * (q * r) = q * (t * r) := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.tq
theorem xxxxA (r : A) : x * (x * (x * (x * r))) = 0 := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.xxxx
theorem zzA (r : A) : z * (z * r) = q * r := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.zz
theorem zxA (r : A) : z * (x * r) = x * (z * r) + q * r := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.zx
theorem txA (r : A) : t * (x * r) = x * (t * r) + z * r + q * (x * r) := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.tx
theorem tzA (r : A) : t * (z * r) = z * (t * r) + q * (x * r) := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.tz
theorem ttttA (r : A) : t * (t * (t * (t * r))) = q * r + q * (x * (x * r)) + q * (x * (z * r)) := by
  simpa only [mul_assoc, add_mul, zero_mul] using congrArg (· * r) rules.tttt

/-- A single commutator in the socle. -/
def s : A := q * (x * (x * (x * (z * (t * (t * t))))))

def b : A := (1 + x*x) * (x * (x+z))
def w : A := b * (t * (t * t))

def D (a : A) := t * a + a * t

theorem dmul (a c : A) : D (a * c) = D a * c + a * D c := by
  simp only [D, mul_add, add_mul, mul_assoc, add_assoc, twiceL]

theorem dx : D x = z + q*x := by
  rw [D, rules.tx, add_assoc (x*t), add_right_comm (x*t), twice, zero_add]

theorem dxx : D (1 + x*x) = q := by
  have e : D (1 + x*x) = D (x*x) := by
    simp only [D, mul_add, add_mul, one_mul, mul_one, add_assoc]
    rw [add_left_comm (_ * _), twiceL]
  rw [e, dmul, dx]
  simp only [mul_add, add_mul, mul_assoc, rules.zx, xqA, add_left_comm,
    add_comm, twice, add_zero]

theorem dxy : D (x * (x+z)) = q * (x * (x+z)) := by
  have e : D (x+z) = z := by
    have f : D (x+z) = D x + D z := by rw [D, mul_add, add_mul, add_add_add_comm]; rfl
    rw [f, dx, D, rules.tz, add_right_comm (z*t), twice, zero_add, add_assoc, twice, add_zero]
  rw [dmul, dx, e]
  simp only [mul_add, add_mul, mul_assoc, rules.zx, rules.zz, add_assoc, add_left_comm,
    add_comm, twiceL]

theorem comm : t * b + b * t = q * (x * (x * (x * z))) := by
  change D ((1+x*x) * (x * (x+z))) = _
  rw [dmul, dxx, dxy, add_mul, one_mul, twiceL]
  simp only [mul_assoc, xqA, mul_add, rules.xxxx, mul_zero, zero_add]

theorem cert : t * w + w * t = s := by
  simpa only [s, w, add_mul, mul_assoc] using congrArg (· * (t * (t * t))) comm

theorem kills : q * s = 0 ∧ x * s = 0 ∧ z * s = 0 ∧ t * s = 0 := by
  simp only [s, mul_zero, add_zero, mul_add, qqA, rules.xq, xqA, rules.zq, zqA, tqA, xxxxA, rules.zz, zzA, rules.zx, zxA, txA, tzA, rules.tttt, twice, eq_self, and_true]

theorem no_symmetry (hs : s ≠ 0) :
    ¬ OMA.S_mo_202339.IsSymmetricAlgebra F A := by
  rintro ⟨φ, hL, hR⟩
  let L := φ 1
  have cyclic (a b : A) : L (a*b) = L (b*a) := by
    simpa only [L, one_mul, mul_one] using (hR 1 a b).symm.trans
      ((show φ (1*a) b = φ (a*1) b by rw [one_mul, mul_one]).trans (hL a 1 b))
  have vanish : L s = 0 := by rw [← cert, map_add, cyclic t w, twice]
  have left (a : A) : a * s = 0 ∨ a * s = s := by
    obtain ⟨hq,hx,hz,ht⟩ := kills
    induction a using word_ind with
    | h0 => exact .inl (zero_mul _)
    | h1 => exact .inr (one_mul _)
    | hadd a b ha hb =>
      rw [add_mul]
      rcases ha with ha|ha <;> rcases hb with hb|hb <;>
        simp only [ha, hb, add_zero, zero_add, twice, or_true, true_or, eq_self]
    | hq a ha | hx a ha | hz a ha | ht a ha =>
      left
      rw [mul_assoc]
      rcases ha with ha|ha <;> simp only [ha, mul_zero, hq, hx, hz, ht]
  apply hs
  apply φ.injective
  rw [map_zero]
  ext a
  have e : φ s a = L (a * s) := by simpa only [mul_one] using hL s 1 a
  rw [e]
  rcases left a with h|h
  · rw [h, map_zero]; rfl
  · rw [h, vanish]; rfl

/-! A sparse matrix representation certifies that the socle word is nonzero.
Each row is a list of the positions of its nonzero entries, with repeated
positions canceling in characteristic two. -/
namespace MatrixCheck

abbrev Idx := Fin 64
abbrev Row := List Idx
abbrev Mat := Idx → Row
abbrev V := Idx → F

def lin : Row → (V →ₗ[F] F)
  | [] => 0
  | i :: r => LinearMap.proj i + lin r

def act (m : Mat) : Module.End F V := LinearMap.pi (fun i => lin (m i))

def plus (u v : Mat) : Mat := fun i => u i ++ v i
def dot (u v : Mat) : Mat := fun i => (u i).flatMap v

theorem app (u v : Row) : lin (u ++ v) = lin u + lin v := by
  induction u with
  | nil => simp [lin]
  | cons a l ih => simp only [List.cons_append, lin, ih, add_assoc]

theorem lin_mul (u : Row) (v : Mat) (f : V) :
    lin (u.flatMap v) f = lin u (act v f) := by
  induction u with
  | nil => rfl
  | cons i r ih =>
    rw [List.flatMap_cons, app, lin, LinearMap.add_apply, ih]
    rfl

theorem act_plus (u v : Mat) : act u + act v = act (plus u v) := by
  apply LinearMap.ext
  intro f
  funext i
  change (lin (u i) + lin (v i)) f = lin (u i ++ v i) f
  rw [app]

theorem act_dot (u v : Mat) : act u * act v = act (dot u v) := by
  apply LinearMap.ext
  intro f
  funext i
  exact (lin_mul (u i) v f).symm

theorem act_nil : (0 : Module.End F V) = act (fun _ => []) := by
  apply LinearMap.ext
  intro f
  funext i
  rfl

def insertOrCancel (i : Idx) (r : Row) : Row :=
  if i ∈ r then r.erase i else i :: r

def parity : Row → Row := List.foldr insertOrCancel []

theorem lin_perm {l r : Row} (h : l.Perm r) : lin l = lin r := by
  induction h with
  | nil => rfl
  | cons _ _ e => rw [lin, lin, e]
  | swap i j l => simp only [lin, add_left_comm]
  | trans _ _ e f => exact e.trans f

theorem lin_parity (r : Row) : lin (parity r) = lin r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    change lin (insertOrCancel i (parity r)) = _
    rw [lin, ← ih]
    unfold insertOrCancel
    split
    · rename_i h
      have e := lin_perm (List.perm_cons_erase h)
      rw [lin] at e
      conv => rhs; rw [e]
      rw [twiceL]
    · rfl

theorem equal (a b : Mat) (h : ∀ i, parity (a i ++ b i) = []) :
    act a = act b := by
  apply LinearMap.ext
  intro f
  funext i
  have e := lin_parity (a i ++ b i)
  rw [h i, lin, app] at e
  have ee : lin (a i) = lin (b i) := by
    calc
      _ = lin (a i) + (lin (a i) + lin (b i)) := by rw [← e, add_zero]
      _ = _ := twiceL _ _
  change lin (a i) f = lin (b i) f
  rw [ee]

def Q : Mat := fun i =>
  ([[], [0], [], [2], [], [4],
    [], [6], [], [8], [], [10],
    [], [12], [], [14], [], [16],
    [], [18], [], [20], [], [22],
    [], [24], [], [26], [], [28],
    [], [30], [], [32], [], [34],
    [], [36], [], [38], [], [40],
    [], [42], [], [44], [], [46],
    [], [48], [], [50], [], [52],
    [], [54], [], [56], [], [58],
    [], [60], [], [62]] : List Row)[i.val]?.getD []

def X : Mat := fun i =>
  ([[], [], [4], [5], [0], [1],
    [2], [3], [], [], [12], [13],
    [8], [9], [10], [11], [], [],
    [20], [21], [16], [17], [18], [19],
    [], [], [28], [29], [24], [25],
    [26], [27], [], [], [36], [37],
    [32], [33], [34], [35], [], [],
    [44], [45], [40], [41], [42], [43],
    [], [], [52], [53], [48], [49],
    [50], [51], [], [], [60], [61],
    [56], [57], [58], [59]] : List Row)[i.val]?.getD []

def Z : Mat := fun i =>
  ([[], [4], [4, 8], [5, 6, 9], [0], [1],
    [2, 12], [3, 13], [0], [1, 12], [2, 12], [3, 13, 14],
    [4, 8], [5, 9], [6, 10], [7, 11], [], [20],
    [20, 24], [21, 22, 25], [16], [17], [18, 28], [19, 29],
    [16], [17, 28], [18, 28], [19, 29, 30], [20, 24], [21, 25],
    [22, 26], [23, 27], [], [36], [36, 40], [37, 38, 41],
    [32], [33], [34, 44], [35, 45], [32], [33, 44],
    [34, 44], [35, 45, 46], [36, 40], [37, 41], [38, 42], [39, 43],
    [], [52], [52, 56], [53, 54, 57], [48], [49],
    [50, 60], [51, 61], [48], [49, 60], [50, 60], [51, 61, 62],
    [52, 56], [53, 57], [54, 58], [55, 59]] : List Row)[i.val]?.getD []

def T : Mat := fun i =>
  ([[], [2, 48], [], [50], [4, 8], [4, 5, 6, 9, 52],
    [6, 10], [6, 7, 11, 54, 56], [4, 8], [5, 9, 10, 56], [6, 10], [7, 11, 52, 58],
    [], [12, 14, 48, 60], [], [14, 50, 62], [0], [1, 18],
    [2], [3], [4, 20, 24], [5, 20, 21, 22, 25], [6, 22, 26], [7, 22, 23, 27],
    [8, 20, 24], [9, 21, 25, 26], [10, 22, 26], [11, 23, 27], [12], [13, 28, 30],
    [14], [15, 30], [16], [17, 34], [18], [19],
    [20, 36, 40], [21, 36, 37, 38, 41], [22, 38, 42], [23, 38, 39, 43], [24, 36, 40], [25, 37, 41, 42],
    [26, 38, 42], [27, 39, 43], [28], [29, 44, 46], [30], [31, 46],
    [32], [33, 50], [34], [35], [36, 52, 56], [37, 52, 53, 54, 57],
    [38, 54, 58], [39, 54, 55, 59], [40, 52, 56], [41, 53, 57, 58], [42, 54, 58], [43, 55, 59],
    [44], [45, 60, 62], [46], [47, 62]] : List Row)[i.val]?.getD []

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem table : Rules (act Q) (act X) (act Z) (act T) := by
  constructor <;>
    simp only [act_plus, act_dot, act_nil] <;>
    apply equal <;> decide +kernel

def ρ : A →ₐ[F] Module.End F V := evaluate table

theorem nonzero : s ≠ 0 := by
  have e : ρ s (fun i => if i = 0 then 1 else 0) 63 = 1 := by
    simp only [ρ, s, map_mul, eval_q, eval_x, eval_z, eval_t, act_dot]
    decide +kernel
  intro h
  rw [h, map_zero] at e
  exact zero_ne_one (α := F) e

end MatrixCheck

/-! The 64 normal words span. First check closure under q, then x, z and t. -/
def W (i : Fin 2 × Fin 4 × Fin 2 × Fin 4) : A :=
  q ^ i.1.val * (x ^ i.2.1.val * (z ^ i.2.2.1.val * t ^ i.2.2.2.val))

def M := Submodule.span F (Set.range W)

theorem memW (i j k l : ℕ) (hi : i < 2) (hj : j < 4) (hk : k < 2) (hl : l < 4) :
    q ^ i * (x ^ j * (z ^ k * t ^ l)) ∈ M :=
  Submodule.subset_span ⟨(⟨i,hi⟩, ⟨j,hj⟩, ⟨k,hk⟩, ⟨l,hl⟩), rfl⟩

theorem memX (j k l : ℕ) (hj : j < 4) (hk : k < 2) (hl : l < 4) :
    x ^ j * (z ^ k * t ^ l) ∈ M := by
  simpa only [pow_zero, one_mul] using memW 0 j k l (by decide) hj hk hl

theorem memZ (k l : ℕ) (hk : k < 2) (hl : l < 4) :
    z ^ k * t ^ l ∈ M := by
  simpa only [pow_zero, one_mul] using memX 0 k l (by decide) hk hl

theorem memT (l : ℕ) (hl : l < 4) : t ^ l ∈ M := by
  simpa only [pow_zero, one_mul] using memZ 0 l (by decide) hl

theorem mem1 : (1 : A) ∈ M := by simpa only [pow_zero] using memT 0 (by decide)

def Stable (u : A) : Prop := ∀ v ∈ M, u * v ∈ M

theorem stable (u : A) (e : ∀ (i j k l : ℕ), i < 2 → j < 4 → k < 2 → l < 4 →
    u * (q ^ i * (x ^ j * (z ^ k * t ^ l))) ∈ M) : Stable u := by
  intro v hv
  refine Submodule.span_induction (p := fun a _ => u * a ∈ M) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨⟨i,j,k,l⟩,rfl⟩
    exact e i j k l i.isLt j.isLt k.isLt l.isLt
  · rw [mul_zero]; exact M.zero_mem
  · intro a b _ _ ha hb
    rw [mul_add]
    exact M.add_mem ha hb
  · intro c a _ ha
    rw [mul_smul_comm]
    exact M.smul_mem c ha

theorem stabQ : Stable q := by
  apply stable
  intro i j k l hi hj hk hl
  rcases i with _ | ⟨_|i⟩
  · rw [pow_zero, one_mul]
    simpa only [pow_one] using memW 1 j k l (by decide) hj hk hl
  · rw [pow_one, qqA]; exact M.zero_mem
  · omega

theorem crossQ (u : A) (e : ∀ a, u * (q * a) = q * (u * a))
    (h : ∀ (j k l : ℕ), j < 4 → k < 2 → l < 4 → u * (x ^ j * (z ^ k * t ^ l)) ∈ M) :
    Stable u := by
  apply stable
  intro i j k l hi hj hk hl
  rcases i with _ | ⟨_|i⟩
  · rw [pow_zero, one_mul]; exact h j k l hj hk hl
  · rw [pow_one, e]; exact stabQ _ (h j k l hj hk hl)
  · omega

theorem stabX : Stable x := by
  apply crossQ x xqA
  intro j k l hj hk hl
  by_cases he : j = 3
  · subst j
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, xxxxA]
    exact M.zero_mem
  rw [← mul_assoc, ← pow_succ']
  exact memX (j+1) k l (by omega) hk hl

theorem crossX (u : A) (e : ∀ a, u * (q * a) = q * (u * a))
    (step : ∀ a ∈ M, u * a ∈ M → u * (x * a) ∈ M)
    (h : ∀ (k l : ℕ), k < 2 → l < 4 → u * (z ^ k * t ^ l) ∈ M) : Stable u := by
  apply crossQ u e
  intro j k l hj hk hl
  induction j with
  | zero => rw [pow_zero, one_mul]; exact h k l hk hl
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact step _ (memX j k l (by omega) hk hl) (ih (by omega))

theorem stabZ : Stable z := by
  apply crossX z zqA
  · intro a ha h
    rw [zxA]
    exact M.add_mem (stabX _ h) (stabQ _ ha)
  intro k l hk hl
  rcases k with _ | ⟨_|k⟩
  · rw [pow_zero, one_mul]
    simpa only [pow_one] using memZ 1 l (by decide) hl
  · rw [pow_one, zzA]
    exact stabQ _ (memT l hl)
  · omega

theorem stabT : Stable t := by
  apply crossX t tqA
  · intro a ha h
    rw [txA]
    exact M.add_mem (M.add_mem (stabX _ h) (stabZ _ ha)) (stabQ _ (stabX _ ha))
  intro k l hk hl
  have e : t * t ^ l ∈ M := by
    by_cases he : l = 3
    · subst l
      simp only [pow_succ, pow_zero, one_mul, mul_assoc, rules.tttt]
      have hq := stabQ _ mem1
      have hx := stabX _ mem1
      have hz := stabZ _ mem1
      rw [mul_one] at hq hx hz
      exact M.add_mem (M.add_mem hq (stabQ _ (stabX _ hx))) (stabQ _ (stabX _ hz))
    rw [← pow_succ']
    exact memT _ (by omega)
  rcases k with _ | ⟨_|k⟩
  · rw [pow_zero, one_mul]; exact e
  · rw [pow_one, tzA]
    exact M.add_mem (stabZ _ e) (stabQ _ (stabX _ (memT l hl)))
  · omega

theorem span_eq : M = ⊤ := by
  apply top_unique
  intro a _
  exact word_ind (C := fun v => v ∈ M) M.zero_mem mem1
    (fun _ _ ha hb => M.add_mem ha hb) stabQ stabX stabZ stabT a

instance dimension : FiniteDimensional F A := by
  have h : M.FG := Submodule.fg_span (Set.finite_range W)
  rw [span_eq] at h
  exact ⟨h⟩

/-! The successive kernels of q, z, x, t. On each kernel the next
operator commutes with every left multiplication and is nilpotent. -/
theorem ε_rules : Rules (0:F) 0 0 0 := by
  constructor <;> simp

def ε : A →ₐ[F] F := evaluate ε_rules

theorem word_comm (u v : A)
    (hq : ∀ a, u*(q*(a*v)) = q*(u*(a*v)))
    (hx : ∀ a, u*(x*(a*v)) = x*(u*(a*v)))
    (hz : ∀ a, u*(z*(a*v)) = z*(u*(a*v)))
    (ht : ∀ a, u*(t*(a*v)) = t*(u*(a*v))) (a : A) :
    u*(a*v) = a*(u*v) := by
  induction a using word_ind with
  | h0 => rw [zero_mul, zero_mul, mul_zero]
  | h1 => rw [one_mul, one_mul]
  | hadd a b ha hb => rw [add_mul, add_mul, mul_add, ha, hb]
  | hq a ha => rw [mul_assoc, mul_assoc, hq, ha]
  | hx a ha => rw [mul_assoc, mul_assoc, hx, ha]
  | hz a ha => rw [mul_assoc, mul_assoc, hz, ha]
  | ht a ha => rw [mul_assoc, mul_assoc, ht, ha]

theorem cQ (a v : A) : q * (a * v) = a * (q * v) := by
  apply word_comm
  · exact fun _ => rfl
  · exact fun _ => (xqA _).symm
  · exact fun _ => (zqA _).symm
  · exact fun _ => (tqA _).symm

theorem kQ {v : A} (h : q*v = 0) (a : A) : q * (a*v) = 0 := by rw [cQ, h, mul_zero]

theorem cZ (a v : A) (h : q*v = 0) : z * (a*v) = a * (z*v) := by
  apply word_comm
  · exact fun _ => zqA _
  · intro b; rw [zxA, kQ h, add_zero]
  · exact fun _ => rfl
  · intro b; rw [tzA, ← xqA, kQ h, mul_zero, add_zero]

theorem kZ {v : A} (h : q*v = 0) (j : z*v = 0) (a : A) : z * (a*v) = 0 := by
  rw [cZ a v h, j, mul_zero]

theorem cX (a v : A) (h : q*v = 0) (j : z*v = 0) : x * (a*v) = a * (x*v) := by
  apply word_comm
  · exact fun _ => xqA _
  · exact fun _ => rfl
  · intro b; rw [zxA, kQ h, add_zero]
  · intro b; rw [txA, ← xqA, kQ h, kZ h j, mul_zero, add_zero, add_zero]

theorem kX {v : A} (h : q*v = 0) (j : z*v = 0) (k : x*v = 0) (a : A) :
    x * (a*v) = 0 := by
  rw [cX a v h j, k, mul_zero]

theorem cT (a v : A) (h : q*v = 0) (j : z*v = 0) (k : x*v = 0) :
    t * (a*v) = a * (t*v) := by
  apply word_comm
  · exact fun _ => tqA _
  · intro b; rw [txA, kX h j k, kZ h j, mul_zero, add_zero, add_zero]
  · intro b; rw [tzA, kX h j k, mul_zero, add_zero]
  · exact fun _ => rfl

theorem on_kernel (a v : A) (h : q*v = 0) (j : z*v = 0) (k : x*v = 0)
    (l : t*v = 0) : a * v = ε a • v := by
  induction a using word_ind <;>
    simp_all only [add_mul, mul_assoc, ε, map_add, map_zero, map_mul, map_one,
      eval_q, eval_x, eval_z, eval_t, zero_mul, one_mul, zero_smul, one_smul,
      add_smul, mul_smul_comm, smul_zero]

section Vanishing
variable {I : Type}

/-- Pointwise left multiplication. -/
def L (r : A) (f : I → A) (i : I) := r * f i

theorem ascend {C : (I → A) → Prop} (r : A) (step : ∀ v, C v → C (L r v))
    (nil : ∀ v, C v → L r (L r (L r (L r v))) = 0)
    (kill : ∀ v, C v → L r v = 0 → v = 0) : ∀ v, C v → v = 0 := by
  intro v h
  have h1 := step v h
  have h2 := step _ h1
  have h3 := step _ h2
  exact kill v h (kill _ h1 (kill _ h2 (kill _ h3 (nil v h))))

/-- If a system of homogeneous equations is stable under multiplications
commuting on the range, it suffices to test it on the common kernel. -/
theorem vanish (P : (I → A) → Prop)
    (step : ∀ f, P f → ∀ r, (∀ a i, r * (a * f i) = a * (r * f i)) → P (L r f))
    (last : ∀ f, P f → (∀ a i, a * f i = ε a • f i) → f = 0) :
    ∀ f, P f → f = 0 := by
  apply ascend (C := P) q
  · exact fun f hf => step f hf q (fun a _ => cQ a _)
  · intro f _; funext i; exact qqA _
  suffices ∀ f, P f ∧ L q f = 0 → f = 0 from fun f hf h => this f ⟨hf,h⟩
  apply ascend (C := fun f => P f ∧ L q f = 0) z
  · rintro f ⟨hf,h⟩
    exact ⟨step f hf z (fun a i => cZ a _ (congrFun h i)), funext fun i => kQ (congrFun h i) z⟩
  · rintro f ⟨_,h⟩
    funext i
    have hi : q * f i = 0 := congrFun h i
    simp only [L, zzA, hi, mul_zero, Pi.zero_apply]
  suffices ∀ f, (P f ∧ L q f = 0) ∧ L z f = 0 → f = 0 from fun f hf h => this f ⟨hf,h⟩
  apply ascend (C := fun f => (P f ∧ L q f = 0) ∧ L z f = 0) x
  · rintro f ⟨⟨hf,h⟩,j⟩
    exact ⟨⟨step f hf x (fun a i => cX a _ (congrFun h i) (congrFun j i)),
      funext fun i => kQ (congrFun h i) x⟩, funext fun i => kZ (congrFun h i) (congrFun j i) x⟩
  · intro f _; funext i; exact xxxxA _
  suffices ∀ f, ((P f ∧ L q f = 0) ∧ L z f = 0) ∧ L x f = 0 → f = 0 from
    fun f hf h => this f ⟨hf,h⟩
  apply ascend (C := fun f => ((P f ∧ L q f = 0) ∧ L z f = 0) ∧ L x f = 0) t
  · rintro f ⟨⟨⟨hf,h⟩,j⟩,k⟩
    exact ⟨⟨⟨step f hf t (fun a i => cT a _ (congrFun h i) (congrFun j i) (congrFun k i)),
      funext fun i => kQ (congrFun h i) t⟩, funext fun i => kZ (congrFun h i) (congrFun j i) t⟩,
      funext fun i => kX (congrFun h i) (congrFun j i) (congrFun k i) t⟩
  · rintro f ⟨⟨⟨_,h⟩,j⟩,k⟩
    funext i
    have hi : q * f i = 0 := congrFun h i
    have ji : z * f i = 0 := congrFun j i
    have ki : x * f i = 0 := congrFun k i
    simp only [L, ttttA, hi, ji, ki, mul_zero, zero_add, Pi.zero_apply]
  rintro f ⟨⟨⟨hf,h⟩,j⟩,k⟩ l
  exact last f hf (fun a i =>
    on_kernel a _ (congrFun h i) (congrFun j i) (congrFun k i) (congrFun l i))
end Vanishing

theorem ker_zero (a : A) (ha : ε a = 1) (v : A) (hv : a*v = 0) : v = 0 := by
  have h := vanish (I := Unit) (fun f => a * f () = 0)
    (by intro f hf r hr; unfold L; rw [← hr,hf,mul_zero])
    (by
      intro f hf he
      rw [he, ha, one_smul] at hf
      exact funext fun i => by cases i; exact hf)
    (fun _ => v) hv
  exact congrFun h ()

theorem unit (a : A) (ha : ε a = 1) : IsUnit a := by
  let f := LinearMap.mul F A a
  have hi : Function.Injective f := by
    intro u v h
    apply sub_eq_zero.mp
    apply ker_zero a ha
    rw [mul_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨b,hb⟩ := LinearMap.injective_iff_surjective.mp hi 1
  change a * b = 1 at hb
  exact ⟨⟨a,b,hb,hi (show a * (b*a) = a * 1 by rw [← mul_assoc,hb,one_mul,mul_one])⟩,rfl⟩

instance nt : Nontrivial A := ⟨s,0,MatrixCheck.nonzero⟩
instance localRing : IsLocalRing A := by
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro a b h
  rcases split2 (ε a) with e|e
  · right
    apply unit
    simpa only [map_add, map_one, e, zero_add] using congrArg ε h
  · exact Or.inl (unit _ e)

/-! The same argument constructs an antipode. Left convolution by the
identity has zero kernel. On the joint kernel this is just the counit axiom. -/
section Antipode
open WithConv Coalgebra
abbrev CV := WithConv (A →ₗ[F] A)
def J : CV := toConv LinearMap.id

variable [Coalgebra F A]
theorem conv_ker (he : ∀ a : A, counit (R := F) a = ε a) (g : CV) (hg : J * g = 0) : g = 0 := by
  let P : (A → A) → Prop := fun f => ∃ u : CV, (∀ a, u.ofConv a = f a) ∧ J * u = 0
  have hstep : ∀ f, P f → ∀ r, (∀ a i, r * (a * f i) = a * (r * f i)) → P (L r f) := by
    rintro f ⟨u,hu,ku⟩ r hr
    let v : CV := toConv ((LinearMap.mul F A r).comp u.ofConv)
    have hv (i : A) : v.ofConv i = r * f i := by
      change r * u.ofConv i = _
      rw [hu]
    refine ⟨v,hv,?_⟩
    apply WithConv.ext
    apply LinearMap.ext
    intro a
    have h : (J * v).ofConv a = r * (J * u).ofConv a := by
      rw [(ℛ F a).convMul_apply, (ℛ F a).convMul_apply, Finset.mul_sum]
      simp only [hu,hv,hr]
    rw [h,ku]
    exact mul_zero r
  have hlast : ∀ f, P f → (∀ a i, a * f i = ε a • f i) → f = 0 := by
    rintro f ⟨u,hu,ku⟩ hr
    have h : J * u = (1 : CV) * u := by
      apply WithConv.ext
      apply LinearMap.ext
      intro a
      rw [(ℛ F a).convMul_apply, (ℛ F a).convMul_apply]
      simp only [hu, J, ofConv_toConv, LinearMap.id_apply, LinearMap.convOne_apply,
        he, ← Algebra.smul_def]
      simp only [hr]
    rw [ku,one_mul] at h
    exact funext fun i => by rw [← hu, ← h]; rfl
  have e := vanish P hstep hlast (fun i => g.ofConv i) ⟨g, fun _ => rfl, hg⟩
  exact WithConv.ext (LinearMap.ext fun i => congrFun e i)

theorem conv_inverse (he : ∀ a : A, counit (R := F) a = ε a) : ∃ u : CV, u * J = 1 ∧ J * u = 1 := by
  have ha : Function.Injective (fun u : CV => J * u) := by
    intro f g h
    change J * f = J * g at h
    apply sub_eq_zero.mp
    apply conv_ker he
    exact (mul_sub J f g).trans (sub_eq_zero.mpr h)
  let : Finite A := Module.finite_of_finite F
  let : Finite CV := Finite.of_injective (fun u : CV => fun a => u.ofConv a)
    (fun _ _ h => WithConv.ext (LinearMap.ext fun a => congrFun h a))
  obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp ha 1
  change J * u = 1 at hu
  exact ⟨u,ha (show J * (u*J) = J * 1 by rw [← mul_assoc,hu,one_mul,mul_one]),hu⟩

end Antipode

/-! For the coproduct use the coordinates g = 1 + q and y = x + z. -/
section Change
variable {R : Type} [Ring R] [Algebra F R]

theorem change_rules {g x y t : R}
    (gg : g * g = 1) (xg : x * g = g * x) (yg : y * g = g * y)
    (tg : t * g = g * t) (xx : x * x * (x * x) = 0)
    (yy : y * y = x * x) (yx : y * x = x * y + (1 + g))
    (tx : t * x = x * t + g * x + y) (ty : t * y = y * t + x + y)
    (tt : t * t * (t * t) = (1 + g) * (1 + x * y)) : Rules (1 + g) x (x + y) t := by
  constructor
  · simp only [add_mul, mul_add, one_mul, mul_one, gg, add_comm,
      twice]
  · rw [mul_add, add_mul, one_mul, mul_one, xg]
  · simp only [mul_add, add_mul, one_mul, mul_one, xg, yg, add_add_add_comm]
  · rw [mul_add, add_mul, one_mul, mul_one, tg]
  · rwa [← mul_assoc x x]
  · simp only [add_mul,mul_add,yy,yx,add_assoc,add_left_comm,add_comm,twiceL]
  · simp only [add_mul,mul_add,yx,add_assoc]
  · simp only [add_mul,one_mul,tx,add_assoc,add_left_comm,add_comm,twiceL]
  · simp only [add_mul,mul_add,one_mul,tx,ty,add_assoc,add_left_comm,add_comm,twiceL]
  · rw [← mul_assoc t t, tt, mul_add x x y, mul_add (1+g) (x*x), mul_add (1+g) 1, mul_one]
    rw [add_assoc (1+g), twiceL]
end Change

def g := (1:A) + q
def y := x + z

theorem gg : g * g = 1 := by
  simp only [g, add_mul, mul_add, one_mul, mul_one, rules.qq, add_zero, add_assoc, twice]
theorem xg : x * g = g * x := by simp only [g,mul_add,add_mul,one_mul,mul_one,rules.xq]
theorem yg : y * g = g * y := by
  simp only [y,add_mul,mul_add,xg]
  rw [show z * g = g * z by simp only [g,mul_add,add_mul,one_mul,mul_one,rules.zq]]
theorem tg : t * g = g * t := by simp only [g,mul_add,add_mul,one_mul,mul_one,rules.tq]
theorem yy : y * y = x * x := by
  simp only [y,add_mul,mul_add,rules.zz,rules.zx,add_assoc,twice,add_zero]
theorem yx : y * x = x * y + (1 + g) := by
  simp only [y,g,add_mul,mul_add,rules.zx,add_assoc,twiceL]
theorem tx : t * x = x * t + g * x + y := by
  simp only [y,g,add_mul,one_mul,rules.tx,add_assoc,add_left_comm,add_comm,twiceL]
theorem ty : t * y = y * t + x + y := by
  simp only [y,add_mul,mul_add,rules.tx,rules.tz,add_assoc,add_left_comm,add_comm,twiceL]
theorem t4 : t * (t * (t * t)) = (1 + g) * (1 + x * y) := by
  simp only [g,y,twiceL,rules.tttt,mul_add,mul_one,add_assoc]

theorem ggA (v : A) : g * (g * v) = v := by rw [← mul_assoc, gg, one_mul]
theorem xgA (v : A) : x * (g * v) = g * (x * v) := by rw [← mul_assoc, xg, mul_assoc]
theorem ygA (v : A) : y * (g * v) = g * (y * v) := by rw [← mul_assoc, yg, mul_assoc]
theorem tgA (v : A) : t * (g * v) = g * (t * v) := by rw [← mul_assoc, tg, mul_assoc]
theorem yyA (v : A) : y * (y * v) = x * (x * v) := by rw [← mul_assoc, yy, mul_assoc]
theorem yxA (v : A) : y * (x * v) = x * (y * v) + (v + g * v) := by
  rw [← mul_assoc, yx, add_mul, mul_assoc, add_mul, one_mul]
theorem txB (v : A) : t * (x * v) = x * (t * v) + g * (x * v) + y * v := by
  rw [← mul_assoc, tx, add_mul, add_mul, mul_assoc, mul_assoc]
theorem tyA (v : A) : t * (y * v) = y * (t * v) + x * v + y * v := by
  rw [← mul_assoc, ty, add_mul, add_mul, mul_assoc]

abbrev B := A ⊗[F] A
def G : B := g ⊗ₜ[F] g
def X : B := x ⊗ₜ[F] (1:A) + (1:A) ⊗ₜ[F] x
def Y : B := y ⊗ₜ[F] (1:A) + g ⊗ₜ[F] y
def T : B := t ⊗ₜ[F] (1:A) + g ⊗ₜ[F] t + (g*x) ⊗ₜ[F] y

theorem GG : G * G = 1 := by
  rw [G,Algebra.TensorProduct.tmul_mul_tmul,gg,Algebra.TensorProduct.one_def]

theorem XG : X * G = G * X := by
  simp only [X, G,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, one_mul, mul_one, xg]

theorem YG : Y * G = G * Y := by
  simp only [Y, G,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, one_mul, mul_one, gg, yg]

theorem TG : T * G = G * T := by
  simp only [T, G,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, mul_assoc, one_mul, mul_one, gg, ggA, xg, yg, tg]

theorem XX : X * X = (x*x) ⊗ₜ[F] (1:A) + (1:A) ⊗ₜ[F] (x*x) := by
  simp only [X,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, one_mul, mul_one]
  simp only [add_assoc, add_left_comm, add_comm, twiceL]

theorem XXXX : X * X * (X * X) = 0 := by
  simp only [XX,
    Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    mul_add, add_mul, mul_assoc, one_mul, mul_one, zero_add, add_zero,
    rules.xxxx]
  simp only [twice]

theorem YY : Y * Y = X * X := by
  simp only [Y, XX,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, one_mul, mul_one, gg, yg, yy]
  simp only [add_assoc, add_left_comm, add_comm, twiceL]

theorem YX : Y * X = X * Y + (1 + G) := by
  simp only [Y, X, G,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
    TensorProduct.tmul_add, TensorProduct.add_tmul, mul_add, add_mul, one_mul, mul_one, xg, yx]
  simp only [add_assoc, add_left_comm, add_comm, twiceL]

theorem twiceZ {R : Type} [AddCommGroup R] [Module F R] (u : R) : (2:ℤ) • u = 0 := by
  rw [show (2:ℤ) = 1+1 by rfl, add_smul, one_smul, twice]

theorem TX : T * X = X * T + G * X + Y := by
  simp only [T, X, Y, G,
    Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul, mul_add, add_mul, mul_assoc, one_mul, mul_one, xg, xgA, yx, tx]
  abel_nf
  simp only [twiceZ, zero_add]

theorem TY : T * Y = Y * T + X + Y := by
  simp only [T, X, Y,
    Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul, mul_add, add_mul, mul_assoc, one_mul, mul_one, gg, ggA, xg, yg, ygA, tg, yy, yx, ty]
  abel_nf
  simp only [twiceZ, add_zero]

theorem TT : T * T = (t*t) ⊗ₜ[F] (1:A) + (1:A) ⊗ₜ[F] (t*t) +
    ((g*y) ⊗ₜ[F] y + x ⊗ₜ[F] x + (x*x) ⊗ₜ[F] (x*x)) := by
  simp only [T,
    Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul, mul_add, add_mul, mul_assoc, one_mul, mul_one, gg, ggA, xg, xgA, tg, tgA, yy, tx, ty]
  abel_nf
  simp only [twiceZ, zero_add]

theorem ttx : t * (t * x) = x * (t * t) + y + g*y := by
  simp only [tx, txB, ty, tgA, ggA, mul_add]
  abel_nf
  simp only [twiceZ, zero_add]

theorem tty : t * (t * y) = y * (t * t) + x + g*x := by
  simp only [tx, ty, tyA, mul_add]
  abel_nf
  simp only [twiceZ, zero_add]

theorem ttxx : t * (t * (x * x)) = x * (x * (t * t)) := by
  have e : t * (x * x) = x * (x * t) + q := by
    simp only [txB, tx, mul_add, xgA, yx, show 1 + g = q by exact twiceL 1 q]
    abel_nf
    simp only [twiceZ, zero_add]
  rw [e, mul_add, ← mul_assoc x x t, ← mul_assoc t, e, add_mul,
    rules.tq, mul_assoc, mul_assoc, add_assoc, twice, add_zero]

theorem threeZ {R : Type} [AddCommGroup R] [Module F R] (u : R) : (3:ℤ) • u = u := by
  rw [show (3:ℤ) = 2+1 by rfl, add_smul, one_smul, twiceZ, zero_add]

theorem fourZ {R : Type} [AddCommGroup R] [Module F R] (u : R) : (4:ℤ) • u = 0 := by
  rw [show (4:ℤ) = 2+2 by rfl, add_smul, twiceZ, add_zero]

set_option maxHeartbeats 800000 in
theorem TTTT : T * T * (T * T) = (1 + G) * (1 + X * Y) := by
  simp only [TT, X, Y, G, t4, ttx, tty, ttxx,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
    TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_zero,
    mul_add, add_mul, mul_assoc, one_mul, mul_one, add_zero,
    gg, ggA, xg, xgA, ygA, tgA, yy, yx, yxA, rules.xxxx]
  abel_nf
  simp only [twiceZ, threeZ, fourZ, zero_add, add_zero]

def Δ : A →ₐ[F] B :=
  evaluate (R := B) (change_rules (R := B) GG XG YG TG XXXX YY YX TX TY TTTT)

theorem Δg : Δ g = G := by rw [g, map_add, map_one, Δ, eval_q, twiceL]
theorem Δx : Δ x = X := by rw [Δ,eval_x]
theorem Δy : Δ y = Y := by rw [y, map_add, Δ, eval_z, eval_x, twiceL]
theorem Δt : Δ t = T := by rw [Δ,eval_t]
theorem εg : ε g = 1 := by rw [g, map_add, map_one, ε, eval_q, add_zero]
theorem εx : ε x = 0 := eval_x _
theorem εy : ε y = 0 := by rw [y, map_add, ε, eval_x, eval_z, add_zero]
theorem εt : ε t = 0 := eval_t _

theorem ext_gy {R : Type} [Ring R] [Algebra F R] {u v : A →ₐ[F] R}
    (hg : u g = v g) (hx : u x = v x) (hy : u y = v y) (ht : u t = v t) : u = v := by
  apply ext_hom _ hx _ ht
  · rw [show q = 1 + g from (twiceL 1 q).symm, map_add, map_add, hg, map_one, map_one]
  · rw [show z = x + y from (twiceL x z).symm, map_add, map_add, hx, hy]

set_option maxHeartbeats 800000 in
theorem coass : (Algebra.TensorProduct.assoc F F F A A A).toAlgHom.comp
      ((Algebra.TensorProduct.map Δ (.id F A)).comp Δ)
      = (Algebra.TensorProduct.map (.id F A) Δ).comp Δ := by
  apply ext_gy (R := A ⊗[F] B) <;>
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgHom.id_apply,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.assoc_tmul, Δg, Δx, Δy, Δt,
      G, X, Y, T, map_add, map_mul, map_one, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
      mul_one, add_tmul, tmul_add, add_assoc]
  abel

theorem counitL : (Algebra.TensorProduct.map ε (.id F A)).comp Δ = (Algebra.TensorProduct.lid F A).symm := by
  apply ext_gy (R := F ⊗[F] A) <;>
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgHom.id_apply,
      Algebra.TensorProduct.map_tmul, Δg, Δx, Δy, Δt, G, X, Y, T, map_add, map_mul, map_one,
      εg, εx, εy, εt, mul_zero, zero_tmul, add_zero, zero_add, Algebra.TensorProduct.lid_symm_apply]

theorem counitR : (Algebra.TensorProduct.map (.id F A) ε).comp Δ = (Algebra.TensorProduct.rid F F A).symm := by
  apply ext_gy (R := A ⊗[F] F) <;>
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgHom.id_apply,
      Algebra.TensorProduct.map_tmul, Δg, Δx, Δy, Δt, G, X, Y, T, map_add, map_one,
      εg, εx, εy, εt, tmul_zero, add_zero, Algebra.TensorProduct.rid_symm_apply]

instance bialg : Bialgebra F A := Bialgebra.ofAlgHom Δ ε coass counitL counitR

instance hopf : HopfAlgebra F A :=
  let h := conv_inverse (fun _ => rfl)
  HopfAlgebra.ofConvInverse h.choose.ofConv h.choose_spec.1 h.choose_spec.2

end Hopf64
end

open Hopf64

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202339.main) := by
  intro h
  exact no_symmetry MatrixCheck.nonzero (h F A)
