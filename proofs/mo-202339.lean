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

open Algebra.TensorProduct renaming tmul_mul_tmul → mulT, one_def → oneT, map → mapT, map_tmul → mapPure
open LinearMap renaming ext → linExt
open TensorProduct renaming tmul_add → tmulAdd, add_tmul → addTmul
open AlgHom renaming comp_apply → algComp, id_apply → algId

open AlgEquiv renaming toAlgHom_apply → toAlg
open _root_ renaming map_one → m1, map_zero → m0, mul_assoc → ma,
  add_assoc → aa,
  mul_add → ld,
  add_mul → rd,
  congrFun → cf,
  congrArg → ca,
  add_left_comm → alc,
  add_comm → acm,
  map_add → madd,
  map_mul → mmul,
  one_mul → om,
  mul_one → mo,
  zero_mul → zm,
  mul_zero → mz,
  add_zero → az,
  zero_add → za,
  pow_zero → pz0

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

lemma rules : Rules q x z t := by
  constructor
  all_goals
    simp only [q, x, z, t, π, ← mmul, ← madd, ← m0 (RingQuot.mkAlgHom F Rel)]
    apply RingQuot.mkAlgHom_rel
    constructor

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
    cases e <;> simp only [pq, px, pz, pt, m0, mmul, madd,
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

lemma ext_hom {f g : A →ₐ[F] R}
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

lemma split2 (r : F) : r = 0 ∨ r = 1 := by
  revert r
  decide

lemma twice {R : Type} [AddCommMonoid R] [Module F R] (u : R) : u + u = 0 := by
  have e : (1:F) + 1 = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using ca (· • u) e

lemma twiceL {R : Type} [AddCommMonoid R] [Module F R] (u v : R) : u + (u + v) = v := by
  rw [← aa, twice, za]

lemma word_ind {C : A → Prop} (h0 : C 0) (h1 : C 1)
    (hadd : ∀ a b, C a → C b → C (a + b))
    (hq : ∀ a, C a → C (q * a)) (hx : ∀ a, C a → C (x * a))
    (hz : ∀ a, C a → C (z * a)) (ht : ∀ a, C a → C (t * a))
    (u : A) : C u := by
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective F Rel u
  suffices ∀ a, C a → C (π p * a) by simpa [π] using this 1 h1
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    intro a ha
    rcases split2 r with rfl | rfl
    · simpa using h0
    · simpa using ha
  | grade1 s =>
    intro a ha
    cases s
    · exact hq a ha
    · exact hx a ha
    · exact hz a ha
    · exact ht a ha
  | mul a b ia ib =>
    intro v hv
    rw [mmul, ma]
    exact ia _ (ib _ hv)
  | add a b ia ib =>
    intro v hv
    rw [madd, rd]
    exact hadd _ _ (ia v hv) (ib v hv)

lemma qqA (r : A) : q * (q * r) = 0 := by
  simpa [ma, rd] using ca (· * r) rules.qq
lemma xqA (r : A) : x * (q * r) = q * (x * r) := by
  simpa [ma, rd] using ca (· * r) rules.xq
lemma zqA (r : A) : z * (q * r) = q * (z * r) := by
  simpa [ma, rd] using ca (· * r) rules.zq
lemma tqA (r : A) : t * (q * r) = q * (t * r) := by
  simpa [ma, rd] using ca (· * r) rules.tq
lemma xxxxA (r : A) : x * (x * (x * (x * r))) = 0 := by
  simpa [ma, rd] using ca (· * r) rules.xxxx
lemma zzA (r : A) : z * (z * r) = q * r := by
  simpa [ma, rd] using ca (· * r) rules.zz
lemma zxA (r : A) : z * (x * r) = x * (z * r) + q * r := by
  simpa [ma, rd] using ca (· * r) rules.zx
lemma txA (r : A) : t * (x * r) = x * (t * r) + z * r + q * (x * r) := by
  simpa [ma, rd] using ca (· * r) rules.tx
lemma tzA (r : A) : t * (z * r) = z * (t * r) + q * (x * r) := by
  simpa [ma, rd] using ca (· * r) rules.tz
lemma ttttA (r : A) : t * (t * (t * (t * r))) = q * r + q * (x * (x * r)) + q * (x * (z * r)) := by
  simpa [ma, rd] using ca (· * r) rules.tttt

/-- A single commutator in the socle. -/
def s : A := q * (x * (x * (x * (z * (t * (t * t))))))

def b : A := (1 + x*x) * (x * (x+z))
def w : A := b * (t * (t * t))

def D (a : A) := t * a + a * t

lemma dmul (a c : A) : D (a * c) = D a * c + a * D c := by
  simp only [D, ld, rd, ma, aa, twiceL]

lemma dx : D x = z + q*x := by
  rw [D, rules.tx, aa (x*t), add_right_comm (x*t), twice, za]

lemma dxx : D (1 + x*x) = q := by
  have e : D (1 + x*x) = D (x*x) := by
    simp only [D, ld, rd, om, mo, aa]
    rw [alc (_ * _), twiceL]
  rw [e, dmul, dx]
  simp only [ld, rd, ma, rules.zx, xqA, alc,
    acm, twice, az]

lemma dxy : D (x * (x+z)) = q * (x * (x+z)) := by
  have e : D (x+z) = z := by
    have f : D (x+z) = D x + D z := by rw [D, ld, rd, add_add_add_comm]; rfl
    rw [f, dx, D, rules.tz, add_right_comm (z*t), twice, za, aa, twice, az]
  rw [dmul, dx, e]
  simp only [ld, rd, ma, rules.zx, rules.zz, aa, alc,
    acm, twiceL]

lemma comm : t * b + b * t = q * (x * (x * (x * z))) := by
  change D ((1+x*x) * (x * (x+z))) = _
  rw [dmul, dxx, dxy, rd, om, twiceL]
  simp only [ma, xqA, ld, rules.xxxx, mz, za]

lemma cert : t * w + w * t = s := by
  simpa only [s, w, rd, ma] using ca (· * (t * (t * t))) comm

lemma kills : q * s = 0 ∧ x * s = 0 ∧ z * s = 0 ∧ t * s = 0 := by
  simp only [s, mz, az, ld, qqA, rules.xq, xqA, rules.zq, zqA, tqA, xxxxA, rules.zz, zzA, rules.zx, zxA, txA, tzA, rules.tttt, twice, eq_self, and_true]

lemma no_symmetry (hs : s ≠ 0) :
    ¬ OMA.S_mo_202339.IsSymmetricAlgebra F A := by
  rintro ⟨φ, hL, hR⟩
  let L := φ 1
  have cyclic (a b : A) : L (a*b) = L (b*a) := by
    simpa only [L, om, mo] using (hR 1 a b).symm.trans
      ((show φ (1*a) b = φ (a*1) b by rw [om, mo]).trans (hL a 1 b))
  have vanish : L s = 0 := by rw [← cert, madd, cyclic t w, twice]
  have left (a : A) : a * s = 0 ∨ a * s = s := by
    obtain ⟨hq,hx,hz,ht⟩ := kills
    induction a using word_ind with
    | h0 => exact .inl (zm _)
    | h1 => exact .inr (om _)
    | hadd a b ha hb =>
      rw [rd]
      rcases ha with ha|ha <;> rcases hb with hb|hb <;>
        simp only [ha, hb, az, za, twice, or_true, true_or, eq_self]
    | hq a ha | hx a ha | hz a ha | ht a ha =>
      left
      rw [ma]
      rcases ha with ha|ha <;> simp only [ha, mz, hq, hx, hz, ht]
  apply hs
  apply φ.injective
  rw [m0]
  ext a
  have e : φ s a = L (a * s) := by simpa only [mo] using hL s 1 a
  rw [e]
  rcases left a with h|h
  · rw [h, m0]; rfl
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

def act (m : Mat) : Module.End F V := LinearMap.pi (λ i ↦ lin (m i))

def plus (u v : Mat) : Mat := λ i ↦ u i ++ v i
def dot (u v : Mat) : Mat := λ i ↦ (u i).flatMap v

lemma app (u v : Row) : lin (u ++ v) = lin u + lin v := by
  induction u with
  | nil => simp [lin]
  | cons a l ih => simp only [List.cons_append, lin, ih, aa]

lemma lin_mul (u : Row) (v : Mat) (f : V) :
    lin (u.flatMap v) f = lin u (act v f) := by
  induction u with
  | nil => rfl
  | cons i r ih =>
    rw [List.flatMap_cons, app, lin, LinearMap.add_apply, ih]
    rfl

lemma act_plus (u v : Mat) : act u + act v = act (plus u v) := by
  apply linExt
  intro f
  funext i
  change (lin (u i) + lin (v i)) f = lin (u i ++ v i) f
  rw [app]

lemma act_dot (u v : Mat) : act u * act v = act (dot u v) := by
  exact linExt fun f => funext fun i => (lin_mul (u i) v f).symm

lemma act_nil : (0 : Module.End F V) = act (λ _ ↦ []) := by
  rfl

def insertOrCancel (i : Idx) (r : Row) : Row :=
  if i ∈ r then r.erase i else i :: r

def parity : Row → Row := List.foldr insertOrCancel []

lemma lin_perm {l r : Row} (h : l.Perm r) : lin l = lin r := by
  induction h with
  | nil => rfl
  | cons _ _ e => rw [lin, lin, e]
  | swap i j l => simp only [lin, alc]
  | trans _ _ e f => exact e.trans f

lemma lin_parity (r : Row) : lin (parity r) = lin r := by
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

lemma equal (a b : Mat) (h : ∀ i, parity (a i ++ b i) = []) :
    act a = act b := by
  apply linExt
  intro f
  funext i
  have e := lin_parity (a i ++ b i)
  rw [h i, lin, app] at e
  have ee : lin (a i) = lin (b i) := by
    calc
      _ = lin (a i) + (lin (a i) + lin (b i)) := by rw [← e, az]
      _ = _ := twiceL _ _
  change lin (a i) f = lin (b i) f
  rw [ee]

/-! The last two matrices repeat in blocks of sixteen rows. For T, only
the first block wraps around. Later blocks also have a subdiagonal entry. -/
def Q : Mat := λ i ↦ if i % 2 = 0 then [] else [i-1]
def X : Mat := λ i ↦ if i % 8 < 2 then [] else [if i % 8 < 4 then i+2 else i-4]

def baseRow (l : List Row) (i : Idx) := l[i.val % 16]?.getD []

def shift (i : Idx) (a : Row) := a.map (λ j ↦ i - i % 16 + j)

def Z : Mat := λ i ↦ shift i (baseRow [
    [], [4], [4, 8], [5, 6, 9],
    [0], [1], [2, 12], [3, 13],
    [0], [1, 12], [2, 12], [3, 13, 14],
    [4, 8], [5, 9], [6, 10], [7, 11]] i)

def T : Mat := λ i ↦
  let a := baseRow [
    [], [2, 48], [], [50],
    [4, 8], [4, 5, 6, 9, 52], [6, 10], [6, 7, 11, 54, 56],
    [4, 8], [5, 9, 10, 56], [6, 10], [7, 11, 52, 58],
    [], [12, 14, 48, 60], [], [14, 50, 62]] i
  if i < 16 then a else (i-16) :: shift i (a.filter (· < 16))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
lemma table : Rules (act Q) (act X) (act Z) (act T) := by
  constructor <;>
    simp only [act_plus, act_dot, act_nil] <;>
    apply equal <;> decide +kernel

def ρ : A →ₐ[F] Module.End F V := evaluate table

lemma nonzero : s ≠ 0 := by
  have e : ρ s (λ i ↦ if i = 0 then 1 else 0) 63 = 1 := by
    simp only [ρ, s, mmul, eval_q, eval_x, eval_z, eval_t, act_dot]
    decide +kernel
  intro h
  rw [h, m0] at e
  exact zero_ne_one (α := F) e

end MatrixCheck

/-! The 64 normal words span. First check closure under q, then x, z and t. -/
def W (i : Fin 2 × Fin 4 × Fin 2 × Fin 4) : A :=
  q ^ i.1.val * (x ^ i.2.1.val * (z ^ i.2.2.1.val * t ^ i.2.2.2.val))

def M := Submodule.span F (Set.range W)

lemma memW (i j k l : ℕ) (hi : i < 2) (hj : j < 4) (hk : k < 2) (hl : l < 4) :
    q ^ i * (x ^ j * (z ^ k * t ^ l)) ∈ M :=
  Submodule.subset_span ⟨(⟨i,hi⟩, ⟨j,hj⟩, ⟨k,hk⟩, ⟨l,hl⟩), rfl⟩

lemma memX (j k l : ℕ) (hj : j < 4) (hk : k < 2) (hl : l < 4) :
    x ^ j * (z ^ k * t ^ l) ∈ M := by
  simpa only [pz0, om] using memW 0 j k l (by decide) hj hk hl

lemma memZ (k l : ℕ) (hk : k < 2) (hl : l < 4) :
    z ^ k * t ^ l ∈ M := by
  simpa only [pz0, om] using memX 0 k l (by decide) hk hl

lemma memT (l : ℕ) (hl : l < 4) : t ^ l ∈ M := by
  simpa only [pz0, om] using memZ 0 l (by decide) hl

lemma mem1 : (1 : A) ∈ M := by simpa only [pz0] using memT 0 (by decide)

def Stable (u : A) : Prop := ∀ v ∈ M, u * v ∈ M

lemma stable (u : A) (e : ∀ (i j k l : ℕ), i < 2 → j < 4 → k < 2 → l < 4 →
    u * (q ^ i * (x ^ j * (z ^ k * t ^ l))) ∈ M) : Stable u := λ v hv ↦ by
  refine Submodule.span_induction (p := λ a _ ↦ u * a ∈ M) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨⟨i,j,k,l⟩,rfl⟩
    exact e i j k l i.isLt j.isLt k.isLt l.isLt
  · rw [mz]; exact M.zero_mem
  · intro a b _ _ ha hb
    rw [ld]
    exact M.add_mem ha hb
  · intro c a _ ha
    rw [mul_smul_comm]
    exact M.smul_mem c ha

lemma stabQ : Stable q := by
  apply stable
  intro i j k l hi hj hk hl
  rcases i with _ | ⟨_|i⟩
  · rw [pz0, om]
    simpa only [pow_one] using memW 1 j k l (by decide) hj hk hl
  · rw [pow_one, qqA]; exact M.zero_mem
  · omega

lemma crossQ (u : A) (e : ∀ a, u * (q * a) = q * (u * a))
    (h : ∀ (j k l : ℕ), j < 4 → k < 2 → l < 4 → u * (x ^ j * (z ^ k * t ^ l)) ∈ M) :
    Stable u := by
  apply stable
  intro i j k l hi hj hk hl
  rcases i with _ | ⟨_|i⟩
  · rw [pz0, om]; exact h j k l hj hk hl
  · rw [pow_one, e]; exact stabQ _ (h j k l hj hk hl)
  · omega

lemma stabX : Stable x := by
  apply crossQ x xqA
  intro j k l hj hk hl
  by_cases he : j = 3
  · subst j
    simp only [pow_succ, pz0, om, ma, xxxxA]
    exact M.zero_mem
  rw [← ma, ← pow_succ']
  exact memX (j+1) k l (by omega) hk hl

lemma crossX (u : A) (e : ∀ a, u * (q * a) = q * (u * a))
    (step : ∀ a ∈ M, u * a ∈ M → u * (x * a) ∈ M)
    (h : ∀ (k l : ℕ), k < 2 → l < 4 → u * (z ^ k * t ^ l) ∈ M) : Stable u := by
  apply crossQ u e
  intro j k l hj hk hl
  induction j with
  | zero => rw [pz0, om]; exact h k l hk hl
  | succ j ih =>
    rw [pow_succ', ma]
    exact step _ (memX j k l (by omega) hk hl) (ih (by omega))

lemma stabZ : Stable z := by
  apply crossX z zqA
  · intro a ha h
    rw [zxA]
    exact M.add_mem (stabX _ h) (stabQ _ ha)
  intro k l hk hl
  rcases k with _ | ⟨_|k⟩
  · rw [pz0, om]
    simpa only [pow_one] using memZ 1 l (by decide) hl
  · rw [pow_one, zzA]
    exact stabQ _ (memT l hl)
  · omega

lemma stabT : Stable t := by
  apply crossX t tqA
  · intro a ha h
    rw [txA]
    exact M.add_mem (M.add_mem (stabX _ h) (stabZ _ ha)) (stabQ _ (stabX _ ha))
  intro k l hk hl
  have e : t * t ^ l ∈ M := by
    by_cases he : l = 3
    · subst l
      simp only [pow_succ, pz0, om, ma, rules.tttt]
      have hq := stabQ _ mem1
      have hx := stabX _ mem1
      have hz := stabZ _ mem1
      rw [mo] at hq hx hz
      exact M.add_mem (M.add_mem hq (stabQ _ (stabX _ hx))) (stabQ _ (stabX _ hz))
    rw [← pow_succ']
    exact memT _ (by omega)
  rcases k with _ | ⟨_|k⟩
  · rw [pz0, om]; exact e
  · rw [pow_one, tzA]
    exact M.add_mem (stabZ _ e) (stabQ _ (stabX _ (memT l hl)))
  · omega

lemma span_eq : M = ⊤ := by
  apply top_unique
  exact λ a _ ↦ word_ind (C := λ v ↦ v ∈ M) M.zero_mem mem1
    (λ _ _ ha hb ↦ M.add_mem ha hb) stabQ stabX stabZ stabT a

instance dimension : FiniteDimensional F A := by
  have h : M.FG := Submodule.fg_span (Set.finite_range W)
  rw [span_eq] at h
  exact ⟨h⟩

/-! The successive kernels of q, z, x, t. On each kernel the next
operator commutes with every left multiplication and is nilpotent. -/
lemma ε_rules : Rules (0:F) 0 0 0 := by
  constructor <;> simp

def ε : A →ₐ[F] F := evaluate ε_rules

lemma word_comm (u v : A)
    (hq : ∀ a, u*(q*(a*v)) = q*(u*(a*v)))
    (hx : ∀ a, u*(x*(a*v)) = x*(u*(a*v)))
    (hz : ∀ a, u*(z*(a*v)) = z*(u*(a*v)))
    (ht : ∀ a, u*(t*(a*v)) = t*(u*(a*v))) (a : A) :
    u*(a*v) = a*(u*v) := by
  induction a using word_ind with
  | h0 => rw [zm, zm, mz]
  | h1 => rw [om, om]
  | hadd a b ha hb => rw [rd, rd, ld, ha, hb]
  | hq a ha => rw [ma, ma, hq, ha]
  | hx a ha => rw [ma, ma, hx, ha]
  | hz a ha => rw [ma, ma, hz, ha]
  | ht a ha => rw [ma, ma, ht, ha]

lemma cQ (a v : A) : q * (a * v) = a * (q * v) := by
  apply word_comm
  · exact λ _ ↦ rfl
  · exact λ _ ↦ (xqA _).symm
  · exact λ _ ↦ (zqA _).symm
  · exact λ _ ↦ (tqA _).symm

lemma kQ {v : A} (h : q*v = 0) (a : A) : q * (a*v) = 0 := by rw [cQ, h, mz]

lemma cZ (a v : A) (h : q*v = 0) : z * (a*v) = a * (z*v) := by
  apply word_comm
  · exact λ _ ↦ zqA _
  · intro b; rw [zxA, kQ h, az]
  · exact λ _ ↦ rfl
  · intro b; rw [tzA, ← xqA, kQ h, mz, az]

lemma kZ {v : A} (h : q*v = 0) (j : z*v = 0) (a : A) : z * (a*v) = 0 := by
  rw [cZ a v h, j, mz]

lemma cX (a v : A) (h : q*v = 0) (j : z*v = 0) : x * (a*v) = a * (x*v) := by
  apply word_comm
  · exact λ _ ↦ xqA _
  · exact λ _ ↦ rfl
  · intro b; rw [zxA, kQ h, az]
  · intro b; rw [txA, ← xqA, kQ h, kZ h j, mz, az, az]

lemma kX {v : A} (h : q*v = 0) (j : z*v = 0) (k : x*v = 0) (a : A) :
    x * (a*v) = 0 := by
  rw [cX a v h j, k, mz]

lemma cT (a v : A) (h : q*v = 0) (j : z*v = 0) (k : x*v = 0) :
    t * (a*v) = a * (t*v) := by
  apply word_comm
  · exact λ _ ↦ tqA _
  · intro b; rw [txA, kX h j k, kZ h j, mz, az, az]
  · intro b; rw [tzA, kX h j k, mz, az]
  · exact λ _ ↦ rfl

lemma on_kernel (a v : A) (h : q*v = 0) (j : z*v = 0) (k : x*v = 0)
    (l : t*v = 0) : a * v = ε a • v := by
  induction a using word_ind <;>
    simp_all only [rd, ma, ε, madd, m0, mmul, m1,
      eval_q, eval_x, eval_z, eval_t, zm, om, zero_smul, one_smul,
      add_smul, mul_smul_comm, smul_zero]

section Vanishing
variable {I : Type}

/-- Pointwise left multiplication. -/
def L (r : A) (f : I → A) (i : I) := r * f i

lemma ascend {C : (I → A) → Prop} (r : A) (step : ∀ v, C v → C (L r v))
    (nil : ∀ v, C v → L r (L r (L r (L r v))) = 0)
    (kill : ∀ v, C v → L r v = 0 → v = 0) : ∀ v, C v → v = 0 := λ v h ↦ by
  have h1 := step v h
  have h2 := step _ h1
  have h3 := step _ h2
  exact kill v h (kill _ h1 (kill _ h2 (kill _ h3 (nil v h))))

/-- If a system of homogeneous equations is stable under multiplications
commuting on the range, it suffices to test it on the common kernel. -/
lemma vanish (P : (I → A) → Prop)
    (step : ∀ f, P f → ∀ r, (∀ a i, r * (a * f i) = a * (r * f i)) → P (L r f))
    (last : ∀ f, P f → (∀ a i, a * f i = ε a • f i) → f = 0) :
    ∀ f, P f → f = 0 := by
  apply ascend (C := P) q
  · exact λ f hf ↦ step f hf q (λ a _ ↦ cQ a _)
  · intro f _; funext i; exact qqA _
  suffices ∀ f, P f ∧ L q f = 0 → f = 0 from λ f hf h ↦ this f ⟨hf,h⟩
  apply ascend (C := λ f ↦ P f ∧ L q f = 0) z
  · rintro f ⟨hf,h⟩
    exact ⟨step f hf z (λ a i ↦ cZ a _ (cf h i)), funext λ i ↦ kQ (cf h i) z⟩
  · rintro f ⟨_,h⟩
    funext i
    have hi : q * f i = 0 := cf h i
    simp only [L, zzA, hi, mz, Pi.zero_apply]
  suffices ∀ f, (P f ∧ L q f = 0) ∧ L z f = 0 → f = 0 from λ f hf h ↦ this f ⟨hf,h⟩
  apply ascend (C := λ f ↦ (P f ∧ L q f = 0) ∧ L z f = 0) x
  · rintro f ⟨⟨hf,h⟩,j⟩
    exact ⟨⟨step f hf x (λ a i ↦ cX a _ (cf h i) (cf j i)),
      funext λ i ↦ kQ (cf h i) x⟩, funext λ i ↦ kZ (cf h i) (cf j i) x⟩
  · intro f _; funext i; exact xxxxA _
  suffices ∀ f, ((P f ∧ L q f = 0) ∧ L z f = 0) ∧ L x f = 0 → f = 0 from
    λ f hf h ↦ this f ⟨hf,h⟩
  apply ascend (C := λ f ↦ ((P f ∧ L q f = 0) ∧ L z f = 0) ∧ L x f = 0) t
  · rintro f ⟨⟨⟨hf,h⟩,j⟩,k⟩
    exact ⟨⟨⟨step f hf t (λ a i ↦ cT a _ (cf h i) (cf j i) (cf k i)),
      funext λ i ↦ kQ (cf h i) t⟩, funext λ i ↦ kZ (cf h i) (cf j i) t⟩,
      funext λ i ↦ kX (cf h i) (cf j i) (cf k i) t⟩
  · rintro f ⟨⟨⟨_,h⟩,j⟩,k⟩
    funext i
    have hi : q * f i = 0 := cf h i
    have ji : z * f i = 0 := cf j i
    have ki : x * f i = 0 := cf k i
    simp only [L, ttttA, hi, ji, ki, mz, za, Pi.zero_apply]
  rintro f ⟨⟨⟨hf,h⟩,j⟩,k⟩ l
  exact last f hf (λ a i ↦
    on_kernel a _ (cf h i) (cf j i) (cf k i) (cf l i))
end Vanishing

lemma ker_zero (a : A) (ha : ε a = 1) (v : A) (hv : a*v = 0) : v = 0 := by
  have h := vanish (I := Unit) (λ f ↦ a * f () = 0)
    (by intro f hf r hr; unfold L; rw [← hr,hf,mz])
    (by
      intro f hf he
      rw [he, ha, one_smul] at hf
      exact funext λ i ↦ by cases i; exact hf)
    (λ _ ↦ v) hv
  exact cf h ()

lemma unit (a : A) (ha : ε a = 1) : IsUnit a := by
  let f := LinearMap.mul F A a
  have hi : Function.Injective f := λ u v h ↦ by
    apply sub_eq_zero.mp
    apply ker_zero a ha
    rw [mul_sub]
    exact sub_eq_zero.2 h
  obtain ⟨b,hb⟩ := LinearMap.injective_iff_surjective.1 hi 1
  change a * b = 1 at hb
  exact ⟨⟨a,b,hb,hi (show a * (b*a) = a * 1 by rw [← ma,hb,om,mo])⟩,rfl⟩

instance nt : Nontrivial A := ⟨s,0,MatrixCheck.nonzero⟩
instance localRing : IsLocalRing A := by
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro a b h
  rcases split2 (ε a) with e|e
  · right
    apply unit
    simpa only [madd, m1, e, za] using ca ε h
  · exact .inl (unit _ e)

/-! The same argument constructs an antipode. Left convolution by the
identity has zero kernel. On the joint kernel this is just the counit axiom. -/
section Antipode
open WithConv Coalgebra
abbrev CV := WithConv (A →ₗ[F] A)
def J : CV := toConv LinearMap.id

variable [Coalgebra F A]
lemma conv_ker (he : ∀ a : A, counit (R := F) a = ε a) (g : CV) (hg : J * g = 0) : g = 0 := by
  let P : (A → A) → Prop := λ f ↦ ∃ u : CV, (∀ a, u.ofConv a = f a) ∧ J * u = 0
  have hstep : ∀ f, P f → ∀ r, (∀ a i, r * (a * f i) = a * (r * f i)) → P (L r f) := by
    rintro f ⟨u,hu,ku⟩ r hr
    let v : CV := toConv ((LinearMap.mul F A r).comp u.ofConv)
    have hv (i : A) : v.ofConv i = r * f i := by
      change r * u.ofConv i = _
      rw [hu]
    refine ⟨v,hv,?_⟩
    apply WithConv.ext
    apply linExt
    intro a
    have h : (J * v).ofConv a = r * (J * u).ofConv a := by
      rw [(ℛ F a).convMul_apply, (ℛ F a).convMul_apply, Finset.mul_sum]
      simp only [hu,hv,hr]
    rw [h,ku]
    exact mz r
  have hlast : ∀ f, P f → (∀ a i, a * f i = ε a • f i) → f = 0 := by
    rintro f ⟨u,hu,ku⟩ hr
    have h : J * u = (1 : CV) * u := by
      apply WithConv.ext
      apply linExt
      intro a
      rw [(ℛ F a).convMul_apply, (ℛ F a).convMul_apply]
      simp only [hu, J, ofConv_toConv, LinearMap.id_apply, LinearMap.convOne_apply,
        he, ← Algebra.smul_def]
      simp only [hr]
    rw [ku,om] at h
    exact funext λ i ↦ by rw [← hu, ← h]; rfl
  have e := vanish P hstep hlast (λ i ↦ g.ofConv i) ⟨g, λ _ ↦ rfl, hg⟩
  exact WithConv.ext (linExt λ i ↦ cf e i)

lemma conv_inverse (he : ∀ a : A, counit (R := F) a = ε a) : ∃ u : CV, u * J = 1 ∧ J * u = 1 := by
  have ha : Function.Injective (λ u : CV => J * u) := λ f g h ↦ by
    change J * f = J * g at h
    apply sub_eq_zero.mp
    apply conv_ker he
    exact (mul_sub J f g).trans (sub_eq_zero.2 h)
  let : Finite A := Module.finite_of_finite F
  let : Finite CV := Finite.of_injective (λ u : CV => λ a ↦ u.ofConv a)
    (λ _ _ h ↦ WithConv.ext (linExt λ a ↦ cf h a))
  obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.1 ha 1
  change J * u = 1 at hu
  exact ⟨u,ha (show J * (u*J) = J * 1 by rw [← ma,hu,om,mo]),hu⟩

end Antipode

/-! For the coproduct use the coordinates g = 1 + q and y = x + z. -/
section Change
variable {R : Type} [Ring R] [Algebra F R]

lemma change_rules {g x y t : R}
    (gg : g * g = 1) (xg : x * g = g * x) (yg : y * g = g * y)
    (tg : t * g = g * t) (xx : x * x * (x * x) = 0)
    (yy : y * y = x * x) (yx : y * x = x * y + (1 + g))
    (tx : t * x = x * t + g * x + y) (ty : t * y = y * t + x + y)
    (tt : t * t * (t * t) = (1 + g) * (1 + x * y)) : Rules (1 + g) x (x + y) t := by
  constructor
  · simp only [rd, ld, om, mo, gg, acm,
      twice]
  · rw [ld, rd, om, mo, xg]
  · simp only [ld, rd, om, mo, xg, yg, add_add_add_comm]
  · rw [ld, rd, om, mo, tg]
  · rwa [← ma x x]
  · simp only [rd,ld,yy,yx,aa,alc,acm,twiceL]
  · simp only [rd,ld,yx,aa]
  · simp only [rd,om,tx,aa,alc,acm,twiceL]
  · simp only [rd,ld,om,tx,ty,aa,alc,acm,twiceL]
  · rw [← ma t t, tt, ld x x y, ld (1+g) (x*x), ld (1+g) 1, mo]
    rw [aa (1+g), twiceL]
end Change

def g := (1:A) + q
def y := x + z

lemma gg : g * g = 1 := by
  simp only [g, rd, ld, om, mo, rules.qq, az, aa, twice]
lemma xg : x * g = g * x := by simp only [g,ld,rd,om,mo,rules.xq]
lemma yg : y * g = g * y := by
  simp only [y,rd,ld,xg]
  rw [show z * g = g * z by simp only [g,ld,rd,om,mo,rules.zq]]
lemma tg : t * g = g * t := by simp only [g,ld,rd,om,mo,rules.tq]
lemma yy : y * y = x * x := by
  simp only [y,rd,ld,rules.zz,rules.zx,aa,twice,az]
lemma yx : y * x = x * y + (1 + g) := by
  simp only [y,g,rd,ld,rules.zx,aa,twiceL]
lemma tx : t * x = x * t + g * x + y := by
  simp only [y,g,rd,om,rules.tx,aa,alc,acm,twiceL]
lemma ty : t * y = y * t + x + y := by
  simp only [y,rd,ld,rules.tx,rules.tz,aa,alc,acm,twiceL]
lemma t4 : t * (t * (t * t)) = (1 + g) * (1 + x * y) := by
  simp only [g,y,twiceL,rules.tttt,ld,mo,aa]

lemma ggA (v : A) : g * (g * v) = v := by rw [← ma, gg, om]
lemma xgA (v : A) : x * (g * v) = g * (x * v) := by rw [← ma, xg, ma]
lemma ygA (v : A) : y * (g * v) = g * (y * v) := by rw [← ma, yg, ma]
lemma tgA (v : A) : t * (g * v) = g * (t * v) := by rw [← ma, tg, ma]
lemma yyA (v : A) : y * (y * v) = x * (x * v) := by rw [← ma, yy, ma]
lemma yxA (v : A) : y * (x * v) = x * (y * v) + (v + g * v) := by
  rw [← ma, yx, rd, ma, rd, om]
lemma txB (v : A) : t * (x * v) = x * (t * v) + g * (x * v) + y * v := by
  rw [← ma, tx, rd, rd, ma, ma]
lemma tyA (v : A) : t * (y * v) = y * (t * v) + x * v + y * v := by
  rw [← ma, ty, rd, rd, ma]

abbrev B := A ⊗[F] A
def G : B := g ⊗ₜ[F] g
def X : B := x ⊗ₜ[F] (1:A) + (1:A) ⊗ₜ[F] x
def Y : B := y ⊗ₜ[F] (1:A) + g ⊗ₜ[F] y
def T : B := t ⊗ₜ[F] (1:A) + g ⊗ₜ[F] t + (g*x) ⊗ₜ[F] y

lemma GG : G * G = 1 := by
  rw [G,mulT,gg,oneT]

lemma XG : X * G = G * X := by
  simp only [X, G,
    mulT, ld, rd, om, mo, xg]

lemma YG : Y * G = G * Y := by
  simp only [Y, G,
    mulT, ld, rd, om, mo, gg, yg]

lemma TG : T * G = G * T := by
  simp only [T, G,
    mulT, ld, rd, ma, om, mo, gg, ggA, xg, yg, tg]

lemma XX : X * X = (x*x) ⊗ₜ[F] (1:A) + (1:A) ⊗ₜ[F] (x*x) := by
  simp only [X,
    mulT, ld, rd, om, mo]
  simp only [aa, alc, acm, twiceL]

lemma XXXX : X * X * (X * X) = 0 := by
  simp only [XX,
    mulT, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    ld, rd, ma, om, mo, za, az,
    rules.xxxx]
  simp only [twice]

lemma YY : Y * Y = X * X := by
  simp only [Y, XX,
    mulT, ld, rd, om, mo, gg, yg, yy]
  simp only [aa, alc, acm, twiceL]

lemma YX : Y * X = X * Y + (1 + G) := by
  simp only [Y, X, G,
    mulT, oneT,
    tmulAdd, addTmul, ld, rd, om, mo, xg, yx]
  simp only [aa, alc, acm, twiceL]

lemma twiceZ {R : Type} [AddCommGroup R] [Module F R] (u : R) : (2:ℤ) • u = 0 := by
  rw [show (2:ℤ) = 1+1 by rfl, add_smul, one_smul, twice]

lemma TX : T * X = X * T + G * X + Y := by
  simp only [T, X, Y, G,
    mulT, tmulAdd, addTmul, ld, rd, ma, om, mo, xg, xgA, yx, tx]
  abel_nf
  simp only [twiceZ, za]

lemma TY : T * Y = Y * T + X + Y := by
  simp only [T, X, Y,
    mulT, tmulAdd, addTmul, ld, rd, ma, om, mo, gg, ggA, xg, yg, ygA, tg, yy, yx, ty]
  abel_nf
  simp only [twiceZ, az]

lemma TT : T * T = (t*t) ⊗ₜ[F] (1:A) + (1:A) ⊗ₜ[F] (t*t) +
    ((g*y) ⊗ₜ[F] y + x ⊗ₜ[F] x + (x*x) ⊗ₜ[F] (x*x)) := by
  simp only [T,
    mulT, tmulAdd, addTmul, ld, rd, ma, om, mo, gg, ggA, xg, xgA, tg, tgA, yy, tx, ty]
  abel_nf
  simp only [twiceZ, za]

lemma ttx : t * (t * x) = x * (t * t) + y + g*y := by
  simp only [tx, txB, ty, tgA, ggA, ld]
  abel_nf
  simp only [twiceZ, za]

lemma tty : t * (t * y) = y * (t * t) + x + g*x := by
  simp only [tx, ty, tyA, ld]
  abel_nf
  simp only [twiceZ, za]

lemma ttxx : t * (t * (x * x)) = x * (x * (t * t)) := by
  have e : t * (x * x) = x * (x * t) + q := by
    simp only [txB, tx, ld, xgA, yx, show 1 + g = q by exact twiceL 1 q]
    abel_nf
    simp only [twiceZ, za]
  rw [e, ld, ← ma x x t, ← ma t, e, rd,
    rules.tq, ma, ma, aa, twice, az]

lemma threeZ {R : Type} [AddCommGroup R] [Module F R] (u : R) : (3:ℤ) • u = u := by
  rw [show (3:ℤ) = 2+1 by rfl, add_smul, one_smul, twiceZ, za]

lemma fourZ {R : Type} [AddCommGroup R] [Module F R] (u : R) : (4:ℤ) • u = 0 := by
  rw [show (4:ℤ) = 2+2 by rfl, add_smul, twiceZ, az]

set_option maxHeartbeats 800000 in
lemma TTTT : T * T * (T * T) = (1 + G) * (1 + X * Y) := by
  simp only [TT, X, Y, G, t4, ttx, tty, ttxx,
    mulT, oneT,
    tmulAdd, addTmul, TensorProduct.tmul_zero,
    ld, rd, ma, om, mo, az,
    gg, ggA, xg, xgA, ygA, tgA, yy, yx, yxA, rules.xxxx]
  abel_nf
  simp only [twiceZ, threeZ, fourZ, za, az]

def Δ : A →ₐ[F] B :=
  evaluate (R := B) (change_rules (R := B) GG XG YG TG XXXX YY YX TX TY TTTT)

lemma Δg : Δ g = G := by rw [g, madd, m1, Δ, eval_q, twiceL]
lemma Δx : Δ x = X := by rw [Δ,eval_x]
lemma Δy : Δ y = Y := by rw [y, madd, Δ, eval_z, eval_x, twiceL]
lemma Δt : Δ t = T := by rw [Δ,eval_t]
lemma εg : ε g = 1 := by rw [g, madd, m1, ε, eval_q, az]
lemma εx : ε x = 0 := eval_x _
lemma εy : ε y = 0 := by rw [y, madd, ε, eval_x, eval_z, az]
lemma εt : ε t = 0 := eval_t _

lemma ext_gy {R : Type} [Ring R] [Algebra F R] {u v : A →ₐ[F] R}
    (hg : u g = v g) (hx : u x = v x) (hy : u y = v y) (ht : u t = v t) : u = v := by
  apply ext_hom _ hx _ ht
  · rw [show q = 1 + g from (twiceL 1 q).symm, madd, madd, hg, m1, m1]
  · rw [show z = x + y from (twiceL x z).symm, madd, madd, hx, hy]

set_option maxHeartbeats 800000 in
lemma coass : (Algebra.TensorProduct.assoc F F F A A A).toAlgHom.comp
      ((mapT Δ (.id F A)).comp Δ)
      = (mapT (.id F A) Δ).comp Δ := by
  apply ext_gy (R := A ⊗[F] B) <;>
    simp only [algComp, toAlg, algId,
      mapPure, Algebra.TensorProduct.assoc_tmul, Δg, Δx, Δy, Δt,
      G, X, Y, T, madd, mmul, m1, ld, mulT, oneT,
      mo, add_tmul, tmul_add, aa]
  abel

lemma counitL : (mapT ε (.id F A)).comp Δ = (Algebra.TensorProduct.lid F A).symm := by
  apply ext_gy (R := F ⊗[F] A) <;>
    simp only [algComp, toAlg, algId,
      mapPure, Δg, Δx, Δy, Δt, G, X, Y, T, madd, mmul, m1,
      εg, εx, εy, εt, mz, zero_tmul, az, za, Algebra.TensorProduct.lid_symm_apply]

lemma counitR : (mapT (.id F A) ε).comp Δ = (Algebra.TensorProduct.rid F F A).symm := by
  apply ext_gy (R := A ⊗[F] F) <;>
    simp only [algComp, toAlg, algId,
      mapPure, Δg, Δx, Δy, Δt, G, X, Y, T, madd, m1,
      εg, εx, εy, εt, tmul_zero, az, Algebra.TensorProduct.rid_symm_apply]

instance bialg : Bialgebra F A := Bialgebra.ofAlgHom Δ ε coass counitL counitR

instance hopf : HopfAlgebra F A :=
  let h := conv_inverse (λ _ ↦ rfl)
  HopfAlgebra.ofConvInverse h.choose.ofConv h.choose_spec.1 h.choose_spec.2

end Hopf64
end

open Hopf64

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202339.main) :=
  λ h ↦ no_symmetry MatrixCheck.nonzero (h F A)
