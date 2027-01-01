import OMAStatements.S_mo_259816_c2

/-!
用 bar 复形直接证明 Ivanov 与 Zaikovskii 命题 5.1 的障碍。
若有这样的分解，则在没有 2-挠元的群上，模 2 商映射诱导的同调映射有自然左逆。
在整数平面上，这与模 2 后三条直线之间的二次关系矛盾。逐次插入新生成元，再对相应坐标
取 cap product，可将障碍推广到所有更高次数，无需 Künneth 定理。
-/

namespace Plane
open OMA.S_mo_259816_c2
noncomputable section

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
variable {n : ℕ}

lemma two_cases (a : F) : a = 0 ∨ a = 1 := by
  exact (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a

lemma twice {M : Type} [AddCommGroup M] [Module F M] (x : M) : x + x = 0 := by
  rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]

lemma twice_left {M : Type} [AddCommGroup M] [Module F M] (x y : M) :
    x + (x + y) = y := by rw [← add_assoc, twice, zero_add]

lemma byWords {X : Type} {P : C X → Prop} (x : C X) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b)) (gen : ∀ l, P (word l)) : P x := by
  refine Finsupp.induction_linear x zero add ?_
  intro l c
  rcases two_cases c with rfl | rfl
  · simpa using zero
  · exact gen l

lemma byDeg {X : Type} {x : C X} {P : C X → Prop} (hx : x ∈ degree X n)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (gen : ∀ l : List X, l.length = n → P (word l)) : P x := by
  unfold degree at hx
  induction hx using Submodule.span_induction with
  | mem z hz => obtain ⟨l, hl, rfl⟩ := hz; exact gen l hl
  | zero => exact zero
  | add x y _ _ h k => exact add x y h k
  | smul c x _ h =>
    rcases two_cases c with rfl | rfl
    · simpa using zero
    · simpa using h

lemma degWord {X : Type} (l : List X) : word l ∈ degree X l.length :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

@[simp] lemma extend_word {X M : Type} [AddCommGroup M] [Module F M]
    (g : List X → M) (l : List X) : extend g (word l) = g l := by
  simp [extend, word, Finsupp.linearCombination_single]

omit [AddCommGroup A] in
@[simp] lemma pre_word (a : A) (l : List A) : pre a (word l) = word (a :: l) :=
  extend_word _ _

@[simp] lemma push_word (f : A →+ B) (l : List A) :
    push f (word l) = word (l.map f) := extend_word _ _

@[simp] lemma d_word (l : List A) : d A (word l) = faces l := extend_word _ _

omit [AddCommGroup A] in
lemma deg_pre (a : A) {z : C A} (hz : z ∈ degree A n) : pre a z ∈ degree A (n+1) := by
  refine byDeg (P := fun w => pre a w ∈ degree A (n+1)) hz ?_ ?_ ?_
  · simp
  · intro x y h k; rw [map_add]; exact Submodule.add_mem _ h k
  · intro l hl
    rw [pre_word, ← hl]; exact degWord (a :: l)

lemma deg_push (f : A →+ B) {z : C A} (hz : z ∈ degree A n) :
    push f z ∈ degree B n := by
  refine byDeg (P := fun w => push f w ∈ degree B n) hz ?_ ?_ ?_
  · simp
  · intro x y h k; rw [map_add]; exact Submodule.add_mem _ h k
  · intro l hl
    simpa [hl] using degWord (l.map f)

lemma push_pre (f : A →+ B) (a : A) (z : C A) :
    push f (pre a z) = pre (f a) (push f z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l => simp

lemma push_comp (g : B →+ D) (f : A →+ B) (z : C A) :
    push g (push f z) = push (g.comp f) z := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l => simp [List.map_map]

lemma push_faces (f : A →+ B) (l : List A) : push f (faces l) = faces (l.map f) := by
  induction l with
  | nil => simp [faces]
  | cons a l ih =>
    cases l with
    | nil => simp [faces]
    | cons b l =>
      simp only [List.map_cons] at ih ⊢
      rw [faces, faces]
      simp only [map_add, push_word, List.map_cons, push_pre, ih]

lemma push_d (f : A →+ B) (z : C A) : push f (d A z) = d B (push f z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l => simp [push_faces]

lemma push_cycle (f : A →+ B) {z : C A} (hz : z ∈ cycles A n) :
    push f z ∈ cycles B n :=
  ⟨deg_push f hz.1, show d B (push f z) = 0 by rw [← push_d, show d A z = 0 from hz.2, map_zero]⟩

/-! 在所有可能的位置插入同一个一次链。 -/

def insertWord (t : A) : List A → C A
  | [] => word [t]
  | a :: l => word (t :: a :: l) + pre a (insertWord t l)

def ins (t : A) : C A →ₗ[F] C A := extend (insertWord t)

omit [AddCommGroup A] in
@[simp] lemma ins_word (t : A) (l : List A) : ins t (word l) = insertWord t l :=
  extend_word _ _

omit [AddCommGroup A] in
lemma ins_pre (t a : A) (z : C A) :
    ins t (pre a z) = pre t (pre a z) + pre a (ins t z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]; abel
  | gen l => simp [insertWord]

omit [AddCommGroup A] in
lemma deg_ins (t : A) {z : C A} (hz : z ∈ degree A n) :
    ins t z ∈ degree A (n+1) := by
  refine byDeg (P := fun w => ins t w ∈ degree A (n+1)) hz ?_ ?_ ?_
  · simp
  · intro x y h k; rw [map_add]; exact Submodule.add_mem _ h k
  · intro l hl
    subst n
    rw [ins_word]
    clear hz
    induction l with
    | nil => exact degWord [t]
    | cons a l ih =>
      rw [insertWord]
      exact Submodule.add_mem _ (degWord (t :: a :: l)) (deg_pre a ih)

lemma push_ins (f : A →+ B) (t : A) (z : C A) :
    push f (ins t z) = ins (f t) (push f z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l =>
    simp only [ins_word, push_word]
    induction l with
    | nil => simp [insertWord]
    | cons a l ih => simp [insertWord, push_pre, ih]

def joinHead (a : A) : C A →ₗ[F] C A := extend fun
  | [] => 0
  | b :: l => word ((a+b) :: l) + word (a :: l) + word (b :: l)

lemma d_pre (a : A) (z : C A) : d A (pre a z) = joinHead a z + pre a (d A z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]; abel
  | gen l => cases l <;> simp [joinHead, faces]

lemma join_pre (a b : A) (z : C A) :
    joinHead a (pre b z) = pre (a+b) z + pre a z + pre b z := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]; abel
  | gen l => simp [joinHead]

lemma join_ins (a t : A) (l : List A) :
    joinHead a (insertWord t l) + joinHead t (word (a :: l)) =
      pre t (joinHead a (word l)) + ins t (joinHead a (word l)) := by
  have hs : joinHead a (word (t :: l)) = joinHead t (word (a :: l)) := by
    simp only [joinHead, extend_word, add_comm a t]
    abel
  cases l with
  | nil =>
    rw [insertWord, hs, twice]
    simp [joinHead]
  | cons b l =>
    rw [insertWord, map_add, hs, join_pre, add_right_comm, twice, zero_add]
    rw [← pre_word b l]
    rw [join_pre]
    simp only [map_add, ins_pre, ins_word]
    symm
    generalize pre t (pre (a+b) (word l)) = x, pre t (pre a (word l)) = y,
      pre t (pre b (word l)) = z
    rw [add_add_add_comm x _ y, add_add_add_comm (x+y) _ z,
      ← add_assoc (x + y + z), twice, zero_add]

lemma d_ins (t : A) (z : C A) : d A (ins t z) = ins t (d A z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l =>
    induction l with
    | nil => simp [insertWord, faces]
    | cons a l ih =>
      rw [← pre_word, ins_pre, map_add, d_pre t, d_pre a, d_pre a, ih, map_add, map_add, ins_pre,
        pre_word, ins_word]
      have h := join_ins a t l
      rw [add_add_add_comm, add_comm (joinHead t _), h]
      simp only [twice_left, add_comm, add_left_comm]

/-! 与加性特征取 cap product。 -/

def cap (u : A →+ F) : C A →ₗ[F] C A :=
  extend fun
    | [] => 0
    | a :: l => u a • word l

lemma cap_pre (u : A →+ F) (a : A) (z : C A) : cap u (pre a z) = u a • z := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k, smul_add]
  | gen l => simp [cap]

lemma cap_d (u : A →+ F) (z : C A) : cap u (d A z) = d A (cap u z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l =>
    match l with
    | [] => simp [cap, faces]
    | [a] => simp [cap, faces]
    | a :: b :: l =>
      rw [d_word, faces, map_add, cap_pre]
      simp only [map_add, cap, extend_word, add_smul, map_smul, d_word, twice,
        zero_add, add_comm, add_left_comm]

lemma cap_deg (u : A →+ F) {z : C A} (hz : z ∈ degree A (n+1)) :
    cap u z ∈ degree A n := by
  refine byDeg (P := fun w => cap u w ∈ degree A n) hz ?_ ?_ ?_
  · simp
  · intro x y h k; rw [map_add]; exact Submodule.add_mem _ h k
  · intro l hl
    cases l with
    | nil => simp at hl
    | cons a l =>
      simp at hl
      subst n
      rw [← pre_word, cap_pre]
      exact Submodule.smul_mem _ _ (degWord l)

lemma cap_push (u : B →+ F) (f : A →+ B) (z : C A) :
    cap u (push f z) = push f (cap (u.comp f) z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l => cases l <;> simp [cap]



abbrev ix (A : Type) [AddCommGroup A] : A →+ ℤ × A := AddMonoidHom.inr _ _
abbrev px (A : Type) [AddCommGroup A] : ℤ × A →+ A := AddMonoidHom.snd _ _
abbrev unitX (A : Type) [AddCommGroup A] : ℤ × A := (1, 0)
abbrev raiseMap (f : A →+ A) := (AddMonoidHom.id ℤ).prodMap f
abbrev parity (A : Type) [AddCommGroup A] : ℤ × A →+ F :=
  (Int.castAddHom F).comp (AddMonoidHom.fst _ _)

def down (A : Type) [AddCommGroup A] : C (ℤ × A) →ₗ[F] C A :=
  (push (px A)).comp (cap (parity A))

lemma down_d (z : C (ℤ × A)) : down A (d _ z) = d A (down A z) := by
  simp only [down, LinearMap.comp_apply, cap_d, push_d]

lemma down_cycle {z : C (ℤ × A)} (hz : z ∈ cycles _ (n+1)) :
    down A z ∈ cycles _ n :=
  ⟨deg_push _ (cap_deg _ hz.1), show d A (down A z) = 0 by
    rw [← down_d, show d _ z = 0 from hz.2, map_zero]⟩

lemma down_raise (f : A →+ A) (z : C (ℤ × A)) :
    down A (push (raiseMap f) z) = push f (down A z) := by
  simp only [down, LinearMap.comp_apply, cap_push, push_comp]
  rfl

lemma down_up (z : C A) :
    down A (ins (unitX A) (push (ix A) z)) = z := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l =>
    have hi : ∀ w : List (ℤ × A), cap (parity A) (word (unitX A :: w)) = word w := by
      intro w
      rw [← pre_word, cap_pre, show parity A (unitX A) = 1 from Int.cast_one, one_smul]
    have hm : (l.map (ix A)).map (px A) = l := by
      rw [List.map_map]
      exact List.map_id _
    simp only [down, LinearMap.comp_apply, push_word, ins_word]
    cases l with
    | nil => rw [List.map_nil, insertWord, hi, push_word]; rfl
    | cons a l =>
      rw [List.map_cons, insertWord, map_add, hi, cap_pre,
        show parity A (ix A a) = 0 from Int.cast_zero, zero_smul, add_zero, push_word]
      exact congrArg word hm

lemma red_q (f : A →+ B) (a : A) : redMap f (q A a) = q B (f a) := rfl

lemma red_ext {f g : (red A).V →+ B} (h : ∀ a, f (q A a) = g (q A a)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (doubles A) x
  exact h a

def up (A : Type) [AddCommGroup A] : C A →ₗ[F] C (ℤ × A) :=
  (ins (unitX A)).comp (push (ix A))

def upQ (A : Type) [AddCommGroup A] : C (red A).V →ₗ[F] C (red (ℤ × A)).V :=
  (ins (q _ (unitX A))).comp (push (redMap (ix A)))

lemma up_reduce (z : C A) :
    push (q _) (up A z) = upQ A (push (q A) z) := by
  simp only [up, upQ, LinearMap.comp_apply, push_ins, push_comp]
  rfl

lemma up_natural (f : A →+ A) (z : C (red A).V) :
    push (redMap (raiseMap f)) (upQ A z) = upQ A (push (redMap f) z) := by
  have h : (redMap (raiseMap f)).comp (redMap (ix A)) =
      (redMap (ix A)).comp (redMap f) := by
    apply red_ext
    intro a
    rfl
  have ht : raiseMap f (unitX A) = unitX A := Prod.ext rfl (map_zero f)
  simp only [upQ, LinearMap.comp_apply, push_ins, push_comp, h]
  rw [red_q, ht]


/-! 三个自同态在模 2 后满足的关系，以及在取商前检测障碍的上链。 -/

structure Obstruction (A : Type) [AddCommGroup A] (n : ℕ) where
  free : ∀ a : A, a + a = 0 → a = 0
  x : C A
  y : C (red A).V
  b : C (red A).V
  f : A →+ A
  g : A →+ A
  h : A →+ A
  test : C A →ₗ[F] F
  xc : x ∈ cycles A n
  yc : y ∈ cycles _ n
  bd : b ∈ degree _ (n+1)
  rel : push (q A) x - (push (redMap f) y + push (redMap g) y + push (redMap h) y) =
    d _ b
  detect : test x = 1
  closed : ∀ z ∈ degree A (n+1), test (d A z) = 0
  kill : ∀ z ∈ cycles A n, test (push f z) + test (push g z) + test (push h z) = 0

lemma ins_cycle (t : A) {z : C A} (hz : z ∈ cycles A n) :
    ins t z ∈ cycles A (n+1) :=
  ⟨deg_ins _ hz.1, show d A (ins t z) = 0 by
    rw [d_ins, show d A z = 0 from hz.2, map_zero]⟩

def Obstruction.step (o : Obstruction A n) : Obstruction (ℤ × A) (n+1) where
  free := by
    rintro ⟨a,b⟩ h
    have h₁ : a + a = 0 := congrArg Prod.fst h
    exact Prod.ext (show a = 0 by omega) (o.free b (congrArg Prod.snd h))
  x := up A o.x
  y := upQ A o.y
  b := upQ A o.b
  f := raiseMap o.f
  g := raiseMap o.g
  h := raiseMap o.h
  test := o.test.comp (down A)
  xc := ins_cycle _ (push_cycle _ o.xc)
  yc := ins_cycle _ (push_cycle _ o.yc)
  bd := deg_ins _ (deg_push _ o.bd)
  rel := by
    rw [up_reduce, up_natural, up_natural, up_natural, ← map_add, ← map_add,
      ← map_sub, o.rel]
    simp only [upQ, LinearMap.comp_apply, d_ins, push_d]
  detect := by
    change o.test (down A (ins _ (push _ o.x))) = 1
    rw [down_up, o.detect]
  closed := by
    intro z hz
    rw [LinearMap.comp_apply, down_d]
    exact o.closed _ (deg_push _ (cap_deg _ hz))
  kill := by
    intro z hz
    simp only [LinearMap.comp_apply, down_raise]
    exact o.kill _ (down_cycle hz)


/-! 整数平面上的两个坐标的 cup product 在混合循环上取值为 1。
限制到对角线后，它是第二个二进制位函数的上边界。 -/

abbrev L := ℤ × ℤ
def e₁ : L := (1,0)
def e₂ : L := (0,1)
def axis₁ : L →+ L := (AddMonoidHom.fst _ _).prod 0
def axis₂ : L →+ L := (0 : L →+ ℤ).prod (AddMonoidHom.fst _ _)
def diag : L →+ L := (AddMonoidHom.fst _ _).prod (AddMonoidHom.fst _ _)

lemma len1 {X : Type} {l : List X} (hl : l.length = 1) : ∃ a, l = [a] := by
  cases l with
  | nil => simp at hl
  | cons a l => simp at hl; exact ⟨a, by rw [hl]⟩

lemma len2 {X : Type} {l : List X} (hl : l.length = 2) : ∃ a b, l = [a,b] := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    obtain ⟨b,rfl⟩ := len1 (Nat.succ.inj hl)
    exact ⟨a,b,rfl⟩

lemma len3 {X : Type} {l : List X} (hl : l.length = 3) : ∃ a b c, l = [a,b,c] := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    obtain ⟨b,c,rfl⟩ := len2 (Nat.succ.inj hl)
    exact ⟨a,b,c,rfl⟩

lemma d2 (a b : A) : d A (word [a,b]) = word [a+b] + word [a] + word [b] := by
  simp [faces]

lemma d3 (a b c : A) :
    d A (word [a,b,c]) =
      word [b,c] + word [a+b,c] + word [a,b+c] + word [a,b] := by
  simp only [d_word, faces, map_zero, add_zero, map_add, pre_word]
  generalize word [a,c] = x
  calc
    _ = word [b,c] + word [a+b,c] + word [a,b+c] + word [a,b] + (x + x) := by abel
    _ = _ := by rw [twice, add_zero]

def cup : C L →ₗ[F] F := extend fun
  | [a,b] => (a.1 : F) * (b.2 : F)
  | _ => 0

def bit : C L →ₗ[F] F := extend fun
  | [a] => ((a.1 / 2 : ℤ) : F)
  | _ => 0

lemma carry (a b : ℤ) :
    (((a+b)/2 : ℤ) : F) + ((a/2 : ℤ) : F) + ((b/2 : ℤ) : F) = (a : F) * (b : F) := by
  have h : (a+b)/2 = a/2 + b/2 + a%2 * (b%2) := by
    have ha : a%2 = 0 ∨ a%2 = 1 := by omega
    rcases ha with ha | ha <;> rw [ha] <;> omega
  have hmod : ∀ z : ℤ, ((z%2 : ℤ) : F) = (z : F) := by
    intro z
    rw [Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      show (2 : F) = 0 by decide, zero_mul, sub_zero]
  rw [h, Int.cast_add, Int.cast_add, Int.cast_mul, hmod, hmod, add_assoc _ _ ((b / 2 : ℤ) : F),
    add_right_comm, twice, zero_add]

lemma cup_closed (z : C L) (hz : z ∈ degree L 3) : cup (d L z) = 0 := by
  refine byDeg (P := fun w => cup (d L w) = 0) hz ?_ ?_ ?_
  · simp
  · intro x y h k; rw [map_add, map_add, h, k, zero_add]
  · intro l hl
    obtain ⟨a,b,c,rfl⟩ := len3 hl
    rw [d3]
    simp only [cup, map_add, extend_word, Prod.fst_add, Prod.snd_add, Int.cast_add, add_mul, mul_add]
    generalize (a.1 : F) * (b.2 : F) = x, (a.1 : F) * (c.2 : F) = y, (b.1 : F) * (c.2 : F) = z'
    calc
      _ = (x+x) + (y+y) + (z'+z') := by abel
      _ = 0 := by simp only [twice]

lemma cup_lines (z : C L) (hz : z ∈ degree L 2) :
    cup (push axis₁ z) + cup (push axis₂ z) + cup (push diag z) = bit (d L z) := by
  refine byDeg (P := fun w =>
    cup (push axis₁ w) + cup (push axis₂ w) + cup (push diag w) = bit (d L w)) hz ?_ ?_ ?_
  · simp
  · intro x y h k
    simp only [map_add]
    rw [← h, ← k]
    abel
  · intro l hl
    obtain ⟨a,b,rfl⟩ := len2 hl
    rw [d2]
    simp [cup, bit, axis₁, axis₂, diag, carry]

def mixed (a b : A) : C A := word [a,b] + word [b,a]
def square (a : A) : C A := word [a,a] + word [0,0]

lemma mixed_cycle (a b : A) : mixed a b ∈ cycles A 2 := by
  refine ⟨Submodule.add_mem _ (degWord [a,b]) (degWord [b,a]), ?_⟩
  change d A (mixed a b) = 0
  rw [mixed, map_add, d2, d2, add_comm b a, add_right_comm (word [a+b]) (word [b]), twice]

lemma square_cycle (a : A) (ha : a+a = 0) : square a ∈ cycles A 2 := by
  refine ⟨Submodule.add_mem _ (degWord [a,a]) (degWord [0,0]), ?_⟩
  change d A (square a) = 0
  rw [square, map_add, d2, d2, ha, zero_add, add_assoc _ (word [a]) (word [a]), twice,
    add_zero, add_assoc (word [(0 : A)]) (word [0]) (word [0]), twice, add_zero, twice]

def polar (a b : A) : C A := word [a,b,a+b] + word [b,b,a] + word [0,0,a]

lemma neg_same {M : Type} [AddCommGroup M] [Module F M] (x : M) : -x = x :=
  neg_eq_of_add_eq_zero_left (twice x)

lemma polarization (a b : A) (hb : b+b = 0) :
    mixed a b - (square a + square b + square (a+b)) = d A (polar a b) := by
  have hb' : b + (a+b) = a := by rw [add_left_comm, hb, add_zero]
  rw [sub_eq_add_neg, neg_same, polar, map_add, map_add, d3, d3, d3, hb', hb, add_comm b a,
    zero_add, zero_add, mixed, square, square, square]
  generalize word [(0 : A),0] = z, word [0,a] = u, word [b,a+b] = v
  calc
    _ = word [a,b] + word [b,a] + word [a,a] + word [b,b] + word [a+b,a+b] + z + (z+z) := by abel
    _ = word [a,b] + word [b,a] + word [a,a] + word [b,b] + word [a+b,a+b] + z +
        ((u+u)+(u+u)+(v+v)) := by simp only [twice, add_zero]
    _ = _ := by abel

lemma push_square (f : A →+ B) (a : A) : push f (square a) = square (f a) := by
  simp [square]

def base : Obstruction L 2 where
  free := by
    rintro ⟨a,b⟩ h
    have ha : a+a = 0 := congrArg Prod.fst h
    have hb : b+b = 0 := congrArg Prod.snd h
    exact Prod.ext (show a = 0 by omega) (show b = 0 by omega)
  x := mixed e₁ e₂
  y := square (q L e₁)
  b := polar (q L e₁) (q L e₂)
  f := axis₁
  g := axis₂
  h := diag
  test := cup
  xc := mixed_cycle _ _
  yc := square_cycle _ ((red L).twice _)
  bd := Submodule.add_mem _ (Submodule.add_mem _ (degWord [_,_,_]) (degWord [_,_,_])) (degWord [_,_,_])
  rel := by
    rw [push_square, push_square, push_square, red_q, red_q, red_q]
    rw [show axis₁ e₁ = e₁ from rfl, show axis₂ e₁ = e₂ from rfl,
      show diag e₁ = e₁ + e₂ by decide, map_add]
    simp only [mixed, map_add, push_word, List.map_cons, List.map_nil]
    exact polarization _ _ ((red L).twice _)
  detect := by simp [mixed, cup, e₁, e₂]
  closed := cup_closed
  kill := by
    intro z hz
    rw [cup_lines z hz.1, show d L z = 0 from hz.2, map_zero]

/-! 当 A[2] = 0 时，模 2 商映射在向量空间对上有左逆。
这个左逆与 A 的所有自同态相容。 -/

abbrev Q (A : Type) [AddCommGroup A] := (red A).V

def flatten (A : Type) [AddCommGroup A] : Q (Q A) →+ Q A :=
  QuotientAddGroup.lift (doubles (Q A)) (.id _) (by
    rintro _ ⟨x, rfl⟩
    exact (red A).twice x)

def retractPair (P : PairFunctor) (A : Type) [AddCommGroup A] :
    (P.atGroup (Q A)).V →+ (P.atGroup A).V :=
  @PairFunctor.map P (red (Q A)) (tor (Q A)) (red A) (tor A) (flatten A) 0

lemma retract_left (P : PairFunctor) (free : ∀ a : A, a+a = 0 → a = 0)
    (x : (P.atGroup A).V) : retractPair P A (P.onHom (q A) x) = x := by
  have h₁ : (flatten A).comp (redMap (q A)) = AddMonoidHom.id _ := by
    apply red_ext
    intro a
    rfl
  have h₂ : (0 : (tor (Q A)).V →+ (tor A).V).comp (torMap (q A)) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext
    intro a
    exact Subtype.ext (free a.val a.property).symm
  change ((retractPair P A).comp (P.onHom (q A))) x = x
  unfold retractPair PairFunctor.onHom
  rw [← P.comp, h₁, h₂, P.ident]
  rfl

lemma retract_natural (P : PairFunctor) (f : A →+ A) (x : (P.atGroup (Q A)).V) :
    retractPair P A (P.onHom (redMap f) x) = P.onHom f (retractPair P A x) := by
  have h₁ : (flatten A).comp (redMap (redMap f)) = (redMap f).comp (flatten A) := by
    apply red_ext
    intro a
    rfl
  have h₂ : (0 : (tor (Q A)).V →+ (tor A).V).comp (torMap (redMap f)) =
      (torMap f).comp (0 : (tor (Q A)).V →+ (tor A).V) := by
    apply AddMonoidHom.ext
    intro a
    exact (map_zero (torMap f)).symm
  change ((retractPair P A).comp (P.onHom (redMap f))) x =
    ((P.onHom f).comp (retractPair P A)) x
  unfold retractPair PairFunctor.onHom
  rw [← P.comp, ← P.comp, h₁, h₂]

def move (f : A →+ B) (z : cycles A n) : cycles B n := ⟨push f z.val, push_cycle f z.property⟩

abbrev cls (z : cycles A n) : H A n := (boundaries A n).mkQ z

lemma Obstruction.blocks (o : Obstruction A n) : ¬ Factors n := by
  rintro ⟨P, e, nat⟩
  have natural : ∀ {U V : Type} [AddCommGroup U] [AddCommGroup V]
      (f : U →+ V) (z : cycles U n), e V (cls (move f z)) = P.onHom f (e U (cls z)) := by
    intro U V _ _ f z
    obtain ⟨w, hw, he⟩ := nat U V f z
    rw [show move f z = w from Subtype.ext hw.symm]
    exact he
  let x : cycles A n := ⟨o.x, o.xc⟩
  let y : cycles (Q A) n := ⟨o.y, o.yc⟩
  obtain ⟨z,hz⟩ := (boundaries A n).mkQ_surjective
    ((e A).symm (retractPair P A (e (Q A) (cls y))))
  have ez : e A (cls z) = retractPair P A (e (Q A) (cls y)) := by
    rw [cls, hz, AddEquiv.apply_symm_apply]
  have rel : cls (move (q A) x) =
      cls (move (redMap o.f) y + move (redMap o.g) y + move (redMap o.h) y) := by
    apply (Submodule.Quotient.eq (boundaries (Q A) n)).mpr
    exact ⟨o.b, o.bd, o.rel.symm⟩
  have lifted : cls x = cls (move o.f z + move o.g z + move o.h z) := by
    apply (e A).injective
    have hr := congrArg (fun c => retractPair P A (e (Q A) c)) rel
    simp only [cls, map_add] at hr ⊢
    unfold cls at natural ez
    simp only [natural, retract_left P o.free, ez] at hr ⊢
    rw [retract_natural P o.f, retract_natural P o.g, retract_natural P o.h] at hr
    exact hr
  have hb := (Submodule.Quotient.eq (boundaries A n)).mp lifted
  obtain ⟨w, hw, hw'⟩ := hb
  change d A w = o.x - (push o.f z.val + push o.g z.val + push o.h z.val) at hw'
  have hh := o.closed w hw
  rw [hw', map_sub, map_add, map_add, o.detect, o.kill z.val z.property, sub_zero] at hh
  exact one_ne_zero hh

lemma impossible (n : ℕ) : ¬ Factors (n+2) := by
  have existence : ∀ k : ℕ, ∃ (U : Type) (_ : AddCommGroup U), Nonempty (Obstruction U (k+2)) := by
    intro k
    induction k with
    | zero => exact ⟨L, inferInstance, ⟨base⟩⟩
    | succ k ih =>
      obtain ⟨U, inst, ⟨o⟩⟩ := ih
      exact ⟨ℤ × U, inferInstance, ⟨o.step⟩⟩
  obtain ⟨U, inst, ⟨o⟩⟩ := existence n
  exact o.blocks


/-! 低次情形。把显式链映射降到商上，在生成元上验证逆映射和自然性。 -/

lemma classify {M : Type} [AddCommGroup M] [Module F M]
    (read : C A →ₗ[F] M) (back : M →+ H A n)
    (closed : ∀ z ∈ degree A (n+1), read (d A z) = 0)
    (onto : ∀ m, ∃ z : cycles A n, read z.val = m)
    (inv : ∀ l : List A, l.length = n →
      ∃ z : cycles A n, z.val = word l ∧ back (read z.val) = cls z) :
    ∃ e : H A n ≃+ M, ∀ z : cycles A n, e (cls z) = read z.val := by
  let r := read.comp (cycles A n).subtype
  have ker : boundaries A n ≤ LinearMap.ker r := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hz
    change d A w = z.val at he
    change read z.val = 0
    rw [← he, closed w hw]
  let R : H A n →ₗ[F] M := (boundaries A n).liftQ r ker
  have eval : ∀ z : cycles A n, R (cls z) = read z.val := fun z => rfl
  have left : Function.LeftInverse back R := by
    intro c
    obtain ⟨z, rfl⟩ := (boundaries A n).mkQ_surjective c
    have all : ∃ y : cycles A n, y.val = z.val ∧ back (read y.val) = cls y := by
      refine byDeg (P := fun w => ∃ y : cycles A n, y.val = w ∧ back (read y.val) = cls y)
        z.property.1 ?_ ?_ inv
      · exact ⟨0, rfl, by simp [cls]⟩
      · rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
        refine ⟨x+y, rfl, ?_⟩
        rw [Submodule.coe_add, map_add, map_add, hx, hy]
        exact (map_add (boundaries A n).mkQ _ _).symm
    obtain ⟨y, hy, hb⟩ := all
    have : y = z := Subtype.ext hy
    subst y
    exact hb
  have right : Function.Surjective R := by
    intro m
    obtain ⟨z, hz⟩ := onto m
    exact ⟨cls z, (eval z).trans hz⟩
  exact ⟨AddEquiv.ofBijective R ⟨left.injective, right⟩, eval⟩

def constant : PairFunctor where
  obj _ _ := ⟨F, inferInstance, twice⟩
  map _ _ := AddMonoidHom.id F
  ident _ _ := rfl
  comp _ _ _ _ := rfl

def aug (A : Type) : C A →ₗ[F] F := extend fun _ => 1

def emptyCycle (A : Type) [AddCommGroup A] : cycles A 0 :=
  ⟨word [], degWord [], show d A (word []) = 0 by simp [faces]⟩

lemma zero_iso (A : Type) [AddCommGroup A] :
    ∃ e : H A 0 ≃+ F, ∀ z : cycles A 0, e (cls z) = aug A z.val := by
  let back : F →+ H A 0 := AddMonoidHom.mk' (fun a => a • cls (emptyCycle A))
    (fun a b => add_smul a b _)
  refine classify (aug A) back ?_ ?_ ?_
  · intro z hz
    refine byDeg (P := fun w => aug A (d A w) = 0) hz ?_ ?_ ?_
    · simp
    · intro x y h k; rw [map_add, map_add, h, k, zero_add]
    · intro l hl
      obtain ⟨a,rfl⟩ := len1 hl
      simp [faces]
  · intro m
    refine ⟨m • emptyCycle A, ?_⟩
    change aug A (m • word []) = m
    rw [map_smul, aug, extend_word, smul_eq_mul, mul_one]
  · intro l hl
    have : l = [] := List.length_eq_zero_iff.mp hl
    subst l
    refine ⟨emptyCycle A, rfl, ?_⟩
    change aug A (word []) • cls (emptyCycle A) = _
    rw [aug, extend_word, one_smul]

lemma zero_factors : Factors 0 := by
  choose e he using zero_iso
  refine ⟨constant, e, ?_⟩
  intro A B _ _ f z
  refine ⟨move f z, rfl, ?_⟩
  change e B (cls (move f z)) = e A (cls z)
  rw [he, he]
  change aug B (push f z.val) = aug A z.val
  generalize z.val = w
  induction w using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l => simp [aug]

def projection : PairFunctor where
  obj U _ := U
  map f _ := f
  ident _ _ := rfl
  comp _ _ _ _ := rfl

def singleCycle (a : A) : cycles A 1 :=
  ⟨word [a], degWord [a], show d A (word [a]) = 0 by simp [faces]⟩

lemma single_add (a b : A) :
    cls (singleCycle (a+b)) = cls (singleCycle a) + cls (singleCycle b) := by
  have h : d A (word [a,b]) = word [a+b] - (word [a] + word [b]) := by
    rw [d2, sub_eq_add_neg, neg_same, add_assoc]
  unfold cls
  rw [← map_add]
  apply (Submodule.Quotient.eq (boundaries A 1)).mpr
  exact ⟨word [a,b], degWord [a,b], h⟩

def singleClass (A : Type) [AddCommGroup A] : A →+ H A 1 :=
  AddMonoidHom.mk' (fun a => cls (singleCycle a)) single_add

def fromRed (A : Type) [AddCommGroup A] : Q A →+ H A 1 :=
  QuotientAddGroup.lift (doubles A) (singleClass A) (by
    rintro _ ⟨a,rfl⟩
    exact (map_add (singleClass A) a a).trans (twice _))

local instance modQ (A : Type) [AddCommGroup A] : Module F (Q A) :=
  AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact (red A).twice x)

def readOne (A : Type) [AddCommGroup A] : C A →ₗ[F] Q A := extend fun
  | [a] => q A a
  | _ => 0

lemma one_iso (A : Type) [AddCommGroup A] :
    ∃ e : H A 1 ≃+ Q A, ∀ z : cycles A 1, e (cls z) = readOne A z.val := by
  refine classify (readOne A) (fromRed A) ?_ ?_ ?_
  · intro z hz
    refine byDeg (P := fun w => readOne A (d A w) = 0) hz ?_ ?_ ?_
    · simp
    · intro x y h k; rw [map_add, map_add, h, k, zero_add]
    · intro l hl
      obtain ⟨a,b,rfl⟩ := len2 hl
      rw [d2, map_add, map_add, readOne, extend_word, extend_word, extend_word]
      change q A (a+b) + q A a + q A b = 0
      rw [map_add, add_assoc, (red A).twice]
  · intro m
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (doubles A) m
    exact ⟨singleCycle a, extend_word _ _⟩
  · intro l hl
    obtain ⟨a,rfl⟩ := len1 hl
    refine ⟨singleCycle a, rfl, ?_⟩
    change fromRed A (readOne A (word [a])) = _
    rw [readOne, extend_word]
    rfl

lemma one_factors : Factors 1 := by
  choose e he using one_iso
  refine ⟨projection, e, ?_⟩
  intro A B _ _ f z
  refine ⟨move f z, rfl, ?_⟩
  change e B (cls (move f z)) = redMap f (e A (cls z))
  rw [he, he]
  change readOne B (push f z.val) = redMap f (readOne A z.val)
  refine byDeg (P := fun w => readOne B (push f w) = redMap f (readOne A w))
    z.property.1 ?_ ?_ ?_
  · simp
  · intro x y h k; simp only [map_add, h, k]
  · intro l hl
    obtain ⟨a,rfl⟩ := len1 hl
    rw [push_word, readOne, readOne, extend_word, extend_word]
    rfl

/-! 验证 bar 复形和同调函子。joinHead 的复合公式来自增广理想乘法的结合律。 -/

lemma join_comp (a b : A) (z : C A) :
    joinHead a (joinHead b z) = joinHead (a+b) z + joinHead a z + joinHead b z := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]; abel
  | gen l =>
    cases l with
    | nil => simp [joinHead]
    | cons c l =>
      simp only [joinHead, extend_word, map_add, add_assoc a b c]
      generalize word (a :: l) = u, word (c :: l) = v
      have cancel (x y : C A) (h : x + (v + v) = y + (u + u)) : x = y := by
        rwa [twice, twice, add_zero, add_zero] at h
      apply cancel
      abel

lemma d_join (a : A) (z : C A) : d A (joinHead a z) = joinHead a (d A z) := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l =>
    cases l with
    | nil => simp [faces, joinHead]
    | cons b l =>
      rw [← pre_word b, join_pre]
      simp only [map_add, d_pre, join_comp, join_pre]
      abel

lemma d_squared (z : C A) : d A (d A z) = 0 := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k, add_zero]
  | gen l =>
    induction l with
    | nil => simp [faces]
    | cons a l ih =>
      rw [← pre_word, d_pre, map_add, d_join, d_pre, ih, map_zero, add_zero, twice]

lemma faces_degree (l : List A) : faces l ∈ degree A (l.length - 1) := by
  induction l with
  | nil => simp [faces]
  | cons a l ih =>
    cases l with
    | nil => simp [faces]
    | cons b l =>
      rw [faces]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (degWord ((a+b) :: l)) (degWord (a :: l))) (degWord (b :: l))) (deg_pre a ih)

lemma boundary_cycle (n : ℕ) (A : Type) [AddCommGroup A] :
    (degree A (n+1)).map (d A) ≤ cycles A n := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨?_, d_squared z⟩
  refine byDeg (P := fun w => d A w ∈ degree A n) hz ?_ ?_ ?_
  · simp
  · intro x y h k; rw [map_add]; exact Submodule.add_mem _ h k
  · intro l hl
    rw [d_word]
    simpa [hl] using faces_degree l

def moveLinear (n : ℕ) (f : A →+ B) : cycles A n →ₗ[F] cycles B n :=
  ((push f).comp (cycles A n).subtype).codRestrict (cycles B n)
    (fun z => push_cycle f z.property)

def induced (n : ℕ) (f : A →+ B) : H A n →ₗ[F] H B n :=
  (boundaries A n).liftQ ((boundaries B n).mkQ.comp (moveLinear n f)) (by
    intro x hx
    obtain ⟨z, hz, he⟩ := hx
    change d A z = x.val at he
    apply (Submodule.Quotient.mk_eq_zero (boundaries B n)).mpr
    refine ⟨push f z, deg_push f hz, ?_⟩
    change d B (push f z) = push f x.val
    rw [← push_d, he])

lemma induced_cls (f : A →+ B) (z : cycles A n) :
    induced n f (cls z) = cls (move f z) := rfl

lemma push_id (z : C A) : push (.id A) z = z := by
  induction z using byWords with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | gen l => rw [push_word]; exact congrArg word (List.map_id l)

def action (n : ℕ) : BarAction n where
  map f := induced n f
  onClass f z := ⟨move f z, rfl, rfl⟩
  ident := by
    intro U _ x
    obtain ⟨z,rfl⟩ := (boundaries U n).mkQ_surjective x
    change induced n (.id U) (cls z) = cls z
    rw [induced_cls]
    exact congrArg cls (Subtype.ext (push_id z.val))
  comp := by
    intro U V W _ _ _ g f x
    obtain ⟨z,rfl⟩ := (boundaries U n).mkQ_surjective x
    change induced n (g.comp f) (cls z) = induced n g (induced n f (cls z))
    rw [induced_cls, induced_cls, induced_cls]
    exact congrArg cls (Subtype.ext (push_comp g f z.val).symm)

end
end Plane

theorem OMA.solution : type_of% @OMA.S_mo_259816_c2.main := by
  intro n
  refine ⟨Plane.boundary_cycle n, ⟨Plane.action n⟩, ?_⟩
  match n with
  | 0 => exact iff_of_true Plane.zero_factors (by decide)
  | 1 => exact iff_of_true Plane.one_factors (by decide)
  | k+2 => exact iff_of_false (Plane.impossible k) (by omega)

