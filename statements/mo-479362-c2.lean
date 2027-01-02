-- corrects: mo-479362
import Mathlib

/-!
# Toda 括号的 Jacobi 恒等式

采用约化悬挂的伴随表示。X → ΩY 是 ΣX → Y 的代表，具体地在 [x,t]
处取值为该环路在 t 处的值。端点条件与保基点条件正好使它在商上有定义。
在此表示下，预合成 Σf 就是预合成 f。所有同伦都要求对空间变量与时间
联合连续，且固定基点。两次应用这个表示得到 Σ²X → Y。

用两条零伦的分离元表示 Toda 括号。外层括号取相容代表，结论是三个
括号的和包含零。外层的可定义条件按 J. Yang, arXiv:2311.12388,
Theorem 1 (n = 0) 分别给出，两次选取的中间括号代表可以不同。
-/

namespace OMA.S_mo_479362_c2
noncomputable section
open scoped unitInterval

structure Sp where
  carrier : Type
  [top : TopologicalSpace carrier]
  pt : carrier

instance (X : Sp) : TopologicalSpace X.carrier := X.top
instance : CoeSort Sp Type := ⟨Sp.carrier⟩

abbrev loops (Y : Sp) : Sp := ⟨Path Y.pt Y.pt, Path.refl Y.pt⟩

structure Map (X Y : Sp) where
  fn : X → Y
  cont : Continuous fn
  pt : fn X.pt = Y.pt

variable {W X Y Z : Sp}

instance : CoeFun (Map X Y) (fun _ => X → Y) := ⟨Map.fn⟩
instance : Zero (Map X Y) := ⟨⟨fun _ => Y.pt, continuous_const, rfl⟩⟩

def comp (g : Map Y Z) (f : Map X Y) : Map X Z :=
  ⟨fun x => g (f x), g.cont.comp f.cont, by rw [f.pt, g.pt]⟩

/-- 保基点同伦，使用逐点路径，并要求联合连续。 -/
structure Track (f g : Map X Y) where
  p : ∀ x, Path (f x) (g x)
  cont : Continuous (fun z : X × I => p z.1 z.2)
  pt : ∀ t, p X.pt t = Y.pt

variable {f g h : Map X Y}

def rev (P : Track f g) : Track g f where
  p x := (P.p x).symm
  cont := Path.symm_continuous_family P.p P.cont
  pt _ := P.pt _

def cat (P : Track f g) (Q : Track g h) : Track f h where
  p x := (P.p x).trans (Q.p x)
  cont := Path.trans_continuous_family P.p P.cont Q.p Q.cont
  pt t := by rw [Path.trans_apply]; split <;> simp only [P.pt, Q.pt]

def idle (f : Map X Y) : Track f f where
  p x := Path.refl (f x)
  cont := f.cont.comp continuous_fst
  pt _ := f.pt

/-- 对固定端点、固定基点的同伦取商。 -/
def deform (P Q : Track f g) : Prop :=
  ∃ H : I → Track f g, H 0 = P ∧ H 1 = Q ∧
    Continuous (fun z : (I × X) × I => (H z.1.1).p z.1.2 z.2)

def cls (P : Track f g) : Quot (@deform X Y f g) := Quot.mk _ P

abbrev Null (f : Map X Y) := Track f 0

def pre (P : Track f g) (a : Map W X) : Track (comp f a) (comp g a) where
  p w := P.p (a w)
  cont := P.cont.comp ((a.cont.comp continuous_fst).prodMk continuous_snd)
  pt t := by change P.p (a W.pt) t = Y.pt; rw [a.pt, P.pt]

def post (a : Map Y Z) (P : Null f) : Null (comp a f) where
  p x := ((P.p x).map a.cont).cast rfl a.pt.symm
  cont := a.cont.comp P.cont
  pt t := by change a (P.p X.pt t) = _; rw [P.pt, a.pt]

/-- 分离元从常值映射沿第一条零伦逆行，再沿第二条正行。 -/
def sep (P Q : Null f) : Map X (loops Y) where
  fn x := (cat (rev P) Q).p x
  cont := Path.continuous_uncurry_iff.mp (cat (rev P) Q).cont
  pt := Path.ext (funext (cat (rev P) Q).pt)

def bracket (a : Map Y Z) (b : Map X Y) (c : Map W X)
    (A : Null (comp a b)) (B : Null (comp b c)) : Map W (loops Z) :=
  sep (pre A c) (post a B)

def onLoops (a : Map Y Z) : Map (loops Y) (loops Z) where
  fn p := ((p : Path Y.pt Y.pt).map a.cont).cast a.pt.symm a.pt.symm
  cont := Path.continuous_uncurry_iff.mp
    (a.cont.comp (Path.continuous_uncurry_iff.mpr (continuous_id (X := Path Y.pt Y.pt))))
  pt := Path.ext (funext fun _ => a.pt)

/-- 在 ΣX 上沿零伦作后合成。 -/
def act (P : Null f) (n : Map W (loops X)) : Null (comp (onLoops f) n) where
  p w := {
    toFun := fun s => (⟨⟨fun t => P.p (n w t) s,
      P.cont.comp ((show Continuous (n w : I → X) from (n w : Path X.pt X.pt).continuous).prodMk
        continuous_const)⟩,
      by change P.p (n w 0) s = _; rw [(n w : Path X.pt X.pt).source, P.pt],
      by change P.p (n w 1) s = _; rw [(n w : Path X.pt X.pt).target, P.pt]⟩ :
          Path Y.pt Y.pt)
    continuous_toFun := Path.continuous_uncurry_iff.mp
      (P.cont.comp (((n w : Path X.pt X.pt).continuous.comp continuous_snd).prodMk continuous_fst))
    source' := Path.ext (funext fun t => (P.p (n w t)).source)
    target' := Path.ext (funext fun t => (P.p (n w t)).target) }
  cont := Path.continuous_uncurry_iff.mp
    (P.cont.comp (((Path.continuous_uncurry_iff.mpr n.cont).comp
      ((continuous_fst.fst).prodMk continuous_snd)).prodMk continuous_fst.snd))
  pt s := by
    apply Path.ext
    funext t
    change P.p (n W.pt t) s = Y.pt
    rw [n.pt]
    exact P.pt s

/-- 四个相邻复合的零伦和两个独立的外层消失条件。三个外括号依次是
[L, Σδ, Σε]、[α, M, Σε]、[α, β, N]，以双环路的外圈拼接求和。 -/
theorem main :
    ∀ (X₁ X₂ X₃ X₄ X₅ X₆ : Sp)
      (a : Map X₅ X₆) (b : Map X₄ X₅) (c : Map X₃ X₄)
      (d : Map X₂ X₃) (e : Map X₁ X₂)
      (A : Null (comp a b)) (D : Null (comp d e)),
    (∃ (B : Null (comp b c)) (C : Null (comp c d)),
      Nonempty (Null (comp (onLoops a) (bracket b c d B C)))) →
    (∃ (B : Null (comp b c)) (C : Null (comp c d)),
      Nonempty (Null (comp (bracket b c d B C) e))) →
    ∃ (B : Null (comp b c)) (C : Null (comp c d)),
    let L := bracket a b c A B
    let M := bracket b c d B C
    let N := bracket c d e C D
    ∃ (U : Null (comp L d)) (P : Null (comp (onLoops a) M))
      (Q : Null (comp M e)) (V : Null (comp (onLoops b) N)),
    let t₁ := cat (rev (pre U e)) (post L D)
    let t₂ := cat (rev (pre P e)) (post (onLoops a) Q)
    let t₃ := cat (rev (act A N)) (post (onLoops a) V)
    cls (cat (cat t₁ t₂) t₃) = cls (idle 0) := by sorry

end
end OMA.S_mo_479362_c2
