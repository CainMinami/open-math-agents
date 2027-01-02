import OMAStatements.S_oeis_a165105_c2

namespace OMA.S_oeis_a165105_c2

/-- 每个正差 t 通常产生 t 和 7-t 两位。最右列无借入，最后一个正差列
要向右借出，故把 7-hi 换为 8-hi，把 lo 换为 lo-1。零差列均为 7。 -/
def correction (hi lo i : ℕ) : ℤ :=
  (if i = 8 - hi then 1 else 0) - (if i = 7 - hi then 1 else 0) +
  (if i = lo - 1 then 1 else 0) - (if i = lo then 1 else 0)

/-- 重数形式的不动点条件，与逐列减法的等价性见 paired_iff。 -/
def Gaps.fixed (x : Gaps) : Prop :=
  x = ⟨1,0,0,0,0,0,0,0⟩ ∨
  0 < x.pairs ∧
  let u := correction x.hi x.lo
  matchesGaps x
    (x.g + u 0) ((x.a : ℤ) + x.f + u 1)
    ((x.b : ℤ) + x.e + u 2) ((x.c : ℤ) + x.d + u 3)
    ((x.c : ℤ) + x.d + u 4) ((x.b : ℤ) + x.e + u 5)
    ((x.a : ℤ) + x.f + u 6) ((x.g : ℤ) + x.z + u 7)

end OMA.S_oeis_a165105_c2

namespace Octal
open OMA.S_oeis_a165105_c2

/- 参数依次对应零、25₈、三元族、六的倍数族、两类无零数位族、
对称及近对称族。每个自由坐标从 0 开始。 -/
abbrev Params :=
  Unit ⊕ Unit ⊕ (ℕ × Unit) ⊕ (ℕ × Unit) ⊕ (ℕ × ℕ × Unit) ⊕
    (ℕ × ℕ × Unit) ⊕ (ℕ × ℕ × ℕ × Unit)

def pack : Params → Gaps
  | .inl _ => ⟨1,0,0,0,0,0,0,0⟩
  | .inr (.inl _) => ⟨0,0,0,1,0,0,0,0⟩
  | .inr (.inr (.inl (i,_))) => ⟨i+1,0,0,0,i+1,0,0,0⟩
  | .inr (.inr (.inr (.inl (i,_)))) => ⟨0,i+1,0,i,1,i,1,0⟩
  | .inr (.inr (.inr (.inr (.inl (i,j,_))))) =>
    ⟨i+j+1,0,i+j+1,i,j+1,i,j+1,0⟩
  | .inr (.inr (.inr (.inr (.inr (.inl (i,j,_)))))) =>
    ⟨i+j+2,0,j+1,i+1,j+1,0,i+j+2,0⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (k,i,j,_)))))) =>
    ⟨j,i+1,j,i+1,j,i+1,j,k+1⟩

def weight : Params → ℤ :=
  Sum.elim (mono 1) (Sum.elim (mono 2) (Sum.elim (geom 3 (mono 3))
    (Sum.elim (geom 6 (mono 6)) (Sum.elim (geom 7 (geom 7 (mono 7)))
      (Sum.elim (geom 5 (geom 7 (mono 12))) (geom 2 (geom 6 (geom 7 (mono 8)))))))))

def covered (x : Gaps) : Prop := ∃ p, pack p = x

/- 按最大、最小正差分类。每一分支只提取足以确定参数或导出矛盾的
分界不等式。反向验证时再检查全部分界。
case71 给出 (z,a,z,a,z,a,z,g)，case61 给出 (0,c+1,0,c,1,c,1,0)。
case62 分成两族，交集 c=0 的部分统一分配给第一族。
其余可行分支只有 case44 和 case33，分别对应三元族和 25₈。 -/
set_option maxHeartbeats 2500000 in
theorem case71 (z a b c d e f g : ℕ) (hp : 0 < a) (hq : 0 < g)
    (hx : (Gaps.mk z a b c d e f g).fixed) : covered ⟨z,a,b,c,d,e,f,g⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t4 := h.2.1.2.2.1
  have t6 := h.2.1.2.2.2.1
  have t9 := h.2.2.1.2.2.1
  have t13 := h.2.2.1.2.2.2.2.2.1
  have t17 := h.2.2.2.1.2.2.2.2.1
  have t21 := h.2.2.2.1.2.2.2.2.2.1
  have t26 := h.2.2.2.2.1.2.2.2.2.1
  have t32 := h.2.2.2.2.1.2.2.2.2.2.2.2.1
  have t38 := h.2.2.2.2.2.1.2.2.2.2.2.2.1
  have t44 := h.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t4 t6 t9 t13 t17 t21 t26 t32 t38 t44
  refine ⟨(.inr (.inr (.inr (.inr (.inr (.inr (g-1, a-1, z, ()))))))), ?_⟩
  simp [pack]
  omega

theorem case72 (z b c d e f g : ℕ) (hp : 0 < b) (hq : 0 < g)
    (hx : (Gaps.mk z 0 b c d e f g).fixed) : covered ⟨z,0,b,c,d,e,f,g⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t2 := h.1.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t2
  exfalso
  omega

theorem case73 (z c d e f g : ℕ) (hp : 0 < c) (hq : 0 < g)
    (hx : (Gaps.mk z 0 0 c d e f g).fixed) : covered ⟨z,0,0,c,d,e,f,g⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t2 := h.1.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t2
  exfalso
  omega

theorem case74 (z d e f g : ℕ) (hp : 0 < d) (hq : 0 < g)
    (hx : (Gaps.mk z 0 0 0 d e f g).fixed) : covered ⟨z,0,0,0,d,e,f,g⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t2 := h.1.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t2
  exfalso
  omega

theorem case75 (z e f g : ℕ) (hp : 0 < e) (hq : 0 < g)
    (hx : (Gaps.mk z 0 0 0 0 e f g).fixed) : covered ⟨z,0,0,0,0,e,f,g⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t2 := h.1.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t2
  exfalso
  omega

theorem case76 (z f g : ℕ) (hp : 0 < f) (hq : 0 < g)
    (hx : (Gaps.mk z 0 0 0 0 0 f g).fixed) : covered ⟨z,0,0,0,0,0,f,g⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t2 := h.1.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t2
  exfalso
  omega

theorem case77 (z g : ℕ) (hp : 0 < g)
    (hx : (Gaps.mk z 0 0 0 0 0 0 g).fixed) : covered ⟨z,0,0,0,0,0,0,g⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t2 := h.1.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp] at t2
  exfalso
  omega

set_option maxHeartbeats 2500000 in
theorem case61 (z a b c d e f : ℕ) (hp : 0 < a) (hq : 0 < f)
    (hx : (Gaps.mk z a b c d e f 0).fixed) : covered ⟨z,a,b,c,d,e,f,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t0 := h.1.1
  have t6 := h.2.1.2.2.2.1
  have t9 := h.2.2.1.2.2.1
  have t13 := h.2.2.1.2.2.2.2.2.1
  have t17 := h.2.2.2.1.2.2.2.2.1
  have t21 := h.2.2.2.1.2.2.2.2.2.1
  have t26 := h.2.2.2.2.1.2.2.2.2.1
  have t27 := h.2.2.2.2.1.2.2.2.2.2.2.1
  have t44 := h.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t0 t6 t9 t13 t17 t21 t26 t27 t44
  refine ⟨(.inr (.inr (.inr (.inl (c, ()))))), ?_⟩
  simp [pack]
  omega

set_option maxHeartbeats 2500000 in
theorem case62 (z b c d e f : ℕ) (hp : 0 < b) (hq : 0 < f)
    (hx : (Gaps.mk z 0 b c d e f 0).fixed) : covered ⟨z,0,b,c,d,e,f,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t6 := h.2.1.2.2.2.1
  have t10 := h.2.2.1.2.2.2.2.1
  have t13 := h.2.2.1.2.2.2.2.2.1
  have t17 := h.2.2.2.1.2.2.2.2.1
  have t21 := h.2.2.2.1.2.2.2.2.2.1
  have t22 := h.2.2.2.1.2.2.2.2.2.2.2.1
  have t26 := h.2.2.2.2.1.2.2.2.2.1
  have t32 := h.2.2.2.2.1.2.2.2.2.2.2.2.1
  have t44 := h.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have t52 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t6 t10 t13 t17 t21 t22 t26 t32 t44 t52
  have he : (e = c ∧ f = d ∧ b = z ∧ z = c + d) ∨
      (e = 0 ∧ f = z ∧ b = d ∧ z = c + d ∧ 0 < c) := by omega
  rcases he with he | he
  · refine ⟨(.inr (.inr (.inr (.inr (.inl (c, d-1, ())))))), ?_⟩
    simp [pack]
    omega
  · refine ⟨(.inr (.inr (.inr (.inr (.inr (.inl (c-1, d-1, ()))))))), ?_⟩
    simp [pack]
    omega

theorem case63 (z c d e f : ℕ) (hp : 0 < c) (hq : 0 < f)
    (hx : (Gaps.mk z 0 0 c d e f 0).fixed) : covered ⟨z,0,0,c,d,e,f,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t7 := h.2.1.2.2.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t7
  exfalso
  omega

theorem case64 (z d e f : ℕ) (hp : 0 < d) (hq : 0 < f)
    (hx : (Gaps.mk z 0 0 0 d e f 0).fixed) : covered ⟨z,0,0,0,d,e,f,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t7 := h.2.1.2.2.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t7
  exfalso
  omega

theorem case65 (z e f : ℕ) (hp : 0 < e) (hq : 0 < f)
    (hx : (Gaps.mk z 0 0 0 0 e f 0).fixed) : covered ⟨z,0,0,0,0,e,f,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t7 := h.2.1.2.2.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t7
  exfalso
  omega

theorem case66 (z f : ℕ) (hp : 0 < f)
    (hx : (Gaps.mk z 0 0 0 0 0 f 0).fixed) : covered ⟨z,0,0,0,0,0,f,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t7 := h.2.1.2.2.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp] at t7
  exfalso
  omega

theorem case51 (z a b c d e : ℕ) (hp : 0 < a) (hq : 0 < e)
    (hx : (Gaps.mk z a b c d e 0 0).fixed) : covered ⟨z,a,b,c,d,e,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t3 := h.2.1.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t3
  exfalso
  omega

theorem case52 (z b c d e : ℕ) (hp : 0 < b) (hq : 0 < e)
    (hx : (Gaps.mk z 0 b c d e 0 0).fixed) : covered ⟨z,0,b,c,d,e,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t4 := h.2.1.2.2.1
  have t12 := h.2.2.1.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t4 t12
  exfalso
  omega

theorem case53 (z c d e : ℕ) (hp : 0 < c) (hq : 0 < e)
    (hx : (Gaps.mk z 0 0 c d e 0 0).fixed) : covered ⟨z,0,0,c,d,e,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t18 := h.2.2.2.1.2.2.2.2.2.2.1
  have t32 := h.2.2.2.2.1.2.2.2.2.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t18 t32
  exfalso
  omega

theorem case54 (z d e : ℕ) (hp : 0 < d) (hq : 0 < e)
    (hx : (Gaps.mk z 0 0 0 d e 0 0).fixed) : covered ⟨z,0,0,0,d,e,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t14 := h.2.2.1.2.2.2.2.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp, hq] at t14
  exfalso
  omega

theorem case55 (z e : ℕ) (hp : 0 < e)
    (hx : (Gaps.mk z 0 0 0 0 e 0 0).fixed) : covered ⟨z,0,0,0,0,e,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t14 := h.2.2.1.2.2.2.2.2.2
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, cuts, hp] at t14
  exfalso
  omega

theorem case41 (z a b c d : ℕ) (hp : 0 < a) (hq : 0 < d)
    (hx : (Gaps.mk z a b c d 0 0 0).fixed) : covered ⟨z,a,b,c,d,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t3 := h.2.1.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t3
  exfalso
  omega

theorem case42 (z b c d : ℕ) (hp : 0 < b) (hq : 0 < d)
    (hx : (Gaps.mk z 0 b c d 0 0 0).fixed) : covered ⟨z,0,b,c,d,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t4 := h.2.1.2.2.1
  have t44 := h.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t4 t44
  exfalso
  omega

theorem case43 (z c d : ℕ) (hp : 0 < c) (hq : 0 < d)
    (hx : (Gaps.mk z 0 0 c d 0 0 0).fixed) : covered ⟨z,0,0,c,d,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t10 := h.2.2.1.2.2.2.2.1
  have t20 := h.2.2.2.1.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t10 t20
  exfalso
  omega

theorem case44 (z d : ℕ) (hp : 0 < d)
    (hx : (Gaps.mk z 0 0 0 d 0 0 0).fixed) : covered ⟨z,0,0,0,d,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t20 := h.2.2.2.1.2.2.2.1
  have t28 := h.2.2.2.2.1.2.2.2.2.2.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp] at t20 t28
  refine ⟨(.inr (.inr (.inl (d-1, ())))), ?_⟩
  simp [pack]
  omega

theorem case31 (z a b c : ℕ) (hp : 0 < a) (hq : 0 < c)
    (hx : (Gaps.mk z a b c 0 0 0 0).fixed) : covered ⟨z,a,b,c,0,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t3 := h.2.1.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t3
  exfalso
  omega

theorem case32 (z b c : ℕ) (hp : 0 < b) (hq : 0 < c)
    (hx : (Gaps.mk z 0 b c 0 0 0 0).fixed) : covered ⟨z,0,b,c,0,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t16 := h.2.2.2.1.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t16
  exfalso
  omega

theorem case33 (z c : ℕ) (hp : 0 < c)
    (hx : (Gaps.mk z 0 0 c 0 0 0 0).fixed) : covered ⟨z,0,0,c,0,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t10 := h.2.2.1.2.2.2.2.1
  have t32 := h.2.2.2.2.1.2.2.2.2.2.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp] at t10 t32
  refine ⟨(.inr (.inl ())), ?_⟩
  simp [pack]
  omega

theorem case21 (z a b : ℕ) (hp : 0 < a) (hq : 0 < b)
    (hx : (Gaps.mk z a b 0 0 0 0 0).fixed) : covered ⟨z,a,b,0,0,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t3 := h.2.1.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp, hq] at t3
  exfalso
  omega

theorem case22 (z b : ℕ) (hp : 0 < b)
    (hx : (Gaps.mk z 0 b 0 0 0 0 0).fixed) : covered ⟨z,0,b,0,0,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t9 := h.2.2.1.2.2.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp] at t9
  exfalso
  omega

theorem case11 (z a : ℕ) (hp : 0 < a)
    (hx : (Gaps.mk z a 0 0 0 0 0 0).fixed) : covered ⟨z,a,0,0,0,0,0,0⟩ := by
  rcases hx with h | ⟨hpos, h⟩
  · exact ⟨.inl (), h.symm⟩
  have t0 := h.1.1
  clear h hpos
  simp [Gaps.hi, Gaps.lo, correction, hp] at t0
  exfalso
  omega

set_option maxHeartbeats 2500000 in
theorem complete (x : Gaps) (hx : x.fixed) : covered x := by
  obtain ⟨z,a,b,c,d,e,f,g⟩ := x
  by_cases hg : 0 < g
  · by_cases ha : 0 < a
    · exact case71 z a b c d e f g ha hg hx
    have : a = 0 := by omega
    subst a
    by_cases hb : 0 < b
    · exact case72 z b c d e f g hb hg hx
    have : b = 0 := by omega
    subst b
    by_cases hc : 0 < c
    · exact case73 z c d e f g hc hg hx
    have : c = 0 := by omega
    subst c
    by_cases hd : 0 < d
    · exact case74 z d e f g hd hg hx
    have : d = 0 := by omega
    subst d
    by_cases he : 0 < e
    · exact case75 z e f g he hg hx
    have : e = 0 := by omega
    subst e
    by_cases hf : 0 < f
    · exact case76 z f g hf hg hx
    have : f = 0 := by omega
    subst f
    exact case77 z g hg hx
  have : g = 0 := by omega
  subst g
  by_cases hf : 0 < f
  · by_cases ha : 0 < a
    · exact case61 z a b c d e f ha hf hx
    have : a = 0 := by omega
    subst a
    by_cases hb : 0 < b
    · exact case62 z b c d e f hb hf hx
    have : b = 0 := by omega
    subst b
    by_cases hc : 0 < c
    · exact case63 z c d e f hc hf hx
    have : c = 0 := by omega
    subst c
    by_cases hd : 0 < d
    · exact case64 z d e f hd hf hx
    have : d = 0 := by omega
    subst d
    by_cases he : 0 < e
    · exact case65 z e f he hf hx
    have : e = 0 := by omega
    subst e
    exact case66 z f hf hx
  have : f = 0 := by omega
  subst f
  by_cases he : 0 < e
  · by_cases ha : 0 < a
    · exact case51 z a b c d e ha he hx
    have : a = 0 := by omega
    subst a
    by_cases hb : 0 < b
    · exact case52 z b c d e hb he hx
    have : b = 0 := by omega
    subst b
    by_cases hc : 0 < c
    · exact case53 z c d e hc he hx
    have : c = 0 := by omega
    subst c
    by_cases hd : 0 < d
    · exact case54 z d e hd he hx
    have : d = 0 := by omega
    subst d
    exact case55 z e he hx
  have : e = 0 := by omega
  subst e
  by_cases hd : 0 < d
  · by_cases ha : 0 < a
    · exact case41 z a b c d ha hd hx
    have : a = 0 := by omega
    subst a
    by_cases hb : 0 < b
    · exact case42 z b c d hb hd hx
    have : b = 0 := by omega
    subst b
    by_cases hc : 0 < c
    · exact case43 z c d hc hd hx
    have : c = 0 := by omega
    subst c
    exact case44 z d hd hx
  have : d = 0 := by omega
  subst d
  by_cases hc : 0 < c
  · by_cases ha : 0 < a
    · exact case31 z a b c ha hc hx
    have : a = 0 := by omega
    subst a
    by_cases hb : 0 < b
    · exact case32 z b c hb hc hx
    have : b = 0 := by omega
    subst b
    exact case33 z c hc hx
  have : c = 0 := by omega
  subst c
  by_cases hb : 0 < b
  · by_cases ha : 0 < a
    · exact case21 z a b ha hb hx
    have : a = 0 := by omega
    subst a
    exact case22 z b hb hx
  have : b = 0 := by omega
  subst b
  by_cases ha : 0 < a
  · exact case11 z a ha hx
  have : a = 0 := by omega
  subst a
  rcases hx with h | ⟨h, _⟩
  · exact ⟨.inl (), h.symm⟩
  · simp [Gaps.pairs] at h

set_option maxHeartbeats 2500000 in
theorem pack_fixed (p : Params) : (pack p).fixed := by
  rcases p with ⟨⟩ | ⟨⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i,j,⟨⟩⟩ | ⟨i,j,⟨⟩⟩ | ⟨k,i,j,⟨⟩⟩
  · exact Or.inl rfl
  all_goals
    right
    simp [pack, Gaps.hi, Gaps.lo, Gaps.pairs, correction, matchesGaps, cuts]
    repeat' first | apply And.intro | omega

theorem pack_weight (p : Params) : (pack p).width = weight p := by
  rcases p with ⟨⟩ | ⟨⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i,j,⟨⟩⟩ | ⟨i,j,⟨⟩⟩ | ⟨k,i,j,⟨⟩⟩ <;>
    simp [pack, Gaps.width, Gaps.pairs, weight, geom, mono] <;> omega

set_option maxHeartbeats 2500000 in
theorem pack_injective : Function.Injective pack := by
  intro p q
  rcases p with ⟨⟩ | ⟨⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i,j,⟨⟩⟩ | ⟨i,j,⟨⟩⟩ | ⟨k,i,j,⟨⟩⟩ <;>
    rcases q with ⟨⟩ | ⟨⟩ | ⟨u, ⟨⟩⟩ | ⟨u, ⟨⟩⟩ | ⟨u,v,⟨⟩⟩ | ⟨u,v,⟨⟩⟩ | ⟨w,u,v,⟨⟩⟩ <;>
    simp [pack] <;> omega

/- 对数位串作计数，验证逐列减法与重数公式的等价性。 -/
theorem width_result (x : Gaps) (h : 0 < x.pairs) :
    x.width = (x.result.length : ℤ) := by
  rw [Gaps.result, if_neg h.ne']
  simp [Gaps.front, Gaps.back, Gaps.width, Gaps.pairs,
    List.length_dropLast]
  unfold Gaps.pairs at h
  omega

theorem front_last (x : Gaps) (h : 0 < x.pairs) : x.front.getLast? = some x.lo := by
  unfold Gaps.pairs at h
  simp only [Gaps.front, Gaps.lo, List.getLast?_append, List.getLast?_replicate]
  by_cases ha : 0 < x.a
  · simp [ha, ha.ne']
  have ea : x.a = 0 := by omega
  simp only [ea, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hb : 0 < x.b
  · simp [hb, hb.ne']
  have eb : x.b = 0 := by omega
  simp only [eb, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hc : 0 < x.c
  · simp [hc, hc.ne']
  have ec : x.c = 0 := by omega
  simp only [ec, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hd : 0 < x.d
  · simp [hd, hd.ne']
  have ed : x.d = 0 := by omega
  simp only [ed, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases he : 0 < x.e
  · simp [he, he.ne']
  have ee : x.e = 0 := by omega
  simp only [ee, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hf : 0 < x.f
  · simp [hf, hf.ne']
  have ef : x.f = 0 := by omega
  simp only [ef, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  have ht : 0 < x.g := by omega
  simp [ht.ne']

theorem back_last (x : Gaps) (h : 0 < x.pairs) : x.back.getLast? = some (7-x.hi) := by
  unfold Gaps.pairs at h
  simp only [Gaps.back, Gaps.hi, List.getLast?_append, List.getLast?_replicate]
  by_cases hg : 0 < x.g
  · simp [hg, hg.ne']
  have eg : x.g = 0 := by omega
  simp only [eg, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hf : 0 < x.f
  · simp [hf, hf.ne']
  have ef : x.f = 0 := by omega
  simp only [ef, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases he : 0 < x.e
  · simp [he, he.ne']
  have ee : x.e = 0 := by omega
  simp only [ee, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hd : 0 < x.d
  · simp [hd, hd.ne']
  have ed : x.d = 0 := by omega
  simp only [ed, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hc : 0 < x.c
  · simp [hc, hc.ne']
  have ec : x.c = 0 := by omega
  simp only [ec, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hb : 0 < x.b
  · simp [hb, hb.ne']
  have eb : x.b = 0 := by omega
  simp only [eb, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  have ht : 0 < x.a := by omega
  simp [ht.ne']

theorem count_drop {l : List ℕ} {j : ℕ} (e : l.getLast? = some j) (i : ℕ) :
    (l.dropLast.count i : ℤ) = (l.count i : ℤ) - (if i = j then 1 else 0) := by
  have h : l ≠ [] := by intro hl; simp [hl] at e
  rw [List.getLast?_eq_some_getLast h] at e
  have ht := List.dropLast_append_getLast h
  rw [Option.some.inj e] at ht
  have hc := congrArg (List.count i) ht
  simp only [List.count_append, List.count_cons, List.count_nil, zero_add, beq_iff_eq] at hc
  split <;> split at hc <;> omega

theorem histogram (x : Gaps) (h : 0 < x.pairs) (i : ℕ) :
    (x.result.count i : ℤ) =
      (x.front.count i : ℤ) + x.back.count i + (List.replicate x.z 7).count i +
        correction x.hi x.lo i := by
  simp only [Gaps.result, if_neg h.ne', List.count_append, Nat.cast_add,
    count_drop (front_last x h), count_drop (back_last x h), List.count_cons,
    List.count_nil, zero_add, beq_iff_eq, correction]
  simp only [eq_comm, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_one, Nat.cast_zero]
  ring

set_option maxHeartbeats 2500000 in
theorem fixed_iff (x : Gaps) (h : 0 < x.pairs) : x.fixed ↔ x.fits x.result := by
  have hn : x ≠ ⟨1,0,0,0,0,0,0,0⟩ := by
    intro he
    subst x
    simp [Gaps.pairs] at h
  simp only [Gaps.fixed, hn, false_or, h, true_and, Gaps.fits, width_result x h,
    histogram x h]
  simp [Gaps.front, Gaps.back, List.count_replicate, add_comm, add_assoc]

/- 同一个数位串的每个累计重数只有一个值。若 s < t，从第一个分界
开始，t 的上界和 s 的下界会把 l ≤ s 传到最后，产生矛盾。 -/
theorem cuts_ge {s t l : ℤ} {ls rs : List ℤ} (hs : 0 ≤ s) (hl : l ≤ s)
    (hr : rs.getLast? = some 0) (a₁ : cuts s (l :: ls) rs)
    (a₂ : cuts t (l :: ls) rs) : t ≤ s := by
  induction ls generalizing l rs with
  | nil =>
    match rs with
    | [] => contradiction
    | [r] =>
      simp at hr
      simp [cuts] at a₂
      omega
    | _ :: _ :: _ => simp [cuts] at a₁
  | cons u us ih =>
    match rs with
    | [] => contradiction
    | [_] => simp [cuts] at a₁
    | r :: r' :: more =>
      simp only [cuts] at a₁ a₂
      by_contra! ht
      have hu : u ≤ s := by
        have := a₁.1
        have := a₂.2.1
        omega
      exact ht.not_ge (ih hu (rs := r' :: more) hr a₁.2.2 a₂.2.2)

theorem cuts_unique {s t : ℤ} {ls rs : List ℤ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : rs.getLast? = some 0) (h : cuts s (0 :: ls) rs) (k : cuts t (0 :: ls) rs) :
    s = t := le_antisymm (cuts_ge ht ht hr k h) (cuts_ge hs hs hr h k)

set_option maxHeartbeats 2500000 in
theorem fits_unique {x y : Gaps} {w : List ℕ} (hx : x.fits w) (hy : y.fits w) : x = y := by
  rcases hx with ⟨wx,x7,x6,x5,x4,x3,x2,x1⟩
  rcases hy with ⟨wy,y7,y6,y5,y4,y3,y2,y1⟩
  have h7 := cuts_unique (by positivity) (by positivity) rfl x7 y7
  have h6 := cuts_unique (by positivity) (by positivity) rfl x6 y6
  have h5 := cuts_unique (by positivity) (by positivity) rfl x5 y5
  have h4 := cuts_unique (by positivity) (by positivity) rfl x4 y4
  have h3 := cuts_unique (by positivity) (by positivity) rfl x3 y3
  have h2 := cuts_unique (by positivity) (by positivity) rfl x2 y2
  have h1 := cuts_unique (by positivity) (by positivity) rfl x1 y1
  clear x7 x6 x5 x4 x3 x2 x1 y7 y6 y5 y4 y3 y2 y1
  simp only [Gaps.width, Gaps.pairs] at wx wy
  cases x
  cases y
  simp only [Gaps.mk.injEq] at *
  omega

theorem front_first (x : Gaps) (h : 0 < x.pairs) :
    x.front.head? = some x.hi := by
  unfold Gaps.pairs at h
  simp only [Gaps.front, Gaps.hi, List.head?_append, List.head?_replicate]
  by_cases hg : 0 < x.g
  · simp [hg, hg.ne']
  have eg : x.g = 0 := by omega
  simp only [eg, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hf : 0 < x.f
  · simp [hf, hf.ne']
  have ef : x.f = 0 := by omega
  simp only [ef, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases he : 0 < x.e
  · simp [he, he.ne']
  have ee : x.e = 0 := by omega
  simp only [ee, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hd : 0 < x.d
  · simp [hd, hd.ne']
  have ed : x.d = 0 := by omega
  simp only [ed, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hc : 0 < x.c
  · simp [hc, hc.ne']
  have ec : x.c = 0 := by omega
  simp only [ec, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  by_cases hb : 0 < x.b
  · simp [hb, hb.ne']
  have eb : x.b = 0 := by omega
  simp only [eb, ↓reduceIte, Nat.lt_irrefl, Option.none_or]
  have ht : 0 < x.a := by omega
  simp [ht.ne']

theorem valid_digits (x : Gaps) (h : 0 < x.pairs) : ∀ i ∈ x.result, i < 8 := by
  intro i hi
  rw [Gaps.result, if_neg h.ne'] at hi
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hi
  rcases hi with (((hi|hi)|hi)|hi)|hi
  · have := List.mem_of_mem_dropLast hi
    simp only [Gaps.front, List.mem_append, List.mem_replicate] at this
    omega
  · have : x.lo ≤ 7 := by unfold Gaps.lo; split_ifs <;> decide
    omega
  · omega
  · have := List.mem_of_mem_dropLast hi
    simp only [Gaps.back, List.mem_append, List.mem_replicate] at this
    omega
  · have : 1 ≤ x.hi := by unfold Gaps.hi; split_ifs <;> decide
    omega

theorem leading (x : Gaps) (h : 0 < x.pairs) (hh : 1 < x.hi) :
    0 < x.result.headD 0 := by
  have fst := front_first x h
  have lst := front_last x h
  rw [Gaps.result, if_neg h.ne']
  cases hw : x.front with
  | nil => simp [hw] at fst
  | cons i is =>
    simp [hw] at fst
    cases is with
    | nil =>
      simp [hw] at lst
      simp [List.headD]
      omega
    | cons j js =>
      simp [List.headD]
      omega

theorem paired_iff (x : Gaps) : x.fixed ↔ x.fits x.result := by
  by_cases h : 0 < x.pairs
  · exact fixed_iff x h
  have hp : x.pairs = 0 := by omega
  constructor
  · rintro (rfl | ⟨h',_⟩)
    · simp [Gaps.fits, Gaps.result, Gaps.width, Gaps.pairs, matchesGaps, cuts]
    · contradiction
  · intro hx
    have hw := hx.1
    rw [Gaps.width, Gaps.result, if_pos hp] at hw
    left
    cases x
    simp only [Gaps.pairs, Gaps.mk.injEq, List.length_cons, List.length_nil] at *
    omega

theorem pack_hi (p : Params) : 0 < (pack p).pairs → 1 < (pack p).hi := by
  rcases p with ⟨⟩ | ⟨⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i,j,⟨⟩⟩ | ⟨i,j,⟨⟩⟩ | ⟨k,i,j,⟨⟩⟩ <;>
    simp [pack, Gaps.hi, Gaps.pairs]

theorem pack_word (p : Params) : FixedWord (pack p).result := by
  have hf := (paired_iff _).mp (pack_fixed p)
  refine ⟨?_, ?_, pack p, hf, rfl⟩
  · by_cases h : 0 < (pack p).pairs
    · exact valid_digits _ h
    · have hz : (pack p).pairs = 0 := by omega
      simp [Gaps.result, hz]
  · by_cases h : 0 < (pack p).pairs
    · exact Or.inr (leading _ h (pack_hi p h))
    · have hz : (pack p).pairs = 0 := by omega
      exact Or.inl (by simp [Gaps.result, hz])

/- 限定长度后，参数与实际八进制不动点一一对应。 -/
theorem count_params (n : ℤ) : a n = coeff weight n := by
  let f : {p // weight p = n} → {w : List ℕ // FixedWord w ∧ (w.length : ℤ) = n} :=
    fun p => ⟨(pack p.val).result, pack_word p.val,
      ((paired_iff _).mp (pack_fixed p.val)).1.symm.trans ((pack_weight p.val).trans p.property)⟩
  have h : Function.Bijective f := by
    constructor
    · intro p q hpq
      have e : (pack p.val).result = (pack q.val).result := congrArg Subtype.val hpq
      have hx := (paired_iff _).mp (pack_fixed p.val)
      rw [e] at hx
      exact Subtype.ext (pack_injective (fits_unique hx ((paired_iff _).mp (pack_fixed q.val))))
    · rintro ⟨w,⟨_,_,x,hx,rfl⟩,hn⟩
      obtain ⟨p,rfl⟩ := complete x ((paired_iff _).mpr hx)
      exact ⟨⟨p, (pack_weight p).symm.trans (hx.1.trans hn)⟩, rfl⟩
  exact congrArg (fun m : ℕ => (m : ℤ)) (Nat.card_congr (Equiv.ofBijective f h).symm)

variable {α β : Type}

/-- 各权重非负且每个有上界的子水平集有限。 -/
def Good (w : α → ℤ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∀ n : ℤ, {x | w x ≤ n}.Finite

theorem Good.fiber {w : α → ℤ} (hw : Good w) (n : ℤ) : Finite {x // w x = n} :=
  Set.Finite.to_subtype ((hw.2 n).subset (t := {x | w x = n}) (by
    intro x hx
    exact le_of_eq hx))

theorem good_mono {m : ℤ} (hm : 0 ≤ m) : Good (mono m) :=
  ⟨fun _ => hm, fun _ => Set.toFinite _⟩

theorem good_geom {k : ℤ} {w : α → ℤ} (hk : 0 < k) (hw : Good w) :
    Good (geom k w) := by
  constructor
  · rintro ⟨i,x⟩
    exact add_nonneg (mul_nonneg hk.le (Int.natCast_nonneg i)) (hw.1 x)
  · intro n
    apply ((Set.finite_Iic n.toNat).prod (hw.2 n)).subset
    rintro ⟨i,x⟩ hx
    change k * (i : ℤ) + w x ≤ n at hx
    change i ≤ n.toNat ∧ w x ≤ n
    have h₁ := hw.1 x
    have h₂ := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) (Int.natCast_nonneg i)
    rw [one_mul] at h₂
    omega

theorem good_sum {u : α → ℤ} {v : β → ℤ} (hu : Good u) (hv : Good v) :
    Good (Sum.elim u v) := by
  constructor
  · rintro (x|y)
    · exact hu.1 x
    · exact hv.1 y
  · intro n
    apply (((hu.2 n).image (@Sum.inl α β)).union ((hv.2 n).image (@Sum.inr α β))).subset
    rintro (x|y) h
    · exact Or.inl ⟨x,h,rfl⟩
    · exact Or.inr ⟨y,h,rfl⟩

theorem coeff_sum {u : α → ℤ} {v : β → ℤ} (hu : Good u) (hv : Good v) :
    coeff (Sum.elim u v) = coeff u + coeff v := by
  funext n
  let E : {p // Sum.elim u v p = n} ≃ ({x // u x = n} ⊕ {y // v y = n}) :=
    { toFun := fun
        | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
        | ⟨.inr y,h⟩ => .inr ⟨y,h⟩
      invFun := fun
        | .inl x => ⟨.inl x.val, x.property⟩
        | .inr y => ⟨.inr y.val, y.property⟩
      left_inv := by rintro ⟨x|y,h⟩ <;> rfl
      right_inv := by rintro (x|y) <;> rfl }
  have := hu.fiber n
  have := hv.fiber n
  simp only [Pi.add_apply, coeff, Nat.card_congr E, Nat.card_sum, Nat.cast_add]

set_option maxHeartbeats 2500000 in
theorem series : a =
    coeff (mono 1) + coeff (mono 2) +
    coeff (geom 3 (mono 3)) + coeff (geom 6 (mono 6)) +
    coeff (geom 7 (geom 7 (mono 7))) +
    coeff (geom 5 (geom 7 (mono 12))) +
    coeff (geom 2 (geom 6 (geom 7 (mono 8)))) := by
  rw [funext count_params]
  unfold weight
  simp (disch := repeat' first | apply good_sum | apply good_geom | apply good_mono | decide)
    only [coeff_sum, add_assoc]

/- 对几何级数作差分。正的首坐标减一，首坐标为零的部分恰好留下原级数。 -/
theorem diff_geom {k : ℤ} {w : α → ℤ} (hk : 0 < k) (hw : Good w) :
    diff k (coeff (geom k w)) = coeff w := by
  funext n
  let E : {p // geom k w p = n} ≃
      ({x // w x = n} ⊕ {p // geom k w p = n-k}) :=
    { toFun := fun
        | ⟨⟨0,x⟩, h⟩ => .inl ⟨x, by simpa [geom] using h⟩
        | ⟨⟨i+1,x⟩, h⟩ => .inr ⟨(i,x), by
            simp only [geom, Nat.cast_succ, mul_add, mul_one] at h ⊢
            omega⟩
      invFun := fun
        | .inl ⟨x,h⟩ => ⟨(0,x), by simpa [geom] using h⟩
        | .inr ⟨⟨i,x⟩, h⟩ => ⟨(i+1,x), by
            simp only [geom, Nat.cast_succ, mul_add, mul_one] at h ⊢
            omega⟩
      left_inv := by rintro ⟨⟨_|i,x⟩,h⟩ <;> rfl
      right_inv := by rintro (⟨x,h⟩|⟨⟨i,x⟩,h⟩) <;> rfl }
  have := hw.fiber n
  have := (good_geom hk hw).fiber (n-k)
  unfold diff coeff
  rw [Nat.card_congr E, Nat.card_sum, Nat.cast_add, add_sub_cancel_right]

theorem diff_add (k : ℤ) (f g : ℤ → ℤ) : diff k (f+g) = diff k f + diff k g := by
  funext n
  simp only [diff, Pi.add_apply]
  abel

theorem diff_comm (j k : ℤ) (f : ℤ → ℤ) : diff j (diff k f) = diff k (diff j f) := by
  funext n
  simp only [diff]
  rw [sub_right_comm n j k]
  abel

def Tail (B : ℤ) (f : ℤ → ℤ) : Prop := ∀ n : ℤ, B < n → f n = 0

theorem tail_mono {m B : ℤ} (hm : m ≤ B) : Tail B (coeff (mono m)) := by
  intro n hn
  have : IsEmpty {x // mono m x = n} := by
    constructor
    rintro ⟨x,h⟩
    change m = n at h
    omega
  simp [coeff]

theorem tail_diff {k B : ℤ} {f : ℤ → ℤ} (hk : 0 ≤ k) (h : Tail (B-k) f) :
    Tail B (diff k f) := by
  intro n hn
  rw [diff, h n (by omega), h (n-k) (by omega), sub_zero]

theorem tail_add {B : ℤ} {f g : ℤ → ℤ} (hf : Tail B f) (hg : Tail B g) :
    Tail B (f+g) := by
  intro n hn
  rw [Pi.add_apply, hf n hn, hg n hn, add_zero]

/- 公分母次数为 30，乘以两个孤立项后至多到 32 次。
每项先交换差分次序以消去几何因子，再对余下的单项式估计次数。 -/
set_option maxHeartbeats 2500000 in
theorem recurrence : Tail 32 (diff 7 (diff 7 (diff 6 (diff 5 (diff 3 (diff 2 a)))))) := by
  rw [series]
  simp only [diff_add]
  refine tail_add (tail_add (tail_add (tail_add (tail_add (tail_add ?_ ?_) ?_) ?_) ?_) ?_) ?_
  rotate_left 2
  · rw [diff_comm 3 2]
    simp (disch := repeat' first | apply good_geom | apply good_mono | decide) only [diff_geom]
    repeat' first | (apply tail_mono; decide) | (apply tail_diff; · decide)
  · rw [diff_comm 6 5, diff_comm 6 3, diff_comm 6 2]
    simp (disch := repeat' first | apply good_geom | apply good_mono | decide) only [diff_geom]
    repeat' first | (apply tail_mono; decide) | (apply tail_diff; · decide)
  · rw [diff_comm 7 6, diff_comm 7 5, diff_comm 7 3, diff_comm 7 2,
        diff_comm 7 6, diff_comm 7 5, diff_comm 7 3, diff_comm 7 2]
    simp (disch := repeat' first | apply good_geom | apply good_mono | decide) only [diff_geom]
    repeat' first | (apply tail_mono; decide) | (apply tail_diff; · decide)
  · rw [diff_comm 5 3, diff_comm 5 2, diff_comm 7 6, diff_comm 7 3, diff_comm 7 2]
    simp (disch := repeat' first | apply good_geom | apply good_mono | decide) only [diff_geom]
    repeat' first | (apply tail_mono; decide) | (apply tail_diff; · decide)
  · rw [diff_comm 6 5, diff_comm 6 3, diff_comm 7 5, diff_comm 7 3]
    simp (disch := repeat' first | apply good_geom | apply good_mono | decide) only [diff_geom]
    repeat' first | (apply tail_mono; decide) | (apply tail_diff; · decide)
  all_goals
    repeat' first | (apply tail_mono; decide) | (apply tail_diff; · decide)

end Octal

theorem OMA.solution : type_of% @OMA.S_oeis_a165105_c2.main := by
  exact ⟨fun n => congrFun Octal.series n, Octal.recurrence⟩
