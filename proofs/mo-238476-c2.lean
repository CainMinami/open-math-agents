import OMAStatements.S_mo_238476_c2

open OMA.S_mo_238476_c2 MvPolynomial

noncomputable section

namespace SecantExample

/-!
在复数域上取 Segre 嵌入 P² × P¹ ⊂ P⁵。先证明仿射平面中的原点
不能由一个方程局部切出，再把割线关联簇中的问题拉回到这个平面。
-/

abbrev Plane := Bool → ℂ
abbrev Poly := MvPolynomial Bool ℂ

/-- 若 D(g) 中 f 的零点恰为原点，则由 Hilbert 零点定理，存在 m 和 n
使得 f 分别整除 (sg)^m 和 (tg)^n。由于 g 在原点非零，第二个整除关系
排除了 s 整除 f 的可能，故从第一个关系可得 f 整除 g^m，矛盾。 -/
lemma no_isolated_zero (g f : Poly) (hg : aeval (0 : Plane) g ≠ 0)
    (h : ∀ u : Plane, aeval u g ≠ 0 → (aeval u f = 0 ↔ u = 0)) : False := by
  have hf := (h 0 hg).mpr rfl
  have powers (i : Bool) : ∃ n : ℕ, f ∣ (X i * g) ^ n := by
    have hm : X i * g ∈ (Ideal.span {f}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro u hu
      have hu' := hu f (Ideal.subset_span (Set.mem_singleton f))
      rw [map_mul, aeval_X]
      by_cases e : aeval u g = 0
      · rw [e, mul_zero]
      · rw [(h u e).mp hu', Pi.zero_apply, zero_mul]
    obtain ⟨n, hn⟩ := hm
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  have nd : ¬ X false ∣ f := by
    intro d
    obtain ⟨m, hm⟩ := powers true
    have hp : Prime (X false : Poly) := X_prime
    rcases hp.dvd_or_dvd (hp.dvd_of_dvd_pow (d.trans hm)) with de | ⟨b, hb⟩
    · exact Bool.false_ne_true (X_dvd_X.mp de)
    · apply hg
      rw [hb, map_mul, aeval_X, Pi.zero_apply, zero_mul]
  have cancel (k : ℕ) (b : Poly) (d : f ∣ X false ^ k * b) : f ∣ b := by
    induction k with
    | zero => simpa using d
    | succ k ih =>
      rw [pow_succ', mul_assoc, dvd_X_mul_iff] at d
      exact ih (d.resolve_right fun h' => nd h'.1)
  obtain ⟨n, hn⟩ := powers false
  rw [mul_pow] at hn
  obtain ⟨b, hb⟩ := cancel n _ hn
  apply pow_ne_zero n hg
  rw [← map_pow, hb, map_mul, hf, zero_mul]

/- 仿射锥由两个向量的外积参数化。行指标 none 及 some false、some true
分别表示三行。 -/
abbrev Row := Option Bool
abbrev I := Row × Bool
abbrev V := I → ℂ
abbrev Form := MvPolynomial I ℂ

def outer (a : Row → ℂ) (b : Bool → ℂ) : V := fun i => a i.1 * b i.2

def Decomposable (x : V) : Prop := ∃ a b, x = outer a b

def segre : Set (Point ℂ I) :=
  {p | ∀ (x : V) (hx : x ≠ 0), p = Projectivization.mk ℂ x hx → Decomposable x}

lemma mk_segre (x : V) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ segre ↔ Decomposable x := by
  refine ⟨fun h => h x hx rfl, ?_⟩
  rintro ⟨a, b, he⟩ y hy eq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ y x hy hx).mp eq.symm
  refine ⟨fun i => c * a i, b, ?_⟩
  rw [← hc, he]
  funext i
  simp [outer, mul_assoc]

lemma zero_outer : Decomposable 0 := by
  refine ⟨0, 0, ?_⟩
  funext i
  simp [outer]

lemma cone_segre (x : V) : x ∈ cone segre ↔ Decomposable x := by
  constructor
  · rintro (rfl | ⟨hx, h⟩)
    · exact zero_outer
    · exact (mk_segre x hx).mp h
  · intro h
    by_cases e : x = 0
    · exact Or.inl e
    · exact Or.inr ⟨e, (mk_segre x e).mpr h⟩

/-- 选取主元 p 和对角位置 q 所确定的二阶子式。 -/
def minor (p q : I) : Form :=
  X p * X q - X (q.1, p.2) * X (p.1, q.2)

def corners (p : I) : Set I := {q | q.1 ≠ p.1 ∧ q.2 ≠ p.2}

lemma eval_minor (x : V) (p q : I) :
    aeval x (minor p q) = 0 ↔ x p * x q = x (q.1, p.2) * x (p.1, q.2) := by
  simp [minor, sub_eq_zero]

lemma minor_zero {x : V} (h : Decomposable x) (p q : I) : aeval x (minor p q) = 0 := by
  obtain ⟨a, b, rfl⟩ := h
  rw [eval_minor]
  simp only [outer]
  ring

lemma pivot {x : V} {p : I} (hp : x p ≠ 0) :
    Decomposable x ↔ ∀ q ∈ corners p, aeval x (minor p q) = 0 := by
  refine ⟨fun h q _ => minor_zero h p q, fun h => ?_⟩
  refine ⟨fun i => x (i, p.2), fun j => x (p.1, j) / x p, ?_⟩
  funext q
  simp only [outer, ← mul_div_assoc, eq_div_iff hp]
  by_cases hi : q.1 = p.1
  · have eq : q = (p.1, q.2) := Prod.ext hi rfl
    rw [hi, ← eq, mul_comm]
  by_cases hj : q.2 = p.2
  · rw [hj]
    exact congrArg (fun v => v * x p) (congrArg x (Prod.ext rfl hj))
  rw [mul_comm]
  exact (eval_minor x p q).mp (h q ⟨hi, hj⟩)

lemma cone_closed :
    ∃ E : Set Form, ∀ x, x ∈ cone segre ↔ ∀ f ∈ E, aeval x f = 0 := by
  refine ⟨Set.range (fun ij : I × I => minor ij.1 ij.2), ?_⟩
  intro x
  rw [cone_segre]
  constructor
  · rintro h _ ⟨⟨p, q⟩, rfl⟩
    exact minor_zero h p q
  · intro h
    by_cases e : x = 0
    · exact e.symm ▸ zero_outer
    obtain ⟨p, hp⟩ := Function.ne_iff.mp e
    apply (pivot (x := x) (p := p) hp).mpr
    exact fun q _ => h _ ⟨(p, q), rfl⟩

/-- 外积参数化将锥的消失理想实现为到整环的代数同态的核。 -/
def param (i : I) : MvPolynomial (Row ⊕ Bool) ℂ :=
  X (.inl i.1) * X (.inr i.2)

lemma kernel_iff (f : Form) :
    f ∈ vanishingIdeal ℂ (cone segre) ↔ bind₁ param f = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro v
    change aeval v (bind₁ param f) = aeval v (0 : MvPolynomial (Row ⊕ Bool) ℂ)
    rw [aeval_bind₁, map_zero]
    apply h
    rw [cone_segre]
    refine ⟨fun i => v (.inl i), fun j => v (.inr j), ?_⟩
    funext i
    simp [param, outer]
  · intro h x hx
    obtain ⟨a, b, rfl⟩ := (cone_segre x).mp hx
    have e := congrArg (aeval (Sum.elim a b)) h
    rw [aeval_bind₁, map_zero] at e
    simp only [param, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr] at e
    exact e

lemma cone_prime : (vanishingIdeal ℂ (cone segre)).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one, kernel_iff, map_one]
    exact one_ne_zero
  · intro f g
    rw [kernel_iff, kernel_iff, kernel_iff, map_mul, mul_eq_zero]
    exact id

/-- 对主元行和主元列以外的坐标求导，Jacobian 子矩阵为主元乘单位矩阵。 -/
lemma diff_minor (p q r : I) (hr : r ∈ corners p) :
    pderiv r (minor p q) = X p * pderiv r (X q : Form) := by
  have h₀ : p ≠ r := fun e => hr.1 (congrArg Prod.fst e.symm)
  have h₁ : (q.1, p.2) ≠ r := by
    intro e
    apply hr.2
    rw [← e]
  have h₂ : (p.1, q.2) ≠ r := by
    intro e
    apply hr.1
    rw [← e]
  rw [minor, map_sub, pderiv_mul, pderiv_mul, pderiv_X_of_ne h₀,
    pderiv_X_of_ne h₁, pderiv_X_of_ne h₂]
  simp

lemma cone_smooth (x : V) (hx : x ≠ 0) : SmoothAtConePoint segre x := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
  change x p ≠ 0 at hp
  refine ⟨X p, corners p, minor p, ?_, ?_, ?_, ?_⟩
  · rwa [aeval_X]
  · intro y hy
    rw [aeval_X] at hy
    rw [cone_segre]
    exact pivot hy
  · intro i hi
    rwa [diff_minor p i i hi, pderiv_X_self, mul_one, aeval_X]
  · intro i _ j hj hij
    rw [diff_minor p i j hj, pderiv_X_of_ne hij, mul_zero, map_zero]

/- 固定第一端点的第一列为 (1,0,0)，其余为零。第二端点只有
第二列 (1,s,t) 非零。两矩阵之和恰好在 s=t=0 时秩为一。 -/

def column {R : Type} [One R] (u : Bool → R) : Row → R
  | none => 1
  | some j => u j

def firstMat {R : Type} [Zero R] [One R] (i : I) : R :=
  if i.2 then 0 else column (0 : Bool → R) i.1

def secondMat {R : Type} [Zero R] [One R] (u : Bool → R) (i : I) : R :=
  if i.2 then column u i.1 else 0

lemma first_ne : (firstMat : V) ≠ 0 := by
  intro h
  have e := congrFun h (none, false)
  simp [firstMat, column] at e

lemma second_ne (u : Plane) : secondMat u ≠ 0 := by
  intro h
  have e := congrFun h (none, true)
  simp [secondMat, column] at e

lemma sum_ne (u : Plane) : firstMat + secondMat u ≠ 0 := by
  intro h
  have e := congrFun h (none, false)
  simp [firstMat, secondMat, column] at e

lemma first_mem : Projectivization.mk ℂ firstMat first_ne ∈ segre := by
  apply (mk_segre _ _).mpr
  refine ⟨column (0 : Plane), fun j => if j then 0 else 1, ?_⟩
  funext i
  rcases i with ⟨i,j⟩
  cases j <;> simp [outer, firstMat]

lemma second_mem (u : Plane) :
    Projectivization.mk ℂ (secondMat u) (second_ne u) ∈ segre := by
  apply (mk_segre _ _).mpr
  refine ⟨column u, fun j => if j then 1 else 0, ?_⟩
  funext i
  rcases i with ⟨i,j⟩
  cases j <;> simp [outer, secondMat]

lemma sum_mem_iff (u : Plane) :
    Projectivization.mk ℂ (firstMat + secondMat u) (sum_ne u) ∈ segre ↔ u = 0 := by
  rw [mk_segre]
  constructor
  · intro h
    funext j
    have e := (eval_minor _ _ _).mp (minor_zero h (none, false) (some j, true))
    simpa [firstMat, secondMat, column] using e
  · rintro rfl
    refine ⟨column (0 : Plane), fun _ => 1, ?_⟩
    funext i
    rcases i with ⟨i,j⟩
    cases j <;> simp [outer, firstMat, secondMat]

def family (u : Plane) : Triple ℂ I :=
  (Projectivization.mk ℂ firstMat first_ne,
   Projectivization.mk ℂ (secondMat u) (second_ne u),
   Projectivization.mk ℂ (firstMat + secondMat u) (sum_ne u))

lemma in_secants (u : Plane) : family u ∈ secantTriples segre := by
  refine ⟨first_mem, second_mem u, ?_, ?_⟩
  · intro e
    obtain ⟨c, hc⟩ :=
      (Projectivization.mk_eq_mk_iff' ℂ firstMat (secondMat u) first_ne (second_ne u)).mp e
    have eq := congrFun hc (none, false)
    simp [firstMat, secondMat, column] at eq
  · simp only [family, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup.mpr
      ⟨firstMat, Submodule.mem_span_singleton_self _, secondMat u,
        Submodule.mem_span_singleton_self _, rfl⟩

lemma in_incidence (u : Plane) : family u ∈ incidence segre :=
  ⟨first_mem, second_mem u, fun _ _ h => h _ (in_secants u)⟩

lemma in_inverse_iff (u : Plane) : family u ∈ inverseImage segre ↔ u = 0 :=
  ⟨fun h => (sum_mem_iff u).mp h.2, fun h => ⟨in_incidence u, (sum_mem_iff u).mpr h⟩⟩

lemma segre_smooth : SmoothProjectiveVariety segre :=
  ⟨⟨_, first_mem⟩, cone_closed, cone_prime, fun x _ => cone_smooth x⟩

lemma segre_proper : segre ≠ Set.univ := by
  intro h
  apply (one_ne_zero : (1 : Plane) ≠ 0)
  apply (sum_mem_iff 1).mp
  rw [h]
  exact Set.mem_univ _

lemma inverse_proper : inverseImage segre ≠ incidence segre := by
  intro h
  apply (one_ne_zero : (1 : Plane) ≠ 0)
  apply (in_inverse_iff 1).mp
  rw [h]
  exact in_incidence 1

/-- 用同一组多项式同时给出三点的齐次坐标，因而可把局部方程与
定义其所在基本开集的多项式一同拉回到参数平面。 -/
def familyPolys : Fin 3 × I → Poly :=
  blocks firstMat (secondMat (X : Bool → Poly)) (firstMat + secondMat (X : Bool → Poly))

lemma family_lift (u : Plane) :
    Represents (family u) (fun i => aeval u (familyPolys i)) := by
  refine ⟨firstMat, secondMat u, firstMat + secondMat u, first_ne, second_ne u,
    sum_ne u, rfl, ?_⟩
  funext i
  rcases i with ⟨k, a, b⟩
  fin_cases k <;> cases a <;> cases b <;>
    simp [familyPolys, blocks, firstMat, secondMat, column]

lemma no_equation : ¬ HasLocalEquation segre (family 0) := by
  rintro ⟨g, f, _, _, hg, heq⟩
  apply no_isolated_zero (bind₁ familyPolys g) (bind₁ familyPolys f)
  · rw [aeval_bind₁]
    exact hg _ (family_lift 0)
  · intro u hu
    rw [aeval_bind₁] at hu ⊢
    exact (heq _ (in_incidence u) _ (family_lift u) hu).trans (in_inverse_iff u)

end SecantExample

open SecantExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238476_c2.main) := by
  intro h
  exact no_equation (h ℂ I segre segre_smooth segre_proper inverse_proper
    (family 0) ((in_inverse_iff 0).mpr rfl))

end
