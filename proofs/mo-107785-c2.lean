import OMAStatements.S_mo_107785_c2

open OMA.S_mo_107785_c2

namespace SumMetrization

variable {A : Type} {E : ℕ → A → A → Prop} {x y z : A} {n k l : ℕ}

/- 第零级把所有点联系起来。第 n 级的一步代价为 2^(-n)。
在第 n+j 级记账时同一步的代价变成 2^j 个单位。 -/
structure System (E : ℕ → A → A → Prop) : Prop where
  all : ∀ a b, E 0 a b
  refl : ∀ n a, E n a a
  flip : ∀ n a b, E n a b → E n b a
  shrink : ∀ n a b c d, E (n+1) a b → E (n+1) b c → E (n+1) c d → E n a d

inductive Hop (E : ℕ → A → A → Prop) : ℕ → ℕ → A → A → Prop where
  | link {n : ℕ} {x y : A} : E n x y → Hop E n 1 x y
  | twice {n k : ℕ} {x y : A} : Hop E n k x y → Hop E (n+1) (k+k) x y

inductive Walk (E : ℕ → A → A → Prop) (n : ℕ) : ℕ → A → A → Prop where
  | nil (x : A) : Walk E n 0 x x
  | cons {k l : ℕ} {x y z : A} : Hop E n k x y → Walk E n l y z → Walk E n (k+l) x z

lemma Hop.pos (h : Hop E n k x y) : 0 < k := by
  induction h with
  | link => exact Nat.zero_lt_one
  | twice _ ih => omega

lemma Hop.rev (s : System E) (h : Hop E n k x y) : Hop E n k y x := by
  induction h with
  | link he => exact .link (s.flip _ _ _ he)
  | twice _ ih => exact .twice ih

lemma Walk.append (h : Walk E n k x y) (g : Walk E n l y z) : Walk E n (k+l) x z := by
  induction h with
  | nil => rw [Nat.zero_add]; exact g
  | cons e _ ih => rw [Nat.add_assoc]; exact .cons e (ih g)

lemma Walk.rev (s : System E) (h : Walk E n k x y) : Walk E n k y x := by
  induction h with
  | nil => exact .nil _
  | @cons a b x y z e _ ih =>
    rw [Nat.add_comm]
    exact ih.append (.cons (e.rev s) (.nil _))

lemma Walk.twice (h : Walk E n k x y) : Walk E (n+1) (k+k) x y := by
  induction h with
  | nil => exact .nil _
  | @cons a b x y z e _ ih =>
    rw [show a + b + (a + b) = a + a + (b + b) by omega]
    exact .cons e.twice ih

lemma Walk.raise (h : Walk E n k x y) (j : ℕ) : Walk E (n+j) (k * 2^j) x y := by
  induction j with
  | zero => rw [Nat.pow_zero, Nat.mul_one]; exact h
  | succ j ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    exact ih.twice

/- 找到首次达到阈值的一步。左右两段各自的长度足以用于下一轮归纳。 -/
lemma Walk.split (h : Walk E n k x y) (t : ℕ) (ht : 0 < t) (hk : t ≤ k) :
    ∃ a b c u v, Walk E n a x u ∧ Hop E n b u v ∧ Walk E n c v y ∧
      a < t ∧ t ≤ a+b ∧ k = a+b+c := by
  induction h generalizing t with
  | nil => exfalso; omega
  | @cons a b x y z e w ih =>
    rcases (Nat.lt_or_ge a t).symm with hta | hat
    · exact ⟨0, a, b, x, y, .nil _, e, w, ht, by omega, by omega⟩
    · obtain ⟨i,j,k,u,v,p,q,r,h1,h2,h3⟩ := ih (t-a) (by omega) (by omega)
      exact ⟨a+i,j,k,u,v,.cons e p,q,r,by omega,by omega,by omega⟩

lemma System.down (s : System E) (h : E (n+1) x y) : E n x y :=
  s.shrink n x y y y h (s.refl _ _) (s.refl _ _)

lemma Hop.unit (h : Hop E n k x y) (hk : k = 1) : E n x y := by
  cases h with
  | link e => exact e
  | twice e => have := e.pos; exfalso; omega

lemma Hop.bound (s : System E) (j : ℕ) (h : Hop E (n+j) k x y) (hk : k < 2^(j+1)) :
    E n x y := by
  induction j generalizing k with
  | zero =>
    have hp := h.pos
    have he : k = 1 := by rw [Nat.pow_one] at hk; omega
    exact h.unit he
  | succ j ih =>
    cases h with
    | link he => exact ih (Hop.link (s.down he)) (by
        rw [Nat.pow_succ, Nat.mul_two]
        have : 0 < 2^j := Nat.pow_pos (by decide)
        omega)
    | twice he =>
      rw [Nat.pow_succ _ (j+1), Nat.mul_two] at hk
      exact ih he (by omega)

/- Frink 估计。代价严格小于 2^(-n) 的链，其两端在第 n 级已经相关。 -/
lemma Walk.bound (s : System E) (j : ℕ) (h : Walk E (n+j) k x y) (hk : k < 2^j) :
    E n x y := by
  induction j generalizing n k x y with
  | zero =>
    rw [Nat.pow_zero] at hk
    cases h with
    | nil => exact s.refl _ _
    | cons e _ => have := e.pos; exfalso; omega
  | succ j ih =>
    rw [show n + (j+1) = n+1+j by omega] at h
    rcases Nat.lt_or_ge k (2^j) with hlt | hge
    · exact s.down (ih h hlt)
    · obtain ⟨a,b,c,u,v,p,q,r,ha,hab,hs⟩ := h.split (2^j) (Nat.pow_pos (by decide)) hge
      have hb : b < 2^(j+1) := by omega
      rw [Nat.pow_succ, Nat.mul_two] at hk
      exact s.shrink _ _ _ _ _ (ih p ha) (q.bound s j hb) (ih r (by omega))

def cost (E : ℕ → A → A → Prop) (x y : A) (n k : ℕ) : Prop :=
  ∃ j m, Walk E (n+j) m x y ∧ m < k * 2^j

lemma cost_small (s : System E) (h : cost E x y n 1) : E n x y := by
  obtain ⟨j,m,w,hm⟩ := h
  rw [Nat.one_mul] at hm
  exact w.bound s j hm

lemma cost_link (h : E n x y) : cost E x y n 2 :=
  ⟨0, 1, .cons (.link h) (.nil _), by decide⟩

lemma cost_scale : cost E x y n k ↔ cost E x y (n+1) (k+k) := by
  constructor
  · rintro ⟨j,m,w,hm⟩
    refine ⟨j,m+m,?_,?_⟩
    · rw [show n+1+j = n+j+1 by omega]
      exact w.twice
    · rw [Nat.add_mul]; omega
  · rintro ⟨j,m,w,hm⟩
    refine ⟨j+1,m,?_,?_⟩
    · rw [show n+(j+1) = n+1+j by omega]
      exact w
    · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      rw [Nat.add_mul] at hm
      exact hm

lemma cost_triangle (h : cost E x y n k) (g : cost E y z n l) :
    cost E x z n (k+l) := by
  obtain ⟨i,a,p,ha⟩ := h
  obtain ⟨j,b,q,hb⟩ := g
  have p' := p.raise j
  have q' := q.raise i
  rw [Nat.add_assoc] at p' q'
  rw [Nat.add_comm j i] at q'
  refine ⟨i+j,_,p'.append q',?_⟩
  have h₁ := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (n := j) (by decide : 0 < 2))
  have h₂ := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (n := i) (by decide : 0 < 2))
  rw [Nat.mul_assoc, ← Nat.pow_add] at h₁ h₂
  rw [Nat.add_comm j i] at h₂
  rw [Nat.add_mul]
  exact Nat.add_lt_add h₁ h₂

/- 这些性质只涉及点对的关系。基的第零级可以不连通，
稍后在拓扑和上另加一个全关系作为第零级。 -/
structure BasisFor (O : Set A → Prop) (E : ℕ → A → A → Prop) : Prop where
  refl : ∀ n a, E n a a
  flip : ∀ n a b, E n a b → E n b a
  shrink : ∀ n a b c d, E (n+1) a b → E (n+1) b c → E (n+1) c d → E n a d
  sep : ∀ x y, (∀ n, E n x y) → x = y
  topology : ∀ U, O U ↔ ∀ x ∈ U, ∃ n, ∀ y, E n x y → y ∈ U

variable {O : Set A → Prop} {d : A → A → ℕ → ℕ → Prop}

lemma build (b : BasisFor O E) (total : ∀ x y, E 0 x y) : Compatible O (cost E) := by
  have s : System E := ⟨total, b.refl, b.flip, b.shrink⟩
  constructor
  · rintro x y n k ⟨j,m,_,hm⟩
    exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at hm; omega)
  · exact fun x y => ⟨2,cost_link (total x y)⟩
  · rintro x y n k l ⟨j,m,w,hm⟩ hkl
    exact ⟨j,m,w,Nat.lt_of_lt_of_le hm (Nat.mul_le_mul_right _ hkl)⟩
  · exact fun _ _ _ _ => cost_scale
  · rintro x y n k ⟨j,m,w,hm⟩
    refine ⟨j+1,m+m+1,?_,0,m+m,w.twice,?_⟩
    · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]; omega
    · rw [Nat.pow_zero, Nat.mul_one]; omega
  · exact fun x n => ⟨0,0,.nil x,by decide⟩
  · exact fun x y h => b.sep x y fun n => cost_small s (h n)
  · rintro x y n k ⟨j,m,w,hm⟩
    exact ⟨j,m,w.rev s,hm⟩
  · exact fun _ _ _ _ _ _ => cost_triangle
  · intro U
    rw [b.topology]
    constructor
    · intro h x hx
      obtain ⟨n,hn⟩ := h x hx
      exact ⟨n,fun y hy => hn y (cost_small s hy)⟩
    · intro h x hx
      obtain ⟨n,hn⟩ := h x hx
      exact ⟨n+1,fun y hy => hn y (cost_scale.mpr (cost_link hy))⟩

lemma descend (hd : Compatible O d) (j : ℕ) (h : d x y (n+j) (k * 2^j)) :
    d x y n k := by
  induction j with
  | zero => rw [Nat.pow_zero, Nat.mul_one] at h; exact h
  | succ j ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two] at h
    exact ih ((hd.scale _ _ _ _).mpr h)

lemma smaller (hd : Compatible O d) {m : ℕ} (nm : n ≤ m) (h : d x y m 1) :
    d x y n 1 := by
  induction m, nm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih ((hd.scale _ _ _ _).mpr (hd.up _ _ _ _ _ h (by decide)))

lemma ballOpen (hd : Compatible O d) (x : A) (n : ℕ) : O {y | d x y n 1} := by
  apply (hd.topology _).mpr
  intro y hy
  obtain ⟨j,m,hm,h⟩ := hd.rounded x y n 1 hy
  refine ⟨n+j,fun z hz => ?_⟩
  exact descend hd j (hd.up _ _ _ _ _ (hd.triangle _ _ _ _ _ _ h hz) hm)

/- 任意兼容距离都直接给出开覆盖列。每三个层级取一次球，
使得总计六段半径的长度仍能装入上一层的一个球。 -/
def balls (d : A → A → ℕ → ℕ → Prop) (n : ℕ) : Set (Set A) :=
  {U | ∃ x, U = {y | d x y (n*3) 1}}

lemma twoSteps (hd : Compatible O d) (h : Together (balls d n) x y) :
    d x y (n*3) 2 := by
  obtain ⟨U,⟨a,rfl⟩,hx,hy⟩ := h
  exact hd.triangle x a y _ 1 1 (hd.symm _ _ _ _ hx) hy

lemma ballTowers (hd : Compatible O d) : Towers O (balls d) := by
  constructor
  · rintro n U ⟨x,rfl⟩
    exact ballOpen hd _ _
  · exact fun n x => ⟨_,⟨x,rfl⟩,hd.diag _ _⟩
  · intro n x y z w h₁ h₂ h₃
    refine ⟨_,⟨x,rfl⟩,hd.diag _ _,?_⟩
    have h := hd.triangle _ _ _ _ _ _ (twoSteps hd h₁)
      (hd.triangle _ _ _ _ _ _ (twoSteps hd h₂) (twoSteps hd h₃))
    rw [show (n+1)*3 = n*3+3 by omega] at h
    exact descend (n := n*3) (k := 1) hd 3 (hd.up _ _ _ _ _ h (by decide))
  · intro U ho x hx
    obtain ⟨n,hn⟩ := (hd.topology U).mp ho x hx
    refine ⟨n+1,fun y hy => hn y ?_⟩
    have h := twoSteps hd hy
    rw [show (n+1)*3 = (n*3+2)+1 by omega] at h
    exact smaller hd (m := n*3+2) (by omega) ((hd.scale _ _ _ _).mpr h)

variable {I : Type} {X : I → Type} {T : ∀ i, TopologicalSpace (X i)}
  {D : (Σ i, X i) → (Σ i, X i) → ℕ → ℕ → Prop}

def restrict (D : (Σ i, X i) → (Σ i, X i) → ℕ → ℕ → Prop) (i : I) (x y : X i) :=
  D ⟨i,x⟩ ⟨i,y⟩

lemma openLocal {t : TopologicalSpace A} {U : Set A}
    (h : ∀ x ∈ U, ∃ V, t.IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ∈ U) : t.IsOpen U := by
  let S : Set (Set A) := {V | t.IsOpen V ∧ ∀ y ∈ V, y ∈ U}
  have e : ⋃₀ S = U := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨V,hv,hxv⟩ := Set.mem_sUnion.mp hx
      exact hv.2 x hxv
    · intro hx
      obtain ⟨V,hv,hxv,hs⟩ := h x hx
      exact Set.mem_sUnion.mpr ⟨V,⟨hv,hs⟩,hxv⟩
  rw [← e]
  exact t.isOpen_sUnion _ fun _ h => h.1

lemma restriction
    (hd : Compatible (SumOpen fun i => (T i).IsOpen) D) (i : I) :
    Compatible (T i).IsOpen (restrict D i) := by
  constructor
  · exact fun _ _ _ _ => hd.positive _ _ _ _
  · exact fun _ _ => hd.finite _ _
  · exact fun _ _ _ _ _ => hd.up _ _ _ _ _
  · exact fun _ _ _ _ => hd.scale _ _ _ _
  · exact fun _ _ _ _ => hd.rounded _ _ _ _
  · exact fun _ _ => hd.diag _ _
  · exact fun _ _ h => (Sigma.mk.inj (hd.sep _ _ h)).2.eq
  · exact fun _ _ _ _ => hd.symm _ _ _ _
  · exact fun _ _ _ _ _ _ => hd.triangle _ _ _ _ _ _
  · intro U
    let V : Set (Σ i, X i) := {p | ∃ x ∈ U, p = ⟨i,x⟩}
    have hv (x : X i) : (⟨i,x⟩ : Σ j, X j) ∈ V ↔ x ∈ U := by
      constructor
      · rintro ⟨y,hy,h⟩
        exact (Sigma.mk.inj h).2.eq.symm ▸ hy
      · exact fun hx => ⟨x,hx,rfl⟩
    constructor
    · intro ho x hx
      have vo : SumOpen (fun j => (T j).IsOpen) V := by
        intro j
        apply openLocal
        rintro y ⟨a,ha,he⟩
        cases he
        exact ⟨U,ho,ha,fun z hz => ⟨z,hz,rfl⟩⟩
      obtain ⟨n,hn⟩ := (hd.topology V).mp vo ⟨i,x⟩ ((hv x).mpr hx)
      exact ⟨n,fun y hy => (hv y).mp (hn ⟨i,y⟩ hy)⟩
    · intro h
      apply openLocal
      intro x hx
      obtain ⟨n,hn⟩ := h x hx
      exact ⟨_,ballOpen hd ⟨i,x⟩ n i,hd.diag _ _,hn⟩

lemma towerBasis {t : TopologicalSpace A} {C : ℕ → Set (Set A)}
    (hm : Metrizable t.IsOpen) (hc : Towers t.IsOpen C) :
    BasisFor t.IsOpen (fun n => Together (C n)) := by
  constructor
  · intro n a
    obtain ⟨U,hu,ha⟩ := hc.cover n a
    exact ⟨U,hu,ha,ha⟩
  · rintro n a b ⟨U,hu,ha,hb⟩
    exact ⟨U,hu,hb,ha⟩
  · exact hc.refine
  · intro x y h
    obtain ⟨d,hd⟩ := hm
    apply hd.sep
    intro n
    obtain ⟨j,hj⟩ := hc.basis _ (ballOpen hd x n) x (hd.diag _ _)
    exact hj y (h j)
  · intro U
    refine ⟨hc.basis U,fun h => openLocal ?_⟩
    intro x hx
    obtain ⟨n,hn⟩ := h x hx
    obtain ⟨V,hv,hxv⟩ := hc.cover n x
    exact ⟨V,hc.opened n V hv,hxv,fun y hy => hn y ⟨V,hv,hxv,hy⟩⟩

variable {R : ∀ i, ℕ → X i → X i → Prop} {O' : ∀ i, Set (X i) → Prop}

/- 从第一级起，每一步都留在同一分支。 -/
def joined (R : ∀ i, ℕ → X i → X i → Prop) : ℕ → (Σ i, X i) → (Σ i, X i) → Prop
  | 0, _, _ => True
  | n+1, p, q => ∃ (i : I) (x y : X i), p = ⟨i,x⟩ ∧ q = ⟨i,y⟩ ∧ R i n x y

lemma joinBasis (b : ∀ i, BasisFor (O' i) (R i)) : BasisFor (SumOpen O') (joined R) := by
  constructor
  · rintro (_|n) ⟨i,x⟩
    · exact True.intro
    · exact ⟨i,x,x,rfl,rfl,(b i).refl n x⟩
  · rintro (_|n) p q hpq
    · exact True.intro
    · obtain ⟨i,x,y,rfl,rfl,h⟩ := hpq
      exact ⟨i,y,x,rfl,rfl,(b i).flip n x y h⟩
  · rintro (_|n) p q r t h₁ h₂ h₃
    · exact True.intro
    · obtain ⟨i,x,y,rfl,rfl,hxy⟩ := h₁
      obtain ⟨j,u,z,he,rfl,hyz⟩ := h₂
      cases he
      obtain ⟨k,v,w,hf,rfl,hzw⟩ := h₃
      cases hf
      exact ⟨_,_,_,rfl,rfl,(b _).shrink n _ _ _ _ hxy hyz hzw⟩
  · intro p q hpq
    obtain ⟨i,x,y,rfl,rfl,_⟩ := hpq 1
    apply congrArg (Sigma.mk i)
    apply (b i).sep
    intro n
    obtain ⟨j,z,w,hg,hh,hr⟩ := hpq (n+1)
    cases hg
    cases hh
    exact hr
  · intro U
    constructor
    · rintro hu ⟨i,x⟩ hx
      obtain ⟨n,hn⟩ := ((b i).topology _).mp (hu i) x hx
      refine ⟨n+1,?_⟩
      rintro q ⟨j,y,z,hg,rfl,hr⟩
      cases hg
      exact hn z hr
    · intro hu i
      apply ((b i).topology _).mpr
      intro x hx
      obtain ⟨n,hn⟩ := hu ⟨i,x⟩ hx
      cases n with
      | zero => exact ⟨0,fun y _ => hn ⟨i,y⟩ True.intro⟩
      | succ n => exact ⟨n,fun y hy => hn ⟨i,y⟩ ⟨i,x,y,rfl,rfl,hy⟩⟩

lemma sumDistance (b : ∀ i, BasisFor (O' i) (R i)) :
    Compatible (SumOpen O') (cost (joined R)) :=
  build (joinBasis b) fun _ _ => True.intro

lemma preserves (f : A → A) (hf : ∀ n a b, E n a b → E n (f a) (f b))
    (h : cost E x y n k) : cost E (f x) (f y) n k := by
  have step : ∀ {n k a b}, Hop E n k a b → Hop E n k (f a) (f b) := by
    intro n k a b e
    induction e with
    | link he => exact .link (hf _ _ _ he)
    | twice _ ih => exact .twice ih
  have path : ∀ {n k a b}, Walk E n k a b → Walk E n k (f a) (f b) := by
    intro n k a b w
    induction w with
    | nil => exact .nil _
    | cons e _ ih => exact .cons (step e) ih
  obtain ⟨j,m,w,hm⟩ := h
  exact ⟨j,m,path w,hm⟩

lemma coverCriterion (hm : ∀ i, Metrizable (T i).IsOpen) :
    (Metrizable (SumOpen fun i => (T i).IsOpen) ↔
      ∃ C : ∀ i, ℕ → Set (Set (X i)), ∀ i, Towers (T i).IsOpen (C i)) ∧
     ∀ C : ∀ i, ℕ → Set (Set (X i)), (∀ i, Towers (T i).IsOpen (C i)) →
       ∃ d, Compatible (SumOpen fun i => (T i).IsOpen) d ∧
         ∀ f : (Σ i, X i) → (Σ i, X i),
           (∀ n x y, SameMember C n x y → SameMember C n (f x) (f y)) →
           ∀ x y n k, d x y n k → d (f x) (f y) n k := by
  have make (C : ∀ i, ℕ → Set (Set (X i))) (h : ∀ i, Towers (T i).IsOpen (C i)) :
      Compatible (SumOpen fun i => (T i).IsOpen)
        (cost (joined (fun i n => Together (C i n)))) :=
    sumDistance fun i => towerBasis (hm i) (h i)
  constructor
  · constructor
    · rintro ⟨d,hd⟩
      exact ⟨fun i => balls (restrict d i),fun i => ballTowers (restriction hd i)⟩
    · rintro ⟨C,h⟩
      exact ⟨_,make C h⟩
  · intro C h
    refine ⟨_,make C h,?_⟩
    intro f hf x y n k hxy
    refine preserves f ?_ hxy
    rintro (_|m) a b hab
    · exact True.intro
    · exact hf m a b hab

/- 离散集的单点紧化。第 n 级把 F n 的点逐个隔离，
其余点和无穷远点组成一个等价类。 -/
def outside (U : Set A) : Option A → Prop
  | none => True
  | some x => x ∉ U

def block (F : ℕ → Set A) (n : ℕ) (p q : Option A) : Prop :=
  p = q ∨ outside (F n) p ∧ outside (F n) q

variable {F : ℕ → Set A} {p q r : Option A}

lemma block_trans (h : block F n p q) (g : block F n q r) : block F n p r := by
  rcases h with rfl | ⟨hp,hq⟩
  · exact g
  rcases g with rfl | ⟨_,hr⟩
  · exact Or.inr ⟨hp,hq⟩
  · exact Or.inr ⟨hp,hr⟩

lemma block_down (hf : Exhausts F) (h : block F (n+1) p q) : block F n p q := by
  have drop (u : Option A) : outside (F (n+1)) u → outside (F n) u := by
    cases u with
    | none => exact id
    | some x => exact fun h hx => h (hf.2.1 n x hx)
  rcases h with e | ⟨hp,hq⟩
  · exact Or.inl e
  · exact Or.inr ⟨drop p hp, drop q hq⟩

lemma containsList (hf : Exhausts F) (l : List A) : ∃ n, ∀ x ∈ l, x ∈ F n := by
  have inc {x : A} {a b : ℕ} (hab : a ≤ b) (hx : x ∈ F a) : x ∈ F b := by
    induction b, hab using Nat.le_induction with
    | base => exact hx
    | succ n _ ih => exact hf.2.1 n _ ih
  induction l with
  | nil => exact ⟨0,fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons x l ih =>
    obtain ⟨i,hi⟩ := hf.2.2 x
    obtain ⟨j,hj⟩ := ih
    refine ⟨i+j,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact inc (by omega) hi
    · exact inc (by omega) (hj y h)

lemma plusBasis (em : ∀ P : Prop, P ∨ ¬P) (hf : Exhausts F) :
    BasisFor PlusOpen (block F) := by
  constructor
  · exact fun _ _ => Or.inl rfl
  · intro n p q h
    exact h.elim (fun e => Or.inl e.symm) (fun h => Or.inr h.symm)
  · intro n p q r t h g k
    exact block_down hf (block_trans h (block_trans g k))
  · intro p q h
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some y =>
        obtain ⟨n,hn⟩ := hf.2.2 y
        exact (h n).elim id (fun h => (h.2 hn).elim)
    | some x =>
      obtain ⟨n,hn⟩ := hf.2.2 x
      exact (h n).elim id (fun h => (h.1 hn).elim)
  · intro U
    constructor
    · intro hu a ha
      cases a with
      | some x =>
        obtain ⟨n,hn⟩ := hf.2.2 x
        refine ⟨n,fun b hb => ?_⟩
        rcases hb with rfl | ⟨h,_⟩
        · exact ha
        · exact (h hn).elim
      | none =>
        obtain ⟨l,hl⟩ := hu ha
        obtain ⟨n,hn⟩ := containsList hf l
        refine ⟨n,?_⟩
        rintro (_|x) h
        · exact ha
        · rcases em (some x ∈ U) with hx | hx
          · exact hx
          · rcases h with he | ⟨_,h⟩
            · cases he
            · exact (h (hn x (hl x hx))).elim
    · intro h hn
      obtain ⟨n,hh⟩ := h none hn
      obtain ⟨l,hl⟩ := hf.1 n
      refine ⟨l,fun x hx => ?_⟩
      rcases em (x ∈ F n) with hy | hy
      · exact hl x hy
      · exact (hx (hh (some x) (Or.inr ⟨True.intro,hy⟩))).elim

lemma countExhaust (em : ∀ P : Prop, P ∨ ¬P) (f : A → ℕ) (hf : Function.Injective f) :
    Exhausts (fun n => {x | f x < n}) := by
  constructor
  · intro n
    induction n with
    | zero => exact ⟨[],fun x hx => (Nat.not_lt_zero _ hx).elim⟩
    | succ n ih =>
      obtain ⟨l,hl⟩ := ih
      rcases em (∃ x, f x = n) with ⟨x,hx⟩ | h
      · refine ⟨x::l,fun y hy => List.mem_cons.mpr ?_⟩
        change f y < n + 1 at hy
        rcases Nat.lt_or_ge (f y) n with hlt | hge
        · exact Or.inr (hl y hlt)
        · exact Or.inl (hf (by omega))
      · refine ⟨l,fun x hx => hl x ?_⟩
        change f x < n + 1 at hx
        have : f x ≠ n := fun e => h ⟨x,e⟩
        change f x < n
        omega
  · exact ⟨fun _ _ h => Nat.lt_succ_of_lt h, fun x => ⟨f x + 1,Nat.lt_succ_self _⟩⟩

lemma plusMetric (em : ∀ P : Prop, P ∨ ¬P) (h : ∃ f : A → ℕ, Function.Injective f) :
    Metrizable (PlusOpen (S := A)) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨_,build (plusBasis em (countExhaust em f hf)) ?_⟩
  have allOut (a : Option A) : outside {x | f x < 0} a := by
    cases a with
    | none => exact True.intro
    | some x => exact Nat.not_lt_zero _
  exact fun a b => Or.inr ⟨allOut a,allOut b⟩

variable {S : I → Type}
  {δ : (Σ i, Option (S i)) → (Σ i, Option (S i)) → ℕ → ℕ → Prop}

/- 直接取无穷远点各个球的补集。这给出同时的有限穷尽，
并不需要为各个分支分别选单射或选度量。 -/
def missed (δ : (Σ i, Option (S i)) → (Σ i, Option (S i)) → ℕ → ℕ → Prop)
    (i : I) (n : ℕ) : Set (S i) := {x | ¬ δ ⟨i,none⟩ ⟨i,some x⟩ n 1}

lemma extract (em : ∀ P : Prop, P ∨ ¬P)
    (hd : Compatible (SumOpen (X := fun i => Option (S i)) fun _ => PlusOpen) δ)
    (i : I) : Exhausts (missed δ i) := by
  refine ⟨?_,?_,?_⟩
  · intro n
    exact ballOpen hd ⟨i,none⟩ n i (hd.diag _ _)
  · exact fun n x hx h => hx (smaller hd (Nat.le_succ n) h)
  · intro x
    rcases em (∃ n, x ∈ missed δ i n) with h | h
    · exact h
    · have e : (⟨i,none⟩ : Σ i, Option (S i)) = ⟨i,some x⟩ := by
        apply hd.sep
        intro n
        rcases em (δ ⟨i,none⟩ ⟨i,some x⟩ n 1) with hn | hn
        · exact hn
        · exact (h ⟨n,hn⟩).elim
      cases e

lemma compactCriterion (em : ∀ P : Prop, P ∨ ¬P) :
    Metrizable (SumOpen (X := fun i => Option (S i)) fun _ => PlusOpen) ↔
      ∃ F : ∀ i, ℕ → Set (S i), ∀ i, Exhausts (F i) := by
  constructor
  · rintro ⟨δ,hd⟩
    exact ⟨missed δ,extract em hd⟩
  · rintro ⟨F,hf⟩
    exact ⟨cost (joined fun i => block (F i)),sumDistance fun i => plusBasis em (hf i)⟩

/- 对同一个模型的所有副本，同时考虑全部同胚。 -/
section Copies

variable {B M : Type} {s : TopologicalSpace A} {u : TopologicalSpace B}
    {t : TopologicalSpace M} {C : ℕ → Set (Set M)}

lemma copyComp {f : A ≃ B} {g : B ≃ M} (hf : IsCopy s u f) (hg : IsCopy u t g) :
    IsCopy s t (f.trans g) :=
  fun U => (hg U).trans (hf _)

lemma copyInv {f : A ≃ B} (hf : IsCopy s u f) : IsCopy u s f.symm := by
  intro U
  rw [hf]
  have e : {x | f.symm (f x) ∈ U} = U := by
    apply Set.ext
    intro x
    change f.symm (f x) ∈ U ↔ x ∈ U
    rw [f.symm_apply_apply]
  change s.IsOpen U ↔ s.IsOpen {x | f.symm (f x) ∈ U}
  rw [e]

def common (s : TopologicalSpace A) (t : TopologicalSpace M)
    (C : ℕ → Set (Set M)) (n : ℕ) (x y : A) : Prop :=
  ∀ f : A ≃ M, IsCopy s t f → Together (C n) (f x) (f y)

lemma commonBasis (hm : Metrizable t.IsOpen) (ec : EquicontinuousAction t)
    (hc : Towers t.IsOpen C) (h : ∃ f : A ≃ M, IsCopy s t f) :
    BasisFor s.IsOpen (common s t C) := by
  obtain ⟨f,hf⟩ := h
  have b := towerBasis hm hc
  constructor
  · exact fun _ _ g _ => b.refl _ _
  · exact fun _ _ _ h g hg => b.flip _ _ _ (h g hg)
  · exact fun _ _ _ _ _ h₁ h₂ h₃ g hg =>
      hc.refine _ _ _ _ _ (h₁ g hg) (h₂ g hg) (h₃ g hg)
  · exact fun x y hxy => f.injective (b.sep _ _ fun n => hxy n f hf)
  · intro U
    constructor
    · intro hu x hx
      have ho := (copyInv hf U).mp hu
      obtain ⟨n,hn⟩ := hc.basis _ ho (f x) (show f.symm (f x) ∈ U by
        rw [f.symm_apply_apply]; exact hx)
      refine ⟨n,fun y hy => ?_⟩
      have h : f.symm (f y) ∈ U := hn (f y) (hy f hf)
      rw [f.symm_apply_apply] at h
      exact h
    · intro h
      apply openLocal
      intro x hx
      obtain ⟨n,hn⟩ := h x hx
      obtain ⟨W,hw,hxw,hW⟩ := ec (C n) (hc.opened n) (hc.cover n) (f x)
      refine ⟨_,(hf W).mp hw,hxw,fun y hy => hn y ?_⟩
      intro g hg
      have r := hW (f y) hy (f.symm.trans g) (copyComp (copyInv hf) hg)
      change Together (C n) (g (f.symm (f x))) (g (f.symm (f y))) at r
      rw [f.symm_apply_apply, f.symm_apply_apply] at r
      exact r

variable {i j : I} {f : X i → X j}

/- 总代价小于 1 的链无法换分支，因此能逐步沿分支映射搬运。
代价达到 1 时，可直接用第零级的一步。 -/
lemma hopWithin (hf : ∀ n a b, R i n a b → R j n (f a) (f b))
    {p q : Σ i, X i} (h : Hop (joined R) n k p q) (hk : k < 2^n)
    (a : X i) (ha : p = ⟨i,a⟩) :
    ∃ b, q = ⟨i,b⟩ ∧ Hop (joined R) n k ⟨j,f a⟩ ⟨j,f b⟩ := by
  induction h with
  | @link n p q he =>
    cases n with
    | zero => exact (Nat.lt_irrefl 1 hk).elim
    | succ n =>
      subst p
      obtain ⟨l,x,y,e,rfl,hxy⟩ := he
      cases e
      exact ⟨y,rfl,.link ⟨j,_,_,rfl,rfl,hf n _ _ hxy⟩⟩
  | @twice n k p q _ ih =>
    rw [Nat.pow_succ, Nat.mul_two] at hk
    obtain ⟨b,hb,e⟩ := ih (by omega) ha
    exact ⟨b,hb,e.twice⟩

lemma walkWithin (hf : ∀ n a b, R i n a b → R j n (f a) (f b))
    {p q : Σ i, X i} (h : Walk (joined R) n k p q) (hk : k < 2^n)
    (a : X i) (ha : p = ⟨i,a⟩) :
    ∃ b, q = ⟨i,b⟩ ∧ Walk (joined R) n k ⟨j,f a⟩ ⟨j,f b⟩ := by
  induction h generalizing a with
  | nil => exact ⟨a,ha,.nil _⟩
  | cons e _ ih =>
    obtain ⟨b,hb,h₁⟩ := hopWithin hf e (by omega) a ha
    obtain ⟨c,hc,h₂⟩ := ih (by omega) b hb
    exact ⟨c,hc,.cons h₁ h₂⟩

lemma moveCost (hf : ∀ n a b, R i n a b → R j n (f a) (f b)) {a b : X i}
    (h : cost (joined R) ⟨i,a⟩ ⟨i,b⟩ n k) :
    cost (joined R) ⟨j,f a⟩ ⟨j,f b⟩ n k := by
  obtain ⟨l,m,w,hm⟩ := h
  rcases Nat.lt_or_ge m (2^(n+l)) with hlt | hge
  · obtain ⟨c,hc,g⟩ := walkWithin hf w hlt a rfl
    cases hc
    exact ⟨l,m,g,hm⟩
  · have edge : Walk (joined R) 0 1 ⟨j,f a⟩ ⟨j,f b⟩ :=
      .cons (.link True.intro) (.nil _)
    have g := edge.raise (n+l)
    rw [Nat.zero_add, Nat.one_mul] at g
    exact ⟨l,_,g,Nat.lt_of_le_of_lt hge hm⟩

lemma moveCopy {g : X i ≃ X j} (hg : IsCopy (T i) (T j) g) {a b : X i}
    (h : cost (joined fun i => common (T i) t C) ⟨i,a⟩ ⟨i,b⟩ n k) :
    cost (joined fun i => common (T i) t C) ⟨j,g a⟩ ⟨j,g b⟩ n k :=
  moveCost (f := g) (fun _ _ _ hab e he => hab (g.trans e) (copyComp hg he)) h

lemma copies (hm : Metrizable t.IsOpen) (ec : EquicontinuousAction t)
    (hc : ∀ i, ∃ f : X i ≃ M, IsCopy (T i) t f) :
    ∃ d, Compatible (SumOpen fun i => (T i).IsOpen) d ∧
      ∀ (i j : I) (f : X i ≃ X j), IsCopy (T i) (T j) f →
        ∀ x y n k, d ⟨i,x⟩ ⟨i,y⟩ n k ↔ d ⟨j,f x⟩ ⟨j,f y⟩ n k := by
  obtain ⟨d,hd⟩ := hm
  have b := fun i => commonBasis ⟨d,hd⟩ ec (ballTowers hd) (hc i)
  refine ⟨_,sumDistance b,?_⟩
  intro i j f hf x y n k
  refine ⟨moveCopy hf,fun h => ?_⟩
  have r := moveCopy (copyInv hf) h
  rw [f.symm_apply_apply, f.symm_apply_apply] at r
  exact r

end Copies
end SumMetrization

open SumMetrization

theorem OMA.solution : type_of% @OMA.S_mo_107785_c2.main := by
  refine ⟨fun _ _ _ hm => coverCriterion hm,?_,?_⟩
  · exact fun _ _ hm ec _ _ _ hc => copies hm ec hc
  · exact fun em _ _ h => ⟨fun i => plusMetric em (h i),compactCriterion em⟩
