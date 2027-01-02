import OMAStatements.S_mo_469474_c2

open Finset OMA.S_mo_469474_c2
noncomputable section
namespace FourParity

abbrev Q := ℤ × ℤ × ℤ × ℤ

def rect (p : ℤ) : Finset Q :=
  (Icc (1,1,1,1) (p,p,p,p)).filter fun (a,b,c,d) => a*b+c*d = p

@[simp] lemma memR {p a b c d : ℤ} :
    (a,b,c,d) ∈ rect p ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a*b+c*d = p := by
  simp only [rect, mem_filter, mem_Icc, Prod.mk_le_mk]
  constructor
  · rintro ⟨⟨h,_⟩,e⟩
    exact ⟨by omega, by omega, by omega, by omega, e⟩
  rintro ⟨ha,hb,hc,hd,e⟩
  exact ⟨⟨by repeat' first | constructor | omega, by repeat' first | constructor | nlinarith⟩, e⟩

/- C 和 D 分别是 πx/2 的余弦和正弦，在整数上只取 0、1 和 -1。 -/
def C (x : ℤ) : ℤ := if x%4 = 0 then 1 else if x%4 = 2 then -1 else 0
def D (x : ℤ) : ℤ := if x%4 = 1 then 1 else if x%4 = 3 then -1 else 0

lemma cneg (x y : ℤ) : C (x-y) = C (y-x) := by
  unfold C
  split_ifs <;> omega

lemma trig (x y : ℤ) : C (x-y) - C (x+y) = 2 * (D x * D y) := by
  have h : ∀ i j : Fin 4, C ((i.val : ℤ)-j.val) - C ((i.val : ℤ)+j.val) =
      2 * (D i.val * D j.val) := by decide
  have hx : (x%4).toNat < 4 := by omega
  have hy : (y%4).toNat < 4 := by omega
  specialize h ⟨_,hx⟩ ⟨_,hy⟩
  have c : ∀ a b, a%4 = b%4 → C a = C b := by intros a b e; simp [C,e]
  have d : ∀ a b, a%4 = b%4 → D a = D b := by intros a b e; simp [D,e]
  rw [c (x-y) (↑(x%4).toNat - ↑(y%4).toNat) (by omega),
      c (x+y) (↑(x%4).toNat + ↑(y%4).toNat) (by omega),
      d x (↑(x%4).toNat) (by omega), d y (↑(y%4).toNat) (by omega)]
  exact h

def G : Q → ℤ | (a,_,c,_) => C a + C c + C (a-c)
def F : Q → ℤ | (a,_,c,_) => C a + C c + C (a+c)
def W : Q → ℤ | (a,_,c,_) => D a * D c
def flipR : Q → Q | (a,b,c,d) => (c,d,a,b)

lemma halves {α : Type} (s : Finset α) (f : α → ℤ) (k : α → ℤ) (j : α → α)
    (hj : ∀ t ∈ s, j t ∈ s ∧ j (j t) = t ∧ k (j t) = -k t ∧ f (j t) = f t) :
    ∑ t ∈ s, f t = (∑ t ∈ s with k t = 0, f t) + 2 * ∑ t ∈ s with 0 < k t, f t := by
  have h : (∑ t ∈ s with k t < 0, f t) = ∑ t ∈ s with 0 < k t, f t := by
    refine sum_nbij' j j ?_ ?_ ?_ ?_ ?_
    all_goals
      intro t ht
      obtain ⟨hm,hk⟩ := mem_filter.mp ht
      obtain ⟨m,i,l,e⟩ := hj t hm
      simp only [mem_filter, m, i, l, e, true_and] <;> omega
  have a := sum_filter_add_sum_filter_not s (fun t => k t = 0) f
  have b := sum_filter_add_sum_filter_not (s.filter fun t => ¬ k t = 0) (fun t => k t < 0) f
  have e : (fun t => (¬ k t = 0) ∧ k t < 0) = fun t => k t < 0 := by
    funext t; apply propext; omega
  have g : (fun t => (¬ k t = 0) ∧ ¬ k t < 0) = fun t => 0 < k t := by
    funext t; apply propext; omega
  simp only [filter_filter, e, g] at b
  linarith

lemma flip_mem {p : ℤ} (t : Q) (ht : t ∈ rect p) : flipR t ∈ rect p := by
  rcases t with ⟨a,b,c,d⟩
  simp only [flipR,memR] at *
  exact ⟨ht.2.2.1,ht.2.2.2.1,ht.1,ht.2.1, by rw [add_comm, ht.2.2.2.2]⟩

/- 对 ab+cd=p 的正整数解，G-F = 2 D(a)D(c)。
   在 a>c 与 b<d 之间做减法换元，交换两个矩形可处理另一半。
   因为 p 是素数，边界 a=c 和 b=d 分别迫使 a=c=1 和 b=d=1。
   两条边界的贡献分别为 p-1 和 -2，故 2∑W = p+1。 -/
lemma interior (p : ℤ) :
    (∑ t ∈ rect p with 0 < t.1 - t.2.2.1, G t) =
      ∑ t ∈ rect p with 0 < t.2.2.2 - t.2.1, F t := by
  refine sum_nbij' (fun (a,b,c,d) => (a-c,b,c,d+b))
    (fun (a,b,c,d) => (a+c,b,c,d-b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c,d⟩ h
    simp only [mem_filter,memR] at *
    obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
    exact ⟨⟨l,hb,hc,by omega,by linarith⟩,by omega⟩
  · rintro ⟨a,b,c,d⟩ h
    simp only [mem_filter,memR] at *
    obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
    exact ⟨⟨by omega,hb,hc,l,by linarith⟩,by omega⟩
  · rintro ⟨a,b,c,d⟩ _; simp
  · rintro ⟨a,b,c,d⟩ _; simp
  · rintro ⟨a,b,c,d⟩ _; simp only [G,F,sub_add_cancel]; ring

lemma factor {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : 0 < a) (hb : 1 < b)
    (e : a*b = p) : a = 1 := by
  have h : a.toNat * b.toNat = p := by
    rw [← Int.toNat_mul ha.le (by omega), e, Int.toNat_natCast]
  have d := (Nat.dvd_prime hp).mp (show a.toNat ∣ p from ⟨b.toNat,h.symm⟩)
  rcases d with d|d
  · omega
  · have := Nat.mul_lt_mul_of_pos_left (show 1 < b.toNat by omega) (show 0 < a.toNat by omega)
    omega

lemma boundaryC (p : ℤ) (hp : p % 16 = 7) (l : 1 < p) : ∑ a ∈ Ico 1 p, C a = -1 := by
  have e : (∑ a ∈ Ico 1 p, C a) = (∑ a ∈ Ico 1 p, if a = p-1 then -1 else (0:ℤ)) := by
    have aux : (∑ a ∈ Ico 1 p, C a) =
        ∑ a ∈ Ico 1 p, ((if a = p-1 then -2 else 0) - C (if a = p-1 then a else p-1-a)) := by
      apply sum_congr rfl
      intro a ha
      unfold C
      split_ifs <;> omega
    have b : (∑ a ∈ Ico 1 p, C (if a = p-1 then a else p-1-a)) = ∑ a ∈ Ico 1 p, C a := by
      let j := fun a : ℤ => if a = p-1 then a else p-1-a
      refine sum_nbij' j j ?_ ?_ ?_ ?_ (by intros; rfl)
      all_goals intro a ha; simp only [j,mem_Ico] at *; split_ifs <;> omega
    rw [sum_sub_distrib,b,sum_ite_eq',if_pos (show p-1 ∈ Ico 1 p by simp;omega)] at aux
    rw [sum_ite_eq',if_pos (show p-1 ∈ Ico 1 p by simp;omega)]
    omega
  rw [e,sum_ite_eq',if_pos (show p-1 ∈ Ico 1 p by simp;omega)]

lemma boundaryG {p : ℕ} (hp : p.Prime) :
    (∑ t ∈ rect p with t.1 - t.2.2.1 = 0, G t) = (p:ℤ)-1 := by
  have h : (∑ t ∈ rect p with t.1 - t.2.2.1 = 0, G t) =
      ∑ _ ∈ Ico 1 (p : ℤ), (1 : ℤ) := by
    refine sum_nbij' (fun t => t.2.1) (fun x => (1,x,1,(p:ℤ)-x)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b,c,d⟩ h
      simp only [mem_filter,memR,mem_Ico] at *
      obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
      have ac : a = c := by omega
      subst c
      have := factor hp ha (show 1 < b+d by omega) (by linarith)
      subst a
      omega
    · intro x hx
      simp only [mem_filter,memR,mem_Ico,one_mul] at *
      omega
    · rintro ⟨a,b,c,d⟩ h
      simp only [mem_filter,memR,Prod.mk.injEq] at *
      obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
      have ac : a = c := by omega
      subst c
      have := factor hp ha (show 1 < b+d by omega) (by linarith)
      subst a
      simp [show (p:ℤ)-b = d by linarith]
    · intros; rfl
    · rintro ⟨a,b,c,d⟩ h
      simp only [mem_filter,memR] at *
      obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
      have ac : a = c := by omega
      subst c
      have := factor hp ha (show 1 < b+d by omega) (by linarith)
      subst a
      norm_num [G,C]
  rw [h,sum_const,Int.card_Ico]
  have := hp.two_le
  simp only [nsmul_eq_mul,mul_one]
  omega

lemma boundaryF {p : ℕ} (hp : p.Prime) (hm : (p:ℤ)%16 = 7) :
    (∑ t ∈ rect p with t.2.2.2 - t.2.1 = 0, F t) = -2 := by
  have h : (∑ t ∈ rect p with t.2.2.2 - t.2.1 = 0, F t) =
      ∑ x ∈ Ico 1 (p : ℤ), (C x + C (p-x)) := by
    refine sum_nbij' (fun t => t.1) (fun x => (x,1,(p:ℤ)-x,1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b,c,d⟩ h
      simp only [mem_filter,memR,mem_Ico] at *
      obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
      have bd : b = d := by omega
      subst d
      have := factor hp hb (show 1 < a+c by omega) (by linarith)
      subst b
      omega
    · intro x hx
      simp only [mem_filter,memR,mem_Ico,mul_one] at *
      omega
    · rintro ⟨a,b,c,d⟩ h
      simp only [mem_filter,memR,Prod.mk.injEq] at *
      obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
      have bd : b = d := by omega
      subst d
      have := factor hp hb (show 1 < a+c by omega) (by linarith)
      subst b
      simp [show (p:ℤ)-a = c by linarith]
    · intros; rfl
    · rintro ⟨a,b,c,d⟩ h
      simp only [mem_filter,memR,F] at *
      obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
      have bd : b = d := by omega
      subst d
      have := factor hp hb (show 1 < a+c by omega) (by linarith)
      subst b
      rw [show (p:ℤ)-a=c by omega, show a+c=(p:ℤ) by omega,
        show C (p:ℤ) = 0 by unfold C; split_ifs <;> omega, add_zero]
  have r : (∑ a ∈ Ico 1 (p:ℤ), C a) = ∑ a ∈ Ico 1 (p:ℤ), C (p-a) := by
    refine sum_nbij' ((p:ℤ)-·) ((p:ℤ)-·) ?_ ?_ ?_ ?_ ?_
    all_goals intro a ha; simp only [mem_Ico, sub_sub_cancel] at * <;> omega
  rw [h,sum_add_distrib,← r,boundaryC p hm (by omega)]
  norm_num

lemma signed {p : ℕ} (hp : p.Prime) (hm : (p:ℤ)%16 = 7) :
    2 * ∑ t ∈ rect p, W t = (p:ℤ)+1 := by
  have g := halves (rect p) G (fun t => t.1 - t.2.2.1) flipR (by
    rintro ⟨a,b,c,d⟩ h
    refine ⟨flip_mem _ h,rfl,by dsimp [flipR]; ring,?_⟩
    simp only [G,flipR,cneg c a]; ring)
  have f := halves (rect p) F (fun t => t.2.2.2 - t.2.1) flipR (by
    rintro ⟨a,b,c,d⟩ h
    refine ⟨flip_mem _ h,rfl,by dsimp [flipR]; ring,?_⟩
    simp only [F,flipR,add_comm c a]; ring)
  rw [boundaryG hp,interior] at g
  rw [boundaryF hp hm] at f
  rw [mul_sum]
  calc
    _ = ∑ t ∈ rect p, (G t - F t) := by
      apply sum_congr rfl
      rintro ⟨a,b,c,d⟩ _
      simp only [G,F,W]
      linarith [trig a c]
    _ = _ := by rw [sum_sub_distrib]; linarith

/- W 非零时 a,c 为奇数，交换两个矩形后可只数 d 为偶数的一半。
   将 d 写成 2d 后，交换同一矩形的两个因子，消去乘积为 3 mod 4 的项。 -/
def halfR (p : ℤ) : Finset Q :=
  (Icc (1,1,1,1) (p,p,p,p)).filter fun (a,b,c,d) => a*b+2*(c*d) = p

@[simp] lemma memH {p a b c d : ℤ} :
    (a,b,c,d) ∈ halfR p ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a*b+2*(c*d) = p := by
  simp only [halfR, mem_filter, mem_Icc, Prod.mk_le_mk]
  constructor
  · rintro ⟨⟨h,_⟩,e⟩
    exact ⟨by omega, by omega, by omega, by omega, e⟩
  rintro ⟨ha,hb,hc,hd,e⟩
  exact ⟨⟨by repeat' first | constructor | omega, by repeat' first | constructor | nlinarith⟩, e⟩

lemma odd_left {a b : ℤ} (h : a*b%2=1) : a%2=1 := by
  rw [Int.mul_emod] at h
  by_contra hn
  rw [show a%2=0 by omega,zero_mul] at h
  norm_num at h

lemma orientation (p : ℤ) (hm : p%16 = 7) :
    (∑ t ∈ rect p, W t) = 2 * ∑ t ∈ halfR p, W t := by
  have h := halves (rect p) W (fun t => t.2.1%2 - t.2.2.2%2) flipR (by
    rintro ⟨a,b,c,d⟩ ht
    refine ⟨flip_mem _ ht,rfl,by dsimp [flipR]; ring,?_⟩
    simp [flipR,W,mul_comm])
  have z : (∑ t ∈ rect p with t.2.1%2 - t.2.2.2%2 = 0, W t) = 0 := by
    apply sum_eq_zero
    rintro ⟨a,b,c,d⟩ ht
    simp only [mem_filter,memR,W] at *
    obtain ⟨⟨_,_,_,_,e⟩,l⟩ := ht
    have m : (a*b+c*d)%2=1 := by omega
    rw [Int.add_emod, Int.mul_emod a b, Int.mul_emod c d] at m
    by_cases ha : a%2=0
    · rw [show D a=0 by unfold D; split_ifs <;> omega, zero_mul]
    by_cases hc : c%2=0
    · rw [show D c=0 by unfold D; split_ifs <;> omega, mul_zero]
    rw [show a%2=1 by omega, show c%2=1 by omega, one_mul, one_mul] at m
    omega
  rw [h,z,zero_add]
  congr 1
  refine sum_nbij' (fun (a,b,c,d) => (a,b,c,d/2)) (fun (a,b,c,d) => (a,b,c,2*d))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c,d⟩ h
    simp only [mem_filter,memR,memH] at *
    obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
    refine ⟨ha,hb,hc,by omega,?_⟩
    rw [mul_left_comm 2 c,show 2*(d/2) = d by omega,e]
  · rintro ⟨a,b,c,d⟩ h
    simp only [mem_filter,memR,memH] at *
    obtain ⟨ha,hb,hc,hd,e⟩ := h
    have := odd_left (show b*a%2=1 by rw [mul_comm b a]; omega)
    exact ⟨⟨ha,hb,hc,by omega,by linarith⟩,by omega⟩
  · rintro ⟨a,b,c,d⟩ h
    have l := (mem_filter.mp h).2
    dsimp at l
    simp [show 2*(d/2)=d by omega]
  · rintro ⟨a,b,c,d⟩ h
    simp [show 2*d/2=d by omega]
  · rintro ⟨a,b,c,d⟩ _; rfl

lemma unitD {a b : ℤ} (h : a*b%4=1) :
    a%4=b%4 ∧ D a = D b ∧ (D a = 1 ∨ D a = -1) := by
  have ha : a%4=1 ∨ a%4=3 := by have := odd_left (show a*b%2=1 by omega); omega
  have hb : b%4=1 ∨ b%4=3 := by have := odd_left (show b*a%2=1 by rw [mul_comm]; omega); omega
  rw [Int.mul_emod] at h
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> norm_num [ha,hb] at h <;> norm_num [D,ha,hb]

lemma oppD {a b : ℤ} (h : a*b%4=3) : D b = -D a := by
  have ha : a%4=1 ∨ a%4=3 := by have := odd_left (show a*b%2=1 by omega); omega
  have hb : b%4=1 ∨ b%4=3 := by have := odd_left (show b*a%2=1 by rw [mul_comm]; omega); omega
  rw [Int.mul_emod] at h
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> norm_num [ha,hb] at h <;> norm_num [D,ha,hb]

def good : Q → Prop | (a,b,c,d) => a*b%4=1 ∧ c*d%4=1
instance : DecidablePred good := fun ⟨_,_,_,_⟩ => by unfold good; infer_instance

def clean (p : ℤ) := (halfR p).filter good

@[simp] lemma memL {p a b c d : ℤ} :
    (a,b,c,d) ∈ clean p ↔ (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a*b+2*(c*d) = p) ∧
      a*b%4=1 ∧ c*d%4=1 := by simp only [clean,mem_filter,memH,good]

def cancel : Q → Q
  | (a,b,c,d) => if a*b%4=1 then (a,b,d,c) else (b,a,c,d)

lemma reduceW (p : ℤ) (hm : p%16 = 7) :
    (∑ t ∈ halfR p, W t) = ∑ t ∈ clean p, W t := by
  let s := (halfR p).filter (fun t => ¬ good t)
  have h : ∀ t ∈ s, cancel t ∈ s ∧ cancel (cancel t) = t ∧ W (cancel t) = -W t := by
    rintro ⟨a,b,c,d⟩ h
    unfold s at h ⊢
    rw [mem_filter,memH] at h
    simp only [good] at h
    obtain ⟨⟨ha,hb,hc,hd,e⟩,l⟩ := h
    by_cases u : a*b%4=1
    · have v : c*d%4=3 := by omega
      simp only [cancel,if_pos u,mem_filter,memH,W,mul_comm d c,oppD v,mul_neg]
      exact ⟨⟨⟨ha,hb,hd,hc,e⟩,by simp only [good,mul_comm d c]; exact l⟩,by trivial,by trivial⟩
    · have v : a*b%4=3 := by omega
      simp only [cancel,if_neg u,mem_filter,memH,W,mul_comm b a,oppD v,neg_mul]
      exact ⟨⟨⟨hb,ha,hc,hd,e⟩,by simp only [good,mul_comm b a]; exact l⟩,by trivial,by trivial⟩
  have eq : (∑ t ∈ s, W t) = ∑ t ∈ s, -W t := by
    refine sum_nbij' cancel cancel (fun t ht => (h t ht).1) (fun t ht => (h t ht).1)
      (fun t ht => (h t ht).2.1) (fun t ht => (h t ht).2.1) ?_
    intro t ht
    rw [(h t ht).2.2,neg_neg]
  rw [sum_neg_distrib] at eq
  have := sum_filter_add_sum_filter_not (halfR p) good W
  change (∑ t ∈ clean p, W t) + (∑ t ∈ s, W t) = _ at this
  linarith

lemma sq8 (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [sq,Int.mul_emod]
  have h := Int.emod_nonneg x (show (8:ℤ) ≠ 0 by decide)
  have k := Int.emod_lt_of_pos x (show (0:ℤ)<8 by decide)
  interval_cases x%8 <;> decide

def smallR (p : ℤ) := (clean p).filter (fun t => 0 < t.2.1-t.1)
def diagonal (p : ℤ) := (smallR p).filter (fun t => t.2.2.1-t.2.2.2 = 0)

lemma sign_sum (s : Finset Q) (h : ∀ t ∈ s, W t = 1 ∨ W t = -1) :
    (∑ t ∈ s, W t)%2 = (s.card:ℤ)%2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha]
    specialize ih (fun t ht => h t (mem_insert_of_mem ht))
    rcases h a (mem_insert_self _ _) with h|h <;> omega

/- 剩下 ab ≡ cd ≡ 1 (mod 4)。此时 ab ≡ 5 (mod 8)，所以 a ≠ b。
   限制到 a < b 后，带符号总和为 (p+1)/8，是奇数。
   再交换 c,d，只留下 c=d 的对角线。 -/
lemma odd_diagonal {p : ℕ} (hp : p.Prime) (hm : (p:ℤ)%16 = 7) :
    Odd (diagonal p).card := by
  have w := signed hp hm
  rw [orientation p hm,reduceW p hm] at w
  have u := halves (clean p) W (fun t => t.2.1 - t.1) (fun (a,b,c,d) => (b,a,c,d)) (by
    rintro ⟨a,b,c,d⟩ ht
    rw [memL] at ht
    obtain ⟨⟨ha,hb,hc,hd,e⟩,f,g⟩ := ht
    refine ⟨?_,rfl,by ring,?_⟩
    · rw [memL,mul_comm b a]; exact ⟨⟨hb,ha,hc,hd,e⟩,f,g⟩
    · simp only [W,(unitD f).2.1])
  have z : (∑ t ∈ clean p with t.2.1 - t.1 = 0, W t) = 0 := by
    apply sum_eq_zero
    rintro ⟨a,b,c,d⟩ ht
    simp only [mem_filter,memL] at ht
    obtain ⟨⟨⟨_,_,_,_,e⟩,_,g⟩,l⟩ := ht
    have ba : b = a := by omega
    subst b
    rw [← sq] at e
    have := sq8 a
    omega
  rw [z,zero_add] at u
  change (∑ t ∈ clean p, W t) = 2 * ∑ t ∈ smallR p, W t at u
  have v := halves (smallR p) W (fun t => t.2.2.1-t.2.2.2) (fun (a,b,c,d) => (a,b,d,c)) (by
    rintro ⟨a,b,c,d⟩ ht
    simp only [smallR,mem_filter,memL] at ht
    obtain ⟨⟨⟨ha,hb,hc,hd,e⟩,f,g⟩,l⟩ := ht
    refine ⟨?_,rfl,by ring,?_⟩
    · simp only [smallR,mem_filter,memL,mul_comm d c]
      exact ⟨⟨⟨ha,hb,hd,hc,e⟩,f,g⟩,l⟩
    · simp only [W,(unitD g).2.1])
  have s := sign_sum (diagonal p) (by
    rintro ⟨a,b,c,d⟩ ht
    simp only [diagonal,smallR,mem_filter,memL] at ht
    obtain ⟨⟨⟨_,f,g⟩,_⟩,_⟩ := ht
    rcases (unitD f).2.2 with h|h <;> rcases (unitD g).2.2 with k|k <;> norm_num [W,h,k])
  unfold diagonal at s ⊢
  rw [Nat.odd_iff]
  omega

def triples (p : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (Icc (1,1,1) (p,p,p)).filter fun (x,y,z) => 2*x^2+y*(y+4*z) = p

lemma memT {p x y z : ℤ} :
    (x,y,z) ∈ triples p ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ 2*x^2+y*(y+4*z) = p := by
  simp only [triples,mem_filter,mem_Icc,Prod.mk_le_mk]
  constructor
  · rintro ⟨⟨h,_⟩,e⟩
    exact ⟨by omega,by omega,by omega,e⟩
  rintro ⟨hx,hy,hz,e⟩
  have h : z ≤ y*z := by nlinarith
  exact ⟨⟨by repeat' first | constructor | omega, by repeat' first | constructor | nlinarith⟩,e⟩

/- 对角线上的 (a,b,c,c) 对应于 S₁ 中的 (c,a,(b-a)/4)。 -/
lemma triple_card (p : ℤ) (hm : p%16=7) :
    (diagonal p).card = (triples p).card := by
  refine card_nbij' (fun (a,b,c,_) => (c,a,(b-a)/4))
    (fun (x,y,z) => (y,y+4*z,x,x)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c,d⟩ ht
    simp only [Finset.mem_coe,diagonal,smallR,mem_filter,memL,memT] at *
    obtain ⟨⟨⟨⟨ha,hb,hc,hd,e⟩,f,g⟩,l⟩,r⟩ := ht
    have := (unitD f).1
    have cd : d=c := by omega
    subst d
    refine ⟨hc,ha,by omega,?_⟩
    rw [show a+4*((b-a)/4)=b by omega]
    linarith
  · rintro ⟨x,y,z⟩ ht
    simp only [Finset.mem_coe,diagonal,smallR,mem_filter,memL,memT] at *
    obtain ⟨hx,hy,hz,e⟩ := ht
    have h : 2*x^2+y^2+4*(y*z)=p := by linarith
    have s := sq8 x
    have t := sq8 y
    have f : y*(y+4*z) = y^2+4*(y*z) := by ring
    refine ⟨⟨⟨⟨hy,by omega,hx,hx,by linarith⟩,by omega,?_⟩,by omega⟩,by omega⟩
    rw [← sq]
    omega
  · rintro ⟨a,b,c,d⟩ ht
    simp only [Finset.mem_coe,diagonal,smallR,mem_filter,memL] at ht
    obtain ⟨⟨⟨_,f,_⟩,_⟩,l⟩ := ht
    have := (unitD f).1
    simp [show a+4*((b-a)/4)=b by omega, show c=d by omega]
  · rintro ⟨x,y,z⟩ _
    simp

def winds (p : ℤ) : Finset Wind :=
  (Icc (1,1,1,1,1) (p,p,p,p,p)).filter fun (a,b,x,y,z) => a^2+b^2+x^2+4*y*z=p

def quads (p : ℤ) : Finset Q :=
  (Icc (1,1,1,1) (p,p,p,p)).filter fun (a,b,x,w) => a^2+b^2+x^2+4*w^2=p

lemma memS {p a b x y z : ℤ} :
    (a,b,x,y,z) ∈ winds p ↔
    0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ a^2+b^2+x^2+4*y*z=p := by
  simp only [winds,mem_filter,mem_Icc,Prod.mk_le_mk]
  constructor
  · rintro ⟨⟨h,_⟩,e⟩
    exact ⟨by omega,by omega,by omega,by omega,by omega,e⟩
  rintro ⟨ha,hb,hx,hy,hz,e⟩
  have h : z ≤ y*z := by nlinarith
  have k : y ≤ y*z := by nlinarith
  exact ⟨⟨by repeat' first | constructor | omega, by repeat' first | constructor | nlinarith⟩,e⟩

lemma memB {p a b x w : ℤ} :
    (a,b,x,w) ∈ quads p ↔
    0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < w ∧ a^2+b^2+x^2+4*w^2=p := by
  simp only [quads,mem_filter,mem_Icc,Prod.mk_le_mk]
  constructor
  · rintro ⟨⟨h,_⟩,e⟩
    exact ⟨by omega,by omega,by omega,by omega,e⟩
  rintro ⟨ha,hb,hx,hw,e⟩
  exact ⟨⟨by repeat' first | constructor | omega, by repeat' first | constructor | nlinarith⟩,e⟩

lemma regular {p a b x y z : ℤ} (hm : p%16=7)
    (e : a^2+b^2+x^2+4*y*z=p) : x ≠ y-z ∧ x ≠ 2*y := by
  have u := sq8 a
  have v := sq8 b
  constructor
  · intro h
    subst x
    have l : a^2+b^2+(y+z)^2=p := by linarith
    have := sq8 (y+z)
    omega
  · intro h
    subst x
    have l : a^2+b^2+4*(y^2+y*z)=p := by linarith
    omega

lemma turns {p : ℤ} (hm : p%16=7) (t : Wind) (h : t ∈ winds p) :
    sigma t ∈ winds p ∧ sigma (sigma t) = t ∧ mu t ∈ winds p ∧ mu (mu t) = t := by
  rcases t with ⟨a,b,x,y,z⟩
  rw [memS] at h
  obtain ⟨ha,hb,hx,hy,hz,e⟩ := h
  obtain ⟨ne,ne'⟩ := regular hm e
  refine ⟨?_,?_,?_,rfl⟩
  · rw [sigma]
    split_ifs <;> rw [memS] <;> exact ⟨hb,ha,by omega,by omega,by omega,by linarith⟩
  · conv => lhs; arg 1; rw [sigma]
    split_ifs <;> rw [sigma] <;> split_ifs <;> try omega
    all_goals
      simp only [Prod.mk.injEq]
      norm_num
      ring_nf
  · rw [mu,memS]
    exact ⟨ha,hb,hx,hz,hy,by linarith⟩

def liftT : ℤ × ℤ × ℤ → Wind | (a,y,z) => (a,a,y,y,z)
def liftB : Q → Wind | (a,b,x,w) => (a,b,x,w,w)

lemma fixedT (p : ℤ) (t : Wind) :
    (t ∈ winds p ∧ sigma t = t) ↔ ∃ u ∈ triples p, t = liftT u := by
  constructor
  · rcases t with ⟨a,b,x,y,z⟩
    rintro ⟨h,f⟩
    rw [memS] at h
    obtain ⟨ha,hb,hx,hy,hz,e⟩ := h
    have l : b=a ∧ y=x := by
      rw [sigma] at f
      split_ifs at f <;> simp only [Prod.mk.injEq] at f <;> omega
    obtain ⟨l1,l2⟩ := l
    subst a x
    exact ⟨(b,y,z),memT.mpr ⟨hb,hy,hz,by linarith⟩,rfl⟩
  · rintro ⟨⟨a,y,z⟩,h,rfl⟩
    obtain ⟨ha,hy,hz,e⟩ := memT.mp h
    refine ⟨memS.mpr ⟨ha,ha,hy,hy,hz,by linarith⟩,?_⟩
    rw [liftT,sigma,if_neg (show ¬ y < y-z by omega),if_pos (show y<2*y by omega)]
    simp [show 2*y-y=y by omega]

lemma fixedB (p : ℤ) (t : Wind) :
    (t ∈ winds p ∧ mu t = t) ↔ ∃ u ∈ quads p, t = liftB u := by
  constructor
  · rcases t with ⟨a,b,x,y,z⟩
    rintro ⟨h,f⟩
    obtain ⟨ha,hb,hx,hy,hz,e⟩ := memS.mp h
    have l : z=y := by simp only [mu,Prod.mk.injEq] at f; omega
    subst z
    exact ⟨(a,b,x,y),memB.mpr ⟨ha,hb,hx,hy,by linarith⟩,rfl⟩
  · rintro ⟨⟨a,b,x,w⟩,h,rfl⟩
    obtain ⟨ha,hb,hx,hw,e⟩ := memB.mp h
    exact ⟨memS.mpr ⟨ha,hb,hx,hw,hw,by linarith⟩,rfl⟩

/- 用编码给每个二元轨道选取一个代表，比较对合的不动点数与全集的奇偶性。 -/
lemma parity {α : Type} (s : Finset Wind) (u : Finset α) (j : Wind → Wind)
    (i : α → Wind) (r : Wind → α) (ri : ∀ x, r (i x) = x)
    (hj : ∀ t ∈ s, j t ∈ s ∧ j (j t) = t)
    (h : ∀ t, (t ∈ s ∧ j t = t) ↔ ∃ x ∈ u, t = i x) :
    Odd s.card ↔ Odd u.card := by
  let k := fun t => (Encodable.encode (j t) : ℤ) - Encodable.encode t
  have hk : ∀ t, k t = 0 ↔ j t = t := by
    intro t
    simp [k,sub_eq_zero,Encodable.encode_injective.eq_iff]
  have c : (s.filter (fun t => k t = 0)).card = u.card := by
    refine card_nbij' r i ?_ ?_ ?_ (fun x _ => ri x)
    · intro t ht
      rw [Finset.mem_coe,mem_filter,hk,h] at ht
      obtain ⟨x,hx,rfl⟩ := ht
      rwa [ri]
    · intro x hx
      rw [Finset.mem_coe,mem_filter,hk,h]
      exact ⟨x,hx,rfl⟩
    · intro t ht
      rw [Finset.mem_coe,mem_filter,hk,h] at ht
      obtain ⟨x,hx,rfl⟩ := ht
      rw [ri]
  have l := halves s (fun _ => 1) k j (by
    intro t ht
    obtain ⟨m,e⟩ := hj t ht
    exact ⟨m,e,by simp [k,e],rfl⟩)
  simp only [sum_const,nsmul_eq_mul,mul_one,c] at l
  rw [Nat.odd_iff,Nat.odd_iff]
  omega

end FourParity
open FourParity

theorem OMA.solution : type_of% @OMA.S_mo_469474_c2.main := by
  intro p hp hm
  have m : (p:ℤ)%16=7 := by omega
  have h := turns m
  have e := parity (winds p) (triples p) sigma liftT (fun (a,_,y,_,z) => (a,y,z))
    (by rintro ⟨a,y,z⟩; rfl) (fun t ht => ⟨(h t ht).1,(h t ht).2.1⟩) (fixedT p)
  have f := parity (winds p) (quads p) mu liftB (fun (a,b,x,w,_) => (a,b,x,w))
    (by rintro ⟨a,b,x,w⟩; rfl) (fun t ht => (h t ht).2.2) (fixedB p)
  have o := odd_diagonal hp m
  rw [triple_card p m] at o
  refine ⟨winds p,triples p,quads p,fun _ _ _ _ _ => memS,fun _ _ _ => memT,
    fun _ _ _ _ => memB,h,?_,?_,o,f.mp (e.mpr o)⟩
  · intro t
    simpa only [Prod.exists,liftT] using fixedT p t
  · intro t
    simpa only [Prod.exists,liftB] using fixedB p t
