import OMAStatements.S_oeis_a275918_c2

/-!
采用 Dekking、Shallit 和 Sloane 在 Queens in Exile 中的 Tribonacci 编码。
https://arxiv.org/abs/1907.09120
以下直接用有限前缀证明互补性和贪心性，再把前缀变换为 A275925 的游程。
-/

open OMA.S_oeis_a275918_c2 OMA.S_oeis_a275918_c2.Letter

namespace Queens
abbrev Word := List Letter

def tau : Letter → Word
  | six => [six, five]
  | five => [six, three]
  | three => [six]

def T : ℕ → Word
  | 0 => [six]
  | n + 1 => (T n).flatMap tau

def Good (u : Word) := ∃ n, u <+: T n

variable {u v w : Word}

lemma left (u v : Word) : u <+: u ++ v := ⟨v, rfl⟩

lemma fm (f : Letter → Word) (h : u <+: v) :
    u.flatMap f <+: v.flatMap f := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.flatMap f, by simp⟩

lemma grow (n : ℕ) : T n <+: T (n+1) := by
  induction n with
  | zero => exact ⟨[five], rfl⟩
  | succ n ih => exact fm tau ih

lemma chain {i j : ℕ} (h : i ≤ j) : T i <+: T j := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => exact ih.trans (grow _)

lemma Good.down (hv : Good v) (h : u <+: v) : Good u := by
  obtain ⟨n, hn⟩ := hv
  exact ⟨n, h.trans hn⟩

lemma Good.cmp (hu : Good u) (hv : Good v) (h : u.length ≤ v.length) : u <+: v := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  rcases List.prefix_or_prefix_of_prefix (hi.trans (chain (le_max_left i j)))
      (hj.trans (chain (le_max_right i j))) with e | e
  · exact e
  · rw [e.eq_of_length (le_antisymm e.length_le h)]

lemma Good.step (hu : Good u) : Good (u.flatMap tau) := by
  obtain ⟨n, h⟩ := hu
  exact ⟨n+1, fm tau h⟩

lemma longer (n : ℕ) : ∃ a r, T n ++ a :: r = T (n+1) := by
  induction n with
  | zero => exact ⟨five, [], rfl⟩
  | succ n ih =>
    obtain ⟨a,r,hr⟩ := ih
    refine ⟨six, (tau a).tail ++ r.flatMap tau, ?_⟩
    conv_rhs => rw [T, ← hr, List.flatMap_append, List.flatMap_cons]
    cases a <;> rfl

lemma Good.more (hu : Good u) : ∃ a, Good (u ++ [a]) := by
  obtain ⟨n, h⟩ := hu
  obtain ⟨b,r,hr⟩ := longer n
  obtain ⟨s, hs⟩ := h
  cases s with
  | nil =>
    simp at hs
    exact ⟨b, n+1, r, by simpa [hs] using hr⟩
  | cons a s => exact ⟨a, n, s, by simpa using hs⟩

def tau2 (a : Letter) := (tau a).flatMap tau
def tau3 (a : Letter) := (tau2 a).flatMap tau

lemma Good.step2 (hu : Good u) : Good (u.flatMap tau2) := by
  simpa only [List.flatMap_assoc] using! hu.step.step

lemma Good.step3 (hu : Good u) : Good (u.flatMap tau3) := by
  simpa only [List.flatMap_assoc] using! hu.step2.step

lemma splitLetter (f : Letter → Word) (a : Letter)
    (h : u ++ [a] <+: w.flatMap f) :
    ∃ p b l, p ++ [b] <+: w ∧ l ++ [a] <+: f b ∧ u = p.flatMap f ++ l := by
  induction w generalizing u with
  | nil => have := h.length_le; simp at this
  | cons c w ih =>
    obtain ⟨r, hr⟩ := h
    rw [List.append_assoc, List.singleton_append, List.flatMap_cons] at hr
    rcases List.append_eq_append_iff.mp hr with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    · cases s with
      | nil =>
        simp at hs he
        obtain ⟨p,b,l,hp,hl,hu⟩ := ih (u := []) ⟨r, by simp [he]⟩
        obtain ⟨z,hz⟩ := hp
        exact ⟨c::p,b,l,⟨z, by simp [hz]⟩,hl,by simp [hs, ← hu]⟩
      | cons d s =>
        simp at he
        obtain ⟨rfl, _⟩ := he
        exact ⟨[],c,u,⟨w, rfl⟩,⟨s, by simp [hs]⟩,by simp⟩
    · obtain ⟨p,b,l,hp,hl,hu⟩ := ih (u := s) ⟨r, by simp [he]⟩
      obtain ⟨z,hz⟩ := hp
      exact ⟨c::p,b,l,⟨z, by simp [hz]⟩,hl,by simp [hs, hu]⟩

/- 每个 tau 块只在首位出现 six，每个 tau² 块只在第二位出现 five。
由此前缀可以在这两类位置唯一地切分。 -/
lemma invSix (h : Good (u ++ [six])) : ∃ v, Good v ∧ u = v.flatMap tau := by
  obtain ⟨n,h⟩ := h
  obtain ⟨p,b,l,hp,hl,hu⟩ := splitLetter tau six (w := T n) (h.trans (grow n))
  have : l = [] := by
    obtain ⟨r,hr⟩ := hl
    cases l with
    | nil => rfl
    | cons c l =>
      cases b <;> cases l <;> simp [tau] at hr
  exact ⟨p, Good.down ⟨n,hp⟩ (left _ _), by simpa [this] using hu⟩

lemma invFive (h : Good (u ++ [five])) : ∃ v, Good v ∧ u = v.flatMap tau2 ++ [six] := by
  obtain ⟨n,h⟩ := h
  have hn : T (n+2) = (T n).flatMap tau2 := by simp only [T, List.flatMap_assoc]; rfl
  have hh := h.trans (chain (Nat.le_add_right n 2))
  rw [hn] at hh
  obtain ⟨p,b,l,hp,hl,hu⟩ := splitLetter tau2 five hh
  have : l = [six] := by
    obtain ⟨r,hr⟩ := hl
    cases l with
    | nil => cases b <;> simp [tau2, tau] at hr
    | cons c l =>
      cases l with
      | nil => cases b <;> simp [tau2, tau] at hr <;> simp [hr]
      | cons d l =>
        cases l with
        | nil => cases b <;> simp [tau2, tau] at hr
        | cons e l => cases b <;> cases l <;> simp [tau2, tau] at hr
  exact ⟨p, Good.down ⟨n,hp⟩ (left _ _), by rw [hu,this]⟩

/- X 是较小的坐标，D 是两坐标之差。前缀长度为 n 时，取第 n+1 组的值。 -/
def dx : Letter → ℕ
  | six => 2
  | _ => 1

def dd : Letter → ℕ
  | five => 2
  | _ => 1

def X (u : Word) := 1 + (u.map dx).sum
def D (u : Word) := 1 + (u.map dd).sum
def Y (u : Word) := X u + D u
def S (u : Word) := Y u + X u

lemma pos (u : Word) : 0 < X u ∧ 0 < D u := by
  unfold X D
  omega

lemma addX (u : Word) (a : Letter) : X (u ++ [a]) = X u + dx a := by
  simp [X, Nat.add_assoc]

lemma addD (u : Word) (a : Letter) : D (u ++ [a]) = D u + dd a := by
  simp [D, Nat.add_assoc]

lemma ltBoth (hu : Good u) (hv : Good v) (h : u.length < v.length) :
    X u < X v ∧ D u < D v := by
  obtain ⟨w,rfl⟩ := hu.cmp hv h.le
  cases w with
  | nil => simp at h
  | cons a w =>
    have hp : 0 < dx a ∧ 0 < dd a := by cases a <;> decide
    simp only [X,D,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega

/- X 和 D 的步长只可能是 1 或 2。两个等式把步长为 2 时跳过的整数
分别与 Y 和 S 对应，随后分别证明不相交性和覆盖性。 -/
lemma gapX (u : Word) : X (u.flatMap tau) + 1 = Y u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a <;> simp [Y,X,D,tau,dx,dd] at ih ⊢ <;> omega

lemma gapD (u : Word) : D (u.flatMap tau2 ++ [six]) + 1 = S u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a <;> simp [S,Y,X,D,tau2,tau,dx,dd] at ih ⊢ <;> omega

lemma skipsX (hu : Good u) (hv : Good v) : X u ≠ Y v := by
  obtain ⟨a,ha⟩ := hv.more
  have hg : Good (v.flatMap tau ++ [six]) := by
    apply ha.step.down
    rw [List.flatMap_append]
    cases a
    · exact ⟨[five], by simp [tau]⟩
    · exact ⟨[three], by simp [tau]⟩
    · exact ⟨[], by simp [tau]⟩
  have eq := gapX v
  rcases lt_trichotomy u.length (v.flatMap tau).length with h | h | h
  · have := ltBoth hu hv.step h
    omega
  · rw [(hu.cmp hv.step h.le).eq_of_length h]
    omega
  · have le : (v.flatMap tau ++ [six]).length ≤ u.length := by simp only [List.length_append, List.length_singleton]; omega
    have ge : X (v.flatMap tau ++ [six]) ≤ X u := by
      rcases le.eq_or_lt with e | e
      · rw [(hg.cmp hu le).eq_of_length e]
      · exact (ltBoth hg hu e).1.le
    rw [addX, show dx six = 2 from rfl] at ge
    omega

lemma skipsD (hu : Good u) (hv : Good v) : D u ≠ S v := by
  obtain ⟨a,ha⟩ := hv.more
  have hg : Good ((v.flatMap tau2 ++ [six]) ++ [five]) := by
    apply ha.step2.down
    rw [List.flatMap_append]
    cases a
    · exact ⟨[six,three], by simp [tau2,tau]⟩
    · exact ⟨[six], by simp [tau2,tau]⟩
    · exact ⟨[], by simp [tau2,tau]⟩
  have hp := hg.down (left _ [five])
  have eq := gapD v
  rcases lt_trichotomy u.length (v.flatMap tau2 ++ [six]).length with h | h | h
  · have := ltBoth hu hp h
    omega
  · rw [(hu.cmp hp h.le).eq_of_length h]
    omega
  · have le : ((v.flatMap tau2 ++ [six]) ++ [five]).length ≤ u.length := by
      simp only [List.length_append, List.length_singleton] at *
      omega
    have ge : D ((v.flatMap tau2 ++ [six]) ++ [five]) ≤ D u := by
      rcases le.eq_or_lt with e | e
      · rw [(hg.cmp hu le).eq_of_length e]
      · exact (ltBoth hg hu e).2.le
    rw [addD, show dd five = 2 from rfl] at ge
    omega

lemma lenFlat (f : Letter → Word) (hf : ∀ a, 0 < (f a).length) (u : Word) :
    u.length ≤ (u.flatMap f).length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have := hf a
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

lemma coverX (hu : Good u) (i : ℕ) (hi : 0 < i) (h : i < X u) :
    ∃ v, Good v ∧ v.length < u.length ∧ (i = X v ∨ i = Y v) := by
  induction u using List.reverseRecOn with
  | nil => change i < 1 at h; omega
  | append_singleton u a ih =>
    have hp := hu.down (left _ [a])
    rw [addX] at h
    simp only [List.length_append, List.length_singleton]
    rcases lt_trichotomy i (X u) with e | e | e
    · obtain ⟨v,hv,l,t⟩ := ih hp e
      exact ⟨v,hv,by omega,t⟩
    · exact ⟨u,hp,by omega,.inl e⟩
    · have ha : a = six := by cases a <;> simp [dx] at * <;> omega
      subst a
      obtain ⟨v,hv,rfl⟩ := invSix hu
      have := lenFlat tau (by intro b; cases b <;> decide) v
      have := gapX v
      change i < X _ + 2 at h
      exact ⟨v,hv,by omega,.inr (by omega)⟩

lemma coverD (hu : Good u) (i : ℕ) (hi : 0 < i) (h : i < D u) :
    ∃ v, Good v ∧ v.length < u.length ∧ (i = D v ∨ i = S v) := by
  induction u using List.reverseRecOn with
  | nil => change i < 1 at h; omega
  | append_singleton u a ih =>
    have hp := hu.down (left _ [a])
    rw [addD] at h
    simp only [List.length_append, List.length_singleton]
    rcases lt_trichotomy i (D u) with e | e | e
    · obtain ⟨v,hv,l,t⟩ := ih hp e
      exact ⟨v,hv,by omega,t⟩
    · exact ⟨u,hp,by omega,.inl e⟩
    · have ha : a = five := by cases a <;> simp [dd] at * <;> omega
      subst a
      obtain ⟨v,hv,rfl⟩ := invFive hu
      have := lenFlat tau2 (by intro b; cases b <;> decide) v
      have := gapD v
      change i < D _ + 2 at h
      exact ⟨v,hv,by simp only [List.length_append, List.length_singleton]; omega,.inr (by omega)⟩

lemma memHist {q : ℕ × ℕ} {n : ℕ} :
    q ∈ history n ↔ ∃ i < n, q = queen i := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history, List.mem_cons, ih]
    change q = queen n ∨ _ ↔ _
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
      · exact .inl h
      · exact .inr ⟨i,hi,h⟩

/- X 和 D 分别取到可用值的下界，因而也使壳层 X+D 最小。 -/
lemma choose {past : List (ℕ × ℕ)} {x d : ℕ} (h : available past x (x+d))
    (hm : ∀ a b, available past a b → x ≤ a ∧ d ≤ b-a) :
    nextQueen past = (x, x+d) := by
  have hs : sInf {b : ℕ | ∃ a, available past a b} = x+d := by
    apply le_antisymm (Nat.sInf_le (show ∃ a, available past a (x+d) from ⟨x,h⟩))
    obtain ⟨a,ha⟩ := Nat.sInf_mem
      (show Set.Nonempty {b : ℕ | ∃ a, available past a b} from ⟨_,x,h⟩)
    have := hm _ _ ha
    have := ha.2.1
    omega
  have hd : sInf {j : ℕ | ∃ a, available past a (x+d) ∧ x+d-a = j} = d := by
    apply le_antisymm (Nat.sInf_le (show ∃ a, available past a (x+d) ∧ x+d-a = d from
      ⟨x,h,by omega⟩))
    obtain ⟨a,ha,he⟩ := Nat.sInf_mem
      (show Set.Nonempty {j : ℕ | ∃ a, available past a (x+d) ∧ x+d-a = j} from ⟨_,x,h,rfl⟩)
    have := hm _ _ ha
    omega
  unfold nextQueen
  rw [hs]
  dsimp only
  rw [hd, Nat.add_sub_cancel]

lemma greedy (n : ℕ) (hu : Good u) (hn : u.length = n) : queen n = (X u, Y u) := by
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    apply choose (d := D u)
    · have hpos := pos u
      refine ⟨hpos.1, by omega, ?_⟩
      intro q hq
      obtain ⟨i,hi,rfl⟩ := memHist.mp hq
      have hv := hu.down (List.take_prefix i u)
      have hl : (u.take i).length = i := by simp [hn,hi.le]
      rw [ih i hi hv hl]
      dsimp only
      have hlt := ltBoth hv hu (by omega)
      have hx := skipsX hu hv
      have hd := skipsD hu hv
      have hvpos := pos (u.take i)
      unfold S Y at *
      omega
    · intro a b hab
      have ha := hab.1
      have hb := hab.2.1
      have past (v : Word) (hv : Good v) (hl : v.length < u.length) :
          (X v, Y v) ∈ history n :=
        memHist.mpr ⟨v.length,by omega,(ih v.length (by omega) hv rfl).symm⟩
      constructor
      · by_contra! h
        obtain ⟨v,hv,hl,e⟩ := coverX hu a ha h
        have he := hab.2.2 _ (past v hv hl)
        exact e.elim he.1 he.2.1
      · by_contra! h
        obtain ⟨v,hv,hl,e⟩ := coverD hu (b-a) (by omega) h
        have he := hab.2.2 _ (past v hv hl)
        dsimp only at he
        unfold S Y at *
        omega

/- 把每个替换块开头的 three 移至末尾，得到以 three 结尾的差分块。 -/
def block (a : Letter) : Word := (sigma a).tail ++ [three]
def cap : Word := [six, five, six, three]

lemma rotateBlocks (u : Word) :
    three :: u.flatMap block = u.flatMap sigma ++ [three] := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← List.singleton_append,
      ← List.append_assoc, show [three] ++ block a = sigma a ++ [three] by cases a <;> rfl,
      List.append_assoc, List.singleton_append, ih, List.append_assoc]

/- 固定前缀 cap 把差分块与 tau 的三次迭代联系起来。 -/
lemma conjugate (u : Word) : cap ++ u.flatMap block = u.flatMap tau3 ++ cap := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc,
      show cap ++ block a = tau3 a ++ cap by cases a <;> rfl,
      List.append_assoc, ih, List.append_assoc]

lemma expandGood (hu : Good u) : Good ((three :: u).flatMap block) := by
  obtain ⟨a,ha⟩ := hu.more
  change Good (cap ++ u.flatMap block)
  rw [conjugate]
  apply ha.step3.down
  rw [List.flatMap_append]
  cases a
  · exact ⟨[six,five,six], by simp [tau3,tau2,tau,cap]⟩
  · exact ⟨[six,five], by simp [tau3,tau2,tau,cap]⟩
  · exact ⟨[], by simp [tau3,tau2,tau,cap]⟩

lemma runsGood (k : ℕ) : ∃ u, runs k = three :: u ∧ Good u := by
  induction k with
  | zero => exact ⟨[],rfl,0,[six],rfl⟩
  | succ k ih =>
    obtain ⟨u,hu,hg⟩ := ih
    obtain ⟨v,hv⟩ : ∃ v, runs (k+1) = three :: v :=
      ⟨[six,five,six] ++ u.flatMap sigma,by rw [runs,hu]; rfl⟩
    have eq := rotateBlocks (runs k)
    rw [← show runs (k+1) = (runs k).flatMap sigma from rfl, hv, hu,
      List.cons_append, List.cons.injEq] at eq
    refine ⟨v,hv,(expandGood hg).down ?_⟩
    exact ⟨[three],eq.2.symm⟩

def word (k : ℕ) := (runs k).flatMap block

lemma wordGood (k : ℕ) : Good (word k) := by
  obtain ⟨u,hu,hg⟩ := runsGood k
  unfold word
  rw [hu]
  exact expandGood hg

lemma runsLong (k : ℕ) : k < (runs k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨u,hu,_⟩ := runsGood k
    rw [hu, List.length_cons] at ih
    rw [runs,hu,List.flatMap_cons,List.length_append]
    have := lenFlat sigma (by intro a; cases a <;> decide) u
    change k+1 < 4 + _
    omega

def dy (a : Letter) := dx a + dd a

lemma shellEq (k : ℕ) : shellSteps k = (word k).map dy := by
  unfold shellSteps word
  rw [List.map_flatMap]
  apply congrArg (fun f : Letter → List ℕ => (runs k).flatMap f)
  funext a
  cases a <;> rfl

lemma latEq (k : ℕ) : lateralSteps k = (word k).map dx := by
  unfold lateralSteps word
  rw [List.map_flatMap]
  apply congrArg (fun f : Letter → List ℕ => (runs k).flatMap f)
  funext a
  cases a <;> rfl

lemma sumY (u : Word) : Y u = 2 + (u.map dy).sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [Y,X,D,List.map_cons,List.sum_cons,dy] at ih ⊢
    omega

lemma actual (k n : ℕ) (hn : n ≤ (word k).length) :
    queen n = (X ((word k).take n), Y ((word k).take n)) :=
  greedy n ((wordGood k).down (List.take_prefix n _)) (by simp [hn])

lemma differences (k : ℕ) :
    (List.range (shellSteps k).length).map
      (fun i => (queen (i+1)).2 - (queen i).2) = shellSteps k := by
  rw [shellEq, List.length_map]
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.length_map] at hj
  simp only [List.getElem_map, List.getElem_range]
  rw [actual k (i+1) hj, actual k i hj.le]
  simp only [List.take_succ_eq_append_getElem hj, sumY, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  omega

lemma label (n j x y : ℕ) (hj : j < 4) (hq : queen n = (x,y)) (h : x < y) :
    A273059 (4 * n + j + 1) + 3*y + x = 4*y^2 + j * (2*y) := by
  rw [A273059, show (4*n+j)/4 = n by omega, show (4*n+j)%4 = j by omega, hq]
  dsimp only
  have he : (2*y-1) + 1 = 2*y := by omega
  have hs := congrArg (fun a : ℕ => a^2) he
  have sq : (2*y-1)^2 + 4*y = 4*y^2 + 1 := by nlinarith only [hs,he]
  omega

lemma predict (k n : ℕ) (hn : n ≤ (shellSteps k).length) :
    queen n = (predictedX k n, predictedY k n) ∧
    (∀ j < 4, A273059 (4 * n + j + 1) + 3 * predictedY k n + predictedX k n =
      4 * predictedY k n ^ 2 + j * (2 * predictedY k n)) ∧
    A275918 n + predictedY k n + predictedX k n = 4 * predictedY k n ^ 2 := by
  rw [shellEq, List.length_map] at hn
  unfold predictedX predictedY
  rw [latEq, shellEq, ← List.map_take, ← List.map_take, ← sumY]
  have hq := actual k n hn
  have hxy : X ((word k).take n) < Y ((word k).take n) :=
    Nat.lt_add_of_pos_right (pos _).2
  refine ⟨hq, fun j hj => label n j _ _ hj hq hxy, ?_⟩
  have he := label n 1 _ _ (by decide) hq hxy
  rw [one_mul, show 4*n+1+1 = 4*n+2 by omega] at he
  unfold A275918
  unfold X at *
  omega

end Queens

open Queens

theorem OMA.solution : type_of% @OMA.S_oeis_a275918_c2.main := by
  intro k
  refine ⟨?_, differences k, predict k⟩
  rw [shellEq, List.length_map]
  exact lt_of_lt_of_le (runsLong k) (lenFlat block (by intro a; cases a <;> decide) _)
