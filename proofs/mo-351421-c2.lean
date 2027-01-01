import OMAStatements.S_mo_351421_c2

open OMA.S_mo_351421_c2 Finset

namespace KeelProof

variable {n : ℕ}

/- 先处理每条边的系数。二元子集上的取值给出齐次二次部分的投影。 -/
def Q (n : ℕ) : Submodule ℤ (Coeff n) :=
  Submodule.span ℤ {f | ∃ i j : Fin n, i ≠ j ∧ f = edge i j}

lemma edge_mem {i j : Fin n} (h : i ≠ j) : edge i j ∈ Q n :=
  Submodule.subset_span ⟨i, j, h, rfl⟩

lemma edge_comm (i j : Fin n) : edge i j = edge j i := by
  ext S
  simp [edge, and_comm]

lemma pair_subset (i j : Fin n) (T : Finset (Fin n)) :
    ({i,j} : Finset _) ⊆ T ↔ i ∈ T ∧ j ∈ T := by
  constructor
  · intro h
    exact ⟨h (by simp), h (by simp)⟩
  · rintro ⟨hi,hj⟩ k hk
    simp at hk
    rcases hk with rfl | rfl <;> assumption

lemma expand_edge {i j : Fin n} (h : i ≠ j) : expandPairs (edge i j) = edge i j := by
  funext S
  unfold expandPairs
  have ht : ∀ T ∈ S.powersetCard 2, T ≠ {i,j} → edge i j T = 0 := by
    intro T hT hne
    simp only [edge, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨hi,hj⟩
    apply hne
    exact (eq_of_subset_of_card_le (by simp [pair_subset, hi,hj] : ({i,j} : Finset _) ⊆ T)
      (by rw [(mem_powersetCard.mp hT).2, card_pair h])).symm
  by_cases hs : i ∈ S ∧ j ∈ S
  · rw [sum_eq_single_of_mem {i,j} (by simp [mem_powersetCard, card_pair h, pair_subset, hs.1, hs.2]) ht]
    simp [edge, hs.1, hs.2]
  · rw [sum_eq_zero]
    · simp [edge, hs]
    · intro T hT
      apply ht T hT
      rintro rfl
      exact hs ((pair_subset i j S).mp (mem_powersetCard.mp hT).1)

lemma expand_sub (f g : Coeff n) :
    expandPairs (f - g) = expandPairs f - expandPairs g := by
  funext S
  simp [expandPairs, sum_sub_distrib]

lemma expand_act (g : Equiv.Perm (Fin n)) (f : Coeff n) :
    expandPairs (relabel g f) = relabel g (expandPairs f) := by
  funext S
  simp only [relabel, expandPairs, powersetCard_map, sum_map]
  rfl

lemma fixed {f : Coeff n} (hf : f ∈ Q n) : expandPairs f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,h,rfl⟩ := hx
    exact expand_edge h
  | zero => ext S; simp [expandPairs]
  | add x y _ _ hx hy =>
    funext S
    simp only [expandPairs, Pi.add_apply, sum_add_distrib]
    exact congrArg₂ (· + ·) (congrFun hx S) (congrFun hy S)
  | smul a x _ hx =>
    funext S
    simp only [expandPairs, Pi.smul_apply, ← Finset.smul_sum]
    exact congrArg (a • ·) (congrFun hx S)

lemma expand_mem (f : Coeff n) : expandPairs f ∈ Q n := by
  let E : Finset (Fin n) → Coeff n := fun T S => if T ⊆ S then 1 else 0
  have he : expandPairs f = ∑ T ∈ (univ : Finset (Fin n)).powersetCard 2, f T • E T := by
    funext S
    have hs : S.powersetCard 2 =
        ((univ : Finset (Fin n)).powersetCard 2).filter (· ⊆ S) := by
      ext T
      simp [mem_powersetCard, and_comm]
    simp only [expandPairs, hs, sum_filter, Finset.sum_apply, Pi.smul_apply, E]
    apply sum_congr rfl
    intro T _
    split <;> simp
  rw [he]
  apply Submodule.sum_mem
  intro T hT
  apply Submodule.smul_mem
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
  have : E {i,j} = edge i j := by ext S; simp [E, edge, pair_subset]
  rw [this]
  exact edge_mem hij

def bit (i : Fin n) (S : Finset (Fin n)) : ℤ := if i ∈ S then 1 else 0

lemma edge_diff (i j : Fin n) (S : Finset (Fin n)) :
    edge i j S - edge i j Sᶜ = bit i S + bit j S - 1 := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [edge, bit, hi, hj]

lemma keel_sub {f : Coeff n} (hf : f ∈ K n) : SymmetricCut f ∧ f ∈ Q n := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,k,l,hij,hik,_,_,hjl,hkl,rfl⟩ := hx
    constructor
    · intro S
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith only [edge_diff i j S, edge_diff k l S, edge_diff i k S, edge_diff j l S]
    · exact (Q n).sub_mem ((Q n).sub_mem ((Q n).add_mem (edge_mem hij) (edge_mem hkl))
        (edge_mem hik)) (edge_mem hjl)
  | zero => exact ⟨fun _ => rfl, (Q n).zero_mem⟩
  | add x y _ _ hx hy =>
    exact ⟨fun S => congrArg₂ (· + ·) (hx.1 S) (hy.1 S), (Q n).add_mem hx.2 hy.2⟩
  | smul a x _ hx =>
    exact ⟨fun S => congrArg (a • ·) (hx.1 S), (Q n).smul_mem a hx.2⟩

/- 固定三个标号 o,p,q。模 Keel 关系，三角形中以 o 为中心的
   两条边之和减去对边与另外两个顶点无关。 -/
def tri (o i j : Fin n) : Coeff n := edge o i + edge o j - edge i j

lemma tri_swap (o i j : Fin n) : tri o i j = tri o j i := by
  unfold tri
  rw [edge_comm i j, add_comm]

lemma tri_step {o i j k : Fin n} (hi : i ≠ o) (hj : j ≠ o) (hk : k ≠ o)
    (hij : i ≠ j) (hik : i ≠ k) : tri o i j - tri o i k ∈ K n := by
  by_cases h : j = k
  · subst k; simp
  have he : tri o i j - tri o i k = edge o j + edge k i - edge o k - edge j i := by
    unfold tri
    rw [edge_comm k i, edge_comm j i]
    abel
  exact Submodule.subset_span ⟨o,j,k,i,hj.symm,hk.symm,hi.symm,h,hij.symm,hik.symm,he⟩

lemma tri_rel {o p q i j : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (hi : i ≠ o) (hj : j ≠ o) (hij : i ≠ j) : tri o i j - tri o p q ∈ K n := by
  by_cases h : i = p
  · subst i
    exact tri_step hp hj hq hij hpq
  have h₁ := tri_step hi hj hp hij h
  rw [tri_swap o i p] at h₁
  have h₂ := tri_step hp hi hq (Ne.symm h) hpq
  simpa only [sub_add_sub_cancel] using (K n).add_mem h₁ h₂

def col (o p q i : Fin n) : Coeff n :=
  if i = o then tri o p q else edge o i

lemma edge_rel {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    {i j : Fin n} (hij : i ≠ j) :
    edge i j - (col o p q i + col o p q j - tri o p q) ∈ K n := by
  by_cases hi : i = o
  · subst i
    simp [col, hij.symm]
  by_cases hj : j = o
  · subst j
    rw [edge_comm i o]
    simp [col, hi]
  rw [col, col, if_neg hi, if_neg hj]
  convert (K n).neg_mem (tri_rel hp hq hpq hi hj hij) using 1
  unfold tri
  abel

/- d 是边权的顶点度数。用列向量重建一个具有给定度数和总边权的二次函数。 -/
def deg (f : Coeff n) (i : Fin n) : ℤ := f univ - f {i}ᶜ

def liftDeg (o p q : Fin n) (d : Fin n → ℤ) (m : ℤ) : Coeff n :=
  (∑ i, d i • col o p q i) - m • tri o p q

lemma deg_edge {i j : Fin n} (h : i ≠ j) (t : Fin n) :
    deg (edge i j) t = (if i = t then 1 else 0) + (if j = t then 1 else 0) := by
  by_cases hi : i = t
  · subst t; simp [deg, edge, h.symm]
  by_cases hj : j = t
  · subst t; simp [deg, edge, hi]
  simp [deg, edge, hi, hj]

lemma normal {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    {f : Coeff n} (hf : f ∈ Q n) :
    f - liftDeg o p q (deg f) (f univ) ∈ K n := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,h,rfl⟩ := hx
    have hu : edge i j univ = 1 := by simp [edge]
    simpa [liftDeg, deg_edge h, hu, add_smul, ite_smul, sum_add_distrib] using
      (show edge i j - (col o p q i + col o p q j - tri o p q) ∈ K n from
        edge_rel hp hq hpq h)
  | zero => simp [deg, liftDeg]
  | add x y _ _ hx hy =>
    have hd : ∀ i, deg (x+y) i = deg x i + deg y i := by
      intro i; simp only [deg, Pi.add_apply]; abel
    convert (K n).add_mem hx hy using 1
    simp only [liftDeg, hd, Pi.add_apply, add_smul, sum_add_distrib]
    abel
  | smul a x _ hx =>
    have hd : ∀ i, deg (a • x) i = a * deg x i := by
      intro i; simp [deg, mul_sub]
    convert (K n).smul_mem a hx using 1
    simp only [liftDeg, hd, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub, Finset.smul_sum]

lemma small {f : Coeff n} (hf : f ∈ Q n) (S : Finset (Fin n)) (hs : S.card < 2) :
    f S = 0 := by
  rw [← fixed hf]
  simp [expandPairs, powersetCard_eq_empty.mpr hs]

lemma presentation {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (f : Coeff n) : f ∈ K n ↔ SymmetricCut f ∧ expandPairs f = f := by
  constructor
  · intro hf
    exact ⟨(keel_sub hf).1, fixed (keel_sub hf).2⟩
  rintro ⟨hs,hf⟩
  have hQ : f ∈ Q n := hf ▸ expand_mem f
  have hu : f univ = 0 := by
    simpa using (hs ∅).trans (small hQ ∅ (by simp))
  have hd : ∀ i, deg f i = 0 := by
    intro i
    rw [deg, hu, hs, small hQ {i} (by simp), sub_zero]
  simpa [liftDeg, hd, hu] using normal hp hq hpq hQ

/- 对补集取差，二次式就变成一次式。 -/
def skew (f : Coeff n) (S : Finset (Fin n)) : ℤ := f S - f Sᶜ

lemma skew_eq {f : Coeff n} (hf : f ∈ Q n) (S : Finset (Fin n)) :
    skew f S = (∑ i ∈ S, deg f i) - f univ := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,h,rfl⟩ := hx
    have hu : edge i j univ = 1 := by simp [edge]
    simp only [skew, edge_diff, deg_edge h, hu, sum_add_distrib, sum_ite_eq, bit]
  | zero => simp [skew, deg]
  | add x y _ _ hx hy =>
    have hd : ∀ i, deg (x+y) i = deg x i + deg y i := by
      intro i; simp only [deg, Pi.add_apply]; abel
    have ha : skew (x+y) S = skew x S + skew y S := by
      simp only [skew, Pi.add_apply]; abel
    simp only [ha, hx, hy, hd, sum_add_distrib, Pi.add_apply]
    abel
  | smul a x _ hx =>
    have hd : ∀ i, deg (a • x) i = a * deg x i := by
      intro i; simp [deg, mul_sub]
    have ha : skew (a • x) S = a * skew x S := by simp [skew, mul_sub]
    simp only [ha, hx, hd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

lemma skew_linear {f : Coeff n} (hf : f ∈ Q n) (hu : f univ = 0) (S : Finset (Fin n)) :
    skew f S = ∑ i ∈ S, skew f {i} := by
  simp [skew_eq hf, hu]

lemma tri_diff (o p q : Fin n) (S : Finset (Fin n)) :
    skew (tri o p q) S = 2 * bit o S - 1 := by
  simp only [skew, tri, Pi.sub_apply, Pi.add_apply]
  linarith only [edge_diff o p S, edge_diff o q S, edge_diff p q S]

lemma col_diff (o p q i : Fin n) (S : Finset (Fin n)) :
    skew (col o p q i) S = bit i S + (bit o S - 1) := by
  by_cases h : i = o
  · subst i; rw [col, if_pos rfl, tri_diff]; ring
  · rw [col, if_neg h, skew, edge_diff]; ring

lemma lift_mem {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (d : Fin n → ℤ) (m : ℤ) : liftDeg o p q d m ∈ Q n := by
  have ht : tri o p q ∈ Q n :=
    (Q n).sub_mem ((Q n).add_mem (edge_mem hp.symm) (edge_mem hq.symm)) (edge_mem hpq)
  apply (Q n).sub_mem _ ((Q n).smul_mem m ht)
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  unfold col
  split
  · exact ht
  · exact edge_mem (Ne.symm ‹i ≠ o›)

lemma skew_lift (o p q : Fin n) (d : Fin n → ℤ) (m : ℤ)
    (hd : ∑ i, d i = 2*m) (S : Finset (Fin n)) :
    skew (liftDeg o p q d m) S = (∑ i ∈ S, d i) - m := by
  have hs : ∑ i, d i * bit i S = ∑ i ∈ S, d i := by
    simp only [bit, mul_ite, mul_one, mul_zero, ← sum_filter]
    simp
  have he : skew (liftDeg o p q d m) S =
      (∑ i, d i * skew (col o p q i) S) - m * skew (tri o p q) S := by
    simp only [liftDeg, skew, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, sum_sub_distrib]
    abel
  simp only [he, col_diff, tri_diff, mul_add, sum_add_distrib, hs, ← sum_mul, hd]
  ring

/- 在所有子集上的置换格里，逐坐标取有限个值中的最大值即可解余循环。 -/
lemma perm_primitive (w : Equiv.Perm (Fin n) → Coeff n)
    (hw : ∀ g h, w (g*h) = w g + relabel g (w h)) :
    ∃ A : Coeff n, ∀ g, w g = A - relabel g A := by
  have hmax (S : Finset (Fin n)) : ∃ g, ∀ h, w h S ≤ w g S := by
    obtain ⟨g,_,hg⟩ := univ.exists_max_image (fun h => w h S) univ_nonempty
    exact ⟨g,fun h => hg h (mem_univ h)⟩
  choose k hk using hmax
  refine ⟨fun S => w (k S) S, ?_⟩
  intro g
  funext S
  let T := S.map g.symm.toEmbedding
  change w g S = w (k S) S - w (k T) T
  have ha := hk S (g * k T)
  rw [hw] at ha
  change w g S + w (k T) T ≤ w (k S) S at ha
  have hb := hk T (g⁻¹ * k S)
  have hc := congrFun (hw g (g⁻¹ * k S)) S
  rw [mul_inv_cancel_left] at hc
  change w (k S) S = w g S + w (g⁻¹ * k S) T at hc
  omega

lemma map_complement (g : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Sᶜ.map g.toEmbedding = (S.map g.toEmbedding)ᶜ := by
  ext i
  simp only [mem_map_equiv, mem_compl]

/- 去掉二次部分后，模 K 的余循环等式成为真正的余循环等式。 -/
lemma reduce_cocycle (z : Equiv.Perm (Fin n) → Coeff n)
    (hz : ∀ g h, z (g * h) - z g - relabel g (z h) ∈ K n) :
    ∃ A : Coeff n, ∀ g, z g - (A - relabel g A) ∈ Q n := by
  let w := fun g => z g - expandPairs (z g)
  have hw : ∀ g h, w (g*h) = w g + relabel g (w h) := by
    intro g h
    have he := fixed (keel_sub (hz g h)).2
    rw [expand_sub, expand_sub, expand_act] at he
    have hr : relabel g (w h) = relabel g (z h) - relabel g (expandPairs (z h)) := rfl
    rw [hr]
    unfold w
    rw [show expandPairs (z (g*h)) = z (g*h) - z g - relabel g (z h) +
        relabel g (expandPairs (z h)) + expandPairs (z g) from by
          rw [← he]; abel]
    abel
  obtain ⟨A,hA⟩ := perm_primitive w hw
  refine ⟨A,fun g => ?_⟩
  rw [← hA g, show w g = z g - expandPairs (z g) from rfl, sub_sub_cancel]
  exact expand_mem _

/- A 与其补集的差，减去单点贡献后只依赖子集大小。 -/
lemma invariant_skew (z : Equiv.Perm (Fin n) → Coeff n) (hz : ∀ g, Boundary (z g))
    (A : Coeff n) (hA : ∀ g, z g - (A - relabel g A) ∈ Q n)
    (S T : Finset (Fin n)) (hst : S.card = T.card) :
    skew A S - (∑ i ∈ S, skew A {i}) = skew A T - (∑ i ∈ T, skew A {i}) := by
  obtain ⟨σ,rfl⟩ := Equiv.Perm.exists_map_finset_eq S T hst
  let g := σ.symm
  let f := z g - (A - relabel g A)
  have hu : z g univ = 0 := by simpa using ((hz g).1 ∅).trans (hz g).2.1
  have hfu : f univ = 0 := by simp [f, relabel, hu]
  have hs (U : Finset (Fin n)) : skew f U = skew A (U.map σ.toEmbedding) - skew A U := by
    change z g U - (A U - A (U.map σ.toEmbedding)) -
      (z g Uᶜ - (A Uᶜ - A (Uᶜ.map σ.toEmbedding))) = _
    rw [(hz g).1 U, map_complement]
    unfold skew
    abel
  have he : skew f S = ∑ i ∈ S, skew f {i} := skew_linear (hA g) hfu S
  simp only [hs, map_singleton, sum_sub_distrib] at he
  rw [sum_map]
  omega

/- 奇数个顶点时可以平移所有度数来修正奇偶性。偶数个顶点时，
   取一个等分，利用 S 与补集在同一轨道上来得到偶性。 -/
lemma parity (A : Coeff n) (d : Fin n → ℤ)
    (hinv : ∀ S T : Finset (Fin n), S.card = T.card →
      skew A S - (∑ i ∈ S, d i) = skew A T - (∑ i ∈ T, d i)) :
    ∃ c m : ℤ, (∑ i, (d i - c)) = 2 * m := by
  by_cases hn : n % 2 = 0
  · obtain ⟨S,_,hs⟩ := exists_subset_card_eq
      (show n / 2 ≤ (univ : Finset (Fin n)).card by simp; omega)
    have hcard : S.card = Sᶜ.card := by
      rw [card_compl, Fintype.card_fin]; omega
    have he := hinv S Sᶜ hcard
    have ha : skew A Sᶜ = -skew A S := by simp [skew]
    have ht := sum_add_sum_compl S d
    refine ⟨0, (∑ i ∈ S, d i) - skew A S, ?_⟩
    simp only [sub_zero]
    omega
  · refine ⟨∑ i, d i, -((n / 2 : ℕ) : ℤ) * (∑ i, d i), ?_⟩
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by omega
    rw [he]
    ring

lemma adjust {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (A : Coeff n)
    (hinv : ∀ S T : Finset (Fin n), S.card = T.card →
      skew A S - (∑ i ∈ S, skew A {i}) = skew A T - (∑ i ∈ T, skew A {i})) :
    ∃ R ∈ Q n, ∀ S T : Finset (Fin n), S.card = T.card →
      skew (A - R) S = skew (A - R) T := by
  let d := fun i => skew A {i}
  obtain ⟨c,m,he⟩ := parity A d hinv
  let e := fun i => d i - c
  let R := liftDeg o p q e m
  refine ⟨R, lift_mem hp hq hpq _ _, ?_⟩
  have hR (S : Finset (Fin n)) :
      skew (A - R) S = (skew A S - ∑ i ∈ S, skew A {i}) + (S.card : ℤ) * c + m := by
    have ha : skew (A - R) S = skew A S - skew R S := by
      simp only [skew, Pi.sub_apply]; abel
    rw [ha, skew_lift o p q e m he]
    simp only [e, d, sum_sub_distrib, sum_const, nsmul_eq_mul]
    abel
  intro S T h
  rw [hR, hR, hinv S T h, h]

/- 最后将原函数换成对称的边界系数。补集之差只依赖基数，
   所以在一对互补子集上取最小值不改变任何置换差。 -/
def symPart (D : Coeff n) : Coeff n := fun S =>
  if S.card < 2 ∨ Sᶜ.card < 2 then 0 else min (D S) (D Sᶜ)

lemma sym_boundary (D : Coeff n) : Boundary (symPart D) := by
  refine ⟨?_, by simp [symPart], fun i => by simp [symPart]⟩
  intro S
  simp only [symPart, compl_compl, or_comm, min_comm]

lemma sym_diff (D : Coeff n) (hD : ∀ S T : Finset (Fin n), S.card = T.card →
      skew D S = skew D T) (g : Equiv.Perm (Fin n)) (f : Coeff n) (hf : Boundary f)
    (hQ : f - (D - relabel g D) ∈ Q n) :
    symPart D - relabel g (symPart D) = D - relabel g D := by
  have hzero (U : Finset (Fin n)) (hu : U.card < 2) : D U - D (U.map g.symm.toEmbedding) = 0 := by
    have hf0 : f U = 0 := by
      have hc : U.card = 0 ∨ U.card = 1 := by omega
      rcases hc with h | h
      · rw [card_eq_zero.mp h, hf.2.1]
      · obtain ⟨i,rfl⟩ := card_eq_one.mp h
        exact hf.2.2 i
    have he := small hQ U hu
    simp only [Pi.sub_apply, relabel, hf0] at he
    omega
  funext S
  have he := hD S (S.map g.symm.toEmbedding) (by rw [card_map])
  simp only [skew] at he
  have hc : (S.map g.symm.toEmbedding)ᶜ.card = Sᶜ.card := by rw [← map_complement, card_map]
  simp only [Pi.sub_apply, relabel, symPart, card_map, hc]
  by_cases h : S.card < 2 ∨ Sᶜ.card < 2
  · rw [if_pos h, if_pos h, sub_self]
    rcases h with h | h
    · exact (hzero S h).symm
    · have he' := hzero Sᶜ h
      rw [map_complement] at he'
      omega
  · rw [if_neg h, if_neg h]
    omega

lemma relabel_Q (g : Equiv.Perm (Fin n)) {f : Coeff n} (hf : f ∈ Q n) :
    relabel g f ∈ Q n := by
  have he := expand_mem (relabel g f)
  rw [expand_act, fixed hf] at he
  exact he

lemma vanishing {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (z : Equiv.Perm (Fin n) → Coeff n) (hz : ∀ g, Boundary (z g))
    (hc : ∀ g h, z (g * h) - z g - relabel g (z h) ∈ K n) :
    ∃ b : Coeff n, Boundary b ∧ ∀ g, z g - (b - relabel g b) ∈ K n := by
  obtain ⟨A,hA⟩ := reduce_cocycle z hc
  obtain ⟨R,hR,hi⟩ := adjust hp hq hpq A (invariant_skew z hz A hA)
  let D := A - R
  let b := symPart D
  have hb : Boundary b := sym_boundary _
  refine ⟨b,hb,?_⟩
  intro g
  have hQ : z g - (D - relabel g D) ∈ Q n := by
    have he : relabel g D = relabel g A - relabel g R := rfl
    rw [he]
    unfold D
    convert (Q n).add_mem (hA g) ((Q n).sub_mem hR (relabel_Q g hR)) using 1
    abel
  apply (presentation hp hq hpq _).mpr
  constructor
  · intro S
    simp only [Pi.sub_apply, relabel, map_complement]
    rw [(hz g).1 S, hb.1 S, hb.1 _]
  · rw [show b - relabel g b = D - relabel g D from sym_diff D hi g _ (hz g) hQ]
    exact fixed hQ

/- 关联映射在每个顶点上的分量等于删去该点前后的总边权之差。 -/
lemma incidence_eq (a : Coeff n) (i : Fin n) : incidence a i = deg (expandPairs a) i := by
  have hsub (T : Finset (Fin n)) : T ⊆ ({i} : Finset (Fin n))ᶜ ↔ i ∉ T := by
    constructor
    · intro h hi
      exact (mem_compl.mp (h hi)) (mem_singleton_self _)
    · intro hi j hj
      rw [mem_compl, mem_singleton]
      rintro rfl
      exact hi hj
  have he : ({i} : Finset (Fin n))ᶜ.powersetCard 2 =
      ((univ : Finset (Fin n)).powersetCard 2).filter (fun T => i ∉ T) := by
    ext T
    simp [mem_powersetCard, hsub, and_comm]
  simp only [incidence, deg, expandPairs, he, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : i ∈ T <;> simp [h]

lemma incidence_ker {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (a : Coeff n) : expandPairs a ∈ K n ↔ ∀ i, incidence a i = 0 := by
  let f := expandPairs a
  have hf : f ∈ Q n := expand_mem _
  simp only [incidence_eq]
  change f ∈ K n ↔ ∀ i, deg f i = 0
  constructor
  · intro h i
    have hs := (keel_sub h).1
    have hu : f univ = 0 := by simpa using (hs ∅).trans (small hf ∅ (by simp))
    rw [deg, hu, hs {i}, small hf {i} (by simp), sub_zero]
  · intro hd
    have h0 := small hf ∅ (by simp)
    have he := skew_eq hf univ
    simp only [skew, compl_univ, h0, hd, sum_const_zero] at he
    have hu : f univ = 0 := by omega
    simpa [liftDeg, hd, hu] using normal hp hq hpq hf

lemma stable {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (r : Coeff n) (hr : r ∈ K n) :
    Boundary r ∧ expandPairs r = r ∧ ∀ g, relabel g r ∈ K n := by
  obtain ⟨hs,hQ⟩ := keel_sub hr
  refine ⟨⟨hs,small hQ ∅ (by simp),fun i => small hQ {i} (by simp)⟩,fixed hQ,?_⟩
  intro g
  apply (presentation hp hq hpq _).mpr
  refine ⟨?_, fixed (relabel_Q g hQ)⟩
  intro S
  simp only [relabel, map_complement]
  exact hs _

end KeelProof

open KeelProof

theorem OMA.solution : type_of% @OMA.S_mo_351421_c2.main := by
  intro n hn
  let o : Fin n := ⟨0, by omega⟩
  let p : Fin n := ⟨1, by omega⟩
  let q : Fin n := ⟨2, by omega⟩
  have hp : p ≠ o := fun h => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)
  have hq : q ≠ o := fun h => (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)
  have hpq : p ≠ q := fun h => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
  refine ⟨stable hp hq hpq, ?_, vanishing hp hq hpq⟩
  intro a
  refine ⟨?_, incidence_ker hp hq hpq a, fun g => expand_act g a⟩
  intro T hT
  rw [expandPairs, ← hT, powersetCard_self, sum_singleton]

