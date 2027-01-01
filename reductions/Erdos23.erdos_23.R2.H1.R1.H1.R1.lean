import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1

-- Reduction Erdos23.erdos_23.R2.H1.R1.H1.R1 of step Erdos23.erdos_23.R2.H1.R1.H1
-- Credit: @para1lel

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1

-- Credit: @aptimass

open SimpleGraph Finset
open scoped Classical

/-!
# Erdős 23, low density with an additive edge allowance

For order 5n and m ≤ 3n²+2, use nb copies of each vertex and add 2b
isolated vertices. This gives order N=(5n²+2)b. The density is below
6/25, and N² is strictly below 25(n²+1)(nb)². An asymptotic cut
with sufficiently small error therefore rounds to an exact cut.

We also exclude a second-moment range. For disjoint independent sets
A,B there are two cuts: take their union, or put them on opposite sides
and assign all other vertices by independent fair coins. An edgewise
identity shows that if the graph has no cut of cost ≤ N²/25 then
5 times the total degree in A and B is less than 15m−N². Apply this to
neighborhoods of adjacent vertices. With H2 the remaining range satisfies
10 Σ d² + N³ < 15Nm, hence 40m² + N⁴ < 15N²m by Cauchy.

H1 is an asymptotic consequence of the low-density theorem of Balogh,
Clemen and Lidický (arXiv:2103.14179, Thm 2(c)). Its formalization remains open.
H2 is a graph moment inequality independent of the density theorem.
-/

/-- A small-error estimate on the sparse band with bounded second moment.
The sum counts each uncut edge twice. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ B : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let N := Fintype.card V
    let m := G.edgeFinset.card
    B ≤ N → G.CliqueFree 3 → 25*m ≤ 3*N^2 →
    10 * (∑ x, G.degree x ^ 2) + N^3 < 15*N*m →
    ∃ c : V → Bool, 25*k * (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0)
      ≤ 2*(k+1)*N^2

/-- Some edge has combined neighborhood degree sum at least twice
the mean square degree. No triangle-free hypothesis is needed. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 0 < G.edgeFinset.card →
    ∃ x y, G.Adj x y ∧
      2 * (∑ v, G.degree v ^ 2) ≤ Fintype.card V *
        ((∑ v ∈ G.neighborFinset x, G.degree v) + ∑ v ∈ G.neighborFinset y, G.degree v)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/Erdos23.erdos_23.R3.lean#L48-L63 (via LTS Wiki)
lemma pair_sum {V T : Type} [Fintype V] [Fintype T] (u v : V) (hne : u ≠ v)
    (q : T → T → ℕ) :
    Fintype.card T ^ 2 * (∑ f : V → T, q (f u) (f v)) =
      Fintype.card (V → T) * ∑ i, ∑ j, q i j := by
  classical
  let v' : {w : V // w ≠ u} := ⟨v, hne.symm⟩
  let R := {w : {w : V // w ≠ u} // w ≠ v'} → T
  let e : (V → T) ≃ T × T × R :=
    (Equiv.funSplitAt u T).trans ((Equiv.refl T).prodCongr (Equiv.funSplitAt v' T))
  have count := Fintype.card_congr e
  simp only [Fintype.card_prod] at count
  have reindex := e.sum_comp (fun z => q z.1 z.2.1)
  change (∑ f : V → T, q (f u) (f v)) = _ at reindex
  rw [reindex, count]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, smul_eq_mul, ← mul_sum]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/Erdos23.erdos_23.R3.lean#L67-L106 (via LTS Wiki)
lemma round_cut {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (G : SimpleGraph V) (c : V × T → Bool) :
    ∃ d : V → Bool,
      Fintype.card T ^ 2 * (∑ u, ∑ v, if G.Adj u v ∧ d u = d v then 1 else 0) ≤
        ∑ u : V × T, ∑ v : V × T, if G.Adj u.1 v.1 ∧ c u = c v then 1 else 0 := by
  classical
  let loss {W : Type} [Fintype W] (J : SimpleGraph W) (b : W → Bool) : ℕ :=
    ∑ u, ∑ v, if J.Adj u v ∧ b u = b v then 1 else 0
  let w (u v : V) (i j : T) : ℕ := if G.Adj u v ∧ c (u,i) = c (v,j) then 1 else 0
  let D := Fintype.card (V → T)
  let t := Fintype.card T
  have per (u v : V) :
      t ^ 2 * (∑ f : V → T, w u v (f u) (f v)) = D * ∑ i, ∑ j, w u v i j := by
    by_cases h : u = v
    · subst v
      simp [w]
    · exact pair_sum u v h (w u v)
  let L (f : V → T) := loss G (fun v => c (v, f v))
  have expandL (f : V → T) : L f = ∑ u, ∑ v, w u v (f u) (f v) := rfl
  have expandG : loss (G.comap Prod.fst) c = ∑ u, ∑ v, ∑ i, ∑ j, w u v i j := by
    simp only [loss, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    exact sum_comm
  have total : (∑ f, t ^ 2 * L f) = D * loss (G.comap Prod.fst) c := by
    simp only [expandL, expandG, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simpa only [mul_sum] using per u v
  obtain ⟨f, _, hf⟩ := exists_min_image (univ : Finset (V → T)) L univ_nonempty
  refine ⟨fun v => c (v, f v), ?_⟩
  have le : D * (t ^ 2 * L f) ≤ D * loss (G.comap Prod.fst) c := by
    rw [← total]
    calc D * (t ^ 2 * L f) = ∑ _g : V → T, t ^ 2 * L f := by simp [D]
         _ ≤ _ := sum_le_sum fun g _ => Nat.mul_le_mul_left _ (hf g (mem_univ _))
  exact Nat.le_of_mul_le_mul_left le Fintype.card_pos

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/Erdos23.erdos_23.R3.lean#L121-L127 (via LTS Wiki)
lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

/-- Jointly analyze the cut taking A and B together and the rounded cut
placing A and B on opposite sides with fair coins for the other vertices. -/
lemma pair_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (bad : ∀ c : V → Bool, 2 * Fintype.card V ^ 2 <
      25 * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0))
    (A B : Finset V) (dis : Disjoint A B)
    (ha : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hb : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    5 * ((∑ v ∈ A, G.degree v) + ∑ v ∈ B, G.degree v) + Fintype.card V ^ 2 <
      15 * G.edgeFinset.card := by
  let D := A ∪ B
  let j (u : V) := decide (u ∈ D)
  let c (z : V × Bool) := if z.1 ∈ A then true else if z.1 ∈ B then false else z.2
  let w (u v : V) (i k : Bool) :=
    if G.Adj u v ∧ c (u,i) = c (v,k) then (1 : ℕ) else 0
  let b (u v : V) := if u ∈ D ∧ G.Adj u v then (1 : ℕ) else 0
  have inc : (∑ u, ∑ v, b u v) = (∑ v ∈ A, G.degree v) + ∑ v ∈ B, G.degree v := by
    rw [← sum_union dis]
    change _ = ∑ u ∈ D, G.degree u
    rw [show D = univ.filter (· ∈ D) by ext; simp, sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases hu : u ∈ D
    · simp [b,hu,← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,sum_boole]
    · simp [b,hu]
  have local_eq (u v : V) :
      (if G.Adj u v ∧ j u = j v then 1 else 0) + (∑ i, ∑ k, w u v i k) +
        b u v + b v u = 3 * (if G.Adj u v then 1 else 0) := by
    by_cases h : G.Adj u v
    · have hu : u ∈ A → u ∉ B := fun h => Finset.disjoint_left.mp dis h
      have hv : v ∈ A → v ∉ B := fun h => Finset.disjoint_left.mp dis h
      have auv (a : u ∈ A) (a' : v ∈ A) := ha u a v a' h
      have buv (b : u ∈ B) (b' : v ∈ B) := hb u b v b' h
      by_cases ua : u ∈ A <;> by_cases ub : u ∈ B <;>
        by_cases va : v ∈ A <;> by_cases vb : v ∈ B <;>
          first
          | exact (hu ua ub).elim
          | exact (hv va vb).elim
          | exact (auv ua va).elim
          | exact (buv ub vb).elim
          | simp [D,j,c,w,b,h,h.symm,ua,ub,va,vb]
    · have h' : ¬ G.Adj v u := fun g => h g.symm
      simp [w,b,h,h']
  have total := sum_congr (s₁ := univ) rfl fun u _ =>
    sum_congr (s₁ := univ) rfl fun v _ => local_eq u v
  have rev : (∑ u, ∑ v, b v u) = ∑ u, ∑ v, b u v := sum_comm
  simp only [sum_add_distrib, ← mul_sum, rev, inc, edge_sum] at total
  obtain ⟨d, hd⟩ := round_cut G c
  have expand :
      (∑ u : V × Bool, ∑ v : V × Bool, if G.Adj u.1 v.1 ∧ c u = c v then 1 else 0) =
      ∑ u, ∑ v, ∑ i, ∑ k, w u v i k := by
    simp only [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [expand, Fintype.card_bool] at hd
  have := bad d
  have := bad j
  omega

lemma sparse (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      B ≤ Fintype.card V → G.CliqueFree 3 → 25 * G.edgeFinset.card ≤ 3 * Fintype.card V ^ 2 →
      ∃ c : V → Bool, 25*k * (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0)
        ≤ 2*(k+1)*Fintype.card V^2 := by
  obtain ⟨B,h⟩ := h₁ k hk
  refine ⟨B, fun V inst G hB ht he => ?_⟩
  by_contra! bad
  have strong (c : V → Bool) : 2 * Fintype.card V ^ 2 <
      25 * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0) := by
    by_contra! h'
    have := Nat.mul_le_mul_left k h'
    nlinarith only [this,bad c,Nat.zero_le (Fintype.card V ^ 2)]
  have hm : 0 < G.edgeFinset.card := by
    have hh := strong (fun _ => false)
    simp only [and_true, edge_sum] at hh
    omega
  obtain ⟨x,y,hxy,hdeg⟩ := h₂ V G hm
  have ind (x : V) : ∀ a ∈ G.neighborFinset x, ∀ b ∈ G.neighborFinset x, ¬ G.Adj a b :=
    fun a ha b hb hab => ht {x,a,b}
      (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset ..).mp ha,(mem_neighborFinset ..).mp hb,hab⟩)
  have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact ht {x,y,z} (is3Clique_triple_iff.mpr
      ⟨hxy,(mem_neighborFinset ..).mp hz,(mem_neighborFinset ..).mp hz'⟩)
  have lim := pair_bound G strong _ _ dis (ind x) (ind y)
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨c,hc⟩ := h V G hB ht he (by
    nlinarith only [hdeg,Nat.mul_lt_mul_of_pos_left lim pos])
  exact (bad c).not_ge hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/Erdos23.erdos_23.R3.lean#L129-L176 (via LTS Wiki)
lemma loss_eq {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    let S := univ.filter (fun u => c u = true)
    (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0) =
      2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
  intro S
  let M : SimpleGraph V := {
    Adj := fun i j => G.Adj i j ∧ c i=c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have eq : M.edgeFinset = G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [mem_filter,mem_edgeFinset,mem_edgeSet,OMA.R_Erdos23_erdos_23_R2.same_mk]
      change (G.Adj x y ∧ c x = c y) ↔ G.Adj x y ∧ (x ∈ S ↔ y ∈ S)
      cases hx : c x <;> cases hy : c y <;> simp [S,hx,hy]
  rw [←eq, ← edge_sum M]

/-- Scaling a vertex set by nb and adding 2b isolated vertices absorbs
the additive two in the edge budget and preserves a strict rounding gap. -/
lemma slack (n : ℕ) (hn : 0 < n) :
    let k := (5*n^2+2)^2 + 1
    (k+1) * (5*n^2+2)^2 < 25 * k * n^2 * (n^2+1) := by
  intro k
  have hk : k ≤ 25*n^2*(n^2+1) := by
    dsimp [k]
    nlinarith only [show 1 ≤ n^2 from Nat.one_le_pow _ _ hn]
  have := Nat.mul_le_mul_left k hk
  dsimp only [k] at *
  nlinarith only [this]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/Erdos23.erdos_23.R3.lean#L178-L250 (via LTS Wiki)
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2_H1_R1.H1 := by
  intro h₁ h₂ n V inst hcard G ht _ _ hmax _ _ vertex
  obtain ⟨v,_⟩ := vertex
  have hn : 0 < n := by
    have := Fintype.card_pos_iff.mpr (Nonempty.intro v)
    omega
  let k := (5*n^2+2)^2 + 1
  obtain ⟨B, bound⟩ := sparse h₁ h₂ k (Nat.succ_pos _)
  let b := B+1
  have hb : 0 < b := Nat.succ_pos _
  let t := n*b
  let : NeZero t := ⟨(Nat.mul_pos hn hb).ne'⟩
  let W := (V × Fin t) ⊕ Fin (2*b)
  let F : SimpleGraph W := (G.comap Prod.fst) ⊕g ⊥
  have hN : Fintype.card W = (5*n^2+2)*b := by
    simp only [W,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hcard,t]
    ring
  have large : B ≤ Fintype.card W := by
    rw [hN]
    exact (show B ≤ b by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hf : F.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp hs
    cases x <;> cases y <;> cases z <;> simp [F] at hxy hxz hyz
    exact ht _ (is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
  have edges : F.edgeFinset.card = t^2 * G.edgeFinset.card := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← edge_sum F,mul_left_comm,←edge_sum G]
    change (∑ x : (V × Fin t) ⊕ Fin (2*b), ∑ y : (V × Fin t) ⊕ Fin (2*b),
      if F.Adj x y then 1 else 0) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [F,← mul_sum, -sum_boole]
    simp only [pow_two, mul_sum, mul_ite, mul_one, mul_zero]
  have sparseF : 25*F.edgeFinset.card ≤ 3*Fintype.card W^2 := by
    rw [edges,hN]
    apply (Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left (t^2) hmax)).trans
    dsimp only [t]
    nlinarith only [Nat.zero_le (n^2*b^2), Nat.zero_le (b^2)]
  obtain ⟨c,hc⟩ := bound W F large hf sparseF
  rw [hN] at hc
  obtain ⟨d,hd⟩ := round_cut G (fun z : V × Fin t => c (Sum.inl z))
  rw [Fintype.card_fin,loss_eq] at hd
  let S := univ.filter (fun u => d u = true)
  refine ⟨S, ?_⟩
  let L := (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card
  change L ≤ n^2
  have restricted : t^2 * (2*L) ≤
      ∑ x, ∑ y, if F.Adj x y ∧ c x = c y then 1 else 0 := by
    apply hd.trans
    rw [Fintype.sum_sum_type]
    apply le_trans _ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro u _
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  by_contra! fail
  have bad := Nat.mul_le_mul_left (25*k*t^2*2) (show n^2+1 ≤ L by omega)
  have good := Nat.mul_lt_mul_of_pos_right (slack n hn) (pow_pos hb 2)
  change (k+1)*(5*n^2+2)^2*b^2 < 25*k*n^2*(n^2+1)*b^2 at good
  have hle := Nat.mul_le_mul_left (25*k) restricted
  dsimp only [t] at bad hle
  nlinarith only [good,hc,bad,hle]

end OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1
