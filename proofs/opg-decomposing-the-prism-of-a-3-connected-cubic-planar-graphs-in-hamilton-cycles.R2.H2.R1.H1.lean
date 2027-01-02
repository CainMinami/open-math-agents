import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1

noncomputable section
open SimpleGraph Set
open scoped unitInterval
namespace OMA.ChordPages

/-!
Track the change of a logarithm of the displacement from a test point.
On a pair of disjoint arcs the displacement has a logarithm on the
whole parameter square. Comparing its four corners gives reciprocity.
-/

open Complex (exp)
open Classical

private instance : ContractibleSpace I :=
  (convex_Icc 0 1).contractibleSpace ⟨_, (0 : I).2⟩

private instance : LocallyPathConnectedSpace I := (convex_Icc 0 1).locallyPathConnectedSpace

private theorem liftLog {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, ℂ)) (h : ∀ t, f t ≠ 0) :
    ∃ g : C(X, ℂ), ∀ t, exp (g t) = f t := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (Complex.exp_log (h x)) h
  exact ⟨g, congrFun hg⟩

private def changeLog (p : C(I, ℂ)) (x : ℂ) : ℂ :=
  if h : ∃ l : C(I, ℂ), ∀ t, exp (l t) = p t - x then h.choose 1 - h.choose 0 else 0

private theorem change_eq (p : C(I, ℂ)) (x : ℂ) (g : C(I, ℂ))
    (hg : ∀ t, exp (g t) = p t - x) : changeLog p x = g 1 - g 0 := by
  have h : ∃ l : C(I, ℂ), ∀ t, exp (l t) = p t - x := ⟨g,hg⟩
  rw [changeLog, dif_pos h]
  have hl := h.choose_spec
  generalize h.choose = l at hl ⊢
  have := Complex.isCoveringMap_exp.const_of_comp (g := fun t => l t - g t) (by fun_prop)
    (fun _ _ => Subtype.ext (by simp [Complex.exp_sub, hl, ← hg, Complex.exp_ne_zero])) 1 0
  linear_combination this

private theorem arc_recip (p q : C(I, ℂ)) (h : ∀ s t, p s ≠ q t) :
    changeLog q (p 0) - changeLog q (p 1) =
      changeLog p (q 0) - changeLog p (q 1) := by
  obtain ⟨g,hg⟩ := liftLog ⟨fun t : I × I => q t.2 - p t.1, by fun_prop⟩
    fun t => sub_ne_zero.mpr (h _ _).symm
  have hq (s : I) : changeLog q (p s) = g (s,1) - g (s,0) :=
    change_eq q (p s) ⟨fun t => g (s,t), by fun_prop⟩ fun t => hg (s,t)
  have hp (t : I) : changeLog p (q t) = g (1,t) - g (0,t) :=
    (change_eq p (q t) ⟨fun s => g (s,t) + Real.pi * Complex.I, by fun_prop⟩
      (by simp [Complex.exp_add, hg])).trans (add_sub_add_right_eq_sub ..)
  rw [hq, hq, hp, hp]
  ring

private inductive Chain : ℂ → ℂ → Set ℂ → (ℂ → ℂ) → Prop
  | point {a S} : a ∈ S → Chain a a S 0
  | arc {a b S} (p : C(I, ℂ)) : p 0 = a → p 1 = b → (∀ t, p t ∈ S) →
      Chain a b S (changeLog p)
  | append {a b c S T u v} : Chain a b S u → Chain b c T v → Chain a c (S ∪ T) (u + v)

variable {a b c d : ℂ} {S T : Set ℂ} {u v : ℂ → ℂ}

private theorem Chain.ends (p : Chain a b S u) : a ∈ S ∧ b ∈ S := by
  induction p <;> subst_vars <;> simp_all

private theorem Chain.ex (p : Chain a b S u) {x : ℂ} (h : x ∉ S) :
    exp (u x) = (b-x)/(a-x) := by
  induction p with
  | point m => simp [div_self (sub_ne_zero.mpr (ne_of_mem_of_not_mem m h))]
  | arc p e f m =>
    obtain ⟨g,hg⟩ := liftLog ⟨fun t => p t - x, by fun_prop⟩
      fun t => sub_ne_zero.mpr (ne_of_mem_of_not_mem (m t) h)
    simp [change_eq p x g hg, Complex.exp_sub, hg, e, f]
  | append p _ i j =>
    rw [Pi.add_apply, Complex.exp_add, i (h ∘ .inl), j (h ∘ .inr), mul_comm, div_mul_div_cancel₀]
    exact sub_ne_zero.mpr (ne_of_mem_of_not_mem (mem_union_left _ p.ends.2) h)

private theorem Chain.recip (p : Chain a b S u) (q : Chain c d T v)
    (h : Disjoint S T) : v a - v b = u c - u d := by
  induction p with
  | point => simp
  | append _ _ i j =>
    simp only [disjoint_union_left, Pi.add_apply] at *
    linear_combination i h.1 + j h.2
  | arc p e f m =>
    subst_vars
    induction q with
    | point => simp
    | append _ _ i j =>
      simp only [disjoint_union_right, Pi.add_apply] at *
      linear_combination i h.1 + j h.2
    | arc q e f k =>
      subst_vars
      exact arc_recip p q fun s t => h.ne_of_mem (m s) (k t)

private def page (w : ℂ → ℂ) (x : ℂ) : Bool := decide (exp (w x / 2) = 1)

/-- In cyclic order a,b,c,d, let x lie on the chord ac and y on bd.
The four half-chords and the three pairs of opposite edges of the
subdivided complete graph give seven reciprocity identities. -/
private theorem crossing {x y : ℂ} {P Q R L U V M N : Set ℂ}
    {p q r l m n w : ℂ → ℂ}
    (hp : Chain a b P p) (hq : Chain b c Q q)
    (hr : Chain c d R r) (hl : Chain d a L l)
    (hu : Chain a x U u) (hv : Chain x c V v)
    (hm : Chain b y M m) (hn : Chain y d N n)
    (hw : w = q + r + (l + p))
    (hpr : Disjoint P R) (hql : Disjoint Q L)
    (hU : Disjoint U (Q ∪ R)) (hV : Disjoint V (L ∪ P))
    (hM : Disjoint M (R ∪ L)) (hN : Disjoint N (P ∪ Q))
    (hch : Disjoint (U ∪ V) (M ∪ N)) : page w x ≠ page w y := by
  have loop := (hq.append hr).append (hl.append hp)
  have hx : x ∉ Q ∪ R ∪ (L ∪ P) := fun h =>
    h.elim (hU.notMem_of_mem_left hu.ends.2) (hV.notMem_of_mem_left hv.ends.1)
  have h1 := hu.recip (hq.append hr) hU
  have h2 := hv.recip (hl.append hp) hV
  have h3 := hm.recip (hr.append hl) hM
  have h4 := hn.recip (hp.append hq) hN
  have h5 := (hu.append hv).recip (hm.append hn) hch
  have h6 := hp.recip hr hpr
  have h7 := hq.recip hl hql
  have key : w x / 2 + w y / 2 = r b + p c + l c + q d := by
    simp only [hw, Pi.add_apply] at *
    linear_combination (-h1 + h2 - h3 + h4 + h5 + h6 + h7) / 2
  have product : exp (w x / 2) * exp (w y / 2) = -1 := by
    rw [← Complex.exp_add, key, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      hr.ex (hpr.notMem_of_mem_left hp.ends.2), hp.ex (hpr.notMem_of_mem_right hr.ends.1),
      hl.ex (hql.notMem_of_mem_left hq.ends.2), hq.ex (hql.notMem_of_mem_right hl.ends.1)]
    have := sub_ne_zero.mpr (hpr.ne_of_mem hp.ends.2 hr.ends.1).symm
    have := sub_ne_zero.mpr (hpr.ne_of_mem hp.ends.1 hr.ends.1)
    have := sub_ne_zero.mpr (hql.ne_of_mem hq.ends.2 hl.ends.1).symm
    have := sub_ne_zero.mpr (hpr.ne_of_mem hp.ends.2 hr.ends.2)
    field_simp
    ring
  have sq : exp (w x / 2) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, hw, loop.ex hx]
    exact div_self (sub_ne_zero.mpr (ne_of_mem_of_not_mem loop.ends.1 hx))
  simp only [page, ne_eq, decide_eq_decide]
  intro he
  rcases sq_eq_one_iff.mp sq with h | h <;> norm_num [h] at he product <;>
    norm_num [he] at product

/-! Label a drawn vertex by itself and an interior edge point by
both ends of its edge. These labels control all disjointness tests. -/

variable {n : ℕ}

private structure Stroke (z : Fin n → ℂ) (mark : ℂ → Set (Fin n))
    (i j : Fin n) where
  path : C(I, ℂ)
  start : path 0 = z i
  stop : path 1 = z j
  inside : ∀ t : I, (t : ℝ) ∈ Ioo 0 1 → mark (path t) = {i,j}

variable {z : Fin n → ℂ} {mark : ℂ → Set (Fin n)} {i j : Fin n}

private def zone (mark : ℂ → Set (Fin n)) (K F : Set (Fin n)) : Set ℂ :=
  {x | (mark x ∩ K).Nonempty ∧ mark x ⊆ F}

private theorem sep {K F K' F' : Set (Fin n)} (h : ∀ k ∈ F, k ∈ K → k ∉ F') :
    Disjoint (zone mark K F) (zone mark K' F') :=
  Set.disjoint_left.mpr fun _ ⟨⟨k,hk,hK⟩, hF⟩ hy => h k (hF hk) hK (hy.2 hk)

private theorem Stroke.full (e : Stroke z mark i j) (hz : ∀ k, mark (z k) = {k})
    {A : Set (Fin n)} (hi : i ∈ A) (hj : j ∈ A) :
    Chain (z i) (z j) (zone mark univ A) (changeLog e.path) := by
  refine .arc e.path e.start e.stop fun t => ?_
  by_cases h : t = 0
  · simp [zone, h, e.start, hz, hi]
  by_cases k : t = 1
  · simp [zone, k, e.stop, hz, hj]
  rw [zone, mem_ofPred_eq,
    e.inside t ⟨unitInterval.pos_iff_ne_zero.mpr h, unitInterval.lt_one_iff_ne_one.mpr k⟩]
  exact ⟨⟨i, by simp⟩, pair_subset hi hj⟩

private def mid : I := ⟨2⁻¹, by norm_num, by norm_num⟩

private theorem Stroke.halves (e : Stroke z mark i j) (hz : ∀ k, mark (z k) = {k}) :
    ∃ u v, Chain (z i) (e.path mid) (zone mark {i} {i,j}) u ∧
      Chain (e.path mid) (z j) (zone mark {j} {j,i}) v := by
  let f : C(I, I) := ⟨fun t => ⟨t/2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  let g : C(I, I) := ⟨fun t => ⟨(t+1)/2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  have f₀ : f 0 = 0 := Subtype.ext (by norm_num [f])
  have f₁ : f 1 = mid := Subtype.ext (by norm_num [f, mid])
  have g₀ : g 0 = mid := Subtype.ext (by norm_num [g, mid])
  have g₁ : g 1 = 1 := Subtype.ext (by norm_num [g])
  refine ⟨_, _, .arc (e.path.comp f) ((congrArg e.path f₀).trans e.start) (congrArg e.path f₁)
    fun t => ?_, .arc (e.path.comp g) (congrArg e.path g₀) ((congrArg e.path g₁).trans e.stop)
    fun t => ?_⟩
  · by_cases h : t = 0
    · simp [zone, h, f₀, e.start, hz]
    have : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr h
    rw [zone, mem_ofPred_eq, ContinuousMap.comp_apply,
      e.inside _ (show (t : ℝ)/2 ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [t.2.2])]
    simp
  · by_cases h : t = 1
    · simp [zone, h, g₁, e.stop, hz]
    have : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr h
    rw [zone, mem_ofPred_eq, ContinuousMap.comp_apply,
      e.inside _ (show ((t : ℝ)+1)/2 ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [t.2.1]), pair_comm]
    simp

private theorem boundary (hn : 3 ≤ n) (hz : ∀ k, mark (z k) = {k})
    (edges : ∀ i j, (cycleGraph n).Adj i j → Nonempty (Stroke z mark i j)) :
    ∃ W : ℕ → ℂ → ℂ,
      (∀ i j : Fin n, i ≤ j → Chain (z i) (z j) (zone mark univ (Icc i j)) (W j - W i)) ∧
      (∀ i j : Fin n, Chain (z i) (z j) (zone mark univ (Ici i ∪ Iic j))
        ((W n - W i) + (W j - W 0))) := by
  have : NeZero n := ⟨by omega⟩
  let b := Fin.ofNat n
  have hv (k) (h : k < n) : (b k).val = k := Nat.mod_eq_of_lt h
  have e (k) := Classical.choice (edges (b k) (b (k+1)) (cycleGraph_adj'.mpr (.inr (by
    rw [show b (k+1) - b k = b 1 from sub_eq_iff_eq_add'.mpr (Fin.ext (by simp [b, Fin.val_add]))]
    exact hv 1 (by omega)))))
  let W := fun k => ∑ t ∈ Finset.range k, changeLog (e t).path
  have seg (a c : ℕ) (h : a ≤ c) (A : Set (Fin n)) (ha : ∀ k, a ≤ k → k ≤ c → b k ∈ A) :
      Chain (z (b a)) (z (b c)) (zone mark univ A) (W c - W a) := by
    induction c, h using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact .point (by simpa [zone, hz] using ha a le_rfl le_rfl)
    | succ c h ih =>
      have := (ih fun k hk hkc => ha k hk (by omega)).append
        ((e c).full hz (ha c h (by omega)) (ha (c+1) (by omega) le_rfl))
      simpa only [W, union_self, Finset.sum_range_succ, add_sub_right_comm] using this
  refine ⟨W, fun i j hij => ?_, fun i j => ?_⟩
  · simpa [b] using seg i j hij (Icc i j) fun k _ _ => by
      have := hv k (by omega)
      constructor <;> omega
  · have bn : b n = b 0 := Fin.ext (by simp [b])
    have p := seg i n i.isLt.le (Ici i ∪ Iic j) fun k hk hkn => by
      by_cases h : k = n
      · rw [h, bn]
        exact .inr (Fin.zero_le j)
      have := hv k (by omega)
      exact .inl (show i ≤ b k by omega)
    have q := seg 0 j (Nat.zero_le _) (Ici i ∪ Iic j) fun k _ _ => by
      have := hv k (by omega)
      exact .inr (show b k ≤ j by omega)
    rw [bn] at p
    simpa [b] using p.append q

/-- The telescoping boundary sum is independent of the two selected
chords. Label each chord using the midpoint taken from its lower end. -/
private theorem assign (hn : 3 ≤ n) (p : Fin n → Fin n) (hp : Function.Involutive p)
    (hz : ∀ k, mark (z k) = {k})
    (edges : ∀ i j, (cycleGraph n).Adj i j ∨ p i = j → Nonempty (Stroke z mark i j)) :
    ∃ col : Fin n → Bool, (∀ i, col (p i) = col i) ∧
      ∀ i j, i < j → j < p i → p i < p j → col i ≠ col j := by
  obtain ⟨W, seg, wrap⟩ := boundary hn hz fun i j h => edges i j (.inl h)
  let chord i := Classical.choice (edges i (p i) (.inr rfl))
  refine ⟨fun i => page (W n - W 0) ((chord (min i (p i))).path mid), fun i => ?_,
    fun i j h₁ h₂ h₃ => ?_⟩
  · dsimp only
    rw [hp, min_comm]
  dsimp only
  rw [min_eq_left (h₁.trans h₂).le, min_eq_left (h₂.trans h₃).le]
  obtain ⟨u,v,hu,hv⟩ := (chord i).halves hz
  obtain ⟨m,r,hm,hr⟩ := (chord j).halves hz
  refine crossing (seg i j h₁.le) (seg j (p i) h₂.le) (seg (p i) (p j) h₃.le)
    (wrap (p j) i) hu hv hm hr (by abel) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals repeat' first | apply Disjoint.union_left | apply Disjoint.union_right
  all_goals exact sep fun k => by simp; omega

end OMA.ChordPages

open OMA.ChordPages in
theorem OMA.solution : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1.H1 := by
  intro n G p hp _ hn _ ⟨f⟩ ⟨pos, arc, hinj, _, he, hav, haa⟩
  let toC := Complex.equivRealProdCLM.symm
  let z := fun i => toC (pos (f i))
  let mark := fun x : ℂ => {i : Fin n | x = z i ∨ ∃ (e : G.edgeSet) (t : I),
    (t : ℝ) ∈ Ioo 0 1 ∧ x = toC (arc e t) ∧ f i ∈ (e : Sym2 (Fin n))}
  have hz (i) : mark (z i) = {i} := by
    ext j
    refine ⟨?_, fun h => .inl (by rw [h])⟩
    rintro (h | ⟨e,t,ht,h,-⟩)
    exacts [(hinj.comp f.injective (toC.injective h)).symm,
      (hav e t ht _ (toC.injective h).symm).elim]
  obtain ⟨col, hcol, hcross⟩ := assign hn p hp hz fun i j h => by
    let e : G.edgeSet := ⟨s(f i, f j), f.map_rel_iff.mpr h⟩
    have interior (t : I) (ht : (t : ℝ) ∈ Ioo 0 1) : mark (toC (arc e t)) = {i,j} := by
      ext k
      refine ⟨?_, fun hk => .inr ⟨e,t,ht,rfl,
        Sym2.mem_iff.mpr (hk.imp (congrArg f) (congrArg f))⟩⟩
      rintro (h | ⟨e',s,hs,h,hk⟩)
      · exact (hav e t ht _ (toC.injective h)).elim
      · obtain rfl : e = e' := by_contra fun ne => haa e e' ne t s ht hs (toC.injective h)
        exact (Sym2.mem_iff.mp hk).imp (f.injective ·) (f.injective ·)
    rcases Sym2.eq_iff.mp (he e) with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
    · exact ⟨⟨⟨fun t => toC (arc e t), by fun_prop⟩,
        congrArg toC e₀.symm, congrArg toC e₁.symm, interior⟩⟩
    · exact ⟨⟨⟨fun t => toC (arc e (σ t)), by fun_prop⟩, by simp [z, e₁], by simp [z, e₀],
        fun t ht => interior (σ t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩⟩⟩
  exact ⟨col, hcol, fun i j h => h.elim (fun ⟨a,b,c⟩ => hcross i j a b c)
    fun ⟨a,b,c⟩ => (hcross j i a b c).symm⟩

end
