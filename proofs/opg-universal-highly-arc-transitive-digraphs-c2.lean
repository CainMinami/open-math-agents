import OMAStatements.S_opg_universal_highly_arc_transitive_digraphs_c2

/-!
采用 DeVos、Mohar、Šámal 的构造 G₃,₃（arXiv:1110.2945，定理 2.1）。
三正则树的边与自由积 C₃ * C₃ 的元素一一对应，两个因子的陪集对应树上两类顶点。
-/

section

open OMA.S_opg_universal_highly_arc_transitive_digraphs_c2 Monoid CoprodI Word

abbrev C (_ : Bool) := Multiplicative (ZMod 3)

def D : Digraph (CoprodI C) where
  Adj u v := ∃ p : ∀ i, C i, (∀ i, p i ≠ 1) ∧ v = of (p false) * of (p true) * u

/-- 按后缀长度和因子决定每个字母上作用的自同构。 -/
def tw (f : ℕ → ∀ i, MulAut (C i)) : List (Σ i, C i) → List (Σ i, C i)
  | [] => []
  | x :: l => ⟨x.1, f l.length x.1 x.2⟩ :: tw f l

variable (f : ℕ → ∀ i, MulAut (C i))

theorem tw_length l : (tw f l).length = l.length := by induction l <;> simp [tw, *]

theorem tw_fst l : (tw f l).map Sigma.fst = l.map Sigma.fst := by induction l <;> simp [tw, *]

def T (w : Word C) : Word C where
  toList := tw f w.toList
  ne_one := by
    have := w.ne_one
    generalize w.toList = l at this ⊢
    induction l <;> simp_all [tw]
  chain_ne := (List.isChain_map Sigma.fst).1
    (by rw [tw_fst]; exact (List.isChain_map (R := (· ≠ ·)) Sigma.fst).2 w.chain_ne)

theorem TT (w : Word C) : T f⁻¹ (T f w) = w := by
  ext1
  show tw f⁻¹ (tw f w.toList) = w.toList
  induction w.toList <;> simp_all [tw, tw_length]

def Φ : CoprodI C ≃ CoprodI C :=
  Word.equiv.symm.permCongr ⟨T f, T f⁻¹, TT f, fun w => by simpa using TT f⁻¹ w⟩

theorem T_cons {i} (y : C i) (t : Word C) (ht : t.fstIdx ≠ some i) :
    T f (of y • t) = of (i := i) (f t.toList.length i y) • T f t := by
  by_cases hy : y = 1
  · simp [hy]
  rw [← cons_eq_smul (h1 := ht) (h2 := hy), ← cons_eq_smul (h2 := by simpa)
    (h1 := by simpa [fstIdx, T, ← List.head?_map, tw_fst] using ht)]
  rfl

theorem Φ_mul {i} (x : C i) (z : CoprodI C) : ∃ n, Φ f (of x * z) = of (f n i x) * Φ f z := by
  have e := equivPair_head_smul_equivPair_tail (i := i) (z • empty : Word C)
  generalize equivPair i (z • empty : Word C) = p at e
  refine ⟨p.tail.toList.length, ?_⟩
  show (T f ((of x * z) • empty)).prod = _ * (T f (z • empty)).prod
  rw [mul_smul, ← e, ← mul_smul, ← map_mul, T_cons f _ _ p.fstIdx_ne, T_cons f _ _ p.fstIdx_ne,
    map_mul, map_mul, mul_smul]
  simp only [prod_smul]

theorem mono u v (h : D.Adj u v) : D.Adj (Φ f u) (Φ f v) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨n, hn⟩ := Φ_mul f (p false) (of (p true) * u)
  obtain ⟨m, hm⟩ := Φ_mul f (p true) u
  exact ⟨fun i => f (cond i m n) i (p i), fun i => by simpa using hp i,
    by rw [mul_assoc, hn, hm, ← mul_assoc]; rfl⟩

theorem auto u v : D.Adj (Φ f u) (Φ f v) ↔ D.Adj u v :=
  ⟨fun h => by simpa [Φ, TT] using mono f⁻¹ _ _ h, mono f u v⟩

theorem shift (u v g : CoprodI C) : D.Adj (u * g) (v * g) ↔ D.Adj u v :=
  exists_congr fun _ => and_congr_right fun _ => by simp [← mul_assoc]

theorem grow (p : ∀ i, C i) (hp : ∀ i, p i ≠ 1) (z : CoprodI C)
    (hz : (z • empty : Word C).fstIdx ≠ some true) :
    let z' := of (p false) * of (p true) * z
    (z' • empty : Word C).fstIdx ≠ some true ∧
    (z' • empty : Word C).toList.length = (z • empty : Word C).toList.length + 2 ∧
    Φ f z' = of (f ((z • empty : Word C).toList.length + 1) false (p false)) *
      of (f (z • empty : Word C).toList.length true (p true)) * Φ f z := by
  intro z'
  have h : (z' • empty : Word C) =
      cons (p false) (cons (p true) (z • empty) hz (hp _)) (by simp) (hp _) := by
    simp only [z', mul_smul, cons_eq_smul]
  refine ⟨by simp [h], by simp [h], ?_⟩
  show (T f (z' • empty)).prod = _ * (T f (z • empty)).prod
  simp [h, T, tw, Word.prod, mul_assoc]

def m : ∀ i, C i := fun _ => .ofAdd 1

theorem hm : ∀ i, m i ≠ 1 := by unfold m; decide

theorem asym u v (a : D.Adj u v) (b : D.Adj v u) : False := by
  obtain ⟨p, hp, rfl⟩ := a
  obtain ⟨q, hq, e⟩ := b
  rw [← mul_assoc] at e
  have h1 := grow 1 p hp 1 (by simp [fstIdx])
  have h2 := grow 1 q hq _ h1.1
  rw [h1.2.1, mul_one, mul_eq_right.mp e.symm] at h2
  simpa using h2.2.1

theorem unbounded : Infinite (CoprodI C) := by
  have h (n) : let z := (of (m false) * of (m true)) ^ n
      (z • empty : Word C).fstIdx ≠ some true ∧ (z • empty : Word C).toList.length = 2 * n := by
    induction n with
    | zero => simp [fstIdx]
    | succ n ih =>
      have := grow 1 m hm _ ih.1
      simp only [pow_succ']
      exact ⟨this.1, by rw [this.2.1, ih.2]; ring⟩
  refine .of_injective (fun n => (of (m false) * of (m true)) ^ n)
    fun i j e => ?_
  have := (h i).2
  simp only at e this
  rw [e, (h j).2] at this
  omega

theorem locallyFinite (a : CoprodI C) : {w | D.Adj a w}.Finite ∧ {w | D.Adj w a}.Finite :=
  ⟨(Set.finite_range fun p : ∀ i, C i => of (p false) * of (p true) * a).subset
    fun _ ⟨p, _, e⟩ => ⟨p, e.symm⟩,
  (Set.finite_range fun p : ∀ i, C i => (of (p false) * of (p true))⁻¹ * a).subset
    fun _ ⟨p, _, e⟩ => ⟨p, inv_mul_eq_iff_eq_mul.2 e⟩⟩

theorem highly : IsHighlyArcTransitive D := by
  intro s x y hx hy
  choose! p hp ex using hx.1
  choose! q hq ey using hy.1
  let f (n : ℕ) (i : Bool) : MulAut (C i) :=
    if p (n / 2) i = q (n / 2) i then 1 else MulEquiv.inv _
  have key : ∀ n ≤ s, ((x n * (x 0)⁻¹) • empty : Word C).fstIdx ≠ some true ∧
      ((x n * (x 0)⁻¹) • empty : Word C).toList.length = 2 * n ∧
      Φ f (x n * (x 0)⁻¹) = y n * (y 0)⁻¹ := by
    intro n
    induction n with
    | zero =>
      have : Φ f 1 = 1 := by
        show (T f ((1 : CoprodI C) • empty)).prod = 1
        rw [one_smul]
        rfl
      simp [fstIdx, this]
    | succ n ih =>
      intro h
      have hn : n < s := by omega
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨g1, g2, g3⟩ := grow f (p n) (hp n hn) _ h1
      rw [ex n hn, ey n hn, mul_assoc, mul_assoc _ (y n)]
      refine ⟨g1, by omega, ?_⟩
      have this : ∀ i, ∀ a b : C i, a ≠ 1 → b ≠ 1 →
          (if a = b then (1 : MulAut (C i)) else MulEquiv.inv _) a = b := by decide
      rw [g3, h2, h3]
      simp only [f, show (2 * n + 1) / 2 = n by omega, show 2 * n / 2 = n by omega]
      rw [this _ _ _ (hp n hn false) (hq n hn false), this _ _ _ (hp n hn true) (hq n hn true)]
  refine ⟨(Equiv.mulRight (x 0)⁻¹).trans ((Φ f).trans (Equiv.mulRight (y 0))),
    fun u v => by simp [shift, auto], fun i hi => by simp [(key i hi).2.2]⟩

def common (u v : CoprodI C) : Prop := ∃ t, D.Adj u t ∧ D.Adj v t

theorem co (p q : ∀ i, C i) (hp : ∀ i, p i ≠ 1) (hq : ∀ i, q i ≠ 1) (u v : CoprodI C)
    (e : of (p false) * of (p true) * u = of (q false) * of (q true) * v) : common u v :=
  ⟨_, ⟨p, hp, rfl⟩, q, hq, e⟩

theorem universal : IsUniversal D := by
  intro a b c d _ _
  have reach (k : ∀ i, C i) (h : ∀ i, k i ≠ 1) (i) (u : CoprodI C) :
      Relation.ReflTransGen common u (of (k i) * u) := by
    have h2 : ∀ i, ∀ k : C i, k ≠ 1 → k⁻¹ * k⁻¹ ≠ 1 := by decide
    have h1 i := inv_ne_one.2 (h i)
    have step (v : CoprodI C) : common v (of (k true) * v) :=
      co (fun i => (k i)⁻¹) (fun i => cond i ((k i)⁻¹ * (k i)⁻¹) (k i)⁻¹) h1
        (Bool.forall_bool.2 ⟨h1 _, h2 _ _ (h _)⟩) _ _ (by simp [mul_assoc])
    cases i
    · exact .head (step u) (.head (co (fun i => (k i)⁻¹)
        (fun i => cond i (k i)⁻¹ ((k i)⁻¹ * (k i)⁻¹)) h1 (Bool.forall_bool.2 ⟨h2 _ _ (h _), h1 _⟩)
        _ (of (k true) * (of (k false) * u)) (by simp [mul_assoc]))
        (.single ((step _).imp fun _ => And.symm)))
    · exact .single (step u)
  have key (g : CoprodI C) : ∀ u, Relation.ReflTransGen common u (g * u) := by
    induction g using CoprodI.induction_on with
    | one => simp [Relation.ReflTransGen.refl]
    | mul x y hx hy => exact fun u => by simpa [mul_assoc] using (hy u).trans (hx (y * u))
    | of i x =>
      intro u
      by_cases h : x = 1
      · simp [h, Relation.ReflTransGen.refl]
      exact reach (fun _ => x) (fun _ => h) i u
  rw [← inv_mul_cancel_right c a]
  exact key _ _

theorem OMA.solution : type_of% @OMA.S_opg_universal_highly_arc_transitive_digraphs_c2.main := by
  exact ⟨_, D, unbounded, fun u h => asym u u h h, asym, ⟨1, _, m, hm, rfl⟩,
    locallyFinite, highly, universal⟩

end
