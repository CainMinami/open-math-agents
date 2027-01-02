import OMAReductions.R_mo_407089_R3

/-!
# Mixed replacements and simultaneous substitutions in critical colourings
Source https://mathoverflow.net/questions/407089

The private basic definitions and finite Ramsey lemmas below are reproduced
from the parent R3, including its use of @gearashi (R1), @Deldor14 (R2)
and @ihor-sokoliuk. They are definitionally equal to their private originals.
-/

namespace OMA.R_mo_407089_R3_H2_R1
open OMA.S_mo_407089 Finset
open scoped BigOperators

private abbrev Paint (V : Type) (k : ℕ) := Sym2 V → Fin k
private def Mono {V : Type} {k : ℕ} (c : Paint V k) (i : Fin k) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i
private def Good {V : Type} {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) : Prop :=
  ∀ i S, Mono c i S → S.card < a i
private def Stable {V : Type} {k : ℕ} (c : Paint V (k+1)) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0

private theorem mono_sub {V : Type} {k : ℕ} {c : Paint V k} {i} {A B : Finset V}
    (h : A ⊆ B) (hB : Mono c i B) : Mono c i A :=
  fun x hx y hy => hB x (h hx) y (h hy)

private theorem good_iff {V : Type} {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) :
    Good a c ↔ ∀ i S, S.card = a i → ¬ Mono c i S := by
  constructor
  · intro h i S he hm
    exact (h i S hm).ne he
  · intro h i S hm
    by_contra! hh
    obtain ⟨T,ht,sz⟩ := Finset.exists_subset_card_eq hh
    exact h i T sz (mono_sub ht hm)
private theorem finite_bound {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) {V : Type}
    [DecidableEq V] (c : Sym2 V → Fin k) (S : Finset V)
    (large : (k+1) ^ (∑ i, a i) ≤ S.card) :
    ∃ i T, T ⊆ S ∧ T.card = a i ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  induction hn : ∑ i, a i using Nat.strong_induction_on generalizing a S with
  | h n ih =>
    by_cases z : ∃ i, a i = 0
    · obtain ⟨i, hi⟩ := z
      exact ⟨i, ∅, empty_subset _, by simp [hi], by simp⟩
    push Not at z
    have hnpos : 0 < n := by
      have one := single_le_sum (f := a) (fun i _ => Nat.zero_le (a i)) (mem_univ (0 : Fin k))
      have := z (0 : Fin k)
      omega
    have hS : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) large)
    obtain ⟨v, hv⟩ := hS
    let D := (k+1)^(n-1)
    have Dpos : 0 < D := by dsimp [D]; positivity
    have hsize : k * D ≤ (S.erase v).card := by
      rw [card_erase_of_mem hv]
      have poweq : (k+1)^n = (k+1)*D := by
        conv_lhs => rw [← Nat.sub_add_cancel hnpos, pow_succ']
      rw [hn, poweq, Nat.add_mul, one_mul] at large
      omega
    obtain ⟨j, _, bucket⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := S.erase v) (t := univ) (f := fun x => c s(v,x))
      (fun _ _ => mem_univ _) univ_nonempty (by simpa using hsize)
    let b := Function.update a j (a j-1)
    have same : ∑ i ∈ univ.erase j, b i = ∑ i ∈ univ.erase j, a i := by
      apply sum_congr rfl
      intro i hi
      exact Function.update_of_ne (ne_of_mem_erase hi) _ _
    have bj : b j = a j-1 := Function.update_self ..
    have dec : (∑ i, b i) + 1 = n := by
      have ha := sum_erase_add univ a (mem_univ j)
      have hb := sum_erase_add univ b (mem_univ j)
      have := z j
      omega
    have lower : (k+1)^(∑ i, b i) ≤ ((S.erase v).filter (fun x => c s(v,x) = j)).card := by
      simpa only [show (∑ i, b i) = n-1 by omega] using bucket
    obtain ⟨i, T, sub, size, clique⟩ := ih _ (show (∑ i, b i) < n by omega) b _ lower rfl
    have inS (x) (hx : x ∈ T) : x ∈ S := mem_of_mem_erase (mem_filter.mp (sub hx)).1
    by_cases eq : i = j
    · subst i
      have out : v ∉ T := fun h => (ne_of_mem_erase (mem_filter.mp (sub h)).1) rfl
      refine ⟨j, insert v T, insert_subset hv inS, ?_, ?_⟩
      · rw [card_insert_of_notMem out, size, bj]
        have := z j
        omega
      · intro x hx y hy ne
        rcases mem_insert.mp hx with rfl|hxt <;> rcases mem_insert.mp hy with rfl|hyt
        · exact (ne rfl).elim
        · exact (mem_filter.mp (sub hyt)).2
        · rw [Sym2.eq_swap]; exact (mem_filter.mp (sub hxt)).2
        · exact clique _ hxt _ hyt ne
    · exact ⟨i, T, fun x hx => inS x hx, size.trans (Function.update_of_ne eq _ _), clique⟩

private theorem arrows {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    ∀ c : Sym2 (Fin (ramsey a)) → Fin k, ∃ (i : Fin k) (S : Finset (Fin (ramsey a))), S.card = a i ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i := by
  let P (n : ℕ) := ∀ c : Sym2 (Fin n) → Fin k, ∃ (i : Fin k) (S : Finset (Fin n)),
    S.card = a i ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i
  change sInf {n | P n} ∈ {n | P n}
  apply Nat.sInf_mem
  refine ⟨(k+1)^(∑ i, a i), ?_⟩
  intro c
  obtain ⟨i, T, _, size, clique⟩ := finite_bound hk a c univ (by simp)
  exact ⟨i, T, size, clique⟩

private def Forced {k : ℕ} (a : Fin k → ℕ) (N : ℕ) : Prop :=
  ∀ c : Paint (Fin N) k, ∃ i S, S.card = a i ∧ Mono c i S

private theorem forced_at {k : ℕ} [NeZero k] (a : Fin k → ℕ) : Forced a (ramsey a) :=
  arrows (NeZero.pos _) a

private noncomputable def cap {k : ℕ} (a : Fin k → ℕ) := ramsey a - 1
private theorem ramsey_pos {k : ℕ} [NeZero k] {a : Fin k → ℕ} (ha : ∀ i, 0<a i) :
    0 < ramsey a := by
  by_contra! hz
  have e : ramsey a = 0 := by omega
  have h := forced_at a
  rw [e] at h
  obtain ⟨i,S,sz,_⟩ := h (fun _ => 0)
  have hs : S.card ≤ 0 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hp := ha i
  omega

private theorem at_cap {k : ℕ} [NeZero k] {a : Fin k → ℕ} (ha : ∀ i, 0<a i) :
    ∃ c : Paint (Fin (cap a)) k, Good a c := by
  classical
  by_contra! h
  have mem : Forced a (cap a) := by
    intro c
    have hc := h c
    rw [good_iff] at hc
    push Not at hc
    exact hc
  have hle : ramsey a ≤ cap a := Nat.sInf_le (s:={n | Forced a n}) mem
  have := ramsey_pos ha
  unfold cap at hle
  omega

private theorem good_bound {V : Type} [Fintype V] {k : ℕ} [NeZero k]
    {a : Fin k → ℕ} {c : Paint V k} (h : Good a c) : Fintype.card V ≤ cap a := by
  classical
  by_contra! hn
  have hle : Fintype.card (Fin (ramsey a)) ≤ Fintype.card V := by
    simp only [Fintype.card_fin]; unfold cap at hn; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  obtain ⟨i,S,sz,hm⟩ := forced_at a (c ∘ Sym2.map e)
  have H : Mono c i (S.map e) := by
    intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact hm _ hu _ hv (fun e' => hxy (congrArg e e'))
  have := h i _ H
  simp [sz] at this

private noncomputable def limit {k : ℕ} (b : Fin k → ℕ) (r : ℕ) := cap (Fin.cons (r+1) b)
private def RankLE {V : Type} {k : ℕ} (c : Paint V (k+1)) (A : Finset V) (r : ℕ) : Prop :=
  ∀ T ⊆ A, Mono c 0 T → T.card ≤ r
private def CoverTest {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (b : Fin k → ℕ) (r : ℕ) (c : Paint V (k+1)) : Prop :=
  ∃ (S : Finset V) (s t d q : ℕ) (A : Fin q → Finset V),
    RankLE c Sᶜ s ∧ s+t ≤ r ∧ (∀ j, Stable c (A j)) ∧
    (∀ x ∈ S, d ≤ (Finset.univ.filter (fun j => x ∈ A j)).card) ∧
    q*(cap b-1) < limit b t*d
private def JoinPrime {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (c : Paint V (k+1)) : Prop :=
  ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → ∃ x ∈ A, ∃ y ∈ Aᶜ, c s(x,y) ≠ 0
private noncomputable def two (t l : ℕ) := ramsey ![t,l]
private def Replacement {V : Type} [Fintype V] {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) :=
  ∀ (S : Finset V) (f : V → Fin k) (u : Fin k → ℕ), (∀ i, 0 < u i) →
    (∀ i T, T ⊆ S → (∀ x ∈ T, f x = i) → Mono c i T → T.card + u i ≤ a i) →
    S.card + cap u ≤ Fintype.card V
private def Layers {k : ℕ} {V : Type} (c : Paint V (k+1)) (r l : ℕ) :=
  ∃ B : Fin (r-1) → Finset V,
    (∀ j, Stable c (B j) ∧ (B j).card < l) ∧
    (∀ j k, j ≠ k → Disjoint (B j) (B k)) ∧
    (∀ j k, j < k → (B k).card ≤ (B j).card) ∧
    (∀ j (x : V), x ∈ B j → ∀ W : Finset V,
      (∀ k, k ≤ j → Disjoint W (B k)) →
      (∀ v ∈ W, ∀ u ∈ B j, c s(v,u) = 0 → u = x) → W.card + 2 ≤ r+1) ∧
    ∀ T : Finset V, Stable c T → (∀ j, Disjoint T (B j)) →
      ∃ f : Fin (r-1) × T → V, Function.Injective f ∧
        ∀ z, f z ∈ B z.1 ∧ c s(z.2.val,f z) = 0
private def Saturated {V : Type} {k : ℕ} (r : ℕ) (c : Paint V (k+1)) : Prop :=
  ∀ x y, x ≠ y → c s(x,y) ≠ 0 →
    ∃ T : Finset V, T.card = r-1 ∧ Mono c 0 T ∧ x ∉ T ∧ y ∉ T ∧
      ∀ z ∈ T, c s(x,z) = 0 ∧ c s(y,z) = 0
private def Rigid {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (b : Fin (k+1) → ℕ) (r : ℕ) (c : Paint V (k+2)) : Prop :=
  let a : Fin (k+2) → ℕ := Fin.cons (r+1) b
  JoinPrime c ∧ ¬ CoverTest b r c ∧ Saturated r c ∧ Replacement a c ∧
  (∀ f : V → Fin (k+2), ∃ (i : Fin (k+2)) (T : Finset V), T.card = a i - 1 ∧ (∀ v ∈ T, f v = i) ∧ Mono c i T) ∧
  (∀ i v, ∃ T : Finset V, v ∈ T ∧ T.card = a i - 1 ∧ Mono c i T) ∧
  (∀ A S : Finset V, Mono c 0 A → Disjoint A S → (∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) →
    S.card < two (r+1-A.card) (cap b)) ∧
  (∀ A S : Finset V, A.card + 2 = r+1 → Mono c 0 A → Disjoint A S →
    (∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) → S.card < cap b) ∧
  Layers c r (cap b) ∧
  (∀ j, 0 < j → j < r → ∀ B : Fin j → Finset V, (∀ i, Stable c (B i)) →
    ∀ R : Finset V, (∀ v, (∀ i, v ∉ B i) → v ∈ R) → limit b (r-j) < R.card)

/-- At vertex v install a block whose local clique sizes in each colour
are at most w v i. A zero budget in any colour deletes the vertex. -/
private def Fits {U : Type} {k : ℕ} (a : Fin k → ℕ) (c : Paint U k)
    (w : U → Fin k → ℕ) : Prop :=
  ∀ i T, Mono c i T → (∀ v ∈ T, ∀ j, 0 < w v j) → (∑ v ∈ T, w v i) < a i

private noncomputable def value {k : ℕ} (u : Fin k → ℕ) := cap (fun i => u i + 1)

section Substitute
variable {U : Type} {k : ℕ} {a : Fin k → ℕ} {c : Paint U k}
  {w : U → Fin k → ℕ}
private abbrev Point (w : U → Fin k → ℕ) := Σ v : U, Fin (value (w v))

private noncomputable def expand [DecidableEq U] (c : Paint U k)
    (d : ∀ v, Paint (Fin (value (w v))) k) : Paint (Point w) k :=
  Sym2.lift ⟨fun x y => if e : x.1 = y.1 then d y.1 s(e ▸ x.2,y.2) else c s(x.1,y.1), by
    rintro ⟨x,p⟩ ⟨y,q⟩
    by_cases h : x = y
    · subst y
      simp only [Sym2.eq_swap]
    · simp only [dif_neg h, dif_neg (Ne.symm h), Sym2.eq_swap]⟩

private theorem expanded_good [DecidableEq U]
    {d : ∀ v, Paint (Fin (value (w v))) k}
    (ok : ∀ v, Good (fun i => w v i + 1) (d v)) (fits : Fits a c w) :
    Good a (expand (w:=w) c d) := by
  classical
  intro i T mono
  let base : Point w → U := Sigma.fst
  let B := T.image base
  have bc : Mono c i B := by
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    have e := mono p hp q hq (fun e => ne (congrArg base e))
    change (if eq : base p = base q then d (base q) s(eq ▸ p.2,q.2)
      else c s(base p,base q)) = i at e
    rwa [dif_neg ne] at e
  let part (v : U) := univ.filter (fun t : Fin (value (w v)) => (⟨v,t⟩ : Point w) ∈ T)
  have localBound (v : U) (j : Fin k) (h : Mono (d v) j (part v)) :
      (part v).card ≤ w v j := Nat.le_of_lt_succ (ok v j _ h)
  have nonzero : ∀ v ∈ B, ∀ j, 0 < w v j := by
    intro v hv j
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hv
    have h := ok x j {y} (by simp [Mono])
    rw [card_singleton] at h
    exact Nat.lt_of_succ_lt_succ h
  have bound (v : U) (_ : v ∈ B) : (T.filter (fun z => base z = v)).card ≤ w v i := by
    have eq : (part v).card = (T.filter (fun z => base z = v)).card := by
      apply card_bij (fun y _ => (⟨v,y⟩ : Point w))
      · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩
      · intro x _ y _ e
        exact eq_of_heq (Sigma.mk.inj e).2
      · rintro ⟨z,y⟩ hz
        obtain ⟨ht,he⟩ := mem_filter.mp hz
        change z = v at he
        subst z
        exact ⟨y,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
    rw [← eq]
    apply localBound
    intro x hx y hy ne
    have e := mono _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
      (fun h => ne (eq_of_heq (Sigma.mk.inj h).2))
    simpa [expand] using e
  have count := card_eq_sum_card_fiberwise (s:=T) (t:=B) (f:=base)
    (fun _ hp => mem_image_of_mem base hp)
  exact count.trans_lt ((sum_le_sum bound).trans_lt (fits i B bc nonzero))

/-- All the fibres can be expanded simultaneously. Each gets its own
tuple, with the global constraint charged only on surviving fibres. -/
theorem substitution [Fintype U] [NeZero k] (fits : Fits a c w) :
    (∑ v, value (w v)) ≤ cap a := by
  classical
  choose d hd using fun v => at_cap (a:=fun i => w v i + 1) (fun _ => Nat.succ_pos _)
  simpa only [Point,Fintype.card_sigma,Fintype.card_fin] using
    good_bound (expanded_good (w:=w) hd fits)
end Substitute


section Glue
variable {U W : Type} {k : ℕ} {a : Fin k → ℕ}
    {c : Paint U k} {d : Paint W k} {p : U → W → Fin k}
private def edge (c : Paint U k) (d : Paint W k) (p : U → W → Fin k) :
    U ⊕ W → U ⊕ W → Fin k
  | .inl x, .inl y => c s(x,y)
  | .inr x, .inr y => d s(x,y)
  | .inl x, .inr y => p x y
  | .inr y, .inl x => p x y

private def mix (c : Paint U k) (d : Paint W k) (p : U → W → Fin k) :
    Paint (U ⊕ W) k := Sym2.lift ⟨edge c d p,by
  intro x y
  cases x <;> cases y <;> simp only [edge] <;> first | rfl | rw [Sym2.eq_swap]⟩

private def Rectangle (c : Paint U k) (d : Paint W k) (p : U → W → Fin k)
    (i : Fin k) (A : Finset U) (B : Finset W) : Prop :=
  Mono c i A ∧ Mono d i B ∧ ∀ x ∈ A, ∀ y ∈ B, p x y = i

private theorem split_rect {T : Finset (U ⊕ W)} {i : Fin k} (h : Mono (mix c d p) i T) :
    Rectangle c d p i T.toLeft T.toRight :=
  ⟨fun x hx y hy ne => h _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy) (fun e => ne (Sum.inl.inj e)),
   fun x hx y hy ne => h _ (mem_toRight.mp hx) _ (mem_toRight.mp hy) (fun e => ne (Sum.inr.inj e)),
   fun x hx y hy => h _ (mem_toLeft.mp hx) _ (mem_toRight.mp hy) (by simp)⟩

/-- Exact test including mixed cliques with several vertices on both sides. -/
theorem glue_iff : Good a (mix c d p) ↔
    ∀ i A B, Rectangle c d p i A B → A.card + B.card < a i := by
  classical
  constructor
  · rintro g i A B ⟨l,r,h⟩
    have m : Mono (mix c d p) i (A.disjSum B) := by
      rintro (x|x) hx (y|y) hy ne
      · exact l x (inl_mem_disjSum.mp hx) y (inl_mem_disjSum.mp hy) (fun e => ne (by rw [e]))
      · exact h x (inl_mem_disjSum.mp hx) y (inr_mem_disjSum.mp hy)
      · exact h y (inl_mem_disjSum.mp hy) x (inr_mem_disjSum.mp hx)
      · exact r x (inr_mem_disjSum.mp hx) y (inr_mem_disjSum.mp hy) (fun e => ne (by rw [e]))
    simpa only [card_disjSum] using g i _ m
  · intro h i T m
    rw [← card_toLeft_add_card_toRight (u:=T)]
    exact h i _ _ (split_rect m)


/-- The two sides of a feasible mixed replacement may themselves be
expanded independently. Entirely empty fibres play no role. -/
theorem double_substitution [Fintype U] [Fintype W] [NeZero k]
    {u : U → Fin k → ℕ} {v : W → Fin k → ℕ}
    (test : ∀ i A B, Rectangle c d p i A B →
      (∀ x ∈ A, ∀ j, 0 < u x j) → (∀ y ∈ B, ∀ j, 0 < v y j) →
      (∑ x ∈ A, u x i) + (∑ y ∈ B, v y i) < a i) :
    (∑ x, value (u x)) + (∑ y, value (v y)) ≤ cap a := by
  have f : Fits a (mix c d p) (Sum.elim u v) := by
    intro i T m pos
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
    exact test i _ _ (split_rect m)
      (fun x hx => pos _ (mem_toLeft.mp hx)) (fun y hy => pos _ (mem_toRight.mp hy))
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using substitution f

/-- A template of order t costs at least t deletions. -/
theorem obstruction [Fintype U] [Fintype W] [NeZero k]
    (g : Good a c) (h : Good a d) (large : cap a < Fintype.card U + Fintype.card W)
    (p : U → W → Fin k) :
    ∃ i A B, A.Nonempty ∧ B.Nonempty ∧ Rectangle c d p i A B ∧ a i ≤ A.card + B.card := by
  have bad : ¬ Good a (mix c d p) := fun ok => large.not_ge
    (by simpa only [Fintype.card_sum] using good_bound ok)
  rw [glue_iff] at bad
  push Not at bad
  obtain ⟨i,A,B,rect,big⟩ := bad
  have left := g i A rect.1
  have right := h i B rect.2.1
  exact ⟨i,A,B,card_pos.mp (by omega),card_pos.mp (by omega),rect,big⟩
end Glue

/-- Any attempted tail-critical insertion must send a zero edge
to every retained vertex, even without assuming maximality on the old side. -/
theorem must_hit {U W : Type} [Fintype W] {k r : ℕ} [NeZero k] {b : Fin k → ℕ}
    {c : Paint U (k+1)} {d : Paint W k} {p : U → W → Fin (k+1)}
    (sz : Fintype.card W = cap b)
    (ok : Good (Fin.cons (r+1) b) (mix c (Fin.succ ∘ d) p)) (x : U) :
    ∃ y, p x y = 0 := by
  classical
  by_contra! non
  choose f hf using fun y => Fin.exists_succ_eq.mpr (non y)
  let empty : Paint Unit k := fun _ => 0
  have g : Good b (mix empty d (fun _ => f)) := by
    rw [glue_iff]
    rintro j A B ⟨_,m,h⟩
    by_cases ha : A.Nonempty
    · obtain ⟨z,hz⟩ := ha
      have rect : Rectangle c (Fin.succ ∘ d) p j.succ {x} B := by
        refine ⟨by simp [Mono],fun u hu v hv ne => congrArg Fin.succ (m u hu v hv ne),?_⟩
        intro w hw y hy
        rw [mem_singleton.mp hw,← hf y]
        exact congrArg Fin.succ (h z hz y hy)
      have := glue_iff.mp ok _ _ _ rect
      rw [Fin.cons_succ,card_singleton] at this
      have le : A.card ≤ 1 := by simpa using card_le_univ A
      omega
    · have rect : Rectangle c (Fin.succ ∘ d) p j.succ ∅ B :=
        ⟨by simp [Mono],fun u hu v hv ne => congrArg Fin.succ (m u hu v hv ne),by simp⟩
      simpa [not_nonempty_iff_eq_empty.mp ha] using glue_iff.mp ok _ _ _ rect
  have bd := good_bound g
  rw [Fintype.card_sum,Fintype.card_unit,sz] at bd
  omega


/-- Every subset of the old vertices can be tested. The second graph
is arbitrary up to order L and need not itself be critical. -/
private def Pressure {V : Type} [Fintype V] {k : ℕ} (a : Fin k → ℕ) (L : ℕ)
    (c : Paint V k) : Prop :=
  ∀ (S : Finset V), S.Nonempty → ∀ (n : ℕ), n ≤ L →
    ∀ (d : Paint (Fin n) k) (p : S → Fin n → Fin k),
    let e : Paint S k := c ∘ Sym2.map Subtype.val
    (Good a d → Fintype.card V < S.card + n →
      ∃ i A B, A.Nonempty ∧ B.Nonempty ∧ Rectangle e d p i A B ∧ a i ≤ A.card + B.card) ∧
    ∀ (u : S → Fin k → ℕ) (v : Fin n → Fin k → ℕ),
      (∀ i A B, Rectangle e d p i A B →
        (∀ x ∈ A, ∀ j, 0 < u x j) → (∀ y ∈ B, ∀ j, 0 < v y j) →
        (∑ x ∈ A, u x i) + (∑ y ∈ B, v y i) < a i) →
      (∑ x, value (u x)) + (∑ y, value (v y)) ≤ Fintype.card V

private theorem pressure_of_max {V : Type} [Fintype V] {k : ℕ} [NeZero k]
    {a : Fin k → ℕ} {c : Paint V k} (sz : Fintype.card V = cap a)
    (g : Good a c) (L : ℕ) : Pressure a L c := by
  intro S _ n _ d p e
  have gs : Good a e := by
    intro i T mt
    let emb := Function.Embedding.subtype (· ∈ S)
    rw [← card_map (f:=emb)]
    apply g
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact mt u hu v hv (fun h => ne (congrArg emb h))
  rw [sz]
  exact ⟨fun gd large => obstruction gs gd (by simpa using large) p,
    fun _ _ test => double_substitution test⟩

/-- Clone each vertex with a missing private colour up to its full
budget, simultaneously, even when the chosen colour varies by vertex. -/
private def Expansion {V : Type} [Fintype V] {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) :=
  ∀ (S : Finset V) (t : S → ℕ) (f : S → Fin k),
    (∀ x, t x < a (f x)) →
    (∀ x, 1 < t x → ∀ y : S, x ≠ y → c s(x.val,y.val) ≠ f x) →
    (∑ x, t x) ≤ Fintype.card V

theorem simultaneous_expansion {V : Type} [Fintype V] {k : ℕ} [NeZero k]
    {a : Fin k → ℕ} {c : Paint V k} (sz : Fintype.card V = cap a)
    (g : Good a c) : Expansion a c := by
  classical
  intro S t f room miss
  let u (x : S) (i : Fin k) := if i = f x then t x else 1
  let e : Paint S k := c ∘ Sym2.map Subtype.val
  have feasible : Fits a e u := by
    intro i T hm _
    by_cases big : ∃ x ∈ T, 1 < u x i
    · obtain ⟨x,hx,h⟩ := big
      have col : i = f x := by
        by_contra bad
        simp [u,bad] at h
      subst i
      have single : T = {x} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨hx,fun y hy => ?_⟩
        by_contra ne
        exact miss x (by simpa [u] using h) y (Ne.symm ne) (hm _ hx _ hy (Ne.symm ne))
      simpa [single,u] using room x
    · push Not at big
      have upper := sum_le_sum big
      simp only [sum_const,smul_eq_mul,mul_one] at upper
      apply upper.trans_lt
      let emb := Function.Embedding.subtype (· ∈ S)
      have hm' : Mono c i (T.map emb) := by
        intro x hx y hy ne
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
        exact hm _ hv _ hw (fun e => ne (congrArg emb e))
      simpa only [card_map] using g i _ hm'
  rw [sz]
  refine le_trans (b:=∑ x, value (u x)) (sum_le_sum ?_) (substitution feasible)
  intro x _
  have h : Good (fun i => u x i + 1) (fun _ : Sym2 (Fin (t x)) => f x) := by
    intro i T hm
    by_cases hi : i = f x
    · have := card_le_univ T
      simpa [u,hi] using (Nat.lt_succ_of_le (show T.card ≤ t x by simpa using this))
    · simp only [u,if_neg hi]
      by_contra! large
      obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
      exact hi (hm y hy z hz ne).symm
  simpa only [value,Fintype.card_fin] using good_bound h


/- The colour permutation of the 44-point circulant specified in Round 1.
Zero now forbids a five-clique. Test all cliques after translation. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem lower533 : 44 ≤ limit ![3,3] 4 := by
  let hue (x : Fin 44) : Fin 3 :=
    if Nat.testBit 4507568190212 x.val then 1 else if Nat.testBit 11141699897482 x.val then 2 else 0
  have sym : ∀ x, hue x = hue (-x) := by decide +kernel
  let c : Paint (Fin 44) 3 := Sym2.lift
    ⟨fun x y => hue (x-y),fun x y => by simpa only [neg_sub] using sym (x-y)⟩
  have five : ∀ x : Fin 44, x ≠ 0 → hue x = 0 →
      ∀ y : Fin 44, y ≠ 0 → hue y = 0 → x ≠ y → hue (x-y) = 0 →
      ∀ z : Fin 44, z ≠ 0 → hue z = 0 → x ≠ z → hue (x-z) = 0 → y ≠ z → hue (y-z) = 0 →
      ∀ w : Fin 44, w ≠ 0 → hue w = 0 → x ≠ w → hue (x-w) = 0 → y ≠ w → hue (y-w) = 0 →
        z ≠ w → hue (z-w) ≠ 0 := by decide +kernel
  have tri : ∀ x y : Fin 44, x ≠ 0 → y ≠ 0 → x ≠ y → hue x ≠ 0 →
      hue x = hue y → hue (x-y) ≠ hue x := by decide +kernel
  have ok : Good ![5,3,3] c := by
    apply (good_iff _ _).mpr
    intro i S sz h
    by_cases hi : i = 0
    · subst i
      change S.card = 5 at sz
      obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
      have four : (S.erase v).card = 4 := by rw [card_erase_of_mem hv,sz]
      obtain ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,eq⟩ := card_eq_four.mp four
      have facts (u) (hu : u ∈ ({x,y,z,w} : Finset (Fin 44))) :
          u ∈ S ∧ u-v ≠ 0 ∧ hue (u-v) = 0 := by
        rw [← eq] at hu
        obtain ⟨ne,mem⟩ := mem_erase.mp hu
        exact ⟨mem,sub_ne_zero.mpr ne,h u mem v hv ne⟩
      obtain ⟨a,xa,ex⟩ := facts x (by simp)
      obtain ⟨b,yb,ey⟩ := facts y (by simp)
      obtain ⟨f,zc,ez⟩ := facts z (by simp)
      obtain ⟨d,wd,ew⟩ := facts w (by simp)
      have test := five _ xa ex _ yb ey
      rw [sub_sub_sub_cancel_right] at test
      specialize test (by simpa using xy) (h x a y b xy) _ zc ez
      simp only [sub_sub_sub_cancel_right] at test
      specialize test (by simpa using xz) (h x a z f xz) (by simpa using yz) (h y b z f yz) _ wd ew
      simp only [sub_sub_sub_cancel_right] at test
      exact test (by simpa using xw) (h x a w d xw) (by simpa using yw) (h y b w d yw)
        (by simpa using zw) (h z f w d zw)
    · have si : (![5,3,3] : Fin 3 → ℕ) i = 3 := (show ∀ j : Fin 3, j ≠ 0 →
          (![5,3,3] : Fin 3 → ℕ) j = 3 by decide) i hi
      obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp (sz.trans si)
      have ex : hue (x-z) = i := h x (by simp) z (by simp) xz
      have ey : hue (y-z) = i := h y (by simp) z (by simp) yz
      have bad := tri (x-z) (y-z) (sub_ne_zero.mpr xz) (sub_ne_zero.mpr yz)
        (by simpa using xy) (fun e => hi (ex.symm.trans e)) (ex.trans ey.symm)
      rw [sub_sub_sub_cancel_right,ex] at bad
      exact bad (h x (by simp) y (by simp) xy)
  change 44 ≤ cap ![5,3,3]
  simpa only [Fintype.card_fin] using good_bound ok

/-- Fixed finite question. In any such five-set the two remaining colours
must form complementary pentagons. -/
def H1 : Prop :=
  ∀ c : Paint (Fin 44) 3, Good ![5,3,3] c →
    ∃ S : Finset (Fin 44), S.card = 5 ∧ Stable c S

theorem finite_case (h : H1) {V : Type} [Fintype V] (c : Paint V 3)
    (eq : Fintype.card V = limit ![3,3] 4) (g : Good ![5,3,3] c) :
    ∃ s, 0 < s ∧ s < 4 ∧ ∃ A : Finset V, RankLE c A s ∧ limit ![3,3] s ≤ A.card := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 44) ≤ Fintype.card V by rw [Fintype.card_fin,eq];exact lower533)
  have ge : Good ![5,3,3] (c ∘ Sym2.map e) := by
    intro i T mt
    rw [← card_map (f:=e)]
    apply g
    intro x hx y hy ne
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    exact mt _ hv _ hw (fun h => ne (congrArg e h))
  obtain ⟨S,sz,st⟩ := h _ ge
  refine ⟨1,by decide,by decide,S.map e,?_,?_⟩
  · intro T sub mt
    by_contra! big
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
    obtain ⟨v,hv,rfl⟩ := mem_map.mp (sub hx)
    obtain ⟨w,hw,rfl⟩ := mem_map.mp (sub hy)
    exact st _ hv _ hw (fun h => ne (congrArg e h)) (mt _ hx _ hy ne)
  · have drop : cap ![3,3] = limit ![3,3] 1 :=
      OMA.R_mo_407089_R3.drop_capacity (a:=![2,3,3]) (i:=0) (by decide) rfl
    have le : ramsey ![3,3] ≤ 6 := OMA.R_mo_407089_R3.two_33
    rw [← drop,card_map,sz,cap]
    omega


/-- A fractional cover by proper-rank pieces suffices on any set whose
size reaches the corresponding sum of fractional capacities. The pieces
can overlap and have different rank budgets. -/
private def RankCover {V : Type} [DecidableEq V] {k : ℕ} (b : Fin k → ℕ) (r : ℕ) (c : Paint V (k+1)) :=
  ∃ (U : Finset V) (q t : ℕ) (B : Fin q → Finset V) (s : Fin q → ℕ),
    (∀ j, 0 < s j ∧ s j < r ∧ RankLE c (B j) (s j)) ∧
    (∀ x ∈ U, t ≤ (univ.filter (fun j => x ∈ B j)).card) ∧
    (∑ j, (limit b (s j) - 1)) < U.card * t

theorem cover_rank {V : Type} [DecidableEq V] {k r : ℕ} {b : Fin k → ℕ} {c : Paint V (k+1)}
    (h : RankCover b r c) :
    ∃ s, 0 < s ∧ s < r ∧ ∃ A : Finset V, RankLE c A s ∧ limit b s ≤ A.card := by
  classical
  obtain ⟨U,q,t,B,s,good,cover,small⟩ := h
  by_contra! none
  have low : U.card * t ≤ ∑ x ∈ U, (univ.filter (fun j => x ∈ B j)).card := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum cover
  conv_rhs at low => simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm] at low
  apply small.not_ge
  refine low.trans (sum_le_sum fun j _ => ?_)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have bd := none (s j) (good j).1 (good j).2.1 (B j) (good j).2.2
  have inc : U.filter (fun x => x ∈ B j) ⊆ B j := fun x hx => (mem_filter.mp hx).2
  exact (card_le_card inc).trans (by omega)

/-- The residual problem asks for a cover with mixed ranks, restricted
to colourings satisfying every small-template test and expansion. -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (k : ℕ), 1 ≤ k → ∀ (b : Fin (k+1) → ℕ), (∀ j, 3 ≤ b j) →
    ((r ≠ 3 ∧ r ≠ 4) ∨ k ≠ 1 ∨ ∃ j, b j ≠ 3) → limit b r < two (r+1) (cap b) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Paint V (k+2)),
      Fintype.card V = limit b r → Good (Fin.cons (r+1) b) c → Rigid b r c →
      Expansion (Fin.cons (r+1) b) c → Pressure (Fin.cons (r+1) b) (cap b) c →
      RankCover b r c

theorem main : H1 → H2 → OMA.R_mo_407089_R3.H2 := by
  intro fixed step r hr k hk b hb ex size V _ _ c eq g rig
  have ok : Good (Fin.cons (r+1) b) c := g
  by_cases rem : (r ≠ 3 ∧ r ≠ 4) ∨ k ≠ 1 ∨ ∃ j, b j ≠ 3
  · exact cover_rank (step r hr k hk b hb rem size V c eq g rig
      (simultaneous_expansion eq ok) (pressure_of_max eq ok _))

  push Not at rem
  obtain ⟨rr,rfl,all⟩ := rem
  have b3 : b = ![3,3] := by funext j; rw [all]; fin_cases j <;> rfl
  subst b
  have r4 : r = 4 := by
    rcases ex with he|he|⟨j,he⟩
    · exact rr he
    · contradiction
    · exact (he (all j)).elim
  subst r
  exact finite_case fixed c eq ok


end OMA.R_mo_407089_R3_H2_R1
