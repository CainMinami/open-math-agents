import OMAReductions.R_mo_407089_R3

/-!
# Mixed replacements and simultaneous substitutions in critical colourings
Source https://mathoverflow.net/questions/407089

The private basic definitions and finite Ramsey lemmas below are reproduced
from the parent R3, including its use of @gearashi (R1), @Deldor14 (R2)
and @ihor-sokoliuk. They are definitionally equal to their private originals.
-/

namespace OMA.R_mo_407089_R3_H1_R1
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

private def ParityRoom (n l : ℕ) :=
  ∃ d : ℕ, d < l ∧ n ≤ d + two 3 (l-1) ∧ (d+1 = l → 2 ∣ n*d)
private def Budget {k : ℕ} (b : Fin (k+1) → ℕ) :=
  let a : Fin (k+2) → ℕ := Fin.cons 3 b
  ramsey a - 2 < cap b + ∑ j : Fin (k+1), cap (Function.update a j.succ (b j-1))
section Count
open scoped Classical
variable {V : Type}
private def opp (p : Sym2 V → Prop) : Sym2 V → Prop := fun e => ¬ p e
private theorem twice (p : Sym2 V → Prop) : opp (opp p) = p := by
  funext e
  simp [opp]
private noncomputable def N (p : Sym2 V → Prop) (S : Finset V) (x : V) :=
  S.filter (fun y => y ≠ x ∧ p s(x,y))
private noncomputable def F (p : Sym2 V → Prop) (A B : Finset V) :=
  ∑ x ∈ A, (N p B x).card
private def Thin (p : Sym2 V → Prop) (S : Finset V) (r : ℕ) :=
  ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → p s(x,y)) → T.card ≤ r
variable {p : Sym2 V → Prop} {S A B : Finset V} {x y : V} {r : ℕ}
private theorem memN : y ∈ N p S x ↔ y ∈ S ∧ y ≠ x ∧ p s(x,y) := mem_filter
private theorem subN : N p S x ⊆ S := filter_subset _ _
private theorem swapN (hx : x ∈ S) (hy : y ∈ A) : y ∈ N p A x ↔ x ∈ N p S y := by
  rw [memN, memN, Sym2.eq_swap, ne_comm]
  simp [hx,hy]
private theorem thinSub (h : Thin p S r) (ha : A ⊆ S) : Thin p A r :=
  fun T ht => h T (ht.trans ha)
private theorem down (h : Thin p S (r+1)) (hx : x ∈ S) : Thin p (N p S x) r := by
  intro T ht hm
  have out : x ∉ T := fun he => (memN.mp (ht he)).2.1 rfl
  have hh := h (insert x T) (insert_subset hx (ht.trans subN)) (by
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl | htu <;> rcases mem_insert.mp hv with rfl | hv
    · exact (ne rfl).elim
    · exact (memN.mp (ht hv)).2.2
    · rw [Sym2.eq_swap]; exact (memN.mp (ht htu)).2.2
    · exact hm u htu v hv ne)
  rwa [card_insert_of_notMem out, Nat.add_le_add_iff_right] at hh

private theorem anti (h : Thin p S 1) : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → opp p s(x,y) := by
  intro x hx y hy ne he
  have hh := h {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by
    intro u hu v hv diff
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    all_goals first | exact (diff rfl).elim | exact he | rw [Sym2.eq_swap]; exact he)
  simp [ne] at hh

private theorem Fsym (p : Sym2 V → Prop) (A B : Finset V) : F p A B = F p B A := by
  unfold F N
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [Sym2.eq_swap, ne_comm]

private theorem sumsN (p : Sym2 V → Prop) (hx : x ∈ S) (f : V → ℕ) :
    ∑ y ∈ S, f y = f x + ∑ y ∈ N p S x, f y + ∑ y ∈ N (opp p) S x, f y := by
  have split : S.erase x = N p S x ∪ N (opp p) S x := by
    ext y
    simp only [mem_erase, mem_union, memN, opp]
    tauto
  have dj : Disjoint (N p S x) (N (opp p) S x) := by
    exact disjoint_left.mpr fun _ ha hb => (memN.mp hb).2.2 (memN.mp ha).2.2
  rw [← add_sum_erase _ _ hx, split, sum_union dj, add_assoc]
private theorem degs (p : Sym2 V → Prop) (hx : x ∈ S) :
    S.card = 1 + (N p S x).card + (N (opp p) S x).card := by
  simpa using sumsN p hx (fun _ => 1)
private theorem Feven (p : Sym2 V → Prop) (S : Finset V) : 2 ∣ F p S S := by
  induction S using Finset.induction_on with
  | empty => simp [F]
  | @insert x S hx ih =>
    have rule (A : Finset V) : F p (insert x S) A = (N p A x).card + F p S A :=
      sum_insert hx
    have loop : N p (insert x S) x = N p S x := by
      ext y
      simp only [memN,mem_insert]
      tauto
    rw [rule, loop, Fsym p S, rule, ← add_assoc, ← two_mul]
    exact dvd_add (dvd_mul_right _ _) ih
private theorem cut_count (p : Sym2 V → Prop) (hx : x ∈ S) :
    2 * F p (N p S x) S + F p (N (opp p) S x) (N (opp p) S x) =
      F p S S + F p (N p S x) (N p S x) := by
  let A := N p S x
  let B := N (opp p) S x
  have row (T : Finset V) : F p S T = (N p T x).card + F p A T + F p B T :=
    sumsN p hx _
  have loop : N p A x = A := by
    ext y
    exact ⟨fun h => subN h, fun h => memN.mpr ⟨h,(memN.mp h).2⟩⟩
  have nil : N p B x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y h
    exact (memN.mp (subN h)).2.2 (memN.mp h).2.2
  have rowA := row A
  have rowB := row B
  rw [loop,Fsym p S,Fsym p B] at rowA
  rw [nil,card_empty,Fsym p S] at rowB
  change 2 * F p A S + F p B B = F p S S + F p A A
  rw [row]
  change _ = A.card + _ + _ + _
  omega
private theorem noF (h : Thin p A 1) : F p A A = 0 := by
  apply sum_eq_zero
  intro v hv
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x h'
  obtain ⟨hx,ne,he⟩ := memN.mp h'
  exact anti h _ hv _ hx ne.symm he
private theorem upperDeg (g : Thin p S 2) (h : Thin (opp p) S r) (hx : x ∈ S) :
    (N p S x).card ≤ r := h _ subN (anti (down g hx))
private theorem split_two {V : Type} {t l : ℕ} {c : Paint V 2}
    (hc : Good ![t,l] c) (S : Finset V) :
    Thin (fun e => c e = 0) S (t-1) ∧ Thin (opp (fun e => c e = 0)) S (l-1) := by
  constructor
  · intro T _ hm
    have h : T.card < t := hc 0 T hm
    omega
  · intro T _ hm
    have h : T.card < l := hc 1 T (by
      intro x hx y hy ne
      exact (show ∀ i : Fin 2, i ≠ 0 → i = 1 by decide) _ (hm x hx y hy ne))
    omega

/-- One smaller density problem suffices. F counts ordered pairs.
At order 22 this is 60 edges. Higher orders are vacuous given R(3,7) ≤ 23. -/
def H1 : Prop :=
  ∀ (V : Type) (p : Sym2 V → Prop) (S : Finset V), 22 ≤ S.card → S.card ≤ 28 →
    Thin p S 2 → Thin (opp p) S 6 → S.card * 14 ≤ F p S S + 188

theorem no29 (density : H1) (tri : Thin p S 2) (ind : Thin (opp p) S 7)
    (size : S.card = 29) : False := by
  let δ (x : V) := 7 - (N p S x).card
  have mass (A : Finset V) (ha : A ⊆ S) :
      (∑ x ∈ A, δ x) + F p A S = A.card * 7 := by
    unfold F
    rw [← sum_add_distrib]
    have point (x) (hx : x ∈ A) : δ x + (N p S x).card = 7 :=
      Nat.sub_add_cancel (upperDeg tri ind (ha hx))
    rw [sum_congr rfl point, sum_const, smul_eq_mul]
  have total := mass S (Subset.rfl)
  rw [size] at total
  obtain ⟨x,hx,dx⟩ : ∃ x ∈ S, 0 < δ x := by
    by_contra! all
    have zero := sum_eq_zero (s:=S) (f:=δ) (fun z hz => Nat.eq_zero_of_le_zero (all z hz))
    have := Feven p S
    omega
  have heavy (v) (hv : v ∈ S) (pos : 0 < δ v) :
      (∑ z ∈ S, δ z) < 2 * ∑ z ∈ N p S v, δ z := by
    have d := degs p hv
    unfold δ at pos
    have lower := density V p (N (opp p) S v) (by omega) (by omega)
      (thinSub tri subN) (down ind hv)
    have eq := cut_count p hv
    rw [noF (down tri hv)] at eq
    have := mass (N p S v) subN
    omega
  have big := heavy x hx dx
  obtain ⟨y,hy,dy⟩ : ∃ y ∈ N p S x, 0 < δ y := by
    by_contra! all
    have zero := sum_eq_zero (s:=N p S x) (f:=δ) (fun z hz => Nat.eq_zero_of_le_zero (all z hz))
    omega
  have bigger := heavy y (subN hy) dy
  have apart : Disjoint (N p S x) (N p S y) := by
    apply disjoint_left.mpr
    intro z hz hyz
    exact anti (down tri hx) y hy z hz (memN.mp hyz).2.1.symm (memN.mp hyz).2.2
  have bound := sum_le_sum_of_subset (f:=δ) (union_subset
    (show N p S x ⊆ S from subN) (show N p S y ⊆ S from subN))
  rw [sum_union apart] at bound
  omega
end Count

theorem upper_38 (density : H1) : ramsey ![3,8] ≤ 29 := by
  obtain ⟨c,hc⟩ := at_cap (a:=![3,8]) (by decide)
  by_contra! bad
  have enough : 29 ≤ (univ : Finset (Fin (cap ![3,8]))).card := by
    rw [card_univ,Fintype.card_fin,cap]
    omega
  obtain ⟨T,_,sz⟩ := exists_subset_card_eq enough
  exact no29 density (split_two hc T).1 (split_two hc T).2 sz


/-- The residual triangle case has at least three active tail colours,
or a tail of length two whose sum is at least eight. -/
def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (b : Fin (k+1) → ℕ), (∀ j, 3 ≤ b j) →
    (2 ≤ k ∨ 8 ≤ ∑ j, b j) → Budget b → ParityRoom (limit b 2) (cap b) →
    limit b 2 < two 3 (cap b) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Paint V (k+2)),
      Fintype.card V = limit b 2 → Good (Fin.cons 3 b) c → Rigid b 2 c →
      Expansion (Fin.cons 3 b) c → Pressure (Fin.cons 3 b) (cap b) c →
      ∃ A : Finset V, RankLE c A 1 ∧ limit b 1 ≤ A.card

theorem case334 (density : H1) (b : Fin 2 → ℕ) (cases : b = ![3,4] ∨ b = ![4,3])
    {V : Type} [Fintype V] (c : Paint V 3) (eq : Fintype.card V = limit b 2)
    (g : Good (Fin.cons 3 b) c) :
    ∃ A : Finset V, RankLE c A 1 ∧ limit b 1 ≤ A.card := by
  have drop : cap b = limit b 1 := by
    have ha : ∀ i, 2 ≤ (Fin.cons 2 b : Fin 3 → ℕ) i := by
      rcases cases with rfl|rfl <;> decide
    have h : cap ((Fin.cons 2 b : Fin 3 → ℕ) ∘ (0 : Fin 3).succAbove) = limit b 1 :=
      OMA.R_mo_407089_R3.drop_capacity (i:=0) ha rfl
    simpa only [Fin.succAbove_zero,Fin.cons_comp_succ] using h
  obtain ⟨S,sz,st⟩ := OMA.R_mo_407089_R3.tail34_conditional (upper_38 density) b cases c eq g
  refine ⟨S,?_,drop.ge.trans sz.ge⟩
  intro T sub mt
  by_contra! big
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  exact st _ (sub hx) _ (sub hy) ne (mt _ hx _ hy ne)

theorem main : H1 → H2 → OMA.R_mo_407089_R3.H1 := by
  intro density step k hk b hb ex budget par size V _ _ c eq g rig
  have ok : Good (Fin.cons 3 b) c := g
  by_cases rem : 2 ≤ k ∨ 8 ≤ ∑ j, b j
  · exact step k hk b hb rem budget par size V c eq g rig
      (simultaneous_expansion eq ok) (pressure_of_max eq ok _)
  push Not at rem
  obtain ⟨small,tot⟩ := rem
  obtain rfl : k = 1 := by omega
  have a := hb 0
  have d := hb 1
  rw [Fin.sum_univ_two] at tot
  have fail : b 0 ≠ 3 ∨ b 1 ≠ 3 := by
    rcases ex with e|⟨j,h⟩
    · contradiction
    · fin_cases j <;> simp at h <;> tauto
  apply case334 density b _ c eq ok
  by_cases e : b 0 = 3
  · left; funext j; fin_cases j <;> simp <;> omega
  · right; funext j; fin_cases j <;> simp <;> omega


end OMA.R_mo_407089_R3_H1_R1
