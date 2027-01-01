import OMAStatements.S_mo_301406_c2
open Finset
namespace OMA.S_mo_301406_c2
noncomputable section
open scoped Classical
variable {n : ℕ} {A B S T : V n} {g : List (Edge n)} {l k : ℕ}

def I (P : Prop) : ℝ := if P then 1 else 0
def E (p : ℝ) (f : List (Edge n) → ℝ) := mean p f (trials n) []

lemma Isum {α : Type} (s : Finset α) (P : α → Prop)
    (hu : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) :
    (∑ a ∈ s, I (P a)) = I (∃ a ∈ s, P a) := by
  by_cases h : ∃ a ∈ s, P a
  · rw [I, if_pos h]
    obtain ⟨a, ha, hp⟩ := h
    rw [sum_eq_single_of_mem a ha]
    · simp [I, hp]
    · intro b hb hn
      exact if_neg (fun q => hn (hu b hb a ha q hp))
  · rw [show I (∃ a ∈ s, P a) = 0 from if_neg h]
    exact sum_eq_zero fun a ha => if_neg fun q => h ⟨a, ha, q⟩

lemma Esum {α : Type} (p : ℝ) (s : Finset α) (f : α → List (Edge n) → ℝ) :
    E p (fun g => ∑ a ∈ s, f a g) = ∑ a ∈ s, E p (f a) := by
  unfold E
  generalize trials n = es
  generalize ([] : List (Edge n)) = g
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => simp only [mean, ih, mul_sum, sum_add_distrib]

lemma Esub (p : ℝ) (f h : List (Edge n) → ℝ) :
    E p (fun g => f g - h g) = E p f - E p h := by
  unfold E
  generalize trials n = es
  generalize ([] : List (Edge n)) = g
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => simp only [mean, ih]; ring

lemma ED (p : ℝ) (A B : V n) (l : ℕ) :
    E p (fun g => I (good g A B l)) = D p A B l := by
  suffices ∀ es (g : List (Edge n)), mean p (fun h => I (good h A B l)) es g =
      degrees p A B l es (deg B g) from this _ []
  intro es
  induction es with
  | nil =>
    intro g
    rw [mean, degrees]
    unfold I good
    by_cases a : ∀ v ∈ B, v ∉ A → l ≤ deg B g v
    · exact Eq.trans (if_pos a) (if_pos a).symm
    · exact Eq.trans (if_neg a) (if_neg a).symm
  | cons e es ih => intro g; simp only [mean, ih, degrees]; rfl

def usesOnly (R : V n → Fin n → Prop) (P : List (Edge n) → Prop) :=
  ∀ g h, (∀ C v, R C v → deg C g v = deg C h v) → (P g ↔ P h)

lemma unchanged {R : V n → Fin n → Prop} {P : List (Edge n) → Prop}
    (hp : usesOnly R P) (p : ℝ) (es : List (Edge n)) (g h : List (Edge n))
    (he : ∀ C v, R C v → deg C g v = deg C h v) :
    mean p (fun x => I (P x)) es g = mean p (fun x => I (P x)) es h := by
  induction es generalizing g h with
  | nil => simp only [mean, hp g h he]
  | cons e es ih =>
    simp only [mean]
    rw [ih g h he,
      ih (e :: g) (e :: h) (by intro C v hv; simp only [deg, he C v hv])]

lemma splitE (p : ℝ) (T : V n) (P Q : List (Edge n) → Prop)
    (hp : usesOnly (fun C _ => C ⊆ T) P)
    (hq : usesOnly (fun _ v => v ∉ T) Q) :
    E p (fun g => I (P g ∧ Q g)) = E p (fun g => I (P g)) * E p (fun g => I (Q g)) := by
  unfold E
  generalize trials n = es
  generalize ([] : List (Edge n)) = g
  induction es generalizing g with
  | nil => by_cases h : P g <;> simp [mean, I, h]
  | cons e es ih =>
    simp only [mean, ih]
    by_cases ht : e.val ⊆ T
    · rw [unchanged hq p es (e :: g) g (by
        intro C v hv
        have h : v ∉ e.val := fun a => hv (ht a)
        simp [deg, hit, h])]
      ring
    · rw [unchanged hp p es (e :: g) g (by
        intro C v hc
        have h : ¬ e.val ⊆ C := fun a => ht (Subset.trans a hc)
        simp [deg, hit, h])]
      ring

def closedAt (g : List (Edge n)) (A B : V n) (k : ℕ) :=
  ∀ U, A ⊆ U → U ⊆ B → good g A U k → U ⊆ A

def remEvent (A B : V n) (l k : ℕ) (g : List (Edge n)) :=
  good g A B l ∧ closedAt g A B k

lemma remUses (A B : V n) (l k : ℕ) (R : V n → Fin n → Prop)
    (hr : ∀ C, C ⊆ B → ∀ v, v ∉ A → R C v) :
    usesOnly R (remEvent A B l k) := by
  intro g h he
  have eq : ∀ C, C ⊆ B → ∀ j, good g A C j ↔ good h A C j := by
    intro C hc j
    constructor
    · intro H v hv ha; rw [← he C v (hr C hc v ha)]; exact H v hv ha
    · intro H v hv ha; rw [he C v (hr C hc v ha)]; exact H v hv ha
  unfold remEvent closedAt
  rw [eq B (Subset.refl _) l]
  exact and_congr_right fun _ => ⟨fun H U a b c => H U a b ((eq U b k).mpr c),
    fun H U a b c => H U a b ((eq U b k).mp c)⟩

lemma monoDeg (h : S ⊆ T) (g : List (Edge n)) (v : Fin n) :
    deg S g v ≤ deg T g v := by
  induction g with
  | nil => exact le_rfl
  | cons e g ih =>
    apply Nat.add_le_add ih
    unfold hit
    split
    · next a => rw [if_pos ⟨Subset.trans a.1 h, a.2⟩]
    · exact Nat.zero_le _

lemma contains (h : closedAt g T B k) (ht : T ⊆ B) (hs : S ⊆ B)
    (ha : A ⊆ T) (q : good g A S k) : S ⊆ T := by
  apply Subset.trans (subset_union_right (s₁ := T) (s₂ := S))
  apply h _ subset_union_left (union_subset ht hs)
  intro v hv hn
  exact le_trans (q v ((mem_union.mp hv).resolve_left hn) (fun a => hn (ha a)))
    (monoDeg subset_union_right g v)

lemma existsClosed (g : List (Edge n)) (hab : A ⊆ B) (k : ℕ) :
    ∃ T, A ⊆ T ∧ T ⊆ B ∧ good g A T k ∧ closedAt g T B k := by
  let s := B.powerset.filter fun T => A ⊆ T ∧ good g A T k
  have hs : A ∈ s := mem_filter.mpr ⟨mem_powerset.mpr hab, Subset.refl _,
    fun _ hv hn => (hn hv).elim⟩
  obtain ⟨T, ht, hm⟩ := exists_max_image s card ⟨A, hs⟩
  obtain ⟨hb, ha, hg⟩ := mem_filter.mp ht
  refine ⟨T, ha, mem_powerset.mp hb, hg, ?_⟩
  intro U hu ub q
  have hU : U ∈ s := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ub, Subset.trans ha hu, ?_⟩
    intro v hv hn
    by_cases hv' : v ∈ T
    · exact le_trans (hg v hv' hn) (monoDeg hu g v)
    · exact q v hv hv'
  exact (eq_of_subset_of_card_le hu (hm U hU)).symm.subset

lemma partitionRem (hab : A ⊆ B) (hl : l ≤ k) (g : List (Edge n)) :
    I (remEvent A B l k g) = I (good g A B l) -
      ∑ T ∈ B.powerset.filter (fun T => A ⊂ T),
        I (good g A T k ∧ remEvent T B l k g) := by
  rw [Isum]
  · have eq : (∃ T ∈ B.powerset.filter (fun T => A ⊂ T),
        good g A T k ∧ remEvent T B l k g) ↔ good g A B l ∧ ¬ closedAt g A B k := by
      constructor
      · rintro ⟨T, ht, q, w, _⟩
        obtain ⟨hb, ha⟩ := mem_filter.mp ht
        have tb := mem_powerset.mp hb
        refine ⟨?_, fun h => ha.2 (h T ha.1 tb q)⟩
        intro v hv hn
        by_cases a : v ∈ T
        · exact le_trans hl (le_trans (q v a hn) (monoDeg tb g v))
        · exact w v hv a
      · rintro ⟨q, hn⟩
        obtain ⟨T, ha, hb, ht, hc⟩ := existsClosed g hab k
        have hne : A ≠ T := by
          rintro rfl
          exact hn hc
        exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr hb, Finset.ssubset_iff_subset_ne.mpr ⟨ha,hne⟩⟩,
          ht, (fun v hv nv => q v hv (fun a => nv (ha a))), hc⟩
    rw [eq]
    by_cases h : good g A B l <;> by_cases c : closedAt g A B k <;>
      simp [I, remEvent, h, c]
  · intro S hs T ht q w
    obtain ⟨sb, sa⟩ := mem_filter.mp hs
    obtain ⟨tb, ta⟩ := mem_filter.mp ht
    exact Subset.antisymm
      (contains w.2.2 (mem_powerset.mp tb) (mem_powerset.mp sb) ta.1 q.1)
      (contains q.2.2 (mem_powerset.mp sb) (mem_powerset.mp tb) sa.1 w.1)

lemma ER (p : ℝ) (hab : A ⊆ B) (hl : l ≤ k) (r : ℕ) (hr : B.card < A.card + r) :
    E p (fun g => I (remEvent A B l k g)) = residual p B l k r A := by
  induction r generalizing A with
  | zero => have := card_le_card hab; omega
  | succ r ih =>
    rw [funext (partitionRem hab hl), Esub, ED, Esum, residual]
    congr 1
    apply sum_congr rfl
    intro T ht
    obtain ⟨hb, ha⟩ := mem_filter.mp ht
    have hT := card_lt_card ha
    rw [splitE p T (fun g => good g A T k) (remEvent T B l k) ?_
      (remUses _ _ _ _ _ (fun _ _ _ h => h)), ED, ih (mem_powerset.mp hb) (by omega)]
    intro g h he
    unfold good
    simp only [he T _ (Subset.refl _)]

lemma lastSplit (g : List (Edge n)) (k : ℕ) (S : V n) (hs : S.Nonempty) :
    last g k S ↔ remEvent ∅ S k (k+1) g ∧ remEvent S univ 0 k g := by
  constructor
  · rintro ⟨_, q, mx, hn⟩
    refine ⟨⟨q, fun U _ _ hu => (hn U hu).subset⟩, fun _ _ _ => Nat.zero_le _, ?_⟩
    intro U hu _ h
    apply mx
    intro v hv nv
    by_cases a : v ∈ S
    · exact le_trans (q v a nv) (monoDeg hu g v)
    · exact h v hv a
  · rintro ⟨⟨q, hc⟩, _, he⟩
    have mx : ∀ T, good g ∅ T k → T ⊆ S := fun T h =>
      contains he (subset_univ _) (subset_univ _) (empty_subset _) h
    refine ⟨hs, q, mx, ?_⟩
    intro T h
    have ht := mx T fun v hv nv => Nat.le_of_succ_le (h v hv nv)
    exact Subset.antisymm (hc T (empty_subset _) ht h) (empty_subset _)

lemma last_le (a : last g k S) (b : last g l T) : k ≤ l := by
  by_contra! h
  exact a.1.ne_empty (b.2.2.2 S fun v hv nv => le_trans h (a.2.1 v hv nv))

lemma deg_bound (S : V n) (g : List (Edge n)) (v : Fin n) : deg S g v ≤ g.length := by
  induction g with
  | nil => exact le_rfl
  | cons e g ih =>
    simp only [deg, List.length_cons]
    apply Nat.add_le_add ih
    unfold hit
    split <;> omega

lemma last_bound (a : last g k S) : k ≤ g.length := by
  obtain ⟨v,hv⟩ := a.1
  exact le_trans (a.2.1 v hv (notMem_empty _)) (deg_bound S g v)

lemma mean_congr_len (p : ℝ) (f h : List (Edge n) → ℝ) (es g : List (Edge n))
    (he : ∀ x : List (Edge n), x.length ≤ es.length + g.length → f x = h x) :
    mean p f es g = mean p h es g := by
  induction es generalizing g with
  | nil => exact he g (by simp)
  | cons e es ih =>
    simp only [mean]
    rw [ih g (by intro x hx; apply he; simp only [List.length_cons]; omega),
      ih (e :: g) (by intro x hx; apply he; simp only [List.length_cons] at *; omega)]

lemma last_unique (a : last g k S) (b : last g l T) : S = T := by
  have e := le_antisymm (last_le a b) (last_le b a)
  subst l
  exact Subset.antisymm (b.2.2.1 S a.2.1) (a.2.2.1 T b.2.1)

def sizeEvent (m : ℕ) (g : List (Edge n)) := ∃ k S, last g k S ∧ S.card = m

lemma size_sum (m : ℕ) (g : List (Edge n)) (hg : g.length ≤ (trials n).length) :
    I (sizeEvent m g) = ∑ k ∈ range ((trials n).length + 1),
      ∑ S ∈ (univ : V n).powerset.filter (fun S => S.Nonempty ∧ S.card = m),
        I (last g k S) := by
  let s := (univ : V n).powerset.filter (fun S => S.Nonempty ∧ S.card = m)
  have h (k : ℕ) : (∑ S ∈ s, I (last g k S)) = I (∃ S ∈ s, last g k S) :=
    Isum s _ fun _ _ _ _ => last_unique
  change _ = ∑ k ∈ range ((trials n).length + 1), ∑ S ∈ s, I (last g k S)
  simp only [h]
  rw [Isum]
  · apply congrArg I
    apply propext
    constructor
    · rintro ⟨k,S,a,b⟩
      exact ⟨k, mem_range.mpr (Nat.lt_succ_of_le (le_trans (last_bound a) hg)), S,
        mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),a.1,b⟩,a⟩
    · rintro ⟨k,_,S,hs,a⟩
      exact ⟨k,S,a,(mem_filter.mp hs).2.2⟩
  · rintro i _ j _ ⟨S,_,a⟩ ⟨T,_,b⟩
    exact le_antisymm (last_le a b) (last_le b a)

lemma law_eq (n : ℕ) (p : ℝ) (m : ℕ) : mass n p m = law n p m := by
  change E p (fun g : List (Edge n) => I (sizeEvent m g)) = _
  let s := (univ : V n).powerset.filter (fun S => S.Nonempty ∧ S.card = m)
  trans E p (fun g => ∑ k ∈ range ((trials n).length + 1), ∑ S ∈ s, I (last g k S))
  · apply mean_congr_len
    intro g hg
    exact size_sum m g (by simpa using hg)
  rw [Esum, law]
  apply sum_congr rfl
  intro k _
  rw [Esum]
  apply sum_congr rfl
  intro S hs
  have hn : S.Nonempty := (mem_filter.mp hs).2.1
  have hc : S.card ≤ n := by simpa using card_le_univ S
  simp only [lastSplit _ _ _ hn]
  rw [splitE p S (remEvent ∅ S k (k+1)) (remEvent S univ 0 k)
    (remUses _ _ _ _ _ (fun _ h _ _ => h)) (remUses _ _ _ _ _ (fun _ _ _ h => h)),
    ER p (empty_subset S) (Nat.le_succ k) (n+1) (by omega),
    ER p (subset_univ S) (Nat.zero_le k) (n+1) (by simp; omega)]

lemma existsLast (hn : 0 < n) (g : List (Edge n)) : ∃ k S, last g k S := by
  let s := (range (g.length+1)).filter fun k => ∃ S : V n, S.Nonempty ∧ good g ∅ S k
  have h0 : 0 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), univ,
    ⟨⟨0,hn⟩, mem_univ _⟩, fun _ _ _ => Nat.zero_le _⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image s id ⟨0,h0⟩
  obtain ⟨T,ht,q⟩ := (mem_filter.mp hk).2
  obtain ⟨S,ha,hb,w,c⟩ := existsClosed g (empty_subset (univ : V n)) k
  have mx : ∀ U, good g ∅ U k → U ⊆ S :=
    fun U a => contains c hb (subset_univ _) ha a
  refine ⟨k,S,ht.mono (mx T q),w,mx,?_⟩
  intro U hu
  by_contra h
  have hne := nonempty_iff_ne_empty.mpr h
  obtain ⟨v,hv⟩ := hne
  have bound := deg_bound U g v
  have hk' : k+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (le_trans (hu v hv (notMem_empty _)) bound)), U,⟨v,hv⟩,hu⟩
  exact Nat.not_succ_le_self k (hm _ hk')

lemma normalize (hn : 0 < n) (p : ℝ) : (∑ m ∈ range (n+1), law n p m) = 1 := by
  simp only [← law_eq]
  change (∑ m ∈ range (n+1), E p (fun g : List (Edge n) => I (sizeEvent m g))) = 1
  rw [← Esum]
  have one (g : List (Edge n)) : (∑ m ∈ range (n+1), I (sizeEvent m g)) = 1 := by
    rw [Isum]
    · obtain ⟨k,S,a⟩ := existsLast hn g
      have hc : S.card ≤ n := by simpa using card_le_univ S
      exact if_pos ⟨S.card, mem_range.mpr (by omega), k,S,a,rfl⟩
    · rintro i _ j _ ⟨k,S,a,rfl⟩ ⟨l,T,b,rfl⟩
      rw [last_unique a b]
  rw [funext one]
  unfold E
  generalize trials n = es
  generalize ([] : List (Edge n)) = g
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => simp only [mean, ih]; ring

end
end OMA.S_mo_301406_c2

open OMA.S_mo_301406_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_301406_c2.main := by
  intro n hn p _ _
  refine ⟨law_eq n p, ?_, normalize hn p⟩
  intro c hc
  rw [← law_eq]
  unfold outsideMass mass
  apply congrArg (fun f => mean p f (trials n) [])
  funext g
  have eq (S : V n) : (univ \ S).card = c ↔ S.card = n-c := by
    have h := card_sdiff_add_card_eq_card (subset_univ S)
    simp only [card_univ, Fintype.card_fin] at h
    omega
  change I (∃ k S, last g k S ∧ (univ \ S).card = c) = I (sizeEvent (n-c) g)
  apply congrArg I
  apply propext
  constructor
  · rintro ⟨k,S,a,b⟩
    exact ⟨k,S,a,(eq S).mp b⟩
  · rintro ⟨k,S,a,b⟩
    exact ⟨k,S,a,(eq S).mpr b⟩
