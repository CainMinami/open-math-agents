import OMAStatements.S_mo_238846_c2

namespace OMA.S_mo_238846_c2
open SimpleGraph Function
noncomputable section
variable {V : Type} {k n : ℕ}

private def joins (c : V → Fin k) (e : List (V × V)) : Prop :=
  ∀ p ∈ e, c p.1 = c p.2

private def obey (c : V → Fin k) (r : Rule V) : Prop :=
  joins c r.1 → match r.2 with
    | none => False
    | some p => c p.1 = c p.2

private def good (c : V → Fin k) (rs : List (Rule V)) : Prop :=
  ∀ r ∈ rs, obey c r

open Classical in
private theorem count_eq [Fintype V] (P : (V → Fin k) → Prop) [DecidablePred P] :
    (∑ c, if P c then (1 : ℤ) else 0) = (Nat.card {c // P c} : ℤ) := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

private def descend (e : List (V × V)) :
    {c : V → Fin k // joins c e} ≃ (Quot (fun x y : V => (x,y) ∈ e) → Fin k) where
  toFun c := Quot.lift c.val (fun x y h => c.property (x,y) h)
  invFun g := ⟨fun x => g (Quot.mk _ x), fun p hp => congrArg g (Quot.sound hp)⟩
  left_inv c := rfl
  right_inv g := by
    funext q
    induction q using Quot.inductionOn
    rfl

open Classical in
private theorem count [Fintype V] (k : ℕ) (rs : List (Rule V)) (e : List (V × V)) :
    expansion k rs e =
      ∑ c : V → Fin k, if good c rs ∧ joins c e then (1 : ℤ) else 0 := by
  induction rs generalizing e with
  | nil =>
    simp only [expansion, good, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
    have : Finite (Quot (fun x y : V => (x,y) ∈ e)) :=
      Finite.of_surjective (Quot.mk _) (by intro q; induction q using Quot.inductionOn; exact ⟨_, rfl⟩)
    rw [count_eq, Nat.card_congr (descend (k := k) e), Nat.card_fun, Nat.card_fin, Nat.cast_pow]
  | cons r rs ih =>
    obtain ⟨a,b⟩ := r
    have app (c : V → Fin k) : joins c (a ++ e) ↔ joins c a ∧ joins c e := by
      simp [joins, or_imp, forall_and]
    have cons (c : V → Fin k) (p : V × V) :
        joins c (p :: (a ++ e)) ↔ c p.1 = c p.2 ∧ joins c (a ++ e) := by
      simp [joins]
    have step (c : V → Fin k) :
        good c ((a,b) :: rs) ↔ obey c (a,b) ∧ good c rs := by simp [good]
    cases b with
    | none =>
      simp only [expansion, ih, add_zero, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c _
      simp only [step, obey, app]
      split_ifs <;> grind
    | some p =>
      simp only [expansion, ih, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      simp only [step, obey, cons, app]
      split_ifs <;> grind

private theorem positive [Fintype V] (k : ℕ) (rs : List (Rule V)) :
    0 < expansion k rs [] ↔ ∃ c : V → Fin k, good c rs := by
  classical
  rw [count, count_eq (fun c : V → Fin k => good c rs ∧ joins c []), Int.natCast_pos, Nat.card_pos_iff]
  simp [joins]
  intros
  infer_instance

private def coherent (c : Vertex n → Fin k) : Prop :=
  (∀ T : Tree n, Injective (fun x => c (T,x))) ∧
  ∀ (T U : Tree n) (x y u v : Fin n), c (T,x) = c (U,u) → c (T,y) = c (U,v) →
    c (T,hop T x y) = c (U,hop U u v)

private theorem rules_iff (c : Vertex n → Fin k) : good c (rules n) ↔ coherent c := by
  simp only [good, rules, List.forall_mem_append, List.forall_mem_map, Finset.mem_toList,
    Finset.mem_univ, forall_const]
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · intro T x y h
      by_contra hn
      have bad := ha (T,⟨(x,y),hn⟩)
      exact bad (by simp [joins,h])
    · intro T U x y u v hx hy
      exact hb ((T,x,y),(U,u,v)) (by simp [joins,hx,hy])
  · rintro ⟨hi,hc⟩
    constructor
    · rintro ⟨T,⟨⟨x,y⟩,hne⟩⟩ h
      exact hne (hi T (h _ (List.mem_cons_self ..)))
    · rintro ⟨⟨T,x,y⟩,⟨U,u,v⟩⟩ h
      exact hc T U x y u v (h _ (List.mem_cons_self ..))
        (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private theorem decode (c : Vertex n → Fin k) (hc : coherent c) :
    ∃ f, UniversalPath n k f := by
  have total (i j : Fin k) : ∃ z : Fin k, ∀ (T : Tree n) (x y : Fin n),
      c (T,x) = i → c (T,y) = j → c (T,hop T x y) = z := by
    by_cases h : ∃ (T : Tree n) (x y : Fin n), c (T,x) = i ∧ c (T,y) = j
    · obtain ⟨U,u,v,hu,hv⟩ := h
      exact ⟨c (U,hop U u v), fun T x y hx hy =>
        hc.2 T U x y u v (hx.trans hu.symm) (hy.trans hv.symm)⟩
    · exact ⟨i, fun T x y hx hy => (h ⟨T,x,y,hx,hy⟩).elim⟩
  choose f hf using total
  refine ⟨f, fun G hG => ?_⟩
  let T : Tree n := ⟨G,hG⟩
  let h : Fin n ↪ Fin k := ⟨fun x => c (T,x), hc.1 T⟩
  have first (x y : Fin n) (p : G.Walk x y) (hp : p.IsPath) :
      f (h x) (h y) = h (p.getVert 1) := by
    have eq : (T.property.existsUnique_path x y).choose = p :=
      ((T.property.existsUnique_path x y).choose_spec.2 p hp).symm
    rw [← eq]
    exact (hf (h x) (h y) T x y rfl rfl).symm
  refine ⟨h, ?_⟩
  intro x y p hp m
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply, first x y p hp]
    cases p with
    | nil => exact ih _ .nil hp
    | cons a q =>
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero]
      exact ih _ q hp.of_cons

private theorem criterion (n k : ℕ) :
    0 < expansion k (rules n) [] ↔ ∃ f, UniversalPath n k f := by
  classical
  rw [positive]
  constructor
  · rintro ⟨c,hc⟩
    exact decode c ((rules_iff c).mp hc)
  · rintro ⟨f,hf⟩
    choose h hh using fun T : Tree n => hf T.val T.property
    have step (T : Tree n) (x y : Fin n) :
        f (h T x) (h T y) = h T (hop T x y) :=
      hh T x y _ (T.property.existsUnique_path x y).choose_spec.1 1
    refine ⟨fun a => h a.1 a.2, (rules_iff _).mpr ⟨fun T => (h T).injective, ?_⟩⟩
    intro T U x y u v hx hy
    exact (step T x y).symm.trans ((congrArg₂ f hx hy).trans (step U u v))

private theorem bound (n : ℕ) : 0 < expansion (Nat.card (Vertex n)) (rules n) [] := by
  classical
  let e : Vertex n ≃ Fin (Nat.card (Vertex n)) :=
    Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  refine (positive _ _).mpr ⟨e, (rules_iff _).mpr ⟨?_, ?_⟩⟩
  · intro T x y h
    exact congrArg Prod.snd (e.injective h)
  · intro T U x y u v hx hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective hx)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (e.injective hy)
    rfl

private theorem mono {j : ℕ} (h : j ≤ k) (hj : 0 < expansion j (rules n) []) :
    0 < expansion k (rules n) [] := by
  classical
  obtain ⟨c,hc⟩ := (positive _ _).mp hj
  obtain ⟨hi,hs⟩ := (rules_iff c).mp hc
  let e : Fin j ↪ Fin k := Fin.castLEEmb h
  refine (positive _ _).mpr ⟨fun a => e (c a), (rules_iff _).mpr ⟨?_, ?_⟩⟩
  · exact fun T => e.injective.comp (hi T)
  · intro T U x y u v hx hy
    exact congrArg e (hs T U x y u v (e.injective hx) (e.injective hy))

end
end OMA.S_mo_238846_c2

open OMA.S_mo_238846_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_238846_c2.main := by
  classical
  intro n
  let S := {k : ℕ | 0 < expansion k (rules n) []}
  have top : Nat.card (Vertex n) ∈ S := bound n
  have h : sInf S ∈ S := Nat.sInf_mem ⟨_, top⟩
  have eq : answer n = sInf S := by
    unfold answer
    suffices (Finset.range (Nat.card (Vertex n))).filter
        (fun k => expansion k (rules n) [] = 0) = Finset.range (sInf S) by
      rw [this, Finset.card_range]
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_,hk⟩
      exact lt_of_not_ge (fun he => (ne_of_gt (mono he h)) hk)
    · intro hk
      refine ⟨hk.trans_le (Nat.sInf_le top), le_antisymm ?_ ?_⟩
      · exact le_of_not_gt (fun hp => hk.not_ge (Nat.sInf_le (s := S) hp))
      · rw [count]
        exact Finset.sum_nonneg fun _ _ => by split <;> simp
  rw [eq]
  exact ⟨(criterion n _).mp h, fun k hk => Nat.sInf_le (s := S) ((criterion n k).mpr hk)⟩
