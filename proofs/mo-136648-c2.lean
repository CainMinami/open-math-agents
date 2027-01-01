import OMAStatements.S_mo_136648_c2

namespace OMA.S_mo_136648_c2
noncomputable section
open scoped Classical
open SimpleGraph

variable {E I V : Type} {k : ℕ}

section Calculus
variable [Fintype E]

/- mass 给出每个单项式在权重 W 下的和。Acts 表示乘以指定函数。 -/
private def mass (W : Finset E → ℤ) (s : Finset E) : ℤ :=
  ∑ a : Finset E, if s ⊆ a then W a else 0

private def Acts (x : Op E) (F : Finset E → ℤ) : Prop :=
  ∀ W, x (mass W) = mass (fun a => F a * W a)

private def Models (x : Op E) (P : Finset E → Prop) : Prop :=
  Acts x (fun a => if P a then 1 else 0)

variable {x y : Op E} {P Q : Finset E → Prop}

private lemma Models.change (h : Models x P) (e : ∀ a, P a ↔ Q a) : Models x Q :=
  (show P = Q from funext fun a => propext (e a)) ▸ h

private lemma mbit (e : E) : Models (bit e) (fun a => e ∈ a) := by
  intro W
  funext s
  unfold bit mass
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : e ∈ a <;> simp [Finset.insert_subset_iff, he]

private lemma mtest (p : Prop) : Models (test p : Op E) (fun _ => p) := by
  intro W
  funext s
  by_cases h : p <;> simp [test, h, mass]

private lemma Models.negate (h : Models x P) : Models (neg x) (fun a => ¬ P a) := by
  intro W
  funext s
  unfold neg
  rw [h W]
  unfold mass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P a <;> simp [hp]

private lemma Models.conj (h : Models x P) (g : Models y Q) :
    Models (both x y) (fun a => P a ∧ Q a) := by
  intro W
  simp only [both, Function.comp_apply, g W, h _]
  apply congrArg mass
  funext a
  by_cases hp : P a <;> simp [hp]

private lemma Models.disj (h : Models x P) (g : Models y Q) :
    Models (either x y) (fun a => P a ∨ Q a) :=
  (h.negate.conj g.negate).negate.change fun _ => by tauto

variable {f : I → Op E} {R : I → Finset E → Prop}

private lemma mall [Fintype I] (h : ∀ i, Models (f i) (R i)) :
    Models (every f) (fun a => ∀ i, R i a) := by
  have aux (l : List I) : Models (l.foldr (fun i t => both (f i) t) id)
      (fun a => ∀ i ∈ l, R i a) := by
    induction l with
    | nil => intro W; simp
    | cons i l ih => exact ((h i).conj ih).change fun a => by simp
  exact (aux Finset.univ.toList).change fun a => by simp

private lemma many [Fintype I] (h : ∀ i, Models (f i) (R i)) :
    Models (someOf f) (fun a => ∃ i, R i a) :=
  (mall fun i => (h i).negate).negate.change fun _ => by simp

private lemma actsSum {F : I → Finset E → ℤ} (s : Finset I)
    (h : ∀ i, Acts (f i) (F i)) : Acts (addOps s f) (fun a => ∑ i ∈ s, F i a) := by
  intro W
  funext t
  simp only [addOps, h _ W]
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : t ⊆ a <;> simp [ha, Finset.sum_mul]

private lemma actsPoly {L : Op E} {F : Finset E → ℤ} (h : Acts L F) (l : List ℕ) :
    Acts (l.foldr (fun (j : ℕ) (t : Op E) w s => L (t w) s - (j : ℤ) * t w s) id)
      (fun a => (l.map fun j : ℕ => F a - (j : ℤ)).prod) := by
  induction l with
  | nil => intro W; simp
  | cons j l ih =>
    intro W
    funext s
    simp only [List.foldr_cons, ih W, h _, List.map_cons, List.prod_cons]
    unfold mass
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : s ⊆ a <;> simp [ha, sub_mul, mul_assoc]

private lemma select_ok {L : Op E} {F : Finset E → ℕ} {m : ℕ}
    (h : Acts L (fun a => (F a : ℤ))) (bound : ∀ a, F a ≤ m) (n : ℕ) :
    Models (selectCount L m n) (fun a => F a = n) := by
  let js := (Finset.range (m+1)).erase n
  let den := ∏ j ∈ js, ((n : ℤ) - j)
  have hn : den ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp hj).1.symm)
  have poly (a : Finset E) : (∏ j ∈ js, ((F a : ℤ) - j)) =
      den * (if F a = n then 1 else 0) := by
    by_cases he : F a = n
    · simp [he, den]
    · rw [if_neg he, mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (bound a))⟩) (sub_self _)
  intro W
  funext s
  have hw := actsPoly h js.toList W
  simp only [Finset.prod_map_toList, poly] at hw
  unfold selectCount
  dsimp only
  rw [hw]
  refine Eq.trans ?_ (Int.mul_ediv_cancel_left _ hn)
  congr 1
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : s ⊆ a <;> simp [ha]

private lemma mnumber [Fintype I] (h : ∀ i, Models (f i) (R i)) (B : ℕ → Prop) :
    Models (number f B) (fun a => B {i | R i a}.ncard) := by
  let F := fun a => {i | R i a}.ncard
  have hb (a) : F a ≤ Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have hs : Acts (addOps Finset.univ f) (fun a => (F a : ℤ)) := by
    have he := actsSum (f := f) (F := fun i a => if R i a then 1 else 0) Finset.univ h
    have eqn (a : Finset E) : (∑ i, if R i a then (1 : ℤ) else 0) = F a := by
      simp [F, ← Set.fintypeCard_eq_ncard, Set.coe_ofPred, Fintype.card_subtype, Finset.sum_boole]
    simp_rw [eqn] at he
    exact he
  have ht := actsSum (f := selectCount (addOps Finset.univ f) (Fintype.card I))
    (F := fun n a => @ite ℤ (F a = n) (Classical.propDecidable _) 1 0)
    ((Finset.range (Fintype.card I + 1)).filter B) (select_ok hs hb)
  have eqn (a : Finset E) : (∑ n ∈ (Finset.range (Fintype.card I + 1)).filter B,
      if F a = n then (1 : ℤ) else 0) = if B (F a) then 1 else 0 := by
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_of_le (hb a)]
  have he (a : Finset E) (n : ℕ) :
      @ite ℤ (F a = n) (Classical.propDecidable _) 1 0 = if F a = n then 1 else 0 := by
    by_cases hh : F a = n <;> simp [hh]
  simp_rw [he, eqn] at ht
  exact ht

private lemma countModels (h : Models x P) :
    x moment ∅ = (Nat.card {a // P a} : ℤ) := by
  have hm : (moment : Finset E → ℤ) = mass (fun _ => 1) := by
    funext s
    unfold mass
    simp only [Finset.sum_boole]
    have he : Finset.univ.filter (fun a : Finset E => s ⊆ a) =
        Finset.Icc s Finset.univ := by
      ext a
      simp
    rw [he, Finset.card_Icc_finset (Finset.subset_univ s)]
    simp [moment, Nat.card_eq_fintype_card]
  rw [hm, h _, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [mass, Finset.sum_boole]

end Calculus

/- 先用有界游走证明连通性，再使用自然数值的图距离。 -/
private def near (G : SimpleGraph V) (n : ℕ) (u v : V) : Prop :=
  ∃ w : G.Walk u v, w.length ≤ n

private lemma near_iff {G : SimpleGraph V} (hc : G.Connected) (n : ℕ) (u v : V) :
    near G n u v ↔ G.dist u v ≤ n := by
  constructor
  · rintro ⟨w, hw⟩
    exact (dist_le w).trans hw
  · intro h
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
    exact ⟨w, hw.le.trans h⟩

private lemma near_zero (G : SimpleGraph V) (u v : V) : u = v ↔ near G 0 u v := by
  constructor
  · rintro rfl
    exact ⟨.nil, le_rfl⟩
  · rintro ⟨w, hw⟩
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw

private lemma near_step (G : SimpleGraph V) (n : ℕ) (u v : V) :
    (u = v ∨ ∃ z, G.Adj u z ∧ near G n z v) ↔ near G (n+1) u v := by
  constructor
  · rintro (rfl | ⟨z, h, w, hw⟩)
    · exact ⟨.nil, Nat.zero_le _⟩
    · exact ⟨.cons h w, Nat.succ_le_succ hw⟩
  · rintro ⟨w, hw⟩
    cases w with
    | nil => exact Or.inl rfl
    | cons h w => exact Or.inr ⟨_, h, w, Nat.le_of_succ_le_succ hw⟩

variable [Fintype V]

private lemma span_iff [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    ((∀ u v, near G n u v) ∧ (n = 0 ∨ ∃ u v, ¬ near G (n-1) u v)) ↔
      G.Connected ∧ G.diam = n := by
  constructor
  · rintro ⟨all, tight⟩
    have hc : G.Connected := G.connected_iff.mpr
      ⟨fun u v => ⟨(all u v).choose⟩, inferInstance⟩
    refine ⟨hc, le_antisymm ?_ ?_⟩
    · obtain ⟨u,v,h⟩ := G.exists_dist_eq_diam
      exact h ▸ (near_iff hc n u v).mp (all u v)
    · rcases tight with h | ⟨u,v,h⟩
      · omega
      rw [near_iff hc] at h
      have hd : G.dist u v ≤ G.diam := dist_le_diam (connected_iff_ediam_ne_top.mp hc)
      omega
  · rintro ⟨hc, rfl⟩
    refine ⟨fun u v => (near_iff hc _ u v).mpr (dist_le_diam
      (connected_iff_ediam_ne_top.mp hc)), ?_⟩
    by_cases h : G.diam = 0
    · exact Or.inl h
    obtain ⟨u,v,hv⟩ := G.exists_dist_eq_diam
    refine Or.inr ⟨u,v,?_⟩
    rw [near_iff hc, hv]
    omega

section Metric
variable [Fintype E] {a : V → V → Op E} {D : Finset E → SimpleGraph V}
    (ha : ∀ u v, Models (a u v) (fun A => (D A).Adj u v))
include ha

private lemma mwithin (n : ℕ) (u v : V) :
    Models (within a n u v) (fun A => near (D A) n u v) := by
  induction n generalizing u with
  | zero => exact (mtest _).change fun A => near_zero (D A) u v
  | succ n ih =>
    rw [within]
    exact ((mtest _).disj (many fun z => (ha u z).conj (ih z))).change
      fun A => near_step (D A) n u v

private lemma mspan [Nonempty V] (n : ℕ) :
    Models (spanRule a n) (fun A => (D A).Connected ∧ (D A).diam = n) :=
  ((mall fun u => mall fun v => mwithin ha n u v).conj
    ((mtest (n = 0)).disj (many fun u => many fun v =>
      (mwithin ha (n-1) u v).negate))).change fun A => span_iff (D A) n

private lemma mbounds (c : Option ℕ) :
    Models (bounds a c) (fun A => ∀ t, c = some t → ∀ v, ((D A).neighborSet v).ncard ≤ t) := by
  apply (mall fun v => mnumber (ha v) (fun n => ∀ t, c = some t → n ≤ t)).change
  intro A
  exact ⟨fun h t ht v => h v t ht, fun h v t ht => h t ht v⟩

private lemma mlayers (d : Fin k → ℕ) (o : V) (b : Bool) :
    Models (layers a d o b) (fun A => ∃ r, (b = true → r = o) ∧
      ∀ i : Fin k, {v | near (D A) (i.val+1) r v ∧ ¬near (D A) i.val r v}.ncard = d i) :=
  many fun r => (mtest _).conj (mall fun i : Fin k =>
    mnumber (fun v => (mwithin ha (i.val+1) r v).conj (mwithin ha i.val r v).negate) _)

end Metric

omit [Fintype V] in
private lemma shell_eq {G : SimpleGraph V} (hc : G.Connected) (i : ℕ) (r : V) :
    {v | near G (i+1) r v ∧ ¬near G i r v} = {v | G.dist r v = i+1} := by
  ext v
  simp only [Set.mem_ofPred_eq, near_iff hc]
  omega

section Variables

private def clean (p : Equiv.Perm V) (A : Finset (CycleVar p)) : Prop :=
  ∀ v, varOf p s(v, v) ∉ A

private def decode (p : Equiv.Perm V) (A : Finset (CycleVar p)) : SimpleGraph V :=
  fromEdgeSet {e | varOf p e ∈ A}

omit [Fintype V] in
private lemma decoded_edges (p : Equiv.Perm V) {A : Finset (CycleVar p)} (h : clean p A) :
    (decode p A).edgeSet = {e | varOf p e ∈ A} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    change (decode p A).Adj u v ↔ varOf p s(u, v) ∈ A
    rw [decode, fromEdgeSet_adj]
    exact and_iff_left_of_imp fun hv he => h v (he ▸ hv)

private lemma rule_count (p : Equiv.Perm V) (d : Fin k → ℕ) (o : V)
    (b : Bool) (c : Option ℕ) :
    rules p d o b c moment ∅ =
      (Nat.card {A // clean p A ∧ valid d o b c (decode p A)} : ℤ) := by
  let : Nonempty V := ⟨o⟩
  let : Fintype (CycleVar p) := Fintype.ofFinite _
  have ha (u v : V) : Models (both (bit (varOf p s(u,v))) (test (u ≠ v)))
      (fun A => (decode p A).Adj u v) :=
    (mbit _).conj (mtest _)
  apply countModels
  apply ((mall fun v => (mbit (varOf p s(v,v))).negate).conj
    ((mspan ha k).conj (((mtest (b ≠ true)).disj
      (mnumber (fun e => mbit (varOf p e)) (fun n => n + 1 = Nat.card V))).conj
      ((mbounds ha c).conj (mlayers ha d o b))))).change
  intro A
  refine and_congr_right fun hclean => ?_
  rw [← decoded_edges p (A := A) hclean, ← Nat.card_coe_set_eq]
  unfold valid profile
  by_cases hc : (decode p A).Connected
  · simp only [shell_eq hc, isTree_iff_connected_and_card, hc, true_and]
    cases b <;> simp
  · simp only [hc, false_and]

omit [Fintype V] in
private lemma invariant_decode (p : Equiv.Perm V) (A : Finset (CycleVar p)) (u v : V) :
    (decode p A).Adj (p u) (p v) ↔ (decode p A).Adj u v := by
  have he : varOf p s(u,v) = varOf p s(p u, p v) := Quot.sound rfl
  simp only [decode, fromEdgeSet_adj, Set.mem_ofPred_eq, he, ne_eq, p.injective.eq_iff]

omit [Fintype V] in
private lemma decode_inj (p : Equiv.Perm V) {A B : Finset (CycleVar p)}
    (ha : clean p A) (hb : clean p B) (e : decode p A = decode p B) : A = B := by
  have h := congrArg SimpleGraph.edgeSet e
  rw [decoded_edges p ha, decoded_edges p hb] at h
  ext t
  induction t using Quot.inductionOn with
  | _ x => exact Set.ext_iff.mp h x

private lemma decode_surj (p : Equiv.Perm V) (G : SimpleGraph V)
    (h : ∀ u v, G.Adj (p u) (p v) ↔ G.Adj u v) :
    ∃ A, clean p A ∧ decode p A = G := by
  let : Fintype (CycleVar p) := Fintype.ofFinite _
  have compat : ∀ x y : Sym2 V, Sym2.map p x = y →
      (x ∈ G.edgeSet) = (y ∈ G.edgeSet) := by
    rintro x _ rfl
    induction x using Sym2.inductionOn with
    | _ u v => exact propext (h u v).symm
  let P : CycleVar p → Prop := Quot.lift (fun e => e ∈ G.edgeSet) (fun {x y} => compat x y)
  let A := Finset.univ.filter P
  have ha (e : Sym2 V) : varOf p e ∈ A ↔ e ∈ G.edgeSet := by
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  have hc : clean p A := fun v hv => G.loopless.irrefl v ((ha _).mp hv)
  refine ⟨A, hc, edgeSet_inj.mp ?_⟩
  rw [decoded_edges p hc]
  exact Set.ext ha

end Variables

/- 同构保持所有条件，故可在满足条件的图上作群作用。 -/
section Transport
variable {G J : SimpleGraph V}

omit [Fintype V] in
private lemma dist_map_le (e : G ≃g J) (hc : G.Connected) (u v : V) :
    J.dist (e u) (e v) ≤ G.dist u v := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
  exact (dist_le (w.map e.toHom)).trans ((w.length_map e.toHom).trans hw).le

omit [Fintype V] in
private lemma dist_map_eq (e : G ≃g J) (hc : G.Connected) (u v : V) :
    J.dist (e u) (e v) = G.dist u v := by
  apply le_antisymm (dist_map_le e hc u v)
  simpa using dist_map_le e.symm (e.connected_iff.mp hc) (e u) (e v)

private lemma diam_map_le [Nonempty V] (e : G ≃g J) (hc : G.Connected) :
    G.diam ≤ J.diam := by
  obtain ⟨u,v,h⟩ := G.exists_dist_eq_diam
  rw [← h, ← dist_map_eq e hc]
  exact dist_le_diam (connected_iff_ediam_ne_top.mp (e.connected_iff.mp hc))

private lemma transport {d : Fin k → ℕ} {o : V} {b : Bool} {c : Option ℕ}
    (e : G ≃g J) (ho : b = true → e o = o) (h : valid d o b c G) : valid d o b c J := by
  let : Nonempty V := ⟨o⟩
  obtain ⟨hc, hd, ht, hb, r, hr, hp⟩ := h
  have hj := e.connected_iff.mp hc
  refine ⟨hj, (le_antisymm (diam_map_le e.symm hj) (diam_map_le e hc)).trans hd,
    fun h => e.isTree_iff.mp (ht h), ?_, e r, fun h => (congrArg e (hr h)).trans (ho h), ?_⟩
  · intro n hn v
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [← Set.ncard_congr' (e.mapNeighborSet w)]
    exact hb n hn w
  · intro i
    refine Eq.trans ?_ (hp i)
    symm
    apply Set.ncard_congr'
    apply Equiv.subtypeEquiv e.toEquiv
    intro v
    exact (congrArg (· = i.val + 1) (dist_map_eq e hc r v)).symm.to_iff

end Transport

private abbrev Good (d : Fin k → ℕ) (o : V) (b : Bool) (c : Option ℕ) :=
  {G // valid d o b c G}

section Action
variable {d : Fin k → ℕ} {o : V} {b : Bool} {c : Option ℕ}

omit [Fintype V] in
private lemma perm_iff (p : Equiv.Perm V) : p ∈ perms o b ↔ (b = true → p o = o) := by
  cases b
  · simp [perms]
  · simp only [perms, if_true, true_implies]
    exact MulAction.mem_stabilizer_iff

private def relabel (p : perms o b) (G : Good d o b c) : Good d o b c :=
  let J := G.val.comap p.val.symm
  let e : G.val ≃g J :=
    { toEquiv := p.val
      map_rel_iff' := by intro u v; simp [J] }
  ⟨J, transport e ((perm_iff _).mp p.property) G.property⟩

local instance action : MulAction (perms o b) (Good d o b c) where
  smul := relabel
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

private lemma act_iff (p : perms o b) (G J : Good d o b c) :
    p • G = J ↔ ∀ u v, J.val.Adj (p.val u) (p.val v) ↔ G.val.Adj u v := by
  constructor
  · rintro rfl u v
    change G.val.Adj (p.val.symm (p.val u)) (p.val.symm (p.val v)) ↔ _
    simp
  · intro h
    apply Subtype.ext
    change G.val.comap p.val.symm = J.val
    ext u v
    simpa using (h (p.val.symm u) (p.val.symm v)).symm

private lemma rel_eq (d : Fin k → ℕ) (o : V) (b : Bool) (c : Option ℕ) :
    isoRel d o b c = (MulAction.orbitRel (perms o b) (Good d o b c)).r := by
  funext G J
  apply propext
  have hs : MulAction.orbitRel (perms o b) (Good d o b c) G J ↔
      MulAction.orbitRel (perms o b) (Good d o b c) J G :=
    ⟨fun h => (MulAction.orbitRel _ _).symm h, fun h => (MulAction.orbitRel _ _).symm h⟩
  rw [hs, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨e, he⟩
    let p : perms o b := ⟨e.toEquiv, (perm_iff _).mpr he⟩
    exact ⟨p, (act_iff p G J).mpr fun _ _ => e.map_rel_iff⟩
  · rintro ⟨p,hp⟩
    exact ⟨{ toEquiv := p.val, map_rel_iff' := fun {u v} => (act_iff p G J).mp hp u v },
      (perm_iff _).mp p.property⟩

private lemma fixed_count (d : Fin k → ℕ) (c : Option ℕ) (p : perms o b) :
    rules p.val d o b c moment ∅ =
      (Nat.card (MulAction.fixedBy (Good d o b c) p) : ℤ) := by
  rw [rule_count]
  congr 1
  let f : {A // clean p.val A ∧ valid d o b c (decode p.val A)} →
      MulAction.fixedBy (Good d o b c) p := fun A =>
    ⟨⟨decode p.val A.val, A.property.2⟩, MulAction.mem_fixedBy.mpr
      ((act_iff p _ _).mpr (invariant_decode p.val A.val))⟩
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro A B h
    exact Subtype.ext (decode_inj p.val A.property.1 B.property.1
      (congrArg (fun X => X.val.val) h))
  · intro X
    obtain ⟨A, ha, he⟩ := decode_surj p.val X.val.val
      ((act_iff p X.val X.val).mp (MulAction.mem_fixedBy.mp X.property))
    have hv : valid d o b c (decode p.val A) := he.symm ▸ X.val.property
    exact ⟨⟨A, ha, hv⟩, Subtype.ext (Subtype.ext he)⟩

private lemma enumeration (d : Fin k → ℕ) (o : V) (b : Bool) (c : Option ℕ) :
    classCount d o b c = formula d o b c := by
  unfold classCount formula
  rw [rel_eq]
  change Nat.card (Quotient (MulAction.orbitRel (perms o b) (Good d o b c))) = _
  let X := Good d o b c
  let H := ↥(perms o b)
  let : Fintype (Quotient (MulAction.orbitRel H X)) := Fintype.ofFinite _
  have he : (∑ p : perms o b, rules p.val d o b c moment ∅) =
      ((∑ p : perms o b, Fintype.card (MulAction.fixedBy X p) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [fixed_count, Nat.card_eq_fintype_card]
  rw [he, Int.toNat_natCast, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.mul_div_cancel _ Fintype.card_pos]

end Action
end
end OMA.S_mo_136648_c2

open OMA.S_mo_136648_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_136648_c2.main := by
  intro k d c o
  exact ⟨enumeration d o true none, enumeration d o true (some c), enumeration d o false none⟩
