import OMAStatements.S_mo_136648_c2

namespace OMA.S_mo_136648_c2
noncomputable section
open scoped Classical
open SimpleGraph

variable {E I V : Type} {k : ℕ}

section Calculus
variable [Fintype E]

/- mass 给出每个单项式在权重 W 下的和。Acts 表示乘以指定函数。 -/
private def mass : (Finset E → ℤ) →ₗ[ℤ] Finset E → ℤ :=
  Fintype.linearCombination ℤ fun a s => if s ⊆ a then 1 else 0

private def Acts (x : Op E) (F : Finset E → ℤ) : Prop :=
  ∀ W, x (mass W) = mass (F * W)

private def Models (x : Op E) (P : Finset E → Prop) : Prop :=
  Acts x (fun a => if P a then 1 else 0)

variable {x y : Op E} {P Q : Finset E → Prop}

private lemma mass_apply (W : Finset E → ℤ) (s) : mass W s = ∑ a, if s ⊆ a then W a else 0 := by
  simp [mass, Fintype.linearCombination_apply]

private lemma Models.change (h : Models x P) (e : ∀ a, P a ↔ Q a) : Models x Q :=
  (funext fun a => propext (e a)) ▸ h

private lemma mbit (e : E) : Models (bit e) (fun a => e ∈ a) := fun W => by
  ext s
  simp only [bit, mass_apply]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : e ∈ a <;> simp [h, Finset.insert_subset_iff]

private lemma mtest (p : Prop) : Models (test p : Op E) (fun _ => p) := fun W => by
  ext s
  by_cases h : p <;> simp [test, h, mass_apply]

private lemma Models.negate (h : Models x P) : Models (neg x) (fun a => ¬ P a) := fun W => by
  change mass W - x (mass W) = _
  rw [h, ← map_sub]
  congr 1
  ext a
  by_cases hp : P a <;> simp [hp]

private lemma Models.conj (h : Models x P) (g : Models y Q) :
    Models (both x y) (fun a => P a ∧ Q a) := fun W => by
  change x (y (mass W)) = _
  rw [g, h]
  congr 1
  ext a
  by_cases hp : P a <;> simp [hp]

private lemma Models.disj (h : Models x P) (g : Models y Q) :
    Models (either x y) (fun a => P a ∨ Q a) :=
  (h.negate.conj g.negate).negate.change fun _ => by tauto

variable {f : I → Op E} {R : I → Finset E → Prop}

private lemma actsFold {F : I → Finset E → ℤ} (h : ∀ i, Acts (f i) (F i)) (l : List I) :
    Acts (l.foldr (fun i => both (f i)) id) (l.map F).prod := by
  induction l with
  | nil => intro W; simp
  | cons i l ih => intro W; simp [both, ih W, h i _, mul_assoc]

private lemma mall [Fintype I] (h : ∀ i, Models (f i) (R i)) :
    Models (every f) (fun a => ∀ i, R i a) := by
  unfold Models
  convert actsFold h Finset.univ.toList using 2
  · rfl
  simp [Finset.prod_map_toList, Finset.prod_boole]

private lemma many [Fintype I] (h : ∀ i, Models (f i) (R i)) :
    Models (someOf f) (fun a => ∃ i, R i a) :=
  (mall fun i => (h i).negate).negate.change fun _ => by simp

private lemma actsSum {F : I → Finset E → ℤ} (s : Finset I)
    (h : ∀ i, Acts (f i) (F i)) : Acts (addOps s f) (∑ i ∈ s, F i) := fun W => by
  ext t
  simp [addOps, h _ W, Finset.sum_mul]

private lemma select_ok {L : Op E} {F : Finset E → ℕ} {m : ℕ}
    (h : Acts L (fun a => (F a : ℤ))) (bound : ∀ a, F a ≤ m) (n : ℕ) :
    Acts (selectCount L m n) (fun a => if F a = n then 1 else 0) := fun W => by
  ext s
  let js := (Finset.range (m+1)).erase n
  have hn : (∏ j ∈ js, ((n : ℤ) - j)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 <| mod_cast (Finset.ne_of_mem_erase hj).symm
  have hs (j : ℕ) : Acts (fun w s => L w s - j * w s) (fun a => (F a : ℤ) - j) := fun W => by
    change L (mass W) - (j : ℤ) • mass W = _
    rw [h, ← map_smul, ← map_sub]
    congr 1
    ext
    simp [sub_mul]
  have poly : (∏ j ∈ js, fun a => (F a : ℤ) - j) =
      (∏ j ∈ js, ((n : ℤ) - j)) • fun a => if F a = n then 1 else 0 := by
    ext a
    by_cases he : F a = n
    · simp [he]
    · simpa [he] using Finset.prod_eq_zero (f := fun j : ℕ => (F a : ℤ) - j)
        (show F a ∈ js by simp [js, he, bound]) (sub_self _)
  refine (congrArg (· / _) (congrFun (actsFold hs js.toList W) s)).trans ?_
  rw [Finset.prod_map_toList, poly, smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ hn

private lemma mnumber [Fintype I] (h : ∀ i, Models (f i) (R i)) (B : ℕ → Prop) :
    Models (number f B) (fun a => B {i | R i a}.ncard) := by
  have hb (a : Finset E) : {i | R i a}.ncard ≤ Fintype.card I :=
    Nat.card_eq_fintype_card (α := I) ▸ Set.ncard_le_card _
  have hs : Acts (addOps Finset.univ f) (fun a => ({i | R i a}.ncard : ℤ)) := by
    convert actsSum Finset.univ h
    simp [Set.ncard_eq_toFinset_card', Finset.sum_boole]
  unfold Models
  convert actsSum ((Finset.range (Fintype.card I + 1)).filter B) (select_ok hs hb) using 2
  · rfl
  simp [hb]

private lemma countModels (h : Models x P) : x moment ∅ = (Nat.card {a // P a} : ℤ) := by
  have hm : (moment : Finset E → ℤ) = mass 1 := by
    ext s
    have he : Finset.univ.filter (s ⊆ ·) = Finset.Icc s Finset.univ := by ext; simp
    simp [mass_apply, moment, Finset.sum_boole, he, Finset.card_Icc_finset]
  rw [hm, h]
  simp [mass_apply, Fintype.card_subtype]

end Calculus

/- 先用有界游走证明连通性，再使用自然数值的图距离。 -/
private def near (G : SimpleGraph V) (n : ℕ) (u v : V) : Prop :=
  ∃ w : G.Walk u v, w.length ≤ n

private lemma near_iff {G : SimpleGraph V} (hc : G.Connected) (n : ℕ) (u v : V) :
    near G n u v ↔ G.dist u v ≤ n :=
  ⟨fun ⟨w, hw⟩ => (dist_le w).trans hw, fun h =>
    let ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
    ⟨w, hw.le.trans h⟩⟩

variable [Fintype V]

private lemma span_iff [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    ((∀ u v, near G n u v) ∧ (n = 0 ∨ ∃ u v, ¬ near G (n-1) u v)) ↔
      G.Connected ∧ G.diam = n := by
  obtain ⟨u,v,huv⟩ := G.exists_dist_eq_diam
  constructor
  · rintro ⟨all, tight⟩
    have hc : G.Connected := ⟨fun u v => (all u v).nonempty⟩
    refine ⟨hc, le_antisymm (huv ▸ (near_iff hc _ _ _).1 (all u v)) ?_⟩
    rcases tight with h | ⟨x,y,h⟩
    · omega
    rw [near_iff hc] at h
    have : G.dist x y ≤ G.diam := dist_le_diam (connected_iff_ediam_ne_top.1 hc)
    omega
  · rintro ⟨hc, rfl⟩
    have hd (x y) : G.dist x y ≤ G.diam := dist_le_diam (connected_iff_ediam_ne_top.1 hc)
    refine ⟨fun x y => (near_iff hc _ _ _).2 (hd x y), (em _).imp_right fun h => ⟨u, v, ?_⟩⟩
    rw [near_iff hc, huv]
    omega

private lemma mwithin [Fintype E] {a : V → V → Op E} {D : Finset E → SimpleGraph V}
    (ha : ∀ u v, Models (a u v) (fun A => (D A).Adj u v)) (v : V) :
    ∀ n u, Models (within a n u v) (fun A => near (D A) n u v)
  | 0, _ => (mtest _).change fun _ => by simp [near]
  | n+1, u => ((mtest _).disj (many fun z => (ha u z).conj (mwithin ha v n z))).change
      fun _ => ⟨fun h => h.elim (fun h => h ▸ ⟨.nil, bot_le⟩)
          fun ⟨_, h, w, hw⟩ => ⟨.cons h w, Nat.succ_le_succ hw⟩,
        fun ⟨w, hw⟩ => match w with
        | .nil => .inl rfl
        | .cons h w => .inr ⟨_, h, w, Nat.le_of_succ_le_succ hw⟩⟩

section Variables

private def clean (p : Equiv.Perm V) (A : Finset (CycleVar p)) : Prop :=
  ∀ v, varOf p s(v, v) ∉ A

private def decode (p : Equiv.Perm V) (A : Finset (CycleVar p)) : SimpleGraph V :=
  fromEdgeSet {e | varOf p e ∈ A}

omit [Fintype V] in
private lemma decoded_edges (p : Equiv.Perm V) {A : Finset (CycleVar p)} (h : clean p A) :
    (decode p A).edgeSet = {e | varOf p e ∈ A} := by
  ext e
  induction e with
  | _ u v => exact (fromEdgeSet_adj _).trans (and_iff_left_of_imp fun hv (he : u = v) => h v (he ▸ hv))

end Variables

/- 同构保持所有条件，故可在满足条件的图上作群作用。 -/
section Transport
variable {G J : SimpleGraph V}

omit [Fintype V] in
private lemma dist_map_le (e : G ≃g J) (hc : G.Connected) (u v : V) :
    J.dist (e u) (e v) ≤ G.dist u v := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
  exact (dist_le (w.map e.toHom)).trans_eq (by simpa)

omit [Fintype V] in
private lemma dist_map_eq (e : G ≃g J) (hc : G.Connected) (u v : V) :
    J.dist (e u) (e v) = G.dist u v :=
  le_antisymm (dist_map_le e hc u v)
    (by simpa using dist_map_le e.symm (e.connected_iff.1 hc) (e u) (e v))

private lemma diam_map_le [Nonempty V] (e : G ≃g J) (hc : G.Connected) :
    G.diam ≤ J.diam := by
  obtain ⟨u,v,h⟩ := G.exists_dist_eq_diam
  rw [← h, ← dist_map_eq e hc]
  exact dist_le_diam (connected_iff_ediam_ne_top.1 (e.connected_iff.1 hc))

private lemma transport {d : Fin k → ℕ} {o : V} {b : Bool} {c : Option ℕ}
    (e : G ≃g J) (ho : b = true → e o = o) (h : valid d o b c G) : valid d o b c J := by
  have : Nonempty V := ⟨o⟩
  obtain ⟨hc, hd, ht, hb, r, hr, hp⟩ := h
  have hj := e.connected_iff.1 hc
  exact ⟨hj, (le_antisymm (diam_map_le e.symm hj) (diam_map_le e hc)).trans hd,
    fun h => e.isTree_iff.1 (ht h),
    fun n hn => e.surjective.forall.2 fun w =>
      (Set.ncard_congr' (e.mapNeighborSet w)).symm.trans_le (hb n hn w),
    e r, fun h => (congrArg e (hr h)).trans (ho h),
    fun i => (Set.ncard_congr' (e.toEquiv.subtypeEquiv fun v => by
      simp [dist_map_eq e hc])).symm.trans (hp i)⟩

end Transport

private abbrev Good (d : Fin k → ℕ) (o : V) (b : Bool) (c : Option ℕ) :=
  {G // valid d o b c G}

section Action
variable {d : Fin k → ℕ} {o : V} {b : Bool} {c : Option ℕ}

omit [Fintype V] in
private lemma perm_iff (p : Equiv.Perm V) : p ∈ perms o b ↔ (b = true → p o = o) := by
  cases b <;> simp [perms]

private def relabel (p : perms o b) (G : Good d o b c) : Good d o b c :=
  ⟨G.1.comap p.1.symm, transport (Iso.comap p.1.symm G.1).symm ((perm_iff _).1 p.2) G.2⟩

local instance action : MulAction (perms o b) (Good d o b c) where
  smul := relabel
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

private lemma act_iff (p : perms o b) (G J : Good d o b c) :
    p • G = J ↔ ∀ u v, J.1.Adj (p.1 u) (p.1 v) ↔ G.1.Adj u v := by
  refine ⟨?_, fun h => Subtype.ext ?_⟩
  · rintro rfl u v
    change G.1.Adj (p.1.symm (p.1 u)) (p.1.symm (p.1 v)) ↔ _
    simp
  · change G.1.comap p.1.symm = J.1
    ext u v
    simpa using (h (p.1.symm u) (p.1.symm v)).symm

private lemma fixed_count (d : Fin k → ℕ) (c : Option ℕ) (p : perms o b) :
    rules p.1 d o b c moment ∅ =
      (Nat.card (MulAction.fixedBy (Good d o b c) p) : ℤ) := by
  have : Nonempty V := ⟨o⟩
  let : Fintype (CycleVar p.1) := Fintype.ofFinite _
  have ha (u v : V) : Models (both (bit (varOf p.1 s(u,v))) (test (u ≠ v)))
      (fun A => (decode p.1 A).Adj u v) :=
    (mbit _).conj (mtest _)
  refine (countModels (P := fun A => clean p.1 A ∧ valid d o b c (decode p.1 A)) ?_).trans
    (congrArg _ (Nat.card_congr (Equiv.ofBijective
      (fun A => ⟨⟨decode p.1 A.1, A.2.2⟩, (act_iff p _ _).2 fun u v => ?_⟩) ⟨?_, fun X => ?_⟩)))
  · apply ((mall fun v => (mbit (varOf p.1 s(v,v))).negate).conj
      ((((mall fun u => mall fun v => mwithin ha v k u).conj
        ((mtest (k = 0)).disj (many fun u => many fun v => (mwithin ha v (k-1) u).negate))).change
          fun A => span_iff (decode p.1 A) k).conj
      (((mtest (b ≠ true)).disj
        (mnumber (fun e => mbit (varOf p.1 e)) (fun n => n + 1 = Nat.card V))).conj
      ((mall fun v => mnumber (ha v) (fun n => ∀ t, c = some t → n ≤ t)).conj
      (many fun r => (mtest (b = true → r = o)).conj (mall fun i : Fin k =>
        mnumber (fun v => (mwithin ha v (i.1+1) r).conj (mwithin ha v i.1 r).negate)
          (· = d i))))))).change
    intro A
    refine and_congr_right fun hclean => ?_
    rw [← decoded_edges p.1 hclean, ← Nat.card_coe_set_eq, and_assoc]
    refine and_congr_right fun hc => ?_
    simp only [profile, near_iff hc, Nat.not_le, Nat.lt_iff_add_one_le, ← le_antisymm_iff,
      isTree_iff_connected_and_card, hc, true_and]
    cases b <;> simp [forall_comm (α := V), neighborSet]
  · simp [decode, show varOf p.1 s(p.1 u, p.1 v) = varOf p.1 s(u,v) from .symm (Quot.sound rfl)]
  · intro A B h
    have e : decode p.1 A.1 = decode p.1 B.1 := congrArg (·.1.1) h
    rw [← edgeSet_inj, decoded_edges p.1 A.2.1, decoded_edges p.1 B.2.1] at e
    exact Subtype.ext <| Finset.ext <| Quot.ind <| Set.ext_iff.1 e
  · let A : Finset (CycleVar p.1) := Finset.univ.filter (Quot.lift (· ∈ X.1.1.edgeSet)
      fun _ _ h => (propext (Iso.map_mem_edgeSet_iff
        (⟨p.1, (act_iff p _ _).1 X.2 _ _⟩ : X.1.1 ≃g X.1.1))).symm.trans
        (congrArg (· ∈ X.1.1.edgeSet) h))
    have ha (e) : varOf p.1 e ∈ A ↔ e ∈ X.1.1.edgeSet := Finset.mem_filter_univ _
    have hc : clean p.1 A := fun _ hv => X.1.1.irrefl ((ha _).1 hv)
    have he : decode p.1 A = X.1.1 := edgeSet_inj.1 <| (decoded_edges p.1 hc).trans (Set.ext ha)
    exact ⟨⟨A, hc, he.symm ▸ X.1.2⟩, Subtype.ext (Subtype.ext he)⟩

private lemma enumeration {d : Fin k → ℕ} {o : V} {b : Bool} {c : Option ℕ} :
    classCount d o b c = formula d o b c := by
  unfold formula
  simp only [fixed_count, Nat.card_eq_fintype_card]
  rw [← Nat.cast_sum, Int.toNat_natCast, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
    Nat.mul_div_cancel _ Fintype.card_pos, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Quot.congrRight fun G J => ?_)
  rw [Setoid.comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨⟨e.toEquiv, (perm_iff _).2 he⟩, (act_iff _ _ _).2 fun _ _ => e.map_rel_iff⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨p.1, (act_iff _ _ _).1 hp _ _⟩, (perm_iff _).1 p.2⟩

end Action
end
end OMA.S_mo_136648_c2

open OMA.S_mo_136648_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_136648_c2.main := by
  intros
  exact ⟨enumeration, enumeration, enumeration⟩
