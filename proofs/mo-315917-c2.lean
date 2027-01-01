import OMAStatements.S_mo_315917_c2

namespace OMA.S_mo_315917_c2
variable {n : ℕ} {g h t : Graph n}

private theorem reflS (a : Graph n) : Same a a := .refl _
private theorem revS (e : Same g h) : Same h g := .symm _ _ e
private theorem joinS (e : Same g h) (d : Same h t) : Same g t := .trans _ _ _ e d
private theorem stepS (e : Move g h) : Same g h := .rel _ _ e

private theorem twice (v : Fin n) (a : Graph n) : lc v (lc v a) = a := by
  funext i j
  simp [lc]
  split <;> simp_all

private theorem transport (P : Graph n → Prop)
    (L : ∀ a v, P a → P (lc v a))
    (S : ∀ a i j, P a → P (relabel (Equiv.swap i j) a))
    (e : Same g h) : P g ↔ P h := by
  have perm (p : Equiv.Perm (Fin n)) : ∀ a, P a → P (relabel p a) := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact fun _ x => x
    | swap_mul f i j _ ih => exact fun a x => ih _ (S a i j x)
  induction e with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel a _ m =>
    cases m with
    | localComp v => exact ⟨L a v, fun x => by simpa [twice] using L _ v x⟩
    | iso p =>
      refine ⟨perm p a, fun x => ?_⟩
      have eq : relabel p.symm (relabel p a) = a := by funext i j; simp [relabel]
      exact eq ▸ perm p.symm _ x

private theorem closedOrbit {s : Finset (Graph n)} (hg : g ∈ s)
    (cl : ∀ a ∈ s, neighbors a ⊆ s) (e : Same g h) : h ∈ s := by
  refine (transport (· ∈ s) ?_ ?_ e).mp hg
  · exact fun a v ha => cl a ha (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
  · exact fun a i j ha => cl a ha (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,j))))

private theorem floodSpec (k : ℕ) (s f : Finset (Graph n))
    (size : 2^(n*n) < s.card + k) (start : g ∈ s) (sub : f ⊆ s)
    (sound : ∀ a ∈ s, Same g a)
    (done : ∀ a ∈ s, a ∉ f → neighbors a ⊆ s) :
    ∀ a, a ∈ flood k s f ↔ Same g a := by
  induction k generalizing s f with
  | zero =>
    have bound : s.card ≤ 2^(n*n) := by
      simpa [Graph, Fintype.card_fun, pow_mul] using Finset.card_le_univ s
    omega
  | succ k ih =>
    rw [flood]
    let d := f.biUnion neighbors \ s
    have cover (a) (ha : a ∈ s) : neighbors a ⊆ s ∪ d := by
      intro b hb
      by_cases m : a ∈ f
      · by_cases u : b ∈ s
        · exact Finset.mem_union_left _ u
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a,m,hb⟩,u⟩)
      exact Finset.mem_union_left _ (done a ha m hb)
    change ∀ a, a ∈ (if d = ∅ then s else flood k (s ∪ d) d) ↔ _
    by_cases hd : d = ∅
    · rw [if_pos hd]
      simp only [hd, Finset.union_empty] at cover
      exact fun a => ⟨sound a, closedOrbit start cover⟩
    rw [if_neg hd]
    apply ih _ _ _ (Finset.mem_union_left _ start) Finset.subset_union_right
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact sound a ha
      obtain ⟨b,hb,m⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp ha).1
      apply joinS (sound b (sub hb))
      rcases Finset.mem_union.mp m with m | m
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp m
        exact stepS (.localComp _ _)
      · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp m
        exact stepS (.iso _ _)
    · exact fun a ha hn => cover a ((Finset.mem_union.mp ha).resolve_right hn)
    · obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr hd
      have lt : s.card < (s ∪ d).card := Finset.card_lt_card
        ⟨Finset.subset_union_left, fun incl => (Finset.mem_sdiff.mp hb).2 (incl (Finset.mem_union_right _ hb))⟩
      omega

private theorem orbitSpec (a b : Graph n) : b ∈ orbit a ↔ Same a b := by
  apply floodSpec _ _ _ _ (Finset.mem_singleton_self a) (Finset.Subset.refl _)
  · simpa using reflS a
  · simp
  · simp

private theorem simpleLC (a : Graph n) (v : Fin n) (ha : Simple a) : Simple (lc v a) := by
  refine ⟨fun i => by simp [lc, ha.1], fun i j => ?_⟩
  unfold lc
  rw [ha.2 i j]
  split_ifs <;> first | rfl | grind

private theorem simplePerm (a : Graph n) (p : Equiv.Perm (Fin n)) (ha : Simple a) :
    Simple (relabel p a) := ⟨fun i => ha.1 (p i), fun i j => ha.2 (p i) (p j)⟩

private theorem connectedS (e : Same g h) (sg : Simple g) (cg : Connected g) : Connected h := by
  suffices Simple h ∧ Connected h from this.2
  refine (transport (fun a => Simple a ∧ Connected a) ?_ ?_ e).mp ⟨sg,cg⟩
  · rintro a v ⟨sa, pos, ca⟩
    refine ⟨simpleLC a v sa, pos, fun c hc => ca c ?_⟩
    intro i j hij
    by_cases m : a v i = true ∧ a v j = true
    · exact (hc v i (by simp [lc, m.1])).symm.trans (hc v j (by simp [lc, m.2]))
    exact hc i j (by simp [lc, m, hij])
  · rintro a x y ⟨sa, pos, ca⟩
    let p := Equiv.swap x y
    refine ⟨simplePerm a p sa, pos, ?_⟩
    intro c hc i j
    have t := ca (fun u => c (p.symm u)) (fun u v huv =>
      hc _ _ (by change a (p (p.symm u)) (p (p.symm v)) = true; simpa using huv)) (p i) (p j)
    simpa using t

private def dropV (a : Graph (n+1)) : Graph n := fun i j => a i.succ j.succ

private theorem liftS (a : Graph (n+1)) (e : Same (dropV a) h) :
    ∃ b : Graph (n+1), Same a b ∧ dropV b = h := by
  refine (transport (fun u => ∃ b : Graph (n+1), Same a b ∧ dropV b = u) ?_ ?_ e).mp
    ⟨a, reflS _, rfl⟩
  · rintro _ v ⟨b,hab,rfl⟩
    refine ⟨lc v.succ b, joinS hab (stepS (.localComp _ _)), ?_⟩
    funext i j
    simp [dropV, lc]
    exact congrArg (fun d => @ite Bool (¬i = j ∧ ¬i = v ∧ ¬j = v ∧ b v.succ i.succ = true ∧
      b v.succ j.succ = true) d (!(b i.succ j.succ)) (b i.succ j.succ)) (Subsingleton.elim _ _)
  · rintro _ x y ⟨b,hab,rfl⟩
    refine ⟨relabel (Equiv.swap x.succ y.succ) b, joinS hab (stepS (.iso _ _)), ?_⟩
    have sw (i : Fin n) : Equiv.swap x.succ y.succ i.succ = (Equiv.swap x y i).succ := by
      simp [Equiv.swap_apply_def, apply_ite Fin.succ]
    funext i j
    simp only [dropV, relabel, sw]

private theorem simpleExtend (sg : Simple g) (b : Fin n → Bool) : Simple (extend g b) := by
  constructor
  · intro i
    cases i using Fin.cases <;> simp [extend, sg.1]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [extend, sg.2]

private theorem reconstruct (a : Graph (n+1)) (sa : Simple a) :
    extend (dropV a) (fun i => a 0 i.succ) = a := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [extend, dropV, sa.1, sa.2]

private theorem bitsAll (b : Fin n → Bool) : b ∈ bits n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [bits]
    refine List.mem_flatMap.mpr ⟨Fin.tail b, ih _, ?_⟩
    have q := Fin.cons_self_tail b
    cases hb : b 0 <;> rw [hb] at q <;> simp [q]

private theorem bitsCount (m : ℕ) : (bits m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [bits, pow_succ, ← ih]
    generalize bits m = l
    induction l <;> simp_all [List.flatMap_cons]; omega

private theorem count (l : List (Graph n)) : (candidates l).length = l.length * 2^n := by
  unfold candidates
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, bitsCount, Nat.add_mul, Nat.add_comm]

private theorem sieveSpec (k : ℕ) (xs : List (Graph n)) (len : xs.length ≤ k) :
    sieve k xs ⊆ xs ∧
    (sieve k xs).Pairwise (fun a b => ¬ Same a b) ∧
    ∀ a ∈ xs, ∃ b ∈ sieve k xs, Same a b := by
  induction k generalizing xs with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hx, sieve]
  | succ k ih =>
    cases xs with
    | nil => simp [sieve]
    | cons a xs =>
      let ys := xs.filter fun b => decide (b ∉ orbit a)
      have le : ys.length ≤ xs.length := List.length_filter_le _ _
      rw [List.length_cons] at len
      obtain ⟨sub,pw,cov⟩ := ih ys (by omega)
      rw [sieve]
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_,pw⟩, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_filter.mp (sub hb)).1
      · intro b hb
        exact fun e => (of_decide_eq_true (List.mem_filter.mp (sub hb)).2) ((orbitSpec a b).mpr e)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨_, List.mem_cons_self, reflS _⟩
        by_cases e : Same a b
        · exact ⟨a, List.mem_cons_self, revS e⟩
        obtain ⟨c,hc,bc⟩ := cov b (List.mem_filter.mpr ⟨hb, decide_eq_true fun m => e ((orbitSpec a b).mp m)⟩)
        exact ⟨c, List.mem_cons_of_mem _ hc, bc⟩

private theorem repsSpec (m : ℕ) :
    (∀ a ∈ reps m, Simple a) ∧
    (reps m).Pairwise (fun a b => ¬ Same a b) ∧
    ∀ a : Graph m, Simple a → ∃ b ∈ reps m, Same a b := by
  induction m with
  | zero =>
    rw [reps]
    refine ⟨?_, by simp, ?_⟩
    · intro a _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · intro a _
      have eq : a = fun _ _ => false := funext fun i => Fin.elim0 i
      exact ⟨a, List.mem_singleton.mpr eq, reflS _⟩
  | succ m ih =>
    rw [reps]
    let xs := candidates (reps m)
    obtain ⟨sub,pw,cov⟩ := sieveSpec xs.length xs le_rfl
    refine ⟨?_, pw, ?_⟩
    · intro a ha
      obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp (sub ha)
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      exact simpleExtend (ih.1 b hb) v
    · intro a sa
      have sd : Simple (dropV a) := ⟨fun i => sa.1 i.succ, fun i j => sa.2 i.succ j.succ⟩
      obtain ⟨b,hb,e⟩ := ih.2.2 _ sd
      obtain ⟨c,ac,cd⟩ := liftS a e
      have sc := (transport Simple simpleLC (fun u i j => simplePerm u (Equiv.swap i j)) ac).mp sa
      have hc : c ∈ xs := by
        refine List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨_, bitsAll (fun i => c 0 i.succ), ?_⟩⟩
        rw [← cd, reconstruct c sc]
      obtain ⟨d,hd,ef⟩ := cov c hc
      exact ⟨d,hd,joinS ac ef⟩

private theorem uniqueRep (xs : List (Graph n)) (pw : xs.Pairwise (fun a b => ¬ Same a b))
    (hg : g ∈ xs) (hh : h ∈ xs) (e : Same g h) : g = h := by
  induction xs with
  | nil => simp at hg
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp hg with rfl | mg <;> rcases List.mem_cons.mp hh with rfl | mh
    · rfl
    · exact (head _ mh e).elim
    · exact (head _ mg (revS e)).elim
    · exact ih tail mg mh

end OMA.S_mo_315917_c2

open OMA.S_mo_315917_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_315917_c2.main := by
  intro n
  let instConnected (a : Graph n) : Decidable (Connected a) := by unfold Connected; infer_instance
  obtain ⟨valid,pw,cover⟩ := repsSpec n
  refine ⟨?_, pw.filter _, ?_, orbitSpec, count _⟩
  · intro a ha
    obtain ⟨m,c⟩ := List.mem_filter.mp ha
    exact ⟨valid a m, of_decide_eq_true c⟩
  · intro a sa ca
    obtain ⟨b,hb,e⟩ := cover a sa
    refine ⟨b, ⟨List.mem_filter.mpr ⟨hb, decide_eq_true (connectedS e sa ca)⟩, e⟩, ?_⟩
    rintro d ⟨hd,ad⟩
    exact uniqueRep _ pw (List.mem_filter.mp hd).1 hb (joinS (revS ad) e)
