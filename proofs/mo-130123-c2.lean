import OMAStatements.S_mo_130123_c2

namespace OMA.S_mo_130123_c2

private theorem root_mem (b : Bool) : rootGen b ∈ thompsonF := by
  have forms (p : Point) : p = [] ∨ p = [false] ∨ (∃ t, p = false :: false :: t) ∨
      (∃ t, p = false :: true :: t) ∨ (∃ t, p = true :: t) := by
    rcases p with _ | ⟨a, _ | ⟨c, t⟩⟩ <;> (try cases a) <;> (try cases c) <;> simp
  have h : rootGen false ∈ thompsonF := by
    refine ⟨?_, {[], [false]}, ?_⟩
    · intro p q
      change before (turn false p) (turn false q) ↔ before p q
      rcases forms p with rfl | rfl | ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩ <;>
        rcases forms q with rfl | rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩ <;>
        simp [turn, before]
    · intro p hp t
      rcases forms p with rfl | rfl | ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩ <;> first | rfl | simp at hp
  cases b
  · exact h
  · exact thompsonF.inv_mem h

private theorem half_mem (b : Bool) (f : Perm) (hf : f ∈ thompsonF) :
    intoHalf b f ∈ thompsonF := by
  obtain ⟨ho, s, hs⟩ := hf
  refine ⟨?_, insert [] (s.image (List.cons b)), ?_⟩
  · intro p q
    change before (localize b f p) (localize b f q) ↔ before p q
    rcases p with _ | ⟨a,p⟩ <;> rcases q with _ | ⟨c,q⟩ <;>
      simp [localize, before]
    by_cases h : a = c
    · subst c
      by_cases ha : a = b <;> simp [ha, ho p q]
    · simp [h]
  · rintro (_ | ⟨a,p⟩) hp t
    · simp at hp
    · change localize b f ((a :: p) ++ t) = localize b f (a :: p) ++ t
      by_cases h : a = b
      · subst a
        have hn : p ∉ s := fun hm =>
          hp (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))
        simp [localize, hs p hn t]
      · simp [localize, h]

private theorem gen_mem (p : Point) (b : Bool) : gen p b ∈ thompsonF := by
  induction p with
  | nil => exact root_mem b
  | cons a p ih => exact half_mem a _ ih

private theorem depth_bound (p : Point) (b : Bool) (x : Point) :
    x.length ≤ (gen p b x).length + 1 := by
  induction p generalizing x with
  | nil =>
    change x.length ≤ (turn b x).length + 1
    rcases x with _ | ⟨a, _ | ⟨c,t⟩⟩ <;> cases b <;>
      (try cases a) <;> (try cases c) <;> simp [turn]
  | cons a p ih =>
    change x.length ≤ (localize a (gen p b) x).length + 1
    rcases x with _ | ⟨c,t⟩
    · simp
    · by_cases h : c = a
      · simpa [localize, h] using Nat.succ_le_succ (ih t)
      · simp [localize, h]

private theorem word_bound (w : Word) (x : Point) :
    x.length ≤ (value w x).length + w.length := by
  induction w generalizing x with
  | nil => simp [value]
  | cons a w ih =>
    obtain ⟨p,b⟩ := a
    have := depth_bound p b x
    specialize ih (gen p b x)
    simp only [value, Equiv.Perm.mul_apply, List.length_cons]
    omega

private theorem at_gen (p x : Point) (b : Bool) :
    gen p b (p ++ x) = p ++ turn b x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change localize a (gen p b) (a :: (p ++ x)) = a :: (p ++ turn b x)
    simp [localize, ih]

private theorem double_turn (p : Point) (a b : Bool) :
    gen p a (gen (if a = b then (p,a) else (p ++ [a],b)).1
      (if a = b then (p,a) else (p ++ [a],b)).2 (p ++ [a,b])) = p := by
  cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte]
  · simp [at_gen, turn]
  · rw [show p ++ [false,true] = (p ++ [false]) ++ [true] by simp, at_gen]
    simp [turn, at_gen]
  · rw [show p ++ [true,false] = (p ++ [true]) ++ [false] by simp, at_gen]
    simp [turn, at_gen]
  · simp [at_gen, turn]

private theorem normalize_aux (r : Point) :
    value (steps r) r.reverse = [] ∧ (steps r).length = r.length := by
  match r with
  | [] => exact ⟨rfl, rfl⟩
  | [a] => cases a <;> exact ⟨rfl, rfl⟩
  | b :: a :: r =>
    obtain ⟨h,hl⟩ := normalize_aux r
    have hv (v : Point × Bool) (w : Word) (x : Point) :
        value (v :: w) x = value w (gen v.1 v.2 x) := by cases v; rfl
    simp only [steps, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, hv, double_turn, h, List.length_cons, hl, and_self]

private theorem geodesic (x : Point) :
    normalizeAt x x = [] ∧ wordLength (normalizeAt x) = x.length := by
  obtain ⟨h, hl⟩ := normalize_aux x.reverse
  rw [List.reverse_reverse] at h
  rw [List.length_reverse] at hl
  refine ⟨h, le_antisymm (Nat.sInf_le ⟨steps x.reverse, rfl, hl⟩) ?_⟩
  let S := {n : ℕ | ∃ w : Word, value w = normalizeAt x ∧ w.length = n}
  have hn : S.Nonempty := ⟨_, steps x.reverse, rfl, hl⟩
  obtain ⟨w, hw, hw'⟩ := Nat.sInf_mem hn
  change x.length ≤ sInf S
  have hb := word_bound w x
  rw [hw, hw'] at hb
  change normalizeAt x x = [] at h
  simpa [h] using hb

private theorem energy_eq (xs : List Point) : energy xs = splayCost xs := by
  match xs with
  | [] => rw [energy, splayCost]
  | x :: xs => rw [energy, splayCost, (geodesic x).2, energy_eq (xs.map (normalizeAt x))]
termination_by xs.length

private theorem hereditary {f : Perm} {p : Point} (h : LinearOn f p) (t : Point) :
    LinearOn f (p ++ t) := by
  intro u
  rw [List.append_assoc, h (t ++ u), h t, List.append_assoc]

private theorem cut_exists (g : F) :
    ∃ Q : Finset Point, Q.card = mass g ∧
      ∀ p, p ∈ Q ↔ p = [] ∨ ¬ LinearOn g.val p := by
  classical
  obtain ⟨_, s, hs⟩ := g.property
  let Q := (insert [] s).filter (fun p => p = [] ∨ ¬ LinearOn g.val p)
  have spec (p : Point) : p ∈ Q ↔ p = [] ∨ ¬ LinearOn g.val p := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
    rcases h with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by_contra fun hn => h (hs p hn))
  refine ⟨Q, ?_, spec⟩
  have he : {p : Point | p = [] ∨ ¬ LinearOn g.val p} = ↑Q :=
    Set.ext fun p => (spec p).symm
  rw [mass, he, Set.ncard_coe_finset]

private theorem image_hull {T : Finset Point} (hT : Hull T) (f : Perm)
    (h : ∀ p ∉ T, LinearOn f p) : Hull (T.image f) := by
  intro p t hpt
  obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp hpt
  refine Finset.mem_image.mpr ⟨f.symm p, ?_, f.apply_symm_apply p⟩
  by_contra hn
  have he : f.symm p ++ t = q := by
    apply f.injective
    rw [h _ hn t, f.apply_symm_apply, eq]
  exact hn (hT _ t (he.symm ▸ hq))

/-- Pull the required positions of the suffix back across the first
factor. Adjoining the exceptional positions fills every missing prefix. -/
private theorem realize (gs : List F) :
    ∃ T : Finset Point, Hull T ∧ T.card ≤ (gs.map mass).sum ∧
      (∀ x ∈ orbit gs, x ∈ T) ∧
      ∀ U : Finset Point, Hull U → T ⊆ U → Offline U (orbit gs) (gs.map mass).sum := by
  induction gs with
  | nil =>
    exact ⟨∅, by simp [Hull], by simp, by simp [orbit], fun U hU _ => .done U hU⟩
  | cons g gs ih =>
    obtain ⟨S, hS, hc, hx, run⟩ := ih
    obtain ⟨Q, hcost, hQ⟩ := cut_exists g
    have hlin (p : Point) (hp : p ∉ Q) : LinearOn g.val p := by
      by_contra h
      exact hp ((hQ p).mpr (.inr h))
    have hroot : g.val.symm [] ∈ Q := by
      by_contra hn
      have he : g.val.symm [] ++ g.val [] = [] := by
        apply g.val.injective
        rw [hlin _ hn (g.val []), g.val.apply_symm_apply, List.nil_append]
      exact hn ((hQ _).mpr (.inl (List.append_eq_nil_iff.mp he).1))
    have hq : Hull Q := by
      intro p t hpt
      by_contra hn
      rcases (hQ _).mp hpt with he | h
      · exact hn ((hQ p).mpr (.inl (List.append_eq_nil_iff.mp he).1))
      · exact h (hereditary (hlin p hn) t)
    let T := Q ∪ S.image g.val.symm
    have inc : Q ⊆ T := Finset.subset_union_left
    have memT (p : Point) (hp : g.val p ∈ S) : p ∈ T :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hp, g.val.symm_apply_apply p⟩)
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · intro p t hpt
      by_cases hp : p ∈ Q
      · exact inc hp
      apply memT
      rcases Finset.mem_union.mp hpt with h | h
      · exact (hp (hq _ _ h)).elim
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
      apply hS _ t
      rw [← hlin _ hp t, ← he, g.val.apply_symm_apply]
      exact hz
    · simp only [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add hcost.le (Finset.card_image_le.trans hc))
    · intro x h
      rw [orbit, List.mem_cons] at h
      rcases h with rfl | h
      · exact inc hroot
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hx z hz))
    · intro U hU sub
      simp only [orbit, List.map_cons, List.sum_cons, ← hcost]
      refine Offline.step g.val hU hq (inc.trans sub) hroot g.property.1
        (fun p hp b => hlin p hp [b]) (image_hull hq _ hlin) (g.val.apply_symm_apply _) ?_
      have hu := image_hull hU g.val (fun p hp => hlin p (fun h => hp (sub (inc h))))
      have hsub : S ⊆ U.image g.val := by
        intro z hz
        exact Finset.mem_image.mpr ⟨g.val.symm z,
          sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)), g.val.apply_symm_apply z⟩
      simpa [List.map_map, Function.comp_def] using run _ hu hsub

private theorem finite_realization (gs : List F) :
    ∃ T : Finset Point, Hull T ∧ T.card ≤ (gs.map mass).sum ∧
      (∀ x ∈ orbit gs, x ∈ T) ∧ Offline T (orbit gs) (gs.map mass).sum := by
  obtain ⟨T,hT,hc,hx,run⟩ := realize gs
  exact ⟨T,hT,hc,hx,run T hT (Finset.Subset.refl _)⟩

/-- Untouched child edges force a prefix substitution on the full cone. -/
private theorem fringe {Q : Finset Point} {f : Perm} (hq : Hull Q)
    (he : ∀ p ∉ Q, ∀ b : Bool, f (p ++ [b]) = f p ++ [b]) :
    ∀ p ∉ Q, LinearOn f p := by
  intro p hp t
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    have hn : p ++ t ∉ Q := fun h => hp (hq _ _ h)
    rw [← List.append_assoc, he _ hn a, ih, List.append_assoc]

private theorem encode {T : Finset Point} {xs : List Point} {n : ℕ}
    (run : Offline T xs n) :
    ∃ gs : List F, orbit gs = xs ∧ (gs.map mass).sum ≤ n := by
  induction run with
  | done => exact ⟨[], rfl, le_rfl⟩
  | @step T Q x xs n f _ hq _ hx ho he _ hr _ ih =>
    obtain ⟨gs, heq, hc⟩ := ih
    have hlin := fringe hq he
    let g : F := ⟨f, ho, Q, hlin⟩
    obtain ⟨D, hD, hd⟩ := cut_exists g
    have hsub : D ⊆ Q := by
      intro p hp
      rcases (hd p).mp hp with rfl | h
      · exact hq [] x (by simpa using hx)
      · by_contra hn
        exact h (hlin p hn)
    refine ⟨g :: gs, ?_, ?_⟩
    · rw [orbit, heq]
      change f.symm [] :: (xs.map f).map f.symm = x :: xs
      have hroot : f.symm [] = x := by rw [← hr, f.symm_apply_apply]
      simp [hroot, List.map_map, Function.comp_def]
    · simp only [List.map_cons, List.sum_cons, ← hD]
      exact Nat.add_le_add (Finset.card_le_card hsub) hc

private theorem comparison : DynamicOptimality ↔ GroupInequality := by
  constructor
  · rintro ⟨C,K,h⟩
    refine ⟨C + K, fun gs => ?_⟩
    obtain ⟨T,hT,hc,hx,run⟩ := finite_realization gs
    rw [energy_eq, Nat.add_mul]
    exact (h T _ _ hT hx run).trans (Nat.add_le_add_left (Nat.mul_le_mul_left K hc) _)
  · rintro ⟨C,h⟩
    refine ⟨C,0,fun T xs n _ _ run => ?_⟩
    obtain ⟨gs,rfl,hc⟩ := encode run
    rw [← energy_eq, Nat.zero_mul, Nat.add_zero]
    exact (h gs).trans (Nat.mul_le_mul_left C hc)

end OMA.S_mo_130123_c2

open OMA.S_mo_130123_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_130123_c2.main :=
  ⟨gen_mem, geodesic, finite_realization, comparison⟩
