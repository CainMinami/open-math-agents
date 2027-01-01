import OMAStatements.S_mo_255860_c2

open OMA.S_mo_255860_c2
noncomputable section

private theorem table {I B : Type} [Finite B] [Inhabited B]
    (s : Finset I) (law : I → PMF B) :
    ∃ (E : Type) (_ : Finite E) (q : PMF E) (pick : I → E → B),
      ∀ i ∈ s, q.map (pick i) = law i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, PMF.pure (), fun _ _ => default, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨E, hE, q, pick, hp⟩ := ih
    refine ⟨B × E, inferInstance, (law i).bind (fun b => q.map (Prod.mk b)),
      fun j e => if j = i then e.1 else pick j e.2, ?_⟩
    intro j hj
    rw [PMF.map_bind]
    by_cases h : j = i
    · subst j
      simp only [PMF.map_comp, Function.comp_def, if_true]
      simp only [show ∀ b : B, q.map (fun _ => b) = PMF.pure b from PMF.map_const q,
        PMF.bind_pure]
    · simp only [PMF.map_comp, Function.comp_def, if_neg h, PMF.bind_const]
      exact hp j ((Finset.mem_insert.mp hj).resolve_left h)

private def condLaw {A I : Type} (p : PMF A) (key : A → I) (i : I) : PMF A := by
  classical
  exact if h : ∃ a ∈ {a | key a = i}, a ∈ p.support then
    p.filter {a | key a = i} h else p

private theorem outside {A I : Type} (p : PMF A) (key : A → I) (a b : A)
    (hne : key b ≠ key a) : p a * condLaw p key (key a) b = 0 := by
  by_cases ha : p a = 0
  · simp [ha]
  have h : ∃ x ∈ {x | key x = key a}, x ∈ p.support := ⟨a, rfl, ha⟩
  rw [condLaw, dif_pos h, PMF.filter_apply_eq_zero_of_notMem h hne, mul_zero]

private theorem balance {A I : Type} (p : PMF A) (key : A → I) (a b : A) :
    p a * condLaw p key (key a) b = p b * condLaw p key (key b) a := by
  by_cases e : key b = key a
  · rw [e]
    unfold condLaw
    split
    · rw [PMF.filter_apply, PMF.filter_apply, Set.indicator_of_mem (show b ∈ {x | key x = key a} from e),
        Set.indicator_of_mem (show a ∈ {x | key x = key a} from rfl)]
      ac_rfl
    · exact mul_comm _ _
  · rw [outside p key a b e, outside p key b a (Ne.symm e)]

private theorem resample {A I C : Type} (p : PMF A) (key : A → I) (f : A → A → C)
    (hf : ∀ a b, key b = key a → f a b = f b b) :
    (p.bind fun a => (condLaw p key (key a)).map (f a)) = p.map (fun b => f b b) := by
  have inv : (p.bind fun a => condLaw p key (key a)) = p := by
    ext b
    rw [PMF.bind_apply]
    simp_rw [balance p key _ b]
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  calc
    _ = (p.bind fun a => condLaw p key (key a)).map (fun b => f b b) := by
      rw [PMF.map_bind]
      ext c
      rw [PMF.bind_apply, PMF.bind_apply]
      apply tsum_congr
      intro a
      rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      by_cases h : key b = key a
      · rw [hf a b h]
      · simp only [mul_ite, outside p key a b h, mul_zero, ite_self]
    _ = _ := by rw [inv]

variable {n : ℕ}

private theorem nextHist (G : SimpleGraph (V n)) (t : Fin n) :
    history G (t.val+1) = Function.update (history G t.val) t.succ
      (step t (history G t.val t.castSucc) (expose G t.succ)) := by
  rw [history, dif_pos t.isLt]

private theorem bits_step (G : SimpleGraph (V n)) (t : Fin n) (x : Row n) :
    lower t.succ (step t x (expose G t.succ)) = expose G t.succ := by
  classical
  funext j
  by_cases h : j < t.succ
  · by_cases a : G.Adj t.succ j <;> simp [lower, step, h.ne, h, expose, a]
  · simp [lower, h, expose]

private def keyAt (t : Fin n) (G : SimpleGraph (V n)) :=
  register t.castSucc (history G t.val t.castSucc)

private theorem remember (G H : SimpleGraph (V n)) (k : ℕ) (hk : k ≤ n)
    (he : register (⟨k, by omega⟩ : V n) (history G k ⟨k, by omega⟩) =
      register (⟨k, by omega⟩ : V n) (history H k ⟨k, by omega⟩)) :
    history G k = history H k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let t : Fin n := ⟨k,hk⟩
    change register t.succ (history G (t.val+1) t.succ) =
      register t.succ (history H (t.val+1) t.succ) at he
    rw [nextHist, nextHist, Function.update_self, Function.update_self] at he
    unfold register at he
    obtain ⟨hd,hb⟩ := Nat.pair_eq_pair.mp he
    have eb := (Fintype.equivFin (Bits n)).injective (Fin.ext hb)
    rw [bits_step, bits_step] at eb
    simp only [step, if_true, Nat.floor_natCast] at hd
    have prev := ih (by omega) hd
    change history G (t.val+1) = history H (t.val+1)
    rw [nextHist, nextHist, eb]
    change history G t.val = history H t.val at prev
    rw [prev]

private theorem stable (G : SimpleGraph (V n)) (i : V n) (k : ℕ)
    (hi : i.val ≤ k) (hk : k ≤ n) : history G k i = history G i.val i := by
  induction k with
  | zero => rw [show i.val = 0 by omega]
  | succ k ih =>
    by_cases he : i.val = k+1
    · rw [he]
    let t : Fin n := ⟨k,hk⟩
    have hne : i ≠ t.succ := fun e => he (congrArg Fin.val e)
    change history G (t.val+1) i = _
    rw [nextHist, Function.update_of_ne hne]
    exact ih (by omega) (by omega)

private theorem entry (G : SimpleGraph (V n)) (i j : V n) (hne : i ≠ j) :
    history G n i j = if j < i then 2 * adjacency G i j else 0 := by
  classical
  rw [stable G i n (by omega) le_rfl]
  induction i using Fin.cases with
  | zero =>
    simp [history, initial, Ne.symm hne]
  | succ t =>
    change history G (t.val+1) t.succ j = _
    rw [nextHist, Function.update_self]
    by_cases h : j < t.succ <;> by_cases a : G.Adj t.succ j <;>
      simp [step, Ne.symm hne, h, expose, a, adjacency]

private theorem readout (G : SimpleGraph (V n)) (i j : V n) (hne : i ≠ j) :
    (history G n i j + history G n j i) / 2 = adjacency G i j := by
  have sym : adjacency G j i = adjacency G i j := by
    classical
    unfold adjacency
    by_cases h : G.Adj j i
    · exact (if_pos h).trans (if_pos h.symm).symm
    · have hh : ¬ G.Adj i j := fun a => h a.symm
      exact (if_neg h).trans (if_neg hh).symm
  rw [entry G i j hne, entry G j i hne.symm, sym]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt.mpr h.le), if_pos h]
    ring
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_255860_c2.main := by
  classical
  intro n p
  let keys := Finset.univ.image (fun u : Fin n × SimpleGraph (V n) =>
    (u.1, keyAt u.1 u.2))
  let law := fun u : Fin n × ℕ =>
    (condLaw p (keyAt u.1) u.2).map (fun G => expose G u.1.succ)
  obtain ⟨E,hE,q,pick,hpick⟩ := table keys law
  let draw := fun (t : Fin n) (x : Row n) => pick (t, register t.castSucc x)
  refine ⟨E,hE,q,draw,?_,readout⟩
  intro k hk
  induction k with
  | zero =>
    rw [run]
    exact (PMF.map_const p (fun _ => initial n : Path n)).symm
  | succ k ih =>
    let t : Fin n := ⟨k,hk⟩
    let extend := fun (G : SimpleGraph (V n)) (b : Bits n) =>
      Function.update (history G t.val) t.succ
        (step t (history G t.val t.castSucc) b)
    let f := fun (G H : SimpleGraph (V n)) => extend G (expose H t.succ)
    have hf : ∀ G H, keyAt t H = keyAt t G → f G H = f H H := by
      intro G H e
      have he := remember H G t.val t.isLt.le e
      unfold f extend
      rw [he]
    rw [run, dif_pos (show k < n from hk), ih (by omega), PMF.bind_map]
    calc
      _ = p.bind (fun G => (condLaw p (keyAt t) (keyAt t G)).map (f G)) := by
        apply congrArg (PMF.bind p)
        funext G
        change q.map (extend G ∘ pick (t, keyAt t G)) = _
        have hm : (t, keyAt t G) ∈ keys :=
          Finset.mem_image.mpr ⟨(t,G), Finset.mem_univ _, rfl⟩
        rw [← PMF.map_comp, hpick _ hm]
        unfold law
        rw [PMF.map_comp]
        rfl
      _ = _ := by
        rw [resample p (keyAt t) f hf]
        apply congrArg (fun g => p.map g)
        funext G
        exact (nextHist G t).symm

end
