import OMAStatements.S_mo_378132_c2

namespace OMA.S_mo_378132_c2

private lemma boundedDisk (x : ℝ) : (disk x).Finite := by
  let r := ⌊Real.sqrt x⌋
  have bound (a : ℤ) (h : (a : ℝ)^2 ≤ x) : a ∈ Set.Icc (-r) r := by
    have ha : |(a : ℝ)| ≤ Real.sqrt x :=
      (Real.le_sqrt (abs_nonneg _) (le_trans (sq_nonneg _) h)).2 (by simpa)
    have hb : |a| ≤ r := Int.le_floor.mpr (by simpa using ha)
    exact abs_le.mp hb
  apply ((Set.finite_Icc (-r) r).prod (Set.finite_Icc (-r) r)).subset
  rintro ⟨a,b⟩ h
  change (a : ℝ)^2 + (b : ℝ)^2 ≤ x at h
  exact ⟨bound a (by nlinarith [sq_nonneg (b : ℝ)]),
    bound b (by nlinarith [sq_nonneg (a : ℝ)])⟩

private lemma finiteModes (x : ℝ) : (modes x).Finite :=
  (boundedDisk x).subset fun _ h => h.1

private lemma formula (x : ℝ) (hx : 0 ≤ x) :
    discrepancy x = third x + (Real.sqrt x - ⌊Real.sqrt x⌋ - 1 / 4) := by
  let A := Set.Ioc (0 : ℤ) ⌊Real.sqrt x⌋
  let axis : ℤ → ℤ × ℤ := fun a => (a,0)
  let Q : Set (ℤ × ℤ) := {p | p ∈ disk x ∧ 0 < p.1 ∧ 0 ≤ p.2}
  let H : Set (ℤ × ℤ) := {p | p ∈ disk x ∧ (0 < p.2 ∨ (p.2 = 0 ∧ 0 < p.1))}
  let rot : ℤ × ℤ → ℤ × ℤ := fun p => (-p.2,p.1)
  let opp : ℤ × ℤ → ℤ × ℤ := fun p => (-p.1,-p.2)
  have fQ : Q.Finite := (boundedDisk x).subset fun _ h => h.1
  have fH : H.Finite := (boundedDisk x).subset fun _ h => h.1
  have fa : A.Finite := Set.finite_Ioc _ _
  have qa : Q = modes x ∪ axis '' A := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨hd,ha,hb⟩
      change 0 ≤ b at hb
      rcases hb.eq_or_lt with h|h
      · subst b
        exact Or.inr ⟨a, ⟨ha, Int.le_floor.mpr
          ((Real.le_sqrt (by exact_mod_cast ha.le) hx).2 (by simpa [disk] using hd))⟩, rfl⟩
      · exact Or.inl ⟨hd,ha,h⟩
    · rintro (⟨hd,ha,hb⟩ | ⟨t,⟨ht,hu⟩,he⟩)
      · exact ⟨hd,ha,hb.le⟩
      · have hh := (Real.le_sqrt (show (0:ℝ) ≤ t by exact_mod_cast ht.le) hx).1
          (Int.le_floor.mp hu)
        rw [← he]
        exact ⟨by simpa [disk,axis] using hh, ht, le_rfl⟩
  have dq : Disjoint (modes x) (axis '' A) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨a,_,rfl⟩
    exact (lt_irrefl (0:ℤ)) h.2.2
  have cq : Q.ncard = (modes x).ncard + A.ncard := by
    rw [qa, Set.ncard_union_eq dq (finiteModes x) (fa.image axis),
      Set.ncard_image_of_injective A (show Function.Injective axis from
        fun _ _ h => congrArg Prod.fst h)]
  have hq : H = Q ∪ rot '' Q := by
    ext ⟨a,b⟩
    simp only [H,Q,rot,disk,Set.mem_ofPred_eq,Set.mem_union,Set.mem_image,
      Prod.exists,Prod.mk.injEq]
    constructor
    · rintro ⟨hd,h⟩
      by_cases ha : 0 < a
      · exact Or.inl ⟨hd,ha,by omega⟩
      · exact Or.inr ⟨b,-a,⟨by simpa [add_comm] using hd,by omega,by omega⟩,by simp⟩
    · rintro (⟨hd,ha,hb⟩ | ⟨u,v,⟨hd,hu,hv⟩,rfl,rfl⟩)
      · exact ⟨hd,by omega⟩
      · exact ⟨by simpa [add_comm] using hd, Or.inl hu⟩
  have dh : Disjoint Q (rot '' Q) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨⟨u,v⟩,hv,rfl⟩
    exact (not_lt_of_ge (neg_nonpos.mpr hv.2.2)) h.2.1
  have ch : H.ncard = Q.ncard + Q.ncard := by
    have inj : Function.Injective rot := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp [rot] at h
      exact Prod.ext h.2 h.1
    rw [hq, Set.ncard_union_eq dh fQ (fQ.image rot), Set.ncard_image_of_injective Q inj]
  have whole : disk x = insert (0,0) (H ∪ opp '' H) := by
    ext ⟨a,b⟩
    simp only [H,opp,disk,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_union,
      Set.mem_image,Prod.exists,Prod.mk.injEq]
    constructor
    · intro hd
      by_cases hz : a = 0 ∧ b = 0
      · exact Or.inl hz
      right
      by_cases hp : 0 < b ∨ b = 0 ∧ 0 < a
      · exact Or.inl ⟨hd,hp⟩
      · exact Or.inr ⟨-a,-b,⟨by simpa using hd,by omega⟩,by simp⟩
    · rintro (⟨rfl,rfl⟩ | ⟨hd,_⟩ | ⟨u,v,⟨hd,_⟩,rfl,rfl⟩)
      · simpa using hx
      · exact hd
      · simpa using hd
  have dd : Disjoint H (opp '' H) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨⟨u,v⟩,hv,rfl⟩
    simp only [H,opp,Set.mem_ofPred_eq] at h hv
    omega
  have hz : (0,0) ∉ H ∪ opp '' H := by
    simp [H,opp,Prod.exists]
  have inj : Function.Injective opp := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa [opp] using h
  have cd : (disk x).ncard = H.ncard + H.ncard + 1 := by
    rw [whole, Set.ncard_insert_of_notMem hz (fH.union (fH.image opp)),
      Set.ncard_union_eq dd fH (fH.image opp), Set.ncard_image_of_injective H inj]
  have ca : (A.ncard : ℝ) = ⌊Real.sqrt x⌋ := by
    have he : A = ↑(Finset.Ioc (0 : ℤ) ⌊Real.sqrt x⌋) := by ext; simp [A]
    rw [he, Set.ncard_coe_finset, Int.card_Ioc, sub_zero, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (Real.sqrt_nonneg _))]
  unfold discrepancy third count
  rw [cd,ch,cq]
  push_cast
  rw [ca]
  ring

private lemma fresh (n : ℕ) : ∃ a b : ℤ,
    a^2 + b^2 = 25^(n+1) ∧ a % 5 = 3 ∧ b % 5 = 4 := by
  induction n with
  | zero => exact ⟨3,4,by norm_num⟩
  | succ n ih =>
    obtain ⟨a,b,h,ha,hb⟩ := ih
    refine ⟨3*a-4*b,4*a+3*b,?_,by omega,by omega⟩
    rw [pow_succ _ (n+1), ← h]
    ring

private lemma shell (n : ℕ) : ∃ S : Set (ℤ × ℤ), S.Finite ∧ S.ncard = n ∧
    ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1^2 + p.2^2 = (25:ℤ)^n := by
  induction n with
  | zero => exact ⟨∅,Set.finite_empty,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,fs,cs,hs⟩ := ih
    obtain ⟨a,b,h,ha,hb⟩ := fresh n
    let f : ℤ × ℤ → ℤ × ℤ := fun p => (5*p.1,5*p.2)
    have inj : Function.Injective f := by
      rintro ⟨u,v⟩ ⟨s,t⟩ he
      simp only [f,Prod.mk.injEq] at he ⊢
      omega
    have hn : (|a|,|b|) ∉ f '' S := by
      rintro ⟨⟨u,v⟩,_,he⟩
      simp only [f,Prod.mk.injEq] at he
      rcases le_total 0 a with hh|hh
      · rw [abs_of_nonneg hh] at he
        omega
      · rw [abs_of_nonpos hh] at he
        omega
    refine ⟨insert (|a|,|b|) (f '' S), (fs.image f).insert _, ?_, ?_⟩
    · rw [Set.ncard_insert_of_notMem hn (fs.image f), Set.ncard_image_of_injective S inj,cs]
    · rintro p (rfl | ⟨⟨u,v⟩,hp,rfl⟩)
      · exact ⟨abs_pos.mpr (by omega),abs_pos.mpr (by omega),by simpa using h⟩
      · obtain ⟨hu,hv,he⟩ := hs (u,v) hp
        change u^2 + v^2 = (25:ℤ)^n at he
        change 0 < 5*u ∧ 0 < 5*v ∧ (5*u)^2 + (5*v)^2 = (25:ℤ)^(n+1)
        refine ⟨by omega,by omega,?_⟩
        rw [pow_succ (25:ℤ) n, ← he]
        ring

private lemma jump (n : ℕ) (y : ℝ) (hy : y < 25^n) :
    count y + n ≤ count (25^n) := by
  obtain ⟨S,fs,cs,hs⟩ := shell n
  have level (p : ℤ × ℤ) (hp : p ∈ S) :
      (p.1 : ℝ)^2 + (p.2 : ℝ)^2 = 25^n := by exact_mod_cast (hs p hp).2.2
  have hd : Disjoint (modes y) S := by
    rw [Set.disjoint_left]
    intro p h hp
    exact hy.not_ge ((level p hp) ▸ (show (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ y from h.1))
  have sub : modes y ∪ S ⊆ modes (25^n) := by
    rintro p (h|h)
    · exact ⟨le_trans (show (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ y from h.1) hy.le,h.2⟩
    · exact ⟨(level p h).le,(hs p h).1,(hs p h).2.1⟩
  have h := Set.ncard_le_ncard sub (finiteModes _)
  rw [Set.ncard_union_eq hd (finiteModes y) fs,cs] at h
  unfold count
  exact_mod_cast h

private lemma lower (n : ℕ) : (n : ℝ) - 1 ≤
    |discrepancy (25^n)| + |discrepancy (25^n - 1)| := by
  have h := jump n (25^n - 1) (by linarith)
  have hs := Real.sqrt_le_sqrt (show (25:ℝ)^n - 1 ≤ 25^n by linarith)
  apply le_trans _ (add_le_add (le_abs_self _) (neg_le_abs _))
  unfold discrepancy
  linarith [Real.pi_lt_four]

private lemma oscillation (F : ℝ → ℝ) (hf : Continuous F) (B X : ℝ) :
    ∃ x ≥ X, B < |discrepancy x - F x| := by
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (max X (2*B+1))
  obtain ⟨hx,hb⟩ := max_lt_iff.mp hn
  let t : ℝ := 25^n
  have ht : X + 1 ≤ t := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 24 by norm_num) n
    norm_num at h
    unfold t
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let g := fun x : ℝ => Real.pi / 4 * x - Real.sqrt x + F x
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := t)) 1 one_pos
  let y := t - min 1 (δ/2)
  have hy : y < t := sub_lt_self _ (lt_min one_pos (by linarith))
  have hxy : X ≤ y := by unfold y; linarith [min_le_left (1:ℝ) (δ/2)]
  have hdist : dist y t < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hy)]
    unfold y
    linarith [min_le_right (1:ℝ) (δ/2)]
  have hdiff := hd hdist
  rw [Real.dist_eq,abs_lt] at hdiff
  have h1 := (abs_le.mp (bad t (by linarith))).2
  have h2 := (abs_le.mp (bad y hxy)).1
  have hj : count y + n ≤ count t := jump n y hy
  unfold discrepancy at h1 h2
  unfold g at hdiff
  linarith

end OMA.S_mo_378132_c2

open OMA.S_mo_378132_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_378132_c2.main :=
  ⟨formula,lower,oscillation⟩
