import OMAStatements.S_oeis_a144686_c2

open OMA.S_oeis_a144686_c2

namespace OMA.A144686

private def leftRank {n : ℕ} (p : Vote n) : Vote (n+1) where
  toFun := Fin.cases (Fin.last n) (fun i => (p i).castSucc)
  invFun := Fin.lastCases 0 (fun i => (p.symm i).succ)
  left_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private def rightRank {n : ℕ} (p : Vote n) : Vote (n+1) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (p.symm i).castSucc)
  left_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private def L {n : ℕ} (p : Vote n) := (leftRank p.symm).symm
private def R {n : ℕ} (p : Vote n) := (rightRank p.symm).symm

private theorem L0 {n : ℕ} (p : Vote n) : (L p)⁻¹ 0 = Fin.last n := by
  change leftRank p.symm 0 = _
  simp [leftRank]
private theorem Ls {n : ℕ} (p : Vote n) (i : Fin n) :
    (L p)⁻¹ i.succ = (p⁻¹ i).castSucc := by
  change leftRank p.symm i.succ = _
  simp [leftRank]
private theorem Rl {n : ℕ} (p : Vote n) : (R p)⁻¹ (Fin.last n) = Fin.last n := by
  change rightRank p.symm (Fin.last n) = _
  simp [rightRank]
private theorem Rs {n : ℕ} (p : Vote n) (i : Fin n) :
    (R p)⁻¹ i.castSucc = (p⁻¹ i).castSucc := by
  change rightRank p.symm i.castSucc = _
  simp [rightRank]

private noncomputable def domain : (n : ℕ) → Finset (Vote n)
  | 0 => {1}
  | n+1 => (domain n).image L ∪ (domain n).image R

private theorem center {n} {p : Vote n} (hp : p ∈ domain n) :
    ∀ a b c : Fin n, a < b → b < c → p⁻¹ b < p⁻¹ a ∨ p⁻¹ b < p⁻¹ c := by
  induction n with
  | zero => intro a; exact Fin.elim0 a
  | succ n ih =>
    simp only [domain, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · intro a b c hab hbc
      revert hab hbc
      refine Fin.cases ?_ (fun i => ?_) a
      · intro hab _
        revert hab
        refine Fin.cases ?_ (fun j => ?_) b
        · simp
        · intro _
          left
          rw [Ls, L0]
          exact Fin.castSucc_lt_last _
      · revert c
        refine Fin.cases ?_ (fun j c => ?_) b
        · intro c h; exact (Fin.not_lt_zero _ h).elim
        · refine Fin.cases ?_ (fun k => ?_) c
          · intro _ h; exact (Fin.not_lt_zero _ h).elim
          · intro h₁ h₂
            simpa only [Ls, Fin.castSucc_lt_castSucc_iff] using
              ih hq i j k (Fin.succ_lt_succ_iff.mp h₁) (Fin.succ_lt_succ_iff.mp h₂)
    · intro a b c hab hbc
      revert hab hbc
      refine Fin.lastCases ?_ (fun k => ?_) c
      · intro _ hbc
        revert hbc
        refine Fin.lastCases ?_ (fun j => ?_) b
        · simp
        · intro _
          right
          rw [Rs, Rl]
          exact Fin.castSucc_lt_last _
      · refine Fin.lastCases ?_ (fun j => ?_) b
        · intro _ h; exact (not_lt_of_ge (Fin.le_last _) h).elim
        · refine Fin.lastCases ?_ (fun i => ?_) a
          · intro h; exact (not_lt_of_ge (Fin.le_last _) h).elim
          · intro h₁ h₂
            simpa only [Rs, Fin.castSucc_lt_castSucc_iff] using
              ih hq i j k (Fin.castSucc_lt_castSucc_iff.mp h₁)
                (Fin.castSucc_lt_castSucc_iff.mp h₂)

private theorem lmem {n} {p : Vote n} (hp : p ∈ domain n) :
    L p ∈ domain (n+1) := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
private theorem rmem {n} {p : Vote n} (hp : p ∈ domain n) :
    R p ∈ domain (n+1) := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)

private theorem acyclic (n : ℕ) : IsAcyclicDomain (domain n) := by
  rintro a b c hab hbc hac ⟨p,hp,q,hq,r,hr,⟨pab,pbc⟩,⟨qbc,qca⟩,⟨rca,rab⟩⟩
  have ban {s : Vote n} (hs : s ∈ domain n) (x y z : Fin n)
      (hx : s⁻¹ x < s⁻¹ y) (hz : s⁻¹ z < s⁻¹ y) : ¬ (x < y ∧ y < z) :=
    fun h => (center hs x y z h.1 h.2).elim (not_lt_of_ge hx.le) (not_lt_of_ge hz.le)
  have h₁ := ban hp a c b (pab.trans pbc) pbc
  have h₂ := ban hp b c a pbc (pab.trans pbc)
  have h₃ := ban hq b a c (qbc.trans qca) qca
  have h₄ := ban hq c a b qca (qbc.trans qca)
  have h₅ := ban hr c b a (rca.trans rab) rab
  have h₆ := ban hr a b c rab (rca.trans rab)
  rcases lt_or_gt_of_ne hab with h | h <;>
    rcases lt_or_gt_of_ne hbc with h' | h' <;>
    rcases lt_or_gt_of_ne hac with h'' | h'' <;> omega

private theorem eq_rank {n} {p q : Vote n} (h : ∀ i, p⁻¹ i = q⁻¹ i) : p = q :=
  inv_injective (Equiv.ext h)

private theorem card_domain (n : ℕ) : (domain n).card = 2 ^ (n - 1) := by
  cases n with
  | zero => simp [domain]
  | succ n =>
    induction n with
    | zero =>
      have h : L (1 : Vote 0) = R 1 := Equiv.ext fun _ => Fin.ext (by omega)
      simp [domain, h]
    | succ n ih =>
      have li : Function.Injective (@L (n+1)) := by
        intro p q h
        apply eq_rank
        intro i
        simpa only [Ls, Fin.castSucc_inj] using congrArg (fun t : Vote (n+2) => t⁻¹ i.succ) h
      have ri : Function.Injective (@R (n+1)) := by
        intro p q h
        apply eq_rank
        intro i
        simpa only [Rs, Fin.castSucc_inj] using congrArg (fun t : Vote (n+2) => t⁻¹ i.castSucc) h
      have disj : Disjoint ((domain (n+1)).image L) ((domain (n+1)).image R) := by
        refine Finset.disjoint_left.2 ?_
        simp only [Finset.mem_image]
        rintro _ ⟨p,_,rfl⟩ ⟨q,_,hq⟩
        have e := congrArg (fun t : Vote (n+2) => t⁻¹ (0 : Fin (n+1)).castSucc) hq
        rw [Rs] at e
        change _ = (L p)⁻¹ 0 at e
        exact (Fin.castSucc_lt_last (q⁻¹ 0)).ne (e.trans (L0 p))
      rw [domain, Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ li,
        Finset.card_image_of_injective _ ri, ih]
      simp [pow_succ, Nat.mul_two]

private theorem extremes (n : ℕ) : (1 : Vote n) ∈ domain n ∧ Fin.revPerm ∈ domain n := by
  induction n with
  | zero => simp [domain, Subsingleton.elim (Fin.revPerm : Vote 0) 1]
  | succ n ih =>
    have er : R (1 : Vote n) = 1 := by
      apply eq_rank
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Rl, Rs]
    have el : L (Fin.revPerm : Vote n) = Fin.revPerm := by
      apply eq_rank
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [L0]
        change Fin.last n = Fin.rev (0 : Fin (n+1))
        simp
      · rw [Ls]
        change (Fin.rev j).castSucc = Fin.rev j.succ
        rw [Fin.rev_succ]
    exact ⟨er ▸ rmem ih.1, el ▸ lmem ih.2⟩

private noncomputable def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ.product Finset.univ).filter fun p => p.1 < p.2

private theorem diameter (n : ℕ) : domainDiam (domain n) = n * (n-1) / 2 := by
  have hc : (pairs n).card = n * (n-1) / 2 := by
    have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
    rw [Finset.card_univ, Fintype.card_fin, Nat.choose_two_right] at h
    exact h
  have upper (p q : Vote n) : ktDist p q ≤ (pairs n).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have full : ktDist (1 : Vote n) Fin.revPerm = (pairs n).card := by
    unfold ktDist pairs
    apply congrArg Finset.card
    ext ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_univ, true_and]
    change (a < b ∧ (a < b) ≠ (Fin.rev a < Fin.rev b)) ↔ a < b
    exact ⟨And.left, fun h => ⟨h, fun e => (not_lt_of_ge h.le) (Fin.rev_lt_rev.mp (e ▸ h))⟩⟩
  rw [← hc]
  refine le_antisymm (Finset.sup_le_iff.mpr fun x _ => upper x.1 x.2) ?_
  rw [← full]
  exact Finset.le_sup (f := fun x : Vote n × Vote n => ktDist x.1 x.2)
    (b := (1, Fin.revPerm)) (Finset.mem_product.mpr (extremes n))

private noncomputable def differences {n} (p q : Vote n) : Finset (Fin n × Fin n) :=
  (Finset.univ.product Finset.univ).filter fun x =>
    x.1 < x.2 ∧ (p⁻¹ x.1 < p⁻¹ x.2) ≠ (q⁻¹ x.1 < q⁻¹ x.2)

private theorem diff_mem {n} (p q : Vote n) (x y : Fin n) :
    (x,y) ∈ differences p q ↔ x < y ∧ (p⁻¹ x < p⁻¹ y) ≠ (q⁻¹ x < q⁻¹ y) := by
  simp [differences]

private theorem lift_dist {n} (F : Vote n → Vote (n+1)) (f : Fin n ↪ Fin (n+1))
    (e : Fin (n+1)) (cover : ∀ x, x = e ∨ ∃ i, f i = x)
    (hne : ∀ i, f i ≠ e) (hlt : ∀ i j, f i < f j ↔ i < j)
    (atEnd : ∀ p, (F p)⁻¹ e = Fin.last n)
    (atIn : ∀ p i, (F p)⁻¹ (f i) = (p⁻¹ i).castSucc) (p q : Vote n) :
    ktDist (F p) (F q) = ktDist p q := by
  change (differences (F p) (F q)).card = (differences p q).card
  rw [← Finset.card_map (f.prodMap f) (s := differences p q)]
  apply congrArg Finset.card
  ext ⟨x,y⟩
  rw [diff_mem, Finset.mem_map]
  have hm (i j : Fin n) :
      (∃ z ∈ differences p q, (f.prodMap f) z = (f i,f j)) ↔ (i,j) ∈ differences p q :=
    ⟨fun ⟨z,hz,he⟩ => by
      have e : z = (i,j) := (f.prodMap f).injective
        (show (f.prodMap f) z = (f.prodMap f) (i,j) from he)
      exact e ▸ hz, fun h => ⟨(i,j),h,rfl⟩⟩
  rcases cover x with rfl | ⟨i,rfl⟩ <;> rcases cover y with rfl | ⟨j,rfl⟩
  · simp [atEnd, Prod.ext_iff, hne]
  · simp [atEnd, atIn, Prod.ext_iff, hne, not_lt_of_ge (Fin.le_last _)]
  · simp [atEnd, atIn, Prod.ext_iff, hne, Fin.castSucc_lt_last]
  · rw [hm, diff_mem, hlt, atIn, atIn, atIn, atIn]
    simp only [Fin.castSucc_lt_castSucc_iff]

private theorem distL {n} (p q : Vote n) : ktDist (L p) (L q) = ktDist p q :=
  lift_dist L ⟨Fin.succ, Fin.succ_injective _⟩ 0
    (fun x => Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i,rfl⟩) x)
    Fin.succ_ne_zero (fun _ _ => Fin.succ_lt_succ_iff) L0 Ls p q

private theorem distR {n} (p q : Vote n) : ktDist (R p) (R q) = ktDist p q :=
  lift_dist R ⟨Fin.castSucc, Fin.castSucc_injective _⟩ (Fin.last n)
    (fun x => Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i,rfl⟩) x)
    (fun i => (Fin.castSucc_lt_last i).ne) (fun _ _ => Fin.castSucc_lt_castSucc_iff) Rl Rs p q

private theorem bridge {n} (p : Vote n) : ktDist (L (R p)) (R (L p)) = 1 := by
  change (differences (L (R p)) (R (L p))).card = 1
  suffices hh : differences (L (R p)) (R (L p)) = {(0,Fin.last (n+1))} by rw [hh]; rfl
  have split (x : Fin (n+2)) :
      x = 0 ∨ x = Fin.last (n+1) ∨ ∃ i : Fin n, x = i.succ.castSucc := by
    refine Fin.cases (Or.inl rfl) (fun j => ?_) x
    exact Fin.lastCases (Or.inr (Or.inl rfl)) (fun i => Or.inr (Or.inr ⟨i,rfl⟩)) j
  have llast : (L (R p))⁻¹ (Fin.last (n+1)) = (Fin.last n).castSucc := by
    change (L (R p))⁻¹ (Fin.last n).succ = _
    rw [Ls, Rl]
  have rzero : (R (L p))⁻¹ 0 = (Fin.last n).castSucc := by
    change (R (L p))⁻¹ (0 : Fin (n+1)).castSucc = _
    rw [Rs, L0]
  have lin (i : Fin n) : (L (R p))⁻¹ i.succ.castSucc = ((p⁻¹ i).castSucc).castSucc := by
    change (L (R p))⁻¹ i.castSucc.succ = _
    rw [Ls, Rs]
  have rin (i : Fin n) : (R (L p))⁻¹ i.succ.castSucc = ((p⁻¹ i).castSucc).castSucc := by
    rw [Rs, Ls]
  ext ⟨x,y⟩
  rw [diff_mem, Finset.mem_singleton, Prod.ext_iff]
  have cmp (i : Fin n) : ((p⁻¹ i).castSucc).castSucc < (Fin.last n).castSucc :=
    Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last _)
  rcases split x with rfl | rfl | ⟨i,rfl⟩ <;>
    rcases split y with rfl | rfl | ⟨j,rfl⟩ <;>
    simp only [L0, Rl, llast, rzero, lin, rin] <;>
    simp [Fin.castSucc_lt_last, cmp, not_lt_of_ge (Fin.le_last _)] <;>
    simp [Fin.lt_def, Fin.ext_iff] <;> omega

private def edge (n : ℕ) (p q : Vote n) : Prop :=
  p ∈ domain n ∧ q ∈ domain n ∧ ktDist p q = 1

private theorem connected (n : ℕ) : IsConnectedDomain (domain n) := by
  change ∀ p ∈ domain n, ∀ q ∈ domain n, Relation.ReflTransGen (edge n) p q
  induction n with
  | zero =>
    intro p _ q _
    have h : p = q := Subsingleton.elim _ _
    subst q
    exact .refl
  | succ n ih =>
    cases n with
    | zero =>
      intro p _ q _
      have h : p = q := Equiv.ext fun _ => Fin.ext (by omega)
      subst q
      exact .refl
    | succ n =>
      have lpath p hp q hq : Relation.ReflTransGen (edge (n+2)) (L p) (L q) :=
        Relation.ReflTransGen.lift L
          (fun a b h => ⟨lmem h.1,lmem h.2.1,(distL a b).trans h.2.2⟩) p q (ih p hp q hq)
      have rpath p hp q hq : Relation.ReflTransGen (edge (n+2)) (R p) (R q) :=
        Relation.ReflTransGen.lift R
          (fun a b h => ⟨rmem h.1,rmem h.2.1,(distR a b).trans h.2.2⟩) p q (ih p hp q hq)
      have h := (extremes n).1
      have mid : edge (n+2) (L (R 1)) (R (L 1)) := ⟨lmem (rmem h),rmem (lmem h),bridge _⟩
      have back : edge (n+2) (R (L 1)) (L (R 1)) := by
        refine ⟨mid.2.1,mid.1,?_⟩
        refine Eq.trans ?_ mid.2.2
        change (differences _ _).card = (differences _ _).card
        congr 1
        ext ⟨a,b⟩
        simp only [diff_mem, ne_comm]
      intro p hp q hq
      rw [domain] at hp hq
      simp only [Finset.mem_union, Finset.mem_image] at hp hq
      rcases hp with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;>
        rcases hq with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
      · exact lpath p hp q hq
      · exact (lpath p hp _ (rmem h)).trans ((Relation.ReflTransGen.single mid).trans (rpath _ (lmem h) q hq))
      · exact (rpath p hp _ (lmem h)).trans ((Relation.ReflTransGen.single back).trans (lpath _ (rmem h) q hq))
      · exact rpath p hp q hq

end OMA.A144686

open OMA.A144686 in
theorem OMA.solution : type_of% @OMA.S_oeis_a144686_c2.main := by
  intro n
  exact ⟨domain n, ⟨⟨1,(extremes n).1⟩,acyclic n,connected n,diameter n⟩,card_domain n⟩
