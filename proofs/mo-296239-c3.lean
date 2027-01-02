import OMAStatements.S_mo_296239_c3
import Mathlib
-- ID: mo-296239-c3
-- UTC: 2027-01-02T09:41:10Z
-- SHA: b7ce06fe939d84950885f58ecf152e5a86cd180a
-- Model: GPT-6
open OMA.S_mo_296239_c3 Finset Polynomial
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_296239_c3.main := by
  have paths (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (w : V → ℚ) (F : Finset V → V → ℚ)
      (recF : ∀ S v, v ∈ S → F S v = 1 + ∑ u ∈ G.neighborFinset v \ S, w v * F (insert u S) u)
      (v : V) :
      F {v} v = ∑ k ∈ range (Fintype.card V), ∑ p : SimplePathFrom G v k,
        ∏ i : Fin k, w (p.1 i.castSucc) := by
    classical
    let A (S : Finset V) (x : V) (k : ℕ) :=
      univ.filter (fun p : SimplePathFrom G x k => ∀ i : Fin k, p.1 i.succ ∉ S)
    let W (x : V) (k : ℕ) (p : SimplePathFrom G x k) := ∏ i : Fin k, w (p.1 i.castSucc)
    let P (S : Finset V) (x : V) (k : ℕ) := ∑ p ∈ A S x k, W x k p
    have step (S : Finset V) (x : V) (hx : x ∈ S) (k : ℕ) :
        P S x (k+1) = ∑ u ∈ G.neighborFinset x \ S, w x * P (insert u S) u k := by
      unfold P
      simp_rw [mul_sum]
      rw [sum_sigma']
      symm
      let B := (G.neighborFinset x \ S).sigma fun u => A (insert u S) u k
      have avoid (a : Σ u, SimplePathFrom G u k) (ha : a ∈ B) :
          ∀ i, a.2.1 i ∉ S := by
        obtain ⟨hu,hp⟩ := mem_sigma.mp ha
        intro i
        cases i using Fin.cases with
        | zero => rw [a.2.2.2.1]; exact (mem_sdiff.mp hu).2
        | succ i => exact fun h => (mem_filter.mp hp).2 i (mem_insert_of_mem h)
      let f (a : Σ u, SimplePathFrom G u k) (ha : a ∈ B) : SimplePathFrom G x (k+1) :=
        ⟨Fin.cons x a.2.1, Fin.cons_injective_iff.mpr ⟨by
          rintro ⟨i,hi⟩
          exact avoid a ha i (hi ▸ hx), a.2.2.1⟩, by simp, by
          intro i
          cases i using Fin.cases with
          | zero =>
            simpa [a.2.2.2.1] using (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_sigma.mp ha).1).1
          | succ i =>
            change G.Adj (Fin.cons (α := fun _ => V) x a.2.1 i.castSucc.succ)
              (Fin.cons (α := fun _ => V) x a.2.1 i.succ.succ)
            simpa using a.2.2.2.2 i⟩
      refine sum_bij f ?_ ?_ ?_ ?_
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _, fun i => by simpa [f] using avoid a ha i⟩
      · rintro ⟨u,p⟩ h ⟨z,q⟩ h' e
        have eq : p.1 = q.1 := by
          funext i
          simpa [f] using congrArg (fun r : SimplePathFrom G x (k+1) => r.1 i.succ) e
        have : u = z := p.2.2.1.symm.trans ((congrFun eq 0).trans q.2.2.1)
        subst z
        rw [show p = q from Subtype.ext eq]
      · intro p hp
        have h := (mem_filter.mp hp).2
        let u := p.1 (0 : Fin (k+1)).succ
        let q : SimplePathFrom G u k :=
          ⟨fun i => p.1 i.succ, p.2.1.comp (Fin.succ_injective _), rfl, fun i => p.2.2.2 i.succ⟩
        have hb : (⟨u,q⟩ : Σ z, SimplePathFrom G z k) ∈ B := by
          apply mem_sigma.mpr
          refine ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_, h 0⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          · simpa [u,p.2.2.1] using p.2.2.2 0
          · intro i hi
            rcases mem_insert.mp hi with he|he
            · exact Fin.succ_ne_zero i (Fin.succ_injective _ (p.2.1 he))
            · exact h i.succ he
        refine ⟨⟨u,q⟩,hb,Subtype.ext ?_⟩
        funext i
        cases i using Fin.cases <;> simp [f,q,p.2.2.1]
      · intro a ha
        unfold W
        rw [Fin.prod_univ_succ]
        simp [f]
    have aux (t : ℕ) (S : Finset V) (x : V) (hx : x ∈ S)
        (ht : Fintype.card V < S.card + (t+1)) :
        F S x = ∑ k ∈ range (t+1), P S x k := by
      induction t using Nat.strong_induction_on generalizing S x with
      | h t ih =>
      have z : P S x 0 = 1 := by
        let q : SimplePathFrom G x 0 := ⟨fun _ => x, fun _ _ _ => by omega,rfl,Fin.elim0⟩
        have e : A S x 0 = {q} := by
          ext p
          have : p = q := Subtype.ext (funext fun i => by
            rw [show i = 0 by omega]; exact p.2.2.1)
          simp [this,A]
        simp [P,e,W]
      rw [recF S x hx, sum_range_succ', z, add_comm _ (1 : ℚ)]
      simp_rw [step S x hx]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro u hu
      have hc := card_insert_of_notMem (mem_sdiff.mp hu).2
      have hl := card_le_univ (insert u S)
      cases t with
      | zero => omega
      | succ t =>
        rw [← mul_sum, ih t (by omega) _ _ (mem_insert_self _ _) (by omega)]
    have e := aux (Fintype.card V - 1) {v} v (mem_singleton_self _) (by simp; omega)
    rw [Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨v⟩)] at e
    rw [e]
    apply sum_congr rfl
    intro k _
    have a : A {v} v k = univ := by
      apply eq_univ_of_forall
      intro p
      refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
      exact Fin.succ_ne_zero i (p.2.1 ((mem_singleton.mp hi).trans p.2.2.1.symm))
    simp [P,a,W]
  have stable (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (t : ℕ) (S : Finset V) (x : V) (h : Fintype.card V ≤ t + S.card) :
      visits G (t+1) S x = visits G t S x := by
    induction t generalizing S x with
    | zero =>
      rw [visits, visits, sum_eq_zero, add_zero]
      intro u hu
      have := card_le_univ (insert u S)
      rw [card_insert_of_notMem (mem_sdiff.mp hu).2] at this
      omega
    | succ t ih =>
      conv_lhs => rw [visits]
      conv_rhs => rw [visits]
      congr 1
      apply sum_congr rfl
      intro u hu
      rw [ih _ _ (by rw [card_insert_of_notMem (mem_sdiff.mp hu).2]; omega)]
  have full (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (x : V) :
      visits G (Fintype.card V) S x = 1 + ∑ u ∈ G.neighborFinset x \ S,
        (G.degree x : ℚ)⁻¹ * visits G (Fintype.card V) (insert u S) u := by
    exact (stable V G _ _ _ (by omega)).symm.trans (by rw [visits])
  have one (n : ℕ) (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj]
      (D : ℕ) (hd : ∀ x, G.degree x ≤ D) :
      let H := pendant1 G D
      let F := visits H (Fintype.card (V1 G D))
      (∀ (S : Finset (Fin (n+1))) (x : Fin (n+1)), x ∈ S →
        F (S.image Sum.inl) (.inl x) =
        1 + ((∑ u ∈ G.neighborFinset x \ S, (D : ℚ)⁻¹ * F ((insert u S).image Sum.inl) (.inl u)) +
          ↑(D - G.degree x) * (D : ℚ)⁻¹)) ∧
      (∀ (x : Fin (n+1)) (i : Fin (D - G.degree x)), expectedLength H (.inr ⟨x,i⟩) =
        expectedLength H (.inl x) + (1 - (D : ℚ)⁻¹)) := by
    intro H F
    let L (x : Fin (n+1)) : Finset (Σ y, Fin (D - G.degree y)) :=
      univ.image (fun i : Fin (D - G.degree x) => ⟨x,i⟩)
    have lc (x) : (L x).card = D - G.degree x := by
      unfold L
      rw [card_image_of_injective _ (by intro i j h; simpa using h)]
      simp
    have neigh (x) : H.neighborFinset (.inl x) = (G.neighborFinset x).disjSum (L x) := by
      ext z
      rw [SimpleGraph.mem_neighborFinset]
      rcases z with y|⟨y,i⟩
      · simp [H,pendant1]
      · by_cases e : x = y
        · subst y; simp [L,H,pendant1]
        · simp [L,H,pendant1,e]
    have deg (x) : H.degree (.inl x) = D := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, neigh, card_disjSum,
        SimpleGraph.card_neighborFinset_eq_degree, lc, Nat.add_sub_of_le (hd x)]
    have leaf (x) (i : Fin (D - G.degree x)) :
        H.neighborFinset (.inr ⟨x,i⟩) = {.inl x} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset]
      rcases z with y|⟨y,j⟩ <;> simp [H,pendant1,eq_comm]
    have stop (x) (i : Fin (D - G.degree x)) (S : Finset (V1 G D)) (hx : .inl x ∈ S) :
        F S (.inr ⟨x,i⟩) = 1 := by
      unfold F
      rw [full, leaf, sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hx)]
      simp
    constructor
    · intro S x hx
      have e : H.neighborFinset (.inl x) \ S.image Sum.inl =
          (G.neighborFinset x \ S).disjSum (L x) := by
        rw [neigh]
        ext z
        cases z <;> simp
      unfold F
      rw [full, deg, e, sum_disjSum]
      congr 1
      congr 1
      · simp [image_insert]
      · trans ∑ _ ∈ L x, (D : ℚ)⁻¹
        · apply sum_congr rfl
          intro p hp
          obtain ⟨i,_,rfl⟩ := mem_image.mp hp
          rw [show visits H _ _ _ = 1 from stop x i _ (by simp [hx]), mul_one]
        simp [lc]
    · intro x i
      let l : V1 G D := .inr ⟨x,i⟩
      let o : V1 G D := .inl x
      have lo : l ≠ o := by simp [l,o]
      have skip (t : ℕ) (S : Finset (V1 G D)) (y : V1 G D) (ho : o ∈ S) (hy : y ≠ o) :
          visits H t (insert l S) y = visits H t S y := by
        induction t generalizing S y with
        | zero => rfl
        | succ t ih =>
          have hn : l ∉ H.neighborFinset y := by
            intro h
            have hh := (H.mem_neighborFinset l y).mpr ((H.mem_neighborFinset y l).mp h).symm
            rw [show H.neighborFinset l = {o} from leaf x i] at hh
            exact hy (mem_singleton.mp hh)
          have e : H.neighborFinset y \ insert l S = H.neighborFinset y \ S := by
            ext z
            by_cases hz : z = l <;> simp [hz,hn]
          conv_lhs => rw [visits,e]
          conv_rhs => rw [visits]
          congr 1
          apply sum_congr rfl
          intro z hz
          rw [insert_comm, ih _ _ (mem_insert_of_mem ho) (by
            rintro rfl; exact (mem_sdiff.mp hz).2 ho)]
      have dl : H.degree l = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, show H.neighborFinset l = {o} from leaf x i,card_singleton]
      have hl : l ∈ H.neighborFinset o \ {o} := by
        rw [mem_sdiff,SimpleGraph.mem_neighborFinset]; exact ⟨rfl,by simp [lo]⟩
      change F {l} l = F {o} o + _
      have start : F {l} l = 1 + F (insert l {o}) o := by
        unfold F
        rw [full,dl,show H.neighborFinset l = {o} from leaf x i,
          sdiff_eq_self_of_disjoint (by simp [Ne.symm lo]),sum_singleton,Finset.pair_comm]
        simp
      rw [start]
      unfold F
      conv_lhs => rhs; rw [full]
      conv_rhs => lhs; rw [full, ← add_sum_erase _ _ hl]
      have e : H.neighborFinset o \ insert l {o} = (H.neighborFinset o \ {o}).erase l := by
        ext z
        simp [and_assoc,and_left_comm,and_comm]
      rw [e, show H.degree o = D from deg x]
      have es : ∀ z ∈ (H.neighborFinset o \ {o}).erase l,
          visits H (Fintype.card (V1 G D)) (insert z (insert l {o})) z =
          visits H (Fintype.card (V1 G D)) (insert z {o}) z := by
        intro z hz
        rw [insert_comm, skip _ _ _ (by simp) (by simpa using (mem_sdiff.mp (mem_erase.mp hz).2).2)]
      rw [show visits H (Fintype.card (V1 G D)) (insert l {o}) l = 1 from stop x i _ (by simp [o])]
      rw [sum_congr (s₁ := (H.neighborFinset o \ {o}).erase l) rfl
        (fun z hz => congrArg ((D : ℚ)⁻¹ * ·) (es z hz))]
      ring
  have two (n : ℕ) (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj]
      (D : ℕ) (hd : ∀ x, G.degree x ≤ D) :
      let H := pendant2 G D
      let F := visits H (Fintype.card (V2 G D))
      (∀ (S : Finset (Fin (n+1))) (x : Fin (n+1)), x ∈ S →
        F (S.image Sum.inl) (.inl x) =
        1 + ((∑ u ∈ G.neighborFinset x \ S, (D : ℚ)⁻¹ * F ((insert u S).image Sum.inl) (.inl u)) +
          ↑(D - G.degree x) * ((D : ℚ)⁻¹ * (3/2)))) := by
    intro H F
    let L (x : Fin (n+1)) : Finset ((Σ y, Fin (D - G.degree y)) × Bool) :=
      univ.image (fun i : Fin (D - G.degree x) => (⟨x,i⟩,false))
    have lc (x) : (L x).card = D - G.degree x := by
      unfold L
      rw [card_image_of_injective _ (by intro i j h; simpa using h)]
      simp
    have neigh (x) : H.neighborFinset (.inl x) = (G.neighborFinset x).disjSum (L x) := by
      ext z
      rw [SimpleGraph.mem_neighborFinset]
      rcases z with y|⟨⟨y,i⟩,b⟩
      · simp [H,pendant2]
      · by_cases e : x = y
        · subst y; cases b <;> simp [L,H,pendant2]
        · simp [L,H,pendant2,e]
    have deg (x) : H.degree (.inl x) = D := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, neigh, card_disjSum,
        SimpleGraph.card_neighborFinset_eq_degree, lc, Nat.add_sub_of_le (hd x)]
    intro S x hx
    have e : H.neighborFinset (.inl x) \ S.image Sum.inl =
        (G.neighborFinset x \ S).disjSum (L x) := by
      rw [neigh]
      ext z
      cases z <;> simp
    unfold F
    rw [full, deg, e, sum_disjSum]
    congr 1
    congr 1
    · simp [image_insert]
    · trans ∑ _ ∈ L x, (D : ℚ)⁻¹ * (3/2)
      · apply sum_congr rfl
        intro p hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        let a : V2 G D := .inr (⟨x,i⟩,false)
        let b : V2 G D := .inr (⟨x,i⟩,true)
        have na : H.neighborFinset a = {.inl x,b} := by
          ext z
          rw [SimpleGraph.mem_neighborFinset]
          rcases z with y|⟨q,c⟩
          · simp [H,pendant2,a,b,eq_comm]
          · cases c <;> simp [H,pendant2,a,b,eq_comm]
        have nb : H.neighborFinset b = {a} := by
          ext z
          rw [SimpleGraph.mem_neighborFinset]
          rcases z with y|⟨q,c⟩
          · simp [H,pendant2,a,b]
          · cases c <;> simp [H,pendant2,a,b,eq_comm]
        have da : H.degree a = 2 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,na]; simp [b]
        have ea : H.neighborFinset a \ insert a (S.image Sum.inl) = {b} := by
          rw [na]
          ext z
          rcases z with y|⟨q,c⟩
          · by_cases h : y = x <;> simp [h,a,b,hx]
          · cases c <;> simp [a,b]
        congr 1
        change visits H _ (insert a (S.image Sum.inl)) a = _
        rw [full,ea,da,sum_singleton,full,nb,
          sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr (by simp))]
        norm_num
      simp [lc]

  have bounds (m r : ℕ) (hr : 0 < r) (j : Fin (m+1)) :
      let z := lagrangeLeadWeight (fun i : Fin (m+1) => (r + i.val : ℚ)⁻¹) j
      z.num.natAbs ≤ (r+m)^(2*m) ∧ z.den ≤ m^m := by
    intro z
    let T := univ.erase j
    let A (i : Fin (m+1)) : ℤ := ((r : ℤ) + j.val) * (r + i.val)
    let B (i : Fin (m+1)) : ℤ := (i.val : ℤ) - j.val
    have ct : T.card = m := by simp [T]
    have hn (i) (hi : i ∈ T) : B i ≠ 0 := by
      have := (mem_erase.mp hi).1
      unfold B
      omega
    have bn := prod_ne_zero_iff.mpr hn
    have an : (∏ i ∈ T, A i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => by unfold A; positivity)
    have ez : z = Rat.divInt (∏ i ∈ T, A i) (∏ i ∈ T, B i) := by
      rw [Rat.divInt_eq_div, Int.cast_prod, Int.cast_prod, ← prod_div_distrib]
      unfold z lagrangeLeadWeight
      rw [← prod_inv_distrib]
      apply prod_congr rfl
      intro i hi
      simp only [A,B,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_sub]
      rw [show (r + j.val : ℚ)⁻¹ - (r + i.val : ℚ)⁻¹ =
          ((i.val : ℚ) - j.val) / ((r + j.val : ℚ) * (r + i.val : ℚ)) by
            field_simp; ring, inv_div]
    have ab (f : Fin (m+1) → ℤ) : (∏ i ∈ T, f i).natAbs = ∏ i ∈ T, (f i).natAbs :=
      map_prod Int.natAbsHom f T
    rw [ez]
    constructor
    · apply (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ bn) an).trans
      rw [ab, pow_mul]
      calc
        _ ≤ ∏ _i ∈ T, (r+m)^2 := by
          apply prod_le_prod (by intros; omega) 
          intro i _
          simp only [A,Int.natAbs_mul, ← Int.natCast_add,Int.natAbs_natCast,pow_two]
          exact Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by simp [ct]
    · have h := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd (∏ i ∈ T, A i) _) bn
      rw [Int.natAbs_natCast,ab] at h
      apply h.trans
      calc
        _ ≤ ∏ _i ∈ T, m := by
          apply prod_le_prod (by intros; omega)
          intro i _
          unfold B
          omega
        _ = _ := by simp [ct]

  have interp (m r : ℕ) (P : ℚ[X]) (h : P.natDegree ≤ m) :
      P.coeff m = ∑ j : Fin (m+1), lagrangeLeadWeight (fun i : Fin (m+1) => (r + i.val : ℚ)⁻¹) j *
        P.eval (r + j.val : ℚ)⁻¹ := by
    let x := fun i : Fin (m+1) => (r + i.val : ℚ)⁻¹
    have hi : Set.InjOn x (↑(univ : Finset (Fin (m+1)))) := by
      intro i _ j _ e
      simp [x] at e
      exact Fin.ext e
    have hh : P.degree < ((univ : Finset (Fin (m+1))).card : WithBot ℕ) := by
      apply lt_of_le_of_lt degree_le_natDegree
      rw [card_univ,Fintype.card_fin]; exact_mod_cast Nat.lt_succ_of_le h
    simpa [x,lagrangeLeadWeight,div_eq_mul_inv,mul_comm] using Lagrange.coeff_eq_sum hi hh
  let poly (n : ℕ) (a : ℕ → ℕ) : ℚ[X] := ∑ k ∈ range (n+1), C (a k : ℚ) * X^k
  have pn (n a) : (poly n a).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hk))
  have pc (n a) : (poly n a).coeff n = (a n : ℚ) := by
    simp [poly]
  have pe (n a) (x : ℚ) : (poly n a).eval x = ∑ k ∈ range (n+1), (a k : ℚ) * x^k := by
    simp [poly,eval_finsetSum]

  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ G _ v
    refine ⟨?_, paths V G (fun x => (G.degree x : ℚ)⁻¹) (visits G (Fintype.card V))
      (fun S x _ => full V G S x) v⟩
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t h ih => rw [stable V G t _ _ (by omega), ih]
  · decide +kernel
  · intro n G _ v
    have eq (D : ℕ) (hD : n + 1 ≤ D) :
        3 * expectedLength (pendant1 G D) (Sum.inl v) -
          2 * expectedLength (pendant2 G D) (Sum.inl v) =
        ∑ k ∈ range (n+1), (simplePathCount G v k : ℚ) * (D : ℚ)⁻¹ ^ k := by
      have hd (x) : G.degree x ≤ D := by
        have h := G.degree_lt_card_verts x
        rw [Fintype.card_fin] at h
        omega
      let F (S : Finset (Fin (n+1))) (x : Fin (n+1)) :=
        3 * visits (pendant1 G D) (Fintype.card (V1 G D)) (S.image Sum.inl) (.inl x) -
        2 * visits (pendant2 G D) (Fintype.card (V2 G D)) (S.image Sum.inl) (.inl x)
      have recF (S) (x) (hx : x ∈ S) :
          F S x = 1 + ∑ u ∈ G.neighborFinset x \ S, (D : ℚ)⁻¹ * F (insert u S) u := by
        unfold F
        rw [(one n G D hd).1 S x hx, two n G D hd S x hx]
        simp_rw [mul_sub, mul_left_comm (D : ℚ)⁻¹ (3 : ℚ), mul_left_comm (D : ℚ)⁻¹ (2 : ℚ),
          sum_sub_distrib, ← mul_sum]
        ring
      simpa [F,expectedLength,simplePathCount] using paths _ G (fun _ => (D : ℚ)⁻¹) F recF v
    refine ⟨eq,?_,?_⟩
    · intro j
      have h := bounds n (n+1) (by omega) j
      have sz : (∑ u, (n+1+j.val-G.degree u)) ≤ (n+1)*(2*n+1) := by
        calc
          _ ≤ ∑ _u : Fin (n+1), (2*n+1) := sum_le_sum (by intros; omega)
          _ = _ := by simp
      simp only [V1,V2,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_bool]
      refine ⟨by nlinarith,by nlinarith,?_⟩
      have b : n ^ n ≤ (n+1)^n := Nat.pow_le_pow_left (by omega) _
      unfold fixedWeight
      rw [show 2*n+1 = n+1+n by omega]
      push_cast at h
      exact ⟨h.1,h.2.trans b⟩
    have result := interp n (n+1) _ (pn n (simplePathCount G v))
    rw [pc] at result
    simp_rw [pe] at result
    push_cast at result
    have target : (hamPathCountFrom G v : ℚ) =
        ∑ j : Fin (n+1), fixedWeight n j *
          (3 * expectedLength (pendant1 G (n+1+j.val)) (.inl v) -
            2 * expectedLength (pendant2 G (n+1+j.val)) (.inl v)) := by
      refine result.trans (sum_congr rfl ?_)
      intro j _
      rw [eq _ (by omega)]
      push_cast
      rfl
    refine ⟨target,?_⟩
    rw [← target]
    simp [HasHamPathFrom,hamPathCountFrom,simplePathCount,Fintype.card_pos_iff]

  · intro n r G _ hr hg
    have card (m : ℕ) : Fintype.card (V1 G (r+m)) = (n+1)*(m+1) := by
      simp [V1,Fintype.card_sigma,hg]; ring
    have eq (m : ℕ) :
        (n + 1 : ℚ) * (uniformExpectedLength (pendant1 G (r + m)) - leafCorrection r m) =
        (2 - (r : ℚ) * (r + m : ℚ)⁻¹) *
          ∑ k ∈ range (n+1), (totalSimplePathCount G k : ℚ) * (r + m : ℚ)⁻¹ ^ k := by
      have hd (x) : G.degree x ≤ r+m := by rw [hg]; omega
      let H := pendant1 G (r+m)
      let z := (r+m : ℚ)⁻¹
      let c := 1 + (m : ℚ)*z
      have hc : c ≠ 0 := by unfold c z; positivity
      have ce : 2 - (r : ℚ)*z = c := by
        unfold c z
        field_simp
        ring
      let F (S : Finset (Fin (n+1))) (x : Fin (n+1)) :=
        visits H (Fintype.card (V1 G (r+m))) (S.image Sum.inl) (.inl x) / c
      have recF (S : Finset (Fin (n+1))) (x) (hx : x ∈ S) :
          F S x = 1 + ∑ u ∈ G.neighborFinset x \ S, z * F (insert u S) u := by
        unfold F H
        rw [(one n G (r+m) hd).1 S x hx,hg x,Nat.add_sub_cancel_left]
        simp only [Nat.cast_add,← mul_div_assoc,← sum_div]
        unfold z
        conv_rhs => rw [← div_self hc,← add_div]
        unfold c z
        ring
      have base (x) : expectedLength H (.inl x) =
          c * ∑ k ∈ range (n+1), (simplePathCount G x k : ℚ) * z^k := by
        have h := paths _ G (fun _ => z) F recF x
        simp [F] at h
        rw [mul_comm]
        apply (div_eq_iff hc).mp
        simpa [expectedLength,simplePathCount] using h
      have leaves (x) : (∑ i : Fin (r+m-G.degree x), expectedLength H (.inr ⟨x,i⟩)) =
          (m : ℚ) * (expectedLength H (.inl x) + (1-z)) := by
        trans ∑ _i : Fin (r+m-G.degree x), (expectedLength H (.inl x) + (1-z))
        · apply sum_congr rfl
          intro i _
          simpa [H,z] using (one n G (r+m) hd).2 x i
        simp [hg,mul_add]
      have total : (∑ x, expectedLength H (.inl x)) =
          c * ∑ k ∈ range (n+1), (totalSimplePathCount G k : ℚ) * z^k := by
        simp_rw [base,← mul_sum]
        rw [sum_comm]
        simp [totalSimplePathCount,sum_mul]
      rw [ce]
      change (n + 1 : ℚ) * (uniformExpectedLength H - leafCorrection r m) = _
      unfold uniformExpectedLength
      rw [card,Fintype.sum_sum_type,Fintype.sum_sigma]
      simp_rw [leaves,← mul_sum,sum_add_distrib,total]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      unfold leafCorrection z
      field_simp
      ring
    refine ⟨eq,?_,?_⟩
    · intro j
      refine ⟨card _,?_⟩
      simpa [uniformWeight, Nat.add_assoc] using bounds (n+1) r hr j
    let P := poly n (totalSimplePathCount G)
    let Q := C (2 : ℚ)*P - C (r : ℚ)*P*X
    have hp : P.natDegree ≤ n := pn n _
    have hq : Q.natDegree ≤ n+1 := by
      unfold Q
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le _ _).trans (by omega)
      · exact (natDegree_mul_le).trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans hp) (by simp))
    have cf : Q.coeff (n+1) = -(r : ℚ) * (hamPathCount G : ℚ) := by
      unfold Q P
      rw [coeff_sub,coeff_mul_X,coeff_C_mul,coeff_C_mul,pc,
        coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+1 by omega)]
      unfold hamPathCount
      ring
    have result := interp (n+1) r Q hq
    rw [cf] at result
    have target : (hamPathCount G : ℚ) =
        -(r : ℚ)⁻¹ * ∑ j : Fin (n+2), uniformWeight r n j *
          ((n+1 : ℚ) * (uniformExpectedLength (pendant1 G (r+j.val)) - leafCorrection r j.val)) := by
      have e : (hamPathCount G : ℚ) = -(r : ℚ)⁻¹ * (-(r : ℚ) * (hamPathCount G : ℚ)) := by
        field_simp
      rw [e,result]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [eq]
      simp only [Q,P,eval_sub,eval_mul,eval_C,eval_X,pe,uniformWeight]
      ring
    refine ⟨target,?_⟩
    rw [← target]
    simp only [HasHamPath,HasHamPathFrom,hamPathCount,totalSimplePathCount,simplePathCount,
      Nat.cast_pos]
    rw [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp [Fintype.card_pos_iff]


