import OMAReductions.R_wp_journal_of_algebra_R1_H2_R1

-- Step wp-journal-of-algebra.R1.H2.R1.H1: hypothesis H1 of reduction wp-journal-of-algebra.R1.H2.R1
-- Credit: @granaria

namespace OMA.P_wp_journal_of_algebra_R1_H2_R1_H1

private lemma closure_comm_of_comm {G : Type*} [Group G] {u v : G} (huv : u * v = v * u) :
    ∀ a ∈ Subgroup.closure ({u, v} : Set G), ∀ b ∈ Subgroup.closure ({u, v} : Set G),
      a * b = b * a := by
  have hu : ∀ a ∈ Subgroup.closure ({u, v} : Set G), a * u = u * a := by
    intro a ha
    refine Subgroup.closure_induction
      (p := fun x _ => x * u = u * x)
      (fun x hx => by
        rcases hx with rfl | rfl
        · rfl
        · exact huv.symm)
      (by simp)
      (fun x y _ _ hx hy => by
        calc x * y * u = x * (y * u) := mul_assoc _ _ _
          _ = x * (u * y) := by rw [hy]
          _ = x * u * y := (mul_assoc _ _ _).symm
          _ = u * x * y := by rw [hx]
          _ = u * (x * y) := mul_assoc _ _ _)
      (fun x _ hx => by
        have h1 : x⁻¹ * (x * u) * x⁻¹ = x⁻¹ * (u * x) * x⁻¹ := by rw [hx]
        simpa [mul_assoc] using h1.symm)
      ha
  have hv : ∀ a ∈ Subgroup.closure ({u, v} : Set G), a * v = v * a := by
    intro a ha
    refine Subgroup.closure_induction
      (p := fun x _ => x * v = v * x)
      (fun x hx => by
        rcases hx with rfl | rfl
        · exact huv
        · rfl)
      (by simp)
      (fun x y _ _ hx hy => by
        calc x * y * v = x * (y * v) := mul_assoc _ _ _
          _ = x * (v * y) := by rw [hy]
          _ = x * v * y := (mul_assoc _ _ _).symm
          _ = v * x * y := by rw [hx]
          _ = v * (x * y) := mul_assoc _ _ _)
      (fun x _ hx => by
        have h1 : x⁻¹ * (x * v) * x⁻¹ = x⁻¹ * (v * x) * x⁻¹ := by rw [hx]
        simpa [mul_assoc] using h1.symm)
      ha
  intro a ha b hb
  refine Subgroup.closure_induction
    (p := fun y _ => a * y = y * a)
    (fun y hy => by
      rcases hy with rfl | rfl
      · exact hu a ha
      · exact hv a ha)
    (by simp)
    (fun x y _ _ hx hy => by
      calc a * (x * y) = a * x * y := (mul_assoc _ _ _).symm
        _ = x * a * y := by rw [hx]
        _ = x * (a * y) := mul_assoc _ _ _
        _ = x * (y * a) := by rw [hy]
        _ = x * y * a := (mul_assoc _ _ _).symm)
    (fun x _ hx => by
      have h1 : x⁻¹ * (a * x) * x⁻¹ = x⁻¹ * (x * a) * x⁻¹ := by rw [hx]
      simpa [mul_assoc] using h1.symm)
    hb

private lemma conj_mem_closure_pair {G : Type*} [Group G] {u v c : G}
    (hcu : c * u * c⁻¹ ∈ Subgroup.closure ({u, v} : Set G))
    (hcv : c * v * c⁻¹ ∈ Subgroup.closure ({u, v} : Set G)) :
    ∀ n ∈ Subgroup.closure ({u, v} : Set G), c * n * c⁻¹ ∈ Subgroup.closure ({u, v} : Set G) := by
  intro n hn
  refine Subgroup.closure_induction
    (p := fun x _ => c * x * c⁻¹ ∈ Subgroup.closure ({u, v} : Set G))
    (fun x hx => by
      rcases hx with rfl | rfl
      · exact hcu
      · exact hcv)
    (by simp)
    (fun x y _ _ hx hy => by
      have hmul : c * (x * y) * c⁻¹ = (c * x * c⁻¹) * (c * y * c⁻¹) := by group
      rw [hmul]
      exact Subgroup.mul_mem _ hx hy)
    (fun x _ hx => by
      have hinv : c * x⁻¹ * c⁻¹ = (c * x * c⁻¹)⁻¹ := by group
      rw [hinv]
      exact Subgroup.inv_mem _ hx)
    hn

private lemma isSolvable_of_metabelian {G : Type*} [Group G]
    (H : Subgroup G) (u v g : G)
    (hH : H ≤ Subgroup.closure ({u, v, g} : Set G))
    (huv : u * v = v * u)
    (hgu : g * u * g⁻¹ ∈ Subgroup.closure ({u, v} : Set G))
    (hgv : g * v * g⁻¹ ∈ Subgroup.closure ({u, v} : Set G))
    (hgiu : g⁻¹ * u * g ∈ Subgroup.closure ({u, v} : Set G))
    (hgiv : g⁻¹ * v * g ∈ Subgroup.closure ({u, v} : Set G)) :
    Group.IsSolvable H := by
  let K : Subgroup G := Subgroup.closure ({u, v, g} : Set G)
  let N : Subgroup G := Subgroup.closure ({u, v} : Set G)
  have hNK : N ≤ K := Subgroup.closure_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
  have hK_conj : ∀ k ∈ K, (∀ n ∈ N, k * n * k⁻¹ ∈ N) ∧ (∀ n ∈ N, k⁻¹ * n * k ∈ N) := by
    intro k hk
    refine Subgroup.closure_induction
      (p := fun k _ => (∀ n ∈ N, k * n * k⁻¹ ∈ N) ∧ (∀ n ∈ N, k⁻¹ * n * k ∈ N))
      (fun x hx => by
        rcases hx with rfl | rfl | rfl
        · have hxN : x ∈ N := Subgroup.subset_closure (by simp)
          exact ⟨fun n hn => Subgroup.mul_mem _ (Subgroup.mul_mem _ hxN hn) (Subgroup.inv_mem _ hxN),
            fun n hn => Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hxN) hn) hxN⟩
        · have hxN : x ∈ N := Subgroup.subset_closure (by simp)
          exact ⟨fun n hn => Subgroup.mul_mem _ (Subgroup.mul_mem _ hxN hn) (Subgroup.inv_mem _ hxN),
            fun n hn => Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hxN) hn) hxN⟩
        · refine ⟨conj_mem_closure_pair hgu hgv, ?_⟩
          have hgiu' : x⁻¹ * u * (x⁻¹)⁻¹ ∈ N := by simpa using hgiu
          have hgiv' : x⁻¹ * v * (x⁻¹)⁻¹ ∈ N := by simpa using hgiv
          intro n hn
          simpa using conj_mem_closure_pair hgiu' hgiv' n hn)
      ⟨fun n hn => by simpa using hn, fun n hn => by simpa using hn⟩
      (fun x y _ _ hx hy => by
        refine ⟨fun n hn => ?_, fun n hn => ?_⟩
        · have h1 : (x * y) * n * (x * y)⁻¹ = x * (y * n * y⁻¹) * x⁻¹ := by group
          rw [h1]
          exact hx.1 _ (hy.1 n hn)
        · have h2 : (x * y)⁻¹ * n * (x * y) = y⁻¹ * (x⁻¹ * n * x) * y := by group
          rw [h2]
          exact hy.2 _ (hx.2 n hn))
      (fun x _ hx => by
        refine ⟨fun n hn => ?_, fun n hn => ?_⟩
        · simpa using hx.2 n hn
        · simpa using hx.1 n hn)
      hk
  let NK : Subgroup K := N.subgroupOf K
  have : NK.Normal := ⟨fun n hn k => by
    change (k : G) * (n : G) * (k : G)⁻¹ ∈ N
    exact (hK_conj k.1 k.2).1 n.1 hn⟩
  have : Group.IsSolvable NK := by
    let : CommGroup NK :=
      { (inferInstance : Group NK) with
        mul_comm := fun a b => Subtype.ext (Subtype.ext (closure_comm_of_comm huv a.1.1 a.2 b.1.1 b.2)) }
    infer_instance
  have hgK : g ∈ K := Subgroup.subset_closure (by simp)
  have hQ_mem : ∀ q : K ⧸ NK, q ∈ Subgroup.zpowers (QuotientGroup.mk ⟨g, hgK⟩ : K ⧸ NK) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H k =>
      obtain ⟨k, hk⟩ := k
      refine Subgroup.closure_induction
        (p := fun x hx => (QuotientGroup.mk ⟨x, hx⟩ : K ⧸ NK) ∈
          Subgroup.zpowers (QuotientGroup.mk ⟨g, hgK⟩ : K ⧸ NK))
        (fun x hx => by
          rcases hx with rfl | rfl | rfl
          · have h1 : (QuotientGroup.mk ⟨x, Subgroup.subset_closure (by simp)⟩ : K ⧸ NK) = 1 :=
              (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (by simp))
            rw [h1]
            exact Subgroup.one_mem _
          · have h1 : (QuotientGroup.mk ⟨x, Subgroup.subset_closure (by simp)⟩ : K ⧸ NK) = 1 :=
              (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (by simp))
            rw [h1]
            exact Subgroup.one_mem _
          · exact Subgroup.mem_zpowers _)
        (by
          change (QuotientGroup.mk (1 : K) : K ⧸ NK) ∈ _
          rw [QuotientGroup.mk_one]
          exact Subgroup.one_mem _)
        (fun x y hx hy hpx hpy => by
          change (QuotientGroup.mk (⟨x, hx⟩ * ⟨y, hy⟩ : K) : K ⧸ NK) ∈ _
          rw [QuotientGroup.mk_mul]
          exact Subgroup.mul_mem _ hpx hpy)
        (fun x hx hpx => by
          change (QuotientGroup.mk (⟨x, hx⟩⁻¹ : K) : K ⧸ NK) ∈ _
          rw [QuotientGroup.mk_inv]
          exact Subgroup.inv_mem _ hpx)
        hk
  have : Group.IsSolvable (K ⧸ NK) := by
    let : CommGroup (K ⧸ NK) :=
      { (inferInstance : Group (K ⧸ NK)) with
        mul_comm := fun a b => by
          obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hQ_mem a)
          obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hQ_mem b)
          rw [← zpow_add, ← zpow_add, add_comm] }
    infer_instance
  have hK_sol : Group.IsSolvable K :=
    Group.isSolvable_of_ker_le_range NK.subtype (QuotientGroup.mk' NK) (by
      intro k hk
      rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hk
      exact ⟨⟨k, hk⟩, rfl⟩)
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hH)

private lemma solvable_2222 {G : Type*} [Group G] (a b c d : G)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hd : d ^ 2 = 1)
    (hprod : a * b * c * d = 1) :
    Group.IsSolvable (Subgroup.closure ({a, b, c, d} : Set G)) := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb)
  have hc' : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hc)
  have hd' : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by simpa [sq] using hd)
  have habc_eq_d : a * b * c = d := by
    calc a * b * c = (a * b * c * d) * d⁻¹ := by group
      _ = d⁻¹ := by rw [hprod, one_mul]
      _ = d := hd'
  have habc_rev : a * b * c = c * b * a := by
    calc a * b * c = d := habc_eq_d
      _ = d⁻¹ := hd'.symm
      _ = (a * b * c)⁻¹ := by rw [habc_eq_d]
      _ = c⁻¹ * b⁻¹ * a⁻¹ := by group
      _ = c * b * a := by rw [ha', hb', hc']
  let u := a * b
  let v := c * b
  let g := b
  have huv : u * v = v * u := by
    dsimp [u, v]
    calc (a * b) * (c * b) = (a * b * c) * b := by group
      _ = (c * b * a) * b := by rw [habc_rev]
      _ = (c * b) * (a * b) := by group
  have hgu : g * u * g⁻¹ = u⁻¹ := by
    dsimp [u, g]
    calc b * (a * b) * b⁻¹ = b * a := by group
      _ = b⁻¹ * a⁻¹ := by rw [ha', hb']
      _ = (a * b)⁻¹ := by group
  have hgv : g * v * g⁻¹ = v⁻¹ := by
    dsimp [v, g]
    calc b * (c * b) * b⁻¹ = b * c := by group
      _ = b⁻¹ * c⁻¹ := by rw [hb', hc']
      _ = (c * b)⁻¹ := by group
  refine isSolvable_of_metabelian _ u v g ?_ huv ?_ ?_ ?_ ?_
  · rw [Subgroup.closure_le]
    intro x hx
    have huK : u ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have hvK : v ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have hgK : g ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have haK : a ∈ Subgroup.closure ({u, v, g} : Set G) := by
      have : a = u * g⁻¹ := by dsimp [u, g]; group
      rw [this]; exact Subgroup.mul_mem _ huK (Subgroup.inv_mem _ hgK)
    have hcK : c ∈ Subgroup.closure ({u, v, g} : Set G) := by
      have : c = v * g⁻¹ := by dsimp [v, g]; group
      rw [this]; exact Subgroup.mul_mem _ hvK (Subgroup.inv_mem _ hgK)
    rcases hx with rfl | rfl | rfl | rfl
    · exact haK
    · exact hgK
    · exact hcK
    · rw [← habc_eq_d]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ haK hgK) hcK
  · rw [hgu]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  · rw [hgv]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  · have : g⁻¹ * u * g = g * u * g⁻¹ := by dsimp [g]; rw [hb']
    rw [this, hgu]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  · have : g⁻¹ * v * g = g * v * g⁻¹ := by dsimp [g]; rw [hb']
    rw [this, hgv]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))

private lemma solvable_333 {G : Type*} [Group G] (a b c : G)
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hc : c ^ 3 = 1)
    (hprod : a * b * c = 1) :
    Group.IsSolvable (Subgroup.closure ({a, b, c} : Set G)) := by
  have ha2 : a * a = a⁻¹ := by
    have : a * a * a = 1 := by simpa [pow_succ] using ha
    calc a * a = (a * a * a) * a⁻¹ := by group
      _ = a⁻¹ := by rw [this, one_mul]
  have hb2 : b * b = b⁻¹ := by
    have : b * b * b = 1 := by simpa [pow_succ] using hb
    calc b * b = (b * b * b) * b⁻¹ := by group
      _ = b⁻¹ := by rw [this, one_mul]
  have hbi2 : b⁻¹ * b⁻¹ = b := by
    calc b⁻¹ * b⁻¹ = (b * b)⁻¹ := by group
      _ = (b⁻¹)⁻¹ := by rw [hb2]
      _ = b := inv_inv b
  have hab3 : (a * b) ^ 3 = 1 := by
    have h1 : a * b = c⁻¹ := eq_inv_of_mul_eq_one_left hprod
    rw [h1, inv_pow, hc, inv_one]
  have hbab : b * a * b = a⁻¹ * b⁻¹ * a⁻¹ := by
    have h1 : (a * b) * (a * b) * (a * b) = 1 := by simpa [pow_succ] using hab3
    calc b * a * b = a⁻¹ * ((a * b) * (a * b) * (a * b)) * b⁻¹ * a⁻¹ := by group
      _ = a⁻¹ * b⁻¹ * a⁻¹ := by rw [h1, mul_one]
  let u := a * b⁻¹
  let v := b⁻¹ * a
  let g := a
  have huv_eq : u * v = a * b * a := by
    dsimp [u, v]
    calc (a * b⁻¹) * (b⁻¹ * a) = a * (b⁻¹ * b⁻¹) * a := by group
      _ = a * b * a := by rw [hbi2]
  have hvu_eq : v * u = a * b * a := by
    dsimp [u, v]
    calc (b⁻¹ * a) * (a * b⁻¹) = b⁻¹ * (a * a) * b⁻¹ := by group
      _ = b⁻¹ * a⁻¹ * b⁻¹ := by rw [ha2]
      _ = (b * a * b)⁻¹ := by group
      _ = (a⁻¹ * b⁻¹ * a⁻¹)⁻¹ := by rw [hbab]
      _ = a * b * a := by group
  have huv : u * v = v * u := huv_eq.trans hvu_eq.symm
  have hgu : g * u * g⁻¹ = (u * v)⁻¹ := by
    rw [huv_eq]
    dsimp [u, g]
    calc a * (a * b⁻¹) * a⁻¹ = (a * a) * b⁻¹ * a⁻¹ := by group
      _ = a⁻¹ * b⁻¹ * a⁻¹ := by rw [ha2]
      _ = (a * b * a)⁻¹ := by group
  have hgv : g * v * g⁻¹ = u := by dsimp [u, v, g]; group
  have hgiu : g⁻¹ * u * g = v := by dsimp [u, v, g]; group
  have hgiv : g⁻¹ * v * g = (u * v)⁻¹ := by
    rw [huv_eq]
    dsimp [v, g]
    calc a⁻¹ * (b⁻¹ * a) * a = a⁻¹ * b⁻¹ * (a * a) := by group
      _ = a⁻¹ * b⁻¹ * a⁻¹ := by rw [ha2]
      _ = (a * b * a)⁻¹ := by group
  refine isSolvable_of_metabelian _ u v g ?_ huv ?_ ?_ ?_ ?_
  · rw [Subgroup.closure_le]
    intro x hx
    have huK : u ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have hgK : g ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have hbK : b ∈ Subgroup.closure ({u, v, g} : Set G) := by
      have : b = (g⁻¹ * u)⁻¹ := by dsimp [u, g]; group
      rw [this]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hgK) huK)
    rcases hx with rfl | rfl | rfl
    · exact hgK
    · exact hbK
    · have : x = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right hprod
      rw [this]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ hgK hbK)
  · rw [hgu]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
  · rw [hgv]; exact Subgroup.subset_closure (by simp)
  · rw [hgiu]; exact Subgroup.subset_closure (by simp)
  · rw [hgiv]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _
      (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))

private lemma solvable_244 {G : Type*} [Group G] (a b c : G)
    (ha : a ^ 2 = 1) (hb : b ^ 4 = 1) (hc : c ^ 4 = 1)
    (hprod : a * b * c = 1) :
    Group.IsSolvable (Subgroup.closure ({a, b, c} : Set G)) := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)
  have hb2 : b ^ 2 = (b ^ 2)⁻¹ := by
    have h1 : b ^ 2 * b ^ 2 = 1 := by simpa [← pow_add] using hb
    exact (inv_eq_of_mul_eq_one_right h1).symm
  have hb3 : b ^ 3 = b⁻¹ := by
    have h1 : b ^ 3 * b = 1 := by simpa [← pow_succ] using hb
    exact eq_inv_of_mul_eq_one_left h1
  have hab4 : (a * b) ^ 4 = 1 := by
    have h1 : a * b = c⁻¹ := eq_inv_of_mul_eq_one_left hprod
    rw [h1, inv_pow, hc, inv_one]
  have hab2 : (a * b) * (a * b) = b⁻¹ * a * b⁻¹ * a := by
    have h1 : ((a * b) * (a * b)) * ((a * b) * (a * b)) = 1 := by
      simpa [pow_succ, mul_assoc] using hab4
    calc (a * b) * (a * b) = ((a * b) * (a * b))⁻¹ := eq_inv_of_mul_eq_one_left h1
      _ = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ := by group
      _ = b⁻¹ * a * b⁻¹ * a := by rw [ha']
  let u := a * b ^ 2
  let v := b * a * b
  let g := b
  have huv : u * v = v * u := by
    dsimp [u, v]
    calc (a * b ^ 2) * (b * a * b) = a * b ^ 3 * a * b := by
          rw [show b ^ 3 = b ^ 2 * b from by rw [pow_succ]]
          group
      _ = a * b⁻¹ * a * b := by rw [hb3]
      _ = b * (b⁻¹ * a * b⁻¹ * a) * b := by group
      _ = b * ((a * b) * (a * b)) * b := by rw [← hab2]
      _ = (b * a * b) * (a * b ^ 2) := by
          rw [show b ^ 2 = b * b from sq b]
          group
  have hgu : g * u * g⁻¹ = v := by
    dsimp [u, v, g]; rw [show b ^ 2 = b * b from sq b]; group
  have hgv : g * v * g⁻¹ = u⁻¹ := by
    dsimp [u, v, g]
    calc b * (b * a * b) * b⁻¹ = b ^ 2 * a := by rw [sq b]; group
      _ = (b ^ 2)⁻¹ * a⁻¹ := by rw [← hb2, ha']
      _ = (a * b ^ 2)⁻¹ := by group
  have hgiu : g⁻¹ * u * g = v⁻¹ := by
    dsimp [u, v, g]
    calc b⁻¹ * (a * b ^ 2) * b = b⁻¹ * a * b ^ 3 := by
          rw [show b ^ 3 = b ^ 2 * b from by rw [pow_succ]]; group
      _ = b⁻¹ * a * b⁻¹ := by rw [hb3]
      _ = b⁻¹ * a⁻¹ * b⁻¹ := by rw [ha']
      _ = (b * a * b)⁻¹ := by group
  have hgiv : g⁻¹ * v * g = u := by
    dsimp [u, v, g]; rw [sq b]; group
  refine isSolvable_of_metabelian _ u v g ?_ huv ?_ ?_ ?_ ?_
  · rw [Subgroup.closure_le]
    intro x hx
    have huK : u ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have hgK : g ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have haK : a ∈ Subgroup.closure ({u, v, g} : Set G) := by
      have : a = u * (g ^ 2)⁻¹ := by dsimp [u, g]; group
      rw [this]; exact Subgroup.mul_mem _ huK (Subgroup.inv_mem _ (Subgroup.pow_mem _ hgK 2))
    rcases hx with rfl | rfl | rfl
    · exact haK
    · exact hgK
    · have : x = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right hprod
      rw [this]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ haK hgK)
  · rw [hgu]; exact Subgroup.subset_closure (by simp)
  · rw [hgv]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  · rw [hgiu]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  · rw [hgiv]; exact Subgroup.subset_closure (by simp)

private lemma solvable_236 {G : Type*} [Group G] (a b c : G)
    (ha : a ^ 2 = 1) (hb : b ^ 3 = 1) (hc : c ^ 6 = 1)
    (hprod : a * b * c = 1) :
    Group.IsSolvable (Subgroup.closure ({a, b, c} : Set G)) := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)
  let t := c⁻¹
  have ht6 : t ^ 6 = 1 := by dsimp [t]; rw [inv_pow, hc, inv_one]
  have ht3 : t ^ 3 = (t ^ 3)⁻¹ := by
    have h1 : t ^ 3 * t ^ 3 = 1 := by simpa [← pow_add] using ht6
    exact (inv_eq_of_mul_eq_one_right h1).symm
  have ht5 : t ^ 5 = t⁻¹ := by
    have h1 : t ^ 5 * t = 1 := by simpa [← pow_succ] using ht6
    exact eq_inv_of_mul_eq_one_left h1
  have ht4 : t ^ 4 = (t ^ 2)⁻¹ := by
    have h1 : t ^ 4 * t ^ 2 = 1 := by simpa [← pow_add] using ht6
    exact eq_inv_of_mul_eq_one_left h1
  have hb_eq : b = a * t := by
    have hab : a * b = t := eq_inv_of_mul_eq_one_left hprod
    calc b = a⁻¹ * (a * b) := by group
      _ = a * t := by rw [ha', hab]
  have hat3 : (a * t) * (a * t) * (a * t) = 1 := by
    rw [← hb_eq]; simpa [pow_succ] using hb
  have hata : a * t * a = t⁻¹ * a * t⁻¹ := by
    calc a * t * a = (a * t * a * t * a * t) * t⁻¹ * a⁻¹ * t⁻¹ := by group
      _ = t⁻¹ * a⁻¹ * t⁻¹ := by rw [show a * t * a * t * a * t = (a * t) * (a * t) * (a * t) by group,
          hat3, one_mul]
      _ = t⁻¹ * a * t⁻¹ := by rw [ha']
  have htat : t * a * t = a * t⁻¹ * a := by
    calc t * a * t = a⁻¹ * (a * t * a) * t := by group
      _ = a * (t⁻¹ * a * t⁻¹) * t := by rw [ha', hata]
      _ = a * t⁻¹ * a := by group
  let u := a * t ^ 3
  let v := t * a * t ^ 2
  let g := t
  have hu_inv : u⁻¹ = t ^ 3 * a := by
    dsimp [u]
    calc (a * t ^ 3)⁻¹ = (t ^ 3)⁻¹ * a⁻¹ := by group
      _ = t ^ 3 * a := by rw [← ht3, ha']
  have hvu_inv : v * u⁻¹ = t ^ 2 * a * t := by
    rw [hu_inv]
    dsimp [v]
    calc (t * a * t ^ 2) * (t ^ 3 * a) = t * a * t ^ 5 * a := by
          rw [show t ^ 5 = t ^ 2 * t ^ 3 from by rw [← pow_add]]; group
      _ = t * (a * t⁻¹ * a) := by rw [ht5]; group
      _ = t * (t * a * t) := by rw [← htat]
      _ = t ^ 2 * a * t := by rw [sq t]; group
  have hu_inv_v : u⁻¹ * v = t ^ 2 * a * t := by
    rw [hu_inv]
    dsimp [v]
    calc (t ^ 3 * a) * (t * a * t ^ 2) = t ^ 3 * (a * t * a) * t ^ 2 := by group
      _ = t ^ 3 * (t⁻¹ * a * t⁻¹) * t ^ 2 := by rw [hata]
      _ = t ^ 2 * a * t := by
          rw [show t ^ 3 = t ^ 2 * t from by rw [pow_succ], show t ^ 2 = t * t from sq t]
          group
  have huv : u * v = v * u := by
    have h1 : u⁻¹ * v = v * u⁻¹ := hu_inv_v.trans hvu_inv.symm
    calc u * v = u * (v * u⁻¹) * u := by group
      _ = u * (u⁻¹ * v) * u := by rw [← h1]
      _ = v * u := by group
  have hgu : g * u * g⁻¹ = v := by
    dsimp [u, v, g]; rw [show t ^ 3 = t ^ 2 * t from by rw [pow_succ]]; group
  have hgv : g * v * g⁻¹ = v * u⁻¹ := by
    rw [hvu_inv]
    dsimp [v, g]; rw [sq t]; group
  have hgiv : g⁻¹ * v * g = u := by
    dsimp [u, v, g]; rw [show t ^ 3 = t ^ 2 * t from by rw [pow_succ]]; group
  have hgiu : g⁻¹ * u * g = u * v⁻¹ := by
    dsimp [u, v, g]
    calc t⁻¹ * (a * t ^ 3) * t = t⁻¹ * a * t ^ 4 := by
          rw [show t ^ 4 = t ^ 3 * t from by rw [pow_succ]]; group
      _ = t⁻¹ * a * (t ^ 2)⁻¹ := by rw [ht4]
      _ = (t⁻¹ * a * t⁻¹) * t⁻¹ := by rw [sq t]; group
      _ = (a * t * a) * t⁻¹ := by rw [← hata]
      _ = (a * t ^ 3) * (t * a * t ^ 2)⁻¹ := by
          have hinv : (t * a * t ^ 2)⁻¹ = (t ^ 2)⁻¹ * a⁻¹ * t⁻¹ := by group
          rw [hinv, ha', show t ^ 3 = t * t ^ 2 from by rw [pow_succ']]
          group
  refine isSolvable_of_metabelian _ u v g ?_ huv ?_ ?_ ?_ ?_
  · rw [Subgroup.closure_le]
    intro x hx
    have huK : u ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have hgK : g ∈ Subgroup.closure ({u, v, g} : Set G) := Subgroup.subset_closure (by simp)
    have haK : a ∈ Subgroup.closure ({u, v, g} : Set G) := by
      have : a = u * (g ^ 3)⁻¹ := by dsimp [u, g]; group
      rw [this]; exact Subgroup.mul_mem _ huK (Subgroup.inv_mem _ (Subgroup.pow_mem _ hgK 3))
    rcases hx with rfl | rfl | rfl
    · exact haK
    · rw [hb_eq]; exact Subgroup.mul_mem _ haK hgK
    · have : x = g⁻¹ := by dsimp [g, t]; simp
      rw [this]; exact Subgroup.inv_mem _ hgK
  · rw [hgu]; exact Subgroup.subset_closure (by simp)
  · rw [hgv]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  · rw [hgiu]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  · rw [hgiv]; exact Subgroup.subset_closure (by simp)

private lemma closure_triple_eq_cyc {G : Type*} [Group G] (a b c : G) :
    Subgroup.closure ({a, b, c} : Set G) = Subgroup.closure ({b, c, a} : Set G) := by
  congr 1; ext x; simp [or_comm, or_left_comm]

private lemma closure_triple_eq_inv {G : Type*} [Group G] (a b c : G) :
    Subgroup.closure ({a, b, c} : Set G) = Subgroup.closure ({c⁻¹, b⁻¹, a⁻¹} : Set G) := by
  apply le_antisymm <;> rw [Subgroup.closure_le] <;> intro x hx <;> rcases hx with rfl | rfl | rfl
  · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (by simp))
  · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (by simp))
  · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (by simp))
  · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))

private lemma prod_cyc {G : Type*} [Group G] {a b c : G} (h : a * b * c = 1) :
    b * c * a = 1 := by
  calc b * c * a = a⁻¹ * (a * b * c) * a := by group
    _ = 1 := by rw [h, mul_one, inv_mul_cancel]

private lemma prod_inv {G : Type*} [Group G] {a b c : G} (h : a * b * c = 1) :
    c⁻¹ * b⁻¹ * a⁻¹ = 1 := by
  calc c⁻¹ * b⁻¹ * a⁻¹ = (a * b * c)⁻¹ := by group
    _ = 1 := by rw [h, inv_one]

private lemma solvable_triple_any {G : Type*} [Group G] (a b c : G)
    (hprod : a * b * c = 1)
    (ha2 : 2 ≤ orderOf a) (ha6 : orderOf a ≤ 6)
    (hb2 : 2 ≤ orderOf b) (hb6 : orderOf b ≤ 6)
    (hc2 : 2 ≤ orderOf c) (hc6 : orderOf c ≤ 6)
    (hsum : (420 - 420 / orderOf a) + (420 - 420 / orderOf b) + (420 - 420 / orderOf c) = 840) :
    Group.IsSolvable (Subgroup.closure ({a, b, c} : Set G)) := by
  have ha_pow : a ^ orderOf a = 1 := pow_orderOf_eq_one a
  have hb_pow : b ^ orderOf b = 1 := pow_orderOf_eq_one b
  have hc_pow : c ^ orderOf c = 1 := pow_orderOf_eq_one c
  have hcases :
      (orderOf a = 3 ∧ orderOf b = 3 ∧ orderOf c = 3) ∨
      (orderOf a = 2 ∧ orderOf b = 4 ∧ orderOf c = 4) ∨
      (orderOf a = 4 ∧ orderOf b = 2 ∧ orderOf c = 4) ∨
      (orderOf a = 4 ∧ orderOf b = 4 ∧ orderOf c = 2) ∨
      (orderOf a = 2 ∧ orderOf b = 3 ∧ orderOf c = 6) ∨
      (orderOf a = 3 ∧ orderOf b = 6 ∧ orderOf c = 2) ∨
      (orderOf a = 6 ∧ orderOf b = 2 ∧ orderOf c = 3) ∨
      (orderOf a = 6 ∧ orderOf b = 3 ∧ orderOf c = 2) ∨
      (orderOf a = 3 ∧ orderOf b = 2 ∧ orderOf c = 6) ∨
      (orderOf a = 2 ∧ orderOf b = 6 ∧ orderOf c = 3) := by
    generalize orderOf a = da at ha2 ha6 hsum
    generalize orderOf b = db at hb2 hb6 hsum
    generalize orderOf c = dc at hc2 hc6 hsum
    interval_cases da <;> interval_cases db <;> interval_cases dc <;> simp_all
  rcases hcases with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    exact solvable_333 a b c ha_pow hb_pow hc_pow hprod
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    exact solvable_244 a b c ha_pow hb_pow hc_pow hprod
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    rw [closure_triple_eq_cyc a b c]
    exact solvable_244 b c a hb_pow hc_pow ha_pow (prod_cyc hprod)
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    rw [closure_triple_eq_cyc a b c, closure_triple_eq_cyc b c a]
    exact solvable_244 c a b hc_pow ha_pow hb_pow (prod_cyc (prod_cyc hprod))
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    exact solvable_236 a b c ha_pow hb_pow hc_pow hprod
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    rw [closure_triple_eq_cyc a b c, closure_triple_eq_cyc b c a]
    exact solvable_236 c a b hc_pow ha_pow hb_pow (prod_cyc (prod_cyc hprod))
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    rw [closure_triple_eq_cyc a b c]
    exact solvable_236 b c a hb_pow hc_pow ha_pow (prod_cyc hprod)
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    rw [closure_triple_eq_inv a b c]
    exact solvable_236 c⁻¹ b⁻¹ a⁻¹ (by rw [inv_pow, hc_pow, inv_one])
      (by rw [inv_pow, hb_pow, inv_one]) (by rw [inv_pow, ha_pow, inv_one]) (prod_inv hprod)
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    rw [closure_triple_eq_inv a b c, closure_triple_eq_cyc c⁻¹ b⁻¹ a⁻¹]
    exact solvable_236 b⁻¹ a⁻¹ c⁻¹ (by rw [inv_pow, hb_pow, inv_one])
      (by rw [inv_pow, ha_pow, inv_one]) (by rw [inv_pow, hc_pow, inv_one])
      (prod_cyc (prod_inv hprod))
  · rw [h1] at ha_pow; rw [h2] at hb_pow; rw [h3] at hc_pow
    rw [closure_triple_eq_inv a b c, closure_triple_eq_cyc c⁻¹ b⁻¹ a⁻¹,
      closure_triple_eq_cyc b⁻¹ a⁻¹ c⁻¹]
    exact solvable_236 a⁻¹ c⁻¹ b⁻¹ (by rw [inv_pow, ha_pow, inv_one])
      (by rw [inv_pow, hc_pow, inv_one]) (by rw [inv_pow, hb_pow, inv_one])
      (prod_cyc (prod_cyc (prod_inv hprod)))

end OMA.P_wp_journal_of_algebra_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_journal_of_algebra_R1_H2_R1.H1 := by
  intro G _ _ r hr3 hr4 x hne hprod hle hsum
  have hge2 : ∀ i : Fin r, 2 ≤ orderOf (x i) := by
    intro i
    have hpos : 0 < orderOf (x i) := orderOf_pos (x i)
    have hne1 : orderOf (x i) ≠ 1 := mt orderOf_eq_one_iff.mp (hne i)
    omega
  have hr_cases : r = 3 ∨ r = 4 := by omega
  rcases hr_cases with rfl | rfl
  · have hrange : Set.range x = ({x 0, x 1, x 2} : Set G) := by
      ext g
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hp3 : x 0 * x 1 * x 2 = 1 := by
      simpa [List.ofFn_succ, mul_assoc] using hprod
    have hs3 : (420 - 420 / orderOf (x 0)) + (420 - 420 / orderOf (x 1)) +
        (420 - 420 / orderOf (x 2)) = 840 := by
      simpa [Fin.sum_univ_three] using hsum
    rw [hrange]
    exact OMA.P_wp_journal_of_algebra_R1_H2_R1_H1.solvable_triple_any
      (x 0) (x 1) (x 2) hp3
      (hge2 0) (hle 0) (hge2 1) (hle 1) (hge2 2) (hle 2) hs3
  · have hrange : Set.range x = ({x 0, x 1, x 2, x 3} : Set G) := by
      ext g
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hp4 : x 0 * x 1 * x 2 * x 3 = 1 := by
      simpa [List.ofFn_succ, mul_assoc] using hprod
    have hs4 : (420 - 420 / orderOf (x 0)) + (420 - 420 / orderOf (x 1)) +
        (420 - 420 / orderOf (x 2)) + (420 - 420 / orderOf (x 3)) = 840 := by
      simpa [Fin.sum_univ_four] using hsum
    have hterm : ∀ d : ℕ, 2 ≤ d → d ≤ 6 →
        210 ≤ 420 - 420 / d ∧ (420 - 420 / d = 210 → d = 2) := by
      intro d h2 h6; interval_cases d <;> decide
    have t0 := hterm _ (hge2 0) (hle 0)
    have t1 := hterm _ (hge2 1) (hle 1)
    have t2 := hterm _ (hge2 2) (hle 2)
    have t3 := hterm _ (hge2 3) (hle 3)
    have h0 : orderOf (x 0) = 2 := t0.2 (by omega)
    have h1 : orderOf (x 1) = 2 := t1.2 (by omega)
    have h2 : orderOf (x 2) = 2 := t2.2 (by omega)
    have h3 : orderOf (x 3) = 2 := t3.2 (by omega)
    rw [hrange]
    exact OMA.P_wp_journal_of_algebra_R1_H2_R1_H1.solvable_2222
      (x 0) (x 1) (x 2) (x 3)
      (h0 ▸ pow_orderOf_eq_one (x 0))
      (h1 ▸ pow_orderOf_eq_one (x 1))
      (h2 ▸ pow_orderOf_eq_one (x 2))
      (h3 ▸ pow_orderOf_eq_one (x 3))
      hp4
