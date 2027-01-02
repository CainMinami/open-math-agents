import OMAStatements.S_mo_430232_c2

namespace KleeneApplication

open Computability OMA.S_mo_430232_c2

variable {α Q : Type}

private def Expressible (L : Language α) : Prop :=
  ∃ r : RegularExpression α, r.matches' = L

private theorem eAdd {L K : Language α} : Expressible L → Expressible K → Expressible (L + K)
  | ⟨r, h⟩, ⟨s, g⟩ => ⟨r + s, h ▸ g ▸ rfl⟩

private theorem eMul {L K : Language α} : Expressible L → Expressible K → Expressible (L * K)
  | ⟨r, h⟩, ⟨s, g⟩ => ⟨r * s, h ▸ g ▸ rfl⟩

private theorem inSum {ι : Type*} (s : Finset ι) (f : ι → Language α) (w : List α) :
    w ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, w ∈ f i := by
  induction s using Finset.cons_induction <;> simp [*, -add_eq_sup, Language.mem_add]

/- 每次消去一个未知语言。系数都不含空词，因此可用 Arden 引理求解自环。 -/
private theorem eliminate (X : Q → Language α) (s : Finset Q)
    (A : Q → Q → Language α) (B : Q → Language α)
    (ha : ∀ i j, Expressible (A i j)) (hb : ∀ i, Expressible (B i))
    (hp : ∀ i j, [] ∉ A i j)
    (eqn : ∀ i, X i = (∑ j ∈ s, A i j * X j) + B i) :
    ∀ i, Expressible (X i) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty => exact fun i => by simpa [eqn i] using hb i
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk, add_assoc] at eqn
    have loop := (Language.self_eq_mul_add_iff (hp k k)).mp (eqn k)
    let C := fun i => A i k * (A k k)∗
    have hc (i) : Expressible (C i) :=
      eMul (ha i k) (let ⟨r, h⟩ := ha k k; ⟨r.star, h ▸ rfl⟩)
    refine ih (fun i j => C i * A k j + A i j) (fun i => C i * B k + B i)
      (fun i j => eAdd (eMul (hc i) (ha k j)) (ha i j))
      (fun i => eAdd (eMul (hc i) (hb k)) (hb i))
      (fun i j => by simp [C, -add_eq_sup, Language.mem_add, Language.mem_mul, hp]) fun i => ?_
    rw [eqn i, loop]
    simp only [C, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
    abel

private theorem toRegex [Finite α] [Finite Q] (D : DFA α Q) : Expressible D.accepts := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite Q
  let A := fun i j => ∑ a with D.step i a = j, ({[a]} : Language α)
  let B := fun i => if i ∈ D.accept then (1 : Language α) else 0
  have edge (i j w) : w ∈ A i j ↔ ∃ a, D.step i a = j ∧ w = [a] := by
    simp [A, inSum]; rfl
  refine eliminate D.acceptsFrom Finset.univ A B
    (fun i j => Finset.sum_induction _ _ (fun _ _ => eAdd) ⟨0, rfl⟩ fun a _ => ⟨.char a, rfl⟩)
    (fun i => by unfold B; split; exacts [⟨1, rfl⟩, ⟨0, rfl⟩])
    (fun i j => by simp [edge]) (fun i => ?_) D.start
  ext w
  rw [Language.mem_add, inSum]
  rcases w with _ | ⟨a, w⟩
  · simp only [Language.mem_mul, edge, List.append_eq_nil_iff]
    by_cases hi : i ∈ D.accept <;> simp [B, hi, DFA.mem_acceptsFrom]
  · have hn : a :: w ∉ B i := by unfold B; split <;> simp
    simp [Language.mem_mul, edge, hn, DFA.mem_acceptsFrom]

/- 反向构造。正则语言的左商都落在一个有限语言族的并闭包里。 -/
private theorem regular [Finite α] (r : RegularExpression α) : r.matches'.IsRegular := by
  classical
  have hd (r : RegularExpression α) (a) : r.matches'.leftQuotient [a] = (r.deriv a).matches' :=
    Language.ext fun w => (r.rmatch_iff_matches' (a :: w)).symm.trans
      ((r.deriv a).rmatch_iff_matches' w)
  have dm (P R : Language α) (a w) :
      a :: w ∈ P * R ↔ w ∈ P.leftQuotient [a] * R ∨ [] ∈ P ∧ a :: w ∈ R := by
    simp only [Language.mem_mul, List.append_eq_cons_iff]
    constructor
    · rintro ⟨u, hu, v, hv, ⟨rfl, rfl⟩ | ⟨u', rfl, rfl⟩⟩
      exacts [.inr ⟨hu, hv⟩, .inl ⟨u', hu, v, hv, rfl⟩]
    · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨h, g⟩)
      exacts [⟨_, hu, v, hv, .inr ⟨u, rfl, rfl⟩⟩, ⟨_, h, _, g, .inl ⟨rfl, rfl⟩⟩]
  have closed {S : Set (Language α)} (d : ∀ K ∈ S, ∀ a, K.leftQuotient [a] ∈ supClosure S)
      (a) : ∀ K ∈ supClosure S, K.leftQuotient [a] ∈ supClosure S :=
    supClosure_min (t := {K : Language α | K.leftQuotient [a] ∈ supClosure S}) (fun K h => d K h a)
      fun _ h _ g => supClosed_supClosure h g
  have mul {S U : Set (Language α)} {R : Language α} (h : ∀ P ∈ S, P * R ∈ U)
      (d : ∀ K ∈ S, ∀ a, K.leftQuotient [a] ∈ supClosure S) :
      (∀ K ∈ supClosure S, K * R ∈ supClosure U) ∧
      ((∀ a, R.leftQuotient [a] ∈ supClosure U) →
        ∀ P ∈ S, ∀ a, (P * R).leftQuotient [a] ∈ supClosure U) := by
    have m : ∀ K ∈ supClosure S, K * R ∈ supClosure U :=
      supClosure_min (t := {K | K * R ∈ supClosure U}) (fun P hP => subset_supClosure (h P hP))
        fun x hx y hy => show (x + y) * R ∈ supClosure U by
          rw [add_mul]; exact supClosed_supClosure hx hy
    refine ⟨m, fun e P hP a => ?_⟩
    by_cases hp : [] ∈ P
    · rw [show (P * R).leftQuotient [a] = P.leftQuotient [a] * R + R.leftQuotient [a] from
        Language.ext fun w => (dm P R a w).trans (or_congr_right (and_iff_right hp))]
      exact supClosed_supClosure (m _ (d P hP a)) (e a)
    · rw [show (P * R).leftQuotient [a] = P.leftQuotient [a] * R from
        Language.ext fun w => (dm P R a w).trans (or_iff_left fun h => hp h.1)]
      exact m _ (d P hP a)
  obtain ⟨S, fs, hs, ds⟩ : ∃ S : Set (Language α), S.Finite ∧ r.matches' ∈ supClosure S ∧
      ∀ K ∈ S, ∀ a, K.leftQuotient [a] ∈ supClosure S := by
    induction r with
    | plus r t hr ht =>
      obtain ⟨S, fs, hs, ds⟩ := hr
      obtain ⟨T, ft, ht, dt⟩ := ht
      have i := supClosure_mono (Set.subset_union_left (s := S) (t := T))
      have j := supClosure_mono (Set.subset_union_right (s := S) (t := T))
      exact ⟨_, fs.union ft, supClosed_supClosure (i hs) (j ht),
        fun K h a => h.elim (fun h => i (ds K h a)) fun h => j (dt K h a)⟩
    | comp r t hr ht =>
      obtain ⟨S, fs, hs, ds⟩ := hr
      obtain ⟨T, ft, ht, dt⟩ := ht
      have i := supClosure_mono (Set.subset_union_right (s := (· * t.matches') '' S) (t := T))
      have m := mul (S := S) (R := t.matches') (U := (· * t.matches') '' S ∪ T)
        (fun P hP => .inl ⟨P, hP, rfl⟩) ds
      refine ⟨_, (fs.image _).union ft, m.1 _ hs, ?_⟩
      rintro K (⟨P, hP, rfl⟩ | hK) a
      exacts [m.2 (fun a => i (closed dt a _ ht)) P hP a, i (dt K hK a)]
    | star r hr =>
      obtain ⟨S, fs, hs, ds⟩ := hr
      let U := insert r.matches'∗ ((· * r.matches'∗) '' S)
      have m := mul (S := S) (U := U) (fun P hP => .inr ⟨P, hP, rfl⟩) ds
      have e (a) : r.star.matches'.leftQuotient [a] ∈ supClosure U := by
        rw [hd, RegularExpression.deriv_star, RegularExpression.matches'_mul, ← hd]
        exact m.1 _ (closed ds a _ hs)
      refine ⟨U, (fs.image _).insert _, subset_supClosure (Set.mem_insert _ _), ?_⟩
      rintro K (rfl | ⟨P, hP, rfl⟩) a
      exacts [e a, m.2 e P hP a]
    | _ =>
      refine ⟨{K : Set (List α) | K ⊆ {w | w.length ≤ 1}}, (List.finite_length_le α 1).finite_subsets,
        subset_supClosure fun w h => ?_,
        fun K hK a => subset_supClosure fun w h => Nat.le_of_succ_le (hK h)⟩
      cases h <;> simp
  have key (x) : ∀ K ∈ supClosure S, K.leftQuotient x ∈ supClosure S := by
    induction x with
    | nil => exact fun _ h => h
    | cons a x ih => exact fun K h => ih _ (closed ds a K h)
  exact .of_finite_range_leftQuotient
    (fs.supClosure.subset (Set.range_subset_iff.mpr (key · _ hs)))

variable {M F : Type} [Monoid M] [Monoid F]

private theorem rationalValues (π : FreeMonoid α →* M) (r : RegularExpression α) :
    RationalSet (π '' r.matches') := by
  induction r with
  | zero => exact .finite (Set.finite_empty.image _)
  | epsilon | char => exact .finite ((Set.finite_singleton _).image _)
  | plus r t hr ht => exact (Set.image_union π _ _).symm ▸ .union hr ht
  | comp r t hr ht => exact (Set.image_mul π).symm ▸ .product hr ht
  | star r hr =>
    have p (l : List (FreeMonoid α)) : l.prod = List.flatten l :=
      (FreeMonoid.toList_prod l).trans (congrArg _ (List.map_id _))
    let L : Set (FreeMonoid α) := r.matches'
    have e : (Submonoid.closure L : Set (FreeMonoid α)) = r.star.matches' := by
      rw [Submonoid.closure_eq_image_prod]
      exact Set.ext fun w => ⟨fun ⟨l, g, h⟩ => ⟨l, h.symm.trans (p l), g⟩,
        fun ⟨l, h, g⟩ => ⟨l, g, (p l).trans h.symm⟩⟩
    rw [← e, ← Submonoid.coe_map, MonoidHom.map_mclosure]
    exact .star hr

/- 有理运算不会引入生成元集合以外的新字母。 -/
private theorem finiteSupport {T : Set M} (h : RationalSet T) :
    ∃ N : Submonoid M, N.FG ∧ T ⊆ N := by
  induction h with
  | finite hf => exact ⟨_, (Submonoid.fg_iff _).2 ⟨_, rfl, hf⟩, Submonoid.subset_closure⟩
  | union _ _ ih ig | product _ _ ih ig =>
    obtain ⟨S, fs, hs⟩ := ih
    obtain ⟨R, fr, hr⟩ := ig
    have a := hs.trans (SetLike.coe_subset_coe.2 (le_sup_left (b := R)))
    have b := hr.trans (SetLike.coe_subset_coe.2 (le_sup_right (a := S)))
    refine ⟨S ⊔ R, fs.sup fr, ?_⟩
    first
    | exact Set.union_subset a b
    | exact Set.image2_subset_iff.2 fun x hx y hy => mul_mem (a hx) (b hy)
  | star _ ih =>
    obtain ⟨S, fs, hs⟩ := ih
    exact ⟨S, fs, Submonoid.closure_le.2 hs⟩

/-- 有限幺半群以右乘读入生成元。Kleene 定理给出整个原像语言的表达式。 -/
private theorem ofFG (fg : Monoid.FG M) [Finite F] (φ : M →* F) (T : Set F) :
    RationalSet (φ ⁻¹' T) := by
  obtain ⟨β, hf, π, onto⟩ := Monoid.fg_iff_exists_freeGroup_hom_surjective_finite.1 fg
  let D : DFA β F := ⟨fun q b => q * φ (π (.of b)), 1, T⟩
  have h : D.accepts = π ⁻¹' (φ ⁻¹' T) := by
    ext w
    change D.evalFrom 1 w ∈ T ↔ φ.comp π (.ofList w) ∈ T
    rw [← FreeMonoid.lift_restrict (φ.comp π), FreeMonoid.lift_apply, List.prod_eq_foldl,
      List.foldl_map]
    rfl
  obtain ⟨r, hr⟩ := toRegex D
  rw [← Set.image_preimage_eq (φ ⁻¹' T) onto, ← h, ← hr]
  exact rationalValues π r

end KleeneApplication

open KleeneApplication in
theorem OMA.solution : type_of% @OMA.S_mo_430232_c2.main := by
  refine ⟨fun α _ L => ⟨?_, ?_⟩, fun M _ => ⟨fun h F _ _ => ofFG h, fun h => ?_⟩⟩
  · rintro ⟨Q, _, A, rfl⟩
    exact A.toDFA_correct ▸ toRegex A.toDFA
  · rintro ⟨r, rfl⟩
    obtain ⟨Q, _, D, h⟩ := regular r
    exact ⟨Q, inferInstance, D.toNFA, D.toNFA_correct.trans h⟩
  · obtain ⟨N, hN, hs⟩ := finiteSupport (h Unit (1 : M →* Unit) Set.univ)
    exact ⟨(N.eq_top_iff'.2 fun _ => hs trivial) ▸ hN⟩
