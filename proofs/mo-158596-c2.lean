import OMAStatements.S_mo_158596_c2

noncomputable section
open OMA.S_mo_158596_c2 Filter Topology MonoidAlgebra
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]

omit [TopologicalSpace G] in
lemma act (ρ : Representation ℂ G V) (a b : G) (v : V) :
    ρ (a * b) v = ρ a (ρ b v) := by rw [map_mul]; rfl

lemma fix_conj (ρ : Representation ℂ G V) (K : OpenSubgroup G) {w : V}
    (hw : ∀ k ∈ K, ρ k w = w) (a g : G) (hg : a⁻¹*g*a ∈ K) : ρ g (ρ a w) = ρ a w := by
  rw [← act, show g*a = a*(a⁻¹*g*a) by group, act, hw _ hg]

/- 格子固定向量的 Heisenberg 平移是格子作用的共同特征向量。
逐项消去非平凡特征，避免对无限维表示使用有限维 Schur 引理。 -/
abbrev Index := F × F × F

def pt (J : Jacobi G) (p : Index) := J.h p.1 p.2.1 p.2.2

lemma weight (J : Jacobi G) (ψ : AddChar F ℂ) (ρ : Representation ℂ G V)
    (hz : ∀ t v, ρ (J.h 0 0 t) v = ψ t • v) (v : V)
    (hv : ∀ k ∈ J.K, ρ k v = v) (r s : F) (hrs : J.h r s 0 ∈ J.K) (p : Index) :
    ρ (J.h r s 0) (ρ (pt J p) v) = ψ (r*p.2.1 - s*p.1) • ρ (pt J p) v := by
  have h : J.h r s 0 * pt J p = J.h 0 0 (r*p.2.1 - s*p.1) * (pt J p * J.h r s 0) := by
    unfold pt
    rw [J.h_mul, J.h_mul, J.h_mul]
    congr 1 <;> ring
  rw [← act, h, act, hz, act, hv _ hrs]

lemma fixed_line (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) (ρ : Representation ℂ G V)
    (hz : ∀ t v, ρ (J.h 0 0 t) v = ψ t • v) (irr : HIrreducible J ρ)
    (v : V) (hne : v ≠ 0) (hv : ∀ k ∈ J.K, ρ k v = v)
    (w : V) (hw : ∀ k ∈ J.K, ρ k w = w) : w ∈ Submodule.span ℂ {v} := by
  classical
  let f := fun p : Index => ρ (pt J p) v
  let S := Submodule.span ℂ (Set.range f)
  have hS : S = ⊤ := by
    apply (irr.2 S ?_).resolve_left
    · intro h
      have h' : f (0,0,0) ∈ S := Submodule.subset_span ⟨_,rfl⟩
      rw [h] at h'
      exact hne (by simpa [f,pt,J.h_one] using h')
    · intro x y t
      change S ≤ S.comap (ρ (J.h x y t))
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,r,s⟩,rfl⟩
      change ρ (J.h x y t) (ρ (J.h u r s) v) ∈ S
      rw [← act, J.h_mul]
      exact Submodule.subset_span ⟨(x+u,y+r,t+s+(x*r-y*u)/2),rfl⟩
  have hmem : w ∈ S := by rw [hS]; exact Submodule.mem_top
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  suffices aux : ∀ (s : Finset Index) (d : Index → ℂ) (x : V),
      (∀ k ∈ J.K, ρ k x = x) → ∑ p ∈ s, d p • f p = x → x ∈ Submodule.span ℂ {v} from
    aux c.support c w hw hc
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro d x _ h
    rw [← h, Finset.sum_empty]
    exact Submodule.zero_mem _
  | @insert p s hp ih =>
    intro d x hx h
    rw [Finset.sum_insert hp] at h
    by_cases hi : ‖p.1‖ ≤ 1 ∧ ‖p.2.1‖ ≤ 1
    · have e : f p = ψ p.2.2 • v := by
        have hk := hv _ ((J.lattice p.1 p.2.1 0).mpr ⟨hi.1, hi.2, by simp⟩)
        have eq : pt J p = J.h 0 0 p.2.2 * J.h p.1 p.2.1 0 := by simp [pt,J.h_mul]
        unfold f
        rw [eq, act, hk, hz]
      rw [e,smul_smul] at h
      let a := d p * ψ p.2.2
      have ht : x - a • v ∈ Submodule.span ℂ {v} := by
        apply ih d
        · intro k hk
          rw [map_sub,map_smul,hx k hk,hv k hk]
        · exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
      have hh := Submodule.add_mem _ ht (Submodule.smul_mem _ a (Submodule.subset_span (by simp : v ∈ ({v} : Set V))))
      rwa [sub_add_cancel] at hh
    · obtain ⟨r,t,hr,hn⟩ : ∃ r t, J.h r t 0 ∈ J.K ∧ ψ (r*p.2.1-t*p.1) ≠ 1 := by
        by_cases hy : ‖p.2.1‖ ≤ 1
        · exact ⟨0,-1, by simp [J.lattice], by simpa [cond] using (show ¬ ‖p.1‖ ≤ 1 from fun h => hi ⟨h,hy⟩)⟩
        · exact ⟨1,0, by simp [J.lattice], by simpa [cond] using hy⟩
      let χ := fun q : Index => ψ (r*q.2.1-t*q.1)
      let L := ρ (J.h r t 0) - χ p • (LinearMap.id : V →ₗ[ℂ] V)
      have eq (q : Index) : L (d q • f q) = (d q * (χ q - χ p)) • f q := by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          mul_smul,sub_smul]
        exact congrArg (fun z => d q • (z - χ p • f q)) (weight J ψ ρ hz v hv r t hr q)
      have e := congrArg L h
      rw [map_add,eq,sub_self,mul_zero,zero_smul,zero_add,map_sum] at e
      have ex : L x = (1 - χ p) • x := by
        simp only [L,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,hx _ hr,
          sub_smul,one_smul]
      have hm : (1 - χ p) • x ∈ Submodule.span ℂ {v} := by
        apply ih (fun q => d q * (χ q - χ p))
        · intro k hk
          rw [map_smul,hx k hk]
        · exact (Finset.sum_congr rfl fun q _ => (eq q).symm).trans (e.trans ex)
      have hh := Submodule.smul_mem _ (1 - χ p)⁻¹ hm
      rwa [inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hn))] at hh

lemma reducible (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) (ρ : Representation ℂ G V)
    (hz : ∀ t v, ρ (J.h 0 0 t) v = ψ t • v) (v : V) (hne : v ≠ 0)
    (hv : ∀ k ∈ J.K, ρ k v = v) (ht : ∑ i ∈ Finset.range 5, ρ (J.a^i) v = 0) :
    ¬ HIrreducible J ρ := by
  intro irr
  have line := fixed_line J ψ cond ρ hz irr v hne hv
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (line _ fun k hk => fix_conj ρ J.K hv J.a k (J.a_normalizes k hk))
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp
    (line _ fun k hk => fix_conj ρ J.K hv J.b k (J.b_normalizes k hk))
  have dn : d ≠ 0 := by
    intro h
    rw [h,zero_smul] at hd
    exact hne ((ρ.apply_bijective J.b).injective (hd.symm.trans (map_zero _).symm))
  have h4 : ρ (J.a^4) v = ρ J.a v := by
    apply smul_right_injective V dn
    calc
      _ = ρ (J.a^4 * J.b) v := by rw [act,← hd,map_smul]
      _ = _ := by rw [← J.conjugacy,act,← hc,map_smul,← hd,smul_comm]
  have h2 : ρ J.a (ρ J.a v) = v := by
    rw [← h4, ← act, ← pow_succ']
    exact hv _ J.level_pow
  have ha : ρ J.a v = v := by
    rw [← h4]
    simp [pow_succ', h2]
  simp [map_pow, Module.End.pow_apply, Function.iterate_fixed ha] at ht
  rw [← Nat.cast_smul_eq_nsmul ℂ] at ht
  exact hne ((smul_eq_zero.mp ht).resolve_left (by norm_num))

/- 在右正则表示内，先把 ψ 延至 KZ，再对双覆盖核取负号分量。 -/
def reg (G : Type) [Group G] : Representation ℂ G (G → ℂ) where
  toFun a :=
    { toFun := fun f x => f (x*a)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f x; change f (x*1) = f x; rw [mul_one]
  map_mul' a b := by ext f x; change f (x*(a*b)) = f (x*a*b); rw [mul_assoc]

def seed (J : Jacobi G) (ψ : AddChar F ℂ) : G → ℂ :=
  Function.extend (fun p : J.K × F => p.1 * J.h 0 0 p.2) (fun p => ψ p.2) 0

lemma zadd (J : Jacobi G) (t s : F) :
    J.h 0 0 t * J.h 0 0 s = J.h 0 0 (t+s) := by simp [J.h_mul]

lemma seed_on (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) {k : G} (hk : k ∈ J.K) (t : F) :
    seed J ψ (k * J.h 0 0 t) = ψ t := by
  unfold seed
  refine Function.FactorsThrough.extend_apply (fun p q e => ?_) _ ((⟨k,hk⟩ : J.K), t)
  have he : J.h 0 0 (p.2 - q.2) = (p.1:G)⁻¹ * q.1 := by
    rw [eq_inv_mul_iff_mul_eq, sub_eq_add_neg, ← zadd, ← mul_assoc, e, mul_assoc, zadd,
      add_neg_cancel, J.h_one, mul_one]
  have h := ((J.lattice _ _ _).mp (he ▸ J.K.mul_mem (J.K.inv_mem p.1.2) q.1.2 :
    J.h 0 0 (p.2 - q.2) ∈ J.K)).2.2
  rw [← sub_add_cancel p.2 q.2, AddChar.map_add_eq_mul, (cond _).mpr h, one_mul]

lemma seed_mul (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) {k : G} (hk : k ∈ J.K) (s : F) :
    reg G (k * J.h 0 0 s) (seed J ψ) = ψ s • seed J ψ := by
  funext g
  change seed J ψ (g * (k * J.h 0 0 s)) = ψ s * seed J ψ g
  have on (l t) : l * J.h 0 0 t * (k * J.h 0 0 s) = l * k * J.h 0 0 (t+s) := by
    rw [mul_assoc l, ← mul_assoc _ k, J.central, mul_assoc k, zadd, mul_assoc]
  by_cases h : ∃ p : J.K × F, p.1 * J.h 0 0 p.2 = g
  · obtain ⟨⟨l,t⟩,rfl⟩ := h
    rw [on, seed_on J ψ cond (mul_mem l.2 hk), seed_on J ψ cond l.2, add_comm, AddChar.map_add_eq_mul]
  · unfold seed
    rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_zero, Function.extend_apply']
    · rfl
    rintro ⟨⟨l,t⟩,e⟩
    refine h ⟨(⟨l*k⁻¹, mul_mem l.2 (inv_mem hk)⟩, t-s), mul_right_cancel (b := k * J.h 0 0 s) ?_⟩
    rw [on, inv_mul_cancel_right, sub_add_cancel, ← e]

lemma seed_at (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) :
    seed J ψ 1 = 1 ∧ seed J ψ J.ε = 0 ∧ seed J ψ J.a = 0 ∧ seed J ψ (J.a*J.ε) = 0 := by
  have off (g : G) (hg : J.π g = J.π J.a) : seed J ψ g = 0 := by
    apply Function.extend_apply'
    rintro ⟨⟨k,t⟩,rfl⟩
    have h := J.level k k.2
    simp [J.h_proj] at hg
    simp [hg, J.unipotent] at h
  have he : J.π J.ε = 1 := (J.kernel _ J.eps_mem).mpr (Or.inr rfl)
  refine ⟨?_, ?_, off _ rfl, off _ (by rw [map_mul,he,mul_one])⟩
  · simpa [J.h_one] using seed_on J ψ cond J.K.one_mem 0
  · apply Function.extend_apply'
    rintro ⟨⟨k,t⟩,e⟩
    apply J.separated (-t)
    rw [← e, mul_assoc, zadd, add_neg_cancel, J.h_one, mul_one]
    exact k.2

theorem OMA.solution : type_of% @OMA.S_mo_158596_c2.main := by
  intro G _ _ _ J ψ _ _ cond
  let ρ := reg G
  let f := seed J ψ
  let u := f - ρ J.ε f
  have uk : ∀ k ∈ J.K, ρ k u = u := by
    intro k hk
    have h : ρ k f = f := by simpa [J.h_one] using seed_mul J ψ cond hk 0
    unfold u
    rw [map_sub,h,← act,← J.eps_comm,act,h]
  have uz : ∀ t, ρ (J.h 0 0 t) u = ψ t • u := by
    intro t
    have h : ρ (J.h 0 0 t) f = ψ t • f := by simpa using seed_mul J ψ cond J.K.one_mem t
    unfold u
    rw [map_sub,h,← act,J.central,act,h,map_smul,smul_sub]
  have ue : ρ J.ε u = -u := by
    unfold u
    rw [map_sub,← act,J.eps_sq,map_one]
    exact (neg_sub _ _).symm
  let w := u - ρ J.a u
  have hw : w ≠ 0 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := seed_at J ψ cond
    intro h
    have he := congrFun h 1
    change seed J ψ 1 - seed J ψ (1*J.ε) -
      (seed J ψ (1*J.a) - seed J ψ (1*J.a*J.ε)) = 0 at he
    simp [h₁,h₂,h₃,h₄] at he
  have wk : ∀ k ∈ J.K, ρ k w = w := by
    intro k hk
    unfold w
    rw [map_sub,uk k hk,fix_conj ρ J.K uk J.a k (J.a_normalizes k hk)]
  have wz : ∀ t, ρ (J.h 0 0 t) w = ψ t • w := by
    intro t
    unfold w
    rw [map_sub,uz,← act,J.central,act,uz,map_smul,← smul_sub]
  have we : ρ J.ε w = -w := by
    unfold w
    rw [map_sub,ue,← act,J.eps_comm,act,ue,map_neg]
    abel
  obtain ⟨N, hN, hI⟩ := Ideal.exists_le_maximal (Ideal.torsionOf ℂ[G] ρ.asModule w)
    (mt (Ideal.torsionOf_eq_top_iff _ _).mp hw)
  have key (x y : ℂ[G]) (h : ρ.asAlgebraHom x w = ρ.asAlgebraHom y w) : N.mkQ x = N.mkQ y :=
    (Submodule.Quotient.eq N).mpr (hI (show ρ.asAlgebraHom (x-y) w = 0 by
      simp [h]))
  let σ := Representation.ofModule' (k := ℂ) (G := G) (ℂ[G] ⧸ N)
  have cen (z : G) (hc : ∀ g, z * g = g * z) (c : ℂ) (h : ρ z w = c • w) (x) : σ z x = c • x := by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    change N.mkQ (of ℂ G z * y) = N.mkQ (c • y)
    apply key
    rw [(of_commute hc y).eq]
    simp [h]
  have zc (t) := cen _ (J.central · t) _ (wz t)
  have : IsSimpleModule ℂ[G] (ℂ[G] ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN.out
  refine ⟨_, _, _, σ, fun x => ?_, (Representation.irreducible_iff_isSimpleModule_asModule σ).mpr <|
    IsSimpleModule.congr (show σ.asModule ≃ₗ[ℂ[G]] ℂ[G] ⧸ N from { σ.asModuleEquiv with
      map_smul' := fun r m => congr($((MonoidAlgebra.lift ℂ _ G).apply_symm_apply
        (Algebra.lsmul ℂ ℂ _)) r m) }), zc, fun x => ?_,
    reducible J ψ cond σ zc (N.mkQ 1) (fun h => (Ideal.ne_top_iff_one N).mp hN.ne_top
      ((Submodule.Quotient.mk_eq_zero N).mp h)) (fun k hk => key (of ℂ G k * 1) 1 (by simp [wk k hk])) ?_⟩
  · obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    induction y using MonoidAlgebra.induction_on with
    | of a =>
      filter_upwards [(J.K.isOpen.preimage (show Continuous (a⁻¹ * · * a) by fun_prop)).mem_nhds
        (by simp : (1:G) ∈ _)] with g hg
      exact key (of ℂ G g * of ℂ G a) _ (by simp [fix_conj ρ J.K wk a g hg])
    | add x y hx hy =>
      filter_upwards [hx,hy] with g h₁ h₂
      rw [map_add, map_add, h₁, h₂]
    | smul c x hx =>
      filter_upwards [hx] with g hg
      rw [N.mkQ.map_smul_of_tower, map_smul, hg]
  · exact (cen _ J.eps_comm (-1) (by simpa using we) x).trans (neg_one_smul _ _)
  · show ∑ i ∈ Finset.range 5, N.mkQ (of ℂ G (J.a^i) * 1) = 0
    rw [← map_sum, ← map_zero N.mkQ]
    apply key
    simpa [w, ← map_pow, uk _ J.level_pow] using congr($(geom_sum_mul_neg (ρ J.a) 5) u)

end
