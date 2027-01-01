import OMAStatements.S_mo_158596_c2

open OMA.S_mo_158596_c2
open Filter Topology
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace Counter
noncomputable section

variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]

def Stable (ρ : Representation ℂ G V) (S : Submodule ℂ V) :=
  ∀ g, S ≤ S.comap (ρ g)

omit [TopologicalSpace G] in
lemma act (ρ : Representation ℂ G V) (a b : G) (v : V) :
    ρ (a * b) v = ρ a (ρ b v) := by rw [map_mul]; rfl

omit [TopologicalSpace G] in
lemma orbit (ρ : Representation ℂ G V) (w : V) :
    Stable ρ (Submodule.span ℂ (Set.range fun g => ρ g w)) := by
  intro g
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  change ρ g (ρ a w) ∈ Submodule.span ℂ (Set.range fun b => ρ b w)
  exact Submodule.subset_span ⟨g*a, act ρ g a w⟩

omit [TopologicalSpace G] in
lemma simpleQuot (ρ : Representation ℂ G V) (w : V) (hw : w ≠ 0)
    (cyc : ∀ S : Submodule ℂ V, Stable ρ S → w ∈ S → S = ⊤) :
    ∃ N : Submodule ℂ V, ∃ hN : Stable ρ N, w ∉ N ∧ (ρ.quotient N hN).IsIrreducible := by
  let P := {S : Submodule ℂ V | Stable ρ S ∧ w ∉ S}
  have h0 : (⊥ : Submodule ℂ V) ∈ P := ⟨fun _ => bot_le, by simpa using hw⟩
  have chain : ∀ c ⊆ P, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ P, ∀ z ∈ c, z ≤ u := by
    intro c hc hd y hy
    refine ⟨sSup c, ⟨?_, ?_⟩, fun _ hz => le_sSup hz⟩
    · intro g v hv
      obtain ⟨S,hS,hs⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ hd.directedOn).mp hv
      exact le_sSup hS (show ρ g v ∈ S from (hc hS).1 g hs)
    · intro h
      obtain ⟨S,hS,hs⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ hd.directedOn).mp h
      exact (hc hS).2 hs
  obtain ⟨N, -, ⟨hN,hn⟩, maxN⟩ := zorn_le_nonempty₀ P chain ⊥ h0
  refine ⟨N,hN,hn, (isSimpleOrder_iff _).mpr ⟨?_, ?_⟩⟩
  · refine ⟨⊥, ⊤, fun h => hn ((Submodule.Quotient.mk_eq_zero N).mp ?_)⟩
    have h' := congrArg Subrepresentation.toSubmodule h
    change (⊥ : Submodule ℂ (V ⧸ N)) = ⊤ at h'
    change N.mkQ w ∈ (⊥ : Submodule ℂ (V ⧸ N))
    rw [h']
    exact Submodule.mem_top
  · intro T
    let S := T.toSubmodule.comap N.mkQ
    have hs : Stable ρ S := fun g _ hv => T.apply_mem_toSubmodule g hv
    have hle : N ≤ S := by
      intro x hx
      change Submodule.Quotient.mk x ∈ T.toSubmodule
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hx]
      exact T.toSubmodule.zero_mem
    by_cases h : w ∈ S
    · right
      apply Subrepresentation.toSubmodule_injective
      apply Submodule.comap_injective_of_surjective N.mkQ_surjective
      exact (cyc S hs h).trans (Submodule.comap_top N.mkQ).symm
    · left
      apply Subrepresentation.toSubmodule_injective
      apply Submodule.comap_injective_of_surjective N.mkQ_surjective
      change S = Submodule.comap N.mkQ ⊥
      rw [Submodule.comap_bot, Submodule.ker_mkQ]
      exact le_antisymm (maxN (show S ∈ P from ⟨hs,h⟩) hle) hle

lemma fix_normal (ρ : Representation ℂ G V) (K : OpenSubgroup G) {w : V}
    (hw : ∀ k ∈ K, ρ k w = w) (a : G) (ha : ∀ k ∈ K, a⁻¹*k*a ∈ K) :
    ∀ k ∈ K, ρ k (ρ a w) = ρ a w := by
  intro k hk
  calc
    _ = ρ (a * (a⁻¹*k*a)) w := by rw [← act]; congr 1; group
    _ = _ := by rw [act, hw _ (ha k hk)]

/- 由 K 不变向量生成循环表示并取单商。中心作用及有限和关系随商映射下降。 -/
def TraceZero (ρ : Representation ℂ G V) (a : G) (v : V) :=
  ρ (a^4) v + ρ (a^3) v + ρ (a^2) v + ρ a v + v = 0

lemma descend [IsTopologicalGroup G] (J : Jacobi G) (ψ : AddChar F ℂ)
    (ρ : Representation ℂ G V) (w : V) (hw : w ≠ 0)
    (hk : ∀ k ∈ J.K, ρ k w = w) (hz : ∀ t, ρ (J.h 0 0 t) w = ψ t • w)
    (he : ρ J.ε w = -w) (ht : TraceZero ρ J.a w) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (σ : Representation ℂ G U),
      Smooth σ ∧ σ.IsIrreducible ∧ (∀ t v, σ (J.h 0 0 t) v = ψ t • v) ∧
      (∀ v, σ J.ε v = -v) ∧ ∃ v, v ≠ 0 ∧ (∀ k ∈ J.K, σ k v = v) ∧ TraceZero σ J.a v := by
  let S := Submodule.span ℂ (Set.range fun g => ρ g w)
  let τ := ρ.subrepresentation S (orbit ρ w)
  let u : S := ⟨w, Submodule.subset_span ⟨1, by simp⟩⟩
  have cyc : ∀ T : Submodule ℂ S, Stable τ T → u ∈ T → T = ⊤ := by
    intro T hT hu
    have h : S ≤ T.map S.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact ⟨τ g u, hT g hu, rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,hxy⟩ := h x.property
    exact (show y = x from Subtype.ext hxy) ▸ hy
  obtain ⟨N, hN, hn, hirr⟩ := simpleQuot τ u (fun h => hw (congrArg Subtype.val h)) cyc
  let σ := τ.quotient N hN
  refine ⟨S ⧸ N, inferInstance, inferInstance, σ, ?_, hirr, ?_, ?_, N.mkQ u,
    fun h => hn ((Submodule.Quotient.mk_eq_zero N).mp h), ?_, ?_⟩
  · rintro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    suffices h : ∀ᶠ g in 𝓝 (1:G), ρ g y.val = y.val by
      filter_upwards [h] with g hg
      exact congrArg N.mkQ (show τ g y = y from Subtype.ext hg)
    have hy := y.property
    generalize y.val = z at hy ⊢
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      have hc : Continuous (fun g : G => a⁻¹*g*a) := by fun_prop
      have h := (hc.tendsto 1).eventually (J.K.isOpen.eventually_mem
        (show a⁻¹*(1:G)*a ∈ J.K by simp))
      filter_upwards [h] with g hg
      rw [← act, show g*a = a*(a⁻¹*g*a) by group, act, hk _ hg]
    | zero => simp
    | add x y _ _ hx hy => filter_upwards [hx,hy] with g h₁ h₂; rw [map_add,h₁,h₂]
    | smul c x _ hx => filter_upwards [hx] with g hg; rw [map_smul,hg]
  · intro t x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    rw [← map_smul]
    apply congrArg N.mkQ
    apply Subtype.ext
    change ρ (J.h 0 0 t) y.val = ψ t • y.val
    have hy := y.property
    generalize y.val = z at hy ⊢
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      rw [← act, J.central, act, hz, map_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,hx,hy,smul_add]
    | smul c x _ hx => rw [map_smul,hx,smul_comm]
  · intro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    rw [← map_neg]
    apply congrArg N.mkQ
    apply Subtype.ext
    change ρ J.ε y.val = -y.val
    have hy := y.property
    generalize y.val = z at hy ⊢
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      rw [← act, J.eps_comm, act, he, map_neg]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,hx,hy,neg_add]
    | smul c x _ hx => rw [map_smul,hx,smul_neg]
  · intro k h
    exact congrArg N.mkQ (show τ k u = u from Subtype.ext (hk k h))
  · have h : τ (J.a^4) u + τ (J.a^3) u + τ (J.a^2) u + τ J.a u + u = 0 :=
      Subtype.ext ht
    have hh := congrArg N.mkQ h
    simp only [map_add, map_zero] at hh
    exact hh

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
    (hv : ∀ k ∈ J.K, ρ k v = v) (ht : TraceZero ρ J.a v) : ¬ HIrreducible J ρ := by
  intro irr
  have line := fixed_line J ψ cond ρ hz irr v hne hv
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (line _ (fix_normal ρ J.K hv J.a J.a_normalizes))
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp
    (line _ (fix_normal ρ J.K hv J.b J.b_normalizes))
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
    have e := hv _ J.level_pow
    rw [pow_succ',act,h4] at e
    exact e
  have ha : ρ J.a v = v := by
    rw [← h4, show J.a^4 = J.a*(J.a*(J.a*J.a)) by simp [pow_succ'], act,act,act,h2,h2]
  have pow (n : ℕ) : ρ (J.a ^ n) v = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',act,ih,ha]
  unfold TraceZero at ht
  rw [pow,pow,pow,ha] at ht
  have h : (5:ℂ) • v = 0 := by
    convert ht using 1
    module
  exact hne ((smul_eq_zero.mp h).resolve_left (by norm_num))

/- 在右正则表示内，先把 ψ 延至 KZ，再对双覆盖核取负号分量。 -/
def reg (G : Type) [Group G] : Representation ℂ G (G → ℂ) where
  toFun a :=
    { toFun := fun f x => f (x*a)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f x; change f (x*1) = f x; rw [mul_one]
  map_mul' a b := by ext f x; change f (x*(a*b)) = f (x*a*b); rw [mul_assoc]

def coset (J : Jacobi G) (g : G) (t : F) := ∃ k ∈ J.K, g = k * J.h 0 0 t

open Classical in
def seed (J : Jacobi G) (ψ : AddChar F ℂ) (g : G) : ℂ :=
  if h : ∃ t, coset J g t then ψ h.choose else 0

lemma zadd (J : Jacobi G) (t s : F) :
    J.h 0 0 t * J.h 0 0 s = J.h 0 0 (t+s) := by simp [J.h_mul]

lemma seed_on (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) {g : G} {t : F} (h : coset J g t) :
    seed J ψ g = ψ t := by
  have hx : ∃ s, coset J g s := ⟨_,h⟩
  rw [seed,dif_pos hx]
  obtain ⟨k,hk,ek⟩ := hx.choose_spec
  obtain ⟨l,hl,el⟩ := h
  have he : J.h 0 0 (hx.choose - t) = k⁻¹*l := by
    have eq := ek.symm.trans el
    apply mul_right_cancel (b := J.h 0 0 t)
    rw [zadd,sub_add_cancel,mul_assoc,← eq,inv_mul_cancel_left]
  have hψ := (cond (hx.choose - t)).mpr
    (((J.lattice _ _ _).mp (he.symm ▸ J.K.mul_mem (J.K.inv_mem hk) hl :
      J.h 0 0 (hx.choose - t) ∈ J.K)).2.2)
  calc
    _ = ψ ((hx.choose - t) + t) := by rw [sub_add_cancel]
    _ = _ := by rw [AddChar.map_add_eq_mul,hψ,one_mul]

lemma seed_off (J : Jacobi G) (ψ : AddChar F ℂ) {g : G}
    (h : ∀ t, ¬ coset J g t) : seed J ψ g = 0 := by
  rw [seed,dif_neg (not_exists.mpr h)]

lemma seed_K (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) (k : G) (hk : k ∈ J.K) :
    reg G k (seed J ψ) = seed J ψ := by
  funext g
  change seed J ψ (g*k) = seed J ψ g
  by_cases h : ∃ t, coset J g t
  · obtain ⟨t,ht⟩ := h
    rw [seed_on J ψ cond ht]
    apply seed_on J ψ cond
    obtain ⟨l,hl,rfl⟩ := ht
    exact ⟨l*k,J.K.mul_mem hl hk,by rw [mul_assoc,J.central,mul_assoc]⟩
  · rw [seed_off J ψ (not_exists.mp h)]
    apply seed_off
    rintro t ⟨l,hl,eq⟩
    exact h ⟨t,l*k⁻¹,J.K.mul_mem hl (J.K.inv_mem hk),by
      rw [mul_assoc,← J.central,← mul_assoc,← eq,mul_inv_cancel_right]⟩

lemma seed_Z (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) (s : F) :
    reg G (J.h 0 0 s) (seed J ψ) = ψ s • seed J ψ := by
  funext g
  change seed J ψ (g * J.h 0 0 s) = ψ s * seed J ψ g
  by_cases h : ∃ t, coset J g t
  · obtain ⟨t,ht⟩ := h
    rw [seed_on J ψ cond ht, mul_comm, ← AddChar.map_add_eq_mul]
    apply seed_on J ψ cond
    obtain ⟨l,hl,rfl⟩ := ht
    exact ⟨l,hl,by rw [mul_assoc,zadd]⟩
  · rw [seed_off J ψ (not_exists.mp h),mul_zero]
    apply seed_off
    rintro t ⟨l,hl,eq⟩
    exact h ⟨t-s,l,hl,by
      apply mul_right_cancel (b := J.h 0 0 s)
      rw [eq,mul_assoc,zadd,sub_add_cancel]⟩

lemma seed_at (J : Jacobi G) (ψ : AddChar F ℂ)
    (cond : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1) :
    seed J ψ 1 = 1 ∧ seed J ψ J.ε = 0 ∧ seed J ψ J.a = 0 ∧ seed J ψ (J.a*J.ε) = 0 := by
  have off (g : G) (hg : J.π g = J.π J.a) : seed J ψ g = 0 := by
    apply seed_off
    rintro t ⟨k,hk,eq⟩
    rw [eq,map_mul,J.h_proj,mul_one] at hg
    have h := J.level k hk
    rw [hg,J.unipotent] at h
    simp at h
  have he : J.π J.ε = 1 := (J.kernel _ J.eps_mem).mpr (Or.inr rfl)
  refine ⟨?_, ?_, off _ rfl, off _ (by rw [map_mul,he,mul_one])⟩
  · exact (seed_on J ψ cond (show coset J 1 0 from
      ⟨1,J.K.one_mem,by rw [J.h_one,mul_one]⟩)).trans ψ.map_zero_eq_one
  · apply seed_off
    rintro t ⟨k,hk,eq⟩
    apply J.separated (-t)
    rw [eq,mul_assoc,zadd,add_neg_cancel,J.h_one,mul_one]
    exact hk

omit [TopologicalSpace G] in
lemma eigen_translate (ρ : Representation ℂ G V) (z g : G) (h : z*g = g*z)
    (v : V) (c : ℂ) (hv : ρ z v = c • v) :
    ρ z (ρ g v) = c • ρ g v := by rw [← act,h,act,hv,map_smul]

omit [TopologicalSpace G] in
lemma difference (ρ : Representation ℂ G V) (a : G) (v : V)
    (h : ρ (a^5) v = v) : TraceZero ρ a (v - ρ a v) := by
  have e (n : ℕ) : ρ (a^n) (v - ρ a v) = ρ (a^n) v - ρ (a^(n+1)) v := by
    rw [map_sub,← act, pow_succ]
  unfold TraceZero
  rw [e,e,e,map_sub,← act ρ a a,← pow_two]
  simp only [Nat.reduceAdd,h]
  abel

end
end Counter

open Counter

theorem OMA.solution : type_of% @OMA.S_mo_158596_c2.main := by
  intro G _ _ _ J ψ _ _ cond
  let ρ := reg G
  let f := seed J ψ
  let u := f - ρ J.ε f
  have uk : ∀ k ∈ J.K, ρ k u = u := by
    intro k hk
    have h : ρ k f = f := seed_K J ψ cond k hk
    unfold u
    rw [map_sub,h,← act,← J.eps_comm,act,h]
  have uz : ∀ t, ρ (J.h 0 0 t) u = ψ t • u := by
    intro t
    have h : ρ (J.h 0 0 t) f = ψ t • f := seed_Z J ψ cond t
    unfold u
    rw [map_sub,h,eigen_translate ρ _ _ (J.central J.ε t) f _ h,smul_sub]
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
    rw [map_sub,uk k hk,fix_normal ρ J.K uk J.a J.a_normalizes k hk]
  have wz : ∀ t, ρ (J.h 0 0 t) w = ψ t • w := by
    intro t
    unfold w
    rw [map_sub,uz t,eigen_translate ρ _ _ (J.central J.a t) u _ (uz t),← smul_sub]
  have we : ρ J.ε w = -w := by
    unfold w
    rw [map_sub,ue,← act,J.eps_comm,act,ue,map_neg]
    abel
  obtain ⟨U, hU, mU, σ, hs, hi, hz, he, v, hne, hv, ht⟩ :=
    descend J ψ ρ w hw wk wz we (difference ρ J.a u (uk _ J.level_pow))
  exact ⟨U, hU, mU, σ, hs, hi, hz, he, reducible J ψ cond σ hz v hne hv ht⟩

