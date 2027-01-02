import OMAStatements.S_mo_443967_c2

/-!
参考 Halasi, On the characters and commutators of finite algebra groups, Theorem 1.4，
以及 Boyarchenko, Representations of unipotent groups over local fields and Gutkin's
conjecture, §2.3 (https://arxiv.org/abs/1003.2742)。
这里只需一次诱导。利用 1 + ab 与 1 + ba 的循环换位直接证明所需的交换关系。
-/

namespace RadicalInduction

variable {R G T : Type} [Ring R] [Group G] [Group T]

structure Model (R G : Type) [Ring R] [Group G] where
  f : G →* R
  inj : Function.Injective f
  range : ∀ x, (∃ g, f g = 1 + x) ↔ x ∈ Ring.jacobson R

namespace Model

variable (A : Model R G) (π : G →* T)

lemma rad (g : G) : A.f g - 1 ∈ Ring.jacobson R :=
  (A.range _).mp ⟨g, by abel⟩

lemma invL (g : G) : A.f g⁻¹ * A.f g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
lemma invR (g : G) : A.f g * A.f g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

def Central (n : ℕ) : Prop :=
  ∀ g, A.f g - 1 ∈ Ring.jacobson R ^ n → ∀ h, π g * π h = π h * π g

variable {n : ℕ}

/-- 若 1 + J^(n+1) 的像在中心，则可把一个根基因子移过 J^(n+1) 中的因子。 -/
lemma rotate (C : A.Central π (n+1)) {a b : R} (ha : a ∈ Ring.jacobson R) (hb : b ∈ Ring.jacobson R ^ (n+1))
    {g h : G} (hg : A.f g = 1 + a*b) (hh : A.f h = 1 + b*a) : π g = π h := by
  obtain ⟨k, hk⟩ := (A.range _).mpr ha
  obtain ⟨t, ht⟩ := (A.range _).mpr ((Ring.jacobson R).neg_mem (Ideal.pow_le_self (by omega) hb))
  have e : b = 1 - A.f t := by rw [ht]; abel
  have comm : b * A.f t⁻¹ = A.f t⁻¹ * b := by
    rw [e, sub_mul, mul_sub, A.invL, A.invR, one_mul, mul_one]
  have eg : A.f g = A.f t + A.f k * b := by rw [hg, ht, hk]; noncomm_ring
  have eh : A.f h = A.f t + b * A.f k := by rw [hh, ht, hk]; noncomm_ring
  have eq : g * (t⁻¹ * k) = (k * t⁻¹) * h := by
    apply A.inj
    simp only [map_mul, eg, eh, add_mul, mul_add]
    rw [← mul_assoc, A.invR, one_mul, mul_assoc (A.f k) (A.f t⁻¹) (A.f t),
      A.invL, mul_one, mul_assoc (A.f k) b, ← mul_assoc b, comm]
    simp only [mul_assoc]
  have ct := C t (by rw [ht, add_sub_cancel_left]; exact neg_mem hb) k
  have ch := C h (by rw [hh, add_sub_cancel_left]; exact (Ring.jacobson R ^ (n+1)).mul_mem_right a hb)
  have q := congrArg π eq
  simp only [map_mul, map_inv] at q
  rw [← show π k * (π t)⁻¹ = (π t)⁻¹ * π k from
    (Commute.inv_left (show Commute (π t) (π k) from ct)).symm.eq] at q
  rw [← map_inv, ← map_mul, ← ch] at q
  exact mul_right_cancel q

lemma rotateTwo (C : A.Central π (n+1)) {a b y : R}
    (ha : a ∈ Ring.jacobson R) (hb : b ∈ Ring.jacobson R) (hy : y ∈ Ring.jacobson R ^ n)
    {g h : G} (hg : A.f g = 1 + a*b*y) (hh : A.f h = 1 + y*(a*b)) :
    π g = π h := by
  have by' : b*y ∈ Ring.jacobson R ^ (n+1) := by
    rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hb hy
  have ya : y*a ∈ Ring.jacobson R ^ (n+1) := by
    rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hy ha
  obtain ⟨k,hk⟩ := (A.range _).mpr ((Ring.jacobson R).mul_mem_left (b*y) ha)
  exact (A.rotate π C ha by' (by rwa [← mul_assoc]) hk).trans
    (A.rotate π C hb ya (by rwa [← mul_assoc]) (by rwa [mul_assoc]))

/-- 令 u = 1 + ab + y。将 (1+ab)(1+y)/u 循环换位，再以 1+y 共轭。 -/
lemma product_comm (C : A.Central π (n+1)) {a b : R} (ha : a ∈ Ring.jacobson R) (hb : b ∈ Ring.jacobson R)
    {g h : G} (hg : A.f g = 1 + a*b) (hy : A.f h - 1 ∈ Ring.jacobson R ^ n) :
    π g * π h = π h * π g := by
  let y := A.f h - 1
  have yh : A.f h = 1 + y := by unfold y; abel
  obtain ⟨u, hu⟩ := (A.range _).mpr ((Ring.jacobson R).add_mem (A.rad h) ((Ring.jacobson R).mul_mem_left a hb))
  have eu : A.f u = A.f h + a*b := by rw [hu]; abel
  have d : A.f h * A.f u⁻¹ * (a*b) = a*b * A.f u⁻¹ * A.f h := by
    have e : a*b = A.f u - A.f h := by rw [eu]; abel
    rw [e, mul_sub, sub_mul, sub_mul, mul_assoc (A.f h), A.invL, A.invR, mul_one, one_mul]
  have l : A.f (g*h*u⁻¹) = 1 + a*b*(y*A.f u⁻¹) := by
    have e : A.f g * A.f h = A.f u + a*b*y := by rw [hg, eu, yh]; noncomm_ring
    rw [map_mul, map_mul, e, add_mul, A.invR, mul_assoc]
  have r : A.f (h*g*u⁻¹) = 1 + y*(a*b)*A.f u⁻¹ := by
    have e : A.f h * A.f g = A.f u + y*(a*b) := by rw [hg, eu, yh]; noncomm_ring
    rw [map_mul, map_mul, e, add_mul, A.invR]
  have cy : A.f h * y = y * A.f h := by rw [yh]; noncomm_ring
  have r' : A.f (h⁻¹*(h*g*u⁻¹)*h) = 1 + y*A.f u⁻¹*(a*b) := by
    have e : A.f (h*g*u⁻¹) * A.f h = A.f h * (1 + y*A.f u⁻¹*(a*b)) := by
      rw [r, add_mul, one_mul, mul_add, mul_one, ← mul_assoc (A.f h) (y * _),
        ← mul_assoc (A.f h) y, cy]
      simp only [mul_assoc] at d ⊢
      rw [d]
    rw [map_mul, map_mul, mul_assoc, e, ← mul_assoc, A.invL, one_mul]
  have q := A.rotateTwo π C ha hb ((Ring.jacobson R ^ n).mul_mem_right (A.f u⁻¹) hy)
    (g := g*h*u⁻¹) (h := h⁻¹*(h*g*u⁻¹)*h) (by rw [l]) r'
  have m : y*(a*b) ∈ Ring.jacobson R ^ (n+1) := by
    rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hy ((Ring.jacobson R).mul_mem_left a hb)
  have c := C (h*g*u⁻¹) (by rw [r, add_sub_cancel_left]; exact
    (Ring.jacobson R ^ (n+1)).mul_mem_right _ m) h
  rw [map_mul π (h⁻¹ * _), map_mul π h⁻¹, mul_assoc (π h⁻¹), c, ← mul_assoc (π h⁻¹), ← map_mul,
    inv_mul_cancel, map_one, one_mul] at q
  simp only [map_mul] at q
  exact mul_right_cancel q

/-- 选取最后一个像还没有落入中心的根基幂次。 -/
lemma chooseLayer [Finite R] (u : G) (hc : u ∈ commutator G) (hne : π u ≠ 1) :
    ∃ n : ℕ, A.Central π (n+1) ∧ ∃ y, A.f y - 1 ∈ Ring.jacobson R ^ n ∧
      ∃ g, π y * π g ≠ π g * π y := by
  classical
  have base : ¬ A.Central π 0 := by
    intro h
    apply hne
    have le : commutator G ≤ π.ker := by
      apply Subgroup.commutator_le.mpr
      intro g _ k _
      have e := h g (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial) k
      rw [MonoidHom.mem_ker, commutatorElement_def]
      simp only [map_mul, map_inv]
      rw [e]; group
    exact le hc
  have ex : ∃ i, A.Central π i := by
    obtain ⟨i, hi⟩ := IsSemiprimaryRing.isNilpotent (R := R)
    refine ⟨i, fun g hg k => ?_⟩
    rw [hi] at hg
    have eg : g = 1 := A.inj (by rw [map_one]; exact sub_eq_zero.mp hg)
    simp [eg]
  have hs := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero => rw [e] at hs; contradiction
  | succ n =>
    have hn := Nat.find_min ex (m := n) (by omega)
    rw [e] at hs
    unfold Central at hn
    push Not at hn
    exact ⟨n, hs, hn⟩

lemma conjugate_central (C : A.Central π (n+1)) {y : G} (hy : A.f y - 1 ∈ Ring.jacobson R ^ n)
    (g k : G) : π (g⁻¹*y*g*y⁻¹) * π k = π k * π (g⁻¹*y*g*y⁻¹) := by
  apply C _ _ k
  have m : (A.f y - 1)*(A.f g - 1) - (A.f g - 1)*(A.f y - 1) ∈ Ring.jacobson R ^ (n+1) := by
    apply sub_mem
    · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hy (A.rad g)
    · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul (A.rad g) hy
  have e : (A.f y - 1)*(A.f g - 1) - (A.f g - 1)*(A.f y - 1) =
      A.f y * A.f g - A.f g * A.f y := by noncomm_ring
  rw [e] at m
  have b := (Ring.jacobson R ^ (n+1)).mul_mem_right (A.f y⁻¹) ((Ring.jacobson R ^ (n+1)).mul_mem_left (A.f g⁻¹) m)
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, A.invL, one_mul, A.invR] at b
  simpa only [map_mul] using b


/-- 若 H 包含所有 1 + ab，则其减一得到的集合对加法封闭。 -/
lemma liftSubring {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) R]
    (ε : R →ₐ[ZMod p] ZMod p) (hε : ∀ x, x ∈ Ring.jacobson R ↔ ε x = 0)
    (H : Subgroup G)
    (prod : ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R, ∀ g, A.f g = 1 + a*b → g ∈ H) :
    ∃ S : Subring R, ∀ g, g ∈ H ↔ A.f g - 1 ∈ Ring.jacobson R ∧ A.f g - 1 ∈ S := by
  let K : AddSubgroup R := {
    carrier := {x | ∃ g ∈ H, A.f g = 1 + x}
    zero_mem' := ⟨1, H.one_mem, by simp⟩
    add_mem' := by
      rintro x y ⟨g, hg, ex⟩ ⟨h, hh, ey⟩
      have hx := (A.range x).mp ⟨g, ex⟩
      have hy := (A.range y).mp ⟨h, ey⟩
      obtain ⟨k, ek⟩ := (A.range _).mpr (add_mem hx hy)
      refine ⟨k, ?_, ek⟩
      have e : A.f (k⁻¹*(g*h)) = 1 + (A.f k⁻¹*x)*y := by
        have e' : A.f g * A.f h = A.f k + x*y := by rw [ex, ey, ek]; noncomm_ring
        rw [map_mul, map_mul, e', mul_add, A.invL, mul_assoc]
      have m := prod _ ((Ring.jacobson R).mul_mem_left _ hx) _ hy _ e
      have hmem := H.mul_mem (H.mul_mem hg hh) (H.inv_mem m)
      rwa [show g*h*(k⁻¹*(g*h))⁻¹ = k by group] at hmem
    neg_mem' := by
      rintro x ⟨g,hg,ex⟩
      have hx := (A.range x).mp ⟨g, ex⟩
      obtain ⟨k,ek⟩ := (A.range _).mpr (neg_mem hx)
      refine ⟨k, ?_, ek⟩
      have m := prod x hx _ (neg_mem hx) (g*k) (by rw [map_mul, ex, ek]; noncomm_ring)
      simpa using H.mul_mem (H.inv_mem hg) m }
  have le : ∀ x ∈ K, x ∈ Ring.jacobson R := by
    rintro x ⟨g,_,e⟩
    exact (A.range _).mp ⟨g,e⟩
  have closed : ∀ x ∈ K, ∀ y ∈ K, x*y ∈ K := by
    intro x hx y hy
    obtain ⟨g,e⟩ := (A.range _).mpr ((Ring.jacobson R).mul_mem_left x (le y hy))
    exact ⟨g,prod _ (le x hx) _ (le y hy) _ e,e⟩
  let S : Subring R := {
    carrier := {r | ∃ i : ℤ, r - (i : R) ∈ K}
    zero_mem' := ⟨0, by simp⟩
    one_mem' := ⟨1, by simp⟩
    add_mem' := by
      rintro x y ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨i+j, ?_⟩
      rw [Int.cast_add, add_sub_add_comm]
      exact K.add_mem hi hj
    neg_mem' := by
      rintro x ⟨i,hi⟩
      refine ⟨-i, ?_⟩
      rw [Int.cast_neg, show -x - -(i:R) = -(x - (i:R)) by abel]
      exact K.neg_mem hi
    mul_mem' := by
      rintro x y ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨i*j, ?_⟩
      have e : x*y - ((i*j : ℤ) : R) =
          (x-i)*(y-j) + i • (y-(j:R)) + j • (x-(i:R)) := by
        rw [Int.cast_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_comm j (x - (i:R))]
        noncomm_ring
      rw [e]
      exact K.add_mem (K.add_mem (closed _ hi _ hj) (K.zsmul_mem hj i)) (K.zsmul_mem hi j) }
  refine ⟨S, fun g => ⟨fun hg => ⟨A.rad g, 0, ?_⟩, ?_⟩⟩
  · exact ⟨g, hg, by simp⟩
  · rintro ⟨hr, i, hi⟩
    have e := (hε _).mp (le _ hi)
    rw [map_sub, (hε _).mp hr, map_intCast, zero_sub, neg_eq_zero] at e
    have e' : (i : R) = 0 := by
      simpa using congrArg (algebraMap (ZMod p) R) e
    rw [e', sub_zero] at hi
    obtain ⟨k,hk,ek⟩ := hi
    have eq : k = g := A.inj (by rw [ek]; abel)
    exact eq ▸ hk

end Model

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (ρ : Representation ℂ G V) [ρ.IsIrreducible]

lemma scalar (c : G) (hc : ∀ g, ρ.toHomUnits c * ρ.toHomUnits g =
    ρ.toHomUnits g * ρ.toHomUnits c) : ∃ a : ℂ, ρ c = a • (1 : Module.End ℂ V) := by
  let F : ρ.IntertwiningMap ρ :=
    ⟨ρ c, fun g => congrArg Units.val (hc g)⟩
  obtain ⟨a, ha⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 F
  exact ⟨a, congrArg Representation.IntertwiningMap.toLinearMap ha.symm⟩

omit [FiniteDimensional ℂ V] in
lemma spanOrbit (W : Submodule ℂ V) (hW : W ≠ ⊥) :
    (⨆ g : G, W.map (ρ g)) = ⊤ := by
  let U : Subrepresentation ρ := {
    toSubmodule := ⨆ g : G, W.map (ρ g)
    apply_mem_toSubmodule := by
      intro g v hv
      have h : (⨆ k : G, W.map (ρ k)).map (ρ g) ≤ ⨆ k : G, W.map (ρ k) := by
        rw [Submodule.map_iSup]
        refine iSup_le fun k => ?_
        rw [← Submodule.map_comp]
        exact le_trans (le_of_eq (by rw [map_mul]; rfl)) (le_iSup (fun k => W.map (ρ k)) (g*k))
      exact h ⟨v,hv,rfl⟩ }
  rcases eq_bot_or_eq_top U with h | h
  · have le : W.map (ρ 1) ≤ U.toSubmodule := le_iSup (fun k => W.map (ρ k)) 1
    rw [map_one, h] at le
    change W.map LinearMap.id ≤ ⊥ at le
    rw [Submodule.map_id] at le
    exact (hW (eq_bot_iff.mpr le)).elim
  · exact congrArg Subrepresentation.toSubmodule h

/-- 共轭只将算子乘以标量，故不同左陪集对应于不同的特征值。 -/
lemma blocks [Nontrivial V] (y : G) (H : Subgroup G)
    (hH : ∀ g, g ∈ H ↔ ρ.toHomUnits g * ρ.toHomUnits y = ρ.toHomUnits y * ρ.toHomUnits g)
    (hc : ∀ g k : G, ρ.toHomUnits (g⁻¹*y*g*y⁻¹) * ρ.toHomUnits k =
      ρ.toHomUnits k * ρ.toHomUnits (g⁻¹*y*g*y⁻¹)) :
    ∃ W : Subrepresentation (ρ.comp H.subtype),
      W.toSubmodule ≠ ⊥ ∧
      (⨆ g : G, W.toSubmodule.map (ρ g)) = ⊤ ∧
      iSupIndep (fun q : G ⧸ H => W.toSubmodule.map (ρ q.out)) := by
  classical
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ y)
  have nz : μ ≠ 0 := by
    obtain ⟨v,hv,hne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    intro he
    have eq := Module.End.mem_eigenspace_iff.mp hv
    rw [he, zero_smul] at eq
    apply hne
    rw [← ρ.inv_self_apply y v, eq, map_zero]
  let W : Subrepresentation (ρ.comp H.subtype) := {
    toSubmodule := Module.End.eigenspace (ρ y) μ
    apply_mem_toSubmodule := by
      intro g v hv
      have comm : ρ (g : G) * ρ y = ρ y * ρ (g : G) :=
        congrArg Units.val ((hH g).mp g.property)
      change ρ (g : G) v ∈ Module.End.eigenspace (ρ y) μ
      rw [Module.End.mem_eigenspace_iff, ← Module.End.mul_apply, ← comm,
        Module.End.mul_apply, Module.End.mem_eigenspace_iff.mp hv, map_smul] }
  refine ⟨W, hμ, spanOrbit ρ _ hμ, ?_⟩
  choose a ha using fun g => scalar ρ _ (hc g)
  have conj (g : G) : ρ (g⁻¹*y*g) = a g • ρ y := by
    have e := congrArg (fun f : Module.End ℂ V => f * ρ y) (ha g)
    rwa [← map_mul, inv_mul_cancel_right, smul_mul_assoc, one_mul] at e
  let value : G ⧸ H → ℂ := fun q => a q.out * μ
  have inj : Function.Injective value := by
    intro q r eq
    have same : a q.out = a r.out := mul_right_cancel₀ nz eq
    have e : ρ.toHomUnits (q.out⁻¹*y*q.out) = ρ.toHomUnits (r.out⁻¹*y*r.out) := by
      apply Units.ext
      change ρ _ = ρ _
      rw [conj, conj, same]
    have e' : (q.out : G ⧸ H) = (r.out : G ⧸ H) := by
      apply QuotientGroup.eq.mpr
      let t := q.out⁻¹*r.out
      let c := q.out⁻¹*y*q.out*y⁻¹
      have d : ρ.toHomUnits t * ρ.toHomUnits (q.out⁻¹*y*q.out) =
          ρ.toHomUnits (q.out⁻¹*y*q.out) * ρ.toHomUnits t := by
        calc
          _ = ρ.toHomUnits t * ρ.toHomUnits (r.out⁻¹*y*r.out) := by rw [e]
          _ = _ := by rw [← map_mul, ← map_mul]; congr 1; unfold t; group
      have cy : ρ.toHomUnits (q.out⁻¹*y*q.out) = ρ.toHomUnits c * ρ.toHomUnits y := by
        unfold c
        rw [← map_mul, inv_mul_cancel_right]
      have ct : ρ.toHomUnits c * ρ.toHomUnits t = ρ.toHomUnits t * ρ.toHomUnits c := hc q.out t
      rw [cy, ← mul_assoc, ← ct, mul_assoc, mul_assoc] at d
      exact (hH t).mpr (mul_left_cancel d)
    exact (Quotient.out_eq' q).symm.trans (e'.trans (Quotient.out_eq' r))
  apply ((Module.End.eigenspaces_iSupIndep (ρ y)).comp inj).mono
  intro q v hv
  obtain ⟨w,hw,rfl⟩ := hv
  change ρ q.out w ∈ Module.End.eigenspace (ρ y) (a q.out * μ)
  rw [Module.End.mem_eigenspace_iff]
  have eq := congrArg (fun f : Module.End ℂ V => f w) (conj q.out)
  simp only [map_mul, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.mem_eigenspace_iff.mp hw, smul_smul] at eq
  rw [← ρ.self_inv_apply q.out (ρ y (ρ q.out w)), eq, map_smul]

end RadicalInduction

open RadicalInduction

theorem OMA.solution : type_of% @OMA.S_mo_443967_c2.main := by
  intro p hp R hR hfin hloc halg ε hε z hz hsoc G hgroup ι hinj hG u hu hc V hv hm hfd ρ hirr hρ
  let A : Model R G := ⟨ι, hinj, hG⟩
  let π := ρ.toHomUnits
  have hn : π u ≠ 1 := fun e => hρ (congrArg Units.val e)
  obtain ⟨n, C, y, hy, k, hk⟩ := A.chooseLayer π u hc hn
  let H := (Subgroup.centralizer {π y}).comap π
  have hH (g : G) : g ∈ H ↔ π g * π y = π y * π g :=
    Subgroup.mem_centralizer_singleton_iff
  have proper : H < ⊤ := lt_top_iff_ne_top.mpr fun e =>
    hk ((hH k).mp (e.symm ▸ Subgroup.mem_top k)).symm
  obtain ⟨S, hS⟩ := A.liftSubring ε hε H fun a ha b hb g hg =>
    (hH g).mpr (A.product_comm π C ha hb hg hy)
  let : Nontrivial V := by
    by_contra! h
    exact hρ (Subsingleton.elim _ _)
  exact ⟨S, H, proper, hS, blocks ρ y H hH (A.conjugate_central π C hy)⟩
