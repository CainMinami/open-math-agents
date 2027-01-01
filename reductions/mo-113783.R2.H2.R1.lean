import OMAReductions.R_mo_113783_R2

-- Reduction mo-113783.R2.H2.R1 of step mo-113783.R2.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_113783_R2_H2_R1
open OMA.S_mo_113783

theorem localPair {f : Equiv.Perm ℤ} (hf : IsClassTransposition f) (x : ℤ) :
    ∃ d e : ℤ, 0 < d ∧ 0 < e ∧ ∀ t : ℤ, f (x + t*d) = f x + t*e := by
  obtain ⟨r,m,s,n,hr,hs,_,h₁,h₂,h₀⟩ := hf
  have hm : 0 < (m : ℤ) := by omega
  have hn : 0 < (n : ℤ) := by omega
  by_cases u : ∃ k : ℤ, x = r + k*m
  · obtain ⟨k,rfl⟩ := u
    refine ⟨m,n,hm,hn,fun t => ?_⟩
    rw [show (r : ℤ) + k*m + t*m = r + (k+t)*m by ring, h₁, h₁]
    ring
  by_cases v : ∃ k : ℤ, x = s + k*n
  · obtain ⟨k,rfl⟩ := v
    refine ⟨n,m,hn,hm,fun t => ?_⟩
    rw [show (s : ℤ) + k*n + t*n = s + (k+t)*n by ring, h₂, h₂]
    ring
  have fix (t : ℤ) : f (x+t*(m*n)) = x+t*(m*n) := by
    apply h₀
    intro k
    constructor
    · intro he
      exact u ⟨k-t*n,by linear_combination he⟩
    · intro he
      exact v ⟨k-t*m,by linear_combination he⟩
  exact ⟨_,_,mul_pos hm hn,mul_pos hm hn,fun t => by
    rw [fix, h₀ x (fun k => ⟨fun h => u ⟨k,h⟩,fun h => v ⟨k,h⟩⟩)]⟩

/-- Positive integral local slopes compose by refining the input progression. -/
theorem affine {S : Set (Equiv.Perm ℤ)} (hs : ∀ f ∈ S, IsClassTransposition f)
    (g : Equiv.Perm ℤ) (hg : g ∈ Subgroup.closure S) (x : ℤ) :
    ∃ d e : ℤ, 0 < d ∧ 0 < e ∧ ∀ t : ℤ, g (x + t*d) = g x + t*e := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem f hf => exact localPair (hs f hf) x
  | one => exact ⟨1,1,one_pos,one_pos,fun _ => rfl⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨d,e,hd,he,h⟩ := ihg x
    obtain ⟨u,v,hu,hv,q⟩ := ihf (g x)
    refine ⟨u*d,e*v,mul_pos hu hd,mul_pos he hv,fun t => ?_⟩
    change f (g (x+t*(u*d))) = f (g x) + t*(e*v)
    rw [← mul_assoc,h,show t*u*e = t*e*u by ring,q,mul_assoc]
  | inv g _ ih =>
    obtain ⟨d,e,hd,he,h⟩ := ih (g⁻¹ x)
    refine ⟨e,d,he,hd,fun t => ?_⟩
    apply g.injective
    rw [h]
    simp

/-- The return map has finite order. Its ratio of positive steps must be one. -/
theorem rigid {K : Subgroup (Equiv.Perm ℤ)} [Finite K] (g : K)
    (y d e : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ t : ℤ, g • (y + t*d) = y + t*e) : d = e := by
  have iter (n : ℕ) (t : ℤ) : (g^n) • (y+t*d^n) = y+t*e^n := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [pow_succ g, mul_smul, pow_succ d, ← mul_assoc, h,
        show t*d^n*e = t*e*d^n by ring, ih, pow_succ e]
      ring
  have eq := iter (orderOf g) 1
  rw [pow_orderOf_eq_one,one_smul,one_mul,one_mul] at eq
  exact (pow_left_inj₀ hd.le he.le (orderOf_pos g).ne').mp (add_left_cancel eq)

theorem synchronize {S : Set (Equiv.Perm ℤ)} (hs : ∀ f ∈ S, IsClassTransposition f)
    [Finite (Subgroup.closure S)] (x : ℤ) :
    ∃ D : ℤ → ℤ, (∀ y, 0 < D y) ∧ ∀ g : Subgroup.closure S,
      ∀ y ∈ MulAction.orbit (Subgroup.closure S) x, ∀ t : ℤ,
        g • (y + t * D y) = g • y + t * D (g • y) := by
  classical
  let K := Subgroup.closure S
  let _ : Fintype K := Fintype.ofFinite K
  choose d e hd he h using fun g : K => affine hs g.val g.property x
  let m := ∏ g : K, d g
  have hm : 0 < m := Finset.prod_pos (fun i _ => hd i)
  have ex (g : K) : ∃ w : ℤ, 0 < w ∧ ∀ t : ℤ,
      g • (x + t*m) = g • x + t*w := by
    obtain ⟨q,hq⟩ := (show d g ∣ m from Finset.dvd_prod_of_mem d (Finset.mem_univ g))
    have hq0 : 0 < q := pos_of_mul_pos_right (hq ▸ hm : 0 < d g * q) (hd g).le
    refine ⟨q*e g,mul_pos hq0 (he g),fun t => ?_⟩
    change g.val (x+t*m) = g.val x + t*(q*e g)
    rw [hq,show t*(d g*q) = t*q*d g by ring,h,mul_assoc]
  choose w hw step using ex
  have same (g k : K) (eq : g • x = k • x) : w g = w k := by
    apply rigid (k * g⁻¹) (g • x) _ _ (hw g) (hw k)
    intro t
    rw [← step, mul_smul, inv_smul_smul, step, eq]
  let D (y : ℤ) := if h : ∃ g : K, g • x = y then w h.choose else 1
  have val (g : K) : D (g • x) = w g := by
    have z : ∃ k : K, k • x = g • x := ⟨g,rfl⟩
    unfold D
    rw [dif_pos z]
    exact same _ _ z.choose_spec
  refine ⟨D,fun y => ?_,?_⟩
  · unfold D
    split
    · apply hw
    · exact one_pos
  rintro g _ ⟨k,rfl⟩ t
  rw [val,← step,← mul_smul,← mul_smul,step,val]

/-- Bound the number of distinct progression steps, not their magnitudes. -/
def H1 : Prop :=
  ∃ n : ℕ, ∀ a b c : Equiv.Perm ℤ,
    IsClassTransposition a → IsClassTransposition b → IsClassTransposition c →
    a ≠ b → a ≠ c → b ≠ c →
    let K := Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ))
    Finite K → ∀ (x : ℤ) (T : Finset ℤ), (T : Set ℤ) = MulAction.orbit K x →
    ∀ D : ℤ → ℤ, (∀ y ∈ T, 0 < D y) →
    (∀ g : K, ∀ y ∈ T, ∀ t : ℤ, g • (y + t * D y) = g • y + t * D (g • y)) →
      (T.image D).card ≤ n

/-- Bound the multiplicity of one fixed step in such a system. -/
def H2 : Prop :=
  ∃ n : ℕ, ∀ a b c : Equiv.Perm ℤ,
    IsClassTransposition a → IsClassTransposition b → IsClassTransposition c →
    a ≠ b → a ≠ c → b ≠ c →
    let K := Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ))
    Finite K → ∀ (x : ℤ) (T : Finset ℤ), (T : Set ℤ) = MulAction.orbit K x →
    ∀ D : ℤ → ℤ, (∀ y ∈ T, 0 < D y) →
    (∀ g : K, ∀ y ∈ T, ∀ t : ℤ, g • (y + t * D y) = g • y + t * D (g • y)) →
      ∀ p : ℤ, (T.filter fun y => D y = p).card ≤ n

theorem main : H1 → H2 → OMA.R_mo_113783_R2.H2 := by
  rintro ⟨n,hn⟩ ⟨m,hm⟩
  refine ⟨n*m,?_⟩
  intro a b c ha hb hc hab hac hbc
  intro S K hfin _ x
  let _ : Finite K := hfin
  have hs : ∀ f ∈ S, IsClassTransposition f := by
    intro f hf
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl <;> assumption
  obtain ⟨D,hd,hg⟩ := synchronize hs x
  let O := MulAction.orbit K x
  have hf : O.Finite := by
    change (Set.range (fun g : K => g • x)).Finite
    exact Set.finite_range _
  let T := hf.toFinset
  have ht : (T : Set ℤ) = O := hf.coe_toFinset
  have hdT : ∀ y ∈ T, 0 < D y := fun y _ => hd y
  have hgT : ∀ g : K, ∀ y ∈ T, ∀ t : ℤ, g • (y + t*D y) = g • y + t*D (g • y) :=
    fun g y hy => hg g y (hf.mem_toFinset.mp hy)
  have h₁ := hn a b c ha hb hc hab hac hbc hfin x T ht D hdT hgT
  have h₂ := hm a b c ha hb hc hab hac hbc hfin x T ht D hdT hgT
  change O.ncard ≤ n*m
  calc
    O.ncard = T.card := Set.ncard_eq_toFinset_card O hf
    _ = ∑ p ∈ T.image D, (T.filter fun y => D y = p).card := Finset.card_eq_sum_card_image D T
    _ ≤ ∑ _p ∈ T.image D, m := Finset.sum_le_sum fun p _ => h₂ p
    _ = (T.image D).card * m := by simp
    _ ≤ _ := Nat.mul_le_mul_right m h₁

end OMA.R_mo_113783_R2_H2_R1
