import OMAStatements.S_arxiv_2003_04134_c2
import Mathlib

namespace PSp
open OMA.S_arxiv_2003_04134_c2

variable {n : ℕ} [NeZero n]

/-- Words shifted by `n / p` under a permutation: reduction of the letter sum mod `p`. -/
theorem prime_shift {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (x : Fin n → ZMod n)
    (π : Equiv.Perm (Fin n)) (h : ∀ i, x (π i) = x i + ((n / p : ℕ) : ZMod n)) :
    ∃ q : Fin n → ZMod p, (∀ i, q (π i) = q i + 1) ∧
      ZMod.castHom hpn (ZMod p) (∑ i, x i) = ((n / p : ℕ) : ZMod p) * ∑ i, q i := by
  obtain ⟨N, hN⟩ := hpn
  have hp0 : 0 < p := hp.pos
  have hdiv : n / p = N := by rw [hN]; exact Nat.mul_div_cancel_left _ hp0
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hN; omega
    · exact h
  rw [hdiv] at h ⊢
  have key : ∀ i, (x (π i)).val % N = (x i).val % N ∧
      ∃ t, (x (π i)).val / N + p * t = (x i).val / N + 1 := by
    intro i
    have h1 : (x (π i)).val = ((x i).val + N) % n := by
      rw [h i, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    have h2 := Nat.mod_add_div ((x i).val + N) n
    rw [← h1] at h2
    set t := ((x i).val + N) / n
    have h3 : (x (π i)).val + N * (p * t) = (x i).val + N := by
      have h4 : n * t = N * (p * t) := (congrArg (· * t) hN).trans (by ring)
      rw [← h2, h4]
    constructor
    · have := congrArg (· % N) h3
      simpa using this
    · refine ⟨t, ?_⟩
      have := congrArg (· / N) h3
      simpa [Nat.add_mul_div_left _ _ hN0, Nat.add_div_right _ hN0] using this
  let r : Fin n → ZMod p := fun i => (((x i).val % N : ℕ) : ZMod p)
  let q : Fin n → ZMod p := fun i => (((x i).val / N : ℕ) : ZMod p)
  have hr : ∀ i, r (π i) = r i := fun i => by simp only [r, (key i).1]
  have hq : ∀ i, q (π i) = q i + 1 := fun i => by
    obtain ⟨t, ht⟩ := (key i).2
    have := congrArg (Nat.cast : ℕ → ZMod p) ht
    push_cast at this
    simpa [q] using this
  have hx : ∀ i, ZMod.castHom ⟨N, hN⟩ (ZMod p) (x i) = r i + N * q i := fun i => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    conv_lhs => rw [← Nat.mod_add_div (x i).val N]
    push_cast; rfl
  have hr0 : ∑ i, r i = 0 := by
    have h1 := Equiv.sum_comp π (fun i => r i * q i)
    simp only [hr, hq, mul_add, mul_one, Finset.sum_add_distrib] at h1
    simpa using h1
  refine ⟨q, hq, ?_⟩
  rw [map_sum, Finset.sum_congr rfl (fun i _ => hx i), Finset.sum_add_distrib, hr0, zero_add,
    Finset.mul_sum]

theorem sum_q_odd {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h2 : p ≠ 2) (q : Fin n → ZMod p)
    (π : Equiv.Perm (Fin n)) (h : ∀ i, q (π i) = q i + 1) : ∑ i, q i = 0 := by
  haveI := Fact.mk hp
  have h1 := Equiv.sum_comp π (fun i => q i * q i)
  have h3 : ∀ i, q (π i) * q (π i) = q i * q i + (2 * q i + 1) := fun i => by rw [h]; ring
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hn : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpn
  simp [hn] at h1
  rcases h1 with h1 | h1
  · exfalso
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h1
    rw [ZMod.natCast_eq_zero_iff] at this
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  · exact h1

theorem sum_two (z : Fin n → ZMod 2) (π : Equiv.Perm (Fin n)) (h : ∀ i, z (π i) = z i + 1) :
    ∑ i, z i = ((n / 2 : ℕ) : ZMod 2) := by
  have h0 : ∀ a : ZMod 2, (a + 1).val + a.val = 1 := by decide
  have h1 := Equiv.sum_comp π (fun i => (z i).val)
  have h2 : ∑ i, ((z (π i)).val + (z i).val) = n := by
    simp only [h, h0]; simp
  rw [Finset.sum_add_distrib, h1] at h2
  have h3 : n / 2 = ∑ i, (z i).val := by omega
  rw [h3, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (ZMod.natCast_zmod_val _).symm

theorem to_prime {k : ZMod n} (hk : k ≠ 0) :
    ∃ p r : ℕ, p.Prime ∧ p ∣ n ∧ (r : ZMod n) * k = ((n / p : ℕ) : ZMod n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hk0 : 0 < k.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
  have hkn : k.val < n := ZMod.val_lt k
  obtain ⟨m, hm⟩ : Nat.gcd k.val n ∣ n := Nat.gcd_dvd_right _ _
  have hg : Nat.gcd k.val n ≤ k.val := Nat.gcd_le_left _ hk0
  have hm1 : m ≠ 1 := by rintro rfl; omega
  obtain ⟨p, hp, c, rfl⟩ := Nat.exists_prime_and_dvd hm1
  have hb := Nat.gcd_eq_gcd_ab k.val n
  have hb' := congrArg (Int.cast : ℤ → ZMod n) hb
  push_cast at hb'
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at hb'
  refine ⟨p, (((Nat.gcdA k.val n : ℤ) : ZMod n) * (c : ZMod n)).val, hp,
    ⟨Nat.gcd k.val n * c, by rw [← mul_assoc, mul_comm p, mul_assoc]; exact hm⟩, ?_⟩
  have : n / p = Nat.gcd k.val n * c := by
    conv_lhs => rw [hm]
    rw [show Nat.gcd k.val n * (p * c) = p * (Nat.gcd k.val n * c) by ring]
    exact Nat.mul_div_cancel_left _ hp.pos
  rw [this, ZMod.natCast_zmod_val]
  push_cast
  rw [hb']; ring

theorem iter {x : Fin n → ZMod n} {π : Equiv.Perm (Fin n)} {k : ZMod n}
    (h : ∀ i, x (π i) = x i + k) (r : ℕ) : ∀ i, x ((π ^ r) i) = x i + r * k := by
  induction r with
  | zero => simp
  | succ r ih => intro i; rw [pow_succ', Equiv.Perm.mul_apply, h, ih]; push_cast; ring

/-- The possible reductions of the letter sum when `x ∘ π = x + k`, `k ≠ 0`. -/
theorem shifted {x : Fin n → ZMod n} {π : Equiv.Perm (Fin n)} {k : ZMod n}
    (h : ∀ i, x (π i) = x i + k) (hk : k ≠ 0) :
    ∃ p r : ℕ, ∃ hpn : p ∣ n, p.Prime ∧ (r : ZMod n) * k = ((n / p : ℕ) : ZMod n) ∧
      (p ≠ 2 → ZMod.castHom hpn (ZMod p) (∑ i, x i) = 0) ∧
      (p = 2 → ZMod.castHom hpn (ZMod p) (∑ i, x i) = ((n / 2 : ℕ) : ZMod p)) := by
  obtain ⟨p, r, hp, hpn, hr⟩ := to_prime hk
  have h1 := iter h r
  rw [hr] at h1
  obtain ⟨q, hq, hs⟩ := prime_shift hp hpn x _ h1
  refine ⟨p, r, hpn, hp, hr, fun h2 => ?_, ?_⟩
  · rw [hs, sum_q_odd hp hpn h2 q _ hq, mul_zero]
  · rintro rfl
    rw [hs, sum_two q _ hq]
    have : ∀ a : ZMod 2, a * a = a := by decide
    exact this _

theorem odd_cast {m : ℕ} (h : m % 2 = 1) : ((m : ℕ) : ZMod 2) = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact h

theorem shiftA (hn : n % 4 ≠ 2) {x : Fin n → ZMod n} {π : Equiv.Perm (Fin n)} {k : ZMod n}
    (h : ∀ i, x (π i) = x i + k) (hs : ∑ i, x i = 1) : k = 0 := by
  by_contra hk
  obtain ⟨p, r, hpn, hp, -, h1, h2⟩ := shifted h hk
  haveI := Fact.mk hp
  rw [hs, map_one] at h1 h2
  by_cases hp2 : p = 2
  · subst hp2
    have h3 := h2 rfl
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at h3
    have : 1 % 2 = n / 2 % 2 := h3
    omega
  · exact one_ne_zero (h1 hp2)

theorem shiftB (hn : n % 4 = 2) {x : Fin n → ZMod n} {π : Equiv.Perm (Fin n)} {k : ZMod n}
    (h : ∀ i, x (π i) = x i + k) (hs : ∑ i, x i = 1) : k = 0 ∨ k = ((n / 2 : ℕ) : ZMod n) := by
  by_cases hk : k = 0
  · exact Or.inl hk
  right
  have h2k : 2 * k = 0 := by
    by_contra h2
    have h' : ∀ i, x ((π ^ 2) i) = x i + 2 * k := by exact_mod_cast iter h 2
    obtain ⟨p, r, hpn, hp, hr, h1, -⟩ := shifted h' h2
    haveI := Fact.mk hp
    rw [hs, map_one] at h1
    by_cases hp2 : p = 2
    · subst hp2
      have h3 := congrArg (ZMod.castHom hpn (ZMod 2)) hr
      simp only [map_mul, map_natCast] at h3
      rw [odd_cast (m := n / 2) (by omega)] at h3
      have h4 : ZMod.castHom hpn (ZMod 2) 2 = 0 := by
        rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num, map_natCast]; rfl
      rw [h4] at h3; simp at h3
    · exact one_ne_zero (h1 hp2)
  have h3 : ((2 * k.val : ℕ) : ZMod n) = 0 := by push_cast; rw [ZMod.natCast_zmod_val, h2k]
  rw [ZMod.natCast_eq_zero_iff] at h3
  have h4 := ZMod.val_lt k
  have h5 : 0 < k.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
  obtain ⟨c, hc⟩ := h3
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · exfalso; nlinarith
  subst hc1
  rw [← ZMod.natCast_zmod_val k]
  congr 1; omega

theorem half_add (hn : n % 4 = 2) : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
  rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]

theorem shiftC (hn : n % 4 = 2) {x : Fin n → ZMod n} {π : Equiv.Perm (Fin n)} {k : ZMod n}
    (h : ∀ i, x (π i) = x i + k) (hs : ∑ i, x i = 1 + ((n / 2 : ℕ) : ZMod n)) : k = 0 := by
  by_contra hk
  obtain ⟨p, r, hpn, hp, -, h1, h2⟩ := shifted h hk
  haveI := Fact.mk hp
  rw [hs, map_add, map_one, map_natCast] at h1 h2
  by_cases hp2 : p = 2
  · subst hp2
    have h3 := h2 rfl
    simp at h3
  · have h3 := h1 hp2
    have h4 : p ∣ n / 2 := by
      have : p ∣ 2 * (n / 2) := by rwa [show 2 * (n / 2) = n by omega]
      exact (hp.dvd_mul.1 this).resolve_left
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h))
    rw [(ZMod.natCast_eq_zero_iff _ _).2 h4, add_zero] at h3
    exact one_ne_zero h3

/-- Either an invariant vector of odd weight exists, or a 2-colouring alternating along `π`. -/
theorem dich (π : Equiv.Perm (Fin n)) :
    (∃ v : Fin n → ZMod 2, (∀ i, v (π i) = v i) ∧ ∑ i, v i = 1) ∨
      ∃ z : Fin n → ZMod 2, ∀ i, z (π i) = z i + 1 := by
  let T : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) π - LinearMap.id
  by_cases h : (fun _ => 1 : Fin n → ZMod 2) ∈ LinearMap.range T
  · obtain ⟨z, hz⟩ := h
    refine Or.inr ⟨z, fun i => ?_⟩
    have := congrFun hz i
    simp only [T, LinearMap.sub_apply, LinearMap.funLeft_apply, Pi.sub_apply, LinearMap.id_apply] at this
    rw [← this]; ring
  · obtain ⟨f, hf1, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have hf' : ∀ x, f (fun i => x (π i)) = f x := by
      intro x
      have h1 : f (T x) ∈ (LinearMap.range T).map f := ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [hf, Submodule.mem_bot] at h1
      simp only [T, LinearMap.sub_apply, map_sub, LinearMap.id_apply] at h1
      exact sub_eq_zero.1 h1
    refine Or.inl ⟨fun i => f (Pi.single i 1), fun i => ?_, ?_⟩
    · show f _ = f _
      rw [← hf' (Pi.single (π i) 1)]
      congr 1; ext j
      simp [Pi.single_apply]
    · have h2 : (fun _ => 1 : Fin n → ZMod 2) = ∑ i, Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [h2, map_sum] at hf1
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hf1

def Fix (π : Equiv.Perm (Fin n)) (s : ZMod n) :=
  {x : Fin n → ZMod n // ∑ i, x i = s ∧ ∀ i, x (π i) = x i}

def Tw (π : Equiv.Perm (Fin n)) := {x : Fin n → ZMod n // ∑ i, x i = 1 ∧ ∃ k, ∀ i, x (π i) = x i + k}

instance (π : Equiv.Perm (Fin n)) (s : ZMod n) : Finite (Fix π s) := by unfold Fix; infer_instance

theorem translate (w : Fin n → ZMod n) (P Q : (Fin n → ZMod n) → Prop) (h : ∀ x, P x ↔ Q (x + w)) :
    Nat.card {x // P x} = Nat.card {x // Q x} :=
  Nat.card_congr ((Equiv.addRight w).subtypeEquiv h)

def e (n : ℕ) : ZMod n := if n % 4 = 2 then 1 + ((n / 2 : ℕ) : ZMod n) else 1

theorem free {x : Fin n → ZMod n} {π : Equiv.Perm (Fin n)} {k : ZMod n}
    (h : ∀ i, x (π i) = x i + k) (hs : ∑ i, x i = e n) : k = 0 := by
  unfold e at hs
  split_ifs at hs with hn
  · exact shiftC hn h hs
  · exact shiftA hn h hs

theorem mid (π : Equiv.Perm (Fin n)) : Nat.card (Tw π) = Nat.card (Fix π (e n)) := by
  unfold e
  split_ifs with hn
  swap
  · apply translate 0
    intro x
    rw [add_zero]
    refine and_congr_right fun hs => ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨0, by simpa using h⟩⟩
    rw [shiftA hn hk hs] at hk; simpa using hk
  have h2n : 2 ∣ n := by omega
  have hodd : ((n / 2 : ℕ) : ZMod 2) = 1 := odd_cast (by omega)
  let φ : ZMod 2 →+ ZMod n := AddMonoidHom.mk' (fun a => if a = 0 then 0 else ((n / 2 : ℕ) : ZMod n)) (by
    have h0 : ∀ a b : ZMod 2, (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
      decide
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    intro a b
    rcases h0 a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h11, half_add hn])
  have hφ : φ 1 = ((n / 2 : ℕ) : ZMod n) := by simp [φ, AddMonoidHom.mk'_apply]
  let ψ := ZMod.castHom h2n (ZMod 2)
  rcases dich π with ⟨v, hv, hv1⟩ | ⟨z, hz⟩
  · apply translate (fun i => φ (v i))
    intro x
    simp only [Pi.add_apply, Finset.sum_add_distrib, ← map_sum, hv1, hφ, hv, add_left_inj]
    refine and_congr_right fun hs => ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨0, by simpa using h⟩⟩
    rcases shiftB hn hk hs with rfl | rfl
    · simpa using hk
    · exfalso
      have h1 := Equiv.sum_comp π (fun i => v i * ψ (x i))
      have h2 : ∀ i, v (π i) * ψ (x (π i)) = v i * ψ (x i) + v i := fun i => by
        rw [hv, hk, map_add, map_natCast, hodd]; ring
      simp only [h2, Finset.sum_add_distrib, hv1] at h1
      simp at h1
  · apply translate (fun i => φ (z i))
    intro x
    simp only [Pi.add_apply, Finset.sum_add_distrib, ← map_sum, hφ, hz, map_add, add_left_inj,
      sum_two z π hz, hodd]
    refine and_congr_right fun hs => ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨-((n / 2 : ℕ) : ZMod n), fun i => ?_⟩⟩
    · rcases shiftB hn hk hs with rfl | rfl
      · exfalso
        have h1 := Equiv.sum_comp π (fun i => z i * ψ (x i))
        have h2 : ∀ i, z (π i) * ψ (x (π i)) = z i * ψ (x i) + ψ (x i) := fun i => by
          rw [hz, hk, add_zero]; ring
        simp only [h2, Finset.sum_add_distrib, ← map_sum, hs, map_one] at h1
        simp at h1
      · intro i
        rw [hk]
        linear_combination half_add hn
    · linear_combination h i

theorem left (π : Equiv.Perm (Fin n)) : chi n 1 π * n = Nat.card (Tw π) := by
  have hc : ∀ m : ℕ, m * n = m * Nat.card (ZMod n) := fun m => by simp
  rw [hc]
  unfold chi
  rw [← Nat.card_prod]
  have hfix : ∀ q : Cls n 1, act n 1 π q = q ↔ ∃ k, ∀ i, q.out.1 (π i) = q.out.1 i + k := by
    intro q
    conv_lhs => rw [← Quotient.out_eq q]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := Quotient.exact h
      exact ⟨-t, fun i => by rw [ht i]; simp⟩
    · rintro ⟨k, hk⟩
      exact Quotient.sound ⟨-k, fun i => by simp [hk i]⟩
  refine Nat.card_congr (Equiv.ofBijective
    (fun a : {q : Cls n 1 // act n 1 π q = q} × ZMod n =>
      (⟨fun i => a.1.1.out.1 i + a.2, ?_, ?_⟩ : Tw π)) ⟨?_, ?_⟩)
  · rw [Finset.sum_add_distrib, a.1.1.out.2]; simp
  · obtain ⟨k, hk⟩ := (hfix a.1.1).1 a.1.2
    exact ⟨k, fun i => by beta_reduce; rw [hk]; ring⟩
  · rintro ⟨⟨q, hq⟩, t⟩ ⟨⟨q', hq'⟩, t'⟩ h
    have h1 : ∀ i, q.out.1 i + t = q'.out.1 i + t' := fun i => congrFun (congrArg Subtype.val h) i
    have h2 : q = q' := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound ⟨t - t', fun i => by linear_combination -(h1 i)⟩
    subst h2
    have h3 := h1 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    rw [add_left_cancel h3]
  · rintro ⟨x, hs, k, hk⟩
    let q : Cls n 1 := Quotient.mk _ ⟨x, hs⟩
    obtain ⟨t, ht⟩ : ∃ t, ∀ i, x i = q.out.1 i + t := Quotient.exact (Quotient.out_eq q)
    refine ⟨⟨⟨q, (hfix q).2 ⟨k, fun i => ?_⟩⟩, t⟩, ?_⟩
    · have := hk i
      rw [ht, ht] at this
      linear_combination this
    · exact Subtype.ext (funext fun i => (ht i).symm)

/-- Words with sum `s` up to rearrangement and adding constants. -/
def rel (s : ZMod n) : Setoid (Words n s) where
  r x y := ∃ (σ : Equiv.Perm (Fin n)) (t : ZMod n), ∀ i, y.1 i = x.1 (σ i) + t
  iseqv := ⟨fun _ => ⟨1, 0, by simp⟩,
    fun ⟨σ, t, h⟩ => ⟨σ⁻¹, -t, fun i => by rw [h]; simp⟩,
    fun ⟨σ, t, h⟩ ⟨τ, s, k⟩ => ⟨σ * τ, t + s, fun i => by rw [k, h, add_assoc]; rfl⟩⟩

theorem right : ∃ (N : ℕ) (f : Fin N → Fin n → ZMod n), ∀ π : Equiv.Perm (Fin n),
    (∑ j, youngChi n (f j) π) * n = Nat.card (Fix π (e n)) := by
  classical
  let Q := Quotient (rel (n := n) (e n))
  haveI : Finite Q := Quotient.finite _
  let eq : Q ≃ Fin (Nat.card Q) := Finite.equivFin Q
  let f : Fin (Nat.card Q) → Fin n → ZMod n := fun j => (eq.symm j).out.1
  refine ⟨Nat.card Q, f, fun π => ?_⟩
  have hc : ∀ m : ℕ, m * n = m * Nat.card (ZMod n) := fun m => by simp
  rw [hc]
  unfold youngChi
  rw [← Nat.card_sigma, ← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective
    (fun a : (Σ j, {g : Fin n → ZMod n // (∃ σ : Equiv.Perm (Fin n), g = f j ∘ σ) ∧ g ∘ π = g}) × ZMod n =>
      (⟨fun i => a.1.2.1 i + a.2, ?_, ?_⟩ : Fix π (e n))) ⟨?_, ?_⟩)
  · obtain ⟨⟨j, g, ⟨σ, rfl⟩, hg⟩, t⟩ := a
    rw [Finset.sum_add_distrib]
    have := (Equiv.sum_comp σ (f j)).trans (eq.symm j).out.2
    simp only [Function.comp_apply, this]; simp
  · exact fun i => by beta_reduce; rw [show a.1.2.1 (π i) = a.1.2.1 i from congrFun a.1.2.2.2 i]
  · rintro ⟨⟨j, g, ⟨σ, rfl⟩, hg⟩, t⟩ ⟨⟨j', g', ⟨σ', rfl⟩, hg'⟩, t'⟩ h
    have h1 : ∀ i, f j (σ i) + t = f j' (σ' i) + t' := fun i => congrFun (congrArg Subtype.val h) i
    have h2 : j = j' := by
      apply eq.symm.injective
      rw [← Quotient.out_eq (eq.symm j), ← Quotient.out_eq (eq.symm j')]
      refine Quotient.sound ⟨σ * σ'⁻¹, t - t', fun i => ?_⟩
      have := h1 (σ'⁻¹ i)
      rw [show σ' (σ'⁻¹ i) = i from Equiv.apply_symm_apply σ' i] at this
      show f j' i = f j (σ (σ'⁻¹ i)) + (t - t')
      linear_combination -this
    subst h2
    have h3 : t' - t = 0 := by
      refine free (x := f j) (π := σ * σ'⁻¹) (fun i => ?_) (eq.symm j).out.2
      have := h1 (σ'⁻¹ i)
      rw [show σ' (σ'⁻¹ i) = i from Equiv.apply_symm_apply σ' i] at this
      show f j (σ (σ'⁻¹ i)) = f j i + (t' - t)
      linear_combination this
    have h4 : t' = t := sub_eq_zero.1 h3
    subst h4
    have h5 : f j ∘ σ = f j ∘ σ' := funext fun i => add_right_cancel (h1 i)
    simp only [h5]
  · rintro ⟨x, hs, hx⟩
    let q : Q := Quotient.mk _ ⟨x, hs⟩
    obtain ⟨σ, t, ht⟩ : ∃ (σ : Equiv.Perm (Fin n)) (t : ZMod n), ∀ i, x i = q.out.1 (σ i) + t :=
      Quotient.exact (Quotient.out_eq q)
    have hf : f (eq q) = q.out.1 := by simp only [f, Equiv.symm_apply_apply]
    refine ⟨⟨⟨eq q, q.out.1 ∘ σ, ⟨σ, by rw [hf]⟩, funext fun i => ?_⟩, t⟩, ?_⟩
    · have := hx i
      rw [ht, ht] at this
      exact add_right_cancel this
    · exact Subtype.ext (funext fun i => (ht i).symm)

end PSp

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_04134_c2.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨N, f, h⟩ := PSp.right (n := n)
  exact ⟨N, f, fun π => Nat.eq_of_mul_eq_mul_right hn
    ((PSp.left π).trans ((PSp.mid π).trans (h π).symm))⟩
