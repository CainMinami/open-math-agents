import OMAStatements.S_mo_326406_c2

open Finset MonoidAlgebra OMA.S_mo_326406_c2

namespace Corrected326406

private lemma factor {R : Type} [CommRing R] (t : R)
    (h : ∀ x : R, t ∣ x ∨ IsUnit x) (n : ℕ) (x : R) :
    t ^ n ∣ x ∨ ∃ i : ℕ, ∃ y : R, IsUnit y ∧ x = t ^ i * y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rcases h x with ⟨z, rfl⟩ | hu
    · rcases ih z with hz | ⟨i, y, hy, rfl⟩
      · left
        rw [pow_succ']
        exact mul_dvd_mul_left t hz
      · exact Or.inr ⟨i+1, y, hy, by rw [pow_succ', mul_assoc]⟩
    · exact Or.inr ⟨0, x, hu, by simp⟩

variable {H : Type} [CommGroup H] [Fintype H] [IsCyclic H]

private instance charTwo : CharP (MonoidAlgebra (ZMod 2) H) 2 := by
  let f := algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) H)
  constructor
  intro n
  rw [← map_natCast f, map_eq_zero_iff f f.injective, ZMod.natCast_eq_zero_iff]

/- 在循环 2 群的模 2 群代数中，t = X(g) - 1 幂零，模 t 的剩余类只有 0 和 1。
   因而每个非零元都是 t 的幂乘以单位。取逆诱导的自同构保持理想 (t)，
   所以 σ(r) 整除 r，从 rσ(r) = 0 即得 r² = 0。 -/
private lemma squareZero (hn : ∃ n : ℕ, Fintype.card H = 2 ^ n)
    (r : MonoidAlgebra (ZMod 2) H)
    (hr : r * mapDomainRingHom (ZMod 2) (invMonoidHom : H →* H) r = 0) :
    r ^ 2 = 0 := by
  obtain ⟨n, hn⟩ := hn
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := H)
  let X := MonoidAlgebra.of (ZMod 2) H
  let t := X g - 1
  let σ := mapDomainRingHom (ZMod 2) (invMonoidHom : H →* H)
  have ht : t ^ (2 ^ n) = 0 := by
    unfold t
    rw [sub_pow_expChar_pow _ _ n (p := 2), ← map_pow, ← hn, pow_card_eq_one,
      map_one, one_pow, sub_self]
  have basis (a : H) : t ∣ X a - 1 := by
    obtain ⟨k, rfl⟩ := hg a
    rw [map_pow]
    simpa [t] using sub_dvd_pow_sub_pow (X g) 1 k
  have residue (x : MonoidAlgebra (ZMod 2) H) : t ∣ x ∨ t ∣ x - 1 := by
    induction x using MonoidAlgebra.induction_on with
    | of a => exact Or.inr (basis a)
    | add x y hx hy =>
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (dvd_add hx hy)
      · exact Or.inr (by rw [add_sub_assoc]; exact dvd_add hx hy)
      · right
        rw [add_comm, add_sub_assoc]
        exact dvd_add hy hx
      · left
        convert dvd_add hx hy using 1
        linear_combination CharTwo.add_self_eq_zero (1 : MonoidAlgebra (ZMod 2) H)
    | smul c x hx =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl <;> simp [hx]
  have localRing (x : MonoidAlgebra (ZMod 2) H) : t ∣ x ∨ IsUnit x := by
    rcases residue x with hx | ⟨y, hy⟩
    · exact Or.inl hx
    · have nil : IsNilpotent (x - 1) := ⟨2 ^ n, by rw [hy, mul_pow, ht, zero_mul]⟩
      exact Or.inr (by simpa using nil.isUnit_one_add)
  have hs : t ∣ σ t := by
    unfold t
    rw [map_sub, map_one]
    have e : σ (X g) = X g⁻¹ := by simp [σ, X, of_apply]
    rw [e]
    exact basis _
  rcases factor t localRing (2 ^ n) r with hd | ⟨i, y, hy, he⟩
  · rw [ht, zero_dvd_iff] at hd
    simp [hd]
  · have hd' : σ r ∣ r := by
      have ht' : σ t ∣ t := by
        have h := map_dvd σ hs
        have e : σ (σ t) = t := by
          simp only [t, map_sub, map_one]
          simp [σ, X, of_apply]
        rwa [e] at h
      rw [he, map_mul, map_pow]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd ht' i) (hy.map σ).dvd
    obtain ⟨w, hw⟩ := hd'
    rw [sq, show r * r = r * (σ r * w) from congrArg (r * ·) hw, ← mul_assoc]
    change r * σ r = 0 at hr
    rw [hr, zero_mul]

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {D : Finset G} {u : ℤ}

/- 按差分组求和，再用 Frobenius 将平方的系数还原为纤维计数。 -/
private lemma parity [DecidableEq H] (hD : Difference D u) (hu : Even u)
    (hn : ∃ n : ℕ, Fintype.card H = 2 ^ n) (f : G →* H) (z : H) :
    Even (D.filter (fun d => f d ^ 2 = z)).card := by
  let X := (MonoidAlgebra.of (ZMod 2) H).comp f
  let q : G × G → G := fun p => p.1 * p.2⁻¹
  have pairs (a : G) : Even ((D ×ˢ D).filter (fun p => q p = a)).card := by
    have e : Even (((D ×ˢ D).filter (fun p => q p = a)).card : ℤ) := by
      by_cases ha : a = 1
      · subst a
        have he : (D ×ˢ D).filter (fun p => q p = 1) = D.diag := by
          ext ⟨x,y⟩
          simp [q, mul_inv_eq_one]
          grind
        rw [he, diag_card, hD.1]
        exact (even_two.mul_right _).sub hu
      · rw [show (((D ×ˢ D).filter (fun p => q p = a)).card : ℤ) = u ^ 2 - u from hD.2 a ha, sq]
        exact (hu.mul_right _).sub hu
    simpa using e
  have zero : ∑ p ∈ D ×ˢ D, X (q p) = 0 := by
    rw [← sum_fiberwise (D ×ˢ D) q (fun p => X (q p))]
    apply sum_eq_zero
    intro a _
    rw [sum_congr rfl (g := fun _ => X a) (fun p hp => congrArg X (mem_filter.mp hp).2),
      sum_const, nsmul_eq_mul, (CharP.cast_eq_zero_iff _ 2 _).mpr (even_iff_two_dvd.mp (pairs a)),
      zero_mul]
  have hs : (∑ d ∈ D, X d) ^ 2 = 0 := by
    apply squareZero hn
    rw [map_sum, sum_mul, ← zero]
    rw [sum_product]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    change X a * _ = X (a * b⁻¹)
    rw [map_mul]
    simp [X, of_apply]
  change frobenius (MonoidAlgebra (ZMod 2) H) 2 (∑ d ∈ D, X d) = 0 at hs
  rw [map_sum] at hs
  have he : ∑ d ∈ D, MonoidAlgebra.single (f d ^ 2) (1 : ZMod 2) = 0 := by
    convert hs using 1
    apply sum_congr rfl
    intro a _
    change MonoidAlgebra.of (ZMod 2) H (f a ^ 2) = (MonoidAlgebra.of (ZMod 2) H (f a)) ^ 2
    rw [map_pow]
  have hc := congrArg (fun r : MonoidAlgebra (ZMod 2) H => r.coeff z) he
  simp only [coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single_apply, coeff_zero, Finsupp.zero_apply] at hc
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, card_filter]
  simpa [← sum_filter] using hc

/- 若 G 为循环 2 群，平方映射的每个非空纤维恰有两个元素。
   偶性迫使 D 在唯一的二阶元作用下不变，与非单位差的重数矛盾。 -/
private lemma obstruction (hG : (Fintype.card G : ℤ) = 4 * u ^ 2)
    (hD : Difference D u) (hu : Even u) (hn : ∃ n : ℕ, Fintype.card G = 2 ^ n)
    (hc : IsCyclic G) : False := by
  let _ : CommGroup G := IsCyclic.commGroup
  have hd : 2 ∣ Fintype.card G := by
    have : (2 : ℤ) ∣ Fintype.card G := by rw [hG]; exact ⟨2 * u ^ 2, by ring⟩
    exact_mod_cast this
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 hd
  have hne : t ≠ 1 := by intro e; simp [e] at ht
  have ht2 : t ^ 2 = 1 := by rw [← ht, pow_orderOf_eq_one]
  have roots : ({1, t} : Finset G) = univ.filter (fun x : G => x ^ 2 = 1) := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, ht2]
    · rw [card_pair (Ne.symm hne)]
      exact IsCyclic.card_pow_eq_one_le (by decide)
  have periodic (x : G) (hx : x ∈ D) : t * x ∈ D := by
    by_contra hnmem
    have he : D.filter (fun y => y ^ 2 = x ^ 2) = {x} := by
      ext y
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hy, he⟩
        have hm : y * x⁻¹ ∈ ({1, t} : Finset G) := by
          rw [roots]
          simp [mul_pow, inv_pow, he]
        simp only [mem_insert, mem_singleton, mul_inv_eq_one] at hm
        rcases hm with h | h
        · exact h
        · exact False.elim (hnmem (by rw [← h, inv_mul_cancel_right]; exact hy))
      · rintro rfl
        exact ⟨hx, rfl⟩
    have hp : Even (D.filter (fun y => y ^ 2 = x ^ 2)).card :=
      parity hD hu hn (MonoidHom.id G) (x ^ 2)
    rw [he, card_singleton] at hp
    exact absurd hp (by decide)
  have lb : D.card ≤ ((D ×ˢ D).filter (fun p => p.1 * p.2⁻¹ = t)).card := by
    apply card_le_card_of_injOn (fun x => (t * x, x))
    · intro x hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨periodic x hx, hx⟩, mul_inv_cancel_right _ _⟩
    · intro x _ y _ h
      exact congrArg Prod.snd h
  have lb' : (D.card : ℤ) ≤ ((D ×ˢ D).filter (fun p => p.1 * p.2⁻¹ = t)).card := by
    exact_mod_cast lb
  rw [hD.1, hD.2 t hne] at lb'
  have pos : (0 : ℤ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  linarith

end Corrected326406

open Corrected326406

theorem OMA.solution : type_of% @OMA.S_mo_326406_c2.main := by
  intro G _ _ _ D u hG hD _ he
  constructor
  · obtain ⟨ψ, g, he⟩ := he
    refine ⟨ψ, ψ.toEquiv.trans (Equiv.mulRight g), ψ.toEquiv, ?_, ?_⟩
    · intro x y
      change x⁻¹ * y ∈ D ↔ (ψ y)⁻¹ * (ψ x * g) ∈ D
      have e : x⁻¹ * y ∈ D ↔ ψ (x⁻¹ * y) ∈ D.image ψ :=
        by simp only [mem_image, ψ.injective.eq_iff, exists_eq_right]
      rw [e, he, map_mul, map_inv]
      constructor
      · intro h
        obtain ⟨_, ha, hxy⟩ := mem_image.mp h
        obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
        convert hd using 1
        calc
          _ = ((ψ x)⁻¹ * ψ y)⁻¹ * g := by group
          _ = d := by rw [← hxy]; group
      · intro h
        exact mem_image.mpr ⟨_, mem_image.mpr ⟨_, h, rfl⟩, by group⟩
    · intro t x
      change ψ (t * x) * g = ψ t * (ψ x * g) ∧ ψ (t * x) = ψ t * ψ x
      simp [mul_assoc]
  · intro hu
    exact ⟨fun _ _ _ _ _ hn f z => parity hD hu hn f z, obstruction hG hD hu⟩
