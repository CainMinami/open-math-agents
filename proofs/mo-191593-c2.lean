import OMAStatements.S_mo_191593_c2

open OMA.S_mo_191593_c2 Finset
namespace Zar
variable {n : ℕ} {G : Graph n}

lemma trans (h : Free G) : Free (flip G) := by
  intro a b x y u v w t
  exact (h x y a b u w v t).symm

lemma swap (G : Graph n) : edges (flip G) = edges G := by
  unfold edges degree
  exact sum_comm

def common (G : Graph n) (x y : V n) : ℤ :=
  ∑ a, (if G x a then (1 : ℤ) else 0) * (if G y a then (1 : ℤ) else 0)

lemma count (h : Free G) (x y : V n) (hne : x ≠ y) :
    common G x y ≤ 1 ∧
    (common G x y = 1 → ∃! a, G x a = true ∧ G y a = true) := by
  by_cases he : ∃ a, G x a = true ∧ G y a = true
  · obtain ⟨a, u, v⟩ := he
    have uniq : ∀ b, G x b = true ∧ G y b = true → b = a :=
      fun b hb => (h x y b a hb.1 u hb.2 v).resolve_left hne
    refine ⟨?_, fun _ => ⟨a, ⟨u,v⟩, uniq⟩⟩
    unfold common
    rw [sum_eq_single a]
    · simp [u,v]
    · intro b _ hb
      by_cases w : G x b = true
      · have t : G y b ≠ true := fun t => hb (uniq b ⟨w,t⟩)
        simp [t]
      · simp [w]
    · simp
  · have hz : common G x y = 0 := by
      apply sum_eq_zero
      intro a _
      by_cases u : G x a = true
      · have v : G y a ≠ true := fun v => he ⟨a,u,v⟩
        simp [v]
      · simp [u]
    simp [hz]

abbrev sizeV (n : ℕ) : ℤ := (n : ℤ)*n+n+1

lemma total (G : Graph n) :
    ∑ x, ∑ y, common G x y = ∑ a, degree (flip G) a ^ 2 := by
  unfold common degree
  simp only [flip, sq, sum_mul, mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

def gap (G : Graph n) (x y : V n) : ℤ :=
  1 + (if x = y then degree G x - 1 else 0) - common G x y

lemma pos (h : Free G) (x y : V n) : 0 ≤ gap G x y := by
  by_cases e : x = y
  · subst y
    have d : common G x x = degree G x := by
      apply sum_congr rfl
      intro a _
      cases t : G x a <;> simp
    simp [gap,d]
  · simpa [gap,e] using (count h x y e).1

lemma identityZ (G : Graph n) :
    (∑ x, ∑ y, gap G x y) + (∑ a, (degree (flip G) a - ((n : ℤ)+1))^2) =
    (2*(n : ℤ)+1)*(sizeV n*(n+1)-edges G) := by
  have cardV : (↑(Fintype.card (V n)) : ℤ) = sizeV n := by
    simp [V,sizeV]
  have ga : ∑ x, ∑ y, gap G x y =
      sizeV n * sizeV n + (edges G - sizeV n) - ∑ a, degree (flip G) a ^ 2 := by
    rw [← total]
    simp [gap, sum_sub_distrib, sum_add_distrib, sizeV, edges]
    <;> ring
  have dev : ∀ a, (degree (flip G) a - ((n : ℤ)+1))^2 =
      degree (flip G) a ^ 2 - 2*((n : ℤ)+1)*degree (flip G) a + ((n : ℤ)+1)^2 :=
    fun a => by ring
  rw [ga]
  simp only [dev, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, cardV]
  have ee : ∑ a, degree (flip G) a = edges G := swap G
  rw [ee]
  unfold sizeV
  ring

lemma bound (h : Free G) :
    edges G ≤ sizeV n*(n+1) ∧
    (edges G = sizeV n*(n+1) →
      (∀ a, degree (flip G) a = (n : ℤ)+1) ∧
      (∀ x y, x ≠ y → ∃! a, G x a = true ∧ G y a = true)) := by
  have pg := fun x => sum_nonneg (s := univ) (fun y _ => pos h x y)
  have p := sum_nonneg (s := univ) (fun x _ => pg x)
  have q := sum_nonneg (s := univ) (fun a _ => sq_nonneg (degree (flip G) a - ((n : ℤ)+1)))
  have idz := identityZ G
  constructor
  · by_contra! gt
    have neg := mul_neg_of_pos_of_neg (show 0 < 2*(n : ℤ)+1 by positivity) (sub_neg.mpr gt)
    linarith
  intro eq
  rw [eq,sub_self,mul_zero] at idz
  have zp := (add_eq_zero_iff_of_nonneg p q).mp idz
  constructor
  · intro a
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
      (degree (flip G) i - ((n : ℤ)+1)))).mp zp.2 a (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · intro x y ne
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ => pg i)).mp zp.1 x (mem_univ _)
    have w := (sum_eq_zero_iff_of_nonneg (fun j _ => pos h x j)).mp z y (mem_univ _)
    apply (count h x y ne).2
    simp only [gap, if_neg ne, add_zero] at w
    exact (sub_eq_zero.mp w).symm

end Zar
open Zar

theorem OMA.solution : type_of% @OMA.S_mo_191593_c2.main := by
  classical
  intro n _
  let s := univ.filter (fun G : Graph n => Free G)
  have hs : s.Nonempty := by
    refine ⟨fun _ _ => false, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [Free]
  obtain ⟨G,hg,hm⟩ := exists_max_image s edges hs
  have h := (mem_filter.mp hg).2
  have top : ∀ H : Graph n, Free H → edges H ≤ edges G :=
    fun H f => hm H (mem_filter.mpr ⟨mem_univ _, f⟩)
  refine ⟨edges G, ⟨⟨G,h,rfl⟩, ?_⟩, (bound h).1, ?_⟩
  · rintro e ⟨H,f,rfl⟩
    exact top H f
  constructor
  · intro e
    obtain ⟨a,b⟩ := (bound h).2 e
    obtain ⟨c,d⟩ := (bound (trans h)).2 ((swap G).trans e)
    exact ⟨G,c,a,b,d⟩
  · rintro ⟨H,r,_,u,_⟩
    have f : Free H := by
      intro x y a b i j k l
      by_cases e : x = y
      · exact Or.inl e
      exact Or.inr ((u x y e).unique ⟨i,k⟩ ⟨j,l⟩)
    have t : edges H = sizeV n*(n+1) := by simp [edges,r,V,sizeV]
    exact le_antisymm (bound h).1 (t ▸ top H f)
