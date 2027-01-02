import OMAStatements.S_mo_322707_c2

open OMA.S_mo_322707_c2 MvPolynomial
noncomputable section
namespace MO322707
variable {R : Type} [CommRing R]

def A (x y z : R) := 2842*x^2 + x*(-2195*y-22778*z-777) +
  2057*y^2 + 2452*y*z + 709*y - 1960*z
def B (y z : R) := 36*y-4560*z-108
def U (x y z : R) := 37828*x^2 + x*(-6412*y-185612*z-5243) +
  21651*y^2 + 25757*y*z + 7910*y + 2520*z^2 - 15120*z
def V (y z : R) := 336*y-37176*z-1428
def H (x y z : R) := A x y z * V y z - U x y z * B y z

lemma first (x y z : R) : F x y z = A x y z*(x+y)+B y z*y^2 := by
  unfold F N D A B
  ring
lemma second (x y z : R) : P x y z = U x y z*(x+y)+V y z*y^2 := by
  unfold P P₀ P₁ P₂ U V
  ring

lemma det (x y z : R) :
    H x y z*y^2 = A x y z*P x y z - U x y z*F x y z := by
  rw [first, second, H]
  ring

lemma nonred : ¬ IsReduced (Poly ⧸ equations) := by
  intro hr
  let x : Poly := X 0
  let y : Poly := X 1
  let z : Poly := X 2
  have hf : F x y z ∈ equations := Ideal.subset_span (Set.mem_insert _ _)
  have hp : P x y z ∈ equations := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hn : IsNilpotent (Ideal.Quotient.mk equations (H x y z * y)) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem,
        show (H x y z*y)^2 = H x y z*(H x y z*y^2) by ring, det]
    exact equations.mul_mem_left _ (equations.sub_mem
      (equations.mul_mem_left _ hp) (equations.mul_mem_left _ hf))
  let e : DualNumber ℂ := TrivSqZeroExt.inr 1
  have he : e^2 = 0 := by
    rw [sq]
    exact TrivSqZeroExt.inr_mul_inr ℂ _ _
  let φ := aeval (![-e,e,1] : Fin 3 → DualNumber ℂ) (R := ℂ)
  have hx : φ x = -e := by simp [φ,x]
  have hy : φ y = e := by simp [φ,y]
  have hz : φ z = 1 := by simp [φ,z]
  have hk : equations ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    intro t ht
    change φ t = 0
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · change φ (F x y z) = 0
      rw [first]
      simp [hx,hy,he]
    · obtain rfl := Set.mem_singleton_iff.mp ht
      change φ (P x y z) = 0
      rw [second]
      simp [hx,hy,he]
  have bad : φ (H x y z * y) = 0 := hk (Ideal.Quotient.eq_zero_iff_mem.mp hn.eq_zero)
  rw [map_mul, hy] at bad
  have h := congrArg TrivSqZeroExt.snd bad
  simp [TrivSqZeroExt.snd_mul, H,A,U,V,B,hx,hy,hz,e] at h
  have num (n : ℕ) : TrivSqZeroExt.fst (φ (n : Poly)) = (n : ℂ) := by
    rw [map_natCast, TrivSqZeroExt.fst_natCast]
  rw [show TrivSqZeroExt.fst (φ 1960) = (1960 : ℂ) from num 1960,
      show TrivSqZeroExt.fst (φ 37176) = (37176 : ℂ) from num 37176,
      show TrivSqZeroExt.fst (φ 1428) = (1428 : ℂ) from num 1428,
      show TrivSqZeroExt.fst (φ 2520) = (2520 : ℂ) from num 2520,
      show TrivSqZeroExt.fst (φ 15120) = (15120 : ℂ) from num 15120,
      show TrivSqZeroExt.fst (φ 4560) = (4560 : ℂ) from num 4560,
      show TrivSqZeroExt.fst (φ 108) = (108 : ℂ) from num 108] at h
  norm_num at h

lemma image_eq (x y z : ℂ) (hf : F x y z = 0) :
    plane x y = P x y z * D x y ^ 2 := by
  unfold F at hf
  unfold plane P
  rw [sub_eq_zero.mp hf]
  ring

lemma liftPoint (x y : ℂ) (hd : D x y ≠ 0) :
    plane x y = 0 ↔ ∃! z : ℂ, ![x,y,z] ∈ curve := by
  have mem (z : ℂ) : ![x,y,z] ∈ curve ↔ F x y z = 0 ∧ P x y z = 0 := by
    simp [curve]
  constructor
  · intro h
    let z := N x y / D x y
    have hf : F x y z = 0 := by unfold F z; field_simp; ring
    rw [image_eq x y z hf] at h
    refine ⟨z, (mem z).mpr ⟨hf,(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hd)⟩, ?_⟩
    intro w hw
    exact (eq_div_iff hd).mpr ((mul_comm _ _).trans (sub_eq_zero.mp ((mem w).mp hw).1).symm)
  · rintro ⟨z,hz,_⟩
    obtain ⟨hf,hp⟩ := (mem z).mp hz
    rw [image_eq x y z hf,hp,zero_mul]

lemma axis (p : Point) (hp : p ∈ curve) (hh : H (p 0) (p 1) (p 2) ≠ 0) :
    project p = (0,0) := by
  obtain ⟨hf,hp'⟩ := hp
  have h := det (p 0) (p 1) (p 2)
  rw [hf,hp',mul_zero,mul_zero,sub_zero] at h
  have hy : p 1 = 0 := IsNilpotent.eq_zero ⟨2, (mul_eq_zero.mp h).resolve_left hh⟩
  have hx : H (p 0) (p 1) (p 2)*(p 0+p 1) = 0 := by
    rw [H,sub_mul,mul_right_comm,mul_right_comm (U _ _ _)]
    rw [first,hy] at hf
    rw [second,hy] at hp'
    simp only [add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hf hp'
    simp [hy,hf,hp']
  have h0 := (mul_eq_zero.mp hx).resolve_left hh
  simp [project,hy,show p 0 = 0 by simpa [hy] using h0]

lemma many (S : Set Point) (hs : denseInCurve S) (c : ℂ) :
    ∃ p ∈ S, project p = (0,0) ∧ p 2 ≠ c := by
  by_contra! h
  let q : Poly := H (X 0) (X 1) (X 2) * (X 2 - C c)
  have ev (p : Point) : eval p q = H (p 0) (p 1) (p 2) * (p 2 - c) := by
    simp [q,H,A,B,U,V]
  have van : ∀ p ∈ S, eval p q = 0 := by
    intro p hp
    rw [ev]
    by_cases h0 : H (p 0) (p 1) (p 2) = 0
    · rw [h0,zero_mul]
    · rw [h p hp (axis p (hs.1 hp) h0),sub_self,mul_zero]
  have test (t : ℂ) : H 0 0 t * (t-c) = 0 := by
    have ht : ![0,0,t] ∈ curve := by simp [curve,F,N,D,P,P₀,P₁,P₂]
    simpa [ev] using hs.2 q van _ ht
  have h1 := test 1
  have h2 := test 2
  have a := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num [H,A,B,U,V]))
  have b := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num [H,A,B,U,V]))
  exact (by norm_num : (1 : ℂ) ≠ 2) (a.trans b.symm)

end MO322707

open MO322707 in
theorem OMA.solution : type_of% @OMA.S_mo_322707_c2.main := by
  refine ⟨nonred, ?_, liftPoint, ?_⟩
  · intro p hp
    rw [image_eq _ _ _ hp.1,hp.2,zero_mul]
  · intro S hs hi
    obtain ⟨p,hp,ep,_⟩ := many S hs 0
    obtain ⟨q,hq,eq,hne⟩ := many S hs (p 2)
    exact hne (congrFun (hi hq hp (eq.trans ep.symm)) 2)
end
