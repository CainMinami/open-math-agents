import OMAStatements.S_mo_458299_c2

open OMA.S_mo_458299_c2
open OMA.S_mo_458299_c2.Prog

private theorem factorCube {M N P : ℕ} (T : Tensor M N P) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      (∑ p, ∑ q, (∑ i, T a i p * T c i q) * (∑ j, T b j p * T d j q))^2) =
    cube T := by
  unfold cube
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [pow_two]
  simp only [Finset.sum_mul, Finset.mul_sum]
  repeat' apply Finset.sum_congr rfl <;> intro _ _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_458299_c2.main := by
  intro M N P _ _ _
  let dot := fun (a c : Fin M) (p q : Fin P) =>
    loop fun i : Fin N => mul (load a i p) (load c i q)
  let e := loop fun a : Fin M => loop fun b : Fin M =>
    loop fun c : Fin M => loop fun d : Fin M =>
    square (loop fun p : Fin P => loop fun q : Fin P =>
      mul (dot a c p q) (dot b d p q))
  refine ⟨_, _, e, ?_, ?_, ?_, ?_⟩
  · intro T
    simpa only [e, dot, eval] using factorCube T
  · decide
  · intro h
    change 10 < N^2 * P^2
    rw [← mul_pow]
    nlinarith
  · ring
