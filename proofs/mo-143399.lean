import OMAStatements.S_mo_143399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  let I : Matrix (Fin 2) (Fin 2) K := !![0, a; 1, 0]
  let J : Matrix (Fin 2) (Fin 2) K := !![α, -a * t; t, -α]
  let q : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := I
      j := J
      k := I * J
      i_mul_i := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [I, Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | linear_combination hα | ring
      i_mul_j := rfl
      j_mul_i := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [I, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have hinj : Function.Injective q.liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e00 := congrFun (congrFun hx 0) 0
    have e01 := congrFun (congrFun hx 0) 1
    have e10 := congrFun (congrFun hx 1) 0
    have e11 := congrFun (congrFun hx 1) 1
    simp [q, QuaternionAlgebra.Basis.lift, I, J, Algebra.algebraMap_eq_smul_one] at e00 e01 e10 e11
    have h0' : (2 : K) * x.re = 0 := by linear_combination e00 + e11
    have h0 : x.re = 0 := (mul_eq_zero.1 h0').resolve_left h2
    have h1' : a * (x.imI - x.imJ * t - x.imK * α) = 0 := by linear_combination e01
    have hI' := (mul_eq_zero.1 h1').resolve_left ha
    have hI2 : (2 : K) * x.imI = 0 := by linear_combination hI' + e10
    have hI : x.imI = 0 := (mul_eq_zero.1 hI2).resolve_left h2
    have hP : x.imJ * t + x.imK * α = 0 := by linear_combination e10 - hI
    have hQ : x.imJ * α + x.imK * (a * t) = 0 := by linear_combination e00 - h0
    have hJ : x.imJ * b = 0 := by linear_combination α * hQ - a * t * hP - x.imJ * hα
    have hK : x.imK * b = 0 := by linear_combination α * hP - t * hQ - x.imK * hα
    ext
    · simpa using h0
    · simpa using hI
    · simpa using (mul_eq_zero.1 hJ).resolve_right hb
    · simpa using (mul_eq_zero.1 hK).resolve_right hb
  have hsurj : Function.Surjective q.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := q.liftHom.toLinearMap)
      (by rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp)).1 hinj
  exact ⟨AlgEquiv.ofBijective q.liftHom ⟨hinj, hsurj⟩⟩
