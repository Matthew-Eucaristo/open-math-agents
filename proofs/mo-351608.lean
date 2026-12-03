import OMAStatements.S_mo_351608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := congrFun (congrFun h 0) 0
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Y, Matrix.mul_apply, Fin.sum_univ_two] at e
    have e2 := congrArg Complex.im e
    norm_num at e2
  · have e := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at e
    norm_num at e
  · have e := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.Y, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at e
    have e2 := congrArg Complex.im e
    norm_num at e2
