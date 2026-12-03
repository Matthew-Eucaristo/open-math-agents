import OMAStatements.S_mo_321849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  intro I x
  refine ⟨fun h => ?_, ?_⟩
  · have hm : Polynomial.X ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
    rw [Ideal.mem_span_singleton] at hm
    have hd := Polynomial.natDegree_le_of_dvd hm Polynomial.X_ne_zero
    simp at hd
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
