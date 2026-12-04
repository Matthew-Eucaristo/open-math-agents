import OMAStatements.S_mo_208230

theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hm hd heq
  calc μ s + μ s = μ s + μ (f ⁻¹' s) := by rw [heq]
    _ = μ (s ∪ f ⁻¹' s) := (MeasureTheory.measure_union hd hm).symm
    _ ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
