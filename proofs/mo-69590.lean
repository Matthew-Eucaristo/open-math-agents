import OMAStatements.S_mo_69590

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨MeasureTheory.Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, hmap⟩
  have h1 : (MeasureTheory.Measure.dirac (0 : ℝ)).map f = MeasureTheory.Measure.dirac (hf.mk f 0) := by
    rw [MeasureTheory.Measure.map_congr hf.ae_eq_mk,
      MeasureTheory.Measure.map_dirac' hf.measurable_mk]
  rw [h1] at hmap
  have hy : ν {hf.mk f 0} = 1 := by
    rw [← hmap]
    simp
  apply one_ne_zero (α := ENNReal)
  rw [← hy]
  apply hν
  rw [comap_subtype_coe_apply measurableSet_Icc]
  simp
