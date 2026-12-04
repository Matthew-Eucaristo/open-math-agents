import OMAStatements.S_mo_194272

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  refine ⟨fun v hv => (abs_eq zero_le_one).mp hv, fun a b => ?_⟩
  rw [Real.volume_Icc, max_sub_min_eq_abs, sub_neg_eq_add, add_comm]
