import OMAStatements.S_mo_459869

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  refine ⟨fun u v hu hv huv => ?_, ?_, by norm_num⟩
  · rw [div_le_iff₀ huv]
    constructor <;> intro h <;> linarith
  · norm_num [intervalIntegral.integral_div, integral_id]
