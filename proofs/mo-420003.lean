import OMAStatements.S_mo_420003

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    exact hcon v hne hv
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp at this
