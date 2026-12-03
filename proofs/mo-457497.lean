import OMAStatements.S_mo_457497

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  have h1 : ∀ s : Finset (Fin 2 → Bool),
      (∀ u ∈ s, ∀ v ∈ s, u ≠ v →
        2 ≤ 8 * OMA.S_mo_457497.distance u v ∧ 2 * OMA.S_mo_457497.distance u v ≤ 2) →
      s.card ≤ 2 := by
    decide +kernel
  have h2 : (∀ u ∈ ({![true, true], ![false, true]} : Finset (Fin 2 → Bool)),
      ∀ v ∈ ({![true, true], ![false, true]} : Finset (Fin 2 → Bool)), u ≠ v →
        2 ≤ 8 * OMA.S_mo_457497.distance u v ∧ 2 * OMA.S_mo_457497.distance u v ≤ 2) ∧
      ({![true, true], ![false, true]} : Finset (Fin 2 → Bool)).card = 2 := by
    decide +kernel
  exact ⟨h1, _, h2⟩
