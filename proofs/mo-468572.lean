import OMAStatements.S_mo_468572

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  refine ⟨fun x z => ?_, fun I => ?_⟩
  · rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨WeakDual.CharacterSpace.equivAlgHom f, by
        rw [WeakDual.CharacterSpace.equivAlgHom_coe]; exact hf⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨WeakDual.CharacterSpace.equivAlgHom.symm φ, by
        rw [WeakDual.CharacterSpace.equivAlgHom_symm_coe]; exact hφ⟩
  · constructor
    · intro hI
      have hk : RingHom.ker I.toCharacterSpace = I :=
        (hI.eq_of_le (WeakDual.ker_isMaximal _).ne_top
          (fun a ha => (RingHom.mem_ker).2 (I.toCharacterSpace_apply_eq_zero_of_mem ha))).symm
      exact ⟨I.toCharacterSpace, hk, fun ψ hψ =>
        WeakDual.CharacterSpace.ext_ker (hψ.trans hk.symm)⟩
    · rintro ⟨φ, rfl, _⟩
      exact WeakDual.ker_isMaximal φ
