import OMAStatements.S_mo_390428

theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  intro C _ _ X Y f hi a h
  obtain ⟨i, hi⟩ := hi
  rw [← CategoryTheory.cancel_mono (CategoryTheory.CategoryStruct.comp i f),
    CategoryTheory.Category.id_comp]
  conv_rhs => rw [← h]
  rw [CategoryTheory.MonoidalCategory.rightUnitor_inv_naturality_assoc,
    CategoryTheory.MonoidalCategory.tensorHom_def']
  simp only [CategoryTheory.Category.assoc]
  rw [← CategoryTheory.MonoidalCategory.whisker_exchange_assoc,
    CategoryTheory.MonoidalCategory.rightUnitor_naturality,
    CategoryTheory.MonoidalCategory.rightUnitor_naturality_assoc,
    ← CategoryTheory.MonoidalCategory.unitors_equal,
    CategoryTheory.MonoidalCategory.leftUnitor_naturality_assoc,
    CategoryTheory.MonoidalCategory.unitors_equal, CategoryTheory.Iso.inv_hom_id_assoc]
