import OMAStatements.S_mo_121134

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1)
  · have h1 : (fun k : ℝ => -(1 + k)) =O[nhdsWithin (1:ℝ) {1}ᶜ] (fun _ => (1:ℝ)) := by
      have : ContinuousAt (fun k : ℝ => -(1 + k)) 1 := by fun_prop
      exact (this.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
    have h2 := h1.mul (Asymptotics.isBigO_refl (fun k : ℝ => 1 / (1 - k ^ 2)) (nhdsWithin (1:ℝ) {1}ᶜ))
    refine h2.congr' ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with k hk hk0
    have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
    have hk2 : 1 + k ≠ 0 := by linarith
    have hk3 : 1 - k ^ 2 ≠ 0 := by
      have : 1 - k ^ 2 = -((k - 1) * (1 + k)) := by ring
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero hk1 hk2)
    field_simp
    ring
  · norm_num
  · rw [Set.mem_uIcc]; left; constructor <;> norm_num
