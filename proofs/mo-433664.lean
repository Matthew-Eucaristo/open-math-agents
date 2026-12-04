import OMAStatements.S_mo_433664

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have hg : Filter.Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Filter.Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (nhds 0)
          (nhds (Real.pi * Real.sqrt (0 * (1 - 0)))) :=
        ((continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_id.mul (continuous_const.sub continuous_id)))).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos ht.1 (by linarith [ht.2])))
  refine (tendsto_inv_nhdsGT_zero.comp hg).congr (fun t => ?_)
  simp [Function.comp, one_div]
