import OMAReductions.R_oeis_a095017_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 := by
  intro n hle hge
  interval_cases n
  · exact ⟨3, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨5, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨11, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨17, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨41, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨71, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨137, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨269, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨521, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨1031, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨2081, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨4127, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨8219, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨16451, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨32801, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨65537, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨131111, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨262151, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨524351, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨1048889, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨2097257, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨4194581, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨8388617, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
  · exact ⟨16777289, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
