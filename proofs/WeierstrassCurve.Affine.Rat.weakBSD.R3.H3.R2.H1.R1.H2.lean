import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H2
-- Credit: @vantawhiteout
-- A positive integral rank forces an element of infinite order.  If every element
-- were additively torsion, the ℤ-module would be torsion and hence have finrank zero.

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H2 := by
  intro A _ hfinrank
  have hnot : ¬ IsAddTorsion A := by
    intro ht
    have ht' : Module.IsTorsion ℤ A := isAddTorsion_iff_isTorsion_int.mp ht
    exact hfinrank (Module.IsTorsion.finrank_eq_zero ht')
  obtain ⟨a, ha⟩ := (not_isAddTorsion_iff A).mp hnot
  refine ⟨a, ?_⟩
  intro n hn hna
  exact ha (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hna⟩)
