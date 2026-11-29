import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R1
-- Credit: @vantawhiteout
-- H1 := ∀ p m : N, p.Prime → ¬ p ∣ m → m.factorization p = 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1.H1 := by
  intro p m hp hpm
  exact Nat.factorization_eq_zero_of_not_dvd hpm
