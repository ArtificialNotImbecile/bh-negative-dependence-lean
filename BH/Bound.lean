import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The right hand side of Chi–Ramdas–Wang (26), including the convention at and
above 1/e. The estimate uses slack so it only needs e < 3 and π > 3. -/

noncomputable section
namespace BH

def simesBound (q : ℝ) : ℝ :=
  if Real.exp 1 * q < 1 then
    min (q + 2 * q ^ 2 + 9 / 2 * q ^ 3 +
      (Real.exp 1 * q) ^ 4 / (Real.sqrt (8 * Real.pi) * (1 - Real.exp 1 * q))) 1
  else 1

theorem simesBound_le {q : ℝ} (hq : 0 < q) (hsmall : q ≤ 1 / 10) :
    simesBound q ≤ q + 2 * q ^ 2 + 9 / 2 * q ^ 3 + (3 * q) ^ 4 / (4 * (7 / 10)) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have heq : Real.exp 1 * q ≤ 3 * q := by gcongr
  have heq' : Real.exp 1 * q ≤ 3 / 10 := by linarith
  have hpi : 4 ≤ Real.sqrt (8 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have hden : (4 : ℝ) * (7 / 10) ≤ Real.sqrt (8 * Real.pi) * (1 - Real.exp 1 * q) :=
    mul_le_mul hpi (by linarith) (by norm_num) (by positivity)
  have ht : (Real.exp 1 * q) ^ 4 / (Real.sqrt (8 * Real.pi) * (1 - Real.exp 1 * q)) ≤
      (3 * q) ^ 4 / (4 * (7 / 10)) := by gcongr
  rw [simesBound, if_pos (show Real.exp 1 * q < 1 by linarith)]
  exact (min_le_left _ _).trans (add_le_add le_rfl ht)

theorem simesBound_lt {q : ℝ} (hq : 0 < q) (hsmall : q ≤ 1 / 10) :
    simesBound q < 13 / 10 * q := by
  have h2 : q ^ 2 ≤ q / 10 := by nlinarith
  have h3 : q ^ 3 ≤ q / 100 := by nlinarith [mul_le_mul_of_nonneg_left h2 hq.le]
  have h4 : q ^ 4 ≤ q / 1000 := by nlinarith [mul_le_mul_of_nonneg_left h3 hq.le]
  apply lt_of_le_of_lt (simesBound_le hq hsmall)
  rw [mul_pow]
  norm_num
  linarith only [hq, h2, h3, h4]

theorem five_percent_bound : 1 / 2 * simesBound (1 / 20) < 7 / 250 := by
  have h := simesBound_le (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)
  norm_num at h
  linarith

end BH
