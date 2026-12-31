import BH.Model

/-! The least favourable two-test configuration and stability under perturbation.
We use lower-tail Gaussian p-values. The alternative mean is a + b, where
Φ a = q/2 and Φ b = q. See Roquain and Villers (2011), §4.1.2. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace BH

lemma opposite (a b : ℝ) (z : ℝ × ℝ) :
    tests (a + b) (-1) z 1 = Φ (a + b - z.1) := by
  simp [residual, sub_eq_add_neg]

/-- At correlation -1 the two thresholds line up. At z.1 = a the second
p-value equals q, so BH rejects both and the FDP is 1/2. -/
theorem endpoint_fdp {q a b : ℝ} (hq : 0 < q) (ha : Φ a = q / 2) (hb : Φ b = q)
    (z : ℝ × ℝ) :
    two q (tests (a + b) (-1) z 0) (tests (a + b) (-1) z 1) =
      ((if z.1 < a then (1 : ℝ) else 0) + (if z.1 ≤ b then 1 else 0)) / 2 := by
  have hab : a < b := phi_strict.lt_iff_lt.mp (by rw [ha, hb]; linarith)
  have h1 : Φ z.1 ≤ q ↔ z.1 ≤ b := by rw [← hb, phi_strict.le_iff_le]
  have h2 : Φ (a + b - z.1) ≤ q ↔ a ≤ z.1 := by
    rw [← hb, phi_strict.le_iff_le]
    constructor <;> intro <;> linarith
  have h3 : Φ z.1 ≤ q / 2 ↔ z.1 ≤ a := by rw [← ha, phi_strict.le_iff_le]
  rw [tests_zero, opposite]
  simp only [two, h1, h2, h3]
  rcases lt_or_ge z.1 a with h | h
  · norm_num [h, h.le, not_le.mpr h, (h.trans hab).le]
  by_cases h' : z.1 ≤ b
  · norm_num [h, h', not_lt.mpr h]
  · have h'' : ¬ z.1 ≤ a := fun g => h' (g.trans hab.le)
    norm_num [h', h'', not_lt.mpr h]

/-- Exact, finite-sample attainment of the arbitrary-dependence upper bound. -/
theorem endpoint {q a b : ℝ} (hq : 0 < q) (ha : Φ a = q / 2) (hb : Φ b = q) :
    fdr plane q {0} (tests (a + b) (-1)) = 3 * q / 4 := by
  let A := {z : ℝ × ℝ | z.1 < a}
  let B := {z : ℝ × ℝ | z.1 ≤ b}
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_const
  have hB : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  rw [fdr_two plane hq.le]
  calc
    _ = ∫ z, (A.indicator (1 : ℝ × ℝ → ℝ) z + B.indicator (1 : ℝ × ℝ → ℝ) z) / 2 ∂plane := by
      apply integral_congr_ae
      filter_upwards with z
      rw [endpoint_fdp hq ha hb]
      simp [A, B, Set.indicator]
    _ = 3 * q / 4 := by
      rw [integral_halves plane hA hB, show plane.real A = q / 2 from (fst_lt a).trans ha,
        show plane.real B = q from (fst_le b).trans hb]
      ring

lemma alternative_continuous (c : ℝ) (z : ℝ × ℝ) :
    Continuous (fun ρ => tests c ρ z 1) := by
  simp only [tests_one, residual]
  exact phi_continuous.comp (by fun_prop : Continuous
    (fun ρ : ℝ => c + (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)))

/-- The first p-value stays fixed. The only boundary that moves with ρ is
{second p-value = q}, a null event at the endpoint. -/
theorem fdr_limit {q a b : ℝ} (hq : 0 < q) (ha : Φ a = q / 2) (hb : Φ b = q) :
    Tendsto (fun ρ => fdr plane q {0} (tests (a + b) ρ)) (𝓝 (-1)) (𝓝 (3 * q / 4)) := by
  rw [← endpoint hq ha hb]
  simp only [fdr_two plane hq.le]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun ρ =>
      (two_measurable (tests_measurable _ ρ 0) (tests_measurable _ ρ 1) q).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ (fun _ => two_norm_le _ _ _)
  · exact integrable_const _
  filter_upwards [fst_ne_ae a] with z hz
  have hne : tests (a + b) (-1) z 1 ≠ q := by
    rw [opposite, ← hb, Ne, phi_strict.injective.eq_iff]
    exact fun h => hz (by linarith)
  have hc := (alternative_continuous (a + b) z).continuousAt (x := -1)
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with ρ hρ
    have hρ' : tests (a + b) ρ z 1 < q := hρ
    simp only [two, tests_zero, h.le, hρ'.le]
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with ρ hρ
    have hρ' : q < tests (a + b) ρ z 1 := hρ
    simp only [two, tests_zero, not_le.mpr h, not_le.mpr hρ']

end BH
