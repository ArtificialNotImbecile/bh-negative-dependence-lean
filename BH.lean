import BH.Limit

/-! A formal refutation of the BH conjecture for negative dependence in §7 of
Chi, Ramdas and Wang. The two-test construction is due to Roquain and Villers.
The refutation also holds on an open interval of negative correlations with a
positive definite correlation matrix, at every level in (0, 1/10]. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace BH

/-- The mean shift is strictly negative in the lower-tail convention. -/
theorem choose_shift {q : ℝ} (hq : 0 < q) (hsmall : q ≤ 1 / 10) :
    ∃ a b : ℝ, Φ a = q / 2 ∧ Φ b = q ∧ a + b < 0 := by
  obtain ⟨a, ha⟩ := exists_quantile (half_pos hq) (by linarith : q / 2 < 1)
  obtain ⟨b, hb⟩ := exists_quantile hq (by linarith)
  have ha0 : a < 0 := phi_strict.lt_iff_lt.mp (by rw [ha, phi_zero]; linarith)
  have hb0 : b < 0 := phi_strict.lt_iff_lt.mp (by rw [hb, phi_zero]; linarith)
  exact ⟨a, b, ha, hb, by linarith⟩

/-- Exact counterexamples at correlation -1 for 0 < q ≤ 1/10. -/
theorem exact_counterexample {q : ℝ} (hq : 0 < q) (hsmall : q ≤ 1 / 10) :
    ∃ c : ℝ, c < 0 ∧ admissible plane {0} (tests c (-1)) (corr (-1)) ∧
      fdr plane q {0} (tests c (-1)) = 3 * q / 4 ∧
      1 / 2 * simesBound q < fdr plane q {0} (tests c (-1)) := by
  obtain ⟨a, b, ha, hb, hc⟩ := choose_shift hq hsmall
  refine ⟨a + b, hc, tests_admissible _ (by norm_num), endpoint hq ha hb, ?_⟩
  rw [endpoint hq ha hb]
  linarith [simesBound_lt hq hsmall]

/-- The shift stays fixed as the correlation varies. This rules out a
positive definite repair of the proposed inequality. -/
theorem open_interval {q : ℝ} (hq : 0 < q) (hsmall : q ≤ 1 / 10) :
    ∃ c : ℝ, c < 0 ∧ ∃ r ∈ Ioc (-1 : ℝ) 0, ∀ ρ ∈ Ioo (-1 : ℝ) r,
      positiveDefinite (corr ρ) ∧ admissible plane {0} (tests c ρ) (corr ρ) ∧
      1 / 2 * simesBound q < 7 * q / 10 ∧ 7 * q / 10 < fdr plane q {0} (tests c ρ) := by
  obtain ⟨a, b, ha, hb, hc⟩ := choose_shift hq hsmall
  have hgood : {ρ | 7 * q / 10 < fdr plane q {0} (tests (a + b) ρ)} ∈ 𝓝[>] (-1 : ℝ) :=
    (fdr_limit hq ha hb).mono_left nhdsWithin_le_nhds
      (lt_mem_nhds (show 7 * q / 10 < 3 * q / 4 by linarith))
  obtain ⟨r, hr, h⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (by norm_num : (-1 : ℝ) < 0)).mp
    hgood
  refine ⟨a + b, hc, r, hr, ?_⟩
  intro ρ hρ
  have hi : ρ ∈ Ioo (-1 : ℝ) 0 := ⟨hρ.1, hρ.2.trans_le hr.2⟩
  exact ⟨corr_posdef hi, tests_admissible _ (Ioo_subset_Icc_self hi),
    by linarith [simesBound_lt hq hsmall], h hρ⟩

/-- The range of FDRs with one true null and a nonsingular, strictly
negatively correlated Gaussian representation. -/
def nonsingularValues (q : ℝ) : Set ℝ :=
  {v | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ NoAtoms μ ∧ ∃ (P : Ω → Fin 2 → ℝ) (ρ : ℝ),
      ρ ∈ Ioo (-1 : ℝ) 0 ∧ admissible μ {0} P (corr ρ) ∧ fdr μ q {0} P = v}

/-- Excluding the singular matrix leaves the sharp supremum unchanged. -/
theorem sharp_posdef {q : ℝ} (hq : 0 < q) (hsmall : q ≤ 1 / 10) :
    IsLUB (nonsingularValues q) (3 * q / 4) := by
  constructor
  · rintro _ ⟨Ω, m, μ, hμ, _, P, ρ, _, hadm, rfl⟩
    letI := m
    letI := hμ
    apply upper_two μ ⟨hq.le, by linarith⟩ P hadm.1
    exact fun t ht => (hadm.2.2.1 0 (by simp) t ht).le
  · intro bnd hbnd
    obtain ⟨a, b, ha, hb, _⟩ := choose_shift hq hsmall
    have ht := (fdr_limit hq ha hb).mono_left
      (show 𝓝[>] (-1 : ℝ) ≤ 𝓝 (-1 : ℝ) from nhdsWithin_le_nhds)
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with ρ hρ
    exact hbnd ⟨ℝ × ℝ, inferInstance, plane, inferInstance, inferInstance, tests (a + b) ρ, ρ,
      hρ, tests_admissible _ (Ioo_subset_Icc_self hρ), rfl⟩

/-- A single fixed level suffices to refute the universally quantified claim. -/
theorem refute_restriction (extra : ∀ n, Corr n → Prop)
    (he : ∀ ρ : ℝ, positiveDefinite (corr ρ) → extra 2 (corr ρ)) :
    ¬ conjectureFor extra := by
  intro h
  obtain ⟨c, _, r, hr, hbad⟩ := open_interval (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)
  obtain ⟨ρ, hρ⟩ := Set.nonempty_Ioo.mpr hr.1
  obtain ⟨hp, hadm, hlt, hgt⟩ := hbad ρ hρ
  have hb := h 2 (by decide) (1 / 20) (by norm_num) (ℝ × ℝ) plane {0} (tests c ρ)
    (corr ρ) (he _ hp) hadm
  have hv := hlt.trans hgt
  exact (not_le.mpr hv) (by simpa using hb)

theorem not_conjecture : ¬ conjecture :=
  refute_restriction _ (fun _ _ => trivial)

theorem not_conjecture_posdef : ¬ conjectureFor (fun _ R => positiveDefinite R) :=
  refute_restriction _ (fun _ h => h)

end BH
