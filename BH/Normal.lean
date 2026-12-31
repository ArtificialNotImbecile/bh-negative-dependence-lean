import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The standard Gaussian CDF and a pair of independent standard normal variables.
All projection laws are obtained from the Gaussian characteristic function. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace BH

abbrev normal : Measure ℝ := gaussianReal 0 1
abbrev plane : Measure (ℝ × ℝ) := normal.prod normal
def Φ : ℝ → ℝ := cdf normal

instance normal_noAtoms : NoAtoms normal :=
  ⟨fun x => gaussianReal_absolutelyContinuous 0 (one_ne_zero) (measure_singleton x)⟩

lemma phi_strict : StrictMono Φ := by
  intro x y h
  have hpos : 0 < normal (Ioc x y) := by
    apply pos_of_ne_zero
    intro hzero
    have hz := gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hz
    linarith
  have hdiff := (cdf normal).measure_Ioc x y
  rw [measure_cdf] at hdiff
  rw [hdiff, ENNReal.ofReal_pos] at hpos
  exact sub_pos.mp hpos

lemma phi_continuous : Continuous Φ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hm := (cdf normal).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at hm
  apply (monotone_cdf normal).continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [StieltjesFunction.rightLim_eq]
  exact le_antisymm ((monotone_cdf normal).leftLim_le le_rfl) hm

lemma phi_mem (x : ℝ) : Φ x ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_lt (cdf_nonneg normal (x - 1)) (phi_strict (by linarith : x - 1 < x)),
   lt_of_lt_of_le (phi_strict (by linarith : x < x + 1)) (cdf_le_one normal (x + 1))⟩

lemma exists_quantile {p : ℝ} (hp : 0 < p) (hp' : p < 1) : ∃ x, Φ x = p := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot normal).eventually (gt_mem_nhds hp)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop normal).eventually (lt_mem_nhds hp')).exists
  exact intermediate_value_univ a b phi_continuous (show p ∈ Icc (Φ a) (Φ b) from ⟨ha.le, hb.le⟩)

lemma fst_preserving : MeasurePreserving Prod.fst plane normal := by
  refine ⟨measurable_fst, ?_⟩
  rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma fst_le (a : ℝ) : plane.real {z | z.1 ≤ a} = Φ a := by
  rw [Φ, cdf_eq_real]
  exact fst_preserving.measureReal_preimage measurableSet_Iic.nullMeasurableSet

lemma fst_lt (a : ℝ) : plane.real {z | z.1 < a} = Φ a := by
  rw [Φ, cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic (a := a) (μ := normal))]
  exact fst_preserving.measureReal_preimage measurableSet_Iio.nullMeasurableSet

lemma fst_ne_ae (a : ℝ) : ∀ᵐ z ∂plane, z.1 ≠ a := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact (fst_preserving.measure_preimage (measurableSet_singleton a).nullMeasurableSet).trans
    (measure_singleton a)

/-- Exact probability integral transform, including both endpoints. -/
theorem uniform_null {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    plane.real {z | Φ z.1 ≤ p} = p := by
  rcases hp.1.eq_or_lt with h | h
  · subst p
    simp [not_le.mpr (phi_mem _).1]
  rcases hp.2.eq_or_lt with g | g
  · subst p
    simp [le_of_lt (phi_mem _).2]
  obtain ⟨a, rfl⟩ := exists_quantile h g
  simp only [phi_strict.le_iff_le, fst_le]

/-- Gaussian law of a linear combination on the product probability space. -/
theorem linear_law (a b : ℝ) :
    plane.map (fun z => a * z.1 + b * z.2) =
    gaussianReal 0 ⟨a^2 + b^2, by positivity⟩ := by
  apply Measure.ext_of_charFun
  funext t
  have hm : Measurable (fun z : ℝ × ℝ => a * z.1 + b * z.2) := by fun_prop
  have hf : Continuous (fun x : ℝ => Complex.exp (t * (x : ℂ) * Complex.I)) := by fun_prop
  calc
    _ = charFun normal (t * a) * charFun normal (t * b) := by
      rw [charFun_apply_real, integral_map hm.aemeasurable hf.aestronglyMeasurable,
        charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
      congr 1
      simp
      ring

lemma phi_zero : Φ 0 = 1 / 2 := by
  have hn : MeasurePreserving (fun x : ℝ => -x) normal normal := by
    refine ⟨measurable_id.neg, ?_⟩
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
    have hv : (⟨(-1 : ℝ)^2, sq_nonneg _⟩ : ℝ≥0) = 1 := by ext; norm_num
    simpa [hv] using h
  have h := hn.measureReal_preimage (measurableSet_Iic (a := (0 : ℝ))).nullMeasurableSet
  have hset : (fun x : ℝ => -x) ⁻¹' (Iic 0) = Ici 0 := by ext; simp
  rw [hset, ← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic, measureReal_compl measurableSet_Iic,
    measureReal_univ_eq_one] at h
  rw [Φ, cdf_eq_real]
  linarith

end BH
