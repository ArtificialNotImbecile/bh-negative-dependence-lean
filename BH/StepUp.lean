import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Benjamini–Hochberg for a finite family. Rank r is feasible when at least r
p-values lie at or below r q / n. The maximal feasible rank includes ties. -/
noncomputable section

open MeasureTheory Set
namespace BH
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

def below (p : Fin n → ℝ) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i ≤ t

def rank (q : ℝ) (p : Fin n → ℝ) : ℕ :=
  ((Finset.range (n + 1)).filter fun r : ℕ =>
    r ≤ (below p (r * q / n)).card).sup id

def rejections (q : ℝ) (p : Fin n → ℝ) : Finset (Fin n) :=
  if rank q p = 0 then ∅ else below p (rank q p * q / n)

def fdp (q : ℝ) (N : Finset (Fin n)) (p : Fin n → ℝ) : ℝ :=
  let S := rejections q p
  ((N ∩ S).card : ℝ) / max (S.card : ℝ) 1

def fdr (μ : Measure Ω) (q : ℝ) (N : Finset (Fin n)) (P : Ω → Fin n → ℝ) : ℝ :=
  ∫ ω, fdp q N (P ω) ∂μ

def validNull (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | X ω ≤ t} ≤ t

/-- Pointwise FDP when only hypothesis 0 is a true null. -/
def two (q u v : ℝ) : ℝ :=
  if u ≤ q ∧ v ≤ q then 1 / 2 else if u ≤ q / 2 then 1 else 0

private lemma below_two (p : Fin 2 → ℝ) (t : ℝ) :
    below p t = if p 0 ≤ t then (if p 1 ≤ t then {0,1} else {0})
                else (if p 1 ≤ t then {1} else ∅) := by
  by_cases h : p 0 ≤ t <;> by_cases g : p 1 ≤ t <;>
    simp [below, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton, h, g]

private lemma rank_two (q : ℝ) (p : Fin 2 → ℝ) :
    rank q p = if p 0 ≤ q ∧ p 1 ≤ q then 2
      else if p 0 ≤ q / 2 ∨ p 1 ≤ q / 2 then 1 else 0 := by
  have h : 2 * q / 2 = q := by ring
  have h1 : 1 ≤ (below p (q / 2)).card ↔ p 0 ≤ q / 2 ∨ p 1 ≤ q / 2 := by
    rw [below_two]
    split_ifs <;> simp_all
  have h2 : 2 ≤ (below p q).card ↔ p 0 ≤ q ∧ p 1 ≤ q := by
    rw [below_two]
    split_ifs <;> simp_all
  simp only [rank, Finset.range_add_one, Finset.range_zero, Finset.filter_insert,
    Finset.filter_empty, Nat.cast_ofNat, Nat.cast_one, one_mul, h, h1, h2, zero_le,
    if_true]
  split_ifs <;> norm_num [Finset.sup_insert]

theorem fdp_two {q : ℝ} (hq : 0 ≤ q) (p : Fin 2 → ℝ) :
    fdp q {0} p = two q (p 0) (p 1) := by
  have h : 2 * q / 2 = q := by ring
  simp only [fdp, rejections, rank_two, two]
  by_cases both : p 0 ≤ q ∧ p 1 ≤ q
  · norm_num [both, both.1, both.2, h, below_two]
  by_cases hu : p 0 ≤ q / 2
  · have hv : ¬ p 1 ≤ q / 2 := fun hv => both ⟨by linarith, by linarith⟩
    norm_num [both, hu, hv, below_two]
  by_cases hv : p 1 ≤ q / 2 <;> norm_num [both, hu, hv, below_two]

lemma two_norm_le (q u v : ℝ) : ‖two q u v‖ ≤ 1 := by
  unfold two
  split_ifs <;> norm_num [Real.norm_eq_abs]

lemma two_measurable {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) (q : ℝ) :
    Measurable (fun ω => two q (u ω) (v ω)) := by
  exact Measurable.ite ((measurableSet_le hu measurable_const).inter
    (measurableSet_le hv measurable_const)) measurable_const
    (Measurable.ite (measurableSet_le hu measurable_const) measurable_const measurable_const)

/-- Integration of the two half-weight indicators used both for the upper bound
and for the exact value at correlation -1. -/
lemma integral_halves (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ ω, (A.indicator (1 : Ω → ℝ) ω + B.indicator (1 : Ω → ℝ) ω) / 2 ∂μ) =
      (μ.real A + μ.real B) / 2 := by
  have h (s : Set Ω) (hs : MeasurableSet s) : Integrable (s.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [integral_div, integral_add (h A hA) (h B hB), integral_indicator_one hA,
    integral_indicator_one hB]

theorem fdr_two (μ : Measure Ω) {q : ℝ} (hq : 0 ≤ q) (P : Ω → Fin 2 → ℝ) :
    fdr μ q {0} P = ∫ ω, two q (P ω 0) (P ω 1) ∂μ := by
  simp only [fdr, fdp_two hq]

/-- For K = 2, K₀ = 1, even arbitrary dependence cannot give a larger FDR.
The first p-value only needs to be super-uniform. -/
theorem upper_two (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (P : Ω → Fin 2 → ℝ)
    (hm : ∀ i, Measurable (fun ω => P ω i)) (h0 : validNull μ (fun ω => P ω 0)) :
    fdr μ q {0} P ≤ 3 * q / 4 := by
  let A := {ω | P ω 0 ≤ q / 2}
  let B := {ω | P ω 0 ≤ q}
  have hA : MeasurableSet A := measurableSet_le (hm 0) measurable_const
  have hB : MeasurableSet B := measurableSet_le (hm 0) measurable_const
  have hA' : μ.real A ≤ q / 2 := h0 _ ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hB' : μ.real B ≤ q := h0 _ hq
  have hf : Integrable (fun ω => two q (P ω 0) (P ω 1)) μ :=
    (integrable_const (1 : ℝ)).mono' (two_measurable (hm 0) (hm 1) q).aestronglyMeasurable
      (ae_of_all _ fun _ => two_norm_le _ _ _)
  have h (s : Set Ω) (hs : MeasurableSet s) : Integrable (s.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [fdr_two μ hq.1]
  calc
    _ ≤ ∫ ω, (A.indicator (1 : Ω → ℝ) ω + B.indicator (1 : Ω → ℝ) ω) / 2 ∂μ := by
      apply integral_mono hf (((h A hA).add (h B hB)).div_const _)
      intro ω
      change two q (P ω 0) (P ω 1) ≤ (A.indicator (1 : Ω → ℝ) ω + B.indicator (1 : Ω → ℝ) ω) / 2
      by_cases h1 : P ω 0 ≤ q / 2
      · have h2 : P ω 0 ≤ q := by linarith [hq.1]
        simp [two, A, B, h1, h2, Set.indicator]
        split <;> norm_num
      by_cases h2 : P ω 0 ≤ q <;> simp [two, A, B, h1, h2, Set.indicator]
      split <;> norm_num
    _ ≤ 3 * q / 4 := by rw [integral_halves μ hA hB]; linarith

end BH
