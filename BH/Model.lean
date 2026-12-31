import BH.Normal
import BH.Bound
import BH.StepUp

/-! Formal statement and a one-sided Gaussian location family. The covariance
is specified by the law of every real linear projection. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace BH

abbrev Corr (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

noncomputable def quadratic (R : Corr n) (u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * R i j * u j

def positiveDefinite (R : Corr n) : Prop :=
  ∀ u : Fin n → ℝ, u ≠ 0 → 0 < quadratic R u

/-- Centered multivariate normal with covariance R, possibly singular.
A zero variance projection is a point mass in Mathlib. -/
def jointNormal (μ : Measure Ω) (Y : Ω → Fin n → ℝ) (R : Corr n) : Prop :=
  (∀ i, Measurable fun ω => Y ω i) ∧
  ∀ u : Fin n → ℝ, ∃ v : ℝ≥0, (v : ℝ) = quadratic R u ∧
    μ.map (fun ω => ∑ i, u i * Y ω i) = gaussianReal 0 v

/-- Standardize the Gaussian marginals, absorbing location and scale into
the individual increasing transforms. A common reversal is absorbed by -Y. -/
def negativeGaussian (μ : Measure Ω) (P : Ω → Fin n → ℝ) (R : Corr n) : Prop :=
  (∀ i, R i i = 1) ∧ (∀ i j, R i j = R j i) ∧ (∀ i j, i ≠ j → R i j ≤ 0) ∧
  ∃ (Y : Ω → Fin n → ℝ) (f : Fin n → ℝ → ℝ),
    jointNormal μ Y R ∧ (∀ i, Monotone (f i)) ∧ (∀ ω i, P ω i = f i (Y ω i))

/-- Section 5.1 uses exact uniform nulls. The upper bound in StepUp.lean
also works with the weaker super-uniform condition. -/
def uniformNull (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | X ω ≤ t} = t

/-- The alternatives have no marginal restriction beyond being p-values in [0,1]. -/
def admissible (μ : Measure Ω) (N : Finset (Fin n)) (P : Ω → Fin n → ℝ)
    (R : Corr n) : Prop :=
  (∀ i, Measurable fun ω => P ω i) ∧
  (∀ ω i, P ω i ∈ Icc (0 : ℝ) 1) ∧
  (∀ i ∈ N, uniformNull μ fun ω => P ω i) ∧
  negativeGaussian μ P R

/-- The proposed inequality in §7 of Chi, Ramdas and Wang (arXiv:2212.09706).
The extra predicate lets us also test a positive definite restriction. -/
def conjectureFor (extra : ∀ n, Corr n → Prop) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : ℝ), q ∈ Ioo (0 : ℝ) 1 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [NoAtoms μ]
    (N : Finset (Fin n)) (P : Ω → Fin n → ℝ) (R : Corr n),
    extra n R → admissible μ N P R →
      fdr μ q N P ≤ (N.card : ℝ) / n * simesBound q

def conjecture : Prop := conjectureFor (fun _ _ => True)

noncomputable def corr (ρ : ℝ) : Corr 2 := fun i j => if i = j then 1 else ρ

def residual (ρ : ℝ) : ℝ := Real.sqrt (1 - ρ ^ 2)

def latent (ρ : ℝ) (z : ℝ × ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then z.1 else ρ * z.1 + residual ρ * z.2

def shift (c : ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then Φ x else Φ (c + x)

def tests (c ρ : ℝ) (z : ℝ × ℝ) (i : Fin 2) : ℝ := shift c i (latent ρ z i)

@[simp] lemma tests_zero (c ρ : ℝ) (z : ℝ × ℝ) : tests c ρ z 0 = Φ z.1 := rfl

@[simp] lemma tests_one (c ρ : ℝ) (z : ℝ × ℝ) :
    tests c ρ z 1 = Φ (c + (ρ * z.1 + residual ρ * z.2)) := rfl

lemma residual_sq {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 0) :
    residual ρ ^ 2 = 1 - ρ ^ 2 := by
  exact Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])

theorem latent_law {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 0) :
    jointNormal plane (latent ρ) (corr ρ) := by
  constructor
  · intro i
    by_cases h : i = 0 <;> simp only [latent, h, if_true, if_false] <;> fun_prop
  intro u
  let a := u 0 + ρ * u 1
  let b := residual ρ * u 1
  refine ⟨⟨a^2 + b^2, by positivity⟩, ?_, ?_⟩
  · change a^2 + b^2 = _
    simp [quadratic, corr, Fin.sum_univ_two, a, b, mul_pow, residual_sq hρ]
    ring
  · have hfun : (fun z => ∑ i, u i * latent ρ z i) = fun z => a * z.1 + b * z.2 := by
      funext z
      simp [Fin.sum_univ_two, latent, a, b]
      ring
    rw [hfun]
    exact linear_law a b

lemma corr_posdef {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0) : positiveDefinite (corr ρ) := by
  intro u hu
  have he : quadratic (corr ρ) u = (u 0 + ρ * u 1)^2 + (1 - ρ^2) * (u 1)^2 := by
    simp [quadratic, Fin.sum_univ_two, corr]
    ring
  rw [he]
  have hpos : 0 < 1 - ρ^2 := by nlinarith [hρ.1, hρ.2]
  by_cases h : u 1 = 0
  · have h0 : u 0 ≠ 0 := fun hz => hu (funext (Fin.forall_fin_two.mpr ⟨hz, h⟩))
    simpa [h] using sq_pos_of_ne_zero h0
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hpos (sq_pos_of_ne_zero h))

lemma tests_measurable (c ρ : ℝ) (i : Fin 2) : Measurable (fun z => tests c ρ z i) := by
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨phi_continuous.measurable.comp measurable_fst,
    phi_continuous.measurable.comp (measurable_const.add
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))⟩

theorem tests_admissible (c : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 0) :
    admissible plane {0} (tests c ρ) (corr ρ) := by
  refine ⟨tests_measurable c ρ, ?_, ?_, ?_⟩
  · intro z i
    unfold tests shift
    split <;> exact Ioo_subset_Icc_self (phi_mem _)
  · intro i hi t ht
    simp only [Finset.mem_singleton] at hi
    subst i
    exact uniform_null ht
  · refine ⟨by simp [corr], by intros; simp [corr, eq_comm], ?_,
      latent ρ, shift c, latent_law hρ, ?_, fun _ _ => rfl⟩
    · intro i j hij
      simpa [corr, hij] using hρ.2
    · intro i x y h
      unfold shift
      split
      · exact phi_strict.monotone h
      · exact phi_strict.monotone (by linarith)

end BH
