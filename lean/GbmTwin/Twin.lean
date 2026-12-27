import GbmTwin.Product

/-!
# The twin measure

`twin ε σ b W P` has density `1 + ε Z` with respect to `P`. Under it geometric Brownian motion
keeps every joint moment, but its finite-dimensional laws are no longer those of any geometric
Brownian motion.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GbmTwin

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {W' : ℝ≥0 → Ω' → ℝ}
  {σ ε : ℝ} {b : ℕ → ℝ≥0}

/-- Geometric Brownian motion `s₀ exp (σ W_t + m t)`. -/
def gbm (s₀ σ m : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  s₀ * Real.exp (σ * W t ω + m * t)

/-- The measure with density `1 + ε Z`. -/
def twin (ε σ : ℝ) (b : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal (1 + ε * Zprod σ b (W · ω))

lemma density_pos (hε : |ε| < 1) (w : ℝ≥0 → ℝ) : 0 < 1 + ε * Zprod σ b w := by
  have h : |ε * Zprod σ b w| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_Zprod_le _ _ _)).trans_lt hε
  linarith [(abs_lt.1 h).1]

section
variable (hW : IsPreBrownianReal W P) (hσ : 0 ≤ σ) (hb : StrictAnti b) (hl : LengthsOK σ b)
include hW hσ hb hl

lemma aem_Z : AEMeasurable (fun ω ↦ Zprod σ b (W · ω)) P :=
  aemeasurable_Zprod hW.aemeasurable (ae_eventually_sgn hW hσ hb hl)

lemma aem_density (ε : ℝ) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal (1 + ε * Zprod σ b (W · ω))) P :=
  (((aem_Z hW hσ hb hl).const_mul ε).const_add 1).ennreal_ofReal

lemma integrable_Z_mul {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun ω ↦ Zprod σ b (W · ω) * f ω) P := by
  refine hf.abs.mono' ((aem_Z hW hσ hb hl).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_Zprod_le _ _ _)

lemma integral_twin (hε : |ε| < 1) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, f ω ∂(twin ε σ b W P) = ∫ ω, f ω ∂P + ε * ∫ ω, Zprod σ b (W · ω) * f ω ∂P := by
  unfold twin
  rw [integral_withDensity_eq_integral_toReal_smul₀ (aem_density hW hσ hb hl ε)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h : ∀ ω, (ENNReal.ofReal (1 + ε * Zprod σ b (W · ω))).toReal • f ω =
      f ω + ε * (Zprod σ b (W · ω) * f ω) := by
    intro ω
    rw [ENNReal.toReal_ofReal (density_pos hε _).le, smul_eq_mul]
    ring
  simp_rw [h]
  rw [integral_add hf ((integrable_Z_mul hW hσ hb hl hf).const_mul ε), integral_const_mul]

lemma integrable_twin (hε : |ε| < 1) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable f (twin ε σ b W P) := by
  unfold twin
  rw [integrable_withDensity_iff_integrable_smul₀' (aem_density hW hσ hb hl ε)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hf.add ((integrable_Z_mul hW hσ hb hl hf).const_mul ε)).congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [ENNReal.toReal_ofReal (density_pos hε _).le, smul_eq_mul]
  ring

lemma isProbabilityMeasure_twin (hε : |ε| < 1) : IsProbabilityMeasure (twin ε σ b W P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hZ : Integrable (fun ω ↦ Zprod σ b (W · ω)) P := by
    simpa using integrable_Z_mul hW hσ hb hl (integrable_const (1 : ℝ))
  constructor
  rw [twin, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ 1 + ε * Zprod σ b (W · ω))
      ((integrable_const 1).add (hZ.const_mul ε)) (.of_forall fun ω ↦ (density_pos hε _).le),
    integral_add (integrable_const 1) (hZ.const_mul ε), integral_const_mul,
    integral_Zprod hW hσ hb hl]
  simp

omit hW hσ hb hl in
lemma twin_ac : twin ε σ b W P ≪ P := withDensity_absolutelyContinuous _ _

lemma ac_twin (hε : |ε| < 1) : P ≪ twin ε σ b W P :=
  withDensity_absolutelyContinuous' (aem_density hW hσ hb hl ε)
    (.of_forall fun _ ↦ (ENNReal.ofReal_pos.2 (density_pos hε _)).ne')

/-- `Z` has mean `ε` under the twin measure. -/
lemma integral_Z_twin (hε : |ε| < 1) :
    ∫ ω, Zprod σ b (W · ω) ∂(twin ε σ b W P) = ε := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hZ : Integrable (fun ω ↦ Zprod σ b (W · ω)) P := by
    simpa using integrable_Z_mul hW hσ hb hl (integrable_const (1 : ℝ))
  rw [integral_twin hW hσ hb hl hε hZ, integral_Zprod hW hσ hb hl,
    integral_congr_ae (ae_Zprod_sq hW hb)]
  simp

end

/-! ### Joint moments -/

section Moments
variable {ι : Type*} [Fintype ι]

/-- A joint moment integrand of geometric Brownian motion is a constant times an exponential. -/
lemma prod_gbm (s₀ σ m : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ι → ℝ≥0) (k : ι → ℕ) (ω : Ω) :
    ∏ i, gbm s₀ σ m W (t i) ω ^ k i =
      (∏ i, (s₀ * Real.exp (m * t i)) ^ k i) * Real.exp (σ * ∑ i, k i * W (t i) ω) := by
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gbm, Real.exp_add, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul (σ * W (t i) ω)]
  have : σ * (k i * W (t i) ω) = k i * (σ * W (t i) ω) := by ring
  rw [this]
  ring

lemma integrable_prod_gbm (hW : IsPreBrownianReal W P) (s₀ σ m : ℝ) (t : ι → ℝ≥0) (k : ι → ℕ) :
    Integrable (fun ω ↦ ∏ i, gbm s₀ σ m W (t i) ω ^ k i) P := by
  simp_rw [prod_gbm]
  exact (integrable_exp_sum hW σ t k).const_mul _

/-- `Z` is orthogonal to every joint moment. -/
theorem integral_Zprod_mul_moment (hW : IsPreBrownianReal W P) (hσ : 0 ≤ σ) (hb : StrictAnti b)
    (hl : LengthsOK σ b) (s₀ m : ℝ) (t : ι → ℝ≥0) (k : ι → ℕ) :
    ∫ ω, Zprod σ b (W · ω) * ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂P = 0 := by
  simp_rw [prod_gbm, mul_left_comm]
  rw [integral_const_mul, integral_Zprod_mul_exp hW hσ hb hl, mul_zero]

/-- **All joint moments agree.** -/
theorem moments_twin (hW : IsPreBrownianReal W P) (hσ : 0 ≤ σ) (hb : StrictAnti b)
    (hl : LengthsOK σ b) (hε : |ε| < 1) (s₀ m : ℝ) (t : ι → ℝ≥0) (k : ι → ℕ) :
    ∫ ω, ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂(twin ε σ b W P) =
      ∫ ω, ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂P := by
  rw [integral_twin hW hσ hb hl hε (integrable_prod_gbm hW s₀ σ m t k),
    integral_Zprod_mul_moment hW hσ hb hl, mul_zero, add_zero]

end Moments

end

end GbmTwin
