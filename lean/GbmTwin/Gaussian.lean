import Mathlib

/-!
# The Gaussian identity

For `X` normal with mean `0` and variance `v`, `E[sign (a v - X) exp (a X)] = 0` for every real
`a`: the exponential weight moves the centre of `X` to `a v`, and the sign is odd about `a v`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GbmTwin

lemma measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma abs_sign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- The tilted centred Gaussian density is symmetric about `a v`. -/
lemma tilt_symm (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v (2 * (a * v) - x) * Real.exp (a * (2 * (a * v) - x)) =
      gaussianPDFReal 0 v x * Real.exp (a * x) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Gaussian identity.** `E[sign (a v - X) exp (a X)] = 0` for `X ~ N(0, v)`. -/
theorem integral_sign_mul_exp (a : ℝ) (v : ℝ≥0) :
    ∫ x, Real.sign (a * v - x) * Real.exp (a * x) ∂gaussianReal 0 v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  rw [integral_gaussianReal_eq_integral_smul hv]
  set F : ℝ → ℝ := fun x ↦
    gaussianPDFReal 0 v x • (Real.sign (a * v - x) * Real.exp (a * x)) with hF
  have hodd : ∀ x, F (2 * (a * v) - x) = - F x := by
    intro x
    have h1 : a * v - (2 * (a * v) - x) = -(a * v - x) := by ring
    simp only [hF, smul_eq_mul, h1, Real.sign_neg]
    have := tilt_symm a hv x
    linear_combination (- Real.sign (a * v - x)) * this
  have h := integral_sub_left_eq_self F volume (2 * (a * v))
  simp only [hodd, integral_neg] at h
  linarith

/-- The form used in the paper: interval length `l`, tilt `n σ`. -/
theorem integral_sign_mul_exp_nat (n : ℕ) (σ : ℝ) (l : ℝ≥0) :
    ∫ x, Real.sign (n * σ * l - x) * Real.exp (n * σ * x) ∂gaussianReal 0 l = 0 :=
  integral_sign_mul_exp (n * σ) l

end GbmTwin
