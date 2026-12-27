import GbmTwin.Product

/-!
# Interval lengths

The condition `l_n ≥ c log n / n ^ 2` eventually, with `c > 2 / σ ^ 2`, implies the summability used
in the Borel-Cantelli step, and intervals with such lengths fit below any positive date.
-/

open Filter Topology Asymptotics
open scoped NNReal

namespace GbmTwin

noncomputable section

/-- The logarithmic length condition implies summability of the tail bounds. -/
theorem lengthsOK_of_log {σ c : ℝ} (hσ : 0 < σ) (hc : 2 / σ ^ 2 < c) {b : ℕ → ℝ≥0}
    (h : ∀ᶠ n : ℕ in atTop, c * Real.log n / (n : ℝ) ^ 2 ≤ (b n : ℝ) - b (n + 1)) :
    LengthsOK σ b := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hp : 1 < c * σ ^ 2 / 2 := by
    rw [div_lt_iff₀ hσ2] at hc
    linarith
  refine Summable.of_norm_bounded_eventually_nat (Real.summable_one_div_nat_rpow.2 hp) ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_div, ← Real.rpow_neg hn0.le,
    Real.rpow_def_of_pos hn0]
  refine Real.exp_le_exp.2 ?_
  have h1 : c * Real.log n ≤ (n : ℝ) ^ 2 * ((b n : ℝ) - b (n + 1)) := by
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hσ2.le
  nlinarith

/-- The endpoints `T / √(n+1)`. -/
def sqrtPoints (T : ℝ≥0) (n : ℕ) : ℝ≥0 := T / NNReal.sqrt (n + 1)

lemma coe_sqrtPoints (T : ℝ≥0) (n : ℕ) : (sqrtPoints T n : ℝ) = T / √((n : ℝ) + 1) := by
  simp [sqrtPoints]

/-- For every `T > 0` there are infinitely many consecutive intervals below `T` whose lengths
satisfy the logarithmic condition for every constant `c`. -/
theorem exists_points {T : ℝ≥0} (hT : 0 < T) :
    ∃ b : ℕ → ℝ≥0, StrictAnti b ∧ b 0 = T ∧ ∀ c : ℝ,
      ∀ᶠ n : ℕ in atTop, c * Real.log n / (n : ℝ) ^ 2 ≤ (b n : ℝ) - b (n + 1) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨sqrtPoints T, ?_, by simp [sqrtPoints], fun c ↦ ?_⟩
  · intro p q hpq
    rw [← NNReal.coe_lt_coe, coe_sqrtPoints, coe_sqrtPoints]
    have : (p : ℝ) < q := by exact_mod_cast hpq
    exact div_lt_div_of_pos_left hT' (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  · set δ : ℝ := T / (16 * (|c| + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hlog := ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop).def hδ0
    filter_upwards [hlog, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := by linarith
    simp only [Function.comp, Real.norm_eq_abs, ← Real.sqrt_eq_rpow] at hn
    rw [abs_of_nonneg (Real.log_nonneg hn1'), abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    set r := √(n : ℝ) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hn0
    have hr2 : r ^ 2 = n := Real.sq_sqrt hn0.le
    rw [coe_sqrtPoints, coe_sqrtPoints]
    push_cast
    set y := √((n : ℝ) + 1) with hy
    set x := √((n : ℝ) + 1 + 1) with hx
    have hy0 : 0 < y := Real.sqrt_pos.2 (by positivity)
    have hx0 : 0 < x := Real.sqrt_pos.2 (by positivity)
    have hy2 : y ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    have hx2 : x ^ 2 = n + 1 + 1 := Real.sq_sqrt (by positivity)
    have hyx : y ≤ x := Real.sqrt_le_sqrt (by linarith)
    have hxr : x ≤ 2 * r := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hr2, hx2]
      linarith
    -- lower bound for the length
    have hlow : (T : ℝ) / (16 * r ^ 3) ≤ T / y - T / x := by
      have e : (T : ℝ) / y - T / x = T / (x * y * (x + y)) := by
        field_simp
        nlinarith
      rw [e]
      refine div_le_div_of_nonneg_left hT'.le (by positivity) ?_
      calc x * y * (x + y) ≤ (2 * r) * (2 * r) * (2 * r + 2 * r) := by gcongr <;> linarith
        _ = 16 * r ^ 3 := by ring
    refine le_trans ?_ hlow
    have h1 : c * Real.log n ≤ (T / 16) * r := by
      calc c * Real.log n ≤ (|c| + 1) * Real.log n :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (Real.log_nonneg hn1')
        _ ≤ (|c| + 1) * (δ * r) := by gcongr
        _ = (T / 16) * r := by rw [hδ]; field_simp
    have hden : (n : ℝ) ^ 2 = (r ^ 2) ^ 2 := by rw [hr2]
    rw [hden, div_le_div_iff₀ (by positivity) (by positivity)]
    calc c * Real.log n * (16 * r ^ 3) ≤ (T / 16) * r * (16 * r ^ 3) := by
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = T * (r ^ 2) ^ 2 := by ring

end

end GbmTwin
