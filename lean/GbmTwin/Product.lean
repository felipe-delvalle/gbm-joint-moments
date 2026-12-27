import GbmTwin.Brownian

/-!
# The infinite product of signs

Under a summability condition on the interval lengths almost surely only finitely many sign factors
differ from `1` (Borel-Cantelli), so the product over all intervals is a genuine finite product.
Dominated convergence carries the moment identity from finite products to the infinite one.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GbmTwin

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {σ : ℝ} {b : ℕ → ℝ≥0}

/-- The product of all sign factors along the path `w`. It is a `finprod`: the product of the
factors different from `1` when there are finitely many of them, and `1` otherwise. -/
def Zprod (σ : ℝ) (b : ℕ → ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ := ∏ᶠ n, sgn σ b n w

/-- The summability condition on the interval lengths `l_n = b n - b (n+1)`. -/
def LengthsOK (σ : ℝ) (b : ℕ → ℝ≥0) : Prop :=
  Summable fun n : ℕ ↦ Real.exp (-((n * σ) ^ 2 * ((b n : ℝ) - b (n + 1)) / 2))

lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma abs_Zprod_le (σ : ℝ) (b : ℕ → ℝ≥0) (w : ℝ≥0 → ℝ) : |Zprod σ b w| ≤ 1 :=
  finprod_induction (fun x ↦ |x| ≤ 1) (by simp)
    (fun _ _ hx hy ↦ abs_mul_le_one hx hy)
    (fun n ↦ abs_sgn_le σ b n w)

lemma abs_prod_sgn_le (σ : ℝ) (b : ℕ → ℝ≥0) (s : Finset ℕ) (w : ℝ≥0 → ℝ) :
    |∏ m ∈ s, sgn σ b m w| ≤ 1 :=
  Finset.prod_induction _ (fun x ↦ |x| ≤ 1) (fun _ _ hx hy ↦ abs_mul_le_one hx hy) (by simp)
    (fun n _ ↦ abs_sgn_le σ b n w)

/-- Chernoff bound for one interval. -/
lemma tail_bound (hW : IsPreBrownianReal W P) (hσ : 0 ≤ σ) (hb : StrictAnti b) (n : ℕ) :
    P.real {ω | n * σ * ((b n : ℝ) - b (n + 1)) ≤ W (b n) ω - W (b (n + 1)) ω} ≤
      Real.exp (-((n * σ) ^ 2 * ((b n : ℝ) - b (n + 1)) / 2)) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hl := hW.hasLaw_sub (b n) (b (n + 1))
  have hv := coe_nndist_eq (hb (Nat.lt_succ_self n)).le
  have hint : Integrable (fun ω ↦ Real.exp (n * σ * (W (b n) - W (b (n + 1))) ω)) P := by
    have h0 := integrable_exp_mul_gaussianReal (μ := 0)
      (v := nndist (b n).1 (b (n + 1)).1) (n * σ)
    rw [← hl.map_eq] at h0
    exact h0.comp_aemeasurable hl.aemeasurable
  have h := measure_ge_le_exp_mul_mgf (X := W (b n) - W (b (n + 1))) (t := n * σ)
    (n * σ * ((b n : ℝ) - b (n + 1))) (by positivity) hint
  rw [mgf_gaussianReal hl, hv, ← Real.exp_add] at h
  refine h.trans_eq ?_
  congr 1
  ring

/-- Almost surely all but finitely many sign factors are equal to `1`. -/
lemma ae_eventually_sgn (hW : IsPreBrownianReal W P) (hσ : 0 ≤ σ) (hb : StrictAnti b)
    (hl : LengthsOK σ b) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, sgn σ b n (W · ω) = 1 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hfin : ∑' n : ℕ, P {ω | n * σ * ((b n : ℝ) - b (n + 1)) ≤
      W (b n) ω - W (b (n + 1)) ω} ≠ ∞ := by
    refine ne_top_of_le_ne_top (Summable.tsum_ofReal_ne_top hl)
      (tsum_le_tsum fun n ↦ ?_)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (tail_bound hW hσ hb n)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with n hn
  have hn' : W (b n) ω - W (b (n + 1)) ω < n * σ * ((b n : ℝ) - b (n + 1)) := not_le.1 hn
  exact Real.sign_of_pos (sub_pos.2 hn')

lemma eventually_prod_eq {w : ℝ≥0 → ℝ} (h : ∀ᶠ n in atTop, sgn σ b n w = 1) :
    ∀ᶠ N in atTop, ∏ m ∈ Finset.range N, sgn σ b m w = Zprod σ b w := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N0] with N hN
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  intro m hm
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  exact hm (hN0 m (hN.trans (not_lt.1 hcon)))

lemma tendsto_prod {w : ℝ≥0 → ℝ} (h : ∀ᶠ n in atTop, sgn σ b n w = 1) :
    Tendsto (fun N ↦ ∏ m ∈ Finset.range N, sgn σ b m w) atTop (𝓝 (Zprod σ b w)) :=
  tendsto_const_nhds.congr' ((eventually_prod_eq h).mono fun _ hN ↦ hN.symm)

lemma aemeasurable_sgn {μ : Measure Ω} (mW : ∀ t, AEMeasurable (W t) μ) (n : ℕ) :
    AEMeasurable (fun ω ↦ sgn σ b n (W · ω)) μ :=
  measurable_sign.comp_aemeasurable (((mW _).sub (mW _)).const_sub _)

lemma aemeasurable_prod_sgn {μ : Measure Ω} (mW : ∀ t, AEMeasurable (W t) μ) (s : Finset ℕ) :
    AEMeasurable (fun ω ↦ ∏ m ∈ s, sgn σ b m (W · ω)) μ :=
  Finset.aemeasurable_fun_prod _ fun m _ ↦ aemeasurable_sgn mW m

lemma aemeasurable_Zprod {μ : Measure Ω} (mW : ∀ t, AEMeasurable (W t) μ)
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, sgn σ b n (W · ω) = 1) :
    AEMeasurable (fun ω ↦ Zprod σ b (W · ω)) μ :=
  aemeasurable_of_tendsto_metrizable_ae' (fun N ↦ aemeasurable_prod_sgn mW (Finset.range N))
    (h.mono fun _ hω ↦ tendsto_prod hω)

variable {ι : Type*} [Fintype ι]

/-- Exponentials of finite linear combinations of Brownian values are integrable. -/
lemma integrable_exp_sum (hW : IsPreBrownianReal W P) (σ : ℝ) (t : ι → ℝ≥0) (k : ι → ℕ) :
    Integrable (fun ω ↦ Real.exp (σ * ∑ i, k i * W (t i) ω)) P := by
  classical
  let I : Finset ℝ≥0 := Finset.univ.image t
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i, (k i : ℝ) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨t i, by simp [I]⟩
  have hG := (hW.isGaussianProcess.hasGaussianLaw I).map_fun L
  have hL : ∀ ω, L (I.restrict (W · ω)) = ∑ i, k i * W (t i) ω := by
    intro ω
    simp [L]
  simp only [hL] at hG
  have h0 := integrable_exp_mul_gaussianReal
    (μ := ∫ ω, ∑ i, k i * W (t i) ω ∂P)
    (v := (Var[fun ω ↦ ∑ i, k i * W (t i) ω; P]).toNNReal) σ
  rw [← hG.map_eq_gaussianReal] at h0
  exact h0.comp_aemeasurable hG.aemeasurable

/-- **Moment identity for the infinite product.** The product of all sign factors is orthogonal to
every exponential `exp (σ ∑ k i W (t i))` with natural powers `k i`. -/
theorem integral_Zprod_mul_exp (hW : IsPreBrownianReal W P) (hσ : 0 ≤ σ) (hb : StrictAnti b)
    (hl : LengthsOK σ b) (t : ι → ℝ≥0) (k : ι → ℕ) :
    ∫ ω, Zprod σ b (W · ω) * Real.exp (σ * ∑ i, k i * W (t i) ω) ∂P = 0 := by
  have mW t := hW.aemeasurable t
  obtain ⟨n, -, hn⟩ := integral_prod_sgn_mul_exp hW σ hb t k
  have hE := integrable_exp_sum hW σ t k
  have hlim : Tendsto (fun N ↦ ∫ ω, (∏ m ∈ Finset.range N, sgn σ b m (W · ω)) *
      Real.exp (σ * ∑ i, k i * W (t i) ω) ∂P) atTop
      (𝓝 (∫ ω, Zprod σ b (W · ω) * Real.exp (σ * ∑ i, k i * W (t i) ω) ∂P)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun ω ↦ Real.exp (σ * ∑ i, k i * W (t i) ω)) (fun N ↦ ?_) hE (fun N ↦ ?_) ?_
    · exact (aemeasurable_prod_sgn mW _).aestronglyMeasurable.mul hE.aestronglyMeasurable
    · refine .of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_prod_sgn_le _ _ _ _)
    · filter_upwards [ae_eventually_sgn hW hσ hb hl] with ω hω
      exact (tendsto_prod hω).mul_const _
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop n] with N hN
  exact (hn (Finset.range N) (Finset.mem_range.2 hN)).symm

/-- `Z` has mean zero. -/
lemma integral_Zprod (hW : IsPreBrownianReal W P) (hσ : 0 ≤ σ) (hb : StrictAnti b)
    (hl : LengthsOK σ b) : ∫ ω, Zprod σ b (W · ω) ∂P = 0 := by
  have h := integral_Zprod_mul_exp hW hσ hb hl (fun _ : Fin 0 ↦ (0 : ℝ≥0)) (fun _ ↦ 0)
  simpa using h

/-- Almost surely no sign factor vanishes. -/
lemma ae_abs_sgn (hW : IsPreBrownianReal W P) (hb : StrictAnti b) :
    ∀ᵐ ω ∂P, ∀ n, |sgn σ b n (W · ω)| = 1 := by
  refine ae_all_iff.2 fun n ↦ ?_
  have hl := hW.hasLaw_sub (b n) (b (n + 1))
  have hlt : b (n + 1) < b n := hb (Nat.lt_succ_self n)
  have hv : nndist (b n).1 (b (n + 1)).1 ≠ 0 := by
    intro h0
    have h1 := coe_nndist_eq hlt.le
    rw [h0] at h1
    have : (b (n + 1) : ℝ) < b n := by exact_mod_cast hlt
    simp only [NNReal.coe_zero] at h1
    linarith
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  set c : ℝ := n * σ * ((b n : ℝ) - b (n + 1))
  have h2 : ∀ᵐ x ∂(gaussianReal 0 (nndist (b n).1 (b (n + 1)).1)), x ∈ ({c}ᶜ : Set ℝ) :=
    compl_mem_ae_iff.2 (measure_singleton c)
  have h3 := (hl.ae_iff (p := fun x ↦ x ∈ ({c}ᶜ : Set ℝ))
    (measurableSet_setOfPred.1 (measurableSet_singleton c).compl)).2 h2
  filter_upwards [h3] with ω hω
  have hne : c - (W (b n) ω - W (b (n + 1)) ω) ≠ 0 := by
    intro h
    exact hω (by simp only [Set.mem_singleton_iff, Pi.sub_apply]; linarith)
  change |Real.sign (c - (W (b n) ω - W (b (n + 1)) ω))| = 1
  rcases lt_or_gt_of_ne hne with h | h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

/-- `Z` takes the values `1` and `-1` only, almost surely. -/
lemma ae_Zprod_sq (hW : IsPreBrownianReal W P) (hb : StrictAnti b) :
    ∀ᵐ ω ∂P, Zprod σ b (W · ω) * Zprod σ b (W · ω) = 1 := by
  filter_upwards [ae_abs_sgn (σ := σ) hW hb] with ω hω
  have h2 : |Zprod σ b (W · ω)| = 1 :=
    finprod_induction (fun x ↦ |x| = 1) (by simp)
      (fun x y hx hy ↦ by rw [abs_mul, hx, hy, one_mul]) hω
  rw [← abs_mul_abs_self, h2, one_mul]

end

end GbmTwin
