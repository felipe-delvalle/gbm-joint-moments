import GbmTwin.Twin

/-!
# The finite-dimensional laws of the twin

The laws of the twins with different `ε` are different, and for `ε ≠ 0` they are not the laws of any
geometric Brownian motion, whatever its parameters.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GbmTwin

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {W' : ℝ≥0 → Ω' → ℝ}
  {σ ε : ℝ} {b : ℕ → ℝ≥0}

/-! ### The finite-dimensional laws differ -/

lemma aemeasurable_gbm {μ : Measure Ω} (mW : ∀ t, AEMeasurable (W t) μ) (s₀ σ m : ℝ) (t : ℝ≥0) :
    AEMeasurable (gbm s₀ σ m W t) μ :=
  (Real.measurable_exp.comp_aemeasurable (((mW t).const_mul σ).add_const _)).const_mul s₀

/-- If the finite-dimensional laws of two processes agree then so do the integrals of measurable
functions of finitely many coordinates. -/
lemma integral_eq_of_fdd {μ : Measure Ω} {μ' : Measure Ω'} {S : ℝ≥0 → Ω → ℝ} {S' : ℝ≥0 → Ω' → ℝ}
    (mS : ∀ t, AEMeasurable (S t) μ) (mS' : ∀ t, AEMeasurable (S' t) μ') (I : Finset ℝ≥0)
    (h : μ.map (fun ω ↦ I.restrict (S · ω)) = μ'.map (fun ω ↦ I.restrict (S' · ω)))
    {g : (I → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω, g (I.restrict (S · ω)) ∂μ = ∫ ω, g (I.restrict (S' · ω)) ∂μ' := by
  have m1 : AEMeasurable (fun ω ↦ I.restrict (S · ω)) μ := AEMeasurable.of_eval fun i ↦ mS i
  have m2 : AEMeasurable (fun ω ↦ I.restrict (S' · ω)) μ' := AEMeasurable.of_eval fun i ↦ mS' i
  rw [← integral_map (f := g) m1 hg.aestronglyMeasurable,
    ← integral_map (f := g) m2 hg.aestronglyMeasurable, h]

/-- Along the twin measure the finite products converge in mean to `ε`. -/
lemma tendsto_integral_prod_twin (hW : IsPreBrownianReal W P) (hσ : 0 ≤ σ) (hb : StrictAnti b)
    (hl : LengthsOK σ b) (hε : |ε| < 1) :
    Tendsto (fun N ↦ ∫ ω, ∏ m ∈ Finset.range N, sgn σ b m (W · ω) ∂(twin ε σ b W P)) atTop
      (𝓝 ε) := by
  have := isProbabilityMeasure_twin hW hσ hb hl hε
  have hac : twin ε σ b W P ≪ P := twin_ac
  have mW t : AEMeasurable (W t) (twin ε σ b W P) := (hW.aemeasurable t).mono_ac hac
  suffices key : Tendsto (fun N ↦ ∫ ω, ∏ m ∈ Finset.range N, sgn σ b m (W · ω) ∂(twin ε σ b W P))
      atTop (𝓝 (∫ ω, Zprod σ b (W · ω) ∂(twin ε σ b W P))) by
    rwa [integral_Z_twin hW hσ hb hl hε] at key
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (aemeasurable_prod_sgn mW _).aestronglyMeasurable) (integrable_const _)
    (fun N ↦ .of_forall fun ω ↦ abs_prod_sgn_le _ _ _ _) ?_
  filter_upwards [hac.ae_le (ae_eventually_sgn hW hσ hb hl)] with ω hω
  exact tendsto_prod hω

/-- Reads the value of the driving path off the price. -/
def readW (s₀ σ m : ℝ) (t : ℝ≥0) (x : ℝ) : ℝ := (Real.log (x / s₀) - m * t) / σ

lemma measurable_readW (s₀ σ m : ℝ) (t : ℝ≥0) : Measurable (readW s₀ σ m t) :=
  ((Real.measurable_log.comp (measurable_id.div_const _)).sub_const _).div_const _

lemma readW_gbm {s₀ : ℝ} (hs : 0 < s₀) (hσ : 0 < σ) (m : ℝ) (V : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    readW s₀ σ m t (gbm s₀ σ m V t ω) = V t ω := by
  have h : σ ≠ 0 := hσ.ne'
  rw [readW, gbm, mul_div_cancel_left₀ _ hs.ne', Real.log_exp, add_sub_cancel_right,
    mul_div_cancel_left₀ _ h]

/-- The dates needed for the first `N` sign factors. -/
def grid (b : ℕ → ℝ≥0) (N : ℕ) : Finset ℝ≥0 := (Finset.range (N + 1)).image b

lemma mem_grid (b : ℕ → ℝ≥0) {N j : ℕ} (h : j ≤ N) : b j ∈ grid b N :=
  Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))

/-- The product of the first `N` sign factors as a function of the prices on the grid. -/
def gridProd (s₀ σ m : ℝ) (b : ℕ → ℝ≥0) (N : ℕ) (x : grid b N → ℝ) : ℝ :=
  ∏ j ∈ Finset.range N,
    sgn σ b j (fun t ↦ if ht : t ∈ grid b N then readW s₀ σ m t (x ⟨t, ht⟩) else 0)

lemma measurable_gridProd (s₀ σ m : ℝ) (b : ℕ → ℝ≥0) (N : ℕ) :
    Measurable (gridProd s₀ σ m b N) := by
  refine Finset.measurable_fun_prod _ fun j _ ↦ ?_
  have hc : ∀ t : ℝ≥0, Measurable fun x : grid b N → ℝ ↦
      if ht : t ∈ grid b N then readW s₀ σ m t (x ⟨t, ht⟩) else 0 := by
    intro t
    split_ifs with ht
    · exact (measurable_readW s₀ σ m t).comp (measurable_pi_apply _)
    · exact measurable_const
  exact measurable_sign.comp (((hc _).sub (hc _)).const_sub _)

lemma gridProd_gbm {s₀ : ℝ} (hs : 0 < s₀) (hσ : 0 < σ) (m : ℝ) (b : ℕ → ℝ≥0) (N : ℕ)
    (V : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    gridProd s₀ σ m b N ((grid b N).restrict (gbm s₀ σ m V · ω)) =
      ∏ j ∈ Finset.range N, sgn σ b j (V · ω) := by
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  have m1 : b j ∈ grid b N := mem_grid b hj'.le
  have m2 : b (j + 1) ∈ grid b N := mem_grid b hj'
  simp only [sgn, m1, m2, dite_true, Finset.restrict_def, readW_gbm hs hσ]

/-- Twins with different `ε` have different finite-dimensional laws. -/
theorem eps_eq_of_fdd (hW : IsPreBrownianReal W P) (hW' : IsPreBrownianReal W' P') (hσ : 0 < σ)
    (hb : StrictAnti b) (hl : LengthsOK σ b) (hε : |ε| < 1) {ε' : ℝ} (hε' : |ε'| < 1)
    {s₀ : ℝ} (hs : 0 < s₀) (m : ℝ)
    (h : ∀ I : Finset ℝ≥0,
      (twin ε σ b W P).map (fun ω ↦ I.restrict (gbm s₀ σ m W · ω)) =
      (twin ε' σ b W' P').map (fun ω ↦ I.restrict (gbm s₀ σ m W' · ω))) : ε = ε' := by
  have h1 := tendsto_integral_prod_twin hW hσ.le hb hl hε
  have h2 := tendsto_integral_prod_twin hW' hσ.le hb hl hε'
  refine tendsto_nhds_unique (h1.congr fun N ↦ ?_) h2
  have mW t : AEMeasurable (W t) (twin ε σ b W P) := (hW.aemeasurable t).mono_ac twin_ac
  have mW' t : AEMeasurable (W' t) (twin ε' σ b W' P') := (hW'.aemeasurable t).mono_ac twin_ac
  have := integral_eq_of_fdd (aemeasurable_gbm mW s₀ σ m) (aemeasurable_gbm mW' s₀ σ m)
    (grid b N) (h _) (measurable_gridProd s₀ σ m b N)
  simpa only [gridProd_gbm hs hσ] using this

lemma twin_zero (σ : ℝ) (b : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    twin 0 σ b W P = P := by
  simp [twin]

/-- Moments of one marginal of geometric Brownian motion. -/
lemma integral_gbm_pow (hW : IsPreBrownianReal W P) (s₀ σ m : ℝ) (t : ℝ≥0) (k : ℕ) :
    ∫ ω, gbm s₀ σ m W t ω ^ k ∂P =
      s₀ ^ k * Real.exp (k * m * t + t * (k * σ) ^ 2 / 2) := by
  have h := mgf_gaussianReal (hW.hasLaw_eval t) (k * σ)
  have e : ∀ ω, gbm s₀ σ m W t ω ^ k =
      (s₀ ^ k * Real.exp (k * m * t)) * Real.exp (k * σ * W t ω) := by
    intro ω
    rw [gbm, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [integral_const_mul]
  unfold mgf at h
  rw [h, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **The twin is not a geometric Brownian motion**: its finite-dimensional laws differ from those
of every process `s exp (σ' W' + m' t)`, for all real parameters and every (pre-)Brownian motion
`W'` on any probability space. -/
theorem twin_not_gbm (hW : IsPreBrownianReal W P) (hσ : 0 < σ) (hb : StrictAnti b)
    (hl : LengthsOK σ b) (hε : |ε| < 1) (hε0 : ε ≠ 0) {s₀ : ℝ} (hs : 0 < s₀) (m : ℝ)
    (hW' : IsPreBrownianReal W' P') (s' σ' m' : ℝ) :
    ∃ I : Finset ℝ≥0, (twin ε σ b W P).map (fun ω ↦ I.restrict (gbm s₀ σ m W · ω)) ≠
      P'.map (fun ω ↦ I.restrict (gbm s' σ' m' W' · ω)) := by
  by_contra! h
  have mW t : AEMeasurable (W t) (twin ε σ b W P) :=
    (hW.aemeasurable t).mono_ac twin_ac
  -- one-dimensional moments identify the parameters
  have hmom : ∀ (t : ℝ≥0) (k : ℕ), s₀ ^ k * Real.exp (k * m * t + t * (k * σ) ^ 2 / 2) =
      s' ^ k * Real.exp (k * m' * t + t * (k * σ') ^ 2 / 2) := by
    intro t k
    rw [← integral_gbm_pow hW, ← integral_gbm_pow hW']
    have e1 := moments_twin hW hσ.le hb hl hε s₀ m (fun _ : Fin 1 ↦ t) (fun _ ↦ k)
    simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one] at e1
    rw [← e1]
    exact integral_eq_of_fdd (aemeasurable_gbm mW s₀ σ m)
      (aemeasurable_gbm hW'.aemeasurable s' σ' m') {t} (h {t})
      (g := fun x ↦ x ⟨t, by simp⟩ ^ k) (by fun_prop)
  have hs' : s' = s₀ := by simpa using (hmom 0 1).symm
  subst hs'
  have h1 := hmom 1 1
  have h2 := hmom 1 2
  have e1 := Real.exp_injective (mul_left_cancel₀ (pow_ne_zero _ hs.ne') h1)
  have e2 := Real.exp_injective (mul_left_cancel₀ (pow_ne_zero _ hs.ne') h2)
  push_cast at e1 e2
  have hm : m = m' := by nlinarith
  have hsq : σ' ^ 2 = σ ^ 2 := by nlinarith
  subst hm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hσ' | hσ'
  · subst hσ'
    refine hε0 (eps_eq_of_fdd hW hW' hσ hb hl hε (ε' := 0) (by simp) hs m fun I ↦ ?_)
    rw [twin_zero]
    exact h I
  · subst hσ'
    refine hε0 (eps_eq_of_fdd hW hW'.neg hσ hb hl hε (ε' := 0) (by simp) hs m fun I ↦ ?_)
    rw [twin_zero, h I]
    congr 1
    ext ω i
    simp [gbm]

end

end GbmTwin
