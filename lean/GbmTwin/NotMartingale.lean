import GbmTwin.Laws

/-!
# The twin is not a martingale

An elementary argument for the twins constructed here, without stochastic calculus. Let `X_0` be the
increment over the last interval `J_0 = (b 1, b 0)`. Testing the increment `S_{b 0} - S_{b 1}`
against the product of the remaining sign factors, which is known at `b 1`, leaves
`ε E[S_{b 1}] E[sign (- X_0) (exp (σ X_0 - σ² l_0 / 2) - 1)]`, and this is not zero.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GbmTwin

noncomputable section

lemma integrable_sign_mul {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ Real.sign x * f x) μ := by
  refine hf.abs.mono' (measurable_sign.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _)

/-- `E[sign (X) exp (a X)] > 0` for `X ~ N(0, v)`, `v > 0`, `a > 0`. -/
lemma integral_sign_exp_pos {a : ℝ} (ha : 0 < a) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < ∫ x, Real.sign x * Real.exp (a * x) ∂gaussianReal 0 v := by
  set μ := gaussianReal 0 v with hμ
  have i1 : Integrable (fun x ↦ Real.sign x * Real.exp (a * x)) μ :=
    integrable_sign_mul (integrable_exp_mul_gaussianReal a)
  have i2 : Integrable (fun x ↦ Real.sign x * Real.exp (-a * x)) μ :=
    integrable_sign_mul (integrable_exp_mul_gaussianReal (-a))
  have hrefl : ∫ x, Real.sign x * Real.exp (a * x) ∂μ =
      - ∫ x, Real.sign x * Real.exp (-a * x) ∂μ := by
    have hmap : μ.map (fun x ↦ -x) = μ := by rw [hμ, gaussianReal_map_neg, neg_zero]
    have hm : Measurable fun x : ℝ ↦ Real.sign x * Real.exp (a * x) :=
      measurable_sign.mul (by fun_prop)
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop) hm.aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Real.sign_neg]
  have hsum : 2 * ∫ x, Real.sign x * Real.exp (a * x) ∂μ =
      ∫ x, Real.sign x * (Real.exp (a * x) - Real.exp (-a * x)) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub i1 i2]
    linarith
  have hpos : ∀ x : ℝ, x ≠ 0 →
      0 < Real.sign x * (Real.exp (a * x) - Real.exp (-a * x)) := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have : Real.exp (a * x) < Real.exp (-a * x) := Real.exp_lt_exp.2 (by nlinarith)
      rw [Real.sign_of_neg h]
      linarith
    · have : Real.exp (-a * x) < Real.exp (a * x) := Real.exp_lt_exp.2 (by nlinarith)
      rw [Real.sign_of_pos h]
      linarith
  have hnn : 0 ≤ fun x : ℝ ↦ Real.sign x * (Real.exp (a * x) - Real.exp (-a * x)) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le
  have hint : Integrable
      (fun x ↦ Real.sign x * (Real.exp (a * x) - Real.exp (-a * x))) μ := by
    simp_rw [mul_sub]
    exact i1.sub i2
  have h : 0 < ∫ x, Real.sign x * (Real.exp (a * x) - Real.exp (-a * x)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hnn hint]
    have hsub : ({0}ᶜ : Set ℝ) ⊆
        Function.support fun x ↦ Real.sign x * (Real.exp (a * x) - Real.exp (-a * x)) :=
      fun x hx ↦ (hpos x hx).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), measure_singleton]
    simp
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {σ ε : ℝ} {b : ℕ → ℝ≥0}

/-- The product of the sign factors `1, ..., N - 1`, which only looks at the path before `b 1`. -/
def pastProd (σ : ℝ) (b : ℕ → ℝ≥0) (N : ℕ) (w : ℝ≥0 → ℝ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 N, sgn σ b j w

/-- Factorisation at time `b 1`: the last increment against anything known at `b 1`. -/
lemma integral_last_mul (hW : IsPreBrownianReal W P) (hb : StrictAnti b) (s₀ m : ℝ) (N : ℕ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (W (b 0) ω - W (b 1) ω) * (gbm s₀ σ m W (b 1) ω * pastProd σ b N (W · ω)) ∂P =
      (∫ x, φ x ∂gaussianReal 0 (nndist (b 0).1 (b 1).1)) *
        ∫ ω, gbm s₀ σ m W (b 1) ω * pastProd σ b N (W · ω) ∂P := by
  have h01 : b 1 ≤ b 0 := (hb Nat.zero_lt_one).le
  have mW := hW.aemeasurable
  let f : (Unit → ℝ) → ℝ := fun x ↦ φ (x ())
  let g : (ℝ≥0 ⊕ ℝ≥0 → ℝ) → ℝ := fun y ↦
    s₀ * Real.exp (σ * y (.inl (b 1)) + m * b 1) * pastProd σ b N (fun t ↦ y (.inl t))
  have hf : Measurable f := hφ.comp (measurable_pi_apply _)
  have hg : Measurable g := by
    have g1 : Measurable fun y : ℝ≥0 ⊕ ℝ≥0 → ℝ ↦
        s₀ * Real.exp (σ * y (.inl (b 1)) + m * b 1) :=
      (Real.measurable_exp.comp
        (((measurable_pi_apply _).const_mul _).add_const _)).const_mul _
    have g2 : Measurable fun y : ℝ≥0 ⊕ ℝ≥0 → ℝ ↦ pastProd σ b N (fun t ↦ y (.inl t)) := by
      unfold pastProd
      refine Finset.measurable_fun_prod _ fun j _ ↦ ?_
      have h : Measurable fun y : ℝ≥0 ⊕ ℝ≥0 → ℝ ↦
          (j * σ * ((b j : ℝ) - b (j + 1)) - (y (.inl (b j)) - y (.inl (b (j + 1))))) := by
        fun_prop
      exact measurable_sign.comp h
    exact g1.mul g2
  have hind := (indep_increment hW h01).comp hf hg
  have hgY : ∀ ω, g (fun i ↦ Sum.elim (fun t ↦ W (min t (b 1)) ω)
      (fun t ↦ W (max t (b 0)) ω - W (b 0) ω) i) =
      gbm s₀ σ m W (b 1) ω * pastProd σ b N (W · ω) := by
    intro ω
    simp only [g, gbm, Sum.elim_inl, min_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 := (Finset.mem_Ico.1 hj).1
    have e1 : b j ≤ b 1 := hb.antitone hj1
    have e2 : b (j + 1) ≤ b 1 := hb.antitone (by omega)
    simp only [sgn, min_eq_left e1, min_eq_left e2]
  have m1 : AEStronglyMeasurable (fun ω ↦ φ (W (b 0) ω - W (b 1) ω)) P :=
    (hφ.comp_aemeasurable ((mW _).sub (mW _))).aestronglyMeasurable
  have m2 : AEStronglyMeasurable
      (fun ω ↦ gbm s₀ σ m W (b 1) ω * pastProd σ b N (W · ω)) P :=
    ((aemeasurable_gbm mW s₀ σ m _).mul (aemeasurable_prod_sgn mW _)).aestronglyMeasurable
  have hind' : IndepFun (fun ω ↦ φ (W (b 0) ω - W (b 1) ω))
      (fun ω ↦ gbm s₀ σ m W (b 1) ω * pastProd σ b N (W · ω)) P := by
    have e : (fun ω ↦ gbm s₀ σ m W (b 1) ω * pastProd σ b N (W · ω)) =
        g ∘ fun ω i ↦ Sum.elim (fun t ↦ W (min t (b 1)) ω)
          (fun t ↦ W (max t (b 0)) ω - W (b 0) ω) i := funext fun ω ↦ (hgY ω).symm
    rw [e]
    exact hind
  rw [hind'.integral_fun_mul_eq_mul_integral m1 m2]
  congr 1
  exact (hW.hasLaw_sub (b 0) (b 1)).integral_comp hφ.aestronglyMeasurable

/-- The price increment over the last interval, with the martingale drift. -/
lemma gbm_increment (s₀ : ℝ) (ω : Ω) :
    gbm s₀ σ (-σ ^ 2 / 2) W (b 0) ω - gbm s₀ σ (-σ ^ 2 / 2) W (b 1) ω =
      (Real.exp (σ * (W (b 0) ω - W (b 1) ω) + -σ ^ 2 / 2 * ((b 0 : ℝ) - b 1)) - 1) *
        gbm s₀ σ (-σ ^ 2 / 2) W (b 1) ω := by
  have h : gbm s₀ σ (-σ ^ 2 / 2) W (b 0) ω =
      Real.exp (σ * (W (b 0) ω - W (b 1) ω) + -σ ^ 2 / 2 * ((b 0 : ℝ) - b 1)) *
        gbm s₀ σ (-σ ^ 2 / 2) W (b 1) ω := by
    rw [gbm, gbm, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [h]
  ring

/-- **The twin is not a martingale**, for any filtration. -/
theorem twin_not_martingale (hW : IsPreBrownianReal W P) (hσ : 0 < σ) (hb : StrictAnti b)
    (hl : LengthsOK σ b) (hε : |ε| < 1) (hε0 : ε ≠ 0) {s₀ : ℝ} (hs : 0 < s₀)
    (ℱ : Filtration ℝ≥0 mΩ) :
    ¬ Martingale (gbm s₀ σ (-σ ^ 2 / 2) W) ℱ (twin ε σ b W P) := by
  intro hM
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  have hQ := isProbabilityMeasure_twin hW hσ.le hb hl hε
  have mW := hW.aemeasurable
  have h01 : b 1 < b 0 := hb Nat.zero_lt_one
  have hv := coe_nndist_eq h01.le
  have hv0 : nndist (b 0).1 (b 1).1 ≠ 0 := by
    intro h0
    rw [h0] at hv
    have : (b 1 : ℝ) < b 0 := by exact_mod_cast h01
    simp only [NNReal.coe_zero] at hv
    linarith
  set m : ℝ := -σ ^ 2 / 2 with hm
  set l : ℝ := (b 0 : ℝ) - b 1 with hldef
  set γ := gaussianReal 0 (nndist (b 0).1 (b 1).1) with hγ
  let S := gbm s₀ σ m W
  let D : Ω → ℝ := fun ω ↦ S (b 0) ω - S (b 1) ω
  have hSint : ∀ t, Integrable (S t) P := by
    intro t
    have := integrable_prod_gbm hW s₀ σ m (fun _ : Fin 1 ↦ t) (fun _ ↦ 1)
    simpa using this
  have hDint : Integrable D P := (hSint _).sub (hSint _)
  have hpast : ∀ N, AEStronglyMeasurable (fun ω ↦ pastProd σ b N (W · ω)) P :=
    fun N ↦ (aemeasurable_prod_sgn mW _).aestronglyMeasurable
  have hDN : ∀ N, Integrable (fun ω ↦ D ω * pastProd σ b N (W · ω)) P := by
    intro N
    refine hDint.abs.mono' (hDint.aestronglyMeasurable.mul (hpast N)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_sgn_le _ _ _ _)
  -- (i) the martingale property under the twin
  have hMN : ∀ N, ∫ ω, D ω * pastProd σ b N (W · ω) ∂(twin ε σ b W P) = 0 := by
    intro N
    have hread : (fun ω ↦ pastProd σ b N (W · ω)) =
        fun ω ↦ pastProd σ b N (fun t ↦ readW s₀ σ m t (S t ω)) := by
      ext ω
      simp only [S, readW_gbm hs hσ]
    have hsm : StronglyMeasurable[ℱ (b 1)] (fun ω ↦ pastProd σ b N (W · ω)) := by
      rw [hread]
      have hc : ∀ j, 1 ≤ j → Measurable[ℱ (b 1)] fun ω ↦ readW s₀ σ m (b j) (S (b j) ω) :=
        fun j hj ↦ (measurable_readW s₀ σ m (b j)).comp
          ((hM.1 (b j)).mono (ℱ.mono (hb.antitone hj))).measurable
      refine Measurable.stronglyMeasurable ?_
      refine Finset.measurable_fun_prod _ fun j hj ↦ measurable_sign.comp ?_
      have hj1 := (Finset.mem_Ico.1 hj).1
      exact ((hc j hj1).sub (hc (j + 1) (by omega))).const_sub _
    have hbd : ∀ᵐ ω ∂(twin ε σ b W P), ‖pastProd σ b N (W · ω)‖ ≤ 1 :=
      .of_forall fun ω ↦ abs_prod_sgn_le _ _ _ _
    have i0 : Integrable (S (b 0)) (twin ε σ b W P) := integrable_twin hW hσ.le hb hl hε (hSint _)
    have i1 : Integrable (S (b 1)) (twin ε σ b W P) := integrable_twin hW hσ.le hb hl hε (hSint _)
    have h1 := condExp_stronglyMeasurable_mul_of_bound (ℱ.le (b 1)) hsm i0 1 hbd
    have h2 : ∫ ω, ((fun ω ↦ pastProd σ b N (W · ω)) * S (b 0)) ω ∂(twin ε σ b W P) =
        ∫ ω, pastProd σ b N (W · ω) * S (b 1) ω ∂(twin ε σ b W P) := by
      rw [← integral_condExp (ℱ.le (b 1))]
      refine integral_congr_ae ?_
      filter_upwards [h1, hM.2 _ _ h01.le] with ω e1 e2
      rw [e1, Pi.mul_apply, e2]
    have a0 : Integrable (fun ω ↦ pastProd σ b N (W · ω) * S (b 0) ω) (twin ε σ b W P) :=
      i0.bdd_mul (hsm.mono (ℱ.le _)).aestronglyMeasurable hbd
    have a1 : Integrable (fun ω ↦ pastProd σ b N (W · ω) * S (b 1) ω) (twin ε σ b W P) :=
      i1.bdd_mul (hsm.mono (ℱ.le _)).aestronglyMeasurable hbd
    have e : ∀ ω, D ω * pastProd σ b N (W · ω) =
        pastProd σ b N (W · ω) * S (b 0) ω - pastProd σ b N (W · ω) * S (b 1) ω := by
      intro ω
      simp only [D]
      ring
    simp_rw [e]
    rw [integral_sub a0 a1, sub_eq_zero]
    exact h2
  -- (ii) the same quantity under the reference measure
  have hexpγ : ∫ x, (Real.exp (σ * x + m * l) - 1) ∂γ = 0 := by
    have e : ∀ x, Real.exp (σ * x + m * l) = Real.exp (m * l) * Real.exp (σ * x) := by
      intro x
      rw [← Real.exp_add, add_comm]
    simp_rw [e]
    rw [integral_sub ((integrable_exp_mul_gaussianReal σ).const_mul _) (integrable_const _),
      integral_const_mul]
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := nndist (b 0).1 (b 1).1)) σ
    unfold mgf at h
    rw [h, ← Real.exp_add, hv]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [sub_eq_zero, ← Real.exp_zero]
    congr 1
    rw [hm]
    ring
  have hPN : ∀ N, ∫ ω, D ω * pastProd σ b N (W · ω) ∂P = 0 := by
    intro N
    have h := integral_last_mul (σ := σ) hW hb s₀ m N
      (φ := fun x ↦ Real.exp (σ * x + m * l) - 1) (by fun_prop)
    rw [hexpγ, zero_mul] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [D, S]
    rw [gbm_increment]
    ring
  have hZN : ∀ N, ∫ ω, Zprod σ b (W · ω) * (D ω * pastProd σ b N (W · ω)) ∂P = 0 := by
    intro N
    have h := integral_twin hW hσ.le hb hl hε (hDN N)
    rw [hMN N, hPN N, zero_add] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hε0
  -- (iii) pass to the limit
  have hlim : Tendsto (fun N ↦ ∫ ω, Zprod σ b (W · ω) * (D ω * pastProd σ b N (W · ω)) ∂P) atTop
      (𝓝 (∫ ω, sgn σ b 0 (W · ω) * D ω ∂P)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ |D ω|)
      (fun N ↦ (integrable_Z_mul hW hσ.le hb hl (hDN N)).aestronglyMeasurable) hDint.abs
      (fun N ↦ .of_forall fun ω ↦ ?_) ?_
    · rw [Real.norm_eq_abs, mul_left_comm, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_mul_le_one (abs_Zprod_le _ _ _) (abs_prod_sgn_le _ _ _ _))
    · filter_upwards [ae_eventually_sgn hW hσ.le hb hl, ae_abs_sgn (σ := σ) hW hb] with ω h1 h2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_prod_eq h1, eventually_ge_atTop 1] with N hN hN1
      have hsplit : ∏ j ∈ Finset.range N, sgn σ b j (W · ω) =
          sgn σ b 0 (W · ω) * pastProd σ b N (W · ω) := by
        rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
        rfl
      have hsq : pastProd σ b N (W · ω) * pastProd σ b N (W · ω) = 1 := by
        have : |pastProd σ b N (W · ω)| = 1 :=
          Finset.prod_induction _ (fun x ↦ |x| = 1)
            (fun x y hx hy ↦ by rw [abs_mul, hx, hy, one_mul]) (by simp) (fun j _ ↦ h2 j)
        rw [← abs_mul_abs_self, this, one_mul]
      rw [← hN, hsplit]
      linear_combination (- sgn σ b 0 (W · ω) * D ω) * hsq
  have hzero : ∫ ω, sgn σ b 0 (W · ω) * D ω ∂P = 0 :=
    tendsto_nhds_unique hlim (by simp only [hZN]; exact tendsto_const_nhds)
  -- (iv) but this is not zero
  have hφm : Measurable fun x : ℝ ↦ Real.sign x * (Real.exp (σ * x + m * l) - 1) :=
    measurable_sign.mul (by fun_prop)
  have h := integral_last_mul (σ := σ) hW hb s₀ m 1 hφm
  have hL : ∫ ω, Real.sign (W (b 0) ω - W (b 1) ω) *
      (Real.exp (σ * (W (b 0) ω - W (b 1) ω) + m * l) - 1) *
        (gbm s₀ σ m W (b 1) ω * pastProd σ b 1 (W · ω)) ∂P = 0 := by
    have e : ∀ ω, Real.sign (W (b 0) ω - W (b 1) ω) *
      (Real.exp (σ * (W (b 0) ω - W (b 1) ω) + m * l) - 1) *
        (gbm s₀ σ m W (b 1) ω * pastProd σ b 1 (W · ω)) = -(sgn σ b 0 (W · ω) * D ω) := by
      intro ω
      have hs0 : sgn σ b 0 (W · ω) = - Real.sign (W (b 0) ω - W (b 1) ω) := by
        rw [← Real.sign_neg]
        simp [sgn]
      have hp1 : pastProd σ b 1 (W · ω) = 1 := by simp [pastProd]
      have hD : D ω = _ := gbm_increment (W := W) (σ := σ) (b := b) s₀ ω
      rw [hs0, hp1, hD]
      ring
    simp_rw [e]
    rw [integral_neg, hzero, neg_zero]
  rw [hL] at h
  have hS1 : ∫ ω, gbm s₀ σ m W (b 1) ω * pastProd σ b 1 (W · ω) ∂P ≠ 0 := by
    have e := integral_gbm_pow hW s₀ σ m (b 1) 1
    simp only [pow_one] at e
    simp only [pastProd, Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [e]
    positivity
  have hγ0 : ∫ x, Real.sign x * (Real.exp (σ * x + m * l) - 1) ∂γ ≠ 0 := by
    have hsgn : ∫ x, Real.sign x ∂γ = 0 := by
      have h0 := integral_sign_mul_exp 0 (nndist (b 0).1 (b 1).1)
      simp only [zero_mul, zero_sub, Real.sign_neg, Real.exp_zero, mul_one, integral_neg,
        neg_eq_zero] at h0
      exact h0
    have e : ∀ x, Real.sign x * (Real.exp (σ * x + m * l) - 1) =
        Real.exp (m * l) * (Real.sign x * Real.exp (σ * x)) - Real.sign x := by
      intro x
      rw [Real.exp_add]
      ring
    have i1 := integrable_sign_mul (μ := γ) (integrable_exp_mul_gaussianReal σ)
    have i2 : Integrable Real.sign γ := by
      simpa using integrable_sign_mul (μ := γ) (integrable_const (1 : ℝ))
    simp_rw [e]
    rw [integral_sub (i1.const_mul _) i2, integral_const_mul, hsgn, sub_zero]
    exact (mul_pos (Real.exp_pos _) (integral_sign_exp_pos hσ hv0)).ne'
  exact (mul_ne_zero hγ0 hS1) h.symm

end

end GbmTwin
