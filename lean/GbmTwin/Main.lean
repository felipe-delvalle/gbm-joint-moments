import Statements.Headline
import GbmTwin.Laws
import GbmTwin.Lengths
import GbmTwin.NotMartingale

/-!
# Proofs of the headline statements
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GbmTwin

universe u v

theorem plateauLemma : Statements.PlateauLemma :=
  fun _ hκ h0 _ hK b ↦ exists_plateau hκ h0 hK b

theorem gaussianIdentity : Statements.GaussianIdentity.{u} := by
  intro Ω _ P X l hX a
  have hm : Measurable fun x : ℝ ↦ Real.sign (a * l - x) * Real.exp (a * x) :=
    (measurable_sign.comp (by fun_prop)).mul (by fun_prop)
  exact (hX.integral_comp hm.aestronglyMeasurable).trans (integral_sign_mul_exp a l)

theorem finiteTruncation : Statements.FiniteTruncation.{u} := by
  intro Ω _ P W hW s₀ σ m b hb N t k
  obtain ⟨n, hn, h⟩ := integral_prod_sgn_mul_exp hW σ hb t k
  refine ⟨n, hn, fun A hA ↦ ?_⟩
  have e : ∀ ω, (∏ j ∈ A, Statements.signFactor σ b W j ω) *
      ∏ i, Statements.gbm s₀ σ m W (t i) ω ^ k i =
      (∏ i, (s₀ * Real.exp (m * t i)) ^ k i) * ((∏ j ∈ A, sgn σ b j (W · ω)) *
        Real.exp (σ * ∑ i, k i * W (t i) ω)) := by
    intro ω
    have := prod_gbm s₀ σ m W t k ω
    change (∏ j ∈ A, sgn σ b j (W · ω)) * ∏ i, gbm s₀ σ m W (t i) ω ^ k i = _
    rw [this]
    ring
  simp_rw [e]
  rw [integral_const_mul, h A hA, mul_zero]

theorem explicitTwin : Statements.ExplicitTwin.{u, v} := by
  intro Ω _ P W hB s₀ σ m c b hs hσ hb hc hlen Z
  have hW := hB.toIsPreBrownianReal
  have hl := lengthsOK_of_log hσ hc hlen
  refine ⟨ae_eventually_sgn hW hσ.le hb hl, ?_, fun N t k ↦
    integral_Zprod_mul_moment hW hσ.le hb hl s₀ m t k, ?_⟩
  · filter_upwards [ae_Zprod_sq (σ := σ) hW hb] with ω hω
    exact mul_self_eq_one_iff.1 hω
  · intro ε hε hε0 Q
    refine ⟨isProbabilityMeasure_twin hW hσ.le hb hl hε, twin_ac, ac_twin hW hσ.le hb hl hε, ?_,
      fun N t k ↦ ⟨integrable_twin hW hσ.le hb hl hε (integrable_prod_gbm hW s₀ σ m t k),
        moments_twin hW hσ.le hb hl hε s₀ m t k⟩,
      fun P' W' hW' s' σ' m' ↦ twin_not_gbm hW hσ hb hl hε hε0 hs m hW' s' σ' m'⟩
    have hac : Q ≪ P := twin_ac
    filter_upwards [hac.ae_le hB.cont] with ω hω
    unfold Statements.gbm
    fun_prop

theorem lengthsExist : Statements.LengthsExist := fun _ hT ↦ exists_points hT

/-- Existence of the twin measure over any pre-Brownian motion. -/
theorem exists_twin {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (hB : IsPreBrownianReal W P) (s₀ σ m : ℝ) (hs : 0 < s₀) (hσ : σ ≠ 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ (N : ℕ) (t : Fin N → ℝ≥0) (k : Fin N → ℕ),
        Integrable (fun ω ↦ ∏ i, Statements.gbm s₀ σ m W (t i) ω ^ k i) Q ∧
        ∫ ω, ∏ i, Statements.gbm s₀ σ m W (t i) ω ^ k i ∂Q =
          ∫ ω, ∏ i, Statements.gbm s₀ σ m W (t i) ω ^ k i ∂P) ∧
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') (W' : ℝ≥0 → Ω' → ℝ),
        IsPreBrownianReal W' P' → ∀ s' σ' m' : ℝ, ∃ I : Finset ℝ≥0,
          Q.map (fun ω ↦ I.restrict fun t ↦ Statements.gbm s₀ σ m W t ω) ≠
            P'.map (fun ω ↦ I.restrict fun t ↦ Statements.gbm s' σ' m' W' t ω) := by
  wlog hpos : 0 < σ generalizing σ W
  · have e : Statements.gbm s₀ σ m W = Statements.gbm s₀ (-σ) m (-W) := by
      ext t ω
      simp [Statements.gbm]
    rw [e]
    exact this (-W) hB.neg (-σ) (neg_ne_zero.2 hσ)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hσ))
  obtain ⟨b, hb, -, hlen⟩ := exists_points (T := 1) one_pos
  have hl := lengthsOK_of_log hpos (lt_add_one _) (hlen (2 / σ ^ 2 + 1))
  have hε : |(1 / 2 : ℝ)| < 1 := by norm_num [abs_of_pos]
  exact ⟨twin (1 / 2) σ b W P, isProbabilityMeasure_twin hB hpos.le hb hl hε, twin_ac,
    ac_twin hB hpos.le hb hl hε,
    fun N t k ↦ ⟨integrable_twin hB hpos.le hb hl hε (integrable_prod_gbm hB s₀ σ m t k),
      moments_twin hB hpos.le hb hl hε s₀ m t k⟩,
    fun P' W' hW' s' σ' m' ↦ twin_not_gbm hB hpos hb hl hε (by norm_num) hs m hW' s' σ' m'⟩

theorem answer : Statements.Answer.{u, v} := by
  intro Ω _ P W hB s₀ σ m hs hσ
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := exists_twin.{u, v} P W hB.toIsPreBrownianReal s₀ σ m hs hσ
  refine ⟨Q, h1, h2, h3, ?_, h4, h5⟩
  filter_upwards [h2.ae_le hB.cont] with ω hω
  unfold Statements.gbm
  fun_prop

/-- Kolmogorov extension applied to the finite-dimensional laws of Brownian motion. -/
theorem exists_preBrownian :
    ∃ P : Measure (ℝ≥0 → ℝ), IsPreBrownianReal (fun t ω ↦ ω t) P := by
  refine ⟨projectiveLimit _ BrownianReal.isProjectiveMeasureFamily_projectiveFamily, ⟨fun I ↦ ?_⟩⟩
  exact ⟨I.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily I⟩

theorem unconditionalTwin : Statements.UnconditionalTwin.{v} := by
  intro s₀ σ m hs hσ
  obtain ⟨P, hP⟩ := exists_preBrownian
  obtain ⟨Q, h⟩ := exists_twin.{0, v} P _ hP s₀ σ m hs hσ
  exact ⟨P, Q, hP, h⟩

theorem familyDistinct : Statements.FamilyDistinct.{u} := by
  intro Ω _ P W hW s₀ σ m c b hs hσ hb hc hlen Q ε ε' hε hε' hne
  by_contra! h
  exact hne (eps_eq_of_fdd hW hW hσ hb (lengthsOK_of_log hσ hc hlen) hε hε' hs m h)

theorem twinNotMartingale : Statements.TwinNotMartingale.{u} := by
  intro Ω _ P W hW s₀ σ c b hs hσ hb hc hlen ε hε hε0 ℱ
  exact twin_not_martingale hW hσ hb (lengthsOK_of_log hσ hc hlen) hε hε0 hs ℱ

end GbmTwin
