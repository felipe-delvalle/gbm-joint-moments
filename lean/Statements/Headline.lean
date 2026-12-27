import Mathlib

/-!
# Headline statements

This file imports nothing but Mathlib and contains statements only, written with Mathlib's own
definitions: `gaussianReal`, `IsBrownianReal`, `IsPreBrownianReal`, `Measure.withDensity`,
`Measure.map`, `finprod` (`∏ᶠ`) and the Bochner integral. The only abbreviations introduced here are
`gbm` (geometric Brownian motion driven by a given path) and `signFactor`.
The proofs are in `GbmTwin/Main.lean`.

Notation of the paper: `b 0 > b 1 > ...` are the endpoints of the backward intervals
`J_n = (b (n+1), b n)`, `l_n = b n - b (n+1)`, `X_n = W (b n) - W (b (n+1))`,
`s_n = sign (n σ l_n - X_n)` and `Z = ∏ s_n`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GbmTwin.Statements

universe u v

/-- Geometric Brownian motion `s₀ exp (σ W_t + m t)`. The martingale case is `m = - σ ^ 2 / 2`. -/
noncomputable def gbm {Ω : Type*} (s₀ σ m : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  s₀ * Real.exp (σ * W t ω + m * t)

/-- `s_n = sign (n σ l_n - X_n)`. -/
noncomputable def signFactor {Ω : Type*} (σ : ℝ) (b : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  Real.sign (n * σ * ((b n : ℝ) - b (n + 1)) - (W (b n) ω - W (b (n + 1)) ω))

/-- **(1) Combinatorial lemma.** A non-increasing integer valued function with values in `[0, K]`
is constantly equal to `n` on the `n`-th interval, for some `n ≤ K`. -/
def PlateauLemma : Prop :=
  ∀ (κ : ℝ≥0 → ℤ), Antitone κ → (∀ s, 0 ≤ κ s) → ∀ K : ℕ, (∀ s, κ s ≤ K) →
    ∀ b : ℕ → ℝ≥0, ∃ n ≤ K, ∀ s ∈ Set.Ioo (b (n + 1)) (b n), κ s = n

/-- **(2) Gaussian identity.** `E[sign (a l - X) exp (a X)] = 0` for `X ~ N(0, l)` and every real
`a`, in particular for `a = n σ`. -/
def GaussianIdentity : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (l : ℝ≥0),
    HasLaw X (gaussianReal 0 l) P → ∀ a : ℝ,
      ∫ ω, Real.sign (a * l - X ω) * Real.exp (a * X ω) ∂P = 0

/-- **(3a) Finitely many intervals.** For any dates `t i` and natural powers `k i` there is an
`n ≤ ∑ k i` such that every finite product of sign factors that contains the factor `n` is
orthogonal to the joint moment. No condition on the lengths. -/
def FiniteTruncation : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P →
    ∀ (s₀ σ m : ℝ) (b : ℕ → ℝ≥0), StrictAnti b →
    ∀ (N : ℕ) (t : Fin N → ℝ≥0) (k : Fin N → ℕ),
      ∃ n ≤ ∑ i, k i, ∀ A : Finset ℕ, n ∈ A →
        ∫ ω, (∏ j ∈ A, signFactor σ b W j ω) * ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂P = 0

/-- **(3b) and (4) The explicit twin.** Assume `l_n ≥ c log n / n ^ 2` eventually, `c > 2 / σ ^ 2`.
Then almost surely all but finitely many factors equal `1`, `Z = ± 1`, and `Z` is orthogonal to
every joint moment. For `0 < |ε| < 1` the measure `Q = (1 + ε Z) P` is a probability measure
equivalent to `P`, geometric Brownian motion has continuous paths `Q`-almost surely, all its joint
moments are finite and equal under `Q` and `P`, and its finite-dimensional laws under `Q` are not
those of any geometric Brownian motion, for any parameters and any driving Brownian motion on any
probability space. -/
def ExplicitTwin : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
    ∀ (s₀ σ m c : ℝ) (b : ℕ → ℝ≥0), 0 < s₀ → 0 < σ → StrictAnti b → 2 / σ ^ 2 < c →
    (∀ᶠ n : ℕ in atTop, c * Real.log n / (n : ℝ) ^ 2 ≤ (b n : ℝ) - b (n + 1)) →
    let Z : Ω → ℝ := fun ω ↦ ∏ᶠ n, signFactor σ b W n ω
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, signFactor σ b W n ω = 1) ∧
    (∀ᵐ ω ∂P, Z ω = 1 ∨ Z ω = -1) ∧
    (∀ (N : ℕ) (t : Fin N → ℝ≥0) (k : Fin N → ℕ),
      ∫ ω, Z ω * ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂P = 0) ∧
    ∀ ε : ℝ, |ε| < 1 → ε ≠ 0 →
      let Q : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (1 + ε * Z ω)
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ᵐ ω ∂Q, Continuous fun t ↦ gbm s₀ σ m W t ω) ∧
      (∀ (N : ℕ) (t : Fin N → ℝ≥0) (k : Fin N → ℕ),
        Integrable (fun ω ↦ ∏ i, gbm s₀ σ m W (t i) ω ^ k i) Q ∧
        ∫ ω, ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂Q = ∫ ω, ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂P) ∧
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') (W' : ℝ≥0 → Ω' → ℝ),
        IsPreBrownianReal W' P' → ∀ s' σ' m' : ℝ, ∃ I : Finset ℝ≥0,
          Q.map (fun ω ↦ I.restrict fun t ↦ gbm s₀ σ m W t ω) ≠
            P'.map (fun ω ↦ I.restrict fun t ↦ gbm s' σ' m' W' t ω)

/-- **The answer to the question of Filipovic and Larsson.** On any space carrying a Brownian
motion, for every geometric Brownian motion with nonzero volatility there is an equivalent
probability measure under which the same continuous process has all the same joint moments of all
finite-dimensional marginals but is not a geometric Brownian motion. -/
def Answer : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
    ∀ s₀ σ m : ℝ, 0 < s₀ → σ ≠ 0 →
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ᵐ ω ∂Q, Continuous fun t ↦ gbm s₀ σ m W t ω) ∧
      (∀ (N : ℕ) (t : Fin N → ℝ≥0) (k : Fin N → ℕ),
        Integrable (fun ω ↦ ∏ i, gbm s₀ σ m W (t i) ω ^ k i) Q ∧
        ∫ ω, ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂Q = ∫ ω, ∏ i, gbm s₀ σ m W (t i) ω ^ k i ∂P) ∧
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') (W' : ℝ≥0 → Ω' → ℝ),
        IsPreBrownianReal W' P' → ∀ s' σ' m' : ℝ, ∃ I : Finset ℝ≥0,
          Q.map (fun ω ↦ I.restrict fun t ↦ gbm s₀ σ m W t ω) ≠
            P'.map (fun ω ↦ I.restrict fun t ↦ gbm s' σ' m' W' t ω)

/-- **The same without any hypothesis on a Brownian motion, continuity of paths aside.** On the
space of all paths `ℝ≥0 → ℝ` there are two equivalent probability measures `P` and `Q` such that the
coordinate process is a pre-Brownian motion under `P` (its finite-dimensional laws are those of
Brownian motion), the exponential process has the same finite joint moments under both, and its
finite-dimensional laws under `Q` are not those of any geometric Brownian motion. -/
def UnconditionalTwin : Prop :=
  ∀ s₀ σ m : ℝ, 0 < s₀ → σ ≠ 0 → ∃ P Q : Measure (ℝ≥0 → ℝ),
    IsPreBrownianReal (fun t ω ↦ ω t) P ∧ IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ (N : ℕ) (t : Fin N → ℝ≥0) (k : Fin N → ℕ),
        Integrable (fun ω ↦ ∏ i, gbm s₀ σ m (fun t ω ↦ ω t) (t i) ω ^ k i) Q ∧
        ∫ ω, ∏ i, gbm s₀ σ m (fun t ω ↦ ω t) (t i) ω ^ k i ∂Q =
          ∫ ω, ∏ i, gbm s₀ σ m (fun t ω ↦ ω t) (t i) ω ^ k i ∂P) ∧
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') (W' : ℝ≥0 → Ω' → ℝ),
        IsPreBrownianReal W' P' → ∀ s' σ' m' : ℝ, ∃ I : Finset ℝ≥0,
          Q.map (fun ω ↦ I.restrict fun t ↦ gbm s₀ σ m (fun t ω ↦ ω t) t ω) ≠
            P'.map (fun ω ↦ I.restrict fun t ↦ gbm s' σ' m' W' t ω)

/-- **Different `ε` give different laws**, so there is a one-parameter family of processes with
the joint moments of geometric Brownian motion (`ε = 0`). -/
def FamilyDistinct : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P →
    ∀ (s₀ σ m c : ℝ) (b : ℕ → ℝ≥0), 0 < s₀ → 0 < σ → StrictAnti b → 2 / σ ^ 2 < c →
    (∀ᶠ n : ℕ in atTop, c * Real.log n / (n : ℝ) ^ 2 ≤ (b n : ℝ) - b (n + 1)) →
    let Q : ℝ → Measure Ω := fun ε ↦
      P.withDensity fun ω ↦ ENNReal.ofReal (1 + ε * ∏ᶠ n, signFactor σ b W n ω)
    ∀ ε ε' : ℝ, |ε| < 1 → |ε'| < 1 → ε ≠ ε' → ∃ I : Finset ℝ≥0,
      (Q ε).map (fun ω ↦ I.restrict fun t ↦ gbm s₀ σ m W t ω) ≠
        (Q ε').map (fun ω ↦ I.restrict fun t ↦ gbm s₀ σ m W t ω)

/-- **These twins are not martingales.** With the martingale drift `m = - σ ^ 2 / 2`, under
`Q = (1 + ε Z) P` geometric Brownian motion is not a martingale for any filtration. (This concerns
the twins constructed here. That no process with these moments other than geometric Brownian motion
is a continuous martingale is not formalised.) -/
def TwinNotMartingale : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P →
    ∀ (s₀ σ c : ℝ) (b : ℕ → ℝ≥0), 0 < s₀ → 0 < σ → StrictAnti b → 2 / σ ^ 2 < c →
    (∀ᶠ n : ℕ in atTop, c * Real.log n / (n : ℝ) ^ 2 ≤ (b n : ℝ) - b (n + 1)) →
    ∀ ε : ℝ, |ε| < 1 → ε ≠ 0 → ∀ ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω),
      ¬ Martingale (gbm s₀ σ (-σ ^ 2 / 2) W) ℱ
        (P.withDensity fun ω ↦ ENNReal.ofReal (1 + ε * ∏ᶠ n, signFactor σ b W n ω))

/-- Intervals with the required lengths exist below every date `T > 0`. -/
def LengthsExist : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ b : ℕ → ℝ≥0, StrictAnti b ∧ b 0 = T ∧ ∀ c : ℝ,
    ∀ᶠ n : ℕ in atTop, c * Real.log n / (n : ℝ) ^ 2 ≤ (b n : ℝ) - b (n + 1)

end GbmTwin.Statements
