import GbmTwin.Plateau
import GbmTwin.Gaussian

/-!
# Truncated products: the moment identity for finitely many intervals

`sgn σ b n w` is the sign factor attached to the `n`-th interval `(b (n+1), b n)` along the path
`w`. We show that an increment of a Brownian motion is independent of everything before and after
it, and deduce that the product of the sign factors over any finite set of intervals containing the
distinguished one is orthogonal to the joint moment.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GbmTwin

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The sign factor of the `n`-th interval: `sign (n σ l_n - X_n)` with `l_n = b n - b (n+1)` and
`X_n` the increment of the path `w` over the interval. -/
def sgn (σ : ℝ) (b : ℕ → ℝ≥0) (n : ℕ) (w : ℝ≥0 → ℝ) : ℝ :=
  Real.sign (n * σ * ((b n : ℝ) - b (n + 1)) - (w (b n) - w (b (n + 1))))

lemma abs_sgn_le (σ : ℝ) (b : ℕ → ℝ≥0) (n : ℕ) (w : ℝ≥0 → ℝ) : |sgn σ b n w| ≤ 1 :=
  abs_sign_le _

/-- The increment of a pre-Brownian motion over `[a, c]` is independent of the process stopped at
`a` together with the increments after `c`. -/
lemma indep_increment (hW : IsPreBrownianReal W P) {a c : ℝ≥0} (hac : a ≤ c) :
    IndepFun (fun ω (_ : Unit) ↦ W c ω - W a ω)
      (fun ω (i : ℝ≥0 ⊕ ℝ≥0) ↦
        Sum.elim (fun t ↦ W (min t a) ω) (fun t ↦ W (max t c) ω - W c ω) i) P := by
  have mW t := hW.aemeasurable t
  have := hW.isGaussianProcess.isProbabilityMeasure
  have mL t : MemLp (W t) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fun (_ : Unit) ω ↦ W c ω - W a ω)
    (Y := fun (i : ℝ≥0 ⊕ ℝ≥0) ω ↦
        Sum.elim (fun t ↦ W (min t a) ω) (fun t ↦ W (max t c) ω - W c ω) i)
  · apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (_ | t | t)
    · exact ⟨{c, a},
        { toFun x := x ⟨c, by simp⟩ - x ⟨a, by simp⟩
          map_add' x y := by simp; abel
          map_smul' r x := by simp; ring }, by simp⟩
    · exact ⟨{min t a},
        { toFun x := x ⟨min t a, by simp⟩
          map_add' x y := by simp
          map_smul' r x := by simp }, by simp⟩
    · exact ⟨{max t c, c},
        { toFun x := x ⟨max t c, by simp⟩ - x ⟨c, by simp⟩
          map_add' x y := by simp; abel
          map_smul' r x := by simp; ring }, by simp⟩
  · intro _
    fun_prop
  · rintro (t | t)
    · exact mW _
    · exact (mW _).sub (mW _)
  · rintro _ (t | t)
    · simp only [Sum.elim_inl]
      rw [covariance_fun_sub_left (mL _) (mL _) (mL _), hW.covariance_fun_eval,
        hW.covariance_fun_eval]
      have h1 : min c (min t a) = min t a := min_eq_right ((min_le_right _ _).trans hac)
      have h2 : min a (min t a) = min t a := min_eq_right (min_le_right _ _)
      rw [h1, h2, sub_self]
    · simp only [Sum.elim_inr]
      rw [covariance_fun_sub_fun_sub (mL _) (mL _) (mL _) (mL _), hW.covariance_fun_eval,
        hW.covariance_fun_eval, hW.covariance_fun_eval, hW.covariance_fun_eval]
      have h1 : min c (max t c) = c := min_eq_left (le_max_right _ _)
      have h2 : min a (max t c) = a := min_eq_left (hac.trans (le_max_right _ _))
      rw [h1, h2, min_self, min_eq_left hac]
      ring

lemma coe_nndist_eq {a c : ℝ≥0} (hac : a ≤ c) :
    ((nndist c.1 a.1 : ℝ≥0) : ℝ) = (c : ℝ) - a := by
  rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hac))]
  rfl

/-- The weighted sign of one Brownian increment has mean zero. -/
lemma integral_sign_increment (hW : IsPreBrownianReal W P) {a c : ℝ≥0} (hac : a ≤ c) (r : ℝ) :
    ∫ ω, Real.sign (r * ((c : ℝ) - a) - (W c ω - W a ω)) * Real.exp (r * (W c ω - W a ω)) ∂P
      = 0 := by
  have hl := hW.hasLaw_sub c a
  have hv := coe_nndist_eq hac
  have hm : Measurable fun x : ℝ ↦
      Real.sign (r * ((nndist c.1 a.1 : ℝ≥0) : ℝ) - x) * Real.exp (r * x) :=
    (measurable_sign.comp (by fun_prop)).mul (by fun_prop)
  have h := hl.integral_comp (f := fun x : ℝ ↦
      Real.sign (r * ((nndist c.1 a.1 : ℝ≥0) : ℝ) - x) * Real.exp (r * x))
      hm.aestronglyMeasurable
  rw [integral_sign_mul_exp] at h
  rw [← h, hv]
  rfl

variable {ι : Type*} [Fintype ι]

/-- **Moment identity for finitely many intervals.** For given dates `t i` and powers `k i` there
is an interval number `n`, at most the total degree, such that for every finite set `s` of
intervals containing `n`, the product of the sign factors over `s` is orthogonal to
`exp (σ ∑ k i W (t i))`. No condition on the interval lengths is needed. -/
theorem integral_prod_sgn_mul_exp (hW : IsPreBrownianReal W P) (σ : ℝ) {b : ℕ → ℝ≥0}
    (hb : StrictAnti b) (t : ι → ℝ≥0) (k : ι → ℕ) :
    ∃ n ≤ ∑ i, k i, ∀ s : Finset ℕ, n ∈ s →
      ∫ ω, (∏ m ∈ s, sgn σ b m (W · ω)) * Real.exp (σ * ∑ i, k i * W (t i) ω) ∂P = 0 := by
  classical
  obtain ⟨n, hn, hout, hsum⟩ := exists_split t k hb
  refine ⟨n, hn, fun s hs ↦ ?_⟩
  have hlt : b (n + 1) < b n := hb (Nat.lt_succ_self n)
  have mW t := hW.aemeasurable t
  -- the two independent pieces
  let f : (Unit → ℝ) → ℝ := fun x ↦
    Real.sign (n * σ * ((b n : ℝ) - b (n + 1)) - x ()) * Real.exp (n * σ * x ())
  let g : (ℝ≥0 ⊕ ℝ≥0 → ℝ) → ℝ := fun y ↦
    (∏ m ∈ s.erase n, Real.sign (m * σ * ((b m : ℝ) - b (m + 1)) -
        (if n < m then y (.inl (b m)) - y (.inl (b (m + 1)))
          else y (.inr (b m)) - y (.inr (b (m + 1)))))) *
      Real.exp (σ * (n * y (.inl (b (n + 1))) +
        ∑ i, k i * (if t i ≤ b (n + 1) then y (.inl (t i)) else y (.inr (t i)))))
  have hf : Measurable f := (measurable_sign.comp (by fun_prop)).mul (by fun_prop)
  have hg : Measurable g := by
    refine Measurable.mul ?_ ?_
    · refine Finset.measurable_fun_prod _ fun m _ ↦ measurable_sign.comp ?_
      split_ifs <;> fun_prop
    · refine Real.measurable_exp.comp (Measurable.const_mul (Measurable.add ((measurable_pi_apply _).const_mul _) ?_) _)
      refine Finset.measurable_fun_sum _ fun i _ ↦ Measurable.const_mul ?_ _
      split_ifs <;> fun_prop
  let X : Ω → Unit → ℝ := fun ω _ ↦ W (b n) ω - W (b (n + 1)) ω
  let Y : Ω → ℝ≥0 ⊕ ℝ≥0 → ℝ := fun ω i ↦
    Sum.elim (fun t ↦ W (min t (b (n + 1))) ω) (fun t ↦ W (max t (b n)) ω - W (b n) ω) i
  have hind : IndepFun (f ∘ X) (g ∘ Y) P := (indep_increment hW hlt.le).comp hf hg
  -- the integrand factorises
  have hexp : ∀ ω, ∑ i, (k i : ℝ) * W (t i) ω =
      n * (W (b n) ω - W (b (n + 1)) ω) + (n * Y ω (.inl (b (n + 1))) +
        ∑ i, k i * (if t i ≤ b (n + 1) then Y ω (.inl (t i)) else Y ω (.inr (t i)))) := by
    intro ω
    have h1 : (n : ℝ) * W (b n) ω = ∑ i, (k i : ℝ) * (if b n ≤ t i then W (b n) ω else 0) := by
      have hcast : (n : ℝ) = ∑ i with b n ≤ t i, (k i : ℝ) := by exact_mod_cast hsum.symm
      rw [hcast, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have h2 : Y ω (.inl (b (n + 1))) = W (b (n + 1)) ω := by simp [Y]
    rw [h2]
    have h3 : (n : ℝ) * (W (b n) ω - W (b (n + 1)) ω) + (n * W (b (n + 1)) ω +
        ∑ i, k i * (if t i ≤ b (n + 1) then Y ω (.inl (t i)) else Y ω (.inr (t i)))) =
        n * W (b n) ω +
        ∑ i, k i * (if t i ≤ b (n + 1) then Y ω (.inl (t i)) else Y ω (.inr (t i))) := by ring
    rw [h3, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne (k i) 0 with h0 | h0
    · simp [h0]
    rcases hout i h0 with h | h
    · have : ¬ b n ≤ t i := not_le.2 (h.trans_lt hlt)
      simp [Y, h, this]
    · have : ¬ t i ≤ b (n + 1) := not_le.2 (hlt.trans_le h)
      simp only [h, this, ite_true, ite_false, Y, Sum.elim_inr, max_eq_left h]
      ring
  have hfac : ∀ ω, (∏ m ∈ s, sgn σ b m (W · ω)) * Real.exp (σ * ∑ i, k i * W (t i) ω) =
      (f ∘ X) ω * (g ∘ Y) ω := by
    intro ω
    have hprod : ∏ m ∈ s, sgn σ b m (W · ω) =
        Real.sign (n * σ * ((b n : ℝ) - b (n + 1)) - (W (b n) ω - W (b (n + 1)) ω)) *
        ∏ m ∈ s.erase n, Real.sign (m * σ * ((b m : ℝ) - b (m + 1)) -
          (if n < m then Y ω (.inl (b m)) - Y ω (.inl (b (m + 1)))
            else Y ω (.inr (b m)) - Y ω (.inr (b (m + 1))))) := by
      rw [← Finset.mul_prod_erase s _ hs]
      congr 1
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hne := Finset.ne_of_mem_erase hm
      unfold sgn
      congr 2
      split_ifs with hnm
      · have e1 : b m ≤ b (n + 1) := hb.antitone hnm
        have e2 : b (m + 1) ≤ b (n + 1) := hb.antitone (by omega)
        simp [Y, e1, e2]
      · have e1 : b n ≤ b m := hb.antitone (by omega)
        have e2 : b n ≤ b (m + 1) := hb.antitone (by omega)
        simp [Y, e1, e2]
    have hE : Real.exp (σ * ∑ i, k i * W (t i) ω) =
        Real.exp (n * σ * (W (b n) ω - W (b (n + 1)) ω)) *
        Real.exp (σ * (n * Y ω (.inl (b (n + 1))) +
          ∑ i, k i * (if t i ≤ b (n + 1) then Y ω (.inl (t i)) else Y ω (.inr (t i))))) := by
      rw [← Real.exp_add, hexp ω]
      congr 1
      ring
    rw [hprod, hE]
    simp only [Function.comp, f, g, X]
    ring
  simp_rw [hfac]
  have mX : AEMeasurable X P := AEMeasurable.of_eval fun _ ↦ (mW _).sub (mW _)
  have m1 : AEStronglyMeasurable (f ∘ X) P := (hf.comp_aemeasurable mX).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (g ∘ Y) P := by
    refine AEMeasurable.aestronglyMeasurable ?_
    have mY : ∀ i, AEMeasurable (fun ω ↦ Y ω i) P := by
      rintro (u | u)
      · exact mW _
      · exact (mW _).sub (mW _)
    refine AEMeasurable.mul ?_ ?_
    · refine Finset.aemeasurable_fun_prod _ fun m _ ↦ measurable_sign.comp_aemeasurable ?_
      split_ifs
      · exact ((mY _).sub (mY _)).const_sub _
      · exact ((mY _).sub (mY _)).const_sub _
    · refine Real.measurable_exp.comp_aemeasurable
        (AEMeasurable.const_mul (((mY _).const_mul _).add ?_) _)
      refine Finset.aemeasurable_fun_sum _ fun i _ ↦ AEMeasurable.const_mul ?_ _
      split_ifs
      · exact mY _
      · exact mY _
  rw [hind.integral_fun_mul_eq_mul_integral m1 m2]
  have h0 : ∫ ω, (f ∘ X) ω ∂P = 0 := integral_sign_increment hW hlt.le (n * σ)
  rw [h0, zero_mul]

end

end GbmTwin
