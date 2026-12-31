import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Three facts on the standard Gaussian of a finite-dimensional inner product space:
hyperplanes are null, `E[sign⟪v,g⟫ ⟪w,g⟫] = √(2/π) ⟪v,w⟫` for a unit vector `v`,
and `E[⟪w,g⟫²] = ‖w‖²`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped RealInnerProductSpace NNReal

namespace R3.H3L.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The law of `⟪w, g⟫` is the centred normal law with variance `‖w‖²`. -/
lemma map_inner (w : E) :
    (stdGaussian E).map (fun g => inner ℝ w g) = gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ w)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  exact h

theorem gauss_hyperplane (v : E) (hv : v ≠ 0) : stdGaussian E {g | inner ℝ v g = 0} = 0 := by
  have hm : Measurable fun g : E => inner ℝ v g := by fun_prop
  have : {g : E | inner ℝ v g = 0} = (fun g => inner ℝ v g) ⁻¹' {0} := by ext g; simp
  rw [this, ← Measure.map_apply hm (measurableSet_singleton _), map_inner]
  have h0 : (‖v‖ ^ 2).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ ^ 2 := by positivity
    exact (Real.toNNReal_pos.2 this).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) h0
  exact measure_singleton _

lemma memLp_inner (w : E) : MemLp (fun g => inner ℝ w g) 2 (stdGaussian E) :=
  IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ w) 2 (by norm_num)

theorem gauss_sq (w : E) : ∫ g, (inner ℝ w g) ^ 2 ∂stdGaussian E = ‖w‖ ^ 2 := by
  have h0 : ∫ g, inner ℝ w g ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ w)
  have h := variance_dual_stdGaussian (innerSL ℝ w)
  rw [innerSL_apply_norm] at h
  have h1 := variance_of_integral_eq_zero (μ := stdGaussian E) (X := fun g => inner ℝ w g)
    (by fun_prop) h0
  exact h1.symm.trans h

/-- The mean absolute value of a standard normal variable. -/
lemma integral_abs_gaussian : ∫ x, |x| ∂gaussianReal 0 1 = √(2 / π) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun y => (√(2 * π))⁻¹ * (y * rexp (-y ^ 2 / 2))) |x| := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, sq_abs]
    ring
  rw [e, integral_comp_abs (f := fun y => (√(2 * π))⁻¹ * (y * rexp (-y ^ 2 / 2))),
    integral_const_mul]
  have hI : ∫ y in Set.Ioi (0:ℝ), y * rexp (-y ^ 2 / 2) = 1 := by
    have hd : ∀ x ∈ Set.Ici (0:ℝ), HasDerivAt (fun y => -rexp (-y ^ 2 / 2))
        (x * rexp (-x ^ 2 / 2)) x := by
      intro x _
      have := (((hasDerivAt_pow 2 x).neg.div_const 2).exp).neg
      convert this using 1
      simp
      ring
    have ht : Tendsto (fun y : ℝ => -rexp (-y ^ 2 / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => -y ^ 2 / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const
          (by norm_num)
      simpa using (tendsto_exp_atBot.comp h1).neg
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun x hx => mul_nonneg (le_of_lt hx) (exp_pos _).le) ht]
    simp
  rw [hI, mul_one]
  have hp := pi_pos
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

noncomputable def sgn (v : E) (g : E) : ℝ := if 0 < inner ℝ v g then 1 else -1

lemma measurable_sgn (v : E) : Measurable (sgn v) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
    measurable_const

lemma integrable_sgn_mul (v w : E) :
    Integrable (fun g => sgn v g * inner ℝ w g) (stdGaussian E) := by
  refine ((memLp_inner w).integrable (by norm_num)).bdd_mul (c := 1)
    (measurable_sgn v).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  unfold sgn; split_ifs <;> simp

/-- The part orthogonal to `v` does not contribute: reflect in the line through `v`. -/
lemma integral_sgn_mul_orth (v u : E) (hu : inner ℝ v u = 0) :
    ∫ g, sgn v g * inner ℝ u g ∂stdGaussian E = 0 := by
  let R := (Submodule.span ℝ {v}).reflection
  have hR : MeasurePreserving R (stdGaussian E) (stdGaussian E) :=
    ⟨R.continuous.measurable, stdGaussian_map R⟩
  have hv : R v = v :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)
  have hu' : R u = -u :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu)
  have h1 : ∀ g, inner ℝ v (R g) = inner ℝ v g := by
    intro g
    conv_lhs => rw [← hv]
    exact R.inner_map_map _ _
  have h2 : ∀ g, inner ℝ u (R g) = -inner ℝ u g := by
    intro g
    have : R (-u) = u := by rw [map_neg, hu', neg_neg]
    conv_lhs => rw [← this]
    rw [R.inner_map_map, inner_neg_left]
  have h3 := hR.integral_comp R.toHomeomorph.measurableEmbedding
    (fun g => sgn v g * inner ℝ u g)
  have h4 : (fun g => sgn v (R g) * inner ℝ u (R g)) = fun g => -(sgn v g * inner ℝ u g) := by
    funext g
    simp only [sgn, h1, h2, mul_neg]
  rw [h4, integral_neg] at h3
  linarith

theorem gauss_sign_mul (v w : E) (hv : ‖v‖ = 1) :
    ∫ g, (if 0 < inner ℝ v g then (1:ℝ) else -1) * inner ℝ w g ∂stdGaussian E =
      √(2 / Real.pi) * inner ℝ v w := by
  change ∫ g, sgn v g * inner ℝ w g ∂stdGaussian E = _
  set c : ℝ := inner ℝ v w with hc
  set u : E := w - c • v with hu
  have hperp : inner ℝ v u = 0 := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, ← hc]
    ring
  have hsplit : (fun g => sgn v g * inner ℝ w g) =
      fun g => c * (sgn v g * inner ℝ v g) + sgn v g * inner ℝ u g := by
    funext g
    have : w = c • v + u := by rw [hu]; abel
    conv_lhs => rw [this]
    rw [inner_add_left, real_inner_smul_left]
    ring
  rw [hsplit, integral_add ((integrable_sgn_mul v v).const_mul c) (integrable_sgn_mul v u),
    integral_const_mul, integral_sgn_mul_orth v u hperp, add_zero, mul_comm]
  congr 1
  have habs : (fun g => sgn v g * inner ℝ v g) = fun g => |inner ℝ v g| := by
    funext g
    unfold sgn
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.1 h)]
  have hm : Measurable fun g : E => inner ℝ v g := by fun_prop
  rw [habs, ← integral_map (f := fun x : ℝ => |x|) hm.aemeasurable
    (by exact continuous_abs.aestronglyMeasurable), map_inner, hv]
  simp only [one_pow, Real.toNNReal_one]
  exact integral_abs_gaussian

/-- A concrete case: for a unit vector, `E|⟪v,g⟫| = √(2/π)`. -/
theorem gauss_abs (v : E) (hv : ‖v‖ = 1) :
    ∫ g, (if 0 < inner ℝ v g then (1:ℝ) else -1) * inner ℝ v g ∂stdGaussian E = √(2 / Real.pi) := by
  rw [gauss_sign_mul v v hv, real_inner_self_eq_norm_sq, hv]
  ring

/-- Non-vacuity: a unit vector exists, here in `ℝ` itself. -/
theorem hypotheses_satisfiable : ∃ v : ℝ, ‖v‖ = 1 ∧ v ≠ 0 := ⟨1, by simp, one_ne_zero⟩

end R3.H3L.Gauss

#print axioms R3.H3L.Gauss.gauss_hyperplane
#print axioms R3.H3L.Gauss.gauss_sign_mul
#print axioms R3.H3L.Gauss.gauss_sq