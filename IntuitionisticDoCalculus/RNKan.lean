import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# RNKan

External Radon-Nikodym reweighting identities for interventional laws.

This module packages the measurable-space side of the paper's RN+Kan bridge:
when an interventional law is absolutely continuous with respect to an
observational law, the intervention can be represented by a density and
expectations may be computed by reweighting the observational measure.

This is intentionally more modest than a full internal distribution-monad or
Markov-category development inside an arbitrary topos.
-/

noncomputable section

open CategoryTheory MeasureTheory
open scoped ENNReal

namespace IntuitionisticDoCalculus

/-- Differential causal density of an interventional law relative to an
observational law. -/
noncomputable def differentialCausalDensity
    {α : Type*} [MeasurableSpace α]
    (P_obs P_do : Measure α) : α → ℝ≥0∞ :=
  P_do.rnDeriv P_obs

/-- Absolute continuity allows the interventional law to be recovered by
reweighting the observational law with the differential causal density. -/
theorem interventionalLaw_eq_withDensity
    {α : Type*} [MeasurableSpace α]
    (P_obs P_do : Measure α) [P_do.HaveLebesgueDecomposition P_obs]
    (hac : P_do ≪ P_obs) :
    P_obs.withDensity (differentialCausalDensity P_obs P_do) = P_do := by
  simpa [differentialCausalDensity] using
    (Measure.withDensity_rnDeriv_eq P_do P_obs hac)

/-- For nonnegative observables, interventional expectation is observational
expectation reweighted by the differential causal density. -/
theorem interventionalExpectation_eq_lintegral_density
    {α : Type*} [MeasurableSpace α]
    (P_obs P_do : Measure α) [P_do.HaveLebesgueDecomposition P_obs]
    (hac : P_do ≪ P_obs) {Y : α → ℝ≥0∞} (hY : AEMeasurable Y P_obs) :
    ∫⁻ x, Y x ∂P_do =
      ∫⁻ x, Y x * differentialCausalDensity P_obs P_do x ∂P_obs := by
  calc
    ∫⁻ x, Y x ∂P_do =
        ∫⁻ x, Y x ∂P_obs.withDensity (differentialCausalDensity P_obs P_do) := by
          rw [interventionalLaw_eq_withDensity P_obs P_do hac]
    _ =
        ∫⁻ x, Y x * differentialCausalDensity P_obs P_do x ∂P_obs := by
          simpa [differentialCausalDensity, Pi.mul_apply, mul_comm] using
            (MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
              (μ := P_obs)
              (f := differentialCausalDensity P_obs P_do)
              ((Measure.measurable_rnDeriv P_do P_obs).aemeasurable)
              hY)

/-- Packaged witness for the RN+Kan bridge used in the paper: a density
recovering the interventional law and inducing reweighted expectations. -/
structure RNKanBridge
    {α : Type*} [MeasurableSpace α]
    (P_obs P_do : Measure α) where
  density : α → ℝ≥0∞
  law_eq : P_obs.withDensity density = P_do

/-- Build the RN+Kan bridge from absolute continuity. -/
noncomputable def rnKanBridgeOfAbsCont
    {α : Type*} [MeasurableSpace α]
    (P_obs P_do : Measure α) [P_do.HaveLebesgueDecomposition P_obs]
    (hac : P_do ≪ P_obs) : RNKanBridge P_obs P_do where
  density := differentialCausalDensity P_obs P_do
  law_eq := interventionalLaw_eq_withDensity P_obs P_do hac

end IntuitionisticDoCalculus
