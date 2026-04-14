import IntuitionisticDoCalculus.JDoCalculus
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Probabilistic

Finite-support probabilistic semantics for the paper's main `j`-do-calculus
results. This module works with `PMF`, Mathlib's probability-mass-function
monad, and proves the three main do-calculus rules as equalities of stochastic
kernels.
-/

noncomputable section

open PMF

namespace IntuitionisticDoCalculus

/-- A stochastic kernel from `Γ` to `Y` in the finite-support semantics. -/
abbrev Kernel (Γ Y : Type*) := Γ → PMF Y

/-- A conditional kernel taking context `Γ`, controlled variable `Z`, and output
    `Y`. This is the paper's `k : Γ × Z ⇒ Dist Y`, curried for convenience. -/
abbrev ConditionalKernel (Γ Z Y : Type*) := Γ → Z → PMF Y

/-- A stochastic intervention policy on `Z` indexed by the context `Γ`. -/
abbrev Policy (Γ Z : Type*) := Γ → PMF Z

/-- Observation of a concrete value `z = obs γ` just evaluates the conditional
    kernel at the observed value. -/
def observeValue {Γ Z Y : Type*} (k : ConditionalKernel Γ Z Y) (obs : Γ → Z) : Kernel Γ Y :=
  fun γ => k γ (obs γ)

/-- Deterministic intervention policy induced by a chosen observed value. -/
def deterministicPolicy {Γ Z : Type*} (obs : Γ → Z) : Policy Γ Z :=
  fun γ => PMF.pure (obs γ)

/-- Intervene by replacing the `Z`-mechanism with a policy `μ` and integrating
    the conditional kernel against it. -/
def doIntervention {Γ Z Y : Type*} (k : ConditionalKernel Γ Z Y) (μ : Policy Γ Z) : Kernel Γ Y :=
  fun γ => (μ γ).bind (k γ)

/-- Conditional independence in the cut model, expressed as pointwise
    factorization through the context. -/
def CondIndepGiven {Γ Z Y : Type*} (k : ConditionalKernel Γ Z Y) (k₀ : Kernel Γ Y) : Prop :=
  ∀ γ z, k γ z = k₀ γ

/-- Kernel factorization and curried conditional independence are equivalent. -/
theorem condIndep_iff_factorization {Γ Z Y : Type*}
    (k : ConditionalKernel Γ Z Y) (k₀ : Kernel Γ Y) :
    CondIndepGiven k k₀ ↔ k = fun γ _z => k₀ γ := by
  constructor
  · intro hk
    funext γ z
    exact hk γ z
  · intro hk γ z
    simp [hk]

/-- Intervening with a deterministic policy is the same as evaluating the kernel
    at the observed value. This is the raw action/observation correspondence. -/
theorem doIntervention_deterministic_eq_observe {Γ Z Y : Type*}
    (k : ConditionalKernel Γ Z Y) (obs : Γ → Z) :
    doIntervention k (deterministicPolicy obs) = observeValue k obs := by
  funext γ
  simp [doIntervention, deterministicPolicy, observeValue]

/-- Probabilistic Rule 1: if the response kernel is independent of `Z`, then
    replacing `Z` by any policy leaves the response kernel unchanged. -/
theorem rule1_probabilistic {Γ Z Y : Type*}
    (k : ConditionalKernel Γ Z Y) (k₀ : Kernel Γ Y) (μ : Policy Γ Z)
    (hindep : CondIndepGiven k k₀) :
    doIntervention k μ = k₀ := by
  funext γ
  have hkγ : k γ = fun _z => k₀ γ := by
    funext z
    exact hindep γ z
  simp [doIntervention, hkγ]

/-- Observing a concrete value also leaves the response kernel unchanged under
    the same independence premise. -/
theorem observation_eq_of_condIndep {Γ Z Y : Type*}
    (k : ConditionalKernel Γ Z Y) (k₀ : Kernel Γ Y) (obs : Γ → Z)
    (hindep : CondIndepGiven k k₀) :
    observeValue k obs = k₀ := by
  funext γ
  exact hindep γ (obs γ)

/-- Probabilistic Rule 2: with a deterministic intervention policy induced by
    an observed value, action and observation agree. -/
theorem rule2_probabilistic {Γ Z Y : Type*}
    (k : ConditionalKernel Γ Z Y) (k₀ : Kernel Γ Y) (obs : Γ → Z)
    (hindep : CondIndepGiven k k₀) :
    doIntervention k (deterministicPolicy obs) = observeValue k obs := by
  calc
    doIntervention k (deterministicPolicy obs) = k₀ :=
      rule1_probabilistic k k₀ (deterministicPolicy obs) hindep
    _ = observeValue k obs :=
      (observation_eq_of_condIndep k k₀ obs hindep).symm

/-- Stronger Rule 2 corollary: under conditional independence, both the action
    and the corresponding observation equal the same base kernel `k₀`. -/
theorem rule2_probabilistic_eq_base {Γ Z Y : Type*}
    (k : ConditionalKernel Γ Z Y) (k₀ : Kernel Γ Y) (obs : Γ → Z)
    (hindep : CondIndepGiven k k₀) :
    doIntervention k (deterministicPolicy obs) = k₀ ∧
      observeValue k obs = k₀ := by
  constructor
  · exact rule1_probabilistic k k₀ (deterministicPolicy obs) hindep
  · exact observation_eq_of_condIndep k k₀ obs hindep

/-- Probabilistic Rule 3: if the response kernel ignores `Z`, then any two
    interventions on `Z` yield the same resulting kernel. -/
theorem rule3_probabilistic {Γ Z Y : Type*}
    (k : ConditionalKernel Γ Z Y) (k₀ : Kernel Γ Y) (μ ν : Policy Γ Z)
    (hindep : CondIndepGiven k k₀) :
    doIntervention k μ = doIntervention k ν := by
  rw [rule1_probabilistic k k₀ μ hindep, rule1_probabilistic k k₀ ν hindep]

/-- Classical/point-valued specialization of Rule 1 for a fixed value of `Z`. -/
theorem rule1_pointValue {Γ Z Y : Type*}
    (k : ConditionalKernel Γ Z Y) (k₀ : Kernel Γ Y) (obs : Γ → Z)
    (hindep : CondIndepGiven k k₀) :
    doIntervention k (deterministicPolicy obs) = k₀ := by
  exact rule1_probabilistic k k₀ (deterministicPolicy obs) hindep

end IntuitionisticDoCalculus
