import IntuitionisticDoCalculus.Sites
import Mathlib.Order.Heyting.Basic

/-!
# LawvereTierney

Paper-local formalization of Lawvere-Tierney topologies, `j`-stable truth, and
the Grothendieck-to-Lawvere-Tierney construction used in the manuscript.
-/

open CategoryTheory

namespace IntuitionisticDoCalculus

/-- A Lawvere-Tierney topology represented as a closure operator on a Heyting
    algebra of truth values. -/
structure LawvereTierneyTopology (H : Type*) [HeytingAlgebra H] where
  j : H → H
  preserves_top : j ⊤ = ⊤
  idempotent : ∀ a, j (j a) = j a
  preserves_meet : ∀ a b, j (a ⊓ b) = j a ⊓ j b

/-- `φ` is `j`-stable when it holds locally on a `j`-cover, modeled as
    `j φ = ⊤`. -/
def JStable {H : Type*} [HeytingAlgebra H] (τ : LawvereTierneyTopology H) (φ : H) : Prop :=
  τ.j φ = ⊤

/-- `φ` is `j`-closed when applying the topology does not change it. -/
def JClosed {H : Type*} [HeytingAlgebra H] (τ : LawvereTierneyTopology H) (φ : H) : Prop :=
  τ.j φ = φ

/-- The trivial/Boolean specialization of the causal topology. -/
def identityLawvereTierney (H : Type*) [HeytingAlgebra H] : LawvereTierneyTopology H where
  j := id
  preserves_top := rfl
  idempotent := fun _ => rfl
  preserves_meet := fun _ _ => rfl

/-- A `j`-closed proposition remains unchanged after a second application of `j`. -/
theorem JClosed.idempotent_value {H : Type*} [HeytingAlgebra H]
    {τ : LawvereTierneyTopology H} {φ : H} (hφ : JClosed τ φ) :
    τ.j (τ.j φ) = φ := by
  rw [τ.idempotent, hφ]

/-- Every `j`-stable proposition has top closure. This is a convenience lemma
    for manuscript-style proofs phrased in terms of local truth. -/
theorem JStable.eq_top {H : Type*} [HeytingAlgebra H]
    {τ : LawvereTierneyTopology H} {φ : H} (hφ : JStable τ φ) :
    τ.j φ = ⊤ :=
  hφ

/-- A Grothendieck topology induces a Lawvere-Tierney-style closure operator on
    sieves in the presheaf topos. This is the paper-local version of the
    Grothendieck/Lawvere-Tierney bridge. -/
theorem grothendieckToLawvereTierney
    {C : Type*} [SmallCategory C] (J : GrothendieckTopology C) (X : C) :
    ∃ (cl : Sieve X → Sieve X),
      (cl ⊤ = ⊤) ∧
      (∀ S, cl (cl S) = cl S) ∧
      (∀ S T, cl (S ⊓ T) = cl S ⊓ cl T) := by
  refine ⟨fun S => {
    arrows := fun {Y} (f : Y ⟶ X) => S.pullback f ∈ J Y
    downward_closed := by
      intro Y Z f hf g
      rw [Sieve.pullback_comp]
      exact J.pullback_stable g hf }, ?_, ?_, ?_⟩
  · apply Sieve.ext
    intro Y f
    constructor
    · intro _
      trivial
    · intro _
      show (⊤ : Sieve X).pullback f ∈ J Y
      rw [Sieve.pullback_top]
      exact J.top_mem Y
  · intro S
    apply Sieve.ext
    intro Y f
    constructor
    · intro hcl
      apply J.transitive hcl (S.pullback f)
      intro Z g hg
      rw [← Sieve.pullback_comp]
      exact hg
    · intro hcl
      apply J.superset_covering _ hcl
      intro Z g _
      show S.pullback (g ≫ f) ∈ J Z
      rw [Sieve.pullback_comp]
      exact J.pullback_stable g hcl
  · intro S T
    apply Sieve.ext
    intro Y f
    simp only [Sieve.inter_apply]
    constructor
    · intro h
      rw [Sieve.pullback_inter] at h
      exact ⟨J.superset_covering inf_le_left h, J.superset_covering inf_le_right h⟩
    · intro h
      rcases h with ⟨hS, hT⟩
      rw [Sieve.pullback_inter]
      apply J.transitive hS
      intro Z g hg
      rw [Sieve.pullback_inter]
      have hSgf : S (g ≫ f) := hg
      rw [← Sieve.pullback_comp, ← Sieve.pullback_comp,
        Sieve.pullback_eq_top_of_mem S hSgf, top_inf_eq, Sieve.pullback_comp]
      exact J.pullback_stable g hT

/-- Under the identity topology, `j`-stability reduces to ordinary truth
    (`φ = ⊤`) as in the classical Boolean semantics. -/
theorem jStable_identity_iff {H : Type*} [HeytingAlgebra H] (φ : H) :
    JStable (identityLawvereTierney H) φ ↔ φ = ⊤ := by
  rfl

end IntuitionisticDoCalculus
