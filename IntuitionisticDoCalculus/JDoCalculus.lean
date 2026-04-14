import IntuitionisticDoCalculus.LawvereTierney

/-!
# JDoCalculus

Lean statements for the paper's three `j`-do-calculus rules, expressed in a
Heyting-algebra semantics of local truth.
-/

namespace IntuitionisticDoCalculus

/-- J1: inserting or deleting a `j`-stable observational premise does not change
    the `j`-closure of the target claim. This packages the manuscript's Rule 1
    as a Heyting-algebra identity. -/
theorem J1 {H : Type*} [HeytingAlgebra H]
    (τ : LawvereTierneyTopology H) (premise claim : H)
    (hpremise : JStable τ premise) :
    τ.j (premise ⊓ claim) = τ.j claim := by
  rw [τ.preserves_meet, hpremise, top_inf_eq]

/-- J2: a `j`-stable observation can be exchanged with a `j`-closed action. -/
theorem J2 {H : Type*} [HeytingAlgebra H]
    (τ : LawvereTierneyTopology H) (observation action : H)
    (haction : JClosed τ action) (hobservation : JStable τ observation) :
    τ.j (observation ⊓ action) = action := by
  rw [τ.preserves_meet, hobservation, top_inf_eq, haction]

/-- J3: the conjunction of two `j`-stable action premises is again `j`-stable. -/
theorem J3 {H : Type*} [HeytingAlgebra H]
    (τ : LawvereTierneyTopology H) (leftPremise rightPremise : H)
    (hleft : JStable τ leftPremise) (hright : JStable τ rightPremise) :
    JStable τ (leftPremise ⊓ rightPremise) := by
  rw [JStable, τ.preserves_meet, hleft, hright, top_inf_eq]

/-- Manuscript-aligned name for Rule 1. -/
theorem rule1_insertionDeletionObservations {H : Type*} [HeytingAlgebra H]
    (τ : LawvereTierneyTopology H) (premise claim : H)
    (hpremise : JStable τ premise) :
    τ.j (premise ⊓ claim) = τ.j claim :=
  J1 τ premise claim hpremise

/-- Manuscript-aligned name for Rule 2. -/
theorem rule2_actionObservationExchange {H : Type*} [HeytingAlgebra H]
    (τ : LawvereTierneyTopology H) (observation action : H)
    (haction : JClosed τ action) (hobservation : JStable τ observation) :
    τ.j (observation ⊓ action) = action :=
  J2 τ observation action haction hobservation

/-- Manuscript-aligned name for Rule 3. -/
theorem rule3_insertionDeletionActions {H : Type*} [HeytingAlgebra H]
    (τ : LawvereTierneyTopology H) (leftPremise rightPremise : H)
    (hleft : JStable τ leftPremise) (hright : JStable τ rightPremise) :
    JStable τ (leftPremise ⊓ rightPremise) :=
  J3 τ leftPremise rightPremise hleft hright

/-- Classical specialization of J1 under the identity topology. -/
theorem J1_identity {H : Type*} [HeytingAlgebra H] (premise claim : H)
    (hpremise : premise = ⊤) :
    (identityLawvereTierney H).j (premise ⊓ claim) = claim := by
  subst hpremise
  simp [identityLawvereTierney]

/-- Classical specialization of J2 under the identity topology. -/
theorem J2_identity {H : Type*} [HeytingAlgebra H] (observation action : H)
    (hobservation : observation = ⊤) :
    (identityLawvereTierney H).j (observation ⊓ action) = action := by
  subst hobservation
  simp [identityLawvereTierney]

/-- Classical specialization of J3 under the identity topology. -/
theorem J3_identity {H : Type*} [HeytingAlgebra H] (leftPremise rightPremise : H)
    (hleft : leftPremise = ⊤) (hright : rightPremise = ⊤) :
    JStable (identityLawvereTierney H) (leftPremise ⊓ rightPremise) := by
  subst hleft
  subst hright
  simp [JStable, identityLawvereTierney]

end IntuitionisticDoCalculus
