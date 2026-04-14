import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.Sieves

/-!
# Sites

Paper-local site-theoretic infrastructure for the Lean verification in
`docalculustopos.tex`.
-/

open CategoryTheory

universe u v

namespace IntuitionisticDoCalculus

/-- A causal site is a small category equipped with a Grothendieck topology. -/
structure CausalSite where
  C : Type u
  [instCategory : Category.{v} C]
  J : GrothendieckTopology C

attribute [instance] CausalSite.instCategory

/-- The subobject classifier of a presheaf topos, presented as the sieve-valued
    presheaf `c ↦ Sieve c`. -/
def subobjectClassifierPresheaf (C : Type u) [Category.{v} C] :
    Cᵒᵖ ⥤ Type (max u v) where
  obj X := Sieve X.unop
  map f := Sieve.pullback f.unop
  map_id X := by
    funext S
    simp
  map_comp f g := by
    funext S
    simp
    exact Sieve.pullback_comp S

/-- On each object, the presheaf subobject classifier is literally the type of
    sieves on that object. -/
theorem subobjectClassifierPresheaf_obj (C : Type u) [Category.{v} C] (X : Cᵒᵖ) :
    (subobjectClassifierPresheaf C).obj X = Sieve X.unop :=
  rfl

/-- On morphisms, the presheaf subobject classifier acts by pullback of sieves. -/
theorem subobjectClassifierPresheaf_map (C : Type u) [Category.{v} C]
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (subobjectClassifierPresheaf C).map f = Sieve.pullback f.unop :=
  rfl

end IntuitionisticDoCalculus
