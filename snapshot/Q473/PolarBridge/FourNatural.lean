import Q473.PolarBridge.GeometricFrames

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge AlgebraicGeometry CategoryTheory

namespace FourNatural

variable {U V : Type} [AddCommGroup U] [AddCommGroup V]

private def insert (i : Fin 2) : U →+ U × U :=
  if i = 0 then AddMonoidHom.inl U U else AddMonoidHom.inr U U

private def project (i : Fin 2) : U × U →+ U :=
  if i = 0 then AddMonoidHom.fst U U else AddMonoidHom.snd U U

def inclusion (i j : Fin 2) : U →+ LevelFour U := (insert i).comp (insert j)

def projection (i j : Fin 2) : LevelFour U →+ U := (project j).comp (project i)

def map (f : U →+ V) : LevelFour U →+ LevelFour V :=
  (f.prodMap f).prodMap (f.prodMap f)

theorem map_apply (f : U →+ V) (x : LevelFour U) :
    map f x = ((f x.1.1, f x.1.2), (f x.2.1, f x.2.2)) := rfl

theorem map_inclusion (f : U →+ V) (i j : Fin 2) (x : U) :
    map f (inclusion i j x) = inclusion i j (f x) := by
  fin_cases i <;> fin_cases j <;>
    simp [map_apply, inclusion, insert]

theorem projection_map (f : U →+ V) (i j : Fin 2) (x : LevelFour U) :
    projection i j (map f x) = f (projection i j x) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem sum_inclusions (x : LevelFour U) :
    (inclusion 0 0 x.1.1 + inclusion 0 1 x.1.2) +
      (inclusion 1 0 x.2.1 + inclusion 1 1 x.2.2) = x := by
  simp [inclusion, insert]

end FourNatural

open FourNatural
variable {K : Type} [Field K] {X : AbelianVariety K}

/-- A geometric group morphism on the fourth power, written directly
on the represented group functor after extension of the ground field. -/
structure FourNatural (X : AbelianVariety K) where
  app : ∀ (T : Over (Spec (.of K))), (T ⟶ geometricSpec K) → AddMonoid.End (LevelFour (X.sections T))
  natural : ∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (p : T ⟶ geometricSpec K)
    (x : LevelFour (X.sections T)),
    app S (v ≫ p) (FourNatural.map (X.restrict v) x) =
      FourNatural.map (X.restrict v) (app T p x)

namespace FourNatural

variable (f : FourNatural X)

def entry (i j a b : Fin 2) : GeometricEndFamily X where
  app T p := (projection i a).comp ((f.app T p).comp (inclusion j b))
  natural := by
    intro S T v p x
    change projection i a (f.app S (v ≫ p) (inclusion j b (X.restrict v x))) =
      X.restrict v (projection i a (f.app T p (inclusion j b x)))
    rw [← map_inclusion, f.natural, projection_map]

def matrix : FourMatrix ↥(geometricEndRing X) :=
  Matrix.of fun i j => Matrix.of fun a b =>
    ⟨(f.entry i j a b).app (geometricSpec K) (𝟙 _), f.entry i j a b, rfl⟩

abbrev points := f.app (geometricSpec K) (𝟙 _)

theorem matrix_apply (x : LevelFour X.Points) :
    fourPoints X f.matrix x = f.points x := by
  rw [fourPoints, Betti.fourAction_apply]
  have expansion := congrArg f.points (sum_inclusions x)
  rw [map_add, map_add, map_add] at expansion
  rw [← expansion]
  rfl

end FourNatural
end Q473.PolarBridge
end
