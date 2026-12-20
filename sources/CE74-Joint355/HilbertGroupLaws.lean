import HilbertPointEquality

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {X S T V : Scheme.{0}} {h : X ⟶ S} {b : T ⟶ S}

abbrev Point (h : X ⟶ S) (b : T ⟶ S) := {x : T ⟶ X // x ≫ h = b}

def restrict (u : V ⟶ T) (x : Point h b) : Point h (u ≫ b) :=
  ⟨u ≫ x.val, by rw [Category.assoc, x.property]⟩

variable (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)

def sum (x y : Point h b) : Point h b :=
  ⟨pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ a, by
    rw [Category.assoc, ha, ← Category.assoc, pullback.lift_fst, x.property]⟩

def unitPoint (b : T ⟶ S) : Point h b :=
  ⟨b ≫ e, by rw [Category.assoc, he, Category.comp_id]⟩

theorem restrict_sum (u : V ⟶ T) (x y : Point h b) :
    restrict u (sum a ha x y) = sum a ha (restrict u x) (restrict u y) := by
  apply Subtype.ext
  simp only [restrict, sum, ← Category.assoc]
  apply congrArg (fun k => k ≫ a)
  apply pullback.hom_ext <;> simp

theorem restrict_unit (u : V ⟶ T) (b : T ⟶ S) :
    restrict u (unitPoint e he b) = unitPoint e he (u ≫ b) := by
  apply Subtype.ext
  exact (Category.assoc u b e).symm

structure Laws (b : T ⟶ S) : Prop where
  left : ∀ x : Point h b, sum a ha (unitPoint e he b) x = x
  right : ∀ x : Point h b, sum a ha x (unitPoint e he b) = x
  comm : ∀ x y : Point h b, sum a ha x y = sum a ha y x
  assoc : ∀ x y z : Point h b, sum a ha (sum a ha x y) z = sum a ha x (sum a ha y z)

theorem point_ext [IsSeparated h] [IsReduced T] (x y : Point h b)
    (test : ∀ (L : Type) [Field L] [IsAlgClosed L] (u : Spec (.of L) ⟶ T),
      restrict u x = restrict u y) : x = y := by
  apply Subtype.ext
  apply hilbertPointEquality h _ _ (x.property.trans y.property.symm)
  intro L _ _ u
  exact congrArg Subtype.val (test L u)

theorem laws_of_geometric [IsSeparated h]
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L] (c : Spec (.of L) ⟶ S),
      Laws a ha e he c) [IsReduced T] (b : T ⟶ S) : Laws a ha e he b := by
  constructor
  · intro x
    apply point_ext
    intro L _ _ u
    rw [restrict_sum, restrict_unit]
    exact (points L (u ≫ b)).left _
  · intro x
    apply point_ext
    intro L _ _ u
    rw [restrict_sum, restrict_unit]
    exact (points L (u ≫ b)).right _
  · intro x y
    apply point_ext
    intro L _ _ u
    rw [restrict_sum, restrict_sum]
    exact (points L (u ≫ b)).comm _ _
  · intro x y z
    apply point_ext
    intro L _ _ u
    simp only [restrict_sum]
    exact (points L (u ≫ b)).assoc _ _ _

end
end Q473Plus.Effect.Payload.HilbertGroup
