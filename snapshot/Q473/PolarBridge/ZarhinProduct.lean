import Q473.PolarBridge.ActualSplit

/-! Projection onto the first copy of B in the fourfold Zarhin product. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K]

/-- The product comparison over the ground field, on every test scheme. -/
structure ZarhinProduct (B dual X : AbelianVariety K) where
  equiv : ∀ T : Over (Spec (.of K)),
    X.sections T ≃+ (Fin 4 → (B.sections T × dual.sections T))
  natural : ∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (x : X.sections T) (i : Fin 4),
    equiv S (X.restrict v x) i =
      (B.restrict v (equiv T x i).1, dual.restrict v (equiv T x i).2)
  dim_eq : X.dim = 4 * (B.dim + dual.dim)
  dual_dim : dual.dim = B.dim

namespace ZarhinProduct

variable {B dual X : AbelianVariety K} (D : ZarhinProduct B dual X)

include D in
theorem ambient : X.dim = 8 * B.dim := by
  rw [D.dim_eq, D.dual_dim]
  omega

def inclusion (T : Over (Spec (.of K))) : B.sections T →+ X.sections T :=
  AddMonoidHom.mk'
    (fun x => (D.equiv T).symm (fun i => if i = 0 then (x, 0) else 0)) (by
      intro x y
      rw [← map_add]
      apply congrArg (D.equiv T).symm
      funext i
      by_cases h : i = 0 <;> simp [h])

def projection (T : Over (Spec (.of K))) : X.sections T →+ B.sections T :=
  AddMonoidHom.mk' (fun x => (D.equiv T x 0).1) (by
    intro x y
    simp only [map_add, Pi.add_apply, Prod.fst_add])

theorem equiv_inclusion (T : Over (Spec (.of K))) (x : B.sections T) (i : Fin 4) :
    D.equiv T (D.inclusion T x) i = if i = 0 then (x, 0) else 0 := by
  change D.equiv T ((D.equiv T).symm (fun k => if k = 0 then (x, 0) else 0)) i = _
  rw [AddEquiv.apply_symm_apply]

theorem projection_inclusion (T : Over (Spec (.of K))) (x : B.sections T) :
    D.projection T (D.inclusion T x) = x := by
  change (D.equiv T (D.inclusion T x) 0).1 = x
  rw [D.equiv_inclusion, ite_eq_left rfl]

theorem inclusion_natural {S T : Over (Spec (.of K))} (v : S ⟶ T) (x : B.sections T) :
    D.inclusion S (B.restrict v x) = X.restrict v (D.inclusion T x) := by
  apply (D.equiv S).injective
  funext i
  rw [D.equiv_inclusion, D.natural, D.equiv_inclusion]
  by_cases h : i = 0
  · simp [h]
  · simp [h]
    rfl

theorem projection_natural {S T : Over (Spec (.of K))} (v : S ⟶ T) (x : X.sections T) :
    D.projection S (X.restrict v x) = B.restrict v (D.projection T x) :=
  congrArg Prod.fst (D.natural v x 0)

/-- Ground-field naturality supplies equivariance for every fixing subgroup. -/
def actualSplit (F : IntermediateField K (AlgebraicClosure K)) : ActualSplit B X F where
  j := D.inclusion (geometricSpec K)
  p := D.projection (geometricSpec K)
  retract := D.projection_inclusion (geometricSpec K)
  geometric_j := ⟨⟨fun T _ => D.inclusion T, fun v _ x => D.inclusion_natural v x⟩, rfl⟩
  geometric_p := ⟨⟨fun T _ => D.projection T, fun v _ x => D.projection_natural v x⟩, rfl⟩
  equivariant_j := fun σ _ x =>
    D.inclusion_natural (specAction (show Field.absoluteGaloisGroup K from σ)) x
  equivariant_p := fun σ _ x =>
    D.projection_natural (specAction (show Field.absoluteGaloisGroup K from σ)) x

end ZarhinProduct
end Q473.PolarBridge
