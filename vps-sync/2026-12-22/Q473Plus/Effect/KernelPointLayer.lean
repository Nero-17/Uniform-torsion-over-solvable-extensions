import Q473.DepthBridge.Primary
import Q473.Variety.Points
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473Plus.Effect.KernelPoint
variable {K : Type} [Field K] (A : AbelianVariety K) (p n : ℕ)
abbrev mulMap (m : ℕ) : A.obj ⟶ A.obj := m • (show A.sections A.obj from 𝟙 _)
abbrev torsionScheme := equalizer (mulMap A (p^n)) (mulMap A 0)

abbrev inclusion : torsionScheme A p n ⟶ A.obj := equalizer.ι _ _
variable (T : Over (Spec (.of K)))

theorem mulMap_app (x : A.sections T) (m : ℕ) :
    (show T ⟶ A.obj from x) ≫ mulMap A m = (show T ⟶ A.obj from m • x) := by
  change A.restrict (show T ⟶ A.obj from x) (m • (show A.sections A.obj from 𝟙 _)) = m • x
  rw [map_nsmul, show A.restrict (show T ⟶ A.obj from x) (𝟙 _) = x from Category.comp_id (show T ⟶ A.obj from x)]

theorem factors (x : A.sections T) :
    ((show T ⟶ A.obj from x) ≫ mulMap A (p^n) =
      (show T ⟶ A.obj from x) ≫ mulMap A 0) ↔ x ∈ killedBy (A.sections T) p n := by
  rw [mulMap_app, mulMap_app, zero_smul]
  rfl

def sections := T ⟶ torsionScheme A p n
def kernelEquiv : sections A p n T ≃ killedBy (A.sections T) p n where
  toFun y := ⟨(show T ⟶ torsionScheme A p n from y) ≫ inclusion A p n,
    (factors A p n T _).mp (by rw [Category.assoc,Category.assoc,equalizer.condition])⟩
  invFun x := equalizer.lift (show T ⟶ A.obj from x.val) ((factors A p n T x.val).mpr x.property)
  left_inv y := by
    apply (cancel_mono (inclusion A p n)).mp
    exact equalizer.lift_ι _ _
  right_inv x := Subtype.ext (equalizer.lift_ι _ _)

instance : AddCommGroup (sections A p n T) := (kernelEquiv A p n T).addCommGroup
def kernelAddEquiv : sections A p n T ≃+ killedBy (A.sections T) p n :=
  (kernelEquiv A p n T).addEquiv

theorem kernel_natural {S : Over (Spec (.of K))} (u : S ⟶ T) (x : sections A p n T) :
    (kernelAddEquiv A p n S (u ≫ (show T ⟶ torsionScheme A p n from x))).val =
      A.restrict u (kernelAddEquiv A p n T x).val :=
  Category.assoc _ _ _

theorem kernel_galois (σ : Field.absoluteGaloisGroup K) (x : sections A p n (geometricSpec K)) :
    (kernelAddEquiv A p n (geometricSpec K)
      (specAction σ ≫ (show geometricSpec K ⟶ torsionScheme A p n from x))).val =
      σ • (kernelAddEquiv A p n (geometricSpec K) x).val :=
  kernel_natural A p n _ _ _
end Q473Plus.Effect.KernelPoint
