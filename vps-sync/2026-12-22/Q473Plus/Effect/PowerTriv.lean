import Q473Plus.Effect.ExceptionLocus
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} (D : X.Modules)

def linePower : ℕ → X.Modules
  | 0 => SheafOfModules.unit X.ringCatSheaf
  | m+1 => tensorLine (linePower m) D

theorem power_eq (m : ℕ) : linePower D m =
    (fun M => tensorLine M D)^[m] (SheafOfModules.unit X.ringCatSheaf) := by
  induction m with
  | zero => rfl
  | succ m ih => exact (congrArg (fun M => tensorLine M D) ih).trans (Function.iterate_succ_apply' (fun M => tensorLine M D) m _).symm

def powerTriv (U : X.Opens) (f : SheafOfModules.over D U ≅ SheafOfModules.unit _) :
    ∀ m, SheafOfModules.over (linePower D m) U ≅ SheafOfModules.unit _
  | 0 => Iso.refl _
  | m+1 => tensorTriv (linePower D m) D U (powerTriv U f m) f

variable {J : Type} (U : J → X.Opens)
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)

theorem power_transition (i k : J) (a : Γ(X,U i ⊓ U k))
    (transition : D.presheaf.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op
        (frameOfIso D (U i) (f i)) =
      a • D.presheaf.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op
        (frameOfIso D (U k) (f k))) (m : ℕ) :
    (linePower D m).presheaf.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op
        (frameOfIso _ (U i) (powerTriv D _ (f i) m)) =
      a^m • (linePower D m).presheaf.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op
        (frameOfIso _ (U k) (powerTriv D _ (f k) m)) := by
  induction m with
  | zero =>
    rw [pow_zero,one_smul]
    change X.presheaf.map _ (1 : Γ(X,U i)) = X.presheaf.map _ (1 : Γ(X,U k))
    rw [map_one,map_one]
  | succ m ih =>
    simp only [powerTriv,linePower,tensor_frame]
    erw [product_res,product_res,ih,transition,product_smul,pow_succ]
    rfl
end
end Q473Plus.Effect.Payload
