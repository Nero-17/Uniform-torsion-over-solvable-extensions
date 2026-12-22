import Q473Plus.Effect.FrameUnique
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} (M : X.Modules) {J : Type}
    (U : J → X.Opens) (f : ∀ i, SheafOfModules.over M (U i) ≅ SheafOfModules.unit _)

theorem coefficient_overlap (s : Γ(M,⊤)) (a : ∀ i, Γ(X,U i))
    (ha : ∀ i, M.presheaf.map (homOfLE le_top).op s = a i • frameOfIso M (U i) (f i))
    (i k : J) (b : Γ(X,U i ⊓ U k))
    (tr : M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op
      (frameOfIso M (U i) (f i)) =
      b • M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op
      (frameOfIso M (U k) (f k))) :
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op (a i) * b =
      X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op (a k) := by
  have res (j : J) (h : U i ⊓ U k ≤ U j) :
      X.presheaf.map (homOfLE h).op (a j) • M.presheaf.map (homOfLE h).op
        (frameOfIso M (U j) (f j)) =
      M.presheaf.map (homOfLE (le_top : U i ⊓ U k ≤ ⊤)).op s := by
    rw [← Scheme.Modules.map_smul,← ha,← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  have eq := (res i inf_le_left).trans (res k inf_le_right).symm
  rw [tr,smul_smul] at eq
  exact frame_unique M _ (f k) inf_le_right _ _ eq

theorem coefficient_germ (p : X) (hp : ∀ i, p ∈ U i) (s : Γ(M,⊤)) (a : ∀ i, Γ(X,U i))
    (ha : ∀ i, M.presheaf.map (homOfLE le_top).op s = a i • frameOfIso M (U i) (f i))
    (i k : J) (b : Γ(X,U i ⊓ U k))
    (tr : M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op
      (frameOfIso M (U i) (f i)) =
      b • M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op
      (frameOfIso M (U k) (f k))) :
    X.presheaf.germ _ p (hp i) (a i) * X.presheaf.germ (U i ⊓ U k) p ⟨hp i,hp k⟩ b =
      X.presheaf.germ _ p (hp k) (a k) := by
  have hv : p ∈ U i ⊓ U k := ⟨hp i,hp k⟩
  have eq := congrArg (X.presheaf.germ _ p hv) (coefficient_overlap M U f s a ha i k b tr)
  rw [map_mul] at eq
  have res (j : J) (h : U i ⊓ U k ≤ U j) : X.presheaf.germ _ p hv
      (X.presheaf.map (homOfLE h).op (a j)) = X.presheaf.germ _ p (hp j) (a j) :=
    ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE h) p hv) (a j)
  rwa [res i inf_le_left,res k inf_le_right] at eq
end
end Q473Plus.Effect.Payload
