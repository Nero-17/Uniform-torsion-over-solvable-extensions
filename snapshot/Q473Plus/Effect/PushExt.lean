import Q473Plus.Effect.FrameNonzero
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X Y : Scheme.{0}} (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
  (x : Y ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U)

include h in
theorem push_ext {N : Y.Modules} (a b : M ⟶ (Scheme.Modules.pushforward x).obj N)
    (eq : a.app U (frameOfIso M U f) = b.app U (frameOfIso M U f)) : a = b := by
  apply Scheme.Modules.hom_ext
  intro V
  ext s
  let W := V ⊓ U
  let l : W ⟶ V := homOfLE inf_le_left
  let r : W ⟶ U := homOfLE inf_le_right
  let k := (TopologicalSpace.Opens.map x.base).map l
  have inj : Function.Injective (N.presheaf.map k.op) := by
    let m : x ⁻¹ᵁ V ⟶ x ⁻¹ᵁ W := homOfLE (inf_chart U x h V)
    have id : N.presheaf.map k.op ≫ N.presheaf.map m.op = 𝟙 _ := by
      rw [← Functor.map_comp, Subsingleton.elim (k.op ≫ m.op) (𝟙 _), N.presheaf.map_id]
    exact Function.LeftInverse.injective (g := N.presheaf.map m.op)
      (fun y => ConcreteCategory.congr_hom id y)
  have nat (c : M ⟶ (Scheme.Modules.pushforward x).obj N) {D : X.Opens}
      (i : W ⟶ D) (z : Γ(M,D)) :
      c.app W (M.presheaf.map i.op z) =
        N.presheaf.map ((TopologicalSpace.Opens.map x.base).map i).op (c.app D z) :=
    ConcreteCategory.congr_hom (c.mapPresheaf.naturality i.op) z
  apply inj
  obtain ⟨d,hd⟩ := iso_local_frame M U f W inf_le_right (M.presheaf.map l.op s)
  refine (nat a l s).symm.trans (Eq.trans ?_ (nat b l s))
  rw [← hd,Scheme.Modules.Hom.app_smul,Scheme.Modules.Hom.app_smul,
    nat a r,nat b r,eq]
end
end Q473Plus.Effect.Payload
