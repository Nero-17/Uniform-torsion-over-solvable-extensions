import Q473Plus.Effect.BoxRegular
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (hp : ∀ i, genericPoint X ∈ U i) (t : J → X.functionFieldˣ)
  (norm : ∀ i k, (t i : X.functionField) • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)))

include norm in
theorem regular_glue (cover : iSup U = ⊤) (m : ℕ) (w : X.functionField)
    (hw : ∀ i, w * (t i : X.functionField)^m ∈ imageRing π (U i)) :
    ∃ s : Γ(linePower D m,⊤), ∀ i,
      (linePower D m).presheaf.germ ⊤ (genericPoint X) trivial s =
        (w * (t i : X.functionField)^m) • (linePower D m).presheaf.germ _ _ (hp i)
          (frameOfIso _ _ (powerTriv D _ (f i) m)) := by
  letI := baseField π
  let M := linePower D m
  let F := fun j => powerTriv D _ (f j) m
  let v := fun j => frameOfIso M (U j) (F j)
  have ex (i : J) : ∃ a : Γ(X,U i), X.presheaf.germ _ _ (hp i) a = w * (t i : X.functionField)^m :=
    hw i
  choose a ha using ex
  have compat (i k : J) :
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op (a i • v i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op (a k • v k) := by
    obtain ⟨b,hb,tr⟩ := scaled_transition D U f (genericPoint X) hp
      (RingEquiv.refl X.functionField) (fun j => (t j : X.functionField)) norm i k
    have h := power_transition D U f i k b tr m
    rw [Scheme.Modules.map_smul,Scheme.Modules.map_smul]
    unfold v F M
    erw [h,smul_smul]
    congr 1
    have hv : genericPoint X ∈ U i ⊓ U k := ⟨hp i,hp k⟩
    apply germ_injective_of_isIntegral X _ hv
    have res (j : J) (g : U i ⊓ U k ≤ U j) : X.presheaf.germ _ _ hv
        (X.presheaf.map (homOfLE g).op (a j)) = X.presheaf.germ _ _ (hp j) (a j) :=
      ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE g) _ hv) _
    change (X.presheaf.germ _ _ hv b : X.functionField) * (t i : X.functionField) = ↑(t k) at hb
    rw [map_mul,map_pow,res i inf_le_left,res k inf_le_right,ha,ha,← hb,mul_pow]
    ring
  obtain ⟨s,hs⟩ := (TopCat.Sheaf.existsUnique_gluing' ⟨_,M.isSheaf⟩ U ⊤
    (fun i => homOfLE le_top) (by simp [cover]) (fun i => a i • v i) compat).exists
  refine ⟨s,fun i => ?_⟩
  rw [← ha i]
  exact coefficient_at_generic M _ (F i) _ s _ (hs i)
end
end Q473Plus.Effect.Payload
