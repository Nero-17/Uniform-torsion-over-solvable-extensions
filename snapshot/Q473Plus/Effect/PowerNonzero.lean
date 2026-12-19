import Q473Plus.Effect.PowerForms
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
theorem power_nonzero (cover : iSup U = ⊤) (m : ℕ) (s : Γ(linePower D m,⊤)) (nz : s ≠ 0)
    (i : J) (a : Γ(X,U i)) (ha : (linePower D m).presheaf.map (homOfLE le_top).op s =
      a • frameOfIso _ _ (powerTriv D _ (f i) m)) : a ≠ 0 := by
  intro h
  let M := linePower D m
  let F := fun j => powerTriv D _ (f j) m
  choose c hc using fun j => local_coefficient M (U j) (F j) s
  have hi : c i = a := by
    apply frame_unique M _ (F i) le_rfl
    rw [show homOfLE (le_refl (U i)) = 𝟙 _ from rfl,op_id,M.presheaf.map_id]
    exact (hc i).symm.trans ha
  have vanish (k : J) : M.presheaf.map (homOfLE (le_top : U k ≤ ⊤)).op s = 0 := by
    obtain ⟨b,_,tr⟩ := scaled_transition D U f (genericPoint X) hp
      (RingEquiv.refl X.functionField) (fun j => (t j : X.functionField)) norm i k
    have eq := coefficient_germ M U F _ hp s c hc i k _ (power_transition D U f i k b tr m)
    rw [hi,h,map_zero,zero_mul] at eq
    have ck : c k = 0 := by
      apply germ_injective_of_isIntegral X _ (hp k)
      rw [map_zero,← eq]
    rw [hc,ck,zero_smul]
  apply nz
  have ex := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ U ⊤
    (fun i => homOfLE le_top) (by simp [cover]) (fun j => (0 : Γ(M,U j)))
    (by intro j k; simp)
  exact ex.unique vanish (fun j => map_zero _)
end
end Q473Plus.Effect.Payload
