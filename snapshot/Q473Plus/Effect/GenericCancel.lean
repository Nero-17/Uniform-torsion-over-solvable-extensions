import Q473Plus.Effect.PowerSections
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

theorem frame_germ_ne (M : X.Modules) (V : X.Opens)
    (g : SheafOfModules.over M V ≅ SheafOfModules.unit _)
    (h : genericPoint X ∈ V) :
    M.presheaf.germ V _ h (frameOfIso M V g) ≠ 0 := by
  intro he
  obtain ⟨W,hW,i,j,eq⟩ := M.presheaf.germ_eq _ h h (frameOfIso M V g) 0
    (by rw [he,map_zero])
  rw [map_zero] at eq
  have bad : (1 : Γ(X,W)) = 0 := by
    apply frame_unique M V g (leOfHom i)
    rw [one_smul,zero_smul]
    exact eq
  have q := congrArg (X.presheaf.germ W _ hW) bad
  simpa using q

theorem coefficient_at_generic (M : X.Modules) (V : X.Opens)
    (g : SheafOfModules.over M V ≅ SheafOfModules.unit _)
    (h : genericPoint X ∈ V) (s : Γ(M,⊤)) (a : Γ(X,V))
    (ha : M.presheaf.map (homOfLE le_top).op s = a • frameOfIso M V g) :
    M.presheaf.germ ⊤ (genericPoint X) trivial s =
      (X.presheaf.germ V _ h a : X.functionField) • M.presheaf.germ V _ h (frameOfIso M V g) := by
  have eq := ConcreteCategory.congr_hom (M.presheaf.germ_res (homOfLE (le_top : V ≤ ⊤)) _ h) s
  rw [ConcreteCategory.comp_apply,ha] at eq
  exact eq.symm.trans ((underlyingModule M).germ_smul _ _ h a (frameOfIso M V g))

theorem generic_cancel (M : X.Modules) (V : X.Opens)
    (g : SheafOfModules.over M V ≅ SheafOfModules.unit _)
    (h : genericPoint X ∈ V) (a b : X.functionField)
    (eq : a • M.presheaf.germ V _ h (frameOfIso M V g) =
      b • M.presheaf.germ V _ h (frameOfIso M V g)) : a = b := by
  by_contra ne
  have hz := sub_eq_zero.mpr eq
  rw [← sub_smul] at hz
  have hu : IsUnit (a-b) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)
  apply frame_germ_ne M V g h
  have e := congrArg (fun x : stalkSpace M (genericPoint X) => (↑(hu.unit⁻¹) : X.functionField) • x) hz
  simpa only [smul_smul,show (↑(hu.unit⁻¹) : X.functionField) * (a-b) = 1 from hu.unit.inv_val,one_smul,smul_zero] using e
end
end Q473Plus.Effect.Payload
