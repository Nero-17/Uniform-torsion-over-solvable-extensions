import Q473Plus.Effect.ProjectiveOverlap
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} (D : X.Modules) {U V : X.Opens}

def smaller_triv (i : U ≤ V)
    (f : SheafOfModules.over D V ≅ SheafOfModules.unit _) :
    SheafOfModules.over D U ≅ SheafOfModules.unit _ :=
  ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE i)).app D).symm ≪≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE i)).mapIso f ≪≫
      SheafOfModules.overMapUnitIso (homOfLE i)

theorem trivial_refinement (line : isLineModule D) (hu : IsAffineOpen U) :
    ∃ (n : ℕ) (s : Fin n → Γ(X,U)),
      (∀ i, Nonempty (X.basicOpen (s i))) ∧
      (⨆ i, X.basicOpen (s i)) = U ∧
      Nonempty (∀ i, SheafOfModules.over D (X.basicOpen (s i)) ≅ SheafOfModules.unit _) := by
  classical
  have point (x : U) : ∃ r : Γ(X,U), x.val ∈ X.basicOpen r ∧
      Nonempty (SheafOfModules.over D (X.basicOpen r) ≅ SheafOfModules.unit _) := by
    obtain ⟨V,hx,⟨f⟩⟩ := line x
    obtain ⟨r,hr,h⟩ := hu.exists_basicOpen_le (⟨x.val,hx⟩ : V) x.property
    exact ⟨r,h,⟨smaller_triv D hr f⟩⟩
  choose r hr tr using point
  obtain ⟨t,ht⟩ := hu.isCompact.elim_finite_subcover
    (fun x => (X.basicOpen (r x) : Set X)) (fun x => (X.basicOpen (r x)).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hr _⟩)
  let a := (Fintype.equivFin (↥t)).symm
  refine ⟨_,fun i => r (a i).val,fun i => ⟨⟨_,hr _⟩⟩,?_,⟨fun i => (tr _).some⟩⟩
  apply le_antisymm (iSup_le fun i => X.basicOpen_le _)
  intro x hx
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hyt,hxy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨i,hi⟩ := a.surjective ⟨y,hyt⟩
  apply TopologicalSpace.Opens.mem_iSup.mpr
  exact ⟨i,by rw [hi]; exact hxy⟩
end
end Q473Plus.Effect.Payload
