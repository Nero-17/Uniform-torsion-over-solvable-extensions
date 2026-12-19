import Q473Plus.Effect.AffineTransitions
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) {V : X.Opens}

omit [IsIntegral X] in
theorem basic_standard (av : IsAffineOpen V) (s : Γ(X,V)) :
    letI := (baseRing π V).toAlgebra
    letI := (baseRing π (X.basicOpen s)).toAlgebra
    Algebra.IsStandardSmooth K (Localization.Away s) →
    Algebra.IsStandardSmooth K Γ(X,X.basicOpen s) := by
  let _ := (baseRing π V).toAlgebra
  let _ := (baseRing π (X.basicOpen s)).toAlgebra
  let f := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
  let _ := f.toAlgebra
  have : IsScalarTower K Γ(X,V) Γ(X,X.basicOpen s) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change baseRing π (X.basicOpen s) a = f (baseRing π V a)
    unfold baseRing f
    simp only [CommRingCat.hom_comp,RingHom.comp_apply]
    conv_rhs => rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  have := av.isLocalization_of_eq_basicOpen s (homOfLE (X.basicOpen_le s)) rfl
  intro std
  exact Algebra.IsStandardSmooth.of_algEquiv
    ((IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s)
      Γ(X,X.basicOpen s)).restrictScalars K)

theorem section_refinement [Smooth π] (av : IsAffineOpen V) :
    ∃ t : Finset Γ(X,V), (⨆ s : t, X.basicOpen s.val) = V ∧
      ∀ s : t, Nonempty (X.basicOpen s.val) ∧ IsAffineOpen (X.basicOpen s.val) ∧
        letI := (baseRing π (X.basicOpen s.val)).toAlgebra
        Algebra.IsStandardSmooth K Γ(X,X.basicOpen s.val) := by
  let _ := (baseRing π V).toAlgebra
  obtain ⟨t,ht,std⟩ := smooth_affine_refinement π (rechart av (RingEquiv.refl Γ(X,V)))
    (rechart_base av _ π (fun _ => rfl))
  refine ⟨t,av.iSup_basicOpen_eq_self_iff.mpr ht,?_⟩
  intro s
  obtain ⟨nz,h⟩ := std s.val s.property
  refine ⟨?_,av.basicOpen s.val,basic_standard π av s.val h⟩
  by_contra he
  apply nz
  apply eq_zero_of_basicOpen_eq_bot
  exact bot_unique (fun p hp => (he ⟨⟨p,hp⟩⟩).elim)
end
end Q473Plus.Effect.Payload
