import Q473Plus.Effect.AffineTransitions
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
theorem restricted_basis {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) {V W : X.Opens} [Nonempty V] [Nonempty W]
    (av : IsAffineOpen V) (aw : IsAffineOpen W) (g : W ≤ V) {n : ℕ} :
    letI := (baseRing π V).toAlgebra
    letI := (baseRing π W).toAlgebra
    ∀ (b : Basis (Fin n) Γ(X,V) (KaehlerDifferential K Γ(X,V))) (x : Fin n → Γ(X,V)),
      (∀ k, b k = D K Γ(X,V) (x k)) →
      ∃ c : Basis (Fin n) Γ(X,W) (KaehlerDifferential K Γ(X,W)),
        ∀ k, c k = D K Γ(X,W) (X.presheaf.map (homOfLE g).op (x k)) := by
  let _ := (baseRing π V).toAlgebra
  let _ := (baseRing π W).toAlgebra
  let f := (X.presheaf.map (homOfLE g).op).hom
  let _ := f.toAlgebra
  have hf := Scheme.Hom.etale_appLE (𝟙 X) av aw g
  unfold Scheme.Hom.appLE at hf
  simp only [Scheme.Hom.id_app] at hf
  have et : Algebra.Etale Γ(X,V) Γ(X,W) := hf
  have tower : IsScalarTower K Γ(X,V) Γ(X,W) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change baseRing π W a = f (baseRing π V a)
    unfold baseRing f
    simp only [CommRingCat.hom_comp,RingHom.comp_apply]
    conv_rhs => rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  intro b x h
  exact ⟨etaleFrame Γ(X,W) b, etaleFrame_D Γ(X,W) b x h⟩
end
end Q473Plus.Effect.Payload

