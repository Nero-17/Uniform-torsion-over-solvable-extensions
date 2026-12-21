import Join05

open AlgebraicGeometry CategoryTheory

namespace Cartier473

variable {X P : Scheme.{0}} (i : X ⟶ P) [IsClosedImmersion i]

noncomputable def cover06 (U : P.affineOpens) : X.affineOpens :=
  ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩

theorem cover06_covers {ι : Type*} (A : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ k, y ∈ (A k).1) :
    ∀ x : X, ∃ k, x ∈ (cover06 i (A k)).1 := by
  intro x
  obtain ⟨k, hk⟩ := cover (i x)
  exact ⟨k, hk⟩

theorem cover06_surjective (U : P.affineOpens) :
    Function.Surjective (i.app U.1).hom :=
  i.app_surjective U.1 U.2

theorem cover06_join (I : X.IdealSheafData) (N : ℕ) (hN : 0 < N)
    {ι : Type*} (A : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ k, y ∈ (A k).1)
    (K : ∀ j, Ideal Γ(P, (A j).1)) (h : ∀ j, Γ(P, (A j).1))
    (image : ∀ j, I.ideal (cover06 i (A j)) = Ideal.map (i.app (A j).1).hom (K j))
    (colon : ∀ j, {z : Γ(P, (A j).1) | h j * z ∈ RingHom.ker (i.app (A j).1).hom} =
      (RingHom.ker (i.app (A j).1).hom : Set Γ(P, (A j).1)))
    (power : ∀ j, K j ^ (2 * N) ⊔ RingHom.ker (i.app (A j).1).hom =
      Ideal.span {h j} ⊔ RingHom.ker (i.app (A j).1).hom)
    (x : X) (V : X.affineOpens) (hv : x ∈ V.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ V.1 x hv).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) :=
  join05 I N hN (fun j => cover06 i (A j)) (cover06_covers i A cover)
    (R := fun j => Γ(P, (A j).1)) (fun j => (i.app (A j).1).hom)
    (fun j => cover06_surjective i (A j)) K h image colon power x V hv

end Cartier473
