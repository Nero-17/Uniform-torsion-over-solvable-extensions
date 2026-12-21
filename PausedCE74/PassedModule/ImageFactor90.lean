import ImageEval84

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
namespace Cartier473
variable {S X D : Scheme.{0}} [IsAffine S] {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)

theorem imageFactor90 (i : X ⟶ P) [QuasiCompact i] (d : D ⟶ X) [QuasiCompact d] (j : Fin m)
    (V : (P).affineOpens) (h : V ≤ standard_open09 S j)
    (J K : Ideal (MvPolynomial {r : Fin m // r ≠ j} Γ(S, ⊤)))
    (eqJ : Ideal.map (ambientEval26 (S := S) j) J =
      i.ker.ideal (standard_open09 S j))
    (eqK : Ideal.map (ambientEval26 (S := S) j) K =
      (d ≫ i).ker.ideal (standard_open09 S j))
    (inc : J ≤ K) :
    ∃ e : i.ker.ideal V ≤ (d ≫ i).ker.ideal V,
      ∀ x : Γ(P, V.1), Ideal.Quotient.factor e
        (Ideal.Quotient.mk (i.ker.ideal V) x) =
          Ideal.Quotient.mk ((d ≫ i).ker.ideal V) x := by
  have e : i.ker.ideal V ≤ (d ≫ i).ker.ideal V := by
    rw [← imageEval84 i j V h J eqJ, ← imageEval84 (d ≫ i) j V h K eqK]
    exact Ideal.map_mono inc
  exact ⟨e, fun _ => rfl⟩

theorem imageKernel90 {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (q : R →+* A) (f : A →+* B) :
    RingHom.ker q ≤ RingHom.ker (f.comp q) := by
  intro x hx
  change f (q x) = 0
  rw [RingHom.mem_ker.mp hx, map_zero]

end Cartier473
