import ImageKernel94
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
namespace Cartier473
theorem imageGen99 {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (p : R →+* A) (f : A →+* B) (I : Ideal R) (G : Set R)
    (gen : Ideal.span G = I) (vanish : ∀ x ∈ G, f (p x) = 0)
    (back : ∀ y, f y = 0 → y ∈ Ideal.span (p '' G)) :
    Ideal.map p I = RingHom.ker f := by
  rw [← gen, Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact RingHom.mem_ker.mpr (vanish x hx)
  · intro y hy
    exact back y (RingHom.mem_ker.mp hy)
variable {S X : Scheme.{0}} [IsAffine S] {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
set_option backward.isDefEq.respectTransparency false in
theorem imageFixed99 (i : X ⟶ P) (j : Fin m)
    (I : Ideal (MvPolynomial (Fin m) Γ(S, ⊤)))
    (G : Set (MvPolynomial (Fin m) Γ(S, ⊤)))
    (gen : Ideal.span G = I)
    (surj : Function.Surjective (ambientEval26 (S := S) j))
    (vanish : ∀ x ∈ G, (i.app (standard_open09 S j).1).hom
      (ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j x)) = 0)
    (back : ∀ y, (i.app (standard_open09 S j).1).hom
      (ambientEval26 (S := S) j y) = 0 →
        y ∈ Ideal.span ((dehom11 Γ(S, ⊤) j) '' G)) :
    Ideal.map (ambientEval26 (S := S) j)
      (Ideal.map (dehom11 Γ(S, ⊤) j) I) =
        i.ker.ideal (standard_open09 S j) := by
  rw [imageGen99 (dehom11 Γ(S, ⊤) j)
    ((i.app (standard_open09 S j).1).hom.comp
      (ambientEval26 (S := S) j)) I G gen vanish back]
  exact imageKernelMap94 i (standard_open09 S j) _ surj
end Cartier473
