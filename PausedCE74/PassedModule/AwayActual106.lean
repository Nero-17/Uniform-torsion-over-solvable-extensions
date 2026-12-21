import AwayProduct90


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
theorem awayActual106 {S : Scheme.{0}} {m : ℕ} (j : Fin m)
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤))
    (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (push : IsPushout f g (CommRingCat.ofHom (ambientCoeff26 (S := S) j))
      ((prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m)).app (coordOpen j))) :
    ∀ y : Γ(S ⨯ projective (Fin m),
      (prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m)) ⁻¹ᵁ coordOpen j),
      ∃ p, ambientEval26 (S := S) j p = y ∧
        ∀ q, ambientEval26 (S := S) j q = y ↔
          q - p ∈ RingHom.ker (ambientEval26 (S := S) j) := by
  intro y
  obtain ⟨p, hp⟩ := away_product_surjective90 j f g push y
  refine ⟨p, hp, ?_⟩
  intro q
  rw [RingHom.mem_ker, map_sub, hp, sub_eq_zero]
end Cartier473
