import JoinStandard26
import Cover25
import ReturnChart51

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
open scoped TensorProduct
namespace Cartier473
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem tensor_chart53 (j : Fin m)
    (φ : Γ(S, ⊤) ⊗[ℤ] Γ(projective (Fin m), coordOpen j) →+* Γ(P, π₂ ⁻¹ᵁ coordOpen j))
    (onto : Function.Surjective φ)
    (left : ∀ c : Γ(S, ⊤), ambientCoeff26 (S := S) j c =
      φ (c ⊗ₜ[ℤ] (1 : Γ(projective (Fin m), coordOpen j))))
    (right : ∀ k : Fin m, linear07_coord S j k =
      φ ((1 : Γ(S, ⊤)) ⊗ₜ[ℤ] coordRatio k j))
    (generate : Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) = ⊤) :
    Function.Surjective (ambientEval26 (S := S) j) := by
  let ι : Γ(projective (Fin m), coordOpen j) →+* Γ(P, π₂ ⁻¹ᵁ coordOpen j) :=
    φ.comp (Algebra.TensorProduct.includeRight :
      Γ(projective (Fin m), coordOpen j) →ₐ[ℤ]
        Γ(S, ⊤) ⊗[ℤ] Γ(projective (Fin m), coordOpen j)).toRingHom
  have lift (b : Γ(projective (Fin m), coordOpen j)) :
      ∃ p, ambientEval26 (S := S) j p = ι b := by
    have hb : b ∈ Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) := by
      rw [generate]
      trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      change ∃ p, ambientEval26 (S := S) j p = φ ((1 : Γ(S, ⊤)) ⊗ₜ[ℤ] coordRatio k j)
      rw [← right]
      by_cases h : k = j
      · subst k
        refine ⟨1, ?_⟩
        unfold linear07_coord
        rw [map_one, coord_pivot25, map_one]
      · exact ⟨MvPolynomial.X ⟨k, h⟩, by simp [ambientEval26]⟩
    | algebraMap n =>
      exact ⟨(n : MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤)), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, hp, hq, map_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p * q, by rw [map_mul, hp, hq, map_mul]⟩
  intro t
  obtain ⟨z, rfl⟩ := onto t
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    obtain ⟨p, hp⟩ := lift b
    change ambientEval26 (S := S) j p = φ ((1 : Γ(S, ⊤)) ⊗ₜ[ℤ] b) at hp
    refine ⟨MvPolynomial.C a * p, ?_⟩
    rw [map_mul, hp, show ambientEval26 (S := S) j (MvPolynomial.C a) =
      ambientCoeff26 (S := S) j a by simp [ambientEval26], left, ← map_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by rw [map_add, hp, hq, map_add]⟩

end Cartier473
