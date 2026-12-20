import CommonDominance
import Q473Plus.Effect.AffineSeparation
import Q473Plus.Effect.CandidateDominance
namespace Q473Plus.Effect.Atlas.Query
open AlgebraicGeometry CategoryTheory
variable {K L Ω A R : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Field L] [Algebra L Ω] [CommRing A] [IsDomain A] [Algebra L A]
  [Algebra.FiniteType L A] [CommRing R] [Algebra L R]
  {c m n : ℕ} {model : Query K (Fin c)} {target : Query K (Fin n ⊕ Fin c)}
  {source : Query K (Fin m ⊕ Fin c)} {graph : Query K (Fin m ⊕ Fin n ⊕ Fin c)}
  {z : Fin c → Ω}

theorem coversPatch.dominant (h : coversPatch model target source graph z)
    {T : Scheme.{0}} [IsIntegral T] (j : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion j]
    (σ : A →ₐ[L] R) (w : A) (live : w ≠ 0) (coord : Fin n → A)
    (patch : ∀ y : A →ₐ[L] Ω, y w ≠ 0 → holds id target (Sum.elim (y ∘ coord) z))
    (realize : ∀ (y : A →ₐ[L] Ω) x, holds id source (Sum.elim x z) →
      holds id graph (Sum.elim x (Sum.elim (y ∘ coord) z)) →
        ∃ u : R →ₐ[L] Ω, u.comp σ = y) :
    IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ j) := by
  apply (Payload.GeometricFamily.Ranked.ChildTags.candidate_dominant_iff j σ.toRingHom).mpr
  intro a b e
  have van : w * (a - b) = 0 := by
    apply affine_separates (K := L) Ω
    intro y
    rw [map_mul]
    by_cases hw : y w = 0
    · rw [hw,zero_mul]
    obtain ⟨x,hx,hg⟩ := h.2.2 _ (patch y hw)
    obtain ⟨u,rfl⟩ := realize y x hx hg
    change σ a = σ b at e
    rw [map_sub,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,e,sub_self,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp van).resolve_left live)
#print axioms coversPatch.dominant
end Q473Plus.Effect.Atlas.Query

