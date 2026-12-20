import CommonGraph
import CommonTotal
import Q473Plus.Effect.AssignmentGate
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

open Payload
theorem coversPatch.fromTransfer (h : coversPatch model target source graph z)
    (valid : Query K (Fin n ⊕ Fin c)) (total : mapsToTarget valid source graph z)
    {T : Scheme.{0}} [IsIntegral T] (j : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion j]
    (w : A) (live : w ≠ 0) (coord : Fin n → A)
    (patch : ∀ y : A →ₐ[L] Ω, y w ≠ 0 → holds id target (Sum.elim (y ∘ coord) z))
    (full : Algebra.adjoin L (Set.range coord) = ⊤)
    (E : List (Formula L (Fin n))) (rel : relations coord E)
    (r : Fin m → R) (span : Algebra.adjoin L (Set.range r) = ⊤)
    (F : List (Formula L (Fin m))) (src : relations r F)
    (G : Fin n → Formula L (Fin m))
    [IsReduced R] [Algebra.FiniteType L R]
    (sourceSpec : ∀ x : Fin m → Ω, holds id source (Sum.elim x z) ↔
      ∀ p ∈ F, chartExpression x p = 0)
    (validSpec : ∀ y : Fin n → Ω, holds id valid (Sum.elim y z) →
      ∀ p ∈ E, chartExpression y p = 0)
    (value : ∀ (x : Fin m → Ω) (y : Fin n → Ω),
      holds id graph (Sum.elim x (Sum.elim y z)) → ∀ i, chartExpression x (G i) = y i) :
    ∃ σ : A →ₐ[L] R, (∀ i, σ (coord i) = chartExpression r (G i)) ∧
      IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ j) := by
  refine h.fromGraph j w live coord patch full E rel r span F src G ?_
    (fun x => (sourceSpec x).mp) value
  intro u
  have hs : holds id source (Sum.elim (u ∘ r) z) :=
    (sourceSpec _).mpr ((algebra_assignment r span F src _).mpr ⟨u,fun _ => rfl⟩)
  obtain ⟨y,hy,hg⟩ := total _ hs
  exact ⟨y,hg,validSpec y hy⟩
#print axioms coversPatch.fromTransfer
end Q473Plus.Effect.Atlas.Query
