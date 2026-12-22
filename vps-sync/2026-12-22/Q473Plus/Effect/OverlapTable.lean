import Q473Plus.Effect.AffineRegular
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Module KaehlerDifferential
variable {K F J : Type} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional F (KaehlerDifferential K F)] {m : ℕ}

def overlapTable [DecidableEq F] [Encodable K]
    (dim : finrank F (KaehlerDifferential K F) = m)
    (A : J → CrossChart K F m)
    (R : J → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] [∀ i, Algebra K (R i)] [∀ i, Algebra (R i) F]
    [∀ i, IsScalarTower K (R i) F] [∀ i, IsFractionRing (R i) F]
    (x : ∀ i, Fin (A i).n → R i) (full : ∀ i, Algebra.adjoin K (Set.range (x i)) = ⊤)
    (hx : ∀ i, (A i).x = algebraMap (R i) F ∘ x i)
    (S : J → J → Type) [∀ i j, CommRing (S i j)] [∀ i j, Algebra K (S i j)]
    [∀ i j, Algebra (S i j) F] [∀ i j, IsScalarTower K (S i j) F]
    [∀ i j, IsFractionRing (S i j) F] (n : J → J → ℕ)
    (z : ∀ i j, Fin (n i j) → S i j)
    (gen : ∀ i j, Algebra.adjoin K (Set.range (z i j)) = ⊤)
    (reg : ∀ i j, (A i).regularFrame (S i j) ∧ (A j).regularFrame (S i j)) :
    ∀ i j, {p : Formula K (Fin (n i j)) //
      algebraMap (S i j) F (chartExpression (z i j) p) =
        ((A j).basis dim).det ((A i).basis dim)} :=
  fun i j => overlapExpression dim (A j) (A i) (x j) (full j) (hx j)
    (z i j) (gen i j) (reg i j).2 (reg i j).1

theorem table_transitions {X : Scheme.{0}} [IsIntegral X]
    (U : J → X.Opens) (p : X) (hp : ∀ i, p ∈ U i) (e : X.presheaf.stalk p ≃+* F)
    (dim : finrank F (KaehlerDifferential K F) = m)
    (A : J → CrossChart K F m) [∀ i j, Algebra K Γ(X,U i ⊓ U j)]
    (n : J → J → ℕ) (z : ∀ i j, Fin (n i j) → Γ(X,U i ⊓ U j))
    (table : ∀ i j, {q : Formula K (Fin (n i j)) //
      e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ (chartExpression (z i j) q)) =
        ((A j).basis dim).det ((A i).basis dim)}) :
    ∃ a : Transitions U, (∀ i j, a.val i j = chartExpression (z i j) (table i j).val) ∧
      ∀ i j, e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ (a.val i j)) =
        ((A j).basis dim).det ((A i).basis dim) := by
  obtain ⟨a,h⟩ := differential_transitions U p hp e (fun i => (A i).basis dim)
    (fun i j => chartExpression (z i j) (table i j).val) (fun i j => (table i j).property)
  exact ⟨a,fun i j => by rw [h],fun i j => by rw [h]; exact (table i j).property⟩
end Q473Plus.Effect.Payload
