import AtlasSection21MatrixPass
import AtlasSection21Dual
import AtlasSection21Jac
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [Algebra K ℂ] {b c m r : ℕ}
theorem section_matrix_basis21 (R : Fin r → Type) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, Algebra ℂ (R i)]
    (x : ∀ i, Fin b → R i) (full : ∀ i, Algebra.adjoin ℂ (Set.range (x i)) = ⊤)
    (z : Fin c → ℂ) (E : Fin r → List (Formula K (Fin b ⊕ Fin c)))
    (rel : ∀ i, relations (x i) ((E i).map (specializeGraphParameter z)))
    (f : Fin r → Fin m → Fin b)
    (base : ∀ i, Module.Basis (Fin m) (R i) (KaehlerDifferential ℂ (R i)))
    (coord : ∀ i k, base i k = D ℂ (R i) (x i (f i k))) :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (V : Fin r → Fin m → Fin b → Formula K (Fin b ⊕ Fin (c+d)))
      (W : Fin r → Fin b → Fin m → Formula K (Fin b ⊕ Fin (c+d))),
      let G := fun i => (E i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))
      ∃ B : ∀ i, Fin b → Fin (G i).length → Formula K (Fin b ⊕ Fin (c+d)),
        Query.holds id (overlapConj 1 fun i => frameTest19 (G i) (f i) (V i) (B i) (W i))
          (Fin.append z u) := by
  choose δ dual using fun i => basis_dual21 (x i) (f i) (base i) (coord i)
  exact section_matrix_pass21 R x full z E rel f δ (fun i => (dual i).1) base coord
    (fun i w hw => section_relations21 z (E i) (x i) (full i) (rel i) w hw)
#print axioms section_matrix_basis21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

