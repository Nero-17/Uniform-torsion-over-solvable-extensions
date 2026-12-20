import AtlasSection21Matrix
import AtlasSection21Rows
import AtlasCoeffEncode
import AtlasParamPull
import AtlasSectionExpress19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200

theorem section_anchor_encode22 (K : Type) [Field K] [Algebra K ℂ] {p c r : ℕ}
    (R : Type) [CommRing R] [Algebra ℂ R]
    (x : Fin p → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (z : Fin c → ℂ) (P Q H T : Fin r → R) (D : R) :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (A B C E : Fin r → Formula K (Fin p ⊕ Fin (c+d)))
      (F : Formula K (Fin p ⊕ Fin (c+d))),
      let y := Fin.append z u
      (∀ q : Formula K (Fin p ⊕ Fin c), specializeGraphParameter y
        (q.relabel (Sum.map id (Fin.castAdd d))) = specializeGraphParameter z q) ∧
      (∀ i, chartExpression x (specializeGraphParameter y (A i)) = P i) ∧
      (∀ i, chartExpression x (specializeGraphParameter y (B i)) = Q i) ∧
      (∀ i, chartExpression x (specializeGraphParameter y (C i)) = H i) ∧
      (∀ i, chartExpression x (specializeGraphParameter y (E i)) = T i) ∧
      chartExpression x (specializeGraphParameter y F) = D := by
  classical
  have onto : Function.Surjective (aeval (R := ℂ) x) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact full
  let J := Fin r ⊕ Fin r ⊕ Fin r ⊕ Fin r ⊕ Unit
  let values : J → R := Sum.elim P (Sum.elim Q (Sum.elim H (Sum.elim T (fun _ => D))))
  have express (j : J) : ∃ q : Formula ℂ (Fin p), chartExpression x q = values j := by
    obtain ⟨a,ha⟩ := onto (values j)
    obtain ⟨q,rfl⟩ := formula_surj a
    exact ⟨q,(expression_aeval x q).symm.trans ha⟩
  choose L hL using express
  obtain ⟨d,u,U,hU⟩ := encodeComplexFamily K (fun _ : J => p) L
  let y := Fin.append z u
  let G := fun j => (U j).relabel (Sum.map id (Fin.natAdd c))
  have right : y ∘ Fin.natAdd c = u := by funext j; simp [y]
  have left : y ∘ Fin.castAdd d = z := by funext j; simp [y]
  have spec (j : J) : chartExpression x (specializeGraphParameter y (G j)) = values j := by
    unfold G
    rw [specializeGraphParameter_relabel,right,hU,hL]
  refine ⟨d,u,(fun i => G (.inl i)),(fun i => G (.inr (.inl i))),
    (fun i => G (.inr (.inr (.inl i)))),(fun i => G (.inr (.inr (.inr (.inl i))))),
    G (.inr (.inr (.inr (.inr ())))),?_⟩
  change (∀ q : Formula K (Fin p ⊕ Fin c), specializeGraphParameter y
        (q.relabel (Sum.map id (Fin.castAdd d))) = specializeGraphParameter z q) ∧ _
  refine ⟨fun q => ?_,fun i => spec (.inl i),fun i => spec (.inr (.inl i)),
    fun i => spec (.inr (.inr (.inl i))),fun i => spec (.inr (.inr (.inr (.inl i)))),
    spec (.inr (.inr (.inr (.inr ()))))⟩
  rw [specializeGraphParameter_relabel,left]
#print axioms section_anchor_encode22
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
