import AtlasSection21Matrix
import AtlasSection21Rows
import AtlasCoeffEncode
import AtlasParamPull
import AtlasSectionExpress19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200

theorem section_matrix_encode21 (K : Type) [Field K] [Algebra K ℂ] {b c m : ℕ}
    {I : Type} [Finite I] (R : I → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (x : ∀ i, Fin b → R i) (full : ∀ i, Algebra.adjoin ℂ (Set.range (x i)) = ⊤)
    (z : Fin c → ℂ) (n : I → ℕ)
    (v : ∀ i, Fin m → Fin b → R i) (a : ∀ i, Fin b → Fin (n i) → R i)
    (w : ∀ i, Fin b → Fin m → R i) :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (V : I → Fin m → Fin b → Formula K (Fin b ⊕ Fin (c+d)))
      (B : ∀ i, Fin b → Fin (n i) → Formula K (Fin b ⊕ Fin (c+d)))
      (W : I → Fin b → Fin m → Formula K (Fin b ⊕ Fin (c+d))),
      let y := Fin.append z u
      (∀ p : Formula K (Fin b ⊕ Fin c), specializeGraphParameter y
        (p.relabel (Sum.map id (Fin.castAdd d))) = specializeGraphParameter z p) ∧
      (∀ i j k, chartExpression (x i) (specializeGraphParameter y (V i j k)) = v i j k) ∧
      (∀ i j k, chartExpression (x i) (specializeGraphParameter y (B i j k)) = a i j k) ∧
      (∀ i j k, chartExpression (x i) (specializeGraphParameter y (W i j k)) = w i j k) := by
  classical
  have express (i : I) (t : R i) : ∃ p : Formula ℂ (Fin b), chartExpression (x i) p = t := by
    have onto : Function.Surjective (aeval (R := ℂ) (x i)) := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
      exact full i
    obtain ⟨p,hp⟩ := onto t
    obtain ⟨q,rfl⟩ := formula_surj p
    exact ⟨q,(expression_aeval (x i) q).symm.trans hp⟩
  choose F hF using express
  let J := Σ i : I, (Fin m × Fin b) ⊕ (Fin b × Fin (n i)) ⊕ (Fin b × Fin m)
  let P : J → Formula ℂ (Fin b) := fun j =>
    Sum.elim (fun t => F j.1 (v j.1 t.1 t.2))
      (Sum.elim (fun t => F j.1 (a j.1 t.1 t.2)) (fun t => F j.1 (w j.1 t.1 t.2))) j.2
  obtain ⟨d,u,T,hT⟩ := encodeComplexFamily K (fun _ : J => b) P
  let y := Fin.append z u
  let G := fun j => (T j).relabel (Sum.map id (Fin.natAdd c))
  have right : y ∘ Fin.natAdd c = u := by funext j; simp [y]
  have left : y ∘ Fin.castAdd d = z := by funext j; simp [y]
  have spec (j : J) : specializeGraphParameter y (G j) = P j := by
    unfold G
    rw [specializeGraphParameter_relabel,right,hT]
  refine ⟨d,u,(fun i j k => G ⟨i,.inl (j,k)⟩),(fun i j k => G ⟨i,.inr (.inl (j,k))⟩),
    (fun i j k => G ⟨i,.inr (.inr (j,k))⟩),?_⟩
  change (∀ p : Formula K (Fin b ⊕ Fin c), specializeGraphParameter y
        (p.relabel (Sum.map id (Fin.castAdd d))) = specializeGraphParameter z p) ∧ _
  refine ⟨fun p => ?_,fun i j k => ?_,fun i j k => ?_,fun i j k => ?_⟩
  · rw [specializeGraphParameter_relabel,left]
  · rw [spec]
    exact hF i (v i j k)
  · rw [spec]
    exact hF i (a i j k)
  · rw [spec]
    exact hF i (w i j k)
#print axioms section_matrix_encode21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
