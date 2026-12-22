import Q473Plus.Effect.CutProductQuery
import Q473Plus.Effect.AffineEdge
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial
variable {K L Ω R D : Type} [Field K] [Field L] [Field Ω] [Algebra K Ω]
  [CommRing R] [Algebra K R] [CommRing D] [Algebra L D] {m n : ℕ}

theorem affine_cut_spec {T : Scheme.{0}} (j : Spec (CommRingCat.of D) ⟶ T)
    [IsOpenImmersion j] (σ : D →+* R) (r : Fin m → R)
    (a s : Formula K (Fin m)) (X : Fin n → Formula K (Fin m)) (out : Cut)
    (α : L) (u : D) (x : Fin n → D)
    (ha : chartExpression r a = σ (algebraMap L D α))
    (hs : chartExpression r s = σ u)
    (hx : ∀ i, chartExpression r (X i) = σ (x i))
    (y : Fin m → Ω) (w : ↥(Spec (CommRingCat.of R))) (hw : affineRef (K := K) r y w) :
    Atlas.Query.holds id (cutProductQuery a s X out) y ↔
      (Spec.map (CommRingCat.ofHom σ) ≫ j) w ∉
        patchOpen j (u * evaluateRing α (List.ofFn x) out.2) := by
  obtain ⟨v,hv,rfl⟩ := hw
  have law (p : Formula K (Fin m)) : aeval y (p.poly id) = v (chartExpression r p) := by
    rw [expression_aeval,expression_map,show (fun i => v (r i)) = y from funext hv]
  exact cutProductQuery_spec j a s X out α u x y (v.toRingHom.comp σ)
    (by rw [law,ha]; rfl) (by rw [law,hs]; rfl) (fun i => by rw [law,hx]; rfl)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
