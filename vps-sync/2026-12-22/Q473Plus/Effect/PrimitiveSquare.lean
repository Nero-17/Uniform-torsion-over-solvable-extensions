import Q473Plus.Effect.PrimitiveSelector
import Q473Plus.Effect.SpreadSquare
import Q473Plus.Effect.EtaleRoot
namespace Q473Plus.Effect.RelativeConstants
open IntermediateField AlgebraicGeometry
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
  [Algebra.EssFiniteType K L]
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
theorem primitive_square (f : R →+* S)
    (comm : (algebraMap S L).comp f = (algebraMap K L).comp (algebraMap R K)) :
    ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧ IsSeparable K z ∧
    ∃ (r : R) (s : S), r ≠ 0 ∧ s ≠ 0 ∧ f r ∣ s ∧
    ∃ (u : Localization.Away r →+* K) (j : Localization.Away s →+* L)
      (i : Localization.Away r →+* Localization.Away s)
      (q : Polynomial (Localization.Away r)) (w : Localization.Away s),
      Function.Injective u ∧ Function.Injective j ∧
      u.comp (algebraMap R _) = algebraMap R K ∧ j.comp (algebraMap S _) = algebraMap S L ∧
      i.comp (algebraMap R _) = (algebraMap S _).comp f ∧ j.comp i = (algebraMap K L).comp u ∧
      q.map u = minpoly K z ∧ q.Monic ∧ q.natDegree = Module.finrank K (algebraicClosure K L) ∧
      Algebra.Etale (Localization.Away r) (AdjoinRoot q) ∧ j w = z.val ∧
      (∃ h : q.eval₂ i w = 0, j (AdjoinRoot.lift i w h (AdjoinRoot.root q)) = z.val) ∧
      ∀ (A : Type) [CommRing A] [Algebra (algebraicClosure K L) A]
        (a : A →ₐ[algebraicClosure K L] L), Function.Injective a →
        GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap (algebraicClosure K L) A))) := by
  obtain ⟨_,z,hz,sep,geo⟩ := primitive_geometry K L
  have root : (minpoly K z).eval₂ (algebraMap K L) z.val = 0 := by
    rw [← Polynomial.aeval_def]
    change Polynomial.aeval ((algebraicClosure K L).val z) _ = _
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨r,s,hr,hs,dvd,u,j,i,q,w,hu,hj,ur,js,ir,sq,hq,m,n,se,wz,lift⟩ :=
    spread_square f (algebraMap K L) comm (minpoly K z) (minpoly.monic sep.isIntegral) z.val root
  exact ⟨z,hz,sep,r,s,hr,hs,dvd,u,j,i,q,w,hu,hj,ur,js,ir,sq,hq,m,
    n.trans (primitive_degree hz sep),adjoinRoot_etale q m (se sep),wz,lift,geo⟩
#print axioms primitive_square
end Q473Plus.Effect.RelativeConstants
