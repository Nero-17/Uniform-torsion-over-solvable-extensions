import AtlasStrat23ModelMap
import AtlasStrat23FiniteType
import AtlasStrat23Subtable

namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial Leaf19 Payload Extend19 Atlas Atlas.Query
open scoped TensorProduct

def genericZero {A S : Type} [CommRing A] [IsDomain A] [CommRing S]
    (u : A →+* S) : Prop :=
  letI : Algebra A S := u.toAlgebra
  Ring.KrullDimLE 0 (S ⊗[A] FractionRing A)

theorem genericZero_open {A S : Type} [CommRing A] [IsDomain A] [CommRing S]
    (u : A →+* S) (ft : RingHom.FiniteType u) (dim : genericZero u) :
    ∃ s : A, s ≠ 0 ∧ ∀ (Ω σ : Type) [Field Ω] (v : A →+* Ω)
      (I : Ideal (MvPolynomial σ Ω)), v s ≠ 0 → ontoFibre u v I →
      Ring.KrullDimLE 0 (MvPolynomial σ Ω ⧸ I) := by
  letI : Algebra A S := u.toAlgebra
  haveI : Algebra.FiniteType A S := ft
  obtain ⟨s,hs,_,bd⟩ := shrinkGenericZero A (FractionRing A) S 1 one_ne_zero dim
  refine ⟨s,hs,?_⟩
  intro Ω σ _ v I hv hq
  letI : Algebra A Ω := v.toAlgebra
  obtain ⟨q,hq⟩ := hq
  exact Ring.krullDimLE_iff.mpr ((ringKrullDim_le_of_surjective q hq).trans
    (Ring.krullDimLE_iff.mp (bd Ω hv)))

set_option maxHeartbeats 1800000 in
theorem generic_chart_finite {K B T : Type} [Field K] [Finite B] [Finite T]
    {p r : ℕ} (enc : ℕ → K) (b : B ≃ Fin p) (e : T ≃ Fin r)
    (E G : List (EquationCode (B ⊕ T)))
    (dim : genericZero (chartBaseMap (E.map (decodeEquation enc))
      (G.map (decodeEquation enc)).prod).toRingHom) :
    ∃ s : MvPolynomial B K, s ≠ 0 ∧ ∀ q : EquationCode (B ⊕ T),
      decodeEquation enc q = rename (Sum.inl : B → B ⊕ T) s →
      ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (a : Fin p → Ω),
      Finite {v : Fin r → Ω // holds id (tableQuery enc b e E (q :: G)) (Sum.elim v a)} := by
  obtain ⟨s,hs,bd⟩ := genericZero_open _ (chart_finite_type _ _) dim
  refine ⟨s,hs,?_⟩
  intro q code Ω _ _ a
  apply restrictedTableFinite enc b e E G q s code _ a
  intro y hy
  exact bd Ω (Option T) (aeval y : MvPolynomial B K →ₐ[K] Ω).toRingHom _ hy
    (chart_model_map _ _ y)

#print axioms generic_chart_finite
end Q473Plus.Effect.FiniteProof.Strat22
