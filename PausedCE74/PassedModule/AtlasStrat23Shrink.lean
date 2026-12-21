import Q473Plus.Effect.UniformDropField
import AtlasStrat23GenericZero

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
open scoped TensorProduct

theorem shrinkGenericZero (A K B : Type) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (r : A) (hr : r ≠ 0)
    (dim : Ring.KrullDimLE 0 (B ⊗[A] K)) :
    ∃ s : A, s ≠ 0 ∧ r ∣ s ∧ ∀ (E : Type) [Field E] [Algebra A E],
      algebraMap A E s ≠ 0 → Ring.KrullDimLE 0 (E ⊗[A] B) := by
  obtain ⟨t,ht,bd⟩ := spread_dimension A K B
  refine ⟨r*t,mul_ne_zero hr ht,dvd_mul_right _ _,?_⟩
  intro E _ _ hs
  have h : algebraMap A E t ≠ 0 := fun e => hs (by rw [map_mul,e,mul_zero])
  exact Ring.krullDimLE_iff.mpr ((bd E h).trans (Ring.krullDimLE_iff.mp dim))

theorem shrinkTableFinite {A B k Ω β ι : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Field k] [Field Ω] [Algebra k Ω] [Finite ι] {p r : ℕ}
    (enc : ℕ → k) (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (L G : List (EquationCode (β ⊕ ι))) (s : A)
    (bd : ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E s ≠ 0 →
      Ring.KrullDimLE 0 (E ⊗[A] B))
    (base : (β → Ω) → A →+* Ω)
    (restricted : ∀ (a : β → Ω) (x : ι → Ω),
      MvPolynomial.aeval (Sum.elim a x) (G.map (decodeEquation enc)).prod ≠ 0 → base a s ≠ 0)
    (model : ∀ a : β → Ω, base a s ≠ 0 →
      let _ : Algebra A Ω := (base a).toAlgebra
      ∃ q : (Ω ⊗[A] B) →+* (MvPolynomial (Option ι) Ω ⧸ Ideal.span
        (fibre_equations (L.map (decodeEquation enc)) (G.map (decodeEquation enc)).prod a)),
        Function.Surjective q)
    (a : Fin p → Ω) :
    Finite {v : Fin r → Ω // holds id (tableQuery enc b e L G) (Sum.elim v a)} := by
  refine tableFiniteOnOpen enc b e L G (fun y => base y s ≠ 0) ?_ restricted a
  intro y hy
  let _ : Algebra A Ω := (base y).toAlgebra
  obtain ⟨q,hq⟩ := model y hy
  exact Ring.krullDimLE_iff.mpr ((ringKrullDim_le_of_surjective q hq).trans
    (Ring.krullDimLE_iff.mp (bd Ω hy)))

#print axioms shrinkGenericZero
#print axioms shrinkTableFinite
end Q473Plus.Effect.FiniteProof.Leaf19
