import AtlasSection22Clear
import AtlasSection22Encode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query Polynomial
set_option maxHeartbeats 4500000
theorem fractionDenom25 (K : Type) [Field K] [Algebra K ℂ]
    {R F : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Field F]
    [Algebra R F] [IsFractionRing R F] {b c r : ℕ}
    (x : Fin b → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (z : Fin c → ℂ) (y : Fin r → Fin b → F) :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (A : Fin r → Fin b → Formula K (Fin b ⊕ Fin (c+d)))
      (B : Formula K (Fin b ⊕ Fin (c+d))),
      let w := Fin.append z u
      let ev := fun q => algebraMap R F (chartExpression x (specializeGraphParameter w q))
      (∀ q : Formula K (Fin b ⊕ Fin c), specializeGraphParameter w
        (q.relabel (Sum.map id (Fin.castAdd d))) = specializeGraphParameter z q) ∧
      ev B ≠ 0 ∧ ∀ j i, y j i * ev B = ev (A j i) := by
  classical
  obtain ⟨a,ha,v,hv⟩ := Q473Plus.Lie.Greenberg.simultaneous R
    (fun i : Fin r × Fin b => C (y i.1 i.2))
  let e := Fintype.equivFin (Fin r × Fin b)
  let p := fun i => (v (e.symm i)).coeff 0
  obtain ⟨d,u,A,_,_,_,B,keep,hA,_,_,_,hB⟩ :=
    section_anchor_encode22 K R x full z p p p p a
  refine ⟨d,u,fun j i => A (e (j,i)),B,keep,?_,?_⟩
  · change algebraMap R F (chartExpression x (specializeGraphParameter (Fin.append z u) B)) ≠ 0
    rw [hB]
    exact fun h => ha (IsFractionRing.injective R F (h.trans (map_zero (algebraMap R F)).symm))
  · intro j i
    change y j i * algebraMap R F (chartExpression x (specializeGraphParameter (Fin.append z u) B)) =
      algebraMap R F (chartExpression x (specializeGraphParameter (Fin.append z u) (A (e (j,i)))))
    rw [hB,hA]
    unfold p
    rw [Equiv.symm_apply_apply, ← coeff_map, hv, ← map_mul, coeff_C_zero, mul_comm]
#print axioms fractionDenom25
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
