import AtlasSection25Denom
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query Polynomial
set_option maxHeartbeats 4500000
theorem fractionDenom26 (K : Type) [Field K] [Algebra K ℂ]
    {R F : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Field F]
    [Algebra R F] [IsFractionRing R F] {b c r : ℕ}
    (x : Fin b → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (z : Fin c → ℂ) (y : Fin r → Fin b → F) (h : Fin r → F) :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (A : Fin r → Fin b → Formula K (Fin b ⊕ Fin (c+d)))
      (B U V : Fin r → Formula K (Fin b ⊕ Fin (c+d))),
      let w := Fin.append z u
      let ev := fun q : Formula K (Fin b ⊕ Fin (c+d)) => algebraMap R F (chartExpression x (specializeGraphParameter w q))
      (∀ q : Formula K (Fin b ⊕ Fin c), specializeGraphParameter w
        (q.relabel (Sum.map id (Fin.castAdd d))) = specializeGraphParameter z q) ∧
      (∀ j, ev (B j) ≠ 0) ∧
      (∀ j i, y j i * ev (B j) = ev (A j i)) ∧
      (∀ j, ev (V j) ≠ 0) ∧
      (∀ j, h j * ev (V j) = ev (U j)) ∧
      (∀ j k, B j = V k) := by
  classical
  let values : (Fin r × Fin b) ⊕ Fin r → F :=
    Sum.elim (fun i => y i.1 i.2) h
  obtain ⟨a,ha,v,hv⟩ := Q473Plus.Lie.Greenberg.simultaneous R
    (fun i => C (values i))
  let e := Fintype.equivFin ((Fin r × Fin b) ⊕ Fin r)
  let p := fun i => (v (e.symm i)).coeff 0
  obtain ⟨d,u,A,_,_,_,B,keep,hA,_,_,_,hB⟩ :=
    section_anchor_encode22 K R x full z p p p p a
  have nz : algebraMap R F
      (chartExpression x (specializeGraphParameter (Fin.append z u) B)) ≠ 0 := by
    rw [hB]
    exact fun hz => ha (IsFractionRing.injective R F
      (hz.trans (map_zero (algebraMap R F)).symm))
  have val (i : (Fin r × Fin b) ⊕ Fin r) :
      values i * algebraMap R F
        (chartExpression x (specializeGraphParameter (Fin.append z u) B)) =
      algebraMap R F
        (chartExpression x (specializeGraphParameter (Fin.append z u) (A (e i)))) := by
    rw [hB,hA]
    unfold p
    rw [Equiv.symm_apply_apply, ← coeff_map, hv, ← map_mul, coeff_C_zero, mul_comm]
  exact ⟨d,u,fun j i => A (e (.inl (j,i))),fun _ => B,
    fun j => A (e (.inr j)),fun _ => B,keep,fun _ => nz,
    fun j i => val (.inl (j,i)),fun _ => nz,fun j => val (.inr j),
    fun _ _ => rfl⟩
#print axioms fractionDenom26
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
