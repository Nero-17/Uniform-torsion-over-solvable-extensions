import AtlasSectionFrameRealize19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

theorem tangentFormula19_derivation21 (y : Fin c → L) (x : Fin b → R)
    (V : Fin b → Formula K (Fin b ⊕ Fin c)) (δ : Derivation L R R)
    (val : ∀ j, chartExpression x (specializeGraphParameter y (V j)) = δ (x j))
    (p : Formula K (Fin b ⊕ Fin c)) :
    chartExpression x (specializeGraphParameter y (tangentFormula19 V p)) =
      δ (chartExpression x (specializeGraphParameter y p)) := by
  induction p with
  | coeff a => simp [tangentFormula19,specializeGraphParameter,chartExpression]
  | var i =>
    cases i with
    | inl i => exact val i
    | inr i => simp [tangentFormula19,specializeGraphParameter,chartExpression]
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    simp only [tangentFormula19,specializeGraphParameter,chartExpression,map_add,map_sub,
      Derivation.leibniz,hp,hq,smul_eq_mul] <;> rw [mul_comm (δ _)]

theorem frameTest19_of_matrix21 [IsDomain R] (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (V : Fin m → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : Fin b → Fin E.length → Formula K (Fin b ⊕ Fin c))
    (W : Fin b → Fin m → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (δ : Fin m → Derivation L R R)
    (dual : ∀ i j, δ i (x (f j)) = if j=i then 1 else 0)
    (val : ∀ i j, chartExpression x (specializeGraphParameter y (V i j)) = δ i (x j))
    (rows : let ev := fun q => chartExpression x (specializeGraphParameter (K:=K) y q)
            ∀ i j, (∑ t, ev (B i t) * ev (partial19 j (E.get t))) +
              (∑ k, ev (W i k) * (if j=f k then 1 else 0)) = if j=i then 1 else 0) :
    Query.holds id (frameTest19 E f V B W) (algebraMap L Ω ∘ y) := by
  rw [frameTest19,Query.holds,differentialTest19,Query.holds,
    dualTest19_iff y E f V x full rel,overlapConj_base,spanTest19,overlapConj_base]
  refine ⟨⟨fun i j => (val i (f j)).trans (dual i j),?_⟩,?_⟩
  · intro i
    rw [tangentTest19,sectionTests19_iff y _ _ _ x full rel]
    refine ⟨?_,fun j => Fin.elim0 j⟩
    intro t
    have mem : (specializeGraphParameter y (E.get t)).poly id ∈
        RingHom.ker (aeval (R := L) x).toRingHom := by
      rw [rel]
      exact Ideal.subset_span ⟨specializeGraphParameter y (E.get t),
        List.mem_map.mpr ⟨_,E.get_mem t,rfl⟩,rfl⟩
    have hz : chartExpression x (specializeGraphParameter y (E.get t)) = 0 :=
      (expression_aeval x _).symm.trans (RingHom.mem_ker.mp mem)
    rw [tangentFormula19_derivation21 y x (V i) (δ i) (val i),hz,map_zero]
  · intro i
    rw [sectionTests19_iff y _ _ _ x full rel]
    refine ⟨?_,fun j => Fin.elim0 j⟩
    intro j
    simpa only [specializeGraphParameter,chartExpression,rowSum19_eval,kronecker19_eval,
      sub_eq_zero] using rows i j

#print axioms frameTest19_of_matrix21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
