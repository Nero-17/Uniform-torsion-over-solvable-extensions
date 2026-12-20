import AtlasSectionFrameRealize19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L R : Type} [Field K] [Field L] [CommRing R]
    [Algebra K L] [Algebra L R] {b c : ℕ}

theorem section_relations_aux21 {M : Type} [AddCommGroup M] [Module R M]
    [Module L M] [IsScalarTower L R M]
    (y : Fin c → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (v : Fin b → M)
    (van : ∀ t : Fin E.length, (∑ j, chartExpression x
      (specializeGraphParameter y (partial19 j (E.get t))) • v j) = 0)
    (w : Fin b → R) (hw : (∑ j, w j • D L R (x j)) = 0) :
    (∑ j, w j • v j) = 0 := by
  let u : Rᵐᵒᵖ →+* R := {
    toFun := MulOpposite.unop
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => mul_comm _ _ }
  letI : Module Rᵐᵒᵖ M := Module.compHom M u
  letI : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  let z : Fin b → TrivSqZeroExt R M := fun i => ⟨x i,v i⟩
  let ev := fun p => chartExpression x (specializeGraphParameter (K:=K) y p)
  have eval (p : Formula K (Fin b ⊕ Fin c)) :
      chartExpression z (specializeGraphParameter y p) =
        (⟨ev p,∑ j, ev (partial19 j p) • v j⟩ : TrivSqZeroExt R M) := by
    unfold ev partial19
    induction p with
    | coeff a =>
      simp only [specializeGraphParameter,chartExpression,tangentFormula19,map_zero,
        zero_smul,Finset.sum_const_zero]
      rfl
    | var i =>
      cases i with
      | inl i =>
        have e (j : Fin b) :
            algebraMap L R (algebraMap K L (if i=j then 1 else 0)) =
              if i=j then 1 else 0 := by by_cases h : i=j <;> simp [h]
        simp only [specializeGraphParameter,chartExpression,tangentFormula19,e]
        simp [ite_smul,z]
        rfl
      | inr i =>
        simp only [specializeGraphParameter,chartExpression,tangentFormula19,map_zero,
          zero_smul,Finset.sum_const_zero]
        rfl
    | add p q hp hq | sub p q hp hq =>
      simp only [specializeGraphParameter,chartExpression,tangentFormula19,hp,hq,
        add_smul,sub_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rfl
    | mul p q hp hq =>
      simp only [specializeGraphParameter,chartExpression,tangentFormula19,hp,hq,
        add_smul,Finset.sum_add_distrib]
      apply TrivSqZeroExt.ext
      · rfl
      · change ev p • (∑ j, ev (partial19 j q) • v j) + ev q • (∑ j, ev (partial19 j p) • v j) =
          (∑ j, (ev p * ev (partial19 j q)) • v j) + (∑ j, (ev (partial19 j p) * ev q) • v j)
        simp only [Finset.smul_sum,← mul_smul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm]
  have vanz : ∀ q ∈ E.map (specializeGraphParameter y), chartExpression z q = 0 := by
    intro q hq
    have mem : q.poly id ∈ RingHom.ker (aeval (R := L) x).toRingHom := by
      rw [rel]
      exact Ideal.subset_span ⟨q,hq,rfl⟩
    have hz := (expression_aeval x q).symm.trans (RingHom.mem_ker.mp mem)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨t,rfl⟩ := List.mem_iff_get.mp hp
    rw [eval,van t]
    change ev (E.get t) = 0 at hz
    rw [hz]
    rfl
  obtain ⟨φ,h⟩ := tangent_lift19 x full _ rel z vanz
  have left (r : R) : (φ r).fst = r := by
    have hr : r ∈ Algebra.adjoin L (Set.range x) := by rw [full]; trivial
    induction hr using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; rw [h]; rfl
    | algebraMap a => rw [φ.commutes]; rfl
    | add a b _ _ ha hb => rw [map_add,TrivSqZeroExt.fst_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,TrivSqZeroExt.fst_mul,ha,hb]
  let δ : Derivation L R M := {
    toFun := fun r => (φ r).snd
    map_add' := by intro a b; simp
    map_smul' := by intro a b; simp
    map_one_eq_zero' := by simp
    leibniz' := by
      intro a b
      change (φ (a*b)).snd = a • (φ b).snd + b • (φ a).snd
      rw [map_mul φ,TrivSqZeroExt.snd_mul,left,left,op_smul_eq_smul] }
  have hd (j : Fin b) : δ (x j) = v j := by
    change (φ (x j)).snd = _
    rw [h]
    rfl
  simpa [hd] using congrArg δ.liftKaehlerDifferential hw

theorem section_relations21 (y : Fin c → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (w : Fin b → R) (hw : (∑ j, w j • D L R (x j)) = 0) :
    w ∈ Submodule.span R (Set.range (fun t : Fin E.length => fun j =>
      chartExpression x (specializeGraphParameter y (partial19 j (E.get t))))) := by
  let J := fun t : Fin E.length => fun j =>
    chartExpression x (specializeGraphParameter y (partial19 j (E.get t)))
  let P := Submodule.span R (Set.range J)
  let M := (Fin b → R) ⧸ P


  let v : Fin b → M := fun j => P.mkQ (Pi.basisFun R (Fin b) j)
  have hv (u : Fin b → R) : (∑ j, u j • v j) = P.mkQ u := by
    simpa [v] using congrArg P.mkQ ((Pi.basisFun R (Fin b)).sum_repr u)
  have van (t : Fin E.length) : (∑ j, J t j • v j) = 0 := by
    rw [hv]
    exact (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span ⟨t,rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero P).mp
    ((hv w).symm.trans (section_relations_aux21 y E x full rel v van w hw))
#print axioms section_relations21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
