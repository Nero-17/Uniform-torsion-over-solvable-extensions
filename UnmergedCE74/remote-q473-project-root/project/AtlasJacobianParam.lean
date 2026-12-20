import AtlasIdentityParam
import Q473Plus.Effect.SmoothChartGate
import Q473Plus.Effect.OverlapAtlasQuery

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload MvPolynomial
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Infinite L] {b c : ℕ}

def jacSum {m : ℕ} (f : Fin m → Formula K (Fin b ⊕ Fin c)) :
    Formula K (Fin b ⊕ Fin c) :=
  (List.ofFn f).foldr Formula.add (.coeff 0)

theorem jacSum_poly {m : ℕ} (f : Fin m → Formula K (Fin b ⊕ Fin c)) (y : Fin c → L) :
    (specializeGraphParameter y (jacSum f)).poly id =
      ∑ i, (specializeGraphParameter y (f i)).poly id := by
  have aux (l : List (Formula K (Fin b ⊕ Fin c))) :
      (specializeGraphParameter y (l.foldr Formula.add (.coeff 0))).poly id =
        (l.map (fun p => (specializeGraphParameter y p).poly id)).sum := by
    induction l <;> simp_all [specializeGraphParameter, Formula.poly]
  rw [jacSum, aux, List.map_ofFn, List.sum_ofFn]
  rfl

def jacLift (G : Fin b → Formula K (Fin b ⊕ Fin c)) (p : Formula K (Fin b ⊕ Fin c)) :=
  p.substitute (Sum.elim G (fun i => .var (.inr i)))

theorem jacLift_spec (G : Fin b → Formula K (Fin b ⊕ Fin c)) (p : Formula K (Fin b ⊕ Fin c))
    (y : Fin c → L) :
    specializeGraphParameter y (jacLift G p) =
      (specializeGraphParameter y p).substitute (fun i => specializeGraphParameter y (G i)) := by
  unfold jacLift
  induction p with
  | var i => cases i <;> rfl
  | coeff _ => rfl
  | _ => simp_all only [Formula.substitute, specializeGraphParameter]

variable (E : List (Formula K (Fin b ⊕ Fin c))) (G : Fin b → Formula K (Fin b ⊕ Fin c))
    (B : Fin E.length → Fin E.length → Fin E.length → Formula K (Fin b ⊕ Fin c))
    (C : Fin b → Fin E.length → Formula K (Fin b ⊕ Fin c))

def jacobianParam : Query K (Fin c) :=
  .both (overlapConj 1 fun j : Fin E.length =>
    .all b (.atom (.zero (.sub (jacLift G (E.get j))
      (jacSum fun u => jacSum fun v => .mul (B j u v) (.mul (E.get u) (E.get v)))))))
    (overlapConj 1 fun i : Fin b =>
      .all b (.atom (.zero (.sub (.sub (G i) (.var (.inl i)))
        (jacSum fun u => .mul (C i u) (E.get u))))))

set_option maxHeartbeats 2000000 in
theorem jacobianParam_spec (y : Fin c → L) :
    holds id (jacobianParam E G B C) (algebraMap L Ω ∘ y) ↔
      (∀ j, ((specializeGraphParameter y (E.get j)).substitute
        (fun i => specializeGraphParameter y (G i))).poly id =
          ∑ u, ∑ v, (specializeGraphParameter y (B j u v)).poly id *
            ((specializeGraphParameter y (E.get u)).poly id *
             (specializeGraphParameter y (E.get v)).poly id)) ∧
      ∀ i, (Formula.sub (specializeGraphParameter y (G i)) (.var i)).poly id =
        ∑ u, (specializeGraphParameter y (C i u)).poly id *
          (specializeGraphParameter y (E.get u)).poly id := by
  have conj {n : ℕ} (q : Fin n → Query K (Fin c)) :
      holds id (overlapConj 1 q) (algebraMap L Ω ∘ y) ↔
        ∀ i, holds id (q i) (algebraMap L Ω ∘ y) := by
    have aux (l : List (Query K (Fin c))) :
        holds id (l.foldr Query.both (.atom (.zero (.sub (.coeff 1) (.coeff 1)))))
          (algebraMap L Ω ∘ y) ↔ ∀ p ∈ l, holds id p (algebraMap L Ω ∘ y) := by
      induction l with
      | nil => simp [holds, Test.holds, Formula.poly]
      | cons p l ih => simp only [List.foldr_cons, holds, ih, List.forall_mem_cons]
    simp [overlapConj, aux, List.mem_ofFn]
  rw [jacobianParam, holds, conj, conj]
  simp only [identityParam_spec, specializeGraphParameter, Formula.poly, jacSum_poly,
    jacLift_spec, sub_eq_zero]

set_option maxHeartbeats 2000000 in
theorem jacobianParam_smooth (y : Fin c → L)
    (h : holds id (jacobianParam E G B C) (algebraMap L Ω ∘ y)) :
    Algebra.Smooth L (MvPolynomial (Fin b) L ⧸ equationIdeal (E.map (specializeGraphParameter y))) := by
  obtain ⟨hq, hx⟩ := (jacobianParam_spec E G B C y).mp h
  have mem (i : Fin E.length) : (specializeGraphParameter y (E.get i)).poly id ∈
      equationIdeal (E.map (specializeGraphParameter y)) :=
    Ideal.subset_span ⟨_, List.mem_map.mpr ⟨E.get i, List.get_mem E i, rfl⟩, rfl⟩
  refine (smooth_generators _).mpr ⟨fun i => specializeGraphParameter y (G i), ?_, ?_⟩
  · intro q hq'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    rw [hq j, equationIdeal_squareEquations, pow_two]
    apply Ideal.sum_mem
    intro u _
    apply Ideal.sum_mem
    intro v _
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (mem u) (mem v))
  · intro i
    rw [hx i]
    apply Ideal.sum_mem
    intro u _
    exact Ideal.mul_mem_left _ _ (mem u)

#print axioms jacobianParam_spec
#print axioms jacobianParam_smooth
end Q473Plus.Effect.Atlas.Query
