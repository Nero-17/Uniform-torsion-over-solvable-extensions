import MainUnitTest984
import CommonGenerated
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false

theorem mainJointPoint984 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [DecidableEq K] [Encodable K] {n c : ℕ}
    (z : Fin c → ℂ) (model : Query K (Fin c))
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c))
    (ok : Query.holds id model z) (pt : Query.holds id (sectionPointQuery E w) z) :
    ∃ L : IntermediateField K (AlgebraicClosure K), NumberField L ∧ FiniteDimensional K L ∧
      ∃ (y : Fin c → L) (x : Fin n → L) (r : L),
        Query.holds id model (fun i => (y i : AlgebraicClosure K)) ∧
        Query.holds id (sectionPointQuery E w) (fun i => (y i : AlgebraicClosure K)) ∧
        (∀ p ∈ E.map (specializeGraphParameter y), chartExpression x p = 0) ∧
        chartExpression x (specializeGraphParameter y w) * r = 1 := by
  classical
  let q : Query K (Fin c) := .both model (sectionPointQuery E w)
  have valid : Query.holds id q z := by
    rw [show q = .both model (sectionPointQuery E w) from rfl,Query.holds]
    exact ⟨ok,pt⟩
  obtain ⟨u,hu⟩ := Degree.lefschetz_tuple q z valid
  have joint : Query.holds id model u ∧ Query.holds id (sectionPointQuery E w) u := by
    unfold q at hu
    rw [Query.holds] at hu
    exact hu
  have pt' : Query.holds id (sectionPointQuery E w)
      (algebraMap (AlgebraicClosure K) (AlgebraicClosure K) ∘ u) := by
    have same : algebraMap (AlgebraicClosure K) (AlgebraicClosure K) ∘ u = u := by
      funext k
      simp
    rw [same]
    exact joint.2
  obtain ⟨v,r,hv,hr⟩ := (mainPointInverse984 u E w).mp pt'
  let t := Fin.append u v
  let L := IntermediateField.adjoin K (Set.range t)
  obtain ⟨nf,_,b,hb⟩ := Degree.lefschetz_field (K := K) t
  letI : NumberField L := nf
  letI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let y : Fin c → L := b ∘ Fin.castAdd n
  let x : Fin n → L := b ∘ Fin.natAdd c
  have left : (fun j => (y j : AlgebraicClosure K)) = u := by
    funext j
    exact (hb (Fin.castAdd n j)).trans (by simp [t])
  have right : (fun j => (x j : AlgebraicClosure K)) = v := by
    funext j
    exact (hb (Fin.natAdd c j)).trans (by simp [t])
  have point : Query.holds id (sectionPointQuery E w) (algebraMap L (AlgebraicClosure K) ∘ y) := by
    change Query.holds id (sectionPointQuery E w) (fun j => (y j : AlgebraicClosure K))
    rw [left]
    exact joint.2
  have ev (p : Formula K (Fin n ⊕ Fin c)) :
      L.val (chartExpression x (specializeGraphParameter y p)) =
        chartExpression v (specializeGraphParameter u p) := by
    induction p with
    | var i =>
      cases i with
      | inl j => exact congrFun right j
      | inr j => exact congrFun left j
    | coeff k => exact L.val.commutes k
    | _ => simp_all only [specializeGraphParameter,chartExpression,map_add,map_mul,map_sub]
  have nz : chartExpression x (specializeGraphParameter y w) ≠ 0 := by
    intro hz
    rw [← ev w,hz,map_zero,zero_mul] at hr
    exact zero_ne_one hr
  refine ⟨L,nf,inferInstance,y,x,_,?_,point,?_,mul_inv_cancel₀ nz⟩
  · rw [left]
    exact joint.1
  · intro p hp


    obtain ⟨p,hmem,rfl⟩ := List.mem_map.mp hp
    apply L.val.injective
    change L.val (chartExpression x (specializeGraphParameter y p)) = L.val 0
    rw [ev,map_zero]
    exact hv _ (List.mem_map.mpr ⟨p,hmem,rfl⟩)

#print axioms mainJointPoint984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


