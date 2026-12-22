import Q473Plus.Effect.CutPoint
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem coefficient_coordinates {K J : Type} [Field K]
    (E : Set (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (coefficientFamily E d).B)
    (hb : (coefficientFamily E d).valid b) :
    ∃ a : Fin d → K, Nonempty ((coefficientFamily E d).points b ↪ coefficientFibre E d a) := by
  classical
  let B := MvPolynomial (Fin d) K
  let S := MvPolynomial (Fin d ⊕ J × Fin d) K
  let u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of B) := b
  let ψ : B →+* K := (Spec.preimage u).hom
  let a := fun i => ψ (X i)
  have base (x : K) : ψ (C x) = x := by
    have e := hb.1
    change u ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = 𝟙 _ at e
    rw [← Spec.map_preimage u,← Spec.map_comp,← Spec.map_id] at e
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) x
  have coord (q : (coefficientFamily E d).points b) :
      ∃ z : coefficientFibre E d a, q.val = evalPoint a z.val := by
    let p : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S) := q.val
    let φ : S →+* K := (Spec.preimage p).hom
    let z := fun i : J × Fin d => φ (X (Sum.inr i))
    have comp (x : B) : φ (rename Sum.inl x) = ψ x := by
      have square := q.property.1
      change p ≫ Spec.map (CommRingCat.ofHom
        (rename (R := K) (Sum.inl : Fin d → Fin d ⊕ J × Fin d)).toRingHom) = u at square
      rw [← Spec.map_preimage p, ← Spec.map_preimage u, ← Spec.map_comp] at square
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective square)) x
    have ev : φ = (aeval (R := K) (Sum.elim a z)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        have e := comp (C x)
        rw [rename_C,base] at e
        simpa using e
      · rintro (i|i)
        · simpa [a] using comp (X i)
        · simp [z] <;> rfl
    have eq : p = evalPoint a z := by
      rw [← Spec.map_preimage p]
      exact congrArg Spec.map (CommRingCat.hom_ext ev)
    have mem := q.property.2
    change p (IsLocalRing.closedPoint K) ∈ (coefficientFamily E d).total at mem
    rw [eq] at mem
    exact ⟨⟨z,fun h => mem.1 ((mem_evalPoint_iff a z _).mpr h),
      fun F h i => (mem_evalPoint_iff a z _).mp (mem.2 F h i)⟩,eq⟩
  choose f hf using coord
  refine ⟨a,⟨⟨f,?_⟩⟩⟩
  intro q r e
  apply Subtype.ext
  rw [hf q,hf r,e]

#print axioms coefficient_coordinates
end Q473Plus.Effect.Degree
