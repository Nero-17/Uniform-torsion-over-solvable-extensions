import TowerChartMap

namespace Q473Plus.Cad

variable {k P A U : Type} [Field k] [AddCommGroup P] [Module k P]
  [AddCommGroup A] [Module k A] [AddCommGroup U] [Module k U]

theorem sectionImageEmbedding (f : P →ₗ[k] A) (read : U →ₗ[k] A)
    (separate : Function.Injective read)
    (glue : ∀ z, ∃ u, read u = f z) :
    ∃ e : LinearMap.range f →ₗ[k] U, Function.Injective e := by
  have lift : ∀ x : LinearMap.range f, ∃ u, read u = x.val := by
    rintro ⟨x, z, rfl⟩
    exact glue z
  choose e he using lift
  let E : LinearMap.range f →ₗ[k] U :=
    { toFun := e
      map_add' := by
        intro x y
        apply separate
        rw [he, map_add, he, he]
        rfl
      map_smul' := by
        intro c x
        apply separate
        change read (e (c • x)) = read (c • e x)
        rw [he, map_smul, he]
        rfl }
  refine ⟨E, ?_⟩
  intro x y h
  apply Subtype.ext
  exact (he x).symm.trans ((congrArg read h).trans (he y))

namespace LocalCoefficients
variable {K : Type} [Field K] [Algebra k K] (D : LocalCoefficients k K P)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 450000

theorem boundaryEmbedding
    (read : U →ₗ[k] (∀ i : Fin D.r, ∀ j : Fin D.s,
      (↥(Algebra.adjoin k (insert (D.v i j)⁻¹ (Set.range fun l => D.x l / D.x i)))) ⧸
        Ideal.span {D.h i j}))
    (separate : ∀ u v, (∀ i j, read u i j = read v i j) → u = v)
    (glue : ∀ z, ∃ u, ∀ i j, read u i j =
      Ideal.Quotient.mk (Ideal.span {D.h i j}) (D.a i j z)) :
    ∃ e : LinearMap.range D.residues →ₗ[k] U, Function.Injective e := by
  refine sectionImageEmbedding D.residues read ?_ ?_
  · intro u v h
    exact separate u v fun i j => congrFun (congrFun h i) j
  · intro z
    obtain ⟨u, hu⟩ := glue z
    exact ⟨u, funext fun i => funext fun j => hu i j⟩

end LocalCoefficients
end Q473Plus.Cad
