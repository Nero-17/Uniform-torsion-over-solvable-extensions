import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Stalk

open AlgebraicGeometry TopologicalSpace
namespace Q473Plus.Effect

theorem integral_of_connected_stalk_domains (X : Scheme.{0})
    [ConnectedSpace X] [NoetherianSpace X] [IsReduced X]
    (domains : ∀ x : X, IsDomain (X.presheaf.stalk x)) : IsIntegral X := by
  have hirr (x : X) : IsIrreducible {y : X | y ⤳ x} := by
    let _ := domains x
    rw [← Scheme.range_fromSpecStalk (X := X) (x := x)]
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk x).continuous.continuousOn
  have heq (x : X) (C : Set X) (hc : C ∈ irreducibleComponents X) (hx : x ∈ C) :
      C = closure {y : X | y ⤳ x} := by
    obtain ⟨p,hp⟩ := QuasiSober.sober hc.1 (isClosed_of_mem_irreducibleComponents C hc)
    have hsub : C ⊆ closure {y : X | y ⤳ x} :=
      (hp.mem_closed_set_iff isClosed_closure).mp (subset_closure (hp.specializes hx))
    exact Set.Subset.antisymm hsub (hc.2 (hirr x).closure hsub)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hc := irreducibleComponent_mem_irreducibleComponents x
  have ho : IsOpen (irreducibleComponent x) := by
    rw [← isClosed_compl_iff]
    have h : (irreducibleComponent x)ᶜ =
        ⋃ C ∈ (irreducibleComponents X \ {irreducibleComponent x}), C := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
          fun e => hy (e ▸ mem_irreducibleComponent : y ∈ irreducibleComponent x)⟩,
          mem_irreducibleComponent⟩
      · rintro ⟨C, ⟨hC,hne⟩, hy⟩ hxy
        exact hne ((heq y C hC hy).trans (heq y _ hc hxy).symm)
    rw [h]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  have hcl : IsClopen (irreducibleComponent x) := ⟨isClosed_irreducibleComponent, ho⟩
  have h := isIrreducible_irreducibleComponent (x := x)
  rw [hcl.eq_univ ⟨x,mem_irreducibleComponent⟩] at h
  haveI := (irreducibleSpace_def X).mpr h
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end Q473Plus.Effect

