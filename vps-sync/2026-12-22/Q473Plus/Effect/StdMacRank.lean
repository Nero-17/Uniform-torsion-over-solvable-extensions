import Q473Plus.Effect.StdMacRow
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module
variable {Ω : Type} [Field Ω]

theorem macRank (r d : ℕ) (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω) :
    finrank Ω (Submodule.span Ω (Set.range (macRows r d v))) =
    finrank Ω (Submodule.span Ω (Set.range (macProducts r d v))) := by
  let W := Submodule.span Ω (Set.range (macProducts r d v))
  let f := macCoeff (Ω := Ω) r (d+1)
  have hom : W ≤ homogeneousSubmodule (Fin 1 × Fin r) Ω (d+1) := by
    have mon (a : Fin (chartCount r d)) :
        monomial (macExp r d a) (1:Ω) ∈ homogeneousSubmodule (Fin 1 × Fin r) Ω d :=
      isHomogeneous_monomial _ (chartExpMap r d (chartExpEnum r d a)).property
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let a := (finProdFinEquiv.symm i : Fin (chartCount r d) × Fin r)
    have h : macRelation r d v a.1 ∈ homogeneousSubmodule (Fin 1 × Fin r) Ω d :=
      Submodule.sub_mem _ (mon _) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mon j))
    change X (0,a.2) * macRelation r d v a.1 ∈ _
    rw [mul_comm]
    exact IsHomogeneous.mul h (isHomogeneous_X _ _)
  let g : W →ₗ[Ω] W.map f := (f.comp W.subtype).codRestrict (W.map f)
    (fun p => ⟨p.val,p.property,rfl⟩)
  have inj : Function.Injective g := by
    intro p q e
    apply Subtype.ext
    ext s
    by_cases h : s.degree = d+1
    · obtain ⟨i,hi⟩ := ((chartExpEnum r (d+1)).trans (chartExpMap r (d+1))).surjective ⟨s,h⟩
      have he : macExp r (d+1) i = s := congrArg Subtype.val hi
      rw [← he]
      exact congrFun (congrArg Subtype.val e) (0,i)
    · rw [IsHomogeneous.coeff_eq_zero (hom p.property) h,IsHomogeneous.coeff_eq_zero (hom q.property) h]
  have sur : Function.Surjective g := by
    rintro ⟨z,p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩
  rw [macRow_coeff,Set.range_comp,← Submodule.map_span]
  exact (LinearEquiv.ofBijective g ⟨inj,sur⟩).finrank_eq.symm
end Q473Plus.Effect.RankTables.StandardChart

