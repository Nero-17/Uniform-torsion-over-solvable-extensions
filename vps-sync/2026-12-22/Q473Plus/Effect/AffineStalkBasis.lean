import Q473Plus.Effect.StalkSpan

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} (M : X.Modules) {n : ℕ} {U : X.Opens}

private theorem common_germs (y : X) (hy : y ∈ U)
    (a : Fin n → X.presheaf.stalk y) :
    ∃ (V : X.Opens) (hv : y ∈ V) (_ : V ≤ U) (b : Fin n → Γ(X,V)),
      ∀ i, X.presheaf.germ V y hv (b i) = a i := by
  choose W mem b eq using fun i => X.presheaf.exists_germ_eq (x := y) (a i)
  let V : X.Opens := ⟨⋂ i, (W i : Set X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩
  have hv : y ∈ V ⊓ U := ⟨Set.mem_iInter.mpr mem,hy⟩
  have le (i) : V ⊓ U ≤ W i := fun _ h => Set.mem_iInter.mp h.1 i
  refine ⟨_,hv,inf_le_right,fun i => X.presheaf.map (homOfLE (le i)).op (b i),fun i => ?_⟩
  exact (X.presheaf.germ_res_apply (homOfLE (le i)) y hv (b i)).trans (eq i)

set_option maxHeartbeats 1800000 in
theorem affine_stalk_basis (s : Fin n → Γ(M,U))
    (basis : ∀ (V : X.Opens) (i : V ≤ U), IsAffineOpen V →
      ∃ b : Module.Basis (Fin n) Γ(X,V) Γ(M,V), ∀ j, b j = M.presheaf.map (homOfLE i).op (s j))
    (y : X) (hy : y ∈ U) :
    ∃ b : Module.Basis (Fin n) (X.presheaf.stalk y) (stalkSpace M y),
      ∀ i, b i = M.presheaf.germ U y hy (s i) := by
  let t : Fin n → stalkSpace M y := fun i => M.presheaf.germ U y hy (s i)
  have germ (V : X.Opens) (h : y ∈ V) (le : V ≤ U) (a : Fin n → Γ(X,V)) :
      M.presheaf.germ V y h (∑ i, a i • M.presheaf.map (homOfLE le).op (s i)) =
        ∑ i, X.presheaf.germ V y h (a i) • t i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ((underlyingModule M).germ_smul y V h (a i) _).trans
      (congrArg (fun z : stalkSpace M y => X.presheaf.germ V y h (a i) • z)
        (M.presheaf.germ_res_apply (homOfLE le) y h (s i)))
  have span : ⊤ ≤ Submodule.span (X.presheaf.stalk y) (Set.range t) := by
    intro z _
    obtain ⟨W,hw,u,rfl⟩ := M.presheaf.exists_germ_eq (x := y) z
    obtain ⟨V,aff,hv,le⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ W ⊓ U from ⟨hw,hy⟩)
    obtain ⟨b,hb⟩ := basis V (le.trans inf_le_right) aff
    let j : V ⟶ W := homOfLE (le.trans inf_le_left)
    let v := M.presheaf.map j.op u
    have e := germ V hv (le.trans inf_le_right) (fun i => b.repr v i)
    simp_rw [← hb] at e
    rw [b.sum_repr] at e
    rw [← M.presheaf.germ_res_apply j y hv u]
    change M.presheaf.germ V y hv v ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩)
  have lin : LinearIndependent (X.presheaf.stalk y) t := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    obtain ⟨V,hv,le,b,hb⟩ := common_germs y hy a
    have e := germ V hv le b
    simp_rw [hb] at e
    obtain ⟨W,hw,f,g,eq⟩ := M.presheaf.germ_eq y hv hv _ 0 (e.trans (ha.trans (map_zero _).symm))
    obtain ⟨D,aff,hd,ld⟩ := exists_isAffineOpen_mem_and_subset hw
    let r : D ⟶ W := homOfLE ld
    let i : D ⟶ V := r ≫ f
    obtain ⟨B,hB⟩ := basis D (i.le.trans le) aff
    have z : ∑ j, X.presheaf.map i.op (b j) • B j = 0 := by
      have h := congrArg (M.presheaf.map r.op) eq
      erw [map_zero, map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
      change M.presheaf.map i.op _ = _ at h
      rw [map_sum] at h
      simp_rw [Scheme.Modules.map_smul] at h
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
      erw [hB, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    intro j
    have hz := Fintype.linearIndependent_iff.mp B.linearIndependent _ z j
    erw [← hb j, ← X.presheaf.germ_res_apply i y hd, hz, map_zero]
  exact ⟨Module.Basis.mk lin span, fun i => Module.Basis.mk_apply _ _ _⟩

end Q473Plus.Effect.Payload

