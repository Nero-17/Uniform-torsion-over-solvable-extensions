import Mathlib

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.BCGlue
noncomputable section
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] {ι : Type u}
  (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)

def scalars (V : X.Opens) : K →+* Γ(X,V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

abbrev actions (V : X.Opens) : Module K Γ(M,V) :=
  Module.compHom _ (scalars π V)

theorem scalar_res {W V : X.Opens} (h : W ≤ V) (c : K) :
    X.presheaf.map (homOfLE h).op (scalars π V c) = scalars π W c := by
  let t := π.appTop ((Scheme.ΓSpecIso (.of K)).inv c)
  change X.presheaf.map (homOfLE h).op
    (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op t) =
    X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op t
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

/-- No separation or affineness is needed for this part of the comparison. -/
theorem glue (U : ι → X.Opens) (cover : ⊤ ≤ iSup U) :
    letI : ∀ V : X.Opens, Module K Γ(M,V) := actions π M
    ∃ d : (∀ i, Γ(M,U i)) →ₗ[K] (∀ i j, Γ(M,U i ⊓ U j)),
      (∀ s i j, d s i j =
        M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) -
        M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j)) ∧
      ∃ e : Γ(M,⊤) ≃ₗ[K] LinearMap.ker d, ∀ s i,
        (e s).val i = M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s := by
  letI : ∀ V : X.Opens, Module K Γ(M,V) := actions π M
  let res (W V : X.Opens) (h : W ≤ V) : Γ(M,V) →ₗ[K] Γ(M,W) :=
    { toFun := fun s => M.presheaf.map (homOfLE h).op s
      map_add' := fun s t => map_add (M.presheaf.map (homOfLE h).op).hom s t
      map_smul' := by
        intro c s
        change M.presheaf.map (homOfLE h).op (scalars π V c • s) =
          scalars π W c • M.presheaf.map (homOfLE h).op s
        rw [M.map_smul, scalar_res] }
  let f : Γ(M,⊤) →ₗ[K] (∀ i, Γ(M,U i)) :=
    LinearMap.pi fun i => res (U i) ⊤ le_top
  let d : (∀ i, Γ(M,U i)) →ₗ[K] (∀ i j, Γ(M,U i ⊓ U j)) :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      (res (U i ⊓ U j) (U i) inf_le_left).comp (LinearMap.proj i) -
      (res (U i ⊓ U j) (U j) inf_le_right).comp (LinearMap.proj j)
  have mem (s : ∀ i, Γ(M,U i)) :
      s ∈ LinearMap.ker d ↔ TopCat.Presheaf.IsCompatible M.presheaf U s := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h i j
      exact sub_eq_zero.mp (congrFun (congrFun h i) j)
    · intro h
      funext i j
      exact sub_eq_zero.mpr (h i j)
  have ok (s : Γ(M,⊤)) : f s ∈ LinearMap.ker d := by
    apply (mem _).mpr
    intro i j
    change M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
      (M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
      (M.presheaf.map (homOfLE (le_top : U j ≤ ⊤)).op s)
    simp only [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    rfl
  let g := f.codRestrict (LinearMap.ker d) ok
  have bij : Function.Bijective g := by
    constructor
    · intro s t h
      refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ U ⊤
        (fun i => homOfLE le_top) cover s t ?_
      intro i
      exact congrFun (congrArg Subtype.val h) i
    · intro t
      obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩
        U ⊤ (fun i => homOfLE le_top) cover t.val ((mem _).mp t.property)
      exact ⟨s, Subtype.ext (funext fun i => hs i)⟩
  exact ⟨d, fun _ _ _ => rfl, LinearEquiv.ofBijective g bij, fun _ _ => rfl⟩

end
end Q473.CE74.BCGlue
