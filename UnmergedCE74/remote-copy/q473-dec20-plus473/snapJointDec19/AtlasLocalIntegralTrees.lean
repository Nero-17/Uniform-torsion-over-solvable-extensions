import AtlasLocalOpenTrees
import AtlasLocalIntegralStep
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
theorem atlasLocalStepTrees {k : Type} [Field k] (a : Ranked k) [NoetherianSpace a.family.X]
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π] [IsAffine a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D)
    (ha : AtlasLocal a)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (piece : ∀ b : Ranked k, b.r = a.r → b.d = a.d →
      IsAffine b.family.B → LocallyOfFiniteType b.family.t → LocallyOfFiniteType b.family.π →
      topologicalKrullDim b.family.B ≤ D → IsAffine b.family.X → (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) →
      AtlasLocal b → ∃ n, Tree b n) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasNoetherian a ha.good U Z V W total base
  intro Y j im active fib c hc hr hd gc I fi O aff cov
  have all : ∀ z, topologicalKrullDim ↥(c.family.π ⁻¹' {z}) < c.r := by
    rw [hc,hr]
    exact fib
  have cover : ∃ P : I → c.family.X.Opens, (∀ i, IsAffineOpen (P i)) ∧ iSup P = ⊤ := by
    rw [hc]
    exact ⟨O,aff,cov⟩
  obtain ⟨P,fp,cp⟩ := cover
  have tb : LocallyOfFiniteType c.family.t := by
    rw [hc]; exact inferInstanceAs (LocallyOfFiniteType a.family.t)
  have pb : LocallyOfFiniteType c.family.π := by
    rw [hc]; exact inferInstanceAs (LocallyOfFiniteType (j ≫ a.family.π))
  have ab : IsAffine c.family.B := by
    rw [hc]; exact inferInstanceAs (IsAffine a.family.B)
  have db : topologicalKrullDim c.family.B ≤ D := by
    rw [hc]; exact dim
  have localC : AtlasLocal c := by
    have eq : j ⁻¹' a.family.total = Set.univ := Set.eq_univ_of_forall fun y =>
      (active (Set.mem_range_self y)).1
    refine ha.immersion j ?_ hd
    rw [eq]
    exact hc
  obtain ⟨m,tree,_⟩ := atlasLocalOpenTrees c db localC all P fp cp
    (fun b r d => piece b (r.trans hr) (d.trans hd))
  exact ⟨m,tree⟩
theorem atlasLocalIntegralTrees {k : Type} [Field k] (a : Ranked k) [NoetherianSpace a.family.X]
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π] [IsAffine a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D)
    (ha : AtlasLocal a)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (hd : D < a.d)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (step : ∀ b : Ranked k, b.r = a.r → b.d = a.d →
      IsIntegral b.family.B → IsIntegral b.family.X → IsAffine b.family.X →
      IsDominant b.family.π → LocallyOfFiniteType b.family.t → LocallyOfFiniteType b.family.π →
      topologicalKrullDim b.family.B ≤ D → (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) →
      IsAffine b.family.B → AtlasLocal b → ∃ n, Tree b n) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasLocalStepTrees a dim ha U Z V W total base
  intro b br bd ab tb pb db ax fb gb
  have nb : IsLocallyNoetherian b.family.B := LocallyOfFiniteType.isLocallyNoetherian b.family.t
  have nx : IsLocallyNoetherian b.family.X := LocallyOfFiniteType.isLocallyNoetherian b.family.π
  have ihb : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [br,bd] at h
    exact ih ⟨c.val,h⟩ hc
  have ns : NoetherianSpace b.family.B := by
    have noeth : AlgebraicGeometry.IsNoetherian b.family.B := by
      constructor
    infer_instance
  obtain ⟨m,t,_⟩ := atlasLocalIntegralStep b fb (hd.trans_eq bd.symm) db gb ihb
    (fun c hr hc ib ix af dom tc pc dc fc ac =>
      step c (hr.trans br) (hc.trans bd) ib ix af dom tc pc dc fc (ac ab))
  exact ⟨m,t⟩
#print axioms atlasLocalIntegralTrees
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
