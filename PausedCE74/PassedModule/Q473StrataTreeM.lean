import Q473StrataTreeL
import Q473StrataSameH

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry CategoryTheory Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem effectiveDensePreimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [IrreducibleSpace X] {A : Set X} (d : Dense A) {parent : X → Y}
    (cp : Continuous parent) {V : Set Y} (hv : IsOpen V)
    (hit : (parent ⁻¹' V).Nonempty) : Dense (A ∩ parent ⁻¹' V) := by
  have hw := hv.preimage cp
  have dw := hw.dense hit
  rw [dense_iff_inter_open]
  intro U hu ne
  obtain ⟨x,hx,hv'⟩ := (dense_iff_inter_open.mp dw) U hu ne
  obtain ⟨z,hz,hd⟩ := (dense_iff_inter_open.mp d) (U ∩ parent ⁻¹' V) (hu.inter hw) ⟨x,hx,hv'⟩
  exact ⟨z,hz.1,hd,hz.2⟩

theorem sameEffectiveOpenBranch {K : Type} [Field K] [CharZero K]
    (a : Ranked K) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {Y : Type} [TopologicalSpace Y] {parent : a.family.B → Y}
    (cp : Continuous parent) {V : Set Y} (hv : IsOpen V)
    (hit : (parent ⁻¹' V).Nonempty)
    {A : Set ↥a.family.B} (d : Dense A) (eq : a.family.base = A ∩ parent ⁻¹' V)
    {m : ℕ} (refs : SchemeCitations)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n)
    (gi : GeometricallyIntegral a.family.π)
    (sd : SmoothOfRelativeDimension m a.family.π)
    (fibre : ∀ x, topologicalKrullDim ↥(a.family.π ⁻¹' {x}) < a.r) :
    parent '' a.family.base ⊆ V ∧ Dense a.family.base ∧
    ((∃ n, Tree a n) ∨
      ∃ (U : a.family.B.Opens) (b : Ranked K), Nonempty U ∧ IsAffineOpen U ∧
        b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b ∧
        (∀ n, Tree b n → ∃ q, Tree a (max n q))) := by
  have dense : Dense a.family.base := eq.symm ▸ effectiveDensePreimage d cp hv hit
  refine ⟨?_,dense,?_⟩
  · rw [eq]
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  rcases sameSmoothDenseDimension a ha dense refs ih gi sd fibre with
    done | ⟨U,b,ne,aff,eb,r,bz,localB,_,_,_,_,_,_,_,_,_,_,glue⟩
  · exact Or.inl done
  exact Or.inr ⟨U,b,ne,aff,eb,r,bz,localB,glue⟩

end Q473Plus.Effect.FiniteProof.Strat22
