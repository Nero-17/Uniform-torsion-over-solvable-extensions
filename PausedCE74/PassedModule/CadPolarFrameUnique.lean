import Q473Plus.GeometricMarkings

open Q473Plus.Effect.KernelPoint Q473.Main Q473.Fields Q473.Variety
  Q473.ModelBridge Q473.DepthBridge Matrix CategoryTheory

namespace Q473Plus.Cad

/-- X parametrizes polarized isomorphisms, and H acts by postcomposition.
    The action on geometric three-torsion detects polarized automorphisms. -/
theorem polar_frame_unique2970 {H X V T U D : Type*}
    [Group H] [MulAction H X] [MulAction H U] [Monoid D] [MulAction D X]
    (mark : V ≃ T) (target : V → U) (onThree : X → T → U)
    (compare : ∀ f g : X, ∃ h : H, h • f = g)
    (compose : ∀ (h : H) (f : X) (t : T), onThree (h • f) t = h • onThree f t)
    (rigid : ∀ h : H, (∀ u : U, h • u = u) → h = 1)
    (onto : Function.Surjective target)
    (f : X) (hf : ∀ v, onThree f (mark v) = target v)
    (gal : ∀ σ : D, ∀ v, onThree (σ • f) (mark v) = target v) :
    (∃! g : X, ∀ v, onThree g (mark v) = target v) ∧
    ∀ σ : D, σ • f = f := by
  have unique (g : X) (hg : ∀ v, onThree g (mark v) = target v) : g = f := by
    obtain ⟨h,rfl⟩ := compare f g
    have eq : h = 1 := by
      apply rigid
      intro u
      obtain ⟨v,rfl⟩ := onto u
      exact (congrArg (fun z => h • z) (hf v)).symm.trans
        ((compose h f (mark v)).symm.trans (hg v))
    rw [eq, one_smul]
  exact ⟨⟨f,hf,unique⟩, fun σ => unique _ (gal σ)⟩

end Q473Plus.Cad
