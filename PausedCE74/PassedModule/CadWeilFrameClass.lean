import CadWeilRootOrbit

namespace Q473Plus.Cad

theorem weil_frame_class_iff2970
    {L V W W' : Type} [Field L] [AddCommGroup V] [AddCommGroup W] [AddCommGroup W']
    [Module (ZMod 3) V] [Module (ZMod 3) W] [Module (ZMod 3) W']
    (x : V ≃ₗ[ZMod 3] W) (y : V ≃ₗ[ZMod 3] W')
    (p : W → W → rootsOfUnity 3 L) (q : W' → W' → rootsOfUnity 3 L) :
    Quotient.mk (weilRootOrbit2970 L V) (fun a b => p (x a) (x b)) =
      Quotient.mk (weilRootOrbit2970 L V) (fun a b => q (y a) (y b)) ↔
      ∃ e : W ≃ₗ[ZMod 3] W', ∀ a b, p a b = q (e a) (e b) := by
  constructor
  · intro h
    have rel : ∃ g : V ≃ₗ[ZMod 3] V, ∀ a b,
        p (x a) (x b) = q (y (g a)) (y (g b)) := Quotient.exact h
    obtain ⟨g, hg⟩ := rel
    refine ⟨(x.symm.trans g).trans y, fun a b => ?_⟩
    change p a b = q (y (g (x.symm a))) (y (g (x.symm b)))
    simpa only [LinearEquiv.apply_symm_apply] using hg (x.symm a) (x.symm b)
  · rintro ⟨e, he⟩
    apply Quotient.sound
    refine ⟨(x.trans e).trans y.symm, fun a b => ?_⟩
    change p (x a) (x b) = q (y (y.symm (e (x a)))) (y (y.symm (e (x b))))
    simpa only [LinearEquiv.apply_symm_apply] using he (x a) (x b)

end Q473Plus.Cad
