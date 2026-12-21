import CadInvariantCollision

namespace Q473Plus.Cad

set_option maxHeartbeats 1000000 in
theorem invariant_collision_frame_pairing2970
    {K L V W : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    [_root_.Finite (V ≃ₗ[ZMod 3] V)]
    (u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L)
    (inj : Function.Injective u)
    (move : ∀ (x : V ≃ₗ[ZMod 3] W) (g : V ≃ₗ[ZMod 3] V) j,
      u (g.trans x) j = u x (g * j))
    (x x' : V ≃ₗ[ZMod 3] W)
    (I : Ideal (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K))
    (act : (V ≃ₗ[ZMod 3] V) → (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ I) ≃ₐ[K] (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mk I (MvPolynomial.X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (v v' : (V ≃ₗ[ZMod 3] V) → L)
    (hx : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim (u x) v) f = 0)
    (hy : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim (u x') v') f = 0)
    (point : quotientInvariants25 I act →ₐ[K] L)
    (read : ∀ a, point a =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim (u x) v)) hx a)
    (read' : ∀ a, point a =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim (u x') v')) hy a) :
    ∃! g : V ≃ₗ[ZMod 3] V,
      x = g.trans x' ∧
      (∀ j, u x j = u x' (g * j)) ∧ (∀ j, v j = v' (g * j)) ∧
      ∀ (pairing : W → W → rootsOfUnity 3 L) (a b : V),
        pairing (x a) (x b) = pairing (x' (g a)) (x' (g b)) := by
  obtain ⟨g, hu, hv⟩ := invariant_collision_coordinates_L2970 I act pull
    (u x) v (u x') v' hx hy point read read'
  have changeFrame : x = g.trans x' := by
    apply inj
    funext j
    exact (hu j).trans (move x' g j).symm
  refine ⟨g, ⟨changeFrame, hu, hv, ?_⟩, ?_⟩
  · intro pairing a b
    exact congrArg (fun f : V ≃ₗ[ZMod 3] W => pairing (f a) (f b)) changeFrame
  · intro h hh
    apply LinearEquiv.ext
    intro a
    apply x'.injective
    exact DFunLike.congr_fun (hh.1.symm.trans changeFrame) a

end Q473Plus.Cad
