import CadCollisionWeilFrame

namespace Q473Plus.Cad

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V]

def weilRootOrbit2970 (L : Type) [Field L] (V : Type) [AddCommGroup V] [Module (ZMod 3) V] :
    Setoid (V → V → rootsOfUnity 3 L) where
  r p q := ∃ g : V ≃ₗ[ZMod 3] V, ∀ x y, p x y = q (g x) (g y)
  iseqv := by
    constructor
    · intro p
      exact ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
    · rintro p q ⟨g, h⟩
      refine ⟨g.symm, fun x y => ?_⟩
      simpa using (h (g.symm x) (g.symm y)).symm
    · rintro p q r ⟨g, h⟩ ⟨k, t⟩
      exact ⟨g.trans k, fun x y => (h x y).trans (t (g x) (g y))⟩

theorem finite_weil_root_representatives2970 {L : Type} [Field L] [_root_.Finite V]
    {A : Type*} (p : A → V → V → rootsOfUnity 3 L) :
    _root_.Finite (V → V → rootsOfUnity 3 L) ∧
    ∃ S : Set A, S.Finite ∧
      (∀ a, ∃ b ∈ S, ∃ g : V ≃ₗ[ZMod 3] V, ∀ x y, p a x y = p b (g x) (g y)) ∧
      ∀ a ∈ S, ∀ b ∈ S, (∃ g : V ≃ₗ[ZMod 3] V, ∀ x y, p a x y = p b (g x) (g y)) → a = b := by
  classical
  letI := Fintype.ofFinite V
  refine ⟨inferInstance, ?_⟩
  let key (a : A) := Quotient.mk (weilRootOrbit2970 L V) (p a)
  let pick (i : Set.range key) : A := Classical.choose i.property
  have spec (i : Set.range key) : key (pick i) = i.val := Classical.choose_spec i.property
  refine ⟨Set.range pick, Set.finite_range pick, ?_, ?_⟩
  · intro a
    let i : Set.range key := ⟨key a, a, rfl⟩
    exact ⟨pick i, ⟨i, rfl⟩, Quotient.exact (spec i).symm⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have he : key (pick i) = key (pick j) := Quotient.sound h
    rw [spec, spec] at he
    exact congrArg pick (Subtype.ext he)

set_option maxHeartbeats 1000000 in
theorem collision_weil_root_class2970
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
    ∃ g : V ≃ₗ[ZMod 3] V, x = g.trans x' ∧ (∀ j, v j = v' (g * j)) ∧
      ∀ pair : W → W → rootsOfUnity 3 L,
        (∀ a b, pair (x a) (x b) = pair (x' (g a)) (x' (g b))) ∧
        Quotient.mk (weilRootOrbit2970 L V) (fun a b => pair (x a) (x b)) =
          Quotient.mk (weilRootOrbit2970 L V) (fun a b => pair (x' a) (x' b)) := by
  obtain ⟨g, hg, _⟩ := invariant_collision_frame_pairing2970 u inj move x x' I act pull
    v v' hx hy point read read'
  refine ⟨g, hg.1, hg.2.2.1, fun pair => ⟨hg.2.2.2 pair, ?_⟩⟩
  exact Quotient.sound ⟨g, hg.2.2.2 pair⟩

end Q473Plus.Cad
