import CadInvariantCollision

namespace Q473Plus.Cad

open MvPolynomial

theorem away_invariant_collision2970
    {K L G : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Group G] [_root_.Finite G]
    (I : Ideal (MvPolynomial (G ⊕ G) K))
    (act : G → (MvPolynomial (G ⊕ G) K ⧸ I) ≃ₐ[K] (MvPolynomial (G ⊕ G) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (X i)) =
      Ideal.Quotient.mk I (X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (u v u' v' : G → L)
    (d : quotientInvariants25 I act)
    (z z' : Localization.Away d →ₐ[K] K)
    (same : z = z')
    (read : ∀ (a : quotientInvariants25 I act) (f : MvPolynomial (G ⊕ G) K),
      Ideal.Quotient.mk I f = a.val →
      algebraMap K L (z (algebraMap (quotientInvariants25 I act) (Localization.Away d) a)) =
        aeval (Sum.elim u v) f)
    (read' : ∀ (a : quotientInvariants25 I act) (f : MvPolynomial (G ⊕ G) K),
      Ideal.Quotient.mk I f = a.val →
      algebraMap K L (z' (algebraMap (quotientInvariants25 I act) (Localization.Away d) a)) =
        aeval (Sum.elim u' v') f) :
    ∃ g : G, (∀ j, u j = u' (g * j)) ∧ ∀ j, v j = v' (g * j) := by
  subst z'
  let point := z.comp (IsScalarTower.toAlgHom K (quotientInvariants25 I act)
    (Localization.Away d))
  have descend (w : G ⊕ G → L)
      (h : ∀ (a : quotientInvariants25 I act) (f : MvPolynomial (G ⊕ G) K),
        Ideal.Quotient.mk I f = a.val → algebraMap K L (point a) = aeval w f) :
      ∃ hw : ∀ f ∈ I, aeval w f = 0, ∀ a, algebraMap K L (point a) =
        quotientInvariantEval25 I act (aeval w) hw a := by
    have hw : ∀ f ∈ I, aeval w f = 0 := by
      intro f hf
      rw [← h 0 f (Ideal.Quotient.eq_zero_iff_mem.mpr hf), map_zero, map_zero]
    refine ⟨hw, ?_⟩
    intro a
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective a.val
    change algebraMap K L (point a) = (Ideal.Quotient.liftₐ I (aeval w) hw) a.val
    rw [← hf]
    exact h a f hf
  obtain ⟨hx, hx'⟩ := descend (Sum.elim u v) read
  obtain ⟨hy, hy'⟩ := descend (Sum.elim u' v') read'
  exact invariant_collision_coordinates2970 I act pull u v u' v' hx hy point hx' hy'

end Q473Plus.Cad
