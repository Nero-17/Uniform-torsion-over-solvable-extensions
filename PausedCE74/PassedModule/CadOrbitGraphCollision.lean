import CadInvariantCollision
import CadGaloisFramePoint

namespace Q473Plus.Cad

variable {K L R G : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Group G] [_root_.Finite G]

theorem quotient_graph_fiber2970
    (I : Ideal R) (act : G → (R ⧸ I) ≃ₐ[K] (R ⧸ I))
    (one : ∀ r, act 1 r = r)
    (mul : ∀ g h r, act g (act h r) = act (g * h) r)
    (coord : G → R ⧸ I)
    (pull : ∀ g j, act g (coord j) = coord (g * j))
    (y : (R ⧸ I) →ₐ[K] L) (free : regularFree25 (fun j => y (coord j))) :
    ∃ e : G ≃ {x : (R ⧸ I) →ₐ[K] L //
        x.comp (quotientInvariants25 I act).val = y.comp (quotientInvariants25 I act).val},
      ∀ g r, (e g).val r = y (act g r) := by
  let branch (g : G) : {x : (R ⧸ I) →ₐ[K] L //
      x.comp (quotientInvariants25 I act).val = y.comp (quotientInvariants25 I act).val} :=
    ⟨y.comp (act g).toAlgHom, by
      apply AlgHom.ext
      intro a
      have h : ∀ b, act b a.val = a.val := a.property
      exact congrArg y (h g)⟩
  have inj : Function.Injective branch := by
    intro g h eq
    apply mul_inv_eq_one.mp
    apply free
    intro j
    have val : y (act g (coord (h⁻¹ * j))) = y (act h (coord (h⁻¹ * j))) :=
      DFunLike.congr_fun (congrArg Subtype.val eq) (coord (h⁻¹ * j))
    simpa only [pull, mul_assoc, mul_inv_cancel_left] using val
  have surj : Function.Surjective branch := by
    intro x
    obtain ⟨g, hg⟩ := invariant_collision2970 I act one mul x.val y
      (fun a => DFunLike.congr_fun x.property a)
    exact ⟨g, Subtype.ext (AlgHom.ext fun r => (hg r).symm)⟩
  exact ⟨Equiv.ofBijective branch ⟨inj, surj⟩, fun _ _ => rfl⟩

set_option maxHeartbeats 800000 in
theorem sum_graph_fiber2970
    (I : Ideal (MvPolynomial (G ⊕ G) K))
    (act : G → (MvPolynomial (G ⊕ G) K ⧸ I) ≃ₐ[K] (MvPolynomial (G ⊕ G) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mk I (MvPolynomial.X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (u v : G → L) (hx : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u v) f = 0)
    (free : regularFree25 v) :
    let y := Ideal.Quotient.liftₐ I (MvPolynomial.aeval (Sum.elim u v)) hx
    ∃ e : G ≃ {x : (MvPolynomial (G ⊕ G) K ⧸ I) →ₐ[K] L //
        x.comp (quotientInvariants25 I act).val = y.comp (quotientInvariants25 I act).val},
      ∀ g r, (e g).val r = y (act g r) := by
  let π := Ideal.Quotient.mkₐ K I
  have one : ∀ r, act 1 r = r := by
    have eq : (act 1).toAlgHom.comp π = π := by
      apply MvPolynomial.algHom_ext
      intro i
      change act 1 (Ideal.Quotient.mk I (MvPolynomial.X i)) =
        Ideal.Quotient.mk I (MvPolynomial.X i)
      rw [pull]
      cases i <;> simp
    intro r
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact DFunLike.congr_fun eq f
  have mul : ∀ g h r, act g (act h r) = act (g * h) r := by
    intro g h
    have eq : (act g).toAlgHom.comp ((act h).toAlgHom.comp π) =
        (act (g * h)).toAlgHom.comp π := by
      apply MvPolynomial.algHom_ext
      intro i
      change act g (act h (Ideal.Quotient.mk I (MvPolynomial.X i))) =
        act (g * h) (Ideal.Quotient.mk I (MvPolynomial.X i))
      rw [pull, pull, pull]
      cases i <;> simp [mul_assoc]
    intro r
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact DFunLike.congr_fun eq f
  let y := Ideal.Quotient.liftₐ I (MvPolynomial.aeval (Sum.elim u v)) hx
  let coord := fun j : G => Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr j))
  have value : (fun j => y (coord j)) = v := by
    funext j
    change MvPolynomial.aeval (Sum.elim u v)
      (MvPolynomial.X (Sum.inr j) : MvPolynomial (G ⊕ G) K) = v j
    simp
  exact quotient_graph_fiber2970 I act one mul coord
    (fun g j => pull g (Sum.inr j)) y (value.symm ▸ free)

end Q473Plus.Cad
