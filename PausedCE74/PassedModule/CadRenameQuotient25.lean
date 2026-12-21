import Mathlib

namespace Q473Plus.Cad
open MvPolynomial

-- CE74 2989. Descend simultaneous left translations of both sets of coordinates.
theorem rename_quotient_action25 {G K : Type} [Group G] [Field K]
    (S : Set (MvPolynomial (G ⊕ G) K))
    (stable : ∀ g : G, ∀ f ∈ S,
      rename (Sum.map (fun j : G => g * j) (fun j : G => g * j)) f ∈ Ideal.span S) :
    ∃ act : G →* ((MvPolynomial (G ⊕ G) K ⧸ Ideal.span S) ≃ₐ[K]
      (MvPolynomial (G ⊕ G) K ⧸ Ideal.span S)),
      ∀ g i, act g (Ideal.Quotient.mk (Ideal.span S) (X i)) =
        Ideal.Quotient.mk (Ideal.span S)
          (X (Sum.map (fun j => g * j) (fun j => g * j) i)) := by
  let I := Ideal.span S
  let q : (MvPolynomial (G ⊕ G) K) →ₐ[K] (MvPolynomial (G ⊕ G) K) ⧸ I := Ideal.Quotient.mkₐ K I
  let r : G → (MvPolynomial (G ⊕ G) K) →ₐ[K] (MvPolynomial (G ⊕ G) K) := fun g =>
    rename (Sum.map (fun j => g * j) (fun j => g * j))
  have zero (g : G) : ∀ f ∈ I, (q.comp (r g)) f = 0 := by
    have h : I ≤ RingHom.ker (q.comp (r g)).toRingHom :=
      Ideal.span_le.mpr (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (stable g f hf))
    exact fun f hf => h hf
  let t : G → ((MvPolynomial (G ⊕ G) K) ⧸ I) →ₐ[K] ((MvPolynomial (G ⊕ G) K) ⧸ I) := fun g =>
    Ideal.Quotient.liftₐ I (q.comp (r g)) (zero g)
  have one (x : (MvPolynomial (G ⊕ G) K) ⧸ I) : t 1 x = x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : r 1 = AlgHom.id K (MvPolynomial (G ⊕ G) K) := by
      apply MvPolynomial.algHom_ext
      intro i
      change rename (Sum.map (fun j : G => 1 * j) (fun j : G => 1 * j)) (X i : MvPolynomial (G ⊕ G) K) = X i
      rw [rename_X]
      cases i <;> simp
    change q (r 1 f) = q f
    rw [h]
    rfl
  have mul (g h : G) (x : (MvPolynomial (G ⊕ G) K) ⧸ I) : t (g * h) x = t g (t h x) := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have e : r (g * h) = (r g).comp (r h) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [r, AlgHom.comp_apply, rename_X]
      cases i <;> simp [mul_assoc]
    change q (r (g * h) f) = q (r g (r h f))
    exact congrArg q (DFunLike.congr_fun e f)
  let e : G → ((MvPolynomial (G ⊕ G) K) ⧸ I) ≃ₐ[K] ((MvPolynomial (G ⊕ G) K) ⧸ I) := fun g =>
    { t g with
      invFun := t g⁻¹
      left_inv := fun x => by change t g⁻¹ (t g x) = x; rw [← mul, inv_mul_cancel, one]
      right_inv := fun x => by change t g (t g⁻¹ x) = x; rw [← mul, mul_inv_cancel, one] }
  let act : G →* (((MvPolynomial (G ⊕ G) K) ⧸ I) ≃ₐ[K] ((MvPolynomial (G ⊕ G) K) ⧸ I)) :=
    { toFun := e
      map_one' := by ext x; exact one x
      map_mul' := by intro g h; ext x; exact mul g h x }
  refine ⟨act, ?_⟩
  intro g i
  change q (r g (X i)) = _
  rw [show r g (X i) = X (Sum.map (fun j : G => g * j) (fun j : G => g * j) i) from rename_X _ _]
  rfl

end Q473Plus.Cad
