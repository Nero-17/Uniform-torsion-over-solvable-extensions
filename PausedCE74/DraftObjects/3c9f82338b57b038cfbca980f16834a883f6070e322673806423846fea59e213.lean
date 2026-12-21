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
  let A := MvPolynomial (G ⊕ G) K
  let q : A →ₐ[K] A ⧸ I := Ideal.Quotient.mkₐ K I
  let r : G → A →ₐ[K] A := fun g =>
    rename (Sum.map (fun j => g * j) (fun j => g * j))
  have zero (g : G) : ∀ f ∈ I, (q.comp (r g)) f = 0 := by
    have h : I ≤ RingHom.ker (q.comp (r g)).toRingHom :=
      Ideal.span_le.mpr (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (stable g f hf))
    exact fun f hf => h hf
  let t : G → (A ⧸ I) →ₐ[K] (A ⧸ I) := fun g =>
    Ideal.Quotient.liftₐ I (q.comp (r g)) (zero g)
  have one (x : A ⧸ I) : t 1 x = x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : r 1 = AlgHom.id K A := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp [r]
    change q (r 1 f) = q f
    rw [h]
    rfl
  have mul (g h : G) (x : A ⧸ I) : t (g * h) x = t g (t h x) := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have e : r (g * h) = (r g).comp (r h) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp [r, mul_assoc]
    change q (r (g * h) f) = q (r g (r h f))
    exact congrArg q (DFunLike.congr_fun e f)
  let e : G → (A ⧸ I) ≃ₐ[K] (A ⧸ I) := fun g =>
    { t g with
      invFun := t g⁻¹
      left_inv := fun x => by rw [← mul, inv_mul_cancel, one]
      right_inv := fun x => by rw [← mul, mul_inv_cancel, one] }
  let act : G →* ((A ⧸ I) ≃ₐ[K] (A ⧸ I)) :=
    { toFun := e
      map_one' := by ext x; exact one x
      map_mul' := by intro g h; ext x; exact mul g h x }
  refine ⟨act, ?_⟩
  intro g i
  change q (r g (X i)) = _
  simp only [r, rename_X]
  rfl

end Q473Plus.Cad
