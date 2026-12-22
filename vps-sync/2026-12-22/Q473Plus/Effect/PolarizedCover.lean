import Q473Plus.Effect.PolarizedFamily
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r m n p l s b : ℕ}

theorem polarized_cover [Infinite Ω] (ref : HermannBound Ω) (c : R → k) (one : R)
    (hc : c one = 1) (d : ℕ) [NeZero (level d)] (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p) (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (a : Fin l → Formula (R ⊕ Fin p) (Fin r))
    (g : Fin s → Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (divisorChart : Query R (Fin b ⊕ Fin p)) (x : Fin p → Ω)
    (hom : ∀ i, ∃ t, ((a i).poly (familyCoeff c x)).IsHomogeneous t)
    (pass : Query.holds c (polarizedFamily one d power e mark origin variety graph a g divisorChart) x) :
    ∃ u : Fin b → Ω, Query.holds c divisorChart (Sum.elim u x) ∧
      Query.holds c (fixedSymmetry one Sum.inr (Sum.inr ∘ origin) variety graph g) (Sum.elim u x) ∧
      ∀ {X : Scheme.{0}} [IsIntegral X] (D : X.IdealSheafData)
        (U : Fin r → X.affineOpens)
        (π : ∀ i, MvPolynomial (Fin r) Ω →+* Γ(X,(U i).1)),
        (∀ i, Function.Surjective (π i)) →
        (∀ i, RingHom.ker (π i) = Query.equations (familyCoeff c x) (normalizedEquations (.inl one) a i)) →
        (∀ i, (Query.equations (familyCoeff c (Sum.elim u x)) g).map (π i) = D.ideal (U i)) →
        ∀ (i : Fin r) (z : X), z ∈ (U i).1 →
          ∃ V : X.affineOpens, V ≤ U i ∧ z ∈ V.1 ∧ ∃ t : Γ(X,V.1),
            D.ideal V = Ideal.span {t} ∧ IsRegular t ∧
            ∃ e : Γ(X,V.1) ≃ₗ[Γ(X,V.1)] D.ideal V, ∀ w, (e w : Γ(X,V.1)) = w * t := by
  obtain ⟨_,span,u,chart,sym,hyper⟩ :=
    (polarizedFamily_spec c one d power e mark origin variety graph a g divisorChart x).mp pass
  refine ⟨u,chart,sym,?_⟩
  intro X inst D U π surj ker ideal i z hz
  have eq (j : Fin r) (t : Fin (l+1)) :
      ((normalizedEquations (.inl one) (fun i => extendParams (Fin b) (a i)) j t).poly
        (familyCoeff c (Sum.elim u x))) =
      (normalizedEquations (.inl one) a j t).poly (familyCoeff c x) := by
    cases t using Fin.cases with
    | zero => rfl
    | succ t => exact extendParams_poly c x u (a t)
  refine hyperplane_cover ref c one hc _ g (2 * level d) (Nat.mul_pos (by decide) (NeZero.pos _)) _ hyper ?_ D U π surj ?_ ideal i z hz
  · simp only [eq]
    exact spanTest_normalized c one hc a x hom span
  · intro j
    simpa only [Query.equations,eq] using ker j
end Q473Plus.Effect.Payload
