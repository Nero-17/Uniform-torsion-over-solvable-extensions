import Q473.Main.Fixed

namespace Q473.TorsCoord1900
open Q473.Main Matrix
variable {Γ X : Type*} [Group Γ] [AddCommGroup X]
  {ℓ g : ℕ} [Fact ℓ.Prime] [Module (ZMod ℓ) (division X ℓ)]

theorem coordinates (a : Γ → (X ≃+ X))
    (aone : ∀ x, a 1 x = x) (amul : ∀ s t x, a (s * t) x = a s (a t x))
    (b : Module.Basis (Fin (2*g)) (ZMod ℓ) (division X ℓ)) :
    ∃ A : Γ →* (Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ))ˣ,
      let e := b.equivFun
      (∀ s (x y : division X ℓ), a s x = (y : X) →
        (A s).val *ᵥ e x = e y) ∧
      (∀ x : division X ℓ, (x : X) ≠ 0 → e x ≠ 0) ∧
      (∀ (x : division X ℓ) h, fixedAt (fun s => a s) h (x : X) →
        ∀ s ∈ Subgroup.derivedSeries Γ h, (A s).val *ᵥ e x = e x) := by
  let e := b.equivFun
  let R (s : Γ) : division X ℓ →+ division X ℓ :=
    { toFun := fun x => ⟨a s x, by
        change ℓ • a s (x : X) = 0
        rw [← map_nsmul, show ℓ • (x : X) = 0 from x.property, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (a s))
      map_add' := fun x y => Subtype.ext (map_add (a s) (x : X) (y : X)) }
  let T (s : Γ) : Module.End (ZMod ℓ) (division X ℓ) :=
    (R s).toZModLinearMap ℓ
  let M (s : Γ) := LinearMap.toMatrix' (e.toLinearMap.comp ((T s).comp e.symm.toLinearMap))
  have act (s : Γ) (x : division X ℓ) : M s *ᵥ e x = e (R s x) := by
    unfold M
    rw [LinearMap.toMatrix'_mulVec]
    change e (R s (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have one : M 1 = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    change M 1 *ᵥ e x = (1 : Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ)) *ᵥ e x
    rw [act, Matrix.one_mulVec]
    apply congrArg e
    apply Subtype.ext
    change a 1 (x : X) = (x : X)
    exact aone _
  have mul (s t : Γ) : M (s*t) = M s * M t := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    change M (s*t) *ᵥ e x = (M s * M t) *ᵥ e x
    rw [← Matrix.mulVec_mulVec, act, act, act]
    apply congrArg e
    apply Subtype.ext
    change a (s*t) (x : X) = a s (a t (x : X))
    exact amul _ _ _
  let A : Γ →* (Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ))ˣ :=
    { toFun := fun s => ⟨M s, M s⁻¹, by rw [← mul, mul_inv_cancel, one],
        by rw [← mul, inv_mul_cancel, one]⟩
      map_one' := Units.ext one
      map_mul' := fun s t => Units.ext (mul s t) }
  refine ⟨A, ?_, ?_, ?_⟩
  · intro s x y h
    exact (act s x).trans (congrArg e (show R s x = y from Subtype.ext h))
  · intro x hx h
    have he : x = 0 := e.injective (h.trans (map_zero e).symm)
    exact hx (congrArg (fun y : division X ℓ => (y : X)) he)
  · intro x h fixed s hs
    exact (act s x).trans (congrArg e (show R s x = x from Subtype.ext (fixed s hs)))

#print axioms coordinates
end Q473.TorsCoord1900
