import TateGeo60

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

private def transport71 {X Y : Type*} (m : X ≃ Y) :
    Equiv.Perm X →* Equiv.Perm Y where
  toFun f := (m.symm.trans f).trans m
  map_one' := by
    apply Equiv.ext
    intro y
    exact m.apply_symm_apply y
  map_mul' f g := by
    apply Equiv.ext
    intro y
    change m (f (g (m.symm y))) = m (f (m.symm (m (g (m.symm y)))))
    rw [m.symm_apply_apply]

private theorem transport71_apply {X Y : Type*} (m : X ≃ Y)
    (f : Equiv.Perm X) (x : X) : transport71 m f (m x) = m (f x) := by
  change m (f (m.symm (m x))) = m (f x)
  rw [m.symm_apply_apply]

theorem geo71_three_torsion_faithful {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation) :
    let f := geo7Rep A (geo12Frame A h)
    ∃ ψ : (Field.absoluteGaloisGroup K ⧸ f.ker) →* Equiv.Perm ↥(division A.Points 3),
      Function.Injective ψ ∧
      (∀ (σ : Field.absoluteGaloisGroup K) (x : division A.Points 3),
        (ψ (QuotientGroup.mk σ) x).val = σ • x.val) ∧
      0 < f.ker.index ∧ f.ker.index ≤ Nat.card (Equiv.Perm (Standard A.dim)) := by
  let m := (geo12Frame A h).toEquiv
  obtain ⟨φ, hinj, lift, bounds⟩ := geo60_faithful_quotient A h
  refine ⟨(transport71 m).comp φ, ?_, ?_, bounds⟩
  · intro a b hab
    apply hinj
    apply Equiv.ext
    intro x
    apply m.injective
    rw [← transport71_apply m (φ a) x, ← transport71_apply m (φ b) x]
    exact congrArg (fun f : Equiv.Perm ↥(division A.Points 3) => f (m x)) hab
  · intro σ x
    obtain ⟨v, rfl⟩ := m.surjective x
    rw [MonoidHom.comp_apply, lift, transport71_apply]
    exact geo7_apply A (geo12Frame A h) σ v

end Q473Plus.Cad.Fiber7
