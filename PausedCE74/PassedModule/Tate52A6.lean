import TateGeo7

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {K : Type} [Field K] {A B : AbelianVariety K}
  {H : Type} [AddCommGroup H]
  (e : H ≃+ ↥(division A.Points 3))
  (c : ↥(division A.Points 3) ≃+ ↥(division B.Points 3))
  (hc : ∀ (s : Field.absoluteGaloisGroup K) x, c (geo7Point A s x) = geo7Point B s (c x))

include hc in
theorem transported52A6 (s : Field.absoluteGaloisGroup K) :
    geo7Rep B (e.trans c) s = geo7Rep A e s := by
  apply Equiv.ext
  intro w
  change e.symm (c.symm (geo7Point B s (c (e w)))) = e.symm (geo7Point A s (e w))
  rw [← hc, AddEquiv.symm_apply_apply]

include hc in
theorem conjugate52A6 (f : H ≃+ ↥(division B.Points 3))
    (s : Field.absoluteGaloisGroup K) :
    let u : Equiv.Perm H := ((e.trans c).trans f.symm).toEquiv
    geo7Rep B f s = u * geo7Rep A e s * u⁻¹ := by
  let u : Equiv.Perm H := ((e.trans c).trans f.symm).toEquiv
  change geo7Rep B f s = u * geo7Rep A e s * u⁻¹
  apply Equiv.ext
  intro w
  obtain ⟨v, rfl⟩ := u.surjective w
  change geo7Rep B f s (u v) = u (geo7Rep A e s (u.symm (u v)))
  rw [u.symm_apply_apply, ← transported52A6 e c hc s]
  change f.symm (geo7Point B s (f (f.symm ((e.trans c) v)))) =
    f.symm ((e.trans c) ((e.trans c).symm (geo7Point B s ((e.trans c) v))))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Q473Plus.Effect.RankTables

