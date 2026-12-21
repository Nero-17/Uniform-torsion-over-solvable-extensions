import CadBranchConst25

namespace Q473Plus.Cad

theorem branch_orbit_transport29
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (L : IntermediateField F Ω) {m : ℕ}
    [MulAction (Ω ≃ₐ[F] Ω) (Fin m)] (i : Fin m)
    (extend : ∀ f : L →ₐ[F] Ω, ∃ g : Ω ≃ₐ[F] Ω, g.toAlgHom.comp L.val = f)
    (fixing : ∀ g : Ω ≃ₐ[F] Ω, g • i = i ↔ ∀ x : L, g x.val = x.val) :
    ∃ e : (L →ₐ[F] Ω) ≃ ↥(MulAction.orbit (Ω ≃ₐ[F] Ω) i),
      (∀ g : Ω ≃ₐ[F] Ω, (e (g.toAlgHom.comp L.val)).val = g • i) ∧
      ∀ (g : Ω ≃ₐ[F] Ω) (f : L →ₐ[F] Ω), (e (g.toAlgHom.comp f)).val = g • (e f).val := by
  classical
  choose r hr using extend
  have eq (g h : Ω ≃ₐ[F] Ω) :
      g • i = h • i ↔ g.toAlgHom.comp L.val = h.toAlgHom.comp L.val := by
    have hs : g • i = h • i ↔ (h⁻¹ * g) • i = i := by
      rw [mul_smul]
      constructor
      · intro e
        rw [e, inv_smul_smul]
      · intro e
        have he := congrArg (fun j : Fin m => h • j) e
        simpa only [smul_inv_smul] using he
    rw [hs, fixing]
    constructor
    · intro a
      apply DFunLike.ext
      intro x
      exact h.symm_apply_eq.mp (a x)
    · intro a x
      exact h.symm_apply_eq.mpr (DFunLike.congr_fun a x)
  let b : (L →ₐ[F] Ω) → ↥(MulAction.orbit (Ω ≃ₐ[F] Ω) i) :=
    fun f => ⟨r f • i, r f, rfl⟩
  have bij : Function.Bijective b := by
    constructor
    · intro f k h
      exact (hr f).symm.trans (((eq (r f) (r k)).mp (congrArg Subtype.val h)).trans (hr k))
    · rintro ⟨j, g, rfl⟩
      exact ⟨g.toAlgHom.comp L.val, Subtype.ext ((eq _ g).mpr (hr _))⟩
  refine ⟨Equiv.ofBijective b bij, fun g => (eq _ g).mpr (hr _), ?_⟩
  intro g f
  change r (g.toAlgHom.comp f) • i = g • (r f • i)
  rw [← mul_smul, eq, hr]
  exact congrArg (fun k : L →ₐ[F] Ω => g.toAlgHom.comp k) (hr f).symm

end Q473Plus.Cad
