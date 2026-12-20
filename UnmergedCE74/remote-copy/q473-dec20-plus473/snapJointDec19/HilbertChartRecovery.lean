import HilbertGlobalImage

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{0}} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {m : ℕ} (w : HilbertParameterCode U p L m)

theorem chartRecovery {test : (Fin m → L) → Prop}
    (defined : ∀ x, test x → (w.decode x).isSome = true)
    (fibre : ∀ x, test x → ∀ t, w.decode x = some t →
      IsIso (pullback.snd (prod.lift p w.g)
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) t))) :
    ∀ x, test x → ∃ a : hilbertChartPoints U p L,
      w.decode x = some (a.2.val ≫ U.f a.1 ≫ w.g) := by
  intro x hx
  cases ht : w.decode x with
  | none => have bad := defined x hx; simp [ht] at bad
  | some t =>
    let f := prod.lift p w.g
    let z := prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) t
    letI : IsIso (pullback.snd f z) := fibre x hx t ht
    let y := inv (pullback.snd f z) ≫ pullback.fst f z
    have h : y ≫ f = z := by
      unfold y
      rw [Category.assoc, pullback.condition, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    have hb : y ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      simpa only [f, z, Category.assoc, prod.lift_fst] using
        congrArg (fun a => a ≫ prod.fst) h
    have hg : y ≫ w.g = t := by
      simpa only [f, z, Category.assoc, prod.lift_snd] using
        congrArg (fun a => a ≫ prod.snd) h
    obtain ⟨i,v,hv⟩ := hilbert_lift_field_point U y
    refine ⟨⟨i,v,?_⟩,?_⟩
    · rw [← Category.assoc, hv, hb]
    · change some t = some (v ≫ U.f i ≫ w.g)
      rw [← Category.assoc, hv, hg]

end Q473Plus.Effect.Payload.HilbertParameterCode
