import Q473Plus.Effect.FractionSection
namespace Q473Plus.Effect.Payload
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] [IsDomain S] {m : ℕ}
  (F : Type) [Field F] [Algebra K F] [Algebra S F] [IsScalarTower K S F] [IsFractionRing S F]

omit [IsDomain S] in
theorem local_coordinate_extend (t : KaehlerDifferential K S →ₗ[S] (Fin m → S)) :
    ∃ s : KaehlerDifferential K F →ₗ[F] (Fin m → F), ∀ w i,
      s (KaehlerDifferential.map K K S F w) i = algebraMap S F (t w i) := by
  let f := KaehlerDifferential.map K K S F
  let g : (Fin m → S) →ₗ[S] (Fin m → F) :=
    LinearMap.pi fun i => (Algebra.linearMap S F).comp (LinearMap.proj i)
  have : IsLocalizedModule (nonZeroDivisors S) g :=
    IsLocalizedModule.pi (nonZeroDivisors S) (M := fun _ : Fin m => S)
      (M' := fun _ => F) (fun _ => Algebra.linearMap S F)
  let s := IsLocalizedModule.mapExtendScalars (nonZeroDivisors S) f g F t
  have e (w) : s (f w) = g (t w) := by simp [s]
  exact ⟨s,fun w i => congrFun (e w) i⟩

theorem local_coordinate_inj [Algebra.Smooth K S]
    (t : KaehlerDifferential K S →ₗ[S] (Fin m → S))
    (s : KaehlerDifferential K F →ₗ[F] (Fin m → F))
    (h : ∀ w i, s (KaehlerDifferential.map K K S F w) i = algebraMap S F (t w i))
    (hs : Function.Injective s) : Function.Injective t := by
  have inj : Function.Injective (KaehlerDifferential.map K K S F) := by
    apply (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors S) _).mpr
    intro c
    exact smul_right_injective (KaehlerDifferential K S) (mem_nonZeroDivisors_iff_ne_zero.mp c.property)
  intro u v e
  apply inj
  apply hs
  funext i
  rw [h,h,e]
end Q473Plus.Effect.Payload

