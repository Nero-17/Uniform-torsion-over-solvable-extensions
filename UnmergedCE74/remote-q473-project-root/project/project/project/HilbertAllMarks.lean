import MetricStandardMark
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {N r : ℕ} [NeZero N]

theorem hilbert_all_marks {T U : Type} [AddCommGroup T] [AddCommGroup U]
    (p : (Fin r → ZMod N) →+ T) (q : (Fin r → ZMod N) →+ U) (f : T →+ U)
    (h : ∀ i, f (p (Pi.single i 1)) = q (Pi.single i 1)) :
    ∀ w, f (p w) = q w := by
  intro w
  obtain ⟨c,hc⟩ := metric_standard_sum (r := r) (N := N) (AddEquiv.refl _) w
  rw [hc]
  simp only [AddEquiv.refl_apply, map_sum, map_nsmul, h]

theorem hilbert_division_marks {T : Type} [AddCommGroup T]
    (p q : (Fin r → ZMod N) ≃+ ↥(division T N)) (f : T →+ T)
    (h : ∀ i, f (p (Pi.single i 1)).val = (q (Pi.single i 1)).val) :
    ∀ w, f (p w).val = (q w).val :=
  hilbert_all_marks ((division T N).subtype.comp p.toAddMonoidHom)
    ((division T N).subtype.comp q.toAddMonoidHom) f h

#print axioms hilbert_division_marks
end Q473Plus.Effect.RankTables
