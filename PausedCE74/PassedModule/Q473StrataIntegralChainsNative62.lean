import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped ENat

theorem goingUpLiftNative62 {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : β → α) (surj : Function.Surjective f)
    (up : ∀ b a, f b ≤ a → ∃ c, b ≤ c ∧ f c = a)
    (s : LTSeries α) :
    ∃ t : LTSeries β, t.length = s.length := by
  classical
  obtain ⟨b,hb⟩ := surj (s 0)
  let step : ∀ i : Fin s.length, {x : β // f x = s i.castSucc} →
      {y : β // f y = s i.succ} := fun i x =>
    let h : f x.val ≤ s i.succ :=
      x.property.le.trans (s.strictMono Fin.castSucc_lt_succ).le
    ⟨(up x.val (s i.succ) h).choose,(up x.val (s i.succ) h).choose_spec.2⟩
  have step_le (i : Fin s.length) (x : {x : β // f x = s i.castSucc}) :
      x.val ≤ (step i x).val := by
    have h : f x.val ≤ s i.succ :=
      x.property.le.trans (s.strictMono Fin.castSucc_lt_succ).le
    exact (up x.val (s i.succ) h).choose_spec.1
  let g : ∀ i : Fin (s.length + 1), {x : β // f x = s i} :=
    Fin.induction (motive := fun i => {x : β // f x = s i}) ⟨b,hb⟩ step
  have hg : ∀ i : Fin s.length, (g i.castSucc).val < (g i.succ).val := by
    intro i
    have he : g i.succ = step i (g i.castSucc) := by
      simp only [g,Fin.induction_succ]
    apply lt_of_le_of_ne
    · rw [he]
      exact step_le i _
    · intro h
      have eq : s i.castSucc = s i.succ :=
        (g i.castSucc).property.symm.trans ((congrArg f h).trans (g i.succ).property)
      exact (s.strictMono Fin.castSucc_lt_succ).ne eq
  exact ⟨⟨s.length,fun i => (g i).val,hg⟩,rfl⟩

theorem goingUpDimNative62 {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : β → α) (surj : Function.Surjective f)
    (up : ∀ b a, f b ≤ a → ∃ c, b ≤ c ∧ f c = a)
    (strict : StrictMono f) : Order.krullDim β = Order.krullDim α := by
  unfold Order.krullDim
  apply le_antisymm
  · refine iSup_le fun s => ?_
    let t : LTSeries α :=
      ⟨s.length,fun i => f (s i),fun i => strict (s.strictMono Fin.castSucc_lt_succ)⟩
    exact le_iSup (fun u : LTSeries α => (u.length : WithBot ℕ∞)) t
  · refine iSup_le fun s => ?_
    obtain ⟨t,ht⟩ := goingUpLiftNative62 f surj up s
    have h := le_iSup (fun u : LTSeries β => (u.length : WithBot ℕ∞)) t
    rw [ht] at h
    exact h

theorem integralChainsNative62 {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (surj : Function.Surjective (PrimeSpectrum.comap φ))
    (up : ∀ b a, PrimeSpectrum.comap φ b ≤ a →
      ∃ c, b ≤ c ∧ PrimeSpectrum.comap φ c = a)
    (incomp : ∀ x y : PrimeSpectrum B, x ≤ y →
      PrimeSpectrum.comap φ x = PrimeSpectrum.comap φ y → x = y) :
    ringKrullDim B = ringKrullDim A := by
  apply goingUpDimNative62 (PrimeSpectrum.comap φ) surj up
  intro x y h
  apply lt_of_le_of_ne
  · intro r hr
    exact (show x.asIdeal ≤ y.asIdeal from h.le) hr
  · exact fun e => h.ne (incomp x y h.le e)

#print axioms integralChainsNative62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
