import AtlasSectionLive19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
def liveEquiv19 {I : Type} (P Q : I → Prop) (h : ∀ i, P i ↔ Q i) :
    {i // P i} ≃ {i // Q i} where
  toFun i := ⟨i.val, (h i.val).mp i.property⟩
  invFun i := ⟨i.val, (h i.val).mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sigmaFinTransport19 {A B : Type*} (e : A ≃ B) (n : A → ℕ) :
    (Σ a, Fin (n a)) ≃ (Σ b, Fin (n (e.symm b))) where
  toFun x := ⟨e x.1, Fin.cast (congrArg n (e.symm_apply_apply x.1).symm) x.2⟩
  invFun y := ⟨e.symm y.1, y.2⟩
  left_inv := by
    rintro ⟨a, i⟩
    have aux (a' : A) (h : a = a') :
        (⟨a', Fin.cast (congrArg n h) i⟩ : Σ a, Fin (n a)) = ⟨a, i⟩ := by
      subst a'
      rfl
    exact aux _ (e.symm_apply_apply a).symm
  right_inv := by
    rintro ⟨b, i⟩
    have aux (b' : B) (h : b = b') :
        (⟨b', Fin.cast (congrArg (fun b => n (e.symm b)) h) i⟩ :
          Σ b, Fin (n (e.symm b))) = ⟨b, i⟩ := by
      subst b'
      rfl
    exact aux _ (e.apply_symm_apply b).symm

theorem normalize_frame_ratios19 {I F : Type*} [Field F]
    (t : I → F) (ht : ∀ i, t i ≠ 0) (i₀ : I) :
    ∃ t' : I → F, (∀ i, t' i = t i / t i₀) ∧
      t' i₀ = 1 ∧ (∀ i, t' i ≠ 0) ∧
      ∀ i j, t' j / t' i = t j / t i := by
  refine ⟨fun i => t i / t i₀, fun _ => rfl, div_self (ht i₀),
    fun i => div_ne_zero (ht i) (ht i₀), ?_⟩
  intro i j
  field_simp [ht i, ht i₀]
#print axioms sigmaFinTransport19
#print axioms normalize_frame_ratios19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
