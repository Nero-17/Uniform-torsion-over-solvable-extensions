import Mathlib

/-- Indices enumerate individual copies in the product. The label identifies
the simple isogeny class. The two simplicity hypotheses express the dichotomies
for the connected kernel and the image of a morphism of simple factors. -/
theorem s06_17151_conditional
    {I C : Type*} [Fintype I] (label : I → C)
    (H : I → I → Type*) [∀ i j, Zero (H i j)]
    (finiteKer onto : ∀ i j, H i j → Prop)
    (simpleSource : ∀ i j (f : H i j), f = 0 ∨ finiteKer i j f)
    (simpleTarget : ∀ i j (f : H i j), f = 0 ∨ onto i j f)
    (isogeny : ∀ i j (f : H i j), finiteKer i j f → onto i j f → label i = label j)
    {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (e : A ≃ₗ[k] ((i : I) → V i)) (T : A →ₗ[k] A)
    (realize : ∀ i j, H i j → (V i →ₗ[k] V j))
    (hz : ∀ i j, realize i j 0 = 0)
    (entry : ∀ i j, H i j)
    (productAction : ∀ (x : (i : I) → V i) j,
      e (T (e.symm x)) j = ∑ i, realize i j (entry i j) (x i)) :
    (∀ i j, label i ≠ label j → ∀ f : H i j, f = 0) ∧
    (∀ c : C, ∀ a : A, (∀ i, label i ≠ c → e a i = 0) →
      ∀ j, label j ≠ c → e (T a) j = 0) := by
  have vanish : ∀ i j, label i ≠ label j → ∀ f : H i j, f = 0 := by
    intro i j hij f
    by_contra hf
    exact hij (isogeny i j f ((simpleSource i j f).resolve_left hf)
      ((simpleTarget i j f).resolve_left hf))
  refine ⟨vanish, ?_⟩
  intro c a ha j hj
  have h := productAction (e a) j
  rw [e.symm_apply_apply] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : label i = c
  · have hij : label i ≠ label j := fun he => hj (he.symm.trans hi)
    simp only [vanish i j hij (entry i j), hz, LinearMap.zero_apply]
  · rw [ha i hi, map_zero]
