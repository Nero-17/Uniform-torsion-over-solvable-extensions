import SearchLeaf

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query

def inverseExtension {Ω : Type} [Field Ω] {r s : ℕ}
    (f : (Fin r → Ω) → Fin s → Ω) (x : Fin r → Ω) :
    (Fin r ⊕ Fin s) → Ω :=
  Sum.elim x (fun j => (f x j)⁻¹)

theorem inverseExtension_exists {Ω : Type} [Field Ω] {r s : ℕ}
    (f : (Fin r → Ω) → Fin s → Ω) (x : Fin r → Ω)
    (h : ∀ j, f x j ≠ 0) :
    ∃ v : (Fin r ⊕ Fin s) → Ω,
      (∀ a, v (.inl a) = x a) ∧ ∀ j, f x j * v (.inr j) = 1 :=
  ⟨inverseExtension f x, fun _ => rfl, fun j => mul_inv_cancel₀ (h j)⟩

theorem inverse_coordinates_injective
    {Ω : Type} [Field Ω] {m r s : ℕ}
    (f : (Fin r → Ω) → Fin s → Ω)
    (v : Fin m → (Fin r ⊕ Fin s) → Ω)
    (inv : ∀ i j, f (fun a => v i (.inl a)) j * v i (.inr j) = 1)
    (inj : Function.Injective v) :
    Function.Injective (fun i a => v i (.inl a)) := by
  intro i k h
  apply inj
  funext x
  cases x with
  | inl a => exact congrFun h a
  | inr j =>
    have eq : f (fun a => v i (.inl a)) j = f (fun a => v k (.inl a)) j :=
      congrArg (fun u => f u j) h
    have hi : f (fun a => v k (.inl a)) j * v i (.inr j) = 1 :=
      (congrArg (fun u => u * v i (.inr j)) eq.symm).trans (inv i j)
    have hn : f (fun a => v k (.inl a)) j ≠ 0 := by
      intro hz
      have he := inv k j
      rw [hz,zero_mul] at he
      exact zero_ne_one he
    exact mul_left_cancel₀ hn (hi.trans (inv k j).symm)

theorem finite_chart_bound {α β : Type} {n : ℕ}
    (P : Fin n → α → β → Prop) (b : Fin n → ℕ)
    (h : ∀ j x, ∃ s : Finset β, s.card ≤ b j ∧ ∀ y, P j x y → y ∈ s)
    {m : ℕ} (x : α) (v : Fin m → β) (inj : Function.Injective v)
    (mem : ∀ i, ∃ j, P j x (v i)) : m ≤ ∑ j, b j := by
  classical
  choose s hs hcov using fun j => h j x
  have hsub : Finset.univ.image v ⊆ Finset.univ.biUnion s := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj⟩ := mem i
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hcov j _ hj⟩
  calc
    m = (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Finset.univ.biUnion s).card := Finset.card_le_card hsub
    _ ≤ ∑ j, (s j).card := Finset.card_biUnion_le
    _ ≤ ∑ j, b j := Finset.sum_le_sum fun j _ => hs j

variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p r s n t : ℕ}

theorem inverse_chart_hit (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ holds c a (Empty.elim : Empty → Ω))
    (q : Query R (Fin t ⊕ Fin p)) (e : (Fin r ⊕ Fin s) ≃ Fin t)
    (f : (Fin p → Ω) → (Fin r → Ω) → Fin s → Ω)
    (P : Fin n → (Fin p → Ω) → (Fin r → Ω) → Prop) (b : Fin n → ℕ)
    (h : ∀ j x, ∃ a : Finset (Fin r → Ω), a.card ≤ b j ∧ ∀ y, P j x y → y ∈ a)
    (decode : ∀ (x : Fin p → Ω) (v : Fin t → Ω), holds c q (Sum.elim v x) →
      (∀ j, f x (fun a => v (e (.inl a))) j * v (e (.inr j)) = 1) ∧
      ∃ j, P j x (fun a => v (e (.inl a)))) :
    solve (fibreLeaf one q (∑ j, b j)) = true := by
  apply (correct _).mpr
  apply (fibreLeaf_spec c one ho q _).mpr
  intro x z hz
  have hin : Function.Injective (fun i a => z (i,e a)) := by
    intro i j eq
    apply hz.2
    funext a
    obtain ⟨a,rfl⟩ := e.surjective a
    exact congrFun eq a
  have hi := inverse_coordinates_injective (f x) (fun i a => z (i,e a))
    (fun i => (decode x _ (hz.1 i)).1) hin
  exact Nat.not_succ_le_self _ (finite_chart_bound P b h x
    (fun i a => z (i,e (.inl a))) hi (fun i => (decode x _ (hz.1 i)).2))

#print axioms inverse_chart_hit
end Q473Plus.Effect.FiniteProof.Leaf19
