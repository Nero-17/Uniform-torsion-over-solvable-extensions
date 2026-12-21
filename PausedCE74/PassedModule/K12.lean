import Mathlib

namespace Q473Plus.Audit.K12

variable {G : Type*} [Group G] [TopologicalSpace G] {r m : ℕ}
variable [TopologicalSpace (Equiv.Perm (Fin m))] [T2Space (Equiv.Perm (Fin m))]

theorem generator_injective (s : Fin r → G)
    (hd : Dense (Subgroup.closure (Set.range s) : Set G))
    {I : Type*} (ρ : I → G →* Equiv.Perm (Fin m))
    (hc : ∀ i, Continuous (ρ i)) (hi : Function.Injective ρ) :
    Function.Injective (fun i j => ρ i (s j)) := by
  intro i k h
  apply hi
  let equalizer : Subgroup G :=
    { carrier := {x | ρ i x = ρ k x}
      one_mem' := by change ρ i 1 = ρ k 1; simp
      mul_mem' := by
        intro a b ha hb
        change ρ i a = ρ k a at ha
        change ρ i b = ρ k b at hb
        change ρ i (a * b) = ρ k (a * b)
        rw [map_mul, map_mul, ha, hb]
      inv_mem' := by
        intro a ha
        change ρ i a = ρ k a at ha
        change ρ i a⁻¹ = ρ k a⁻¹
        rw [map_inv, map_inv, ha] }
  have hsub : Subgroup.closure (Set.range s) ≤ equalizer := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨j, rfl⟩
    exact congrFun h j
  have hclosed : IsClosed {x : G | ρ i x = ρ k x} :=
    isClosed_eq (hc i) (hc k)
  apply MonoidHom.ext
  intro x
  exact closure_minimal (show (Subgroup.closure (Set.range s) : Set G) ⊆
    {x : G | ρ i x = ρ k x} from fun _ hx => hsub hx) hclosed (hd x)

theorem factorial_bound (s : Fin r → G)
    (hd : Dense (Subgroup.closure (Set.range s) : Set G))
    (S : Set (Subgroup G)) (base : Fin m)
    (ρ : S → G →* Equiv.Perm (Fin m))
    (hc : ∀ i, Continuous (ρ i))
    (hs : ∀ i : S, ∀ x : G, x ∈ i.val ↔ ρ i x base = base) :
    S.Finite ∧ Nat.card S ≤ (Nat.factorial m) ^ r := by
  classical
  have hi : Function.Injective ρ := by
    intro i k h
    apply Subtype.ext
    ext x
    rw [hs i x, hs k x, h]
  have hinj := generator_injective s hd ρ hc hi
  letI : Finite S := Finite.of_injective _ hinj
  letI : Fintype S := Fintype.ofFinite S
  refine ⟨Set.toFinite S, ?_⟩
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hinj

end Q473Plus.Audit.K12

