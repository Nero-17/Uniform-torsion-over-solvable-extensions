import P01
import P12

namespace Q473Plus.Audit.Q12
open Q473Plus.Audit.L12

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ]

theorem index_pullback {m : ℕ} (f : Γ →* G) (hf : Continuous f)
    (H : Subgroup G) (ho : IsOpen (H : Set G)) (e : (G ⧸ H) ≃ Fin m) :
    (H.comap f).FiniteIndex ∧ (H.comap f).index ≤ m := by
  classical
  letI : TopologicalSpace (Equiv.Perm (Fin m)) := ⊥
  let ρ := (cosetRep H e).comp f
  let a := e (QuotientGroup.mk (1 : G))
  let orbit : Γ → Fin m := fun x => ρ x a
  let t := Finset.univ.image (Function.invFun orbit)
  have cover : ∀ x : Γ, ∃ g ∈ t, g⁻¹ * x ∈ H.comap f := by
    intro x
    let g := Function.invFun orbit (orbit x)
    refine ⟨g, Finset.mem_image.mpr ⟨orbit x, Finset.mem_univ _, rfl⟩, ?_⟩
    apply ((P12.pullback_coset f hf H ho e).2 _).2
    have h : ρ g a = ρ x a := by
      change orbit (Function.invFun orbit (orbit x)) = orbit x
      exact Function.invFun_eq (f := orbit) ⟨x, rfl⟩
    change ρ (g⁻¹ * x) a = a
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← h]
    exact Equiv.symm_apply_apply (ρ g) a
  have hi := P01.index_of_cover (H.comap f) t cover
  refine ⟨hi.1, hi.2.trans ?_⟩
  exact Finset.card_image_le.trans (by simp)

theorem pullback_range [IsTopologicalGroup Γ] {r : ℕ} (s : Fin r → Γ)
    (hd : Dense (Subgroup.closure (Set.range s) : Set Γ))
    {P : Type*} (f : P → Γ →* G) (hf : ∀ i, Continuous (f i))
    (H : P → Subgroup G) (ho : ∀ i, IsOpen (H i : Set G))
    (m : P → ℕ) (e : ∀ i, (G ⧸ H i) ≃ Fin (m i))
    (B : ℕ) (hb : ∀ i, m i ≤ B) :
    (Set.range (fun i => (H i).comap (f i))).Finite ∧
    Nat.card (Set.range (fun i => (H i).comap (f i))) ≤
      ∑ j : Fin B, (j.val.succ.factorial)^r :=
  M12.specialisation_range s hd (fun i => (H i).comap (f i))
    (fun i => (ho i).preimage (hf i))
    (fun i => (index_pullback (f i) (hf i) (H i) (ho i) (e i)).1) B
    (fun i => (index_pullback (f i) (hf i) (H i) (ho i) (e i)).2.trans (hb i))

end Q473Plus.Audit.Q12

