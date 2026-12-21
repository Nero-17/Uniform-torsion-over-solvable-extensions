import DerivedDetect66
import CompactCover66
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology Q473Plus.Effect.RankTables
open scoped commutatorElement

theorem fixed_map_iff67 {G M : Type*} [Group G] [Group M]
    (τ : G →* M) (H : Subgroup G) (P : M → Prop) :
    (∀ a : H.map τ, P a.val) ↔ ∀ b : H, P (τ b.val) := by
  constructor
  · intro h b
    exact h ⟨τ b.val,b.val,b.property,rfl⟩
  · intro h a
    obtain ⟨b,hb,he⟩ := a.property
    rw [← he]
    exact h ⟨b,hb⟩

variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem compact_detect67 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (hc : Continuous τ) (B : Subgroup G) (hB : IsClosed (B : Set G))
    (U : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (image : B.map τ = U)
    (D : ℕ → Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (A : ℕ → Subgroup G)
    (d0 : D 0 = U) (a0 : A 0 = B)
    (ds : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ).topologicalClosure)
    (step : ∀ n, A (n+1) = (⁅A n, A n⁆ : Subgroup G).topologicalClosure)
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (start : ∀ X ∈ L, ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ U) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m))
    (h : ℕ) (deep : ∀ X ∈ L, ∃ m : ℕ,
      (p : ℤ_[p]) ^ m • X ∈ Submodule.span ℤ_[p] (bracketWords24 L h))
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (x : Fin d → ℤ_[p]) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup G, (A h).map τ ≤ H.map τ →
      ∀ k : ℕ, (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
        (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) →
        k < n := by
  have cover := compact_cover66 τ hc B hB U image D A d0 a0 ds step
    (Set.univ : Set (Fin d → ℤ_[p])) (fun z v => z.val *ᵥ v)
    (fun _ _ _ _ => Set.mem_univ _)
  have mono : ∀ n, (⁅D n, D n⁆ : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) ≤ D (n+1) := by
    intro n
    rw [ds]
    exact Subgroup.le_topologicalClosure _
  obtain ⟨n,hn,bound⟩ := derived_detect66 (MonoidHom.id _) D mono L
    (by simpa only [Subgroup.map_id, d0] using start) h deep none x hx
  refine ⟨n,hn,?_⟩
  intro H incl k fixed
  have sub : D h ≤ H.map τ := by
    intro z hz
    obtain ⟨b,hb,_,he,_⟩ := (cover.2 h).2.1 z hz
    exact incl ⟨b,hb,he⟩
  exact bound (H.map τ) (by simpa only [Subgroup.map_id] using sub) k
    ((fixed_map_iff67 τ H (fun z => z.val.map (PadicInt.toZModPow k) *ᵥ
      (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j)))).2 fixed)

#print axioms compact_detect67
end Q473Plus.Lie.Grid.Model
