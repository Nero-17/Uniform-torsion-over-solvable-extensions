import s11_b2911_1_pair_a
import s11_b2911_1_pair_b
import s11_b2911_congruence_basis

namespace Q473.CE74.Index2911
open Filter Q473.CE74.Congruence2911

theorem delta_threshold {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ρ : G →* (Matrix ι ι ℤ_[p])ˣ) (faithful : Function.Injective ρ)
    (hc : ∀ i j, Continuous (fun x => (ρ x).val i j))
    (H Δ : Subgroup G) (closed : IsClosed (H : Set G)) (hi : H.index = 0)
    (factor : ∀ g : G, ∃ h ∈ H, ∃ d ∈ Δ, h * d = g) :
    (∀ j : ℕ, IsOpen (((H ⊔ level ρ j).comap Δ.subtype) : Set Δ) ∧
      ((H ⊔ level ρ j).comap Δ.subtype).index = (H ⊔ level ρ j).index) ∧
    ∀ C : ℕ, ∀ᶠ j in atTop, C < ((H ⊔ level ρ j).comap Δ.subtype).index := by
  obtain ⟨ho, hd, hb⟩ := Q473.CE74.Congruence2911.basis ρ faithful hc
  have he (j : ℕ) : ((H ⊔ level ρ j).comap Δ.subtype).index = (H ⊔ level ρ j).index :=
    Nat.card_congr (levelCosetEquiv H Δ (level ρ j) factor)
  constructor
  · intro j
    refine ⟨?_, he j⟩
    have hop : IsOpen ((H ⊔ level ρ j : Subgroup G) : Set G) :=
      Subgroup.isOpen_mono le_sup_right (ho j)
    exact hop.preimage (continuous_subtype_val : Continuous (fun x : Δ => (x : G)))
  · intro C
    have ht := level_index_tendsto H closed hi (level ρ) ho hd hb
    filter_upwards [ht.eventually (eventually_gt_atTop C)] with j hj
    rw [he j]
    exact hj

end Q473.CE74.Index2911
