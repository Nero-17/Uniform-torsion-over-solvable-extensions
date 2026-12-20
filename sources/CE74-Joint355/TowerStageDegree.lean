import Q473Plus.Cad.StageIndex

open Set Filter
namespace Q473Plus.Cad

variable {G : Type} [Group G]

theorem stage_degree_card (T : ℕ → Subgroup G) (anti : Antitone T)
    (b n : ℕ) (hn : b ≤ n)
    [Fintype ((T b) ⧸ (T n).comap (T b).subtype)] :
    (T n).index = Fintype.card ((T b) ⧸ (T n).comap (T b).subtype) * (T b).index := by
  calc
    _ = (T n).relIndex (T b) * (T b).index :=
      (Subgroup.relIndex_mul_index (anti hn)).symm
    _ = _ := by
      change Nat.card ((T b) ⧸ (T n).comap (T b).subtype) * _ = _
      rw [Nat.card_eq_fintype_card]

theorem stage_degree_data (T : ℕ → Subgroup G) (anti : Antitone T)
    (H : Subgroup G) (eq : (⋂ i, (T i : Set G)) = (H : Set G)) (b : ℕ)
    [∀ n, Fintype ((T b) ⧸ (T n).comap (T b).subtype)] :
    Antitone (fun n => (T n).comap (T b).subtype) ∧
    (⋂ n, ((T n).comap (T b).subtype : Set (T b))) =
      (H.comap (T b).subtype : Set (T b)) ∧
    (∀ᶠ n in atTop, (T n).index =
      Fintype.card ((T b) ⧸ (T n).comap (T b).subtype) * (T b).index) := by
  refine ⟨fun _ _ h _ hx => anti h hx, ?_, ?_⟩
  · ext x
    change (x ∈ ⋂ n, ((T n).comap (T b).subtype : Set (T b))) ↔ x.val ∈ (H : Set G)
    rw [← eq, mem_iInter, mem_iInter]
    rfl
  · filter_upwards [eventually_ge_atTop b] with n hn
    exact stage_degree_card T anti b n hn

theorem tail_degree_data (T : ℕ → Subgroup G) (anti : Antitone T)
    (H : Subgroup G) (eq : (⋂ i, (T i : Set G)) = (H : Set G)) (b : ℕ)
    [∀ n, Fintype ((T b) ⧸ (T (b+n)).comap (T b).subtype)] :
    Antitone (fun n => (T (b+n)).comap (T b).subtype) ∧
    (⋂ n, ((T (b+n)).comap (T b).subtype : Set (T b))) =
      (H.comap (T b).subtype : Set (T b)) ∧
    (∀ᶠ n in atTop, (T (b+n)).index =
      Fintype.card ((T b) ⧸ (T (b+n)).comap (T b).subtype) * (T b).index) := by
  exact ⟨fun _ _ h _ hx => anti (Nat.add_le_add_left h b) hx,
    tail_intersection T anti H eq b,
    Eventually.of_forall fun n => stage_degree_card T anti b (b+n) (Nat.le_add_right b n)⟩

end Q473Plus.Cad
