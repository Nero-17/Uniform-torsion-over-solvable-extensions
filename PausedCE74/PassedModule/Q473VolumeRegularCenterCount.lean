import Q473VolumeAtlasDiscOrbits
open Filter Topology
namespace Q473Plus.Cad
private theorem volume_quotient_return {G : Type} [Group G] (N : Subgroup G)
    [N.Normal] (γ : G) (x : G ⧸ N) (k : ℕ) :
    ((MulAction.toPermHom G (G ⧸ N) γ) ^ k) x = x ↔
      (QuotientGroup.mk' N γ) ^ k = 1 := by
  rw [← map_pow, ← map_pow]
  have mul : (γ ^ k) • x = QuotientGroup.mk' N (γ ^ k) * x := by
    induction x using QuotientGroup.induction_on with
    | _ y => rfl
  change (γ ^ k) • x = x ↔ _
  rw [mul]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul x).symm)
  · intro h
    rw [h, one_mul]

theorem volume_regular_center_count {G C : Type} [Group G] [Fintype C]
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] (γ : G)
    (e deg : C → ℕ) [∀ c, NeZero (e c)]
    (atlas : Vol473DiscAtlas (MulAction.toPermHom G (G ⧸ N) γ) e deg) :
    (∀ c, 0 < deg c → e c = orderOf (QuotientGroup.mk' N γ)) ∧
    N.index = orderOf (QuotientGroup.mk' N γ) * ∑ c, deg c ∧
    N.index / orderOf (QuotientGroup.mk' N γ) = ∑ c, deg c := by
  obtain ⟨b, a, label, u, ζ, primitive, joint, origin, punctured, stable, rotate, fiber⟩ :=
    atlas.data
  obtain ⟨ret, first, _⟩ := CEVolume.discRotationData (MulAction.toPermHom G (G ⧸ N) γ) e deg a label u ζ
    primitive joint origin punctured stable rotate
  have size := CEVolume.discRotationCard (MulAction.toPermHom G (G ⧸ N) γ) e deg a label u ζ primitive joint origin
    punctured stable rotate (fun _ => b) fiber
  have pos := orderOf_pos (QuotientGroup.mk' N γ)
  have same (c : C) (hc : 0 < deg c) : e c = orderOf (QuotientGroup.mk' N γ) := by
    let k : Fin (deg c) := ⟨0,hc⟩
    have eq := (volume_quotient_return N γ (a c k) (e c)).mp (ret c k)
    refine le_antisymm (le_of_not_gt ?_) (Nat.le_of_dvd (NeZero.pos _)
      (orderOf_dvd_iff_pow_eq_one.mpr eq))
    intro lt
    exact first c k _ pos lt ((volume_quotient_return N γ (a c k) _).mpr
      (pow_orderOf_eq_one _))
  have count : N.index = orderOf (QuotientGroup.mk' N γ) * ∑ c, deg c := by
    change Nat.card (G ⧸ N) = _
    rw [Nat.card_eq_fintype_card, ← size, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : deg c = 0
    · simp [h]
    · rw [same c (Nat.pos_of_ne_zero h)]
  exact ⟨same, count, by rw [count, Nat.mul_div_cancel_left _ pos]⟩
#print axioms volume_regular_center_count
end Q473Plus.Cad
