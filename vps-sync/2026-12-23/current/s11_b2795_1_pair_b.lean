import Mathlib

namespace Q473.Frattini2795

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Maximal proper open subgroups relative to an open subgroup N. -/
def maximalOpen (N M : Subgroup G) : Prop :=
  IsOpen (M : Set G) ∧ M < N ∧
    ∀ L : Subgroup G, IsOpen (L : Set G) → M ≤ L → L < N → L = M

def phi (N : Subgroup G) : Subgroup G :=
  N ⊓ sInf {M : Subgroup G | maximalOpen N M}

/-- The closed subgroup separation property and openness of the Frattini
subgroup are supplied by the finitely generated pro-p interface. -/
theorem isolate {Q : Type*} [Group Q] (q : G →* Q)
    (H N K : Subgroup G) (hN : N ≤ H) (hclosed : IsClosed (N : Set G))
    (sep : ∀ L : Subgroup G, IsClosed (L : Set G) → L < N →
      ∃ M, maximalOpen N M ∧ L ≤ M)
    (small : q.ker ≤ phi N) (hK : IsClosed (K : Set G))
    (same : K.map q = H.map q) : K = H := by
  have diff : ∀ x y : G, q y = q x → y⁻¹ * x ∈ phi N := by
    intro x y e
    apply small
    change q (y⁻¹ * x) = 1
    rw [map_mul, map_inv, e, inv_mul_cancel]
  have liftH : ∀ x ∈ H, ∃ y ∈ K, y⁻¹ * x ∈ phi N := by
    intro x hx
    have hx' : q x ∈ K.map q := by
      rw [same]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := hx'
    exact ⟨y, hy, diff x y e⟩
  have inside : N ≤ K := by
    by_contra hn
    have lt : K ⊓ N < N :=
      lt_of_le_not_ge inf_le_right (fun h => hn (le_trans h inf_le_left))
    obtain ⟨M, hm, sub⟩ := sep (K ⊓ N) (hK.inter hclosed) lt
    apply hm.2.1.not_ge
    intro x hx
    obtain ⟨y, hy, hd⟩ := liftH x (hN hx)
    have hyn : y ∈ N := by
      have aux := N.mul_mem hx (N.inv_mem hd.1)
      simpa [mul_assoc] using aux
    have havele : phi N ≤ M := le_trans inf_le_right (sInf_le (show M ∈
      {L : Subgroup G | maximalOpen N L} from hm))
    simpa only [mul_inv_cancel_left] using M.mul_mem (sub ⟨hy, hyn⟩) (havele hd)
  apply le_antisymm
  · intro x hx
    have hx' : q x ∈ H.map q := by
      rw [← same]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := hx'
    simpa only [mul_inv_cancel_left] using H.mul_mem hy (hN (diff x y e).1)
  · intro x hx
    obtain ⟨y, hy, hd⟩ := liftH x hx
    simpa only [mul_inv_cancel_left] using K.mul_mem hy (inside hd.1)

/-- Select a congruence neighbourhood isolating an open point. The predicate
fgProP is the ambient finitely generated pro-p predicate. -/
theorem openPoint {I : Type*} {Q : I → Type*} [∀ i, Group (Q i)]
    (q : ∀ i, G →* Q i)
    (basis : ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ i, (q i).ker ≤ U)
    (fgProP : Subgroup G → Prop)
    (localStructure : ∀ U : Subgroup G, IsOpen (U : Set G) →
      ∃ N : Subgroup G, N ≤ U ∧ N.Normal ∧ IsOpen (N : Set G) ∧ fgProP N)
    (facts : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → fgProP N →
      IsClosed (N : Set G) ∧ IsOpen (phi N : Set G) ∧
      ∀ L : Subgroup G, IsClosed (L : Set G) → L < N →
        ∃ M, maximalOpen N M ∧ L ≤ M)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ i, ∀ K : Subgroup G, IsClosed (K : Set G) →
      K.map (q i) = H.map (q i) → K = H := by
  obtain ⟨N, hN, normal, op, fg⟩ := localStructure H hH
  obtain ⟨cl, opPhi, sep⟩ := facts N normal op fg
  obtain ⟨i, small⟩ := basis (phi N) opPhi
  exact ⟨i, fun K => isolate (q i) H N K hN cl sep small⟩

end Q473.Frattini2795
