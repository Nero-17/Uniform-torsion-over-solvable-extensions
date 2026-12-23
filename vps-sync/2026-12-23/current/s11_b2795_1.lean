import Mathlib

namespace Q473.B2795A

variable {I : Type*} [SemilatticeSup I] [OrderBot I]
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {Q : I → Type*} [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    [∀ i, TopologicalSpace (Q i)] [∀ i, DiscreteTopology (Q i)]

def systems (r : ∀ i j : I, i ≤ j → Q j →* Q i) :
    Set (∀ i, Subgroup (Q i)) :=
  {S | ∀ i j (h : i ≤ j), (S j).map (r i j h) = S i}

theorem compact_systems [∀ i, TopologicalSpace (Subgroup (Q i))]
    [∀ i, DiscreteTopology (Subgroup (Q i))]
    (r : ∀ i j : I, i ≤ j → Q j →* Q i) :
    IsCompact (systems r) := by
  haveI : ∀ i, Finite (Subgroup (Q i)) := fun i =>
    Finite.of_injective (fun H : Subgroup (Q i) => (H : Set (Q i)))
      (fun _ _ h => SetLike.coe_injective h)
  haveI : ∀ i, CompactSpace (Subgroup (Q i)) := fun i =>
    ⟨Set.finite_univ.isCompact⟩
  apply IsClosed.isCompact
  unfold systems
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => ?_
  exact isClosed_eq
    ((continuous_of_discreteTopology (f := fun H : Subgroup (Q j) =>
      H.map (r i j h))).comp (continuous_apply j)) (continuous_apply i)

theorem correspondence (p : ∀ i, G →* Q i)
    (r : ∀ i j : I, i ≤ j → Q j →* Q i)
    (surj : ∀ i, Function.Surjective (p i))
    (cont : ∀ i, Continuous (p i))
    (comm : ∀ i j (h : i ≤ j) x, r i j h (p j x) = p i x)
    (basis : ∀ U : Set G, IsOpen U → ∀ x ∈ U, ∃ i, ∀ y, p i y = p i x → y ∈ U) :
    Set.BijOn (fun H : Subgroup G => fun i => H.map (p i))
      {H | IsClosed (H : Set G)} (systems r) := by
  classical
  have sep : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∀ x : G, (∀ i, p i x ∈ H.map (p i)) → x ∈ H := by
    intro H hc x hx
    by_contra hn
    obtain ⟨i, hi⟩ := basis _ hc.isOpen_compl x hn
    obtain ⟨y, hy, he⟩ := hx i
    exact hi y he hy
  refine ⟨?_, ?_, ?_⟩
  · intro H _ i j h
    change (H.map (p j)).map (r i j h) = H.map (p i)
    rw [Subgroup.map_map]
    exact congrArg (fun f => H.map f) (MonoidHom.ext (comm i j h))
  · intro H hc K kc e
    apply le_antisymm
    · intro x hx
      apply sep K kc x
      intro i
      have eq : H.map (p i) = K.map (p i) := congrFun e i
      rw [← eq]
      exact ⟨x, hx, rfl⟩
    · intro x hx
      apply sep H hc x
      intro i
      have eq : H.map (p i) = K.map (p i) := congrFun e i
      rw [eq]
      exact ⟨x, hx, rfl⟩
  · intro S hs
    let H : Subgroup G := ⨅ i, (S i).comap (p i)
    have mem : ∀ x : G, x ∈ H ↔ ∀ i, p i x ∈ S i := by
      intro x
      simp [H, Subgroup.mem_iInf]
    have cl : ∀ i, IsClosed {x : G | p i x ∈ S i} := fun i =>
      (Set.toFinite (S i : Set (Q i))).isClosed.preimage (cont i)
    refine ⟨H, ?_, ?_⟩
    · change IsClosed (H : Set G)
      have he : (H : Set G) = ⋂ i, {x : G | p i x ∈ S i} := by
        ext x
        rw [Set.mem_iInter]
        exact mem x
      rw [he]
      exact isClosed_iInter cl
    · funext i
      change H.map (p i) = S i
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact (mem x).mp hx i
      · intro a ha
        let F : Set G := {x | p i x = a}
        have cf : IsCompact F := (isClosed_eq (cont i) continuous_const).isCompact
        by_contra hn
        let U : I → Set G := fun j => {x | p j x ∈ S j}ᶜ
        have cov : F ⊆ ⋃ j, U j := by
          intro x hx
          by_contra h
          apply hn
          refine ⟨x, (mem x).mpr ?_, hx⟩
          intro j
          by_contra hj
          exact h (Set.mem_iUnion.mpr ⟨j, hj⟩)
        obtain ⟨t, ht⟩ := cf.elim_finite_subcover U (fun j => (cl j).isOpen_compl) cov
        let k := i ⊔ t.sup id
        have hik : i ≤ k := le_sup_left
        have ha' : a ∈ (S k).map (r i k hik) := by
          rw [hs i k hik]
          exact ha
        obtain ⟨b, hb, eb⟩ := ha'
        obtain ⟨x, ex⟩ := surj k b
        have hx : x ∈ F := by
          change p i x = a
          rw [← comm i k hik x, ex, eb]
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht hx)
        obtain ⟨hj', hbad⟩ := Set.mem_iUnion.mp hj
        have hjk : j ≤ k := le_trans (Finset.le_sup (f := id) hj') le_sup_right
        apply hbad
        change p j x ∈ S j
        rw [← hs j k hjk]
        exact ⟨b, hb, by rw [← ex, comm j k hjk x]⟩

end Q473.B2795A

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

namespace Q473.Congruence2795
open B2795A Frattini2795

theorem closedSubgroups {I : Type*} [SemilatticeSup I] [OrderBot I]
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {Q : I → Type*} [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    [∀ i, TopologicalSpace (Q i)] [∀ i, DiscreteTopology (Q i)]
    [∀ i, TopologicalSpace (Subgroup (Q i))]
    [∀ i, DiscreteTopology (Subgroup (Q i))]
    (p : ∀ i, G →* Q i) (r : ∀ i j : I, i ≤ j → Q j →* Q i)
    (surj : ∀ i, Function.Surjective (p i))
    (cont : ∀ i, Continuous (p i))
    (comm : ∀ i j (h : i ≤ j) x, r i j h (p j x) = p i x)
    (basis : ∀ U : Set G, IsOpen U → ∀ x ∈ U, ∃ i, ∀ y, p i y = p i x → y ∈ U)
    (fgProP : Subgroup G → Prop)
    (localStructure : ∀ U : Subgroup G, IsOpen (U : Set G) →
      ∃ N : Subgroup G, N ≤ U ∧ N.Normal ∧ IsOpen (N : Set G) ∧ fgProP N)
    (facts : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → fgProP N →
      IsClosed (N : Set G) ∧ IsOpen (phi N : Set G) ∧
      ∀ L : Subgroup G, IsClosed (L : Set G) → L < N →
        ∃ M, maximalOpen N M ∧ L ≤ M) :
    IsCompact (systems r) ∧
    Set.BijOn (fun H : Subgroup G => fun i => H.map (p i))
      {H | IsClosed (H : Set G)} (systems r) ∧
    ∀ H : Subgroup G, IsOpen (H : Set G) →
      ∃ i, ∀ K : Subgroup G, IsClosed (K : Set G) →
        K.map (p i) = H.map (p i) → K = H := by
  have cofinal : ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ i, (p i).ker ≤ U := by
    intro U hu
    obtain ⟨i, hi⟩ := basis U hu 1 U.one_mem
    refine ⟨i, fun y hy => hi y ?_⟩
    rw [map_one]
    exact hy
  exact ⟨compact_systems r, correspondence p r surj cont comm basis,
    openPoint p cofinal fgProP localStructure facts⟩

end Q473.Congruence2795
#print axioms Q473.Congruence2795.closedSubgroups
