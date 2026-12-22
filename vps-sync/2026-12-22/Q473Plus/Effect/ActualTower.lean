import Q473Plus.Effect.Endpoints
import Q473Plus.RigidityField
noncomputable section
namespace Q473Plus
open Q473.ModelBridge Q473.CountBridge Q473.Height Q473.DepthBridge Q473.Division
open Q473.Main Q473.Fields Q473.Variety Q473.PrimeBridge Exact
variable {g d : ℕ}


theorem filtered_on_support {g d : ℕ} (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ (i : Member g d) p, Nat.Prime p → p ∉ S →
      ∀ y : SolTorsion i.variety, p • y = 0 → y = 0)
    (localFinite : ∀ p : ℕ, p ∈ S → p.Prime → ∃ c : ℕ, ∃ f : Member g d → Fin c,
      ∀ i j, f i = f j → Nonempty (FilteredEquiv
        (primaryLayers id (layers i.variety) p)
        (primaryLayers id (layers j.variety) p))) :
    FilteredFiniteness g d := by
  classical
  choose c f matchLocal using fun p : ↥S => localFinite p p.property (hp p p.property)
  let val : ↥S → ℕ := Subtype.val
  refine finiteFilteredRepresentatives (fun i : Member g d => layers i.variety)
    (fun i => primaryLayers val (layers i.variety)) ?_
    (D := fun p => Fin (c p)) (fun i p => f p i) (fun i j p => matchLocal p i j)
  intro i
  refine ⟨decompose val (fun p => hp p p.property) Subtype.val_injective ?_ ?_
    (layers i.variety)⟩
  · intro x
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  · rintro p hprime ⟨y, hy, hne⟩
    have hmem : p ∈ S := by
      by_contra hnot
      exact hne (hs i p hprime hnot y hy)
    exact ⟨⟨p,hmem⟩,rfl⟩

theorem rigidity_on_support (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ (i : Member g d) p, Nat.Prime p → p ∉ S →
      ∀ y : SolTorsion i.variety, p • y = 0 → y = 0)
    (cards : ∀ h, CardinalityClaim g d h)
    (images : ∀ p : ℕ, p ∈ S → ∀ [hp : Fact p.Prime], IntegralTypes g d p) :
    FilteredFiniteness g d := by
  apply filtered_on_support S hp hs
  intro p pm hp
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨N,hN,dN,coord,c,f,same⟩ := images p pm
  refine ⟨c,f,fun i j h => ?_⟩
  obtain ⟨a,e,he⟩ := same i j h
  have fin : ∀ (z : Member g d) h, Finite (torsionOver z.variety (solvableLayer z.K h)) := by
    intro z n
    obtain ⟨_,bound⟩ := cards n
    exact (bound z.K z.variety z.dimension z.degree z.nonCM).1
  have := fin i
  have := fin j
  apply localFromDivision i.variety j.variety p
  intro n hn
  exact ⟨((divisionToMatrix i.variety (coord i) n hn).trans
    (conjugateFiltration a e he n)).trans
      (divisionToMatrix j.variety (coord j) n hn).symm⟩

theorem actualTowerRigidity {g d : ℕ} (analytic : GeometricUniformisation)
    (cards : 0 < g → 0 < d → ∀ h, CardinalityClaim g d h)
    (data : 0 < g → 0 < d → ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      (∀ (i : Member g d) p, Nat.Prime p → p ∉ S →
        ∀ y : SolTorsion i.variety, p • y = 0 → y = 0) ∧
      (∀ p : ℕ, p ∈ S → ∀ [hp : Fact p.Prime], IntegralTypes g d p)) :
    ∃ s : Set (Member g d), s.Finite ∧ ∀ i : Member g d, ∃ j ∈ s,
      Nonempty (FilteredEquiv (fun h => (fieldLayerEmbedding i h).range)
        (fun h => (fieldLayerEmbedding j h).range)) := by
  apply rigidity_field_towers
  apply rigidity_all_dimensions analytic
  intro hg hd
  obtain ⟨S,hp,hs,image⟩ := data hg hd
  exact rigidity_on_support S hp hs (cards hg hd) image

#print axioms actualTowerRigidity
end Q473Plus
