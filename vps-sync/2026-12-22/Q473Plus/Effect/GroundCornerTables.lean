import Q473Plus.Effect.GroundProduct
import Q473Plus.Effect.CatalogTorsion
import Q473.DepthBridge.NaturalDescent
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport

theorem ground_fixed {K : Type} [Field K] [CharZero K] (A : AbelianVariety K) :
    groundOrder A = fixedEndRing A ⊥ := by
  ext f
  constructor
  · rintro ⟨u,rfl⟩
    exact u.asEnd.property
  · intro hf
    obtain ⟨u,hu⟩ := (naturalToFixed_bijective_iff A |>.mp (naturalToFixed_bijective A)).surjective ⟨f,hf⟩
    exact ⟨u,congrArg Subtype.val hu⟩

def tableSlice (T : Finset (Σ k, ProductTable k)) (n : ℕ) : Finset (ProductTable n) :=
  T.biUnion fun u => if h : u.1 = n then {h ▸ u.2} else ∅

theorem table_slice_mem {T : Finset (Σ k, ProductTable k)} {n : ℕ} {t : ProductTable n}
    (h : Sigma.mk n t ∈ T) : n ≤ T.sup Sigma.fst ∧ t ∈ tableSlice T n := by
  refine ⟨Finset.le_sup (f := Sigma.fst) h,Finset.mem_biUnion.mpr ⟨⟨n,t⟩,h,?_⟩⟩
  simp

theorem ground_corner_tables {a d rankCap : ℕ} (j : ProductEntry a d)
    (catalog : (s : ℕ) → Finset (ProductTable s))
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (Z : AbelianVariety j.K) (factor : GroundFactor j.variety Z)
    {k : ℕ} (D : Coordinates (1 : groundOrder Z) k) (hk : k ≤ rankCap)
    (mem : regularCoefficients D ∈ catalog k) (nondeg : (tableTrace (regularCoefficients D)).det ≠ 0) :
    ∃ n ≤ (cornerCatalog rankCap catalog).sup Sigma.fst, ∃ E : Coordinates (1 : productOrder j) n,
      regularCoefficients E ∈ tableSlice (cornerCatalog rankCap catalog) n := by
  obtain ⟨n,E,h⟩ := GroundFactor.catalog_cover D hk catalog mem nondeg (estimate k) factor
  obtain ⟨hn,hm⟩ := table_slice_mem h
  refine ⟨n,hn,?_⟩
  have equiv (U V : Subring (AddMonoid.End j.variety.Points)) (h : U = V) : Nonempty (↥U ≃+* ↥V) := by
    subst V
    exact ⟨RingEquiv.refl _⟩
  obtain ⟨e⟩ := equiv _ _ (ground_fixed j.variety).symm
  refine ⟨pullCoordinates e E,?_⟩
  rwa [pull_table]
end Q473Plus.Effect.RankTables
