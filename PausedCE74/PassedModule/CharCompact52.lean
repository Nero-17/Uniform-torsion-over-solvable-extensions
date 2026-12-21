import CharDerived51
import NearbyRestrict51
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix
open Q473Plus.Lie Q473Plus.Lie.Grid.Model
open scoped commutatorElement

theorem character_marked_compact52 {p m d g t k : ℕ} [Fact p.Prime]
    {R H : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (bZ : Module.Basis (Fin (2*g)) ℤ H)
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*m) d, ∃ u ≤ rankCap,
      ∃ E : Coordinates (1 : productOrder j) u, regularCoefficients E ∈ catalog u)
    (estimate : ∀ u ≤ rankCap, ∀ s, EuclideanVolumeEstimate u s)
    (U : Subgroup (GeneralLinearGroup (Fin (2*g)) ℤ_[p])) {G : Type*} [Group G] [TopologicalSpace G]
    (τ : G →* (Mat (2*g) p)ˣ) (hc : Continuous τ) (B : Subgroup G)
    (hB : IsCompact (B : Set G)) (image : B.map τ = U)
    (central : ∀ b ∈ B, ∀ s : Fin (Module.finrank ℤ R),
      Commute (τ b).val ((matrixAction ρ bZ.equivFun (Module.finBasis ℤ R s)).map
        (Int.castRingHom ℤ_[p])))
    (D : ℕ → Subgroup (Mat (2*g) p)ˣ) (d0 : D 0 = U)
    (ds : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup (Mat (2*g) p)ˣ).topologicalClosure)
    (ht : t ≤ m)
    (quot : ∀ r : ℕ, 0 < r → r ≤ 2*g → letI := padicBlockAction p (Fin (2*g)) (GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
      ∀ S : Set ↥(padicLattice p (Fin r × Fin (2*g))),
        (∃ V : AddSubgroup (Fin r × Fin (2*g) → ZMod (p ^ k)),
          ∀ x, padicReduction p (Fin r × Fin (2*g)) k x ∈ V ↔ x ∈ S) →
        (∀ z ∈ U, Set.MapsTo (z • ·) S S) →
        ∃ j : ProductEntry (2*m) d, ActualQuotient j.variety ρ bZ.equivFun S k t)
    (W : Subgroup (Mat (2*g) p)ˣ) (hn : 0 < k)
    (same : U.map (Units.map ((PadicInt.toZModPow (p := p) k).mapMatrix
      (m := Fin (2*g))).toMonoidHom) = W.map (Units.map
        ((PadicInt.toZModPow (p := p) k).mapMatrix (m := Fin (2*g))).toMonoidHom))
    (x : Fin (2*g) → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (line : ∀ u ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
      (u : Mat (2*g) p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
        (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x) :

    ∃ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L ∧ 0 < Module.finrank ℚ_[p] L ∧
      Module.finrank ℚ_[p] L ≤ 2*g ∧ ∃ O : LocalIntegers p L,
        ∃ (u : Fin (2*g) → O.V) (i : Fin (2*g)), u i = 1 ∧
          (∀ a : W, ∃ c : O.V,
            (a.val : Mat (2*g) p).map (algebraMap ℤ_[p] O.V) *ᵥ u = c • u) ∧
          ∃ N : AddSubgroup (Fin (Module.finrank ℚ_[p] L) → Fin (2*g) → ZMod (p^k)),
            (∀ y, y ∈ N ↔ ∃ a : O.V, (fun j l =>
              PadicInt.toZModPow (p := p) k (O.basis.equivFun (a * u l) j)) = y) ∧
            (∀ b ∈ U, ∀ y ∈ N,
              (fun j => b.val.map (PadicInt.toZModPow (p := p) k) *ᵥ y j) ∈ N) ∧
            (∀ h : ℕ,
              ∀ z ∈ D h, ∀ v ∈ nearbyPreimage11 N,
                (fun a => z.val *ᵥ v a) ∈ nearbyPreimage11 N) ∧
            ∃ j : ProductEntry (2*m) d,
        ActualQuotient j.variety ρ bZ.equivFun (curriedLattice p (nearbyPreimage11 N)) k t ∧
        ∃ (π t' α : Module.End ℤ_[p] (Fin (Module.finrank ℚ_[p] L) × Fin (2*g) → ℤ_[p]))
          (c : Fin (Module.finrank ℚ_[p] L) → Fin (Module.finrank ℚ_[p] L) → Fin (Module.finrank ℤ R) → ℤ_[p]),
          (∀ x, t' (π x) = (p : ℤ_[p])^k • x) ∧
          (∀ y, π (t' y) = (p : ℤ_[p])^k • y) ∧
          (LinearMap.ker (torsionReduction (p^k) π)).comap
            (multipleLattice ℤ_[p] (Fin (Module.finrank ℚ_[p] L) × Fin (2*g) → ℤ_[p]) (p^k)).mkQ = LinearMap.range t' ∧
          (∀ x, x ∈ LinearMap.range t' ↔ Function.curry x ∈ nearbyPreimage11 N) ∧
          (∀ x, integralBlockAction (fun s => matrixAction ρ bZ.equivFun (Module.finBasis ℤ R s))
            (RingHom.id ℤ_[p]) c x = t' (α x)) ∧
          (∀ a : Fin (Module.finrank ℚ_[p] L) → ZMod (p^k), ∃ v ∈ LinearMap.range t',
            ∀ j, PadicInt.toZModPow (p := p) k (v (j,i)) = a j) ∧
          (∀ a : Fin (Module.finrank ℚ_[p] L) → ℤ_[p], ∃ v ∈ LinearMap.range t',
            ∀ j, v (j,i) = a j) ∧
          (∀ h : ℕ, ∀ z ∈ D h,
            (∀ s : Fin (Module.finrank ℤ R), Commute z.val
              ((matrixAction ρ bZ.equivFun (Module.finBasis ℤ R s)).map (Int.castRingHom ℤ_[p]))) ∧
            ∀ x : Fin (Module.finrank ℚ_[p] L) × Fin (2*g) → ℤ_[p],
              padicLatticeEquiv p (Fin (Module.finrank ℚ_[p] L) × Fin (2*g))
                (Function.uncurry (fun a => z.val *ᵥ act (nearbyBlocks12
                  (fun s => matrixAction ρ bZ.equivFun (Module.finBasis ℤ R s)) c)
                  (Function.curry x) a)) ∈ curriedLattice p (nearbyPreimage11 N)) ∧
          ∀ {V : Type} [CommRing V] [IsDomain V] (φ : O.V →+* V),
            (p : V) ≠ 0 → (∀ a b : O.V, a ∣ b ∨ b ∣ a) →
            (∀ a : O.V, IsUnit (φ a) → IsUnit a) →
            (∀ y, along (φ.comp (algebraMap ℤ_[p] O.V)) (fun j => φ (O.basis j))
              ((p : V)^k) (fun l => φ (u l))
              (Function.curry (integralBlockAction
                (fun s => matrixAction ρ bZ.equivFun (Module.finBasis ℤ R s))
                (RingHom.id ℤ_[p]) c y))) ∧
            (∀ l, flat (φ.comp (algebraMap ℤ_[p] O.V)) (fun j => φ (O.basis j))
              (fun j a => O.basis.equivFun (u a) j) l = φ (u l)) := by
  have hU : IsCompact (U : Set (Mat (2*g) p)ˣ) := by
    rw [← image]
    exact hB.image hc
  obtain ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,restrict,j,hj,π,t',α,c,left,right,ker,mark,comp,proj,full,rest⟩ :=
    character_marked_derived51 ρ bZ comparison ss rankCap catalog coverage estimate
      U hU D d0 ds ht quot W hn same x hx line
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,restrict,j,hj,π,t',α,c,left,right,ker,mark,
    comp,proj,full,?_,rest⟩
  intro h z hz
  constructor
  · have hzu := closed_derived_inside51 U hU.isClosed D d0 ds h hz
    rw [← image] at hzu
    obtain ⟨b,hb,rfl⟩ := hzu
    exact central b hb
  · exact nearby_restrict_image51 (fun s => matrixAction ρ bZ.equivFun (Module.finBasis ℤ R s))
      c N (D h) (restrict h) t' α mark comp z hz

#print axioms character_marked_compact52
end Q473Plus.Effect.RankTables
