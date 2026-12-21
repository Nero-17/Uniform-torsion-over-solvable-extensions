import NearbyMarkedCopyNative30
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Grid.Model Matrix
theorem nearby_integral_blocks_native32 {p m d r n t k : ℕ} [Fact p.Prime]
    {R H : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ))
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*m) d, ∃ u ≤ rankCap,
      ∃ E : Coordinates (1 : productOrder j) u, regularCoefficients E ∈ catalog u)
    (estimate : ∀ u ≤ rankCap, ∀ s, EuclideanVolumeEstimate u s)
    (U : Subgroup (GeneralLinearGroup (Fin n) ℤ_[p])) (ht : t ≤ m)
    (geom : letI := padicBlockAction p (Fin n) (GeneralLinearGroup (Fin n) ℤ_[p]) r
      ∀ L : AddSubgroup (Fin r × Fin n → ZMod (p ^ k)),
        (∀ z ∈ U, ∀ x, padicReduction p (Fin r × Fin n) k x ∈ L →
          padicReduction p (Fin r × Fin n) k (z • x) ∈ L) →
        ∃ j : ProductEntry (2*m) d, ActualQuotient j.variety ρ b
          {x | padicReduction p (Fin r × Fin n) k x ∈ L} k t)
    {O V : Type} [CommRing O] [Algebra ℤ_[p] O] [CommRing V] [IsDomain V]
    (φ : O →+* V) (hp : (p : V) ≠ 0)
    (total : ∀ a b : O, a ∣ b ∨ b ∣ a)
    (localUnit : ∀ a : O, IsUnit (φ a) → IsUnit a)
    (β : Module.Basis (Fin r) ℤ_[p] O)
    (w : Fin n → O) (i : Fin n) (hi : w i = 1)
    (W : Subgroup (GeneralLinearGroup (Fin n) ℤ_[p]))
    (inc : U.map (Units.map ((PadicInt.toZModPow (p := p) k).mapMatrix
      (m := Fin n)).toMonoidHom) ≤ W.map (Units.map
        ((PadicInt.toZModPow (p := p) k).mapMatrix (m := Fin n)).toMonoidHom))
    (eigen : ∀ u ∈ W, ∃ z : O, u.val.map (algebraMap ℤ_[p] O) *ᵥ w = z • w)
    (D : ℕ → Subgroup (GeneralLinearGroup (Fin n) ℤ_[p])) (sub : ∀ h, D h ≤ U)
    {B : Type} (μ D₀ : B → ℕ)
    (e : (Σ l, Fin (μ l) × Fin (D₀ l)) ≃ Fin n)
    (l : B) (a a' : Fin (μ l)) (u : Fin (D₀ l)) (different : a ≠ a')
    (row : i = e ⟨l,a,u⟩)
    (off : ∀ s q, l ≠ q → ∀ h v,
      matrixAction ρ b (Module.finBasis ℤ R s) i (e ⟨q,h,v⟩) = 0)
    (cross : ∀ s h, a ≠ h → ∀ v,
      matrixAction ρ b (Module.finBasis ℤ R s) i (e ⟨l,h,v⟩) = 0)
    (same : ∀ s v, matrixAction ρ b (Module.finBasis ℤ R s)
      (e ⟨l,a',u⟩) (e ⟨l,a',v⟩) =
      matrixAction ρ b (Module.finBasis ℤ R s) (e ⟨l,a,u⟩) (e ⟨l,a,v⟩)) :
    k ≤ 2 * Nat.log p (candidateBound rankCap m catalog) := by
  classical
  have nonunit : ¬ IsUnit (p : V) := by
    intro hu
    have huO : IsUnit (p : O) := localUnit (p : O) (by simpa using hu)
    have hiβ : Nonempty (Fin r) := by
      by_contra hn
      apply hp
      have he : (p : O) = 0 := by
        apply β.repr.injective
        apply Finsupp.ext
        intro j
        exact (hn ⟨j⟩).elim
      simpa using congrArg φ he
    obtain ⟨j⟩ := hiβ
    obtain ⟨x,hx⟩ := huO.dvd (β j)
    have he := congrArg (β.coord j) hx
    rw [← nsmul_eq_mul, map_nsmul] at he
    have one : (1 : ℤ_[p]) = (p : ℤ_[p]) * β.coord j x := by
      simpa [Module.Basis.coord_apply, Finsupp.single_apply, nsmul_eq_mul] using he
    have zero : (1 : ZMod p) = 0 := by
      simpa using congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) one
    exact one_ne_zero zero
  let A := fun s => matrixAction ρ b (Module.finBasis ℤ R s)
  have pick (z : Fin n) : ∃ y : Fin n, (∃ s, A s i z ≠ 0) →
      ∀ s, A s (e ⟨l,a',u⟩) y = A s i z ∧ A s i y = 0 := by
    obtain ⟨⟨q,h,v⟩,rfl⟩ := e.surjective z
    by_cases hq : l = q
    · subst q
      by_cases ha : a = h
      · subst h
        refine ⟨e ⟨l,a',v⟩, fun _ s => ⟨?_, cross s a' different v⟩⟩
        rw [row]
        exact same s v
      · exact ⟨i, fun ⟨s,hs⟩ => (hs (cross s h ha v)).elim⟩
    · exact ⟨i, fun ⟨s,hs⟩ => (hs (off s q hq h v)).elim⟩
  choose copy marked using pick
  refine nearby_marked_copy_native30 (k := k) (r := r) ρ b comparison ss rankCap catalog coverage estimate
    U ht ?_ φ hp total localUnit β w i hi W inc eigen nonunit D sub
    (e ⟨l,a',u⟩) copy marked
  letI := padicBlockAction p (Fin n) (GeneralLinearGroup (Fin n) ℤ_[p]) r
  intro S presented stable
  obtain ⟨L,hL⟩ := presented
  have he : {x | padicReduction p (Fin r × Fin n) k x ∈ L} = S := Set.ext hL
  rw [← he]
  exact geom L (fun z hz x hx => (hL _).mpr (stable z hz ((hL _).mp hx)))

#print axioms nearby_integral_blocks_native32
end Q473Plus.Effect.RankTables
