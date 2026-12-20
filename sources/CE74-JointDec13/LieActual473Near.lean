import Q473Plus.Lie.NearbyForbid
import Q473Plus.Lie.LocalExistence

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
variable {p d : ℕ} [Fact p.Prime]

theorem forbid_of_entrywise_cover (U W : Subgroup (Mat d p)ˣ)
    (S : Set (Mat d p)) (a b n : ℕ) (hn : a+b < n)
    (cover : ∀ u ∈ U, ∃ w ∈ W, ∀ i k,
      (p : ℤ_[p])^n ∣ w.val i k - u.val i k)
    (sand : ∀ r, 1 ≤ r → r ≤ d → Sandwich S U (p : ℤ_[p]) n b r)
    (frame : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ d →
      ∀ O : LocalIntegers p L, Nonempty (SplitFrame O S a)) :
    ∀ x : Fin d → AlgebraicClosure ℚ_[p], x ≠ 0 →
      ¬ ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (g : Mat d p).map
        ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x := by
  let f := PadicInt.toZModPow (p := p) n
  let π := Units.map (f.mapMatrix (m := Fin d)).toMonoidHom
  have eq (u g : (Mat d p)ˣ) :
      π u = π g ↔ ∀ i k, (p : ℤ_[p])^n ∣ u.val i k - g.val i k := by
    rw [Units.ext_iff,← Matrix.ext_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro k
    change f (u.val i k) = f (g.val i k) ↔ _
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker]
    unfold f
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  have same : (W ⊓ (U.map π).comap π).map π = U.map π := by
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact hw.2
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, hw, h⟩ := cover u hu
      have e := (eq w u).mpr h
      exact ⟨w, ⟨hw, ⟨u, hu, e.symm⟩⟩, e⟩
  intro x hx he
  exact nearby_forbid π U ⊤ S a b n hn (fun w u => (eq w u).mp)
    sand (fun L hL => by letI := hL; exact local_existence p L)
    frame _ le_top same x hx (fun w hw => he w hw.1)

end Q473Plus.Lie.Nearby

