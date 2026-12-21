import CharMarked05
import NearbyAlong05

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

theorem character_along06 {p g n : ℕ} [Fact p.Prime]
    (U W : Subgroup (Mat (2*g) p)ˣ) (hn : 0 < n)
    (same : U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin (2*g))).toMonoidHom) = W.map (Units.map
        ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin (2*g))).toMonoidHom))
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
          ∃ N : AddSubgroup (Fin (Module.finrank ℚ_[p] L) → Fin (2*g) → ZMod (p^n)),
            (∀ y, y ∈ N ↔ ∃ a : O.V, (fun j k =>
              PadicInt.toZModPow (p := p) n (O.basis.equivFun (a * u k) j)) = y) ∧
            (∀ b ∈ U, ∀ y ∈ N,
              (fun j => b.val.map (PadicInt.toZModPow (p := p) n) *ᵥ y j) ∈ N) ∧
            (∀ j : Fin (Module.finrank ℚ_[p] L), ∃ y ∈ N, y j i = 1 ∧ y j i ≠ 0) ∧
            ∀ v : Fin (Module.finrank ℚ_[p] L) → Fin (2*g) → ℤ_[p],
              (fun j k => PadicInt.toZModPow (p := p) n (v j k)) ∈ N ↔
              along (algebraMap ℤ_[p] O.V) O.basis ((p : O.V)^n) u v := by
  obtain ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,marked⟩ :=
    character_marked05 U W hn same x hx line
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,marked,?_⟩
  apply nearby_marked_quotient O.basis u N
  intro v
  rw [mem]
  apply exists_congr
  intro a
  rw [funext_iff]
  apply forall_congr'
  intro j
  rw [funext_iff]
  apply forall_congr'
  intro k
  let f := PadicInt.toZModPow (p := p) n
  change f (O.basis.equivFun (a * u k) j) = f (v j k) ↔ _
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  unfold f
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

#print axioms character_along06
end Q473Plus.Lie.Nearby
