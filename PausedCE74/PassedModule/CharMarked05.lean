import CharBasis04
import NearbyBasis

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

theorem character_marked05 {p g n : ℕ} [Fact p.Prime]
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
            ∀ j : Fin (Module.finrank ℚ_[p] L), ∃ y ∈ N, y j i = 1 ∧ y j i ≠ 0 := by
  obtain ⟨L,hL,hpos,hd,O,u,i,hi,he,prim⟩ := character_basis_primitive04 W x hx line
  obtain ⟨N,mem,stable⟩ := integral_basis_eigenline_stable O.basis U W same u
    (fun w hw => he ⟨w,hw⟩)
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,?_⟩
  intro j
  refine ⟨(fun a k => PadicInt.toZModPow (p := p) n
    (O.basis.equivFun (O.basis j * u k) a)), (mem _).mpr ⟨O.basis j,rfl⟩, ?_, ?_⟩
  · change PadicInt.toZModPow (p := p) n (O.basis.repr (O.basis j * u i) j) = 1
    rw [(prim j).1, map_one]
  · exact (prim j).2 n hn

#print axioms character_marked05
end Q473Plus.Lie.Nearby
