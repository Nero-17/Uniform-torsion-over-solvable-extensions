import CharMarked05
import NearbyBasis

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

theorem character_betti_coordinates07 {p g n : ℕ} [Fact p.Prime]
    {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
    (β : Module.Basis (Fin (2*g)) ℤ_[p] B)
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
            ∀ j : Fin (Module.finrank ℚ_[p] L),
              ∃ b : Fin (Module.finrank ℚ_[p] L) → B,
                (∀ a k, β.equivFun (b a) k = O.basis.equivFun (O.basis j * u k) a) ∧
                β.equivFun (b j) i = 1 ∧
                (fun a k => PadicInt.toZModPow (p := p) n (β.equivFun (b a) k)) ∈ N := by
  obtain ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,_⟩ :=
    character_marked05 U W hn same x hx line
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,?_⟩
  intro j
  let b := fun a => β.equivFun.symm (fun k => O.basis.equivFun (O.basis j * u k) a)
  have coord : ∀ a k, β.equivFun (b a) k = O.basis.equivFun (O.basis j * u k) a := by
    intro a k
    simp only [b, LinearEquiv.apply_symm_apply]
  refine ⟨b,coord,?_,(mem _).mpr ⟨O.basis j,?_⟩⟩
  · rw [coord, hi, mul_one]
    change O.basis.repr (O.basis j) j = 1
    simp
  · funext a k
    rw [coord]

#print axioms character_betti_coordinates07
end Q473Plus.Lie.Nearby
