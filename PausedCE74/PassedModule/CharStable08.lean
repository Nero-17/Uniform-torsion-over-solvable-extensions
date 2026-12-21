import CharBetti07
import NearbyBasis

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

theorem character_betti_stable08 {p g n : ℕ} [Fact p.Prime]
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
                (fun a k => PadicInt.toZModPow (p := p) n (β.equivFun (b a) k)) ∈ N ∧
                ∀ a ∈ U, (fun j k => PadicInt.toZModPow (p := p) n
                  (β.equivFun (β.equivFun.symm (a.val *ᵥ β.equivFun (b j))) k)) ∈ N := by
  obtain ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,marks⟩ :=
    character_betti_coordinates07 β U W hn same x hx line
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,?_⟩
  intro j
  obtain ⟨b,coord,pivot,hb⟩ := marks j
  refine ⟨b,coord,pivot,hb,?_⟩
  intro a ha
  let f := PadicInt.toZModPow (p := p) n
  have eq : (fun s k => f (β.equivFun (β.equivFun.symm
      (a.val *ᵥ β.equivFun (b s))) k)) =
      (fun s => a.val.map f *ᵥ (fun k => f (β.equivFun (b s) k))) := by
    funext s k
    rw [LinearEquiv.apply_symm_apply]
    exact f.map_mulVec a.val (β.equivFun (b s)) k
  rw [eq]
  exact stable a ha _ hb

#print axioms character_betti_stable08
end Q473Plus.Lie.Nearby
