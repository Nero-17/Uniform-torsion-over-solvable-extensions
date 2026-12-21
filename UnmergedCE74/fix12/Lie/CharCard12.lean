import CharFree12

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
open scoped TensorProduct

theorem character_betti_card12 {p g n : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H]
    (bZ : Module.Basis (Fin (2*g)) ℤ H)
    (U W : Subgroup (Mat (2*g) p)ˣ) (hn : 0 < n)
    (same : U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin (2*g))).toMonoidHom) = W.map (Units.map
        ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin (2*g))).toMonoidHom))
    (x : Fin (2*g) → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (line : ∀ u ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
      (u : Mat (2*g) p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
        (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x) :
    let β := bZ.baseChange ℤ_[p]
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
            (p^n) ^ (Module.finrank ℚ_[p] L) ≤ Nat.card N := by
  classical
  obtain ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,y,_,_,_,proj⟩ :=
    character_betti_free12 bZ U W hn same x hx line
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,?_⟩
  let f : (Fin (Module.finrank ℚ_[p] L) → ZMod (p^n)) → N :=
    fun c => ⟨∑ j, c j • y j, (proj c).1⟩
  have inj : Function.Injective f := by
    intro c d h
    funext a
    have eq := congrArg (fun z : N => z.val a i) h
    change (∑ j, c j • y j) a i = (∑ j, d j • y j) a i at eq
    simpa only [(proj c).2 a, (proj d).2 a] using eq
  have bound := Nat.card_le_card_of_injective f inj
  simpa only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fun,
    Fintype.card_fin] using bound

#print axioms character_betti_card12
end Q473Plus.Lie.Nearby
