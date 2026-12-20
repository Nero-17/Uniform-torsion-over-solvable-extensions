import CharBettiBase11

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
open scoped TensorProduct

theorem character_betti_order12 {p g n : ℕ} [Fact p.Prime]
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
            ∀ j : Fin (Module.finrank ℚ_[p] L),
              ∃ b : Fin (Module.finrank ℚ_[p] L) → (ℤ_[p] ⊗[ℤ] H),
                (∀ a k, β.equivFun (b a) k = O.basis.equivFun (O.basis j * u k) a) ∧
                β.equivFun (b j) i = 1 ∧
                (fun a k => PadicInt.toZModPow (p := p) n (β.equivFun (b a) k)) ∈ N ∧
                (fun a k => PadicInt.toZModPow (p := p) n (β.equivFun (b a) k)) ≠ 0 ∧
                addOrderOf (fun a k => PadicInt.toZModPow (p := p) n
                  (β.equivFun (b a) k)) = p^n ∧
                ∀ a ∈ U, (fun j k => PadicInt.toZModPow (p := p) n
                  (β.equivFun (β.equivFun.symm (a.val *ᵥ β.equivFun (b j))) k)) ∈ N := by
  let β := bZ.baseChange ℤ_[p]
  obtain ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,marks⟩ :=
    character_betti_base_change11 bZ U W hn same x hx line
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,?_⟩
  intro j
  obtain ⟨b,coord,pivot,hb,hne,_,act⟩ := marks j
  refine ⟨b,coord,pivot,hb,hne,?_,act⟩
  let y := fun a k => PadicInt.toZModPow (p := p) n (β.equivFun (b a) k)
  have unit : y j i = 1 := by
    change PadicInt.toZModPow (p := p) n (β.equivFun (b j) i) = 1
    rw [show β.equivFun (b j) i = 1 from pivot, map_one]
  change addOrderOf y = p^n
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    funext a k
    change (p^n : ℕ) • y a k = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · have h := congrFun (congrFun (addOrderOf_nsmul_eq_zero y) j) i
    change addOrderOf y • y j i = 0 at h
    rw [unit, nsmul_eq_mul, mul_one] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mp h

#print axioms character_betti_order12
end Q473Plus.Lie.Nearby
