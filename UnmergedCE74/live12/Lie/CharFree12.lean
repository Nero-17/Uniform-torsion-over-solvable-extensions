import CharOrder12

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
open scoped TensorProduct

theorem character_betti_free12 {p g n : ℕ} [Fact p.Prime]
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
            ∃ y : Fin (Module.finrank ℚ_[p] L) →
                Fin (Module.finrank ℚ_[p] L) → Fin (2*g) → ZMod (p^n),
              (∀ j, y j ∈ N ∧ addOrderOf (y j) = p^n) ∧
              (∀ j a, y j a i = if a = j then 1 else 0) ∧
              LinearIndependent (ZMod (p^n)) y ∧
              (∀ c : Fin (Module.finrank ℚ_[p] L) → ZMod (p^n),
                (∑ j, c j • y j) ∈ N ∧ ∀ a, (∑ j, c j • y j) a i = c a) := by
  classical
  let β := bZ.baseChange ℤ_[p]
  obtain ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,marks⟩ :=
    character_betti_order12 bZ U W hn same x hx line
  choose b hb using marks
  let y := fun j a k => PadicInt.toZModPow (p := p) n (β.equivFun (b j a) k)
  have delta : ∀ j a, y j a i = if a = j then 1 else 0 := by
    intro j a
    have h : β.equivFun (b j a) i = O.basis.equivFun (O.basis j * u i) a :=
      (hb j).1 a i
    unfold y
    rw [h,hi,mul_one]
    change PadicInt.toZModPow (p := p) n (O.basis.repr (O.basis j) a) = _
    simp [Finsupp.single_apply, eq_comm]
  have proj : ∀ c : Fin (Module.finrank ℚ_[p] L) → ZMod (p^n),
      ∀ a, (∑ j, c j • y j) a i = c a := by
    intro c a
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, delta]
  have inside : ∀ j, y j ∈ N := fun j => (hb j).2.2.1
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,N,mem,stable,y,
    fun j => ⟨inside j,(hb j).2.2.2.2.1⟩,delta,?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc a
    rw [← proj c a,hc]
    rfl
  · intro c
    refine ⟨?_,proj c⟩
    apply N.sum_mem
    intro j _
    have h := N.nsmul_mem (inside j) (c j).val
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p^n)), ZMod.natCast_zmod_val] at h
    exact h

#print axioms character_betti_free12
end Q473Plus.Lie.Nearby
