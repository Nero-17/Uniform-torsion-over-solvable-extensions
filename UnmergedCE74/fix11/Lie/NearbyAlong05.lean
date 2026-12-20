import NearbyQuot04

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

variable {p d r n : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O]

theorem nearby_flat_coordinates (β : Module.Basis (Fin r) ℤ_[p] O)
    (x : Fin r → Fin d → ℤ_[p]) (i : Fin d) :
    β.equivFun (flat (algebraMap ℤ_[p] O) β x i) = fun j => x j i := by
  let y := β.equivFun.symm (fun j => x j i)
  have h : β.equivFun y = fun j => x j i := β.equivFun.apply_symm_apply _
  have s := β.sum_repr y
  change (∑ j, β.equivFun y j • β j) = y at s
  rw [h] at s
  have a : flat (algebraMap ℤ_[p] O) β x i = y := by
    simpa only [flat, Algebra.smul_def, mul_comm] using s
  rw [a, h]

theorem nearby_along_iff_coordinates (β : Module.Basis (Fin r) ℤ_[p] O)
    (w : Fin d → O) (x : Fin r → Fin d → ℤ_[p]) :
    along (algebraMap ℤ_[p] O) β ((p : O)^n) w x ↔
      ∃ a : O, ∀ j i, (p : ℤ_[p])^n ∣ β.equivFun (a * w i) j - x j i := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun j i => ?_⟩
    obtain ⟨b, hb⟩ := ha i
    have eq : flat (algebraMap ℤ_[p] O) β x i - w i * a = (p : ℤ_[p])^n • b := by
      simpa only [Algebra.smul_def, map_pow, map_natCast] using hb
    have h := congrArg (fun z => β.equivFun z j) eq
    simp only [map_sub, Pi.sub_apply, nearby_flat_coordinates, map_smul, Pi.smul_apply, smul_eq_mul] at h
    refine ⟨-β.equivFun b j, ?_⟩
    rw [mul_comm a, mul_neg, ← h, neg_sub]
  · rintro ⟨a, ha⟩
    refine ⟨a, fun i => ?_⟩
    choose b hb using fun j => ha j i
    have eq : flat (algebraMap ℤ_[p] O) β x i - w i * a =
        (p : ℤ_[p])^n • β.equivFun.symm (-b) := by
      apply β.equivFun.injective
      rw [map_sub, nearby_flat_coordinates, map_smul, LinearEquiv.apply_symm_apply]
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg]
      rw [← hb j, mul_comm a, neg_sub]
    exact ⟨β.equivFun.symm (-b), by
      simpa only [Algebra.smul_def, map_pow, map_natCast] using eq⟩

theorem nearby_marked_quotient (β : Module.Basis (Fin r) ℤ_[p] O)
    (w : Fin d → O) (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (mem : ∀ x : Fin r → Fin d → ℤ_[p],
        (fun j i => PadicInt.toZModPow (p := p) n (x j i)) ∈ N ↔
        ∃ a : O, ∀ j i, (p : ℤ_[p])^n ∣ β.equivFun (a * w i) j - x j i)
    (x : Fin r → Fin d → ℤ_[p]) :
    (fun j i => PadicInt.toZModPow (p := p) n (x j i)) ∈ N ↔
      along (algebraMap ℤ_[p] O) β ((p : O)^n) w x :=
  (mem x).trans (nearby_along_iff_coordinates (n := n) β w x).symm

#print axioms nearby_marked_quotient
end Q473Plus.Lie.Nearby

