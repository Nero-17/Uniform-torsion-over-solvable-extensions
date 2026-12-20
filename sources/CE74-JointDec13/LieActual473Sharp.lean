import LieActual473Unit
import LieActual473Depth
import LieActual473Prime
import Q473Plus.Lie.LocalExistence

namespace Q473Plus.Lie.Sharp
open Matrix

theorem principal_no_line {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (r : ℕ)
    (W : Subgroup (Mat m p)ˣ)
    (same : W.map (Units.map ((PadicInt.toZModPow (p := p) (r+1)).mapMatrix
      (m := Fin m)).toMonoidHom) = (principal m (p : ℤ_[p]) r).map
        (Units.map ((PadicInt.toZModPow (p := p) (r+1)).mapMatrix
          (m := Fin m)).toMonoidHom))
    (x : Fin m → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (he : ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (g : Mat m p).map
      ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x) :
    False := by
  obtain ⟨L,hL,_,O,u,⟨j,hj⟩,eig⟩ := weight_integral W x hx he
    (fun K hK => by letI := hK; exact Grid.Model.local_existence p K)
  letI := hL
  obtain ⟨nu,nz⟩ := local_prime O
  apply no_matrix_lifts (p : O.V) nu nz r hm u j (by rw [hj]; exact isUnit_one)
  intro i hi
  obtain ⟨g,eg⟩ := elementary_unit (p : ℤ_[p]) r i j hi
  let f := PadicInt.toZModPow (p := p) (r+1)
  let π := Units.map (f.mapMatrix (m := Fin m)).toMonoidHom
  have hg : g ∈ principal m (p : ℤ_[p]) r := ⟨_,eg⟩
  have him : π g ∈ W.map π := by
    change W.map π = (principal m (p : ℤ_[p]) r).map π at same
    rw [same]
    exact ⟨g,hg,rfl⟩
  obtain ⟨w,hw,e⟩ := him
  obtain ⟨c,hc⟩ := eig ⟨w,hw⟩
  have div (a b : Fin m) : (p : ℤ_[p])^(r+1) ∣ w.val a b - g.val a b := by
    have E : f (w.val a b) = f (g.val a b) :=
      congrArg (fun z => z a b) (Units.ext_iff.mp e)
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker] at E
    unfold f at E
    rwa [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at E
  choose Y hY using div
  let φ := algebraMap ℤ_[p] O.V
  refine ⟨c,(Matrix.of Y).map φ,?_⟩
  have em : w.val.map φ = 1 + (p : O.V)^r •
      (Matrix.single i j 1 + (p : O.V) • (Matrix.of Y).map φ) := by
    ext a b
    have E := sub_eq_iff_eq_add.mp (hY a b)
    rw [eg] at E
    simp only [Matrix.map_apply,E,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.of_apply,Matrix.one_apply,Matrix.single_apply,map_add,map_mul,map_pow,
      map_natCast,apply_ite φ,map_one,map_zero,pow_succ]
    ring
  rw [← em]
  exact hc

end Q473Plus.Lie.Sharp
