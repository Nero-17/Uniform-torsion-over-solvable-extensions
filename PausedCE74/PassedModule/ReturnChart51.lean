import KernelFiltration46
open MvPolynomial
namespace Cartier473

theorem chart_return51 {σ R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (q : MvPolynomial σ R →+* A) (f : A →+* B) (surj : Function.Surjective q)
    (J : Ideal (MvPolynomial σ R)) (F : Set (MvPolynomial σ R)) (gen : Ideal.span F = J)
    (vanish : ∀ p ∈ F, f (q p) = 0)
    (u : B →+* (MvPolynomial σ R ⧸ J))
    (hc : ∀ r : R, u (f (q (C r))) = Ideal.Quotient.mk J (C r))
    (hx : ∀ j : σ, u (f (q (X j))) = Ideal.Quotient.mk J (X j)) :
    Ideal.map q J = RingHom.ker f := by
  have e : u.comp (f.comp q) = Ideal.Quotient.mk J := by
    apply MvPolynomial.ringHom_ext
    · exact hc
    · exact hx
  have h : J = RingHom.ker (f.comp q) :=
    kernel_of_chart_lift46 (f.comp q) J F gen vanish u (fun p => DFunLike.congr_fun e p)
  have k : RingHom.ker (f.comp q) = Ideal.comap q (RingHom.ker f) := by
    ext x
    simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]
  rw [h, k]
  exact Ideal.map_comap_of_surjective q surj _

theorem global_layers51 {M : Type*} [Monoid M] (I H : M) (N r : ℕ)
    (hbase : I ^ (2 * N) = H) : I ^ (2 * N * r) = H ^ r := by
  rw [pow_mul, hbase]

end Cartier473
