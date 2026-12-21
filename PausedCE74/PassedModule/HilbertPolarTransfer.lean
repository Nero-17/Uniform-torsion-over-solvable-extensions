import Mathlib
import HilbertPolarCancel

namespace Q473Plus.HilbertConeGraph

theorem polar_transfer {A B D E : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [AddCommGroup E] (N : ℕ) (f : A ≃+ B) (dual : E →+ D)
    (p : A →+ D) (q : B →+ E)
    (surj : Function.Surjective (fun x : A => (2*N) • x))
    (hyper : ∀ x, dual ((2*N) • q (f x)) = (2*N) • p x) :
    ∀ x, dual (q (f x)) = p x := by
  have eq := hilbert_polar_cancel (2*N) surj
    (dual.comp (q.comp f.toAddMonoidHom)) p (fun x =>
      (map_nsmul dual (2*N) (q (f x))).symm.trans (hyper x))
  intro x
  exact DFunLike.congr_fun eq x

end Q473Plus.HilbertConeGraph

