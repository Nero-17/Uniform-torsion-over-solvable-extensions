import s04_1080split_2_pair_b
import s04_1080split_2_qlin_product

namespace Q473.X1080.Cartier

theorem pull_qlin_assemble {I Y H : Type*} [Fintype I] [CommGroup H]
    {X G : I → Type*} [∀ i, CommGroup (G i)]
    {R : ∀ i, X i → Submonoid (G i)} {W : Y → Submonoid H}
    (π : ∀ i, Dominant (R i) W) (K A E : ∀ i, X i → G i)
    (hK : ∀ i, QLin (R i) (K i) (A i * E i))
    (hE : ∀ i, Effective (R i) (E i)) :
    QLin W (∏ i, pull (π i) (K i))
      ((∏ i, pull (π i) (A i)) * (∏ i, pull (π i) (E i))) ∧
    Effective W (∏ i, pull (π i) (E i)) := by
  constructor
  · rw [← Finset.prod_mul_distrib]
    refine qlin_prod Finset.univ (fun i => pull (π i) (K i))
      (fun i => pull (π i) (A i) * pull (π i) (E i)) ?_
    intro i _
    have hm : pull (π i) (A i * E i) = pull (π i) (A i) * pull (π i) (E i) := by
      funext y
      simp only [pull, Pi.mul_apply, map_mul]
    rw [← hm]
    exact pull_qlin (π i) (hK i)
  · intro y
    rw [Finset.prod_apply]
    exact (W y).prod_mem fun i _ => pull_effective (π i) (hE i) y

end Q473.X1080.Cartier
