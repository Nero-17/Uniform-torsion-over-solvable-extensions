import Q473Plus.Layers
import Q473Plus.Split

namespace Q473Plus.PrimarySupport3011
open Q473.Main Q473.Fields Q473.Variety
noncomputable section

variable {g d : ℕ} (i : Member g d) (S : Finset ℕ)
  (hp : ∀ p ∈ S, Nat.Prime p)
  (support : ∀ p : ℕ, p.Prime →
    (∃ y : SolTorsion i.variety, p • y = 0 ∧ y ≠ 0) → p ∈ S)

def sumEquiv (hp : ∀ p ∈ S, Nat.Prime p) (support : ∀ p : ℕ, p.Prime → (∃ y : SolTorsion i.variety, p • y = 0 ∧ y ≠ 0) → p ∈ S) : FilteredEquiv
    (productLayers (primaryLayers (fun p : ↥S => p.val) (layers i.variety)))
    (layers i.variety) := by
  refine (decompose (fun p : ↥S => p.val) (fun p => hp p p.property)
    Subtype.val_injective ?_ ?_ (layers i.variety)).symm
  · intro x
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  · intro p hprime hy
    exact ⟨⟨p, support p hprime hy⟩, rfl⟩

theorem sum_apply (x : ∀ p : ↥S, primaryPart (SolTorsion i.variety) p.val) :
    (sumEquiv i S hp support).equiv x = ∑ p, (x p).val := rfl

include hp in
theorem sum_mem (h : ℕ) (x : ∀ p : ↥S, primaryPart (SolTorsion i.variety) p.val) :
    (∑ p, (x p).val) ∈ layers i.variety h ↔
      ∀ p, x p ∈ primaryLayers (fun q : ↥S => q.val) (layers i.variety) p h := by
  constructor
  · exact fun hx p => detectComponent (fun q : ↥S => q.val)
      (fun q => hp q q.property) Subtype.val_injective x (layers i.variety h) hx p
  · exact fun hx => (layers i.variety h).sum_mem (fun p _ => hx p)

theorem product_mono :
    Monotone (productLayers (primaryLayers (fun p : ↥S => p.val) (layers i.variety))) := by
  intro h k hle x hx p
  exact layers_mono i.variety hle (hx p)

theorem sum_square {h k : ℕ} (hle : h ≤ k)
    (x : ↥(productLayers (primaryLayers (fun p : ↥S => p.val) (layers i.variety)) h)) :
    (sumEquiv i S hp support).restrict k
      (AddSubgroup.inclusion (product_mono i S hle) x) =
    AddSubgroup.inclusion (layers_mono i.variety hle)
      ((sumEquiv i S hp support).restrict h x) := rfl

theorem inverse_square {h k : ℕ} (hle : h ≤ k) (y : ↥(layers i.variety h)) :
    ((sumEquiv i S hp support).restrict k).symm
      (AddSubgroup.inclusion (layers_mono i.variety hle) y) =
    AddSubgroup.inclusion (product_mono i S hle)
      (((sumEquiv i S hp support).restrict h).symm y) := by
  apply ((sumEquiv i S hp support).restrict k).injective
  exact (((sumEquiv i S hp support).restrict k).apply_symm_apply
    (AddSubgroup.inclusion (layers_mono i.variety hle) y)).trans
    ((sum_square i S hp support hle
      (((sumEquiv i S hp support).restrict h).symm y)).trans
      (congrArg (AddSubgroup.inclusion (layers_mono i.variety hle))
        (((sumEquiv i S hp support).restrict h).apply_symm_apply y))).symm

end
end Q473Plus.PrimarySupport3011
