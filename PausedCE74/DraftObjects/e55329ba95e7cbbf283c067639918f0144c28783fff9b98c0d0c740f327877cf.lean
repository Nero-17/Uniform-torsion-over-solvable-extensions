import Tate98L4
import Tate98L8

namespace Q473Plus
open Q473.Main Q473.Variety Q473.DepthBridge Q473.Fields Effect.RankTables
variable {K : Type} [Field K] [NumberField K]
  (E : IntermediateField K (AlgebraicClosure K))
  (A : AbelianVariety K) (P : PullbackModel A (base77 E))
  (w : A.Points → A.Points → ZMod 3) (χ : Gal K → (ZMod 3)ˣ)
  (hw : ∀ (g : Gal K) (x y : A.Points), (3 : ℕ) • x = 0 → (3 : ℕ) • y = 0 →
    w (g • x) (g • y) = (χ g).val * w x y)
  (e h : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
  (s : Gal E) {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
  (m : V ≃+ ↥(division P.variety.Points 3)) {r : ℕ} (hr : 0 < r)
  (f g : (Fin (2*r) → ZMod 3) ≃ₗ[ZMod 3] V)
  (pair : ↥(division P.variety.Points 3) →+ ↥(division P.variety.Points 3) →+
    Additive (rootsOfUnity 3 (AlgebraicClosure K)))
  (sep : Function.Injective pair)
  (coord : ∀ x y, e (w (division88 E A P x).val (division88 E A P y).val) = pair x y)
  (cov : ∀ x y : division P.variety.Points 3,
    e (w (points77 E A P (s • x.val)) (points77 E A P (s • y.val))) =
      rootAction76E4 (restriction26 E s).val (pair x y))

include hw hr f m sep coord cov in
theorem actual106P4 :
    (χ (restriction26 E s).val).val =
      h.symm (rootAction76E4 (restriction26 E s).val (h 1)) := by
  let i : Fin (2*r) := ⟨0, by omega⟩
  let x := m (f (Pi.single i 1))
  have hx : x ≠ 0 := by
    intro he
    have hv := m.injective (he.trans (map_zero m).symm)
    have hi := congrFun (f.injective (hv.trans (map_zero f).symm)) i
    simpa using hi
  obtain ⟨y, hy⟩ : ∃ y, pair x y ≠ 0 := by
    by_contra hn
    apply hx
    apply sep
    rw [map_zero]
    apply AddMonoidHom.ext
    intro y
    exact Classical.byContradiction (fun hne => hn ⟨y, hne⟩)
  refine identify98L4 E A P w χ hw e h s x y ?_ ?_
  · intro hz
    apply hy
    rw [← coord x y, hz, map_zero]
  · rw [coord x y]
    exact cov x y

include hw hr sep coord cov in
theorem frames106P4 (x y : Fin (2*r) → ZMod 3) :
    (f.trans g.symm) (f.symm (geo7Perm P.variety m s (f x))) =
      g.symm (geo7Perm P.variety m s (g ((f.trans g.symm) x))) ∧
    framePair84G8 (fun a b => w (points77 E A P (m a).val)
      (points77 E A P (m b).val)) g
      (g.symm (geo7Perm P.variety m s (g ((f.trans g.symm) x))))
      (g.symm (geo7Perm P.variety m s (g ((f.trans g.symm) y)))) =
    h.symm (rootAction76E4 (restriction26 E s).val (h 1)) *
      framePair84G8 (fun a b => w (points77 E A P (m a).val)
        (points77 E A P (m b).val)) f x y := by
  constructor
  · simp
  · have hm := actual106P4 E A P w χ hw e h s m hr f pair sep coord cov
    have he := geoFrame98L8 E A P w χ hw m g s ((f.trans g.symm) x) ((f.trans g.symm) y)
    rw [hm] at he
    simpa [framePair84G8] using he

end Q473Plus
