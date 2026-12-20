import Q473Plus.GeometricTorsor
namespace Q473Plus
variable {G X V Γ A B T : Type} [Group G] [MulAction G X] [MulAction G V]
  [Group Γ] [MulAction Γ X] [AddCommGroup A] [AddCommGroup B]
  [DistribMulAction Γ A] [DistribMulAction Γ B]
theorem orbit_comparison
    (p : X → V) (hp : ∀ (g : G) x, p (g • x) = g • p x)
    (v : V) (hv : ∀ w : V, ∃! g : G, g • v = w)
    (q : X → B) (onto : Function.Surjective q)
    (orbit : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y)
    (gal : ∀ (s : Γ) x, q (s • x) = s • q x)
    (t : T) (shift : G → T) (conj : Γ → T) (f : T → A → X)
    (atBase : ∀ z, p (f t z) = v)
    (identify : Function.Bijective (fun z => (⟨f t z,atBase z⟩ : {x // p x = v})))
    (add : ∀ x y, q (f t (x + y)) = q (f t x) + q (f t y))
    (move : ∀ (g : G) z, f (shift g) z = g⁻¹ • f t z)
    (change : ∀ (s : Γ) z, f (conj s) (s • z) = s • f t z) :
    ∃ e : T → A ≃+ B,
      (∀ g, e (shift g) = e t) ∧ ∀ (s : Γ) z, e (conj s) (s • z) = s • e t z := by
  classical
  have bij : Function.Bijective (fun z => q (f t z)) := by
    constructor
    · intro z w eq
      obtain ⟨g,hg⟩ := (orbit _ _).mp eq
      have fix : g • v = v := by
        rw [← atBase z,← hp,hg,atBase,atBase]
      have h1 := (hv v).unique fix (one_smul G v)
      apply identify.1
      exact Subtype.ext (by simpa [h1] using hg)
    · intro b
      obtain ⟨x,hx⟩ := onto b
      obtain ⟨g,hg,_⟩ := hv (p x)
      obtain ⟨z,hz⟩ := identify.2 ⟨g⁻¹ • x,by rw [hp,← hg,inv_smul_smul]⟩
      refine ⟨z,((orbit _ _).mpr ⟨g,?_⟩).trans hx⟩
      change g • f t z = x
      rw [show f t z = g⁻¹ • x from congrArg Subtype.val hz,smul_inv_smul]
  let base : A ≃+ B := { Equiv.ofBijective _ bij with map_add' := add }
  let e (u : T) : A ≃+ B := if h : ∃ j : A ≃+ B, ∀ z, j z = q (f u z) then h.choose else base
  have eq (u : T) (j : A ≃+ B) (hj : ∀ z, j z = q (f u z)) : e u = j := by
    have h : ∃ j : A ≃+ B, ∀ z, j z = q (f u z) := ⟨j,hj⟩
    dsimp only [e]
    rw [dite_eq_left h]
    exact AddEquiv.ext fun z => (h.choose_spec z).trans (hj z).symm
  have hbase : e t = base := eq t base (fun _ => rfl)
  refine ⟨e,?_,?_⟩
  · intro g
    rw [hbase]
    exact eq _ base (fun z => (orbit _ _).mpr ⟨g⁻¹,(move g z).symm⟩)
  intro s z
  let a := DistribMulAction.toAddEquiv A s
  let b := DistribMulAction.toAddEquiv B s
  have he : e (conj s) = (a.symm.trans base).trans b := by
    apply eq
    intro w
    obtain ⟨u,rfl⟩ := a.surjective w
    simp only [AddEquiv.trans_apply,a.symm_apply_apply]
    change s • q (f t u) = q (f (conj s) (s • u))
    rw [change,gal]
  rw [he,hbase]
  change b (base (a.symm (a z))) = b (base z)
  rw [a.symm_apply_apply]
end Q473Plus
