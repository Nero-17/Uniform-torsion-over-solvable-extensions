import Q473Plus.Effect.Outside
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
  (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (α : K) (x : Fin n → R)

def chartPoly (n : ℕ) (p : Poly) : MvPolynomial (Fin n) K :=
  (p.map fun z => MvPolynomial.C (value α z.2) *
    (z.1.map fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0).prod).sum

theorem chartPoly_eval (p : Poly) :
    MvPolynomial.eval₂Hom (algebraMap K R) x (chartPoly α n p) =
      evaluateRing α (List.ofFn x) p := by
  simp only [chartPoly,evaluateRing,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,map_mul,MvPolynomial.eval₂Hom_C,map_list_prod,List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,List.getElem?_ofFn]
  split
  · exact MvPolynomial.eval₂_X _ _ _
  · exact map_zero _

def rawBase : K →+* (∀ y : X, X.presheaf.stalk y) :=
  RingHom.pi fun y => ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ π.appTop ≫
    X.presheaf.germ ⊤ y trivial).hom

omit [IsOpenImmersion j] in
theorem rawBase_map (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (a : Spec (CommRingCat.of R)) (k : K) :
    j.stalkMap a (rawBase π k (j a)) =
      (Spec (CommRingCat.of R)).presheaf.germ ⊤ a trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (algebraMap K R k)) := by
  change j.stalkMap a (X.presheaf.germ ⊤ (j a) trivial
    (π.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k))) = _
  refine (j.germ_stalkMap_apply ⊤ a trivial (π.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k))).trans ?_
  have e := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K R))
  rw [← base, Scheme.Hom.comp_appTop] at e
  exact congrArg (fun v => (Spec (CommRingCat.of R)).presheaf.germ ⊤ a trivial v)
    (ConcreteCategory.congr_hom e.symm k)

theorem exception_eq_chartEval (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (p : Poly) :
    exceptionSet j α x p = {y : X | y ∈ j ''ᵁ ⊤ ∧
      IsUnit (MvPolynomial.eval₂Hom (rawBase π) (fun i => affineRawValue j (x i))
        (chartPoly α n p) y)}ᶜ := by
  apply exception_eq_stalk_outside
  intro a
  rw [← chartPoly_eval]
  generalize chartPoly α n p = q
  induction q using MvPolynomial.induction_on with
  | C k =>
    rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
    exact rawBase_map π j base a k
  | add f g hf hg =>
    simp only [map_add,Pi.add_apply,hf,hg]
  | mul_X f i hf =>
    have hx {S : Type} [CommRing S] (c : K →+* S) (z : Fin n → S) :
        MvPolynomial.eval₂Hom c z (MvPolynomial.X i) = z i := MvPolynomial.eval₂_X _ _ _
    simp only [map_mul,Pi.mul_apply,hx,hf,affineRawValue_map]
end
end Q473Plus.Effect.Payload
