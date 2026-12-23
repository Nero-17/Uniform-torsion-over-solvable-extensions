import Q473Plus.Surface.Bracket

namespace Q473Plus.Surface

set_option maxHeartbeats 4000000 in
theorem matrixRange645 {R : Type*} [CommRing R] (D t c a b : R)
    (h : a^2 - D*b^2 = 1) :
    (surfaceF D t c a b : Set (Matrix (Fin 4) (Fin 4) R)) =
      {M | ∃ x y z X Y Z i j k s : R, M =
        linMat D a b x y z + linMat D (D*b*t^2) (a*t^2) X Y Z +
          t • semiMat D i j k (c*s)} := by
  ext M
  change M ∈ Submodule.span R (surfaceGenerators D t c a b) ↔
    ∃ x y z X Y Z i j k s : R, M =
      linMat D a b x y z + linMat D (D*b*t^2) (a*t^2) X Y Z +
        t • semiMat D i j k (c*s)
  constructor
  · intro hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      rcases hm with (⟨k,u,v,x,y,z,rfl⟩ | ⟨i,j,k,s,rfl⟩)
      · let A := k + t^2*(a*u-D*b*v)
        let B := a*v-b*u
        have ha : a*k+t^2*u = a*A + D*b*t^2*B := by
          dsimp [A, B]
          linear_combination -t^2*u*h
        have hb : b*k+t^2*v = b*A + a*t^2*B := by
          dsimp [A, B]
          linear_combination -t^2*v*h
        refine ⟨A*x,A*y,A*z,B*x,B*y,B*z,0,0,0,0,?_⟩
        rw [ha, hb]
        ext r l
        fin_cases r <;> fin_cases l <;> simp [linMat, semiMat] <;> ring
      · refine ⟨0,0,0,0,0,0,i,j,k,s,?_⟩
        ext r l
        fin_cases r <;> fin_cases l <;> simp [linMat, semiMat]
    | zero =>
      refine ⟨0,0,0,0,0,0,0,0,0,0,?_⟩
      ext r l
      fin_cases r <;> fin_cases l <;> simp [linMat, semiMat]
    | add m n _ _ hm hn =>
      obtain ⟨x,y,z,X,Y,Z,i,j,k,s,rfl⟩ := hm
      obtain ⟨u,v,w,U,V,W,l,o,q,d,rfl⟩ := hn
      refine ⟨x+u,y+v,z+w,X+U,Y+V,Z+W,i+l,j+o,k+q,s+d,?_⟩
      ext r e
      fin_cases r <;> fin_cases e <;> simp [linMat, semiMat] <;> ring
    | smul d m _ hm =>
      obtain ⟨x,y,z,X,Y,Z,i,j,k,s,rfl⟩ := hm
      refine ⟨d*x,d*y,d*z,d*X,d*Y,d*Z,d*i,d*j,d*k,d*s,?_⟩
      ext r e
      fin_cases r <;> fin_cases e <;> simp [linMat, semiMat] <;> ring
  · rintro ⟨x,y,z,X,Y,Z,i,j,k,s,rfl⟩
    apply (surfaceF D t c a b).add_mem _ (semi_mem D t c a b i j k s)
    apply (surfaceF D t c a b).add_mem
    · simpa using lin_mem D t c a b 1 0 0 x y z
    · simpa only [mul_zero, zero_add, mul_comm (t^2)] using
        lin_mem D t c a b 0 (D*b) a X Y Z

theorem padicMatrixRange645 (p : ℕ) [Fact p.Prime] (D a b : ℤ_[p]) (L : ℕ)
    (h : a^2 - D*b^2 = 1) :
    let t := (p : ℤ_[p])^L
    (surfaceF D t p a b : Set (Matrix (Fin 4) (Fin 4) ℤ_[p])) =
      {M | ∃ x y z X Y Z i j k s : ℤ_[p], M =
        linMat D a b x y z + linMat D (D*b*t^2) (a*t^2) X Y Z +
          t • semiMat D i j k (p*s)} :=
  matrixRange645 D ((p : ℤ_[p])^L) p a b h

end Q473Plus.Surface
