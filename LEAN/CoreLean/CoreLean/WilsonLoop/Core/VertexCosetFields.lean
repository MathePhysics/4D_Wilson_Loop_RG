module

public import CoreLean.WilsonLoop.Core.TaylorFibreSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The vertices of a family on the fields of the cosets

Supplement `S-sec:symbols` ("Symbols", "Cosets"), `S-eq:vertex-symbols`.  Let `A(B)` be a family of
operators of the fields `B`, and `M` a real matrix acting on the bonds, `(MB)(b) = Σ_c M_{bc} B(c)`
(`fieldMatrixMap`).  The vertices of `B ↦ A(MB)` at the complex fields `w ⊗ X` are those of `A` at
`(Mw) ⊗ X`.  In particular, at the plane waves of the label `q` and their conjugates the vertices of
`A` are those of `A ∘ P_q`, where `P_q` is the average over the translations `T_p` which fix the
plane wave (`planeWaveAverage`): **the vertices in the direction of the wave of `q` see only the
fields of the cosets `ℤp`**.

At those fields the operators commute with `T_p`.  If the blocks of `A(P_q B)` other than that of
`ℤψ_q` vanish for `B` near `0`, the vertices of `A` at the waves of `q` vanish on the fibres at
`q' ∉ ℤq`.  Applied to the difference of two families, this carries an identity on the blocks of the
cosets, such as the representation `S-lem:top-representation`, over to the vertices.

`blochFibreIntegrand_comp_planeWaveAverage` is the statement for the one-loop integrand which
corresponds to the first part.

## Main statements

* `CoreLean.WilsonLoop.extendSingle_comp_fieldMatrixMap`,
  `CoreLean.WilsonLoop.extendSingle₂_compl₁₂_fieldMatrixMap`: (bi)linear maps of the fields along a
  matrix, at the complex fields.
* `CoreLean.WilsonLoop.complexVertex_comp_fieldMatrixMap`,
  `CoreLean.WilsonLoop.complexVertex₂_comp_fieldMatrixMap`: the vertices along a matrix.
* `CoreLean.WilsonLoop.complexVertex_comp_planeWaveAverage`,
  `CoreLean.WilsonLoop.complexVertex_star_comp_planeWaveAverage`,
  `CoreLean.WilsonLoop.complexVertex₂_star_comp_planeWaveAverage`: the vertices of `A ∘ P_q` at the
  waves of `q` are those of `A`.
* `CoreLean.WilsonLoop.blochFibre_complexVertex_planeWaveField_eq_zero`,
  `CoreLean.WilsonLoop.blochFibre_complexVertex_star_planeWaveField_eq_zero`,
  `CoreLean.WilsonLoop.blochFibre_complexVertex₂_star_planeWaveField_eq_zero`: a family whose
  blocks off the coset of `q` vanish on the fields of the cosets has no vertices at the waves of `q`
  on the fibres off `ℤq`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`, `S-eq:vertex-symbols`,
  `S-lem:top-representation`.
-/

@[expose] public section

open Filter Finset Matrix Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Linear maps of the fields -/

section Extend

variable {β E M : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup M] [Module ℝ M]
  [Module ℂ M] [IsScalarTower ℝ ℂ M]

/-- **A linear map of the fields along a matrix, at the complex fields**:
`(L ∘ M)~[w ⊗ X] = L̃[(Mw) ⊗ X]`. -/
theorem extendSingle_comp_fieldMatrixMap (L : (β → E) →ₗ[ℝ] M) (A : Matrix β β ℝ) (X : E)
    (w : β → ℂ) :
    (L ∘ₗ (fieldMatrixMap E A : (β → E) →ₗ[ℝ] β → E)).extendSingle X w =
      L.extendSingle X ((A.map (↑) : Matrix β β ℂ) *ᵥ w) := by
  simp only [LinearMap.extendSingle_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    fieldMatrixMap_single, map_sum, map_smul, smul_sum, mulVec, dotProduct, map_apply, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [← algebraMap_smul ℂ (A c b), smul_smul, mul_comm]
  rfl

/-- **A bilinear map of the fields along a matrix, at two complex fields**:
`L(M ·, M ·)~[w ⊗ X, w' ⊗ X] = L̃[(Mw) ⊗ X, (Mw') ⊗ X]`. -/
theorem extendSingle₂_compl₁₂_fieldMatrixMap (L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M)
    (A : Matrix β β ℝ) (X : E) (w w' : β → ℂ) :
    LinearMap.extendSingle₂ (L.compl₁₂ (fieldMatrixMap E A : (β → E) →ₗ[ℝ] β → E)
        (fieldMatrixMap E A : (β → E) →ₗ[ℝ] β → E)) X w w' =
      LinearMap.extendSingle₂ L X ((A.map (↑) : Matrix β β ℂ) *ᵥ w)
        ((A.map (↑) : Matrix β β ℂ) *ᵥ w') := by
  let T : (β → E) →ₗ[ℝ] M :=
    { toFun u := (L u).extendSingle X ((A.map (↑) : Matrix β β ℂ) *ᵥ w')
      map_add' u v := by simp [LinearMap.extendSingle_apply, sum_add_distrib]
      map_smul' c u := by simp [LinearMap.extendSingle_apply, smul_sum, smul_comm c] }
  rw [LinearMap.extendSingle₂_eq_extendSingle, LinearMap.extendSingle₂_eq_extendSingle]
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) (extendSingle_comp_fieldMatrixMap T A X w)
  exact congrArg (w b • ·) (extendSingle_comp_fieldMatrixMap _ A X w')

end Extend

/-! ### The vertices along a matrix -/

section Vertex

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁]
  [Module ℂ W₁] (e : RealForm V V₁) (e' : RealForm W W₁) {A : (β → E) → V →L[ℝ] W}

/-- **The vertex of first order along a matrix**: the vertex of `B ↦ A(MB)` at `w ⊗ X` is that of
`A` at `(Mw) ⊗ X`, for `A` differentiable at `0`. -/
theorem complexVertex_comp_fieldMatrixMap (hA : DifferentiableAt ℝ A 0) (M : Matrix β β ℝ)
    (X : E) (w : β → ℂ) :
    complexVertex e e' (A ∘ fieldMatrixMap E M) X w =
      complexVertex e e' A X ((M.map (↑) : Matrix β β ℂ) *ᵥ w) := by
  have h : fderiv ℝ (A ∘ fieldMatrixMap E M) 0 = fderiv ℝ A 0 ∘L fieldMatrixMap E M := by
    rw [fderiv_comp 0 (by rwa [map_zero]) (fieldMatrixMap E M).differentiableAt,
      (fieldMatrixMap E M).fderiv, map_zero]
  rw [complexVertex, complexVertex, ← extendSingle_comp_fieldMatrixMap, h]
  rfl

/-- **The vertex of second order along a matrix**: the vertex of `B ↦ A(MB)` at `w ⊗ X`, `w' ⊗ X`
is that of `A` at `(Mw) ⊗ X`, `(Mw') ⊗ X`, for `A` of class `C²` at `0`. -/
theorem complexVertex₂_comp_fieldMatrixMap (hA : ContDiffAt ℝ 2 A 0) (M : Matrix β β ℝ)
    (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' (A ∘ fieldMatrixMap E M) X w w' =
      complexVertex₂ e e' A X ((M.map (↑) : Matrix β β ℂ) *ᵥ w)
        ((M.map (↑) : Matrix β β ℂ) *ᵥ w') := by
  rw [complexVertex₂, complexVertex₂, ← extendSingle₂_compl₁₂_fieldMatrixMap]
  congr 1
  refine LinearMap.ext₂ fun u v ↦ ?_
  have h := (fieldMatrixMap E M).fderiv_fderiv_comp_right_apply (g := A) (x := 0)
    (by rwa [map_zero]) u v
  rw [map_zero] at h
  exact congrArg (fun T : V →L[ℝ] W ↦ e.extendHom e' (T : V →ₗ[ℝ] W)) h

end Vertex

/-! ### The fields of the cosets -/

section PlaneWave

variable {K : ℕ} [NeZero K] {E V W V₁ W₁ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) {A : (Fin 4 × Site K → E) → V →L[ℝ] W}

/-- The average over `T_p` fixes the plane waves of `q` (`translationAverage_mulVec_planeWaveField`
at the kernel of the plane wave). -/
private theorem translationAverage_ker_mulVec_planeWaveField (q : Site K) (c : Fin 4 → ℂ) :
    ((translationAverage (planeWave q).ker).map (↑) : Matrix _ _ ℂ) *ᵥ planeWaveField q c =
      planeWaveField q c :=
  translationAverage_mulVec_planeWaveField _ (fun _ hs ↦ AddChar.mem_ker.1 hs) c

/-- The average over `T_p` fixes the conjugate plane waves of `q`, which are plane waves of `-q`. -/
private theorem translationAverage_ker_mulVec_star_planeWaveField (q : Site K) (c : Fin 4 → ℂ) :
    ((translationAverage (planeWave q).ker).map (↑) : Matrix _ _ ℂ) *ᵥ star (planeWaveField q c) =
      star (planeWaveField q c) := by
  rw [star_planeWaveField]
  refine translationAverage_mulVec_planeWaveField _ (fun s hs ↦ ?_) _
  rw [planeWave_neg, AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.mem_ker.1 hs, inv_one]

/-- **The vertex of first order at the plane wave of `q` sees only the fields of the cosets `ℤp`**
(Supplement `S-sec:symbols`, "Cosets"): it is that of `A ∘ P_q`, with `P_q` the average over the
translations which fix the plane wave (`planeWaveAverage`), for `A` differentiable at `0`. -/
theorem complexVertex_comp_planeWaveAverage (hA : DifferentiableAt ℝ A 0) (q : Site K) (X : E)
    (c : Fin 4 → ℂ) :
    complexVertex e e' (A ∘ planeWaveAverage E q) X (planeWaveField q c) =
      complexVertex e e' A X (planeWaveField q c) := by
  rw [planeWaveAverage, complexVertex_comp_fieldMatrixMap e e' hA,
    translationAverage_ker_mulVec_planeWaveField]

/-- **The vertex of first order at the conjugate plane wave of `q` sees only the fields of the
cosets `ℤp`** (`complexVertex_comp_planeWaveAverage`). -/
theorem complexVertex_star_comp_planeWaveAverage (hA : DifferentiableAt ℝ A 0) (q : Site K)
    (X : E) (c : Fin 4 → ℂ) :
    complexVertex e e' (A ∘ planeWaveAverage E q) X (star (planeWaveField q c)) =
      complexVertex e e' A X (star (planeWaveField q c)) := by
  rw [planeWaveAverage, complexVertex_comp_fieldMatrixMap e e' hA,
    translationAverage_ker_mulVec_star_planeWaveField]

/-- **The mixed vertex of second order at the plane waves of `q` sees only the fields of the cosets
`ℤp`** (Supplement `S-sec:symbols`, "Cosets"): it is that of `A ∘ P_q`, for `A` of class `C²` at
`0`. -/
theorem complexVertex₂_star_comp_planeWaveAverage (hA : ContDiffAt ℝ 2 A 0) (q : Site K) (X : E)
    (c c' : Fin 4 → ℂ) :
    complexVertex₂ e e' (A ∘ planeWaveAverage E q) X (star (planeWaveField q c))
        (planeWaveField q c') =
      complexVertex₂ e e' A X (star (planeWaveField q c)) (planeWaveField q c') := by
  rw [planeWaveAverage, complexVertex₂_comp_fieldMatrixMap e e' hA,
    translationAverage_ker_mulVec_star_planeWaveField, translationAverage_ker_mulVec_planeWaveField]

end PlaneWave

/-! ### Families which vanish on the blocks off the coset of `q` -/

section Blocks

variable {K : ℕ} [NeZero K] {D D' Y Y' E V W V' W' : Type*} [AddAction (Site K) Y]
  [AddAction (Site K) Y'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  (c : AddAction.FundamentalChart (Site K) D Y) (c' : AddAction.FundamentalChart (Site K) D' Y')
  {ρ : Representation ℝ (Multiplicative (Site K)) V} {e : RealForm V (Y → V')}
  (e' : RealForm W (Y' → W')) {A : (Fin 4 × Site K → E) → V →L[ℝ] W} {q q' : Site K}

/-- The map `T ↦ T P₀ - T` of the operators, whose kernel are the operators which factor through
the real Bloch projection `P₀` onto the coset `ℤψ_q`. -/
private def cosetDefect (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : Representation ℝ (Multiplicative (Site K)) V) (q : Site K) :
    (V →L[ℝ] W) →L[ℝ] V →L[ℝ] W :=
  (ContinuousLinearMap.compL ℝ V V W).flip (LinearMap.toContinuousLinearMap
    (ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0))) - ContinuousLinearMap.id ℝ _

private theorem cosetDefect_eq_zero_iff (T : V →L[ℝ] W) : cosetDefect W ρ q T = 0 ↔
    (T : V →ₗ[ℝ] W) ∘ₗ ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0) = T := by
  rw [cosetDefect, _root_.sub_apply, sub_eq_zero]
  exact ContinuousLinearMap.coe_inj.symm

omit [FiniteDimensional ℝ E] in
/-- **The vertices of first order of a family which vanishes on the blocks off `ℤψ_q` vanish on the
fibres off `ℤq`** (Supplement `S-sec:symbols`, "Cosets"): if `A(B) = A(B) P₀` for the fields `B`
near `0`, with `P₀` the real Bloch projection onto the coset `ℤψ_q`, the fibre at `q' ∉ ℤq` of
every vertex of `A` is `0`.  The hypothesis holds where `A(B)` commutes with `T_p` and its blocks
other than that of `ℤψ_q` vanish
(`Representation.IsKerIntertwining.comp_realBlochProj_of_blochBlockMap_eq_zero`). -/
theorem blochFibre_complexVertex_eq_zero_of_comp_realBlochProj
    (hρ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (hq' : q' ∉ AddSubgroup.zmultiples q) (hA : DifferentiableAt ℝ A 0)
    (h : ∀ᶠ B in 𝓝 0, (A B : V →ₗ[ℝ] W) ∘ₗ
      ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0) = A B)
    (X : E) (w : Fin 4 × Site K → ℂ) :
    blochFibre c c' (planeWave q') (complexVertex e e' A X w) = 0 := by
  have hd (u) : cosetDefect W ρ q (fderiv ℝ A 0 u) = 0 := by
    have h0 : (fun B ↦ cosetDefect W ρ q (A B)) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      h.mono fun B hB ↦ (cosetDefect_eq_zero_iff _).2 hB
    have := congr($(((cosetDefect W ρ q).hasFDerivAt.comp 0 hA.hasFDerivAt).fderiv) u)
    rw [← ContinuousLinearMap.comp_apply, ← this]
    exact congr($(h0.fderiv_eq) u).trans (by simp)
  refine LinearMap.ext fun v ↦ ?_
  have hb (u) := congr($(blochFibre_extendHom_eq_zero_of_comp_realBlochProj c c' (e' := e') hρ
    ((cosetDefect_eq_zero_iff _).1 (hd u)) hq') v)
  simp only [blochFibre_apply, LinearMap.zero_apply] at hb ⊢
  simp only [complexVertex_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hb,
    smul_zero, sum_const_zero]

omit [FiniteDimensional ℝ E] in
/-- **The vertices of second order of a family which vanishes on the blocks off `ℤψ_q` vanish on
the fibres off `ℤq`** (`blochFibre_complexVertex_eq_zero_of_comp_realBlochProj`), for `A` of class
`C²` at `0`. -/
theorem blochFibre_complexVertex₂_eq_zero_of_comp_realBlochProj
    (hρ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (hq' : q' ∉ AddSubgroup.zmultiples q) (hA : ContDiffAt ℝ 2 A 0)
    (h : ∀ᶠ B in 𝓝 0, (A B : V →ₗ[ℝ] W) ∘ₗ
      ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0) = A B)
    (X : E) (w w' : Fin 4 × Site K → ℂ) :
    blochFibre c c' (planeWave q') (complexVertex₂ e e' A X w w') = 0 := by
  have hd (u u') : cosetDefect W ρ q (fderiv ℝ (fderiv ℝ A) 0 u u') = 0 := by
    have h0 : (fun B ↦ cosetDefect W ρ q (A B)) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      h.mono fun B hB ↦ (cosetDefect_eq_zero_iff _).2 hB
    rw [← (cosetDefect W ρ q).fderiv_fderiv_comp_left_apply hA, h0.fderiv.fderiv_eq]
    simp
  refine LinearMap.ext fun v ↦ ?_
  have hb (u u') := congr($(blochFibre_extendHom_eq_zero_of_comp_realBlochProj c c' (e' := e') hρ
    ((cosetDefect_eq_zero_iff _).1 (hd u u')) hq') v)
  simp only [blochFibre_apply, LinearMap.zero_apply] at hb ⊢
  simp only [complexVertex₂_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    hb, smul_zero, sum_const_zero]

/-- **An identity on the blocks off `ℤψ_q` at the fields of the cosets is one of the vertices**,
here of first order at the plane wave of `q`: if `A(P_q B) = A(P_q B) P₀` for `B` near `0`, the
vertex of `A` at the wave of `q` vanishes on the fibres off `ℤq`
(`complexVertex_comp_planeWaveAverage`, `blochFibre_complexVertex_eq_zero_of_comp_realBlochProj`).
For the difference of two families this compares their vertices. -/
theorem blochFibre_complexVertex_planeWaveField_eq_zero
    (hρ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (hq' : q' ∉ AddSubgroup.zmultiples q) (hA : DifferentiableAt ℝ A 0)
    (h : ∀ᶠ B in 𝓝 0, (A (planeWaveAverage E q B) : V →ₗ[ℝ] W) ∘ₗ
      ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0) = A (planeWaveAverage E q B))
    (X : E) (a : Fin 4 → ℂ) :
    blochFibre c c' (planeWave q') (complexVertex e e' A X (planeWaveField q a)) = 0 := by
  rw [← complexVertex_comp_planeWaveAverage e e' hA]
  exact blochFibre_complexVertex_eq_zero_of_comp_realBlochProj c c' e' hρ hq'
    (.comp 0 (by rwa [map_zero]) (planeWaveAverage E q).differentiableAt) h X _

/-- The first order at the conjugate plane wave of `q`
(`blochFibre_complexVertex_planeWaveField_eq_zero`). -/
theorem blochFibre_complexVertex_star_planeWaveField_eq_zero
    (hρ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (hq' : q' ∉ AddSubgroup.zmultiples q) (hA : DifferentiableAt ℝ A 0)
    (h : ∀ᶠ B in 𝓝 0, (A (planeWaveAverage E q B) : V →ₗ[ℝ] W) ∘ₗ
      ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0) = A (planeWaveAverage E q B))
    (X : E) (a : Fin 4 → ℂ) :
    blochFibre c c' (planeWave q') (complexVertex e e' A X (star (planeWaveField q a))) = 0 := by
  rw [← complexVertex_star_comp_planeWaveAverage e e' hA]
  exact blochFibre_complexVertex_eq_zero_of_comp_realBlochProj c c' e' hρ hq'
    (.comp 0 (by rwa [map_zero]) (planeWaveAverage E q).differentiableAt) h X _

/-- The mixed second order at the plane waves of `q`
(`blochFibre_complexVertex_planeWaveField_eq_zero`), for `A` of class `C²` at `0`. -/
theorem blochFibre_complexVertex₂_star_planeWaveField_eq_zero
    (hρ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (hq' : q' ∉ AddSubgroup.zmultiples q) (hA : ContDiffAt ℝ 2 A 0)
    (h : ∀ᶠ B in 𝓝 0, (A (planeWaveAverage E q B) : V →ₗ[ℝ] W) ∘ₗ
      ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0) = A (planeWaveAverage E q B))
    (X : E) (a b : Fin 4 → ℂ) :
    blochFibre c c' (planeWave q') (complexVertex₂ e e' A X (star (planeWaveField q a))
      (planeWaveField q b)) = 0 := by
  rw [← complexVertex₂_star_comp_planeWaveAverage e e' hA]
  exact blochFibre_complexVertex₂_eq_zero_of_comp_realBlochProj c c' e' hρ hq'
    (.comp 0 (by rwa [map_zero]) (planeWaveAverage E q).contDiff.contDiffAt) h X _ _

end Blocks

end CoreLean.WilsonLoop
