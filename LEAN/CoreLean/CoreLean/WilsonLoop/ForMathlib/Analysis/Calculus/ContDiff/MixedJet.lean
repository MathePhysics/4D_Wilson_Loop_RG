module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# Functions of two variables with the same mixed jet

Two functions `f`, `g` of a pair `(x, y)` have the same mixed jet at `0` if their values, their
derivatives and their mixed second derivatives `∂ₓ∂_y` at `0` agree.  The relation is kept by pairs
and by composition with a function of class `C²`, so by sums, products and inverses.  It allows a
function of `x` alone to be replaced by its expansion to the first order, in any expression built by
these operations, if only the mixed second derivative of the result matters.

## Main definitions

* `MixedJetEq f g`: `f` and `g` are of class `C²` at `0` and have the same mixed jet there.

## Main statements

* `MixedJetEq.comp_contDiffAt`, `MixedJetEq.prodMk`: the two rules; from them `MixedJetEq.add`,
  `.clm_comp`, `.clm_apply`.
* `MixedJetEq.comp_fst`: a function of `x` alone and its expansion to the first order.
* `MixedJetEq.comp_prodMap`: the composition with linear maps of the two variables.
-/

@[expose] public section

open scoped Topology

variable {X Y F G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **The functions `f`, `g` of two variables have the same mixed jet at `0`**: they are of class
`C²` there, and their values, derivatives and mixed second derivatives agree. -/
structure MixedJetEq (f g : X × Y → F) : Prop where
  contDiffAt_left : ContDiffAt ℝ 2 f 0
  contDiffAt_right : ContDiffAt ℝ 2 g 0
  apply_zero : f 0 = g 0
  fderiv_zero : fderiv ℝ f 0 = fderiv ℝ g 0
  fderiv_fderiv_zero : ∀ x y,
    fderiv ℝ (fderiv ℝ f) 0 (x, 0) (0, y) = fderiv ℝ (fderiv ℝ g) 0 (x, 0) (0, y)

namespace MixedJetEq

variable {f g h : X × Y → F} {f' g' : X × Y → G}

theorem refl (hf : ContDiffAt ℝ 2 f 0) : MixedJetEq f f :=
  ⟨hf, hf, rfl, rfl, fun _ _ ↦ rfl⟩

/-- Functions which agree near `0`. -/
theorem of_eventuallyEq (hf : ContDiffAt ℝ 2 f 0) (hfg : f =ᶠ[𝓝 0] g) : MixedJetEq f g :=
  ⟨hf, hf.congr_of_eventuallyEq hfg.symm, hfg.self_of_nhds, hfg.fderiv_eq,
    fun _ _ ↦ by rw [hfg.fderiv.fderiv_eq]⟩

theorem symm (hf : MixedJetEq f g) : MixedJetEq g f :=
  ⟨hf.2, hf.1, hf.3.symm, hf.4.symm, fun x y ↦ (hf.5 x y).symm⟩

theorem trans (hf : MixedJetEq f g) (hg : MixedJetEq g h) : MixedJetEq f h :=
  ⟨hf.1, hg.2, hf.3.trans hg.3, hf.4.trans hg.4, fun x y ↦ (hf.5 x y).trans (hg.5 x y)⟩

/-- **The rule of composition** with a function of class `C²`. -/
theorem comp_contDiffAt (hf : MixedJetEq f g) {Φ : F → G} (hΦ : ContDiffAt ℝ 2 Φ (f 0)) :
    MixedJetEq (fun p ↦ Φ (f p)) fun p ↦ Φ (g p) := by
  have hΦ' := hf.apply_zero ▸ hΦ
  refine ⟨hΦ.comp 0 hf.contDiffAt_left, hΦ'.comp 0 hf.contDiffAt_right, by rw [hf.apply_zero],
    ?_, fun x y ↦ ?_⟩
  · have h₁ := fderiv_comp (0 : X × Y) (hΦ.differentiableAt two_ne_zero)
      (hf.contDiffAt_left.differentiableAt two_ne_zero)
    have h₂ := fderiv_comp (0 : X × Y) (hΦ'.differentiableAt two_ne_zero)
      (hf.contDiffAt_right.differentiableAt two_ne_zero)
    simp only [Function.comp_def] at h₁ h₂
    rw [h₁, h₂, hf.apply_zero, hf.fderiv_zero]
  · have h₁ := fderiv_fderiv_comp_apply hΦ hf.contDiffAt_left (x, 0) (0, y)
    have h₂ := fderiv_fderiv_comp_apply hΦ' hf.contDiffAt_right (x, 0) (0, y)
    simp only [Function.comp_def] at h₁ h₂
    rw [h₁, h₂, hf.apply_zero, hf.fderiv_zero, hf.fderiv_fderiv_zero]

/-- **The rule of pairs.** -/
theorem prodMk (hf : MixedJetEq f g) (hf' : MixedJetEq f' g') :
    MixedJetEq (fun p ↦ (f p, f' p)) fun p ↦ (g p, g' p) := by
  have key {k : X × Y → F} {k' : X × Y → G} (hk : ContDiffAt ℝ 2 k 0) (hk' : ContDiffAt ℝ 2 k' 0) :
      fderiv ℝ (fun p ↦ (k p, k' p)) 0 = (fderiv ℝ k 0).prod (fderiv ℝ k' 0) ∧ ∀ u v,
        fderiv ℝ (fderiv ℝ fun p ↦ (k p, k' p)) 0 u v =
          (fderiv ℝ (fderiv ℝ k) 0 u v, fderiv ℝ (fderiv ℝ k') 0 u v) := by
    refine ⟨(hk.differentiableAt two_ne_zero).fderiv_prodMk (hk'.differentiableAt two_ne_zero),
      fun u v ↦ Prod.ext ?_ ?_⟩
    · exact ((ContinuousLinearMap.fst ℝ F G).fderiv_fderiv_comp_left_apply
        (hk.prodMk hk') u v).symm
    · exact ((ContinuousLinearMap.snd ℝ F G).fderiv_fderiv_comp_left_apply
        (hk.prodMk hk') u v).symm
  have h₁ := key hf.contDiffAt_left hf'.contDiffAt_left
  have h₂ := key hf.contDiffAt_right hf'.contDiffAt_right
  exact ⟨hf.contDiffAt_left.prodMk hf'.contDiffAt_left,
    hf.contDiffAt_right.prodMk hf'.contDiffAt_right, by rw [hf.apply_zero, hf'.apply_zero],
    by rw [h₁.1, h₂.1, hf.fderiv_zero, hf'.fderiv_zero], fun x y ↦ by
      rw [h₁.2, h₂.2, hf.fderiv_fderiv_zero, hf'.fderiv_fderiv_zero]⟩

/-- **The rule of composition with a function of two arguments.** -/
theorem comp₂_contDiffAt (hf : MixedJetEq f g) (hf' : MixedJetEq f' g') {Φ : F × G → H}
    (hΦ : ContDiffAt ℝ 2 Φ (f 0, f' 0)) :
    MixedJetEq (fun p ↦ Φ (f p, f' p)) fun p ↦ Φ (g p, g' p) :=
  (hf.prodMk hf').comp_contDiffAt hΦ

theorem add (hf : MixedJetEq f g) {f' g' : X × Y → F} (hf' : MixedJetEq f' g') :
    MixedJetEq (fun p ↦ f p + f' p) fun p ↦ g p + g' p :=
  hf.comp₂_contDiffAt hf' contDiff_add.contDiffAt

/-- **The rule for composites** of families of continuous linear maps. -/
theorem clm_comp {Γ Γ' : X × Y → G →L[ℝ] H} {A A' : X × Y → F →L[ℝ] G} (hΓ : MixedJetEq Γ Γ')
    (hA : MixedJetEq A A') : MixedJetEq (fun p ↦ Γ p ∘L A p) fun p ↦ Γ' p ∘L A' p :=
  hΓ.comp₂_contDiffAt hA (contDiff_fst.clm_comp contDiff_snd).contDiffAt

/-- The rule for the values of families of continuous linear maps. -/
theorem clm_apply {A A' : X × Y → F →L[ℝ] G} (hA : MixedJetEq A A') (hf : MixedJetEq f g) :
    MixedJetEq (fun p ↦ A p (f p)) fun p ↦ A' p (g p) :=
  hA.comp₂_contDiffAt hf (contDiff_fst.clm_apply contDiff_snd).contDiffAt

/-- **A function of the first variable may be replaced by its expansion to the first order.** -/
theorem comp_fst {k : X → F} (hk : ContDiffAt ℝ 2 k 0) :
    MixedJetEq (fun p : X × Y ↦ k p.1) fun p ↦ k 0 + fderiv ℝ k 0 p.1 := by
  set L := fderiv ℝ k 0 ∘L ContinuousLinearMap.fst ℝ X Y
  have hL : fderiv ℝ (fun p : X × Y ↦ k 0 + fderiv ℝ k 0 p.1) = fun _ ↦ L :=
    funext fun _ ↦ (L.hasFDerivAt.const_add (k 0)).fderiv
  have h₁ : HasFDerivAt (fun p : X × Y ↦ k p.1) L 0 :=
    HasFDerivAt.comp (0 : X × Y) (hk.differentiableAt two_ne_zero).hasFDerivAt hasFDerivAt_fst
  refine ⟨hk.comp (0 : X × Y) contDiffAt_fst, (contDiff_const.add L.contDiff).contDiffAt, by simp,
    by rw [hL, h₁.fderiv], fun x y ↦ ?_⟩
  have h₂ := (ContinuousLinearMap.fst ℝ X Y).fderiv_fderiv_comp_right_apply (g := k) (x := 0) hk
    (x, 0) (0, y)
  rw [hL, fderiv_const_apply]
  exact h₂.trans (by simp)

/-- **The rule of composition with linear maps of the two variables.** -/
theorem comp_prodMap {X' Y' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (h : MixedJetEq f g) (J : X' →L[ℝ] X)
    (J' : Y' →L[ℝ] Y) :
    MixedJetEq (fun p : X' × Y' ↦ f (J p.1, J' p.2)) fun p ↦ g (J p.1, J' p.2) := by
  set L := J.prodMap J'
  have hL : L 0 = 0 := map_zero L
  have hf : ContDiffAt ℝ 2 f (L 0) := hL ▸ h.contDiffAt_left
  have hg : ContDiffAt ℝ 2 g (L 0) := hL ▸ h.contDiffAt_right
  have hd {k : X × Y → F} (hk : ContDiffAt ℝ 2 k (L 0)) :
      fderiv ℝ (fun p ↦ k (L p)) 0 = fderiv ℝ k (L 0) ∘L L :=
    (HasFDerivAt.comp (0 : X' × Y') (hk.differentiableAt two_ne_zero).hasFDerivAt
      L.hasFDerivAt).fderiv
  refine ⟨hf.comp (0 : X' × Y') L.contDiff.contDiffAt, hg.comp (0 : X' × Y') L.contDiff.contDiffAt,
    ?_, ?_, fun x y ↦ ?_⟩
  · simpa [Prod.mk_zero_zero] using h.apply_zero
  · exact (hd hf).trans (((congrArg (· ∘L L) (hL ▸ h.fderiv_zero))).trans (hd hg).symm)
  · refine (L.fderiv_fderiv_comp_right_apply hf _ _).trans
      (Eq.trans ?_ (L.fderiv_fderiv_comp_right_apply hg _ _).symm)
    rw [hL]
    simpa [L] using h.fderiv_fderiv_zero (J x) (J' y)

end MixedJetEq
