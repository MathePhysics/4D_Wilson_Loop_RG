module

public import CoreLean.RemJac
public import CoreLean.RetainedHaarFormula
public import CoreLean.RetainedUnitAverageComplex

@[expose] public section

/-! # Determinants on `𝔤^c` under conjugation

`lem:remainder-local`(ii), invariance: "determinants and `σ` are invariant under conjugation". The determinants of the
Jacobian terms are taken in the coordinates `coordC` along the complex basis `vR` of `𝔤^c`:
* `span_ℂ(vR) = 𝔤^c` (`mem_spanC_iff`), and the coordinates are those of the basis `Basis.span` (`repr_span`);
* for a map preserving `𝔤^c`, `detLie` is the complex determinant of its restriction to `𝔤^c` (`detLie_eq_det`), so it is
  invariant under conjugation by maps preserving `𝔤^c` (`detLie_conj`);
* `φ(ad_W)` preserves `𝔤^c` for `W ∈ 𝔤^c`, `𝔤^c` being closed under the commutator and closed (`phiAd_mem_lieC`);
* hence `detC(Ad_uZ) = detC(Z)` for `u ∈ G^c` and `Z ∈ 𝔤^c` (`detC_Ad`, from `phiAd_Ad`).
* `mem_spanC_iff`, `repr_span`, `detLie_eq_det`, `detLie_conj`, `phiAd_mem_lieC`, `detC_Ad`. -/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **`span_ℂ(vR) = 𝔤^c`.** -/
theorem mem_spanC_iff {X : Mat} : X ∈ spanC hG ↔ X ∈ G.lieC := by
  constructor
  · intro hX
    exact (Submodule.span_le (p := G.lieCSubmodule hG)).2
      (by rintro _ ⟨j, rfl⟩; exact GaugeGroup.lie_subset_lieC (vR_mem hG j)) hX
  · -- `𝔤 ⊆ span_ℂ(vR)`, through the real basis
    have key : ∀ A ∈ G.lie, A ∈ spanC hG := by
      intro A hA
      have e : A = ((∑ j, (bR hG).repr (⟨A, hA⟩ : ↥(lieSub hG)) j • bR hG j : ↥(lieSub hG)) : Mat) :=
        (congrArg Subtype.val ((bR hG).sum_repr (⟨A, hA⟩ : ↥(lieSub hG)))).symm
      rw [e, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, ← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rintro ⟨A, hA, B, hB, rfl⟩
    exact Submodule.add_mem _ (key A hA) (Submodule.smul_mem _ _ (key B hB))

/-- The coordinates of `linearIndependent_vR` are those of the basis `Basis.span`. -/
theorem repr_span (x : ↥(spanC hG)) :
    (Module.Basis.span (linearIndependent_vR hG)).repr x = (linearIndependent_vR hG).repr x := by
  refine LinearMap.congr_fun (f := ((Module.Basis.span (linearIndependent_vR hG)).repr :
      ↥(spanC hG) →ₗ[ℂ] (Fin (Module.finrank ℝ ↥(lieSub hG)) →₀ ℂ)))
    (g := (linearIndependent_vR hG).repr) ((Module.Basis.span (linearIndependent_vR hG)).ext fun i => ?_) x
  rw [LinearEquiv.coe_coe, Module.Basis.repr_self]
  exact ((linearIndependent_vR hG).repr_eq_single i _ (Module.Basis.coe_span_apply _ i)).symm

/-- **On maps preserving `𝔤^c`, `detLie` is the complex determinant of the restriction to `𝔤^c`.** -/
theorem detLie_eq_det (M : Mat →L[ℂ] Mat) (hM : ∀ Z ∈ spanC hG, M Z ∈ spanC hG) :
    detLie hG M = LinearMap.det ((M : Mat →ₗ[ℂ] Mat).restrict hM) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.span (linearIndependent_vR hG))]
  unfold detLie
  congr 1
  ext i j
  rw [Matrix.of_apply, LinearMap.toMatrix_apply, repr_span]
  have hmem : M (vR hG j) ∈ spanC hG := hM _ (Submodule.subset_span ⟨j, rfl⟩)
  have e1 : projC hG (M (vR hG j)) = ⟨M (vR hG j), hmem⟩ := projC_coe hG ⟨M (vR hG j), hmem⟩
  have e2 : (M : Mat →ₗ[ℂ] Mat).restrict hM (Module.Basis.span (linearIndependent_vR hG) j) =
      ⟨M (vR hG j), hmem⟩ := Subtype.ext (by
        rw [LinearMap.restrict_coe_apply, Module.Basis.coe_span_apply]; rfl)
  show (linearIndependent_vR hG).repr (projC hG (M (vR hG j))) i = _
  rw [e1, e2]

/-- **`detLie` is invariant under conjugation** by maps preserving `𝔤^c`. -/
theorem detLie_conj (M P Q : Mat →L[ℂ] Mat) (hM : ∀ Z ∈ G.lieC, M Z ∈ G.lieC) (hP : ∀ Z ∈ G.lieC, P Z ∈ G.lieC)
    (hQ : ∀ Z ∈ G.lieC, Q Z ∈ G.lieC) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    detLie hG (P * M * Q) = detLie hG M := by
  have hM' : ∀ Z ∈ spanC hG, M Z ∈ spanC hG := fun Z hZ =>
    (mem_spanC_iff hG).2 (hM Z ((mem_spanC_iff hG).1 hZ))
  have hP' : ∀ Z ∈ spanC hG, P Z ∈ spanC hG := fun Z hZ =>
    (mem_spanC_iff hG).2 (hP Z ((mem_spanC_iff hG).1 hZ))
  have hQ' : ∀ Z ∈ spanC hG, Q Z ∈ spanC hG := fun Z hZ =>
    (mem_spanC_iff hG).2 (hQ Z ((mem_spanC_iff hG).1 hZ))
  have hPMQ : ∀ Z ∈ spanC hG, (P * M * Q) Z ∈ spanC hG := fun Z hZ => hP' _ (hM' _ (hQ' _ hZ))
  rw [detLie_eq_det hG _ hPMQ, detLie_eq_det hG M hM']
  let e : ↥(spanC hG) ≃ₗ[ℂ] ↥(spanC hG) :=
    LinearEquiv.ofLinear ((P : Mat →ₗ[ℂ] Mat).restrict hP') ((Q : Mat →ₗ[ℂ] Mat).restrict hQ')
      (LinearMap.ext fun x => Subtype.ext (by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrict_coe_apply, LinearMap.id_coe, id_eq,
          ContinuousLinearMap.coe_coe]
        exact congrArg (fun T : Mat →L[ℂ] Mat => T (x : Mat)) hPQ))
      (LinearMap.ext fun x => Subtype.ext (by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrict_coe_apply, LinearMap.id_coe, id_eq,
          ContinuousLinearMap.coe_coe]
        exact congrArg (fun T : Mat →L[ℂ] Mat => T (x : Mat)) hQP))
  have hconj : ((P * M * Q : Mat →L[ℂ] Mat) : Mat →ₗ[ℂ] Mat).restrict hPMQ =
      (e : ↥(spanC hG) →ₗ[ℂ] ↥(spanC hG)) ∘ₗ (M : Mat →ₗ[ℂ] Mat).restrict hM' ∘ₗ
        (e.symm : ↥(spanC hG) →ₗ[ℂ] ↥(spanC hG)) := LinearMap.ext fun x => Subtype.ext rfl
  rw [hconj, LinearMap.det_conj]

include hG in
/-- **`φ(ad_W)` preserves `𝔤^c`** for `W ∈ 𝔤^c`. -/
theorem phiAd_mem_lieC {W : Mat} (hW : W ∈ G.lieC) {V : Mat} (hV : V ∈ G.lieC) : phiAd W V ∈ G.lieC := by
  set T : Mat →L[ℂ] Mat := -BakerCampbellHausdorff.ad ℂ (Complex.I • W) with hTd
  have hT : ∀ Y ∈ G.lieC, T Y ∈ G.lieC := fun Y hY => by
    have e : T Y = -(Complex.I • (W * Y - Y * W)) := by
      simp only [hTd, ContinuousLinearMap.neg_apply, BakerCampbellHausdorff.ad, ContinuousLinearMap.sub_apply,
        BakerCampbellHausdorff.mulLeft_apply, BakerCampbellHausdorff.mulRight_apply, smul_mul_assoc,
        mul_smul_comm, smul_sub]
    rw [e]
    exact (G.lieCSubmodule hG).neg_mem ((G.lieCSubmodule hG).smul_mem _
      (GaugeGroup.commutator_mem_lieC hG hW hY))
  have hpow : ∀ k : ℕ, (T ^ k) V ∈ G.lieC := fun k => by
    induction k with
    | zero => simpa using hV
    | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact hT _ ih
  have hs := (BakerCampbellHausdorff.hasSum_expSubOneDiv (𝕂 := ℂ) T).mapL (ContinuousLinearMap.apply ℂ Mat V)
  refine (isClosed_lieC hG).mem_of_tendsto hs (Eventually.of_forall fun s => ?_)
  refine (G.lieCSubmodule hG).sum_mem fun k _ => ?_
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply]
  exact (G.lieCSubmodule hG).smul_mem _ (hpow k)

/-- **`detC` is invariant under `Ad_u`**, `u ∈ G^c`, on `𝔤^c`. -/
theorem detC_Ad {u : GLN} (hu : u ∈ G.complexified) {Z : Mat} (hZ : Z ∈ G.lieC) :
    detC hG (Ad u Z) = detC hG Z := by
  have hPQ : (AdCLE u : Mat →L[ℂ] Mat) * ((AdCLE u).symm : Mat →L[ℂ] Mat) = 1 :=
    ContinuousLinearMap.ext fun V => (AdCLE u).apply_symm_apply V
  have hQP : ((AdCLE u).symm : Mat →L[ℂ] Mat) * (AdCLE u : Mat →L[ℂ] Mat) = 1 :=
    ContinuousLinearMap.ext fun V => (AdCLE u).symm_apply_apply V
  show detLie hG (phiAd (Ad u Z)) = detLie hG (phiAd Z)
  rw [phiAd_Ad]
  refine detLie_conj hG _ _ _ (fun V hV => phiAd_mem_lieC hG hZ hV)
    (fun V hV => GaugeGroup.Ad_mem_lieC hG hu hV) (fun V hV => ?_) hPQ hQP
  exact GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem hu) hV

end RetainedUnit
end CoreLean
