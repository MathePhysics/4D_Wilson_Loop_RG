module

public import CoreLean.RemJacQuad
public import CoreLean.RemDetConj
public import CoreLean.RemChartWGauge

@[expose] public section

/-! # The invariance of the Jacobian terms

`lem:remainder-local`(ii), invariance: "determinants and `σ` are invariant under conjugation". Under a complex gauge
transformation `w` of `T^{(j)}` with values in `G^c`:
* where `D̃` at `W^w` near `B^w` is `Ad_{w(c₋)}` of `D̃` at `W` (`Dt_gauge` on a neighbourhood), its derivative
  `K_c` in the value at `b₀(c)` is conjugated, `K_c(W^w, B^w) = Ad_{w(c₋)}K_c(W, B)Ad_{w(b₀₋)}^{-1}` (`KcW_gauge`, the
  chain rule for the continuous linear equivalences `Ad`); with `(Lq_c)⁻¹` covariant (`qinv_gauge`),
  `I − (Lq_c)⁻¹K_c` is conjugated by `Ad_{w(b₀₋)}`, and its determinant on `𝔤^c` is unchanged where `(Lq_c)⁻¹K_c`
  preserves `𝔤^c` (`detLie_conj`): `J_c` is invariant (`JcW_gauge`);
* `J_b = log detC(B'(b))` is invariant where `B'` is covariant with values in `𝔤^c` (`detC_Ad`; `jac_inr_gauge`);
* `jacRW_gauge` collects the two.
* `KcW_gauge`, `JcW_gauge`, `jac_inr_gauge`, `jacRW_gauge`. -/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput) {h m k j : ℕ}

/-- **`K_c` is conjugated** where `D̃` at `W^w` near `B^w` is `Ad_{w(c₋)}` of `D̃` at `W`. -/
theorem KcW_gauge (cset : Finset (Fin 4 × CoarseL h m k j)) (rM : ℝ) (W : Config N (nn h m k j))
    (w : Site (nn h m k j) → GLN) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j)
    (hD : (fun Y : Mat => DsetW cset (W.gauge w) (a7 h rM) (AdF w B + deltaB (cb h m k j c) Y) c) =ᶠ[𝓝 0]
      fun Y => Ad (w (cm h m k j c))
        (DsetW cset W (a7 h rM) (B + deltaB (cb h m k j c) (Ad (w (cb h m k j c).2)⁻¹ Y)) c)) :
    KcW cset rM (W.gauge w) (AdF w B) c =
      (AdCLE (w (cm h m k j c)) : Mat →L[ℂ] Mat).comp
        ((KcW cset rM W B c).comp ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat)) := by
  unfold KcW
  rw [hD.fderiv_eq]
  have e : (fun Y : Mat => Ad (w (cm h m k j c))
      (DsetW cset W (a7 h rM) (B + deltaB (cb h m k j c) (Ad (w (cb h m k j c).2)⁻¹ Y)) c)) =
      (AdCLE (w (cm h m k j c))) ∘ ((fun Y : Mat => DsetW cset W (a7 h rM) (B + deltaB (cb h m k j c) Y) c) ∘
        (AdCLE (w (cb h m k j c).2)).symm) := rfl
  rw [e, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv, map_zero]

/-- **`J_c` is invariant** where `K_c` is conjugated and `(Lq_c)⁻¹K_c` preserves `𝔤^c`. -/
theorem JcW_gauge [NeZero N] (cset : Finset (Fin 4 × CoarseL h m k j)) (rM : ℝ) (hn : 4 * h + 2 ≤ nn h m k j)
    (W : Config N (nn h m k j)) (w : Site (nn h m k j) → GLN) (B B' : Form1 N (nn h m k j))
    (c : Fin 4 × CoarseL h m k j) (hw : w (cb h m k j c).2 ∈ G.complexified)
    (hK : KcW cset rM (W.gauge w) B' c =
      (AdCLE (w (cm h m k j c)) : Mat →L[ℂ] Mat).comp
        ((KcW cset rM W B c).comp ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat)))
    (hpres : ∀ Z ∈ G.lieC, (qinvW W c).comp (KcW cset rM W B c) Z ∈ G.lieC) :
    JcW hG cset rM (W.gauge w) B' c = JcW hG cset rM W B c := by
  unfold JcW
  refine congrArg Complex.log ?_
  have hPQ : (AdCLE (w (cb h m k j c).2) : Mat →L[ℂ] Mat) * ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat) = 1 :=
    ContinuousLinearMap.ext fun V => (AdCLE (w (cb h m k j c).2)).apply_symm_apply V
  have hQP : ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat) * (AdCLE (w (cb h m k j c).2) : Mat →L[ℂ] Mat) = 1 :=
    ContinuousLinearMap.ext fun V => (AdCLE (w (cb h m k j c).2)).symm_apply_apply V
  -- `I − (Lq_c)⁻¹K_c` at `W^w` is `P(I − (Lq_c)⁻¹K_c)Q`
  have hconj : ContinuousLinearMap.id ℂ Mat - (qinvW (W.gauge w) c).comp (KcW cset rM (W.gauge w) B' c) =
      (AdCLE (w (cb h m k j c).2) : Mat →L[ℂ] Mat) * (ContinuousLinearMap.id ℂ Mat - (qinvW W c).comp (KcW cset rM W B c)) * ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat) := by
    refine ContinuousLinearMap.ext fun Z => ?_
    rw [hK]
    have e := qinv_gauge hn W w (cm h m k j c) c.1 (KcW cset rM W B c ((AdCLE (w (cb h m k j c).2)).symm Z))
    have e' : (AdCLE (w (cm h m k j c))) (KcW cset rM W B c ((AdCLE (w (cb h m k j c).2)).symm Z)) =
        Ad (w (cm h m k j c)) (KcW cset rM W B c ((AdCLE (w (cb h m k j c).2)).symm Z)) := rfl
    have e1 : (qinvW (W.gauge w) c).comp ((AdCLE (w (cm h m k j c)) : Mat →L[ℂ] Mat).comp
        ((KcW cset rM W B c).comp ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat))) Z =
        Ad (w (cb h m k j c).2) (qinvW W c (KcW cset rM W B c ((AdCLE (w (cb h m k j c).2)).symm Z))) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [e']
      exact e
    have e2 : ((AdCLE (w (cb h m k j c).2) : Mat →L[ℂ] Mat) * (ContinuousLinearMap.id ℂ Mat - (qinvW W c).comp (KcW cset rM W B c)) * ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat)) Z =
        Z - Ad (w (cb h m k j c).2) (qinvW W c (KcW cset rM W B c ((AdCLE (w (cb h m k j c).2)).symm Z))) := by
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, e1, e2]
  rw [hconj]
  refine detLie_conj hG _ (AdCLE (w (cb h m k j c).2) : Mat →L[ℂ] Mat) ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat) (fun Z hZ => ?_) (fun Z hZ => GaugeGroup.Ad_mem_lieC hG hw hZ)
    (fun Z hZ => GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem hw) hZ) hPQ hQP
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
  exact (G.lieCSubmodule hG).sub_mem hZ (hpres Z hZ)

/-- **`J_b` is invariant** where `B'` is covariant with values in `𝔤^c`. -/
theorem jac_inr_gauge [NeZero N] (b : Fin 4 × FineL h m k j) (w : Site (nn h m k j) → GLN)
    (hw : w b.2 ∈ G.complexified) (X X' : Form1 N (nn h m k j)) (hX : X' = AdF w X) (hmem : X b.1 b.2 ∈ G.lieC) :
    Complex.log (detC hG (X' b.1 b.2)) = Complex.log (detC hG (X b.1 b.2)) := by
  rw [hX]
  show Complex.log (detC hG (Ad (w b.2) (X b.1 b.2))) = _
  rw [detC_Ad hG hw hmem]

/-- **The Jacobian terms are invariant**: `J_c` and `J_b` at `(W^w, A')` equal those at `(W, A)` where
`B'` is covariant with values in `𝔤^c`, `K_c` is conjugated and `(Lq_c)⁻¹K_c` preserves `𝔤^c`. -/
theorem jacRW_gauge [NeZero N] (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (rM : ℝ) (hn : 4 * h + 2 ≤ nn h m k j) (W : Config N (nn h m k j)) (w : Site (nn h m k j) → GLN)
    (hw : ∀ z, w z ∈ G.complexified) (g : ℝ) (A A' : Form1 N (nn h m k j))
    (hB : BprimeW cset bset rM (W.gauge w) ((g : ℂ) • A') = AdF w (BprimeW cset bset rM W ((g : ℂ) • A)))
    (hmem : ∀ μ z, BprimeW cset bset rM W ((g : ℂ) • A) μ z ∈ G.lieC)
    (hK : ∀ c, KcW cset rM (W.gauge w) (CmapW cset bset (W.gauge w) ((g : ℂ) • A')) c =
      (AdCLE (w (cm h m k j c)) : Mat →L[ℂ] Mat).comp
        ((KcW cset rM W (CmapW cset bset W ((g : ℂ) • A)) c).comp ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat)))
    (hpres : ∀ c, ∀ Z ∈ G.lieC, (qinvW W c).comp (KcW cset rM W (CmapW cset bset W ((g : ℂ) • A)) c) Z ∈ G.lieC)
    (r : (Fin 4 × CoarseL h m k j) ⊕ (Fin 4 × FineL h m k j)) :
    jacRW hG cset bset rM (W.gauge w) g r A' = jacRW hG cset bset rM W g r A := by
  rcases r with c | b
  · exact JcW_gauge hG cset rM hn W w _ _ c (hw _) (hK c) (hpres c)
  · exact jac_inr_gauge hG b w (hw _) _ _ hB (hmem b.1 b.2)

end RetainedUnit
end CoreLean
