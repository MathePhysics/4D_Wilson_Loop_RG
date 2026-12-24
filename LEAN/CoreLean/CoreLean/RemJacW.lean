module

public import CoreLean.RemJac2
public import CoreLean.RemChartW
public import CoreLean.PairDirichletQuadraticAnalytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! # The Jacobian terms at a configuration

`lem:remainder-local`(ii): the Jacobian terms `J_c = log det(I − (Lq_c)⁻¹K_c)` are holomorphic in the quadruple and in
`A`. With the maps at a configuration `W` and the bonds `c'` (`RemChartW`), `K_c = ∂_{b₀(c)}D̃(B)(c)` and `J_c` are
formed at `W` (`KcW`, `JcW`; `Jc σ = JcW … σ.Vref` by definition). Along a family `p ↦ (W(p), B(p))` with `(Lq_c)⁻¹`
holomorphic in `p` and `(p, B) ↦ D̃_{W(p)}(B)(c)` jointly holomorphic, `K_c` is the partial derivative of a jointly
holomorphic map (`partial_fderiv_joint_analyticAt`), and `J_c` is holomorphic where the determinant is off the
negative axis.
* `KcW`, `JcW`, `Jc_eq_W`, `JcW_analyticAt`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ}

/-- `K_c = ∂_{b₀(c)}D̃(B)(c)` at a configuration `W`. -/
def KcW (cset : Finset (Fin 4 × CoarseL h m k j)) (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j))
    (c : Fin 4 × CoarseL h m k j) : Mat →L[ℂ] Mat :=
  fderiv ℂ (fun Y : Mat => DsetW cset W (a7 h rM) (B + deltaB (cb h m k j c) Y) c) 0

/-- `J_c = log det(I − (Lq_c)⁻¹K_c(B))` at a configuration `W`. -/
def JcW (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL h m k j)) (rM : ℝ) (W : Config N (nn h m k j))
    (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) : ℂ :=
  Complex.log (detLie hG (ContinuousLinearMap.id ℂ Mat - (qinvW W c).comp (KcW cset rM W B c)))

/-- **The Jacobian term of a setting is the one at its reference configuration.** -/
theorem Jc_eq_W (σ : CoordSetting G (r0 h rM) h m k j) (hG : G.LieInput) (B : Form1 N (nn h m k j))
    (c : Fin 4 × CoarseL h m k j) : Jc σ hG B c = JcW hG σ.cset rM σ.Vref B c := rfl

/-- **`J_c` along a family is holomorphic**: if `p ↦ (Lq_c)⁻¹` at `W(p)` is holomorphic, `(p, B) ↦ D̃_{W(p)}(B)(c)` is
jointly holomorphic at `(p₀, B(p₀))`, `B` is holomorphic and the determinant at `p₀` lies off the negative axis. -/
theorem JcW_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (hG : G.LieInput)
    (cset : Finset (Fin 4 × CoarseL h m k j)) (rM : ℝ) (W : E → Config N (nn h m k j))
    (Bf : E → Form1 N (nn h m k j)) (p₀ : E) (hBf : AnalyticAt ℂ Bf p₀) {c : Fin 4 × CoarseL h m k j}
    (hc : c ∈ cset) (hq : AnalyticAt ℂ (fun p => qinvW (W p) c) p₀)
    (hDj : AnalyticAt ℂ (fun q : E × Form1 N (nn h m k j) => Dt (W q.1) (cm h m k j c) c.1 h (a7 h rM) q.2)
      (p₀, Bf p₀))
    (hslit : detLie hG (ContinuousLinearMap.id ℂ Mat - (qinvW (W p₀) c).comp (KcW cset rM (W p₀) (Bf p₀) c)) ∈
      Complex.slitPlane) :
    AnalyticAt ℂ (fun p => JcW hG cset rM (W p) (Bf p) c) p₀ := by
  -- the joint map `((p, B), Y) ↦ D̃_{W(p)}(B + δY)(c)`
  set f : (E × Form1 N (nn h m k j)) × Mat → Mat := fun r =>
    Dt (W r.1.1) (cm h m k j c) c.1 h (a7 h rM) (r.1.2 + deltaB (cb h m k j c) r.2) with hf
  have hfa : AnalyticAt ℂ f ((p₀, Bf p₀), 0) := by
    set L : ((E × Form1 N (nn h m k j)) × Mat) →L[ℂ] (E × Form1 N (nn h m k j)) :=
      (ContinuousLinearMap.fst ℂ _ _) + ((ContinuousLinearMap.inr ℂ E (Form1 N (nn h m k j))).comp
        ((deltaB (cb h m k j c)).comp (ContinuousLinearMap.snd ℂ _ _)))
    have hL : ∀ r : (E × Form1 N (nn h m k j)) × Mat, L r = (r.1.1, r.1.2 + deltaB (cb h m k j c) r.2) := fun r => by
      simp only [L, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply]
      exact Prod.ext (by rw [Prod.fst_add, add_zero]) (by rw [Prod.snd_add])
    have h0 : L ((p₀, Bf p₀), 0) = (p₀, Bf p₀) := by rw [hL, map_zero, add_zero]
    refine (AnalyticAt.comp_of_eq (g := fun q : E × Form1 N (nn h m k j) =>
      Dt (W q.1) (cm h m k j c) c.1 h (a7 h rM) q.2) (f := fun r => L r) hDj (L.analyticAt _) h0).congr
      (Filter.Eventually.of_forall fun r => ?_)
    show Dt (W (L r).1) (cm h m k j c) c.1 h (a7 h rM) (L r).2 = f r
    rw [hL]
  have hK := WalkLocal.partial_fderiv_joint_analyticAt hfa
  -- `K_c` at `(p, B(p))`
  have hKp : AnalyticAt ℂ (fun p => KcW cset rM (W p) (Bf p) c) p₀ := by
    have hin : AnalyticAt ℂ (fun p => ((p, Bf p), (0 : Mat))) p₀ :=
      (analyticAt_id.prod hBf).prod analyticAt_const
    refine (AnalyticAt.comp_of_eq (g := fun r : (E × Form1 N (nn h m k j)) × Mat =>
      fderiv ℂ (fun Y => f (r.1, Y)) r.2) hK hin rfl).congr (Filter.Eventually.of_forall fun p => ?_)
    show fderiv ℂ (fun Y => f ((p, Bf p), Y)) 0 = KcW cset rM (W p) (Bf p) c
    unfold KcW DsetW
    simp only [hc, ↓reduceIte, hf]
  have hM : AnalyticAt ℂ (fun p => ContinuousLinearMap.id ℂ Mat - (qinvW (W p) c).comp (KcW cset rM (W p) (Bf p) c))
      p₀ := analyticAt_const.sub (hq.clm_comp hKp)
  have hdet := analyticAt_detLie hG hM
  exact AnalyticAt.comp_of_eq (g := Complex.log) (f := fun p => detLie hG (ContinuousLinearMap.id ℂ Mat -
    (qinvW (W p) c).comp (KcW cset rM (W p) (Bf p) c))) (analyticAt_clog hslit) hdet rfl


/-- **`J_b = log detC(B'(b))` along a family is holomorphic** where `B'` is holomorphic and the determinant at `p₀` lies
off the negative axis. -/
theorem Jb_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (hG : G.LieInput)
    (Bp : E → Form1 N (nn h m k j)) (p₀ : E) (hBp : AnalyticAt ℂ Bp p₀) (b : Fin 4 × FineL h m k j)
    (hslit : detC hG (Bp p₀ b.1 b.2) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun p => Complex.log (detC hG (Bp p b.1 b.2))) p₀ := by
  have hc : AnalyticAt ℂ (fun p => Bp p b.1 b.2) p₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FineL h m k j => Mat) b.2).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => FineL h m k j → Mat) b.1)).analyticAt _ |>.comp hBp
  have hd := AnalyticAt.comp_of_eq (g := detC hG) (f := fun p => Bp p b.1 b.2) (analyticAt_detC hG _) hc rfl
  exact AnalyticAt.comp_of_eq (g := Complex.log) (f := fun p => detC hG (Bp p b.1 b.2)) (analyticAt_clog hslit)
    hd rfl

end RetainedUnit
end CoreLean
