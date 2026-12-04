/-
`thm:small-field`(ii), the analyticity in the field: the tools along the levels (BALABAN_CORE.tex `prop:relative-average`(i)
with a parameter, and the cones of `prop:relative-average-order`).

* `relLog_pair_analyticAt`: `(p, B) ↦ (1/i)log𝓜_{V(p)}(B)(c)` is analytic at `(p₀, 0)` for an analytic family `V` with
  the conditions `GoodAt`, `LoopsGood` at `V(p₀)`;
* `analyticAt_partial_fderiv`: the partial derivative of an analytic function of two variables is analytic;
* `Qlin_family_analyticAt`: `p ↦ Q(V(p))` is analytic;
* `Mpow_analyticAt`, `Qcomp_analyticAt`: along the cone condition `QGood1` at `U(p₀)`, the levels `M^j(U(p))` and the
  averages `Q_j(U(p))B` are analytic in `p` at a bond of the level `j`, for an analytic family `U` of configurations.
-/
import CoreLean.SFPosVec

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFAnalytic

open Lattices MultiscaleAverages RelativeAverage LocalLevels LatticePaths LatticeKappa RegularAverages BlockPaths
  AverageHolo MeanTransports AxialReference AxialStraightLattice BoxGeometry StraightExtension

attribute [local instance] Classical.propDecidable

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The partial derivative of an analytic function of two variables is analytic.** -/
lemma analyticAt_partial_fderiv {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] (f : E × F → G) {x₀ : E} (hf : AnalyticAt ℂ f (x₀, 0)) :
    AnalyticAt ℂ (fun x => fderiv ℂ (fun b => f (x, b)) 0) x₀ := by
  have hD := hf.fderiv
  have hpair : AnalyticAt ℂ (fun x : E => (x, (0 : F))) x₀ :=
    (ContinuousLinearMap.inl ℂ E F).analyticAt x₀
  have hcomp : AnalyticAt ℂ (fun x => fderiv ℂ f (x, 0)) x₀ := hD.comp_of_eq hpair rfl
  have hg : AnalyticAt ℂ (fun x => (fderiv ℂ f (x, 0)).comp (ContinuousLinearMap.inr ℂ E F)) x₀ :=
    ((ContinuousLinearMap.compL ℂ F (E × F) G).flip (ContinuousLinearMap.inr ℂ E F)).analyticAt _ |>.comp_of_eq hcomp rfl
  refine hg.congr ?_
  have hev : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℂ f (x, 0) :=
    hpair.continuousAt.eventually (hf.eventually_analyticAt)
  filter_upwards [hev] with x hx
  have h1 : HasFDerivAt (fun b : F => (x, b)) (ContinuousLinearMap.inr ℂ E F) 0 := by
    simpa using ((ContinuousLinearMap.inr ℂ E F).hasFDerivAt (x := (0 : F))).const_add (x, (0 : F))
  have h2 : HasFDerivAt f (fderiv ℂ f (x, 0)) (x, 0) := hx.differentiableAt.hasFDerivAt
  exact ((h2.comp (0 : F) (by simpa using h1)).fderiv).symm

/-- An analytic family of continuous linear maps applied to an analytic family of vectors. -/
lemma clm_apply_analyticAt {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {L : E → F →L[ℂ] G} {v : E → F} {p₀ : E} (hL : AnalyticAt ℂ L p₀) (hv : AnalyticAt ℂ v p₀) :
    AnalyticAt ℂ (fun p => L p (v p)) p₀ := by
  have hA : AnalyticAt ℂ (fun x : F × (F →L[ℂ] G) => x.2 x.1) (v p₀, L p₀) :=
    (ContinuousLinearMap.apply ℂ G : F →L[ℂ] (F →L[ℂ] G) →L[ℂ] G).analyticAt_bilinear (v p₀, L p₀)
  exact hA.comp_of_eq (hv.prod hL) rfl

variable {n : ℕ} [NeZero n]

/-- **`(p, B) ↦ (1/i)log𝓜_{V(p)}(B)(c)` is analytic at `(p₀, 0)`.** -/
theorem relLog_pair_analyticAt (V : E → Config N n) {p₀ : E}
    (hV : ∀ μ z, AnalyticAt ℂ (fun p => ((V p μ z : GLN) : Mat)) p₀) {y : Site n} {μ : Fin 4} {h : ℕ}
    (hg : GoodAt (V p₀) y h) (hg' : GoodAt (V p₀) (cPlus y μ h) h) (hl : LoopsGood (V p₀) y μ h) :
    AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) => relLog (V q.1) q.2 y μ h) (p₀, 0) := by
  set Vq : E × (Fin 4 → Site n → Mat) → Config N n := fun q => V q.1
  set Bq : E × (Fin 4 → Site n → Mat) → Fin 4 → Site n → Mat := fun q => q.2
  have hVq : ∀ μ z, AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) => ((Vq q μ z : GLN) : Mat)) (p₀, 0) :=
    fun μ z => (hV μ z).comp_of_eq analyticAt_fst rfl
  have hMq : ∀ μ z, AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) => ((moveC (Vq q) (Bq q) μ z : GLN) : Mat))
      (p₀, 0) := fun μ z => by
    have h1 : AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) => q.2 μ z) (p₀, 0) :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) z).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) μ)).comp
          (ContinuousLinearMap.snd ℂ E (Fin 4 → Site n → Mat))).analyticAt _
    simp only [moveC, Units.val_mul, expU_val, Bq]
    exact ((NormedSpace.exp_analytic _).comp_of_eq (h1.fun_const_smul (c := Complex.I)) rfl).fun_mul (hVq μ z)
  have hm0 : moveC (Vq (p₀, 0)) (Bq (p₀, 0)) = V p₀ := by simp [Vq, Bq, moveC_zero]
  have htA : ∀ y', GoodAt (V p₀) y' h → ∀ x, AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) =>
      ((trans (moveC (Vq q) (Bq q)) y' h x : GLN) : Mat)) (p₀, 0) := fun y' hy' x =>
    trans_analyticAt (fun q => moveC (Vq q) (Bq q)) hMq y' h x (by rw [hm0]; exact hy'.1 x)
      (by rw [hm0]; exact (hy'.2 x).trans (by norm_num))
  have ht : ∀ y', GoodAt (V p₀) y' h → ∀ x, AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) =>
      ((trans (Vq q) y' h x : GLN) : Mat)) (p₀, 0) := fun y' hy' x =>
    trans_analyticAt Vq hVq y' h x (hy'.1 x) ((hy'.2 x).trans (by norm_num))
  have hv : ∀ y', GoodAt (V p₀) y' h → AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) =>
      ((siteFactor (Vq q) (Bq q) y' h : GLN) : Mat)) (p₀, 0) := fun y' hy' =>
    siteFactor_analyticAt Vq Bq y' h (htA y' hy') (ht y' hy') (fun x => by simp [Vq, Bq, moveC_zero])
  have hMA : AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) => ((avgM (moveC (Vq q) (Bq q)) y μ h : GLN) : Mat))
      (p₀, 0) := avgM_analyticAt (fun q => moveC (Vq q) (Bq q)) hMq y μ h (by rw [hm0]; exact hl)
  have hM : AnalyticAt ℂ (fun q : E × (Fin 4 → Site n → Mat) => ((avgM (Vq q) y μ h : GLN) : Mat)) (p₀, 0) :=
    avgM_analyticAt Vq hVq y μ h hl
  have hR := relAvg_analyticAt Vq Bq y μ h (hv y hg) (hv _ hg') hMA hM
  have hdom : ‖((relAvg (Vq (p₀, 0)) (Bq (p₀, 0)) y μ h : GLN) : Mat) - 1‖ < 1 := by simp [Vq, Bq, relAvg_zero]
  have hL := analyticOnNhd_LogM (N := N) _ hdom
  exact (hL.comp_of_eq hR rfl).fun_const_smul (c := (1 / Complex.I : ℂ))

/-- **`p ↦ Q(V(p))` is analytic** at `p₀` under the conditions at `V(p₀)`. -/
theorem Qlin_family_analyticAt (V : E → Config N n) {p₀ : E}
    (hV : ∀ μ z, AnalyticAt ℂ (fun p => ((V p μ z : GLN) : Mat)) p₀) {y : Site n} {μ : Fin 4} {h : ℕ}
    (hg : GoodAt (V p₀) y h) (hg' : GoodAt (V p₀) (cPlus y μ h) h) (hl : LoopsGood (V p₀) y μ h) :
    AnalyticAt ℂ (fun p => Qlin (V p) y μ h) p₀ := by
  have h1 := analyticAt_partial_fderiv (fun q : E × (Fin 4 → Site n → Mat) => relLog (V q.1) q.2 y μ h)
    (relLog_pair_analyticAt V hV hg hg' hl)
  have h2 : AnalyticAt ℂ (fun p => fderiv ℂ (fun B => relLog (V p) B y μ h) 0) p₀ := h1
  show AnalyticAt ℂ (fun p => (((2 * h + 1 : ℕ) : ℂ))⁻¹ • fderiv ℂ (fun B => relLog (V p) B y μ h) 0) p₀
  exact h2.fun_const_smul

section Cones

variable (h m k : ℕ)

/-- The configuration `V` on the box of the bond `(y, κ)` and `id` elsewhere. -/
def boxCfg {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (κ : Fin 4) : Config N n :=
  fun ν z => if BoxBond y h κ ν z then V ν z else 1

lemma boxCfg_eq {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (κ : Fin 4) :
    ∀ ν z, (Bm y h z ∨ Bp y h κ z) → (Bm y h (z + unit n ν) ∨ Bp y h κ (z + unit n ν)) →
      V ν z = boxCfg h V y κ ν z := fun ν z h1 h2 => by
  simp only [boxCfg]; rw [if_pos ⟨h1, h2⟩]

lemma boxCfg_analyticAt {n : ℕ} [NeZero n] (V : E → Config N n) {p₀ : E} (y : Site n) (κ : Fin 4)
    (hV : ∀ ν z, BoxBond y h κ ν z → AnalyticAt ℂ (fun p => ((V p ν z : GLN) : Mat)) p₀) :
    ∀ ν z, AnalyticAt ℂ (fun p => ((boxCfg h (V p) y κ ν z : GLN) : Mat)) p₀ := fun ν z => by
  simp only [boxCfg]
  split_ifs with hb
  · exact hV ν z hb
  · exact analyticAt_const

variable {h m k}

/-- The levels are analytic along the cone condition. Only levels on
which averaging is performed need the size bound. -/
theorem Mpow_analyticAt_active (U : E → Config N (nn h m k 0)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l) :
    ∀ j ≤ k, ∀ κ y, SFCov.QGood1 h m k (U p₀) j κ y →
      AnalyticAt ℂ (fun p => ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j κ y : GLN) : Mat)) p₀
  | 0, _ => fun κ y _ => hU κ y
  | j + 1, hj => fun κ y hy => by
      obtain ⟨-, -, hl, hrec⟩ := hy
      have h42 : 4 * h + 2 ≤ nn h m k j := le_trans (by omega) (hn j (Nat.lt_of_succ_le hj))
      set V : E → Config N (nn h m k j) := fun p => Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j
      have e : ∀ p, Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) (j + 1) κ y =
          avgM (boxCfg h (V p) (up h m k j y) κ) (up h m k j y) κ h := fun p => by
        show Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j (V p) κ y = _
        rw [Mcfg_LogM]
        exact avgM_local h42 (boxCfg_eq h (V p) (up h m k j y) κ)
      simp only [e]
      refine avgM_analyticAt (fun p => boxCfg h (V p) (up h m k j y) κ)
        (boxCfg_analyticAt h V (up h m k j y) κ fun ν z hb =>
          Mpow_analyticAt_active U hU hn j (by omega) ν z (hrec ν z hb)) _ κ h ?_
      exact (loopsGood_local h42 (boxCfg_eq h (V p₀) (up h m k j y) κ)).1 hl

/-- The levels are analytic with a size bound on the whole sequence. -/
theorem Mpow_analyticAt (U : E → Config N (nn h m k 0)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) :
    ∀ j ≤ k, ∀ κ y, SFCov.QGood1 h m k (U p₀) j κ y →
      AnalyticAt ℂ (fun p => ((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j κ y : GLN) : Mat)) p₀ :=
  Mpow_analyticAt_active U hU (fun l _ => hn l)

/-- The averages `Q_j(U(p))B` are analytic along the cone condition
with size bounds at the averaging steps. -/
theorem Qcomp_analyticAt_active (U : E → Config N (nn h m k 0)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l)
    (B : Form1 N (nn h m k 0)) :
    ∀ j ≤ k, ∀ κ y, SFCov.QGood1 h m k (U p₀) j κ y →
      AnalyticAt ℂ (fun p => Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j B κ y) p₀
  | 0, _ => fun κ y _ => by simp only [Qcomp_zero, LinearMap.id_apply]; exact analyticAt_const
  | j + 1, hj => fun κ y hy => by
      obtain ⟨hg, hg', hl, hrec⟩ := hy
      have h42 : 4 * h + 2 ≤ nn h m k j := le_trans (by omega) (hn j (Nat.lt_of_succ_le hj))
      set V : E → Config N (nn h m k j) := fun p => Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j
      set y' := up h m k j y
      have eQ : ∀ p, Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) (j + 1) B κ y =
          Qlin (boxCfg h (V p) y' κ) y' κ h
            (restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j B) (InBoxB y' h κ)) := by
        intro p
        rw [Qcomp_succ, LinearMap.comp_apply, Qstep_apply, Qlin_restrict h42]
        have hf := relLog_fun_local h42 (boxCfg_eq h (V p) y' κ)
        simp only [Qlin, V, y'] at hf ⊢
        rw [hf]
      simp only [eQ]
      have hVb := boxCfg_analyticAt h V y' κ fun ν z hb =>
        Mpow_analyticAt_active U hU hn j (by omega) ν z (hrec ν z hb)
      have hgb : GoodAt (boxCfg h (V p₀) y' κ) y' h :=
        (goodAt_local h42 fun ν z hz hz' => boxCfg_eq h (V p₀) y' κ ν z (Or.inl hz) (Or.inl hz')).1 hg
      have hgb' : GoodAt (boxCfg h (V p₀) y' κ) (cPlus y' κ h) h :=
        (goodAt_local h42 fun ν z hz hz' => boxCfg_eq h (V p₀) y' κ ν z (Or.inr (bp_of_bm_plus h42 hz))
          (Or.inr (bp_of_bm_plus h42 hz'))).1 hg'
      have hlb : LoopsGood (boxCfg h (V p₀) y' κ) y' κ h :=
        (loopsGood_local h42 (boxCfg_eq h (V p₀) y' κ)).1 hl
      have hQ := Qlin_family_analyticAt (fun p => boxCfg h (V p) y' κ) hVb hgb hgb' hlb
      have hR : AnalyticAt ℂ (fun p => restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j B)
          (InBoxB y' h κ)) p₀ := by
        refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
        simp only [restrictF]
        split_ifs with hz
        · exact Qcomp_analyticAt_active U hU hn B j (by omega) ν z (hrec ν z hz)
        · exact analyticAt_const
      exact clm_apply_analyticAt hQ hR

/-- The averages are analytic with a size bound on the whole sequence. -/
theorem Qcomp_analyticAt (U : E → Config N (nn h m k 0)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (B : Form1 N (nn h m k 0)) :
    ∀ j ≤ k, ∀ κ y, SFCov.QGood1 h m k (U p₀) j κ y →
      AnalyticAt ℂ (fun p => Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) j B κ y) p₀ :=
  Qcomp_analyticAt_active U hU (fun l _ => hn l) B

end Cones

end SFAnalytic
end CoreLean

end
