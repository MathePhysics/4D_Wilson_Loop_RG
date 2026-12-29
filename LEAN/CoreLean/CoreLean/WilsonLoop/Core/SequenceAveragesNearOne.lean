module

public import CoreLean.AverageHoloLogRel
public import CoreLean.CubeCovOne2
public import CoreLean.WalkAverageCharts
public import CoreLean.RemainderLink
public import CoreLean.WilsonLoop.Core.MultiscaleBridge

/-!
# The averages of a sequence near the trivial configuration

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) calls the averages `Q(𝐔)`, `Q'(𝐔)` of a
sequence (`def:operators`(i)) and the forms `B^{(j)}` of `def:relative-average-order` holomorphic in
the configuration where the averages of the cone take the first branch of `eq:average`
(`prop:relative-average`(i), `lem:average-domain`(ii); the remark after `def:landau-operators`).
At the trivial configuration every loop of every level is `1`, so near it the Core's averages
(the group mean on the closed ball of radius `r > 0`, upstream's `Average.InBall r`) are upstream's
holomorphic averages (the domain `True` and the series `LogM`), and these are analytic along
analytic families of configurations through `1`.  So `Q(𝐔)`, `Q'(𝐔)` and the bilinear map
`𝖢^{(2)}(𝐔)` of `def:landau-operators`(iii) are continuous at `𝐔 = 1`, for every sequence and every
radius `r > 0`.

The configurations are read through the chart `B ↦ e^{iB}V` (upstream's `AverageHolo.moveC`): a
function of the configurations is continuous at `V` as soon as it is continuous along the chart at
`B = 0` (upstream's `AverageHolo.continuousAt_comp_moveC_iff`).

## Main statements

* `SequenceAverages.four_mul_hS_add_four_le_nn`: the lattices of a sequence below its top level
  hold the boxes of the averages, the size condition of upstream's analyticity results.
* `MultiscaleAverages.Qcomp_congr_Mpow`, `SequenceOperators.Qpcomp_congr_Mpow`,
  `PairConcrete.Bseq_congr_Mpow`: `Q_j`, `Q'_j` and `B^{(j)}` depend on the group mean only through
  the iterated averages `M^i(𝐔)`, `i < j`.
* `MultiscaleAverages.eventually_Mpow_LogM_eq_inBall_of_eq_one`: along an analytic family through
  `1`, the Core's iterated averages are upstream's holomorphic ones near `1`.
* `PairConcrete.analyticAt_Bseq_LogM_of_eq_one`: the forms `B^{(j)}` of the holomorphic averages are
  analytic jointly in the configuration and the initial form, along analytic families through `1`.
* `SequenceAverages.analyticAt_Qseq_LogM_of_eq_one`,
  `SequenceOperators.analyticAt_Qpseq_LogM_of_eq_one`, `PairConcrete.analyticAt_C2_LogM_of_eq_one`:
  `Q(𝐔)A`, `Q'(𝐔)λ` and `𝖢^{(2)}(𝐔)(A₁, A₂)` of the holomorphic averages are analytic along
  analytic families through `1`;
* `SequenceAverages.eventually_Qseq_LogM_eq_inBall_of_eq_one`,
  `SequenceOperators.eventually_Qpseq_LogM_eq_inBall_of_eq_one`,
  `PairConcrete.eventually_C2_LogM_eq_inBall_of_eq_one`: near `1` they are those of the Core's
  averages.

The continuity of `Q(𝐔)`, `Q'(𝐔)` and `𝖢^{(2)}(𝐔)` at `𝐔 = 1` follows in
`CoreLean.WilsonLoop.Core.SequenceOperatorsAtOne`.

## Implementation notes

Upstream's analyticity results for the holomorphic averages (`SFAnalytic.Mpow_analyticAt_active`,
`SFAnalytic.Qcomp_analyticAt_active`, `SFCov.Qpcomp_analyticAt_cone`) hold along the cone
conditions `SFCov.QGood1`, which hold at the trivial configuration
(`RetainedSmallField.qGood1_oneC`), and ask that the lattices below the top level hold the boxes,
`4h + 4 ≤ nn_l` for `l < k`.  Upstream's joint analyticity of `B^{(j)}`
(`WalkLocal.Bseq_joint_analyticAt`) asks this at every level `l`, also above the top level, where
it fails for `m_𝕋 = 1`; at the trivial configuration every level is trivial, and
`analyticAt_Bseq_LogM_of_eq_one` needs no locality and only the condition below the top level.

## References

* Core `def:operators`(i), `prop:relative-average`(i), `lem:average-domain`(ii),
  `def:landau-operators`(iii) and the remark after it.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open AverageHolo

/-! ### The size of the lattices of a sequence -/

namespace SequenceAverages

open MultiscaleAverages Lattices

/-- **The lattices of a sequence below its top level hold the boxes of the averages**:
`4h + 4 ≤ nn_l = 2L^{m_𝕋 + k - l}` for `l < k`, since `L = 2h + 1 ≥ 3` and `m_𝕋 ≥ 1`.  This is the
size condition of upstream's analyticity results along the cones
(`SFAnalytic.Qcomp_analyticAt_active`, `SFCov.Qpcomp_analyticAt_cone`). -/
theorem four_mul_hS_add_four_le_nn (S : SeqDom) {l : ℕ} (hl : l < S.k) :
    4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := by
  have hL := L_eq S
  have h1 : 1 ≤ hS S := by have := S.three_le_L; omega
  have he : 2 ≤ S.mT + (S.k - l) := by have := S.one_le_mT; omega
  have hp : (2 * hS S + 1) ^ 2 ≤ (2 * hS S + 1) ^ (S.mT + (S.k - l)) :=
    Nat.pow_le_pow_right (by omega) he
  unfold nn
  nlinarith

end SequenceAverages

/-! ### The operators of a sequence depend on the group mean through the averages only -/

namespace MultiscaleAverages

variable {h m k : ℕ} {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U : Config N (nn h m k 0)}

/-- **`Q_j(𝐔)` reads the group mean only through the averages `M^i(𝐔)`, `i < j`**
(`eq:composite-linear-part`). -/
theorem Qcomp_congr_Mpow :
    ∀ j, (∀ i < j, Mpow h m k inN log U i = Mpow h m k inN' log' U i) →
      Qcomp h m k inN log U j = Qcomp h m k inN' log' U j
  | 0, _ => rfl
  | j + 1, hM => by
    rw [Qcomp_succ, Qcomp_succ, hM j j.lt_succ_self,
      Qcomp_congr_Mpow j fun i hi ↦ hM i (by omega)]

end MultiscaleAverages

namespace SequenceOperators

open MultiscaleAverages

variable {h m k : ℕ} {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U : Config N (nn h m k 0)}

/-- **`Q'_j(𝐔)` reads the group mean only through the averages `M^i(𝐔)`, `i < j`**
(`def:relative-average-order`, `eq:block-average`). -/
theorem Qpcomp_congr_Mpow :
    ∀ j, (∀ i < j, Mpow h m k inN log U i = Mpow h m k inN' log' U i) →
      Qpcomp h m k inN log U j = Qpcomp h m k inN' log' U j
  | 0, _ => rfl
  | j + 1, hM => by
    rw [Qpcomp_succ, Qpcomp_succ, hM j j.lt_succ_self,
      Qpcomp_congr_Mpow j fun i hi ↦ hM i (by omega)]

end SequenceOperators

namespace PairConcrete

open MultiscaleAverages

variable {h m k : ℕ} {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U : Config N (nn h m k 0)}

/-- **`B^{(j)}` reads the group mean only through the averages `M^i(𝐔)`, `i < j`**
(`def:relative-average-order`). -/
theorem Bseq_congr_Mpow (B₀ : Form1 N (nn h m k 0)) :
    ∀ j, (∀ i < j, Mpow h m k inN log U i = Mpow h m k inN' log' U i) →
      Bseq h m k inN log U B₀ j = Bseq h m k inN' log' U B₀ j
  | 0, _ => rfl
  | j + 1, hM => by
    simp only [Bseq, hM j j.lt_succ_self, Bseq_congr_Mpow B₀ j fun i hi ↦ hM i (by omega)]

end PairConcrete

/-! ### The holomorphic averages along analytic families through `1` -/

namespace MultiscaleAverages

variable {h m k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : E → Config N (nn h m k 0)} {p₀ : E}

/-- **Upstream's holomorphic averages `M^j` are analytic along analytic families through `1`**,
below the top level, when the lattices hold the boxes (`SFAnalytic.Mpow_analyticAt_active`, with
the cone conditions of the trivial configuration, `RetainedSmallField.qGood1_oneC`). -/
theorem analyticAt_Mpow_LogM_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l) {j : ℕ} (hj : j ≤ k) (κ : Fin 4)
    (y : Site (nn h m k j)) :
    AnalyticAt ℂ (fun p ↦ ((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) j κ y :
      GLN) : Mat)) p₀ :=
  SFAnalytic.Mpow_analyticAt_active U hU hn j hj κ y
    (by rw [h1]; exact RetainedSmallField.qGood1_oneC h m k j κ y)

/-- **Near `1` the Core's averages are upstream's holomorphic ones**: along an analytic family of
configurations through `1`, for every radius `r > 0` of the group mean, the iterated averages
`M^j(𝐔(p))`, `j ≤ k`, with the domain `Average.InBall r` and the logarithm `Average.logU` are those
with the domain `True` and the series `LogM`, for `p` near `p₀`: the loops of the trivial
configuration lie strictly inside the ball (`eventuallyEq_Mpow_LogM_inBall`). -/
theorem eventually_Mpow_LogM_eq_inBall_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 p₀, ∀ j ≤ k, Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) j =
      Mpow h m k (Average.InBall r) Average.logU (U p) j := by
  refine (eventually_all_finite (Set.finite_Iic k)).2 fun j hj ↦
    eventuallyEq_Mpow_LogM_inBall hj
      (fun i hi σ w ↦ (analyticAt_Mpow_LogM_of_eq_one hU h1 hn
        (le_trans hi.le (Set.mem_Iic.1 hj)) σ w).continuousAt) fun i hi μ y ↦ ?_
  rw [h1, Mpow_inBall_one (by simp only [Set.mem_Iic] at hj; omega), Config.cast_one]
  exact Config.avgLoopsLtAt_one hr

end MultiscaleAverages

namespace PairConcrete

open MultiscaleAverages RelativeAverage

variable {h m k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : E → Config N (nn h m k 0)} {p₀ : E}

/-- **The forms `B^{(j)}` of the holomorphic averages are analytic jointly in the configuration and
the initial form** at `(p₀, 0)`, along an analytic family of configurations with `𝐔(p₀) = 1`,
below the top level (the remark after Core `def:landau-operators`): `B^{(j+1)}` is the relative
logarithm `(1/i) log 𝓜_{M^j(𝐔)}(B^{(j)})`, analytic jointly in the configuration and the form where
`M^j(𝐔(p₀)) = 1` (`SFAnalytic.relLog_pair_analyticAt`), and `B^{(j)}(p, 0) = 0`. -/
theorem analyticAt_Bseq_LogM_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (hn : ∀ l, l < k → 4 * h + 4 ≤ nn h m k l) :
    ∀ j ≤ k, ∀ κ y, AnalyticAt ℂ (fun q : E × Form1 N (nn h m k 0) ↦
      Bseq h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U q.1) q.2 j κ y) (p₀, 0)
  | 0, _, κ, y => by
    change AnalyticAt ℂ (fun q : E × Form1 N (nn h m k 0) ↦ q.2 κ y) (p₀, 0)
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (nn h m k 0) ↦ Mat) y).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site (nn h m k 0) → Mat) κ)).comp
        (ContinuousLinearMap.snd ℂ E (Form1 N (nn h m k 0)))).analyticAt _
  | j + 1, hj, κ, y => by
    let V : E → Config N (nn h m k j) := fun p ↦
      Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) j
    have hV₀ : V p₀ = 1 := by
      simp only [V, h1]
      exact LevelsBridge.mpow_oneC (N := N) h m k j
    have hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀ :=
      analyticAt_Mpow_LogM_of_eq_one hU h1 hn (by omega)
    have hR := SFAnalytic.relLog_pair_analyticAt V hV (y := up h m k j y) (μ := κ) (h := h)
      (by rw [hV₀]; exact goodAt_oneC _ _) (by rw [hV₀]; exact goodAt_oneC _ _)
      (by rw [hV₀]; exact loopsGood_oneC _ _ _)
    have hB : AnalyticAt ℂ (fun q : E × Form1 N (nn h m k 0) ↦
        Bseq h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U q.1) q.2 j) (p₀, 0) :=
      analyticAt_pi_iff.2 fun σ ↦ analyticAt_pi_iff.2 fun w ↦
        analyticAt_Bseq_LogM_of_eq_one hU h1 hn j (by omega) σ w
    have he : (fun q : E × Form1 N (nn h m k 0) ↦
        Bseq h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U q.1) q.2 (j + 1) κ y) =
        fun q ↦ relLog (V q.1) (Bseq h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U q.1) q.2 j)
          (up h m k j y) κ h := by
      funext q
      rw [Bseq]
    rw [he]
    have h0 : ((p₀, Bseq h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p₀) 0 j) :
        E × Form1 N (nn h m k j)) = (p₀, 0) := by
      rw [RemainderLink.Bseq_zero _ _ _ _ _ _ j]
    have h2 := hR.comp_of_eq (analyticAt_fst.prod hB) h0
    exact h2

section Sequence

open Lattices SequenceIndex SequenceAverages

variable (S : SeqDom) {U : E → Config N (SequenceAverages.N0 S)}

/-- **`𝐔 ↦ B^{(j)}(𝐔, a₀A)(c)` is analytic jointly in the configuration and the form** at `(p₀, 0)`,
along an analytic family of configurations of a sequence with `𝐔(p₀) = 1`
(`analyticAt_Bseq_LogM_of_eq_one`). -/
theorem analyticAt_remMap_LogM_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (c : LBond S) :
    AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) ↦
      remMap S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U q.1) c q.2) (p₀, 0) := by
  have hB := analyticAt_Bseq_LogM_of_eq_one hU h1
    (fun l hl ↦ four_mul_hS_add_four_le_nn S hl) c.1.1 c.2.1 c.1.2.2
    (crd S c.1.1 c.1.2.1)
  have h0 : ((p₀, aC S • (0 : Form1 N (SequenceAverages.N0 S))) :
      E × Form1 N (SequenceAverages.N0 S)) = (p₀, 0) := by
    rw [smul_zero]
  have h2 := hB.comp_of_eq (x := (p₀, 0))
    (analyticAt_fst.prod (analyticAt_snd.fun_const_smul (c := aC S))) h0
  exact h2

/-- **`𝖢^{(2)}(𝐔)(A₁, A₂)(c)` of the holomorphic averages is analytic** along an analytic family of
configurations of a sequence through `1` (Core `def:landau-operators`(iii) and the remark after it):
the second derivative at `0` in the form of the jointly analytic `B^{(j)}`
(`analyticAt_remMap_LogM_of_eq_one`, `AnalyticAt.fderiv_curry_right`). -/
theorem analyticAt_C2_LogM_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (A B : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun p ↦ C2 S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) A B) p₀ := by
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  have hD := (analyticAt_remMap_LogM_of_eq_one S hU h1 c).fderiv_curry_right
  have h2 := SFAnalytic.analyticAt_partial_fderiv _ hD
  exact ((SFAnalytic.clm_apply_analyticAt (SFAnalytic.clm_apply_analyticAt h2
    (analyticAt_const (v := A))) (analyticAt_const (v := B)))).fun_const_smul

/-- **`𝖢^{(2)}(𝐔)` reads the averages only through the maps `A ↦ B^{(j)}(𝐔, a₀A)(c)`**. -/
theorem C2_congr_remMap {inN inN' : GLN → Prop} {log log' : GLN → Mat}
    {V V' : Config N (SequenceAverages.N0 S)}
    (hV : ∀ c, remMap S inN log V c = remMap S inN' log' V' c) :
    C2 S inN log V = C2 S inN' log' V' :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun c ↦ by
    simp only [C2, LinearMap.mk₂_apply, hV c]

/-- **Near `1` the quadratic part `𝖢^{(2)}(𝐔)` of the Core's averages is that of upstream's
holomorphic averages**, along an analytic family of configurations of a sequence through `1`
(`eventually_Mpow_LogM_eq_inBall_of_eq_one`, `Bseq_congr_Mpow`). -/
theorem eventually_C2_LogM_eq_inBall_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) {r : ℝ}
    (hr : 0 < r) :
    ∀ᶠ p in 𝓝 p₀, C2 S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) =
      C2 S (Average.InBall r) Average.logU (U p) := by
  filter_upwards [eventually_Mpow_LogM_eq_inBall_of_eq_one hU h1
    (fun l hl ↦ four_mul_hS_add_four_le_nn S hl) hr] with p hp
  refine C2_congr_remMap S fun c ↦ funext fun A ↦ ?_
  have hc := c.2.1
  exact congrFun (congrFun (Bseq_congr_Mpow _ c.1.1 fun i hi ↦ hp i (by omega)) _) _

end Sequence

end PairConcrete

/-! ### The averages of a sequence near `1` -/

namespace SequenceAverages

open Lattices SequenceIndex MultiscaleAverages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : SeqDom)
  {U : E → Config N (N0 S)} {p₀ : E}

/-- **The average `Q(𝐔)A` of upstream's holomorphic averages is analytic** along an analytic family
of configurations of a sequence through `1` (`SFAnalytic.Qcomp_analyticAt_active`). -/
theorem analyticAt_Qseq_LogM_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (A : Form1 N (N0 S)) :
    AnalyticAt ℂ (fun p ↦ Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) A) p₀ :=
  analyticAt_pi_iff.2 fun c ↦ SFAnalytic.Qcomp_analyticAt_active U hU
    (fun l hl ↦ four_mul_hS_add_four_le_nn S hl) A c.1.1 c.2.1 _ _
    (by rw [h1]; exact RetainedSmallField.qGood1_oneC _ _ _ _ _ _)

/-- **Near `1` the average `Q(𝐔)` of the Core's averages is that of upstream's holomorphic
averages**, along an analytic family of configurations of a sequence through `1`
(`eventually_Mpow_LogM_eq_inBall_of_eq_one`, `Qcomp_congr_Mpow`). -/
theorem eventually_Qseq_LogM_eq_inBall_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) {r : ℝ}
    (hr : 0 < r) :
    ∀ᶠ p in 𝓝 p₀, Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) =
      Qseq S (Average.InBall r) Average.logU (U p) := by
  filter_upwards [eventually_Mpow_LogM_eq_inBall_of_eq_one hU h1
    (fun l hl ↦ four_mul_hS_add_four_le_nn S hl) hr] with p hp
  refine LinearMap.ext fun A ↦ funext fun c ↦ ?_
  have hc := c.2.1
  rw [Qseq_apply, Qseq_apply, Qcomp_congr_Mpow c.1.1 fun i hi ↦ hp i (by omega)]

end SequenceAverages

namespace SequenceOperators

open Lattices SequenceIndex SequenceAverages MultiscaleAverages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : SeqDom)
  {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}

/-- **The average `Q'(𝐔)λ` of upstream's holomorphic averages is analytic** along an analytic
family of configurations of a sequence through `1` (`SFCov.Qpcomp_analyticAt_cone`). -/
theorem analyticAt_Qpseq_LogM_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (lam : Form0 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun p ↦ Qpseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) lam) p₀ :=
  analyticAt_pi_iff.2 fun y ↦ SFCov.Qpcomp_analyticAt_cone _ _ _ U hU
    (fun l hl ↦ four_mul_hS_add_four_le_nn S hl) (fun _ ↦ lam) (fun _ ↦ analyticAt_const)
    y.1.1 y.2.1 0 _ (by rw [h1]; exact RetainedSmallField.qGood1_oneC _ _ _ _ _ _)

/-- **Near `1` the average `Q'(𝐔)` of the Core's averages is that of upstream's holomorphic
averages**, along an analytic family of configurations of a sequence through `1`
(`eventually_Mpow_LogM_eq_inBall_of_eq_one`, `Qpcomp_congr_Mpow`). -/
theorem eventually_Qpseq_LogM_eq_inBall_of_eq_one
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) {r : ℝ}
    (hr : 0 < r) :
    ∀ᶠ p in 𝓝 p₀, Qpseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) =
      Qpseq S (Average.InBall r) Average.logU (U p) := by
  filter_upwards [eventually_Mpow_LogM_eq_inBall_of_eq_one hU h1
    (fun l hl ↦ four_mul_hS_add_four_le_nn S hl) hr] with p hp
  refine LinearMap.ext fun lam ↦ funext fun y ↦ ?_
  have hy := y.2.1
  rw [Qpseq_apply, Qpseq_apply, Qpcomp_congr_Mpow y.1.1 fun i hi ↦ hp i (by omega)]

end SequenceOperators

end CoreLean
