module

public import CoreLean.PairDirichletQuadraticAnalytic
public import CoreLean.WalkAverageCharts
public import CoreLean.UnitLatticeIVSecond

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the covariance of `𝖢^{(2)}` under complex gauge transformations, in the charts

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv) (l. 10447): the term `Δ^{(2)}_κ` is covariant under the gauge
transformations with values in `G^c` which map an admissible quadruple to an admissible one. The covariance of
`𝖢^{(2)}` in `C2_gauge` assumes `‖Ad_u‖ ≤ 2`; here it is proved under the cone conditions at `𝐔` and at `𝐔^u`, with no
bound on `u` (the argument of `Qcomp_gauge_chart` for the second order: `relAvg_gauge_chart` at each level).
* `relLog_gauge_eventually_chart`: `(1/i)log𝓜_{V^u}(Ad_uB) = Ad_{u(y)}(1/i)log𝓜_V(B)` for `B` near `0`, when `V` and `V^u`
  satisfy the conditions at both ends of the bond.
* `Bseq_gauge_step_chart`, `Bseq_gauge_chart`: the covariance of `B^{(j)}` near `0` under `QGood1` at `U` and `U^u`.
* `C2_gauge_chart`: `𝖢^{(2)}(V^u)(Ad_uA₁, Ad_uA₂)(c) = Ad_{u(c₋)}𝖢^{(2)}(V)(A₁, A₂)(c)` under `QGood1` at `c` for `V`
  and `V^u`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SequenceIndex MultiscaleAverages SequenceAverages SequenceOperators PairConcrete RelativeAverage
  LocalLevels

section Chart

variable {N : ℕ} {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The covariance of the relative logarithm near `0` in the charts**: if `V` and `V^u` satisfy the conditions at
both ends of the bond, `(1/i)log𝓜_{V^u}(Ad_uB) = Ad_{u(y)}(1/i)log𝓜_V(B)` for `B` near `0` (`relAvg_gauge_chart`). -/
lemma relLog_gauge_eventually_chart {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ} (u : Site n → GLN)
    (hg : GoodAt V y h) (hg' : GoodAt V (cPlus y μ h) h)
    (hgu : GoodAt (V.gauge u) y h) (hgu' : GoodAt (V.gauge u) (cPlus y μ h) h) :
    (fun B => relLog (V.gauge u) (AdF u B) y μ h) =ᶠ[𝓝 0] (fun B => Ad (u y) (relLog V B y μ h)) := by
  have htend : Tendsto (fun B : Fin 4 → Site n → Mat => AdF u B) (𝓝 0) (𝓝 0) := by
    have := (AdFL u).continuous.tendsto 0
    rw [map_zero] at this
    exact this.congr fun B => AdFL_apply u B
  filter_upwards [eventually_goodAt hg, eventually_goodAt hg', htend.eventually (eventually_goodAt hgu),
    htend.eventually (eventually_goodAt hgu')] with B hB1 hB2 hB3 hB4
  rw [moveC_gauge] at hB3 hB4
  exact relLog_of_relAvg (u y) (SFCov.relAvg_gauge_chart V u B y μ h (SFCov.chart_of_goodAt hg)
    (SFCov.chart_of_goodAt hgu) (SFCov.chart_of_goodAt hB1) (SFCov.chart_of_goodAt hB3) (SFCov.chart_of_goodAt hg')
    (SFCov.chart_of_goodAt hgu') (SFCov.chart_of_goodAt hB2) (SFCov.chart_of_goodAt hB4))

end Chart

section Levels

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

attribute [local instance] Classical.propDecidable

variable (h m k : ℕ)

omit [NeZero N] in
/-- **One level of the covariance of `B^{(j)}` near `0` in the charts** (`Bseq_gauge_step` with
`relLog_gauge_eventually_chart` in place of the bound on `u`). -/
lemma Bseq_gauge_step_chart (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN) (j : ℕ) (hjk : j < k)
    (κ : Fin 4) (y : Site (nn h m k (j + 1)))
    (hg1 : GoodAt (Mpow h m k (fun _ => True) logM U j) (up h m k j y) h)
    (hg2 : GoodAt (Mpow h m k (fun _ => True) logM U j) (cPlus (up h m k j y) κ h) h)
    (hgu1 : GoodAt (Mpow h m k (fun _ => True) logM (U.gauge u) j) (up h m k j y) h)
    (hgu2 : GoodAt (Mpow h m k (fun _ => True) logM (U.gauge u) j) (cPlus (up h m k j y) κ h) h)
    (han : ∀ ρ z, InBoxB (up h m k j y) h κ z → InBoxB (up h m k j y) h κ (z + unit _ ρ) →
      AnalyticAt ℂ (fun B0 => Bseq h m k (fun _ => True) logM U B0 j ρ z) 0)
    (IH : ∀ ρ z, InBoxB (up h m k j y) h κ z → InBoxB (up h m k j y) h κ (z + unit _ ρ) →
      ∀ᶠ B0 in 𝓝 (0 : Form1 N (nn h m k 0)),
        Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j ρ z =
          Ad (u (SFCov.ups h m k j z)) (Bseq h m k (fun _ => True) logM U B0 j ρ z)) :
    ∀ᶠ B0 in 𝓝 (0 : Form1 N (nn h m k 0)),
      Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) (j + 1) κ y =
        Ad (u (SFCov.ups h m k (j + 1) y)) (Bseq h m k (fun _ => True) logM U B0 (j + 1) κ y) := by
  have hn := CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j hjk
  rw [SFCov.Mpow_gauge h m k U u j hjk.le] at hgu1 hgu2
  have hrel := (relLog_gauge_eventually_chart (u ∘ SFCov.ups h m k j) hg1 hg2 hgu1 hgu2).comp_tendsto
    (restrictF_Bseq_tendsto h m k U j (up h m k j y) κ han)
  have hIH : ∀ᶠ B0 in 𝓝 (0 : Form1 N (nn h m k 0)), ∀ ρ z,
      InBoxB (up h m k j y) h κ z ∧ InBoxB (up h m k j y) h κ (z + unit _ ρ) →
      Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j ρ z =
        Ad (u (SFCov.ups h m k j z)) (Bseq h m k (fun _ => True) logM U B0 j ρ z) := by
    refine Filter.eventually_all.2 fun ρ => Filter.eventually_all.2 fun z => ?_
    by_cases hb : InBoxB (up h m k j y) h κ z ∧ InBoxB (up h m k j y) h κ (z + unit _ ρ)
    · filter_upwards [IH ρ z hb.1 hb.2] with B0 hB0 _
      exact hB0
    · exact Filter.Eventually.of_forall fun B0 h' => absurd h' hb
  filter_upwards [hIH, hrel] with B0 hB0 hr
  have e1 : restrictF (Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j) (InBoxB (up h m k j y) h κ) =
      AdF (u ∘ SFCov.ups h m k j)
        (restrictF (Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j y) h κ)) := by
    funext ρ z
    simp only [restrictF, AdF]
    split_ifs with hz
    · exact hB0 ρ z hz
    · simp [Ad]
  have eL : Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) (j + 1) κ y =
      relLog (Mpow h m k (fun _ => True) logM (U.gauge u) j)
        (restrictF (Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j) (InBoxB (up h m k j y) h κ))
          (up h m k j y) κ h := relLog_restrict hn _ _ _ _
  have eR : Bseq h m k (fun _ => True) logM U B0 (j + 1) κ y =
      relLog (Mpow h m k (fun _ => True) logM U j)
        (restrictF (Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j y) h κ)) (up h m k j y) κ h :=
    relLog_restrict hn _ _ _ _
  rw [eL, eR, SFCov.Mpow_gauge h m k U u j hjk.le, e1]
  exact hr

/-- **The covariance of `B^{(j)}` near `0` in the charts**: under the cone conditions at `U` and at `U^u`,
`B^{(j)}(U^u; Ad_uB₀)(κ, y) = Ad_{u(L^jy)}B^{(j)}(U; B₀)(κ, y)` for `B₀` near `0`, with no bound on `u`. -/
theorem Bseq_gauge_chart (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (U : Config N (nn h m k 0))
    (u : Site (nn h m k 0) → GLN) :
    ∀ j, j ≤ k → ∀ κ y, SFCov.QGood1 h m k U j κ y → SFCov.QGood1 h m k (U.gauge u) j κ y →
      ∀ᶠ B0 in 𝓝 (0 : Form1 N (nn h m k 0)),
        Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j κ y =
          Ad (u (SFCov.ups h m k j y)) (Bseq h m k (fun _ => True) logM U B0 j κ y) := by
  intro j
  induction j with
  | zero => intro _ κ y _ _; exact Filter.Eventually.of_forall fun B0 => rfl
  | succ j ih =>
      intro hj κ y hgood hgood'
      obtain ⟨hg, hg', -, hrest⟩ := hgood
      obtain ⟨hgu, hgu', -, hrest'⟩ := hgood'
      refine Bseq_gauge_step_chart h m k U u j (by omega) κ y hg hg' hgu hgu' (fun ρ z h1 h2 => ?_)
        (fun ρ z h1 h2 => ih (by omega) ρ z (hrest ρ z ⟨h1, h2⟩) (hrest' ρ z ⟨h1, h2⟩))
      have ha := WalkLocal.Bseq_joint_analyticAt (E := ℂ) (h := h) (m := m) (k := k) (fun _ => U) (p₀ := 0)
        (fun i x => analyticAt_const) hn j (by omega) ρ z (hrest ρ z ⟨h1, h2⟩)
      exact ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

end Levels

section Bonds

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The covariance of `𝖢^{(2)}` in the charts**: under the cone conditions at the bond `c` for `V` and for `V^u`,
`𝖢^{(2)}(V^u)(Ad_uA₁, Ad_uA₂)(c) = Ad_{u_c}𝖢^{(2)}(V)(A₁, A₂)(c)` (the argument of `C2_gauge` with `Bseq_gauge_chart`). -/
theorem C2_gauge_chart (V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (c : LBond S)
    (hg : SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hg' : SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) :
    C2 S (fun _ => True) logM (V.gauge u) (AdF1 u A₁) (AdF1 u A₂) c =
      Ad (SFCov.uC S u c) (C2 S (fun _ => True) logM V A₁ A₂ c) := by
  have hB := Bseq_gauge_chart (hS S) S.mT S.k hn V u c.1.1 c.property.1 c.1.2.2 (crd S c.1.1 c.1.2.1) hg hg'
  have hs : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) => aC S • A) (𝓝 0) (𝓝 0) := by
    have := (continuous_const_smul (aC S)).tendsto (0 : Form1 N (SequenceAverages.N0 S))
    rwa [smul_zero] at this
  have hev : (fun A => remMap S (fun _ => True) logM (V.gauge u) c (adFEquiv u A)) =ᶠ[𝓝 0]
      (fun A => adEquiv (SFCov.uC S u c) (remMap S (fun _ => True) logM V c A)) := by
    filter_upwards [hs.eventually hB] with A hA
    have e : aC S • AdF u A = AdF1 u (aC S • A) := by
      funext μ z; simp only [AdF, AdF1, Pi.smul_apply, Ad_smul]
    show Bseq (hS S) S.mT S.k (fun _ => True) logM (V.gauge u) (aC S • AdF u A) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) =
      Ad (SFCov.uC S u c) (Bseq (hS S) S.mT S.k (fun _ => True) logM V (aC S • A) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    rw [e]
    exact hA
  have h2 := fderiv2_of_eventuallyEq (adFEquiv u) (adEquiv (SFCov.uC S u c)) hev A₁ A₂
  simp only [C2, LinearMap.mk₂_apply]
  rw [show AdF1 u A₁ = adFEquiv u A₁ from rfl, show AdF1 u A₂ = adFEquiv u A₂ from rfl, h2, adEquiv_apply, Ad_smul]

end Bonds

end WalkFamilies
end CoreLean

end
