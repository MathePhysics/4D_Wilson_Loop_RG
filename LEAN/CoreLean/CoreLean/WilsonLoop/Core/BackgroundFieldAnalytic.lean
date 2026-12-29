module

public import CoreLean.RetainedStepMinimiser
public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.Core.TrivialBackgroundField
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The background field of a step is analytic in the data `e^{iB}` — `thm:background-field`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii),
`eq:moved-minimiser`) parametrises the minimiser for the moved data `V_B = e^{iB} V₀` near regular
data `V₀` with minimiser `U₀`: it is `(e^{ia₀ℋ(𝔟_B)} U₀)^{w_B}`, with `ℋ(𝔟_B)` and `w_B`
holomorphic in `B` on a polydisc, and for real `B` it is the configuration of `thm:minimiser` for
`V_B` in the axial gauge.  Upstream proves the theorem on its sequences `SeqDom`
(`RetainedVariational.retained_background_field`): for complex rows `B` on the bonds of the
layers it gives `φ(B)` and the transformation `w(B)` analytic, and for real `B` the field
`W(B) = (e^{ia₀φ(B)} U₀)^{w(B)}` is the only configuration with the data `V_B` which is regular
with upstream's `a^v_0`, critical, and in the axial gauge of the mean transports relative to `U₀`.

This file reads that theorem, at the trivial base `V₀ = 1`, `U₀ = 1`
(`RetainedVariational.exists_trivialBackgroundField`, `Core/TrivialBackgroundField.lean`), for our
background of a step (`DomainSeq.stepBackground`, the minimiser of the torus in the axial gauge of
the mean rule): for real `B` near `0` our background at the data `e^{iB}` of a layer is a regular
critical configuration in the axial gauge (`RetainedVariational.AxialCriticalField`,
`Core/StepDataBridge.lean`), so it is the background field `W(ιB)`, `ιB` the rows of `B`
(`DomainSeq.layerRows`); `W` is analytic in the complex rows, so the background is real analytic
in `B` at `0`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.lieRows`: fields of `𝔤` on the lattices `T^{(j)}` as upstream's
  rows on the bonds of the layers of `D.toSeqDom`, a real linear map.
* `CoreLean.WilsonLoop.DomainSeq.layerRows`: the same for a field on one lattice `T^{(j)}`, a
  continuous real linear map; `CoreLean.WilsonLoop.DomainSeq.formRows`: the rows of the
  projection onto `𝔤` of a form with values in `M_N(ℂ)`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.toLayer_expMul`, `toLayer_expLayer`: our data `e^{iB} V₀` on the
  bonds of the layers are upstream's moved data of the rows of `B`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.axialCriticalField_stepBackground`: the background
  of a step is a regular critical configuration of its data in the axial gauge.
* `CoreLean.WilsonLoop.DomainSeq.exists_analyticAt_stepBackground_expLayer`: **the background of a
  step is real analytic in the data `e^{iB}` of a layer at `B = 0`**, on every sequence of
  domains with a large block size `M`.

## Implementation notes

* **The base.**  The statement is at the trivial base `V₀ = 1`, `U₀ = 1`, which is what the
  polarisation reads (`def:polarisation`).  Upstream's theorem holds at every regular base, but it
  asks that `U₀` be minimal in the class `𝔘(a^v_0)` with upstream's own number `a^v_0`
  (`MinimalField`), while our background is minimal in the class of the numbers of
  `thm:minimiser` of the setting; at `U₀ = 1` the two agree, the action of `1` being `0`
  (`RetainedVariational.minimalField_one`).  At a non-trivial base a comparison of the two
  minimality classes is needed first.
* **Complex rows.**  The Core's statement is for complex `B` with values in `𝔤^c`, with bounds on
  the derivatives; only the real analyticity at `B = 0` is stated here.  Upstream's theorem has the
  complex statement.
* **The sequences.**  Upstream's theorem assumes `10 M < L^{m_𝕋}`, which the Core's
  `def:sequence` does not state; `exists_trivialBackgroundField` removes it by reblocking, so no
  such hypothesis is made here.

## References

* Core, `thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`, `def:minimal`,
  `def:axial-gauge`, `def:step-setting`, `lem:action`(i), `def:polarisation`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The fields of `𝔤` on the bonds of the layers as upstream's rows -/

namespace WilsonLoop

open Lattices SequenceIndex RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (hG : G.LieInput)

/-- **Fields of `𝔤` on the lattices `T^{(j)}` as upstream's rows on the bonds of the layers**
(`LBond D.toSeqDom → M_N(ℂ)`, the variables `B` of upstream's `thm:background-field`): the row at
the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`, read as `Data.toLayer` reads data. -/
def lieRows :
    ((j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) →ₗ[ℝ] (LBond D.toSeqDom → Mat) where
  toFun B c := LieSpace.val (B c.scale (c.1.2.2, D.lbondSite c))
  map_add' _ _ := by funext c; simp
  map_smul' _ _ := by funext c; simp

variable {D hG}

@[simp]
theorem lieRows_apply (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG)
    (c : LBond D.toSeqDom) :
    D.lieRows hG B c = LieSpace.val (B c.scale (c.1.2.2, D.lbondSite c)) :=
  rfl

/-- The row of `B` at the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`. -/
theorem lieRows_toLBond (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) {j : ℕ}
    (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    D.lieRows hG B (D.toLBond hj b hb) = LieSpace.val (B j b) := by
  rw [lieRows_apply, D.lbondSite_toLBond]
  rfl

variable (hG) in
/-- **Rows of `𝔤` are the rows of a field of `𝔤`**, `0` off the bonds of the layers, with the same
bound. -/
theorem exists_lieRows_eq {b : LBond D.toSeqDom → Mat} (hb : ∀ c, b c ∈ G.lie) :
    ∃ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      D.lieRows hG B = b ∧ ∀ j b', ‖LieSpace.val (B j b')‖ ≤ ‖b‖ := by
  classical
  refine ⟨fun j b' ↦ if h : ∃ hj, b' ∈ D.layerBonds j hj then
    LieSpace.mk (b (D.toLBond h.1 b' h.2)) (hb _) else 0, funext fun c ↦ ?_, fun j b' ↦ ?_⟩
  · rw [lieRows_apply, dite_eq_left ⟨c.2.1, D.mem_layerBonds_lbondSite c⟩]
    exact congrArg b (D.layerBondEquiv.right_inv c)
  · dsimp only
    split_ifs with h
    · exact norm_le_pi_norm b _
    · simp

/-- The rows of a field of `𝔤` lie in `𝔤`. -/
theorem lieRows_mem_lie (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG)
    (c : LBond D.toSeqDom) : D.lieRows hG B c ∈ G.lie :=
  LieSpace.val_mem _

/-- **The data `e^{iB} V₀` on the bonds of the layers are upstream's moved data**
`e^{iB(c)} V₀(c)` of the rows of `B` (`retainedBackgroundMovedData`, Core
`thm:background-field`: `V_B(c) = e^{iB(c)} V₀(c)`). -/
theorem toLayer_expMul (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (V₀ : Data G S) :
    (Data.expMul hG B V₀).toLayer D =
      retainedBackgroundMovedData (V₀.toLayer D) (D.lieRows hG B) :=
  rfl

variable (D hG) in
/-- **A field of `𝔤` on the layer `j` as upstream's rows**: the rows (`lieRows`) of the field
which is `B` on `T^{(j)}` and `0` on the other lattices; a continuous real linear map. -/
def layerRows (j : ℕ) :
    (Fin 4 × Site (S.cellNum j) → LieSpace hG) →L[ℝ] (LBond D.toSeqDom → Mat) :=
  LinearMap.toContinuousLinearMap
    (D.lieRows hG ∘ₗ LinearMap.single ℝ (fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) j)

theorem layerRows_apply (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.layerRows hG j B =
      D.lieRows hG (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) j B) :=
  rfl

/-- **The data `e^{iB}` of the layer `j` on the bonds of the layers are upstream's moved data**
of the trivial data and the rows of `B` (`retainedBackgroundMovedData`). -/
theorem toLayer_expLayer (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    (Data.expLayer hG j B).toLayer D = retainedBackgroundMovedData 1 (D.layerRows hG j B) :=
  toLayer_expMul _ 1

variable (D hG) in
/-- **The rows of a form of the layer `j`**: upstream's rows (`layerRows`) of its projection onto
`𝔤` (`projForm`), a continuous real linear function of the forms with values in `M_N(ℂ)`; for a
form with values in `𝔤` they are its rows (`formRows_valForm`). -/
def formRows (j : ℕ) : Form1 N (S.cellNum j) →L[ℝ] (LBond D.toSeqDom → Mat) :=
  (D.layerRows hG j).comp (projForm hG)

@[simp]
theorem formRows_apply (j : ℕ) (B : Form1 N (S.cellNum j)) :
    D.formRows hG j B = D.layerRows hG j (projForm hG B) :=
  rfl

@[simp]
theorem formRows_valForm (j : ℕ) (A : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.formRows hG j (valForm hG A) = D.layerRows hG j A := by
  rw [formRows_apply, projForm_valForm]

/-- The rows of a form take their values in `𝔤`. -/
theorem formRows_mem_lie (j : ℕ) (B : Form1 N (S.cellNum j)) (c : LBond D.toSeqDom) :
    D.formRows hG j B c ∈ G.lie :=
  lieRows_mem_lie _ c

/-! ### The background of a step as upstream's background field -/

variable [NeZero N] [CompactSpace G.carrier]

/-- **The background of a step is a regular critical configuration of its data in the axial
gauge** (Core `def:step-setting`(iii), `thm:minimiser`(i), (ii), `def:axial-gauge`): in the
setting of a step with `L ≤ M_c`, `0 ≤ B₃`, `ε₁ ≤ a^v_1` and `B₃ ε₁ ≤ c₂`, the background
`U_{n+1}` of the mean rule takes its values in `G`, has the data `V`, is upstream's regular field
with the constant `B₃ ε₁` and critical field, and is in upstream's axial gauge relative to `1`
(`RetainedVariational.AxialCriticalField`; `IsStepSetting.layerData_stepBackground`,
`IsStepSetting.regularField_stepBackground`, `IsStepSetting.criticalField_stepBackground`,
`IsStepSetting.axialOnBlock_stepBackground`). -/
theorem IsStepSetting.axialCriticalField_stepBackground {r : ℝ} {hr : G.IsLogRadius r}
    {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) :
    AxialCriticalField D.toSeqDom hG (B₃ * ε₁) (V.toLayer D) RelativeAverage.oneC
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0) :=
  ⟨⟨fun μ x ↦ by rw [Config.cast_apply]; exact stepBackground_apply_mem ..,
      hset.layerData_stepBackground hLMc hB₃ hε₁ hc _⟩,
    hset.regularField_stepBackground hLMc hB₃ hε₁ _, hset.criticalField_stepBackground hLMc hε₁ _,
    inAxialGauge_oneC_of_axialOnBlock _ _ (hset.axialOnBlock_stepBackground hLMc hB₃ hε₁ hc)⟩

variable (G) in
/-- **The background of a step is analytic in the data `e^{iB}` of a layer at `B = 0`** (Core,
`thm:background-field`(iii) at the trivial base `V₀ = 1`, `U₀ = 1`:
`U(B) = (e^{ia₀ℋ(𝔟_B)})^{w_B}` with `ℋ(𝔟_B)` and `w_B` holomorphic in `B`, the minimiser of the
data `e^{iB}` in the axial gauge for real `B`).  For a connected group there is a block size
`M_c`, depending on `L` and `G` only, such that for every sequence of domains with `L` and block
size `M = L^e ≥ M_c`, every layer `j` and every numbers `a^v_0, a^v_1` and
`B₃ ≥ 1` for which the data `e^{iB}` of the layer `j` are in the setting of a step for `B` near
`0` with every small constant `ε > 0`, the values on the positive bonds of the background
`U_{n+1}(e^{iB})` of the mean rule (`stepBackground`) are real analytic functions of `B` at `0`.

The proof identifies the background with the background field at the trivial base
(`RetainedVariational.exists_trivialBackgroundField`, from upstream's
`RetainedVariational.retained_background_field`) at the rows of `B` (`layerRows`): for real `B`
near `0` the background is a regular critical configuration of the data `e^{iB}` in the axial
gauge with upstream's `a^v_0` (`IsStepSetting.regularField_stepBackground`,
`IsStepSetting.criticalField_stepBackground`, `IsStepSetting.axialOnBlock_stepBackground`,
`IsStepSetting.layerData_stepBackground`, `toLayer_expLayer`), and the background field is the
only such configuration; it is analytic in the complex rows. -/
theorem exists_analyticAt_stepBackground_expLayer [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      [NeZero R] (D : DomainSeq S e he R), S.L = L → Mc ≤ S.L ^ e →
      ∀ {a₀v a₁v B₃ : ℝ} {n : ℕ} (j : ℕ), 1 ≤ B₃ →
      (∀ᶠ ε in 𝓝[>] 0, ∀ᶠ B in 𝓝 0,
        D.IsStepSetting hr hG a₀v a₁v B₃ S.L n (Data.expLayer hG j B) ε) →
      ∀ σ w, AnalyticAt ℝ (fun B ↦ ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v
        (Data.expLayer hG j B) σ w : GLN) : Mat)) 0 := by
  obtain ⟨Mc, aV0, ρ, haV0, hρ, hW⟩ :=
    exists_trivialBackgroundField hG G.isClosed_mats G.isConnected_carrier L
  refine ⟨Mc, fun {r} hr ⦃S⦄ ⦃e⦄ ⦃he⦄ ⦃R⦄ _ D hL hMc {a₀v a₁v B₃ n} j hB₃ hset σ w ↦ ?_⟩
  obtain ⟨_, hε₀⟩ := hset.exists
  obtain ⟨_, hB₀⟩ := hε₀.exists
  -- the background field at the trivial base on `D.toSeqDom`
  obtain ⟨F, hFa, -, hF⟩ := hW D.toSeqDom hL hMc hB₀.twentySeven_le_R
  -- a constant `ε₁` of the regularity of the data `e^{iB}` with `B₃ ε₁ ≤ a^v_0, c₂`
  have hc₂ := regAvgSmallConst_pos G hr.pos S.L_pos
  have hδ : 0 < min aV0 (regAvgSmallConst G r S.L) / B₃ :=
    div_pos (lt_min haV0 hc₂) (by linarith)
  obtain ⟨ε₁, hε₁, hε₁I⟩ := (hset.and (Ioo_mem_nhdsGT hδ)).exists
  have hB₃ε₁ : B₃ * ε₁ ≤ min aV0 (regAvgSmallConst G r S.L) := by
    have h := hε₁I.2
    rw [lt_div_iff₀ (by linarith)] at h
    linarith
  -- the rows of `B` near `0` are in the ball of the theorem
  have hι : ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (S.cellNum j) → LieSpace hG),
      ‖D.layerRows hG j B‖ ≤ ρ := by
    filter_upwards [(D.layerRows hG j).continuous.tendsto' 0 0 (map_zero _)
      |>.eventually (Metric.closedBall_mem_nhds 0 hρ)] with B hB
    simpa using hB
  -- for real `B` near `0` the background is the background field, by its uniqueness
  have hEq : ∀ᶠ B in 𝓝 0, (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v
      (Data.expLayer hG j B)).cast D.size_eq_N0 = F (D.layerRows hG j B) := by
    filter_upwards [hε₁, hι] with B hs hB
    have ha₁ := hs.le_a₁v_of_one_le hB₃
    have h := (hs.axialCriticalField_stepBackground le_rfl (by linarith) ha₁
      (hB₃ε₁.trans (min_le_right _ _))).mono (hB₃ε₁.trans (min_le_left _ _))
    rw [toLayer_expLayer] at h
    exact (hF _ (fun c ↦ lieRows_mem_lie _ c) hB).2 _ h
  -- the conclusion, read at the real points
  refine (((hFa 0 (fun _ ↦ (lieCSubmodule hG).zero_mem) (by rw [norm_zero]; exact hρ.le) σ
    (w.cast D.size_eq_N0)).restrictScalars (𝕜 := ℝ)).comp_of_eq
    ((D.layerRows hG j).analyticAt 0) (map_zero _)).congr ?_
  filter_upwards [hEq] with B hB
  simp only [Function.comp_apply, ← hB, Config.cast_apply_cast]

end DomainSeq

end WilsonLoop

end CoreLean
