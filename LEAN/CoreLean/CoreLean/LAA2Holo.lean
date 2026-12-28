module

public import CoreLean.RemVQuadDef
public import CoreLean.RemCubeTermRows
public import CoreLean.RemGaugeY
public import CoreLean.RemUnions

@[expose] public section

/-! # The terms of `𝐕_g(Y)` are holomorphic at `0`

`lem:remainder-local`(ii), as it enters `VgQ_transport`: the terms of `𝐕_g(Y)` at a quadruple admissible on the sites of
the cells of `Y` are holomorphic in `A` at `0`.
* A cube term with the union `Y`, of a cube `□` of the step whose cells lie in `Y`, is the term of the lift `σ'` of
  `Y ∖ Y_c(□)`, with `Y(σ') ⊂ Y`; at the constant family it is holomorphic at `0` by `cube_term_rows`, with a radius
  `r₁ > 0` of the forms `gA` which makes the data at the rows small (`exists_small_r`, from `c₁₂ > 0`)
  (`cubeTQ_analyticAt_zero`).
* A gauge-fixing term of a site `y ∈ Γ_{n+1}` whose union is `Y` reads the quadruple on the ball of the radius `½Ma_n`
  about the point of `y`, which lies in the cells of `Y` (`yUnion_ball`); it is holomorphic at `0` by `gaugeY_Y` at the
  constant family (`gaugeYW_analyticAt_zero`).
* `vgHoloConst`: the smaller of the two constants `c` (the size of the small quadruples), positive (`vgHoloConst_pos`).
* `exists_small_r`, `cubeTQ_analyticAt_zero`, `gaugeYW_analyticAt_zero`, `vgHoloConst`, `vgHoloConst_pos`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- **A positive radius with `Kr < a` and `E·P·(Kr + Q·C(Kr)²) ⩽ c`**, for `a, c > 0`: both sides are continuous in `r`
and vanish at `r = 0`. -/
lemma exists_small_r (K E P Q C a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ K * r < a ∧ E * (P * (K * r + Q * (C * (K * r) ^ 2))) ≤ c := by
  have hc1 : Continuous fun r : ℝ => K * r := by fun_prop
  have hc2 : Continuous fun r : ℝ => E * (P * (K * r + Q * (C * (K * r) ^ 2))) := by fun_prop
  have f1 : Tendsto (fun r : ℝ => K * r) (𝓝 0) (𝓝 0) := by simpa using hc1.tendsto (0 : ℝ)
  have f2 : Tendsto (fun r : ℝ => E * (P * (K * r + Q * (C * (K * r) ^ 2)))) (𝓝 0) (𝓝 0) := by
    simpa using hc2.tendsto (0 : ℝ)
  have e1 := f1.eventually (Iio_mem_nhds ha)
  have e2 := f2.eventually (Iic_mem_nhds hc)
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ :=
    (((e1.and e2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨r, hr, h1, h2⟩

/-- **The cube terms of `𝐕_g(Y)` are holomorphic at `0`** (see the module documentation), at a quadruple admissible
on the sites of the cells of `Y`. -/
theorem cubeTQ_analyticAt_zero {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (hG : G.LieInput) {ccube cE γ β : ℝ} {RX : ℕ},
      (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c 9 q) →
      IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) →
      ∀ {κp B δ θ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
        {KH : IH → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ω0 : I0 → RWalk hD RW}
        {K0 : I0 → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ωT : IT → RWalk hD RW}
        {KT : IT → Quad (walkSeq S n mw hmw hC) N →
          (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {c₁₂ C₁₉ a₃ a₅ : ℝ},
      (∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) → 0 < κp →
      0 < c₁₂ →
      ∀ (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k)
        (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) →
      ∀ (g : ℝ) (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)), stepCellsW S n mw hmw hC k ⊆ Y →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c))
        (Quad.move U v) →
      AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) =>
        cubeTQ (stepSigma0 S n mw hmw hC hmn k)
          (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n
            (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
            (finT τ : Set _))
          (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
          (fun σ' A' => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g
            (Quad.move U v) A')
          (Y \ stepCellsW S n mw hmw hC k) A) 0 := by
  obtain ⟨c₁, Cb₁, hc₁, hCb₁, HCT⟩ := cube_term_rows G hGc hN h h28 rM hrM
  refine ⟨c₁, hc₁, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW hG ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hc₁₂ hmn U v hv hs cset bset hcO g Y k hkY hadm
  -- a radius `r₁` of the forms `gA` which makes the data small
  obtain ⟨r₁, hr₁, hr₁a, hr₁s⟩ := exists_small_r (1 + 2 * Lr (hS S) ^ 3 * Cb₁) (Real.exp (112 * κp))
    ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ (2 * Lr (hS S) ^ 3) (Cul (hS S) rM)
    (a7 (hS S) rM) c₁₂ (a7_pos hrM) hc₁₂
  set C := ⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
    cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c with hCd
  have hσ₀ : ((stepSigma0 S n mw hmw hC hmn k : Finset (Tor (ellT (walkSeq S n mw hmw hC).L
      (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
      paramCubes (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k) := by
    intro c hc
    simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq,
      Set.mem_setOf_eq] using hc
  unfold cubeTQ liftT
  by_cases hc : Y \ stepCellsW S n mw hmw hC k ⊆ stepSigma0 S n mw hmw hC hmn k ∧
      (fun τ : Finset (stepSigma0 S n mw hmw hC hmn k) => ∀ c ∈ τ, c.val ∈ reachCells
        (S := walkSeq S n mw hmw hC) S.mM n
        (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
        (liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k))
  · simp only [if_pos hc]
    set σ' := liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k) with hσ'd
    have hfin : finT σ' = Y \ stepCellsW S n mw hmw hC k := map_liftF hc.1
    have hσ'P : ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
        Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
        paramCubes (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k) :=
      (Finset.coe_subset.2 (finT_sub σ')).trans hσ₀
    have htor : stepYc S n mw hmw hC k ∪ ⋃ c ∈ ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L
        (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
        cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c ⊆ C := by
      intro p hp
      rcases hp with hp | hp
      · obtain ⟨c, hc', hpc⟩ := Set.mem_iUnion₂.1 hp
        exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (hkY hc'), hpc⟩
      · obtain ⟨c, hc', hpc⟩ := Set.mem_iUnion₂.1 hp
        rw [Finset.mem_coe, hfin] at hc'
        exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (Finset.mem_sdiff.1 hc').1, hpc⟩
    have hsub : YSigma (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k)
        ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
          Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
        (walkSeq S n mw hmw hC).ef ⁻¹' C :=
      fun x hx => htor hx
    -- holomorphy at `0`: `cube_term_rows` at the constant family
    have hφ0 : ∀ w : ℂ, LieCQuad G (v + (0 : ℂ →L[ℂ] _) w) := fun w => by simpa using hv
    have hφs0 : ∀ (w : ℂ) μ ν x, (v + (0 : ℂ →L[ℂ] _) w).2.1 μ ν x = -(v + (0 : ℂ →L[ℂ] _) w).2.1 ν μ x :=
      fun w => by simpa using hs
    have hρ : ∀ s : stepSigma0 S n mw hmw hC hmn k → ℂ, (∀ i, ‖s i‖ < Real.exp κp) →
        ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun s hs c => hs _
    have H := HCT S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) hG h𝔔 hloc
      (hPF (stepYc S n mw hmw hC k)) hκ (finT σ') hσ'P U v (0 : ℂ →L[ℂ] _) hφ0 hφs0 cset bset hcO g
      (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
      (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n)) hr₁a hr₁s (restrLift σ') hρ
      (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList σ' (0 : ℂ)
      (0 : Form1 N (nn (hS S) S.mT S.k n)) (by simpa using hadm.mono hsub) (by simpa using hr₁)
    have hin : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => ((0 : ℂ), A)) 0 :=
      analyticAt_const.prod analyticAt_id
    refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun A => ?_)
    simp only [Function.comp_apply, zero_apply, add_zero]
    rfl
  · simp only [if_neg hc]
    exact analyticAt_const

/-- **The gauge-fixing terms of `𝐕_g(Y)` are holomorphic at `0`** (see the module documentation), at a quadruple
admissible on the sites of the cells of `Y = yUnion(y)`. -/
theorem gaugeYW_analyticAt_zero {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) →
      ∀ (y : Site (nn (hS S) S.mT S.k (n + 1))), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      ∀ (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), yUnion S n y = Y →
      Admissible hD RW 𝔔
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c))
        (Quad.move U v) →
      ∀ g : ℝ, AnalyticAt ℂ (gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) g y) 0 := by
  obtain ⟨c₂, Cb₂, c', hc₂, hCb₂, hc', HGY⟩ := gaugeY_Y G hGc hN h h28 rM hrM
  refine ⟨c₂, hc₂, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW 𝔔 h𝔔 U v cset bset hcO y hyΓ Y hyY hadm g
  have ha7 := a7_pos (h := hS S) hrM
  have H := (HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW) 𝔔 h𝔔 U v (0 : ℂ →L[ℂ] _) cset bset hcO
    y hyΓ (RW := RW) _ (fun z hz => yUnion_ball S n mw hmw hC y Y hyY z hz) (0 : ℂ) (by simpa using hadm) g 0
    (by simpa using ha7) (by simpa using hc'.le)).1
  have hin : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => ((0 : ℂ), A)) 0 :=
    analyticAt_const.prod analyticAt_id
  refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun A => ?_)
  simp only [Function.comp_apply, zero_apply, add_zero]

/-- **The size of the small quadruples for the terms of `𝐕_g`**: the smaller of the constants of
`cubeTQ_analyticAt_zero` and `gaugeYW_analyticAt_zero`. -/
def vgHoloConst {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) : ℝ :=
  min (Classical.choose (cubeTQ_analyticAt_zero G hGc hN h h28 rM hrM))
    (Classical.choose (gaugeYW_analyticAt_zero G hGc hN h h28 rM hrM))

lemma vgHoloConst_pos {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) : 0 < vgHoloConst G hGc hN h h28 rM hrM :=
  lt_min (Classical.choose_spec (cubeTQ_analyticAt_zero G hGc hN h h28 rM hrM)).1
    (Classical.choose_spec (gaugeYW_analyticAt_zero G hGc hN h h28 rM hrM)).1

end WalkFamilies
end CoreLean
