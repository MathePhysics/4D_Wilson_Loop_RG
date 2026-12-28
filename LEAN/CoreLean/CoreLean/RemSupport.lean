module

public import CoreLean.RemVgLocal
public import CoreLean.RemVJY
public import CoreLean.RemVZero
public import CoreLean.RemRestrictStar
public import CoreLean.RemVJLocal

@[expose] public section

/-! # The support statement of `lem:remainder-local`(ii)

"They vanish unless `Y` meets the set of the points within the distance `4La_n` of `Λ`": `𝐕_g(Y)` and `𝐕_J(Y)` read `A`
through `B̃|_{𝖻'^*}` (`Vg_restrict` with the holomorphy of the terms at `0`, `VJQ_restrictStar`), and if no bond of
`𝖻'` has its point in a cell of `Y`, `A|_{𝖻'^*}` vanishes at the bonds whose points lie in the cells of `Y`, so that
the functions equal their values at `0` (`VgQ_local`, `VJQ_local`), which are `0` (`VgQ_zero`, the bound of `VJQ_Y` at
`0`). A bond of `𝖻^*(Λ)` lies within `a_n` of `Λ`, so the hypothesis holds when `Y` does not meet the
`4La_n`-neighbourhood of `Λ`.
* `cubeTQ_congr`, `VgQ_support`, `VJQ_support`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- A cube term is unchanged where the functions of its lifts are. -/
lemma cubeTQ_congr {β : Type*} [DecidableEq β] {W : Type*} (σ₀ : Finset β) (P : Finset σ₀ → Prop) [DecidablePred P]
    (l : List σ₀) (FQ : Finset σ₀ → W → (σ₀ → ℂ) → ℂ) (σ : Finset β) {A₁ A₂ : W} (h : ∀ σ', FQ σ' A₁ = FQ σ' A₂) :
    cubeTQ σ₀ P l FQ σ A₁ = cubeTQ σ₀ P l FQ σ A₂ := by
  unfold cubeTQ
  simp only [h]

/-- **`𝐕_g(Y)` vanishes** at a quadruple admissible on `Y_s` and `‖gA‖ < r₁` if no bond of `𝖻'` has its point in a cell
of `Y`. -/
theorem VgQ_support {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₃ Cbt Cb₂ c' : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₃ ∧ 0 ≤ Cbt ∧ 0 ≤ Cb₂ ∧ 0 < c' ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM → 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM →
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
      ∀ (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k)
        (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) →
      ∀ (g : ℝ) (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      (∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) → Yy y = Y →
        ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) (Quad.move U v) →
      ∀ (A : Form1 N (nn (hS S) S.mT S.k n)) {r₁ : ℝ}, 0 < r₁ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁) ^ 2))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cbt) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cbt) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cbt) * r₁) ^ 2))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁ < a7 (hS S) rM →
      ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁) ^ 2)) ≤ c' →
      ‖(g : ℂ) • A‖ < r₁ →
      (∀ μ z, levelPoint S n z ∈ (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c) → (μ, z) ∉ bset) →
      VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A = 0 := by
  obtain ⟨c₀, Cb₁, Cb₃, hc₀, hCb₁, hCb₃, HL⟩ := VgQ_local G hGc hN h h28 rM hrM
  obtain ⟨c₁, Cbt, hc₁, hCbt, HCT⟩ := cube_term_rows G hGc hN h h28 rM hrM
  obtain ⟨c₂, Cb₂, c', hc₂, hCb₂, hc', HGY⟩ := gaugeY_Y G hGc hN h h28 rM hrM
  refine ⟨min c₀ (min c₁ c₂), Cb₁, Cb₃, Cbt, Cb₂, c', lt_min hc₀ (lt_min hc₁ hc₂), hCb₁, hCb₃, hCbt, hCb₂, hc', ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 hM6 RW hG ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hmn U v hv hs cset bset hcO g Yy Y hYy hadm A r₁ hr₁ hr₁a hr₁s hr₃a
    hr₃s hrta hrts hr₂a hr₂c hgA hb
  have h𝔔0 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₀ 9 q := fun q _ hx =>
    qSmall_mono_c (min_le_left _ _) (h𝔔 q hx)
  have h𝔔1 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_left _ _)) (h𝔔 q hx)
  have h𝔔2 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₂ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_right _ _)) (h𝔔 q hx)
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hmono : ∀ (Cb x : ℝ), 0 ≤ Cb → 0 ≤ x → x ≤ r₁ → ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x) ^ 2)) ≤ ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2)) := by
    intro Cb x hCb hx hxr
    have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by positivity
    have a1 : (1 + 2 * Lr (hS S) ^ 3 * Cb) * x ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ :=
      mul_le_mul_of_nonneg_left hxr h1K
    have a2 : ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x) ^ 2 ≤ ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1K hx) a1 2
    have a3 := mul_le_mul_of_nonneg_left a2 hCul
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 2 * Lr (hS S) ^ 3 by positivity)
    exact add_le_add a1 a4
  have hin : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => ((0 : ℂ), A)) 0 :=
    analyticAt_const.prod analyticAt_id
  -- the restriction to `𝖻'^*`, which the terms read only
  have hRle : ‖restrictStarL (N := N) cset bset A‖ ≤ ‖A‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z => norm_restrictStarW_le cset bset A μ z
  have hgRA : ‖(g : ℂ) • restrictStarL (N := N) cset bset A‖ < r₁ := by
    rw [norm_smul]; rw [norm_smul] at hgA
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRle (norm_nonneg _)) hgA
  -- the cube terms are holomorphic at `0` and read `A` on `𝖻'^*` only
  have hTan : ∀ k ∈ Finset.univ.filter (fun k => stepCellsW S n mw hmw hC k ⊆ Y),
      AnalyticAt ℂ ((fun k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n) => cubeTQ (stepSigma0 S n mw hmw hC hmn k)
            (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := (walkSeq S n mw hmw hC)) S.mM n
              (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
              (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
            (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
            (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A)) k (Y \ stepCellsW S n mw hmw hC k)) 0 := by
    intro k hk
    have hkY : stepCellsW S n mw hmw hC k ⊆ Y := (Finset.mem_filter.1 hk).2
    have hσ₀ : ((stepSigma0 S n mw hmw hC hmn k : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
        Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆ paramCubes (S := (walkSeq S n mw hmw hC)) S.mM n (stepYc S n mw hmw hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
    show AnalyticAt ℂ (cubeTQ _ _ _ _ _) 0
    unfold cubeTQ liftT
    by_cases hcnd : Y \ stepCellsW S n mw hmw hC k ⊆ stepSigma0 S n mw hmw hC hmn k ∧
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := (walkSeq S n mw hmw hC)) S.mM n
          (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
          (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
          (liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k))
    · simp only [if_pos hcnd]
      have hfin := map_liftF hcnd.1
      generalize liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k) = σ' at hfin ⊢
      replace hfin : finT σ' = Y \ stepCellsW S n mw hmw hC k := hfin
      have hσ'P : ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
          paramCubes (S := (walkSeq S n mw hmw hC)) S.mM n (stepYc S n mw hmw hC k) :=
        (Finset.coe_subset.2 (finT_sub σ')).trans hσ₀
      have hsub : YSigma (S := (walkSeq S n mw hmw hC)) S.mM n (stepYc S n mw hmw hC k)
          ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆ ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) := by
        intro x hx
        simp only [YSigma, Set.mem_preimage, Set.mem_union] at hx ⊢
        rcases hx with hx | hx
        · obtain ⟨c, hc', hxc⟩ := Set.mem_iUnion₂.1 hx
          exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (hkY hc'), hxc⟩
        · obtain ⟨c, hc', hxc⟩ := Set.mem_iUnion₂.1 hx
          rw [Finset.mem_coe, hfin] at hc'
          exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (Finset.mem_sdiff.1 hc').1, hxc⟩
      have hρ : ∀ s : stepSigma0 S n mw hmw hC hmn k → ℂ, (∀ i, ‖s i‖ < Real.exp κp) →
          ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun s hs c => hs _
      have hφ0 : ∀ w : ℂ, LieCQuad G (v + (0 : ℂ →L[ℂ] _) w) := fun w => by simpa using hv
      have hφs0 : ∀ (w : ℂ) μ ν x, (v + (0 : ℂ →L[ℂ] _) w).2.1 μ ν x = -(v + (0 : ℂ →L[ℂ] _) w).2.1 ν μ x :=
        fun w => by simpa using hs
      have H := HCT S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) hG h𝔔1 hloc
        (hPF (stepYc S n mw hmw hC k)) hκ (finT σ') hσ'P U v (0 : ℂ →L[ℂ] _) hφ0 hφs0 cset bset hcO g
        (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
        (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n)) hrta hrts (restrLift σ') hρ
        (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList σ' (0 : ℂ) 0
        (by simpa using hadm.mono hsub) (by simpa using hr₁)
      refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun A' => ?_)
      simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
      rfl
    · simp only [if_neg hcnd]
      exact analyticAt_const
  have hTR : ∀ k ∈ Finset.univ.filter (fun k => stepCellsW S n mw hmw hC k ⊆ Y), ∀ A₁ A₂,
      restrictStarL (N := N) cset bset A₁ = restrictStarL (N := N) cset bset A₂ →
      (fun k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n) => cubeTQ (stepSigma0 S n mw hmw hC hmn k)
            (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := (walkSeq S n mw hmw hC)) S.mM n
              (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
              (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
            (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
            (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A)) k (Y \ stepCellsW S n mw hmw hC k) A₁ = (fun k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n) => cubeTQ (stepSigma0 S n mw hmw hC hmn k)
            (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := (walkSeq S n mw hmw hC)) S.mM n
              (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
              (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
            (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
            (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A)) k (Y \ stepCellsW S n mw hmw hC k) A₂ := by
    intro k _ A₁ A₂ hA
    exact cubeTQ_congr _ _ _ _ _ fun σ' =>
      cubeFQ_restrictStar S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g _ hA
  -- the gauge-fixing terms are holomorphic at `0`
  have hGan : ∀ y ∈ (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => Yy y = Y),
      AnalyticAt ℂ (gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) g y) 0 := by
    intro y hy
    obtain ⟨hyΓ', hyY⟩ := Finset.mem_filter.1 hy
    have hyΓ : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hyΓ').2
    have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb₂ := by positivity
    have H := HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW)
      (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔2 U v (0 : ℂ →L[ℂ] _) cset bset hcO y hyΓ
      (RW := RW) _ (hYy y hyΓ hyY) (0 : ℂ) (by simpa using hadm) g 0
      (by simpa using lt_of_le_of_lt (mul_nonneg h1K hr₁.le) hr₂a)
      (by simpa using (hmono Cb₂ 0 hCb₂ le_rfl hr₁.le).trans hr₂c)
    refine (AnalyticAt.comp_of_eq H.1 hin rfl).congr (Filter.Eventually.of_forall fun A' => ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
  have hstep1 : VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A =
      VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y
        (restrictStarL (N := N) cset bset A) := by
    unfold VgQ
    exact Vg_restrict (restrictStarL cset bset) (restrictStarL_idem cset bset) (g : ℂ) _ _ _ _ _ _ Y A
      (fun k hk => ⟨(hTan k hk).contDiffAt, hTR k hk⟩)
      (fun y hy => ⟨(hGan y hy).contDiffAt, fun A₁ A₂ hA => gaugeYW_restrictStar S n cset bset rM _ g y hA⟩)
  -- `A|_{𝖻'^*}` vanishes at the bonds whose points lie in the cells of `Y`
  have hEq : (Quad.move U v).EqOn (Quad.move U v) ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have hstep2 := HL S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hM6 (RW := RW) hG h𝔔0 hloc hPF hκ hmn U U v v hv hv
    hs hs cset bset hcO g Yy Y hYy hadm hadm (hEq.mono Set.inter_subset_left) (restrictStarL (N := N) cset bset A) 0 hr₁a hr₁s hr₃a hr₃s hgRA (by simpa using hr₁)
    (fun μ z hz _ => by
      show restrictStarW cset bset A μ z = 0
      unfold restrictStarW
      rw [if_neg]
      intro hmem
      exact hb μ z hz hmem.1)
  rw [hstep1, hstep2]
  exact VgQ_zero S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y

/-- **`𝐕_J(Y)` vanishes** at a quadruple admissible on `Y_s` if no bond of `𝖻'` has its point in a cell of `Y`. -/
theorem VJQ_support {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 * S.L ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := (walkSeq S n mw hmw hC)) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
      ∀ (g : ℝ) (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) →
          Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      (∀ c ∈ cset, Yr (Sum.inl c) = Y → ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S n (cb (hS S) S.mT S.k n c).2) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
        z ∈ ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))) →
      (∀ b ∈ bset, Yr (Sum.inr b) = Y → ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S n b.2) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))) →
      Admissible hD RW 𝔔 ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) (Quad.move U v) →
      ∀ (A : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ z, levelPoint S n z ∈ (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c) → (μ, z) ∉ bset) →
      VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U v) Y A = 0 := by
  obtain ⟨c, Cb₁, Cb₂, rd, Cd, hc, -, -, hrd, -, H⟩ := VJQ_Y G hG hGc hN h h28 rM hrM
  refine ⟨c, hc, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML h3L hR8 h22 RW 𝔔 h𝔔 U v cset bset hcO hbO g Yr Y hballC
    hballB hadm A hb
  -- `A` is read through `A|_{𝖻'^*}`, which vanishes at the bonds whose points lie in the cells of `Y`
  have e1 : VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U v) Y A =
      VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U v) Y (restrictStarW cset bset A) :=
    VJQ_restrictStar S n mw hmw hC hG cset bset rM g Yr _ Y (restrictStarW_idem cset bset A).symm
  have e2 : VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U v) Y (restrictStarW cset bset A) =
      VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U v) Y 0 :=
    VJQ_local mw hmw hC hn hlev hD (RW := RW) h3L hR8 h22 hG cset bset hcO hbO rM g Yr Y hballC hballB _ _
      (fun _ _ _ _ => rfl) _ _ (fun μ z hz _ => by
        show restrictStarW cset bset A μ z = 0
        unfold restrictStarW
        rw [if_neg]
        intro hmem
        exact hb μ z hz hmem.1)
  -- the bound of `VJQ_Y` at `A = 0` is `0`
  have ha7 := a7_pos (h := hS S) hrM
  have hB := (H S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW := RW) 𝔔 h𝔔 U v (0 : ℂ →L[ℂ] _) cset bset hcO
    hbO g Yr Y ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) hballC hballB (0 : ℂ) (by simpa using hadm) 0 (by simpa using ha7) (by simp)
    (by simpa using ha7) (by simpa using hrd)).2
  simp only [ContinuousLinearMap.zero_apply, add_zero, smul_zero, norm_zero, mul_zero, zero_add, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hB
  rw [e1, e2]
  exact norm_le_zero_iff.1 hB

end WalkFamilies
end CoreLean
