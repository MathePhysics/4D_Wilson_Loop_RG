module

public import CoreLean.RemVQuadDef
public import CoreLean.RemCubeTermRows
public import CoreLean.RemGaugeY

@[expose] public section

/-! # `lem:remainder-local`(iv) at a quadruple: the dependence on `gA` only

"At a fixed quadruple, `g²𝐕_g(Y; A)` and `𝐕_J(Y; A)` depend on `g` and `A` through `gA` only: they are `ψ(gA)` with
functions `ψ` which do not depend on `g`." The data `𝔟 = PΛB'(gA)`, the cube functions, the gauge-fixing terms and the
Jacobian terms read `gA` only (`rowsQ_smul`, `cubeFQ_smul`, `gaugeYW_smul`, `jacRW_smul`), so they are the functions at
`g = 1` evaluated at `gA`; with `T₂(ψ(g·))(A) = (T₂ψ)(gA)` for `ψ` holomorphic at `0` (`T2_comp_smul`; `Vg_scaling_on`,
which asks this of the terms of the sums only), `g²𝐕_g(Y; g, A) = 𝐕_g(Y; 1, gA)` at a quadruple admissible on the
sites of the cubes of `Y` (`VgQ_scaling`) and `𝐕_J(Y; g, A) = 𝐕_J(Y; 1, gA)` (`VJQ_scaling`): `ψ` is the function at
`g = 1`.
* `Vg_scaling_on`, `rowsQ_smul`, `cubeFQ_smul`, `gaugeYW_smul`, `jacRW_smul`, `VJQ_scaling`, `VgQ_scaling`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {α κ π : Type*} [DecidableEq α]

/-- **`g²𝐕_g(Y; g, A) = 𝐕_g(Y; 1, gA)`** for terms of the form `ψ(gA)` with `ψ` holomorphic at `0`, asked of the terms
of the sums of `𝐕_g(Y)` only. -/
theorem Vg_scaling_on {g : ℂ} (hg : g ≠ 0) (K : Finset κ) (Yc : κ → Finset α) (tψ : κ → Finset α → (ι → F) → ℂ)
    (Py : Finset π) (Yy : π → Finset α) (Gψ : π → (ι → F) → ℂ) (Y : Finset α)
    (htψ : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), AnalyticAt ℂ (tψ k (Y \ Yc k)) 0)
    (hGψ : ∀ y ∈ Py.filter (fun y => Yy y = Y), AnalyticAt ℂ (Gψ y) 0) (A : ι → F) :
    g ^ 2 * Vg g K Yc (fun k σ A => tψ k σ (g • A)) Py Yy (fun y A => Gψ y (g • A)) Y A =
      Vg 1 K Yc tψ Py Yy Gψ Y (g • A) := by
  have h1 : ∑ k ∈ K.filter (fun k => Yc k ⊆ Y),
      (tψ k (Y \ Yc k) (g • A) - T2 (fun A' => tψ k (Y \ Yc k) (g • A')) A) =
      ∑ k ∈ K.filter (fun k => Yc k ⊆ Y), (tψ k (Y \ Yc k) (g • A) - T2 (tψ k (Y \ Yc k)) (g • A)) :=
    Finset.sum_congr rfl fun k hk => by rw [T2_comp_smul g (htψ k hk)]
  have h2 : ∑ y ∈ Py.filter (fun y => Yy y = Y), (Gψ y (g • A) - T2 (fun A' => Gψ y (g • A')) A) =
      ∑ y ∈ Py.filter (fun y => Yy y = Y), (Gψ y (g • A) - T2 (Gψ y) (g • A)) :=
    Finset.sum_congr rfl fun y hy => by rw [T2_comp_smul g (hGψ y hy)]
  unfold Vg
  rw [h1, h2, one_pow, inv_one]
  field_simp

end RemainderLocal

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RelativeAverage
  AxialReference LatticePaths RemainderLocal ParamExp WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The data read `gA` only.** -/
lemma rowsQ_smul (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM g : ℝ) (Φ : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N)
    (A : Form1 N (nn (hS S) S.mT S.k n)) :
    rowsQ S n mw hmw' hC hG cset bset rM g Φ A = rowsQ S n mw hmw' hC hG cset bset rM 1 Φ ((g : ℂ) • A) := by
  simp only [rowsQ, Complex.ofReal_one, one_smul]

/-- **The gauge-fixing terms read `gA` only.** -/
lemma gaugeYW_smul (S : SeqDom) (n : ℕ) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM : ℝ) (W : Config N (nn (hS S) S.mT S.k n)) (g : ℝ)
    (y : Site (nn (hS S) S.mT S.k (n + 1))) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    gaugeYW S n cset bset rM W g y A = gaugeYW S n cset bset rM W 1 y ((g : ℂ) • A) := by
  simp only [gaugeYW, Complex.ofReal_one, one_smul]

/-- **The Jacobian terms read `gA` only.** -/
lemma jacRW_smul (hG : G.LieInput) {h m k j : ℕ} (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ) (W : Config N (nn h m k j)) (g : ℝ)
    (r : (Fin 4 × CoarseL h m k j) ⊕ (Fin 4 × FineL h m k j)) (A : Form1 N (nn h m k j)) :
    jacRW hG cset bset rM W g r A = jacRW hG cset bset rM W 1 r ((g : ℂ) • A) := by
  rcases r with c | b <;> simp only [jacRW, Complex.ofReal_one, one_smul]

end RetainedUnit

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- **`𝐕_J(Y; g, A) = 𝐕_J(Y; 1, gA)`.** -/
theorem VJQ_scaling {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM g : ℝ)
    (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) →
      Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
    (Φ : Quad (walkSeq S n mw hmw hC) N) (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) :
    VJQ S n mw hmw hC hG cset bset rM g Yr Φ Y A = VJQ S n mw hmw hC hG cset bset rM 1 Yr Φ Y ((g : ℂ) • A) := by
  unfold VJQ VJ
  exact Finset.sum_congr rfl fun r _ => jacRW_smul hG cset bset rM _ g r A


/-- **`g²𝐕_g(Y; g, A) = 𝐕_g(Y; 1, gA)`** at a quadruple admissible on the sites of the cubes of `Y`. -/
theorem VgQ_scaling {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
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
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) →
      ∀ (g : ℝ), g ≠ 0 → ∀ (Yy : Site (nn (hS S) S.mT S.k (n + 1)) →
          Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      (∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) → Yy y = Y →
        ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
        z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c)) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c))
        (Quad.move U v) →
      ∀ {r₁ : ℝ}, 0 < r₁ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁) ^ 2))) ≤ c₁₂ →
      ∀ (A : Form1 N (nn (hS S) S.mT S.k n)),
      (g : ℂ) ^ 2 * VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A =
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM 1 Yy (Quad.move U v) Y ((g : ℂ) • A) := by
  obtain ⟨c₁, Cb₁, hc₁, hCb₁, HCT⟩ := cube_term_rows G hGc hN h h28 rM hrM
  obtain ⟨c₂, Cb₂, c', hc₂, hCb₂, hc', HGY⟩ := gaugeY_Y G hGc hN h h28 rM hrM
  refine ⟨min c₁ c₂, Cb₁, lt_min hc₁ hc₂, hCb₁, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW hG ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hmn U v hv hs cset bset hcO g hg Yy Y hYy hadm r₁ hr₁ hr₁a hr₁s A
  have h𝔔1 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx =>
    qSmall_mono_c (min_le_left _ _) (h𝔔 q hx)
  have h𝔔2 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₂ 9 q := fun q _ hx =>
    qSmall_mono_c (min_le_right _ _) (h𝔔 q hx)
  have ha7 := a7_pos (h := hS S) hrM
  set Ys := (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
    (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) with hYsd
  have hin : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => ((0 : ℂ), A)) 0 :=
    analyticAt_const.prod analyticAt_id
  have hφ0 : ∀ w : ℂ, LieCQuad G (v + (0 : ℂ →L[ℂ] _) w) := fun w => by simpa using hv
  have hφs0 : ∀ (w : ℂ) μ ν x, (v + (0 : ℂ →L[ℂ] _) w).2.1 μ ν x = -(v + (0 : ℂ →L[ℂ] _) w).2.1 ν μ x :=
    fun w => by simpa using hs
  -- the terms at `g` are those at `1` evaluated at `gA`
  have htf : (fun k => cubeTQ (stepSigma0 S n mw hmw hC hmn k)
      (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n
        (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
      (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
      (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A)) =
      fun k σ A => cubeTQ (stepSigma0 S n mw hmw hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n
          (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
          (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
        (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM 1 (Quad.move U v) A)
        σ ((g : ℂ) • A) := by
    funext k σ A
    unfold cubeTQ liftT
    split_ifs
    · refine congrArg (fun F => term _ _ F 0) ?_
      funext s
      simp only [cubeFQ, rowsQ, Complex.ofReal_one, one_smul]
    · rfl
  have hGf : gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) g =
      fun y A => gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) 1 y ((g : ℂ) • A) := by
    funext y A
    exact gaugeYW_smul S n cset bset rM _ g y A
  unfold VgQ
  rw [htf, hGf, Complex.ofReal_one]
  refine Vg_scaling_on (Complex.ofReal_ne_zero.2 hg) _ _ _ _ _ _ Y (fun k hk => ?_) (fun y hy => ?_) A
  · -- the cube terms at `1` are holomorphic at `0`
    have hkY : stepCellsW S n mw hmw hC k ⊆ Y := (Finset.mem_filter.1 hk).2
    have hσ₀ : ((stepSigma0 S n mw hmw hC hmn k : Finset (Tor (ellT (walkSeq S n mw hmw hC).L
        (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
        paramCubes (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
    unfold cubeTQ liftT
    by_cases hc : Y \ stepCellsW S n mw hmw hC k ⊆ stepSigma0 S n mw hmw hC hmn k ∧
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n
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
      have hsub : YSigma (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k)
          ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
            Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆ Ys := by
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
      have H := HCT S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) hG h𝔔1 hloc
        (hPF (stepYc S n mw hmw hC k)) hκ (finT σ') hσ'P U v (0 : ℂ →L[ℂ] _) hφ0 hφs0 cset bset hcO 1
        (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
        (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n)) hr₁a hr₁s (restrLift σ') hρ
        (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList σ' (0 : ℂ)
        (0 : Form1 N (nn (hS S) S.mT S.k n)) (by simpa using hadm.mono hsub) (by simpa using hr₁)
      refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun A => ?_)
      simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
      rfl
    · simp only [if_neg hc]
      exact analyticAt_const
  · -- the gauge-fixing terms at `1` are holomorphic at `0`
    obtain ⟨hyΓ', hyY⟩ := Finset.mem_filter.1 hy
    have hyΓ : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hyΓ').2
    have H := (HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW)
      (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔2 U v (0 : ℂ →L[ℂ] _) cset bset hcO y hyΓ
      (RW := RW) _ (hYy y hyΓ hyY) (0 : ℂ) (by simpa using hadm) 1 0 (by simpa using ha7) (by simpa using hc'.le)).1
    refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun A => ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]


end WalkFamilies
end CoreLean
