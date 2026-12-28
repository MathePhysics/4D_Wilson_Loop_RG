module

public import CoreLean.RemCubeTermRows
public import CoreLean.RemGaugeY
public import CoreLean.RemVQuadDef
public import CoreLean.RemT2Family

@[expose] public section

/-! # `𝐕_g(Y)` is holomorphic at the quadruples admissible on `Y`

`lem:remainder-local`(ii) for `𝐕_g(Y; Φ, A)` at the quadruples of a family `Quad.move U (v + φw)`, admissible on the
sites of the cubes of `Y` at `w₀`:
* a cube term with the union `Y` is the term of the lift `σ'` of `Y ∖ Y_c(□)`, formed with the function with parameters
  of `σ'` on `Y(σ') ⊂ Y` (F597), holomorphic at `(w₀, A₀)` and at `(w₀, 0)` by `cube_term_rows` with
  `ρ = restrLift σ'`;
* a gauge-fixing term with the union `Y`, whose union contains the sites within `½Ma_n` of its point (F599), is
  holomorphic there by `gaugeY_Y`;
so `𝐕_g(Y)` is holomorphic at `(w₀, A₀)` (`Vg_family_analyticAt`; `VgQ_Y`).
* `VgQ_Y`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- **`𝐕_g(Y)` at the quadruples of a family is holomorphic in `(w, A)`** at `(w₀, A₀)` if the quadruple at `w₀` is
admissible on the sites of the cubes of `Y`, whose unions of the gauge-fixing terms contain the sites within `½Ma_n` of
their points, and `gA₀` is small. -/
theorem VgQ_Y {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ c' : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ 0 < c' ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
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
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) →
      ∀ (g : ℝ) (Yy : Site (nn (hS S) S.mT S.k (n + 1)) →
          Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      (∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) → Yy y = Y →
        ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
        z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c)) →
      ∀ (w₀ : W), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c))
        (Quad.move U (v + φ w₀)) →
      ∀ (A₀ : Form1 N (nn (hS S) S.mT S.k n)) {r₁ : ℝ},
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁) ^ 2))) ≤ c₁₂ →
      ‖(g : ℂ) • A₀‖ < r₁ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖) ^ 2) ≤ c' →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U (v + φ p.1)) Y p.2)
        (w₀, A₀) := by
  obtain ⟨c₁, Cb₁, hc₁, hCb₁, HCT⟩ := cube_term_rows G hGc hN h h28 rM hrM
  obtain ⟨c₂, Cb₂, c', hc₂, hCb₂, hc', HGY⟩ := gaugeY_Y G hGc hN h h28 rM hrM
  refine ⟨min c₁ c₂, Cb₁, Cb₂, c', lt_min hc₁ hc₂, hCb₁, hCb₂, hc', ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW hG ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0 IT
    ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hmn U v W _ _ _ φ hφ hφs cset bset hcO g Yy Y hYy w₀ hadm A₀ r₁ hr₁a
    hr₁s hA₀ hAg1 hAg2
  have h𝔔1 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx =>
    qSmall_mono_c (min_le_left _ _) (h𝔔 q hx)
  have h𝔔2 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₂ 9 q := fun q _ hx =>
    qSmall_mono_c (min_le_right _ _) (h𝔔 q hx)
  have hr₁ : 0 < r₁ := (norm_nonneg _).trans_lt hA₀
  have hA0 : ‖(g : ℂ) • (0 : Form1 N (nn (hS S) S.mT S.k n))‖ < r₁ := by simpa using hr₁
  have ha7 := a7_pos (h := hS S) hrM
  unfold VgQ
  refine Vg_family_analyticAt (g : ℂ) Finset.univ (fun k => stepCellsW S n mw hmw hC k)
    (fun w k Y' A => cubeTQ (stepSigma0 S n mw hmw hC hmn k)
      (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n
        (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
      (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
      (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g
        (Quad.move U (v + φ w)) A) Y' A)
    (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
    Yy (fun w y A => gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) g y A) Y w₀ A₀
    (fun k hk => ?_) (fun y hy => ?_)
  · -- the cube terms
    have hkY : stepCellsW S n mw hmw hC k ⊆ Y := (Finset.mem_filter.1 hk).2
    have hσ₀ : ((stepSigma0 S n mw hmw hC hmn k : Finset (Tor (ellT (walkSeq S n mw hmw hC).L
        (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
        paramCubes (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
    have key : ∀ A₁ : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A₁‖ < r₁ →
        AnalyticAt ℂ (fun q : W × Form1 N (nn (hS S) S.mT S.k n) =>
          cubeTQ (stepSigma0 S n mw hmw hC hmn k)
            (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n
              (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
              (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
            (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
            (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g
              (Quad.move U (v + φ q.1)) A) (Y \ stepCellsW S n mw hmw hC k) q.2) (w₀, A₁) := by
      intro A₁ hA₁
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
              Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
            (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
              (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) := by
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
        exact HCT S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) hG h𝔔1 hloc
          (hPF (stepYc S n mw hmw hC k)) hκ (finT σ') hσ'P U v φ hφ hφs cset bset hcO g
          (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n)) hr₁a hr₁s (restrLift σ') hρ
          (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList σ' w₀ A₁ (hadm.mono hsub) hA₁
      · simp only [if_neg hc]
        exact analyticAt_const
    exact ⟨key A₀ hA₀, key 0 hA0⟩
  · -- the gauge-fixing terms
    obtain ⟨hyΓ', hyY⟩ := Finset.mem_filter.1 hy
    have hyΓ : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hyΓ').2
    refine ⟨(HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW)
      (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔2 U v φ cset bset hcO y hyΓ (RW := RW) _
      (hYy y hyΓ hyY) w₀ hadm g A₀ hAg1 hAg2).1,
      (HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW)
      (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔2 U v φ cset bset hcO y hyΓ (RW := RW) _
      (hYy y hyΓ hyY) w₀ hadm g 0 (by simpa using ha7) (by simpa using hc'.le)).1⟩

end WalkFamilies
end CoreLean
