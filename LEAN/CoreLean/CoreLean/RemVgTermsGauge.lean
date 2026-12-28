module

public import CoreLean.RemRowsData
public import CoreLean.RemUnionCube
public import CoreLean.RemCubeTermGauge
public import CoreLean.RemGaugeYGauge

@[expose] public section

/-! # The invariance of the terms of `𝐕_g(Y)`

`lem:remainder-local`(ii), invariance of the terms of `𝐕_g(Y; Φ, A)` under a gauge transformation `u` with values in a
connected `G` (F601) which keeps the quadruple admissible on the sites `Y_s` of the cubes of `Y`, at `A₀` with values in
`𝔤^c` and `‖gA₀‖ < r₁`, `w = u ∘ ups_n`:
* a cube term (the term of the lift of `Y ∖ Y_c(□)`, or `0`): the data on the rows of `Z(σ')` are covariant
  (`rows_quad_gauge`) and small with the factor `16` (`rows_quad_data`), so the terms of the lift agree
  (`cube_term_gauge`);
* a gauge-fixing term with the union `Y`: the cube of the ball of the block (`cube_of_ball`) has the box of the block in
  `□̃¹` (`box_sub_enl_succ`), and `gaugeY_quad_gauge` applies.
* `VgQ_terms_gauge`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- **The terms of `𝐕_g(Y)` are invariant** under a gauge transformation with values in a connected `G` which keeps the
quadruple admissible on `Y_s`, at the forms with values in `𝔤^c` and `‖gA₀‖ < r₁`. -/
theorem VgQ_terms_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₃ Cbg Cg1 Cg2 c'' : ℝ, 0 < c ∧ 0 ≤ Cb₃ ∧ 0 ≤ Cbg ∧ 0 ≤ Cg1 ∧ 0 ≤ Cg2 ∧ 0 < c'' ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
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
      2 ≤ S.L → 2 * S.L ≤ S.R * S.L ^ S.mM → (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM → 0 < θ →
      (walkSeq S n mw hmw hC).toContSeq.r1 (1 / 4) θ ≤ ((((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ)) → 0 ≤ C₁₉ → 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM →
      66 * S.L ^ mw ≤ S.L ^ S.mM → 1 ≤ (oldSeq S n).mM →
      ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) →
      1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM →
      Real.exp (-(θ / 4 * ((((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ)))) * ((S.L : ℝ) ^ 8) ≤ 1 →
      C₁₉ * Real.exp (112 * κp) *
        (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) ≤ 1 / 1024 →
      ∀ {κ₁ : ℝ}, 1 ≤ κ₁ → κ₁ < κp →
      ∀ (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k)
        (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
      ∀ (g : ℝ), g ≠ 0 → ∀ (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      (∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) → Yy y = Y →
        ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
        z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))
        (Quad.move U v) →
      ∀ (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))
        ((Quad.move U v).gauge u) →
      ∀ {r₁ : ℝ}, 0 < r₁ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ ≤ a7 (hS S) rM →
      16 * (Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2)))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cbg) * r₁ ≤ a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cg2) * r₁ ≤ a7 (hS S) rM →
      ((1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁) ^ 2)) ≤ c'' →
      (∀ k ∈ Finset.univ.filter (fun k => stepCellsW S n mw hmw hC k ⊆ Y),
        ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, A₀ μ z ∈ G.lieC) → ‖(g : ℂ) • A₀‖ < r₁ →
          cubeTQ (stepSigma0 S n mw hmw hC hmn k)
            (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := (walkSeq S n mw hmw hC)) S.mM n
              (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
              (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
            (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
            (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g ((Quad.move U v).gauge u) A)
            (Y \ stepCellsW S n mw hmw hC k) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A₀) =
          cubeTQ (stepSigma0 S n mw hmw hC hmn k)
            (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := (walkSeq S n mw hmw hC)) S.mM n
              (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
              (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
            (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
            (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A)
            (Y \ stepCellsW S n mw hmw hC k) A₀) ∧
      (∀ y ∈ (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
          levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => Yy y = Y),
        ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, A₀ μ z ∈ G.lieC) → ‖(g : ℂ) • A₀‖ < r₁ →
          gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n) g y (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A₀) =
            gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) g y A₀) := by
  obtain ⟨c₃, Cb₃, hc₃, hCb₃, HRD⟩ := rows_quad_data G hGc hN h h28 rM hrM
  obtain ⟨cg, Cbg, hcg, hCbg, HRG⟩ := rows_quad_gauge G hGc hconn hN h h28 rM hrM
  obtain ⟨cq, Cg1, Cg2, c'', hcq, hCg1, hCg2, hc'', HGG⟩ := gaugeY_quad_gauge G hGc hN h h28 rM hrM
  refine ⟨min c₃ (min cg cq), Cb₃, Cbg, Cg1, Cg2, c'', lt_min hc₃ (lt_min hcg hcq), hCb₃, hCbg, hCg1, hCg2, hc'', ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW hG ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6 h66 hmM1 hRMo hRM1o hωL hγs κ₁ hκ₁ hκ₁p
    hmn U v hv hs cset bset hcO hbO g hg Yy Y hYy hadm u hu hadmu r₁ hr₁ hr₃a hr16 hrga hrg1 hrg2 hrgc
  have h𝔔3 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₃ 9 q := fun q _ hx =>
    qSmall_mono_c (min_le_left _ _) (h𝔔 q hx)
  have h𝔔g : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G cg 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_left _ _)) (h𝔔 q hx)
  have h𝔔q : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G cq 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_right _ _)) (h𝔔 q hx)
  have hGC : ∀ x, u x ∈ G.complexified := fun x => AverageHolo.carrier_le_complexified G hGc hconn (hu x)
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hP0 := norm_nonneg ((G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG))
  -- the bound of the data is monotone in `‖gA‖`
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
  have hsmul : ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), (g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A₀ = AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) ((g : ℂ) • A₀) :=
    fun A₀ => (CoreLean.RetainedUnit.AdF_smul_form _ _ _).symm
  refine ⟨fun k hk A₀ hA₀ hgA => ?_, fun y hy A₀ hA₀ hgA => ?_⟩
  · -- the cube terms
    have hkY : stepCellsW S n mw hmw hC k ⊆ Y := (Finset.mem_filter.1 hk).2
    have hσ₀ : ((stepSigma0 S n mw hmw hC hmn k : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
        Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆ paramCubes (S := (walkSeq S n mw hmw hC)) S.mM n (stepYc S n mw hmw hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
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
          ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
          (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c) := by
        intro x hx
        simp only [YSigma, Set.mem_preimage, Set.mem_union] at hx ⊢
        rcases hx with hx | hx
        · obtain ⟨c, hc', hxc⟩ := Set.mem_iUnion₂.1 hx
          exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (hkY hc'), hxc⟩
        · obtain ⟨c, hc', hxc⟩ := Set.mem_iUnion₂.1 hx
          rw [Finset.mem_coe, hfin] at hc'
          exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (Finset.mem_sdiff.1 hc').1, hxc⟩
      have hadmσ := hadm.mono hsub
      have hadmuσ := hadmu.mono hsub
      have hx0 : 0 ≤ ‖(g : ℂ) • A₀‖ := norm_nonneg _
      have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cbg := by positivity
      -- the data are covariant and small
      have h𝔟cov := HRG S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW)
        (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔g hG U v u hu hadmσ hadmuσ cset bset hcO g A₀ hA₀
        ((mul_le_mul_of_nonneg_left hgA.le h1K).trans hrga)
      have h1K3 : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb₃ := by positivity
      have hb := (HRD S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW)
        (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔3 U v hadmσ cset bset hcO hG g).1 A₀
        ((mul_le_mul_of_nonneg_left hgA.le h1K3).trans hr₃a)
      have hb' := hb.trans (mul_le_mul_of_nonneg_left (hmono Cb₃ _ hCb₃ hx0 hgA.le) hP0)
      have hE0 := (Real.exp_pos (112 * κp)).le
      have h𝔟 : 16 * (Real.exp (112 * κp) * retainedTripleSetLayerNorm
          (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (finT σ')) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (finT σ'))
            (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A₀))) ≤ c₁₂ :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' hE0) (by norm_num)).trans hr16
      exact cube_term_gauge S n mw hmw hC hD hn hlev (three_L_le S hML) hR8 hG hPF hκ hM6 hmn k σ' hσ'P cset bset hcO
        rM g U v hv hs u hu hGC hadmσ hadmuσ A₀ (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A₀) h𝔟cov h𝔟 _ σ'
    · simp only [if_neg hcnd]
  · -- the gauge-fixing terms
    obtain ⟨hyΓ', hyY⟩ := Finset.mem_filter.1 hy
    have hyΓ : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hyΓ').2
    have hb0 : ((0 : Fin 4), up (hS S) S.mT S.k n y) ∈ bO S n := by
      left
      show levelPoint S n (up (hS S) S.mT S.k n y) ∈ S.Ω (n + 1)
      rw [levelPoint_up S hn y]
      exact hyΓ.1.1
    have hYs' : ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn _ hb0))) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
        z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c) := by
      intro z hz
      refine hYy y hyΓ hyY z ?_
      have e : (walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn _ hb0)) = levelPoint S (n + 1) y := by
        rw [← levelPoint_up S hn y]
        exact LayerBump.ef_initialFine (oldSeq S n) (lbOf hn _ hb0)
      rwa [e] at hz
    obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbOf hn _ hb0)
      (fromBO_lbOf hn hb0) _ hYs'
    have hself : up (hS S) S.mT S.k n y ∈ DeltaP (up (hS S) S.mT S.k n y) (hS S) := by
      show Blocks.dinf (up (hS S) S.mT S.k n y) (up (hS S) S.mT S.k n y) ≤ 3 * hS S + 1
      rw [RetainedUnit.dinf_self_zero]
      omega
    have hbox := box_sub_enl_succ (walkSeq S n mw hmw hC) hn.le hqn (three_L_le S hML) _ hself (cm_lbOf_mem hn hb0) hx0
    have hx0' : 0 ≤ ‖(g : ℂ) • A₀‖ := norm_nonneg _
    have h1 : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cg1 := by positivity
    have h2 : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cg2 := by positivity
    have H := HGG S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW)
      (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔q hG U v u hu cset bset hcO q hq hqn
      (hadm q 0 hq (Nat.zero_le _) h9) (hadmu q 0 hq (Nat.zero_le _) h9) (up (hS S) S.mT S.k n y) hbox g A₀ hA₀
      ((mul_le_mul_of_nonneg_left hgA.le h1).trans_lt hrg1) ((mul_le_mul_of_nonneg_left hgA.le h2).trans hrg2)
      ((hmono Cg1 _ hCg1 hx0' hgA.le).trans hrgc)
    simp only [gaugeYW, if_pos hyΓ]
    exact H

end WalkFamilies
end CoreLean
