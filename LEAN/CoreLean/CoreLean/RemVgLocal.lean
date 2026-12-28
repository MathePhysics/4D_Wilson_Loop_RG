module

public import CoreLean.RemVgY
public import CoreLean.RemCubeTermLocal
public import CoreLean.RemTermLocal
public import CoreLean.RemUnionCube
public import CoreLean.RemProjY

@[expose] public section

/-! # `𝐕_g(Y)` depends on the quadruple and on `A` on `Y` only

`lem:remainder-local`(ii): at two quadruples admissible on the sites `Y_s` of the cubes of `Y` which agree there, and at
`A₁`, `A₂` which agree at the bonds whose points lie in the cubes of `Y` and are small, `𝐕_g(Y)` takes the same value.
With `P` the restriction to these bonds (`projBonds`) and `D` the forms `A` with `‖gA‖ < r₁`, which `P` preserves:
* a cube term with the union `Y` is the term of the lift `σ'` of `Y ∖ Y_c(□)`, with `Y(σ') ⊂ Y`; at `A, A' ∈ D` with
  `PA = PA'` the two terms agree (`cube_term_local`, the rows small by `rows_quad_data`), the second is holomorphic
  at `0` (`cube_term_rows` at the constant family), so the values and the `T₂` agree (`T2_congr_proj`);
* a gauge-fixing term with the union `Y` reads the quadruple on the `□̃⁹` of the cube of `cube_of_ball` and `A` on the
  blocks there (`gaugeYW_local`), and is holomorphic at `0` (`gaugeY_Y`);
(`VgQ_local`).
* `VgQ_local`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- **`𝐕_g(Y)` depends on the quadruple and on `A` on `Y` only**, at quadruples admissible on the sites of the cubes
of `Y` which agree there and at small `A₁`, `A₂` which agree at the bonds whose points lie in the cubes of `Y`. -/
theorem VgQ_local {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₃ : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₃ ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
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
        (U₁ U₂ : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v₁ v₂ : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v₁ → LieCQuad G v₂ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      (∀ μ ν x, v₂.2.1 μ ν x = -v₂.2.1 ν μ x) →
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
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c))
        (Quad.move U₁ v₁) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c))
        (Quad.move U₂ v₂) →
      (Quad.move U₁ v₁).EqOn (Quad.move U₂ v₂)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) ∩ walkZone hD RW) →
      ∀ (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)) {r₁ : ℝ},
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁) ^ 2))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2))) ≤ c₁₂ →
      ‖(g : ℂ) • A₁‖ < r₁ → ‖(g : ℂ) • A₂‖ < r₁ →
      (∀ μ z, levelPoint S n z ∈ (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) →
        levelPoint S n (z + unit _ μ) ∈ (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
          (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) →
        A₁ μ z = A₂ μ z) →
      VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U₁ v₁) Y A₁ =
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U₂ v₂) Y A₂ := by
  obtain ⟨c₁, Cb₁, hc₁, hCb₁, HCT⟩ := cube_term_rows G hGc hN h h28 rM hrM
  obtain ⟨c₂, Cb₂, c', hc₂, hCb₂, hc', HGY⟩ := gaugeY_Y G hGc hN h h28 rM hrM
  obtain ⟨c₃, Cb₃, hc₃, hCb₃, HRD⟩ := rows_quad_data G hGc hN h h28 rM hrM
  refine ⟨min c₁ (min c₂ c₃), Cb₁, Cb₃, lt_min hc₁ (lt_min hc₂ hc₃), hCb₁, hCb₃, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 hM6 RW hG ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hmn U₁ U₂ v₁ v₂ hv₁ hv₂ hs₁ hs₂ cset bset hcO g Yy Y hYy hadm₁
    hadm₂ hEq A₁ A₂ r₁ hr₁a hr₁s hr₃a hr₃s hA₁ hA₂ hA
  have h𝔔1 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx =>
    qSmall_mono_c (min_le_left _ _) (h𝔔 q hx)
  have h𝔔2 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₂ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_left _ _)) (h𝔔 q hx)
  have h𝔔3 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₃ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_right _ _)) (h𝔔 q hx)
  have hr₁ : 0 < r₁ := (norm_nonneg _).trans_lt hA₁
  have ha7 := a7_pos (h := hS S) hrM
  have h3L := three_L_le S hML
  set C := ⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
    cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c with hCd
  set Ys := (walkSeq S n mw hmw hC).ef ⁻¹' C with hYsd
  set P := projBonds (N := N) S n C with hPd
  have hPA : P A₁ = P A₂ := (projBonds_eq_iff S n C A₁ A₂).2 hA
  -- the forms `A` with `‖gA‖ < r₁`: a neighbourhood of `0` preserved by `P`
  set D := {A : Form1 N (nn (hS S) S.mT S.k n) | ‖(g : ℂ) • A‖ < r₁} with hDd
  have hDn : D ∈ 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)) := by
    refine IsOpen.mem_nhds (isOpen_lt (continuous_const_smul (g : ℂ)).norm continuous_const) ?_
    show ‖(g : ℂ) • (0 : Form1 N (nn (hS S) S.mT S.k n))‖ < r₁
    simpa using hr₁
  have hPD : ∀ A ∈ D, P A ∈ D := fun A hA' => by
    show ‖(g : ℂ) • P A‖ < r₁
    rw [← map_smul]
    exact (norm_projBonds_le S n C _).trans_lt hA'
  -- the data on the rows are small on `D`
  set Pr := (G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG) with hPrd
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb₃ := by positivity
  have hmono : ∀ x : ℝ, 0 ≤ x → x ≤ r₁ →
      ‖Pr‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * x +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * x) ^ 2)) ≤
      ‖Pr‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2)) := by
    intro x hx hxr
    have a1 : (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * x ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ :=
      mul_le_mul_of_nonneg_left hxr h1K
    have a2 : ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * x) ^ 2 ≤ ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1K hx) a1 2
    have a3 := mul_le_mul_of_nonneg_left a2 hCul
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 2 * Lr (hS S) ^ 3 by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add a1 a4) (norm_nonneg _)
  unfold VgQ Vg
  refine congrArg (fun z => -((g : ℂ) ^ 2)⁻¹ * z) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_)
    (Finset.sum_congr rfl fun y hy => ?_))
  · -- the cube terms
    have hkY : stepCellsW S n mw hmw hC k ⊆ Y := (Finset.mem_filter.1 hk).2
    have hσ₀ : ((stepSigma0 S n mw hmw hC hmn k : Finset (Tor (ellT (walkSeq S n mw hmw hC).L
        (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
        paramCubes (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
    set l := (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList with hld
    set Pk := (fun τ : Finset (stepSigma0 S n mw hmw hC hmn k) => ∀ c ∈ τ, c.val ∈ reachCells
      (S := walkSeq S n mw hmw hC) S.mM n
      (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
      (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) with hPkd
    set t₁ := cubeTQ (stepSigma0 S n mw hmw hC hmn k) Pk l
      (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g
        (Quad.move U₁ v₁) A) (Y \ stepCellsW S n mw hmw hC k) with ht₁
    set t₂ := cubeTQ (stepSigma0 S n mw hmw hC hmn k) Pk l
      (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g
        (Quad.move U₂ v₂) A) (Y \ stepCellsW S n mw hmw hC k) with ht₂
    -- the two terms agree at `A, A' ∈ D` with `PA = PA'`, and the second is holomorphic at `0`
    have hpt : ∀ A ∈ D, ∀ A' ∈ D, P A = P A' → t₁ A = t₂ A' ∧ AnalyticAt ℂ t₂ 0 := by
      intro A hA' A' hA'' hPAA
      rw [ht₁, ht₂]
      unfold cubeTQ liftT
      by_cases hc : Y \ stepCellsW S n mw hmw hC k ⊆ stepSigma0 S n mw hmw hC hmn k ∧
          Pk (liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k))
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
              Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆ Ys :=
          fun x hx => htor hx
        have hsmall : ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
            (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
              Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
              Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
              Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
            Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Ys (Quad.move U v) →
            ∀ A₀ ∈ D, Real.exp (112 * κp) * retainedTripleSetLayerNorm
              (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (finT σ')) (fun _ => 1)
              (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (finT σ'))
                (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A₀)) ≤ c₁₂ := by
          intro U v hadm A₀ hA₀
          have hx0 : 0 ≤ ‖(g : ℂ) • A₀‖ := norm_nonneg _
          have hK : (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * ‖(g : ℂ) • A₀‖ ≤ a7 (hS S) rM :=
            (mul_le_mul_of_nonneg_left (le_of_lt hA₀) h1K).trans hr₃a.le
          have hb := (HRD S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW)
            (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔3 U v (hadm.mono hsub) cset bset hcO hG g).1
            A₀ hK
          exact (mul_le_mul_of_nonneg_left (hb.trans (hmono _ hx0 (le_of_lt hA₀))) (Real.exp_pos _).le).trans hr₃s
        refine ⟨cube_term_local S n mw hmw hC hD hn hlev h3L hR8 hG hPF hκ hM6 hmn k σ' hσ'P cset bset hcO rM g
          U₁ U₂ v₁ v₂ hv₁ hv₂ hs₁ hs₂ (hadm₁.mono hsub) (hadm₂.mono hsub) (hEq.mono (Set.inter_subset_inter_left _ hsub)) A A'
          (fun μ z hz hz' => (projBonds_eq_iff S n C A A').1 hPAA μ z (htor hz) (htor hz'))
          (hsmall U₁ v₁ hadm₁ A hA') (hsmall U₂ v₂ hadm₂ A' hA'') l σ', ?_⟩
        -- holomorphy at `0`: `cube_term_rows` at the constant family
        have hφ0 : ∀ w : ℂ, LieCQuad G (v₂ + (0 : ℂ →L[ℂ] _) w) := fun w => by simpa using hv₂
        have hφs0 : ∀ (w : ℂ) μ ν x, (v₂ + (0 : ℂ →L[ℂ] _) w).2.1 μ ν x = -(v₂ + (0 : ℂ →L[ℂ] _) w).2.1 ν μ x :=
          fun w => by simpa using hs₂
        have hρ : ∀ s : stepSigma0 S n mw hmw hC hmn k → ℂ, (∀ i, ‖s i‖ < Real.exp κp) →
            ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun s hs c => hs _
        have H := HCT S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) hG h𝔔1 hloc
          (hPF (stepYc S n mw hmw hC k)) hκ (finT σ') hσ'P U₂ v₂ (0 : ℂ →L[ℂ] _) hφ0 hφs0 cset bset hcO g
          (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n)) hr₁a hr₁s (restrLift σ') hρ l σ' (0 : ℂ)
          (0 : Form1 N (nn (hS S) S.mT S.k n)) (by simpa using hadm₂.mono hsub) (by simpa using hr₁)
        have hin : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => ((0 : ℂ), A)) 0 :=
          analyticAt_const.prod analyticAt_id
        refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun A => ?_)
        simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
        rfl
      · simp only [if_neg hc, true_and]
        exact analyticAt_const
    show t₁ A₁ - T2 t₁ A₁ = t₂ A₂ - T2 t₂ A₂
    have hval := (hpt A₁ hA₁ A₂ hA₂ hPA).1
    have hcd : ContDiffAt ℂ 2 t₂ 0 := (hpt 0 (by simpa [hDd] using hr₁) 0 (by simpa [hDd] using hr₁) rfl).2.contDiffAt
    rw [hval, T2_congr_proj P (projBonds_idem S n C) hcd hDn hPD (fun A hA A' hA' hP => (hpt A hA A' hA' hP).1) hPA]
  · -- the gauge-fixing terms
    obtain ⟨hyΓ', hyY⟩ := Finset.mem_filter.1 hy
    have hyΓ : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hyΓ').2
    have hb0 : ((0 : Fin 4), up (hS S) S.mT S.k n y) ∈ bO S n := by
      left
      show levelPoint S n (up (hS S) S.mT S.k n y) ∈ S.Ω (n + 1)
      rw [levelPoint_up S hn y]
      exact hyΓ.1.1
    have hYs' : ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z)
          ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn _ hb0))) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys := by
      intro z hz
      refine hYy y hyΓ hyY z ?_
      have e : (walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn _ hb0)) =
          levelPoint S (n + 1) y := by
        rw [← levelPoint_up S hn y]
        exact LayerBump.ef_initialFine (oldSeq S n) (lbOf hn _ hb0)
      rwa [e] at hz
    obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbOf hn _ hb0)
      (fromBO_lbOf hn hb0) Ys hYs'
    have hself : up (hS S) S.mT S.k n y ∈ DeltaP (up (hS S) S.mT S.k n y) (hS S) := by
      show Blocks.dinf (up (hS S) S.mT S.k n y) (up (hS S) S.mT S.k n y) ≤ 3 * hS S + 1
      rw [RetainedUnit.dinf_self_zero]
      omega
    have hbox := box_sub_enl_succ (walkSeq S n mw hmw hC) hn.le hqn h3L _ hself (cm_lbOf_mem hn hb0) hx0
    -- the two terms agree at `A, A'` with `PA = PA'`
    have hpt : ∀ A ∈ (Set.univ : Set (Form1 N (nn (hS S) S.mT S.k n))), ∀ A' ∈ (Set.univ : Set _), P A = P A' →
        gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U₁ v₁).U n) g y A =
          gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U₂ v₂).U n) g y A' := by
      intro A _ A' _ hPAA
      refine gaugeYW_local mw hmw hC hn hlev hD h3L hR8 cset bset hcO rM g hq hqn y hbox
        (fun κ x h1 h2 => (hEq.2.1 κ x ⟨h9 h1, enl_subset_walkZone hq (Nat.zero_le RW) h1⟩
          ⟨h9 h2, enl_subset_walkZone hq (Nat.zero_le RW) h2⟩).1) (fun μ z hz hz' => ?_)
      obtain ⟨x, hx, hxe⟩ := levelPoint_mem_of_block (walkSeq S n mw hmw hC) hn.le z (hz.trans h9)
      obtain ⟨x', hx', hxe'⟩ := levelPoint_mem_of_block (walkSeq S n mw hmw hC) hn.le (z + unit _ μ) (hz'.trans h9)
      exact (projBonds_eq_iff S n C A A').1 hPAA μ z (hxe ▸ hx) (hxe' ▸ hx')
    -- holomorphy at `0`: `gaugeY_Y` at the constant family
    have H := (HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW)
      (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔2 U₂ v₂ (0 : ℂ →L[ℂ] _) cset bset hcO y hyΓ
      (RW := RW) _ (hYy y hyΓ hyY) (0 : ℂ) (by simpa using hadm₂) g 0 (by simpa using ha7) (by simpa using hc'.le)).1
    have hin : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => ((0 : ℂ), A)) 0 :=
      analyticAt_const.prod analyticAt_id
    have hG2 : AnalyticAt ℂ (gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U₂ v₂).U n) g y) 0 := by
      refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun A => ?_)
      simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
    rw [hpt A₁ trivial A₂ trivial hPA, T2_congr_proj P (projBonds_idem S n C) hG2.contDiffAt Filter.univ_mem
      (fun _ _ => trivial) hpt hPA]

end WalkFamilies
end CoreLean
