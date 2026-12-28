module

public import CoreLean.NearDataY
public import CoreLean.RemLocalIStep
public import CoreLean.LAChartReblock
public import CoreLean.RemCubeTerms
public import CoreLean.RemSmallRows
public import CoreLean.ParamOneCritical

@[expose] public section

/-! # `lem:remainder-local`(i)

`𝐏^{(n)}(g; A) = Σ_Y(𝐕_g(Y; A) + 𝐕_J(Y; A))` at the background, for the `𝔤^c`-valued `A` near `0`, with the polymer
functions of the proof of `lem:remainder-local`:
* the cubes `□` of the step, their centres `Y_c(□)` (the `4⁴` cubes of `π_n` of `stepCells`) and the cubes `σ₀(□)` of
  `π_n` outside `Y_c(□)` (`stepYc`, `stepSigma0`);
* the centred functions `f_□(s; A) = Φ_□(ℋ_n(s; 𝔟(A))|_{Y_c(□)}) − Φ_□(ℋ_n(s; 0)|_{Y_c(□)})` with the data
  `𝔟(A) = PΛB'(gA)` on the bonds of the layers (`F`, given by `hF`), formed with the families of
  `prop:parameter-field` on the walk sequence (the old sequence with the block size `M_w`), whose reblocked sequence
  is the sequence of the critical solution of the step (`oldSeq (reblockOf S m_w) n = walkSeq S n m_w`);
* the gauge-fixing terms `G_y` (`gaugeY`) and the Jacobian terms `J_c`, `J_b` (`jacR`), with unions `Y_y`, `Y_r` of
  cubes of `π_n` (any).
The proof: `cube_terms` gives the expansions of `eq:parameter-localisation` and the holomorphy of the terms; at
`s = (1, …, 1)` the function with parameters is the critical field (`paramField_one_eq_critical`); the data are small
on a ball (`rows_small_ball`, `pf_small_eta`); and `remainder_local_i_step` assembles the identity.
* `critData_cast`, `rowsAllL`, `stepYc`, `stepSigma0`, `remainder_local_i`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The critical data at a configuration equal to `U`**, with the same critical solution and constants. -/
theorem critData_cast (hG : G.LieInput) {T : SeqDom} {ΩD : Set (Tor (ellT T.L T.mT))} {U₁ U₂ : Config N (SequenceAverages.N0 T)} (h : U₁ = U₂)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData (S := T) hG U₂ α₀ a₄ B_H C₆ ΩD) :
    ∃ d' : RetainedCriticalSolutionData (S := T) hG U₁ α₀ a₄ B_H C₆ ΩD,
      retainedCriticalSolution d' = retainedCriticalSolution d ∧ d'.c₄ = d.c₄ ∧ d'.κ = d.κ ∧ d'.κ' = d.κ' ∧
        d'.B = d.B := by
  subst h
  exact ⟨d, rfl, rfl, rfl, rfl, rfl⟩

/-- The rows on the torus as a function on all the bonds of the layers, as a continuous linear map. -/
def rowsAllL (T : SeqDom) : (retainedLayerBonds T Set.univ → Mat) →L[ℂ] (LBond T → Mat) :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => Mat)
    (⟨c, Set.mem_univ _, Set.mem_univ _⟩ : retainedLayerBonds T Set.univ)

omit [NeZero N] in
lemma rowsAllL_apply (T : SeqDom) (r : retainedLayerBonds T Set.univ → Mat) :
    rowsAllL T r = rowsAll r := rfl

section Final

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- The cells of the centre `Y_c(□)` of a cube of the step, as points of the torus of the walk sequence. -/
def stepCellsW (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) : Finset (Tor (ellT (TT).L (TT).mT)) :=
  StepCubes.stepCells (oldSeq S n) n k

/-- **The centre `Y_c(□)`** of a cube of the step: the union of its `4⁴` cubes of `π_n`. -/
def stepYc (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) : Set (Tor (ellT (TT).L (TT).mT)) :=
  ⋃ c ∈ stepCellsW S n mw hmw' hC k, cell (piSide (S := TT) S.mM n) c

open Classical in
/-- **The cubes `σ₀(□)` of the parameters**: the cubes of `π_n` not in `Y_c(□)`. -/
def stepSigma0 (hmn : S.mM + n ≤ (TT).mT + (TT).k) (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) :
    Finset (Tor (ellT (TT).L (TT).mT)) :=
  (lat_piSide_finite (S := TT) hmn).toFinset.filter
    (fun c => ¬ cell (piSide (S := TT) S.mM n) c ⊆ stepYc S n mw hmw' hC k)


omit [NeZero N] in
/-- `π_n` has the side `Ma_n` of the cubes of the step. -/
lemma piSide_walk : piSide (S := TT) S.mM n = StepCubes.stepSide (oldSeq S n) n := by
  simp only [WalkFamilies.piSide, RetainedSmallField.gridSide, StepCubes.stepSide, Nat.cast_pow]
  rfl

omit [NeZero N] in
/-- The cells of `Y_c(□)` are cubes of `π_n`. -/
lemma stepCells_lat (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) :
    (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (show c ∈ StepCubes.stepCells (oldSeq S n) n k from hc)
  intro ν
  refine ⟨((k ν : ℕ) : ℤ) + ((j ν : ℕ) : ℤ) - 1, ?_⟩
  rw [piSide_walk S n mw hmw' hC]
  push_cast
  rfl

open Classical in
/-- **`lem:remainder-local`(i) near `A = 0`** (see the module documentation). -/
theorem remainder_local_i {md : ℕ} (hmd : md ≤ S.mM)
    {ΩD : Set (Tor (ellT (oldSeq (reblockOf S md hmd) n).L (oldSeq (reblockOf S md hmd) n).mT))} (hG : G.LieInput) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S md hmd) n) hG U α₀ a₄ B_H C₆ ΩD)
    [NeZero (SequenceAverages.N0 (oldSeq S n))]
    (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (hnk : n ≤ (oldSeq S n).k)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d))
    (hcritA : AnalyticAt ℂ (retainedCriticalSolution d) 0)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
    (g : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal : ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
      EfF hG S n md hmd σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n ΩD σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n md hmd σ U d (σ.Cmap ((g : ℂ) • A)))
    -- the walk sequence and the families of `prop:parameter-field`
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hLoc : ∀ Yc, PFLocalisation hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hc₁₂ : 0 < c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (hnn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    -- the background quadruple and the expansions of `prop:parameter-field`(i) there
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hUe : (Quad.move U' v).U = U) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ (Quad.move U' v))
    (hexpH : IsWalkExpansion KH (Quad.move U' v)
      (LinearMap.toContinuousLinearMap (hpiD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v))))
    (hHid : hpiD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v) =
      dirichletHpi (S := TT) hG ΩD (Quad.move U' v).U (Quad.move U' v).J)
    (Inv : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat))
    (hexp0 : IsWalkExpansion K0 (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (SFBounds.GsD (TT) hG (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
        ((TT).ef ⁻¹' ΩD) (PairConcrete.aC_ne (TT)))).comp
        ((LinearMap.toContinuousLinearMap (QseqStar (TT) (fun _ => True)
          (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U)).comp
          Inv)))
    (hH0id : ∀ ν, dirichletH0 (S := TT) hG ΩD (Quad.move U' v).U ν = SFBounds.GsD (TT) hG (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
      ((TT).ef ⁻¹' ΩD) (PairConcrete.aC_ne (TT)) (QseqStar (TT) (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U
        (Inv (projD hG (TT) ν))))
    (hexpT : IsWalkExpansion KT (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (gtD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v))).comp
        (LinearMap.toContinuousLinearMap (fSource (Quad.move U' v).U))))
    (hTid : gtD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v) =
      retainedSecondProjectedGreen (S := TT) hG ΩD (Quad.move U' v).U (Quad.move U' v).J)
    (hJ : (Quad.move U' v).J = current (PairConcrete.aC (TT)) hG (Quad.move U' v).U)
    (hsrc : retainedTripleSource (Quad.move U' v).U v.2 = current (PairConcrete.aC (TT)) hG (Quad.move U' v).U)
    (hcrit : retainedSecondProjectedGreen (S := TT) hG ΩD (Quad.move U' v).U
      (current (PairConcrete.aC (TT)) hG (Quad.move U' v).U) (current (PairConcrete.aC (TT)) hG (Quad.move U' v).U) = 0)
    (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) (hγ0 : 0 ≤ γ)
    -- the centred cube functions
    (F : ∀ k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n), Form1 N (nn (hS S) S.mT S.k n) →
      (stepSigma0 S n mw hmw' hC hmn k → ℂ) → ℂ)
    (hF : ∀ k A p, F k A p =
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
              (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
                (constraintRowL S n (Bprime σ ((g : ℂ) • A))))))).val) -
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
              (0 : LBond (TT) → Mat))).val))
    -- the unions of the gauge-fixing terms and of the Jacobian terms
    (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (TT).L (TT).mT)))
    (hYy : ∀ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      levelPoint S (n + 1) y ∈ S.Γ (n + 1)), Yy y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) → Finset (Tor (ellT (TT).L (TT).mT)))
    (hYr : ∀ q ∈ σ.cset.disjSum σ.bset, Yr q ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) :
    ∃ r > 0, ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      fluctRemainder hG S n md hmd σ U d g A =
        ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
          (Vg (g : ℂ) Finset.univ (fun k => stepCellsW S n mw hmw' hC k)
            (fun k => cubeT (stepSigma0 S n mw hmw' hC hmn k)
              (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
                (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
                (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
              (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (F k))
            (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
            Yy (gaugeY S n σ g) Y A + VJ (σ.cset.disjSum σ.bset) Yr (jacR hG σ g) Y A) := by
  classical
  haveI : Fact ((TT).IsWide ΩD) := ⟨isWide_oldSeq (S := S) n Fact.out⟩
  have hRMT : 2 * (TT).L ≤ (TT).R * (TT).L ^ (TT).mM :=
    le_trans (by have := hR; omega) (Nat.le_mul_of_pos_right (TT).R (pow_pos (TT).Lpos (TT).mM))
  -- the cubes of `π_n`, the centres and the parameter cubes
  have hside := piSide_walk S n mw hmw' hC
  have hYcU : ∀ k, stepCellsW S n mw hmw' hC k ⊆ (lat_piSide_finite (S := TT) hmn).toFinset := fun k c hc =>
    (Set.Finite.mem_toFinset _).2 (stepCells_lat S n mw hmw' hC k (Finset.mem_coe.2 hc))
  have hσ₀U : ∀ k, stepSigma0 S n mw hmw' hC hmn k ⊆ (lat_piSide_finite (S := TT) hmn).toFinset :=
    fun k => Finset.filter_subset _ _
  have hσ₀eq : ∀ k, ((stepSigma0 S n mw hmw' hC hmn k : Finset (Tor (ellT (TT).L (TT).mT))) :
      Set (Tor (ellT (TT).L (TT).mT))) = paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k) := fun k => by
    ext c
    simp only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq]
  have hdis : ∀ k, Disjoint (stepSigma0 S n mw hmw' hC hmn k) (stepCellsW S n mw hmw' hC k) := fun k =>
    Finset.disjoint_left.2 fun c hc hc' =>
      (Finset.mem_filter.1 hc).2 (Set.subset_iUnion₂_of_subset c hc' subset_rfl)
  -- the critical data at the quadruple of the walks
  obtain ⟨d', hd', hc4, hκd, hκd', hBd⟩ := critData_cast hG (T := TT) hUe (chartReblock hG S n d mw hmw')
  replace hd' := hd'.trans (criticalSolution_chartReblock hG S n d mw hmw')
  have hRd : 0 < retainedLinearisingRadius (TT).L d'.c₄ d'.κ d'.κ' d'.B := by
    have := d'.argument_small
    linarith only [this, ha₄]
  -- the data are small on a ball
  obtain ⟨η, hη, hηc⟩ := pf_small_eta (C := C₁₉) (E16 := Real.exp (16 * κ₁)) (E112 := Real.exp (112 * κ₁))
    (Γ := 5 * ((TT).L : ℝ) ^ 4 * ((TT).L : ℝ) ^ (2 * β) * γ) hc₁₂ ha₃ ha₄ ha₅ hRd
  obtain ⟨ρ, hρ, hsmall⟩ := rows_small_ball hG S n σ hh hmT hj hrM g hη
  set rA : Form1 N (nn (hS S) S.mT S.k n) → (retainedLayerBonds (oldSeq S n) Set.univ → Mat) :=
    fun A => rowsProj hG (constraintRowL S n (Bprime σ ((g : ℂ) • A))) with hrA
  set b : Form1 N (nn (hS S) S.mT S.k n) → (LBond (TT) → Mat) := fun A => rowsAll (S := TT) (rA A) with hb
  have hnb : ∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖A‖ < ρ → ∀ Z : Set (Tor (ellT (TT).L (TT).mT)),
      0 ≤ retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (b A)) ∧
        retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (b A)) < η := fun A hA Z =>
    ⟨layerNorm_nonneg' Z _, (tripleLayerNorm_rowsOf_le (S := TT) Z (rA A)).trans_lt ((hsmall A hA).2.2 Set.univ)⟩
  have hblie : ∀ A c, b A c ∈ G.lieC := fun A c => rowsProj_mem hG _ _
  have hbA : ∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖A‖ < ρ → AnalyticAt ℂ b A := fun A hA => by
    have h1 := Bprime_analyticAt_of σ hh hmT hj hrM g A (hsmall A hA).1
    set Lm := (rowsAllL (TT)).comp ((rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG).comp
      (constraintRowL S n))
    have h2 : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => Lm (Bprime σ ((g : ℂ) • A))) A :=
      AnalyticAt.comp_of_eq (g := fun B => Lm B) (f := fun A => Bprime σ ((g : ℂ) • A)) (Lm.analyticAt _) h1 rfl
    exact h2
  -- the cubes: the expansions and the holomorphy of the terms
  have hCT : ∀ k, (∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖A‖ < ρ → F k A (fun _ => 1) =
        ∑ τ ∈ (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).powerset.filter
          (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
            (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT))) (finT τ : Set (Tor (ellT (TT).L (TT).mT)))),
          term (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList τ (F k A) 0) ∧
      ∀ τ : Finset (stepSigma0 S n mw hmw' hC hmn k),
        AnalyticAt ℂ (fun A => term (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList τ (F k A) 0) 0 :=
    fun k => cube_terms hG (hPF (stepYc S n mw hmw' hC k)) (hLoc (stepYc S n mw hmw' hC k)) hc₁₂.le hκ1 hκ₁
      (stepCells_lat S n mw hmw' hC k) rfl (stepSigma0 S n mw hmw' hC hmn k) (hσ₀eq k).le U' v hv hskew
      (hadm.mono (Set.subset_univ _))
      ((⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c :
        Set (Tor (ellT (TT).L (TT).mT))))
      (by
        show _ ⊆ ⋃ c ∈ stepCellsW S n mw hmw' hC k, cell (piSide (S := TT) S.mM n) c
        rw [hside]
        exact subset_rfl)
      (DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n)))
      (fun X => analyticAt_phiBox _ _ _ X) b hρ
      (fun A hA => ⟨hbA A hA, hblie A, fun τ _ => (hηc _ (hnb A hA _).1 (hnb A hA _).2).1⟩) (F k) (hF k)
  -- at the parameters `1` the cube functions are the values at the critical field
  have hF1 : ∀ k, ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < min r₀ ρ →
      F k A (fun _ => 1) = DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG
              (constraintRowL S n (Bprime σ ((g : ℂ) • A)))))) -
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d 0)) := by
    intro k A _ hAr
    have hAρ : ‖A‖ < ρ := hAr.trans_le (min_le_right _ _)
    have hZ : (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT
        a₃ a₅ (extendParam (stepSigma0 S n mw hmw' hC hmn k) fun _ => 1) (Quad.move U' v)
        (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k)) (b A))).val =
        retainedCriticalSolution d' (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG
          (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) := by
      obtain ⟨-, h5, h4, hr⟩ := hηc _ (hnb A hAρ _).1 (hnb A hAρ _).2
      exact paramField_one_eq_critical hG (hPF (stepYc S n mw hmw' hC k)) (by linarith only [hκ1, hκ₁]) hmn hRMT hnn
        (stepSigma0 S n mw hmw' hC hmn k) (hσ₀eq k) U' v hv hskew (hadm.mono (Set.subset_univ _)) hexpH hHid Inv
        hexp0 hH0id hexpT hTid hJ hsrc hcrit d' _ (fun c => hblie A c.val) h5 h4 (by rw [hc4, hκd, hκd', hBd] at hr ⊢; exact hr)
        hγ0
    have hZ0 : (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT
        KT a₃ a₅ (extendParam (stepSigma0 S n mw hmw' hC hmn k) fun _ => 1) (Quad.move U' v)
        (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
          (0 : LBond (TT) → Mat))).val = retainedCriticalSolution d' 0 := by
      have hz0 : retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k)
          (stepSigma0 S n mw hmw' hC hmn k)) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
            (0 : LBond (TT) → Mat)) ≤ 0 :=
        (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
          show _ * ‖(0 : LBond (TT) → Mat) c.val‖ ≤ 0
          rw [Pi.zero_apply, norm_zero, mul_zero]
      have hz := le_antisymm hz0 (layerNorm_nonneg' _ _)
      obtain ⟨-, h5, h4, hr⟩ := hηc _ le_rfl hη
      rw [← hz] at h5 h4 hr
      exact paramField_one_eq_critical hG (hPF (stepYc S n mw hmw' hC k)) (by linarith only [hκ1, hκ₁]) hmn hRMT hnn
        (stepSigma0 S n mw hmw' hC hmn k) (hσ₀eq k) U' v hv hskew (hadm.mono (Set.subset_univ _)) hexpH hHid Inv
        hexp0 hH0id hexpT hTid hJ hsrc hcrit d' _ (fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)) h5 h4
        (by rw [hc4, hκd, hκd', hBd] at hr ⊢; exact hr) hγ0
    rw [hF k A (fun _ => 1), hZ, hZ0, hd']
    rfl
  obtain ⟨r, hr, hres⟩ := remainder_local_i_step hG S n md hmd σ U d hM6 hnk hh hmT hj hrM hW hcritA hgood g
    (lt_min hr₀ hρ) (fun A hA hAr => hreal A hA (hAr.trans_le (min_le_left _ _)))
    (lat_piSide_finite (S := TT) hmn).toFinset (fun k => stepCellsW S n mw hmw' hC k) hYcU
    (fun k => stepSigma0 S n mw hmw' hC hmn k) hσ₀U hdis
    (fun k τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
      (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT))) (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
    (fun k => (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList) F
    (fun k A _ hAr => by
      have h := (hCT k).1 A (hAr.trans_le (min_le_right _ _))
      rw [Finset.powerset_univ] at h
      convert h using 2)
    (fun k τ => (hCT k).2 τ)
    (retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d 0) hF1 Yy hYy Yr hYr
  exact ⟨r, hr, hres⟩

end Final

end RetainedUnit
end CoreLean
