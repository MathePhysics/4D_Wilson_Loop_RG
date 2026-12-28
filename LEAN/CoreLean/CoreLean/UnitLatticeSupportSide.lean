module

public import CoreLean.RetainedUnitSupportKernels
public import CoreLean.RetainedUnitLatticeStageC
public import CoreLean.RetainedCriticalSupportedUniform
public import CoreLean.RetainedPlaquetteFieldsReblock
public import CoreLean.RemQH

@[expose] public section

/-! # `thm:unit-lattice`(i) on a support: the operators at the background

The background is a gauge field which is `1` off the bonds of a set `Z`, the bounds of its plaquettes and of its current
hold on `Z`, and `Z` contains the neighbourhood of the Dirichlet domain `Ω_D` of `lem:plaquette-fields`. The supported
reference (`retained_critical_supported_reference_with_residual`) gives the operators at the background with the current
cut off to the neighbourhood of `Ω_D`; by the locality of the operators they are the operators at the true current. The
structure `UnitSide` collects what the proof of `thm:unit-lattice`(i) uses of them, and `unit_side_on_support` proves it
for every block size, by the change of the block size. -/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  RetainedVariational RetainedGauge WalkBridge BlockFormDirichlet SFBounds SmallFieldBlocks WalkFamilies
  LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "J[" S "," U "]" => current (aC S) hG U

open Classical in
/-- **What the proof of `thm:unit-lattice`(i) uses of the operators at the background `U`** with the current `J(U)` and the
Dirichlet conditions of `Ω_D`: the invertibility, the clauses of the current, `QH₁ = 1` on the retained bonds, the symmetry
and positivity of `G₁` with the test of Schur, the vertex bound of `Δ^{(2)}`, the columns of `H₁`, and the reality. -/
structure UnitSide (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (δ B γ : ℝ) :
    Prop where
  inv : RetainedPropagatorInvertible hG ΩD U
  fine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD U J[S,U]))
  layer : IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG U (dirichletG1 hG ΩD U J[S,U]) (ΩD := ΩD)))
  clauses : RetainedLandauCurrentClauses hG ΩD U J[S,U]
  average : ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ retainedLayerBonds S ΩD → μ c = 0) →
    ∀ c ∈ retainedLayerBonds S ΩD, Qseq S (fun _ => True) logM U (dirichletH1 hG ΩD U J[S,U] μ) c = μ c
  symm : ∀ A C, pairForm1 (aC S) (dirichletG1 hG ΩD U J[S,U] A) C = pairForm1 (aC S) A (dirichletG1 hG ΩD U J[S,U] C)
  pos : ∀ A ∈ retainedRealForms hG ΩD, 0 ≤ (pairForm1 (aC S) (dirichletG1 hG ΩD U J[S,U] A) A).re
  cell : ∀ c : ℝ, (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ * dB S y z)) ≤ c) → ∀ u : Forms[S],
    ‖∑ x, ∑ i, ntr (u i x * dirichletG1 hG ΩD U J[S,U] u i x)‖ ≤
      (N : ℝ) ^ 2 * (B * c) * ∑ x, vectorBlockSpacing S x ^ 2 * ∑ i, hs2 (u i x)
  vertex : ∀ (y : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∈ blockC S y → ∀ (A : Forms[S]) (M : ℝ), 0 ≤ M →
    (∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L → z ∈ blockC S p → ‖A j z‖ ≤ M) →
    ‖dirichletDelta2 hG ΩD U J[S,U] A i x‖ ≤ B * γ * (a0 S * aB S y)⁻¹ ^ 2 * M
  secondSymm : ∀ A C, pairForm1 (aC S) (dirichletDelta2 hG ΩD U J[S,U] A) C =
    pairForm1 (aC S) A (dirichletDelta2 hG ΩD U J[S,U] C)
  column : ∀ (p : retainedLayerBonds S ΩD) (Z : Mat) (y : Bp S) (x : Site (SequenceAverages.N0 S)), x ∈ blockC S y →
    ∀ i, ‖dirichletH1 hG ΩD U J[S,U] (Pi.single p.val Z) i x‖ ≤
      B * Real.exp (-(δ / 2 * dB S y (layerInitialCenter p.val))) * ‖Z‖
  top : ∀ A ∈ retainedRealForms hG ΩD,
    piF1 hG (S.ef ⁻¹' ΩD) (dirichletG1Operator hG ΩD U J[S,U] A) ∈ retainedRealForms hG ΩD
  real : ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) → dirichletH1 hG ΩD U J[S,U] ν ∈ retainedRealForms hG ΩD
  averageReal : ∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie
  good : ∀ b : LBond S, SFCov.QGood1 (hS S) S.mT S.k U b.scale b.1.2.2 (crd S b.scale b.1.2.1)

/-- **The operators do not depend on the block size**: the side of a sequence from that of its reblock. -/
theorem UnitSide.of_reblock (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {δ B γ : ℝ}
    (h : UnitSide hG (retainedBaseReblock S m hm hC) ΩD U δ B γ) : UnitSide hG S ΩD U δ B γ := by
  classical
  have eOp := reblock_dirichletG1Operator hG S m hm hC ΩD U J[S,U]
  have eG1 := reblock_dirichletG1 hG S m hm hC ΩD U J[S,U]
  have eH1 := reblock_dirichletH1 hG S m hm hC ΩD U J[S,U]
  have eD2 := reblock_dirichletDelta2 hG S m hm hC ΩD U J[S,U]
  have edB : (dB (retainedBaseReblock S m hm hC) : Bp S → Bp S → ℝ) = dB S :=
    funext fun y => funext fun z => reblock_dB S m hm hC y z
  refine
    { inv := reblock_propagatorInvertible hG S m hm hC ΩD U h.inv
      fine := ?_, layer := ?_
      clauses := reblock_currentClauses hG S m hm hC ΩD U _ h.clauses
      average := ?_, symm := ?_, pos := ?_, cell := ?_, vertex := ?_, secondSymm := ?_, column := ?_, top := ?_
      real := ?_, averageReal := h.averageReal, good := h.good }
  · rw [← eOp]; exact h.fine
  · rw [← eG1]; exact h.layer
  · rw [← eH1]; exact h.average
  · rw [← eG1]; exact h.symm
  · rw [← eG1]; exact h.pos
  · rw [← eG1, ← edB]; exact h.cell
  · rw [← eD2, ← edB]; exact h.vertex
  · rw [← eD2]; exact h.secondSymm
  · rw [← eH1, ← edB]; exact h.column
  · rw [← eOp]; exact h.top
  · rw [← eH1]; exact h.real

omit [NeZero N] in
/-- **The current at the bonds of the Dirichlet domain**: it is bounded by the constant of the bounds of the background on
the neighbourhood `Z` of the domain, with the loss `L³` at the edge of a layer. -/
theorem support_current_norm (S : SeqDom) {m R₁ : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))}
    {Z : Set (Site (SequenceAverages.N0 S))} (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hU : RetainedBaseFieldBounds (S := S) hG Z U α)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i) :
    vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ (S.L : ℝ) ^ 3 * α := by
  have h0 : S.ef x ∈ S.Ω 0 := by rw [S.Ω_zero]; exact Set.mem_univ _
  have hball : {z | dist (S.ef z) (S.ef x) ≤ 2 * a0 S} ⊆ Z := fun z hz =>
    retained_plaquette_neighbourhood_ball S m R₁ ΩD Z hZ (Nat.zero_le _) h0 hx.1 (hz.trans (by
      have ha := a0_pos S
      have e : sp S.L S.k 0 = a0 S := by simp only [sp, pow_zero, one_mul]
      rw [e]; linarith only [ha]))
  have hSub := retained_plaquette_neighbourhood_contains_support S m R₁ ΩD Z hZ
  have hSix : SupportCont.Six (LatticePaths.PlaqIn Z) i x := fun ν _ => by
    have h (y : Site (SequenceAverages.N0 S)) (hy : y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S)))) :
        LatticePaths.PlaqIn Z ν i y := by
      obtain ⟨h1, h2, h3, h4⟩ := current_stencil_in_ball x i ν hy
      exact ⟨hball h1, hball h2, hball h3, hball h4⟩
    exact ⟨h x (Finset.mem_insert_self _ _), h (x - unit _ ν) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  obtain ⟨j, hjd⟩ : ∃ j, j = S.toDomSeq.sc x := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = sp S.L S.k (j - 1) := ⟨_, rfl⟩
  have hj : j ≤ S.k := hjd ▸ S.toDomSeq.sc_le x
  have hj' : j - 1 ≤ S.k := (Nat.sub_le _ _).trans hj
  have hxj : S.ef x ∈ S.Ω j := hjd ▸ S.ef_mem_sc x
  have hLoc := current_stencil_in_previous_domain hRM hj hxj i i (y := x) (Finset.mem_insert_self _ _)
  have hJ := (hU (j - 1) hj').2 i x ⟨hSub hx.1, hLoc.1⟩ ⟨hSub hx.2, hLoc.2.2.1⟩ hSix
  rw [← hsd] at hJ
  have hs : 0 < s := hsd ▸ Lattices.sp_pos S.Lpos _
  have ha : vectorBlockSpacing S x ≤ (S.L : ℝ) * s := by
    have h := S.sp_mono (show j ≤ (j - 1) + 1 by omega)
    rw [SeqDom.sp_succ] at h
    simpa only [vectorBlockSpacing, hjd, hsd, sp, mul_comm] using h
  calc
    _ ≤ ((S.L : ℝ) * s) ^ 3 * (α / s ^ 3) :=
      mul_le_mul (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le ha 3) hJ (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- The supremum norm with a positive weight is nonnegative. -/
lemma valueNorm_nonneg {S : SeqDom} {w : Bp S → ℝ} (hw : ∀ y, 0 < w y) (σ : ℝ) (f : Forms[S]) :
    0 ≤ landauValueNorm w σ f :=
  (mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _)) (norm_nonneg _)).trans
    (RetainedSmallField.le_landauValueNorm w σ f 0 0)

omit [NeZero N] in
/-- The field `0` satisfies the bounds of the perturbations with the constant `0`. -/
lemma regCov_zero (S : SeqDom) (E : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) :
    RegCovFieldOn S E U (0 : Forms[S]) 0 :=
  ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩

/-- **What `thm:unit-lattice`(i) uses, from the operators at the cut off current**: the operators at the current `p`, which
agrees with `J(U)` near the Dirichlet domain, are those at `J(U)`. -/
theorem unit_side_of_operators (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom) {L : ℕ}
    (P : RetainedPropagatorCorollaryParameters L) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (p : Forms[S]) {α₀ a θ CQ κRef γb CT₀ CP CT Bg Bd β γ : ℝ} (hU : LatticeKappa.IsGField G U)
    (hp : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J[S,U] i x = p i x)
    (hDChart : RetainedDivergenceOperatorChartAt hG P ΩD U 0 α₀ 0 a θ CQ κRef γb CT₀ CP CT)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p P.rate Bg θ Bd κRef γb CT₀ 0 β γ CQ)
    (hθ : 0 < θ) (hθRate : θ ≤ P.rate / 16) (hBd : 0 ≤ Bd) (hγ : 0 ≤ γ)
    (hε : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ θ / 4)
    (hWreal : ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S U y x ∈ G.carrier)
    (hGood : ∀ b : LBond S, SFCov.QGood1 (hS S) S.mT S.k U b.scale b.1.2.2 (crd S b.scale b.1.2.1))
    (hQR : ∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (hC₂ : ∀ A A' : Forms[S], (∀ i x, A i x ∈ G.lie) → (∀ i x, A' i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM U A A' c ∈ G.lie) :
    UnitSide hG S ΩD U (θ / 2) (|2 * Bg| * (S.L : ℝ) ^ 3 + Bd * (S.L : ℝ) ^ 2 + Bd) γ := by
  classical
  have hMove := retained_critical_supported_moved_zero ΩD U
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := hDChart.sizeNat
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM4
  have hRM₂r : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM5 : 5 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := hDChart.size
    have h1 := mul_le_mul_of_nonneg_right hL3 (zero_le_three.trans hL3)
    linarith only [h, h1, hL3]
  have hn := hn_of_mM S hDChart.exponent
  have hWF := hDChart.wideFine
  have hProp := (hDChart.propagator (1 / 2) (by norm_num) (by norm_num)).positive
  try simp only [hMove] at hProp
  have hGreen := retained_critical_supported_green_data hG ΩD U p hDChart.wide hDChart.exponent hRM₂ hp hOps
  have hAlg := retained_critical_supported_operator_algebra hG hGc hconn ΩD U hDChart.wide hRM₂ hn hU hProp hWreal hGood
    hQR h₂ hC₂ hGreen
  have hQc : ∀ A : Forms[S], piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ => True) logM U A c.val ∈ G.lieC := fun A hA c => by
    have h := hDChart.vectorAverage A hA c
    change Qseq S (fun _ => True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) 0)) A c.val ∈ G.lieC at h
    rwa [hMove] at h
  have hVc : ∀ i x, U i x ∈ G.complexified := fun i x => AverageHolo.carrier_le_complexified G hGc hconn (hU i x)
  obtain ⟨hTop, hReal⟩ := reality_chain hG S ΩD U J[S,U] hU hVc (fun y hy x _ => G.unitary _ (hWreal y hy x)) hGreen.units
    hGreen.piFine hGreen.oneFine hGreen.piLayer hGreen.oneLayer hQR (retainedFluctuation_current_hermitian hG U hU.gauge) h₂ hC₂
  obtain ⟨hsym, hpos⟩ := G1_sym_pos hG S ΩD U hAlg.currentClauses hU
  -- the bounds of the operators at the cut off current
  have hPair := hOps.1.1
  unfold RetainedPairOperatorsAt at hPair
  dsimp only at hPair
  simp only [CoreLean.WalkLocal.retained_divergence_value_only_current, hMove] at hPair
  have hEq := retained_pair_operator_locality hG ΩD U U J[S,U] p hWF hDChart.exponent hRM₂r (fun _ _ _ => rfl) hp
  obtain ⟨-, -, -, -, -, -, hΔ₂, -, hF₁, hH₁, -, -, -⟩ := hEq
  have hGB := hPair.1.2.2.2.2.2.2.2.2.1
  have hMB := hPair.2.2.1.2.1
  have hQB := hPair.2.2.2
  rw [← hF₁] at hGB
  rw [← hH₁] at hMB
  rw [← hΔ₂] at hQB
  obtain ⟨C, hC⟩ : ∃ C, C = |2 * Bg| := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ abs_nonneg _
  have hL0 : (0 : ℝ) ≤ S.L := zero_le_three.trans hL3
  have hB1 : 0 ≤ C * (S.L : ℝ) ^ 3 := mul_nonneg hC0 (pow_nonneg hL0 3)
  have hB2 : 0 ≤ Bd * (S.L : ℝ) ^ 2 := mul_nonneg hBd (pow_nonneg hL0 2)
  rw [← hC]
  have hGB' : ∀ w : Bp S → ℝ, landauWeightOfRate (P.rate / 8) w → ∀ f : Forms[S],
      landauFieldNorm U w (dirichletG1 hG ΩD U J[S,U] f) ≤ C * landauValueNorm w (-3) f := fun w hw f =>
    (hGB w hw f).1.trans (mul_le_mul_of_nonneg_right (hC ▸ le_abs_self _) (valueNorm_nonneg hw.1 _ f))
  refine
    { inv := hGreen.units, fine := hGreen.oneFine, layer := hGreen.oneLayer, clauses := hAlg.currentClauses
      average := fun μ hμ hμ0 c _ => QH1_self hG U J[S,U] hWF hRM₂ hGreen.oneLayer hQc μ hμ hμ0 c
      symm := hsym, pos := hpos, cell := fun c hsum u => ?_, vertex := fun y i x hx A M hM hA => ?_
      secondSymm := hAlg.secondSymm, column := fun q Z y x hx i => ?_
      top := hTop, real := hReal, averageReal := hQR, good := hGood }
  · have hsum' : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(P.rate / 8 / 2 * dB S y z)) ≤ c := fun y =>
      (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
        (by linarith only [hθ, hθRate]) (dB_nonneg S y z)))).trans (hsum y)
    have hc0 : 0 ≤ c := (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans
      (hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
    refine (green_cell_le_weighted S U _ (by linarith only [hθ, hθRate]) hC0 hGB' (by linarith only [hε, hθ, hθRate]) hsym
      hsum' u).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [hB2, hBd]) hc0) (sq_nonneg _)) (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun i _ => hs2_nonneg _))
  · refine (vertex_of_quadratic S ΩD _ hRM5 hQB y i x hx A M hM hA).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hB1, hB2]) hγ) (sq_nonneg _)) hM
  · refine (column_of_minimiser S ΩD U _ hθ.le hBd hRM₂r hε hMB q Z y x hx i).trans ?_
    rw [show θ / 2 / 2 = θ / 4 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hB1, hBd]) (Real.exp_pos _).le)
      (norm_nonneg _)

/-- **The operators at a background on a support** (`thm:unit-lattice`(i), the inputs): the numbers depend on `L` and `G`
only; the background is a gauge field which is `1` off the bonds of `Z`, a neighbourhood of the Dirichlet domain, and its
bounds hold on `Z`. -/
theorem unit_side_on_support (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (R : SeqDom) (mMin : ℕ) :
    ∃ (m₁ R₁ : ℕ) (ρ c δ B : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 0 < c ∧ 0 < δ ∧ 0 ≤ B ∧
    ∀ S : SeqDom, S.L = R.L → ∀ _ : m₁ ≤ S.mM, ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT →
      10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ ΩD = ⋃ x ∈ C, cell (sM S 0) x) →
    ∀ Z : Set (Site (SequenceAverages.N0 S)), RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ c → LatticeKappa.IsGField G U →
      (∀ i x, ¬(x ∈ Z ∧ x + unit _ i ∈ Z) → U i x = 1) → RetainedBaseFieldBounds (S := S) hG Z U α →
      UnitSide hG S ΩD U δ B ((S.L : ℝ) ^ 3 * α) := by
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨P,m₁,R₁,ρBase,cBase,cBox,BBox,θ,CQ,κRef,γb,CT₀,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,c_ap,C_ap,
    hmMin,hm₁,hR₁,-,-,hcBase,-,hBBox,hRate,hθ,hθRate,-,-,-,-,hBd,-,-,-,-,-,-,-,-,-,-,-,-,hRef⟩ :=
    retained_critical_supported_reference_with_residual R hG hGc hconn mMin hβ hβ₁
  obtain ⟨aGood,haGood,hGood⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc R.L R.three_le_L
  obtain ⟨aReal,haReal,hReal⟩ := retained_landau_moved_real_geometry G hGc hG R.L R.three_le_L
  have hLp : 0 < (R.L : ℝ) := by exact_mod_cast R.Lpos
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = (R.L : ℝ) ^ m₁ * ((1 + (R₁ : ℝ) / 5) * BBox * (R.L : ℝ) ^ 3) := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := by rw [hW₀]; positivity
  obtain ⟨Bg, hBg⟩ : ∃ Bg, Bg = |2 * retainedGlobalBoundConstant R P.rate (P.coefficient N)| := ⟨_, rfl⟩
  have hBg0 : 0 ≤ Bg := hBg ▸ abs_nonneg _
  have hBd0 : 0 ≤ Bd := zero_le_one.trans hBd
  refine ⟨m₁, R₁, max ρBase (4 * Real.log R.L / θ), min cBase (min aGood aReal / (1 + W₀)), θ / 2,
    Bg * (R.L : ℝ) ^ 3 + Bd * (R.L : ℝ) ^ 2 + Bd, hmMin, hm₁,
    lt_min hcBase (div_pos (lt_min haGood haReal) (by positivity)), half_pos hθ, by positivity, ?_⟩
  intro S hSL hm hSep hTor hLarge ΩD hWide hGrid Z hZ U α hα hαc hU hUZ hB
  have hC := retained_base_cells hm
  refine UnitSide.of_reblock hG S m₁ hm hC ?_
  have hext : retainedBaseGaugeExtension (S := S) Z U = U := by
    funext i x
    unfold retainedBaseGaugeExtension
    split_ifs with h
    · rfl
    · exact (hUZ i x h).symm
  have hPacket := hRef S hSL hm ((le_max_left _ _).trans hSep) hTor hLarge ΩD hWide hGrid Z hZ U α hα
    (hαc.trans (min_le_left _ _)) (fun i x _ => hU i x) hB
  simp only [hext] at hPacket
  obtain ⟨-, hReg, -, hp, -, -, -, -, aChart, CP, CT, r₃, C₂, C₃, C_Q, C_Q', -, -, -, -, hDChart, hOps, -⟩ := hPacket
  have hTRM : (((retainedBaseReblock S m₁ hm hC).R * (retainedBaseReblock S m₁ hm hC).L ^
      (retainedBaseReblock S m₁ hm hC).mM : ℕ) : ℝ) = ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast retained_plaquette_reblock_product S hm hC
  have hLe : (S.L : ℝ) = R.L := by rw [hSL]
  have hBge : retainedGlobalBoundConstant (retainedBaseReblock S m₁ hm hC) P.rate (P.coefficient N) =
      retainedGlobalBoundConstant R P.rate (P.coefficient N) := by
    simp only [retainedGlobalBoundConstant, show (retainedBaseReblock S m₁ hm hC).L = R.L from hSL,
      CoreLean.SFBounds.c1_congr (S := retainedBaseReblock S m₁ hm hC) (S' := R) hSL]
  have hMove := retained_critical_supported_moved_zero (S := retainedBaseReblock S m₁ hm hC) ΩD U
  -- the regularity of the background in the wide class
  have hα₀ : 0 ≤ (1 + (R₁ : ℝ) / 5) * BBox * (S.L : ℝ) ^ 3 * α := by positivity
  have hReg₁ : (retainedBaseReblock S m₁ hm hC).toDomSeq.RegWide G (retainedBaseReblock S m₁ hm hC).mM U
      ((1 + (R₁ : ℝ) / 5) * BBox * (S.L : ℝ) ^ 3 * α) (dirichletRegularSites (retainedBaseReblock S m₁ hm hC) ΩD) := by
    intro j hj x z hx hz
    obtain ⟨v, A, hv, hA, hD, _⟩ := hReg j hj x z hx hz
    exact ⟨v, A, hv, hA, hD, fun h => by cases h⟩
  have hn := hn_of_mM (retainedBaseReblock S m₁ hm hC) hDChart.exponent
  have hZeroReg : RegCovFieldOn (retainedBaseReblock S m₁ hm hC)
      (nearD (retainedBaseReblock S m₁ hm hC) ((retainedBaseReblock S m₁ hm hC).ef ⁻¹' ΩD)) U (0 : Forms[S]) 0 := by
    exact regCov_zero (retainedBaseReblock S m₁ hm hC) _ U
  have hWideCut : ((retainedBaseReblock S m₁ hm hC).L : ℝ) ^ (retainedBaseReblock S m₁ hm hC).mM *
      ((1 + (R₁ : ℝ) / 5) * BBox * (S.L : ℝ) ^ 3 * α) ≤ min aGood aReal := by
    have h := (le_div_iff₀ (show 0 < 1 + W₀ by positivity)).1 (hαc.trans (min_le_right _ _))
    have e : ((retainedBaseReblock S m₁ hm hC).L : ℝ) ^ (retainedBaseReblock S m₁ hm hC).mM *
        ((1 + (R₁ : ℝ) / 5) * BBox * (S.L : ℝ) ^ 3 * α) = W₀ * α := by
      show (S.L : ℝ) ^ m₁ * _ = _
      rw [hW₀, hLe]; ring
    rw [e]; linarith only [h, hα]
  have hGoodAt := (hGood (retainedBaseReblock S m₁ hm hC) hSL hDChart.radius hn hDChart.wideFine U _ hα₀ hU hReg₁
    0 0 le_rfl hZeroReg (by simpa only [add_zero] using hWideCut.trans (min_le_left _ _))).1
  have hRealV := hReal (retainedBaseReblock S m₁ hm hC) hSL hDChart.radius hn hDChart.wideFine U _ hα₀ hU hReg₁
    0 0 le_rfl hZeroReg (by simpa only [add_zero] using hWideCut.trans (min_le_right _ _)) (hMove.symm ▸ hU)
  simp only [hMove] at hGoodAt hRealV
  obtain ⟨hWreal, hQR, hC₂At⟩ := hRealV
  -- the operators
  have hlog : Real.log (retainedBaseReblock S m₁ hm hC).L / (((retainedBaseReblock S m₁ hm hC).R *
      (retainedBaseReblock S m₁ hm hC).L ^ (retainedBaseReblock S m₁ hm hC).mM : ℕ) : ℝ) ≤ θ / 4 := by
    have h := (le_max_right _ _).trans hSep
    have hRMpos : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have h1 := hDChart.size
      rw [hTRM] at h1
      have h2 : (0 : ℝ) < ((retainedBaseReblock S m₁ hm hC).L : ℝ) := by
        exact_mod_cast (retainedBaseReblock S m₁ hm hC).Lpos
      exact lt_of_lt_of_le (by positivity) h1
    rw [hTRM, show ((retainedBaseReblock S m₁ hm hC).L : ℝ) = R.L from hLe, div_le_iff₀ hRMpos]
    rw [div_le_iff₀ hθ] at h
    linarith only [h]
  have hγ : 0 ≤ (S.L : ℝ) ^ 3 * α := by positivity
  have h := unit_side_of_operators hG hGc hconn (retainedBaseReblock S m₁ hm hC) P ΩD U _ hU hp hDChart hOps hθ hθRate hBd0 hγ
    hlog hWreal hGoodAt hQR (fun b => (hC₂At b (hGoodAt b)).1) fun A A' hA hA' b => (hC₂At b (hGoodAt b)).2 A A' hA hA'
  rw [hBge, ← hBg, show ((retainedBaseReblock S m₁ hm hC).L : ℝ) = R.L from hLe] at h
  rw [hLe]
  exact h

omit [NeZero N] in
/-- **The background is regular near `Ω_{n+1}`** when its support contains the neighbourhood of a Dirichlet domain which
contains `Ω_{n+1}`. -/
theorem regularNear_of_neighbourhood {S : SeqDom} {n m₁ R₁ : ℕ} (hn : n < S.k) (hm₁ : 1 ≤ m₁) {ΩD : Set (Tor (ellT S.L S.mT))}
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    {W : Set (Site (SequenceAverages.N0 S))} (hNb : RetainedBaseNeighbourhood (oldSeq S n) m₁ R₁ ΩD W)
    {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ} (hUG : LatticeKappa.IsGField G U)
    (hUB : RetainedBaseFieldBounds (S := S) hG W U α₀) : RegularNear hG S n W U α₀ :=
  ⟨hUG, hUB, fun z Y hY hd => by
    have hYn : Y ∈ (oldSeq S n).Ω n := by
      show Y ∈ if n ≤ n then S.Ω n else ∅
      rw [ite_eq_left le_rfl]; exact S.Ω_anti (Nat.le_succ n) hY
    have hYD : Y ∈ ΩD := hΩD Y ⟨Y, hY, by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩
    refine retained_plaquette_neighbourhood_at_scale (oldSeq S n) m₁ R₁ ΩD W hNb hn.le hYn
      ⟨Y, hYD, (dist_self Y).le.trans (mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le)⟩ (hd.le.trans ?_)
    have h1 : sp S.L S.k (n + 1) = (S.L : ℝ) * sp S.L S.k n := by unfold sp; rw [pow_succ]; ring
    have h2 : (S.L : ℝ) ≤ (S.L : ℝ) ^ m₁ := le_self_pow₀ (by exact_mod_cast S.Lpos) (by omega)
    have h3 := Lattices.sp_pos (k := S.k) S.Lpos n
    have h4 : (5 : ℝ) * S.L ≤ (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ) ^ m₁ :=
      mul_le_mul (by have : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _; linarith only [this]) h2 (Nat.cast_nonneg _) (by positivity)
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 h3.le⟩

end RetainedUnit
end CoreLean
