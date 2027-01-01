module

public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.BaseOperators
public import CoreLean.WilsonLoop.Core.BaseOperatorsPairData
public import CoreLean.WilsonLoop.Core.BlockGradAtGaugeField
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeContinuation
public import CoreLean.WilsonLoop.Core.PairData
public import CoreLean.WilsonLoop.Core.ReblockInvariance
public import CoreLean.WilsonLoop.Core.WalkMoveForm

/-!
# The operators at a small complex move

Let `U` be a gauge field which is regular near a Dirichlet domain `Ω`, and let `A` be a form with
values in `𝔤^c` on the bonds of `Ω` with a small norm of the background field.  Then the operators
exist at the pair of `e^{ia₀A}U` and its current on the bonds of `Ω`.  In Core,
`lem:complex-minimisers` this is used at the configuration `W_*`, with `A = 𝓗_0`.

## Main definitions

* `CoreLean.RetainedVariational.HasMoveOperators`: the operators at a move, with the lift holomorphic in
  the pair.

## Main statements

* `CoreLean.RetainedVariational.norm_current_moveC_le_of_six`, `domainCurrent_moveC_le`: the bound of the
  current.
* `CoreLean.RetainedVariational.exists_hasMoveOperators`: the operators exist.

## References

* Core `lem:complex-minimisers`, `lem:base-setting`, `eq:current-expansion`, `eq:current-remainder`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete WalkLocal
  LatticePaths RetainedSmallField BlockHolonomies BlockFormDirichlet BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The sites within the distance two of a site lie in blocks of at least the preceding scale. -/
private theorem sc_sub_one_le (hRM : S.L ≤ S.R * S.L ^ S.mM) (hL : 2 ≤ S.L) {x z : Fine}
    (h : Blocks.dinf z x ≤ 2) : S.toDomSeq.sc x - 1 ≤ S.toDomSeq.sc z := by
  rcases Nat.eq_zero_or_pos (S.toDomSeq.sc x) with h₀ | h₀
  · rw [h₀]; exact Nat.zero_le _
  · have h₁ : Blocks.dinf z x ≤ S.toDomSeq.L ^ S.toDomSeq.sc x :=
      h.trans (hL.trans (Nat.le_self_pow h₀.ne' S.L))
    have h₂ := S.toDomSeq.sc_le_succ_of_dinf_le_pow (_root_.CoreLean.WilsonLoop.L_le_toDomSeq_RM hRM) (x := z) (y := x) h₁
    omega

/-- **The current of a small complex move** (Core, `eq:current-expansion`, `eq:current-remainder`),
in the unit of the block, at a bond of a set `Z` whose six plaquettes have their corners in `Z`. -/
theorem norm_current_moveC_le_of_six (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hL : 2 ≤ S.L) {Z : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U) {α s : ℝ} (hα : 0 ≤ α)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hs : 0 ≤ s) (hss : s ≤ 1 / (48 * Real.sqrt N))
    (hB : RetainedBaseFieldBounds (S := S) hG Z U α) {A : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hAs : backgroundFieldNorm U A ≤ s) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Z) (hx' : x + unit _ μ ∈ Z)
    (hsix : SupportCont.Six (PlaqIn Z) μ x) :
    vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG (AverageHolo.moveC U (aC S • A)) μ x‖ ≤
      (S.L : ℝ) ^ 3 * (α + (1 + 2560 * N) * s) := by
  obtain ⟨j, hj⟩ : ∃ j, j = S.toDomSeq.sc x - 1 := ⟨_, rfl⟩
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha₀ := a0_pos S
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = SequenceAverages.a0 S * (S.L : ℝ) ^ j := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have haa : SequenceAverages.a0 S ≤ a := by
    rw [ha]; exact le_mul_of_one_le_right ha₀.le (one_le_pow₀ hL₁)
  have hsp : sp S.L S.k j = a := by
    rw [ha]
    exact mul_comm _ _
  have hjk : j ≤ S.k := by rw [hj]; exact (Nat.sub_le _ _).trans (S.toDomSeq.sc_le x)
  -- the unit of a site near `x` is at least `a`
  have hnear {z : Fine} (hz : Blocks.dinf z x ≤ 2) : a ≤ vectorBlockSpacing S z := by
    rw [ha, vectorBlockSpacing]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (hj ▸ sc_sub_one_le hRM hL hz)) ha₀.le
  have hxa : vectorBlockSpacing S x ≤ S.L * a := by
    rw [ha, vectorBlockSpacing, mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (by omega)) ha₀.le
  obtain ⟨T, hT⟩ : ∃ T : Set Fine, T = {z | z ∈ Z ∧ Blocks.dinf z x ≤ 2} := ⟨_, rfl⟩
  have hTm (z : Fine) : z ∈ T ↔ z ∈ Z ∧ Blocks.dinf z x ≤ 2 := by rw [hT]; rfl
  have hΩ {z : Fine} (hz : z ∈ T) : z ∈ Z ∩ S.toDomSeq.Ω j :=
    ⟨((hTm z).1 hz).1, (S.toDomSeq.mem_iff z j).2 (hj ▸ sc_sub_one_le hRM hL ((hTm z).1 hz).2)⟩
  -- the star of the bond lies within the distance two
  have h₀ : x ∈ T := (hTm x).2 ⟨hx, by rw [Blocks.dinf_self]; exact Nat.zero_le 2⟩
  have hp (ν : Fin 4) (y : Fine) : Blocks.dinf (y + unit _ ν) y ≤ 1 := CoreLean.dinf_add_unit y ν
  have hm (ν : Fin 4) (y : Fine) : Blocks.dinf (y - unit _ ν) y ≤ 1 := by
    have h := hp ν (y - unit _ ν)
    rwa [sub_add_cancel, Blocks.dinf_comm] at h
  have hstep {y z : Fine} (hz : z ∈ Z) (h₁ : Blocks.dinf z y ≤ 1) (h₂ : Blocks.dinf y x ≤ 1) :
      z ∈ T := (hTm z).2 ⟨hz, (Blocks.dinf_triangle z y x).trans (Nat.add_le_add h₁ h₂)⟩
  have h1 {z : Fine} (hz : z ∈ Z) (h : Blocks.dinf z x ≤ 1) : z ∈ T :=
    (hTm z).2 ⟨hz, h.trans (by decide)⟩
  have hint : IsInteriorBond S T μ x := by
    refine ⟨⟨h₀, h1 hx' (hp μ x)⟩, fun ν hν ↦ ?_⟩
    obtain ⟨⟨-, h₂, -, h₄⟩, ⟨h₅, h₆, h₇, h₈⟩⟩ := hsix ν hν
    rw [add_right_comm] at h₄ h₈
    refine ⟨⟨h₀, h1 hx' (hp μ x), h1 h₂ (hp ν x), hstep h₄ (hp ν _) (hp μ x)⟩,
      h1 h₅ (hm ν x), hstep h₇ (hp μ _) (hm ν x), ?_, ?_⟩
    · rw [sub_add_cancel]; exact h₀
    · rw [add_right_comm, sub_add_cancel]; exact h1 hx' (hp μ x)
  have hJ : a ^ 3 * ‖current (aC S) hG U μ x‖ ≤ α := by
    have h := (hB j hjk).2 μ x (hΩ h₀) (hΩ (h1 hx' (hp μ x))) hsix
    rw [hsp, le_div_iff₀' (pow_pos hapos 3)] at h
    exact h
  have hmain := WalkFamilies.norm_current_moveC_le hG hcx (Z := T) hU hA haa hα hs hαs hss
    (fun i k y _ hy ↦ by
      have h := (hB j hjk).1 i k y ⟨hΩ hy.1, hΩ hy.2.1, hΩ hy.2.2.1, hΩ hy.2.2.2⟩
      rwa [hsp] at h)
    (fun y hy i ↦ (mul_norm_le_backgroundFieldNorm (hnear ((hTm y).1 hy).2) i).trans hAs)
    (fun y hy i k ↦ (sq_mul_norm_Dfw_le_backgroundFieldNorm hapos.le (hnear ((hTm y).1 hy).2)
      k i).trans hAs) hint hJ
    ((pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm hapos.le (hnear ((hTm x).1 h₀).2) μ).trans hAs)
  calc vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG (AverageHolo.moveC U (aC S • A)) μ x‖
      ≤ (S.L * a) ^ 3 * ‖current (aC S) hG (AverageHolo.moveC U (aC S • A)) μ x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hxa 3)
          (norm_nonneg _)
    _ = (S.L : ℝ) ^ 3 * (a ^ 3 * ‖current (aC S) hG (AverageHolo.moveC U (aC S • A)) μ x‖) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)

/-- **The current of a small complex move on the bonds of the Dirichlet domain** (Core,
`eq:current-expansion`, `eq:current-remainder`), in the unit of the block. -/
theorem domainCurrent_moveC_le (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hL : 2 ≤ S.L) {Ω : Set (Tor (ellT S.L S.mT))}
    {Z : Set (Site (SequenceAverages.N0 S))}
    (hZ : ∀ x ∈ S.ef ⁻¹' Ω, ∀ z, Blocks.dinf z x ≤ 2 → z ∈ Z)
    {U : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U) {α s : ℝ} (hα : 0 ≤ α)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hs : 0 ≤ s) (hss : s ≤ 1 / (48 * Real.sqrt N))
    (hB : RetainedBaseFieldBounds (S := S) hG Z U α) {A : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hAs : backgroundFieldNorm U A ≤ s) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x ^ 3 * ‖domainCurrent hG Ω (AverageHolo.moveC U (aC S • A)) μ x‖ ≤
      (S.L : ℝ) ^ 3 * (α + (1 + 2560 * N) * s) := by
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) μ
  swap
  · simp only [domainCurrent, ite_eq_right hx, norm_zero, mul_zero]
    positivity
  simp only [domainCurrent, ite_eq_left hx]
  have hp (ν : Fin 4) (y : Fine) : Blocks.dinf (y + unit _ ν) y ≤ 1 := CoreLean.dinf_add_unit y ν
  have hm (ν : Fin 4) (y : Fine) : Blocks.dinf (y - unit _ ν) y ≤ 1 := by
    have h := hp ν (y - unit _ ν)
    rwa [sub_add_cancel, Blocks.dinf_comm] at h
  have h1 {z : Fine} (h : Blocks.dinf z x ≤ 1) : z ∈ Z := hZ x hx.1 z (h.trans (by decide))
  have hstep {y z : Fine} (h₁ : Blocks.dinf z y ≤ 1) (h₂ : Blocks.dinf y x ≤ 1) : z ∈ Z :=
    hZ x hx.1 z ((Blocks.dinf_triangle z y x).trans (Nat.add_le_add h₁ h₂))
  have h₀ : x ∈ Z := hZ x hx.1 x (by rw [Blocks.dinf_self]; exact Nat.zero_le 2)
  refine norm_current_moveC_le_of_six hG hcx hRM hL hU hα hαs hs hss hB hA hAs h₀ (h1 (hp μ x))
    fun ν _ ↦ ⟨⟨h₀, h1 (hp ν x), h1 (hp μ x), hstep (hp μ _) (hp ν x)⟩,
      h1 (hm ν x), ?_, hstep (hp μ _) (hm ν x), ?_⟩
  · rw [sub_add_cancel]; exact h₀
  · rw [sub_add_cancel]; exact h1 (hp μ x)

/-- **The operators at a move** `V = e^{ia₀A}U`: they exist at the pair of `V` and its current on the
bonds of the Dirichlet domain, and the lift `H₁` is holomorphic in the pair. -/
structure HasMoveOperators (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) : Prop where
  pairData : RetainedContinuationPairData hG Ω (AverageHolo.moveC U (aC S • A))
    (domainCurrent hG Ω (AverageHolo.moveC U (aC S • A)))
  lift : ∀ ν : retainedLayerBonds S Ω → Matrix (Fin N) (Fin N) ℂ,
    AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ↦
      dirichletH1 hG Ω (AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' Ω) q.1)) q.2
        (BlockFormDirichlet.extendLayerData S ν))
      (aC S • A, domainCurrent hG Ω (AverageHolo.moveC U (aC S • A)))

/-- The cut off of a form which is supported on the bonds of the Dirichlet domain is the form. -/
theorem truncD_smul_of_piF1_eq (hG : G.LieInput) {Ω : Set (Tor (ellT S.L S.mT))} (c : ℂ)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : piF1 hG (S.ef ⁻¹' Ω) A = A) :
    SFBounds.truncD S (S.ef ⁻¹' Ω) (c • A) = c • A := by
  funext μ x
  by_cases hx : x ∈ SFBounds.nearD S (S.ef ⁻¹' Ω)
  · simp only [SFBounds.truncD, ite_eq_left hx]
  · simp only [SFBounds.truncD, ite_eq_right hx, Pi.smul_apply]
    rw [eq_zero_of_piF1_eq_of_not_bondOf hA fun h ↦ hx (SFBounds.mem_nearD_of_mem h.1), smul_zero]

/-- A cell of the side `M a_j` is the union of the cells of the side `M₁ a_j` with the centre in it. -/
private theorem cell_refinement {m j : ℕ} (hm : m ≤ S.mM) (hj : j ≤ S.k)
    (c : Tor (ellT S.L S.mT)) (hc : c ∈ Lat (ellT S.L S.mT) (sM S j)) :
    cell (sM S j) c =
      ⋃ x ∈ Lat (ellT S.L S.mT) ((S.L ^ m : ℕ) * sp S.L S.k j) ∩ cell (sM S j) c,
        cell ((S.L ^ m : ℕ) * sp S.L S.k j) x := by
  have hmT : m ≤ S.mT + (S.k - j) := by have := S.mM_le; omega
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  apply cell_eq_biUnion (M := 2 * S.L ^ (S.mT + (S.k - j) - m))
    (H := Blocks.half S.L (S.mM - m))
  · push_cast
    exact mul_pos (pow_pos hL _) (Lattices.sp_pos S.Lpos _)
  · exact Nat.mul_pos (by decide) (pow_pos S.Lpos _)
  · rw [ellT_eq S.Lpos hj]
    push_cast
    have hpow : (S.L : ℝ)^(S.mT + (S.k - j) - m) * (S.L : ℝ)^m =
        (S.L : ℝ)^(S.mT + (S.k - j)) := by
      rw [← pow_add, Nat.sub_add_cancel hmT]
    rw [← hpow]
    ring
  · rw [Blocks.two_half_add_one S.L_odd]
    unfold sM
    push_cast
    have hpow : (S.L : ℝ)^(S.mM - m) * (S.L : ℝ)^m = (S.L : ℝ)^S.mM := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [← hpow]
    ring
  · exact hc

/-- A union of cells of the side `M a₀` is a union of cells of the side `M₁ a₀`, `M₁` a divisor of
`M`. -/
private theorem exists_cells_reblock {m : ℕ} (hm : m ≤ S.mM) (hcells : RetainedBaseCells S m)
    {Ω : Set (Tor (ellT S.L S.mT))} (h : ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) :
    ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lat (ellT S.L S.mT) (sM (retainedBaseReblock S m hm hcells) 0) ∧
        Ω = ⋃ x ∈ C, cell (sM (retainedBaseReblock S m hm hcells) 0) x := by
  obtain ⟨C, hC, hΩ⟩ := h
  have hs : sM (retainedBaseReblock S m hm hcells) 0 = (S.L ^ m : ℕ) * sp S.L S.k 0 := by
    unfold sM
    push_cast
    rfl
  rw [hs]
  have href (c : Tor (ellT S.L S.mT)) (hc : c ∈ C) :=
    cell_refinement hm (Nat.zero_le S.k) c (hC hc)
  refine ⟨⋃ c ∈ C, Lat (ellT S.L S.mT) ((S.L ^ m : ℕ) * sp S.L S.k 0) ∩ cell (sM S 0) c,
    fun z hz ↦ ?_, ?_⟩
  · obtain ⟨_, _, hz⟩ := Set.mem_iUnion₂.1 hz
    exact hz.1
  · rw [hΩ]
    ext z
    simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
    constructor
    · rintro ⟨c, hc, hz⟩
      rw [href c hc] at hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
      exact ⟨x, ⟨c, hc, hx⟩, hzx⟩
    · rintro ⟨x, ⟨c, hc, hx⟩, hzx⟩
      refine ⟨c, hc, ?_⟩
      rw [href c hc]
      exact Set.mem_iUnion₂.2 ⟨x, hx, hzx⟩

/-- The operators of `lem:continuation-independence` do not read the block size. -/
private theorem pairData_of_reblock {hG : G.LieInput} {m : ℕ} (hm : m ≤ S.mM)
    (hcells : RetainedBaseCells S m) {Ω : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}
    (h : RetainedContinuationPairData (S := retainedBaseReblock S m hm hcells) hG Ω V J) :
    RetainedContinuationPairData (S := S) hG Ω V J := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have e₂ := congrFun (congrFun (congrFun (dirichletG1Operator_retainedBaseReblock (N := N) S hm
    hcells hG) Ω) V) J
  have e₃ := congrFun (congrFun (congrFun (dirichletG1_retainedBaseReblock (N := N) S hm
    hcells hG) Ω) V) J
  rw [e₂] at h₂
  rw [e₃] at h₃
  exact ⟨(retainedNestedDirichletPairData_retainedBaseReblock_iff S hm hcells hG).1 h₁, h₂, h₃⟩

/-- The holomorphy of the lift in the pair does not read the block size. -/
private theorem analyticAt_lift_of_reblock {hG : G.LieInput} {m : ℕ} (hm : m ≤ S.mM)
    (hcells : RetainedBaseCells S m) {Ω : Set (Tor (ellT S.L S.mT))}
    {V : Form1 N (SequenceAverages.N0 S) → Config N (SequenceAverages.N0 S)}
    {ν : LBond S → Matrix (Fin N) (Fin N) ℂ}
    {q₀ : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (h : AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ↦
      dirichletH1 (S := retainedBaseReblock S m hm hcells) hG Ω (V q.1) q.2 ν) q₀) :
    AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ↦
      dirichletH1 (S := S) hG Ω (V q.1) q.2 ν) q₀ := by
  have e := dirichletH1_retainedBaseReblock (N := N) S hm hcells hG
  rw [e] at h
  exact h

/-- **The operators exist at the small complex moves of a regular gauge field** (Core,
`lem:complex-minimisers`, by `lem:base-setting`), for every block size from `L^{m₁}` on. -/
theorem exists_hasMoveOperators [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) :
    ∃ (m₁ R₁ : ℕ) (ϑ ϱ : ℝ), 0 < ϑ ∧
      ∀ S : SeqDom, S.L = L → m₁ ≤ S.mM → 10 * S.L ^ m₁ < S.L ^ S.mT →
        ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.L ≤ S.R * S.L ^ S.mM →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), S.IsWide Ω →
        (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
          Ω = ⋃ x ∈ C, cell (sM S 0) x) →
      ∀ Z : Set (Site (SequenceAverages.N0 S)), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
        retainedBaseGaugeExtension (S := S) Z U = U → RetainedBaseFieldBounds (S := S) hG Z U ϑ →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) →
        piF1 hG (S.ef ⁻¹' Ω) A = A → backgroundFieldNorm U A ≤ ϑ → HasMoveOperators hG Ω U A := by
  have hcx : G.carrier ≤ G.complexified := G.carrier_le_complexified
  obtain ⟨C, hC⟩ := WilsonLoop.exists_operators_at_base hG G.isClosed_mats
    (isConnected_iff_connectedSpace.2 inferInstance) hL hodd (β := 1 / 2) (by norm_num) (by norm_num)
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (L : ℝ) ^ 3 * (2 + 2560 * N) + 2 := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; positivity
  have hϑC := C.ϑ_pos
  refine ⟨C.P.size.m₁, C.P.size.R_sf, min (1 / (48 * Real.sqrt N)) (C.ϑ / κ), C.ϱ, by positivity, ?_⟩
  intro S hSL hm hT hϱ hRM Ω hW hcell Z hZ U hU hUe hUb A hA hAs hAn
  subst hSL
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (1 / (48 * Real.sqrt N)) (C.ϑ / κ) := ⟨_, rfl⟩
  rw [← hϑ] at hUb hAn
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑ₁ : ϑ ≤ 1 / (48 * Real.sqrt N) := hϑ ▸ min_le_left _ _
  have hϑ₂ : κ * ϑ ≤ C.ϑ := (le_div_iff₀' hκ₀).1 (hϑ ▸ min_le_right _ _)
  have hL3 : (0 : ℝ) ≤ (S.L : ℝ) ^ 3 := by positivity
  have hsmall₁ : 2 * ϑ ≤ C.ϑ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hϑ₀.le) hϑ₂
    rw [hκ]
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ 3 * (2 + 2560 * N) := by positivity
    linarith only [this]
  have hsmall₂ : (S.L : ℝ) ^ 3 * (ϑ + (1 + 2560 * N) * ϑ) ≤ C.ϑ := by
    refine le_trans (le_of_eq_of_le (by ring : _ = (S.L : ℝ) ^ 3 * (2 + 2560 * N) * ϑ)
      (mul_le_mul_of_nonneg_right ?_ hϑ₀.le)) hϑ₂
    rw [hκ]
    linarith only
  have hΩ₁ : S.Ω 1 ⊆ Ω := by
    intro y hy
    rcases hW with h | h
    · rw [h]; exact Set.mem_univ _
    · exact h y ⟨y, hy, by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩
  have hcells := retained_base_cells hm
  have ha₀ : ‖aC S‖ = SequenceAverages.a0 S := by
    rw [aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a0_pos S)]
  -- the move is small in the sense of the base setting
  have hX : RetainedBaseComplexBounds (S := S) G Z U (aC S • A) C.ϑ := by
    refine ⟨fun μ x _ _ ↦ (G.lieCSubmodule hG).smul_mem _ (hA μ x), fun x _ _ ↦ ?_⟩
    intro a μ ν ξ
    have hv : vectorBlockSpacing S x = SequenceAverages.a0 S * a := rfl
    have h₁ : a * ‖(aC S • A) μ x‖ = vectorBlockSpacing S x * ‖A μ x‖ := by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, ha₀, hv]
      ring
    have h₂ : Ad (U ν x) ((aC S • A) ξ (x + unit _ ν)) - (aC S • A) ξ x =
        aC S • aC S • Dfw (aC S) U ν (A ξ) x := by
      simp only [Pi.smul_apply, Ad_smul, Dfw]
      rw [smul_inv_smul₀ (aC_ne S), smul_sub]
    have h₃ : a ^ 2 * ‖Ad (U ν x) ((aC S • A) ξ (x + unit _ ν)) - (aC S • A) ξ x‖ =
        vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U ν (A ξ) x‖ := by
      rw [h₂, norm_smul, norm_smul, ha₀, hv]
      ring
    rw [h₁, h₃]
    refine le_trans (add_le_add ((mul_norm_le_backgroundFieldNorm le_rfl μ).trans hAn)
      ((sq_mul_norm_Dfw_le_backgroundFieldNorm (vectorBlockSpacing_pos S x).le le_rfl ν
        ξ).trans hAn)) ?_
    linarith only [hsmall₁]
  have hJ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) := (domainCurrent_moveC_le hG hcx hRM
    (by omega) (fun x hx z hz ↦ retained_base_near_sites_two Ω Z hZ x (SFBounds.mem_nearD_of_mem hx)
      z hz) hU hϑ₀.le hϑ₁ hϑ₀.le hϑ₁ hUb hA hAn μ x).trans hsmall₂
  have hJL (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      domainCurrent hG Ω (AverageHolo.moveC U (aC S • A)) μ x ∈ G.lieC := by
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) μ
    · simp only [domainCurrent, ite_eq_left hx]
      exact current_mem (aC S) hG (moveC_mem_complexified hcx U hU (aC S • A)
        fun μ x ↦ (G.lieCSubmodule hG).smul_mem _ (hA μ x)) μ x
    · simp only [domainCurrent, ite_eq_right hx]
      exact G.lie_subset_lieC G.zero_mem_lie
  have hsc := sc_toDomSeq_retainedBaseReblock S hm hcells
  have hops := hC (retainedBaseReblock S C.P.size.m₁ hm hcells) rfl le_rfl le_rfl hT
    (by rw [retainedBaseReblock_R_mul_pow_mM]; exact hϱ) Ω hΩ₁ hW
    (exists_cells_reblock hm hcells hcell) Z hZ U ϑ hϑ₀.le
    (by linarith only [hsmall₁, hϑ₀]) (fun μ x _ _ ↦ hU μ x) hUb (aC S • A) C.ϑ hϑC.le le_rfl
    (by
      refine ⟨hX.1, fun x hx hx' ↦ ?_⟩
      have h := hX.2 x hx hx'
      dsimp only at h ⊢
      rw [hsc]
      exact h)
    (domainCurrent hG Ω (AverageHolo.moveC U (aC S • A))) C.ϑ hϑC.le le_rfl hJL
    (fun μ x ↦ by
      have h := hJ μ x
      unfold vectorBlockSpacing at h ⊢
      rw [hsc]
      exact h)
  have hUe' : retainedBaseGaugeExtension (S := retainedBaseReblock S C.P.size.m₁ hm hcells) Z U = U :=
    hUe
  rw [hUe'] at hops
  have hpair := hops.continuationPairData
  have htr : SFBounds.truncD (retainedBaseReblock S C.P.size.m₁ hm hcells)
      ((retainedBaseReblock S C.P.size.m₁ hm hcells).ef ⁻¹' Ω) (aC S • A) = aC S • A :=
    truncD_smul_of_piF1_eq hG (aC S) hAs
  rw [htr] at hpair
  refine ⟨pairData_of_reblock hm hcells hpair, fun ν ↦ ?_⟩
  exact analyticAt_lift_of_reblock hm hcells
    (V := fun X ↦ AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' Ω) X))
    (ν := BlockFormDirichlet.extendLayerData S ν) (hops.analyticAt_dirichletH1 ν)

end CoreLean.RetainedVariational
