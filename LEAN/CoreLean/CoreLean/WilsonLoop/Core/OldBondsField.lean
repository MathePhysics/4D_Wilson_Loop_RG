module

public import CoreLean.WilsonLoop.Core.BoundaryBondBlocks
public import CoreLean.WilsonLoop.Core.LabelBoundaryTerm
public import CoreLean.WilsonLoop.Core.RangedFieldFar
public import CoreLean.WilsonLoop.Core.WeightedPotentials

@[expose] public section

/-!
# The field of a step on the bonds of the earlier steps

Core (`BALABAN_CORE.tex`), `lem:boundary-transport`(iv): the bonds of the sets `𝖲_i`, `i ≤ n`, which carry the fluctuation fields of the earlier steps, lie far from the region `Ω_{n+1}` of the step, and the form
`𝓗°(s)` of the step is exponentially small on the blocks of their ends.

* `step_field_i_far`, `rangedField_block_far`: `eq:step-field-distance` for the numbers of a block, in the unit of its scale.
* `Label.Formation.le_dinf_of_mem_boundaryBonds`: the sites within the distance `a_n` of an end of a bond of `𝖲_i` have a distance of more than `6MR_{n+1}a_{n+1} + 2a_n` from `Ω_{n+1}`.
* `rangedField_le_of_mem_boundaryBonds`: **`eq:old-bonds-field`**.

## Implementation Notes

The weighted distance of the block from the bonds of `𝖻(𝒪)`, at least `6LMR_{n+1} + 27M max{0, n - i - 1}`, is the hypothesis `hdist` of `step_field_i_far`; it is derived in the proof of `rangedField_block_far`
(`dF_ge_ball_add_layers`).  The blocks at the ends of a bond of `𝖲_i` have the order `i` or `i - 1` (`FINDINGS.md`, F641).
-/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean

namespace WalkFamilies

section Block

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **`eq:step-field-distance`** (Core, the remark after `lem:step-field`): the bound `eq:step-field-block` of the block of `y` with the further factor `e^{-½δ₅D₀}`, `δ₅ = θ/2`, if the weighted distance of `y` from the
first ends of the bonds of `𝔟` is at least `D₀ + RM max{0, n - j(y) - 1}`. -/
theorem step_field_i_far {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus} {κp β B δ θ ccube cE γ : ℝ}
    {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hC : 0 ≤ C₁₉) (hθ : 0 < θ)
    (hr : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ) (v : Q4) (hv : LieCQuad G v)
    (hanti : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)
    (𝔟 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) (h𝔟l : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂)
    (hlayer : ∀ c, 𝔟 c ≠ 0 → c.val.scale = n ∧ (S.toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hBb : ∀ c, c.val.ac * ‖𝔟 c‖ ≤ Bb) (y : Bp S) {D₀ : ℝ}
    (hdist : ∀ c, 𝔟 c ≠ 0 → D₀ + (S.R * S.L ^ S.mM : ℕ) * ((n - S.toDomSeq.sc y.1 - 1 : ℕ) : ℝ) ≤ dB S (layerInitialCenter c.val) y) :
    yNorm (Quad.move U v).U β ((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val -
        (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 0).val) y ≤
      1 / 5 * (20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb * Real.exp (-(1 / 2 * (θ / 2) * D₀))) *
        Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) ^ (n - S.toDomSeq.sc y.1 - 1) := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  set ω := Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) with hω
  obtain ⟨-, -, -, -, hdecay, -, -⟩ := hPF σ hσ U t v hv hanti hadm ht
  have h0l : ∀ c, (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) c ∈ G.lieC :=
    fun _ ↦ (G.lieCSubmodule hG).zero_mem
  have hnn : ∀ f : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat,
      0 ≤ retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ ↦ 1) f := fun f ↦
    Real.sSup_nonneg fun x ⟨c, hc⟩ ↦ by
      rw [hc]
      exact mul_nonneg (by
        unfold retainedAverageLayerWeight
        exact mul_nonneg zero_le_one (Real.rpow_nonneg c.val.ac_pos.le _)) (norm_nonneg _)
  have hnb0 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ ↦ 1)
      (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) ≤ c₁₂ := by
    have hz : retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ ↦ 1)
        (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) = 0 := by
      refine le_antisymm ?_ (hnn 0)
      unfold retainedTripleSetLayerNorm
      exact Real.sSup_nonpos fun x ⟨c, hc⟩ ↦ by rw [hc]; simp
    rw [hz, mul_zero]
    exact (mul_nonneg (Real.exp_pos _).le (hnn 𝔟)).trans h𝔟s
  have hd := hdecay 𝔟 0 h𝔟l h0l h𝔟s hnb0 y
  have hsum := WilsonLoop.step_field_sum_le_of_le_dist hRM (δ₅ := θ / 2) (by positivity) hr
    (fun c : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) ↦ c.val) Subtype.val_injective n
    (Finset.univ.filter fun c ↦ 𝔟 c ≠
      (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) c)
    (fun c ↦ ‖𝔟 c - (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) c‖)
    (fun c hc ↦ (hlayer c (Finset.mem_filter.1 hc).2).1) hBb0
    (fun c ↦ by rw [Pi.zero_apply, sub_zero]; exact hBb c) y
    (fun c hc ↦ hdist c (Finset.mem_filter.1 hc).2)
  have hexp : Real.exp (-(θ / 2 / 2 * (D₀ + (S.R * S.L ^ S.mM : ℕ) *
      ((n - S.toDomSeq.sc y.1 - 1 : ℕ) : ℝ)))) =
      Real.exp (-(1 / 2 * (θ / 2) * D₀)) * ω ^ (n - S.toDomSeq.sc y.1 - 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hsum
  refine hd.trans ((mul_le_mul_of_nonneg_left hsum
    (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_)
  ring

end Block

end WalkFamilies

namespace WilsonLoop

section Field

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {Bb : ℝ}

/-- **`eq:step-field-distance` for the form `𝓗°(s)`** in the unit of the block of a site `x`: if the points within the distance `(d₀ + L^n)a₀` of `Ω_{n+1}` lie in `Ω_n` and `x` has a distance of at least
`(d₀ + 2L^n)a₀` from `Ω_{n+1}`, the bound `eq:step-field-block` holds with the further factor `e^{-½δ₅d₀/L^n}`. -/
theorem rangedField_block_far {X₀ Z₀ : Finset (scaleGrid S n).Idx} (h : FieldData O U' v g A X₀ Z₀)
    (hnum : FieldNums O (Quad.move U' v) g A Bb) {p : (scaleGrid S n).Idx → ℂ} (hp : ∀ c, ‖p c‖ < Real.exp κp)
    (x : Site (SequenceAverages.N0 S)) {d₀ : ℕ} (hd₀ : 0 < d₀)
    (hball : ∀ w, ∀ z ∈ S.Ω (n + 1), dist w z < ((d₀ + S.L ^ n : ℕ) : ℝ) * eta S.L S.k → w ∈ S.Ω n)
    (hfar : ∀ z ∈ S.Ω (n + 1), ((d₀ + 2 * S.L ^ n : ℕ) : ℝ) * eta S.L S.k ≤ dist (S.ef x) z) (μ : Fin 4) :
    vectorBlockSpacing (TT) x * ‖rangedField O (Quad.move U' v) g A X₀ Z₀ p μ x‖ ≤
      1 / 5 * (FieldNums.η₀ hmw' hC F κp C₁₉ Bb * Real.exp (-(1 / 2 * (F.δ / 4 / 2) * ((d₀ : ℝ) /
          (S.L : ℝ) ^ n)))) * layerOmega S F ^ (n - oldScale S n mw hmw' hC x - 1) := by
  have hadm := h.adm
  rw [← YSigma_gcells X₀ Z₀] at hadm
  have he : 0 < eta S.L S.k := eta_pos S.Lpos
  have hsp : sp S.L S.k n = (S.L : ℝ) ^ n * eta S.L S.k := rfl
  have key : ∀ c : LBond (TT),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) A c ≠ 0 →
      (d₀ : ℝ) / (S.L : ℝ) ^ n + ((TT).R * (TT).L ^ (TT).mM : ℕ) * ((n - (TT).toDomSeq.sc x - 1 : ℕ) : ℝ) ≤
        dB (TT) (layerInitialCenter c) (blkPt x) := fun c hc => by
    -- the first end of the bond lies within `a_n` of a point of `Ω_{n+1}`
    obtain ⟨b, hb, hbe⟩ := fromBO_center (hmw' := hmw') (hC := hC) hnum.RMT (rowsQ_fromBO hj hG O.σ.cset O.σ.bset
      (fun c hc => (O.σ_c c).1 hc) (fun b hb => (O.σ_b b).1 hb) rM g (Quad.move U' v) A c hc)
    obtain ⟨z, hz, hzd⟩ : ∃ z ∈ S.Ω (n + 1), dist (S.ef (layerInitialCenter c).1) z ≤ sp S.L S.k n := by
      rw [hbe]
      rcases hb with hb | hb
      · exact ⟨_, hb, by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le⟩
      · exact ⟨_, hb, dist_levelPoint_succ S hj.le b.2 b.1⟩
    set z₀ := (layerInitialCenter c).1 with hz₀
    have hd1 := hfar z hz
    -- the point of the determining set
    have hbc : (Blocks.dinf x (SmallFieldBlocks.bc (TT).toDomSeq x) : ℝ) ≤ (S.L : ℝ) ^ n := by
      have h1 : (TT).toDomSeq.sc x ≤ n := (mem_Omega_sc_walk S n mw hmw' hC x).2
      have h2 : Blocks.dinf x (SmallFieldBlocks.bc (TT).toDomSeq x) ≤ S.L ^ (TT).toDomSeq.sc x := by
        exact (WalkFamilies.dinf_bc_lt (S := TT) x).le
      exact_mod_cast h2.trans (Nat.pow_le_pow_right S.Lpos h1)
    have hdd : ∀ y y' : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef y') = Blocks.dinf y y' * eta S.L S.k :=
      fun y y' => by rw [dist_eq_norm]; exact norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) y y'
    set xb : Site (SequenceAverages.N0 S) := SmallFieldBlocks.bc (TT).toDomSeq x with hxb
    have hzd' : dist (S.ef z₀) z ≤ (S.L : ℝ) ^ n * eta S.L S.k := hzd
    have hyz : d₀ ≤ Blocks.dinf xb z₀ := by
      have h1 : dist (S.ef x) z ≤ dist (S.ef x) (S.ef xb) + dist (S.ef xb) (S.ef z₀) + dist (S.ef z₀) z :=
        dist_triangle4 _ _ _ _
      rw [hdd x xb, hdd xb z₀] at h1
      have h4 : (Blocks.dinf x xb : ℝ) * eta S.L S.k ≤ (S.L : ℝ) ^ n * eta S.L S.k := mul_le_mul_of_nonneg_right hbc he.le
      have h5 : ((d₀ + 2 * S.L ^ n : ℕ) : ℝ) = d₀ + 2 * (S.L : ℝ) ^ n := by push_cast; ring
      rw [h5] at hd1
      have h6 : (d₀ : ℝ) * eta S.L S.k ≤ Blocks.dinf xb z₀ * eta S.L S.k := by
        linarith only [h1, h4, hd1, hzd']
      exact_mod_cast le_of_mul_le_mul_right h6 he
    have hin' : ∀ w, dist w (S.ef z₀) < d₀ * eta S.L S.k → w ∈ S.Ω n := fun w hw => hball w z hz (by
      have h1 := dist_triangle w (S.ef z₀) z
      push_cast
      linarith only [h1, hw, hzd'])
    have hΩn : (TT).Ω n = S.Ω n := ite_eq_left le_rfl
    have hΩs : (TT).Ω (n + 1) = ∅ := ite_eq_right (Nat.not_succ_le_self n)
    have hz₀n : S.ef z₀ ∈ S.Ω n := hball _ z hz (hzd.trans_lt (by
      rw [hsp]
      refine mul_lt_mul_of_pos_right ?_ he
      push_cast
      have : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
      linarith only [this]))
    have hge := (TT).dF_ge_ball_add_layers hΩs hj.le (y := SmallFieldBlocks.bc (TT).toDomSeq x) (z := z₀) (r := d₀)
      (fun w hw => by rw [hΩn]; exact hin' w hw) (by rw [hΩn]; exact hz₀n) hyz
    rw [show dB (TT) (layerInitialCenter c) (blkPt x) = (TT).dF (SmallFieldBlocks.bc (TT).toDomSeq x) z₀ from (TT).dF_comm _ _]
    have hscb : (TT).toDomSeq.sc (SmallFieldBlocks.bc (TT).toDomSeq x) = (TT).toDomSeq.sc x := sc_bcB (S := TT) x
    rw [hscb] at hge
    exact hge
  have e : ((TT).toDomSeq).sc (blkPt (S := TT) x).1 = oldScale S n mw hmw' hC x := sc_bcB (S := TT) x
  have h1 : yNorm (S := TT) (Quad.move U' v).U F.β (rangedField (S := S) O (Quad.move U' v) g A X₀ Z₀ p) (blkPt x) ≤
      1 / 5 * (FieldNums.η₀ hmw' hC F κp C₁₉ Bb * Real.exp (-(1 / 2 * (F.δ / 4 / 2) * ((d₀ : ℝ) / (S.L : ℝ) ^ n)))) *
        layerOmega S F ^ (n - ((TT).toDomSeq).sc (blkPt (S := TT) x).1 - 1) := by
    rw [layerOmega_eq_walkSeq S n mw hmw' hC F]
    exact step_field_i_far hG (O.pf _) hnum.C₁₉_nonneg (div_pos hnum.δ_pos (by norm_num)) hnum.r1
        (gT Z₀) h.gcells_subset U' (fun c => p (Function.invFun (gctr S n) c.1)) v
      h.lie h.skew hadm (fun c => hp _) _ (fun c => rowsProj_mem hG _ _) (h.small Z₀ subset_rfl)
      (rowsQ_support S n mw hmw' hC hj hnum.RM hnum.RMT hG O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc)
        (fun b hb => (O.σ_b b).1 hb) rM g _ A)
      hnum.Bb_nonneg (hnum.data X₀ Z₀ h.adm) (blkPt x) fun c hc => by rw [e]; exact key c.val hc
  rw [e] at h1
  obtain ⟨h2, -⟩ := site_le_yNorm (S := TT) (Quad.move U' v).U F.β (rangedField (S := S) O (Quad.move U' v) g A X₀ Z₀ p) x
  exact ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => rangedField (S := S) O (Quad.move U' v) g A X₀ Z₀ p i x) μ) (vectorBlockSpacing_pos (TT) x).le).trans h2).trans h1

end Field

section Bonds

open RetainedUnit Lattices Blocks SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages WalkLocal WalkFamilies RetainedSmallField Cubes CubeGrid

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {R₀ : ℕ} [NeZero R₀] {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀}

/-- **The bonds of the earlier steps lie far from the region of the step** (Core, `lem:boundary-transport`(iv), proof): a site within the distance `a_n` of an end of a bond of `𝖲_i` has a distance of more than
`6MR_{n+1}a_{n+1} + 2a_n` from `Ω_{n+1}`, if the points of `Ω_{n+1}` have a distance of at least `8MR_{n+1}a_{n+1}` from `Z_n`. -/
theorem Label.Formation.le_dinf_of_mem_boundaryBonds (hM : (C.L + 9) * C.M₂ ≤ C.M) (f : ℓ.Formation) (hΩ : DistGE (8 * Label.reach C n) (D.Ω (n + 1)) (ℓ.Z n)) {i : ℕ} (hi : i ≤ n) {b : Fin 4 × Site C.size}
    (hb : b ∈ f.boundaryBonds i) {e : Site C.size} (he : e = b.2 ∨ e = b.2 + C.L ^ (i - 1) • unit _ b.1) {w : Site C.size} (hw : dinf w e ≤ C.L ^ n) {z : Site C.size} (hz : z ∈ D.Ω (n + 1)) :
    6 * Label.reach C n + 2 * C.L ^ n + 1 ≤ dinf w z := by
  obtain ⟨h1, h2⟩ := f.ends_notMem_Λ hM hb
  have h3 : e ∈ ℓ.Z n := mem_compl.2 fun h => by
    have h4 := ℓ.Λ_anti hi h
    rcases he with rfl | rfl
    exacts [h1 h4, h2 h4]
  have h5 := hΩ z hz e h3
  have h6 := dinf_triangle z w e
  have h7 := dinf_comm z w
  have h8 := Label.pow_le_reach (C := C) (n := n)
  omega

/-- The points within the distance `(6MR_{n+1}L^{n+1} + L^n)a₀` of `Ω_{n+1}` lie in `Ω_n`. -/
theorem Label.ball_subset_six (hΩ : DistGE (8 * Label.reach C n) (D.Ω (n + 1)) (ℓ.Z n)) (hΛ : ℓ.Λ n ⊆ D.Ω n) (x : Tor (ellT C.L C.mT)) :
    ∀ z ∈ D.toSeqDom.Ω (n + 1), dist x z < ((6 * Label.reach C n + C.L ^ n : ℕ) : ℝ) * eta C.L C.k → x ∈ D.toSeqDom.Ω n := by
  intro (z : Tor (ellT C.L C.mT)) hz hxz
  have he : 0 < eta C.L C.k := eta_pos C.L_pos
  obtain ⟨z', hz', hzz⟩ := Scales.mem_toTorus.1 hz
  obtain ⟨x', -, hxx⟩ := Scales.mem_toTorus.1 (C.toScales.toTorus_univ.symm ▸ Set.mem_univ x : x ∈ C.toScales.toTorus univ)
  refine Scales.mem_toTorus.2 ⟨x', hΛ (by_contra fun h => ?_), hxx⟩
  have h1 := hΩ z' hz' x' (Finset.mem_compl.2 h)
  have hsp : sp C.L C.k 0 = eta C.L C.k := by show (C.L : ℝ) ^ 0 * _ = _; rw [pow_zero, one_mul]
  have h2 : dist x (C.toScales.emb x') ≤ eta C.L C.k := by
    have h : dist x (C.toScales.emb x') ≤ sp C.L C.k 0 / 2 := dist_le_of_mem_Δ (S := D.toSeqDom) hxx
    rw [hsp] at h
    linarith only [h, he]
  have h3 : dist z (C.toScales.emb z') ≤ eta C.L C.k := by
    have h : dist z (C.toScales.emb z') ≤ sp C.L C.k 0 / 2 := dist_le_of_mem_Δ (S := D.toSeqDom) hzz
    rw [hsp] at h
    linarith only [h, he]
  have h4 : dist (C.toScales.emb z') (C.toScales.emb x') = dinf z' x' * eta C.L C.k := by
    rw [dist_eq_norm, Scales.norm_emb_sub]
  have h5 : dist (C.toScales.emb z') (C.toScales.emb x') ≤ dist z (C.toScales.emb z') + dist x z + dist x (C.toScales.emb x') := by
    rw [dist_comm z, dist_comm x z]; exact dist_triangle4 _ _ _ _
  rw [h4] at h5
  have h6 : (dinf z' x' : ℝ) * eta C.L C.k < ((6 * Label.reach C n + C.L ^ n + 2 : ℕ) : ℝ) * eta C.L C.k := by
    push_cast at hxz ⊢
    linarith only [h2, h3, h5, hxz]
  have h7 : dinf z' x' < 6 * Label.reach C n + C.L ^ n + 2 := by exact_mod_cast lt_of_mul_lt_mul_right h6 he.le
  have := Label.pow_le_reach (C := C) (n := n)
  omega

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {hj : n < D.toSeqDom.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {Q : PairSetting hG D.toSeqDom}
  {U : Config N (SequenceAverages.N0 D.toSeqDom)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (D.toSeqDom.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (TT))}
  {v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))} {g : ℝ}
  {A : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)} {Bb : ℝ}

/-- **`eq:old-bonds-field`** (Core, `lem:boundary-transport`(iv)): on the block of the old sequence which contains an end `e` of a bond of `𝖲_i`, `1 ≤ i ≤ n`, the form `𝓗°(s)` of the step satisfies, in the unit of
the block, `a‖𝓗°(s)‖ ≤ (1/5) η₀ ω_M^{max{0, n-i-1}} e^{-3δ₅LMR_{n+1}}`. Here `D` is the sequence of the step, whose domains up to the order `n` are those of the label. -/
theorem rangedField_le_of_mem_boundaryBonds (hM : (C.L + 9) * C.M₂ ≤ C.M) (f : ℓ.Formation) (hΩ : DistGE (8 * Label.reach C n) (D.Ω (n + 1)) (ℓ.Z n)) (hD : ∀ j ≤ n, D.Ω j = ℓ.Ω j)
    {X₀ Z₀ : Finset (scaleGrid D.toSeqDom n).Idx} (h : FieldData O U' v g A X₀ Z₀) (hnum : FieldNums O (Quad.move U' v) g A Bb) {p : (scaleGrid D.toSeqDom n).Idx → ℂ} (hp : ∀ c, ‖p c‖ < Real.exp κp)
    {i : ℕ} (hi : i ≤ n) {b : Fin 4 × Site C.size} (hb : b ∈ f.boundaryBonds i) {e : Site C.size} (he : e = b.2 ∨ e = b.2 + C.L ^ (i - 1) • unit _ b.1) {j : ℕ} (hjk : j ≤ C.k)
    (hj' : oldScale D.toSeqDom n mw hmw' hC (e.cast D.size_eq_N0) = j) {w : Site C.size} (hw : (C.cells j hjk).cubeOf w = (C.cells j hjk).cubeOf e) (μ : Fin 4) :
    vectorBlockSpacing (TT) (w.cast D.size_eq_N0) * ‖rangedField O (Quad.move U' v) g A X₀ Z₀ p μ (w.cast D.size_eq_N0)‖ ≤
      1 / 5 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb * layerOmega D.toSeqDom F ^ (n - i - 1) * Real.exp
          (-(3 * (F.δ / 4 / 2) * (C.L * C.M * C.R (n + 1) : ℕ))) := by
  -- the domains of the old sequence
  have hmem : ∀ (x : Site C.size) (m : ℕ), m ≤ oldScale D.toSeqDom n mw hmw' hC (x.cast D.size_eq_N0) ↔ m ≤ n ∧ x ∈ D.Ω m := fun x m => by
    refine (((TT).toDomSeq.mem_iff (x.cast D.size_eq_N0) m).symm.trans (SeqDom.mem_toDomSeq_Ω (TT))).trans ?_
    change D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ (if m ≤ n then D.toSeqDom.Ω m else ∅) ↔ _
    split_ifs with hm
    · rw [D.ef_mem_toSeqDom_Ω, Site.cast_symm_cast]
      exact (and_iff_right hm).symm
    · exact ⟨fun h => absurd h (Set.notMem_empty _), fun h => absurd h.1 hm⟩
  have hjn : j ≤ n := hj' ▸ ((hmem e _).1 le_rfl).1
  -- the order of the block of the end is at most `i`
  have hji : j ≤ i := by
    by_contra hlt
    obtain ⟨h1, h2⟩ := (hmem e (i + 1)).1 (by omega)
    rw [hD _ h1] at h2
    obtain ⟨h3, h4⟩ := f.ends_notMem_Λ hM hb
    have h5 := ℓ.Ω_succ_subset_Λ i h2
    rcases he with rfl | rfl
    exacts [h3 h5, h4 h5]
  have hwi : oldScale D.toSeqDom n mw hmw' hC (w.cast D.size_eq_N0) ≤ j := by
    by_contra hlt
    obtain ⟨h1, h2⟩ := (hmem w (j + 1)).1 (by omega)
    have h3 := (hmem e (j + 1)).2 ⟨h1, D.isUnion_cells_succ hjk w h2 (mem_sites.2 hw.symm)⟩
    omega
  have hLn : C.L ^ j ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hjn
  have hd : dinf w e ≤ C.L ^ n := by
    have h1 := (C.cells j hjk).dinf_le_side_sub_one hw
    rw [C.cells_side j hjk] at h1
    omega
  have hη : 0 < eta C.L C.k := eta_pos C.L_pos
  have hr0 : 0 < 6 * Label.reach C n := by have := Label.pow_le_reach (C := C) (n := n); omega
  have key := rangedField_block_far h hnum hp (w.cast D.size_eq_N0) (d₀ := 6 * Label.reach C n) hr0
    (Label.ball_subset_six hΩ (by rw [hD n le_rfl]; exact ℓ.Λ_subset_Ω n)) (fun (z : Tor (ellT C.L C.mT)) hz => by
      obtain ⟨z', hz', hzz⟩ := Scales.mem_toTorus.1 hz
      have h1 := f.le_dinf_of_mem_boundaryBonds hM hΩ hi hb he hd hz'
      have hsp : sp C.L C.k 0 = eta C.L C.k := by show (C.L : ℝ) ^ 0 * _ = _; rw [pow_zero, one_mul]
      have h3 : dist z (C.toScales.emb z') ≤ eta C.L C.k := by
        have h : dist z (C.toScales.emb z') ≤ sp C.L C.k 0 / 2 := dist_le_of_mem_Δ (S := D.toSeqDom) hzz
        rw [hsp] at h
        linarith only [h, hη]
      have h4 : dist (C.toScales.emb w) (C.toScales.emb z') = dinf w z' * eta C.L C.k := by
        rw [dist_eq_norm, Scales.norm_emb_sub]
      rw [D.ef_eq_emb, Site.cast_symm_cast]
      change ((6 * Label.reach C n + 2 * C.L ^ n : ℕ) : ℝ) * eta C.L C.k ≤ dist (C.toScales.emb w) z
      have h5 : dist (C.toScales.emb w) (C.toScales.emb z') ≤ dist (C.toScales.emb w) z + dist z (C.toScales.emb z') := dist_triangle _ _ _
      rw [h4] at h5
      have h6 : ((6 * Label.reach C n + 2 * C.L ^ n + 1 : ℕ) : ℝ) * eta C.L C.k ≤ dinf w z' * eta C.L C.k := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hη.le
      push_cast at h6 ⊢
      linarith only [h3, h5, h6]) μ
  have hη₀ : 0 ≤ FieldNums.η₀ hmw' hC F κp C₁₉ Bb := by
    have h1 := hnum.C₁₉_nonneg
    have h2 := hnum.c1
    have h3 := hnum.Bb_nonneg
    unfold FieldNums.η₀; positivity
  have hL0 : (0 : ℝ) < (C.L : ℝ) ^ n := pow_pos (Nat.cast_pos.2 C.L_pos) _
  have hexp : 1 / 2 * (F.δ / 4 / 2) * (((6 * Label.reach C n : ℕ) : ℝ) / (C.L : ℝ) ^ n) = 3 * (F.δ / 4 / 2) * (C.L * C.M * C.R (n + 1) : ℕ) := by
    have h1 : ((6 * Label.reach C n : ℕ) : ℝ) / (C.L : ℝ) ^ n = 6 * (C.L * C.M * C.R (n + 1) : ℕ) := by
      rw [div_eq_iff hL0.ne']
      unfold Label.reach
      push_cast
      ring
    rw [h1]
    ring
  have hω1 : layerOmega D.toSeqDom F ≤ 1 := by
    have h1 := hnum.δ_pos
    unfold layerOmega
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  refine key.trans ?_
  change 1 / 5 * (FieldNums.η₀ hmw' hC F κp C₁₉ Bb * Real.exp (-(1 / 2 * (F.δ / 4 / 2) * (((6 * Label.reach C n : ℕ) : ℝ) / (C.L : ℝ) ^ n)))) * _ ≤ _
  rw [hexp]
  have h9 : layerOmega D.toSeqDom F ^ (n - oldScale D.toSeqDom n mw hmw' hC
      (w.cast D.size_eq_N0) - 1) ≤ layerOmega D.toSeqDom F ^ (n - i - 1) :=
    pow_le_pow_of_le_one (Real.exp_pos _).le hω1 (by omega)
  refine (mul_le_mul_of_nonneg_left h9 (mul_nonneg (by norm_num) (mul_nonneg hη₀ (Real.exp_pos _).le))).trans_eq ?_
  ring

end Bonds

end WilsonLoop

end CoreLean

end
