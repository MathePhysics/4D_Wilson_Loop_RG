module

public import CoreLean.WilsonLoop.Core.SupportAverageDerivative
public import CoreLean.WilsonLoop.Core.AverageNearOne
public import CoreLean.WilsonLoop.Core.RowMeanLayers
public import CoreLean.WilsonLoop.Core.LayerDeviation
public import CoreLean.WilsonLoop.Core.BackgroundFieldFirstOrder
public import CoreLean.WilsonLoop.Core.ChainPairSource
public import CoreLean.WilsonLoop.Core.ExplicitConditionsTransport
public import CoreLean.WilsonLoop.Core.LinearAverageOne
public import CoreLean.WilsonLoop.Core.SplittingPlaquettes

/-!
# The straight averages of the first-order move on the layers

Let `K` be the first-order move of the background field on a support, for the rows of a field `B` on the bonds of the layers. Where the reference field and its averages are near `1`,
the straight averages `L^i Q_i(a₀K)` on the bonds of the layer `i` are `B - Y(b₋) + Y(b₊)`, with the block means `Y` of `B` at the ends on the next finer layer (Core, the step (4) of
the proof of `lem:box-shells-action`).

* `DomainSeq.exists_norm_smul_levelAverage_sub_le`: the estimate.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex SequenceAverages SequenceOperators RetainedVariational BlockHolonomies LatticePath AxialReference PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace DomainSeq

/-- The data are within `ε` of `1` on the bonds of the layer `i - 1` in the block of an end `p` of a bond of the layer `i`, if `p` lies outside `Ω_i`. -/
def IsNearOneBelow {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (V : Data G S) (ε : ℝ) : (i : ℕ) → (hi : i ≤ S.k) → Site (S.cellNum i) → Prop
  | 0, _, _ => True
  | j + 1, hj, p => (S.cells (j + 1) hj).centre p ∉ D.Ω (j + 1) → ∀ b ∈ D.layerBonds j ((Nat.le_succ j).trans hj), Bm (blockMid hj p) S.blockRadius b.2 →
      Bm (blockMid hj p) S.blockRadius (b.2 + unit _ b.1) → ‖((V j b.1 b.2 : GLN) : Mat) - 1‖ ≤ ε

theorem IsNearOneBelow.isNearOneAt {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {V : Data G S} {ε : ℝ} (h0 : 0 ≤ ε) {i : ℕ} {hi : i ≤ S.k}
    {p : Site (S.cellNum i)} (h : D.IsNearOneBelow V ε i hi p) : IsNearOneAt D.toSeqDom (V.toLayer D) ε i (S.emb ((S.cells i hi).centre p)) := by
  rcases i with _ | j
  · exact trivial
  · exact D.isNearOneAt_toLayer V h0 hi p h

/-- **The straight averages of the first-order move on the layers**: there are numbers `ε₀ > 0` and `C₀`, depending on `L` and `G` only, with the following property. Let `(V₀, U₀)` be a
base of the background field on the support `W`, let the plaquettes of `U₀` in `W ∩ Ω_j` be at most `α(a₀/a_j)²`, `L²α ≤ ε₀`, and let `b` be a bond of the layer `i` with both ends in
`W` such that `U₀ = e^{iX}`, `‖X‖ ≤ ε L^{-i}`, `ε ≤ ε₀`, on the fine bonds in and between its blocks, and `V₀` is within `ε` of `1` at `b` and below its ends. Then for the
first-order move `K` for a field `B` with values in `𝔤`, `L^i Q_i(a₀K)(b)` is `B(b) - Y(b₋) + Y(b₊)` up to `C₀(1 + B₆)ε‖B‖`. -/
theorem exists_norm_smul_levelAverage_sub_le (hG : G.LieInput) (hGc : IsClosed G.mats) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧ ∀ (C : CubeSystem), C.L = L → ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales e he R), 2 ≤ C.mT → 2 * C.L ≤ R * C.L ^ e →
      ∀ (W : Finset (Site C.size)), D.toSeqDom.IsWide (C.toTorus W) → ∀ (V₀ : Data G C.toScales) (U₀ : GField G C.size) (a₀v r B₆ : ℝ),
      D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆ → 0 < r → 0 ≤ B₆ → ∀ α : ℝ, 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ ε₀ →
      (∀ j ≤ C.k, ∀ p ∈ plaquettesIn (W ∩ D.Ω j), (plaqDev U₀ p : ℝ) ≤ α * (C.spacing 0 / C.spacing j) ^ 2) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi, (C.cells i hi).centre b.2 ∈ W → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
      (∀ x ∈ C.bondCells hi b, ∀ σ, x + unit _ σ ∈ C.bondCells hi b → ∃ X : Mat, (U₀ σ x : GLN) = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((C.L : ℝ) ^ i)⁻¹) →
      ‖((V₀ i b.1 b.2 : GLN) : Mat) - 1‖ ≤ ε → D.IsNearOneBelow V₀ ε i hi b.2 → D.IsNearOneBelow V₀ ε i hi (b.2 + unit _ b.1) →
      ∀ B : (j : ℕ) → Fin 4 × Site (C.cellNum j) → Mat, (∀ j c, B j c ∈ G.lie) →
      ‖((C.L : ℝ) ^ i • C.toScales.levelAverage Mat i (hi.trans (Nat.le_add_left _ _)) fun q => ((C.spacing 0 : ℝ) : ℂ) • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ (D.matRows B) q.1 q.2) b -
          (B i b - D.outerMean B i hi b.2 + D.outerMean B i hi (b.2 + unit _ b.1))‖ ≤ C₀ * (1 + B₆) * ε * ‖D.matRows B‖ := by
  classical
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_norm_Qseq_fderiv_sub_le hG hGc hL
  obtain ⟨δ, C₂, hδ, hC₂, H₂⟩ := exists_norm_Qseq_sub_oneC_le hGc hL
  have ha : 0 < blockTransportRadius ((L - 1) / 2) := blockTransportRadius_pos _
  refine ⟨min ε₁ (min δ (blockTransportRadius ((L - 1) / 2) / 256)), 51000 / blockTransportRadius ((L - 1) / 2) ^ 2 + C₂ * L, by positivity, by positivity, ?_⟩
  intro C hCL e he R _ D hmT hRM W hWide V₀ U₀ a₀v r B₆ hbase hr hB₆ α hα hαε hP ε h0 hε i hi b hb hb₁ hb₂ hlog hV hV₁ hV₂ B hB
  have hS : hS D.toSeqDom = (L - 1) / 2 := by rw [← hCL]; rfl
  obtain ⟨hε1, hε2, hε3⟩ : ε ≤ ε₁ ∧ ε ≤ δ ∧ ε ≤ blockTransportRadius ((L - 1) / 2) / 256 := by simpa only [le_min_iff] using hε
  obtain ⟨c, hc⟩ : ∃ c, c = D.toLBond hi b hb := ⟨_, rfl⟩
  have hW1 : ∀ {x : Site C.size}, C.emb x ∈ C.toTorus W ↔ x ∈ W := fun {x} => by
    rw [← D.ef_cast_mem_toTorus_iff, D.ef_eq_emb, Site.cast_cast, Site.cast_rfl]
    exact Iff.rfl
  have hend₁ : c.1.2.1 = C.emb ((C.cells i hi).centre b.2) := by rw [hc]; rfl
  have hbend : D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2 = C.emb ((C.cells i hi).centre (b.2 + unit _ b.1)) := by
    subst hc
    exact (Scales.emb_centre_add_unit hi b.2 b.1).symm
  have hcW : c ∈ BlockFormDirichlet.retainedLayerBonds D.toSeqDom (C.toTorus W) := ⟨by rw [hend₁]; exact hW1.2 hb₁, by rw [hbend]; exact hW1.2 hb₂⟩
  have hsite : c.scale = i := by rw [hc]; rfl
  -- the bonds in and between the blocks
  have hcells : ∀ q ∈ SFBounds.Bq D.toSeqDom c.scale (BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c) c.1.2.2,
      q.1.cast D.size_eq_N0.symm ∈ C.bondCells hi b ∧ q.1.cast D.size_eq_N0.symm + unit _ q.2 ∈ C.bondCells hi b := fun q hq => by
    have h1 := Label.AreSmallOld.mem_bondCells_of_mem_Bc (SequenceOperators.mem_Bc_of_mem_Bq c hq)
    have h2 : D.lbondSite (D.toLBond hi b hb) = b.2 := D.lbondSite_toLBond hi b hb
    subst hc
    rwa [h2] at h1
  -- the two comparisons
  obtain ⟨K, hK⟩ : ∃ K, K = fderiv ℂ (D.supportBackgroundField hG W V₀ U₀ r B₆) 0 (D.matRows B) := ⟨_, rfl⟩
  have hreg : ∀ j ≤ D.toSeqDom.k, ∀ μ ν x, μ ≠ ν → LatticePaths.PlaqIn (D.toSeqDom.ef ⁻¹' C.toTorus W ∩ D.toSeqDom.ef ⁻¹' D.toSeqDom.Ω j) μ ν x →
      hs ((plaq (U₀.toConfig.cast D.size_eq_N0) μ ν x : Mat) - 1) ≤ α * (SequenceAverages.a0 D.toSeqDom / Lattices.sp D.toSeqDom.L D.toSeqDom.k j) ^ 2 := fun j hj μ ν x _ hx => by
    have e1 : Site.cast D.size_eq_N0 ⁻¹' (D.toSeqDom.ef ⁻¹' C.toTorus W ∩ D.toSeqDom.ef ⁻¹' D.toSeqDom.Ω j) = ((W ∩ D.Ω j : Finset (Site C.size)) : Set (Site C.size)) := by
      ext y
      rw [coe_inter]
      refine and_congr D.ef_cast_mem_toTorus_iff ?_
      change D.toSeqDom.ef (y.cast D.size_eq_N0) ∈ D.toSeqDom.Ω j ↔ y ∈ D.Ω j
      rw [D.ef_eq_emb, Site.cast_cast, Site.cast_rfl]
      exact D.emb_mem_toSeqDom_Ω
    have h1 := (plaqBoundHS_cast_iff D.size_eq_N0 U₀ (D.toSeqDom.ef ⁻¹' C.toTorus W ∩ D.toSeqDom.ef ⁻¹' D.toSeqDom.Ω j) (α * (C.spacing 0 / C.spacing j) ^ 2)).2 (by
      rw [e1]
      exact (plaqBoundHS_toConfig_iff (by positivity)).2 (hP j hj))
    rw [D.a0_toSeqDom, D.sp_toSeqDom, ← GField.toConfig_cast]
    exact h1 μ ν x hx
  have hGF : LatticeKappa.IsGField G (U₀.toConfig.cast D.size_eq_N0) := fun μ x => by
    rw [← GField.toConfig_cast]
    exact (U₀.cast D.size_eq_N0 μ x).2
  have n1 : IsNearOneAt D.toSeqDom (V₀.toLayer D) ε c.scale c.val.2.1 := by subst hc; exact hV₁.isNearOneAt h0
  have n2 : IsNearOneAt D.toSeqDom (V₀.toLayer D) ε c.scale (D.toSeqDom.bend c.scale c.val.2.1 c.val.2.2) := by rw [hbend]; subst hc; exact hV₂.isNearOneAt h0
  have n0 : ‖(V₀.toLayer D c : Mat) - 1‖ ≤ ε := by subst hc; rw [Data.toLayer_toLBond]; exact hV
  have h1 := H₁ D.toSeqDom hCL hmT hRM (C.toTorus W) hWide (U₀.toConfig.cast D.size_eq_N0) hGF α hα (by rw [show (D.toSeqDom.L : ℝ) = C.L from rfl]; exact hαε.trans (min_le_left _ _)) hreg
    (V₀.toLayer D) r B₆ _ hr hbase.isLandauFamilyOn_supportBackgroundField ε h0 (by rw [hS]; exact hε3) c hcW n0 n1 n2 (D.matRows B) (fun c => hB _ _)
  rw [← hK] at h1
  -- the averages at the trivial field
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖D.matRows B‖ := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβ ▸ norm_nonneg _
  have hai := C.spacing_pos i
  have hKn : ∀ q ∈ SFBounds.Bq D.toSeqDom c.scale (BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c) c.1.2.2, ‖K q.2 q.1‖ ≤ C.L * (B₆ * β) / C.spacing i := fun q hq => by
    have k1 := D.bondCells_subset_Ω_pred hRM hi hb (hcells q hq).1
    have k2 := D.spacing_le_vectorBlockSpacing ((Nat.sub_le i 1).trans hi) k1
    have k3 := (WalkLocal.vectorBlockSpacing_mul_norm_le_landauFieldNorm (U₀.toConfig.cast D.size_eq_N0) K q.2 q.1).trans
      (hK ▸ hbase.isLandauFamilyOn_supportBackgroundField.landauFieldNorm_fderiv_zero_le (B := D.matRows B) hr fun c => G.lie_subset_lieC (hB _ _))
    rw [← hβ] at k3
    have k4 := (mul_le_mul_of_nonneg_right k2 (norm_nonneg (K q.2 q.1))).trans k3
    have k5 : C.spacing i ≤ C.L * C.spacing (i - 1) := by
      rcases i with _ | j
      · exact le_mul_of_one_le_left (C.spacing_pos 0).le (by exact_mod_cast C.L_pos)
      · exact (C.spacing_succ j).le
    rw [le_div_iff₀ hai, mul_comm]
    calc C.spacing i * ‖K q.2 q.1‖ ≤ C.L * C.spacing (i - 1) * ‖K q.2 q.1‖ := by gcongr
      _ = C.L * (C.spacing (i - 1) * ‖K q.2 q.1‖) := mul_assoc _ _ _
      _ ≤ _ := by gcongr
  have h2 := H₂ D.toSeqDom hCL c (U₀.toConfig.cast D.size_eq_N0) ε h0 hε2 (fun q hq => by
    obtain ⟨m1, m2⟩ := hcells q hq
    obtain ⟨X, hX, hX'⟩ := hlog _ m1 q.2 m2
    refine ⟨X, ?_, by rw [hsite]; exact hX'⟩
    rw [← hX]
    have := Config.cast_apply_cast D.size_eq_N0 U₀.toConfig q.2 (q.1.cast D.size_eq_N0.symm)
    rwa [Site.cast_cast, Site.cast_rfl] at this) K _ (by positivity) hKn
  have hac : c.ac = C.spacing i := by
    change Lattices.sp D.toSeqDom.L D.toSeqDom.k c.scale = _
    rw [hsite, D.sp_toSeqDom]
  have hstraight : ((C.L : ℝ) ^ i • C.toScales.levelAverage Mat i (hi.trans (Nat.le_add_left _ _)) fun q => ((C.spacing 0 : ℝ) : ℂ) • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ (D.matRows B) q.1 q.2) b =
      (c.ac : ℂ) • Qseq D.toSeqDom (fun _ => True) logM RelativeAverage.oneC K c := by
    have k1 := D.Qseq_oneC_eq_levelAverage (fun q => ((C.spacing 0 : ℝ) : ℂ) • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ (D.matRows B) q.1 q.2) c
    have k2 : (fun μ x => ((C.spacing 0 : ℝ) : ℂ) • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ (D.matRows B) μ (Site.cast D.size_eq_N0.symm x)) = ((C.spacing 0 : ℝ) : ℂ) • K := by
      funext μ x
      rw [supportBackgroundDeriv, ← hK, Form1.cast_apply_cast]
      rfl
    have k3 : C.toScales.levelAverage Mat i (hi.trans (Nat.le_add_left _ _)) (fun q => ((C.spacing 0 : ℝ) : ℂ) • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ (D.matRows B) q.1 q.2) b =
        Qseq D.toSeqDom (fun _ => True) logM RelativeAverage.oneC (((C.spacing 0 : ℝ) : ℂ) • K) c := by
      rw [← k2]
      clear k2 h1 h2
      subst hc
      refine Eq.trans ?_ k1.symm
      exact congrArg (fun y => C.toScales.levelAverage Mat i (hi.trans (Nat.le_add_left _ _)) (fun q => ((C.spacing 0 : ℝ) : ℂ) • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ (D.matRows B) q.1 q.2) (b.1, y))
        (D.lbondSite_toLBond hi b hb).symm
    have k4 : C.spacing i = (C.L : ℝ) ^ i * C.spacing 0 := by
      have h := C.spacing_div_spacing i 0
      rw [div_eq_iff (C.spacing_pos 0).ne'] at h
      simpa using h
    rw [Pi.smul_apply, k3, map_smul, Pi.smul_apply, hac, k4, ← Complex.coe_smul, smul_smul]
    push_cast
    rfl
  -- the means
  have m1 : rowMean D.toSeqDom (D.matRows B) c.scale c.val.2.1 = D.outerMean B i hi b.2 := by subst hc; exact D.rowMean_matRows B hi b.2
  have m2 : rowMean D.toSeqDom (D.matRows B) c.scale (D.toSeqDom.bend c.scale c.val.2.1 c.val.2.2) = D.outerMean B i hi (b.2 + unit _ b.1) := by
    rw [hbend]; subst hc; exact D.rowMean_matRows B hi _
  have m3 : D.matRows B c = B i b := by
    subst hc
    change B i (b.1, D.lbondSite (D.toLBond hi b hb)) = _
    rw [lbondSite_toLBond]
  rw [m1, m2, m3, hS, ← hβ] at h1
  rw [hstraight, ← hβ]
  have h3 : ‖(c.ac : ℂ) • Qseq D.toSeqDom (fun _ => True) logM RelativeAverage.oneC K c - (c.ac : ℂ) • Qseq D.toSeqDom (fun _ => True) logM (U₀.toConfig.cast D.size_eq_N0) K c‖ ≤
      C₂ * L * B₆ * ε * β := by
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le, norm_sub_rev, hac]
    refine (mul_le_mul_of_nonneg_left h2 hai.le).trans (le_of_eq ?_)
    rw [hCL]
    field_simp
  have h4 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h1)
  refine h4.trans ?_
  have h5 : 0 ≤ 51000 / blockTransportRadius ((L - 1) / 2) ^ 2 * B₆ * ε * β := by positivity
  have h6 : 0 ≤ C₂ * L * ε * β := by positivity
  linarith only [h5, h6]

end DomainSeq

end CoreLean.WilsonLoop
