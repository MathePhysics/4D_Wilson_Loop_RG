module

public import CoreLean.WilsonLoop.Core.BoxBaseComparison
public import CoreLean.WilsonLoop.Core.BoxFormGauge

/-!
# The lower bound of the quadratic form of the box at the base of the last stage

The lower bound of `Core/BoxQuadraticLower.lean` needs a base near `1` next to the box. The base of the last stage is near `1` in a gauge only, and the quadratic forms in two gauges differ by the
error of the expansion of the action (`Core/BoxFormGauge.lean`). So the bound holds for the base itself (Core, the proof of `lem:box-test-action`, steps (5)-(7), and `lem:box-shells-action`).

* `HasSupportMovedMinimiser.exists_sq_norm_boxField_le_of_gauge`: the bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex RegularAverages GaugeGroup RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- The rows of a field on `𝐁₀` are bounded by the bound of the field. -/
theorem norm_boxFieldRows_le {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ‖B' i b‖ ≤ δ) :
    ‖hX.boxFieldRows hL 𝔫 B'‖ ≤ δ := by
  refine (pi_norm_le_iff_of_nonneg hδ).2 fun c => ?_
  change ‖hX.boxFieldExt hL B' _ _‖ ≤ δ
  unfold boxFieldExt
  split_ifs with hb
  · obtain ⟨hi, hb⟩ := hb
    exact h _ hi _ hb
  · rw [norm_zero]; exact hδ

/-- A site next to the box in the domain `i > h` of the last sequence does not lie in the box of the layer `i`. -/
theorem notMem_boxQ_of_mem_stageLocalSeq_Ω {ρ : ℕ} (hρ : ρ ≤ 7 * (C.M * C.R n * C.L ^ n)) {x : Site C.size} (hx : x ∈ ℓ.boxNbhd P.toOperationParams X ρ) {i : ℕ} (hh : P.oldOrder n < i) (hi : i ≤ n)
    (hxΩ : x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i) : x ∉ ℓ.boxQ P.toOperationParams X i := fun hxQ => by
  obtain ⟨y, hy, hyx⟩ := mem_boxNbhd.1 hx
  have h1 := hX.mem_componentInterior_of_dinf_le hy (hyx.trans hρ)
  rw [hX.mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ hL 𝔫 hi h1] at hxΩ
  exact (hX.mem_boxQ_iff_notMem_reducedΩ (hX.boxQ_subset_treatedBox i hxQ) hh (hi.trans (Nat.le_succ n))).1 hxQ hxΩ

end Label.IsSmallOld

/-- **The lower bound of the quadratic form of the box at a base which is near `1` in a gauge** (Core, `lem:box-shells-action`, and the proof of `lem:box-test-action`). In the setting of the expansion of
the action of the last stage let `(W₀, U₀)` be a base with data regular with the constant `ε₁`, let `B'` be a field on `𝐁₀` with `‖B'‖ ≤ δ` which vanishes on the tree `T^r_0`, let the plaquettes of `U₀` on which the weight
of the action is not zero be at most `α(a₀/a_j)²` in the layers, and let a gauge transform
`U₀^v` be within `η L^{-n}` of `1` next to the box and outside the box of the layer `h + 1`. Then for the bonds `b` of the layers above `h + 2` with no end in the box of the layer `h + 3`
`‖B'(b)‖² ≤ C₀K'⁴(Q(B') + (MR_{h+1})⁴N(δ³ + αδ²) + K'⁴(ηδ)²)`, where `Q` is the quadratic form at `(W₀, U₀)` and the boxes of the layers have at most `K'` points on a side. The
plaquettes near the old region, which are only at most a multiple of `ε₁`, do not enter the error. -/
theorem HasSupportMovedMinimiser.exists_sq_norm_boxField_le_of_gauge (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hL3 : 3 ≤ L) :
    ∃ ε₀ s₀ C₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < s₀ ∧ 0 ≤ C₀ ∧ 1 ≤ C₁ ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε ε₁ : ℝ, 0 < ε₁ → C₁ * ε₁ ≤ ε → ε ≤ ε₀ → ∀ (W₀ : Data G C.toScales) (U₀ : GField G C.size),
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) W₀ ε₁ →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W₀ (SupportField.restrict _ U₀) →
      ∀ (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (δ : ℝ), 0 < δ → δ ≤ s₀ → (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG B') W₀) ε →
      ∀ α : ℝ, 0 ≤ α → Real.sqrt N * α ≤ 1 / 512 →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ℓ.boxShellActionWeight P.toOperationParams X p ≠ 0 →
        (plaqDev U₀ p : ℝ) ≤ α * (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 2) →
      ∀ (v : Site C.size → G.carrier) (η : ℝ), 0 ≤ η → η ≤ ε₀ →
      (∀ μ, ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n), x + unit _ μ ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n) →
        x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) → x + unit _ μ ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) → ‖(((U₀.gauge v) μ x : GLN) : Mat) - 1‖ ≤ η * ((C.L : ℝ) ^ n)⁻¹) →
      ∀ (R : SignedPerm (Fin 4)) (K' : ℕ), 1 ≤ K' →
      (∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n →
        SidesLE K' ((C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site)) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi, B' i b = 0) →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, P.oldOrder n + 2 < i →
      (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3) → (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 3) →
      ‖B' i b‖ ^ 2 ≤ C₀ * K' ^ 4 * (hX.boxForm hL 𝔫 𝔫.cubeTest.hG W₀ U₀ (Kd.Cd * ε) Kd.B₆ B' +
        (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (δ ^ 3 + α * δ ^ 2) + K' ^ 4 * (η * δ) ^ 2) := by
  obtain ⟨ε₂, s₀, C₂, C₁, hε₂, hs₀, hC₂, hC₁, hgauge⟩ := hS.exists_abs_boxForm_gauge_sub_le hMc
  obtain ⟨ε₃, C₃, hε₃, hC₃, hlow⟩ := Label.IsSmallOld.exists_sq_norm_boxField_le (G := G) hG G.isClosed_mats hL3
  obtain ⟨ε₄, C₄, hε₄, hC₄, hav⟩ := Label.IsSmallOld.exists_norm_fieldAverage_sub_one_le_of_boxNbhd (G := G) hr hL3
  have hB₃ := K.B₃_pos
  have ha₁ := K.a₁v_pos
  have hCd' : 0 < Kd.Cd' := by linarith only [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hB₆ := Kd.B₆_nonneg
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  -- the thresholds
  obtain ⟨ε₀, hε₀, h₁, h₂, h₃, h₅, h₆, h₇⟩ : ∃ ε₀ > (0 : ℝ), 1 * ε₀ ≤ ε₂ ∧ Kd.Cd' * ε₀ ≤ K.a₁v ∧ 1 * ε₀ ≤ K.a₁v ∧ ((L : ℝ) ^ 2 * K.B₃) * ε₀ ≤ ε₃ ∧ 1 * ε₀ ≤ ε₄ ∧
      (1 + C₄) * ε₀ ≤ ε₃ := by
    obtain ⟨ε, h₀, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((eventually_mul_le_nhdsGT 1 hε₂).and ((eventually_mul_le_nhdsGT Kd.Cd' ha₁).and
      ((eventually_mul_le_nhdsGT 1 ha₁).and ((eventually_mul_le_nhdsGT ((L : ℝ) ^ 2 * K.B₃) hε₃).and
      ((eventually_mul_le_nhdsGT 1 hε₄).and (eventually_mul_le_nhdsGT (1 + C₄) hε₃))))))).exists
    exact ⟨ε, h₀, h⟩
  refine ⟨ε₀, s₀, C₃ * (1 + 4 * C₂ + ((1 + Kd.B₆) * (1 + C₄)) ^ 2), C₁, hε₀, hs₀, by positivity, hC₁, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε ε₁ hε₁ hεε₁ hεle W₀ U₀ hW₀ hU₀ B' δ hδ hδs hB' hW₁ α hα hNα hpl v η hη hηle hv R K' hK' hsides htree i hi b hb hih hbQ₁ hbQ₂
  have h1ε : ε₁ ≤ ε := (le_mul_of_one_le_left hε₁.le hC₁).trans hεε₁
  have hε : 0 < ε := hε₁.trans_le h1ε
  have hε₁le : ε₁ ≤ ε₀ := h1ε.trans hεle
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  -- the base has small plaquettes in the layers
  have hreg : SupportField.restrict _ U₀ ∈ regularFields (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG (K.B₃ * ε₁) :=
    H.minimalOrbit.mem_regularFields_of_isMinimal hε₁.le (hε₁le.trans (by linarith only [h₃, h𝔫.a₁v_eq])) hW₀ hU₀
  have hplaq : ∀ j ≤ C.k, ∀ p ∈ plaquettesIn (ℓ.componentSupport X ∩ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j), (plaqDev U₀ p : ℝ) ≤ K.B₃ * ε₁ * (C.spacing 0 / C.spacing j) ^ 2 := fun j hj p hp => by
    have h1 := plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG (by positivity) hreg U₀ hj (x := p.1) (ν := p.2.1) (ρ := p.2.2) (mem_plaquettesIn.1 hp).2
    rwa [SupportField.extend_restrict] at h1
  have hform := hgauge C hL 𝔫 h𝔫 n ℓ P X hX ε ε₁ hε₁ hεε₁ (hεle.trans (by linarith only [h₁])) W₀ U₀ hW₀ hU₀ B' δ hδ hδs hB' hW₁ α hα hNα hpl v
  -- the base in the gauge `v`
  have hbase : (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase 𝔫.cubeTest.hG (ℓ.componentSupport X) 𝔫.cubeTest.a₀v (W₀.gauge v) (U₀.gauge v) (Kd.Cd * ε) Kd.B₆ :=
    hS.isSupportBackgroundBase_of_isMinimal hMc h𝔫 h𝔫.eMc_eq.ge (by norm_num) (h𝔫.stageSupport hX hL P.depth) hε.le ((mul_le_mul_of_nonneg_left hεle hCd'.le).trans h₂)
      ((isRegularData_gauge_iff _ _ _ W₀ v ε).2 (hW₀.mono h1ε)) ((isMinimal_gauge_iff _ _ _ _ _ W₀ _ v).2 hU₀)
  have hhn := hX.oldOrder_add_one_lt
  have hLn : 0 < C.L ^ n := pow_pos C.L_pos n
  have hρ : 4 * C.L ^ n ≤ 7 * (C.M * C.R n * C.L ^ n) := by
    have h1 : 1 ≤ C.M * C.R n := Nat.mul_pos (Nat.one_le_pow _ _ C.L_pos) (Nat.one_le_pow _ _ C.L_pos)
    have h2 := Nat.mul_le_mul_right (C.L ^ n) h1
    omega
  have hnb : ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n), x ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n) := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := Label.mem_boxNbhd.1 hx
    exact Label.mem_boxNbhd.2 ⟨y, hy, by omega⟩
  have hQ : ∀ x, x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 2) → x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) := fun x hx h => hx (hX.boxQ_mono (Nat.le_succ _) h)
  -- the data of the base in the gauge `v` are near `1` on the bonds next to the box
  have hblocks := H.hasCollar.containsLayerBlocks H.two_mul_L_le
  have hdata : ∀ i (hi : i ≤ C.k), i ≤ n → ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (C.cells i hi).centre b.2 ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) →
      (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) → (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 2) →
      (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 2) → ‖(((W₀.gauge v) i b.1 b.2 : GLN) : Mat) - 1‖ ≤ (1 + C₄) * η := by
    intro i hi hin b hb hc₁ hc₂ hq₁ hq₂
    have hbΩ := (DomainSeq.mem_layerBonds _).1 hb
    -- the layer of the bond is at least `h + 2`
    have hhi : P.oldOrder n + 1 < i := by
      by_contra hlt
      exact hbΩ.2.1 ((hX.stageLocalSeq hL 𝔫 P.depth).Ω_anti (by omega : i + 1 ≤ P.oldOrder n + 2) (hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL 𝔫 hρ hc₁ (by omega) (by omega) hq₁))
    have hends : (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X i ∨ (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X i :=
      hbΩ.1.imp (hX.notMem_boxQ_of_mem_stageLocalSeq_Ω hL 𝔫 hρ hc₁ (by omega) hin) (hX.notMem_boxQ_of_mem_stageLocalSeq_Ω hL 𝔫 hρ hc₂ (by omega) hin)
    have hS₁ : (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X := hX.stageLocalSeq_Ω_one_subset hL 𝔫 P.depth ((hX.stageLocalSeq hL 𝔫 P.depth).Ω_anti (by omega : 1 ≤ P.oldOrder n + 2) (hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL 𝔫 hρ hc₁ (by omega) (by omega) hq₁))
    have hS₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X := hX.stageLocalSeq_Ω_one_subset hL 𝔫 P.depth ((hX.stageLocalSeq hL 𝔫 P.depth).Ω_anti (by omega : 1 ≤ P.oldOrder n + 2) (hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL 𝔫 hρ hc₂ (by omega) (by omega) hq₂))
    have h1 : W₀ i b.1 b.2 = fieldAverage C.toScales 𝔫.cubeTest.hr i hi U₀ b.1 b.2 := by
      have h2 := hU₀.1.2 i hi b hb hS₁ hS₂
      have h3 := hblocks.fieldAverage_extend_eq 𝔫.cubeTest.hr subset_rfl (SupportField.restrict _ U₀) W₀.background U₀ hb hS₁ hS₂
      rw [SupportField.extend_restrict] at h3
      exact h2.symm.trans h3
    have h2 : (W₀.gauge v) i b.1 b.2 = fieldAverage C.toScales 𝔫.cubeTest.hr i hi (U₀.gauge v) b.1 b.2 := by
      rw [fieldAverage_gauge, Data.gauge_apply_of_le _ _ hi]
      change _ * W₀ i b.1 b.2 * _ = _
      rw [h1]
      rfl
    rw [h2]
    refine (hav C rfl hL n ℓ P X hX (U₀.gauge v) η hη (hηle.trans (by linarith only [h₆])) hv i hi hhi hin b hc₁ hends).trans ?_
    linarith only [hη]
  have hconj : ∀ i (hi : i ≤ C.k), ∀ b, conjField v B' i b = Ad (v ((C.cells i hi).centre b.2) : GLN) (B' i b) := fun i hi b => dite_eq_left hi
  have hconjn : ∀ i (hi : i ≤ C.k), ∀ b, ‖conjField v B' i b‖ = ‖B' i b‖ := fun i hi b => by rw [hconj i hi b]; exact SmallPlaquettes.norm_Ad_unitary G (v _).2 _
  have key := hlow C rfl hL 𝔫 n ℓ P X hX ((h𝔫.stageSupport hX hL P.depth).isWide (by have := K.twentyOne_mul_le_R₂; have := K.one_lt_L; omega)) (W₀.gauge v) (U₀.gauge v) 𝔫.cubeTest.a₀v (Kd.Cd * ε) Kd.B₆
    hbase (mul_pos hCd hε) hB₆ (K.B₃ * ε₁) (by positivity) (by have := mul_le_mul_of_nonneg_left hε₁le (by positivity : 0 ≤ (C.L : ℝ) ^ 2 * K.B₃); linarith only [this, h₅])
    (fun j hj p hp => (plaqDev_gauge U₀ v p).symm ▸ hplaq j hj p hp) (P.oldOrder n + 2) (by omega) ((1 + C₄) * η) (by positivity) ((mul_le_mul_of_nonneg_left hηle (by positivity)).trans h₇)
    (fun μ x hx hx' hxq hxq' => (hv μ x (hnb x hx) (hnb _ hx') (hQ x hxq) (hQ _ hxq')).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hη (by linarith only [hC₄])) (by positivity)))
    hdata R K' hK' hsides (conjField v B') (fun i hi b hb => by rw [hconj i hi b]; exact GaugeGroup.Ad_mem_lie (v _).2 (hB' i hi b hb).1)
    (fun i hi b hb => norm_eq_zero.1 (by rw [hconjn i hi b, htree i hi b hb, norm_zero])) i hi b hb hih hbQ₁ hbQ₂
  rw [hconjn i hi b] at key
  refine key.trans ?_
  -- the sum of the errors
  have hrows : ‖hX.boxFieldRows hL 𝔫 (conjField v B')‖ ≤ δ := hX.norm_boxFieldRows_le hL 𝔫 hδ.le fun i hi b hb => (hconjn i hi b).trans_le (hB' i hi b hb).2
  set Q := hX.boxForm hL 𝔫 𝔫.cubeTest.hG W₀ U₀ (Kd.Cd * ε) Kd.B₆ B'
  set Q' := hX.boxForm hL 𝔫 𝔫.cubeTest.hG (W₀.gauge v) (U₀.gauge v) (Kd.Cd * ε) Kd.B₆ (conjField v B')
  set A : ℝ := (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth with hA
  have hA0 : 0 ≤ A := by positivity
  have hQ0 : 0 ≤ Q := sum_nonneg fun p _ => mul_nonneg Label.boxShellActionWeight_mem_Icc.1 (by positivity)
  have h8 : Q' ≤ Q + 4 * C₂ * (A * (δ ^ 3 + α * δ ^ 2)) := by
    have h9 := (abs_le.1 hform).1
    have h10 : 4 * (C₂ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (δ ^ 3 + α * δ ^ 2)) = 4 * C₂ * (A * (δ ^ 3 + α * δ ^ 2)) := by rw [hA]; ring
    linarith only [h9, h10]
  have h14 : ((1 + Kd.B₆) * ((1 + C₄) * η) * ‖hX.boxFieldRows hL 𝔫 (conjField v B')‖) ^ 2 ≤ ((1 + Kd.B₆) * (1 + C₄)) ^ 2 * (η * δ) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ ≤ (1 + Kd.B₆) * ((1 + C₄) * η) * δ := mul_le_mul_of_nonneg_left hrows (by positivity)
      _ = _ := by ring
  set E₁ := A * (δ ^ 3 + α * δ ^ 2) with hE₁
  set E₂ := (K' : ℝ) ^ 4 * (η * δ) ^ 2 with hE₂
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hE₂0 : 0 ≤ E₂ := by positivity
  set c₁ := 4 * C₂
  set c₂ := ((1 + Kd.B₆) * (1 + C₄)) ^ 2
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have h15 : Q' + (K' : ℝ) ^ 4 * ((1 + Kd.B₆) * ((1 + C₄) * η) * ‖hX.boxFieldRows hL 𝔫 (conjField v B')‖) ^ 2 ≤ (1 + c₁ + c₂) * (Q + E₁ + E₂) := by
    have h16 : (K' : ℝ) ^ 4 * ((1 + Kd.B₆) * ((1 + C₄) * η) * ‖hX.boxFieldRows hL 𝔫 (conjField v B')‖) ^ 2 ≤ c₂ * E₂ :=
      (mul_le_mul_of_nonneg_left h14 (by positivity)).trans_eq (by rw [hE₂]; ring)
    have h17 : 0 ≤ (c₁ + c₂) * Q := by positivity
    have h18 : 0 ≤ c₂ * E₁ := by positivity
    have h19 : 0 ≤ c₁ * E₂ := by positivity
    linarith only [h8, h16, h17, h18, h19, hE₁0, hE₂0]
  calc _ ≤ C₃ * K' ^ 4 * ((1 + c₁ + c₂) * (Q + E₁ + E₂)) := mul_le_mul_of_nonneg_left h15 (by positivity)
    _ = _ := by ring

end CoreLean.WilsonLoop
