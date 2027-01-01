module

public import CoreLean.WilsonLoop.Core.BoxActionCriticalLabel
public import CoreLean.WilsonLoop.Core.ChainLiftSource
public import CoreLean.WilsonLoop.Core.StageOuterCases
public import CoreLean.WilsonLoop.Core.ThirdOuterSurface

/-!
# The difference of the averages of the last stage and of the second configuration

Core, the proof of `prop:third-configuration`, "The second configuration on `Y₁^∼`" and cases (1), (2), for the last stage of a component `X`: there is one transformation `g`, equal to `1` beyond `5M_c a_h` of `𝒲₂`, such that on every bond of the layers of the outer part of the cut sequence localised
to `X` the average of `c^{(N)}_X` is `e^{iY}` times that of `c₂` transformed by `g`.  On `𝐁₀` the difference `Y` is of the size of `V₀ - 1` and `B'`, on the other bonds of the layer `n` it is `0`, next to `𝒲₂` it is that of `Label.AreSmallOld.exists_averages_surface`, and next to the complement of `X`, where only
a crude bound is needed, that of the regular data.

* `Label.AreSmallOld.exists_rows_stageConfig`: **the difference of the averages, bond by bond**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L}
  {X X₀ : Finset (C.pi n ℓ.ord_le).Idx} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **The points of the determining set next to `𝒲₂`** (Core, the proof of `prop:third-configuration`): an end within `5M_c a_h` of `𝒲₂` of a bond in `X₀ ∖ 𝒲₂` of a layer of the outer part of the cut sequence localised to `X₀` is its own block centre for the outer part localised to every `Y₂`, if the box of `X` lies in `X₀` with its distance. -/
theorem bc_outerSeqOn_eq_self (hX : X ∈ 𝒳) (hΛ : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, ∀ w ∉ (C.pi n ℓ.ord_le).unionSites X₀, 3 * (C.M * C.R n * C.L ^ n) ≤ dinf z w) {Y₂ : Finset (Site C.size)} (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi) {y : Site (C.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1)
    (hyX : (C.cells i hi).centre y ∈ (C.pi n ℓ.ord_le).unionSites X) (hyn : (C.cells i hi).centre y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) :
    bc (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).toDomSeq ((C.cells i hi).centre y) = (C.cells i hi).centre y := by
  obtain ⟨z, hz⟩ : ∃ z, z = (C.cells i hi).centre y := ⟨_, rfl⟩
  have hnot : z ∉ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω (i + 1) := by
    obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
    rcases hy with rfl | rfl
    exacts [hz ▸ h₁, hz ▸ h₂]
  rw [← hz] at hyX hyn ⊢
  refine bc_eq_self_of_inLat _ (inLat_of_le (DomainSeq.sc_le_of_notMem fun h ↦ hnot ?_) (hz ▸ CubeGrid.inLat_centre (C.cells_side i hi) y))
  obtain ⟨hcut, hm⟩ : _ ∧ z ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ Y₂ n (i + 1) := mem_inter.1 h
  have hin : i + 1 ≤ n := by
    by_contra h'
    rw [minimalΩ_of_lt (not_le.1 h')] at hm
    exact notMem_empty z hm
  have h₃ : z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hyX).1 (h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL 𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 9)) hyn))
  refine mem_inter.2 ⟨hcut, ?_⟩
  change z ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X₀) n (i + 1)
  rw [minimalΩ_of_le hin]
  have hbox := (h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox h₃
  exact C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (fun w hw ↦ by have := hΛ z hbox w (mem_compl.1 hw); omega) hin

/-- **The difference of the averages, bond by bond** (Core, the proof of `prop:third-configuration`): let `M₁` and `M₂` be the averages of `c^{(N)}_X` and of `c₂`, equal to the data of the last stage and of the second link on the bonds of their layers in `X₀ ∖ 𝒲₂`, for a part `X₀` of `X` which contains the box with its distance.  Let `V₀` be a move of `1` by at most `ϑ` and
`B'` at most `δ` on `𝐁₀`, with the reference field `V₀` on the layer `n`.  Within `5M_c a_h` of `𝒲₂` let `g_s = e^{iλ}`, `‖λ‖ ≤ λ₀`, on the points of the determining set of the second link, and let the averages differ on the bonds of the layers `i < h` by at most `σ_i` after the transformation `g_s`.  Next to the
complement of `X₀` let the averages differ by at most `t`.  Then there are one `g`, equal to `1` beyond `5M_c a_h` of `𝒲₂`, and `Y` with values in `𝔤^c` such that `M₁ = e^{iY}M₂^{g ∘ c'}` on all bonds of the layers in `X₀ ∖ 𝒲₂`, with the bounds of the five kinds of bonds. -/
theorem exists_rows_stageConfig (hG : G.LieInput) (hX : X ∈ 𝒳) (hX₀ : X₀ ⊆ X) (hΛ : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, ∀ w ∉ (C.pi n ℓ.ord_le).unionSites X₀, 3 * (C.M * C.R n * C.L ^ n) ≤ dinf z w) {Y₂ : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).unionSites X₀ ⊆ Y₂) {M₁ M₂ W₀ V₀ F : ComplexData N C.toScales} {U U₂ : Config N C.size} {H₂ : Form1 N C.size} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    {ϑ δ : ∀ i, Fin 4 × Site (C.cellNum i) → ℝ} {gs : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {l₀ t : ℝ} {σ : ℕ → ℝ} :
    letI D' := h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀); letI W' := (C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)
    letI near := siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))
    -- the averages are the data
    (∀ i (hi : i ≤ C.k), ∀ b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, b ∈ C.bondsWithin i hi W' → M₁ i b.1 b.2 = (h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n) V₀ B' F i b.1 b.2) →
    (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi, b ∈ C.bondsWithin i hi W' → M₂ i b.1 b.2 = outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P.toOperationParams 𝒳 W₀ U) H₂ U₂ i b.1 b.2) →
    -- the fields on `𝐁₀`
    (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, (i < n → G.IsMoveOn {b} 1 (ϑ i b) (V₀ i)) ∧ (i = n → W₀ i b.1 b.2 = V₀ i b.1 b.2) ∧ 0 ≤ ϑ i b ∧ B' i b ∈ G.lieC ∧ ‖B' i b‖ ≤ δ i b ∧ ϑ i b + δ i b ≤ 1 / 48) → 0 ≤ l₀ → l₀ ≤ 1 / 128 →
    -- next to `𝒲₂`
    (∀ z ∈ W', z ∈ near → bc (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).toDomSeq z = z → ∃ l ∈ G.lieC, ‖l‖ ≤ l₀ ∧ gs z = expU (Complex.I • l)) →
    (∀ i (hi : i ≤ C.k), i < P.oldOrder n → ∀ b ∈ D'.layerBonds i hi ∩ C.bondsWithin i hi W', b ∈ C.bondsWithin i hi near → ∃ Y ∈ G.lieC, ‖Y‖ ≤ σ i ∧ M₁ i b.1 b.2 = expU (Complex.I • Y) * (M₂ i).gauge (fun y ↦ gs ((C.cells i hi).centre y)) b.1 b.2) →
    -- next to the complement of `X₀`
    (∀ i (hi : i ≤ C.k), ∀ b ∈ D'.layerBonds i hi ∩ C.bondsWithin i hi W', (∃ y ∉ (C.pi n ℓ.ord_le).unionSites X₀, 2 * dinf ((C.cells i hi).centre b.2) y < C.M * C.R n * C.L ^ n ∨ 2 * dinf ((C.cells i hi).centre (b.2 + unit _ b.1)) y < C.M * C.R n * C.L ^ n) →
      ∃ Y ∈ G.lieC, ‖Y‖ ≤ t ∧ M₁ i b.1 b.2 = expU (Complex.I • Y) * M₂ i b.1 b.2) →
    ∃ (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Y : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ), (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ l₀ ∧ g x = expU (Complex.I • l)) ∧ (∀ x ∉ near, g x = 1) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ D'.layerBonds i hi ∩ C.bondsWithin i hi W', Y i b ∈ G.lieC ∧ M₁ i b.1 b.2 = expU (Complex.I • Y i b) * M₂.gauge (D'.cellGauge g) i b.1 b.2 ∧
        (b ∈ (h𝒳 X hX).boxBonds hL i hi ∧ i < n ∧ ‖Y i b‖ ≤ 5 * (ϑ i b + δ i b) + (if i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi near then 6 * l₀ else 0) ∨ b ∈ (h𝒳 X hX).boxBonds hL i hi ∧ i = n ∧ ‖Y i b‖ ≤ δ i b ∨ i = n ∧ Y i b = 0 ∨
          i < P.oldOrder n ∧ b ∈ C.bondsWithin i hi near ∧ ‖Y i b‖ ≤ σ i ∨
          (∃ y ∉ (C.pi n ℓ.ord_le).unionSites X₀, 2 * dinf ((C.cells i hi).centre b.2) y < C.M * C.R n * C.L ^ n ∨ 2 * dinf ((C.cells i hi).centre (b.2 + unit _ b.1)) y < C.M * C.R n * C.L ^ n) ∧ ‖Y i b‖ ≤ t) := by
  intro hM₁ hM₂ hbox hl₀ hl₀' hgs hsurf hfar
  classical
  obtain ⟨near, hnear⟩ : ∃ near, near = siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' = (C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) := ⟨_, rfl⟩
  rw [← hnear, ← hW'] at hgs hsurf
  rw [← hW'] at hM₁ hM₂ hfar ⊢
  rw [← hnear]
  have hX' := h𝒳 X hX
  have hhn := hX'.oldOrder_lt
  have hWX : W' ⊆ (C.pi n ℓ.ord_le).unionSites X₀ := hW' ▸ inter_subset_left
  have hWX' : W' ⊆ (C.pi n ℓ.ord_le).unionSites X := hWX.trans (CubeGrid.unionSites_mono hX₀)
  have hWO' : W' ⊆ (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 := fun x hx ↦ mem_inter.2 ⟨hWX' hx, (mem_inter.1 (mem_inter.1 (hW' ▸ hx)).2).1⟩
  have hWO : W' ⊆ (C.pi n ℓ.ord_le).unionSites X₀ ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 := hW' ▸ inter_subset_inter_left inter_subset_left
  -- the transformation
  obtain ⟨g, hg⟩ : ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ x, g x = if x ∈ W' ∧ x ∈ near ∧ bc (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).toDomSeq x = x then gs x else 1 := ⟨_, fun _ ↦ rfl⟩
  have hg₁ (x) : ∃ l ∈ G.lieC, ‖l‖ ≤ l₀ ∧ g x = expU (Complex.I • l) := by
    rw [hg]
    split_ifs with h
    · exact hgs x h.1 h.2.1 h.2.2
    · exact ⟨0, (G.lieCSubmodule hG).zero_mem, by rwa [norm_zero], by rw [smul_zero, expU_zero]⟩
  have hg₂ {x} (h : x ∉ near) : g x = 1 := by rw [hg, ite_eq_right fun h' ↦ h h'.2.1]
  -- the transformation at the ends of the bonds
  have hcell {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi) : M₂.gauge ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).cellGauge g) i b.1 b.2 =
      g ((C.cells i hi).centre b.2) * M₂ i b.1 b.2 * (g ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
    obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
    have hbc {y} (h : (C.cells i hi).centre y ∉ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω (i + 1)) : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).cellGauge g ((C.cells i hi).centre y) = g ((C.cells i hi).centre y) :=
      congrArg g (bc_eq_self_of_inLat _ (inLat_of_le (DomainSeq.sc_le_of_notMem h) (CubeGrid.inLat_centre (C.cells_side i hi) y)))
    rw [ComplexData.gauge_apply_of_le _ _ hi]
    exact congrArg₂ (fun u v : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ u * M₂ i b.1 b.2 * v⁻¹) (hbc h₁) (hbc h₂)
  -- the pointwise statement
  obtain ⟨Q, hQ⟩ : ∃ Q : ∀ i, i ≤ C.k → Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ → Prop, ∀ i hi b Y, Q i hi b Y ↔
      Y ∈ G.lieC ∧ M₁ i b.1 b.2 = expU (Complex.I • Y) * M₂.gauge ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).cellGauge g) i b.1 b.2 ∧
        (b ∈ (h𝒳 X hX).boxBonds hL i hi ∧ i < n ∧ ‖Y‖ ≤ 5 * (ϑ i b + δ i b) + (if i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi near then 6 * l₀ else 0) ∨ b ∈ (h𝒳 X hX).boxBonds hL i hi ∧ i = n ∧ ‖Y‖ ≤ δ i b ∨ i = n ∧ Y = 0 ∨
          i < P.oldOrder n ∧ b ∈ C.bondsWithin i hi near ∧ ‖Y‖ ≤ σ i ∨
          (∃ y ∉ (C.pi n ℓ.ord_le).unionSites X₀, 2 * dinf ((C.cells i hi).centre b.2) y < C.M * C.R n * C.L ^ n ∨ 2 * dinf ((C.cells i hi).centre (b.2 + unit _ b.1)) y < C.M * C.R n * C.L ^ n) ∧ ‖Y‖ ≤ t) := ⟨_, fun _ _ _ _ ↦ Iff.rfl⟩
  have key (i) (b : Fin 4 × Site (C.cellNum i)) : ∃ Y : Matrix (Fin N) (Fin N) ℂ, ∀ hi : i ≤ C.k, b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi ∩ C.bondsWithin i hi W' → Q i hi b Y := by
    by_cases hS : ∃ hi : i ≤ C.k, b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi ∩ C.bondsWithin i hi W'
    swap
    · exact ⟨0, fun hi h ↦ absurd ⟨hi, h⟩ hS⟩
    obtain ⟨hi, hbS⟩ := hS
    suffices h : ∃ Y : Matrix (Fin N) (Fin N) ℂ, Q i hi b Y from h.imp fun Y h _ _ ↦ h
    simp only [hQ]
    obtain ⟨hb, hbW⟩ := mem_inter.1 hbS
    obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hbX := Scales.bondsWithin_mono hWX' hbW
    have hbO := Scales.bondsWithin_mono hWO hbW
    have hbO' := Scales.bondsWithin_mono hWO' hbW
    have hlen : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ i := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    have hlen' : dinf ((C.cells i hi).centre (b.2 + unit _ b.1)) ((C.cells i hi).centre b.2) ≤ C.L ^ i := (dinf_comm _ _).trans_le hlen
    rw [hcell hb]
    rcases layerBonds_outerSeqOn_cases hX hX₀ hb hbO with hkeep | ⟨hih, hnr⟩ | hout
    · -- the bond keeps its layer
      obtain ⟨hout, hY₂, hst⟩ := mem_layerBonds_outerSeq_of_stageSeq hX hX₀ hb hkeep hbX
      have e₁ := hM₁ i hi b hst hbW
      have e₂ := hM₂ i hi b (hY₂ Y₂ hY) hbW
      -- above the scale `h` the transformation is `1`
      have hone (hih : P.oldOrder n < i) : g ((C.cells i hi).centre b.2) = 1 ∧ g ((C.cells i hi).centre (b.2 + unit _ b.1)) = 1 := by
        have h {x} (hx : x ∈ C.bondCells hi b) : x ∉ near := fun h' ↦ h𝒳.notMem_siteNbhd_of_mem_bondCells_of_oldOrder_lt hL _ _ hout hih hx (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 9)) (hnear ▸ h'))
        exact ⟨hg₂ (h (C.centre_mem_bondCells_left hi b)), hg₂ (h (C.centre_mem_bondCells_right hi b))⟩
      rcases lastStageData_of_mem_layerBonds (W₀ := W₀) (V₀ := V₀) (F := F) (U := U) (U₂ := U₂) (H₂ := H₂) (B' := B') hX hX₀ hb hkeep hbO' with ⟨hB, d₁, ⟨hin, d₂⟩ | ⟨hin, d₂⟩⟩ | ⟨hin, -, d₁, d₂⟩
      · -- `𝐁₀` below the layer `n`
        obtain ⟨hV₀, -, hϑ, hBl, hBn, hsm⟩ := hbox i hi b hB
        have hm : G.IsMoveOn {b} (V₀ i) (δ i b) fun μ y ↦ expU (Complex.I • B' i (μ, y)) * V₀ i μ y := fun d hd ↦ by
          rw [mem_singleton.1 hd]
          exact ⟨B' i b, hBl, hBn, rfl⟩
        obtain ⟨Y₀, hY₀, hY₀n, e⟩ := (hV₀ hin).trans hG hm (by linarith) b (mem_singleton_self b)
        have e' : M₁ i b.1 b.2 = expU (Complex.I • Y₀) := (e₁.trans d₁).trans (e.trans (mul_one _))
        by_cases hnb : i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi near
        · obtain ⟨l₁, hl₁, hn₁, eg₁⟩ := hg₁ ((C.cells i hi).centre b.2)
          obtain ⟨l₂, hl₂, hn₂, eg₂⟩ := hg₁ ((C.cells i hi).centre (b.2 + unit _ b.1))
          obtain ⟨Y, hYl, hYn, eY⟩ := G.exists_expU_eq_of_gauge hG hY₀ hl₁ hl₂ (by linarith)
          refine ⟨Y, hYl, ?_, .inl ⟨hB, hin, ?_⟩⟩
          · rw [e', e₂, d₂, eg₁, eg₂, eY]
          · rw [ite_eq_left hnb]
            linarith [norm_nonneg (B' i b)]
        · have hgi : g ((C.cells i hi).centre b.2) = 1 ∧ g ((C.cells i hi).centre (b.2 + unit _ b.1)) = 1 := by
            rcases (hX'.oldOrder_le_of_mem_boxBonds hL hB).eq_or_lt with h | h
            · exact ⟨hg₂ fun h' ↦ hnb ⟨h.symm, Scales.mem_bondsMeeting.2 (.inl h')⟩, hg₂ fun h' ↦ hnb ⟨h.symm, Scales.mem_bondsMeeting.2 (.inr h')⟩⟩
            · exact hone h
          refine ⟨Y₀, hY₀, ?_, .inl ⟨hB, hin, ?_⟩⟩
          · rw [e', e₂, d₂, hgi.1, hgi.2, inv_one, mul_one, mul_one, mul_one]
          · rw [ite_eq_right hnb]
            linarith [norm_nonneg (B' i b)]
      · -- `𝐁₀` on the layer `n`
        obtain ⟨-, hW₀, -, hBl, hBn, -⟩ := hbox i hi b hB
        obtain ⟨h₁, h₂⟩ := hone (by omega)
        exact ⟨B' i b, hBl, by rw [e₁, d₁, e₂, d₂, hW₀ hin, h₁, h₂, inv_one, mul_one, one_mul], .inr (.inl ⟨hB, hin, hBn⟩)⟩
      · -- the other bonds of the layer `n`
        obtain ⟨h₁, h₂⟩ := hone (by omega)
        exact ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [e₁, d₁, e₂, d₂, h₁, h₂, inv_one, mul_one, one_mul, smul_zero, expU_zero, one_mul], .inr (.inr (.inl ⟨hin, rfl⟩))⟩
    · -- next to `𝒲₂`
      have hpow : C.L ^ i ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n := (Nat.pow_le_pow_right C.L_pos hih.le).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))
      have hnw : b ∈ C.bondsWithin i hi near := by
        have h₅ {x y : Site C.size} (hx : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (4 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) (hxy : dinf y x ≤ C.L ^ i) : y ∈ near := by
          obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
          have := dinf_triangle y x w
          exact hnear ▸ mem_siteNbhd.2 ⟨w, hw, by omega⟩
        rcases Scales.mem_bondsMeeting.1 hnr with h | h
        · exact Scales.mem_bondsWithin.2 ⟨h₅ h (by rw [dinf_self]; omega), h₅ h hlen'⟩
        · exact Scales.mem_bondsWithin.2 ⟨h₅ h hlen, h₅ h (by rw [dinf_self]; omega)⟩
      obtain ⟨hn₁, hn₂⟩ := Scales.mem_bondsWithin.1 hnw
      obtain ⟨Y, hYl, hYn, e⟩ := hsurf i hi hih b hbS hnw
      have q₁ : g ((C.cells i hi).centre b.2) = gs ((C.cells i hi).centre b.2) := by
        rw [hg, ite_eq_left ⟨hw₁, hn₁, bc_outerSeqOn_eq_self hX hΛ hb (.inl rfl) (hWX' hw₁) (hnear ▸ hn₁)⟩]
      have q₂ : g ((C.cells i hi).centre (b.2 + unit _ b.1)) = gs ((C.cells i hi).centre (b.2 + unit _ b.1)) := by
        rw [hg, ite_eq_left ⟨hw₂, hn₂, bc_outerSeqOn_eq_self hX hΛ hb (.inr rfl) (hWX' hw₂) (hnear ▸ hn₂)⟩]
      exact ⟨Y, hYl, by rw [q₁, q₂]; exact e, .inr (.inr (.inr (.inl ⟨hih, hnw, hYn⟩)))⟩
    · -- next to the complement of `X₀`
      obtain ⟨Y, hYl, hYn, e⟩ := hfar i hi b hbS hout
      have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) n.lt_succ_self) hb
      have hpow : C.L ^ i ≤ C.M * C.R n * C.L ^ n := (Nat.pow_le_pow_right C.L_pos hin).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
      have hno {z : Site C.size} (hz : z ∈ W') (hz' : ∀ y, 2 * dinf ((C.cells i hi).centre b.2) y < C.M * C.R n * C.L ^ n ∨ 2 * dinf ((C.cells i hi).centre (b.2 + unit _ b.1)) y < C.M * C.R n * C.L ^ n → dinf z y ≤ C.L ^ i + C.M * C.R n * C.L ^ n) : z ∉ near := fun h ↦ by
        obtain ⟨y, hy, hd⟩ := hout
        have h₃ : z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (hWX' hz)).1 (h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL 𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 9)) (hnear ▸ h)))
        have h₁ := hΛ z (hX'.oldNbhd_oldOrder_three_subset_treatedBox h₃) y hy
        have h₂ := hz' y hd
        omega
      have h₁ := hg₂ (hno hw₁ fun y hy ↦ by
        have := dinf_triangle ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) y
        omega)
      have h₂ := hg₂ (hno hw₂ fun y hy ↦ by
        have := dinf_triangle ((C.cells i hi).centre (b.2 + unit _ b.1)) ((C.cells i hi).centre b.2) y
        omega)
      exact ⟨Y, hYl, by rw [h₁, h₂, inv_one, mul_one, one_mul]; exact e, .inr (.inr (.inr (.inr ⟨hout, hYn⟩)))⟩
  choose Y hYs using key
  exact ⟨g, Y, hg₁, fun x hx ↦ hg₂ hx, fun i hi b hb ↦ (hQ i hi b _).1 (hYs i b hi hb)⟩

end CoreLean.WilsonLoop.Label.AreSmallOld

end
