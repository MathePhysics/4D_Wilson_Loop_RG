module

public import CoreLean.WilsonLoop.Core.ChainOuterBound
public import CoreLean.WilsonLoop.Core.ChainSecondSource
public import CoreLean.WilsonLoop.Core.LinkCharts
public import CoreLean.WilsonLoop.Core.SecondPairEntry

/-!
# The data of the second link in charts over the gauge field of the centre

Core, `def:chain-pair`(iv), the proof of `prop:second-configuration` ("The form of the data"), and `lem:third-exists`: the data of the second link at a pair near the centre are, on every bond, the average of a configuration with a chart over the gauge field `U` of the centre, in a gauge which depends
only on the transformations of the boxes. So the data at two such pairs are moves of one another.

## Main statements

* `Label.AreSmallOld.exists_isBaseStepChart_secondLink`: the charts of the data at one pair.
* `Label.AreSmallOld.exists_isMoveOn_secondLink`: the data at a pair are moves of the regular data of the link.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

/-- **The data of the second link in charts** (Core, `prop:second-configuration`, "The form of the data"): there are `c > 0` and `K ≥ 1`, depending on `G` and `L` only. Let the first configuration `c₃ = (e^{ia₀𝔶₃}W₀)^{k₃}` and the boxes be as in `IsFirstFrame` and `IsSecondFrame`, let the form of the link be at most
`s`, and let the constants of the frames be at most `s ≤ c`. Then at every bond of the localised sequence in `Y₂ ∩ 𝒴 ∩ W⁺`:

* on the inner bonds the datum is `1` for all pairs, or it is the average of a configuration with a chart of the size `s` over `U` in the gauge `q`;
* on the outer bonds `c₃` and its gauged move have charts of the size `Ks` over `U` in the gauge `q₃`.

The gauges `q` and `q₃` depend on the transformations `h₀` and `v` of the boxes only. -/
theorem exists_isBaseStepChart_secondLink (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
      (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) {T : Finset (Site C.size)} {α : ℝ}, 1 ≤ 𝔫.toBoundaryParams.eMc → Cubes.IsUnionOfComponents 𝒳 Y₂ →
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆ (C.pi n ℓ.ord_le).unionSites Y → T ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) → T ⊆ ℓ.chainOuterRegion P.toOperationParams 𝒳 → outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].IsBlockUnion T →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).ContainsLayerBlocks T → 0 ≤ α → outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].PlaqDevLE T α Z.base →
      ∃ q q₃ : Site C.size → G.carrier, ∀ {C₂₈ τ₀ ς δ τ s : ℝ} {B : FlowBase N C.toScales} {y₃ 𝔞 : Form1 N C.size} {k₃ u₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {θ : Site C.size → ℝ} {c₃ : Config N C.size} {A : ℓ.ChainArguments N},
        h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z C₂₈ τ₀ ς B h₀ y₃ k₃ → h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ ((C.pi n ℓ.ord_le).unionSites Y) (expMul (C.spacing 0 : ℂ) y₃ B.config) c₃ A.config A.boxField A.cutReference θ u₀ k₃ v 𝔞 τ δ →
        (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳), ‖(B.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ς) → (∀ b ∈ bondsIn T, A.form₂ b.1 b.2 ∈ G.lieC ∧ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].spacingAt b.2 * ‖A.form₂ b.1 b.2‖ ≤ s) →
        0 ≤ C₂₈ → 0 ≤ ς → 0 ≤ δ → α ≤ s → C.L * (C₂₈ * (τ₀ + ς)) ≤ s → 2 * (C₂₈ * (ς + ς)) ≤ s → 2 * δ ≤ s → s ≤ c →
        ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi ∩ C.bondsWithin i hi T,
          (b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi → b ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi ∨ ∃ W : Config N C.size, IsBaseStepChart (S := C.toScales) hi b Z.base q W s ∧ C.complexAverage i hi W b.1 b.2 = ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config i b.1 b.2) ∧
          (b ∉ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi → IsBaseStepChart (S := C.toScales) hi b Z.base q₃ c₃ (K * s) ∧ IsBaseStepChart (S := C.toScales) hi b Z.base q₃ (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].gaugedMove A.form₂ c₃) (K * s)) := by
  obtain ⟨c₁, K, hc₁, hK, Hch⟩ := exists_isBaseStepChart_of_isComplexMoveOn hG L
  obtain ⟨r₀, hr₀, hexp⟩ := G.exists_lieC_eq_expU_of_near
  refine ⟨min c₁ (min r₀ (1 / 4)), K, by positivity, hK, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Z h₀ v T α he hYu hYY hTY hTO hTb hTc hα hU
  classical
  -- the two gauges
  obtain ⟨q₃, hq₃⟩ : ∃ q₃ : Site C.size → G.carrier, ∀ x, (q₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = ℓ.glueTransform 𝒳 (fun X y ↦ (h₀ X y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq x) :=
    ⟨fun x ↦ ⟨_, h𝒳.glueTransform_mem (h₀ := h₀) _⟩, fun _ ↦ rfl⟩
  obtain ⟨q, hq₁, hq₂⟩ : ∃ q : Site C.size → G.carrier, (∀ x ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳, v x ∈ G.carrier → (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = v x) ∧ ∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳, q x = q₃ x := by
    refine ⟨fun x ↦ if h : x ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∧ v x ∈ G.carrier then ⟨v x, h.2⟩ else q₃ x, fun x hx hv ↦ ?_, fun x hx ↦ ?_⟩
    · beta_reduce
      rw [dite_eq_left (show x ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∧ v x ∈ G.carrier from ⟨hx, hv⟩)]
    · beta_reduce
      rw [dite_eq_right (show ¬(x ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∧ v x ∈ G.carrier) from fun h ↦ hx h.1)]
  refine ⟨q, q₃, ?_⟩
  intro C₂₈ τ₀ ς δ τ s B y₃ 𝔞 k₃ u₀ θ c₃ A Fr F hγ hH hC hς hδ hαs hs₁ hs₂ hs₃ hsc i hi b hb
  have hs : 0 ≤ s := hα.trans hαs
  have hsc₁ : s ≤ c₁ := hsc.trans (min_le_left _ _)
  have hsr : s ≤ r₀ := hsc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : s ≤ 1 / 4 := hsc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLpos : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := by
    have : C.L ^ 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc := Nat.pow_le_pow_right C.L_pos he
    rw [pow_one] at this
    omega
  have hYY' : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hYY
  obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
  obtain ⟨he₁, he₂⟩ := Scales.mem_bondsWithin.1 hb₂
  have hcells : C.bondCells hi b ⊆ T := hTc i hi b hb₁ he₁ he₂
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb₁
  have hend {y} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) : (C.cells i hi).centre y ∈ T := by
    rcases hy with rfl | rfl
    exacts [he₁, he₂]
  have hends {y} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) {Λ : Finset (Site C.size)} (h : (C.cells i hi).centre y ∈ Λ) : b ∈ C.bondsMeeting i hi Λ := by
    refine Scales.mem_bondsMeeting.2 ?_
    rcases hy with rfl | rfl
    exacts [.inl h, .inr h]
  -- the transformation of the first link
  have hk (x) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) : ∃ w ∈ G.complexified, ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C₂₈ * (ς + ς) ∧ k₃ x = w * (q₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    rw [hq₃ x]
    exact Fr.gauge_eq x hx ς (hγ x (inter_subset_inter_right hYY' hx)) (by linarith only [hs₂, hs4, mul_nonneg hC (add_nonneg hς hς)])
  have hCς : 0 ≤ C₂₈ * (ς + ς) := mul_nonneg hC (add_nonneg hς hς)
  have hk' (x) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) : ∃ l ∈ G.lieC, ‖l‖ ≤ s ∧ k₃ x = expU (Complex.I • l) * (q₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    obtain ⟨w, hw, hwn, e⟩ := hk x hx
    obtain ⟨l, hl, hln, e'⟩ := hexp hCς (by linarith only [hs₂, hsr, hCς]) (Subgroup.mem_sup_left hw) hwn
    exact ⟨l, hl, hln.trans hs₂, by rw [e, e']⟩
  -- the form of the first configuration over the gauge field of the centre
  obtain ⟨F₀, hF₀, hF₁⟩ := Fr.exists_form_base hYY'
  have hmeet : b ∈ C.bondsMeeting i hi (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i) := Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb₁).1)
  have hspac (x : Site C.size) : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].spacingAt x ≤ (h𝒳.chainNewSeq hL).spacingAt x :=
    DomainSeq.spacingAt_le_of_Ω_subset (h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le) x
  have hF₂ (d) (hd : d ∈ bondsIn T) : F₀ d.1 d.2 ∈ G.lieC ∧ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].spacingAt d.2 * ‖F₀ d.1 d.2‖ ≤ C₂₈ * (τ₀ + ς) := by
    obtain ⟨h₁, h₂⟩ := hF₁ d (bondsIn_mono hTY hd)
    exact ⟨h₁, (mul_le_mul_of_nonneg_right (hspac d.2) (norm_nonneg _)).trans h₂⟩
  constructor
  · -- the inner bonds
    intro hbD
    by_cases htr : b ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi
    · exact .inl htr
    refine .inr ⟨(expMul (C.spacing 0 : ℂ) y₃ B.config).gauge fun x ↦ u₀ x * k₃ x, ⟨F₀, fun x ↦ u₀ x * k₃ x, fun d hd ↦ ?_, fun d hd ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
    · rw [Config.gauge, Config.gauge, hF₀ d (bondsIn_mono (hcells.trans hTY) hd)]
    · obtain ⟨h₁, h₂⟩ := hF₂ d (bondsIn_mono hcells hd)
      refine ⟨h₁, le_trans ?_ hs₁⟩
      have h₃ := mul_le_mul_of_nonneg_right (DomainSeq.spacing_le_mul_spacingAt_of_mem_bondCells _ hRM hi hmeet (mem_bondsIn.1 hd).1) (norm_nonneg (F₀ d.1 d.2))
      rw [mul_assoc] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_left h₂ (by linarith only [hLpos]))
    · -- the transformation at the two ends
      have hyT := hend hy
      by_cases hbox : (C.cells i hi).centre y ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳
      · obtain rfl : i = n := (h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔫.toBoundaryParams hL hbD (Scales.bondsWithin_mono hTO hb₂) (hends hy hbox)).resolve_right fun h ↦ htr h.2.1
        obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 hbox
        have hXY : X ⊆ Y₂ := hYu.subset_of_mem_unionSites hX ((h𝒳 X hX).treatedBox_subset_unionSites hxX) (mem_inter.1 (hTY hyT)).1
        have hbf := F.isFirstConfigInBox X hX hXY
        obtain ⟨h₁, h₂⟩ := hbf.close y (CubeGrid.mem_pointsIn.2 hxX)
        obtain ⟨l, hl, hln, e⟩ := hexp hδ (by linarith only [hs₃, hsr, hδ]) h₁ h₂
        refine ⟨l, hl, hln.trans hs₃, ?_⟩
        rw [hq₁ _ hbox (hbf.gauge_mem _ hxX), ← e, inv_mul_cancel_right]
      · obtain ⟨l, hl, hln, e⟩ := hk' _ (hTY hyT)
        refine ⟨l, hl, hln, ?_⟩
        beta_reduce
        rw [hq₂ _ hbox, F.frame_eq_one _ (mem_inter.1 (hTY hyT)).1 hbox, one_mul, e]
    · -- the datum is the average
      have hbZ : i = n ∨ b ∉ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳) := by
        by_contra! h
        refine htr (mem_chainCutTrivialBonds.2 ⟨lt_of_le_of_ne hin h.1, h.2, fun h' ↦ ?_⟩)
        have hno {x} (hx : x ∈ T) (hx' : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 1) : False := mem_compl.1 (hTO hx) (chainNbhd_mono (by norm_num) hx')
        exact (Scales.mem_bondsMeeting.1 h').elim (hno he₁) (hno he₂)
      rw [Scales.complexAverage_gauge, F.pairCutData_eq hYY hbD (Scales.bondsWithin_mono hTO hb₂) (Scales.bondsWithin_mono hTY hb₂) hbZ]
      rfl
  · -- the outer bonds
    intro hbD
    have hΩ : C.bondCells hi b ⊆ T ∩ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i := by
      refine subset_inter hcells ?_
      obtain ⟨-, y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds (h𝒳.chainOuterSeq_Ω_succ (hL := hL) (hM₁ := 𝔫.toBoundaryParams.M₁_le) (heMc := 𝔫.toBoundaryParams.eMc_add_two_le)) hb₁ hbD
      exact DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting hRM hi (Nat.le_succ i) (hends hy hyΩ)
    refine Hch (S := C.toScales) hCL ((by norm_num : 11 ≤ 28).trans hL) C.two_le_mT outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] hRM hi b (T := T) (U := Z.base) (A := F₀) (H := A.form₂) (k := k₃) (W := c₃) (q := q₃) hs hsc₁ hTb hΩ (fun j hj ↦ ?_) fun y hy ↦ hk' _ (hTY (hend hy))
    have hTj : T ∩ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j ⊆ T := inter_subset_left
    have hsj {x} (hx : x ∈ T ∩ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j) : C.spacing j ≤ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].spacingAt x :=
      C.toScales.spacing_monotone ((DomainSeq.toDomSeq _).mem_iff x _ |>.1 (DomainSeq.mem_toDomSeq_Ω _ |>.2 (mem_inter.1 hx).2))
    have hsle : C₂₈ * (τ₀ + ς) ≤ s := by
      rcases le_total 0 (C₂₈ * (τ₀ + ς)) with h | h
      exacts [(le_mul_of_one_le_left h hLpos).trans hs₁, h.trans hs]
    refine ⟨fun p hp ↦ (hU j hj p hp).trans (mul_le_mul_of_nonneg_right hαs (sq_nonneg _)), fun d hd ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_, fun x hx ↦ ?_, fun x hx X ↦ ?_⟩
    · have hdY := bondsIn_mono (hTj.trans hTY) hd
      rw [F.config_eq d hdY, Config.gauge, Config.gauge, hF₀ d hdY]
      simp only [expMul, moveC, Pi.smul_apply, smul_smul]
    · obtain ⟨h₁, h₂⟩ := hF₂ d (bondsIn_mono hTj hd)
      exact ⟨h₁, ((mul_le_mul_of_nonneg_right (hsj (mem_bondsIn.1 hd).1) (norm_nonneg _)).trans h₂).trans hsle⟩
    · obtain ⟨h₁, h₂⟩ := hH d (bondsIn_mono hTj hd)
      exact ⟨h₁, (mul_le_mul_of_nonneg_right (hsj (mem_bondsIn.1 hd).1) (norm_nonneg _)).trans h₂⟩
    · obtain ⟨w, hw, -, e⟩ := hk x (hTY (hTj hx))
      rw [e]
      exact mul_mem (Subgroup.mem_sup_left hw) (Subgroup.mem_sup_right (q₃ x).2)
    · obtain ⟨w, hw, hwn, e⟩ := hk x (hTY (hTj hx))
      rw [e]
      exact norm_Ad_mul_le_two (hwn.trans (by linarith only [hs₂, hs4, hCς])) (q₃ x).2 X

/-- **The data of the second link at a pair are moves of those of the centre** (Core, `def:chain-pair`(iv), `lem:third-exists`): there are `c > 0` and `K ≥ 1`, depending on `G`, `r` and `L` only. In the setting of `exists_isBaseStepChart_secondLink`, let the first configuration at the centre be the field of the centre, with
the same transformations of the boxes, and let the averages of the fields of the centre be the averages on the support of the link. Then the data of the second link at the pair are moves of its regular data of the size `Ks`. -/
theorem exists_isMoveOn_secondLink {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
      {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {T : Finset (Site C.size)} {α : ℝ}, 𝔫.cubeTest.r = r → 1 ≤ 𝔫.toBoundaryParams.eMc → Cubes.IsUnionOfComponents 𝒳 Y₂ →
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆ (C.pi n ℓ.ord_le).unionSites Y → T ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) → T ⊆ ℓ.chainOuterRegion P.toOperationParams 𝒳 → outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].IsBlockUnion T →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).ContainsLayerBlocks T → 0 ≤ α → outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].PlaqDevLE T α Z.base →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).AveragesAgree 𝔫.cubeTest.hr T Z.base → (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).AveragesAgree 𝔫.cubeTest.hr T Z.field₃ →
      ∀ {C₂₈ τ₀ ς δ τ s : ℝ} {B Bc : FlowBase N C.toScales} {y₃ yc 𝔞 𝔞c : Form1 N C.size} {k₃ kc u₀ uc : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {θ : Site C.size → ℝ} {c₃ : Config N C.size} {A : ℓ.ChainArguments N},
        -- the pair
        h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z C₂₈ τ₀ ς B h₀ y₃ k₃ → h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ ((C.pi n ℓ.ord_le).unionSites Y) (expMul (C.spacing 0 : ℂ) y₃ B.config) c₃ A.config A.boxField A.cutReference θ u₀ k₃ v 𝔞 τ δ →
        (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳), ‖(B.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ς) → (∀ b ∈ bondsIn T, A.form₂ b.1 b.2 ∈ G.lieC ∧ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].spacingAt b.2 * ‖A.form₂ b.1 b.2‖ ≤ s) →
        -- the centre
        h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z C₂₈ τ₀ ς Bc h₀ yc kc → h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ ((C.pi n ℓ.ord_le).unionSites Y) (expMul (C.spacing 0 : ℂ) yc Bc.config) Z.field₃.toConfig Z.arguments.config Z.arguments.boxField Z.arguments.cutReference θ uc kc v 𝔞c τ δ →
        (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳), ‖(Bc.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ς) →
        0 ≤ C₂₈ → 0 ≤ ς → 0 ≤ δ → (C.L : ℝ) ^ 2 * α ≤ c → α ≤ s → C.L * (C₂₈ * (τ₀ + ς)) ≤ s → 2 * (C₂₈ * (ς + ς)) ≤ s → 2 * δ ≤ s → s ≤ c →
        ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi ∩ C.bondsWithin i hi T) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) (K * s)
          (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂ c₃ i) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, H₁⟩ := exists_isBaseStepChart_secondLink hG L
  obtain ⟨c₂, K₂, hc₂, hK₂, H₂⟩ := exists_isMoveOn_of_isBaseStepChart hr hG L
  have hK₁' : 0 < K₁ := one_pos.trans_le hK₁
  have hK₂' : 0 < K₂ := one_pos.trans_le hK₂
  refine ⟨min c₁ (min c₂ (c₂ / K₁)), K₂ * K₁, by positivity, one_le_mul_of_one_le_of_one_le hK₂ hK₁, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Z h₀ v T α hrr he hYu hYY hTY hTO hTb hTc hα hU hav hav₃ C₂₈ τ₀ ς δ τ s B Bc y₃ yc 𝔞 𝔞c k₃ kc u₀ uc θ c₃ A Fr F hγ hH Frc Fc hγc hC hς hδ hα' hαs hs₁ hs₂ hs₃ hsc i hi
  subst hrr
  have hs : 0 ≤ s := hα.trans hαs
  have hsc₁ : s ≤ c₁ := hsc.trans (min_le_left _ _)
  have hsc₂ : K₁ * s ≤ c₂ := (le_div_iff₀' hK₁').1 (hsc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsK : s ≤ K₁ * s := le_mul_of_one_le_left hs hK₁
  have hαc : (C.L : ℝ) ^ 2 * α ≤ c₂ := hα'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := by
    have : C.L ^ 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc := Nat.pow_le_pow_right C.L_pos he
    rw [pow_one] at this
    omega
  obtain ⟨q, q₃, H⟩ := H₁ hCL (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y := Y) (Y₂ := Y₂) (Z := Z) h₀ v he hYu hYY hTY hTO hTb hTc hα hU
  have hm := H Fr F hγ hH hC hς hδ hαs hs₁ hs₂ hs₃ hsc₁ i hi
  have hc := H Frc Fc hγc (fun b _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simpa only [ChainCentre.arguments, Pi.zero_apply, norm_zero, mul_zero] using hs⟩) hC hς hδ hαs hs₁ hs₂ hs₃ hsc₁ i hi
  have hpl (b) (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi ∩ C.bondsWithin i hi T) : C.PlaqLeOnBlocks hi b Z.base ((C.L : ℝ) ^ 2 * α) := by
    obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
    exact hU.plaqLeOnBlocks hα hRM hi (Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb₁).1)) (hTc i hi b hb₁ (Scales.mem_bondsWithin.1 hb₂).1 (Scales.mem_bondsWithin.1 hb₂).2)
  have hα₀ : 0 ≤ (C.L : ℝ) ^ 2 * α := mul_nonneg (sq_nonneg _) hα
  refine DomainSeq.isMoveOn_linkData (D := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams]) 𝔫.cubeTest.hr (V₀ := ℓ.chainCutData P.toOperationParams 𝒳 (Data.averages 𝔫.cubeTest.hr Z.base) Z.cutReference) (F := Z.field₃) hi (fun b hb _ ↦ hav₃ i hi b (mem_inter.1 hb).1 (mem_inter.1 hb).2) (fun b hb hbD ↦ ?_) fun b hb hbD ↦ ?_
  · -- the inner bonds
    have e : (ℓ.chainCutData P.toOperationParams 𝒳 (Data.averages 𝔫.cubeTest.hr Z.base) Z.cutReference).toComplex i b.1 b.2 = ℓ.pairCutData P.toOperationParams 𝒳 Z.arguments.cutReference Z.arguments.config i b.1 b.2 := by
      rw [Data.toComplex_apply]
      exact (pairCutData_toConfig_apply (hi := hi) (hr := 𝔫.cubeTest.hr) Z.cutReference (hav i hi b (mem_inter.1 hb).1 (mem_inter.1 hb).2)).symm
    rcases (hm b hb).1 hbD with htr | ⟨W, hW, eW⟩
    · intro d hd
      obtain rfl := mem_singleton.1 hd
      exact ⟨0, (G.lieCSubmodule hG).zero_mem, by simpa only [norm_zero] using mul_nonneg (mul_nonneg hK₂'.le hK₁'.le) hs, by rw [e, pairCutData_of_mem_chainCutTrivialBonds (hi := hi) htr, pairCutData_of_mem_chainCutTrivialBonds (hi := hi) htr, smul_zero, expU_zero, one_mul]⟩
    rcases (hc b hb).1 hbD with htr | ⟨Wc, hWc, eWc⟩
    · intro d hd
      obtain rfl := mem_singleton.1 hd
      exact ⟨0, (G.lieCSubmodule hG).zero_mem, by simpa only [norm_zero] using mul_nonneg (mul_nonneg hK₂'.le hK₁'.le) hs, by rw [e, pairCutData_of_mem_chainCutTrivialBonds (hi := hi) htr, pairCutData_of_mem_chainCutTrivialBonds (hi := hi) htr, smul_zero, expU_zero, one_mul]⟩
    intro d hd
    obtain ⟨X, hX, hXn, eX⟩ := H₂ (S := C.toScales) hCL C.two_le_mT hi b hα₀ hαc hs (hsK.trans hsc₂) (hpl b hb) hWc hW d hd
    obtain rfl := mem_singleton.1 hd
    refine ⟨X, hX, hXn.trans ?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsK hK₂'.le
    · rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi, eW, eWc] at eX
      rw [e, eX]
  · -- the outer bonds
    rw [mul_assoc]
    exact H₂ (S := C.toScales) hCL C.two_le_mT hi b hα₀ hαc (hs.trans hsK) hsc₂ (hpl b hb) ((hc b hb).2 hbD).1 ((hm b hb).2 hbD).2

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
