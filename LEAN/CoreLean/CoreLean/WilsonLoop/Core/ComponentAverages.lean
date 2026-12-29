module

public import CoreLean.WilsonLoop.Core.BoxInnerLower
public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.ComponentStageComparison
public import CoreLean.WilsonLoop.Core.StageRegularStep

/-!
# The averages of the configurations of a component

The averages of a configuration `U ∈ 𝒦_X` at the data `V` of the label are, in `X^{∼-1} ∩ W⁺`, the data `V^{(m)}` of every stage `m` on the layers of its sequence (Core, `lem:box-test-action`, step (3) of the proof, and
`prop:operation-failures`, step (b)). Near the complement of `X` the sequences localised to `X` have further bonds, on which the data of `𝒦_X` are free.

* `Label.IsSmallOld.mem_layerBonds_stageSeq_of_componentInterior`: the layers of the localised sequence in `X^{∼-1}`.
* `Label.IsSmallOld.fieldAverage_eq_stageData_of_mem_componentConfigs`: the averages.
* `Label.IsSmallOld.fieldAverage_eq_stageData_of_mem_boxNbhd`, `Label.IsSmallOld.plaqDev_le_of_mem_componentConfigs`: the averages and the plaquettes next to the box.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace Label.IsSmallOld

/-- **The layers of the localised sequence in `X^{∼-1}`** (Core, `lem:preparatory-geometry`(iv)): a bond of a layer of the `m`-th sequence localised to `X` with both ends in `X^{∼-1}` is a bond of the layer of the `m`-th sequence, of an index `i ≤ n`. -/
theorem mem_layerBonds_stageSeq_of_componentInterior [CompactSpace G.carrier] (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ} (hm : P.oldOrder n + m ≤ n) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (h₁ : (C.cells i hi).centre b.2 ∈ ℓ.componentInterior X) (h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentInterior X) :
    i ≤ n ∧ b ∈ (hX.stageSeq hL m).layerBonds i hi := by
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  have hin : i ≤ n := by
    by_contra h
    have h0 : (hX.stageLocalSeq hL 𝔫 m).Ω i = ∅ := DomainSeq.localisedSeq_Ω_of_lt (by omega)
    rw [h0] at hb
    exact hb.1.elim (notMem_empty _) (notMem_empty _)
  have e : ∀ {x : Site C.size}, x ∈ ℓ.componentInterior X → (x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i ↔ x ∈ (hX.stageSeq hL m).Ω i) := fun hx => hX.mem_stageLocalSeq_Ω_iff hL 𝔫 m hin hx
  have e' : ∀ {x : Site C.size}, x ∈ ℓ.componentInterior X → (x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω (i + 1) ↔ x ∈ (hX.stageSeq hL m).Ω (i + 1)) := fun {x} hx => by
    rcases hin.eq_or_lt with rfl | hlt
    · rw [stageSeq_Ω, stageΩ_of_gt (by omega), ℓ.Ω_of_lt _ (Nat.lt_succ_self _), show (hX.stageLocalSeq hL 𝔫 m).Ω (i + 1) = ∅ from DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)]
    · exact hX.mem_stageLocalSeq_Ω_iff hL 𝔫 m hlt hx
  rw [e h₁, e h₂, e' h₁, e' h₂] at hb
  exact ⟨hin, hb⟩

variable [NeZero N] [CompactSpace G.carrier] {κ : DensityConstants C G} {g : ℕ → ℝ} {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k}

/-- **The averages of `U ∈ 𝒦_X` are the data of the stages** (Core, `lem:box-test-action`, step (3) of the proof): on the bonds of the layers of the `m`-th sequence with both ends in `X^{∼-1} ∩ W⁺`. -/
theorem fieldAverage_eq_stageData_of_mem_componentConfigs (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {a : ℝ} {V : Data G C.toScales} {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V) {m : ℕ} (hm : P.oldOrder n + m ≤ n)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) m).layerBonds i hi)
    (h₁ : (C.cells i hi).centre b.2 ∈ ℓ.componentInterior X ∩ ℓ.supportPlus) (h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentInterior X ∩ ℓ.supportPlus) :
    fieldAverage C.toScales κ.hr i hi U b.1 b.2 = ℓ.stageData P.toOperationParams X κ.hr V m i b.1 b.2 := by
  classical
  set Y := ℓ.componentInterior X ∩ ℓ.supportPlus with hY
  have hcont : ∀ m, (hX.stageLocalSeq hL (κ.stageNumbers g) m).ContainsLayerBlocks Y := fun m => hX.containsLayerBlocks_inter_supportPlus hL (κ.stageNumbers g) m (isUnion_cells_componentInterior X 1)
  suffices H : SupportField.restrict Y U ∈ fieldsWithData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) m) Y (hX.stageLocalData hL (κ.stageNumbers g) m (ℓ.stageData P.toOperationParams X κ.hr V m)) by
    have h3 := H i hi b hb h₁ h₂
    rw [(hcont m).fieldAverage_extend_eq κ.hr subset_rfl _ _ U hb h₁ h₂, SupportField.extend_restrict] at h3
    rw [h3]
    exact hX.stageLocalData_of_mem hL (κ.stageNumbers g) hi (hX.mem_layerBonds_stageSeq_of_componentInterior hL _ hm hb (mem_inter.1 h₁).1 (mem_inter.1 h₂).1).2
  clear hb h₁ h₂ b
  induction m with
  | zero =>
    obtain ⟨e, he, D₂, W₂, V₂, U₂, -, hW₂, hagree, -, hdata, hmin₂, -, rfl⟩ := hU
    intro i hi b hb h₁ h₂
    rw [(hcont 0).fieldAverage_extend_eq κ.hr subset_rfl _ _ (U₂.extend V₂.background) hb h₁ h₂, SupportField.extend_restrict]
    obtain ⟨h₁i, h₁s⟩ := mem_inter.1 h₁
    obtain ⟨h₂i, h₂s⟩ := mem_inter.1 h₂
    obtain ⟨hin, hbs⟩ := hX.mem_layerBonds_stageSeq_of_componentInterior hL _ hm hb h₁i h₂i
    have hX₁ := Label.componentInterior_subset _ h₁i
    have hX₂ := Label.componentInterior_subset _ h₂i
    have hiff : ∀ j, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ D₂.Ω j ↔ x ∈ ℓ.Ω j := fun j x hx ↦ by
      have hx' : x ∈ ℓ.componentNbhd X 1 := ℓ.unionSites_subset_componentNbhd X hx
      have h := Finset.ext_iff.1 (hagree j) x
      rwa [mem_inter, mem_inter, and_iff_left hx', and_iff_left hx'] at h
    have hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi := by
      rw [DomainSeq.mem_layerBonds] at hbs ⊢
      simpa only [stageSeq_Ω, stageΩ_zero, toDomainSeq_Ω] using hbs
    have hbD : b ∈ D₂.layerBonds i hi := by
      rw [DomainSeq.mem_layerBonds] at hbℓ ⊢
      rwa [hiff _ _ hX₁, hiff _ _ hX₂, hiff _ _ hX₁, hiff _ _ hX₂]
    have hsub : ∀ {x}, x ∈ (C.pi n ℓ.ord_le).unionSites X → x ∈ ℓ.supportPlus → x ∈ W₂.sites := fun hx hx' => hW₂ (mem_inter.2 ⟨ℓ.unionSites_subset_componentNbhd X hx, hx'⟩)
    rw [hmin₂.1.2 i hi b hbD (hsub hX₁ h₁s) (hsub hX₂ h₂s), hdata i hin b (mem_inter.2 ⟨hbℓ, Scales.mem_bondsMeeting.2 (Or.inl hX₁)⟩), stageData_zero]
    exact (hX.stageLocalData_of_mem hL (κ.stageNumbers g) hi hbs).symm
  | succ m ih =>
    have hm' : P.oldOrder n + m < n := by omega
    rw [stageData_succ hm']
    exact hX.fieldsWithData_subset_stageNext hL (κ.stageNumbers g) hm' _ (hcont m) (hcont (m + 1)) (ih (by omega))

/-- The sites within `3a_n` of the box lie in `X^{∼-1}`. -/
theorem boxNbhd_subset_componentInterior (hX : ℓ.IsSmallOld P.toOperationParams X) : ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ⊆ ℓ.componentInterior X := fun x hx => by
  obtain ⟨y, hy, hyx⟩ := Label.mem_boxNbhd.1 hx
  refine hX.mem_componentInterior_of_dinf_le hy (hyx.trans ?_)
  have h3 : 1 ≤ C.M * C.R n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have h4 := Nat.mul_le_mul_right (C.L ^ n) h3
  omega

/-- **The averages of `U ∈ 𝒦_X` next to the box** (Core, `lem:box-test-action`, step (3) of the proof): on the bonds of the layers of indices `i ≥ 1` of the `m`-th sequence within `3a_n` of the box they are the data of the stage `m`. -/
theorem fieldAverage_eq_stageData_of_mem_boxNbhd (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) {a : ℝ} {V : Data G C.toScales} {U : GField G C.size}
    (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V) {m : ℕ} (hm : P.oldOrder n + m ≤ n) {i : ℕ} {hi : i ≤ C.k} (hi1 : 1 ≤ i) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) m).layerBonds i hi)
    (h₁ : (C.cells i hi).centre b.2 ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n)) (h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n)) :
    fieldAverage C.toScales κ.hr i hi U b.1 b.2 = ℓ.stageData P.toOperationParams X κ.hr V m i b.1 b.2 := by
  have hMS := hS.minimiserHyp_stageLocalSeq hX hL m
  obtain ⟨g₁, g₂⟩ := Scales.mem_bondsWithin.1 (hMS.hasCollar.mem_bondsWithin hMS.two_mul_L_le hi1 hb)
  exact hX.fieldAverage_eq_stageData_of_mem_componentConfigs hL hU hm hb (mem_inter.2 ⟨hX.boxNbhd_subset_componentInterior h₁, (mem_componentSupport.1 g₁).2⟩)
    (mem_inter.2 ⟨hX.boxNbhd_subset_componentInterior h₂, (mem_componentSupport.1 g₂).2⟩)

variable {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {Cs cs ε : ℝ}

/-- **The plaquettes of `U ∈ 𝒦_X` away from the complement of `X`** (Core, `lem:operation-chain`, the last assertion): let the data of `𝒦_X` be regular with `ε`, and those of the label with `ε₁ ≤ ε`. Then the plaquettes of `U` with their corners at a distance of at least `½MR_na_n` from the complement of `X` and in the
domain `h` of the first sequence are at most `(B₃ε₁ + 20C_cC_sB₃ε·e^{-δ₂MR_n/8})(a₀/a_h)²`. -/
theorem plaqDev_le_of_mem_componentConfigs_of_mem_Ω (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports)
    (hQ : κ.minimiser.TwoMinimisersComparison κ.hr κ.hG κ.eMc Kd Q) (hs : IsAxialStraightConstants κ.hr κ.hG Cs cs) (hacs : κ.minimiser.B₃ * ε ≤ cs) (hsm : κ.minimiser.IsStageComparison Kd Q κ.eMc ε (Cs * (κ.minimiser.B₃ * ε))) {V : Data G C.toScales}
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hεε : ε₁ ≤ ε) (hV : IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) 0 V) ε₁)
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ ε V) {p : Site C.size × Fin 4 × Fin 4}
    (hp : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.wilsonInnerSites X ∧ x ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) 0).Ω (P.oldOrder n)) :
    (plaqDev U p : ℝ) ≤ (κ.minimiser.B₃ * ε₁ + 10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * (C.M * C.R n / 4))) * (2 * (Cs * (κ.minimiser.B₃ * ε))))) * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := by
  have hhn := hX.oldOrder_lt
  have hh1 := hX.isActive.one_le_oldOrder
  have hreg0 := fun x hx => (hp x hx).2
  have hsup : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.componentSupport X := fun x hx => hX.stageLocalSeq_Ω_one_subset hL (κ.stageNumbers g) 0 ((hX.stageLocalSeq hL (κ.stageNumbers g) 0).Ω_anti hh1 (hreg0 x hx))
  have hB : 0 ≤ κ.minimiser.B₃ * ε₁ := mul_nonneg κ.minimiser.B₃_nonneg hε₁
  have hE : 0 ≤ 10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * (C.M * C.R n / 4))) * (2 * (Cs * (κ.minimiser.B₃ * ε)))) :=
    mul_nonneg (mul_nonneg (by norm_num) Q.Cc_nonneg) (mul_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two hsm.δ_nonneg))
  refine plaqDev_le_of_forall_mem_plaquettesIn (D := plaqCorners p.1 p.2.1 p.2.2) (mul_nonneg (add_nonneg hB hE) (sq_nonneg _)) (fun q hq => ?_) subset_rfl
  obtain ⟨hlt, hqp⟩ := mem_plaquettesIn.1 hq
  have hU₀ : hX.stageMinimiser hL (κ.stageNumbers g) 0 V ∈ regularFields (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) κ.hG (κ.minimiser.B₃ * ε₁) :=
    (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL hε₁ (hεε.trans hsm.ε_le) hV).1
  have h1 := plaqDev_extend_le_of_mem_regularFields (hX.stageLocalSeq hL (κ.stageNumbers g) 0) κ.hG hB hU₀ U (j := P.oldOrder n) (hhn.le.trans ℓ.ord_le) (x := q.1) (ν := q.2.1) (ρ := q.2.2)
    fun x hx => mem_inter.2 ⟨hsup x (hqp hx), hreg0 x (hqp hx)⟩
  have h2 := hX.abs_plaqDev_sub_le_of_mem_componentConfigs hL hS h𝔱 hQ hs hacs hsm (hV.mono hεε) hU (p := q) (mem_plaquettesIn.2 ⟨hlt, fun x hx => hsup x (hqp hx)⟩)
    (hp _ (hqp (mem_plaqCorners_self _ _ _))).1
    (j := P.oldOrder n) (fun z hz => ((hX.stageLocalSeq hL (κ.stageNumbers g) 0).toDomSeq.mem_iff z _).1 (hreg0 z (hqp hz))) U
  have h3 := (abs_le.1 h2).1
  rw [add_mul]
  linarith only [h1, h3]

/-- **The plaquettes of `U ∈ 𝒦_X` next to the box** (Core, `lem:box-test-action`, step (3) of the proof): let the data of `𝒦_X` be regular with `ε`, and those of the label with `ε₁ ≤ ε`. Then the plaquettes of `U` within `3a_n` of the box and outside the
box of the layer `h` are at most `(B₃ε₁ + 20C_cC_sB₃ε·e^{-δ₂MR_n/8})(a₀/a_h)²`. -/
theorem plaqDev_le_of_mem_componentConfigs (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports)
    (hQ : κ.minimiser.TwoMinimisersComparison κ.hr κ.hG κ.eMc Kd Q) (hs : IsAxialStraightConstants κ.hr κ.hG Cs cs) (hacs : κ.minimiser.B₃ * ε ≤ cs) (hsm : κ.minimiser.IsStageComparison Kd Q κ.eMc ε (Cs * (κ.minimiser.B₃ * ε))) {V : Data G C.toScales}
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hεε : ε₁ ≤ ε) (hV : IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) 0 V) ε₁)
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ ε V) {p : Site C.size × Fin 4 × Fin 4}
    (hp : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) :
    (plaqDev U p : ℝ) ≤ (κ.minimiser.B₃ * ε₁ + 10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * (C.M * C.R n / 4))) * (2 * (Cs * (κ.minimiser.B₃ * ε))))) * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := by
  have hhn := hX.oldOrder_lt
  have hρ : 3 * C.L ^ n ≤ 7 * (C.M * C.R n * C.L ^ n) := by
    have h3 : 1 ≤ C.M * C.R n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    have h4 := Nat.mul_le_mul_right (C.L ^ n) h3
    omega
  refine hX.plaqDev_le_of_mem_componentConfigs_of_mem_Ω hL hS h𝔱 hQ hs hacs hsm hε₁ hεε hV hU fun x hx => ⟨Label.componentInterior_subset_wilsonInnerSites (hX.boxNbhd_subset_componentInterior (hp x hx).1), ?_⟩
  have h1 := hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL (κ.stageNumbers g) hρ (hp x hx).1 le_rfl (by omega) (hp x hx).2
  rw [hX.stageLocalSeq_depth_Ω hL (κ.stageNumbers g) (by omega)] at h1
  rwa [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le (by omega), stageSeq_Ω, stageΩ_of_le (by omega)]

end Label.IsSmallOld

end CoreLean.WilsonLoop
