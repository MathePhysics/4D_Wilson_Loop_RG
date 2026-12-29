module

public import CoreLean.WilsonLoop.Core.ComponentStageComparison
public import CoreLean.WilsonLoop.Core.StageCoercive

/-!
# A failed test of a stage at the configurations of a component — `lem:stage-test-action`

Core (`BALABAN_CORE.tex`), `lem:stage-test-action`: if a test of the stage `m`, `j = h + m`, fails, then every configuration `U` of `𝒦_X` has an action outside `Z = Z_h ∩ X` which, with the gauge fixing of the stage, is at least a multiple of `(δ'_j)²`.

* `MinimiserConstants.exists_growth_deviation_le`, `exists_norm_sub_stageReferenceField_le`: the deviation of `V^{(m)}_j` from the reference field on `𝖻(D_j)`, by the regularity of the data and the transports in `D_j`.
* `Label.IsSmallOld.action_le_component`: the chain `U, U^{(0)}, …, U^{(k)}` (Core, `eq:operation-chain`): the action of `U^{(k)}` is at most the action of `U` on the far plaquettes with the action of `U^{(k)}` on the near ones, up to an exponentially small error.
* `Label.IsSmallOld.le_regionAction_add_of_failed`: `lem:stage-test-action`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The deviation of the data from the minimiser of the grown sequence** (Core, `lem:stage-coercive`, step (3)(b) of the proof, for `U` and `U'`). -/
theorem MinimiserConstants.exists_growth_deviation_le {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D D' : DomainSeq S e he R} {j : ℕ} {hj : j + 1 ≤ S.k} {p : ℕ} {Z : Finset (Site S.size)} {V V' : Data G S} {ε η' : ℝ},
      K.IsGrowthData hr hG D D' hj p Z V V' ε η' → ε ≤ K.a₁v → (S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)) ≤ regAvgSmallConst G r S.L → 2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε))) ≤ K.a₁v →
      ∀ {α : ℝ}, S.L ^ 3 * (K.B₃ * ε) ≤ α → K.B₃ * (2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)))) ≤ α → α ≤ c → ∀ b ∈ D.layerBonds j (by omega), b ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1)) →
        ‖(((V j b.1 b.2 : G.carrier) : GLN) : Mat) - ((fieldAverage S hr j (by omega) ((K.minimiser hr hG D' Z V').extend V'.background) b.1 b.2 : G.carrier) : GLN)‖ ≤ 4 * η' + 2800 * Real.sqrt N * L ^ 2 * α := by
  obtain ⟨c, hc, Hb⟩ := DomainSeq.IsGrowthTriple.exists_norm_mul_inv_sub_one_le hr hG L
  refine ⟨c, hc, fun K hK {S e he R _ D D' j hj p Z V V' ε η'} h hε hrg hε₂ {α} hα₁ hα₂ hα b hb hbΩ ↦ ?_⟩
  have h1 := (Hb (h.isGrowthTriple hK hε hrg hε₂ hα₁ hα₂) h.fits.L_eq hα).2 b hb hbΩ
  have hUD := ((h.minimiserHyp hK (D₁ := D) subset_rfl).axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) h.ε_nonneg hε h.regular).2
  have hVU : supportAverage S hr j (by omega) (K.minimiser hr hG D Z V) b.1 b.2 = V j b.1 b.2 := h.average_eq_data subset_rfl hUD 1 _ h.one_le hb
  have hcell : S.bondCells (by omega) b ⊆ Z := h.bondCells_subset subset_rfl (by omega) h.one_le (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)
  rw [Subgroup.coe_mul, Subgroup.coe_inv, norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _)), hVU] at h1
  refine le_of_eq_of_le ?_ h1
  rw [fieldAverage_extend_eq_of_subset hr _ V'.background 1 (by omega) hcell]

/-- **The deviation of the field of a stage from its reference field** (Core, `lem:stage-coercive`, step (3)(b) of the proof): if the data of the stages `m` and `m + 1` are regular with `ε` and the transports of `V^{(m)}_j` in `D_j` are within `η'` of `id`, then `‖V^{(m)}_j − V^{(j)}_X‖ ≤ 4η' + 2800 √N L² α` on `𝖻(D_j)`, `α` a bound of the plaquettes of the minimisers. -/
theorem exists_norm_sub_stageReferenceField_le {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ K : MinimiserConstants G r L, ∀ {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) {W : Data G C.toScales} {ε η' α : ℝ}, 0 ≤ ε → 0 ≤ η' → ε ≤ K.a₁v →
      (L : ℝ) ^ 2 * (L ^ 3 * (K.B₃ * ε)) ≤ regAvgSmallConst G r L → 2 * ((L : ℝ) ^ 2 * (L ^ 3 * (K.B₃ * ε))) ≤ K.a₁v → L ^ 3 * (K.B₃ * ε) ≤ α → K.B₃ * (2 * ((L : ℝ) ^ 2 * (L ^ 3 * (K.B₃ * ε)))) ≤ α → α ≤ c →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) ε →
      (∀ z : Site (C.cellNum (P.oldOrder n + m)), (C.cells _ (hm.trans_le ℓ.ord_le).le).centre z ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) →
        ‖(((𝔫.𝔱.transport _ (hm.trans_le ℓ.ord_le) (W (P.oldOrder n + m)) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      ∀ b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm,
        ‖(((W (P.oldOrder n + m) b.1 b.2 : G.carrier) : GLN) : Mat) - ((hX.stageReferenceField hL 𝔫 m hm W b.1 b.2 : G.carrier) : GLN)‖ ≤ 4 * η' + 2800 * Real.sqrt N * L ^ 2 * α := by
  obtain ⟨c, hc, H⟩ := MinimiserConstants.exists_growth_deviation_le (N := N) hr hG L
  refine ⟨c, hc, fun K {eMc C 𝔫} hS h𝔱 {n ℓ P X} hX hL {m} hm {W ε η' α} hε hη hεa hrg hε₂ hα₁ hα₂ hα hV hV' ht b hb ↦ ?_⟩
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hG' := hX.isGrowthData_stage hS hL hm hε hη hV hV' fun z hz ↦ by
    rw [← hS.𝔱_eq h𝔱, hX.transport_stageLocalData hL 𝔫 hm W _ hz]
    exact ht z hz
  obtain ⟨hbl, hbm⟩ := hX.mem_layerBonds_of_mem_stageFineBonds hL 𝔫 hm hb
  have h1 := H K hS.isMinimalOrbit hG' hεa hrg hε₂ hα₁ hα₂ hα b hbl hbm
  rw [hX.stageLocalData_of_mem_stageFineBonds hL 𝔫 hm W hb] at h1
  rw [Label.IsSmallOld.stageReferenceField, hX.stageMinimiser_eq hL 𝔫 (hS.minimiserHyp_stageLocalSeq hX hL (m + 1)).toMinimiserUniquenessHyp, hS.a₀v_eq, hS.a₁v_eq, hS.𝔱_eq h𝔱]
  exact h1

/-- The action of a field on a support as the action of its plaquettes. -/
theorem SupportField.action_eq_regionAction {S : Scales} {D : Finset (Site S.size)} (U : SupportField G D) (B : GField G S.size) : U.action = regionAction (fun _ ↦ 1) (plaquettesIn D) (U.extend B).toConfig := by
  rw [U.action_congr B, regionAction_eq_sum _ fun p hp ↦ (mem_plaquettesIn.1 hp).1]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [re_actionTerm_eq_half_mul_hs_sq (plaq_mem_unitary (GField.isGField_toConfig (U.extend B)).gauge _ _ _), one_mul, coe_plaqDev]
  ring

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {κ : DensityConstants C G} {g : ℕ → ℝ} {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {Cs cs ε δ : ℝ}

/-- **The error of the chain** (Core, `eq:operation-chain`, the number `η`). -/
def chainError (C : CubeSystem) (K₀ Cs ε δ δ₂ : ℝ) (m h n k : ℕ) : ℝ :=
  K₀ * ε * (2 * (Cs * ε)) * C.farWeight δ₂ m h n + k * (K₀ * ε * (2 * δ) * C.nearWeight δ₂ h n)

open Classical in
/-- **The chain of the stages** (Core, `lem:stage-test-action`, steps (2)–(4) of the proof, `eq:operation-chain`): for `U ∈ 𝒦_X` at the data `V` and the data `V^{(l)}`, `l ≤ k`, of the stages, regular with `ε`, the fields `V^{(l)}`, `l < k`, within `δ` of the reference fields on `𝖻(D_{h+l})`,
`A(U^{(k)}) ≤ A(χ_{X∖Z}, U) + A(χ_near, U^{(k)}) + η`. -/
theorem action_le_component (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports)
    (hQ : κ.minimiser.TwoMinimisersComparison κ.hr κ.hG κ.eMc Kd Q) (hs : IsAxialStraightConstants κ.hr κ.hG Cs cs) (hacs : κ.minimiser.B₃ * ε ≤ cs) (hsm₀ : κ.minimiser.IsStageComparison Kd Q κ.eMc ε (Cs * (κ.minimiser.B₃ * ε))) (hsm : κ.minimiser.IsStageComparison Kd Q κ.eMc ε δ)
    {V : Data G C.toScales} {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ ε V) (k : ℕ) (hk : P.oldOrder n + k ≤ n)
    (hreg : ∀ l ≤ k, IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) l) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) l (ℓ.stageData P.toOperationParams X κ.hr V l)) ε)
    (hdev : ∀ l (hl : P.oldOrder n + l < n), l < k → ∀ b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + l) hl,
      ‖(((ℓ.stageData P.toOperationParams X κ.hr V l (P.oldOrder n + l) b.1 b.2 : G.carrier) : GLN) : Mat) - ((hX.stageReferenceField hL (κ.stageNumbers g) l hl (ℓ.stageData P.toOperationParams X κ.hr V l) b.1 b.2 : G.carrier) : GLN)‖ ≤ δ) :
    (hX.stageMinimiser hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k)).action ≤
      regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) U.toConfig +
        regionAction (fun _ ↦ 1) ((plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams) ((hX.stageMinimiser hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k)).extend 1).toConfig +
        chainError C (10 * Q.Cc) Cs (κ.minimiser.B₃ * ε) δ Q.δ₂ P.depth (P.oldOrder n) n k := by
  set Nr := (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams with hNr
  set Fr := (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∉ ℓ.nearSites X P.toOperationParams with hFr
  have hsplit : ∀ (U₁ : SupportField G (ℓ.componentSupport X)), U₁.action = regionAction (fun _ ↦ 1) Nr (U₁.extend 1).toConfig + regionAction (fun _ ↦ 1) Fr (U₁.extend 1).toConfig := fun U₁ ↦ by
    rw [U₁.action_eq_regionAction 1, ← regionAction_union (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  have hmin : ∀ (m' : ℕ) (W' : Data G C.toScales), hX.stageMinimiser hL (κ.stageNumbers g) m' W' = κ.minimiser.minimiser κ.hr κ.hG (hX.stageLocalSeq hL (κ.stageNumbers g) m') (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) m' W') := fun m' W' ↦ by
    rw [hX.stageMinimiser_eq hL _ (hS.minimiserHyp_stageLocalSeq hX hL m').toMinimiserUniquenessHyp, hS.a₀v_eq, hS.a₁v_eq, hS.𝔱_eq h𝔱]
    rfl
  induction k with
  | zero =>
    have h₀ := hX.abs_far_action_sub_le hL hS h𝔱 hQ hs hacs hsm₀ (hreg 0 le_rfl) hU (Pl := Fr) (filter_subset _ _) (fun p hp ↦ (mem_filter.1 hp).2) 1
    -- the far plaquettes are plaquettes of `X` not in `Z`
    have h₁ : regionAction (fun _ ↦ 1) Fr U.toConfig ≤ regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) U.toConfig := by
      refine regionAction_le_of_subset (fun p hp ↦ ?_) (fun _ _ ↦ zero_le_one) (GField.isGField_toConfig U).gauge
      obtain ⟨hp₁, hp₂⟩ := mem_filter.1 hp
      refine mem_sdiff.2 ⟨plaquettesIn_mono inter_subset_left hp₁, fun hpZ ↦ hp₂ ?_⟩
      have hx := (mem_plaquettesIn.1 hpZ).2 (mem_plaqCorners_self _ _ _)
      exact mem_filter.2 ⟨(mem_inter.1 hx).2, Or.inl (inter_Z_subset_oldNbhd hX.oldOrder_lt 0 hx)⟩
    rw [stageData_zero] at h₀
    have h₂ := (abs_le.1 h₀).2
    rw [hsplit, chainError, Nat.cast_zero, zero_mul, add_zero]
    rw [stageData_zero]
    linarith
  | succ k ih =>
    have hkn : P.oldOrder n + k < n := by omega
    have ih := ih (by omega) (fun l hl ↦ hreg l (by omega)) fun l hl hlk ↦ hdev l hl (by omega)
    have hV' := hreg (k + 1) le_rfl
    rw [stageData_succ hkn] at hV' ⊢
    have hG' := hX.isGrowthData_stage (hr := κ.hr) (hG := κ.hG) hS hL hkn (η' := 2) hsm.ε_nonneg zero_le_two (hreg k k.le_succ) hV' fun z _ ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _))]
      norm_num
    have hmono : (hX.stageMinimiser hL (κ.stageNumbers g) (k + 1) (ℓ.stageNext P.toOperationParams X κ.hr (P.oldOrder n + k) hkn (ℓ.stageData P.toOperationParams X κ.hr V k))).action ≤ (hX.stageMinimiser hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k)).action := by
      rw [hmin, hmin]
      exact hG'.action_grown_le hS.isMinimalOrbit hsm.ε_le hsm.pow_mul_le
    have hnear := hX.abs_near_action_sub_le hS h𝔱 hQ hL hkn hsm (hreg k k.le_succ) hV' (hdev k hkn k.lt_succ_self) (Pl := Nr) (filter_subset _ _) (fun p hp ↦ (mem_filter.1 hp).2) 1 1
    have h₂ : regionAction (fun _ ↦ 1) Nr ((hX.stageMinimiser hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k)).extend 1).toConfig -
        regionAction (fun _ ↦ 1) Nr ((hX.stageMinimiser hL (κ.stageNumbers g) (k + 1) (ℓ.stageNext P.toOperationParams X κ.hr (P.oldOrder n + k) hkn (ℓ.stageData P.toOperationParams X κ.hr V k))).extend 1).toConfig ≤
          10 * Q.Cc * (κ.minimiser.B₃ * ε) * (2 * δ) * C.nearWeight Q.δ₂ (P.oldOrder n) n := (abs_le.1 hnear).2
    have hce : chainError C (10 * Q.Cc) Cs (κ.minimiser.B₃ * ε) δ Q.δ₂ P.depth (P.oldOrder n) n (k + 1) = chainError C (10 * Q.Cc) Cs (κ.minimiser.B₃ * ε) δ Q.δ₂ P.depth (P.oldOrder n) n k + 10 * Q.Cc * (κ.minimiser.B₃ * ε) * (2 * δ) * C.nearWeight Q.δ₂ (P.oldOrder n) n := by
      rw [chainError, chainError, Nat.cast_succ]
      ring
    rw [hce]
    linarith

open Classical in
/-- **A failed test of a stage at the configurations of a component** (Core, `lem:stage-test-action`): if `χ'_j < 1` or `χ'^{(j)} = 0` at the stage `m`, `j = h + m`, then for every `U ∈ 𝒦_X` at the data `V` of the term
`(c_s/4) (δ'_j)² ≤ A(χ_{X∖Z}, U) + 𝐆_j + η`, `Z = Z_h ∩ X`, with the exponentially small error `η` of the chain. -/
theorem le_regionAction_add_of_failed (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports)
    (hQ : κ.minimiser.TwoMinimisersComparison κ.hr κ.hG κ.eMc Kd Q) (hs : IsAxialStraightConstants κ.hr κ.hG Cs cs) (hacs : κ.minimiser.B₃ * ε ≤ cs) (hsm₀ : κ.minimiser.IsStageComparison Kd Q κ.eMc ε (Cs * (κ.minimiser.B₃ * ε))) (hsm : κ.minimiser.IsStageComparison Kd Q κ.eMc ε δ)
    {c₁ c ϱ η' : ℝ} (H : κ.minimiser.IsStageCoerciveConstant κ.hr κ.hG c₁ c ϱ) (hc₁ : 0 ≤ c₁) (hϱ : ϱ ≤ ((27 * C.L ^ κ.eMc : ℕ) : ℝ)) (hη : 0 ≤ η') (hηc : η' ≤ c)
    {V : Data G C.toScales} {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ ε V) {m : ℕ} (hm : P.oldOrder n + m < n) (hεc : ((C.L : ℝ) ^ 3) ^ (n - (P.oldOrder n + m)) * ε ≤ c)
    (hreg : ∀ l ≤ m + 1, IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) l) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) l (ℓ.stageData P.toOperationParams X κ.hr V l)) ε)
    (hdev : ∀ l (hl : P.oldOrder n + l < n), l < m + 1 → ∀ b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + l) hl,
      ‖(((ℓ.stageData P.toOperationParams X κ.hr V l (P.oldOrder n + l) b.1 b.2 : G.carrier) : GLN) : Mat) - ((hX.stageReferenceField hL (κ.stageNumbers g) l hl (ℓ.stageData P.toOperationParams X κ.hr V l) b.1 b.2 : G.carrier) : GLN)‖ ≤ δ)
    (ht : ∀ z : Site (C.cellNum (P.oldOrder n + m)), (C.cells _ (hm.trans_le ℓ.ord_le).le).centre z ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) →
      ‖((((κ.stageNumbers g).𝔱.transport _ (hm.trans_le ℓ.ord_le) (ℓ.stageData P.toOperationParams X κ.hr V m (P.oldOrder n + m)) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η')
    (hκ : 0 < κ.κs) (hδ' : P.δ' (P.oldOrder n + m) ≤ 1)
    (h : hX.stageDeviationTest hL (κ.stageNumbers g) m hm (ℓ.stageData P.toOperationParams X κ.hr V m) < 1 ∨ hX.stageCoordinateTest hL (κ.stageNumbers g) m hm (ℓ.stageData P.toOperationParams X κ.hr V m) = 0) :
    c₁ / 4 * P.δ' (P.oldOrder n + m) ^ 2 ≤
      regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) U.toConfig +
        (κ.stageNumbers g).𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m))) (ℓ.stageData P.toOperationParams X κ.hr V m (P.oldOrder n + m)) +
        chainError C (10 * Q.Cc) Cs (κ.minimiser.B₃ * ε) δ Q.δ₂ P.depth (P.oldOrder n) n (m + 1) := by
  have hchain := hX.action_le_component hL hS h𝔱 hQ hs hacs hsm₀ hsm hU m hm.le (fun l hl ↦ hreg l (by omega)) fun l hl hlm ↦ hdev l hl (by omega)
  have hV' := hreg (m + 1) le_rfl
  rw [stageData_succ hm] at hV'
  have hgain := H.le_of_failed hc₁ hS h𝔱 hϱ hX hL hm hsm.ε_nonneg hη hεc hηc hsm.ε_le (hreg m m.le_succ) hV' ht hκ hδ' h
  have hnear := (abs_le.1 (hX.abs_near_action_sub_le hS h𝔱 hQ hL hm hsm (hreg m m.le_succ) hV' (hdev m hm m.lt_succ_self) (Pl := (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams)
    (filter_subset _ _) (fun p hp ↦ (mem_filter.1 hp).2) 1 1)).2
  -- the near plaquettes are plaquettes of the support
  have hpos : regionAction (fun _ ↦ 1) ((plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams) ((hX.stageMinimiser hL (κ.stageNumbers g) (m + 1) (ℓ.stageNext P.toOperationParams X (κ.stageNumbers g).cubeTest.hr (P.oldOrder n + m) hm (ℓ.stageData P.toOperationParams X κ.hr V m))).extend 1).toConfig ≤
      (hX.stageMinimiser hL (κ.stageNumbers g) (m + 1) (ℓ.stageNext P.toOperationParams X (κ.stageNumbers g).cubeTest.hr (P.oldOrder n + m) hm (ℓ.stageData P.toOperationParams X κ.hr V m))).action := by
    rw [SupportField.action_eq_regionAction _ 1]
    exact regionAction_le_of_subset (filter_subset _ _) (fun _ _ ↦ zero_le_one) (GField.isGField_toConfig _).gauge
  have hce : chainError C (10 * Q.Cc) Cs (κ.minimiser.B₃ * ε) δ Q.δ₂ P.depth (P.oldOrder n) n (m + 1) = chainError C (10 * Q.Cc) Cs (κ.minimiser.B₃ * ε) δ Q.δ₂ P.depth (P.oldOrder n) n m + 10 * Q.Cc * (κ.minimiser.B₃ * ε) * (2 * δ) * C.nearWeight Q.δ₂ (P.oldOrder n) n := by
    rw [chainError, chainError, Nat.cast_succ]
    ring
  rw [hce]
  linarith

end Label.IsSmallOld

end CoreLean.WilsonLoop

end
