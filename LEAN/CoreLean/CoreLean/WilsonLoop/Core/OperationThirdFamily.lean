module

public import CoreLean.WilsonLoop.Core.OperationConstraintHolomorphic
public import CoreLean.WilsonLoop.Core.OperationThirdField
public import CoreLean.WilsonLoop.Core.PairFamilySource
public import CoreLean.WilsonLoop.Core.PairSourceOnSupport

/-!
# The third field of an operation along the family of its arguments

Core, `prop:membership-operation`, its third field, with `prop:chain-membership`(iii) and `prop:parameter-field`(iii): the glued pair has a frame at every member of the family of an operation, and the field `𝐇₁` is a holomorphic function of its parameters and of the member near every point of the segment.

## Main statements

* `CubeSystem.IsCubeParameters.exists_piecewise_eq`: the parameters of the third field are those of a point of the polydisc of the operation.
* `OperationSetting.exists_thirdFrames`: the third field over a holomorphic family of pairs on any complex normed space.
* `forSmall_thirdFrames`: **the frames of the glued pairs and the third field along the family**.

## References

* Core, `prop:membership-operation`, `prop:chain-membership`(iii), `prop:parameter-field`(iii), (vii), `def:chain-fields`.
-/

@[expose] public section

open Filter Finset Metric

open scoped Matrix.Norms.L2Operator Topology CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Label Label.TermPieceChain Cubes Lattices SeqDom SequenceIndex Transports WalkBridge WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- A configuration is the transform by `k` of its transform by `k⁻¹`. -/
theorem gauge_gauge_inv_eq {m : ℕ} [NeZero m] (U : Config N m) (k : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) : (U.gauge k⁻¹).gauge k = U := by
  funext μ x
  change k x * ((k x)⁻¹ * U μ x * ((k (x + unit m μ))⁻¹)⁻¹) * (k (x + unit m μ))⁻¹ = U μ x
  rw [inv_inv, mul_assoc (k x)⁻¹, mul_inv_cancel_left, mul_inv_cancel_right]

omit [NeZero N] in
/-- The configuration of a frame is the transform of that of its pair by the inverse of the transformation. -/
theorem PairFrame.gauge_inv_pairConfig {m : ℕ} [NeZero m] (F : PairFrame N m) (μ : Fin 4) (x : Site m) : (F.pairConfig.gauge F.gauge⁻¹) μ x = F.config μ x := by
  change (F.gauge x)⁻¹ * (F.gauge x * F.config μ x * (F.gauge (x + unit m μ))⁻¹) * ((F.gauge (x + unit m μ))⁻¹)⁻¹ = F.config μ x
  rw [inv_inv, mul_assoc (F.gauge x), inv_mul_cancel_left, inv_mul_cancel_right]

/-- **The parameters of a field come from the polydisc of the three fields** (Core, `def:chain-fields`): parameters which live on the cubes of `B ⊇ A₀` are off the centre `A₀` the restriction to `B` of a point `s` with `|s| < e^κ`. -/
theorem CubeSystem.IsCubeParameters.exists_piecewise_eq {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {κ : ℝ} {A₀ B : Finset (C.pi n hn).Idx} {s' : (C.pi n hn).Idx → ℂ} (h : CubeSystem.IsCubeParameters κ A₀ B s') :
    ∃ s ∈ ball (0 : Fin 3 → (C.pi n hn).Idx → ℂ) (Real.exp κ), ∀ i ∉ A₀, B.piecewise (s 0) 0 i = s' i := by
  classical
  refine ⟨fun _ i ↦ if i ∈ A₀ then 0 else s' i, ?_, fun i hi ↦ ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff (Real.exp_pos κ)]
    intro j
    rw [pi_norm_lt_iff (Real.exp_pos κ)]
    intro i
    split_ifs with hi
    · rw [norm_zero]
      exact Real.exp_pos κ
    · exact h.norm_lt i hi
  · by_cases hiB : i ∈ B
    · rw [Finset.piecewise_eq_of_mem _ _ _ hiB]
      exact ite_eq_right hi
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hiB, h.eq_zero i hiB hi]
      rfl

variable [CompactSpace G.carrier]

/-- **The third field over a holomorphic family of pairs** (Core, `prop:chain-membership`(iii), `prop:parameter-field`(iii), (vii), `lem:cut-source-size`): there is `r_s > 0`, depending on `G` and `L` only, with the following property. Let `c₂` and `𝗄` be a configuration and a transformation with values in `G^c` which depend on a point of a complex normed space and are holomorphic at `e₀` where the walks read them, and let the rows of the constraint be holomorphic with values in `𝔤^c`. If the glued pair at `e₀` has a frame `F₀` with the transformation `𝗄`, bounded on `Y₂` and small near the surface of `𝒲₂`, in which the third field is defined at all parameters with twice the room, then the glued pairs near `e₀` have frames in which it is defined, and the third field is holomorphic in the parameters and the point together. -/
theorem OperationSetting.exists_thirdFrames [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ rs > (0 : ℝ), ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n), K.AreWalkNumbers 0 → S.A.IsPieceGeometry → ∀ {D : S.t.1.label.ChainDomains}, S.A.IsPieceStage D →
      ∀ {U₂ : Config N C.size}, (∀ μ x, U₂ μ x ∈ G.complexified) → ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {c₂ : 𝓔 → Config N C.size} {V₀ : 𝓔 → ComplexData N C.toScales} {k : 𝓔 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {e₀ : 𝓔},
      let U : 𝓔 → Config N C.size := fun z ↦ S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (c₂ z) U₂
      let J : 𝓔 → Form1 N C.size := fun z ↦ S.t.1.label.cutPairEntry (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.hG (S.t.1.label.chainCutoff (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) (c₂ z) U₂ (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (c₂ z))
      (∀ᶠ z in 𝓝 e₀, ∀ μ x, c₂ z μ x ∈ G.complexified) → (∀ᶠ z in 𝓝 e₀, ∀ x, k z x ∈ G.complexified) →
      (∀ b ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)), AnalyticAt ℂ (fun z ↦ (c₂ z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀) →
      (∀ x ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) e₀) →
      (∀ c : LBond (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells c.scale c.2.1).centre ((S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ → AnalyticAt ℂ (fun z ↦ S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (U z) c) e₀) →
      (∀ᶠ z in 𝓝 e₀, ∀ c : LBond (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells c.scale c.2.1).centre ((S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ → S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (U z) c ∈ G.lieC) →
      ∀ F₀ : PairFrame N C.size, F₀.gauge = k e₀ → F₀.pairConfig = U e₀ → (∀ μ x, F₀.pairEntry (C.spacing 0 : ℂ) μ x = J e₀ μ x) → F₀.IsBoundedOn G ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) →
      (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (S.t.1.label.surfaceSites (S.op n).toOperationParams S.ξ.treated D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2), F₀.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing ((S.op n).oldOrder n) * ‖A b.1 b.2‖ ≤ rs) →
      (∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
        (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ F₀ (Cubes.shrink 1 D.Y₂) ∧
        (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ F₀ 32
          (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F₀.pairConfig (F₀.pairEntry (C.spacing 0 : ℂ))) (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ e₀) F₀.pairConfig)) →
      ∃ F : 𝓔 → PairFrame N C.size, F e₀ = F₀ ∧
        (∀ z, (F z).gauge = k z ∧ (F z).pairConfig = U z ∧ ∀ μ x, (F z).pairEntry (C.spacing 0 : ℂ) μ x = J z μ x) ∧
        (∀ᶠ z in 𝓝 e₀, (∀ μ x, (F z).config μ x ∈ G.complexified) ∧ ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
          (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ (F z) (Cubes.shrink 1 D.Y₂) ∧
          (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ (F z) 16
            (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (F z).pairConfig ((F z).pairEntry (C.spacing 0 : ℂ))) (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (F z).pairConfig)) ∧
        ∀ s₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ μ x,
          AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × 𝓔 ↦ S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D q.1).s₁ S.A.E.label (V₀ q.2) (F q.2) μ x) (s₀, e₀) := by
  classical
  obtain ⟨rs, hrs, Hsrc⟩ : ∃ a > (0 : ℝ), ∀ {C : CubeSystem}, C.L = B.L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}, 1 ≤ 𝔟.eMc →
      ∀ {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}, (∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) → ∀ {F₀ : PairFrame N C.size}, F₀.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂) →
      (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2), F₀.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a) →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U : 𝓔 → Config N C.size} {J : 𝓔 → Form1 N C.size} {z₀ : 𝓔}, U z₀ = F₀.pairConfig →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)), AnalyticAt ℂ (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) →
      ∀ {x : Site C.size} {μ : Fin 4}, x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ → AnalyticAt ℂ (fun z ↦ J z μ x) z₀ → AnalyticAt ℂ (fun z ↦ h𝒳.smoothPairSource 𝔟 hL (U z) (J z) μ x) z₀ :=
    Label.AreSmallOld.exists_analyticAt_smoothPairSource G (L := B.L) ((by norm_num : 3 ≤ 28).trans B.hL)
  refine ⟨rs, hrs, ?_⟩
  intro K T f c ϖ a C n S hW hgeo D hpst U₂ hU₂m 𝓔 _ _ c₂ V₀ k e₀ U J hcm hkm hcA hkA h𝔟A h𝔟m F₀ hFg hFc hFe hFB hFS hF₀
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have heMc : S.A.𝔫.toBoundaryParams.eMc = K.eMc := huse.eMc_eq
  have he₁ : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  have hG : G.LieInput := S.A.𝔫.cubeTest.hG
  have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
  have hY : ∀ X ∈ S.ξ.treated, (X ∩ D.Y₂).Nonempty → X ⊆ D.Y₂ := (hgeo.outerStageDomains (D := D) hpst).2.2.2.2.1
  have hAB : S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂ ⊆ Cubes.shrink 1 D.Y₂ := Label.labelFieldCentre_subset_shrink hY
  -- the walks
  have hroom : (24 + 2 * (S.A.E.label.RW + 1)) * C.L ^ S.A.E.eW * C.L ≤ C.L ^ C.eM := by
    have hwb : K.Wc.walkBlock * B.L ≤ B.L ^ K.eMc := K.Wc.walkBlock_mul_le hW.blockSize
    refine le_trans ?_ (Nat.pow_le_pow_right C.L_pos S.A.𝔫.toBoundaryParams.eMc_le_eM)
    rw [hsup.label.RW_eq, hsup.eW_eq, heMc, S.hCL]
    refine le_trans (Nat.mul_le_mul_right _ ?_) hwb
    rw [LocalisationWalkConstants.walkBlock]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (le_max_left _ _))
    calc 24 + 2 * (200 * B.L + 1) ≤ (20 + 2 * (200 * B.L)) * 2 := by omega
      _ ≤ (20 + 2 * (200 * B.L)) * B.L := Nat.mul_le_mul_left _ ((by norm_num : 2 ≤ 28).trans B.hL)
  -- the values of the pairs near the point
  have hUm : ∀ᶠ z in 𝓝 e₀, ∀ μ x, U z μ x ∈ G.complexified := hcm.mono fun z hz μ x ↦ by
    change (if (μ, x) ∈ bondsIn (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated) then c₂ z μ x else U₂ μ x) ∈ G.complexified
    split_ifs
    · exact hz μ x
    · exact hU₂m μ x
  have hJm : ∀ᶠ z in 𝓝 e₀, ∀ μ x, J z μ x ∈ G.lieC := by
    filter_upwards [hcm, hUm] with z h₁ h₂ μ x
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (current_mem_lieC (C.spacing 0 : ℂ) hG h₂ μ x)) ((G.lieCSubmodule hG).smul_mem _ (current_mem_lieC (C.spacing 0 : ℂ) hG h₁ μ x))
  have hWm : ∀ᶠ z in 𝓝 e₀, ∀ μ x, ((U z).gauge (k z)⁻¹) μ x ∈ G.complexified := by
    filter_upwards [hUm, hkm] with z h₁ h₂ μ x
    exact G.complexified.mul_mem (G.complexified.mul_mem (G.complexified.inv_mem (h₂ x)) (h₁ μ x)) (G.complexified.inv_mem (G.complexified.inv_mem (h₂ _)))
  -- the pairs are holomorphic where the walks read them
  have hUA : ∀ b ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2)), AnalyticAt ℂ (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ := fun b hb ↦ Label.AreSmallOld.analyticAt_cutPairConfig (c₂ := c₂) (U₂ := U₂) hcA hb
  have hWA : ∀ b ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2)), AnalyticAt ℂ (fun z ↦ (((U z).gauge (k z)⁻¹) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ := fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ : b.2 ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2) ∧ b.2 + unit _ b.1 ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2) := mem_bondsIn.1 hb
    have h₃ : AnalyticAt ℂ (fun z ↦ (((k z b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) e₀ := (hkA b.2 (mem_inter.1 h₁).1).val_units_inv
    have h₄ : AnalyticAt ℂ (fun z ↦ ((((k z (b.2 + unit _ b.1))⁻¹)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
      simp only [inv_inv]
      exact hkA (b.2 + unit _ b.1) (mem_inter.1 h₂).1
    exact (h₃.fun_mul (hUA b hb)).fun_mul h₄
  have hJA : ∀ b ∈ innerBondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂), siteNbhd {b.2} 1 ⊆ S.t.1.label.linkSupport ∪ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2 → AnalyticAt ℂ (fun z ↦ J z b.1 b.2) e₀ := fun b hb hbT ↦ Label.AreSmallOld.analyticAt_cutPairEntry (c₂ := c₂) (U₂ := U₂) hcA hb hbT
  have h𝔧A : ∀ μ, ∀ x ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂, siteNbhd {x} 1 ⊆ S.t.1.label.linkSupport ∪ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2 → AnalyticAt ℂ (fun z ↦ S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U z) (J z) μ x) e₀ := fun μ x hx hxT ↦ by
    by_cases hb : (μ, x) ∈ innerBondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)
    · exact Hsrc S.hCL (h𝒳 := S.A.h𝒳) (𝔟 := S.A.𝔫.toBoundaryParams) (hL := S.A.hL) he₁ hY hFB hFS (U := U) (J := J) (z₀ := e₀) hFc.symm hUA hx (hJA (μ, x) hb hxT)
    · have hxW : x ∉ siteNbhd (S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2) (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).toOperationParams.oldOrder n)) := fun h ↦ hb (by
        have hsub : siteNbhd {x} (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).toOperationParams.oldOrder n) ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ := S.A.h𝒳.siteNbhd_subset_unionSites S.A.𝔫.toBoundaryParams S.A.hL hY (mem_inter.2 ⟨hx, h⟩)
        have hρ : 1 ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).toOperationParams.oldOrder n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
        exact innerBondsIn_mono ((siteNbhd_mono subset_rfl hρ).trans hsub) (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ))
      have e : (fun z ↦ S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U z) (J z) μ x) = fun _ ↦ 0 := funext fun z ↦ Label.AreSmallOld.pairSource_apply_eq_zero (h𝒳 := S.A.h𝒳) (𝔟 := S.A.𝔫.toBoundaryParams) (hL := S.A.hL) (U := U z) (J := J z) isChainCut_chainCutoff he₁ hxW μ
      rw [e]
      exact analyticAt_const
  -- the frame at the point for all parameters of the field
  have hJ₀ : F₀.pairEntry (C.spacing 0 : ℂ) = J e₀ := funext fun μ ↦ funext fun x ↦ hFe μ x
  have hex (s' : (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hs' : CubeSystem.IsCubeParameters S.A.κ (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (Cubes.shrink 1 D.Y₂) s') :
      (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) s' F₀ (Cubes.shrink 1 D.Y₂) ∧
        (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) s' F₀ (2 * 16)
          (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U e₀) (J e₀)) (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ e₀) (U e₀)) := by
    obtain ⟨s, hs, hss⟩ : ∃ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp S.A.κ), ∀ i ∉ S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂, (Cubes.shrink 1 D.Y₂).piecewise (s 0) 0 i = s' i := hs'.exists_piecewise_eq
    obtain ⟨h₁, h₂⟩ := hF₀ s (by rw [← S.hκ]; exact hs)
    rw [hFc, hJ₀] at h₂
    have hσ : CubeSystem.parameterCubes (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (pieceParameters D s).s₁ = CubeSystem.parameterCubes (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) s' := CubeSystem.parameterCubes_congr hss
    refine ⟨h₁.of_fieldCubes hs' (by rw [CubeSystem.fieldCubes, CubeSystem.fieldCubes, hσ]), ?_⟩
    rw [show (2 * 16 : ℝ) = 32 by norm_num]
    exact h₂.congr_parameters hss
  have hpar (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) : CubeSystem.IsCubeParameters S.A.κ (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (Cubes.shrink 1 D.Y₂) (pieceParameters D s).s₁ := by
    refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
    rw [S.hκ]
    by_cases hi : i ∈ Cubes.shrink 1 D.Y₂
    · rw [show (pieceParameters D s).s₁ i = s 0 i from Finset.piecewise_eq_of_mem _ _ _ hi]
      exact ((norm_le_pi_norm (s 0) i).trans (norm_le_pi_norm s 0)).trans_lt (mem_ball_zero_iff.1 hs)
    · rw [show (pieceParameters D s).s₁ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi, norm_zero]
      exact Real.exp_pos _
  -- the frames of the family
  obtain ⟨F, hF₁, hF₂, hF₃, hF₄⟩ : ∃ F : 𝓔 → PairFrame N C.size, F e₀ = F₀ ∧
      (∀ z, (F z).config = (U z).gauge (k z)⁻¹ ∧ (F z).gauge = k z ∧ ∀ μ x, (F z).pairEntry (C.spacing 0 : ℂ) μ x = J z μ x) ∧
      (∀ᶠ z in 𝓝 e₀, ∀ s' : (C.pi n S.t.1.label.ord_le).Idx → ℂ, CubeSystem.IsCubeParameters S.A.κ (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) (Cubes.shrink 1 D.Y₂) s' →
        (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) s' (F z) (Cubes.shrink 1 D.Y₂) ∧ (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) s' (F z) 16 (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U z) (J z)) (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (U z))) ∧
      ∀ s₀ ∈ ball (0 : (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp S.A.κ), ∀ μ x, AnalyticAt ℂ (fun q : ((C.pi n S.t.1.label.ord_le).Idx → ℂ) × 𝓔 ↦ (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).paramCubeSourceField S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) ((Cubes.shrink 1 D.Y₂).piecewise q.1 0) (F q.2)
        (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U q.2) (J q.2)) (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ q.2) (U q.2)) μ x) (s₀, e₀) := DomainSeq.exists_frames_of_pair_on_support (D := S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM) (hn := S.t.1.label.ord_le) (E := S.A.E.label) (𝓔 := 𝓔) (Y := D.Y₂) (M := S.ξ.treated.biUnion fun X ↦ (C.pi n S.t.1.label.ord_le).meeting (siteNbhd (S.t.1.label.componentInterior X 2) 1))
    (T := S.t.1.label.linkSupport ∪ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2) (F₀ := F₀) (W := fun z ↦ (U z).gauge (k z)⁻¹) (k := k) (J := J) (𝔧 := fun z ↦ S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U z) (J z)) (𝔟 := fun z ↦ S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (U z))
    (e₀ := e₀) (a := 16) (by norm_num) (by rw [hsup.label.c₁₂_eq]; exact K.Wc.c₁₂_pos) hAB
    (fun q hq r hr x hx ↦ (Label.AreSmallOld.siteNbhd_subset_linkSupport_of_mem_enl S.A.E hsup.label_domain hroom hq hr hx).trans subset_union_left)
    (fun s' hs' ↦ (hex s' hs').1) (fun s' hs' ↦ (hex s' hs').2) (by rw [← hFc, ← hFg]; funext μ x; exact F₀.gauge_inv_pairConfig μ x) hFg.symm (fun μ x ↦ (hFe μ x).symm)
    hWm (hkm.mono fun z hz x ↦ GaugeGroup.complexified_le_lieCStabilizer hG (hz x)) hJm h𝔟m hWA hkA hJA h𝔧A h𝔟A
  have hFU (z : 𝓔) : (F z).pairConfig = U z := by rw [PairFrame.pairConfig, (hF₂ z).1, (hF₂ z).2.1, gauge_gauge_inv_eq]
  have hFJ (z : 𝓔) : (F z).pairEntry (C.spacing 0 : ℂ) = J z := funext fun μ ↦ funext fun x ↦ (hF₂ z).2.2 μ x
  refine ⟨F, hF₁, fun z ↦ ⟨(hF₂ z).2.1, hFU z, (hF₂ z).2.2⟩, ?_, fun s₀ hs₀ μ x ↦ ?_⟩
  · filter_upwards [hWm, hF₃] with z h₁ h₂
    refine ⟨fun μ x ↦ by rw [(hF₂ z).1]; exact h₁ μ x, fun s hs ↦ ?_⟩
    rw [hFU z, hFJ z]
    exact h₂ (pieceParameters D s).s₁ (hpar s hs)
  · have h₁ : s₀ 0 ∈ ball (0 : (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp S.A.κ) := by
      rw [S.hκ]
      exact mem_ball_zero_iff.2 ((norm_le_pi_norm s₀ 0).trans_lt (mem_ball_zero_iff.1 hs₀))
    have h₂ : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × 𝓔 ↦ (q.1 0, q.2)) (s₀, e₀) :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ (C.pi n S.t.1.label.ord_le).Idx → ℂ) 0).comp (ContinuousLinearMap.fst ℂ (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) 𝓔)).prod (ContinuousLinearMap.snd ℂ (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) 𝓔)).analyticAt _
    have h₃ : (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × 𝓔 ↦ S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams D.Y₂ (pieceParameters D q.1).s₁ S.A.E.label (V₀ q.2) (F q.2) μ x) =
        fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × 𝓔 ↦ (S.t.1.label.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).paramCubeSourceField S.A.E.label (S.t.1.label.labelFieldCentre S.ξ.treated D.Y₂) ((Cubes.shrink 1 D.Y₂).piecewise (q.1 0) 0) (F q.2)
          (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U q.2) (J q.2)) (S.t.1.label.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ q.2) (U q.2)) μ x := funext fun q ↦ by
      rw [Label.AreSmallOld.thirdField, hFU q.2, hFJ q.2]
      rfl
    rw [h₃]
    exact (hF₄ (s₀ 0) h₁ μ x).fun_comp_of_eq (f := fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × 𝓔 ↦ (q.1 0, q.2)) h₂ rfl

/-- **The third field along the family of an operation** (Core, `prop:membership-operation`, its third field; `prop:chain-membership`(iii), `prop:parameter-field`(iii), (vii)): there is `r_s > 0`, depending on `G` and `L` only, with the following property for small couplings. Let the glued pair at a point `iy` of the segment have a frame `F₀` with the transformation `𝗄₂`, which is bounded on `Y₂`, whose configuration is `e^{ia₀A}` with `a_h‖A‖ ≤ r_s` near the surface of `𝒲₂`, and in which the field `𝐇₁` is defined with data small up to the factor `32` for all parameters `|s| < e^{κ₁}`. Then the glued pairs of the family have frames with the transformations `𝗄₂(z)` and with the frame `F₀` at `iy`, in which for `z` near `iy` the field is defined with data small up to the factor `16`, with values of the configuration in `G^c`, and `𝐇₁` is holomorphic in `(s, z)` at `(s₀, iy)`. -/
theorem forSmall_thirdFrames [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ rs > (0 : ℝ), ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ K.AreWalkNumbers 0 → ∀ L : S.SecondLink,
      (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) →
      (∃ tΛ : ℝ, S.ℓ.IsSecondBoxes (S.op n) S.ξ.treated S.D.Y₂ ((1 + K.ν.βd) / 2) tΛ S.centre.base.toConfig L.h₀ L.v₀ L.A₀) →
      (∃ Cb : ℝ, S.toOperationSetting.IsArgumentFamily Cb S.𝒟 S.Yp (S.v Complex.I).f S.p S.Pz S.Fz) → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (∀ X, ∀ hX : X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → (∃ ϑ : ℝ, (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n) ϑ) ∧
        ∀ b ∈ C.bondsWithin n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X), C.IsAverageDefined n S.ℓ.ord_le (S.v (y * Complex.I)).F.pairConfig b) →
      let U₂ : Config N C.size := (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig
      let V₀ : ℂ → ComplexData N C.toScales := fun z ↦ S.centre.pairLabelData S.ops S.ξ.treated (S.args z) S.Y₂
      let k : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ := fun z ↦ S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ L.v₀ (L.k₂ z)
      let U : ℂ → Config N C.size := fun z ↦ S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂
      let J : ℂ → Form1 N C.size := fun z ↦ S.ℓ.cutPairEntry S.ops S.ξ.treated S.A.𝔫.cubeTest.hG (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) (S.config₂ z) U₂ (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.config₂ z))
      ∀ F₀ : PairFrame N C.size, F₀.gauge = k ((y : ℂ) * Complex.I) → F₀.pairConfig = U ((y : ℂ) * Complex.I) → (∀ μ x, F₀.pairEntry (C.spacing 0 : ℂ) μ x = J ((y : ℂ) * Complex.I) μ x) → F₀.IsBoundedOn G ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂) →
      (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (S.ℓ.surfaceSites S.ops S.ξ.treated S.D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), F₀.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing ((S.op n).oldOrder n) * ‖A b.1 b.2‖ ≤ rs) →
      (∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
        (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F₀ (Cubes.shrink 1 S.D.Y₂) ∧
        (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F₀ 32
          (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F₀.pairConfig (F₀.pairEntry (C.spacing 0 : ℂ))) (S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ ((y : ℂ) * Complex.I)) F₀.pairConfig)) →
      ∃ F : ℂ → PairFrame N C.size, F ((y : ℂ) * Complex.I) = F₀ ∧
        (∀ z, (F z).gauge = k z ∧ (F z).pairConfig = U z ∧ ∀ μ x, (F z).pairEntry (C.spacing 0 : ℂ) μ x = J z μ x) ∧
        (∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), (∀ μ x, (F z).config μ x ∈ G.complexified) ∧ ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
          (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ (F z) (Cubes.shrink 1 S.D.Y₂) ∧
          (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ (F z) 16
            (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (F z).pairConfig ((F z).pairEntry (C.spacing 0 : ℂ))) (S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (F z).pairConfig)) ∧
        ∀ s₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), ∀ μ x,
          AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) × ℂ ↦ S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ (pieceParameters S.D q.1).s₁ S.A.E.label (V₀ q.2) (F q.2) μ x) (s₀, (y : ℂ) * Complex.I) := by
  classical
  obtain ⟨rs, hrs, Hfr⟩ := OperationSetting.exists_thirdFrames B
  obtain ⟨D₃, -, Hc⟩ : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink → ∀ U₂ : Config N C.size, S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ →
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ (eW : ℕ) (hw : eW ≤ C.eM) (c : LBond (S.ℓ.toDomainSeq.reblock eW hw).toSeqDom), (C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ S.Y₂ →
          S.ℓ.thirdFieldRows hw S.ξ.treated (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) c ∈ G.lieC ∧
            c.ac * ‖S.ℓ.thirdFieldRows hw S.ξ.treated (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) c‖ ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) := forSmall_thirdConstraint B
  obtain ⟨Cu, -, Hi⟩ : ∃ Cu : ℝ, 0 ≤ Cu ∧ ForSmallOperations B fun {_ _ _ _ _ _ _ n} S ↦ (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) →
        S.A.h𝒳.IsInnerRegular S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField (Cu * S.aStar) ∧ S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig := forSmall_innerConfig B
  have hd₀ : 0 < (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by positivity
  refine ⟨rs, hrs, (((OperationFamily.forSmall_constants B 0 (c₀ := secondLinkRadius B.hr B.hG B.L / ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1))) (div_pos (secondLinkRadius_pos B.hr B.hG B.L) hd₀)).and (forSmall_analyticAt_thirdConstraint B)).and (Hc.and Hi)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨hM, _, hε⟩, Hrow⟩, Hc, Hi⟩ hW L hreg ⟨tΛ, hbx⟩ ⟨Cb, hA⟩ y hy hbox U₂ V₀ k U J F₀ hFg hFc hFe hFB hFS hF₀
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := le_trans (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hL₀) hM
  have hG : G.LieInput := S.A.𝔫.cubeTest.hG
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hU₂ : S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ := (Hi hreg).2
  have hWY : S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) = S.setting₂.Y := by
    change _ = (S.Y₂ \ S.ℓ.chainNbhd S.ops S.ξ.treated 2) ∩ S.ℓ.linkSupport
    ext z
    simp only [Label.chainOuterRegion, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, _root_.and_assoc]
  -- the values of the pairs near the point
  have hU₂m : ∀ μ x, U₂ μ x ∈ G.complexified := fun μ x ↦ G.carrier_le_complexified (GField.isGField_toConfig _ μ x)
  have hcm : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, S.config₂ z μ x ∈ G.complexified := L.eventually_config₂_mem_complexified hMc ((le_div_iff₀' hd₀).1 hε) hA.nonempty hy
  have hkm : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x, k z x ∈ G.complexified := (L.near y hy).mono fun z hz x ↦ by
    change (if x ∈ S.setting₂.Y then L.k₂ z x * (S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ x)⁻¹ else 1) ∈ G.complexified
    split_ifs with hx
    · exact G.complexified.mul_mem ((sup_le G.carrier_le_complexified le_rfl) (hz.1.secondConfig.gauge_mem x hx)) (G.complexified.inv_mem (G.carrier_le_complexified (secondFrameGauge_mem hbx.gauge_mem x)))
    · exact G.complexified.one_mem
  -- the pairs are holomorphic where the walks read them
  have hcA : ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (S.config₂ z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := fun b hb ↦ L.analyticAt_config₂ hy (by rw [← hWY]; exact hb)
  have hkA : ∀ x ∈ S.Y₂, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := fun x _ ↦ by
    by_cases hx : x ∈ S.setting₂.Y
    · have e : (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) = fun z ↦ (L.k₂ z x : Matrix (Fin N) (Fin N) ℂ) * (((S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := funext fun z ↦ congrArg Units.val (ite_eq_left hx)
      rw [e]
      exact ((L.analytic y hy).2.2 x hx).fun_mul analyticAt_const
    · have e : (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) = fun _ ↦ ((1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := funext fun z ↦ congrArg Units.val (ite_eq_right hx)
      rw [e]
      exact analyticAt_const
  -- the constraint field
  have h𝔟A : ∀ c : LBond (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ S.Y₂ → AnalyticAt ℂ (fun z ↦ S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (U z) c) ((y : ℂ) * Complex.I) :=
    fun c hc ↦ Hrow L U₂ hU₂ y hy hbox S.A.E.eW S.A.E.eW_le_eM c hc
  have h𝔟m : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ c : LBond (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ S.Y₂ → S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (U z) c ∈ G.lieC := by
    refine Filter.eventually_all.2 fun c ↦ ?_
    by_cases hc : (C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ S.Y₂
    · exact (eventually_mem_lieC hG (f := fun z ↦ S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ z) (U z) c) hy (h𝔟A c hc) fun t ht ↦ (Hc L U₂ hU₂ t ht S.A.E.eW S.A.E.eW_le_eM c hc).1).mono fun _ hz _ ↦ hz
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hc
  exact Hfr S.toOperationSetting hW S.hv.geometry (D := S.D) hpst (U₂ := U₂) hU₂m (𝓔 := ℂ) (c₂ := S.config₂) (V₀ := V₀) (k := k) (e₀ := (y : ℂ) * Complex.I) hcm hkm hcA hkA h𝔟A h𝔟m F₀ hFg hFc hFe hFB hFS hF₀

end CoreLean.WilsonLoop

end
