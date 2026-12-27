module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.OldRegionBoxAction
public import CoreLean.WilsonLoop.Core.PairLayerAverages

/-!
# Three configurations of the Wilson part are moves of their centres — `lem:wilson-configurations`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:wilson-part`, `lem:wilson-configurations`.
For a component `X` the configurations `U_{n,X}(M^n(𝐔))`, `c₃^full` and `U^r_0[𝐔]` are minimisers
about centres of the body.  Let the centres be formed at a gauge field `U` (the common gauge field
of the two pairs of the lemma), and let the averages of `𝐔` be `e^{iB}` times those of `U`, with
`‖B‖ ≤ η`.  Then the three configurations are defined, and each is `(e^{ia₀ℋ}c^r)^w` with the
configuration `c^r` of its centre, where `ℋ`, its first differences and `w - 1` are of the order `η`
in the units of the layers.  At two pairs with the same `U` the two configurations are moves of
the same `c^r`, and so of each other (`DomainSeq.IsLayerMove.exists_relative`).

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMovedConfig_freeConfig`: `U_{n,X}(M^n(𝐔))`,
  at averages of the order `n` near a field `V` with small plaquettes in `X`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMovedConfig_fullConfig`: `c₃^full`, at
  averages near regular data on the layers of the localised new sequence.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMovedConfig_pairBoxConfig`,
  `…exists_isMovedConfig_boxConfig`: `U^r_0[𝐔]` of a component of a label, and for a centre of the
  body, with the factor `M⁷` of `prop:box-pair`(i).

## References

* Core, `def:wilson-part`, `lem:wilson-configurations`, `def:chain-pair`(ii), `eq:box-weight`,
  `prop:box-pair`(i), (ii), `lem:support-moved-minimiser`, `eq:moved-minimiser`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **The centre of the configuration `U^r_0[𝐔]`** (Core, `def:box-pair`(ii), `def:chain-pair`(ii)):
the data of `U^r_0`, that is the straight extension data of `V^r_Λ[U]`, and the field, the radius
and the bound of the centre of the box. -/
def BoxPairCentre.minimiserCentre {C : CubeSystem} {n : ℕ} (z : BoxPairCentre C n G)
    (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) (hn : n ≤ C.k)
    (Z Λ : Finset (Site C.size)) (s : ℝ) (h : LatticeSymm (C.cellNum n)) :
    MinimiserCentre G C.toScales where
  data := cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)
  field := z.field
  radius := z.radius
  bound := z.bound

/-- `U^r_0[𝐔]` is the minimiser about this centre at the straight extension data of `V^r_Λ[𝐔]`
(Core, `def:box-pair`(ii)). -/
theorem CubeTestParams.boxPairConfig_eq_centredMinimiser {C : CubeSystem} {P : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ}
    {h : LatticeSymm (C.cellNum n)} {z : BoxPairCentre C n G} {W : Config N (C.cellNum n)} :
    P.boxPairConfig 𝔱 n hn Z Λ s h z W =
      (P.freeSeq n hn Z).centredMinimiser P.hG Z (z.minimiserCentre P 𝔱 hn Z Λ s h)
        (C.complexStraightData n hn (P.boxPairBackground 𝔱 n hn Z Λ s h z W)) :=
  rfl

/-- **`U_{n,X}(M^n(𝐔))` is a move of its centre** (Core, `lem:wilson-configurations`,
`eq:box-weight`, with `lem:chain-transport`(iii)): there are `c > 0` and `C ≥ 1`, depending on `G`
and `L` only, with the following property.  Let `V` be a gauge field of `T^{(n)}` whose plaquettes
in `X` are at most `ε`, `C'_dε ≤ a^v_1`, `B₃ε ≤ c`, and let the centre be that of the straight
extension data of `V`.  If `M^n(𝐔) = e^{iB}V` on the bonds in `X`, `B` in `𝔤^c`, `‖B‖ ≤ η ≤ C_dε`,
`η ≤ c` and `B₆η ≤ c`, then `U_{n,X}(M^n(𝐔))` is defined and is a move of the field of the centre,
of the size `B₆η`. -/
theorem HasSupportMovedMinimiser.exists_isMovedConfig_freeConfig
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c Cg : ℝ, 0 < c ∧ 1 ≤ Cg ∧ ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {ε : ℝ}, 0 ≤ ε →
      Kd.Cd' * ε ≤ K.a₁v → K.B₃ * ε ≤ c → ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsCentreAt 𝔫.cubeTest.hr
        𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
          (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le V) 𝒵.free →
      ∀ {U : Config N C.size} {η : ℝ}, 0 ≤ η → η ≤ Kd.Cd * ε → η ≤ c → Kd.B₆ * η ≤ c →
      G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) V.toConfig η
        (C.complexAverages U n) →
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsCentredMinimiserDefined
        𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v 𝒵.free
          (C.complexStraightData n ℓ.ord_le (C.complexAverages U n)) ∧
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsMovedConfig 𝒵.free.field
        (Kd.B₆ * η) (Cg * (Kd.B₆ * η)) (𝒵.freeConfig 𝔫 X U) := by
  obtain ⟨c, Cg, hc, hCg, H⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  refine ⟨c, Cg, hc, hCg, ?_⟩
  intro C 𝔫 h𝔫 n ℓ P X 𝒵 ε hε hCd' hBε V hV hZ U η hη hηε hηc hBη hU
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ
  rw [h𝔫.a₀v_eq]
  have hcells := isUnion_cells_unionSites ℓ X
  exact H C.two_le_mT (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl
    (𝔫.cubeTest.freeSeqSupport (heM₁ := h𝔫.eM₁_le) K.R₂_pos h𝔫.cubeTest_M₁_pos h𝔫.R₂_mul_M₁_le
      h𝔫.eMc_le_eM₂ (CubeGrid.isUnion_unionSites X)) hε hCd' hBε
    (𝔫.cubeTest.isRegularData_cubeData_freeSeq hV hε hcells) hZ hη hηε hηc hBη fun i hi b hb ↦ by
      obtain ⟨hb, hbX⟩ := mem_inter.1 hb
      have hin := CubeTestParams.le_of_mem_layerBonds_freeSeq hb
      rw [toComplex_cubeData_apply 𝔫.cubeTest.hr C _ _ hin]
      exact hU.complexStraightData hG hη hcells hin b hbX

/-- **`c₃^full` is a move of its centre** (Core, `lem:wilson-configurations`, `def:wilson-part`):
there are `c > 0` and `C ≥ 1`, depending on `G` and `L` only, with the following property.  Let `V₀`
be data regular with the constant `ε`, `C'_dε ≤ a^v_1`, `B₃ε ≤ c`, for the new sequence localised to
`𝖻_X^{∼2}`, and let the centre be that of `V₀`; the Core has the averages of a gauge field.  If
`M^i(𝐔) = e^{iB}V₀` on the bonds of the layers `i` in the support, `B` in `𝔤^c`,
`‖B‖ ≤ η ≤ C_dε`, `η ≤ c` and `B₆η ≤ c`, then `c₃^full` is defined and is a move of the field of the
centre, of the size `B₆η`. -/
theorem HasSupportMovedMinimiser.exists_isMovedConfig_fullConfig
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c Cg : ℝ, 0 < c ∧ 1 ≤ Cg ∧ ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {ε : ℝ}, 0 ≤ ε →
      Kd.Cd' * ε ≤ K.a₁v → K.B₃ * ε ≤ c → ∀ {V₀ : Data G C.toScales},
      IsRegularData 𝔫.cubeTest.hr (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) V₀ ε →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentreAt 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
          V₀ 𝒵.full →
      ∀ {U : Config N C.size} {η : ℝ}, 0 ≤ η → η ≤ Kd.Cd * ε → η ≤ c → Kd.B₆ * η ≤ c →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn
        ((h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).layerBonds i hi ∩
          C.bondsWithin i hi (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳))
        (V₀.toComplex i) η (C.complexAverages U i)) →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentredMinimiserDefined
        𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝒵.full
          (C.complexAverages U) ∧
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsMovedConfig 𝒵.full.field
        (Kd.B₆ * η) (Cg * (Kd.B₆ * η)) (h𝒳.fullConfig hL 𝔫 X 𝒵 U) := by
  obtain ⟨c, Cg, hc, hCg, H⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  refine ⟨c, Cg, hc, hCg, ?_⟩
  intro C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL X 𝒵 ε hε hCd' hBε V₀ hV₀ hZ U η hη hηε hηc hBη hU
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W, hW⟩ := h𝔟.exists_support_chainNewSeq_eq_chainNewSupport h𝒳 hL
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ
  rw [h𝔫.a₀v_eq]
  rw [AreSmallOld.fullConfig]
  rw [← hW] at hV₀ hZ hU ⊢
  exact H C.two_le_mT (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl
    (W.localisedInter (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi isUnion_bodyDomain)
      (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) h𝔫.cubeTest_M₁_pos h𝔟.R₂_mul_M₁_le)
    hε hCd' hBε hV₀ hZ hη hηε hηc hBη hU

/-- **`U^r_0[𝐔]` of a component of a label is a move of its centre** (Core,
`lem:wilson-configurations`, `prop:box-pair`(i), (ii)): let `c₉`, `B₈` be numbers of
`prop:free-data`, `c₁₀` a number of `prop:box-general`, and `c₁₀'`, `c₁₄`, `C₂₄` numbers of
`prop:box-pair`.  For every `α₀ > 0` there are `0 < c₁₀'' ≤ min (c₁₀, c₁₀')`, `c > 0` and `C ≥ 1`
with the following property.  Let `ε` satisfy `eq:box-general-smallness` with `c₁₀''` and
`C₂₄M⁷ε ≤ c`, and let `V` be a gauge field of `T^{(n)}` whose plaquettes in `X` are at most `ε`.  If
`W = e^{i𝔠}V` on the bonds in `X` with no end in `Λ_X`, `𝔠` in `𝔤^c`, `‖𝔠‖ ≤ r_⋄ ≤ ε`, then the
objects of the box at the averages `W` are defined about the centre of `V`; the field `U^r_0` of
the centre is regular in `X` with a number `α ≤ α₀`; and `U^r_0[𝐔]` is a move of it, of the size
`2B₆C₂₄M⁷r_⋄`, at all the sites.  `prop:box-pair`(ii) has the bounds in `Λ_X` only. -/
theorem HasSupportMovedMinimiser.exists_isMovedConfig_pairBoxConfig
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) {α₀ : ℝ}
    (hα₀ : 0 < α₀) :
    ∃ c₁₀'' c Cg : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧ 1 ≤ Cg ∧
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesAxialOrMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P.toOperationParams X →
      ∀ {ε rc : ℝ}, 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) {W : Config N (C.cellNum n)}, G.IsMoveOn (C.outerBonds n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig rc W →
      𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) W ∧
      (∃ α : ℝ, 0 ≤ α ∧ α ≤ α₀ ∧ SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V).field ∈
          regularFields (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
            ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG α) ∧
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsMovedConfig
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V).field
          (Kd.B₆ * (2 * (C₂₄ * (C.M : ℝ) ^ 7 * rc)))
          (Cg * (Kd.B₆ * (2 * (C₂₄ * (C.M : ℝ) ^ 7 * rc))))
            (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V W) := by
  obtain ⟨c₁, Cg, hc₁, hCg, H⟩ := DomainSeq.exists_isMovedConfig_centredMinimiser (N := N) hG L
  obtain ⟨a₁, b₁, D, ha₁, ha₁', hb₁, -, H₁⟩ :=
    hb.exists_boxPairData Kd hMc hc (lt_min hc₁ hα₀)
  obtain ⟨a₂, ha₂, ha₂', H₂⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb
  obtain ⟨b₂, hb₂, H₃⟩ := hbox.exists_isMoveOn_boxPairBackgroundAt (zero_le_one.trans hC₂₄)
  have hB₆ := Kd.B₆_nonneg
  have hrad : 0 < Kd.trivialRadius K.a₁v := mul_pos (zero_lt_one.trans_le Kd.one_le_Cd)
    (div_pos K.a₁v_pos (by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]))
  refine ⟨min (min a₁ a₂) c₁₀', min (min b₁ b₂) (min c₁₄
    (min (Kd.trivialRadius K.a₁v) c₁ / (2 * (Kd.B₆ + 1)))), Cg, by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans ha₁'), min_le_right _ _, by positivity, hCg,
    ?_⟩
  intro C 𝔫 h𝔫 h𝔱 n ℓ P X hX ε rc hrc hrcε h16 h5 hsm V hV R W hU
  have hε := hrc.trans_le hrcε
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱
  simp only [le_min_iff] at hsm
  obtain ⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩ := hsm
  rw [le_div_iff₀ (by positivity)] at hs₄
  obtain ⟨hs₄, hs₅⟩ := le_min_iff.1 hs₄
  have hx₀ : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
  have hs₁' : (C.M : ℝ) ^ 7 * ε ≤ b₁ :=
    (le_mul_of_one_le_left hx₀ hC₂₄).trans ((mul_assoc _ _ _).symm.trans_le hs₁)
  have hle₁ : min (min a₁ a₂) c₁₀' ≤ a₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : min (min a₁ a₂) c₁₀' ≤ a₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hle₃ : min (min a₁ a₂) c₁₀' ≤ c₁₀' := min_le_right _ _
  have h28 : 28 ≤ C.L := h𝔫.L_eq ▸ hL28
  have hzc := (H₂ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) V hV R).1
  obtain ⟨hcol, ⟨α, hα, hαc, hreg⟩, -⟩ := H₁ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ n ℓ P X
    hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) hs₁' V hV R hzc _
      (hU.mono subset_rfl hrcε)
  have hBr := H₃ C h28 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX ε rc hrc
    hrcε (h16.trans (by linarith)) (h5.trans (by linarith)) hs₃ hs₂ V hV R _ hU
  have hdef := (hbox C h28 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) hs₃ V hV R _
      (hU.mono subset_rfl hrcε)).isBoxPairDefined
  obtain ⟨z, hz⟩ : ∃ z, z = ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V :=
    ⟨_, rfl⟩
  rw [← hz] at hzc hreg hBr hdef
  have hη₀ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * rc := by positivity
  have hηε : C₂₄ * (C.M : ℝ) ^ 7 * rc ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by gcongr
  have hBη : 0 ≤ Kd.B₆ * (C₂₄ * (C.M : ℝ) ^ 7 * rc) := mul_nonneg hB₆ hη₀
  have hBη' := mul_le_mul_of_nonneg_left hηε hB₆
  have hrad' : z.radius = Kd.trivialRadius K.a₁v := by rw [hz]; rfl
  have hbd : z.bound = Kd.B₆ := by rw [hz]; rfl
  have hout : z.outer = V := by rw [hz]; rfl
  rw [boxPairBackgroundAt, ← hout, hzc.boxPairBackground_eq] at hBr
  have key := (H h𝔫.L_eq C.two_le_mT hzc.toIsLandauSetting.uniqueness.two_mul_L_le hcol
    (Z := z.minimiserCentre 𝔫.cubeTest 𝔫.𝔱 ℓ.ord_le _ _ _ _) hzc.isBase
    (hB₆.trans_eq hbd.symm) hα (hαc.trans (min_le_left _ _)) hreg
    (V := C.complexStraightData n ℓ.ord_le (ℓ.boxPairBackgroundAt P X 𝔫 R
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) z W))
    (η := 2 * (C₂₄ * (C.M : ℝ) ^ 7 * rc)) (by positivity)
    (le_trans (by nlinarith) hrad'.ge) (by nlinarith)
    ((congrArg (· * _) hbd).trans_le (by nlinarith)) fun i hi b hb ↦ by
      obtain ⟨hb, hbX⟩ := mem_inter.1 hb
      have hin := CubeTestParams.le_of_mem_layerBonds_freeSeq hb
      rw [BoxPairCentre.minimiserCentre, toComplex_cubeData_apply 𝔫.cubeTest.hr C _ _ hin]
      exact hBr.complexStraightData hG (by positivity) (isUnion_cells_unionSites ℓ X) hin b hbX).2
  rw [Label.pairBoxConfig, ← hz]
  refine ⟨hdef, ⟨α, hα, hαc.trans (min_le_right _ _), hreg⟩, ?_⟩
  rw [show (z.minimiserCentre 𝔫.cubeTest 𝔫.𝔱 ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (LatticeSymm.ofSignedPerm R)).bound = Kd.B₆ from hbd] at key
  exact key

/-- **`U^r_0[𝐔]` is a move of its centre on `X`** (Core, `lem:wilson-configurations`,
`prop:box-pair`(i), (ii)), the preceding statement for a centre of the body: let
`c₉`, `B₈` be numbers of `prop:free-data`, `c₁₀` a number of `prop:box-general`, and `c₁₀'`, `c₁₄`,
`C₂₄` numbers of `prop:box-pair`.  There are
`0 < c₁₀'' ≤ min (c₁₀, c₁₀')`, `c > 0` and `C ≥ 1` with the following property.  Let `ε` satisfy
`eq:box-general-smallness` with `c₁₀''` and `C₂₄M⁷ε ≤ c`, let `V` be a gauge field of `T^{(n)}`
whose plaquettes in `X` are at most `ε`, and let the centre of the box be that of `V`.  If
`M^n(𝐔) = e^{i𝔠}V` on the bonds in `X` with no end in `Λ_X`, `𝔠` in `𝔤^c`, `‖𝔠‖ ≤ r_⋄ ≤ ε`, then the
objects of the box at `𝐔` are defined, and `U^r_0[𝐔]` is a move of the field `U^r_0` of the centre,
of the size `2B₆C₂₄M⁷r_⋄`, at all the sites.  `prop:box-pair`(ii) has the bounds in `Λ_X` only. -/
theorem HasSupportMovedMinimiser.exists_isMovedConfig_boxConfig
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    ∃ c₁₀'' c Cg : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧ 1 ≤ Cg ∧
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesAxialOrMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P.toOperationParams X →
      ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {ε rc : ℝ}, 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)},
      𝒵.box X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V →
      ∀ {U : Config N C.size}, G.IsMoveOn (C.outerBonds n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig rc
          (C.complexAverages U n) →
      𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (LatticeSymm.ofSignedPerm (R X)) (𝒵.box X) (C.complexAverages U n) ∧
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsMovedConfig
        (𝒵.box X).field (Kd.B₆ * (2 * (C₂₄ * (C.M : ℝ) ^ 7 * rc)))
          (Cg * (Kd.B₆ * (2 * (C₂₄ * (C.M : ℝ) ^ 7 * rc))))
            (𝒵.boxConfig 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X U) := by
  obtain ⟨c₁₀'', c, Cg, h₁, h₂, h₃, h₄, h₅, H⟩ :=
    hS.exists_isMovedConfig_pairBoxConfig hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox one_pos
  refine ⟨c₁₀'', c, Cg, h₁, h₂, h₃, h₄, h₅, ?_⟩
  intro C 𝔫 h𝔫 h𝔱 n ℓ P X hX 𝒵 ε rc hrc hrcε h16 h5 hsm V hV R hz U hU
  obtain ⟨hdef, -, hm⟩ := H h𝔫 h𝔱 hX hrc hrcε h16 h5 hsm hV (R X) hU
  rw [BodyCentre.boxConfig, hz]
  exact ⟨hdef, hm⟩

end CoreLean.WilsonLoop
