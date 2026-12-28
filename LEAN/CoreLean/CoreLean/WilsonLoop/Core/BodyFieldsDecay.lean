module

public import CoreLean.WilsonLoop.Core.BodyChainReal
public import CoreLean.WilsonLoop.Core.BodyFormsDecay
public import CoreLean.WilsonLoop.Core.ChainFieldsTrivial

/-!
# The fields of the chain of the body at a real pair

The bound of `ω'_T` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:lumped-real`) reads the
fields `𝐇₃`, `𝐇₂`, `𝐇₁` of the chain of the body on the outer bonds of its links only, which lie off
`X^{∼1}`.  There the fields are small, as they decay from the treated components
(`lem:kept-anchors`(i)):

`a_n ‖𝐇_i‖ ≤ K_𝐇 e^{-½δ₅MR_n}`, `K_𝐇` a multiple of `c₁₂`.

This file proves this for the fields of `Core/WilsonPartFields.lean` at a real pair.  The three
theorems on the decay (`Label.AreSmallOld.unitDecaysFrom_firstField` and its companions) take a
frame over a gauge field.  At a real pair the frames are gauge fields themselves near the set in
question, since the pair, `c₃` and `c₂` have values in `G` there, so that this is no hypothesis.

## Main definitions

* `CoreLean.WilsonLoop.LocalisationWalkConstants.chainFieldConst`: the number `K_𝐇`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.AreRealBodyFields`: the fields of the chain of the body are
  defined at a real pair, in frames whose transformations have values in `G`.

## Main statements

* `CoreLean.WilsonLoop.PairFrame.exists_isOverOn_of_mem`: a real frame is over a gauge field.
* `CoreLean.WilsonLoop.Label.AreSmallOld.AreRealBodyFields.spacing_mul_norm_le`: the bound of the
  three fields.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasRealBodyLinks.exists_areBodyLinksReal_bodyFields`: the
  links of the body are real with this bound of the forms.
* `CoreLean.WilsonLoop.Label.AreSmallOld.areRealBodyFields_one`: the conditions hold at the trivial
  pair.

## References

* Core, `lem:kept-anchors`(i), `def:chain-fields`, `prop:membership-operation`,
  `lem:component-hypotheses`, `eq:cut-source-supposition`, `prop:lumped-real`.
-/

@[expose] public section

open Finset

open scoped CoreLean.WilsonLoop.Label Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal

variable {N : ℕ} {G : GaugeGroup N}

/-- **A real frame is over a gauge field** (Core, `def:chain-fields`): if the transformation of a
frame and the configuration of its pair have values in `G` at the bonds from the sites of `V`, the
configuration of the frame is a gauge field there, with the form `0`. -/
theorem PairFrame.exists_isOverOn_of_mem {C : CubeSystem} {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    (D : DomainSeq C.toScales e he R) {F : PairFrame N C.size} {V : Finset (Site C.size)}
    (hg : ∀ x ∈ V, F.gauge x ∈ G.carrier) (hg' : ∀ x ∈ V, ∀ μ, F.gauge (x + unit _ μ) ∈ G.carrier)
    (hF : ∀ x ∈ V, ∀ μ, F.pairConfig μ x ∈ G.carrier) :
    ∃ U : GField G C.size, F.IsOverOn D U.toConfig 0 0 V := by
  classical
  refine ⟨fun μ x ↦ if h : F.config μ x ∈ G.carrier then ⟨_, h⟩ else 1, fun x hx μ ↦ ?_,
    fun x _ μ ↦ by simp, fun x _ i ↦ by simp [gradU, Dfw, Ad]⟩
  have h : F.config μ x ∈ G.carrier := by
    have := mul_mem (mul_mem (inv_mem (hg x hx)) (hF x hx μ)) (hg' x hx μ)
    simpa [PairFrame.pairConfig, Config.gauge, mul_assoc] using this
  simp [expMul, GField.toConfig, h]

/-- **The number `K_𝐇` of the fields of the chain** (Core, `lem:kept-anchors`(i)), for the numbers
of `prop:parameter-field`: twice `c₁₂` times the number `fieldDecayConst` of the decay, as the
constraint field and the source are both at most `c₁₂e^{-112κ₁}`.  It depends on `L`, `G` and `β_d`
only. -/
def LocalisationWalkConstants.chainFieldConst {L : ℕ} (W : LocalisationWalkConstants L) : ℝ :=
  2 * fieldDecayConst L W.C₁₉ (W.δ / 4) * W.c₁₂

theorem LocalisationWalkConstants.chainFieldConst_nonneg {L : ℕ} (W : LocalisationWalkConstants L) :
    0 ≤ W.chainFieldConst :=
  mul_nonneg (mul_nonneg zero_le_two (fieldDecayConst_nonneg L W.C₁₉_nonneg _))
    W.c₁₂_pos.le

/-- **The trivial localisation of a sequence** (Core, `eq:unit-norms`): the norms of the units read
the sequence only, not its localisation, which is empty here. -/
def LocalisedSetting.ofSeq {S : Scales} {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R) :
    LocalisedSetting he R he R where
  D := D
  D' := D
  Y := ∅
  X := ∅
  Ω_subset _ := Subset.rfl
  unitCube_subset x hx := absurd hx (notMem_empty x)

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The sites near the body off `X^{∼1}`** (Core, `def:wilson-part`): within the side `M a_n` of a
cube of `π_n` from `𝖻_X^{∼k} ∖ X^{∼1}` they lie in `𝖻_X^{∼(k+1)} ∖ X`. -/
theorem mem_bodyDomain_sdiff_unionSites_of_dinf_le {X : Finset (C.pi n ℓ.ord_le).Idx} {k : ℕ}
    {z x : Site C.size} (hz : z ∈ ℓ.bodyDomain X k \ ℓ.componentNbhd X 1)
    (hx : dinf z x ≤ C.M * C.L ^ n) :
    x ∈ ℓ.bodyDomain X (k + 1) \ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨hzB, hzX⟩ := mem_sdiff.1 hz
  refine mem_sdiff.2 ⟨?_, fun h ↦ hzX ?_⟩
  · rw [← enlargeSites_bodyDomain]
    refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨z, hzB, ?_⟩)
    rwa [mul_one, C.pi_side, dinf_comm]
  · refine (C.r n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨x, h, hx.trans ?_⟩)
    rw [mul_one, C.r_side]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by simp [CubeSystem.R, C.L_pos]))

variable [NeZero N] [CompactSpace G.carrier] {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  {κ : ℝ} (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ) (𝔓 : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size)

/-- **The fields of the chain of the body at a real pair** (Core, `lem:component-hypotheses`,
`prop:membership-operation`, `def:chain-fields`), for a frame `𝔓` of the pair with the gauge field
`F`, the families `E` of `prop:parameter-field`, the parameters `t` and the frames `𝔣` of the second
and the third field:

* the fields `𝐇₃`, `𝐇₂`, `𝐇₁` are defined, in the frames of the pairs of the chain, with small
  constraint fields and a small source (`Label.AreSmallOld.IsBodyDefined`,
  `Label.AreSmallOld.AreBodyFrames`); in the Core this is the condition of
  `prop:membership-operation`, which holds at every pair of `𝔈_n(Y; θρ)`
  (`lem:component-hypotheses`(i)), by `lem:boundary-field-first` and its two companions;
* the source term of `𝐇₁` decays from the cut at the rate `δ₅`, with a number `ρ` for which
  `e^{112κ₁}ρ ≤ c₁₂` (`eq:cut-source-supposition`, by `lem:cut-source-size`);
* the transformations of the frames have values in `G`, as for the real pairs in the proof of
  `lem:component-hypotheses`(ii). -/
structure AreRealBodyFields (F : GField G C.size) : Prop where
  /-- The configuration of the pair is the gauge field `F`. -/
  pairConfig_eq : 𝔓.pairConfig = F.toConfig
  /-- The fields are defined, with small data. -/
  isBodyDefined : h𝒳.IsBodyDefined hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 1
  /-- The frames are those of the pairs of the chain. -/
  areBodyFrames : h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣
  /-- The transformation of the frame of the pair is real. -/
  gauge_mem : ∀ x ∈ ℓ.bodyDomain X 3, 𝔓.gauge x ∈ G.carrier
  /-- The transformation of the frame of `(c₃, 𝕁₃)` is real. -/
  first_gauge_mem : ∀ x ∈ ℓ.bodyDomain X 2, 𝔣.first.gauge x ∈ G.carrier
  /-- The transformation of the frame of the pair of the third field is real. -/
  second_gauge_mem : ∀ x ∈ ℓ.bodyDomain X 1, 𝔣.second.gauge x ∈ G.carrier
  /-- The source term of the third field decays from the cut. -/
  exists_source_decaysFrom : ∃ ρ : ℝ, 0 ≤ ρ ∧ Real.exp (112 * κ) * ρ ≤ E.label.c₁₂ ∧
    (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom (ℓ.cutSourceNbhd P.toOperationParams 𝒳)
      (𝔣.second.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β
        (E.label.θ / 2) ρ
      ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label
        (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) t.s₁ 𝔣.second
        (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣.second.pairConfig
          (𝔣.second.pairEntry (C.spacing 0 : ℂ))))

variable {h𝒳 hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A field of the chain in a real frame is small off `X^{∼1}`** (Core, `lem:kept-anchors`(i),
`prop:lumped-real`): let the frame `𝔉` have a transformation with values in `G` on
`𝖻_X^{∼(k+1)}`, and let the configuration of its pair have values in `G` on the bonds of
`𝖻_X^{∼(k+1)} ∖ X`.  If the transform of `𝐇` into the frame decays from the treated components at
the rate `δ` with the constant `K`, over every gauge field over which the frame is, then
`a_n‖𝐇‖ ≤ K e^{-δMR_n}` on `𝖻_X^{∼k} ∖ X^{∼1}`. -/
theorem spacing_mul_norm_le_of_real_frame (hX : X ∈ 𝒳) (hM : 3 ≤ C.M) {k : ℕ} (hk : k ≤ 3)
    {e r₀ : ℕ} {he : e ≤ C.mT} [NeZero r₀] {D : DomainSeq C.toScales e he r₀}
    (hD : D.Ω (n + 1) = ∅) (hΩ : ℓ.bodyDomain X k \ ℓ.componentNbhd X 1 ⊆ D.Ω n)
    {𝔉 : PairFrame N C.size} (hg : ∀ x ∈ ℓ.bodyDomain X (k + 1), 𝔉.gauge x ∈ G.carrier)
    (h𝔉 : ∀ b ∈ bondsIn (ℓ.bodyDomain X (k + 1) \ (C.pi n ℓ.ord_le).unionSites X),
      𝔉.pairConfig b.1 b.2 ∈ G.carrier) {β δ K : ℝ} {H : Form1 N C.size}
    (hH : ∀ {U : GField G C.size} {V' : Finset (Site C.size)}, 𝔉.IsOverOn D U.toConfig 0 0 V' →
      (∀ z ∈ ℓ.bodyDomain X k \ ℓ.componentNbhd X 1, ∀ x,
        dinf z x ≤ C.L ^ D.toDomSeq.sc z + 1 → x ∈ V') →
      (LocalisedSetting.ofSeq D).UnitDecaysFrom (h𝒳.chainNewSeq hL)
        (ℓ.bodyDomain X k \ ℓ.componentNbhd X 1) (ℓ.treatedRegion 𝒳) β δ K U.toConfig
          (AdF1 𝔉.gauge⁻¹ H)) :
    ∀ b ∈ bondsIn (ℓ.bodyDomain X k \ ℓ.componentNbhd X 1),
      C.spacing n * ‖H b.1 b.2‖ ≤ K * Real.exp (-(δ * (C.M * C.R n))) := by
  have hLn : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  have hML : 3 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ hM
  have hsc (z : Site C.size) : D.toDomSeq.sc z ≤ n := D.sc_le_of_notMem (by simp [hD])
  have hnear {x : Site C.size}
      (hx : x ∈ siteNbhd (ℓ.bodyDomain X k \ ℓ.componentNbhd X 1) (C.L ^ n + 1)) (μ : Fin 4) :
      x ∈ ℓ.bodyDomain X (k + 1) \ (C.pi n ℓ.ord_le).unionSites X ∧
        x + unit _ μ ∈ ℓ.bodyDomain X (k + 1) \ (C.pi n ℓ.ord_le).unionSites X := by
    obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx
    have h₁ := dinf_triangle (x + unit _ μ) x z
    have h₂ := dinf_add_unit x μ
    exact ⟨mem_bodyDomain_sdiff_unionSites_of_dinf_le hz (by rw [dinf_comm]; omega),
      mem_bodyDomain_sdiff_unionSites_of_dinf_le hz (by rw [dinf_comm]; omega)⟩
  obtain ⟨U, hU⟩ := PairFrame.exists_isOverOn_of_mem D
    (V := siteNbhd (ℓ.bodyDomain X k \ ℓ.componentNbhd X 1) (C.L ^ n + 1))
    (fun x hx ↦ hg x (mem_sdiff.1 (hnear hx 0).1).1)
    (fun x hx μ ↦ hg _ (mem_sdiff.1 (hnear hx μ).2).1)
    (fun x hx μ ↦ h𝔉 (μ, x) (mem_bondsIn.2 (hnear hx μ)))
  intro b hb
  exact h𝒳.spacing_mul_norm_le_of_unitDecaysFrom hX h𝒳.chainNewSeq_Ω_succ hD hk hΩ subset_rfl
    (fun x hx ↦ inv_mem (hg x (bodyDomain_mono (Nat.le_succ k) (mem_sdiff.1 hx).1)))
    (hH hU fun z hz x hx ↦ mem_siteNbhd.2 ⟨z, hz, by
      rw [dinf_comm]
      exact hx.trans (Nat.succ_le_succ (Nat.pow_le_pow_right C.L_pos (hsc z)))⟩) hb

namespace AreRealBodyFields

variable {F F₃ F₂ : GField G C.size} {α γ : ℝ} {L : ℕ} {W : LocalisationWalkConstants L}

/-- **The fields of the chain of the body at a real pair are small off `X^{∼1}`** (Core,
`prop:lumped-real`, `lem:kept-anchors`(i)): for families with the numbers `W` of
`prop:parameter-field` and gauge fields `c₃`, `c₂` (`Label.AreSmallOld.AreBodyConfigsReal`),

`a_n‖𝐇_i‖ ≤ K_𝐇 e^{-½δ₅MR_n}`

on the bonds of `𝖻_X^{∼2} ∖ X^{∼1}` for `𝐇₃`, of `𝖻_X^{∼1} ∖ X^{∼1}` for `𝐇₂` and of
`𝖻_X ∖ X^{∼1}` for `𝐇₁`. -/
theorem spacing_mul_norm_le (h : h𝒳.AreRealBodyFields hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 F) (hX : X ∈ 𝒳)
    (hCL : C.L = L) (hE : E.IsSupplied W γ)
    (hF : h𝒳.AreBodyConfigsReal hL 𝔫 R s X 𝒵 f F.toConfig
      (h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣) (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣)
      (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 t) F₃ F₂ α) :
    (∀ b ∈ bondsIn (ℓ.bodyDomain X 2 \ ℓ.componentNbhd X 1),
      C.spacing n * ‖h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 t b.1 b.2‖ ≤
        W.chainFieldConst * Real.exp (-(W.rates.δ₅ / 2 * (C.M * C.R n)))) ∧
    (∀ b ∈ bondsIn (ℓ.bodyDomain X 1 \ ℓ.componentNbhd X 1),
      C.spacing n * ‖h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 b.1 b.2‖ ≤
        W.chainFieldConst * Real.exp (-(W.rates.δ₅ / 2 * (C.M * C.R n)))) ∧
    ∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
      C.spacing n * ‖h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 b.1 b.2‖ ≤
        W.chainFieldConst * Real.exp (-(W.rates.δ₅ / 2 * (C.M * C.R n))) := by
  subst hCL
  have hM : 3 ≤ C.M := by
    have h₁ := C.pow_eMc_le_M hL 𝔫.toBoundaryParams.eMc_add_two_le
    have h₂ := Nat.pow_pos (n := 𝔫.toBoundaryParams.eMc) C.L_pos
    omega
  have hTT (k : ℕ) : ℓ.bodyDomain X k \ ℓ.componentNbhd X 1 ⊆
      ℓ.bodyDomain X k \ ℓ.componentInterior X 2 :=
    sdiff_subset_sdiff subset_rfl
      ((componentInterior_subset X).trans (ℓ.unionSites_subset_componentNbhd X))
  have hrate : W.δ / 4 / 4 = W.rates.δ₅ / 2 := by
    change W.δ / 4 / 4 = W.δ / 4 / 2 / 2
    ring
  have hK := fieldDecayConst_nonneg C.L W.C₁₉_nonneg (W.δ / 4)
  have hc := W.c₁₂_pos.le
  have hconst : fieldDecayConst C.L W.C₁₉ (W.δ / 4) * (W.c₁₂ / 1) ≤ W.chainFieldConst := by
    rw [LocalisationWalkConstants.chainFieldConst, div_one]
    nlinarith [mul_nonneg hK hc]
  have mono {A K K' : ℝ} (hK : K ≤ K') (hA : A ≤ K * Real.exp (-(W.δ / 4 / 4 * (C.M * C.R n)))) :
      A ≤ K' * Real.exp (-(W.rates.δ₅ / 2 * (C.M * C.R n))) := by
    rw [← hrate]
    exact hA.trans (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _))
  refine ⟨fun b hb ↦ mono hconst ?_, fun b hb ↦ mono hconst ?_, fun b hb ↦
    mono (K := fieldDecayConst C.L W.C₁₉ (W.δ / 4) * (W.c₁₂ / 1 + W.c₁₂)) ?_ ?_⟩
  · rw [← hE.new.C₁₉_eq, ← hE.new.c₁₂_eq, ← hE.new.θ_eq]
    refine h𝒳.spacing_mul_norm_le_of_real_frame hX hM (by norm_num)
      (D := newWalkSeq[h𝒳, hL, E.eW_le_eM]) (h𝒳.chainNewSeq_Ω_succ (hL := hL)) ?_ h.gauge_mem
      (fun b _ ↦ by rw [h.pairConfig_eq]; exact (F b.1 b.2).2) (β := E.new.β)
      (fun hU hV ↦ unitDecaysFrom_firstField rfl (GField.isGaugeField_toConfig _)
        (by rw [hE.new.β_eq]; norm_num) zero_le_one hU hV h.isBodyDefined.first le_rfl
          h.isBodyDefined.first_small) b hb
    exact (hTT 2).trans (((h𝒳.isBodySeq_newSeqOn hX 𝔫.toBoundaryParams hL (k := 3)
      le_rfl).bodyDomain_sdiff_subset_Ω hL).trans (DomainSeq.localisedSeq_Ω_subset n))
  · rw [← hE.outer.C₁₉_eq, ← hE.outer.c₁₂_eq, ← hE.outer.θ_eq]
    refine h𝒳.spacing_mul_norm_le_of_real_frame hX hM (by norm_num)
      (D := outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le])
      (AreSmallOld.chainOuterSeq_Ω_succ 𝔫.toBoundaryParams.M₁_le
        𝔫.toBoundaryParams.eMc_add_two_le) ?_ h.first_gauge_mem
      (fun b hb ↦ ?_) (β := E.outer.β)
      (fun hU hV ↦ unitDecaysFrom_secondField rfl (GField.isGaugeField_toConfig _)
        (by rw [hE.outer.β_eq]; norm_num) zero_le_one hU hV h.isBodyDefined.second le_rfl
          h.isBodyDefined.second_small) b hb
    · exact (hTT 1).trans (((h𝒳.isBodySeq_outerSeqOn hX 𝔫.toBoundaryParams hL (k := 2)
        (by norm_num)).bodyDomain_sdiff_subset_Ω hL).trans (DomainSeq.localisedSeq_Ω_subset n))
    · have hb' := bondsIn_mono sdiff_subset hb
      have h₁ := h.areBodyFrames.first_config b hb'
      rw [bodyFirstConfig, h.pairConfig_eq] at h₁
      refine h₁.trans (hF.first.eq b (bondsIn_mono (subset_inter subset_rfl
        (h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num))) hb')) ▸ (F₃ b.1 b.2).2
  · rw [LocalisationWalkConstants.chainFieldConst, div_one]
    exact le_of_eq (by ring)
  · obtain ⟨ρ, hρ, hρc, hdec⟩ := h.exists_source_decaysFrom
    rw [hE.label.c₁₂_eq] at hρc
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right hρc _) hK) (Real.exp_nonneg _))
    rw [← hE.label.C₁₉_eq, ← hE.label.c₁₂_eq, ← hE.label.θ_eq]
    refine h𝒳.spacing_mul_norm_le_of_real_frame hX hM (by norm_num)
      (D := ℓ.toDomainSeq.reblock E.eW E.eW_le_eM) (ℓ.Ω_of_lt _ n.lt_succ_self) ?_
      h.second_gauge_mem (fun b hb ↦ ?_) (β := E.label.β)
      (fun hU hV ↦ unitDecaysFrom_thirdField rfl (GField.isGaugeField_toConfig _)
        (by rw [hE.label.β_eq]; norm_num) zero_le_one hU hV h.isBodyDefined.third le_rfl
          h.isBodyDefined.third_small hρ hdec) b hb
    · exact (hTT 0).trans ((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3))
    · have hsupp := (sdiff_subset_sdiff subset_rfl (componentInterior_subset X)).trans
        (h𝒳.bodyDomain_sdiff_subset_secondSupport hX (le_refl 1) (by norm_num))
      have hbY := bondsIn_mono hsupp hb
      have h₁ := (h.areBodyFrames.second_config b (bondsIn_mono sdiff_subset hb)).trans
        (eqOnBondsIn_cutPairConfig b (bondsIn_mono (inter_subset_right.trans inter_subset_left)
          hbY))
      rw [bodySecondConfig, h.pairConfig_eq] at h₁
      exact h₁.trans (hF.second.eq b hbY) ▸ (F₂ b.1 b.2).2

end AreRealBodyFields

/-- **The links of the body at a real pair, with small forms** (Core, `prop:lumped-real`,
`lem:kept-anchors`(i)): if the centres and the links of the body are real for every bound of the
forms, then for the fields of the chain they are real with the bound `K_𝐇 e^{-½δ₅MR_n}`. -/
theorem HasRealBodyLinks.exists_areBodyLinksReal_bodyFields {F : GField G C.size} {c α γ : ℝ}
    {L : ℕ} {W : LocalisationWalkConstants L}
    (H : h𝒳.HasRealBodyLinks hL 𝔫 R s X 𝒵 f (h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣)
      (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣) (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 t) F c α)
    (h : h𝒳.AreRealBodyFields hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 F) (hX : X ∈ 𝒳) (hCL : C.L = L)
    (hE : E.IsSupplied W γ)
    (h₁ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
      h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣 b.1 b.2 ∈ G.lie) :
    ∃ F₃ F₂ : GField G C.size, h𝒳.AreBodyLinksReal hL 𝔫 R s X 𝒵 f
      (h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣) (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣)
      (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 t) F F₃ F₂ α
      (W.chainFieldConst * Real.exp (-(W.rates.δ₅ / 2 * (C.M * C.R n)))) := by
  obtain ⟨F₃, F₂, H⟩ := H.exists_areBodyLinksReal
  -- some bound of the forms exists, as the lattice is finite
  have hfin (A : Form1 N C.size) : ∃ M : ℝ, ∀ b : Fin 4 × Site C.size,
      C.spacing n * ‖A b.1 b.2‖ ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun b : Fin 4 × Site C.size ↦
      C.spacing n * ‖A b.1 b.2‖).bddAbove
    exact ⟨M, fun b ↦ hM ⟨b, rfl⟩⟩
  obtain ⟨M₃, hM₃⟩ := hfin (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E 𝔓 t)
  obtain ⟨M₂, hM₂⟩ := hfin (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣)
  obtain ⟨M₁, hM₁⟩ := hfin (h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E 𝔓 f t 𝔣)
  obtain ⟨b₃, b₂, b₁⟩ := h.spacing_mul_norm_le hX hCL hE (H (h := max M₃ (max M₂ M₁))
    (fun b _ ↦ (hM₃ b).trans (le_max_left _ _))
    (fun b _ ↦ (hM₂ b).trans ((le_max_left _ _).trans (le_max_right _ _)))
    fun b hb ↦ ⟨h₁ b hb, (hM₁ b).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩).toAreBodyConfigsReal
  exact ⟨F₃, F₂, H b₃ b₂ fun b hb ↦ ⟨h₁ b hb, b₁ b hb⟩⟩

/-- **The conditions on the fields of the chain hold at the trivial pair** (Core,
`def:chain-fields`), with the trivial frames, at a trivial centre and for every admissible value of
the parameters. -/
theorem areRealBodyFields_one (H : 𝒵.IsTrivial h𝒳 hL 𝔫 s) (ha : 0 ≤ 𝔫.cubeTest.a₀v) (hs : 0 ≤ s)
    (ht : ℓ.IsChainParameters P.toOperationParams 𝒳 κ (ℓ.bodyCubes X 3) (ℓ.bodyCubes X 2)
      (ℓ.bodyCubes X 1) t.s₃ t.s₂ t.s₁)
    {L : ℕ} {W : LocalisationWalkConstants L} {γ : ℝ} (hγ : 0 < γ) (hE : E.IsSupplied W γ) :
    h𝒳.AreRealBodyFields hL 𝔫 R s X 𝒵 E (.ofPair 1 0)
      (fun _ ↦ .trivial C n P.toOperationParams G) t (.trivial N C.size) 1 where
  pairConfig_eq := (PairFrame.pairConfig_ofPair _ _).trans GField.toConfig_one.symm
  isBodyDefined := isBodyDefined_one H ha hs zero_le_one ht hγ hE
  areBodyFrames := areBodyFrames_one H ha hs
  gauge_mem _ _ := one_mem _
  first_gauge_mem _ _ := one_mem _
  second_gauge_mem _ _ := one_mem _
  exists_source_decaysFrom := by
    refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [mul_zero, hE.label.c₁₂_eq]
      exact W.c₁₂_pos.le
    · dsimp only [ChainFrames.trivial]
      rw [PairFrame.pairConfig_ofPair, PairFrame.pairEntry_ofPair, smoothPairSource, pairSource_one,
        DomainSeq.cubeForce_zero]
      exact DomainSeq.decaysFrom_zero _ _ _ _ _ le_rfl

end Label.AreSmallOld

end CoreLean.WilsonLoop
