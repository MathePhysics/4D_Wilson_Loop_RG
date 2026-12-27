module

public import CoreLean.WilsonLoop.Core.WilsonPartFields

/-!
# The dependence of the Wilson part on the pair

The first statement of Core `lem:wilson-part`: the Wilson part `𝖶_X(P; f; s)` depends on the pair on
`𝖻_X^{∼3}`, and on the fields of the term in `X` only.  The chain on the domains of the body "reads
the pair on `Y = 𝖻_X^{∼3}` and the fields of the components in `Y₁`, which is `X` alone, and the
configurations of `eq:box-denominator` and `eq:box-weight` read the averages on the bonds of `X`".

## Main definitions

* `Label.AreSmallOld.AgreeOnBody`: two pairs agree on `𝖻_X^{∼3}`, and the fields of the term in `X`.

## Main statements

* `Label.AreSmallOld.wilsonPartOf_congr`: the Wilson part is the same for them.
* `Label.AreSmallOld.bodyFirstField_congr`, `.bodyFirstConfig_congr`, `.bodySecondField_congr`,
  `.bodySecondConfig_congr`, `.bodyThirdField_congr`: the same for `𝐇₃`, `c₃`, `𝐇₂`, `c₂`, `𝐇₁`.

## Implementation notes

* **The induction along the chain.**  `𝐇₃` reads the pair on `𝖻_X^{∼3}`.  So `c₃` is one
  configuration, the frames of `(c₃, 𝕁₃)` are frames of one pair, `𝐇₂` is one form, and in the same
  way `c₂` and `𝐇₁`.
* **The frames.**  That the frames have the same configurations is proved, from
  `Label.AreSmallOld.AreBodyFrames`.  That they write the second entries in the same divergence form
  is a part of `Label.AreSmallOld.AgreeOnBody`: `prop:parameter-field` compares quadruples.
* **The parameters** are those at which the fields are defined
  (`Label.AreSmallOld.IsBodyDefined`), and nothing is stated at the parameters `(1, …, 1)`.

## References

* Core `lem:wilson-part`, `def:wilson-part`, `def:chain-fields`, `prop:parameter-field`(iv), (vi),
  (vii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- Frames with one configuration and one second entry in divergence form are frames of one pair. -/
theorem PairFrame.FormsAgreeOn.agreeOn {m : ℕ} [NeZero m] {G : GaugeGroup N} {X : Finset (Site m)}
    {F F' : PairFrame N m} (h : PairFrame.FormsAgreeOn G X F F')
    (hc : EqOnBondsIn X F.pairConfig F'.pairConfig) : PairFrame.AgreeOn G X F F' where
  toFormsAgreeOn := h
  config μ x h₁ h₂ := hc (μ, x) (mem_bondsIn.2 ⟨h₁, h₂⟩)

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

/-- **The configuration of the pair of the third field on a domain** (Core `def:chain-fields`)
reads `U₂` on the bonds with an end in `𝒲₂` only.  These lie in the components: for a domain `Y`
which contains every component with which it shares a cube, in those in `Y`. -/
theorem eqOnBondsIn_cutPairConfig_congr (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {c U₂ U₂' : Config N C.size}
    (hU : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      b ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) → U₂ b.1 b.2 = U₂' b.1 b.2) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) (ℓ.cutPairConfig P.toOperationParams 𝒳 c U₂)
      (ℓ.cutPairConfig P.toOperationParams 𝒳 c U₂') := by
  intro b hb
  unfold cutPairConfig
  refine ite_congr rfl (fun _ ↦ rfl) fun hbY ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  -- an end `z` of the bond lies in `𝒲₂`, and the bond is within the distance one of `z`
  have hr : 1 ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have key {z : Site C.size} (hz : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (hzY : z ∈ (C.pi n ℓ.ord_le).unionSites Y) (hz₁ : Blocks.dinf b.2 z ≤ 1)
      (hz₂ : Blocks.dinf (b.2 + unit _ b.1) z ≤ 1) : U₂ b.1 b.2 = U₂' b.1 b.2 := by
    obtain ⟨X, hX, hzX, hsub⟩ := h𝒳.exists_siteNbhd_subset_unionSites 𝔟 hL
      (subset_siteNbhd _ _ hz)
    refine hU X hX (hY X hX ⟨_, mem_inter.2 ⟨CubeGrid.mem_unionSites.1
      (componentInterior_subset X hzX), CubeGrid.mem_unionSites.1 hzY⟩⟩) b
        (mem_bondsIn.2 ⟨hsub ?_, hsub ?_⟩) hbY
    · exact mem_siteNbhd.2 ⟨z, mem_singleton_self z, hz₁.trans hr⟩
    · exact mem_siteNbhd.2 ⟨z, mem_singleton_self z, hz₂.trans hr⟩
  have hd : Blocks.dinf (b.2 + unit _ b.1) b.2 ≤ 1 :=
    (Blocks.dinf_comm _ _).trans_le (dinf_self_add_unit _ _)
  by_cases h : b.2 ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
  · exact key h h₁ (by simp) hd
  · refine key (z := b.2 + unit _ b.1) (by_contra fun h' ↦ hbY ?_) h₂
      ((Blocks.dinf_comm _ _).trans_le hd) (by simp)
    exact mem_bondsIn.2 ⟨mem_compl.2 h, mem_compl.2 h'⟩

variable [CompactSpace G.carrier] [NeZero N] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {φ : ℕ → Site C.size → ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {F F' : PairFrame N C.size}
  {f f' : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {t : ℓ.ChainParameters} {𝔣 𝔣' : ChainFrames N C.size}

variable (h𝒳 hL F F' f f' 𝔣 𝔣') in
omit [CompactSpace G.carrier] [NeZero N] in
/-- **Two pairs agree on `𝖻_X^{∼3}`, and the fields of the term agree in `X`** (Core
`lem:wilson-part`): the frames `F` and `F'` are frames of one pair on `𝖻_X^{∼3}`, the fields of the
term agree in `X`, among them the configuration `U₂`, on the bonds in `X` with an end in `𝒲₂`, and
the frames of the pairs of the second and the third field write their second entries in one
divergence form, on `𝖻_X^{∼2}` and on `𝖻_X^∼`.  Nothing is asked of the configurations of the latter
two frames, as these are functions of the pair and the fields
(`Label.AreSmallOld.AreBodyFrames`). -/
structure AgreeOnBody (hX : X ∈ 𝒳) : Prop where
  /-- The pairs agree on `𝖻_X^{∼3}`. -/
  pair : PairFrame.AgreeOn G (ℓ.bodyDomain X 3) F F'
  /-- The fields of the term agree in `X`. -/
  fields : (h𝒳 X hX).FieldsAgree hL (f X) (f' X)
  /-- The configurations `U₂` agree on the bonds in `X` with an end in `𝒲₂`. -/
  inner : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
    b ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) → 𝔣.inner b.1 b.2 = 𝔣'.inner b.1 b.2
  /-- The frames of `(c₃, 𝕁₃)` have one second entry in divergence form on `𝖻_X^{∼2}`. -/
  first : PairFrame.FormsAgreeOn G (ℓ.bodyDomain X 2) 𝔣.first 𝔣'.first
  /-- The frames of the pair of the third field have one second entry in divergence form on
  `𝖻_X^∼`. -/
  second : PairFrame.FormsAgreeOn G (ℓ.bodyDomain X 1) 𝔣.second 𝔣'.second

variable {hX : X ∈ 𝒳} (h : AgreeOnBody h𝒳 hL F F' f f' 𝔣 𝔣' hX)
  (D : h𝒳.IsBodyDefined hL 𝔫 R s X 𝒵 E F f t 𝔣 16)
  (D' : h𝒳.IsBodyDefined hL 𝔫 R s X 𝒵 E F' f' t 𝔣' 1)
include h D D'

/-- **The field `𝐇₃` of the body depends on the pair on `𝖻_X^{∼3}` only** (Core `lem:wilson-part`,
the first statement). -/
theorem bodyFirstField_congr :
    h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F t = h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F' t :=
  firstField_congr (h𝒳.subset_bodyCubes hX le_rfl) D.first D'.first (fun _ _ ↦ rfl) h.pair
    D.first_small D'.first_small

/-- **The configuration `c₃` of the body depends on the pair on `𝖻_X^{∼3}` only** (Core
`lem:wilson-part`, the first statement). -/
theorem bodyFirstConfig_congr :
    h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F f t = h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F' f' t :=
  firstConfig_pairArguments_congr hX (h.pair.eqOnBondsIn.mono (bodyDomain_mono (by norm_num)))
    fun _ _ ↦ by rw [bodyFirstField_congr h D D']

variable (B : h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E F f t 𝔣)
  (B' : h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E F' f' t 𝔣')
include B B'

/-- **The field `𝐇₂` of the body depends on the pair on `𝖻_X^{∼3}` only** (Core `lem:wilson-part`,
the first statement). -/
theorem bodySecondField_congr :
    h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E F f t 𝔣 = h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E F' f' t 𝔣' := by
  have hc : EqOnBondsIn (ℓ.bodyDomain X 2) 𝔣.first.pairConfig 𝔣'.first.pairConfig := by
    refine B.first_config.trans (EqOnBondsIn.trans ?_ B'.first_config.symm)
    rw [bodyFirstConfig_congr h D D']
  refine secondField_congr (h𝒳.subset_bodyCubes hX (by norm_num)) D.second D'.second
    (fun _ _ ↦ rfl) (fun X' hX' hsub b hb ↦ ?_)
    (h.pair.eqOnBondsIn.mono (bodyDomain_mono (by norm_num))) (h.first.agreeOn hc)
    D.second_small D'.second_small
  obtain rfl := h𝒳.eq_of_subset_bodyCubes hX (by norm_num) hX' hsub
  exact cutReference_pairArguments_congr hX
    (h.pair.eqOnBondsIn.mono unionSites_subset_bodyDomain) hb

/-- **The configuration `c₂` of the body depends on the pair on `𝖻_X^{∼3}` only** (Core
`lem:wilson-part`, the first statement). -/
theorem bodySecondConfig_congr :
    h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E F f t 𝔣 =
      h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E F' f' t 𝔣' :=
  secondConfig_pairArguments_congr hX (h.pair.eqOnBondsIn.mono (bodyDomain_mono (by norm_num)))
    (fun _ _ ↦ by rw [bodySecondField_congr h D D' B B'])
    fun _ _ ↦ by rw [bodyFirstField_congr h D D']

/-- **The field `𝐇₁` of the body depends on the pair on `𝖻_X^{∼3}` and on the fields of the term in
`X` only** (Core `lem:wilson-part`, the first statement). -/
theorem bodyThirdField_congr :
    h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E F f t 𝔣 = h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E F' f' t 𝔣' := by
  have hsub := h𝒳.subset_bodyCubes hX (k := 1) (by norm_num)
  have hc : EqOnBondsIn (ℓ.bodyDomain X 1) 𝔣.second.pairConfig 𝔣'.second.pairConfig := by
    refine B.second_config.trans (EqOnBondsIn.trans ?_ B'.second_config.symm)
    rw [bodySecondConfig_congr h D D' B B']
    refine h𝒳.eqOnBondsIn_cutPairConfig_congr 𝔫.toBoundaryParams hL hsub fun X' hX' hs ↦ ?_
    rw [h𝒳.eq_of_subset_bodyCubes hX (by norm_num) hX' hs]
    exact h.inner
  refine thirdField_congr 𝔫.one_le_eMc hsub D.third D'.third (fun _ _ ↦ rfl)
    (fun X' hX' hs i hi b hb hbX ↦ ?_) (h.second.agreeOn hc) D.third_small D'.third_small
  obtain rfl := h𝒳.eq_of_subset_bodyCubes hX (by norm_num) hX' hs
  have hUX := h.pair.eqOnBondsIn.mono (unionSites_subset_bodyDomain (ℓ := ℓ) (X := X') (k := 3))
  refine h𝒳.pairLabelData_apply_congr isUnion_cells_bodyDomain
    (h.pair.eqOnBondsIn.mono (bodyDomain_mono (Nat.zero_le 3))) (fun X'' hX'' ↦ ?_)
    (DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb)
    (Scales.bondsWithin_mono ((componentInterior_subset X').trans unionSites_subset_bodyDomain) hbX)
    fun hbF ↦ h.fields.old i hi b hb ?_
  · rw [h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3), mem_singleton] at hX''
    subst hX''
    exact h𝒳.labelData_pairArguments_congr hX hUX h.fields
  · rwa [h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3), chainNbhd, singleton_biUnion] at hbF

/-- **The Wilson part depends on the pair on `𝖻_X^{∼3}` and on the fields of the term in `X` only**
(Core `lem:wilson-part`, the first statement).  `F` and `F'` are frames of the two pairs, `t` are
the parameters `s`, at which the fields of the chain are defined (`D`, `D'`), and `𝔣`, `𝔣'` are
frames of the pairs of the chain at the two pairs (`B`, `B'`).

The hypotheses can be met together: at the trivial pair there are a centre, parameters and frames
with `D` and `B` (`Label.AreSmallOld.exists_isBodyDefined_areBodyFrames` in
`Core/ChainFieldsTrivial.lean`), and there a pair agrees with itself
(`Label.AreSmallOld.AgreeOnBody.refl`). -/
theorem wilsonPartOf_congr :
    h𝒳.wilsonPartOf hL 𝔫 R s X φ 𝒵 E F f t 𝔣 = h𝒳.wilsonPartOf hL 𝔫 R s X φ 𝒵 E F' f' t 𝔣' :=
  h𝒳.wilsonPart_congr hX (h.pair.eqOnBondsIn.mono (bodyDomain_mono (by norm_num))) h.fields
    (fun _ _ ↦ by rw [bodyThirdField_congr h D D' B B'])
    (fun _ _ ↦ by rw [bodySecondField_congr h D D' B B'])
    fun _ _ ↦ by rw [bodyFirstField_congr h D D']

end Label.AreSmallOld

end CoreLean.WilsonLoop
