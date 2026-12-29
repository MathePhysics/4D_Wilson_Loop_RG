module

public import CoreLean.NearDerivIIIOrbit
public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# Every minimal configuration is a gauge transform of the moved configuration

At a base of the background field on a support `W` (`DomainSeq.IsSupportBackgroundBase`), the move
`e^{ia₀𝓗(𝔟)}U₀` of `eq:moved-minimiser` at the rows `𝔟 = 𝖻(V, V₀)` of data `V` close to `V₀`,
transformed by the gauge transformation `w_B` of `thm:background-field`(iii), is minimal on `W`
for `V` (`IsSupportBackgroundBase.supportedMinimalField_dataRows`).  Under `thm:minimiser` on `W`
(`DomainSeq.MinimiserUniquenessHyp`) the minimal configurations for regular data form one orbit of
`𝒢_𝐁`.  So every minimal configuration on `W` for `V` is, on the bonds of `W`, the transform of the
move by a gauge transformation with values in `G`: the composite of `w_B` and an element of
`𝒢_𝐁`.  This is the step of the proof of `prop:chain-identities` "two minimal configurations of
one sequence for the same data differ by a gauge transformation which is trivial on the
determining set … in each part we find a configuration of the asserted form in the minimal orbit
of the member on the left".

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.exists_toSupported_eq_gauge`: every
  minimal configuration on `W` for `V` is, on the bonds of `W`, a gauge transform of the moved
  configuration `DomainSeq.supportMovedConfig` with values in `G`, trivial off `Ω₁`.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.exists_toSupported_eq_gauge_of_eq_base`:
  the same on a larger set `W₁`, for a field which is the base on the bonds of `W₁` off `W`.
* `CoreLean.RetainedGauge.admissibleTransformationWith_eq_one_of_not_mem`: the admissible
  transformation is trivial off `Ω₁`.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.supportMovedConfig_apply_of_notMem`: the
  moved configuration is the base off the bonds of `W`.
* `CoreLean.WilsonLoop.extend_background_apply_of_notMem_Ω_one`: a field with the data `V`,
  continued by its datum, is the datum at the bonds with no end in `Ω₁`.

## References

* Core, `thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`(ii), `thm:support`,
  `lem:support`, `prop:comparison`(i), the proof of `prop:chain-identities`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField

variable {N : ℕ}

/-- **The admissible transformation is trivial off `Ω₁`** (Core, `lem:admissible-explicit`: the
transformation at a site is built from the factors of the cubes of the determining set above it):
at a fine site off the domain `Ω₁`, the block of the determining set which contains it has the
level `0` (`Δy_subset_Ω_of_det`), where the representative is `1`. -/
theorem admissibleTransformationWith_eq_one_of_not_mem (T : SeqDom) (t : TransportRule)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U₀ W : Config N (SequenceAverages.N0 T)) {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∉ T.Ω 1) :
    admissibleTransformationWith T t log U₀ W x = 1 := by
  have h0 : (determiningBlockOfFine T x).val.1 = 0 := by
    by_contra hne
    exact hx (T.Ω_anti (Nat.pos_of_ne_zero hne)
      (Δy_subset_Ω_of_det T _ (mem_determiningBlockOfFine T x)))
  unfold admissibleTransformationWith
  generalize determiningBlockOfFine T x = p at h0
  rcases p with ⟨⟨n, y⟩, hp⟩
  simp only at h0
  subst h0
  simp only [admissibleBlockRepresentativeWith]
  rw [Axial.rep_of_ge le_rfl]
  simp [admissibleFactorDataWith]

end CoreLean.RetainedGauge

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}
  {V₀ V : Data G S} {U₀ : GField G S.size} {ρ B₆ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- **The ends of a bond which leaves a set with the collar lie off `Ω₁`** (Core, the remark after
`def:support`): if `W` contains the sites within `2a₁` of `Ω₁`, a bond which is not a bond of `W`
has no end in `Ω₁`. -/
theorem DomainSeq.HasCollar.notMem_Ω_one_of_notMem_bondsIn (hW : D.HasCollar W) {μ : Fin 4}
    {y : Site S.size} (hb : (μ, y) ∉ bondsIn W) : y ∉ D.Ω 1 ∧ y + unit _ μ ∉ D.Ω 1 := by
  have h1 : 1 ≤ 2 * S.L := by have := S.L_pos; omega
  refine ⟨fun hy ↦ hb (mem_bondsIn.2 ⟨hW.Ω_one_subset hy,
    hW _ y hy ((dinf_add_unit y μ).trans h1)⟩), fun hy ↦ hb (mem_bondsIn.2 ⟨hW _ _ hy ?_,
    hW.Ω_one_subset hy⟩)⟩
  rw [Blocks.dinf_comm]
  exact (dinf_add_unit y μ).trans h1

omit [NeZero N] [NeZero R] in
/-- **A field with the data `V` is its datum on the bonds of `Γ₀`** (Core, `def:regular-fields`(ii):
`M^0(U) = U` is `V₀` on the bonds of the layer `Γ₀` with both ends in `W`): the continuation by the
datum of a field of `𝔙_W(V)` is the datum `V₀` at every bond with no end in `Ω₁`. -/
theorem extend_background_apply_of_notMem_Ω_one {X : SupportField G W}
    (hX : X ∈ fieldsWithData hr D W V) {μ : Fin 4} {y : Site S.size} (hy : y ∉ D.Ω 1)
    (hye : y + unit _ μ ∉ D.Ω 1) : X.extend V.background μ y = V.background μ y := by
  by_cases hb : (μ, y) ∈ bondsIn W
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    have hc := S.centre_cells_zero_cast y
    have hce := S.centre_cells_zero_cast_add_unit y μ
    have hl : (μ, y.cast S.cellNum_zero.symm) ∈ D.layerBonds 0 (Nat.zero_le _) := by
      rw [DomainSeq.mem_layerBonds]
      refine ⟨Or.inl (D.Ω_zero ▸ Finset.mem_univ _), ?_, ?_⟩
      · exact fun h' ↦ hy (Eq.subst (motive := (· ∈ D.Ω 1)) hc h')
      · exact fun h' ↦ hye (Eq.subst (motive := (· ∈ D.Ω 1)) hce h')
    have h := hX 0 (Nat.zero_le _) (μ, y.cast S.cellNum_zero.symm) hl
      (Eq.subst (motive := (· ∈ W)) hc.symm h₁) (Eq.subst (motive := (· ∈ W)) hce.symm h₂)
    have h0 : fieldAverage S hr 0 (Nat.zero_le _) (X.extend V.background) μ
        (y.cast S.cellNum_zero.symm) = X.extend V.background μ y :=
      (GField.cast_apply_eq (S.fineSize_cellNum (j := 0) (Nat.zero_le _)) _ μ _).trans
        (congrArg (X.extend V.background μ) (by simp))
    exact h0.symm.trans (h.trans (GField.cast_apply_eq S.cellNum_zero (V 0) μ y).symm)
  · exact SupportField.extend_of_notMem _ _ hb

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- Restricting a field to a set `W'`, continuing it by any field and restricting to a subset `W` of
`W'` is restricting it to `W`. -/
theorem SupportField.restrict_extend_restrict {W' : Finset (Site S.size)} (h : W ⊆ W')
    (B U : GField G S.size) : SupportField.restrict W ((SupportField.restrict W' U).extend B) =
      SupportField.restrict W U :=
  funext fun b ↦ SupportField.extend_of_mem _ _ (bondsIn_mono h b.2)

namespace DomainSeq.IsSupportBackgroundBase

/-- **Every minimal configuration is a gauge transform of the moved configuration** (Core,
`thm:background-field`(iii) with `thm:minimiser`(ii) on the support `W`; the proof of
`prop:chain-identities`): at a base of the background field on `W` on the polydisc `‖B‖_∞ ≤ ρ`,
under `thm:minimiser` on `W` (`MinimiserUniquenessHyp`, with the collar of `def:support`), for
data `V` regular on `W` with a constant `ε ≤ a^v_1` whose rows `𝔟 = (1/i) log(V V₀⁻¹)` lie in the
real polydisc, with `‖V(c)V₀(c)⁻¹ - 1‖ < 1` on the bonds of the layers, every minimal
configuration `X` on `W` for `V` is, on the bonds of `W`, `(e^{ia₀𝓗(𝔟)}U₀)^w` for a gauge
transformation `w` with values in `G`.  The transformation `w` is the composite of the
transformation `w_B` of `thm:background-field`(iii) (the principal admissible transformation of
the move) and an element of `𝒢_𝐁`. -/
theorem exists_toSupported_eq_gauge (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (HU : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ a₁v) (hV : IsRegularData hr D W V ε)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hdev : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ < 1)
    {X : SupportField G W} (hX : IsMinimal hr D W hG a₀v V X) :
    ∃ w : Site (SequenceAverages.N0 D.toSeqDom) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x, x.cast D.size_eq_N0.symm ∉ D.Ω 1 → w x = 1) ∧
      X.toSupported D.toSeqDom D.size_eq_N0 =
        restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          ((D.supportMovedConfig hG W V V₀ U₀ ρ B₆).gauge w) := by
  set W' := Site.cast D.size_eq_N0 '' (W : Set (Site S.size))
  set p := principalAdmissibleTransformation D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
    (D.supportMovedConfig hG W V V₀ U₀ ρ B₆)
  have hp : ∀ x, p x ∈ G.carrier := h.principalAdmissibleTransformation_mem_dataRows hB
  -- the moved minimiser `(e^{ia₀𝓗(𝔟)}U₀)^{w_B}` on `W`
  have hM := (h.supportedMinimalField_dataRows hB hdev).1
  change SupportedMinimalField D.toSeqDom hG W' a₀v (V.toLayer D)
    (restrictSupport D.toSeqDom W' ((D.supportMovedConfig hG W V V₀ U₀ ρ B₆).gauge p)) at hM
  obtain ⟨Y, hY⟩ : restrictSupport D.toSeqDom W' ((D.supportMovedConfig hG W V V₀ U₀ ρ B₆).gauge p)
      ∈ Set.range (SupportField.toSupported (G := G) (D := W) D.toSeqDom D.size_eq_N0) :=
    (SupportField.range_toSupported D.toSeqDom D.size_eq_N0).symm ▸ hM.2.1.1
  have hYmin : IsMinimal hr D W hG a₀v V Y :=
    (supportedMinimalField_toSupported_iff hr HU.two_mul_L_le (DomainSeq.supportCollar_iff.2 hW)
      hG HU.a₀v_nonneg HU.a₀v_le).1 (hY ▸ hM)
  -- `X` is in the orbit of the moved minimiser under `𝒢_𝐁`
  obtain ⟨g, rfl⟩ := HU.minimalOrbit.isMinimal_orbit V ε hε₀ hε hV Y X hYmin hX
  refine ⟨(fun y ↦ ((g : GaugeTransform G.carrier S.size) (y.cast D.size_eq_N0.symm) : Matˣ)) * p,
    fun x ↦ G.carrier.mul_mem (Subtype.prop _) (hp x), fun x hx ↦ ?_, ?_⟩
  · have hx' : D.toSeqDom.ef x ∉ D.toSeqDom.Ω 1 := by rwa [ef_mem_toSeqDom_Ω]
    have hg : (g : GaugeTransform G.carrier S.size) (x.cast D.size_eq_N0.symm) = 1 :=
      DomainSeq.apply_eq_one_of_mem_detGauges g.2 hx
    have hpx : p x = 1 := admissibleTransformationWith_eq_one_of_not_mem _ _ _ _ _ hx'
    simp only [Pi.mul_apply, hg, hpx, OneMemClass.coe_one, one_mul]
  change SupportField.toSupported D.toSeqDom D.size_eq_N0
    ((g : GaugeTransform G.carrier S.size) • Y) = _
  rw [SupportField.toSupported_smul, hY]
  change gaugeSupportedConfig D.toSeqDom W' _ (restrictSupport D.toSeqDom W' _) = _
  rw [RetainedSmallField.restrictSupport_gauge _ _ _ p, gaugeSupportedConfig_gaugeSupportedConfig]
  exact (RetainedSmallField.restrictSupport_gauge _ _ _ _).symm

omit [CompactSpace G.carrier] in
/-- **The moved configuration is the base off the bonds of the support** (Core,
`thm:background-field`(ii) with the Dirichlet domain `W`: `𝓗(𝔟)` vanishes off the bonds of `W`): at
a base on `W` and at data `V` whose rows lie in the real polydisc, `e^{ia₀𝓗(𝔟)}U₀` is `U₀` at every
bond which is not a bond of `W` (`LandauBoundOn.piF1_eq`). -/
theorem supportMovedConfig_apply_of_notMem (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 D.toSeqDom)}
    (hx : x ∉ SequenceOperators.bondsOf (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) μ) :
    D.supportMovedConfig hG W V V₀ U₀ ρ B₆ μ x = U₀.toConfig.cast D.size_eq_N0 μ x := by
  have hA := (h.isLandauFamilyOn_supportBackgroundField.complex _
    (rowPolydisc_subset_rowPolydiscC hB)).piF1_eq
  rw [D.ef_preimage_toTorus] at hA
  have h0 : D.supportBackgroundField hG W V₀ U₀ ρ B₆ (D.dataRows V V₀) μ x = 0 := by
    rw [← hA]
    exact Set.indicator_of_notMem hx (fun x ↦ _)
  simp only [supportMovedConfig, AverageHolo.moveC, Pi.smul_apply, h0, smul_zero, expU_zero,
    one_mul]

/-- **A field which is minimal on `W` and the base off `W` is a gauge transform of the moved
configuration on a larger set** (Core, `thm:background-field`(iii) with `thm:minimiser`(ii) on the
support `W`; the proof of `prop:chain-identities`): in the setting of
`exists_toSupported_eq_gauge`, let `Z` be a field on a set `W₁` whose restriction to `W`, continued
by the datum, is minimal on `W` for `V`, and which is the base `U₀` on the bonds of `W₁` which are
not bonds of `W`.  Then `Z = (e^{ia₀𝓗(𝔟)}U₀)^w` on all the bonds of `W₁`, for a gauge
transformation `w` with values in `G` which is `1` off `Ω₁`: on the bonds of `W` by
`exists_toSupported_eq_gauge`; on the others `𝓗(𝔟)` vanishes
(`supportMovedConfig_apply_of_notMem`) and both ends lie off `Ω₁`
(`DomainSeq.HasCollar.notMem_Ω_one_of_notMem_bondsIn`), where `w = 1`. -/
theorem exists_toSupported_eq_gauge_of_eq_base (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (HU : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ a₁v) (hV : IsRegularData hr D W V ε)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hdev : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ < 1)
    {W₁ : Finset (Site S.size)} {Z : SupportField G W₁}
    (hZ : IsMinimal hr D W hG a₀v V (SupportField.restrict W (Z.extend V.background)))
    (hZU : ∀ b ∈ bondsIn W₁, b ∉ bondsIn W → Z.extend V.background b.1 b.2 = U₀ b.1 b.2) :
    ∃ w : Site (SequenceAverages.N0 D.toSeqDom) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x, x.cast D.size_eq_N0.symm ∉ D.Ω 1 → w x = 1) ∧
      Z.toSupported D.toSeqDom D.size_eq_N0 =
        restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size)))
          ((D.supportMovedConfig hG W V V₀ U₀ ρ B₆).gauge w) := by
  obtain ⟨w, hwG, hw1, heq⟩ := h.exists_toSupported_eq_gauge HU hW hε₀ hε hV hB hdev hZ
  refine ⟨w, hwG, hw1, ?_⟩
  rw [SupportField.toSupported_restrict] at heq
  rw [← SupportField.restrict_extend V.background Z, SupportField.toSupported_restrict]
  refine restrictSupport_congr fun μ x hx ↦ ?_
  by_cases hxW : x ∈ SequenceOperators.bondsOf (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) μ
  · exact congrFun heq ⟨(μ, x), hxW⟩
  obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast D.size_eq_N0 = x :=
    ⟨x.cast D.size_eq_N0.symm, Site.cast_cast_symm _ x⟩
  have hM := h.supportMovedConfig_apply_of_notMem hB hxW
  rw [SequenceOperators.cast_mem_bondsOf_image_cast, mem_bondsOf_coe_iff] at hx hxW
  obtain ⟨hy, hye⟩ := hW.notMem_Ω_one_of_notMem_bondsIn hxW
  rw [Config.gauge, hM, hw1 _ (by rwa [Site.cast_symm_cast]),
    hw1 _ (by rwa [← Site.cast_unit D.size_eq_N0, ← Site.cast_add, Site.cast_symm_cast]),
    Config.cast_apply_cast, Config.cast_apply_cast, one_mul, inv_one, mul_one]
  exact congrArg _ (hZU _ hx hxW)

end DomainSeq.IsSupportBackgroundBase

end CoreLean.WilsonLoop
