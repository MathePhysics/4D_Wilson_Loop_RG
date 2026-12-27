module

public import CoreLean.WilsonLoop.Core.ChainCentres
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular
public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.NestedMinimisers
public import CoreLean.WilsonLoop.Core.WilsonPart

/-!
# Regular centres at the data of a gauge field

A configuration of the chain at a pair (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:chain-pair`, `def:wilson-part`) is a function of its data near regular data `𝖣^r`.  At regular
data with values in `G` one can take these data themselves for `𝖣^r`, with their minimal
configuration (`HasSupportMovedMinimiser.isRegularCentre`): the radius and the bound are those of
`lem:support-moved-minimiser`, which asks nothing of the configuration off the support.  This file
gives two such centres at the new background `U_n`: that of `c₃^full`, at the averages of `U_n` on
the layers of the localised sequence, and that of `U_{n,X}(V_n)`, the minimiser with free data of
the weight of the box.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsRegularCentre.centredMinimiser_eq`: at the data of a regular
  centre the minimiser is the field of the centre.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.isRegularCentre_freeMinimiser`: the centre of the
  minimiser with free data.
* `CoreLean.WilsonLoop.IsRegularData.plaqSmallOn`: the plaquettes of regular data in the last
  domain.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.restrict_eq_axialMinimiser_averages`: the new
  background is on a domain the minimiser for its averages, where these are regular.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isRegularCentre_averages_of_support`: the centre of
  the averages of the new background, for a sequence with smaller domains and a support;
  `isRegularCentre_averages` for the new sequence localised to a domain.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.plaqSmallOn_newField`,
  `ChainHyp.exists_complexAverages_eq_newField`: in a treated component the plaquettes of `V_n` are
  at most `ε₁`, and `M^n(U_n) = V_n`.

## References

* Core, `def:chain-pair`(ii), `def:wilson-part`, `lem:wilson-part`, `lem:support-moved-minimiser`,
  `prop:chain-real`, `eq:box-weight`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **At the data of a regular centre the minimiser is the field of the centre** (Core, the last
sentence of `def:chain-pair`). -/
theorem DomainSeq.IsRegularCentre.centredMinimiser_eq {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
    {Y' : Finset (Site S.size)} {a₀v a₁v : ℝ} {Z : MinimiserCentre G S}
    (h : D.IsRegularCentre hr hG Y' a₀v a₁v Z) {V : ComplexData N S}
    (hV : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
      V i b.1 b.2 = Z.data i b.1 b.2) :
    D.centredMinimiser hG Y' Z V = Z.field.toConfig :=
  (DomainSeq.centredMinimiser_congr (V' := D.linkData V 0 1) fun _ hi _ hb _ ↦
    (DomainSeq.linkData_of_mem hi hb).symm).trans
      (DomainSeq.linkMinimiser_centre h.isBase fun i hi b hb hbY ↦
        (DomainSeq.linkData_of_mem hi hb).trans (hV i hi b hb hbY))

/-! ### The centre at regular data -/

section Centre

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **The centre of the minimiser with free data** (Core, `def:wilson-part`, `eq:box-weight`), for a
field `V` of `T^{(n)}` whose plaquettes in `Z` are at most `ε`, `C'_dε ≤ a^v_1`, and tests `T` with
the numbers of `thm:minimiser`: the straight extension data of `V` and `U_{n,Z}(V)`, continued by
`1`. -/
theorem HasSupportMovedMinimiser.isRegularCentre_freeMinimiser
    (h : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {C : CubeSystem}
    (hL : C.L = L) {eMc : ℕ} {heMc : eMc ≤ C.mT} {T : CubeTestParams C G}
    (hT : T = K.cubeTestParams hr hG C eMc heMc) (hMc : L * K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) {n : ℕ} {hn : n ≤ C.k} {Z : Finset (Site C.size)}
    (hZ : (C.pi n hn).IsUnion Z) {V : GField G (C.cellNum n)} {ε : ℝ} (hε : 0 ≤ ε)
    (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hV : C.PlaqSmallOn n hn Z ε V) :
    (T.freeSeq n hn Z).IsRegularCentre T.hr T.hG Z T.a₀v T.a₁v
      ⟨cubeData C T.hr n hn V, (T.freeMinimiser (TransportRule.mean C.toScales T.hr T.hG) n hn Z
        V).extend 1, Kd.Cd * ε, Kd.B₆⟩ := by
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.le_mul_of_pos_left _ K.L_pos).trans (by rwa [← mul_assoc])
  have hf := K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn) (Z := Z) hL hMc'
  subst hL hT
  exact h.isRegularCentre hK hf hMc le_rfl ((K.cubeTestParams hr hG C eMc heMc).freeSeqSupport
    (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hf) K.R₂_pos (pow_pos C.L_pos _) hMc' hM₂ hZ) hε hCd'
    ((K.cubeTestParams hr hG C eMc heMc).isRegularData_cubeData_freeSeq hV hε
      (hZ.of_dvd (C.cells_side_dvd_pi hn))) (restrict_extend _ _) rfl rfl

end Centre

omit [NeZero N] in
/-- **The plaquettes of regular data in the last domain** (Core, `def:regular-data`): if
`Ω_{n+1} = ∅`, the plaquettes in a subset `Z` of `Ω_n` of the field `V_n` of data regular on
`W ⊇ Z` with the constant `ε` are at most `ε`. -/
theorem IsRegularData.plaqSmallOn {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e R : ℕ}
    {he : e ≤ S.mT} {D : DomainSeq S e he R} {W Z : Finset (Site S.size)} {V : Data G S} {ε : ℝ}
    (hV : IsRegularData hr D W V ε) {n : ℕ} {hn : n ≤ S.k} (hZ : Z ⊆ D.Ω n)
    (hΩ : D.Ω (n + 1) = ∅) (hZW : Z ⊆ W) : S.PlaqSmallOn n hn Z ε (V n) := by
  intro p hp
  obtain ⟨hlt, hpZ⟩ := mem_plaquettesIn.1 hp
  have hcorner {y} (hy : y ∈ plaqCorners p.1 p.2.1 p.2.2) : (S.cells n hn).centre y ∈ Z :=
    CubeGrid.mem_pointsIn.1 (hpZ hy)
  have hsites : DomainSeq.plaqCornerSites n hn p ⊆ Z := by
    simp only [DomainSeq.plaqCornerSites, insert_subset_iff, singleton_subset_iff]
    exact ⟨hcorner (mem_insert_self _ _), hcorner (mem_insert_of_mem (mem_insert_self _ _)),
      hcorner (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))),
      hcorner (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
  refine (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))).trans_le
    (hV n hn p ((DomainSeq.mem_layerPlaquettes _).2 ⟨hlt, ⟨_, mem_insert_self _ _,
      hZ (hsites (mem_insert_self _ _))⟩, by simp [hΩ]⟩) (hsites.trans hZW))
  exact (dataPlaqField_apply_of_mem _ _ _ _ (.inl (hZ (hcorner (mem_bondsIn.1 hb).1)))).symm

/-! ### The new background -/

namespace Label.RChoice.ChainHyp

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝔟 : BoundaryParams C G}
  {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}

/-- **The new background is on a domain the minimiser in the axial gauge for its own averages**
(Core, the proof of `lem:wilson-part`: "`U_n` is minimal for them and in the axial gauge"), if these
are regular on the domain with the constant `a^v_1`. -/
theorem restrict_eq_axialMinimiser_averages (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y)
    (hreg : IsRegularData 𝔟.hr (hρ.newSeqOn 𝔟 hL Y) (Y ∩ ℓ.chainNewSupport ρ.treated)
      (Data.averages 𝔟.hr U) 𝔟.a₁v) :
    restrict (Y ∩ ℓ.chainNewSupport ρ.treated) U = axialMinimiser 𝔟.hr (hρ.newSeqOn 𝔟 hL Y)
      (Y ∩ ℓ.chainNewSupport ρ.treated) 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v (Data.averages 𝔟.hr U) := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have HY := H.isOfMinimiser.minimiserHyp_newSeqOn hK hρ hL hY
  exact HU.restrict_eq_axialMinimiser_averages (hρ.hasCollar_chainNewSupport hL)
    HY.toMinimiserUniquenessHyp HY.hasCollar inter_subset_right
    (fun j ↦ DomainSeq.localisedSeq_Ω_subset j) (H.isRegularData_new.mono H.ε₁_le_a₁v)
    (hU.trans (by rw [RChoice.chainNewMember, HU.measurableAxialMinimiser_eq])) hreg

/-- **The new background is on the support of a sequence with smaller domains the minimiser for its
own averages, at a regular centre** (Core, `lem:reference-field`(ii) at `B = 0` and the proof of
`lem:wilson-part`), for a sequence `D'` with a block size `≥ M_c`, a separation `≥ 27` and a support
in `W⁺ ∪ 𝒵`, whose domains lie in those of the new one.  The averages of `U_n ∈ 𝔘(B₃ε₁)` are regular
with `2L²B₃ε₁` (`lem:two-minimisers`(i)); `ε` is a number with `2L²B₃ε₁ ≤ ε` and `C'_dε ≤ a^v_1`. -/
theorem isRegularCentre_averages_of_support
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hS : HasSupportMovedMinimiser K' 𝔟.hr 𝔟.hG Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) {ε : ℝ}
    (hε : 2 * ((C.L : ℝ) ^ 2 * (K'.B₃ * ε₁)) ≤ ε) (hCd' : Kd.Cd' * ε ≤ 𝔟.a₁v) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {e' : ℕ} {he' : e' ≤ C.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq C.toScales e' he' R'}
    (hle : 𝔟.eMc ≤ e') (hR' : 27 ≤ R') {heM₁ : K'.eM₁ ≤ C.mT + C.k}
    (W' : D'.Support K'.eM₁ heM₁ K'.R₂) (hW' : W'.sites ⊆ ℓ.chainNewSupport ρ.treated)
    (hΩ : ∀ j, D'.Ω j ⊆ (hρ.chainNewSeq hL).Ω j) :
    D'.IsRegularCentre 𝔟.hr 𝔟.hG W'.sites 𝔟.a₀v 𝔟.a₁v
      ⟨Data.averages 𝔟.hr U, U, Kd.Cd * ε, Kd.B₆⟩ := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have HY := H.isOfMinimiser.minimiserHyp hK hle D' W'
  have hα : 0 ≤ K'.B₃ * ε₁ := mul_nonneg K'.B₃_nonneg H.ε₁_pos.le
  have hε₀ : 0 ≤ ε := le_trans (by positivity) hε
  have hεa := Kd.le_of_Cd'_mul_le hε₀ hCd'
  have hreg : IsRegularData 𝔟.hr D' W'.sites (Data.averages 𝔟.hr U) ε := by
    have h := isRegularData_averages_extend_of_mem_regularFields 𝔟.hr D'
      HY.two_mul_L_le HY.hasCollar (hρ.chainNewSeq hL) hΩ hW' 𝔟.hG hα ?_
      (H.restrict_mem_regularFields_of_eq_chainNewMember hK hU) U
    · rw [extend_restrict] at h
      exact h.mono hε
    · have h₁ := K'.two_mul_B₃_mul_a₁v_le
      have h₂ := HU.a₀v_le
      rw [H.isOfMinimiser.a₀v_eq] at h₂
      rw [H.isOfMinimiser.a₁v_eq] at hεa
      nlinarith [K'.one_le_B₃, K'.a₁v_pos]
  have hmin := HU.restrict_eq_axialMinimiser_averages (hρ.hasCollar_chainNewSupport hL)
    HY.toMinimiserUniquenessHyp HY.hasCollar hW' hΩ (H.isRegularData_new.mono H.ε₁_le_a₁v)
    (hU.trans (by rw [RChoice.chainNewMember, HU.measurableAxialMinimiser_eq])) (hreg.mono hεa)
  rw [h𝔱] at hmin
  rw [H.isOfMinimiser.a₀v_eq, H.isOfMinimiser.a₁v_eq] at *
  exact hS.isRegularCentre hK (K'.fits_of_le rfl 𝔟.heMc H.isOfMinimiser.R₂_mul_M₁_le (by omega)
    hle _) (H.isOfMinimiser.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos hle)) hR' W'
      hε₀ hCd' hreg hmin rfl rfl

/-- **The new background is on a domain the minimiser for its own averages, at a regular centre**
(Core, the proof of `lem:wilson-part`: "the averages of `U_n` on the layers of the new sequence
localised to `Y₃` are its data, and `U_n` is minimal for them and in the axial gauge"):
`isRegularCentre_averages_of_support` for the new sequence localised to a domain. -/
theorem isRegularCentre_averages (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hS : HasSupportMovedMinimiser K' 𝔟.hr 𝔟.hG Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) {ε : ℝ}
    (hε : 2 * ((C.L : ℝ) ^ 2 * (K'.B₃ * ε₁)) ≤ ε) (hCd' : Kd.Cd' * ε ≤ 𝔟.a₁v) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y) :
    (hρ.newSeqOn 𝔟 hL Y).IsRegularCentre 𝔟.hr 𝔟.hG (Y ∩ ℓ.chainNewSupport ρ.treated) 𝔟.a₀v 𝔟.a₁v
      ⟨Data.averages 𝔟.hr U, U, Kd.Cd * ε, Kd.B₆⟩ := by
  obtain ⟨W, hW⟩ := H.isOfMinimiser.exists_support_chainNewSeq_eq_chainNewSupport hρ hL
  rw [← hW]
  exact H.isRegularCentre_averages_of_support hK hS h𝔱 hε hCd' hU le_rfl le_rfl
    (W.localisedInter (𝔟.isUnion_grid_of_isUnion_pi hY)
      (H.isOfMinimiser.eM₁_le_eMc.trans (Nat.le_succ _))
      (H.isOfMinimiser.M₁_eq.symm ▸ K'.M₁_pos) H.isOfMinimiser.R₂_mul_M₁_le)
    (hW ▸ inter_subset_right) fun j ↦ DomainSeq.localisedSeq_Ω_subset j

omit [NeZero N] in
/-- A treated component lies in the last domain of the new sequence. -/
theorem _root_.CoreLean.WilsonLoop.Label.AreSmallOld.unionSites_subset_chainNewSeq_Ω
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    (C.pi n ℓ.ord_le).unionSites X ⊆ (h𝒳.chainNewSeq hL).Ω n := fun x hx ↦ by
  simp [AreSmallOld.chainNewSeq_Ω, chainNewΩ, unionSites_subset_treatedRegion hX hx]

/-- **The plaquettes of the field `V_n` after the operation in a treated component are at most
`ε₁`** (Core, (H1) of the chain): there `V_n` is the datum `𝖵^n` of the last layer of the new
sequence. -/
theorem plaqSmallOn_newField (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε₁ Vn := by
  have h := H.isRegularData_new.plaqSmallOn (hn := ℓ.ord_le)
    (hρ.unionSites_subset_chainNewSeq_Ω hL hX) (by simp [AreSmallOld.chainNewSeq_Ω_succ])
    ((unionSites_subset_treatedRegion hX).trans subset_union_right)
  refine fun p hp ↦ (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))).trans_le
    (h p hp)
  have hb' := CubeGrid.mem_pointsIn.1 ((mem_plaquettesIn.1 hp).2 (mem_bondsIn.1 hb).1)
  rw [newData_self_of_mem (Scales.mem_bondsMeeting.2
    (Or.inl (unionSites_subset_treatedRegion hX hb')))]

omit [NeZero N] in
/-- The bonds in a treated component are layer bonds of the new sequence, of the last order. -/
theorem _root_.CoreLean.WilsonLoop.Label.AreSmallOld.mem_layerBonds_chainNewSeq
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    b ∈ (h𝒳.chainNewSeq hL).layerBonds n ℓ.ord_le :=
  (DomainSeq.mem_layerBonds _).2 ⟨.inl (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX
    (Scales.mem_bondsWithin.1 hb).1), by simp [AreSmallOld.chainNewSeq_Ω_succ]⟩

/-- **`M^n(U_n) = V_n` in a treated component** (Core, the proof of `lem:wilson-part`): there is
`c > 0`, depending on `G`, `r` and `L`, such that for `B₃ε₁ ≤ c` the averages of the order `n` of a
continuation `U` of `U_n` on the bonds in a treated component are `V_n`. -/
theorem exists_complexAverages_eq_newField {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn), K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.B₃ * ε₁ ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated →
      ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
        C.complexAverages U.toConfig n b.1 b.2 =
          (Vn b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨c, hc, havg⟩ := exists_complexAverages_eq_newData hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn} H hK hεc {U}
    hU {X} hX b hb ↦ ?_⟩
  rw [havg hCL h𝔟 H hK hεc hU n ℓ.ord_le b (hρ.mem_layerBonds_chainNewSeq hL hX hb)
    (Scales.bondsWithin_mono ((unionSites_subset_treatedRegion hX).trans subset_union_right) hb),
    newData_self_of_mem_bondsWithin hX hb]

/-- **The averages of the new background on the layers of the localised new sequence are the
holomorphic averages** (Core, `def:chain-pair`(ii), `lem:average-domain`(ii)): there is `c > 0`,
depending on `G`, `r` and `L`, such that it holds for `B₃ε₁ ≤ c`. -/
theorem exists_complexAverages_eq_averages {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn), K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.B₃ * ε₁ ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).IsUnion Y →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (hρ.newSeqOn 𝔟 hL Y).layerBonds i hi,
        b ∈ C.bondsWithin i hi (Y ∩ ℓ.chainNewSupport ρ.treated) →
          C.complexAverages U.toConfig i b.1 b.2 =
            (Data.averages 𝔟.hr U i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨c, hc, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn} H hK hεc {U}
    hU {Y} hY i hi b hb hbY ↦ ?_⟩
  subst h𝔟
  have HY := H.isOfMinimiser.minimiserHyp_newSeqOn hK hρ hL hY
  have hbY' := Scales.mem_bondsWithin.1 hbY
  rw [Scales.complexAverages_of_le _ hi, Data.averages_apply_of_le _ _ hi,
    ← havg hCL (hρ.newSeqOn 𝔟 hL Y) HY.two_mul_L_le 𝔟.hG
      (mul_nonneg K'.B₃_nonneg H.ε₁_pos.le) hεc
      (restrict_mem_regularFields_of_subset inter_subset_right
        (regularFields_subset_of_Ω_subset (fun j ↦ DomainSeq.localisedSeq_Ω_subset j)
          (H.restrict_mem_regularFields_of_eq_chainNewMember hK hU))) rfl U hi b
      (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1)
      (HY.containsLayerBlocks i hi b hb hbY'.1 hbY'.2), extend_restrict]

end Label.RChoice.ChainHyp

end CoreLean.WilsonLoop
