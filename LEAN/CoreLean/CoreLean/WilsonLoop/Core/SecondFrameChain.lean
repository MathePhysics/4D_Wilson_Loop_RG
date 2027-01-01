module

public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ChainFirstFrame
public import CoreLean.WilsonLoop.Core.ChainSecondBonds
public import CoreLean.WilsonLoop.Core.FirstPairFrame

/-!
# The frame of the first configuration for the second field of the chain

`lem:first-frame-admissible` of the Core for the configuration `c₃` which the first link gives: the pair
`(c₃, J(c₃))` with the transformation `k₃` of the link has a frame which satisfies the conditions of the
second field.  The frame carries `c₃` and its current on every bond of the lattice, as
`def:chain-entries`(i) asks on all of `Y₃`; the link describes `c₃` as a move of the base on its domain
only.

## Main statements

* `LocalisedSetting.IsFormBoundAt.unitHolder_le`: the number `[c]_β(x)` where the two sequences of a
  setting have the same layers.
* `Label.AreSmallOld.sc_newSeqOn_eq`: this is so about the sites where the second field reads its pair.
* `Label.AreSmallOld.IsFirstOutput.exists_secondFieldFrame`: the frame.

## References

* Core `lem:first-frame-admissible`, `def:chain-entries`, `def:minimal-sequence`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid Lattices SeqDom SequenceIndex Transports WalkFamilies

/-- **`[c]_β(x)` from the increments with the exponent `(1 + β)/2`** (Core, `eq:base`), at a site `x`
at which the sequence of a setting and its localisation have the same layer. -/
theorem LocalisedSetting.IsFormBoundAt.unitHolder_le {N : ℕ} {S : Scales} {e e' R R' : ℕ}
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {β τ : ℝ}
    {U : Config N S.size} {c : Form1 N S.size} {x : Site S.size}
    (h : 𝔖.IsFormBoundAt β U c x x τ) (hsc : 𝔖.D'.toDomSeq.sc x = 𝔖.D.toDomSeq.sc x)
    (hβ : β ≤ 1) (hτ : 0 ≤ τ) : 𝔖.unitHolder β U c x ≤ τ := by
  refine (LocalisedSetting.unitHolder_le_iff (𝔖 := 𝔖) hτ).2 fun z hz γ hne hd hγ ↦ ?_
  have h₁ := h.2 z hz γ hγ (hsc ▸ hd)
  have hsp : 𝔖.D'.spacingAt x = 𝔖.D.spacingAt x := congrArg S.spacing hsc
  rw [hsp, hsc] at h₁
  have hL : (0 : ℝ) < (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hd₀ : (0 : ℝ) < (d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x :=
    div_pos (Nat.cast_pos.2 ((dinf_pos.2 hne).trans_le (dinf_le_d1 x z))) hL
  have hd₁ : (d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x ≤ 1 :=
    (div_le_one hL).2 (by exact_mod_cast hd)
  rw [sq]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd₀ hd₁ (by linarith only [hβ])) hτ)

namespace Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}

omit [NeZero N] [CompactSpace G.carrier] in
variable (h𝒳 hL) in
/-- **The layers of the sequence localised to `Y₃` are those of the new sequence** (Core,
`def:minimal-sequence`) about the sites where the second field reads its pair: these sites are further
than the depth of the minimal sequence from the complement of `Y₃`. -/
theorem sc_newSeqOn_eq (𝔟 : BoundaryParams C G) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {x : Site C.size} (hx : x ∈ secondFieldRegion ℓ 𝔟 Y) :
    (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).toDomSeq.sc x =
      (h𝒳.chainNewSeq hL).toDomSeq.sc x := by
  have hen : 𝔟.eMc + n ≤ C.mT + C.k := CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM
  have hside : (C.grid (𝔟.eMc + n) hen).side = C.L ^ 𝔟.eMc * C.L ^ n := pow_add _ _ _
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 (CubeGrid.enlargeSites_subset_siteNbhd _ 2 _ (mem_inter.1 hx).1)
  have hfar : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y,
      (4 * C.L ^ 𝔟.eMc + 2) * C.L ^ n < dinf z x := fun z hz ↦ by
    by_contra! hlt
    refine hz (CubeGrid.enlargeSites_unionSites_subset_iff.2 (subset_refl (Cubes.shrink 1 Y))
      ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨w, hw, ?_⟩)))
    have h₁ := Nat.mul_le_mul_right (C.L ^ n) (C.pow_eMc_le_M hL 𝔟.eMc_add_two_le)
    have h₂ : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
    have h₃ := dinf_triangle z x w
    rw [hside] at hxw
    rw [mul_assoc] at h₁
    rw [add_mul, mul_assoc] at hlt
    rw [mul_one, C.pi_side ℓ.ord_le]
    omega
  have hiff (m : ℕ) : x ∈ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Ω m ↔
      x ∈ (h𝒳.chainNewSeq hL).Ω m := by
    rcases le_or_gt m n with hm | hm
    · rw [newSeqOn, DomainSeq.localisedSeq_Ω_of_le hm, mem_inter]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, CubeSystem.mem_minimalDomain_of_le_dinf (by omega) 𝔟.M₁_le
        𝔟.eMc_add_two_le ℓ.ord_le hfar (by rw [dinf_self]; exact Nat.zero_le _) hm⟩⟩
    · rw [newSeqOn, DomainSeq.localisedSeq_Ω_of_lt hm, subset_empty.1
        (((h𝒳.chainNewSeq hL).Ω_anti (Nat.succ_le_of_lt hm)).trans_eq chainNewSeq_Ω_succ)]
  have hle (m : ℕ) : m ≤ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).toDomSeq.sc x ↔
      m ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc x := by
    rw [← (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).toDomSeq.mem_iff x m,
      ← (h𝒳.chainNewSeq hL).toDomSeq.mem_iff x m, DomainSeq.mem_toDomSeq_Ω, DomainSeq.mem_toDomSeq_Ω]
    exact hiff m
  exact le_antisymm ((hle _).1 le_rfl) ((hle _).2 le_rfl)

variable {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {ν : FlowNumbers} {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
  {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)}

local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

local notation "c₃[" A "]" =>
  firstConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp
    (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃) Z A

/-- **The frame of the first configuration for the second field** (Core, `lem:first-frame-admissible`,
`def:chain-entries`(i)): let the first link have its conclusions with the constants `K₁`, `τ₀` and `ς`
over a reference field with the constant `t`, let `c₃` have its values in `G^c`, and let the families of
the second field admit arguments of the sizes `t`, `5(K₁ς + τ₀)` and `γ₀ + C₂₆K₁ς`.  Then the pair
`(c₃, J(c₃))` has a frame with the transformation `k₃`, with the configuration and the current of `c₃`
on every bond of the lattice, with values in `G^c`, and equal to `e^{ia₀𝔶₃}W₀` on the domain of the link,
which satisfies the conditions of `prop:parameter-field` on the cubes of `Y₃⁻`. -/
theorem IsFirstOutput.exists_secondFieldFrame [ConnectedSpace G.carrier] {K : ArgumentNumbers}
    (hK : K.Supplies 𝔫.cubeTest.hG C.L) {Cfl Cl e K₁ ϑ τ₀ ς t γ₀ κ : ℝ} {B : FlowBase N C.toScales}
    {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hout : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃)
    (hV : SupportField.restrict (𝔖₃).X Z.base ∈ regularFields (𝔖₃).D (𝔖₃).X 𝔫.cubeTest.hG t)
    (hβ₀ : 0 ≤ ν.βd) (hς : 0 ≤ K₁ * ς)
    (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + K₁ * ς) ≤ 1)
    (hντ : K₁ * ς + τ₀ ≤ 1 / 16) (hc₃ : ∀ μ x, c₃[A] μ x ∈ G.complexified)
    {F₀ : SecondEntryForms N C.size}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ)
      ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig
      (secondFieldRegion ℓ 𝔫.toBoundaryParams Y₃)
      fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG B.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (𝔖₃).D ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig
      (secondFieldRegion ℓ 𝔫.toBoundaryParams Y₃) ν.βd γ₀)
    {eW : ℕ} {hw : eW ≤ 𝔫.toBoundaryParams.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom 𝔫.cubeTest.hG C.eM n κ}
    (hE : K.AdmitsArguments outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] E ν.βd t (5 * (K₁ * ς + τ₀))
      (γ₀ + 5125 * N * (K₁ * ς)))
    (hΩD : E.ΩD = outerDomain ℓ P.toOperationParams 𝒳)
    (hroom : (24 + 2 * E.RW) * C.L ^ eW * C.L ≤ C.L ^ 𝔫.toBoundaryParams.eMc)
    {A₀ : Finset (C.pi n ℓ.ord_le).Idx} (hA₀ : A₀ ⊆ Cubes.shrink 1 Y₃)
    {σ : (C.pi n ℓ.ord_le).Idx → ℂ} (hσ : CubeSystem.IsCubeParameters κ A₀ (Cubes.shrink 1 Y₃) σ) :
    ∃ F : PairFrame N C.size, F.gauge = k₃ ∧ F.pairConfig = c₃[A] ∧
      (∀ μ x, F.pairEntry (C.spacing 0 : ℂ) μ x = current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₃[A] μ x) ∧
      (∀ μ x, F.config μ x ∈ G.complexified) ∧
      EqOnBondsIn (𝔖₃).Y F.config (expMul (C.spacing 0 : ℂ) y₃ B.config) ∧
      outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E A₀ σ F (Cubes.shrink 1 Y₃) := by
  have hGc : G.carrier ≤ G.complexified := G.carrier_le_complexified
  have hk (x : Site C.size) : k₃ x ∈ G.complexified :=
    (sup_le hGc le_rfl) (hout.isFirstConfig.gauge_mem x)
  have hk' (x : Site C.size) : k₃ x ∈ G.lieCStabilizer :=
    G.complexified_le_lieCStabilizer 𝔫.cubeTest.hG (hk x)
  have hback : (c₃[A].gauge k₃⁻¹).gauge k₃ = c₃[A] := by
    funext μ x
    simp only [Config.gauge, Pi.inv_apply, inv_inv]
    group
  have hWc (μ : Fin 4) (x : Site C.size) : (c₃[A].gauge k₃⁻¹) μ x ∈ G.complexified :=
    G.complexified.mul_mem (G.complexified.mul_mem (G.complexified.inv_mem (hk x)) (hc₃ μ x))
      (G.complexified.inv_mem (G.complexified.inv_mem (hk _)))
  have hW : EqOnBondsIn (𝔖₃).Y (c₃[A].gauge k₃⁻¹) (expMul (C.spacing 0 : ℂ) y₃ B.config) :=
    fun b hb ↦ by
      have h := hout.isFirstConfig.eq_gauge b hb
      simp only [Config.gauge, Pi.inv_apply, inv_inv] at h ⊢
      rw [h]
      group
  refine ⟨.ofCurrent (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (c₃[A].gauge k₃⁻¹) k₃
    ((F₀ + .ofMove (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
      ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig B.config y₃).restrictCells
        (secondFieldRegion ℓ 𝔫.toBoundaryParams Y₃)), rfl, hback, fun μ x ↦ ?_, hWc, hW, ?_⟩
  · rw [PairFrame.pairEntry_ofCurrent (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (c₃[A].gauge k₃⁻¹) hk', hback]
  · refine isCubeFieldDefined_ofCurrent (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams) (Y := Y₃)
      (V := SupportField.restrict (𝔖₃).X Z.base) (ν₃ := K₁ * ς) hK hout.isFlowBase.isBaseRep hGc hV hβ₀
      hsmall hντ hout.isFirstConfig.form_mem
      (fun x hx ↦ (hout.isFirstFrame.isFormBoundAt x hx).1) (fun x hx ↦ ?_) hF₀ hs₀ hE hΩD hroom hA₀
      hσ hW hWc k₃
    exact (hout.isFirstFrame.isFormBoundAt x (h𝒳.mem_firstSetting_Y_of_mem_secondFieldRegion hL
      𝔫.toBoundaryParams hx (by simp [d1_self]))).unitHolder_le
        (h𝒳.sc_newSeqOn_eq hL 𝔫.toBoundaryParams hx) hE.βd_lt_one.le hς

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
