module

public import CoreLean.WilsonLoop.Core.BodyFirstField
public import CoreLean.WilsonLoop.Core.LocalReference
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The frame of a regular gauge field with its current — `lem:first-frame-admissible`(iii)

The field `𝐇₂` of the chain of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is a function of
the pair `(c₃, J(c₃))` of the first configuration, formed for the outer part of the cut sequence
(`eq:chain-fields`).  At a real pair `c₃` is a gauge field.  This file shows that the function is
defined at the pair `(V, J(V))` of any gauge field `V` which is regular with a small constant, in
the frame `(V, 0, 0, J(V))`.

## Main statements

* `ArgumentNumbers.Supplies.isCubeFieldDefined_ofPair`: this statement for any sequence, any cubes
  and any families, from `lem:argument-admissible`(ii).
* `Label.AreSmallOld.isCubeFieldDefined_bodySecond`: the case of the field `𝐇₂` of the body, on the
  cubes of `(𝖻_X^{∼2})⁻`, for a field regular on `𝖻_X^{∼2}` for the new sequence localised there.
* `DomainSeq.Ω_inter_enlargeSites_grid_subset`: on cubes with a margin in `Y` the domains of a
  sequence are those of the sequence localised to `Y`;
  `Label.AreSmallOld.outerSeq_Ω_inter_enlargeSites_grid_subset`: the change from the new sequence to
  the outer part of the cut sequence.

## Implementation notes

* **The frame.**  The Core takes the frame `(W₃, …)` over the gauge field `U` of the base, with
  the forms of `lem:first-frame-admissible`(i), since its pairs are complex.  At a real pair the
  gauge field can be `V` itself, and the forms `K`, `ψ` and `A'` vanish.
* **`lem:argument-admissible`(ii)** is used through its numbers, `ArgumentNumbers.Supplies`.

## References

* Core `lem:argument-admissible`, `lem:first-frame-admissible`, `def:chain-sequences`,
  `def:regular-fields`, `prop:parameter-field`, `prop:membership-operation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField WalkFamilies

open scoped Label

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The frame of a regular gauge field with its current -/

/-- **The frame of the pair `(U, J(U))` on `W` is `(U, 0, 0, J(U))`** at the interior bonds of
`X ⊆ W` (Core, `lem:argument-admissible`, the form `p''`): its last form is the current. -/
theorem PairOn.frame_ofCurrent_p {m : ℕ} [NeZero m] {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)
    {W X : Finset (Site m)} (hX : X ⊆ W) (U : Config N m) {b : Fin 4 × Site m}
    (hb : b ∈ innerBondsIn X) :
    ((ofCurrent a hG W U).frame a ⟨0, 0, current a hG U⟩ X).p b.1 b.2 =
      current a hG U b.1 b.2 := by
  have hK : (SecondEntryForms.restrictCells ⟨0, 0, current a hG U⟩ W).K = 0 := by
    funext μ ν x
    exact ite_self _
  have hψ : (SecondEntryForms.restrictCells ⟨0, 0, current a hG U⟩ W).ψ = 0 := by
    funext x
    exact ite_self _
  unfold frame
  dsimp only
  rw [SecondEntryForms.withConfig_p_of_mem hb, hK, hψ,
    PairOn.toForm_of_mem _ (bondsIn_mono hX (innerBondsIn_subset_bondsIn X hb))]
  simp [PairOn.ofCurrent, Ds2, Dbw, D0, Dfw, Ad]

/-- **The frame `(V, 0, 0, J(V))` of a regular gauge field satisfies the conditions of
`prop:parameter-field`** (Core, `lem:argument-admissible`(ii) and `lem:first-frame-admissible`(iii),
for a gauge field instead of a pair): if `V` is regular on `W` with the constant `t`, and `t` is
small for the families in the sense of `ArgumentNumbers.AdmitsArguments` with `α = 0` and
`γ₀ = L³t`, the size of the current of a regular field, then the function `𝓗°(s; ·)` of the cubes
`B` is defined at the pair `(V, J(V))`, in the frame of this pair.

The lemma of the Core gives the frame with the last form cut at the interior bonds of the set where
the pair is read.  So it is applied on the enlargement of the cubes of `B` by one cube of the grid
of the side `L^{e+n}`, whose interior bonds contain the bonds of `B`, and `W` contains the
enlargement by two cubes of this grid. -/
theorem ArgumentNumbers.Supplies.isCubeFieldDefined_ofPair [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {K : ArgumentNumbers} {C : CubeSystem}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}
    {n w : ℕ} {hn : n ≤ C.k} {hG : G.LieInput} (hK : K.Supplies hG C.L)
    (hen : e + n ≤ C.mT + C.k) {κ : ℝ} {hw : w ≤ e}
    {E : ParameterFamilies (D.reblock w hw).toSeqDom hG C.eM n κ} {βd t : ℝ}
    (hE : K.AdmitsArguments D E βd t 0 ((C.L : ℝ) ^ 3 * t)) (heM : e ≤ C.eM)
    {A₀ B : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ A₀ B s) (hA₀ : A₀ ⊆ B)
    {W : Finset (Site C.size)}
    (hBW : (C.grid (e + n) hen).enlargeSites 2 ((C.pi n hn).unionSites B) ⊆ W)
    {V : GField G C.size} (hV : restrict W V ∈ regularFields D W hG t) :
    (D.reblock w hw).IsCubeFieldDefined E A₀ s
      (.ofPair V.toConfig (current (C.spacing 0 : ℂ) hG V.toConfig)) B where
  parameters := hs
  K_mem _ _ _ := (G.lieCSubmodule hG).zero_mem
  ψ_mem _ := (G.lieCSubmodule hG).zero_mem
  p_mem := current_mem (C.spacing 0 : ℂ) hG fun μ x ↦ G.carrier_le_complexified (V μ x).2
  skew _ _ _ := by simp [PairFrame.ofPair]
  adm := by
    set g := C.grid (e + n) hen
    set Z := (C.pi n hn).unionSites B
    have hdvd : g.side ∣ (C.pi n hn).side := pow_dvd_pow C.L (Nat.add_le_add_right heM n)
    have hZu : g.IsUnion Z := (CubeGrid.isUnion_unionSites B).of_dvd hdvd
    have hZW : g.enlargeSites 1 (g.enlargeSites 1 Z) ⊆ W := by
      rwa [CubeGrid.enlargeSites_enlargeSites]
    have hZ₁W := (g.subset_enlargeSites 1 _).trans hZW
    have hZZ₁ := g.subset_enlargeSites 1 Z
    have h := hK.admissible_frame hE hen (g.isUnion_enlargeSites 1 Z) hZW
      (DomainSeq.IsRegularArgument.ofCurrent hV hn hE.t_nonneg)
    have hsub : (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ⊆ Z :=
      CubeGrid.unionSites_mono (hs.fieldCubes_subset.trans (union_subset hA₀ subset_rfl))
    have hV' := eqOnBondsIn_toConfig_extend_restrict W V 1
    refine admissible_QXT_eqOn G _ _ _ _ _
      (GridMaps.admissible_mono h fun x hx ↦ hZZ₁ (hsub hx)) ⟨?_, ?_, ?_⟩
    · intro x hx
      change (0 : Mat) = if _ then (0 : Mat) else 0
      simp
    · intro μ x hx hx'
      rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
      have hb : (μ, x.cast D.size_eq_N0.symm) ∈ bondsIn Z := mem_bondsIn.2 ⟨hsub hx, hsub hx'⟩
      have hb₁ := innerBondsIn_mono ((siteNbhd_mono subset_rfl (by have := g.side_pos; omega)).trans
        (g.siteNbhd_subset_enlargeSites 1 Z)) (mk_mem_innerBondsIn_siteNbhd (hsub hx) μ)
      have hbW := bondsIn_mono (hZZ₁.trans hZ₁W) hb
      refine ⟨?_, ?_⟩
      · change V.toConfig.cast _ μ x = Config.cast _ (PairOn.toConfig _) μ x
        rw [Config.cast_apply_eq, Config.cast_apply_eq]
        have hc := PairOn.toConfig_of_mem (PairOn.ofCurrent (C.spacing 0 : ℂ) hG W
          ((SupportField.restrict W V).extend 1).toConfig) hbW
        exact (hc.trans (hV' _ hbW)).symm
      · change Form1.cast _ (current _ hG V.toConfig) μ x = Form1.cast _ (PairFrame.p _) μ x
        rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
        exact (current_congr_of_eqOnBondsIn _ hG (hV'.mono hZ₁W) hb₁).symm.trans
          (PairOn.frame_ofCurrent_p _ hG hZ₁W _ hb₁).symm
    · intro μ ν x _ _ _ _
      change (0 : Mat) = if _ then (0 : Mat) else 0
      simp

/-! ### The domains of the second field -/

/-- **Near a set with a margin in `Y` a sequence is the sequence localised to `Y`** (Core,
`def:localised-sequence`): let `D` be a sequence of the order `n`, and let the cubes of `π_n` within
one cube of `Z` lie in `Y`.  Then so do the cubes of the side `M_ca_n` within two cubes of `Z`, and
on them the domains of `D` lie in those of the localised sequence.  The first is `3M_c ≤ M`, and the
second holds since the distance to the complement of `Y` is more than `(4M_c + 2)a_n`. -/
theorem DomainSeq.Ω_inter_enlargeSites_grid_subset {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    (D : DomainSeq C.toScales e he R) (hL : 28 ≤ C.L) {n : ℕ} {hn : n ≤ C.k} {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc₂ : eMc + 2 ≤ C.eM) (hD : D.Ω (n + 1) = ∅) {heMc : eMc ≤ C.mT}
    (hle : eMc ≤ e) (hR : 27 ≤ R) {Z Y : Finset (Site C.size)}
    (hZ : (C.pi n hn).enlargeSites 1 Z ⊆ Y) (hen : eMc + n ≤ C.mT + C.k) :
    (C.grid (eMc + n) hen).enlargeSites 2 Z ⊆ Y ∧
      ∀ j, D.Ω j ∩ (C.grid (eMc + n) hen).enlargeSites 2 Z ⊆
        (D.localisedSeq eMc M₁ Y heMc hle hR n hn).Ω j := by
  have hside : (C.grid (eMc + n) hen).side = C.L ^ eMc * C.L ^ n := pow_add _ _ _
  have hM := Nat.mul_le_mul_right (C.L ^ n) (C.pow_eMc_le_M hL heMc₂)
  rw [mul_assoc] at hM
  have hpos : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  have hLn : C.L ^ n ≤ C.L ^ eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
  -- the sites of the enlargement are far from the complement of `Y`
  have hfar {x : Site C.size} (hx : x ∈ (C.grid (eMc + n) hen).enlargeSites 2 Z)
      {z : Site C.size} (hz : z ∉ Y) : (4 * C.L ^ eMc + 2) * C.L ^ n < dinf z x := by
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 (CubeGrid.enlargeSites_subset_siteNbhd _ 2 Z hx)
    have hzw : C.M * C.L ^ n < dinf z w := by
      by_contra! h
      exact hz (hZ ((C.pi n hn).siteNbhd_subset_enlargeSites 1 Z
        (mem_siteNbhd.2 ⟨w, hw, by rwa [mul_one, C.pi_side]⟩)))
    have := dinf_triangle z x w
    rw [hside] at hxw
    rw [add_mul, mul_assoc]
    omega
  refine ⟨fun x hx ↦ by_contra fun h ↦ ?_, fun j x hx ↦ ?_⟩
  · have := hfar hx h
    rw [dinf_self] at this
    omega
  · obtain ⟨hxj, hx⟩ := mem_inter.1 hx
    have hj : j ≤ n := by
      by_contra! h
      rw [subset_empty.1 ((D.Ω_anti (Nat.succ_le_of_lt h)).trans_eq hD)] at hxj
      exact notMem_empty _ hxj
    rw [localisedSeq_Ω_of_le hj, mem_inter]
    exact ⟨hxj, CubeSystem.mem_minimalDomain_of_le_dinf (by omega) hM₁ heMc₂ hn
      (fun z hz ↦ hfar hx hz) (by simp) hj⟩

namespace Label.AreSmallOld

section Domains

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)

omit [CompactSpace G.carrier] in
/-- **Near a set with a margin in `Y` the outer part of the cut sequence lies in the new sequence
localised to `Y`** (Core, `def:chain-sequences`, `lem:first-frame-admissible`(iii)): the case of
`DomainSeq.Ω_inter_enlargeSites_grid_subset` for the outer part, whose domains lie in those of the
new sequence. -/
theorem outerSeq_Ω_inter_enlargeSites_grid_subset {Z Y : Finset (Site C.size)}
    (hZ : (C.pi n ℓ.ord_le).enlargeSites 1 Z ⊆ Y) (hen : 𝔟.eMc + n ≤ C.mT + C.k) :
    (C.grid (𝔟.eMc + n) hen).enlargeSites 2 Z ⊆ Y ∧
      ∀ j, outerSeq[h𝒳, hL, 𝔟].Ω j ∩ (C.grid (𝔟.eMc + n) hen).enlargeSites 2 Z ⊆
        (h𝒳.newSeqOn 𝔟 hL Y).Ω j :=
  (outerSeq[h𝒳, hL, 𝔟].Ω_inter_enlargeSites_grid_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le
    (chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le) (heMc := 𝔟.heMc) le_rfl le_rfl hZ hen).imp_right
      fun h j ↦ (h j).trans (outerSeqOn_Ω_subset_newSeqOn_Ω subset_rfl j)

end Domains

section Field

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {κ : ℝ}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}

/-- **The field `𝐇₂` of the body is defined at a regular gauge field** (Core,
`lem:first-frame-admissible`(iii), `prop:membership-operation`), in the frame `(V, 0, 0, J(V))` and
for all parameters which live on the cubes of `(𝖻_X^{∼2})⁻`: if `V` is regular on `𝖻_X^{∼2}` for the
new sequence localised there, with a constant `t` which is small for the families of the field. The
function of the parameters is formed for the outer part of the cut sequence, whose units are at most
those of the new one.  This is the condition `second` of `Label.AreSmallOld.IsBodyDefined`. -/
theorem isCubeFieldDefined_bodySecond [ConnectedSpace G.carrier] (hX : X ∈ 𝒳)
    {K : ArgumentNumbers} (hK : K.Supplies 𝔫.toBoundaryParams.hG C.L) {βd t : ℝ}
    (hE : K.AdmitsArguments outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] E.outer βd t 0
      ((C.L : ℝ) ^ 3 * t)) {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2))
        (Cubes.shrink 1 (ℓ.bodyCubes X 2)) s₂) {V : GField G C.size}
    (hV : restrict (ℓ.bodyDomain X 2) V ∈ regularFields
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
        𝔫.toBoundaryParams.hG t) :
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) s₂
        (.ofPair V.toConfig (current (C.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG V.toConfig))
          (Cubes.shrink 1 (ℓ.bodyCubes X 2)) := by
  have hen : 𝔫.toBoundaryParams.eMc + n ≤ C.mT + C.k :=
    CubeSystem.le_of_le_k ℓ.ord_le 𝔫.toBoundaryParams.eMc_le_eM
  obtain ⟨h₁, h₂⟩ := h𝒳.outerSeq_Ω_inter_enlargeSites_grid_subset hL 𝔫.toBoundaryParams
    (CubeGrid.enlargeSites_unionSites_subset_iff.2 (subset_refl
      (Cubes.shrink 1 (ℓ.bodyCubes X 2)))) hen
  exact hK.isCubeFieldDefined_ofPair hen hE 𝔫.toBoundaryParams.eMc_le_eM hs
    (h𝒳.chainFieldCentre_subset.trans
      (labelFieldCentre_subset_shrink (h𝒳.subset_bodyCubes hX (by norm_num)))) subset_rfl
        (restrict_mem_regularFields_of_inter_subset h₁ h₂ hV)

end Field

end Label.AreSmallOld

end CoreLean.WilsonLoop
