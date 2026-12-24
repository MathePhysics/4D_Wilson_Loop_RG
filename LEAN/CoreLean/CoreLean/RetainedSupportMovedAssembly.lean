module

public import CoreLean.RetainedSupportExteriorMove
public import CoreLean.RetainedAdmissiblePrincipalHolomorphy
public import CoreLean.RetainedVariationalConstraintChart

@[expose] public section

/-! Reassemble the supported interior and exterior moves in the principal axial gauge. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge
  PairConcrete BlockFormDirichlet LayerBump RelativeAverage SFBounds LatticePaths
  MultiscaleAverages SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat

private theorem support_moved_block_inside (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (p : BPt S) (hp : 1 ≤ p.val.1)
    (x : Fine) (hx : S.ef x ∈ S.Δy p.val) : S.ef x ∈ Ω := by
  apply S.wide_domain_ii hΩ hRM hp p.property.1 p.property.2
  have h := S.mem_Δ_dist hx
  linarith only [h, (Lattices.sp_pos (k := S.k) S.Lpos 0).le,
    (Lattices.sp_pos (k := S.k) S.Lpos p.val.1).le]

/-- The exterior form changes neither the positive-scale principal gauge
nor its scale-zero identity values. -/
theorem retained_support_moved_gauge_eq [NeZero N] (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) (B : Rows) (H : Forms) :
    let A := retainedSupportExteriorForm W Ω hΩ B
    principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • (H + A))) =
      principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • H)) := by
  classical
  intro A
  funext x
  let p := determiningBlockOfFine S x
  have hx : S.ef x ∈ S.Δy p.val := mem_determiningBlockOfFine S x
  by_cases hp : p.val.1 = 0
  · exact (principalAdmissibleTransformation_scale_zero S U _ p hp x hx).trans
      (principalAdmissibleTransformation_scale_zero S U _ p hp x hx).symm
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  refine principalAdmissibleTransformation_move_congr_on_determining_block S .mean p hSize
    (fun _ _ _ _ => rfl) ?_ x hx
  intro i z hz hz'
  have hInside : z ∈ bondsOf (S.ef ⁻¹' Ω) i :=
    ⟨support_moved_block_inside Ω hΩ hRM p (Nat.pos_of_ne_zero hp) z hz,
      support_moved_block_inside Ω hΩ hRM p (Nat.pos_of_ne_zero hp) _ hz'⟩
  simp [A, retainedSupportExteriorForm, hInside]

private theorem support_moved_zero_scale_on_exterior (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (i : Fin 4) (x : Fine) (hx : x ∉ bondsOf (S.ef ⁻¹' Ω) i) :
    (determiningBlockOfFine S x).val.1 = 0 := by
  let p := determiningBlockOfFine S x
  obtain ⟨y, _, hScale, hCentre⟩ := determiningBlock_fine_centre S p
  have hxScale : S.toDomSeq.sc x = p.val.1 := by
    rw [← sc_bc, hCentre x (mem_determiningBlockOfFine S x), hScale]
  by_contra! hp
  have hx₁ : S.ef x ∈ S.Ω 1 := S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff x 1).mpr (hxScale.symm ▸ Nat.pos_of_ne_zero hp))
  have hxD := retained_nested_wide_margin Ω hΩ (S.ef x) hx₁ (S.ef x)
    (by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1])
  have hFine : a0 S ≤ sp S.L S.k 1 := by
    simpa only [sp, pow_zero, one_mul, a0] using S.sp_mono (Nat.zero_le 1)
  have hWide : a0 S ≤ 2 * sp S.L S.k 1 := hFine.trans
    (le_mul_of_one_le_left (Lattices.sp_pos (k := S.k) S.Lpos 1).le (by norm_num))
  have hxD' := retained_nested_wide_margin Ω hΩ (S.ef x) hx₁ (S.ef (x + unit _ i))
    ((support_neighbor_dist S x i).trans hWide)
  exact hx ⟨hxD, hxD'⟩

/-- The combined move in the principal gauge is the exterior move of the
interior representative. -/
theorem retained_support_moved_field_eq [NeZero N] (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) (B : Rows) (H : Forms)
    (hH : ∀ i x, x ∉ bondsOf (S.ef ⁻¹' Ω) i → H i x = 0) :
    let A := retainedSupportExteriorForm W Ω hΩ B
    let Z := AverageHolo.moveC U (aC S • H)
    let V := AverageHolo.moveC U (aC S • (H + A))
    V.gauge (principalAdmissibleTransformation S .mean U V) =
      AverageHolo.moveC (Z.gauge (principalAdmissibleTransformation S .mean U Z)) (aC S • A) := by
  classical
  intro A Z V
  let w := principalAdmissibleTransformation S .mean U Z
  have hGauge : principalAdmissibleTransformation S .mean U V = w := retained_support_moved_gauge_eq W Ω hΩ hRM U B H
  have hAd : AdF w (aC S • A) = aC S • A := by
    funext i x
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i
    · simp [A, retainedSupportExteriorForm, AdF, hx, Ad]
    · have hw : w x = 1 := principalAdmissibleTransformation_scale_zero S U Z _
        (support_moved_zero_scale_on_exterior Ω hΩ i x hx) x (mem_determiningBlockOfFine S x)
      simp [AdF, hw, Ad]
  have hMove : V = AverageHolo.moveC Z (aC S • A) := by
    funext i x
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i
    · simp [V, Z, A, retainedSupportExteriorForm, AverageHolo.moveC, hx]
    · simp [V, Z, AverageHolo.moveC, hH i x hx]
  rw [hGauge, hMove, ← moveC_gauge, hAd]

/-- Reassembly gives the full prescribed layer data and carries the
interior stationarity of the axial representative to the combined move. -/
theorem retained_support_moved_assemble [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (V₀ : LBond S → Matˣ) (B : Rows) (H : Forms)
    (hH : ∀ i x, x ∉ bondsOf (S.ef ⁻¹' Ω) i → H i x = 0) :
    let BExt := retainedSupportExteriorData W Ω B
    let A := retainedSupportExteriorForm W Ω hΩ B
    let Z := AverageHolo.moveC U (aC S • H)
    let V := AverageHolo.moveC U (aC S • (H + A))
    let C := Z.gauge (principalAdmissibleTransformation S .mean U Z)
    let C' := V.gauge (principalAdmissibleTransformation S .mean U V)
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S C c = retainedBackgroundMovedData V₀ (B - BExt) c) →
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S C' c = retainedBackgroundMovedData V₀ B c) ∧
    (CriticalField S hG C → CriticalField S hG C') := by
  classical
  intro BExt A Z V C C' hData
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (by omega : 2 * S.L ≤ 5 * S.L).trans hRM
  have hEq : C' = AverageHolo.moveC C (aC S • A) := retained_support_moved_field_eq W Ω hΩ hRM U B H hH
  rw [hEq]
  refine ⟨?_, retained_support_exterior_critical hG W Ω hΩ hRM₂ C B⟩
  intro c hc
  have hLayer := retained_support_exterior_move_data W Ω hΩ hRM₂ C B c hc
  change layerData S (AverageHolo.moveC C (aC S • A)) c = _
  rw [hLayer, retainedBackgroundMovedData, hData c hc]
  change expU (Complex.I • BExt c) * (expU (Complex.I • (B c - BExt c)) * V₀ c) =
    expU (Complex.I • B c) * V₀ c
  by_cases h : c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω
  · simp [BExt, retainedSupportExteriorData, h]
  · simp [BExt, retainedSupportExteriorData, h]

end

end CoreLean.RetainedVariational
