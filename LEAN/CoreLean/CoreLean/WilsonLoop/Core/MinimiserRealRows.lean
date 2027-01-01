module

public import CoreLean.WilsonLoop.Core.MinimiserRealRow
public import CoreLean.WilsonLoop.Core.MinimiserSecondCentre
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# The real rows of a minimiser about its centre

For data which are regular with a small constant, and a continuation of their minimal configuration
which is regular on a neighbourhood of the support, the small real rows have the properties which
give the derivative of the minimiser (Core, `lem:complex-minimisers`): criticality, the values of
the averages, the regularity of the data, and the second centre.

## Main statements

* `CoreLean.WilsonLoop.exists_isRealRow_supportBackgroundField`: the small real rows of a centre.

## References

* Core `lem:complex-minimisers`, `thm:background-field`, `lem:support-moved-minimiser`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex PairConcrete RetainedVariational WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The small real rows of a centre** (Core, `lem:complex-minimisers`).  For a number `ϑ₀ > 0` and
the numbers `K` and `Kd` of the minimiser and of the moved minimiser there are `a > 0` with
`C'_d a ≤ a^v_1` and `ϑ > 0`, such that for a sequence of domains which fits `K`, a support `W`,
data `V₀` regular on `W` with the constant `ϑ`, and a continuation `U` of their minimal
configuration which is regular with the constant `ϑ` on a set `𝒩 ⊇ W`, the following holds: `(V₀, U)`
is a base of the background field with the radius `C_d a` and the bound `B₆`, the data are regular on
the lattice of the operators with the constant `ϑ₀`, and every real row `B` with `‖B‖ < ϑ` has the properties of a real row with the constant `ϑ₀`. -/
theorem exists_isRealRow_supportBackgroundField [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {ϑ₀ : ℝ} (hϑ₀ : 0 < ϑ₀) :
    ∃ a ϑ : ℝ, 0 < a ∧ Kd.Cd' * a ≤ K.a₁v ∧ 0 < ϑ ∧ ϑ ≤ a ∧
      ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R),
      K.Fits D → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) (V₀ : Data G S),
      IsRegularData hr D W.sites V₀ ϑ →
      ∀ (U : GField G S.size) (𝒩 : Finset (Site S.size)), W.sites ⊆ 𝒩 →
      SupportField.restrict W.sites U =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ →
      SupportField.restrict 𝒩 U ∈ regularFields D 𝒩 hG ϑ →
      D.IsSupportBackgroundBase hG W.sites K.a₀v V₀ U (Kd.Cd * a) Kd.B₆ ∧
      RegularDataOn D.toSeqDom (S.toTorus W.sites) (V₀.toLayer D) ϑ₀ ∧
      ∀ B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ, (∀ c, B c ∈ G.lie) → ‖B‖ < ϑ →
        IsRealRow (S := D.toSeqDom) hG (S.toTorus W.sites) (U.toConfig.cast D.size_eq_N0)
          (V₀.toLayer D)
          (D.supportBackgroundField hG W.sites V₀ U (Kd.Cd * a) Kd.B₆) ϑ₀ B := by
  obtain ⟨cR, CR, hcR, hCR, hmoved⟩ :=
    retained_background_moved_data_regular_on G G.isClosed_mats L
  obtain ⟨cr, Cr, hcr, hCr, hrow⟩ := exists_isRealRow hG hL
  have hCd := Kd.one_le_Cd
  have hCd' : 5 ≤ Kd.Cd' := by linarith only [hCd, Kd.one_add_four_mul_Cd_le]
  have hCd₀ : 0 < Kd.Cd' := by linarith only [hCd']
  have hB₆ := Kd.B₆_nonneg
  have ha₁ := K.a₁v_pos
  have hav := avgDomainConst_pos (N := N) hr.pos (by omega : 0 < L)
  have hCR₀ : 0 < CR := by linarith only [hCR]
  have hCr₀ : 0 < Cr := by linarith only [hCr]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (K.a₁v / Kd.Cd') (avgDomainConst N r L) := ⟨_, rfl⟩
  have ha₀ : 0 < a := by rw [ha]; positivity
  have haK : Kd.Cd' * a ≤ K.a₁v := (le_div_iff₀' hCd₀).1 (ha ▸ min_le_left _ _)
  have haD : a ≤ avgDomainConst N r L := ha ▸ min_le_right _ _
  have haa : a ≤ K.a₁v := (le_mul_of_one_le_left ha₀.le (by linarith only [hCd'])).trans haK
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min (a / CR) cR) (min (min cr (cr / (Kd.B₆ + 1)))
    (min (1 / 4) (ϑ₀ / Cr))) := ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have h₁ : ϑ ≤ a / CR := hϑ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : ϑ ≤ cR := hϑ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : ϑ ≤ cr := hϑ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₄ : ϑ ≤ cr / (Kd.B₆ + 1) :=
    hϑ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₅ : ϑ ≤ 1 / 4 := hϑ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₆ : ϑ ≤ ϑ₀ / Cr :=
    hϑ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCϑ : CR * ϑ ≤ a := (le_div_iff₀' hCR₀).1 h₁
  have hϑa : ϑ ≤ a := (le_mul_of_one_le_left hϑp.le (by linarith only [hCR])).trans hCϑ
  have hBϑ : Kd.B₆ * ϑ ≤ cr := by
    have h₇ := (le_div_iff₀' (by linarith only [hB₆] : 0 < Kd.B₆ + 1)).1 h₄
    linarith only [h₇, hϑp]
  have hCrϑ : Cr * ϑ ≤ ϑ₀ := (le_div_iff₀' hCr₀).1 h₆
  refine ⟨a, ϑ, ha₀, haK, hϑp, hϑa, ?_⟩
  intro S e he R _ D hD hM hR heM₁ W V₀ hV₀ U 𝒩 hW𝒩 hU hU𝒩
  obtain rfl : S.L = L := hD.L_eq
  have H := hK.minimiserHyp hD W
  have hRM := H.two_mul_L_le
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; omega
  have heM₁1 : 1 ≤ K.eM₁ := by have := K.two_le_eM₁; omega
  have hmT : 2 ≤ S.mT := by
    have h := hD.ten_mul_lt
    have h' : S.L ^ K.eM₁ < S.L ^ S.mT := by omega
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < S.L)).1 h'
    have := K.two_le_eM₁
    omega
  have hwide := W.isWide hR₂
  have hcol : SupportCollar D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W.sites) := by
    rw [D.ef_preimage_toTorus]; exact H.supportCollar
  -- the bases at regular data
  have hbases (V : Data G S) (hV : IsRegularData hr D W.sites V a) (U' : GField G S.size)
      (hU' : SupportField.restrict W.sites U' =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) :
      D.IsSupportBackgroundBase hG W.sites K.a₀v V U' (Kd.Cd * a) Kd.B₆ :=
    hS D hD heM₁ W hM hR V _ a ha₀.le haK hV
      (H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (hV.mono haa)) U' hU'
  have hbase := hbases V₀ (hV₀.mono hϑa) U hU
  -- the regularity on the lattice of the operators
  have hV₀D : RegularDataOn D.toSeqDom (S.toTorus W.sites) (V₀.toLayer D) ϑ := by
    have h := (W.isRegularData_iff hr heM₁1 hRM (hϑa.trans haD)).1 hV₀
    rw [← D.ef_preimage_toTorus] at h
    exact retained_support_regular_data_on D.toSeqDom _ _ h
  have hregB (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ c, B c ∈ G.lie)
      (hBn : ‖B‖ < ϑ) (V : Data G S)
      (hV : V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) B) :
      IsRegularData hr D W.sites V a := by
    have h := (hmoved D.toSeqDom rfl hRM (S.toTorus W.sites) hwide (V₀.toLayer D) ϑ hϑp.le h₂ hV₀D
      (V₀.toLayer_mem D) B hBn.le hB).2
    rw [← hV] at h
    have h' : IsRegularData hr D W.sites V (CR * ϑ) := by
      rw [W.isRegularData_iff hr heM₁1 hRM (hCϑ.trans haD), ← D.ef_preimage_toTorus]
      refine (supportedRegularData_iff_regularDataOn D.toSeqDom
        (D.toSeqDom.ef ⁻¹' S.toTorus W.sites) (V.toLayer D) (CR * ϑ)).2 fun j i k x hp hx ↦ ?_
      exact h j i k x hp fun a b ↦ Set.image_preimage_subset _ _ (hx a b)
    exact h'.mono hCϑ
  have hϑϑ₀ : ϑ ≤ ϑ₀ := (le_mul_of_one_le_left hϑp.le hCr).trans hCrϑ
  refine ⟨hbase, fun j i k x hp hx ↦ (hV₀D j i k x hp hx).trans hϑϑ₀, fun B hB hBn ↦ ?_⟩
  have hρ : ϑ ≤ Kd.Cd * a := hϑa.trans (le_mul_of_one_le_left ha₀.le hCd)
  obtain ⟨hw, hdata, hcentre⟩ := DomainSeq.isSecondCentre H.toMinimiserUniquenessHyp H.hasCollar hbase
    (hV₀.mono (hϑa.trans haa)) hU h₅ hρ
    (fun B' hB' hB'n V hV ↦ (hregB B' hB' hB'n V hV).mono haa) hB hBn
    (fun V hV U' hU' ↦ ⟨Kd.Cd * a, Kd.B₆, by positivity, hbases V (hregB B hB hBn V hV) U' hU'⟩)
  have hres := hrow D.toSeqDom rfl hmT hRM (S.toTorus W.sites)
    (Site.cast D.size_eq_N0 '' (𝒩 : Set (Site S.size))) hwide hcol
    (by rw [D.ef_preimage_toTorus]; exact Set.image_mono hW𝒩)
    (U.toConfig.cast D.size_eq_N0) (V₀.toLayer D) ϑ hϑp.le h₃
    (by rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _)
    (RetainedSmallField.retainedBaseFieldBounds_mono
      ((retainedBaseFieldBounds_iff_restrict_mem_regularFields hϑp.le U).2 hU𝒩) h₃)
    (V₀.toLayer_mem D) hV₀D
    (D.supportBackgroundField hG W.sites V₀ U (Kd.Cd * a) Kd.B₆) (Kd.Cd * a) Kd.B₆ hB₆
    hbase.isLandauFamilyOn_supportBackgroundField B ⟨hB, hBn.le.trans hρ⟩ hBn.le
    ((mul_le_mul_of_nonneg_left hBn.le hB₆).trans hBϑ) hw hdata hcentre
  exact
    { hres with
      regular := fun j i k x hp hx ↦ (hres.regular j i k x hp hx).trans hCrϑ
      regular_layerData := fun j i k x hp hx ↦ (hres.regular_layerData j i k x hp hx).trans hCrϑ }

end CoreLean.WilsonLoop
