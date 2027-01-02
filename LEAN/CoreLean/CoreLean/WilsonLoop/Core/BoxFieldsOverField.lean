module

public import CoreLean.WilsonLoop.Core.BoxPairCentreExists
public import CoreLean.WilsonLoop.Core.ChainBoxAtTerm
public import CoreLean.WilsonLoop.Core.ChainHalfData
public import CoreLean.WilsonLoop.Core.ChainOperationField

/-!
# The fields of a box over a gauge field

At the averages of a gauge field the background and the reference field of the box of a treated component have values in `G`. Here these values are supplied as fields, with the bounds which the chain over the gauge field needs.

## Main statements

* `HasSupportMovedMinimiser.exists_boxFields`: the two fields of a box, for every field of `T^{(n)}` with small plaquettes in the component.

## References

* Core, `def:box-pair` with the remark after it, `prop:box-background`, `prop:box-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The fields of a box over a gauge field** (Core, the remark after `def:box-pair`, `prop:box-background`, `prop:box-pair`). Let `ε` satisfy `eq:box-general-smallness` and `C₂₄M⁷ε ≤ c₁₄`, and let `V` be a field of `T^{(n)}` with plaquettes of at most `ε` in the component `X`. Then there are fields `V_Λ` and `V₀` with values in `G` which on the bonds of
`T^{(n)}` with an end in the box are the background and the reference field of the box at `V`. The four objects of the box at `V` are within `C₂₄M⁷ε` of those of the centre, and the plaquettes of the background in `X` are at most `B₈M⁶ε`. -/
theorem HasSupportMovedMinimiser.exists_boxFields {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hp : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) (hc₁₀' : 0 < c₁₀') :
    ∃ d : ℝ, 0 < d ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X) (ε : ℝ), 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ d → (C.M : ℝ) ^ 5 * C.R n * ε ≤ d → C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
      ∀ V : GField G (C.cellNum n), C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V → ∀ R : SignedPerm (Fin 4),
      ∃ VΛ V₀ : GField G (C.cellNum n),
        (∀ b ∈ ℓ.treatedBoxBonds P X, VΛ.toConfig b.1 b.2 = ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig b.1 b.2) ∧
        (∀ b ∈ ℓ.treatedBoxBonds P X, V₀.toConfig b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig n b.1 b.2) ∧
        hX.BoxPairProperty hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig (C₂₄ * (C.M : ℝ) ^ 7 * ε) ∧
        (∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X), VΛ b.1 b.2 = 𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R) V b.1 b.2) ∧
        𝔫.cubeTest.BoxBackgroundProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V (B₈ * (C.M : ℝ) ^ 6 * ε) (C₁₄ * (C.M : ℝ) ^ 7 * ε / 5) (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) := by
  obtain ⟨e, he, hec, Hcen⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb
  refine ⟨min (5 * e) (5 * c₁₀'), lt_min (by linarith only [he]) (by linarith only [hc₁₀']), ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 h7 V hV R
  have huse : 𝔫.UsesMinimiserConstants K hr hG eMc := h𝔫.toUsesMinimiserConstants
  have hM₂ : eMc ≤ C.eM₂ := h𝔫.eMc_le_eM₂
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, ← huse.mean_eq]
    exact h𝔱
  have h16e : (C.M : ℝ) ^ 16 * ε ≤ 5 * e := h16.trans (min_le_left _ _)
  have h5e : (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * e := h5.trans (min_le_left _ _)
  obtain ⟨hcen, hgau⟩ := Hcen C 𝔫 huse hM₂ .mean ht n ℓ P X hX ε hε h16e h5e V hV R
  obtain ⟨z, hz⟩ : ∃ z : BoxPairCentre C n G, z = ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V := ⟨_, rfl⟩
  have houter : z.outer = V := by rw [hz]; rfl
  have hprop : hX.BoxPairProperty hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig (C₂₄ * (C.M : ℝ) ^ 7 * ε) :=
    hp C hL 𝔫 huse hM₂ .mean ht n ℓ P X hX ε hε (h16.trans (min_le_right _ _)) (h5.trans (min_le_right _ _)) h7 V hV R V.toConfig (GaugeGroup.IsMoveOn.self hG hε.le)
  have hbg : 𝔫.cubeTest.BoxBackgroundProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V (B₈ * (C.M : ℝ) ^ 6 * ε) (C₁₄ * (C.M : ℝ) ^ 7 * ε / 5) (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) := by
    rw [h𝔫.cubeTest_eq]
    exact hb.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 n ℓ P.toOperationParams X hX ε hε (h16e.trans (mul_le_mul_of_nonneg_left hec (by norm_num))) (h5e.trans (mul_le_mul_of_nonneg_left hec (by norm_num))) V hV
  rw [← hz] at hcen hgau hprop ⊢
  -- the background and the reference field at the field of the centre have values in `G`
  have hback : ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z V.toConfig = (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R) V).toConfig := by
    have h := hcen.boxPairBackground_eq
    rwa [houter] at h
  obtain ⟨u, -, -, hu⟩ := Label.exists_boxPairReference_eq_averages_of_mem_bondsMeeting hcen fun x _ ↦ hgau x
  rw [houter] at hu
  refine ⟨𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R) V,
    Data.averages 𝔫.cubeTest.hr (((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1).gauge u) n, fun b _ ↦ ?_, fun b hb' ↦ ?_, hprop, fun _ _ ↦ rfl, hbg⟩
  · exact (congrFun₂ hback b.1 b.2).symm
  · exact (hu n ℓ.ord_le b le_rfl hb' fun h ↦ absurd h (lt_irrefl n)).symm

end CoreLean.WilsonLoop

end
