module

public import CoreLean.WilsonLoop.Core.WilsonLocalComplexData
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexOrders

/-!
# The real centre of the pair at vanishing fields — `prop:wilson-local-complex`, Step B

Step B of `prop:wilson-local-complex` compares the action of a small and old component at the
averages `e^{i𝔠}V` with that at the real centre with the averages `V` and vanishing fields.  This
file collects the hypotheses on the centre and the bounds of the data of the last stage about it.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsPairCentre`: the real centre with the averages `V` and
  vanishing fields, in the setting of `prop:box-pair`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxPairConstants.exists_isMoveOn_of_isPairCentre`: the
  data of the last stage at `(𝔠, B')` as moves of those of the centre.

## References

* Core, `prop:wilson-local-complex` (Step 1 and Step B), `lem:label-data-complex`, `prop:box-pair`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ}

/-- **The real centre of the pair at vanishing fields** (Core, `prop:wilson-local-complex`, Step 1
and Step B; `prop:box-pair`): `r_⋄` satisfies `eq:box-general-smallness` with `c₁₀`, the plaquettes
of `V` in `X` are at most `r_⋄`, and `Z` is the real centre with the averages `V`, the field `F` and
the vanishing fields `B' = 0`, `B_j = 0`, with data which are regular with the constant `a`. -/
structure Label.IsSmallOld.IsPairCentre {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
    (R : SignedPerm (Fin 4)) (c₉ B₈ c₁₀ rd a : ℝ) (V : GField G (C.cellNum n))
    (F : ComplexData N C.toScales) (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) :
    Prop where
  /-- The number `r_⋄` is positive. -/
  pos : 0 < rd
  /-- The first inequality of `eq:box-general-smallness`. -/
  pow_sixteen : (C.M : ℝ) ^ 16 * rd ≤ 5 * c₁₀
  /-- The second inequality of `eq:box-general-smallness`. -/
  pow_five : (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * c₁₀
  /-- The plaquettes of `V` in `X` are at most `r_⋄`. -/
  plaqSmallOn : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) rd V
  /-- The data of the last stage are those at the averages `V` and `B' = 0`. -/
  data_eq : Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V V.toConfig 0 F
  /-- The fields `B_j` vanish. -/
  coord_eq : Z.coord = fun _ _ ↦ 0
  /-- The data are regular with the constant `a` at every stage. -/
  isRegularCentre : hX.IsRegularCentre hL 𝔫 Kd a Z

/-- `C₂₄M⁷r_⋄ ≤ K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄` in the conditions on the radius `r_⋄`. -/
theorem mul_le_of_pow_mul_one_add_mul_le {Kc x rd c : ℝ} (hKc : 1 ≤ Kc) (hx : 0 ≤ x)
    (hrd : 0 ≤ rd) {k : ℕ} (h : Kc ^ k * ((1 + x) * rd) ≤ c) : x * rd ≤ c := by
  refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKc)).trans h)
  linarith

/-- **The data of the last stage about the real centre** (Core, `prop:wilson-local-complex`, Step 1;
`lem:label-data-complex`): there is `c > 0`, depending on the numbers of `prop:box-pair` only, with
the following property.  Let `Z` be the real centre of the pair at vanishing fields with
`C₂₄M⁷r_⋄ ≤ c`, and `0 < ρ ≤ r_⋄`, `‖𝔠‖_∞ ≤ ρ`.  The data of the last stage at the averages
`e^{i𝔠}V` are moves of those of `Z`

* by at most `32(1 + C₂₄M⁷)ρ` at a field `B'` with `‖B'‖_∞ ≤ ρ`;
* by at most `6C₂₄M⁷ρ` at `B' = 0`, and by `6C₂₄M⁷ρ a_i/a_n` at the bonds of the layer `i` with an
  end in `Λ_X`. -/
theorem MinimiserConstants.IsBoxPairConstants.exists_isMoveOn_of_isPairCentre
    {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
    {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ} (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄)
    (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {rd a : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ rd a V F Z → C₂₄ * (C.M : ℝ) ^ 7 * rd ≤ c →
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ rd → ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ρ →
      (∀ {B' : hX.BoxCoordinates hL hG}, ‖B'‖ ≤ ρ → ∀ i (hi : i ≤ C.k),
        G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i)
          (32 * (1 + C₂₄ * (C.M : ℝ) ^ 7) * ρ)
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V (𝔠.move V) B'.toField F i)) ∧
      ∀ i (hi : i ≤ C.k),
        G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i)
          (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ρ))
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V (𝔠.move V) 0 F i) ∧
        G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩
            C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)) (Z.data.toComplex i)
          (6 * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) * (C.spacing i / C.spacing n))
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V (𝔠.move V) 0 F i) := by
  obtain ⟨c₁, hc₁, h₁⟩ := hbox.exists_isMoveOn_lastStageData hC₂₄
  obtain ⟨c₂, hc₂, h₂⟩ := hbox.exists_isMoveOn_lastStageData_spacing hC₂₄
  refine ⟨min c₁₄ (min c₁ c₂), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R rd a V F Z hZ hsm ρ hρ hρr 𝔠 h𝔠
  simp only [le_min_iff] at hsm
  obtain ⟨hs₀, hs₁, hs₂⟩ := hsm
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  refine ⟨fun {B'} hB' i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hnear := Label.IsSmallOld.isNearRealFields_zero (hX := hX) (hL := hL) V (c := 𝔠)
      (x := (B', 0)) (r := ρ) h𝔠 (by rw [Prod.norm_mk, norm_zero]; exact max_le hB' hρ.le)
    rw [hZ.data_eq]
    exact h₁ C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX rd ρ hρ hρr
      hZ.pow_sixteen hZ.pow_five hs₀ hs₁ V hZ.plaqSmallOn R _ hnear.isMoveOn _ 0 F
      (fun i hi b _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hc₁.le⟩) hnear.box i hi
  · have hnear := Label.IsSmallOld.isNearRealFields_zero (hX := hX) (hL := hL) V (c := 𝔠)
      (x := 0) (r := ρ) h𝔠 (by rw [norm_zero]; exact hρ.le)
    rw [hZ.data_eq]
    exact h₂ C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX rd ρ hρ hρr
      hZ.pow_sixteen hZ.pow_five hs₀ hs₂ V hZ.plaqSmallOn R _ hnear.isMoveOn F i hi

end CoreLean.WilsonLoop
