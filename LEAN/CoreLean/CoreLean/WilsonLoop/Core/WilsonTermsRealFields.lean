module

public import CoreLean.WilsonLoop.Core.WilsonTermsOfTerm
public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The Wilson terms at real fields of the box with a larger bound

Core (`BALABAN_CORE.tex`), the last assertion of `prop:wilson-terms`: `eq:wilson-terms` in any small and old component `X`, at every real field `B'` of the box with `‖B'‖_∞ ≤ d`, `d = ℓ^{3r} ε_n`, with the bound `η_W^+`, which is `η_W` with `2d` in the place of `δ'_n`. The field `B'` need not be
that of a field of the term, and its bound is larger than the threshold `δ'_n` of the operation.

The proof is that of the first assertion: `δ'_n` enters `HasSupportMovedMinimiser.exists_wilsonTerms` only as a bound of `B'`, so that the theorem applies to the operation with the threshold `2d` at the order `n` (`ROperationParams.withThreshold`).

* `HasSupportMovedMinimiser.exists_wilsonTerms_of_norm_le`: the statement.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup SequenceIndex

/-- The parameters of an operation with the threshold `d` in the place of `δ'_n`. -/
def ROperationParams.withThreshold (P : ROperationParams) (n : ℕ) (d : ℝ) (hd : 0 < d) : ROperationParams :=
  { P with
    δ' := Function.update P.δ' n d
    δ'_pos := fun j ↦ by
      rcases eq_or_ne j n with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact P.δ'_pos j }

theorem ROperationParams.withThreshold_δ' (P : ROperationParams) (n : ℕ) (d : ℝ) (hd : 0 < d) : (P.withThreshold n d hd).δ' n = d :=
  Function.update_self ..

/-- The size of the fields of a component with the threshold `d` in the place of `δ'_n` is at most the old one plus `d`. -/
theorem Label.labelDataSize_withThreshold_le (C : CubeSystem) (P : ROperationParams) (n : ℕ) {d : ℝ} (hd : 0 < d) (δ ε : ℝ) : labelDataSize C (P.withThreshold n d hd) n δ ε ≤ labelDataSize C P n δ ε + d := by
  have h1 : ∑ j ∈ Finset.Ico (P.oldOrder n) n, (P.withThreshold n d hd).δ' j = ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j := sum_congr rfl fun j hj ↦ Function.update_of_ne (mem_Ico.1 hj).2.ne _ _
  have h2 : labelDataSize C (P.withThreshold n d hd) n δ ε = (C.M : ℝ) ^ 7 * ε + d + P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) + ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j := by
    have h3 : labelDataSize C (P.withThreshold n d hd) n δ ε = (C.M : ℝ) ^ 7 * ε + (P.withThreshold n d hd).δ' n + P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
        ∑ j ∈ Finset.Ico (P.oldOrder n) n, (P.withThreshold n d hd).δ' j := rfl
    rw [h3, h1, P.withThreshold_δ' n d hd]
  rw [h2, labelDataSize]
  linarith only [(P.δ'_pos n).le]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The Wilson terms at a real field of the box with the bound `d = ℓ^{3r} ε_n`** (Core, `prop:wilson-terms`, the last assertion). Let `X` be small and old, let the tests of the box and the cube factors in `X` not vanish at the field `V = V_n` (`Label.IsBoxTested`), and let the data `D_h` of the field `F` of the label be
regular with the constant `a_⋆`. There is an extension `V^e` of `V` from the bonds outside the box with plaquettes of at most `5ε_n` in `X`; the background `U^r_0` of the box and `V_0` are formed at `V^e`, and read its values on the outer bonds only. For every orientation and every real `B'` on `𝐁_0` with `‖B'‖_∞ ≤ d`, the data of the last stage with `e^{iB'}V_0` on `𝐁_0` have values `W` in `G` and are regular with the constant
`2a_⋆`, so that their axial minimiser `U(B')` exists; `U_0 = U(0)` is a base of the background field, and `eq:wilson-terms` holds with `U(B')` in the place of `U''_{n,X}` with an error of at most `η_W^+` (`wilsonTermsBound` with `2d` in the place of `δ'_n`), which is at most every given `η > 0` for small couplings. -/
theorem HasSupportMovedMinimiser.exists_wilsonTerms_of_norm_le (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants} (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    ∃ a₀ C₀ c : ℝ, 0 < a₀ ∧ 0 ≤ C₀ ∧ 0 < c ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∀ (a : AdmissibleConstants) (M : ℕ) (η : ℝ), 0 ≤ a.q₁ → 0 < η → ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X), 𝔫.HasSystemNumbers n → S.κs ≤ 1 / 4 → P.aStar = aStar → P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      ∀ (V : GField G (S.cellNum n)) (F : Data G S.toScales), ℓ.IsBoxTested P X 𝔫 V → IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X F) P.aStar →
      ∃ Ve : GField G (S.cellNum n), S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (5 * S.ε n) Ve ∧ (∀ b ∈ S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), Ve b.1 b.2 = V b.1 b.2) ∧
        ∃ hd : 0 < 2 * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (3 * a.r) * S.ε n), wilsonTermsBound S.toCubeSystem (P.withThreshold n _ hd) n C₀ c (S.coupling n) (5 * S.ε n) ≤ η ∧
        ∀ (R : SignedPerm (Fin 4)) (B' : ∀ i, Fin 4 × Site (S.cellNum i) → Matrix (Fin N) (Fin N) ℂ),
          (∀ i (hi : i ≤ S.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ (3 * a.r) * S.ε n) →
          ∃ W W₀ : Data G S.toScales, W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ (5 * S.ε n) R Ve Ve.toConfig B' F.toComplex ∧ W₀.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ (5 * S.ε n) R Ve Ve.toConfig (fun _ _ ↦ 0) F.toComplex ∧
            IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) W (2 * P.aStar) ∧
            ∀ U₀ : GField G S.size, SupportField.restrict (ℓ.componentSupport X) U₀ = hX.localMinimiser hL 𝔫 P.depth W₀ →
              (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase 𝔫.cubeTest.hG (ℓ.componentSupport X) 𝔫.cubeTest.a₀v W₀ U₀ (Kd.Cd * (2 * P.aStar)) Kd.B₆ ∧
              |(S.coupling n)⁻¹ ^ 2 * (plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X) (ℓ.boxActionWeight X) ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) Ve).extend 1).toConfig).re -
                  (S.coupling n)⁻¹ ^ 2 * (plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.localMinimiser hL 𝔫 P.depth W).extend 1).toConfig).re +
                  (S.coupling n)⁻¹ ^ 2 / 2 * ∑ p ∈ plaquettesIn ((S.pi n ℓ.ord_le).unionSites X), ℓ.boxShellActionWeight P.toOperationParams X p * (S.spacing 0 ^ 2 *
                    hs (D1 ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG (ℓ.componentSupport X) W₀ U₀ (Kd.Cd * (2 * P.aStar)) Kd.B₆ (hX.boxFieldRows hL 𝔫 B')) p.2.1 p.2.2 p.1)) ^ 2| ≤
                wilsonTermsBound S.toCubeSystem (P.withThreshold n _ hd) n C₀ c (S.coupling n) (5 * S.ε n) := by
  obtain ⟨cb, C₂₄, hcb, hC₂₄, Hbox⟩ := hS.exists_isBoxAt hL28 hK hMc hc hb
  obtain ⟨a₁, δ₁, C₀, c, _, ha₁, hδ₁, hC₀, hc₀, -, H⟩ := hS.exists_wilsonTerms hK hMc hc hb hQ hsum
  obtain ⟨a₂, δ₂, ha₂, hδ₂, H'⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  refine ⟨min a₁ a₂, C₀, c, lt_min ha₁ ha₂, hC₀, hc₀, fun aStar ha haa a M η hq₁ hη ↦ ?_⟩
  obtain ⟨c₁, cX₁, hc₁, -, hcX₁, H⟩ := H aStar ha (haa.trans (min_le_left _ _))
  obtain ⟨c₂, cX₂, hc₂, -, hcX₂, H'⟩ := H' aStar ha (haa.trans (min_le_right _ _))
  obtain ⟨cX, hcX⟩ : ∃ x, x = min cX₁ cX₂ := ⟨_, rfl⟩
  have hcX0 : 0 < cX := hcX ▸ lt_min hcX₁ hcX₂
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_isBoxSmall_and_mul_le L M (c := min cb (min c₁ c₂)) (lt_min hcb (lt_min hc₁ hc₂)) (5 * C₂₄ * (M : ℝ) ^ 7) hcb
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_labelDataSize_le (L := L) (by omega) M (lt_min hδ₁ hδ₂) (half_pos hcX0) aStar 5
  have hA0 : 0 ≤ 2 * a.A₀ := mul_nonneg zero_le_two a.A₀_pos.le
  obtain ⟨γ₃, hγ₃, G₃⟩ := a.exists_wilsonTermsBound_le_of_threshold (by omega : 1 < L) M hC₀ hc₀ (by norm_num : (0 : ℝ) ≤ 5) hη hA0 (le_refl (a.p₀ + 3 * a.r)) (by linarith only [a.two_le_r]) (by rw [AdmissibleConstants.depthExponent]; linarith only [a.two_le_r, hq₁]) aStar
  obtain ⟨γ₄, hγ₄, G₄⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_forall_log_ref (eventually_ge_atTop 1)).and (a.eventually_forall_ref ((tendsto_couplingThreshold (2 * a.A₀) (a.p₀ + 3 * a.r)).eventually (ge_mem_nhds (half_pos hcX0)))))).exists
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), ?_⟩
  rintro S ĝ hadm rfl hγ hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ rfl hN hδ' V F hbox hF
  obtain ⟨⟨hg₁, hg₂⟩, hg₃, hg₄⟩ := by simpa only [le_min_iff] using hγ
  have hSL := h𝔫.L_eq
  have hn := ℓ.ord_le
  have hεn := S.ε_pos n hn
  obtain ⟨hsm, hϑ⟩ := G₁ hadm hSL rfl hg₁ n hn
  obtain ⟨-, hsize⟩ := G₂ hadm hSL rfl hg₂ P rfl n hn hX.oldOrder_lt hN hδ'
  have hx1 := G₄.1 hadm hg₄ n hn
  have hdt := G₄.2 hadm hg₄ n hn
  -- the extension of the field from the outer bonds
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  have hden : ℓ.DenominatorHyp K hr hG eMc a (ĝ S.k) S ĝ 𝔫 P X V :=
    { hbox with
      isAdmissible := hadm
      ref_le := le_rfl
      κs_le := hκ
      minimiserSetting := h𝔫
      κs_eq := hnum.κs_eq
      g_eq := hnum.g_eq n le_rfl
      ε_eq := hnum.ε_eq n le_rfl
      isSmallOld := hX }
  obtain ⟨Ve, hVe, hz⟩ := Hbox hden hL ht.symm (hsm.mono (min_le_left _ _)) hϑ
  -- the threshold `2d`
  have hx0 : 0 < Real.log (ĝ n ^ (-2 : ℤ)) := one_pos.trans_le hx1
  have hd : 0 < 2 * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (3 * a.r) * S.ε n) := mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) hεn)
  have hd' : 2 * (Real.log (ĝ n ^ (-2 : ℤ)) ^ (3 * a.r) * S.ε n) = couplingThreshold (2 * a.A₀) (a.p₀ + 3 * a.r) (ĝ n) := by
    rw [hadm.ε_eq n hn, couplingThreshold, couplingThreshold, Real.rpow_add hx0]
    ring
  refine ⟨Ve, hVe, fun b hb ↦ (hz 1).outer_eq hb, hd, G₃ hadm hSL rfl hg₃ (P.withThreshold n _ hd) rfl n hn hX.oldOrder_lt hN ((P.withThreshold_δ' n _ hd).trans hd'), fun R B' hB' ↦ ?_⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂, P₂ = P.withThreshold n _ hd := ⟨_, rfl⟩
  have hsize₂ : ∀ δ, min δ₁ δ₂ ≤ δ → Label.labelDataSize S.toCubeSystem (P.withThreshold n _ hd) n δ (5 * S.ε n) ≤ cX := fun δ hδ ↦ by
    have h1 := (Label.labelDataSize_withThreshold_le S.toCubeSystem P n hd δ (5 * S.ε n))
    have h2 := (Label.labelDataSize_antitone (C := S.toCubeSystem) (P := P) (n := n) (ε := 5 * S.ε n) hδ).trans hsize
    rw [← hd'] at hdt
    linarith only [h1, h2, hdt]
  have hX₂ : ℓ.IsSmallOld (P.withThreshold n _ hd).toOperationParams X := hX
  have hreal : hX₂.IsRealFields hL 𝔫 (5 * S.ε n) Ve F B' (fun _ _ ↦ 0) :=
    { plaqSmallOn := hVe
      box := fun i hi b hb ↦ (hB' i hi b hb).imp_right fun h ↦ (h.trans (by linarith only [hd])).trans_eq (P.withThreshold_δ' n _ hd).symm
      norm_coord_le := (hX₂.isRealFields_one_of_isRegularData hL 𝔫 le_rfl hF).norm_coord_le
      isRegularData := hF }
  have h16 : (S.M : ℝ) ^ 16 * (5 * S.ε n) ≤ 5 * min c₁ c₂ := by linarith only [(hsm.mono (min_le_right _ _)).pow_sixteen_mul_ε_le]
  have h5 : (S.M : ℝ) ^ 5 * S.R n * (5 * S.ε n) ≤ 5 * min c₁ c₂ := by linarith only [(hsm.mono (min_le_right _ _)).pow_five_mul_R_mul_ε_le]
  have m₁ : 5 * min c₁ c₂ ≤ 5 * c₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have m₂ : 5 * min c₁ c₂ ≤ 5 * c₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  obtain ⟨W, W₀, hW, hW₀, H⟩ := H S.toCubeSystem hL 𝔫 h𝔫 h𝔱 n ℓ (P.withThreshold n _ hd) X hX₂ rfl (5 * S.ε n) (by positivity) (h16.trans m₁) (h5.trans m₁) ((hsize₂ _ (min_le_left _ _)).trans (hcX.trans_le (min_le_left _ _))) R Ve F B' _ hreal
  obtain ⟨W', hW', H'⟩ := H' S.toCubeSystem hL 𝔫 h𝔫 h𝔱 n ℓ (P.withThreshold n _ hd) X hX₂ rfl (5 * S.ε n) (by positivity) (h16.trans m₂) (h5.trans m₂) ((hsize₂ _ (min_le_right _ _)).trans (hcX.trans_le (min_le_right _ _))) R Ve F B' _ hreal
  obtain rfl : W' = W := Data.toComplex_injective (hW'.trans hW.symm)
  refine ⟨W', W₀, hW, hW₀, ?_, fun U₀ hU₀ ↦ ?_⟩
  · have h1 := H' P.depth (Nat.sub_add_cancel hX.isActive.depth_lt.le).le
    rwa [hX₂.realLabelData_of_not_lt hL 𝔫 (Nat.sub_add_cancel hX.isActive.depth_lt.le).not_lt] at h1
  · obtain ⟨h1, -, h2⟩ := H U₀ (hU₀.trans (hX.realLabelConfig_depth hL 𝔫 W₀ _).symm)
    rw [hX₂.realLabelConfig_depth hL 𝔫, hnum.g_eq n le_rfl] at h2
    exact ⟨h1, h2⟩

end CoreLean.WilsonLoop

end
