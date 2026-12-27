module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.BoxAverages
public import CoreLean.WilsonLoop.Core.BoxGeneralLandau
public import CoreLean.WilsonLoop.Core.ChainBoxFields
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ChainNewBase
public import CoreLean.WilsonLoop.Core.ChainRegularGauge

/-!
# The bound of the field `B_1` of the chain

The hypothesis (H2) of the chain (`Continuum Limit Drafts/BALABAN_CORE.tex`, before
`prop:chain-identities`) asks that `B_1 = (1/i) log(𝖵^c (𝖵^Λ_𝒴)⁻¹)` be at most `C_d ε₁` on the bonds
of the layers of the outer part of the cut sequence, where `𝖵^Λ_𝒴` are the averages of the member
`U_{n,Λ}`.  This file proves it, after the paragraph "The fields" of the proof of
`prop:chain-regular`, from the regularity of the data `𝖵^Λ` and the bounds of the fields of the
boxes (`Label.IsNearBoxFields`).

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq`: the bonds
  on which `B_1` may differ from `0` are bonds of `T^{(n)}`, or have both ends in a box and
  `𝖵^c = 1`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_bondDeviation_averages_chainBoxField_one_le`: in the
  boxes the averages of `U_{n,Λ}` are near `1`, by `cor:axial-straight`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_norm_bondLog_chainCutData_averages_le`:
  `‖B_1‖ ≤ 5C_s B₃a` if `𝖵^Λ` is regular with the constant `2a`.
* `CoreLean.WilsonLoop.Label.RChoice.exists_outerField_bounds`: the two fields of
  `RChoice.ChainInvariantHyp` on `B_1`.

## Implementation notes

The numbers `C_s` and `c_s` depend on `G` and `r_G` only and are given before the numbers of
`thm:minimiser`, the lattice and the fields, as in the Core.  The bonds are those with both ends in
`𝒴 ∩ W⁺`, on which `RChoice.ChainInvariantHyp` asks for the bound.  That `𝖵^Λ` is regular with
`2a_⋆` is the part "The four sets of data" of the same proof, and a hypothesis here.

## References

* Core, `prop:chain-regular` (its proof, "The fields"), `eq:chain-constants`, `hyp:chain-fields`,
  `cor:axial-straight`, `lem:logarithm`(iii), `def:chain-members`, `def:chain-sequences`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The logarithm at a bond of deviation at most `s < 1`** has the norm at most `s/(1 - s)` (Core,
`lem:logarithm`(i), (iii)). -/
theorem norm_bondLog_le_div_of_bondDeviation_le [CompactSpace G.carrier] {m : ℕ} {V W : GField G m}
    {b : Fin 4 × Site m} {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1)
    (h : bondDeviation V W b ≤ ENNReal.ofReal s) : ‖bondLog V W b‖ ≤ s / (1 - s) := by
  rw [bondDeviation_le_ofReal_iff hs₀] at h
  rw [norm_bondLog_eq_norm_logM]
  refine (norm_logM_le_div (h.trans_lt hs₁)).trans ?_
  gcongr

namespace Label

namespace AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **A bond of `T^{(i)}`, `i ≤ n`, with an end in `𝒵''` has both ends in one box `Λ_X`**, hence in
`Λ_𝒳` (Core, the proof of `prop:chain-regular`, "The fields"): `Z''_n` is at the distance `M a_n`
from the complement of `Λ_X` (`Label.IsSmallOld.distGE_reducedRegion_self`). -/
theorem bondsMeeting_chainReducedRegion_subset_bondsWithin (h𝒳 : ℓ.AreSmallOld P 𝒳) {i : ℕ}
    (hi : i ≤ C.k) (hin : i ≤ n) :
    C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳) ⊆
      C.bondsWithin i hi (ℓ.treatedBoxRegion P 𝒳) := by
  intro b hb
  rw [chainReducedRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb
  obtain ⟨X, hX, hbX⟩ := hb
  have h := Scales.mem_bondsWithin.1 (Scales.bondsMeeting_subset_bondsWithin hi
    (h𝒳 X hX).reducedRegion_self_subset_treatedBox (h𝒳 X hX).distGE_reducedRegion_self
    ((Nat.pow_le_pow_right C.L_pos hin).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))) hbX)
  exact Scales.mem_bondsWithin.2
    ⟨mem_treatedBoxRegion.2 ⟨X, hX, h.1⟩, mem_treatedBoxRegion.2 ⟨X, hX, h.2⟩⟩

/-- **The bonds on which `B_1` may differ from `0`** (Core, the proof of `prop:chain-regular`, "The
fields"): a bond of a layer `j` of the outer part with both ends in `𝒴` and an end in `Λ_𝒳` is a
bond of `T^{(n)}`, or `j < n`, the datum `𝖵^c` is trivial there and both ends lie in `Λ_𝒳`. -/
theorem eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq [CompactSpace G.carrier]
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds j hj)
    (hY : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳))
    (hΛ : b ∈ C.bondsMeeting j hj (ℓ.treatedBoxRegion P 𝒳)) :
    j = n ∨ j < n ∧ b ∈ ℓ.chainCutTrivialBonds P 𝒳 j hj ∧
      b ∈ C.bondsWithin j hj (ℓ.treatedBoxRegion P 𝒳) := by
  by_cases h₁ : b ∈ ℓ.chainBoxBonds P 𝒳 j hj
  · exact Or.inl (mem_chainBoxBonds.1 h₁).1
  by_cases h₂ : b ∈ ℓ.chainCutTrivialBonds P 𝒳 j hj
  · obtain ⟨hjn, hZ, -⟩ := mem_chainCutTrivialBonds.1 h₂
    exact Or.inr ⟨hjn, h₂, h𝒳.bondsMeeting_chainReducedRegion_subset_bondsWithin hj hjn.le hZ⟩
  · exact absurd hΛ (h𝒳.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq 𝔟.M₁_le
      𝔟.eMc_add_two_le hb hY h₁ h₂)

end AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {V W₀ : Data G C.toScales}
  {VΛ : GField G (C.cellNum n)} [CompactSpace G.carrier]

/-- **At the bonds of the layers the averages of `U_{n,Λ}` are its datum `𝖵^Λ`** (Core,
`def:chain-members`(ii)), for the member continued off its support, if it has the data `𝖵^Λ`. -/
theorem AreSmallOld.averages_chainBoxField_of_mem_fieldsWithData (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
    (hU : h𝒳.chainBoxMember 𝔟 hL V VΛ ∈
      fieldsWithData 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ))
    {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainNewSeq hL).layerBonds j hj)
    (hW : b ∈ C.bondsWithin j hj (ℓ.chainNewSupport 𝒳)) :
    Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ) j b.1 b.2 =
      ℓ.chainBoxData P 𝒳 V VΛ j b.1 b.2 := by
  rw [Data.averages_apply_of_le _ _ hj]
  exact hU j hj b hb (Scales.mem_bondsWithin.1 hW).1 (Scales.mem_bondsWithin.1 hW).2

/-- `Λ_𝒳` is a union of cells of `T^{(n)}`. -/
theorem AreSmallOld.isUnion_treatedBoxRegion (h𝒳 : ℓ.AreSmallOld P 𝒳) :
    (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBoxRegion P 𝒳) :=
  CubeGrid.IsUnion.biUnion fun X hX ↦
    (h𝒳 X hX).isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)

/-- `Λ_𝒳` lies in the last domain of the new sequence. -/
theorem AreSmallOld.treatedBoxRegion_subset_chainNewSeq_Ω (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hL : 28 ≤ C.L) : ℓ.treatedBoxRegion P 𝒳 ⊆ (h𝒳.chainNewSeq hL).Ω n := by
  rw [chainNewSeq_Ω, chainNewΩ, ite_eq_left le_rfl]
  exact h𝒳.treatedBoxRegion_subset_treatedRegion.trans subset_union_right

variable [NeZero N]

/-- **The averages of `U_{n,Λ}` in the boxes are near `1`** (Core, the proof of
`prop:chain-regular`, "The fields", the case `i < n`; by `cor:axial-straight`): there are numbers
`C_s ≥ 1` and `c_s > 0`, depending on `G` and `r_G` only, with the following property.  Let
`U_{n,Λ} ∈ 𝔘(α) ∩ 𝔙(𝖵^Λ)`, `0 ≤ α ≤ c_s`, be in the axial gauge, for the transports `ax` or `m`, and
let `V^r_Λ` be within `δ` of `1` on the bonds of `T^{(n)}` in `Λ_𝒳`.  Then for `j ≤ n` the average
`M^j(U_{n,Λ})` is within `C_s α + δ` of `1` on the bonds of `T^{(j)}` with both ends in `Λ_𝒳`. -/
theorem AreSmallOld.exists_bondDeviation_averages_chainBoxField_one_le {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ (hL : 28 ≤ C.L) {t : RetainedGauge.TransportRule}
      {V : Data G C.toScales} {VΛ : GField G (C.cellNum n)} {α δ : ℝ}, 0 ≤ α → α ≤ cs → 0 ≤ δ →
      h𝒳.chainBoxMember 𝔟 hL V VΛ ∈ constraintSet 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳)
        𝔟.hG α (ℓ.chainBoxData P 𝒳 V VΛ) →
      (h𝒳.chainNewSeq hL).IsAxialGaugeOn (ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG t) 𝔟.hr (ℓ.chainBoxData P 𝒳 V VΛ)
        (h𝒳.chainBoxMember 𝔟 hL V VΛ) →
      (∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳),
        ‖((VΛ b.1 b.2 : GLN) : Mat) - 1‖ ≤ δ) →
      ∀ {j : ℕ} (hj : j ≤ C.k), j ≤ n → ∀ b ∈ C.bondsWithin j hj (ℓ.treatedBoxRegion P 𝒳),
        bondDeviation (Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ) j) 1 b ≤
          ENNReal.ofReal (Cs * α + δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C n ℓ P 𝒳 h𝒳 𝔟 hbr hL t V VΛ α δ hα hαc hδ hU hax hVΛ j hj hjn b hb
  subst hbr
  have hΛW : ℓ.treatedBoxRegion P 𝒳 ⊆ ℓ.chainNewSupport 𝒳 ∩
      ((h𝒳.chainNewSeq hL).Ω n \ (h𝒳.chainNewSeq hL).Ω (n + 1)) := fun x hx ↦
    mem_inter.2 ⟨mem_union_right _ (h𝒳.treatedBoxRegion_subset_treatedRegion hx),
      mem_sdiff.2 ⟨h𝒳.treatedBoxRegion_subset_chainNewSeq_Ω hL hx, by simp [chainNewSeq_Ω_succ]⟩⟩
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have key := H t (h𝒳.chainNewSeq hL)
    (h𝒳.hasCollar_chainNewSupport hL).containsΩOneBonds.Ω_one_subset hα hαc _ hU hax ℓ.ord_le
    (A := ℓ.chainBoxData P 𝒳 V VΛ n) (fun _ _ _ _ ↦ rfl) hjn b (hΛW h₁) (hΛW h₂)
  have hs := norm_fieldAverage_straightExt_sub_one_le hr ℓ.ord_le h𝒳.isUnion_treatedBoxRegion
    (A := ℓ.chainBoxData P 𝒳 V VΛ n) hδ (fun c hc ↦ by
      rw [chainBoxData_self_of_mem (Scales.bondsWithin_subset_bondsMeeting _ hc)]
      exact hVΛ c hc) hjn hb
  rw [ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans hCs) hα) hδ,
    Data.averages_apply_of_le _ _ hj]
  exact (bondDeviation_le_add _ _ _ _).trans
    (add_le_add key ((bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) hδ).2 hs))

/-- **The data `𝖵^c` are near the averages of `U_{n,Λ}` in `𝒴`** (Core, the proof of
`prop:chain-regular`, "The fields"): there are numbers `C_s ≥ 1` and `c_s > 0`, depending on `G` and
`r_G` only, with the following property.  Let the data `𝖵^Λ` be regular with a constant
`0 ≤ a ≤ a^v_1` for the new sequence on `W⁺ ∪ 𝒵`, `B₃a ≤ c_s`, and let the fields of the boxes be
near each other with the number `δ` (`Label.IsNearBoxFields`).  Then the deviation of `𝖵^c` from the
averages of `U_{n,Λ}` is at most `C_s B₃a + δ` on every bond of the layers of the outer part of the
cut sequence with both ends in `𝒴 ∩ W⁺`.

On a bond with no end in `Λ_𝒳` both are the data of the term.  On the other bonds of `T^{(n)}` they
are `V₀` and `V^r_Λ`.  On the remaining bonds `𝖵^c = 1`, both ends lie in `Λ_𝒳`, and
`exists_bondDeviation_averages_chainBoxField_one_le` applies. -/
theorem AreSmallOld.exists_bondDeviation_chainCutData_averages_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ (hL : 28 ≤ C.L) {K : MinimiserConstants G 𝔟.r C.L},
      𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG → ∀ {t : RetainedGauge.TransportRule},
      𝔟.𝔱 = TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG t →
      ∀ {V W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)} {a δ : ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      IsRegularData 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ) a →
      ℓ.IsNearBoxFields P 𝒳 W₀ VΛ δ →
      ∀ {j : ℕ} {hj : j ≤ C.k}, ∀ b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds j hj,
      b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) →
        bondDeviation (ℓ.chainCutData P 𝒳 V W₀ j)
          (Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ) j) b ≤
            ENNReal.ofReal (Cs * (K.B₃ * a) + δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_averages_chainBoxField_one_le hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C n ℓ P 𝒳 h𝒳 𝔟 hbr hL K hb hK t ht V W₀ VΛ a δ ha ha₁ hacs hδ hV hN j hj b hbl hbY
  have HU := (hb.minimiserHyp_chainNewSeq hK h𝒳 hL).toMinimiserUniquenessHyp
  rw [← hb.a₁v_eq] at ha₁
  have hU := HU.axialMinimiser_mem_constraintSet 𝔟.𝔱 ha ha₁ hV
  have hax := HU.isAxialGaugeOn_axialMinimiser 𝔟.𝔱 (hV.mono ha₁)
  rw [← HU.measurableAxialMinimiser_eq, ← AreSmallOld.chainBoxMember] at hU hax
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hαs : 0 ≤ Cs * (K.B₃ * a) := mul_nonneg (zero_le_one.trans hCs) hα
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbY
  have hY : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳) :=
    Scales.bondsWithin_mono inter_subset_left hbY
  have hW : b ∈ C.bondsWithin j hj (ℓ.chainNewSupport 𝒳) :=
    Scales.bondsWithin_mono (inter_subset_right.trans subset_union_left) hbY
  by_cases hΛ : b ∈ C.bondsMeeting j hj (ℓ.treatedBoxRegion P 𝒳)
  · rcases h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔟 hL hbl hY hΛ with
      rfl | ⟨hjn, htriv, hin⟩
    · have hsub := h𝒳.treatedBoxRegion_subset_chainNewSeq_Ω hL
      have hnew : b ∈ (h𝒳.chainNewSeq hL).layerBonds j hj := by
        rw [DomainSeq.mem_layerBonds, chainNewSeq_Ω_succ]
        exact ⟨(Scales.mem_bondsMeeting.1 hΛ).imp (hsub ·) (hsub ·), by simp, by simp⟩
      have havg := (h𝒳.averages_chainBoxField_of_mem_fieldsWithData hU.2 hnew hW).trans
        (chainBoxData_self_of_mem hΛ)
      rw [bondDeviation_congr (chainCutData_self_of_mem hΛ) havg]
      exact (hN.bondDeviation_reference_le b hΛ).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · rw [bondDeviation_congr (V' := 1) (chainCutData_of_mem_chainCutTrivialBonds hj htriv) rfl,
        bondDeviation_comm]
      exact H h𝒳 hbr hL hα hacs hδ hU (ht ▸ hax) hN.norm_background_sub_one_le hj hjn.le b hin
  · have hnew := h𝒳.mem_layerBonds_chainNewSeq_of_chainOuterSeq hL 𝔟.M₁_le 𝔟.eMc_add_two_le hbl hΛ
    have havg := (h𝒳.averages_chainBoxField_of_mem_fieldsWithData hU.2 hnew hW).trans
      (chainBoxData_of_notMem hj hΛ)
    rw [bondDeviation_congr (h𝒳.chainCutData_of_notMem hj hΛ) havg, bondDeviation_self]
    exact zero_le

/-- **The field `B_1` is small** (Core, `prop:chain-regular`, the bound of `B_1` in (H2)): there are
numbers `C_s ≥ 1` and `c_s > 0`, depending on `G` and `r_G` only, with the following property.  Let
`a ≥ 0` with `2a ≤ a^v_1` and `B₃a ≤ c_s`, let the data `𝖵^Λ` be regular with the constant `2a`, and
let the fields of the boxes be near each other with the number `δ = a`.  Then `B_1` is defined, and
`‖B_1(b)‖ ≤ 5C_s B₃a`, on every bond of the layers of the outer part of the cut sequence with both
ends in `𝒴 ∩ W⁺`.

In the Core `a = a_⋆`.  The deviation is at most `s = 2C_s B₃a + a ≤ 3C_s B₃a ≤ 2/5`, and
`s/(1 - s) ≤ 5s/3 ≤ 5C_s B₃a`: here `C_s, B₃ ≥ 1` absorb the term `δ = a` of the box fields. -/
theorem AreSmallOld.exists_norm_bondLog_chainCutData_averages_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ (hL : 28 ≤ C.L) {K : MinimiserConstants G 𝔟.r C.L},
      𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG → ∀ {t : RetainedGauge.TransportRule},
      𝔟.𝔱 = TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG t →
      ∀ {V W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)} {a : ℝ},
      0 ≤ a → 2 * a ≤ K.a₁v → K.B₃ * a ≤ cs →
      IsRegularData 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ)
        (2 * a) →
      ℓ.IsNearBoxFields P 𝒳 W₀ VΛ a →
      ∀ j (hj : j ≤ C.k), ∀ b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds j hj,
      b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) →
        bondDeviation (ℓ.chainCutData P 𝒳 V W₀ j)
          (Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ) j) b < 1 ∧
        ‖bondLog (ℓ.chainCutData P 𝒳 V W₀ j)
          (Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ) j) b‖ ≤ 5 * Cs * (K.B₃ * a) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_chainCutData_averages_le hr hG
  have hCs₀ : 0 < Cs := zero_lt_one.trans_le hCs
  refine ⟨Cs, hCs, min (cs / 2) (2 / (15 * Cs)), by positivity, ?_⟩
  intro C n ℓ P 𝒳 h𝒳 𝔟 hbr hL K hb hK t ht V W₀ VΛ a ha ha₁ hacs hV hN j hj b hbl hbY
  obtain ⟨hac₁, hac₂⟩ := le_min_iff.1 hacs
  rw [le_div_iff₀ (by positivity)] at hac₂
  have hdev := H h𝒳 hbr hL hb hK ht (by linarith) ha₁ (by linarith) ha hV hN b hbl hbY
  have haB : a ≤ K.B₃ * a := le_mul_of_one_le_left ha K.one_le_B₃
  have haC : K.B₃ * a ≤ Cs * (K.B₃ * a) := le_mul_of_one_le_left (ha.trans haB) hCs
  have hs : Cs * (K.B₃ * (2 * a)) + a ≤ 3 * (Cs * (K.B₃ * a)) := by linarith
  have hs' : 3 * (Cs * (K.B₃ * a)) ≤ 2 / 5 := by linarith
  have hdev' := hdev.trans (ENNReal.ofReal_le_ofReal hs)
  have hs₀ : 0 ≤ 3 * (Cs * (K.B₃ * a)) := by linarith
  refine ⟨hdev'.trans_lt (ENNReal.ofReal_lt_one.2 (by linarith)),
    (norm_bondLog_le_div_of_bondDeviation_le hs₀ (by linarith) hdev').trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The two hypotheses of the chain on `B_1`** (Core, `prop:chain-regular`, (H2)): with the
numbers and hypotheses of `AreSmallOld.exists_norm_bondLog_chainCutData_averages_le`, for the
treated components of an operation, and with `5C_s B₃a ≤ C_d ε₁`.  They are the fields
`bondDeviation_outer_lt_one_of_mem_bondsWithin` and `norm_outerField_le_of_mem_bondsWithin` of
`RChoice.ChainInvariantHyp`.  The last condition holds for the number
`ε₁ = max{4L², 5C_s}B₃a_⋆` of `eq:chain-constants`, as `C_d ≥ 1`. -/
theorem RChoice.exists_outerField_bounds {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P)
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ (hL : 28 ≤ C.L) {K : MinimiserConstants G 𝔟.r C.L},
      𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG → ∀ {t : RetainedGauge.TransportRule},
      𝔟.𝔱 = TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG t →
      ∀ {Kd : BackgroundFieldNumbers} {V W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)}
        {a ε₁ : ℝ}, 0 ≤ a → 2 * a ≤ K.a₁v → K.B₃ * a ≤ cs → 5 * Cs * (K.B₃ * a) ≤ Kd.Cd * ε₁ →
      IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
        (ℓ.chainBoxData P ρ.treated V VΛ) (2 * a) →
      ℓ.IsNearBoxFields P ρ.treated W₀ VΛ a →
      (∀ j (hj : j ≤ C.k), ∀ b ∈ outerSeq[hρ, hL, 𝔟].layerBonds j hj,
        b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) →
          bondDeviation (ℓ.chainCutData P ρ.treated V W₀ j)
            (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j) b < 1) ∧
      ∀ j (hj : j ≤ C.k), ∀ b ∈ outerSeq[hρ, hL, 𝔟].layerBonds j hj,
        b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) →
          ‖bondLog (ℓ.chainCutData P ρ.treated V W₀ j)
            (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j) b‖ ≤ Kd.Cd * ε₁ := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := AreSmallOld.exists_norm_bondLog_chainCutData_averages_le hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C n ℓ P ρ hρ 𝔟 hbr hL K hb hK t ht Kd V W₀ VΛ a ε₁ ha ha₁ hacs hε hV hN
  exact ⟨fun j hj b hbl hbY ↦ (H hρ hbr hL hb hK ht ha ha₁ hacs hV hN j hj b hbl hbY).1,
    fun j hj b hbl hbY ↦ (H hρ hbr hL hb hK ht ha ha₁ hacs hV hN j hj b hbl hbY).2.trans hε⟩

@[deprecated (since := "2026-12-26")]
alias RChoice.exists_chainRegular_outerField := RChoice.exists_outerField_bounds

end Label

end CoreLean.WilsonLoop
