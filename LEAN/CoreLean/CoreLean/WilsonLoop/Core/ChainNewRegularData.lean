module

public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ChainOuterBase
public import CoreLean.WilsonLoop.Core.DomainPlaquettes

/-!
# The data `𝖵^n` and `𝖵^Λ_𝒴` of the chain are regular

The hypothesis (H1) of the chain (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, before
`prop:chain-identities`) asks that four sets of data be regular.  Two of them are treated in
`Core/ChainCutRegularData.lean` (`𝖵^c`) and `Core/ChainBoxRegularData.lean` (`𝖵^Λ`).  This file
treats the others, after the paragraphs "The four sets of data" and "The averages of `U_{n,Λ}`" of
the proof of `prop:chain-regular`.

* The data `𝖵^n` are `𝖵^Λ` with the field `V_n` after the operation in place of the background
  `V^r_Λ` of the boxes, and `V_n` is near `V^r_Λ` on the bonds with an end in a box.
* The data `𝖵^Λ_𝒴` are the averages of the minimal configuration `U_{n,Λ}`, whose plaquettes are
  small in the units of the new sequence, and the domains of the outer part of the cut sequence lie
  in those of the new sequence.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.newData_eq_chainBoxData`: `𝖵^n` is `𝖵^Λ` at the field `V_n`.
* `CoreLean.WilsonLoop.Label.RChoice.isRegularData_newData`: `𝖵^n` is regular.
* `CoreLean.WilsonLoop.Label.AreSmallOld.isRegularData_averages_chainBoxField`: `𝖵^Λ_𝒴` is regular
  on `𝒴 ∩ W⁺`.

## References

* Core, `prop:chain-regular` and its proof, `def:chain-members`, `eq:chain-box-field`,
  `lem:two-minimisers`(i), `thm:minimiser`(i), `lem:chain-sequences`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {V : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)}

/-! ### The data `𝖵^n` -/

/-- **The data `𝖵^n` are the data `𝖵^Λ` with `V_n` in the boxes** (Core, `def:chain-members`(iii)),
for a field `V_n` which equals `V''` off the boxes in `𝒵`: `𝖵^n` is `V_n` on the bonds of `T^{(n)}`
with an end in `𝒵`, and only those with an end in `Λ_𝒳` carry another value than `V''`. -/
theorem RChoice.newData_eq_chainBoxData {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P)
    (hVn : ℓ.EqOffTreatedBoxes P ρ.treated V Vn) :
    ρ.newData V Vn = ℓ.chainBoxData P ρ.treated V Vn := by
  funext j
  by_cases hj : j = n
  · subst hj
    funext μ y
    by_cases hb : (μ, y) ∈ C.bondsMeeting j ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated)
    · exact (RChoice.newData_self_of_mem
        (Scales.bondsMeeting_mono hρ.treatedBoxRegion_subset_treatedRegion hb)).trans
          (chainBoxData_self_of_mem hb).symm
    · exact newData_self_eq_chainBoxData_self rfl hVn hb
  · rw [RChoice.newData_of_ne hj, chainBoxData_of_ne hj]

variable [CompactSpace G.carrier] [NeZero N]

omit [CompactSpace G.carrier] in
/-- **The plaquettes of `V_n = e^{iB_Λ} V^r_Λ`** (Core, the proof of `prop:chain-regular`, "The four
sets of data"): if `V_n` is within `t` of `V^r_Λ` on the bonds with an end in a box, the plaquettes
in `X` of the field which is `V_n` there, and `V''` on the other bonds, exceed those with `V^r_Λ` by
at most `4t`. -/
theorem plaqSmallOn_chainBoxData_of_bondDeviation_le {X : Finset (C.pi n ℓ.ord_le).Idx} {η t : ℝ}
    (ht : 0 ≤ t)
    (hΛ : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η (ℓ.chainBoxData P 𝒳 V VΛ n))
    (hVn : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳),
      bondDeviation Vn VΛ b ≤ ENNReal.ofReal t) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (η + 4 * t)
      (ℓ.chainBoxData P 𝒳 V Vn n) := fun p hp ↦ by
  refine (GField.plaqDev_le_add_of_bondDeviation_le ht fun b _ ↦ ?_).trans
    (add_le_add_left (hΛ p hp) _)
  by_cases hb : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳)
  · rw [bondDeviation_congr (chainBoxData_self_of_mem hb) (chainBoxData_self_of_mem hb)]
    exact hVn b hb
  · rw [bondDeviation_congr (chainBoxData_of_notMem ℓ.ord_le hb)
      (chainBoxData_of_notMem ℓ.ord_le hb), bondDeviation_self]
    exact zero_le

/-- **The data `𝖵^n` are regular on `W⁺ ∪ 𝒵` for the new sequence** (Core, the proof of
`prop:chain-regular`, "The four sets of data"), with `max a (η + 4t)`: here `V''` is regular with
`a` for the old sequence (`lem:term-data`), the plaquettes of `𝖵^Λ` in the components are at most
`η` (`prop:box-background`(i)), and `V_n` is within `t` of `V^r_Λ` on the bonds with an end in a
box.  In the Core `a = 2a_⋆`, `η = 5B₈M⁶ε_n`, and `t = (1 + κ_s)M₀ε_n`, the bound of `B_Λ`, as
`|V_n(V^r_Λ)⁻¹ - 1| ≤ |B_Λ|`. -/
theorem RChoice.isRegularData_newData {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P) (hL : 28 ≤ C.L)
    {r : ℝ} {hr : G.IsLogRadius r} {a η t : ℝ} (ht : 0 ≤ t)
    (hV : IsRegularData hr (hρ.chainOldSeq hL) ℓ.supportPlus V a)
    (hΛ : ∀ X ∈ ρ.treated, C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η
      (ℓ.chainBoxData P ρ.treated V VΛ n))
    (hVn : ℓ.EqOffTreatedBoxes P ρ.treated V Vn)
    (hdev : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated),
      bondDeviation Vn VΛ b ≤ ENNReal.ofReal t) :
    IsRegularData hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) (ρ.newData V Vn)
      (max a (η + 4 * t)) :=
  RChoice.newData_eq_chainBoxData hρ hVn ▸ hρ.isRegularData_chainBoxData hL hV fun X hX ↦
    plaqSmallOn_chainBoxData_of_bondDeviation_le ht (hΛ X hX) hdev

/-! ### The averages of `U_{n,Λ}` -/

/-- **The averages `𝖵^Λ_𝒴` of `U_{n,Λ}` are regular on `𝒴 ∩ W⁺` for the outer part of the cut
sequence** (Core, the proof of `prop:chain-regular`, "The averages of `U_{n,Λ}`"): if the data `𝖵^Λ`
are regular with `0 ≤ a ≤ a^v_1` for the new sequence, `U_{n,Λ}` lies in `𝔘(B₃a)`
(`thm:minimiser`(i)); the domains of the outer part lie in those of the new sequence
(`lem:chain-sequences`(i)); so with `L²B₃a ≤ c₂` its averages are regular with `2L²B₃a`
(`lem:two-minimisers`(i)).  In the Core `a = 2a_⋆`. -/
theorem AreSmallOld.isRegularData_averages_chainBoxField (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {K : MinimiserConstants G 𝔟.r C.L}
    (h𝔟 : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) {a : ℝ} (ha : 0 ≤ a)
    (ha₁ : a ≤ K.a₁v) (hc : (C.L : ℝ) ^ 2 * (K.B₃ * a) ≤ regAvgSmallConst G 𝔟.r C.L)
    (hV : IsRegularData 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ)
      a) :
    IsRegularData 𝔟.hr outerSeq[h𝒳, hL, 𝔟] (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)
      (Data.averages 𝔟.hr (h𝒳.chainBoxField 𝔟 hL V VΛ)) (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a))) := by
  have HU := (h𝔟.minimiserHyp_chainNewSeq hK h𝒳 hL).toMinimiserUniquenessHyp
  have hU := (HU.axialMinimiser_mem_constraintSet 𝔟.𝔱 ha (h𝔟.a₁v_eq ▸ ha₁) hV).1
  rw [← HU.measurableAxialMinimiser_eq, ← AreSmallOld.chainBoxMember] at hU
  have hα := mul_nonneg K.B₃_nonneg ha
  exact (DomainSeq.HasSmallPlaquettesOn.of_mem_regularFields hα hU _).isRegularData_averages
    𝔟.hr (K.two_mul_L_le_of_mul_le h𝔟.R₂_mul_M₁_le)
    (h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le)
    (inter_subset_right.trans subset_union_left) (h𝒳.hasCollar_chainOuterInterPlus 𝔟 hL h𝔟) hα hc

end CoreLean.WilsonLoop.Label
