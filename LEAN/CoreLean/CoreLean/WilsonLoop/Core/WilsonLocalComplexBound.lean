module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.WilsonComplexFarRegion
public import CoreLean.WilsonLoop.Core.WilsonComplexOldRegion

/-!
# The local Wilson part at a complex pair, the estimate — `prop:wilson-local-complex`

The proof of `prop:wilson-local-complex` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) from its
steps: the change of the local Wilson part of a treated component between the averages `V` and
`e^{i𝔠}V` is at most the number `η_c` (`wilsonComplexBound`), which is as in the Core.

## Main definitions

* `CoreLean.WilsonLoop.WilsonComplexPoint.ofAdmissible`: the data at a pair from the hypotheses of
  the proposition.

## Main statements

* `CoreLean.WilsonLoop.WilsonComplexPoint.isSmall_ofAdmissible`: the conditions "for `γ` small" at
  these data.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_localWilsonFamily_sub_le`: the
  proposition.

## Implementation notes

**Which term of the proof goes into which summand of `η_c`**, and the condition which it uses.
Here `T = LMR_{h+1}`, `e = g''(·)⁻² - g_n⁻²`, `b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄`, `ϑ_c = C₂₄M⁷ρ_c`, and
`χ_in` is the indicator of the inner plaquettes.  The summands are, in the order of the Core, that
of the plaquettes in `W_h^{∼3}`, that of the decrements, that of the second order, and `ω'`.  The
conditions are the fields of `IsWilsonComplexSmall`, and they hold for small `γ`
(`AdmissibleConstants.exists_isWilsonComplexSmall`).

| Term | Summand | Condition |
| --- | --- | --- |
| Step A, the label, constant weight `g_n⁻²` | first, last | `ω_⋄ρ_c ≤ ϑ_cL^{-N}` (`move_δ'_le`) |
| Step A, the label, `e` outside `W_h` | first | `(N + 1)β ≤ g_n⁻²ε_h` (`decrement_le`) |
| Step A, the label, `e` in the layers of `W_h` | last | `lem:treated-coupling`(ii) |
| Step A, the box | first | none |
| (B0) at vanishing fields | last | none |
| (B0), the change of `e` | second | `t_X ≤ 4b₀` (`size_le_mul`) |
| (B1)(i) | zero | stationarity (`HasSupportMovedMinimiser.exists_hasFDerivAt_lumpedAction_stage`) |
| (B1)(ii), (iii) | last | `δ'_n ≤ ½r_⋄` (`δ'_le_half`) |
| (B1)(iv) | first, last | `δ'_j ≤ δ'_n` (`δ'_le`) |
| (B1)(v) | second | `δ'_n ≤ ½r_⋄`, `t_X ≤ 4b₀` |
| (B2) | third | `δ'_j ≤ δ'_n ≤ ½r_⋄`, `t_X ≤ 4b₀` |
| the outer collar, weight `g_n⁻²(1 - χ_in)` | last | `R_{h+1} ≤ LR_n` (`R_le`), `b₀ ≤ 1` |

**The band next to `W_h^{∼1}`.**  The function `f_{h,1/2}` does not test the plaquettes with a
corner in `W_h^{∼1}`, so the first claim of the printed Step 0 is not available there
(MathePhysics/4D_Wilson_Loop_RG#67).  These plaquettes are in `W_h^{∼3}`, and they occur only in
Step A.  There they are treated by the stationarity of the real configuration, and not by the first
claim of Step 0: the first order of the action near `W_h^{∼1}` is minus that on the tested
plaquettes (`HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le`).

## References

* Core, `prop:wilson-local-complex`, `lem:label-data-real`, `lem:label-data-complex`,
  `cor:label-data-orders`, `lem:wilson-tail`, `lem:treated-coupling`, `def:admissible`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- The change of `W^loc_X` between the averages `V` and `e^{i𝔠}V` is a term with a bound of the
form of `η_c`: the sum of the Steps A and B (Core, `prop:wilson-local-complex`). -/
theorem HasSupportMovedMinimiser.isWilsonComplexTerm_localWilsonFamily [ConnectedSpace G.carrier]
    {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
    {Kd : BackgroundFieldNumbers} (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      IsWilsonComplexTerm C₂₄ fun p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ ↦
        ‖p.hX.localWilsonFamily p.hL p.𝔫 K Kd p.R c₉ B₈ p.rd p.φ p.Z p.V p.F (p.𝔠, p.x) -
          p.hX.localWilsonFamily p.hL p.𝔫 K Kd p.R c₉ B₈ p.rd p.φ p.Z p.V p.F (0, p.x)‖ := by
  obtain ⟨ϱ₁, h₁⟩ := hS.isWilsonComplexTerm_label hL28 hK
  obtain ⟨ϱ₂, h₂⟩ := hS.isWilsonComplexTerm_fderiv hL28 hK
  obtain ⟨ϱ₃, h₃⟩ := hS.isWilsonComplexTerm_far hL28 hK
  obtain ⟨ϱ₄, h₄⟩ := hS.isWilsonComplexTerm_collar hK (by omega)
  refine ⟨max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₄), ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hQ
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ₃, hϱ₄⟩ := hϱ
  -- Step A: the label and the box
  have hlabel := h₁ hMc hϱ₁ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  have hboxA := hS.isWilsonComplexTerm_box hL28 hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  -- Step B: the order at least two, the first order, the two parts at vanishing fields, the collar
  have hB2 := hS.isWilsonComplexTerm_quadraticTail hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  have hB1 := h₂ hMc hϱ₂ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  have hB0 := h₃ hMc hϱ₃ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  have hdecr := hS.isWilsonComplexTerm_decrement hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  have hcollar := h₄ hMc hϱ₄ hc₁₀' hc₁₄ hC₂₄ hbox
  exact (hlabel.add hboxA).add hB2 |>.add hB1 |>.add (hB0.add hdecr) |>.add hcollar |>.mono fun p ↦
    p.hX.norm_localWilsonPartInner_sub_le p.hL p.𝔫 p.Z p.V p.reference p.F.toComplex p.𝔫.g p.φ
      p.boxConfig p.𝔠 p.x

variable [ConnectedSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

section Point

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ}
  (hS : S.IsAdmissible a ĝ) (hL : 28 ≤ S.L) {𝔫 : StageNumbers S.toCubeSystem G} {eMc : ℕ}
  (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) {n : ℕ}
  {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hnum : 𝔫.HasSystemNumbers n) (hsep : ℓ.Separated)
  {φ : ℕ → Site S.size → ℝ} (hφ : ℓ.AreCutoffs φ) {β : ℝ}
  (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n →
    |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β)
  {ε : ℝ} (hε : 0 < ε) (hεrd : ε ≤ √(ĝ n)) {V : GField G (S.cellNum n)} {F : Data G S.toScales}
  {x : hX.OrderCoordinates hL hG} {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
  (hF : hX.IsRealFields hL 𝔫 ε V F x.1.toField B)
  (hχ : softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 F / 𝔫.ε (P.oldOrder n)) ≠ 0)
  {R : SignedPerm (Fin 4)} {c₉ B₈ : ℝ} {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : Data G S.toScales} (hpt : hX.IsRealPoint hL 𝔫 Kd (2 * P.aStar) V
    (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ √(ĝ n) V) F.toComplex Z x B W)
  {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {ρ : ℝ} (hρ : 0 < ρ) (hρrd : ρ ≤ √(ĝ n) / 4)
  (h𝔠 : ‖𝔠‖ ≤ ρ)

/-- **The data of `prop:wilson-local-complex` at one pair, from the hypotheses of the proposition**
(Core): the radius is `r_⋄ = ĝ_n^{1/2}`, the threshold that of the system at the old order, and `ε`
and `ρ` are the numbers of the proposition, the sizes of the pair.  So `WilsonComplexPoint` asks for
nothing that the proposition does not have.  The bound of the test of `F` is that of the support of
`χ_{h,1/2}`, and those of the coupling are `lem:treated-coupling`. -/
def WilsonComplexPoint.ofAdmissible : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ :=
  have hκ := hnum.κs_eq
  have hh : P.oldOrder n ≤ n := hX.oldOrder_lt.le
  have hβ' (i) (hi : P.oldOrder n ≤ i) (hin : i ≤ n) :
      |(𝔫.g (i - 1) ^ 2)⁻¹ - (𝔫.g i ^ 2)⁻¹| ≤ β := by
    rw [hnum.g_eq _ ((Nat.sub_le _ _).trans hin), hnum.g_eq _ hin]
    exact hβ i hi hin
  { hL, 𝔫, setting := h𝔫, usesMean := h𝔱, P, hX, R, V, F, Z, x, B, W, 𝔠, φ
    εh := S.ε (P.oldOrder n), β, ε, rd := √(ĝ n), ρ
    κs_nonneg := hκ ▸ S.κs_pos.le
    κs_le_one := hκ ▸ S.κs_le_one
    εh_nonneg := (S.ε_pos _ (hh.trans ℓ.ord_le)).le
    β_nonneg := (abs_nonneg _).trans (hβ n hh le_rfl)
    ε_pos := hε, ε_le := hεrd, ρ_pos := hρ, ρ_le := hρrd, norm_𝔠_le := h𝔠
    isRealFields := hF
    isRealPoint := hpt
    boxHalfTest_le := Label.boxHalfTest_le_half_of_softChi_ne_zero
      (hκ ▸ S.κs_pos) (S.ε_pos _ (hh.trans ℓ.ord_le)) (hnum.ε_eq _ hh) hχ
    invCouplingSq_nonneg := hsep.invCouplingSq_nonneg hφ _
    abs_invCouplingSq_sub_le := fun z hz hzW ↦ hX.abs_invCouplingSq_sub_le hsep hφ hβ' hz hzW
    invCouplingSq_le := fun j hj z hz ↦ by
      obtain ⟨-, hzj, hzj'⟩ := Label.mem_oldLayer.1 hz
      rw [funext fun x ↦ invCouplingSq_congr hnum.g_eq φ x, hnum.g_eq n le_rfl]
      exact Label.invCouplingSq_le_oldCouplingBound hsep hφ hS.stepNumbers P.one_le_depth
        hX.isActive.depth_lt.le hj hzj hzj' }

omit [ConnectedSpace G.carrier] in
/-- **The conditions "for `γ` small" at the data of the proposition** (Core,
`prop:wilson-local-complex`): they are `IsWilsonComplexSmall` for the numbers of the system, which
holds for small `γ` (`AdmissibleConstants.exists_isWilsonComplexSmall`). -/
theorem WilsonComplexPoint.isSmall_ofAdmissible {C₂₄ Kc δ c : ℝ}
    (h : IsWilsonComplexSmall S.toCubeSystem P n δ C₂₄ Kc c β (S.coupling n) (S.ε (P.oldOrder n))
      √(ĝ n)) :
    (ofAdmissible hS hL h𝔫 h𝔱 hX hnum hsep hφ hβ hε hεrd hF hχ hpt hρ hρrd h𝔠).IsSmall
      C₂₄ Kc δ P.aStar c :=
  ⟨rfl, hnum.g_eq n le_rfl ▸ h⟩

end Point

/-- **The local Wilson part at a complex pair** (Core, `prop:wilson-local-complex`):
`|W^loc_X(e^{i𝔠}V; f) - W^loc_X(V; f)| ≤ η_c` for `‖𝔠‖_∞ ≤ ρ_c ≤ ¼r_⋄`, `r_⋄ = ĝ_n^{1/2}`, with
`η_c` as `wilsonComplexBound`.

The order of the constants: the numbers `K`, `Kd` of `thm:minimiser` and
`lem:support-moved-minimiser`; a bound `ϱ` of the block size `M_c`; the numbers of `prop:free-data`,
`prop:box-general`, `prop:box-pair` and `lem:two-minimisers`(ii) at `M_c`; then `K_⋄`, `C` (`C₀`),
the rate `c` of `ω'` (`δ`) and the bound `a₀` of `a_⋆`, which therefore depend on `L` and `G` only;
then `a_⋆`, the constants `a` of `def:admissible`, `M` and the bound `b = b̄` of the decrements;
and last `γ₀`.  "For `γ` small" is `ĝ_k ≤ γ₀`.

**The limit of `η_c`.**  The inequality holds for all `0 < ε ≤ r_⋄` and `0 < ρ_c ≤ ¼r_⋄`, and the
`ε` and `ρ_c` in `η_c` are those of the statement.  That `η_c` tends to zero with `γ` is proved at
the sizes of the pairs only, `ε ≤ Aα_{0,n}` and `ρ_c ≤ Aα_{1,n}`
(`AdmissibleConstants.exists_wilsonComplexBound_le`).  It is not claimed at `ε = r_⋄`: there the
summand `g_n⁻²(LMR_{h+1})⁴δ'_nϑL^{-N}` is of the order `ĝ_n^{-1/2}`, up to powers of the logarithm
(MathePhysics/4D_Wilson_Loop_RG#67).  So a consumer which takes the limit has to put the sizes of
the pairs for `ε` and `ρ_c`.

The hypotheses are the setting of the Core: the system is admissible, the depth and the thresholds
`δ'_j` are those of `def:admissible`; `X` is small and old; the plaquettes of `V` in `X` are at most
`ε ≤ r_⋄`; the real fields have the bounds of `lem:label-data-real` (`IsRealFields`), and `F` lies
in the support of `χ_{h,1/2}`.  The smallness conditions of the Core on `ε`, `r_⋄` and `t_X` hold
for small `γ` and are not hypotheses.  The first conclusion is that the configurations at the real
point are defined.

* The bound `b` of the decrements is the number `b̄` of the Core, "`β_max ≤ B_β := b̄` for the
  densities of the construction" (`lem:treated-coupling`(iii)).  The bound itself needs it, and not
  only the limit: in Step A the change `e` of the coupling gives a term
  `(N + 1)β_max(LMR_{h+1})⁴b_+` of the first order in the bound `b_+ ≤ Cϑ_cL^{-N}` of the complex
  rows.  It is absorbed in the first term of `η_c` by `(N + 1)b ≤ g_n⁻²ε_h`, which holds for `γ`
  small after `b`.
* The local part is `Label.localWilsonPartInner`, with the change `e = g''(·)⁻² - g_n⁻²` of the
  coupling on the inner plaquettes only.  With `eχ_X` the second and the third term of `η_c` would
  need the number of the sites of `X` in the units of their layers to be at most `C(LMR_n)⁴N`, which
  is false next to the complement of `X`.
* **Step 0 and Step A follow another route than the Core.**  The first bound of the printed Step 0
  is not available for the plaquettes with a corner in `W_h^{∼1}`, where `f_{h,1/2}` does not test
  (MathePhysics/4D_Wilson_Loop_RG#67).  The proof uses that the real configuration is stationary:
  the first order of the action near `W_h^{∼1}` is minus that on the tested plaquettes
  (`HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le`). -/
theorem HasSupportMovedMinimiser.exists_norm_localWilsonFamily_sub_le
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc C₀ δ a₀ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < δ ∧ 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∀ (a : AdmissibleConstants) (M : ℕ) (b : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      ∀ (hL : 28 ≤ S.L) {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
        {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X),
      𝔫.HasSystemNumbers n → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j = a.opThreshold ĝ j) →
      ℓ.Separated → ∀ {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ →
      ∀ {β : ℝ}, β ≤ b → (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ √(ĝ n) →
      ∀ {V : GField G (S.cellNum n)} {F : Data G S.toScales} {x : hX.OrderCoordinates hL hG}
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRealFields hL 𝔫 ε V F x.1.toField B → x.2.toForms = B.toForms →
      softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 F / 𝔫.ε (P.oldOrder n)) ≠ 0 →
      ∀ R : SignedPerm (Fin 4),
      (∃ Z W, hX.IsRealPoint hL 𝔫 Kd (2 * aStar) V
        (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ √(ĝ n) V) F.toComplex Z x B W) ∧
      ∀ {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {W : Data G S.toScales},
      hX.IsRealPoint hL 𝔫 Kd (2 * aStar) V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ √(ĝ n) V)
        F.toComplex Z x B W →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {ρ : ℝ}, 0 < ρ → ρ ≤ √(ĝ n) / 4 →
      ‖𝔠‖ ≤ ρ →
      ‖hX.localWilsonFamily hL 𝔫 K Kd R c₉ B₈ √(ĝ n) φ Z V F (𝔠, x) -
          hX.localWilsonFamily hL 𝔫 K Kd R c₉ B₈ √(ĝ n) φ Z V F (0, x)‖ ≤
        wilsonComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc S.κs (S.coupling n) (S.ε (P.oldOrder n))
          β ε √(ĝ n) ρ := by
  obtain ⟨ϱ, hterm⟩ := hS.isWilsonComplexTerm_localWilsonFamily hL28 hK
  refine ⟨ϱ, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hQ
  obtain ⟨Kc, C₀, δ₁, a₁, hKc, hC₀, hδ₁, ha₁, H⟩ :=
    hterm hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨a₂, δ₂, ha₂, hδ₂, hreal⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  have hC₂₄₀ : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  refine ⟨Kc, max C₀ 1, min δ₁ δ₂, min a₁ a₂, hKc, hC₀.trans (le_max_left _ _), lt_min hδ₁ hδ₂,
    lt_min ha₁ ha₂, fun aStar haS haS₀ a M b ↦ ?_⟩
  obtain ⟨haS₁, haS₂⟩ := le_min_iff.1 haS₀
  obtain ⟨c₀, hc₀, H⟩ := H Kc le_rfl _ (lt_min hδ₁ hδ₂) (min_le_left δ₁ δ₂) aStar haS haS₁
  obtain ⟨c₁, cX, hc₁, -, hcX, hreal⟩ := hreal aStar haS haS₂
  obtain ⟨γ₀, hγ₀, hsmall⟩ := a.exists_isWilsonComplexSmall (L := L) (by omega) M
    (lt_min hδ₁ hδ₂) hC₂₄₀ hKc (lt_min hc₀ (lt_min hc₁ hcX)) aStar b
  refine ⟨γ₀, hγ₀, ?_⟩
  intro S ĝ hS' hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hPa hN hδ' hsep φ hφ β hβ hdec ε hε hεrd V F x B
    hF hxB hχ R
  have hsm := hsmall hS' h𝔫.L_eq hSM hg P hPa n ℓ.ord_le hX.oldOrder_lt hN hδ' β hβ
  have hrd : 0 < √(ĝ n) := hε.trans_le hεrd
  -- the data at the real point
  have hdata {ε' : ℝ} (hε' : ε' ≤ √(ĝ n))
      {B' : ∀ i, Fin 4 × Site (S.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
      {B₀ : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
      (hF' : hX.IsRealFields hL 𝔫 ε' V F B' B₀) :=
    hreal S.toCubeSystem hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa √(ĝ n) hrd
      (hsm.boxGeneral_fst.trans (by linarith [(min_le_right c₀ _).trans (min_le_left c₁ cX)]))
      (hsm.boxGeneral_snd.trans (by linarith [(min_le_right c₀ _).trans (min_le_left c₁ cX)]))
      ((Label.labelDataSize_antitone (min_le_right _ _)).trans
        (hsm.size_le.trans ((min_le_right _ _).trans (min_le_right _ _)))) R V F B' B₀
      { hF' with plaqSmallOn := hF'.plaqSmallOn.mono hε' }
  refine ⟨?_, ?_⟩
  · obtain ⟨W₀, hW₀, hreg₀⟩ := hdata hεrd hF.zero
    obtain ⟨W, hW, -⟩ := hdata hεrd hF
    obtain ⟨Z, rfl, hZc, hZ⟩ := hX.exists_isRegularCentre hL 𝔫 Kd hreg₀
    exact ⟨Z, W, hW₀, hZc, hPa ▸ hZ, hW, hxB⟩
  · intro Z W hpt 𝔠 ρ hρ hρrd h𝔠
    have hκ := hnum.κs_eq
    have hgn := hnum.g_eq n le_rfl
    let p := WilsonComplexPoint.ofAdmissible hS' hL h𝔫 h𝔱 hX hnum hsep hφ hdec hε hεrd hF hχ
      (hPa ▸ hpt) hρ hρrd h𝔠
    have hp : p.IsSmall C₂₄ Kc (min δ₁ δ₂) aStar (min c₀ (min c₁ cX)) :=
      hPa ▸ WilsonComplexPoint.isSmall_ofAdmissible hS' hL h𝔫 h𝔱 hX hnum hsep hφ hdec hε hεrd hF hχ
        (hPa ▸ hpt) hρ hρrd h𝔠 hsm
    refine (H _ (min_le_left _ _) p hp).trans ?_
    rw [← hκ, ← hgn]
    refine (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) ?_).trans
      (mul_wilsonComplexBound_one_le (le_max_right _ _) hC₂₄₀ hε.le hρ.le)
    exact p.bound_nonneg hC₂₄₀ (zero_le_one.trans hKc)

end CoreLean.WilsonLoop
