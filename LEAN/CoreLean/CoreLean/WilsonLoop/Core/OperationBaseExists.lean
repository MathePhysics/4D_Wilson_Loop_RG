module

public import CoreLean.WilsonLoop.Core.OperationFamily
public import CoreLean.WilsonLoop.Core.CollarFlowTheorem
public import CoreLean.WilsonLoop.Core.ChainLinkTheorem
public import CoreLean.WilsonLoop.Core.FreeDataExistence
public import CoreLean.WilsonLoop.Core.LocalReferenceProof
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiserExists

@[expose] public section

/-!
# The Constants of an Operation Exist

The constants which the chain of the pieces of an operation reads (`OperationBase`, `OperationConstants`) are chosen in the order of the Core (the constants of the construction, `def:admissible`): the numbers of the minimiser, then the block size `M_c`, then the others.

* `eventually_exists_operationBase`: for all numbers of the minimiser beyond some thresholds there is a base, with the exponent `β_d = 1/2`.
* `OperationBase.HasConstants.exists_constants`: for every large block size `M_c` there are the other constants.
-/

open Filter

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the minimiser admit the constants which are chosen after the block size `M_c`**: those of the flow along a change of the data (Core, `lem:collar-flow`) with the rate and the exponent of the base, and those of the free data in the boxes (Core, `prop:free-data`). -/
structure OperationBase.HasConstants (B : OperationBase G) : Prop where
  flow : ∀ ν : FlowNumbers, ν.a₀v = B.Kₘ.a₀v → ν.a₁v = B.Kₘ.a₁v → 0 < ν.radius → 0 ≤ ν.bound → ν.βd = B.βd → ν.rate = B.rate → ∃ e₀ : ℕ, ∀ eMc, e₀ ≤ eMc →
    ∃ (ϑ Cfl cg : ℝ) (Cβ : ℝ → ℝ), 0 ≤ cg ∧ (∀ β, 0 ≤ Cβ β) ∧ B.Kₘ.IsCollarFlowConstants B.hr B.hG eMc ν ϑ Cfl cg Cβ
  free : ∀ᶠ eMc in atTop, ∃ c₉ B₈ : ℝ, B.Kₘ.IsFreeDataConstants B.hr B.hG eMc c₉ B₈ ∧ B.Kₘ.IsCriticalClosedConstants B.hr B.hG eMc c₉

/-- **The base of an operation exists** (Core, `thm:minimiser`, `lem:support-moved-minimiser`, `lem:local-reference`, `lem:collar-flow`, `prop:free-data`), for all numbers of the minimiser beyond some thresholds, with the exponent `β_d = 1/2` of the pairs. -/
theorem eventually_exists_operationBase [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) (hodd : Odd L) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∃ B : OperationBase G, B.Kₘ.IsSame K ∧ B.βd = 1 / 2 ∧ B.HasConstants := by
  have hL₃ : 3 ≤ L := by omega
  obtain ⟨δ₀, hδ₀, n₁, hflow⟩ := exists_collarFlow (N := N) (G := G) (L := L) hr hG hL₃ hodd (βd := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (flowGaugeRadius hr hG L) (min (averageRadius hr hG L) (secondLinkRadius hr hG L)) := ⟨_, rfl⟩
  have ha₀ : 0 < a := ha ▸ lt_min (flowGaugeRadius_pos hr hG L) (lt_min (averageRadius_pos hr hG L) (secondLinkRadius_pos hr hG L))
  filter_upwards [MinimiserConstants.eventually_isMinimalOrbit (G := G) (L := L) (hr := hr) (hG := hG), MinimiserConstants.eventually_exists_hasSupportMovedMinimiser (G := G) (L := L) hr hG hL₃ (Cd := 1) le_rfl,
    MinimiserConstants.eventually_exists_isLocalReferenceConstants (G := G) (L := L) hr hG hL, exists_isFreeDataConstants_isCriticalClosedConstants (G := G) (L := L) hr hG hL,
    MinimiserConstants.eventually_holds (G := G) (L := L) (hr := hr) (hG := hG) { e₀ := n₁, R₀ := 0, ā₀ := fun _ _ ↦ a, ā₀_pos := fun _ _ ↦ ha₀ }] with K hK hmoved href hfree hthr
  obtain ⟨Kd, _, hKd⟩ := hmoved
  obtain ⟨R₁, c₅, B₂, _, _, _, href⟩ := href
  have hKa : K.a₀v ≤ a := hthr.a₀v_le
  have hn₁ : n₁ ≤ K.eM₁ := hthr.e₀_le
  exact ⟨
    { L := L, hL := hL, r := r, hr := hr, hG := hG, Kₘ := K, hKₘ := hK, Kd := Kd, moved := hKd
      ha₀ := hKa.trans (ha.trans_le (min_le_left _ _)), ha₀' := hKa.trans (ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))), ha₀'' := hKa.trans (ha.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      CR := 9 * B₂ * (L : ℝ) ^ 3 * R₁ * K.M₁, href := fun eMc h ↦ ⟨c₅ / (22 * (L : ℝ) ^ 3 * (L : ℝ) ^ eMc), href eMc h⟩, βd := 1 / 2, hβd := by norm_num, rate := δ₀, hrate := hδ₀ }, rfl, rfl,
    { flow := fun ν h₁ h₂ h₃ h₄ h₅ h₆ ↦ hflow (K := K) hK (Kd := Kd) hKd hn₁ (ν := ν) h₁ h₂ h₃ h₄ h₅ (h₆.symm ▸ hδ₀) h₆.le
      free := hfree }⟩

/-- **The other constants of an operation exist** (Core, the constants of the construction): the numbers of the condition on a base are small, and for every large block size `M_c` the constants of the flow and of a link of the chain exist, for any constants of the walks and of the pairs.
The constants `c_b`, `M = L^e`, `C₂₈`, `C₄₀`, and `C_ς` are chosen after them. -/
theorem OperationBase.HasConstants.exists_constants {B : OperationBase G} (hB : B.HasConstants) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ϱ₀ τ : ℝ) :
    ∃ nb : BaseNumbers, nb.Kd = B.Kd ∧ nb.βd = B.βd ∧ nb.τ = τ ∧ nb.ε ≤ ε₀ ∧ nb.η ≤ ε₀ * nb.ε ∧ ϱ₀ ≤ nb.ϱ ∧ ∃ m₁ : ℕ, ∀ eMc, m₁ ≤ eMc →
      ∃ c₉ B₈ : ℝ, B.Kₘ.IsCriticalClosedConstants B.hr B.hG eMc c₉ ∧ ∀ (W : LocalisationWalkConstants B.L) (κ₁ CJ Cα Kreg ϖ₀ Cρ : ℝ), 1 ≤ κ₁ → 1 ≤ CJ → 1 ≤ Cα → 1 ≤ Kreg →
        ((∃ c₁ : ℝ, 0 < c₁ ∧ LayerCurrentHold (N := N) B.hG B.L c₁ (Kreg / 2)) ∧ 6 * (N : ℝ) ≤ Kreg) → 0 < ϖ₀ →
        ∃ K : OperationConstants G B, (K.eMc = eMc ∧ K.nb = nb ∧ K.Wc = W ∧ K.κ₁ = κ₁ ∧ K.c₉ = c₉ ∧ K.B₈ = B₈) ∧ (K.CJ = CJ ∧ K.Cα = Cα ∧ K.Kreg = Kreg ∧ K.ϖ₀ = ϖ₀ ∧ K.Cρ = Cρ) ∧ K.γw ≤ W.γ₀ ∧ K.γw * Real.exp (112 * κ₁) ≤ W.c₁₂ := by
  have hCd : 0 < B.Kd.Cd' := by linarith only [B.Kd.one_le_Cd, B.Kd.one_add_four_mul_Cd_le]
  have ha₁ : 0 < B.Kₘ.a₁v := B.Kₘ.a₁v_pos
  obtain ⟨ε, hε, hεε, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ B.Kd.Cd' * ε ≤ B.Kₘ.a₁v :=
    ⟨min ε₀ (B.Kₘ.a₁v / B.Kd.Cd'), lt_min hε₀ (div_pos ha₁ hCd), min_le_left _ _, (le_div_iff₀' hCd).1 (min_le_right _ _)⟩
  obtain ⟨ν, hν₀, hν₁, hνr, hνb, hνβ, hνδ⟩ : ∃ ν : FlowNumbers, ν.a₀v = B.Kₘ.a₀v ∧ ν.a₁v = B.Kₘ.a₁v ∧ ν.radius = B.Kd.Cd * ε ∧ ν.bound = B.Kd.B₆ ∧ ν.βd = B.βd ∧ ν.rate = B.rate :=
    ⟨{ a₀v := B.Kₘ.a₀v, a₁v := B.Kₘ.a₁v, radius := B.Kd.Cd * ε, bound := B.Kd.B₆, rate := B.rate, βd := B.βd }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hνr₀ : 0 < ν.radius := hνr ▸ mul_pos B.Kd.Cd_pos hε
  have hνb₀ : 0 ≤ ν.bound := hνb ▸ B.Kd.B₆_nonneg
  have hνδ₀ : 0 ≤ ν.rate := hνδ ▸ B.hrate.le
  obtain ⟨e₁, hflow⟩ := hB.flow ν hν₀ hν₁ hνr₀ hνb₀ hνβ hνδ
  obtain ⟨e₂, hlink⟩ := exists_chainLink (hr := B.hr) (hG := B.hG) (by have := B.hL; omega) B.hKₘ hν₀ hν₁ hνr₀ hνb₀ hνδ₀
  obtain ⟨e₃, hfree⟩ := eventually_atTop.1 hB.free
  obtain ⟨e₄, he₄⟩ : ∃ e₄ : ℕ, ϱ₀ ≤ (B.L : ℝ) ^ e₄ := (pow_unbounded_of_one_lt ϱ₀ (by exact_mod_cast (by have := B.hL; omega : 1 < B.L) : (1 : ℝ) < B.L)).imp fun _ h ↦ h.le
  refine ⟨{ Kd := B.Kd, ϱ := ϱ₀, ε := ε, η := ε₀ * ε, βd := B.βd, τ := τ }, rfl, rfl, rfl, hεε, le_rfl, le_rfl, max (max e₁ e₂) (max e₃ e₄), fun eMc he ↦ ?_⟩
  obtain ⟨ϑcol, Cfl, cg, Cβ, hcg, hCβ, hcol⟩ := hflow eMc (((le_max_left _ _).trans (le_max_left _ _)).trans he)
  obtain ⟨ϑf, ϑ, Cl, hlink⟩ := hlink eMc (((le_max_right _ _).trans (le_max_left _ _)).trans he) hcol.pos
  obtain ⟨c₉, B₈, hf, hc⟩ := hfree eMc (((le_max_left _ _).trans (le_max_right _ _)).trans he)
  have hϱ : ϱ₀ ≤ ((27 * B.L ^ eMc : ℕ) : ℝ) := by
    have h₁ : (1 : ℝ) ≤ B.L := by exact_mod_cast (by have := B.hL; omega : 1 ≤ B.L)
    have h₂ : (B.L : ℝ) ^ e₄ ≤ (B.L : ℝ) ^ eMc := pow_le_pow_right₀ h₁ (((le_max_right _ _).trans (le_max_right _ _)).trans he)
    have h₃ : 0 < (B.L : ℝ) ^ eMc := pow_pos (one_pos.trans_le h₁) eMc
    push_cast
    linarith only [he₄, h₂, h₃]
  refine ⟨c₉, B₈, hc, fun W κ₁ CJ Cα Kreg ϖ₀ Cρ hκ₁ hCJ hCα hKreg hcur hϖ₀ ↦ ?_⟩
  have hE : 0 < Real.exp (112 * κ₁) := Real.exp_pos _
  obtain ⟨γw, hγw, hγ₀, hγκ⟩ : ∃ γw : ℝ, 0 < γw ∧ γw ≤ W.γ₀ ∧ γw * Real.exp (112 * κ₁) ≤ W.c₁₂ :=
    ⟨min W.γ₀ (W.c₁₂ / Real.exp (112 * κ₁)), lt_min W.γ₀_pos (div_pos W.c₁₂_pos hE), min_le_left _ _, (le_div_iff₀ hE).1 (min_le_right _ _)⟩
  exact ⟨
    { eMc := eMc, e := 0, nb := { Kd := B.Kd, ϱ := ϱ₀, ε := ε, η := ε₀ * ε, βd := B.βd, τ := τ }, hKd := rfl, hϱ := hϱ, hε := ⟨hε, hεa⟩, hη := mul_pos hε₀ hε, Wc := W, κ₁ := κ₁, γw := γw, CJ := CJ, Cα := Cα, Kreg := Kreg, c₉ := c₉, B₈ := B₈
      Cς := 0, cb := 1, hcb := one_pos, hκ₁ := hκ₁, hγw := hγw, hCJ := hCJ, hCα := hCα, hKreg := hKreg, hcur := hcur, ϖ₀ := ϖ₀, hϖ₀ := hϖ₀, hCς := le_rfl, hfree := hf, M₀ := 0, hM₀ := le_rfl, Cρ := Cρ
      ν := ν, m := { Cfl := Cfl, Cl := Cl, C₂₈ := 0, ϑcol := ϑcol, ϑf := ϑf, ϑ := ϑ, cg := cg, Cβ := Cβ, C₄₀ := 0 }, hν := ⟨hν₀, hν₁, hνδ₀, hνb₀, hνβ⟩, hνr := hνδ, hνZ := ⟨hνr₀, hνr.le, hνb⟩
      hcol := hcol, hlink := hlink, hm := ⟨hcg, hCβ ν.βd, le_rfl⟩, hC₄₀ := le_rfl }, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, hγ₀, hγκ⟩

end CoreLean.WilsonLoop

end
