module

public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.ParamFieldA

@[expose] public section

/-!
# `prop:parameter-field`: the triple along a family of parameters and quadruples

Along a complex-linear family `w ↦ (t + τw, v + φw)` of parameters on `σ` and `𝔤^c`-valued entries of a quadruple, a
point `w` is *good* if the quadruple is admissible for `𝔔_X` on `Y(σ)` and the parameters are below `e^{κ₁}`. The good
points form an open set (`pf_good_eventually`); at a good point the canonical triple `paramTripleOps` is the triple of
`parameter_triple_of_families`, with (T1) and (T3) (`pf_ops_good`), and its maps are analytic along the family
(`pf_ops_analyticAt`), by `lem:walk-expansion-parameters`(ii).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **A good point of a family**: the quadruple is admissible on `Y(σ)` and the parameters are below `e^{κ₁}`. -/
def pfGood (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (m n : ℕ) (Yc : Set Torus) (σ : Finset Torus)
    (κp : ℝ) (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ) (v : Q4) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (τ : W →L[ℂ] (σ → ℂ)) (φ : W →L[ℂ] Q4) (w : W) : Prop :=
  Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U (v + φ w)) ∧ ∀ c, ‖(t + τ w) c‖ < Real.exp κp

/-- **The good points form an open set.** -/
theorem pf_good_eventually {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hloc : IsLocalDomains G 𝔔) {m n : ℕ} {Yc : Set Torus} {σ : Finset Torus} {κp : ℝ}
    {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ} {v : Q4} {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] {τ : W →L[ℂ] (σ → ℂ)} {φ : W →L[ℂ] Q4} (hv : ∀ w, LieCQuad G (v + φ w)) {w₁ : W}
    (h : pfGood (hD := hD) (RW := RW) 𝔔 m n Yc σ κp U t v τ φ w₁) :
    ∀ᶠ w in 𝓝 w₁, pfGood (hD := hD) (RW := RW) 𝔔 m n Yc σ κp U t v τ φ w := by
  refine (admissible_eventually_move hloc U v φ hv h.1).and ?_
  have hall : ∀ c : σ, ∀ᶠ w in 𝓝 w₁, ‖(t + τ w) c‖ < Real.exp κp := by
    intro c
    have hct : Continuous fun w : W => ‖(t + τ w) c‖ :=
      ((continuous_const.add ((continuous_apply c).comp τ.continuous)) :
        Continuous fun w : W => t c + τ w c).norm
    exact (hct.tendsto w₁).eventually_lt_const (h.2 c)
  exact Filter.eventually_all.mpr hall

/-- The parameters `extendParam σ (t + τw)` at a good point satisfy the conditions of the triple. -/
theorem pf_params {m n : ℕ} {Yc : Set Torus} {σ : Finset Torus} {κp : ℝ} {t : σ → ℂ}
    (ht : ∀ c, ‖t c‖ < Real.exp κp) :
    (∀ c ∈ paramCubes (S := S) m n Yc, ‖extendParam σ t c‖ ≤ Real.exp κp) ∧
      ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → extendParam σ t c = 0 := by
  refine ⟨fun c _ => ?_, fun c _ hc => by simp [extendParam, hc]⟩
  by_cases h : c ∈ σ
  · have e : extendParam σ t c = t ⟨c, h⟩ := by simp [extendParam, h]
    rw [e]; exact (ht ⟨c, h⟩).le
  · have e : extendParam σ t c = 0 := by simp [extendParam, h]
    rw [e, norm_zero]; exact (Real.exp_pos _).le

/-- **The operators with parameters are analytic along the family at a good point** (`lem:walk-expansion-parameters`
(ii), recentred at the point). -/
theorem pf_opParam_analyticAt {G : GaugeGroup N} (hwep : WalkExpansionParametersStatement G hD RW)
    (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {m n : ℕ}
    (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅) (hmn : m + n ≤ S.mT + S.k)
    (Yc : Set Torus) {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁}
    {κ₂ : ObjKind (N := N) (S := S) E₂} (hb₁ : κ₁.IsBlockNorm) (hb₂ : κ₂.IsBlockNorm)
    (hs₁ : κ₁.IsSeminormKind) (hs₂ : κ₂.IsSeminormKind) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hloc : IsLocalDomains G 𝔔) {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) {κp : ℝ} (hκp : 0 ≤ κp)
    (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {σ : Finset Torus}
    (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ)
    (v : Q4) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (τ : W →L[ℂ] (σ → ℂ)) (φ : W →L[ℂ] Q4)
    (hv : ∀ w, LieCQuad G (v + φ w)) {w₁ : W} (h : pfGood (hD := hD) (RW := RW) 𝔔 m n Yc σ κp U t v τ φ w₁)
    (f : E₁) :
    AnalyticAt ℂ (fun w => opParam m n Yc ω K (extendParam σ (t + τ w)) (Quad.move U (v + φ w)) f) w₁ := by
  have hw := ((hwep h28 hsep m n hMw hn hmn Yc κ₁ κ₂ hb₁ hb₂ hs₁ hs₂ 𝔔 hloc B p δ ω b K hK κp hκp hδ hδM).2.2.1
    σ hσ).2 U (t + τ w₁) (v + φ w₁) f τ φ h.2 (fun w => by rw [add_assoc, ← map_add]; exact hv _) h.1
  refine analyticAt_of_shift ?_
  have e : ∀ w, (fun w => opParam m n Yc ω K (extendParam σ (t + τ w)) (Quad.move U (v + φ w)) f) (w₁ + w) =
      opParam m n Yc ω K (extendParam σ (t + τ w₁ + τ w)) (Quad.move U (v + φ w₁ + φ w)) f := fun w => by
    simp only [map_add, add_assoc]
  simp_rw [e]
  exact hw

end WalkFamilies
end CoreLean
