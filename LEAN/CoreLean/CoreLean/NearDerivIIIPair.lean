module

public import CoreLean.NearDerivII

@[expose] public section

/-! # `prop:near-derivatives`(iii): gauge-related configurations give gauge-related pairs

Proof of `prop:near-derivatives`(iii): "The two pairs on `X`, with their currents, are therefore transforms of each other by
a gauge transformation with values in `G`, and `𝐄̃(V^g) = 𝐄̃(V)` by Definition `def:regular-terms`(ii) and
`eq:current-covariance`."

If two configurations agree, up to a gauge transformation `w`, on the bonds of a set `W` of fine sites, and every bond of
`X` is an interior bond of `W`, then their pairs on `X` are related by `w`: the first entries read the configurations at
the bonds of `X`, and the second entries are the currents there, which read the configurations at the bonds of the
plaquettes containing the bond (`current_local`, `nbhd_mem`), where the configurations agree up to `w`, and
`J(U^w) = Ad_wJ(U)` (`current_gauge`). By the invariance of the regular terms the terms at the two pairs agree.
* `pairConfig_restrictPair_bond`, `pair_gauge_of_bonds`, `term_gauge_of_bonds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- **Configurations which agree up to `w` at the bonds of `W` have pairs on `X` related by `w`**, if the bonds of `X`
are interior bonds of `W`. -/
theorem pair_gauge_of_bonds (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))}
    {Wf : Set (Site (SequenceAverages.N0 S))} (Y₁ Y₂ : Config N (SequenceAverages.N0 S))
    (w : Site (SequenceAverages.N0 S) → Matˣ) (hw : ∀ x, w x ∈ G.complexified)
    (hYW : ∀ b ∈ supportBondSet S Wf, Y₂ b.1 b.2 = (Y₁.gauge w) b.1 b.2)
    (hX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → IsInteriorBond S Wf μ x) :
    restrictPair S X Y₂ (current (aC S) hG Y₂) = gaugePair S w (restrictPair S X Y₁ (current (aC S) hG Y₁)) := by
  have hpc : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      pairConfig S (restrictPair S X Y₁ (current (aC S) hG Y₁)) μ x = Y₁ μ x := fun μ x hb => by
    show supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) Y₁) μ x = Y₁ μ x
    unfold supportedConfigValue
    rw [dif_pos (show (μ, x) ∈ supportBondSet S (fineSet S X) from hb)]
    rfl
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show Y₂ μ x = ((pairConfig S (restrictPair S X Y₁ (current (aC S) hG Y₁))).gauge w) μ x
    have h1 := hYW (μ, x) (hX μ x hb).1
    rw [h1]
    show w x * Y₁ μ x * (w (x + unit (SequenceAverages.N0 S) μ))⁻¹ =
      w x * (pairConfig S (restrictPair S X Y₁ (current (aC S) hG Y₁))) μ x *
        (w (x + unit (SequenceAverages.N0 S) μ))⁻¹
    rw [hpc μ x hb]
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show current (aC S) hG Y₂ μ x = AdF1 w (formValue S X (restrictForm S X (current (aC S) hG Y₁))) μ x
    have hloc : current (aC S) hG Y₂ μ x = current (aC S) hG (Y₁.gauge w) μ x :=
      current_local S hG Y₂ (Y₁.gauge w) μ x fun c hc => hYW c (nbhd_mem S (hX μ x hb) hc)
    rw [hloc, current_gauge (aC S) hG Y₁ hw]
    show Ad (w x) (current (aC S) hG Y₁ μ x) = Ad (w x) (formValue S X (restrictForm S X (current (aC S) hG Y₁)) μ x)
    rw [formValue_on S _ hb]
    rfl

variable {S} in
/-- **The field of the chart at real data has its values in `𝔤`** (`thm:background-field`(iii)). -/
theorem zoneHK_mem_lie {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) {B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBr : ∀ cb, ((B cb : G.lieCSubmodule hG) : Mat) ∈ G.lie) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : ((zoneHK c B μ x : G.lieCSubmodule hG) : Mat) ∈ G.lie := by
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hre, -⟩ := hAll (dataL hG _ B) hBd (fun cb => (B cb).2)
  have hr := (hre fun cb => by rw [dataL_apply]; exact hBr cb).1 μ x
  have e := congrFun (congrFun (zoneHK_lift c hB) μ) x
  have e' : liftFormL hG (zoneHK c B) μ x = ((zoneHK c B μ x : G.lieCSubmodule hG) : Mat) := rfl
  rw [← e', e]
  exact hr

omit [NeZero N] in
variable {S} in
/-- **The pair of `e^{ia₀𝐀}` on `X` is real for a `𝔤`-valued form `𝐀`.** -/
theorem fieldPair_real (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT)))
    {A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG}
    (hA : ∀ μ x, ((A μ x : G.lieCSubmodule hG) : Mat) ∈ G.lie) :
    (∀ b, (fieldPair hG X (liftForm hG A)).1 b ∈ G.carrier) ∧ (∀ b, (fieldPair hG X (liftForm hG A)).2 b ∈ G.lie) := by
  have hE : ∀ μ x, expMul (aC S) (liftForm hG A) (fun _ _ => 1) μ x ∈ G.carrier := fun μ x => by
    change expU ((Complex.I * aC S) • liftForm hG A μ x) * 1 ∈ G.carrier
    rw [mul_one, mul_smul]
    exact expU_mem_of_lie (G.smul_mem_lie (hA μ x) (a0 S))
  exact ⟨fun b => hE _ _, fun b => current_mem_lie hG (a0 S) hE _ _⟩

variable {S} in
/-- **The pair of the configuration `e^{ia₀𝓗(B)}` of a chart at real data is real.** -/
theorem zoneE_pair_real {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) (X : Set (Tor (ellT S.L S.mT))) {B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBr : ∀ cb, ((B cb : G.lieCSubmodule hG) : Mat) ∈ G.lie) :
    (∀ b, (restrictPair S X (zoneE c (dataL hG _ B)) (current (aC S) hG (zoneE c (dataL hG _ B)))).1 b ∈ G.carrier) ∧
      ∀ b, (restrictPair S X (zoneE c (dataL hG _ B)) (current (aC S) hG (zoneE c (dataL hG _ B)))).2 b ∈ G.lie := by
  rw [zoneE_eq c hB]
  exact fieldPair_real hG X (A := zoneHK c B) fun μ x => zoneHK_mem_lie c hB hBr μ x

/-- **The terms at gauge-related pairs agree.** -/
theorem term_gauge_of_bonds {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}
    (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hXl : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {Wf : Set (Site (SequenceAverages.N0 S))}
    (Y₁ Y₂ : Config N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → Matˣ) (hwG : ∀ x, w x ∈ G.carrier)
    (hComplex : G.carrier ≤ G.complexified)
    (hYW : ∀ b ∈ supportBondSet S Wf, Y₂ b.1 b.2 = (Y₁.gauge w) b.1 b.2)
    (hX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → IsInteriorBond S Wf μ x)
    (h₁ : restrictPair S X Y₁ (current (aC S) hG Y₁) ∈ T.dom.set X)
    (hr : (∀ b, (restrictPair S X Y₁ (current (aC S) hG Y₁)).1 b ∈ G.carrier) ∧ ∀ b, (restrictPair S X Y₁ (current (aC S) hG Y₁)).2 b ∈ G.lie) :
    T.E X (restrictPair S X Y₂ (current (aC S) hG Y₂)) z = T.E X (restrictPair S X Y₁ (current (aC S) hG Y₁)) z := by
  rw [pair_gauge_of_bonds S hG Y₁ Y₂ w (fun x => hComplex (hwG x)) hYW hX]
  exact T.gauge_inv X hXl z hz _ h₁ hr.1 hr.2 w hwG

end RetainedSmallField
end CoreLean

end
