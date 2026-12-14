import CoreLean.NearDerivatives
import CoreLean.TermGeometry3

/-! # `lem:box-function`: small configurations and the function `F^Z`, part (i)

BALABAN_CORE.tex (`959793639893`), `lem:box-function`, the definition of "small on `Z` in the gauge `v`", of
`F^Z(C) = 𝖥̃(B_v)`, and the part (i) on the independence of the gauge, with the proof: "Let `C` be small in the gauges `v`
and `v'`, and `g ≔ v'v^{−1}`. By the covariance of the averages, `e^{iB_{v'}(c)} = M^i((C^v)^g)(c) =
g(c₋)e^{iB_v(c)}g(c₊)^{−1}` for the bonds `c` of the layers. … If `C` is small in the gauge `v`, then `C^g` is small in
the gauge `vg^{−1}`, with the same function, since `(C^g)^{vg^{−1}} = C^v`; hence `F^Z(C^g) = F^Z(C)`."

The configurations are those of the torus, and the data `M^i(C^v)(c)` is `layerData (C.gauge v) c` for the sequence
`zoneT S Q Z j` of `Z`, whose covariance is `layerData_gauge`. That sequence lives on the torus (`Ω₀ = 𝕋`), so that
its layers contain bonds which leave `Z`; the bonds of the layers of `𝐁_j(Z)` of the core, whose blocks lie in `Z`, are
among the retained bonds, those with both ends in `Z`, and smallness is required there only (the data of the other
bonds are those of a configuration away from `Z`). Accordingly the function `𝖥̃` is any function of the `𝔤^c`-valued
data with the invariance under the real gauge transformations relating the data on the retained bonds, on the ball of
the radius `r_Z` (`InvReal`), which `zone_real_orbit_R` gives for the terms and for the action (`BoxFunction2`).

* `SmallInGauge`, `liftLie`, `InvReal`, `boxF`;
* `boxF_eq`: `F^Z(C) = 𝖥̃(B_v)` for every gauge `v` in which `C` is small;
* `smallInGauge_gauge`, `boxF_gauge`: `C^g` is small in the gauge `vg^{−1}`, and `F^Z(C^g) = F^Z(C)`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

/-- **`C` is small on `Z` in the gauge `v`**, with the data `B_v` of the layers of `𝐁_j(Z)`:
`M^i(C^v)(c) = e^{iB_v(c)}`, `B_v` with values in `𝔤` and `‖B_v‖_∞ < r_Z`. -/
def SmallInGauge (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k) (rZ : ℝ)
    (C : Config N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → Matˣ)
    (B : LBond (zoneT S Q Z j hj) → Mat) : Prop :=
  (∀ x, v x ∈ G.carrier) ∧ (∀ cb, B cb ∈ G.lie) ∧ ‖B‖ < rZ ∧
    ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      layerData (zoneT S Q Z j hj) (C.gauge v : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb =
        expU (Complex.I • B cb)

/-- The `𝔤`-valued data as `𝔤^c`-valued data. -/
def liftLie (hG : G.LieInput) {E : Type*} (B : E → Mat) (hB : ∀ e, B e ∈ G.lie) : E → G.lieCSubmodule hG :=
  fun e => ⟨B e, G.lie_subset_lieC (hB e)⟩

/-- **The invariance of `𝖥̃` under the real gauge transformations** on the ball of the radius `r`. -/
def InvReal (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k) (r : ℝ)
    (Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ) : Prop :=
  ∀ B₁ B₂ : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG,
    (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) → ‖B₁‖ < r → ‖B₂‖ < r →
    ∀ g : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, g x ∈ G.carrier) →
      (∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
        g (bondMinus _ cb) * expU (Complex.I • (B₁ cb : Mat)) * (g (bondPlus _ cb))⁻¹ =
          expU (Complex.I • (B₂ cb : Mat))) →
      Ft B₂ = Ft B₁

open Classical in
/-- **`F^Z(C) ≔ 𝖥̃(B_v)`** for a gauge `v` in which `C` is small on `Z` (`0` if there is none). -/
def boxF (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k) (rZ : ℝ)
    (Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ) (C : Config N (SequenceAverages.N0 S)) : ℂ :=
  if h : ∃ v B, SmallInGauge Q Z j hj rZ C v B then
    Ft (liftLie hG h.choose_spec.choose h.choose_spec.choose_spec.2.1)
  else 0

omit [NeZero N] in
/-- `(C^a)^b = C^{ba}`. -/
lemma gauge_gauge' {m : ℕ} (C : Config N m) (a b : Site m → Matˣ) :
    (C.gauge a).gauge b = C.gauge (fun x => b x * a x) := by
  funext μ x
  simp only [Config.gauge, mul_inv_rev, mul_assoc]

/-- The data in two gauges are related by the real gauge transformation `g = v'v^{−1}`. -/
lemma small_relation {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k} {rZ : ℝ}
    {C : Config N (SequenceAverages.N0 S)} {v v' : Site (SequenceAverages.N0 S) → Matˣ}
    {B B' : LBond (zoneT S Q Z j hj) → Mat} (h : SmallInGauge Q Z j hj rZ C v B)
    (h' : SmallInGauge Q Z j hj rZ C v' B') :
    (∀ x, v' x * (v x)⁻¹ ∈ G.carrier) ∧
      ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)), (v' (bondMinus (zoneT S Q Z j hj) cb) * (v (bondMinus (zoneT S Q Z j hj) cb))⁻¹) * expU (Complex.I • B cb) *
        (v' (bondPlus (zoneT S Q Z j hj) cb) * (v (bondPlus (zoneT S Q Z j hj) cb))⁻¹)⁻¹ = expU (Complex.I • B' cb) := by
  refine ⟨fun x => G.carrier.mul_mem (h'.1 x) (G.carrier.inv_mem (h.1 x)), fun cb hcb => ?_⟩
  have hv : layerData (zoneT S Q Z j hj) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C v) cb = expU (Complex.I • B cb) := h.2.2.2 cb hcb
  have hv' : layerData (zoneT S Q Z j hj) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C v') cb = expU (Complex.I • B' cb) :=
    h'.2.2.2 cb hcb
  have e : Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C v' =
      Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C v)
        (fun x => v' x * (v x)⁻¹) := by
    funext μ x; simp only [Config.gauge]; group
  rw [e, layerData_gauge] at hv'
  rw [← hv']
  show _ = (v' (bondMinus (zoneT S Q Z j hj) cb) * (v (bondMinus (zoneT S Q Z j hj) cb))⁻¹) * layerData (zoneT S Q Z j hj) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C v) cb *
    (v' (bondPlus (zoneT S Q Z j hj) cb) * (v (bondPlus (zoneT S Q Z j hj) cb))⁻¹)⁻¹
  rw [hv]

/-- **`F^Z(C) = 𝖥̃(B_v)`** for every gauge in which `C` is small. -/
theorem boxF_eq {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k} {rZ : ℝ}
    {Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ} (hinv : InvReal Q Z j hj rZ Ft)
    {C : Config N (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → Matˣ}
    {B : LBond (zoneT S Q Z j hj) → Mat} (h : SmallInGauge Q Z j hj rZ C v B) :
    boxF Q Z j hj rZ Ft C = Ft (liftLie hG B h.2.1) := by
  classical
  have hex : ∃ v B, SmallInGauge Q Z j hj rZ C v B := ⟨v, B, h⟩
  unfold boxF
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set v₀ := hex.choose
  set B₀ := hex.choose_spec.choose
  have h₀ : SmallInGauge Q Z j hj rZ C v₀ B₀ := hex.choose_spec.choose_spec
  obtain ⟨hg, hrel⟩ := small_relation h₀ h
  have hn : ∀ (B' : LBond (zoneT S Q Z j hj) → Mat) (hB' : ∀ e, B' e ∈ G.lie), ‖liftLie hG B' hB'‖ = ‖B'‖ :=
    fun B' hB' => by
      unfold liftLie
      simp only [Pi.norm_def]
      rfl
  exact (hinv (liftLie hG B₀ h₀.2.1) (liftLie hG B h.2.1) (fun cb => h₀.2.1 cb) (fun cb => h.2.1 cb)
    (by rw [hn]; exact h₀.2.2.1) (by rw [hn]; exact h.2.2.1) _ hg hrel).symm

/-- **`C^g` is small in the gauge `vg^{−1}`** with the same data. -/
theorem smallInGauge_gauge {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k} {rZ : ℝ}
    {C : Config N (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → Matˣ}
    {B : LBond (zoneT S Q Z j hj) → Mat} (h : SmallInGauge Q Z j hj rZ C v B)
    (g : Site (SequenceAverages.N0 S) → Matˣ) (hg : ∀ x, g x ∈ G.carrier) :
    SmallInGauge Q Z j hj rZ (C.gauge g) (fun x => v x * (g x)⁻¹) B := by
  refine ⟨fun x => G.carrier.mul_mem (h.1 x) (G.carrier.inv_mem (hg x)), h.2.1, h.2.2.1, fun cb hcb => ?_⟩
  have e : (C.gauge g).gauge (fun x => v x * (g x)⁻¹) = C.gauge v := by
    rw [gauge_gauge']; congr 1; funext x; group
  show layerData (zoneT S Q Z j hj) ((C.gauge g).gauge (fun x => v x * (g x)⁻¹)) cb = _
  rw [e]
  exact h.2.2.2 cb hcb

/-- **`F^Z(C^g) = F^Z(C)`** for every gauge transformation `g` with values in `G`. -/
theorem boxF_gauge {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k} {rZ : ℝ}
    {Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ} (hinv : InvReal Q Z j hj rZ Ft)
    {C : Config N (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → Matˣ}
    {B : LBond (zoneT S Q Z j hj) → Mat} (h : SmallInGauge Q Z j hj rZ C v B)
    (g : Site (SequenceAverages.N0 S) → Matˣ) (hg : ∀ x, g x ∈ G.carrier) :
    boxF Q Z j hj rZ Ft (C.gauge g) = boxF Q Z j hj rZ Ft C := by
  rw [boxF_eq hinv (smallInGauge_gauge h g hg), boxF_eq hinv h]

end RetainedSmallField
end CoreLean

end
