module

public import CoreLean.BoxFunction2
public import CoreLean.BoxFunction3

@[expose] public section

/-! # `lem:box-function`(ii): `F^Z(U|_Z)` at a critical configuration

BALABAN_CORE.tex (`959793639893`), `lem:box-function`(ii): "Then `F^Z(U|_Z) = 𝖥((U, J(U))|_X)`, respectively
`F^Z(U|_Z) = A(h^{(j)}_z, U)`. The same holds when the sequence has a support `W₁ ⊃ Z` …", with the end of the proof: "The
currents at the interior bonds of `X` are formed from the plaquettes of `Z`, since `X ⊂ Z^{∼−1}`, and they are covariant
`eq:current-covariance`; so the pair of `W^Z_j(B_v)` on `X` is a transform of `(U, J(U))|_X` by a gauge transformation
with values in `G`, and the two values of the term agree by Definition `def:regular-terms`(ii). For the action the
plaquettes with a base point at which `h^{(j)}_z` does not vanish have their corners within the distance `a_j + a₀` of
`z`, in `Z`, and the action is invariant."

By `box_orbit`, `e^{ia₀𝓗(B_v)} = (U|_Z)^w` on the bonds of `Z`; so `U = (e^{ia₀𝓗(B_v)})^{w^{−1}}` there. For a term the
pair of the configuration of the chart on `X` lies in `𝔘^c_j(X; α₀, α₁)` at the radius `2c₂₀q·min{α₀, α₁}`,
`q = min{1, c^f_{15}/c₁₅}` (`prop:near-derivatives`, the field bound on `X`, and `field_term_facts`, as in `term_compare`),
so that `term_gauge_of_bonds` gives the equality of the terms; for the action `actionW_eq_of_plaq` and `actionW_gauge`. The
number `F^Z` is the value of `𝖥̃` at `B_v` (`boxF_eq`), by the invariance of `𝖥̃`.

* `InvReal.mono`, `SmallInGauge.mono_radius`, `dataL_liftLie`, `config_of_orbit`;
* `box_term_critical`, `box_action_critical`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The invariance on a ball gives it on every smaller ball. -/
lemma InvReal.mono {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} {r r' : ℝ} {Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ}
    (h : InvReal Q Z j hj r Ft) (hr : r' ≤ r) : InvReal Q Z j hj r' Ft :=
  fun B₁ B₂ h₁ h₂ n₁ n₂ g hg hrel => h B₁ B₂ h₁ h₂ (n₁.trans_le hr) (n₂.trans_le hr) g hg hrel

/-- Smallness with a radius gives it with every larger radius. -/
lemma SmallInGauge.mono_radius {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))}
    {j : ℕ} {hj : j ≤ S.k} {r r' : ℝ} {C : Config N (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → Matˣ}
    {B : LBond (zoneT S Q Z j hj) → Mat} (h : SmallInGauge Q Z j hj r C v B) (hr : r ≤ r') :
    SmallInGauge Q Z j hj r' C v B :=
  ⟨h.1, h.2.1, h.2.2.1.trans_le hr, h.2.2.2⟩

omit [NeZero N] in
/-- `𝓑 ↦ dataL(liftLie 𝓑) = 𝓑`. -/
lemma dataL_liftLie {T : SeqDom} {hG : G.LieInput} (B : LBond T → Mat) (hB : ∀ e, B e ∈ G.lie) :
    dataL hG T (liftLie hG B hB) = B := by
  funext cb; rfl

omit [NeZero N] in
/-- **From the orbit relation on the supported configurations to the bonds**: if `Y₁|_W = (Y₂|_W)^w`, then
`Y₂ = Y₁^{w^{−1}}` on the bonds of `W`. -/
lemma config_of_orbit (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (Y₁ Y₂ : Config N (SequenceAverages.N0 T))
    (w : Site (SequenceAverages.N0 T) → Matˣ)
    (h : restrictSupport T W Y₁ = gaugeSupportedConfig T W w (restrictSupport T W Y₂)) :
    ∀ b ∈ supportBondSet T W, Y₂ b.1 b.2 = (Y₁.gauge w⁻¹) b.1 b.2 := by
  intro b hb
  have h1 := congrFun h ⟨b, hb⟩
  have hv : supportedConfigValue T W (restrictSupport T W Y₂) b.1 b.2 = Y₂ b.1 b.2 := by
    unfold supportedConfigValue
    exact dite_eq_left_of_eq_true (eq_true hb)
  have h2 : Y₁ b.1 b.2 = w b.2 * Y₂ b.1 b.2 * (w (b.2 + unit (SequenceAverages.N0 T) b.1))⁻¹ :=
    h1.trans (congrArg (fun M => w b.2 * M * (w (b.2 + unit (SequenceAverages.N0 T) b.1))⁻¹) hv)
  show Y₂ b.1 b.2 = (w b.2)⁻¹ * Y₁ b.1 b.2 * ((w (b.2 + unit (SequenceAverages.N0 T) b.1))⁻¹)⁻¹
  rw [h2]
  group

open Classical in
/-- **`lem:box-function`(ii) for a term**: `F^Z(U|_Z) = 𝐄(X, (U, J(U))|_X, z)` (see the module documentation). -/
theorem box_term_critical (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c' rB : ℝ, 0 < a ∧ 0 < c' ∧ 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
    ∀ (S' : SeqDom) (hL : S'.L = (zoneT S Q Z j (hjn.trans hnk)).L)
      (hk : S'.k = (zoneT S Q Z j (hjn.trans hnk)).k) (hm : S'.mT = (zoneT S Q Z j (hjn.trans hnk)).mT)
      (W₁ : Set (Site (SequenceAverages.N0 S'))) (U : Config N (SequenceAverages.N0 S')),
      SupportCollar S' W₁ → 2 * S'.L ≤ S'.R * S'.L ^ S'.mM →
      SupportedCriticalField S' hG W₁ (restrictSupport S' W₁ U) → RetainedBaseFieldBounds hG W₁ U Q.P.aV0 →
      (∀ i x, x ∈ bondsOf W₁ i → U i x ∈ G.carrier) →
      (∀ x : Site (SequenceAverages.N0 S'), (zoneT S Q Z j (hjn.trans hnk)).ef
        (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ x) ∈ Z →
          S'.ef x ∈ S'.Ω j) →
      (∀ x : Site (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk))), (zoneT S Q Z j (hjn.trans hnk)).ef x ∈ Z →
        ((retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm).symm ▸ x :
          Site (SequenceAverages.N0 S')) ∈ W₁) →
    ∀ (rZ : ℝ) (v : Site (SequenceAverages.N0 S) → Matˣ) (B : LBond (zoneT S Q Z j (hjn.trans hnk)) → Mat),
      rZ ≤ rB → rZ ≤ c' * min α₀ α₁ →
      SmallInGauge Q Z j (hjn.trans hnk) rZ
        (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) v B →
      boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z)
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) =
        T.E X (restrictPair S X
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U)
          (current (aC S) hG
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U))) z := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, -, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆f, c₁₅f, ha₆f, hc₁₅f, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rBo, hrBo, hOrb⟩ := box_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aI, cI, rI, haI, hcI, hrI, hIT⟩ := invReal_term G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = min 1 (c₁₅f / c₁₅) := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqd]; exact lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := by rw [hqd]; exact min_le_left _ _
  have hqc : c₁₅ * q ≤ c₁₅f := by
    have : q ≤ c₁₅f / c₁₅ := by rw [hqd]; exact min_le_right _ _
    rw [le_div_iff₀ hc₁₅] at this; linarith only [this]
  refine ⟨min (min a₆ a₆f) aI, min (2 * c₂₀ * q) cI, min (min rBo (P₀.C_d * (P₀.aV1' / P₀.C_d'))) rI,
    lt_min (lt_min ha₆ ha₆f) haI, lt_min (by positivity) hcI, lt_min (lt_min hrBo (by positivity)) hrI, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c X hXl hfar α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz
    S' hL hk hm W₁ U hW₁ hRM₁ hCrit hBounds hLinks hZΩ hSub rZ v B hrB hrc hsmall
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₀f : α₀ ≤ a₆f := hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₁f : α₁ ≤ a₆f := hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hmn6 : min α₀ α₁ ≤ a₆ := (min_le_left _ _).trans hα₀6
  have hrB' : rZ ≤ min rBo (P₀.C_d * (P₀.aV1' / P₀.C_d')) := hrB.trans (min_le_left _ _)
  have hrc' : rZ ≤ 2 * c₂₀ * q * min α₀ α₁ :=
    hrc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmn0.le)
  have hBl := hsmall.2.1
  have hBr : ‖B‖ < rZ := hsmall.2.2.1
  -- the bounds of `B`
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  have hBc : ‖B‖ < Q.P.C_d * cubeEps S Q := by
    rw [hCdQ]; exact hBr.trans_le (hrB'.trans (min_le_right _ _))
  have hBq : ‖B‖ < 2 * c₂₀ * (q * min α₀ α₁) := by
    have := hBr.trans_le hrc'
    linarith only [this]
  -- the invariance of `𝖥̃` and `F^Z = 𝖥̃(B_v)`
  obtain ⟨hfld, -, -⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c
  have hinvZ : InvReal Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z) :=
    (hIT S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfar hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
      (hα₁a.trans (min_le_right _ _)) T z hz).mono
      (le_min (hrB.trans (min_le_right _ _)) (hrc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmn0.le)))
  rw [boxF_eq hinvZ hsmall]
  -- the orbit relation on the bonds of `Z`
  obtain ⟨w, hwG, hW⟩ := hOrb S Q hSL hSame hϱ hM hj1 (hjn.trans hnk) hZ c S' hL hk hm W₁ U hW₁ hRM₁ hCrit hBounds
    hLinks hZΩ hSub v B (hsmall.mono_radius (hrB'.trans (min_le_left _ _))) hBc
  have hYW := config_of_orbit (zoneT S Q Z j (hjn.trans hnk)) ((zoneT S Q Z j (hjn.trans hnk)).ef ⁻¹' Z)
    (zoneE (S := S) c B) _ w hW
  -- the pair of the configuration of the chart on `X`
  have hα' : 0 < q * min α₀ α₁ := by positivity
  have hα'6 : q * min α₀ α₁ ≤ a₆ := (mul_le_of_le_one_left hmn0.le hq1).trans hmn6
  obtain ⟨-, hx, -⟩ := hfld (X' := X) hfar (α₀ := q * min α₀ α₁) (α₁ := q * min α₀ α₁) (Sb := 0) hα' hα'
    hα'6 hα'6 (fun _ => 0) (fun _ _ => ⟨analyticAt_const, by simp⟩)
  rw [min_self] at hx
  set B' := liftLie hG B hBl with hB'
  have hnB' : ‖B'‖ = ‖B‖ := by
    rw [hB']; unfold liftLie; simp only [Pi.norm_def]; rfl
  have hp₁ : restrictPair S X (zoneE c (dataL hG _ B')) (current (aC S) hG (zoneE c (dataL hG _ B'))) ∈
      T.dom.set X := by
    have hxB := hx B' (by rw [hnB']; exact hBq)
    have hxB' : xNormF S X j Q.βd (liftForm hG (zoneHK c B')) ≤ c₁₅f * min α₀ α₁ :=
      hxB.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hqc hmn0.le)
    have h := (hFT S Q hSL hSame hϱ hM (hjn.trans hnk) hα₀ hα₁ hα₀f hα₁f T X hXl z hz (zoneHK c B')
      (fieldBounds_of_xNormF S hxB')).1
    rw [zoneE_eq c (by rw [hnB']; exact hBc)]
    exact h
  have hterm := term_gauge_of_bonds S T hXl hz (zoneE c (dataL hG _ B'))
    (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) w⁻¹
    (fun x => G.carrier.inv_mem (hwG x)) hComplex
    (fun b hb => by rw [dataL_liftLie]; exact hYW b hb) (interior_of_far S Q hM (hj1.trans hjn) hfar) hp₁
    (zoneE_pair_real c X (by rw [hnB']; exact hBc) fun cb => hBl cb)
  unfold nearTerm
  exact hterm.symm

open Classical in
/-- **`lem:box-function`(ii) for the action**: `F^Z(U|_Z) = A(h, U)` for a weight `h` whose plaquettes lie in `Z`. -/
theorem box_action_critical (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ rB : ℝ, 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j hj) (h : Site (SequenceAverages.N0 S) → ℝ),
      (∀ x, h x ≠ 0 → ∀ μ ν : Fin 4, S.ef x ∈ Z ∧ S.ef (x + unit _ μ) ∈ Z ∧ S.ef (x + unit _ ν) ∈ Z ∧
        S.ef (x + unit _ μ + unit _ ν) ∈ Z) →
    ∀ (S' : SeqDom) (hL : S'.L = (zoneT S Q Z j hj).L) (hk : S'.k = (zoneT S Q Z j hj).k)
      (hm : S'.mT = (zoneT S Q Z j hj).mT) (W₁ : Set (Site (SequenceAverages.N0 S')))
      (U : Config N (SequenceAverages.N0 S')),
      SupportCollar S' W₁ → 2 * S'.L ≤ S'.R * S'.L ^ S'.mM →
      SupportedCriticalField S' hG W₁ (restrictSupport S' W₁ U) → RetainedBaseFieldBounds hG W₁ U Q.P.aV0 →
      (∀ i x, x ∈ bondsOf W₁ i → U i x ∈ G.carrier) →
      (∀ x : Site (SequenceAverages.N0 S'),
        (zoneT S Q Z j hj).ef (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ x) ∈ Z →
          S'.ef x ∈ S'.Ω j) →
      (∀ x : Site (SequenceAverages.N0 (zoneT S Q Z j hj)), (zoneT S Q Z j hj).ef x ∈ Z →
        ((retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm).symm ▸ x :
          Site (SequenceAverages.N0 S')) ∈ W₁) →
    ∀ (rZ : ℝ) (v : Site (SequenceAverages.N0 S) → Matˣ) (B : LBond (zoneT S Q Z j hj) → Mat), rZ ≤ rB →
      SmallInGauge Q Z j hj rZ (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ U) v B →
      boxF Q Z j hj rZ (fun B => actionW h (zoneE c (dataL hG _ B)))
          (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ U) =
        actionW h (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ U) := by
  classical
  obtain ⟨r₃, hr₃, hAI⟩ := invReal_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rBo, hrBo, hOrb⟩ := box_orbit G hG hGc hconn R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  refine ⟨min (min r₃ rBo) (P₀.C_d * (P₀.aV1' / P₀.C_d')), lt_min (lt_min hr₃ hrBo) (by positivity), ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c h hcorner S' hL hk hm W₁ U hW₁ hRM₁ hCrit hBounds hLinks hZΩ hSub
    rZ v B hrB hsmall
  have hBl := hsmall.2.1
  have hBr : ‖B‖ < rZ := hsmall.2.2.1
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  have hrC : rZ ≤ Q.P.C_d * cubeEps S Q := by rw [hCdQ]; exact hrB.trans (min_le_right _ _)
  have hBc : ‖B‖ < Q.P.C_d * cubeEps S Q := hBr.trans_le hrC
  -- the invariance of `𝖥̃` and `F^Z = 𝖥̃(B_v)`
  have hinvZ : InvReal Q Z j hj rZ (fun B => actionW h (zoneE c (dataL hG _ B))) :=
    (hAI S Q hSL hSame hϱ hM hj1 hj hZ c h hcorner).mono
      (le_min (hrB.trans ((min_le_left _ _).trans (min_le_left _ _))) hrC)
  rw [boxF_eq hinvZ hsmall]
  -- the orbit relation on the bonds of `Z`
  obtain ⟨w, -, hW⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj hZ c S' hL hk hm W₁ U hW₁ hRM₁ hCrit hBounds hLinks hZΩ hSub
    v B (hsmall.mono_radius (hrB.trans ((min_le_left _ _).trans (min_le_right _ _)))) hBc
  have hYW := config_of_orbit (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B) _ w hW
  show actionW h (zoneE c (dataL hG _ (liftLie hG B hBl))) = _
  rw [dataL_liftLie]
  refine ((actionW_eq_of_plaq h ((zoneE c B).gauge w⁻¹)
    (retained_comparison_lattice_size S' (zoneT S Q Z j hj) hL hk hm ▸ U) fun x hx μ ν => ?_).trans
      (actionW_gauge h _ w⁻¹)).symm
  obtain ⟨c1, c2, c3, c4⟩ := hcorner x hx μ ν
  have c4' : S.ef (x + unit _ ν + unit _ μ) ∈ Z := by rw [add_right_comm]; exact c4
  exact plaq_eq_of_bonds _ _ μ ν x (hYW (μ, x) ⟨c1, c2⟩) (hYW (ν, x + unit _ μ) ⟨c2, c4⟩)
    (hYW (μ, x + unit _ ν) ⟨c3, c4'⟩) (hYW (ν, x) ⟨c1, c3⟩)

end RetainedSmallField
end CoreLean

end
