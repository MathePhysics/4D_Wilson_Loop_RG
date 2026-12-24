module

public import CoreLean.BoxFunction5
public import CoreLean.NearActionV

@[expose] public section

/-! # `lem:box-function` for the action

BALABAN_CORE.tex (`959793639893`), `lem:box-function`, for `𝖥 = A(h^{(j)}_z, ·)`, the weight `h^{(j)}_z = hBase S.L j z`,
with the set `X'` of the plaquettes at whose base points the weight does not vanish (`actSet S j z`, the points within
`(L^j + 2)a₀` of `z`), at the depth `½Ma_n` in the union `Z` of cubes: `𝖥̃(B) = A(h^{(j)}_z, W^Z_j(B))`
(`actionW ∘ zoneE`), `F^Z = boxF`.

(i) `𝖥̃` is holomorphic on the polydisc of the radius `2r`, `r = c₂₀min{α₀, α₁}`, and under the condition on `M` on the
larger set of (i) (`prop:near-derivatives`(v) for `F = G_z = A(h^{(j)}_z, e^{ia₀·})` on `X'`, `actF_analyticAt`,
`actF_bound`, with `𝖥̃ = G_z ∘ 𝓗` on the polydisc of the chart, `zoneE_eq`); `F^Z(C) = 𝖥̃(B_v)` in every gauge in which
`C` is small, and `F^Z(C^g) = F^Z(C)` (`invReal_action`). (ii) `F^Z(U|_Z) = A(h^{(j)}_z, U)` at a critical `U`
(`box_action_critical`; the corners of the plaquettes lie in `X' ⊂ Z`, `corner_mem_actSet`). (iii) The bounds
`eq:box-derivatives` with `S_𝖥 = 1600(c₁₅min{α₀, α₁})²`.

The bounds of (iii) are stated with the distance from `X'` itself, the set on which `𝖥̃` depends; the core passes to
the cube `X` of the side `2a_j` about `z` at the cost of the factor `e^{4δ₆}` in `S_𝖥` (the `ℓ¹`-distance from `X'` is at
least that from `X` minus `4a₀`). Its bound `2^{11}N(c₁₅min{α₀, α₁})²` of the action is replaced by `1600(c₁₅min{α₀, α₁})²`
(`actF_bound`), for `c₁₅min{α₀, α₁} ⩽ 1/32`, which the number `a` ensures.
* `actSet_sub_of_far`, `corner_of_far`, `box_function_action`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A set at a positive depth in `Z` lies in `Z`. -/
lemma sub_of_far (S : SeqDom) {Z Y : Set (Tor (ellT S.L S.mT))} {n : ℕ}
    (hfar : ∀ p ∈ Y, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w) : Y ⊆ Z := by
  intro p hp
  by_contra hpZ
  have h := hfar p hp p hpZ
  rw [dist_self] at h
  have := gridSide_pos S S.mM n
  linarith only [h, this]

/-- **The corners of the plaquettes at the base points of `h^{(j)}_z` lie in `Z`** if `X'` lies at a positive depth
in `Z`. -/
lemma corner_of_far (S : SeqDom) {Z : Set (Tor (ellT S.L S.mT))} {n j : ℕ} (z : Site (SequenceAverages.N0 S))
    (hfar : ∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w) :
    ∀ x, hBase S.L j z x ≠ 0 → ∀ μ ν : Fin 4, S.ef x ∈ Z ∧ S.ef (x + unit _ μ) ∈ Z ∧ S.ef (x + unit _ ν) ∈ Z ∧
      S.ef (x + unit _ μ + unit _ ν) ∈ Z := by
  intro x hx μ ν
  have hsub := sub_of_far S hfar
  have h0 : S.ef (x + 0) ∈ actSet S j z :=
    corner_mem_actSet S hx (fun κ => by rw [Pi.zero_apply, Blocks.cd_zero]; omega)
  have hμ : S.ef (x + unit _ μ) ∈ actSet S j z :=
    corner_mem_actSet S hx (fun κ => (cd_unit_le S μ κ).trans (by omega))
  have hν : S.ef (x + unit _ ν) ∈ actSet S j z :=
    corner_mem_actSet S hx (fun κ => (cd_unit_le S ν κ).trans (by omega))
  have hμν : S.ef (x + (unit _ μ + unit _ ν)) ∈ actSet S j z := corner_mem_actSet S hx (cd_unit_add_le S μ ν)
  rw [add_zero] at h0
  rw [← add_assoc] at hμν
  exact ⟨hsub h0, hsub hμ, hsub hν, hsub hμν⟩

open Classical in
/-- **`lem:box-function` for the action** (see the module documentation). -/
theorem box_function_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₁₅ c₂₀ C₂₀ rB : ℝ, 0 < a ∧ 0 < c₁₅ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧ 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      -- (i): holomorphy
      (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ →
        AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B ∧
        ‖actionW (hBase S.L j z) (zoneE c (dataL hG _ B))‖ ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2) ∧
      -- (i): the gauge
      (∀ rZ, rZ ≤ rB → ∀ (C : Config N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → Matˣ)
        (B : LBond (zoneT S Q Z j (hjn.trans hnk)) → Mat) (hs : SmallInGauge Q Z j (hjn.trans hnk) rZ C v B),
          boxF Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) C =
            actionW (hBase S.L j z) (zoneE c (dataL hG _ (liftLie hG B hs.2.1))) ∧
          ∀ g : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, g x ∈ G.carrier) →
            SmallInGauge Q Z j (hjn.trans hnk) rZ (C.gauge g) (fun x => v x * (g x)⁻¹) B ∧
            boxF Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) (C.gauge g) =
              boxF Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) C) ∧
      -- (ii)
      (∀ (S' : SeqDom) (hL : S'.L = (zoneT S Q Z j (hjn.trans hnk)).L)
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
        rZ ≤ rB →
        SmallInGauge Q Z j (hjn.trans hnk) rZ
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) v B →
        boxF Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) =
          actionW (hBase S.L j z)
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U)) ∧
      -- (iii)
      (∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ c₂₀ * min α₀ α₁ →
        ∀ (w : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B w‖ ≤
            (C₂₀ / min α₀ α₁) ^ m * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) (actSet S j z) j (w i₀)) *
            ∏ i, ‖w i‖) ∧
      -- (i) and (iii) under the condition on `M`
      (C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
        (∀ B, ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) (actSet S j z)
            (gridSide S (S.L ^ S.mM) n / 2)) B‖ < 2 * c₂₀ * min α₀ α₁ → ‖B‖ < 2 * (Q.P.C_d * cubeEps S Q / 4) →
          AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B ∧
          ‖actionW (hBase S.L j z) (zoneE c (dataL hG _ B))‖ ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2) ∧
        ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
          ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) (actSet S j z)
            (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤ c₂₀ * min α₀ α₁ → ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 →
          ∀ (w : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
            ‖iteratedFDeriv ℂ m (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B w‖ ≤
              (C₂₀ / min α₀ α₁) ^ m * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
              Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) (actSet S j z) j (w i₀)) *
              ∏ i, ‖w i‖) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hAI⟩ := invReal_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rBa, hrBa, hBAC⟩ := box_action_critical G hG hGc hconn R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  refine ⟨min a₆ (1 / (32 * c₁₅)), c₁₅, c₂₀, C₂₀, min (min r₃ rBa) (P₀.C_d * (P₀.aV1' / P₀.C_d')),
    lt_min ha₆ (by positivity), hc₁₅, hc₂₀, hC₂₀, lt_min (lt_min hr₃ hrBa) (by positivity), ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c z hfarA α₀ α₁ hα₀ hα₁ hα₀a hα₁a
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans (min_le_left _ _)
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans (min_le_left _ _)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hx0 : 0 ≤ c₁₅ * min α₀ α₁ := by positivity
  have hc32 : c₁₅ * min α₀ α₁ ≤ 1 / 32 := by
    have h1 : min α₀ α₁ ≤ 1 / (32 * c₁₅) := (min_le_left _ _).trans (hα₀a.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  have hCQ : 0 < Q.P.C_d * cubeEps S Q := by rw [hCdQ]; positivity
  -- `prop:near-derivatives`(v) for `G_z` on `X'`
  obtain ⟨hv, -, -⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c
  obtain ⟨hlt, -, hAnF, hDerF, hMF⟩ := hv (X' := actSet S j z) hfarA (Sb := 1600 * (c₁₅ * min α₀ α₁) ^ 2)
    hα₀ hα₁ hα₀6 hα₁6 (actF S j z) (fun A hA => ⟨actF_analyticAt S j z A, actF_bound S z hx0 hc32 A hA⟩)
  -- `𝖥̃ = G_z ∘ 𝓗` on the polydisc of the chart
  have hev : ∀ B, ‖B‖ < Q.P.C_d * cubeEps S Q →
      (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) =ᶠ[𝓝 B] fun B' => actF S j z (zoneHK c B') := by
    intro B hB
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hB)] with B' hB'
    show actionW (hBase S.L j z) (zoneE c (dataL hG _ B')) = _
    rw [zoneE_eq c (mem_ball_zero_iff.1 hB')]
    rfl
  have hAn : ∀ B, ‖B‖ < Q.P.C_d * cubeEps S Q → (AnalyticAt ℂ (actF S j z ∘ zoneHK c) B ∧
      ‖actF S j z (zoneHK c B)‖ ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2) →
      AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B ∧
        ‖actionW (hBase S.L j z) (zoneE c (dataL hG _ B))‖ ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2 := by
    intro B hB ⟨h1, h2⟩
    refine ⟨h1.congr (hev B hB).symm, ?_⟩
    rw [show actionW (hBase S.L j z) (zoneE c (dataL hG _ B)) = actF S j z (zoneHK c B) from (hev B hB).self_of_nhds]
    exact h2
  have hDer : ∀ m, ∀ B, ‖B‖ < Q.P.C_d * cubeEps S Q → ∀ w : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) →
      G.lieCSubmodule hG,
      iteratedFDeriv ℂ m (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B w =
        iteratedFDeriv ℂ m (actF S j z ∘ zoneHK c) B w := fun m B hB w => by
    rw [((hev B hB).iteratedFDeriv ℂ m).self_of_nhds]
    rfl
  -- (i): the gauge
  have hinvZ : ∀ rZ, rZ ≤ min (min r₃ rBa) (P₀.C_d * (P₀.aV1' / P₀.C_d')) →
      InvReal Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) := fun rZ hrZ =>
    (hAI S Q hSL hSame hϱ hM hj1 (hjn.trans hnk) hZ c (hBase S.L j z) (corner_of_far S z hfarA)).mono
      (le_min (hrZ.trans ((min_le_left _ _).trans (min_le_left _ _))) (by rw [hCdQ]; exact hrZ.trans (min_le_right _ _)))
  refine ⟨fun B hB => hAn B (hB.trans hlt) (hAnF B hB), fun rZ hrZ C v B hs =>
    ⟨boxF_eq (hinvZ rZ hrZ) hs, fun g hg => ⟨smallInGauge_gauge hs g hg, boxF_gauge (hinvZ rZ hrZ) hs g hg⟩⟩,
    fun S' hL hk hm W₁ U hW₁ hRM₁ hCrit hBounds hLinks hZΩ hSub rZ v B hrZ hs =>
      hBAC S Q hSL hSame hϱ hM hj1 (hjn.trans hnk) hZ c (hBase S.L j z) (corner_of_far S z hfarA) S' hL hk hm W₁ U
        hW₁ hRM₁ hCrit hBounds hLinks hZΩ hSub rZ v B (hrZ.trans (min_le_left _ _ |>.trans (min_le_right _ _))) hs,
    fun m hm1 hm5 B hB w i₀ => ?_, fun hMc => ⟨fun B hBn hB => ?_, fun m hm1 hm5 B hBn hB w i₀ => ?_⟩⟩
  · have hB' : ‖B‖ < Q.P.C_d * cubeEps S Q := by
      have : c₂₀ * min α₀ α₁ < 2 * c₂₀ * min α₀ α₁ := by nlinarith only [hc₂₀, hmn0]
      linarith only [hB, this, hlt]
    rw [hDer m B hB' w]
    exact hDerF m hm1 hm5 B hB w i₀
  · have hB' : ‖B‖ < Q.P.C_d * cubeEps S Q := by linarith only [hB, hCQ]
    exact hAn B hB' ((hMF hMc).1 B hBn hB)
  · have hB' : ‖B‖ < Q.P.C_d * cubeEps S Q := by linarith only [hB, hCQ]
    rw [hDer m B hB' w]
    exact (hMF hMc).2 m hm1 hm5 B hBn hB w i₀

end RetainedSmallField
end CoreLean

end
