module

public import CoreLean.NearActionV
public import CoreLean.NearDerivIIIOrbit

@[expose] public section

/-! # The invariance of the action terms

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`(a): "`W_j(log V^g)` and a transform of `W_j(log V)` by a
gauge transformation with values in `G` are both minimal for the data `V^g` … and so are in one orbit of `𝒢_𝐁`; each term
of `eq:near-function` is therefore invariant, … the action terms by Lemma `lem:action`(ii)".

For real data `B₁`, `B₂` related by a real gauge transformation, the configurations `e^{ia₀𝓗(B_i)}` agree on the bonds of
`Z` up to a gauge transformation `w` (`zone_real_orbit`); if the plaquettes `p_{μν}(x)` with `h_z(x) ≠ 0` have their
corners in `Z`, their holonomies agree up to conjugation (`plaq_eq_of_bonds`), and `A(h_z, ·)` takes the same value
(`actionW_eq_of_plaq`, `actionW_gauge`): `action_real_invariance`.
* `plaq_eq_of_bonds`, `actionW_eq_of_plaq`, `action_real_invariance`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- Plaquettes with the same four bonds are equal. -/
lemma plaq_eq_of_bonds {m : ℕ} [NeZero m] (U V : Config N m) (μ ν : Fin 4) (x : Site m)
    (h1 : V μ x = U μ x) (h2 : V ν (x + unit m μ) = U ν (x + unit m μ)) (h3 : V μ (x + unit m ν) = U μ (x + unit m ν))
    (h4 : V ν x = U ν x) : plaq V μ ν x = plaq U μ ν x := by
  rw [plaq_eq, plaq_eq, h1, h2, h3, h4]

omit [NeZero N] in
/-- `A(h, ·)` depends only on the plaquettes at the sites with `h ≠ 0`. -/
lemma actionW_eq_of_plaq {m : ℕ} [NeZero m] (h : Site m → ℝ) (U V : Config N m)
    (hp : ∀ x, h x ≠ 0 → ∀ μ ν, plaq V μ ν x = plaq U μ ν x) : actionW h V = actionW h U := by
  unfold actionW
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases hx : h x = 0
  · simp [hx]
  · unfold actionTerm; rw [hp x hx μ ν]

open Classical in
/-- **The action terms are invariant under the real gauge transformations** (see the module documentation). -/
theorem action_real_invariance (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j hj) (h : Site (SequenceAverages.N0 S) → ℝ),
      (∀ x, h x ≠ 0 → ∀ μ ν : Fin 4, S.ef x ∈ Z ∧ S.ef (x + unit _ μ) ∈ Z ∧ S.ef (x + unit _ ν) ∈ Z ∧
        S.ef (x + unit _ μ + unit _ ν) ∈ Z) →
    ∀ (B₁ B₂ : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG),
      (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) → ‖B₁‖ ≤ r₃ → ‖B₂‖ ≤ r₃ →
      ‖B₁‖ < Q.P.C_d * cubeEps S Q → ‖B₂‖ < Q.P.C_d * cubeEps S Q →
    ∀ g : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, g x ∈ G.carrier) →
      gaugeLayerData (zoneT S Q Z j hj) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) (dataL hG _ B₁)) g =
        retainedBackgroundMovedData (zoneV0 S Q Z j hj) (dataL hG _ B₂) →
      actionW h (zoneE c (dataL hG _ B₂)) = actionW h (zoneE c (dataL hG _ B₁)) := by
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_real_orbit G hG hGc hconn R₀ P₀ hP₀
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c h hcorner B₁ B₂ hB₁ hB₂ hB₁r hB₂r hB₁c hB₂c g hg hrel
  obtain ⟨w, -, hW⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj hZ c (dataL hG _ B₁) (dataL hG _ B₂) hB₁ hB₂
    (by rw [norm_dataL]; exact hB₁r) (by rw [norm_dataL]; exact hB₂r) (by rw [norm_dataL]; exact hB₁c)
    (by rw [norm_dataL]; exact hB₂c) g hg hrel
  have hYW : ∀ b ∈ supportBondSet S (S.ef ⁻¹' Z), zoneE c (dataL hG _ B₂) b.1 b.2 =
      ((zoneE c (dataL hG _ B₁)).gauge w) b.1 b.2 := fun b hb => by
    have h := congrFun hW ⟨b, hb⟩
    have hv : supportedConfigValue (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c (dataL hG _ B₁) : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
          b.1 b.2 = zoneE c (dataL hG _ B₁) b.1 b.2 := by
      unfold supportedConfigValue
      exact dite_eq_left_of_eq_true (eq_true hb)
    exact h.trans (congrArg (fun M => w b.2 * M * (w (b.2 + unit (SequenceAverages.N0 S) b.1))⁻¹) hv)
  refine (actionW_eq_of_plaq h ((zoneE c (dataL hG _ B₁)).gauge w) (zoneE c (dataL hG _ B₂))
    fun x hx μ ν => ?_).trans (actionW_gauge h _ w)
  obtain ⟨c1, c2, c3, c4⟩ := hcorner x hx μ ν
  have c4' : S.ef (x + unit _ ν + unit _ μ) ∈ Z := by rw [add_right_comm]; exact c4
  exact plaq_eq_of_bonds _ _ μ ν x (hYW (μ, x) ⟨c1, c2⟩) (hYW (ν, x + unit _ μ) ⟨c2, c4⟩)
    (hYW (μ, x + unit _ ν) ⟨c3, c4'⟩) (hYW (ν, x) ⟨c1, c3⟩)

end RetainedSmallField
end CoreLean

end
