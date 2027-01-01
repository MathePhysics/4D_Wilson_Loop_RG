module

public import CoreLean.BGA4
public import CoreLean.BGA7
public import CoreLean.RegularLayers
public import CoreLean.WalkIsWide
public import CoreLean.RetainedUnitLatticeStageC
public import CoreLean.WilsonLoop.Core.LocalisationFamilies

/-!
# Admissibility of the background for the parameter field

## Main definitions

`LocalisationWalkConstants.AdmitsBackground` gives the smallness and admissibility of
`(U, 0, 0, J(U))` needed for the parameter field, for walks with a wide Dirichlet domain and a
configuration which is regular on the sites that they read.

## Main statements

`exists_admitsBackground` gives a common regularity threshold once the walk
exponent is large enough and the walk constants have been fixed.

## Implementation notes

The thresholds for the cover boxes and for the configurations of the walks give a
common lower bound for the walk exponent. After choosing the walk numbers we can
choose a regularity threshold uniform over the sequences, orders and backgrounds.
The size of the second entry is bounded separately, since its allowed radius
decreases with `κ₁`.

## References

* Core `lem:background-admissible`, `eq:background-admissible`, `prop:parameter-field`.
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkLocal WalkFamilies RetainedUnit RetainedGauge WalkBridge

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The background is admissible for the walks** (Core `lem:background-admissible`): at regularity
`α` small enough, the quadruple `(U, 0, 0, J(U))` is admissible and the configuration is a regular
gauge field for the walk expansion.  The walks have a wide Dirichlet domain `Ω_D`, and the configuration is regular
on a set `W_p` which contains the sites that they read (`WalkFamilies.IsWalkSupport`).  The order
satisfies `n ≤ k`; of the conditions on a step (`IsWalkStep`) only those on the sizes are asked.
For a step on the torus see `AdmitsBackground.univ`. -/
def LocalisationWalkConstants.AdmitsBackground (W : LocalisationWalkConstants L) (hG : G.LieInput)
    (c : ℝ) : Prop :=
  ∀ {S : SeqDom} {n : ℕ}, S.L = L → n ≤ S.k → 27 ≤ S.R →
    (20 + 2 * (200 * L)) * L * L ^ W.w ≤ L ^ S.mM →
    10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ hw : W.w ≤ S.mM,
    let T := walkSeq S n W.w hw (retained_base_cells hw)
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT S.L S.mT))}
      (hD : GridDirichlet T hM hR ΩD), S.IsWide ΩD →
    ∀ {Wp : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n W.w (200 * L) ΩD Wp →
    ∀ (U : Config N (SequenceAverages.N0 S)) {α γ : ℝ},
    0 ≤ α → α ≤ c → LatticeKappa.IsGField G U → RetainedBaseFieldBounds (S := S) hG Wp U α →
    (L : ℝ) ^ 3 * α < γ →
    IsWalkGaugeField G T ΩD W.aw U ∧
    WalkFamilies.Admissible hD (200 * L)
      (QXT (hM := hM) (hR := hR) G W.ccube W.cE (50 * L) γ (1/2)) Set.univ
      (Quad.ofPair U (current (PairConcrete.aC T) hG U))

omit [NeZero N] in
/-- **The background is admissible on the torus**, if it is regular there. -/
theorem LocalisationWalkConstants.AdmitsBackground.univ {W : LocalisationWalkConstants L}
    {hG : G.LieInput} {c : ℝ} (h : W.AdmitsBackground hG c) {S : SeqDom} {n : ℕ}
    (hS : IsWalkStep L W.w 1 W.P.size.R_sf S n) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hw : W.w ≤ S.mM) :
    let T := walkSeq S n W.w hw (retained_base_cells hw)
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) (hD : GridDirichlet T hM hR Set.univ)
      (U : Config N (SequenceAverages.N0 S)) {α γ : ℝ},
    0 ≤ α → α ≤ c → RegularField S hG U α → (L : ℝ) ^ 3 * α < γ →
    IsWalkGaugeField G T Set.univ W.aw U ∧
    WalkFamilies.Admissible hD (200 * L)
      (QXT (hM := hM) (hR := hR) G W.ccube W.cE (50 * L) γ (1/2)) Set.univ
      (Quad.ofPair U (current (PairConcrete.aC T) hG U)) :=
  fun hM hR hD U _ _ hα ha hreg hγ ↦ h hS.L_eq hS.lt_k.le hS.le_R hS.walkBlock_le h10 hw hM hR hD
    (Or.inl rfl) (isWalkSupport_univ S n W.w (200 * L) Set.univ) U hα ha hreg.1
    (RetainedSmallField.regularField_baseBounds S U hα hreg) hγ

/-- The box bounds and both smallness requirements of Core `eq:background-admissible`
hold for sufficiently small regularity, with the walk exponent fixed. -/
private theorem exists_background_cutoff (W : LocalisationWalkConstants L) (m : ℕ)
    {c₅ c₅' : ℝ} (hc : 0 < c₅) (hc' : 0 < c₅') (B B' : ℝ) :
    let Mstar := (2 * (200 * L : ℕ) + 20 : ℝ) * L * (L : ℝ) ^ W.w + 2 * (L : ℝ) ^ m
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 ≤ α → α ≤ c →
      Mstar * ((L : ℝ) ^ 3 * α) ≤ c₅' ∧
      2 * (L : ℝ) ^ 2 * B' * Mstar * ((L : ℝ) ^ 3 * α) < W.cE ∧
      20 * (L : ℝ) * (L : ℝ) ^ W.w * ((L : ℝ) ^ 3 * α) ≤ c₅ ∧
      (L : ℝ) ^ W.w * (B * ((L : ℝ) ^ 3 * α)) ≤ W.aw := by
  intro Mstar
  have h : ∀ᶠ α : ℝ in 𝓝 0,
      Mstar * ((L : ℝ) ^ 3 * α) < c₅' ∧
      2 * (L : ℝ) ^ 2 * B' * Mstar * ((L : ℝ) ^ 3 * α) < W.cE ∧
      20 * (L : ℝ) * (L : ℝ) ^ W.w * ((L : ℝ) ^ 3 * α) < c₅ ∧
      (L : ℝ) ^ W.w * (B * ((L : ℝ) ^ 3 * α)) < W.aw := by
    simp only [eventually_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const <;>
      simp [hc, hc', W.cE_pos, W.aw_pos]
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d / 2, by positivity, fun α hα ha ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hd' (y := α) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hα]
    linarith)
  exact ⟨h₁.le, h₂, h₃.le, h₄.le⟩

/-- Choose the walk exponent above the two cutoffs for Core `lem:background-admissible`.
The constants of the walks, in particular `c_E` and `a_w`, are fixed before the
threshold on `α` is chosen. -/
theorem exists_admitsBackground [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ W : LocalisationWalkConstants R₀.L, w₀ ≤ W.w →
      ∃ c : ℝ, 0 < c ∧ W.AdmitsBackground hG c := by
  obtain ⟨c₅', B', m', hc', _, hadm⟩ :=
    background_admissible G hG G.isClosed_mats G.isConnected_carrier R₀ hL
  obtain ⟨c₅, B, m, hc, hB, hwalk⟩ :=
    regWide_background G hG G.isClosed_mats G.isConnected_carrier R₀
  obtain ⟨w, hw⟩ := pow_unbounded_of_one_lt (6 * R₀.L * (21 * R₀.L) * R₀.L ^ max m' m)
    (show 1 < R₀.L by omega)
  refine ⟨max w m, fun W hW ↦ ?_⟩
  obtain ⟨c, hc₀, hsmall⟩ := exists_background_cutoff W m' hc hc' B B'
  refine ⟨c, hc₀, ?_⟩
  intro S n hSL hnk hR27 hsz₀ h10 hmw T hM hR ΩD hD hWide Wp hsupp U α γ hα ha hU hbd hγ
  have hsz : (20 + 2 * (200 * R₀.L)) * S.L * S.L ^ W.w ≤ S.L ^ S.mM := by
    rw [hSL]
    exact hsz₀
  have h126 : ∀ m₀ ≤ max m' m, 6 * S.L * (21 * S.L) * S.L ^ m₀ ≤ S.L ^ W.w := fun m₀ hm₀ ↦ by
    rw [hSL]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right R₀.Lpos hm₀)).trans
      (hw.le.trans (Nat.pow_le_pow_right R₀.Lpos (le_trans (le_max_left _ _) hW)))
  have hRM : 6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ W.w ≤
      ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h₁ : 6 * S.L * (21 * S.L) ≤ T.R := by
      have hs : 27 * ((20 + 2 * (200 * R₀.L)) * R₀.L) ≤ T.R := by
        change _ ≤ S.R * S.L ^ (S.mM - W.w)
        rw [hSL]
        refine Nat.mul_le_mul hR27 (Nat.le_of_mul_le_mul_right ?_ (pow_pos R₀.Lpos W.w))
        rwa [← pow_add, Nat.sub_add_cancel hmw]
      rw [hSL]
      exact le_trans (by nlinarith) hs
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ W.w) h₁
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hsmall α hα ha
  have : Fact (S.IsWide ΩD) := ⟨hWide⟩
  refine ⟨⟨hU, B * ((S.L : ℝ) ^ 3 * α), by positivity, hwalk S n hSL W.w (200 * R₀.L) hmw (retained_base_cells hmw)
    ((le_max_right _ _).trans hW) (h126 m (le_max_right _ _)) hRM ΩD Wp hsupp U α hα hU hbd ?_, ?_⟩, ?_⟩
  · rw [hSL]; exact h₃
  · change (S.L : ℝ) ^ W.w * (B * ((S.L : ℝ) ^ 3 * α)) ≤ W.aw
    rw [hSL]; exact h₄
  exact (hadm S n hSL hnk h10 W.w (200 * R₀.L) hmw hsz (h126 m' (le_max_left _ _))
    (retained_base_cells hmw) hM hR hD W.ccube W.cE W.cE W.cE γ (1/2) (50 * R₀.L) le_rfl le_rfl
    W.cE_le Wp hsupp U α hα hU hbd
    (by rw [hSL]; exact h₁) (by rw [hSL]; exact h₂) (by rw [hSL]; exact hγ)).2

end CoreLean.WilsonLoop
