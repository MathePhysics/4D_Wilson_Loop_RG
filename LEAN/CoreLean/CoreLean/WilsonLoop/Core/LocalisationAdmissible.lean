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
`(U, 0, 0, J(U))` needed for the parameter field.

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

/-- At regularity `α` small enough, the quadruple `(U, 0, 0, J(U))` is admissible
on the torus and the configuration is small for the walk expansion (Core
`lem:background-admissible`). Here `S` is the new sequence, possibly reblocked. -/
def LocalisationWalkConstants.AdmitsBackground (W : LocalisationWalkConstants L) (hG : G.LieInput)
    (c : ℝ) : Prop :=
  ∀ {S : SeqDom} {n : ℕ}, IsSeparatedWalkStep L W.w 1 W.P.size.R_sf S n →
    10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ hw : W.w ≤ S.mM,
    let T := walkSeq S n W.w hw (retained_base_cells hw)
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
      (hD : GridDirichlet T hM hR Set.univ)
      (U : Config N (SequenceAverages.N0 S)) {α γ : ℝ},
    0 ≤ α → α ≤ c → RegularField S hG U α → (L : ℝ) ^ 3 * α < γ →
    WalkConfig G T Set.univ W.aw U ∧
    WalkFamilies.Admissible hD (200 * L)
      (QXT (hM := hM) (hR := hR) G W.ccube W.cE (50 * L) γ (1/2)) Set.univ
      (Quad.ofPair U (current (PairConcrete.aC T) hG U))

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
  obtain ⟨c₅, B, m, hc, _, hwalk⟩ :=
    walkConfig_background G hG G.isClosed_mats G.isConnected_carrier R₀
  obtain ⟨w, hw⟩ := pow_unbounded_of_one_lt (6 * R₀.L * (21 * R₀.L) * R₀.L ^ max m' m)
    (show 1 < R₀.L by omega)
  refine ⟨max w m, fun W hW ↦ ?_⟩
  obtain ⟨c, hc₀, hsmall⟩ := exists_background_cutoff W m' hc hc' B B'
  refine ⟨c, hc₀, ?_⟩
  intro S n hS h10 hmw T hM hR hD U α γ hα ha hreg hγ
  have hSL := hS.L_eq
  have hsz : (20 + 2 * (200 * R₀.L)) * S.L * S.L ^ W.w ≤ S.L ^ S.mM := by
    rw [hSL]
    exact hS.walkBlock_le
  have h126 : ∀ m₀ ≤ max m' m, 6 * S.L * (21 * S.L) * S.L ^ m₀ ≤ S.L ^ W.w := fun m₀ hm₀ ↦ by
    rw [hSL]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right R₀.Lpos hm₀)).trans
      (hw.le.trans (Nat.pow_le_pow_right R₀.Lpos (le_trans (le_max_left _ _) hW)))
  have hRM : 6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ W.w ≤
      ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h₁ : 6 * S.L * (21 * S.L) ≤ T.R := by
      have hs : 27 * ((20 + 2 * (200 * R₀.L)) * R₀.L) ≤ T.R :=
        hS.walkBlock_le_walkR hmw (retained_base_cells hmw)
      rw [hSL]
      exact le_trans (by nlinarith) hs
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ W.w) h₁
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hsmall α hα ha
  have hsupp := isWalkSupport_univ S n W.w (200 * R₀.L) Set.univ
  have hbd := RetainedSmallField.regularField_baseBounds S U hα hreg
  refine ⟨hwalk S n hSL W.w (200 * R₀.L) hmw (retained_base_cells hmw)
    ((le_max_right _ _).trans hW) (h126 m (le_max_right _ _)) hRM Set.univ Set.univ hsupp U α
    W.aw hα hreg.1 hbd ?_ ?_, ?_⟩
  · rw [hSL]; exact h₃
  · rw [hSL]; exact h₄
  -- the torus of the walk sequence is that of `S`, as a wide domain
  have : Fact (S.IsWide (Set.univ : Set (Tor (ellT T.L T.mT)))) := ⟨Or.inl rfl⟩
  exact (hadm S n hSL hS.lt_k h10 W.w (200 * R₀.L) hmw hsz (h126 m' (le_max_left _ _))
    (retained_base_cells hmw) hM hR hD W.ccube W.cE W.cE W.cE γ (1/2) (50 * R₀.L) le_rfl le_rfl
    W.cE_le Set.univ hsupp U α hα hreg.1 hbd
    (by rw [hSL]; exact h₁) (by rw [hSL]; exact h₂) (by rw [hSL]; exact hγ)).2

end CoreLean.WilsonLoop
