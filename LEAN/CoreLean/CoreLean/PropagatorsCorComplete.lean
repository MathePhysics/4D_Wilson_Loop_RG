import CoreLean.PropagatorsCorGaugeTrivialAssembly

/-! The two alternatives of the retained propagator theorem at common parameters. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SequenceOperators SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

-- At exponent zero the mixed coefficient also supplies the separate pointwise bound.
private theorem replace_pointwise_mixed_constant {G : GaugeGroup N} {hG : G.LieInput}
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {A : Form1 N (SequenceAverages.N0 S)} {r β ε B Bβ C₀ Cβ Z Z₀ Zβ : ℝ}
    (h : RetainedPropagatorConclusion hG ΩD U A r β ε B Bβ C₀ Cβ)
    (hZero : RetainedPropagatorConclusion hG ΩD U A r 0 ε B Z Z₀ Zβ) :
    RetainedPropagatorConclusion hG ΩD U A r β ε B Bβ Z₀ Cβ :=
  ⟨h.invertible, h.positive, h.analytic, h.covariant,
    ⟨⟨h.bounds.scalar.pointwise, hZero.bounds.scalar.sourcePointwise, h.bounds.scalar.outputHolder,
        h.bounds.scalar.sourceHolder, h.bounds.scalar.blockL2⟩, h.bounds.projection,
      ⟨h.bounds.vector.pointwise, hZero.bounds.vector.sourcePointwise, h.bounds.vector.outputHolder,
        h.bounds.vector.sourceHolder, h.bounds.vector.blockL2⟩⟩⟩

private lemma sufficiently_large_walk_scale (L m : ℕ) (hL : 3 ≤ L) (hm : 3 ≤ m) :
    10 ≤ L ^ m :=
  (show 10 ≤ 3 ^ 3 by norm_num).trans
    ((Nat.pow_le_pow_left hL 3).trans (Nat.pow_le_pow_right (by omega : 0 < L) hm))

set_option maxHeartbeats 2300000 in
-- Choose all branch constants before applying either alternative.
private theorem retained_propagator_theorem_at_reference (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {c₄ : ℝ} (hc₄ : 0 < c₄) :
    RetainedPropagatorTheorem hG R.L c₄ := by
  classical
  obtain ⟨mG, hmG, aG, rG, CG, haG, hrG, hCG, gβ⟩ :=
    retained_propagators_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mW, aW, rW, CW, haW, _, hrW, _, hCW, _, wβ⟩ :=
    retained_propagators_of_wide_regular R G hGc hG hconn
      (Cn := 1) (a_sf := aG) (δ_base := rG) (B_base := CG) le_rfl haG hrG
  let m := max mG (max mW 3)
  let cap := c₄ / (30 * Real.sqrt N * (R.L : ℝ) ^ 5)
  let a := min aG (min aW (min (1 / (32 * (R.L : ℝ))) cap))
  let r := min rG rW
  let B := max CG CW
  have hL : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hcap : 0 < cap := by
    dsimp only [cap]
    exact div_pos hc₄ (by positivity)
  have ha : 0 < a := lt_min haG (lt_min haW (lt_min (by positivity) hcap))
  have hr : 0 < r := lt_min hrG hrW
  have hB : 0 ≤ B := hCG.trans (le_max_left _ _)
  let Beta := {β : ℝ // 0 ≤ β ∧ β < 1}
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  let zeroβ : Beta := ⟨0, by norm_num⟩
  have gβData (b : Beta) := gβ b b.2.1 b.2.2
  have wβData (b : Beta) := wβ b b.2.1 b.2.2
  choose BGβ hBGβ gε using gβData
  choose BWβ hBWβ wε using wβData
  have gεData (b : Beta) (e : Eps) := gε b e e.2.1 e.2.2
  have wεData (b : Beta) (e : Eps) := wε b e e.2.1 e.2.2
  choose BG₀ BGm hBG₀ hBGm gAlt using gεData
  choose BW₀ BWm hBW₀ hBWm wAlt using wεData
  let mixZero (e : Eps) := max (BG₀ zeroβ e) (BW₀ zeroβ e)
  let mix (e : Eps) (b : Beta) := max (BGm b e) (BWm b e)
  let Bβ (β : ℝ) : ℝ := if hb : 0 ≤ β ∧ β < 1 then max (BGβ ⟨β, hb⟩) (BWβ ⟨β, hb⟩) else 0
  let Bmix (ε β : ℝ) : ℝ :=
    if h : (0 < ε ∧ ε ≤ 1) ∧ (0 ≤ β ∧ β < 1) then
      max (mixZero ⟨ε, h.1⟩) (mix ⟨ε, h.1⟩ ⟨β, h.2⟩)
    else 0
  have betaChoice (b : Beta) : Bβ b = max (BGβ b) (BWβ b) := by
    rcases b with ⟨β, hβ⟩
    simp only [Bβ, dif_pos hβ]
  have mixChoice (b : Beta) (e : Eps) : Bmix e b = max (mixZero e) (mix e b) := by
    rcases b with ⟨β, hβ⟩
    rcases e with ⟨ε, hε⟩
    simp only [Bmix, dif_pos (And.intro hε hβ)]
  refine ⟨mG, m, 21 * R.L, hmG, le_max_left _ _,
    sufficiently_large_walk_scale R.L m R.three_le_L ((le_max_right _ _).trans (le_max_right _ _)),
    le_rfl, a, r, B, ha,
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
    hr, hB, Bβ, Bmix, ?_⟩
  intro β₀ ε hβ₀ hβ₀' hε hε'
  let b : Beta := ⟨β₀, hβ₀, hβ₀'⟩
  let e : Eps := ⟨ε, hε, hε'⟩
  have hβG : BGβ b ≤ Bβ β₀ := by
    change BGβ b ≤ Bβ (b : ℝ)
    rw [betaChoice]
    exact le_max_left _ _
  have hβW : BWβ b ≤ Bβ β₀ := by
    change BWβ b ≤ Bβ (b : ℝ)
    rw [betaChoice]
    exact le_max_right _ _
  have h₀G : BG₀ zeroβ e ≤ Bmix ε 0 := by
    change BG₀ zeroβ e ≤ Bmix (e : ℝ) (zeroβ : ℝ)
    rw [mixChoice]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have h₀W : BW₀ zeroβ e ≤ Bmix ε 0 := by
    change BW₀ zeroβ e ≤ Bmix (e : ℝ) (zeroβ : ℝ)
    rw [mixChoice]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hmG : BGm b e ≤ Bmix ε β₀ := by
    change BGm b e ≤ Bmix (e : ℝ) (b : ℝ)
    rw [mixChoice]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hmW : BWm b e ≤ Bmix ε β₀ := by
    change BWm b e ≤ Bmix (e : ℝ) (b : ℝ)
    rw [mixChoice]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hβB : 0 ≤ Bβ β₀ := (hBGβ b).trans hβG
  have hzero : 0 ≤ Bmix ε 0 := (hBG₀ zeroβ e).trans h₀G
  have hmix : 0 ≤ Bmix ε β₀ := (hBGm b e).trans hmG
  refine ⟨hβB, hzero, hmix, ?_⟩
  intro S hSL hR ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall hAlt
  rcases hAlt with ⟨hmLarge, hTor, hGrid⟩ | ⟨hmSmall, u, hu, rfl⟩
  · have hm' : mW ≤ S.mM := ((le_max_left _ _).trans (le_max_right _ _)).trans hmLarge
    have hSmallW : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aW :=
      hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hRW : 21 * S.L ≤ S.R := by simpa only [hSL] using hR
    have main := wAlt b e S hSL hm' hRW hTor ΩD hGrid hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmallW
    have zero := wAlt zeroβ e S hSL hm' hRW hTor ΩD hGrid hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmallW
    exact (replace_pointwise_mixed_constant main zero).weaken (min_le_right _ _)
      (le_max_right _ _) hβW h₀W hmW hB hβB hzero hmix
  · have hSmallG : α₁ ≤ aG :=
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hα₀)).trans
        (hSmall.trans (min_le_left _ _))
    have main := gAlt b e S hSL hmSmall hR ΩD hWide u hu A α₁ hα₁ hSmallG hAc hA
    have zero := gAlt zeroβ e S hSL hmSmall hR ΩD hWide u hu A α₁ hα₁ hSmallG hAc hA
    exact (replace_pointwise_mixed_constant main zero).weaken (min_le_left _ _)
      (le_max_left _ _) hβG h₀G hmG hB hβB hzero hmix

/-- The retained propagator theorem with one choice of thresholds and
constants for its wide-field and gauge-trivial alternatives. -/
theorem retained_propagator_theorem (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {c₄ : ℝ} (hc₄ : 0 < c₄) :
    RetainedPropagatorTheorem hG L c₄ := by
  classical
  by_cases hex : ∃ R : SeqDom, R.L = L
  · obtain ⟨R, hR⟩ := hex
    rw [← hR]
    exact retained_propagator_theorem_at_reference R G hGc hG hconn hc₄
  · let cap := c₄ / (30 * Real.sqrt N * (L : ℝ) ^ 5)
    let a := min (1 / (32 * (L : ℝ))) cap
    have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
    have hcap : 0 < cap := by dsimp only [cap]; positivity
    refine ⟨2, 3, 21 * L, by norm_num, by norm_num, sufficiently_large_walk_scale L 3 hL le_rfl,
      le_rfl, a, 1, 0, lt_min (by positivity) hcap, min_le_left _ _, min_le_right _ _,
      by norm_num, le_rfl, fun _ => 0, fun _ _ => 0, ?_⟩
    intro β ε hβ hβ' hε hε'
    refine ⟨le_rfl, le_rfl, le_rfl, ?_⟩
    intro S hS
    exact (hex ⟨S, hS⟩).elim

end CoreLean.WalkLocal
