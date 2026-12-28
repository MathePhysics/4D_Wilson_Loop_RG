module

public import CoreLean.P3B14b
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `prop:space-stability`(ii), SS6e: the units of the minimal sequence of `Z` far from `Zᶜ`

Proof of (ii), "The crude bound on the disc": "The corners of `p`, of `b`, and of the plaquettes of `st(b)` are at a
distance of at least `2Ma_{m−1} − a₀ ≥ M_ca_m` from the complement of `Z` [...] so the corners lie in `Ω_{m−3}(Z)` [...]
in layers whose units are at least `a' ≔ L^{−3}a_m`." With the depths of `minimalDomain_deep` and `minDepth_bound`
(`M ≥ 2(27 + L)M_c`), a point at a distance of at least `Ma_{m−1}` from `Zᶜ` lies in `Ω_m(Z)` itself, so its unit in the
minimal sequence of `Z` of the order `m` is at least `a_m` (`minimal_unit_ge`); the bound with `a_m` in place of `a'`
improves the constants of `eq:stability-crude` by the factors `L⁶` and `L⁹`. A point of `Z^{∼−1}` (the operation of
`π_{m−1}`) is at such a distance (`tildeNeg_far`).
* `minimal_unit_ge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A point at a distance of at least `Ma_{m−1}` from `Zᶜ` has the unit `≥ a_m`** in the minimal sequence of `Z` of
the order `m`. -/
theorem minimal_unit_ge {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ S.k)
    {Z : Set (Tor (ellT S.L S.mT))} (y : Site (SequenceAverages.N0 S))
    (hfar : ∀ w ∉ Z, gridSide S (S.L ^ S.mM) (m - 1) ≤ dist (S.ef y) w) :
    sp S.L S.k m ≤ vectorBlockSpacing (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) y := by
  have hb := minDepth_bound S (m₁ := Q.P.m₁) (mc := Q.mc) (mM := S.mM) (n := m - 1) Q.m₁_le hM (i := m) hm1
    (by omega)
  have hg := gridSide_pos S Q.mc m
  have hdeep := minimalDomain_deep S Q.P.m₁ Q.mc Z m hm1 (S.ef y) fun w hw => by
    have := hfar w hw
    linarith only [this, hb, hg]
  have hΩ : (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω m = minimalDomain S Q.P.m₁ Q.mc Z m :=
    minimalSeq_Ω hmk Q.mc_le le_rfl
  have hmem : y ∈ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).toDomSeq.Ω m := by
    show S.ef y ∈ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω m
    rw [hΩ]; exact hdeep
  have hsc := ((derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).toDomSeq.mem_iff y m).1 hmem
  unfold vectorBlockSpacing sp
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hpow : (S.L : ℝ) ^ m ≤ (S.L : ℝ) ^
      (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).toDomSeq.sc y := pow_le_pow_right₀ hL hsc
  have ha := (a0_pos S).le
  change (S.L : ℝ) ^ m * eta S.L S.k ≤ eta S.L S.k * (S.L : ℝ) ^ _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hpow (eta_pos S.Lpos).le

end RetainedSmallField
end CoreLean

end
