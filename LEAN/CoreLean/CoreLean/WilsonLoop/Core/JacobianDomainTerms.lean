import CoreLean.DT4b
import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm
import CoreLean.WilsonLoop.Core.JacobianLevelLocality
import CoreLean.WilsonLoop.Core.JacobianLevelPassage
import CoreLean.WilsonLoop.Core.LevelCubeSystem
import CoreLean.WilsonLoop.Core.LocDomainGrid
import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge

/-!
# The Jacobian terms on upstream's pairs of a domain — `lem:pair-terms` for `𝖹`

The family of order zero of a step is `𝐄_0 = (𝖤^d + 𝖹)/N_X` (Supplement
`S-lem:zero-order-family`), with the Jacobian terms `𝖹(X; ·)` of Core `eq:jacobian-polymer` and
`lem:pair-terms` (`Continuum Limit Drafts/BALABAN_CORE.tex`).  Our `𝖹(X; q)`
(`CubeSystem.jacobianPairTerm`) is a function of the pairs on the sites of a union `X` of cubes of
`π_{n+1}`; upstream's families of regular terms (`RetainedSmallField.RegularTerms`,
`LocalRegularTerms`) are functions of upstream's pairs on the sets `X'` of the continuum torus.
This file reads `𝖹` as a family of terms of upstream (`CubeSystem.jacobianDomainTerm`): on a
domain `X'` of `𝐃_{n+1}` it is `𝖹` of the cubes of `X'` (`DomainSeq.domainCubes`) at the pair read
on the bonds of the cubes (`pairOnEquiv`), and `0` on the other sets.  It proves for it the
clauses of `def:regular-terms` which `lem:pair-terms`(i), (ii) give for `𝖹`: the bound, the gauge
invariance, the independence of the second entry, and the holomorphy in the forms of the
representatives at a fixed real part, the pairs of upstream's `𝔘^c_{n+1}(X'; α₀, α₁)` having
representatives of ours (`exists_isPairSpaceConfigRep_of_mem_pairSpace`).

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.jacobianDomainTerm`: `𝖹(X'; q)` as a family of terms of
  upstream.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelJacobianTerms`: the family on the level `j + 1`
  of a torus of the chain.

## Main statements

* `CoreLean.WilsonLoop.pairOnEquiv_symm_gaugePair`: upstream's gauge transform of a pair is ours.
* `CoreLean.WilsonLoop.CubeSystem.norm_jacobianDomainTerm_le_mul_exp`: the bound
  `|𝖹(X')| ≤ 22 d (M + 1)⁴ e^{15 κ} e^{-κ d_{n+1}(X')}` (`lem:pair-terms`(ii), with `𝖹 = 0` unless
  `d_{n+1}(X') ≤ 15`).
* `CoreLean.WilsonLoop.CubeSystem.jacobianDomainTerm_gaugePair`: the gauge invariance.
* `CoreLean.WilsonLoop.CubeSystem.jacobianDomainTerm_eq_of_fst_eq`: `𝖹` does not read the second
  entry.
* `CoreLean.WilsonLoop.CubeSystem.exists_differentiableOn_jacobianDomainTerm`: the holomorphy at a
  fixed real part (`lem:pair-terms`(i)) at the pairs of upstream's `𝔘^c_{n+1}(X'; α₀, α₁)`.
* `CoreLean.WilsonLoop.CubeSystem.holomorphicOnPairs_jacobianDomainTerm` (sorried): the holomorphy
  of upstream's `def:regular-terms`(i) (`HolomorphicOnPairs`).

## Implementation notes

* `CubeGrid.linSize_coarsen` belongs in `Core/LocDomainGrid.lean`, next to
  `CubeGrid.linSize_eq_sum_size`; it is here because `CubeGrid.coarsen` is in
  `Core/StraightAverages.lean`, which `LocDomainGrid` does not import.
* `𝖹` reads the configuration of the pair only; so it does not depend on the second entry at
  all, which is stronger than upstream's clause (vii).
* The holomorphy of the Core is on an open subset of the manifold of pairs containing the space
  (sec:terms, upstream's `HolomorphicOnPairs`).  Its proof in the Core (`lem:pair-terms`(ii), "the
  holomorphy") moves the form `A'` of a representative at a fixed real part, and uses that the
  inequalities `eq:space-admissible` are strict, so that they still hold for larger constants; the
  statement here carries that strict inequality as its hypothesis.

## References

* Core `lem:pair-terms`(i), (ii), `eq:jacobian-polymer`, `eq:pair-terms-bounds`,
  `def:pair-space`, `eq:space-admissible`, `def:regular-terms`(i)–(iii), (vii), sec:terms;
  Supplement `S-lem:zero-order-family`.
-/

open Set Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SupportCont GaugeGroup RetainedSmallField

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The configuration of a representative -/

/-- **The configuration of a representative is the moved real part** on the bonds of `X`:
`𝐔 = e^{i a₀ A'} U` (`IsPairSpaceConfigRep.eq`) is `AverageHolo.moveC` of the real part continued
by `1`, with the form `a₀ A'`.

This belongs in `Core/PairSpace.lean`, next to `IsPairSpaceConfigRep`; it is here because that
module has 78 downstream modules. -/
theorem IsPairSpaceConfigRep.eqOnBondsIn_moveC {C : CubeSystem} {G : GaugeGroup N} {Br : ℝ}
    {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') :
    EqOnBondsIn X q.toConfig
      (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A')) := by
  rintro ⟨μ, x⟩ hb
  rw [PairOn.toConfig_of_mem q hb, h.eq, AverageHolo.moveC, GField.toConfig_apply,
    SupportField.extend_of_mem 1 U hb, Pi.smul_apply, Pi.smul_apply, smul_smul]

/-! ### Upstream's gauge transformations of the pairs -/

section Gauge

variable [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
  {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))

/-- **Upstream's gauge transform of a pair is ours** (`def:regular-terms`(ii)): the pair on the
bonds of `X` of `(𝐔^w, Ad_w 𝐉)` is the transform of the pair of `(𝐔, 𝐉)` by `w` read along `h`. -/
theorem pairOnEquiv_symm_gaugePair (w : Site (SequenceAverages.N0 S') → GLN)
    (q : RetainedSmallField.PairOn (N := N) S' X') :
    (pairOnEquiv hX).symm (gaugePair S' w q) =
      ((pairOnEquiv hX).symm q).gauge fun x ↦ w (x.cast h) := by
  ext ⟨⟨μ, x⟩, hb⟩ : 2
  · rw [pairOnEquiv_symm_U, PairOn.gauge_U, pairOnEquiv_symm_U]
    change (pairConfig S' q).gauge w μ (x.cast h) = _
    rw [Config.gauge, Site.cast_add_unit, pairConfig, supportedConfigValue_apply_cast hX,
      dite_eq_left hb]
  · rw [pairOnEquiv_symm_J, PairOn.gauge_J, pairOnEquiv_symm_J]
    change Ad (w (x.cast h)) (formValue S' X' q.2 μ (x.cast h)) = _
    rw [formValue_apply_cast hX, dite_eq_left hb]

end Gauge

/-! ### The linear size of the cubes read on a coarser lattice -/

/-- **The linear size of a union of cubes does not change when the grid is read on a coarser
lattice** (`CubeGrid.coarsen`): it depends on the number of cubes per direction only
(`CubeGrid.linSize_eq_sum_size`, `size_indep_side`). -/
theorem CubeGrid.linSize_coarsen {p : ℕ} [NeZero n] [NeZero p] (g : CubeGrid n) (t s : ℕ)
    (ht : 0 < t) (hn : n = t * p) (hs : g.side = t * s) (X : Finset g.Idx) :
    (g.coarsen t s ht hn hs).linSize X = g.linSize X := by
  refine (CubeGrid.linSize_eq_sum_size (g.coarsen t s ht hn hs) X).trans ?_
  rw [CubeGrid.linSize_eq_sum_size g X]
  exact Finset.sum_congr rfl fun Y _ ↦
    size_indep_side (by exact_mod_cast CubeGrid.side_pos _) (by exact_mod_cast g.side_pos) Y

/-- The linear size of a union of cubes of `π_{n+1}` read on `T^{(n)}` (`levelGrid`) is its
linear size in `π_{n+1}`. -/
theorem CubeSystem.linSize_levelGrid {C : CubeSystem} (hn : n + 1 ≤ C.k)
    (X : Finset (C.pi (n + 1) hn).Idx) :
    (C.levelGrid n hn).linSize X = (C.pi (n + 1) hn).linSize X :=
  CubeGrid.linSize_coarsen _ _ _ _ _ _ X

/-! ### The Jacobian terms as a family of terms of upstream -/

namespace CubeSystem

variable {G : GaugeGroup N} (C : CubeSystem) {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq C.toScales C.eM he R) (hG : G.LieInput) (r : ℝ) (hn : n + 1 ≤ C.k)

variable {C D hn} {X' : Set (Tor (ellT C.L C.mT))}

/-- **The fine sites of a domain are the transported sites of its cubes**
(`DomainSeq.domainCubes`): the equality of sets of `pairOnEquiv` for a domain `X'` of `𝐃_{n+1}`
and its cubes in `π_{n+1}`. -/
theorem fineSet_eq_cast_unionSites_domainCubes (h : IsLocDomain D.toSeqDom (n + 1) X') :
    fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 ''
      ((C.pi (n + 1) hn).unionSites (D.domainCubes hn X') : Set (Site C.size)) :=
  (congrArg (fineSet D.toSeqDom) (D.toTorus_unionSites_domainCubes hn h).symm).trans
    (D.ef_preimage_toTorus _)

variable (C D hn)

open Classical in
/-- **The Jacobian terms `𝖹(X'; q)` as a family of terms of upstream** (Core
`eq:jacobian-polymer`, `lem:pair-terms`(ii)): on a domain `X'` of `𝐃_{n+1}` of `D`, the term
`𝖹(X; ·)` of the cubes `X` of `X'` (`jacobianPairTerm`, `DomainSeq.domainCubes`) at the pair `q`
read on the bonds of the cubes (`pairOnEquiv`); `0` on the other sets.  It does not depend on the
point `z`: the family of order zero divides it by the number `N_X` of the points of `T^{(n+1)}` in
`X'`. -/
def jacobianDomainTerm : TermFamily (N := N) D.toSeqDom := fun X' q _ ↦
  if h : IsLocDomain D.toSeqDom (n + 1) X' then
    C.jacobianPairTerm hG r n hn (D.domainCubes hn X')
      ((pairOnEquiv (fineSet_eq_cast_unionSites_domainCubes h)).symm q)
  else 0

variable {C D hG r hn}

/-- On a domain, the term is `𝖹` of its cubes at the pair read on their bonds. -/
theorem jacobianDomainTerm_of_isLocDomain (h : IsLocDomain D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' q z =
      C.jacobianPairTerm hG r n hn (D.domainCubes hn X')
        ((pairOnEquiv (fineSet_eq_cast_unionSites_domainCubes h)).symm q) :=
  dite_eq_left h

/-- Off the domains, the term is `0`. -/
@[simp]
theorem jacobianDomainTerm_of_not_isLocDomain (h : ¬IsLocDomain D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' q z = 0 :=
  dite_eq_right h

/-- The term of a pair read along two descriptions of the same cubes. -/
theorem jacobianPairTerm_pairOnEquiv_congr {F F' : Finset (C.pi (n + 1) hn).Idx} (hF : F = F')
    (hX : fineSet D.toSeqDom X' =
      Site.cast D.size_eq_N0 '' ((C.pi (n + 1) hn).unionSites F : Set (Site C.size)))
    (hX' : fineSet D.toSeqDom X' =
      Site.cast D.size_eq_N0 '' ((C.pi (n + 1) hn).unionSites F' : Set (Site C.size)))
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') :
    C.jacobianPairTerm hG r n hn F ((pairOnEquiv hX).symm q) =
      C.jacobianPairTerm hG r n hn F' ((pairOnEquiv hX').symm q) := by
  subst hF
  rfl

/-- **The term of the union of the cubes of `F`** is `𝖹(F)` at the pair read on the bonds of `F`,
for `F` empty or connected. -/
theorem jacobianDomainTerm_toTorus_unionSites {F : Finset (C.pi (n + 1) hn).Idx}
    (hF : F = ∅ ∨ Cubes.IsConn F)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom
      (C.toTorus ((C.pi (n + 1) hn).unionSites F)))
    (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn _ q z =
      C.jacobianPairTerm hG r n hn F ((pairOnEquiv (D.ef_preimage_toTorus _)).symm q) := by
  have h : IsLocDomain D.toSeqDom (n + 1) (C.toTorus ((C.pi (n + 1) hn).unionSites F)) :=
    (D.isLocDomain_iff hn).2 ⟨F, hF, rfl⟩
  exact (jacobianDomainTerm_of_isLocDomain h q z).trans
    (jacobianPairTerm_pairOnEquiv_congr (D.domainCubes_toTorus_unionSites hn F) _ _ q)

/-- **The bound `|𝖹(X')| ≤ 22 d (M + 1)⁴`** (Core `lem:pair-terms`(ii), `eq:pair-terms-bounds`),
at every pair. -/
theorem norm_jacobianDomainTerm_le (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X')
    (z : Tor (ellT C.L C.mT)) :
    ‖C.jacobianDomainTerm D hG r hn X' q z‖ ≤
      22 * Module.finrank ℝ (LieSpace hG) * (C.M + 1) ^ 4 := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [jacobianDomainTerm_of_isLocDomain h]
    exact norm_jacobianPairTerm_le hG _
  · rw [jacobianDomainTerm_of_not_isLocDomain h, norm_zero]
    positivity

/-- **`𝖹(X') = 0` unless `d_{n+1}(X') ≤ 15`** (Core `lem:pair-terms`(ii)). -/
theorem jacobianDomainTerm_eq_zero_of_lt (h15 : 15 < linearSize D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' q z = 0 := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [jacobianDomainTerm_of_isLocDomain h]
    refine jacobianPairTerm_eq_zero_of_lt hG ?_ _
    exact (h15.trans_eq (D.linearSize_eq_linSize_domainCubes hn h)).trans_eq
      (linSize_levelGrid hn _).symm
  · exact jacobianDomainTerm_of_not_isLocDomain h q z

/-- **The bound of the regular terms** (Core `def:regular-terms`(iii), from `lem:pair-terms`(ii)):
`|𝖹(X')| ≤ 22 d (M + 1)⁴ e^{15 κ} e^{-κ d_{n+1}(X')}` for `κ ≥ 0`, since `𝖹(X') = 0` unless
`d_{n+1}(X') ≤ 15`. -/
theorem norm_jacobianDomainTerm_le_mul_exp {κ : ℝ} (hκ : 0 ≤ κ)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    ‖C.jacobianDomainTerm D hG r hn X' q z‖ ≤
      22 * Module.finrank ℝ (LieSpace hG) * (C.M + 1) ^ 4 * Real.exp (15 * κ) *
        Real.exp (-κ * linearSize D.toSeqDom (n + 1) X') := by
  rcases lt_or_ge 15 (linearSize D.toSeqDom (n + 1) X') with h15 | h15
  · rw [jacobianDomainTerm_eq_zero_of_lt h15, norm_zero]
    positivity
  · rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
    refine (norm_jacobianDomainTerm_le q z).trans (le_mul_of_one_le_right (by positivity) ?_)
    exact Real.one_le_exp (by nlinarith)

/-- **The gauge invariance** (Core `lem:pair-terms`(ii), `def:regular-terms`(ii)):
`𝖹(X'; (𝐔^w, Ad_w 𝐉)) = 𝖹(X'; (𝐔, 𝐉))` for a gauge transformation `w` with values in `G` at the
fine sites of `X'`. -/
theorem jacobianDomainTerm_gaugePair {w : Site (SequenceAverages.N0 D.toSeqDom) → GLN}
    (hw : ∀ x ∈ fineSet D.toSeqDom X', w x ∈ G.carrier)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' (gaugePair D.toSeqDom w q) z =
      C.jacobianDomainTerm D hG r hn X' q z := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [jacobianDomainTerm_of_isLocDomain h, jacobianDomainTerm_of_isLocDomain h]
    refine (congrArg (C.jacobianPairTerm hG r n hn _) (pairOnEquiv_symm_gaugePair _ w q)).trans
      (jacobianPairTerm_gauge hG (fun x hx ↦ hw _ ?_) _)
    rw [fineSet_eq_cast_unionSites_domainCubes (hn := hn) h]
    exact ⟨x, hx, rfl⟩
  · rw [jacobianDomainTerm_of_not_isLocDomain h, jacobianDomainTerm_of_not_isLocDomain h]

/-- **`𝖹` does not read the second entry** (Core `lem:pair-terms`(i): `𝗓_c(𝐔)` is a function of
the configuration): two pairs with the same configuration have the same term.  This is stronger
than upstream's `def:regular-terms`(vii). -/
theorem jacobianDomainTerm_eq_of_fst_eq {q q' : RetainedSmallField.PairOn (N := N) D.toSeqDom X'}
    (hq : q.1 = q'.1) (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' q z = C.jacobianDomainTerm D hG r hn X' q' z := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [jacobianDomainTerm_of_isLocDomain h, jacobianDomainTerm_of_isLocDomain h]
    refine jacobianPairTerm_eq_of_eqOnBondsIn hG fun b hb ↦ ?_
    rw [PairOn.toConfig_of_mem _ hb, PairOn.toConfig_of_mem _ hb]
    exact congrFun hq _
  · rw [jacobianDomainTerm_of_not_isLocDomain h, jacobianDomainTerm_of_not_isLocDomain h]

/-! ### The pairs of upstream's space and the holomorphy -/

variable [NeZero N] [CompactSpace G.carrier] {Q : PairSetting hG D.toSeqDom} {α₀ α₁ : ℝ}

omit [CompactSpace G.carrier] in
/-- **The term of a pair of upstream's `𝔘^c_{n+1}(X'; α₀, α₁)` is the term of a moved
configuration** (Core `lem:pair-terms`(i), `def:pair-space`): on a domain `X'`, for
`e^{20 L M B_r α₀} - 1 ≤ r` (the values of the gauges of `def:pair-space`(i) in `𝔤`,
`PairSpaceRep.hasGaugeOn_box`), a pair of the space has a real part `U` on the cubes of `X'` and a
form `A'` of the representatives of our `def:pair-space` (`repForms`) with
`𝖹(X'; q) = 𝖹(X; e^{i a₀ A'} U)`. -/
theorem exists_jacobianDomainTerm_eq_moveC (hr : G.IsLogRadius r)
    (hα : Real.exp (20 * C.L * C.M * Q.Br * α₀) - 1 ≤ r) (h : IsLocDomain D.toSeqDom (n + 1) X')
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom X'} (hq : q ∈ pairSpace₂ Q (n + 1) X' α₀ α₁)
    (z : Tor (ellT C.L C.mT)) :
    ∃ (U : SupportField G ((C.pi (n + 1) hn).unionSites (D.domainCubes hn X')))
      (A' : Form1 N C.size), A' ∈ repForms C G Q.Br (n + 1) α₀ α₁ U ∧
        C.jacobianDomainTerm D hG r hn X' q z =
          C.jacobianLevelTerm hG r n hn (D.domainCubes hn X')
            (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A')) := by
  obtain ⟨F, hF, rfl⟩ := (D.isLocDomain_iff hn).1 h
  rw [D.domainCubes_toTorus_unionSites hn F]
  obtain ⟨U, A', hrep⟩ := exists_isPairSpaceConfigRep_of_mem_pairSpace C hq hr hα
  exact ⟨U, A', ⟨_, hrep⟩, (jacobianDomainTerm_toTorus_unionSites hF q z).trans
    (jacobianPairTerm_eq_of_eqOnBondsIn hG hrep.eqOnBondsIn_moveC)⟩

/-- **The smallness of the constants absorbs the condition on the radius**: if
`4 M B_r α₀ + 2 α₁ < L (log(1 + r) / (5 L²))`, then `e^{20 L M B_r α₀} - 1 ≤ r`, since
`20 L M B_r α₀ = 5 L (4 M B_r α₀)`. -/
theorem exp_twenty_mul_sub_one_le_of_lt {L M Br α₀ α₁ r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (h₁ : 0 ≤ α₁) (h : 4 * M * Br * α₀ + 2 * α₁ < L * (Real.log (1 + r) / (5 * L ^ 2))) :
    Real.exp (20 * L * M * Br * α₀) - 1 ≤ r := by
  have h4 : 5 * L * (4 * M * Br * α₀) ≤ Real.log (1 + r) := by
    have e : L * (Real.log (1 + r) / (5 * L ^ 2)) = Real.log (1 + r) / (5 * L) := by
      field_simp
    rw [e, lt_div_iff₀ (by positivity)] at h
    nlinarith
  have := Real.exp_le_exp.2 (le_of_eq_of_le (by ring) h4 : 20 * L * M * Br * α₀ ≤ _)
  rw [Real.exp_log (by linarith)] at this
  linarith

/-- The constant `min c₀ (log(1 + r) / (5 L²))` is positive. -/
theorem min_log_one_add_div_pos {c₀ r : ℝ} {L : ℕ} (hc₀ : 0 < c₀) (hr : 0 < r) (hL : 0 < L) :
    0 < min c₀ (Real.log (1 + r) / (5 * (L : ℝ) ^ 2)) :=
  lt_min hc₀ (div_pos (Real.log_pos (by linarith)) (by positivity))

/-- Under `4 M B_r α₀ + 2 α₁ < L min(c₀, log(1 + r) / (5 L²))`, the conditions on the constants of
`exists_jacobianDomainTerm_eq_moveC` and of `exists_differentiableOn_jacobianLevelTerm_moveC`
hold. -/
theorem lt_mul_and_exp_sub_one_le_of_lt_mul_min {L M Br α₀ α₁ c₀ r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (h₁ : 0 ≤ α₁) (h : 4 * M * Br * α₀ + 2 * α₁ < L * min c₀ (Real.log (1 + r) / (5 * L ^ 2))) :
    4 * M * Br * α₀ + 2 * α₁ < L * c₀ ∧ Real.exp (20 * L * M * Br * α₀) - 1 ≤ r :=
  ⟨h.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le),
    exp_twenty_mul_sub_one_le_of_lt hL hr h₁
      (h.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le))⟩

variable (G r) in
/-- **The holomorphy at a fixed real part at the pairs of upstream's space** (Core
`lem:pair-terms`(i), (ii)): for `L ≥ 28` and a radius `r` of the logarithm there is `c₀ > 0` such
that, for the constants `α₀, α₁ ≥ 0` with `4 M B_r α₀ + 2 α₁ < L c₀` (the Core's
`eq:space-admissible`, `c₀` in the place of `c'_Γ`), at every pair `q` of upstream's
`𝔘^c_{n+1}(X'; α₀, α₁)` on a domain `X'`, `𝖹(X'; q)` is the value at a form `A'` of the
representatives of a function of the forms which is holomorphic on these forms, at
the real part `U` of `q` (`exists_jacobianDomainTerm_eq_moveC`,
`exists_differentiableOn_jacobianLevelTerm_moveC`).  The condition `e^{20 L M B_r α₀} - 1 ≤ r` of
`exists_jacobianDomainTerm_eq_moveC` follows for `c₀ ≤ log(1 + r) / (5 L²)`
(`exp_twenty_mul_sub_one_le_of_lt`). -/
theorem exists_differentiableOn_jacobianDomainTerm (hr : G.IsLogRadius r) {L : ℕ}
    (h28 : 28 ≤ L) :
    ∃ c₀ > 0, ∀ (C : CubeSystem), C.L = L → ∀ {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq C.toScales C.eM he R) (Q : PairSetting hG D.toSeqDom) (n : ℕ)
      (hn : n + 1 ≤ C.k) {X' : Set (Tor (ellT C.L C.mT))}, IsLocDomain D.toSeqDom (n + 1) X' →
      ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → 4 * C.M * Q.Br * α₀ + 2 * α₁ < C.L * c₀ →
      ∀ q ∈ pairSpace₂ Q (n + 1) X' α₀ α₁, ∀ z : Tor (ellT C.L C.mT),
      ∃ (U : SupportField G ((C.pi (n + 1) hn).unionSites (D.domainCubes hn X')))
        (A' : Form1 N C.size), A' ∈ repForms C G Q.Br (n + 1) α₀ α₁ U ∧
          C.jacobianDomainTerm D hG r hn X' q z =
            C.jacobianLevelTerm hG r n hn (D.domainCubes hn X')
              (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A')) ∧
          DifferentiableOn ℂ
            (fun A ↦ C.jacobianLevelTerm hG r n hn (D.domainCubes hn X')
              (AverageHolo.moveC (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A)))
            (repForms C G Q.Br (n + 1) α₀ α₁ U) := by
  obtain ⟨c₀, hc₀, hdiff⟩ := exists_differentiableOn_jacobianLevelTerm_moveC hG hr h28
  refine ⟨_, min_log_one_add_div_pos (L := L) hc₀ hr.pos (by omega),
    fun C hCL he R _ D Q n hn X' h α₀ α₁ h₀ h₁ hα q hq z ↦ ?_⟩
  subst hCL
  obtain ⟨hα, hαr⟩ :=
    lt_mul_and_exp_sub_one_le_of_lt_mul_min (L := (C.L : ℝ)) (by exact_mod_cast C.L_pos) hr.pos
      h₁ hα
  obtain ⟨U, A', hA', heq⟩ := exists_jacobianDomainTerm_eq_moveC hr hαr h hq z
  exact ⟨U, A', hA', heq, hdiff C rfl Q.Br Q.one_le_Br n hn _ h₀ h₁ hα U⟩

variable (G r) in
/-- **The holomorphy of the Jacobian terms on upstream's space** (Core `lem:pair-terms`(ii), "the
holomorphy", upstream's `def:regular-terms`(i), `HolomorphicOnPairs`): for `L ≥ 28` and a radius
`r` of the logarithm there is `c₀ > 0` such that for the constants `α₀, α₁ ≥ 0` with the strict
inequality `4 M B_r α₀ + 2 α₁ < L c₀` (the Core's `eq:space-admissible`), the term `𝖹(X'; ·)` is
holomorphic on `𝔘^c_{n+1}(X'; α₀, α₁)` in the sense of upstream: on an open set of the coordinates
of the pairs containing the space, it agrees near every pair of the manifold with an analytic
function of the coordinates.

Proof plan (the Core's): the inequality being strict, it holds for constants `α₀' > α₀`,
`α₁' > α₁`; the pairs `e^{i a₀ A'} U` with `A'` near the form `A'_0` of a representative, at its
real part `U`, satisfy the conditions of `def:pair-space` on the configuration with `(α₀', α₁')`
(the conditions on `A'` are strict inequalities of continuous functions, those on `U` weaken as
the constants grow), so `𝖹` is holomorphic in `A'` there
(`exists_differentiableOn_jacobianDomainTerm`); every configuration of the manifold near
`e^{i a₀ A'_0} U` is `e^{i a₀ A'} U` with `A'` near `A'_0` in `𝔤^c`, the exponential being a local
biholomorphism at the small forms and the logarithm mapping `G^c` near `1` into `𝔤^c`
(`GaugeGroup.eventually_logM_mem_lieC_of_mem_complexified`), and `𝖹` does not read the second entry
(`jacobianDomainTerm_eq_of_fst_eq`).  On the sets which are not domains the term is `0`. -/
theorem holomorphicOnPairs_jacobianDomainTerm (hr : G.IsLogRadius r) {L : ℕ} (h28 : 28 ≤ L) :
    ∃ c₀ > 0, ∀ (C : CubeSystem), C.L = L → ∀ {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq C.toScales C.eM he R) (Q : PairSetting hG D.toSeqDom) (n : ℕ)
      (hn : n + 1 ≤ C.k) (X' : Set (Tor (ellT C.L C.mT))) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ →
      4 * C.M * Q.Br * α₀ + 2 * α₁ < C.L * c₀ → ∀ z : Tor (ellT C.L C.mT),
      HolomorphicOnPairs D.toSeqDom G (fun q ↦ C.jacobianDomainTerm D hG r hn X' q z)
        (pairSpace₂ Q (n + 1) X' α₀ α₁) := by
  obtain ⟨c₀, hc₀, hdiff⟩ := exists_differentiableOn_jacobianDomainTerm G r (hG := hG) hr h28
  refine ⟨c₀, hc₀, fun C hCL he R _ D Q n hn X' α₀ α₁ h₀ h₁ hα z ↦ ?_⟩
  -- the holomorphy in the forms at a fixed real part, on the representatives of the pairs of the
  -- space with the constants enlarged within the slack of the strict inequality `hα`
  have _ := @hdiff
  -- the configurations of `G^c` near `e^{i a₀ A'_0} U` are `e^{i a₀ A'} U` with `A'` near `A'_0`
  -- in `𝔤^c` (the logarithm maps `G^c` near `1` into `𝔤^c`), and `𝖹` reads the configuration only
  have _ := @GaugeGroup.eventually_logM_mem_lieC_of_mem_complexified
  have _ := @jacobianDomainTerm_eq_of_fst_eq
  sorry

end CubeSystem

/-! ### The Jacobian terms of a level of the chain -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n m : ℕ) {j : ℕ} (hj : j ≤ n) (he : 2 ≤ P.e)

/-- **The sequence of the level `j + 1` on the cube system of the level**: `levelSeqDom` as a
`DomainSeq` of the scales of `levelCubeSystem` with its block size. -/
abbrev levelDomainSeq :
    DomainSeq (P.levelCubeSystem n m he).toScales (P.levelCubeSystem n m he).eM
      Scales.le_mT_torusChain P.R :=
  DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
    (Nat.succ_le_succ hj)

/-- The sequence of domains of `levelDomainSeq` is `levelSeqDom`. -/
theorem toSeqDom_levelDomainSeq :
    (P.levelDomainSeq n m hj he).toSeqDom = P.levelSeqDom n m j hj :=
  rfl

/-- **The Jacobian terms `𝖹` of the level `j + 1`** of the torus `𝕋_m` of the chain for the step
`n + 1` (Core `eq:jacobian-polymer`, `lem:pair-terms`), as a family of terms of upstream on the
sequence of the level (`CubeSystem.jacobianDomainTerm`), with the radius `r` of the logarithm. -/
abbrev levelJacobianTerms (hG : G.LieInput) (r : ℝ) :
    TermFamily (N := N) (P.levelSeqDom n m j hj) :=
  (P.levelCubeSystem n m he).jacobianDomainTerm (P.levelDomainSeq n m hj he) hG r
    (succ_le_levelCubeSystem_k hj he)

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
