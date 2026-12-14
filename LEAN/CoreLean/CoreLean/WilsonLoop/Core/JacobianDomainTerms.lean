import CoreLean.DT4b
import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm
import CoreLean.WilsonLoop.Core.JacobianLevelLocality
import CoreLean.WilsonLoop.Core.JacobianLevelPassage
import CoreLean.WilsonLoop.Core.LevelCubeSystem
import CoreLean.WilsonLoop.Core.DomainTerms
import CoreLean.WilsonLoop.Core.PairSpaceChart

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
on the bonds of the cubes (`pairOnEquiv`), and `0` on the other sets: the family
`CubeSystem.domainTerm` of `Core/DomainTerms.lean` of `𝖹`, whose general clauses give the bound,
the gauge invariance and the independence of the second entry here.  It proves for it the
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

* `CoreLean.WilsonLoop.CubeSystem.norm_jacobianDomainTerm_le_mul_exp`: the bound
  `|𝖹(X')| ≤ 22 d (M + 1)⁴ e^{15 κ} e^{-κ d_{n+1}(X')}` (`lem:pair-terms`(ii), with `𝖹 = 0` unless
  `d_{n+1}(X') ≤ 15`).
* `CoreLean.WilsonLoop.CubeSystem.jacobianDomainTerm_gaugePair`: the gauge invariance.
* `CoreLean.WilsonLoop.CubeSystem.jacobianDomainTerm_eq_of_fst_eq`: `𝖹` does not read the second
  entry.
* `CoreLean.WilsonLoop.CubeSystem.exists_differentiableOn_jacobianDomainTerm`: the holomorphy at a
  fixed real part (`lem:pair-terms`(i)) at the pairs of upstream's `𝔘^c_{n+1}(X'; α₀, α₁)`.
* `CoreLean.WilsonLoop.CubeSystem.holomorphicOnPairs_jacobianDomainTerm`: the holomorphy of
  upstream's `def:regular-terms`(i) (`HolomorphicOnPairs`), through the chart of the pairs at a
  representative (`Core/PairSpaceChart.lean`).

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

variable {X' : Set (Tor (ellT C.L C.mT))}

/-- **The Jacobian terms `𝖹(X'; q)` as a family of terms of upstream** (Core
`eq:jacobian-polymer`, `lem:pair-terms`(ii)): on a domain `X'` of `𝐃_{n+1}` of `D`, the term
`𝖹(X; ·)` of the cubes `X` of `X'` (`jacobianPairTerm`, `DomainSeq.domainCubes`) at the pair `q`
read on the bonds of the cubes (`pairOnEquiv`); `0` on the other sets (`domainTerm`).  It does not
depend on the point `z`: the family of order zero divides it by the number `N_X` of the points of
`T^{(n+1)}` in `X'`. -/
def jacobianDomainTerm : TermFamily (N := N) D.toSeqDom :=
  C.domainTerm D hn fun F q _ ↦ C.jacobianPairTerm hG r n hn F q

variable {C D hG r hn}

/-- On a domain, the term is `𝖹` of its cubes at the pair read on their bonds. -/
theorem jacobianDomainTerm_of_isLocDomain (h : IsLocDomain D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' q z =
      C.jacobianPairTerm hG r n hn (D.domainCubes hn X')
        ((pairOnEquiv (fineSet_eq_cast_unionSites_domainCubes h)).symm q) :=
  domainTerm_of_isLocDomain h q z

/-- Off the domains, the term is `0`. -/
@[simp]
theorem jacobianDomainTerm_of_not_isLocDomain (h : ¬IsLocDomain D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' q z = 0 :=
  domainTerm_of_not_isLocDomain h q z

/-- **The term of the union of the cubes of `F`** is `𝖹(F)` at the pair read on the bonds of `F`,
for `F` empty or connected. -/
theorem jacobianDomainTerm_toTorus_unionSites {F : Finset (C.pi (n + 1) hn).Idx}
    (hF : F = ∅ ∨ Cubes.IsConn F)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom
      (C.toTorus ((C.pi (n + 1) hn).unionSites F)))
    (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn _ q z =
      C.jacobianPairTerm hG r n hn F ((pairOnEquiv (D.ef_preimage_toTorus _)).symm q) :=
  domainTerm_toTorus_unionSites hF q z

/-- **The bound `|𝖹(X')| ≤ 22 d (M + 1)⁴`** (Core `lem:pair-terms`(ii), `eq:pair-terms-bounds`),
at every pair. -/
theorem norm_jacobianDomainTerm_le (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X')
    (z : Tor (ellT C.L C.mT)) :
    ‖C.jacobianDomainTerm D hG r hn X' q z‖ ≤
      22 * Module.finrank ℝ (LieSpace hG) * (C.M + 1) ^ 4 :=
  norm_domainTerm_le (b := fun _ ↦ _) (𝔓 := fun _ ↦ Set.univ) (by positivity)
    (fun _ _ q _ _ ↦ norm_jacobianPairTerm_le hG q) (q := q) (fun _ ↦ trivial) z

/-- **`𝖹(X') = 0` unless `d_{n+1}(X') ≤ 15`** (Core `lem:pair-terms`(ii)). -/
theorem jacobianDomainTerm_eq_zero_of_lt (h15 : 15 < linearSize D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' q z = 0 :=
  domainTerm_eq_zero_of_lt (𝔓 := fun _ ↦ Set.univ)
    (fun _ _ hF q _ _ ↦
      jacobianPairTerm_eq_zero_of_lt hG (hF.trans_eq (linSize_levelGrid hn _).symm) q)
    h15 (q := q) (fun _ ↦ trivial) z

/-- **The bound of the regular terms** (Core `def:regular-terms`(iii), from `lem:pair-terms`(ii)):
`|𝖹(X')| ≤ 22 d (M + 1)⁴ e^{15 κ} e^{-κ d_{n+1}(X')}` for `κ ≥ 0`, since `𝖹(X') = 0` unless
`d_{n+1}(X') ≤ 15`. -/
theorem norm_jacobianDomainTerm_le_mul_exp {κ : ℝ} (hκ : 0 ≤ κ)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    ‖C.jacobianDomainTerm D hG r hn X' q z‖ ≤
      22 * Module.finrank ℝ (LieSpace hG) * (C.M + 1) ^ 4 * Real.exp (15 * κ) *
        Real.exp (-κ * linearSize D.toSeqDom (n + 1) X') := by
  rw [mul_comm 15 κ]
  exact norm_domainTerm_le_mul_exp (𝔓 := fun _ ↦ Set.univ) (by positivity) hκ
    (fun _ _ q _ _ ↦ norm_jacobianPairTerm_le hG q)
    (fun _ _ hF q _ _ ↦
      jacobianPairTerm_eq_zero_of_lt hG (hF.trans_eq (linSize_levelGrid hn _).symm) q)
    (q := q) (fun _ ↦ trivial) z

/-- **The gauge invariance** (Core `lem:pair-terms`(ii), `def:regular-terms`(ii)):
`𝖹(X'; (𝐔^w, Ad_w 𝐉)) = 𝖹(X'; (𝐔, 𝐉))` for a gauge transformation `w` with values in `G` at the
fine sites of `X'`. -/
theorem jacobianDomainTerm_gaugePair {w : Site (SequenceAverages.N0 D.toSeqDom) → GLN}
    (hw : ∀ x ∈ fineSet D.toSeqDom X', w x ∈ G.carrier)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' (gaugePair D.toSeqDom w q) z =
      C.jacobianDomainTerm D hG r hn X' q z :=
  domainTerm_gaugePair (𝔓 := fun _ ↦ Set.univ) (fun _ q _ _ hu _ ↦ jacobianPairTerm_gauge hG hu q)
    hw (q := q) (fun _ ↦ trivial) z

/-- **`𝖹` does not read the second entry** (Core `lem:pair-terms`(i): `𝗓_c(𝐔)` is a function of
the configuration): two pairs with the same configuration have the same term.  This is stronger
than upstream's `def:regular-terms`(vii). -/
theorem jacobianDomainTerm_eq_of_fst_eq {q q' : RetainedSmallField.PairOn (N := N) D.toSeqDom X'}
    (hq : q.1 = q'.1) (z : Tor (ellT C.L C.mT)) :
    C.jacobianDomainTerm D hG r hn X' q z = C.jacobianDomainTerm D hG r hn X' q' z := by
  refine domainTerm_eq_of_fst_eq (𝔓 := fun _ ↦ Set.univ) (fun F p _ p' _ hU _ ↦ ?_)
    (fun _ ↦ trivial) (fun _ ↦ trivial) hq z
  refine jacobianPairTerm_eq_of_eqOnBondsIn hG (U := p'.toConfig) fun _ hb ↦ ?_
  rw [PairOn.toConfig_of_mem _ hb, PairOn.toConfig_of_mem _ hb, hU]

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

/-- **The slack of a strict inequality of the constants**: if `a α₀ + b α₁ < c` with `a, b ≥ 0`,
then the same holds for some larger constants `α₀' > α₀`, `α₁' > α₁`. -/
theorem exists_gt_gt_mul_add_mul_lt {a b α₀ α₁ c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * α₀ + b * α₁ < c) : ∃ α₀' > α₀, ∃ α₁' > α₁, a * α₀' + b * α₁' < c := by
  set δ := (c - (a * α₀ + b * α₁)) / (a + b + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have e : (a + b + 1) * δ = c - (a * α₀ + b * α₁) := mul_div_cancel₀ _ (by linarith)
  exact ⟨α₀ + δ, by linarith, α₁ + δ, by linarith, by nlinarith⟩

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

The proof is the Core's.  The constant is `c₀` of `exists_differentiableOn_jacobianLevelTerm_moveC`
made smaller (`α₁ ≤ 1/1024`, so that the forms of the representatives are small enough for the
chart, and `e^{20 L M B_r α₀} - 1 ≤ r`, so that the pairs of the space have representatives of
ours, `exists_isPairSpaceConfigRep_of_mem_pairSpace`).  The inequality being strict, it holds for
constants `α₀' > α₀`, `α₁' > α₁` (`exists_gt_gt_mul_add_mul_lt`), and `𝖹` is holomorphic in the
form on the representatives at the real part `U` with these constants; near a representative
`e^{i a₀ A'_0} U` these contain the forms in `𝔤^c` near `A'_0`, every pair of the manifold near it
is `e^{i a₀ A'} U` with such a form, and `𝖹` composed with the chart is the holomorphic function
of the coordinates (`IsPairSpaceConfigRep.exists_differentiableOn_eq`); `𝖹` does not read the
second entry.  On the sets which are not domains the term is `0`. -/
theorem holomorphicOnPairs_jacobianDomainTerm (hr : G.IsLogRadius r) {L : ℕ} (h28 : 28 ≤ L) :
    ∃ c₀ > 0, ∀ (C : CubeSystem), C.L = L → ∀ {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq C.toScales C.eM he R) (Q : PairSetting hG D.toSeqDom) (n : ℕ)
      (hn : n + 1 ≤ C.k) (X' : Set (Tor (ellT C.L C.mT))) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ →
      4 * C.M * Q.Br * α₀ + 2 * α₁ < C.L * c₀ → ∀ z : Tor (ellT C.L C.mT),
      HolomorphicOnPairs D.toSeqDom G (fun q ↦ C.jacobianDomainTerm D hG r hn X' q z)
        (pairSpace₂ Q (n + 1) X' α₀ α₁) := by
  obtain ⟨c₀, hc₀, hdiff⟩ := exists_differentiableOn_jacobianLevelTerm_moveC hG hr h28
  refine ⟨min (min c₀ (Real.log (1 + r) / (5 * (L : ℝ) ^ 2))) (1 / (512 * L)),
    lt_min (min_log_one_add_div_pos hc₀ hr.pos (by omega)) (by positivity),
    fun C hCL he R _ D Q n hn X' α₀ α₁ h₀ h₁ hα z ↦ ?_⟩
  subst hCL
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have h4 : 0 ≤ 4 * (C.M : ℝ) * Q.Br := by have := Q.one_le_Br; positivity
  obtain ⟨hαc, hαr⟩ := lt_mul_and_exp_sub_one_le_of_lt_mul_min hL hr.pos h₁
    (hα.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le))
  -- `α₁ ≤ 1 / 1024`: the forms of the representatives are small enough for the chart
  have hα₁ : α₁ ≤ 1 / 1024 := by
    have := hα.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le)
    rw [show (C.L : ℝ) * (1 / (512 * C.L)) = 1 / 512 by field_simp] at this
    nlinarith [mul_nonneg h4 h₀]
  -- the slack of the strict inequality: larger constants with the same inequality
  obtain ⟨α₀', hα₀', α₁', hα₁', hαc'⟩ := exists_gt_gt_mul_add_mul_lt h4 zero_le_two hαc
  by_cases hX : IsLocDomain D.toSeqDom (n + 1) X'
  swap
  · exact (holomorphicOnPairs_const G _ _ 0).congr fun q _ ↦
      (jacobianDomainTerm_of_not_isLocDomain hX q z).symm
  obtain ⟨F, hF, rfl⟩ := (D.isLocDomain_iff hn).1 hX
  refine holomorphicOnPairs_of_forall_exists_differentiableOn_toAmbient
    (D.ef_preimage_toTorus _) fun q hq ↦ ?_
  obtain ⟨U, A₀, hrep⟩ := exists_isPairSpaceConfigRep_of_mem_pairSpace C hq hr hαr
  have hJ : ∀ b, ((pairOnEquiv (D.ef_preimage_toTorus _)).symm q).J b ∈ G.lieC := fun b ↦ by
    obtain ⟨_, _, hq⟩ := hq
    exact hq.second_mem _
  -- `𝖹` is holomorphic in the forms of the representatives with the larger constants, and does
  -- not read the second entry
  have hf : DifferentiableOn ℂ
      (fun AJ : Form1 N C.size × (bondsIn ((C.pi (n + 1) hn).unionSites F) → Matrix (Fin N)
        (Fin N) ℂ) ↦ C.jacobianPairTerm hG r n hn F (PairOn.ofRep (C.spacing 0) U AJ.1 AJ.2))
      (repForms C G Q.Br (n + 1) α₀' α₁' U ×ˢ univ) := by
    refine DifferentiableOn.congr ?_ fun AJ _ ↦
      jacobianPairTerm_eq_of_eqOnBondsIn hG (PairOn.eqOnBondsIn_toConfig_ofRep _ U AJ.1 AJ.2)
    exact (hdiff C rfl Q.Br Q.one_le_Br n hn F (h₀.trans hα₀'.le) (h₁.trans hα₁'.le) hαc'
      U).comp differentiableOn_fst fun _ hAJ ↦ hAJ.1
  obtain ⟨V, hV, Φ, hΦ, hfΦ⟩ :=
    hrep.exists_differentiableOn_eq (f := C.jacobianPairTerm hG r n hn F)
      (zero_le_one.trans Q.one_le_Br) hα₀' hα₁' hα₁ hJ Filter.univ_mem hf
  refine ⟨V, hV, Φ, hΦ, fun p hp hpV ↦ ?_⟩
  exact (jacobianDomainTerm_toTorus_unionSites hF _ z).trans
    ((congrArg _ (Equiv.symm_apply_apply _ p)).trans (hfΦ p hp hpV))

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
