import CoreLean.RetainedRegularTerms
import CoreLean.WilsonLoop.Core.LocDomainGrid
import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
import CoreLean.WilsonLoop.Core.SupportBridge

/-!
# Families of terms of upstream from terms of the unions of cubes

Upstream's families of regular terms (`def:regular-terms`, `RetainedSmallField.TermFamily`,
`RegularTerms`, `LocalRegularTerms`) are functions `𝐄(X', q, z)` of the sets `X'` of the continuum
torus, of upstream's pairs on the bonds of `X'` and of the points `z`.  The terms of a step of the
Core (the determinant terms `𝖤^d(X; ·)` and the Jacobian terms `𝖹(X; ·)` of `lem:pair-terms`) are
functions of the polymers `X` of the grid `π_{n+1}` and of the pairs on their bonds.  This file
reads every such function `f` as a family of terms of upstream (`CubeSystem.domainTerm`): on a
domain `X'` of `𝐃_{n+1}` (the empty or connected unions of cubes of `π_{n+1}`,
`DomainSeq.isLocDomain_iff`) it is `f` at the cubes of `X'` (`DomainSeq.domainCubes`) and at the
pair read on their bonds (`pairOnEquiv`); on the other sets it is `0`.  The clauses of
`def:regular-terms` which transfer from `f` are proved here once: the bounds in the linear size,
the vanishing for large domains, the gauge invariance and the dependence on the configuration only.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.domainTerm`: the family of terms of upstream of a function of the
  unions of cubes of `π_{n+1}` and of the pairs on their bonds.

## Main statements

* `CoreLean.WilsonLoop.pairOnEquiv_symm_gaugePair`: upstream's gauge transform of a pair is ours.
* `CoreLean.WilsonLoop.CubeSystem.domainTerm_toTorus_unionSites`: the term of the union of the
  cubes of `F` is `f F`.
* `CoreLean.WilsonLoop.CubeSystem.norm_domainTerm_le`: a bound of `f` in the linear size of the
  unions of cubes is a bound of the family in the linear size `d_{n+1}` of the domains.
* `CoreLean.WilsonLoop.CubeSystem.domainTerm_eq_zero_of_lt`,
  `CoreLean.WilsonLoop.CubeSystem.norm_domainTerm_le_mul_exp`: the vanishing for large domains, and
  the bound `B e^{κ k} e^{-κ d_{n+1}(X')}` of a bounded `f` which vanishes beyond the linear size
  `k` (`def:regular-terms`(iii)).
* `CoreLean.WilsonLoop.CubeSystem.domainTerm_gaugePair`: the gauge invariance
  (`def:regular-terms`(ii)).
* `CoreLean.WilsonLoop.CubeSystem.domainTerm_eq_of_fst_eq`: a function of the configurations gives
  a family which does not read the second entry.

## References

* Core `lem:pair-terms`, `def:localisation`(i), (iii), (iv); upstream's `def:regular-terms`.
-/

open Set

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SupportCont RetainedSmallField

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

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

/-! ### The family of terms of a function of the unions of cubes -/

namespace CubeSystem

variable (C : CubeSystem) {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq C.toScales C.eM he R) (hn : n + 1 ≤ C.k)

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
/-- **The family of terms of upstream of a function of the unions of cubes of `π_{n+1}`** (Core
`lem:pair-terms`, upstream's `def:regular-terms`): for a function `f F q z` of the unions `F` of
cubes of `π_{n+1}`, of the pairs `q` on the bonds of `F` and of the points `z`, the term of a domain
`X'` of `𝐃_{n+1}` of `D` is `f` at the cubes of `X'` (`DomainSeq.domainCubes`) and at the pair read
on their bonds (`pairOnEquiv`); the term of the other sets is `0`. -/
def domainTerm
    (f : ∀ F : Finset (C.pi (n + 1) hn).Idx, PairOn N ((C.pi (n + 1) hn).unionSites F) →
      Tor (ellT C.L C.mT) → ℂ) :
    TermFamily (N := N) D.toSeqDom := fun X' q z ↦
  if h : IsLocDomain D.toSeqDom (n + 1) X' then
    f (D.domainCubes hn X') ((pairOnEquiv (fineSet_eq_cast_unionSites_domainCubes h)).symm q) z
  else 0

variable {C D hn}
  {f : ∀ F : Finset (C.pi (n + 1) hn).Idx, PairOn N ((C.pi (n + 1) hn).unionSites F) →
    Tor (ellT C.L C.mT) → ℂ}

/-- On a domain, the term is `f` at its cubes and at the pair read on their bonds. -/
theorem domainTerm_of_isLocDomain (h : IsLocDomain D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' q z =
      f (D.domainCubes hn X') ((pairOnEquiv (fineSet_eq_cast_unionSites_domainCubes h)).symm q) z :=
  dite_eq_left h

/-- Off the domains, the term is `0`. -/
@[simp]
theorem domainTerm_of_not_isLocDomain (h : ¬IsLocDomain D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' q z = 0 :=
  dite_eq_right h

variable (f) in
/-- `f` at a pair read along two descriptions of the same cubes. -/
theorem apply_pairOnEquiv_congr {F F' : Finset (C.pi (n + 1) hn).Idx} (hF : F = F')
    (hX : fineSet D.toSeqDom X' =
      Site.cast D.size_eq_N0 '' ((C.pi (n + 1) hn).unionSites F : Set (Site C.size)))
    (hX' : fineSet D.toSeqDom X' =
      Site.cast D.size_eq_N0 '' ((C.pi (n + 1) hn).unionSites F' : Set (Site C.size)))
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    f F ((pairOnEquiv hX).symm q) z = f F' ((pairOnEquiv hX').symm q) z := by
  subst hF
  rfl

/-- **The term of the union of the cubes of `F`** is `f F` at the pair read on the bonds of `F`,
for `F` empty or connected. -/
theorem domainTerm_toTorus_unionSites {F : Finset (C.pi (n + 1) hn).Idx}
    (hF : F = ∅ ∨ Cubes.IsConn F)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom
      (C.toTorus ((C.pi (n + 1) hn).unionSites F)))
    (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f _ q z = f F ((pairOnEquiv (D.ef_preimage_toTorus _)).symm q) z :=
  (domainTerm_of_isLocDomain ((D.isLocDomain_iff hn).2 ⟨F, hF, rfl⟩) q z).trans
    (apply_pairOnEquiv_congr f (D.domainCubes_toTorus_unionSites hn F) _ _ q z)

/-- **A bound in the linear size** (`def:regular-terms`(iii)): if `‖f F q z‖ ≤ b(d(F))` for the
empty or connected unions `F` of cubes, with `b ≥ 0`, then `‖𝐄(X', q, z)‖ ≤ b(d_{n+1}(X'))` for
every set `X'`. -/
theorem norm_domainTerm_le {b : ℝ → ℝ} (hb : ∀ t, 0 ≤ b t)
    (hf : ∀ F, F = ∅ ∨ Cubes.IsConn F → ∀ q z, ‖f F q z‖ ≤ b ((C.pi (n + 1) hn).linSize F))
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    ‖C.domainTerm D hn f X' q z‖ ≤ b (linearSize D.toSeqDom (n + 1) X') := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h, D.linearSize_eq_linSize_domainCubes hn h]
    exact hf _ (D.domainCubes_eq_empty_or_isConn hn h) _ z
  · rw [domainTerm_of_not_isLocDomain h, norm_zero]
    exact hb _

/-- **The terms vanish on the large domains**: if `f F = 0` for the empty or connected unions `F`
of cubes with `d(F) > k`, then `𝐄(X') = 0` for `d_{n+1}(X') > k`. -/
theorem domainTerm_eq_zero_of_lt {k : ℝ}
    (hf : ∀ F, F = ∅ ∨ Cubes.IsConn F → k < (C.pi (n + 1) hn).linSize F → ∀ q z, f F q z = 0)
    (hk : k < linearSize D.toSeqDom (n + 1) X')
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' q z = 0 := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h]
    exact hf _ (D.domainCubes_eq_empty_or_isConn hn h)
      (hk.trans_eq (D.linearSize_eq_linSize_domainCubes hn h)) _ z
  · exact domainTerm_of_not_isLocDomain h q z

/-- **The bound of the regular terms for a bounded `f` which vanishes on the large domains**
(`def:regular-terms`(iii)): if `‖f F‖ ≤ B` and `f F = 0` for `d(F) > k`, for the empty or
connected unions `F` of cubes, then `‖𝐄(X')‖ ≤ B e^{κ k} e^{-κ d_{n+1}(X')}` for `κ ≥ 0`. -/
theorem norm_domainTerm_le_mul_exp {B k κ : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hf : ∀ F, F = ∅ ∨ Cubes.IsConn F → ∀ q z, ‖f F q z‖ ≤ B)
    (hf₀ : ∀ F, F = ∅ ∨ Cubes.IsConn F → k < (C.pi (n + 1) hn).linSize F → ∀ q z, f F q z = 0)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    ‖C.domainTerm D hn f X' q z‖ ≤
      B * Real.exp (κ * k) * Real.exp (-κ * linearSize D.toSeqDom (n + 1) X') := by
  rcases lt_or_ge k (linearSize D.toSeqDom (n + 1) X') with hk | hk
  · rw [domainTerm_eq_zero_of_lt hf₀ hk, norm_zero]
    positivity
  · rw [mul_assoc, ← Real.exp_add]
    refine (norm_domainTerm_le (b := fun _ ↦ B) (fun _ ↦ hB) hf q z).trans
      (le_mul_of_one_le_right hB (Real.one_le_exp ?_))
    nlinarith

/-- **The gauge invariance** (`def:regular-terms`(ii)): if `f F` is invariant under the gauge
transformations of the sites of `F` with values in a set `𝒢`, then `𝐄(X')` is invariant under
upstream's gauge transformations `(𝐔^w, Ad_w 𝐉)` with values in `𝒢` at the fine sites of `X'`. -/
theorem domainTerm_gaugePair {𝒢 : Set GLN}
    (hf : ∀ F q (u : Site C.size → GLN), (∀ x ∈ (C.pi (n + 1) hn).unionSites F, u x ∈ 𝒢) →
      ∀ z, f F (q.gauge u) z = f F q z)
    {w : Site (SequenceAverages.N0 D.toSeqDom) → GLN} (hw : ∀ x ∈ fineSet D.toSeqDom X', w x ∈ 𝒢)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X') (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' (gaugePair D.toSeqDom w q) z = C.domainTerm D hn f X' q z := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h, domainTerm_of_isLocDomain h]
    refine (congrArg (f _ · z) (pairOnEquiv_symm_gaugePair _ w q)).trans
      (hf _ _ _ (fun x hx ↦ hw _ ?_) z)
    rw [fineSet_eq_cast_unionSites_domainCubes (hn := hn) h]
    exact ⟨x, hx, rfl⟩
  · rw [domainTerm_of_not_isLocDomain h, domainTerm_of_not_isLocDomain h]

/-- **A function of the configurations gives a family which does not read the second entry**: if
`f F q` depends on the configuration of `q` only, two pairs with the same configuration have the
same term. -/
theorem domainTerm_eq_of_fst_eq
    (hf : ∀ F (q q' : PairOn N ((C.pi (n + 1) hn).unionSites F)), q.U = q'.U → ∀ z,
      f F q z = f F q' z)
    {q q' : RetainedSmallField.PairOn (N := N) D.toSeqDom X'} (hq : q.1 = q'.1)
    (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' q z = C.domainTerm D hn f X' q' z := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h, domainTerm_of_isLocDomain h]
    exact hf _ _ _ (funext fun b ↦ congrFun hq _) z
  · rw [domainTerm_of_not_isLocDomain h, domainTerm_of_not_isLocDomain h]

end CubeSystem

end WilsonLoop

end CoreLean
