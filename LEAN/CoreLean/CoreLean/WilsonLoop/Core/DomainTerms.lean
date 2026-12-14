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
* `CoreLean.WilsonLoop.CubeSystem.domainPairs`: the pairs of a set of the torus read in a family
  `𝔓` of sets of pairs of the unions of cubes; the clauses transfer from the pairs of `𝔓` to them.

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
* `CoreLean.WilsonLoop.CubeSystem.domainTerm_eq_of_interior`: a function which reads the second
  entry at the interior bonds only gives such a family (`def:regular-terms`(vii)), through
  `CoreLean.WilsonLoop.isInteriorBond_fineSet_cast`.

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

include hX in
/-- **The interior bonds of `X` are upstream's interior bonds of `X'`** (Core, `def:support`(i)):
a bond of `X` all of whose plaquettes lie in `X` is, transported, a bond of the fine sites of `X'`
all of whose plaquettes lie there. -/
theorem isInteriorBond_fineSet_cast {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    IsInteriorBond S' (fineSet S' X') b.1 (b.2.cast h) := by
  have hb' := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
  refine ⟨⟨?_, ?_⟩, fun ν hν ↦ ⟨?_, ?_⟩⟩
  · rw [hX]
    exact Site.cast_mem_image_cast.2 hb'.1
  · rw [hX, ← Site.cast_add_unit]
    exact Site.cast_mem_image_cast.2 hb'.2
  · exact (plaqIn_fineSet_cast_iff hX).2
      (plaqIn_coe_iff.1 (plaqIn_coe_iff.2 (mem_innerBondsIn.1 hb ν hν).1).swap)
  · rw [← Site.cast_unit h ν, ← Site.cast_sub]
    exact (plaqIn_fineSet_cast_iff hX).2
      (plaqIn_coe_iff.1 (plaqIn_coe_iff.2 (mem_innerBondsIn.1 hb ν hν).2).swap)

end Gauge

/-! ### The family of terms of a function of the unions of cubes -/

namespace CubeSystem

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {hn : n + 1 ≤ C.k} {X' : Set (Tor (ellT C.L C.mT))}

/-- **The fine sites of a domain are the transported sites of its cubes**
(`DomainSeq.domainCubes`): the equality of sets of `pairOnEquiv` for a domain `X'` of `𝐃_{n+1}`
and its cubes in `π_{n+1}`. -/
theorem fineSet_eq_cast_unionSites_domainCubes (h : IsLocDomain D.toSeqDom (n + 1) X') :
    fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 ''
      ((C.pi (n + 1) hn).unionSites (D.domainCubes hn X') : Set (Site C.size)) :=
  (congrArg (fineSet D.toSeqDom) (D.toTorus_unionSites_domainCubes hn h).symm).trans
    (D.ef_preimage_toTorus _)

variable (C D hn) in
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

variable (C D hn) in
/-- **The pairs of a set `X'` of the torus read in a family of sets of pairs of the unions of
cubes**: on a domain `X'` of `𝐃_{n+1}`, the pairs whose reading on the bonds of the cubes of `X'`
(`pairOnEquiv`) lies in `𝔓` of these cubes; on the other sets, every pair.  For `𝔓 F` the pairs of
the spaces of `F` (`def:pair-space`, the set `𝔓_F` of `lem:pair-terms`), these are the pairs on
which the clauses of `def:regular-terms` transfer from a function of the unions of cubes. -/
def domainPairs (𝔓 : ∀ F : Finset (C.pi (n + 1) hn).Idx,
    Set (PairOn N ((C.pi (n + 1) hn).unionSites F))) (X' : Set (Tor (ellT C.L C.mT))) :
    Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X') :=
  {q | ∀ h : IsLocDomain D.toSeqDom (n + 1) X',
    (pairOnEquiv (fineSet_eq_cast_unionSites_domainCubes h)).symm q ∈ 𝔓 (D.domainCubes hn X')}

variable {f : ∀ F : Finset (C.pi (n + 1) hn).Idx, PairOn N ((C.pi (n + 1) hn).unionSites F) →
    Tor (ellT C.L C.mT) → ℂ}
  {𝔓 : ∀ F : Finset (C.pi (n + 1) hn).Idx, Set (PairOn N ((C.pi (n + 1) hn).unionSites F))}

/-- With every pair of the unions of cubes, every pair of `X'`. -/
@[simp]
theorem domainPairs_univ :
    C.domainPairs D hn (N := N) (fun _ ↦ Set.univ) X' = Set.univ :=
  Set.eq_univ_of_forall fun _ _ ↦ Set.mem_univ _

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
private theorem congr_pairOnEquiv_symm {F F' : Finset (C.pi (n + 1) hn).Idx} (hF : F = F')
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
    (congr_pairOnEquiv_symm f (D.domainCubes_toTorus_unionSites hn F) _ _ q z)

/-- **A bound in the linear size** (`def:regular-terms`(iii)): if `‖f F q z‖ ≤ b(d(F))` for the
empty or connected unions `F` of cubes and the pairs `q ∈ 𝔓 F`, then
`‖𝐄(X', q, z)‖ ≤ b(d_{n+1}(X'))` for the pairs of `X'` read in `𝔓` (`domainPairs`), if
`b(d_{n+1}(X')) ≥ 0`. -/
theorem norm_domainTerm_le {b : ℝ → ℝ} (hb : 0 ≤ b (linearSize D.toSeqDom (n + 1) X'))
    (hf : ∀ F, F = ∅ ∨ Cubes.IsConn F → ∀ q ∈ 𝔓 F, ∀ z,
      ‖f F q z‖ ≤ b ((C.pi (n + 1) hn).linSize F))
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom X'} (hq : q ∈ C.domainPairs D hn 𝔓 X')
    (z : Tor (ellT C.L C.mT)) :
    ‖C.domainTerm D hn f X' q z‖ ≤ b (linearSize D.toSeqDom (n + 1) X') := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h, D.linearSize_eq_linSize_domainCubes hn h]
    exact hf _ (D.domainCubes_eq_empty_or_isConn hn h) _ (hq h) z
  · rwa [domainTerm_of_not_isLocDomain h, norm_zero]

/-- **The terms vanish on the large domains**: if `f F q = 0` for the empty or connected unions `F`
of cubes with `d(F) > k` and the pairs `q ∈ 𝔓 F`, then `𝐄(X', q) = 0` for `d_{n+1}(X') > k` and the
pairs of `X'` read in `𝔓`. -/
theorem domainTerm_eq_zero_of_lt {k : ℝ}
    (hf : ∀ F, F = ∅ ∨ Cubes.IsConn F → k < (C.pi (n + 1) hn).linSize F → ∀ q ∈ 𝔓 F, ∀ z,
      f F q z = 0)
    (hk : k < linearSize D.toSeqDom (n + 1) X')
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom X'} (hq : q ∈ C.domainPairs D hn 𝔓 X')
    (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' q z = 0 := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h]
    exact hf _ (D.domainCubes_eq_empty_or_isConn hn h)
      (hk.trans_eq (D.linearSize_eq_linSize_domainCubes hn h)) _ (hq h) z
  · exact domainTerm_of_not_isLocDomain h q z

/-- **The bound of the regular terms for a bounded `f` which vanishes on the large domains**
(`def:regular-terms`(iii)): if `‖f F q‖ ≤ B` and `f F q = 0` for `d(F) > k`, for the empty or
connected unions `F` of cubes and the pairs `q ∈ 𝔓 F`, then
`‖𝐄(X', q)‖ ≤ B e^{κ k} e^{-κ d_{n+1}(X')}` for `κ ≥ 0` and the pairs of `X'` read in `𝔓`. -/
theorem norm_domainTerm_le_mul_exp {B k κ : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hf : ∀ F, F = ∅ ∨ Cubes.IsConn F → ∀ q ∈ 𝔓 F, ∀ z, ‖f F q z‖ ≤ B)
    (hf₀ : ∀ F, F = ∅ ∨ Cubes.IsConn F → k < (C.pi (n + 1) hn).linSize F → ∀ q ∈ 𝔓 F, ∀ z,
      f F q z = 0)
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom X'} (hq : q ∈ C.domainPairs D hn 𝔓 X')
    (z : Tor (ellT C.L C.mT)) :
    ‖C.domainTerm D hn f X' q z‖ ≤
      B * Real.exp (κ * k) * Real.exp (-κ * linearSize D.toSeqDom (n + 1) X') := by
  rcases lt_or_ge k (linearSize D.toSeqDom (n + 1) X') with hk | hk
  · rw [domainTerm_eq_zero_of_lt hf₀ hk hq, norm_zero]
    positivity
  · rw [mul_assoc, ← Real.exp_add]
    refine (norm_domainTerm_le (b := fun _ ↦ B) hB hf hq z).trans
      (le_mul_of_one_le_right hB (Real.one_le_exp ?_))
    have := mul_le_mul_of_nonneg_left hk hκ
    linarith

/-- **The gauge invariance** (`def:regular-terms`(ii)): if `f F` is invariant under the gauge
transformations of the sites of `F` with values in a set `𝒢` at the pairs of `𝔓 F`, then `𝐄(X')`
is invariant under upstream's gauge transformations `(𝐔^w, Ad_w 𝐉)` with values in `𝒢` at the fine
sites of `X'`, at the pairs of `X'` read in `𝔓`. -/
theorem domainTerm_gaugePair {𝒢 : Set GLN}
    (hf : ∀ F, ∀ q ∈ 𝔓 F, ∀ u : Site C.size → GLN,
      (∀ x ∈ (C.pi (n + 1) hn).unionSites F, u x ∈ 𝒢) → ∀ z, f F (q.gauge u) z = f F q z)
    {w : Site (SequenceAverages.N0 D.toSeqDom) → GLN} (hw : ∀ x ∈ fineSet D.toSeqDom X', w x ∈ 𝒢)
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom X'} (hq : q ∈ C.domainPairs D hn 𝔓 X')
    (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' (gaugePair D.toSeqDom w q) z = C.domainTerm D hn f X' q z := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h, domainTerm_of_isLocDomain h]
    refine (congrArg (f _ · z) (pairOnEquiv_symm_gaugePair _ w q)).trans
      (hf _ _ (hq h) _ (fun x hx ↦ hw _ ?_) z)
    rw [fineSet_eq_cast_unionSites_domainCubes (hn := hn) h]
    exact ⟨x, hx, rfl⟩
  · rw [domainTerm_of_not_isLocDomain h, domainTerm_of_not_isLocDomain h]

/-- **A function of the configurations gives a family which does not read the second entry**: if
`f F q` depends on the configuration of `q` only, at the pairs of `𝔓 F`, two pairs of `X'` read in
`𝔓` with the same configuration have the same term. -/
theorem domainTerm_eq_of_fst_eq
    (hf : ∀ F, ∀ q ∈ 𝔓 F, ∀ q' ∈ 𝔓 F, q.U = q'.U → ∀ z, f F q z = f F q' z)
    {q q' : RetainedSmallField.PairOn (N := N) D.toSeqDom X'} (hq : q ∈ C.domainPairs D hn 𝔓 X')
    (hq' : q' ∈ C.domainPairs D hn 𝔓 X') (hU : q.1 = q'.1) (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' q z = C.domainTerm D hn f X' q' z := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h, domainTerm_of_isLocDomain h]
    exact hf _ _ (hq h) _ (hq' h) (funext fun b ↦ congrFun hU _) z
  · rw [domainTerm_of_not_isLocDomain h, domainTerm_of_not_isLocDomain h]

/-- **A function which reads the second entry at the interior bonds only gives such a family**
(upstream's `def:regular-terms`(vii), `RegularTerms.interior_local`): if `f F q` depends on the
configuration of `q` and on its second entry at the interior bonds of the union of the cubes `F`
only, at the pairs of `𝔓 F`, two pairs of `X'` read in `𝔓` with the same configuration and the
same second entry at the interior bonds have the same term. -/
theorem domainTerm_eq_of_interior
    (hf : ∀ F, ∀ q ∈ 𝔓 F, ∀ q' ∈ 𝔓 F, q.U = q'.U →
      (∀ b (hb : b ∈ innerBondsIn ((C.pi (n + 1) hn).unionSites F)),
        q.J ⟨b, innerBondsIn_subset_bondsIn _ hb⟩ = q'.J ⟨b, innerBondsIn_subset_bondsIn _ hb⟩) →
      ∀ z, f F q z = f F q' z)
    {q q' : RetainedSmallField.PairOn (N := N) D.toSeqDom X'} (hq : q ∈ C.domainPairs D hn 𝔓 X')
    (hq' : q' ∈ C.domainPairs D hn 𝔓 X') (hU : q.1 = q'.1)
    (hJ : ∀ b : XBonds D.toSeqDom X',
      IsInteriorBond D.toSeqDom (fineSet D.toSeqDom X') b.val.1 b.val.2 → q.2 b = q'.2 b)
    (z : Tor (ellT C.L C.mT)) :
    C.domainTerm D hn f X' q z = C.domainTerm D hn f X' q' z := by
  by_cases h : IsLocDomain D.toSeqDom (n + 1) X'
  · rw [domainTerm_of_isLocDomain h, domainTerm_of_isLocDomain h]
    refine hf _ _ (hq h) _ (hq' h) (funext fun b ↦ congrFun hU _) (fun b hb ↦ ?_) z
    have hX := fineSet_eq_cast_unionSites_domainCubes (hn := hn) h
    exact hJ (bondsInEquivOfEq hX ⟨b, innerBondsIn_subset_bondsIn _ hb⟩)
      (isInteriorBond_fineSet_cast hX hb)
  · rw [domainTerm_of_not_isLocDomain h, domainTerm_of_not_isLocDomain h]

end CubeSystem

end WilsonLoop

end CoreLean
