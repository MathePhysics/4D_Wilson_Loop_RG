module

public import CoreLean.WilsonLoop.Core.TorusCollectedSum
public import CoreLean.WilsonLoop.Proof.TorusEmbedding

/-!
# Local terms on a cover

## Main statements

* `LocalShift.exists_isConn_image_onTorus` identifies the image of a connected domain
  under a given shift with a connected domain on the cover.
* `StepFrame.FamiliesAgree.exists_termsAgreeOn` proves `StepFrame.TermsAgreeOn`
  on every such lift, comparing both regular families and the 𝐑-family.

## Implementation notes

The 𝐑-term reads pairs on the enlarged domain. We restrict the given shift on that support
to compare the regular terms. `SameSystem.sameScales` supplies the grid conditions for two
step worlds. Identification of the families made by a run is separate.

## References

[WL] §6, `lem:action-two-tori`, `prop:torus-consistency`(iii). Core `def:grid-maps`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RetainedVariational Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {m : ℕ} {hm : C.mT ≤ m} {Φ : StepFrame C G}
  {Φ' : StepFrame (C.onTorus m hm) G} {n : ℕ}
  {R : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
  {R' : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m hm).pi j hj)}
  {D : DensityCouplings N C} {D' : DensityCouplings N (C.onTorus m hm)}

/-- A shift at the spacing of the step sends a connected domain to a connected domain on
the cover (Core `def:grid-maps`(i)). The shift may be given on a larger set of sites. -/
theorem LocalShift.exists_isConn_image_onTorus {j : ℕ} (hj : j ≤ C.k) (hj₁ : 1 ≤ j)
    (hs : SameScales Φ.D₀.toSeqDom Φ'.D₀.toSeqDom (j - 1))
    {X : Finset (C.pi j hj).Idx} (hX : IsConn X) {Y : Set (Site C.size)}
    (τ : LocalShift C.size (C.onTorus m hm).size (C.r j hj).side Y)
    (hsub : ((C.pi j hj).unionSites X : Set (Site C.size)) ⊆ Y) :
    ∃ X' : Finset ((C.onTorus m hm).pi j hj).Idx, IsConn X' ∧
      ((C.pi j hj).unionSites X).image τ.map = ((C.onTorus m hm).pi j hj).unionSites X' := by
  have hd : C.L ^ (C.eM + (j - 1) + 1) ∣ (C.r j hj).side := by
    cases j with
    | zero => omega
    | succ i => exact pow_dvd_r_side hj
  exact τ.exists_isConn_image (C₁ := C) (C₂ := C.onTorus m hm)
    (D₁ := Φ.D₀) (D₂ := Φ'.D₀) (j := j) (by omega) hs hd hj hj hX hsub

/-- Agreement of the regular and 𝐑-terms at a specified shift of a domain
([WL] `lem:action-two-tori`). All three comparisons use the same map of sites. -/
structure StepFrame.TermsAgreeOn (Φ : StepFrame C G) (Φ' : StepFrame (C.onTorus m hm) G)
    (R : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj))
    (R' : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m hm).pi j hj))
    (D : DensityCouplings N C) (D' : DensityCouplings N (C.onTorus m hm))
    {j : ℕ} (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx)
    (X' : Finset ((C.onTorus m hm).pi j hj).Idx)
    (τ : LocalShift C.size (C.onTorus m hm).size (C.r j hj).side ((R j hj).sites X)) :
    Prop where
  /-- The regular terms agree on corresponding pairs and cells. -/
  regular : ∀ q ∈ Φ.Sp.regularPairs Φ.c j hj X, ∀ q' ∈ Φ'.Sp.regularPairs Φ'.c j hj X',
    τ.Corr q q' → ∀ z z', (C.cells j hj).centre z ∈ (C.pi j hj).unionSites X →
      ((C.onTorus m hm).cells j hj).centre z' = τ.map ((C.cells j hj).centre z) →
      D'.E j hj X' q' z' = D.E j hj X q z
  /-- The regular terms on the extended spaces agree as well. -/
  regularC : ∀ q ∈ overPairs (torusOver Φ.D₀ hj (Φ.openOver R j)) X,
    ∀ q' ∈ overPairs (torusOver Φ'.D₀ hj (Φ'.openOver R' j)) X',
    τ.Corr q q' → ∀ z z', (C.cells j hj).centre z ∈ (C.pi j hj).unionSites X →
      ((C.onTorus m hm).cells j hj).centre z' = τ.map ((C.cells j hj).centre z) →
      D'.Ec j hj X' q' z' = D.Ec j hj X q z
  /-- Both the domains of definition and the values of the 𝐑-terms correspond. -/
  rTerm : ∀ q q', τ.Corr q q' →
    (q ∈ (R j hj).domain X ↔ q' ∈ (R' j hj).domain X') ∧
    (q ∈ (R j hj).domain X → R' j hj X' q' = R j hj X q)

/-- **The regular and 𝐑-terms on every lift** ([WL] `lem:action-two-tori`, family level).
One can restrict a single shift of a cluster to the enlarged support of each of its terms.
For an embedding object, `CubeSystem.Embeds.exists_localShift_onTorus` supplies a section. -/
theorem StepFrame.FamiliesAgree.exists_termsAgreeOn
    (h : StepFrame.FamiliesAgree (C := C) (h := le_rfl) (h' := hm) Φ Φ' n R R' D D')
    {j : ℕ} (hj : j ≤ C.k) (hj₁ : 1 ≤ j) (hjn : j ≤ n)
    (hs : SameScales Φ.D₀.toSeqDom Φ'.D₀.toSeqDom (j - 1))
    {X : Finset (C.pi j hj).Idx} (hX : IsConn X)
    (τ : LocalShift C.size (C.onTorus m hm).size (C.r j hj).side ((R j hj).sites X)) :
    ∃ X' : Finset ((C.onTorus m hm).pi j hj).Idx, IsConn X' ∧
      ((C.pi j hj).unionSites X).image τ.map = ((C.onTorus m hm).pi j hj).unionSites X' ∧
      StepFrame.TermsAgreeOn Φ Φ' R R' D D' hj X X' τ := by
  have hsub : ((C.pi j hj).unionSites X : Set (Site C.size)) ⊆ (R j hj).sites X :=
    Finset.coe_subset.2 (CubeGrid.unionSites_mono (subset_enlargeIter _ _))
  obtain ⟨X', hX', e⟩ := τ.exists_isConn_image_onTorus hj hj₁ hs hX hsub
  have h₁ := mem_domains.2 hX
  have h₂ := mem_domains.2 hX'
  exact ⟨X', hX', e, {
    regular := h.regular j hj hj₁ hjn X h₁ X' h₂ (τ.restrict hsub dvd_rfl) e
    regularC := h.regularC j hj hj₁ hjn X h₁ X' h₂ (τ.restrict hsub dvd_rfl) e
    rTerm := (h.rTerm j hj hj₁ hjn).agree X h₁ X' h₂ τ e }⟩

end CoreLean.WilsonLoop
