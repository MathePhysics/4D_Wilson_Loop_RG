module

public import CoreLean.RetainedBackgroundConstraint
public import CoreLean.WilsonLoop.Core.LayerBondBridge

/-!
# The bonds which the constraint field reads

The constraint field `𝖻(V, V₀)` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:constraint-field`) at a bond `b` of the layer `i` reads the data at `b` and, at the ends
`q` of `b` which are not points of `Ω_i`, at the bonds of the layer `i - 1` in the block of `q`.
Upstream has this as `criticalRegularConstraintUses` on the bonds of `LBond`; here it is read on the
bonds of the layers of a sequence of domains.  So the field vanishes where two sets of data agree on
a bond and in the blocks of its ends, as the proofs of `prop:chain-identities`(iii) and
`lem:third-link-identity` use it.

## Main statements

* `RetainedGauge.principalConstraintField_self`: the field of data at themselves is zero.
* `DomainSeq.criticalRegularConstraintUses_toLBond`: the bonds which it reads.
* `DomainSeq.principalConstraintField_toLayer_eq_zero`: it vanishes where the data agree.

## References

* Core, `def:constraint-field`, `prop:chain-identities`(iii), `lem:third-link-identity`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational WalkLocal
  LatticePaths RetainedInteriorStraddling

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The constraint field of data at themselves is zero. -/
theorem RetainedGauge.principalConstraintField_self (S : SeqDom) (V : LBond S → GLN)
    (c : LBond S) : principalConstraintField S V V c = 0 := by
  have h (j : ℕ) (y) : principalConstraintFactor S V V j y = 1 := by
    cases j with
    | zero => rfl
    | succ n => simp [principalConstraintFactor]
  simp [principalConstraintField, constraintQuotientWithFactor, h]

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **The bonds which the constraint field at a bond `b` of the layer `i` reads** (Core,
`def:constraint-field`): `b` itself, and the bonds of the layer `i - 1` with both ends in the
block of an end `q` of `b` which is not a point of `Ω_i`. -/
theorem criticalRegularConstraintUses_toLBond {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi) {c : LBond D.toSeqDom}
    (h : criticalRegularConstraintUses D.toSeqDom (D.toLBond hi b hb) c) :
    c = D.toLBond hi b hb ∨ c.scale + 1 = i ∧
      ∃ q : Site (S.cellNum i), (q = b.2 ∨ q = b.2 + unit _ b.1) ∧
        (S.cells i hi).centre q ∉ D.Ω i ∧
        (S.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (S.cells i hi).sites q ∧
        (S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2) ∈
          (S.cells i hi).sites q := by
  refine h.imp_right ?_
  rintro ⟨n, hn, hcn, p, hp, hpΩ, h₀, h₁⟩
  obtain rfl : i = n + 1 := hn
  refine ⟨by omega, ?_⟩
  -- the end `p` of the bond as a point `q` of `T^{(n+1)}`
  obtain ⟨q, hq, rfl⟩ : ∃ q : Site (S.cellNum (n + 1)), (q = b.2 ∨ q = b.2 + unit _ b.1) ∧
      p = S.emb ((S.cells (n + 1) hi).centre q) := by
    rcases hp with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, (Scales.emb_centre_add_unit hi b.2 b.1).symm⟩
  have hn' : n < D.toSeqDom.k := hi
  have hqT : levelPoint D.toSeqDom (n + 1) (crd D.toSeqDom (n + 1)
      (S.emb ((S.cells (n + 1) hi).centre q))) = S.emb ((S.cells (n + 1) hi).centre q) := by
    refine levelPoint_crd _ hn'.nat_succ_le ?_
    rcases hp with hp | hp <;> rw [hp]
    · exact (D.toLBond hi b hb).2.2.1
    · exact SeqDom.bend_mem _ (D.toLBond hi b hb).2.2.1 b.1
  -- a point of the block of `p` lies in the cell of `q`
  have hcell {x} (hx : AxialReference.Bm (MultiscaleAverages.up (hS D.toSeqDom) D.toSeqDom.mT
      D.toSeqDom.k n (crd D.toSeqDom (n + 1) (S.emb ((S.cells (n + 1) hi).centre q))))
        (hS D.toSeqDom) x) {y : Site S.size} (hy : levelPoint D.toSeqDom n x = S.emb y) :
      y ∈ (S.cells (n + 1) hi).sites q := by
    have h := child_mem_parent_cell D.toSeqDom hn'
      (crd D.toSeqDom (n + 1) (S.emb ((S.cells (n + 1) hi).centre q))) _ hx
    rw [StraightExtension.ofs_rep, hqT, hy] at h
    exact (Scales.emb_mem_cell_centre_iff _).1 h
  have hc : levelPoint D.toSeqDom n (crd D.toSeqDom n c.1.2.1) = c.1.2.1 :=
    levelPoint_crd _ hn'.le (hcn ▸ c.2.2.1)
  refine ⟨q, hq, fun h ↦ hpΩ (D.emb_mem_toSeqDom_Ω.2 h), hcell h₀ ?_, hcell h₁ ?_⟩
  · rw [hc, D.emb_centre_lbondSite]
  · refine .trans ?_ (Scales.emb_centre_add_unit c.2.1 _ _).symm
    rw [levelPoint_step _ hn'.le, hc]
    refine .trans ?_ (congrArg (· + _) (D.emb_centre_lbondSite c)).symm
    subst hcn
    exact (SFBounds.bend_eq_step ..).symm

/-- **The constraint field vanishes where two sets of data agree on a bond and in the blocks of its
ends** (Core, the last step of the proof of `prop:chain-identities`(iii)); only the ends outside
`Ω_i` matter. -/
theorem principalConstraintField_toLayer_eq_zero {G : GaugeGroup N} {V V' : Data G S} {i : ℕ}
    (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi)
    (h : V i b.1 b.2 = V' i b.1 b.2)
    (h' : ∀ j (hj : j + 1 = i), ∀ c ∈ D.layerBonds j (by omega),
      ∀ q : Site (S.cellNum i), (q = b.2 ∨ q = b.2 + unit _ b.1) →
        (S.cells i hi).centre q ∉ D.Ω i →
          (S.cells j (by omega)).centre c.2 ∈ (S.cells i hi).sites q →
            (S.cells j (by omega)).centre (c.2 + unit _ c.1) ∈ (S.cells i hi).sites q →
              V j c.1 c.2 = V' j c.1 c.2) :
    principalConstraintField D.toSeqDom (V.toLayer D) (V'.toLayer D) (D.toLBond hi b hb) = 0 := by
  have key : ∀ c, criticalRegularConstraintUses D.toSeqDom (D.toLBond hi b hb) c →
      V.toLayer D c = V'.toLayer D c := by
    intro c hc
    rcases criticalRegularConstraintUses_toLBond hi hb hc with rfl | ⟨hci, q, hq, hqΩ, h₀, h₁⟩
    · rw [Data.toLayer_toLBond, Data.toLayer_toLBond, h]
    · exact congrArg _ (h' c.scale hci _ (D.mem_layerBonds_lbondSite c) q hq hqΩ h₀ h₁)
  rw [retained_principal_constraint_local _ (V'.toLayer D) _ (V'.toLayer D) _ key fun _ _ ↦ rfl,
    principalConstraintField_self]

end DomainSeq

end WilsonLoop

end CoreLean
