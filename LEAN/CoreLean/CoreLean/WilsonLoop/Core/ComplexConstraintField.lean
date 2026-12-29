module

public import CoreLean.WilsonLoop.Core.ChainLocality
public import CoreLean.WilsonLoop.Core.PrincipalConstraintLocality

/-!
# The constraint field of complex data

The constraint field of Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:constraint-field`,
`𝖻(V, V₀)(c) = (i a_j)⁻¹ log(m_j(c₋)⁻¹ V(c) m_j(c₊) V₀(c)⁻¹)` with the factors `m_j` of
`eq:block-mean-factor`, is upstream's `principalConstraintField`.  This file reads it at data with
values in `G^c` on the lattices `T^{(j)}` (`ComplexData`), as the fields of the chain do.

## Main statements

* `RetainedGauge.principalConstraintField_eq_of_eq_below`: where the two sets of data agree on the
  bonds which the factors read, the factors are `1` and the field is `(i a_j)⁻¹ log(V(c) V₀(c)⁻¹)`.
* `RetainedGauge.principalConstraintField_eq_smul_layerRows`: so it is `a_j⁻¹` times the row
  `(1/i) log(V(c) V₀(c)⁻¹)` of `layerRows`, near `1`.
* `ComplexData.principalConstraintField_toLayer_eq`: so it is at a bond with both ends in `Ω_j`.
* `DomainSeq.mem_bondsWithin_of_uses`: the bonds which the field at a bond in a union of cells reads
  lie in it.
* `ComplexData.principalConstraintField_toLayer_congr`: the field at a bond in a union of cells
  reads the data there.

## References

* Core, `def:constraint-field`, `eq:block-mean-factor`, `def:chain-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RetainedGauge

/-- The constraint field of data at themselves is the function zero. -/
theorem principalConstraintField_self' (S : SeqDom) (V : LBond S → GLN) :
    principalConstraintField S V V = 0 :=
  funext (principalConstraintField_self S V)

variable [NeZero N] {S : SeqDom} {V V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c : LBond S}

/-- **The constraint field where both factors are `1`** (Core `eq:constraint-field`): if the two
sets of data agree at the bonds of the lower layer which the factors `m_j(c_±)` read, then
`𝖻(V, V₀)(c) = (i a_j)⁻¹ log(V(c) V₀(c)⁻¹)`.  The hypothesis is void on a bond with both ends in
`Ω_j`. -/
theorem principalConstraintField_eq_of_eq_below
    (h : ∀ b, criticalRegularConstraintUses S c b → b ≠ c → V b = V₀ b) :
    principalConstraintField S V V₀ c =
      (Complex.I * (c.ac : ℂ))⁻¹ • Logarithm.principalLog ((V c * (V₀ c)⁻¹ : GLN) : Mat) := by
  classical
  -- the factors read the data of the lower layer only, so `V` may be changed to `V₀` at `c`
  let V₁ : LBond S → GLN := Function.update V c (V₀ c)
  have hV₁ (b : LBond S) (hb : criticalRegularConstraintUses S c b) : V₁ b = V₀ b := by
    by_cases hbc : b = c
    · rw [hbc]
      exact Function.update_self ..
    · exact (Function.update_of_ne hbc ..).trans (h b hb hbc)
  have h₁ (y : Tor (ellT S.L S.mT)) (hy : y = c.1.2.1 ∨ y = S.bend c.scale c.1.2.1 c.1.2.2) :
      principalConstraintFactor S V₀ V c.scale y = 1 := by
    obtain hs | ⟨n, hs⟩ : c.scale = 0 ∨ ∃ n, c.scale = n + 1 := by
      cases c.scale <;> simp
    · rw [hs]
      rfl
    by_cases hyΩ : y ∈ S.Ω (n + 1)
    · simp [hs, principalConstraintFactor, hyΩ]
    · have e : layerConfig S V n = layerConfig S V₁ n :=
        layerConfig_congr_of_layer S V V₁ n fun b hb ↦
          (Function.update_of_ne (fun hbc ↦ by rw [hbc] at hb; omega) ..).symm
      have key := critical_regular_constraint_local_transport S V₁ V₀ c hV₁ n hs y hy hyΩ
      dsimp only at key
      simp [hs, principalConstraintFactor, hyΩ, e, blockTransport, key]
  simp only [principalConstraintField, constraintQuotientWithFactor, h₁ _ (.inl rfl),
    h₁ _ (.inr rfl), inv_one, one_mul, mul_one]

/-- **The constraint field is `a_j⁻¹` times the row of the two data** where both factors are `1`,
near `1` (Core `eq:constraint-field`). -/
theorem principalConstraintField_eq_smul_layerRows
    (h : ∀ b, criticalRegularConstraintUses S c b → b ≠ c → V b = V₀ b)
    (hc : ‖((V c * (V₀ c)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    principalConstraintField S V V₀ c = (c.ac : ℂ)⁻¹ • WilsonLoop.layerRows V V₀ c := by
  rw [principalConstraintField_eq_of_eq_below h, Logarithm.principalLog_eq_LogM hc,
    WilsonLoop.layerRows, smul_smul, mul_inv, Complex.inv_I, mul_comm]
  rfl

end RetainedGauge

namespace WilsonLoop

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **The bonds which the constraint field at a bond in a union of cells reads lie in it** (Core
`def:constraint-field`): a bond of the layers, in the scale of `c` or in the one below. -/
theorem DomainSeq.mem_bondsWithin_of_uses {c b : LBond D.toSeqDom} {X : Finset (Site S.size)}
    (hX : (S.cells c.scale c.2.1).IsUnion X)
    (hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 X)
    (h : criticalRegularConstraintUses D.toSeqDom c b) :
    b.scale ≤ c.scale ∧ (b.1.2.2, D.lbondSite b) ∈ S.bondsWithin b.scale b.2.1 X := by
  have e : D.toLBond c.2.1 _ (D.mem_layerBonds_lbondSite c) = c := D.layerBondEquiv.right_inv c
  rcases D.criticalRegularConstraintUses_toLBond c.2.1 (D.mem_layerBonds_lbondSite c)
    (e.symm ▸ h) with rfl | ⟨hs, q, hq, -, h₀, h₁⟩
  · rw [e]
    exact ⟨le_rfl, hc⟩
  · have hc' := Scales.mem_bondsWithin.1 hc
    have hqX : (S.cells c.scale c.2.1).sites q ⊆ X := by
      have hq' : (S.cells c.scale c.2.1).centre q ∈ X := by
        rcases hq with rfl | rfl
        exacts [hc'.1, hc'.2]
      exact (congrArg _ (CubeGrid.cubeOf_centre (g := S.cells c.scale c.2.1) q)).symm.trans_le
        (hX _ hq')
    exact ⟨(Nat.le_succ _).trans hs.le, Scales.mem_bondsWithin.2 ⟨hqX h₀, hqX h₁⟩⟩

/-- **The constraint field of complex data at a bond with both ends in `Ω_j`** (Core, after
`def:constraint-field`: "On a bond of `Γ_j` with both ends in `Ω_j` the constraint field is
`(i a_j)⁻¹ log(V(c)V₀(c)⁻¹)`"). -/
theorem ComplexData.principalConstraintField_toLayer_eq [NeZero N] (V W : ComplexData N S)
    {c : LBond D.toSeqDom}
    (h₀ : (S.cells c.scale c.2.1).centre (D.lbondSite c) ∈ D.Ω c.scale)
    (h₁ : (S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2) ∈ D.Ω c.scale) :
    principalConstraintField D.toSeqDom (V.toLayer D) (W.toLayer D) c =
      (Complex.I * (c.ac : ℂ))⁻¹ • Logarithm.principalLog
        ((V.toLayer D c * (W.toLayer D c)⁻¹ : GLN) : Mat) := by
  refine principalConstraintField_eq_of_eq_below fun b hb hbc ↦ ?_
  have e : D.toLBond c.2.1 _ (D.mem_layerBonds_lbondSite c) = c := D.layerBondEquiv.right_inv c
  rcases D.criticalRegularConstraintUses_toLBond c.2.1 (D.mem_layerBonds_lbondSite c)
    (e.symm ▸ hb) with h | ⟨-, q, rfl | rfl, hq, -⟩
  exacts [(hbc (h.trans e)).elim, (hq h₀).elim, (hq h₁).elim]

/-- **The constraint field of complex data at a bond in a union of cells reads the data there**
(Core `def:constraint-field`), at the bonds of the layers up to the scale of the bond. -/
theorem ComplexData.principalConstraintField_toLayer_congr {V V' W W' : ComplexData N S}
    {c : LBond D.toSeqDom} {X : Finset (Site S.size)} (hX : (S.cells c.scale c.2.1).IsUnion X)
    (hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 X)
    (hV : ∀ i hi, i ≤ c.scale → ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi X →
      V i b.1 b.2 = V' i b.1 b.2)
    (hW : ∀ i hi, i ≤ c.scale → ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi X →
      W i b.1 b.2 = W' i b.1 b.2) :
    principalConstraintField D.toSeqDom (V.toLayer D) (W.toLayer D) c =
      principalConstraintField D.toSeqDom (V'.toLayer D) (W'.toLayer D) c := by
  refine retained_principal_constraint_local _ _ _ _ _ (fun b hb ↦ ?_) fun b hb ↦ ?_
  all_goals
    obtain ⟨hs, hbX⟩ := DomainSeq.mem_bondsWithin_of_uses hX hc hb
  · exact hV _ _ hs _ (D.mem_layerBonds_lbondSite b) hbX
  · exact hW _ _ hs _ (D.mem_layerBonds_lbondSite b) hbX

end WilsonLoop

end CoreLean
