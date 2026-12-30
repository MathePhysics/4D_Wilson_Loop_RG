module

public import CoreLean.WilsonLoop.Core.ChainRelics
public import CoreLean.WilsonLoop.Core.LumpedRealSmall
public import CoreLean.WilsonLoop.Core.OldRegionFactor
public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts
public import CoreLean.WilsonLoop.Core.UntreatedChainConfigs

/-!
# The number of the relic region which an operation forms

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, step (4): the number `e^Ĉ` of the region `(X, n)` of a component of the second class, which is a supremum over the arguments at which the constructions read the relic
term, is at most the bound of the lumped term at the real arguments times `e^{B₀ 𝒩_X}`.

* `StepFrame.UntreatedChain.isComponentData`: the data of the terms of a chain agree on the bonds of the old region.
* `CoreTerm.IsDensityTerm.relicSup_le_of_real`: the number of a relic region from the bound at the real arguments.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

/-- **The data along the chain** (Core, the proof of `lem:second-class-factor`, step (4)): on the bonds of the layers of the old label with an end in the old region of `X`, the data of a term of the chain are those of the term of the order `h` in its lineage; the cut-off functions of the orders up to `h` agree on the old region. -/
theorem isComponentData (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X))
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = ℓ.Z h ∩ (C.pi n ℓ.ord_le).unionSites X) :
    (∀ y V, t.1.label.IsComponentData Y.1 (t.1.data y) V → t₀.1.label.IsComponentData Y₀.1 (t₀.1.data (b y)) V) ∧
      ∀ i ≤ h, ∀ x ∈ (C.pi h t₀.1.label.ord_le).unionSites Y₀.1, t₀.1.action.cutoff i x = t.1.action.cutoff i x := by
  subst hSX
  induction hc with
  | refl =>
    obtain rfl : Y = Y₀ := Subtype.ext ((C.pi h t₀.1.label.ord_le).unionSites_injective (hY.trans hY₀.symm))
    exact ⟨fun y V hV ↦ hV, fun i _ x _ ↦ rfl⟩
  | @step j t b hk Dc p d a' ht hc ih =>
    have := d.isWide
    have hhj := hc.le
    have hext' : ℓ.ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hΛ := d.isRegionStep.newΛ_eq
    have hf := d.isRegionStep.stateLocal
    obtain ⟨⟨⟨Z, hZm⟩, hZin⟩, hZ, -⟩ := hX.exists_oldIn hΛ (hh.trans hhj) hjn hext' Y hY
    obtain ⟨φ, Rn, Bn, e, -, h𝒜⟩ := d.action_eq
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hjn) hext'.of_step ⟨Z, hZm⟩ hZ
    have hZZ : (C.pi j t.1.label.ord_le).unionSites Z ⊆ t.1.label.Z j := Label.unionSites_subset_Z_of_mem_largeComponents hZm
    refine ⟨fun y V hV ↦ h1 _ V fun k hk b hb ↦ ?_, fun i hi x hx ↦ (h2 i hi x hx).trans ?_⟩
    swap
    · have e1 : (d.formed a').1.action.cutoff = Function.update t.1.action.cutoff (j + 1) φ := congrArg TermAction.cutoff h𝒜
      rw [e1, Function.update_of_ne (by omega)]
    have hV' : (stepLabel d.T p.region p.R p.newΛ).IsComponentData Y.1 (t.1.stepTermData Φ.c t.2 d.T p.region p.R p.newΛ y) V := hV
    refine (IsComponentData.of_step (σ := .ofCascade p.region p.R p.newΛ) (hLR := d.T.hLR) hZZ ?_ hV' k hk b hb).trans (isComponentData_stepTermData hf ⟨Z, hZm⟩ y k hk b hb)
    rw [hZ]
    exact Subset.trans (inter_subset_inter (ℓ.Z_mono (Nat.le_succ j)) Subset.rfl) (le_of_eq hY.symm)
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hext' : ℓ.ExtendsIn (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    obtain ⟨h1, h2⟩ := ih hjn (hext'.of_rLabel hS) ⟨Y.1, hYm⟩ hYs
    refine ⟨fun y V hV ↦ h1 _ V (IsComponentData.of_rLabel (hLR := C.lt_L_mul_R_of_le_L hL j) (Vn := D.rBlock y) hρ h8 hYm hYt ?_), fun i hi x hx ↦ (h2 i hi x hx).trans (hkept.cutoff Y.1 hYm hYt i (hi.trans hc.le) x ?_).symm⟩
    swap
    · rw [hYs]
      exact inter_subset_inter (ℓ.Z_mono hc.le) Subset.rfl (hY₀ ▸ hx)
    rw [← D.data_rNewTerm hL r Φ.c w F hF 𝒜 S' hS' y]
    exact hV

end StepFrame.UntreatedChain

/-- **The number of a relic region from the real arguments** (Core, `def:component-factor`, `prop:density`(iii)): if `e^{Re 𝖢}` is at most `M` at the real arguments with the rotation `1` in the domain, for all the fields of the history set which equal `ψ` in `X`, then
`e^Ĉ ≤ e^{B₀ 𝒩} M`, since two values of the term along a family of the constructions differ by at most `B₀ 𝒩`. -/
theorem CoreTerm.IsDensityTerm.relicSup_le_of_real {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp) {f : t.ComponentForm} {X : t.label.largeComponents}
    {q : t.label.relics} {ψ : f.Φ X} (hB : 0 ≤ c.B₀ * Sp.relicNumber q.1) {M : ℝ≥0∞}
    (hM : ∀ x ∈ t.history, (f.split x).2 X = ψ → ∀ s ∈ (t.relicTerm q.1 q.2).term.domain {(t.relicTerm q.1 q.2).cube} (t.fluct x) (t.pending x), s.2.1 = 1 → BoundaryFamily.IsRealArg G s.1 (t.fluct x) s.2.1 s.2.2 →
      ENNReal.ofReal (Real.exp ((t.relicTerm q.1 q.2).term {(t.relicTerm q.1 q.2).cube} s.1 (t.fluct x) (t.pending x) s.2.1 s.2.2).re) ≤ M) :
    t.relicSup Sp f X q ψ ≤ ENNReal.ofReal (Real.exp (c.B₀ * Sp.relicNumber q.1)) * M := by
  obtain ⟨ρb, hb, -⟩ := ht.relic q.1 q.2
  refine iSup₂_le fun x hx ↦ iSup_le fun hψ ↦ iSup₂_le fun s hs ↦ ?_
  obtain ⟨hs1, hs2, hreal | ⟨φ, hφ, hhol, hmaps, ⟨u, hu, rfl⟩, v, hv, hv1, hv2⟩⟩ := hs
  · exact (hM x hx hψ s hs1 hs2 hreal).trans (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp hB)))
  · have h1 := hb.dist_le (t.fluct x) (t.pending x) φ hφ hhol hmaps u hu v hv
    refine le_trans ?_ (mul_le_mul' le_rfl (hM x hx hψ (φ.toFun v) (hmaps hv) hv1 hv2))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := (Complex.re_le_norm _).trans h1
    rw [Complex.sub_re] at h2
    linarith only [h2]

end CoreLean.WilsonLoop

end
