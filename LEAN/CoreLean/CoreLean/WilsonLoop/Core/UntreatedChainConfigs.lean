module

public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts
public import CoreLean.WilsonLoop.Core.UntreatedChain

/-!
# The minimal configurations of an old component along its chain

The Lean form of the inclusions of the sets `𝒦` in step (4) of the proof of `lem:untreated-factor` (Core, `BALABAN_CORE.tex`): the minimal configurations of an old component `X` at the data of a term are,
along the steps and the operations which do not treat `X`, minimal configurations of the old region at the data of the term under them, and the couplings of the two terms agree on the old region.

* `StepFrame.UntreatedChain.componentConfigs_subset`: the inclusion of the sets of configurations.
* `StepFrame.UntreatedChain.invCouplingSq_eq`: the couplings.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- The configurations of a component are those at data which agree near the component. -/
theorem Label.IsComponentData.componentConfigs_subset {n : ℕ} {ℓ : Label C n} {Z : Finset (C.pi n ℓ.ord_le).Idx} {V V' : Data G C.toScales} (h : ℓ.IsComponentData Z V V') {c : DensityConstants C G}
    {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} : ℓ.componentConfigs Z c heM₁ a V' ⊆ ℓ.componentConfigs Z c heM₁ a V := by
  rintro U ⟨e, he, D, W, V₁, U', hMc, hW, hD, hV', hVV', hU', hax, rfl⟩
  exact mem_componentConfigs hMc W hW hD hV' (fun k hk b hb ↦ (hVV' k hk b hb).trans (h k hk b hb)) hU' hax

/-- The coupling function of the order `n` reads the cut-off functions of the orders `1, …, n`. -/
theorem invCouplingSq_congr_cutoff {m n : ℕ} {g : ℕ → ℝ} {φ φ' : ℕ → Site m → ℝ} {x : Site m} (h : ∀ i ≤ n, φ i x = φ' i x) : invCouplingSq g φ n x = invCouplingSq g φ' n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [invCouplingSq_succ, invCouplingSq_succ, ih fun i hi ↦ h i (hi.trans n.le_succ), h _ le_rfl]

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

/-- **The configurations and the couplings along the chain** (Core, the proof of `lem:untreated-factor`, step (4)). -/
theorem componentConfigs_subset (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X)) {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ}
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = ℓ.Z h ∩ (C.pi n ℓ.ord_le).unionSites X) :
    (∀ y, t.1.label.componentConfigs Y.1 Φ.c heM₁ a (t.1.data y) ⊆ t₀.1.label.componentConfigs Y₀.1 Φ.c heM₁ a (t₀.1.data (b y))) ∧
      ∀ (g : ℕ → ℝ), ∀ x ∈ (C.pi h t₀.1.label.ord_le).unionSites Y₀.1, invCouplingSq g t.1.action.cutoff j x = invCouplingSq g t₀.1.action.cutoff h x := by
  subst hSX
  induction hc with
  | refl =>
    obtain rfl : Y = Y₀ := Subtype.ext ((C.pi h t₀.1.label.ord_le).unionSites_injective (hY.trans hY₀.symm))
    exact ⟨fun y ↦ Set.Subset.rfl, fun g x _ ↦ rfl⟩
  | @step j t b hk Dc p d a' ht hc ih =>
    have := d.isWide
    have hhj := hc.le
    have hext' : ℓ.ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hΛ := d.isRegionStep.newΛ_eq
    have hf := d.isRegionStep.stateLocal
    obtain ⟨⟨⟨Z, hZm⟩, hZin⟩, hZ, -⟩ := hX.exists_oldIn hΛ (hh.trans hhj) hjn hext' Y hY
    obtain ⟨φ, Rn, Bn, e, hφ, h𝒜⟩ := d.action_eq
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hjn) hext'.of_step ⟨Z, hZm⟩ hZ
    have hZZ : (C.pi j t.1.label.ord_le).unionSites Z ⊆ t.1.label.Z j := Label.unionSites_subset_Z_of_mem_largeComponents hZm
    refine ⟨fun y ↦ Set.Subset.trans ?_ (h1 _), fun g x hx ↦ ?_⟩
    · refine Set.Subset.trans (componentConfigs_step_subset (.ofCascade p.region p.R p.newΛ) d.T.hLR (Z := Z) hZZ ?_ _) (isComponentData_stepTermData hf ⟨Z, hZm⟩ y).componentConfigs_subset
      rw [hZ]
      refine Subset.trans (inter_subset_inter (ℓ.Z_mono (Nat.le_succ j)) Subset.rfl) (le_of_eq hY.symm)
    · have hxZ : x ∈ t.1.label.Z j := hZZ (hZ ▸ inter_subset_inter (ℓ.Z_mono hhj) Subset.rfl (hY₀ ▸ hx))
      refine Eq.trans ?_ (h2 g x hx)
      have e1 : (d.formed a').1.action.cutoff = Function.update t.1.action.cutoff (j + 1) φ := congrArg TermAction.cutoff h𝒜
      rw [e1, invCouplingSq_succ_eq_of_mem_Z (.ofCascade p.region p.R p.newΛ) d.T.hLR (by rw [Function.update_self]; exact hφ) hxZ]
      exact invCouplingSq_congr_cutoff fun i hi ↦ by rw [Function.update_of_ne (by omega)]
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hext' : ℓ.ExtendsIn (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    obtain ⟨h1, h2⟩ := ih hjn (hext'.of_rLabel hS) ⟨Y.1, hYm⟩ hYs
    refine ⟨fun y ↦ Set.Subset.trans ?_ (h1 _), fun g x hx ↦ Eq.trans ?_ (h2 g x hx)⟩
    · have e1 := D.data_rNewTerm hL r Φ.c w F hF 𝒜 S' hS' y
      intro U hU
      exact componentConfigs_rLabel_subset (hLR := C.lt_L_mul_R_of_le_L hL j) hρ h8 hYm hYt _ _ (by rw [← e1]; exact hU)
    · refine invCouplingSq_congr_cutoff fun i hi ↦ hkept.cutoff Y.1 hYm hYt i hi x ?_
      rw [hYs]
      exact inter_subset_inter (ℓ.Z_mono hc.le) Subset.rfl (hY₀ ▸ hx)

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
