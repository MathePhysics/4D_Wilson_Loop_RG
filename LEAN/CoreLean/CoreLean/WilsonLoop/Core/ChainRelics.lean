module

public import CoreLean.WilsonLoop.Core.ChainPointwise

/-!
# The numbers of the relic regions of a component along the steps

Core (`BALABAN_CORE.tex`), the proof of `prop:lumped-real`, "The terms attached to `Z`", and of `lem:second-class-factor`, step (4): the relic regions in a component `X` of the second class lie in the old region `Z_h ∩ X`, and the number `e^Ĉ` of each, taken in the
term before the operation, is at most its number in the term of the order `h`. The operations between do not treat the component.

* `StepFrame.UntreatedChain.prod_relicSup_step_le`: one step.
* `StepFrame.UntreatedChain.prod_relicSup_le`: the bound along the chain.
* `StepFrame.UntreatedChain.prod_relicSup_formed_le`: the bound after the last step.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

/-- **One step**: the product of the numbers of the relic regions in the component after a step is at most that of the old component. -/
theorem prod_relicSup_step_le {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (a : ℝ) (ht : t.1.IsDensityTerm Φ.c Dc Φ.Sp)
    {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hh : P.oldOrder n ≤ j) (hjn : j < n)
    (hext : ℓ.ExtendsIn (d.formed a).1.label ((C.pi n ℓ.ord_le).unionSites X)) (Y : (d.formed a).1.label.largeComponents)
    (hY : (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites Y.1 = ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) (Z : t.1.label.largeComponents)
    (hZ : (C.pi j t.1.label.ord_le).unionSites Z.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) :
    ∏ q ∈ (d.formed a).1.relicsIn Y.1, (d.formed a).1.relicSup Φ.Sp (d.formed a).2 Y q (((d.formed a).2.split y).2 Y) ≤
      ∏ q ∈ t.1.relicsIn Z.1, t.1.relicSup Φ.Sp t.2 Z q ((t.2.split (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))).2 Z) := by
  have hΛ := d.isRegionStep.newΛ_eq
  have hf := d.isRegionStep.stateLocal
  obtain ⟨φ, Rn, Bn, e, hφ, h𝒜⟩ := d.action_eq
  obtain ⟨⟨Z', hZin⟩, hZ', huniq, -⟩ := hX.exists_oldIn hΛ hh hjn hext Y hY
  obtain rfl : Z' = Z := Subtype.ext ((C.pi j t.1.label.ord_le).unionSites_injective (hZ'.trans hZ.symm))
  have hsplit : (t.2.split (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))).2 Z' = stepTermFibre y Z' := by rw [oldPoint, split_fibrePoint]
  rw [hsplit]
  have h1 := prod_relicsIn_eq (T := d.T) (Ω := p.region) (R := p.R) (Λ := p.newΛ) Y fun q ↦ (d.formed a).1.relicSup Φ.Sp (d.formed a).2 Y q (((d.formed a).2.split y).2 Y)
  refine h1.trans_le ((Fintype.prod_eq_single (⟨Z', hZin⟩ : OldIn d.T p.region p.R p.newΛ Y.1) fun Z₁ hZ₁ ↦ absurd (huniq Z₁) hZ₁).trans_le (prod_le_prod fun q _ ↦ ?_))
  have h2 := relicSup_stepNewTerm_le (hΛ := hΛ) (w := d.weights) (F := d.F) (hF := d.measurable_F) (𝒜 := d.𝒜) (S := d.S) (hS := d.measurableSet_S) ht hf ((congrArg TermAction.relic h𝒜).trans rfl) d.history_old Y Z' hZin q
    ((stepSplit t.2 d.T hΛ y).2 Y)
  rw [stepSplit_inl (hΛ := hΛ) y Y Z' hZin] at h2
  exact h2

/-- **The relic terms of the component along the chain** (Core, the proof of `prop:lumped-real`, "The terms attached to `Z`"): the product of their numbers is at most that of the old region at the field of the term of the order `h`. -/
theorem prod_relicSup_le (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X))
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = ℓ.Z h ∩ (C.pi n ℓ.ord_le).unionSites X) (y : t.1.Field) :
    ∏ q ∈ t.1.relicsIn Y.1, t.1.relicSup Φ.Sp t.2 Y q ((t.2.split y).2 Y) ≤ ∏ q ∈ t₀.1.relicsIn Y₀.1, t₀.1.relicSup Φ.Sp t₀.2 Y₀ q ((t₀.2.split (b y)).2 Y₀) := by
  subst hSX
  induction hc with
  | refl =>
    obtain rfl : Y = Y₀ := Subtype.ext ((C.pi h t₀.1.label.ord_le).unionSites_injective (hY.trans hY₀.symm))
    exact le_rfl
  | @step j t b hk Dc p d a ht hc ih =>
    have hjn' : j < n := hjn
    obtain ⟨Z, hZ, -⟩ := hX.exists_oldIn (T := d.T) d.isRegionStep.newΛ_eq (hh.trans hc.le) hjn' hext Y hY
    exact (prod_relicSup_step_le d a ht hX (hh.trans hc.le) hjn' hext Y hY Z.1 hZ y).trans (ih hjn'.le (Label.ExtendsIn.of_step (hLR := d.T.hLR) hext) Z.1 hZ _)
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    refine le_trans ?_ (ih hjn (Label.ExtendsIn.of_rLabel (hLR := C.lt_L_mul_R_of_le_L hL j) hext hS) ⟨Y.1, hYm⟩ hYs (D.basePoint y))
    have hiff : ∀ q : ℕ × Finset (Site C.size), q.2 ⊆ (C.pi j t.1.label.ord_le).unionSites Y.1 → (q ∈ (D.rNewTerm hL r Φ.c w F hF 𝒜 S' hS').label.relics ↔ q ∈ t.1.label.relics) :=
      fun q hq ↦ ρ.mem_rLabel_relics_iff (C.lt_L_mul_R_of_le_L hL j) hYm hYt hq
    have hsub : ∀ q ∈ (D.rNewTerm hL r Φ.c w F hF 𝒜 S' hS').relicsIn Y.1, q.1.2 ⊆ (C.pi j t.1.label.ord_le).unionSites Y.1 := fun q hq ↦ (mem_filter.1 hq).2
    have hsub' : ∀ q ∈ t.1.relicsIn Y.1, q.1.2 ⊆ (C.pi j t.1.label.ord_le).unionSites Y.1 := fun q hq ↦ (mem_filter.1 hq).2
    have hsplit : (t.2.split (D.basePoint y)).2 ⟨Y.1, hYm⟩ = (y.2 Y).1 := D.split_basePoint_snd_of_notMem hL y hYm fun h ↦ hYt (ρ.first_subset h)
    rw [hsplit]
    refine (prod_le_prod fun q hq ↦ ?_).trans (prod_bij (fun q hq ↦ (⟨q.1, (hiff q.1 (hsub q hq)).1 q.2⟩ : t.1.label.relics)) (fun q hq ↦ mem_filter.2 ⟨mem_univ _, hsub q hq⟩)
      (fun q _ q' _ h ↦ Subtype.ext (congrArg (fun z : t.1.label.relics ↦ z.1) h)) (fun q hq ↦ ⟨⟨q.1, (hiff q.1 (hsub' q hq)).2 q.2⟩, mem_filter.2 ⟨mem_univ _, hsub' q hq⟩, rfl⟩)
      (g := fun q ↦ t.1.relicSup Φ.Sp t.2 ⟨Y.1, hYm⟩ q (y.2 Y).1) (f := fun q ↦ if h : q.1 ∈ t.1.label.relics then t.1.relicSup Φ.Sp t.2 ⟨Y.1, hYm⟩ ⟨q.1, h⟩ (y.2 Y).1 else 0) fun q hq ↦ ?_).le
    · rw [dite_eq_left ((hiff q.1 (hsub q hq)).1 q.2)]
      exact ROperationData.relicSup_rNewTerm_le ht hkept hρ h8 Y hYm hYt q (hsub q hq) _ _
    · exact dite_eq_left ((hiff q.1 (hsub q hq)).1 q.2)

/-- **The relic terms of the component after the last step**: the product of their numbers is at most that of the old region. -/
theorem prod_relicSup_formed_le (hc : Φ.UntreatedChain hL K S t₀ t b) {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (a : ℝ) (ht : t.1.IsDensityTerm Φ.c Dc Φ.Sp)
    {P : OperationParams} {X : Finset (C.pi (j + 1) (d.formed a).1.label.ord_le).Idx} (hX : (d.formed a).1.label.IsSmallOld P X) (hSX : S = (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X) (hh : P.oldOrder (j + 1) ≤ h)
    (hXm : X ∈ (d.formed a).1.label.largeComponents)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = (d.formed a).1.label.Z h ∩ (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) :
    ∏ q ∈ (d.formed a).1.relicsIn X, (d.formed a).1.relicSup Φ.Sp (d.formed a).2 ⟨X, hXm⟩ q (((d.formed a).2.split y).2 ⟨X, hXm⟩) ≤
      ∏ q ∈ t₀.1.relicsIn Y₀.1, t₀.1.relicSup Φ.Sp t₀.2 Y₀ q ((t₀.2.split (b (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y)))).2 Y₀) := by
  have hext : (d.formed a).1.label.ExtendsIn (d.formed a).1.label ((C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X) := ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ Iff.rfl⟩
  exact prod_relicSup_le (.step hk d a ht hc) hX hSX hh le_rfl hext ⟨X, hXm⟩ (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hXm)).symm Y₀ hY₀ y

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
